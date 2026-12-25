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
  peanis_table% "v n7
v n0
+ 0 1
v n8
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n6
v n4
+ 9 10
= 11 0
imp 8 12
+ 3 1
= 14 0
imp 15 5
all 16
imp 17 5
z
= 10 19
imp 18 20
imp 21 5
imp 13 22
imp 23 5
= 0 19
v n3
v n5
+ 10 27
= 26 28
imp 25 29
s 19
+ 31 1
= 32 3
imp 33 5
all 34
imp 35 5
s 10
+ 37 1
= 38 3
imp 39 5
all 40
imp 41 5
* 3 1
+ 43 10
+ 27 9
= 44 45
imp 46 5
all 47
imp 48 5
imp 49 5
imp 42 50
imp 51 5
imp 36 52
imp 53 5
imp 30 54
imp 55 5
v n2
= 57 19
imp 20 58
= 32 27
imp 60 5
all 61
imp 62 5
s 26
+ 64 1
= 65 27
imp 66 5
all 67
imp 68 5
* 27 1
+ 70 26
= 71 19
imp 72 5
all 73
imp 74 5
imp 75 5
imp 69 76
imp 77 5
imp 63 78
imp 79 5
imp 59 80
imp 81 5
= 14 45
imp 83 5
all 84
imp 85 5
v n1
+ 0 87
= 88 28
imp 86 89
+ 45 1
= 91 3
imp 92 5
all 93
imp 94 5
= 87 19
imp 95 96
imp 97 5
imp 90 98
imp 99 5
+ 27 1
= 101 19
imp 102 5
all 103
imp 104 5
+ 10 1
= 106 19
imp 105 107
+ 19 1
= 109 27
imp 110 5
all 111
imp 112 5
= 1 19
imp 113 114
imp 115 5
imp 108 116
imp 117 5
s 0
+ 119 1
= 120 3
imp 121 5
all 122
imp 123 5
s 9
+ 125 1
= 126 3
imp 127 5
all 128
imp 129 5
= 120 9
imp 131 5
all 132
imp 133 5
= 26 57
imp 135 5
imp 134 136
imp 130 137
imp 124 138
imp 118 139
imp 100 140
imp 82 141
imp 56 142
imp 24 143
all 144
all 145
all 146
all 147
all 148
all 149
all 150
all 151"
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
= 372 1
imp 519 95
all 520
imp 521 95
imp 522 95
imp 231 523
imp 524 95
imp 479 525
imp 526 95
imp 475 527
imp 528 95
imp 529 183
all 530
all 531
v n8
= 221 533
imp 534 95
all 535
imp 536 95
= 236 533
imp 538 95
all 539
imp 540 95
imp 537 541
= 221 237
imp 543 95
all 544
imp 545 95
imp 546 263
v n7
+ 548 0
= 549 533
imp 550 95
all 551
imp 552 95
+ 362 128
= 554 548
imp 553 555
+ 533 0
= 557 548
imp 558 95
all 559
imp 560 95
= 128 1
imp 561 562
+ 237 362
= 557 564
imp 565 95
all 566
imp 567 95
+ 548 8
+ 128 237
= 569 570
imp 568 571
+ 564 0
= 573 533
imp 574 95
all 575
imp 576 95
imp 577 452
+ 237 0
= 579 1
imp 580 95
all 581
imp 582 95
= 129 1
imp 583 584
= 5 237
imp 586 95
all 587
imp 588 95
imp 589 183
s 564
+ 591 0
+ 533 533
= 592 593
imp 594 95
all 595
imp 596 95
imp 597 280
imp 568 598
+ 237 237
= 221 600
imp 601 95
all 602
imp 603 95
imp 604 281
imp 583 605
= 579 533
imp 607 95
all 608
imp 609 95
= 129 564
imp 611 95
all 612
imp 613 95
= 114 1
imp 615 95
all 616
imp 617 95
= 28 564
imp 619 95
all 620
imp 621 95
= 11 1
imp 623 95
all 624
imp 625 95
= 592 533
imp 627 95
all 628
imp 629 95
= 113 570
imp 630 631
imp 546 293
= 113 20
s 548
+ 635 0
= 636 362
imp 637 95
all 638
imp 639 95
s 533
+ 641 0
= 642 548
imp 643 95
all 644
imp 645 95
= 128 113
imp 584 95
all 648
imp 649 95
+ 548 237
= 651 533
= 128 0
imp 653 95
imp 565 654
imp 652 655
imp 650 656
imp 647 657
imp 646 658
v n9
s 660
+ 661 0
= 662 533
imp 663 95
all 664
imp 665 95
= 237 8
= 28 1
imp 668 95
all 669
imp 670 95
+ 533 362
= 672 660
+ 660 0
+ 362 548
= 674 675
= 237 0
imp 677 95
imp 676 678
imp 673 679
imp 671 680
imp 667 681
imp 666 682
all 683
v n10
s 685
+ 686 0
= 687 660
imp 688 95
all 689
imp 690 95
+ 660 548
= 692 685
+ 685 0
+ 548 533
= 694 695
imp 696 282
imp 693 697
imp 671 698
imp 40 699
imp 691 700
all 701
all 702
v n11
s 704
+ 705 0
= 706 685
imp 707 95
all 708
imp 709 95
+ 685 113
= 711 704
+ 704 0
+ 113 660
= 713 714
imp 715 282
imp 712 716
imp 671 717
imp 40 718
imp 710 719
all 720
all 721
all 722
v n12
s 724
+ 725 0
= 726 237
imp 727 95
all 728
imp 729 95
+ 704 113
= 731 724
+ 724 0
+ 113 128
= 733 734
imp 735 282
imp 732 736
imp 671 737
imp 40 738
imp 730 739
all 740
all 741
all 742
all 743
s 362
+ 745 0
= 746 237
imp 747 95
all 748
imp 749 95
+ 237 113
v n13
= 751 752
+ 752 0
= 754 734
imp 755 282
imp 753 756
imp 671 757
imp 40 758
imp 750 759
all 760
all 761
all 762
all 763
all 764
= 751 362
+ 362 0
= 767 734
imp 768 282
imp 766 769
imp 671 770
imp 40 771
imp 750 772
all 773
all 774
all 775
all 776
all 777
all 778
+ 237 20
+ 780 1
+ 781 554
+ 782 569
+ 783 113
s 784
+ 785 0
= 786 784
imp 787 95
all 788
imp 789 95
+ 128 8
+ 791 1
+ 792 751
+ 793 767
+ 794 20
hyp
spec 173 795 796
+ 745 113
+ 798 20
+ 799 548
+ 800 570
+ 801 8
+ 802 0
= 803 784
imp 804 95
all 805
imp 806 95
= 786 802
imp 808 95
all 809
imp 810 95
+ 362 113
+ 812 1
+ 813 651
+ 533 20
+ 814 815
+ 816 128
s 817
+ 818 0
+ 635 128
+ 820 113
+ 821 533
+ 822 564
+ 823 20
= 819 824
imp 825 95
all 826
imp 827 95
+ 824 0
= 829 8
imp 830 95
all 831
imp 832 95
= 819 8
imp 834 95
all 835
imp 836 95
imp 833 837
imp 828 838
+ 548 128
+ 840 1
+ 841 672
+ 660 113
+ 842 843
+ 844 237
s 845
+ 846 0
= 847 20
imp 848 95
all 849
imp 850 95
= 847 8
imp 852 95
all 853
imp 854 95
imp 109 855
imp 851 856
all 857
+ 238 20
+ 859 8
+ 860 362
+ 861 734
+ 862 0
s 795
spec 126 864 796
spec 858 863 865
spec 839 795 866
+ 864 1
= 868 863
spec 809 1 796
+ 785 1
= 871 0
* 57 8
* 57 20
* 57 113
* 57 128
* 57 237
* 57 362
+ 878 57
+ 877 879
+ 876 880
+ 875 881
+ 874 882
+ 873 883
+ 61 884
= 0 802
= 802 0
+ 54 884
* 1 8
* 1 113
* 1 128
* 1 237
* 1 362
+ 893 1
+ 892 894
+ 891 895
+ 890 896
+ 355 897
+ 889 898
+ 61 899
+ 888 900
+ 884 899
= 902 884
+ 1 57
= 904 57
* 57 548
+ 906 57
+ 878 907
+ 877 908
+ 876 909
+ 875 910
+ 874 911
* 1 548
+ 913 1
+ 893 914
+ 892 915
+ 891 916
+ 890 917
+ 355 918
+ 912 919
= 920 912
+ 54 912
+ 61 919
+ 922 923
+ 61 912
= 924 925
imp 921 926
imp 905 927
* 57 533
+ 929 57
+ 906 930
+ 878 931
+ 877 932
+ 876 933
+ 875 934
* 1 533
+ 936 1
+ 913 937
+ 893 938
+ 892 939
+ 891 940
+ 890 941
+ 935 942
= 943 8
+ 54 935
+ 61 942
+ 945 946
+ 61 8
= 947 948
imp 944 949
imp 905 950
all 951
= 904 20
* 57 660
+ 954 57
+ 929 955
+ 906 956
+ 878 957
+ 877 958
+ 876 959
* 1 660
+ 961 1
+ 936 962
+ 913 963
+ 893 964
+ 892 965
+ 891 966
+ 960 967
= 968 8
+ 54 960
+ 61 967
+ 970 971
= 972 372
imp 969 973
imp 953 974
all 975
all 976
* 57 685
+ 978 57
+ 954 979
+ 929 980
+ 906 981
+ 878 982
+ 877 983
+ 984 113
= 985 8
+ 54 984
+ 61 113
+ 987 988
= 989 372
imp 986 990
imp 953 991
all 992
all 993
all 994
+ 54 128
+ 996 988
= 997 372
imp 366 998
imp 953 999
all 1000
all 1001
all 1002
all 1003
+ 1 237
= 1005 20
+ 996 370
= 1007 372
imp 366 1008
imp 1006 1009
all 1010
all 1011
all 1012
all 1013
all 1014
spec 381 1 796
spec 1015 57 1016
spec 1004 884 1017
spec 995 899 1018
spec 977 57 1019
spec 952 884 1020
spec 928 0 1021
spec 6 57 796
mp 905 1022 1023
+ 883 898
= 1025 883
+ 57 1
= 1027 57
+ 911 918
= 1029 911
+ 61 911
+ 54 918
+ 1031 1032
= 1033 1031
imp 1030 1034
imp 1028 1035
+ 934 941
= 1037 8
+ 61 934
+ 54 941
+ 1039 1040
= 1041 948
imp 1038 1042
imp 1028 1043
all 1044
= 1027 20
+ 959 966
= 1047 8
+ 61 959
+ 54 966
+ 1049 1050
= 1051 372
imp 1048 1052
imp 1046 1053
all 1054
all 1055
+ 983 113
= 1057 8
+ 61 983
+ 54 113
+ 1059 1060
= 1061 372
imp 1058 1062
imp 1046 1063
all 1064
all 1065
all 1066
+ 61 128
+ 1068 1060
= 1069 372
imp 366 1070
imp 1046 1071
all 1072
all 1073
all 1074
all 1075
+ 57 237
= 1077 20
+ 1068 370
= 1079 372
imp 366 1080
imp 1078 1081
all 1082
all 1083
all 1084
all 1085
all 1086
spec 381 57 796
spec 1087 1 1088
spec 1076 883 1089
spec 1067 898 1090
spec 1056 57 1091
spec 1045 883 1092
spec 1036 8 1093
spec 3 57 796
mp 1028 1094 1095
+ 882 897
= 1097 882
+ 910 917
= 1099 910
+ 61 910
+ 54 917
+ 1101 1102
= 1103 1101
imp 1100 1104
imp 1028 1105
+ 933 940
= 1107 8
+ 61 933
+ 54 940
+ 1109 1110
= 1111 948
imp 1108 1112
imp 1028 1113
all 1114
+ 958 965
= 1116 8
+ 61 958
+ 54 965
+ 1118 1119
= 1120 372
imp 1117 1121
imp 1046 1122
all 1123
all 1124
+ 982 113
= 1126 8
+ 61 982
+ 1128 1060
= 1129 372
imp 1127 1130
imp 1046 1131
all 1132
all 1133
all 1134
spec 1076 882 1089
spec 1135 897 1136
spec 1125 57 1137
spec 1115 882 1138
spec 1106 20 1139
mp 1028 1140 1095
+ 881 896
= 1142 881
+ 909 916
= 1144 909
+ 61 909
+ 54 916
+ 1146 1147
= 1148 1146
imp 1145 1149
imp 1028 1150
+ 932 939
= 1152 8
+ 61 932
+ 54 939
+ 1154 1155
= 1156 948
imp 1153 1157
imp 1028 1158
all 1159
+ 957 964
= 1161 8
+ 61 957
+ 54 964
+ 1163 1164
= 1165 372
imp 1162 1166
imp 1046 1167
all 1168
all 1169
+ 981 113
= 1171 8
+ 61 981
+ 1173 1060
= 1174 372
imp 1172 1175
imp 1046 1176
all 1177
all 1178
all 1179
spec 1076 881 1089
spec 1180 896 1181
spec 1170 57 1182
spec 1160 881 1183
spec 1151 113 1184
mp 1028 1185 1095
+ 880 895
= 1187 880
+ 908 915
= 1189 908
+ 61 908
+ 54 915
+ 1191 1192
= 1193 1191
imp 1190 1194
imp 1028 1195
+ 931 938
= 1197 8
+ 61 931
+ 54 938
+ 1199 1200
= 1201 948
imp 1198 1202
imp 1028 1203
all 1204
+ 956 963
= 1206 8
+ 61 956
+ 54 963
+ 1208 1209
= 1210 372
imp 1207 1211
imp 1046 1212
all 1213
all 1214
+ 980 113
= 1216 8
+ 61 980
+ 1218 1060
= 1219 372
imp 1217 1220
imp 1046 1221
all 1222
all 1223
all 1224
spec 1076 880 1089
spec 1225 895 1226
spec 1215 57 1227
spec 1205 880 1228
spec 1196 128 1229
mp 1028 1230 1095
+ 879 894
= 1232 879
+ 907 914
= 1234 907
+ 61 907
+ 54 914
+ 1236 1237
= 1238 1236
imp 1235 1239
imp 1028 1240
+ 930 937
= 1242 8
+ 61 930
+ 54 937
+ 1244 1245
= 1246 948
imp 1243 1247
imp 1028 1248
all 1249
+ 955 962
= 1251 8
+ 61 955
+ 54 962
+ 1253 1254
= 1255 372
imp 1252 1256
imp 1046 1257
all 1258
all 1259
+ 979 113
= 1261 8
+ 61 979
+ 1263 1060
= 1264 372
imp 1262 1265
imp 1046 1266
all 1267
all 1268
all 1269
spec 1076 879 1089
spec 1270 894 1271
spec 1260 57 1272
spec 1250 879 1273
spec 1241 237 1274
mp 1028 1275 1095
+ 61 57
+ 54 1
+ 1277 1278
= 1279 1277
imp 1028 1280
imp 1028 1281
= 1027 8
= 1279 948
imp 1283 1284
imp 1028 1285
all 1286
= 1279 372
imp 1283 1288
imp 1046 1289
all 1290
all 1291
+ 57 113
= 1293 8
+ 1277 1060
= 1295 372
imp 1294 1296
imp 1046 1297
all 1298
all 1299
all 1300
spec 1076 57 1089
spec 1301 1 1302
spec 1292 57 1303
spec 1287 57 1304
spec 1282 362 1305
mp 1028 1306 1095
mp 1028 1307 1095
mp 1233 1276 1308
mp 1188 1231 1309
mp 1143 1186 1310
mp 1098 1141 1311
mp 1026 1096 1312
mp 903 1024 1313
= 0 900
= 862 888
+ 889 912
= 801 1317
+ 1317 0
= 802 1319
imp 105 1320
imp 1318 1321
= 823 8
= 824 11
imp 281 1324
imp 1323 1325
all 1326
+ 641 237
+ 1328 128
+ 1329 660
+ 1330 675
= 1331 8
+ 1331 20
= 1333 11
imp 281 1334
imp 1332 1335
all 1336
all 1337
spec 351 862 796
spec 1338 0 1339
spec 1327 888 1340
spec 1322 900 1341
= 801 0
+ 891 880
+ 890 1344
+ 874 1345
+ 873 1346
+ 54 1347
+ 876 895
+ 875 1349
+ 355 1350
+ 889 1351
+ 54 1352
+ 1348 1353
+ 1347 1352
= 1355 884
+ 1 1
= 1357 1
+ 892 908
+ 891 1359
+ 875 1360
+ 874 1361
+ 877 915
+ 876 1363
+ 890 1364
+ 355 1365
+ 1362 1366
= 1367 912
+ 54 1362
+ 54 1366
+ 1369 1370
= 1371 922
imp 1368 1372
imp 1358 1373
+ 893 931
+ 892 1375
+ 876 1376
+ 875 1377
+ 878 938
+ 877 1379
+ 891 1380
+ 890 1381
+ 1378 1382
= 1383 8
+ 54 1378
+ 54 1382
+ 1385 1386
+ 54 8
= 1387 1388
imp 1384 1389
imp 1358 1390
all 1391
= 1357 20
+ 913 956
+ 893 1394
+ 877 1395
+ 876 1396
+ 906 963
+ 878 1398
+ 892 1399
+ 891 1400
+ 1397 1401
= 1402 8
+ 54 1397
+ 54 1401
+ 1404 1405
= 1406 372
imp 1403 1407
imp 1393 1408
all 1409
all 1410
+ 936 980
+ 913 1412
+ 878 1413
+ 877 1414
+ 1415 113
= 1416 8
+ 54 1415
+ 1418 1060
= 1419 372
imp 1417 1420
imp 1393 1421
all 1422
all 1423
all 1424
+ 996 1060
= 1426 372
imp 366 1427
imp 1393 1428
all 1429
all 1430
all 1431
all 1432
spec 1015 1 1016
spec 1433 1347 1434
spec 1425 1352 1435
spec 1411 1 1436
spec 1392 884 1437
spec 1374 0 1438
spec 3 1 796
mp 1358 1439 1440
+ 1346 1351
= 1442 883
+ 1361 1365
= 1444 911
+ 61 1361
+ 54 1365
+ 1446 1447
= 1448 1031
imp 1445 1449
imp 1028 1450
+ 1377 1381
= 1452 8
+ 61 1377
+ 54 1381
+ 1454 1455
= 1456 948
imp 1453 1457
imp 1028 1458
all 1459
+ 1396 1400
= 1461 8
+ 61 1396
+ 54 1400
+ 1463 1464
= 1465 372
imp 1462 1466
imp 1046 1467
all 1468
all 1469
+ 1414 113
= 1471 8
+ 61 1414
+ 1473 1060
= 1474 372
imp 1472 1475
imp 1046 1476
all 1477
all 1478
all 1479
spec 1076 1346 1089
spec 1480 1351 1481
spec 1470 57 1482
spec 1460 883 1483
spec 1451 8 1484
mp 1028 1485 1095
+ 1345 1350
= 1487 882
+ 1360 1364
= 1489 910
+ 61 1360
+ 54 1364
+ 1491 1492
= 1493 1101
imp 1490 1494
imp 1028 1495
+ 1376 1380
= 1497 8
+ 61 1376
+ 54 1380
+ 1499 1500
= 1501 948
imp 1498 1502
imp 1028 1503
all 1504
+ 1395 1399
= 1506 8
+ 61 1395
+ 54 1399
+ 1508 1509
= 1510 372
imp 1507 1511
imp 1046 1512
all 1513
all 1514
+ 1413 113
= 1516 8
+ 61 1413
+ 1518 1060
= 1519 372
imp 1517 1520
imp 1046 1521
all 1522
all 1523
all 1524
spec 1076 1345 1089
spec 1525 1350 1526
spec 1515 57 1527
spec 1505 882 1528
spec 1496 20 1529
mp 1028 1530 1095
+ 1344 1349
= 1532 881
+ 1359 1363
= 1534 909
+ 54 1359
+ 61 1363
+ 1536 1537
= 1538 1146
imp 1535 1539
imp 905 1540
+ 1375 1379
= 1542 8
+ 54 1375
+ 61 1379
+ 1544 1545
= 1546 948
imp 1543 1547
imp 905 1548
all 1549
+ 1394 1398
= 1551 8
+ 54 1394
+ 61 1398
+ 1553 1554
= 1555 372
imp 1552 1556
imp 953 1557
all 1558
all 1559
+ 1412 113
= 1561 8
+ 54 1412
+ 1563 988
= 1564 372
imp 1562 1565
imp 953 1566
all 1567
all 1568
all 1569
spec 1004 1344 1017
spec 1570 1349 1571
spec 1560 57 1572
spec 1550 881 1573
spec 1541 113 1574
mp 905 1575 1023
+ 54 908
+ 61 915
+ 1577 1578
= 1579 1191
imp 1190 1580
imp 905 1581
+ 54 931
+ 61 938
+ 1583 1584
= 1585 948
imp 1198 1586
imp 905 1587
all 1588
+ 54 956
+ 61 963
+ 1590 1591
= 1592 372
imp 1207 1593
imp 953 1594
all 1595
all 1596
+ 54 980
+ 1598 988
= 1599 372
imp 1217 1600
imp 953 1601
all 1602
all 1603
all 1604
spec 1004 880 1017
spec 1605 895 1606
spec 1597 57 1607
spec 1589 880 1608
spec 1582 128 1609
mp 905 1610 1023
mp 1188 1611 1309
mp 1533 1576 1612
mp 1488 1531 1613
mp 1443 1486 1614
mp 1356 1441 1615
= 734 1353
= 861 1348
+ 889 1362
= 800 1619
= 570 0
+ 1619 0
= 801 1622
imp 1621 1623
imp 1620 1624
= 822 8
= 564 0
= 823 11
imp 1627 1628
imp 1626 1629
all 1630
= 1330 8
+ 1330 20
= 1633 11
imp 281 1634
imp 1632 1635
all 1636
all 1637
spec 351 861 796
spec 1638 734 1639
spec 1631 1348 1640
spec 1625 1353 1641
= 800 0
+ 893 57
+ 877 1644
+ 891 1645
+ 890 1646
+ 874 1647
+ 873 1648
+ 54 1649
+ 878 1
+ 892 1651
+ 891 1652
+ 890 1653
+ 355 1654
+ 889 1655
+ 54 1656
+ 1650 1657
+ 1649 1656
= 1659 1347
+ 913 57
+ 878 1661
+ 892 1662
+ 891 1663
+ 875 1664
+ 874 1665
+ 906 1
+ 893 1667
+ 892 1668
+ 891 1669
+ 890 1670
+ 355 1671
+ 1666 1672
= 1673 1362
+ 54 1666
+ 54 1672
+ 1675 1676
= 1677 1369
imp 1674 1678
imp 1358 1679
+ 936 57
+ 906 1681
+ 893 1682
+ 892 1683
+ 876 1684
+ 875 1685
+ 929 1
+ 913 1687
+ 893 1688
+ 892 1689
+ 891 1690
+ 890 1691
+ 1686 1692
= 1693 8
+ 54 1686
+ 54 1692
+ 1695 1696
= 1697 1388
imp 1694 1698
imp 1358 1699
all 1700
+ 961 57
+ 929 1702
+ 913 1703
+ 893 1704
+ 877 1705
+ 876 1706
+ 954 1
+ 936 1708
+ 913 1709
+ 893 1710
+ 892 1711
+ 891 1712
+ 1707 1713
= 1714 8
+ 54 1707
+ 54 1713
+ 1716 1717
= 1718 372
imp 1715 1719
imp 1393 1720
all 1721
all 1722
* 1 685
+ 1724 57
+ 954 1725
+ 936 1726
+ 913 1727
+ 878 1728
+ 877 1729
+ 1730 113
= 1731 8
+ 54 1730
+ 1733 1060
= 1734 372
imp 1732 1735
imp 1393 1736
all 1737
all 1738
all 1739
spec 1433 1649 1434
spec 1740 1656 1741
spec 1723 1 1742
spec 1701 1347 1743
spec 1680 0 1744
mp 1358 1745 1440
+ 1648 1655
= 1747 1346
+ 1665 1671
= 1749 1361
+ 61 1665
+ 54 1671
+ 1751 1752
= 1753 1446
imp 1750 1754
imp 1028 1755
+ 1685 1691
= 1757 8
+ 61 1685
+ 54 1691
+ 1759 1760
= 1761 948
imp 1758 1762
imp 1028 1763
all 1764
+ 1706 1712
= 1766 8
+ 61 1706
+ 54 1712
+ 1768 1769
= 1770 372
imp 1767 1771
imp 1046 1772
all 1773
all 1774
+ 1729 113
= 1776 8
+ 61 1729
+ 1778 1060
= 1779 372
imp 1777 1780
imp 1046 1781
all 1782
all 1783
all 1784
spec 1076 1648 1089
spec 1785 1655 1786
spec 1775 57 1787
spec 1765 1346 1788
spec 1756 8 1789
mp 1028 1790 1095
+ 1647 1654
= 1792 1345
+ 1664 1670
= 1794 1360
+ 61 1664
+ 54 1670
+ 1796 1797
= 1798 1491
imp 1795 1799
imp 1028 1800
+ 1684 1690
= 1802 8
+ 61 1684
+ 54 1690
+ 1804 1805
= 1806 948
imp 1803 1807
imp 1028 1808
all 1809
+ 1705 1711
= 1811 8
+ 61 1705
+ 54 1711
+ 1813 1814
= 1815 372
imp 1812 1816
imp 1046 1817
all 1818
all 1819
+ 1728 113
= 1821 8
+ 61 1728
+ 1823 1060
= 1824 372
imp 1822 1825
imp 1046 1826
all 1827
all 1828
all 1829
spec 1076 1647 1089
spec 1830 1654 1831
spec 1820 57 1832
spec 1810 1345 1833
spec 1801 20 1834
mp 1028 1835 1095
+ 1646 1653
= 1837 1344
+ 1663 1669
= 1839 1359
+ 54 1663
+ 54 1669
+ 1841 1842
= 1843 1536
imp 1840 1844
imp 1358 1845
+ 1683 1689
= 1847 8
+ 54 1683
+ 54 1689
+ 1849 1850
= 1851 1388
imp 1848 1852
imp 1358 1853
all 1854
+ 1704 1710
= 1856 8
+ 54 1704
+ 54 1710
+ 1858 1859
= 1860 372
imp 1857 1861
imp 1393 1862
all 1863
all 1864
+ 1727 113
= 1866 8
+ 54 1727
+ 1868 1060
= 1869 372
imp 1867 1870
imp 1393 1871
all 1872
all 1873
all 1874
spec 1433 1646 1434
spec 1875 1653 1876
spec 1865 1 1877
spec 1855 1344 1878
spec 1846 113 1879
mp 1358 1880 1440
+ 1645 1652
= 1882 880
+ 1662 1668
= 1884 908
+ 54 1662
+ 54 1668
+ 1886 1887
= 1888 1577
imp 1885 1889
imp 1358 1890
+ 1682 1688
= 1892 8
+ 54 1682
+ 54 1688
+ 1894 1895
= 1896 1388
imp 1893 1897
imp 1358 1898
all 1899
+ 1703 1709
= 1901 8
+ 54 1703
+ 54 1709
+ 1903 1904
= 1905 372
imp 1902 1906
imp 1393 1907
all 1908
all 1909
+ 1726 113
= 1911 8
+ 54 1726
+ 1913 1060
= 1914 372
imp 1912 1915
imp 1393 1916
all 1917
all 1918
all 1919
spec 1433 1645 1434
spec 1920 1652 1921
spec 1910 1 1922
spec 1900 880 1923
spec 1891 128 1924
mp 1358 1925 1440
+ 1644 1651
= 1927 879
+ 1661 1667
= 1929 907
+ 61 1661
+ 54 1667
+ 1931 1932
= 1933 1236
imp 1930 1934
imp 1028 1935
+ 1681 1687
= 1937 8
+ 61 1681
+ 54 1687
+ 1939 1940
= 1941 948
imp 1938 1942
imp 1028 1943
all 1944
+ 1702 1708
= 1946 8
+ 61 1702
+ 54 1708
+ 1948 1949
= 1950 372
imp 1947 1951
imp 1046 1952
all 1953
all 1954
+ 1725 113
= 1956 8
+ 61 1725
+ 1958 1060
= 1959 372
imp 1957 1960
imp 1046 1961
all 1962
all 1963
all 1964
spec 1076 1644 1089
spec 1965 1651 1966
spec 1955 57 1967
spec 1945 879 1968
spec 1936 237 1969
mp 1028 1970 1095
+ 54 57
+ 61 1
+ 1972 1973
= 1974 1277
imp 1028 1975
imp 905 1976
= 1974 948
imp 1283 1978
imp 905 1979
all 1980
= 1974 372
imp 1283 1982
imp 953 1983
all 1984
all 1985
+ 1972 988
= 1987 372
imp 1294 1988
imp 953 1989
all 1990
all 1991
all 1992
spec 1004 57 1017
spec 1993 1 1994
spec 1986 57 1995
spec 1981 57 1996
spec 1977 362 1997
mp 905 1998 1023
mp 1028 1999 1095
mp 1928 1971 2000
mp 1883 1926 2001
mp 1838 1881 2002
mp 1793 1836 2003
mp 1748 1791 2004
mp 1660 1746 2005
= 362 1657
= 860 1650
+ 889 1666
= 799 2009
= 548 0
+ 2009 0
= 800 2012
imp 2011 2013
imp 2010 2014
= 821 8
= 533 0
= 822 11
imp 2017 2018
imp 2016 2019
all 2020
= 1329 8
+ 1329 20
= 2023 11
imp 281 2024
imp 2022 2025
all 2026
all 2027
spec 351 860 796
spec 2028 362 2029
spec 2021 1650 2030
spec 2015 1657 2031
= 799 0
+ 889 1648
+ 54 2034
+ 873 898
+ 54 2036
+ 2035 2037
+ 2034 2036
= 2039 1649
+ 355 1665
+ 874 918
+ 2041 2042
= 2043 1666
+ 54 2041
+ 54 2042
+ 2045 2046
= 2047 1675
imp 2044 2048
imp 1358 2049
+ 890 1685
+ 875 941
+ 2051 2052
= 2053 8
+ 54 2051
+ 54 2052
+ 2055 2056
= 2057 1388
imp 2054 2058
imp 1358 2059
all 2060
+ 891 1706
+ 876 966
+ 2062 2063
= 2064 8
+ 54 2062
+ 54 2063
+ 2066 2067
= 2068 372
imp 2065 2069
imp 1393 2070
all 2071
all 2072
+ 892 1729
+ 2074 113
= 2075 8
+ 54 2074
+ 2077 1060
= 2078 372
imp 2076 2079
imp 1393 2080
all 2081
all 2082
all 2083
spec 1433 2034 1434
spec 2084 2036 2085
spec 2073 1 2086
spec 2061 1649 2087
spec 2050 0 2088
mp 1358 2089 1440
+ 1648 898
= 2091 1648
+ 1665 918
= 2093 1665
+ 54 1665
+ 61 918
+ 2095 2096
= 2097 1751
imp 2094 2098
imp 905 2099
+ 1685 941
= 2101 8
+ 54 1685
+ 61 941
+ 2103 2104
= 2105 948
imp 2102 2106
imp 905 2107
all 2108
+ 1706 966
= 2110 8
+ 54 1706
+ 61 966
+ 2112 2113
= 2114 372
imp 2111 2115
imp 953 2116
all 2117
all 2118
+ 54 1729
+ 2120 988
= 2121 372
imp 1777 2122
imp 953 2123
all 2124
all 2125
all 2126
spec 1004 1648 1017
spec 2127 898 2128
spec 2119 57 2129
spec 2109 1648 2130
spec 2100 8 2131
mp 905 2132 1023
+ 1647 897
= 2134 1647
+ 1664 917
= 2136 1664
+ 1796 1102
= 2138 1796
imp 2137 2139
imp 1028 2140
+ 1684 940
= 2142 8
+ 1804 1110
= 2144 948
imp 2143 2145
imp 1028 2146
all 2147
+ 1705 965
= 2149 8
+ 1813 1119
= 2151 372
imp 2150 2152
imp 1046 2153
all 2154
all 2155
spec 1830 897 1831
spec 2156 57 2157
spec 2148 1647 2158
spec 2141 20 2159
mp 1028 2160 1095
+ 1646 896
= 2162 1646
+ 1663 916
= 2164 1663
+ 1841 1147
= 2166 1841
imp 2165 2167
imp 1358 2168
+ 1683 939
= 2170 8
+ 1849 1155
= 2172 1388
imp 2171 2173
imp 1358 2174
all 2175
+ 1704 964
= 2177 8
+ 1858 1164
= 2179 372
imp 2178 2180
imp 1393 2181
all 2182
all 2183
spec 1875 896 1876
spec 2184 1 2185
spec 2176 1646 2186
spec 2169 113 2187
mp 1358 2188 1440
+ 1645 895
= 2190 1645
+ 1662 915
= 2192 1662
+ 1886 1192
= 2194 1886
imp 2193 2195
imp 1358 2196
+ 1682 938
= 2198 8
+ 1894 1200
= 2200 1388
imp 2199 2201
imp 1358 2202
all 2203
+ 1703 963
= 2205 8
+ 1903 1209
= 2207 372
imp 2206 2208
imp 1393 2209
all 2210
all 2211
spec 1920 895 1921
spec 2212 1 2213
spec 2204 1645 2214
spec 2197 128 2215
mp 1358 2216 1440
+ 1644 894
= 2218 1644
+ 1661 914
= 2220 1661
+ 1931 1237
= 2222 1931
imp 2221 2223
imp 1028 2224
+ 1681 937
= 2226 8
+ 1939 1245
= 2228 948
imp 2227 2229
imp 1028 2230
all 2231
+ 1702 962
= 2233 8
+ 1948 1254
= 2235 372
imp 2234 2236
imp 1046 2237
all 2238
all 2239
spec 1965 894 1966
spec 2240 57 2241
spec 2232 1644 2242
spec 2225 237 2243
mp 1028 2244 1095
+ 1972 1278
= 2246 1972
imp 1028 2247
imp 1358 2248
= 2246 1388
imp 1283 2250
imp 1358 2251
all 2252
= 2246 372
imp 1283 2254
imp 1393 2255
all 2256
all 2257
+ 1972 1060
= 2259 372
imp 1294 2260
imp 1393 2261
all 2262
all 2263
all 2264
spec 1433 57 1434
spec 2265 1 2266
spec 2258 1 2267
spec 2253 57 2268
spec 2249 362 2269
mp 1358 2270 1440
mp 1028 2271 1095
mp 2219 2245 2272
mp 2191 2217 2273
mp 2163 2189 2274
mp 2135 2161 2275
mp 2092 2133 2276
mp 2040 2090 2277
= 8 2037
= 859 2035
+ 889 2041
= 798 2281
+ 2281 0
= 799 2283
imp 281 2284
imp 2282 2285
= 820 8
= 113 0
= 821 11
imp 2288 2289
imp 2287 2290
all 2291
= 1328 8
+ 1328 20
= 2294 11
imp 281 2295
imp 2293 2296
all 2297
all 2298
spec 351 859 796
spec 2299 8 2300
spec 2292 2035 2301
spec 2286 2037 2302
= 798 0
+ 355 1647
+ 889 2305
+ 54 2306
+ 874 897
+ 889 2308
+ 54 2309
+ 2307 2310
+ 2306 2309
= 2312 2034
+ 890 1664
+ 355 2314
+ 875 917
+ 355 2316
+ 2315 2317
= 2318 2041
+ 54 2315
+ 54 2317
+ 2320 2321
= 2322 2045
imp 2319 2323
imp 1358 2324
+ 891 1684
+ 890 2326
+ 876 940
+ 890 2328
+ 2327 2329
= 2330 8
+ 54 2327
+ 54 2329
+ 2332 2333
= 2334 1388
imp 2331 2335
imp 1358 2336
all 2337
+ 892 1705
+ 891 2339
+ 877 965
+ 891 2341
+ 2340 2342
= 2343 8
+ 54 2340
+ 54 2342
+ 2345 2346
= 2347 372
imp 2344 2348
imp 1393 2349
all 2350
all 2351
+ 893 1728
+ 892 2353
+ 2354 113
= 2355 8
+ 54 2354
+ 2357 1060
= 2358 372
imp 2356 2359
imp 1393 2360
all 2361
all 2362
all 2363
spec 1433 2306 1434
spec 2364 2309 2365
spec 2352 1 2366
spec 2338 2034 2367
spec 2325 0 2368
mp 1358 2369 1440
+ 2305 2308
= 2371 1648
+ 2314 2316
= 2373 1665
+ 54 2314
+ 54 2316
+ 2375 2376
= 2377 2095
imp 2374 2378
imp 1358 2379
+ 2326 2328
= 2381 8
+ 54 2326
+ 54 2328
+ 2383 2384
= 2385 1388
imp 2382 2386
imp 1358 2387
all 2388
+ 2339 2341
= 2390 8
+ 54 2339
+ 54 2341
+ 2392 2393
= 2394 372
imp 2391 2395
imp 1393 2396
all 2397
all 2398
+ 2353 113
= 2400 8
+ 54 2353
+ 2402 1060
= 2403 372
imp 2401 2404
imp 1393 2405
all 2406
all 2407
all 2408
spec 1433 2305 1434
spec 2409 2308 2410
spec 2399 1 2411
spec 2389 1648 2412
spec 2380 8 2413
mp 1358 2414 1440
+ 54 1664
+ 61 917
+ 2416 2417
= 2418 1796
imp 2137 2419
imp 905 2420
+ 54 1684
+ 61 940
+ 2422 2423
= 2424 948
imp 2143 2425
imp 905 2426
all 2427
+ 54 1705
+ 61 965
+ 2429 2430
= 2431 372
imp 2150 2432
imp 953 2433
all 2434
all 2435
+ 54 1728
+ 2437 988
= 2438 372
imp 1822 2439
imp 953 2440
all 2441
all 2442
all 2443
spec 1004 1647 1017
spec 2444 897 2445
spec 2436 57 2446
spec 2428 1647 2447
spec 2421 20 2448
mp 905 2449 1023
mp 2135 2450 2275
mp 2372 2415 2451
mp 2313 2370 2452
= 20 2310
= 238 2307
+ 889 2315
= 745 2456
+ 2456 0
= 798 2458
imp 2288 2459
imp 2457 2460
= 635 8
= 820 11
imp 653 2463
imp 2462 2464
all 2465
= 641 8
+ 641 20
= 2468 11
imp 281 2469
imp 2467 2470
all 2471
all 2472
spec 351 238 796
spec 2473 20 2474
spec 2466 2307 2475
spec 2461 2310 2476
= 745 0
+ 57 362
= 2479 0
+ 892 1644
+ 891 2481
+ 890 2482
+ 355 2483
+ 889 2484
+ 54 2485
+ 877 894
+ 891 2487
+ 890 2488
+ 355 2489
+ 889 2490
+ 54 2491
+ 2486 2492
+ 2485 2491
= 2494 2306
+ 893 1661
+ 892 2496
+ 891 2497
+ 890 2498
+ 355 2499
+ 878 914
+ 892 2501
+ 891 2502
+ 890 2503
+ 355 2504
+ 2500 2505
= 2506 2315
+ 54 2500
+ 54 2505
+ 2508 2509
= 2510 2320
imp 2507 2511
imp 1358 2512
+ 913 1681
+ 893 2514
+ 892 2515
+ 891 2516
+ 890 2517
+ 906 937
+ 893 2519
+ 892 2520
+ 891 2521
+ 890 2522
+ 2518 2523
= 2524 8
+ 54 2518
+ 54 2523
+ 2526 2527
= 2528 1388
imp 2525 2529
imp 1358 2530
all 2531
+ 936 1702
+ 913 2533
+ 893 2534
+ 892 2535
+ 891 2536
+ 929 962
+ 913 2538
+ 893 2539
+ 892 2540
+ 891 2541
+ 2537 2542
= 2543 8
+ 54 2537
+ 54 2542
+ 2545 2546
= 2547 372
imp 2544 2548
imp 1393 2549
all 2550
all 2551
+ 961 1725
+ 936 2553
+ 913 2554
+ 893 2555
+ 892 2556
+ 2557 113
= 2558 8
+ 54 2557
+ 2560 1060
= 2561 372
imp 2559 2562
imp 1393 2563
all 2564
all 2565
all 2566
spec 1433 2485 1434
spec 2567 2491 2568
spec 2552 1 2569
spec 2532 2306 2570
spec 2513 0 2571
mp 1358 2572 1440
+ 2484 2490
= 2574 2305
+ 2499 2504
= 2576 2314
+ 54 2499
+ 54 2504
+ 2578 2579
= 2580 2375
imp 2577 2581
imp 1358 2582
+ 2517 2522
= 2584 8
+ 54 2517
+ 54 2522
+ 2586 2587
= 2588 1388
imp 2585 2589
imp 1358 2590
all 2591
+ 2536 2541
= 2593 8
+ 54 2536
+ 54 2541
+ 2595 2596
= 2597 372
imp 2594 2598
imp 1393 2599
all 2600
all 2601
+ 2556 113
= 2603 8
+ 54 2556
+ 2605 1060
= 2606 372
imp 2604 2607
imp 1393 2608
all 2609
all 2610
all 2611
spec 1433 2484 1434
spec 2612 2490 2613
spec 2602 1 2614
spec 2592 2305 2615
spec 2583 8 2616
mp 1358 2617 1440
+ 2483 2489
= 2619 1647
+ 2498 2503
= 2621 1664
+ 54 2498
+ 54 2503
+ 2623 2624
= 2625 2416
imp 2622 2626
imp 1358 2627
+ 2516 2521
= 2629 8
+ 54 2516
+ 54 2521
+ 2631 2632
= 2633 1388
imp 2630 2634
imp 1358 2635
all 2636
+ 2535 2540
= 2638 8
+ 54 2535
+ 54 2540
+ 2640 2641
= 2642 372
imp 2639 2643
imp 1393 2644
all 2645
all 2646
+ 2555 113
= 2648 8
+ 54 2555
+ 2650 1060
= 2651 372
imp 2649 2652
imp 1393 2653
all 2654
all 2655
all 2656
spec 1433 2483 1434
spec 2657 2489 2658
spec 2647 1 2659
spec 2637 1647 2660
spec 2628 20 2661
mp 1358 2662 1440
+ 2482 2488
= 2664 1646
+ 2497 2502
= 2666 1663
+ 54 2497
+ 54 2502
+ 2668 2669
= 2670 1841
imp 2667 2671
imp 1358 2672
+ 2515 2520
= 2674 8
+ 54 2515
+ 54 2520
+ 2676 2677
= 2678 1388
imp 2675 2679
imp 1358 2680
all 2681
+ 2534 2539
= 2683 8
+ 54 2534
+ 54 2539
+ 2685 2686
= 2687 372
imp 2684 2688
imp 1393 2689
all 2690
all 2691
+ 2554 113
= 2693 8
+ 54 2554
+ 2695 1060
= 2696 372
imp 2694 2697
imp 1393 2698
all 2699
all 2700
all 2701
spec 1433 2482 1434
spec 2702 2488 2703
spec 2692 1 2704
spec 2682 1646 2705
spec 2673 113 2706
mp 1358 2707 1440
+ 2481 2487
= 2709 1645
+ 2496 2501
= 2711 1662
+ 54 2496
+ 54 2501
+ 2713 2714
= 2715 1886
imp 2712 2716
imp 1358 2717
+ 2514 2519
= 2719 8
+ 54 2514
+ 54 2519
+ 2721 2722
= 2723 1388
imp 2720 2724
imp 1358 2725
all 2726
+ 2533 2538
= 2728 8
+ 54 2533
+ 54 2538
+ 2730 2731
= 2732 372
imp 2729 2733
imp 1393 2734
all 2735
all 2736
+ 2553 113
= 2738 8
+ 54 2553
+ 2740 1060
= 2741 372
imp 2739 2742
imp 1393 2743
all 2744
all 2745
all 2746
spec 1433 2481 1434
spec 2747 2487 2748
spec 2737 1 2749
spec 2727 1645 2750
spec 2718 128 2751
mp 1358 2752 1440
+ 54 1661
+ 61 914
+ 2754 2755
= 2756 1931
imp 2221 2757
imp 905 2758
+ 54 1681
+ 61 937
+ 2760 2761
= 2762 948
imp 2227 2763
imp 905 2764
all 2765
+ 54 1702
+ 61 962
+ 2767 2768
= 2769 372
imp 2234 2770
imp 953 2771
all 2772
all 2773
+ 54 1725
+ 2775 988
= 2776 372
imp 1957 2777
imp 953 2778
all 2779
all 2780
all 2781
spec 1004 1644 1017
spec 2782 894 2783
spec 2774 57 2784
spec 2766 1644 2785
spec 2759 237 2786
mp 905 2787 1023
mp 2219 2788 2272
mp 2710 2753 2789
mp 2665 2708 2790
mp 2620 2663 2791
mp 2575 2618 2792
mp 2495 2573 2793
= 237 2492
= 57 2486
+ 889 2500
= 57 2797
= 362 0
+ 2797 0
= 2479 2800
imp 2799 2801
imp 2798 2802
= 57 8
+ 57 548
= 2805 11
imp 2011 2806
imp 2804 2807
all 2808
+ 57 20
= 2810 11
imp 281 2811
imp 2804 2812
all 2813
all 2814
spec 351 57 796
spec 2815 237 2816
spec 2809 2486 2817
spec 2803 2492 2818
= 57 2485
= 57 0
+ 889 0
= 57 2822
imp 2821 2823
spec 360 0 796
spec 359 57 2825
spec 2824 2485 2826
= 57 2484
= 57 356
imp 2821 2829
+ 890 0
= 8 2831
imp 105 2832
all 2833
spec 360 8 796
spec 2834 57 2835
spec 2830 2484 2836
= 57 2483
= 57 2831
imp 2821 2839
+ 891 0
= 8 2841
imp 105 2842
all 2843
spec 360 20 796
spec 2844 57 2845
spec 2840 2483 2846
= 57 2482
= 57 2841
imp 2821 2849
+ 892 0
= 8 2851
imp 105 2852
all 2853
spec 360 113 796
spec 2854 57 2855
spec 2850 2482 2856
= 57 2481
= 57 2851
imp 2821 2859
+ 893 0
= 8 2861
imp 105 2862
all 2863
spec 360 128 796
spec 2864 57 2865
spec 2860 2481 2866
= 57 1644
= 57 2861
imp 2821 2869
+ 913 0
= 8 2871
imp 105 2872
all 2873
spec 360 237 796
spec 2874 57 2875
spec 2870 1644 2876
= 57 57
= 57 2871
imp 2821 2879
+ 936 0
= 8 2881
imp 105 2882
all 2883
spec 360 362 796
spec 2884 57 2885
spec 2880 57 2886
refl 57
law 2888
mp 2878 2887 2889
mp 2868 2877 2890
mp 2858 2867 2891
mp 2848 2857 2892
mp 2838 2847 2893
mp 2828 2837 2894
mp 2820 2827 2895
mp 2796 2819 2896
+ 889 2505
= 0 2898
= 2898 0
spec 6 237 796
+ 1 2491
+ 1 2505
= 2903 5
= 2505 0
+ 1 2490
+ 1 2504
= 2907 5
= 2504 0
+ 1 2489
+ 1 2503
= 2911 5
= 2503 0
+ 1 2488
+ 1 2502
= 2915 5
= 2502 0
+ 1 2487
+ 1 2501
= 2919 5
= 2501 0
+ 237 1
add0 237
law 2923
+ 237 894
+ 362 914
= 2926 767
= 914 0
add0 1
law 2929
= 914 2
spec 55 362 796
refl 894
law 2933
subst 2931 893 1 2932 2934
subst 2928 1357 1 2930 2935
refl 2925
law 2937
subst 2927 894 1 2936 2938
+ 0 914
= 2501 2940
spec 62 237 796
refl 2487
law 2943
subst 2941 877 237 2942 2944
subst 2921 2925 2922 2939 2945
subst 2921 2922 237 2924 2946
refl 2918
law 2948
subst 2920 2487 237 2947 2949
+ 0 2501
= 2502 2951
spec 55 128 796
refl 2488
law 2954
subst 2952 891 1 2953 2955
subst 2917 2918 1005 2950 2956
subst 2917 1005 237 2901 2957
refl 2914
law 2959
subst 2916 2488 237 2958 2960
+ 0 2502
= 2503 2962
spec 55 113 796
refl 2489
law 2965
subst 2963 890 1 2964 2966
subst 2913 2914 1005 2961 2967
subst 2913 1005 237 2901 2968
refl 2910
law 2970
subst 2912 2489 237 2969 2971
+ 0 2503
= 2504 2973
spec 55 20 796
refl 2490
law 2976
subst 2974 355 1 2975 2977
subst 2909 2910 1005 2972 2978
subst 2909 1005 237 2901 2979
refl 2906
law 2981
subst 2908 2490 237 2980 2982
+ 0 2504
= 2505 2984
spec 55 8 796
refl 2491
law 2987
subst 2985 889 1 2986 2988
subst 2905 2906 1005 2983 2989
subst 2905 1005 237 2901 2990
refl 2902
law 2992
subst 2904 2491 237 2991 2993
+ 0 2505
= 2898 2995
spec 55 0 796
refl 2492
law 2998
subst 2996 54 1 2997 2999
subst 2900 2902 1005 2994 3000
subst 2900 1005 237 2901 3001
subst 2899 2492 237 3002 2999
mp 2795 2897 3003
subst 2480 2493 2307 2794 3004
spec 353 237 796
subst 2478 1077 2307 3005 3006
mp 2455 2477 3007
+ 889 2317
= 0 3009
= 3009 0
+ 1 20
spec 6 20 796
+ 1 2309
+ 1 2317
= 3015 5
= 2317 0
+ 1 2308
+ 1 2316
= 3019 5
= 2316 0
+ 20 1
add0 20
law 3023
+ 20 897
+ 113 917
= 3026 114
= 917 0
+ 1 896
+ 1 916
= 3030 5
= 916 0
+ 1 895
+ 1 915
= 3034 5
= 915 0
+ 1 894
+ 1 914
= 3038 5
refl 3037
law 3040
subst 3039 894 1 2936 3041
= 915 2940
spec 55 237 796
refl 895
law 3045
subst 3043 892 1 3044 3046
subst 3036 3037 1357 3042 3047
subst 3036 1357 1 2930 3048
refl 3033
law 3050
subst 3035 895 1 3049 3051
+ 0 915
= 916 3053
refl 896
law 3055
subst 3054 891 1 2953 3056
subst 3032 3033 1357 3052 3057
subst 3032 1357 1 2930 3058
refl 3029
law 3060
subst 3031 896 1 3059 3061
+ 0 916
= 917 3063
refl 897
law 3065
subst 3064 890 1 2964 3066
subst 3028 3029 1357 3062 3067
subst 3028 1357 1 2930 3068
refl 3025
law 3070
subst 3027 897 1 3069 3071
+ 0 917
= 2316 3073
spec 62 20 796
refl 2308
law 3076
subst 3074 874 20 3075 3077
subst 3021 3025 3022 3072 3078
subst 3021 3022 20 3024 3079
refl 3018
law 3081
subst 3020 2308 20 3080 3082
+ 0 2316
= 2317 3084
refl 2309
law 3086
subst 3085 889 1 2986 3087
subst 3017 3018 3012 3083 3088
subst 3017 3012 20 3013 3089
refl 3014
law 3091
subst 3016 2309 20 3090 3092
+ 0 2317
= 3009 3094
refl 2310
law 3096
subst 3095 54 1 2997 3097
subst 3011 3014 3012 3093 3098
subst 3011 3012 20 3013 3099
subst 3010 2310 20 3100 3097
mp 2454 3008 3101
subst 2304 2311 2035 2453 3102
mp 2280 2303 3103
+ 889 2042
= 0 3105
= 3105 0
+ 1 8
spec 6 8 796
+ 1 2036
+ 1 2042
= 3111 5
= 2042 0
+ 8 1
add0 8
law 3115
+ 8 898
+ 20 918
= 3118 28
= 918 0
+ 1 897
+ 1 917
= 3122 5
refl 3121
law 3124
subst 3123 897 1 3069 3125
= 918 3073
refl 898
law 3128
subst 3127 355 1 2975 3129
subst 3120 3121 1357 3126 3130
subst 3120 1357 1 2930 3131
refl 3117
law 3133
subst 3119 898 1 3132 3134
+ 0 918
= 2042 3136
spec 62 8 796
refl 2036
law 3139
subst 3137 873 8 3138 3140
subst 3113 3117 3114 3135 3141
subst 3113 3114 8 3116 3142
refl 3110
law 3144
subst 3112 2036 8 3143 3145
+ 0 2042
= 3105 3147
refl 2037
law 3149
subst 3148 54 1 2997 3150
subst 3107 3110 3108 3146 3151
subst 3107 3108 8 3109 3152
subst 3106 2037 8 3153 3150
mp 2279 3104 3154
subst 2033 2038 1650 2278 3155
mp 2008 2032 3156
+ 889 1672
= 0 3158
= 3158 0
+ 1 362
spec 6 362 796
+ 1 1656
+ 1 1672
= 3164 5
= 1672 0
+ 1 1655
+ 1 1671
= 3168 5
= 1671 0
+ 1 1654
+ 1 1670
= 3172 5
= 1670 0
+ 1 1653
+ 1 1669
= 3176 5
= 1669 0
+ 1 1652
+ 1 1668
= 3180 5
= 1668 0
+ 1 1651
+ 1 1667
= 3184 5
= 1667 0
+ 362 1
add0 362
law 3188
= 1667 2
spec 62 362 796
refl 1651
law 3192
subst 3190 878 362 3191 3193
subst 3186 3187 362 3189 3194
refl 3183
law 3196
subst 3185 1651 362 3195 3197
+ 0 1667
= 1668 3199
refl 1652
law 3201
subst 3200 892 1 3044 3202
subst 3182 3183 3161 3198 3203
subst 3182 3161 362 3162 3204
refl 3179
law 3206
subst 3181 1652 362 3205 3207
+ 0 1668
= 1669 3209
refl 1653
law 3211
subst 3210 891 1 2953 3212
subst 3178 3179 3161 3208 3213
subst 3178 3161 362 3162 3214
refl 3175
law 3216
subst 3177 1653 362 3215 3217
+ 0 1669
= 1670 3219
refl 1654
law 3221
subst 3220 890 1 2964 3222
subst 3174 3175 3161 3218 3223
subst 3174 3161 362 3162 3224
refl 3171
law 3226
subst 3173 1654 362 3225 3227
+ 0 1670
= 1671 3229
refl 1655
law 3231
subst 3230 355 1 2975 3232
subst 3170 3171 3161 3228 3233
subst 3170 3161 362 3162 3234
refl 3167
law 3236
subst 3169 1655 362 3235 3237
+ 0 1671
= 1672 3239
refl 1656
law 3241
subst 3240 889 1 2986 3242
subst 3166 3167 3161 3238 3243
subst 3166 3161 362 3162 3244
refl 3163
law 3246
subst 3165 1656 362 3245 3247
+ 0 1672
= 3158 3249
refl 1657
law 3251
subst 3250 54 1 2997 3252
subst 3160 3163 3161 3248 3253
subst 3160 3161 362 3162 3254
subst 3159 1657 362 3255 3252
mp 2007 3157 3256
subst 1643 1658 1348 2006 3257
mp 1618 1642 3258
+ 875 896
+ 355 3260
+ 889 3261
+ 54 3262
+ 890 1349
+ 355 3264
+ 889 3265
+ 54 3266
+ 3263 3267
+ 3262 3266
= 3269 1352
+ 876 916
+ 890 3271
+ 355 3272
+ 891 1363
+ 890 3274
+ 355 3275
+ 3273 3276
= 3277 1366
+ 54 3273
+ 54 3276
+ 3279 3280
= 3281 1370
imp 3278 3282
imp 1358 3283
+ 877 939
+ 891 3285
+ 890 3286
+ 892 1379
+ 891 3288
+ 890 3289
+ 3287 3290
= 3291 8
+ 54 3287
+ 54 3290
+ 3293 3294
= 3295 1388
imp 3292 3296
imp 1358 3297
all 3298
+ 878 964
+ 892 3300
+ 891 3301
+ 893 1398
+ 892 3303
+ 891 3304
+ 3302 3305
= 3306 8
+ 54 3302
+ 54 3305
+ 3308 3309
= 3310 372
imp 3307 3311
imp 1393 3312
all 3313
all 3314
+ 1724 1
+ 961 3316
+ 936 3317
+ 906 3318
+ 893 3319
+ 892 3320
+ 3321 113
= 3322 8
+ 54 3321
+ 3324 1060
= 3325 372
imp 3323 3326
imp 1393 3327
all 3328
all 3329
all 3330
spec 1433 3262 1434
spec 3331 3266 3332
spec 3315 1 3333
spec 3299 1352 3334
spec 3284 0 3335
mp 1358 3336 1440
+ 3261 3265
= 3338 1351
+ 3272 3275
= 3340 1365
+ 54 3272
+ 54 3275
+ 3342 3343
= 3344 1447
imp 3341 3345
imp 1358 3346
+ 3286 3289
= 3348 8
+ 54 3286
+ 54 3289
+ 3350 3351
= 3352 1388
imp 3349 3353
imp 1358 3354
all 3355
+ 3301 3304
= 3357 8
+ 54 3301
+ 54 3304
+ 3359 3360
= 3361 372
imp 3358 3362
imp 1393 3363
all 3364
all 3365
+ 3320 113
= 3367 8
+ 54 3320
+ 3369 1060
= 3370 372
imp 3368 3371
imp 1393 3372
all 3373
all 3374
all 3375
spec 1433 3261 1434
spec 3376 3265 3377
spec 3366 1 3378
spec 3356 1351 3379
spec 3347 8 3380
mp 1358 3381 1440
+ 3260 3264
= 3383 1350
+ 3271 3274
= 3385 1364
+ 54 3271
+ 54 3274
+ 3387 3388
= 3389 1492
imp 3386 3390
imp 1358 3391
+ 3285 3288
= 3393 8
+ 54 3285
+ 54 3288
+ 3395 3396
= 3397 1388
imp 3394 3398
imp 1358 3399
all 3400
+ 3300 3303
= 3402 8
+ 54 3300
+ 54 3303
+ 3404 3405
= 3406 372
imp 3403 3407
imp 1393 3408
all 3409
all 3410
+ 3319 113
= 3412 8
+ 54 3319
+ 3414 1060
= 3415 372
imp 3413 3416
imp 1393 3417
all 3418
all 3419
all 3420
spec 1433 3260 1434
spec 3421 3264 3422
spec 3411 1 3423
spec 3401 1350 3424
spec 3392 20 3425
mp 1358 3426 1440
+ 896 1349
= 3428 1349
+ 916 1363
= 3430 1363
+ 61 916
+ 54 1363
+ 3432 3433
= 3434 1537
imp 3431 3435
imp 1028 3436
+ 939 1379
= 3438 8
+ 61 939
+ 54 1379
+ 3440 3441
= 3442 948
imp 3439 3443
imp 1028 3444
all 3445
+ 964 1398
= 3447 8
+ 61 964
+ 54 1398
+ 3449 3450
= 3451 372
imp 3448 3452
imp 1046 3453
all 3454
all 3455
+ 3318 113
= 3457 8
+ 61 3318
+ 3459 1060
= 3460 372
imp 3458 3461
imp 1046 3462
all 3463
all 3464
all 3465
spec 1076 896 1089
spec 3466 1349 3467
spec 3456 57 3468
spec 3446 1349 3469
spec 3437 113 3470
mp 1028 3471 1095
+ 895 895
= 3473 895
+ 915 915
= 3475 915
+ 1192 1578
= 3477 1578
imp 3476 3478
imp 905 3479
+ 938 938
= 3481 8
+ 1200 1584
= 3483 948
imp 3482 3484
imp 905 3485
all 3486
+ 963 963
= 3488 8
+ 1209 1591
= 3490 372
imp 3489 3491
imp 953 3492
all 3493
all 3494
+ 3317 113
= 3496 8
+ 54 3317
+ 3498 988
= 3499 372
imp 3497 3500
imp 953 3501
all 3502
all 3503
all 3504
spec 1004 895 1017
spec 3505 895 3506
spec 3495 57 3507
spec 3487 895 3508
spec 3480 128 3509
mp 905 3510 1023
+ 894 894
= 3512 894
+ 914 914
= 3514 914
+ 1237 1237
= 3516 1237
imp 3515 3517
imp 1358 3518
+ 937 937
= 3520 8
+ 1245 1245
= 3522 1388
imp 3521 3523
imp 1358 3524
all 3525
+ 962 962
= 3527 8
+ 1254 1254
= 3529 372
imp 3528 3530
imp 1393 3531
all 3532
all 3533
+ 3316 113
= 3535 8
+ 54 3316
+ 3537 1060
= 3538 372
imp 3536 3539
imp 1393 3540
all 3541
all 3542
all 3543
spec 1433 894 1434
spec 3544 894 3545
spec 3534 1 3546
spec 3526 894 3547
spec 3519 237 3548
mp 1358 3549 1440
+ 1278 1278
= 3551 1278
imp 1358 3552
imp 1358 3553
= 1357 8
= 3551 1388
imp 3555 3556
imp 1358 3557
all 3558
= 3551 372
imp 3555 3560
imp 1393 3561
all 3562
all 3563
+ 1 113
= 3565 8
+ 1278 1060
= 3567 372
imp 3566 3568
imp 1393 3569
all 3570
all 3571
all 3572
spec 1433 1 1434
spec 3573 1 3574
spec 3564 1 3575
spec 3559 1 3576
spec 3554 362 3577
mp 1358 3578 1440
mp 1358 3579 1440
mp 3513 3550 3580
mp 3474 3511 3581
mp 3429 3472 3582
mp 3384 3427 3583
mp 3339 3382 3584
mp 3270 3337 3585
= 128 3267
= 113 3263
+ 889 3273
= 128 3589
+ 3589 0
= 570 3591
imp 677 3592
imp 3590 3593
= 564 11
imp 2799 3595
imp 667 3596
all 3597
= 362 8
+ 362 20
= 3600 11
imp 281 3601
imp 3599 3602
all 3603
all 3604
spec 351 113 796
spec 3605 128 3606
spec 3598 3263 3607
spec 3594 3267 3608
= 0 3589
= 3589 0
spec 6 113 796
+ 1 3262
+ 1 3273
= 3614 5
= 3273 0
+ 1 3261
+ 1 3272
= 3618 5
= 3272 0
+ 1 3260
+ 1 3271
= 3622 5
= 3271 0
+ 113 1
add0 113
law 3626
+ 113 896
+ 128 916
= 3629 129
refl 3628
law 3631
subst 3630 896 1 3059 3632
= 3271 3063
spec 62 113 796
refl 3260
law 3636
subst 3634 875 113 3635 3637
subst 3624 3628 3625 3633 3638
subst 3624 3625 113 3627 3639
refl 3621
law 3641
subst 3623 3260 113 3640 3642
+ 0 3271
= 3272 3644
refl 3261
law 3646
subst 3645 355 1 2975 3647
subst 3620 3621 3565 3643 3648
subst 3620 3565 113 3612 3649
refl 3617
law 3651
subst 3619 3261 113 3650 3652
+ 0 3272
= 3273 3654
refl 3262
law 3656
subst 3655 889 1 2986 3657
subst 3616 3617 3565 3653 3658
subst 3616 3565 113 3612 3659
refl 3613
law 3661
subst 3615 3262 113 3660 3662
+ 0 3273
= 3589 3664
refl 3263
law 3666
subst 3665 54 1 2997 3667
subst 3611 3613 3565 3663 3668
subst 3611 3565 113 3612 3669
subst 3610 3263 113 3670 3667
mp 3588 3609 3671
+ 889 3276
= 0 3673
= 3673 0
+ 1 128
spec 6 128 796
+ 1 3266
+ 1 3276
= 3679 5
= 3276 0
+ 1 3265
+ 1 3275
= 3683 5
= 3275 0
+ 1 3264
+ 1 3274
= 3687 5
= 3274 0
+ 1 1349
+ 1 1363
= 3691 5
= 1363 0
+ 128 1
add0 128
law 3695
+ 128 895
+ 237 915
= 3698 579
refl 3697
law 3700
subst 3699 895 1 3049 3701
= 1363 3053
spec 62 128 796
refl 1349
law 3705
subst 3703 876 128 3704 3706
subst 3693 3697 3694 3702 3707
subst 3693 3694 128 3696 3708
refl 3690
law 3710
subst 3692 1349 128 3709 3711
+ 0 1363
= 3274 3713
refl 3264
law 3715
subst 3714 890 1 2964 3716
subst 3689 3690 3676 3712 3717
subst 3689 3676 128 3677 3718
refl 3686
law 3720
subst 3688 3264 128 3719 3721
+ 0 3274
= 3275 3723
refl 3265
law 3725
subst 3724 355 1 2975 3726
subst 3685 3686 3676 3722 3727
subst 3685 3676 128 3677 3728
refl 3682
law 3730
subst 3684 3265 128 3729 3731
+ 0 3275
= 3276 3733
refl 3266
law 3735
subst 3734 889 1 2986 3736
subst 3681 3682 3676 3732 3737
subst 3681 3676 128 3677 3738
refl 3678
law 3740
subst 3680 3266 128 3739 3741
+ 0 3276
= 3673 3743
refl 3267
law 3745
subst 3744 54 1 2997 3746
subst 3675 3678 3676 3742 3747
subst 3675 3676 128 3677 3748
subst 3674 3267 128 3749 3746
mp 3587 3672 3750
subst 1621 3268 1353 3586 3751
mp 1617 3259 3752
subst 1343 1354 888 1616 3753
mp 1316 1342 3754
+ 873 919
= 0 3756
= 3756 0
add0 0
law 3759
+ 0 899
+ 8 919
= 3762 11
= 919 0
+ 1 898
+ 1 918
= 3766 5
refl 3765
law 3768
subst 3767 898 1 3132 3769
= 919 3136
refl 899
law 3772
subst 3771 889 1 2986 3773
subst 3764 3765 1357 3770 3774
subst 3764 1357 1 2930 3775
refl 3761
law 3777
subst 3763 899 1 3776 3778
+ 0 919
= 3756 3780
spec 62 0 796
refl 900
law 3783
subst 3781 61 0 3782 3784
subst 3758 3761 2 3779 3785
subst 3758 2 0 3760 3786
subst 3757 900 0 3787 3784
mp 1315 3755 3788
subst 887 901 885 1314 3789
refl 863
law 3791
subst 886 863 885 3790 3792
+ 54 899
+ 885 3794
+ 54 919
+ 925 3796
= 3797 925
imp 921 3798
imp 1028 3799
+ 61 935
+ 54 942
+ 3801 3802
= 3803 948
imp 944 3804
imp 1028 3805
all 3806
+ 61 960
+ 54 967
+ 3808 3809
= 3810 372
imp 969 3811
imp 1046 3812
all 3813
all 3814
+ 61 984
+ 3816 1060
= 3817 372
imp 986 3818
imp 1046 3819
all 3820
all 3821
all 3822
spec 1076 884 1089
spec 3823 899 3824
spec 3815 57 3825
spec 3807 884 3826
spec 3800 0 3827
mp 1028 3828 1095
mp 903 3829 1313
= 1 3794
= 864 885
+ 873 912
= 785 3833
= 1 0
+ 3833 0
= 871 3836
imp 3835 3837
imp 3834 3838
= 818 8
+ 818 1
= 3841 11
imp 3835 3842
imp 3840 3843
all 3844
= 846 8
+ 846 20
= 3847 11
imp 281 3848
imp 3846 3849
all 3850
all 3851
spec 351 864 796
spec 3852 1 3853
spec 3845 885 3854
spec 3839 3794 3855
= 785 0
+ 57 795
+ 57 784
= 3859 0
+ 877 1651
+ 876 3861
+ 875 3862
+ 874 3863
+ 873 3864
+ 61 3865
+ 2486 3866
+ 2485 3865
= 3868 884
+ 878 1667
+ 877 3870
+ 876 3871
+ 875 3872
+ 874 3873
+ 2500 3874
= 3875 912
+ 61 3874
+ 2508 3877
= 3878 925
imp 3876 3879
imp 905 3880
+ 906 1687
+ 878 3882
+ 877 3883
+ 876 3884
+ 875 3885
+ 2518 3886
= 3887 8
+ 61 3886
+ 2526 3889
= 3890 948
imp 3888 3891
imp 905 3892
all 3893
+ 929 1708
+ 906 3895
+ 878 3896
+ 877 3897
+ 876 3898
+ 2537 3899
= 3900 8
+ 61 3899
+ 2545 3902
= 3903 372
imp 3901 3904
imp 953 3905
all 3906
all 3907
+ 2560 988
= 3909 372
imp 2559 3910
imp 953 3911
all 3912
all 3913
all 3914
spec 1004 2485 1017
spec 3915 3865 3916
spec 3908 57 3917
spec 3894 884 3918
spec 3881 0 3919
mp 905 3920 1023
+ 2484 3864
= 3922 883
+ 2499 3873
= 3924 911
+ 61 3873
+ 2578 3926
= 3927 1031
imp 3925 3928
imp 905 3929
+ 2517 3885
= 3931 8
+ 61 3885
+ 2586 3933
= 3934 948
imp 3932 3935
imp 905 3936
all 3937
+ 2536 3898
= 3939 8
+ 61 3898
+ 2595 3941
= 3942 372
imp 3940 3943
imp 953 3944
all 3945
all 3946
+ 2605 988
= 3948 372
imp 2604 3949
imp 953 3950
all 3951
all 3952
all 3953
spec 1004 2484 1017
spec 3954 3864 3955
spec 3947 57 3956
spec 3938 883 3957
spec 3930 8 3958
mp 905 3959 1023
+ 2483 3863
= 3961 882
+ 2498 3872
= 3963 910
+ 61 3872
+ 2623 3965
= 3966 1101
imp 3964 3967
imp 905 3968
+ 2516 3884
= 3970 8
+ 61 3884
+ 2631 3972
= 3973 948
imp 3971 3974
imp 905 3975
all 3976
+ 2535 3897
= 3978 8
+ 61 3897
+ 2640 3980
= 3981 372
imp 3979 3982
imp 953 3983
all 3984
all 3985
+ 2650 988
= 3987 372
imp 2649 3988
imp 953 3989
all 3990
all 3991
all 3992
spec 1004 2483 1017
spec 3993 3863 3994
spec 3986 57 3995
spec 3977 882 3996
spec 3969 20 3997
mp 905 3998 1023
+ 2482 3862
= 4000 881
+ 2497 3871
= 4002 909
+ 61 3871
+ 2668 4004
= 4005 1146
imp 4003 4006
imp 905 4007
+ 2515 3883
= 4009 8
+ 61 3883
+ 2676 4011
= 4012 948
imp 4010 4013
imp 905 4014
all 4015
+ 2534 3896
= 4017 8
+ 61 3896
+ 2685 4019
= 4020 372
imp 4018 4021
imp 953 4022
all 4023
all 4024
+ 2695 988
= 4026 372
imp 2694 4027
imp 953 4028
all 4029
all 4030
all 4031
spec 1004 2482 1017
spec 4032 3862 4033
spec 4025 57 4034
spec 4016 881 4035
spec 4008 113 4036
mp 905 4037 1023
+ 2481 3861
= 4039 880
+ 2496 3870
= 4041 908
+ 61 3870
+ 2713 4043
= 4044 1191
imp 4042 4045
imp 905 4046
+ 2514 3882
= 4048 8
+ 61 3882
+ 2721 4050
= 4051 948
imp 4049 4052
imp 905 4053
all 4054
+ 2533 3895
= 4056 8
+ 61 3895
+ 2730 4058
= 4059 372
imp 4057 4060
imp 953 4061
all 4062
all 4063
+ 2740 988
= 4065 372
imp 2739 4066
imp 953 4067
all 4068
all 4069
all 4070
spec 1004 2481 1017
spec 4071 3861 4072
spec 4064 57 4073
spec 4055 880 4074
spec 4047 128 4075
mp 905 4076 1023
+ 61 1667
+ 2754 4078
= 4079 1236
imp 1930 4080
imp 905 4081
+ 61 1687
+ 2760 4083
= 4084 948
imp 1938 4085
imp 905 4086
all 4087
+ 61 1708
+ 2767 4089
= 4090 372
imp 1947 4091
imp 953 4092
all 4093
all 4094
spec 2782 1651 2783
spec 4095 57 4096
spec 4088 879 4097
spec 4082 237 4098
mp 905 4099 1023
mp 1928 4100 2000
mp 4040 4077 4101
mp 4001 4038 4102
mp 3962 3999 4103
mp 3923 3960 4104
mp 3869 3921 4105
= 795 3866
= 784 0
= 3859 2800
imp 4108 4109
imp 2798 4110
= 817 0
+ 57 817
= 4113 11
imp 4112 4114
imp 2804 4115
all 4116
spec 2815 795 2816
spec 4117 2486 4118
spec 4111 3866 4119
mp 2796 4120 2896
+ 355 3863
+ 873 4122
+ 61 4123
+ 4124 2310
+ 4123 2309
= 4126 3865
+ 890 3872
+ 874 4128
+ 4129 2317
= 4130 3874
+ 61 4129
+ 4132 2321
= 4133 3877
imp 4131 4134
imp 1028 4135
+ 891 3884
+ 875 4137
+ 4138 2329
= 4139 8
+ 61 4138
+ 4141 2333
= 4142 948
imp 4140 4143
imp 1028 4144
all 4145
+ 892 3897
+ 876 4147
+ 4148 2342
= 4149 8
+ 61 4148
+ 4151 2346
= 4152 372
imp 4150 4153
imp 1046 4154
all 4155
all 4156
+ 978 1
+ 954 4158
+ 929 4159
+ 906 4160
+ 893 4161
+ 877 4162
+ 4163 113
= 4164 8
+ 61 4163
+ 4166 1060
= 4167 372
imp 4165 4168
imp 1046 4169
all 4170
all 4171
all 4172
spec 1076 4123 1089
spec 4173 2309 4174
spec 4157 57 4175
spec 4146 3865 4176
spec 4136 0 4177
mp 1028 4178 1095
+ 4122 2308
= 4180 3864
+ 4128 2316
= 4182 3873
+ 61 4128
+ 4184 2376
= 4185 3926
imp 4183 4186
imp 1028 4187
+ 4137 2328
= 4189 8
+ 61 4137
+ 4191 2384
= 4192 948
imp 4190 4193
imp 1028 4194
all 4195
+ 4147 2341
= 4197 8
+ 61 4147
+ 4199 2393
= 4200 372
imp 4198 4201
imp 1046 4202
all 4203
all 4204
+ 4162 113
= 4206 8
+ 61 4162
+ 4208 1060
= 4209 372
imp 4207 4210
imp 1046 4211
all 4212
all 4213
all 4214
spec 1076 4122 1089
spec 4215 2308 4216
spec 4205 57 4217
spec 4196 3864 4218
spec 4188 8 4219
mp 1028 4220 1095
+ 3863 897
= 4222 3863
+ 3872 917
= 4224 3872
+ 54 3872
+ 4226 2417
= 4227 3965
imp 4225 4228
imp 905 4229
+ 3884 940
= 4231 8
+ 54 3884
+ 4233 2423
= 4234 948
imp 4232 4235
imp 905 4236
all 4237
+ 3897 965
= 4239 8
+ 54 3897
+ 4241 2430
= 4242 372
imp 4240 4243
imp 953 4244
all 4245
all 4246
+ 4161 113
= 4248 8
+ 54 4161
+ 4250 988
= 4251 372
imp 4249 4252
imp 953 4253
all 4254
all 4255
all 4256
spec 1004 3863 1017
spec 4257 897 4258
spec 4247 57 4259
spec 4238 3863 4260
spec 4230 20 4261
mp 905 4262 1023
+ 3862 896
= 4264 3862
+ 3871 916
= 4266 3871
+ 4004 1147
= 4268 4004
imp 4267 4269
imp 1028 4270
+ 3883 939
= 4272 8
+ 4011 1155
= 4274 948
imp 4273 4275
imp 1028 4276
all 4277
+ 3896 964
= 4279 8
+ 4019 1164
= 4281 372
imp 4280 4282
imp 1046 4283
all 4284
all 4285
+ 4160 113
= 4287 8
+ 61 4160
+ 4289 1060
= 4290 372
imp 4288 4291
imp 1046 4292
all 4293
all 4294
all 4295
spec 1076 3862 1089
spec 4296 896 4297
spec 4286 57 4298
spec 4278 3862 4299
spec 4271 113 4300
mp 1028 4301 1095
+ 3861 895
= 4303 3861
+ 3870 915
= 4305 3870
+ 4043 1192
= 4307 4043
imp 4306 4308
imp 1028 4309
+ 3882 938
= 4311 8
+ 4050 1200
= 4313 948
imp 4312 4314
imp 1028 4315
all 4316
+ 3895 963
= 4318 8
+ 4058 1209
= 4320 372
imp 4319 4321
imp 1046 4322
all 4323
all 4324
+ 4159 113
= 4326 8
+ 61 4159
+ 4328 1060
= 4329 372
imp 4327 4330
imp 1046 4331
all 4332
all 4333
all 4334
spec 1076 3861 1089
spec 4335 895 4336
spec 4325 57 4337
spec 4317 3861 4338
spec 4310 128 4339
mp 1028 4340 1095
+ 1651 894
= 4342 1651
+ 1667 914
= 4344 1667
+ 4078 1237
= 4346 4078
imp 4345 4347
imp 1028 4348
+ 1687 937
= 4350 8
+ 4083 1245
= 4352 948
imp 4351 4353
imp 1028 4354
all 4355
+ 1708 962
= 4357 8
+ 4089 1254
= 4359 372
imp 4358 4360
imp 1046 4361
all 4362
all 4363
+ 4158 113
= 4365 8
+ 61 4158
+ 4367 1060
= 4368 372
imp 4366 4369
imp 1046 4370
all 4371
all 4372
all 4373
spec 1076 1651 1089
spec 4374 894 4375
spec 4364 57 4376
spec 4356 1651 4377
spec 4349 237 4378
mp 1028 4379 1095
+ 1973 1278
= 4381 1973
imp 1358 4382
imp 1028 4383
= 4381 948
imp 3555 4385
imp 1028 4386
all 4387
= 4381 372
imp 3555 4389
imp 1046 4390
all 4391
all 4392
+ 1973 1060
= 4394 372
imp 3566 4395
imp 1046 4396
all 4397
all 4398
all 4399
spec 1076 1 1089
spec 4400 1 4401
spec 4393 57 4402
spec 4388 1 4403
spec 4384 362 4404
mp 1028 4405 1095
mp 1358 4406 1440
mp 4343 4380 4407
mp 4304 4341 4408
mp 4265 4302 4409
mp 4223 4263 4410
mp 4181 4221 4411
mp 4127 4179 4412
= 794 4124
+ 873 4129
= 783 4415
+ 4415 0
= 784 4417
imp 2288 4418
imp 4416 4419
= 816 8
= 817 11
imp 653 4422
imp 4421 4423
all 4424
= 844 8
+ 844 20
= 4427 11
imp 281 4428
imp 4426 4429
all 4430
all 4431
spec 351 794 796
spec 4432 20 4433
spec 4425 4124 4434
spec 4420 2310 4435
= 783 0
+ 876 2487
+ 875 4438
+ 355 4439
+ 873 4440
+ 54 4441
+ 61 1656
+ 4442 4443
+ 4441 1656
= 4445 4123
+ 877 2501
+ 876 4447
+ 890 4448
+ 874 4449
+ 4450 1672
= 4451 4129
+ 54 4450
+ 61 1672
+ 4453 4454
= 4455 4132
imp 4452 4456
imp 905 4457
+ 878 2519
+ 877 4459
+ 891 4460
+ 875 4461
+ 4462 1692
= 4463 8
+ 54 4462
+ 61 1692
+ 4465 4466
= 4467 948
imp 4464 4468
imp 905 4469
all 4470
+ 906 2538
+ 878 4472
+ 892 4473
+ 876 4474
+ 4475 1713
= 4476 8
+ 54 4475
+ 61 1713
+ 4478 4479
= 4480 372
imp 4477 4481
imp 953 4482
all 4483
all 4484
+ 954 3316
+ 929 4486
+ 906 4487
+ 893 4488
+ 877 4489
+ 4490 113
= 4491 8
+ 54 4490
+ 4493 988
= 4494 372
imp 4492 4495
imp 953 4496
all 4497
all 4498
all 4499
spec 1004 4441 1017
spec 4500 1656 4501
spec 4485 57 4502
spec 4471 4123 4503
spec 4458 0 4504
mp 905 4505 1023
+ 4440 1655
= 4507 4122
+ 4449 1671
= 4509 4128
+ 61 4449
+ 4511 1752
= 4512 4184
imp 4510 4513
imp 1028 4514
+ 4461 1691
= 4516 8
+ 61 4461
+ 4518 1760
= 4519 948
imp 4517 4520
imp 1028 4521
all 4522
+ 4474 1712
= 4524 8
+ 61 4474
+ 4526 1769
= 4527 372
imp 4525 4528
imp 1046 4529
all 4530
all 4531
+ 4489 113
= 4533 8
+ 61 4489
+ 4535 1060
= 4536 372
imp 4534 4537
imp 1046 4538
all 4539
all 4540
all 4541
spec 1076 4440 1089
spec 4542 1655 4543
spec 4532 57 4544
spec 4523 4122 4545
spec 4515 8 4546
mp 1028 4547 1095
+ 4439 1654
= 4549 3863
+ 4448 1670
= 4551 3872
+ 54 4448
+ 4553 1797
= 4554 4226
imp 4552 4555
imp 1358 4556
+ 4460 1690
= 4558 8
+ 54 4460
+ 4560 1805
= 4561 1388
imp 4559 4562
imp 1358 4563
all 4564
+ 4473 1711
= 4566 8
+ 54 4473
+ 4568 1814
= 4569 372
imp 4567 4570
imp 1393 4571
all 4572
all 4573
+ 4488 113
= 4575 8
+ 54 4488
+ 4577 1060
= 4578 372
imp 4576 4579
imp 1393 4580
all 4581
all 4582
all 4583
spec 1433 4439 1434
spec 4584 1654 4585
spec 4574 1 4586
spec 4565 3863 4587
spec 4557 20 4588
mp 1358 4589 1440
+ 4438 1653
= 4591 3862
+ 4447 1669
= 4593 3871
+ 61 4447
+ 4595 1842
= 4596 4004
imp 4594 4597
imp 1028 4598
+ 4459 1689
= 4600 8
+ 61 4459
+ 4602 1850
= 4603 948
imp 4601 4604
imp 1028 4605
all 4606
+ 4472 1710
= 4608 8
+ 61 4472
+ 4610 1859
= 4611 372
imp 4609 4612
imp 1046 4613
all 4614
all 4615
+ 4487 113
= 4617 8
+ 61 4487
+ 4619 1060
= 4620 372
imp 4618 4621
imp 1046 4622
all 4623
all 4624
all 4625
spec 1076 4438 1089
spec 4626 1653 4627
spec 4616 57 4628
spec 4607 3862 4629
spec 4599 113 4630
mp 1028 4631 1095
+ 2487 1652
= 4633 3861
+ 2501 1668
= 4635 3870
+ 61 2501
+ 4637 1887
= 4638 4043
imp 4636 4639
imp 1028 4640
+ 2519 1688
= 4642 8
+ 61 2519
+ 4644 1895
= 4645 948
imp 4643 4646
imp 1028 4647
all 4648
+ 2538 1709
= 4650 8
+ 61 2538
+ 4652 1904
= 4653 372
imp 4651 4654
imp 1046 4655
all 4656
all 4657
+ 4486 113
= 4659 8
+ 61 4486
+ 4661 1060
= 4662 372
imp 4660 4663
imp 1046 4664
all 4665
all 4666
all 4667
spec 1076 2487 1089
spec 4668 1652 4669
spec 4658 57 4670
spec 4649 3861 4671
spec 4641 128 4672
mp 1028 4673 1095
+ 894 1651
= 4675 1651
+ 914 1667
= 4677 1667
+ 2755 1932
= 4679 4078
imp 4678 4680
imp 1028 4681
+ 937 1687
= 4683 8
+ 2761 1940
= 4685 948
imp 4684 4686
imp 1028 4687
all 4688
+ 962 1708
= 4690 8
+ 2768 1949
= 4692 372
imp 4691 4693
imp 1046 4694
all 4695
all 4696
+ 61 3316
+ 4698 1060
= 4699 372
imp 3536 4700
imp 1046 4701
all 4702
all 4703
all 4704
spec 1076 894 1089
spec 4705 1651 4706
spec 4697 57 4707
spec 4689 1651 4708
spec 4682 237 4709
mp 1028 4710 1095
+ 1278 1973
= 4712 1973
imp 1358 4713
imp 905 4714
= 4712 948
imp 3555 4716
imp 905 4717
all 4718
= 4712 372
imp 3555 4720
imp 953 4721
all 4722
all 4723
+ 1278 988
= 4725 372
imp 3566 4726
imp 953 4727
all 4728
all 4729
all 4730
spec 1004 1 1017
spec 4731 1 4732
spec 4724 57 4733
spec 4719 1 4734
spec 4715 362 4735
mp 905 4736 1023
mp 1358 4737 1440
mp 4676 4711 4738
mp 4634 4674 4739
mp 4592 4632 4740
mp 4550 4590 4741
mp 4508 4548 4742
mp 4446 4506 4743
= 767 4443
= 793 4442
+ 889 4450
= 782 4747
= 569 0
+ 4747 0
= 783 4750
imp 4749 4751
imp 4748 4752
= 814 8
= 815 0
= 816 11
imp 4755 4756
imp 4754 4757
all 4758
= 842 8
+ 842 20
= 4761 11
imp 281 4762
imp 4760 4763
all 4764
all 4765
spec 351 793 796
spec 4766 767 4767
spec 4759 4442 4768
spec 4753 4443 4769
= 782 0
+ 873 3265
+ 54 4772
+ 875 2488
+ 355 4774
+ 889 4775
+ 54 4776
+ 4773 4777
+ 4772 4776
= 4779 4441
+ 874 3275
+ 876 2502
+ 890 4782
+ 355 4783
+ 4781 4784
= 4785 4450
+ 54 4781
+ 54 4784
+ 4787 4788
= 4789 4453
imp 4786 4790
imp 1358 4791
+ 875 3289
+ 877 2520
+ 891 4794
+ 890 4795
+ 4793 4796
= 4797 8
+ 54 4793
+ 54 4796
+ 4799 4800
= 4801 1388
imp 4798 4802
imp 1358 4803
all 4804
+ 876 3304
+ 878 2539
+ 892 4807
+ 891 4808
+ 4806 4809
= 4810 8
+ 54 4806
+ 54 4809
+ 4812 4813
= 4814 372
imp 4811 4815
imp 1393 4816
all 4817
all 4818
+ 929 3317
+ 913 4820
+ 893 4821
+ 877 4822
+ 4823 113
= 4824 8
+ 54 4823
+ 4826 1060
= 4827 372
imp 4825 4828
imp 1393 4829
all 4830
all 4831
all 4832
spec 1433 4772 1434
spec 4833 4776 4834
spec 4819 1 4835
spec 4805 4441 4836
spec 4792 0 4837
mp 1358 4838 1440
+ 3265 4775
= 4840 4440
+ 3275 4783
= 4842 4449
+ 61 3275
+ 54 4783
+ 4844 4845
= 4846 4511
imp 4843 4847
imp 1028 4848
+ 3289 4795
= 4850 8
+ 61 3289
+ 54 4795
+ 4852 4853
= 4854 948
imp 4851 4855
imp 1028 4856
all 4857
+ 3304 4808
= 4859 8
+ 61 3304
+ 54 4808
+ 4861 4862
= 4863 372
imp 4860 4864
imp 1046 4865
all 4866
all 4867
+ 4822 113
= 4869 8
+ 61 4822
+ 4871 1060
= 4872 372
imp 4870 4873
imp 1046 4874
all 4875
all 4876
all 4877
spec 1076 3265 1089
spec 4878 4775 4879
spec 4868 57 4880
spec 4858 4440 4881
spec 4849 8 4882
mp 1028 4883 1095
+ 3264 4774
= 4885 4439
+ 3274 4782
= 4887 4448
+ 54 4782
+ 3388 4889
= 4890 4553
imp 4888 4891
imp 1358 4892
+ 3288 4794
= 4894 8
+ 54 4794
+ 3396 4896
= 4897 1388
imp 4895 4898
imp 1358 4899
all 4900
+ 3303 4807
= 4902 8
+ 54 4807
+ 3405 4904
= 4905 372
imp 4903 4906
imp 1393 4907
all 4908
all 4909
+ 4821 113
= 4911 8
+ 54 4821
+ 4913 1060
= 4914 372
imp 4912 4915
imp 1393 4916
all 4917
all 4918
all 4919
spec 1433 3264 1434
spec 4920 4774 4921
spec 4910 1 4922
spec 4901 4439 4923
spec 4893 20 4924
mp 1358 4925 1440
+ 1349 2488
= 4927 4438
+ 1363 2502
= 4929 4447
+ 61 2502
+ 3433 4931
= 4932 4595
imp 4930 4933
imp 905 4934
+ 1379 2520
= 4936 8
+ 61 2520
+ 3441 4938
= 4939 948
imp 4937 4940
imp 905 4941
all 4942
+ 1398 2539
= 4944 8
+ 61 2539
+ 3450 4946
= 4947 372
imp 4945 4948
imp 953 4949
all 4950
all 4951
+ 4820 113
= 4953 8
+ 54 4820
+ 4955 988
= 4956 372
imp 4954 4957
imp 953 4958
all 4959
all 4960
all 4961
spec 1004 1349 1017
spec 4962 2488 4963
spec 4952 57 4964
spec 4943 4438 4965
spec 4935 113 4966
mp 905 4967 1023
+ 895 2487
= 4969 2487
+ 915 2501
= 4971 2501
+ 1578 2714
= 4973 4637
imp 4972 4974
imp 1028 4975
+ 938 2519
= 4977 8
+ 1584 2722
= 4979 948
imp 4978 4980
imp 1028 4981
all 4982
+ 963 2538
= 4984 8
+ 1591 2731
= 4986 372
imp 4985 4987
imp 1046 4988
all 4989
all 4990
+ 61 3317
+ 4992 1060
= 4993 372
imp 3497 4994
imp 1046 4995
all 4996
all 4997
all 4998
spec 1076 895 1089
spec 4999 2487 5000
spec 4991 57 5001
spec 4983 2487 5002
spec 4976 128 5003
mp 1028 5004 1095
+ 1237 2755
= 5006 2755
imp 3515 5007
imp 905 5008
+ 1245 2761
= 5010 948
imp 3521 5011
imp 905 5012
all 5013
+ 1254 2768
= 5015 372
imp 3528 5016
imp 953 5017
all 5018
all 5019
+ 3537 988
= 5021 372
imp 3536 5022
imp 953 5023
all 5024
all 5025
all 5026
spec 1004 894 1017
spec 5027 894 5028
spec 5020 57 5029
spec 5014 894 5030
spec 5009 237 5031
mp 905 5032 1023
mp 3513 5033 3580
mp 4970 5005 5034
mp 4928 4968 5035
mp 4886 4926 5036
mp 4841 4884 5037
mp 4780 4839 5038
= 751 4777
= 792 4773
+ 889 4781
= 781 5042
= 554 0
+ 5042 0
= 782 5045
imp 5044 5046
imp 5043 5047
= 813 8
= 651 0
= 814 11
imp 5050 5051
imp 5049 5052
all 5053
= 841 8
+ 841 20
= 5056 11
imp 281 5057
imp 5055 5058
all 5059
all 5060
spec 351 792 796
spec 5061 751 5062
spec 5054 4773 5063
spec 5048 4777 5064
= 781 0
+ 4773 3794
+ 4772 899
= 5068 4772
+ 4781 919
= 5070 4781
+ 4787 3796
= 5072 4787
imp 5071 5073
imp 1358 5074
+ 4793 942
= 5076 8
+ 4799 3802
= 5078 1388
imp 5077 5079
imp 1358 5080
all 5081
+ 4806 967
= 5083 8
+ 4812 3809
= 5085 372
imp 5084 5086
imp 1393 5087
all 5088
all 5089
spec 4833 899 4834
spec 5090 1 5091
spec 5082 4772 5092
spec 5075 0 5093
mp 1358 5094 1440
+ 3265 898
= 5096 3265
+ 3275 918
= 5098 3275
+ 4844 1032
= 5100 4844
imp 5099 5101
imp 1028 5102
+ 3289 941
= 5104 8
+ 4852 1040
= 5106 948
imp 5105 5107
imp 1028 5108
all 5109
+ 3304 966
= 5111 8
+ 4861 1050
= 5113 372
imp 5112 5114
imp 1046 5115
all 5116
all 5117
spec 4878 898 4879
spec 5118 57 5119
spec 5110 3265 5120
spec 5103 8 5121
mp 1028 5122 1095
+ 3264 897
= 5124 3264
+ 3274 917
= 5126 3274
+ 3388 1102
= 5128 3388
imp 5127 5129
imp 1358 5130
+ 3288 940
= 5132 8
+ 3396 1110
= 5134 1388
imp 5133 5135
imp 1358 5136
all 5137
+ 3303 965
= 5139 8
+ 3405 1119
= 5141 372
imp 5140 5142
imp 1393 5143
all 5144
all 5145
spec 4920 897 4921
spec 5146 1 5147
spec 5138 3264 5148
spec 5131 20 5149
mp 1358 5150 1440
+ 1349 896
= 5152 1349
+ 1363 916
= 5154 1363
+ 3433 1147
= 5156 3433
imp 5155 5157
imp 1358 5158
+ 1379 939
= 5160 8
+ 3441 1155
= 5162 1388
imp 5161 5163
imp 1358 5164
all 5165
+ 1398 964
= 5167 8
+ 3450 1164
= 5169 372
imp 5168 5170
imp 1393 5171
all 5172
all 5173
+ 4955 1060
= 5175 372
imp 4954 5176
imp 1393 5177
all 5178
all 5179
all 5180
spec 1433 1349 1434
spec 5181 896 5182
spec 5174 1 5183
spec 5166 1349 5184
spec 5159 113 5185
mp 1358 5186 1440
+ 1578 1192
= 5188 1578
imp 3476 5189
imp 1028 5190
+ 1584 1200
= 5192 948
imp 3482 5193
imp 1028 5194
all 5195
+ 1591 1209
= 5197 372
imp 3489 5198
imp 1046 5199
all 5200
all 5201
spec 4999 895 5000
spec 5202 57 5203
spec 5196 895 5204
spec 5191 128 5205
mp 1028 5206 1095
mp 3474 5207 3581
mp 5153 5187 5208
mp 5125 5151 5209
mp 5097 5123 5210
mp 5069 5095 5211
= 791 4773
= 780 5042
= 781 5045
imp 3835 5215
imp 5214 5216
= 812 8
= 813 11
imp 3835 5219
imp 5218 5220
all 5221
= 840 8
+ 840 20
= 5224 11
imp 281 5225
imp 5223 5226
all 5227
all 5228
spec 351 791 796
spec 5229 1 5230
spec 5222 4773 5231
spec 5217 3794 5232
= 780 0
+ 3267 2037
+ 3266 2036
= 5236 4772
+ 3276 2042
= 5238 4781
+ 3280 2046
= 5240 4787
imp 5239 5241
imp 1358 5242
+ 3290 2052
= 5244 8
+ 3294 2056
= 5246 1388
imp 5245 5247
imp 1358 5248
all 5249
+ 3305 2063
= 5251 8
+ 3309 2067
= 5253 372
imp 5252 5254
imp 1393 5255
all 5256
all 5257
+ 892 4822
+ 5259 113
= 5260 8
+ 54 5259
+ 5262 1060
= 5263 372
imp 5261 5264
imp 1393 5265
all 5266
all 5267
all 5268
spec 1433 3266 1434
spec 5269 2036 5270
spec 5258 1 5271
spec 5250 4772 5272
spec 5243 0 5273
mp 1358 5274 1440
+ 3343 2096
= 5276 4844
imp 5099 5277
imp 905 5278
+ 3351 2104
= 5280 948
imp 5105 5281
imp 905 5282
all 5283
+ 3360 2113
= 5285 372
imp 5112 5286
imp 953 5287
all 5288
all 5289
+ 54 4822
+ 5291 988
= 5292 372
imp 4870 5293
imp 953 5294
all 5295
all 5296
all 5297
spec 1004 3265 1017
spec 5298 898 5299
spec 5290 57 5300
spec 5284 3265 5301
spec 5279 8 5302
mp 905 5303 1023
mp 5097 5304 5210
mp 5237 5275 5305
= 237 3673
+ 3673 0
= 780 5308
imp 281 5309
imp 5307 5310
= 812 11
imp 2288 5312
imp 3599 5313
all 5314
= 548 8
+ 548 20
= 5317 11
imp 281 5318
imp 5316 5319
all 5320
all 5321
spec 351 128 796
spec 5322 8 5323
spec 5315 3267 5324
spec 5311 2037 5325
mp 3587 5326 3750
mp 2279 5327 3154
subst 5234 5235 4773 5306 5328
mp 5213 5233 5329
= 1 899
= 1 2822
imp 3835 5332
spec 359 1 2825
spec 5333 899 5334
= 1 898
= 1 356
imp 3835 5337
spec 2834 1 2835
spec 5338 898 5339
= 1 897
= 1 2831
imp 3835 5342
spec 2844 1 2845
spec 5343 897 5344
= 1 896
= 1 2841
imp 3835 5347
spec 2854 1 2855
spec 5348 896 5349
= 1 895
= 1 2851
imp 3835 5352
spec 2864 1 2865
spec 5353 895 5354
= 1 894
= 1 2861
imp 3835 5357
spec 2874 1 2875
spec 5358 894 5359
= 1 1
= 1 2871
imp 3835 5362
spec 2884 1 2885
spec 5363 1 5364
refl 1
law 5366
mp 5361 5365 5367
mp 5356 5360 5368
mp 5351 5355 5369
mp 5346 5350 5370
mp 5341 5345 5371
mp 5336 5340 5372
mp 5331 5335 5373
mp 3831 5330 5374
subst 5066 5067 4773 5212 5375
mp 5041 5065 5376
+ 2492 3263
+ 2491 3262
= 5379 4776
+ 2505 3273
= 5381 4784
+ 2509 3279
= 5383 4788
imp 5382 5384
imp 1358 5385
+ 2523 3287
= 5387 8
+ 2527 3293
= 5389 1388
imp 5388 5390
imp 1358 5391
all 5392
+ 2542 3302
= 5394 8
+ 2546 3308
= 5396 372
imp 5395 5397
imp 1393 5398
all 5399
all 5400
+ 936 4486
+ 913 5402
+ 893 5403
+ 892 5404
+ 5405 113
= 5406 8
+ 54 5405
+ 5408 1060
= 5409 372
imp 5407 5410
imp 1393 5411
all 5412
all 5413
all 5414
spec 1433 2491 1434
spec 5415 3262 5416
spec 5401 1 5417
spec 5393 4776 5418
spec 5386 0 5419
mp 1358 5420 1440
+ 2490 3261
= 5422 4775
+ 2504 3272
= 5424 4783
+ 2579 3342
= 5426 4845
imp 5425 5427
imp 1358 5428
+ 2522 3286
= 5430 8
+ 2587 3350
= 5432 1388
imp 5431 5433
imp 1358 5434
all 5435
+ 2541 3301
= 5437 8
+ 2596 3359
= 5439 372
imp 5438 5440
imp 1393 5441
all 5442
all 5443
+ 5404 113
= 5445 8
+ 54 5404
+ 5447 1060
= 5448 372
imp 5446 5449
imp 1393 5450
all 5451
all 5452
all 5453
spec 1433 2490 1434
spec 5454 3261 5455
spec 5444 1 5456
spec 5436 4775 5457
spec 5429 8 5458
mp 1358 5459 1440
+ 2489 3260
= 5461 4774
+ 2503 3271
= 5463 4782
+ 2624 3387
= 5465 4889
imp 5464 5466
imp 1358 5467
+ 2521 3285
= 5469 8
+ 2632 3395
= 5471 1388
imp 5470 5472
imp 1358 5473
all 5474
+ 2540 3300
= 5476 8
+ 2641 3404
= 5478 372
imp 5477 5479
imp 1393 5480
all 5481
all 5482
+ 5403 113
= 5484 8
+ 54 5403
+ 5486 1060
= 5487 372
imp 5485 5488
imp 1393 5489
all 5490
all 5491
all 5492
spec 1433 2489 1434
spec 5493 3260 5494
spec 5483 1 5495
spec 5475 4774 5496
spec 5468 20 5497
mp 1358 5498 1440
+ 2488 896
= 5500 2488
+ 2502 916
= 5502 2502
+ 2669 3432
= 5504 4931
imp 5503 5505
imp 905 5506
+ 2520 939
= 5508 8
+ 2677 3440
= 5510 948
imp 5509 5511
imp 905 5512
all 5513
+ 2539 964
= 5515 8
+ 2686 3449
= 5517 372
imp 5516 5518
imp 953 5519
all 5520
all 5521
+ 5402 113
= 5523 8
+ 54 5402
+ 5525 988
= 5526 372
imp 5524 5527
imp 953 5528
all 5529
all 5530
all 5531
spec 1004 2488 1017
spec 5532 896 5533
spec 5522 57 5534
spec 5514 2488 5535
spec 5507 113 5536
mp 905 5537 1023
+ 2487 895
= 5539 2487
+ 2501 915
= 5541 2501
+ 2714 1192
= 5543 2714
imp 5542 5544
imp 1358 5545
+ 2519 938
= 5547 8
+ 2722 1200
= 5549 1388
imp 5548 5550
imp 1358 5551
all 5552
+ 2538 963
= 5554 8
+ 2731 1209
= 5556 372
imp 5555 5557
imp 1393 5558
all 5559
all 5560
+ 54 4486
+ 5562 1060
= 5563 372
imp 4660 5564
imp 1393 5565
all 5566
all 5567
all 5568
spec 1433 2487 1434
spec 5569 895 5570
spec 5561 1 5571
spec 5553 2487 5572
spec 5546 128 5573
mp 1358 5574 1440
+ 2755 1237
= 5576 2755
imp 3515 5577
imp 1028 5578
+ 2761 1245
= 5580 948
imp 3521 5581
imp 1028 5582
all 5583
+ 2768 1254
= 5585 372
imp 3528 5586
imp 1046 5587
all 5588
all 5589
spec 4705 894 4706
spec 5590 57 5591
spec 5584 894 5592
spec 5579 237 5593
mp 1028 5594 1095
mp 3513 5595 3580
mp 5540 5575 5596
mp 5501 5538 5597
mp 5462 5499 5598
mp 5423 5460 5599
mp 5380 5421 5600
= 362 2898
+ 2898 0
= 554 5603
imp 653 5604
imp 5602 5605
= 651 11
imp 677 5607
imp 5316 5608
all 5609
= 533 8
= 815 11
imp 281 5612
imp 5611 5613
all 5614
all 5615
spec 351 237 796
spec 5616 113 5617
spec 5610 2492 5618
spec 5606 3263 5619
mp 2795 5620 3003
mp 3588 5621 3671
subst 5044 5378 4777 5601 5622
mp 5040 5377 5623
subst 4771 4778 4442 5039 5624
mp 4746 4770 5625
+ 1657 900
+ 1656 899
= 5628 1656
+ 1672 919
= 5630 1672
+ 1676 923
= 5632 4454
imp 5631 5633
imp 905 5634
+ 1692 942
= 5636 8
+ 1696 946
= 5638 948
imp 5637 5639
imp 905 5640
all 5641
+ 1713 967
= 5643 8
+ 1717 971
= 5645 372
imp 5644 5646
imp 953 5647
all 5648
all 5649
+ 961 4158
+ 936 5651
+ 913 5652
+ 893 5653
+ 892 5654
+ 5655 113
= 5656 8
+ 54 5655
+ 5658 988
= 5659 372
imp 5657 5660
imp 953 5661
all 5662
all 5663
all 5664
spec 1004 1656 1017
spec 5665 899 5666
spec 5650 57 5667
spec 5642 1656 5668
spec 5635 0 5669
mp 905 5670 1023
+ 1655 898
= 5672 1655
+ 1671 918
= 5674 1671
+ 1752 1032
= 5676 1752
imp 5675 5677
imp 1358 5678
+ 1691 941
= 5680 8
+ 1760 1040
= 5682 1388
imp 5681 5683
imp 1358 5684
all 5685
+ 1712 966
= 5687 8
+ 1769 1050
= 5689 372
imp 5688 5690
imp 1393 5691
all 5692
all 5693
+ 5654 113
= 5695 8
+ 54 5654
+ 5697 1060
= 5698 372
imp 5696 5699
imp 1393 5700
all 5701
all 5702
all 5703
spec 1433 1655 1434
spec 5704 898 5705
spec 5694 1 5706
spec 5686 1655 5707
spec 5679 8 5708
mp 1358 5709 1440
+ 1654 897
= 5711 1654
+ 1670 917
= 5713 1670
+ 1797 1102
= 5715 1797
imp 5714 5716
imp 1358 5717
+ 1690 940
= 5719 8
+ 1805 1110
= 5721 1388
imp 5720 5722
imp 1358 5723
all 5724
+ 1711 965
= 5726 8
+ 1814 1119
= 5728 372
imp 5727 5729
imp 1393 5730
all 5731
all 5732
+ 5653 113
= 5734 8
+ 54 5653
+ 5736 1060
= 5737 372
imp 5735 5738
imp 1393 5739
all 5740
all 5741
all 5742
spec 1433 1654 1434
spec 5743 897 5744
spec 5733 1 5745
spec 5725 1654 5746
spec 5718 20 5747
mp 1358 5748 1440
+ 1653 896
= 5750 1653
+ 1669 916
= 5752 1669
+ 1842 1147
= 5754 1842
imp 5753 5755
imp 1358 5756
+ 1689 939
= 5758 8
+ 1850 1155
= 5760 1388
imp 5759 5761
imp 1358 5762
all 5763
+ 1710 964
= 5765 8
+ 1859 1164
= 5767 372
imp 5766 5768
imp 1393 5769
all 5770
all 5771
+ 5652 113
= 5773 8
+ 54 5652
+ 5775 1060
= 5776 372
imp 5774 5777
imp 1393 5778
all 5779
all 5780
all 5781
spec 1433 1653 1434
spec 5782 896 5783
spec 5772 1 5784
spec 5764 1653 5785
spec 5757 113 5786
mp 1358 5787 1440
+ 1652 895
= 5789 1652
+ 1668 915
= 5791 1668
+ 1887 1192
= 5793 1887
imp 5792 5794
imp 1358 5795
+ 1688 938
= 5797 8
+ 1895 1200
= 5799 1388
imp 5798 5800
imp 1358 5801
all 5802
+ 1709 963
= 5804 8
+ 1904 1209
= 5806 372
imp 5805 5807
imp 1393 5808
all 5809
all 5810
+ 5651 113
= 5812 8
+ 54 5651
+ 5814 1060
= 5815 372
imp 5813 5816
imp 1393 5817
all 5818
all 5819
all 5820
spec 1433 1652 1434
spec 5821 895 5822
spec 5811 1 5823
spec 5803 1652 5824
spec 5796 128 5825
mp 1358 5826 1440
+ 1932 1237
= 5828 1932
imp 4345 5829
imp 1358 5830
+ 1940 1245
= 5832 1388
imp 4351 5833
imp 1358 5834
all 5835
+ 1949 1254
= 5837 372
imp 4358 5838
imp 1393 5839
all 5840
all 5841
+ 54 4158
+ 5843 1060
= 5844 372
imp 4366 5845
imp 1393 5846
all 5847
all 5848
all 5849
spec 1433 1651 1434
spec 5850 894 5851
spec 5842 1 5852
spec 5836 1651 5853
spec 5831 237 5854
mp 1358 5855 1440
mp 4343 5856 4407
mp 5790 5827 5857
mp 5751 5788 5858
mp 5712 5749 5859
mp 5673 5710 5860
mp 5629 5671 5861
= 548 3158
+ 3158 0
= 569 5864
imp 105 5865
imp 5863 5866
= 660 8
+ 660 20
= 5869 11
imp 281 5870
imp 5868 5871
all 5872
all 5873
spec 351 362 796
spec 5874 0 5875
spec 5615 1657 5876
spec 5867 900 5877
mp 2007 5878 3256
mp 1315 5879 3788
subst 4749 5627 4443 5862 5880
mp 4745 5626 5881
subst 4437 4444 4124 4744 5882
mp 4414 4436 5883
mp 2454 5884 3101
subst 4108 4125 3866 4413 5885
mp 4107 4121 5886
subst 3860 3867 885 4106 5887
spec 353 795 796
subst 3857 3858 885 5888 5889
mp 3832 3856 5890
mp 3831 5891 5374
subst 872 3795 885 3830 5892
subst 872 885 863 3793 5893
mp 869 870 5894
intro 5895
mp 811 867 5896
+ 801 0
= 5898 783
imp 5899 95
all 5900
imp 5901 95
+ 823 0
= 5903 816
imp 5904 95
all 5905
imp 5906 95
+ 816 8
= 829 5908
imp 5909 95
all 5910
imp 5911 95
imp 109 5912
imp 5907 5913
+ 1331 0
= 5915 844
imp 5916 95
all 5917
imp 5918 95
+ 1333 0
+ 844 8
= 5920 5921
imp 5922 95
all 5923
imp 5924 95
imp 109 5925
imp 5919 5926
all 5927
+ 661 362
+ 5929 237
+ 5930 685
+ 5931 695
+ 5932 0
= 5933 113
imp 5934 95
all 5935
imp 5936 95
+ 5932 20
+ 5938 0
= 5939 136
imp 5940 95
all 5941
imp 5942 95
imp 109 5943
imp 5937 5944
all 5945
all 5946
spec 145 862 796
spec 5947 794 5948
spec 5928 0 5949
spec 5914 20 5950
+ 570 0
= 5952 569
imp 5953 95
all 5954
imp 5955 95
+ 800 0
= 5957 782
imp 5958 95
all 5959
imp 5960 95
+ 822 0
= 5962 814
imp 5963 95
all 5964
imp 5965 95
= 573 8
imp 5967 95
all 5968
imp 5969 95
+ 814 8
= 5903 5971
imp 5972 95
all 5973
imp 5974 95
imp 5970 5975
imp 5966 5976
+ 1330 0
= 5978 842
imp 5979 95
all 5980
imp 5981 95
+ 1633 0
+ 842 8
= 5983 5984
imp 5985 95
all 5986
imp 5987 95
imp 109 5988
imp 5982 5989
all 5990
+ 5931 0
= 5992 113
imp 5993 95
all 5994
imp 5995 95
+ 5931 20
+ 5997 0
= 5998 136
imp 5999 95
all 6000
imp 6001 95
imp 109 6002
imp 5996 6003
all 6004
all 6005
spec 145 861 796
spec 6006 793 6007
spec 5991 734 6008
spec 5977 767 6009
= 549 554
imp 6011 95
all 6012
imp 6013 95
+ 799 0
= 6015 781
imp 6016 95
all 6017
imp 6018 95
+ 821 0
= 6020 813
imp 6021 95
all 6022
imp 6023 95
= 557 8
imp 6025 95
all 6026
imp 6027 95
+ 813 8
= 5962 6029
imp 6030 95
all 6031
imp 6032 95
imp 6028 6033
imp 6024 6034
+ 1329 0
= 6036 841
imp 6037 95
all 6038
imp 6039 95
+ 2023 0
+ 841 8
= 6041 6042
imp 6043 95
all 6044
imp 6045 95
imp 109 6046
imp 6040 6047
all 6048
+ 5930 0
= 6050 113
imp 6051 95
all 6052
imp 6053 95
+ 5930 20
+ 6055 0
= 6056 136
imp 6057 95
all 6058
imp 6059 95
imp 109 6060
imp 6054 6061
all 6062
all 6063
spec 145 860 796
spec 6064 792 6065
spec 6049 362 6066
spec 6035 751 6067
+ 798 0
= 6069 780
imp 6070 95
all 6071
imp 6072 95
+ 820 0
= 6074 812
imp 6075 95
all 6076
imp 6077 95
+ 812 8
= 6020 6079
imp 6080 95
all 6081
imp 6082 95
imp 122 6083
imp 6078 6084
+ 1328 0
= 6086 840
imp 6087 95
all 6088
imp 6089 95
+ 2294 0
+ 840 8
= 6091 6092
imp 6093 95
all 6094
imp 6095 95
imp 109 6096
imp 6090 6097
all 6098
+ 5929 0
= 6100 113
imp 6101 95
all 6102
imp 6103 95
+ 5929 20
+ 6105 0
= 6106 136
imp 6107 95
all 6108
imp 6109 95
imp 109 6110
imp 6104 6111
all 6112
all 6113
spec 145 859 796
spec 6114 791 6115
spec 6099 8 6116
spec 6085 1 6117
= 129 8
imp 6119 95
all 6120
imp 6121 95
+ 362 8
= 6074 6123
imp 6124 95
all 6125
imp 6126 95
imp 6122 6127
imp 640 6128
+ 2468 0
= 6130 569
imp 6131 95
all 6132
imp 6133 95
imp 109 6134
imp 646 6135
all 6136
= 662 113
imp 6138 95
all 6139
imp 6140 95
+ 661 20
+ 6142 0
= 6143 136
imp 6144 95
all 6145
imp 6146 95
imp 109 6147
imp 6141 6148
all 6149
all 6150
spec 145 238 796
spec 6151 128 6152
spec 6137 20 6153
spec 6129 8 6154
mp 750 6155 796
imp 2288 6122
spec 111 20 796
spec 6157 8 6158
mp 40 6159 796
mp 118 6156 6160
mp 6073 6118 6161
mp 671 6162 796
mp 6019 6068 6163
= 362 751
imp 2011 6028
spec 111 362 796
spec 6166 751 6167
= 0 554
refl 751
law 6170
subst 6169 751 362 796 6171
mp 6165 6168 6172
mp 6014 6164 6173
mp 5961 6010 6174
= 734 767
imp 1621 5970
spec 111 734 796
spec 6177 767 6178
= 0 569
refl 767
law 6181
subst 6180 767 734 796 6182
mp 6176 6179 6183
mp 5956 6175 6184
mp 5902 5951 6185
spec 111 0 796
spec 110 20 6187
refl 20
law 6189
subst 317 20 0 796 6190
mp 502 6188 6191
mp 410 6186 6192
mp 807 5897 6193
mp 790 797 6194
intro 6195
intro 6196
intro 6197
intro 6198
intro 6199
intro 6200
gen 6201
gen 6202
gen 6203
gen 6204
gen 6205
gen 6206
gen 6207
spec 779 548 6208
spec 765 362 6209
spec 744 237 6210
spec 723 128 6211
spec 703 113 6212
spec 684 20 6213
spec 659 8 6214
mp 640 6215 796
mp 634 6216 796
mp 618 6217 796
mp 555 6218 796
mp 571 6219 796
mp 280 6220 796
intro 6221
= 746 533
imp 6223 95
all 6224
imp 6225 95
= 636 660
imp 6227 95
all 6228
imp 6229 95
= 11 660
imp 6231 95
all 6232
imp 6233 95
+ 8 548
s 6235
+ 6236 0
+ 660 660
= 6237 6238
imp 6239 95
all 6240
imp 6241 95
imp 6234 6242
imp 6230 6243
= 161 685
imp 6245 95
all 6246
imp 6247 95
= 11 685
imp 6249 95
all 6250
imp 6251 95
+ 8 20
s 6253
+ 6254 0
+ 685 685
= 6255 6256
imp 6257 95
all 6258
imp 6259 95
imp 6252 6260
imp 6248 6261
all 6262
+ 113 113
= 6255 6264
imp 6265 95
all 6266
imp 6267 95
imp 410 6268
imp 303 6269
all 6270
all 6271
+ 6264 0
= 6273 6253
imp 6274 95
all 6275
imp 6276 95
imp 6277 95
+ 128 128
+ 6279 0
= 6280 8
imp 6281 95
all 6282
imp 6283 95
imp 6284 95
= 10 6279
imp 6286 95
all 6287
imp 6288 95
imp 6285 6289
+ 20 20
spec 233 6291 796
spec 6290 16 6292
+ 6264 6253
s 6294
+ 6295 0
= 6296 6294
imp 6297 95
all 6298
imp 6299 95
+ 6291 16
spec 173 6301 796
+ 160 8
+ 6303 6264
+ 6304 0
= 6305 6294
imp 6306 95
all 6307
imp 6308 95
= 6296 6304
imp 6310 95
all 6311
imp 6312 95
+ 20 113
+ 6279 6314
s 6315
+ 6316 0
+ 258 20
+ 6318 6279
= 6317 6319
imp 6320 95
all 6321
imp 6322 95
+ 6319 0
= 6324 8
imp 6325 95
all 6326
imp 6327 95
= 6317 8
imp 6329 95
all 6330
imp 6331 95
imp 6328 6332
imp 6323 6333
+ 600 734
s 6335
+ 6336 0
= 6337 20
imp 6338 95
all 6339
imp 6340 95
= 6337 8
imp 6342 95
all 6343
imp 6344 95
imp 109 6345
imp 6341 6346
all 6347
+ 10 6291
s 6301
spec 126 6350 796
spec 6348 6349 6351
spec 6334 6301 6352
+ 6350 1
= 6354 6349
spec 6311 1 796
+ 6295 1
= 6357 0
s 57
* 6359 20
+ 6360 57
+ 873 6361
+ 61 6362
= 0 6304
= 6304 0
+ 355 57
+ 873 6366
+ 61 6367
+ 6360 1
+ 889 6369
+ 54 6370
+ 6368 6371
+ 6367 6370
= 6373 6362
+ 890 57
+ 874 6375
* 6359 113
+ 6377 1
+ 355 6378
+ 6376 6379
+ 6377 57
+ 874 6381
= 6380 6382
+ 61 6376
+ 54 6379
+ 6384 6385
+ 61 6382
= 6386 6387
imp 6383 6388
imp 1028 6389
+ 891 57
+ 875 6391
* 6359 128
+ 6393 1
+ 890 6394
+ 6392 6395
= 6396 8
+ 61 6392
+ 54 6395
+ 6398 6399
= 6400 948
imp 6397 6401
imp 1028 6402
all 6403
+ 892 57
+ 876 6405
* 6359 237
+ 6407 1
+ 891 6408
+ 6406 6409
= 6410 8
+ 61 6406
+ 54 6409
+ 6412 6413
= 6414 372
imp 6411 6415
imp 1046 6416
all 6417
all 6418
+ 1645 113
= 6420 8
+ 61 1645
+ 6422 1060
= 6423 372
imp 6421 6424
imp 1046 6425
all 6426
all 6427
all 6428
spec 1076 6367 1089
spec 6429 6370 6430
spec 6419 57 6431
spec 6404 6362 6432
spec 6390 0 6433
mp 1028 6434 1095
+ 6366 6369
= 6436 6361
+ 6375 6378
= 6438 6381
+ 61 6375
+ 54 6378
+ 6440 6441
+ 61 6381
= 6442 6443
imp 6439 6444
imp 1028 6445
+ 6391 6394
= 6447 8
+ 61 6391
+ 54 6394
+ 6449 6450
= 6451 948
imp 6448 6452
imp 1028 6453
all 6454
+ 6405 6408
= 6456 8
+ 61 6405
+ 54 6408
+ 6458 6459
= 6460 372
imp 6457 6461
imp 1046 6462
all 6463
all 6464
+ 1644 113
= 6466 8
+ 61 1644
+ 6468 1060
= 6469 372
imp 6467 6470
imp 1046 6471
all 6472
all 6473
all 6474
spec 1076 6366 1089
spec 6475 6369 6476
spec 6465 57 6477
spec 6455 6361 6478
spec 6446 8 6479
mp 1028 6480 1095
+ 1 6359
= 6482 6359
* 6359 0
+ 6484 1
+ 1972 6485
+ 6484 57
= 6486 6487
imp 1028 6488
imp 6483 6489
+ 6484 8
= 6486 6491
imp 1283 6492
imp 6483 6493
all 6494
= 6482 20
= 6486 372
imp 1283 6497
imp 6496 6498
all 6499
all 6500
+ 6484 113
+ 1972 6502
= 6503 372
imp 1294 6504
imp 6496 6505
all 6506
all 6507
all 6508
+ 996 6502
= 6510 372
imp 366 6511
imp 6496 6512
all 6513
all 6514
all 6515
all 6516
spec 1015 6359 1016
spec 6517 57 6518
spec 6509 1 6519
spec 6501 6359 6520
spec 6495 57 6521
spec 6490 20 6522
spec 6 6359 796
mp 6483 6523 6524
mp 1028 6525 1095
mp 6437 6481 6526
mp 6374 6435 6527
= 6291 6371
= 10 6368
+ 873 6376
= 6303 6531
= 6264 0
+ 6531 0
= 6304 6534
imp 6533 6535
imp 6532 6536
= 6318 8
= 6279 0
= 6319 11
imp 6539 6540
imp 6538 6541
all 6542
+ 235 113
= 6544 8
+ 6544 20
= 6546 11
imp 281 6547
imp 6545 6548
all 6549
all 6550
spec 351 10 796
spec 6551 6291 6552
spec 6543 6368 6553
spec 6537 6371 6554
= 6303 0
+ 54 6367
+ 355 1
+ 889 6558
+ 61 6559
+ 6557 6560
+ 6367 6559
= 6562 6367
+ 890 1
+ 355 6564
+ 6376 6565
= 6566 6376
+ 54 6376
+ 61 6565
+ 6568 6569
= 6570 6384
imp 6567 6571
imp 905 6572
+ 891 1
+ 890 6574
+ 6392 6575
= 6576 8
+ 54 6392
+ 61 6575
+ 6578 6579
= 6580 948
imp 6577 6581
imp 905 6582
all 6583
+ 892 1
+ 891 6585
+ 6406 6586
= 6587 8
+ 54 6406
+ 61 6586
+ 6589 6590
= 6591 372
imp 6588 6592
imp 953 6593
all 6594
all 6595
+ 54 1645
+ 6597 988
= 6598 372
imp 6421 6599
imp 953 6600
all 6601
all 6602
all 6603
spec 1004 6367 1017
spec 6604 6559 6605
spec 6596 57 6606
spec 6584 6367 6607
spec 6573 0 6608
mp 905 6609 1023
+ 6366 6558
= 6611 6366
+ 6375 6564
= 6613 6375
+ 54 6564
+ 6440 6615
= 6616 6440
imp 6614 6617
imp 1028 6618
+ 6391 6574
= 6620 8
+ 54 6574
+ 6449 6622
= 6623 948
imp 6621 6624
imp 1028 6625
all 6626
+ 6405 6585
= 6628 8
+ 54 6585
+ 6458 6630
= 6631 372
imp 6629 6632
imp 1046 6633
all 6634
all 6635
spec 6475 6558 6476
spec 6636 57 6637
spec 6627 6366 6638
spec 6619 8 6639
mp 1028 6640 1095
spec 2249 20 2269
mp 1358 6642 1440
mp 1028 6643 1095
mp 6612 6641 6644
mp 6563 6610 6645
= 0 6560
= 9 6557
+ 889 6376
= 160 6649
+ 6649 0
= 6303 6651
imp 105 6652
imp 6650 6653
= 258 8
= 6318 11
imp 281 6656
imp 6655 6657
all 6658
= 235 8
+ 235 20
= 6661 11
imp 281 6662
imp 6660 6663
all 6664
all 6665
spec 351 9 796
spec 6666 0 6667
spec 6659 6557 6668
spec 6654 6560 6669
= 160 0
+ 57 8
= 2810 0
+ 889 6366
+ 54 6674
+ 873 6558
+ 54 6676
+ 6675 6677
+ 6674 6676
= 6679 6367
+ 355 6375
+ 874 6564
+ 6681 6682
= 6683 6376
+ 54 6681
+ 54 6682
+ 6685 6686
= 6687 6568
imp 6684 6688
imp 1358 6689
+ 890 6391
+ 875 6574
+ 6691 6692
= 6693 8
+ 54 6691
+ 54 6692
+ 6695 6696
= 6697 1388
imp 6694 6698
imp 1358 6699
all 6700
+ 891 6405
+ 876 6585
+ 6702 6703
= 6704 8
+ 54 6702
+ 54 6703
+ 6706 6707
= 6708 372
imp 6705 6709
imp 1393 6710
all 6711
all 6712
+ 2481 113
= 6714 8
+ 54 2481
+ 6716 1060
= 6717 372
imp 6715 6718
imp 1393 6719
all 6720
all 6721
all 6722
spec 1433 6674 1434
spec 6723 6676 6724
spec 6713 1 6725
spec 6701 6367 6726
spec 6690 0 6727
mp 1358 6728 1440
+ 54 6375
+ 61 6564
+ 6730 6731
= 6732 6440
imp 6614 6733
imp 905 6734
+ 54 6391
+ 61 6574
+ 6736 6737
= 6738 948
imp 6621 6739
imp 905 6740
all 6741
+ 54 6405
+ 61 6585
+ 6743 6744
= 6745 372
imp 6629 6746
imp 953 6747
all 6748
all 6749
+ 54 1644
+ 6751 988
= 6752 372
imp 6467 6753
imp 953 6754
all 6755
all 6756
all 6757
spec 1004 6366 1017
spec 6758 6558 6759
spec 6750 57 6760
spec 6742 6366 6761
spec 6735 8 6762
mp 905 6763 1023
mp 6612 6764 6644
mp 6680 6729 6765
= 8 6677
= 57 6675
+ 889 6681
= 57 6769
+ 6769 0
= 2810 6771
imp 281 6772
imp 6770 6773
= 1293 11
imp 2288 6775
imp 2804 6776
all 6777
spec 2815 8 2816
spec 6778 6675 6779
spec 6774 6677 6780
= 57 6674
spec 2824 6674 2826
= 57 6366
spec 2830 6366 2836
spec 2840 57 2846
mp 2878 6786 2889
mp 6784 6785 6787
mp 6782 6783 6788
mp 6768 6781 6789
+ 889 6682
= 0 6791
= 6791 0
+ 1 6676
+ 1 6682
= 6795 5
= 6682 0
+ 8 6558
+ 20 6564
= 6799 28
= 6564 0
= 6564 2
refl 6558
law 6803
subst 6802 355 1 2975 6804
subst 6801 1357 1 2930 6805
refl 6798
law 6807
subst 6800 6558 1 6806 6808
+ 0 6564
= 6682 6810
refl 6676
law 6812
subst 6811 873 8 3138 6813
subst 6797 6798 3114 6809 6814
subst 6797 3114 8 3116 6815
refl 6794
law 6817
subst 6796 6676 8 6816 6818
+ 0 6682
= 6791 6820
refl 6677
law 6822
subst 6821 54 1 2997 6823
subst 6793 6794 3108 6819 6824
subst 6793 3108 8 3109 6825
subst 6792 6677 8 6826 6823
mp 6767 6790 6827
subst 6673 6678 6557 6766 6828
spec 353 8 796
subst 6671 6672 6557 6829 6830
mp 6648 6670 6831
+ 873 6565
= 0 6833
= 6833 0
+ 0 6559
+ 8 6565
= 6837 11
= 6565 0
+ 1 6558
+ 1 6564
= 6841 5
refl 6840
law 6843
subst 6842 6558 1 6806 6844
= 6565 6810
refl 6559
law 6847
subst 6846 889 1 2986 6848
subst 6839 6840 1357 6845 6849
subst 6839 1357 1 2930 6850
refl 6836
law 6852
subst 6838 6559 1 6851 6853
+ 0 6565
= 6833 6855
refl 6560
law 6857
subst 6856 61 0 3782 6858
subst 6835 6836 2 6854 6859
subst 6835 2 0 3760 6860
subst 6834 6560 0 6861 6858
mp 6647 6832 6862
subst 6556 6561 6368 6646 6863
mp 6530 6555 6864
+ 874 1
+ 889 6866
+ 54 6867
+ 6868 6868
+ 6867 6867
= 6870 6370
+ 875 1
+ 355 6872
+ 6873 6873
= 6874 6379
+ 54 6873
+ 6876 6876
= 6877 6385
imp 6875 6878
imp 1358 6879
+ 876 1
+ 890 6881
+ 6882 6882
= 6883 8
+ 54 6882
+ 6885 6885
= 6886 1388
imp 6884 6887
imp 1358 6888
all 6889
+ 877 1
+ 891 6891
+ 6892 6892
= 6893 8
+ 54 6892
+ 6895 6895
= 6896 372
imp 6894 6897
imp 1393 6898
all 6899
all 6900
+ 1652 113
= 6902 8
+ 54 1652
+ 6904 1060
= 6905 372
imp 6903 6906
imp 1393 6907
all 6908
all 6909
all 6910
spec 1433 6867 1434
spec 6911 6867 6912
spec 6901 1 6913
spec 6890 6370 6914
spec 6880 0 6915
mp 1358 6916 1440
+ 6866 6866
= 6918 6369
+ 6872 6872
= 6920 6378
+ 54 6872
+ 6922 6922
= 6923 6441
imp 6921 6924
imp 1358 6925
+ 6881 6881
= 6927 8
+ 54 6881
+ 6929 6929
= 6930 1388
imp 6928 6931
imp 1358 6932
all 6933
+ 6891 6891
= 6935 8
+ 54 6891
+ 6937 6937
= 6938 372
imp 6936 6939
imp 1393 6940
all 6941
all 6942
+ 1651 113
= 6944 8
+ 54 1651
+ 6946 1060
= 6947 372
imp 6945 6948
imp 1393 6949
all 6950
all 6951
all 6952
spec 1433 6866 1434
spec 6953 6866 6954
spec 6943 1 6955
spec 6934 6369 6956
spec 6926 8 6957
mp 1358 6958 1440
+ 57 57
= 6960 6359
+ 1973 1973
= 6962 6485
imp 1358 6963
imp 6961 6964
= 6962 6491
imp 3555 6966
imp 6961 6967
all 6968
= 6960 20
= 6962 372
imp 3555 6971
imp 6970 6972
all 6973
all 6974
+ 1973 988
= 6976 372
imp 3566 6977
imp 6970 6978
all 6979
all 6980
all 6981
+ 1068 988
= 6983 372
imp 366 6984
imp 6970 6985
all 6986
all 6987
all 6988
all 6989
spec 1087 57 1088
spec 6990 1 6991
spec 6982 1 6992
spec 6975 6359 6993
spec 6969 1 6994
spec 6965 20 6995
= 6960 0
s 1027
= 6998 185
refl 6998
law 7000
subst 6999 1027 57 1095 7001
addS 57 1
law 7003
subst 6997 6998 6359 7002 7004
mp 6961 6996 7005
mp 1358 7006 1440
mp 6919 6959 7007
mp 6871 6917 7008
= 20 6868
+ 889 6873
= 113 7011
+ 7011 0
= 6264 7013
imp 2288 7014
imp 7012 7015
= 128 8
= 6279 11
imp 653 7018
imp 7017 7019
all 7020
= 780 11
imp 281 7022
imp 667 7023
all 7024
all 7025
spec 351 20 796
spec 7026 20 7027
spec 7021 6868 7028
spec 7016 6868 7029
= 0 7011
= 7011 0
+ 1 6867
+ 1 6873
= 7034 5
= 6873 0
+ 1 6866
+ 1 6872
= 7038 5
= 6872 0
= 6872 2
refl 6866
law 7042
subst 7041 874 20 3075 7043
subst 7040 3022 20 3024 7044
refl 7037
law 7046
subst 7039 6866 20 7045 7047
+ 0 6872
= 6873 7049
refl 6867
law 7051
subst 7050 889 1 2986 7052
subst 7036 7037 3012 7048 7053
subst 7036 3012 20 3013 7054
refl 7033
law 7056
subst 7035 6867 20 7055 7057
+ 0 6873
= 7011 7059
refl 6868
law 7061
subst 7060 54 1 2997 7062
subst 7032 7033 3012 7058 7063
subst 7032 3012 20 3013 7064
subst 7031 6868 20 7065 7062
mp 7010 7030 7066
mp 7010 7067 7066
subst 6533 6869 6371 7009 7068
mp 6529 6865 7069
subst 6365 6372 6363 6528 7070
refl 6349
law 7072
subst 6364 6349 6363 7071 7073
+ 54 6559
+ 6363 7075
+ 6362 6559
= 7077 6362
+ 6382 6565
= 7079 6382
+ 54 6565
+ 6387 7081
= 7082 6387
imp 7080 7083
imp 1028 7084
+ 6393 57
+ 875 7086
+ 7087 6575
= 7088 8
+ 61 7087
+ 54 6575
+ 7090 7091
= 7092 948
imp 7089 7093
imp 1028 7094
all 7095
+ 6407 57
+ 876 7097
+ 7098 6586
= 7099 8
+ 61 7098
+ 54 6586
+ 7101 7102
= 7103 372
imp 7100 7104
imp 1046 7105
all 7106
all 7107
* 6359 362
+ 7109 57
+ 877 7110
+ 7111 113
= 7112 8
+ 61 7111
+ 7114 1060
= 7115 372
imp 7113 7116
imp 1046 7117
all 7118
all 7119
all 7120
spec 1076 6362 1089
spec 7121 6559 7122
spec 7108 57 7123
spec 7096 6362 7124
spec 7085 0 7125
mp 1028 7126 1095
+ 6361 6558
= 7128 6361
+ 6381 6564
= 7130 6381
+ 6443 6615
= 7132 6443
imp 7131 7133
imp 1028 7134
+ 7086 6574
= 7136 8
+ 61 7086
+ 7138 6622
= 7139 948
imp 7137 7140
imp 1028 7141
all 7142
+ 7097 6585
= 7144 8
+ 61 7097
+ 7146 6630
= 7147 372
imp 7145 7148
imp 1046 7149
all 7150
all 7151
+ 7110 113
= 7153 8
+ 61 7110
+ 7155 1060
= 7156 372
imp 7154 7157
imp 1046 7158
all 7159
all 7160
all 7161
spec 1076 6361 1089
spec 7162 6558 7163
spec 7152 57 7164
spec 7143 6361 7165
spec 7135 8 7166
mp 1028 7167 1095
+ 6359 1
= 7169 6359
+ 6487 1278
= 7171 6487
imp 1028 7172
imp 7170 7173
= 7171 6491
imp 1283 7175
imp 7170 7176
all 7177
= 7169 20
= 7171 372
imp 1283 7180
imp 7179 7181
all 7182
all 7183
+ 6487 1060
= 7185 372
imp 1294 7186
imp 7179 7187
all 7188
all 7189
all 7190
+ 6484 128
+ 7192 1060
= 7193 372
imp 366 7194
imp 7179 7195
all 7196
all 7197
all 7198
all 7199
+ 6359 237
= 7201 20
+ 7192 370
= 7203 372
imp 366 7204
imp 7202 7205
all 7206
all 7207
all 7208
all 7209
all 7210
spec 381 6359 796
spec 7211 1 7212
spec 7200 57 7213
spec 7191 1 7214
spec 7184 6359 7215
spec 7178 57 7216
spec 7174 20 7217
spec 3 6359 796
mp 7170 7218 7219
mp 1028 7220 1095
mp 7129 7168 7221
mp 7078 7127 7222
= 1 7075
= 6350 6363
+ 873 6382
= 6295 7226
+ 7226 0
= 6357 7228
imp 3835 7229
imp 7227 7230
= 6316 8
+ 6316 1
= 7233 11
imp 3835 7234
imp 7232 7235
all 7236
= 6336 8
+ 6336 20
= 7239 11
imp 281 7240
imp 7238 7241
all 7242
all 7243
spec 351 6350 796
spec 7244 1 7245
spec 7237 6363 7246
spec 7231 7075 7247
= 6295 0
+ 57 6301
+ 57 6294
= 7251 0
+ 873 6369
+ 61 7253
+ 6675 7254
+ 6674 7253
= 7256 6362
+ 874 6378
+ 6681 7258
= 7259 6382
+ 61 7258
+ 6685 7261
= 7262 6387
imp 7260 7263
imp 905 7264
+ 875 6394
+ 6691 7266
= 7267 8
+ 61 7266
+ 6695 7269
= 7270 948
imp 7268 7271
imp 905 7272
all 7273
+ 876 6408
+ 6702 7275
= 7276 8
+ 61 7275
+ 6706 7278
= 7279 372
imp 7277 7280
imp 953 7281
all 7282
all 7283
+ 6716 988
= 7285 372
imp 6715 7286
imp 953 7287
all 7288
all 7289
all 7290
spec 1004 6674 1017
spec 7291 7253 7292
spec 7284 57 7293
spec 7274 6362 7294
spec 7265 0 7295
mp 905 7296 1023
+ 61 6378
+ 6730 7298
= 7299 6443
imp 6439 7300
imp 905 7301
+ 61 6394
+ 6736 7303
= 7304 948
imp 6448 7305
imp 905 7306
all 7307
+ 61 6408
+ 6743 7309
= 7310 372
imp 6457 7311
imp 953 7312
all 7313
all 7314
spec 6758 6369 6759
spec 7315 57 7316
spec 7308 6361 7317
spec 7302 8 7318
mp 905 7319 1023
mp 6437 7320 6526
mp 7257 7297 7321
= 6301 7254
= 6294 0
= 7251 6771
imp 7324 7325
imp 6770 7326
= 6315 0
+ 57 6315
= 7329 11
imp 7328 7330
imp 2804 7331
all 7332
spec 2815 6301 2816
spec 7333 6675 7334
spec 7327 7254 7335
mp 6768 7336 6789
+ 61 6676
+ 6371 7338
+ 6370 6676
= 7340 7253
+ 6379 6682
= 7342 7258
+ 61 6682
+ 6385 7344
= 7345 7261
imp 7343 7346
imp 905 7347
+ 6395 6692
= 7349 8
+ 61 6692
+ 6399 7351
= 7352 948
imp 7350 7353
imp 905 7354
all 7355
+ 6409 6703
= 7357 8
+ 61 6703
+ 6413 7359
= 7360 372
imp 7358 7361
imp 953 7362
all 7363
all 7364
+ 7109 1
+ 892 7366
+ 7367 113
= 7368 8
+ 54 7367
+ 7370 988
= 7371 372
imp 7369 7372
imp 953 7373
all 7374
all 7375
all 7376
spec 1004 6370 1017
spec 7377 6676 7378
spec 7365 57 7379
spec 7356 7253 7380
spec 7348 0 7381
mp 905 7382 1023
+ 6369 6558
= 7384 6369
+ 6378 6564
= 7386 6378
+ 6441 6731
= 7388 7298
imp 7387 7389
imp 905 7390
+ 6394 6574
= 7392 8
+ 6450 6737
= 7394 948
imp 7393 7395
imp 905 7396
all 7397
+ 6408 6585
= 7399 8
+ 6459 6744
= 7401 372
imp 7400 7402
imp 953 7403
all 7404
all 7405
+ 7366 113
= 7407 8
+ 54 7366
+ 7409 988
= 7410 372
imp 7408 7411
imp 953 7412
all 7413
all 7414
all 7415
spec 1004 6369 1017
spec 7416 6558 7417
spec 7406 57 7418
spec 7398 6369 7419
spec 7391 8 7420
mp 905 7421 1023
+ 6485 1278
= 7423 6485
imp 1358 7424
imp 7170 7425
= 7423 6491
imp 3555 7427
imp 7170 7428
all 7429
= 7423 372
imp 3555 7431
imp 7179 7432
all 7433
all 7434
+ 6485 1060
= 7436 372
imp 3566 7437
imp 7179 7438
all 7439
all 7440
all 7441
spec 7200 1 7213
spec 7442 1 7443
spec 7435 6359 7444
spec 7430 1 7445
spec 7426 20 7446
mp 7170 7447 7219
mp 1358 7448 1440
mp 7385 7422 7449
mp 7341 7383 7450
= 16 7338
+ 889 6379
= 6264 7453
= 6253 0
+ 7453 0
= 6294 7456
imp 7455 7457
imp 7454 7458
= 6279 8
= 6314 0
= 6315 11
imp 7461 7462
imp 7460 7463
all 7464
= 600 8
+ 600 20
= 7467 11
imp 281 7468
imp 7466 7469
all 7470
all 7471
spec 351 6291 796
spec 7472 16 7473
spec 7465 6371 7474
spec 7459 7338 7475
mp 6529 7476 7069
+ 6560 6677
+ 6559 6676
= 7479 6676
+ 6565 6682
= 7481 6682
+ 6569 6686
= 7483 7344
imp 7482 7484
imp 1028 7485
+ 6575 6692
= 7487 8
+ 6579 6696
= 7489 948
imp 7488 7490
imp 1028 7491
all 7492
+ 6586 6703
= 7494 8
+ 6590 6707
= 7496 372
imp 7495 7497
imp 1046 7498
all 7499
all 7500
+ 895 113
= 7502 8
+ 61 895
+ 7504 1060
= 7505 372
imp 7503 7506
imp 1046 7507
all 7508
all 7509
all 7510
spec 1076 6559 1089
spec 7511 6676 7512
spec 7501 57 7513
spec 7493 6676 7514
spec 7486 0 7515
mp 1028 7516 1095
+ 6558 6558
= 7518 6558
+ 6564 6564
= 7520 6564
+ 6615 6731
= 7522 6731
imp 7521 7523
imp 905 7524
+ 6574 6574
= 7526 8
+ 6622 6737
= 7528 948
imp 7527 7529
imp 905 7530
all 7531
+ 6585 6585
= 7533 8
+ 6630 6744
= 7535 372
imp 7534 7536
imp 953 7537
all 7538
all 7539
+ 894 113
= 7541 8
+ 54 894
+ 7543 988
= 7544 372
imp 7542 7545
imp 953 7546
all 7547
all 7548
all 7549
spec 1004 6558 1017
spec 7550 6558 7551
spec 7540 57 7552
spec 7532 6558 7553
spec 7525 8 7554
mp 905 7555 1023
spec 3554 20 3577
mp 1358 7557 1440
mp 1358 7558 1440
mp 7519 7556 7559
mp 7480 7517 7560
= 8 6833
+ 6833 0
= 6253 7563
imp 281 7564
imp 7562 7565
= 6314 11
imp 2288 7567
imp 40 7568
all 7569
spec 351 0 796
spec 350 8 7571
spec 7570 6560 7572
spec 7566 6677 7573
mp 6647 7574 6862
mp 6767 7575 6827
subst 7455 7478 7338 7561 7576
mp 7452 7477 7577
subst 7324 7339 7254 7451 7578
mp 7323 7337 7579
subst 7252 7255 6363 7322 7580
spec 353 6301 796
subst 7249 7250 6363 7581 7582
mp 7225 7248 7583
= 1 6559
spec 5333 6559 5334
= 1 6558
spec 5338 6558 5339
spec 5343 1 5344
mp 5361 7589 5367
mp 7587 7588 7590
mp 7585 7586 7591
mp 7224 7584 7592
subst 6358 7076 6363 7223 7593
subst 6358 6363 6349 7074 7594
mp 6355 6356 7595
intro 7596
mp 6313 6353 7597
+ 6303 0
= 7599 6264
imp 7600 95
all 7601
imp 7602 95
+ 6318 0
= 7604 6279
imp 7605 95
all 7606
imp 7607 95
+ 6279 8
= 6324 7609
imp 7610 95
all 7611
imp 7612 95
imp 6284 7613
imp 7608 7614
+ 6544 0
= 7616 600
imp 7617 95
all 7618
imp 7619 95
+ 6546 0
+ 600 8
= 7621 7622
imp 7623 95
all 7624
imp 7625 95
imp 109 7626
imp 7620 7627
all 7628
+ 238 128
+ 7630 0
= 7631 113
imp 7632 95
all 7633
imp 7634 95
+ 7630 20
+ 7636 0
= 7637 136
imp 7638 95
all 7639
imp 7640 95
imp 109 7641
imp 7635 7642
all 7643
all 7644
spec 145 10 796
spec 7645 6291 7646
spec 7629 6291 7647
spec 7615 16 7648
= 259 128
imp 7650 95
all 7651
imp 7652 95
= 7604 791
imp 7654 95
all 7655
imp 7656 95
imp 109 7657
imp 7653 7658
= 236 237
imp 7660 95
all 7661
imp 7662 95
+ 6661 0
+ 237 8
= 7664 7665
imp 7666 95
all 7667
imp 7668 95
imp 109 7669
imp 7663 7670
all 7671
+ 238 0
= 7673 113
imp 7674 95
all 7675
imp 7676 95
+ 859 0
= 7678 136
imp 7679 95
all 7680
imp 7681 95
imp 109 7682
imp 7677 7683
all 7684
all 7685
spec 145 9 796
spec 7686 20 7687
spec 7672 0 7688
spec 7659 20 7689
mp 303 7690 796
mp 410 7691 796
mp 7603 7649 7692
mp 6277 7693 796
mp 6309 7598 7694
mp 6300 6302 7695
intro 7696
mp 6278 6293 7697
intro 7698
intro 7699
gen 7700
gen 7701
gen 7702
spec 6272 548 7703
spec 6263 237 7704
spec 6244 128 7705
mp 6226 7706 796
mp 610 7707 796
mp 597 796 7708
mp 280 6222 7709
intro 7710
imp 676 95
all 7712
imp 7713 95
imp 565 7714
= 674 6235
+ 20 533
= 694 7717
imp 7718 95
all 7719
imp 7720 95
imp 7716 7721
all 7722
= 694 6253
= 713 6314
imp 7725 95
all 7726
imp 7727 95
imp 7724 7728
all 7729
all 7730
= 114 6253
= 129 6314
imp 7733 95
all 7734
imp 7735 95
imp 7732 7736
all 7737
all 7738
all 7739
s 6314
+ 7741 0
= 7742 128
imp 7743 95
all 7744
imp 7745 95
imp 7746 95
s 734
+ 7748 0
= 7749 8
imp 7750 95
all 7751
imp 7752 95
imp 7753 95
= 11 734
imp 7755 95
all 7756
imp 7757 95
imp 7754 7758
spec 343 6253 796
spec 7759 113 7760
+ 6314 128
s 7762
+ 7763 0
= 7764 7762
imp 7765 95
all 7766
imp 7767 95
+ 6253 113
spec 173 7769 796
+ 791 7741
+ 7771 0
= 7772 7762
imp 7773 95
all 7774
imp 7775 95
= 7764 7771
imp 7777 95
all 7778
imp 7779 95
+ 734 237
s 7781
+ 7782 0
+ 780 7748
= 7783 7784
imp 7785 95
all 7786
imp 7787 95
+ 7784 0
= 7789 8
imp 7790 95
all 7791
imp 7792 95
= 7783 8
imp 7794 95
all 7795
imp 7796 95
imp 7793 7797
imp 7788 7798
+ 570 362
s 7800
+ 7801 0
= 7802 20
imp 7803 95
all 7804
imp 7805 95
= 7802 8
imp 7807 95
all 7808
imp 7809 95
imp 109 7810
imp 7806 7811
all 7812
+ 114 6254
s 7769
spec 126 7815 796
spec 7813 7814 7816
spec 7799 7769 7817
+ 7815 0
= 7819 7814
spec 7778 0 796
+ 7763 8
= 7822 0
+ 875 57
+ 874 7824
+ 873 7825
+ 61 7826
= 0 7771
= 7771 0
+ 61 7011
+ 54 6531
+ 7830 7831
+ 7011 6531
= 7833 7826
+ 355 6882
+ 874 6392
+ 7835 7836
+ 876 57
+ 875 7838
+ 874 7839
= 7837 7840
+ 61 7835
+ 54 7836
+ 7842 7843
+ 61 7840
= 7844 7845
imp 7841 7846
imp 1028 7847
+ 890 6892
+ 875 6406
+ 7849 7850
= 7851 8
+ 61 7849
+ 54 7850
+ 7853 7854
= 7855 948
imp 7852 7856
imp 1028 7857
all 7858
+ 876 1645
+ 1653 7860
= 7861 8
+ 61 1653
+ 54 7860
+ 7863 7864
= 7865 372
imp 7862 7866
imp 1046 7867
all 7868
all 7869
+ 1669 113
= 7871 8
+ 61 1669
+ 7873 1060
= 7874 372
imp 7872 7875
imp 1046 7876
all 7877
all 7878
all 7879
spec 1076 7011 1089
spec 7880 6531 7881
spec 7870 57 7882
spec 7859 7826 7883
spec 7848 0 7884
mp 1028 7885 1095
+ 6873 6376
= 7887 7825
+ 6882 6392
= 7889 7839
+ 6885 6398
+ 61 7839
= 7891 7892
imp 7890 7893
imp 905 7894
+ 6892 6406
= 7896 8
+ 6895 6412
= 7898 948
imp 7897 7899
imp 905 7900
all 7901
+ 1652 1645
= 7903 8
+ 6904 6422
= 7905 372
imp 7904 7906
imp 953 7907
all 7908
all 7909
+ 1668 113
= 7911 8
+ 1887 988
= 7913 372
imp 7912 7914
imp 953 7915
all 7916
all 7917
all 7918
spec 1004 6873 1017
spec 7919 6376 7920
spec 7910 57 7921
spec 7902 7825 7922
spec 7895 8 7923
mp 905 7924 1023
+ 6872 6375
= 7926 7824
+ 6881 6391
= 7928 7838
+ 6929 6449
+ 61 7838
= 7930 7931
imp 7929 7932
imp 905 7933
+ 6891 6405
= 7935 8
+ 6937 6458
= 7937 948
imp 7936 7938
imp 905 7939
all 7940
+ 1651 1644
= 7942 8
+ 6946 6468
= 7944 372
imp 7943 7945
imp 953 7946
all 7947
all 7948
+ 1667 113
= 7950 8
+ 1932 988
= 7952 372
imp 7951 7953
imp 953 7954
all 7955
all 7956
all 7957
spec 1004 6872 1017
spec 7958 6375 7959
spec 7949 57 7960
spec 7941 7824 7961
spec 7934 20 7962
mp 905 7963 1023
+ 1973 1972
= 7965 1277
imp 905 7966
imp 1028 7967
= 904 8
= 7965 948
imp 7969 7970
imp 1028 7971
all 7972
= 7965 372
imp 7969 7974
imp 1046 7975
all 7976
all 7977
spec 4400 57 4401
spec 7978 57 7979
spec 7973 57 7980
spec 7968 113 7981
mp 1028 7982 1095
mp 905 7983 1023
mp 7927 7964 7984
mp 7888 7925 7985
mp 7834 7886 7986
= 6254 7831
= 114 7830
+ 873 7835
= 791 7990
= 7741 0
+ 7990 0
= 7771 7993
imp 7992 7994
imp 7991 7995
= 780 8
= 7748 0
= 7784 11
imp 7998 7999
imp 7997 8000
all 8001
+ 812 20
= 8003 11
imp 281 8004
imp 5218 8005
all 8006
all 8007
spec 351 114 796
spec 8008 6254 8009
spec 8002 7830 8010
spec 7996 7831 8011
= 791 0
+ 54 7011
+ 889 6565
+ 61 8015
+ 8014 8016
+ 7011 8015
= 8018 7011
+ 355 6575
+ 7835 8020
= 8021 7835
+ 54 7835
+ 61 8020
+ 8023 8024
= 8025 7842
imp 8022 8026
imp 905 8027
+ 890 6586
+ 7849 8029
= 8030 8
+ 54 7849
+ 61 8029
+ 8032 8033
= 8034 948
imp 8031 8035
imp 905 8036
all 8037
= 5750 8
+ 54 1653
+ 61 896
+ 8040 8041
= 8042 372
imp 8039 8043
imp 953 8044
all 8045
all 8046
+ 1842 988
= 8048 372
imp 7872 8049
imp 953 8050
all 8051
all 8052
all 8053
spec 1004 7011 1017
spec 8054 8015 8055
spec 8047 57 8056
spec 8038 7011 8057
spec 8028 0 8058
mp 905 8059 1023
+ 6873 6565
= 8061 6873
+ 6882 6575
= 8063 6882
+ 6885 7091
= 8065 6885
imp 8064 8066
imp 1358 8067
+ 6892 6586
= 8069 8
+ 6895 7102
= 8071 1388
imp 8070 8072
imp 1358 8073
all 8074
= 5789 8
+ 54 895
+ 6904 8077
= 8078 372
imp 8076 8079
imp 1393 8080
all 8081
all 8082
+ 1887 1060
= 8084 372
imp 7912 8085
imp 1393 8086
all 8087
all 8088
all 8089
spec 1433 6873 1434
spec 8090 6565 8091
spec 8083 1 8092
spec 8075 6873 8093
spec 8068 8 8094
mp 1358 8095 1440
+ 6872 6564
= 8097 6872
+ 6881 6574
= 8099 6881
+ 6929 6622
= 8101 6929
imp 8100 8102
imp 1358 8103
+ 6891 6585
= 8105 8
+ 6937 6630
= 8107 1388
imp 8106 8108
imp 1358 8109
all 8110
= 4342 8
+ 6946 7543
= 8113 372
imp 8112 8114
imp 1393 8115
all 8116
all 8117
+ 1932 1060
= 8119 372
imp 7951 8120
imp 1393 8121
all 8122
all 8123
all 8124
spec 1433 6872 1434
spec 8125 6564 8126
spec 8118 1 8127
spec 8111 6872 8128
spec 8104 20 8129
mp 1358 8130 1440
spec 4384 113 4404
mp 1028 8132 1095
mp 1358 8133 1440
mp 8098 8131 8134
mp 8062 8096 8135
mp 8019 8060 8136
= 0 8016
= 113 8014
+ 889 7835
= 128 8140
+ 8140 0
= 791 8142
imp 105 8143
imp 8141 8144
spec 3605 0 3606
spec 7025 8014 8146
spec 8145 8016 8147
= 0 8140
= 8140 0
+ 1 7011
+ 1 7835
= 8152 5
= 7835 0
+ 1 6882
= 8155 5
= 6882 0
+ 1 6881
= 8158 5
= 6881 0
= 6881 2
refl 6872
law 8162
subst 8161 875 113 3635 8163
subst 8160 3625 113 3627 8164
refl 7038
law 8166
subst 8159 6872 113 8165 8167
+ 0 6881
= 6882 8169
refl 6873
law 8171
subst 8170 355 1 2975 8172
subst 8157 7038 3565 8168 8173
subst 8157 3565 113 3612 8174
refl 7034
law 8176
subst 8156 6873 113 8175 8177
+ 0 6882
= 7835 8179
refl 7011
law 8181
subst 8180 889 1 2986 8182
subst 8154 7034 3565 8178 8183
subst 8154 3565 113 3612 8184
refl 8151
law 8186
subst 8153 7011 113 8185 8187
+ 0 7835
= 8140 8189
refl 8014
law 8191
subst 8190 54 1 2997 8192
subst 8150 8151 3565 8188 8193
subst 8150 3565 113 3612 8194
subst 8149 8014 113 8195 8192
mp 8139 8148 8196
+ 873 8020
= 0 8198
= 8198 0
+ 0 8015
+ 8 8020
= 8202 11
= 8020 0
+ 1 6565
+ 1 6575
= 8206 5
= 6575 0
+ 1 6574
= 8209 5
= 6574 0
= 6574 2
refl 6564
law 8213
subst 8212 890 1 2964 8214
subst 8211 1357 1 2930 8215
refl 6841
law 8217
subst 8210 6564 1 8216 8218
+ 0 6574
= 6575 8220
refl 6565
law 8222
subst 8221 355 1 2975 8223
subst 8208 6841 1357 8219 8224
subst 8208 1357 1 2930 8225
refl 8205
law 8227
subst 8207 6565 1 8226 8228
+ 0 6575
= 8020 8230
refl 8015
law 8232
subst 8231 889 1 2986 8233
subst 8204 8205 1357 8229 8234
subst 8204 1357 1 2930 8235
refl 8201
law 8237
subst 8203 8015 1 8236 8238
+ 0 8020
= 8198 8240
refl 8016
law 8242
subst 8241 61 0 3782 8243
subst 8200 8201 2 8239 8244
subst 8200 2 0 3760 8245
subst 8199 8016 0 8246 8243
mp 8138 8197 8247
subst 8013 8017 7830 8137 8248
mp 7989 8012 8249
+ 57 6253
+ 57 6314
= 8252 0
+ 54 6769
+ 873 6682
+ 54 8255
+ 8254 8256
+ 6769 8255
= 8258 6531
+ 355 6691
+ 874 6692
+ 8260 8261
= 8262 7836
+ 54 8260
+ 54 8261
+ 8264 8265
= 8266 7843
imp 8263 8267
imp 1358 8268
+ 890 6702
+ 875 6703
+ 8270 8271
= 8272 8
+ 54 8270
+ 54 8271
+ 8274 8275
= 8276 1388
imp 8273 8277
imp 1358 8278
all 8279
+ 2482 4438
= 8281 8
+ 54 2482
+ 54 4438
+ 8283 8284
= 8285 372
imp 8282 8286
imp 1393 8287
all 8288
all 8289
+ 2497 113
= 8291 8
+ 2668 1060
= 8293 372
imp 8292 8294
imp 1393 8295
all 8296
all 8297
all 8298
spec 1433 6769 1434
spec 8299 8255 8300
spec 8290 1 8301
spec 8280 6531 8302
spec 8269 0 8303
mp 1358 8304 1440
= 6693 6392
+ 6695 7351
= 8307 6398
imp 8306 8308
imp 905 8309
+ 6706 7359
= 8311 948
imp 6705 8312
imp 905 8313
all 8314
= 2709 8
+ 61 2487
+ 6716 8317
= 8318 372
imp 8316 8319
imp 953 8320
all 8321
all 8322
+ 2496 113
= 8324 8
+ 2713 988
= 8326 372
imp 8325 8327
imp 953 8328
all 8329
all 8330
all 8331
spec 1004 6681 1017
spec 8332 6682 8333
spec 8323 57 8334
spec 8315 6376 8335
spec 8310 8 8336
mp 905 8337 1023
= 6620 6391
= 6738 6449
imp 8339 8340
imp 905 8341
= 6745 948
imp 6629 8343
imp 905 8344
all 8345
= 2218 8
+ 61 894
+ 6751 8348
= 8349 372
imp 8347 8350
imp 953 8351
all 8352
all 8353
+ 1661 113
= 8355 8
+ 2754 988
= 8357 372
imp 8356 8358
imp 953 8359
all 8360
all 8361
all 8362
spec 1004 6375 1017
spec 8363 6564 8364
spec 8354 57 8365
spec 8346 6375 8366
spec 8342 20 8367
mp 905 8368 1023
spec 2249 113 2269
mp 1358 8370 1440
mp 1028 8371 1095
mp 6614 8369 8372
mp 6684 8338 8373
mp 8259 8305 8374
= 6253 8256
= 57 8254
+ 889 8260
= 57 8378
+ 8378 0
= 8252 8380
imp 7461 8381
imp 8379 8382
= 734 0
+ 57 734
= 8385 11
imp 8384 8386
imp 2804 8387
all 8388
spec 2815 6253 2816
spec 8389 8254 8390
spec 8383 8256 8391
spec 2824 6769 2826
= 57 6681
spec 2830 6681 2836
= 57 6375
spec 2840 6375 2846
spec 2850 57 2856
mp 2878 8398 2889
mp 8396 8397 8399
mp 8394 8395 8400
mp 6770 8393 8401
mp 8377 8392 8402
+ 54 6833
+ 54 6791
+ 8404 8405
+ 6833 6791
= 8407 8255
+ 874 6575
+ 355 6692
+ 8409 8410
= 8411 8261
+ 54 8409
+ 54 8410
+ 8413 8414
= 8415 8265
imp 8412 8416
imp 1358 8417
+ 875 6586
+ 890 6703
+ 8419 8420
= 8421 8
+ 54 8419
+ 54 8420
+ 8423 8424
= 8425 1388
imp 8422 8426
imp 1358 8427
all 8428
= 4927 8
+ 54 1349
+ 54 2488
+ 8431 8432
= 8433 372
imp 8430 8434
imp 1393 8435
all 8436
all 8437
+ 1363 113
= 8439 8
+ 3433 1060
= 8441 372
imp 8440 8442
imp 1393 8443
all 8444
all 8445
all 8446
spec 1433 6833 1434
spec 8447 6791 8448
spec 8438 1 8449
spec 8429 8255 8450
spec 8418 0 8451
mp 1358 8452 1440
= 7487 6692
= 7489 7351
imp 8454 8455
imp 1028 8456
= 7496 948
imp 7495 8458
imp 1028 8459
all 8460
= 4969 8
+ 54 2487
+ 7504 8463
= 8464 372
imp 8462 8465
imp 1046 8466
all 8467
all 8468
+ 915 113
= 8470 8
+ 1578 1060
= 8472 372
imp 8471 8473
imp 1046 8474
all 8475
all 8476
all 8477
spec 1076 6565 1089
spec 8478 6682 8479
spec 8469 57 8480
spec 8461 6682 8481
spec 8457 8 8482
mp 1028 8483 1095
= 7526 6574
= 7528 6737
imp 8485 8486
imp 905 8487
= 7535 948
imp 7534 8489
imp 905 8490
all 8491
= 3512 8
+ 7543 8348
= 8494 372
imp 8493 8495
imp 953 8496
all 8497
all 8498
+ 914 113
= 8500 8
+ 1237 988
= 8502 372
imp 8501 8503
imp 953 8504
all 8505
all 8506
all 8507
spec 1004 6564 1017
spec 8508 6564 8509
spec 8499 57 8510
spec 8492 6564 8511
spec 8488 20 8512
mp 905 8513 1023
spec 3554 113 3577
mp 1358 8515 1440
mp 1358 8516 1440
mp 7521 8514 8517
mp 7482 8484 8518
mp 8408 8453 8519
= 20 8405
= 8 8404
+ 889 8409
= 20 8523
+ 8523 0
= 6314 8525
imp 2288 8526
imp 8524 8527
= 734 11
imp 653 8529
imp 280 8530
all 8531
= 134 11
imp 281 8533
imp 7017 8534
all 8535
all 8536
spec 351 8 796
spec 8537 20 8538
spec 8532 8404 8539
spec 8528 8405 8540
= 0 8523
= 8523 0
+ 1 6833
+ 1 8409
= 8545 5
= 8409 0
+ 20 6575
= 8548 28
refl 6837
law 8550
subst 8549 6565 1 8226 8551
= 8409 8230
refl 6833
law 8554
subst 8553 873 8 3138 8555
subst 8547 6837 3114 8552 8556
subst 8547 3114 8 3116 8557
refl 8544
law 8559
subst 8546 6833 8 8558 8560
+ 0 8409
= 8523 8562
refl 8404
law 8564
subst 8563 54 1 2997 8565
subst 8543 8544 3108 8561 8566
subst 8543 3108 8 3109 8567
subst 8542 8404 8 8568 8565
mp 8522 8541 8569
+ 889 8410
= 0 8571
= 8571 0
+ 1 6791
+ 1 8410
= 8575 5
= 8410 0
+ 1 6692
= 8578 5
= 6692 0
+ 113 6574
= 8581 114
refl 6799
law 8583
subst 8582 6564 1 8216 8584
= 6692 8220
refl 6682
law 8587
subst 8586 874 20 3075 8588
subst 8580 6799 3022 8585 8589
subst 8580 3022 20 3024 8590
refl 6795
law 8592
subst 8579 6682 20 8591 8593
+ 0 6692
= 8410 8595
refl 6791
law 8597
subst 8596 889 1 2986 8598
subst 8577 6795 3012 8594 8599
subst 8577 3012 20 3013 8600
refl 8574
law 8602
subst 8576 6791 20 8601 8603
+ 0 8410
= 8571 8605
refl 8405
law 8607
subst 8606 54 1 2997 8608
subst 8573 8574 3012 8604 8609
subst 8573 3012 20 3013 8610
subst 8572 8405 20 8611 8608
mp 8521 8570 8612
subst 7461 8406 8256 8520 8613
mp 8376 8403 8614
subst 8253 8257 7831 8375 8615
spec 353 6253 796
subst 7992 8251 7831 8616 8617
mp 7988 8250 8618
subst 7829 7832 7827 7987 8619
refl 7814
law 8621
subst 7828 7814 7827 8620 8622
+ 54 7826
+ 8624 8016
+ 7826 8015
= 8626 7826
+ 7840 8020
= 8628 7840
+ 54 7840
+ 8630 8024
= 8631 7845
imp 8629 8632
imp 905 8633
+ 877 57
+ 876 8635
+ 875 8636
+ 8637 8029
= 8638 8
+ 54 8637
+ 8640 8033
= 8641 948
imp 8639 8642
imp 905 8643
all 8644
= 1142 8
+ 54 881
+ 8647 8041
= 8648 372
imp 8646 8649
imp 953 8650
all 8651
all 8652
+ 909 113
= 8654 8
+ 54 909
+ 8656 988
= 8657 372
imp 8655 8658
imp 953 8659
all 8660
all 8661
all 8662
spec 1004 7826 1017
spec 8663 8015 8664
spec 8653 57 8665
spec 8645 7826 8666
spec 8634 0 8667
mp 905 8668 1023
+ 7825 6565
= 8670 7825
+ 7839 6575
= 8672 7839
+ 7892 7091
= 8674 7892
imp 8673 8675
imp 1028 8676
+ 8636 6586
= 8678 8
+ 61 8636
+ 8680 7102
= 8681 948
imp 8679 8682
imp 1028 8683
all 8684
= 1187 8
+ 61 880
+ 8687 8077
= 8688 372
imp 8686 8689
imp 1046 8690
all 8691
all 8692
+ 908 113
= 8694 8
+ 1191 1060
= 8696 372
imp 8695 8697
imp 1046 8698
all 8699
all 8700
all 8701
spec 1076 7825 1089
spec 8702 6565 8703
spec 8693 57 8704
spec 8685 7825 8705
spec 8677 8 8706
mp 1028 8707 1095
+ 7824 6564
= 8709 7824
+ 7838 6574
= 8711 7838
+ 7931 6622
= 8713 7931
imp 8712 8714
imp 1028 8715
+ 8635 6585
= 8717 8
+ 61 8635
+ 8719 6630
= 8720 948
imp 8718 8721
imp 1028 8722
all 8723
= 1232 8
+ 61 879
+ 8726 7543
= 8727 372
imp 8725 8728
imp 1046 8729
all 8730
all 8731
+ 907 113
= 8733 8
+ 1236 1060
= 8735 372
imp 8734 8736
imp 1046 8737
all 8738
all 8739
all 8740
spec 1076 7824 1089
spec 8741 6564 8742
spec 8732 57 8743
spec 8724 7824 8744
spec 8716 20 8745
mp 1028 8746 1095
spec 1282 113 1305
mp 1028 8748 1095
mp 1028 8749 1095
mp 8710 8747 8750
mp 8671 8708 8751
mp 8627 8669 8752
= 7815 8624
+ 889 7840
= 7763 8755
+ 8755 0
= 7822 8757
imp 105 8758
imp 8756 8759
= 7782 8
+ 7782 20
= 8762 11
imp 281 8763
imp 8761 8764
all 8765
= 7801 8
+ 7801 20
= 8768 11
imp 281 8769
imp 8767 8770
all 8771
all 8772
spec 351 7815 796
spec 8773 0 8774
spec 8766 8624 8775
spec 8760 8016 8776
= 7763 0
+ 57 7769
+ 57 7762
= 8780 0
+ 874 6872
+ 873 8782
+ 54 8783
+ 8254 8784
+ 6769 8783
= 8786 7826
+ 875 6881
+ 874 8788
+ 8260 8789
= 8790 7840
+ 54 8789
+ 8264 8792
= 8793 8630
imp 8791 8794
imp 1358 8795
+ 876 6891
+ 875 8797
+ 8270 8798
= 8799 8
+ 54 8798
+ 8274 8801
= 8802 1388
imp 8800 8803
imp 1358 8804
all 8805
= 4000 8
+ 54 3862
+ 8283 8808
= 8809 372
imp 8807 8810
imp 1393 8811
all 8812
all 8813
spec 8299 8783 8300
spec 8814 1 8815
spec 8806 7826 8816
spec 8796 0 8817
mp 1358 8818 1440
+ 6681 8782
= 8820 7825
+ 6691 8788
= 8822 7839
+ 61 8788
+ 6695 8824
= 8825 7892
imp 8823 8826
imp 905 8827
+ 6702 8797
= 8829 8
+ 61 8797
+ 6706 8831
= 8832 948
imp 8830 8833
imp 905 8834
all 8835
= 4039 8
+ 61 3861
+ 6716 8838
= 8839 372
imp 8837 8840
imp 953 8841
all 8842
all 8843
spec 8332 8782 8333
spec 8844 57 8845
spec 8836 7825 8846
spec 8828 8 8847
mp 905 8848 1023
+ 6375 6872
= 8850 7824
+ 6391 6881
= 8852 7838
+ 61 6881
+ 6736 8854
= 8855 7931
imp 8853 8856
imp 905 8857
+ 6405 6891
= 8859 8
+ 61 6891
+ 6743 8861
= 8862 948
imp 8860 8863
imp 905 8864
all 8865
= 1927 8
+ 61 1651
+ 6751 8868
= 8869 372
imp 8867 8870
imp 953 8871
all 8872
all 8873
spec 8363 6872 8364
spec 8874 57 8875
spec 8866 7824 8876
spec 8858 20 8877
mp 905 8878 1023
spec 1977 113 1997
mp 905 8880 1023
mp 1028 8881 1095
mp 8851 8879 8882
mp 8821 8849 8883
mp 8787 8819 8884
= 7769 8784
= 7762 0
= 8780 8380
imp 8887 8888
imp 8379 8889
= 7781 0
+ 57 7781
= 8892 11
imp 8891 8893
imp 2804 8894
all 8895
spec 2815 7769 2816
spec 8896 8254 8897
spec 8890 8784 8898
mp 8377 8899 8402
+ 8256 8014
+ 8255 7011
= 8902 8783
+ 8261 7835
= 8904 8789
+ 8265 8023
= 8906 8792
imp 8905 8907
imp 1358 8908
+ 8271 7849
= 8910 8
+ 8275 8032
= 8912 1388
imp 8911 8913
imp 1358 8914
all 8915
= 4591 8
+ 8284 8040
= 8918 372
imp 8917 8919
imp 1393 8920
all 8921
all 8922
+ 4447 113
= 8924 8
+ 54 4447
+ 8926 1060
= 8927 372
imp 8925 8928
imp 1393 8929
all 8930
all 8931
all 8932
spec 1433 8255 1434
spec 8933 7011 8934
spec 8923 1 8935
spec 8916 8783 8936
spec 8909 0 8937
mp 1358 8938 1440
+ 6682 6873
= 8940 8782
+ 6692 6882
= 8942 8788
+ 7351 6885
= 8944 8824
imp 8943 8945
imp 1028 8946
+ 6703 6892
= 8948 8
+ 7359 6895
= 8950 948
imp 8949 8951
imp 1028 8952
all 8953
= 4633 8
+ 8317 6904
= 8956 372
imp 8955 8957
imp 1046 8958
all 8959
all 8960
+ 2501 113
= 8962 8
+ 4637 1060
= 8964 372
imp 8963 8965
imp 1046 8966
all 8967
all 8968
all 8969
spec 1076 6682 1089
spec 8970 6873 8971
spec 8961 57 8972
spec 8954 8782 8973
spec 8947 8 8974
mp 1028 8975 1095
+ 6564 6872
= 8977 6872
+ 6574 6881
= 8979 6881
+ 6737 6929
= 8981 8854
imp 8980 8982
imp 1028 8983
+ 6585 6891
= 8985 8
+ 6744 6937
= 8987 948
imp 8986 8988
imp 1028 8989
all 8990
= 4675 8
+ 8348 6946
= 8993 372
imp 8992 8994
imp 1046 8995
all 8996
all 8997
+ 2755 1060
= 8999 372
imp 8501 9000
imp 1046 9001
all 9002
all 9003
all 9004
spec 1076 6564 1089
spec 9005 6872 9006
spec 8998 57 9007
spec 8991 6872 9008
spec 8984 20 9009
mp 1028 9010 1095
spec 4715 113 4735
mp 905 9012 1023
mp 1358 9013 1440
mp 8978 9011 9014
mp 8941 8976 9015
mp 8903 8939 9016
+ 889 8261
= 6314 9018
+ 9018 0
= 7762 9020
imp 653 9021
imp 9019 9022
= 734 8
= 7781 11
imp 677 9025
imp 9024 9026
all 9027
= 570 8
+ 570 20
= 9030 11
imp 281 9031
imp 9029 9032
all 9033
all 9034
spec 351 6253 796
spec 9035 113 9036
spec 9028 8256 9037
spec 9023 8014 9038
mp 8376 9039 8614
mp 8139 9040 8196
subst 8887 8901 8784 9017 9041
mp 8886 8900 9042
subst 8781 8785 8624 8885 9043
spec 353 7769 796
subst 8778 8779 8624 9044 9045
mp 8754 8777 9046
mp 8138 9047 8247
subst 7823 8625 7827 8753 9048
subst 7823 7827 7814 8623 9049
mp 7820 7821 9050
intro 9051
mp 7780 7818 9052
+ 791 0
= 9054 6314
imp 9055 95
all 9056
imp 9057 95
+ 780 0
= 9059 734
imp 9060 95
all 9061
imp 9062 95
+ 734 8
= 7789 9064
imp 9065 95
all 9066
imp 9067 95
imp 7753 9068
imp 9063 9069
+ 812 0
= 9071 570
imp 9072 95
all 9073
imp 9074 95
+ 8003 0
+ 570 8
= 9076 9077
imp 9078 95
all 9079
imp 9080 95
imp 109 9081
imp 9075 9082
all 9083
+ 840 0
= 9085 113
imp 9086 95
all 9087
imp 9088 95
+ 5224 0
= 9090 136
imp 9091 95
all 9092
imp 9093 95
imp 109 9094
imp 9089 9095
all 9096
all 9097
spec 145 114 796
spec 9098 6253 9099
spec 9084 6254 9100
spec 9070 113 9101
= 9059 8
imp 9103 95
all 9104
imp 9105 95
imp 8013 9106
spec 111 114 796
spec 9107 6253 9108
mp 7732 9109 796
mp 9058 9102 9110
mp 7746 9111 796
mp 7776 9053 9112
mp 7768 7770 9113
intro 9114
mp 7747 7761 9115
intro 9116
gen 9117
gen 9118
gen 9119
gen 9120
spec 7740 548 9121
spec 7731 237 9122
spec 7723 128 9123
spec 7715 8 9124
mp 571 9125 796
mp 568 796 9126
mp 598 7711 9127
intro 9128
= 636 533
imp 9130 95
all 9131
imp 9132 95
= 642 660
imp 9134 95
all 9135
imp 9136 95
imp 9137 103
imp 6248 103
all 9139
imp 303 103
all 9141
all 9142
= 10 1
imp 9144 95
all 9145
imp 9146 95
imp 9147 95
spec 343 0 796
spec 342 1 9149
= 221 1
imp 9151 95
all 9152
imp 9153 95
spec 173 1 796
= 221 160
imp 9156 95
all 9157
imp 9158 95
imp 178 225
imp 9159 9160
imp 109 225
imp 479 9162
all 9163
spec 126 57 796
spec 9164 185 9165
spec 9161 1 9166
= 221 185
spec 416 0 796
= 6672 0
+ 61 6674
= 0 9
= 9 0
+ 6675 6560
+ 6674 6559
= 9175 6674
+ 6681 6565
= 9177 6681
+ 6685 6569
+ 61 6681
= 9179 9180
imp 9178 9181
imp 905 9182
+ 6691 6575
= 9184 8
+ 6695 6579
= 9186 948
imp 9185 9187
imp 905 9188
all 9189
+ 6702 6586
= 9191 8
+ 6706 6590
= 9193 372
imp 9192 9194
imp 953 9195
all 9196
all 9197
spec 7291 6559 7292
spec 9198 57 9199
spec 9190 6674 9200
spec 9183 0 9201
mp 905 9202 1023
+ 6730 6615
= 9204 6730
imp 6614 9205
imp 1358 9206
+ 6736 6622
= 9208 1388
imp 6621 9209
imp 1358 9210
all 9211
+ 6743 6630
= 9213 372
imp 6629 9214
imp 1393 9215
all 9216
all 9217
+ 6751 1060
= 9219 372
imp 6467 9220
imp 1393 9221
all 9222
all 9223
all 9224
spec 1433 6366 1434
spec 9225 6558 9226
spec 9218 1 9227
spec 9212 6366 9228
spec 9207 8 9229
mp 1358 9230 1440
mp 6612 9231 6644
mp 9176 9203 9232
= 6672 6771
imp 105 9234
imp 6770 9235
spec 2815 0 2816
spec 2814 6675 9237
spec 9236 6560 9238
mp 6768 9239 6789
mp 6647 9240 6862
subst 9170 9174 9171 9233 9241
spec 353 0 796
subst 9173 221 9171 9242 9243
refl 185
law 9245
subst 9172 185 9171 9244 9246
= 1027 0
+ 6675 7075
+ 6685 7081
= 9250 6685
imp 9178 9251
imp 1358 9252
+ 6695 7091
= 9254 1388
imp 9185 9255
imp 1358 9256
all 9257
+ 6706 7102
= 9259 372
imp 9192 9260
imp 1393 9261
all 9262
all 9263
spec 6723 6559 6724
spec 9264 1 9265
spec 9258 6674 9266
spec 9253 0 9267
mp 1358 9268 1440
mp 9176 9269 9232
= 1027 6771
imp 3835 9271
imp 6770 9272
= 1027 11
imp 3835 9274
imp 2804 9275
all 9276
spec 2815 1 2816
spec 9277 6675 9278
spec 9273 7075 9279
mp 6768 9280 6789
mp 7224 9281 7592
subst 9248 9249 6675 9270 9282
spec 353 1 796
subst 2821 1027 6675 9283 9284
mp 6768 9239 9285
mp 6647 9286 6862
subst 9170 9174 9171 9233 9287
subst 9170 9171 185 9247 9288
mp 9168 9169 9289
intro 9290
mp 418 9167 9291
mp 9147 9292 796
mp 9154 9155 9293
intro 9294
mp 9148 9150 9295
intro 9296
gen 9297
gen 9298
gen 9299
spec 9143 548 9300
spec 9140 362 9301
spec 9138 128 9302
mp 9133 9303 796
mp 589 796 9304
mp 183 9129 9305
intro 9306
imp 7716 95
all 9308
imp 9309 95
imp 550 9310
imp 646 9311
= 662 20
imp 9313 95
all 9314
imp 9315 95
= 557 660
imp 7724 95
all 9318
imp 9319 95
imp 9317 9320
imp 9316 9321
all 9322
= 259 20
imp 9324 95
all 9325
imp 9326 95
= 28 685
= 713 6253
imp 9329 95
all 9330
imp 9331 95
imp 9328 9332
imp 9327 9333
all 9334
all 9335
= 129 6253
imp 9337 95
all 9338
imp 9339 95
imp 208 9340
imp 9327 9341
all 9342
all 9343
all 9344
= 6255 128
imp 9346 95
all 9347
imp 9348 95
imp 9349 95
= 7742 8
imp 9351 95
all 9352
imp 9353 95
imp 9354 95
= 11 6314
imp 9356 95
all 9357
imp 9358 95
imp 9355 9359
spec 343 16 796
spec 9360 113 9361
+ 20 136
+ 9363 128
s 9364
+ 9365 0
= 9366 9364
imp 9367 95
all 9368
imp 9369 95
+ 34 113
spec 173 9371 796
+ 258 128
+ 9373 6254
+ 9374 0
= 9375 9364
imp 9376 95
all 9377
imp 9378 95
= 9366 9374
imp 9380 95
all 9381
imp 9382 95
+ 113 134
+ 9384 237
s 9385
+ 9386 0
+ 235 237
+ 9388 7741
= 9387 9389
imp 9390 95
all 9391
imp 9392 95
+ 9389 0
= 9394 8
imp 9395 95
all 9396
imp 9397 95
= 9387 8
imp 9399 95
all 9400
imp 9401 95
imp 9398 9402
imp 9393 9403
+ 128 751
+ 9405 362
s 9406
+ 9407 0
= 9408 20
imp 9409 95
all 9410
imp 9411 95
= 9408 8
imp 9413 95
all 9414
imp 9415 95
imp 109 9416
imp 9412 9417
all 9418
+ 160 113
s 16
+ 9420 9421
s 9371
spec 126 9423 796
spec 9419 9422 9424
spec 9404 9371 9425
+ 9423 57
= 9427 9422
spec 9381 57 796
+ 9365 57
= 9430 0
+ 875 6359
+ 874 9432
+ 873 9433
+ 61 9434
= 0 9374
= 9374 0
+ 889 7825
+ 54 9438
+ 873 6681
+ 61 9440
+ 9439 9441
+ 9438 9440
= 9443 9434
+ 355 7839
+ 874 6691
+ 9445 9446
+ 876 6359
+ 875 9448
+ 874 9449
= 9447 9450
+ 54 9445
+ 61 9446
+ 9452 9453
+ 61 9450
= 9454 9455
imp 9451 9456
imp 905 9457
+ 890 8636
+ 875 6702
+ 9459 9460
= 9461 8
+ 54 9459
+ 61 9460
+ 9463 9464
= 9465 948
imp 9462 9466
imp 905 9467
all 9468
+ 876 2481
+ 1344 9470
= 9471 8
+ 54 1344
+ 61 9470
+ 9473 9474
= 9475 372
imp 9472 9476
imp 953 9477
all 9478
all 9479
+ 1359 113
= 9481 8
+ 1536 988
= 9483 372
imp 9482 9484
imp 953 9485
all 9486
all 9487
all 9488
spec 1004 9438 1017
spec 9489 9440 9490
spec 9480 57 9491
spec 9469 9434 9492
spec 9458 0 9493
mp 905 9494 1023
+ 7825 6681
= 9496 9433
+ 7839 6691
= 9498 9449
+ 54 7839
+ 61 6691
+ 9500 9501
+ 61 9449
= 9502 9503
imp 9499 9504
imp 905 9505
+ 8636 6702
= 9507 8
+ 54 8636
+ 61 6702
+ 9509 9510
= 9511 948
imp 9508 9512
imp 905 9513
all 9514
+ 880 2481
= 9516 8
+ 54 880
+ 61 2481
+ 9518 9519
= 9520 372
imp 9517 9521
imp 953 9522
all 9523
all 9524
+ 1577 988
= 9526 372
imp 8695 9527
imp 953 9528
all 9529
all 9530
all 9531
spec 1004 7825 1017
spec 9532 6681 9533
spec 9525 57 9534
spec 9515 9433 9535
spec 9506 8 9536
mp 905 9537 1023
+ 7824 6375
= 9539 9432
+ 7838 6391
= 9541 9448
+ 7931 6736
+ 61 9448
= 9543 9544
imp 9542 9545
imp 1028 9546
+ 8635 6405
= 9548 8
+ 8719 6743
= 9550 948
imp 9549 9551
imp 1028 9552
all 9553
+ 879 1644
= 9555 8
+ 8726 6751
= 9557 372
imp 9556 9558
imp 1046 9559
all 9560
all 9561
spec 8741 6375 8742
spec 9562 57 9563
spec 9554 9432 9564
spec 9547 20 9565
mp 1028 9566 1095
+ 1277 1972
+ 61 6359
= 9568 9569
imp 6961 9570
imp 1028 9571
= 6960 8
= 9568 948
imp 9573 9574
imp 1028 9575
all 9576
= 9568 372
imp 9573 9578
imp 1046 9579
all 9580
all 9581
spec 1301 57 1302
spec 9582 57 9583
spec 9577 6359 9584
spec 9572 113 9585
mp 1028 9586 1095
mp 6961 9587 7005
mp 9540 9567 9588
mp 9497 9538 9589
mp 9444 9495 9590
= 9421 9441
= 9420 9439
+ 889 9445
= 9373 9594
= 6254 0
+ 9594 0
= 9374 9597
imp 9596 9598
imp 9595 9599
= 9388 8
= 9389 11
imp 7992 9602
imp 9601 9603
all 9604
+ 238 362
= 9606 8
+ 9606 20
= 9608 11
imp 281 9609
imp 9607 9610
all 9611
all 9612
spec 351 9420 796
spec 9613 9421 9614
spec 9605 9439 9615
spec 9600 9441 9616
= 9373 0
+ 54 6649
+ 9619 8014
+ 6649 7011
= 9621 9438
+ 355 6392
+ 9623 7835
= 9624 9445
+ 54 9623
+ 9626 8023
= 9627 9452
imp 9625 9628
imp 1358 9629
+ 890 6406
+ 9631 7849
= 9632 8
+ 54 9631
+ 9634 8032
= 9635 1388
imp 9633 9636
imp 1358 9637
all 9638
= 1837 8
+ 54 1646
+ 9641 8040
= 9642 372
imp 9640 9643
imp 1393 9644
all 9645
all 9646
+ 1663 113
= 9648 8
+ 1841 1060
= 9650 372
imp 9649 9651
imp 1393 9652
all 9653
all 9654
all 9655
spec 1433 6649 1434
spec 9656 7011 9657
spec 9647 1 9658
spec 9639 9438 9659
spec 9630 0 9660
mp 1358 9661 1440
+ 6376 6873
= 9663 7825
+ 6392 6882
= 9665 7839
+ 6578 6885
= 9667 9500
imp 9666 9668
imp 1358 9669
+ 6406 6892
= 9671 8
+ 6589 6895
= 9673 1388
imp 9672 9674
imp 1358 9675
all 9676
= 1882 8
+ 6597 6904
= 9679 372
imp 9678 9680
imp 1393 9681
all 9682
all 9683
+ 1662 113
= 9685 8
+ 1886 1060
= 9687 372
imp 9686 9688
imp 1393 9689
all 9690
all 9691
all 9692
spec 1433 6376 1434
spec 9693 6873 9694
spec 9684 1 9695
spec 9677 7825 9696
spec 9670 8 9697
mp 1358 9698 1440
+ 6449 6929
= 9700 7931
imp 8853 9701
imp 1028 9702
+ 6458 6937
= 9704 948
imp 8860 9705
imp 1028 9706
all 9707
+ 6468 6946
= 9709 372
imp 8867 9710
imp 1046 9711
all 9712
all 9713
+ 1931 1060
= 9715 372
imp 8356 9716
imp 1046 9717
all 9718
all 9719
all 9720
spec 1076 6375 1089
spec 9721 6872 9722
spec 9714 57 9723
spec 9708 7824 9724
spec 9703 20 9725
mp 1028 9726 1095
mp 8851 9727 8882
mp 9664 9699 9728
mp 9622 9662 9729
= 160 9619
+ 889 9623
= 258 9732
+ 9732 0
= 9373 9734
imp 653 9735
imp 9733 9736
= 9388 11
imp 677 9738
imp 6660 9739
all 9740
= 238 8
= 859 11
imp 281 9743
imp 9742 9744
all 9745
all 9746
spec 351 160 796
spec 9747 113 9748
spec 9741 9619 9749
spec 9737 8014 9750
= 258 0
= 1293 0
+ 8254 8405
+ 6769 6791
= 9755 6649
+ 8260 8410
= 9757 9623
+ 8264 8414
= 9759 9626
imp 9758 9760
imp 1358 9761
+ 8270 8420
= 9763 8
+ 8274 8424
= 9765 1388
imp 9764 9766
imp 1358 9767
all 9768
= 2664 8
+ 8283 8432
= 9771 372
imp 9770 9772
imp 1393 9773
all 9774
all 9775
spec 8299 6791 8300
spec 9776 1 9777
spec 9769 6649 9778
spec 9762 0 9779
mp 1358 9780 1440
= 6697 6578
imp 8306 9782
imp 1358 9783
= 6708 1388
imp 6705 9785
imp 1358 9786
all 9787
+ 6716 8463
= 9789 372
imp 8316 9790
imp 1393 9791
all 9792
all 9793
+ 2713 1060
= 9795 372
imp 8325 9796
imp 1393 9797
all 9798
all 9799
all 9800
spec 1433 6681 1434
spec 9801 6682 9802
spec 9794 1 9803
spec 9788 6376 9804
spec 9784 8 9805
mp 1358 9806 1440
mp 6684 9807 8373
mp 9756 9781 9808
= 1293 8380
imp 2288 9810
imp 8379 9811
+ 57 128
= 9813 11
imp 653 9814
imp 2804 9815
all 9816
spec 2815 20 2816
spec 9817 8254 9818
spec 9812 8405 9819
mp 8377 9820 8402
mp 8521 9821 8612
subst 9753 9754 9619 9809 9822
spec 353 20 796
subst 9752 2810 9619 9823 9824
mp 9731 9751 9825
mp 8139 9826 8196
subst 9618 9620 9439 9730 9827
mp 9593 9617 9828
+ 57 16
= 8251 0
+ 61 6833
+ 8254 9832
+ 6769 6833
= 9834 9440
+ 8260 8409
= 9836 9446
+ 61 8409
+ 8264 9838
= 9839 9453
imp 9837 9840
imp 905 9841
+ 8270 8419
= 9843 8
+ 61 8419
+ 8274 9845
= 9846 948
imp 9844 9847
imp 905 9848
all 9849
+ 2482 1349
= 9851 8
+ 61 1349
+ 8283 9853
= 9854 372
imp 9852 9855
imp 953 9856
all 9857
all 9858
+ 2668 988
= 9860 372
imp 8292 9861
imp 953 9862
all 9863
all 9864
all 9865
spec 1004 6769 1017
spec 9866 6833 9867
spec 9859 57 9868
spec 9850 9440 9869
spec 9842 0 9870
mp 905 9871 1023
= 9184 6691
= 9186 9501
imp 9873 9874
imp 905 9875
= 9193 948
imp 9192 9877
imp 905 9878
all 9879
+ 2481 895
= 9881 8
+ 6716 7504
= 9883 372
imp 9882 9884
imp 953 9885
all 9886
all 9887
spec 8332 6565 8333
spec 9888 57 9889
spec 9880 6681 9890
spec 9876 8 9891
mp 905 9892 1023
= 9208 6736
imp 8339 9894
imp 1358 9895
= 9213 1388
imp 6629 9897
imp 1358 9898
all 9899
+ 6751 7543
= 9901 372
imp 8347 9902
imp 1393 9903
all 9904
all 9905
+ 2754 1060
= 9907 372
imp 8356 9908
imp 1393 9909
all 9910
all 9911
all 9912
spec 1433 6375 1434
spec 9913 6564 9914
spec 9906 1 9915
spec 9900 6375 9916
spec 9896 20 9917
mp 1358 9918 1440
mp 6614 9919 8372
mp 9178 9893 9920
mp 9835 9872 9921
= 16 9832
= 8251 8380
imp 7455 9924
imp 8379 9925
= 8252 11
imp 7461 9927
imp 2804 9928
all 9929
spec 2815 16 2816
spec 9930 8254 9931
spec 9926 9832 9932
mp 8377 9933 8402
+ 8016 8404
+ 8015 6833
= 9936 6833
+ 8020 8409
= 9938 8409
+ 8024 8413
= 9940 9838
imp 9939 9941
imp 1028 9942
+ 8029 8419
= 9944 8
+ 8033 8423
= 9946 948
imp 9945 9947
imp 1028 9948
all 9949
= 3428 8
+ 8041 8431
= 9952 372
imp 9951 9953
imp 1046 9954
all 9955
all 9956
+ 916 113
= 9958 8
+ 3432 1060
= 9960 372
imp 9959 9961
imp 1046 9962
all 9963
all 9964
all 9965
spec 1076 8015 1089
spec 9966 6833 9967
spec 9957 57 9968
spec 9950 6833 9969
spec 9943 0 9970
mp 1028 9971 1095
+ 6565 6565
= 9973 6565
+ 6575 6575
= 9975 6575
+ 7091 6579
= 9977 6579
imp 9976 9978
imp 905 9979
+ 6586 6586
= 9981 8
+ 7102 6590
= 9983 948
imp 9982 9984
imp 905 9985
all 9986
= 3473 8
+ 8077 7504
= 9989 372
imp 9988 9990
imp 953 9991
all 9992
all 9993
+ 1192 988
= 9995 372
imp 8471 9996
imp 953 9997
all 9998
all 9999
all 10000
spec 1004 6565 1017
spec 10001 6565 10002
spec 9994 57 10003
spec 9987 6565 10004
spec 9980 8 10005
mp 905 10006 1023
+ 6622 6622
= 10008 6622
imp 8485 10009
imp 1358 10010
+ 6630 6630
= 10012 1388
imp 7534 10013
imp 1358 10014
all 10015
+ 7543 7543
= 10017 372
imp 8493 10018
imp 1393 10019
all 10020
all 10021
+ 1237 1060
= 10023 372
imp 8501 10024
imp 1393 10025
all 10026
all 10027
all 10028
spec 1433 6564 1434
spec 10029 6564 10030
spec 10022 1 10031
spec 10016 6564 10032
spec 10011 20 10033
mp 1358 10034 1440
mp 7521 10035 8517
mp 9974 10007 10036
mp 9937 9972 10037
= 8 8198
+ 8198 0
= 6253 10040
imp 281 10041
imp 10039 10042
spec 7570 8016 7572
spec 10043 8404 10044
mp 8138 10045 8247
mp 8522 10046 8569
subst 7455 9935 9832 10038 10047
mp 9923 9934 10048
subst 9831 9833 9441 9922 10049
spec 353 16 796
subst 9596 9830 9441 10050 10051
mp 9592 9829 10052
subst 9437 9442 9435 9591 10053
refl 9422
law 10055
subst 9436 9422 9435 10054 10056
+ 7827 8254
+ 7826 6769
= 10059 9434
+ 7840 8260
= 10061 9450
+ 7845 8264
= 10063 9455
imp 10062 10064
imp 1028 10065
+ 8637 8270
= 10067 8
+ 61 8637
+ 10069 8274
= 10070 948
imp 10068 10071
imp 1028 10072
all 10073
+ 881 2482
= 10075 8
+ 61 881
+ 10077 8283
= 10078 372
imp 10076 10079
imp 1046 10080
all 10081
all 10082
+ 1146 1060
= 10084 372
imp 8655 10085
imp 1046 10086
all 10087
all 10088
all 10089
spec 1076 7826 1089
spec 10090 6769 10091
spec 10083 57 10092
spec 10074 9434 10093
spec 10066 0 10094
mp 1028 10095 1095
+ 7892 6695
= 10097 9503
imp 9499 10098
imp 1028 10099
+ 8680 6706
= 10101 948
imp 9508 10102
imp 1028 10103
all 10104
+ 8687 6716
= 10106 372
imp 9517 10107
imp 1046 10108
all 10109
all 10110
spec 8702 6681 8703
spec 10111 57 10112
spec 10105 9433 10113
spec 10100 8 10114
mp 1028 10115 1095
mp 9497 10116 9589
mp 10060 10096 10117
= 9423 7827
+ 873 7840
= 9365 10120
+ 10120 0
= 9430 10122
imp 2821 10123
imp 10121 10124
= 9386 8
+ 9386 57
= 10127 11
imp 2821 10128
imp 10126 10129
all 10130
= 9407 8
+ 9407 20
= 10133 11
imp 281 10134
imp 10132 10135
all 10136
all 10137
spec 351 9423 796
spec 10138 57 10139
spec 10131 7827 10140
spec 10125 8254 10141
= 9365 0
+ 57 9371
+ 57 9364
= 10145 0
+ 61 8783
+ 8254 10147
+ 61 8789
+ 8264 10149
= 10150 7845
imp 8791 10151
imp 905 10152
+ 61 8798
+ 8274 10154
= 10155 948
imp 8800 10156
imp 905 10157
all 10158
+ 61 3862
+ 8283 10160
= 10161 372
imp 8807 10162
imp 953 10163
all 10164
all 10165
spec 9866 8783 9867
spec 10166 57 10167
spec 10159 7826 10168
spec 10153 0 10169
mp 905 10170 1023
mp 8787 10171 8884
= 9371 10147
= 9364 0
= 10145 8380
imp 10174 10175
imp 8379 10176
= 9385 0
+ 57 9385
= 10179 11
imp 10178 10180
imp 2804 10181
all 10182
spec 2815 9371 2816
spec 10183 8254 10184
spec 10177 10147 10185
mp 8377 10186 8402
+ 61 8255
+ 10188 8014
+ 61 8261
+ 10190 8023
= 10191 10149
imp 8905 10192
imp 1028 10193
+ 61 8271
+ 10195 8032
= 10196 948
imp 8911 10197
imp 1028 10198
all 10199
+ 61 4438
+ 10201 8040
= 10202 372
imp 8917 10203
imp 1046 10204
all 10205
all 10206
+ 4595 1060
= 10208 372
imp 8925 10209
imp 1046 10210
all 10211
all 10212
all 10213
spec 1076 8255 1089
spec 10214 7011 10215
spec 10207 57 10216
spec 10200 8783 10217
spec 10194 0 10218
mp 1028 10219 1095
mp 8903 10220 9016
= 34 10188
+ 873 8261
= 9363 10223
+ 10223 0
= 9364 10225
imp 653 10226
imp 10224 10227
= 9384 8
= 9385 11
imp 677 10230
imp 10229 10231
all 10232
= 9405 8
+ 9405 20
= 10235 11
imp 281 10236
imp 10234 10237
all 10238
all 10239
spec 351 34 796
spec 10240 113 10241
spec 10233 10188 10242
spec 10228 8014 10243
= 9363 0
+ 61 6791
+ 8404 10246
+ 61 8410
+ 8413 10248
= 10249 10190
imp 8412 10250
imp 905 10251
+ 61 8420
+ 8423 10253
= 10254 948
imp 8422 10255
imp 905 10256
all 10257
+ 61 2488
+ 8431 10259
= 10260 372
imp 8430 10261
imp 953 10262
all 10263
all 10264
+ 3433 988
= 10266 372
imp 8440 10267
imp 953 10268
all 10269
all 10270
all 10271
spec 1004 6833 1017
spec 10272 6791 10273
spec 10265 57 10274
spec 10258 8255 10275
spec 10252 0 10276
mp 905 10277 1023
mp 8408 10278 8519
= 28 10246
= 136 0
= 9363 8525
imp 10281 10282
imp 8524 10283
= 134 0
= 9384 11
imp 10285 10286
imp 280 10287
all 10288
spec 8537 28 8538
spec 10289 8404 10290
spec 10284 10246 10291
mp 8522 10292 8569
+ 8405 8016
+ 6791 8015
= 10295 6791
+ 8410 8020
= 10297 8410
+ 8414 8024
= 10299 10248
imp 10298 10300
imp 905 10301
+ 8420 8029
= 10303 8
+ 8424 8033
= 10305 948
imp 10304 10306
imp 905 10307
all 10308
= 5500 8
+ 8432 8041
= 10311 372
imp 10310 10312
imp 953 10313
all 10314
all 10315
+ 2502 113
= 10317 8
+ 2669 988
= 10319 372
imp 10318 10320
imp 953 10321
all 10322
all 10323
all 10324
spec 1004 6791 1017
spec 10325 8015 10326
spec 10316 57 10327
spec 10309 6791 10328
spec 10302 0 10329
mp 905 10330 1023
+ 6682 6565
= 10332 6682
+ 6692 6575
= 10334 6692
+ 6696 7091
= 10336 6696
imp 10335 10337
imp 1358 10338
+ 6703 6586
= 10340 8
+ 6707 7102
= 10342 1388
imp 10341 10343
imp 1358 10344
all 10345
= 5539 8
+ 8463 8077
= 10348 372
imp 10347 10349
imp 1393 10350
all 10351
all 10352
+ 2714 1060
= 10354 372
imp 8963 10355
imp 1393 10356
all 10357
all 10358
all 10359
spec 1433 6682 1434
spec 10360 6565 10361
spec 10353 1 10362
spec 10346 6682 10363
spec 10339 8 10364
mp 1358 10365 1440
+ 6737 6622
= 10367 6737
imp 8485 10368
imp 1028 10369
+ 6744 6630
= 10371 948
imp 7534 10372
imp 1028 10373
all 10374
+ 8348 7543
= 10376 372
imp 8493 10377
imp 1046 10378
all 10379
all 10380
spec 9005 6564 9006
spec 10381 57 10382
spec 10375 6564 10383
spec 10370 20 10384
mp 1028 10385 1095
mp 7521 10386 8517
mp 10333 10366 10387
mp 10296 10331 10388
= 113 8571
+ 8571 0
= 136 10391
imp 105 10392
imp 10390 10393
spec 7026 0 7027
spec 8536 8405 10395
spec 10394 8016 10396
mp 8521 10397 8612
mp 8138 10398 8247
subst 10281 10294 10246 10389 10399
mp 10280 10293 10400
subst 10245 10247 10188 10279 10401
mp 10222 10244 10402
mp 8139 10403 8196
subst 10174 10189 10147 10221 10404
mp 10173 10187 10405
subst 10146 10148 7827 10172 10406
spec 353 9371 796
subst 10143 10144 7827 10407 10408
mp 10119 10142 10409
mp 8377 10410 8402
subst 9431 10058 9435 10118 10411
subst 9431 9435 9422 10057 10412
mp 9428 9429 10413
intro 10414
mp 9383 9426 10415
+ 9373 0
= 10417 9363
imp 10418 95
all 10419
imp 10420 95
+ 9388 0
= 10422 9384
imp 10423 95
all 10424
imp 10425 95
+ 9384 8
= 9394 10427
imp 10428 95
all 10429
imp 10430 95
imp 9354 10431
imp 10426 10432
+ 9606 0
= 10434 9405
imp 10435 95
all 10436
imp 10437 95
+ 9608 0
+ 9405 8
= 10439 10440
imp 10441 95
all 10442
imp 10443 95
imp 109 10444
imp 10438 10445
all 10446
+ 745 548
+ 10448 0
= 10449 113
imp 10450 95
all 10451
imp 10452 95
+ 10448 20
+ 10454 0
= 10455 136
imp 10456 95
all 10457
imp 10458 95
imp 109 10459
imp 10453 10460
all 10461
all 10462
spec 145 9420 796
spec 10463 34 10464
spec 10447 9421 10465
spec 10433 113 10466
= 129 136
imp 10468 95
all 10469
imp 10470 95
= 236 113
imp 10472 95
all 10473
imp 10474 95
= 579 8
imp 10476 95
all 10477
imp 10478 95
= 10422 136
imp 10480 95
all 10481
imp 10482 95
imp 10479 10483
imp 10475 10484
= 7673 128
imp 10486 95
all 10487
imp 10488 95
= 7678 791
imp 10490 95
all 10491
imp 10492 95
imp 109 10493
imp 10489 10494
all 10495
= 746 113
imp 10497 95
all 10498
imp 10499 95
+ 745 20
+ 10501 0
= 10502 136
imp 10503 95
all 10504
imp 10505 95
imp 109 10506
imp 10500 10507
all 10508
all 10509
spec 145 160 796
spec 10510 8 10511
spec 10496 113 10512
spec 10485 28 10513
mp 9327 10514 796
= 113 28
imp 653 10479
spec 111 113 796
spec 10517 28 10518
= 0 136
refl 28
law 10521
subst 10520 28 113 796 10522
mp 10516 10519 10523
mp 10471 10515 10524
mp 10421 10467 10525
mp 9349 10526 796
mp 9379 10416 10527
mp 9370 9372 10528
intro 10529
mp 9350 9362 10530
intro 10531
intro 10532
gen 10533
gen 10534
gen 10535
gen 10536
spec 9345 548 10537
spec 9336 362 10538
spec 9323 237 10539
spec 9312 128 10540
mp 640 10541 796
mp 555 10542 796
mp 568 796 10543
mp 571 9307 10544
intro 10545
imp 550 225
imp 9137 10547
imp 6231 225
imp 6248 10549
all 10550
imp 193 225
imp 303 10552
all 10553
all 10554
imp 626 95
spec 233 0 796
spec 232 1 10557
+ 113 21
+ 10559 1
s 10560
+ 10561 0
= 10562 10560
imp 10563 95
all 10564
imp 10565 95
+ 23 1
spec 173 10567 796
+ 9420 8
+ 10569 0
= 10570 10560
imp 10571 95
all 10572
imp 10573 95
= 10562 10569
imp 10575 95
all 10576
imp 10577 95
+ 128 345
+ 10579 1
s 10580
+ 10581 0
+ 9373 20
= 10582 10583
imp 10584 95
all 10585
imp 10586 95
+ 10583 0
= 10588 8
imp 10589 95
all 10590
imp 10591 95
= 10582 8
imp 10593 95
all 10594
imp 10595 95
imp 10592 10596
imp 10587 10597
+ 237 365
+ 10599 1
s 10600
+ 10601 0
= 10602 20
imp 10603 95
all 10604
imp 10605 95
= 10602 8
imp 10607 95
all 10608
imp 10609 95
imp 109 10610
imp 10606 10611
all 10612
+ 9 20
+ 10614 0
s 10567
spec 126 10616 796
spec 10613 10615 10617
spec 10598 10567 10618
+ 10616 1
= 10620 10615
spec 10576 1 796
+ 10561 1
= 10623 0
+ 874 57
+ 873 10625
+ 61 10626
= 0 10569
= 10569 0
+ 54 10626
+ 10630 6560
+ 10626 6559
= 10632 10626
+ 54 7825
+ 10634 6569
+ 61 7825
= 10635 10636
imp 8671 10637
imp 905 10638
= 8672 8
+ 9500 6579
= 10641 948
imp 10640 10642
imp 905 10643
all 10644
+ 9509 6590
= 10646 372
imp 8679 10647
imp 953 10648
all 10649
all 10650
+ 880 113
= 10652 8
+ 9518 988
= 10654 372
imp 10653 10655
imp 953 10656
all 10657
all 10658
all 10659
spec 1004 10626 1017
spec 10660 6559 10661
spec 10651 57 10662
spec 10645 10626 10663
spec 10639 0 10664
mp 905 10665 1023
+ 10625 6558
= 10667 10625
+ 61 7824
+ 10669 6615
= 10670 10669
imp 8710 10671
imp 1028 10672
= 8711 8
= 8713 948
imp 10674 10675
imp 1028 10676
all 10677
= 8720 372
imp 8718 10679
imp 1046 10680
all 10681
all 10682
+ 879 113
= 10684 8
+ 8726 1060
= 10686 372
imp 10685 10687
imp 1046 10688
all 10689
all 10690
all 10691
spec 1076 10625 1089
spec 10692 6558 10693
spec 10683 57 10694
spec 10678 10625 10695
spec 10673 8 10696
mp 1028 10697 1095
spec 1282 20 1305
mp 1028 10699 1095
mp 1028 10700 1095
mp 10668 10698 10701
mp 10633 10666 10702
= 10614 10630
= 9420 9438
+ 9438 0
= 10569 10706
imp 105 10707
imp 10705 10708
= 9373 8
= 10583 11
imp 281 10711
imp 10710 10712
all 10713
+ 9388 20
= 10715 11
imp 281 10716
imp 9601 10717
all 10718
all 10719
spec 351 10614 796
spec 10720 0 10721
spec 10714 10630 10722
spec 10709 6560 10723
= 9420 0
+ 6557 6868
+ 6367 6867
= 10727 10626
+ 6568 6876
= 10729 10634
imp 9664 10730
imp 1358 10731
= 9665 8
= 9667 1388
imp 10733 10734
imp 1358 10735
all 10736
= 9673 372
imp 9672 10738
imp 1393 10739
all 10740
all 10741
+ 6597 1060
= 10743 372
imp 6421 10744
imp 1393 10745
all 10746
all 10747
all 10748
spec 1433 6367 1434
spec 10749 6867 10750
spec 10742 1 10751
spec 10737 10626 10752
spec 10732 0 10753
mp 1358 10754 1440
+ 6366 6866
= 10756 10625
+ 6440 6922
= 10758 10669
imp 8851 10759
imp 1028 10760
= 8852 8
= 9700 948
imp 10762 10763
imp 1028 10764
all 10765
= 9704 372
imp 8860 10767
imp 1046 10768
all 10769
all 10770
spec 6475 6866 6476
spec 10771 57 10772
spec 10766 10625 10773
spec 10761 8 10774
mp 1028 10775 1095
spec 1977 20 1997
mp 905 10777 1023
mp 1028 10778 1095
mp 10757 10776 10779
mp 10728 10755 10780
= 9420 6651
imp 2288 10782
imp 6650 10783
= 9373 11
imp 653 10785
imp 6655 10786
all 10787
spec 6666 20 6667
spec 10788 6557 10789
spec 10784 6868 10790
mp 6648 10791 6831
mp 7010 10792 7066
subst 10725 10726 10630 10781 10793
mp 10704 10724 10794
mp 6647 10795 6862
subst 10629 10631 10627 10703 10796
refl 10615
law 10798
subst 10628 10615 10627 10797 10799
+ 10627 7075
+ 10636 7081
= 10802 10636
imp 8671 10803
imp 1028 10804
= 8674 948
imp 10640 10806
imp 1028 10807
all 10808
= 8681 372
imp 8679 10810
imp 1046 10811
all 10812
all 10813
+ 8687 1060
= 10815 372
imp 10653 10816
imp 1046 10817
all 10818
all 10819
all 10820
spec 1076 10626 1089
spec 10821 6559 10822
spec 10814 57 10823
spec 10809 10626 10824
spec 10805 0 10825
mp 1028 10826 1095
mp 10633 10827 10702
= 10616 10627
= 10561 7826
+ 7826 0
= 10623 10831
imp 3835 10832
imp 10830 10833
= 10581 8
+ 10581 1
= 10836 11
imp 3835 10837
imp 10835 10838
all 10839
= 10601 8
+ 10601 20
= 10842 11
imp 281 10843
imp 10841 10844
all 10845
all 10846
spec 351 10616 796
spec 10847 1 10848
spec 10840 10627 10849
spec 10834 7075 10850
= 10561 0
+ 57 10567
+ 57 10560
= 10854 0
+ 873 6866
+ 61 10856
+ 6675 10857
+ 6674 10856
= 10859 10626
+ 61 8782
+ 6685 10861
= 10862 10636
imp 8821 10863
imp 905 10864
= 8822 8
= 8825 948
imp 10866 10867
imp 905 10868
all 10869
= 8832 372
imp 8830 10871
imp 953 10872
all 10873
all 10874
spec 7291 10856 7292
spec 10875 57 10876
spec 10870 10626 10877
spec 10865 0 10878
mp 905 10879 1023
+ 61 6872
+ 6730 10881
= 10882 10669
imp 8851 10883
imp 905 10884
= 8855 948
imp 10762 10886
imp 905 10887
all 10888
= 8862 372
imp 8860 10890
imp 953 10891
all 10892
all 10893
spec 6758 6866 6759
spec 10894 57 10895
spec 10889 10625 10896
spec 10885 8 10897
mp 905 10898 1023
mp 10757 10899 10779
mp 10860 10880 10900
= 10567 10857
= 10560 0
= 10854 6771
imp 10903 10904
imp 6770 10905
= 10580 0
+ 57 10580
= 10908 11
imp 10907 10909
imp 2804 10910
all 10911
spec 2815 10567 2816
spec 10912 6675 10913
spec 10906 10857 10914
mp 6768 10915 6789
+ 10857 7075
+ 10856 6559
= 10918 10856
+ 8782 6565
= 10920 8782
+ 10861 7081
= 10922 10861
imp 10921 10923
imp 1028 10924
+ 8788 6575
= 10926 8
+ 8824 7091
= 10928 948
imp 10927 10929
imp 1028 10930
all 10931
+ 8797 6586
= 10933 8
+ 8831 7102
= 10935 372
imp 10934 10936
imp 1046 10937
all 10938
all 10939
+ 3861 113
= 10941 8
+ 8838 1060
= 10943 372
imp 10942 10944
imp 1046 10945
all 10946
all 10947
all 10948
spec 1076 10856 1089
spec 10949 6559 10950
spec 10940 57 10951
spec 10932 10856 10952
spec 10925 0 10953
mp 1028 10954 1095
+ 6866 6558
= 10956 6866
+ 10881 6615
= 10958 10881
imp 8098 10959
imp 1028 10960
= 8099 8
+ 8854 6622
= 10963 948
imp 10962 10964
imp 1028 10965
all 10966
+ 8861 6630
= 10968 372
imp 8106 10969
imp 1046 10970
all 10971
all 10972
+ 8868 1060
= 10974 372
imp 6945 10975
imp 1046 10976
all 10977
all 10978
all 10979
spec 1076 6866 1089
spec 10980 6558 10981
spec 10973 57 10982
spec 10967 6866 10983
spec 10961 8 10984
mp 1028 10985 1095
spec 4384 20 4404
mp 1028 10987 1095
mp 1358 10988 1440
mp 10957 10986 10989
mp 10919 10955 10990
= 23 10857
= 10559 8783
+ 8783 0
= 10560 10994
imp 3835 10995
imp 10993 10996
= 10579 8
= 10580 11
imp 3835 10999
imp 10998 11000
all 11001
= 10599 8
+ 10599 20
= 11004 11
imp 281 11005
imp 11003 11006
all 11007
all 11008
spec 351 23 796
spec 11009 1 11010
spec 11002 10857 11011
spec 10997 7075 11012
= 10559 0
+ 6868 7338
+ 6867 6676
= 11016 10856
+ 6873 6682
= 11018 8782
+ 6876 7344
= 11020 10861
imp 11019 11021
imp 905 11022
+ 6882 6692
= 11024 8
+ 6885 7351
= 11026 948
imp 11025 11027
imp 905 11028
all 11029
+ 6892 6703
= 11031 8
+ 6895 7359
= 11033 372
imp 11032 11034
imp 953 11035
all 11036
all 11037
+ 6904 988
= 11039 372
imp 6903 11040
imp 953 11041
all 11042
all 11043
all 11044
spec 1004 6867 1017
spec 11045 6676 11046
spec 11038 57 11047
spec 11030 10856 11048
spec 11023 0 11049
mp 905 11050 1023
+ 6922 6731
= 11052 10881
imp 8098 11053
imp 905 11054
+ 6929 6737
= 11056 948
imp 10962 11057
imp 905 11058
all 11059
+ 6937 6744
= 11061 372
imp 8106 11062
imp 953 11063
all 11064
all 11065
+ 6946 988
= 11067 372
imp 6945 11068
imp 953 11069
all 11070
all 11071
all 11072
spec 1004 6866 1017
spec 11073 6558 11074
spec 11066 57 11075
spec 11060 6866 11076
spec 11055 8 11077
mp 905 11078 1023
mp 10957 11079 10989
mp 11017 11051 11080
= 11 7338
= 21 0
= 10559 7013
imp 11083 11084
imp 7012 11085
= 345 0
= 10579 11
imp 11087 11088
imp 7017 11089
all 11090
spec 7026 11 7027
spec 11091 6868 11092
spec 11086 7338 11093
mp 7010 11094 7066
+ 6677 6560
+ 6676 6559
= 11097 6676
+ 6686 6569
= 11099 7344
imp 10333 11100
imp 905 11101
= 10334 8
+ 6696 6579
= 11104 948
imp 11103 11105
imp 905 11106
all 11107
+ 6707 6590
= 11109 372
imp 10341 11110
imp 953 11111
all 11112
all 11113
+ 2487 113
= 11115 8
+ 8463 988
= 11117 372
imp 11116 11118
imp 953 11119
all 11120
all 11121
all 11122
spec 1004 6676 1017
spec 11123 6559 11124
spec 11114 57 11125
spec 11108 6676 11126
spec 11102 0 11127
mp 905 11128 1023
+ 6731 6615
= 11130 6731
imp 7521 11131
imp 1028 11132
= 10367 948
imp 7527 11134
imp 1028 11135
all 11136
= 10371 372
imp 7534 11138
imp 1046 11139
all 11140
all 11141
+ 8348 1060
= 11143 372
imp 7542 11144
imp 1046 11145
all 11146
all 11147
all 11148
spec 1076 6558 1089
spec 11149 6558 11150
spec 11142 57 11151
spec 11137 6558 11152
spec 11133 8 11153
mp 1028 11154 1095
mp 7519 11155 7559
mp 11098 11129 11156
= 20 6791
+ 6791 0
= 21 11159
imp 105 11160
imp 11158 11161
spec 8537 0 8538
spec 349 6677 11163
spec 11162 6560 11164
mp 6767 11165 6827
mp 6647 11166 6862
subst 11083 11096 7338 11157 11167
mp 11082 11095 11168
subst 11014 11015 10857 11081 11169
mp 10992 11013 11170
mp 7224 11171 7592
subst 10903 10917 10857 10991 11172
mp 10902 10916 11173
subst 10855 10858 10627 10901 11174
spec 353 10567 796
subst 10852 10853 10627 11175 11176
mp 10829 10851 11177
mp 7224 11178 7592
subst 10624 10801 10627 10828 11179
subst 10624 10627 10615 10800 11180
mp 10621 10622 11181
intro 11182
mp 10578 10619 11183
+ 9420 0
= 11185 10559
imp 11186 95
all 11187
imp 11188 95
= 10417 10579
imp 11190 95
all 11191
imp 11192 95
+ 10579 8
= 10588 11194
imp 11195 95
all 11196
imp 11197 95
imp 109 11198
imp 11193 11199
= 10422 10599
imp 11201 95
all 11202
imp 11203 95
+ 10715 0
+ 10599 8
= 11205 11206
imp 11207 95
all 11208
imp 11209 95
imp 109 11210
imp 11204 11211
all 11212
= 10434 113
imp 11214 95
all 11215
imp 11216 95
= 10439 136
imp 11218 95
all 11219
imp 11220 95
imp 109 11221
imp 11217 11222
all 11223
all 11224
spec 145 10614 796
spec 11225 23 11226
spec 11213 0 11227
spec 11200 1 11228
= 114 21
imp 11230 95
all 11231
imp 11232 95
= 10417 791
imp 11234 95
all 11235
imp 11236 95
imp 6122 11237
imp 7653 11238
spec 7672 20 7688
spec 11239 11 11240
mp 303 11241 796
= 20 11
spec 6157 11 6158
= 0 21
refl 11
law 11246
subst 11245 11 20 796 11247
mp 11243 11244 11248
mp 11233 11242 11249
mp 11189 11229 11250
mp 626 11251 796
mp 10574 11184 11252
mp 10566 10568 11253
intro 11254
mp 10556 10558 11255
intro 11256
intro 11257
gen 11258
gen 11259
gen 11260
spec 10555 548 11261
spec 10551 362 11262
spec 10548 128 11263
mp 9133 11264 796
mp 555 11265 796
mp 546 796 11266
mp 263 10546 11267
intro 11268
= 10 660
imp 11270 95
all 11271
imp 11272 95
imp 11273 6234
imp 231 196
all 11275
= 259 8
imp 11277 95
all 11278
imp 11279 95
imp 11280 95
imp 11281 410
spec 343 8 796
spec 11282 0 11283
s 21
+ 11285 0
= 11286 21
imp 11287 95
all 11288
imp 11289 95
spec 173 11 796
+ 9 160
+ 11292 0
= 11293 21
imp 11294 95
all 11295
imp 11296 95
= 11286 11292
imp 11298 95
all 11299
imp 11300 95
s 345
+ 11302 0
+ 160 258
= 11303 11304
imp 11305 95
all 11306
imp 11307 95
+ 11304 0
= 11309 8
imp 11310 95
all 11311
imp 11312 95
= 11303 8
imp 11314 95
all 11315
imp 11316 95
imp 11313 11317
imp 11308 11318
s 365
+ 11320 0
= 11321 20
imp 11322 95
all 11323
imp 11324 95
= 11321 8
imp 11326 95
all 11327
imp 11328 95
imp 109 11329
imp 11325 11330
all 11331
+ 185 9
spec 126 12 796
spec 11332 11333 11334
spec 11319 11 11335
+ 12 57
= 11337 11333
spec 11299 57 796
+ 11285 57
= 11340 0
+ 873 6359
+ 61 11342
= 0 11292
= 11292 0
+ 889 57
+ 61 11346
+ 873 57
+ 54 11348
+ 11347 11349
+ 11346 11348
= 11351 11342
+ 6366 10625
+ 874 6359
= 11353 11354
+ 61 6366
+ 54 10625
+ 11356 11357
+ 61 11354
= 11358 11359
imp 11355 11360
imp 1028 11361
+ 6375 7824
= 11363 8
+ 54 7824
+ 6440 11365
= 11366 948
imp 11364 11367
imp 1028 11368
all 11369
+ 6391 7838
= 11371 8
+ 54 7838
+ 6449 11373
= 11374 372
imp 11372 11375
imp 1046 11376
all 11377
all 11378
+ 6405 113
= 11380 8
+ 6458 1060
= 11382 372
imp 11381 11383
imp 1046 11384
all 11385
all 11386
all 11387
spec 1076 11346 1089
spec 11388 11348 11389
spec 11379 57 11390
spec 11370 11342 11391
spec 11362 0 11392
mp 1028 11393 1095
+ 1972 1277
= 11395 9569
imp 6961 11396
imp 905 11397
= 11395 948
imp 9573 11399
imp 905 11400
all 11401
= 11395 372
imp 9573 11403
imp 953 11404
all 11405
all 11406
spec 1993 57 1994
spec 11407 57 11408
spec 11402 6359 11409
spec 11398 8 11410
mp 905 11411 1023
mp 6961 11412 7005
mp 11352 11394 11413
= 9 11349
= 185 11347
= 9 6367
+ 6367 0
= 11292 11418
imp 6671 11419
imp 11417 11420
= 160 8
= 11304 11
imp 9752 11423
imp 11422 11424
all 11425
all 6659
spec 351 185 796
spec 11427 9 11428
spec 11426 11347 11429
spec 11421 11349 11430
+ 54 11346
+ 889 1
+ 61 11433
+ 11432 11434
+ 11346 11433
= 11436 11346
+ 54 6366
+ 61 6558
+ 11438 11439
= 11440 11356
imp 6612 11441
imp 905 11442
= 6613 8
= 6732 948
imp 11444 11445
imp 905 11446
all 11447
= 6738 372
imp 6621 11449
imp 953 11450
all 11451
all 11452
+ 6743 988
= 11454 372
imp 11381 11455
imp 953 11456
all 11457
all 11458
all 11459
spec 1004 11346 1017
spec 11460 11433 11461
spec 11453 57 11462
spec 11448 11346 11463
spec 11443 0 11464
mp 905 11465 1023
spec 2249 8 2269
mp 1358 11467 1440
mp 1028 11468 1095
mp 11437 11466 11469
= 0 11434
= 57 11432
+ 6674 0
= 6672 11473
imp 105 11474
imp 6782 11475
spec 2814 11432 9237
spec 11476 11434 11477
= 57 11346
spec 2824 11346 2826
spec 2830 57 2836
mp 2878 11481 2889
mp 11479 11480 11482
mp 11472 11478 11483
= 0 6676
= 6676 0
+ 0 11433
= 6798 11
= 6558 0
= 6558 2
refl 11433
law 11491
subst 11490 889 1 2986 11492
subst 11489 1357 1 2930 11493
refl 11487
law 11495
subst 11488 11433 1 11494 11496
+ 0 6558
= 6676 11498
refl 11434
law 11500
subst 11499 61 0 3782 11501
subst 11486 11487 2 11497 11502
subst 11486 2 0 3760 11503
subst 11485 11434 0 11504 11501
mp 11471 11484 11505
subst 9170 11435 11347 11470 11506
subst 9173 221 11347 11507 9243
mp 11416 11431 11508
+ 873 1
+ 54 11510
+ 11432 11511
+ 11346 11510
= 11513 11348
+ 54 6866
+ 11438 11515
= 11516 11357
imp 10757 11517
imp 1358 11518
= 8850 8
+ 6730 6922
= 11521 1388
imp 11520 11522
imp 1358 11523
all 11524
+ 6736 6929
= 11526 372
imp 10762 11527
imp 1393 11528
all 11529
all 11530
+ 6743 1060
= 11532 372
imp 11381 11533
imp 1393 11534
all 11535
all 11536
all 11537
spec 1433 11346 1434
spec 11538 11510 11539
spec 11531 1 11540
spec 11525 11348 11541
spec 11519 0 11542
mp 1358 11543 1440
spec 1977 8 1997
mp 905 11545 1023
mp 1028 11546 1095
mp 11514 11544 11547
= 8 11511
= 2810 11473
imp 281 11550
imp 6782 11551
spec 6778 11432 6779
spec 11552 11511 11553
mp 11472 11554 11483
= 0 6867
= 6867 0
+ 1 11510
= 7037 5
= 6866 0
= 6866 2
refl 11510
law 11562
subst 11561 873 8 3138 11563
subst 11560 3114 8 3116 11564
refl 11558
law 11566
subst 11559 11510 8 11565 11567
+ 0 6866
= 6867 11569
refl 11511
law 11571
subst 11570 54 1 2997 11572
subst 11557 11558 3108 11568 11573
subst 11557 3108 8 3109 11574
subst 11556 11511 8 11575 11572
mp 11549 11555 11576
subst 6673 11512 11349 11548 11577
subst 6671 6672 11349 11578 6830
mp 11415 11509 11579
subst 11345 11350 11343 11414 11580
refl 11333
law 11582
subst 11344 11333 11343 11581 11583
+ 61 11348
+ 11585 11432
+ 11348 11346
= 11587 11342
+ 10625 6366
= 11589 11354
+ 61 10625
+ 11591 11438
= 11592 11359
imp 11590 11593
imp 1028 11594
= 9539 8
+ 10669 6730
= 11597 948
imp 11596 11598
imp 1028 11599
all 11600
= 9541 8
= 9543 372
imp 11602 11603
imp 1046 11604
all 11605
all 11606
+ 8635 113
= 11608 8
+ 8719 1060
= 11610 372
imp 11609 11611
imp 1046 11612
all 11613
all 11614
all 11615
spec 1076 11348 1089
spec 11616 11346 11617
spec 11607 57 11618
spec 11601 11342 11619
spec 11595 0 11620
mp 1028 11621 1095
spec 9572 8 9585
mp 1028 11623 1095
mp 6961 11624 7005
mp 11588 11622 11625
= 12 11585
= 11285 10626
+ 10626 0
= 11340 11629
imp 2821 11630
imp 11628 11631
= 11302 8
+ 11302 57
= 11634 11
imp 2821 11635
imp 11633 11636
all 11637
= 11320 8
+ 11320 20
= 11640 11
imp 281 11641
imp 11639 11642
all 11643
all 11644
spec 351 12 796
spec 11645 57 11646
spec 11638 11585 11647
spec 11632 11432 11648
= 11285 0
+ 57 11
+ 57 21
= 11652 0
+ 61 11510
+ 11432 11654
+ 61 6866
+ 11438 11656
= 11657 11591
imp 10757 11658
imp 905 11659
= 10882 948
imp 11520 11661
imp 905 11662
all 11663
= 8855 372
imp 10762 11665
imp 953 11666
all 11667
all 11668
spec 11460 11510 11461
spec 11669 57 11670
spec 11664 11348 11671
spec 11660 0 11672
mp 905 11673 1023
mp 11514 11674 11547
= 11 11654
= 11652 11473
imp 11083 11677
imp 6782 11678
+ 57 345
= 11680 11
imp 11087 11681
imp 2804 11682
all 11683
spec 2815 11 2816
spec 11684 11432 11685
spec 11679 11654 11686
mp 11472 11687 11483
+ 11511 11434
+ 11510 11433
= 11690 11510
+ 11515 11439
= 11692 11656
imp 10957 11693
imp 905 11694
= 8097 8
= 11052 948
imp 11696 11697
imp 905 11698
all 11699
= 11056 372
imp 10962 11701
imp 953 11702
all 11703
all 11704
+ 6891 113
= 11706 8
+ 6937 988
= 11708 372
imp 11707 11709
imp 953 11710
all 11711
all 11712
all 11713
spec 1004 11510 1017
spec 11714 11433 11715
spec 11705 57 11716
spec 11700 11510 11717
spec 11695 0 11718
mp 905 11719 1023
spec 4384 8 4404
mp 1028 11721 1095
mp 1358 11722 1440
mp 11691 11720 11723
= 20 6867
+ 6867 0
= 21 11726
imp 105 11727
imp 11725 11728
spec 349 11511 11163
spec 11729 11434 11730
mp 11549 11731 11576
mp 11471 11732 11505
subst 11083 11689 11654 11724 11733
mp 11676 11688 11734
subst 11653 11655 11585 11675 11735
spec 353 11 796
subst 11650 11651 11585 11736 11737
mp 11627 11649 11738
mp 11472 11739 11483
subst 11341 11586 11343 11626 11740
subst 11341 11343 11333 11584 11741
mp 11338 11339 11742
intro 11743
mp 11301 11336 11744
= 11309 136
imp 11746 95
all 11747
imp 11748 95
imp 11280 11749
imp 303 11750
all 7659
= 7664 136
imp 11753 95
all 11754
imp 11755 95
imp 109 11756
imp 10475 11757
all 11758
all 11759
spec 145 185 796
spec 11760 8 11761
spec 11752 9 11762
spec 11751 0 11763
mp 231 11764 796
mp 178 11765 796
mp 11297 11745 11766
mp 11290 11291 11767
intro 11768
mp 341 11284 11769
intro 11770
gen 11771
gen 11772
spec 11276 548 11773
spec 11274 362 11774
mp 9133 11775 796
mp 553 796 11776
mp 555 11269 11777
intro 11778
= 221 660
imp 11780 95
all 11781
imp 11782 95
imp 11273 11783
imp 231 479
all 11785
imp 671 95
imp 122 95
imp 11788 322
spec 233 8 796
spec 11789 1 11790
s 3022
+ 11792 0
= 11793 3022
imp 11794 95
all 11795
imp 11796 95
spec 173 3114 796
= 10615 3022
imp 11799 95
all 11800
imp 11801 95
= 11793 10614
imp 11803 95
all 11804
imp 11805 95
s 3625
+ 11807 0
= 11808 9420
imp 11809 95
all 11810
imp 11811 95
= 11185 8
imp 11813 95
all 11814
imp 11815 95
= 11808 8
imp 11817 95
all 11818
imp 11819 95
imp 11816 11820
imp 11812 11821
s 3694
+ 11823 0
= 11824 20
imp 11825 95
all 11826
imp 11827 95
= 11824 8
imp 11829 95
all 11830
imp 11831 95
imp 109 11832
imp 11828 11833
all 11834
+ 185 8
s 3114
spec 126 11837 796
spec 11835 11836 11838
spec 11822 3114 11839
+ 11837 0
= 11841 11836
spec 11804 0 796
+ 11792 8
= 11844 0
= 0 10614
= 10614 0
+ 11347 11511
+ 11356 11515
= 11849 11591
imp 10757 11850
imp 1028 11851
= 10758 948
imp 11520 11853
imp 1028 11854
all 11855
= 9700 372
imp 10762 11857
imp 1046 11858
all 11859
all 11860
spec 11388 11510 11389
spec 11861 57 11862
spec 11856 11348 11863
spec 11852 0 11864
mp 1028 11865 1095
mp 11514 11866 11547
= 10614 11418
imp 281 11868
imp 11417 11869
= 9420 11
imp 2288 11871
imp 11422 11872
all 11873
spec 11427 8 11428
spec 11874 11347 11875
spec 11870 11511 11876
mp 11416 11877 11508
mp 11549 11878 11576
subst 11847 11848 11585 11867 11879
refl 11836
law 11881
subst 11846 11836 11585 11880 11882
+ 11349 11434
+ 11348 11433
= 11885 11348
+ 11357 11439
= 11887 11591
imp 10668 11888
imp 905 11889
= 8709 8
+ 11365 6731
= 11892 948
imp 11891 11893
imp 905 11894
all 11895
+ 11373 6737
= 11897 372
imp 10674 11898
imp 953 11899
all 11900
all 11901
+ 54 8635
+ 11903 988
= 11904 372
imp 11609 11905
imp 953 11906
all 11907
all 11908
all 11909
spec 1004 11348 1017
spec 11910 11433 11911
spec 11902 57 11912
spec 11896 11348 11913
spec 11890 0 11914
mp 905 11915 1023
spec 1282 8 1305
mp 1028 11917 1095
mp 1028 11918 1095
mp 11886 11916 11919
= 11837 11349
+ 889 10625
= 11792 11922
+ 11922 0
= 11844 11924
imp 105 11925
imp 11923 11926
= 11807 8
+ 11807 20
= 11929 11
imp 281 11930
imp 11928 11931
all 11932
= 11823 8
+ 11823 20
= 11935 11
imp 281 11936
imp 11934 11937
all 11938
all 11939
spec 351 11837 796
spec 11940 0 11941
spec 11933 11349 11942
spec 11927 11434 11943
= 11792 0
+ 57 3114
+ 57 3022
= 11947 0
= 3114 11511
= 3022 0
= 11947 11473
imp 11950 11951
imp 6782 11952
= 3625 0
+ 57 3625
= 11955 11
imp 11954 11956
imp 2804 11957
all 11958
spec 2815 3114 2816
spec 11959 11432 11960
spec 11953 11511 11961
mp 11472 11962 11483
+ 54 11433
+ 11511 11964
+ 54 6558
+ 11515 11966
= 11967 11515
imp 10957 11968
imp 1358 11969
+ 6922 6615
= 11971 1388
imp 11696 11972
imp 1358 11973
all 11974
= 8101 372
imp 10962 11976
imp 1393 11977
all 11978
all 11979
+ 6937 1060
= 11981 372
imp 11707 11982
imp 1393 11983
all 11984
all 11985
all 11986
spec 1433 11510 1434
spec 11987 11433 11988
spec 11980 1 11989
spec 11975 11510 11990
spec 11970 0 11991
mp 1358 11992 1440
mp 11691 11993 11723
= 1 11964
= 3022 11726
imp 3835 11996
imp 11725 11997
= 3625 11
imp 3835 11999
imp 280 12000
all 12001
spec 8537 1 8538
spec 12002 11511 12003
spec 11998 11964 12004
mp 11549 12005 11576
= 1 11433
spec 5333 11433 5334
spec 5338 1 5339
mp 5361 12009 5367
mp 12007 12008 12010
mp 11995 12006 12011
subst 11950 11965 11511 11994 12012
mp 11949 11963 12013
subst 11948 11512 11349 11548 12014
spec 353 3114 796
subst 11945 11946 11349 12015 12016
mp 11921 11944 12017
mp 11471 12018 11505
subst 11845 11884 11585 11920 12019
subst 11845 11585 11836 11883 12020
mp 11842 11843 12021
intro 12022
mp 11806 11840 12023
= 11185 136
imp 12025 95
all 12026
imp 12027 95
imp 122 12028
imp 303 12029
spec 11752 8 11762
spec 12030 1 12031
mp 231 12032 796
mp 671 12033 796
mp 11802 12024 12034
mp 11797 11798 12035
intro 12036
mp 11787 11791 12037
intro 12038
gen 12039
gen 12040
spec 11786 548 12041
spec 11784 362 12042
mp 9133 12043 796
mp 537 796 12044
mp 541 11779 12045
intro 12046
imp 562 5361
+ 369 1
= 12049 1
imp 12050 95
all 12051
imp 12052 95
imp 12053 95
imp 546 12054
imp 12055 95
imp 546 12056
imp 12057 95
imp 12048 12058
imp 12059 95
imp 562 293
= 370 1
imp 12062 95
all 12063
imp 12064 95
imp 12065 95
imp 263 12066
imp 12067 95
imp 546 12068
imp 12069 95
imp 12061 12070
imp 12071 95
= 237 1
= 113 1
imp 12073 12074
= 221 362
imp 12076 95
all 12077
imp 12078 95
= 236 362
imp 12080 95
all 12081
imp 12082 95
= 368 1
imp 12084 95
all 12085
imp 12086 95
imp 12087 95
imp 12083 12088
imp 12089 95
imp 12079 12090
imp 12091 95
imp 12075 12092
imp 12093 95
imp 12073 183
= 10 362
imp 12096 95
all 12097
imp 12098 95
+ 367 8
= 12100 1
imp 12101 95
all 12102
imp 12103 95
imp 12104 95
imp 12099 12105
imp 12106 95
imp 12079 12107
imp 12108 95
imp 12095 12109
imp 12110 95
imp 12111 2288
imp 12094 12112
= 362 1
imp 12114 452
= 221 548
imp 12116 95
all 12117
imp 12118 95
= 161 548
imp 12120 95
all 12121
imp 12122 95
* 548 0
+ 12124 20
= 12125 1
imp 12126 95
all 12127
imp 12128 95
imp 12129 95
imp 12123 12130
imp 12131 95
imp 12119 12132
imp 12133 95
imp 12115 12134
imp 12135 95
imp 12114 183
= 10 548
imp 12138 95
all 12139
imp 12140 95
+ 12124 8
= 12142 1
imp 12143 95
all 12144
imp 12145 95
imp 12146 95
imp 12141 12147
imp 12148 95
imp 12119 12149
imp 12150 95
imp 12137 12151
imp 12152 95
imp 12153 105
imp 12136 12154
all 12155
= 305 1
imp 12157 95
all 12158
imp 12159 95
imp 12160 95
imp 303 12161
imp 12162 95
imp 299 12163
imp 12164 95
imp 453 12165
imp 12166 95
imp 293 183
= 323 1
imp 12169 95
all 12170
imp 12171 95
imp 12172 95
imp 322 12173
imp 12174 95
imp 299 12175
imp 12176 95
imp 12168 12177
imp 12178 95
imp 12179 105
imp 12167 12180
all 12181
all 12182
spec 339 1 796
spec 12183 128 12184
spec 12156 20 12185
spec 12113 1 12186
mp 12072 12187 796
intro 5367
mp 12048 796 12189
mp 546 796 796
* 128 1
+ 12192 1
= 12193 1
spec 12051 1 796
* 237 1
+ 12196 1
= 12197 0
= 12197 2
mul0 128
law 12200
refl 12193
law 12202
subst 12199 12192 1 12201 12203
subst 12198 1357 1 2930 12204
mp 12194 12195 12205
intro 12206
mp 12053 12191 12207
intro 12208
intro 12209
mp 12057 12190 12210
intro 12211
mp 12060 12188 12212
intro 12213
mp 633 12047 12214
intro 12215
imp 12111 183
spec 531 128 796
spec 12217 20 12218
mp 12072 12219 796
mp 293 12216 12220
intro 12221
= 548 1
= 570 570
imp 12223 12224
* 533 0
+ 12226 564
= 12227 564
imp 12228 95
all 12229
imp 12230 95
imp 12231 95
imp 630 12232
imp 12233 95
imp 537 12234
imp 12235 95
imp 12225 12236
imp 12237 95
imp 12223 631
+ 12226 128
= 12240 564
imp 12241 95
all 12242
imp 12243 95
imp 12244 95
imp 541 12245
imp 12246 95
imp 537 12247
imp 12248 95
imp 12239 12249
imp 12250 95
= 533 1
= 128 564
imp 12252 12253
= 7673 660
imp 12255 95
all 12256
imp 12257 95
* 660 0
+ 12259 237
= 12260 675
imp 12261 95
all 12262
imp 12263 95
imp 12264 95
imp 12258 12265
imp 12266 95
imp 11783 12267
imp 12268 95
imp 12254 12269
imp 12270 95
= 0 564
imp 12252 12272
+ 12259 8
= 12274 675
imp 12275 95
all 12276
imp 12277 95
imp 12278 95
imp 11273 12279
imp 12280 95
imp 11783 12281
imp 12282 95
imp 12273 12283
imp 12284 95
imp 12285 653
imp 12271 12286
= 660 1
= 8 675
imp 12288 12289
= 221 685
imp 12291 95
all 12292
imp 12293 95
* 685 0
+ 12295 20
= 12296 695
imp 12297 95
all 12298
imp 12299 95
imp 12300 95
imp 6248 12301
imp 12302 95
imp 12294 12303
imp 12304 95
imp 12290 12305
imp 12306 95
= 0 675
imp 12288 12308
= 10 685
imp 12310 95
all 12311
imp 12312 95
+ 12295 8
= 12314 695
imp 12315 95
all 12316
imp 12317 95
imp 12318 95
imp 12313 12319
imp 12320 95
imp 12294 12321
imp 12322 95
imp 12309 12323
imp 12324 95
imp 12325 105
imp 12307 12326
all 12327
= 8 695
imp 293 12329
+ 533 660
= 305 12331
imp 12332 95
all 12333
imp 12334 95
imp 12335 95
imp 303 12336
imp 12337 95
imp 299 12338
imp 12339 95
imp 12330 12340
imp 12341 95
= 0 695
imp 293 12343
= 323 12331
imp 12345 95
all 12346
imp 12347 95
imp 12348 95
imp 322 12349
imp 12350 95
imp 299 12351
imp 12352 95
imp 12344 12353
imp 12354 95
imp 12355 105
imp 12342 12356
all 12357
all 12358
spec 339 570 796
spec 12359 548 12360
spec 12328 113 12361
spec 12287 570 12362
mp 12251 12363 796
refl 570
law 12365
intro 12366
mp 12225 796 12367
mp 630 796 796
* 548 1
+ 12370 570
= 12371 570
spec 12229 1 796
* 533 1
+ 12374 564
= 12375 0
+ 1 570
spec 6 570 796
+ 0 564
= 12375 12379
mul0 548
law 12381
refl 12371
law 12383
subst 12380 12370 1 12382 12384
subst 12376 12377 570 12378 12385
mp 12372 12373 12386
intro 12387
mp 12231 12369 12388
intro 12389
intro 12390
mp 12235 12368 12391
intro 12392
mp 12238 12364 12393
intro 12394
mp 632 12222 12395
intro 12396
imp 590 95
imp 585 12398
imp 12399 95
= 767 1
imp 12401 95
all 12402
imp 12403 95
imp 12404 580
= 5 362
imp 12406 95
all 12407
imp 12408 95
imp 12409 183
imp 12410 95
imp 12405 12411
imp 12412 95
imp 12413 626
imp 671 623
= 5 20
imp 12416 95
all 12417
imp 12418 95
imp 12419 183
imp 12420 95
imp 12415 12421
imp 12422 95
imp 12423 626
all 12424
spec 413 1 796
spec 12425 128 12426
spec 12414 0 12427
mp 12400 12428 796
mp 626 12397 12429
intro 12430
imp 578 95
imp 572 12432
imp 12433 95
imp 7714 565
+ 675 0
= 12436 660
imp 12437 95
all 12438
imp 12439 95
imp 12440 183
imp 12441 95
imp 12435 12442
imp 12443 95
= 11 675
imp 12445 95
all 12446
imp 12447 95
imp 12444 12448
= 28 695
imp 12450 95
all 12451
imp 12452 95
imp 12453 12445
+ 695 0
= 12455 20
imp 12456 95
all 12457
imp 12458 95
imp 12459 183
imp 12460 95
imp 12454 12461
imp 12462 95
= 11 695
imp 12464 95
all 12465
imp 12466 95
imp 12463 12467
all 12468
spec 413 570 796
spec 12469 548 12470
spec 12449 8 12471
mp 12434 12472 796
mp 622 12431 12473
intro 12474
imp 12111 626
imp 529 626
all 12477
spec 517 1 796
spec 12478 128 12479
spec 12476 20 12480
mp 12072 12481 796
mp 618 12475 12482
intro 12483
imp 12285 12448
imp 452 12308
= 372 695
imp 12487 95
all 12488
imp 12489 95
imp 12490 95
imp 231 12491
imp 12492 95
imp 479 12493
imp 12494 95
imp 12486 12495
imp 12496 95
imp 12497 12467
all 12498
spec 517 570 796
spec 12499 548 12500
spec 12485 113 12501
mp 12251 12502 796
mp 614 12484 12503
intro 12504
imp 563 95
imp 556 12506
imp 12507 95
imp 9317 95
all 12509
imp 12510 95
imp 12511 550
= 674 533
imp 12513 95
all 12514
imp 12515 95
imp 12516 183
imp 12517 95
imp 12512 12518
imp 12519 95
imp 12520 6234
imp 9328 95
all 12522
imp 12523 95
imp 12524 6231
= 694 20
imp 12526 95
all 12527
imp 12528 95
imp 12529 183
imp 12530 95
imp 12525 12531
imp 12532 95
imp 12533 6252
all 12534
spec 413 548 796
spec 12535 362 12536
spec 12521 128 12537
mp 12508 12538 796
mp 610 12505 12539
intro 12540
imp 562 183
+ 369 8
= 12543 1
imp 12544 95
all 12545
imp 12546 95
imp 12547 95
imp 273 12548
imp 12549 95
imp 546 12550
imp 12551 95
imp 12542 12552
imp 12553 95
spec 12113 0 12186
mp 12072 12555 796
imp 580 183
imp 623 183
all 12558
spec 206 0 796
spec 205 1 12560
imp 225 95
imp 12562 626
spec 343 1 796
spec 12563 0 12564
s 3108
+ 12566 0
= 12567 3108
imp 12568 95
all 12569
imp 12570 95
spec 173 5 796
+ 21 57
+ 12573 0
= 12574 3108
imp 12575 95
all 12576
imp 12577 95
= 12567 12573
imp 12579 95
all 12580
imp 12581 95
s 3012
+ 12583 0
+ 345 57
= 12584 12585
imp 12586 95
all 12587
imp 12588 95
+ 12585 0
= 12590 8
imp 12591 95
all 12592
imp 12593 95
= 12584 8
imp 12595 95
all 12596
imp 12597 95
imp 12594 12598
imp 12589 12599
s 3565
+ 12601 0
= 12602 20
imp 12603 95
all 12604
imp 12605 95
= 12602 8
imp 12607 95
all 12608
imp 12609 95
imp 109 12610
imp 12606 12611
all 12612
+ 11 57
s 5
spec 126 12615 796
spec 12613 12614 12616
spec 12600 5 12617
+ 12615 8
= 12619 12614
spec 12580 8 796
+ 12566 20
= 12622 0
= 0 12573
= 12573 0
+ 11654 11432
+ 11510 11346
= 12627 11348
+ 6866 6366
= 12629 10625
+ 11656 11438
= 12631 11591
imp 12630 12632
imp 1028 12633
= 7926 8
+ 10881 6730
= 12636 948
imp 12635 12637
imp 1028 12638
all 12639
= 7928 8
+ 8854 6736
= 12642 372
imp 12641 12643
imp 1046 12644
all 12645
all 12646
+ 8861 1060
= 12648 372
imp 11707 12649
imp 1046 12650
all 12651
all 12652
all 12653
spec 1076 11510 1089
spec 12654 11346 12655
spec 12647 57 12656
spec 12640 11348 12657
spec 12634 0 12658
mp 1028 12659 1095
spec 7968 8 7981
mp 1028 12661 1095
mp 905 12662 1023
mp 12628 12660 12663
= 21 10856
+ 10856 0
= 12573 12666
imp 2821 12667
imp 12665 12668
= 345 8
= 12585 11
imp 2821 12671
imp 12670 12672
all 12673
+ 365 20
= 12675 11
imp 281 12676
imp 366 12677
all 12678
all 12679
spec 351 11 796
spec 12680 57 12681
spec 12674 11654 12682
spec 12669 11432 12683
mp 11676 12684 11734
+ 11432 11964
+ 11438 11966
= 12687 11438
imp 6612 12688
imp 1358 12689
= 9204 1388
imp 11444 12691
imp 1358 12692
all 12693
= 9208 372
imp 6621 12695
imp 1393 12696
all 12697
all 12698
spec 11538 11433 11539
spec 12699 1 12700
spec 12694 11346 12701
spec 12690 0 12702
mp 1358 12703 1440
mp 11437 12704 11469
= 1027 11473
imp 3835 12706
imp 6782 12707
spec 9277 11432 9278
spec 12708 11964 12709
mp 11472 12710 11483
mp 11995 12711 12011
subst 9248 12686 11432 12705 12712
subst 2821 1027 11432 12713 9284
mp 11472 12685 12714
subst 12625 12626 11585 12664 12715
refl 12614
law 12717
subst 12624 12614 11585 12716 12718
= 12615 11347
= 12566 6367
= 12622 11418
imp 281 12722
imp 12721 12723
= 12583 8
+ 12583 113
= 12726 11
imp 2288 12727
imp 12725 12728
all 12729
= 12601 8
+ 12601 20
= 12732 11
imp 281 12733
imp 12731 12734
all 12735
all 12736
spec 351 12615 796
spec 12737 8 12738
spec 12730 11347 12739
spec 12724 11511 12740
= 12566 0
+ 57 5
+ 57 3108
= 12744 0
= 5 11434
= 3108 0
= 12744 11473
imp 12747 12748
imp 6782 12749
= 3012 0
+ 57 3012
= 12752 11
imp 12751 12753
imp 2804 12754
all 12755
spec 2815 5 2816
spec 12756 11432 12757
spec 12750 11434 12758
mp 11472 12759 11483
+ 11964 11434
+ 11433 11433
= 12762 11433
+ 11966 11439
= 12764 11439
imp 7519 12765
imp 905 12766
= 7520 8
= 7522 948
imp 12768 12769
imp 905 12770
all 12771
= 7528 372
imp 7527 12773
imp 953 12774
all 12775
all 12776
+ 6585 113
= 12778 8
+ 6630 988
= 12780 372
imp 12779 12781
imp 953 12782
all 12783
all 12784
all 12785
spec 1004 11433 1017
spec 12786 11433 12787
spec 12777 57 12788
spec 12772 11433 12789
spec 12767 0 12790
mp 905 12791 1023
spec 3554 8 3577
mp 1358 12793 1440
mp 1358 12794 1440
mp 12763 12792 12795
+ 6559 0
= 3108 12797
imp 105 12798
imp 7585 12799
= 1 8
= 3012 11
imp 281 12802
imp 12801 12803
all 12804
all 12805
spec 351 1 796
spec 12806 0 12807
spec 12805 11964 12808
spec 12800 11434 12809
mp 11995 12810 12011
mp 11471 12811 11505
subst 12747 12761 11434 12796 12812
mp 12746 12760 12813
subst 12745 11435 11347 11470 12814
spec 353 5 796
subst 12742 12743 11347 12815 12816
mp 12720 12741 12817
mp 11549 12818 11576
subst 12623 11848 11585 11867 12819
subst 12623 11585 12614 12719 12820
mp 12620 12621 12821
intro 12822
mp 12582 12618 12823
= 22 1
imp 12825 95
all 12826
imp 12827 95
+ 345 0
= 12829 1
imp 12830 95
all 12831
imp 12832 95
= 12590 3108
imp 12834 95
all 12835
imp 12836 95
imp 225 12837
imp 12833 12838
+ 365 0
= 12840 1
imp 12841 95
all 12842
imp 12843 95
+ 12675 0
= 12845 3108
imp 12846 95
all 12847
imp 12848 95
imp 109 12849
imp 12844 12850
all 12851
+ 237 128
+ 12853 0
= 12854 113
imp 12855 95
all 12856
imp 12857 95
+ 12853 20
+ 12859 0
= 12860 136
imp 12861 95
all 12862
imp 12863 95
imp 109 12864
imp 12858 12865
all 12866
all 12867
spec 145 11 796
spec 12868 1 12869
spec 12852 57 12870
spec 12839 0 12871
= 12829 8
imp 12873 95
all 12874
imp 12875 95
imp 11083 12876
spec 111 11 796
spec 12877 1 12878
mp 623 12879 796
mp 12828 12872 12880
mp 225 12881 796
mp 12578 12824 12882
mp 12571 12572 12883
intro 12884
mp 12562 12565 12885
mp 626 12561 12886
subst 9172 185 11347 11508 9246
mp 11472 11478 12714
mp 11471 12889 11505
subst 9170 11435 11347 11470 12890
subst 9170 11347 185 12888 12891
mp 9168 9169 12892
intro 12893
mp 418 9167 12894
mp 9147 12895 796
mp 9154 9155 12896
intro 12897
mp 9148 9150 12898
mp 103 12887 12899
intro 12900
gen 12901
gen 12902
spec 12559 128 12903
spec 12557 0 12904
mp 584 12905 796
intro 12906
mp 12542 796 12907
+ 362 362
= 221 12909
imp 12910 95
all 12911
imp 12912 95
imp 12913 12099
imp 580 12914
= 221 6291
imp 12916 95
all 12917
imp 12918 95
imp 12919 231
imp 623 12920
all 12921
spec 11789 0 11790
* 1 6359
+ 12924 6291
s 12925
+ 12926 0
= 12927 12925
imp 12928 95
all 12929
imp 12930 95
+ 8 8
+ 12924 12932
spec 173 12933 796
* 21 6359
+ 12935 57
+ 12936 0
= 12937 12925
imp 12938 95
all 12939
imp 12940 95
= 12927 12936
imp 12942 95
all 12943
imp 12944 95
+ 12924 6264
s 12946
+ 12947 0
* 345 6359
+ 12949 57
= 12948 12950
imp 12951 95
all 12952
imp 12953 95
+ 12950 0
= 12955 8
imp 12956 95
all 12957
imp 12958 95
= 12948 8
imp 12960 95
all 12961
imp 12962 95
imp 12959 12963
imp 12954 12964
+ 12924 6279
s 12966
+ 12967 0
= 12968 20
imp 12969 95
all 12970
imp 12971 95
= 12968 8
imp 12973 95
all 12974
imp 12975 95
imp 109 12976
imp 12972 12977
all 12978
* 11 6359
+ 12980 57
s 12933
spec 126 12982 796
spec 12979 12981 12983
spec 12965 12933 12984
+ 12982 6484
= 12986 12981
spec 12943 6484 796
* 6359 8
+ 12926 12989
= 12990 0
+ 12989 57
+ 6484 12992
= 0 12936
= 12936 0
+ 12989 1
+ 6484 12996
+ 12997 11432
+ 12996 11346
= 12999 12992
+ 6369 6366
= 13001 6361
+ 6484 6369
+ 13003 11438
+ 6484 6361
= 13004 13005
imp 13002 13006
imp 7170 13007
+ 6378 6375
= 13009 8
+ 6484 6378
+ 13011 6730
= 13012 6491
imp 13010 13013
imp 7170 13014
all 13015
+ 6394 6391
= 13017 8
+ 6484 6394
+ 13019 6736
= 13020 372
imp 13018 13021
imp 7179 13022
all 13023
all 13024
+ 6408 113
= 13026 8
+ 6484 6408
+ 13028 1060
= 13029 372
imp 13027 13030
imp 7179 13031
all 13032
all 13033
all 13034
spec 7200 12996 7213
spec 13035 11346 13036
spec 13025 6359 13037
spec 13016 12992 13038
spec 13008 0 13039
mp 7170 13040 7219
+ 6485 1972
= 13042 6487
imp 905 13043
imp 7170 13044
= 13042 6491
imp 7969 13046
imp 7170 13047
all 13048
= 13042 372
imp 7969 13050
imp 7179 13051
all 13052
all 13053
spec 7442 57 7443
spec 13054 6359 13055
spec 13049 57 13056
spec 13045 8 13057
mp 7170 13058 7219
mp 905 13059 1023
mp 13000 13041 13060
= 12980 12997
+ 12989 6369
= 12935 13063
+ 13063 0
= 12936 13065
imp 2821 13066
imp 13064 13067
= 12949 8
= 12950 11
imp 2821 13070
imp 13069 13071
all 13072
* 365 6359
= 13074 8
+ 13074 20
= 13076 11
imp 281 13077
imp 13075 13078
all 13079
all 13080
spec 351 12980 796
spec 13081 57 13082
spec 13073 12997 13083
spec 13068 11432 13084
= 12935 0
* 6359 11
* 6359 21
= 13088 0
* 6359 11654
* 6359 11510
= 13091 12996
* 6359 57
= 13093 6359
* 6359 6866
= 13095 6369
* 6359 11656
= 13097 13003
imp 13096 13098
imp 13094 13099
* 6359 6872
= 13101 8
* 6359 10881
= 13103 6491
imp 13102 13104
imp 13094 13105
all 13106
= 13093 20
* 6359 6881
= 13109 8
* 6359 8854
= 13111 372
imp 13110 13112
imp 13108 13113
all 13114
all 13115
= 6377 8
* 6359 988
= 13118 372
imp 13117 13119
imp 13108 13120
all 13121
all 13122
all 13123
= 6393 20
* 6359 396
= 13126 372
imp 13117 13127
imp 13125 13128
all 13129
all 13130
all 13131
all 13132
spec 405 6359 796
spec 13133 57 13134
spec 13124 11510 13135
spec 13116 6359 13136
spec 13107 12996 13137
spec 13100 0 13138
spec 59 6359 796
mp 13094 13139 13140
* 6359 1
= 13142 1
* 6359 1973
= 13144 6485
imp 13143 13145
imp 13094 13146
= 13142 8
= 13144 6491
imp 13148 13149
imp 13094 13150
all 13151
= 13144 372
imp 13148 13153
imp 13108 13154
all 13155
all 13156
spec 13124 1 13135
spec 13157 6359 13158
spec 13152 1 13159
spec 13147 8 13160
mp 13094 13161 13140
spec 52 6359 796
mp 13143 13162 13163
mp 13092 13141 13164
= 6359 6359
= 13088 6484
imp 11083 13167
imp 13166 13168
= 6359 8
* 6359 345
= 13171 65
imp 11087 13172
imp 13170 13173
all 13174
= 6360 65
imp 281 13176
imp 13170 13177
all 13178
all 13179
spec 389 6359 796
spec 13180 11 13181
spec 13175 6359 13182
spec 13169 11654 13183
refl 6359
law 13185
mp 13166 13184 13186
mp 11676 13187 11734
subst 13089 13090 12997 13165 13188
* 0 21
= 82 13190
spec 72 11 796
spec 13191 6359 13192
subst 13086 13087 12997 13189 13193
mp 13062 13085 13194
mp 11472 13195 12714
subst 12995 12998 12993 13061 13196
refl 12981
law 13198
subst 12994 12981 12993 13197 13199
+ 54 12992
+ 6484 11433
+ 13201 13202
+ 12992 11433
= 13204 12992
+ 54 6361
+ 6484 6558
+ 13206 13207
= 13208 13005
imp 7129 13209
imp 6483 13210
= 7130 8
+ 54 6381
+ 6484 6564
+ 13213 13214
= 13215 6491
imp 13212 13216
imp 6483 13217
all 13218
+ 54 7086
+ 6484 6574
+ 13220 13221
= 13222 372
imp 7137 13223
imp 6496 13224
all 13225
all 13226
+ 7097 113
= 13228 8
+ 54 7097
+ 13230 6502
= 13231 372
imp 13229 13232
imp 6496 13233
all 13234
all 13235
all 13236
spec 6517 12992 6518
spec 13237 11433 13238
spec 13227 6359 13239
spec 13219 12992 13240
spec 13211 0 13241
mp 6483 13242 6524
spec 7174 8 7217
mp 7170 13244 7219
mp 1028 13245 1095
mp 13205 13243 13246
= 6484 13202
= 12982 13201
+ 889 6361
= 12926 13250
= 12989 0
+ 13250 0
= 12990 13253
imp 13252 13254
imp 13251 13255
= 12947 8
= 6360 0
+ 12947 6360
= 13259 11
imp 13258 13260
imp 13257 13261
all 13262
= 12967 8
+ 12967 20
= 13265 11
imp 281 13266
imp 13264 13267
all 13268
all 13269
spec 351 12982 796
spec 13270 6484 13271
spec 13263 13201 13272
spec 13256 13202 13273
= 12926 0
+ 57 12933
+ 57 12925
= 13277 0
+ 54 12996
+ 11432 13279
+ 11346 12996
= 13281 12992
+ 54 6369
+ 11438 13283
= 13284 13206
imp 6437 13285
imp 1358 13286
= 6438 8
+ 6730 6441
= 13289 1388
imp 13288 13290
imp 1358 13291
all 13292
+ 6736 6450
= 13294 372
imp 6448 13295
imp 1393 13296
all 13297
all 13298
spec 11538 12996 11539
spec 13299 1 13300
spec 13293 12992 13301
spec 13287 0 13302
mp 1358 13303 1440
spec 6490 8 6522
mp 6483 13305 6524
mp 1028 13306 1095
mp 13282 13304 13307
= 12933 13279
= 12925 0
= 13277 11473
imp 13310 13311
imp 6782 13312
= 12946 0
+ 57 12946
= 13315 11
imp 13314 13316
imp 2804 13317
all 13318
spec 2815 12933 2816
spec 13319 11432 13320
spec 13313 13279 13321
mp 11472 13322 11483
+ 11964 13279
+ 11433 12996
= 13325 12996
+ 6558 6369
= 13327 6369
+ 11966 13283
= 13329 13283
imp 13328 13330
imp 1358 13331
+ 6564 6378
= 13333 8
+ 6615 6441
= 13335 1388
imp 13334 13336
imp 1358 13337
all 13338
+ 6574 6394
= 13340 8
+ 6622 6450
= 13342 372
imp 13341 13343
imp 1393 13344
all 13345
all 13346
+ 6630 1060
= 13348 372
imp 12779 13349
imp 1393 13350
all 13351
all 13352
all 13353
spec 1433 11433 1434
spec 13354 12996 13355
spec 13347 1 13356
spec 13339 12996 13357
spec 13332 0 13358
mp 1358 13359 1440
+ 1278 6485
= 13361 6485
imp 1358 13362
imp 6483 13363
= 13361 6491
imp 3555 13365
imp 6483 13366
all 13367
= 13361 372
imp 3555 13369
imp 6496 13370
all 13371
all 13372
+ 1278 6502
= 13374 372
imp 3566 13375
imp 6496 13376
all 13377
all 13378
all 13379
spec 6517 1 6518
spec 13380 1 13381
spec 13373 6359 13382
spec 13368 1 13383
spec 13364 8 13384
mp 6483 13385 6524
mp 1358 13386 1440
mp 13326 13360 13387
= 12932 13279
= 12924 11964
= 12924 6559
= 6291 0
= 12925 12797
imp 13392 13393
imp 13391 13394
= 12924 8
= 12946 11
imp 6533 13397
imp 13396 13398
all 13399
+ 12924 20
= 13401 11
imp 281 13402
imp 13396 13403
all 13404
all 13405
spec 351 12924 796
spec 13406 12932 13407
spec 13400 11964 13408
spec 13395 13279 13409
= 12924 0
+ 889 6359
+ 54 13412
* 1 13413
* 1 13412
= 13415 11433
* 1 1
= 13417 1
+ 355 6359
* 1 13419
= 13420 6558
+ 54 13419
* 1 13422
= 13423 11966
imp 13421 13424
imp 13418 13425
+ 890 6359
* 1 13427
= 13428 8
+ 54 13427
* 1 13430
= 13431 1388
imp 13429 13432
imp 13418 13433
all 13434
= 13417 20
+ 891 6359
* 1 13437
= 13438 8
+ 54 13437
* 1 13440
= 13441 372
imp 13439 13442
imp 13436 13443
all 13444
all 13445
= 890 8
* 1 1060
= 13448 372
imp 13447 13449
imp 13436 13450
all 13451
all 13452
all 13453
= 891 20
* 1 396
= 13456 372
imp 13447 13457
imp 13455 13458
all 13459
all 13460
all 13461
all 13462
spec 405 1 796
spec 13463 1 13464
spec 13454 13412 13465
spec 13446 1 13466
spec 13435 11433 13467
spec 13426 0 13468
spec 52 1 796
mp 13418 13469 13470
= 12924 1
+ 54 6359
* 1 13473
= 13474 1278
imp 13472 13475
imp 13418 13476
= 13474 1388
imp 13396 13478
imp 13418 13479
all 13480
= 13474 372
imp 13396 13482
imp 13436 13483
all 13484
all 13485
spec 13454 6359 13465
spec 13486 1 13487
spec 13481 1 13488
spec 13477 8 13489
mp 13418 13490 13470
spec 55 6359 796
mp 13472 13491 13492
mp 13416 13471 13493
= 6359 13413
= 6359 0
= 12924 54
imp 13496 13497
imp 5361 13498
= 12924 65
imp 13496 13500
imp 12801 13501
all 13502
= 355 65
imp 281 13504
imp 12801 13505
all 13506
all 13507
spec 389 1 796
spec 13508 6359 13509
spec 13503 1 13510
spec 13499 13413 13511
mp 5361 13512 5367
= 6359 13412
= 6359 2822
imp 13496 13515
spec 359 6359 2825
spec 13516 13412 13517
= 6359 356
imp 13496 13519
spec 2834 6359 2835
spec 13520 6359 13521
mp 13166 13522 13186
mp 13514 13518 13523
mp 13495 13513 13524
subst 13411 13414 11964 13494 13525
mp 13390 13410 13526
+ 11511 11511
+ 11510 11510
= 13529 12996
+ 11515 11515
= 13531 13283
imp 6919 13532
imp 1358 13533
= 6920 8
= 6923 1388
imp 13535 13536
imp 1358 13537
all 13538
= 6930 372
imp 6928 13540
imp 1393 13541
all 13542
all 13543
spec 11987 11510 11988
spec 13544 1 13545
spec 13539 12996 13546
spec 13534 0 13547
mp 1358 13548 1440
spec 6965 8 6995
mp 6961 13550 7005
mp 1358 13551 1440
mp 13530 13549 13552
= 6291 11726
imp 281 13554
imp 11725 13555
= 6264 11
imp 2288 13557
imp 280 13558
all 13559
spec 8537 8 8538
spec 13560 11511 13561
spec 13556 11511 13562
mp 11549 13563 11576
mp 11549 13564 11576
subst 13392 13528 13279 13553 13565
mp 13389 13527 13566
subst 13310 13324 13279 13388 13567
mp 13309 13323 13568
subst 13278 13280 13201 13308 13569
spec 353 12933 796
subst 13275 13276 13201 13570 13571
mp 13249 13274 13572
* 6359 11434
* 6359 11433
= 13575 11433
* 6359 6558
= 13577 6558
* 6359 11439
= 13579 13207
imp 13578 13580
imp 13094 13581
* 6359 6564
= 13583 8
* 6359 6731
= 13585 6491
imp 13584 13586
imp 13094 13587
all 13588
* 6359 6574
= 13590 8
* 6359 6737
= 13592 372
imp 13591 13593
imp 13108 13594
all 13595
all 13596
spec 13124 11433 13135
spec 13597 6359 13598
spec 13589 11433 13599
spec 13582 0 13600
mp 13094 13601 13140
* 6359 1278
= 13603 1278
imp 13143 13604
imp 13143 13605
= 13603 1388
imp 13148 13607
imp 13143 13608
all 13609
= 13142 20
= 13603 372
imp 13148 13612
imp 13611 13613
all 13614
all 13615
* 6359 1060
= 13617 372
imp 13117 13618
imp 13611 13619
all 13620
all 13621
all 13622
spec 13133 1 13134
spec 13623 1 13624
spec 13616 1 13625
spec 13610 1 13626
spec 13606 8 13627
mp 13143 13628 13163
mp 13143 13629 13163
mp 13576 13602 13630
= 12989 6484
imp 105 13632
imp 13166 13633
spec 13180 0 13181
spec 13179 6359 13635
spec 13634 11434 13636
mp 13166 13637 13186
mp 11471 13638 11505
subst 13252 13574 13202 13631 13639
mp 13248 13573 13640
subst 12991 13203 12993 13247 13641
subst 12991 12993 12981 13200 13642
mp 12987 12988 13643
intro 13644
mp 12945 12985 13645
+ 12935 0
= 13647 12924
imp 13648 95
all 13649
imp 13650 95
+ 12949 0
= 13652 12924
imp 13653 95
all 13654
imp 13655 95
+ 12924 8
= 12955 13657
imp 13658 95
all 13659
imp 13660 95
imp 225 13661
imp 13656 13662
+ 13074 0
= 13664 12924
imp 13665 95
all 13666
imp 13667 95
+ 13076 0
= 13669 13657
imp 13670 95
all 13671
imp 13672 95
imp 109 13673
imp 13668 13674
all 13675
* 12853 6359
+ 13677 0
= 13678 113
imp 13679 95
all 13680
imp 13681 95
+ 13677 20
+ 13683 0
= 13684 136
imp 13685 95
all 13686
imp 13687 95
imp 109 13688
imp 13682 13689
all 13690
all 13691
spec 145 12980 796
spec 13692 12924 13693
spec 13676 57 13694
spec 13663 12932 13695
+ 6359 0
= 13697 6359
imp 13698 95
all 13699
imp 13700 95
= 13697 8
imp 13702 95
all 13703
imp 13704 95
= 13652 889
imp 13706 95
all 13707
imp 13708 95
imp 13705 13709
imp 12833 13710
* 365 20
+ 13712 0
= 13713 889
imp 13714 95
all 13715
imp 13716 95
imp 109 13717
imp 12844 13718
all 13719
* 12853 20
+ 13721 0
= 13722 149
imp 13723 95
all 13724
imp 13725 95
imp 109 13726
imp 12858 13727
all 13728
all 13729
spec 158 11 796
spec 13730 1 13731
spec 13720 6359 13732
spec 13711 6359 13733
mp 12828 13734 12880
spec 98 6359 796
mp 13701 13735 13736
mp 13651 13696 13737
mp 12919 13738 796
mp 12941 13646 13739
mp 12931 12934 13740
intro 13741
mp 192 12923 13742
intro 13743
intro 13744
gen 13745
gen 13746
spec 12922 128 13747
spec 12915 0 13748
mp 584 13749 796
mp 604 13750 796
mp 273 796 13751
* 128 57
+ 13753 0
= 13754 1
spec 12545 57 796
* 237 57
+ 13757 0
= 13758 1
imp 580 13759
* 8 57
+ 13761 0
= 13762 1
imp 623 13763
all 13764
* 20 57
+ 13766 8
= 5 13767
imp 13768 95
all 13769
imp 13770 95
+ 13767 0
= 13772 1
imp 13773 95
all 13774
imp 13775 95
* 113 57
+ 13777 20
+ 13778 0
= 13779 8
imp 13780 95
all 13781
imp 13782 95
= 11 13778
imp 13784 95
all 13785
imp 13786 95
= 13767 0
imp 13787 13788
imp 13783 13789
spec 206 13762 796
spec 13790 1 13791
= 221 13767
imp 13793 95
all 13794
imp 13795 95
imp 13796 95
spec 12563 13762 12564
+ 1 13767
s 13799
+ 13800 0
= 13801 13799
imp 13802 95
all 13803
imp 13804 95
+ 1 13762
spec 173 13806 796
= 12574 13799
imp 13808 95
all 13809
imp 13810 95
= 13801 12573
imp 13812 95
all 13813
imp 13814 95
+ 1 13778
s 13816
+ 13817 0
= 13818 12585
imp 13819 95
all 13820
imp 13821 95
= 13818 8
imp 13823 95
all 13824
imp 13825 95
imp 12594 13826
imp 13822 13827
+ 13753 113
+ 1 13829
s 13830
+ 13831 0
= 13832 20
imp 13833 95
all 13834
imp 13835 95
= 13832 8
imp 13837 95
all 13838
imp 13839 95
imp 109 13840
imp 13836 13841
all 13842
s 13806
spec 126 13844 796
spec 13843 12614 13845
spec 13828 13806 13846
+ 13844 1
= 13848 12614
spec 13813 1 796
+ 13800 1
= 13851 0
+ 11585 11964
+ 11591 11966
= 13854 11591
imp 10668 13855
imp 1028 13856
= 10670 948
imp 11891 13858
imp 1028 13859
all 13860
= 8713 372
imp 10674 13862
imp 1046 13863
all 13864
all 13865
spec 11616 11433 11617
spec 13866 57 13867
spec 13861 11348 13868
spec 13857 0 13869
mp 1028 13870 1095
mp 11886 13871 11919
= 13844 11585
= 13800 10626
= 13851 11629
imp 3835 13875
imp 13874 13876
= 13817 8
+ 13817 1
= 13879 11
imp 3835 13880
imp 13878 13881
all 13882
= 13831 8
+ 13831 20
= 13885 11
imp 281 13886
imp 13884 13887
all 13888
all 13889
spec 351 13844 796
spec 13890 1 13891
spec 13883 11585 13892
spec 13877 11964 13893
= 13800 0
+ 57 13806
+ 57 13799
= 13897 0
= 13806 11654
= 13799 0
= 13897 11473
imp 13900 13901
imp 6782 13902
= 13816 0
+ 57 13816
= 13905 11
imp 13904 13906
imp 2804 13907
all 13908
spec 2815 13806 2816
spec 13909 11432 13910
spec 13903 11654 13911
mp 11472 13912 11483
+ 11964 11654
+ 11433 11510
= 13915 11510
+ 6558 6866
= 13917 6866
+ 11966 11656
= 13919 11656
imp 13918 13920
imp 905 13921
= 8977 8
+ 6615 10881
= 13924 948
imp 13923 13925
imp 905 13926
all 13927
= 8979 8
+ 6622 8854
= 13930 372
imp 13929 13931
imp 953 13932
all 13933
all 13934
spec 12786 11510 12787
spec 13935 57 13936
spec 13928 11510 13937
spec 13922 0 13938
mp 905 13939 1023
spec 4715 8 4735
mp 905 13941 1023
mp 1358 13942 1440
mp 13916 13940 13943
= 13762 11654
= 13799 12797
imp 13788 13946
imp 7585 13947
= 13778 0
= 13816 11
imp 13949 13950
imp 12801 13951
all 13952
spec 12806 13762 12807
spec 13953 11964 13954
spec 13948 11654 13955
mp 11995 13956 12011
= 13761 11511
= 13766 6867
= 13767 11726
imp 105 13960
imp 13959 13961
= 13777 8
= 13778 11
imp 281 13964
imp 13963 13965
all 13966
= 13753 8
+ 13753 20
= 13969 11
imp 281 13970
imp 13968 13971
all 13972
all 13973
spec 351 13761 796
spec 13974 0 13975
spec 13967 11511 13976
spec 13962 11434 13977
= 13766 0
= 874 0
* 57 11511
* 57 11510
= 13982 11510
* 57 1
= 13984 1
* 57 6866
= 13986 6866
* 57 11515
= 13988 11515
imp 13987 13989
imp 13985 13990
* 57 6872
= 13992 8
* 57 6922
= 13994 1388
imp 13993 13995
imp 13985 13996
all 13997
= 13984 20
* 57 6881
= 14000 8
* 57 6929
= 14002 372
imp 14001 14003
imp 13999 14004
all 14005
all 14006
= 875 8
* 57 1060
= 14009 372
imp 14008 14010
imp 13999 14011
all 14012
all 14013
all 14014
= 876 20
* 57 396
= 14017 372
imp 14008 14018
imp 14016 14019
all 14020
all 14021
all 14022
all 14023
spec 405 57 796
spec 14024 1 14025
spec 14015 11510 14026
spec 14007 1 14027
spec 13998 11510 14028
spec 13991 0 14029
spec 52 57 796
mp 13985 14030 14031
* 57 57
= 14033 57
* 57 1973
= 14035 1973
imp 13985 14036
imp 14034 14037
= 13984 8
= 14035 948
imp 14039 14040
imp 14034 14041
all 14042
= 14033 20
= 14035 372
imp 14039 14045
imp 14044 14046
all 14047
all 14048
* 57 988
= 14050 372
imp 14008 14051
imp 14044 14052
all 14053
all 14054
all 14055
spec 14024 57 14025
spec 14056 1 14057
spec 14049 57 14058
spec 14043 1 14059
spec 14038 8 14060
spec 59 57 796
mp 14034 14061 14062
mp 13985 14063 14031
mp 13983 14032 14064
= 874 61
imp 281 14066
imp 2878 14067
= 875 65
imp 2288 14069
imp 2804 14070
all 14071
= 874 65
imp 281 14073
imp 2804 14074
all 14075
all 14076
spec 389 57 796
spec 14077 8 14078
spec 14072 57 14079
spec 14068 11511 14080
mp 2878 14081 2889
mp 11549 14082 11576
subst 13980 13981 11511 14065 14083
* 0 20
= 76 14085
spec 72 8 796
spec 14086 57 14087
subst 13979 873 11511 14084 14088
mp 13958 13978 14089
mp 11471 14090 11505
subst 13788 11689 11654 11724 14091
mp 13945 13957 14092
subst 13900 13914 11654 13944 14093
mp 13899 13913 14094
subst 13898 11655 11585 11675 14095
spec 353 13806 796
subst 13895 13896 11585 14096 14097
mp 13873 13894 14098
mp 11995 14099 12011
subst 13852 13853 11585 13872 14100
subst 13852 11585 12614 12719 14101
mp 13849 13850 14102
intro 14103
mp 13815 13847 14104
spec 12839 13762 12871
mp 12828 14106 12880
mp 13796 14107 796
mp 13811 14105 14108
mp 13805 13807 14109
intro 14110
mp 13797 13798 14111
mp 13776 13792 14112
s 13767
+ 14114 0
= 14115 1
imp 14116 95
all 14117
imp 14118 95
imp 14119 95
s 13778
+ 14121 0
= 14122 8
imp 14123 95
all 14124
imp 14125 95
imp 14126 95
imp 14127 13787
spec 343 13762 796
spec 14128 1 14129
= 221 14114
imp 14131 95
all 14132
imp 14133 95
= 221 14121
imp 14135 95
all 14136
imp 14137 95
imp 14126 225
imp 14138 14139
s 13762
spec 9164 14141 9165
spec 14140 1 14142
= 9830 14141
spec 14132 16 796
= 0 14114
= 14114 0
+ 57 13762
+ 57 13767
= 14149 0
= 14149 11473
imp 13788 14151
imp 6782 14152
+ 57 13778
= 14154 11
imp 13949 14155
imp 2804 14156
all 14157
spec 2815 13762 2816
spec 14158 11432 14159
spec 14153 11654 14160
mp 11472 14161 11483
mp 13945 14162 14092
subst 14150 11655 11585 11675 14163
spec 353 13762 796
subst 14147 14148 11585 14164 14165
refl 14141
law 14167
subst 14146 14141 11585 14166 14168
= 16 11654
= 8251 11473
imp 7455 14171
imp 6782 14172
spec 9930 11432 9931
spec 14173 11654 14174
mp 11472 14175 12714
+ 11434 11511
+ 11439 11515
= 14178 11656
imp 13918 14179
imp 1028 14180
+ 6731 6922
= 14182 948
imp 13923 14183
imp 1028 14184
all 14185
= 8981 372
imp 13929 14187
imp 1046 14188
all 14189
all 14190
+ 6744 1060
= 14192 372
imp 12779 14193
imp 1046 14194
all 14195
all 14196
all 14197
spec 1076 11433 1089
spec 14198 11510 14199
spec 14191 57 14200
spec 14186 11510 14201
spec 14181 0 14202
mp 1028 14203 1095
mp 13916 14204 13943
= 8 6676
+ 6676 0
= 6253 14207
imp 281 14208
imp 14206 14209
spec 7570 11434 7572
spec 14210 11511 14211
mp 11471 14212 11505
mp 11549 14213 11576
subst 7455 14177 11654 14205 14214
mp 14170 14176 14215
subst 9831 11655 11585 11675 14216
subst 9831 11585 14141 14169 14217
mp 14144 14145 14218
intro 14219
mp 14134 14143 14220
mp 14119 14221 796
mp 9154 9155 14222
intro 14223
mp 14120 14130 14224
mp 13771 14113 14225
intro 14226
gen 14227
gen 14228
spec 13765 128 14229
spec 13760 0 14230
mp 584 14231 796
mp 13755 13756 14232
intro 14233
mp 12547 13752 14234
intro 14235
intro 14236
mp 12551 12908 14237
intro 14238
mp 12554 12556 14239
intro 14240
imp 12413 12405
imp 12423 12415
all 14243
spec 219 1 796
spec 14244 128 14245
spec 14242 0 14246
mp 12400 14247 796
mp 583 14248 796
mp 584 14241 14249
intro 14250
intro 14251
mp 606 12541 14252
intro 14253
= 8 570
imp 12223 14255
= 161 533
imp 14257 95
all 14258
imp 14259 95
+ 12226 20
= 14261 564
imp 14262 95
all 14263
imp 14264 95
imp 14265 95
imp 14260 14266
imp 14267 95
imp 537 14268
imp 14269 95
imp 14256 14270
imp 14271 95
spec 12287 8 12362
mp 12251 14273 796
imp 565 12273
= 0 6235
imp 12288 14276
imp 7716 14277
all 14278
= 685 1
= 0 6253
imp 14280 14281
imp 7724 14282
all 14283
all 14284
imp 12074 14281
imp 7732 14286
all 14287
all 14288
all 14289
+ 6314 0
= 14291 8
imp 14292 95
all 14293
imp 14294 95
spec 205 6253 12560
spec 7759 0 7760
+ 6314 8
s 14298
+ 14299 0
= 14300 14298
imp 14301 95
all 14302
imp 14303 95
+ 6253 0
spec 173 14305 796
= 7772 14298
imp 14307 95
all 14308
imp 14309 95
= 14300 7771
imp 14311 95
all 14312
imp 14313 95
+ 734 20
s 14315
+ 14316 0
= 14317 7784
imp 14318 95
all 14319
imp 14320 95
= 14317 8
imp 14322 95
all 14323
imp 14324 95
imp 7793 14325
imp 14321 14326
+ 570 113
s 14328
+ 14329 0
= 14330 20
imp 14331 95
all 14332
imp 14333 95
= 14330 8
imp 14335 95
all 14336
imp 14337 95
imp 109 14338
imp 14334 14339
all 14340
s 14305
spec 126 14342 796
spec 14341 7814 14343
spec 14327 14305 14344
+ 14342 113
= 14346 7814
spec 14312 113 796
+ 14299 128
= 14349 0
+ 61 6531
+ 14351 8014
+ 6531 7011
= 14353 7826
+ 7836 7835
= 14355 7840
+ 61 7836
+ 14357 8023
= 14358 7845
imp 14356 14359
imp 1028 14360
+ 7850 7849
= 14362 8
+ 61 7850
+ 14364 8032
= 14365 948
imp 14363 14366
imp 1028 14367
all 14368
+ 7860 1653
= 14370 8
+ 61 7860
+ 14372 8040
= 14373 372
imp 14371 14374
imp 1046 14375
all 14376
all 14377
+ 877 1662
+ 14379 113
= 14380 8
+ 61 14379
+ 14382 1060
= 14383 372
imp 14381 14384
imp 1046 14385
all 14386
all 14387
all 14388
spec 1076 6531 1089
spec 14389 7011 14390
spec 14378 57 14391
spec 14369 7826 14392
spec 14361 0 14393
mp 1028 14394 1095
+ 6398 6885
= 14396 7892
imp 9666 14397
imp 1028 14398
+ 6412 6895
= 14400 948
imp 9672 14401
imp 1028 14402
all 14403
+ 6422 6904
= 14405 372
imp 9678 14406
imp 1046 14407
all 14408
all 14409
+ 61 1662
+ 14411 1060
= 14412 372
imp 9686 14413
imp 1046 14414
all 14415
all 14416
all 14417
spec 1076 6376 1089
spec 14418 6873 14419
spec 14410 57 14420
spec 14404 7825 14421
spec 14399 8 14422
mp 1028 14423 1095
mp 9664 14424 9728
mp 14354 14395 14425
= 14342 14351
+ 873 7836
= 14299 14428
+ 14428 0
= 14349 14430
imp 653 14431
imp 14429 14432
= 14316 8
+ 14316 237
= 14435 11
imp 677 14436
imp 14434 14437
all 14438
= 14329 8
+ 14329 20
= 14441 11
imp 281 14442
imp 14440 14443
all 14444
all 14445
spec 351 14342 796
spec 14446 113 14447
spec 14439 14351 14448
spec 14433 8014 14449
= 14299 0
+ 57 14305
+ 57 14298
= 14453 0
+ 8254 10188
+ 8264 10190
= 14456 14357
imp 8263 14457
imp 905 14458
+ 8274 10195
= 14460 948
imp 8273 14461
imp 905 14462
all 14463
+ 8283 10201
= 14465 372
imp 8282 14466
imp 953 14467
all 14468
all 14469
spec 9866 8255 9867
spec 14470 57 14471
spec 14464 6531 14472
spec 14459 0 14473
mp 905 14474 1023
mp 8259 14475 8374
= 14305 10188
= 14298 0
= 14453 8380
imp 14478 14479
imp 8379 14480
= 14315 0
+ 57 14315
= 14483 11
imp 14482 14484
imp 2804 14485
all 14486
spec 2815 14305 2816
spec 14487 8254 14488
spec 14481 10188 14489
mp 8377 14490 8402
+ 8256 8016
+ 8255 8015
= 14493 8255
+ 8261 8020
= 14495 8261
+ 8265 8024
= 14497 10190
imp 14496 14498
imp 905 14499
+ 8271 8029
= 14501 8
+ 8275 8033
= 14503 948
imp 14502 14504
imp 905 14505
all 14506
+ 4438 896
= 14508 8
+ 8284 8041
= 14510 372
imp 14509 14511
imp 953 14512
all 14513
all 14514
+ 8926 988
= 14516 372
imp 8925 14517
imp 953 14518
all 14519
all 14520
all 14521
spec 1004 8255 1017
spec 14522 8015 14523
spec 14515 57 14524
spec 14507 8255 14525
spec 14500 0 14526
mp 905 14527 1023
+ 7351 7091
= 14529 7351
imp 10335 14530
imp 1028 14531
+ 7359 7102
= 14533 948
imp 10341 14534
imp 1028 14535
all 14536
+ 8317 8077
= 14538 372
imp 10347 14539
imp 1046 14540
all 14541
all 14542
spec 8970 6565 8971
spec 14543 57 14544
spec 14537 6682 14545
spec 14532 8 14546
mp 1028 14547 1095
mp 10333 14548 10387
mp 14494 14528 14549
= 14298 9020
imp 105 14551
imp 9019 14552
= 14315 11
imp 281 14554
imp 9024 14555
all 14556
spec 9035 0 9036
spec 14557 8256 14558
spec 14553 8016 14559
mp 8376 14560 8614
mp 8138 14561 8247
subst 14478 14492 10188 14550 14562
mp 14477 14491 14563
subst 14454 14455 14351 14476 14564
spec 353 14305 796
subst 14451 14452 14351 14565 14566
mp 14427 14450 14567
mp 8139 14568 8196
subst 14350 14352 7827 14426 14569
subst 14350 7827 7814 8623 14570
mp 14347 14348 14571
intro 14572
mp 14314 14345 14573
spec 9070 0 9101
mp 9058 14575 9110
mp 9354 14576 796
mp 14310 14574 14577
mp 14304 14306 14578
intro 14579
mp 9355 14297 14580
mp 9359 14296 14581
= 10 6314
imp 14583 95
all 14584
imp 14585 95
imp 14586 95
spec 342 6253 9149
+ 792 6314
s 14589
+ 14590 0
= 14591 14589
imp 14592 95
all 14593
imp 14594 95
+ 114 1
+ 14596 6253
spec 173 14597 796
+ 7762 9
+ 14599 0
= 14600 14589
imp 14601 95
all 14602
imp 14603 95
= 14591 14599
imp 14605 95
all 14606
imp 14607 95
+ 781 734
s 14609
+ 14610 0
+ 7781 160
= 14611 14612
imp 14613 95
all 14614
imp 14615 95
+ 14612 0
= 14617 8
imp 14618 95
all 14619
imp 14620 95
= 14611 8
imp 14622 95
all 14623
imp 14624 95
imp 14621 14625
imp 14616 14626
+ 813 570
s 14628
+ 14629 0
= 14630 20
imp 14631 95
all 14632
imp 14633 95
= 14630 8
imp 14635 95
all 14636
imp 14637 95
imp 109 14638
imp 14634 14639
all 14640
+ 7769 185
s 14597
spec 126 14643 796
spec 14641 14642 14644
spec 14627 14597 14645
+ 14643 1
= 14647 14642
spec 14606 1 796
+ 14590 1
= 14650 0
= 0 14599
= 14599 0
+ 61 6769
+ 8784 14654
+ 8783 6769
= 14656 7826
+ 8789 8260
= 14658 7840
+ 61 8260
+ 8792 14660
= 14661 7845
imp 14659 14662
imp 905 14663
+ 8798 8270
= 14665 8
+ 61 8270
+ 8801 14667
= 14668 948
imp 14666 14669
imp 905 14670
all 14671
+ 3862 2482
= 14673 8
+ 61 2482
+ 8808 14675
= 14676 372
imp 14674 14677
imp 953 14678
all 14679
all 14680
+ 3871 113
= 14682 8
+ 54 3871
+ 14684 988
= 14685 372
imp 14683 14686
imp 953 14687
all 14688
all 14689
all 14690
spec 1004 8783 1017
spec 14691 6769 14692
spec 14681 57 14693
spec 14672 7826 14694
spec 14664 0 14695
mp 905 14696 1023
+ 8782 6681
= 14698 7825
+ 8788 6691
= 14700 7839
+ 8824 6695
= 14702 7892
imp 14701 14703
imp 1028 14704
+ 8797 6702
= 14706 8
+ 8831 6706
= 14708 948
imp 14707 14709
imp 1028 14710
all 14711
+ 3861 2481
= 14713 8
+ 8838 6716
= 14715 372
imp 14714 14716
imp 1046 14717
all 14718
all 14719
+ 3870 113
= 14721 8
+ 4043 1060
= 14723 372
imp 14722 14724
imp 1046 14725
all 14726
all 14727
all 14728
spec 1076 8782 1089
spec 14729 6681 14730
spec 14720 57 14731
spec 14712 7825 14732
spec 14705 8 14733
mp 1028 14734 1095
= 12642 7931
imp 7929 14736
imp 1028 14737
+ 8861 6743
= 14739 948
imp 7936 14740
imp 1028 14741
all 14742
+ 8868 6751
= 14744 372
imp 7943 14745
imp 1046 14746
all 14747
all 14748
+ 4078 1060
= 14750 372
imp 7951 14751
imp 1046 14752
all 14753
all 14754
all 14755
spec 1076 6872 1089
spec 14756 6375 14757
spec 14749 57 14758
spec 14743 7824 14759
spec 14738 20 14760
mp 1028 14761 1095
mp 7927 14762 7984
mp 14699 14735 14763
mp 14657 14697 14764
= 185 14654
+ 889 8789
= 7762 14767
+ 14767 0
= 14599 14769
imp 9173 14770
imp 14768 14771
= 7781 8
= 14612 11
imp 6671 14774
imp 14773 14775
all 14776
= 7800 8
+ 7800 20
= 14779 11
imp 281 14780
imp 14778 14781
all 14782
all 14783
spec 351 7769 796
spec 14784 185 14785
spec 14777 8784 14786
spec 14772 14654 14787
mp 8886 14788 9042
+ 8254 8016
+ 6769 8015
= 14791 6769
+ 8260 8020
= 14793 8260
+ 8264 8024
= 14795 14660
imp 14794 14796
imp 905 14797
+ 8270 8029
= 14799 8
+ 8274 8033
= 14801 948
imp 14800 14802
imp 905 14803
all 14804
+ 2482 896
= 14806 8
+ 8283 8041
= 14808 372
imp 14807 14809
imp 953 14810
all 14811
all 14812
spec 9866 8015 9867
spec 14813 57 14814
spec 14805 6769 14815
spec 14798 0 14816
mp 905 14817 1023
= 9254 6695
imp 9873 14819
imp 1358 14820
= 9259 1388
imp 9192 14822
imp 1358 14823
all 14824
+ 6716 8077
= 14826 372
imp 9882 14827
imp 1393 14828
all 14829
all 14830
spec 9801 6565 9802
spec 14831 1 14832
spec 14825 6681 14833
spec 14821 8 14834
mp 1358 14835 1440
mp 9178 14836 9920
mp 14792 14818 14837
= 6672 8380
imp 105 14839
imp 8379 14840
spec 2814 8254 9237
spec 14841 8016 14842
mp 8377 14843 8402
mp 8138 14844 8247
subst 9170 14790 14654 14838 14845
subst 9173 221 14654 14846 9243
mp 14766 14789 14847
subst 14653 14655 7827 14765 14848
refl 14642
law 14850
subst 14652 14642 7827 14849 14851
+ 54 8015
+ 7827 14853
+ 54 8020
+ 7845 14855
= 14856 7845
imp 8629 14857
imp 1028 14858
+ 54 8029
+ 10069 14860
= 14861 948
imp 8639 14862
imp 1028 14863
all 14864
+ 54 896
+ 10077 14866
= 14867 372
imp 8646 14868
imp 1046 14869
all 14870
all 14871
spec 10090 8015 10091
spec 14872 57 14873
spec 14865 7826 14874
spec 14859 0 14875
mp 1028 14876 1095
mp 8627 14877 8752
= 1 14853
= 14643 7827
= 14590 10120
= 14650 10122
imp 3835 14882
imp 14881 14883
= 14610 8
+ 14610 1
= 14886 11
imp 3835 14887
imp 14885 14888
all 14889
= 14629 8
+ 14629 20
= 14892 11
imp 281 14893
imp 14891 14894
all 14895
all 14896
spec 351 14643 796
spec 14897 1 14898
spec 14890 7827 14899
spec 14884 14853 14900
= 14590 0
+ 57 14597
+ 57 14589
= 14904 0
= 14597 10147
= 14589 0
= 14904 8380
imp 14907 14908
imp 8379 14909
= 14609 0
+ 57 14609
= 14912 11
imp 14911 14913
imp 2804 14914
all 14915
spec 2815 14597 2816
spec 14916 8254 14917
spec 14910 10147 14918
mp 8377 14919 8402
+ 7830 8256
+ 7011 8255
= 14922 8783
+ 7835 8261
= 14924 8789
+ 7842 8265
= 14926 10149
imp 14925 14927
imp 1028 14928
+ 7849 8271
= 14930 8
+ 7853 8275
= 14932 948
imp 14931 14933
imp 1028 14934
all 14935
+ 1653 4438
= 14937 8
+ 7863 8284
= 14939 372
imp 14938 14940
imp 1046 14941
all 14942
all 14943
spec 7880 8255 7881
spec 14944 57 14945
spec 14936 8783 14946
spec 14929 0 14947
mp 1028 14948 1095
= 11024 8788
= 11026 8824
imp 14950 14951
imp 905 14952
= 11033 948
imp 11032 14954
imp 905 14955
all 14956
+ 1652 2487
= 14958 8
+ 6904 8317
= 14960 372
imp 14959 14961
imp 953 14962
all 14963
all 14964
spec 7919 6682 7920
spec 14965 57 14966
spec 14957 8782 14967
spec 14953 8 14968
mp 905 14969 1023
= 11056 8854
imp 8100 14971
imp 905 14972
= 11061 948
imp 8106 14974
imp 905 14975
all 14976
+ 6946 8348
= 14978 372
imp 8112 14979
imp 953 14980
all 14981
all 14982
spec 7958 6564 7959
spec 14983 57 14984
spec 14977 6872 14985
spec 14973 20 14986
mp 905 14987 1023
mp 8098 14988 8134
mp 11019 14970 14989
mp 14923 14949 14990
= 14596 7830
= 792 7990
= 14589 7993
imp 7461 14994
imp 14993 14995
= 781 8
= 14609 11
imp 8384 14998
imp 14997 14999
all 15000
+ 813 20
= 15002 11
imp 281 15003
imp 5049 15004
all 15005
all 15006
spec 351 14596 796
spec 15007 6253 15008
spec 15001 7830 15009
spec 14996 8256 15010
= 792 0
+ 7830 14853
+ 7842 14855
= 15014 7842
imp 8022 15015
imp 1028 15016
+ 7853 14860
= 15018 948
imp 8031 15019
imp 1028 15020
all 15021
+ 7863 14866
= 15023 372
imp 8039 15024
imp 1046 15025
all 15026
all 15027
spec 7880 8015 7881
spec 15028 57 15029
spec 15022 7011 15030
spec 15017 0 15031
mp 1028 15032 1095
mp 8019 15033 8136
= 792 7993
imp 3835 15035
imp 7991 15036
= 781 11
imp 3835 15038
imp 7997 15039
all 15040
spec 8008 1 8009
spec 15041 7830 15042
spec 15037 14853 15043
mp 7989 15044 8249
= 1 8015
spec 5333 8015 5334
= 1 6565
spec 5338 6565 5339
= 1 6564
spec 5343 6564 5344
spec 5348 1 5349
mp 5361 15052 5367
mp 15050 15051 15053
mp 15048 15049 15054
mp 15046 15047 15055
mp 14879 15045 15056
subst 15012 15013 7830 15034 15057
mp 14992 15011 15058
mp 8376 15059 8614
subst 14907 14921 10147 14991 15060
mp 14906 14920 15061
subst 14905 10148 7827 10172 15062
spec 353 14597 796
subst 14902 14903 7827 15063 15064
mp 14880 14901 15065
mp 14879 15066 15056
subst 14651 14854 7827 14878 15067
subst 14651 7827 14642 14852 15068
mp 14648 14649 15069
intro 15070
mp 14608 14646 15071
+ 7762 0
= 15073 792
imp 15074 95
all 15075
imp 15076 95
+ 7781 0
= 15078 781
imp 15079 95
all 15080
imp 15081 95
+ 781 8
= 14617 15083
imp 15084 95
all 15085
imp 15086 95
imp 178 15087
imp 15082 15088
+ 7800 0
= 15090 813
imp 15091 95
all 15092
imp 15093 95
+ 14779 0
= 15095 6029
imp 15096 95
all 15097
imp 15098 95
imp 109 15099
imp 15094 15100
all 15101
+ 564 548
+ 15103 0
= 15104 113
imp 15105 95
all 15106
imp 15107 95
+ 15103 20
+ 15109 0
= 15110 136
imp 15111 95
all 15112
imp 15113 95
imp 109 15114
imp 15108 15115
all 15116
all 15117
spec 145 7769 796
spec 15118 14596 15119
spec 15102 185 15120
spec 15089 6253 15121
= 14291 791
imp 15123 95
all 15124
imp 15125 95
+ 734 0
= 15127 780
imp 15128 95
all 15129
imp 15130 95
+ 780 8
= 15078 15132
imp 15133 95
all 15134
imp 15135 95
imp 10479 15136
imp 15131 15137
= 5952 812
imp 15139 95
all 15140
imp 15141 95
+ 9030 0
= 15143 6079
imp 15144 95
all 15145
imp 15146 95
imp 109 15147
imp 15142 15148
all 15149
= 573 113
imp 15151 95
all 15152
imp 15153 95
+ 564 20
+ 15155 0
= 15156 136
imp 15157 95
all 15158
imp 15159 95
imp 109 15160
imp 15154 15161
all 15162
all 15163
spec 145 6253 796
spec 15164 114 15165
spec 15150 113 15166
spec 15138 1 15167
= 6253 114
= 15127 8
imp 15170 95
all 15171
imp 15172 95
imp 7461 15173
spec 111 6253 796
spec 15174 114 15175
= 0 791
refl 114
law 15178
subst 15177 114 6253 796 15179
mp 15169 15176 15180
mp 15126 15168 15181
spec 10517 1 10518
mp 12074 15183 796
mp 650 15182 15184
mp 15077 15122 15185
mp 14586 15186 796
mp 14604 15072 15187
mp 14595 14598 15188
intro 15189
mp 14587 14588 15190
mp 14295 14582 15191
intro 15192
intro 15193
gen 15194
gen 15195
gen 15196
gen 15197
spec 14290 548 15198
spec 14285 237 15199
spec 14279 128 15200
spec 14275 8 15201
mp 571 15202 796
mp 12223 15203 796
intro 15204
mp 14256 796 15205
s 675
+ 15207 0
= 15208 6238
imp 15209 95
all 15210
imp 15211 95
imp 15212 11273
imp 565 15213
s 7717
+ 15215 0
= 15216 6256
imp 15217 95
all 15218
imp 15219 95
imp 15220 12313
imp 7716 15221
all 15222
+ 704 704
= 7742 15224
imp 15225 95
all 15226
imp 15227 95
= 10 704
imp 15229 95
all 15230
imp 15231 95
imp 15228 15232
imp 7724 15233
all 15234
all 15235
= 7742 6279
imp 15237 95
all 15238
imp 15239 95
imp 15240 457
imp 7732 15241
all 15242
all 15243
all 15244
imp 6122 95
imp 10479 95
imp 15247 273
spec 233 113 796
spec 15248 0 15249
+ 6314 6279
+ 15251 8
s 15252
+ 15253 0
= 15254 15252
imp 15255 95
all 15256
imp 15257 95
+ 6253 6264
+ 15259 0
spec 173 15260 796
+ 7771 128
+ 15262 0
= 15263 15252
imp 15264 95
all 15265
imp 15266 95
= 15254 15262
imp 15268 95
all 15269
imp 15270 95
+ 734 600
+ 15272 20
s 15273
+ 15274 0
+ 7784 237
= 15275 15276
imp 15277 95
all 15278
imp 15279 95
+ 15276 0
= 15281 8
imp 15282 95
all 15283
imp 15284 95
= 15275 8
imp 15286 95
all 15287
imp 15288 95
imp 15285 15289
imp 15280 15290
+ 570 12909
+ 15292 113
s 15293
+ 15294 0
= 15295 20
imp 15296 95
all 15297
imp 15298 95
= 15295 8
imp 15300 95
all 15301
imp 15302 95
imp 109 15303
imp 15299 15304
all 15305
+ 7814 113
s 15260
spec 126 15308 796
spec 15306 15307 15309
spec 15291 15260 15310
+ 15308 1
= 15312 15307
spec 15269 1 796
+ 15253 1
= 15315 0
+ 61 7226
= 0 15262
= 15262 0
+ 7827 8014
+ 7826 7011
= 15321 7226
+ 7840 7835
+ 874 7087
= 15323 15324
+ 7845 8023
+ 61 15324
= 15326 15327
imp 15325 15328
imp 1028 15329
+ 8637 7849
= 15331 8
+ 10069 8032
= 15333 948
imp 15332 15334
imp 1028 15335
all 15336
+ 881 1653
= 15338 8
+ 10077 8040
= 15340 372
imp 15339 15341
imp 1046 15342
all 15343
all 15344
spec 10090 7011 10091
spec 15345 57 15346
spec 15337 7226 15347
spec 15330 0 15348
mp 1028 15349 1095
+ 7825 6873
= 15351 6382
+ 7839 6882
= 15353 7087
+ 7892 6885
= 15355 7090
imp 15354 15356
imp 1028 15357
+ 8636 6892
= 15359 8
+ 8680 6895
= 15361 948
imp 15360 15362
imp 1028 15363
all 15364
+ 880 1652
= 15366 8
+ 8687 6904
= 15368 372
imp 15367 15369
imp 1046 15370
all 15371
all 15372
spec 8702 6873 8703
spec 15373 57 15374
spec 15365 6382 15375
spec 15358 8 15376
mp 1028 15377 1095
+ 7824 6872
= 15379 6381
+ 7838 6881
= 15381 7086
+ 7931 6929
= 15383 7138
imp 15382 15384
imp 1028 15385
+ 8635 6891
= 15387 8
+ 8719 6937
= 15389 948
imp 15388 15390
imp 1028 15391
all 15392
+ 879 1651
= 15394 8
+ 8726 6946
= 15396 372
imp 15395 15397
imp 1046 15398
all 15399
all 15400
spec 8741 6872 8742
spec 15401 57 15402
spec 15393 6381 15403
spec 15386 20 15404
mp 1028 15405 1095
+ 1277 1973
= 15407 6487
imp 1028 15408
imp 6961 15409
= 15407 6491
imp 1283 15411
imp 6961 15412
all 15413
= 15407 372
imp 1283 15415
imp 6970 15416
all 15417
all 15418
+ 1277 988
= 15420 372
imp 1294 15421
imp 6970 15422
all 15423
all 15424
all 15425
spec 6990 57 6991
spec 15426 1 15427
spec 15419 6359 15428
spec 15414 57 15429
spec 15410 113 15430
mp 6961 15431 7005
mp 1028 15432 1095
mp 15380 15406 15433
mp 15352 15378 15434
mp 15322 15350 15435
= 7814 7827
= 7771 10120
= 15262 10122
imp 653 15439
imp 15438 15440
= 7784 8
= 15276 11
imp 677 15443
imp 15442 15444
all 15445
s 570
+ 812 15447
= 15448 8
+ 15448 20
= 15450 11
imp 281 15451
imp 15449 15452
all 15453
all 15454
spec 351 7814 796
spec 15455 113 15456
spec 15446 7827 15457
spec 15441 8014 15458
mp 15437 15459 8620
mp 8139 15460 8196
subst 15319 15320 15317 15436 15461
refl 15307
law 15463
subst 15318 15307 15317 15462 15464
+ 15317 14853
+ 7226 8015
= 15467 7226
+ 15324 8020
= 15469 15324
+ 15327 14855
= 15471 15327
imp 15470 15472
imp 1028 15473
+ 875 7098
+ 15475 8029
= 15476 8
+ 61 15475
+ 15478 14860
= 15479 948
imp 15477 15480
imp 1028 15481
all 15482
+ 876 7111
+ 15484 896
= 15485 8
+ 61 15484
+ 15487 14866
= 15488 372
imp 15486 15489
imp 1046 15490
all 15491
all 15492
* 6359 548
+ 15494 57
+ 878 15495
+ 877 15496
+ 15497 113
= 15498 8
+ 61 15497
+ 15500 1060
= 15501 372
imp 15499 15502
imp 1046 15503
all 15504
all 15505
all 15506
spec 1076 7226 1089
spec 15507 8015 15508
spec 15493 57 15509
spec 15483 7226 15510
spec 15474 0 15511
mp 1028 15512 1095
= 7088 7087
= 7092 7090
imp 15514 15515
imp 1028 15516
= 7103 948
imp 7100 15518
imp 1028 15519
all 15520
+ 7111 895
= 15522 8
+ 7114 8077
= 15524 372
imp 15523 15525
imp 1046 15526
all 15527
all 15528
+ 15496 113
= 15530 8
+ 61 15496
+ 15532 1060
= 15533 372
imp 15531 15534
imp 1046 15535
all 15536
all 15537
all 15538
spec 1076 6382 1089
spec 15539 6565 15540
spec 15529 57 15541
spec 15521 6382 15542
spec 15517 8 15543
mp 1028 15544 1095
= 7136 7086
= 7139 7138
imp 15546 15547
imp 1028 15548
= 7147 948
imp 7145 15550
imp 1028 15551
all 15552
+ 7110 894
= 15554 8
+ 7155 7543
= 15556 372
imp 15555 15557
imp 1046 15558
all 15559
all 15560
+ 15495 113
= 15562 8
+ 61 15495
+ 15564 1060
= 15565 372
imp 15563 15566
imp 1046 15567
all 15568
all 15569
all 15570
spec 1076 6381 1089
spec 15571 6564 15572
spec 15561 57 15573
spec 15553 6381 15574
spec 15549 20 15575
mp 1028 15576 1095
spec 7174 113 7217
mp 7170 15578 7219
mp 1028 15579 1095
mp 7131 15577 15580
mp 7080 15545 15581
mp 15468 15513 15582
= 15308 15317
+ 873 15324
= 15253 15585
+ 15585 0
= 15315 15587
imp 3835 15588
imp 15586 15589
= 15274 8
+ 15274 1
= 15592 11
imp 3835 15593
imp 15591 15594
all 15595
= 15294 8
+ 15294 20
= 15598 11
imp 281 15599
imp 15597 15600
all 15601
all 15602
spec 351 15308 796
spec 15603 1 15604
spec 15596 15317 15605
spec 15590 14853 15606
= 15253 0
+ 57 15260
+ 57 15252
= 15610 0
+ 873 7258
+ 61 15612
+ 8254 15613
+ 6769 15612
= 15615 7226
+ 874 7266
+ 8260 15617
= 15618 15324
+ 61 15617
+ 8264 15620
= 15621 15327
imp 15619 15622
imp 905 15623
+ 875 7275
+ 8270 15625
= 15626 8
+ 61 15625
+ 8274 15628
= 15629 948
imp 15627 15630
imp 905 15631
all 15632
+ 877 7366
+ 876 15634
+ 2482 15635
= 15636 8
+ 61 15635
+ 8283 15638
= 15639 372
imp 15637 15640
imp 953 15641
all 15642
all 15643
spec 9866 15612 9867
spec 15644 57 15645
spec 15633 7226 15646
spec 15624 0 15647
mp 905 15648 1023
= 7267 7087
= 7270 7090
imp 15650 15651
imp 905 15652
= 7279 948
imp 7277 15654
imp 905 15655
all 15656
+ 2481 15634
= 15658 8
+ 61 15634
+ 6716 15660
= 15661 372
imp 15659 15662
imp 953 15663
all 15664
all 15665
spec 8332 7258 8333
spec 15666 57 15667
spec 15657 6382 15668
spec 15653 8 15669
mp 905 15670 1023
= 6447 7086
= 7304 7138
imp 15672 15673
imp 905 15674
= 7310 948
imp 6457 15676
imp 905 15677
all 15678
+ 1644 7366
= 15680 8
+ 61 7366
+ 6751 15682
= 15683 372
imp 15681 15684
imp 953 15685
all 15686
all 15687
spec 8363 6378 8364
spec 15688 57 15689
spec 15679 6381 15690
spec 15675 20 15691
mp 905 15692 1023
spec 6490 113 6522
mp 6483 15694 6524
mp 1028 15695 1095
mp 6439 15693 15696
mp 7260 15671 15697
mp 15616 15649 15698
= 15260 15613
= 15252 0
= 15610 8380
imp 15701 15702
imp 8379 15703
= 15273 0
+ 57 15273
= 15706 11
imp 15705 15707
imp 2804 15708
all 15709
spec 2815 15260 2816
spec 15710 8254 15711
spec 15704 15613 15712
mp 8377 15713 8402
+ 54 15612
+ 15715 8016
+ 15612 8015
= 15717 15612
+ 15617 8020
= 15719 15617
+ 54 15617
+ 15721 8024
= 15722 15620
imp 15720 15723
imp 905 15724
+ 15625 8029
= 15726 8
+ 54 15625
+ 15728 8033
= 15729 948
imp 15727 15730
imp 905 15731
all 15732
+ 15635 896
= 15734 8
+ 54 15635
+ 15736 8041
= 15737 372
imp 15735 15738
imp 953 15739
all 15740
all 15741
+ 15494 1
+ 878 15743
+ 877 15744
+ 15745 113
= 15746 8
+ 54 15745
+ 15748 988
= 15749 372
imp 15747 15750
imp 953 15751
all 15752
all 15753
all 15754
spec 1004 15612 1017
spec 15755 8015 15756
spec 15742 57 15757
spec 15733 15612 15758
spec 15725 0 15759
mp 905 15760 1023
+ 7258 6565
= 15762 7258
+ 7266 6575
= 15764 7266
+ 7269 7091
= 15766 7269
imp 15765 15767
imp 1028 15768
+ 7275 6586
= 15770 8
+ 7278 7102
= 15772 948
imp 15771 15773
imp 1028 15774
all 15775
+ 15634 895
= 15777 8
+ 15660 8077
= 15779 372
imp 15778 15780
imp 1046 15781
all 15782
all 15783
+ 15744 113
= 15785 8
+ 61 15744
+ 15787 1060
= 15788 372
imp 15786 15789
imp 1046 15790
all 15791
all 15792
all 15793
spec 1076 7258 1089
spec 15794 6565 15795
spec 15784 57 15796
spec 15776 7258 15797
spec 15769 8 15798
mp 1028 15799 1095
= 7392 6394
+ 7303 6622
= 15802 7303
imp 15801 15803
imp 1028 15804
+ 7309 6630
= 15806 948
imp 7400 15807
imp 1028 15808
all 15809
+ 7366 894
= 15811 8
+ 15682 7543
= 15813 372
imp 15812 15814
imp 1046 15815
all 15816
all 15817
+ 15743 113
= 15819 8
+ 61 15743
+ 15821 1060
= 15822 372
imp 15820 15823
imp 1046 15824
all 15825
all 15826
all 15827
spec 1076 6378 1089
spec 15828 6564 15829
spec 15818 57 15830
spec 15810 6378 15831
spec 15805 20 15832
mp 1028 15833 1095
spec 7426 113 7446
mp 7170 15835 7219
mp 1358 15836 1440
mp 7387 15834 15837
mp 15763 15800 15838
mp 15718 15761 15839
= 15259 15715
+ 889 15617
= 15251 15842
+ 15842 0
= 15252 15844
imp 105 15845
imp 15843 15846
= 15272 8
= 15273 11
imp 281 15849
imp 15848 15850
all 15851
= 15292 8
+ 15292 20
= 15854 11
imp 281 15855
imp 15853 15856
all 15857
all 15858
spec 351 15259 796
spec 15859 0 15860
spec 15852 15715 15861
spec 15847 8016 15862
= 15251 0
+ 54 7453
+ 8256 15865
+ 8255 7453
= 15867 15612
+ 355 6395
+ 8261 15869
= 15870 15617
+ 54 15869
+ 8265 15872
= 15873 15721
imp 15871 15874
imp 1358 15875
+ 890 6409
+ 8271 15877
= 15878 8
+ 54 15877
+ 8275 15880
= 15881 1388
imp 15879 15882
imp 1358 15883
all 15884
+ 891 7367
+ 4438 15886
= 15887 8
+ 54 15886
+ 8284 15889
= 15890 372
imp 15888 15891
imp 1393 15892
all 15893
all 15894
spec 8933 7453 8934
spec 15895 1 15896
spec 15885 15612 15897
spec 15876 0 15898
mp 1358 15899 1440
+ 6682 6379
= 15901 7258
+ 6692 6395
= 15903 7266
+ 7351 6399
= 15905 7269
imp 15904 15906
imp 1028 15907
+ 6703 6409
= 15909 8
+ 7359 6413
= 15911 948
imp 15910 15912
imp 1028 15913
all 15914
+ 2487 7367
= 15916 8
+ 8317 7370
= 15918 372
imp 15917 15919
imp 1046 15920
all 15921
all 15922
spec 8970 6379 8971
spec 15923 57 15924
spec 15915 7258 15925
spec 15908 8 15926
mp 1028 15927 1095
= 13333 6378
= 13340 6394
+ 6737 6450
= 15931 7303
imp 15930 15932
imp 1028 15933
+ 6585 6408
= 15935 8
+ 6744 6459
= 15937 948
imp 15936 15938
imp 1028 15939
all 15940
+ 894 7366
= 15942 8
+ 8348 7409
= 15944 372
imp 15943 15945
imp 1046 15946
all 15947
all 15948
spec 9005 6378 9006
spec 15949 57 15950
spec 15941 6378 15951
spec 15934 20 15952
mp 1028 15953 1095
spec 13364 113 13384
mp 6483 15955 6524
mp 1358 15956 1440
mp 15929 15954 15957
mp 15902 15928 15958
mp 15868 15900 15959
= 6264 15865
= 15251 9020
imp 6539 15962
imp 9019 15963
= 600 0
= 15272 11
imp 15965 15966
imp 9024 15967
all 15968
spec 9035 6264 9036
spec 15969 8256 15970
spec 15964 15865 15971
mp 8376 15972 8614
+ 8014 8014
+ 7011 7011
= 15975 7453
+ 7835 7835
= 15977 15869
+ 8023 8023
= 15979 15872
imp 15978 15980
imp 1358 15981
+ 7849 7849
= 15983 8
+ 8032 8032
= 15985 1388
imp 15984 15986
imp 1358 15987
all 15988
+ 1653 1653
= 15990 8
+ 8040 8040
= 15992 372
imp 15991 15993
imp 1393 15994
all 15995
all 15996
+ 1842 1060
= 15998 372
imp 7872 15999
imp 1393 16000
all 16001
all 16002
all 16003
spec 1433 7011 1434
spec 16004 7011 16005
spec 15997 1 16006
spec 15989 7453 16007
spec 15982 0 16008
mp 1358 16009 1440
= 6883 6395
= 6886 6399
imp 16011 16012
imp 1358 16013
= 6896 1388
imp 6894 16015
imp 1358 16016
all 16017
+ 1652 1652
= 16019 8
+ 6904 6904
= 16021 372
imp 16020 16022
imp 1393 16023
all 16024
all 16025
spec 8090 6873 8091
spec 16026 1 16027
spec 16018 6379 16028
spec 16014 8 16029
mp 1358 16030 1440
= 6927 6394
= 6930 6450
imp 16032 16033
imp 1358 16034
= 6938 1388
imp 6936 16036
imp 1358 16037
all 16038
+ 1651 1651
= 16040 8
+ 6946 6946
= 16042 372
imp 16041 16043
imp 1393 16044
all 16045
all 16046
spec 8125 6872 8126
spec 16047 1 16048
spec 16039 6378 16049
spec 16035 20 16050
mp 1358 16051 1440
spec 6965 113 6995
mp 6961 16053 7005
mp 1358 16054 1440
mp 6921 16052 16055
mp 6875 16031 16056
mp 15976 16010 16057
= 6279 8142
imp 653 16059
imp 8141 16060
= 600 11
imp 677 16062
imp 667 16063
all 16064
spec 3605 113 3606
spec 16065 8014 16066
spec 16061 8014 16067
mp 8139 16068 8196
mp 8139 16069 8196
subst 6539 15974 15865 16058 16070
mp 15961 15973 16071
subst 15864 15866 15715 15960 16072
mp 15841 15863 16073
mp 8138 16074 8247
subst 15701 15716 15613 15840 16075
mp 15700 15714 16076
subst 15611 15614 15317 15699 16077
spec 353 15260 796
subst 15608 15609 15317 16078 16079
mp 15584 15607 16080
mp 14879 16081 15056
subst 15316 15466 15317 15583 16082
subst 15316 15317 15307 15465 16083
mp 15313 15314 16084
intro 16085
mp 15271 15311 16086
= 7772 15251
imp 16088 95
all 16089
imp 16090 95
= 7789 15272
imp 16092 95
all 16093
imp 16094 95
+ 15272 8
= 15281 16096
imp 16097 95
all 16098
imp 16099 95
imp 10479 16100
imp 16095 16101
+ 15448 0
= 16103 15292
imp 16104 95
all 16105
imp 16106 95
+ 15450 0
+ 15292 8
= 16108 16109
imp 16110 95
all 16111
imp 16112 95
imp 109 16113
imp 16107 16114
all 16115
+ 840 591
+ 16117 0
= 16118 113
imp 16119 95
all 16120
imp 16121 95
+ 16117 20
+ 16123 0
= 16124 136
imp 16125 95
all 16126
imp 16127 95
imp 109 16128
imp 16122 16129
all 16130
all 16131
spec 145 7814 796
spec 16132 15259 16133
spec 16116 113 16134
spec 16102 0 16135
spec 9070 6264 9101
mp 9058 16137 9110
mp 15240 16138 796
mp 16091 16136 16139
mp 6122 16140 796
mp 15267 16087 16141
mp 15258 15261 16142
intro 16143
mp 15246 15250 16144
intro 16145
intro 16146
gen 16147
gen 16148
gen 16149
gen 16150
spec 15245 548 16151
spec 15236 237 16152
spec 15223 128 16153
spec 15214 8 16154
mp 571 16155 796
mp 597 16156 796
mp 14260 796 16157
* 548 57
+ 16159 8
= 16160 570
spec 14263 57 796
* 533 57
+ 16163 0
= 16164 564
imp 565 16165
* 660 57
+ 16167 0
= 16168 6235
imp 7716 16169
all 16170
* 685 57
+ 16172 0
= 16173 6253
imp 7724 16174
all 16175
all 16176
+ 13777 0
= 16178 6253
imp 7732 16179
all 16180
all 16181
all 16182
+ 13753 8
= 14291 16184
imp 16185 95
all 16186
imp 16187 95
+ 16184 0
= 16189 6314
imp 16190 95
all 16191
imp 16192 95
+ 13757 20
+ 16194 0
= 16195 8
imp 16196 95
all 16197
imp 16198 95
= 11 16194
imp 16200 95
all 16201
imp 16202 95
= 16184 0
imp 16203 16204
imp 16199 16205
spec 206 16178 796
spec 16206 6253 16207
= 7742 16184
imp 16209 95
all 16210
imp 16211 95
imp 16212 95
spec 7759 16178 7760
+ 6314 16184
s 16215
+ 16216 0
= 16217 16215
imp 16218 95
all 16219
imp 16220 95
+ 6253 16178
spec 173 16222 796
= 7772 16215
imp 16224 95
all 16225
imp 16226 95
= 16217 7771
imp 16228 95
all 16229
imp 16230 95
+ 734 16194
s 16232
+ 16233 0
= 16234 7784
imp 16235 95
all 16236
imp 16237 95
= 16234 8
imp 16239 95
all 16240
imp 16241 95
imp 7793 16242
imp 16238 16243
* 362 57
+ 16245 113
+ 570 16246
s 16247
+ 16248 0
= 16249 20
imp 16250 95
all 16251
imp 16252 95
= 16249 8
imp 16254 95
all 16255
imp 16256 95
imp 109 16257
imp 16253 16258
all 16259
s 16222
spec 126 16261 796
spec 16260 7814 16262
spec 16244 16222 16263
+ 16261 1
= 16265 7814
spec 16229 1 796
+ 16216 1
= 16268 0
= 16261 7827
= 16216 10120
= 16268 10122
imp 3835 16272
imp 16271 16273
= 16233 8
+ 16233 1
= 16276 11
imp 3835 16277
imp 16275 16278
all 16279
= 16248 8
+ 16248 20
= 16282 11
imp 281 16283
imp 16281 16284
all 16285
all 16286
spec 351 16261 796
spec 16287 1 16288
spec 16280 7827 16289
spec 16274 14853 16290
= 16216 0
+ 57 16222
+ 57 16215
= 16294 0
= 16222 10147
= 16215 0
= 16294 8380
imp 16297 16298
imp 8379 16299
= 16232 0
+ 57 16232
= 16302 11
imp 16301 16303
imp 2804 16304
all 16305
spec 2815 16222 2816
spec 16306 8254 16307
spec 16300 10147 16308
mp 8377 16309 8402
+ 8256 7830
+ 8265 7842
= 16312 10149
imp 8905 16313
imp 905 16314
+ 8275 7853
= 16316 948
imp 8911 16317
imp 905 16318
all 16319
+ 8284 7863
= 16321 372
imp 8917 16322
imp 953 16323
all 16324
all 16325
spec 14522 7011 14523
spec 16326 57 16327
spec 16320 8783 16328
spec 16315 0 16329
mp 905 16330 1023
mp 8903 16331 9016
= 16178 7830
= 16215 9020
imp 16204 16334
imp 9019 16335
= 16194 0
= 16232 11
imp 16337 16338
imp 9024 16339
all 16340
spec 9035 16178 9036
spec 16341 8256 16342
spec 16336 7830 16343
mp 8376 16344 8614
= 13777 8014
= 13753 8140
= 16184 8142
imp 105 16348
imp 16347 16349
= 13757 8
= 16194 11
imp 281 16352
imp 16351 16353
all 16354
= 16245 8
+ 16245 20
= 16357 11
imp 281 16358
imp 16356 16359
all 16360
all 16361
spec 351 13777 796
spec 16362 0 16363
spec 16355 8014 16364
spec 16350 8016 16365
= 13753 0
= 876 0
* 57 8014
* 57 7011
= 16370 7011
* 57 7835
= 16372 7835
* 57 8023
= 16374 8023
imp 16373 16375
imp 13985 16376
* 57 7849
= 16378 8
* 57 8032
= 16380 1388
imp 16379 16381
imp 13985 16382
all 16383
* 57 1653
= 16385 8
* 57 8040
= 16387 372
imp 16386 16388
imp 13999 16389
all 16390
all 16391
spec 14015 7011 14026
spec 16392 1 16393
spec 16384 7011 16394
spec 16377 0 16395
mp 13985 16396 14031
* 57 6873
= 16398 6873
* 57 6882
= 16400 6882
* 57 6885
= 16402 6885
imp 16401 16403
imp 13985 16404
* 57 6892
= 16406 8
* 57 6895
= 16408 1388
imp 16407 16409
imp 13985 16410
all 16411
* 57 1652
= 16413 8
* 57 6904
= 16415 372
imp 16414 16416
imp 13999 16417
all 16418
all 16419
spec 14015 6873 14026
spec 16420 1 16421
spec 16412 6873 16422
spec 16405 8 16423
mp 13985 16424 14031
= 13992 6872
= 14000 6881
= 14002 6929
imp 16427 16428
imp 13985 16429
* 57 6891
= 16431 8
* 57 6937
= 16433 1388
imp 16432 16434
imp 13985 16435
all 16436
* 57 1651
= 16438 8
* 57 6946
= 16440 372
imp 16439 16441
imp 13999 16442
all 16443
all 16444
spec 14015 6872 14026
spec 16445 1 16446
spec 16437 6872 16447
spec 16430 20 16448
mp 13985 16449 14031
spec 14038 113 14060
mp 14034 16451 14062
mp 13985 16452 14031
mp 16426 16450 16453
mp 16399 16425 16454
mp 16371 16397 16455
= 876 61
imp 653 16457
imp 2878 16458
= 877 65
imp 677 16460
imp 2804 16461
all 16462
spec 14077 113 14078
spec 16463 57 16464
spec 16459 8014 16465
mp 2878 16466 2889
mp 8139 16467 8196
subst 16368 16369 8014 16456 16468
* 0 128
= 395 16470
spec 72 113 796
spec 16471 57 16472
subst 16367 875 8014 16469 16473
mp 16346 16366 16474
mp 8138 16475 8247
subst 16204 8017 7830 8137 16476
mp 16333 16345 16477
subst 16297 16311 10147 16332 16478
mp 16296 16310 16479
subst 16295 10148 7827 10172 16480
spec 353 16222 796
subst 16292 16293 7827 16481 16482
mp 16270 16291 16483
mp 14879 16484 15056
subst 16269 14854 7827 14878 16485
subst 16269 7827 7814 8623 16486
mp 16266 16267 16487
intro 16488
mp 16231 16264 16489
spec 9070 16178 9101
mp 9058 16491 9110
mp 16212 16492 796
mp 16227 16490 16493
mp 16221 16223 16494
intro 16495
mp 16213 16214 16496
mp 16193 16208 16497
s 16184
+ 16499 0
= 16500 6314
imp 16501 95
all 16502
imp 16503 95
imp 16504 95
s 16194
+ 16506 0
= 16507 8
imp 16508 95
all 16509
imp 16510 95
imp 16511 95
imp 16512 16203
spec 343 16178 796
spec 16513 6253 16514
+ 791 6314
s 16516
+ 16517 0
= 16518 16516
imp 16519 95
all 16520
imp 16521 95
+ 114 6253
spec 173 16523 796
+ 6314 16499
+ 16525 0
= 16526 16516
imp 16527 95
all 16528
imp 16529 95
= 16518 16525
imp 16531 95
all 16532
imp 16533 95
+ 780 734
s 16535
+ 16536 0
+ 734 16506
= 16537 16538
imp 16539 95
all 16540
imp 16541 95
+ 16538 0
= 16543 8
imp 16544 95
all 16545
imp 16546 95
= 16537 8
imp 16548 95
all 16549
imp 16550 95
imp 16547 16551
imp 16542 16552
+ 812 570
s 16554
+ 16555 0
= 16556 20
imp 16557 95
all 16558
imp 16559 95
= 16556 8
imp 16561 95
all 16562
imp 16563 95
imp 109 16564
imp 16560 16565
all 16566
s 16178
+ 6253 16568
s 16523
spec 126 16570 796
spec 16567 16569 16571
spec 16553 16523 16572
+ 16570 1
= 16574 16569
spec 16532 1 796
+ 16517 1
= 16577 0
= 0 16525
= 16525 0
+ 355 7824
+ 889 16581
+ 61 16582
+ 8256 16583
+ 8255 16582
= 16585 7826
+ 890 7838
+ 355 16587
+ 8261 16588
= 16589 7840
+ 61 16588
+ 8265 16591
= 16592 7845
imp 16590 16593
imp 905 16594
+ 891 8635
+ 890 16596
+ 8271 16597
= 16598 8
+ 61 16597
+ 8275 16600
= 16601 948
imp 16599 16602
imp 905 16603
all 16604
+ 892 879
+ 891 16606
+ 4438 16607
= 16608 8
+ 61 16607
+ 8284 16610
= 16611 372
imp 16609 16612
imp 953 16613
all 16614
all 16615
spec 14522 16582 14523
spec 16616 57 16617
spec 16605 7826 16618
spec 16595 0 16619
mp 905 16620 1023
+ 6682 16581
= 16622 7825
+ 6692 16587
= 16624 7839
+ 54 16587
+ 7351 16626
= 16627 7892
imp 16625 16628
imp 1028 16629
+ 6703 16596
= 16631 8
+ 54 16596
+ 7359 16633
= 16634 948
imp 16632 16635
imp 1028 16636
all 16637
+ 2487 16606
= 16639 8
+ 54 16606
+ 8317 16641
= 16642 372
imp 16640 16643
imp 1046 16644
all 16645
all 16646
spec 8970 16581 8971
spec 16647 57 16648
spec 16638 7825 16649
spec 16630 8 16650
mp 1028 16651 1095
+ 6564 7824
= 16653 7824
+ 6574 7838
= 16655 7838
+ 6737 11373
= 16657 7931
imp 16656 16658
imp 1028 16659
+ 6585 8635
= 16661 8
+ 6744 11903
= 16663 948
imp 16662 16664
imp 1028 16665
all 16666
+ 894 879
= 16668 8
+ 54 879
+ 8348 16670
= 16671 372
imp 16669 16672
imp 1046 16673
all 16674
all 16675
spec 9005 7824 9006
spec 16676 57 16677
spec 16667 7824 16678
spec 16660 20 16679
mp 1028 16680 1095
+ 1278 1277
= 16682 1277
imp 905 16683
imp 905 16684
= 16682 948
imp 7969 16686
imp 905 16687
all 16688
= 16682 372
imp 7969 16690
imp 953 16691
all 16692
all 16693
spec 4731 57 4732
spec 16694 57 16695
spec 16689 57 16696
spec 16685 113 16697
mp 905 16698 1023
mp 905 16699 1023
mp 16654 16681 16700
mp 16623 16652 16701
mp 16586 16621 16702
= 16568 16583
= 16499 0
= 16525 9020
imp 16705 16706
imp 9019 16707
= 16506 0
= 16538 11
imp 16709 16710
imp 9024 16711
all 16712
spec 9035 16568 9036
spec 16713 8256 16714
spec 16708 16583 16715
mp 8376 16716 8614
+ 57 16178
+ 57 16184
= 16719 0
+ 8254 7830
+ 6769 7011
= 16722 16582
+ 8260 7835
= 16724 16588
+ 8264 7842
= 16726 16591
imp 16725 16727
imp 905 16728
+ 8270 7849
= 16730 8
+ 8274 7853
= 16732 948
imp 16731 16733
imp 905 16734
all 16735
+ 2482 1653
= 16737 8
+ 8283 7863
= 16739 372
imp 16738 16740
imp 953 16741
all 16742
all 16743
spec 9866 7011 9867
spec 16744 57 16745
spec 16736 16582 16746
spec 16729 0 16747
mp 905 16748 1023
+ 6681 6873
= 16750 16581
+ 6691 6882
= 16752 16587
+ 6695 6885
= 16754 16626
imp 16753 16755
imp 1358 16756
+ 6702 6892
= 16758 8
+ 6706 6895
= 16760 1388
imp 16759 16761
imp 1358 16762
all 16763
+ 2481 1652
= 16765 8
+ 6716 6904
= 16767 372
imp 16766 16768
imp 1393 16769
all 16770
all 16771
spec 9801 6873 9802
spec 16772 1 16773
spec 16764 16581 16774
spec 16757 8 16775
mp 1358 16776 1440
= 11526 11373
imp 8853 16778
imp 1358 16779
+ 6743 6937
= 16781 1388
imp 8860 16782
imp 1358 16783
all 16784
+ 6751 6946
= 16786 372
imp 8867 16787
imp 1393 16788
all 16789
all 16790
spec 9913 6872 9914
spec 16791 1 16792
spec 16785 7824 16793
spec 16780 20 16794
mp 1358 16795 1440
mp 8851 16796 8882
mp 16751 16777 16797
mp 16723 16749 16798
= 16719 8380
imp 16204 16800
imp 8379 16801
+ 57 16194
= 16803 11
imp 16337 16804
imp 2804 16805
all 16806
spec 2815 16178 2816
spec 16807 8254 16808
spec 16802 7830 16809
mp 8377 16810 8402
mp 16333 16811 16477
subst 16720 16721 16583 16799 16812
spec 353 16178 796
subst 16705 16718 16583 16813 16814
mp 16704 16717 16815
subst 16580 16584 7827 16703 16816
refl 16569
law 16818
subst 16579 16569 7827 16817 16819
= 16570 7827
= 16517 10120
= 16577 10122
imp 3835 16823
imp 16822 16824
= 16536 8
+ 16536 1
= 16827 11
imp 3835 16828
imp 16826 16829
all 16830
= 16555 8
+ 16555 20
= 16833 11
imp 281 16834
imp 16832 16835
all 16836
all 16837
spec 351 16570 796
spec 16838 1 16839
spec 16831 7827 16840
spec 16825 14853 16841
= 16517 0
+ 57 16523
+ 57 16516
= 16845 0
= 16523 10147
= 16516 0
= 16845 8380
imp 16848 16849
imp 8379 16850
= 16535 0
+ 57 16535
= 16853 11
imp 16852 16854
imp 2804 16855
all 16856
spec 2815 16523 2816
spec 16857 8254 16858
spec 16851 10147 16859
mp 8377 16860 8402
= 16516 7993
imp 7461 16862
imp 7991 16863
= 16535 11
imp 8384 16865
imp 7997 16866
all 16867
spec 8008 6253 8009
spec 16868 7830 16869
spec 16864 8256 16870
mp 7989 16871 8249
mp 8376 16872 8614
subst 16848 14921 10147 14991 16873
mp 16847 16861 16874
subst 16846 10148 7827 10172 16875
spec 353 16523 796
subst 16843 16844 7827 16876 16877
mp 16821 16842 16878
mp 14879 16879 15056
subst 16578 14854 7827 14878 16880
subst 16578 7827 16569 16820 16881
mp 16575 16576 16882
intro 16883
mp 16534 16573 16884
= 16543 15132
imp 16886 95
all 16887
imp 16888 95
imp 16511 16889
imp 15131 16890
spec 15150 16568 15166
spec 16891 6253 16892
mp 15126 16893 15181
mp 16504 16894 796
mp 16530 16885 16895
mp 16522 16524 16896
intro 16897
mp 16505 16515 16898
mp 16188 16498 16899
intro 16900
gen 16901
gen 16902
gen 16903
gen 16904
spec 16183 548 16905
spec 16177 237 16906
spec 16171 128 16907
spec 16166 8 16908
mp 571 16909 796
mp 16161 16162 16910
intro 16911
mp 14265 16158 16912
intro 16913
intro 16914
mp 14269 15206 16915
intro 16916
mp 14272 14274 16917
intro 16918
imp 12444 12435
imp 12463 12454
all 16921
spec 219 570 796
spec 16922 548 16923
spec 16920 8 16924
mp 12434 16925 796
mp 568 16926 796
mp 571 16919 16927
intro 16928
intro 16929
mp 599 14254 16930
intro 16931
mp 590 796 796
intro 16933
intro 16934
mp 12399 796 16935
intro 16936
dne 16937
mp 590 16932 16938
intro 16939
mp 585 796 796
intro 16941
intro 16942
mp 12399 796 16943
intro 16944
dne 16945
mp 585 16940 16946
intro 16947
mp 578 796 796
intro 16949
intro 16950
mp 12433 796 16951
intro 16952
dne 16953
mp 578 16948 16954
intro 16955
mp 572 796 796
intro 16957
intro 16958
mp 12433 796 16959
intro 16960
dne 16961
mp 572 16956 16962
intro 16963
mp 563 796 796
intro 16965
intro 16966
mp 12507 796 16967
intro 16968
dne 16969
mp 563 16964 16970
intro 16971
mp 556 796 796
intro 16973
intro 16974
mp 12507 796 16975
intro 16976
dne 16977
mp 556 16972 16978
intro 16979
mp 12069 796 796
intro 16981
intro 16982
mp 12071 796 16983
intro 16984
dne 16985
mp 546 16986 796
mp 263 796 796
intro 16988
intro 16989
mp 12067 16987 16990
intro 16991
dne 16992
intro 16993
mp 547 16980 16994
intro 16995
mp 12248 796 796
intro 16997
intro 16998
mp 12250 796 16999
intro 17000
dne 17001
mp 537 17002 796
mp 541 796 796
intro 17004
intro 17005
mp 12246 17003 17006
intro 17007
dne 17008
intro 17009
mp 542 16996 17010
intro 17011
intro 17012
intro 17013
intro 17014
intro 17015
intro 17016
intro 17017
intro 17018
intro 17019
gen 17020
gen 17021
gen 17022
gen 17023
gen 17024
gen 17025
gen 17026
gen 17027
intro 17028
imp 452 5361
+ 76 1
= 17031 1
imp 17032 95
all 17033
imp 17034 95
imp 17035 95
imp 479 17036
imp 17037 95
imp 479 17038
imp 17039 95
imp 17030 17040
imp 17041 95
imp 12074 452
= 221 128
imp 17044 95
all 17045
imp 17046 95
= 161 128
imp 17048 95
all 17049
imp 17050 95
+ 395 20
= 17052 1
imp 17053 95
all 17054
imp 17055 95
imp 17056 95
imp 17051 17057
imp 17058 95
imp 17047 17059
imp 17060 95
imp 17043 17061
imp 17062 95
imp 12074 183
+ 395 8
= 17065 1
imp 17066 95
all 17067
imp 17068 95
imp 17069 95
imp 457 17070
imp 17071 95
imp 17047 17072
imp 17073 95
imp 17064 17074
imp 17075 95
imp 17076 105
imp 17063 17077
all 17078
spec 12183 8 12184
spec 17079 0 17080
spec 12181 1 17081
mp 529 17082 796
mp 17030 796 12189
mp 479 796 796
* 8 1
+ 17086 1
= 17087 1
spec 17033 1 796
* 20 1
+ 17090 1
= 17091 0
= 17091 2
mul0 8
law 17094
refl 17087
law 17096
subst 17093 17086 1 17095 17097
subst 17092 1357 1 2930 17098
mp 17088 17089 17099
intro 17100
mp 17035 17085 17101
intro 17102
intro 17103
mp 17039 17084 17104
intro 17105
mp 17042 17083 17106
intro 17107
gen 17108
gen 17109
mp 532 17029 17110
intro 17111
+ 149 0
= 17113 128
imp 17114 95
imp 457 17115
imp 17116 95
imp 17117 95
all 17118
imp 17119 95
imp 299 17120
imp 17121 95
imp 12168 17122
imp 17123 95
imp 17124 95
all 17125
= 438 237
imp 17127 95
imp 322 17128
imp 17129 95
imp 17130 95
all 17131
imp 17132 95
imp 479 17133
imp 17134 95
imp 475 17135
imp 17136 95
imp 17137 95
all 17138
imp 17139 95
spec 487 20 796
spec 17140 8 17141
= 28 128
imp 17143 95
all 17144
imp 17145 95
+ 8 76
= 17147 113
spec 17144 76 796
+ 20 149
= 17150 0
= 148 237
imp 17152 95
imp 273 17153
imp 17154 95
imp 17155 95
all 17156
imp 17157 95
imp 17047 17158
imp 17159 95
imp 17043 17160
imp 17161 95
= 0 128
imp 12074 17163
= 17065 237
imp 17165 95
all 17166
imp 17167 95
imp 17168 95
imp 457 17169
imp 17170 95
imp 17047 17171
imp 17172 95
imp 17164 17173
imp 17174 95
imp 17175 17114
imp 17162 17176
imp 562 452
* 237 20
+ 17179 0
= 17180 362
imp 17181 95
imp 12099 17182
imp 17183 95
imp 17184 95
all 17185
imp 17186 95
imp 546 17187
imp 17188 95
imp 17178 17189
imp 17190 95
= 0 237
imp 562 17192
= 12543 362
imp 17194 95
all 17195
imp 17196 95
imp 17197 95
imp 273 17198
imp 17199 95
imp 546 17200
imp 17201 95
imp 17193 17202
imp 17203 95
imp 17204 276
imp 17191 17205
all 17206
= 458 548
imp 17208 95
imp 457 17209
imp 17210 95
imp 17211 95
all 17212
imp 17213 95
imp 299 17214
imp 17215 95
imp 453 17216
imp 17217 95
= 0 362
imp 293 17219
= 323 548
imp 17221 95
all 17222
imp 17223 95
imp 17224 95
imp 322 17225
imp 17226 95
imp 299 17227
imp 17228 95
imp 17220 17229
imp 17230 95
= 438 362
imp 17231 17232
imp 17218 17233
all 17234
all 17235
spec 500 113 796
spec 17236 20 17237
spec 17207 0 17238
spec 17177 8 17239
mp 17124 17240 796
mp 316 17241 796
+ 14085 8
+ 149 20
= 0 17244
= 17244 45
* 0 113
= 304 17247
spec 72 20 796
spec 17248 0 17249
refl 372
law 17251
subst 17246 76 14085 17250 17252
subst 17245 372 17243 17253 17252
+ 8 14085
= 28 45
spec 18 8 796
spec 17256 14085 17257
= 17150 28
refl 17147
law 17260
subst 17259 76 14085 17250 17261
subst 17151 17255 17243 17258 17262
subst 17151 17243 372 17254 17263
subst 17151 372 113 17242 17264
mp 17148 17149 17265
intro 17266
mp 17146 796 17267
intro 17268
gen 17269
mp 17126 17142 17270
intro 17271
dne 17272
intro 17273
gen 17274
gen 17275
gen 17276
mp 518 17112 17277
intro 17278
imp 293 95
imp 12074 293
+ 264 0
= 17282 237
imp 17283 95
imp 273 17284
imp 17285 95
imp 17286 95
all 17287
imp 17288 95
imp 17047 17289
imp 17290 95
imp 17281 17291
imp 17292 95
imp 17175 462
imp 17293 17294
imp 17047 17295
imp 17204 279
imp 17191 17297
imp 546 17298
all 17299
imp 17232 95
imp 322 17301
imp 17302 95
imp 17231 17303
imp 17218 17304
imp 299 17305
all 17306
all 17307
spec 494 113 796
spec 17308 20 17309
spec 17300 8 17310
spec 17296 0 17311
= 1 20
imp 17313 95
= 5 113
imp 17315 95
all 17316
imp 17317 95
imp 3835 95
imp 17319 225
imp 103 17320
spec 202 1 796
spec 17321 20 17322
spec 103 20 796
mp 17318 17323 17324
subst 183 1 20 796 5367
mp 293 796 17326
intro 17327
mp 17314 17325 17328
mp 299 17312 17329
mp 469 17330 796
mp 334 17331 796
mp 439 796 796
intro 17333
intro 17334
mp 441 17332 17335
intro 17336
dne 17337
mp 439 796 17338
intro 17339
+ 383 8
= 17341 0
mp 318 796 796
intro 17343
intro 17344
mp 333 796 17345
intro 17346
dne 17347
mp 293 17348 796
spec 6 0 796
= 17341 16
= 383 0
= 383 14085
refl 75
law 17354
subst 17353 20 1 796 17355
subst 17352 889 1 2986 17356
refl 438
law 17358
subst 17351 75 1 17357 17359
subst 17342 5 0 17350 17360
subst 17342 0 113 17349 17361
mp 439 796 17362
intro 17363
mp 17280 17340 17364
intro 17365
dne 17366
intro 17367
intro 17368
gen 17369
gen 17370
gen 17371
gen 17372
mp 501 17279 17373
intro 17374
mp 466 796 796
intro 17376
intro 17377
mp 468 796 17378
intro 17379
dne 17380
mp 299 17381 796
= 17341 128
imp 17383 95
imp 17051 17384
imp 17385 95
= 17052 237
imp 17387 95
all 17388
imp 17389 95
imp 17390 95
imp 17051 17391
imp 17392 95
imp 263 17388
imp 17394 95
+ 391 0
= 17396 362
imp 17397 95
imp 12099 17398
imp 17399 95
= 8 20
imp 17401 95
imp 2288 17402
= 161 237
imp 17404 95
all 17405
imp 17406 95
+ 264 8
= 17408 237
imp 17409 95
imp 17407 17410
imp 17411 95
= 259 362
imp 17413 95
all 17414
imp 17415 95
+ 391 20
= 17417 362
imp 17418 95
imp 17416 17419
imp 17420 95
* 237 8
+ 17422 0
= 17423 362
imp 17424 95
imp 12099 17425
imp 17426 95
imp 7017 282
imp 17428 95
imp 17427 17429
imp 17421 17430
= 236 548
imp 17432 95
all 17433
imp 17434 95
* 362 237
+ 17436 113
= 17437 548
imp 17438 95
imp 17435 17439
imp 17440 95
* 362 8
+ 17442 0
= 17443 548
imp 17444 95
imp 12141 17445
imp 17446 95
imp 2288 95
imp 667 17448
imp 17449 95
imp 17447 17450
imp 17441 17451
all 17452
= 259 533
imp 17454 95
all 17455
imp 17456 95
* 548 362
+ 17458 20
= 17459 533
imp 17460 95
imp 17457 17461
imp 17462 95
= 10 533
imp 17464 95
all 17465
imp 17466 95
* 548 8
+ 17468 0
= 17469 533
imp 17470 95
imp 17467 17471
imp 17472 95
imp 3599 282
imp 17474 95
imp 17473 17475
imp 17463 17476
all 17477
all 17478
= 259 660
imp 17480 95
all 17481
imp 17482 95
* 533 113
+ 17484 20
= 17485 660
imp 17486 95
imp 17483 17487
imp 17488 95
* 533 8
+ 17490 0
= 17491 660
imp 17492 95
imp 11273 17493
imp 17494 95
imp 17495 284
imp 17489 17496
all 17497
all 17498
all 17499
= 265 685
imp 17501 95
imp 263 17502
imp 17503 95
= 275 685
imp 17505 95
imp 273 17506
imp 17507 95
imp 17508 284
imp 17504 17509
all 17510
all 17511
all 17512
all 17513
spec 291 237 796
spec 17514 128 17515
spec 17500 113 17516
spec 17479 8 17517
spec 17453 0 17518
spec 17431 20 17519
mp 17412 17520 796
mp 17395 17521 796
mp 17401 796 796
intro 17523
intro 17524
mp 17403 17522 17525
intro 17526
dne 17527
subst 17400 8 20 17528 796
intro 17529
mp 17387 16988 796
intro 17531
mp 17395 17530 17532
mp 269 796 17533
intro 17534
gen 17535
mp 17389 796 17536
intro 17537
dne 17538
intro 17539
mp 17390 796 796
intro 17541
intro 17542
mp 17392 796 17543
intro 17544
dne 17545
mp 17390 17540 17546
intro 17547
mp 17051 796 796
intro 17549
intro 17550
mp 17392 796 17551
intro 17552
dne 17553
mp 17051 17548 17554
intro 17555
= 8 128
imp 12074 17557
imp 17047 17393
imp 17559 95
imp 17558 17560
mp 17559 796 796
intro 17562
intro 17563
mp 17561 796 17564
intro 17565
dne 17566
mp 17047 17567 796
mp 17393 17556 17568
intro 17569
mp 459 796 796
intro 17571
intro 17572
mp 461 796 17573
intro 17574
dne 17575
mp 459 17570 17576
intro 17577
mp 457 796 796
intro 17579
intro 17580
mp 461 796 17581
intro 17582
dne 17583
mp 457 17578 17584
intro 17585
mp 462 17586 796
mp 17386 796 17587
intro 17588
gen 17589
mp 464 17382 17590
intro 17591
dne 17592
intro 17593
intro 17594
intro 17595
gen 17596
gen 17597
gen 17598
gen 17599
mp 495 17375 17600
intro 17601
= 438 128
imp 17603 95
imp 322 17604
imp 17605 95
imp 17606 95
all 17607
imp 17608 95
imp 17609 95
all 17610
imp 17611 95
imp 225 17612
spec 450 8 796
spec 17613 0 17614
spec 17321 0 17322
spec 103 0 796
mp 103 17616 17617
subst 183 1 0 796 5367
mp 183 796 17619
intro 17620
mp 17319 17618 17621
mp 225 17615 17622
imp 17126 95
imp 279 95
all 17625
imp 17626 95
imp 17047 17627
imp 17628 95
imp 17064 17629
imp 17630 95
imp 17631 95
all 17632
imp 17633 95
spec 17632 8 796
imp 462 17293
imp 279 17191
all 17637
imp 17303 17218
all 17639
all 17640
spec 473 113 796
spec 17641 20 17642
spec 17638 8 17643
spec 17636 0 17644
mp 442 17645 796
mp 469 17635 17646
intro 17647
mp 17634 796 17648
intro 17649
gen 17650
mp 444 796 17651
intro 17652
dne 17653
mp 17624 796 17654
intro 17655
gen 17656
mp 447 17623 17657
intro 17658
dne 17659
mp 486 796 17660
intro 17661
imp 183 5361
+ 17086 0
= 17664 20
imp 17665 95
imp 231 17666
imp 17667 95
imp 17668 95
all 17669
imp 17670 95
imp 225 17671
imp 17672 95
imp 17663 17673
imp 17674 95
spec 484 1 796
mp 17663 796 12189
imp 225 17319
spec 181 1 796
spec 17678 0 17679
mp 225 17680 796
= 0 8
refl 0
law 17683
subst 17682 0 1 796 17684
mp 3835 17681 17685
intro 17686
dne 17687
intro 17688
mp 17672 17677 17689
intro 17690
mp 17675 17676 17691
intro 17692
mp 486 796 17693
intro 17694
mp 184 17662 17695
intro 17696
dne 17697
gen 17698
gen 17699
mp 488 17602 17700
intro 17701
spec 17678 20 17679
spec 9161 20 9166
imp 103 418
spec 167 1 796
spec 17705 0 17706
mp 103 17707 17617
mp 418 17704 17708
mp 322 796 796
intro 17710
intro 17711
mp 441 796 17712
intro 17713
dne 17714
mp 322 17709 17715
mp 299 17703 17716
subst 317 20 1 796 6190
mp 17313 17717 17718
intro 17719
dne 17720
intro 17721
mp 453 796 17722
spec 463 0 796
mp 442 17724 796
intro 17725
intro 17726
mp 466 17723 17727
intro 17728
intro 17729
gen 17730
gen 17731
gen 17732
gen 17733
mp 474 17702 17734
intro 17735
spec 226 0 796
mp 225 17737 796
imp 17120 95
all 17739
imp 17740 95
imp 17133 95
all 17742
imp 17743 95
refl 8
law 17745
subst 502 8 185 796 17746
= 10 160
imp 17748 95
all 17749
imp 17750 95
* 160 0
+ 17752 8
= 17753 128
imp 17754 95
all 17755
imp 17756 95
imp 17757 95
imp 17751 17758
imp 17759 95
imp 17760 95
all 17761
spec 436 0 796
spec 435 20 17763
= 10 235
imp 17765 95
all 17766
imp 17767 95
* 258 8
+ 17769 0
= 17770 237
imp 17771 95
imp 17768 17772
imp 17773 95
imp 17774 95
all 17775
imp 17776 95
imp 17777 95
all 17778
imp 17779 95
= 10 238
imp 17781 95
all 17782
imp 17783 95
+ 243 0
= 17785 362
imp 17786 95
imp 17784 17787
imp 17788 95
imp 17789 95
all 17790
imp 17791 95
imp 17792 95
all 17793
imp 17794 95
spec 17793 0 796
= 161 258
imp 17797 95
all 17798
imp 17799 95
imp 17800 17755
imp 17801 95
spec 17775 8 796
mp 17800 796 796
mp 17754 17804 796
intro 17805
mp 17802 17803 17806
intro 17807
mp 17777 17796 17808
intro 17809
mp 17795 796 17810
intro 17811
gen 17812
mp 17756 796 17813
intro 17814
dne 17815
intro 17816
mp 17757 796 796
intro 17818
intro 17819
mp 17759 796 17820
intro 17821
dne 17822
mp 17757 17817 17823
intro 17824
mp 17751 796 796
intro 17826
intro 17827
mp 17759 796 17828
intro 17829
dne 17830
mp 17751 17825 17831
intro 17832
mp 17760 17833 796
mp 17780 796 17834
intro 17835
gen 17836
mp 17762 17764 17837
intro 17838
dne 17839
subst 17744 185 8 17747 17840
mp 17741 796 17841
intro 17842
gen 17843
mp 188 17738 17844
intro 17845
dne 17846
intro 17847
gen 17848
gen 17849
mp 451 17736 17850
intro 17851
= 425 160
imp 17853 95
all 17854
imp 17855 95
imp 17856 95
imp 423 17857
imp 17858 95
imp 17859 95
all 17860
imp 17861 95
imp 435 17862
all 17863
= 17753 1
imp 17865 95
all 17866
imp 17867 95
imp 17868 95
imp 17751 17869
imp 17870 95
imp 17871 95
all 17872
imp 17873 95
ind 435
+ 64 1
= 17876 1
imp 17877 95
all 17878
imp 17879 95
imp 17880 95
imp 418 17881
imp 17882 95
spec 17872 1 796
spec 418 0 796
mp 418 796 17885
* 185 1
+ 17887 1
= 17888 1
spec 17878 1 796
* 9 1
+ 17891 1
= 17892 0
mul0 185
law 17894
add0 17887
law 17896
subst 17893 17887 1 17895 17897
mp 17889 17890 17898
intro 17899
mp 17880 17886 17900
intro 17901
mp 17883 17884 17902
intro 17903
mp 17874 17875 17904
+ 246 8
= 17906 258
imp 17907 95
all 17908
imp 17909 95
imp 17910 95
imp 17768 17911
imp 17912 95
imp 17913 95
all 17914
imp 17915 95
mp 429 796 796
intro 17917
intro 17918
mp 431 796 17919
intro 17920
dne 17921
* 238 0
+ 17923 8
= 17924 235
imp 17925 95
all 17926
imp 17927 95
imp 17928 95
imp 17784 17929
imp 17930 95
imp 17931 95
all 17932
imp 17933 95
= 9 258
imp 17935 95
s 160
+ 17937 0
= 17938 235
imp 17939 95
all 17940
imp 17941 95
+ 246 160
= 17943 258
imp 17944 95
all 17945
imp 17946 95
imp 17947 95
imp 17942 17948
imp 17949 95
spec 17932 9 796
= 161 235
imp 17952 95
all 17953
imp 17954 95
imp 6671 95
s 258
+ 17957 0
= 17958 8
imp 17959 95
all 17960
imp 17961 95
imp 17956 17962
imp 11280 17963
spec 202 9 796
spec 17964 258 17965
mp 17955 17966 796
mp 17936 17967 796
mp 17942 796 17968
+ 424 9
= 17970 160
spec 17945 0 796
+ 243 160
= 17973 0
s 425
+ 243 20
s 17976
= 17977 185
refl 17975
law 17979
subst 17978 425 20 796 17980
addS 424 8
law 17982
subst 17974 17975 160 17981 17983
mp 17971 17972 17984
intro 17985
mp 17947 17969 17986
intro 17987
mp 17950 17951 17988
intro 17989
mp 17934 796 17990
intro 17991
= 221 235
imp 17993 95
all 17994
imp 17995 95
+ 246 1
= 17997 258
imp 17998 95
all 17999
imp 18000 95
imp 18001 95
imp 17996 18002
imp 18003 95
spec 17932 1 796
spec 418 113 796
mp 17996 796 18006
* 258 185
+ 18008 1
= 18009 160
spec 17999 185 796
* 235 9
+ 18012 1
= 18013 0
+ 424 258
+ 243 235
= 18016 0
+ 70 0
+ 70 160
= 18018 18019
= 0 235
= 0 160
refl 9
law 18023
subst 18022 9 258 796 18024
refl 258
law 18026
subst 18021 258 9 18025 18027
+ 64 9
refl 18029
law 18030
subst 18020 9 258 18028 18031
subst 18017 17970 160 17984 18032
mulS 258 0
law 18034
add0 18008
law 18036
subst 18014 18008 18015 18035 18037
subst 18014 18015 160 18033 18038
mp 18010 18011 18039
intro 18040
mp 18001 18007 18041
intro 18042
mp 18004 18005 18043
intro 18044
mp 17934 796 18045
intro 18046
mp 17936 17992 18047
intro 18048
dne 18049
mp 17934 796 18050
intro 18051
gen 18052
mp 428 17922 18053
intro 18054
dne 18055
intro 18056
mp 423 796 796
intro 18058
intro 18059
mp 431 796 18060
intro 18061
dne 18062
mp 423 18057 18063
mp 17916 796 18064
intro 18065
gen 18066
mp 434 796 18067
intro 18068
dne 18069
intro 18070
gen 18071
mp 17864 17905 18072
gen 18073
mp 437 17852 18074
intro 18075
gen 17708
mp 419 18076 18077
intro 18078
imp 118 95
= 16 20
spec 408 8 796
mp 212 796 796
intro 18083
intro 18084
mp 215 796 18085
intro 18086
dne 18087
= 11 128
imp 18089 95
all 18090
imp 18091 95
imp 15246 18092
spec 198 20 796
spec 18093 8 18094
mp 18080 18095 796
mp 211 18088 18096
spec 18 0 796
spec 17 8 18098
subst 7455 11 20 18097 18099
mp 18081 18082 18100
intro 18101
mp 410 796 18102
intro 18103
mp 213 796 796
intro 18105
intro 18106
mp 215 796 18107
intro 18108
dne 18109
mp 118 18110 796
subst 17682 0 1 18111 17684
subst 18092 1 0 18112 17324
mp 410 796 18113
intro 18114
mp 18080 18104 18115
intro 18116
dne 18117
intro 18118
gen 18119
gen 18120
gen 18121
mp 414 18079 18122
intro 18123
+ 17422 128
* 362 18125
= 18126 0
* 391 0
+ 18128 393
* 17436 8
* 362 128
+ 18130 18131
= 18132 0
+ 76 393
+ 149 18131
= 18135 17113
refl 18134
law 18137
subst 18136 393 8 796 18138
+ 70 18131
= 18132 18140
refl 18129
law 18142
subst 18141 391 20 796 18143
subst 18133 18134 372 18139 18144
* 128 237
* 0 18146
* 113 237
+ 18147 18148
= 0 18132
+ 18147 393
* 237 362
* 8 18152
+ 18153 18131
+ 18153 0
= 18154 18155
* 0 362
= 367 18157
spec 72 237 796
spec 18158 113 18159
refl 18151
law 18161
subst 18156 393 18148 18160 18162
+ 0 18131
= 18132 18164
= 18130 0
* 18146 0
* 18152 8
= 18168 0
* 0 237
* 128 18170
* 8 362
* 237 18172
= 18173 0
* 16470 237
* 8 237
* 18176 0
* 8 369
= 18177 18178
spec 92 0 796
spec 91 128 18180
spec 18179 237 18181
* 395 237
* 17422 362
= 18184 18157
= 369 18170
spec 72 128 796
spec 18186 0 18187
refl 18183
law 18189
subst 18185 395 16470 18188 18190
= 0 18184
* 17422 0
* 237 65
= 18193 18194
* 17442 0
* 362 65
= 18196 18197
all 18198
spec 92 128 796
spec 18199 0 18200
spec 18195 237 18201
subst 18192 18183 18171 18202 18190
subst 18174 18183 18175 18191 18203
subst 18174 18175 18147 18182 18204
* 128 369
* 237 17442
= 18207 369
spec 18158 0 18159
refl 18206
law 18210
subst 18208 369 18170 18209 18211
* 18152 0
* 237 367
= 18213 18214
spec 18199 237 18200
spec 18215 0 18216
subst 18169 18206 18171 18212 18217
subst 18169 18171 18147 18205 18218
= 18130 70
spec 18158 128 18159
refl 18128
law 18222
subst 18220 391 18146 18221 18223
subst 18166 18167 18147 18219 18224
subst 18165 18128 18147 18225 18143
subst 18133 18151 18149 18163 18226
subst 18150 18129 18149 18227 18143
+ 16470 113
* 237 18229
+ 18176 128
* 362 18231
= 18232 0
* 237 16470
+ 18234 393
* 362 18176
+ 18236 18131
= 18237 0
= 18237 18164
= 18236 0
* 0 391
* 8 17436
= 18242 65
refl 18241
law 18244
subst 18243 391 18146 18221 18245
* 18170 128
* 18172 0
* 8 367
= 18248 18249
spec 91 237 18180
spec 18250 128 18251
* 369 128
* 17442 237
= 18254 18170
refl 18253
law 18256
subst 18255 369 18170 18209 18257
= 0 18254
* 17468 0
* 548 65
= 18260 18261
all 18262
spec 92 237 796
spec 18263 0 18264
spec 18198 128 18265
subst 18259 18253 18234 18266 18257
subst 18240 18253 18247 18258 18267
subst 18240 18247 18241 18252 18268
subst 18240 18241 18147 18246 18269
refl 18235
law 18271
subst 18239 18234 18147 18270 18272
subst 18238 18151 18149 18163 18273
+ 18176 0
* 362 18275
+ 18236 367
= 18276 18277
* 548 11
+ 17468 12124
= 18279 18280
all 18281
spec 80 237 796
spec 18282 16470 18283
spec 18278 113 18284
subst 18233 18235 18149 18274 18285
= 18126 367
+ 0 128
= 18125 18288
refl 396
law 18290
subst 18289 395 16470 18188 18291
refl 397
law 18293
subst 18287 396 18229 18292 18294
subst 18127 18230 18149 18286 18295
subst 18127 18149 18129 18228 18296
subst 18127 18129 372 18145 18297
intro 18298
intro 18299
gen 18300
gen 18301
gen 18302
gen 18303
gen 18304
gen 18305
mp 406 18124 18306
intro 18307
= 264 0
* 8 20
* 20 113
= 18311 76
refl 18310
law 18313
subst 18312 20 0 796 18314
= 264 17247
refl 383
law 18317
subst 18316 113 8 796 18318
subst 18309 18310 65 18315 18319
intro 18320
intro 18321
gen 18322
gen 18323
gen 18324
gen 18325
mp 390 18308 18326
intro 18327
+ 17468 237
+ 17442 128
+ 18329 18330
= 18331 0
* 363 0
+ 18333 365
+ 548 362
* 18335 8
+ 18336 12853
= 18337 0
+ 76 365
+ 149 12853
= 18340 17113
refl 18339
law 18342
subst 18341 365 8 796 18343
+ 70 12853
= 18337 18345
refl 18334
law 18347
subst 18346 363 20 796 18348
subst 18338 18339 372 18344 18349
+ 18157 734
+ 18170 18351
= 0 18337
+ 18170 18157
+ 18354 734
* 8 548
+ 18172 18356
+ 18357 0
+ 18356 0
+ 18172 18359
= 18358 18360
* 20 548
+ 18362 8
+ 18363 0
+ 18362 11
= 18364 18365
all 18366
spec 26 18170 796
spec 18367 18157 18368
spec 18361 734 18369
+ 18354 365
+ 18357 12853
= 18372 18358
+ 0 237
= 579 18374
spec 18 128 796
spec 18375 113 18376
refl 18371
law 18378
subst 18373 365 734 18377 18379
+ 0 12853
= 18337 18381
= 18336 0
* 564 0
* 675 8
= 18385 0
+ 369 367
+ 17442 17468
= 18388 0
+ 18170 367
+ 18172 17468
+ 18172 0
= 18391 18392
* 0 548
= 12124 18394
spec 72 362 796
spec 18395 0 18396
refl 18390
law 18398
subst 18393 367 18157 18397 18399
+ 0 17468
= 18388 18401
refl 18387
law 18403
subst 18402 369 18170 18209 18404
subst 18389 18390 18354 18400 18405
* 675 0
+ 367 12124
= 18407 18408
* 569 0
+ 12124 65
= 18410 18411
all 18412
spec 86 237 796
spec 18413 362 18414
spec 18409 0 18415
subst 18386 18387 18354 18406 18416
= 18336 70
+ 0 548
= 549 18419
spec 18 362 796
spec 18420 237 18421
refl 18333
law 18423
subst 18418 363 564 18422 18424
subst 18383 18384 18354 18417 18425
subst 18382 18333 18354 18426 18348
subst 18338 18371 18355 18380 18427
subst 18338 18355 18352 18370 18428
subst 18353 18334 18352 18429 18348
+ 18157 128
+ 18170 113
+ 18431 18432
+ 18356 237
+ 18172 128
+ 18434 18435
= 18436 0
+ 18170 734
+ 18157 18438
+ 18356 18392
= 18440 18360
* 20 533
+ 18442 11
+ 18442 0
+ 8 18444
= 18443 18445
all 18446
spec 37 18157 796
spec 18447 18170 18448
spec 18441 734 18449
+ 128 18432
+ 18157 18451
+ 237 18435
+ 18356 18453
= 18454 18359
= 18453 0
+ 18170 365
+ 18172 12853
= 18458 18392
refl 18457
law 18460
subst 18459 365 734 18377 18461
+ 237 18392
+ 18172 579
= 18463 18464
+ 362 11
+ 8 767
= 18466 18467
all 18468
spec 37 128 796
spec 18469 18170 18470
spec 18465 113 18471
subst 18456 18457 18438 18462 18472
refl 18452
law 18474
subst 18455 18451 18438 18473 18475
+ 18434 0
+ 18356 579
= 18477 18478
+ 18442 8
+ 18480 0
= 18481 18443
all 18482
spec 26 18157 796
spec 18483 128 18484
spec 18479 18432 18485
subst 18437 18452 18439 18476 18486
subst 18437 18439 18352 18450 18487
+ 18431 370
+ 18434 18330
= 18490 18477
= 18330 18288
refl 370
law 18493
subst 18492 369 18170 18209 18494
refl 18489
law 18496
subst 18491 370 18432 18495 18497
+ 0 18330
= 18331 18499
= 18329 18374
refl 368
law 18502
subst 18501 367 18157 18397 18503
refl 371
law 18505
subst 18500 368 18431 18504 18506
subst 18332 18489 18433 18498 18507
subst 18332 18433 18352 18488 18508
subst 18332 18352 18334 18430 18509
subst 18332 18334 372 18350 18510
intro 18511
intro 18512
gen 18513
gen 18514
gen 18515
gen 18516
gen 18517
gen 18518
gen 18519
mp 382 18328 18520
intro 18521
+ 890 8
= 0 18523
= 18523 0
= 18523 16
refl 356
law 18527
subst 18526 355 1 2975 18528
subst 18525 5 0 17350 18529
subst 18524 356 0 18530 18528
subst 281 0 356 18531 796
intro 18532
gen 18533
gen 18534
gen 18535
mp 361 18522 18536
intro 18537
+ 0 57
spec 17 57 18098
+ 8 57
= 0 18541
= 18541 0
s 2
= 11837 185
refl 18544
law 18546
subst 18545 2 0 3760 18547
addS 0 1
law 18549
subst 18543 18544 185 18548 18550
refl 18539
law 18552
subst 18542 18539 185 18551 18553
subst 9173 18539 221 18540 18554
gen 18555
mp 354 18538 18556
intro 18557
= 365 0
= 6314 28
refl 6253
law 18561
subst 18560 20 0 796 18562
+ 0 113
= 365 18564
refl 345
law 18566
subst 18565 113 8 796 18567
subst 18559 6253 11 18563 18568
intro 18569
intro 18570
gen 18571
gen 18572
gen 18573
gen 18574
mp 352 18558 18575
intro 18576
imp 196 95
spec 232 8 10557
mp 18578 18579 796
mp 178 796 18580
intro 18581
dne 18582
intro 18583
gen 18584
gen 18585
mp 344 18577 18586
intro 18587
imp 7653 307
imp 18589 95
imp 634 95
imp 105 18591
+ 274 113
= 18593 237
imp 18594 95
imp 7663 18595
imp 18596 95
= 7673 362
imp 18598 95
all 18599
imp 18600 95
+ 17179 128
= 18602 362
imp 18603 95
imp 18601 18604
imp 18605 95
imp 40 654
imp 18607 95
imp 17427 18608
imp 18606 18609
= 746 548
imp 18611 95
all 18612
imp 18613 95
* 362 113
+ 18615 237
= 18616 548
imp 18617 95
imp 18614 18618
imp 18619 95
imp 280 678
imp 18621 95
imp 17447 18622
imp 18620 18623
all 18624
* 548 128
+ 18626 20
= 18627 533
imp 18628 95
imp 17457 18629
imp 18630 95
imp 17473 17429
imp 18631 18632
all 18633
all 18634
spec 17500 8 17516
spec 18635 113 18636
spec 18625 0 18637
spec 18610 20 18638
mp 18597 18639 796
mp 17395 18640 796
mp 634 796 796
intro 18642
intro 18643
mp 18592 18641 18644
intro 18645
dne 18646
intro 18647
mp 17395 18648 17532
mp 634 796 18649
intro 18650
gen 18651
mp 17389 796 18652
intro 18653
dne 18654
intro 18655
mp 17390 18656 17546
intro 18657
mp 17051 18658 17554
intro 18659
= 1 113
imp 18661 95
= 5 128
imp 18663 95
all 18664
imp 18665 95
spec 17321 113 17322
spec 103 113 796
mp 18666 18667 18668
subst 183 1 113 796 5367
mp 12074 796 18670
intro 18671
mp 18662 18669 18672
mp 17047 17567 18673
mp 17393 18660 18674
intro 18675
mp 7653 796 796
mp 306 18677 796
intro 18678
mp 18590 18676 18679
mp 40 796 18680
intro 18681
gen 18682
mp 308 796 18683
intro 18684
dne 18685
intro 18686
mp 309 796 796
intro 18688
intro 18689
mp 311 796 18690
intro 18691
dne 18692
mp 309 18687 18693
intro 18694
mp 303 796 796
intro 18696
intro 18697
mp 311 796 18698
intro 18699
dne 18700
mp 303 18695 18701
intro 18702
mp 313 796 796
intro 18704
intro 18705
mp 315 796 18706
intro 18707
dne 18708
mp 299 18709 17329
mp 312 18703 18710
mp 105 796 18711
intro 18712
subst 17682 0 113 17349 17684
mp 295 796 796
intro 18715
intro 18716
mp 315 796 18717
intro 18718
dne 18719
mp 293 18720 796
subst 281 113 0 18714 18721
mp 105 796 18722
intro 18723
mp 17280 18713 18724
intro 18725
dne 18726
intro 18727
intro 18728
gen 18729
gen 18730
gen 18731
gen 18732
mp 340 18588 18733
intro 18734
= 237 185
imp 18736 95
all 18737
spec 226 128 796
= 221 258
imp 18740 95
all 18741
imp 18742 95
= 236 8
imp 18744 95
all 18745
imp 18746 95
imp 18747 225
imp 17996 18748
spec 9164 160 9165
spec 18749 128 18750
spec 17705 20 17706
mp 17318 18752 17324
mp 18743 18751 18753
mp 268 796 16990
intro 18755
dne 18756
mp 263 18754 18757
mp 546 18739 18758
= 128 20
imp 280 95
imp 18760 18761
imp 18762 95
= 236 9
imp 18764 95
all 18765
imp 18766 95
* 185 128
+ 18768 113
= 18769 362
imp 18770 95
imp 18767 18771
imp 18772 95
* 185 20
+ 18774 8
= 18775 362
imp 18776 95
imp 165 18777
imp 18778 95
= 114 237
imp 18780 95
all 18781
imp 18782 95
= 579 113
imp 18784 95
all 18785
imp 18786 95
= 767 8
imp 18788 95
all 18789
imp 18790 95
= 11 362
imp 18792 95
all 18793
imp 18794 95
imp 18795 677
imp 18791 18796
spec 206 128 796
spec 18797 20 18798
= 259 160
imp 18800 95
all 18801
imp 18802 95
* 9 113
+ 18804 20
= 18805 548
+ 64 128
= 18807 548
imp 18808 18092
imp 18806 18809
imp 18803 18810
= 236 258
imp 18812 95
all 18813
imp 18814 95
* 160 8
+ 18816 113
= 18817 533
+ 17752 237
= 18819 533
imp 18820 196
imp 18818 18821
imp 18815 18822
all 18823
= 7673 235
imp 18825 95
all 18826
imp 18827 95
+ 17769 128
= 18829 660
+ 424 20
= 18831 660
imp 18832 196
imp 18830 18833
imp 18828 18834
all 18835
all 18836
= 244 685
= 247 685
imp 18839 196
imp 18838 18840
imp 242 18841
all 18842
all 18843
all 18844
= 244 704
= 247 704
imp 18847 196
imp 18846 18848
imp 242 18849
all 18850
all 18851
all 18852
all 18853
spec 256 362 796
spec 18854 0 18855
spec 18845 8 18856
spec 18837 113 18857
spec 18824 20 18858
spec 18811 128 18859
mp 165 18860 796
mp 18776 18861 796
mp 18770 18862 796
mp 18787 18799 18863
= 7673 160
imp 18865 95
all 18866
imp 18867 95
* 9 237
+ 18869 128
= 18870 548
+ 64 20
= 18872 548
imp 18873 18795
imp 18871 18874
imp 18868 18875
= 746 258
imp 18877 95
all 18878
imp 18879 95
+ 18816 237
= 18881 533
+ 17752 113
= 18883 533
imp 18884 196
imp 18882 18885
imp 18880 18886
all 18887
= 636 235
imp 18889 95
all 18890
imp 18891 95
+ 17769 362
= 18893 660
imp 18894 18833
imp 18892 18895
all 18896
all 18897
spec 18845 113 18856
spec 18898 8 18899
spec 18888 128 18900
spec 18876 20 18901
mp 18767 18902 796
mp 18770 18903 796
mp 18776 18904 796
mp 18783 18864 18905
mp 18760 796 18906
+ 18768 8
= 18769 18908
= 18288 45
imp 18910 18760
= 18374 16
imp 18912 667
all 18913
spec 49 113 796
spec 18914 8 18915
spec 18911 18768 18916
= 18870 0
= 18805 18872
refl 128
law 18920
subst 17192 128 20 18906 18921
refl 18775
law 18923
subst 18919 20 128 18922 18924
= 0 18805
subst 18926 18775 362 796 18924
subst 2011 18775 18908 18925 18927
subst 18918 362 18908 18928 796
mp 18909 18917 18929
mp 280 18907 18930
intro 18931
intro 18932
mp 18776 796 796
intro 18934
intro 18935
mp 18778 796 18936
intro 18937
dne 18938
mp 18776 18933 18939
intro 18940
mp 165 796 796
intro 18942
intro 18943
mp 18778 796 18944
intro 18945
dne 18946
mp 165 18941 18947
intro 18948
+ 17247 20
= 18950 548
imp 18951 95
imp 11280 18952
imp 18953 95
subst 18954 237 185 796 796
mp 18779 18949 18955
intro 18956
mp 18770 796 796
intro 18958
intro 18959
mp 18772 796 18960
intro 18961
dne 18962
mp 18770 18957 18963
intro 18964
mp 18767 796 796
intro 18966
intro 18967
mp 18772 796 18968
intro 18969
dne 18970
mp 18767 18965 18971
intro 18972
= 7673 8
imp 18974 95
all 18975
imp 18976 95
+ 18170 128
= 18978 548
imp 18979 95
imp 18977 18980
imp 18981 95
subst 18982 237 185 796 796
mp 18773 18973 18983
mp 18763 796 18984
intro 18985
gen 18986
mp 18738 18759 18987
intro 18988
dne 18989
intro 18990
intro 18991
gen 18992
gen 18993
gen 18994
gen 18995
gen 18996
gen 18997
mp 292 18735 18998
intro 18999
* 238 20
+ 19001 128
s 19002
+ 19003 0
= 19004 19002
imp 19005 95
all 19006
imp 19007 95
spec 173 244 796
* 238 8
+ 19010 113
+ 19011 0
= 19012 19002
imp 19013 95
all 19014
imp 19015 95
= 19004 19011
imp 19017 95
all 19018
imp 19019 95
* 745 113
+ 19021 237
s 19022
+ 19023 0
* 745 20
+ 19025 128
= 19024 19026
imp 19027 95
all 19028
imp 19029 95
+ 19026 0
= 19031 8
imp 19032 95
all 19033
imp 19034 95
= 19024 8
imp 19036 95
all 19037
imp 19038 95
imp 19035 19039
imp 19030 19040
* 635 128
+ 19042 362
s 19043
+ 19044 0
= 19045 20
imp 19046 95
all 19047
imp 19048 95
= 19045 8
imp 19050 95
all 19051
imp 19052 95
imp 109 19053
imp 19049 19054
all 19055
s 244
spec 126 19057 796
spec 19056 247 19058
spec 19041 244 19059
+ 19001 238
+ 19061 0
= 19062 19011
imp 19063 95
all 19064
imp 19065 95
= 19004 19061
imp 19067 95
all 19068
imp 19069 95
+ 19021 745
= 19024 19071
imp 19072 95
all 19073
imp 19074 95
+ 19071 0
= 19076 8
imp 19077 95
all 19078
imp 19079 95
imp 19080 19039
imp 19075 19081
spec 19056 18016 19058
spec 19082 247 19083
+ 19001 235
+ 19085 0
= 19086 19061
imp 19087 95
all 19088
imp 19089 95
= 19004 19085
imp 19091 95
all 19092
imp 19093 95
+ 19021 238
= 19024 19095
imp 19096 95
all 19097
imp 19098 95
+ 19095 0
= 19100 8
imp 19101 95
all 19102
imp 19103 95
imp 19104 19039
imp 19099 19105
+ 243 258
spec 19056 19107 19058
spec 19106 18016 19108
= 19057 19107
= 19003 0
imp 19111 19039
spec 111 19057 796
spec 19112 19107 19113
= 0 19085
addS 243 113
law 19116
refl 19107
law 19118
subst 19115 19107 19057 19117 19119
mp 19110 19114 19120
mp 19094 19109 19121
+ 19001 0
= 19123 19001
imp 19124 95
all 19125
imp 19126 95
+ 19021 0
= 19128 19021
imp 19129 95
all 19130
imp 19131 95
+ 19021 8
= 19100 19133
imp 19134 95
all 19135
imp 19136 95
imp 18977 19137
imp 19132 19138
+ 19042 0
= 19140 19042
imp 19141 95
all 19142
imp 19143 95
+ 19042 20
+ 19145 0
+ 19042 8
= 19146 19147
imp 19148 95
all 19149
imp 19150 95
imp 109 19151
imp 19144 19152
all 19153
* 641 237
+ 19155 0
= 19156 113
imp 19157 95
all 19158
imp 19159 95
+ 19155 20
+ 19161 0
= 19162 136
imp 19163 95
all 19164
imp 19165 95
imp 109 19166
imp 19160 19167
all 19168
all 19169
spec 145 243 796
spec 19170 243 19171
spec 19154 258 19172
spec 19139 235 19173
spec 98 243 796
mp 19127 19174 19175
mp 242 19176 796
mp 19090 19122 19177
mp 19070 19084 19178
+ 19010 0
= 19180 19011
imp 19181 95
all 19182
imp 19183 95
= 19062 19010
imp 19185 95
all 19186
imp 19187 95
= 19076 19025
imp 19189 95
all 19190
imp 19191 95
+ 19025 0
= 19193 8
imp 19194 95
all 19195
imp 19196 95
imp 19197 19080
imp 19192 19198
+ 19042 635
+ 19200 0
= 19201 20
imp 19202 95
all 19203
imp 19204 95
= 19201 8
imp 19206 95
all 19207
imp 19208 95
imp 109 19209
imp 19205 19210
all 19211
spec 126 18016 796
spec 19212 246 19213
spec 19199 247 19214
* 238 160
+ 19216 0
= 19217 19010
imp 19218 95
all 19219
imp 19220 95
= 19062 19216
imp 19222 95
all 19223
imp 19224 95
* 745 258
= 19076 19226
imp 19227 95
all 19228
imp 19229 95
+ 19226 0
= 19231 8
imp 19232 95
all 19233
imp 19234 95
imp 19235 19080
imp 19230 19236
spec 19212 18012 19213
spec 19237 246 19238
= 18016 18012
= 19061 0
imp 19241 19080
spec 111 18016 796
spec 19242 18012 19243
= 0 19216
mulS 235 8
law 19246
refl 18012
law 19248
subst 19245 18012 18016 19247 19249
mp 19240 19244 19250
mp 19225 19239 19251
= 7673 238
imp 19253 95
all 19254
imp 19255 95
= 746 745
imp 19257 95
all 19258
imp 19259 95
* 745 8
= 19231 19261
imp 19262 95
all 19263
imp 19264 95
imp 11280 19265
imp 19260 19266
= 636 635
imp 19268 95
all 19269
imp 19270 95
* 635 20
+ 19272 0
* 635 8
= 19273 19274
imp 19275 95
all 19276
imp 19277 95
imp 109 19278
imp 19271 19279
all 19280
= 642 113
imp 19282 95
all 19283
imp 19284 95
* 641 20
+ 19286 0
= 19287 149
imp 19288 95
all 19289
imp 19290 95
imp 109 19291
imp 19285 19292
all 19293
all 19294
spec 158 235 796
spec 19295 235 19296
spec 19281 9 19297
spec 19267 0 19298
spec 98 235 796
mp 19256 19299 19300
mp 178 19301 796
mp 19221 19252 19302
mp 19188 19215 19303
= 247 247
spec 19182 20 796
refl 247
law 19307
mp 19305 19306 19308
intro 19309
mp 19184 19304 19310
mp 19066 19179 19311
mp 19020 19060 19312
= 247 244
= 19011 0
imp 19315 19035
spec 111 247 796
spec 19316 244 19317
= 0 19002
refl 244
law 19320
subst 19319 244 237 796 19321
subst 19315 237 244 19322 796
mp 19314 19318 19323
mp 19016 19313 19324
mp 19008 19009 19325
intro 19326
mp 178 19327 18580
intro 19328
dne 19329
intro 19330
intro 19331
intro 19332
gen 19333
gen 19334
gen 19335
gen 19336
gen 19337
gen 19338
mp 257 19000 19339
intro 19340
imp 17682 95
spec 202 0 796
spec 201 8 19343
imp 11788 410
spec 198 8 796
spec 19345 0 19346
mp 192 19347 796
mp 196 19344 19348
imp 281 122
spec 111 8 796
spec 19350 0 19351
subst 17682 0 8 796 17684
mp 105 19352 19353
mp 109 796 19354
intro 19355
mp 19342 19349 19356
intro 19357
gen 19358
gen 19359
mp 234 19341 19360
intro 19361
spec 190 0 796
mp 184 19363 17687
intro 19364
gen 19365
mp 227 19362 19366
intro 19367
mp 211 18088 796
intro 19369
intro 19370
gen 19371
gen 19372
gen 19373
mp 220 19368 19374
intro 19375
= 161 20
imp 19377 95
all 19378
imp 19379 95
spec 173 8 796
imp 109 11280
imp 9327 19382
= 236 20
imp 19384 95
all 19385
imp 19386 95
imp 109 18747
imp 19387 19388
all 19389
spec 126 9 796
spec 19390 0 19391
spec 19383 8 19392
imp 282 11280
imp 122 19394
spec 202 8 796
spec 19395 0 19396
mp 109 19397 796
mp 179 19398 796
mp 178 19393 19399
mp 196 19400 796
mp 19380 19381 19401
intro 19402
dne 19403
intro 19404
intro 19405
gen 19406
gen 19407
mp 207 19376 19408
intro 19409
mp 184 19363 796
spec 10473 0 796
+ 235 8
= 19413 0
= 0 134
refl 136
law 19416
subst 19415 136 20 796 19417
subst 317 20 136 19418 6190
= 19413 129
+ 57 18564
+ 113 185
+ 128 9
= 0 19423
= 19423 0
+ 113 221
+ 128 6672
= 19427 0
+ 57 114
+ 57 791
= 19430 221
= 129 18288
spec 18 113 796
spec 19432 0 19433
refl 19429
law 19435
subst 19431 114 18564 19434 19436
+ 128 221
+ 57 129
= 19438 19439
+ 237 11
+ 8 579
= 19441 19442
all 19443
spec 37 113 796
spec 19444 57 19445
spec 19440 0 19446
subst 19428 19429 19421 19437 19447
= 19423 129
refl 19422
law 19450
subst 19449 185 221 18555 19451
subst 19425 19426 19421 19448 19452
subst 19424 19422 19421 19453 19451
+ 1293 0
+ 9813 8
= 19456 0
+ 9813 0
= 19458 19439
+ 6672 0
= 19460 11651
all 19461
spec 26 57 796
spec 19462 113 19463
spec 19459 0 19464
subst 19457 19429 19421 19437 19465
= 19413 16
= 235 0
+ 113 57
spec 19432 57 19433
+ 128 57
= 0 19471
= 19471 0
= 11823 185
refl 11807
law 19475
subst 19474 3625 113 3627 19476
addS 113 1
law 19478
subst 19473 11807 258 19477 19479
refl 19469
law 19481
subst 19472 19469 258 19480 19482
subst 19468 19469 1293 19470 19483
refl 259
law 19485
subst 19467 258 1293 19484 19486
subst 19414 19455 19421 19466 19487
subst 19414 19421 19422 19454 19488
subst 19420 185 8 17747 19489
subst 19414 136 20 19419 19490
mp 9324 19412 19491
intro 19492
mp 10475 796 19493
intro 19494
gen 19495
mp 188 19411 19496
intro 19497
dne 19498
mp 9327 796 19499
intro 19500
= 113 114
= 0 3625
refl 3022
law 19504
subst 19503 3022 20 3024 19505
subst 19502 1 0 17685 19506
subst 2288 28 8 796 19507
mp 40 796 19508
intro 19509
dne 19510
mp 9327 796 19511
intro 19512
mp 184 19501 19513
intro 19514
dne 19515
mp 9327 796 19516
intro 19517
gen 19518
mp 108 796 19519
intro 19520
dne 19521
intro 19522
intro 19523
gen 19524
gen 19525
mp 203 19410 19526
intro 19527
= 11 160
imp 19529 95
all 19530
imp 19531 95
imp 341 19532
all 19533
imp 198 19534
all 19535
imp 103 95
imp 19537 626
all 19538
ind 198
mp 103 796 17617
intro 19541
dne 19542
intro 19543
gen 19544
mp 19539 19540 19545
= 28 258
imp 19547 95
all 19548
imp 19549 95
= 11 235
imp 19551 95
all 19552
imp 19553 95
spec 167 0 796
spec 166 20 19555
spec 18093 0 796
imp 6122 18767
spec 167 20 796
spec 19558 0 19559
mp 122 19560 796
subst 18747 185 8 17747 19561
mp 9327 796 19562
intro 19563
mp 11788 19557 19564
mp 410 19556 19565
subst 19554 185 8 17747 19566
mp 19550 796 19567
intro 19568
gen 19569
mp 188 19411 19570
intro 19571
dne 19572
mp 19532 796 19573
intro 19574
= 11 258
imp 19576 95
all 19577
imp 19578 95
spec 103 9 796
subst 19579 1 0 17685 19580
mp 19532 796 19581
intro 19582
mp 184 19575 19583
intro 19584
dne 19585
intro 19586
gen 19587
intro 19588
gen 19589
mp 19536 19546 19590
mp 199 19528 19591
intro 19592
= 185 1
imp 19594 95
= 9 185
imp 19596 95
all 19597
imp 19598 95
imp 19595 19599
imp 190 19600
all 19601
imp 5361 95
= 1 185
imp 19604 95
all 19605
imp 19606 95
imp 19603 19607
ind 190
mp 5361 796 5367
intro 19610
dne 19611
intro 19612
mp 19608 19609 19613
= 185 185
spec 19597 0 796
mp 19615 19616 9246
intro 19617
intro 19618
intro 19619
gen 19620
mp 19602 19614 19621
mp 191 19593 19622
intro 19623
mp 178 19393 796
spec 110 8 6187
subst 502 8 0 796 17746
mp 17682 19626 19627
mp 196 19625 19628
mp 19380 19381 19629
intro 19630
intro 19631
gen 19632
gen 19633
mp 182 19624 19634
intro 19635
nz 0
law 19637
+ 8 185
= 19639 3114
+ 0 9
= 19641 2
= 9 1
imp 19642 19643
+ 0 160
= 19645 16
imp 19646 11422
all 19647
spec 49 185 796
spec 19648 1 19649
spec 19644 8 19650
+ 20 9
= 19652 0
= 0 3022
refl 3114
law 19655
subst 19654 3114 8 3116 19656
subst 6556 8 3114 19657 796
= 0 6303
+ 2810 8
= 19660 0
= 11652 221
spec 17256 0 17257
refl 11651
law 19664
subst 19662 11 16 19663 19665
+ 2810 0
+ 57 28
= 19667 19668
spec 19462 8 19463
spec 19669 0 19670
subst 19661 11651 9830 19666 19671
= 6303 16
spec 17256 57 17257
+ 20 57
= 0 19675
= 19675 0
= 11792 185
refl 11837
law 19679
subst 19678 3114 8 3116 19680
addS 8 1
law 19682
subst 19677 11837 9 19681 19683
refl 18541
law 19685
subst 19676 18541 9 19684 19686
subst 6671 18541 6672 19674 19687
refl 10
law 19689
subst 19673 9 6672 19688 19690
subst 6556 19460 9830 19672 19691
subst 19659 10 9830 19692 19690
+ 8 221
+ 20 6672
= 19695 0
+ 20 221
= 19697 19668
+ 113 11
+ 8 114
= 19699 19700
all 19701
spec 37 8 796
spec 19702 57 19703
spec 19698 0 19704
subst 19696 11651 9830 19666 19705
= 19652 28
refl 19639
law 19708
subst 19707 185 221 18555 19709
subst 19653 19694 9830 19706 19710
subst 19653 9830 10 19693 19711
subst 19653 10 3114 19658 19712
mp 19640 19651 19713
mp 19594 19638 19714
mp 95 796 19715
intro 19716
gen 19717
mp 171 796 19718
intro 19719
dne 19720
intro 19721
gen 19722
mp 174 19636 19723
intro 19724
spec 18801 0 796
+ 258 8
= 19727 185
subst 10520 28 8 796 10522
subst 502 8 28 19729 17746
= 19727 0
+ 57 45
s 28
s 136
= 0 19734
= 19734 0
+ 45 57
+ 8 113
+ 19738 57
= 19739 0
+ 0 2810
= 19694 11651
spec 37 0 796
spec 36 57 19743
spec 19742 20 19744
+ 0 19675
+ 8 19469
= 19747 11
= 114 18564
spec 18 20 796
spec 19749 57 19750
refl 19746
law 19752
subst 19748 19675 2810 19751 19753
+ 19738 0
= 19755 19700
spec 26 0 796
spec 25 20 19757
spec 19756 57 19758
subst 19740 19746 19741 19754 19759
subst 19740 19741 19732 19745 19760
s 45
= 0 19739
+ 45 1
s 19764
+ 19738 1
s 19766
= 19767 185
add0 45
law 19769
refl 19765
law 19771
subst 19768 19764 45 19770 19772
addS 45 1
law 19774
subst 19740 19765 19762 19773 19775
refl 19737
law 19777
subst 19763 19737 19762 19776 19778
= 19734 185
spec 19749 0 19750
refl 19733
law 19782
subst 19780 28 45 19781 19783
subst 19736 19762 19737 19779 19784
subst 19736 19737 19732 19761 19785
subst 19735 19733 19732 19786 19783
+ 1293 8
= 19788 0
+ 57 136
= 19790 221
refl 19668
law 19792
subst 19791 28 45 19781 19793
= 19455 19429
spec 19462 20 19463
spec 19795 0 19796
subst 19789 19668 19732 19794 19797
= 19727 16
= 0 19469
= 19469 0
= 11807 185
refl 11792
law 19803
subst 19802 3022 20 3024 19804
addS 20 1
law 19806
subst 19801 11792 160 19805 19807
refl 19675
law 19809
subst 19800 19675 160 19808 19810
subst 9752 19675 2810 19751 19811
refl 161
law 19813
subst 19799 160 2810 19812 19814
subst 19731 19667 19732 19798 19815
subst 19731 19732 19733 19787 19816
subst 19728 28 8 19730 19817
mp 162 19726 19818
intro 19819
mp 18803 796 19820
intro 19821
gen 19822
mp 108 796 19823
intro 19824
dne 19825
intro 19826
gen 19827
gen 19828
mp 168 19725 19829
intro 19830
+ 393 0
= 19832 147
imp 19833 95
all 19834
imp 19835 95
+ 18131 0
= 19837 393
imp 19838 95
all 19839
imp 19840 95
* 8 113
+ 19842 395
+ 393 19843
= 19844 147
spec 19839 19843 796
* 20 128
+ 19847 70
+ 18131 19848
= 19849 17247
= 0 3600
refl 7665
law 19852
subst 19851 7665 128 796 19853
subst 17192 128 7665 19854 18921
* 3600 8
+ 19847 19856
+ 18131 19857
* 3600 0
= 19858 19859
subst 15177 114 20 796 15179
subst 317 20 114 19861 6190
= 19858 0
+ 19842 18148
+ 18170 19864
+ 70 19865
* 7665 114
* 3600 791
= 0 19868
= 19868 0
+ 8 237
* 19871 18564
+ 20 362
+ 8 128
* 19873 19874
= 19875 0
+ 70 19842
+ 18170 18148
+ 19877 19878
+ 18310 19847
* 128 362
+ 18172 19881
+ 19880 19882
= 19883 0
+ 19842 19878
+ 70 19885
+ 19847 19882
+ 18310 19887
+ 18310 0
= 19888 19889
+ 19847 18392
+ 19847 0
+ 18172 19892
= 19891 19893
+ 18148 11
+ 18148 0
+ 8 19896
= 19895 19897
all 19898
spec 37 19842 796
spec 19899 18170 19900
spec 19894 18148 19901
refl 19886
law 19903
subst 19890 19885 19865 19902 19904
+ 19880 0
+ 18310 19892
= 19906 19907
+ 18311 8
+ 19909 0
+ 18311 11
= 19910 19911
all 19912
spec 26 70 796
spec 19913 19842 19914
spec 19908 19878 19915
subst 19884 19886 19866 19905 19916
* 8 18564
* 237 18564
+ 19918 19919
* 20 19874
* 362 19874
+ 19921 19922
= 19923 0
+ 19877 19919
+ 19880 19922
= 19926 19906
= 19922 0
+ 369 393
+ 17442 18131
= 19930 0
+ 18170 393
+ 18172 18131
= 19933 18392
refl 19932
law 19935
subst 19934 393 18148 18160 19936
= 19930 18164
refl 19929
law 19939
subst 19938 369 18170 18209 19940
subst 19931 19932 19878 19937 19941
* 362 11
+ 17442 367
= 19943 19944
spec 18282 0 18283
spec 19945 113 19946
subst 19928 19929 19878 19942 19947
refl 19925
law 19949
subst 19927 19919 19878 19948 19950
+ 0 19922
= 19923 19952
= 19921 0
+ 65 19842
+ 75 19847
+ 0 19847
= 19956 19957
spec 14086 0 14087
refl 19955
law 19960
subst 19958 65 70 19959 19961
* 113 11
+ 149 304
= 19963 19964
all 19965
spec 80 8 796
spec 19966 0 19967
spec 78 113 19968
subst 19954 19955 19877 19962 19969
refl 19920
law 19971
subst 19953 19918 19877 19970 19972
subst 19924 19925 19879 19951 19973
* 19873 0
+ 76 367
= 19975 19976
* 136 0
+ 304 65
= 19978 19979
all 19980
spec 86 8 796
spec 19981 237 19982
spec 19977 18564 19983
subst 19876 19920 19879 19974 19984
subst 19876 19879 19866 19917 19985
* 19871 114
* 19873 791
= 19988 19975
refl 19987
law 19990
subst 19989 114 18564 19434 19991
* 0 791
= 19868 19993
+ 0 362
= 767 19995
spec 18 237 796
spec 19996 8 19997
refl 19867
law 19999
subst 19994 7665 19871 19998 20000
subst 19870 19987 19872 19992 20001
subst 19870 19872 19866 19986 20002
subst 19869 19867 19866 20003 20000
+ 18170 19842
+ 70 20005
+ 18148 20006
+ 18172 19847
+ 18310 20008
+ 19881 20009
= 20010 0
+ 18148 20005
+ 70 20012
+ 19881 20008
+ 18310 20014
= 20015 19889
= 20014 0
+ 18148 19842
+ 18170 20018
+ 19881 19847
+ 18172 20020
= 20021 18392
+ 19881 0
+ 0 19881
= 20023 20024
spec 18 18148 796
spec 20025 19842 20026
refl 20019
law 20028
subst 20022 20018 19864 20027 20029
+ 19881 18392
+ 18172 20023
= 20031 20032
* 237 548
+ 20034 11
+ 20034 0
+ 8 20036
= 20035 20037
all 20038
spec 37 18148 796
spec 20039 18170 20040
spec 20033 19842 20041
subst 20017 20019 19865 20030 20042
refl 20013
law 20044
subst 20016 20012 19865 20043 20045
+ 19881 19889
+ 18310 20023
= 20047 20048
spec 20039 70 20040
spec 20049 20005 20050
subst 20011 20013 19866 20046 20051
* 7665 0
+ 19842 20053
+ 18148 20054
+ 19881 19857
= 20056 20023
= 19857 0
+ 70 18170
+ 19842 20059
+ 18310 18172
+ 19847 20061
= 20062 0
+ 19842 18170
+ 70 20064
+ 19847 18172
+ 18310 20066
= 20067 19889
= 19892 19957
spec 18 19842 796
spec 20069 18170 20070
refl 20065
law 20072
subst 20068 20064 20005 20071 20073
+ 19847 19889
= 20075 19907
spec 19899 70 19900
spec 20076 18170 20077
subst 20063 20065 20006 20074 20078
= 19857 19892
= 19856 0
* 19871 0
* 19873 8
= 20083 0
+ 65 369
+ 75 17442
= 20086 0
+ 70 369
+ 18310 17442
= 20089 19889
refl 20088
law 20091
subst 20090 369 18170 18209 20092
+ 0 17442
= 20086 20094
refl 20085
law 20096
subst 20095 65 70 19959 20097
subst 20087 20088 20059 20093 20098
spec 19977 0 19983
subst 20084 20085 20059 20099 20100
= 19856 70
refl 20053
law 20103
subst 20102 7665 19871 19998 20104
subst 20081 20082 20059 20101 20105
refl 20054
law 20107
subst 20080 20053 20059 20106 20108
subst 20058 20060 20006 20079 20109
refl 20055
law 20111
subst 20057 20054 20006 20110 20112
+ 0 19857
= 19858 20114
+ 393 20054
refl 20116
law 20117
subst 20115 393 18148 18160 20118
subst 19863 20055 20007 20113 20119
subst 19863 20007 19866 20052 20120
subst 19863 19866 19867 20004 20121
subst 19860 114 20 19862 20122
subst 19850 7665 128 19855 20123
mp 19845 19846 20124
intro 20125
mp 19841 796 20126
intro 20127
gen 20128
mp 117 796 20129
intro 20130
dne 20131
mp 19836 796 20132
intro 20133
gen 20134
mp 132 796 20135
intro 20136
dne 20137
intro 20138
intro 20139
gen 20140
gen 20141
gen 20142
gen 20143
mp 159 19831 20144
intro 20145
+ 751 0
= 20147 134
imp 20148 95
all 20149
imp 20150 95
+ 554 0
= 20152 751
imp 20153 95
all 20154
imp 20155 95
+ 751 11
= 20157 134
spec 20154 11 796
+ 554 21
= 20160 18564
+ 3600 0
= 20160 20162
= 20160 0
+ 113 237
+ 8 20165
+ 0 20166
+ 7665 114
+ 3600 791
= 0 20169
= 20169 0
+ 19871 18564
+ 19873 19874
= 20173 0
+ 0 20165
+ 8 20175
spec 19702 0 19703
spec 35 20165 20177
+ 237 18564
+ 8 20179
+ 362 19874
+ 20 20181
= 20182 28
= 20181 0
+ 0 751
+ 8 554
= 20186 11
spec 19996 113 19997
refl 20185
law 20189
subst 20187 751 20165 20188 20190
+ 548 11
+ 8 549
= 20192 20193
all 20194
spec 37 237 796
spec 20195 0 20196
spec 18468 113 20197
subst 20184 20185 20175 20191 20198
refl 20180
law 20200
subst 20183 20179 20175 20199 20201
+ 19873 0
+ 20 767
= 20203 20204
+ 136 0
= 20206 19699
all 20207
spec 26 8 796
spec 20208 237 20209
spec 20205 18564 20210
subst 20174 20180 20176 20202 20211
subst 20174 20176 20167 20178 20212
+ 19871 114
+ 19873 791
= 20215 20203
refl 20214
law 20217
subst 20216 114 18564 19434 20218
+ 0 791
= 20169 20220
refl 20168
law 20222
subst 20221 7665 19871 19998 20223
subst 20171 20214 20172 20219 20224
subst 20171 20172 20167 20213 20225
subst 20170 20168 20167 20226 20223
+ 20165 16
+ 128 362
+ 20229 6253
= 20230 0
+ 0 19871
+ 113 20232
+ 8 19873
+ 128 20234
= 20235 0
+ 113 19871
+ 0 20237
+ 128 19873
+ 8 20239
= 20240 11
+ 128 28
+ 20 129
= 20242 20243
spec 19444 8 19445
spec 20244 237 20245
refl 20238
law 20247
subst 20241 20237 20166 20246 20248
+ 128 11
+ 8 129
= 20250 20251
spec 19444 0 19445
spec 20252 19871 20253
subst 20236 20238 20167 20249 20254
+ 237 16
+ 113 20256
+ 362 6253
+ 128 20258
= 20259 129
= 20258 0
+ 0 7665
+ 8 3600
= 20263 11
refl 20262
law 20265
subst 20264 7665 19871 19998 20266
spec 18468 8 20197
subst 20261 20262 20232 20267 20268
refl 20257
law 20270
subst 20260 20256 20232 20269 20271
+ 20229 0
+ 128 767
= 20273 20274
+ 7665 0
= 20276 19441
all 20277
spec 26 113 796
spec 20278 237 20279
spec 20275 16 20280
subst 20231 20257 20233 20272 20281
subst 20231 20233 20167 20255 20282
+ 20165 11
+ 20229 21
= 20285 20273
refl 20284
law 20287
subst 20286 11 16 19663 20288
+ 0 21
= 20160 20290
refl 20157
law 20292
subst 20291 751 20165 20188 20293
subst 20164 20284 20228 20289 20294
subst 20164 20228 20167 20283 20295
subst 20164 20167 20168 20227 20296
subst 20163 114 20 19862 20297
subst 20161 7665 128 19855 20298
mp 20158 20159 20299
intro 20300
mp 20156 796 20301
intro 20302
gen 20303
mp 117 796 20304
intro 20305
dne 20306
mp 20151 796 20307
intro 20308
gen 20309
mp 132 796 20310
intro 20311
dne 20312
intro 20313
intro 20314
gen 20315
gen 20316
gen 20317
gen 20318
mp 146 20146 20319
intro 20320
= 129 20
imp 20322 95
all 20323
imp 20324 95
= 20250 20
spec 18785 11 796
+ 237 21
= 20328 0
= 20328 16
= 0 780
refl 791
law 20332
subst 20331 791 113 796 20333
refl 113
law 20335
subst 17163 113 791 20334 20336
+ 0 19874
= 0 15132
= 15132 0
+ 19874 0
+ 20 237
+ 20342 8
= 20343 0
+ 8 18288
spec 35 128 20177
+ 20 7665
= 20347 28
spec 18375 0 18376
refl 20251
law 20350
subst 20348 129 18288 20349 20351
+ 20342 0
+ 20 579
= 20353 20354
spec 20208 128 20209
spec 20355 0 20356
subst 20344 20251 20345 20352 20357
subst 20344 20345 20338 20346 20358
= 15132 16
spec 18375 8 18376
refl 9054
law 20362
subst 20360 791 19874 20361 20363
subst 20340 20341 20338 20359 20364
subst 20339 9054 20338 20365 20363
+ 128 16
+ 237 6253
= 20368 0
+ 8 780
= 20370 11
refl 20220
law 20372
subst 20371 791 19874 20361 20373
spec 18469 0 18470
spec 19443 8 20375
subst 20369 20220 20338 20374 20376
= 20328 579
refl 20250
law 20379
subst 20378 11 16 19663 20380
subst 20329 20367 20338 20377 20381
subst 20329 20338 9054 20366 20382
subst 20330 791 113 20337 20383
subst 20329 114 20 19862 20384
mp 20326 20327 20385
intro 20386
mp 18787 796 20387
intro 20388
gen 20389
mp 117 796 20390
intro 20391
dne 20392
mp 20325 796 20393
intro 20394
gen 20395
mp 117 796 20396
intro 20397
dne 20398
intro 20399
intro 20400
gen 20401
gen 20402
gen 20403
mp 127 20321 20404
intro 20405
= 3114 0
spec 107 1 796
subst 11950 8 0 796 3116
mp 20407 20408 20409
intro 20410
intro 20411
gen 20412
gen 20413
mp 112 20406 20414
intro 20415
spec 101 0 796
mp 6 20417 17350
intro 20418
gen 20419
mp 104 20416 20420
intro 20421
spec 96 1 796
mp 3 20423 3760
intro 20424
gen 20425
mp 99 20422 20426
intro 20427
* 75 185
* 8 185
* 20 20430
= 20429 20431
imp 90 20432
all 20433
* 65 1
* 8 51
= 20435 20436
ind 90
* 75 1
= 20439 0
= 17090 76
= 0 17086
mul0 0
law 20443
refl 51
law 20445
subst 20442 51 1 20444 20446
refl 17086
law 20448
subst 20441 1 51 20447 20449
= 0 17090
subst 20451 17086 1 17095 20449
subst 3835 17086 20436 20450 20452
mul0 65
law 20454
subst 20440 1 20436 20453 20455
mp 20437 20438 20456
* 383 9
= 20458 0
+ 88 75
* 383 8
+ 20461 383
= 20462 0
+ 89 75
* 113 75
+ 20465 383
= 20466 0
+ 65 8
* 20 20468
+ 75 20
* 113 20470
= 20471 304
* 20 9
= 0 20473
mulS 8 0
law 20475
refl 20430
law 20477
subst 20474 20430 20468 20476 20478
refl 20469
law 20480
subst 20472 20468 20430 20479 20481
= 0 20471
* 113 438
+ 20465 304
= 20484 20485
* 128 11
+ 274 395
= 20487 20488
all 20489
spec 80 20 796
spec 20490 65 20491
spec 20486 8 20492
subst 20483 20469 20464 20493 20481
subst 20467 20469 20431 20482 20494
+ 0 383
= 20462 20496
refl 20460
law 20498
subst 20497 88 89 796 20499
subst 20463 20464 20431 20495 20500
mulS 75 0
law 20502
subst 20459 20460 20431 20501 20503
intro 20504
gen 20505
mp 20434 20457 20506
gen 20507
gen 20508
mp 93 20428 20509
intro 20510
* 345 8
= 20512 0
* 8 345
= 20514 0
+ 14085 70
+ 19842 18310
= 20517 0
+ 76 70
+ 149 18310
= 20520 17113
spec 72 0 796
spec 71 8 20522
refl 20519
law 20524
subst 20521 70 65 20523 20525
+ 0 18310
= 20517 20527
spec 71 20 20522
refl 20516
law 20530
subst 20528 14085 76 20529 20531
subst 20518 20519 83 20526 20532
* 8 114
+ 19842 65
= 20534 20535
spec 80 0 796
spec 79 20 20537
spec 20536 8 20538
subst 20515 20516 83 20533 20539
* 345 0
* 0 345
= 20541 20542
spec 72 21 796
spec 20543 0 20544
subst 20513 13190 83 20540 20545
gen 20546
gen 20547
gen 20548
mp 87 20511 20549
intro 20550
* 20 19639
* 20 185
+ 75 20553
= 20552 20554
imp 78 20555
all 20556
* 8 2
+ 65 17086
= 20558 20559
ind 78
* 20 3114
= 20562 0
= 75 0
+ 65 1
+ 75 1
= 20566 438
refl 20565
law 20568
subst 20567 1 17086 20452 20569
= 0 20566
add0 65
law 20572
subst 20571 20565 65 20573 20569
subst 20564 20565 20559 20570 20574
= 20562 76
refl 20558
law 20577
subst 20576 2 0 3760 20578
subst 20563 65 20559 20575 20579
mp 20560 20561 20580
* 113 19652
= 20582 0
* 20 12
* 113 11285
= 20585 0
+ 74 20
* 113 21
+ 20588 113
= 20589 0
+ 77 20
+ 383 149
+ 20592 113
= 20593 0
+ 76 20
+ 75 20595
+ 149 113
+ 383 20597
= 20598 458
* 113 9
= 0 20600
mulS 20 0
law 20602
refl 20553
law 20604
subst 20601 20553 20595 20603 20605
refl 20596
law 20607
subst 20599 20595 20553 20606 20608
+ 20592 0
+ 383 17113
= 20610 20611
+ 17408 0
+ 264 11
= 20613 20614
all 20615
spec 26 75 796
spec 20616 76 20617
spec 20612 20 20618
subst 20594 20596 20554 20609 20619
= 20589 18564
refl 20587
law 20622
subst 20621 74 77 796 20623
subst 20590 20591 20554 20620 20624
mulS 20 11
law 20626
subst 20586 20587 20554 20625 20627
= 20582 304
addS 8 0
law 20630
refl 20552
law 20632
subst 20629 19639 12 20631 20633
subst 20583 20584 20554 20628 20634
intro 20635
gen 20636
mp 20557 20581 20637
gen 20638
gen 20639
mp 81 20551 20640
intro 20641
* 185 8
= 20430 20643
imp 71 20644
all 20645
= 51 54
ind 71
= 17086 0
= 0 889
refl 54
law 20651
subst 20650 54 1 2997 20652
subst 20649 1 54 20653 20444
mp 20647 20648 20654
= 20473 0
= 20470 0
+ 70 8
* 9 20
= 0 20659
spec 68 0 796
spec 67 8 20661
refl 20643
law 20663
subst 20660 20643 20658 20662 20664
= 20470 45
refl 20468
law 20667
subst 20666 65 70 796 20668
subst 20657 20658 20643 20665 20669
subst 20656 20468 20643 20670 20476
intro 20671
gen 20672
mp 20646 20655 20673
gen 20674
mp 73 20642 20675
intro 20676
* 9 185
+ 20430 185
= 20678 20679
imp 67 20680
all 20681
+ 51 1
= 17887 20683
ind 67
= 17891 0
= 0 17087
add0 51
law 20688
refl 20683
law 20690
subst 20687 20683 51 20689 20691
subst 3835 51 20683 20692 20447
subst 20686 1 20683 20693 17895
mp 20684 20685 20694
* 160 9
= 20696 0
+ 18816 160
= 20698 0
+ 66 9
+ 75 8
+ 20701 160
= 20702 0
+ 66 8
s 20704
+ 20701 20
s 20706
= 20707 0
+ 20468 0
s 20709
+ 20470 8
s 20711
= 20712 0
+ 20468 185
+ 20470 9
= 20715 19641
refl 20714
law 20717
subst 20716 20468 20430 20479 20718
= 0 20715
addS 20468 0
law 20721
subst 20720 20714 20710 20722 20718
subst 20713 20714 20679 20719 20723
= 20707 185
+ 20701 0
+ 438 8
= 20726 20727
+ 17341 0
+ 458 8
= 20729 20730
all 20731
spec 32 65 796
spec 20732 0 20733
spec 20728 8 20734
refl 20705
law 20736
subst 20725 20704 20709 20735 20737
subst 20708 20710 20679 20724 20738
addS 66 8
law 20740
subst 20703 20705 20679 20739 20741
= 20698 19645
subst 20743 64 66 796 18031
subst 20699 20700 20679 20742 20744
mulS 9 0
law 20746
subst 20697 18029 20679 20745 20747
intro 20748
gen 20749
mp 20682 20695 20750
gen 20751
mp 69 20677 20752
intro 20753
* 57 185
= 20755 185
imp 62 20756
all 20757
ind 62
mul0 57
law 20760
mp 13985 20759 20761
* 57 9
= 20763 0
= 11348 0
s 1973
s 11510
= 20767 0
s 61
s 873
= 20770 185
refl 20769
law 20772
subst 20771 61 0 796 20773
= 20767 185
add0 61
law 20776
refl 20766
law 20778
subst 20775 1973 61 20777 20779
subst 20768 20769 185 20774 20780
addS 61 1
law 20782
subst 20765 20766 185 20781 20783
mulS 57 0
law 20785
subst 20764 1277 185 20784 20786
intro 20787
gen 20788
mp 20758 20762 20789
mp 63 20754 20790
intro 20791
= 13761 0
+ 51 0
+ 17086 8
= 20795 0
= 20795 16
refl 20794
law 20798
subst 20797 51 1 20444 20799
subst 20796 5 0 17350 20800
mulS 0 1
law 20802
subst 20793 20794 0 20801 20803
gen 20804
mp 60 20792 20805
intro 20806
* 1 185
= 20808 1
imp 55 20809
all 20810
ind 55
mul0 1
law 20813
mp 13418 20812 20814
* 1 9
= 20816 0
= 11433 0
add0 54
law 20819
subst 20818 54 1 796 20820
mulS 1 0
law 20822
subst 20817 1278 1 20821 20823
intro 20824
gen 20825
mp 20811 20815 20826
mp 56 20807 20827
intro 20828
gen 20444
mp 53 20829 20830
intro 20831
= 114 28
imp 20833 634
= 129 11
imp 20835 7017
all 20836
spec 43 20 796
spec 20837 8 20838
spec 20834 0 20839
= 19738 0
subst 20841 16 11 18099 796
subst 10281 45 11 20842 19781
mp 39 20840 20843
intro 20844
gen 20845
gen 20846
gen 20847
mp 50 20832 20848
intro 20849
+ 20 185
= 20851 19639
imp 20852 40
imp 41 20853
all 20854
= 3114 2
imp 20856 105
ind 41
subst 11950 2 0 3760 796
subst 281 3114 0 20859 19657
intro 20860
mp 20857 20858 20861
= 19733 12
inj 28 11
law 20864
+ 113 9
= 20866 0
subst 20867 19639 12 20631 796
= 0 20866
addS 20 0
law 20870
refl 20851
law 20872
subst 20869 20851 19733 20871 20873
subst 19736 20851 12 20868 20874
mp 20863 20865 20875
mp 39 796 20876
intro 20877
intro 20878
gen 20879
mp 20855 20862 20880
gen 20881
gen 20882
mp 44 20850 20883
intro 20884
+ 345 8
= 20886 0
+ 20 114
= 14291 20888
spec 20208 20 20209
spec 20889 0 20890
= 20886 16
spec 19749 8 19750
refl 22
law 20894
subst 20892 21 6253 20893 20895
subst 20887 14305 34 20891 20896
= 0 20886
+ 113 28
= 12829 20899
= 9054 20250
all 20901
spec 26 20 796
spec 20902 8 20903
spec 20900 0 20904
subst 20898 22 23 20905 20895
subst 11014 22 34 20897 20906
gen 20907
gen 20908
gen 20909
mp 38 20885 20910
intro 20911
+ 20 16
+ 136 20
= 0 20914
spec 20902 0 20903
spec 20207 8 20916
refl 29
law 20918
subst 20915 29 20913 20917 20919
= 10559 114
refl 23
law 20922
subst 20921 11 16 19663 20923
subst 11014 20913 29 20920 20924
subst 20887 23 29 20925 20905
gen 20926
gen 20927
gen 20928
mp 33 20912 20929
intro 20930
+ 21 185
+ 20 19639
= 20932 20933
imp 24 20934
all 20935
+ 11 1
+ 8 2
= 20937 20938
ind 24
+ 21 1
= 20941 0
= 21 28
= 0 3114
refl 2
law 20945
subst 20944 2 0 3760 20946
subst 20943 0 2 20947 11247
add0 11
law 20949
subst 20942 11 20938 20948 20950
mp 20939 20940 20951
+ 345 9
= 20953 0
s 22
s 20886
= 20956 0
s 23
s 10559
= 20959 0
+ 20 12
+ 113 11285
= 20962 114
= 0 19652
subst 20964 19639 12 20631 19709
refl 20961
law 20966
subst 20963 12 19639 20965 20967
= 0 20962
addS 20 11
law 20970
subst 20969 20961 20958 20971 20967
subst 20960 20961 20933 20968 20972
= 20956 185
refl 20955
law 20975
subst 20974 22 23 796 20976
subst 20957 20958 20933 20973 20977
addS 21 0
law 20979
subst 20954 20955 20933 20978 20980
intro 20981
gen 20982
mp 20936 20952 20983
gen 20984
gen 20985
mp 27 20931 20986
intro 20987
= 19639 11836
imp 17 20989
all 20990
= 2 5
ind 17
= 0 3108
refl 5
law 20995
subst 20994 5 0 17350 20996
subst 20407 0 5 20997 3760
mp 20992 20993 20998
spec 14 0 796
spec 13 8 21000
subst 11846 11836 9421 21001 11882
= 11285 185
refl 12
law 21004
subst 21003 11 16 796 21005
subst 11650 9421 11836 21002 21006
subst 19653 12 11836 21007 20631
intro 21008
gen 21009
mp 20991 20999 21010
gen 21011
mp 19 20988 21012
intro 21013
+ 9 185
s 19639
= 21015 21016
imp 13 21017
all 21018
+ 185 1
= 21020 18544
ind 13
+ 9 1
= 21023 0
subst 19596 0 2 20947 9246
add0 185
law 21026
subst 21024 185 18544 21025 21027
mp 21021 21022 21028
+ 160 9
= 21030 0
s 10
s 6303
= 21033 0
s 12
s 11285
= 21036 185
refl 21035
law 21038
subst 21037 12 19639 20965 21039
= 21033 185
refl 21032
law 21042
subst 21041 10 12 796 21043
subst 21034 21035 21016 21040 21044
addS 9 0
law 21046
subst 21031 21032 21016 21045 21047
intro 21048
gen 21049
mp 21019 21029 21050
gen 21051
mp 15 21014 21052
intro 21053
+ 1 185
= 21055 185
imp 6 21056
all 21057
ind 6
mp 1358 21059 2930
+ 1 9
= 21061 0
= 12566 185
refl 12615
law 21064
subst 21063 5 0 796 21065
addS 1 0
law 21067
subst 21062 12615 185 21066 21068
intro 21069
gen 21070
mp 21058 21060 21071
mp 7 21054 21072
intro 21073
gen 3760
mp 4 21074 21075"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((((∀ n8 : Nat, (((n1 + n8) = n0) → False)) → False) → ((n1 + n3) = n0)) → ((((∀ n8 : Nat, (((n0 + n8) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → (((((n0 = 0) → (n4 = (n3 + n2))) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n0) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = n0) → False)) → False) → (((∀ n8 : Nat, ((((n0 * n8) + n4) = (n3 + n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → (n5 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n3) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n3) → False)) → False) → (((∀ n8 : Nat, ((((n3 * n8) + n5) = 0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n8 : Nat, (((n0 + n8) = (n3 + n2)) → False)) → False) → ((n0 + n6) = (n3 + n2))) → ((((∀ n8 : Nat, ((((n3 + n2) + n8) = n0) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n8 : Nat, (((n3 + n8) = 0) → False)) → False) → ((n3 + n7) = 0)) → ((((∀ n8 : Nat, (((0 + n8) = n3) → False)) → False) → (n7 = 0)) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n1) + n8) = n0) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n2) + n8) = n0) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n1) + n8) = n2) → False)) → False) → ((n4 = n5) → False))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((∃ n8 : Nat, ((n1 + n8) = n0)) → ((n1 + n3) = n0)) ∧ ((∃ n8 : Nat, ((n0 + n8) = n1)) → (n3 = 0))) → ((((n0 = 0) → (n4 = (n3 + n2))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n0)) → ((∃ n8 : Nat, (((Nat.succ n4) + n8) = n0)) ∧ (∃ n8 : Nat, (((n0 * n8) + n4) = (n3 + n2)))))) → ((((n3 = 0) → (n5 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n3)) → ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n3)) ∧ (∃ n8 : Nat, (((n3 * n8) + n5) = 0))))) → ((((∃ n8 : Nat, ((n0 + n8) = (n3 + n2))) → ((n0 + n6) = (n3 + n2))) ∧ ((∃ n8 : Nat, (((n3 + n2) + n8) = n0)) → (n6 = 0))) → ((((∃ n8 : Nat, ((n3 + n8) = 0)) → ((n3 + n7) = 0)) ∧ ((∃ n8 : Nat, ((0 + n8) = n3)) → (n7 = 0))) → ((∃ n8 : Nat, (((Nat.succ n1) + n8) = n0)) → ((∃ n8 : Nat, (((Nat.succ n2) + n8) = n0)) → ((∃ n8 : Nat, (((Nat.succ n1) + n8) = n2)) → ((n4 = n5) → False))))))))))))))))) :=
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
