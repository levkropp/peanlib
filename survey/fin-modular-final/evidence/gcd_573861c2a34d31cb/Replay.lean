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
+ 45 9
= 90 6
imp 91 15
all 92
imp 93 15
= 83 0
imp 95 15
all 96
imp 97 15
imp 94 98
imp 98 94
imp 100 15
imp 99 101
imp 102 15
imp 89 103
imp 87 104
imp 81 105
imp 75 106
imp 57 107
imp 38 108
all 109
all 110
all 111
all 112
all 113
all 114"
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
= 224 225
imp 557 83
all 558
imp 559 83
= 117 20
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
= 116 20
s 350
+ 575 0
= 576 54
imp 577 83
all 578
imp 579 83
= 225 0
imp 580 581
imp 555 582
= 149 54
imp 584 83
all 585
imp 586 83
imp 587 93
imp 555 588
all 589
imp 475 269
imp 110 591
spec 194 8 567
spec 592 0 593
imp 219 83
spec 331 0 567
spec 330 8 596
+ 54 20
s 598
+ 599 0
= 600 598
imp 601 83
all 602
imp 603 83
spec 161 513 567
+ 148 9
+ 606 0
= 607 598
imp 608 83
all 609
imp 610 83
= 600 606
imp 612 83
all 613
imp 614 83
+ 54 101
s 616
+ 617 0
+ 246 148
= 618 619
imp 620 83
all 621
imp 622 83
+ 619 0
= 624 8
imp 625 83
all 626
imp 627 83
= 618 8
imp 629 83
all 630
imp 631 83
imp 628 632
imp 623 633
+ 54 116
s 635
+ 636 0
= 637 20
imp 638 83
all 639
imp 640 83
= 637 8
imp 642 83
all 643
imp 644 83
imp 97 645
imp 641 646
all 647
+ 9 173
s 513
spec 114 650 567
spec 648 649 651
spec 634 513 652
+ 650 0
= 654 649
spec 613 0 567
+ 599 8
= 657 0
* 54 8
s 54
+ 659 660
+ 55 661
= 0 606
= 606 0
+ 659 54
+ 51 665
* 1 8
+ 667 54
+ 55 668
+ 666 669
+ 665 668
= 671 661
+ 1 54
= 673 54
* 54 20
+ 675 54
+ 343 54
+ 676 677
+ 675 660
= 678 679
+ 51 676
+ 55 677
+ 681 682
+ 55 679
= 683 684
imp 680 685
imp 674 686
* 54 101
+ 688 54
* 1 101
+ 690 54
+ 689 691
= 692 8
+ 51 689
+ 55 691
+ 694 695
+ 55 8
= 696 697
imp 693 698
imp 674 699
all 700
= 673 20
* 54 116
+ 703 54
* 1 116
+ 705 54
+ 704 706
= 707 8
+ 51 704
+ 55 706
+ 709 710
= 711 360
imp 708 712
imp 702 713
all 714
all 715
* 54 225
+ 717 54
+ 718 101
= 719 8
+ 51 718
+ 55 101
+ 721 722
= 723 360
imp 720 724
imp 702 725
all 726
all 727
all 728
+ 51 116
+ 730 722
= 731 360
imp 354 732
imp 702 733
all 734
all 735
all 736
all 737
+ 1 225
= 739 20
+ 730 358
= 741 360
imp 354 742
imp 740 743
all 744
all 745
all 746
all 747
all 748
spec 369 1 567
spec 749 54 750
spec 738 665 751
spec 729 668 752
spec 716 54 753
spec 701 661 754
spec 687 0 755
spec 6 54 567
mp 674 756 757
+ 54 54
= 759 660
+ 54 1
= 761 54
+ 55 54
+ 51 54
+ 763 764
+ 55 660
= 765 766
imp 760 767
imp 762 768
= 759 8
= 765 697
imp 770 771
imp 762 772
all 773
= 761 20
= 765 360
imp 770 776
imp 775 777
all 778
all 779
= 616 8
+ 51 101
+ 763 782
= 783 360
imp 781 784
imp 775 785
all 786
all 787
all 788
+ 55 116
+ 790 782
= 791 360
imp 354 792
imp 775 793
all 794
all 795
all 796
all 797
+ 54 225
= 799 20
+ 790 358
= 801 360
imp 354 802
imp 800 803
all 804
all 805
all 806
all 807
all 808
spec 369 54 567
spec 809 1 810
spec 798 54 811
spec 789 54 812
spec 780 54 813
spec 774 660 814
spec 769 8 815
spec 3 54 567
mp 762 816 817
= 759 0
s 761
= 820 173
refl 820
law 822
subst 821 761 54 817 823
addS 54 1
law 825
subst 819 820 660 824 826
mp 760 818 827
mp 672 758 828
= 173 669
= 9 666
+ 667 676
= 148 832
= 9 0
+ 832 0
= 606 835
imp 834 836
imp 833 837
= 246 8
= 148 0
= 619 11
imp 840 841
imp 839 842
all 843
= 223 8
+ 223 20
= 846 11
imp 269 847
imp 845 848
all 849
all 850
spec 339 9 567
spec 851 173 852
spec 844 666 853
spec 838 669 854
= 598 0
+ 51 668
+ 659 1
+ 51 858
+ 857 859
+ 668 858
= 861 665
+ 1 1
= 863 1
+ 675 1
+ 677 865
= 866 676
+ 51 677
+ 51 865
+ 868 869
= 870 681
imp 867 871
imp 864 872
+ 688 1
+ 691 874
= 875 8
+ 51 691
+ 51 874
+ 877 878
+ 51 8
= 879 880
imp 876 881
imp 864 882
all 883
= 863 20
+ 703 1
+ 706 886
= 887 8
+ 51 706
+ 51 886
+ 889 890
= 891 360
imp 888 892
imp 885 893
all 894
all 895
* 1 225
+ 897 54
+ 898 101
= 899 8
+ 51 898
+ 901 782
= 902 360
imp 900 903
imp 885 904
all 905
all 906
all 907
+ 730 782
= 909 360
imp 354 910
imp 885 911
all 912
all 913
all 914
all 915
spec 749 1 750
spec 916 668 917
spec 908 858 918
spec 896 1 919
spec 884 665 920
spec 873 0 921
spec 3 1 567
mp 864 922 923
+ 55 1
+ 764 925
= 926 763
imp 762 927
imp 674 928
= 761 8
= 926 697
imp 930 931
imp 674 932
all 933
= 926 360
imp 930 935
imp 702 936
all 937
all 938
+ 764 722
= 940 360
imp 781 941
imp 702 942
all 943
all 944
all 945
spec 738 54 751
spec 946 1 947
spec 939 54 948
spec 934 54 949
spec 929 8 950
mp 674 951 757
mp 762 952 817
mp 862 924 953
= 8 859
= 54 857
+ 667 677
= 54 957
+ 957 0
= 598 959
imp 269 960
imp 958 961
= 54 8
= 101 0
= 616 11
imp 964 965
imp 963 966
all 967
= 598 11
imp 269 969
imp 963 970
all 971
all 972
spec 339 54 567
spec 973 8 974
spec 968 857 975
spec 962 859 976
= 54 668
= 54 0
+ 667 0
= 54 980
imp 979 981
spec 348 0 567
spec 347 54 983
spec 982 668 984
= 54 54
= 54 344
imp 979 987
+ 690 0
= 8 989
imp 93 990
all 991
spec 348 8 567
spec 992 54 993
spec 988 54 994
refl 54
law 996
mp 986 995 997
mp 978 985 998
mp 956 977 999
+ 667 865
= 0 1001
= 1001 0
+ 1 8
spec 6 8 567
+ 1 858
+ 1 865
= 1007 5
= 865 0
+ 8 1
add0 8
law 1011
= 865 2
spec 56 8 567
refl 858
law 1015
subst 1013 659 8 1014 1016
subst 1009 1010 8 1012 1017
refl 1006
law 1019
subst 1008 858 8 1018 1020
+ 0 865
= 1001 1022
spec 52 0 567
refl 859
law 1025
subst 1023 51 1 1024 1026
subst 1003 1006 1004 1021 1027
subst 1003 1004 8 1005 1028
subst 1002 859 8 1029 1026
mp 955 1000 1030
subst 856 860 666 954 1031
spec 341 8 567
subst 840 513 666 1032 1033
mp 831 855 1034
= 513 0
+ 667 1
+ 55 1037
+ 857 1038
+ 668 1037
= 1040 668
+ 343 1
+ 677 1042
= 1043 677
+ 55 1042
+ 868 1045
= 1046 682
imp 1044 1047
imp 674 1048
+ 690 1
+ 691 1050
= 1051 8
+ 55 1050
+ 877 1053
= 1054 697
imp 1052 1055
imp 674 1056
all 1057
+ 705 1
+ 706 1059
= 1060 8
+ 55 1059
+ 889 1062
= 1063 360
imp 1061 1064
imp 702 1065
all 1066
all 1067
+ 901 722
= 1069 360
imp 900 1070
imp 702 1071
all 1072
all 1073
all 1074
spec 738 668 751
spec 1075 1037 1076
spec 1068 54 1077
spec 1058 668 1078
spec 1049 0 1079
mp 674 1080 757
+ 51 1
+ 764 1082
= 1083 764
imp 762 1084
imp 864 1085
= 1083 880
imp 930 1087
imp 864 1088
all 1089
= 1083 360
imp 930 1091
imp 885 1092
all 1093
all 1094
+ 764 782
= 1096 360
imp 781 1097
imp 885 1098
all 1099
all 1100
all 1101
spec 916 54 917
spec 1102 1 1103
spec 1095 1 1104
spec 1090 54 1105
spec 1086 8 1106
mp 864 1107 923
mp 762 1108 817
mp 1041 1081 1109
= 0 1038
= 513 959
imp 93 1112
imp 958 1113
spec 973 0 974
spec 972 857 1115
spec 1114 1038 1116
mp 956 1117 999
+ 659 1042
= 0 1119
= 1119 0
add0 0
law 1122
+ 0 1037
+ 8 1042
= 1125 11
= 1042 0
add0 1
law 1128
= 1042 2
spec 52 8 567
refl 1037
law 1132
subst 1130 667 1 1131 1133
subst 1127 863 1 1129 1134
refl 1124
law 1136
subst 1126 1037 1 1135 1137
+ 0 1042
= 1119 1139
spec 56 0 567
refl 1038
law 1142
subst 1140 55 0 1141 1143
subst 1121 1124 2 1138 1144
subst 1121 2 0 1123 1145
subst 1120 1038 0 1146 1143
mp 1111 1118 1147
subst 1036 1039 669 1110 1148
spec 341 0 567
subst 834 209 669 1149 1150
mp 830 1035 1151
subst 664 670 662 829 1152
refl 649
law 1154
subst 663 649 662 1153 1155
+ 51 661
+ 1157 1038
+ 661 1037
= 1159 661
+ 679 1042
= 1161 679
+ 51 679
+ 1163 1045
= 1164 684
imp 1162 1165
imp 674 1166
+ 688 660
+ 1168 1050
= 1169 8
+ 51 1168
+ 1171 1053
= 1172 697
imp 1170 1173
imp 674 1174
all 1175
+ 703 660
+ 1177 1059
= 1178 8
+ 51 1177
+ 1180 1062
= 1181 360
imp 1179 1182
imp 702 1183
all 1184
all 1185
+ 717 660
+ 1187 101
= 1188 8
+ 51 1187
+ 1190 722
= 1191 360
imp 1189 1192
imp 702 1193
all 1194
all 1195
all 1196
spec 738 661 751
spec 1197 1037 1198
spec 1186 54 1199
spec 1176 661 1200
spec 1167 0 1201
mp 674 1202 757
+ 660 1
= 1204 660
+ 766 1082
= 1206 766
imp 1205 1207
imp 762 1208
= 1204 8
= 1206 697
imp 1210 1211
imp 762 1212
all 1213
= 1206 360
imp 1210 1215
imp 775 1216
all 1217
all 1218
+ 660 101
= 1220 8
+ 766 782
= 1222 360
imp 1221 1223
imp 775 1224
all 1225
all 1226
all 1227
spec 798 660 811
spec 1228 1 1229
spec 1219 54 1230
spec 1214 660 1231
spec 1209 8 1232
mp 762 1233 817
spec 3 660 567
mp 1205 1234 1235
mp 1160 1203 1236
= 650 1157
+ 667 679
= 599 1239
+ 1239 0
= 657 1241
imp 93 1242
imp 1240 1243
= 617 8
+ 617 20
= 1246 11
imp 269 1247
imp 1245 1248
all 1249
= 636 8
+ 636 20
= 1252 11
imp 269 1253
imp 1251 1254
all 1255
all 1256
spec 339 650 567
spec 1257 0 1258
spec 1250 1157 1259
spec 1244 1038 1260
= 599 0
+ 54 513
+ 54 598
= 1264 0
+ 857 666
+ 668 665
= 1267 661
+ 677 676
= 1269 679
+ 868 681
= 1271 1163
imp 1270 1272
imp 864 1273
+ 691 689
= 1275 8
+ 877 694
= 1277 880
imp 1276 1278
imp 864 1279
all 1280
+ 706 704
= 1282 8
+ 889 709
= 1284 360
imp 1283 1285
imp 885 1286
all 1287
all 1288
spec 908 665 918
spec 1289 1 1290
spec 1281 661 1291
spec 1274 0 1292
mp 864 1293 923
+ 764 763
= 1295 766
imp 760 1296
imp 674 1297
= 1295 697
imp 770 1299
imp 674 1300
all 1301
= 1295 360
imp 770 1303
imp 702 1304
all 1305
all 1306
spec 946 54 947
spec 1307 54 1308
spec 1302 660 1309
spec 1298 8 1310
mp 674 1311 757
mp 760 1312 827
mp 1268 1294 1313
= 513 666
= 1264 959
imp 856 1316
imp 958 1317
= 616 0
+ 54 616
= 1320 11
imp 1319 1321
imp 963 1322
all 1323
spec 973 513 974
spec 1324 857 1325
spec 1318 666 1326
mp 956 1327 999
mp 1315 1328 1032
subst 1265 1266 1157 1314 1329
spec 341 513 567
subst 1262 1263 1157 1330 1331
mp 1238 1261 1332
mp 1111 1333 1147
subst 658 1158 662 1237 1334
subst 658 662 649 1156 1335
mp 655 656 1336
intro 1337
mp 615 653 1338
= 247 54
imp 1340 83
all 1341
imp 1342 83
= 624 513
imp 1344 83
all 1345
imp 1346 83
imp 166 1347
imp 1343 1348
= 224 54
imp 1350 83
all 1351
imp 1352 83
+ 846 0
= 1354 513
imp 1355 83
all 1356
imp 1357 83
imp 97 1358
imp 1353 1359
all 1360
= 569 101
imp 1362 83
all 1363
imp 1364 83
+ 226 20
+ 1366 0
= 1367 124
imp 1368 83
all 1369
imp 1370 83
imp 97 1371
imp 1365 1372
all 1373
all 1374
spec 133 9 567
spec 1375 54 1376
spec 1361 173 1377
spec 1349 8 1378
mp 587 1379 567
mp 219 1380 567
mp 611 1339 1381
mp 604 605 1382
intro 1383
mp 595 597 1384
mp 97 594 1385
= 247 8
imp 1387 83
all 1388
imp 1389 83
imp 1390 83
imp 1391 475
spec 331 8 567
spec 1392 0 1393
s 1004
+ 1395 0
= 1396 1004
imp 1397 83
all 1398
imp 1399 83
spec 161 5 567
+ 8 148
+ 1402 0
= 1403 1004
imp 1404 83
all 1405
imp 1406 83
= 1396 1402
imp 1408 83
all 1409
imp 1410 83
+ 1 20
s 1412
+ 1413 0
+ 20 246
= 1414 1415
imp 1416 83
all 1417
imp 1418 83
+ 1415 0
= 1420 8
imp 1421 83
all 1422
imp 1423 83
= 1414 8
imp 1425 83
all 1426
imp 1427 83
imp 1424 1428
imp 1419 1429
+ 1 101
s 1431
+ 1432 0
= 1433 20
imp 1434 83
all 1435
imp 1436 83
= 1433 8
imp 1438 83
all 1439
imp 1440 83
imp 97 1441
imp 1437 1442
all 1443
+ 0 9
s 5
spec 114 1446 567
spec 1444 1445 1447
spec 1430 5 1448
+ 1446 8
= 1450 1445
spec 1409 8 567
+ 1395 20
= 1453 0
+ 55 665
= 0 1402
= 1402 0
+ 1038 666
+ 1037 665
= 1459 665
+ 1042 676
= 1461 676
+ 1045 681
+ 55 676
= 1463 1464
imp 1462 1465
imp 762 1466
+ 1050 689
= 1468 8
+ 1053 694
= 1470 697
imp 1469 1471
imp 762 1472
all 1473
+ 1059 704
= 1475 8
+ 1062 709
= 1477 360
imp 1476 1478
imp 775 1479
all 1480
all 1481
+ 897 1
+ 1483 101
= 1484 8
+ 55 1483
+ 1486 782
= 1487 360
imp 1485 1488
imp 775 1489
all 1490
all 1491
all 1492
spec 798 1037 811
spec 1493 665 1494
spec 1482 54 1495
spec 1474 665 1496
spec 1467 0 1497
mp 762 1498 817
+ 1082 763
= 1500 763
imp 674 1501
imp 674 1502
= 673 8
= 1500 697
imp 1504 1505
imp 674 1506
all 1507
= 1500 360
imp 1504 1509
imp 702 1510
all 1511
all 1512
= 1431 8
+ 1082 722
= 1515 360
imp 1514 1516
imp 702 1517
all 1518
all 1519
all 1520
spec 738 1 751
spec 1521 54 1522
spec 1513 54 1523
spec 1508 54 1524
spec 1503 8 1525
mp 674 1526 757
mp 674 1527 757
mp 1460 1499 1528
= 8 1119
+ 1119 0
= 1402 1531
imp 840 1532
imp 1530 1533
= 246 0
= 1415 11
imp 1535 1536
imp 40 1537
all 1538
spec 339 0 567
spec 338 9 1540
spec 1539 1038 1541
spec 1534 666 1542
mp 1111 1543 1147
mp 831 1544 1034
subst 1457 1458 1455 1529 1545
refl 1445
law 1547
subst 1456 1445 1455 1546 1548
+ 669 859
+ 682 869
= 1551 1464
imp 867 1552
imp 762 1553
+ 695 878
= 1555 697
imp 876 1556
imp 762 1557
all 1558
+ 710 890
= 1560 360
imp 888 1561
imp 775 1562
all 1563
all 1564
+ 55 898
+ 1566 782
= 1567 360
imp 900 1568
imp 775 1569
all 1570
all 1571
all 1572
spec 798 668 811
spec 1573 858 1574
spec 1565 54 1575
spec 1559 665 1576
spec 1554 0 1577
mp 762 1578 817
mp 862 1579 953
= 1446 669
+ 659 677
= 1395 1582
+ 1582 0
= 1453 1584
imp 269 1585
imp 1583 1586
= 1413 8
+ 1413 101
= 1589 11
imp 964 1590
imp 1588 1591
all 1592
= 1432 8
+ 1432 20
= 1595 11
imp 269 1596
imp 1594 1597
all 1598
all 1599
spec 339 1446 567
spec 1600 8 1601
spec 1593 669 1602
spec 1587 859 1603
= 1395 0
+ 54 5
+ 54 1004
= 1607 0
= 5 1038
= 1004 0
= 1607 959
imp 1610 1611
imp 958 1612
= 1412 0
+ 54 1412
= 1615 11
imp 1614 1616
imp 963 1617
all 1618
spec 973 5 974
spec 1619 857 1620
spec 1613 1038 1621
mp 956 1622 999
+ 51 1037
+ 1624 1038
+ 1037 1037
= 1626 1037
+ 1042 1042
= 1628 1042
+ 51 1042
+ 1630 1045
= 1631 1045
imp 1629 1632
imp 674 1633
+ 1050 1050
= 1635 8
+ 51 1050
+ 1637 1053
= 1638 697
imp 1636 1639
imp 674 1640
all 1641
+ 1059 1059
= 1643 8
+ 51 1059
+ 1645 1062
= 1646 360
imp 1644 1647
imp 702 1648
all 1649
all 1650
+ 51 1483
+ 1652 722
= 1653 360
imp 1485 1654
imp 702 1655
all 1656
all 1657
all 1658
spec 738 1037 751
spec 1659 1037 1660
spec 1651 54 1661
spec 1642 1037 1662
spec 1634 0 1663
mp 674 1664 757
+ 1082 1082
= 1666 1082
imp 864 1667
imp 864 1668
= 863 8
= 1666 880
imp 1670 1671
imp 864 1672
all 1673
= 1666 360
imp 1670 1675
imp 885 1676
all 1677
all 1678
+ 1082 782
= 1680 360
imp 1514 1681
imp 885 1682
all 1683
all 1684
all 1685
spec 916 1 917
spec 1686 1 1687
spec 1679 1 1688
spec 1674 1 1689
spec 1669 8 1690
mp 864 1691 923
mp 864 1692 923
mp 1627 1665 1693
= 1 1624
+ 667 1042
= 1 1696
+ 1696 0
= 1004 1698
imp 93 1699
imp 1697 1700
= 1 8
= 1412 11
imp 269 1703
imp 1702 1704
all 1705
all 1706
spec 339 1 567
spec 1707 0 1708
spec 1706 1624 1709
spec 1701 1038 1710
= 1 1037
= 1 0
= 1 980
imp 1713 1714
spec 347 1 983
spec 1715 1037 1716
= 1 1
= 1 344
imp 1713 1719
spec 992 1 993
spec 1720 1 1721
refl 1
law 1723
mp 1718 1722 1724
mp 1712 1717 1725
mp 1695 1711 1726
mp 1111 1727 1147
subst 1610 1625 1038 1694 1728
mp 1609 1623 1729
subst 1608 1039 669 1110 1730
spec 341 5 567
subst 1605 1606 669 1731 1732
mp 1581 1604 1733
mp 955 1734 1030
subst 1454 1550 1455 1580 1735
subst 1454 1455 1445 1549 1736
mp 1451 1452 1737
intro 1738
mp 1411 1449 1739
= 28 1
imp 1741 83
all 1742
imp 1743 83
= 1420 1004
imp 1745 83
all 1746
imp 1747 83
imp 1390 1748
imp 1744 1749
+ 333 0
= 1751 1004
imp 1752 83
all 1753
imp 1754 83
imp 97 1755
imp 547 1756
all 1757
spec 133 0 567
spec 132 1 1759
spec 1758 9 1760
spec 1750 0 1761
mp 555 1762 567
mp 166 1763 567
mp 1407 1740 1764
mp 1400 1401 1765
intro 1766
mp 329 1394 1767
mp 184 1386 1768
intro 1769
intro 1770
gen 1771
gen 1772
spec 590 116 1773
spec 583 20 1774
mp 547 1775 567
mp 573 1776 567
mp 574 567 1777
intro 1778
dne 1779
intro 1780
imp 213 83
= 10 54
imp 1783 83
all 1784
imp 1785 83
imp 1782 1786
spec 221 54 567
spec 1787 116 1788
mp 568 1789 567
mp 573 1781 1790
mp 560 567 1791
intro 1792
= 516 8
imp 1794 83
all 1795
imp 1796 83
= 569 350
imp 1798 83
all 1799
imp 1800 83
imp 509 1801
imp 1797 1802
= 209 350
v n7
= 149 1805
imp 1806 83
all 1807
imp 1808 83
imp 1804 1809
imp 97 1810
all 1811
imp 433 291
imp 97 1813
all 1814
all 1815
imp 106 83
= 117 8
imp 1818 83
all 1819
imp 1820 83
imp 1821 83
imp 1822 413
spec 221 20 567
spec 1823 8 1824
+ 8 101
+ 1826 20
s 1827
+ 1828 0
= 1829 1827
imp 1830 83
all 1831
imp 1832 83
+ 45 8
spec 161 1834 567
+ 20 513
+ 1836 101
+ 1837 0
= 1838 1827
imp 1839 83
all 1840
imp 1841 83
= 1829 1837
imp 1843 83
all 1844
imp 1845 83
+ 20 116
+ 1847 101
s 1848
+ 1849 0
+ 101 598
+ 1851 116
= 1850 1852
imp 1853 83
all 1854
imp 1855 83
+ 1852 0
= 1857 8
imp 1858 83
all 1859
imp 1860 83
= 1850 8
imp 1862 83
all 1863
imp 1864 83
imp 1861 1865
imp 1856 1866
+ 101 225
+ 1868 116
s 1869
+ 1870 0
= 1871 20
imp 1872 83
all 1873
imp 1874 83
= 1871 8
imp 1876 83
all 1877
imp 1878 83
imp 97 1879
imp 1875 1880
all 1881
+ 8 209
+ 1883 20
s 1834
spec 114 1885 567
spec 1882 1884 1886
spec 1867 1834 1887
+ 1885 1
= 1889 1884
spec 1844 1 567
+ 1828 1
= 1892 0
+ 659 676
+ 55 1894
= 0 1837
= 1837 0
+ 55 1582
+ 51 1001
+ 1898 1899
+ 1582 1001
= 1901 1894
+ 675 691
+ 343 874
+ 1903 1904
+ 675 689
= 1905 1906
+ 55 1903
+ 51 1904
+ 1908 1909
+ 55 1906
= 1910 1911
imp 1907 1912
imp 762 1913
+ 688 706
+ 690 886
+ 1915 1916
= 1917 8
+ 55 1915
+ 51 1916
+ 1919 1920
= 1921 697
imp 1918 1922
imp 762 1923
all 1924
+ 703 898
+ 717 1
+ 705 1927
+ 1926 1928
= 1929 8
+ 55 1926
+ 51 1928
+ 1931 1932
= 1933 360
imp 1930 1934
imp 775 1935
all 1936
all 1937
* 1 350
+ 1939 54
+ 717 1940
+ 1941 101
= 1942 8
+ 55 1941
+ 1944 782
= 1945 360
imp 1943 1946
imp 775 1947
all 1948
all 1949
all 1950
spec 798 1582 811
spec 1951 1001 1952
spec 1938 54 1953
spec 1925 1894 1954
spec 1914 0 1955
mp 762 1956 817
= 875 689
+ 55 689
= 1555 1959
imp 1958 1960
imp 762 1961
= 1560 697
imp 888 1963
imp 762 1964
all 1965
+ 898 1927
= 1967 8
+ 51 1927
+ 1566 1969
= 1970 360
imp 1968 1971
imp 775 1972
all 1973
all 1974
+ 1940 101
= 1976 8
+ 55 1940
+ 1978 782
= 1979 360
imp 1977 1980
imp 775 1981
all 1982
all 1983
all 1984
spec 798 677 811
spec 1985 865 1986
spec 1975 54 1987
spec 1966 676 1988
spec 1962 8 1989
mp 762 1990 817
spec 929 20 950
mp 674 1992 757
mp 762 1993 817
mp 867 1991 1994
mp 1902 1957 1995
= 20 1899
= 1883 1898
+ 659 1903
= 1836 1999
+ 1999 0
= 1837 2001
imp 964 2002
imp 2000 2003
= 1851 8
= 116 0
= 1852 11
imp 2006 2007
imp 2005 2008
all 2009
+ 116 616
= 2011 8
+ 2011 20
= 2013 11
imp 269 2014
imp 2012 2015
all 2016
all 2017
spec 339 1883 567
spec 2018 20 2019
spec 2010 1898 2020
spec 2004 1899 2021
= 1836 0
+ 51 1119
+ 55 957
+ 2024 2025
+ 1119 957
= 2027 1582
+ 675 1050
+ 343 691
+ 2029 2030
= 2031 1903
+ 51 2029
+ 55 2030
+ 2033 2034
= 2035 1908
imp 2032 2036
imp 674 2037
+ 688 1059
+ 690 706
+ 2039 2040
= 2041 8
+ 51 2039
+ 55 2040
+ 2043 2044
= 2045 697
imp 2042 2046
imp 674 2047
all 2048
+ 703 1483
+ 705 898
+ 2050 2051
= 2052 8
+ 51 2050
+ 55 2051
+ 2054 2055
= 2056 360
imp 2053 2057
imp 702 2058
all 2059
all 2060
+ 1939 1
+ 717 2062
+ 2063 101
= 2064 8
+ 51 2063
+ 2066 722
= 2067 360
imp 2065 2068
imp 702 2069
all 2070
all 2071
all 2072
spec 738 1119 751
spec 2073 957 2074
spec 2061 54 2075
spec 2049 1582 2076
spec 2038 0 2077
mp 674 2078 757
+ 1042 677
= 2080 677
+ 1050 691
= 2082 691
+ 1053 877
= 2084 695
imp 2083 2085
imp 762 2086
+ 1059 706
= 2088 8
+ 1062 889
= 2090 697
imp 2089 2091
imp 762 2092
all 2093
+ 1483 898
= 2095 8
+ 1486 901
= 2097 360
imp 2096 2098
imp 775 2099
all 2100
all 2101
+ 2062 101
= 2103 8
+ 55 2062
+ 2105 782
= 2106 360
imp 2104 2107
imp 775 2108
all 2109
all 2110
all 2111
spec 798 1042 811
spec 2112 677 2113
spec 2102 54 2114
spec 2094 677 2115
spec 2087 8 2116
mp 762 2117 817
+ 1082 764
= 2119 764
imp 674 2120
imp 864 2121
= 2119 880
imp 1504 2123
imp 864 2124
all 2125
= 2119 360
imp 1504 2127
imp 885 2128
all 2129
all 2130
spec 1686 54 1687
spec 2131 1 2132
spec 2126 54 2133
spec 2122 20 2134
mp 864 2135 923
mp 674 2136 757
mp 2081 2118 2137
mp 2028 2079 2138
= 209 2025
= 8 2024
+ 667 2029
= 20 2142
+ 2142 0
= 1836 2144
imp 1036 2145
imp 2143 2146
= 1851 11
imp 856 2148
imp 268 2149
all 2150
= 116 8
= 122 11
imp 269 2153
imp 2152 2154
all 2155
all 2156
spec 339 8 567
spec 2157 209 2158
spec 2151 2024 2159
spec 2147 2025 2160
= 0 2142
= 2142 0
+ 1 1119
+ 1 2029
= 2165 5
= 2029 0
+ 20 1050
= 2168 28
= 1050 0
= 1050 2
spec 52 20 567
refl 1042
law 2173
subst 2171 343 1 2172 2174
subst 2170 863 1 1129 2175
refl 1125
law 2177
subst 2169 1042 1 2176 2178
+ 0 1050
= 2029 2180
refl 1119
law 2182
subst 2181 659 8 1014 2183
subst 2167 1125 1010 2179 2184
subst 2167 1010 8 1012 2185
refl 2164
law 2187
subst 2166 1119 8 2186 2188
+ 0 2029
= 2142 2190
refl 2024
law 2192
subst 2191 51 1 1024 2193
subst 2163 2164 1004 2189 2194
subst 2163 1004 8 1005 2195
subst 2162 2024 8 2196 2193
mp 2141 2161 2197
+ 51 957
+ 55 1696
+ 2199 2200
+ 957 1696
= 2202 957
+ 343 1050
+ 2030 2204
= 2205 2030
+ 51 2030
+ 55 2204
+ 2207 2208
= 2209 2034
imp 2206 2210
imp 674 2211
+ 690 1059
+ 2040 2213
= 2214 8
+ 51 2040
+ 55 2213
+ 2216 2217
= 2218 697
imp 2215 2219
imp 674 2220
all 2221
+ 705 1483
+ 2051 2223
= 2224 8
+ 51 2051
+ 55 2223
+ 2226 2227
= 2228 360
imp 2225 2229
imp 702 2230
all 2231
all 2232
+ 897 1940
+ 2234 101
= 2235 8
+ 51 2234
+ 2237 722
= 2238 360
imp 2236 2239
imp 702 2240
all 2241
all 2242
all 2243
spec 738 957 751
spec 2244 1696 2245
spec 2233 54 2246
spec 2222 957 2247
spec 2212 0 2248
mp 674 2249 757
= 1051 691
+ 877 1637
= 2252 877
imp 2251 2253
imp 864 2254
+ 889 1645
= 2256 880
imp 1061 2257
imp 864 2258
all 2259
+ 898 1483
= 2261 8
+ 901 1652
= 2263 360
imp 2262 2264
imp 885 2265
all 2266
all 2267
+ 51 1940
+ 2269 782
= 2270 360
imp 1977 2271
imp 885 2272
all 2273
all 2274
all 2275
spec 916 677 917
spec 2276 1042 2277
spec 2268 1 2278
spec 2260 677 2279
spec 2255 8 2280
mp 864 2281 923
spec 1086 20 1106
mp 864 2283 923
mp 762 2284 817
mp 1044 2282 2285
mp 2203 2250 2286
= 0 2200
= 54 2199
+ 667 2030
= 54 2290
+ 2290 0
= 513 2292
imp 93 2293
imp 2291 2294
spec 972 2199 1115
spec 2295 2200 2296
spec 982 957 984
= 54 677
spec 988 677 994
= 54 989
imp 979 2301
+ 705 0
= 8 2303
imp 93 2304
all 2305
spec 348 20 567
spec 2306 54 2307
spec 2302 54 2308
mp 986 2309 997
mp 2299 2300 2310
mp 958 2298 2311
mp 2289 2297 2312
+ 659 2204
= 0 2314
= 2314 0
+ 0 1696
+ 8 2204
= 2318 11
= 2204 0
+ 1 1042
+ 1 1050
= 2322 5
refl 2321
law 2324
subst 2323 1042 1 2176 2325
= 2204 2180
refl 1696
law 2328
subst 2327 667 1 1131 2329
subst 2320 2321 863 2326 2330
subst 2320 863 1 1129 2331
refl 2317
law 2333
subst 2319 1696 1 2332 2334
+ 0 2204
= 2314 2336
refl 2200
law 2338
subst 2337 55 0 1141 2339
subst 2316 2317 2 2335 2340
subst 2316 2 0 1123 2341
subst 2315 2200 0 2342 2339
mp 2288 2313 2343
subst 1036 2201 2025 2287 2344
mp 2140 2198 2345
subst 2023 2026 1898 2139 2346
mp 1998 2022 2347
+ 667 1904
= 0 2349
= 2349 0
spec 6 20 567
+ 1 1001
+ 1 1904
= 2354 5
= 1904 0
+ 1 874
= 2357 5
= 874 0
+ 20 1
add0 20
law 2361
= 874 2
spec 56 20 567
refl 865
law 2365
subst 2363 675 20 2364 2366
subst 2359 2360 20 2362 2367
refl 1007
law 2369
subst 2358 865 20 2368 2370
+ 0 874
= 1904 2372
refl 1001
law 2374
subst 2373 667 1 1131 2375
subst 2356 1007 1412 2371 2376
subst 2356 1412 20 2352 2377
refl 2353
law 2379
subst 2355 1001 20 2378 2380
+ 0 1904
= 2349 2382
refl 1899
law 2384
subst 2383 51 1 1024 2385
subst 2351 2353 1412 2381 2386
subst 2351 1412 20 2352 2387
subst 2350 1899 20 2388 2385
mp 1997 2348 2389
subst 1897 1900 1895 1996 2390
refl 1884
law 2392
subst 1896 1884 1895 2391 2393
+ 51 1696
+ 1895 2395
+ 1894 1696
= 2397 1894
+ 1906 2204
= 2399 1906
+ 51 2204
+ 1911 2401
= 2402 1911
imp 2400 2403
imp 762 2404
+ 688 704
+ 2406 2213
= 2407 8
+ 55 2406
+ 51 2213
+ 2409 2410
= 2411 697
imp 2408 2412
imp 762 2413
all 2414
+ 703 718
+ 2416 2223
= 2417 8
+ 55 2416
+ 51 2223
+ 2419 2420
= 2421 360
imp 2418 2422
imp 775 2423
all 2424
all 2425
* 54 350
+ 2427 54
+ 717 2428
+ 2429 101
= 2430 8
+ 55 2429
+ 2432 782
= 2433 360
imp 2431 2434
imp 775 2435
all 2436
all 2437
all 2438
spec 798 1894 811
spec 2439 1696 2440
spec 2426 54 2441
spec 2415 1894 2442
spec 2405 0 2443
mp 762 2444 817
+ 676 1042
= 2446 676
+ 689 1050
= 2448 689
+ 1959 1637
= 2450 1959
imp 2449 2451
imp 762 2452
+ 704 1059
= 2454 8
+ 55 704
+ 2456 1645
= 2457 697
imp 2455 2458
imp 762 2459
all 2460
+ 718 1483
= 2462 8
+ 55 718
+ 2464 1652
= 2465 360
imp 2463 2466
imp 775 2467
all 2468
all 2469
+ 2428 101
= 2471 8
+ 55 2428
+ 2473 782
= 2474 360
imp 2472 2475
imp 775 2476
all 2477
all 2478
all 2479
spec 798 676 811
spec 2480 1042 2481
spec 2470 54 2482
spec 2461 676 2483
spec 2453 8 2484
mp 762 2485 817
+ 763 1082
= 2487 763
imp 762 2488
imp 762 2489
= 2487 697
imp 930 2491
imp 762 2492
all 2493
= 2487 360
imp 930 2495
imp 775 2496
all 2497
all 2498
spec 789 1 812
spec 2499 54 2500
spec 2494 54 2501
spec 2490 20 2502
mp 762 2503 817
mp 762 2504 817
mp 2447 2486 2505
mp 2398 2445 2506
= 1 2395
= 1885 1895
+ 659 1906
= 1828 2510
+ 2510 0
= 1892 2512
imp 1713 2513
imp 2511 2514
= 1849 8
+ 1849 1
= 2517 11
imp 1713 2518
imp 2516 2519
all 2520
= 1870 8
+ 1870 20
= 2523 11
imp 269 2524
imp 2522 2525
all 2526
all 2527
spec 339 1885 567
spec 2528 1 2529
spec 2521 1895 2530
spec 2515 2395 2531
= 1828 0
+ 54 1834
+ 54 1827
= 2535 0
+ 659 865
+ 55 2537
+ 2199 2538
+ 957 2537
= 2540 1894
+ 675 874
+ 2030 2542
= 2543 1906
+ 55 2542
+ 2207 2545
= 2546 1911
imp 2544 2547
imp 674 2548
+ 688 886
+ 2040 2550
= 2551 8
+ 55 2550
+ 2216 2553
= 2554 697
imp 2552 2555
imp 674 2556
all 2557
+ 703 1927
+ 2051 2559
= 2560 8
+ 55 2559
+ 2226 2562
= 2563 360
imp 2561 2564
imp 702 2565
all 2566
all 2567
spec 2244 2537 2245
spec 2568 54 2569
spec 2558 1894 2570
spec 2549 0 2571
mp 674 2572 757
+ 55 874
+ 877 2574
= 2575 1959
imp 1958 2576
imp 674 2577
+ 55 886
+ 889 2579
= 2580 697
imp 888 2581
imp 674 2582
all 2583
+ 55 1927
+ 901 2585
= 2586 360
imp 1968 2587
imp 702 2588
all 2589
all 2590
+ 2269 722
= 2592 360
imp 1977 2593
imp 702 2594
all 2595
all 2596
all 2597
spec 738 677 751
spec 2598 865 2599
spec 2591 54 2600
spec 2584 676 2601
spec 2578 8 2602
mp 674 2603 757
mp 867 2604 1994
mp 2541 2573 2605
= 1834 2538
= 1827 0
= 2535 2292
imp 2608 2609
imp 2291 2610
= 1848 0
+ 54 1848
= 2613 11
imp 2612 2614
imp 963 2615
all 2616
spec 973 1834 974
spec 2617 2199 2618
spec 2611 2538 2619
mp 2289 2620 2312
+ 55 1001
+ 2622 2024
+ 1001 1119
= 2624 2537
+ 1904 2029
= 2626 2542
+ 55 1904
+ 2628 2033
= 2629 2545
imp 2627 2630
imp 762 2631
+ 1916 2039
= 2633 8
+ 55 1916
+ 2635 2043
= 2636 697
imp 2634 2637
imp 762 2638
all 2639
+ 1928 2050
= 2641 8
+ 55 1928
+ 2643 2054
= 2644 360
imp 2642 2645
imp 775 2646
all 2647
all 2648
+ 2427 1
+ 897 2650
+ 2651 101
= 2652 8
+ 55 2651
+ 2654 782
= 2655 360
imp 2653 2656
imp 775 2657
all 2658
all 2659
all 2660
spec 798 1001 811
spec 2661 1119 2662
spec 2649 54 2663
spec 2640 2537 2664
spec 2632 0 2665
mp 762 2666 817
+ 865 1042
= 2668 865
+ 874 1050
= 2670 874
+ 878 1053
= 2672 2574
imp 2671 2673
imp 674 2674
+ 886 1059
= 2676 8
+ 890 1062
= 2678 697
imp 2677 2679
imp 674 2680
all 2681
+ 1927 1483
= 2683 8
+ 1969 1486
= 2685 360
imp 2684 2686
imp 702 2687
all 2688
all 2689
+ 2650 101
= 2691 8
+ 51 2650
+ 2693 722
= 2694 360
imp 2692 2695
imp 702 2696
all 2697
all 2698
all 2699
spec 738 865 751
spec 2700 1042 2701
spec 2690 54 2702
spec 2682 865 2703
spec 2675 8 2704
mp 674 2705 757
+ 925 1082
= 2707 925
imp 864 2708
imp 762 2709
= 2707 697
imp 1670 2711
imp 762 2712
all 2713
= 2707 360
imp 1670 2715
imp 775 2716
all 2717
all 2718
+ 925 782
= 2720 360
imp 1514 2721
imp 775 2722
all 2723
all 2724
all 2725
spec 798 1 811
spec 2726 1 2727
spec 2719 54 2728
spec 2714 1 2729
spec 2710 20 2730
mp 762 2731 817
mp 864 2732 923
mp 2669 2706 2733
mp 2625 2667 2734
= 45 2622
+ 659 1904
= 1826 2737
+ 2737 0
= 1827 2739
imp 269 2740
imp 2738 2741
= 1847 8
= 1848 11
imp 964 2744
imp 2743 2745
all 2746
= 1868 8
+ 1868 20
= 2749 11
imp 269 2750
imp 2748 2751
all 2752
all 2753
spec 339 45 567
spec 2754 8 2755
spec 2747 2622 2756
spec 2742 2024 2757
= 1826 0
+ 2200 1899
+ 1696 1001
= 2761 1001
+ 2204 1904
= 2763 1904
+ 2208 1909
= 2765 2628
imp 2764 2766
imp 762 2767
+ 2213 1916
= 2769 8
+ 2217 1920
= 2771 697
imp 2770 2772
imp 762 2773
all 2774
+ 2223 1928
= 2776 8
+ 2227 1932
= 2778 360
imp 2777 2779
imp 775 2780
all 2781
all 2782
+ 897 2062
+ 2784 101
= 2785 8
+ 55 2784
+ 2787 782
= 2788 360
imp 2786 2789
imp 775 2790
all 2791
all 2792
all 2793
spec 798 1696 811
spec 2794 1001 2795
spec 2783 54 2796
spec 2775 1001 2797
spec 2768 0 2798
mp 762 2799 817
+ 1042 865
= 2801 865
+ 1050 874
= 2803 874
+ 1637 878
= 2805 878
imp 2804 2806
imp 864 2807
+ 1059 886
= 2809 8
+ 1645 890
= 2811 880
imp 2810 2812
imp 864 2813
all 2814
+ 1483 1927
= 2816 8
+ 1652 1969
= 2818 360
imp 2817 2819
imp 885 2820
all 2821
all 2822
+ 51 2062
+ 2824 782
= 2825 360
imp 2104 2826
imp 885 2827
all 2828
all 2829
all 2830
spec 916 1042 917
spec 2831 865 2832
spec 2823 1 2833
spec 2815 865 2834
spec 2808 8 2835
mp 864 2836 923
+ 1082 925
= 2838 925
imp 864 2839
imp 674 2840
= 2838 697
imp 1670 2842
imp 674 2843
all 2844
= 2838 360
imp 1670 2846
imp 702 2847
all 2848
all 2849
spec 1521 1 1522
spec 2850 54 2851
spec 2845 1 2852
spec 2841 20 2853
mp 674 2854 757
mp 864 2855 923
mp 2802 2837 2856
mp 2762 2800 2857
= 8 2314
+ 2314 0
= 1826 2860
imp 964 2861
imp 2859 2862
= 1847 11
imp 2006 2864
imp 40 2865
all 2866
spec 338 20 1540
spec 2867 2200 2868
spec 2863 1899 2869
mp 2288 2870 2343
mp 1997 2871 2389
subst 2759 2760 2622 2858 2872
mp 2736 2758 2873
mp 2141 2874 2197
subst 2608 2623 2538 2735 2875
mp 2607 2621 2876
subst 2536 2539 1895 2606 2877
spec 341 1834 567
subst 2533 2534 1895 2878 2879
mp 2509 2532 2880
spec 1715 1696 1716
= 1 1042
spec 1720 1042 1721
= 1 989
imp 1713 2885
spec 2306 1 2307
spec 2886 1 2887
mp 1718 2888 1724
mp 2883 2884 2889
mp 1697 2882 2890
mp 2508 2881 2891
subst 1893 2396 1895 2507 2892
subst 1893 1895 1884 2394 2893
mp 1890 1891 2894
intro 2895
mp 1846 1888 2896
+ 1836 0
= 2898 1826
imp 2899 83
all 2900
imp 2901 83
+ 1851 0
= 2903 1847
imp 2904 83
all 2905
imp 2906 83
+ 1847 8
= 1857 2908
imp 2909 83
all 2910
imp 2911 83
imp 1821 2912
imp 2907 2913
+ 2011 0
= 2915 1868
imp 2916 83
all 2917
imp 2918 83
+ 2013 0
+ 1868 8
= 2920 2921
imp 2922 83
all 2923
imp 2924 83
imp 97 2925
imp 2919 2926
all 2927
+ 225 635
+ 2929 0
= 2930 101
imp 2931 83
all 2932
imp 2933 83
+ 2929 20
+ 2935 0
= 2936 124
imp 2937 83
all 2938
imp 2939 83
imp 97 2940
imp 2934 2941
all 2942
all 2943
spec 133 1883 567
spec 2944 45 2945
spec 2928 20 2946
spec 2914 8 2947
+ 513 0
= 2949 101
imp 2950 83
all 2951
imp 2952 83
+ 598 0
= 2954 8
imp 2955 83
all 2956
imp 2957 83
= 2903 21
imp 2959 83
all 2960
imp 2961 83
imp 2958 2962
imp 106 2963
= 516 101
imp 2965 83
all 2966
imp 2967 83
+ 225 20
+ 2969 0
= 2970 124
imp 2971 83
all 2972
imp 2973 83
imp 97 2974
imp 2968 2975
all 2976
all 2977
spec 133 8 567
spec 2978 0 2979
spec 131 209 2980
spec 2964 20 2981
mp 97 2982 567
imp 1036 2958
spec 99 209 567
spec 2984 20 2985
mp 433 2986 567
mp 2953 2983 2987
mp 2902 2948 2988
mp 106 2989 567
mp 1842 2897 2990
mp 1833 1835 2991
intro 2992
mp 1817 1825 2993
intro 2994
intro 2995
gen 2996
gen 2997
gen 2998
spec 1816 116 2999
spec 1812 101 3000
spec 1803 8 3001
mp 564 3002 567
mp 514 3003 567
intro 3004
mp 512 567 567
mp 514 3005 3006
mp 560 567 3007
intro 3008
mp 568 1793 3009
intro 3010
dne 3011
intro 3012
= 569 498
imp 3014 83
all 3015
imp 3016 83
+ 1805 54
= 10 3018
imp 3019 83
all 3020
imp 3021 83
+ 3018 54
= 5 3023
imp 3024 83
all 3025
imp 3026 83
imp 3022 3027
+ 20 54
= 10 3029
imp 3030 83
all 3031
imp 3032 83
+ 3029 54
= 5 3034
imp 3035 83
all 3036
imp 3037 83
imp 3033 3038
all 3039
s 3034
+ 3041 0
= 3042 1
imp 3043 83
all 3044
imp 3045 83
imp 3046 83
+ 101 54
+ 3048 54
s 3049
+ 3050 0
= 3051 8
imp 3052 83
all 3053
imp 3054 83
imp 3055 83
= 11 3049
imp 3057 83
all 3058
imp 3059 83
imp 3056 3060
+ 8 54
+ 3062 54
spec 331 3063 567
spec 3061 1 3064
= 209 1
imp 3066 83
all 3067
imp 3068 83
spec 161 1 567
= 209 3041
imp 3071 83
all 3072
imp 3073 83
= 209 3050
imp 3075 83
all 3076
imp 3077 83
imp 3055 213
imp 3078 3079
imp 97 213
imp 436 3081
all 3082
s 3063
spec 114 54 567
spec 3083 3084 3085
spec 3080 1 3086
+ 660 8
+ 54 3088
= 3089 3084
spec 3072 3088 567
+ 660 20
+ 54 3092
= 3093 0
s 660
+ 659 3095
+ 51 3096
= 0 3041
= 3041 0
+ 54 3063
+ 54 3034
= 3101 0
+ 857 1157
+ 668 661
= 3104 3096
+ 677 679
+ 675 3095
= 3106 3107
+ 868 1163
+ 51 3107
= 3109 3110
imp 3108 3111
imp 864 3112
+ 691 1168
= 3114 8
+ 877 1171
= 3116 880
imp 3115 3117
imp 864 3118
all 3119
+ 706 1177
= 3121 8
+ 889 1180
= 3123 360
imp 3122 3124
imp 885 3125
all 3126
all 3127
spec 908 661 918
spec 3128 1 3129
spec 3120 3096 3130
spec 3113 0 3131
mp 864 3132 923
+ 54 660
= 3134 3095
+ 764 766
+ 55 3095
= 3136 3137
imp 3135 3138
imp 674 3139
= 3134 8
= 3136 697
imp 3141 3142
imp 674 3143
all 3144
= 3136 360
imp 3141 3146
imp 702 3147
all 3148
all 3149
spec 946 660 947
spec 3150 54 3151
spec 3145 3095 3152
spec 3140 8 3153
mp 674 3154 757
= 3134 0
+ 660 54
= 3157 0
s 1204
= 3159 173
refl 3159
law 3161
subst 3160 1204 660 1235 3162
addS 660 1
law 3164
subst 3158 3159 3095 3163 3165
+ 0 54
= 209 3167
spec 18 54 567
spec 3168 660 3169
subst 3156 3157 3095 3166 3170
mp 3135 3155 3171
mp 3105 3133 3172
= 3063 1157
= 3034 0
= 3101 959
imp 3175 3176
imp 958 3177
= 3049 0
+ 54 3049
= 3180 11
imp 3179 3181
imp 963 3182
all 3183
spec 973 3063 974
spec 3184 857 3185
spec 3178 1157 3186
mp 956 3187 999
+ 666 857
+ 681 868
= 3190 1163
imp 680 3191
imp 864 3192
+ 694 877
= 3194 880
imp 693 3195
imp 864 3196
all 3197
+ 709 889
= 3199 360
imp 708 3200
imp 885 3201
all 3202
all 3203
+ 721 782
= 3205 360
imp 720 3206
imp 885 3207
all 3208
all 3209
all 3210
spec 916 665 917
spec 3211 668 3212
spec 3204 1 3213
spec 3198 661 3214
spec 3193 0 3215
mp 864 3216 923
mp 672 3217 828
= 3062 666
= 3029 832
= 3034 835
imp 979 3221
imp 3220 3222
= 3048 8
= 3049 11
imp 979 3225
imp 3224 3226
all 3227
+ 116 54
= 3229 8
+ 3229 20
= 3231 11
imp 269 3232
imp 3230 3233
all 3234
all 3235
spec 339 3062 567
spec 3236 54 3237
spec 3228 666 3238
spec 3223 857 3239
= 3029 0
+ 859 857
+ 858 668
= 3243 665
+ 865 677
= 3245 676
+ 869 868
= 3247 681
imp 3246 3248
imp 864 3249
+ 874 691
= 3251 8
+ 878 877
= 3253 880
imp 3252 3254
imp 864 3255
all 3256
+ 886 706
= 3258 8
+ 890 889
= 3260 360
imp 3259 3261
imp 885 3262
all 3263
all 3264
+ 1927 101
= 3266 8
+ 1969 782
= 3268 360
imp 3267 3269
imp 885 3270
all 3271
all 3272
all 3273
spec 916 858 917
spec 3274 668 3275
spec 3265 1 3276
spec 3257 665 3277
spec 3250 0 3278
mp 864 3279 923
+ 925 764
= 3281 763
imp 674 3282
imp 762 3283
= 3281 697
imp 1504 3285
imp 762 3286
all 3287
= 3281 360
imp 1504 3289
imp 775 3290
all 3291
all 3292
spec 2726 54 2727
spec 3293 54 3294
spec 3288 54 3295
spec 3284 8 3296
mp 762 3297 817
mp 674 3298 757
mp 3244 3280 3299
= 20 1001
+ 1001 0
= 3029 3302
imp 979 3303
imp 3301 3304
= 3048 11
imp 979 3306
imp 268 3307
all 3308
spec 2157 54 2158
spec 3309 859 3310
spec 3305 857 3311
mp 955 3312 1030
mp 956 3313 999
subst 3241 3242 666 3300 3314
mp 3219 3240 3315
mp 956 3316 999
subst 3175 3189 1157 3218 3317
mp 3174 3188 3318
subst 3102 3103 3097 3173 3319
spec 341 3063 567
subst 3099 3100 3097 3320 3321
refl 3084
law 3323
subst 3098 3084 3097 3322 3324
= 3088 1157
= 3092 0
= 3093 959
imp 3327 3328
imp 958 3329
= 1220 0
+ 54 1220
= 3332 11
imp 3331 3333
imp 963 3334
all 3335
spec 973 3088 974
spec 3336 857 3337
spec 3330 1157 3338
= 761 0
+ 857 1624
+ 868 1630
= 3342 868
imp 1044 3343
imp 864 3344
= 2252 880
imp 1052 3346
imp 864 3347
all 3348
= 2256 360
imp 1061 3350
imp 885 3351
all 3352
all 3353
spec 908 1037 918
spec 3354 1 3355
spec 3349 668 3356
spec 3345 0 3357
mp 864 3358 923
mp 1041 3359 1109
= 761 959
imp 1713 3361
imp 958 3362
= 761 11
imp 1713 3364
imp 963 3365
all 3366
spec 973 1 974
spec 3367 857 3368
spec 3363 1624 3369
mp 956 3370 999
mp 1695 3371 1726
subst 3340 3341 857 3360 3372
spec 341 1 567
subst 979 761 857 3373 3374
mp 956 3339 3375
+ 667 660
+ 51 3377
+ 3378 859
+ 3377 858
= 3380 661
+ 343 660
+ 3382 865
= 3383 679
+ 51 3382
+ 3385 869
= 3386 1163
imp 3384 3387
imp 864 3388
+ 690 660
+ 3390 874
= 3391 8
+ 51 3390
+ 3393 878
= 3394 880
imp 3392 3395
imp 864 3396
all 3397
+ 705 660
+ 3399 886
= 3400 8
+ 51 3399
+ 3402 890
= 3403 360
imp 3401 3404
imp 885 3405
all 3406
all 3407
+ 897 660
+ 3409 101
= 3410 8
+ 51 3409
+ 3412 782
= 3413 360
imp 3411 3414
imp 885 3415
all 3416
all 3417
all 3418
spec 916 3377 917
spec 3419 858 3420
spec 3408 1 3421
spec 3398 661 3422
spec 3389 0 3423
mp 864 3424 923
+ 51 660
+ 3426 925
= 3427 766
imp 1205 3428
imp 674 3429
= 3427 697
imp 1210 3431
imp 674 3432
all 3433
= 3427 360
imp 1210 3435
imp 702 3436
all 3437
all 3438
+ 3426 722
= 3440 360
imp 1221 3441
imp 702 3442
all 3443
all 3444
all 3445
spec 738 660 751
spec 3446 1 3447
spec 3439 54 3448
spec 3434 660 3449
spec 3430 8 3450
mp 674 3451 757
mp 1205 3452 1235
mp 3381 3425 3453
= 660 3378
+ 667 3382
= 660 3456
+ 3456 0
= 3092 3458
imp 269 3459
imp 3457 3460
= 660 8
= 1220 11
imp 964 3463
imp 3462 3464
all 3465
= 3092 11
imp 269 3467
imp 3462 3468
all 3469
all 3470
spec 339 660 567
spec 3471 8 3472
spec 3466 3378 3473
spec 3461 859 3474
= 660 3377
= 660 0
= 660 980
imp 3477 3478
spec 347 660 983
spec 3479 3377 3480
= 660 660
= 660 344
imp 3477 3483
spec 992 660 993
spec 3484 660 3485
refl 660
law 3487
mp 3482 3486 3488
mp 3476 3481 3489
mp 3455 3475 3490
mp 955 3491 1030
subst 3327 3379 1157 3454 3492
mp 3326 3376 3493
subst 3094 3103 3097 3173 3494
subst 3094 3097 3084 3325 3495
mp 3090 3091 3496
intro 3497
mp 3074 3087 3498
mp 3046 3499 567
mp 3069 3070 3500
intro 3501
mp 3047 3065 3502
intro 3503
gen 3504
gen 3505
spec 3040 225 3506
spec 3028 116 3507
mp 3017 3508 567
mp 535 567 3509
mp 171 3013 3510
intro 3511
= 209 3023
imp 3513 83
all 3514
imp 3515 83
imp 3022 3516
= 209 3034
imp 3518 83
all 3519
imp 3520 83
imp 3033 3521
all 3522
+ 3034 0
= 3524 1
imp 3525 83
all 3526
imp 3527 83
imp 3528 83
+ 3049 0
= 3530 8
imp 3531 83
all 3532
imp 3533 83
imp 3534 83
= 10 3049
imp 3536 83
all 3537
imp 3538 83
imp 3535 3539
spec 221 3063 567
spec 3540 1 3541
= 209 3049
imp 3543 83
all 3544
imp 3545 83
imp 3534 213
imp 3546 3547
spec 3083 3063 3085
spec 3548 1 3549
= 1263 3063
spec 3519 513 567
= 0 3034
refl 3063
law 3554
subst 3553 3063 1157 3318 3555
mp 956 1327 3375
mp 1315 3557 1032
subst 1265 1266 1157 1314 3558
subst 1265 1157 3063 3556 3559
mp 3551 3552 3560
intro 3561
mp 3521 3550 3562
mp 3528 3563 567
mp 3069 3070 3564
intro 3565
mp 3529 3542 3566
intro 3567
gen 3568
gen 3569
spec 3523 225 3570
spec 3517 116 3571
mp 3017 3572 567
mp 503 567 3573
mp 507 3512 3574
intro 3575
mp 566 567 3576
imp 509 1797
imp 1801 3578
imp 1804 97
imp 1809 3580
all 3581
imp 433 97
imp 291 3583
all 3584
all 3585
+ 101 513
+ 3587 20
s 3588
+ 3589 0
= 3590 3588
imp 3591 83
all 3592
imp 3593 83
+ 20 209
+ 3595 8
spec 161 3596 567
+ 148 101
+ 3598 9
+ 3599 0
= 3600 3588
imp 3601 83
all 3602
imp 3603 83
= 3590 3599
imp 3605 83
all 3606
imp 3607 83
+ 116 598
+ 3609 101
s 3610
+ 3611 0
+ 246 116
+ 3613 148
= 3612 3614
imp 3615 83
all 3616
imp 3617 83
+ 3614 0
= 3619 8
imp 3620 83
all 3621
imp 3622 83
= 3612 8
imp 3624 83
all 3625
imp 3626 83
imp 3623 3627
imp 3618 3628
+ 225 616
+ 3630 116
s 3631
+ 3632 0
= 3633 20
imp 3634 83
all 3635
imp 3636 83
= 3633 8
imp 3638 83
all 3639
imp 3640 83
imp 97 3641
imp 3637 3642
all 3643
+ 9 20
+ 3645 173
s 3596
spec 114 3647 567
spec 3644 3646 3648
spec 3629 3596 3649
+ 3647 1
= 3651 3646
spec 3606 1 567
+ 3589 1
= 3654 0
+ 659 679
+ 55 3656
= 0 3599
= 3599 0
+ 51 1894
+ 3660 2025
+ 1894 957
= 3662 3656
+ 1906 2030
+ 675 1168
= 3664 3665
+ 51 1906
+ 3667 2034
+ 55 3665
= 3668 3669
imp 3666 3670
imp 674 3671
+ 2406 2040
= 3673 8
+ 51 2406
+ 3675 2044
= 3676 697
imp 3674 3677
imp 674 3678
all 3679
+ 2416 2051
= 3681 8
+ 51 2416
+ 3683 2055
= 3684 360
imp 3682 3685
imp 702 3686
all 3687
all 3688
+ 51 2429
+ 3690 722
= 3691 360
imp 2431 3692
imp 702 3693
all 3694
all 3695
all 3696
spec 738 1894 751
spec 3697 957 3698
spec 3689 54 3699
spec 3680 3656 3700
spec 3672 0 3701
mp 674 3702 757
= 692 1168
+ 1959 877
+ 55 1168
= 3705 3706
imp 3704 3707
imp 762 3708
+ 2456 889
= 3710 697
imp 708 3711
imp 762 3712
all 3713
+ 718 898
= 3715 8
+ 2464 901
= 3717 360
imp 3716 3718
imp 775 3719
all 3720
all 3721
spec 2480 677 2481
spec 3722 54 3723
spec 3714 679 3724
spec 3709 8 3725
mp 762 3726 817
spec 769 20 815
mp 762 3728 817
mp 760 3729 827
mp 680 3727 3730
mp 3663 3703 3731
= 173 2025
= 3645 3660
+ 667 1906
= 3598 3735
+ 3735 0
= 3599 3737
imp 834 3738
imp 3736 3739
= 3613 8
= 3614 11
imp 840 3742
imp 3741 3743
all 3744
+ 223 225
= 3746 8
+ 3746 20
= 3748 11
imp 269 3749
imp 3747 3750
all 3751
all 3752
spec 339 3645 567
spec 3753 173 3754
spec 3745 3660 3755
spec 3740 2025 3756
= 3598 0
+ 51 1582
+ 3759 1899
+ 51 1903
+ 3761 1909
= 3762 3667
imp 1907 3763
imp 864 3764
+ 51 1915
+ 3766 1920
= 3767 880
imp 1918 3768
imp 864 3769
all 3770
+ 51 1926
+ 3772 1932
= 3773 360
imp 1930 3774
imp 885 3775
all 3776
all 3777
+ 51 1941
+ 3779 782
= 3780 360
imp 1943 3781
imp 885 3782
all 3783
all 3784
all 3785
spec 916 1582 917
spec 3786 1001 3787
spec 3778 1 3788
spec 3771 1894 3789
spec 3765 0 3790
mp 864 3791 923
mp 1902 3792 1995
= 9 3759
+ 667 1903
= 148 3795
+ 3795 0
= 3598 3797
imp 964 3798
imp 3796 3799
= 3613 11
imp 2006 3801
imp 839 3802
all 3803
spec 851 20 852
spec 3804 3759 3805
spec 3800 1899 3806
+ 2199 2024
+ 957 1119
= 3809 1582
+ 2030 2029
= 3811 1903
+ 2207 2033
= 3813 3761
imp 3812 3814
imp 864 3815
+ 2040 2039
= 3817 8
+ 2216 2043
= 3819 880
imp 3818 3820
imp 864 3821
all 3822
+ 2051 2050
= 3824 8
+ 2226 2054
= 3826 360
imp 3825 3827
imp 885 3828
all 3829
all 3830
+ 2237 782
= 3832 360
imp 2236 3833
imp 885 3834
all 3835
all 3836
all 3837
spec 916 957 917
spec 3838 1119 3839
spec 3831 1 3840
spec 3823 1582 3841
spec 3816 0 3842
mp 864 3843 923
= 1054 695
imp 2251 3845
imp 674 3846
= 1063 697
imp 1061 3848
imp 674 3849
all 3850
+ 901 1486
= 3852 360
imp 2262 3853
imp 702 3854
all 3855
all 3856
spec 2598 1042 2599
spec 3857 54 3858
spec 3851 677 3859
spec 3847 8 3860
mp 674 3861 757
mp 1044 3862 2285
mp 3810 3844 3863
= 598 2292
imp 269 3865
imp 2291 3866
spec 968 2199 975
spec 3867 2024 3868
mp 2289 3869 2312
mp 2141 3870 2197
subst 856 3808 3759 3864 3871
subst 840 513 3759 3872 1033
mp 3794 3807 3873
mp 1997 3874 2389
subst 3758 3760 3660 3793 3875
mp 3734 3757 3876
subst 834 209 2025 2345 1150
mp 3733 3877 3878
subst 3659 3661 3657 3732 3879
refl 3646
law 3881
subst 3658 3646 3657 3880 3882
+ 3657 2395
+ 3656 1696
= 3885 3656
+ 3665 2204
= 3887 3665
+ 3669 2401
= 3889 3669
imp 3888 3890
imp 762 3891
+ 688 1177
+ 3893 2213
= 3894 8
+ 55 3893
+ 3896 2410
= 3897 697
imp 3895 3898
imp 762 3899
all 3900
+ 703 1187
+ 3902 2223
= 3903 8
+ 55 3902
+ 3905 2420
= 3906 360
imp 3904 3907
imp 775 3908
all 3909
all 3910
+ 2427 660
+ 717 3912
+ 3913 101
= 3914 8
+ 55 3913
+ 3916 782
= 3917 360
imp 3915 3918
imp 775 3919
all 3920
all 3921
all 3922
spec 798 3656 811
spec 3923 1696 3924
spec 3911 54 3925
spec 3901 3656 3926
spec 3892 0 3927
mp 762 3928 817
= 1169 1168
+ 3706 1637
= 3931 3706
imp 3930 3932
imp 762 3933
+ 55 1177
+ 3935 1645
= 3936 697
imp 1179 3937
imp 762 3938
all 3939
+ 1187 1483
= 3941 8
+ 55 1187
+ 3943 1652
= 3944 360
imp 3942 3945
imp 775 3946
all 3947
all 3948
+ 3912 101
= 3950 8
+ 55 3912
+ 3952 782
= 3953 360
imp 3951 3954
imp 775 3955
all 3956
all 3957
all 3958
spec 798 679 811
spec 3959 1042 3960
spec 3949 54 3961
spec 3940 679 3962
spec 3934 8 3963
mp 762 3964 817
spec 1209 20 1232
mp 762 3966 817
mp 1205 3967 1235
mp 1162 3965 3968
mp 3886 3929 3969
= 3647 3657
+ 659 3665
= 3589 3972
+ 3972 0
= 3654 3974
imp 1713 3975
imp 3973 3976
= 3611 8
+ 3611 1
= 3979 11
imp 1713 3980
imp 3978 3981
all 3982
= 3632 8
+ 3632 20
= 3985 11
imp 269 3986
imp 3984 3987
all 3988
all 3989
spec 339 3647 567
spec 3990 1 3991
spec 3983 3657 3992
spec 3977 2395 3993
= 3589 0
+ 54 3596
+ 54 3588
= 3997 0
+ 2199 1895
+ 957 1894
= 4000 3656
+ 2030 1906
= 4002 3665
+ 2207 1911
= 4004 3669
imp 4003 4005
imp 674 4006
+ 2040 2406
= 4008 8
+ 2216 2409
= 4010 697
imp 4009 4011
imp 674 4012
all 4013
+ 2051 2416
= 4015 8
+ 2226 2419
= 4017 360
imp 4016 4018
imp 702 4019
all 4020
all 4021
spec 2244 1894 2245
spec 4022 54 4023
spec 4014 3656 4024
spec 4007 0 4025
mp 674 4026 757
= 1275 1168
+ 877 1959
= 4029 3706
imp 4028 4030
imp 674 4031
+ 889 2456
= 4033 697
imp 1283 4034
imp 674 4035
all 4036
+ 898 718
= 4038 8
+ 901 2464
= 4040 360
imp 4039 4041
imp 702 4042
all 4043
all 4044
spec 2598 676 2599
spec 4045 54 4046
spec 4037 679 4047
spec 4032 8 4048
mp 674 4049 757
spec 1298 20 1310
mp 674 4051 757
mp 760 4052 827
mp 1270 4050 4053
mp 4001 4027 4054
= 3596 1895
= 3588 0
= 3997 2292
imp 4057 4058
imp 2291 4059
= 3610 0
+ 54 3610
= 4062 11
imp 4061 4063
imp 963 4064
all 4065
spec 973 3596 974
spec 4066 2199 4067
spec 4060 1895 4068
mp 2289 4069 2312
+ 55 832
+ 4071 2024
+ 832 1119
= 4073 1894
+ 343 689
+ 4075 2029
= 4076 1906
+ 55 4075
+ 4078 2033
= 4079 1911
imp 4077 4080
imp 762 4081
+ 690 704
+ 4083 2039
= 4084 8
+ 55 4083
+ 4086 2043
= 4087 697
imp 4085 4088
imp 762 4089
all 4090
+ 705 718
+ 4092 2050
= 4093 8
+ 55 4092
+ 4095 2054
= 4096 360
imp 4094 4097
imp 775 4098
all 4099
all 4100
+ 897 2428
+ 4102 101
= 4103 8
+ 55 4102
+ 4105 782
= 4106 360
imp 4104 4107
imp 775 4108
all 4109
all 4110
all 4111
spec 798 832 811
spec 4112 1119 4113
spec 4101 54 4114
spec 4091 1894 4115
spec 4082 0 4116
mp 762 4117 817
+ 694 1053
= 4119 1959
imp 2449 4120
imp 674 4121
+ 709 1062
= 4123 697
imp 2455 4124
imp 674 4125
all 4126
+ 721 1486
= 4128 360
imp 2463 4129
imp 702 4130
all 4131
all 4132
+ 51 2428
+ 4134 722
= 4135 360
imp 2472 4136
imp 702 4137
all 4138
all 4139
all 4140
spec 738 676 751
spec 4141 1042 4142
spec 4133 54 4143
spec 4127 676 4144
spec 4122 8 4145
mp 674 4146 757
mp 2447 4147 2505
mp 4074 4118 4148
= 3595 4071
+ 659 4075
= 3587 4151
+ 4151 0
= 3588 4153
imp 269 4154
imp 4152 4155
= 3609 8
= 3610 11
imp 964 4158
imp 4157 4159
all 4160
= 3630 8
+ 3630 20
= 4163 11
imp 269 4164
imp 4162 4165
all 4166
all 4167
spec 339 3595 567
spec 4168 8 4169
spec 4161 4071 4170
spec 4156 2024 4171
= 3587 0
+ 1899 2025
+ 1001 957
= 4175 832
+ 1904 2030
= 4177 4075
+ 1909 2034
= 4179 4078
imp 4178 4180
imp 674 4181
+ 1916 2040
= 4183 8
+ 1920 2044
= 4185 697
imp 4184 4186
imp 674 4187
all 4188
+ 1928 2051
= 4190 8
+ 1932 2055
= 4192 360
imp 4191 4193
imp 702 4194
all 4195
all 4196
+ 51 2651
+ 4198 722
= 4199 360
imp 2653 4200
imp 702 4201
all 4202
all 4203
all 4204
spec 738 1001 751
spec 4205 957 4206
spec 4197 54 4207
spec 4189 832 4208
spec 4182 0 4209
mp 674 4210 757
= 3251 689
= 3253 694
imp 4212 4213
imp 864 4214
= 3260 880
imp 3259 4216
imp 864 4217
all 4218
+ 1927 898
= 4220 8
+ 1969 901
= 4222 360
imp 4221 4223
imp 885 4224
all 4225
all 4226
+ 2693 782
= 4228 360
imp 2692 4229
imp 885 4230
all 4231
all 4232
all 4233
spec 916 865 917
spec 4234 677 4235
spec 4227 1 4236
spec 4219 676 4237
spec 4215 8 4238
mp 864 4239 923
spec 3284 20 3296
mp 762 4241 817
mp 674 4242 757
mp 3246 4240 4243
mp 4176 4211 4244
= 101 2349
+ 2349 0
= 3587 4247
imp 1036 4248
imp 4246 4249
= 3609 11
imp 856 4251
imp 2152 4252
all 4253
= 225 8
= 2969 11
imp 269 4256
imp 4255 4257
all 4258
all 4259
spec 339 20 567
spec 4260 209 4261
spec 4254 1899 4262
spec 4250 2025 4263
mp 1997 4264 2389
mp 2140 4265 2345
subst 4173 4174 4071 4245 4266
mp 4150 4172 4267
mp 2141 4268 2197
subst 4057 4072 1895 4149 4269
mp 4056 4070 4270
subst 3998 3999 3657 4055 4271
spec 341 3596 567
subst 3995 3996 3657 4272 4273
mp 3971 3994 4274
mp 2508 4275 2891
subst 3655 3884 3657 3970 4276
subst 3655 3657 3646 3883 4277
mp 3652 3653 4278
intro 4279
mp 3608 3650 4280
+ 3598 0
= 4282 3587
imp 4283 83
all 4284
imp 4285 83
+ 3613 0
= 4287 3609
imp 4288 83
all 4289
imp 4290 83
+ 3609 8
= 3619 4292
imp 4293 83
all 4294
imp 4295 83
imp 166 4296
imp 4291 4297
+ 3746 0
= 4299 3630
imp 4300 83
all 4301
imp 4302 83
+ 3748 0
+ 3630 8
= 4304 4305
imp 4306 83
all 4307
imp 4308 83
imp 97 4309
imp 4303 4310
all 4311
+ 226 350
+ 4313 0
= 4314 101
imp 4315 83
all 4316
imp 4317 83
+ 4313 20
+ 4319 0
= 4320 124
imp 4321 83
all 4322
imp 4323 83
imp 97 4324
imp 4318 4325
all 4326
all 4327
spec 133 3645 567
spec 4328 3595 4329
spec 4312 173 4330
spec 4298 8 4331
= 102 513
imp 4333 83
all 4334
imp 4335 83
= 247 116
imp 4337 83
all 4338
imp 4339 83
+ 116 8
= 4287 4341
imp 4342 83
all 4343
imp 4344 83
imp 1821 4345
imp 4340 4346
+ 225 8
= 1354 4348
imp 4349 83
all 4350
imp 4351 83
imp 97 4352
imp 560 4353
all 4354
spec 1375 20 1376
spec 4355 20 4356
spec 4347 209 4357
mp 291 4358 567
= 20 209
imp 964 1821
spec 99 20 567
spec 4361 209 4362
= 0 513
refl 209
law 4365
subst 4364 209 20 567 4366
mp 4360 4363 4367
mp 4336 4359 4368
mp 4286 4332 4369
mp 219 4370 567
mp 3604 4281 4371
mp 3594 3597 4372
intro 4373
mp 595 597 4374
intro 4375
intro 4376
gen 4377
gen 4378
gen 4379
spec 3586 116 4380
spec 3582 101 4381
spec 3579 8 4382
mp 560 4383 567
mp 514 4384 567
intro 4385
= 10 350
imp 4387 83
all 4388
imp 4389 83
imp 1804 83
all 4391
imp 4392 83
imp 4390 4393
imp 219 436
all 4395
imp 587 83
spec 1392 54 1393
s 3029
+ 4399 0
= 4400 3029
imp 4401 83
all 4402
imp 4403 83
spec 161 3062 567
+ 9 148
+ 4406 0
= 4407 3029
imp 4408 83
all 4409
imp 4410 83
= 4400 4406
imp 4412 83
all 4413
imp 4414 83
s 3048
+ 4416 0
+ 148 246
= 4417 4418
imp 4419 83
all 4420
imp 4421 83
+ 4418 0
= 4423 8
imp 4424 83
all 4425
imp 4426 83
= 4417 8
imp 4428 83
all 4429
imp 4430 83
imp 4427 4431
imp 4422 4432
s 3229
+ 4434 0
= 4435 20
imp 4436 83
all 4437
imp 4438 83
= 4435 8
imp 4440 83
all 4441
imp 4442 83
imp 97 4443
imp 4439 4444
all 4445
+ 173 9
s 3062
spec 114 4448 567
spec 4446 4447 4449
spec 4433 3062 4450
+ 4448 0
= 4452 4447
spec 4413 0 567
+ 4399 8
= 4455 0
= 0 4406
= 4406 0
+ 669 666
+ 682 681
= 4460 684
imp 1270 4461
imp 762 4462
+ 695 694
= 4464 697
imp 1276 4465
imp 762 4466
all 4467
+ 710 709
= 4469 360
imp 1283 4470
imp 775 4471
all 4472
all 4473
spec 1573 665 1574
spec 4474 54 4475
spec 4468 661 4476
spec 4463 0 4477
mp 762 4478 817
mp 1268 4479 1313
= 9 1582
= 4406 1584
imp 840 4482
imp 4481 4483
= 148 8
= 4418 11
imp 1535 4486
imp 4485 4487
all 4488
+ 246 20
= 4490 11
imp 269 4491
imp 839 4492
all 4493
all 4494
spec 339 173 567
spec 4495 9 4496
spec 4489 669 4497
spec 4484 666 4498
mp 830 4499 1151
mp 831 4500 1034
subst 4458 4459 662 4480 4501
refl 4447
law 4503
subst 4457 4447 662 4502 4504
= 4448 1157
= 4399 1239
= 4455 1241
imp 93 4508
imp 4507 4509
= 4416 8
+ 4416 20
= 4512 11
imp 269 4513
imp 4511 4514
all 4515
= 4434 8
+ 4434 20
= 4518 11
imp 269 4519
imp 4517 4520
all 4521
all 4522
spec 339 4448 567
spec 4523 0 4524
spec 4516 1157 4525
spec 4510 1038 4526
= 4399 0
+ 54 3062
+ 54 3029
= 4530 0
= 4530 959
imp 3241 4532
imp 958 4533
= 3048 0
+ 54 3048
= 4536 11
imp 4535 4537
imp 963 4538
all 4539
spec 973 3062 974
spec 4540 857 4541
spec 4534 666 4542
mp 956 4543 999
mp 3219 4544 3315
subst 4531 1266 1157 1314 4545
spec 341 3062 567
subst 4528 4529 1157 4546 4547
mp 4506 4527 4548
mp 1111 4549 1147
subst 4456 1158 662 1237 4550
subst 4456 662 4447 4505 4551
mp 4453 4454 4552
intro 4553
mp 4415 4451 4554
= 4423 124
imp 4556 83
all 4557
imp 4558 83
imp 1390 4559
imp 291 4560
+ 4490 0
= 4562 4341
imp 4563 83
all 4564
imp 4565 83
imp 97 4566
imp 4340 4567
all 4568
= 224 101
imp 4570 83
all 4571
imp 4572 83
= 1354 124
imp 4574 83
all 4575
imp 4576 83
imp 97 4577
imp 4573 4578
all 4579
all 4580
spec 133 173 567
spec 4581 8 4582
spec 4569 9 4583
spec 4561 54 4584
mp 219 4585 567
mp 587 4586 567
mp 4411 4555 4587
mp 4404 4405 4588
intro 4589
mp 4397 4398 4590
intro 4591
gen 4592
gen 4593
spec 4396 116 4594
spec 4394 101 4595
mp 560 4596 567
mp 512 567 4597
mp 514 4386 4598
intro 4599
mp 507 4600 3574
intro 4601
mp 565 3577 4602
intro 4603
intro 4604
= 528 1
imp 4606 1718
* 499 0
+ 4608 1
= 4609 1
imp 4610 83
all 4611
imp 4612 83
imp 4613 83
imp 503 4614
imp 4615 83
imp 503 4616
imp 4617 83
imp 4607 4618
imp 4619 83
imp 4606 281
+ 4608 101
= 4622 1
imp 4623 83
all 4624
imp 4625 83
imp 4626 83
imp 507 4627
imp 4628 83
imp 503 4629
imp 4630 83
imp 4621 4631
imp 4632 83
= 499 1
= 101 1
imp 4634 4635
= 224 3023
imp 4637 83
all 4638
imp 4639 83
* 3023 0
+ 4641 116
= 4642 1
imp 4643 83
all 4644
imp 4645 83
imp 4646 83
imp 4640 4647
imp 4648 83
imp 3516 4649
imp 4650 83
imp 4636 4651
imp 4652 83
imp 4634 171
= 10 3023
imp 4655 83
all 4656
imp 4657 83
+ 4641 8
= 4659 1
imp 4660 83
all 4661
imp 4662 83
imp 4663 83
imp 4658 4664
imp 4665 83
imp 3516 4666
imp 4667 83
imp 4654 4668
imp 4669 83
imp 4670 964
imp 4653 4671
= 3023 1
imp 4673 408
v n8
+ 4675 54
+ 4676 54
= 209 4677
imp 4678 83
all 4679
imp 4680 83
= 149 4677
imp 4682 83
all 4683
imp 4684 83
* 4677 0
+ 4686 20
= 4687 1
imp 4688 83
all 4689
imp 4690 83
imp 4691 83
imp 4685 4692
imp 4693 83
imp 4681 4694
imp 4695 83
imp 4674 4696
imp 4697 83
imp 4673 171
= 10 4677
imp 4700 83
all 4701
imp 4702 83
+ 4686 8
= 4704 1
imp 4705 83
all 4706
imp 4707 83
imp 4708 83
imp 4703 4709
imp 4710 83
imp 4681 4711
imp 4712 83
imp 4699 4713
imp 4714 83
imp 4715 93
imp 4698 4716
all 4717
= 293 1
imp 4719 83
all 4720
imp 4721 83
imp 4722 83
imp 291 4723
imp 4724 83
imp 287 4725
imp 4726 83
imp 409 4727
imp 4728 83
imp 281 171
= 311 1
imp 4731 83
all 4732
imp 4733 83
imp 4734 83
imp 310 4735
imp 4736 83
imp 287 4737
imp 4738 83
imp 4730 4739
imp 4740 83
imp 4741 93
imp 4729 4742
all 4743
all 4744
spec 327 1 567
spec 4745 528 4746
spec 4718 20 4747
spec 4672 1 4748
mp 4633 4749 567
intro 1724
mp 4607 567 4751
mp 503 567 567
* 528 1
+ 4754 1
= 4755 1
spec 4611 1 567
* 499 1
+ 4758 1
= 4759 0
= 4759 2
= 4758 0
+ 54 799
* 4763 1
mul0 4763
law 4765
* 0 1
= 4758 4767
= 499 0
+ 799 54
+ 54 350
+ 4771 54
= 4772 0
+ 54 527
+ 54 498
= 4775 209
+ 350 0
+ 0 350
= 4777 4778
spec 18 225 567
spec 4779 54 4780
refl 4774
law 4782
subst 4776 527 799 4781 4783
+ 4771 0
+ 54 4777
= 4785 4786
+ 54 11
= 2949 4788
all 4789
spec 26 54 567
spec 4790 225 4791
spec 4787 54 4792
subst 4773 4774 4763 4784 4793
= 499 3167
refl 528
law 4796
subst 4795 527 799 4781 4797
subst 4769 4770 4763 4794 4798
refl 4754
law 4800
subst 4768 528 4763 4799 4801
subst 4762 4764 1 4766 4802
refl 4755
law 4804
subst 4761 4754 1 4803 4805
subst 4760 863 1 1129 4806
mp 4756 4757 4807
intro 4808
mp 4613 4753 4809
intro 4810
intro 4811
mp 4617 4752 4812
intro 4813
mp 4620 4750 4814
intro 4815
mp 556 4605 4816
intro 4817
imp 4670 171
spec 496 528 567
spec 4819 20 4820
mp 4633 4821 567
mp 281 4818 4822
intro 4823
imp 536 83
imp 531 4825
imp 4826 83
+ 3023 0
= 4828 1
imp 4829 83
all 4830
imp 4831 83
imp 4832 523
imp 3027 171
imp 4834 83
imp 4833 4835
imp 4836 83
imp 4837 555
imp 1744 552
= 5 20
imp 4840 83
all 4841
imp 4842 83
imp 4843 171
imp 4844 83
imp 4839 4845
imp 4846 83
imp 4847 555
all 4848
spec 482 1 567
spec 4849 528 4850
spec 4838 0 4851
mp 4827 4852 567
mp 555 4824 4853
intro 4854
imp 521 83
imp 515 4856
imp 4857 83
imp 4393 509
= 4777 54
imp 4860 83
all 4861
imp 4862 83
imp 4863 171
imp 4864 83
imp 4859 4865
imp 4866 83
= 11 350
imp 4868 83
all 4869
imp 4870 83
imp 4867 4871
= 28 1805
imp 4873 83
all 4874
imp 4875 83
imp 4876 4868
+ 1805 0
= 4878 20
imp 4879 83
all 4880
imp 4881 83
imp 4882 171
imp 4883 83
imp 4877 4884
imp 4885 83
= 11 1805
imp 4887 83
all 4888
imp 4889 83
imp 4886 4890
all 4891
spec 482 116 567
spec 4892 54 4893
spec 4872 8 4894
mp 4858 4895 567
mp 551 4855 4896
intro 4897
imp 4670 555
imp 494 555
all 4900
spec 478 1 567
spec 4901 528 4902
spec 4899 20 4903
mp 4633 4904 567
mp 547 4898 4905
intro 4906
imp 4606 171
= 10 499
imp 4909 83
all 4910
imp 4911 83
+ 4608 8
= 4913 1
imp 4914 83
all 4915
imp 4916 83
imp 4917 83
imp 4912 4918
imp 4919 83
imp 503 4920
imp 4921 83
imp 4908 4922
imp 4923 83
spec 4672 0 4748
mp 4633 4925 567
imp 523 171
+ 3063 0
= 4928 1
imp 4929 171
all 4930
spec 194 0 567
spec 193 1 4932
imp 1782 555
spec 331 1 567
spec 4934 0 4935
+ 3034 8
+ 4937 0
= 4938 1
imp 4939 83
all 4940
imp 4941 83
= 209 4937
imp 4943 83
all 4944
imp 4945 83
+ 3049 20
= 209 4947
imp 4948 83
all 4949
imp 4950 83
+ 4947 0
= 4952 8
imp 4953 83
all 4954
imp 4955 83
imp 4956 213
imp 4951 4957
spec 3083 4928 3085
spec 4958 1 4959
+ 209 8
+ 54 4961
= 4962 4928
spec 4944 4961 567
+ 513 20
+ 54 4965
= 4966 0
= 0 4937
= 4937 0
= 3034 1239
= 4937 1241
imp 93 4971
imp 4970 4972
= 3049 8
= 4947 11
imp 269 4975
imp 4974 4976
all 4977
+ 3229 54
= 4979 8
+ 4979 20
= 4981 11
imp 269 4982
imp 4980 4983
all 4984
all 4985
spec 339 3063 567
spec 4986 0 4987
spec 4978 1157 4988
spec 4973 1038 4989
mp 3174 4990 3318
mp 1111 4991 1147
subst 4969 1158 662 1237 4992
refl 4928
law 4994
subst 4968 4928 662 4993 4995
+ 857 1455
+ 868 1464
= 4998 684
imp 1270 4999
imp 674 5000
= 4029 697
imp 1276 5002
imp 674 5003
all 5004
= 4033 360
imp 1283 5006
imp 702 5007
all 5008
all 5009
spec 1075 665 1076
spec 5010 54 5011
spec 5005 661 5012
spec 5001 0 5013
mp 674 5014 757
mp 1268 5015 1313
= 4961 1455
= 4965 0
= 4966 959
imp 5018 5019
imp 958 5020
+ 598 101
= 5022 0
+ 54 5022
= 5024 11
imp 5023 5025
imp 963 5026
all 5027
spec 973 4961 974
spec 5028 857 5029
spec 5021 1455 5030
mp 956 5031 3375
= 209 669
= 513 1582
= 4965 1584
imp 269 5035
imp 5034 5036
= 598 8
= 5022 11
imp 964 5039
imp 5038 5040
all 5041
+ 616 20
= 5043 11
imp 269 5044
imp 781 5045
all 5046
all 5047
spec 339 209 567
spec 5048 8 5049
spec 5042 669 5050
spec 5037 859 5051
mp 5033 5052 1149
mp 955 5053 1030
subst 5018 1550 1455 1580 5054
mp 5017 5032 5055
subst 4967 4997 662 5016 5056
subst 4967 662 4928 4996 5057
mp 4963 4964 5058
intro 5059
mp 4946 4960 5060
imp 4969 4956
spec 99 4928 567
spec 5062 1 5063
mp 4929 5064 567
mp 4942 5061 5065
mp 3069 3070 5066
intro 5067
mp 1782 4936 5068
mp 555 4933 5069
= 10 1
imp 5071 83
all 5072
imp 5073 83
imp 5074 83
spec 330 1 596
mp 5075 5076 5068
mp 91 5070 5077
intro 5078
gen 5079
gen 5080
spec 4931 225 5081
spec 4927 0 5082
mp 530 5083 567
intro 5084
mp 4908 567 5085
imp 523 4658
= 10 3034
imp 5088 83
all 5089
imp 5090 83
imp 4929 5091
all 5092
= 3524 8
imp 5094 83
all 5095
imp 5096 83
imp 5097 83
spec 3540 0 3541
mp 5098 5099 5068
intro 5100
gen 5101
gen 5102
spec 5093 225 5103
spec 5087 0 5104
mp 530 5105 567
mp 4912 567 5106
* 528 54
+ 5108 0
= 5109 1
spec 4915 54 567
* 499 54
+ 5112 0
= 5113 1
imp 523 5114
* 3063 54
+ 5116 0
= 5117 1
imp 4929 5118
all 5119
* 3034 54
+ 5121 8
= 5 5122
imp 5123 83
all 5124
imp 5125 83
+ 5122 0
= 5127 1
imp 5128 83
all 5129
imp 5130 83
* 3049 54
+ 5132 20
+ 5133 0
= 5134 8
imp 5135 83
all 5136
imp 5137 83
= 11 5133
imp 5139 83
all 5140
imp 5141 83
= 5122 0
imp 5142 5143
imp 5138 5144
spec 194 5117 567
spec 5145 1 5146
= 209 5122
imp 5148 83
all 5149
imp 5150 83
imp 5151 83
spec 4934 5117 4935
mp 5152 5153 5068
mp 5131 5147 5154
s 5122
+ 5156 0
= 5157 1
imp 5158 83
all 5159
imp 5160 83
imp 5161 83
s 5133
+ 5163 0
= 5164 8
imp 5165 83
all 5166
imp 5167 83
imp 5168 83
imp 5169 5142
spec 331 5117 567
spec 5170 1 5171
mp 5162 5172 5068
mp 5126 5155 5173
intro 5174
gen 5175
gen 5176
spec 5120 225 5177
spec 5115 0 5178
mp 530 5179 567
mp 5110 5111 5180
intro 5181
mp 4917 5107 5182
intro 5183
intro 5184
mp 4921 5086 5185
intro 5186
mp 4924 4926 5187
intro 5188
imp 4837 4833
imp 4847 4839
all 5191
spec 207 1 567
spec 5192 528 5193
spec 5190 0 5194
mp 4827 5195 567
mp 526 5196 567
mp 530 5189 5197
intro 5198
intro 5199
mp 543 4907 5200
intro 5201
mp 536 567 567
intro 5203
intro 5204
mp 4826 567 5205
intro 5206
dne 5207
mp 536 5202 5208
intro 5209
mp 531 567 567
intro 5211
intro 5212
mp 4826 567 5213
intro 5214
dne 5215
mp 531 5210 5216
intro 5217
mp 521 567 567
intro 5219
intro 5220
mp 4857 567 5221
intro 5222
dne 5223
mp 521 5218 5224
intro 5225
mp 515 567 567
intro 5227
intro 5228
mp 4857 567 5229
intro 5230
dne 5231
mp 515 5226 5232
intro 5233
mp 4630 567 567
intro 5235
intro 5236
mp 4632 567 5237
intro 5238
dne 5239
mp 503 5240 567
mp 507 567 567
intro 5242
intro 5243
mp 4628 5241 5244
intro 5245
dne 5246
intro 5247
mp 508 5234 5248
intro 5249
intro 5250
intro 5251
intro 5252
intro 5253
intro 5254
gen 5255
gen 5256
gen 5257
gen 5258
gen 5259
gen 5260
intro 5261
imp 408 1718
+ 70 1
= 5264 1
imp 5265 83
all 5266
imp 5267 83
imp 5268 83
imp 436 5269
imp 5270 83
imp 436 5271
imp 5272 83
imp 5263 5273
imp 5274 83
imp 4635 408
= 209 116
imp 5277 83
all 5278
imp 5279 83
= 149 116
imp 5281 83
all 5282
imp 5283 83
* 116 0
+ 5285 20
= 5286 1
imp 5287 83
all 5288
imp 5289 83
imp 5290 83
imp 5284 5291
imp 5292 83
imp 5280 5293
imp 5294 83
imp 5276 5295
imp 5296 83
imp 4635 171
+ 5285 8
= 5299 1
imp 5300 83
all 5301
imp 5302 83
imp 5303 83
imp 413 5304
imp 5305 83
imp 5280 5306
imp 5307 83
imp 5298 5308
imp 5309 83
imp 5310 93
imp 5297 5311
all 5312
spec 4745 8 4746
spec 5313 0 5314
spec 4743 1 5315
mp 494 5316 567
mp 5263 567 4751
mp 436 567 567
* 8 1
+ 5320 1
= 5321 1
spec 5266 1 567
* 20 1
+ 5324 1
= 5325 0
= 5325 2
mul0 8
law 5328
refl 5321
law 5330
subst 5327 5320 1 5329 5331
subst 5326 863 1 1129 5332
mp 5322 5323 5333
intro 5334
mp 5268 5319 5335
intro 5336
intro 5337
mp 5272 5318 5338
intro 5339
mp 5275 5317 5340
intro 5341
gen 5342
gen 5343
mp 497 5262 5344
intro 5345
= 16 20
spec 473 8 567
+ 8 20
= 5349 0
mp 200 567 567
intro 5351
intro 5352
mp 203 567 5353
intro 5354
dne 5355
= 11 116
imp 5357 83
all 5358
imp 5359 83
imp 1822 5360
spec 186 20 567
spec 5361 8 5362
mp 1817 5363 567
mp 199 5356 5364
spec 18 0 567
spec 17 8 5366
subst 5350 11 20 5365 5367
mp 5347 5348 5368
intro 5369
mp 475 567 5370
intro 5371
= 0 8
mp 201 567 567
intro 5374
intro 5375
mp 203 567 5376
intro 5377
dne 5378
mp 106 5379 567
refl 0
law 5381
subst 5373 0 1 5380 5382
spec 91 20 567
subst 5360 1 0 5383 5384
mp 475 567 5385
intro 5386
mp 1817 5372 5387
intro 5388
dne 5389
intro 5390
gen 5391
gen 5392
gen 5393
mp 483 5346 5394
intro 5395
+ 137 0
= 5397 116
imp 5398 83
imp 413 5399
imp 5400 83
imp 5401 83
all 5402
imp 5403 83
imp 287 5404
imp 5405 83
imp 4730 5406
imp 5407 83
imp 5408 83
all 5409
= 394 225
imp 5411 83
imp 310 5412
imp 5413 83
imp 5414 83
all 5415
imp 5416 83
imp 436 5417
imp 5418 83
imp 432 5419
imp 5420 83
imp 5421 83
all 5422
imp 5423 83
spec 444 20 567
spec 5424 8 5425
= 28 116
imp 5427 83
all 5428
imp 5429 83
+ 8 70
= 5431 101
spec 5428 70 567
+ 20 137
= 5434 0
= 136 225
imp 5436 83
imp 261 5437
imp 5438 83
imp 5439 83
all 5440
imp 5441 83
imp 5280 5442
imp 5443 83
imp 5276 5444
imp 5445 83
= 0 116
imp 4635 5447
= 5299 225
imp 5449 83
all 5450
imp 5451 83
imp 5452 83
imp 413 5453
imp 5454 83
imp 5280 5455
imp 5456 83
imp 5448 5457
imp 5458 83
imp 5459 5398
imp 5446 5460
= 116 1
imp 5462 408
* 225 20
+ 5464 0
= 5465 350
imp 5466 83
imp 4390 5467
imp 5468 83
imp 5469 83
all 5470
imp 5471 83
imp 512 5472
imp 5473 83
imp 5463 5474
imp 5475 83
= 0 225
imp 5462 5477
+ 357 8
= 5479 350
imp 5480 83
all 5481
imp 5482 83
imp 5483 83
imp 261 5484
imp 5485 83
imp 512 5486
imp 5487 83
imp 5478 5488
imp 5489 83
imp 5490 264
imp 5476 5491
all 5492
= 415 1805
imp 5494 83
imp 413 5495
imp 5496 83
imp 5497 83
all 5498
imp 5499 83
imp 287 5500
imp 5501 83
imp 409 5502
imp 5503 83
= 0 350
imp 281 5505
= 311 1805
imp 5507 83
all 5508
imp 5509 83
imp 5510 83
imp 310 5511
imp 5512 83
imp 287 5513
imp 5514 83
imp 5506 5515
imp 5516 83
= 394 350
imp 5517 5518
imp 5504 5519
all 5520
all 5521
spec 457 101 567
spec 5522 20 5523
spec 5493 0 5524
spec 5461 8 5525
mp 5408 5526 567
mp 304 5527 567
* 0 20
+ 5529 8
+ 137 20
= 0 5531
= 5531 45
* 0 101
= 292 5534
spec 66 20 567
spec 5535 0 5536
refl 360
law 5538
subst 5533 70 5529 5537 5539
subst 5532 360 5530 5540 5539
+ 8 5529
= 28 45
spec 18 8 567
spec 5543 5529 5544
= 5434 28
refl 5431
law 5547
subst 5546 70 5529 5537 5548
subst 5435 5542 5530 5545 5549
subst 5435 5530 360 5541 5550
subst 5435 360 101 5528 5551
mp 5432 5433 5552
intro 5553
mp 5430 567 5554
intro 5555
gen 5556
mp 5410 5426 5557
intro 5558
dne 5559
intro 5560
gen 5561
gen 5562
gen 5563
mp 479 5396 5564
intro 5565
imp 281 83
imp 4635 281
+ 252 0
= 5569 225
imp 5570 83
imp 261 5571
imp 5572 83
imp 5573 83
all 5574
imp 5575 83
imp 5280 5576
imp 5577 83
imp 5568 5578
imp 5579 83
imp 5459 419
imp 5580 5581
imp 5280 5582
imp 5490 267
imp 5476 5584
imp 512 5585
all 5586
imp 5518 83
imp 310 5588
imp 5589 83
imp 5517 5590
imp 5504 5591
imp 287 5592
all 5593
all 5594
spec 451 101 567
spec 5595 20 5596
spec 5587 8 5597
spec 5583 0 5598
= 1 20
imp 5600 83
= 5 101
imp 5602 83
all 5603
imp 5604 83
imp 1713 83
imp 5606 213
imp 91 5607
spec 190 1 567
spec 5608 20 5609
mp 5605 5610 5384
subst 171 1 20 567 1724
mp 281 567 5612
intro 5613
mp 5601 5611 5614
mp 287 5599 5615
mp 426 5616 567
mp 322 5617 567
mp 395 567 567
intro 5619
intro 5620
mp 397 5618 5621
intro 5622
dne 5623
mp 395 567 5624
intro 5625
+ 414 8
= 5627 0
mp 306 567 567
intro 5629
intro 5630
mp 321 567 5631
intro 5632
dne 5633
mp 281 5634 567
spec 6 0 567
= 5627 16
= 414 0
= 414 5529
refl 69
law 5640
subst 5639 20 1 567 5641
subst 5638 667 1 1131 5642
refl 394
law 5644
subst 5637 69 1 5643 5645
subst 5628 5 0 5636 5646
subst 5628 0 101 5635 5647
mp 395 567 5648
intro 5649
mp 5567 5626 5650
intro 5651
dne 5652
intro 5653
intro 5654
gen 5655
gen 5656
gen 5657
gen 5658
mp 458 5566 5659
intro 5660
mp 423 567 567
intro 5662
intro 5663
mp 425 567 5664
intro 5665
dne 5666
mp 287 5667 567
= 5627 116
imp 5669 83
imp 5284 5670
imp 5671 83
= 5286 225
imp 5673 83
all 5674
imp 5675 83
imp 5676 83
imp 5284 5677
imp 5678 83
imp 251 5674
imp 5680 83
* 225 116
+ 5682 0
= 5683 350
imp 5684 83
imp 4390 5685
imp 5686 83
= 8 20
imp 5688 83
imp 964 5689
= 149 225
imp 5691 83
all 5692
imp 5693 83
+ 252 8
= 5695 225
imp 5696 83
imp 5694 5697
imp 5698 83
= 247 350
imp 5700 83
all 5701
imp 5702 83
+ 5682 20
= 5704 350
imp 5705 83
imp 5703 5706
imp 5707 83
* 225 8
+ 5709 0
= 5710 350
imp 5711 83
imp 4390 5712
imp 5713 83
imp 2152 270
imp 5715 83
imp 5714 5716
imp 5708 5717
= 224 1805
imp 5719 83
all 5720
imp 5721 83
* 350 225
+ 5723 101
= 5724 1805
imp 5725 83
imp 5722 5726
imp 5727 83
= 10 1805
imp 5729 83
all 5730
imp 5731 83
* 350 8
+ 5733 0
= 5734 1805
imp 5735 83
imp 5732 5736
imp 5737 83
imp 964 83
imp 4255 5739
imp 5740 83
imp 5738 5741
imp 5728 5742
all 5743
= 247 4675
imp 5745 83
all 5746
imp 5747 83
* 1805 350
+ 5749 20
= 5750 4675
imp 5751 83
imp 5748 5752
imp 5753 83
= 10 4675
imp 5755 83
all 5756
imp 5757 83
* 1805 8
+ 5759 0
= 5760 4675
imp 5761 83
imp 5758 5762
imp 5763 83
= 350 8
imp 5765 270
imp 5766 83
imp 5764 5767
imp 5754 5768
all 5769
all 5770
v n9
= 247 5772
imp 5773 83
all 5774
imp 5775 83
* 4675 101
+ 5777 20
= 5778 5772
imp 5779 83
imp 5776 5780
imp 5781 83
= 10 5772
imp 5783 83
all 5784
imp 5785 83
* 4675 8
+ 5787 0
= 5788 5772
imp 5789 83
imp 5786 5790
imp 5791 83
imp 5792 272
imp 5782 5793
all 5794
all 5795
all 5796
v n10
= 253 5798
imp 5799 83
imp 251 5800
imp 5801 83
= 263 5798
imp 5803 83
imp 261 5804
imp 5805 83
imp 5806 272
imp 5802 5807
all 5808
all 5809
all 5810
all 5811
spec 279 225 567
spec 5812 116 5813
spec 5797 101 5814
spec 5771 8 5815
spec 5744 0 5816
spec 5718 20 5817
mp 5699 5818 567
mp 5681 5819 567
mp 5688 567 567
intro 5821
intro 5822
mp 5690 5820 5823
intro 5824
dne 5825
subst 5687 8 20 5826 567
intro 5827
mp 251 567 567
mp 5673 5829 567
intro 5830
mp 5681 5828 5831
mp 257 567 5832
intro 5833
gen 5834
mp 5675 567 5835
intro 5836
dne 5837
intro 5838
mp 5676 567 567
intro 5840
intro 5841
mp 5678 567 5842
intro 5843
dne 5844
mp 5676 5839 5845
intro 5846
mp 5284 567 567
intro 5848
intro 5849
mp 5678 567 5850
intro 5851
dne 5852
mp 5284 5847 5853
intro 5854
= 8 116
imp 4635 5856
imp 5280 5679
imp 5858 83
imp 5857 5859
mp 5858 567 567
intro 5861
intro 5862
mp 5860 567 5863
intro 5864
dne 5865
mp 5280 5866 567
mp 5679 5855 5867
intro 5868
mp 416 567 567
intro 5870
intro 5871
mp 418 567 5872
intro 5873
dne 5874
mp 416 5869 5875
intro 5876
mp 413 567 567
intro 5878
intro 5879
mp 418 567 5880
intro 5881
dne 5882
mp 413 5877 5883
intro 5884
mp 419 5885 567
mp 5672 567 5886
intro 5887
gen 5888
mp 421 5668 5889
intro 5890
dne 5891
intro 5892
intro 5893
intro 5894
gen 5895
gen 5896
gen 5897
gen 5898
mp 452 5661 5899
intro 5900
= 394 116
imp 5902 83
imp 310 5903
imp 5904 83
imp 5905 83
all 5906
imp 5907 83
imp 5908 83
all 5909
imp 5910 83
imp 213 5911
spec 406 8 567
spec 5912 0 5913
spec 5608 0 5609
spec 91 0 567
mp 91 5915 5916
subst 171 1 0 567 1724
mp 171 567 5918
intro 5919
mp 5606 5917 5920
mp 213 5914 5921
imp 5410 83
imp 267 83
all 5924
imp 5925 83
imp 5280 5926
imp 5927 83
imp 5298 5928
imp 5929 83
imp 5930 83
all 5931
imp 5932 83
spec 5931 8 567
imp 419 5580
imp 267 5476
all 5936
imp 5590 5504
all 5938
all 5939
spec 430 101 567
spec 5940 20 5941
spec 5937 8 5942
spec 5935 0 5943
mp 398 5944 567
mp 426 5934 5945
intro 5946
mp 5933 567 5947
intro 5948
gen 5949
mp 400 567 5950
intro 5951
dne 5952
mp 5923 567 5953
intro 5954
gen 5955
mp 403 5922 5956
intro 5957
dne 5958
mp 443 567 5959
intro 5960
imp 171 1718
+ 5320 0
= 5963 20
imp 5964 83
imp 219 5965
imp 5966 83
imp 5967 83
all 5968
imp 5969 83
imp 213 5970
imp 5971 83
imp 5962 5972
imp 5973 83
spec 441 1 567
mp 5962 567 4751
imp 213 5606
spec 169 1 567
spec 5977 0 5978
mp 213 5979 567
subst 5373 0 1 567 5382
mp 1713 5980 5981
intro 5982
dne 5983
intro 5984
mp 5971 5976 5985
intro 5986
mp 5974 5975 5987
intro 5988
mp 443 567 5989
intro 5990
mp 172 5961 5991
intro 5992
dne 5993
gen 5994
gen 5995
mp 445 5901 5996
intro 5997
spec 5977 20 5978
= 209 148
imp 6000 83
all 6001
imp 6002 83
imp 166 213
imp 6003 6004
spec 3083 173 3085
spec 6005 20 6006
imp 91 374
spec 155 1 567
spec 6008 0 6009
mp 91 6010 5916
mp 374 6007 6011
mp 310 567 567
intro 6013
intro 6014
mp 397 567 6015
intro 6016
dne 6017
mp 310 6012 6018
mp 287 5999 6019
refl 20
law 6021
subst 305 20 1 567 6022
mp 5600 6020 6023
intro 6024
dne 6025
intro 6026
mp 409 567 6027
spec 420 0 567
mp 398 6029 567
intro 6030
intro 6031
mp 423 6028 6032
intro 6033
intro 6034
gen 6035
gen 6036
gen 6037
gen 6038
mp 431 5998 6039
intro 6040
spec 214 0 567
mp 213 6042 567
imp 5404 83
all 6044
imp 6045 83
imp 5417 83
all 6047
imp 6048 83
refl 8
law 6050
subst 459 8 173 567 6051
= 10 148
imp 6053 83
all 6054
imp 6055 83
* 148 0
+ 6057 8
= 6058 116
imp 6059 83
all 6060
imp 6061 83
imp 6062 83
imp 6056 6063
imp 6064 83
imp 6065 83
all 6066
spec 392 0 567
spec 391 20 6068
= 10 223
imp 6070 83
all 6071
imp 6072 83
* 246 8
+ 6074 0
= 6075 225
imp 6076 83
imp 6073 6077
imp 6078 83
imp 6079 83
all 6080
imp 6081 83
imp 6082 83
all 6083
imp 6084 83
= 10 226
imp 6086 83
all 6087
imp 6088 83
+ 231 0
= 6090 350
imp 6091 83
imp 6089 6092
imp 6093 83
imp 6094 83
all 6095
imp 6096 83
imp 6097 83
all 6098
imp 6099 83
spec 6098 0 567
= 149 246
imp 6102 83
all 6103
imp 6104 83
imp 6105 6060
imp 6106 83
spec 6080 8 567
mp 6105 567 567
mp 6059 6109 567
intro 6110
mp 6107 6108 6111
intro 6112
mp 6082 6101 6113
intro 6114
mp 6100 567 6115
intro 6116
gen 6117
mp 6061 567 6118
intro 6119
dne 6120
intro 6121
mp 6062 567 567
intro 6123
intro 6124
mp 6064 567 6125
intro 6126
dne 6127
mp 6062 6122 6128
intro 6129
mp 6056 567 567
intro 6131
intro 6132
mp 6064 567 6133
intro 6134
dne 6135
mp 6056 6130 6136
intro 6137
mp 6065 6138 567
mp 6085 567 6139
intro 6140
gen 6141
mp 6067 6069 6142
intro 6143
dne 6144
subst 6049 173 8 6052 6145
mp 6046 567 6146
intro 6147
gen 6148
mp 176 6043 6149
intro 6150
dne 6151
intro 6152
gen 6153
gen 6154
mp 407 6041 6155
intro 6156
= 381 148
imp 6158 83
all 6159
imp 6160 83
imp 6161 83
imp 379 6162
imp 6163 83
imp 6164 83
all 6165
imp 6166 83
imp 391 6167
all 6168
= 6058 1
imp 6170 83
all 6171
imp 6172 83
imp 6173 83
imp 6056 6174
imp 6175 83
imp 6176 83
all 6177
imp 6178 83
ind 391
+ 58 1
= 6181 1
imp 6182 83
all 6183
imp 6184 83
imp 6185 83
imp 374 6186
imp 6187 83
spec 6177 1 567
spec 374 0 567
mp 374 567 6190
* 173 1
+ 6192 1
= 6193 1
spec 6183 1 567
* 9 1
+ 6196 1
= 6197 0
mul0 173
law 6199
add0 6192
law 6201
subst 6198 6192 1 6200 6202
mp 6194 6195 6203
intro 6204
mp 6185 6191 6205
intro 6206
mp 6188 6189 6207
intro 6208
mp 6179 6180 6209
+ 234 8
= 6211 246
imp 6212 83
all 6213
imp 6214 83
imp 6215 83
imp 6073 6216
imp 6217 83
imp 6218 83
all 6219
imp 6220 83
mp 385 567 567
intro 6222
intro 6223
mp 387 567 6224
intro 6225
dne 6226
* 226 0
+ 6228 8
= 6229 223
imp 6230 83
all 6231
imp 6232 83
imp 6233 83
imp 6089 6234
imp 6235 83
imp 6236 83
all 6237
imp 6238 83
= 9 246
imp 6240 83
s 148
+ 6242 0
= 6243 223
imp 6244 83
all 6245
imp 6246 83
+ 234 148
= 6248 246
imp 6249 83
all 6250
imp 6251 83
imp 6252 83
imp 6247 6253
imp 6254 83
spec 6237 9 567
= 149 223
imp 6257 83
all 6258
imp 6259 83
imp 840 83
s 246
+ 6262 0
= 6263 8
imp 6264 83
all 6265
imp 6266 83
imp 6261 6267
imp 1390 6268
spec 190 9 567
spec 6269 246 6270
mp 6260 6271 567
mp 6241 6272 567
mp 6247 567 6273
+ 380 9
= 6275 148
spec 6250 0 567
+ 231 148
= 6278 0
s 381
+ 231 20
s 6281
= 6282 173
refl 6280
law 6284
subst 6283 381 20 567 6285
addS 380 8
law 6287
subst 6279 6280 148 6286 6288
mp 6276 6277 6289
intro 6290
mp 6252 6274 6291
intro 6292
mp 6255 6256 6293
intro 6294
mp 6239 567 6295
intro 6296
= 209 223
imp 6298 83
all 6299
imp 6300 83
+ 234 1
= 6302 246
imp 6303 83
all 6304
imp 6305 83
imp 6306 83
imp 6301 6307
imp 6308 83
spec 6237 1 567
spec 374 101 567
mp 6301 567 6311
* 246 173
+ 6313 1
= 6314 148
spec 6304 173 567
* 223 9
+ 6317 1
= 6318 0
+ 380 246
+ 231 223
= 6321 0
+ 64 0
+ 64 148
= 6323 6324
= 0 223
= 0 148
refl 9
law 6328
subst 6327 9 246 567 6329
refl 246
law 6331
subst 6326 246 9 6330 6332
+ 58 9
refl 6334
law 6335
subst 6325 9 246 6333 6336
subst 6322 6275 148 6289 6337
mulS 246 0
law 6339
add0 6313
law 6341
subst 6319 6313 6320 6340 6342
subst 6319 6320 148 6338 6343
mp 6315 6316 6344
intro 6345
mp 6306 6312 6346
intro 6347
mp 6309 6310 6348
intro 6349
mp 6239 567 6350
intro 6351
mp 6241 6297 6352
intro 6353
dne 6354
mp 6239 567 6355
intro 6356
gen 6357
mp 384 6227 6358
intro 6359
dne 6360
intro 6361
mp 379 567 567
intro 6363
intro 6364
mp 387 567 6365
intro 6366
dne 6367
mp 379 6362 6368
mp 6221 567 6369
intro 6370
gen 6371
mp 390 567 6372
intro 6373
dne 6374
intro 6375
gen 6376
mp 6169 6210 6377
gen 6378
mp 393 6157 6379
intro 6380
gen 6011
mp 375 6381 6382
intro 6383
+ 5759 225
+ 5733 116
+ 6385 6386
= 6387 0
* 351 0
+ 6389 353
+ 1805 350
* 6391 8
+ 225 116
+ 6392 6393
= 6394 0
+ 70 353
+ 137 6393
= 6397 5397
refl 6396
law 6399
subst 6398 353 8 567 6400
+ 64 6393
= 6394 6402
refl 6390
law 6404
subst 6403 351 20 567 6405
subst 6395 6396 360 6401 6406
* 0 225
* 0 350
+ 101 116
+ 6409 6410
+ 6408 6411
= 0 6394
+ 6408 6409
+ 6414 6410
* 8 350
* 8 1805
+ 6416 6417
+ 6418 0
+ 6417 0
+ 6416 6420
= 6419 6421
* 20 1805
+ 6423 8
+ 6424 0
+ 6423 11
= 6425 6426
all 6427
spec 26 6408 567
spec 6428 6409 6429
spec 6422 6410 6430
+ 6414 353
+ 6418 6393
= 6433 6419
+ 0 225
= 516 6435
spec 18 116 567
spec 6436 101 6437
refl 6432
law 6439
subst 6434 353 6410 6438 6440
+ 0 6393
= 6394 6442
= 6392 0
+ 225 350
* 6445 0
+ 350 1805
* 6447 8
= 6448 0
+ 357 355
+ 5733 5759
= 6451 0
+ 6408 355
+ 6416 5759
+ 6416 0
= 6454 6455
* 1805 0
* 0 1805
= 6457 6458
spec 66 350 567
spec 6459 0 6460
refl 6453
law 6462
subst 6456 355 6409 6461 6463
+ 0 5759
= 6451 6465
= 355 6409
spec 66 225 567
spec 6467 0 6468
refl 6450
law 6470
subst 6466 357 6408 6469 6471
subst 6452 6453 6414 6464 6472
* 6447 0
+ 355 6457
= 6474 6475
+ 1805 8
* 6477 0
+ 6457 59
= 6478 6479
all 6480
spec 80 225 567
spec 6481 350 6482
spec 6476 0 6483
subst 6449 6450 6414 6473 6484
= 6392 64
+ 0 1805
= 4878 6487
spec 18 350 567
spec 6488 225 6489
refl 6389
law 6491
subst 6486 351 6445 6490 6492
subst 6444 6446 6414 6485 6493
subst 6443 6389 6414 6494 6405
subst 6395 6432 6415 6441 6495
subst 6395 6415 6412 6431 6496
subst 6413 6390 6412 6497 6405
+ 6409 116
+ 6408 101
+ 6499 6500
+ 6417 225
+ 6416 116
+ 6502 6503
= 6504 0
+ 6408 6410
+ 6409 6506
+ 6417 6455
= 6508 6421
* 20 4675
+ 6510 11
+ 6510 0
+ 8 6512
= 6511 6513
all 6514
spec 37 6409 567
spec 6515 6408 6516
spec 6509 6410 6517
+ 116 6500
+ 6409 6519
+ 225 6503
+ 6417 6521
= 6522 6420
= 6521 0
+ 6408 353
+ 6416 6393
= 6526 6455
refl 6525
law 6528
subst 6527 353 6410 6438 6529
+ 225 6455
+ 6416 516
= 6531 6532
+ 350 11
+ 8 4777
= 6534 6535
all 6536
spec 37 116 567
spec 6537 6408 6538
spec 6533 101 6539
subst 6524 6525 6506 6530 6540
refl 6520
law 6542
subst 6523 6519 6506 6541 6543
+ 6502 0
+ 6417 516
= 6545 6546
+ 6510 8
+ 6548 0
= 6549 6511
all 6550
spec 26 6409 567
spec 6551 116 6552
spec 6547 6500 6553
subst 6505 6520 6507 6544 6554
subst 6505 6507 6412 6518 6555
+ 6499 358
+ 6502 6386
= 6558 6545
+ 0 116
= 6386 6560
refl 358
law 6562
subst 6561 357 6408 6469 6563
refl 6557
law 6565
subst 6559 358 6500 6564 6566
+ 0 6386
= 6387 6568
= 6385 6435
refl 356
law 6571
subst 6570 355 6409 6461 6572
refl 359
law 6574
subst 6569 356 6499 6573 6575
subst 6388 6557 6501 6567 6576
subst 6388 6501 6412 6556 6577
subst 6388 6412 6390 6498 6578
subst 6388 6390 360 6407 6579
intro 6580
intro 6581
gen 6582
gen 6583
gen 6584
gen 6585
gen 6586
gen 6587
gen 6588
mp 370 6384 6589
intro 6590
+ 690 8
= 0 6592
= 6592 0
= 6592 16
refl 344
law 6596
subst 6595 343 1 2172 6597
subst 6594 5 0 5636 6598
subst 6593 344 0 6599 6597
subst 269 0 344 6600 567
intro 6601
gen 6602
gen 6603
gen 6604
mp 349 6591 6605
intro 6606
spec 17 54 5366
= 0 3062
= 3062 0
s 2
s 1010
= 6612 173
refl 6611
law 6614
subst 6613 2 0 1123 6615
addS 0 1
law 6617
subst 6610 6611 173 6616 6618
refl 3167
law 6620
subst 6609 3167 173 6619 6621
subst 834 3167 209 6608 6622
gen 6623
mp 342 6607 6624
intro 6625
= 353 0
+ 20 101
= 6628 28
refl 5349
law 6630
subst 6629 20 0 567 6631
+ 0 101
= 353 6633
refl 333
law 6635
subst 6634 101 8 567 6636
subst 6627 5349 11 6632 6637
intro 6638
intro 6639
gen 6640
gen 6641
gen 6642
gen 6643
mp 340 6626 6644
intro 6645
imp 184 83
spec 221 0 567
spec 220 8 6648
mp 6647 6649 567
mp 166 567 6650
intro 6651
dne 6652
intro 6653
gen 6654
gen 6655
mp 332 6646 6656
intro 6657
imp 4340 295
imp 6659 83
= 101 20
imp 6661 83
imp 93 6662
+ 262 101
= 6664 225
imp 6665 83
imp 560 6666
imp 6667 83
+ 5464 116
= 6669 350
imp 6670 83
imp 1801 6671
imp 6672 83
imp 2006 83
imp 40 6674
imp 6675 83
imp 5714 6676
imp 6673 6677
= 576 1805
imp 6679 83
all 6680
imp 6681 83
* 350 101
+ 6683 225
= 6684 1805
imp 6685 83
imp 6682 6686
imp 6687 83
imp 581 83
imp 268 6689
imp 6690 83
imp 5738 6691
imp 6688 6692
all 6693
* 1805 116
+ 6695 20
= 6696 4675
imp 6697 83
imp 5748 6698
imp 6699 83
imp 5764 5716
imp 6700 6701
all 6702
all 6703
spec 5797 8 5814
spec 6704 101 6705
spec 6694 0 6706
spec 6678 20 6707
mp 6668 6708 567
mp 5681 6709 567
mp 6661 567 567
intro 6711
intro 6712
mp 6663 6710 6713
intro 6714
dne 6715
intro 6716
mp 5681 6717 5831
mp 6661 567 6718
intro 6719
gen 6720
mp 5675 567 6721
intro 6722
dne 6723
intro 6724
mp 5676 6725 5845
intro 6726
mp 5284 6727 5853
intro 6728
= 1 101
imp 6730 83
= 5 116
imp 6732 83
all 6733
imp 6734 83
spec 5608 101 5609
spec 91 101 567
mp 6735 6736 6737
subst 171 1 101 567 1724
mp 4635 567 6739
intro 6740
mp 6731 6738 6741
mp 5280 5866 6742
mp 5679 6729 6743
intro 6744
mp 4340 567 567
mp 294 6746 567
intro 6747
mp 6660 6745 6748
mp 40 567 6749
intro 6750
gen 6751
mp 296 567 6752
intro 6753
dne 6754
intro 6755
mp 297 567 567
intro 6757
intro 6758
mp 299 567 6759
intro 6760
dne 6761
mp 297 6756 6762
intro 6763
mp 291 567 567
intro 6765
intro 6766
mp 299 567 6767
intro 6768
dne 6769
mp 291 6764 6770
intro 6771
mp 301 567 567
intro 6773
intro 6774
mp 303 567 6775
intro 6776
dne 6777
mp 287 6778 5615
mp 300 6772 6779
mp 93 567 6780
intro 6781
subst 5373 0 101 5635 5382
mp 283 567 567
intro 6784
intro 6785
mp 303 567 6786
intro 6787
dne 6788
mp 281 6789 567
subst 269 101 0 6783 6790
mp 93 567 6791
intro 6792
mp 5567 6782 6793
intro 6794
dne 6795
intro 6796
intro 6797
gen 6798
gen 6799
gen 6800
gen 6801
mp 328 6658 6802
intro 6803
= 225 173
imp 6805 83
all 6806
spec 214 116 567
= 209 246
imp 6809 83
all 6810
imp 6811 83
= 224 8
imp 6813 83
all 6814
imp 6815 83
imp 6816 213
imp 6301 6817
spec 3083 148 3085
spec 6818 116 6819
spec 6008 20 6009
mp 5605 6821 5384
mp 6812 6820 6822
intro 5829
intro 6824
mp 256 567 6825
intro 6826
dne 6827
mp 251 6823 6828
mp 512 6808 6829
imp 268 83
imp 574 6831
imp 6832 83
= 224 9
imp 6834 83
all 6835
imp 6836 83
* 173 116
+ 6838 101
= 6839 350
imp 6840 83
imp 6837 6841
imp 6842 83
* 173 20
+ 6844 8
= 6845 350
imp 6846 83
imp 153 6847
imp 6848 83
= 102 225
imp 6850 83
all 6851
imp 6852 83
= 4777 8
imp 6854 83
all 6855
imp 6856 83
imp 4871 581
imp 6857 6858
spec 194 116 567
spec 6859 20 6860
= 247 148
imp 6862 83
all 6863
imp 6864 83
* 9 101
+ 6866 20
= 6867 1805
+ 58 116
= 6869 1805
imp 6870 5360
imp 6868 6871
imp 6865 6872
= 224 246
imp 6874 83
all 6875
imp 6876 83
* 148 8
+ 6878 101
= 6879 4675
+ 6057 225
= 6881 4675
imp 6882 184
imp 6880 6883
imp 6877 6884
all 6885
= 569 223
imp 6887 83
all 6888
imp 6889 83
+ 6074 116
= 6891 5772
+ 380 20
= 6893 5772
imp 6894 184
imp 6892 6895
imp 6890 6896
all 6897
all 6898
= 232 5798
= 235 5798
imp 6901 184
imp 6900 6902
imp 230 6903
all 6904
all 6905
all 6906
v n11
= 232 6908
= 235 6908
imp 6910 184
imp 6909 6911
imp 230 6912
all 6913
all 6914
all 6915
all 6916
spec 244 350 567
spec 6917 0 6918
spec 6907 8 6919
spec 6899 101 6920
spec 6886 20 6921
spec 6873 116 6922
mp 153 6923 567
mp 6846 6924 567
mp 6840 6925 567
mp 2968 6861 6926
= 569 148
imp 6928 83
all 6929
imp 6930 83
* 9 225
+ 6932 116
= 6933 1805
+ 58 20
= 6935 1805
imp 6936 4871
imp 6934 6937
imp 6931 6938
= 576 246
imp 6940 83
all 6941
imp 6942 83
+ 6878 225
= 6944 4675
+ 6057 101
= 6946 4675
imp 6947 184
imp 6945 6948
imp 6943 6949
all 6950
s 1805
+ 6952 0
= 6953 223
imp 6954 83
all 6955
imp 6956 83
+ 6074 350
= 6958 5772
imp 6959 6895
imp 6957 6960
all 6961
all 6962
spec 6907 101 6919
spec 6963 8 6964
spec 6951 116 6965
spec 6939 20 6966
mp 6837 6967 567
mp 6840 6968 567
mp 6846 6969 567
mp 6853 6927 6970
mp 574 567 6971
+ 6838 8
= 6839 6973
= 6560 45
imp 6975 574
= 6435 16
imp 6977 4255
all 6978
spec 49 101 567
spec 6979 8 6980
spec 6976 6838 6981
= 6933 0
= 1805 0
= 6867 6935
refl 116
law 6986
subst 5477 116 20 6971 6987
refl 6845
law 6989
subst 6985 20 116 6988 6990
= 0 6867
subst 6992 6845 350 567 6990
subst 6984 6845 6973 6991 6993
subst 6983 350 6973 6994 567
mp 6974 6982 6995
mp 268 6972 6996
intro 6997
intro 6998
mp 6846 567 567
intro 7000
intro 7001
mp 6848 567 7002
intro 7003
dne 7004
mp 6846 6999 7005
intro 7006
mp 153 567 567
intro 7008
intro 7009
mp 6848 567 7010
intro 7011
dne 7012
mp 153 7007 7013
intro 7014
+ 5534 20
= 7016 1805
imp 7017 83
imp 1390 7018
imp 7019 83
subst 7020 225 173 567 567
mp 6849 7015 7021
intro 7022
mp 6840 567 567
intro 7024
intro 7025
mp 6842 567 7026
intro 7027
dne 7028
mp 6840 7023 7029
intro 7030
mp 6837 567 567
intro 7032
intro 7033
mp 6842 567 7034
intro 7035
dne 7036
mp 6837 7031 7037
intro 7038
= 569 8
imp 7040 83
all 7041
imp 7042 83
+ 6408 116
= 7044 1805
imp 7045 83
imp 7043 7046
imp 7047 83
subst 7048 225 173 567 567
mp 6843 7039 7049
mp 6833 567 7050
intro 7051
gen 7052
mp 6807 6830 7053
intro 7054
dne 7055
intro 7056
intro 7057
gen 7058
gen 7059
gen 7060
gen 7061
gen 7062
gen 7063
mp 280 6804 7064
intro 7065
* 226 20
+ 7067 116
s 7068
+ 7069 0
= 7070 7068
imp 7071 83
all 7072
imp 7073 83
spec 161 232 567
* 226 8
+ 7076 101
+ 7077 0
= 7078 7068
imp 7079 83
all 7080
imp 7081 83
= 7070 7077
imp 7083 83
all 7084
imp 7085 83
* 575 101
+ 7087 225
s 7088
+ 7089 0
* 575 20
+ 7091 116
= 7090 7092
imp 7093 83
all 7094
imp 7095 83
+ 7092 0
= 7097 8
imp 7098 83
all 7099
imp 7100 83
= 7090 8
imp 7102 83
all 7103
imp 7104 83
imp 7101 7105
imp 7096 7106
* 6952 116
+ 7108 350
s 7109
+ 7110 0
= 7111 20
imp 7112 83
all 7113
imp 7114 83
= 7111 8
imp 7116 83
all 7117
imp 7118 83
imp 97 7119
imp 7115 7120
all 7121
s 232
spec 114 7123 567
spec 7122 235 7124
spec 7107 232 7125
+ 7067 226
+ 7127 0
= 7128 7077
imp 7129 83
all 7130
imp 7131 83
= 7070 7127
imp 7133 83
all 7134
imp 7135 83
+ 7087 575
= 7090 7137
imp 7138 83
all 7139
imp 7140 83
+ 7137 0
= 7142 8
imp 7143 83
all 7144
imp 7145 83
imp 7146 7105
imp 7141 7147
spec 7122 6321 7124
spec 7148 235 7149
+ 7067 223
+ 7151 0
= 7152 7127
imp 7153 83
all 7154
imp 7155 83
= 7070 7151
imp 7157 83
all 7158
imp 7159 83
+ 7087 226
= 7090 7161
imp 7162 83
all 7163
imp 7164 83
+ 7161 0
= 7166 8
imp 7167 83
all 7168
imp 7169 83
imp 7170 7105
imp 7165 7171
+ 231 246
spec 7122 7173 7124
spec 7172 6321 7174
= 7123 7173
= 7069 0
imp 7177 7105
spec 99 7123 567
spec 7178 7173 7179
= 0 7151
addS 231 101
law 7182
refl 7173
law 7184
subst 7181 7173 7123 7183 7185
mp 7176 7180 7186
mp 7160 7175 7187
+ 7067 0
= 7189 7067
imp 7190 83
all 7191
imp 7192 83
+ 7087 0
= 7194 7087
imp 7195 83
all 7196
imp 7197 83
+ 7087 8
= 7166 7199
imp 7200 83
all 7201
imp 7202 83
imp 7043 7203
imp 7198 7204
+ 7108 0
= 7206 7108
imp 7207 83
all 7208
imp 7209 83
+ 7108 20
+ 7211 0
+ 7108 8
= 7212 7213
imp 7214 83
all 7215
imp 7216 83
imp 97 7217
imp 7210 7218
all 7219
s 4675
* 7221 225
+ 7222 0
= 7223 101
imp 7224 83
all 7225
imp 7226 83
+ 7222 20
+ 7228 0
= 7229 124
imp 7230 83
all 7231
imp 7232 83
imp 97 7233
imp 7227 7234
all 7235
all 7236
spec 133 231 567
spec 7237 231 7238
spec 7220 246 7239
spec 7205 223 7240
spec 86 231 567
mp 7193 7241 7242
mp 230 7243 567
mp 7156 7188 7244
mp 7136 7150 7245
+ 7076 0
= 7247 7077
imp 7248 83
all 7249
imp 7250 83
= 7128 7076
imp 7252 83
all 7253
imp 7254 83
= 7142 7091
imp 7256 83
all 7257
imp 7258 83
+ 7091 0
= 7260 8
imp 7261 83
all 7262
imp 7263 83
imp 7264 7146
imp 7259 7265
+ 7108 6952
+ 7267 0
= 7268 20
imp 7269 83
all 7270
imp 7271 83
= 7268 8
imp 7273 83
all 7274
imp 7275 83
imp 97 7276
imp 7272 7277
all 7278
spec 114 6321 567
spec 7279 234 7280
spec 7266 235 7281
* 226 148
+ 7283 0
= 7284 7076
imp 7285 83
all 7286
imp 7287 83
= 7128 7283
imp 7289 83
all 7290
imp 7291 83
* 575 246
= 7142 7293
imp 7294 83
all 7295
imp 7296 83
+ 7293 0
= 7298 8
imp 7299 83
all 7300
imp 7301 83
imp 7302 7146
imp 7297 7303
spec 7279 6317 7280
spec 7304 234 7305
= 6321 6317
= 7127 0
imp 7308 7146
spec 99 6321 567
spec 7309 6317 7310
= 0 7283
mulS 223 8
law 7313
refl 6317
law 7315
subst 7312 6317 6321 7314 7316
mp 7307 7311 7317
mp 7292 7306 7318
= 569 226
imp 7320 83
all 7321
imp 7322 83
= 576 575
imp 7324 83
all 7325
imp 7326 83
* 575 8
= 7298 7328
imp 7329 83
all 7330
imp 7331 83
imp 1390 7332
imp 7327 7333
= 6953 6952
imp 7335 83
all 7336
imp 7337 83
* 6952 20
+ 7339 0
* 6952 8
= 7340 7341
imp 7342 83
all 7343
imp 7344 83
imp 97 7345
imp 7338 7346
all 7347
+ 7221 0
= 7349 101
imp 7350 83
all 7351
imp 7352 83
* 7221 20
+ 7354 0
= 7355 137
imp 7356 83
all 7357
imp 7358 83
imp 97 7359
imp 7353 7360
all 7361
all 7362
spec 146 223 567
spec 7363 223 7364
spec 7348 9 7365
spec 7334 0 7366
spec 86 223 567
mp 7323 7367 7368
mp 166 7369 567
mp 7288 7319 7370
mp 7255 7282 7371
= 235 235
spec 7249 20 567
refl 235
law 7375
mp 7373 7374 7376
intro 7377
mp 7251 7372 7378
mp 7132 7246 7379
mp 7086 7126 7380
= 235 232
= 7077 0
imp 7383 7101
spec 99 235 567
spec 7384 232 7385
= 0 7068
refl 232
law 7388
subst 7387 232 225 567 7389
subst 7383 225 232 7390 567
mp 7382 7386 7391
mp 7082 7381 7392
mp 7074 7075 7393
intro 7394
mp 166 7395 6650
intro 7396
dne 7397
intro 7398
intro 7399
intro 7400
gen 7401
gen 7402
gen 7403
gen 7404
gen 7405
gen 7406
mp 245 7066 7407
intro 7408
imp 5373 83
spec 190 0 567
spec 189 8 7411
imp 110 83
imp 7413 475
spec 186 8 567
spec 7414 0 7415
mp 180 7416 567
mp 184 7412 7417
imp 269 110
spec 99 8 567
spec 7419 0 7420
subst 5373 0 8 567 5382
mp 93 7421 7422
mp 97 567 7423
intro 7424
mp 7410 7418 7425
intro 7426
gen 7427
gen 7428
mp 222 7409 7429
intro 7430
spec 178 0 567
mp 172 7432 5983
intro 7433
gen 7434
mp 215 7431 7435
intro 7436
mp 199 5356 567
intro 7438
intro 7439
gen 7440
gen 7441
gen 7442
mp 208 7437 7443
intro 7444
= 149 20
imp 7446 83
all 7447
imp 7448 83
spec 161 8 567
= 247 20
imp 7451 83
all 7452
imp 7453 83
imp 97 1390
imp 7454 7455
= 224 20
imp 7457 83
all 7458
imp 7459 83
imp 97 6816
imp 7460 7461
all 7462
spec 114 9 567
spec 7463 0 7464
spec 7456 8 7465
imp 270 1390
imp 110 7467
spec 190 8 567
spec 7468 0 7469
mp 97 7470 567
mp 167 7471 567
mp 166 7466 7472
mp 184 7473 567
mp 7449 7450 7474
intro 7475
dne 7476
intro 7477
intro 7478
gen 7479
gen 7480
mp 195 7445 7481
intro 7482
mp 172 7432 567
spec 4571 0 567
+ 223 8
= 7486 0
= 0 122
refl 124
law 7489
subst 7488 124 20 567 7490
subst 305 20 124 7491 6022
= 7486 117
+ 54 6633
+ 101 173
+ 116 9
= 0 7496
= 7496 0
+ 101 209
+ 116 513
= 7500 0
+ 54 102
+ 54 4341
= 7503 209
= 117 6560
spec 18 101 567
spec 7505 0 7506
refl 7502
law 7508
subst 7504 102 6633 7507 7509
+ 116 209
+ 54 117
= 7511 7512
+ 225 11
+ 8 516
= 7514 7515
all 7516
spec 37 101 567
spec 7517 54 7518
spec 7513 0 7519
subst 7501 7502 7494 7510 7520
= 7496 117
refl 7495
law 7523
subst 7522 173 209 6623 7524
subst 7498 7499 7494 7521 7525
subst 7497 7495 7494 7526 7524
+ 616 0
+ 635 8
= 7529 0
+ 635 0
= 7531 7512
spec 4790 101 4791
spec 7532 0 7533
subst 7530 7502 7494 7510 7534
= 7486 16
= 223 0
spec 7505 54 7506
= 0 3229
= 3229 0
+ 101 1
s 7541
+ 116 1
s 7543
= 7544 173
add0 101
law 7546
refl 7542
law 7548
subst 7545 7541 101 7547 7549
addS 101 1
law 7551
subst 7540 7542 246 7550 7552
refl 3048
law 7554
subst 7539 3048 246 7553 7555
subst 7537 3048 616 7538 7556
refl 247
law 7558
subst 7536 246 616 7557 7559
subst 7487 7528 7494 7535 7560
subst 7487 7494 7495 7527 7561
subst 7493 173 8 6052 7562
subst 7487 124 20 7492 7563
mp 7451 7485 7564
intro 7565
mp 4573 567 7566
intro 7567
gen 7568
mp 176 7484 7569
intro 7570
dne 7571
mp 7454 567 7572
intro 7573
= 101 102
= 0 7541
refl 2360
law 7577
subst 7576 2360 20 2362 7578
subst 7575 1 0 5981 7579
subst 964 28 8 567 7580
mp 40 567 7581
intro 7582
dne 7583
mp 7454 567 7584
intro 7585
mp 172 7574 7586
intro 7587
dne 7588
mp 7454 567 7589
intro 7590
gen 7591
mp 96 567 7592
intro 7593
dne 7594
intro 7595
intro 7596
gen 7597
gen 7598
mp 191 7483 7599
intro 7600
= 11 148
imp 7602 83
all 7603
imp 7604 83
imp 329 7605
all 7606
imp 186 7607
all 7608
imp 91 83
imp 7610 555
all 7611
ind 186
mp 91 567 5916
intro 7614
dne 7615
intro 7616
gen 7617
mp 7612 7613 7618
= 28 246
imp 7620 83
all 7621
imp 7622 83
= 11 223
imp 7624 83
all 7625
imp 7626 83
spec 155 0 567
spec 154 20 7628
spec 5361 0 567
imp 1821 6837
spec 155 20 567
spec 7631 0 7632
mp 110 7633 567
subst 6816 173 8 6052 7634
mp 7454 567 7635
intro 7636
mp 7413 7630 7637
mp 475 7629 7638
subst 7627 173 8 6052 7639
mp 7623 567 7640
intro 7641
gen 7642
mp 176 7484 7643
intro 7644
dne 7645
mp 7605 567 7646
intro 7647
= 11 246
imp 7649 83
all 7650
imp 7651 83
spec 91 9 567
subst 7652 1 0 5981 7653
mp 7605 567 7654
intro 7655
mp 172 7648 7656
intro 7657
dne 7658
intro 7659
gen 7660
intro 7661
gen 7662
mp 7609 7619 7663
mp 187 7601 7664
intro 7665
= 173 1
imp 7667 83
= 9 173
imp 7669 83
all 7670
imp 7671 83
imp 7668 7672
imp 178 7673
all 7674
imp 1718 83
= 1 173
imp 7677 83
all 7678
imp 7679 83
imp 7676 7680
ind 178
mp 1718 567 1724
intro 7683
dne 7684
intro 7685
mp 7681 7682 7686
= 173 173
spec 7670 0 567
refl 173
law 7690
mp 7688 7689 7691
intro 7692
intro 7693
intro 7694
gen 7695
mp 7675 7687 7696
mp 179 7666 7697
intro 7698
mp 166 7466 567
spec 99 0 567
spec 98 8 7701
subst 459 8 0 567 6051
mp 5373 7702 7703
mp 184 7700 7704
mp 7449 7450 7705
intro 7706
intro 7707
gen 7708
gen 7709
mp 170 7699 7710
intro 7711
nz 0
law 7713
+ 8 173
= 7715 1010
= 1445 2
= 9 1
imp 7717 7718
+ 0 148
= 7720 16
imp 7721 4485
all 7722
spec 49 173 567
spec 7723 1 7724
spec 7719 8 7725
+ 20 9
= 7727 0
+ 148 8
= 7729 0
= 0 2360
refl 1010
law 7732
subst 7731 1010 8 1012 7733
subst 7730 8 1010 7734 567
+ 54 16
= 0 7729
+ 598 8
= 7738 0
+ 54 21
= 7740 209
spec 5543 0 5544
refl 4788
law 7743
subst 7741 11 16 7742 7744
+ 54 28
= 2954 7746
spec 4790 8 4791
spec 7747 0 7748
subst 7739 4788 7736 7745 7749
= 7729 16
spec 5543 54 5544
= 0 3029
s 2360
= 7754 173
refl 6612
law 7756
subst 7755 1010 8 1012 7757
addS 8 1
law 7759
subst 3241 6612 9 7758 7760
refl 3062
law 7762
subst 7753 3062 9 7761 7763
subst 840 3062 513 7752 7764
refl 10
law 7766
subst 7751 9 513 7765 7767
subst 7730 2949 7736 7750 7768
subst 7737 10 7736 7769 7767
= 3595 7746
+ 101 11
+ 8 102
= 7772 7773
all 7774
spec 37 8 567
spec 7775 54 7776
spec 7771 0 7777
subst 2023 4788 7736 7745 7778
= 7727 28
refl 7715
law 7781
subst 7780 173 209 6623 7782
subst 7728 1883 7736 7779 7783
subst 7728 7736 10 7770 7784
subst 7728 10 1010 7735 7785
mp 7716 7726 7786
mp 7667 7714 7787
mp 83 567 7788
intro 7789
gen 7790
mp 159 567 7791
intro 7792
dne 7793
intro 7794
gen 7795
mp 162 7712 7796
intro 7797
spec 6863 0 567
+ 246 8
= 7800 173
= 0 124
refl 28
law 7803
subst 7802 28 8 567 7804
subst 459 8 28 7805 6051
= 7800 0
+ 54 45
s 28
s 124
= 0 7810
= 7810 0
+ 45 54
+ 1826 54
= 7814 0
+ 0 598
= 1883 4788
spec 37 0 567
spec 36 54 7818
spec 7817 20 7819
+ 0 3029
+ 8 3048
= 7822 11
= 102 6633
spec 18 20 567
spec 7824 54 7825
refl 7821
law 7827
subst 7823 3029 598 7826 7828
+ 1826 0
= 7830 7773
spec 26 0 567
spec 25 20 7832
spec 7831 54 7833
subst 7815 7821 7816 7829 7834
subst 7815 7816 7808 7820 7835
s 45
= 0 7814
+ 45 1
s 7839
+ 1826 1
s 7841
= 7842 173
add0 45
law 7844
refl 7840
law 7846
subst 7843 7839 45 7845 7847
addS 45 1
law 7849
subst 7815 7840 7837 7848 7850
refl 7813
law 7852
subst 7838 7813 7837 7851 7853
= 7810 173
spec 7824 0 7825
refl 7809
law 7857
subst 7855 28 45 7856 7858
subst 7812 7837 7813 7854 7859
subst 7812 7813 7808 7836 7860
subst 7811 7809 7808 7861 7858
+ 616 8
= 7863 0
+ 54 124
= 7865 209
refl 7746
law 7867
subst 7866 28 45 7856 7868
= 7528 7502
spec 4790 20 4791
spec 7870 0 7871
subst 7864 7746 7808 7869 7872
= 7800 16
= 0 3048
= 7542 173
refl 7754
law 7877
subst 7876 2360 20 2362 7878
addS 20 1
law 7880
subst 4535 7754 148 7879 7881
refl 3029
law 7883
subst 7875 3029 148 7882 7884
subst 1535 3029 598 7826 7885
refl 149
law 7887
subst 7874 148 598 7886 7888
subst 7807 2954 7808 7873 7889
subst 7807 7808 7809 7862 7890
subst 7801 28 8 7806 7891
mp 150 7799 7892
intro 7893
mp 6865 567 7894
intro 7895
gen 7896
mp 96 567 7897
intro 7898
dne 7899
intro 7900
gen 7901
gen 7902
mp 156 7798 7903
intro 7904
* 225 101
+ 7906 0
= 7907 135
imp 7908 83
all 7909
imp 7910 83
* 350 116
+ 7912 0
= 7913 7906
imp 7914 83
all 7915
imp 7916 83
* 8 101
+ 7918 5285
+ 7906 7919
= 7920 135
spec 7915 7919 567
* 20 116
+ 7923 64
+ 7912 7924
= 7925 5534
+ 350 20
= 0 7927
refl 4348
law 7929
subst 7928 4348 116 567 7930
subst 5477 116 4348 7931 6987
* 7927 8
+ 7923 7933
+ 7912 7934
* 7927 0
= 7935 7936
= 0 4341
refl 102
law 7939
subst 7938 102 20 567 7940
subst 305 20 102 7941 6022
= 7935 0
* 101 225
+ 7918 7944
+ 6408 7945
+ 64 7946
* 4348 102
* 7927 4341
= 0 7949
= 7949 0
+ 8 225
* 7952 6633
+ 20 350
+ 8 116
* 7954 7955
= 7956 0
+ 64 7918
+ 6408 7944
+ 7958 7959
* 8 20
+ 7961 7923
* 116 350
+ 6416 7963
+ 7962 7964
= 7965 0
+ 7918 7959
+ 64 7967
+ 7923 7964
+ 7961 7969
+ 7961 0
= 7970 7971
+ 7923 6455
+ 7923 0
+ 6416 7974
= 7973 7975
+ 7944 11
+ 7944 0
+ 8 7978
= 7977 7979
all 7980
spec 37 7918 567
spec 7981 6408 7982
spec 7976 7944 7983
refl 7968
law 7985
subst 7972 7967 7946 7984 7986
+ 7962 0
+ 7961 7974
= 7988 7989
* 20 101
+ 7991 8
+ 7992 0
+ 7991 11
= 7993 7994
all 7995
spec 26 64 567
spec 7996 7918 7997
spec 7990 7959 7998
subst 7966 7968 7947 7987 7999
* 8 6633
* 225 6633
+ 8001 8002
* 20 7955
* 350 7955
+ 8004 8005
= 8006 0
+ 7958 8002
+ 7962 8005
= 8009 7988
= 8005 0
+ 357 7906
+ 5733 7912
= 8013 0
+ 6408 7906
+ 6416 7912
= 8016 6455
spec 6467 101 6468
refl 8015
law 8019
subst 8017 7906 7944 8018 8020
+ 0 7912
= 8013 8022
refl 8012
law 8024
subst 8023 357 6408 6469 8025
subst 8014 8015 7959 8021 8026
* 350 11
+ 5733 355
= 8028 8029
* 1805 11
+ 5759 6457
= 8031 8032
all 8033
spec 74 225 567
spec 8034 0 8035
spec 8030 101 8036
subst 8011 8012 7959 8027 8037
refl 8008
law 8039
subst 8010 8002 7959 8038 8040
+ 0 8005
= 8006 8042
= 8004 0
+ 59 7918
+ 69 7923
+ 0 7923
= 8046 8047
= 70 5529
spec 66 8 567
spec 8049 0 8050
refl 8045
law 8052
subst 8048 59 64 8051 8053
* 101 11
+ 137 292
= 8055 8056
all 8057
spec 74 8 567
spec 8058 0 8059
spec 72 101 8060
subst 8044 8045 7958 8054 8061
refl 8003
law 8063
subst 8043 8001 7958 8062 8064
subst 8007 8008 7960 8041 8065
* 7954 0
+ 70 355
= 8067 8068
* 124 0
+ 292 59
= 8070 8071
all 8072
spec 80 8 567
spec 8073 225 8074
spec 8069 6633 8075
subst 7957 8003 7960 8066 8076
subst 7957 7960 7947 8000 8077
* 7952 102
* 7954 4341
= 8080 8067
refl 8079
law 8082
subst 8081 102 6633 7507 8083
* 0 4341
= 7949 8085
spec 4779 8 4780
refl 7948
law 8088
subst 8086 4348 7952 8087 8089
subst 7951 8079 7953 8084 8090
subst 7951 7953 7947 8078 8091
subst 7950 7948 7947 8092 8089
+ 6408 7918
+ 64 8094
+ 7944 8095
+ 6416 7923
+ 7961 8097
+ 7963 8098
= 8099 0
+ 7944 8094
+ 64 8101
+ 7963 8097
+ 7961 8103
= 8104 7971
= 8103 0
+ 7944 7918
+ 6408 8107
+ 7963 7923
+ 6416 8109
= 8110 6455
+ 7963 0
+ 0 7963
= 8112 8113
spec 18 7944 567
spec 8114 7918 8115
refl 8108
law 8117
subst 8111 8107 7945 8116 8118
+ 7963 6455
+ 6416 8112
= 8120 8121
* 225 1805
+ 8123 11
+ 8123 0
+ 8 8125
= 8124 8126
all 8127
spec 37 7944 567
spec 8128 6408 8129
spec 8122 7918 8130
subst 8106 8108 7946 8119 8131
refl 8102
law 8133
subst 8105 8101 7946 8132 8134
+ 7963 7971
+ 7961 8112
= 8136 8137
spec 8128 64 8129
spec 8138 8094 8139
subst 8100 8102 7947 8135 8140
* 4348 0
+ 7918 8142
+ 7944 8143
+ 7963 7934
= 8145 8112
= 7934 0
+ 64 6408
+ 7918 8148
+ 7961 6416
+ 7923 8150
= 8151 0
+ 7918 6408
+ 64 8153
+ 7923 6416
+ 7961 8155
= 8156 7971
= 7974 8047
spec 18 7918 567
spec 8158 6408 8159
refl 8154
law 8161
subst 8157 8153 8094 8160 8162
+ 7923 7971
= 8164 7989
spec 7981 64 7982
spec 8165 6408 8166
subst 8152 8154 8095 8163 8167
= 7934 7974
= 7933 0
* 7952 0
* 7954 8
= 8172 0
+ 59 357
+ 69 5733
= 8175 0
+ 64 357
+ 7961 5733
= 8178 7971
refl 8177
law 8180
subst 8179 357 6408 6469 8181
+ 0 5733
= 8175 8183
refl 8174
law 8185
subst 8184 59 64 8051 8186
subst 8176 8177 8148 8182 8187
spec 8069 0 8075
subst 8173 8174 8148 8188 8189
= 7933 64
refl 8142
law 8192
subst 8191 4348 7952 8087 8193
subst 8170 8171 8148 8190 8194
refl 8143
law 8196
subst 8169 8142 8148 8195 8197
subst 8147 8149 8095 8168 8198
refl 8144
law 8200
subst 8146 8143 8095 8199 8201
+ 0 7934
= 7935 8203
+ 7906 8143
refl 8205
law 8206
subst 8204 7906 7944 8018 8207
subst 7943 8144 8096 8202 8208
subst 7943 8096 7947 8141 8209
subst 7943 7947 7948 8093 8210
subst 7937 102 20 7942 8211
subst 7926 4348 116 7932 8212
mp 7921 7922 8213
intro 8214
mp 7917 567 8215
intro 8216
gen 8217
mp 105 567 8218
intro 8219
dne 8220
mp 7911 567 8221
intro 8222
gen 8223
mp 120 567 8224
intro 8225
dne 8226
intro 8227
intro 8228
gen 8229
gen 8230
gen 8231
gen 8232
mp 147 7905 8233
intro 8234
+ 225 101
+ 8236 0
= 8237 122
imp 8238 83
all 8239
imp 8240 83
+ 350 116
+ 8242 0
= 8243 8236
imp 8244 83
all 8245
imp 8246 83
+ 8236 11
= 8248 122
spec 8245 11 567
+ 8242 21
= 8251 6633
+ 7927 0
= 8251 8253
= 8251 0
+ 8 1868
+ 0 8256
+ 4348 102
+ 7927 4341
= 0 8259
= 8259 0
+ 7952 6633
+ 7954 7955
= 8263 0
+ 0 1868
+ 8 8265
spec 7775 0 7776
spec 35 1868 8267
+ 225 6633
+ 8 8269
+ 350 7955
+ 20 8271
= 8272 28
= 8271 0
+ 0 8236
+ 8 8242
= 8276 11
spec 4779 101 4780
refl 8275
law 8279
subst 8277 8236 1868 8278 8280
+ 1805 11
+ 8 4878
= 8282 8283
all 8284
spec 37 225 567
spec 8285 0 8286
spec 6536 101 8287
subst 8274 8275 8265 8281 8288
refl 8270
law 8290
subst 8273 8269 8265 8289 8291
+ 7954 0
+ 20 4777
= 8293 8294
+ 124 0
= 8296 7772
all 8297
spec 26 8 567
spec 8298 225 8299
spec 8295 6633 8300
subst 8264 8270 8266 8292 8301
subst 8264 8266 8257 8268 8302
+ 7952 102
+ 7954 4341
= 8305 8293
refl 8304
law 8307
subst 8306 102 6633 7507 8308
+ 0 4341
= 8259 8310
refl 8258
law 8312
subst 8311 4348 7952 8087 8313
subst 8261 8304 8262 8309 8314
subst 8261 8262 8257 8303 8315
subst 8260 8258 8257 8316 8313
+ 1868 16
+ 116 350
+ 8319 5349
= 8320 0
+ 0 7952
+ 101 8322
+ 8 7954
+ 116 8324
= 8325 0
+ 101 7952
+ 0 8327
+ 116 7954
+ 8 8329
= 8330 11
+ 116 28
+ 20 117
= 8332 8333
spec 7517 8 7518
spec 8334 225 8335
refl 8328
law 8337
subst 8331 8327 8256 8336 8338
+ 116 11
+ 8 117
= 8340 8341
spec 7517 0 7518
spec 8342 7952 8343
subst 8326 8328 8257 8339 8344
+ 225 16
+ 101 8346
+ 350 5349
+ 116 8348
= 8349 117
= 8348 0
+ 0 4348
+ 8 7927
= 8353 11
refl 8352
law 8355
subst 8354 4348 7952 8087 8356
spec 6536 8 8287
subst 8351 8352 8322 8357 8358
refl 8347
law 8360
subst 8350 8346 8322 8359 8361
+ 8319 0
+ 116 4777
= 8363 8364
+ 4348 0
= 8366 7514
all 8367
spec 26 101 567
spec 8368 225 8369
spec 8365 16 8370
subst 8321 8347 8323 8362 8371
subst 8321 8323 8257 8345 8372
+ 1868 11
+ 8319 21
= 8375 8363
refl 8374
law 8377
subst 8376 11 16 7742 8378
+ 0 21
= 8251 8380
refl 8248
law 8382
subst 8381 8236 1868 8278 8383
subst 8255 8374 8318 8379 8384
subst 8255 8318 8257 8373 8385
subst 8255 8257 8258 8317 8386
subst 8254 102 20 7942 8387
subst 8252 4348 116 7932 8388
mp 8249 8250 8389
intro 8390
mp 8247 567 8391
intro 8392
gen 8393
mp 105 567 8394
intro 8395
dne 8396
mp 8241 567 8397
intro 8398
gen 8399
mp 120 567 8400
intro 8401
dne 8402
intro 8403
intro 8404
gen 8405
gen 8406
gen 8407
gen 8408
mp 134 8235 8409
intro 8410
= 8340 20
spec 2966 11 567
+ 225 21
= 8414 0
= 8414 16
= 0 2969
refl 4341
law 8418
subst 8417 4341 101 567 8419
refl 101
law 8421
subst 5447 101 4341 8420 8422
+ 0 7955
+ 4341 0
+ 2969 8
= 0 8426
= 8426 0
+ 7955 0
+ 20 225
+ 8430 8
= 8431 0
+ 8 6560
spec 35 116 8267
+ 20 4348
= 8435 28
spec 6436 0 6437
refl 8341
law 8438
subst 8436 117 6560 8437 8439
+ 8430 0
+ 20 516
= 8441 8442
spec 8298 116 8299
spec 8443 0 8444
subst 8432 8341 8433 8440 8445
subst 8432 8433 8424 8434 8446
= 8426 16
spec 6436 8 6437
refl 8425
law 8450
subst 8448 4341 7955 8449 8451
subst 8428 8429 8424 8447 8452
subst 8427 8425 8424 8453 8451
+ 116 16
+ 225 5349
= 8456 0
+ 8 2969
= 8458 11
refl 8310
law 8460
subst 8459 4341 7955 8449 8461
spec 6537 0 6538
spec 7516 8 8463
subst 8457 8310 8424 8462 8464
= 8414 516
refl 8340
law 8467
subst 8466 11 16 7742 8468
subst 8415 8455 8424 8465 8469
subst 8415 8424 8425 8454 8470
subst 8416 4341 101 8423 8471
subst 8415 102 20 7942 8472
mp 8412 8413 8473
intro 8474
mp 2968 567 8475
intro 8476
gen 8477
mp 105 567 8478
intro 8479
dne 8480
mp 564 567 8481
intro 8482
gen 8483
mp 105 567 8484
intro 8485
dne 8486
intro 8487
intro 8488
gen 8489
gen 8490
gen 8491
mp 115 8411 8492
intro 8493
= 1010 0
spec 95 1 567
= 2360 0
subst 8497 8 0 567 1012
mp 8495 8496 8498
intro 8499
intro 8500
gen 8501
gen 8502
mp 100 8494 8503
intro 8504
spec 89 0 567
mp 6 8506 5636
intro 8507
gen 8508
mp 92 8505 8509
intro 8510
spec 84 1 567
mp 3 8512 1123
intro 8513
gen 8514
mp 87 8511 8515
intro 8516
* 333 8
= 8518 0
* 0 21
* 8 333
= 8521 0
+ 5529 64
+ 7918 7961
= 8524 0
+ 70 64
+ 137 7961
= 8527 5397
spec 66 0 567
spec 65 8 8529
refl 8526
law 8531
subst 8528 64 59 8530 8532
+ 0 7961
= 8524 8534
spec 65 20 8529
refl 8523
law 8537
subst 8535 5529 70 8536 8538
subst 8525 8526 77 8533 8539
* 8 102
+ 7918 59
= 8541 8542
spec 74 0 567
spec 73 20 8544
spec 8543 8 8545
subst 8522 8523 77 8540 8546
* 333 0
* 0 333
= 8548 8549
spec 66 21 567
spec 8550 0 8551
subst 8519 8520 77 8547 8552
gen 8553
gen 8554
gen 8555
mp 81 8517 8556
intro 8557
* 20 7715
* 20 173
+ 69 8560
= 8559 8561
imp 72 8562
all 8563
* 8 2
+ 59 5320
= 8565 8566
ind 72
* 20 1010
= 8569 0
= 69 0
+ 59 1
+ 69 1
= 8573 394
= 0 5324
refl 5320
law 8576
subst 8575 5320 1 5329 8577
refl 8572
law 8579
subst 8574 1 5320 8578 8580
= 0 8573
add0 59
law 8583
subst 8582 8572 59 8584 8580
subst 8571 8572 8566 8581 8585
= 8569 70
refl 8565
law 8588
subst 8587 2 0 1123 8589
subst 8570 59 8566 8586 8590
mp 8567 8568 8591
* 101 7727
= 8593 0
* 20 12
s 21
* 101 8596
= 8597 0
+ 68 20
* 101 21
+ 8600 101
= 8601 0
+ 71 20
+ 414 137
+ 8604 101
= 8605 0
+ 70 20
+ 69 8607
+ 137 101
+ 414 8609
= 8610 415
* 101 9
= 0 8612
mulS 20 0
law 8614
refl 8560
law 8616
subst 8613 8560 8607 8615 8617
refl 8608
law 8619
subst 8611 8607 8560 8618 8620
+ 8604 0
+ 414 5397
= 8622 8623
+ 5695 0
+ 252 11
= 8625 8626
all 8627
spec 26 69 567
spec 8628 70 8629
spec 8624 20 8630
subst 8606 8608 8561 8621 8631
= 8601 6633
refl 8599
law 8634
subst 8633 68 71 567 8635
subst 8602 8603 8561 8632 8636
mulS 20 11
law 8638
subst 8598 8599 8561 8637 8639
= 8593 292
addS 8 0
law 8642
refl 8559
law 8644
subst 8641 7715 12 8643 8645
subst 8594 8595 8561 8640 8646
intro 8647
gen 8648
mp 8564 8592 8649
gen 8650
gen 8651
mp 75 8558 8652
intro 8653
* 8 173
* 173 8
= 8655 8656
imp 65 8657
all 8658
= 4767 51
ind 65
= 5320 0
= 0 667
refl 51
law 8664
subst 8663 51 1 1024 8665
mul0 0
law 8667
subst 8662 1 51 8666 8668
mp 8660 8661 8669
* 20 9
= 8671 0
+ 59 8
+ 69 20
= 8674 0
+ 64 8
* 9 20
= 0 8677
spec 62 0 567
spec 61 8 8679
refl 8656
law 8681
subst 8678 8656 8676 8680 8682
= 8674 45
refl 8673
law 8685
subst 8684 59 64 567 8686
subst 8675 8676 8656 8683 8687
mulS 8 0
law 8689
subst 8672 8673 8656 8688 8690
intro 8691
gen 8692
mp 8659 8670 8693
gen 8694
mp 67 8654 8695
intro 8696
* 9 173
+ 8655 173
= 8698 8699
imp 61 8700
all 8701
+ 4767 1
= 6192 8703
ind 61
= 6196 0
= 0 5321
add0 4767
law 8708
refl 8703
law 8710
subst 8707 8703 4767 8709 8711
= 0 5320
refl 4767
law 8714
subst 8713 4767 1 8668 8715
subst 1713 4767 8703 8712 8716
subst 8706 1 8703 8717 6200
mp 8704 8705 8718
* 148 9
= 8720 0
+ 6878 148
= 8722 0
+ 60 9
+ 69 8
+ 8725 148
= 8726 0
+ 60 8
s 8728
+ 8725 20
s 8730
= 8731 0
+ 8673 0
s 8733
+ 8674 8
s 8735
= 8736 0
+ 8673 173
+ 8674 9
= 8739 1445
= 0 8671
refl 8655
law 8742
subst 8741 8655 8673 8690 8743
refl 8738
law 8745
subst 8740 8673 8655 8744 8746
= 0 8739
addS 8673 0
law 8749
subst 8748 8738 8734 8750 8746
subst 8737 8738 8699 8747 8751
= 8731 173
+ 8725 0
+ 394 8
= 8754 8755
+ 5627 0
+ 415 8
= 8757 8758
all 8759
spec 32 59 567
spec 8760 0 8761
spec 8756 8 8762
refl 8729
law 8764
subst 8753 8728 8733 8763 8765
subst 8732 8734 8699 8752 8766
addS 60 8
law 8768
subst 8727 8729 8699 8767 8769
= 8722 7720
subst 8771 58 60 567 6336
subst 8723 8724 8699 8770 8772
mulS 9 0
law 8774
subst 8721 6334 8699 8773 8775
intro 8776
gen 8777
mp 8702 8719 8778
gen 8779
mp 63 8697 8780
intro 8781
* 54 173
= 8783 173
imp 56 8784
all 8785
* 54 1
= 8787 1
ind 56
mul0 54
law 8790
mp 8788 8789 8791
* 54 9
= 8793 0
= 665 0
s 925
s 858
= 8797 0
s 55
s 659
= 8800 173
refl 8799
law 8802
subst 8801 55 0 567 8803
= 8797 173
add0 55
law 8806
refl 8796
law 8808
subst 8805 925 55 8807 8809
subst 8798 8799 173 8804 8810
addS 55 1
law 8812
subst 8795 8796 173 8811 8813
mulS 54 0
law 8815
subst 8794 763 173 8814 8816
intro 8817
gen 8818
mp 8786 8792 8819
mp 57 8782 8820
intro 8821
* 1 173
= 8823 1
imp 52 8824
all 8825
* 1 1
= 8827 1
ind 52
mul0 1
law 8830
mp 8828 8829 8831
* 1 9
= 8833 0
= 1037 0
add0 51
law 8836
subst 8835 51 1 567 8837
mulS 1 0
law 8839
subst 8834 1082 1 8838 8840
intro 8841
gen 8842
mp 8826 8832 8843
mp 53 8822 8844
intro 8845
= 102 28
imp 8847 6661
= 117 11
imp 8849 2152
all 8850
spec 43 20 567
spec 8851 8 8852
spec 8848 0 8853
= 124 0
subst 2759 16 11 5367 567
subst 8855 45 11 8856 7856
mp 39 8854 8857
intro 8858
gen 8859
gen 8860
gen 8861
mp 50 8846 8862
intro 8863
+ 20 173
= 8865 7715
imp 8866 40
imp 41 8867
all 8868
= 1010 2
imp 8870 93
ind 41
subst 8497 2 0 1123 567
subst 269 1010 0 8873 7734
intro 8874
mp 8871 8872 8875
= 7809 12
inj 28 11
law 8878
+ 101 9
= 8880 0
subst 8881 7715 12 8643 567
= 0 8880
addS 20 0
law 8884
refl 8865
law 8886
subst 8883 8865 7809 8885 8887
subst 7812 8865 12 8882 8888
mp 8877 8879 8889
mp 39 567 8890
intro 8891
intro 8892
gen 8893
mp 8869 8876 8894
gen 8895
gen 8896
mp 44 8864 8897
intro 8898
+ 101 21
= 8900 0
+ 333 8
= 8902 0
+ 5349 0
+ 6628 0
+ 20 102
= 8905 8906
spec 8298 20 8299
spec 8907 0 8908
= 8902 16
spec 7824 8 7825
refl 22
law 8912
subst 8910 21 5349 8911 8913
subst 8903 8904 34 8909 8914
= 0 8902
+ 101 28
= 1751 8917
= 8425 8340
all 8919
spec 26 20 567
spec 8920 8 8921
spec 8918 0 8922
subst 8916 22 23 8923 8913
subst 8901 22 34 8915 8924
gen 8925
gen 8926
gen 8927
mp 38 8899 8928
intro 8929
+ 20 16
+ 124 20
= 0 8932
spec 8920 0 8921
spec 8297 8 8934
refl 29
law 8936
subst 8933 29 8931 8935 8937
= 8900 102
refl 23
law 8940
subst 8939 11 16 7742 8941
subst 8901 8931 29 8938 8942
subst 8903 23 29 8943 8923
gen 8944
gen 8945
gen 8946
mp 33 8930 8947
intro 8948
+ 21 173
+ 20 7715
= 8950 8951
imp 24 8952
all 8953
+ 11 1
+ 8 2
= 8955 8956
ind 24
+ 21 1
= 8959 0
= 21 28
= 0 1010
refl 2
law 8963
subst 8962 2 0 1123 8964
refl 11
law 8966
subst 8961 0 2 8965 8967
add0 11
law 8969
subst 8960 11 8956 8968 8970
mp 8957 8958 8971
+ 333 9
= 8973 0
s 22
s 8902
= 8976 0
s 23
s 8900
= 8979 0
+ 20 12
+ 101 8596
= 8982 102
= 0 7727
subst 8984 7715 12 8643 7782
refl 8981
law 8986
subst 8983 12 7715 8985 8987
= 0 8982
addS 20 11
law 8990
subst 8989 8981 8978 8991 8987
subst 8980 8981 8951 8988 8992
= 8976 173
refl 8975
law 8995
subst 8994 22 23 567 8996
subst 8977 8978 8951 8993 8997
addS 21 0
law 8999
subst 8974 8975 8951 8998 9000
intro 9001
gen 9002
mp 8954 8972 9003
gen 9004
gen 9005
mp 27 8949 9006
intro 9007
+ 173 8
= 7715 9009
imp 17 9010
all 9011
= 2 5
ind 17
= 0 1004
refl 5
law 9016
subst 9015 5 0 5636 9017
subst 8495 0 5 9018 1123
mp 9013 9014 9019
= 8596 0
s 16
= 0 3645
spec 14 0 567
spec 13 8 9024
refl 9009
law 9026
subst 9023 9009 9022 9025 9027
= 8596 173
refl 12
law 9030
subst 9029 11 16 567 9031
subst 9021 9022 9009 9028 9032
subst 7728 12 9009 9033 8643
intro 9034
gen 9035
mp 9012 9020 9036
gen 9037
mp 19 9008 9038
intro 9039
s 7715
= 649 9041
imp 13 9042
all 9043
+ 173 1
= 9045 6611
ind 13
+ 9 1
= 9048 0
subst 7669 0 2 8965 7691
add0 173
law 9051
subst 9049 173 6611 9050 9052
mp 9046 9047 9053
s 10
s 7729
= 9056 0
s 12
s 8596
= 9059 173
refl 9058
law 9061
subst 9060 12 7715 8985 9062
= 9056 173
refl 9055
law 9065
subst 9064 10 12 567 9066
subst 9057 9058 9041 9063 9067
addS 9 0
law 9069
subst 664 9055 9041 9068 9070
intro 9071
gen 9072
mp 9044 9054 9073
gen 9074
mp 15 9040 9075
intro 9076
+ 1 173
= 9078 173
imp 6 9079
all 9080
ind 6
mp 864 9082 1129
+ 1 9
= 9084 0
= 1395 173
refl 1446
law 9087
subst 9086 5 0 567 9088
addS 1 0
law 9090
subst 9085 1446 173 9089 9091
intro 9092
gen 9093
mp 9081 9083 9094
mp 7 9077 9095
intro 9096
gen 1123
mp 4 9097 9098"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((((n0 + (Nat.succ 0)) + (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = ((n0 + (Nat.succ 0)) + (Nat.succ 0))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = ((n0 + (Nat.succ 0)) + (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, ((((((n0 + (Nat.succ 0)) + (Nat.succ 0)) * n6) + n3) = 0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → (((Nat.succ 0) + n4) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n6 : Nat, (((((n0 + (Nat.succ 0)) + (Nat.succ 0)) + n6) = 0) → False)) → False) → ((((n0 + (Nat.succ 0)) + (Nat.succ 0)) + n5) = 0)) → ((((∀ n6 : Nat, (((0 + n6) = ((n0 + (Nat.succ 0)) + (Nat.succ 0))) → False)) → False) → (n5 = 0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (((n1 = n3) → False) → (((((∀ n6 : Nat, (((n2 + n6) = n4) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n2) + n6) = n1) → False)) → False)) → ((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n2 + n6) = n4) → False)) → False)) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 + (Nat.succ 0)) + (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = ((n0 + (Nat.succ 0)) + (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = ((n0 + (Nat.succ 0)) + (Nat.succ 0)))) ∧ (∃ n6 : Nat, (((((n0 + (Nat.succ 0)) + (Nat.succ 0)) * n6) + n3) = 0))))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → (((Nat.succ 0) + n4) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n4 = 0))) → ((((∃ n6 : Nat, ((((n0 + (Nat.succ 0)) + (Nat.succ 0)) + n6) = 0)) → ((((n0 + (Nat.succ 0)) + (Nat.succ 0)) + n5) = 0)) ∧ ((∃ n6 : Nat, ((0 + n6) = ((n0 + (Nat.succ 0)) + (Nat.succ 0)))) → (n5 = 0))) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (n0 + (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (n0 + (Nat.succ 0)))) → (((n1 = n3) → False) → (((∃ n6 : Nat, ((n2 + n6) = n4)) → (∃ n6 : Nat, (((Nat.succ n2) + n6) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = n1)) → (∃ n6 : Nat, ((n2 + n6) = n4)))))))))))))))) :=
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
