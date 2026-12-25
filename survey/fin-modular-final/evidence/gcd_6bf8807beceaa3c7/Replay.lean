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
= 3 1
v n2
= 5 1
imp 4 6
v n0
+ 2 8
v n6
+ 10 2
= 9 11
bot
imp 12 13
all 14
imp 15 13
v n3
s 17
+ 18 8
= 19 11
imp 20 13
all 21
imp 22 13
* 11 8
+ 24 17
= 25 1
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
= 9 0
imp 37 13
all 38
imp 39 13
v n1
+ 2 41
v n4
= 42 43
imp 40 44
+ 0 8
= 46 2
imp 47 13
all 48
imp 49 13
= 41 1
imp 50 51
imp 52 13
imp 45 53
imp 54 13
+ 11 8
= 56 1
imp 57 13
all 58
imp 59 13
+ 3 8
= 61 1
imp 60 62
+ 1 8
= 64 11
imp 65 13
all 66
imp 67 13
= 8 1
imp 68 69
imp 70 13
imp 63 71
imp 72 13
s 0
+ 74 8
= 75 11
imp 76 13
all 77
imp 78 13
s 43
+ 80 8
= 81 11
imp 82 13
all 83
imp 84 13
= 43 5
imp 86 13
+ 43 8
= 88 5
imp 89 13
all 90
imp 91 13
= 81 0
imp 93 13
all 94
imp 95 13
imp 92 96
imp 96 92
imp 98 13
imp 97 99
imp 100 13
imp 87 101
imp 85 102
imp 79 103
imp 73 104
imp 55 105
imp 36 106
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
= 209 498
imp 499 83
all 500
imp 501 83
= 247 498
imp 503 83
all 504
imp 505 83
imp 502 506
= 209 225
imp 508 83
all 509
imp 510 83
+ 54 8
= 512 116
imp 511 513
+ 225 0
= 515 54
imp 516 83
all 517
imp 518 83
imp 519 408
+ 498 0
= 521 1
imp 522 83
all 523
imp 524 83
+ 225 54
+ 526 0
= 527 1
imp 525 528
= 5 498
imp 530 83
all 531
imp 532 83
imp 533 171
+ 498 498
= 209 535
imp 536 83
all 537
imp 538 83
imp 539 269
imp 525 540
= 102 1
imp 542 83
all 543
imp 544 83
= 28 225
imp 546 83
all 547
imp 548 83
= 11 1
imp 550 83
all 551
imp 552 83
imp 502 281
= 224 225
imp 555 83
all 556
imp 557 83
= 117 20
imp 559 83
all 560
imp 561 83
imp 558 562
imp 562 558
hyp
imp 511 83
+ 226 0
= 567 54
imp 568 83
all 569
imp 570 83
= 116 20
s 350
+ 573 0
= 574 54
imp 575 83
all 576
imp 577 83
= 225 0
imp 578 579
imp 553 580
= 149 54
imp 582 83
all 583
imp 584 83
imp 585 93
imp 553 586
all 587
imp 475 269
imp 110 589
spec 194 8 565
spec 590 0 591
imp 219 83
spec 331 0 565
spec 330 8 594
+ 54 20
s 596
+ 597 0
= 598 596
imp 599 83
all 600
imp 601 83
spec 161 512 565
+ 148 9
+ 604 0
= 605 596
imp 606 83
all 607
imp 608 83
= 598 604
imp 610 83
all 611
imp 612 83
+ 54 101
s 614
+ 615 0
+ 246 148
= 616 617
imp 618 83
all 619
imp 620 83
+ 617 0
= 622 8
imp 623 83
all 624
imp 625 83
= 616 8
imp 627 83
all 628
imp 629 83
imp 626 630
imp 621 631
+ 54 116
s 633
+ 634 0
= 635 20
imp 636 83
all 637
imp 638 83
= 635 8
imp 640 83
all 641
imp 642 83
imp 97 643
imp 639 644
all 645
+ 9 173
s 512
spec 114 648 565
spec 646 647 649
spec 632 512 650
+ 648 0
= 652 647
spec 611 0 565
+ 597 8
= 655 0
* 54 8
s 54
+ 657 658
+ 55 659
= 0 604
= 604 0
+ 657 54
+ 51 663
* 1 8
+ 665 54
+ 55 666
+ 664 667
+ 663 666
= 669 659
+ 1 54
= 671 54
* 54 20
+ 673 54
+ 343 54
+ 674 675
+ 673 658
= 676 677
+ 51 674
+ 55 675
+ 679 680
+ 55 677
= 681 682
imp 678 683
imp 672 684
* 54 101
+ 686 54
* 1 101
+ 688 54
+ 687 689
= 690 8
+ 51 687
+ 55 689
+ 692 693
+ 55 8
= 694 695
imp 691 696
imp 672 697
all 698
= 671 20
* 54 116
+ 701 54
* 1 116
+ 703 54
+ 702 704
= 705 8
+ 51 702
+ 55 704
+ 707 708
= 709 360
imp 706 710
imp 700 711
all 712
all 713
* 54 225
+ 715 54
+ 716 101
= 717 8
+ 51 716
+ 55 101
+ 719 720
= 721 360
imp 718 722
imp 700 723
all 724
all 725
all 726
+ 51 116
+ 728 720
= 729 360
imp 354 730
imp 700 731
all 732
all 733
all 734
all 735
+ 1 225
= 737 20
+ 728 358
= 739 360
imp 354 740
imp 738 741
all 742
all 743
all 744
all 745
all 746
spec 369 1 565
spec 747 54 748
spec 736 663 749
spec 727 666 750
spec 714 54 751
spec 699 659 752
spec 685 0 753
spec 6 54 565
mp 672 754 755
+ 54 54
= 757 658
+ 54 1
= 759 54
+ 55 54
+ 51 54
+ 761 762
+ 55 658
= 763 764
imp 758 765
imp 760 766
= 757 8
= 763 695
imp 768 769
imp 760 770
all 771
= 759 20
= 763 360
imp 768 774
imp 773 775
all 776
all 777
= 614 8
+ 51 101
+ 761 780
= 781 360
imp 779 782
imp 773 783
all 784
all 785
all 786
+ 55 116
+ 788 780
= 789 360
imp 354 790
imp 773 791
all 792
all 793
all 794
all 795
+ 54 225
= 797 20
+ 788 358
= 799 360
imp 354 800
imp 798 801
all 802
all 803
all 804
all 805
all 806
spec 369 54 565
spec 807 1 808
spec 796 54 809
spec 787 54 810
spec 778 54 811
spec 772 658 812
spec 767 8 813
spec 3 54 565
mp 760 814 815
= 757 0
s 759
= 818 173
refl 818
law 820
subst 819 759 54 815 821
addS 54 1
law 823
subst 817 818 658 822 824
mp 758 816 825
mp 670 756 826
= 173 667
= 9 664
+ 665 674
= 148 830
= 9 0
+ 830 0
= 604 833
imp 832 834
imp 831 835
= 246 8
= 148 0
= 617 11
imp 838 839
imp 837 840
all 841
= 223 8
+ 223 20
= 844 11
imp 269 845
imp 843 846
all 847
all 848
spec 339 9 565
spec 849 173 850
spec 842 664 851
spec 836 667 852
= 596 0
+ 51 666
+ 657 1
+ 51 856
+ 855 857
+ 666 856
= 859 663
+ 1 1
= 861 1
+ 673 1
+ 675 863
= 864 674
+ 51 675
+ 51 863
+ 866 867
= 868 679
imp 865 869
imp 862 870
+ 686 1
+ 689 872
= 873 8
+ 51 689
+ 51 872
+ 875 876
+ 51 8
= 877 878
imp 874 879
imp 862 880
all 881
= 861 20
+ 701 1
+ 704 884
= 885 8
+ 51 704
+ 51 884
+ 887 888
= 889 360
imp 886 890
imp 883 891
all 892
all 893
* 1 225
+ 895 54
+ 896 101
= 897 8
+ 51 896
+ 899 780
= 900 360
imp 898 901
imp 883 902
all 903
all 904
all 905
+ 728 780
= 907 360
imp 354 908
imp 883 909
all 910
all 911
all 912
all 913
spec 747 1 748
spec 914 666 915
spec 906 856 916
spec 894 1 917
spec 882 663 918
spec 871 0 919
spec 3 1 565
mp 862 920 921
+ 55 1
+ 762 923
= 924 761
imp 760 925
imp 672 926
= 759 8
= 924 695
imp 928 929
imp 672 930
all 931
= 924 360
imp 928 933
imp 700 934
all 935
all 936
+ 762 720
= 938 360
imp 779 939
imp 700 940
all 941
all 942
all 943
spec 736 54 749
spec 944 1 945
spec 937 54 946
spec 932 54 947
spec 927 8 948
mp 672 949 755
mp 760 950 815
mp 860 922 951
= 8 857
= 54 855
+ 665 675
= 54 955
+ 955 0
= 596 957
imp 269 958
imp 956 959
= 54 8
= 101 0
= 614 11
imp 962 963
imp 961 964
all 965
= 596 11
imp 269 967
imp 961 968
all 969
all 970
spec 339 54 565
spec 971 8 972
spec 966 855 973
spec 960 857 974
= 54 666
= 54 0
+ 665 0
= 54 978
imp 977 979
spec 348 0 565
spec 347 54 981
spec 980 666 982
= 54 54
= 54 344
imp 977 985
+ 688 0
= 8 987
imp 93 988
all 989
spec 348 8 565
spec 990 54 991
spec 986 54 992
refl 54
law 994
mp 984 993 995
mp 976 983 996
mp 954 975 997
+ 665 863
= 0 999
= 999 0
+ 1 8
spec 6 8 565
+ 1 856
+ 1 863
= 1005 5
= 863 0
+ 8 1
add0 8
law 1009
= 863 2
spec 56 8 565
refl 856
law 1013
subst 1011 657 8 1012 1014
subst 1007 1008 8 1010 1015
refl 1004
law 1017
subst 1006 856 8 1016 1018
+ 0 863
= 999 1020
spec 52 0 565
refl 857
law 1023
subst 1021 51 1 1022 1024
subst 1001 1004 1002 1019 1025
subst 1001 1002 8 1003 1026
subst 1000 857 8 1027 1024
mp 953 998 1028
subst 854 858 664 952 1029
spec 341 8 565
subst 838 512 664 1030 1031
mp 829 853 1032
= 512 0
+ 665 1
+ 55 1035
+ 855 1036
+ 666 1035
= 1038 666
+ 343 1
+ 675 1040
= 1041 675
+ 55 1040
+ 866 1043
= 1044 680
imp 1042 1045
imp 672 1046
+ 688 1
+ 689 1048
= 1049 8
+ 55 1048
+ 875 1051
= 1052 695
imp 1050 1053
imp 672 1054
all 1055
+ 703 1
+ 704 1057
= 1058 8
+ 55 1057
+ 887 1060
= 1061 360
imp 1059 1062
imp 700 1063
all 1064
all 1065
+ 899 720
= 1067 360
imp 898 1068
imp 700 1069
all 1070
all 1071
all 1072
spec 736 666 749
spec 1073 1035 1074
spec 1066 54 1075
spec 1056 666 1076
spec 1047 0 1077
mp 672 1078 755
+ 51 1
+ 762 1080
= 1081 762
imp 760 1082
imp 862 1083
= 1081 878
imp 928 1085
imp 862 1086
all 1087
= 1081 360
imp 928 1089
imp 883 1090
all 1091
all 1092
+ 762 780
= 1094 360
imp 779 1095
imp 883 1096
all 1097
all 1098
all 1099
spec 914 54 915
spec 1100 1 1101
spec 1093 1 1102
spec 1088 54 1103
spec 1084 8 1104
mp 862 1105 921
mp 760 1106 815
mp 1039 1079 1107
= 0 1036
= 512 957
imp 93 1110
imp 956 1111
spec 971 0 972
spec 970 855 1113
spec 1112 1036 1114
mp 954 1115 997
+ 657 1040
= 0 1117
= 1117 0
add0 0
law 1120
+ 0 1035
+ 8 1040
= 1123 11
= 1040 0
add0 1
law 1126
= 1040 2
spec 52 8 565
refl 1035
law 1130
subst 1128 665 1 1129 1131
subst 1125 861 1 1127 1132
refl 1122
law 1134
subst 1124 1035 1 1133 1135
+ 0 1040
= 1117 1137
spec 56 0 565
refl 1036
law 1140
subst 1138 55 0 1139 1141
subst 1119 1122 2 1136 1142
subst 1119 2 0 1121 1143
subst 1118 1036 0 1144 1141
mp 1109 1116 1145
subst 1034 1037 667 1108 1146
spec 341 0 565
subst 832 209 667 1147 1148
mp 828 1033 1149
subst 662 668 660 827 1150
refl 647
law 1152
subst 661 647 660 1151 1153
+ 51 659
+ 1155 1036
+ 659 1035
= 1157 659
+ 677 1040
= 1159 677
+ 51 677
+ 1161 1043
= 1162 682
imp 1160 1163
imp 672 1164
+ 686 658
+ 1166 1048
= 1167 8
+ 51 1166
+ 1169 1051
= 1170 695
imp 1168 1171
imp 672 1172
all 1173
+ 701 658
+ 1175 1057
= 1176 8
+ 51 1175
+ 1178 1060
= 1179 360
imp 1177 1180
imp 700 1181
all 1182
all 1183
+ 715 658
+ 1185 101
= 1186 8
+ 51 1185
+ 1188 720
= 1189 360
imp 1187 1190
imp 700 1191
all 1192
all 1193
all 1194
spec 736 659 749
spec 1195 1035 1196
spec 1184 54 1197
spec 1174 659 1198
spec 1165 0 1199
mp 672 1200 755
+ 658 1
= 1202 658
+ 764 1080
= 1204 764
imp 1203 1205
imp 760 1206
= 1202 8
= 1204 695
imp 1208 1209
imp 760 1210
all 1211
= 1204 360
imp 1208 1213
imp 773 1214
all 1215
all 1216
+ 658 101
= 1218 8
+ 764 780
= 1220 360
imp 1219 1221
imp 773 1222
all 1223
all 1224
all 1225
spec 796 658 809
spec 1226 1 1227
spec 1217 54 1228
spec 1212 658 1229
spec 1207 8 1230
mp 760 1231 815
spec 3 658 565
mp 1203 1232 1233
mp 1158 1201 1234
= 648 1155
+ 665 677
= 597 1237
+ 1237 0
= 655 1239
imp 93 1240
imp 1238 1241
= 615 8
+ 615 20
= 1244 11
imp 269 1245
imp 1243 1246
all 1247
= 634 8
+ 634 20
= 1250 11
imp 269 1251
imp 1249 1252
all 1253
all 1254
spec 339 648 565
spec 1255 0 1256
spec 1248 1155 1257
spec 1242 1036 1258
= 597 0
+ 54 512
+ 54 596
= 1262 0
+ 855 664
+ 666 663
= 1265 659
+ 675 674
= 1267 677
+ 866 679
= 1269 1161
imp 1268 1270
imp 862 1271
+ 689 687
= 1273 8
+ 875 692
= 1275 878
imp 1274 1276
imp 862 1277
all 1278
+ 704 702
= 1280 8
+ 887 707
= 1282 360
imp 1281 1283
imp 883 1284
all 1285
all 1286
spec 906 663 916
spec 1287 1 1288
spec 1279 659 1289
spec 1272 0 1290
mp 862 1291 921
+ 762 761
= 1293 764
imp 758 1294
imp 672 1295
= 1293 695
imp 768 1297
imp 672 1298
all 1299
= 1293 360
imp 768 1301
imp 700 1302
all 1303
all 1304
spec 944 54 945
spec 1305 54 1306
spec 1300 658 1307
spec 1296 8 1308
mp 672 1309 755
mp 758 1310 825
mp 1266 1292 1311
= 512 664
= 1262 957
imp 854 1314
imp 956 1315
= 614 0
+ 54 614
= 1318 11
imp 1317 1319
imp 961 1320
all 1321
spec 971 512 972
spec 1322 855 1323
spec 1316 664 1324
mp 954 1325 997
mp 1313 1326 1030
subst 1263 1264 1155 1312 1327
spec 341 512 565
subst 1260 1261 1155 1328 1329
mp 1236 1259 1330
mp 1109 1331 1145
subst 656 1156 660 1235 1332
subst 656 660 647 1154 1333
mp 653 654 1334
intro 1335
mp 613 651 1336
= 247 54
imp 1338 83
all 1339
imp 1340 83
= 622 512
imp 1342 83
all 1343
imp 1344 83
imp 166 1345
imp 1341 1346
= 224 54
imp 1348 83
all 1349
imp 1350 83
+ 844 0
= 1352 512
imp 1353 83
all 1354
imp 1355 83
imp 97 1356
imp 1351 1357
all 1358
= 567 101
imp 1360 83
all 1361
imp 1362 83
+ 226 20
+ 1364 0
= 1365 124
imp 1366 83
all 1367
imp 1368 83
imp 97 1369
imp 1363 1370
all 1371
all 1372
spec 133 9 565
spec 1373 54 1374
spec 1359 173 1375
spec 1347 8 1376
mp 585 1377 565
mp 219 1378 565
mp 609 1337 1379
mp 602 603 1380
intro 1381
mp 593 595 1382
mp 97 592 1383
= 247 8
imp 1385 83
all 1386
imp 1387 83
imp 1388 83
imp 1389 475
spec 331 8 565
spec 1390 0 1391
s 1002
+ 1393 0
= 1394 1002
imp 1395 83
all 1396
imp 1397 83
spec 161 5 565
+ 8 148
+ 1400 0
= 1401 1002
imp 1402 83
all 1403
imp 1404 83
= 1394 1400
imp 1406 83
all 1407
imp 1408 83
+ 1 20
s 1410
+ 1411 0
+ 20 246
= 1412 1413
imp 1414 83
all 1415
imp 1416 83
+ 1413 0
= 1418 8
imp 1419 83
all 1420
imp 1421 83
= 1412 8
imp 1423 83
all 1424
imp 1425 83
imp 1422 1426
imp 1417 1427
+ 1 101
s 1429
+ 1430 0
= 1431 20
imp 1432 83
all 1433
imp 1434 83
= 1431 8
imp 1436 83
all 1437
imp 1438 83
imp 97 1439
imp 1435 1440
all 1441
+ 0 9
s 5
spec 114 1444 565
spec 1442 1443 1445
spec 1428 5 1446
+ 1444 8
= 1448 1443
spec 1407 8 565
+ 1393 20
= 1451 0
+ 55 663
= 0 1400
= 1400 0
+ 1036 664
+ 1035 663
= 1457 663
+ 1040 674
= 1459 674
+ 1043 679
+ 55 674
= 1461 1462
imp 1460 1463
imp 760 1464
+ 1048 687
= 1466 8
+ 1051 692
= 1468 695
imp 1467 1469
imp 760 1470
all 1471
+ 1057 702
= 1473 8
+ 1060 707
= 1475 360
imp 1474 1476
imp 773 1477
all 1478
all 1479
+ 895 1
+ 1481 101
= 1482 8
+ 55 1481
+ 1484 780
= 1485 360
imp 1483 1486
imp 773 1487
all 1488
all 1489
all 1490
spec 796 1035 809
spec 1491 663 1492
spec 1480 54 1493
spec 1472 663 1494
spec 1465 0 1495
mp 760 1496 815
+ 1080 761
= 1498 761
imp 672 1499
imp 672 1500
= 671 8
= 1498 695
imp 1502 1503
imp 672 1504
all 1505
= 1498 360
imp 1502 1507
imp 700 1508
all 1509
all 1510
= 1429 8
+ 1080 720
= 1513 360
imp 1512 1514
imp 700 1515
all 1516
all 1517
all 1518
spec 736 1 749
spec 1519 54 1520
spec 1511 54 1521
spec 1506 54 1522
spec 1501 8 1523
mp 672 1524 755
mp 672 1525 755
mp 1458 1497 1526
= 8 1117
+ 1117 0
= 1400 1529
imp 838 1530
imp 1528 1531
= 246 0
= 1413 11
imp 1533 1534
imp 40 1535
all 1536
spec 339 0 565
spec 338 9 1538
spec 1537 1036 1539
spec 1532 664 1540
mp 1109 1541 1145
mp 829 1542 1032
subst 1455 1456 1453 1527 1543
refl 1443
law 1545
subst 1454 1443 1453 1544 1546
+ 667 857
+ 680 867
= 1549 1462
imp 865 1550
imp 760 1551
+ 693 876
= 1553 695
imp 874 1554
imp 760 1555
all 1556
+ 708 888
= 1558 360
imp 886 1559
imp 773 1560
all 1561
all 1562
+ 55 896
+ 1564 780
= 1565 360
imp 898 1566
imp 773 1567
all 1568
all 1569
all 1570
spec 796 666 809
spec 1571 856 1572
spec 1563 54 1573
spec 1557 663 1574
spec 1552 0 1575
mp 760 1576 815
mp 860 1577 951
= 1444 667
+ 657 675
= 1393 1580
+ 1580 0
= 1451 1582
imp 269 1583
imp 1581 1584
= 1411 8
+ 1411 101
= 1587 11
imp 962 1588
imp 1586 1589
all 1590
= 1430 8
+ 1430 20
= 1593 11
imp 269 1594
imp 1592 1595
all 1596
all 1597
spec 339 1444 565
spec 1598 8 1599
spec 1591 667 1600
spec 1585 857 1601
= 1393 0
+ 54 5
+ 54 1002
= 1605 0
= 5 1036
= 1002 0
= 1605 957
imp 1608 1609
imp 956 1610
= 1410 0
+ 54 1410
= 1613 11
imp 1612 1614
imp 961 1615
all 1616
spec 971 5 972
spec 1617 855 1618
spec 1611 1036 1619
mp 954 1620 997
+ 51 1035
+ 1622 1036
+ 1035 1035
= 1624 1035
+ 1040 1040
= 1626 1040
+ 51 1040
+ 1628 1043
= 1629 1043
imp 1627 1630
imp 672 1631
+ 1048 1048
= 1633 8
+ 51 1048
+ 1635 1051
= 1636 695
imp 1634 1637
imp 672 1638
all 1639
+ 1057 1057
= 1641 8
+ 51 1057
+ 1643 1060
= 1644 360
imp 1642 1645
imp 700 1646
all 1647
all 1648
+ 51 1481
+ 1650 720
= 1651 360
imp 1483 1652
imp 700 1653
all 1654
all 1655
all 1656
spec 736 1035 749
spec 1657 1035 1658
spec 1649 54 1659
spec 1640 1035 1660
spec 1632 0 1661
mp 672 1662 755
+ 1080 1080
= 1664 1080
imp 862 1665
imp 862 1666
= 861 8
= 1664 878
imp 1668 1669
imp 862 1670
all 1671
= 1664 360
imp 1668 1673
imp 883 1674
all 1675
all 1676
+ 1080 780
= 1678 360
imp 1512 1679
imp 883 1680
all 1681
all 1682
all 1683
spec 914 1 915
spec 1684 1 1685
spec 1677 1 1686
spec 1672 1 1687
spec 1667 8 1688
mp 862 1689 921
mp 862 1690 921
mp 1625 1663 1691
= 1 1622
+ 665 1040
= 1 1694
+ 1694 0
= 1002 1696
imp 93 1697
imp 1695 1698
= 1 8
= 1410 11
imp 269 1701
imp 1700 1702
all 1703
all 1704
spec 339 1 565
spec 1705 0 1706
spec 1704 1622 1707
spec 1699 1036 1708
= 1 1035
= 1 0
= 1 978
imp 1711 1712
spec 347 1 981
spec 1713 1035 1714
= 1 1
= 1 344
imp 1711 1717
spec 990 1 991
spec 1718 1 1719
refl 1
law 1721
mp 1716 1720 1722
mp 1710 1715 1723
mp 1693 1709 1724
mp 1109 1725 1145
subst 1608 1623 1036 1692 1726
mp 1607 1621 1727
subst 1606 1037 667 1108 1728
spec 341 5 565
subst 1603 1604 667 1729 1730
mp 1579 1602 1731
mp 953 1732 1028
subst 1452 1548 1453 1578 1733
subst 1452 1453 1443 1547 1734
mp 1449 1450 1735
intro 1736
mp 1409 1447 1737
= 28 1
imp 1739 83
all 1740
imp 1741 83
= 1418 1002
imp 1743 83
all 1744
imp 1745 83
imp 1388 1746
imp 1742 1747
+ 333 0
= 1749 1002
imp 1750 83
all 1751
imp 1752 83
imp 97 1753
imp 545 1754
all 1755
spec 133 0 565
spec 132 1 1757
spec 1756 9 1758
spec 1748 0 1759
mp 553 1760 565
mp 166 1761 565
mp 1405 1738 1762
mp 1398 1399 1763
intro 1764
mp 329 1392 1765
mp 184 1384 1766
intro 1767
intro 1768
gen 1769
gen 1770
spec 588 116 1771
spec 581 20 1772
mp 545 1773 565
mp 571 1774 565
mp 572 565 1775
intro 1776
dne 1777
intro 1778
imp 213 83
= 10 54
imp 1781 83
all 1782
imp 1783 83
imp 1780 1784
spec 221 54 565
spec 1785 116 1786
mp 566 1787 565
mp 571 1779 1788
mp 558 565 1789
intro 1790
= 515 8
imp 1792 83
all 1793
imp 1794 83
= 567 350
imp 1796 83
all 1797
imp 1798 83
imp 508 1799
imp 1795 1800
= 209 350
v n7
= 149 1803
imp 1804 83
all 1805
imp 1806 83
imp 1802 1807
imp 97 1808
all 1809
imp 433 291
imp 97 1811
all 1812
all 1813
imp 106 83
= 117 8
imp 1816 83
all 1817
imp 1818 83
imp 1819 83
imp 1820 413
spec 221 20 565
spec 1821 8 1822
+ 8 101
+ 1824 20
s 1825
+ 1826 0
= 1827 1825
imp 1828 83
all 1829
imp 1830 83
+ 45 8
spec 161 1832 565
+ 20 512
+ 1834 101
+ 1835 0
= 1836 1825
imp 1837 83
all 1838
imp 1839 83
= 1827 1835
imp 1841 83
all 1842
imp 1843 83
+ 20 116
+ 1845 101
s 1846
+ 1847 0
+ 101 596
+ 1849 116
= 1848 1850
imp 1851 83
all 1852
imp 1853 83
+ 1850 0
= 1855 8
imp 1856 83
all 1857
imp 1858 83
= 1848 8
imp 1860 83
all 1861
imp 1862 83
imp 1859 1863
imp 1854 1864
+ 101 225
+ 1866 116
s 1867
+ 1868 0
= 1869 20
imp 1870 83
all 1871
imp 1872 83
= 1869 8
imp 1874 83
all 1875
imp 1876 83
imp 97 1877
imp 1873 1878
all 1879
+ 8 209
+ 1881 20
s 1832
spec 114 1883 565
spec 1880 1882 1884
spec 1865 1832 1885
+ 1883 1
= 1887 1882
spec 1842 1 565
+ 1826 1
= 1890 0
+ 657 674
+ 55 1892
= 0 1835
= 1835 0
+ 55 1580
+ 51 999
+ 1896 1897
+ 1580 999
= 1899 1892
+ 673 689
+ 343 872
+ 1901 1902
+ 673 687
= 1903 1904
+ 55 1901
+ 51 1902
+ 1906 1907
+ 55 1904
= 1908 1909
imp 1905 1910
imp 760 1911
+ 686 704
+ 688 884
+ 1913 1914
= 1915 8
+ 55 1913
+ 51 1914
+ 1917 1918
= 1919 695
imp 1916 1920
imp 760 1921
all 1922
+ 701 896
+ 715 1
+ 703 1925
+ 1924 1926
= 1927 8
+ 55 1924
+ 51 1926
+ 1929 1930
= 1931 360
imp 1928 1932
imp 773 1933
all 1934
all 1935
* 1 350
+ 1937 54
+ 715 1938
+ 1939 101
= 1940 8
+ 55 1939
+ 1942 780
= 1943 360
imp 1941 1944
imp 773 1945
all 1946
all 1947
all 1948
spec 796 1580 809
spec 1949 999 1950
spec 1936 54 1951
spec 1923 1892 1952
spec 1912 0 1953
mp 760 1954 815
= 873 687
+ 55 687
= 1553 1957
imp 1956 1958
imp 760 1959
= 1558 695
imp 886 1961
imp 760 1962
all 1963
+ 896 1925
= 1965 8
+ 51 1925
+ 1564 1967
= 1968 360
imp 1966 1969
imp 773 1970
all 1971
all 1972
+ 1938 101
= 1974 8
+ 55 1938
+ 1976 780
= 1977 360
imp 1975 1978
imp 773 1979
all 1980
all 1981
all 1982
spec 796 675 809
spec 1983 863 1984
spec 1973 54 1985
spec 1964 674 1986
spec 1960 8 1987
mp 760 1988 815
spec 927 20 948
mp 672 1990 755
mp 760 1991 815
mp 865 1989 1992
mp 1900 1955 1993
= 20 1897
= 1881 1896
+ 657 1901
= 1834 1997
+ 1997 0
= 1835 1999
imp 962 2000
imp 1998 2001
= 1849 8
= 116 0
= 1850 11
imp 2004 2005
imp 2003 2006
all 2007
+ 116 614
= 2009 8
+ 2009 20
= 2011 11
imp 269 2012
imp 2010 2013
all 2014
all 2015
spec 339 1881 565
spec 2016 20 2017
spec 2008 1896 2018
spec 2002 1897 2019
= 1834 0
+ 51 1117
+ 55 955
+ 2022 2023
+ 1117 955
= 2025 1580
+ 673 1048
+ 343 689
+ 2027 2028
= 2029 1901
+ 51 2027
+ 55 2028
+ 2031 2032
= 2033 1906
imp 2030 2034
imp 672 2035
+ 686 1057
+ 688 704
+ 2037 2038
= 2039 8
+ 51 2037
+ 55 2038
+ 2041 2042
= 2043 695
imp 2040 2044
imp 672 2045
all 2046
+ 701 1481
+ 703 896
+ 2048 2049
= 2050 8
+ 51 2048
+ 55 2049
+ 2052 2053
= 2054 360
imp 2051 2055
imp 700 2056
all 2057
all 2058
+ 1937 1
+ 715 2060
+ 2061 101
= 2062 8
+ 51 2061
+ 2064 720
= 2065 360
imp 2063 2066
imp 700 2067
all 2068
all 2069
all 2070
spec 736 1117 749
spec 2071 955 2072
spec 2059 54 2073
spec 2047 1580 2074
spec 2036 0 2075
mp 672 2076 755
+ 1040 675
= 2078 675
+ 1048 689
= 2080 689
+ 1051 875
= 2082 693
imp 2081 2083
imp 760 2084
+ 1057 704
= 2086 8
+ 1060 887
= 2088 695
imp 2087 2089
imp 760 2090
all 2091
+ 1481 896
= 2093 8
+ 1484 899
= 2095 360
imp 2094 2096
imp 773 2097
all 2098
all 2099
+ 2060 101
= 2101 8
+ 55 2060
+ 2103 780
= 2104 360
imp 2102 2105
imp 773 2106
all 2107
all 2108
all 2109
spec 796 1040 809
spec 2110 675 2111
spec 2100 54 2112
spec 2092 675 2113
spec 2085 8 2114
mp 760 2115 815
+ 1080 762
= 2117 762
imp 672 2118
imp 862 2119
= 2117 878
imp 1502 2121
imp 862 2122
all 2123
= 2117 360
imp 1502 2125
imp 883 2126
all 2127
all 2128
spec 1684 54 1685
spec 2129 1 2130
spec 2124 54 2131
spec 2120 20 2132
mp 862 2133 921
mp 672 2134 755
mp 2079 2116 2135
mp 2026 2077 2136
= 209 2023
= 8 2022
+ 665 2027
= 20 2140
+ 2140 0
= 1834 2142
imp 1034 2143
imp 2141 2144
= 1849 11
imp 854 2146
imp 268 2147
all 2148
= 116 8
= 122 11
imp 269 2151
imp 2150 2152
all 2153
all 2154
spec 339 8 565
spec 2155 209 2156
spec 2149 2022 2157
spec 2145 2023 2158
= 0 2140
= 2140 0
+ 1 1117
+ 1 2027
= 2163 5
= 2027 0
+ 20 1048
= 2166 28
= 1048 0
= 1048 2
spec 52 20 565
refl 1040
law 2171
subst 2169 343 1 2170 2172
subst 2168 861 1 1127 2173
refl 1123
law 2175
subst 2167 1040 1 2174 2176
+ 0 1048
= 2027 2178
refl 1117
law 2180
subst 2179 657 8 1012 2181
subst 2165 1123 1008 2177 2182
subst 2165 1008 8 1010 2183
refl 2162
law 2185
subst 2164 1117 8 2184 2186
+ 0 2027
= 2140 2188
refl 2022
law 2190
subst 2189 51 1 1022 2191
subst 2161 2162 1002 2187 2192
subst 2161 1002 8 1003 2193
subst 2160 2022 8 2194 2191
mp 2139 2159 2195
+ 51 955
+ 55 1694
+ 2197 2198
+ 955 1694
= 2200 955
+ 343 1048
+ 2028 2202
= 2203 2028
+ 51 2028
+ 55 2202
+ 2205 2206
= 2207 2032
imp 2204 2208
imp 672 2209
+ 688 1057
+ 2038 2211
= 2212 8
+ 51 2038
+ 55 2211
+ 2214 2215
= 2216 695
imp 2213 2217
imp 672 2218
all 2219
+ 703 1481
+ 2049 2221
= 2222 8
+ 51 2049
+ 55 2221
+ 2224 2225
= 2226 360
imp 2223 2227
imp 700 2228
all 2229
all 2230
+ 895 1938
+ 2232 101
= 2233 8
+ 51 2232
+ 2235 720
= 2236 360
imp 2234 2237
imp 700 2238
all 2239
all 2240
all 2241
spec 736 955 749
spec 2242 1694 2243
spec 2231 54 2244
spec 2220 955 2245
spec 2210 0 2246
mp 672 2247 755
= 1049 689
+ 875 1635
= 2250 875
imp 2249 2251
imp 862 2252
+ 887 1643
= 2254 878
imp 1059 2255
imp 862 2256
all 2257
+ 896 1481
= 2259 8
+ 899 1650
= 2261 360
imp 2260 2262
imp 883 2263
all 2264
all 2265
+ 51 1938
+ 2267 780
= 2268 360
imp 1975 2269
imp 883 2270
all 2271
all 2272
all 2273
spec 914 675 915
spec 2274 1040 2275
spec 2266 1 2276
spec 2258 675 2277
spec 2253 8 2278
mp 862 2279 921
spec 1084 20 1104
mp 862 2281 921
mp 760 2282 815
mp 1042 2280 2283
mp 2201 2248 2284
= 0 2198
= 54 2197
+ 665 2028
= 54 2288
+ 2288 0
= 512 2290
imp 93 2291
imp 2289 2292
spec 970 2197 1113
spec 2293 2198 2294
spec 980 955 982
= 54 675
spec 986 675 992
= 54 987
imp 977 2299
+ 703 0
= 8 2301
imp 93 2302
all 2303
spec 348 20 565
spec 2304 54 2305
spec 2300 54 2306
mp 984 2307 995
mp 2297 2298 2308
mp 956 2296 2309
mp 2287 2295 2310
+ 657 2202
= 0 2312
= 2312 0
+ 0 1694
+ 8 2202
= 2316 11
= 2202 0
+ 1 1040
+ 1 1048
= 2320 5
refl 2319
law 2322
subst 2321 1040 1 2174 2323
= 2202 2178
refl 1694
law 2326
subst 2325 665 1 1129 2327
subst 2318 2319 861 2324 2328
subst 2318 861 1 1127 2329
refl 2315
law 2331
subst 2317 1694 1 2330 2332
+ 0 2202
= 2312 2334
refl 2198
law 2336
subst 2335 55 0 1139 2337
subst 2314 2315 2 2333 2338
subst 2314 2 0 1121 2339
subst 2313 2198 0 2340 2337
mp 2286 2311 2341
subst 1034 2199 2023 2285 2342
mp 2138 2196 2343
subst 2021 2024 1896 2137 2344
mp 1996 2020 2345
+ 665 1902
= 0 2347
= 2347 0
spec 6 20 565
+ 1 999
+ 1 1902
= 2352 5
= 1902 0
+ 1 872
= 2355 5
= 872 0
+ 20 1
add0 20
law 2359
= 872 2
spec 56 20 565
refl 863
law 2363
subst 2361 673 20 2362 2364
subst 2357 2358 20 2360 2365
refl 1005
law 2367
subst 2356 863 20 2366 2368
+ 0 872
= 1902 2370
refl 999
law 2372
subst 2371 665 1 1129 2373
subst 2354 1005 1410 2369 2374
subst 2354 1410 20 2350 2375
refl 2351
law 2377
subst 2353 999 20 2376 2378
+ 0 1902
= 2347 2380
refl 1897
law 2382
subst 2381 51 1 1022 2383
subst 2349 2351 1410 2379 2384
subst 2349 1410 20 2350 2385
subst 2348 1897 20 2386 2383
mp 1995 2346 2387
subst 1895 1898 1893 1994 2388
refl 1882
law 2390
subst 1894 1882 1893 2389 2391
+ 51 1694
+ 1893 2393
+ 1892 1694
= 2395 1892
+ 1904 2202
= 2397 1904
+ 51 2202
+ 1909 2399
= 2400 1909
imp 2398 2401
imp 760 2402
+ 686 702
+ 2404 2211
= 2405 8
+ 55 2404
+ 51 2211
+ 2407 2408
= 2409 695
imp 2406 2410
imp 760 2411
all 2412
+ 701 716
+ 2414 2221
= 2415 8
+ 55 2414
+ 51 2221
+ 2417 2418
= 2419 360
imp 2416 2420
imp 773 2421
all 2422
all 2423
* 54 350
+ 2425 54
+ 715 2426
+ 2427 101
= 2428 8
+ 55 2427
+ 2430 780
= 2431 360
imp 2429 2432
imp 773 2433
all 2434
all 2435
all 2436
spec 796 1892 809
spec 2437 1694 2438
spec 2424 54 2439
spec 2413 1892 2440
spec 2403 0 2441
mp 760 2442 815
+ 674 1040
= 2444 674
+ 687 1048
= 2446 687
+ 1957 1635
= 2448 1957
imp 2447 2449
imp 760 2450
+ 702 1057
= 2452 8
+ 55 702
+ 2454 1643
= 2455 695
imp 2453 2456
imp 760 2457
all 2458
+ 716 1481
= 2460 8
+ 55 716
+ 2462 1650
= 2463 360
imp 2461 2464
imp 773 2465
all 2466
all 2467
+ 2426 101
= 2469 8
+ 55 2426
+ 2471 780
= 2472 360
imp 2470 2473
imp 773 2474
all 2475
all 2476
all 2477
spec 796 674 809
spec 2478 1040 2479
spec 2468 54 2480
spec 2459 674 2481
spec 2451 8 2482
mp 760 2483 815
+ 761 1080
= 2485 761
imp 760 2486
imp 760 2487
= 2485 695
imp 928 2489
imp 760 2490
all 2491
= 2485 360
imp 928 2493
imp 773 2494
all 2495
all 2496
spec 787 1 810
spec 2497 54 2498
spec 2492 54 2499
spec 2488 20 2500
mp 760 2501 815
mp 760 2502 815
mp 2445 2484 2503
mp 2396 2443 2504
= 1 2393
= 1883 1893
+ 657 1904
= 1826 2508
+ 2508 0
= 1890 2510
imp 1711 2511
imp 2509 2512
= 1847 8
+ 1847 1
= 2515 11
imp 1711 2516
imp 2514 2517
all 2518
= 1868 8
+ 1868 20
= 2521 11
imp 269 2522
imp 2520 2523
all 2524
all 2525
spec 339 1883 565
spec 2526 1 2527
spec 2519 1893 2528
spec 2513 2393 2529
= 1826 0
+ 54 1832
+ 54 1825
= 2533 0
+ 657 863
+ 55 2535
+ 2197 2536
+ 955 2535
= 2538 1892
+ 673 872
+ 2028 2540
= 2541 1904
+ 55 2540
+ 2205 2543
= 2544 1909
imp 2542 2545
imp 672 2546
+ 686 884
+ 2038 2548
= 2549 8
+ 55 2548
+ 2214 2551
= 2552 695
imp 2550 2553
imp 672 2554
all 2555
+ 701 1925
+ 2049 2557
= 2558 8
+ 55 2557
+ 2224 2560
= 2561 360
imp 2559 2562
imp 700 2563
all 2564
all 2565
spec 2242 2535 2243
spec 2566 54 2567
spec 2556 1892 2568
spec 2547 0 2569
mp 672 2570 755
+ 55 872
+ 875 2572
= 2573 1957
imp 1956 2574
imp 672 2575
+ 55 884
+ 887 2577
= 2578 695
imp 886 2579
imp 672 2580
all 2581
+ 55 1925
+ 899 2583
= 2584 360
imp 1966 2585
imp 700 2586
all 2587
all 2588
+ 2267 720
= 2590 360
imp 1975 2591
imp 700 2592
all 2593
all 2594
all 2595
spec 736 675 749
spec 2596 863 2597
spec 2589 54 2598
spec 2582 674 2599
spec 2576 8 2600
mp 672 2601 755
mp 865 2602 1992
mp 2539 2571 2603
= 1832 2536
= 1825 0
= 2533 2290
imp 2606 2607
imp 2289 2608
= 1846 0
+ 54 1846
= 2611 11
imp 2610 2612
imp 961 2613
all 2614
spec 971 1832 972
spec 2615 2197 2616
spec 2609 2536 2617
mp 2287 2618 2310
+ 55 999
+ 2620 2022
+ 999 1117
= 2622 2535
+ 1902 2027
= 2624 2540
+ 55 1902
+ 2626 2031
= 2627 2543
imp 2625 2628
imp 760 2629
+ 1914 2037
= 2631 8
+ 55 1914
+ 2633 2041
= 2634 695
imp 2632 2635
imp 760 2636
all 2637
+ 1926 2048
= 2639 8
+ 55 1926
+ 2641 2052
= 2642 360
imp 2640 2643
imp 773 2644
all 2645
all 2646
+ 2425 1
+ 895 2648
+ 2649 101
= 2650 8
+ 55 2649
+ 2652 780
= 2653 360
imp 2651 2654
imp 773 2655
all 2656
all 2657
all 2658
spec 796 999 809
spec 2659 1117 2660
spec 2647 54 2661
spec 2638 2535 2662
spec 2630 0 2663
mp 760 2664 815
+ 863 1040
= 2666 863
+ 872 1048
= 2668 872
+ 876 1051
= 2670 2572
imp 2669 2671
imp 672 2672
+ 884 1057
= 2674 8
+ 888 1060
= 2676 695
imp 2675 2677
imp 672 2678
all 2679
+ 1925 1481
= 2681 8
+ 1967 1484
= 2683 360
imp 2682 2684
imp 700 2685
all 2686
all 2687
+ 2648 101
= 2689 8
+ 51 2648
+ 2691 720
= 2692 360
imp 2690 2693
imp 700 2694
all 2695
all 2696
all 2697
spec 736 863 749
spec 2698 1040 2699
spec 2688 54 2700
spec 2680 863 2701
spec 2673 8 2702
mp 672 2703 755
+ 923 1080
= 2705 923
imp 862 2706
imp 760 2707
= 2705 695
imp 1668 2709
imp 760 2710
all 2711
= 2705 360
imp 1668 2713
imp 773 2714
all 2715
all 2716
+ 923 780
= 2718 360
imp 1512 2719
imp 773 2720
all 2721
all 2722
all 2723
spec 796 1 809
spec 2724 1 2725
spec 2717 54 2726
spec 2712 1 2727
spec 2708 20 2728
mp 760 2729 815
mp 862 2730 921
mp 2667 2704 2731
mp 2623 2665 2732
= 45 2620
+ 657 1902
= 1824 2735
+ 2735 0
= 1825 2737
imp 269 2738
imp 2736 2739
= 1845 8
= 1846 11
imp 962 2742
imp 2741 2743
all 2744
= 1866 8
+ 1866 20
= 2747 11
imp 269 2748
imp 2746 2749
all 2750
all 2751
spec 339 45 565
spec 2752 8 2753
spec 2745 2620 2754
spec 2740 2022 2755
= 1824 0
+ 2198 1897
+ 1694 999
= 2759 999
+ 2202 1902
= 2761 1902
+ 2206 1907
= 2763 2626
imp 2762 2764
imp 760 2765
+ 2211 1914
= 2767 8
+ 2215 1918
= 2769 695
imp 2768 2770
imp 760 2771
all 2772
+ 2221 1926
= 2774 8
+ 2225 1930
= 2776 360
imp 2775 2777
imp 773 2778
all 2779
all 2780
+ 895 2060
+ 2782 101
= 2783 8
+ 55 2782
+ 2785 780
= 2786 360
imp 2784 2787
imp 773 2788
all 2789
all 2790
all 2791
spec 796 1694 809
spec 2792 999 2793
spec 2781 54 2794
spec 2773 999 2795
spec 2766 0 2796
mp 760 2797 815
+ 1040 863
= 2799 863
+ 1048 872
= 2801 872
+ 1635 876
= 2803 876
imp 2802 2804
imp 862 2805
+ 1057 884
= 2807 8
+ 1643 888
= 2809 878
imp 2808 2810
imp 862 2811
all 2812
+ 1481 1925
= 2814 8
+ 1650 1967
= 2816 360
imp 2815 2817
imp 883 2818
all 2819
all 2820
+ 51 2060
+ 2822 780
= 2823 360
imp 2102 2824
imp 883 2825
all 2826
all 2827
all 2828
spec 914 1040 915
spec 2829 863 2830
spec 2821 1 2831
spec 2813 863 2832
spec 2806 8 2833
mp 862 2834 921
+ 1080 923
= 2836 923
imp 862 2837
imp 672 2838
= 2836 695
imp 1668 2840
imp 672 2841
all 2842
= 2836 360
imp 1668 2844
imp 700 2845
all 2846
all 2847
spec 1519 1 1520
spec 2848 54 2849
spec 2843 1 2850
spec 2839 20 2851
mp 672 2852 755
mp 862 2853 921
mp 2800 2835 2854
mp 2760 2798 2855
= 8 2312
+ 2312 0
= 1824 2858
imp 962 2859
imp 2857 2860
= 1845 11
imp 2004 2862
imp 40 2863
all 2864
spec 338 20 1538
spec 2865 2198 2866
spec 2861 1897 2867
mp 2286 2868 2341
mp 1995 2869 2387
subst 2757 2758 2620 2856 2870
mp 2734 2756 2871
mp 2139 2872 2195
subst 2606 2621 2536 2733 2873
mp 2605 2619 2874
subst 2534 2537 1893 2604 2875
spec 341 1832 565
subst 2531 2532 1893 2876 2877
mp 2507 2530 2878
spec 1713 1694 1714
= 1 1040
spec 1718 1040 1719
= 1 987
imp 1711 2883
spec 2304 1 2305
spec 2884 1 2885
mp 1716 2886 1722
mp 2881 2882 2887
mp 1695 2880 2888
mp 2506 2879 2889
subst 1891 2394 1893 2505 2890
subst 1891 1893 1882 2392 2891
mp 1888 1889 2892
intro 2893
mp 1844 1886 2894
+ 1834 0
= 2896 1824
imp 2897 83
all 2898
imp 2899 83
+ 1849 0
= 2901 1845
imp 2902 83
all 2903
imp 2904 83
+ 1845 8
= 1855 2906
imp 2907 83
all 2908
imp 2909 83
imp 1819 2910
imp 2905 2911
+ 2009 0
= 2913 1866
imp 2914 83
all 2915
imp 2916 83
+ 2011 0
+ 1866 8
= 2918 2919
imp 2920 83
all 2921
imp 2922 83
imp 97 2923
imp 2917 2924
all 2925
+ 225 633
+ 2927 0
= 2928 101
imp 2929 83
all 2930
imp 2931 83
+ 2927 20
+ 2933 0
= 2934 124
imp 2935 83
all 2936
imp 2937 83
imp 97 2938
imp 2932 2939
all 2940
all 2941
spec 133 1881 565
spec 2942 45 2943
spec 2926 20 2944
spec 2912 8 2945
+ 512 0
= 2947 101
imp 2948 83
all 2949
imp 2950 83
+ 596 0
= 2952 8
imp 2953 83
all 2954
imp 2955 83
= 2901 21
imp 2957 83
all 2958
imp 2959 83
imp 2956 2960
imp 106 2961
= 515 101
imp 2963 83
all 2964
imp 2965 83
+ 225 20
+ 2967 0
= 2968 124
imp 2969 83
all 2970
imp 2971 83
imp 97 2972
imp 2966 2973
all 2974
all 2975
spec 133 8 565
spec 2976 0 2977
spec 131 209 2978
spec 2962 20 2979
mp 97 2980 565
imp 1034 2956
spec 99 209 565
spec 2982 20 2983
mp 433 2984 565
mp 2951 2981 2985
mp 2900 2946 2986
mp 106 2987 565
mp 1840 2895 2988
mp 1831 1833 2989
intro 2990
mp 1815 1823 2991
intro 2992
intro 2993
gen 2994
gen 2995
gen 2996
spec 1814 116 2997
spec 1810 101 2998
spec 1801 8 2999
mp 562 3000 565
mp 513 3001 565
intro 3002
mp 511 565 565
mp 513 3003 3004
mp 558 565 3005
intro 3006
mp 566 1791 3007
intro 3008
dne 3009
intro 3010
= 567 498
imp 3012 83
all 3013
imp 3014 83
+ 1803 54
= 10 3016
imp 3017 83
all 3018
imp 3019 83
= 5 3016
imp 3021 83
all 3022
imp 3023 83
imp 3020 3024
+ 20 54
= 10 3026
imp 3027 83
all 3028
imp 3029 83
= 5 3026
imp 3031 83
all 3032
imp 3033 83
imp 3030 3034
all 3035
s 3026
+ 3037 0
= 3038 1
imp 3039 83
all 3040
imp 3041 83
imp 3042 83
+ 101 54
s 3044
+ 3045 0
= 3046 8
imp 3047 83
all 3048
imp 3049 83
imp 3050 83
= 11 3044
imp 3052 83
all 3053
imp 3054 83
imp 3051 3055
+ 8 54
spec 331 3057 565
spec 3056 1 3058
= 209 1
imp 3060 83
all 3061
imp 3062 83
spec 161 1 565
= 209 3037
imp 3065 83
all 3066
imp 3067 83
= 209 3045
imp 3069 83
all 3070
imp 3071 83
imp 3050 213
imp 3072 3073
imp 97 213
imp 436 3075
all 3076
s 3057
spec 114 54 565
spec 3077 3078 3079
spec 3074 1 3080
= 1261 3078
spec 3066 512 565
= 0 3037
= 3037 0
+ 54 3057
+ 54 3026
= 3087 0
= 3057 664
= 3026 0
= 3087 957
imp 3090 3091
imp 956 3092
= 3044 0
+ 54 3044
= 3095 11
imp 3094 3096
imp 961 3097
all 3098
spec 971 3057 972
spec 3099 855 3100
spec 3093 664 3101
mp 954 3102 997
+ 857 855
+ 856 666
= 3105 663
+ 863 675
= 3107 674
+ 867 866
= 3109 679
imp 3108 3110
imp 862 3111
+ 872 689
= 3113 8
+ 876 875
= 3115 878
imp 3114 3116
imp 862 3117
all 3118
+ 884 704
= 3120 8
+ 888 887
= 3122 360
imp 3121 3123
imp 883 3124
all 3125
all 3126
+ 1925 101
= 3128 8
+ 1967 780
= 3130 360
imp 3129 3131
imp 883 3132
all 3133
all 3134
all 3135
spec 914 856 915
spec 3136 666 3137
spec 3127 1 3138
spec 3119 663 3139
spec 3112 0 3140
mp 862 3141 921
+ 923 762
= 3143 761
imp 672 3144
imp 760 3145
= 3143 695
imp 1502 3147
imp 760 3148
all 3149
= 3143 360
imp 1502 3151
imp 773 3152
all 3153
all 3154
spec 2724 54 2725
spec 3155 54 3156
spec 3150 54 3157
spec 3146 8 3158
mp 760 3159 815
mp 672 3160 755
mp 3106 3142 3161
= 20 999
+ 999 0
= 3026 3164
imp 977 3165
imp 3163 3166
= 3044 11
imp 977 3168
imp 268 3169
all 3170
spec 2155 54 2156
spec 3171 857 3172
spec 3167 855 3173
mp 953 3174 1028
mp 954 3175 997
subst 3090 3104 664 3162 3176
mp 3089 3103 3177
subst 3088 1264 1155 1312 3178
spec 341 3057 565
subst 3085 3086 1155 3179 3180
refl 3078
law 3182
subst 3084 3078 1155 3181 3183
= 759 0
+ 855 1622
+ 866 1628
= 3187 866
imp 1042 3188
imp 862 3189
= 2250 878
imp 1050 3191
imp 862 3192
all 3193
= 2254 360
imp 1059 3195
imp 883 3196
all 3197
all 3198
spec 906 1035 916
spec 3199 1 3200
spec 3194 666 3201
spec 3190 0 3202
mp 862 3203 921
mp 1039 3204 1107
= 759 957
imp 1711 3206
imp 956 3207
= 759 11
imp 1711 3209
imp 961 3210
all 3211
spec 971 1 972
spec 3212 855 3213
spec 3208 1622 3214
mp 954 3215 997
mp 1693 3216 1724
subst 3185 3186 855 3205 3217
spec 341 1 565
subst 977 759 855 3218 3219
mp 954 1325 3220
mp 1313 3221 1030
subst 1263 1264 1155 1312 3222
subst 1263 1155 3078 3184 3223
mp 3082 3083 3224
intro 3225
mp 3068 3081 3226
mp 3042 3227 565
mp 3063 3064 3228
intro 3229
mp 3043 3059 3230
intro 3231
gen 3232
gen 3233
spec 3036 225 3234
spec 3025 116 3235
mp 3015 3236 565
mp 533 565 3237
mp 171 3011 3238
intro 3239
= 209 3016
imp 3241 83
all 3242
imp 3243 83
imp 3020 3244
= 209 3026
imp 3246 83
all 3247
imp 3248 83
imp 3030 3249
all 3250
+ 3026 0
= 3252 1
imp 3253 83
all 3254
imp 3255 83
imp 3256 83
+ 3044 0
= 3258 8
imp 3259 83
all 3260
imp 3261 83
imp 3262 83
= 10 3044
imp 3264 83
all 3265
imp 3266 83
imp 3263 3267
spec 221 3057 565
spec 3268 1 3269
= 209 3044
imp 3271 83
all 3272
imp 3273 83
imp 3262 213
imp 3274 3275
spec 3077 3057 3079
spec 3276 1 3277
= 512 3057
spec 3247 8 565
= 0 3026
refl 3057
law 3282
subst 3281 3057 664 3177 3283
mp 954 975 3220
mp 953 3285 1028
subst 854 858 664 952 3286
subst 854 664 3057 3284 3287
mp 3279 3280 3288
intro 3289
mp 3249 3278 3290
mp 3256 3291 565
mp 3063 3064 3292
intro 3293
mp 3257 3270 3294
intro 3295
gen 3296
gen 3297
spec 3251 225 3298
spec 3245 116 3299
mp 3015 3300 565
mp 502 565 3301
mp 506 3240 3302
intro 3303
mp 564 565 3304
imp 508 1795
imp 1799 3306
imp 1802 97
imp 1807 3308
all 3309
imp 433 97
imp 291 3311
all 3312
all 3313
+ 101 512
+ 3315 20
s 3316
+ 3317 0
= 3318 3316
imp 3319 83
all 3320
imp 3321 83
+ 20 209
+ 3323 8
spec 161 3324 565
+ 148 101
+ 3326 9
+ 3327 0
= 3328 3316
imp 3329 83
all 3330
imp 3331 83
= 3318 3327
imp 3333 83
all 3334
imp 3335 83
+ 116 596
+ 3337 101
s 3338
+ 3339 0
+ 246 116
+ 3341 148
= 3340 3342
imp 3343 83
all 3344
imp 3345 83
+ 3342 0
= 3347 8
imp 3348 83
all 3349
imp 3350 83
= 3340 8
imp 3352 83
all 3353
imp 3354 83
imp 3351 3355
imp 3346 3356
+ 225 614
+ 3358 116
s 3359
+ 3360 0
= 3361 20
imp 3362 83
all 3363
imp 3364 83
= 3361 8
imp 3366 83
all 3367
imp 3368 83
imp 97 3369
imp 3365 3370
all 3371
+ 9 20
+ 3373 173
s 3324
spec 114 3375 565
spec 3372 3374 3376
spec 3357 3324 3377
+ 3375 1
= 3379 3374
spec 3334 1 565
+ 3317 1
= 3382 0
+ 657 677
+ 55 3384
= 0 3327
= 3327 0
+ 51 1892
+ 3388 2023
+ 1892 955
= 3390 3384
+ 1904 2028
+ 673 1166
= 3392 3393
+ 51 1904
+ 3395 2032
+ 55 3393
= 3396 3397
imp 3394 3398
imp 672 3399
+ 2404 2038
= 3401 8
+ 51 2404
+ 3403 2042
= 3404 695
imp 3402 3405
imp 672 3406
all 3407
+ 2414 2049
= 3409 8
+ 51 2414
+ 3411 2053
= 3412 360
imp 3410 3413
imp 700 3414
all 3415
all 3416
+ 51 2427
+ 3418 720
= 3419 360
imp 2429 3420
imp 700 3421
all 3422
all 3423
all 3424
spec 736 1892 749
spec 3425 955 3426
spec 3417 54 3427
spec 3408 3384 3428
spec 3400 0 3429
mp 672 3430 755
= 690 1166
+ 1957 875
+ 55 1166
= 3433 3434
imp 3432 3435
imp 760 3436
+ 2454 887
= 3438 695
imp 706 3439
imp 760 3440
all 3441
+ 716 896
= 3443 8
+ 2462 899
= 3445 360
imp 3444 3446
imp 773 3447
all 3448
all 3449
spec 2478 675 2479
spec 3450 54 3451
spec 3442 677 3452
spec 3437 8 3453
mp 760 3454 815
spec 767 20 813
mp 760 3456 815
mp 758 3457 825
mp 678 3455 3458
mp 3391 3431 3459
= 173 2023
= 3373 3388
+ 665 1904
= 3326 3463
+ 3463 0
= 3327 3465
imp 832 3466
imp 3464 3467
= 3341 8
= 3342 11
imp 838 3470
imp 3469 3471
all 3472
+ 223 225
= 3474 8
+ 3474 20
= 3476 11
imp 269 3477
imp 3475 3478
all 3479
all 3480
spec 339 3373 565
spec 3481 173 3482
spec 3473 3388 3483
spec 3468 2023 3484
= 3326 0
+ 51 1580
+ 3487 1897
+ 51 1901
+ 3489 1907
= 3490 3395
imp 1905 3491
imp 862 3492
+ 51 1913
+ 3494 1918
= 3495 878
imp 1916 3496
imp 862 3497
all 3498
+ 51 1924
+ 3500 1930
= 3501 360
imp 1928 3502
imp 883 3503
all 3504
all 3505
+ 51 1939
+ 3507 780
= 3508 360
imp 1941 3509
imp 883 3510
all 3511
all 3512
all 3513
spec 914 1580 915
spec 3514 999 3515
spec 3506 1 3516
spec 3499 1892 3517
spec 3493 0 3518
mp 862 3519 921
mp 1900 3520 1993
= 9 3487
+ 665 1901
= 148 3523
+ 3523 0
= 3326 3525
imp 962 3526
imp 3524 3527
= 3341 11
imp 2004 3529
imp 837 3530
all 3531
spec 849 20 850
spec 3532 3487 3533
spec 3528 1897 3534
+ 2197 2022
+ 955 1117
= 3537 1580
+ 2028 2027
= 3539 1901
+ 2205 2031
= 3541 3489
imp 3540 3542
imp 862 3543
+ 2038 2037
= 3545 8
+ 2214 2041
= 3547 878
imp 3546 3548
imp 862 3549
all 3550
+ 2049 2048
= 3552 8
+ 2224 2052
= 3554 360
imp 3553 3555
imp 883 3556
all 3557
all 3558
+ 2235 780
= 3560 360
imp 2234 3561
imp 883 3562
all 3563
all 3564
all 3565
spec 914 955 915
spec 3566 1117 3567
spec 3559 1 3568
spec 3551 1580 3569
spec 3544 0 3570
mp 862 3571 921
= 1052 693
imp 2249 3573
imp 672 3574
= 1061 695
imp 1059 3576
imp 672 3577
all 3578
+ 899 1484
= 3580 360
imp 2260 3581
imp 700 3582
all 3583
all 3584
spec 2596 1040 2597
spec 3585 54 3586
spec 3579 675 3587
spec 3575 8 3588
mp 672 3589 755
mp 1042 3590 2283
mp 3538 3572 3591
= 596 2290
imp 269 3593
imp 2289 3594
spec 966 2197 973
spec 3595 2022 3596
mp 2287 3597 2310
mp 2139 3598 2195
subst 854 3536 3487 3592 3599
subst 838 512 3487 3600 1031
mp 3522 3535 3601
mp 1995 3602 2387
subst 3486 3488 3388 3521 3603
mp 3462 3485 3604
subst 832 209 2023 2343 1148
mp 3461 3605 3606
subst 3387 3389 3385 3460 3607
refl 3374
law 3609
subst 3386 3374 3385 3608 3610
+ 3385 2393
+ 3384 1694
= 3613 3384
+ 3393 2202
= 3615 3393
+ 3397 2399
= 3617 3397
imp 3616 3618
imp 760 3619
+ 686 1175
+ 3621 2211
= 3622 8
+ 55 3621
+ 3624 2408
= 3625 695
imp 3623 3626
imp 760 3627
all 3628
+ 701 1185
+ 3630 2221
= 3631 8
+ 55 3630
+ 3633 2418
= 3634 360
imp 3632 3635
imp 773 3636
all 3637
all 3638
+ 2425 658
+ 715 3640
+ 3641 101
= 3642 8
+ 55 3641
+ 3644 780
= 3645 360
imp 3643 3646
imp 773 3647
all 3648
all 3649
all 3650
spec 796 3384 809
spec 3651 1694 3652
spec 3639 54 3653
spec 3629 3384 3654
spec 3620 0 3655
mp 760 3656 815
= 1167 1166
+ 3434 1635
= 3659 3434
imp 3658 3660
imp 760 3661
+ 55 1175
+ 3663 1643
= 3664 695
imp 1177 3665
imp 760 3666
all 3667
+ 1185 1481
= 3669 8
+ 55 1185
+ 3671 1650
= 3672 360
imp 3670 3673
imp 773 3674
all 3675
all 3676
+ 3640 101
= 3678 8
+ 55 3640
+ 3680 780
= 3681 360
imp 3679 3682
imp 773 3683
all 3684
all 3685
all 3686
spec 796 677 809
spec 3687 1040 3688
spec 3677 54 3689
spec 3668 677 3690
spec 3662 8 3691
mp 760 3692 815
spec 1207 20 1230
mp 760 3694 815
mp 1203 3695 1233
mp 1160 3693 3696
mp 3614 3657 3697
= 3375 3385
+ 657 3393
= 3317 3700
+ 3700 0
= 3382 3702
imp 1711 3703
imp 3701 3704
= 3339 8
+ 3339 1
= 3707 11
imp 1711 3708
imp 3706 3709
all 3710
= 3360 8
+ 3360 20
= 3713 11
imp 269 3714
imp 3712 3715
all 3716
all 3717
spec 339 3375 565
spec 3718 1 3719
spec 3711 3385 3720
spec 3705 2393 3721
= 3317 0
+ 54 3324
+ 54 3316
= 3725 0
+ 2197 1893
+ 955 1892
= 3728 3384
+ 2028 1904
= 3730 3393
+ 2205 1909
= 3732 3397
imp 3731 3733
imp 672 3734
+ 2038 2404
= 3736 8
+ 2214 2407
= 3738 695
imp 3737 3739
imp 672 3740
all 3741
+ 2049 2414
= 3743 8
+ 2224 2417
= 3745 360
imp 3744 3746
imp 700 3747
all 3748
all 3749
spec 2242 1892 2243
spec 3750 54 3751
spec 3742 3384 3752
spec 3735 0 3753
mp 672 3754 755
= 1273 1166
+ 875 1957
= 3757 3434
imp 3756 3758
imp 672 3759
+ 887 2454
= 3761 695
imp 1281 3762
imp 672 3763
all 3764
+ 896 716
= 3766 8
+ 899 2462
= 3768 360
imp 3767 3769
imp 700 3770
all 3771
all 3772
spec 2596 674 2597
spec 3773 54 3774
spec 3765 677 3775
spec 3760 8 3776
mp 672 3777 755
spec 1296 20 1308
mp 672 3779 755
mp 758 3780 825
mp 1268 3778 3781
mp 3729 3755 3782
= 3324 1893
= 3316 0
= 3725 2290
imp 3785 3786
imp 2289 3787
= 3338 0
+ 54 3338
= 3790 11
imp 3789 3791
imp 961 3792
all 3793
spec 971 3324 972
spec 3794 2197 3795
spec 3788 1893 3796
mp 2287 3797 2310
+ 55 830
+ 3799 2022
+ 830 1117
= 3801 1892
+ 343 687
+ 3803 2027
= 3804 1904
+ 55 3803
+ 3806 2031
= 3807 1909
imp 3805 3808
imp 760 3809
+ 688 702
+ 3811 2037
= 3812 8
+ 55 3811
+ 3814 2041
= 3815 695
imp 3813 3816
imp 760 3817
all 3818
+ 703 716
+ 3820 2048
= 3821 8
+ 55 3820
+ 3823 2052
= 3824 360
imp 3822 3825
imp 773 3826
all 3827
all 3828
+ 895 2426
+ 3830 101
= 3831 8
+ 55 3830
+ 3833 780
= 3834 360
imp 3832 3835
imp 773 3836
all 3837
all 3838
all 3839
spec 796 830 809
spec 3840 1117 3841
spec 3829 54 3842
spec 3819 1892 3843
spec 3810 0 3844
mp 760 3845 815
+ 692 1051
= 3847 1957
imp 2447 3848
imp 672 3849
+ 707 1060
= 3851 695
imp 2453 3852
imp 672 3853
all 3854
+ 719 1484
= 3856 360
imp 2461 3857
imp 700 3858
all 3859
all 3860
+ 51 2426
+ 3862 720
= 3863 360
imp 2470 3864
imp 700 3865
all 3866
all 3867
all 3868
spec 736 674 749
spec 3869 1040 3870
spec 3861 54 3871
spec 3855 674 3872
spec 3850 8 3873
mp 672 3874 755
mp 2445 3875 2503
mp 3802 3846 3876
= 3323 3799
+ 657 3803
= 3315 3879
+ 3879 0
= 3316 3881
imp 269 3882
imp 3880 3883
= 3337 8
= 3338 11
imp 962 3886
imp 3885 3887
all 3888
= 3358 8
+ 3358 20
= 3891 11
imp 269 3892
imp 3890 3893
all 3894
all 3895
spec 339 3323 565
spec 3896 8 3897
spec 3889 3799 3898
spec 3884 2022 3899
= 3315 0
+ 1897 2023
+ 999 955
= 3903 830
+ 1902 2028
= 3905 3803
+ 1907 2032
= 3907 3806
imp 3906 3908
imp 672 3909
+ 1914 2038
= 3911 8
+ 1918 2042
= 3913 695
imp 3912 3914
imp 672 3915
all 3916
+ 1926 2049
= 3918 8
+ 1930 2053
= 3920 360
imp 3919 3921
imp 700 3922
all 3923
all 3924
+ 51 2649
+ 3926 720
= 3927 360
imp 2651 3928
imp 700 3929
all 3930
all 3931
all 3932
spec 736 999 749
spec 3933 955 3934
spec 3925 54 3935
spec 3917 830 3936
spec 3910 0 3937
mp 672 3938 755
= 3113 687
= 3115 692
imp 3940 3941
imp 862 3942
= 3122 878
imp 3121 3944
imp 862 3945
all 3946
+ 1925 896
= 3948 8
+ 1967 899
= 3950 360
imp 3949 3951
imp 883 3952
all 3953
all 3954
+ 2691 780
= 3956 360
imp 2690 3957
imp 883 3958
all 3959
all 3960
all 3961
spec 914 863 915
spec 3962 675 3963
spec 3955 1 3964
spec 3947 674 3965
spec 3943 8 3966
mp 862 3967 921
spec 3146 20 3158
mp 760 3969 815
mp 672 3970 755
mp 3108 3968 3971
mp 3904 3939 3972
= 101 2347
+ 2347 0
= 3315 3975
imp 1034 3976
imp 3974 3977
= 3337 11
imp 854 3979
imp 2150 3980
all 3981
= 225 8
= 2967 11
imp 269 3984
imp 3983 3985
all 3986
all 3987
spec 339 20 565
spec 3988 209 3989
spec 3982 1897 3990
spec 3978 2023 3991
mp 1995 3992 2387
mp 2138 3993 2343
subst 3901 3902 3799 3973 3994
mp 3878 3900 3995
mp 2139 3996 2195
subst 3785 3800 1893 3877 3997
mp 3784 3798 3998
subst 3726 3727 3385 3783 3999
spec 341 3324 565
subst 3723 3724 3385 4000 4001
mp 3699 3722 4002
mp 2506 4003 2889
subst 3383 3612 3385 3698 4004
subst 3383 3385 3374 3611 4005
mp 3380 3381 4006
intro 4007
mp 3336 3378 4008
+ 3326 0
= 4010 3315
imp 4011 83
all 4012
imp 4013 83
+ 3341 0
= 4015 3337
imp 4016 83
all 4017
imp 4018 83
+ 3337 8
= 3347 4020
imp 4021 83
all 4022
imp 4023 83
imp 166 4024
imp 4019 4025
+ 3474 0
= 4027 3358
imp 4028 83
all 4029
imp 4030 83
+ 3476 0
+ 3358 8
= 4032 4033
imp 4034 83
all 4035
imp 4036 83
imp 97 4037
imp 4031 4038
all 4039
+ 226 350
+ 4041 0
= 4042 101
imp 4043 83
all 4044
imp 4045 83
+ 4041 20
+ 4047 0
= 4048 124
imp 4049 83
all 4050
imp 4051 83
imp 97 4052
imp 4046 4053
all 4054
all 4055
spec 133 3373 565
spec 4056 3323 4057
spec 4040 173 4058
spec 4026 8 4059
= 102 512
imp 4061 83
all 4062
imp 4063 83
= 247 116
imp 4065 83
all 4066
imp 4067 83
+ 116 8
= 4015 4069
imp 4070 83
all 4071
imp 4072 83
imp 1819 4073
imp 4068 4074
+ 225 8
= 1352 4076
imp 4077 83
all 4078
imp 4079 83
imp 97 4080
imp 558 4081
all 4082
spec 1373 20 1374
spec 4083 20 4084
spec 4075 209 4085
mp 291 4086 565
= 20 209
imp 962 1819
spec 99 20 565
spec 4089 209 4090
= 0 512
refl 209
law 4093
subst 4092 209 20 565 4094
mp 4088 4091 4095
mp 4064 4087 4096
mp 4014 4060 4097
mp 219 4098 565
mp 3332 4009 4099
mp 3322 3325 4100
intro 4101
mp 593 595 4102
intro 4103
intro 4104
gen 4105
gen 4106
gen 4107
spec 3314 116 4108
spec 3310 101 4109
spec 3307 8 4110
mp 558 4111 565
mp 513 4112 565
intro 4113
= 10 350
imp 4115 83
all 4116
imp 4117 83
imp 1802 83
all 4119
imp 4120 83
imp 4118 4121
imp 219 436
all 4123
imp 585 83
spec 1390 54 1391
= 3038 3026
imp 4127 83
all 4128
imp 4129 83
spec 161 3057 565
+ 9 148
+ 4132 0
= 4133 3026
imp 4134 83
all 4135
imp 4136 83
= 3038 4132
imp 4138 83
all 4139
imp 4140 83
+ 148 246
= 3046 4142
imp 4143 83
all 4144
imp 4145 83
+ 4142 0
= 4147 8
imp 4148 83
all 4149
imp 4150 83
imp 4151 3050
imp 4146 4152
+ 116 54
s 4154
+ 4155 0
= 4156 20
imp 4157 83
all 4158
imp 4159 83
= 4156 8
imp 4161 83
all 4162
imp 4163 83
imp 97 4164
imp 4160 4165
all 4166
+ 173 9
spec 114 3078 565
spec 4167 4168 4169
spec 4153 3057 4170
+ 3078 0
= 4172 4168
spec 4139 0 565
+ 3037 8
= 4175 0
= 0 4132
= 4132 0
+ 667 664
+ 680 679
= 4180 682
imp 1268 4181
imp 760 4182
+ 693 692
= 4184 695
imp 1274 4185
imp 760 4186
all 4187
+ 708 707
= 4189 360
imp 1281 4190
imp 773 4191
all 4192
all 4193
spec 1571 663 1572
spec 4194 54 4195
spec 4188 659 4196
spec 4183 0 4197
mp 760 4198 815
mp 1266 4199 1311
= 9 1580
= 4132 1582
imp 838 4202
imp 4201 4203
= 148 8
= 4142 11
imp 1533 4206
imp 4205 4207
all 4208
+ 246 20
= 4210 11
imp 269 4211
imp 837 4212
all 4213
all 4214
spec 339 173 565
spec 4215 9 4216
spec 4209 667 4217
spec 4204 664 4218
mp 828 4219 1149
mp 829 4220 1032
subst 4178 4179 660 4200 4221
refl 4168
law 4223
subst 4177 4168 660 4222 4224
= 3078 1155
= 3037 1237
= 4175 1239
imp 93 4228
imp 4227 4229
= 3045 8
+ 3045 20
= 4232 11
imp 269 4233
imp 4231 4234
all 4235
= 4155 8
+ 4155 20
= 4238 11
imp 269 4239
imp 4237 4240
all 4241
all 4242
spec 339 3078 565
spec 4243 0 4244
spec 4236 1155 4245
spec 4230 1036 4246
mp 4226 4247 3181
mp 1109 4248 1145
subst 4176 1156 660 1235 4249
subst 4176 660 4168 4225 4250
mp 4173 4174 4251
intro 4252
mp 4141 4171 4253
= 4147 124
imp 4255 83
all 4256
imp 4257 83
imp 1388 4258
imp 291 4259
+ 4210 0
= 4261 4069
imp 4262 83
all 4263
imp 4264 83
imp 97 4265
imp 4068 4266
all 4267
= 224 101
imp 4269 83
all 4270
imp 4271 83
= 1352 124
imp 4273 83
all 4274
imp 4275 83
imp 97 4276
imp 4272 4277
all 4278
all 4279
spec 133 173 565
spec 4280 8 4281
spec 4268 9 4282
spec 4260 54 4283
mp 219 4284 565
mp 585 4285 565
mp 4137 4254 4286
mp 4130 4131 4287
intro 4288
mp 4125 4126 4289
intro 4290
gen 4291
gen 4292
spec 4124 116 4293
spec 4122 101 4294
mp 558 4295 565
mp 511 565 4296
mp 513 4114 4297
intro 4298
mp 506 4299 3302
intro 4300
mp 563 3305 4301
intro 4302
intro 4303
= 526 1
imp 4305 1716
* 498 0
+ 4307 1
= 4308 1
imp 4309 83
all 4310
imp 4311 83
imp 4312 83
imp 502 4313
imp 4314 83
imp 502 4315
imp 4316 83
imp 4306 4317
imp 4318 83
imp 4305 281
+ 4307 101
= 4321 1
imp 4322 83
all 4323
imp 4324 83
imp 4325 83
imp 506 4326
imp 4327 83
imp 502 4328
imp 4329 83
imp 4320 4330
imp 4331 83
= 498 1
= 101 1
imp 4333 4334
= 224 3016
imp 4336 83
all 4337
imp 4338 83
* 3016 0
+ 4340 116
= 4341 1
imp 4342 83
all 4343
imp 4344 83
imp 4345 83
imp 4339 4346
imp 4347 83
imp 3244 4348
imp 4349 83
imp 4335 4350
imp 4351 83
imp 4333 171
+ 4340 8
= 4354 1
imp 4355 83
all 4356
imp 4357 83
imp 4358 83
imp 3020 4359
imp 4360 83
imp 3244 4361
imp 4362 83
imp 4353 4363
imp 4364 83
imp 4365 962
imp 4352 4366
= 3016 1
imp 4368 408
v n8
+ 4370 54
= 209 4371
imp 4372 83
all 4373
imp 4374 83
= 149 4371
imp 4376 83
all 4377
imp 4378 83
* 4371 0
+ 4380 20
= 4381 1
imp 4382 83
all 4383
imp 4384 83
imp 4385 83
imp 4379 4386
imp 4387 83
imp 4375 4388
imp 4389 83
imp 4369 4390
imp 4391 83
imp 4368 171
= 10 4371
imp 4394 83
all 4395
imp 4396 83
+ 4380 8
= 4398 1
imp 4399 83
all 4400
imp 4401 83
imp 4402 83
imp 4397 4403
imp 4404 83
imp 4375 4405
imp 4406 83
imp 4393 4407
imp 4408 83
imp 4409 93
imp 4392 4410
all 4411
= 293 1
imp 4413 83
all 4414
imp 4415 83
imp 4416 83
imp 291 4417
imp 4418 83
imp 287 4419
imp 4420 83
imp 409 4421
imp 4422 83
imp 281 171
= 311 1
imp 4425 83
all 4426
imp 4427 83
imp 4428 83
imp 310 4429
imp 4430 83
imp 287 4431
imp 4432 83
imp 4424 4433
imp 4434 83
imp 4435 93
imp 4423 4436
all 4437
all 4438
spec 327 1 565
spec 4439 526 4440
spec 4412 20 4441
spec 4367 1 4442
mp 4332 4443 565
intro 1722
mp 4306 565 4445
mp 502 565 565
* 526 1
+ 4448 1
= 4449 1
spec 4310 1 565
* 498 1
+ 4452 1
= 4453 0
= 4453 2
= 4452 0
* 797 1
mul0 797
law 4458
* 0 1
= 4452 4460
+ 350 0
+ 0 350
= 4462 4463
spec 18 225 565
spec 4464 54 4465
refl 4448
law 4467
subst 4461 526 797 4466 4468
subst 4456 4457 1 4459 4469
refl 4449
law 4471
subst 4455 4448 1 4470 4472
subst 4454 861 1 1127 4473
mp 4450 4451 4474
intro 4475
mp 4312 4447 4476
intro 4477
intro 4478
mp 4316 4446 4479
intro 4480
mp 4319 4444 4481
intro 4482
mp 554 4304 4483
intro 4484
imp 4365 171
spec 496 526 565
spec 4486 20 4487
mp 4332 4488 565
mp 281 4485 4489
intro 4490
imp 534 83
imp 529 4492
imp 4493 83
+ 3016 0
= 4495 1
imp 4496 83
all 4497
imp 4498 83
imp 4499 522
imp 3024 171
imp 4501 83
imp 4500 4502
imp 4503 83
imp 4504 553
imp 1742 550
= 5 20
imp 4507 83
all 4508
imp 4509 83
imp 4510 171
imp 4511 83
imp 4506 4512
imp 4513 83
imp 4514 553
all 4515
spec 482 1 565
spec 4516 526 4517
spec 4505 0 4518
mp 4494 4519 565
mp 553 4491 4520
intro 4521
imp 520 83
imp 514 4523
imp 4524 83
imp 4121 508
= 4462 54
imp 4527 83
all 4528
imp 4529 83
imp 4530 171
imp 4531 83
imp 4526 4532
imp 4533 83
= 11 350
imp 4535 83
all 4536
imp 4537 83
imp 4534 4538
= 28 1803
imp 4540 83
all 4541
imp 4542 83
imp 4543 4535
+ 1803 0
= 4545 20
imp 4546 83
all 4547
imp 4548 83
imp 4549 171
imp 4550 83
imp 4544 4551
imp 4552 83
= 11 1803
imp 4554 83
all 4555
imp 4556 83
imp 4553 4557
all 4558
spec 482 116 565
spec 4559 54 4560
spec 4539 8 4561
mp 4525 4562 565
mp 549 4522 4563
intro 4564
imp 4365 553
imp 494 553
all 4567
spec 478 1 565
spec 4568 526 4569
spec 4566 20 4570
mp 4332 4571 565
mp 545 4565 4572
intro 4573
imp 4305 171
= 10 498
imp 4576 83
all 4577
imp 4578 83
+ 4307 8
= 4580 1
imp 4581 83
all 4582
imp 4583 83
imp 4584 83
imp 4579 4585
imp 4586 83
imp 502 4587
imp 4588 83
imp 4575 4589
imp 4590 83
spec 4367 0 4442
mp 4332 4592 565
imp 522 171
+ 3057 0
= 4595 1
imp 4596 171
all 4597
spec 194 0 565
spec 193 1 4599
imp 1780 553
spec 331 1 565
spec 4601 0 4602
+ 3026 8
+ 4604 0
= 4605 1
imp 4606 83
all 4607
imp 4608 83
= 209 4604
imp 4610 83
all 4611
imp 4612 83
+ 3044 20
= 209 4614
imp 4615 83
all 4616
imp 4617 83
+ 4614 0
= 4619 8
imp 4620 83
all 4621
imp 4622 83
imp 4623 213
imp 4618 4624
spec 3077 4595 3079
spec 4625 1 4626
+ 54 16
= 4628 4595
spec 4611 16 565
+ 8 20
+ 54 4631
= 4632 0
= 0 4604
= 4604 0
+ 664 1036
+ 663 1035
= 4637 663
+ 679 1043
= 4639 1462
imp 2445 4640
imp 672 4641
= 2446 8
= 3847 695
imp 4643 4644
imp 672 4645
all 4646
= 3851 360
imp 2453 4648
imp 700 4649
all 4650
all 4651
spec 727 1035 750
spec 4652 54 4653
spec 4647 663 4654
spec 4642 0 4655
mp 672 4656 755
spec 2488 8 2500
mp 760 4658 815
mp 760 4659 815
mp 4638 4657 4660
= 3026 830
= 4604 833
imp 93 4663
imp 4662 4664
= 3044 8
= 4614 11
imp 269 4667
imp 4666 4668
all 4669
= 4154 8
+ 4154 20
= 4672 11
imp 269 4673
imp 4671 4674
all 4675
all 4676
spec 339 3057 565
spec 4677 0 4678
spec 4670 664 4679
spec 4665 1036 4680
mp 3089 4681 3177
mp 1109 4682 1145
subst 4635 4636 1453 4661 4683
refl 4595
law 4685
subst 4634 4595 1453 4684 4686
+ 55 856
+ 855 4688
+ 55 863
+ 866 4690
= 4691 1462
imp 865 4692
imp 672 4693
= 2573 695
imp 874 4695
imp 672 4696
all 4697
= 2578 360
imp 886 4699
imp 700 4700
all 4701
all 4702
spec 1073 856 1074
spec 4703 54 4704
spec 4698 663 4705
spec 4694 0 4706
mp 672 4707 755
mp 860 4708 951
= 16 4688
= 4631 0
= 4632 957
imp 4711 4712
imp 956 4713
+ 20 101
= 4715 0
+ 54 4715
= 4717 11
imp 4716 4718
imp 961 4719
all 4720
spec 971 16 972
spec 4721 855 4722
spec 4714 4688 4723
mp 954 4724 3220
+ 1036 857
+ 1035 856
= 4727 856
+ 1043 867
= 4729 4690
imp 2800 4730
imp 760 4731
= 2801 8
+ 1051 876
= 4734 695
imp 4733 4735
imp 760 4736
all 4737
+ 1060 888
= 4739 360
imp 2808 4740
imp 773 4741
all 4742
all 4743
spec 1491 856 1492
spec 4744 54 4745
spec 4738 856 4746
spec 4732 0 4747
mp 760 4748 815
spec 2839 8 2851
mp 672 4750 755
mp 862 4751 921
mp 4728 4749 4752
= 4631 1529
imp 269 4754
imp 1528 4755
= 4715 11
imp 962 4757
imp 40 4758
all 4759
spec 338 8 1538
spec 4760 1036 4761
spec 4756 857 4762
mp 1109 4763 1145
mp 953 4764 1028
subst 4711 4726 4688 4753 4765
mp 4710 4725 4766
subst 4633 4689 1453 4709 4767
subst 4633 1453 4595 4687 4768
mp 4629 4630 4769
intro 4770
mp 4613 4627 4771
imp 4635 4623
spec 99 4595 565
spec 4773 1 4774
mp 4596 4775 565
mp 4609 4772 4776
mp 3063 3064 4777
intro 4778
mp 1780 4603 4779
mp 553 4600 4780
= 10 1
imp 4782 83
all 4783
imp 4784 83
imp 4785 83
spec 330 1 594
mp 4786 4787 4779
mp 91 4781 4788
intro 4789
gen 4790
gen 4791
spec 4598 225 4792
spec 4594 0 4793
mp 528 4794 565
intro 4795
mp 4575 565 4796
imp 522 3020
imp 4596 3030
all 4799
= 3252 8
imp 4801 83
all 4802
imp 4803 83
imp 4804 83
spec 3268 0 3269
mp 4805 4806 4779
intro 4807
gen 4808
gen 4809
spec 4800 225 4810
spec 4798 0 4811
mp 528 4812 565
mp 4579 565 4813
* 526 54
+ 4815 0
= 4816 1
spec 4582 54 565
* 498 54
+ 4819 0
= 4820 1
imp 522 4821
* 3057 54
+ 4823 0
= 4824 1
imp 4596 4825
all 4826
* 3026 54
+ 4828 8
= 5 4829
imp 4830 83
all 4831
imp 4832 83
+ 4829 0
= 4834 1
imp 4835 83
all 4836
imp 4837 83
* 3044 54
+ 4839 20
+ 4840 0
= 4841 8
imp 4842 83
all 4843
imp 4844 83
= 11 4840
imp 4846 83
all 4847
imp 4848 83
= 4829 0
imp 4849 4850
imp 4845 4851
spec 194 4824 565
spec 4852 1 4853
= 209 4829
imp 4855 83
all 4856
imp 4857 83
imp 4858 83
spec 4601 4824 4602
mp 4859 4860 4779
mp 4838 4854 4861
s 4829
+ 4863 0
= 4864 1
imp 4865 83
all 4866
imp 4867 83
imp 4868 83
s 4840
+ 4870 0
= 4871 8
imp 4872 83
all 4873
imp 4874 83
imp 4875 83
imp 4876 4849
spec 331 4824 565
spec 4877 1 4878
mp 4869 4879 4779
mp 4833 4862 4880
intro 4881
gen 4882
gen 4883
spec 4827 225 4884
spec 4822 0 4885
mp 528 4886 565
mp 4817 4818 4887
intro 4888
mp 4584 4814 4889
intro 4890
intro 4891
mp 4588 4797 4892
intro 4893
mp 4591 4593 4894
intro 4895
imp 4504 4500
imp 4514 4506
all 4898
spec 207 1 565
spec 4899 526 4900
spec 4897 0 4901
mp 4494 4902 565
mp 525 4903 565
mp 528 4896 4904
intro 4905
intro 4906
mp 541 4574 4907
intro 4908
mp 534 565 565
intro 4910
intro 4911
mp 4493 565 4912
intro 4913
dne 4914
mp 534 4909 4915
intro 4916
mp 529 565 565
intro 4918
intro 4919
mp 4493 565 4920
intro 4921
dne 4922
mp 529 4917 4923
intro 4924
mp 520 565 565
intro 4926
intro 4927
mp 4524 565 4928
intro 4929
dne 4930
mp 520 4925 4931
intro 4932
mp 514 565 565
intro 4934
intro 4935
mp 4524 565 4936
intro 4937
dne 4938
mp 514 4933 4939
intro 4940
mp 4329 565 565
intro 4942
intro 4943
mp 4331 565 4944
intro 4945
dne 4946
mp 502 4947 565
mp 506 565 565
intro 4949
intro 4950
mp 4327 4948 4951
intro 4952
dne 4953
intro 4954
mp 507 4941 4955
intro 4956
intro 4957
intro 4958
intro 4959
intro 4960
intro 4961
gen 4962
gen 4963
gen 4964
gen 4965
gen 4966
gen 4967
intro 4968
imp 408 1716
+ 70 1
= 4971 1
imp 4972 83
all 4973
imp 4974 83
imp 4975 83
imp 436 4976
imp 4977 83
imp 436 4978
imp 4979 83
imp 4970 4980
imp 4981 83
imp 4334 408
= 209 116
imp 4984 83
all 4985
imp 4986 83
= 149 116
imp 4988 83
all 4989
imp 4990 83
* 116 0
+ 4992 20
= 4993 1
imp 4994 83
all 4995
imp 4996 83
imp 4997 83
imp 4991 4998
imp 4999 83
imp 4987 5000
imp 5001 83
imp 4983 5002
imp 5003 83
imp 4334 171
+ 4992 8
= 5006 1
imp 5007 83
all 5008
imp 5009 83
imp 5010 83
imp 413 5011
imp 5012 83
imp 4987 5013
imp 5014 83
imp 5005 5015
imp 5016 83
imp 5017 93
imp 5004 5018
all 5019
spec 4439 8 4440
spec 5020 0 5021
spec 4437 1 5022
mp 494 5023 565
mp 4970 565 4445
mp 436 565 565
* 8 1
+ 5027 1
= 5028 1
spec 4973 1 565
* 20 1
+ 5031 1
= 5032 0
= 5032 2
mul0 8
law 5035
refl 5028
law 5037
subst 5034 5027 1 5036 5038
subst 5033 861 1 1127 5039
mp 5029 5030 5040
intro 5041
mp 4975 5026 5042
intro 5043
intro 5044
mp 4979 5025 5045
intro 5046
mp 4982 5024 5047
intro 5048
gen 5049
gen 5050
mp 497 4969 5051
intro 5052
= 16 20
spec 473 8 565
mp 200 565 565
intro 5056
intro 5057
mp 203 565 5058
intro 5059
dne 5060
= 11 116
imp 5062 83
all 5063
imp 5064 83
imp 1820 5065
spec 186 20 565
spec 5066 8 5067
mp 1815 5068 565
mp 199 5061 5069
spec 18 0 565
spec 17 8 5071
subst 4711 11 20 5070 5072
mp 5054 5055 5073
intro 5074
mp 475 565 5075
intro 5076
= 0 8
mp 201 565 565
intro 5079
intro 5080
mp 203 565 5081
intro 5082
dne 5083
mp 106 5084 565
refl 0
law 5086
subst 5078 0 1 5085 5087
spec 91 20 565
subst 5065 1 0 5088 5089
mp 475 565 5090
intro 5091
mp 1815 5077 5092
intro 5093
dne 5094
intro 5095
gen 5096
gen 5097
gen 5098
mp 483 5053 5099
intro 5100
+ 137 0
= 5102 116
imp 5103 83
imp 413 5104
imp 5105 83
imp 5106 83
all 5107
imp 5108 83
imp 287 5109
imp 5110 83
imp 4424 5111
imp 5112 83
imp 5113 83
all 5114
= 394 225
imp 5116 83
imp 310 5117
imp 5118 83
imp 5119 83
all 5120
imp 5121 83
imp 436 5122
imp 5123 83
imp 432 5124
imp 5125 83
imp 5126 83
all 5127
imp 5128 83
spec 444 20 565
spec 5129 8 5130
= 28 116
imp 5132 83
all 5133
imp 5134 83
+ 8 70
= 5136 101
spec 5133 70 565
+ 20 137
= 5139 0
= 136 225
imp 5141 83
imp 261 5142
imp 5143 83
imp 5144 83
all 5145
imp 5146 83
imp 4987 5147
imp 5148 83
imp 4983 5149
imp 5150 83
= 0 116
imp 4334 5152
= 5006 225
imp 5154 83
all 5155
imp 5156 83
imp 5157 83
imp 413 5158
imp 5159 83
imp 4987 5160
imp 5161 83
imp 5153 5162
imp 5163 83
imp 5164 5103
imp 5151 5165
= 116 1
imp 5167 408
* 225 20
+ 5169 0
= 5170 350
imp 5171 83
imp 4118 5172
imp 5173 83
imp 5174 83
all 5175
imp 5176 83
imp 511 5177
imp 5178 83
imp 5168 5179
imp 5180 83
= 0 225
imp 5167 5182
+ 357 8
= 5184 350
imp 5185 83
all 5186
imp 5187 83
imp 5188 83
imp 261 5189
imp 5190 83
imp 511 5191
imp 5192 83
imp 5183 5193
imp 5194 83
imp 5195 264
imp 5181 5196
all 5197
= 415 1803
imp 5199 83
imp 413 5200
imp 5201 83
imp 5202 83
all 5203
imp 5204 83
imp 287 5205
imp 5206 83
imp 409 5207
imp 5208 83
= 0 350
imp 281 5210
= 311 1803
imp 5212 83
all 5213
imp 5214 83
imp 5215 83
imp 310 5216
imp 5217 83
imp 287 5218
imp 5219 83
imp 5211 5220
imp 5221 83
= 394 350
imp 5222 5223
imp 5209 5224
all 5225
all 5226
spec 457 101 565
spec 5227 20 5228
spec 5198 0 5229
spec 5166 8 5230
mp 5113 5231 565
mp 304 5232 565
* 0 20
+ 5234 8
+ 137 20
= 0 5236
= 5236 45
* 0 101
= 292 5239
spec 66 20 565
spec 5240 0 5241
refl 360
law 5243
subst 5238 70 5234 5242 5244
subst 5237 360 5235 5245 5244
+ 8 5234
= 28 45
spec 18 8 565
spec 5248 5234 5249
= 5139 28
refl 5136
law 5252
subst 5251 70 5234 5242 5253
subst 5140 5247 5235 5250 5254
subst 5140 5235 360 5246 5255
subst 5140 360 101 5233 5256
mp 5137 5138 5257
intro 5258
mp 5135 565 5259
intro 5260
gen 5261
mp 5115 5131 5262
intro 5263
dne 5264
intro 5265
gen 5266
gen 5267
gen 5268
mp 479 5101 5269
intro 5270
imp 281 83
imp 4334 281
+ 252 0
= 5274 225
imp 5275 83
imp 261 5276
imp 5277 83
imp 5278 83
all 5279
imp 5280 83
imp 4987 5281
imp 5282 83
imp 5273 5283
imp 5284 83
imp 5164 419
imp 5285 5286
imp 4987 5287
imp 5195 267
imp 5181 5289
imp 511 5290
all 5291
imp 5223 83
imp 310 5293
imp 5294 83
imp 5222 5295
imp 5209 5296
imp 287 5297
all 5298
all 5299
spec 451 101 565
spec 5300 20 5301
spec 5292 8 5302
spec 5288 0 5303
= 1 20
imp 5305 83
= 5 101
imp 5307 83
all 5308
imp 5309 83
imp 1711 83
imp 5311 213
imp 91 5312
spec 190 1 565
spec 5313 20 5314
mp 5310 5315 5089
subst 171 1 20 565 1722
mp 281 565 5317
intro 5318
mp 5306 5316 5319
mp 287 5304 5320
mp 426 5321 565
mp 322 5322 565
mp 395 565 565
intro 5324
intro 5325
mp 397 5323 5326
intro 5327
dne 5328
mp 395 565 5329
intro 5330
+ 414 8
= 5332 0
mp 306 565 565
intro 5334
intro 5335
mp 321 565 5336
intro 5337
dne 5338
mp 281 5339 565
spec 6 0 565
= 5332 16
= 414 0
= 414 5234
refl 69
law 5345
subst 5344 20 1 565 5346
subst 5343 665 1 1129 5347
refl 394
law 5349
subst 5342 69 1 5348 5350
subst 5333 5 0 5341 5351
subst 5333 0 101 5340 5352
mp 395 565 5353
intro 5354
mp 5272 5331 5355
intro 5356
dne 5357
intro 5358
intro 5359
gen 5360
gen 5361
gen 5362
gen 5363
mp 458 5271 5364
intro 5365
mp 423 565 565
intro 5367
intro 5368
mp 425 565 5369
intro 5370
dne 5371
mp 287 5372 565
= 5332 116
imp 5374 83
imp 4991 5375
imp 5376 83
= 4993 225
imp 5378 83
all 5379
imp 5380 83
imp 5381 83
imp 4991 5382
imp 5383 83
imp 251 5379
imp 5385 83
* 225 116
+ 5387 0
= 5388 350
imp 5389 83
imp 4118 5390
imp 5391 83
= 8 20
imp 5393 83
imp 962 5394
= 149 225
imp 5396 83
all 5397
imp 5398 83
+ 252 8
= 5400 225
imp 5401 83
imp 5399 5402
imp 5403 83
= 247 350
imp 5405 83
all 5406
imp 5407 83
+ 5387 20
= 5409 350
imp 5410 83
imp 5408 5411
imp 5412 83
* 225 8
+ 5414 0
= 5415 350
imp 5416 83
imp 4118 5417
imp 5418 83
imp 2150 270
imp 5420 83
imp 5419 5421
imp 5413 5422
= 224 1803
imp 5424 83
all 5425
imp 5426 83
* 350 225
+ 5428 101
= 5429 1803
imp 5430 83
imp 5427 5431
imp 5432 83
= 10 1803
imp 5434 83
all 5435
imp 5436 83
* 350 8
+ 5438 0
= 5439 1803
imp 5440 83
imp 5437 5441
imp 5442 83
imp 962 83
imp 3983 5444
imp 5445 83
imp 5443 5446
imp 5433 5447
all 5448
= 247 4370
imp 5450 83
all 5451
imp 5452 83
* 1803 350
+ 5454 20
= 5455 4370
imp 5456 83
imp 5453 5457
imp 5458 83
= 10 4370
imp 5460 83
all 5461
imp 5462 83
* 1803 8
+ 5464 0
= 5465 4370
imp 5466 83
imp 5463 5467
imp 5468 83
= 350 8
imp 5470 270
imp 5471 83
imp 5469 5472
imp 5459 5473
all 5474
all 5475
v n9
= 247 5477
imp 5478 83
all 5479
imp 5480 83
* 4370 101
+ 5482 20
= 5483 5477
imp 5484 83
imp 5481 5485
imp 5486 83
= 10 5477
imp 5488 83
all 5489
imp 5490 83
* 4370 8
+ 5492 0
= 5493 5477
imp 5494 83
imp 5491 5495
imp 5496 83
imp 5497 272
imp 5487 5498
all 5499
all 5500
all 5501
v n10
= 253 5503
imp 5504 83
imp 251 5505
imp 5506 83
= 263 5503
imp 5508 83
imp 261 5509
imp 5510 83
imp 5511 272
imp 5507 5512
all 5513
all 5514
all 5515
all 5516
spec 279 225 565
spec 5517 116 5518
spec 5502 101 5519
spec 5476 8 5520
spec 5449 0 5521
spec 5423 20 5522
mp 5404 5523 565
mp 5386 5524 565
mp 5393 565 565
intro 5526
intro 5527
mp 5395 5525 5528
intro 5529
dne 5530
subst 5392 8 20 5531 565
intro 5532
mp 251 565 565
mp 5378 5534 565
intro 5535
mp 5386 5533 5536
mp 257 565 5537
intro 5538
gen 5539
mp 5380 565 5540
intro 5541
dne 5542
intro 5543
mp 5381 565 565
intro 5545
intro 5546
mp 5383 565 5547
intro 5548
dne 5549
mp 5381 5544 5550
intro 5551
mp 4991 565 565
intro 5553
intro 5554
mp 5383 565 5555
intro 5556
dne 5557
mp 4991 5552 5558
intro 5559
= 8 116
imp 4334 5561
imp 4987 5384
imp 5563 83
imp 5562 5564
mp 5563 565 565
intro 5566
intro 5567
mp 5565 565 5568
intro 5569
dne 5570
mp 4987 5571 565
mp 5384 5560 5572
intro 5573
mp 416 565 565
intro 5575
intro 5576
mp 418 565 5577
intro 5578
dne 5579
mp 416 5574 5580
intro 5581
mp 413 565 565
intro 5583
intro 5584
mp 418 565 5585
intro 5586
dne 5587
mp 413 5582 5588
intro 5589
mp 419 5590 565
mp 5377 565 5591
intro 5592
gen 5593
mp 421 5373 5594
intro 5595
dne 5596
intro 5597
intro 5598
intro 5599
gen 5600
gen 5601
gen 5602
gen 5603
mp 452 5366 5604
intro 5605
= 394 116
imp 5607 83
imp 310 5608
imp 5609 83
imp 5610 83
all 5611
imp 5612 83
imp 5613 83
all 5614
imp 5615 83
imp 213 5616
spec 406 8 565
spec 5617 0 5618
spec 5313 0 5314
spec 91 0 565
mp 91 5620 5621
subst 171 1 0 565 1722
mp 171 565 5623
intro 5624
mp 5311 5622 5625
mp 213 5619 5626
imp 5115 83
imp 267 83
all 5629
imp 5630 83
imp 4987 5631
imp 5632 83
imp 5005 5633
imp 5634 83
imp 5635 83
all 5636
imp 5637 83
spec 5636 8 565
imp 419 5285
imp 267 5181
all 5641
imp 5295 5209
all 5643
all 5644
spec 430 101 565
spec 5645 20 5646
spec 5642 8 5647
spec 5640 0 5648
mp 398 5649 565
mp 426 5639 5650
intro 5651
mp 5638 565 5652
intro 5653
gen 5654
mp 400 565 5655
intro 5656
dne 5657
mp 5628 565 5658
intro 5659
gen 5660
mp 403 5627 5661
intro 5662
dne 5663
mp 443 565 5664
intro 5665
imp 171 1716
+ 5027 0
= 5668 20
imp 5669 83
imp 219 5670
imp 5671 83
imp 5672 83
all 5673
imp 5674 83
imp 213 5675
imp 5676 83
imp 5667 5677
imp 5678 83
spec 441 1 565
mp 5667 565 4445
imp 213 5311
spec 169 1 565
spec 5682 0 5683
mp 213 5684 565
subst 5078 0 1 565 5087
mp 1711 5685 5686
intro 5687
dne 5688
intro 5689
mp 5676 5681 5690
intro 5691
mp 5679 5680 5692
intro 5693
mp 443 565 5694
intro 5695
mp 172 5666 5696
intro 5697
dne 5698
gen 5699
gen 5700
mp 445 5606 5701
intro 5702
spec 5682 20 5683
= 209 148
imp 5705 83
all 5706
imp 5707 83
imp 166 213
imp 5708 5709
spec 3077 173 3079
spec 5710 20 5711
imp 91 374
spec 155 1 565
spec 5713 0 5714
mp 91 5715 5621
mp 374 5712 5716
mp 310 565 565
intro 5718
intro 5719
mp 397 565 5720
intro 5721
dne 5722
mp 310 5717 5723
mp 287 5704 5724
refl 20
law 5726
subst 305 20 1 565 5727
mp 5305 5725 5728
intro 5729
dne 5730
intro 5731
mp 409 565 5732
spec 420 0 565
mp 398 5734 565
intro 5735
intro 5736
mp 423 5733 5737
intro 5738
intro 5739
gen 5740
gen 5741
gen 5742
gen 5743
mp 431 5703 5744
intro 5745
spec 214 0 565
mp 213 5747 565
imp 5109 83
all 5749
imp 5750 83
imp 5122 83
all 5752
imp 5753 83
refl 8
law 5755
subst 459 8 173 565 5756
= 10 148
imp 5758 83
all 5759
imp 5760 83
* 148 0
+ 5762 8
= 5763 116
imp 5764 83
all 5765
imp 5766 83
imp 5767 83
imp 5761 5768
imp 5769 83
imp 5770 83
all 5771
spec 392 0 565
spec 391 20 5773
= 10 223
imp 5775 83
all 5776
imp 5777 83
* 246 8
+ 5779 0
= 5780 225
imp 5781 83
imp 5778 5782
imp 5783 83
imp 5784 83
all 5785
imp 5786 83
imp 5787 83
all 5788
imp 5789 83
= 10 226
imp 5791 83
all 5792
imp 5793 83
+ 231 0
= 5795 350
imp 5796 83
imp 5794 5797
imp 5798 83
imp 5799 83
all 5800
imp 5801 83
imp 5802 83
all 5803
imp 5804 83
spec 5803 0 565
= 149 246
imp 5807 83
all 5808
imp 5809 83
imp 5810 5765
imp 5811 83
spec 5785 8 565
mp 5810 565 565
mp 5764 5814 565
intro 5815
mp 5812 5813 5816
intro 5817
mp 5787 5806 5818
intro 5819
mp 5805 565 5820
intro 5821
gen 5822
mp 5766 565 5823
intro 5824
dne 5825
intro 5826
mp 5767 565 565
intro 5828
intro 5829
mp 5769 565 5830
intro 5831
dne 5832
mp 5767 5827 5833
intro 5834
mp 5761 565 565
intro 5836
intro 5837
mp 5769 565 5838
intro 5839
dne 5840
mp 5761 5835 5841
intro 5842
mp 5770 5843 565
mp 5790 565 5844
intro 5845
gen 5846
mp 5772 5774 5847
intro 5848
dne 5849
subst 5754 173 8 5757 5850
mp 5751 565 5851
intro 5852
gen 5853
mp 176 5748 5854
intro 5855
dne 5856
intro 5857
gen 5858
gen 5859
mp 407 5746 5860
intro 5861
= 381 148
imp 5863 83
all 5864
imp 5865 83
imp 5866 83
imp 379 5867
imp 5868 83
imp 5869 83
all 5870
imp 5871 83
imp 391 5872
all 5873
= 5763 1
imp 5875 83
all 5876
imp 5877 83
imp 5878 83
imp 5761 5879
imp 5880 83
imp 5881 83
all 5882
imp 5883 83
ind 391
+ 58 1
= 5886 1
imp 5887 83
all 5888
imp 5889 83
imp 5890 83
imp 374 5891
imp 5892 83
spec 5882 1 565
spec 374 0 565
mp 374 565 5895
* 173 1
+ 5897 1
= 5898 1
spec 5888 1 565
* 9 1
+ 5901 1
= 5902 0
mul0 173
law 5904
add0 5897
law 5906
subst 5903 5897 1 5905 5907
mp 5899 5900 5908
intro 5909
mp 5890 5896 5910
intro 5911
mp 5893 5894 5912
intro 5913
mp 5884 5885 5914
+ 234 8
= 5916 246
imp 5917 83
all 5918
imp 5919 83
imp 5920 83
imp 5778 5921
imp 5922 83
imp 5923 83
all 5924
imp 5925 83
mp 385 565 565
intro 5927
intro 5928
mp 387 565 5929
intro 5930
dne 5931
* 226 0
+ 5933 8
= 5934 223
imp 5935 83
all 5936
imp 5937 83
imp 5938 83
imp 5794 5939
imp 5940 83
imp 5941 83
all 5942
imp 5943 83
= 9 246
imp 5945 83
s 148
+ 5947 0
= 5948 223
imp 5949 83
all 5950
imp 5951 83
+ 234 148
= 5953 246
imp 5954 83
all 5955
imp 5956 83
imp 5957 83
imp 5952 5958
imp 5959 83
spec 5942 9 565
= 149 223
imp 5962 83
all 5963
imp 5964 83
imp 838 83
s 246
+ 5967 0
= 5968 8
imp 5969 83
all 5970
imp 5971 83
imp 5966 5972
imp 1388 5973
spec 190 9 565
spec 5974 246 5975
mp 5965 5976 565
mp 5946 5977 565
mp 5952 565 5978
+ 380 9
= 5980 148
spec 5955 0 565
+ 231 148
= 5983 0
s 381
+ 231 20
s 5986
= 5987 173
refl 5985
law 5989
subst 5988 381 20 565 5990
addS 380 8
law 5992
subst 5984 5985 148 5991 5993
mp 5981 5982 5994
intro 5995
mp 5957 5979 5996
intro 5997
mp 5960 5961 5998
intro 5999
mp 5944 565 6000
intro 6001
= 209 223
imp 6003 83
all 6004
imp 6005 83
+ 234 1
= 6007 246
imp 6008 83
all 6009
imp 6010 83
imp 6011 83
imp 6006 6012
imp 6013 83
spec 5942 1 565
spec 374 101 565
mp 6006 565 6016
* 246 173
+ 6018 1
= 6019 148
spec 6009 173 565
* 223 9
+ 6022 1
= 6023 0
+ 380 246
+ 231 223
= 6026 0
+ 64 0
+ 64 148
= 6028 6029
= 0 223
= 0 148
refl 9
law 6033
subst 6032 9 246 565 6034
refl 246
law 6036
subst 6031 246 9 6035 6037
+ 58 9
refl 6039
law 6040
subst 6030 9 246 6038 6041
subst 6027 5980 148 5994 6042
mulS 246 0
law 6044
add0 6018
law 6046
subst 6024 6018 6025 6045 6047
subst 6024 6025 148 6043 6048
mp 6020 6021 6049
intro 6050
mp 6011 6017 6051
intro 6052
mp 6014 6015 6053
intro 6054
mp 5944 565 6055
intro 6056
mp 5946 6002 6057
intro 6058
dne 6059
mp 5944 565 6060
intro 6061
gen 6062
mp 384 5932 6063
intro 6064
dne 6065
intro 6066
mp 379 565 565
intro 6068
intro 6069
mp 387 565 6070
intro 6071
dne 6072
mp 379 6067 6073
mp 5926 565 6074
intro 6075
gen 6076
mp 390 565 6077
intro 6078
dne 6079
intro 6080
gen 6081
mp 5874 5915 6082
gen 6083
mp 393 5862 6084
intro 6085
gen 5716
mp 375 6086 6087
intro 6088
+ 5464 225
+ 5438 116
+ 6090 6091
= 6092 0
* 351 0
+ 6094 353
+ 1803 350
* 6096 8
+ 225 116
+ 6097 6098
= 6099 0
+ 70 353
+ 137 6098
= 6102 5102
refl 6101
law 6104
subst 6103 353 8 565 6105
+ 64 6098
= 6099 6107
refl 6095
law 6109
subst 6108 351 20 565 6110
subst 6100 6101 360 6106 6111
* 0 225
* 0 350
+ 101 116
+ 6114 6115
+ 6113 6116
= 0 6099
+ 6113 6114
+ 6119 6115
* 8 350
* 8 1803
+ 6121 6122
+ 6123 0
+ 6122 0
+ 6121 6125
= 6124 6126
* 20 1803
+ 6128 8
+ 6129 0
+ 6128 11
= 6130 6131
all 6132
spec 26 6113 565
spec 6133 6114 6134
spec 6127 6115 6135
+ 6119 353
+ 6123 6098
= 6138 6124
+ 0 225
= 515 6140
spec 18 116 565
spec 6141 101 6142
refl 6137
law 6144
subst 6139 353 6115 6143 6145
+ 0 6098
= 6099 6147
= 6097 0
+ 225 350
* 6150 0
+ 350 1803
* 6152 8
= 6153 0
+ 357 355
+ 5438 5464
= 6156 0
+ 6113 355
+ 6121 5464
+ 6121 0
= 6159 6160
* 1803 0
* 0 1803
= 6162 6163
spec 66 350 565
spec 6164 0 6165
refl 6158
law 6167
subst 6161 355 6114 6166 6168
+ 0 5464
= 6156 6170
= 355 6114
spec 66 225 565
spec 6172 0 6173
refl 6155
law 6175
subst 6171 357 6113 6174 6176
subst 6157 6158 6119 6169 6177
* 6152 0
+ 355 6162
= 6179 6180
+ 1803 8
* 6182 0
+ 6162 59
= 6183 6184
all 6185
spec 80 225 565
spec 6186 350 6187
spec 6181 0 6188
subst 6154 6155 6119 6178 6189
= 6097 64
+ 0 1803
= 4545 6192
spec 18 350 565
spec 6193 225 6194
refl 6094
law 6196
subst 6191 351 6150 6195 6197
subst 6149 6151 6119 6190 6198
subst 6148 6094 6119 6199 6110
subst 6100 6137 6120 6146 6200
subst 6100 6120 6117 6136 6201
subst 6118 6095 6117 6202 6110
+ 6114 116
+ 6113 101
+ 6204 6205
+ 6122 225
+ 6121 116
+ 6207 6208
= 6209 0
+ 6113 6115
+ 6114 6211
+ 6122 6160
= 6213 6126
* 20 4370
+ 6215 11
+ 6215 0
+ 8 6217
= 6216 6218
all 6219
spec 37 6114 565
spec 6220 6113 6221
spec 6214 6115 6222
+ 116 6205
+ 6114 6224
+ 225 6208
+ 6122 6226
= 6227 6125
= 6226 0
+ 6113 353
+ 6121 6098
= 6231 6160
refl 6230
law 6233
subst 6232 353 6115 6143 6234
+ 225 6160
+ 6121 515
= 6236 6237
+ 350 11
+ 8 4462
= 6239 6240
all 6241
spec 37 116 565
spec 6242 6113 6243
spec 6238 101 6244
subst 6229 6230 6211 6235 6245
refl 6225
law 6247
subst 6228 6224 6211 6246 6248
+ 6207 0
+ 6122 515
= 6250 6251
+ 6215 8
+ 6253 0
= 6254 6216
all 6255
spec 26 6114 565
spec 6256 116 6257
spec 6252 6205 6258
subst 6210 6225 6212 6249 6259
subst 6210 6212 6117 6223 6260
+ 6204 358
+ 6207 6091
= 6263 6250
+ 0 116
= 6091 6265
refl 358
law 6267
subst 6266 357 6113 6174 6268
refl 6262
law 6270
subst 6264 358 6205 6269 6271
+ 0 6091
= 6092 6273
= 6090 6140
refl 356
law 6276
subst 6275 355 6114 6166 6277
refl 359
law 6279
subst 6274 356 6204 6278 6280
subst 6093 6262 6206 6272 6281
subst 6093 6206 6117 6261 6282
subst 6093 6117 6095 6203 6283
subst 6093 6095 360 6112 6284
intro 6285
intro 6286
gen 6287
gen 6288
gen 6289
gen 6290
gen 6291
gen 6292
gen 6293
mp 370 6089 6294
intro 6295
+ 688 8
= 0 6297
= 6297 0
= 6297 16
refl 344
law 6301
subst 6300 343 1 2170 6302
subst 6299 5 0 5341 6303
subst 6298 344 0 6304 6302
subst 269 0 344 6305 565
intro 6306
gen 6307
gen 6308
gen 6309
mp 349 6296 6310
intro 6311
+ 0 54
spec 17 54 5071
= 0 3057
= 3057 0
s 2
s 1008
= 6318 173
refl 6317
law 6320
subst 6319 2 0 1121 6321
addS 0 1
law 6323
subst 6316 6317 173 6322 6324
refl 6313
law 6326
subst 6315 6313 173 6325 6327
subst 832 6313 209 6314 6328
gen 6329
mp 342 6312 6330
intro 6331
= 353 0
= 4715 28
refl 4631
law 6335
subst 6334 20 0 565 6336
+ 0 101
= 353 6338
refl 333
law 6340
subst 6339 101 8 565 6341
subst 6333 4631 11 6337 6342
intro 6343
intro 6344
gen 6345
gen 6346
gen 6347
gen 6348
mp 340 6332 6349
intro 6350
imp 184 83
spec 221 0 565
spec 220 8 6353
mp 6352 6354 565
mp 166 565 6355
intro 6356
dne 6357
intro 6358
gen 6359
gen 6360
mp 332 6351 6361
intro 6362
imp 4068 295
imp 6364 83
= 101 20
imp 6366 83
imp 93 6367
+ 262 101
= 6369 225
imp 6370 83
imp 558 6371
imp 6372 83
+ 5169 116
= 6374 350
imp 6375 83
imp 1799 6376
imp 6377 83
imp 2004 83
imp 40 6379
imp 6380 83
imp 5419 6381
imp 6378 6382
= 574 1803
imp 6384 83
all 6385
imp 6386 83
* 350 101
+ 6388 225
= 6389 1803
imp 6390 83
imp 6387 6391
imp 6392 83
imp 579 83
imp 268 6394
imp 6395 83
imp 5443 6396
imp 6393 6397
all 6398
* 1803 116
+ 6400 20
= 6401 4370
imp 6402 83
imp 5453 6403
imp 6404 83
imp 5469 5421
imp 6405 6406
all 6407
all 6408
spec 5502 8 5519
spec 6409 101 6410
spec 6399 0 6411
spec 6383 20 6412
mp 6373 6413 565
mp 5386 6414 565
mp 6366 565 565
intro 6416
intro 6417
mp 6368 6415 6418
intro 6419
dne 6420
intro 6421
mp 5386 6422 5536
mp 6366 565 6423
intro 6424
gen 6425
mp 5380 565 6426
intro 6427
dne 6428
intro 6429
mp 5381 6430 5550
intro 6431
mp 4991 6432 5558
intro 6433
= 1 101
imp 6435 83
= 5 116
imp 6437 83
all 6438
imp 6439 83
spec 5313 101 5314
spec 91 101 565
mp 6440 6441 6442
subst 171 1 101 565 1722
mp 4334 565 6444
intro 6445
mp 6436 6443 6446
mp 4987 5571 6447
mp 5384 6434 6448
intro 6449
mp 4068 565 565
mp 294 6451 565
intro 6452
mp 6365 6450 6453
mp 40 565 6454
intro 6455
gen 6456
mp 296 565 6457
intro 6458
dne 6459
intro 6460
mp 297 565 565
intro 6462
intro 6463
mp 299 565 6464
intro 6465
dne 6466
mp 297 6461 6467
intro 6468
mp 291 565 565
intro 6470
intro 6471
mp 299 565 6472
intro 6473
dne 6474
mp 291 6469 6475
intro 6476
mp 301 565 565
intro 6478
intro 6479
mp 303 565 6480
intro 6481
dne 6482
mp 287 6483 5320
mp 300 6477 6484
mp 93 565 6485
intro 6486
subst 5078 0 101 5340 5087
mp 283 565 565
intro 6489
intro 6490
mp 303 565 6491
intro 6492
dne 6493
mp 281 6494 565
subst 269 101 0 6488 6495
mp 93 565 6496
intro 6497
mp 5272 6487 6498
intro 6499
dne 6500
intro 6501
intro 6502
gen 6503
gen 6504
gen 6505
gen 6506
mp 328 6363 6507
intro 6508
= 225 173
imp 6510 83
all 6511
spec 214 116 565
= 209 246
imp 6514 83
all 6515
imp 6516 83
= 224 8
imp 6518 83
all 6519
imp 6520 83
imp 6521 213
imp 6006 6522
spec 3077 148 3079
spec 6523 116 6524
spec 5713 20 5714
mp 5310 6526 5089
mp 6517 6525 6527
intro 5534
intro 6529
mp 256 565 6530
intro 6531
dne 6532
mp 251 6528 6533
mp 511 6513 6534
imp 268 83
imp 572 6536
imp 6537 83
= 224 9
imp 6539 83
all 6540
imp 6541 83
* 173 116
+ 6543 101
= 6544 350
imp 6545 83
imp 6542 6546
imp 6547 83
* 173 20
+ 6549 8
= 6550 350
imp 6551 83
imp 153 6552
imp 6553 83
= 102 225
imp 6555 83
all 6556
imp 6557 83
= 4462 8
imp 6559 83
all 6560
imp 6561 83
imp 4538 579
imp 6562 6563
spec 194 116 565
spec 6564 20 6565
= 247 148
imp 6567 83
all 6568
imp 6569 83
* 9 101
+ 6571 20
= 6572 1803
+ 58 116
= 6574 1803
imp 6575 5065
imp 6573 6576
imp 6570 6577
= 224 246
imp 6579 83
all 6580
imp 6581 83
* 148 8
+ 6583 101
= 6584 4370
+ 5762 225
= 6586 4370
imp 6587 184
imp 6585 6588
imp 6582 6589
all 6590
= 567 223
imp 6592 83
all 6593
imp 6594 83
+ 5779 116
= 6596 5477
+ 380 20
= 6598 5477
imp 6599 184
imp 6597 6600
imp 6595 6601
all 6602
all 6603
= 232 5503
= 235 5503
imp 6606 184
imp 6605 6607
imp 230 6608
all 6609
all 6610
all 6611
v n11
= 232 6613
= 235 6613
imp 6615 184
imp 6614 6616
imp 230 6617
all 6618
all 6619
all 6620
all 6621
spec 244 350 565
spec 6622 0 6623
spec 6612 8 6624
spec 6604 101 6625
spec 6591 20 6626
spec 6578 116 6627
mp 153 6628 565
mp 6551 6629 565
mp 6545 6630 565
mp 2966 6566 6631
= 567 148
imp 6633 83
all 6634
imp 6635 83
* 9 225
+ 6637 116
= 6638 1803
+ 58 20
= 6640 1803
imp 6641 4538
imp 6639 6642
imp 6636 6643
= 574 246
imp 6645 83
all 6646
imp 6647 83
+ 6583 225
= 6649 4370
+ 5762 101
= 6651 4370
imp 6652 184
imp 6650 6653
imp 6648 6654
all 6655
s 1803
+ 6657 0
= 6658 223
imp 6659 83
all 6660
imp 6661 83
+ 5779 350
= 6663 5477
imp 6664 6600
imp 6662 6665
all 6666
all 6667
spec 6612 101 6624
spec 6668 8 6669
spec 6656 116 6670
spec 6644 20 6671
mp 6542 6672 565
mp 6545 6673 565
mp 6551 6674 565
mp 6558 6632 6675
mp 572 565 6676
+ 6543 8
= 6544 6678
= 6265 45
imp 6680 572
= 6140 16
imp 6682 3983
all 6683
spec 49 101 565
spec 6684 8 6685
spec 6681 6543 6686
= 6638 0
= 1803 0
= 6572 6640
refl 116
law 6691
subst 5182 116 20 6676 6692
refl 6550
law 6694
subst 6690 20 116 6693 6695
= 0 6572
subst 6697 6550 350 565 6695
subst 6689 6550 6678 6696 6698
subst 6688 350 6678 6699 565
mp 6679 6687 6700
mp 268 6677 6701
intro 6702
intro 6703
mp 6551 565 565
intro 6705
intro 6706
mp 6553 565 6707
intro 6708
dne 6709
mp 6551 6704 6710
intro 6711
mp 153 565 565
intro 6713
intro 6714
mp 6553 565 6715
intro 6716
dne 6717
mp 153 6712 6718
intro 6719
+ 5239 20
= 6721 1803
imp 6722 83
imp 1388 6723
imp 6724 83
subst 6725 225 173 565 565
mp 6554 6720 6726
intro 6727
mp 6545 565 565
intro 6729
intro 6730
mp 6547 565 6731
intro 6732
dne 6733
mp 6545 6728 6734
intro 6735
mp 6542 565 565
intro 6737
intro 6738
mp 6547 565 6739
intro 6740
dne 6741
mp 6542 6736 6742
intro 6743
= 567 8
imp 6745 83
all 6746
imp 6747 83
+ 6113 116
= 6749 1803
imp 6750 83
imp 6748 6751
imp 6752 83
subst 6753 225 173 565 565
mp 6548 6744 6754
mp 6538 565 6755
intro 6756
gen 6757
mp 6512 6535 6758
intro 6759
dne 6760
intro 6761
intro 6762
gen 6763
gen 6764
gen 6765
gen 6766
gen 6767
gen 6768
mp 280 6509 6769
intro 6770
* 226 20
+ 6772 116
s 6773
+ 6774 0
= 6775 6773
imp 6776 83
all 6777
imp 6778 83
spec 161 232 565
* 226 8
+ 6781 101
+ 6782 0
= 6783 6773
imp 6784 83
all 6785
imp 6786 83
= 6775 6782
imp 6788 83
all 6789
imp 6790 83
* 573 101
+ 6792 225
s 6793
+ 6794 0
* 573 20
+ 6796 116
= 6795 6797
imp 6798 83
all 6799
imp 6800 83
+ 6797 0
= 6802 8
imp 6803 83
all 6804
imp 6805 83
= 6795 8
imp 6807 83
all 6808
imp 6809 83
imp 6806 6810
imp 6801 6811
* 6657 116
+ 6813 350
s 6814
+ 6815 0
= 6816 20
imp 6817 83
all 6818
imp 6819 83
= 6816 8
imp 6821 83
all 6822
imp 6823 83
imp 97 6824
imp 6820 6825
all 6826
s 232
spec 114 6828 565
spec 6827 235 6829
spec 6812 232 6830
+ 6772 226
+ 6832 0
= 6833 6782
imp 6834 83
all 6835
imp 6836 83
= 6775 6832
imp 6838 83
all 6839
imp 6840 83
+ 6792 573
= 6795 6842
imp 6843 83
all 6844
imp 6845 83
+ 6842 0
= 6847 8
imp 6848 83
all 6849
imp 6850 83
imp 6851 6810
imp 6846 6852
spec 6827 6026 6829
spec 6853 235 6854
+ 6772 223
+ 6856 0
= 6857 6832
imp 6858 83
all 6859
imp 6860 83
= 6775 6856
imp 6862 83
all 6863
imp 6864 83
+ 6792 226
= 6795 6866
imp 6867 83
all 6868
imp 6869 83
+ 6866 0
= 6871 8
imp 6872 83
all 6873
imp 6874 83
imp 6875 6810
imp 6870 6876
+ 231 246
spec 6827 6878 6829
spec 6877 6026 6879
= 6828 6878
= 6774 0
imp 6882 6810
spec 99 6828 565
spec 6883 6878 6884
= 0 6856
addS 231 101
law 6887
refl 6878
law 6889
subst 6886 6878 6828 6888 6890
mp 6881 6885 6891
mp 6865 6880 6892
+ 6772 0
= 6894 6772
imp 6895 83
all 6896
imp 6897 83
+ 6792 0
= 6899 6792
imp 6900 83
all 6901
imp 6902 83
+ 6792 8
= 6871 6904
imp 6905 83
all 6906
imp 6907 83
imp 6748 6908
imp 6903 6909
+ 6813 0
= 6911 6813
imp 6912 83
all 6913
imp 6914 83
+ 6813 20
+ 6916 0
+ 6813 8
= 6917 6918
imp 6919 83
all 6920
imp 6921 83
imp 97 6922
imp 6915 6923
all 6924
s 4370
* 6926 225
+ 6927 0
= 6928 101
imp 6929 83
all 6930
imp 6931 83
+ 6927 20
+ 6933 0
= 6934 124
imp 6935 83
all 6936
imp 6937 83
imp 97 6938
imp 6932 6939
all 6940
all 6941
spec 133 231 565
spec 6942 231 6943
spec 6925 246 6944
spec 6910 223 6945
spec 86 231 565
mp 6898 6946 6947
mp 230 6948 565
mp 6861 6893 6949
mp 6841 6855 6950
+ 6781 0
= 6952 6782
imp 6953 83
all 6954
imp 6955 83
= 6833 6781
imp 6957 83
all 6958
imp 6959 83
= 6847 6796
imp 6961 83
all 6962
imp 6963 83
+ 6796 0
= 6965 8
imp 6966 83
all 6967
imp 6968 83
imp 6969 6851
imp 6964 6970
+ 6813 6657
+ 6972 0
= 6973 20
imp 6974 83
all 6975
imp 6976 83
= 6973 8
imp 6978 83
all 6979
imp 6980 83
imp 97 6981
imp 6977 6982
all 6983
spec 114 6026 565
spec 6984 234 6985
spec 6971 235 6986
* 226 148
+ 6988 0
= 6989 6781
imp 6990 83
all 6991
imp 6992 83
= 6833 6988
imp 6994 83
all 6995
imp 6996 83
* 573 246
= 6847 6998
imp 6999 83
all 7000
imp 7001 83
+ 6998 0
= 7003 8
imp 7004 83
all 7005
imp 7006 83
imp 7007 6851
imp 7002 7008
spec 6984 6022 6985
spec 7009 234 7010
= 6026 6022
= 6832 0
imp 7013 6851
spec 99 6026 565
spec 7014 6022 7015
= 0 6988
mulS 223 8
law 7018
refl 6022
law 7020
subst 7017 6022 6026 7019 7021
mp 7012 7016 7022
mp 6997 7011 7023
= 567 226
imp 7025 83
all 7026
imp 7027 83
= 574 573
imp 7029 83
all 7030
imp 7031 83
* 573 8
= 7003 7033
imp 7034 83
all 7035
imp 7036 83
imp 1388 7037
imp 7032 7038
= 6658 6657
imp 7040 83
all 7041
imp 7042 83
* 6657 20
+ 7044 0
* 6657 8
= 7045 7046
imp 7047 83
all 7048
imp 7049 83
imp 97 7050
imp 7043 7051
all 7052
+ 6926 0
= 7054 101
imp 7055 83
all 7056
imp 7057 83
* 6926 20
+ 7059 0
= 7060 137
imp 7061 83
all 7062
imp 7063 83
imp 97 7064
imp 7058 7065
all 7066
all 7067
spec 146 223 565
spec 7068 223 7069
spec 7053 9 7070
spec 7039 0 7071
spec 86 223 565
mp 7028 7072 7073
mp 166 7074 565
mp 6993 7024 7075
mp 6960 6987 7076
= 235 235
spec 6954 20 565
refl 235
law 7080
mp 7078 7079 7081
intro 7082
mp 6956 7077 7083
mp 6837 6951 7084
mp 6791 6831 7085
= 235 232
= 6782 0
imp 7088 6806
spec 99 235 565
spec 7089 232 7090
= 0 6773
refl 232
law 7093
subst 7092 232 225 565 7094
subst 7088 225 232 7095 565
mp 7087 7091 7096
mp 6787 7086 7097
mp 6779 6780 7098
intro 7099
mp 166 7100 6355
intro 7101
dne 7102
intro 7103
intro 7104
intro 7105
gen 7106
gen 7107
gen 7108
gen 7109
gen 7110
gen 7111
mp 245 6771 7112
intro 7113
imp 5078 83
spec 190 0 565
spec 189 8 7116
imp 110 83
imp 7118 475
spec 186 8 565
spec 7119 0 7120
mp 180 7121 565
mp 184 7117 7122
imp 269 110
spec 99 8 565
spec 7124 0 7125
subst 5078 0 8 565 5087
mp 93 7126 7127
mp 97 565 7128
intro 7129
mp 7115 7123 7130
intro 7131
gen 7132
gen 7133
mp 222 7114 7134
intro 7135
spec 178 0 565
mp 172 7137 5688
intro 7138
gen 7139
mp 215 7136 7140
intro 7141
mp 199 5061 565
intro 7143
intro 7144
gen 7145
gen 7146
gen 7147
mp 208 7142 7148
intro 7149
= 149 20
imp 7151 83
all 7152
imp 7153 83
spec 161 8 565
= 247 20
imp 7156 83
all 7157
imp 7158 83
imp 97 1388
imp 7159 7160
= 224 20
imp 7162 83
all 7163
imp 7164 83
imp 97 6521
imp 7165 7166
all 7167
spec 114 9 565
spec 7168 0 7169
spec 7161 8 7170
imp 270 1388
imp 110 7172
spec 190 8 565
spec 7173 0 7174
mp 97 7175 565
mp 167 7176 565
mp 166 7171 7177
mp 184 7178 565
mp 7154 7155 7179
intro 7180
dne 7181
intro 7182
intro 7183
gen 7184
gen 7185
mp 195 7150 7186
intro 7187
mp 172 7137 565
spec 4270 0 565
+ 223 8
= 7191 0
= 0 122
refl 124
law 7194
subst 7193 124 20 565 7195
subst 305 20 124 7196 5727
= 7191 117
+ 54 6338
+ 101 173
+ 116 9
= 0 7201
= 7201 0
+ 101 209
+ 116 512
= 7205 0
+ 54 102
+ 54 4069
= 7208 209
= 117 6265
spec 18 101 565
spec 7210 0 7211
refl 7207
law 7213
subst 7209 102 6338 7212 7214
+ 116 209
+ 54 117
= 7216 7217
+ 225 11
+ 8 515
= 7219 7220
all 7221
spec 37 101 565
spec 7222 54 7223
spec 7218 0 7224
subst 7206 7207 7199 7215 7225
= 7201 117
refl 7200
law 7228
subst 7227 173 209 6329 7229
subst 7203 7204 7199 7226 7230
subst 7202 7200 7199 7231 7229
+ 614 0
+ 633 8
= 7234 0
+ 633 0
= 7236 7217
+ 54 11
= 2947 7238
all 7239
spec 26 54 565
spec 7240 101 7241
spec 7237 0 7242
subst 7235 7207 7199 7215 7243
= 7191 16
= 223 0
spec 7210 54 7211
= 0 4154
= 4154 0
+ 101 1
s 7250
+ 116 1
s 7252
= 7253 173
add0 101
law 7255
refl 7251
law 7257
subst 7254 7250 101 7256 7258
addS 101 1
law 7260
subst 7249 7251 246 7259 7261
refl 3044
law 7263
subst 7248 3044 246 7262 7264
subst 7246 3044 614 7247 7265
refl 247
law 7267
subst 7245 246 614 7266 7268
subst 7192 7233 7199 7244 7269
subst 7192 7199 7200 7232 7270
subst 7198 173 8 5757 7271
subst 7192 124 20 7197 7272
mp 7156 7190 7273
intro 7274
mp 4272 565 7275
intro 7276
gen 7277
mp 176 7189 7278
intro 7279
dne 7280
mp 7159 565 7281
intro 7282
= 101 102
= 0 7250
refl 2358
law 7286
subst 7285 2358 20 2360 7287
subst 7284 1 0 5686 7288
subst 962 28 8 565 7289
mp 40 565 7290
intro 7291
dne 7292
mp 7159 565 7293
intro 7294
mp 172 7283 7295
intro 7296
dne 7297
mp 7159 565 7298
intro 7299
gen 7300
mp 96 565 7301
intro 7302
dne 7303
intro 7304
intro 7305
gen 7306
gen 7307
mp 191 7188 7308
intro 7309
= 11 148
imp 7311 83
all 7312
imp 7313 83
imp 329 7314
all 7315
imp 186 7316
all 7317
imp 91 83
imp 7319 553
all 7320
ind 186
mp 91 565 5621
intro 7323
dne 7324
intro 7325
gen 7326
mp 7321 7322 7327
= 28 246
imp 7329 83
all 7330
imp 7331 83
= 11 223
imp 7333 83
all 7334
imp 7335 83
spec 155 0 565
spec 154 20 7337
spec 5066 0 565
imp 1819 6542
spec 155 20 565
spec 7340 0 7341
mp 110 7342 565
subst 6521 173 8 5757 7343
mp 7159 565 7344
intro 7345
mp 7118 7339 7346
mp 475 7338 7347
subst 7336 173 8 5757 7348
mp 7332 565 7349
intro 7350
gen 7351
mp 176 7189 7352
intro 7353
dne 7354
mp 7314 565 7355
intro 7356
= 11 246
imp 7358 83
all 7359
imp 7360 83
spec 91 9 565
subst 7361 1 0 5686 7362
mp 7314 565 7363
intro 7364
mp 172 7357 7365
intro 7366
dne 7367
intro 7368
gen 7369
intro 7370
gen 7371
mp 7318 7328 7372
mp 187 7310 7373
intro 7374
= 173 1
imp 7376 83
= 9 173
imp 7378 83
all 7379
imp 7380 83
imp 7377 7381
imp 178 7382
all 7383
imp 1716 83
= 1 173
imp 7386 83
all 7387
imp 7388 83
imp 7385 7389
ind 178
mp 1716 565 1722
intro 7392
dne 7393
intro 7394
mp 7390 7391 7395
= 173 173
spec 7379 0 565
refl 173
law 7399
mp 7397 7398 7400
intro 7401
intro 7402
intro 7403
gen 7404
mp 7384 7396 7405
mp 179 7375 7406
intro 7407
mp 166 7171 565
spec 99 0 565
spec 98 8 7410
subst 459 8 0 565 5756
mp 5078 7411 7412
mp 184 7409 7413
mp 7154 7155 7414
intro 7415
intro 7416
gen 7417
gen 7418
mp 170 7408 7419
intro 7420
nz 0
law 7422
+ 8 173
= 7424 1008
= 1443 2
= 9 1
imp 7426 7427
+ 0 148
= 7429 16
imp 7430 4205
all 7431
spec 49 173 565
spec 7432 1 7433
spec 7428 8 7434
+ 20 9
= 7436 0
+ 148 8
= 7438 0
= 0 2358
refl 1008
law 7441
subst 7440 1008 8 1010 7442
subst 7439 8 1008 7443 565
= 0 7438
+ 596 8
= 7446 0
+ 54 21
= 7448 209
spec 5248 0 5249
refl 7238
law 7451
subst 7449 11 16 7450 7452
+ 54 28
= 2952 7454
spec 7240 8 7241
spec 7455 0 7456
subst 7447 7238 4628 7453 7457
= 7438 16
spec 5248 54 5249
s 2358
= 7461 173
refl 6318
law 7463
subst 7462 1008 8 1010 7464
addS 8 1
law 7466
subst 3090 6318 9 7465 7467
subst 3281 3057 9 7468 3283
subst 838 3057 512 7460 7469
refl 10
law 7471
subst 7459 9 512 7470 7472
subst 7439 2947 4628 7458 7473
subst 7445 10 4628 7474 7472
= 3323 7454
+ 101 11
+ 8 102
= 7477 7478
all 7479
spec 37 8 565
spec 7480 54 7481
spec 7476 0 7482
subst 2021 7238 4628 7453 7483
= 7436 28
refl 7424
law 7486
subst 7485 173 209 6329 7487
subst 7437 1881 4628 7484 7488
subst 7437 4628 10 7475 7489
subst 7437 10 1008 7444 7490
mp 7425 7435 7491
mp 7376 7423 7492
mp 83 565 7493
intro 7494
gen 7495
mp 159 565 7496
intro 7497
dne 7498
intro 7499
gen 7500
mp 162 7421 7501
intro 7502
spec 6568 0 565
+ 246 8
= 7505 173
= 0 124
refl 28
law 7508
subst 7507 28 8 565 7509
subst 459 8 28 7510 5756
= 7505 0
+ 54 45
s 28
s 124
= 0 7515
= 7515 0
+ 45 54
+ 1824 54
= 7519 0
+ 0 596
= 1881 7238
spec 37 0 565
spec 36 54 7523
spec 7522 20 7524
+ 0 3026
+ 8 3044
= 7527 11
= 102 6338
spec 18 20 565
spec 7529 54 7530
refl 7526
law 7532
subst 7528 3026 596 7531 7533
+ 1824 0
= 7535 7478
spec 26 0 565
spec 25 20 7537
spec 7536 54 7538
subst 7520 7526 7521 7534 7539
subst 7520 7521 7513 7525 7540
s 45
= 0 7519
+ 45 1
s 7544
+ 1824 1
s 7546
= 7547 173
add0 45
law 7549
refl 7545
law 7551
subst 7548 7544 45 7550 7552
addS 45 1
law 7554
subst 7520 7545 7542 7553 7555
refl 7518
law 7557
subst 7543 7518 7542 7556 7558
= 7515 173
spec 7529 0 7530
refl 7514
law 7562
subst 7560 28 45 7561 7563
subst 7517 7542 7518 7559 7564
subst 7517 7518 7513 7541 7565
subst 7516 7514 7513 7566 7563
+ 614 8
= 7568 0
+ 54 124
= 7570 209
refl 7454
law 7572
subst 7571 28 45 7561 7573
= 7233 7207
spec 7240 20 7241
spec 7575 0 7576
subst 7569 7454 7513 7574 7577
= 7505 16
= 0 3044
= 7251 173
refl 7461
law 7582
subst 7581 2358 20 2360 7583
addS 20 1
law 7585
subst 3094 7461 148 7584 7586
refl 3026
law 7588
subst 7580 3026 148 7587 7589
subst 1533 3026 596 7531 7590
refl 149
law 7592
subst 7579 148 596 7591 7593
subst 7512 2952 7513 7578 7594
subst 7512 7513 7514 7567 7595
subst 7506 28 8 7511 7596
mp 150 7504 7597
intro 7598
mp 6570 565 7599
intro 7600
gen 7601
mp 96 565 7602
intro 7603
dne 7604
intro 7605
gen 7606
gen 7607
mp 156 7503 7608
intro 7609
* 225 101
+ 7611 0
= 7612 135
imp 7613 83
all 7614
imp 7615 83
* 350 116
+ 7617 0
= 7618 7611
imp 7619 83
all 7620
imp 7621 83
* 8 101
+ 7623 4992
+ 7611 7624
= 7625 135
spec 7620 7624 565
* 20 116
+ 7628 64
+ 7617 7629
= 7630 5239
+ 350 20
= 0 7632
refl 4076
law 7634
subst 7633 4076 116 565 7635
subst 5182 116 4076 7636 6692
* 7632 8
+ 7628 7638
+ 7617 7639
* 7632 0
= 7640 7641
= 0 4069
refl 102
law 7644
subst 7643 102 20 565 7645
subst 305 20 102 7646 5727
= 7640 0
* 101 225
+ 7623 7649
+ 6113 7650
+ 64 7651
* 4076 102
* 7632 4069
= 0 7654
= 7654 0
+ 8 225
* 7657 6338
+ 20 350
+ 8 116
* 7659 7660
= 7661 0
+ 64 7623
+ 6113 7649
+ 7663 7664
* 8 20
+ 7666 7628
* 116 350
+ 6121 7668
+ 7667 7669
= 7670 0
+ 7623 7664
+ 64 7672
+ 7628 7669
+ 7666 7674
+ 7666 0
= 7675 7676
+ 7628 6160
+ 7628 0
+ 6121 7679
= 7678 7680
+ 7649 11
+ 7649 0
+ 8 7683
= 7682 7684
all 7685
spec 37 7623 565
spec 7686 6113 7687
spec 7681 7649 7688
refl 7673
law 7690
subst 7677 7672 7651 7689 7691
+ 7667 0
+ 7666 7679
= 7693 7694
* 20 101
+ 7696 8
+ 7697 0
+ 7696 11
= 7698 7699
all 7700
spec 26 64 565
spec 7701 7623 7702
spec 7695 7664 7703
subst 7671 7673 7652 7692 7704
* 8 6338
* 225 6338
+ 7706 7707
* 20 7660
* 350 7660
+ 7709 7710
= 7711 0
+ 7663 7707
+ 7667 7710
= 7714 7693
= 7710 0
+ 357 7611
+ 5438 7617
= 7718 0
+ 6113 7611
+ 6121 7617
= 7721 6160
spec 6172 101 6173
refl 7720
law 7724
subst 7722 7611 7649 7723 7725
+ 0 7617
= 7718 7727
refl 7717
law 7729
subst 7728 357 6113 6174 7730
subst 7719 7720 7664 7726 7731
* 350 11
+ 5438 355
= 7733 7734
* 1803 11
+ 5464 6162
= 7736 7737
all 7738
spec 74 225 565
spec 7739 0 7740
spec 7735 101 7741
subst 7716 7717 7664 7732 7742
refl 7713
law 7744
subst 7715 7707 7664 7743 7745
+ 0 7710
= 7711 7747
= 7709 0
+ 59 7623
+ 69 7628
+ 0 7628
= 7751 7752
= 70 5234
spec 66 8 565
spec 7754 0 7755
refl 7750
law 7757
subst 7753 59 64 7756 7758
* 101 11
+ 137 292
= 7760 7761
all 7762
spec 74 8 565
spec 7763 0 7764
spec 72 101 7765
subst 7749 7750 7663 7759 7766
refl 7708
law 7768
subst 7748 7706 7663 7767 7769
subst 7712 7713 7665 7746 7770
* 7659 0
+ 70 355
= 7772 7773
* 124 0
+ 292 59
= 7775 7776
all 7777
spec 80 8 565
spec 7778 225 7779
spec 7774 6338 7780
subst 7662 7708 7665 7771 7781
subst 7662 7665 7652 7705 7782
* 7657 102
* 7659 4069
= 7785 7772
refl 7784
law 7787
subst 7786 102 6338 7212 7788
* 0 4069
= 7654 7790
spec 4464 8 4465
refl 7653
law 7793
subst 7791 4076 7657 7792 7794
subst 7656 7784 7658 7789 7795
subst 7656 7658 7652 7783 7796
subst 7655 7653 7652 7797 7794
+ 6113 7623
+ 64 7799
+ 7649 7800
+ 6121 7628
+ 7666 7802
+ 7668 7803
= 7804 0
+ 7649 7799
+ 64 7806
+ 7668 7802
+ 7666 7808
= 7809 7676
= 7808 0
+ 7649 7623
+ 6113 7812
+ 7668 7628
+ 6121 7814
= 7815 6160
+ 7668 0
+ 0 7668
= 7817 7818
spec 18 7649 565
spec 7819 7623 7820
refl 7813
law 7822
subst 7816 7812 7650 7821 7823
+ 7668 6160
+ 6121 7817
= 7825 7826
* 225 1803
+ 7828 11
+ 7828 0
+ 8 7830
= 7829 7831
all 7832
spec 37 7649 565
spec 7833 6113 7834
spec 7827 7623 7835
subst 7811 7813 7651 7824 7836
refl 7807
law 7838
subst 7810 7806 7651 7837 7839
+ 7668 7676
+ 7666 7817
= 7841 7842
spec 7833 64 7834
spec 7843 7799 7844
subst 7805 7807 7652 7840 7845
* 4076 0
+ 7623 7847
+ 7649 7848
+ 7668 7639
= 7850 7817
= 7639 0
+ 64 6113
+ 7623 7853
+ 7666 6121
+ 7628 7855
= 7856 0
+ 7623 6113
+ 64 7858
+ 7628 6121
+ 7666 7860
= 7861 7676
= 7679 7752
spec 18 7623 565
spec 7863 6113 7864
refl 7859
law 7866
subst 7862 7858 7799 7865 7867
+ 7628 7676
= 7869 7694
spec 7686 64 7687
spec 7870 6113 7871
subst 7857 7859 7800 7868 7872
= 7639 7679
= 7638 0
* 7657 0
* 7659 8
= 7877 0
+ 59 357
+ 69 5438
= 7880 0
+ 64 357
+ 7666 5438
= 7883 7676
refl 7882
law 7885
subst 7884 357 6113 6174 7886
+ 0 5438
= 7880 7888
refl 7879
law 7890
subst 7889 59 64 7756 7891
subst 7881 7882 7853 7887 7892
spec 7774 0 7780
subst 7878 7879 7853 7893 7894
= 7638 64
refl 7847
law 7897
subst 7896 4076 7657 7792 7898
subst 7875 7876 7853 7895 7899
refl 7848
law 7901
subst 7874 7847 7853 7900 7902
subst 7852 7854 7800 7873 7903
refl 7849
law 7905
subst 7851 7848 7800 7904 7906
+ 0 7639
= 7640 7908
+ 7611 7848
refl 7910
law 7911
subst 7909 7611 7649 7723 7912
subst 7648 7849 7801 7907 7913
subst 7648 7801 7652 7846 7914
subst 7648 7652 7653 7798 7915
subst 7642 102 20 7647 7916
subst 7631 4076 116 7637 7917
mp 7626 7627 7918
intro 7919
mp 7622 565 7920
intro 7921
gen 7922
mp 105 565 7923
intro 7924
dne 7925
mp 7616 565 7926
intro 7927
gen 7928
mp 120 565 7929
intro 7930
dne 7931
intro 7932
intro 7933
gen 7934
gen 7935
gen 7936
gen 7937
mp 147 7610 7938
intro 7939
+ 225 101
+ 7941 0
= 7942 122
imp 7943 83
all 7944
imp 7945 83
+ 350 116
+ 7947 0
= 7948 7941
imp 7949 83
all 7950
imp 7951 83
+ 7941 11
= 7953 122
spec 7950 11 565
+ 7947 21
= 7956 6338
+ 7632 0
= 7956 7958
= 7956 0
+ 8 1866
+ 0 7961
+ 4076 102
+ 7632 4069
= 0 7964
= 7964 0
+ 7657 6338
+ 7659 7660
= 7968 0
+ 0 1866
+ 8 7970
spec 7480 0 7481
spec 35 1866 7972
+ 225 6338
+ 8 7974
+ 350 7660
+ 20 7976
= 7977 28
= 7976 0
+ 0 7941
+ 8 7947
= 7981 11
spec 4464 101 4465
refl 7980
law 7984
subst 7982 7941 1866 7983 7985
+ 1803 11
+ 8 4545
= 7987 7988
all 7989
spec 37 225 565
spec 7990 0 7991
spec 6241 101 7992
subst 7979 7980 7970 7986 7993
refl 7975
law 7995
subst 7978 7974 7970 7994 7996
+ 7659 0
+ 20 4462
= 7998 7999
+ 124 0
= 8001 7477
all 8002
spec 26 8 565
spec 8003 225 8004
spec 8000 6338 8005
subst 7969 7975 7971 7997 8006
subst 7969 7971 7962 7973 8007
+ 7657 102
+ 7659 4069
= 8010 7998
refl 8009
law 8012
subst 8011 102 6338 7212 8013
+ 0 4069
= 7964 8015
refl 7963
law 8017
subst 8016 4076 7657 7792 8018
subst 7966 8009 7967 8014 8019
subst 7966 7967 7962 8008 8020
subst 7965 7963 7962 8021 8018
+ 1866 16
+ 116 350
+ 8024 4631
= 8025 0
+ 0 7657
+ 101 8027
+ 8 7659
+ 116 8029
= 8030 0
+ 101 7657
+ 0 8032
+ 116 7659
+ 8 8034
= 8035 11
+ 116 28
+ 20 117
= 8037 8038
spec 7222 8 7223
spec 8039 225 8040
refl 8033
law 8042
subst 8036 8032 7961 8041 8043
+ 116 11
+ 8 117
= 8045 8046
spec 7222 0 7223
spec 8047 7657 8048
subst 8031 8033 7962 8044 8049
+ 225 16
+ 101 8051
+ 350 4631
+ 116 8053
= 8054 117
= 8053 0
+ 0 4076
+ 8 7632
= 8058 11
refl 8057
law 8060
subst 8059 4076 7657 7792 8061
spec 6241 8 7992
subst 8056 8057 8027 8062 8063
refl 8052
law 8065
subst 8055 8051 8027 8064 8066
+ 8024 0
+ 116 4462
= 8068 8069
+ 4076 0
= 8071 7219
all 8072
spec 26 101 565
spec 8073 225 8074
spec 8070 16 8075
subst 8026 8052 8028 8067 8076
subst 8026 8028 7962 8050 8077
+ 1866 11
+ 8024 21
= 8080 8068
refl 8079
law 8082
subst 8081 11 16 7450 8083
+ 0 21
= 7956 8085
refl 7953
law 8087
subst 8086 7941 1866 7983 8088
subst 7960 8079 8023 8084 8089
subst 7960 8023 7962 8078 8090
subst 7960 7962 7963 8022 8091
subst 7959 102 20 7647 8092
subst 7957 4076 116 7637 8093
mp 7954 7955 8094
intro 8095
mp 7952 565 8096
intro 8097
gen 8098
mp 105 565 8099
intro 8100
dne 8101
mp 7946 565 8102
intro 8103
gen 8104
mp 120 565 8105
intro 8106
dne 8107
intro 8108
intro 8109
gen 8110
gen 8111
gen 8112
gen 8113
mp 134 7940 8114
intro 8115
= 8045 20
spec 2964 11 565
+ 225 21
= 8119 0
= 8119 16
= 0 2967
refl 4069
law 8123
subst 8122 4069 101 565 8124
refl 101
law 8126
subst 5152 101 4069 8125 8127
+ 0 7660
+ 4069 0
+ 2967 8
= 0 8131
= 8131 0
+ 7660 0
+ 20 225
+ 8135 8
= 8136 0
+ 8 6265
spec 35 116 7972
+ 20 4076
= 8140 28
spec 6141 0 6142
refl 8046
law 8143
subst 8141 117 6265 8142 8144
+ 8135 0
+ 20 515
= 8146 8147
spec 8003 116 8004
spec 8148 0 8149
subst 8137 8046 8138 8145 8150
subst 8137 8138 8129 8139 8151
= 8131 16
spec 6141 8 6142
refl 8130
law 8155
subst 8153 4069 7660 8154 8156
subst 8133 8134 8129 8152 8157
subst 8132 8130 8129 8158 8156
+ 116 16
+ 225 4631
= 8161 0
+ 8 2967
= 8163 11
refl 8015
law 8165
subst 8164 4069 7660 8154 8166
spec 6242 0 6243
spec 7221 8 8168
subst 8162 8015 8129 8167 8169
= 8119 515
refl 8045
law 8172
subst 8171 11 16 7450 8173
subst 8120 8160 8129 8170 8174
subst 8120 8129 8130 8159 8175
subst 8121 4069 101 8128 8176
subst 8120 102 20 7647 8177
mp 8117 8118 8178
intro 8179
mp 2966 565 8180
intro 8181
gen 8182
mp 105 565 8183
intro 8184
dne 8185
mp 562 565 8186
intro 8187
gen 8188
mp 105 565 8189
intro 8190
dne 8191
intro 8192
intro 8193
gen 8194
gen 8195
gen 8196
mp 115 8116 8197
intro 8198
= 1008 0
spec 95 1 565
= 2358 0
subst 8202 8 0 565 1010
mp 8200 8201 8203
intro 8204
intro 8205
gen 8206
gen 8207
mp 100 8199 8208
intro 8209
spec 89 0 565
mp 6 8211 5341
intro 8212
gen 8213
mp 92 8210 8214
intro 8215
spec 84 1 565
mp 3 8217 1121
intro 8218
gen 8219
mp 87 8216 8220
intro 8221
* 333 8
= 8223 0
* 0 21
* 8 333
= 8226 0
+ 5234 64
+ 7623 7666
= 8229 0
+ 70 64
+ 137 7666
= 8232 5102
spec 66 0 565
spec 65 8 8234
refl 8231
law 8236
subst 8233 64 59 8235 8237
+ 0 7666
= 8229 8239
spec 65 20 8234
refl 8228
law 8242
subst 8240 5234 70 8241 8243
subst 8230 8231 77 8238 8244
* 8 102
+ 7623 59
= 8246 8247
spec 74 0 565
spec 73 20 8249
spec 8248 8 8250
subst 8227 8228 77 8245 8251
* 333 0
* 0 333
= 8253 8254
spec 66 21 565
spec 8255 0 8256
subst 8224 8225 77 8252 8257
gen 8258
gen 8259
gen 8260
mp 81 8222 8261
intro 8262
* 20 7424
* 20 173
+ 69 8265
= 8264 8266
imp 72 8267
all 8268
* 8 2
+ 59 5027
= 8270 8271
ind 72
* 20 1008
= 8274 0
= 69 0
+ 59 1
+ 69 1
= 8278 394
= 0 5031
refl 5027
law 8281
subst 8280 5027 1 5036 8282
refl 8277
law 8284
subst 8279 1 5027 8283 8285
= 0 8278
add0 59
law 8288
subst 8287 8277 59 8289 8285
subst 8276 8277 8271 8286 8290
= 8274 70
refl 8270
law 8293
subst 8292 2 0 1121 8294
subst 8275 59 8271 8291 8295
mp 8272 8273 8296
* 101 7436
= 8298 0
* 20 12
s 21
* 101 8301
= 8302 0
+ 68 20
* 101 21
+ 8305 101
= 8306 0
+ 71 20
+ 414 137
+ 8309 101
= 8310 0
+ 70 20
+ 69 8312
+ 137 101
+ 414 8314
= 8315 415
* 101 9
= 0 8317
mulS 20 0
law 8319
refl 8265
law 8321
subst 8318 8265 8312 8320 8322
refl 8313
law 8324
subst 8316 8312 8265 8323 8325
+ 8309 0
+ 414 5102
= 8327 8328
+ 5400 0
+ 252 11
= 8330 8331
all 8332
spec 26 69 565
spec 8333 70 8334
spec 8329 20 8335
subst 8311 8313 8266 8326 8336
= 8306 6338
refl 8304
law 8339
subst 8338 68 71 565 8340
subst 8307 8308 8266 8337 8341
mulS 20 11
law 8343
subst 8303 8304 8266 8342 8344
= 8298 292
addS 8 0
law 8347
refl 8264
law 8349
subst 8346 7424 12 8348 8350
subst 8299 8300 8266 8345 8351
intro 8352
gen 8353
mp 8269 8297 8354
gen 8355
gen 8356
mp 75 8263 8357
intro 8358
* 8 173
* 173 8
= 8360 8361
imp 65 8362
all 8363
= 4460 51
ind 65
= 5027 0
= 0 665
refl 51
law 8369
subst 8368 51 1 1022 8370
mul0 0
law 8372
subst 8367 1 51 8371 8373
mp 8365 8366 8374
* 20 9
= 8376 0
+ 59 8
+ 69 20
= 8379 0
+ 64 8
* 9 20
= 0 8382
spec 62 0 565
spec 61 8 8384
refl 8361
law 8386
subst 8383 8361 8381 8385 8387
= 8379 45
refl 8378
law 8390
subst 8389 59 64 565 8391
subst 8380 8381 8361 8388 8392
mulS 8 0
law 8394
subst 8377 8378 8361 8393 8395
intro 8396
gen 8397
mp 8364 8375 8398
gen 8399
mp 67 8359 8400
intro 8401
* 9 173
+ 8360 173
= 8403 8404
imp 61 8405
all 8406
+ 4460 1
= 5897 8408
ind 61
= 5901 0
= 0 5028
add0 4460
law 8413
refl 8408
law 8415
subst 8412 8408 4460 8414 8416
= 0 5027
refl 4460
law 8419
subst 8418 4460 1 8373 8420
subst 1711 4460 8408 8417 8421
subst 8411 1 8408 8422 5905
mp 8409 8410 8423
* 148 9
= 8425 0
+ 6583 148
= 8427 0
+ 60 9
+ 69 8
+ 8430 148
= 8431 0
+ 60 8
s 8433
+ 8430 20
s 8435
= 8436 0
+ 8378 0
s 8438
+ 8379 8
s 8440
= 8441 0
+ 8378 173
+ 8379 9
= 8444 1443
= 0 8376
refl 8360
law 8447
subst 8446 8360 8378 8395 8448
refl 8443
law 8450
subst 8445 8378 8360 8449 8451
= 0 8444
addS 8378 0
law 8454
subst 8453 8443 8439 8455 8451
subst 8442 8443 8404 8452 8456
= 8436 173
+ 8430 0
+ 394 8
= 8459 8460
+ 5332 0
+ 415 8
= 8462 8463
all 8464
spec 32 59 565
spec 8465 0 8466
spec 8461 8 8467
refl 8434
law 8469
subst 8458 8433 8438 8468 8470
subst 8437 8439 8404 8457 8471
addS 60 8
law 8473
subst 8432 8434 8404 8472 8474
= 8427 7429
subst 8476 58 60 565 6041
subst 8428 8429 8404 8475 8477
mulS 9 0
law 8479
subst 8426 6039 8404 8478 8480
intro 8481
gen 8482
mp 8407 8424 8483
gen 8484
mp 63 8402 8485
intro 8486
* 54 173
= 8488 173
imp 56 8489
all 8490
* 54 1
= 8492 1
ind 56
mul0 54
law 8495
mp 8493 8494 8496
* 54 9
= 8498 0
= 663 0
s 923
s 856
= 8502 0
s 55
s 657
= 8505 173
refl 8504
law 8507
subst 8506 55 0 565 8508
= 8502 173
add0 55
law 8511
refl 8501
law 8513
subst 8510 923 55 8512 8514
subst 8503 8504 173 8509 8515
addS 55 1
law 8517
subst 8500 8501 173 8516 8518
mulS 54 0
law 8520
subst 8499 761 173 8519 8521
intro 8522
gen 8523
mp 8491 8497 8524
mp 57 8487 8525
intro 8526
* 1 173
= 8528 1
imp 52 8529
all 8530
* 1 1
= 8532 1
ind 52
mul0 1
law 8535
mp 8533 8534 8536
* 1 9
= 8538 0
= 1035 0
add0 51
law 8541
subst 8540 51 1 565 8542
mulS 1 0
law 8544
subst 8539 1080 1 8543 8545
intro 8546
gen 8547
mp 8531 8537 8548
mp 53 8527 8549
intro 8550
= 102 28
imp 8552 6366
= 117 11
imp 8554 2150
all 8555
spec 43 20 565
spec 8556 8 8557
spec 8553 0 8558
= 124 0
subst 2757 16 11 5072 565
subst 8560 45 11 8561 7561
mp 39 8559 8562
intro 8563
gen 8564
gen 8565
gen 8566
mp 50 8551 8567
intro 8568
+ 20 173
= 8570 7424
imp 8571 40
imp 41 8572
all 8573
= 1008 2
imp 8575 93
ind 41
subst 8202 2 0 1121 565
subst 269 1008 0 8578 7443
intro 8579
mp 8576 8577 8580
= 7514 12
inj 28 11
law 8583
+ 101 9
= 8585 0
subst 8586 7424 12 8348 565
= 0 8585
addS 20 0
law 8589
refl 8570
law 8591
subst 8588 8570 7514 8590 8592
subst 7517 8570 12 8587 8593
mp 8582 8584 8594
mp 39 565 8595
intro 8596
intro 8597
gen 8598
mp 8574 8581 8599
gen 8600
gen 8601
mp 44 8569 8602
intro 8603
+ 101 21
= 8605 0
+ 333 8
= 8607 0
+ 4631 0
+ 4715 0
+ 20 102
= 8610 8611
spec 8003 20 8004
spec 8612 0 8613
= 8607 16
spec 7529 8 7530
refl 22
law 8617
subst 8615 21 4631 8616 8618
subst 8608 8609 34 8614 8619
= 0 8607
+ 101 28
= 1749 8622
= 8130 8045
all 8624
spec 26 20 565
spec 8625 8 8626
spec 8623 0 8627
subst 8621 22 23 8628 8618
subst 8606 22 34 8620 8629
gen 8630
gen 8631
gen 8632
mp 38 8604 8633
intro 8634
+ 20 16
+ 124 20
= 0 8637
spec 8625 0 8626
spec 8002 8 8639
refl 29
law 8641
subst 8638 29 8636 8640 8642
= 8605 102
refl 23
law 8645
subst 8644 11 16 7450 8646
subst 8606 8636 29 8643 8647
subst 8608 23 29 8648 8628
gen 8649
gen 8650
gen 8651
mp 33 8635 8652
intro 8653
+ 21 173
+ 20 7424
= 8655 8656
imp 24 8657
all 8658
+ 11 1
+ 8 2
= 8660 8661
ind 24
+ 21 1
= 8664 0
= 21 28
= 0 1008
refl 2
law 8668
subst 8667 2 0 1121 8669
refl 11
law 8671
subst 8666 0 2 8670 8672
add0 11
law 8674
subst 8665 11 8661 8673 8675
mp 8662 8663 8676
+ 333 9
= 8678 0
s 22
s 8607
= 8681 0
s 23
s 8605
= 8684 0
+ 20 12
+ 101 8301
= 8687 102
= 0 7436
subst 8689 7424 12 8348 7487
refl 8686
law 8691
subst 8688 12 7424 8690 8692
= 0 8687
addS 20 11
law 8695
subst 8694 8686 8683 8696 8692
subst 8685 8686 8656 8693 8697
= 8681 173
refl 8680
law 8700
subst 8699 22 23 565 8701
subst 8682 8683 8656 8698 8702
addS 21 0
law 8704
subst 8679 8680 8656 8703 8705
intro 8706
gen 8707
mp 8659 8677 8708
gen 8709
gen 8710
mp 27 8654 8711
intro 8712
+ 173 8
= 7424 8714
imp 17 8715
all 8716
= 2 5
ind 17
= 0 1002
refl 5
law 8721
subst 8720 5 0 5341 8722
subst 8200 0 5 8723 1121
mp 8718 8719 8724
= 8301 0
s 16
= 0 3373
spec 14 0 565
spec 13 8 8729
refl 8714
law 8731
subst 8728 8714 8727 8730 8732
= 8301 173
refl 12
law 8735
subst 8734 11 16 565 8736
subst 8726 8727 8714 8733 8737
subst 7437 12 8714 8738 8348
intro 8739
gen 8740
mp 8717 8725 8741
gen 8742
mp 19 8713 8743
intro 8744
s 7424
= 647 8746
imp 13 8747
all 8748
+ 173 1
= 8750 6317
ind 13
+ 9 1
= 8753 0
subst 7378 0 2 8670 7400
add0 173
law 8756
subst 8754 173 6317 8755 8757
mp 8751 8752 8758
s 10
s 7438
= 8761 0
s 12
s 8301
= 8764 173
refl 8763
law 8766
subst 8765 12 7424 8690 8767
= 8761 173
refl 8760
law 8770
subst 8769 10 12 565 8771
subst 8762 8763 8746 8768 8772
addS 9 0
law 8774
subst 662 8760 8746 8773 8775
intro 8776
gen 8777
mp 8749 8759 8778
gen 8779
mp 15 8745 8780
intro 8781
+ 1 173
= 8783 173
imp 6 8784
all 8785
ind 6
mp 862 8787 1127
+ 1 9
= 8789 0
= 1393 173
refl 1444
law 8792
subst 8791 5 0 565 8793
addS 1 0
law 8795
subst 8790 1444 173 8794 8796
intro 8797
gen 8798
mp 8786 8788 8799
mp 7 8782 8800
intro 8801
gen 1121
mp 4 8802 8803"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, (((((n0 + (Nat.succ 0)) * n6) + n3) = 0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → (((Nat.succ 0) + n4) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((n0 + (Nat.succ 0)) + n6) = 0) → False)) → False) → (((n0 + (Nat.succ 0)) + n5) = 0)) → ((((∀ n6 : Nat, (((0 + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (n5 = 0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (((n1 = n3) → False) → (((((∀ n6 : Nat, (((n2 + n6) = n4) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n2) + n6) = n1) → False)) → False)) → ((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n2 + n6) = n4) → False)) → False)) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n0 + (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (n0 + (Nat.succ 0)))) ∧ (∃ n6 : Nat, ((((n0 + (Nat.succ 0)) * n6) + n3) = 0))))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → (((Nat.succ 0) + n4) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n4 = 0))) → ((((∃ n6 : Nat, (((n0 + (Nat.succ 0)) + n6) = 0)) → (((n0 + (Nat.succ 0)) + n5) = 0)) ∧ ((∃ n6 : Nat, ((0 + n6) = (n0 + (Nat.succ 0)))) → (n5 = 0))) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (n0 + (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (n0 + (Nat.succ 0)))) → (((n1 = n3) → False) → (((∃ n6 : Nat, ((n2 + n6) = n4)) → (∃ n6 : Nat, (((Nat.succ n2) + n6) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = n1)) → (∃ n6 : Nat, ((n2 + n6) = n4)))))))))))))))) :=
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
