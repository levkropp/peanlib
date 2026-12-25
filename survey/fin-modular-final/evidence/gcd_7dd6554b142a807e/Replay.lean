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
z
s 1
+ 0 2
= 3 1
v n3
v n5
= 5 6
imp 4 7
v n0
+ 2 9
v n7
+ 11 2
= 10 12
bot
imp 13 14
all 15
imp 16 14
v n4
s 18
+ 19 9
= 20 12
imp 21 14
all 22
imp 23 14
* 12 9
+ 25 18
= 26 0
imp 27 14
all 28
imp 29 14
imp 30 14
imp 24 31
imp 32 14
imp 17 33
imp 34 14
imp 8 35
imp 36 14
v n2
= 38 18
imp 4 39
s 5
+ 41 9
= 42 12
imp 43 14
all 44
imp 45 14
+ 25 5
= 47 6
imp 48 14
all 49
imp 50 14
imp 51 14
imp 46 52
imp 53 14
imp 17 54
imp 55 14
imp 40 56
imp 57 14
+ 12 9
= 59 0
imp 60 14
all 61
imp 62 14
v n1
+ 3 64
= 65 6
imp 63 66
+ 0 9
= 68 12
imp 69 14
all 70
imp 71 14
= 64 1
imp 72 73
imp 74 14
imp 67 75
imp 76 14
= 59 6
imp 78 14
all 79
imp 80 14
+ 3 9
= 82 18
imp 81 83
+ 6 9
= 85 12
imp 86 14
all 87
imp 88 14
= 9 1
imp 89 90
imp 91 14
imp 84 92
imp 93 14
= 68 11
imp 95 14
all 96
imp 97 14
= 85 11
imp 99 14
all 100
imp 101 14
+ 18 9
= 103 5
imp 104 14
all 105
imp 106 14
= 68 6
imp 108 14
all 109
imp 110 14
imp 107 111
imp 111 107
imp 113 14
imp 112 114
imp 115 14
imp 102 116
imp 98 117
imp 94 118
imp 77 119
imp 58 120
imp 37 121
all 122
all 123
all 124
all 125
all 126
all 127
all 128"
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
v n7
+ 519 57
= 221 520
imp 521 95
all 522
imp 523 95
= 236 520
imp 525 95
all 526
imp 527 95
imp 524 528
= 259 520
imp 530 95
all 531
imp 532 95
imp 524 533
+ 520 0
= 535 362
imp 536 95
all 537
imp 538 95
+ 362 57
+ 540 8
= 541 237
imp 539 542
+ 362 0
= 544 520
imp 545 95
all 546
imp 547 95
imp 548 444
= 535 237
imp 550 95
all 551
imp 552 95
+ 540 0
= 554 128
imp 553 555
+ 237 0
= 557 520
imp 558 95
all 559
imp 560 95
imp 561 183
s 362
+ 563 0
+ 520 520
= 564 565
imp 566 95
all 567
imp 568 95
imp 569 280
imp 539 570
+ 238 0
= 572 565
imp 573 95
all 574
imp 575 95
imp 576 281
imp 553 577
= 129 362
imp 579 95
all 580
imp 581 95
= 114 237
imp 583 95
all 584
imp 585 95
= 28 362
imp 587 95
all 588
imp 589 95
= 11 237
imp 591 95
all 592
imp 593 95
= 564 520
imp 595 95
all 596
imp 597 95
= 113 237
imp 598 599
= 572 520
imp 601 95
all 602
imp 603 95
= 20 128
imp 604 605
= 544 237
imp 607 95
all 608
imp 609 95
imp 610 133
imp 133 610
hyp
= 11 362
imp 614 95
all 615
imp 616 95
= 557 8
imp 618 95
all 619
imp 620 95
= 128 362
+ 519 0
= 623 362
imp 624 95
all 625
imp 626 95
imp 622 627
imp 621 628
imp 617 629
= 11 519
imp 631 95
all 632
imp 633 95
= 8 519
v n8
+ 636 0
= 637 519
imp 638 95
all 639
imp 640 95
imp 635 641
imp 109 642
imp 634 643
all 644
= 8 636
v n9
+ 647 0
= 648 113
imp 649 95
all 650
imp 651 95
imp 646 652
imp 109 653
imp 510 654
all 655
all 656
imp 294 133
imp 109 658
imp 510 659
all 660
all 661
all 662
= 259 128
imp 664 95
all 665
imp 666 95
imp 667 95
= 236 8
imp 669 95
all 670
imp 671 95
imp 672 95
= 11 128
imp 674 95
all 675
imp 676 95
imp 673 677
spec 343 20 613
spec 678 113 679
+ 136 20
+ 681 128
s 682
+ 683 0
= 684 682
imp 685 95
all 686
imp 687 95
+ 29 113
spec 173 689 613
+ 8 20
+ 691 128
+ 692 258
+ 693 0
= 694 682
imp 695 95
all 696
imp 697 95
= 684 693
imp 699 95
all 700
imp 701 95
+ 134 113
+ 703 237
s 704
+ 705 0
+ 20 113
+ 707 237
+ 708 235
= 706 709
imp 710 95
all 711
imp 712 95
+ 709 0
= 714 8
imp 715 95
all 716
imp 717 95
= 706 8
imp 719 95
all 720
imp 721 95
imp 718 722
imp 713 723
+ 237 113
+ 725 128
+ 726 362
s 727
+ 728 0
= 729 20
imp 730 95
all 731
imp 732 95
= 729 8
imp 734 95
all 735
imp 736 95
imp 109 737
imp 733 738
all 739
+ 16 113
+ 741 160
s 689
spec 126 743 613
spec 740 742 744
spec 724 689 745
+ 743 1
= 747 742
spec 700 1 613
+ 683 1
= 750 0
* 57 8
* 57 20
* 57 113
+ 754 57
+ 753 755
+ 752 756
+ 61 757
= 0 693
= 693 0
+ 754 1
+ 355 761
+ 752 762
+ 61 763
* 1 8
* 1 113
+ 766 57
+ 753 767
+ 765 768
+ 54 769
+ 764 770
+ 763 769
= 772 757
+ 57 1
= 774 57
* 57 128
+ 776 1
+ 766 777
+ 753 778
* 1 128
+ 780 57
+ 754 781
+ 355 782
+ 779 783
+ 776 57
+ 754 785
+ 753 786
= 784 787
+ 61 779
+ 54 783
+ 789 790
+ 61 787
= 791 792
imp 788 793
imp 775 794
* 57 237
+ 796 1
+ 780 797
+ 754 798
* 1 237
+ 800 57
+ 776 801
+ 766 802
+ 799 803
= 804 8
+ 61 799
+ 54 803
+ 806 807
+ 61 8
= 808 809
imp 805 810
imp 775 811
all 812
= 774 20
* 57 362
+ 815 1
+ 800 816
+ 776 817
* 1 362
+ 819 57
+ 796 820
+ 780 821
+ 818 822
= 823 8
+ 61 818
+ 54 822
+ 825 826
= 827 372
imp 824 828
imp 814 829
all 830
all 831
* 57 519
+ 833 1
+ 819 834
+ 796 835
+ 836 113
= 837 8
+ 61 836
+ 54 113
+ 839 840
= 841 372
imp 838 842
imp 814 843
all 844
all 845
all 846
+ 61 128
+ 848 840
= 849 372
imp 366 850
imp 814 851
all 852
all 853
all 854
all 855
+ 57 237
= 857 20
+ 848 370
= 859 372
imp 366 860
imp 858 861
all 862
all 863
all 864
all 865
all 866
spec 381 57 613
spec 867 1 868
spec 856 763 869
spec 847 769 870
spec 832 57 871
spec 813 757 872
spec 795 0 873
spec 3 57 613
mp 775 874 875
+ 762 768
= 877 756
+ 778 782
= 879 786
+ 61 778
+ 54 782
+ 881 882
+ 61 786
= 883 884
imp 880 885
imp 775 886
+ 798 802
= 888 8
+ 61 798
+ 54 802
+ 890 891
= 892 809
imp 889 893
imp 775 894
all 895
+ 817 821
= 897 8
+ 61 817
+ 54 821
+ 899 900
= 901 372
imp 898 902
imp 814 903
all 904
all 905
+ 835 113
= 907 8
+ 61 835
+ 909 840
= 910 372
imp 908 911
imp 814 912
all 913
all 914
all 915
spec 856 762 869
spec 916 768 917
spec 906 57 918
spec 896 756 919
spec 887 8 920
mp 775 921 875
+ 761 767
= 923 755
+ 1 57
= 925 57
+ 777 781
= 927 785
+ 54 777
+ 61 781
+ 929 930
+ 61 785
= 931 932
imp 928 933
imp 926 934
+ 797 801
= 936 8
+ 54 797
+ 61 801
+ 938 939
= 940 809
imp 937 941
imp 926 942
all 943
= 925 20
+ 816 820
= 946 8
+ 54 816
+ 61 820
+ 948 949
= 950 372
imp 947 951
imp 945 952
all 953
all 954
+ 834 113
= 956 8
+ 54 834
+ 61 113
+ 958 959
= 960 372
imp 957 961
imp 945 962
all 963
all 964
all 965
+ 54 128
+ 967 959
= 968 372
imp 366 969
imp 945 970
all 971
all 972
all 973
all 974
+ 1 237
= 976 20
+ 967 370
= 978 372
imp 366 979
imp 977 980
all 981
all 982
all 983
all 984
all 985
spec 381 1 613
spec 986 57 987
spec 975 761 988
spec 966 767 989
spec 955 57 990
spec 944 755 991
spec 935 20 992
spec 6 57 613
mp 926 993 994
+ 61 1
+ 54 57
+ 996 997
+ 61 57
= 998 999
imp 926 1000
imp 775 1001
= 925 8
= 998 809
imp 1003 1004
imp 775 1005
all 1006
= 998 372
imp 1003 1008
imp 814 1009
all 1010
all 1011
+ 1 113
= 1013 8
+ 996 840
= 1015 372
imp 1014 1016
imp 814 1017
all 1018
all 1019
all 1020
spec 856 1 869
spec 1021 57 1022
spec 1012 57 1023
spec 1007 57 1024
spec 1002 113 1025
mp 775 1026 875
mp 926 1027 994
mp 924 995 1028
mp 878 922 1029
mp 773 876 1030
= 160 770
= 741 764
+ 752 779
= 692 1034
= 258 0
+ 1034 0
= 693 1037
imp 1036 1038
imp 1035 1039
= 708 8
= 235 0
= 709 11
imp 1042 1043
imp 1041 1044
all 1045
+ 113 128
+ 1047 362
= 1048 8
+ 1048 20
= 1050 11
imp 281 1051
imp 1049 1052
all 1053
all 1054
spec 351 741 613
spec 1055 160 1056
spec 1046 764 1057
spec 1040 770 1058
= 692 0
+ 766 1
+ 355 1061
+ 752 1062
+ 61 1063
+ 765 762
+ 54 1065
+ 1064 1066
+ 1063 1065
= 1068 763
+ 780 1
+ 766 1070
+ 753 1071
+ 355 778
+ 1072 1073
= 1074 779
+ 61 1072
+ 54 1073
+ 1076 1077
= 1078 789
imp 1075 1079
imp 775 1080
+ 800 1
+ 780 1082
+ 754 1083
+ 766 798
+ 1084 1085
= 1086 8
+ 61 1084
+ 54 1085
+ 1088 1089
= 1090 809
imp 1087 1091
imp 775 1092
all 1093
+ 819 1
+ 800 1095
+ 776 1096
+ 780 817
+ 1097 1098
= 1099 8
+ 61 1097
+ 54 1098
+ 1101 1102
= 1103 372
imp 1100 1104
imp 814 1105
all 1106
all 1107
* 1 519
+ 1109 1
+ 819 1110
+ 796 1111
+ 1112 113
= 1113 8
+ 61 1112
+ 1115 840
= 1116 372
imp 1114 1117
imp 814 1118
all 1119
all 1120
all 1121
spec 856 1063 869
spec 1122 1065 1123
spec 1108 57 1124
spec 1094 763 1125
spec 1081 0 1126
mp 775 1127 875
+ 1062 762
= 1129 762
+ 1071 778
= 1131 778
+ 61 1071
+ 54 778
+ 1133 1134
= 1135 881
imp 1132 1136
imp 775 1137
+ 1083 798
= 1139 8
+ 61 1083
+ 54 798
+ 1141 1142
= 1143 809
imp 1140 1144
imp 775 1145
all 1146
+ 1096 817
= 1148 8
+ 61 1096
+ 54 817
+ 1150 1151
= 1152 372
imp 1149 1153
imp 814 1154
all 1155
all 1156
+ 1111 113
= 1158 8
+ 61 1111
+ 1160 840
= 1161 372
imp 1159 1162
imp 814 1163
all 1164
all 1165
all 1166
spec 856 1062 869
spec 1167 762 1168
spec 1157 57 1169
spec 1147 762 1170
spec 1138 8 1171
mp 775 1172 875
+ 1061 761
= 1174 761
+ 1 1
= 1176 1
+ 1070 777
= 1178 777
+ 54 1070
+ 1180 929
= 1181 929
imp 1179 1182
imp 1177 1183
+ 1082 797
= 1185 8
+ 54 1082
+ 1187 938
+ 54 8
= 1188 1189
imp 1186 1190
imp 1177 1191
all 1192
= 1176 20
+ 1095 816
= 1195 8
+ 54 1095
+ 1197 948
= 1198 372
imp 1196 1199
imp 1194 1200
all 1201
all 1202
+ 1110 113
= 1204 8
+ 54 1110
+ 1206 840
= 1207 372
imp 1205 1208
imp 1194 1209
all 1210
all 1211
all 1212
+ 967 840
= 1214 372
imp 366 1215
imp 1194 1216
all 1217
all 1218
all 1219
all 1220
spec 986 1 987
spec 1221 1061 1222
spec 1213 761 1223
spec 1203 1 1224
spec 1193 761 1225
spec 1184 20 1226
spec 3 1 613
mp 1177 1227 1228
+ 54 1
+ 1230 996
= 1231 996
imp 1177 1232
imp 926 1233
= 1176 8
= 1231 809
imp 1235 1236
imp 926 1237
all 1238
= 1231 372
imp 1235 1240
imp 945 1241
all 1242
all 1243
+ 1230 959
= 1245 372
imp 1014 1246
imp 945 1247
all 1248
all 1249
all 1250
spec 975 1 988
spec 1251 1 1252
spec 1244 57 1253
spec 1239 1 1254
spec 1234 113 1255
mp 926 1256 994
mp 1177 1257 1228
mp 1175 1229 1258
mp 1130 1173 1259
mp 1069 1128 1260
= 113 1066
= 16 1064
+ 752 1072
= 691 1264
= 128 0
+ 1264 0
= 692 1267
imp 1266 1268
imp 1265 1269
= 707 8
= 237 0
= 708 11
imp 1272 1273
imp 1271 1274
all 1275
= 1047 8
+ 1047 20
= 1278 11
imp 281 1279
imp 1277 1280
all 1281
all 1282
spec 351 16 613
spec 1283 113 1284
spec 1276 1064 1285
spec 1270 1066 1286
= 691 0
+ 765 1062
+ 61 1289
+ 54 1063
+ 1290 1291
+ 1289 1063
= 1293 1063
+ 355 1071
+ 1295 1072
= 1296 1072
+ 61 1295
+ 54 1072
+ 1298 1299
= 1300 1076
imp 1297 1301
imp 775 1302
+ 766 1083
+ 1304 1084
= 1305 8
+ 61 1304
+ 54 1084
+ 1307 1308
= 1309 809
imp 1306 1310
imp 775 1311
all 1312
+ 780 1096
+ 1314 1097
= 1315 8
+ 61 1314
+ 54 1097
+ 1317 1318
= 1319 372
imp 1316 1320
imp 814 1321
all 1322
all 1323
+ 800 1111
+ 1325 113
= 1326 8
+ 61 1325
+ 1328 840
= 1329 372
imp 1327 1330
imp 814 1331
all 1332
all 1333
all 1334
spec 856 1289 869
spec 1335 1063 1336
spec 1324 57 1337
spec 1313 1063 1338
spec 1303 0 1339
mp 775 1340 875
+ 1062 1062
= 1342 1062
+ 1071 1071
= 1344 1071
+ 54 1071
+ 1346 1133
= 1347 1133
imp 1345 1348
imp 926 1349
+ 1083 1083
= 1351 8
+ 54 1083
+ 1353 1141
= 1354 809
imp 1352 1355
imp 926 1356
all 1357
+ 1096 1096
= 1359 8
+ 54 1096
+ 1361 1150
= 1362 372
imp 1360 1363
imp 945 1364
all 1365
all 1366
+ 54 1111
+ 1368 959
= 1369 372
imp 1159 1370
imp 945 1371
all 1372
all 1373
all 1374
spec 975 1062 988
spec 1375 1062 1376
spec 1367 57 1377
spec 1358 1062 1378
spec 1350 8 1379
mp 926 1380 994
+ 1061 1061
= 1382 1061
+ 1070 1070
= 1384 1070
+ 1180 1180
= 1386 1180
imp 1385 1387
imp 1177 1388
+ 1082 1082
= 1390 8
+ 1187 1187
= 1392 1189
imp 1391 1393
imp 1177 1394
all 1395
+ 1095 1095
= 1397 8
+ 1197 1197
= 1399 372
imp 1398 1400
imp 1194 1401
all 1402
all 1403
spec 1213 1061 1223
spec 1404 1 1405
spec 1396 1061 1406
spec 1389 20 1407
mp 1177 1408 1228
+ 1230 1230
= 1410 1230
imp 1177 1411
imp 1177 1412
= 1410 1189
imp 1235 1414
imp 1177 1415
all 1416
= 1410 372
imp 1235 1418
imp 1194 1419
all 1420
all 1421
+ 1230 840
= 1423 372
imp 1014 1424
imp 1194 1425
all 1426
all 1427
all 1428
spec 1221 1 1222
spec 1429 1 1430
spec 1422 1 1431
spec 1417 1 1432
spec 1413 113 1433
mp 1177 1434 1228
mp 1177 1435 1228
mp 1383 1409 1436
mp 1343 1381 1437
mp 1294 1341 1438
= 8 1291
= 0 1290
+ 752 1295
= 8 1442
+ 1442 0
= 691 1444
imp 281 1445
imp 1443 1446
= 113 0
= 707 11
imp 1448 1449
imp 40 1450
all 1451
spec 351 0 613
spec 350 8 1453
spec 1452 1290 1454
spec 1447 1291 1455
= 0 1442
= 1442 0
add0 0
law 1459
+ 0 1289
+ 8 1295
= 1462 11
= 1295 0
add0 1
law 1465
+ 1 1062
+ 1 1071
= 1468 5
= 1071 0
+ 1 1061
+ 1 1070
= 1472 5
= 1070 0
= 1070 2
spec 55 113 613
refl 1061
law 1477
subst 1475 766 1 1476 1478
subst 1474 1176 1 1466 1479
refl 1471
law 1481
subst 1473 1061 1 1480 1482
+ 0 1070
= 1071 1484
spec 55 20 613
refl 1062
law 1487
subst 1485 355 1 1486 1488
subst 1470 1471 1176 1483 1489
subst 1470 1176 1 1466 1490
refl 1467
law 1492
subst 1469 1062 1 1491 1493
+ 0 1071
= 1295 1495
spec 55 8 613
refl 1289
law 1498
subst 1496 765 1 1497 1499
subst 1464 1467 1176 1494 1500
subst 1464 1176 1 1466 1501
refl 1461
law 1503
subst 1463 1289 1 1502 1504
+ 0 1295
= 1442 1506
spec 62 0 613
refl 1290
law 1509
subst 1507 61 0 1508 1510
subst 1458 1461 2 1505 1511
subst 1458 2 0 1460 1512
subst 1457 1290 0 1513 1510
mp 1441 1456 1514
+ 765 1072
= 0 1516
= 1516 0
+ 1 8
spec 6 8 613
+ 1 1063
+ 1 1072
= 1522 5
= 1072 0
+ 8 1
add0 8
law 1526
+ 8 1062
+ 20 1071
= 1529 28
refl 1528
law 1531
subst 1530 1062 1 1491 1532
= 1072 1495
spec 62 8 613
refl 1063
law 1536
subst 1534 752 8 1535 1537
subst 1524 1528 1525 1533 1538
subst 1524 1525 8 1527 1539
refl 1521
law 1541
subst 1523 1063 8 1540 1542
+ 0 1072
= 1516 1544
spec 55 0 613
refl 1291
law 1547
subst 1545 54 1 1546 1548
subst 1518 1521 1519 1543 1549
subst 1518 1519 8 1520 1550
subst 1517 1291 8 1551 1548
mp 1440 1515 1552
subst 1288 1292 1064 1439 1553
mp 1263 1287 1554
+ 765 1073
= 0 1556
= 1556 0
spec 6 113 613
+ 1 1065
+ 1 1073
= 1561 5
= 1073 0
+ 1 762
+ 1 778
= 1565 5
= 778 0
+ 1 761
+ 1 777
= 1569 5
= 777 0
+ 113 1
add0 113
law 1573
= 777 2
spec 62 113 613
refl 761
law 1577
subst 1575 754 113 1576 1578
subst 1571 1572 113 1574 1579
refl 1568
law 1581
subst 1570 761 113 1580 1582
+ 0 777
= 778 1584
refl 762
law 1586
subst 1585 355 1 1486 1587
subst 1567 1568 1013 1583 1588
subst 1567 1013 113 1559 1589
refl 1564
law 1591
subst 1566 762 113 1590 1592
+ 0 778
= 1073 1594
refl 1065
law 1596
subst 1595 765 1 1497 1597
subst 1563 1564 1013 1593 1598
subst 1563 1013 113 1559 1599
refl 1560
law 1601
subst 1562 1065 113 1600 1602
+ 0 1073
= 1556 1604
refl 1066
law 1606
subst 1605 54 1 1546 1607
subst 1558 1560 1013 1603 1608
subst 1558 1013 113 1559 1609
subst 1557 1066 113 1610 1607
mp 1262 1555 1611
subst 1060 1067 764 1261 1612
mp 1033 1059 1613
+ 57 20
+ 57 113
= 1616 0
+ 355 767
+ 765 1618
+ 54 1619
+ 753 1061
+ 765 1621
+ 54 1622
+ 1620 1623
+ 1619 1622
= 1625 769
+ 766 781
+ 355 1627
+ 754 1070
+ 355 1629
+ 1628 1630
= 1631 783
+ 54 1628
+ 54 1630
+ 1633 1634
= 1635 790
imp 1632 1636
imp 1177 1637
+ 780 801
+ 766 1639
+ 776 1082
+ 766 1641
+ 1640 1642
= 1643 8
+ 54 1640
+ 54 1642
+ 1645 1646
= 1647 1189
imp 1644 1648
imp 1177 1649
all 1650
+ 800 820
+ 780 1652
+ 796 1095
+ 780 1654
+ 1653 1655
= 1656 8
+ 54 1653
+ 54 1655
+ 1658 1659
= 1660 372
imp 1657 1661
imp 1194 1662
all 1663
all 1664
+ 1109 57
+ 819 1666
+ 800 1667
+ 1668 113
= 1669 8
+ 54 1668
+ 1671 840
= 1672 372
imp 1670 1673
imp 1194 1674
all 1675
all 1676
all 1677
spec 1221 1619 1222
spec 1678 1622 1679
spec 1665 1 1680
spec 1651 769 1681
spec 1638 0 1682
mp 1177 1683 1228
+ 1618 1621
= 1685 768
+ 1627 1629
= 1687 782
+ 54 1627
+ 54 1629
+ 1689 1690
= 1691 882
imp 1688 1692
imp 1177 1693
+ 1639 1641
= 1695 8
+ 54 1639
+ 54 1641
+ 1697 1698
= 1699 1189
imp 1696 1700
imp 1177 1701
all 1702
+ 1652 1654
= 1704 8
+ 54 1652
+ 54 1654
+ 1706 1707
= 1708 372
imp 1705 1709
imp 1194 1710
all 1711
all 1712
+ 1667 113
= 1714 8
+ 54 1667
+ 1716 840
= 1717 372
imp 1715 1718
imp 1194 1719
all 1720
all 1721
all 1722
spec 1221 1618 1222
spec 1723 1621 1724
spec 1713 1 1725
spec 1703 768 1726
spec 1694 8 1727
mp 1177 1728 1228
+ 767 1061
= 1730 767
+ 781 1070
= 1732 781
+ 54 781
+ 61 1070
+ 1734 1735
= 1736 930
imp 1733 1737
imp 926 1738
+ 801 1082
= 1740 8
+ 54 801
+ 61 1082
+ 1742 1743
= 1744 809
imp 1741 1745
imp 926 1746
all 1747
+ 820 1095
= 1749 8
+ 54 820
+ 61 1095
+ 1751 1752
= 1753 372
imp 1750 1754
imp 945 1755
all 1756
all 1757
+ 1666 113
= 1759 8
+ 54 1666
+ 1761 959
= 1762 372
imp 1760 1763
imp 945 1764
all 1765
all 1766
all 1767
spec 975 767 988
spec 1768 1061 1769
spec 1758 57 1770
spec 1748 767 1771
spec 1739 20 1772
mp 926 1773 994
+ 997 1230
= 1775 997
imp 775 1776
imp 1177 1777
= 774 8
= 1775 1189
imp 1779 1780
imp 1177 1781
all 1782
= 1775 372
imp 1779 1784
imp 1194 1785
all 1786
all 1787
= 1616 8
+ 997 840
= 1790 372
imp 1789 1791
imp 1194 1792
all 1793
all 1794
all 1795
spec 1221 57 1222
spec 1796 1 1797
spec 1788 1 1798
spec 1783 57 1799
spec 1778 113 1800
mp 1177 1801 1228
mp 775 1802 875
mp 1731 1774 1803
mp 1686 1729 1804
mp 1626 1684 1805
= 20 1623
= 57 1620
+ 765 1628
= 57 1809
+ 1809 0
= 1616 1811
imp 1448 1812
imp 1810 1813
= 57 8
+ 57 128
= 1816 11
imp 1266 1817
imp 1815 1818
all 1819
= 1615 11
imp 281 1821
imp 1815 1822
all 1823
all 1824
spec 351 57 613
spec 1825 20 1826
spec 1820 1620 1827
spec 1814 1623 1828
= 57 1619
= 57 0
+ 765 0
= 57 1832
imp 1831 1833
spec 360 0 613
spec 359 57 1835
spec 1834 1619 1836
= 57 1618
= 57 356
imp 1831 1839
+ 766 0
= 8 1841
imp 105 1842
all 1843
spec 360 8 613
spec 1844 57 1845
spec 1840 1618 1846
= 57 767
= 57 1841
imp 1831 1849
+ 780 0
= 8 1851
imp 105 1852
all 1853
spec 360 20 613
spec 1854 57 1855
spec 1850 767 1856
= 57 57
= 57 1851
imp 1831 1859
+ 800 0
= 8 1861
imp 105 1862
all 1863
spec 360 113 613
spec 1864 57 1865
spec 1860 57 1866
refl 57
law 1868
mp 1858 1867 1869
mp 1848 1857 1870
mp 1838 1847 1871
mp 1830 1837 1872
mp 1808 1829 1873
+ 765 1630
= 0 1875
= 1875 0
+ 1 20
spec 6 20 613
+ 1 1622
+ 1 1630
= 1881 5
= 1630 0
+ 1 1621
+ 1 1629
= 1885 5
= 1629 0
+ 20 1
add0 20
law 1889
+ 20 1061
+ 113 1070
= 1892 114
refl 1891
law 1894
subst 1893 1061 1 1480 1895
= 1629 1484
spec 62 20 613
refl 1621
law 1899
subst 1897 753 20 1898 1900
subst 1887 1891 1888 1896 1901
subst 1887 1888 20 1890 1902
refl 1884
law 1904
subst 1886 1621 20 1903 1905
+ 0 1629
= 1630 1907
refl 1622
law 1909
subst 1908 765 1 1497 1910
subst 1883 1884 1878 1906 1911
subst 1883 1878 20 1879 1912
refl 1880
law 1914
subst 1882 1622 20 1913 1915
+ 0 1630
= 1875 1917
refl 1623
law 1919
subst 1918 54 1 1546 1920
subst 1877 1880 1878 1916 1921
subst 1877 1878 20 1879 1922
subst 1876 1623 20 1923 1920
mp 1807 1874 1924
subst 1617 1624 770 1806 1925
spec 353 20 613
subst 1036 1615 770 1926 1927
mp 1032 1614 1928
subst 760 771 758 1031 1929
refl 742
law 1931
subst 759 742 758 1930 1932
+ 54 1289
+ 758 1934
+ 757 1289
= 1936 757
+ 787 1295
= 1938 787
+ 54 1295
+ 792 1940
= 1941 792
imp 1939 1942
imp 775 1943
+ 796 57
+ 776 1945
+ 754 1946
+ 1947 1304
= 1948 8
+ 61 1947
+ 54 1304
+ 1950 1951
= 1952 809
imp 1949 1953
imp 775 1954
all 1955
+ 815 57
+ 796 1957
+ 776 1958
+ 1959 1314
= 1960 8
+ 61 1959
+ 54 1314
+ 1962 1963
= 1964 372
imp 1961 1965
imp 814 1966
all 1967
all 1968
+ 833 57
+ 815 1970
+ 796 1971
+ 1972 113
= 1973 8
+ 61 1972
+ 1975 840
= 1976 372
imp 1974 1977
imp 814 1978
all 1979
all 1980
all 1981
spec 856 757 869
spec 1982 1289 1983
spec 1969 57 1984
spec 1956 757 1985
spec 1944 0 1986
mp 775 1987 875
+ 756 1062
= 1989 756
+ 786 1071
= 1991 786
+ 884 1346
= 1993 884
imp 1992 1994
imp 775 1995
+ 1946 1083
= 1997 8
+ 61 1946
+ 1999 1353
= 2000 809
imp 1998 2001
imp 775 2002
all 2003
+ 1958 1096
= 2005 8
+ 61 1958
+ 2007 1361
= 2008 372
imp 2006 2009
imp 814 2010
all 2011
all 2012
+ 1971 113
= 2014 8
+ 61 1971
+ 2016 840
= 2017 372
imp 2015 2018
imp 814 2019
all 2020
all 2021
all 2022
spec 856 756 869
spec 2023 1062 2024
spec 2013 57 2025
spec 2004 756 2026
spec 1996 8 2027
mp 775 2028 875
+ 755 1061
= 2030 755
+ 785 1070
= 2032 785
+ 932 1180
= 2034 932
imp 2033 2035
imp 775 2036
+ 1945 1082
= 2038 8
+ 61 1945
+ 2040 1187
= 2041 809
imp 2039 2042
imp 775 2043
all 2044
+ 1957 1095
= 2046 8
+ 61 1957
+ 2048 1197
= 2049 372
imp 2047 2050
imp 814 2051
all 2052
all 2053
+ 1970 113
= 2055 8
+ 61 1970
+ 2057 840
= 2058 372
imp 2056 2059
imp 814 2060
all 2061
all 2062
all 2063
spec 856 755 869
spec 2064 1061 2065
spec 2054 57 2066
spec 2045 755 2067
spec 2037 20 2068
mp 775 2069 875
+ 999 1230
= 2071 999
imp 775 2072
imp 775 2073
= 2071 809
imp 1779 2075
imp 775 2076
all 2077
= 2071 372
imp 1779 2079
imp 814 2080
all 2081
all 2082
+ 999 840
= 2084 372
imp 1789 2085
imp 814 2086
all 2087
all 2088
all 2089
spec 856 57 869
spec 2090 1 2091
spec 2083 57 2092
spec 2078 57 2093
spec 2074 113 2094
mp 775 2095 875
mp 775 2096 875
mp 2031 2070 2097
mp 1990 2029 2098
mp 1937 1988 2099
= 1 1934
= 743 758
+ 752 787
= 683 2103
= 1 0
+ 2103 0
= 750 2106
imp 2105 2107
imp 2104 2108
= 705 8
+ 705 1
= 2111 11
imp 2105 2112
imp 2110 2113
all 2114
= 728 8
+ 728 20
= 2117 11
imp 281 2118
imp 2116 2119
all 2120
all 2121
spec 351 743 613
spec 2122 1 2123
spec 2115 758 2124
spec 2109 1934 2125
= 683 0
+ 57 689
+ 57 682
= 2129 0
+ 753 761
+ 752 2131
+ 61 2132
+ 1620 2133
+ 1619 2132
= 2135 757
+ 754 777
+ 753 2137
+ 1628 2138
= 2139 787
+ 61 2138
+ 1633 2141
= 2142 792
imp 2140 2143
imp 926 2144
+ 776 797
+ 754 2146
+ 1640 2147
= 2148 8
+ 61 2147
+ 1645 2150
= 2151 809
imp 2149 2152
imp 926 2153
all 2154
+ 796 816
+ 776 2156
+ 1653 2157
= 2158 8
+ 61 2157
+ 1658 2160
= 2161 372
imp 2159 2162
imp 945 2163
all 2164
all 2165
+ 1671 959
= 2167 372
imp 1670 2168
imp 945 2169
all 2170
all 2171
all 2172
spec 975 1619 988
spec 2173 2132 2174
spec 2166 57 2175
spec 2155 757 2176
spec 2145 0 2177
mp 926 2178 994
+ 1618 2131
= 2180 756
+ 1627 2137
= 2182 786
+ 61 2137
+ 1689 2184
= 2185 884
imp 2183 2186
imp 926 2187
+ 1639 2146
= 2189 8
+ 61 2146
+ 1697 2191
= 2192 809
imp 2190 2193
imp 926 2194
all 2195
+ 1652 2156
= 2197 8
+ 61 2156
+ 1706 2199
= 2200 372
imp 2198 2201
imp 945 2202
all 2203
all 2204
+ 1716 959
= 2206 372
imp 1715 2207
imp 945 2208
all 2209
all 2210
all 2211
spec 975 1618 988
spec 2212 2131 2213
spec 2205 57 2214
spec 2196 756 2215
spec 2188 8 2216
mp 926 2217 994
+ 767 761
= 2219 755
+ 781 777
= 2221 785
+ 61 777
+ 1734 2223
= 2224 932
imp 2222 2225
imp 926 2226
+ 801 797
= 2228 8
+ 61 797
+ 1742 2230
= 2231 809
imp 2229 2232
imp 926 2233
all 2234
+ 820 816
= 2236 8
+ 61 816
+ 1751 2238
= 2239 372
imp 2237 2240
imp 945 2241
all 2242
all 2243
spec 1768 761 1769
spec 2244 57 2245
spec 2235 755 2246
spec 2227 20 2247
mp 926 2248 994
+ 997 996
= 2250 999
imp 775 2251
imp 926 2252
= 2250 809
imp 1779 2254
imp 926 2255
all 2256
= 2250 372
imp 1779 2258
imp 945 2259
all 2260
all 2261
+ 997 959
= 2263 372
imp 1789 2264
imp 945 2265
all 2266
all 2267
all 2268
spec 975 57 988
spec 2269 1 2270
spec 2262 57 2271
spec 2257 57 2272
spec 2253 113 2273
mp 926 2274 994
mp 775 2275 875
mp 2220 2249 2276
mp 2181 2218 2277
mp 2136 2179 2278
= 689 2133
= 682 0
= 2129 1811
imp 2281 2282
imp 1810 2283
= 704 0
+ 57 704
= 2286 11
imp 2285 2287
imp 1815 2288
all 2289
spec 1825 689 1826
spec 2290 1620 2291
spec 2284 2133 2292
mp 1808 2293 1873
+ 752 1621
+ 61 2295
+ 2296 1066
+ 2295 1065
= 2298 2132
+ 753 1629
+ 2300 1073
= 2301 2138
+ 61 2300
+ 2303 1077
= 2304 2141
imp 2302 2305
imp 775 2306
+ 754 1641
+ 2308 1085
= 2309 8
+ 61 2308
+ 2311 1089
= 2312 809
imp 2310 2313
imp 775 2314
all 2315
+ 776 1654
+ 2317 1098
= 2318 8
+ 61 2317
+ 2320 1102
= 2321 372
imp 2319 2322
imp 814 2323
all 2324
all 2325
+ 815 1110
+ 796 2327
+ 2328 113
= 2329 8
+ 61 2328
+ 2331 840
= 2332 372
imp 2330 2333
imp 814 2334
all 2335
all 2336
all 2337
spec 856 2295 869
spec 2338 1065 2339
spec 2326 57 2340
spec 2316 2132 2341
spec 2307 0 2342
mp 775 2343 875
+ 1621 762
= 2345 2131
+ 1629 778
= 2347 2137
+ 61 1629
+ 2349 1134
= 2350 2184
imp 2348 2351
imp 775 2352
+ 1641 798
= 2354 8
+ 61 1641
+ 2356 1142
= 2357 809
imp 2355 2358
imp 775 2359
all 2360
+ 1654 817
= 2362 8
+ 61 1654
+ 2364 1151
= 2365 372
imp 2363 2366
imp 814 2367
all 2368
all 2369
+ 2327 113
= 2371 8
+ 61 2327
+ 2373 840
= 2374 372
imp 2372 2375
imp 814 2376
all 2377
all 2378
all 2379
spec 856 1621 869
spec 2380 762 2381
spec 2370 57 2382
spec 2361 2131 2383
spec 2353 8 2384
mp 775 2385 875
+ 1735 929
= 2387 2223
imp 1179 2388
imp 775 2389
+ 1743 938
= 2391 809
imp 1186 2392
imp 775 2393
all 2394
+ 1752 948
= 2396 372
imp 1196 2397
imp 814 2398
all 2399
all 2400
+ 61 1110
+ 2402 840
= 2403 372
imp 1205 2404
imp 814 2405
all 2406
all 2407
all 2408
spec 856 1061 869
spec 2409 761 2410
spec 2401 57 2411
spec 2395 761 2412
spec 2390 20 2413
mp 775 2414 875
mp 1175 2415 1258
mp 2346 2386 2416
mp 2299 2344 2417
= 29 2296
+ 752 2300
= 681 2420
+ 2420 0
= 682 2422
imp 1266 2423
imp 2421 2424
= 703 8
= 704 11
imp 1272 2427
imp 2426 2428
all 2429
= 726 8
+ 726 20
= 2432 11
imp 281 2433
imp 2431 2434
all 2435
all 2436
spec 351 29 613
spec 2437 113 2438
spec 2430 2296 2439
spec 2425 1066 2440
= 681 0
+ 61 1622
+ 2443 1291
+ 1622 1063
= 2445 2295
+ 1630 1072
= 2447 2300
+ 61 1630
+ 2449 1299
= 2450 2303
imp 2448 2451
imp 775 2452
+ 1642 1084
= 2454 8
+ 61 1642
+ 2456 1308
= 2457 809
imp 2455 2458
imp 775 2459
all 2460
+ 1655 1097
= 2462 8
+ 61 1655
+ 2464 1318
= 2465 372
imp 2463 2466
imp 814 2467
all 2468
all 2469
+ 800 2327
+ 2471 113
= 2472 8
+ 61 2471
+ 2474 840
= 2475 372
imp 2473 2476
imp 814 2477
all 2478
all 2479
all 2480
spec 856 1622 869
spec 2481 1063 2482
spec 2470 57 2483
spec 2461 2295 2484
spec 2453 0 2485
mp 775 2486 875
+ 1621 1062
= 2488 1621
+ 1629 1071
= 2490 1629
+ 1690 1133
= 2492 2349
imp 2491 2493
imp 926 2494
+ 1641 1083
= 2496 8
+ 1698 1141
= 2498 809
imp 2497 2499
imp 926 2500
all 2501
+ 1654 1096
= 2503 8
+ 1707 1150
= 2505 372
imp 2504 2506
imp 945 2507
all 2508
all 2509
+ 54 2327
+ 2511 959
= 2512 372
imp 2372 2513
imp 945 2514
all 2515
all 2516
all 2517
spec 975 1621 988
spec 2518 1062 2519
spec 2510 57 2520
spec 2502 1621 2521
spec 2495 8 2522
mp 926 2523 994
+ 1735 1180
= 2525 1735
imp 1385 2526
imp 775 2527
+ 1743 1187
= 2529 809
imp 1391 2530
imp 775 2531
all 2532
+ 1752 1197
= 2534 372
imp 1398 2535
imp 814 2536
all 2537
all 2538
spec 2409 1061 2410
spec 2539 57 2540
spec 2533 1061 2541
spec 2528 20 2542
mp 775 2543 875
mp 1383 2544 1436
mp 2489 2524 2545
mp 2446 2487 2546
= 28 2443
+ 752 1630
= 136 2549
+ 2549 0
= 681 2551
imp 281 2552
imp 2550 2553
= 134 8
= 703 11
imp 1448 2556
imp 2555 2557
all 2558
= 725 8
+ 725 20
= 2561 11
imp 281 2562
imp 2560 2563
all 2564
all 2565
spec 351 28 613
spec 2566 8 2567
spec 2559 2443 2568
spec 2554 1291 2569
= 136 0
+ 1623 1290
+ 1622 1289
= 2573 1622
+ 1630 1295
= 2575 1630
+ 1634 1298
= 2577 2449
imp 2576 2578
imp 926 2579
+ 1642 1304
= 2581 8
+ 1646 1307
= 2583 809
imp 2582 2584
imp 926 2585
all 2586
+ 1655 1314
= 2588 8
+ 1659 1317
= 2590 372
imp 2589 2591
imp 945 2592
all 2593
all 2594
+ 54 2471
+ 2596 959
= 2597 372
imp 2473 2598
imp 945 2599
all 2600
all 2601
all 2602
spec 975 1622 988
spec 2603 1289 2604
spec 2595 57 2605
spec 2587 1622 2606
spec 2580 0 2607
mp 926 2608 994
+ 1690 1346
= 2610 1690
imp 2491 2611
imp 1177 2612
+ 1698 1353
= 2614 1189
imp 2497 2615
imp 1177 2616
all 2617
+ 1707 1361
= 2619 372
imp 2504 2620
imp 1194 2621
all 2622
all 2623
+ 2511 840
= 2625 372
imp 2372 2626
imp 1194 2627
all 2628
all 2629
all 2630
spec 1221 1621 1222
spec 2631 1062 2632
spec 2624 1 2633
spec 2618 1621 2634
spec 2613 8 2635
mp 1177 2636 1228
mp 2489 2637 2545
mp 2574 2609 2638
= 113 1875
+ 1875 0
= 136 2641
imp 105 2642
imp 2640 2643
= 128 8
= 134 11
imp 281 2646
imp 2645 2647
all 2648
= 237 8
+ 237 20
= 2651 11
imp 281 2652
imp 2650 2653
all 2654
all 2655
spec 351 20 613
spec 2656 0 2657
spec 2649 1623 2658
spec 2644 1290 2659
mp 1807 2660 1924
mp 1441 2661 1514
subst 2571 2572 2443 2639 2662
mp 2548 2570 2663
mp 1440 2664 1552
subst 2442 2444 2296 2547 2665
mp 2419 2441 2666
mp 1262 2667 1611
subst 2281 2297 2133 2418 2668
mp 2280 2294 2669
subst 2130 2134 758 2279 2670
spec 353 689 613
subst 2127 2128 758 2671 2672
mp 2102 2126 2673
= 1 1289
= 1 1832
imp 2105 2676
spec 359 1 1835
spec 2677 1289 2678
= 1 1062
= 1 356
imp 2105 2681
spec 1844 1 1845
spec 2682 1062 2683
= 1 1061
= 1 1841
imp 2105 2686
spec 1854 1 1855
spec 2687 1061 2688
= 1 1
= 1 1851
imp 2105 2691
spec 1864 1 1865
spec 2692 1 2693
refl 1
law 2695
mp 2690 2694 2696
mp 2685 2689 2697
mp 2680 2684 2698
mp 2675 2679 2699
mp 2101 2674 2700
subst 751 1935 758 2100 2701
subst 751 758 742 1933 2702
mp 748 749 2703
intro 2704
mp 702 746 2705
+ 692 0
= 2707 681
imp 2708 95
all 2709
imp 2710 95
+ 708 0
= 2712 703
imp 2713 95
all 2714
imp 2715 95
+ 703 8
= 714 2717
imp 2718 95
all 2719
imp 2720 95
imp 672 2721
imp 2716 2722
+ 1048 0
= 2724 726
imp 2725 95
all 2726
imp 2727 95
+ 1050 0
+ 726 8
= 2729 2730
imp 2731 95
all 2732
imp 2733 95
imp 109 2734
imp 2728 2735
all 2736
+ 128 237
+ 2738 519
+ 2739 0
= 2740 113
imp 2741 95
all 2742
imp 2743 95
+ 2739 20
+ 2745 0
= 2746 136
imp 2747 95
all 2748
imp 2749 95
imp 109 2750
imp 2744 2751
all 2752
all 2753
spec 145 741 613
spec 2754 29 2755
spec 2737 160 2756
spec 2723 113 2757
= 129 20
imp 2759 95
all 2760
imp 2761 95
+ 691 0
= 2763 136
imp 2764 95
all 2765
imp 2766 95
+ 707 0
= 2768 134
imp 2769 95
all 2770
imp 2771 95
+ 134 8
= 2712 2773
imp 2774 95
all 2775
imp 2776 95
imp 621 2777
imp 2772 2778
+ 1047 0
= 2780 725
imp 2781 95
all 2782
imp 2783 95
+ 1278 0
+ 725 8
= 2785 2786
imp 2787 95
all 2788
imp 2789 95
imp 109 2790
imp 2784 2791
all 2792
+ 2738 0
= 2794 113
imp 2795 95
all 2796
imp 2797 95
+ 2738 20
+ 2799 0
= 2800 136
imp 2801 95
all 2802
imp 2803 95
imp 109 2804
imp 2798 2805
all 2806
all 2807
spec 145 16 613
spec 2808 28 2809
spec 2793 113 2810
spec 2779 8 2811
= 28 128
imp 2813 95
all 2814
imp 2815 95
+ 128 8
= 2768 2817
imp 2818 95
all 2819
imp 2820 95
imp 122 2821
imp 2816 2822
+ 345 0
+ 237 8
= 2824 2825
imp 2826 95
all 2827
imp 2828 95
imp 109 2829
imp 586 2830
all 2831
spec 145 0 613
spec 144 20 2833
spec 2832 8 2834
spec 2823 0 2835
mp 510 2836 613
mp 109 2837 613
mp 2767 2812 2838
imp 1266 621
spec 111 113 613
spec 2840 8 2841
refl 8
law 2843
subst 494 8 113 613 2844
mp 280 2842 2845
mp 2762 2839 2846
mp 2711 2758 2847
mp 667 2848 613
mp 698 2706 2849
mp 688 690 2850
intro 2851
mp 668 680 2852
intro 2853
intro 2854
intro 2855
gen 2856
gen 2857
gen 2858
gen 2859
spec 663 237 2860
spec 657 128 2861
spec 645 113 2862
spec 630 20 2863
mp 586 2864 613
mp 133 2865 613
mp 599 2866 613
intro 2867
= 544 519
imp 2869 95
all 2870
imp 2871 95
= 11 636
imp 2873 95
all 2874
imp 2875 95
+ 636 57
= 10 2877
imp 2878 95
all 2879
imp 2880 95
imp 2876 2881
+ 20 57
= 10 2883
imp 2884 95
all 2885
imp 2886 95
imp 196 2887
all 2888
+ 2883 0
= 2890 8
imp 2891 95
all 2892
imp 2893 95
imp 2894 95
+ 113 57
+ 2896 0
= 2897 8
imp 2898 95
all 2899
imp 2900 95
imp 2901 95
= 10 2896
imp 2903 95
all 2904
imp 2905 95
imp 2902 2906
+ 8 57
spec 233 2908 613
spec 2907 0 2909
s 21
+ 2911 0
= 2912 21
imp 2913 95
all 2914
imp 2915 95
spec 173 11 613
+ 8 2883
+ 2918 0
= 2919 21
imp 2920 95
all 2921
imp 2922 95
= 2912 2918
imp 2924 95
all 2925
imp 2926 95
s 345
+ 2928 0
+ 20 2896
= 2929 2930
imp 2931 95
all 2932
imp 2933 95
+ 2930 0
= 2935 8
imp 2936 95
all 2937
imp 2938 95
= 2929 8
imp 2940 95
all 2941
imp 2942 95
imp 2939 2943
imp 2934 2944
s 365
+ 2946 0
= 2947 20
imp 2948 95
all 2949
imp 2950 95
= 2947 8
imp 2952 95
all 2953
imp 2954 95
imp 109 2955
imp 2951 2956
all 2957
+ 0 2908
spec 126 12 613
spec 2958 2959 2960
spec 2945 11 2961
+ 12 1
= 2963 2959
spec 2925 1 613
+ 2911 1
= 2966 0
+ 752 57
+ 61 2968
= 0 2918
= 2918 0
+ 765 1
+ 61 2972
+ 54 2968
+ 2973 2974
+ 2972 2968
= 2976 2968
+ 355 1
+ 753 57
+ 2978 2979
= 2980 2979
+ 61 2978
+ 54 2979
+ 2982 2983
+ 61 2979
= 2984 2985
imp 2981 2986
imp 775 2987
+ 1061 755
= 2989 8
+ 61 1061
+ 54 755
+ 2991 2992
= 2993 809
imp 2990 2994
imp 775 2995
all 2996
+ 1070 785
= 2998 8
+ 54 785
+ 1735 3000
= 3001 372
imp 2999 3002
imp 814 3003
all 3004
all 3005
+ 1082 113
= 3007 8
+ 1743 840
= 3009 372
imp 3008 3010
imp 814 3011
all 3012
all 3013
all 3014
spec 856 2972 869
spec 3015 2968 3016
spec 3006 57 3017
spec 2997 2968 3018
spec 2988 0 3019
mp 775 3020 875
+ 1230 999
= 3022 999
imp 926 3023
imp 926 3024
= 3022 809
imp 1003 3026
imp 926 3027
all 3028
= 3022 372
imp 1003 3030
imp 945 3031
all 3032
all 3033
spec 1251 57 1252
spec 3034 57 3035
spec 3029 57 3036
spec 3025 8 3037
mp 926 3038 994
mp 926 3039 994
mp 2977 3021 3040
= 2908 2974
= 0 2973
+ 752 2978
= 8 3044
= 2883 0
+ 3044 0
= 2918 3047
imp 3046 3048
imp 3045 3049
= 2896 0
= 2930 11
imp 3051 3052
imp 40 3053
all 3054
spec 350 2908 1453
spec 3055 2973 3056
spec 3050 2974 3057
= 0 3044
= 3044 0
+ 0 2972
+ 8 2978
= 3062 11
= 2978 0
= 2978 2
refl 2972
law 3066
subst 3065 765 1 1497 3067
subst 3064 1176 1 1466 3068
refl 3061
law 3070
subst 3063 2972 1 3069 3071
+ 0 2978
= 3044 3073
refl 2973
law 3075
subst 3074 61 0 1508 3076
subst 3060 3061 2 3072 3077
subst 3060 2 0 1460 3078
subst 3059 2973 0 3079 3076
mp 3043 3058 3080
+ 752 1
+ 54 3082
+ 765 57
+ 54 3084
+ 3083 3085
+ 3082 3084
= 3087 2968
+ 753 1
+ 355 57
+ 3089 3090
= 3091 2979
+ 54 3089
+ 54 3090
+ 3093 3094
= 3095 2983
imp 3092 3096
imp 1177 3097
= 923 8
+ 54 761
+ 54 767
+ 3100 3101
= 3102 1189
imp 3099 3103
imp 1177 3104
all 3105
= 927 8
+ 929 1734
= 3108 372
imp 3107 3109
imp 1194 3110
all 3111
all 3112
+ 797 113
= 3114 8
+ 938 840
= 3116 372
imp 3115 3117
imp 1194 3118
all 3119
all 3120
all 3121
spec 1221 3082 1222
spec 3122 3084 3123
spec 3113 1 3124
spec 3106 2968 3125
spec 3098 0 3126
mp 1177 3127 1228
spec 1002 8 1025
mp 775 3129 875
mp 926 3130 994
mp 3088 3128 3131
= 57 3085
= 8 3083
+ 765 3089
= 20 3135
+ 3135 0
= 2883 3137
imp 1831 3138
imp 3136 3139
= 2896 11
imp 1831 3141
imp 280 3142
all 3143
all 2649
spec 351 8 613
spec 3145 57 3146
spec 3144 3083 3147
spec 3140 3085 3148
= 0 3135
= 3135 0
+ 1 3082
+ 1 3089
= 3153 5
= 3089 0
= 3089 2
refl 3082
law 3157
subst 3156 752 8 1535 3158
subst 3155 1525 8 1527 3159
refl 3152
law 3161
subst 3154 3082 8 3160 3162
+ 0 3089
= 3135 3164
refl 3083
law 3166
subst 3165 54 1 1546 3167
subst 3151 3152 1519 3163 3168
subst 3151 1519 8 1520 3169
subst 3150 3083 8 3170 3167
mp 3134 3149 3171
= 57 3084
spec 1834 3084 1836
spec 1840 57 1846
mp 1858 3175 1869
mp 3173 3174 3176
mp 3133 3172 3177
subst 3046 3086 2974 3132 3178
mp 3042 3081 3179
subst 2971 2975 2969 3041 3180
refl 2959
law 3182
subst 2970 2959 2969 3181 3183
+ 54 2972
+ 2969 3185
+ 2968 2972
= 3187 2968
+ 2979 2978
= 3189 2979
+ 54 2978
+ 2985 3191
= 3192 2985
imp 3190 3193
imp 775 3194
= 2030 8
+ 61 755
+ 54 1061
+ 3197 3198
= 3199 809
imp 3196 3200
imp 775 3201
all 3202
= 2032 8
= 2034 372
imp 3204 3205
imp 814 3206
all 3207
all 3208
+ 1945 113
= 3210 8
+ 2040 840
= 3212 372
imp 3211 3213
imp 814 3214
all 3215
all 3216
all 3217
spec 856 2968 869
spec 3218 2972 3219
spec 3209 57 3220
spec 3203 2968 3221
spec 3195 0 3222
mp 775 3223 875
spec 2074 8 2094
mp 775 3225 875
mp 775 3226 875
mp 3188 3224 3227
= 1 3185
= 12 2969
+ 752 2979
= 2911 3231
+ 3231 0
= 2966 3233
imp 2105 3234
imp 3232 3235
= 2928 8
+ 2928 1
= 3238 11
imp 2105 3239
imp 3237 3240
all 3241
= 2946 8
+ 2946 20
= 3244 11
imp 281 3245
imp 3243 3246
all 3247
all 3248
spec 351 12 613
spec 3249 1 3250
spec 3242 2969 3251
spec 3236 3185 3252
= 2911 0
+ 57 11
+ 57 21
= 3256 0
+ 61 3082
+ 3085 3258
+ 3084 3082
= 3260 2968
+ 3090 3089
= 3262 2979
+ 61 3089
+ 3094 3264
= 3265 2985
imp 3263 3266
imp 926 3267
= 2219 8
+ 61 761
+ 3101 3270
= 3271 809
imp 3269 3272
imp 926 3273
all 3274
= 2221 8
= 2224 372
imp 3276 3277
imp 945 3278
all 3279
all 3280
+ 801 113
= 3282 8
+ 1742 959
= 3284 372
imp 3283 3285
imp 945 3286
all 3287
all 3288
all 3289
spec 975 3084 988
spec 3290 3082 3291
spec 3281 57 3292
spec 3275 2968 3293
spec 3268 0 3294
mp 926 3295 994
spec 2253 8 2273
mp 926 3297 994
mp 775 3298 875
mp 3261 3296 3299
= 11 3258
+ 765 3090
= 57 3302
= 21 0
+ 3302 0
= 3256 3305
imp 3304 3306
imp 3303 3307
= 345 0
+ 57 345
= 3310 11
imp 3309 3311
imp 1815 3312
all 3313
spec 1825 11 1826
spec 3314 3085 3315
spec 3308 3258 3316
mp 3133 3317 3177
+ 3083 2973
+ 3082 2972
= 3320 3082
+ 3089 2978
= 3322 3089
+ 3093 2982
= 3324 3264
imp 3323 3325
imp 926 3326
+ 761 1061
= 3328 8
+ 3100 2991
= 3330 809
imp 3329 3331
imp 926 3332
all 3333
+ 777 1070
= 3335 8
+ 929 1735
= 3337 372
imp 3336 3338
imp 945 3339
all 3340
all 3341
+ 938 959
= 3343 372
imp 3115 3344
imp 945 3345
all 3346
all 3347
all 3348
spec 975 3082 988
spec 3349 2972 3350
spec 3342 57 3351
spec 3334 3082 3352
spec 3327 0 3353
mp 926 3354 994
+ 996 1230
= 3356 996
imp 1177 3357
imp 775 3358
= 3356 809
imp 1235 3360
imp 775 3361
all 3362
= 3356 372
imp 1235 3364
imp 814 3365
all 3366
all 3367
spec 1021 1 1022
spec 3368 57 3369
spec 3363 1 3370
spec 3359 8 3371
mp 775 3372 875
mp 1177 3373 1228
mp 3321 3355 3374
= 21 3137
imp 105 3376
imp 3136 3377
spec 3145 0 3146
spec 349 3083 3379
spec 3378 2973 3380
mp 3134 3381 3171
mp 3043 3382 3080
subst 3304 3319 3258 3375 3383
mp 3301 3318 3384
subst 3257 3259 2969 3300 3385
spec 353 11 613
subst 3254 3255 2969 3386 3387
mp 3230 3253 3388
= 1 2972
spec 2677 2972 2678
spec 2682 1 2683
mp 2690 3392 2696
mp 3390 3391 3393
mp 3229 3389 3394
subst 2967 3186 2969 3228 3395
subst 2967 2969 2959 3184 3396
mp 2964 2965 3397
intro 3398
mp 2927 2962 3399
= 2935 136
imp 3401 95
all 3402
imp 3403 95
imp 2901 3404
imp 211 3405
= 114 128
imp 3407 95
all 3408
imp 3409 95
= 2824 2817
imp 3411 95
all 3412
imp 3413 95
imp 109 3414
imp 3410 3415
all 3416
spec 144 8 2833
spec 3417 2908 3418
spec 3406 0 3419
mp 196 3420 613
mp 2894 3421 613
mp 2923 3400 3422
mp 2916 2917 3423
intro 3424
mp 2895 2910 3425
intro 3426
gen 3427
gen 3428
spec 2889 362 3429
spec 2882 237 3430
mp 2872 3431 613
mp 598 613 3432
mp 599 2868 3433
intro 3434
= 557 519
imp 3436 95
all 3437
imp 3438 95
= 11 2877
imp 3440 95
all 3441
imp 3442 95
imp 2876 3443
= 11 2883
imp 3445 95
all 3446
imp 3447 95
imp 196 3448
all 3449
s 2883
+ 3451 0
= 3452 8
imp 3453 95
all 3454
imp 3455 95
imp 3456 95
s 2896
+ 3458 0
= 3459 8
imp 3460 95
all 3461
imp 3462 95
imp 3463 95
= 11 2896
imp 3465 95
all 3466
imp 3467 95
imp 3464 3468
spec 343 2908 613
spec 3469 0 3470
+ 8 3451
+ 3472 0
= 3473 21
imp 3474 95
all 3475
imp 3476 95
= 2912 3472
imp 3478 95
all 3479
imp 3480 95
+ 20 3458
= 2929 3482
imp 3483 95
all 3484
imp 3485 95
+ 3482 0
= 3487 8
imp 3488 95
all 3489
imp 3490 95
imp 3491 2943
imp 3486 3492
s 2908
+ 0 3494
spec 2958 3495 2960
spec 3493 11 3496
+ 12 57
= 3498 3495
spec 3479 57 613
+ 2911 57
= 3501 0
s 57
+ 752 3503
+ 61 3504
= 0 3472
= 3472 0
+ 54 3504
+ 2973 3508
+ 2972 3504
= 3510 3504
+ 753 3503
+ 2978 3512
= 3513 3512
+ 54 3512
+ 2982 3515
+ 61 3512
= 3516 3517
imp 3514 3518
imp 775 3519
+ 754 3503
+ 1061 3521
= 3522 8
+ 54 3521
+ 2991 3524
= 3525 809
imp 3523 3526
imp 775 3527
all 3528
+ 776 3503
+ 1070 3530
= 3531 8
+ 54 3530
+ 1735 3533
= 3534 372
imp 3532 3535
imp 814 3536
all 3537
all 3538
spec 3015 3504 3016
spec 3539 57 3540
spec 3529 3504 3541
spec 3520 0 3542
mp 775 3543 875
+ 1 3503
= 3545 3503
+ 61 3503
+ 1230 3547
= 3548 3547
imp 3546 3549
imp 926 3550
= 3545 8
= 3548 809
imp 3552 3553
imp 926 3554
all 3555
= 3548 372
imp 3552 3557
imp 945 3558
all 3559
all 3560
spec 1251 3503 1252
spec 3561 57 3562
spec 3556 3503 3563
spec 3551 8 3564
mp 926 3565 994
spec 6 3503 613
mp 3546 3566 3567
mp 3511 3544 3568
= 3494 3508
= 3451 0
= 3472 3047
imp 3571 3572
imp 3045 3573
= 3458 0
= 3482 11
imp 3575 3576
imp 40 3577
all 3578
spec 350 3494 1453
spec 3579 2973 3580
spec 3574 3508 3581
mp 3043 3582 3080
+ 57 2908
+ 57 2883
= 3585 0
+ 3085 2974
+ 3084 2968
= 3588 3504
+ 3090 2979
= 3590 3512
+ 3094 2983
= 3592 3515
imp 3591 3593
imp 1177 3594
+ 767 755
= 3596 8
+ 3101 2992
= 3598 1189
imp 3597 3599
imp 1177 3600
all 3601
+ 781 785
= 3603 8
+ 1734 3000
= 3605 372
imp 3604 3606
imp 1194 3607
all 3608
all 3609
+ 1742 840
= 3611 372
imp 3283 3612
imp 1194 3613
all 3614
all 3615
all 3616
spec 1221 3084 1222
spec 3617 2968 3618
spec 3610 1 3619
spec 3602 3504 3620
spec 3595 0 3621
mp 1177 3622 1228
+ 57 57
= 3624 3503
+ 997 999
= 3626 3547
imp 3625 3627
imp 926 3628
= 3624 8
= 3626 809
imp 3630 3631
imp 926 3632
all 3633
= 3626 372
imp 3630 3635
imp 945 3636
all 3637
all 3638
spec 2269 57 2270
spec 3639 57 3640
spec 3634 3503 3641
spec 3629 8 3642
mp 926 3643 994
= 3624 0
s 774
= 3646 185
refl 3646
law 3648
subst 3647 774 57 875 3649
addS 57 1
law 3651
subst 3645 3646 3503 3650 3652
mp 3625 3644 3653
mp 3589 3623 3654
= 3585 3305
imp 3046 3656
imp 3303 3657
+ 57 2896
= 3659 11
imp 3051 3660
imp 1815 3661
all 3662
spec 1825 2908 1826
spec 3663 3085 3664
spec 3658 2974 3665
mp 3133 3666 3177
mp 3042 3667 3179
subst 3586 3587 3508 3655 3668
spec 353 2908 613
subst 3571 3584 3508 3669 3670
mp 3570 3583 3671
subst 3507 3509 3505 3569 3672
refl 3495
law 3674
subst 3506 3495 3505 3673 3675
+ 2969 3085
+ 2968 3084
= 3678 3504
+ 2979 3090
= 3680 3512
+ 2985 3094
= 3682 3517
imp 3681 3683
imp 775 3684
+ 755 767
= 3686 8
+ 3197 3101
= 3688 809
imp 3687 3689
imp 775 3690
all 3691
+ 785 781
= 3693 8
+ 932 1734
= 3695 372
imp 3694 3696
imp 814 3697
all 3698
all 3699
spec 3218 3084 3219
spec 3700 57 3701
spec 3692 3504 3702
spec 3685 0 3703
mp 775 3704 875
+ 999 997
= 3706 3547
imp 3625 3707
imp 775 3708
= 3706 809
imp 3630 3710
imp 775 3711
all 3712
= 3706 372
imp 3630 3714
imp 814 3715
all 3716
all 3717
spec 2090 57 2091
spec 3718 57 3719
spec 3713 3503 3720
spec 3709 8 3721
mp 775 3722 875
mp 3625 3723 3653
mp 3679 3705 3724
= 3501 3233
imp 1831 3726
imp 3232 3727
+ 2928 57
= 3729 11
imp 1831 3730
imp 3237 3731
all 3732
spec 3249 57 3250
spec 3733 2969 3734
spec 3728 3085 3735
mp 3230 3736 3388
mp 3133 3737 3177
subst 3502 3677 3505 3725 3738
subst 3502 3505 3495 3676 3739
mp 3499 3500 3740
intro 3741
mp 3481 3497 3742
= 3487 136
imp 3744 95
all 3745
imp 3746 95
imp 3463 3747
imp 211 3748
spec 3417 3494 3418
spec 3749 0 3750
mp 196 3751 613
mp 3456 3752 613
mp 3477 3743 3753
mp 2916 2917 3754
intro 3755
mp 3457 3471 3756
intro 3757
gen 3758
gen 3759
spec 3450 362 3760
spec 3444 128 3761
mp 3439 3762 613
mp 561 613 3763
mp 183 3435 3764
intro 3765
spec 3444 237 3761
mp 2872 3767 613
mp 548 613 3768
mp 444 3766 3769
intro 3770
= 221 2877
imp 3772 95
all 3773
imp 3774 95
imp 2876 3775
= 221 2883
imp 3777 95
all 3778
imp 3779 95
imp 196 3780
all 3781
= 2890 1
imp 3783 95
all 3784
imp 3785 95
imp 3786 95
spec 2907 1 2909
= 221 1
imp 3789 95
all 3790
imp 3791 95
spec 173 1 613
= 221 2896
imp 3794 95
all 3795
imp 3796 95
imp 2901 225
imp 3797 3798
imp 109 225
imp 471 3800
all 3801
spec 126 57 613
spec 3802 2908 3803
spec 3799 1 3804
+ 57 8
= 3806 2908
spec 3778 8 613
= 1615 0
= 0 2883
refl 2908
law 3811
subst 3810 2908 2974 3179 3812
+ 3085 3083
+ 3094 3093
= 3815 2983
imp 3263 3816
imp 1177 3817
+ 3101 3100
= 3819 1189
imp 3269 3820
imp 1177 3821
all 3822
+ 1734 929
= 3824 372
imp 3276 3825
imp 1194 3826
all 3827
all 3828
spec 3617 3082 3618
spec 3829 1 3830
spec 3823 2968 3831
spec 3818 0 3832
mp 1177 3833 1228
mp 3261 3834 3299
= 1615 3305
imp 281 3836
imp 3303 3837
= 1616 11
imp 1448 3839
imp 1815 3840
all 3841
spec 1825 8 1826
spec 3842 3085 3843
spec 3838 3083 3844
= 774 0
+ 3085 3185
+ 3084 2972
= 3848 3084
+ 3090 2978
= 3850 3090
+ 3094 3191
= 3852 3094
imp 3851 3853
imp 1177 3854
= 1730 8
+ 3101 3198
= 3857 1189
imp 3856 3858
imp 1177 3859
all 3860
= 1732 8
+ 1734 1180
= 3863 372
imp 3862 3864
imp 1194 3865
all 3866
all 3867
spec 3617 2972 3618
spec 3868 1 3869
spec 3861 3084 3870
spec 3855 0 3871
mp 1177 3872 1228
spec 1778 8 1800
mp 1177 3874 1228
mp 775 3875 875
mp 3849 3873 3876
= 774 3305
imp 2105 3878
imp 3303 3879
= 774 11
imp 2105 3881
imp 1815 3882
all 3883
spec 1825 1 1826
spec 3884 3085 3885
spec 3880 3185 3886
mp 3133 3887 3177
mp 3229 3888 3394
subst 3846 3847 3085 3877 3889
spec 353 1 613
subst 1831 774 3085 3890 3891
mp 3133 3845 3892
mp 3134 3893 3171
subst 3809 3814 2974 3835 3894
subst 3809 2974 2908 3813 3895
mp 3807 3808 3896
intro 3897
mp 3780 3805 3898
mp 3786 3899 613
mp 3792 3793 3900
intro 3901
mp 3787 3788 3902
intro 3903
gen 3904
gen 3905
spec 3782 362 3906
spec 3776 237 3907
mp 2872 3908 613
mp 524 613 3909
mp 533 3771 3910
intro 3911
mp 528 3912 3910
intro 3913
mp 612 613 3914
= 0 237
imp 3916 621
imp 627 3917
imp 3439 3918
= 28 636
imp 3920 95
all 3921
imp 3922 95
= 0 362
imp 3924 109
imp 641 3925
imp 3923 3926
all 3927
= 28 647
imp 3929 95
all 3930
imp 3931 95
imp 494 109
imp 652 3933
imp 3932 3934
all 3935
all 3936
imp 133 3933
imp 2816 3938
all 3939
all 3940
all 3941
imp 231 95
spec 343 0 613
spec 342 8 3944
+ 365 8
+ 3946 20
s 3947
+ 3948 0
= 3949 3947
imp 3950 95
all 3951
imp 3952 95
+ 2824 8
spec 173 3954 613
+ 20 128
+ 3956 113
+ 3957 9
+ 3958 0
= 3959 3947
imp 3960 95
all 3961
imp 3962 95
= 3949 3958
imp 3964 95
all 3965
imp 3966 95
+ 237 128
+ 3968 20
+ 3969 113
s 3970
+ 3971 0
+ 113 237
+ 3973 128
+ 3974 160
= 3972 3975
imp 3976 95
all 3977
imp 3978 95
+ 3975 0
= 3980 8
imp 3981 95
all 3982
imp 3983 95
= 3972 8
imp 3985 95
all 3986
imp 3987 95
imp 3984 3988
imp 3979 3989
+ 363 113
+ 3991 128
s 3992
+ 3993 0
= 3994 20
imp 3995 95
all 3996
imp 3997 95
= 3994 8
imp 3999 95
all 4000
imp 4001 95
imp 109 4002
imp 3998 4003
all 4004
+ 8 113
+ 4006 20
+ 4007 185
s 3954
spec 126 4009 613
spec 4005 4008 4010
spec 3990 3954 4011
+ 4009 1
= 4013 4008
spec 3965 1 613
+ 3948 1
= 4016 0
= 0 3958
= 3958 0
+ 54 2132
+ 61 1619
+ 4020 4021
+ 2132 1619
= 4023 757
+ 2138 1628
= 4025 787
+ 54 2138
+ 61 1628
+ 4027 4028
= 4029 792
imp 4026 4030
imp 926 4031
+ 2147 1640
= 4033 8
+ 54 2147
+ 61 1640
+ 4035 4036
= 4037 809
imp 4034 4038
imp 926 4039
all 4040
+ 2157 1653
= 4042 8
+ 54 2157
+ 61 1653
+ 4044 4045
= 4046 372
imp 4043 4047
imp 945 4048
all 4049
all 4050
+ 815 834
+ 796 4052
+ 4053 113
= 4054 8
+ 54 4053
+ 4056 959
= 4057 372
imp 4055 4058
imp 945 4059
all 4060
all 4061
all 4062
spec 975 2132 988
spec 4063 1619 4064
spec 4051 57 4065
spec 4041 757 4066
spec 4032 0 4067
mp 926 4068 994
+ 2131 1618
= 4070 756
+ 2137 1627
= 4072 786
+ 2184 1689
= 4074 884
imp 4073 4075
imp 775 4076
+ 2146 1639
= 4078 8
+ 2191 1697
= 4080 809
imp 4079 4081
imp 775 4082
all 4083
+ 2156 1652
= 4085 8
+ 2199 1706
= 4087 372
imp 4086 4088
imp 814 4089
all 4090
all 4091
+ 4052 113
= 4093 8
+ 61 4052
+ 4095 840
= 4096 372
imp 4094 4097
imp 814 4098
all 4099
all 4100
all 4101
spec 856 2131 869
spec 4102 1618 4103
spec 4092 57 4104
spec 4084 756 4105
spec 4077 8 4106
mp 775 4107 875
+ 2223 1734
= 4109 932
imp 928 4110
imp 775 4111
+ 2230 1742
= 4113 809
imp 937 4114
imp 775 4115
all 4116
+ 2238 1751
= 4118 372
imp 947 4119
imp 814 4120
all 4121
all 4122
+ 61 834
+ 4124 840
= 4125 372
imp 957 4126
imp 814 4127
all 4128
all 4129
all 4130
spec 856 761 869
spec 4131 767 4132
spec 4123 57 4133
spec 4117 755 4134
spec 4112 20 4135
mp 775 4136 875
mp 924 4137 1028
mp 4071 4108 4138
mp 4024 4069 4139
= 185 4021
= 4007 4020
+ 765 2138
= 3957 4143
= 9 0
+ 4143 0
= 3958 4146
imp 4145 4147
imp 4144 4148
= 3974 8
= 160 0
= 3975 11
imp 4151 4152
imp 4150 4153
all 4154
+ 128 362
+ 4156 237
= 4157 8
+ 4157 20
= 4159 11
imp 281 4160
imp 4158 4161
all 4162
all 4163
spec 351 4007 613
spec 4164 185 4165
spec 4155 4020 4166
spec 4149 4021 4167
= 3957 0
+ 54 763
+ 4170 1623
+ 763 1622
= 4172 2132
+ 779 1630
= 4174 2138
+ 54 779
+ 4176 1634
= 4177 4027
imp 4175 4178
imp 1177 4179
+ 799 1642
= 4181 8
+ 54 799
+ 4183 1646
= 4184 1189
imp 4182 4185
imp 1177 4186
all 4187
+ 818 1655
= 4189 8
+ 54 818
+ 4191 1659
= 4192 372
imp 4190 4193
imp 1194 4194
all 4195
all 4196
+ 54 836
+ 4198 840
= 4199 372
imp 838 4200
imp 1194 4201
all 4202
all 4203
all 4204
spec 1221 763 1222
spec 4205 1622 4206
spec 4197 1 4207
spec 4188 2132 4208
spec 4180 0 4209
mp 1177 4210 1228
+ 762 1621
= 4212 2131
+ 778 1629
= 4214 2137
+ 881 1690
= 4216 2184
imp 4215 4217
imp 775 4218
+ 798 1641
= 4220 8
+ 890 1698
= 4222 809
imp 4221 4223
imp 775 4224
all 4225
+ 817 1654
= 4227 8
+ 899 1707
= 4229 372
imp 4228 4230
imp 814 4231
all 4232
all 4233
spec 916 1621 917
spec 4234 57 4235
spec 4226 2131 4236
spec 4219 8 4237
mp 775 4238 875
= 3328 761
= 3335 777
= 3337 2223
imp 4241 4242
imp 926 4243
+ 797 1082
= 4245 8
+ 938 1743
= 4247 809
imp 4246 4248
imp 926 4249
all 4250
+ 816 1095
= 4252 8
+ 948 1752
= 4254 372
imp 4253 4255
imp 945 4256
all 4257
all 4258
spec 966 1061 989
spec 4259 57 4260
spec 4251 761 4261
spec 4244 20 4262
mp 926 4263 994
spec 3359 113 3371
mp 775 4265 875
mp 1177 4266 1228
mp 4240 4264 4267
mp 4213 4239 4268
mp 4173 4211 4269
= 4006 4170
+ 765 779
= 3956 4272
+ 4272 0
= 3957 4274
imp 1448 4275
imp 4273 4276
= 3973 8
= 3974 11
imp 1266 4279
imp 4278 4280
all 4281
= 4156 8
+ 4156 20
= 4284 11
imp 281 4285
imp 4283 4286
all 4287
all 4288
spec 351 4006 613
spec 4289 20 4290
spec 4282 4170 4291
spec 4277 1623 4292
= 3956 0
+ 1291 1066
+ 1299 1077
= 4296 4176
imp 1075 4297
imp 1177 4298
+ 1308 1089
= 4300 1189
imp 1087 4301
imp 1177 4302
all 4303
+ 1318 1102
= 4305 372
imp 1100 4306
imp 1194 4307
all 4308
all 4309
+ 54 1112
+ 4311 840
= 4312 372
imp 1114 4313
imp 1194 4314
all 4315
all 4316
all 4317
spec 1221 1063 1222
spec 4318 1065 4319
spec 4310 1 4320
spec 4304 763 4321
spec 4299 0 4322
mp 1177 4323 1228
mp 1069 4324 1260
= 20 1516
+ 1516 0
= 3956 4327
imp 1266 4328
imp 4326 4329
= 3973 11
imp 1272 4331
imp 280 4332
all 4333
spec 3145 113 3146
spec 4334 1291 4335
spec 4330 1066 4336
mp 1440 4337 1552
mp 1262 4338 1611
subst 4294 4295 4170 4325 4339
mp 4271 4293 4340
mp 1807 4341 1924
subst 4169 4171 4020 4270 4342
mp 4142 4168 4343
= 3806 0
+ 1620 1290
+ 1619 1289
= 4347 1619
+ 1628 1295
= 4349 1628
+ 1633 1298
= 4351 4028
imp 4350 4352
imp 926 4353
+ 1640 1304
= 4355 8
+ 1645 1307
= 4357 809
imp 4356 4358
imp 926 4359
all 4360
+ 1653 1314
= 4362 8
+ 1658 1317
= 4364 372
imp 4363 4365
imp 945 4366
all 4367
all 4368
spec 2173 1289 2174
spec 4369 57 4370
spec 4361 1619 4371
spec 4354 0 4372
mp 926 4373 994
+ 1618 1062
= 4375 1618
+ 1627 1071
= 4377 1627
+ 1689 1346
= 4379 1689
imp 4378 4380
imp 1177 4381
+ 1639 1083
= 4383 8
+ 1697 1353
= 4385 1189
imp 4384 4386
imp 1177 4387
all 4388
+ 1652 1096
= 4390 8
+ 1706 1361
= 4392 372
imp 4391 4393
imp 1194 4394
all 4395
all 4396
spec 1723 1062 1724
spec 4397 1 4398
spec 4389 1618 4399
spec 4382 8 4400
mp 1177 4401 1228
= 3863 1734
imp 1733 4403
imp 1177 4404
+ 1742 1187
= 4406 1189
imp 1741 4407
imp 1177 4408
all 4409
+ 1751 1197
= 4411 372
imp 1750 4412
imp 1194 4413
all 4414
all 4415
+ 1761 840
= 4417 372
imp 1760 4418
imp 1194 4419
all 4420
all 4421
all 4422
spec 1221 767 1222
spec 4423 1061 4424
spec 4416 1 4425
spec 4410 767 4426
spec 4405 20 4427
mp 1177 4428 1228
mp 1731 4429 1803
mp 4376 4402 4430
mp 4348 4374 4431
= 3806 1811
imp 105 4433
imp 1810 4434
spec 1825 0 1826
spec 1824 1620 4436
spec 4435 1290 4437
mp 1808 4438 1873
mp 1441 4439 1514
subst 4345 4346 4021 4432 4440
spec 353 0 613
subst 4145 221 4021 4441 4442
mp 4141 4344 4443
subst 4019 4022 758 4140 4444
refl 4008
law 4446
subst 4018 4008 758 4445 4447
= 4009 758
= 3948 2103
= 4016 2106
imp 2105 4451
imp 4450 4452
= 3971 8
+ 3971 1
= 4455 11
imp 2105 4456
imp 4454 4457
all 4458
= 3993 8
+ 3993 20
= 4461 11
imp 281 4462
imp 4460 4463
all 4464
all 4465
spec 351 4009 613
spec 4466 1 4467
spec 4459 758 4468
spec 4453 1934 4469
= 3948 0
+ 57 3954
+ 57 3947
= 4473 0
= 3954 2133
= 3947 0
= 4473 1811
imp 4476 4477
imp 1810 4478
= 3970 0
+ 57 3970
= 4481 11
imp 4480 4482
imp 1815 4483
all 4484
spec 1825 3954 1826
spec 4485 1620 4486
spec 4479 2133 4487
mp 1808 4488 1873
+ 765 2131
+ 61 4490
+ 4491 1291
+ 4490 1063
= 4493 2132
+ 355 2137
+ 4495 1072
= 4496 2138
+ 61 4495
+ 4498 1299
= 4499 2141
imp 4497 4500
imp 775 4501
+ 766 2146
+ 4503 1084
= 4504 8
+ 61 4503
+ 4506 1308
= 4507 809
imp 4505 4508
imp 775 4509
all 4510
+ 780 2156
+ 4512 1097
= 4513 8
+ 61 4512
+ 4515 1318
= 4516 372
imp 4514 4517
imp 814 4518
all 4519
all 4520
+ 800 4052
+ 4522 113
= 4523 8
+ 61 4522
+ 4525 840
= 4526 372
imp 4524 4527
imp 814 4528
all 4529
all 4530
all 4531
spec 856 4490 869
spec 4532 1063 4533
spec 4521 57 4534
spec 4511 2132 4535
spec 4502 0 4536
mp 775 4537 875
+ 2131 1062
= 4539 2131
+ 2137 1071
= 4541 2137
+ 54 2137
+ 4543 1133
= 4544 2184
imp 4542 4545
imp 926 4546
+ 2146 1083
= 4548 8
+ 54 2146
+ 4550 1141
= 4551 809
imp 4549 4552
imp 926 4553
all 4554
+ 2156 1096
= 4556 8
+ 54 2156
+ 4558 1150
= 4559 372
imp 4557 4560
imp 945 4561
all 4562
all 4563
+ 54 4052
+ 4565 959
= 4566 372
imp 4094 4567
imp 945 4568
all 4569
all 4570
all 4571
spec 975 2131 988
spec 4572 1062 4573
spec 4564 57 4574
spec 4555 2131 4575
spec 4547 8 4576
mp 926 4577 994
+ 2223 1180
= 4579 2223
imp 4241 4580
imp 775 4581
+ 2230 1187
= 4583 809
imp 4246 4584
imp 775 4585
all 4586
+ 2238 1197
= 4588 372
imp 4253 4589
imp 814 4590
all 4591
all 4592
spec 4131 1061 4132
spec 4593 57 4594
spec 4587 761 4595
spec 4582 20 4596
mp 775 4597 875
mp 4240 4598 4267
mp 4540 4578 4599
mp 4494 4538 4600
= 2824 4491
+ 752 4495
= 3946 4603
+ 4603 0
= 3947 4605
imp 281 4606
imp 4604 4607
= 3969 8
= 3970 11
imp 1448 4610
imp 4609 4611
all 4612
= 3991 8
+ 3991 20
= 4615 11
imp 281 4616
imp 4614 4617
all 4618
all 4619
spec 351 2824 613
spec 4620 8 4621
spec 4613 4491 4622
spec 4608 1291 4623
= 3946 0
+ 54 4490
+ 4626 1290
+ 4490 1289
= 4628 4490
+ 4495 1295
= 4630 4495
+ 54 4495
+ 4632 1298
= 4633 4498
imp 4631 4634
imp 926 4635
+ 4503 1304
= 4637 8
+ 54 4503
+ 4639 1307
= 4640 809
imp 4638 4641
imp 926 4642
all 4643
+ 4512 1314
= 4645 8
+ 54 4512
+ 4647 1317
= 4648 372
imp 4646 4649
imp 945 4650
all 4651
all 4652
+ 54 4522
+ 4654 959
= 4655 372
imp 4524 4656
imp 945 4657
all 4658
all 4659
all 4660
spec 975 4490 988
spec 4661 1289 4662
spec 4653 57 4663
spec 4644 4490 4664
spec 4636 0 4665
mp 926 4666 994
+ 4543 1346
= 4668 4543
imp 4542 4669
imp 1177 4670
+ 4550 1353
= 4672 1189
imp 4549 4673
imp 1177 4674
all 4675
+ 4558 1361
= 4677 372
imp 4557 4678
imp 1194 4679
all 4680
all 4681
+ 4565 840
= 4683 372
imp 4094 4684
imp 1194 4685
all 4686
all 4687
all 4688
spec 1221 2131 1222
spec 4689 1062 4690
spec 4682 1 4691
spec 4676 2131 4692
spec 4671 8 4693
mp 1177 4694 1228
mp 4540 4695 4599
mp 4629 4667 4696
= 345 4626
+ 765 4495
= 365 4699
+ 4699 0
= 3946 4701
imp 105 4702
imp 4700 4703
= 3968 8
= 3969 11
imp 281 4706
imp 4705 4707
all 4708
= 363 8
+ 363 20
= 4711 11
imp 281 4712
imp 4710 4713
all 4714
all 4715
spec 351 345 613
spec 4716 0 4717
spec 4709 4626 4718
spec 4704 1290 4719
= 365 0
+ 1066 1623
+ 1065 1622
= 4723 4490
+ 1073 1630
= 4725 4495
+ 1077 1634
= 4727 4632
imp 4726 4728
imp 1177 4729
+ 1085 1642
= 4731 8
+ 1089 1646
= 4733 1189
imp 4732 4734
imp 1177 4735
all 4736
+ 1098 1655
= 4738 8
+ 1102 1659
= 4740 372
imp 4739 4741
imp 1194 4742
all 4743
all 4744
+ 800 835
+ 4746 113
= 4747 8
+ 54 4746
+ 4749 840
= 4750 372
imp 4748 4751
imp 1194 4752
all 4753
all 4754
all 4755
spec 1221 1065 1222
spec 4756 1622 4757
spec 4745 1 4758
spec 4737 4490 4759
spec 4730 0 4760
mp 1177 4761 1228
+ 1134 1690
= 4763 4543
imp 4215 4764
imp 1177 4765
+ 1142 1698
= 4767 1189
imp 4221 4768
imp 1177 4769
all 4770
+ 1151 1707
= 4772 372
imp 4228 4773
imp 1194 4774
all 4775
all 4776
+ 54 835
+ 4778 840
= 4779 372
imp 908 4780
imp 1194 4781
all 4782
all 4783
all 4784
spec 1221 762 1222
spec 4785 1621 4786
spec 4777 1 4787
spec 4771 2131 4788
spec 4766 8 4789
mp 1177 4790 1228
mp 4213 4791 4268
mp 4724 4762 4792
= 128 1556
+ 1556 0
= 365 4795
imp 1448 4796
imp 4794 4797
= 3968 11
imp 1266 4799
imp 2650 4800
all 4801
= 362 8
+ 362 20
= 4804 11
imp 281 4805
imp 4803 4806
all 4807
all 4808
spec 351 113 613
spec 4809 20 4810
spec 4802 1066 4811
spec 4798 1623 4812
mp 1262 4813 1611
mp 1807 4814 1924
subst 4721 4722 4626 4793 4815
mp 4698 4720 4816
mp 1441 4817 1514
subst 4625 4627 4491 4697 4818
mp 4602 4624 4819
mp 1440 4820 1552
subst 4476 4492 2133 4601 4821
mp 4475 4489 4822
subst 4474 2134 758 2279 4823
spec 353 3954 613
subst 4471 4472 758 4824 4825
mp 4449 4470 4826
mp 2101 4827 2700
subst 4017 1935 758 2100 4828
subst 4017 758 4008 4448 4829
mp 4014 4015 4830
intro 4831
mp 3967 4012 4832
+ 3957 0
= 4834 3946
imp 4835 95
all 4836
imp 4837 95
+ 3974 0
= 4839 3969
imp 4840 95
all 4841
imp 4842 95
+ 3969 8
= 3980 4844
imp 4845 95
all 4846
imp 4847 95
imp 178 4848
imp 4843 4849
+ 4157 0
= 4851 3991
imp 4852 95
all 4853
imp 4854 95
+ 4159 0
+ 3991 8
= 4856 4857
imp 4858 95
all 4859
imp 4860 95
imp 109 4861
imp 4855 4862
all 4863
+ 237 519
+ 4865 362
+ 4866 0
= 4867 113
imp 4868 95
all 4869
imp 4870 95
+ 4866 20
+ 4872 0
= 4873 136
imp 4874 95
all 4875
imp 4876 95
imp 109 4877
imp 4871 4878
all 4879
all 4880
spec 145 4007 613
spec 4881 2824 4882
spec 4864 185 4883
spec 4850 8 4884
+ 3956 0
= 4886 365
imp 4887 95
all 4888
imp 4889 95
+ 3973 0
= 4891 3968
imp 4892 95
all 4893
imp 4894 95
= 129 8
imp 4896 95
all 4897
imp 4898 95
+ 3968 8
= 4839 4900
imp 4901 95
all 4902
imp 4903 95
imp 4899 4904
imp 4895 4905
+ 4156 0
= 4907 363
imp 4908 95
all 4909
imp 4910 95
+ 4284 0
+ 363 8
= 4912 4913
imp 4914 95
all 4915
imp 4916 95
imp 109 4917
imp 4911 4918
all 4919
+ 4865 0
= 4921 113
imp 4922 95
all 4923
imp 4924 95
+ 4865 20
+ 4926 0
= 4927 136
imp 4928 95
all 4929
imp 4930 95
imp 109 4931
imp 4925 4932
all 4933
all 4934
spec 145 4006 613
spec 4935 345 4936
spec 4920 20 4937
spec 4906 0 4938
= 4891 2825
imp 4940 95
all 4941
imp 4942 95
imp 621 4943
imp 586 4944
+ 362 8
= 135 4946
imp 4947 95
all 4948
imp 4949 95
imp 109 4950
imp 582 4951
all 4952
= 557 113
imp 4954 95
all 4955
imp 4956 95
+ 2651 0
= 4958 136
imp 4959 95
all 4960
imp 4961 95
imp 109 4962
imp 4957 4963
all 4964
all 4965
spec 145 8 613
spec 4966 113 4967
spec 4953 113 4968
spec 4945 20 4969
mp 2816 4970 613
mp 133 4971 613
mp 4890 4939 4972
imp 1448 4899
spec 111 20 613
spec 4974 0 4975
= 0 8
refl 0
law 4978
subst 4977 0 20 613 4979
mp 281 4976 4980
mp 122 4973 4981
mp 4838 4885 4982
mp 231 4983 613
mp 3963 4833 4984
mp 3953 3955 4985
intro 4986
mp 3943 3945 4987
intro 4988
intro 4989
intro 4990
gen 4991
gen 4992
gen 4993
gen 4994
spec 3942 237 4995
spec 3937 128 4996
spec 3928 113 4997
spec 3919 20 4998
mp 582 4999 613
mp 610 5000 613
mp 605 5001 613
intro 5002
spec 2882 128 3430
mp 3439 5004 613
mp 604 613 5005
mp 605 5003 5006
intro 5007
mp 599 5008 3433
intro 5009
mp 183 5010 3764
intro 5011
mp 444 5012 3769
intro 5013
mp 533 5014 3910
intro 5015
mp 528 5016 3910
intro 5017
mp 611 3915 5018
intro 5019
intro 5020
= 540 1
= 128 128
imp 5022 5023
* 520 0
+ 5025 237
= 5026 237
imp 5027 95
all 5028
imp 5029 95
imp 5030 95
imp 604 5031
imp 5032 95
imp 524 5033
imp 5034 95
imp 5024 5035
imp 5036 95
imp 5022 605
+ 5025 113
= 5039 237
imp 5040 95
all 5041
imp 5042 95
imp 5043 95
imp 533 5044
imp 5045 95
imp 524 5046
imp 5047 95
imp 5038 5048
imp 5049 95
= 520 1
imp 5051 599
= 236 2877
imp 5053 95
all 5054
imp 5055 95
* 2877 0
+ 5057 128
= 5058 362
imp 5059 95
all 5060
imp 5061 95
imp 5062 95
imp 5056 5063
imp 5064 95
imp 3775 5065
imp 5066 95
imp 5052 5067
imp 5068 95
imp 5051 3916
+ 5057 8
= 5071 362
imp 5072 95
all 5073
imp 5074 95
imp 5075 95
imp 2881 5076
imp 5077 95
imp 3775 5078
imp 5079 95
imp 5070 5080
imp 5081 95
imp 5082 1448
imp 5069 5083
= 2877 1
= 8 362
imp 5085 5086
+ 647 57
= 221 5088
imp 5089 95
all 5090
imp 5091 95
= 161 5088
imp 5093 95
all 5094
imp 5095 95
* 5088 0
+ 5097 20
= 5098 519
imp 5099 95
all 5100
imp 5101 95
imp 5102 95
imp 5096 5103
imp 5104 95
imp 5092 5105
imp 5106 95
imp 5087 5107
imp 5108 95
imp 5085 3924
= 10 5088
imp 5111 95
all 5112
imp 5113 95
+ 5097 8
= 5115 519
imp 5116 95
all 5117
imp 5118 95
imp 5119 95
imp 5114 5120
imp 5121 95
imp 5092 5122
imp 5123 95
imp 5110 5124
imp 5125 95
imp 5126 105
imp 5109 5127
all 5128
imp 293 635
= 305 636
imp 5131 95
all 5132
imp 5133 95
imp 5134 95
imp 303 5135
imp 5136 95
imp 299 5137
imp 5138 95
imp 5130 5139
imp 5140 95
= 0 519
imp 293 5142
= 323 636
imp 5144 95
all 5145
imp 5146 95
imp 5147 95
imp 322 5148
imp 5149 95
imp 299 5150
imp 5151 95
imp 5143 5152
imp 5153 95
imp 5154 105
imp 5141 5155
all 5156
all 5157
spec 339 128 613
spec 5158 540 5159
spec 5129 20 5160
spec 5084 128 5161
mp 5050 5162 613
refl 128
law 5164
intro 5165
mp 5024 613 5166
mp 604 613 613
* 540 1
+ 5169 128
= 5170 128
spec 5028 1 613
* 520 1
+ 5173 237
= 5174 0
+ 1 128
spec 6 128 613
+ 0 237
= 5174 5178
= 5173 0
+ 57 362
* 5181 1
mul0 5181
law 5183
= 5173 51
+ 0 519
= 623 5186
spec 18 362 613
spec 5187 57 5188
refl 5169
law 5190
subst 5185 540 5181 5189 5191
subst 5180 5182 1 5184 5192
refl 5170
law 5194
subst 5179 5169 1 5193 5195
subst 5175 5176 128 5177 5196
mp 5171 5172 5197
intro 5198
mp 5030 5168 5199
intro 5200
intro 5201
mp 5034 5167 5202
intro 5203
mp 5037 5163 5204
intro 5205
mp 606 5021 5206
intro 5207
= 237 237
imp 5022 5209
+ 5025 362
= 5211 362
imp 5212 95
all 5213
imp 5214 95
imp 5215 95
imp 598 5216
imp 5217 95
imp 524 5218
imp 5219 95
imp 5210 5220
imp 5221 95
imp 5022 599
+ 5025 128
= 5224 362
imp 5225 95
all 5226
imp 5227 95
imp 5228 95
imp 528 5229
imp 5230 95
imp 524 5231
imp 5232 95
imp 5223 5233
imp 5234 95
imp 5051 622
= 572 2877
imp 5237 95
all 5238
imp 5239 95
+ 5057 237
= 5241 519
imp 5242 95
all 5243
imp 5244 95
imp 5245 95
imp 5240 5246
imp 5247 95
imp 3775 5248
imp 5249 95
imp 5236 5250
imp 5251 95
imp 5051 3924
= 5071 519
imp 5254 95
all 5255
imp 5256 95
imp 5257 95
imp 2881 5258
imp 5259 95
imp 3775 5260
imp 5261 95
imp 5253 5262
imp 5263 95
imp 5264 1266
imp 5252 5265
imp 5085 635
= 5098 636
imp 5268 95
all 5269
imp 5270 95
imp 5271 95
imp 5096 5272
imp 5273 95
imp 5092 5274
imp 5275 95
imp 5267 5276
imp 5277 95
imp 5085 5142
= 5115 636
imp 5280 95
all 5281
imp 5282 95
imp 5283 95
imp 5114 5284
imp 5285 95
imp 5092 5286
imp 5287 95
imp 5279 5288
imp 5289 95
imp 5290 105
imp 5278 5291
all 5292
imp 293 646
= 305 647
imp 5295 95
all 5296
imp 5297 95
imp 5298 95
imp 303 5299
imp 5300 95
imp 299 5301
imp 5302 95
imp 5294 5303
imp 5304 95
= 0 636
imp 293 5306
= 323 647
imp 5308 95
all 5309
imp 5310 95
imp 5311 95
imp 322 5312
imp 5313 95
imp 299 5314
imp 5315 95
imp 5307 5316
imp 5317 95
imp 5318 105
imp 5305 5319
all 5320
all 5321
spec 339 237 613
spec 5322 540 5323
spec 5293 113 5324
spec 5266 237 5325
mp 5235 5326 613
refl 237
law 5328
intro 5329
mp 5210 613 5330
mp 598 613 613
+ 5169 237
= 5333 237
spec 5213 1 613
+ 5173 362
= 5336 0
spec 6 237 613
+ 0 362
= 5336 5339
refl 5333
law 5341
subst 5340 5169 1 5193 5342
subst 5337 976 237 5338 5343
mp 5334 5335 5344
intro 5345
mp 5215 5332 5346
intro 5347
intro 5348
mp 5219 5331 5349
intro 5350
mp 5222 5327 5351
intro 5352
mp 600 5208 5353
intro 5354
imp 562 95
imp 556 5356
imp 5357 95
+ 2877 0
= 5359 362
imp 5360 95
all 5361
imp 5362 95
imp 5363 550
= 544 2877
imp 5365 95
all 5366
imp 5367 95
imp 5368 183
imp 5369 95
imp 5364 5370
imp 5371 95
imp 5372 617
= 28 519
imp 5374 95
all 5375
imp 5376 95
imp 5377 614
= 623 20
imp 5379 95
all 5380
imp 5381 95
imp 5382 183
imp 5383 95
imp 5378 5384
imp 5385 95
imp 5386 634
all 5387
spec 517 128 613
spec 5388 540 5389
spec 5373 0 5390
mp 5358 5391 613
mp 594 5355 5392
intro 5393
imp 549 95
imp 543 5395
imp 5396 95
= 5359 519
imp 5398 95
all 5399
imp 5400 95
imp 5401 536
= 623 2877
imp 5403 95
all 5404
imp 5405 95
imp 5406 183
imp 5407 95
imp 5402 5408
imp 5409 95
imp 5410 634
imp 3923 631
= 637 20
imp 5413 95
all 5414
imp 5415 95
imp 5416 183
imp 5417 95
imp 5412 5418
imp 5419 95
imp 5420 2876
all 5421
spec 517 237 613
spec 5422 540 5423
spec 5411 8 5424
mp 5397 5425 613
mp 590 5394 5426
intro 5427
imp 5082 617
imp 444 3924
= 372 519
imp 5431 95
all 5432
imp 5433 95
imp 5434 95
imp 231 5435
imp 5436 95
imp 471 5437
imp 5438 95
imp 5430 5439
imp 5440 95
imp 5441 634
all 5442
spec 513 128 613
spec 5443 540 5444
spec 5429 20 5445
mp 5050 5446 613
mp 586 5428 5447
intro 5448
imp 5264 634
imp 444 5142
= 372 636
imp 5452 95
all 5453
imp 5454 95
imp 5455 95
imp 231 5456
imp 5457 95
imp 471 5458
imp 5459 95
imp 5451 5460
imp 5461 95
imp 5462 2876
all 5463
spec 513 237 613
spec 5464 540 5465
spec 5450 113 5466
mp 5235 5467 613
mp 582 5449 5468
intro 5469
= 0 128
imp 5022 5471
= 10 520
imp 5473 95
all 5474
imp 5475 95
+ 5025 8
= 5477 237
imp 5478 95
all 5479
imp 5480 95
imp 5481 95
imp 5476 5482
imp 5483 95
imp 524 5484
imp 5485 95
imp 5472 5486
imp 5487 95
spec 5084 0 5161
mp 5050 5489 613
imp 5085 4977
all 5491
= 2883 1
imp 5493 4977
all 5494
all 5495
spec 206 0 613
spec 205 8 5497
= 259 8
imp 5499 95
all 5500
imp 5501 95
imp 5502 95
imp 5503 510
spec 343 8 613
spec 5504 0 5505
= 2897 1
imp 5507 95
all 5508
imp 5509 95
+ 128 57
= 221 5511
imp 5512 95
all 5513
imp 5514 95
+ 5511 0
= 5516 8
imp 5517 95
all 5518
imp 5519 95
imp 5520 225
imp 5515 5521
spec 3802 2883 3803
spec 5522 1 5523
= 1615 2883
spec 3795 20 613
+ 765 2979
+ 54 5527
= 0 2896
+ 54 3135
+ 54 3302
+ 5530 5531
+ 3135 3302
= 5533 5527
+ 762 1618
+ 355 755
= 5535 5536
+ 54 762
+ 54 1618
+ 5538 5539
+ 54 5536
= 5540 5541
imp 5537 5542
imp 1177 5543
+ 778 1627
= 5545 8
+ 1134 1689
= 5547 1189
imp 5546 5548
imp 1177 5549
all 5550
+ 798 1639
= 5552 8
+ 1142 1697
= 5554 372
imp 5553 5555
imp 1194 5556
all 5557
all 5558
+ 817 113
= 5560 8
+ 1151 840
= 5562 372
imp 5561 5563
imp 1194 5564
all 5565
all 5566
all 5567
spec 1221 3135 1222
spec 5568 3302 5569
spec 5559 1 5570
spec 5551 5527 5571
spec 5544 0 5572
mp 1177 5573 1228
= 3102 2992
imp 924 5575
imp 1177 5576
= 3108 1189
imp 3107 5578
imp 1177 5579
all 5580
+ 938 1742
= 5582 372
imp 937 5583
imp 1194 5584
all 5585
all 5586
+ 816 113
= 5588 8
+ 948 840
= 5590 372
imp 5589 5591
imp 1194 5592
all 5593
all 5594
all 5595
spec 1221 3089 1222
spec 5596 3090 5597
spec 5587 1 5598
spec 5581 2979 5599
spec 5577 8 5600
mp 1177 5601 1228
spec 1002 20 1025
mp 775 5603 875
mp 926 5604 994
mp 3092 5602 5605
mp 5534 5574 5606
= 57 5531
= 20 5530
= 113 1065
+ 1065 0
= 2896 5611
imp 1831 5612
imp 5610 5613
= 5511 11
imp 1831 5615
imp 2645 5616
all 5617
spec 2656 57 2657
spec 5618 5530 5619
spec 5614 5531 5620
= 0 1065
= 1065 0
+ 1 3135
= 1564 5
= 762 0
= 1568 5
= 761 0
= 761 2
refl 3089
law 5630
subst 5629 753 20 1898 5631
subst 5628 1888 20 1890 5632
refl 3153
law 5634
subst 5627 3089 20 5633 5635
+ 0 761
= 762 5637
refl 3135
law 5639
subst 5638 765 1 1497 5640
subst 5626 3153 1878 5636 5641
subst 5626 1878 20 1879 5642
refl 5624
law 5644
subst 5625 3135 20 5643 5645
+ 0 762
= 1065 5647
refl 5530
law 5649
subst 5648 54 1 1546 5650
subst 5623 5624 1878 5646 5651
subst 5623 1878 20 1879 5652
subst 5622 5530 20 5653 5650
mp 5609 5621 5654
spec 1834 3302 1836
= 57 3090
spec 1840 3090 1846
spec 1850 57 1856
mp 1858 5659 1869
mp 5657 5658 5660
mp 3303 5656 5661
mp 5608 5655 5662
subst 3051 5532 5528 5607 5663
refl 2883
law 5665
subst 5529 2883 5528 5664 5666
+ 5531 5530
+ 3302 3135
= 5669 5527
+ 1618 762
= 5671 5536
+ 5539 5538
= 5673 5541
imp 5672 5674
imp 1177 5675
+ 1627 778
= 5677 8
+ 1689 1134
= 5679 1189
imp 5678 5680
imp 1177 5681
all 5682
+ 1639 798
= 5684 8
+ 1697 1142
= 5686 372
imp 5685 5687
imp 1194 5688
all 5689
all 5690
+ 1652 113
= 5692 8
+ 1706 840
= 5694 372
imp 5693 5695
imp 1194 5696
all 5697
all 5698
all 5699
spec 1221 3302 1222
spec 5700 3135 5701
spec 5691 1 5702
spec 5683 5527 5703
spec 5676 0 5704
mp 1177 5705 1228
= 3819 2992
imp 2220 5707
imp 1177 5708
= 3824 1189
imp 3276 5710
imp 1177 5711
all 5712
+ 1742 938
= 5714 372
imp 2229 5715
imp 1194 5716
all 5717
all 5718
+ 820 113
= 5720 8
+ 1751 840
= 5722 372
imp 5721 5723
imp 1194 5724
all 5725
all 5726
all 5727
spec 1221 3090 1222
spec 5728 3089 5729
spec 5719 1 5730
spec 5713 2979 5731
spec 5709 8 5732
mp 1177 5733 1228
spec 2253 20 2273
mp 926 5735 994
mp 775 5736 875
mp 3263 5734 5737
mp 5670 5706 5738
+ 1619 0
= 1616 5740
imp 1448 5741
imp 1830 5742
spec 1820 5531 1827
spec 5743 5530 5744
+ 765 2978
+ 54 5746
+ 5531 5747
+ 3302 5746
= 5749 3302
+ 54 1062
+ 5539 5751
= 5752 5539
imp 4376 5753
imp 1177 5754
= 4377 8
= 4379 1189
imp 5756 5757
imp 1177 5758
all 5759
= 4385 372
imp 4384 5761
imp 1194 5762
all 5763
all 5764
spec 5700 5746 5701
spec 5765 1 5766
spec 5760 3302 5767
spec 5755 0 5768
mp 1177 5769 1228
= 3857 3101
imp 1731 5771
imp 1177 5772
= 3863 1189
imp 3862 5774
imp 1177 5775
all 5776
= 4406 372
imp 1741 5778
imp 1194 5779
all 5780
all 5781
spec 5728 2978 5729
spec 5782 1 5783
spec 5777 3090 5784
spec 5773 8 5785
mp 1177 5786 1228
spec 1778 20 1800
mp 1177 5788 1228
mp 775 5789 875
mp 3851 5787 5790
mp 5750 5770 5791
= 1 5747
= 774 5740
imp 2105 5794
imp 1830 5795
spec 3884 5531 3885
spec 5796 5747 5797
mp 5608 5798 5662
= 1 5746
spec 2677 5746 2678
= 1 2978
spec 2682 2978 2683
spec 2687 1 2688
mp 2690 5804 2696
mp 5802 5803 5805
mp 5800 5801 5806
mp 5793 5799 5807
subst 3846 5748 5531 5792 5808
subst 1831 774 5531 5809 3891
mp 5608 5745 5810
mp 5609 5811 5654
subst 1617 5668 5528 5739 5812
subst 1617 5528 2883 5667 5813
mp 5525 5526 5814
intro 5815
mp 3797 5524 5816
imp 3051 5520
spec 111 2883 613
spec 5818 1 5819
mp 5493 5820 613
mp 5510 5817 5821
mp 3792 3793 5822
intro 5823
mp 341 5506 5824
mp 196 5498 5825
mp 3943 3945 5824
mp 109 5826 5827
intro 5828
gen 5829
gen 5830
gen 5831
spec 5496 362 5832
spec 5492 128 5833
spec 5070 0 5834
mp 5022 5835 613
intro 5836
mp 5472 613 5837
+ 2877 2877
= 564 5839
imp 5840 95
all 5841
imp 5842 95
imp 5843 2881
imp 550 5844
= 5359 8
+ 5088 5088
= 161 5847
imp 5848 95
all 5849
imp 5850 95
imp 5851 5114
imp 5846 5852
all 5853
+ 2896 2896
= 161 5855
imp 5856 95
all 5857
imp 5858 95
imp 5859 2906
imp 2891 5860
all 5861
all 5862
imp 5520 95
= 10 5511
imp 5865 95
all 5866
imp 5867 95
imp 5864 5868
spec 233 2883 613
spec 5869 0 5870
+ 20 5855
+ 5872 8
s 5873
+ 5874 0
= 5875 5873
imp 5876 95
all 5877
imp 5878 95
+ 2883 2883
+ 8 5880
+ 5881 0
spec 173 5882 613
+ 2896 8
+ 5884 160
+ 5885 2896
+ 5886 0
= 5887 5873
imp 5888 95
all 5889
imp 5890 95
= 5875 5886
imp 5892 95
all 5893
imp 5894 95
+ 5511 5511
+ 113 5896
+ 5897 20
s 5898
+ 5899 0
+ 5511 20
+ 5901 258
+ 5902 5511
= 5900 5903
imp 5904 95
all 5905
imp 5906 95
+ 5903 0
= 5908 8
imp 5909 95
all 5910
imp 5911 95
= 5900 8
imp 5913 95
all 5914
imp 5915 95
imp 5912 5916
imp 5907 5917
+ 237 57
+ 5919 5919
+ 128 5920
+ 5921 113
s 5922
+ 5923 0
= 5924 20
imp 5925 95
all 5926
imp 5927 95
= 5924 8
imp 5929 95
all 5930
imp 5931 95
imp 109 5932
imp 5928 5933
all 5934
+ 2890 9
+ 5936 2883
s 5882
spec 126 5938 613
spec 5935 5937 5939
spec 5918 5882 5940
+ 5938 1
= 5942 5937
spec 5893 1 613
+ 5874 1
= 5945 0
* 3503 20
s 3503
+ 5947 5948
+ 752 5949
+ 61 5950
= 0 5886
= 5886 0
+ 752 3512
+ 61 5954
+ 5955 5528
+ 5954 5527
= 5957 5950
+ 753 3521
+ 5959 5536
* 3503 113
+ 5961 5948
+ 753 5962
= 5960 5963
+ 61 5959
+ 5965 5541
+ 61 5963
= 5966 5967
imp 5964 5968
imp 775 5969
+ 754 3530
+ 766 785
+ 5971 5972
= 5973 8
+ 61 5971
+ 54 5972
+ 5975 5976
= 5977 809
imp 5974 5978
imp 775 5979
all 5980
+ 796 3503
+ 776 5982
+ 780 1945
+ 5983 5984
= 5985 8
+ 61 5983
+ 54 5984
+ 5987 5988
= 5989 372
imp 5986 5990
imp 814 5991
all 5992
all 5993
+ 815 3503
+ 796 5995
+ 5996 113
= 5997 8
+ 61 5996
+ 5999 840
= 6000 372
imp 5998 6001
imp 814 6002
all 6003
all 6004
all 6005
spec 856 5954 869
spec 6006 5527 6007
spec 5994 57 6008
spec 5981 5950 6009
spec 5970 0 6010
mp 775 6011 875
+ 3512 2979
= 6013 5949
+ 3521 755
= 6015 5962
+ 61 3521
+ 6017 2992
+ 61 5962
= 6018 6019
imp 6016 6020
imp 775 6021
+ 3530 785
= 6023 8
+ 61 3530
+ 6025 3000
= 6026 809
imp 6024 6027
imp 775 6028
all 6029
+ 5982 1945
= 6031 8
+ 61 5982
+ 54 1945
+ 6033 6034
= 6035 372
imp 6032 6036
imp 814 6037
all 6038
all 6039
+ 5995 113
= 6041 8
+ 61 5995
+ 6043 840
= 6044 372
imp 6042 6045
imp 814 6046
all 6047
all 6048
all 6049
spec 856 3512 869
spec 6050 2979 6051
spec 6040 57 6052
spec 6030 5949 6053
spec 6022 8 6054
mp 775 6055 875
+ 3503 57
= 6057 5948
+ 3547 999
* 3503 0
+ 6060 5948
= 6059 6061
imp 6058 6062
imp 3625 6063
= 6057 8
+ 6060 8
= 6059 6066
imp 6065 6067
imp 3625 6068
all 6069
= 3624 20
= 6059 372
imp 6065 6072
imp 6071 6073
all 6074
all 6075
+ 3503 113
= 6077 8
+ 3547 959
= 6079 372
imp 6078 6080
imp 6071 6081
all 6082
all 6083
all 6084
+ 848 959
= 6086 372
imp 366 6087
imp 6071 6088
all 6089
all 6090
all 6091
all 6092
spec 867 57 868
spec 6093 3503 6094
spec 6085 57 6095
spec 6076 3503 6096
spec 6070 5948 6097
spec 6064 20 6098
mp 3625 6099 3653
= 6057 0
+ 3503 1
s 6102
= 6103 185
spec 3 3503 613
refl 6103
law 6106
subst 6104 6102 3503 6105 6107
addS 3503 1
law 6109
subst 6101 6103 5948 6108 6110
mp 6058 6100 6111
mp 6014 6056 6112
mp 5958 6012 6113
= 2883 5528
= 5936 5955
+ 752 5959
= 5885 6117
+ 6117 0
= 5886 6119
imp 3051 6120
imp 6118 6121
= 5902 8
= 5511 0
= 5903 11
imp 6124 6125
imp 6123 6126
all 6127
+ 5919 113
+ 6129 235
= 6130 8
+ 6130 20
= 6132 11
imp 281 6133
imp 6131 6134
all 6135
all 6136
spec 351 5936 613
spec 6137 2883 6138
spec 6128 5955 6139
spec 6122 5528 6140
= 5885 0
+ 61 5527
+ 752 3090
+ 54 6144
+ 6143 6145
+ 5527 6144
= 6147 5954
+ 5536 768
= 6149 5959
+ 61 5536
+ 54 768
+ 6151 6152
= 6153 5965
imp 6150 6154
imp 775 6155
+ 5972 782
= 6157 8
+ 61 5972
+ 6159 882
= 6160 809
imp 6158 6161
imp 775 6162
all 6163
+ 5984 802
= 6165 8
+ 61 5984
+ 6167 891
= 6168 372
imp 6166 6169
imp 814 6170
all 6171
all 6172
+ 800 1957
+ 6174 113
= 6175 8
+ 61 6174
+ 6177 840
= 6178 372
imp 6176 6179
imp 814 6180
all 6181
all 6182
all 6183
spec 856 5527 869
spec 6184 6144 6185
spec 6173 57 6186
spec 6164 5954 6187
spec 6156 0 6188
mp 775 6189 875
= 3686 3521
+ 61 767
+ 2992 6192
= 6193 6017
imp 6191 6194
imp 926 6195
+ 3000 930
= 6197 809
imp 3694 6198
imp 926 6199
all 6200
+ 1945 801
= 6202 8
+ 6034 939
= 6204 372
imp 6203 6205
imp 945 6206
all 6207
all 6208
+ 1957 113
= 6210 8
+ 54 1957
+ 6212 959
= 6213 372
imp 6211 6214
imp 945 6215
all 6216
all 6217
all 6218
spec 975 2979 988
spec 6219 3090 6220
spec 6209 57 6221
spec 6201 3512 6222
spec 6196 8 6223
mp 926 6224 994
spec 3709 20 3721
mp 775 6226 875
mp 3625 6227 3653
mp 3681 6225 6228
mp 6148 6190 6229
= 9 6145
= 2890 6143
+ 752 5536
= 5884 6233
+ 6233 0
= 5885 6235
imp 4151 6236
imp 6234 6237
= 5901 8
= 5902 11
imp 1036 6240
imp 6239 6241
all 6242
= 6129 8
+ 6129 20
= 6245 11
imp 281 6246
imp 6244 6247
all 6248
all 6249
spec 351 2890 613
spec 6250 9 6251
spec 6243 6143 6252
spec 6238 6145 6253
= 5884 0
+ 61 5746
+ 5528 6256
+ 5527 5746
= 6258 5527
+ 5536 1062
= 6260 5536
+ 61 1062
+ 5541 6262
= 6263 6151
imp 6261 6264
imp 926 6265
+ 5972 1071
= 6267 8
+ 5976 1133
= 6269 809
imp 6268 6270
imp 926 6271
all 6272
+ 5984 1083
= 6274 8
+ 5988 1141
= 6276 372
imp 6275 6277
imp 945 6278
all 6279
all 6280
+ 54 6174
+ 6282 959
= 6283 372
imp 6176 6284
imp 945 6285
all 6286
all 6287
all 6288
spec 975 5527 988
spec 6289 5746 6290
spec 6281 57 6291
spec 6273 5527 6292
spec 6266 0 6293
mp 926 6294 994
+ 2992 3198
= 6296 2992
imp 2031 6297
imp 1177 6298
+ 3000 1180
= 6300 1189
imp 3204 6301
imp 1177 6302
all 6303
+ 6034 1187
= 6305 372
imp 2039 6306
imp 1194 6307
all 6308
all 6309
+ 6212 840
= 6311 372
imp 6211 6312
imp 1194 6313
all 6314
all 6315
all 6316
spec 1221 2979 1222
spec 6317 2978 6318
spec 6310 1 6319
spec 6304 2979 6320
spec 6299 8 6321
mp 1177 6322 1228
spec 2074 20 2094
mp 775 6324 875
mp 775 6325 875
mp 3190 6323 6326
mp 6259 6295 6327
= 0 6256
+ 765 5536
= 2896 6330
+ 6330 0
= 5884 6332
imp 105 6333
imp 6331 6334
= 5511 8
= 5901 11
imp 281 6337
imp 6336 6338
all 6339
= 5919 8
+ 5919 20
= 6342 11
imp 281 6343
imp 6341 6344
all 6345
all 6346
spec 351 2883 613
spec 6347 0 6348
spec 6340 5528 6349
spec 6335 6256 6350
mp 6115 6351 5664
= 0 1063
= 1063 0
+ 0 5746
= 1528 11
= 1062 0
+ 1 2978
= 1471 5
= 1061 0
= 1061 2
refl 2978
law 6362
subst 6361 355 1 1486 6363
subst 6360 1176 1 1466 6364
refl 6358
law 6366
subst 6359 2978 1 6365 6367
+ 0 1061
= 1062 6369
refl 5746
law 6371
subst 6370 765 1 1497 6372
subst 6357 6358 1176 6368 6373
subst 6357 1176 1 1466 6374
refl 6355
law 6376
subst 6356 5746 1 6375 6377
+ 0 1062
= 1063 6379
refl 6256
law 6381
subst 6380 61 0 1508 6382
subst 6354 6355 2 6378 6383
subst 6354 2 0 1460 6384
subst 6353 6256 0 6385 6382
mp 6329 6352 6386
subst 6255 6257 6143 6328 6387
mp 6232 6254 6388
+ 54 3044
+ 5531 6390
+ 3302 3044
= 6392 6144
+ 54 1621
+ 5539 6394
= 6395 6152
imp 1686 6396
imp 1177 6397
= 1687 8
= 1691 1189
imp 6399 6400
imp 1177 6401
all 6402
= 1699 372
imp 1696 6404
imp 1194 6405
all 6406
all 6407
spec 5700 3044 5701
spec 6408 1 6409
spec 6403 6144 6410
spec 6398 0 6411
mp 1177 6412 1228
+ 3101 2991
= 6414 6192
imp 1731 6415
imp 926 6416
= 1736 809
imp 3862 6418
imp 926 6419
all 6420
= 1744 372
imp 1741 6422
imp 945 6423
all 6424
all 6425
+ 1751 959
= 6427 372
imp 5721 6428
imp 945 6429
all 6430
all 6431
all 6432
spec 975 3090 988
spec 6433 2978 6434
spec 6426 57 6435
spec 6421 3090 6436
spec 6417 8 6437
mp 926 6438 994
mp 3851 6439 5790
mp 6393 6413 6440
= 8 6390
= 1615 5740
imp 281 6443
imp 1830 6444
spec 3842 5531 3843
spec 6445 6390 6446
mp 5608 6447 5662
= 0 1622
= 1622 0
+ 1 3044
= 1884 5
= 1621 0
= 1891 28
refl 3062
law 6455
subst 6454 2978 1 6365 6456
= 1621 6369
refl 3044
law 6459
subst 6458 752 8 1535 6460
subst 6453 3062 1525 6457 6461
subst 6453 1525 8 1527 6462
refl 6451
law 6464
subst 6452 3044 8 6463 6465
+ 0 1621
= 1622 6467
refl 6390
law 6469
subst 6468 54 1 1546 6470
subst 6450 6451 1519 6466 6471
subst 6450 1519 8 1520 6472
subst 6449 6390 8 6473 6470
mp 6442 6448 6474
subst 3809 6391 6145 6441 6475
spec 353 8 613
subst 4151 3806 6145 6476 6477
mp 6231 6389 6478
subst 6142 6146 5955 6230 6479
mp 6116 6141 6480
mp 6115 6481 5664
subst 5953 5956 5951 6114 6482
refl 5937
law 6484
subst 5952 5937 5951 6483 6485
+ 5951 5747
+ 5950 5746
= 6488 5950
+ 5963 1062
= 6490 5963
+ 5967 5751
= 6492 5967
imp 6491 6493
imp 775 6494
* 3503 128
+ 6496 5948
+ 754 6497
+ 6498 1071
= 6499 8
+ 61 6498
+ 6501 1346
= 6502 809
imp 6500 6503
imp 775 6504
all 6505
* 3503 237
+ 6507 5948
+ 776 6508
+ 6509 1083
= 6510 8
+ 61 6509
+ 6512 1353
= 6513 372
imp 6511 6514
imp 814 6515
all 6516
all 6517
* 3503 362
+ 6519 5948
+ 796 6520
+ 6521 113
= 6522 8
+ 61 6521
+ 6524 840
= 6525 372
imp 6523 6526
imp 814 6527
all 6528
all 6529
all 6530
spec 856 5950 869
spec 6531 5746 6532
spec 6518 57 6533
spec 6506 5950 6534
spec 6495 0 6535
mp 775 6536 875
+ 5949 2978
= 6538 5949
+ 5962 1061
= 6540 5962
+ 6019 3198
= 6542 6019
imp 6541 6543
imp 775 6544
+ 6497 1070
= 6546 8
+ 61 6497
+ 6548 1180
= 6549 809
imp 6547 6550
imp 775 6551
all 6552
+ 6508 1082
= 6554 8
+ 61 6508
+ 6556 1187
= 6557 372
imp 6555 6558
imp 814 6559
all 6560
all 6561
+ 6520 113
= 6563 8
+ 61 6520
+ 6565 840
= 6566 372
imp 6564 6567
imp 814 6568
all 6569
all 6570
all 6571
spec 856 5949 869
spec 6572 2978 6573
spec 6562 57 6574
spec 6553 5949 6575
spec 6545 8 6576
mp 775 6577 875
+ 5948 1
= 6579 5948
= 6102 3503
+ 6061 1230
= 6582 6061
imp 6580 6583
imp 6581 6584
= 6579 8
= 6582 6066
imp 6586 6587
imp 6581 6588
all 6589
= 6102 20
= 6582 372
imp 6586 6592
imp 6591 6593
all 6594
all 6595
+ 5948 113
= 6597 8
+ 6061 840
= 6599 372
imp 6598 6600
imp 6591 6601
all 6602
all 6603
all 6604
+ 6060 128
+ 6606 840
= 6607 372
imp 366 6608
imp 6591 6609
all 6610
all 6611
all 6612
all 6613
+ 3503 237
= 6615 20
+ 6606 370
= 6617 372
imp 366 6618
imp 6616 6619
all 6620
all 6621
all 6622
all 6623
all 6624
spec 381 3503 613
spec 6625 1 6626
spec 6614 5948 6627
spec 6605 1 6628
spec 6596 3503 6629
spec 6590 5948 6630
spec 6585 20 6631
mp 6581 6632 6105
spec 3 5948 613
mp 6580 6633 6634
mp 6539 6578 6635
mp 6489 6537 6636
= 5938 5951
+ 752 5963
= 5874 6639
+ 6639 0
= 5945 6641
imp 2105 6642
imp 6640 6643
= 5899 8
+ 5899 1
= 6646 11
imp 2105 6647
imp 6645 6648
all 6649
= 5923 8
+ 5923 20
= 6652 11
imp 281 6653
imp 6651 6654
all 6655
all 6656
spec 351 5938 613
spec 6657 1 6658
spec 6650 5951 6659
spec 6644 5747 6660
= 5874 0
+ 57 5882
+ 57 5873
= 6664 0
+ 5947 3503
+ 752 6666
+ 61 6667
+ 5531 6668
+ 3302 6667
= 6670 5950
+ 5961 3503
+ 753 6672
+ 1618 6673
= 6674 5963
+ 61 6673
+ 5539 6676
= 6677 5967
imp 6675 6678
imp 926 6679
+ 6496 3503
+ 754 6681
+ 1627 6682
= 6683 8
+ 61 6682
+ 1689 6685
= 6686 809
imp 6684 6687
imp 926 6688
all 6689
+ 6507 3503
+ 776 6691
+ 1639 6692
= 6693 8
+ 61 6692
+ 1697 6695
= 6696 372
imp 6694 6697
imp 945 6698
all 6699
all 6700
+ 1706 959
= 6702 372
imp 5693 6703
imp 945 6704
all 6705
all 6706
all 6707
spec 975 3302 988
spec 6708 6667 6709
spec 6701 57 6710
spec 6690 5950 6711
spec 6680 0 6712
mp 926 6713 994
+ 3090 6666
= 6715 5949
+ 767 6672
= 6717 5962
+ 61 6672
+ 3101 6719
= 6720 6019
imp 6718 6721
imp 926 6722
+ 781 6681
= 6724 8
+ 61 6681
+ 1734 6726
= 6727 809
imp 6725 6728
imp 926 6729
all 6730
+ 801 6691
= 6732 8
+ 61 6691
+ 1742 6734
= 6735 372
imp 6733 6736
imp 945 6737
all 6738
all 6739
spec 6433 6666 6434
spec 6740 57 6741
spec 6731 5949 6742
spec 6723 8 6743
mp 926 6744 994
+ 57 3503
= 6746 5948
+ 6060 3503
+ 997 6748
= 6749 6061
imp 6747 6750
imp 3546 6751
= 6746 8
= 6749 6066
imp 6753 6754
imp 3546 6755
all 6756
= 3545 20
= 6749 372
imp 6753 6759
imp 6758 6760
all 6761
all 6762
+ 6060 113
+ 997 6764
= 6765 372
imp 1789 6766
imp 6758 6767
all 6768
all 6769
all 6770
+ 967 6764
= 6772 372
imp 366 6773
imp 6758 6774
all 6775
all 6776
all 6777
all 6778
spec 986 3503 987
spec 6779 57 6780
spec 6771 3503 6781
spec 6763 3503 6782
spec 6757 5948 6783
spec 6752 20 6784
mp 3546 6785 3567
= 6746 0
+ 0 57
= 221 6788
spec 18 57 613
spec 6789 3503 6790
subst 6787 6057 5948 6111 6791
mp 6747 6786 6792
mp 6716 6745 6793
mp 6671 6714 6794
= 5882 6668
= 5873 0
= 6664 5740
imp 6797 6798
imp 1830 6799
= 5898 0
+ 57 5898
= 6802 11
imp 6801 6803
imp 1815 6804
all 6805
spec 1825 5882 1826
spec 6806 5531 6807
spec 6800 6668 6808
mp 5608 6809 5662
+ 54 6667
+ 6811 6256
+ 6667 5746
= 6813 6667
+ 6673 1062
= 6815 6673
+ 54 6673
+ 6817 6262
= 6818 6676
imp 6816 6819
imp 926 6820
+ 6682 1071
= 6822 8
+ 54 6682
+ 6824 1133
= 6825 809
imp 6823 6826
imp 926 6827
all 6828
+ 6692 1083
= 6830 8
+ 54 6692
+ 6832 1141
= 6833 372
imp 6831 6834
imp 945 6835
all 6836
all 6837
+ 6519 3503
+ 796 6839
+ 6840 113
= 6841 8
+ 54 6840
+ 6843 959
= 6844 372
imp 6842 6845
imp 945 6846
all 6847
all 6848
all 6849
spec 975 6667 988
spec 6850 5746 6851
spec 6838 57 6852
spec 6829 6667 6853
spec 6821 0 6854
mp 926 6855 994
+ 6666 2978
= 6857 6666
+ 6672 1061
= 6859 6672
+ 6719 3198
= 6861 6719
imp 6860 6862
imp 775 6863
+ 6681 1070
= 6865 8
+ 6726 1180
= 6867 809
imp 6866 6868
imp 775 6869
all 6870
+ 6691 1082
= 6872 8
+ 6734 1187
= 6874 372
imp 6873 6875
imp 814 6876
all 6877
all 6878
+ 6839 113
= 6880 8
+ 61 6839
+ 6882 840
= 6883 372
imp 6881 6884
imp 814 6885
all 6886
all 6887
all 6888
spec 856 6666 869
spec 6889 2978 6890
spec 6879 57 6891
spec 6871 6666 6892
spec 6864 8 6893
mp 775 6894 875
+ 6748 1230
= 6896 6748
imp 6581 6897
imp 6581 6898
= 6102 8
= 6896 6066
imp 6900 6901
imp 6581 6902
all 6903
= 6896 372
imp 6900 6905
imp 6591 6906
all 6907
all 6908
+ 6748 840
= 6910 372
imp 6078 6911
imp 6591 6912
all 6913
all 6914
all 6915
spec 6614 3503 6627
spec 6916 1 6917
spec 6909 3503 6918
spec 6904 3503 6919
spec 6899 20 6920
mp 6581 6921 6105
mp 6581 6922 6105
mp 6858 6895 6923
mp 6814 6856 6924
= 5881 6811
+ 765 6673
= 5872 6927
+ 6927 0
= 5873 6929
imp 105 6930
imp 6928 6931
= 5897 8
= 5898 11
imp 281 6934
imp 6933 6935
all 6936
= 5921 8
+ 5921 20
= 6939 11
imp 281 6940
imp 6938 6941
all 6942
all 6943
spec 351 5881 613
spec 6944 0 6945
spec 6937 6811 6946
spec 6932 6256 6947
= 5872 0
+ 765 6666
+ 54 6950
+ 6390 6951
+ 3044 6950
= 6953 6667
+ 355 6672
+ 1621 6955
= 6956 6673
+ 54 6955
+ 6394 6958
= 6959 6817
imp 6957 6960
imp 1177 6961
+ 766 6681
+ 1629 6963
= 6964 8
+ 54 6963
+ 1690 6966
= 6967 1189
imp 6965 6968
imp 1177 6969
all 6970
+ 780 6691
+ 1641 6972
= 6973 8
+ 54 6972
+ 1698 6975
= 6976 372
imp 6974 6977
imp 1194 6978
all 6979
all 6980
+ 1654 113
= 6982 8
+ 1707 840
= 6984 372
imp 6983 6985
imp 1194 6986
all 6987
all 6988
all 6989
spec 1221 3044 1222
spec 6990 6950 6991
spec 6981 1 6992
spec 6971 6667 6993
spec 6962 0 6994
mp 1177 6995 1228
+ 2978 6666
= 6997 6666
+ 1061 6672
= 6999 6672
+ 54 6672
+ 2991 7001
= 7002 6719
imp 7000 7003
imp 775 7004
+ 1070 6681
= 7006 8
+ 54 6681
+ 1735 7008
= 7009 809
imp 7007 7010
imp 775 7011
all 7012
+ 1082 6691
= 7014 8
+ 54 6691
+ 1743 7016
= 7017 372
imp 7015 7018
imp 814 7019
all 7020
all 7021
+ 1095 113
= 7023 8
+ 1752 840
= 7025 372
imp 7024 7026
imp 814 7027
all 7028
all 7029
all 7030
spec 856 2978 869
spec 7031 6666 7032
spec 7022 57 7033
spec 7013 6666 7034
spec 7005 8 7035
mp 775 7036 875
+ 1230 6748
= 7038 6748
imp 3546 7039
imp 3546 7040
= 7038 6066
imp 3552 7042
imp 3546 7043
all 7044
= 7038 372
imp 3552 7046
imp 6758 7047
all 7048
all 7049
+ 1230 6764
= 7051 372
imp 1014 7052
imp 6758 7053
all 7054
all 7055
all 7056
spec 6779 1 6780
spec 7057 3503 7058
spec 7050 3503 7059
spec 7045 3503 7060
spec 7041 20 7061
mp 3546 7062 3567
mp 3546 7063 3567
mp 6998 7037 7064
mp 6954 6996 7065
= 5880 6951
= 20 1622
= 5855 0
+ 1622 0
= 5872 7070
imp 7069 7071
imp 7068 7072
= 5896 0
= 5897 11
imp 7074 7075
imp 280 7076
all 7077
spec 3145 5880 3146
spec 7078 6390 7079
spec 7073 6951 7080
mp 6442 7081 6474
+ 5528 5528
+ 5527 5527
= 7084 6950
+ 5536 5536
= 7086 6955
+ 5541 5541
= 7088 6958
imp 7087 7089
imp 1177 7090
+ 5972 5972
= 7092 8
+ 5976 5976
= 7094 1189
imp 7093 7095
imp 1177 7096
all 7097
+ 5984 5984
= 7099 8
+ 5988 5988
= 7101 372
imp 7100 7102
imp 1194 7103
all 7104
all 7105
+ 6282 840
= 7107 372
imp 6176 7108
imp 1194 7109
all 7110
all 7111
all 7112
spec 1221 5527 1222
spec 7113 5527 7114
spec 7106 1 7115
spec 7098 6950 7116
spec 7091 0 7117
mp 1177 7118 1228
+ 2979 2979
= 7120 6666
+ 755 755
= 7122 6672
+ 2992 2992
= 7124 7001
imp 7123 7125
imp 1177 7126
+ 785 785
= 7128 8
+ 3000 3000
= 7130 1189
imp 7129 7131
imp 1177 7132
all 7133
+ 1945 1945
= 7135 8
+ 6034 6034
= 7137 372
imp 7136 7138
imp 1194 7139
all 7140
all 7141
spec 6317 2979 6318
spec 7142 1 7143
spec 7134 6666 7144
spec 7127 8 7145
mp 1177 7146 1228
+ 999 999
= 7148 6748
imp 3625 7149
imp 3625 7150
= 7148 6066
imp 3630 7152
imp 3625 7153
all 7154
= 7148 372
imp 3630 7156
imp 6071 7157
all 7158
all 7159
+ 999 959
= 7161 372
imp 1789 7162
imp 6071 7163
all 7164
all 7165
all 7166
spec 6093 57 6094
spec 7167 57 7168
spec 7160 3503 7169
spec 7155 3503 7170
spec 7151 20 7171
mp 3625 7172 3653
mp 3625 7173 3653
mp 7121 7147 7174
mp 7085 7119 7175
= 5855 6332
imp 3051 7177
imp 6331 7178
= 5896 11
imp 6124 7180
imp 6336 7181
all 7182
spec 6347 2883 6348
spec 7183 5528 7184
spec 7179 5528 7185
mp 6115 7186 5664
mp 6115 7187 5664
subst 7069 7083 6951 7176 7188
mp 7067 7082 7189
subst 6949 6952 6811 7066 7190
mp 6926 6948 7191
mp 6329 7192 6386
subst 6797 6812 6668 6925 7193
mp 6796 6810 7194
subst 6665 6669 5951 6795 7195
spec 353 5882 613
subst 6662 6663 5951 7196 7197
mp 6638 6661 7198
mp 5793 7199 5807
subst 5946 6487 5951 6637 7200
subst 5946 5951 5937 6486 7201
mp 5943 5944 7202
intro 7203
mp 5895 5941 7204
+ 5885 0
= 7206 5872
imp 7207 95
all 7208
imp 7209 95
+ 5902 0
= 7211 5897
imp 7212 95
all 7213
imp 7214 95
+ 5897 8
= 5908 7216
imp 7217 95
all 7218
imp 7219 95
imp 5520 7220
imp 7215 7221
+ 6130 0
= 7223 5921
imp 7224 95
all 7225
imp 7226 95
+ 6132 0
+ 5921 8
= 7228 7229
imp 7230 95
all 7231
imp 7232 95
imp 109 7233
imp 7227 7234
all 7235
+ 540 128
+ 7237 238
+ 7238 0
= 7239 113
imp 7240 95
all 7241
imp 7242 95
+ 7238 20
+ 7244 0
= 7245 136
imp 7246 95
all 7247
imp 7248 95
imp 109 7249
imp 7243 7250
all 7251
all 7252
spec 145 5936 613
spec 7253 5881 7254
spec 7236 2883 7255
spec 7222 0 7256
+ 5884 0
= 7258 20
imp 7259 95
all 7260
imp 7261 95
+ 5901 0
= 7263 113
imp 7264 95
all 7265
imp 7266 95
= 7211 136
imp 7268 95
all 7269
imp 7270 95
imp 5502 7271
imp 7267 7272
+ 6129 0
= 7274 128
imp 7275 95
all 7276
imp 7277 95
+ 6245 0
= 7279 2817
imp 7280 95
all 7281
imp 7282 95
imp 109 7283
imp 7278 7284
all 7285
+ 7237 0
= 7287 113
imp 7288 95
all 7289
imp 7290 95
+ 7237 20
+ 7292 0
= 7293 136
imp 7294 95
all 7295
imp 7296 95
imp 109 7297
imp 7291 7298
all 7299
all 7300
spec 145 2890 613
spec 7301 8 7302
spec 7286 9 7303
spec 7273 5880 7304
= 7263 8
imp 7306 95
all 7307
imp 7308 95
imp 6255 7309
spec 111 2890 613
spec 7310 8 7311
mp 2891 7312 613
mp 7262 7305 7313
mp 5859 7314 613
mp 7210 7257 7315
mp 2901 7316 613
mp 5891 7205 7317
mp 5879 5883 7318
intro 7319
mp 2902 5871 7320
intro 7321
intro 7322
gen 7323
gen 7324
gen 7325
spec 5863 362 7326
spec 5854 128 7327
spec 5845 0 7328
mp 555 7329 613
mp 576 7330 613
mp 5476 613 7331
* 540 57
+ 7333 0
= 7334 128
spec 5479 57 613
* 520 57
+ 7337 0
= 7338 237
imp 550 7339
* 2877 57
+ 7341 0
= 7342 8
imp 5846 7343
all 7344
* 2883 57
+ 7346 0
= 7347 8
imp 2891 7348
all 7349
all 7350
* 2896 57
+ 7352 8
= 28 7353
imp 7354 95
all 7355
imp 7356 95
+ 7353 0
= 7358 20
imp 7359 95
all 7360
imp 7361 95
* 5511 57
+ 7363 20
+ 7364 0
= 7365 8
imp 7366 95
all 7367
imp 7368 95
= 11 7364
imp 7370 95
all 7371
imp 7372 95
= 7353 0
imp 7373 7374
imp 7369 7375
spec 206 7347 613
spec 7376 8 7377
= 161 7353
imp 7379 95
all 7380
imp 7381 95
imp 7382 95
spec 5504 7347 5505
+ 20 7353
s 7385
+ 7386 0
= 7387 7385
imp 7388 95
all 7389
imp 7390 95
+ 8 7347
spec 173 7392 613
= 7206 7385
imp 7394 95
all 7395
imp 7396 95
= 7387 5885
imp 7398 95
all 7399
imp 7400 95
+ 113 7364
s 7402
+ 7403 0
= 7404 5902
imp 7405 95
all 7406
imp 7407 95
= 7211 8
imp 7409 95
all 7410
imp 7411 95
= 7404 8
imp 7413 95
all 7414
imp 7415 95
imp 7412 7416
imp 7408 7417
* 5919 57
+ 7419 113
+ 128 7420
s 7421
+ 7422 0
= 7423 20
imp 7424 95
all 7425
imp 7426 95
= 7423 8
imp 7428 95
all 7429
imp 7430 95
imp 109 7431
imp 7427 7432
all 7433
s 7392
spec 126 7435 613
spec 7434 5936 7436
spec 7418 7392 7437
+ 7435 1
= 7439 5936
spec 7399 1 613
+ 7386 1
= 7442 0
= 0 5885
refl 5936
law 7445
subst 7444 5936 5955 6480 7446
+ 5955 5747
+ 5954 5746
= 7449 5954
+ 5959 1062
= 7451 5959
+ 5965 5751
= 7453 5965
imp 7452 7454
imp 775 7455
+ 5971 1071
= 7457 8
+ 5975 1346
= 7459 809
imp 7458 7460
imp 775 7461
all 7462
+ 5983 1083
= 7464 8
+ 5987 1353
= 7466 372
imp 7465 7467
imp 814 7468
all 7469
all 7470
spec 6006 5746 6007
spec 7471 57 7472
spec 7463 5954 7473
spec 7456 0 7474
mp 775 7475 875
+ 3512 2978
= 7477 3512
+ 3521 1061
= 7479 3521
+ 6017 3198
= 7481 6017
imp 7480 7482
imp 775 7483
+ 3530 1070
= 7485 8
+ 6025 1180
= 7487 809
imp 7486 7488
imp 775 7489
all 7490
+ 5982 1082
= 7492 8
+ 6033 1187
= 7494 372
imp 7493 7495
imp 814 7496
all 7497
all 7498
spec 6050 2978 6051
spec 7499 57 7500
spec 7491 3512 7501
spec 7484 8 7502
mp 775 7503 875
+ 3547 1230
= 7505 3547
imp 6581 7506
imp 775 7507
= 7505 809
imp 6900 7509
imp 775 7510
all 7511
= 7505 372
imp 6900 7513
imp 814 7514
all 7515
all 7516
+ 3547 840
= 7518 372
imp 6078 7519
imp 814 7520
all 7521
all 7522
all 7523
spec 856 3503 869
spec 7524 1 7525
spec 7517 57 7526
spec 7512 3503 7527
spec 7508 20 7528
mp 775 7529 875
mp 6581 7530 6105
mp 7478 7504 7531
mp 7450 7476 7532
= 7435 5955
= 7386 6117
= 7442 6119
imp 2105 7536
imp 7535 7537
= 7403 8
+ 7403 1
= 7540 11
imp 2105 7541
imp 7539 7542
all 7543
= 7422 8
+ 7422 20
= 7546 11
imp 281 7547
imp 7545 7548
all 7549
all 7550
spec 351 7435 613
spec 7551 1 7552
spec 7544 5955 7553
spec 7538 5747 7554
= 7386 0
+ 57 7392
+ 57 7385
= 7558 0
+ 61 3231
+ 5531 7560
+ 3302 3231
= 7562 5954
+ 1618 756
= 7564 5959
+ 61 756
+ 5539 7566
= 7567 5965
imp 7565 7568
imp 926 7569
+ 1627 786
= 7571 8
+ 1689 884
= 7573 809
imp 7572 7574
imp 926 7575
all 7576
+ 1639 1946
= 7578 8
+ 1697 1999
= 7580 372
imp 7579 7581
imp 945 7582
all 7583
all 7584
spec 6708 3231 6709
spec 7585 57 7586
spec 7577 5954 7587
spec 7570 0 7588
mp 926 7589 994
= 3596 3521
+ 3101 3197
= 7592 6017
imp 7591 7593
imp 926 7594
+ 1734 932
= 7596 809
imp 3604 7597
imp 926 7598
all 7599
+ 801 1945
= 7601 8
+ 1742 2040
= 7603 372
imp 7602 7604
imp 945 7605
all 7606
all 7607
spec 6433 2979 6434
spec 7608 57 7609
spec 7600 3512 7610
spec 7595 8 7611
mp 926 7612 994
spec 3629 20 3642
mp 926 7614 994
mp 3625 7615 3653
mp 3591 7613 7616
mp 7563 7590 7617
= 7392 7560
= 7385 0
= 7558 5740
imp 7620 7621
imp 1830 7622
= 7402 0
+ 57 7402
= 7625 11
imp 7624 7626
imp 1815 7627
all 7628
spec 1825 7392 1826
spec 7629 5531 7630
spec 7623 7560 7631
mp 5608 7632 5662
+ 6390 6143
+ 3044 5527
= 7635 3231
+ 1621 5536
= 7637 756
+ 6394 6151
= 7639 7566
imp 7638 7640
imp 926 7641
+ 1629 5972
= 7643 8
+ 1690 6159
= 7645 809
imp 7644 7646
imp 926 7647
all 7648
+ 1641 5984
= 7650 8
+ 1698 6167
= 7652 372
imp 7651 7653
imp 945 7654
all 7655
all 7656
+ 1707 959
= 7658 372
imp 6983 7659
imp 945 7660
all 7661
all 7662
all 7663
spec 975 3044 988
spec 7664 5527 7665
spec 7657 57 7666
spec 7649 3231 7667
spec 7642 0 7668
mp 926 7669 994
= 2989 755
= 2993 3197
imp 7671 7672
imp 775 7673
= 3001 809
imp 2999 7675
imp 775 7676
all 7677
+ 1082 1945
= 7679 8
+ 1743 6034
= 7681 372
imp 7680 7682
imp 814 7683
all 7684
all 7685
spec 7031 2979 7032
spec 7686 57 7687
spec 7678 2979 7688
spec 7674 8 7689
mp 775 7690 875
spec 3025 20 3037
mp 926 7692 994
mp 926 7693 994
mp 2981 7691 7694
mp 7636 7670 7695
= 7347 6143
= 7385 7070
imp 7374 7698
imp 7068 7699
= 7364 0
= 7402 11
imp 7701 7702
imp 280 7703
all 7704
spec 3145 7347 3146
spec 7705 6390 7706
spec 7700 6143 7707
mp 6442 7708 6474
= 7346 5528
= 7352 6330
= 7353 6332
imp 105 7712
imp 7711 7713
= 7363 8
= 7364 11
imp 281 7716
imp 7715 7717
all 7718
= 7419 8
+ 7419 20
= 7721 11
imp 281 7722
imp 7720 7723
all 7724
all 7725
spec 351 7346 613
spec 7726 0 7727
spec 7719 5528 7728
spec 7714 6256 7729
= 7352 0
* 57 2883
* 57 2896
= 7733 0
* 57 5528
* 57 5527
= 7736 5527
* 57 1
= 7738 1
* 57 5536
= 7740 5536
* 57 5541
= 7742 5541
imp 7741 7743
imp 7739 7744
* 57 5972
= 7746 8
* 57 5976
= 7748 1189
imp 7747 7749
imp 7739 7750
all 7751
= 7738 20
* 57 5984
= 7754 8
* 57 5988
= 7756 372
imp 7755 7757
imp 7753 7758
all 7759
all 7760
= 754 8
* 57 840
= 7763 372
imp 7762 7764
imp 7753 7765
all 7766
all 7767
all 7768
= 776 20
* 57 396
= 7771 372
imp 7762 7772
imp 7770 7773
all 7774
all 7775
all 7776
all 7777
spec 405 57 613
spec 7778 1 7779
spec 7769 5527 7780
spec 7761 1 7781
spec 7752 5527 7782
spec 7745 0 7783
spec 52 57 613
mp 7739 7784 7785
* 57 2979
= 7787 2979
* 57 755
= 7789 755
* 57 2992
= 7791 2992
imp 7790 7792
imp 7739 7793
* 57 785
= 7795 8
* 57 3000
= 7797 1189
imp 7796 7798
imp 7739 7799
all 7800
* 57 1945
= 7802 8
* 57 6034
= 7804 372
imp 7803 7805
imp 7753 7806
all 7807
all 7808
spec 7769 2979 7780
spec 7809 1 7810
spec 7801 2979 7811
spec 7794 8 7812
mp 7739 7813 7785
* 57 57
= 7815 57
* 57 999
= 7817 999
imp 7816 7818
imp 7816 7819
= 7815 8
= 7817 809
imp 7821 7822
imp 7816 7823
all 7824
= 7815 20
= 7817 372
imp 7821 7827
imp 7826 7828
all 7829
all 7830
* 57 959
= 7832 372
imp 7762 7833
imp 7826 7834
all 7835
all 7836
all 7837
spec 7778 57 7779
spec 7838 57 7839
spec 7831 57 7840
spec 7825 57 7841
spec 7820 20 7842
spec 59 57 613
mp 7816 7843 7844
mp 7816 7845 7844
mp 7788 7814 7846
mp 7737 7786 7847
= 7733 61
imp 3051 7849
imp 1858 7850
* 57 5511
= 7852 65
imp 6124 7853
imp 1815 7854
all 7855
= 753 65
imp 281 7857
imp 1815 7858
all 7859
all 7860
spec 389 57 613
spec 7861 2883 7862
spec 7856 57 7863
spec 7851 5528 7864
mp 1858 7865 1869
mp 6115 7866 5664
subst 7734 7735 5528 7848 7867
* 2896 0
* 0 2896
= 7869 7870
spec 72 2883 613
spec 7871 57 7872
subst 7731 7732 5528 7868 7873
mp 7710 7730 7874
mp 6329 7875 6386
subst 7374 6257 6143 6328 7876
mp 7697 7709 7877
subst 7620 7634 7560 7696 7878
mp 7619 7633 7879
subst 7559 7561 5955 7618 7880
spec 353 7392 613
subst 7556 7557 5955 7881 7882
mp 7534 7555 7883
mp 5793 7884 5807
subst 7443 7448 5955 7533 7885
subst 7443 5955 5936 7447 7886
mp 7440 7441 7887
intro 7888
mp 7401 7438 7889
spec 7273 7347 7304
mp 7262 7891 7313
mp 7382 7892 613
mp 7397 7890 7893
mp 7391 7393 7894
intro 7895
mp 7383 7384 7896
mp 7362 7378 7897
s 7353
+ 7899 0
= 7900 20
imp 7901 95
all 7902
imp 7903 95
imp 7904 95
s 7364
+ 7906 0
= 7907 8
imp 7908 95
all 7909
imp 7910 95
imp 7911 95
imp 7912 7373
spec 343 7347 613
spec 7913 8 7914
+ 5884 20
s 7916
+ 7917 0
= 7918 7916
imp 7919 95
all 7920
imp 7921 95
+ 2890 8
spec 173 7923 613
+ 20 7899
+ 7925 0
= 7926 7916
imp 7927 95
all 7928
imp 7929 95
= 7918 7925
imp 7931 95
all 7932
imp 7933 95
+ 5901 113
s 7935
+ 7936 0
+ 113 7906
= 7937 7938
imp 7939 95
all 7940
imp 7941 95
+ 7938 0
= 7943 8
imp 7944 95
all 7945
imp 7946 95
= 7937 8
imp 7948 95
all 7949
imp 7950 95
imp 7947 7951
imp 7942 7952
+ 6129 128
s 7954
+ 7955 0
= 7956 20
imp 7957 95
all 7958
imp 7959 95
= 7956 8
imp 7961 95
all 7962
imp 7963 95
imp 109 7964
imp 7960 7965
all 7966
s 7347
+ 8 7968
s 7923
spec 126 7970 613
spec 7967 7969 7971
spec 7953 7923 7972
+ 7970 1
= 7974 7969
spec 7932 1 613
+ 7917 1
= 7977 0
= 0 7925
= 7925 0
+ 765 3512
+ 61 7981
+ 6390 7982
+ 3044 7981
= 7984 5954
+ 355 3521
+ 1621 7986
= 7987 5959
+ 61 7986
+ 6394 7989
= 7990 5965
imp 7988 7991
imp 926 7992
+ 766 3530
+ 1629 7994
= 7995 8
+ 61 7994
+ 1690 7997
= 7998 809
imp 7996 7999
imp 926 8000
all 8001
+ 780 5982
+ 1641 8003
= 8004 8
+ 61 8003
+ 1698 8006
= 8007 372
imp 8005 8008
imp 945 8009
all 8010
all 8011
spec 7664 7981 7665
spec 8012 57 8013
spec 8002 5954 8014
spec 7993 0 8015
mp 926 8016 994
= 3522 3521
= 3525 6017
imp 8018 8019
imp 775 8020
= 3534 809
imp 3532 8022
imp 775 8023
all 8024
+ 1082 5982
= 8026 8
+ 54 5982
+ 1743 8028
= 8029 372
imp 8027 8030
imp 814 8031
all 8032
all 8033
spec 7031 3512 7032
spec 8034 57 8035
spec 8025 3512 8036
spec 8021 8 8037
mp 775 8038 875
spec 3551 20 3564
mp 926 8040 994
mp 3546 8041 3567
mp 3514 8039 8042
mp 7985 8017 8043
= 7968 7982
= 7899 0
= 7925 7070
imp 8046 8047
imp 7068 8048
= 7906 0
= 7938 11
imp 8050 8051
imp 280 8052
all 8053
spec 3145 7968 3146
spec 8054 6390 8055
spec 8049 7982 8056
mp 6442 8057 6474
+ 57 7347
+ 57 7353
= 8060 0
+ 5531 6143
+ 3302 5527
= 8063 7981
+ 1618 5536
= 8065 7986
+ 5539 6151
= 8067 7989
imp 8066 8068
imp 926 8069
+ 1627 5972
= 8071 8
+ 1689 6159
= 8073 809
imp 8072 8074
imp 926 8075
all 8076
+ 1639 5984
= 8078 8
+ 1697 6167
= 8080 372
imp 8079 8081
imp 945 8082
all 8083
all 8084
spec 6708 5527 6709
spec 8085 57 8086
spec 8077 7981 8087
spec 8070 0 8088
mp 926 8089 994
= 3598 3524
imp 7591 8091
imp 1177 8092
= 3605 1189
imp 3604 8094
imp 1177 8095
all 8096
+ 1742 6034
= 8098 372
imp 7602 8099
imp 1194 8100
all 8101
all 8102
spec 5728 2979 5729
spec 8103 1 8104
spec 8097 3512 8105
spec 8093 8 8106
mp 1177 8107 1228
mp 3591 8108 7616
mp 8064 8090 8109
= 8060 5740
imp 7374 8111
imp 1830 8112
+ 57 7364
= 8114 11
imp 7701 8115
imp 1815 8116
all 8117
spec 1825 7347 1826
spec 8118 5531 8119
spec 8113 6143 8120
mp 5608 8121 5662
mp 7697 8122 7877
subst 8061 8062 7982 8110 8123
spec 353 7347 613
subst 8046 8059 7982 8124 8125
mp 8045 8058 8126
subst 7980 7983 5955 8044 8127
refl 7969
law 8129
subst 7979 7969 5955 8128 8130
= 7970 5955
= 7917 6117
= 7977 6119
imp 2105 8134
imp 8133 8135
= 7936 8
+ 7936 1
= 8138 11
imp 2105 8139
imp 8137 8140
all 8141
= 7955 8
+ 7955 20
= 8144 11
imp 281 8145
imp 8143 8146
all 8147
all 8148
spec 351 7970 613
spec 8149 1 8150
spec 8142 5955 8151
spec 8136 5747 8152
= 7917 0
+ 57 7923
+ 57 7916
= 8156 0
= 7923 7560
= 7916 0
= 8156 5740
imp 8159 8160
imp 1830 8161
= 7935 0
+ 57 7935
= 8164 11
imp 8163 8165
imp 1815 8166
all 8167
spec 1825 7923 1826
spec 8168 5531 8169
spec 8162 7560 8170
mp 5608 8171 5662
+ 6143 6390
+ 5527 3044
= 8174 3231
+ 5536 1621
= 8176 756
+ 6151 6394
= 8178 7566
imp 8177 8179
imp 775 8180
+ 5972 1629
= 8182 8
+ 6159 1690
= 8184 809
imp 8183 8185
imp 775 8186
all 8187
+ 5984 1641
= 8189 8
+ 6167 1698
= 8191 372
imp 8190 8192
imp 814 8193
all 8194
all 8195
spec 6184 3044 6185
spec 8196 57 8197
spec 8188 3231 8198
spec 8181 0 8199
mp 775 8200 875
+ 2992 2991
= 8202 3197
imp 2031 8203
imp 926 8204
+ 3000 1735
= 8206 809
imp 3204 8207
imp 926 8208
all 8209
+ 6034 1743
= 8211 372
imp 2039 8212
imp 945 8213
all 8214
all 8215
spec 6219 2978 6220
spec 8216 57 8217
spec 8210 2979 8218
spec 8205 8 8219
mp 926 8220 994
mp 3190 8221 6326
mp 8175 8201 8222
= 7916 6235
imp 281 8224
imp 6234 8225
= 7935 11
imp 1448 8227
imp 6239 8228
all 8229
spec 6250 8 6251
spec 8230 6143 8231
spec 8226 6390 8232
mp 6232 8233 6388
mp 6442 8234 6474
subst 8159 8173 7560 8223 8235
mp 8158 8172 8236
subst 8157 7561 5955 7618 8237
spec 353 7923 613
subst 8154 8155 5955 8238 8239
mp 8132 8153 8240
mp 5793 8241 5807
subst 7978 7448 5955 7533 8242
subst 7978 5955 7969 8131 8243
mp 7975 7976 8244
intro 8245
mp 7934 7973 8246
= 28 5884
imp 8248 95
all 8249
imp 8250 95
= 114 5901
imp 8252 95
all 8253
imp 8254 95
+ 5901 8
= 7943 8256
imp 8257 95
all 8258
imp 8259 95
imp 7911 8260
imp 8255 8261
= 129 6129
imp 8263 95
all 8264
imp 8265 95
+ 6129 8
= 135 8267
imp 8268 95
all 8269
imp 8270 95
imp 109 8271
imp 8266 8272
all 8273
spec 4966 2890 4967
spec 8274 7968 8275
spec 8262 8 8276
= 8 2890
imp 281 122
spec 111 8 613
spec 8279 2890 8280
= 0 5884
refl 2890
law 8283
subst 8282 2890 8 613 8284
mp 8278 8281 8285
mp 8251 8277 8286
mp 7904 8287 613
mp 7930 8247 8288
mp 7922 7924 8289
intro 8290
mp 7905 7915 8291
mp 7357 7898 8292
intro 8293
gen 8294
gen 8295
gen 8296
spec 7351 362 8297
spec 7345 128 8298
spec 7340 0 8299
mp 555 8300 613
mp 7335 7336 8301
intro 8302
mp 5481 7332 8303
intro 8304
intro 8305
mp 5485 5838 8306
intro 8307
mp 5488 5490 8308
intro 8309
imp 5372 5364
imp 5386 5378
all 8312
spec 219 128 613
spec 8313 540 8314
spec 8311 0 8315
mp 5358 8316 613
mp 553 8317 613
mp 555 8310 8318
intro 8319
intro 8320
mp 578 5470 8321
intro 8322
= 8 237
imp 5022 8324
= 161 520
imp 8326 95
all 8327
imp 8328 95
+ 5025 20
= 8330 362
imp 8331 95
all 8332
imp 8333 95
imp 8334 95
imp 8329 8335
imp 8336 95
imp 524 8337
imp 8338 95
imp 8325 8339
imp 8340 95
spec 5266 8 5325
mp 5235 8342 613
spec 5492 237 5833
spec 5253 8 8344
mp 5022 8345 613
intro 8346
mp 8325 613 8347
s 519
+ 8349 0
= 8350 5839
imp 8351 95
all 8352
imp 8353 95
imp 8354 2881
imp 536 8355
spec 5854 237 7327
spec 8356 8 8357
mp 542 8358 613
mp 569 8359 613
mp 8329 613 8360
+ 7333 8
= 8362 237
spec 8332 57 613
= 7338 362
imp 536 8365
spec 7345 237 8298
spec 8366 8 8367
mp 542 8368 613
mp 8363 8364 8369
intro 8370
mp 8334 8361 8371
intro 8372
intro 8373
mp 8338 8348 8374
intro 8375
mp 8341 8343 8376
intro 8377
imp 5410 5402
imp 5420 5412
all 8380
spec 219 237 613
spec 8381 540 8382
spec 8379 8 8383
mp 5397 8384 613
mp 539 8385 613
mp 542 8378 8386
intro 8387
intro 8388
mp 571 8323 8389
intro 8390
mp 562 613 613
intro 8392
intro 8393
mp 5357 613 8394
intro 8395
dne 8396
mp 562 8391 8397
intro 8398
mp 556 613 613
intro 8400
intro 8401
mp 5357 613 8402
intro 8403
dne 8404
mp 556 8399 8405
intro 8406
mp 549 613 613
intro 8408
intro 8409
mp 5396 613 8410
intro 8411
dne 8412
mp 549 8407 8413
intro 8414
mp 543 613 613
intro 8416
intro 8417
mp 5396 613 8418
intro 8419
dne 8420
mp 543 8415 8421
intro 8422
mp 5047 613 613
intro 8424
intro 8425
mp 5049 613 8426
intro 8427
dne 8428
mp 524 8429 613
mp 533 613 613
intro 8431
intro 8432
mp 5045 8430 8433
intro 8434
dne 8435
intro 8436
mp 534 8423 8437
intro 8438
mp 5232 613 613
intro 8440
intro 8441
mp 5234 613 8442
intro 8443
dne 8444
mp 524 8445 613
mp 528 613 613
intro 8447
intro 8448
mp 5230 8446 8449
intro 8450
dne 8451
intro 8452
mp 529 8439 8453
intro 8454
intro 8455
intro 8456
intro 8457
intro 8458
intro 8459
gen 8460
gen 8461
gen 8462
gen 8463
gen 8464
gen 8465
gen 8466
intro 8467
imp 118 95
= 16 20
spec 508 8 613
mp 212 613 613
intro 8472
intro 8473
mp 215 613 8474
intro 8475
dne 8476
imp 4899 95
imp 8478 677
spec 198 20 613
spec 8479 8 8480
mp 8469 8481 613
mp 211 8477 8482
spec 18 0 613
spec 17 8 8484
subst 1288 11 20 8483 8485
mp 8470 8471 8486
intro 8487
mp 510 613 8488
intro 8489
mp 213 613 613
intro 8491
intro 8492
mp 215 613 8493
intro 8494
dne 8495
mp 118 8496 613
subst 4977 0 1 8497 4979
spec 103 20 613
subst 677 1 0 8498 8499
mp 510 613 8500
intro 8501
mp 8469 8490 8502
intro 8503
dne 8504
intro 8505
gen 8506
gen 8507
gen 8508
mp 518 8468 8509
intro 8510
imp 293 183
+ 149 0
= 8513 128
imp 8514 95
imp 449 8515
imp 8516 95
imp 8517 95
all 8518
imp 8519 95
imp 299 8520
imp 8521 95
imp 8512 8522
imp 8523 95
imp 8524 95
all 8525
= 430 237
imp 8527 95
imp 322 8528
imp 8529 95
imp 8530 95
all 8531
imp 8532 95
imp 471 8533
imp 8534 95
imp 467 8535
imp 8536 95
imp 8537 95
all 8538
imp 8539 95
spec 479 20 613
spec 8540 8 8541
+ 8 76
= 8543 113
spec 2814 76 613
+ 20 149
= 8546 0
= 113 1
imp 8548 444
= 221 128
imp 8550 95
all 8551
imp 8552 95
= 148 237
imp 8554 95
imp 273 8555
imp 8556 95
imp 8557 95
all 8558
imp 8559 95
imp 8553 8560
imp 8561 95
imp 8549 8562
imp 8563 95
imp 8548 5471
+ 395 8
= 8566 237
imp 8567 95
all 8568
imp 8569 95
imp 8570 95
imp 449 8571
imp 8572 95
imp 8553 8573
imp 8574 95
imp 8565 8575
imp 8576 95
imp 8577 8514
imp 8564 8578
= 128 1
imp 8580 444
= 221 237
imp 8582 95
all 8583
imp 8584 95
= 10 362
imp 8586 95
all 8587
imp 8588 95
* 237 20
+ 8590 0
= 8591 362
imp 8592 95
imp 8589 8593
imp 8594 95
imp 8595 95
all 8596
imp 8597 95
imp 8585 8598
imp 8599 95
imp 8581 8600
imp 8601 95
imp 8580 3916
+ 369 8
= 8604 362
imp 8605 95
all 8606
imp 8607 95
imp 8608 95
imp 273 8609
imp 8610 95
imp 8585 8611
imp 8612 95
imp 8603 8613
imp 8614 95
imp 8615 276
imp 8602 8616
all 8617
= 450 519
imp 8619 95
imp 449 8620
imp 8621 95
imp 8622 95
all 8623
imp 8624 95
imp 299 8625
imp 8626 95
imp 445 8627
imp 8628 95
imp 293 3924
= 323 519
imp 8631 95
all 8632
imp 8633 95
imp 8634 95
imp 322 8635
imp 8636 95
imp 299 8637
imp 8638 95
imp 8630 8639
imp 8640 95
= 430 362
imp 8641 8642
imp 8629 8643
all 8644
all 8645
spec 492 113 613
spec 8646 20 8647
spec 8618 0 8648
spec 8579 8 8649
mp 8524 8650 613
mp 316 8651 613
* 0 20
+ 8653 8
+ 149 20
= 0 8655
= 8655 45
* 0 113
= 304 8658
spec 72 20 613
spec 8659 0 8660
refl 372
law 8662
subst 8657 76 8653 8661 8663
subst 8656 372 8654 8664 8663
+ 8 8653
= 28 45
spec 18 8 613
spec 8667 8653 8668
= 8546 28
refl 8543
law 8671
subst 8670 76 8653 8661 8672
subst 8547 8666 8654 8669 8673
subst 8547 8654 372 8665 8674
subst 8547 372 113 8652 8675
mp 8544 8545 8676
intro 8677
mp 2816 613 8678
intro 8679
gen 8680
mp 8526 8542 8681
intro 8682
dne 8683
intro 8684
gen 8685
gen 8686
gen 8687
mp 514 8511 8688
intro 8689
imp 293 95
imp 8548 293
+ 264 0
= 8693 237
imp 8694 95
imp 273 8695
imp 8696 95
imp 8697 95
all 8698
imp 8699 95
imp 8553 8700
imp 8701 95
imp 8692 8702
imp 8703 95
imp 8577 454
imp 8704 8705
imp 8553 8706
imp 8615 279
imp 8602 8708
imp 8585 8709
all 8710
imp 8642 95
imp 322 8712
imp 8713 95
imp 8641 8714
imp 8629 8715
imp 299 8716
all 8717
all 8718
spec 486 113 613
spec 8719 20 8720
spec 8711 8 8721
spec 8707 0 8722
= 1 20
imp 8724 95
= 5 113
imp 8726 95
all 8727
imp 8728 95
imp 2105 95
imp 8730 225
imp 103 8731
spec 202 1 613
spec 8732 20 8733
mp 8729 8734 8499
subst 183 1 20 613 2696
mp 293 613 8736
intro 8737
mp 8725 8735 8738
mp 299 8723 8739
mp 461 8740 613
mp 334 8741 613
mp 431 613 613
intro 8743
intro 8744
mp 433 8742 8745
intro 8746
dne 8747
mp 431 613 8748
intro 8749
+ 383 8
= 8751 0
mp 318 613 613
intro 8753
intro 8754
mp 333 613 8755
intro 8756
dne 8757
mp 293 8758 613
spec 6 0 613
= 8751 16
= 383 0
= 383 8653
refl 75
law 8764
subst 8763 20 1 613 8765
subst 8762 765 1 1497 8766
refl 430
law 8768
subst 8761 75 1 8767 8769
subst 8752 5 0 8760 8770
subst 8752 0 113 8759 8771
mp 431 613 8772
intro 8773
mp 8691 8750 8774
intro 8775
dne 8776
intro 8777
intro 8778
gen 8779
gen 8780
gen 8781
gen 8782
mp 493 8690 8783
intro 8784
mp 458 613 613
intro 8786
intro 8787
mp 460 613 8788
intro 8789
dne 8790
mp 299 8791 613
= 161 128
imp 8793 95
all 8794
imp 8795 95
= 8751 128
imp 8797 95
imp 8796 8798
imp 8799 95
+ 395 20
= 8801 237
imp 8802 95
all 8803
imp 8804 95
imp 8805 95
imp 8796 8806
imp 8807 95
imp 263 8803
imp 8809 95
+ 391 0
= 8811 362
imp 8812 95
imp 8589 8813
imp 8814 95
= 8 20
imp 8816 95
imp 1448 8817
= 161 237
imp 8819 95
all 8820
imp 8821 95
+ 264 8
= 8823 237
imp 8824 95
imp 8822 8825
imp 8826 95
= 259 362
imp 8828 95
all 8829
imp 8830 95
+ 391 20
= 8832 362
imp 8833 95
imp 8831 8834
imp 8835 95
* 237 8
+ 8837 0
= 8838 362
imp 8839 95
imp 8589 8840
imp 8841 95
imp 2645 282
imp 8843 95
imp 8842 8844
imp 8836 8845
= 236 519
imp 8847 95
all 8848
imp 8849 95
* 362 237
+ 8851 113
= 8852 519
imp 8853 95
imp 8850 8854
imp 8855 95
= 10 519
imp 8857 95
all 8858
imp 8859 95
* 362 8
+ 8861 0
= 8862 519
imp 8863 95
imp 8860 8864
imp 8865 95
imp 1448 95
imp 2650 8867
imp 8868 95
imp 8866 8869
imp 8856 8870
all 8871
= 259 636
imp 8873 95
all 8874
imp 8875 95
* 519 362
+ 8877 20
= 8878 636
imp 8879 95
imp 8876 8880
imp 8881 95
= 10 636
imp 8883 95
all 8884
imp 8885 95
* 519 8
+ 8887 0
= 8888 636
imp 8889 95
imp 8886 8890
imp 8891 95
imp 4803 282
imp 8893 95
imp 8892 8894
imp 8882 8895
all 8896
all 8897
= 259 647
imp 8899 95
all 8900
imp 8901 95
* 636 113
+ 8903 20
= 8904 647
imp 8905 95
imp 8902 8906
imp 8907 95
= 10 647
imp 8909 95
all 8910
imp 8911 95
* 636 8
+ 8913 0
= 8914 647
imp 8915 95
imp 8912 8916
imp 8917 95
imp 8918 284
imp 8908 8919
all 8920
all 8921
all 8922
v n10
= 265 8924
imp 8925 95
imp 263 8926
imp 8927 95
= 275 8924
imp 8929 95
imp 273 8930
imp 8931 95
imp 8932 284
imp 8928 8933
all 8934
all 8935
all 8936
all 8937
spec 291 237 613
spec 8938 128 8939
spec 8923 113 8940
spec 8898 8 8941
spec 8872 0 8942
spec 8846 20 8943
mp 8827 8944 613
mp 8810 8945 613
mp 8816 613 613
intro 8947
intro 8948
mp 8818 8946 8949
intro 8950
dne 8951
subst 8815 8 20 8952 613
intro 8953
mp 263 613 613
mp 8802 8955 613
intro 8956
mp 8810 8954 8957
mp 269 613 8958
intro 8959
gen 8960
mp 8804 613 8961
intro 8962
dne 8963
intro 8964
mp 8805 613 613
intro 8966
intro 8967
mp 8807 613 8968
intro 8969
dne 8970
mp 8805 8965 8971
intro 8972
mp 8796 613 613
intro 8974
intro 8975
mp 8807 613 8976
intro 8977
dne 8978
mp 8796 8973 8979
intro 8980
= 8 128
imp 8548 8982
imp 8553 8808
imp 8984 95
imp 8983 8985
mp 8984 613 613
intro 8987
intro 8988
mp 8986 613 8989
intro 8990
dne 8991
mp 8553 8992 613
mp 8808 8981 8993
intro 8994
mp 451 613 613
intro 8996
intro 8997
mp 453 613 8998
intro 8999
dne 9000
mp 451 8995 9001
intro 9002
mp 449 613 613
intro 9004
intro 9005
mp 453 613 9006
intro 9007
dne 9008
mp 449 9003 9009
intro 9010
mp 454 9011 613
mp 8800 613 9012
intro 9013
gen 9014
mp 456 8792 9015
intro 9016
dne 9017
intro 9018
intro 9019
intro 9020
gen 9021
gen 9022
gen 9023
gen 9024
mp 487 8785 9025
intro 9026
= 430 128
imp 9028 95
imp 322 9029
imp 9030 95
imp 9031 95
all 9032
imp 9033 95
imp 9034 95
all 9035
imp 9036 95
imp 225 9037
spec 442 8 613
spec 9038 0 9039
spec 8732 0 8733
spec 103 0 613
mp 103 9041 9042
subst 183 1 0 613 2696
mp 183 613 9044
intro 9045
mp 8730 9043 9046
mp 225 9040 9047
imp 8526 95
imp 8548 183
imp 279 95
all 9051
imp 9052 95
imp 8553 9053
imp 9054 95
imp 9050 9055
imp 9056 95
imp 9057 95
all 9058
imp 9059 95
spec 9058 8 613
imp 454 8704
imp 279 8602
all 9063
imp 8714 8629
all 9065
all 9066
spec 465 113 613
spec 9067 20 9068
spec 9064 8 9069
spec 9062 0 9070
mp 434 9071 613
mp 461 9061 9072
intro 9073
mp 9060 613 9074
intro 9075
gen 9076
mp 436 613 9077
intro 9078
dne 9079
mp 9049 613 9080
intro 9081
gen 9082
mp 439 9048 9083
intro 9084
dne 9085
mp 478 613 9086
intro 9087
imp 183 2690
* 8 1
+ 9090 0
= 9091 20
imp 9092 95
imp 231 9093
imp 9094 95
imp 9095 95
all 9096
imp 9097 95
imp 225 9098
imp 9099 95
imp 9089 9100
imp 9101 95
spec 476 1 613
intro 2696
mp 9089 613 9104
imp 225 8730
spec 181 1 613
spec 9106 0 9107
mp 225 9108 613
subst 4977 0 1 613 4979
mp 2105 9109 9110
intro 9111
dne 9112
intro 9113
mp 9099 9105 9114
intro 9115
mp 9102 9103 9116
intro 9117
mp 478 613 9118
intro 9119
mp 184 9088 9120
intro 9121
dne 9122
gen 9123
gen 9124
mp 480 9027 9125
intro 9126
spec 9106 20 9107
= 221 160
imp 9129 95
all 9130
imp 9131 95
imp 178 225
imp 9132 9133
spec 3802 185 3803
spec 9134 20 9135
imp 103 410
spec 167 1 613
spec 9137 0 9138
mp 103 9139 9042
mp 410 9136 9140
mp 322 613 613
intro 9142
intro 9143
mp 433 613 9144
intro 9145
dne 9146
mp 322 9141 9147
mp 299 9128 9148
refl 20
law 9150
subst 317 20 1 613 9151
mp 8724 9149 9152
intro 9153
dne 9154
intro 9155
mp 445 613 9156
spec 455 0 613
mp 434 9158 613
intro 9159
intro 9160
mp 458 9157 9161
intro 9162
intro 9163
gen 9164
gen 9165
gen 9166
gen 9167
mp 466 9127 9168
intro 9169
spec 226 0 613
mp 225 9171 613
imp 8520 95
all 9173
imp 9174 95
imp 8533 95
all 9176
imp 9177 95
subst 494 8 185 613 2844
= 10 160
imp 9180 95
all 9181
imp 9182 95
* 160 0
+ 9184 8
= 9185 128
imp 9186 95
all 9187
imp 9188 95
imp 9189 95
imp 9183 9190
imp 9191 95
imp 9192 95
all 9193
spec 428 0 613
spec 427 20 9195
= 10 235
imp 9197 95
all 9198
imp 9199 95
* 258 8
+ 9201 0
= 9202 237
imp 9203 95
imp 9200 9204
imp 9205 95
imp 9206 95
all 9207
imp 9208 95
imp 9209 95
all 9210
imp 9211 95
= 10 238
imp 9213 95
all 9214
imp 9215 95
+ 243 0
= 9217 362
imp 9218 95
imp 9216 9219
imp 9220 95
imp 9221 95
all 9222
imp 9223 95
imp 9224 95
all 9225
imp 9226 95
spec 9225 0 613
= 161 258
imp 9229 95
all 9230
imp 9231 95
imp 9232 9187
imp 9233 95
spec 9207 8 613
mp 9232 613 613
mp 9186 9236 613
intro 9237
mp 9234 9235 9238
intro 9239
mp 9209 9228 9240
intro 9241
mp 9227 613 9242
intro 9243
gen 9244
mp 9188 613 9245
intro 9246
dne 9247
intro 9248
mp 9189 613 613
intro 9250
intro 9251
mp 9191 613 9252
intro 9253
dne 9254
mp 9189 9249 9255
intro 9256
mp 9183 613 613
intro 9258
intro 9259
mp 9191 613 9260
intro 9261
dne 9262
mp 9183 9257 9263
intro 9264
mp 9192 9265 613
mp 9212 613 9266
intro 9267
gen 9268
mp 9194 9196 9269
intro 9270
dne 9271
subst 9178 185 8 9179 9272
mp 9175 613 9273
intro 9274
gen 9275
mp 188 9172 9276
intro 9277
dne 9278
intro 9279
gen 9280
gen 9281
mp 443 9170 9282
intro 9283
= 417 160
imp 9285 95
all 9286
imp 9287 95
imp 9288 95
imp 415 9289
imp 9290 95
imp 9291 95
all 9292
imp 9293 95
imp 427 9294
all 9295
= 9185 1
imp 9297 95
all 9298
imp 9299 95
imp 9300 95
imp 9183 9301
imp 9302 95
imp 9303 95
all 9304
imp 9305 95
ind 427
+ 64 1
= 9308 1
imp 9309 95
all 9310
imp 9311 95
imp 9312 95
imp 410 9313
imp 9314 95
spec 9304 1 613
spec 410 0 613
mp 410 613 9317
* 185 1
+ 9319 1
= 9320 1
spec 9310 1 613
* 9 1
+ 9323 1
= 9324 0
mul0 185
law 9326
add0 9319
law 9328
subst 9325 9319 1 9327 9329
mp 9321 9322 9330
intro 9331
mp 9312 9318 9332
intro 9333
mp 9315 9316 9334
intro 9335
mp 9306 9307 9336
+ 246 8
= 9338 258
imp 9339 95
all 9340
imp 9341 95
imp 9342 95
imp 9200 9343
imp 9344 95
imp 9345 95
all 9346
imp 9347 95
mp 421 613 613
intro 9349
intro 9350
mp 423 613 9351
intro 9352
dne 9353
* 238 0
+ 9355 8
= 9356 235
imp 9357 95
all 9358
imp 9359 95
imp 9360 95
imp 9216 9361
imp 9362 95
imp 9363 95
all 9364
imp 9365 95
= 9 258
imp 9367 95
s 160
+ 9369 0
= 9370 235
imp 9371 95
all 9372
imp 9373 95
+ 246 160
= 9375 258
imp 9376 95
all 9377
imp 9378 95
imp 9379 95
imp 9374 9380
imp 9381 95
spec 9364 9 613
= 161 235
imp 9384 95
all 9385
imp 9386 95
imp 4151 95
s 258
+ 9389 0
= 9390 8
imp 9391 95
all 9392
imp 9393 95
imp 9388 9394
imp 5502 9395
spec 202 9 613
spec 9396 258 9397
mp 9387 9398 613
mp 9368 9399 613
mp 9374 613 9400
+ 416 9
= 9402 160
spec 9377 0 613
+ 243 160
= 9405 0
s 417
+ 243 20
s 9408
= 9409 185
refl 9407
law 9411
subst 9410 417 20 613 9412
addS 416 8
law 9414
subst 9406 9407 160 9413 9415
mp 9403 9404 9416
intro 9417
mp 9379 9401 9418
intro 9419
mp 9382 9383 9420
intro 9421
mp 9366 613 9422
intro 9423
= 221 235
imp 9425 95
all 9426
imp 9427 95
+ 246 1
= 9429 258
imp 9430 95
all 9431
imp 9432 95
imp 9433 95
imp 9428 9434
imp 9435 95
spec 9364 1 613
spec 410 113 613
mp 9428 613 9438
* 258 185
+ 9440 1
= 9441 160
spec 9431 185 613
* 235 9
+ 9444 1
= 9445 0
+ 416 258
+ 243 235
= 9448 0
+ 70 0
+ 70 160
= 9450 9451
= 0 235
= 0 160
refl 9
law 9455
subst 9454 9 258 613 9456
refl 258
law 9458
subst 9453 258 9 9457 9459
+ 64 9
refl 9461
law 9462
subst 9452 9 258 9460 9463
subst 9449 9402 160 9416 9464
mulS 258 0
law 9466
add0 9440
law 9468
subst 9446 9440 9447 9467 9469
subst 9446 9447 160 9465 9470
mp 9442 9443 9471
intro 9472
mp 9433 9439 9473
intro 9474
mp 9436 9437 9475
intro 9476
mp 9366 613 9477
intro 9478
mp 9368 9424 9479
intro 9480
dne 9481
mp 9366 613 9482
intro 9483
gen 9484
mp 420 9354 9485
intro 9486
dne 9487
intro 9488
mp 415 613 613
intro 9490
intro 9491
mp 423 613 9492
intro 9493
dne 9494
mp 415 9489 9495
mp 9348 613 9496
intro 9497
gen 9498
mp 426 613 9499
intro 9500
dne 9501
intro 9502
gen 9503
mp 9296 9337 9504
gen 9505
mp 429 9284 9506
intro 9507
gen 9140
mp 411 9508 9509
intro 9510
+ 8837 128
* 362 9512
= 9513 0
* 391 0
+ 9515 393
* 8851 8
* 362 128
+ 9517 9518
= 9519 0
+ 76 393
+ 149 9518
= 9522 8513
refl 9521
law 9524
subst 9523 393 8 613 9525
+ 70 9518
= 9519 9527
refl 9516
law 9529
subst 9528 391 20 613 9530
subst 9520 9521 372 9526 9531
* 128 237
* 0 9533
* 113 237
+ 9534 9535
= 0 9519
+ 9534 393
* 237 362
* 8 9539
+ 9540 9518
+ 9540 0
= 9541 9542
* 0 362
= 367 9544
spec 72 237 613
spec 9545 113 9546
refl 9538
law 9548
subst 9543 393 9535 9547 9549
+ 0 9518
= 9519 9551
= 9517 0
* 9533 0
* 9539 8
= 9555 0
* 0 237
* 128 9557
* 8 362
* 237 9559
= 9560 0
* 0 128
* 9562 237
* 8 237
* 9564 0
* 8 369
= 9565 9566
spec 92 0 613
spec 91 128 9568
spec 9567 237 9569
* 395 237
* 8837 362
= 9572 9544
= 369 9557
spec 72 128 613
spec 9574 0 9575
refl 9571
law 9577
subst 9573 395 9562 9576 9578
= 0 9572
* 8837 0
* 237 65
= 9581 9582
* 8861 0
* 362 65
= 9584 9585
all 9586
spec 92 128 613
spec 9587 0 9588
spec 9583 237 9589
subst 9580 9571 9558 9590 9578
subst 9561 9571 9563 9579 9591
subst 9561 9563 9534 9570 9592
* 128 369
* 237 8861
= 9595 369
spec 9545 0 9546
refl 9594
law 9598
subst 9596 369 9557 9597 9599
* 9539 0
* 237 367
= 9601 9602
spec 9587 237 9588
spec 9603 0 9604
subst 9556 9594 9558 9600 9605
subst 9556 9558 9534 9593 9606
= 9517 70
spec 9545 128 9546
refl 9515
law 9610
subst 9608 391 9533 9609 9611
subst 9553 9554 9534 9607 9612
subst 9552 9515 9534 9613 9530
subst 9520 9538 9536 9550 9614
subst 9537 9516 9536 9615 9530
+ 9562 113
* 237 9617
+ 9564 128
* 362 9619
= 9620 0
* 237 9562
+ 9622 393
* 362 9564
+ 9624 9518
= 9625 0
= 9625 9551
= 9624 0
* 0 391
* 8 8851
= 9630 65
refl 9629
law 9632
subst 9631 391 9533 9609 9633
* 9557 128
* 9559 0
* 8 367
= 9636 9637
spec 91 237 9568
spec 9638 128 9639
* 369 128
* 8861 237
= 9642 9557
refl 9641
law 9644
subst 9643 369 9557 9597 9645
= 0 9642
* 8887 0
* 519 65
= 9648 9649
all 9650
spec 92 237 613
spec 9651 0 9652
spec 9586 128 9653
subst 9647 9641 9622 9654 9645
subst 9628 9641 9635 9646 9655
subst 9628 9635 9629 9640 9656
subst 9628 9629 9534 9634 9657
refl 9623
law 9659
subst 9627 9622 9534 9658 9660
subst 9626 9538 9536 9550 9661
+ 9564 0
* 362 9663
+ 9624 367
= 9664 9665
* 519 11
* 519 0
+ 8887 9668
= 9667 9669
all 9670
spec 80 237 613
spec 9671 9562 9672
spec 9666 113 9673
subst 9621 9623 9536 9662 9674
= 9513 367
+ 0 128
= 9512 9677
refl 396
law 9679
subst 9678 395 9562 9576 9680
refl 397
law 9682
subst 9676 396 9617 9681 9683
subst 9514 9618 9536 9675 9684
subst 9514 9536 9516 9616 9685
subst 9514 9516 372 9532 9686
intro 9687
intro 9688
gen 9689
gen 9690
gen 9691
gen 9692
gen 9693
gen 9694
mp 406 9511 9695
intro 9696
= 264 0
* 8 20
* 20 113
= 9700 76
refl 9699
law 9702
subst 9701 20 0 613 9703
= 264 8658
refl 383
law 9706
subst 9705 113 8 613 9707
subst 9698 9699 65 9704 9708
intro 9709
intro 9710
gen 9711
gen 9712
gen 9713
gen 9714
mp 390 9697 9715
intro 9716
+ 8887 237
+ 8861 128
+ 9718 9719
= 9720 0
* 363 0
+ 9722 365
+ 519 362
* 9724 8
+ 9725 3968
= 9726 0
+ 76 365
+ 149 3968
= 9729 8513
refl 9728
law 9731
subst 9730 365 8 613 9732
+ 70 3968
= 9726 9734
refl 9723
law 9736
subst 9735 363 20 613 9737
subst 9727 9728 372 9733 9738
+ 9544 1047
+ 9557 9740
= 0 9726
+ 9557 9544
+ 9743 1047
* 8 519
+ 9559 9745
+ 9746 0
+ 9745 0
+ 9559 9748
= 9747 9749
* 20 519
+ 9751 8
+ 9752 0
+ 9751 11
= 9753 9754
all 9755
spec 26 9557 613
spec 9756 9544 9757
spec 9750 1047 9758
+ 9743 365
+ 9746 3968
= 9761 9747
= 557 5178
spec 18 128 613
spec 9763 113 9764
refl 9760
law 9766
subst 9762 365 1047 9765 9767
+ 0 3968
= 9726 9769
= 9725 0
+ 237 362
* 9772 0
+ 362 519
* 9774 8
= 9775 0
+ 369 367
+ 8861 8887
= 9778 0
+ 9557 367
+ 9559 8887
+ 9559 0
= 9781 9782
* 0 519
= 9668 9784
spec 72 362 613
spec 9785 0 9786
refl 9780
law 9788
subst 9783 367 9544 9787 9789
+ 0 8887
= 9778 9791
refl 9777
law 9793
subst 9792 369 9557 9597 9794
subst 9779 9780 9743 9790 9795
* 9774 0
+ 367 9668
= 9797 9798
+ 519 8
* 9800 0
+ 9668 65
= 9801 9802
all 9803
spec 86 237 613
spec 9804 362 9805
spec 9799 0 9806
subst 9776 9777 9743 9796 9807
= 9725 70
spec 5187 237 5188
refl 9722
law 9811
subst 9809 363 9772 9810 9812
subst 9771 9773 9743 9808 9813
subst 9770 9722 9743 9814 9737
subst 9727 9760 9744 9768 9815
subst 9727 9744 9741 9759 9816
subst 9742 9723 9741 9817 9737
+ 9544 128
+ 9557 113
+ 9819 9820
+ 9745 237
+ 9559 128
+ 9822 9823
= 9824 0
+ 9557 1047
+ 9544 9826
+ 9745 9782
= 9828 9749
* 20 636
+ 9830 11
+ 9830 0
+ 8 9832
= 9831 9833
all 9834
spec 37 9544 613
spec 9835 9557 9836
spec 9829 1047 9837
+ 128 9820
+ 9544 9839
+ 237 9823
+ 9745 9841
= 9842 9748
= 9841 0
+ 9557 365
+ 9559 3968
= 9846 9782
refl 9845
law 9848
subst 9847 365 1047 9765 9849
+ 237 9782
+ 9559 557
= 9851 9852
+ 362 11
+ 8 544
= 9854 9855
all 9856
spec 37 128 613
spec 9857 9557 9858
spec 9853 113 9859
subst 9844 9845 9826 9850 9860
refl 9840
law 9862
subst 9843 9839 9826 9861 9863
+ 9822 0
+ 9745 557
= 9865 9866
+ 9830 8
+ 9868 0
= 9869 9831
all 9870
spec 26 9544 613
spec 9871 128 9872
spec 9867 9820 9873
subst 9825 9840 9827 9864 9874
subst 9825 9827 9741 9838 9875
+ 9819 370
+ 9822 9719
= 9878 9865
= 9719 9677
refl 370
law 9881
subst 9880 369 9557 9597 9882
refl 9877
law 9884
subst 9879 370 9820 9883 9885
+ 0 9719
= 9720 9887
= 9718 5178
refl 368
law 9890
subst 9889 367 9544 9787 9891
refl 371
law 9893
subst 9888 368 9819 9892 9894
subst 9721 9877 9821 9886 9895
subst 9721 9821 9741 9876 9896
subst 9721 9741 9723 9818 9897
subst 9721 9723 372 9739 9898
intro 9899
intro 9900
gen 9901
gen 9902
gen 9903
gen 9904
gen 9905
gen 9906
gen 9907
mp 382 9717 9908
intro 9909
+ 766 8
= 0 9911
= 9911 0
= 9911 16
refl 356
law 9915
subst 9914 355 1 1486 9916
subst 9913 5 0 8760 9917
subst 9912 356 0 9918 9916
subst 281 0 356 9919 613
intro 9920
gen 9921
gen 9922
gen 9923
mp 361 9910 9924
intro 9925
spec 17 57 8484
= 0 2908
= 2908 0
s 2
s 1525
= 9931 185
refl 9930
law 9933
subst 9932 2 0 1460 9934
addS 0 1
law 9936
subst 9929 9930 185 9935 9937
refl 6788
law 9939
subst 9928 6788 185 9938 9940
subst 4145 6788 221 9927 9941
gen 9942
mp 354 9926 9943
intro 9944
= 707 28
refl 691
law 9947
subst 9946 20 0 613 9948
+ 0 113
= 365 9950
refl 345
law 9952
subst 9951 113 8 613 9953
subst 4721 691 11 9949 9954
intro 9955
intro 9956
gen 9957
gen 9958
gen 9959
gen 9960
mp 352 9945 9961
intro 9962
imp 196 95
spec 233 0 613
spec 232 8 9965
mp 9964 9966 613
mp 178 613 9967
intro 9968
dne 9969
intro 9970
gen 9971
gen 9972
mp 344 9963 9973
intro 9974
imp 667 307
imp 9976 95
= 113 20
imp 9978 95
imp 105 9979
= 236 237
imp 9981 95
all 9982
imp 9983 95
+ 274 113
= 9985 237
imp 9986 95
imp 9984 9987
imp 9988 95
= 572 362
imp 9990 95
all 9991
imp 9992 95
+ 8590 128
= 9994 362
imp 9995 95
imp 9993 9996
imp 9997 95
imp 1266 95
imp 40 9999
imp 10000 95
imp 8842 10001
imp 9998 10002
= 564 519
imp 10004 95
all 10005
imp 10006 95
* 362 113
+ 10008 237
= 10009 519
imp 10010 95
imp 10007 10011
imp 10012 95
imp 1272 95
imp 280 10014
imp 10015 95
imp 8866 10016
imp 10013 10017
all 10018
* 519 128
+ 10020 20
= 10021 636
imp 10022 95
imp 8876 10023
imp 10024 95
imp 8892 8844
imp 10025 10026
all 10027
all 10028
spec 8923 8 8940
spec 10029 113 10030
spec 10019 0 10031
spec 10003 20 10032
mp 9989 10033 613
mp 8810 10034 613
mp 9978 613 613
intro 10036
intro 10037
mp 9980 10035 10038
intro 10039
dne 10040
intro 10041
mp 8810 10042 8957
mp 9978 613 10043
intro 10044
gen 10045
mp 8804 613 10046
intro 10047
dne 10048
intro 10049
mp 8805 10050 8971
intro 10051
mp 8796 10052 8979
intro 10053
= 1 113
imp 10055 95
= 5 128
imp 10057 95
all 10058
imp 10059 95
spec 8732 113 8733
spec 103 113 613
mp 10060 10061 10062
subst 183 1 113 613 2696
mp 8548 613 10064
intro 10065
mp 10056 10063 10066
mp 8553 8992 10067
mp 8808 10054 10068
intro 10069
mp 667 613 613
mp 306 10071 613
intro 10072
mp 9977 10070 10073
mp 40 613 10074
intro 10075
gen 10076
mp 308 613 10077
intro 10078
dne 10079
intro 10080
mp 309 613 613
intro 10082
intro 10083
mp 311 613 10084
intro 10085
dne 10086
mp 309 10081 10087
intro 10088
mp 303 613 613
intro 10090
intro 10091
mp 311 613 10092
intro 10093
dne 10094
mp 303 10089 10095
intro 10096
mp 313 613 613
intro 10098
intro 10099
mp 315 613 10100
intro 10101
dne 10102
mp 299 10103 8739
mp 312 10097 10104
mp 105 613 10105
intro 10106
subst 4977 0 113 8759 4979
mp 295 613 613
intro 10109
intro 10110
mp 315 613 10111
intro 10112
dne 10113
mp 293 10114 613
subst 281 113 0 10108 10115
mp 105 613 10116
intro 10117
mp 8691 10107 10118
intro 10119
dne 10120
intro 10121
intro 10122
gen 10123
gen 10124
gen 10125
gen 10126
mp 340 9975 10127
intro 10128
= 237 185
imp 10130 95
all 10131
spec 226 128 613
= 221 258
imp 10134 95
all 10135
imp 10136 95
imp 672 225
imp 9428 10138
spec 3802 160 3803
spec 10139 128 10140
spec 9137 20 9138
mp 8729 10142 8499
mp 10137 10141 10143
intro 8955
intro 10145
mp 268 613 10146
intro 10147
dne 10148
mp 263 10144 10149
mp 8585 10133 10150
= 128 20
imp 280 95
imp 10152 10153
imp 10154 95
= 236 9
imp 10156 95
all 10157
imp 10158 95
* 185 128
+ 10160 113
= 10161 362
imp 10162 95
imp 10159 10163
imp 10164 95
* 185 20
+ 10166 8
= 10167 362
imp 10168 95
imp 165 10169
imp 10170 95
= 544 8
imp 10172 95
all 10173
imp 10174 95
imp 617 1272
imp 10175 10176
spec 206 128 613
spec 10177 20 10178
= 259 160
imp 10180 95
all 10181
imp 10182 95
* 9 113
+ 10184 20
= 10185 519
+ 64 128
= 10187 519
imp 10188 677
imp 10186 10189
imp 10183 10190
= 236 258
imp 10192 95
all 10193
imp 10194 95
* 160 8
+ 10196 113
= 10197 636
+ 9184 237
= 10199 636
imp 10200 196
imp 10198 10201
imp 10195 10202
all 10203
= 572 235
imp 10205 95
all 10206
imp 10207 95
+ 9201 128
= 10209 647
+ 416 20
= 10211 647
imp 10212 196
imp 10210 10213
imp 10208 10214
all 10215
all 10216
= 244 8924
= 247 8924
imp 10219 196
imp 10218 10220
imp 242 10221
all 10222
all 10223
all 10224
v n11
= 244 10226
= 247 10226
imp 10228 196
imp 10227 10229
imp 242 10230
all 10231
all 10232
all 10233
all 10234
spec 256 362 613
spec 10235 0 10236
spec 10225 8 10237
spec 10217 113 10238
spec 10204 20 10239
spec 10191 128 10240
mp 165 10241 613
mp 10168 10242 613
mp 10162 10243 613
mp 4957 10179 10244
= 572 160
imp 10246 95
all 10247
imp 10248 95
* 9 237
+ 10250 128
= 10251 519
+ 64 20
= 10253 519
imp 10254 617
imp 10252 10255
imp 10249 10256
= 564 258
imp 10258 95
all 10259
imp 10260 95
+ 10196 237
= 10262 636
+ 9184 113
= 10264 636
imp 10265 196
imp 10263 10266
imp 10261 10267
all 10268
= 8350 235
imp 10270 95
all 10271
imp 10272 95
+ 9201 362
= 10274 647
imp 10275 10213
imp 10273 10276
all 10277
all 10278
spec 10225 113 10237
spec 10279 8 10280
spec 10269 128 10281
spec 10257 20 10282
mp 10159 10283 613
mp 10162 10284 613
mp 10168 10285 613
mp 586 10245 10286
mp 10152 613 10287
+ 10160 8
= 10161 10289
= 9677 45
imp 10291 10152
= 5178 16
imp 10293 2650
all 10294
spec 49 113 613
spec 10295 8 10296
spec 10292 10160 10297
= 10251 0
= 519 0
= 10185 10253
subst 3916 128 20 10287 5165
refl 10167
law 10303
subst 10301 20 128 10302 10304
= 0 10185
subst 10306 10167 362 613 10304
subst 10300 10167 10289 10305 10307
subst 10299 362 10289 10308 613
mp 10290 10298 10309
mp 280 10288 10310
intro 10311
intro 10312
mp 10168 613 613
intro 10314
intro 10315
mp 10170 613 10316
intro 10317
dne 10318
mp 10168 10313 10319
intro 10320
mp 165 613 613
intro 10322
intro 10323
mp 10170 613 10324
intro 10325
dne 10326
mp 165 10321 10327
intro 10328
+ 8658 20
= 10330 519
imp 10331 95
imp 5502 10332
imp 10333 95
subst 10334 237 185 613 613
mp 10171 10329 10335
intro 10336
mp 10162 613 613
intro 10338
intro 10339
mp 10164 613 10340
intro 10341
dne 10342
mp 10162 10337 10343
intro 10344
mp 10159 613 613
intro 10346
intro 10347
mp 10164 613 10348
intro 10349
dne 10350
mp 10159 10345 10351
intro 10352
= 572 8
imp 10354 95
all 10355
imp 10356 95
+ 9557 128
= 10358 519
imp 10359 95
imp 10357 10360
imp 10361 95
subst 10362 237 185 613 613
mp 10165 10353 10363
mp 10155 613 10364
intro 10365
gen 10366
mp 10132 10151 10367
intro 10368
dne 10369
intro 10370
intro 10371
gen 10372
gen 10373
gen 10374
gen 10375
gen 10376
gen 10377
mp 292 10129 10378
intro 10379
* 238 20
+ 10381 128
s 10382
+ 10383 0
= 10384 10382
imp 10385 95
all 10386
imp 10387 95
spec 173 244 613
* 238 8
+ 10390 113
+ 10391 0
= 10392 10382
imp 10393 95
all 10394
imp 10395 95
= 10384 10391
imp 10397 95
all 10398
imp 10399 95
* 563 113
+ 10401 237
s 10402
+ 10403 0
* 563 20
+ 10405 128
= 10404 10406
imp 10407 95
all 10408
imp 10409 95
+ 10406 0
= 10411 8
imp 10412 95
all 10413
imp 10414 95
= 10404 8
imp 10416 95
all 10417
imp 10418 95
imp 10415 10419
imp 10410 10420
* 8349 128
+ 10422 362
s 10423
+ 10424 0
= 10425 20
imp 10426 95
all 10427
imp 10428 95
= 10425 8
imp 10430 95
all 10431
imp 10432 95
imp 109 10433
imp 10429 10434
all 10435
s 244
spec 126 10437 613
spec 10436 247 10438
spec 10421 244 10439
+ 10381 238
+ 10441 0
= 10442 10391
imp 10443 95
all 10444
imp 10445 95
= 10384 10441
imp 10447 95
all 10448
imp 10449 95
+ 10401 563
= 10404 10451
imp 10452 95
all 10453
imp 10454 95
+ 10451 0
= 10456 8
imp 10457 95
all 10458
imp 10459 95
imp 10460 10419
imp 10455 10461
spec 10436 9448 10438
spec 10462 247 10463
+ 10381 235
+ 10465 0
= 10466 10441
imp 10467 95
all 10468
imp 10469 95
= 10384 10465
imp 10471 95
all 10472
imp 10473 95
+ 10401 238
= 10404 10475
imp 10476 95
all 10477
imp 10478 95
+ 10475 0
= 10480 8
imp 10481 95
all 10482
imp 10483 95
imp 10484 10419
imp 10479 10485
+ 243 258
spec 10436 10487 10438
spec 10486 9448 10488
= 10437 10487
= 10383 0
imp 10491 10419
spec 111 10437 613
spec 10492 10487 10493
= 0 10465
addS 243 113
law 10496
refl 10487
law 10498
subst 10495 10487 10437 10497 10499
mp 10490 10494 10500
mp 10474 10489 10501
+ 10381 0
= 10503 10381
imp 10504 95
all 10505
imp 10506 95
+ 10401 0
= 10508 10401
imp 10509 95
all 10510
imp 10511 95
+ 10401 8
= 10480 10513
imp 10514 95
all 10515
imp 10516 95
imp 10357 10517
imp 10512 10518
+ 10422 0
= 10520 10422
imp 10521 95
all 10522
imp 10523 95
+ 10422 20
+ 10525 0
+ 10422 8
= 10526 10527
imp 10528 95
all 10529
imp 10530 95
imp 109 10531
imp 10524 10532
all 10533
s 636
* 10535 237
+ 10536 0
= 10537 113
imp 10538 95
all 10539
imp 10540 95
+ 10536 20
+ 10542 0
= 10543 136
imp 10544 95
all 10545
imp 10546 95
imp 109 10547
imp 10541 10548
all 10549
all 10550
spec 145 243 613
spec 10551 243 10552
spec 10534 258 10553
spec 10519 235 10554
spec 98 243 613
mp 10507 10555 10556
mp 242 10557 613
mp 10470 10502 10558
mp 10450 10464 10559
+ 10390 0
= 10561 10391
imp 10562 95
all 10563
imp 10564 95
= 10442 10390
imp 10566 95
all 10567
imp 10568 95
= 10456 10405
imp 10570 95
all 10571
imp 10572 95
+ 10405 0
= 10574 8
imp 10575 95
all 10576
imp 10577 95
imp 10578 10460
imp 10573 10579
+ 10422 8349
+ 10581 0
= 10582 20
imp 10583 95
all 10584
imp 10585 95
= 10582 8
imp 10587 95
all 10588
imp 10589 95
imp 109 10590
imp 10586 10591
all 10592
spec 126 9448 613
spec 10593 246 10594
spec 10580 247 10595
* 238 160
+ 10597 0
= 10598 10390
imp 10599 95
all 10600
imp 10601 95
= 10442 10597
imp 10603 95
all 10604
imp 10605 95
* 563 258
= 10456 10607
imp 10608 95
all 10609
imp 10610 95
+ 10607 0
= 10612 8
imp 10613 95
all 10614
imp 10615 95
imp 10616 10460
imp 10611 10617
spec 10593 9444 10594
spec 10618 246 10619
= 9448 9444
= 10441 0
imp 10622 10460
spec 111 9448 613
spec 10623 9444 10624
= 0 10597
mulS 235 8
law 10627
refl 9444
law 10629
subst 10626 9444 9448 10628 10630
mp 10621 10625 10631
mp 10606 10620 10632
= 572 238
imp 10634 95
all 10635
imp 10636 95
= 564 563
imp 10638 95
all 10639
imp 10640 95
* 563 8
= 10612 10642
imp 10643 95
all 10644
imp 10645 95
imp 5502 10646
imp 10641 10647
= 8350 8349
imp 10649 95
all 10650
imp 10651 95
* 8349 20
+ 10653 0
* 8349 8
= 10654 10655
imp 10656 95
all 10657
imp 10658 95
imp 109 10659
imp 10652 10660
all 10661
+ 10535 0
= 10663 113
imp 10664 95
all 10665
imp 10666 95
* 10535 20
+ 10668 0
= 10669 149
imp 10670 95
all 10671
imp 10672 95
imp 109 10673
imp 10667 10674
all 10675
all 10676
spec 158 235 613
spec 10677 235 10678
spec 10662 9 10679
spec 10648 0 10680
spec 98 235 613
mp 10637 10681 10682
mp 178 10683 613
mp 10602 10633 10684
mp 10569 10596 10685
= 247 247
spec 10563 20 613
refl 247
law 10689
mp 10687 10688 10690
intro 10691
mp 10565 10686 10692
mp 10446 10560 10693
mp 10400 10440 10694
= 247 244
= 10391 0
imp 10697 10415
spec 111 247 613
spec 10698 244 10699
= 0 10382
refl 244
law 10702
subst 10701 244 237 613 10703
subst 10697 237 244 10704 613
mp 10696 10700 10705
mp 10396 10695 10706
mp 10388 10389 10707
intro 10708
mp 178 10709 9967
intro 10710
dne 10711
intro 10712
intro 10713
intro 10714
gen 10715
gen 10716
gen 10717
gen 10718
gen 10719
gen 10720
mp 257 10380 10721
intro 10722
imp 4977 95
spec 202 0 613
spec 201 8 10725
imp 122 95
imp 10727 510
spec 198 8 613
spec 10728 0 10729
mp 192 10730 613
mp 196 10726 10731
spec 8279 0 8280
subst 4977 0 8 613 4979
mp 105 10733 10734
mp 109 613 10735
intro 10736
mp 10724 10732 10737
intro 10738
gen 10739
gen 10740
mp 234 10723 10741
intro 10742
spec 190 0 613
mp 184 10744 9112
intro 10745
gen 10746
mp 227 10743 10747
intro 10748
mp 211 8477 613
intro 10750
intro 10751
gen 10752
gen 10753
gen 10754
mp 220 10749 10755
intro 10756
= 161 20
imp 10758 95
all 10759
imp 10760 95
spec 173 8 613
= 259 20
imp 10763 95
all 10764
imp 10765 95
imp 109 5502
imp 10766 10767
= 236 20
imp 10769 95
all 10770
imp 10771 95
imp 109 672
imp 10772 10773
all 10774
spec 126 9 613
spec 10775 0 10776
spec 10768 8 10777
imp 282 5502
imp 122 10779
spec 202 8 613
spec 10780 0 10781
mp 109 10782 613
mp 179 10783 613
mp 178 10778 10784
mp 196 10785 613
mp 10761 10762 10786
intro 10787
dne 10788
intro 10789
intro 10790
gen 10791
gen 10792
mp 207 10757 10793
intro 10794
mp 184 10744 613
= 236 113
imp 10797 95
all 10798
imp 10799 95
spec 10798 0 613
+ 235 8
= 10802 0
= 0 134
refl 136
law 10805
subst 10804 136 20 613 10806
subst 317 20 136 10807 9151
= 10802 129
+ 57 9950
+ 113 185
+ 128 9
= 0 10812
= 10812 0
+ 113 221
+ 128 3806
= 10816 0
+ 57 114
+ 57 2817
= 10819 221
= 129 9677
spec 18 113 613
spec 10821 0 10822
refl 10818
law 10824
subst 10820 114 9950 10823 10825
+ 128 221
+ 57 129
= 10827 10828
+ 237 11
+ 8 557
= 10830 10831
all 10832
spec 37 113 613
spec 10833 57 10834
spec 10829 0 10835
subst 10817 10818 10810 10826 10836
= 10812 129
refl 10811
law 10839
subst 10838 185 221 9942 10840
subst 10814 10815 10810 10837 10841
subst 10813 10811 10810 10842 10840
+ 1616 0
+ 1816 8
= 10845 0
+ 1816 0
= 10847 10828
+ 3806 0
= 10849 3255
all 10850
spec 26 57 613
spec 10851 113 10852
spec 10848 0 10853
subst 10846 10818 10810 10826 10854
= 10802 16
spec 10821 57 10822
= 0 5511
s 1572
+ 128 1
s 10860
= 10861 185
refl 10859
law 10863
subst 10862 1572 113 1574 10864
addS 113 1
law 10866
subst 6124 10859 258 10865 10867
refl 2896
law 10869
subst 10858 2896 258 10868 10870
subst 1042 2896 1616 10857 10871
refl 259
law 10873
subst 10856 258 1616 10872 10874
subst 10803 10844 10810 10855 10875
subst 10803 10810 10811 10843 10876
subst 10809 185 8 9179 10877
subst 10803 136 20 10808 10878
mp 10763 10801 10879
intro 10880
mp 10800 613 10881
intro 10882
gen 10883
mp 188 10796 10884
intro 10885
dne 10886
mp 10766 613 10887
intro 10888
= 113 114
= 0 1572
refl 1888
law 10892
subst 10891 1888 20 1890 10893
subst 10890 1 0 9110 10894
subst 1448 28 8 613 10895
mp 40 613 10896
intro 10897
dne 10898
mp 10766 613 10899
intro 10900
mp 184 10889 10901
intro 10902
dne 10903
mp 10766 613 10904
intro 10905
gen 10906
mp 108 613 10907
intro 10908
dne 10909
intro 10910
intro 10911
gen 10912
gen 10913
mp 203 10795 10914
intro 10915
= 11 160
imp 10917 95
all 10918
imp 10919 95
imp 341 10920
all 10921
imp 198 10922
all 10923
imp 103 95
= 11 1
imp 10926 95
all 10927
imp 10928 95
imp 10925 10929
all 10930
ind 198
mp 103 613 9042
intro 10933
dne 10934
intro 10935
gen 10936
mp 10931 10932 10937
= 28 258
imp 10939 95
all 10940
imp 10941 95
= 11 235
imp 10943 95
all 10944
imp 10945 95
spec 167 0 613
spec 166 20 10947
spec 8479 0 613
imp 4899 10159
spec 167 20 613
spec 10950 0 10951
mp 122 10952 613
subst 672 185 8 9179 10953
mp 10766 613 10954
intro 10955
mp 10727 10949 10956
mp 510 10948 10957
subst 10946 185 8 9179 10958
mp 10942 613 10959
intro 10960
gen 10961
mp 188 10796 10962
intro 10963
dne 10964
mp 10920 613 10965
intro 10966
= 11 258
imp 10968 95
all 10969
imp 10970 95
spec 103 9 613
subst 10971 1 0 9110 10972
mp 10920 613 10973
intro 10974
mp 184 10967 10975
intro 10976
dne 10977
intro 10978
gen 10979
intro 10980
gen 10981
mp 10924 10938 10982
mp 199 10916 10983
intro 10984
= 185 1
imp 10986 95
= 9 185
imp 10988 95
all 10989
imp 10990 95
imp 10987 10991
imp 190 10992
all 10993
imp 2690 95
= 1 185
imp 10996 95
all 10997
imp 10998 95
imp 10995 10999
ind 190
mp 2690 613 2696
intro 11002
dne 11003
intro 11004
mp 11000 11001 11005
= 185 185
spec 10989 0 613
refl 185
law 11009
mp 11007 11008 11010
intro 11011
intro 11012
intro 11013
gen 11014
mp 10994 11006 11015
mp 191 10985 11016
intro 11017
mp 178 10778 613
spec 111 0 613
spec 110 8 11020
subst 494 8 0 613 2844
mp 4977 11021 11022
mp 196 11019 11023
mp 10761 10762 11024
intro 11025
intro 11026
gen 11027
gen 11028
mp 182 11018 11029
intro 11030
nz 0
law 11032
+ 8 185
= 11034 1525
+ 0 9
= 11036 2
= 9 1
imp 11037 11038
+ 0 160
= 11040 16
= 160 8
imp 11041 11042
all 11043
spec 49 185 613
spec 11044 1 11045
spec 11039 8 11046
+ 20 9
= 11048 0
+ 160 8
= 11050 0
= 0 1888
refl 1525
law 11053
subst 11052 1525 8 1527 11054
subst 11051 8 1525 11055 613
+ 57 16
= 0 11050
+ 1615 8
= 11059 0
= 3256 221
spec 8667 0 8668
refl 3255
law 11063
subst 11061 11 16 11062 11064
+ 1615 0
+ 57 28
= 11066 11067
spec 10851 8 10852
spec 11068 0 11069
subst 11060 3255 11057 11065 11070
= 11050 16
spec 8667 57 8668
s 1888
= 11074 185
refl 9931
law 11076
subst 11075 1525 8 1527 11077
addS 8 1
law 11079
subst 3046 9931 9 11078 11080
subst 3810 2908 9 11081 3812
subst 4151 2908 3806 11073 11082
refl 10
law 11084
subst 11072 9 3806 11083 11085
subst 11051 10849 11057 11071 11086
subst 11058 10 11057 11087 11085
+ 8 221
+ 20 3806
= 11090 0
+ 20 221
= 11092 11067
+ 113 11
+ 8 114
= 11094 11095
all 11096
spec 37 8 613
spec 11097 57 11098
spec 11093 0 11099
subst 11091 3255 11057 11065 11100
= 11048 28
refl 11034
law 11103
subst 11102 185 221 9942 11104
subst 11049 11089 11057 11101 11105
subst 11049 11057 10 11088 11106
subst 11049 10 1525 11056 11107
mp 11035 11047 11108
mp 10986 11033 11109
mp 95 613 11110
intro 11111
gen 11112
mp 171 613 11113
intro 11114
dne 11115
intro 11116
gen 11117
mp 174 11031 11118
intro 11119
spec 10181 0 613
+ 258 8
= 11122 185
= 0 136
refl 28
law 11125
subst 11124 28 8 613 11126
subst 494 8 28 11127 2844
= 11122 0
+ 57 45
s 28
s 136
= 0 11132
= 11132 0
+ 45 57
+ 4006 57
= 11136 0
+ 0 1615
= 11089 3255
spec 37 0 613
spec 36 57 11140
spec 11139 20 11141
+ 0 2883
+ 8 2896
= 11144 11
= 114 9950
spec 18 20 613
spec 11146 57 11147
refl 11143
law 11149
subst 11145 2883 1615 11148 11150
+ 4006 0
= 11152 11095
spec 26 0 613
spec 25 20 11154
spec 11153 57 11155
subst 11137 11143 11138 11151 11156
subst 11137 11138 11130 11142 11157
s 45
= 0 11136
+ 45 1
s 11161
+ 4006 1
s 11163
= 11164 185
add0 45
law 11166
refl 11162
law 11168
subst 11165 11161 45 11167 11169
addS 45 1
law 11171
subst 11137 11162 11159 11170 11172
refl 11135
law 11174
subst 11160 11135 11159 11173 11175
= 11132 185
spec 11146 0 11147
refl 11131
law 11179
subst 11177 28 45 11178 11180
subst 11134 11159 11135 11176 11181
subst 11134 11135 11130 11158 11182
subst 11133 11131 11130 11183 11180
+ 1616 8
= 11185 0
+ 57 136
= 11187 221
refl 11067
law 11189
subst 11188 28 45 11178 11190
= 10844 10818
spec 10851 20 10852
spec 11192 0 11193
subst 11186 11067 11130 11191 11194
= 11122 16
= 10859 185
refl 11074
law 11198
subst 11197 1888 20 1890 11199
addS 20 1
law 11201
subst 3051 11074 160 11200 11202
subst 5529 2883 160 11203 5666
subst 1036 2883 1615 11148 11204
refl 161
law 11206
subst 11196 160 1615 11205 11207
subst 11129 11066 11130 11195 11208
subst 11129 11130 11131 11184 11209
subst 11123 28 8 11128 11210
mp 162 11121 11211
intro 11212
mp 10183 613 11213
intro 11214
gen 11215
mp 108 613 11216
intro 11217
dne 11218
intro 11219
gen 11220
gen 11221
mp 168 11120 11222
intro 11223
+ 393 0
= 11225 147
imp 11226 95
all 11227
imp 11228 95
+ 9518 0
= 11230 393
imp 11231 95
all 11232
imp 11233 95
* 8 113
+ 11235 395
+ 393 11236
= 11237 147
spec 11232 11236 613
* 20 128
+ 11240 70
+ 9518 11241
= 11242 8658
= 0 4804
refl 2825
law 11245
subst 11244 2825 128 613 11246
subst 3916 128 2825 11247 5165
* 4804 8
+ 11240 11249
+ 9518 11250
* 4804 0
= 11251 11252
= 0 2817
refl 114
law 11255
subst 11254 114 20 613 11256
subst 317 20 114 11257 9151
= 11251 0
+ 11235 9535
+ 9557 11260
+ 70 11261
* 2825 114
* 4804 2817
= 0 11264
= 11264 0
+ 8 237
* 11267 9950
+ 20 362
+ 8 128
* 11269 11270
= 11271 0
+ 70 11235
+ 9557 9535
+ 11273 11274
+ 9699 11240
* 128 362
+ 9559 11277
+ 11276 11278
= 11279 0
+ 11235 11274
+ 70 11281
+ 11240 11278
+ 9699 11283
+ 9699 0
= 11284 11285
+ 11240 9782
+ 11240 0
+ 9559 11288
= 11287 11289
+ 9535 11
+ 9535 0
+ 8 11292
= 11291 11293
all 11294
spec 37 11235 613
spec 11295 9557 11296
spec 11290 9535 11297
refl 11282
law 11299
subst 11286 11281 11261 11298 11300
+ 11276 0
+ 9699 11288
= 11302 11303
+ 9700 8
+ 11305 0
+ 9700 11
= 11306 11307
all 11308
spec 26 70 613
spec 11309 11235 11310
spec 11304 11274 11311
subst 11280 11282 11262 11301 11312
* 8 9950
* 237 9950
+ 11314 11315
* 20 11270
* 362 11270
+ 11317 11318
= 11319 0
+ 11273 11315
+ 11276 11318
= 11322 11302
= 11318 0
+ 369 393
+ 8861 9518
= 11326 0
+ 9557 393
+ 9559 9518
= 11329 9782
refl 11328
law 11331
subst 11330 393 9535 9547 11332
= 11326 9551
refl 11325
law 11335
subst 11334 369 9557 9597 11336
subst 11327 11328 11274 11333 11337
* 362 11
+ 8861 367
= 11339 11340
spec 9671 0 9672
spec 11341 113 11342
subst 11324 11325 11274 11338 11343
refl 11321
law 11345
subst 11323 11315 11274 11344 11346
+ 0 11318
= 11319 11348
= 11317 0
+ 65 11235
+ 75 11240
+ 0 11240
= 11352 11353
= 76 8653
spec 72 8 613
spec 11355 0 11356
refl 11351
law 11358
subst 11354 65 70 11357 11359
* 113 11
+ 149 304
= 11361 11362
all 11363
spec 80 8 613
spec 11364 0 11365
spec 78 113 11366
subst 11350 11351 11273 11360 11367
refl 11316
law 11369
subst 11349 11314 11273 11368 11370
subst 11320 11321 11275 11347 11371
* 11269 0
+ 76 367
= 11373 11374
* 136 0
+ 304 65
= 11376 11377
all 11378
spec 86 8 613
spec 11379 237 11380
spec 11375 9950 11381
subst 11272 11316 11275 11372 11382
subst 11272 11275 11262 11313 11383
* 11267 114
* 11269 2817
= 11386 11373
refl 11385
law 11388
subst 11387 114 9950 10823 11389
* 0 2817
= 11264 11391
= 544 5339
spec 18 237 613
spec 11393 8 11394
refl 11263
law 11396
subst 11392 2825 11267 11395 11397
subst 11266 11385 11268 11390 11398
subst 11266 11268 11262 11384 11399
subst 11265 11263 11262 11400 11397
+ 9557 11235
+ 70 11402
+ 9535 11403
+ 9559 11240
+ 9699 11405
+ 11277 11406
= 11407 0
+ 9535 11402
+ 70 11409
+ 11277 11405
+ 9699 11411
= 11412 11285
= 11411 0
+ 9535 11235
+ 9557 11415
+ 11277 11240
+ 9559 11417
= 11418 9782
+ 11277 0
+ 0 11277
= 11420 11421
spec 18 9535 613
spec 11422 11235 11423
refl 11416
law 11425
subst 11419 11415 11260 11424 11426
+ 11277 9782
+ 9559 11420
= 11428 11429
* 237 519
+ 11431 11
+ 11431 0
+ 8 11433
= 11432 11434
all 11435
spec 37 9535 613
spec 11436 9557 11437
spec 11430 11235 11438
subst 11414 11416 11261 11427 11439
refl 11410
law 11441
subst 11413 11409 11261 11440 11442
+ 11277 11285
+ 9699 11420
= 11444 11445
spec 11436 70 11437
spec 11446 11402 11447
subst 11408 11410 11262 11443 11448
* 2825 0
+ 11235 11450
+ 9535 11451
+ 11277 11250
= 11453 11420
= 11250 0
+ 70 9557
+ 11235 11456
+ 9699 9559
+ 11240 11458
= 11459 0
+ 11235 9557
+ 70 11461
+ 11240 9559
+ 9699 11463
= 11464 11285
= 11288 11353
spec 18 11235 613
spec 11466 9557 11467
refl 11462
law 11469
subst 11465 11461 11402 11468 11470
+ 11240 11285
= 11472 11303
spec 11295 70 11296
spec 11473 9557 11474
subst 11460 11462 11403 11471 11475
= 11250 11288
= 11249 0
* 11267 0
* 11269 8
= 11480 0
+ 65 369
+ 75 8861
= 11483 0
+ 70 369
+ 9699 8861
= 11486 11285
refl 11485
law 11488
subst 11487 369 9557 9597 11489
+ 0 8861
= 11483 11491
refl 11482
law 11493
subst 11492 65 70 11357 11494
subst 11484 11485 11456 11490 11495
spec 11375 0 11381
subst 11481 11482 11456 11496 11497
= 11249 70
refl 11450
law 11500
subst 11499 2825 11267 11395 11501
subst 11478 11479 11456 11498 11502
refl 11451
law 11504
subst 11477 11450 11456 11503 11505
subst 11455 11457 11403 11476 11506
refl 11452
law 11508
subst 11454 11451 11403 11507 11509
+ 0 11250
= 11251 11511
+ 393 11451
refl 11513
law 11514
subst 11512 393 9535 9547 11515
subst 11259 11452 11404 11510 11516
subst 11259 11404 11262 11449 11517
subst 11259 11262 11263 11401 11518
subst 11253 114 20 11258 11519
subst 11243 2825 128 11248 11520
mp 11238 11239 11521
intro 11522
mp 11234 613 11523
intro 11524
gen 11525
mp 117 613 11526
intro 11527
dne 11528
mp 11229 613 11529
intro 11530
gen 11531
mp 132 613 11532
intro 11533
dne 11534
intro 11535
intro 11536
gen 11537
gen 11538
gen 11539
gen 11540
mp 159 11224 11541
intro 11542
+ 725 0
= 11544 134
imp 11545 95
all 11546
imp 11547 95
+ 362 128
+ 11549 0
= 11550 725
imp 11551 95
all 11552
imp 11553 95
+ 725 11
= 11555 134
spec 11552 11 613
+ 11549 21
= 11558 9950
+ 4804 0
= 11558 11560
= 11558 0
+ 8 3973
+ 0 11563
+ 2825 114
+ 4804 2817
= 0 11566
= 11566 0
+ 11267 9950
+ 11269 11270
= 11570 0
+ 0 3973
+ 8 11572
spec 11097 0 11098
spec 35 3973 11574
+ 237 9950
+ 8 11576
+ 362 11270
+ 20 11578
= 11579 28
= 11578 0
+ 0 725
+ 8 11549
= 11583 11
spec 11393 113 11394
refl 11582
law 11586
subst 11584 725 3973 11585 11587
+ 519 11
+ 8 623
= 11589 11590
all 11591
spec 37 237 613
spec 11592 0 11593
spec 9856 113 11594
subst 11581 11582 11572 11588 11595
refl 11577
law 11597
subst 11580 11576 11572 11596 11598
+ 11269 0
+ 20 544
= 11600 11601
+ 136 0
= 11603 11094
all 11604
spec 26 8 613
spec 11605 237 11606
spec 11602 9950 11607
subst 11571 11577 11573 11599 11608
subst 11571 11573 11564 11575 11609
+ 11267 114
+ 11269 2817
= 11612 11600
refl 11611
law 11614
subst 11613 114 9950 10823 11615
+ 0 2817
= 11566 11617
refl 11565
law 11619
subst 11618 2825 11267 11395 11620
subst 11568 11611 11569 11616 11621
subst 11568 11569 11564 11610 11622
subst 11567 11565 11564 11623 11620
+ 3973 16
+ 4156 691
= 11626 0
+ 0 11267
+ 113 11628
+ 8 11269
+ 128 11630
= 11631 0
+ 113 11267
+ 0 11633
+ 128 11269
+ 8 11635
= 11636 11
+ 128 28
+ 20 129
= 11638 11639
spec 10833 8 10834
spec 11640 237 11641
refl 11634
law 11643
subst 11637 11633 11563 11642 11644
+ 128 11
+ 8 129
= 11646 11647
spec 10833 0 10834
spec 11648 11267 11649
subst 11632 11634 11564 11645 11650
+ 237 16
+ 113 11652
+ 362 691
+ 128 11654
= 11655 129
= 11654 0
+ 0 2825
+ 8 4804
= 11659 11
refl 11658
law 11661
subst 11660 2825 11267 11395 11662
spec 9856 8 11594
subst 11657 11658 11628 11663 11664
refl 11653
law 11666
subst 11656 11652 11628 11665 11667
+ 128 544
= 4907 11669
+ 2825 0
= 11671 10830
all 11672
spec 26 113 613
spec 11673 237 11674
spec 11670 16 11675
subst 11627 11653 11629 11668 11676
subst 11627 11629 11564 11651 11677
+ 3973 11
+ 4156 21
= 11680 4907
refl 11679
law 11682
subst 11681 11 16 11062 11683
+ 0 21
= 11558 11685
refl 11555
law 11687
subst 11686 725 3973 11585 11688
subst 11562 11679 11625 11684 11689
subst 11562 11625 11564 11678 11690
subst 11562 11564 11565 11624 11691
subst 11561 114 20 11258 11692
subst 11559 2825 128 11248 11693
mp 11556 11557 11694
intro 11695
mp 11554 613 11696
intro 11697
gen 11698
mp 117 613 11699
intro 11700
dne 11701
mp 11548 613 11702
intro 11703
gen 11704
mp 132 613 11705
intro 11706
dne 11707
intro 11708
intro 11709
gen 11710
gen 11711
gen 11712
gen 11713
mp 146 11543 11714
intro 11715
= 11646 20
spec 4955 11 613
+ 237 21
= 11719 0
= 11719 16
= 0 2651
refl 2817
law 11723
subst 11722 2817 113 613 11724
refl 113
law 11726
subst 5471 113 2817 11725 11727
+ 0 11270
+ 2817 0
+ 2651 8
= 0 11731
= 11731 0
+ 11270 0
+ 20 237
+ 11735 8
= 11736 0
+ 8 9677
spec 35 128 11574
+ 20 2825
= 11740 28
spec 9763 0 9764
refl 11647
law 11743
subst 11741 129 9677 11742 11744
+ 11735 0
+ 20 557
= 11746 11747
spec 11605 128 11606
spec 11748 0 11749
subst 11737 11647 11738 11745 11750
subst 11737 11738 11729 11739 11751
= 11731 16
spec 9763 8 9764
refl 11730
law 11755
subst 11753 2817 11270 11754 11756
subst 11733 11734 11729 11752 11757
subst 11732 11730 11729 11758 11756
+ 128 16
+ 237 691
= 11761 0
+ 8 2651
= 11763 11
refl 11617
law 11765
subst 11764 2817 11270 11754 11766
spec 9857 0 9858
spec 10832 8 11768
subst 11762 11617 11729 11767 11769
= 11719 557
refl 11646
law 11772
subst 11771 11 16 11062 11773
subst 11720 11760 11729 11770 11774
subst 11720 11729 11730 11759 11775
subst 11721 2817 113 11728 11776
subst 11720 114 20 11258 11777
mp 11717 11718 11778
intro 11779
mp 4957 613 11780
intro 11781
gen 11782
mp 117 613 11783
intro 11784
dne 11785
mp 2762 613 11786
intro 11787
gen 11788
mp 117 613 11789
intro 11790
dne 11791
intro 11792
intro 11793
gen 11794
gen 11795
gen 11796
mp 127 11716 11797
intro 11798
= 1525 0
spec 107 1 613
= 1888 0
subst 11802 8 0 613 1527
mp 11800 11801 11803
intro 11804
intro 11805
gen 11806
gen 11807
mp 112 11799 11808
intro 11809
spec 101 0 613
mp 6 11811 8760
intro 11812
gen 11813
mp 104 11810 11814
intro 11815
spec 96 1 613
mp 3 11817 1460
intro 11818
gen 11819
mp 99 11816 11820
intro 11821
* 75 185
* 8 185
* 20 11824
= 11823 11825
imp 90 11826
all 11827
* 65 1
* 8 51
= 11829 11830
ind 90
* 75 1
= 11833 0
* 20 1
= 11835 76
= 0 9090
mul0 0
law 11838
refl 51
law 11840
subst 11837 51 1 11839 11841
refl 9090
law 11843
subst 11836 1 51 11842 11844
= 0 11835
mul0 8
law 11847
subst 11846 9090 1 11848 11844
subst 2105 9090 11830 11845 11849
mul0 65
law 11851
subst 11834 1 11830 11850 11852
mp 11831 11832 11853
* 383 9
= 11855 0
+ 88 75
* 383 8
+ 11858 383
= 11859 0
+ 89 75
* 113 75
+ 11862 383
= 11863 0
+ 65 8
* 20 11865
+ 75 20
* 113 11867
= 11868 304
* 20 9
= 0 11870
mulS 8 0
law 11872
refl 11824
law 11874
subst 11871 11824 11865 11873 11875
refl 11866
law 11877
subst 11869 11865 11824 11876 11878
= 0 11868
* 113 430
+ 11862 304
= 11881 11882
* 128 11
+ 274 395
= 11884 11885
all 11886
spec 80 20 613
spec 11887 65 11888
spec 11883 8 11889
subst 11880 11866 11861 11890 11878
subst 11864 11866 11825 11879 11891
+ 0 383
= 11859 11893
refl 11857
law 11895
subst 11894 88 89 613 11896
subst 11860 11861 11825 11892 11897
mulS 75 0
law 11899
subst 11856 11857 11825 11898 11900
intro 11901
gen 11902
mp 11828 11854 11903
gen 11904
gen 11905
mp 93 11822 11906
intro 11907
* 345 8
= 11909 0
* 0 21
* 8 345
= 11912 0
+ 8653 70
+ 11235 9699
= 11915 0
+ 76 70
+ 149 9699
= 11918 8513
spec 72 0 613
spec 71 8 11920
refl 11917
law 11922
subst 11919 70 65 11921 11923
+ 0 9699
= 11915 11925
spec 71 20 11920
refl 11914
law 11928
subst 11926 8653 76 11927 11929
subst 11916 11917 83 11924 11930
* 8 114
+ 11235 65
= 11932 11933
spec 80 0 613
spec 79 20 11935
spec 11934 8 11936
subst 11913 11914 83 11931 11937
* 345 0
* 0 345
= 11939 11940
spec 72 21 613
spec 11941 0 11942
subst 11910 11911 83 11938 11943
gen 11944
gen 11945
gen 11946
mp 87 11908 11947
intro 11948
* 20 11034
* 20 185
+ 75 11951
= 11950 11952
imp 78 11953
all 11954
* 8 2
+ 65 9090
= 11956 11957
ind 78
* 20 1525
= 11960 0
= 75 0
+ 65 1
+ 75 1
= 11964 430
refl 11963
law 11966
subst 11965 1 9090 11849 11967
= 0 11964
add0 65
law 11970
subst 11969 11963 65 11971 11967
subst 11962 11963 11957 11968 11972
= 11960 76
refl 11956
law 11975
subst 11974 2 0 1460 11976
subst 11961 65 11957 11973 11977
mp 11958 11959 11978
* 113 11048
= 11980 0
* 20 12
* 113 2911
= 11983 0
+ 74 20
* 113 21
+ 11986 113
= 11987 0
+ 77 20
+ 383 149
+ 11990 113
= 11991 0
+ 76 20
+ 75 11993
+ 149 113
+ 383 11995
= 11996 450
* 113 9
= 0 11998
mulS 20 0
law 12000
refl 11951
law 12002
subst 11999 11951 11993 12001 12003
refl 11994
law 12005
subst 11997 11993 11951 12004 12006
+ 11990 0
+ 383 8513
= 12008 12009
+ 8823 0
+ 264 11
= 12011 12012
all 12013
spec 26 75 613
spec 12014 76 12015
spec 12010 20 12016
subst 11992 11994 11952 12007 12017
= 11987 9950
refl 11985
law 12020
subst 12019 74 77 613 12021
subst 11988 11989 11952 12018 12022
mulS 20 11
law 12024
subst 11984 11985 11952 12023 12025
= 11980 304
addS 8 0
law 12028
refl 11950
law 12030
subst 12027 11034 12 12029 12031
subst 11981 11982 11952 12026 12032
intro 12033
gen 12034
mp 11955 11979 12035
gen 12036
gen 12037
mp 81 11949 12038
intro 12039
* 185 8
= 11824 12041
imp 71 12042
all 12043
= 51 54
ind 71
= 9090 0
= 0 765
refl 54
law 12049
subst 12048 54 1 1546 12050
subst 12047 1 54 12051 11839
mp 12045 12046 12052
= 11870 0
= 11867 0
+ 70 8
* 9 20
= 0 12057
spec 68 0 613
spec 67 8 12059
refl 12041
law 12061
subst 12058 12041 12056 12060 12062
= 11867 45
refl 11865
law 12065
subst 12064 65 70 613 12066
subst 12055 12056 12041 12063 12067
subst 12054 11865 12041 12068 11873
intro 12069
gen 12070
mp 12044 12053 12071
gen 12072
mp 73 12040 12073
intro 12074
* 9 185
+ 11824 185
= 12076 12077
imp 67 12078
all 12079
+ 51 1
= 9319 12081
ind 67
= 9323 0
+ 9090 1
= 0 12085
add0 51
law 12087
refl 12081
law 12089
subst 12086 12081 51 12088 12090
subst 2105 51 12081 12091 11842
subst 12084 1 12081 12092 9327
mp 12082 12083 12093
* 160 9
= 12095 0
+ 10196 160
= 12097 0
+ 66 9
+ 75 8
+ 12100 160
= 12101 0
+ 66 8
s 12103
+ 12100 20
s 12105
= 12106 0
+ 11865 0
s 12108
+ 11867 8
s 12110
= 12111 0
+ 11865 185
+ 11867 9
= 12114 11036
refl 12113
law 12116
subst 12115 11865 11824 11876 12117
= 0 12114
addS 11865 0
law 12120
subst 12119 12113 12109 12121 12117
subst 12112 12113 12077 12118 12122
= 12106 185
+ 12100 0
+ 430 8
= 12125 12126
+ 8751 0
+ 450 8
= 12128 12129
all 12130
spec 32 65 613
spec 12131 0 12132
spec 12127 8 12133
refl 12104
law 12135
subst 12124 12103 12108 12134 12136
subst 12107 12109 12077 12123 12137
addS 66 8
law 12139
subst 12102 12104 12077 12138 12140
= 12097 11040
subst 12142 64 66 613 9463
subst 12098 12099 12077 12141 12143
mulS 9 0
law 12145
subst 12096 9461 12077 12144 12146
intro 12147
gen 12148
mp 12080 12094 12149
gen 12150
mp 69 12075 12151
intro 12152
* 57 185
= 12154 185
imp 62 12155
all 12156
ind 62
mul0 57
law 12159
mp 7739 12158 12160
* 57 9
= 12162 0
= 2968 0
s 996
s 3082
= 12166 0
s 61
s 752
= 12169 185
refl 12168
law 12171
subst 12170 61 0 613 12172
= 12166 185
add0 61
law 12175
refl 12165
law 12177
subst 12174 996 61 12176 12178
subst 12167 12168 185 12173 12179
addS 61 1
law 12181
subst 12164 12165 185 12180 12182
mulS 57 0
law 12184
subst 12163 999 185 12183 12185
intro 12186
gen 12187
mp 12157 12161 12188
mp 63 12153 12189
intro 12190
* 8 57
= 12192 0
+ 51 0
+ 9090 8
= 12195 0
= 12195 16
refl 12194
law 12198
subst 12197 51 1 11839 12199
subst 12196 5 0 8760 12200
mulS 0 1
law 12202
subst 12193 12194 0 12201 12203
gen 12204
mp 60 12191 12205
intro 12206
* 1 185
= 12208 1
imp 55 12209
all 12210
* 1 1
= 12212 1
ind 55
mul0 1
law 12215
mp 12213 12214 12216
* 1 9
= 12218 0
= 2972 0
add0 54
law 12221
subst 12220 54 1 613 12222
mulS 1 0
law 12224
subst 12219 1230 1 12223 12225
intro 12226
gen 12227
mp 12211 12217 12228
mp 56 12207 12229
intro 12230
gen 11839
mp 53 12231 12232
intro 12233
= 114 28
imp 12235 9978
= 129 11
imp 12237 2645
all 12238
spec 43 20 613
spec 12239 8 12240
spec 12236 0 12241
= 4006 0
subst 12243 16 11 8485 613
subst 2571 45 11 12244 11178
mp 39 12242 12245
intro 12246
gen 12247
gen 12248
gen 12249
mp 50 12234 12250
intro 12251
+ 20 185
= 12253 11034
imp 12254 40
imp 41 12255
all 12256
= 1525 2
imp 12258 105
ind 41
subst 11802 2 0 1460 613
subst 281 1525 0 12261 11055
intro 12262
mp 12259 12260 12263
= 11131 12
inj 28 11
law 12266
+ 113 9
= 12268 0
subst 12269 11034 12 12029 613
= 0 12268
addS 20 0
law 12272
refl 12253
law 12274
subst 12271 12253 11131 12273 12275
subst 11134 12253 12 12270 12276
mp 12265 12267 12277
mp 39 613 12278
intro 12279
intro 12280
gen 12281
mp 12257 12264 12282
gen 12283
gen 12284
mp 44 12252 12285
intro 12286
+ 113 21
= 12288 0
+ 345 8
= 12290 0
+ 20 114
= 2768 12292
spec 11605 20 11606
spec 12293 0 12294
= 12290 16
spec 11146 8 11147
refl 22
law 12298
subst 12296 21 691 12297 12299
subst 12291 2763 34 12295 12300
= 0 12290
+ 113 28
= 2824 12303
= 11730 11646
all 12305
spec 26 20 613
spec 12306 8 12307
spec 12304 0 12308
subst 12302 22 23 12309 12299
subst 12289 22 34 12301 12310
gen 12311
gen 12312
gen 12313
mp 38 12287 12314
intro 12315
+ 20 16
= 0 681
spec 12306 0 12307
spec 11604 8 12319
refl 29
law 12321
subst 12318 29 12317 12320 12322
= 12288 114
refl 23
law 12325
subst 12324 11 16 11062 12326
subst 12289 12317 29 12323 12327
subst 12291 23 29 12328 12309
gen 12329
gen 12330
gen 12331
mp 33 12316 12332
intro 12333
+ 21 185
+ 20 11034
= 12335 12336
imp 24 12337
all 12338
+ 11 1
+ 8 2
= 12340 12341
ind 24
+ 21 1
= 12344 0
= 21 28
= 0 1525
refl 2
law 12348
subst 12347 2 0 1460 12349
refl 11
law 12351
subst 12346 0 2 12350 12352
add0 11
law 12354
subst 12345 11 12341 12353 12355
mp 12342 12343 12356
+ 345 9
= 12358 0
s 22
s 12290
= 12361 0
s 23
s 12288
= 12364 0
+ 20 12
+ 113 2911
= 12367 114
= 0 11048
subst 12369 11034 12 12029 11104
refl 12366
law 12371
subst 12368 12 11034 12370 12372
= 0 12367
addS 20 11
law 12375
subst 12374 12366 12363 12376 12372
subst 12365 12366 12336 12373 12377
= 12361 185
refl 12360
law 12380
subst 12379 22 23 613 12381
subst 12362 12363 12336 12378 12382
addS 21 0
law 12384
subst 12359 12360 12336 12383 12385
intro 12386
gen 12387
mp 12339 12357 12388
gen 12389
gen 12390
mp 27 12334 12391
intro 12392
+ 185 8
= 11034 12394
imp 17 12395
all 12396
= 2 5
ind 17
= 0 1519
refl 5
law 12401
subst 12400 5 0 8760 12402
subst 11800 0 5 12403 1460
mp 12398 12399 12404
s 16
+ 9 20
= 0 12407
spec 14 0 613
spec 13 8 12409
refl 12394
law 12411
subst 12408 12394 12406 12410 12412
= 2911 185
refl 12
law 12415
subst 12414 11 16 613 12416
subst 3254 12406 12394 12413 12417
subst 11049 12 12394 12418 12029
intro 12419
gen 12420
mp 12397 12405 12421
gen 12422
mp 19 12393 12423
intro 12424
+ 9 185
s 11034
= 12426 12427
imp 13 12428
all 12429
+ 185 1
= 12431 9930
ind 13
+ 9 1
= 12434 0
subst 10988 0 2 12350 11010
add0 185
law 12437
subst 12435 185 9930 12436 12438
mp 12432 12433 12439
+ 160 9
= 12441 0
s 10
s 11050
= 12444 0
s 12
s 2911
= 12447 185
refl 12446
law 12449
subst 12448 12 11034 12370 12450
= 12444 185
refl 12443
law 12453
subst 12452 10 12 613 12454
subst 12445 12446 12427 12451 12455
addS 9 0
law 12457
subst 12442 12443 12427 12456 12458
intro 12459
gen 12460
mp 12430 12440 12461
gen 12462
mp 15 12425 12463
intro 12464
+ 1 185
= 12466 185
imp 6 12467
all 12468
ind 6
mp 1177 12470 1466
+ 1 9
= 12472 0
s 5
s 1519
= 12475 185
refl 12474
law 12477
subst 12476 5 0 613 12478
addS 1 0
law 12480
subst 12473 12474 185 12479 12481
intro 12482
gen 12483
mp 12469 12471 12484
mp 7 12465 12485
intro 12486
gen 1460
mp 4 12487 12488"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n3 = n1)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n7 : Nat, (((((n0 + (Nat.succ 0)) * n7) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((n0 + (Nat.succ 0)) = 0) → (n4 = n2)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n7 : Nat, (((((n0 + (Nat.succ 0)) * n7) + n4) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n7 : Nat, ((((n0 + (Nat.succ 0)) + n7) = n1) → False)) → False) → (((n0 + (Nat.succ 0)) + n5) = n1)) → ((((∀ n7 : Nat, (((n1 + n7) = (n0 + (Nat.succ 0))) → False)) → False) → (n5 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((n0 + (Nat.succ 0)) + n7) = n2) → False)) → False) → (((n0 + (Nat.succ 0)) + n6) = n2)) → ((((∀ n7 : Nat, (((n2 + n7) = (n0 + (Nat.succ 0))) → False)) → False) → (n6 = 0)) → False)) → False) → (((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n2 + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, (((n3 + n7) = n4) → False)) → False) → ((∀ n7 : Nat, (((n1 + n7) = n2) → False)) → False)) → ((((∀ n7 : Nat, (((n1 + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((n3 + n7) = n4) → False)) → False)) → False)) → False)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n3 = n1)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (n0 + (Nat.succ 0)))) → ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (n0 + (Nat.succ 0)))) ∧ (∃ n7 : Nat, ((((n0 + (Nat.succ 0)) * n7) + n3) = n1))))) → (((((n0 + (Nat.succ 0)) = 0) → (n4 = n2)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (n0 + (Nat.succ 0)))) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (n0 + (Nat.succ 0)))) ∧ (∃ n7 : Nat, ((((n0 + (Nat.succ 0)) * n7) + n4) = n2))))) → ((((∃ n7 : Nat, (((n0 + (Nat.succ 0)) + n7) = n1)) → (((n0 + (Nat.succ 0)) + n5) = n1)) ∧ ((∃ n7 : Nat, ((n1 + n7) = (n0 + (Nat.succ 0)))) → (n5 = 0))) → ((((∃ n7 : Nat, (((n0 + (Nat.succ 0)) + n7) = n2)) → (((n0 + (Nat.succ 0)) + n6) = n2)) ∧ ((∃ n7 : Nat, ((n2 + n7) = (n0 + (Nat.succ 0)))) → (n6 = 0))) → ((∃ n7 : Nat, ((n1 + n7) = n0)) → ((∃ n7 : Nat, ((n2 + n7) = n0)) → (((∃ n7 : Nat, ((n3 + n7) = n4)) → (∃ n7 : Nat, ((n1 + n7) = n2))) ∧ ((∃ n7 : Nat, ((n1 + n7) = n2)) → (∃ n7 : Nat, ((n3 + n7) = n4))))))))))))))))) :=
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
