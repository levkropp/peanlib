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
v n0
+ 0 1
v n6
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n4
v n2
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
v n1
v n3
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
= 14 45
imp 57 5
all 58
imp 59 5
= 2 28
imp 60 61
+ 45 1
= 63 3
imp 64 5
all 65
imp 66 5
= 1 19
imp 67 68
imp 69 5
imp 62 70
imp 71 5
s 0
+ 73 1
= 74 3
imp 75 5
all 76
imp 77 5
s 9
+ 79 1
= 80 3
imp 81 5
all 82
imp 83 5
= 2 9
imp 85 5
all 86
imp 87 5
= 38 27
imp 89 5
all 90
imp 91 5
imp 88 92
imp 84 93
imp 78 94
imp 72 95
imp 56 96
imp 24 97
all 98
all 99
all 100
all 101
all 102
all 103"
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
= 221 362
imp 519 95
all 520
imp 521 95
= 161 362
imp 523 95
all 524
imp 525 95
imp 522 526
+ 237 0
= 528 362
imp 529 95
all 530
imp 531 95
= 134 237
imp 532 533
+ 362 0
= 535 237
imp 536 95
all 537
imp 538 95
imp 539 293
+ 113 128
= 535 541
imp 542 95
all 543
imp 544 95
+ 20 113
= 528 546
imp 545 547
+ 541 0
= 549 362
imp 550 95
all 551
imp 552 95
imp 553 183
s 541
+ 555 0
+ 362 362
= 556 557
imp 558 95
all 559
imp 560 95
imp 561 105
imp 545 562
= 114 362
imp 564 95
all 565
imp 566 95
= 28 541
imp 568 95
all 569
imp 570 95
= 11 541
imp 572 95
all 573
imp 574 95
= 556 362
imp 576 95
all 577
imp 578 95
= 8 546
imp 579 580
= 236 362
imp 582 95
all 583
imp 584 95
+ 238 0
v n7
= 586 587
imp 588 95
all 589
imp 590 95
= 259 128
imp 592 95
all 593
imp 594 95
imp 281 595
imp 542 596
imp 591 597
s 362
+ 599 0
v n8
= 600 601
imp 602 95
all 603
imp 604 95
+ 587 0
+ 128 237
= 606 607
= 161 237
imp 609 95
all 610
imp 611 95
imp 105 612
imp 608 613
imp 605 614
all 615
s 587
+ 617 0
v n9
= 618 619
imp 620 95
all 621
imp 622 95
+ 601 0
+ 20 362
= 624 625
imp 105 303
imp 626 627
imp 623 628
all 629
all 630
v n10
= 236 632
imp 633 95
all 634
imp 635 95
+ 619 0
= 637 546
imp 638 627
imp 636 639
all 640
all 641
all 642
= 236 237
imp 644 95
all 645
imp 646 95
= 129 546
imp 648 627
imp 647 649
all 650
all 651
all 652
all 653
imp 118 95
= 129 8
imp 656 95
all 657
imp 658 95
imp 659 95
imp 660 457
hyp
spec 233 20 662
spec 661 8 663
+ 237 541
+ 665 8
+ 666 20
s 667
+ 668 0
= 669 667
imp 670 95
all 671
imp 672 95
+ 128 546
+ 674 0
+ 675 8
spec 173 676 662
+ 237 8
+ 235 678
+ 679 20
+ 680 113
+ 681 0
= 682 667
imp 683 95
all 684
imp 685 95
= 669 681
imp 687 95
all 688
imp 689 95
+ 362 607
+ 691 20
+ 692 113
s 693
+ 694 0
+ 362 20
+ 238 696
+ 697 113
+ 698 128
= 695 699
imp 700 95
all 701
imp 702 95
+ 699 0
= 704 8
imp 705 95
all 706
imp 707 95
= 695 8
imp 709 95
all 710
imp 711 95
imp 708 712
imp 703 713
+ 237 362
+ 587 715
+ 716 113
+ 717 128
s 718
+ 719 0
= 720 20
imp 721 95
all 722
imp 723 95
= 720 8
imp 725 95
all 726
imp 727 95
imp 109 728
imp 724 729
all 730
+ 258 129
+ 732 8
+ 733 20
s 676
spec 126 735 662
spec 731 734 736
spec 714 676 737
+ 735 1
= 739 734
spec 688 1 662
+ 668 1
= 742 0
* 57 8
* 57 20
* 57 113
* 57 128
+ 747 57
+ 746 748
+ 745 749
+ 744 750
+ 61 751
= 0 681
= 681 0
+ 355 749
+ 744 755
+ 61 756
* 1 8
* 1 113
* 1 128
+ 760 1
+ 759 761
+ 745 762
+ 758 763
+ 54 764
+ 757 765
+ 756 764
= 767 751
+ 57 1
= 769 57
* 57 237
+ 771 57
+ 747 772
+ 759 773
+ 745 774
* 1 237
+ 776 1
+ 760 777
+ 746 778
+ 355 779
+ 775 780
+ 746 773
+ 745 782
= 781 783
+ 61 775
+ 54 780
+ 785 786
+ 61 783
= 787 788
imp 784 789
imp 770 790
* 57 362
+ 792 57
+ 771 793
+ 760 794
+ 746 795
* 1 362
+ 797 1
+ 776 798
+ 747 799
+ 759 800
+ 796 801
= 802 8
+ 61 796
+ 54 801
+ 804 805
+ 61 8
= 806 807
imp 803 808
imp 770 809
all 810
= 769 20
* 57 587
+ 813 57
+ 792 814
+ 776 815
+ 747 816
* 1 587
+ 818 1
+ 797 819
+ 771 820
+ 760 821
+ 817 822
= 823 8
+ 61 817
+ 54 822
+ 825 826
= 827 372
imp 824 828
imp 812 829
all 830
all 831
* 57 601
+ 833 57
+ 813 834
+ 797 835
+ 771 836
+ 837 113
= 838 8
+ 61 837
+ 54 113
+ 840 841
= 842 372
imp 839 843
imp 812 844
all 845
all 846
all 847
+ 61 128
+ 849 841
= 850 372
imp 366 851
imp 812 852
all 853
all 854
all 855
all 856
+ 57 237
= 858 20
+ 849 370
= 860 372
imp 366 861
imp 859 862
all 863
all 864
all 865
all 866
all 867
spec 381 57 662
spec 868 1 869
spec 857 756 870
spec 848 764 871
spec 832 57 872
spec 811 751 873
spec 791 0 874
spec 3 57 662
mp 770 875 876
+ 755 763
= 878 750
+ 774 779
= 880 782
+ 61 774
+ 54 779
+ 882 883
+ 61 782
= 884 885
imp 881 886
imp 770 887
+ 795 800
= 889 8
+ 61 795
+ 54 800
+ 891 892
= 893 807
imp 890 894
imp 770 895
all 896
+ 816 821
= 898 8
+ 61 816
+ 54 821
+ 900 901
= 902 372
imp 899 903
imp 812 904
all 905
all 906
+ 836 113
= 908 8
+ 61 836
+ 910 841
= 911 372
imp 909 912
imp 812 913
all 914
all 915
all 916
spec 857 755 870
spec 917 763 918
spec 907 57 919
spec 897 750 920
spec 888 8 921
mp 770 922 876
+ 749 762
= 924 749
+ 1 57
= 926 57
+ 773 778
= 928 773
+ 54 773
+ 61 778
+ 930 931
+ 61 773
= 932 933
imp 929 934
imp 927 935
+ 794 799
= 937 8
+ 54 794
+ 61 799
+ 939 940
= 941 807
imp 938 942
imp 927 943
all 944
= 926 20
+ 815 820
= 947 8
+ 54 815
+ 61 820
+ 949 950
= 951 372
imp 948 952
imp 946 953
all 954
all 955
+ 835 113
= 957 8
+ 54 835
+ 61 113
+ 959 960
= 961 372
imp 958 962
imp 946 963
all 964
all 965
all 966
+ 54 128
+ 968 960
= 969 372
imp 366 970
imp 946 971
all 972
all 973
all 974
all 975
+ 1 237
= 977 20
+ 968 370
= 979 372
imp 366 980
imp 978 981
all 982
all 983
all 984
all 985
all 986
spec 381 1 662
spec 987 57 988
spec 976 749 989
spec 967 762 990
spec 956 57 991
spec 945 749 992
spec 936 20 993
spec 6 57 662
mp 927 994 995
+ 748 761
= 997 748
+ 772 777
= 999 772
+ 61 772
+ 54 777
+ 1001 1002
= 1003 1001
imp 1000 1004
imp 770 1005
+ 793 798
= 1007 8
+ 61 793
+ 54 798
+ 1009 1010
= 1011 807
imp 1008 1012
imp 770 1013
all 1014
+ 814 819
= 1016 8
+ 61 814
+ 54 819
+ 1018 1019
= 1020 372
imp 1017 1021
imp 812 1022
all 1023
all 1024
+ 834 113
= 1026 8
+ 61 834
+ 1028 841
= 1029 372
imp 1027 1030
imp 812 1031
all 1032
all 1033
all 1034
spec 857 748 870
spec 1035 761 1036
spec 1025 57 1037
spec 1015 748 1038
spec 1006 113 1039
mp 770 1040 876
+ 61 57
+ 54 1
+ 1042 1043
= 1044 1042
imp 770 1045
imp 770 1046
= 769 8
= 1044 807
imp 1048 1049
imp 770 1050
all 1051
= 1044 372
imp 1048 1053
imp 812 1054
all 1055
all 1056
+ 57 113
= 1058 8
+ 1042 841
= 1060 372
imp 1059 1061
imp 812 1062
all 1063
all 1064
all 1065
spec 857 57 870
spec 1066 1 1067
spec 1057 57 1068
spec 1052 57 1069
spec 1047 128 1070
mp 770 1071 876
mp 770 1072 876
mp 998 1041 1073
mp 925 996 1074
mp 879 923 1075
mp 768 877 1076
= 20 765
= 733 757
+ 744 775
= 680 1080
= 113 0
+ 1080 0
= 681 1083
imp 1082 1084
imp 1081 1085
= 698 8
= 128 0
= 699 11
imp 1088 1089
imp 1087 1090
all 1091
+ 587 113
+ 599 1093
+ 1094 128
= 1095 8
+ 1095 20
= 1097 11
imp 281 1098
imp 1096 1099
all 1100
all 1101
spec 351 733 662
spec 1102 20 1103
spec 1092 757 1104
spec 1086 765 1105
= 680 0
+ 758 755
+ 61 1108
+ 355 762
+ 744 1110
+ 54 1111
+ 1109 1112
+ 1108 1111
= 1114 756
+ 355 774
+ 759 778
+ 745 1117
+ 1116 1118
= 1119 775
+ 61 1116
+ 54 1118
+ 1121 1122
= 1123 785
imp 1120 1124
imp 770 1125
+ 759 795
+ 760 799
+ 746 1128
+ 1127 1129
= 1130 8
+ 61 1127
+ 54 1129
+ 1132 1133
= 1134 807
imp 1131 1135
imp 770 1136
all 1137
+ 760 816
+ 776 820
+ 747 1140
+ 1139 1141
= 1142 8
+ 61 1139
+ 54 1141
+ 1144 1145
= 1146 372
imp 1143 1147
imp 812 1148
all 1149
all 1150
+ 776 836
+ 1152 113
= 1153 8
+ 61 1152
+ 1155 841
= 1156 372
imp 1154 1157
imp 812 1158
all 1159
all 1160
all 1161
spec 857 1108 870
spec 1162 1111 1163
spec 1151 57 1164
spec 1138 756 1165
spec 1126 0 1166
mp 770 1167 876
+ 755 1110
= 1169 755
+ 774 1117
= 1171 774
+ 54 774
+ 61 1117
+ 1173 1174
= 1175 882
imp 1172 1176
imp 927 1177
+ 795 1128
= 1179 8
+ 54 795
+ 61 1128
+ 1181 1182
= 1183 807
imp 1180 1184
imp 927 1185
all 1186
+ 816 1140
= 1188 8
+ 54 816
+ 61 1140
+ 1190 1191
= 1192 372
imp 1189 1193
imp 946 1194
all 1195
all 1196
+ 54 836
+ 1198 960
= 1199 372
imp 909 1200
imp 946 1201
all 1202
all 1203
all 1204
spec 976 755 989
spec 1205 1110 1206
spec 1197 57 1207
spec 1187 755 1208
spec 1178 8 1209
mp 927 1210 995
+ 1 1
= 1212 1
+ 54 778
+ 930 1214
= 1215 930
imp 929 1216
imp 1213 1217
+ 54 799
+ 939 1219
+ 54 8
= 1220 1221
imp 938 1222
imp 1213 1223
all 1224
= 1212 20
+ 54 820
+ 949 1227
= 1228 372
imp 948 1229
imp 1226 1230
all 1231
all 1232
+ 959 841
= 1234 372
imp 958 1235
imp 1226 1236
all 1237
all 1238
all 1239
+ 968 841
= 1241 372
imp 366 1242
imp 1226 1243
all 1244
all 1245
all 1246
all 1247
spec 987 1 988
spec 1248 749 1249
spec 1240 762 1250
spec 1233 1 1251
spec 1225 749 1252
spec 1218 20 1253
spec 3 1 662
mp 1213 1254 1255
mp 925 1256 1074
mp 1170 1211 1257
mp 1115 1168 1258
= 8 1112
= 732 1109
+ 744 1116
= 679 1262
+ 1262 0
= 680 1264
imp 281 1265
imp 1263 1266
= 697 8
= 698 11
imp 1082 1269
imp 1268 1270
all 1271
= 1094 8
+ 1094 20
= 1274 11
imp 281 1275
imp 1273 1276
all 1277
all 1278
spec 351 732 662
spec 1279 8 1280
spec 1272 1109 1281
spec 1267 1112 1282
= 679 0
+ 760 57
+ 746 1285
+ 355 1286
+ 758 1287
+ 54 1288
+ 747 1
+ 759 1290
+ 355 1291
+ 758 1292
+ 61 1293
+ 1289 1294
+ 1288 1293
= 1296 1108
+ 776 57
+ 747 1298
+ 759 1299
+ 355 1300
+ 771 1
+ 760 1302
+ 759 1303
+ 355 1304
+ 1301 1305
= 1306 1116
+ 54 1301
+ 61 1305
+ 1308 1309
= 1310 1121
imp 1307 1311
imp 927 1312
+ 797 57
+ 771 1314
+ 760 1315
+ 759 1316
+ 792 1
+ 776 1318
+ 760 1319
+ 759 1320
+ 1317 1321
= 1322 8
+ 54 1317
+ 61 1321
+ 1324 1325
= 1326 807
imp 1323 1327
imp 927 1328
all 1329
+ 818 57
+ 792 1331
+ 776 1332
+ 760 1333
+ 813 1
+ 797 1335
+ 776 1336
+ 760 1337
+ 1334 1338
= 1339 8
+ 54 1334
+ 61 1338
+ 1341 1342
= 1343 372
imp 1340 1344
imp 946 1345
all 1346
all 1347
* 1 601
+ 1349 57
+ 813 1350
+ 797 1351
+ 776 1352
+ 1353 113
= 1354 8
+ 54 1353
+ 1356 960
= 1357 372
imp 1355 1358
imp 946 1359
all 1360
all 1361
all 1362
spec 976 1288 989
spec 1363 1293 1364
spec 1348 57 1365
spec 1330 1108 1366
spec 1313 0 1367
mp 927 1368 995
+ 1287 1292
= 1370 755
+ 1300 1304
= 1372 774
+ 54 1300
+ 54 1304
+ 1374 1375
= 1376 1173
imp 1373 1377
imp 1213 1378
+ 1316 1320
= 1380 8
+ 54 1316
+ 54 1320
+ 1382 1383
= 1384 1221
imp 1381 1385
imp 1213 1386
all 1387
+ 1333 1337
= 1389 8
+ 54 1333
+ 54 1337
+ 1391 1392
= 1393 372
imp 1390 1394
imp 1226 1395
all 1396
all 1397
+ 1352 113
= 1399 8
+ 54 1352
+ 1401 841
= 1402 372
imp 1400 1403
imp 1226 1404
all 1405
all 1406
all 1407
spec 1248 1287 1249
spec 1408 1292 1409
spec 1398 1 1410
spec 1388 755 1411
spec 1379 8 1412
mp 1213 1413 1255
+ 1286 1291
= 1415 749
+ 1299 1303
= 1417 773
+ 54 1299
+ 54 1303
+ 1419 1420
= 1421 930
imp 1418 1422
imp 1213 1423
+ 1315 1319
= 1425 8
+ 54 1315
+ 54 1319
+ 1427 1428
= 1429 1221
imp 1426 1430
imp 1213 1431
all 1432
+ 1332 1336
= 1434 8
+ 54 1332
+ 54 1336
+ 1436 1437
= 1438 372
imp 1435 1439
imp 1226 1440
all 1441
all 1442
+ 1351 113
= 1444 8
+ 54 1351
+ 1446 841
= 1447 372
imp 1445 1448
imp 1226 1449
all 1450
all 1451
all 1452
spec 1248 1286 1249
spec 1453 1291 1454
spec 1443 1 1455
spec 1433 749 1456
spec 1424 20 1457
mp 1213 1458 1255
+ 1285 1290
= 1460 748
+ 1298 1302
= 1462 772
+ 61 1298
+ 54 1302
+ 1464 1465
= 1466 1001
imp 1463 1467
imp 770 1468
+ 1314 1318
= 1470 8
+ 61 1314
+ 54 1318
+ 1472 1473
= 1474 807
imp 1471 1475
imp 770 1476
all 1477
+ 1331 1335
= 1479 8
+ 61 1331
+ 54 1335
+ 1481 1482
= 1483 372
imp 1480 1484
imp 812 1485
all 1486
all 1487
+ 1350 113
= 1489 8
+ 61 1350
+ 1491 841
= 1492 372
imp 1490 1493
imp 812 1494
all 1495
all 1496
all 1497
spec 857 1285 870
spec 1498 1290 1499
spec 1488 57 1500
spec 1478 748 1501
spec 1469 113 1502
mp 770 1503 876
+ 54 57
+ 61 1
+ 1505 1506
= 1507 1042
imp 770 1508
imp 927 1509
= 1507 807
imp 1048 1511
imp 927 1512
all 1513
= 1507 372
imp 1048 1515
imp 946 1516
all 1517
all 1518
+ 1505 960
= 1520 372
imp 1059 1521
imp 946 1522
all 1523
all 1524
all 1525
spec 976 57 989
spec 1526 1 1527
spec 1519 57 1528
spec 1514 57 1529
spec 1510 128 1530
mp 927 1531 995
mp 770 1532 876
mp 1461 1504 1533
mp 1416 1459 1534
mp 1371 1414 1535
mp 1297 1369 1536
= 129 1294
= 258 1289
+ 758 1301
= 235 1540
= 678 0
+ 1540 0
= 679 1543
imp 1542 1544
imp 1541 1545
= 238 8
= 696 0
= 697 11
imp 1548 1549
imp 1547 1550
all 1551
= 599 8
+ 599 20
= 1554 11
imp 281 1555
imp 1553 1556
all 1557
all 1558
spec 351 258 662
spec 1559 129 1560
spec 1552 1289 1561
spec 1546 1294 1562
= 235 0
+ 57 128
= 1565 0
+ 759 1285
+ 355 1567
+ 758 1568
+ 54 1569
+ 746 761
+ 355 1571
+ 758 1572
+ 54 1573
+ 1570 1574
+ 1569 1573
= 1576 1288
+ 760 1298
+ 759 1578
+ 355 1579
+ 747 777
+ 759 1581
+ 355 1582
+ 1580 1583
= 1584 1301
+ 54 1580
+ 54 1583
+ 1586 1587
= 1588 1308
imp 1585 1589
imp 1213 1590
+ 776 1314
+ 760 1592
+ 759 1593
+ 771 798
+ 760 1595
+ 759 1596
+ 1594 1597
= 1598 8
+ 54 1594
+ 54 1597
+ 1600 1601
= 1602 1221
imp 1599 1603
imp 1213 1604
all 1605
+ 797 1331
+ 776 1607
+ 760 1608
+ 792 819
+ 776 1610
+ 760 1611
+ 1609 1612
= 1613 8
+ 54 1609
+ 54 1612
+ 1615 1616
= 1617 372
imp 1614 1618
imp 1226 1619
all 1620
all 1621
+ 818 1350
+ 797 1623
+ 776 1624
+ 1625 113
= 1626 8
+ 54 1625
+ 1628 841
= 1629 372
imp 1627 1630
imp 1226 1631
all 1632
all 1633
all 1634
spec 1248 1569 1249
spec 1635 1573 1636
spec 1622 1 1637
spec 1606 1288 1638
spec 1591 0 1639
mp 1213 1640 1255
+ 1568 1572
= 1642 1287
+ 1579 1582
= 1644 1300
+ 54 1579
+ 54 1582
+ 1646 1647
= 1648 1374
imp 1645 1649
imp 1213 1650
+ 1593 1596
= 1652 8
+ 54 1593
+ 54 1596
+ 1654 1655
= 1656 1221
imp 1653 1657
imp 1213 1658
all 1659
+ 1608 1611
= 1661 8
+ 54 1608
+ 54 1611
+ 1663 1664
= 1665 372
imp 1662 1666
imp 1226 1667
all 1668
all 1669
+ 1624 113
= 1671 8
+ 54 1624
+ 1673 841
= 1674 372
imp 1672 1675
imp 1226 1676
all 1677
all 1678
all 1679
spec 1248 1568 1249
spec 1680 1572 1681
spec 1670 1 1682
spec 1660 1287 1683
spec 1651 8 1684
mp 1213 1685 1255
+ 1567 1571
= 1687 1286
+ 1578 1581
= 1689 1299
+ 54 1578
+ 54 1581
+ 1691 1692
= 1693 1419
imp 1690 1694
imp 1213 1695
+ 1592 1595
= 1697 8
+ 54 1592
+ 54 1595
+ 1699 1700
= 1701 1221
imp 1698 1702
imp 1213 1703
all 1704
+ 1607 1610
= 1706 8
+ 54 1607
+ 54 1610
+ 1708 1709
= 1710 372
imp 1707 1711
imp 1226 1712
all 1713
all 1714
+ 1623 113
= 1716 8
+ 54 1623
+ 1718 841
= 1719 372
imp 1717 1720
imp 1226 1721
all 1722
all 1723
all 1724
spec 1248 1567 1249
spec 1725 1571 1726
spec 1715 1 1727
spec 1705 1286 1728
spec 1696 20 1729
mp 1213 1730 1255
+ 1285 761
= 1732 1285
+ 1298 777
= 1734 1298
+ 54 1298
+ 61 777
+ 1736 1737
= 1738 1464
imp 1735 1739
imp 927 1740
+ 1314 798
= 1742 8
+ 54 1314
+ 61 798
+ 1744 1745
= 1746 807
imp 1743 1747
imp 927 1748
all 1749
+ 1331 819
= 1751 8
+ 54 1331
+ 61 819
+ 1753 1754
= 1755 372
imp 1752 1756
imp 946 1757
all 1758
all 1759
+ 54 1350
+ 1761 960
= 1762 372
imp 1490 1763
imp 946 1764
all 1765
all 1766
all 1767
spec 976 1285 989
spec 1768 761 1769
spec 1760 57 1770
spec 1750 1285 1771
spec 1741 113 1772
mp 927 1773 995
+ 1505 1043
= 1775 1505
imp 770 1776
imp 1213 1777
= 1775 1221
imp 1048 1779
imp 1213 1780
all 1781
= 1775 372
imp 1048 1783
imp 1226 1784
all 1785
all 1786
+ 1505 841
= 1788 372
imp 1059 1789
imp 1226 1790
all 1791
all 1792
all 1793
spec 1248 57 1249
spec 1794 1 1795
spec 1787 1 1796
spec 1782 57 1797
spec 1778 128 1798
mp 1213 1799 1255
mp 770 1800 876
mp 1733 1774 1801
mp 1688 1731 1802
mp 1643 1686 1803
mp 1577 1641 1804
= 113 1574
= 57 1570
+ 758 1580
= 57 1808
+ 1808 0
= 1565 1810
imp 1088 1811
imp 1809 1812
= 57 8
= 237 0
= 858 11
imp 1815 1816
imp 1814 1817
all 1818
+ 57 20
= 1820 11
imp 281 1821
imp 1814 1822
all 1823
all 1824
spec 351 57 662
spec 1825 113 1826
spec 1819 1570 1827
spec 1813 1574 1828
= 57 1569
= 57 0
+ 758 0
= 57 1832
imp 1831 1833
spec 360 0 662
spec 359 57 1835
spec 1834 1569 1836
= 57 1568
= 57 356
imp 1831 1839
+ 759 0
= 8 1841
imp 105 1842
all 1843
spec 360 8 662
spec 1844 57 1845
spec 1840 1568 1846
= 57 1567
= 57 1841
imp 1831 1849
+ 760 0
= 8 1851
imp 105 1852
all 1853
spec 360 20 662
spec 1854 57 1855
spec 1850 1567 1856
= 57 1285
= 57 1851
imp 1831 1859
+ 776 0
= 8 1861
imp 105 1862
all 1863
spec 360 113 662
spec 1864 57 1865
spec 1860 1285 1866
= 57 57
= 57 1861
imp 1831 1869
+ 797 0
= 8 1871
imp 105 1872
all 1873
spec 360 128 662
spec 1874 57 1875
spec 1870 57 1876
refl 57
law 1878
mp 1868 1877 1879
mp 1858 1867 1880
mp 1848 1857 1881
mp 1838 1847 1882
mp 1830 1837 1883
mp 1807 1829 1884
+ 758 1583
= 0 1886
= 1886 0
+ 1 113
spec 6 113 662
+ 1 1573
+ 1 1583
= 1892 5
= 1583 0
+ 1 1572
+ 1 1582
= 1896 5
= 1582 0
+ 1 1571
+ 1 1581
= 1900 5
= 1581 0
+ 113 1
add0 113
law 1904
+ 113 761
+ 128 777
= 1907 129
= 777 0
add0 1
law 1910
= 777 2
spec 55 128 662
refl 761
law 1914
subst 1912 760 1 1913 1915
subst 1909 1212 1 1911 1916
refl 1906
law 1918
subst 1908 761 1 1917 1919
+ 0 777
= 1581 1921
spec 62 113 662
refl 1571
law 1924
subst 1922 746 113 1923 1925
subst 1902 1906 1903 1920 1926
subst 1902 1903 113 1905 1927
refl 1899
law 1929
subst 1901 1571 113 1928 1930
+ 0 1581
= 1582 1932
spec 55 20 662
refl 1572
law 1935
subst 1933 355 1 1934 1936
subst 1898 1899 1889 1931 1937
subst 1898 1889 113 1890 1938
refl 1895
law 1940
subst 1897 1572 113 1939 1941
+ 0 1582
= 1583 1943
spec 55 8 662
refl 1573
law 1946
subst 1944 758 1 1945 1947
subst 1894 1895 1889 1942 1948
subst 1894 1889 113 1890 1949
refl 1891
law 1951
subst 1893 1573 113 1950 1952
+ 0 1583
= 1886 1954
spec 55 0 662
refl 1574
law 1957
subst 1955 54 1 1956 1958
subst 1888 1891 1889 1953 1959
subst 1888 1889 113 1890 1960
subst 1887 1574 113 1961 1958
mp 1806 1885 1962
subst 1566 1575 1289 1805 1963
spec 353 113 662
subst 1564 1058 1289 1964 1965
mp 1539 1563 1966
+ 54 1293
+ 758 1110
+ 61 1969
+ 1968 1970
+ 1293 1969
= 1972 1293
+ 355 1117
+ 1305 1974
= 1975 1305
+ 54 1305
+ 61 1974
+ 1977 1978
= 1979 1309
imp 1976 1980
imp 927 1981
+ 759 1128
+ 1321 1983
= 1984 8
+ 54 1321
+ 61 1983
+ 1986 1987
= 1988 807
imp 1985 1989
imp 927 1990
all 1991
+ 760 1140
+ 1338 1993
= 1994 8
+ 54 1338
+ 61 1993
+ 1996 1997
= 1998 372
imp 1995 1999
imp 946 2000
all 2001
all 2002
+ 833 1
+ 818 2004
+ 797 2005
+ 776 2006
+ 2007 113
= 2008 8
+ 54 2007
+ 2010 960
= 2011 372
imp 2009 2012
imp 946 2013
all 2014
all 2015
all 2016
spec 976 1293 989
spec 2017 1969 2018
spec 2003 57 2019
spec 1992 1293 2020
spec 1982 0 2021
mp 927 2022 995
+ 1292 1110
= 2024 1292
+ 1304 1117
= 2026 1304
+ 54 1117
+ 1375 2028
= 2029 1375
imp 2027 2030
imp 1213 2031
+ 1320 1128
= 2033 8
+ 54 1128
+ 1383 2035
= 2036 1221
imp 2034 2037
imp 1213 2038
all 2039
+ 1337 1140
= 2041 8
+ 54 1140
+ 1392 2043
= 2044 372
imp 2042 2045
imp 1226 2046
all 2047
all 2048
+ 2006 113
= 2050 8
+ 54 2006
+ 2052 841
= 2053 372
imp 2051 2054
imp 1226 2055
all 2056
all 2057
all 2058
spec 1248 1292 1249
spec 2059 1110 2060
spec 2049 1 2061
spec 2040 1292 2062
spec 2032 8 2063
mp 1213 2064 1255
+ 1291 762
= 2066 1291
+ 1303 778
= 2068 1303
+ 1420 1214
= 2070 1420
imp 2069 2071
imp 1213 2072
+ 1319 799
= 2074 8
+ 1428 1219
= 2076 1221
imp 2075 2077
imp 1213 2078
all 2079
+ 1336 820
= 2081 8
+ 1437 1227
= 2083 372
imp 2082 2084
imp 1226 2085
all 2086
all 2087
+ 2005 113
= 2089 8
+ 54 2005
+ 2091 841
= 2092 372
imp 2090 2093
imp 1226 2094
all 2095
all 2096
all 2097
spec 1248 1291 1249
spec 2098 762 2099
spec 2088 1 2100
spec 2080 1291 2101
spec 2073 20 2102
mp 1213 2103 1255
+ 1290 761
= 2105 1290
+ 1302 777
= 2107 1302
+ 1465 1002
= 2109 1465
imp 2108 2110
imp 1213 2111
+ 1318 798
= 2113 8
+ 1473 1010
= 2115 1221
imp 2114 2116
imp 1213 2117
all 2118
+ 1335 819
= 2120 8
+ 1482 1019
= 2122 372
imp 2121 2123
imp 1226 2124
all 2125
all 2126
+ 2004 113
= 2128 8
+ 54 2004
+ 2130 841
= 2131 372
imp 2129 2132
imp 1226 2133
all 2134
all 2135
all 2136
spec 1248 1290 1249
spec 2137 761 2138
spec 2127 1 2139
spec 2119 1290 2140
spec 2112 113 2141
mp 1213 2142 1255
+ 1506 1043
= 2144 1506
imp 1213 2145
imp 770 2146
= 1212 8
= 2144 807
imp 2148 2149
imp 770 2150
all 2151
= 2144 372
imp 2148 2153
imp 812 2154
all 2155
all 2156
= 1889 8
+ 1506 841
= 2159 372
imp 2158 2160
imp 812 2161
all 2162
all 2163
all 2164
spec 857 1 870
spec 2165 1 2166
spec 2157 57 2167
spec 2152 1 2168
spec 2147 128 2169
mp 770 2170 876
mp 1213 2171 1255
mp 2106 2143 2172
mp 2067 2104 2173
mp 2025 2065 2174
mp 1973 2023 2175
= 0 1970
= 128 1968
+ 758 1305
= 237 2179
+ 2179 0
= 678 2181
imp 105 2182
imp 2180 2183
= 362 8
= 696 11
imp 281 2186
imp 2185 2187
all 2188
= 587 8
+ 587 20
= 2191 11
imp 281 2192
imp 2190 2193
all 2194
all 2195
spec 351 128 662
spec 2196 0 2197
spec 2189 1968 2198
spec 2184 1970 2199
= 0 2179
= 2179 0
+ 1 128
spec 6 128 662
+ 1 1293
+ 1 1305
= 2206 5
= 1305 0
+ 1 1292
+ 1 1304
= 2210 5
= 1304 0
+ 1 1291
+ 1 1303
= 2214 5
= 1303 0
+ 1 1290
+ 1 1302
= 2218 5
= 1302 0
+ 128 1
add0 128
law 2222
= 1302 2
spec 62 128 662
refl 1290
law 2226
subst 2224 747 128 2225 2227
subst 2220 2221 128 2223 2228
refl 2217
law 2230
subst 2219 1290 128 2229 2231
+ 0 1302
= 1303 2233
spec 55 113 662
refl 1291
law 2236
subst 2234 759 1 2235 2237
subst 2216 2217 2203 2232 2238
subst 2216 2203 128 2204 2239
refl 2213
law 2241
subst 2215 1291 128 2240 2242
+ 0 1303
= 1304 2244
refl 1292
law 2246
subst 2245 355 1 1934 2247
subst 2212 2213 2203 2243 2248
subst 2212 2203 128 2204 2249
refl 2209
law 2251
subst 2211 1292 128 2250 2252
+ 0 1304
= 1305 2254
refl 1293
law 2256
subst 2255 758 1 1945 2257
subst 2208 2209 2203 2253 2258
subst 2208 2203 128 2204 2259
refl 2205
law 2261
subst 2207 1293 128 2260 2262
+ 0 1305
= 2179 2264
refl 1968
law 2266
subst 2265 54 1 1956 2267
subst 2202 2205 2203 2263 2268
subst 2202 2203 128 2204 2269
subst 2201 1968 128 2270 2267
mp 2178 2200 2271
+ 744 1974
= 0 2273
= 2273 0
add0 0
law 2276
+ 0 1969
+ 8 1974
= 2279 11
= 1974 0
+ 1 1110
+ 1 1117
= 2283 5
= 1117 0
+ 1 762
+ 1 778
= 2287 5
= 778 0
+ 1 761
+ 1 777
= 2291 5
refl 2290
law 2293
subst 2292 761 1 1917 2294
= 778 1921
refl 762
law 2297
subst 2296 759 1 2235 2298
subst 2289 2290 1212 2295 2299
subst 2289 1212 1 1911 2300
refl 2286
law 2302
subst 2288 762 1 2301 2303
+ 0 778
= 1117 2305
refl 1110
law 2307
subst 2306 355 1 1934 2308
subst 2285 2286 1212 2304 2309
subst 2285 1212 1 1911 2310
refl 2282
law 2312
subst 2284 1110 1 2311 2313
+ 0 1117
= 1974 2315
refl 1969
law 2317
subst 2316 758 1 1945 2318
subst 2281 2282 1212 2314 2319
subst 2281 1212 1 1911 2320
refl 2278
law 2322
subst 2280 1969 1 2321 2323
+ 0 1974
= 2273 2325
spec 62 0 662
refl 1970
law 2328
subst 2326 61 0 2327 2329
subst 2275 2278 2 2324 2330
subst 2275 2 0 2277 2331
subst 2274 1970 0 2332 2329
mp 2177 2272 2333
subst 1542 1971 1294 2176 2334
mp 1538 1967 2335
subst 1284 1295 1109 1537 2336
mp 1261 1283 2337
+ 758 1118
= 0 2339
= 2339 0
+ 1 8
spec 6 8 662
+ 1 1111
+ 1 1118
= 2345 5
= 1118 0
+ 8 1
add0 8
law 2349
+ 8 1110
+ 20 1117
= 2352 28
refl 2351
law 2354
subst 2353 1110 1 2311 2355
= 1118 2315
spec 62 8 662
refl 1111
law 2359
subst 2357 744 8 2358 2360
subst 2347 2351 2348 2356 2361
subst 2347 2348 8 2350 2362
refl 2344
law 2364
subst 2346 1111 8 2363 2365
+ 0 1118
= 2339 2367
refl 1112
law 2369
subst 2368 54 1 1956 2370
subst 2341 2344 2342 2366 2371
subst 2341 2342 8 2343 2372
subst 2340 1112 8 2373 2370
mp 1260 2338 2374
subst 1107 1113 757 1259 2375
mp 1079 1106 2376
+ 758 780
= 0 2378
= 2378 0
+ 1 20
spec 6 20 662
+ 1 764
+ 1 780
= 2384 5
= 780 0
+ 1 763
+ 1 779
= 2388 5
= 779 0
+ 20 1
add0 20
law 2392
+ 20 762
+ 113 778
= 2395 114
refl 2394
law 2397
subst 2396 762 1 2301 2398
= 779 2305
spec 62 20 662
refl 763
law 2402
subst 2400 745 20 2401 2403
subst 2390 2394 2391 2399 2404
subst 2390 2391 20 2393 2405
refl 2387
law 2407
subst 2389 763 20 2406 2408
+ 0 779
= 780 2410
refl 764
law 2412
subst 2411 758 1 1945 2413
subst 2386 2387 2381 2409 2414
subst 2386 2381 20 2382 2415
refl 2383
law 2417
subst 2385 764 20 2416 2418
+ 0 780
= 2378 2420
refl 765
law 2422
subst 2421 54 1 1956 2423
subst 2380 2383 2381 2419 2424
subst 2380 2381 20 2382 2425
subst 2379 765 20 2426 2423
mp 1078 2377 2427
subst 754 766 752 1077 2428
refl 734
law 2430
subst 753 734 752 2429 2431
+ 54 1969
+ 752 2433
+ 751 1969
= 2435 751
+ 783 1974
= 2437 783
+ 54 1974
+ 788 2439
= 2440 788
imp 2438 2441
imp 770 2442
+ 747 794
+ 746 2444
+ 2445 1983
= 2446 8
+ 61 2445
+ 54 1983
+ 2448 2449
= 2450 807
imp 2447 2451
imp 770 2452
all 2453
+ 771 815
+ 747 2455
+ 2456 1993
= 2457 8
+ 61 2456
+ 54 1993
+ 2459 2460
= 2461 372
imp 2458 2462
imp 812 2463
all 2464
all 2465
+ 792 835
+ 771 2467
+ 2468 113
= 2469 8
+ 61 2468
+ 2471 841
= 2472 372
imp 2470 2473
imp 812 2474
all 2475
all 2476
all 2477
spec 857 751 870
spec 2478 1969 2479
spec 2466 57 2480
spec 2454 751 2481
spec 2443 0 2482
mp 770 2483 876
+ 750 1110
= 2485 750
+ 782 1117
= 2487 782
+ 885 2028
= 2489 885
imp 2488 2490
imp 770 2491
+ 2444 1128
= 2493 8
+ 61 2444
+ 2495 2035
= 2496 807
imp 2494 2497
imp 770 2498
all 2499
+ 2455 1140
= 2501 8
+ 61 2455
+ 2503 2043
= 2504 372
imp 2502 2505
imp 812 2506
all 2507
all 2508
+ 2467 113
= 2510 8
+ 61 2467
+ 2512 841
= 2513 372
imp 2511 2514
imp 812 2515
all 2516
all 2517
all 2518
spec 857 750 870
spec 2519 1110 2520
spec 2509 57 2521
spec 2500 750 2522
spec 2492 8 2523
mp 770 2524 876
+ 933 1214
= 2526 933
imp 929 2527
imp 770 2528
+ 61 794
+ 2530 1219
= 2531 807
imp 938 2532
imp 770 2533
all 2534
+ 61 815
+ 2536 1227
= 2537 372
imp 948 2538
imp 812 2539
all 2540
all 2541
+ 61 835
+ 2543 841
= 2544 372
imp 958 2545
imp 812 2546
all 2547
all 2548
all 2549
spec 857 749 870
spec 2550 762 2551
spec 2542 57 2552
spec 2535 749 2553
spec 2529 20 2554
mp 770 2555 876
mp 925 2556 1074
mp 2486 2525 2557
mp 2436 2484 2558
= 1 2433
= 735 752
+ 744 783
= 668 2562
= 1 0
+ 2562 0
= 742 2565
imp 2564 2566
imp 2563 2567
= 694 8
+ 694 1
= 2570 11
imp 2564 2571
imp 2569 2572
all 2573
= 719 8
+ 719 20
= 2576 11
imp 281 2577
imp 2575 2578
all 2579
all 2580
spec 351 735 662
spec 2581 1 2582
spec 2574 752 2583
spec 2568 2433 2584
= 668 0
+ 57 676
+ 57 667
= 2588 0
+ 746 1290
+ 745 2590
+ 744 2591
+ 61 2592
+ 1570 2593
+ 1569 2592
= 2595 751
+ 747 1302
+ 746 2597
+ 745 2598
+ 1580 2599
= 2600 783
+ 61 2599
+ 1586 2602
= 2603 788
imp 2601 2604
imp 927 2605
+ 771 1318
+ 747 2607
+ 746 2608
+ 1594 2609
= 2610 8
+ 61 2609
+ 1600 2612
= 2613 807
imp 2611 2614
imp 927 2615
all 2616
+ 792 1335
+ 771 2618
+ 747 2619
+ 1609 2620
= 2621 8
+ 61 2620
+ 1615 2623
= 2624 372
imp 2622 2625
imp 946 2626
all 2627
all 2628
+ 1628 960
= 2630 372
imp 1627 2631
imp 946 2632
all 2633
all 2634
all 2635
spec 976 1569 989
spec 2636 2592 2637
spec 2629 57 2638
spec 2617 751 2639
spec 2606 0 2640
mp 927 2641 995
+ 1568 2591
= 2643 750
+ 1579 2598
= 2645 782
+ 61 2598
+ 1646 2647
= 2648 885
imp 2646 2649
imp 927 2650
+ 1593 2608
= 2652 8
+ 61 2608
+ 1654 2654
= 2655 807
imp 2653 2656
imp 927 2657
all 2658
+ 1608 2619
= 2660 8
+ 61 2619
+ 1663 2662
= 2663 372
imp 2661 2664
imp 946 2665
all 2666
all 2667
+ 1673 960
= 2669 372
imp 1672 2670
imp 946 2671
all 2672
all 2673
all 2674
spec 976 1568 989
spec 2675 2591 2676
spec 2668 57 2677
spec 2659 750 2678
spec 2651 8 2679
mp 927 2680 995
+ 1567 2590
= 2682 749
+ 1578 2597
= 2684 773
+ 61 2597
+ 1691 2686
= 2687 933
imp 2685 2688
imp 927 2689
+ 1592 2607
= 2691 8
+ 61 2607
+ 1699 2693
= 2694 807
imp 2692 2695
imp 927 2696
all 2697
+ 1607 2618
= 2699 8
+ 61 2618
+ 1708 2701
= 2702 372
imp 2700 2703
imp 946 2704
all 2705
all 2706
+ 1718 960
= 2708 372
imp 1717 2709
imp 946 2710
all 2711
all 2712
all 2713
spec 976 1567 989
spec 2714 2590 2715
spec 2707 57 2716
spec 2698 749 2717
spec 2690 20 2718
mp 927 2719 995
+ 61 1302
+ 1736 2721
= 2722 1001
imp 1463 2723
imp 927 2724
+ 61 1318
+ 1744 2726
= 2727 807
imp 1471 2728
imp 927 2729
all 2730
+ 61 1335
+ 1753 2732
= 2733 372
imp 1480 2734
imp 946 2735
all 2736
all 2737
spec 1768 1290 1769
spec 2738 57 2739
spec 2731 748 2740
spec 2725 113 2741
mp 927 2742 995
mp 1461 2743 1533
mp 2683 2720 2744
mp 2644 2681 2745
mp 2596 2642 2746
= 676 2593
= 667 0
= 2588 1810
imp 2749 2750
imp 1809 2751
= 693 0
+ 57 693
= 2754 11
imp 2753 2755
imp 1814 2756
all 2757
spec 1825 676 1826
spec 2758 1570 2759
spec 2752 2593 2760
mp 1807 2761 1884
+ 758 2591
+ 61 2763
+ 2764 1112
+ 2763 1111
= 2766 2592
+ 355 2598
+ 2768 1118
= 2769 2599
+ 61 2768
+ 2771 1122
= 2772 2602
imp 2770 2773
imp 770 2774
+ 759 2608
+ 2776 1129
= 2777 8
+ 61 2776
+ 2779 1133
= 2780 807
imp 2778 2781
imp 770 2782
all 2783
+ 760 2619
+ 2785 1141
= 2786 8
+ 61 2785
+ 2788 1145
= 2789 372
imp 2787 2790
imp 812 2791
all 2792
all 2793
+ 813 2004
+ 792 2795
+ 776 2796
+ 2797 113
= 2798 8
+ 61 2797
+ 2800 841
= 2801 372
imp 2799 2802
imp 812 2803
all 2804
all 2805
all 2806
spec 857 2763 870
spec 2807 1111 2808
spec 2794 57 2809
spec 2784 2592 2810
spec 2775 0 2811
mp 770 2812 876
+ 2591 1110
= 2814 2591
+ 2598 1117
= 2816 2598
+ 54 2598
+ 2818 1174
= 2819 2647
imp 2817 2820
imp 927 2821
+ 2608 1128
= 2823 8
+ 54 2608
+ 2825 1182
= 2826 807
imp 2824 2827
imp 927 2828
all 2829
+ 2619 1140
= 2831 8
+ 54 2619
+ 2833 1191
= 2834 372
imp 2832 2835
imp 946 2836
all 2837
all 2838
+ 2796 113
= 2840 8
+ 54 2796
+ 2842 960
= 2843 372
imp 2841 2844
imp 946 2845
all 2846
all 2847
all 2848
spec 976 2591 989
spec 2849 1110 2850
spec 2839 57 2851
spec 2830 2591 2852
spec 2822 8 2853
mp 927 2854 995
+ 2590 762
= 2856 2590
+ 2597 778
= 2858 2597
+ 2686 1214
= 2860 2686
imp 2859 2861
imp 770 2862
+ 2607 799
= 2864 8
+ 2693 1219
= 2866 807
imp 2865 2867
imp 770 2868
all 2869
+ 2618 820
= 2871 8
+ 2701 1227
= 2873 372
imp 2872 2874
imp 812 2875
all 2876
all 2877
+ 2795 113
= 2879 8
+ 61 2795
+ 2881 841
= 2882 372
imp 2880 2883
imp 812 2884
all 2885
all 2886
all 2887
spec 857 2590 870
spec 2888 762 2889
spec 2878 57 2890
spec 2870 2590 2891
spec 2863 20 2892
mp 770 2893 876
+ 2721 1002
= 2895 2721
imp 2108 2896
imp 770 2897
+ 2726 1010
= 2899 807
imp 2114 2900
imp 770 2901
all 2902
+ 2732 1019
= 2904 372
imp 2121 2905
imp 812 2906
all 2907
all 2908
+ 61 2004
+ 2910 841
= 2911 372
imp 2129 2912
imp 812 2913
all 2914
all 2915
all 2916
spec 857 1290 870
spec 2917 761 2918
spec 2909 57 2919
spec 2903 1290 2920
spec 2898 113 2921
mp 770 2922 876
mp 2106 2923 2172
mp 2857 2894 2924
mp 2815 2855 2925
mp 2767 2813 2926
= 675 2764
+ 744 2768
= 666 2929
+ 2929 0
= 667 2931
imp 281 2932
imp 2930 2933
= 692 8
= 693 11
imp 1082 2936
imp 2935 2937
all 2938
= 717 8
+ 717 20
= 2941 11
imp 281 2942
imp 2940 2943
all 2944
all 2945
spec 351 675 662
spec 2946 8 2947
spec 2939 2764 2948
spec 2934 1112 2949
= 666 0
+ 54 2763
+ 2952 1970
+ 2763 1969
= 2954 2763
+ 2768 1974
= 2956 2768
+ 54 2768
+ 2958 1978
= 2959 2771
imp 2957 2960
imp 927 2961
+ 2776 1983
= 2963 8
+ 54 2776
+ 2965 1987
= 2966 807
imp 2964 2967
imp 927 2968
all 2969
+ 2785 1993
= 2971 8
+ 54 2785
+ 2973 1997
= 2974 372
imp 2972 2975
imp 946 2976
all 2977
all 2978
+ 54 2797
+ 2980 960
= 2981 372
imp 2799 2982
imp 946 2983
all 2984
all 2985
all 2986
spec 976 2763 989
spec 2987 1969 2988
spec 2979 57 2989
spec 2970 2763 2990
spec 2962 0 2991
mp 927 2992 995
+ 2818 2028
= 2994 2818
imp 2817 2995
imp 1213 2996
+ 2825 2035
= 2998 1221
imp 2824 2999
imp 1213 3000
all 3001
+ 2833 2043
= 3003 372
imp 2832 3004
imp 1226 3005
all 3006
all 3007
+ 2842 841
= 3009 372
imp 2841 3010
imp 1226 3011
all 3012
all 3013
all 3014
spec 1248 2591 1249
spec 3015 1110 3016
spec 3008 1 3017
spec 3002 2591 3018
spec 2997 8 3019
mp 1213 3020 1255
mp 2815 3021 2925
mp 2955 2993 3022
= 674 2952
+ 758 2768
= 665 3025
+ 3025 0
= 666 3027
imp 105 3028
imp 3026 3029
= 691 8
= 692 11
imp 281 3032
imp 3031 3033
all 3034
= 716 8
+ 716 20
= 3037 11
imp 281 3038
imp 3036 3039
all 3040
all 3041
spec 351 674 662
spec 3042 0 3043
spec 3035 2952 3044
spec 3030 1970 3045
= 665 0
+ 745 1571
+ 758 3048
+ 54 3049
+ 1968 3050
+ 1293 3049
= 3052 2763
+ 746 1581
+ 355 3054
+ 1305 3055
= 3056 2768
+ 54 3055
+ 1977 3058
= 3059 2958
imp 3057 3060
imp 1213 3061
+ 747 1595
+ 759 3063
+ 1321 3064
= 3065 8
+ 54 3064
+ 1986 3067
= 3068 1221
imp 3066 3069
imp 1213 3070
all 3071
+ 771 1610
+ 760 3073
+ 1338 3074
= 3075 8
+ 54 3074
+ 1996 3077
= 3078 372
imp 3076 3079
imp 1226 3080
all 3081
all 3082
+ 2010 841
= 3084 372
imp 2009 3085
imp 1226 3086
all 3087
all 3088
all 3089
spec 1248 1293 1249
spec 3090 3049 3091
spec 3083 1 3092
spec 3072 2763 3093
spec 3062 0 3094
mp 1213 3095 1255
+ 1292 3048
= 3097 2591
+ 1304 3054
= 3099 2598
+ 54 3054
+ 1375 3101
= 3102 2818
imp 3100 3103
imp 1213 3104
+ 1320 3063
= 3106 8
+ 54 3063
+ 1383 3108
= 3109 1221
imp 3107 3110
imp 1213 3111
all 3112
+ 1337 3073
= 3114 8
+ 54 3073
+ 1392 3116
= 3117 372
imp 3115 3118
imp 1226 3119
all 3120
all 3121
spec 2059 3048 2060
spec 3122 1 3123
spec 3113 2591 3124
spec 3105 8 3125
mp 1213 3126 1255
+ 1291 1571
= 3128 2590
+ 1303 1581
= 3130 2597
+ 61 1581
+ 1420 3132
= 3133 2686
imp 3131 3134
imp 927 3135
+ 1319 1595
= 3137 8
+ 61 1595
+ 1428 3139
= 3140 807
imp 3138 3141
imp 927 3142
all 3143
+ 1336 1610
= 3145 8
+ 61 1610
+ 1437 3147
= 3148 372
imp 3146 3149
imp 946 3150
all 3151
all 3152
+ 2091 960
= 3154 372
imp 2090 3155
imp 946 3156
all 3157
all 3158
all 3159
spec 976 1291 989
spec 3160 1571 3161
spec 3153 57 3162
spec 3144 2590 3163
spec 3136 20 3164
mp 927 3165 995
+ 1465 1737
= 3167 2721
imp 2108 3168
imp 927 3169
+ 1473 1745
= 3171 807
imp 2114 3172
imp 927 3173
all 3174
+ 1482 1754
= 3176 372
imp 2121 3177
imp 946 3178
all 3179
all 3180
+ 2130 960
= 3182 372
imp 2129 3183
imp 946 3184
all 3185
all 3186
all 3187
spec 976 1290 989
spec 3188 761 3189
spec 3181 57 3190
spec 3175 1290 3191
spec 3170 113 3192
mp 927 3193 995
mp 2106 3194 2172
mp 3129 3166 3195
mp 3098 3127 3196
mp 3053 3096 3197
= 546 3050
= 541 0
= 665 2181
imp 3200 3201
imp 2180 3202
= 607 0
= 691 11
imp 3204 3205
imp 2185 3206
all 3207
spec 2196 546 2197
spec 3208 1968 3209
spec 3203 3050 3210
mp 2178 3211 2271
+ 765 1574
+ 764 1573
= 3214 3049
+ 780 1583
= 3216 3055
+ 786 1587
= 3218 3058
imp 3217 3219
imp 1213 3220
+ 801 1597
= 3222 8
+ 805 1601
= 3224 1221
imp 3223 3225
imp 1213 3226
all 3227
+ 822 1612
= 3229 8
+ 826 1616
= 3231 372
imp 3230 3232
imp 1226 3233
all 3234
all 3235
+ 1349 1
+ 818 3237
+ 792 3238
+ 776 3239
+ 3240 113
= 3241 8
+ 54 3240
+ 3243 841
= 3244 372
imp 3242 3245
imp 1226 3246
all 3247
all 3248
all 3249
spec 1248 764 1249
spec 3250 1573 3251
spec 3236 1 3252
spec 3228 3049 3253
spec 3221 0 3254
mp 1213 3255 1255
+ 763 1572
= 3257 3048
+ 779 1582
= 3259 3054
+ 883 1647
= 3261 3101
imp 3260 3262
imp 1213 3263
+ 800 1596
= 3265 8
+ 892 1655
= 3267 1221
imp 3266 3268
imp 1213 3269
all 3270
+ 821 1611
= 3272 8
+ 901 1664
= 3274 372
imp 3273 3275
imp 1226 3276
all 3277
all 3278
+ 3239 113
= 3280 8
+ 54 3239
+ 3282 841
= 3283 372
imp 3281 3284
imp 1226 3285
all 3286
all 3287
all 3288
spec 1248 763 1249
spec 3289 1572 3290
spec 3279 1 3291
spec 3271 3048 3292
spec 3264 8 3293
mp 1213 3294 1255
+ 762 1571
= 3296 1571
+ 778 1581
= 3298 1581
+ 931 1692
= 3300 3132
imp 3299 3301
imp 770 3302
+ 799 1595
= 3304 8
+ 940 1700
= 3306 807
imp 3305 3307
imp 770 3308
all 3309
+ 820 1610
= 3311 8
+ 950 1709
= 3313 372
imp 3312 3314
imp 812 3315
all 3316
all 3317
+ 3238 113
= 3319 8
+ 61 3238
+ 3321 841
= 3322 372
imp 3320 3323
imp 812 3324
all 3325
all 3326
all 3327
spec 857 762 870
spec 3328 1571 3329
spec 3318 57 3330
spec 3310 1571 3331
spec 3303 20 3332
mp 770 3333 876
+ 761 761
= 3335 761
+ 777 777
= 3337 777
+ 1002 1737
= 3339 1737
imp 3338 3340
imp 927 3341
+ 798 798
= 3343 8
+ 1010 1745
= 3345 807
imp 3344 3346
imp 927 3347
all 3348
+ 819 819
= 3350 8
+ 1019 1754
= 3352 372
imp 3351 3353
imp 946 3354
all 3355
all 3356
+ 3237 113
= 3358 8
+ 54 3237
+ 3360 960
= 3361 372
imp 3359 3362
imp 946 3363
all 3364
all 3365
all 3366
spec 976 761 989
spec 3367 761 3368
spec 3357 57 3369
spec 3349 761 3370
spec 3342 113 3371
mp 927 3372 995
+ 1043 1043
= 3374 1043
imp 1213 3375
imp 1213 3376
= 3374 1221
imp 2148 3378
imp 1213 3379
all 3380
= 3374 372
imp 2148 3382
imp 1226 3383
all 3384
all 3385
+ 1043 841
= 3387 372
imp 2158 3388
imp 1226 3389
all 3390
all 3391
all 3392
spec 1248 1 1249
spec 3393 1 3394
spec 3386 1 3395
spec 3381 1 3396
spec 3377 128 3397
mp 1213 3398 1255
mp 1213 3399 1255
mp 3336 3373 3400
mp 3297 3334 3401
mp 3258 3295 3402
mp 3215 3256 3403
= 113 2378
+ 2378 0
= 541 3406
imp 1088 3407
imp 3405 3408
= 128 8
= 607 11
imp 1815 3411
imp 3410 3412
all 3413
= 237 8
+ 237 20
= 3416 11
imp 281 3417
imp 3415 3418
all 3419
all 3420
spec 351 20 662
spec 3421 113 3422
spec 3414 765 3423
spec 3409 1574 3424
mp 1078 3425 2427
mp 1806 3426 1962
subst 3200 3213 3050 3404 3427
mp 3199 3212 3428
subst 3047 3051 2952 3198 3429
mp 3024 3046 3430
mp 2177 3431 2333
subst 2951 2953 2764 3023 3432
mp 2928 2950 3433
mp 1260 3434 2374
subst 2749 2765 2593 2927 3435
mp 2748 2762 3436
subst 2589 2594 752 2747 3437
spec 353 676 662
subst 2586 2587 752 3438 3439
mp 2561 2585 3440
= 1 1969
= 1 1832
imp 2564 3443
spec 359 1 1835
spec 3444 1969 3445
= 1 1110
= 1 356
imp 2564 3448
spec 1844 1 1845
spec 3449 1110 3450
= 1 762
= 1 1841
imp 2564 3453
spec 1854 1 1855
spec 3454 762 3455
= 1 761
= 1 1851
imp 2564 3458
spec 1864 1 1865
spec 3459 761 3460
= 1 1
= 1 1861
imp 2564 3463
spec 1874 1 1875
spec 3464 1 3465
refl 1
law 3467
mp 3462 3466 3468
mp 3457 3461 3469
mp 3452 3456 3470
mp 3447 3451 3471
mp 3442 3446 3472
mp 2560 3441 3473
subst 743 2434 752 2559 3474
subst 743 752 734 2432 3475
mp 740 741 3476
intro 3477
mp 690 738 3478
+ 680 0
= 3480 666
imp 3481 95
all 3482
imp 3483 95
+ 698 0
= 3485 692
imp 3486 95
all 3487
imp 3488 95
+ 692 8
= 704 3490
imp 3491 95
all 3492
imp 3493 95
imp 659 3494
imp 3489 3495
+ 1095 0
= 3497 717
imp 3498 95
all 3499
imp 3500 95
+ 1097 0
+ 717 8
= 3502 3503
imp 3504 95
all 3505
imp 3506 95
imp 109 3507
imp 3501 3508
all 3509
+ 601 128
+ 617 3511
+ 3512 237
+ 3513 0
= 3514 113
imp 3515 95
all 3516
imp 3517 95
+ 3513 20
+ 3519 0
= 3520 136
imp 3521 95
all 3522
imp 3523 95
imp 109 3524
imp 3518 3525
all 3526
all 3527
spec 145 733 662
spec 3528 675 3529
spec 3510 20 3530
spec 3496 8 3531
+ 679 0
= 3533 665
imp 3534 95
all 3535
imp 3536 95
+ 697 0
= 3538 691
imp 3539 95
all 3540
imp 3541 95
+ 691 8
= 3485 3543
imp 3544 95
all 3545
imp 3546 95
imp 122 3547
imp 3542 3548
+ 1094 0
= 3550 716
imp 3551 95
all 3552
imp 3553 95
+ 1274 0
+ 716 8
= 3555 3556
imp 3557 95
all 3558
imp 3559 95
imp 109 3560
imp 3554 3561
all 3562
+ 3512 0
= 3564 113
imp 3565 95
all 3566
imp 3567 95
+ 3512 20
+ 3569 0
= 3570 136
imp 3571 95
all 3572
imp 3573 95
imp 109 3574
imp 3568 3575
all 3576
all 3577
spec 145 732 662
spec 3578 674 3579
spec 3563 8 3580
spec 3549 0 3581
+ 678 0
= 3583 541
imp 3584 95
all 3585
imp 3586 95
= 586 362
imp 3588 95
all 3589
imp 3590 95
+ 696 0
= 3592 8
imp 3593 95
all 3594
imp 3595 95
+ 362 8
= 3538 3597
imp 3598 95
all 3599
imp 3600 95
imp 3596 3601
imp 3591 3602
= 600 587
imp 3604 95
all 3605
imp 3606 95
+ 1554 0
+ 587 8
= 3608 3609
imp 3610 95
all 3611
imp 3612 95
imp 109 3613
imp 3607 3614
all 3615
= 618 113
imp 3617 95
all 3618
imp 3619 95
+ 617 20
+ 3621 0
= 3622 136
imp 3623 95
all 3624
imp 3625 95
imp 109 3626
imp 3620 3627
all 3628
all 3629
spec 145 258 662
spec 3630 128 3631
spec 3616 129 3632
spec 3603 546 3633
mp 647 3634 662
imp 1542 3596
spec 111 129 662
spec 3636 546 3637
mp 648 3638 662
mp 3587 3635 3639
mp 3537 3582 3640
imp 281 122
spec 111 8 662
spec 3642 0 3643
mp 105 3644 662
mp 109 3641 3645
mp 3484 3532 3646
mp 118 3647 662
mp 686 3479 3648
mp 673 677 3649
intro 3650
mp 655 664 3651
intro 3652
intro 3653
intro 3654
gen 3655
gen 3656
gen 3657
gen 3658
gen 3659
spec 654 237 3660
spec 643 113 3661
spec 631 20 3662
spec 616 8 3663
spec 598 0 3664
mp 585 3665 662
mp 547 3666 662
mp 105 3667 662
intro 3668
= 11 587
imp 3670 95
all 3671
imp 3672 95
+ 8 237
s 3674
+ 3675 0
+ 587 587
= 3676 3677
imp 3678 95
all 3679
imp 3680 95
imp 3673 3681
imp 591 3682
= 161 601
imp 3684 95
all 3685
imp 3686 95
= 11 601
imp 3688 95
all 3689
imp 3690 95
+ 8 20
s 3692
+ 3693 0
+ 601 601
= 3694 3695
imp 3696 95
all 3697
imp 3698 95
imp 3691 3699
imp 3687 3700
all 3701
+ 113 113
= 3694 3703
imp 3704 95
all 3705
imp 3706 95
imp 410 3707
imp 303 3708
all 3709
all 3710
+ 3703 0
= 3712 3692
imp 3713 95
all 3714
imp 3715 95
imp 3716 95
+ 128 128
+ 3718 0
= 3719 8
imp 3720 95
all 3721
imp 3722 95
imp 3723 95
= 10 3718
imp 3725 95
all 3726
imp 3727 95
imp 3724 3728
+ 20 20
spec 233 3730 662
spec 3729 16 3731
+ 3703 3692
s 3733
+ 3734 0
= 3735 3733
imp 3736 95
all 3737
imp 3738 95
+ 3730 16
spec 173 3740 662
+ 160 8
+ 3742 3703
+ 3743 0
= 3744 3733
imp 3745 95
all 3746
imp 3747 95
= 3735 3743
imp 3749 95
all 3750
imp 3751 95
+ 3718 546
s 3753
+ 3754 0
+ 258 20
+ 3756 3718
= 3755 3757
imp 3758 95
all 3759
imp 3760 95
+ 3757 0
= 3762 8
imp 3763 95
all 3764
imp 3765 95
= 3755 8
imp 3767 95
all 3768
imp 3769 95
imp 3766 3770
imp 3761 3771
+ 237 237
+ 3773 541
s 3774
+ 3775 0
= 3776 20
imp 3777 95
all 3778
imp 3779 95
= 3776 8
imp 3781 95
all 3782
imp 3783 95
imp 109 3784
imp 3780 3785
all 3786
+ 10 3730
s 3740
spec 126 3789 662
spec 3787 3788 3790
spec 3772 3740 3791
+ 3789 1
= 3793 3788
spec 3750 1 662
+ 3734 1
= 3796 0
s 57
* 3798 20
+ 3799 57
+ 744 3800
+ 61 3801
= 0 3743
= 3743 0
+ 355 57
+ 744 3805
+ 61 3806
+ 3799 1
+ 758 3808
+ 54 3809
+ 3807 3810
+ 3806 3809
= 3812 3801
+ 759 57
+ 745 3814
* 3798 113
+ 3816 1
+ 355 3817
+ 3815 3818
+ 3816 57
+ 745 3820
= 3819 3821
+ 61 3815
+ 54 3818
+ 3823 3824
+ 61 3821
= 3825 3826
imp 3822 3827
imp 770 3828
* 3798 128
+ 3830 1
+ 759 3831
+ 1286 3832
= 3833 8
+ 61 1286
+ 54 3832
+ 3835 3836
= 3837 807
imp 3834 3838
imp 770 3839
all 3840
* 3798 237
+ 3842 1
+ 760 3843
+ 1299 3844
= 3845 8
+ 61 1299
+ 54 3844
+ 3847 3848
= 3849 372
imp 3846 3850
imp 812 3851
all 3852
all 3853
+ 1315 113
= 3855 8
+ 61 1315
+ 3857 841
= 3858 372
imp 3856 3859
imp 812 3860
all 3861
all 3862
all 3863
spec 857 3806 870
spec 3864 3809 3865
spec 3854 57 3866
spec 3841 3801 3867
spec 3829 0 3868
mp 770 3869 876
+ 3805 3808
= 3871 3800
+ 3814 3817
= 3873 3820
+ 61 3814
+ 54 3817
+ 3875 3876
+ 61 3820
= 3877 3878
imp 3874 3879
imp 770 3880
+ 1285 3831
= 3882 8
+ 61 1285
+ 54 3831
+ 3884 3885
= 3886 807
imp 3883 3887
imp 770 3888
all 3889
+ 1298 3843
= 3891 8
+ 54 3843
+ 1464 3893
= 3894 372
imp 3892 3895
imp 812 3896
all 3897
all 3898
+ 1314 113
= 3900 8
+ 1472 841
= 3902 372
imp 3901 3903
imp 812 3904
all 3905
all 3906
all 3907
spec 857 3805 870
spec 3908 3808 3909
spec 3899 57 3910
spec 3890 3800 3911
spec 3881 8 3912
mp 770 3913 876
+ 1 3798
= 3915 3798
* 3798 0
+ 3917 1
+ 1505 3918
+ 3917 57
= 3919 3920
imp 770 3921
imp 3916 3922
+ 3917 8
= 3919 3924
imp 1048 3925
imp 3916 3926
all 3927
= 3915 20
= 3919 372
imp 1048 3930
imp 3929 3931
all 3932
all 3933
+ 3917 113
+ 1505 3935
= 3936 372
imp 1059 3937
imp 3929 3938
all 3939
all 3940
all 3941
+ 968 3935
= 3943 372
imp 366 3944
imp 3929 3945
all 3946
all 3947
all 3948
all 3949
spec 987 3798 988
spec 3950 57 3951
spec 3942 1 3952
spec 3934 3798 3953
spec 3928 57 3954
spec 3923 20 3955
spec 6 3798 662
mp 3916 3956 3957
mp 770 3958 876
mp 3872 3914 3959
mp 3813 3870 3960
= 3730 3810
= 10 3807
+ 744 3815
= 3742 3964
= 3703 0
+ 3964 0
= 3743 3967
imp 3966 3968
imp 3965 3969
= 3756 8
= 3718 0
= 3757 11
imp 3972 3973
imp 3971 3974
all 3975
+ 235 113
= 3977 8
+ 3977 20
= 3979 11
imp 281 3980
imp 3978 3981
all 3982
all 3983
spec 351 10 662
spec 3984 3730 3985
spec 3976 3807 3986
spec 3970 3810 3987
= 3742 0
+ 54 3806
+ 355 1
+ 758 3991
+ 61 3992
+ 3990 3993
+ 3806 3992
= 3995 3806
+ 759 1
+ 355 3997
+ 3815 3998
= 3999 3815
+ 54 3815
+ 61 3998
+ 4001 4002
= 4003 3823
imp 4000 4004
imp 927 4005
+ 1286 762
= 4007 8
+ 54 1286
+ 61 762
+ 4009 4010
= 4011 807
imp 4008 4012
imp 927 4013
all 4014
+ 1299 778
= 4016 8
+ 1419 931
= 4018 372
imp 4017 4019
imp 946 4020
all 4021
all 4022
+ 1427 960
= 4024 372
imp 3856 4025
imp 946 4026
all 4027
all 4028
all 4029
spec 976 3806 989
spec 4030 3992 4031
spec 4023 57 4032
spec 4015 3806 4033
spec 4006 0 4034
mp 927 4035 995
+ 3805 3991
= 4037 3805
+ 3814 3997
= 4039 3814
+ 54 3997
+ 3875 4041
= 4042 3875
imp 4040 4043
imp 770 4044
= 1732 8
+ 54 761
+ 3884 4047
= 4048 807
imp 4046 4049
imp 770 4050
all 4051
= 1734 8
+ 1464 1002
= 4054 372
imp 4053 4055
imp 812 4056
all 4057
all 4058
spec 3908 3991 3909
spec 4059 57 4060
spec 4052 3805 4061
spec 4045 8 4062
mp 770 4063 876
spec 1778 20 1798
mp 1213 4065 1255
mp 770 4066 876
mp 4038 4064 4067
mp 3996 4036 4068
= 0 3993
= 9 3990
+ 758 3815
= 160 4072
+ 4072 0
= 3742 4074
imp 105 4075
imp 4073 4076
= 258 8
= 3756 11
imp 281 4079
imp 4078 4080
all 4081
= 235 8
+ 235 20
= 4084 11
imp 281 4085
imp 4083 4086
all 4087
all 4088
spec 351 9 662
spec 4089 0 4090
spec 4082 3990 4091
spec 4077 3993 4092
= 160 0
+ 57 8
= 1820 0
+ 758 3805
+ 54 4097
+ 744 3991
+ 54 4099
+ 4098 4100
+ 4097 4099
= 4102 3806
+ 355 3814
+ 745 3997
+ 4104 4105
= 4106 3815
+ 54 4104
+ 54 4105
+ 4108 4109
= 4110 4001
imp 4107 4111
imp 1213 4112
= 1687 8
+ 54 1567
+ 54 1571
+ 4115 4116
= 4117 1221
imp 4114 4118
imp 1213 4119
all 4120
= 1689 8
= 1693 372
imp 4122 4123
imp 1226 4124
all 4125
all 4126
+ 1592 113
= 4128 8
+ 1699 841
= 4130 372
imp 4129 4131
imp 1226 4132
all 4133
all 4134
all 4135
spec 1248 4097 1249
spec 4136 4099 4137
spec 4127 1 4138
spec 4121 3806 4139
spec 4113 0 4140
mp 1213 4141 1255
+ 54 3814
+ 61 3997
+ 4143 4144
= 4145 3875
imp 4040 4146
imp 927 4147
+ 54 1285
+ 61 761
+ 4149 4150
= 4151 807
imp 4046 4152
imp 927 4153
all 4154
= 1738 372
imp 4053 4156
imp 946 4157
all 4158
all 4159
+ 1744 960
= 4161 372
imp 3901 4162
imp 946 4163
all 4164
all 4165
all 4166
spec 976 3805 989
spec 4167 3991 4168
spec 4160 57 4169
spec 4155 3805 4170
spec 4148 8 4171
mp 927 4172 995
mp 4038 4173 4067
mp 4103 4142 4174
= 8 4100
= 57 4098
+ 758 4104
= 57 4178
+ 4178 0
= 1820 4180
imp 281 4181
imp 4179 4182
= 1058 11
imp 1082 4184
imp 1814 4185
all 4186
spec 1825 8 1826
spec 4187 4098 4188
spec 4183 4100 4189
= 57 4097
spec 1834 4097 1836
= 57 3805
spec 1840 3805 1846
spec 1850 57 1856
mp 1868 4195 1879
mp 4193 4194 4196
mp 4191 4192 4197
mp 4177 4190 4198
+ 758 4105
= 0 4200
= 4200 0
+ 1 4099
+ 1 4105
= 4204 5
= 4105 0
+ 8 3991
+ 20 3997
= 4208 28
= 3997 0
= 3997 2
refl 3991
law 4212
subst 4211 355 1 1934 4213
subst 4210 1212 1 1911 4214
refl 4207
law 4216
subst 4209 3991 1 4215 4217
+ 0 3997
= 4105 4219
refl 4099
law 4221
subst 4220 744 8 2358 4222
subst 4206 4207 2348 4218 4223
subst 4206 2348 8 2350 4224
refl 4203
law 4226
subst 4205 4099 8 4225 4227
+ 0 4105
= 4200 4229
refl 4100
law 4231
subst 4230 54 1 1956 4232
subst 4202 4203 2342 4228 4233
subst 4202 2342 8 2343 4234
subst 4201 4100 8 4235 4232
mp 4176 4199 4236
subst 4096 4101 3990 4175 4237
spec 353 8 662
subst 4094 4095 3990 4238 4239
mp 4071 4093 4240
+ 744 3998
= 0 4242
= 4242 0
+ 0 3992
+ 8 3998
= 4246 11
= 3998 0
+ 1 3991
+ 1 3997
= 4250 5
refl 4249
law 4252
subst 4251 3991 1 4215 4253
= 3998 4219
refl 3992
law 4256
subst 4255 758 1 1945 4257
subst 4248 4249 1212 4254 4258
subst 4248 1212 1 1911 4259
refl 4245
law 4261
subst 4247 3992 1 4260 4262
+ 0 3998
= 4242 4264
refl 3993
law 4266
subst 4265 61 0 2327 4267
subst 4244 4245 2 4263 4268
subst 4244 2 0 2277 4269
subst 4243 3993 0 4270 4267
mp 4070 4241 4271
subst 3989 3994 3807 4069 4272
mp 3963 3988 4273
+ 745 1
+ 758 4275
+ 54 4276
+ 4277 4277
+ 4276 4276
= 4279 3809
+ 746 1
+ 355 4281
+ 4282 4282
= 4283 3818
+ 54 4282
+ 4285 4285
= 4286 3824
imp 4284 4287
imp 1213 4288
+ 1291 1291
= 4290 8
+ 54 1291
+ 4292 4292
= 4293 1221
imp 4291 4294
imp 1213 4295
all 4296
+ 1303 1303
= 4298 8
+ 1420 1420
= 4300 372
imp 4299 4301
imp 1226 4302
all 4303
all 4304
+ 1319 113
= 4306 8
+ 1428 841
= 4308 372
imp 4307 4309
imp 1226 4310
all 4311
all 4312
all 4313
spec 1248 4276 1249
spec 4314 4276 4315
spec 4305 1 4316
spec 4297 3809 4317
spec 4289 0 4318
mp 1213 4319 1255
+ 4275 4275
= 4321 3808
+ 4281 4281
= 4323 3817
+ 54 4281
+ 4325 4325
= 4326 3876
imp 4324 4327
imp 1213 4328
+ 1290 1290
= 4330 8
+ 54 1290
+ 4332 4332
= 4333 1221
imp 4331 4334
imp 1213 4335
all 4336
+ 1302 1302
= 4338 8
+ 1465 1465
= 4340 372
imp 4339 4341
imp 1226 4342
all 4343
all 4344
+ 1318 113
= 4346 8
+ 1473 841
= 4348 372
imp 4347 4349
imp 1226 4350
all 4351
all 4352
all 4353
spec 1248 4275 1249
spec 4354 4275 4355
spec 4345 1 4356
spec 4337 3808 4357
spec 4329 8 4358
mp 1213 4359 1255
+ 57 57
= 4361 3798
+ 1506 1506
= 4363 3918
imp 1213 4364
imp 4362 4365
= 4363 3924
imp 2148 4367
imp 4362 4368
all 4369
= 4361 20
= 4363 372
imp 2148 4372
imp 4371 4373
all 4374
all 4375
+ 1506 960
= 4377 372
imp 2158 4378
imp 4371 4379
all 4380
all 4381
all 4382
+ 849 960
= 4384 372
imp 366 4385
imp 4371 4386
all 4387
all 4388
all 4389
all 4390
spec 868 57 869
spec 4391 1 4392
spec 4383 1 4393
spec 4376 3798 4394
spec 4370 1 4395
spec 4366 20 4396
= 4361 0
s 769
= 4399 185
refl 4399
law 4401
subst 4400 769 57 876 4402
addS 57 1
law 4404
subst 4398 4399 3798 4403 4405
mp 4362 4397 4406
mp 1213 4407 1255
mp 4322 4360 4408
mp 4280 4320 4409
= 20 4277
+ 758 4282
= 113 4412
+ 4412 0
= 3703 4414
imp 1082 4415
imp 4413 4416
= 3718 11
imp 1088 4418
imp 3410 4419
all 4420
spec 3421 20 3422
spec 4421 4277 4422
spec 4417 4277 4423
= 0 4412
= 4412 0
+ 1 4276
+ 1 4282
= 4428 5
= 4282 0
+ 1 4275
+ 1 4281
= 4432 5
= 4281 0
= 4281 2
refl 4275
law 4436
subst 4435 745 20 2401 4437
subst 4434 2391 20 2393 4438
refl 4431
law 4440
subst 4433 4275 20 4439 4441
+ 0 4281
= 4282 4443
refl 4276
law 4445
subst 4444 758 1 1945 4446
subst 4430 4431 2381 4442 4447
subst 4430 2381 20 2382 4448
refl 4427
law 4450
subst 4429 4276 20 4449 4451
+ 0 4282
= 4412 4453
refl 4277
law 4455
subst 4454 54 1 1956 4456
subst 4426 4427 2381 4452 4457
subst 4426 2381 20 2382 4458
subst 4425 4277 20 4459 4456
mp 4411 4424 4460
mp 4411 4461 4460
subst 3966 4278 3810 4410 4462
mp 3962 4274 4463
subst 3804 3811 3802 3961 4464
refl 3788
law 4466
subst 3803 3788 3802 4465 4467
+ 54 3992
+ 3802 4469
+ 3801 3992
= 4471 3801
+ 3821 3998
= 4473 3821
+ 54 3998
+ 3826 4475
= 4476 3826
imp 4474 4477
imp 770 4478
+ 3830 57
+ 746 4480
+ 4481 762
= 4482 8
+ 61 4481
+ 54 762
+ 4484 4485
= 4486 807
imp 4483 4487
imp 770 4488
all 4489
+ 3842 57
+ 747 4491
+ 4492 778
= 4493 8
+ 61 4492
+ 4495 1214
= 4496 372
imp 4494 4497
imp 812 4498
all 4499
all 4500
* 3798 362
+ 4502 57
+ 771 4503
+ 4504 113
= 4505 8
+ 61 4504
+ 4507 841
= 4508 372
imp 4506 4509
imp 812 4510
all 4511
all 4512
all 4513
spec 857 3801 870
spec 4514 3992 4515
spec 4501 57 4516
spec 4490 3801 4517
spec 4479 0 4518
mp 770 4519 876
+ 3800 3991
= 4521 3800
+ 3820 3997
= 4523 3820
+ 3878 4041
= 4525 3878
imp 4524 4526
imp 770 4527
+ 4480 761
= 4529 8
+ 61 4480
+ 4531 4047
= 4532 807
imp 4530 4533
imp 770 4534
all 4535
+ 4491 777
= 4537 8
+ 61 4491
+ 4539 1002
= 4540 372
imp 4538 4541
imp 812 4542
all 4543
all 4544
+ 4503 113
= 4546 8
+ 61 4503
+ 4548 841
= 4549 372
imp 4547 4550
imp 812 4551
all 4552
all 4553
all 4554
spec 857 3800 870
spec 4555 3991 4556
spec 4545 57 4557
spec 4536 3800 4558
spec 4528 8 4559
mp 770 4560 876
+ 3798 1
= 4562 3798
+ 3920 1043
= 4564 3920
imp 770 4565
imp 4563 4566
= 4564 3924
imp 1048 4568
imp 4563 4569
all 4570
= 4562 20
= 4564 372
imp 1048 4573
imp 4572 4574
all 4575
all 4576
+ 3920 841
= 4578 372
imp 1059 4579
imp 4572 4580
all 4581
all 4582
all 4583
+ 3917 128
+ 4585 841
= 4586 372
imp 366 4587
imp 4572 4588
all 4589
all 4590
all 4591
all 4592
+ 3798 237
= 4594 20
+ 4585 370
= 4596 372
imp 366 4597
imp 4595 4598
all 4599
all 4600
all 4601
all 4602
all 4603
spec 381 3798 662
spec 4604 1 4605
spec 4593 57 4606
spec 4584 1 4607
spec 4577 3798 4608
spec 4571 57 4609
spec 4567 20 4610
spec 3 3798 662
mp 4563 4611 4612
mp 770 4613 876
mp 4522 4561 4614
mp 4472 4520 4615
= 1 4469
= 3789 3802
+ 744 3821
= 3734 4619
+ 4619 0
= 3796 4621
imp 2564 4622
imp 4620 4623
= 3754 8
+ 3754 1
= 4626 11
imp 2564 4627
imp 4625 4628
all 4629
= 3775 8
+ 3775 20
= 4632 11
imp 281 4633
imp 4631 4634
all 4635
all 4636
spec 351 3789 662
spec 4637 1 4638
spec 4630 3802 4639
spec 4624 4469 4640
= 3734 0
+ 57 3740
+ 57 3733
= 4644 0
+ 744 3808
+ 61 4646
+ 4098 4647
+ 4097 4646
= 4649 3801
+ 745 3817
+ 4104 4651
= 4652 3821
+ 61 4651
+ 4108 4654
= 4655 3826
imp 4653 4656
imp 927 4657
+ 746 3831
+ 1567 4659
= 4660 8
+ 61 4659
+ 4115 4662
= 4663 807
imp 4661 4664
imp 927 4665
all 4666
+ 747 3843
+ 1578 4668
= 4669 8
+ 61 4668
+ 1691 4671
= 4672 372
imp 4670 4673
imp 946 4674
all 4675
all 4676
+ 1699 960
= 4678 372
imp 4129 4679
imp 946 4680
all 4681
all 4682
all 4683
spec 976 4097 989
spec 4684 4646 4685
spec 4677 57 4686
spec 4667 3801 4687
spec 4658 0 4688
mp 927 4689 995
+ 61 3817
+ 4143 4691
= 4692 3878
imp 3874 4693
imp 927 4694
+ 61 3831
+ 4149 4696
= 4697 807
imp 3883 4698
imp 927 4699
all 4700
+ 61 3843
+ 1736 4702
= 4703 372
imp 3892 4704
imp 946 4705
all 4706
all 4707
spec 4167 3808 4168
spec 4708 57 4709
spec 4701 3800 4710
spec 4695 8 4711
mp 927 4712 995
mp 3872 4713 3959
mp 4650 4690 4714
= 3740 4647
= 3733 0
= 4644 4180
imp 4717 4718
imp 4179 4719
= 3753 0
+ 57 3753
= 4722 11
imp 4721 4723
imp 1814 4724
all 4725
spec 1825 3740 1826
spec 4726 4098 4727
spec 4720 4647 4728
mp 4177 4729 4198
+ 61 4099
+ 3810 4731
+ 3809 4099
= 4733 4646
+ 3818 4105
= 4735 4651
+ 61 4105
+ 3824 4737
= 4738 4654
imp 4736 4739
imp 927 4740
+ 3832 1571
= 4742 8
+ 61 1571
+ 3836 4744
= 4745 807
imp 4743 4746
imp 927 4747
all 4748
+ 3844 1581
= 4750 8
+ 3848 3132
= 4752 372
imp 4751 4753
imp 946 4754
all 4755
all 4756
+ 4502 1
+ 776 4758
+ 4759 113
= 4760 8
+ 54 4759
+ 4762 960
= 4763 372
imp 4761 4764
imp 946 4765
all 4766
all 4767
all 4768
spec 976 3809 989
spec 4769 4099 4770
spec 4757 57 4771
spec 4749 4646 4772
spec 4741 0 4773
mp 927 4774 995
+ 3808 3991
= 4776 3808
+ 3817 3997
= 4778 3817
+ 3876 4144
= 4780 4691
imp 4779 4781
imp 927 4782
+ 3831 761
= 4784 8
+ 3885 4150
= 4786 807
imp 4785 4787
imp 927 4788
all 4789
+ 3843 777
= 4791 8
+ 3893 1737
= 4793 372
imp 4792 4794
imp 946 4795
all 4796
all 4797
+ 4758 113
= 4799 8
+ 54 4758
+ 4801 960
= 4802 372
imp 4800 4803
imp 946 4804
all 4805
all 4806
all 4807
spec 976 3808 989
spec 4808 3991 4809
spec 4798 57 4810
spec 4790 3808 4811
spec 4783 8 4812
mp 927 4813 995
+ 3918 1043
= 4815 3918
imp 1213 4816
imp 4563 4817
= 4815 3924
imp 2148 4819
imp 4563 4820
all 4821
= 4815 372
imp 2148 4823
imp 4572 4824
all 4825
all 4826
+ 3918 841
= 4828 372
imp 2158 4829
imp 4572 4830
all 4831
all 4832
all 4833
spec 4593 1 4606
spec 4834 1 4835
spec 4827 3798 4836
spec 4822 1 4837
spec 4818 20 4838
mp 4563 4839 4612
mp 1213 4840 1255
mp 4777 4814 4841
mp 4734 4775 4842
= 16 4731
+ 758 3818
= 3703 4845
= 3692 0
+ 4845 0
= 3733 4848
imp 4847 4849
imp 4846 4850
= 3718 8
= 546 0
= 3753 11
imp 4853 4854
imp 4852 4855
all 4856
= 3773 8
+ 3773 20
= 4859 11
imp 281 4860
imp 4858 4861
all 4862
all 4863
spec 351 3730 662
spec 4864 16 4865
spec 4857 3810 4866
spec 4851 4731 4867
mp 3962 4868 4463
+ 3993 4100
+ 3992 4099
= 4871 4099
+ 3998 4105
= 4873 4105
+ 4002 4109
= 4875 4737
imp 4874 4876
imp 770 4877
= 3296 8
+ 4010 4116
= 4880 807
imp 4879 4881
imp 770 4882
all 4883
= 3298 8
= 3300 372
imp 4885 4886
imp 812 4887
all 4888
all 4889
+ 799 113
= 4891 8
+ 940 841
= 4893 372
imp 4892 4894
imp 812 4895
all 4896
all 4897
all 4898
spec 857 3992 870
spec 4899 4099 4900
spec 4890 57 4901
spec 4884 4099 4902
spec 4878 0 4903
mp 770 4904 876
+ 3991 3991
= 4906 3991
+ 3997 3997
= 4908 3997
+ 4041 4144
= 4910 4144
imp 4909 4911
imp 927 4912
= 3335 8
+ 4047 4150
= 4915 807
imp 4914 4916
imp 927 4917
all 4918
= 3337 8
= 3339 372
imp 4920 4921
imp 946 4922
all 4923
all 4924
+ 798 113
= 4926 8
+ 1010 960
= 4928 372
imp 4927 4929
imp 946 4930
all 4931
all 4932
all 4933
spec 976 3991 989
spec 4934 3991 4935
spec 4925 57 4936
spec 4919 3991 4937
spec 4913 8 4938
mp 927 4939 995
spec 3377 20 3397
mp 1213 4941 1255
mp 1213 4942 1255
mp 4907 4940 4943
mp 4872 4905 4944
= 8 4242
+ 4242 0
= 3692 4947
imp 281 4948
imp 4946 4949
= 546 11
imp 1082 4951
imp 40 4952
all 4953
spec 351 0 662
spec 350 8 4955
spec 4954 3993 4956
spec 4950 4100 4957
mp 4070 4958 4271
mp 4176 4959 4236
subst 4847 4870 4731 4945 4960
mp 4844 4869 4961
subst 4717 4732 4647 4843 4962
mp 4716 4730 4963
subst 4645 4648 3802 4715 4964
spec 353 3740 662
subst 4642 4643 3802 4965 4966
mp 4618 4641 4967
= 1 3992
spec 3444 3992 3445
= 1 3991
spec 3449 3991 3450
spec 3454 1 3455
mp 3462 4973 3468
mp 4971 4972 4974
mp 4969 4970 4975
mp 4617 4968 4976
subst 3797 4470 3802 4616 4977
subst 3797 3802 3788 4468 4978
mp 3794 3795 4979
intro 4980
mp 3752 3792 4981
+ 3742 0
= 4983 3703
imp 4984 95
all 4985
imp 4986 95
+ 3756 0
= 4988 3718
imp 4989 95
all 4990
imp 4991 95
+ 3718 8
= 3762 4993
imp 4994 95
all 4995
imp 4996 95
imp 3723 4997
imp 4992 4998
+ 3977 0
= 5000 3773
imp 5001 95
all 5002
imp 5003 95
+ 3979 0
+ 3773 8
= 5005 5006
imp 5007 95
all 5008
imp 5009 95
imp 109 5010
imp 5004 5011
all 5012
+ 238 128
+ 5014 0
= 5015 113
imp 5016 95
all 5017
imp 5018 95
+ 5014 20
+ 5020 0
= 5021 136
imp 5022 95
all 5023
imp 5024 95
imp 109 5025
imp 5019 5026
all 5027
all 5028
spec 145 10 662
spec 5029 3730 5030
spec 5013 3730 5031
spec 4999 16 5032
+ 128 8
= 4988 5034
imp 5035 95
all 5036
imp 5037 95
imp 109 5038
imp 595 5039
+ 4084 0
= 5041 678
imp 5042 95
all 5043
imp 5044 95
imp 109 5045
imp 647 5046
all 5047
= 586 113
imp 5049 95
all 5050
imp 5051 95
+ 238 20
+ 5053 0
= 5054 136
imp 5055 95
all 5056
imp 5057 95
imp 109 5058
imp 5052 5059
all 5060
all 5061
spec 145 9 662
spec 5062 20 5063
spec 5048 0 5064
spec 5040 20 5065
mp 303 5066 662
mp 410 5067 662
mp 4987 5033 5068
mp 3716 5069 662
mp 3748 4982 5070
mp 3739 3741 5071
intro 5072
mp 3717 3732 5073
intro 5074
intro 5075
gen 5076
gen 5077
gen 5078
spec 3711 237 5079
spec 3702 113 5080
spec 3683 20 5081
mp 585 5082 662
mp 567 5083 662
mp 561 662 5084
mp 105 3669 5085
intro 5086
imp 608 95
all 5088
imp 5089 95
imp 542 5090
= 606 3674
imp 626 95
all 5093
imp 5094 95
imp 5092 5095
all 5096
= 624 3692
imp 638 95
all 5099
imp 5100 95
imp 5098 5101
all 5102
all 5103
= 114 3692
imp 648 95
all 5106
imp 5107 95
imp 5105 5108
all 5109
all 5110
all 5111
s 546
+ 5113 0
= 5114 128
imp 5115 95
all 5116
imp 5117 95
imp 5118 95
= 556 8
imp 5120 95
all 5121
imp 5122 95
imp 5123 95
imp 5124 575
spec 343 3692 662
spec 5125 113 5126
+ 546 128
s 5128
+ 5129 0
= 5130 5128
imp 5131 95
all 5132
imp 5133 95
+ 3692 113
spec 173 5135 662
+ 5034 5113
+ 5137 0
= 5138 5128
imp 5139 95
all 5140
imp 5141 95
= 5130 5137
imp 5143 95
all 5144
imp 5145 95
+ 541 237
s 5147
+ 5148 0
+ 3416 555
= 5149 5150
imp 5151 95
all 5152
imp 5153 95
+ 5150 0
= 5155 8
imp 5156 95
all 5157
imp 5158 95
= 5149 8
imp 5160 95
all 5161
imp 5162 95
imp 5159 5163
imp 5154 5164
+ 607 362
s 5166
+ 5167 0
= 5168 20
imp 5169 95
all 5170
imp 5171 95
= 5168 8
imp 5173 95
all 5174
imp 5175 95
imp 109 5176
imp 5172 5177
all 5178
+ 114 3693
s 5135
spec 126 5181 662
spec 5179 5180 5182
spec 5165 5135 5183
+ 5181 0
= 5185 5180
spec 5144 0 662
+ 5129 8
= 5188 0
+ 746 57
+ 745 5190
+ 744 5191
+ 61 5192
= 0 5137
= 5137 0
+ 61 4412
+ 54 3964
+ 5196 5197
+ 4412 3964
= 5199 5192
+ 745 1286
+ 1292 5201
= 5202 750
+ 61 1292
+ 54 5201
+ 5204 5205
+ 61 750
= 5206 5207
imp 5203 5208
imp 770 5209
+ 746 1299
+ 1304 5211
= 5212 8
+ 61 1304
+ 54 5211
+ 5214 5215
= 5216 807
imp 5213 5217
imp 770 5218
all 5219
+ 747 1315
+ 1320 5221
= 5222 8
+ 61 1320
+ 54 5221
+ 5224 5225
= 5226 372
imp 5223 5227
imp 812 5228
all 5229
all 5230
+ 1337 113
= 5232 8
+ 61 1337
+ 5234 841
= 5235 372
imp 5233 5236
imp 812 5237
all 5238
all 5239
all 5240
spec 857 4412 870
spec 5241 3964 5242
spec 5231 57 5243
spec 5220 5192 5244
spec 5210 0 5245
mp 770 5246 876
+ 4282 3815
= 5248 5191
+ 1291 1286
= 5250 749
+ 4292 3835
+ 61 749
= 5252 5253
imp 5251 5254
imp 927 5255
+ 1303 1299
= 5257 8
+ 1420 3847
= 5259 807
imp 5258 5260
imp 927 5261
all 5262
+ 1319 1315
= 5264 8
+ 1428 3857
= 5266 372
imp 5265 5267
imp 946 5268
all 5269
all 5270
+ 1336 113
= 5272 8
+ 1437 960
= 5274 372
imp 5273 5275
imp 946 5276
all 5277
all 5278
all 5279
spec 976 4282 989
spec 5280 3815 5281
spec 5271 57 5282
spec 5263 5191 5283
spec 5256 8 5284
mp 927 5285 995
+ 4281 3814
= 5287 5190
+ 1290 1285
= 5289 748
+ 4332 3884
+ 61 748
= 5291 5292
imp 5290 5293
imp 927 5294
+ 1302 1298
= 5296 8
+ 1465 1464
= 5298 807
imp 5297 5299
imp 927 5300
all 5301
+ 1318 1314
= 5303 8
+ 1473 1472
= 5305 372
imp 5304 5306
imp 946 5307
all 5308
all 5309
+ 1335 113
= 5311 8
+ 1482 960
= 5313 372
imp 5312 5314
imp 946 5315
all 5316
all 5317
all 5318
spec 976 4281 989
spec 5319 3814 5320
spec 5310 57 5321
spec 5302 5190 5322
spec 5295 20 5323
mp 927 5324 995
+ 1506 1505
= 5326 1042
imp 927 5327
imp 770 5328
= 926 8
= 5326 807
imp 5330 5331
imp 770 5332
all 5333
= 5326 372
imp 5330 5335
imp 812 5336
all 5337
all 5338
spec 2165 57 2166
spec 5339 57 5340
spec 5334 57 5341
spec 5329 113 5342
mp 770 5343 876
mp 927 5344 995
mp 5288 5325 5345
mp 5249 5286 5346
mp 5200 5247 5347
= 3693 5197
= 114 5196
+ 744 1292
= 5034 5351
= 5113 0
+ 5351 0
= 5137 5354
imp 5353 5355
imp 5352 5356
= 3416 8
= 555 0
= 5150 11
imp 5359 5360
imp 5358 5361
all 5362
+ 362 113
= 5364 8
+ 5364 20
= 5366 11
imp 281 5367
imp 5365 5368
all 5369
all 5370
spec 351 114 662
spec 5371 3693 5372
spec 5363 5196 5373
spec 5357 5197 5374
= 5034 0
+ 54 4412
+ 758 3998
+ 61 5378
+ 5377 5379
+ 4412 5378
= 5381 4412
+ 54 1292
+ 61 1110
+ 5383 5384
= 5385 5204
imp 2025 5386
imp 927 5387
= 2026 8
+ 1375 1174
= 5390 807
imp 5389 5391
imp 927 5392
all 5393
+ 1383 1182
= 5395 372
imp 2034 5396
imp 946 5397
all 5398
all 5399
+ 1392 960
= 5401 372
imp 5233 5402
imp 946 5403
all 5404
all 5405
all 5406
spec 976 4412 989
spec 5407 5378 5408
spec 5400 57 5409
spec 5394 4412 5410
spec 5388 0 5411
mp 927 5412 995
+ 4282 3998
= 5414 4282
+ 4292 4485
= 5416 4292
imp 2067 5417
imp 1213 5418
= 2068 8
= 2070 1221
imp 5420 5421
imp 1213 5422
all 5423
= 2076 372
imp 2075 5425
imp 1226 5426
all 5427
all 5428
+ 1437 841
= 5430 372
imp 5273 5431
imp 1226 5432
all 5433
all 5434
all 5435
spec 1248 4282 1249
spec 5436 3998 5437
spec 5429 1 5438
spec 5424 4282 5439
spec 5419 8 5440
mp 1213 5441 1255
+ 4281 3997
= 5443 4281
+ 4332 4047
= 5445 4332
imp 2106 5446
imp 1213 5447
= 2107 8
= 2109 1221
imp 5449 5450
imp 1213 5451
all 5452
= 2115 372
imp 2114 5454
imp 1226 5455
all 5456
all 5457
+ 1482 841
= 5459 372
imp 5312 5460
imp 1226 5461
all 5462
all 5463
all 5464
spec 1248 4281 1249
spec 5465 3997 5466
spec 5458 1 5467
spec 5453 4281 5468
spec 5448 20 5469
mp 1213 5470 1255
spec 2147 113 2169
mp 770 5472 876
mp 1213 5473 1255
mp 5444 5471 5474
mp 5415 5442 5475
mp 5382 5413 5476
= 0 5379
= 113 5377
= 128 1293
+ 1293 0
= 5034 5481
imp 105 5482
imp 5480 5483
all 2189
spec 351 113 662
spec 5485 0 5486
spec 3420 5377 5487
spec 5484 5379 5488
= 0 1293
= 1293 0
+ 1 4412
= 2209 5
= 1292 0
= 2213 5
= 1291 0
= 2217 5
= 1290 0
= 1290 2
refl 4281
law 5500
subst 5499 746 113 1923 5501
subst 5498 1903 113 1905 5502
refl 4432
law 5504
subst 5497 4281 113 5503 5505
+ 0 1290
= 1291 5507
refl 4282
law 5509
subst 5508 355 1 1934 5510
subst 5496 4432 1889 5506 5511
subst 5496 1889 113 1890 5512
refl 4428
law 5514
subst 5495 4282 113 5513 5515
+ 0 1291
= 1292 5517
refl 4412
law 5519
subst 5518 758 1 1945 5520
subst 5494 4428 1889 5516 5521
subst 5494 1889 113 1890 5522
refl 5492
law 5524
subst 5493 4412 113 5523 5525
+ 0 1292
= 1293 5527
refl 5377
law 5529
subst 5528 54 1 1956 5530
subst 5491 5492 1889 5526 5531
subst 5491 1889 113 1890 5532
subst 5490 5377 113 5533 5530
mp 5479 5489 5534
= 0 1111
= 1111 0
+ 0 5378
= 2351 11
= 1110 0
+ 1 3998
= 2286 5
= 762 0
= 2290 5
= 761 0
= 761 2
refl 3997
law 5547
subst 5546 759 1 2235 5548
subst 5545 1212 1 1911 5549
refl 4250
law 5551
subst 5544 3997 1 5550 5552
+ 0 761
= 762 5554
refl 3998
law 5556
subst 5555 355 1 1934 5557
subst 5543 4250 1212 5553 5558
subst 5543 1212 1 1911 5559
refl 5541
law 5561
subst 5542 3998 1 5560 5562
+ 0 762
= 1110 5564
refl 5378
law 5566
subst 5565 758 1 1945 5567
subst 5540 5541 1212 5563 5568
subst 5540 1212 1 1911 5569
refl 5538
law 5571
subst 5539 5378 1 5570 5572
+ 0 1110
= 1111 5574
refl 5379
law 5576
subst 5575 61 0 2327 5577
subst 5537 5538 2 5573 5578
subst 5537 2 0 2277 5579
subst 5536 5379 0 5580 5577
mp 5478 5535 5581
subst 5376 5380 5196 5477 5582
mp 5350 5375 5583
+ 57 3692
+ 57 546
= 5586 0
+ 54 4178
+ 744 4105
+ 54 5589
+ 5588 5590
+ 4178 5589
= 5592 3964
+ 1568 3048
= 5594 5201
+ 54 1568
+ 54 3048
+ 5596 5597
= 5598 5205
imp 5595 5599
imp 1213 5600
+ 1579 3054
= 5602 8
+ 1646 3101
= 5604 1221
imp 5603 5605
imp 1213 5606
all 5607
+ 1593 3063
= 5609 8
+ 1654 3108
= 5611 372
imp 5610 5612
imp 1226 5613
all 5614
all 5615
+ 1608 113
= 5617 8
+ 1663 841
= 5619 372
imp 5618 5620
imp 1226 5621
all 5622
all 5623
all 5624
spec 1248 4178 1249
spec 5625 5589 5626
spec 5616 1 5627
spec 5608 3964 5628
spec 5601 0 5629
mp 1213 5630 1255
+ 4115 4744
= 5632 3835
imp 1688 5633
imp 927 5634
+ 1691 3132
= 5636 807
imp 4122 5637
imp 927 5638
all 5639
+ 1699 3139
= 5641 372
imp 1698 5642
imp 946 5643
all 5644
all 5645
+ 1607 113
= 5647 8
+ 1708 960
= 5649 372
imp 5648 5650
imp 946 5651
all 5652
all 5653
all 5654
spec 976 4104 989
spec 5655 4105 5656
spec 5646 57 5657
spec 5640 3815 5658
spec 5635 8 5659
mp 927 5660 995
= 4151 3884
imp 1733 5662
imp 927 5663
= 1738 807
imp 4053 5665
imp 927 5666
all 5667
= 1746 372
imp 1743 5669
imp 946 5670
all 5671
all 5672
+ 1331 113
= 5674 8
+ 1753 960
= 5676 372
imp 5675 5677
imp 946 5678
all 5679
all 5680
all 5681
spec 976 3814 989
spec 5682 3997 5683
spec 5673 57 5684
spec 5668 3814 5685
spec 5664 20 5686
mp 927 5687 995
spec 1778 113 1798
mp 1213 5689 1255
mp 770 5690 876
mp 4040 5688 5691
mp 4107 5661 5692
mp 5593 5631 5693
= 3692 5590
= 57 5588
+ 1569 0
= 5586 5697
imp 4853 5698
imp 1830 5699
+ 57 541
= 5701 11
imp 3200 5702
imp 1814 5703
all 5704
spec 1825 3692 1826
spec 5705 5588 5706
spec 5700 5590 5707
spec 1834 4178 1836
= 57 4104
spec 1840 4104 1846
= 57 3814
spec 1850 3814 1856
spec 1860 57 1866
mp 1868 5714 1879
mp 5712 5713 5715
mp 5710 5711 5716
mp 4179 5709 5717
mp 5696 5708 5718
+ 54 4242
+ 54 4200
+ 5720 5721
+ 4242 4200
= 5723 5589
+ 54 763
+ 54 1572
+ 5725 5726
= 5727 5597
imp 3258 5728
imp 1213 5729
= 3259 8
= 3261 1221
imp 5731 5732
imp 1213 5733
all 5734
= 3267 372
imp 3266 5736
imp 1226 5737
all 5738
all 5739
+ 821 113
= 5741 8
+ 901 841
= 5743 372
imp 5742 5744
imp 1226 5745
all 5746
all 5747
all 5748
spec 1248 4242 1249
spec 5749 4200 5750
spec 5740 1 5751
spec 5735 5589 5752
spec 5730 0 5753
mp 1213 5754 1255
= 4880 4744
imp 3297 5756
imp 770 5757
= 3300 807
imp 4885 5759
imp 770 5760
all 5761
= 3306 372
imp 3305 5763
imp 812 5764
all 5765
all 5766
+ 820 113
= 5768 8
+ 950 841
= 5770 372
imp 5769 5771
imp 812 5772
all 5773
all 5774
all 5775
spec 857 3998 870
spec 5776 4105 5777
spec 5767 57 5778
spec 5762 4105 5779
spec 5758 8 5780
mp 770 5781 876
= 4915 4150
imp 3336 5783
imp 927 5784
= 3339 807
imp 4920 5786
imp 927 5787
all 5788
= 3345 372
imp 3344 5790
imp 946 5791
all 5792
all 5793
+ 819 113
= 5795 8
+ 1019 960
= 5797 372
imp 5796 5798
imp 946 5799
all 5800
all 5801
all 5802
spec 976 3997 989
spec 5803 3997 5804
spec 5794 57 5805
spec 5789 3997 5806
spec 5785 20 5807
mp 927 5808 995
spec 3377 113 3397
mp 1213 5810 1255
mp 1213 5811 1255
mp 4909 5809 5812
mp 4874 5782 5813
mp 5724 5755 5814
= 20 5721
= 8 5720
= 20 764
+ 764 0
= 546 5819
imp 1082 5820
imp 5818 5821
= 541 11
imp 1088 5823
imp 280 5824
all 5825
= 134 11
imp 281 5827
imp 3410 5828
all 5829
all 5830
spec 351 8 662
spec 5831 20 5832
spec 5826 5720 5833
spec 5822 5721 5834
= 0 764
= 764 0
+ 1 4242
= 2387 5
= 763 0
= 2394 28
refl 4246
law 5842
subst 5841 3998 1 5560 5843
= 763 5564
refl 4242
law 5846
subst 5845 744 8 2358 5847
subst 5840 4246 2348 5844 5848
subst 5840 2348 8 2350 5849
refl 5838
law 5851
subst 5839 4242 8 5850 5852
+ 0 763
= 764 5854
refl 5720
law 5856
subst 5855 54 1 1956 5857
subst 5837 5838 2342 5853 5858
subst 5837 2342 8 2343 5859
subst 5836 5720 8 5860 5857
mp 5817 5835 5861
= 0 1573
= 1573 0
+ 1 4200
= 1895 5
= 1572 0
= 1899 5
= 1571 0
= 1906 114
refl 4208
law 5871
subst 5870 3997 1 5550 5872
= 1571 5554
refl 4105
law 5875
subst 5874 745 20 2401 5876
subst 5869 4208 2391 5873 5877
subst 5869 2391 20 2393 5878
refl 4204
law 5880
subst 5868 4105 20 5879 5881
+ 0 1571
= 1572 5883
refl 4200
law 5885
subst 5884 758 1 1945 5886
subst 5867 4204 2381 5882 5887
subst 5867 2381 20 2382 5888
refl 5865
law 5890
subst 5866 4200 20 5889 5891
+ 0 1572
= 1573 5893
refl 5721
law 5895
subst 5894 54 1 1956 5896
subst 5864 5865 2381 5892 5897
subst 5864 2381 20 2382 5898
subst 5863 5721 20 5899 5896
mp 5816 5862 5900
subst 4853 5722 5590 5815 5901
mp 5695 5719 5902
subst 5587 5591 5197 5694 5903
spec 353 3692 662
subst 5353 5585 5197 5904 5905
mp 5349 5584 5906
subst 5195 5198 5193 5348 5907
refl 5180
law 5909
subst 5194 5180 5193 5908 5910
+ 54 5192
+ 5912 5379
+ 5192 5378
= 5914 5192
+ 54 750
+ 5916 5384
= 5917 5207
imp 2486 5918
imp 927 5919
= 2487 8
+ 54 782
+ 5922 1174
= 5923 807
imp 5921 5924
imp 927 5925
all 5926
+ 54 2444
+ 5928 1182
= 5929 372
imp 2494 5930
imp 946 5931
all 5932
all 5933
+ 2455 113
= 5935 8
+ 54 2455
+ 5937 960
= 5938 372
imp 5936 5939
imp 946 5940
all 5941
all 5942
all 5943
spec 976 5192 989
spec 5944 5378 5945
spec 5934 57 5946
spec 5927 5192 5947
spec 5920 0 5948
mp 927 5949 995
+ 5191 3998
= 5951 5191
+ 5253 4485
= 5953 5253
imp 925 5954
imp 770 5955
= 928 8
= 2526 807
imp 5957 5958
imp 770 5959
all 5960
= 2531 372
imp 938 5962
imp 812 5963
all 5964
all 5965
+ 815 113
= 5967 8
+ 2536 841
= 5969 372
imp 5968 5970
imp 812 5971
all 5972
all 5973
all 5974
spec 857 5191 870
spec 5975 3998 5976
spec 5966 57 5977
spec 5961 5191 5978
spec 5956 8 5979
mp 770 5980 876
+ 5190 3997
= 5982 5190
+ 5292 4047
= 5984 5292
imp 998 5985
imp 770 5986
= 999 8
= 1003 807
imp 5988 5989
imp 770 5990
all 5991
= 1011 372
imp 1008 5993
imp 812 5994
all 5995
all 5996
+ 814 113
= 5998 8
+ 1018 841
= 6000 372
imp 5999 6001
imp 812 6002
all 6003
all 6004
all 6005
spec 857 5190 870
spec 6006 3997 6007
spec 5997 57 6008
spec 5992 5190 6009
spec 5987 20 6010
mp 770 6011 876
spec 1047 113 1070
mp 770 6013 876
mp 770 6014 876
mp 5983 6012 6015
mp 5952 5981 6016
mp 5915 5950 6017
= 5181 5912
+ 758 750
= 5129 6020
+ 6020 0
= 5188 6022
imp 105 6023
imp 6021 6024
= 5148 8
+ 5148 20
= 6027 11
imp 281 6028
imp 6026 6029
all 6030
= 5167 8
+ 5167 20
= 6033 11
imp 281 6034
imp 6032 6035
all 6036
all 6037
spec 351 5181 662
spec 6038 0 6039
spec 6031 5912 6040
spec 6025 5379 6041
= 5129 0
+ 57 5135
+ 57 5128
= 6045 0
+ 745 4281
+ 744 6047
+ 54 6048
+ 5588 6049
+ 4178 6048
= 6051 5192
+ 54 2591
+ 5596 6053
= 6054 5916
imp 2644 6055
imp 1213 6056
= 2645 8
+ 1646 2818
= 6059 1221
imp 6058 6060
imp 1213 6061
all 6062
+ 1654 2825
= 6064 372
imp 2653 6065
imp 1226 6066
all 6067
all 6068
spec 5625 6048 5626
spec 6069 1 6070
spec 6063 5192 6071
spec 6057 0 6072
mp 1213 6073 1255
+ 4104 6047
= 6075 5191
+ 61 2590
+ 4115 6077
= 6078 5253
imp 2683 6079
imp 927 6080
= 2684 8
= 2687 807
imp 6082 6083
imp 927 6084
all 6085
= 2694 372
imp 2692 6087
imp 946 6088
all 6089
all 6090
spec 5655 6047 5656
spec 6091 57 6092
spec 6086 5191 6093
spec 6081 8 6094
mp 927 6095 995
+ 3814 4281
= 6097 5190
+ 61 1290
+ 4149 6099
= 6100 5292
imp 1461 6101
imp 927 6102
= 1462 8
= 2722 807
imp 6104 6105
imp 927 6106
all 6107
= 2727 372
imp 1471 6109
imp 946 6110
all 6111
all 6112
spec 5682 4281 5683
spec 6113 57 6114
spec 6108 5190 6115
spec 6103 20 6116
mp 927 6117 995
spec 1510 113 1530
mp 927 6119 995
mp 770 6120 876
mp 6098 6118 6121
mp 6076 6096 6122
mp 6052 6074 6123
= 5135 6049
= 5128 0
= 6045 5697
imp 6126 6127
imp 1830 6128
= 5147 0
+ 57 5147
= 6131 11
imp 6130 6132
imp 1814 6133
all 6134
spec 1825 5135 1826
spec 6135 5588 6136
spec 6129 6049 6137
mp 5696 6138 5718
+ 5590 5377
+ 5589 4412
= 6141 6048
+ 3048 1292
= 6143 2591
+ 5597 5383
= 6145 6053
imp 6144 6146
imp 1213 6147
+ 3054 1304
= 6149 8
+ 3101 1375
= 6151 1221
imp 6150 6152
imp 1213 6153
all 6154
+ 3063 1320
= 6156 8
+ 3108 1383
= 6158 372
imp 6157 6159
imp 1226 6160
all 6161
all 6162
+ 3073 113
= 6164 8
+ 3116 841
= 6166 372
imp 6165 6167
imp 1226 6168
all 6169
all 6170
all 6171
spec 1248 5589 1249
spec 6172 4412 6173
spec 6163 1 6174
spec 6155 6048 6175
spec 6148 0 6176
mp 1213 6177 1255
+ 4105 4282
= 6179 6047
+ 1571 1291
= 6181 2590
+ 4744 4292
= 6183 6077
imp 6182 6184
imp 770 6185
+ 1581 1303
= 6187 8
+ 3132 1420
= 6189 807
imp 6188 6190
imp 770 6191
all 6192
+ 1595 1319
= 6194 8
+ 3139 1428
= 6196 372
imp 6195 6197
imp 812 6198
all 6199
all 6200
+ 1610 113
= 6202 8
+ 3147 841
= 6204 372
imp 6203 6205
imp 812 6206
all 6207
all 6208
all 6209
spec 857 4105 870
spec 6210 4282 6211
spec 6201 57 6212
spec 6193 6047 6213
spec 6186 8 6214
mp 770 6215 876
+ 3997 4281
= 6217 4281
+ 761 1290
= 6219 1290
+ 4150 4332
= 6221 6099
imp 6220 6222
imp 770 6223
+ 777 1302
= 6225 8
+ 1737 1465
= 6227 807
imp 6226 6228
imp 770 6229
all 6230
+ 798 1318
= 6232 8
+ 1745 1473
= 6234 372
imp 6233 6235
imp 812 6236
all 6237
all 6238
+ 1754 841
= 6240 372
imp 5796 6241
imp 812 6242
all 6243
all 6244
all 6245
spec 857 3997 870
spec 6246 4281 6247
spec 6239 57 6248
spec 6231 4281 6249
spec 6224 20 6250
mp 770 6251 876
+ 1043 1506
= 6253 1506
imp 1213 6254
imp 927 6255
= 6253 807
imp 2148 6257
imp 927 6258
all 6259
= 6253 372
imp 2148 6261
imp 946 6262
all 6263
all 6264
+ 1043 960
= 6266 372
imp 2158 6267
imp 946 6268
all 6269
all 6270
all 6271
spec 976 1 989
spec 6272 1 6273
spec 6265 57 6274
spec 6260 1 6275
spec 6256 113 6276
mp 927 6277 995
mp 1213 6278 1255
mp 6218 6252 6279
mp 6180 6216 6280
mp 6142 6178 6281
= 546 3049
+ 3049 0
= 5128 6284
imp 1088 6285
imp 6283 6286
= 541 8
= 5147 11
imp 1815 6289
imp 6288 6290
all 6291
= 607 8
+ 607 20
= 6294 11
imp 281 6295
imp 6293 6296
all 6297
all 6298
spec 351 3692 662
spec 6299 113 6300
spec 6292 5590 6301
spec 6287 5377 6302
mp 5695 6303 5902
mp 5479 6304 5534
subst 6126 6140 6049 6282 6305
mp 6125 6139 6306
subst 6046 6050 5912 6124 6307
spec 353 5135 662
subst 6043 6044 5912 6308 6309
mp 6019 6042 6310
mp 5478 6311 5581
subst 5189 5913 5193 6018 6312
subst 5189 5193 5180 5911 6313
mp 5186 5187 6314
intro 6315
mp 5146 5184 6316
+ 5034 0
= 6318 546
imp 6319 95
all 6320
imp 6321 95
+ 3416 0
= 6323 541
imp 6324 95
all 6325
imp 6326 95
+ 541 8
= 5155 6328
imp 6329 95
all 6330
imp 6331 95
imp 5123 6332
imp 6327 6333
+ 5364 0
= 6335 607
imp 6336 95
all 6337
imp 6338 95
+ 5366 0
+ 607 8
= 6340 6341
imp 6342 95
all 6343
imp 6344 95
imp 109 6345
imp 6339 6346
all 6347
+ 587 128
+ 6349 0
= 6350 113
imp 6351 95
all 6352
imp 6353 95
+ 6349 20
+ 6355 0
= 6356 136
imp 6357 95
all 6358
imp 6359 95
imp 109 6360
imp 6354 6361
all 6362
all 6363
spec 145 114 662
spec 6364 3692 6365
spec 6348 3693 6366
spec 6334 113 6367
= 6323 8
imp 6369 95
all 6370
imp 6371 95
imp 5376 6372
spec 111 114 662
spec 6373 3692 6374
mp 5105 6375 662
mp 6322 6368 6376
mp 5118 6377 662
mp 5142 6317 6378
mp 5134 5136 6379
intro 6380
mp 5119 5127 6381
intro 6382
gen 6383
gen 6384
gen 6385
gen 6386
spec 5112 237 6387
spec 5104 113 6388
spec 5097 20 6389
spec 5091 0 6390
mp 547 6391 662
mp 545 662 6392
mp 562 5087 6393
intro 6394
= 528 128
imp 6396 95
all 6397
imp 6398 95
imp 5092 95
all 6400
imp 6401 95
imp 529 6402
imp 539 6403
= 606 20
imp 6405 95
all 6406
imp 6407 95
= 535 587
imp 5098 95
all 6410
imp 6411 95
imp 6409 6412
imp 6408 6413
all 6414
= 28 601
= 637 3692
imp 6417 95
all 6418
imp 6419 95
imp 6416 6420
imp 118 6421
all 6422
all 6423
= 129 3692
imp 6425 95
all 6426
imp 6427 95
imp 208 6428
imp 118 6429
all 6430
all 6431
all 6432
= 3694 128
imp 6434 95
all 6435
imp 6436 95
imp 6437 95
= 5114 8
imp 6439 95
all 6440
imp 6441 95
imp 6442 95
= 11 546
imp 6444 95
all 6445
imp 6446 95
imp 6443 6447
spec 343 16 662
spec 6448 113 6449
+ 20 136
+ 6451 128
s 6452
+ 6453 0
= 6454 6452
imp 6455 95
all 6456
imp 6457 95
+ 34 113
spec 173 6459 662
+ 541 3693
+ 6461 0
= 6462 6452
imp 6463 95
all 6464
imp 6465 95
= 6454 6461
imp 6467 95
all 6468
imp 6469 95
+ 113 134
+ 6471 237
s 6472
+ 6473 0
+ 607 5113
= 6474 6475
imp 6476 95
all 6477
imp 6478 95
+ 6475 0
= 6480 8
imp 6481 95
all 6482
imp 6483 95
= 6474 8
imp 6485 95
all 6486
imp 6487 95
imp 6484 6488
imp 6479 6489
+ 237 113
+ 128 6491
+ 6492 362
s 6493
+ 6494 0
= 6495 20
imp 6496 95
all 6497
imp 6498 95
= 6495 8
imp 6500 95
all 6501
imp 6502 95
imp 109 6503
imp 6499 6504
all 6505
s 16
+ 546 6507
s 6459
spec 126 6509 662
spec 6506 6508 6510
spec 6490 6459 6511
+ 6509 1
= 6513 6508
spec 6468 1 662
+ 6453 1
= 6516 0
= 0 6461
= 6461 0
+ 758 6047
+ 54 6520
+ 744 4104
+ 61 6522
+ 6521 6523
+ 6520 6522
= 6525 5192
+ 355 2590
+ 745 1567
+ 6527 6528
= 6529 750
+ 54 6527
+ 61 6528
+ 6531 6532
= 6533 5207
imp 6530 6534
imp 927 6535
+ 759 2597
+ 746 1578
+ 6537 6538
= 6539 8
+ 54 6537
+ 61 6538
+ 6541 6542
= 6543 807
imp 6540 6544
imp 927 6545
all 6546
+ 760 2607
+ 747 1592
+ 6548 6549
= 6550 8
+ 54 6548
+ 61 6549
+ 6552 6553
= 6554 372
imp 6551 6555
imp 946 6556
all 6557
all 6558
+ 776 2618
+ 6560 113
= 6561 8
+ 54 6560
+ 6563 960
= 6564 372
imp 6562 6565
imp 946 6566
all 6567
all 6568
all 6569
spec 976 6520 989
spec 6570 6522 6571
spec 6559 57 6572
spec 6547 5192 6573
spec 6536 0 6574
mp 927 6575 995
+ 6047 4104
= 6577 5191
+ 2590 1567
= 6579 749
+ 54 2590
+ 61 1567
+ 6581 6582
= 6583 5253
imp 6580 6584
imp 927 6585
+ 2597 1578
= 6587 8
+ 54 2597
+ 61 1578
+ 6589 6590
= 6591 807
imp 6588 6592
imp 927 6593
all 6594
+ 2607 1592
= 6596 8
+ 54 2607
+ 61 1592
+ 6598 6599
= 6600 372
imp 6597 6601
imp 946 6602
all 6603
all 6604
+ 2618 113
= 6606 8
+ 54 2618
+ 6608 960
= 6609 372
imp 6607 6610
imp 946 6611
all 6612
all 6613
all 6614
spec 976 6047 989
spec 6615 4104 6616
spec 6605 57 6617
spec 6595 5191 6618
spec 6586 8 6619
mp 927 6620 995
+ 6099 4149
= 6622 5292
imp 5290 6623
imp 770 6624
+ 2721 1736
= 6626 807
imp 5297 6627
imp 770 6628
all 6629
+ 2726 1744
= 6631 372
imp 5304 6632
imp 812 6633
all 6634
all 6635
+ 2732 841
= 6637 372
imp 5312 6638
imp 812 6639
all 6640
all 6641
all 6642
spec 857 4281 870
spec 6643 3814 6644
spec 6636 57 6645
spec 6630 5190 6646
spec 6625 20 6647
mp 770 6648 876
mp 5288 6649 5345
mp 6578 6621 6650
mp 6526 6576 6651
= 6507 6523
= 546 6521
+ 758 6527
= 541 6655
= 3693 0
+ 6655 0
= 6461 6658
imp 6657 6659
imp 6656 6660
= 6475 11
imp 5353 6662
imp 6293 6663
all 6664
= 715 8
+ 715 20
= 6667 11
imp 281 6668
imp 6666 6669
all 6670
all 6671
spec 351 546 662
spec 6672 6507 6673
spec 6665 6521 6674
spec 6661 6523 6675
+ 5721 5377
+ 4200 4412
= 6678 6520
+ 1572 1292
= 6680 6527
+ 5726 5383
= 6682 6531
imp 6681 6683
imp 1213 6684
+ 1582 1304
= 6686 8
+ 1647 1375
= 6688 1221
imp 6687 6689
imp 1213 6690
all 6691
+ 1596 1320
= 6693 8
+ 1655 1383
= 6695 372
imp 6694 6696
imp 1226 6697
all 6698
all 6699
+ 1611 113
= 6701 8
+ 1664 841
= 6703 372
imp 6702 6704
imp 1226 6705
all 6706
all 6707
all 6708
spec 1248 4200 1249
spec 6709 4412 6710
spec 6700 1 6711
spec 6692 6520 6712
spec 6685 0 6713
mp 1213 6714 1255
+ 4116 4292
= 6716 6581
imp 6182 6717
imp 1213 6718
+ 1692 1420
= 6720 1221
imp 6188 6721
imp 1213 6722
all 6723
+ 1700 1428
= 6725 372
imp 6195 6726
imp 1226 6727
all 6728
all 6729
+ 1709 841
= 6731 372
imp 6203 6732
imp 1226 6733
all 6734
all 6735
all 6736
spec 1248 4105 1249
spec 6737 4282 6738
spec 6730 1 6739
spec 6724 6047 6740
spec 6719 8 6741
mp 1213 6742 1255
mp 6180 6743 6280
mp 6679 6715 6744
= 113 1573
+ 1573 0
= 541 6747
imp 1088 6748
imp 6746 6749
spec 3414 5721 3423
spec 6750 5377 6751
mp 5816 6752 5900
mp 5479 6753 5534
subst 3200 6677 6521 6745 6754
mp 6654 6676 6755
+ 57 16
= 5585 0
+ 61 4242
+ 5588 6759
+ 4178 4242
= 6761 6522
+ 1568 763
= 6763 6528
+ 61 763
+ 5596 6765
= 6766 6532
imp 6764 6767
imp 927 6768
+ 1579 779
= 6770 8
+ 61 779
+ 1646 6772
= 6773 807
imp 6771 6774
imp 927 6775
all 6776
+ 1593 800
= 6778 8
+ 61 800
+ 1654 6780
= 6781 372
imp 6779 6782
imp 946 6783
all 6784
all 6785
+ 1663 960
= 6787 372
imp 5618 6788
imp 946 6789
all 6790
all 6791
all 6792
spec 976 4178 989
spec 6793 4242 6794
spec 6786 57 6795
spec 6777 6522 6796
spec 6769 0 6797
mp 927 6798 995
+ 4104 3998
= 6800 4104
+ 1567 762
= 6802 1567
+ 4115 4010
= 6804 6582
imp 6803 6805
imp 927 6806
+ 1578 778
= 6808 8
+ 1691 931
= 6810 807
imp 6809 6811
imp 927 6812
all 6813
+ 1592 799
= 6815 8
+ 1699 940
= 6817 372
imp 6816 6818
imp 946 6819
all 6820
all 6821
spec 5655 3998 5656
spec 6822 57 6823
spec 6814 4104 6824
spec 6807 8 6825
mp 927 6826 995
+ 4149 4047
= 6828 4149
imp 1733 6829
imp 1213 6830
+ 1736 1002
= 6832 1221
imp 4053 6833
imp 1213 6834
all 6835
+ 1744 1010
= 6837 372
imp 1743 6838
imp 1226 6839
all 6840
all 6841
+ 1753 841
= 6843 372
imp 5675 6844
imp 1226 6845
all 6846
all 6847
all 6848
spec 1248 3814 1249
spec 6849 3997 6850
spec 6842 1 6851
spec 6836 3814 6852
spec 6831 20 6853
mp 1213 6854 1255
mp 4040 6855 5691
mp 6801 6827 6856
mp 6762 6799 6857
= 16 6759
= 5585 5697
imp 4847 6860
imp 1830 6861
= 5586 11
imp 4853 6863
imp 1814 6864
all 6865
spec 1825 16 1826
spec 6866 5588 6867
spec 6862 6759 6868
mp 5696 6869 5718
+ 5379 5720
+ 5378 4242
= 6872 4242
+ 1110 763
= 6874 763
+ 5384 5725
= 6876 6765
imp 6875 6877
imp 770 6878
+ 1117 779
= 6880 8
+ 1174 883
= 6882 807
imp 6881 6883
imp 770 6884
all 6885
+ 1128 800
= 6887 8
+ 1182 892
= 6889 372
imp 6888 6890
imp 812 6891
all 6892
all 6893
+ 1140 113
= 6895 8
+ 1191 841
= 6897 372
imp 6896 6898
imp 812 6899
all 6900
all 6901
all 6902
spec 857 5378 870
spec 6903 4242 6904
spec 6894 57 6905
spec 6886 4242 6906
spec 6879 0 6907
mp 770 6908 876
+ 3998 3998
= 6910 3998
+ 762 762
= 6912 762
+ 4485 4010
= 6914 4010
imp 6913 6915
imp 927 6916
+ 778 778
= 6918 8
+ 1214 931
= 6920 807
imp 6919 6921
imp 927 6922
all 6923
+ 799 799
= 6925 8
+ 1219 940
= 6927 372
imp 6926 6928
imp 946 6929
all 6930
all 6931
+ 1227 960
= 6933 372
imp 5769 6934
imp 946 6935
all 6936
all 6937
all 6938
spec 976 3998 989
spec 6939 3998 6940
spec 6932 57 6941
spec 6924 3998 6942
spec 6917 8 6943
mp 927 6944 995
+ 4047 4047
= 6946 4047
imp 3336 6947
imp 1213 6948
+ 1002 1002
= 6950 1221
imp 4920 6951
imp 1213 6952
all 6953
+ 1010 1010
= 6955 372
imp 3344 6956
imp 1226 6957
all 6958
all 6959
+ 1019 841
= 6961 372
imp 5796 6962
imp 1226 6963
all 6964
all 6965
all 6966
spec 1248 3997 1249
spec 6967 3997 6968
spec 6960 1 6969
spec 6954 3997 6970
spec 6949 20 6971
mp 1213 6972 1255
mp 4909 6973 5812
mp 6911 6945 6974
mp 6873 6909 6975
= 8 1111
+ 1111 0
= 3692 6978
imp 281 6979
imp 6977 6980
spec 4954 5379 4956
spec 6981 5720 6982
mp 5478 6983 5581
mp 5817 6984 5861
subst 4847 6871 6759 6976 6985
mp 6859 6870 6986
subst 6758 6760 6523 6858 6987
spec 353 16 662
subst 6657 6757 6523 6988 6989
mp 6653 6756 6990
subst 6519 6524 5193 6652 6991
refl 6508
law 6993
subst 6518 6508 5193 6992 6994
+ 54 5378
+ 5193 6996
+ 54 1110
+ 5207 6998
= 6999 5207
imp 2486 7000
imp 770 7001
= 2489 807
imp 5921 7003
imp 770 7004
all 7005
= 2496 372
imp 2494 7007
imp 812 7008
all 7009
all 7010
+ 2503 841
= 7012 372
imp 5936 7013
imp 812 7014
all 7015
all 7016
all 7017
spec 857 5192 870
spec 7018 5378 7019
spec 7011 57 7020
spec 7006 5192 7021
spec 7002 0 7022
mp 770 7023 876
mp 5915 7024 6017
= 1 6996
= 6509 5193
= 6453 751
+ 751 0
= 6516 7029
imp 2564 7030
imp 7028 7031
= 6473 8
+ 6473 1
= 7034 11
imp 2564 7035
imp 7033 7036
all 7037
= 6494 8
+ 6494 20
= 7040 11
imp 281 7041
imp 7039 7042
all 7043
all 7044
spec 351 6509 662
spec 7045 1 7046
spec 7038 5193 7047
spec 7032 6996 7048
= 6453 0
+ 57 6459
+ 57 6452
= 7052 0
+ 61 6048
+ 5588 7054
+ 61 2591
+ 5596 7056
= 7057 5207
imp 2644 7058
imp 927 7059
= 2648 807
imp 6058 7061
imp 927 7062
all 7063
= 2655 372
imp 2653 7065
imp 946 7066
all 7067
all 7068
spec 6793 6048 6794
spec 7069 57 7070
spec 7064 5192 7071
spec 7060 0 7072
mp 927 7073 995
mp 6052 7074 6123
= 6459 7054
= 6452 0
= 7052 5697
imp 7077 7078
imp 1830 7079
= 6472 0
+ 57 6472
= 7082 11
imp 7081 7083
imp 1814 7084
all 7085
spec 1825 6459 1826
spec 7086 5588 7087
spec 7080 7054 7088
mp 5696 7089 5718
+ 61 5589
+ 7091 5377
+ 61 3048
+ 7093 5383
= 7094 7056
imp 6144 7095
imp 770 7096
+ 61 3054
+ 7098 1375
= 7099 807
imp 6150 7100
imp 770 7101
all 7102
+ 61 3063
+ 7104 1383
= 7105 372
imp 6157 7106
imp 812 7107
all 7108
all 7109
+ 61 3073
+ 7111 841
= 7112 372
imp 6165 7113
imp 812 7114
all 7115
all 7116
all 7117
spec 857 5589 870
spec 7118 4412 7119
spec 7110 57 7120
spec 7103 6048 7121
spec 7097 0 7122
mp 770 7123 876
mp 6142 7124 6281
= 34 7091
+ 744 3048
= 6451 7127
+ 7127 0
= 6452 7129
imp 1088 7130
imp 7128 7131
= 6471 8
= 6472 11
imp 1815 7134
imp 7133 7135
all 7136
= 6492 8
+ 6492 20
= 7139 11
imp 281 7140
imp 7138 7141
all 7142
all 7143
spec 351 34 662
spec 7144 113 7145
spec 7137 7091 7146
spec 7132 5377 7147
= 6451 0
+ 61 4200
+ 5720 7150
+ 61 1572
+ 5725 7152
= 7153 7093
imp 3258 7154
imp 927 7155
+ 61 1582
+ 883 7157
= 7158 807
imp 5731 7159
imp 927 7160
all 7161
+ 61 1596
+ 892 7163
= 7164 372
imp 3266 7165
imp 946 7166
all 7167
all 7168
+ 901 960
= 7170 372
imp 5742 7171
imp 946 7172
all 7173
all 7174
all 7175
spec 976 4242 989
spec 7176 4200 7177
spec 7169 57 7178
spec 7162 5589 7179
spec 7156 0 7180
mp 927 7181 995
mp 5724 7182 5814
= 28 7150
= 136 0
= 6451 5819
imp 7185 7186
imp 5818 7187
= 134 0
= 6471 11
imp 7189 7190
imp 280 7191
all 7192
spec 5831 28 5832
spec 7193 5720 7194
spec 7188 7150 7195
mp 5817 7196 5861
+ 5721 5379
+ 4200 5378
= 7199 4200
+ 1572 1110
= 7201 1572
+ 5726 5384
= 7203 7152
imp 7202 7204
imp 927 7205
+ 1582 1117
= 7207 8
+ 1647 1174
= 7209 807
imp 7208 7210
imp 927 7211
all 7212
+ 1596 1128
= 7214 8
+ 1655 1182
= 7216 372
imp 7215 7217
imp 946 7218
all 7219
all 7220
+ 1664 960
= 7222 372
imp 6702 7223
imp 946 7224
all 7225
all 7226
all 7227
spec 976 4200 989
spec 7228 5378 7229
spec 7221 57 7230
spec 7213 4200 7231
spec 7206 0 7232
mp 927 7233 995
+ 4105 3998
= 7235 4105
+ 1571 762
= 7237 1571
+ 4116 4485
= 7239 4116
imp 7238 7240
imp 1213 7241
+ 1581 778
= 7243 8
+ 1692 1214
= 7245 1221
imp 7244 7246
imp 1213 7247
all 7248
+ 1595 799
= 7250 8
+ 1700 1219
= 7252 372
imp 7251 7253
imp 1226 7254
all 7255
all 7256
spec 6737 3998 6738
spec 7257 1 7258
spec 7249 4105 7259
spec 7242 8 7260
mp 1213 7261 1255
+ 4150 4047
= 7263 4150
imp 3336 7264
imp 770 7265
+ 1737 1002
= 7267 807
imp 4920 7268
imp 770 7269
all 7270
+ 1745 1010
= 7272 372
imp 3344 7273
imp 812 7274
all 7275
all 7276
spec 6246 3997 6247
spec 7277 57 7278
spec 7271 3997 7279
spec 7266 20 7280
mp 770 7281 876
mp 4909 7282 5812
mp 7236 7262 7283
mp 7200 7234 7284
= 136 6747
imp 105 7286
imp 6746 7287
spec 3421 0 3422
spec 5830 5721 7289
spec 7288 5379 7290
mp 5816 7291 5900
mp 5478 7292 5581
subst 7185 7198 7150 7285 7293
mp 7184 7197 7294
subst 7149 7151 7091 7183 7295
mp 7126 7148 7296
mp 5479 7297 5534
subst 7077 7092 7054 7125 7298
mp 7076 7090 7299
subst 7053 7055 5193 7075 7300
spec 353 6459 662
subst 7050 7051 5193 7301 7302
mp 7027 7049 7303
= 1 5378
spec 3444 5378 3445
= 1 3998
spec 3449 3998 3450
= 1 3997
spec 3454 3997 3455
spec 3459 1 3460
mp 3462 7311 3468
mp 7309 7310 7312
mp 7307 7308 7313
mp 7305 7306 7314
mp 7026 7304 7315
subst 6517 6997 5193 7025 7316
subst 6517 5193 6508 6995 7317
mp 6514 6515 7318
intro 7319
mp 6470 6512 7320
= 549 6451
imp 7322 95
all 7323
imp 7324 95
+ 607 0
= 7326 6471
imp 7327 95
all 7328
imp 7329 95
+ 6471 8
= 6480 7331
imp 7332 95
all 7333
imp 7334 95
imp 6442 7335
imp 7330 7336
+ 715 0
= 7338 6492
imp 7339 95
all 7340
imp 7341 95
+ 6667 0
+ 6492 8
= 7343 7344
imp 7345 95
all 7346
imp 7347 95
imp 109 7348
imp 7342 7349
all 7350
+ 362 587
+ 7352 0
= 7353 113
imp 7354 95
all 7355
imp 7356 95
+ 7352 20
+ 7358 0
= 7359 136
imp 7360 95
all 7361
imp 7362 95
imp 109 7363
imp 7357 7364
all 7365
all 7366
spec 145 546 662
spec 7367 34 7368
spec 7351 6507 7369
spec 7337 113 7370
= 129 136
imp 7372 95
all 7373
imp 7374 95
= 528 8
imp 7376 95
all 7377
imp 7378 95
= 7326 136
imp 7380 95
all 7381
imp 7382 95
imp 7379 7383
imp 133 7384
= 6323 5034
imp 7386 95
all 7387
imp 7388 95
imp 109 7389
imp 6399 7390
all 7391
= 535 113
imp 7393 95
all 7394
imp 7395 95
= 3592 136
imp 7397 95
all 7398
imp 7399 95
imp 109 7400
imp 7396 7401
all 7402
all 7403
spec 145 20 662
spec 7404 8 7405
spec 7392 113 7406
spec 7385 28 7407
mp 118 7408 662
= 113 28
imp 1088 7379
spec 111 113 662
spec 7411 28 7412
= 0 136
refl 28
law 7415
subst 7414 28 113 662 7416
mp 7410 7413 7417
mp 7375 7409 7418
mp 7325 7371 7419
mp 6437 7420 662
mp 6466 7321 7421
mp 6458 6460 7422
intro 7423
mp 6438 6450 7424
intro 7425
intro 7426
gen 7427
gen 7428
gen 7429
gen 7430
spec 6433 237 7431
spec 6424 128 7432
spec 6415 113 7433
spec 6404 20 7434
mp 6399 7435 662
mp 533 7436 662
mp 545 662 7437
mp 547 6395 7438
intro 7439
= 10 587
imp 7441 95
all 7442
imp 7443 95
imp 7444 3673
imp 231 196
all 7446
= 259 8
imp 7448 95
all 7449
imp 7450 95
imp 7451 95
imp 7452 410
spec 343 8 662
spec 7453 0 7454
s 21
+ 7456 0
= 7457 21
imp 7458 95
all 7459
imp 7460 95
spec 173 11 662
+ 9 160
+ 7463 0
= 7464 21
imp 7465 95
all 7466
imp 7467 95
= 7457 7463
imp 7469 95
all 7470
imp 7471 95
s 345
+ 7473 0
+ 160 258
= 7474 7475
imp 7476 95
all 7477
imp 7478 95
+ 7475 0
= 7480 8
imp 7481 95
all 7482
imp 7483 95
= 7474 8
imp 7485 95
all 7486
imp 7487 95
imp 7484 7488
imp 7479 7489
s 365
+ 7491 0
= 7492 20
imp 7493 95
all 7494
imp 7495 95
= 7492 8
imp 7497 95
all 7498
imp 7499 95
imp 109 7500
imp 7496 7501
all 7502
+ 185 9
spec 126 12 662
spec 7503 7504 7505
spec 7490 11 7506
+ 12 57
= 7508 7504
spec 7470 57 662
+ 7456 57
= 7511 0
+ 744 3798
+ 61 7513
= 0 7463
= 7463 0
+ 758 57
+ 61 7517
+ 744 57
+ 54 7519
+ 7518 7520
+ 7517 7519
= 7522 7513
+ 745 57
+ 3805 7524
+ 745 3798
= 7525 7526
+ 61 3805
+ 54 7524
+ 7528 7529
+ 61 7526
= 7530 7531
imp 7527 7532
imp 770 7533
+ 3814 5190
= 7535 8
+ 54 5190
+ 3875 7537
= 7538 807
imp 7536 7539
imp 770 7540
all 7541
+ 1285 748
= 7543 8
+ 54 748
+ 3884 7545
= 7546 372
imp 7544 7547
imp 812 7548
all 7549
all 7550
+ 1298 113
= 7552 8
+ 1464 841
= 7554 372
imp 7553 7555
imp 812 7556
all 7557
all 7558
all 7559
spec 857 7517 870
spec 7560 7519 7561
spec 7551 57 7562
spec 7542 7513 7563
spec 7534 0 7564
mp 770 7565 876
+ 1505 1042
+ 61 3798
= 7567 7568
imp 4362 7569
imp 927 7570
= 4361 8
= 7567 807
imp 7572 7573
imp 927 7574
all 7575
= 7567 372
imp 7572 7577
imp 946 7578
all 7579
all 7580
spec 1526 57 1527
spec 7581 57 7582
spec 7576 3798 7583
spec 7571 8 7584
mp 927 7585 995
mp 4362 7586 4406
mp 7523 7566 7587
= 9 7520
= 185 7518
= 9 3806
+ 3806 0
= 7463 7592
imp 4094 7593
imp 7591 7594
= 160 8
= 258 0
= 7475 11
imp 7597 7598
imp 7596 7599
all 7600
all 4082
spec 351 185 662
spec 7602 9 7603
spec 7601 7518 7604
spec 7595 7520 7605
= 9 0
= 4095 0
+ 54 7517
+ 758 1
+ 61 7610
+ 7609 7611
+ 7517 7610
= 7613 7517
+ 54 3805
+ 61 3991
+ 7615 7616
= 7617 7528
imp 4038 7618
imp 927 7619
= 4039 8
= 4145 807
imp 7621 7622
imp 927 7623
all 7624
= 4151 372
imp 4046 7626
imp 946 7627
all 7628
all 7629
+ 1736 960
= 7631 372
imp 7553 7632
imp 946 7633
all 7634
all 7635
all 7636
spec 976 7517 989
spec 7637 7610 7638
spec 7630 57 7639
spec 7625 7517 7640
spec 7620 0 7641
mp 927 7642 995
spec 1778 8 1798
mp 1213 7644 1255
mp 770 7645 876
mp 7614 7643 7646
= 0 7611
= 57 7609
+ 4097 0
= 4095 7650
imp 105 7651
imp 4191 7652
spec 1825 0 1826
spec 1824 7609 7654
spec 7653 7611 7655
= 57 7517
spec 1834 7517 1836
spec 1840 57 1846
mp 1868 7659 1879
mp 7657 7658 7660
mp 7649 7656 7661
= 0 4099
= 4099 0
+ 0 7610
= 4207 11
= 3991 0
= 3991 2
refl 7610
law 7669
subst 7668 758 1 1945 7670
subst 7667 1212 1 1911 7671
refl 7665
law 7673
subst 7666 7610 1 7672 7674
+ 0 3991
= 4099 7676
refl 7611
law 7678
subst 7677 61 0 2327 7679
subst 7664 7665 2 7675 7680
subst 7664 2 0 2277 7681
subst 7663 7611 0 7682 7679
mp 7648 7662 7683
subst 7608 7612 7518 7647 7684
spec 353 0 662
subst 7607 221 7518 7685 7686
mp 7590 7606 7687
+ 744 1
+ 54 7689
+ 7609 7690
+ 7517 7689
= 7692 7519
+ 3805 4275
= 7694 7524
+ 54 4275
+ 7615 7696
= 7697 7529
imp 7695 7698
imp 1213 7699
= 6097 8
+ 4143 4325
= 7702 1221
imp 7701 7703
imp 1213 7704
all 7705
= 1460 8
+ 4149 4332
= 7708 372
imp 7707 7709
imp 1226 7710
all 7711
all 7712
+ 1736 841
= 7714 372
imp 7553 7715
imp 1226 7716
all 7717
all 7718
all 7719
spec 1248 7517 1249
spec 7720 7689 7721
spec 7713 1 7722
spec 7706 7519 7723
spec 7700 0 7724
mp 1213 7725 1255
spec 1510 8 1530
mp 927 7727 995
mp 770 7728 876
mp 7693 7726 7729
= 8 7690
= 1820 7650
imp 281 7732
imp 4191 7733
spec 4187 7609 4188
spec 7734 7690 7735
mp 7649 7736 7661
= 0 4276
= 4276 0
+ 1 7689
= 4431 5
= 4275 0
= 4275 2
refl 7689
law 7744
subst 7743 744 8 2358 7745
subst 7742 2348 8 2350 7746
refl 7740
law 7748
subst 7741 7689 8 7747 7749
+ 0 4275
= 4276 7751
refl 7690
law 7753
subst 7752 54 1 1956 7754
subst 7739 7740 2342 7750 7755
subst 7739 2342 8 2343 7756
subst 7738 7690 8 7757 7754
mp 7731 7737 7758
subst 4096 7691 7520 7730 7759
subst 4094 4095 7520 7760 4239
mp 7589 7688 7761
subst 7516 7521 7514 7588 7762
refl 7504
law 7764
subst 7515 7504 7514 7763 7765
+ 61 7519
+ 7767 7609
+ 7519 7517
= 7769 7513
+ 7524 3805
= 7771 7526
+ 61 7524
+ 7773 7615
= 7774 7531
imp 7772 7775
imp 770 7776
+ 5190 3814
= 7778 8
+ 61 5190
+ 7780 4143
= 7781 807
imp 7779 7782
imp 770 7783
all 7784
+ 748 1285
= 7786 8
+ 5292 4149
= 7788 372
imp 7787 7789
imp 812 7790
all 7791
all 7792
+ 772 113
= 7794 8
+ 1001 841
= 7796 372
imp 7795 7797
imp 812 7798
all 7799
all 7800
all 7801
spec 857 7519 870
spec 7802 7517 7803
spec 7793 57 7804
spec 7785 7513 7805
spec 7777 0 7806
mp 770 7807 876
+ 1042 1505
= 7809 7568
imp 4362 7810
imp 770 7811
= 7809 807
imp 7572 7813
imp 770 7814
all 7815
= 7809 372
imp 7572 7817
imp 812 7818
all 7819
all 7820
spec 1066 57 1067
spec 7821 57 7822
spec 7816 3798 7823
spec 7812 8 7824
mp 770 7825 876
mp 4362 7826 4406
mp 7770 7808 7827
= 12 7767
+ 744 7524
= 7456 7830
+ 7830 0
= 7511 7832
imp 1831 7833
imp 7831 7834
= 7473 8
+ 7473 57
= 7837 11
imp 1831 7838
imp 7836 7839
all 7840
= 7491 8
+ 7491 20
= 7843 11
imp 281 7844
imp 7842 7845
all 7846
all 7847
spec 351 12 662
spec 7848 57 7849
spec 7841 7767 7850
spec 7835 7609 7851
= 7456 0
+ 57 11
+ 57 21
= 7855 0
+ 61 7689
+ 7609 7857
+ 61 4275
+ 7615 7859
= 7860 7773
imp 7695 7861
imp 927 7862
+ 61 4281
+ 4143 7864
= 7865 807
imp 7701 7866
imp 927 7867
all 7868
= 6100 372
imp 7707 7870
imp 946 7871
all 7872
all 7873
spec 7637 7689 7638
spec 7874 57 7875
spec 7869 7519 7876
spec 7863 0 7877
mp 927 7878 995
mp 7693 7879 7729
= 11 7857
= 21 0
= 7855 7650
imp 7882 7883
imp 4191 7884
= 345 0
+ 57 345
= 7887 11
imp 7886 7888
imp 1814 7889
all 7890
spec 1825 11 1826
spec 7891 7609 7892
spec 7885 7857 7893
mp 7649 7894 7661
+ 7690 7611
+ 7689 7610
= 7897 7689
+ 4275 3991
= 7899 4275
+ 7696 7616
= 7901 7859
imp 7900 7902
imp 927 7903
= 5443 8
+ 4325 4144
= 7906 807
imp 7905 7907
imp 927 7908
all 7909
= 2105 8
+ 4332 4150
= 7912 372
imp 7911 7913
imp 946 7914
all 7915
all 7916
+ 1302 113
= 7918 8
+ 1465 960
= 7920 372
imp 7919 7921
imp 946 7922
all 7923
all 7924
all 7925
spec 976 7689 989
spec 7926 7610 7927
spec 7917 57 7928
spec 7910 7689 7929
spec 7904 0 7930
mp 927 7931 995
spec 2147 8 2169
mp 770 7933 876
mp 1213 7934 1255
mp 7898 7932 7935
= 20 4276
+ 4276 0
= 21 7938
imp 105 7939
imp 7937 7940
spec 5831 0 5832
spec 349 7690 7942
spec 7941 7611 7943
mp 7731 7944 7758
mp 7648 7945 7683
subst 7882 7896 7857 7936 7946
mp 7881 7895 7947
subst 7856 7858 7767 7880 7948
spec 353 11 662
subst 7853 7854 7767 7949 7950
mp 7829 7852 7951
mp 7649 7952 7661
subst 7512 7768 7514 7828 7953
subst 7512 7514 7504 7766 7954
mp 7509 7510 7955
intro 7956
mp 7472 7507 7957
= 7480 136
imp 7959 95
all 7960
imp 7961 95
imp 7451 7962
imp 303 7963
all 5040
= 236 113
imp 7966 95
all 7967
imp 7968 95
= 5041 136
imp 7970 95
all 7971
imp 7972 95
imp 109 7973
imp 7969 7974
all 7975
all 7976
spec 145 185 662
spec 7977 8 7978
spec 7965 9 7979
spec 7964 0 7980
mp 231 7981 662
mp 178 7982 662
mp 7468 7958 7983
mp 7461 7462 7984
intro 7985
mp 341 7455 7986
intro 7987
gen 7988
gen 7989
spec 7447 237 7990
spec 7445 128 7991
mp 3591 7992 662
mp 532 662 7993
mp 533 7440 7994
intro 7995
= 221 587
imp 7997 95
all 7998
imp 7999 95
imp 7444 8000
imp 231 479
all 8002
= 28 1
imp 8004 95
all 8005
imp 8006 95
imp 8007 95
imp 122 95
imp 8009 322
spec 233 8 662
spec 8010 1 8011
s 2391
+ 8013 0
= 8014 2391
imp 8015 95
all 8016
imp 8017 95
spec 173 2348 662
+ 9 20
+ 8020 0
= 8021 2391
imp 8022 95
all 8023
imp 8024 95
= 8014 8020
imp 8026 95
all 8027
imp 8028 95
s 1903
+ 8030 0
+ 160 113
= 8031 8032
imp 8033 95
all 8034
imp 8035 95
+ 8032 0
= 8037 8
imp 8038 95
all 8039
imp 8040 95
= 8031 8
imp 8042 95
all 8043
imp 8044 95
imp 8041 8045
imp 8036 8046
s 2221
+ 8048 0
= 8049 20
imp 8050 95
all 8051
imp 8052 95
= 8049 8
imp 8054 95
all 8055
imp 8056 95
imp 109 8057
imp 8053 8058
all 8059
+ 185 8
s 2348
spec 126 8062 662
spec 8060 8061 8063
spec 8047 2348 8064
+ 8062 0
= 8066 8061
spec 8027 0 662
+ 8013 8
= 8069 0
= 0 8020
= 8020 0
+ 7518 7690
+ 7528 7696
= 8074 7773
imp 7695 8075
imp 770 8076
+ 3875 4325
= 8078 807
imp 7701 8079
imp 770 8080
all 8081
+ 3884 4332
= 8083 372
imp 7707 8084
imp 812 8085
all 8086
all 8087
spec 7560 7689 7561
spec 8088 57 8089
spec 8082 7519 8090
spec 8077 0 8091
mp 770 8092 876
mp 7693 8093 7729
= 8020 7592
imp 281 8095
imp 7591 8096
= 8032 11
imp 1082 8098
imp 7596 8099
all 8100
spec 7602 8 7603
spec 8101 7518 8102
spec 8097 7690 8103
mp 7590 8104 7687
mp 7731 8105 7758
subst 8072 8073 7767 8094 8106
refl 8061
law 8108
subst 8071 8061 7767 8107 8109
+ 7520 7611
+ 7519 7610
= 8112 7519
+ 7524 3991
= 8114 7524
+ 7529 7616
= 8116 7773
imp 8115 8117
imp 927 8118
= 5982 8
+ 7537 4144
= 8121 807
imp 8120 8122
imp 927 8123
all 8124
= 997 8
+ 7545 4150
= 8127 372
imp 8126 8128
imp 946 8129
all 8130
all 8131
+ 54 772
+ 8133 960
= 8134 372
imp 7795 8135
imp 946 8136
all 8137
all 8138
all 8139
spec 976 7519 989
spec 8140 7610 8141
spec 8132 57 8142
spec 8125 7519 8143
spec 8119 0 8144
mp 927 8145 995
spec 1047 8 1070
mp 770 8147 876
mp 770 8148 876
mp 8113 8146 8149
= 8062 7520
+ 758 7524
= 8013 8152
+ 8152 0
= 8069 8154
imp 105 8155
imp 8153 8156
= 8030 8
+ 8030 20
= 8159 11
imp 281 8160
imp 8158 8161
all 8162
= 8048 8
+ 8048 20
= 8165 11
imp 281 8166
imp 8164 8167
all 8168
all 8169
spec 351 8062 662
spec 8170 0 8171
spec 8163 7520 8172
spec 8157 7611 8173
= 8013 0
+ 57 2348
+ 57 2391
= 8177 0
= 2348 7690
= 2391 0
= 8177 7650
imp 8180 8181
imp 4191 8182
= 1903 0
+ 57 1903
= 8185 11
imp 8184 8186
imp 1814 8187
all 8188
spec 1825 2348 1826
spec 8189 7609 8190
spec 8183 7690 8191
mp 7649 8192 7661
+ 54 7610
+ 7690 8194
+ 54 3991
+ 7696 8196
= 8197 7696
imp 7900 8198
imp 1213 8199
+ 4325 4041
= 8201 1221
imp 7905 8202
imp 1213 8203
all 8204
= 5445 372
imp 7911 8206
imp 1226 8207
all 8208
all 8209
+ 1465 841
= 8211 372
imp 7919 8212
imp 1226 8213
all 8214
all 8215
all 8216
spec 1248 7689 1249
spec 8217 7610 8218
spec 8210 1 8219
spec 8205 7689 8220
spec 8200 0 8221
mp 1213 8222 1255
mp 7898 8223 7935
= 1 8194
= 2391 7938
imp 2564 8226
imp 7937 8227
= 1903 11
imp 2564 8229
imp 280 8230
all 8231
spec 5831 1 5832
spec 8232 7690 8233
spec 8228 8194 8234
mp 7731 8235 7758
= 1 7610
spec 3444 7610 3445
spec 3449 1 3450
mp 3462 8239 3468
mp 8237 8238 8240
mp 8225 8236 8241
subst 8180 8195 7690 8224 8242
mp 8179 8193 8243
subst 8178 7691 7520 7730 8244
spec 353 2348 662
subst 8175 8176 7520 8245 8246
mp 8151 8174 8247
mp 7648 8248 7683
subst 8070 8111 7767 8150 8249
subst 8070 7767 8061 8110 8250
mp 8067 8068 8251
intro 8252
mp 8029 8065 8253
= 8037 136
imp 8255 95
all 8256
imp 8257 95
imp 122 8258
imp 303 8259
spec 7965 8 7979
spec 8260 1 8261
mp 231 8262 662
mp 8007 8263 662
mp 8025 8254 8264
mp 8018 8019 8265
intro 8266
mp 8008 8012 8267
intro 8268
gen 8269
gen 8270
spec 8003 237 8271
spec 8001 128 8272
mp 3591 8273 662
mp 522 662 8274
mp 526 7996 8275
intro 8276
= 237 1
= 546 546
imp 8278 8279
+ 367 541
= 8281 541
imp 8282 95
all 8283
imp 8284 95
imp 8285 95
imp 579 8286
imp 8287 95
imp 522 8288
imp 8289 95
imp 8280 8290
imp 8291 95
imp 8278 580
+ 367 20
= 8294 541
imp 8295 95
all 8296
imp 8297 95
imp 8298 95
imp 526 8299
imp 8300 95
imp 522 8301
imp 8302 95
imp 8293 8303
imp 8304 95
= 362 1
= 20 541
imp 8306 8307
= 259 587
imp 8309 95
all 8310
imp 8311 95
* 587 0
+ 8313 113
= 8314 607
imp 8315 95
all 8316
imp 8317 95
imp 8318 95
imp 8312 8319
imp 8320 95
imp 8000 8321
imp 8322 95
imp 8308 8323
imp 8324 95
= 0 541
imp 8306 8326
+ 8313 8
= 8328 607
imp 8329 95
all 8330
imp 8331 95
imp 8332 95
imp 7444 8333
imp 8334 95
imp 8000 8335
imp 8336 95
imp 8327 8337
imp 8338 95
imp 8339 281
imp 8325 8340
= 587 1
= 8 607
imp 8342 8343
= 221 601
imp 8345 95
all 8346
imp 8347 95
* 601 0
+ 8349 20
= 8350 715
imp 8351 95
all 8352
imp 8353 95
imp 8354 95
imp 3687 8355
imp 8356 95
imp 8348 8357
imp 8358 95
imp 8344 8359
imp 8360 95
= 0 607
imp 8342 8362
= 10 601
imp 8364 95
all 8365
imp 8366 95
+ 8349 8
= 8368 715
imp 8369 95
all 8370
imp 8371 95
imp 8372 95
imp 8367 8373
imp 8374 95
imp 8348 8375
imp 8376 95
imp 8363 8377
imp 8378 95
imp 8379 105
imp 8361 8380
all 8381
= 8 715
imp 293 8383
= 305 7352
imp 8385 95
all 8386
imp 8387 95
imp 8388 95
imp 303 8389
imp 8390 95
imp 299 8391
imp 8392 95
imp 8384 8393
imp 8394 95
= 0 715
imp 293 8396
= 323 7352
imp 8398 95
all 8399
imp 8400 95
imp 8401 95
imp 322 8402
imp 8403 95
imp 299 8404
imp 8405 95
imp 8397 8406
imp 8407 95
imp 8408 105
imp 8395 8409
all 8410
all 8411
spec 339 546 662
spec 8412 237 8413
spec 8382 8 8414
spec 8341 546 8415
mp 8305 8416 662
refl 546
law 8418
intro 8419
mp 8280 662 8420
mp 579 662 662
* 237 1
+ 8423 546
= 8424 546
spec 8283 1 662
* 362 1
+ 8427 541
= 8428 0
+ 1 546
spec 6 546 662
+ 0 541
= 8428 8432
mul0 237
law 8434
refl 8424
law 8436
subst 8433 8423 1 8435 8437
subst 8429 8430 546 8431 8438
mp 8425 8426 8439
intro 8440
mp 8285 8422 8441
intro 8442
intro 8443
mp 8289 8421 8444
intro 8445
mp 8292 8417 8446
intro 8447
mp 581 8277 8448
intro 8449
imp 554 95
imp 548 8451
imp 8452 95
imp 5090 542
= 7326 587
imp 8455 95
all 8456
imp 8457 95
imp 8458 183
imp 8459 95
imp 8454 8460
imp 8461 95
= 11 607
imp 8463 95
all 8464
imp 8465 95
imp 8462 8466
= 28 715
imp 8468 95
all 8469
imp 8470 95
imp 8471 8463
= 7338 20
imp 8473 95
all 8474
imp 8475 95
imp 8476 183
imp 8477 95
imp 8472 8478
imp 8479 95
= 11 715
imp 8481 95
all 8482
imp 8483 95
imp 8480 8484
all 8485
spec 413 546 662
spec 8486 237 8487
spec 8467 0 8488
mp 8453 8489 662
mp 575 8450 8490
intro 8491
imp 8339 8466
imp 452 8362
= 372 715
imp 8495 95
all 8496
imp 8497 95
imp 8498 95
imp 231 8499
imp 8500 95
imp 479 8501
imp 8502 95
imp 8494 8503
imp 8504 95
imp 8505 8484
all 8506
spec 517 546 662
spec 8507 237 8508
spec 8493 8 8509
mp 8305 8510 662
mp 571 8492 8511
intro 8512
imp 540 95
imp 534 8514
imp 8515 95
imp 6409 95
all 8517
imp 8518 95
imp 8519 529
= 606 362
imp 8521 95
all 8522
imp 8523 95
imp 8524 183
imp 8525 95
imp 8520 8526
imp 8527 95
imp 8528 3673
imp 6416 95
all 8530
imp 8531 95
imp 8532 3670
= 624 20
imp 8534 95
all 8535
imp 8536 95
imp 8537 183
imp 8538 95
imp 8533 8539
imp 8540 95
imp 8541 3691
all 8542
spec 413 237 662
spec 8543 128 8544
spec 8529 20 8545
mp 8516 8546 662
mp 567 8513 8547
intro 8548
= 0 546
imp 8278 8550
= 10 362
imp 8552 95
all 8553
imp 8554 95
+ 367 8
= 8556 541
imp 8557 95
all 8558
imp 8559 95
imp 8560 95
imp 8555 8561
imp 8562 95
imp 522 8563
imp 8564 95
imp 8551 8565
imp 8566 95
spec 8341 0 8415
mp 8305 8568 662
imp 542 8327
= 0 3674
imp 8342 8571
imp 5092 8572
all 8573
= 601 1
= 0 3692
imp 8575 8576
imp 5098 8577
all 8578
all 8579
= 113 1
imp 8581 8576
imp 5105 8582
all 8583
all 8584
all 8585
+ 546 0
= 8587 8
imp 8588 95
all 8589
imp 8590 95
spec 206 0 662
spec 205 3692 8592
spec 5125 0 5126
+ 546 8
s 8595
+ 8596 0
= 8597 8595
imp 8598 95
all 8599
imp 8600 95
+ 3692 0
spec 173 8602 662
= 5138 8595
imp 8604 95
all 8605
imp 8606 95
= 8597 5137
imp 8608 95
all 8609
imp 8610 95
+ 541 20
s 8612
+ 8613 0
= 8614 5150
imp 8615 95
all 8616
imp 8617 95
= 8614 8
imp 8619 95
all 8620
imp 8621 95
imp 5159 8622
imp 8618 8623
+ 607 113
s 8625
+ 8626 0
= 8627 20
imp 8628 95
all 8629
imp 8630 95
= 8627 8
imp 8632 95
all 8633
imp 8634 95
imp 109 8635
imp 8631 8636
all 8637
s 8602
spec 126 8639 662
spec 8638 5180 8640
spec 8624 8602 8641
+ 8639 113
= 8643 5180
spec 8609 113 662
+ 8596 128
= 8646 0
+ 61 3964
+ 8648 5377
+ 3964 4412
= 8650 5192
+ 5201 1292
= 8652 750
+ 61 5201
+ 8654 5383
= 8655 5207
imp 8653 8656
imp 770 8657
+ 5211 1304
= 8659 8
+ 61 5211
+ 8661 1375
= 8662 807
imp 8660 8663
imp 770 8664
all 8665
+ 5221 1320
= 8667 8
+ 61 5221
+ 8669 1383
= 8670 372
imp 8668 8671
imp 812 8672
all 8673
all 8674
+ 771 1332
+ 8676 113
= 8677 8
+ 61 8676
+ 8679 841
= 8680 372
imp 8678 8681
imp 812 8682
all 8683
all 8684
all 8685
spec 857 3964 870
spec 8686 4412 8687
spec 8675 57 8688
spec 8666 5192 8689
spec 8658 0 8690
mp 770 8691 876
+ 3815 4282
= 8693 5191
+ 3835 4292
= 8695 5253
imp 1416 8696
imp 770 8697
= 1417 8
+ 3847 1420
= 8700 807
imp 8699 8701
imp 770 8702
all 8703
+ 3857 1428
= 8705 372
imp 1426 8706
imp 812 8707
all 8708
all 8709
+ 1332 113
= 8711 8
+ 61 1332
+ 8713 841
= 8714 372
imp 8712 8715
imp 812 8716
all 8717
all 8718
all 8719
spec 857 3815 870
spec 8720 4282 8721
spec 8710 57 8722
spec 8704 5191 8723
spec 8698 8 8724
mp 770 8725 876
= 8083 5292
imp 1461 8727
imp 770 8728
= 1466 807
imp 6104 8730
imp 770 8731
all 8732
= 1474 372
imp 1471 8734
imp 812 8735
all 8736
all 8737
+ 1481 841
= 8739 372
imp 5675 8740
imp 812 8741
all 8742
all 8743
all 8744
spec 857 3814 870
spec 8745 4281 8746
spec 8738 57 8747
spec 8733 5190 8748
spec 8729 20 8749
mp 770 8750 876
mp 6098 8751 6121
mp 8694 8726 8752
mp 8651 8692 8753
= 8639 8648
+ 744 5201
= 8596 8756
+ 8756 0
= 8646 8758
imp 1088 8759
imp 8757 8760
= 8613 8
+ 8613 237
= 8763 11
imp 1815 8764
imp 8762 8765
all 8766
= 8626 8
+ 8626 20
= 8769 11
imp 281 8770
imp 8768 8771
all 8772
all 8773
spec 351 8639 662
spec 8774 113 8775
spec 8767 8648 8776
spec 8761 5377 8777
= 8596 0
+ 57 8602
+ 57 8595
= 8781 0
+ 5588 7091
+ 5596 7093
= 8784 8654
imp 5595 8785
imp 927 8786
+ 1646 7098
= 8788 807
imp 5603 8789
imp 927 8790
all 8791
+ 1654 7104
= 8793 372
imp 5610 8794
imp 946 8795
all 8796
all 8797
spec 6793 5589 6794
spec 8798 57 8799
spec 8792 3964 8800
spec 8787 0 8801
mp 927 8802 995
mp 5593 8803 5693
= 8602 7091
= 8595 0
= 8781 5697
imp 8806 8807
imp 1830 8808
= 8612 0
+ 57 8612
= 8811 11
imp 8810 8812
imp 1814 8813
all 8814
spec 1825 8602 1826
spec 8815 5588 8816
spec 8809 7091 8817
mp 5696 8818 5718
+ 5590 5379
+ 5589 5378
= 8821 5589
+ 3048 1110
= 8823 3048
+ 5597 5384
= 8825 7093
imp 8824 8826
imp 927 8827
+ 3054 1117
= 8829 8
+ 3101 1174
= 8831 807
imp 8830 8832
imp 927 8833
all 8834
+ 3063 1128
= 8836 8
+ 3108 1182
= 8838 372
imp 8837 8839
imp 946 8840
all 8841
all 8842
+ 3116 960
= 8844 372
imp 6165 8845
imp 946 8846
all 8847
all 8848
all 8849
spec 976 5589 989
spec 8850 5378 8851
spec 8843 57 8852
spec 8835 5589 8853
spec 8828 0 8854
mp 927 8855 995
+ 4744 4485
= 8857 4744
imp 7238 8858
imp 770 8859
+ 3132 1214
= 8861 807
imp 7244 8862
imp 770 8863
all 8864
+ 3139 1219
= 8866 372
imp 7251 8867
imp 812 8868
all 8869
all 8870
spec 6210 3998 6211
spec 8871 57 8872
spec 8865 4105 8873
spec 8860 8 8874
mp 770 8875 876
mp 7236 8876 7283
mp 8822 8856 8877
= 8595 6284
imp 105 8879
imp 6283 8880
= 8612 11
imp 281 8882
imp 6288 8883
all 8884
spec 6299 0 6300
spec 8885 5590 8886
spec 8881 5379 8887
mp 5695 8888 5902
mp 5478 8889 5581
subst 8806 8820 7091 8878 8890
mp 8805 8819 8891
subst 8782 8783 8648 8804 8892
spec 353 8602 662
subst 8779 8780 8648 8893 8894
mp 8755 8778 8895
mp 5479 8896 5534
subst 8647 8649 5193 8754 8897
subst 8647 5193 5180 5911 8898
mp 8644 8645 8899
intro 8900
mp 8611 8642 8901
spec 6334 0 6367
mp 6322 8903 6376
mp 6442 8904 662
mp 8607 8902 8905
mp 8601 8603 8906
intro 8907
mp 6443 8594 8908
mp 6447 8593 8909
= 10 546
imp 8911 95
all 8912
imp 8913 95
imp 8914 95
spec 343 0 662
spec 342 3692 8916
+ 5034 1
+ 8918 546
s 8919
+ 8920 0
= 8921 8919
imp 8922 95
all 8923
imp 8924 95
+ 114 1
+ 8926 3692
spec 173 8927 662
+ 5128 9
+ 8929 0
= 8930 8919
imp 8931 95
all 8932
imp 8933 95
= 8921 8929
imp 8935 95
all 8936
imp 8937 95
+ 3416 1
+ 8939 541
s 8940
+ 8941 0
+ 5147 160
= 8942 8943
imp 8944 95
all 8945
imp 8946 95
+ 8943 0
= 8948 8
imp 8949 95
all 8950
imp 8951 95
= 8942 8
imp 8953 95
all 8954
imp 8955 95
imp 8952 8956
imp 8947 8957
+ 5364 1
+ 8959 607
s 8960
+ 8961 0
= 8962 20
imp 8963 95
all 8964
imp 8965 95
= 8962 8
imp 8967 95
all 8968
imp 8969 95
imp 109 8970
imp 8966 8971
all 8972
+ 5135 185
s 8927
spec 126 8975 662
spec 8973 8974 8976
spec 8958 8927 8977
+ 8975 1
= 8979 8974
spec 8936 1 662
+ 8920 1
= 8982 0
= 0 8929
= 8929 0
+ 61 4178
+ 6049 8986
+ 6048 4178
= 8988 5192
+ 2591 1568
= 8990 750
+ 61 1568
+ 6053 8992
= 8993 5207
imp 8991 8994
imp 927 8995
+ 2598 1579
= 8997 8
+ 61 1579
+ 2818 8999
= 9000 807
imp 8998 9001
imp 927 9002
all 9003
+ 2608 1593
= 9005 8
+ 61 1593
+ 2825 9007
= 9008 372
imp 9006 9009
imp 946 9010
all 9011
all 9012
+ 2619 113
= 9014 8
+ 2833 960
= 9016 372
imp 9015 9017
imp 946 9018
all 9019
all 9020
all 9021
spec 976 6048 989
spec 9022 4178 9023
spec 9013 57 9024
spec 9004 5192 9025
spec 8996 0 9026
mp 927 9027 995
+ 6077 4115
= 9029 5253
imp 6580 9030
imp 770 9031
+ 2686 1691
= 9033 807
imp 6588 9034
imp 770 9035
all 9036
+ 2693 1699
= 9038 372
imp 6597 9039
imp 812 9040
all 9041
all 9042
+ 2701 841
= 9044 372
imp 6607 9045
imp 812 9046
all 9047
all 9048
all 9049
spec 857 6047 870
spec 9050 4104 9051
spec 9043 57 9052
spec 9037 5191 9053
spec 9032 8 9054
mp 770 9055 876
mp 6578 9056 6650
mp 8989 9028 9057
= 185 8986
= 5128 2763
+ 2763 0
= 8929 9061
imp 7607 9062
imp 9060 9063
= 5147 8
= 8943 11
imp 4094 9066
imp 9065 9067
all 9068
= 5166 8
+ 5166 20
= 9071 11
imp 281 9072
imp 9070 9073
all 9074
all 9075
spec 351 5135 662
spec 9076 185 9077
spec 9069 6049 9078
spec 9064 8986 9079
mp 6125 9080 6306
+ 5588 5379
+ 4178 5378
= 9083 4178
+ 1568 1110
= 9085 1568
+ 5596 5384
= 9087 8992
imp 9086 9088
imp 927 9089
+ 1579 1117
= 9091 8
+ 1646 1174
= 9093 807
imp 9092 9094
imp 927 9095
all 9096
+ 1593 1128
= 9098 8
+ 1654 1182
= 9100 372
imp 9099 9101
imp 946 9102
all 9103
all 9104
spec 6793 5378 6794
spec 9105 57 9106
spec 9097 4178 9107
spec 9090 0 9108
mp 927 9109 995
+ 4115 4485
= 9111 4115
imp 6803 9112
imp 1213 9113
+ 1691 1214
= 9115 1221
imp 6809 9116
imp 1213 9117
all 9118
+ 1699 1219
= 9120 372
imp 6816 9121
imp 1226 9122
all 9123
all 9124
+ 1708 841
= 9126 372
imp 5648 9127
imp 1226 9128
all 9129
all 9130
all 9131
spec 1248 4104 1249
spec 9132 3998 9133
spec 9125 1 9134
spec 9119 4104 9135
spec 9114 8 9136
mp 1213 9137 1255
mp 6801 9138 6856
mp 9084 9110 9139
= 4095 5697
imp 105 9141
imp 1830 9142
spec 1824 5588 7654
spec 9143 5379 9144
mp 5696 9145 5718
mp 5478 9146 5581
subst 7608 9082 8986 9140 9147
subst 7607 221 8986 9148 7686
mp 9059 9081 9149
subst 8985 8987 5193 9058 9150
refl 8974
law 9152
subst 8984 8974 5193 9151 9153
= 8975 5193
= 8920 751
= 8982 7029
imp 2564 9157
imp 9156 9158
= 8941 8
+ 8941 1
= 9161 11
imp 2564 9162
imp 9160 9163
all 9164
= 8961 8
+ 8961 20
= 9167 11
imp 281 9168
imp 9166 9169
all 9170
all 9171
spec 351 8975 662
spec 9172 1 9173
spec 9165 5193 9174
spec 9159 6996 9175
= 8920 0
+ 57 8927
+ 57 8919
= 9179 0
= 8927 7054
= 8919 0
= 9179 5697
imp 9182 9183
imp 1830 9184
= 8940 0
+ 57 8940
= 9187 11
imp 9186 9188
imp 1814 9189
all 9190
spec 1825 8927 1826
spec 9191 5588 9192
spec 9185 7054 9193
mp 5696 9194 5718
+ 5196 5590
+ 4412 5589
= 9197 6048
+ 5204 5597
= 9199 7056
imp 3098 9200
imp 770 9201
= 3099 8
+ 5214 3101
= 9204 807
imp 9203 9205
imp 770 9206
all 9207
+ 5224 3108
= 9209 372
imp 3107 9210
imp 812 9211
all 9212
all 9213
spec 5241 5589 5242
spec 9214 57 9215
spec 9208 6048 9216
spec 9202 0 9217
mp 770 9218 876
+ 4282 4105
= 9220 6047
+ 4292 4744
= 9222 6077
imp 3129 9223
imp 927 9224
= 3130 8
= 3133 807
imp 9226 9227
imp 927 9228
all 9229
= 3140 372
imp 3138 9231
imp 946 9232
all 9233
all 9234
spec 5280 4105 5281
spec 9235 57 9236
spec 9230 6047 9237
spec 9225 8 9238
mp 927 9239 995
= 7912 6099
imp 2106 9241
imp 927 9242
= 3167 807
imp 5449 9244
imp 927 9245
all 9246
= 3171 372
imp 2114 9248
imp 946 9249
all 9250
all 9251
spec 5319 3997 5320
spec 9252 57 9253
spec 9247 4281 9254
spec 9243 20 9255
mp 927 9256 995
mp 5444 9257 5474
mp 9221 9240 9258
mp 9198 9219 9259
= 8926 5196
= 8918 5351
= 8919 5354
imp 4853 9263
imp 9262 9264
= 8939 8
= 8940 11
imp 3200 9267
imp 9266 9268
all 9269
= 8959 8
+ 8959 20
= 9272 11
imp 281 9273
imp 9271 9274
all 9275
all 9276
spec 351 8926 662
spec 9277 3692 9278
spec 9270 5196 9279
spec 9265 5590 9280
= 8918 0
+ 5196 6996
+ 5204 6998
= 9284 5204
imp 2025 9285
imp 770 9286
+ 5214 2028
= 9288 807
imp 5389 9289
imp 770 9290
all 9291
+ 5224 2035
= 9293 372
imp 2034 9294
imp 812 9295
all 9296
all 9297
spec 5241 5378 5242
spec 9298 57 9299
spec 9292 4412 9300
spec 9287 0 9301
mp 770 9302 876
mp 5382 9303 5476
= 8918 5354
imp 2564 9305
imp 5352 9306
= 8939 11
imp 2564 9308
imp 5358 9309
all 9310
spec 5371 1 5372
spec 9311 5196 9312
spec 9307 6996 9313
mp 5350 9314 5583
mp 7026 9315 7315
subst 9282 9283 5196 9304 9316
mp 9261 9281 9317
mp 5695 9318 5902
subst 9182 9196 7054 9260 9319
mp 9181 9195 9320
subst 9180 7055 5193 7075 9321
spec 353 8927 662
subst 9177 9178 5193 9322 9323
mp 9155 9176 9324
mp 7026 9325 7315
subst 8983 6997 5193 7025 9326
subst 8983 5193 8974 9154 9327
mp 8980 8981 9328
intro 9329
mp 8938 8978 9330
+ 5128 0
= 9332 8918
imp 9333 95
all 9334
imp 9335 95
+ 5147 0
= 9337 8939
imp 9338 95
all 9339
imp 9340 95
+ 8939 8
= 8948 9342
imp 9343 95
all 9344
imp 9345 95
imp 178 9346
imp 9341 9347
+ 5166 0
= 9349 8959
imp 9350 95
all 9351
imp 9352 95
+ 9071 0
+ 8959 8
= 9354 9355
imp 9356 95
all 9357
imp 9358 95
imp 109 9359
imp 9353 9360
all 9361
+ 715 587
+ 9363 0
= 9364 113
imp 9365 95
all 9366
imp 9367 95
+ 9363 20
+ 9369 0
= 9370 136
imp 9371 95
all 9372
imp 9373 95
imp 109 9374
imp 9368 9375
all 9376
all 9377
spec 145 5135 662
spec 9378 8926 9379
spec 9362 185 9380
spec 9348 3692 9381
= 129 1
imp 9383 95
all 9384
imp 9385 95
= 8587 5034
imp 9387 95
all 9388
imp 9389 95
= 549 3416
imp 9391 95
all 9392
imp 9393 95
+ 3416 8
= 9337 9395
imp 9396 95
all 9397
imp 9398 95
imp 7379 9399
imp 9394 9400
= 7326 5364
imp 9402 95
all 9403
imp 9404 95
+ 6294 0
+ 5364 8
= 9406 9407
imp 9408 95
all 9409
imp 9410 95
imp 109 9411
imp 9405 9412
all 9413
= 7338 113
imp 9415 95
all 9416
imp 9417 95
= 7343 136
imp 9419 95
all 9420
imp 9421 95
imp 109 9422
imp 9418 9423
all 9424
all 9425
spec 145 3692 662
spec 9426 114 9427
spec 9414 113 9428
spec 9401 1 9429
= 3692 114
= 549 8
imp 9432 95
all 9433
imp 9434 95
imp 4853 9435
spec 111 3692 662
spec 9436 114 9437
= 0 5034
refl 114
law 9440
subst 9439 114 3692 662 9441
mp 9431 9438 9442
mp 9390 9430 9443
spec 7411 1 7412
mp 8581 9445 662
mp 9386 9444 9446
mp 9336 9382 9447
mp 8914 9448 662
mp 8934 9331 9449
mp 8925 8928 9450
intro 9451
mp 8915 8917 9452
mp 8591 8910 9453
intro 9454
intro 9455
gen 9456
gen 9457
gen 9458
gen 9459
spec 8586 237 9460
spec 8580 113 9461
spec 8574 20 9462
spec 8570 0 9463
mp 547 9464 662
mp 8278 9465 662
intro 9466
mp 8551 662 9467
s 607
+ 9469 0
= 9470 3677
imp 9471 95
all 9472
imp 9473 95
imp 9474 7444
imp 542 9475
s 625
+ 9477 0
= 9478 3695
imp 9479 95
all 9480
imp 9481 95
imp 9482 8367
imp 5092 9483
all 9484
+ 619 619
= 5114 9486
imp 9487 95
all 9488
imp 9489 95
= 10 619
imp 9491 95
all 9492
imp 9493 95
imp 9490 9494
imp 5098 9495
all 9496
all 9497
= 5114 3718
imp 9499 95
all 9500
imp 9501 95
imp 9502 457
imp 5105 9503
all 9504
all 9505
all 9506
imp 7379 95
imp 9508 273
spec 233 113 662
spec 9509 0 9510
+ 546 3718
+ 9512 8
s 9513
+ 9514 0
= 9515 9513
imp 9516 95
all 9517
imp 9518 95
+ 3692 3703
+ 9520 0
spec 173 9521 662
+ 5137 128
+ 9523 0
= 9524 9513
imp 9525 95
all 9526
imp 9527 95
= 9515 9523
imp 9529 95
all 9530
imp 9531 95
+ 541 3773
+ 9533 20
s 9534
+ 9535 0
+ 5150 237
= 9536 9537
imp 9538 95
all 9539
imp 9540 95
+ 9537 0
= 9542 8
imp 9543 95
all 9544
imp 9545 95
= 9536 8
imp 9547 95
all 9548
imp 9549 95
imp 9546 9550
imp 9541 9551
+ 607 557
+ 9553 113
s 9554
+ 9555 0
= 9556 20
imp 9557 95
all 9558
imp 9559 95
= 9556 8
imp 9561 95
all 9562
imp 9563 95
imp 109 9564
imp 9560 9565
all 9566
+ 5180 113
s 9521
spec 126 9569 662
spec 9567 9568 9570
spec 9552 9521 9571
+ 9569 1
= 9573 9568
spec 9530 1 662
+ 9514 1
= 9576 0
+ 61 4619
= 0 9523
= 9523 0
+ 5193 5377
+ 5192 4412
= 9582 4619
+ 750 1292
+ 745 4481
= 9584 9585
+ 5207 5383
+ 61 9585
= 9587 9588
imp 9586 9589
imp 770 9590
+ 782 1304
= 9592 8
+ 885 1375
= 9594 807
imp 9593 9595
imp 770 9596
all 9597
+ 2444 1320
= 9599 8
+ 2495 1383
= 9601 372
imp 9600 9602
imp 812 9603
all 9604
all 9605
spec 7018 4412 7019
spec 9606 57 9607
spec 9598 4619 9608
spec 9591 0 9609
mp 770 9610 876
+ 5191 4282
= 9612 3821
+ 749 1291
= 9614 4481
+ 5253 4292
= 9616 4484
imp 9615 9617
imp 770 9618
+ 773 1303
= 9620 8
+ 933 1420
= 9622 807
imp 9621 9623
imp 770 9624
all 9625
+ 794 1319
= 9627 8
+ 2530 1428
= 9629 372
imp 9628 9630
imp 812 9631
all 9632
all 9633
spec 5975 4282 5976
spec 9634 57 9635
spec 9626 3821 9636
spec 9619 8 9637
mp 770 9638 876
+ 5190 4281
= 9640 3820
+ 748 1290
= 9642 4480
+ 5292 4332
= 9644 4531
imp 9643 9645
imp 770 9646
+ 772 1302
= 9648 8
+ 1001 1465
= 9650 807
imp 9649 9651
imp 770 9652
all 9653
+ 793 1318
= 9655 8
+ 1009 1473
= 9657 372
imp 9656 9658
imp 812 9659
all 9660
all 9661
spec 6006 4281 6007
spec 9662 57 9663
spec 9654 3820 9664
spec 9647 20 9665
mp 770 9666 876
+ 1042 1506
= 9668 3920
imp 770 9669
imp 4362 9670
= 9668 3924
imp 1048 9672
imp 4362 9673
all 9674
= 9668 372
imp 1048 9676
imp 4371 9677
all 9678
all 9679
+ 1042 960
= 9681 372
imp 1059 9682
imp 4371 9683
all 9684
all 9685
all 9686
spec 4391 57 4392
spec 9687 1 9688
spec 9680 3798 9689
spec 9675 57 9690
spec 9671 113 9691
mp 4362 9692 4406
mp 770 9693 876
mp 9641 9667 9694
mp 9613 9639 9695
mp 9583 9611 9696
= 5180 5193
= 5137 751
= 9523 7029
imp 1088 9700
imp 9699 9701
= 5150 8
= 9537 11
imp 1815 9704
imp 9703 9705
all 9706
+ 5364 9469
= 9708 8
+ 9708 20
= 9710 11
imp 281 9711
imp 9709 9712
all 9713
all 9714
spec 351 5180 662
spec 9715 113 9716
spec 9707 5193 9717
spec 9702 5377 9718
mp 9698 9719 5908
mp 5479 9720 5534
subst 9580 9581 9578 9697 9721
refl 9568
law 9723
subst 9579 9568 9578 9722 9724
+ 9578 6996
+ 4619 5378
= 9727 4619
+ 9585 1110
= 9729 9585
+ 9588 6998
= 9731 9588
imp 9730 9732
imp 770 9733
+ 746 4492
+ 9735 1117
= 9736 8
+ 61 9735
+ 9738 2028
= 9739 807
imp 9737 9740
imp 770 9741
all 9742
+ 747 4504
+ 9744 1128
= 9745 8
+ 61 9744
+ 9747 2035
= 9748 372
imp 9746 9749
imp 812 9750
all 9751
all 9752
* 3798 587
+ 9754 57
+ 792 9755
+ 771 9756
+ 9757 113
= 9758 8
+ 61 9757
+ 9760 841
= 9761 372
imp 9759 9762
imp 812 9763
all 9764
all 9765
all 9766
spec 857 4619 870
spec 9767 5378 9768
spec 9753 57 9769
spec 9743 4619 9770
spec 9734 0 9771
mp 770 9772 876
= 4482 4481
= 4486 4484
imp 9774 9775
imp 770 9776
= 4496 807
imp 4494 9778
imp 770 9779
all 9780
+ 4504 799
= 9782 8
+ 4507 1219
= 9784 372
imp 9783 9785
imp 812 9786
all 9787
all 9788
+ 9756 113
= 9790 8
+ 61 9756
+ 9792 841
= 9793 372
imp 9791 9794
imp 812 9795
all 9796
all 9797
all 9798
spec 857 3821 870
spec 9799 3998 9800
spec 9789 57 9801
spec 9781 3821 9802
spec 9777 8 9803
mp 770 9804 876
= 4529 4480
= 4532 4531
imp 9806 9807
imp 770 9808
= 4540 807
imp 4538 9810
imp 770 9811
all 9812
+ 4503 798
= 9814 8
+ 4548 1010
= 9816 372
imp 9815 9817
imp 812 9818
all 9819
all 9820
+ 9755 113
= 9822 8
+ 61 9755
+ 9824 841
= 9825 372
imp 9823 9826
imp 812 9827
all 9828
all 9829
all 9830
spec 857 3820 870
spec 9831 3997 9832
spec 9821 57 9833
spec 9813 3820 9834
spec 9809 20 9835
mp 770 9836 876
spec 4567 113 4610
mp 4563 9838 4612
mp 770 9839 876
mp 4524 9837 9840
mp 4474 9805 9841
mp 9728 9773 9842
= 9569 9578
+ 744 9585
= 9514 9845
+ 9845 0
= 9576 9847
imp 2564 9848
imp 9846 9849
= 9535 8
+ 9535 1
= 9852 11
imp 2564 9853
imp 9851 9854
all 9855
= 9555 8
+ 9555 20
= 9858 11
imp 281 9859
imp 9857 9860
all 9861
all 9862
spec 351 9569 662
spec 9863 1 9864
spec 9856 9578 9865
spec 9850 6996 9866
= 9514 0
+ 57 9521
+ 57 9513
= 9870 0
+ 744 4651
+ 61 9872
+ 5588 9873
+ 4178 9872
= 9875 4619
+ 745 4659
+ 1568 9877
= 9878 9585
+ 61 9877
+ 5596 9880
= 9881 9588
imp 9879 9882
imp 927 9883
+ 746 4668
+ 1579 9885
= 9886 8
+ 61 9885
+ 1646 9888
= 9889 807
imp 9887 9890
imp 927 9891
all 9892
+ 771 4758
+ 747 9894
+ 1593 9895
= 9896 8
+ 61 9895
+ 1654 9898
= 9899 372
imp 9897 9900
imp 946 9901
all 9902
all 9903
spec 6793 9872 6794
spec 9904 57 9905
spec 9893 4619 9906
spec 9884 0 9907
mp 927 9908 995
= 4660 4481
= 4663 4484
imp 9910 9911
imp 927 9912
= 4672 807
imp 4670 9914
imp 927 9915
all 9916
+ 1592 9894
= 9918 8
+ 61 9894
+ 1699 9920
= 9921 372
imp 9919 9922
imp 946 9923
all 9924
all 9925
spec 5655 4651 5656
spec 9926 57 9927
spec 9917 3821 9928
spec 9913 8 9929
mp 927 9930 995
= 3882 4480
= 4697 4531
imp 9932 9933
imp 927 9934
= 4703 807
imp 3892 9936
imp 927 9937
all 9938
+ 1314 4758
= 9940 8
+ 61 4758
+ 1744 9942
= 9943 372
imp 9941 9944
imp 946 9945
all 9946
all 9947
spec 5682 3817 5683
spec 9948 57 9949
spec 9939 3820 9950
spec 9935 20 9951
mp 927 9952 995
spec 3923 113 3955
mp 3916 9954 3957
mp 770 9955 876
mp 3874 9953 9956
mp 4653 9931 9957
mp 9876 9909 9958
= 9521 9873
= 9513 0
= 9870 5697
imp 9961 9962
imp 1830 9963
= 9534 0
+ 57 9534
= 9966 11
imp 9965 9967
imp 1814 9968
all 9969
spec 1825 9521 1826
spec 9970 5588 9971
spec 9964 9873 9972
mp 5696 9973 5718
+ 54 9872
+ 9975 5379
+ 9872 5378
= 9977 9872
+ 9877 1110
= 9979 9877
+ 54 9877
+ 9981 5384
= 9982 9880
imp 9980 9983
imp 927 9984
+ 9885 1117
= 9986 8
+ 54 9885
+ 9988 1174
= 9989 807
imp 9987 9990
imp 927 9991
all 9992
+ 9895 1128
= 9994 8
+ 54 9895
+ 9996 1182
= 9997 372
imp 9995 9998
imp 946 9999
all 10000
all 10001
+ 9754 1
+ 792 10003
+ 771 10004
+ 10005 113
= 10006 8
+ 54 10005
+ 10008 960
= 10009 372
imp 10007 10010
imp 946 10011
all 10012
all 10013
all 10014
spec 976 9872 989
spec 10015 5378 10016
spec 10002 57 10017
spec 9993 9872 10018
spec 9985 0 10019
mp 927 10020 995
+ 4651 3998
= 10022 4651
+ 4659 762
= 10024 4659
+ 4662 4485
= 10026 4662
imp 10025 10027
imp 770 10028
+ 4668 778
= 10030 8
+ 4671 1214
= 10032 807
imp 10031 10033
imp 770 10034
all 10035
+ 9894 799
= 10037 8
+ 9920 1219
= 10039 372
imp 10038 10040
imp 812 10041
all 10042
all 10043
+ 10004 113
= 10045 8
+ 61 10004
+ 10047 841
= 10048 372
imp 10046 10049
imp 812 10050
all 10051
all 10052
all 10053
spec 857 4651 870
spec 10054 3998 10055
spec 10044 57 10056
spec 10036 4651 10057
spec 10029 8 10058
mp 770 10059 876
= 4784 3831
+ 4696 4047
= 10062 4696
imp 10061 10063
imp 770 10064
+ 4702 1002
= 10066 807
imp 4792 10067
imp 770 10068
all 10069
+ 4758 798
= 10071 8
+ 9942 1010
= 10073 372
imp 10072 10074
imp 812 10075
all 10076
all 10077
+ 10003 113
= 10079 8
+ 61 10003
+ 10081 841
= 10082 372
imp 10080 10083
imp 812 10084
all 10085
all 10086
all 10087
spec 857 3817 870
spec 10088 3997 10089
spec 10078 57 10090
spec 10070 3817 10091
spec 10065 20 10092
mp 770 10093 876
spec 4818 113 4838
mp 4563 10095 4612
mp 1213 10096 1255
mp 4779 10094 10097
mp 10023 10060 10098
mp 9978 10021 10099
= 9520 9975
+ 758 9877
= 9512 10102
+ 10102 0
= 9513 10104
imp 105 10105
imp 10103 10106
= 9533 8
= 9534 11
imp 281 10109
imp 10108 10110
all 10111
= 9553 8
+ 9553 20
= 10114 11
imp 281 10115
imp 10113 10116
all 10117
all 10118
spec 351 9520 662
spec 10119 0 10120
spec 10112 9975 10121
spec 10107 5379 10122
= 9512 0
+ 54 4845
+ 5590 10125
+ 5589 4845
= 10127 9872
+ 355 3832
+ 3048 10129
= 10130 9877
+ 54 10129
+ 5597 10132
= 10133 9981
imp 10131 10134
imp 1213 10135
+ 759 3844
+ 3054 10137
= 10138 8
+ 54 10137
+ 3101 10140
= 10141 1221
imp 10139 10142
imp 1213 10143
all 10144
+ 760 4759
+ 3063 10146
= 10147 8
+ 54 10146
+ 3108 10149
= 10150 372
imp 10148 10151
imp 1226 10152
all 10153
all 10154
spec 6172 4845 6173
spec 10155 1 10156
spec 10145 9872 10157
spec 10136 0 10158
mp 1213 10159 1255
+ 4105 3818
= 10161 4651
+ 1571 3832
= 10163 4659
+ 4744 3836
= 10165 4662
imp 10164 10166
imp 770 10167
+ 1581 3844
= 10169 8
+ 3132 3848
= 10171 807
imp 10170 10172
imp 770 10173
all 10174
+ 1595 4759
= 10176 8
+ 3139 4762
= 10178 372
imp 10177 10179
imp 812 10180
all 10181
all 10182
spec 6210 3818 6211
spec 10183 57 10184
spec 10175 4651 10185
spec 10168 8 10186
mp 770 10187 876
+ 3997 3817
= 10189 3817
+ 761 3831
= 10191 3831
+ 4150 3885
= 10193 4696
imp 10192 10194
imp 770 10195
+ 777 3843
= 10197 8
+ 1737 3893
= 10199 807
imp 10198 10200
imp 770 10201
all 10202
+ 798 4758
= 10204 8
+ 1745 4801
= 10206 372
imp 10205 10207
imp 812 10208
all 10209
all 10210
spec 6246 3817 6247
spec 10211 57 10212
spec 10203 3817 10213
spec 10196 20 10214
mp 770 10215 876
+ 1043 3918
= 10217 3918
imp 1213 10218
imp 3916 10219
= 10217 3924
imp 2148 10221
imp 3916 10222
all 10223
= 10217 372
imp 2148 10225
imp 3929 10226
all 10227
all 10228
+ 1043 3935
= 10230 372
imp 2158 10231
imp 3929 10232
all 10233
all 10234
all 10235
spec 3950 1 3951
spec 10236 1 10237
spec 10229 3798 10238
spec 10224 1 10239
spec 10220 113 10240
mp 3916 10241 3957
mp 1213 10242 1255
mp 10190 10216 10243
mp 10162 10188 10244
mp 10128 10160 10245
= 3703 10125
= 9512 6284
imp 3972 10248
imp 6283 10249
= 3773 0
= 9533 11
imp 10251 10252
imp 6288 10253
all 10254
spec 6299 3703 6300
spec 10255 5590 10256
spec 10250 10125 10257
mp 5695 10258 5902
+ 5377 5377
+ 4412 4412
= 10261 4845
+ 1292 1292
= 10263 10129
+ 5383 5383
= 10265 10132
imp 10264 10266
imp 1213 10267
+ 1304 1304
= 10269 8
+ 1375 1375
= 10271 1221
imp 10270 10272
imp 1213 10273
all 10274
+ 1320 1320
= 10276 8
+ 1383 1383
= 10278 372
imp 10277 10279
imp 1226 10280
all 10281
all 10282
+ 1392 841
= 10284 372
imp 5233 10285
imp 1226 10286
all 10287
all 10288
all 10289
spec 1248 4412 1249
spec 10290 4412 10291
spec 10283 1 10292
spec 10275 4845 10293
spec 10268 0 10294
mp 1213 10295 1255
= 4290 3832
= 4293 3836
imp 10297 10298
imp 1213 10299
= 4300 1221
imp 4299 10301
imp 1213 10302
all 10303
+ 1319 1319
= 10305 8
+ 1428 1428
= 10307 372
imp 10306 10308
imp 1226 10309
all 10310
all 10311
spec 5436 4282 5437
spec 10312 1 10313
spec 10304 3818 10314
spec 10300 8 10315
mp 1213 10316 1255
= 4330 3831
= 4333 3885
imp 10318 10319
imp 1213 10320
= 4340 1221
imp 4339 10322
imp 1213 10323
all 10324
+ 1318 1318
= 10326 8
+ 1473 1473
= 10328 372
imp 10327 10329
imp 1226 10330
all 10331
all 10332
spec 5465 4281 5466
spec 10333 1 10334
spec 10325 3817 10335
spec 10321 20 10336
mp 1213 10337 1255
spec 4366 113 4396
mp 4362 10339 4406
mp 1213 10340 1255
mp 4324 10338 10341
mp 4284 10317 10342
mp 10262 10296 10343
= 3718 5481
imp 1088 10345
imp 5480 10346
= 3773 11
imp 1815 10348
imp 3415 10349
all 10350
spec 5485 113 5486
spec 10351 5377 10352
spec 10347 5377 10353
mp 5479 10354 5534
mp 5479 10355 5534
subst 3972 10260 10125 10344 10356
mp 10247 10259 10357
subst 10124 10126 9975 10246 10358
mp 10101 10123 10359
mp 5478 10360 5581
subst 9961 9976 9873 10100 10361
mp 9960 9974 10362
subst 9871 9874 9578 9959 10363
spec 353 9521 662
subst 9868 9869 9578 10364 10365
mp 9844 9867 10366
mp 7026 10367 7315
subst 9577 9726 9578 9843 10368
subst 9577 9578 9568 9725 10369
mp 9574 9575 10370
intro 10371
mp 9532 9572 10372
= 5138 9512
imp 10374 95
all 10375
imp 10376 95
= 5155 9533
imp 10378 95
all 10379
imp 10380 95
+ 9533 8
= 9542 10382
imp 10383 95
all 10384
imp 10385 95
imp 7379 10386
imp 10381 10387
+ 9708 0
= 10389 9553
imp 10390 95
all 10391
imp 10392 95
+ 9710 0
+ 9553 8
= 10394 10395
imp 10396 95
all 10397
imp 10398 95
imp 109 10399
imp 10393 10400
all 10401
s 715
+ 6349 10403
+ 10404 0
= 10405 113
imp 10406 95
all 10407
imp 10408 95
+ 10404 20
+ 10410 0
= 10411 136
imp 10412 95
all 10413
imp 10414 95
imp 109 10415
imp 10409 10416
all 10417
all 10418
spec 145 5180 662
spec 10419 9520 10420
spec 10402 113 10421
spec 10388 0 10422
spec 6334 3703 6367
mp 6322 10424 6376
mp 9502 10425 662
mp 10377 10423 10426
mp 659 10427 662
mp 9528 10373 10428
mp 9519 9522 10429
intro 10430
mp 660 9511 10431
intro 10432
intro 10433
gen 10434
gen 10435
gen 10436
gen 10437
spec 9507 237 10438
spec 9498 113 10439
spec 9485 20 10440
spec 9476 0 10441
mp 547 10442 662
mp 561 10443 662
mp 8555 662 10444
* 237 57
+ 10446 0
= 10447 546
spec 8558 57 662
* 362 57
+ 10450 0
= 10451 541
imp 542 10452
* 587 57
+ 10454 0
= 10455 3674
imp 5092 10456
all 10457
* 601 57
+ 10459 0
= 10460 3692
imp 5098 10461
all 10462
all 10463
* 113 57
+ 10465 0
= 10466 3692
imp 5105 10467
all 10468
all 10469
all 10470
* 128 57
+ 10472 8
= 8587 10473
imp 10474 95
all 10475
imp 10476 95
+ 10473 0
= 10478 546
imp 10479 95
all 10480
imp 10481 95
+ 10446 20
+ 10483 0
= 10484 8
imp 10485 95
all 10486
imp 10487 95
= 11 10483
imp 10489 95
all 10490
imp 10491 95
= 10473 0
imp 10492 10493
imp 10488 10494
spec 206 10466 662
spec 10495 3692 10496
= 5114 10473
imp 10498 95
all 10499
imp 10500 95
imp 10501 95
spec 5125 10466 5126
+ 546 10473
s 10504
+ 10505 0
= 10506 10504
imp 10507 95
all 10508
imp 10509 95
+ 3692 10466
spec 173 10511 662
= 5138 10504
imp 10513 95
all 10514
imp 10515 95
= 10506 5137
imp 10517 95
all 10518
imp 10519 95
+ 541 10483
s 10521
+ 10522 0
= 10523 5150
imp 10524 95
all 10525
imp 10526 95
= 10523 8
imp 10528 95
all 10529
imp 10530 95
imp 5159 10531
imp 10527 10532
+ 10450 113
+ 607 10534
s 10535
+ 10536 0
= 10537 20
imp 10538 95
all 10539
imp 10540 95
= 10537 8
imp 10542 95
all 10543
imp 10544 95
imp 109 10545
imp 10541 10546
all 10547
s 10511
spec 126 10549 662
spec 10548 5180 10550
spec 10533 10511 10551
+ 10549 1
= 10553 5180
spec 10518 1 662
+ 10505 1
= 10556 0
= 10549 5193
= 10505 751
= 10556 7029
imp 2564 10560
imp 10559 10561
= 10522 8
+ 10522 1
= 10564 11
imp 2564 10565
imp 10563 10566
all 10567
= 10536 8
+ 10536 20
= 10570 11
imp 281 10571
imp 10569 10572
all 10573
all 10574
spec 351 10549 662
spec 10575 1 10576
spec 10568 5193 10577
spec 10562 6996 10578
= 10505 0
+ 57 10511
+ 57 10504
= 10582 0
= 10511 7054
= 10504 0
= 10582 5697
imp 10585 10586
imp 1830 10587
= 10521 0
+ 57 10521
= 10590 11
imp 10589 10591
imp 1814 10592
all 10593
spec 1825 10511 1826
spec 10594 5588 10595
spec 10588 7054 10596
mp 5696 10597 5718
+ 5590 5196
+ 5597 5204
= 10600 7056
imp 6144 10601
imp 927 10602
+ 3101 5214
= 10604 807
imp 6150 10605
imp 927 10606
all 10607
+ 3108 5224
= 10609 372
imp 6157 10610
imp 946 10611
all 10612
all 10613
spec 8850 4412 8851
spec 10614 57 10615
spec 10608 6048 10616
spec 10603 0 10617
mp 927 10618 995
mp 6142 10619 6281
= 10466 5196
= 10504 6284
imp 10493 10622
imp 6283 10623
= 10483 0
= 10521 11
imp 10625 10626
imp 6288 10627
all 10628
spec 6299 10466 6300
spec 10629 5590 10630
spec 10624 5196 10631
mp 5695 10632 5902
= 10465 5377
= 10472 1293
= 10473 5481
imp 105 10636
imp 10635 10637
= 10446 8
= 10483 11
imp 281 10640
imp 10639 10641
all 10642
= 10450 8
+ 10450 20
= 10645 11
imp 281 10646
imp 10644 10647
all 10648
all 10649
spec 351 10465 662
spec 10650 0 10651
spec 10643 5377 10652
spec 10638 5379 10653
= 10472 0
= 747 0
* 57 5377
* 57 4412
= 10658 4412
* 57 1
= 10660 1
* 57 1292
= 10662 1292
* 57 5383
= 10664 5383
imp 10663 10665
imp 10661 10666
* 57 1304
= 10668 8
* 57 1375
= 10670 1221
imp 10669 10671
imp 10661 10672
all 10673
= 10660 20
* 57 1320
= 10676 8
* 57 1383
= 10678 372
imp 10677 10679
imp 10675 10680
all 10681
all 10682
= 746 8
* 57 841
= 10685 372
imp 10684 10686
imp 10675 10687
all 10688
all 10689
all 10690
= 747 20
* 57 396
= 10693 372
imp 10684 10694
imp 10692 10695
all 10696
all 10697
all 10698
all 10699
spec 405 57 662
spec 10700 1 10701
spec 10691 4412 10702
spec 10683 1 10703
spec 10674 4412 10704
spec 10667 0 10705
spec 52 57 662
mp 10661 10706 10707
* 57 4282
= 10709 4282
* 57 1291
= 10711 1291
* 57 4292
= 10713 4292
imp 10712 10714
imp 10661 10715
* 57 1303
= 10717 8
* 57 1420
= 10719 1221
imp 10718 10720
imp 10661 10721
all 10722
* 57 1319
= 10724 8
* 57 1428
= 10726 372
imp 10725 10727
imp 10675 10728
all 10729
all 10730
spec 10691 4282 10702
spec 10731 1 10732
spec 10723 4282 10733
spec 10716 8 10734
mp 10661 10735 10707
* 57 4281
= 10737 4281
* 57 1290
= 10739 1290
* 57 4332
= 10741 4332
imp 10740 10742
imp 10661 10743
* 57 1302
= 10745 8
* 57 1465
= 10747 1221
imp 10746 10748
imp 10661 10749
all 10750
* 57 1318
= 10752 8
* 57 1473
= 10754 372
imp 10753 10755
imp 10675 10756
all 10757
all 10758
spec 10691 4281 10702
spec 10759 1 10760
spec 10751 4281 10761
spec 10744 20 10762
mp 10661 10763 10707
* 57 57
= 10765 57
* 57 1506
= 10767 1506
imp 10661 10768
imp 10766 10769
= 10660 8
= 10767 807
imp 10771 10772
imp 10766 10773
all 10774
= 10765 20
= 10767 372
imp 10771 10777
imp 10776 10778
all 10779
all 10780
* 57 960
= 10782 372
imp 10684 10783
imp 10776 10784
all 10785
all 10786
all 10787
spec 10700 57 10701
spec 10788 1 10789
spec 10781 57 10790
spec 10775 1 10791
spec 10770 113 10792
spec 59 57 662
mp 10766 10793 10794
mp 10661 10795 10707
mp 10738 10764 10796
mp 10710 10736 10797
mp 10659 10708 10798
= 747 61
imp 1088 10800
imp 1868 10801
= 771 65
imp 1815 10803
imp 1814 10804
all 10805
= 745 65
imp 281 10807
imp 1814 10808
all 10809
all 10810
spec 389 57 662
spec 10811 113 10812
spec 10806 57 10813
spec 10802 5377 10814
mp 1868 10815 1879
mp 5479 10816 5534
subst 10656 10657 5377 10799 10817
* 0 128
= 395 10819
spec 72 113 662
spec 10820 57 10821
subst 10655 746 5377 10818 10822
mp 10634 10654 10823
mp 5478 10824 5581
subst 10493 5380 5196 5477 10825
mp 10621 10633 10826
subst 10585 10599 7054 10620 10827
mp 10584 10598 10828
subst 10583 7055 5193 7075 10829
spec 353 10511 662
subst 10580 10581 5193 10830 10831
mp 10558 10579 10832
mp 7026 10833 7315
subst 10557 6997 5193 7025 10834
subst 10557 5193 5180 5911 10835
mp 10554 10555 10836
intro 10837
mp 10520 10552 10838
spec 6334 10466 6367
mp 6322 10840 6376
mp 10501 10841 662
mp 10516 10839 10842
mp 10510 10512 10843
intro 10844
mp 10502 10503 10845
mp 10482 10497 10846
s 10473
+ 10848 0
= 10849 546
imp 10850 95
all 10851
imp 10852 95
imp 10853 95
s 10483
+ 10855 0
= 10856 8
imp 10857 95
all 10858
imp 10859 95
imp 10860 95
imp 10861 10492
spec 343 10466 662
spec 10862 3692 10863
+ 5034 546
s 10865
+ 10866 0
= 10867 10865
imp 10868 95
all 10869
imp 10870 95
+ 114 3692
spec 173 10872 662
+ 546 10848
+ 10874 0
= 10875 10865
imp 10876 95
all 10877
imp 10878 95
= 10867 10874
imp 10880 95
all 10881
imp 10882 95
+ 3416 541
s 10884
+ 10885 0
+ 541 10855
= 10886 10887
imp 10888 95
all 10889
imp 10890 95
+ 10887 0
= 10892 8
imp 10893 95
all 10894
imp 10895 95
= 10886 8
imp 10897 95
all 10898
imp 10899 95
imp 10896 10900
imp 10891 10901
+ 5364 607
s 10903
+ 10904 0
= 10905 20
imp 10906 95
all 10907
imp 10908 95
= 10905 8
imp 10910 95
all 10911
imp 10912 95
imp 109 10913
imp 10909 10914
all 10915
s 10466
+ 3692 10917
s 10872
spec 126 10919 662
spec 10916 10918 10920
spec 10902 10872 10921
+ 10919 1
= 10923 10918
spec 10881 1 662
+ 10866 1
= 10926 0
= 0 10874
= 10874 0
+ 355 5190
+ 758 10930
+ 61 10931
+ 5590 10932
+ 5589 10931
= 10934 5192
+ 759 748
+ 355 10936
+ 3048 10937
= 10938 750
+ 61 10937
+ 5597 10940
= 10941 5207
imp 10939 10942
imp 927 10943
+ 760 772
+ 759 10945
+ 3054 10946
= 10947 8
+ 61 10946
+ 3101 10949
= 10950 807
imp 10948 10951
imp 927 10952
all 10953
+ 776 793
+ 760 10955
+ 3063 10956
= 10957 8
+ 61 10956
+ 3108 10959
= 10960 372
imp 10958 10961
imp 946 10962
all 10963
all 10964
spec 8850 10931 8851
spec 10965 57 10966
spec 10954 5192 10967
spec 10944 0 10968
mp 927 10969 995
+ 4105 10930
= 10971 5191
+ 1571 10936
= 10973 749
+ 54 10936
+ 4744 10975
= 10976 5253
imp 10974 10977
imp 770 10978
+ 1581 10945
= 10980 8
+ 54 10945
+ 3132 10982
= 10983 807
imp 10981 10984
imp 770 10985
all 10986
+ 1595 10955
= 10988 8
+ 54 10955
+ 3139 10990
= 10991 372
imp 10989 10992
imp 812 10993
all 10994
all 10995
spec 6210 10930 6211
spec 10996 57 10997
spec 10987 5191 10998
spec 10979 8 10999
mp 770 11000 876
+ 3997 5190
= 11002 5190
+ 761 748
= 11004 748
+ 4150 7545
= 11006 5292
imp 11005 11007
imp 770 11008
+ 777 772
= 11010 8
+ 1737 8133
= 11012 807
imp 11011 11013
imp 770 11014
all 11015
+ 798 793
= 11017 8
+ 54 793
+ 1745 11019
= 11020 372
imp 11018 11021
imp 812 11022
all 11023
all 11024
spec 6246 5190 6247
spec 11025 57 11026
spec 11016 5190 11027
spec 11009 20 11028
mp 770 11029 876
+ 1043 1042
= 11031 1042
imp 927 11032
imp 927 11033
= 11031 807
imp 5330 11035
imp 927 11036
all 11037
= 11031 372
imp 5330 11039
imp 946 11040
all 11041
all 11042
spec 6272 57 6273
spec 11043 57 11044
spec 11038 57 11045
spec 11034 113 11046
mp 927 11047 995
mp 927 11048 995
mp 11003 11030 11049
mp 10972 11001 11050
mp 10935 10970 11051
= 10917 10932
= 10848 0
= 10874 6284
imp 11054 11055
imp 6283 11056
= 10855 0
= 10887 11
imp 11058 11059
imp 6288 11060
all 11061
spec 6299 10917 6300
spec 11062 5590 11063
spec 11057 10932 11064
mp 5695 11065 5902
+ 57 10466
+ 57 10473
= 11068 0
+ 5588 5196
+ 4178 4412
= 11071 10931
+ 1568 1292
= 11073 10937
+ 5596 5204
= 11075 10940
imp 11074 11076
imp 927 11077
+ 1579 1304
= 11079 8
+ 1646 5214
= 11081 807
imp 11080 11082
imp 927 11083
all 11084
+ 1593 1320
= 11086 8
+ 1654 5224
= 11088 372
imp 11087 11089
imp 946 11090
all 11091
all 11092
spec 6793 4412 6794
spec 11093 57 11094
spec 11085 10931 11095
spec 11078 0 11096
mp 927 11097 995
+ 4104 4282
= 11099 10930
+ 1567 1291
= 11101 10936
+ 4115 4292
= 11103 10975
imp 11102 11104
imp 1213 11105
+ 1578 1303
= 11107 8
+ 1691 1420
= 11109 1221
imp 11108 11110
imp 1213 11111
all 11112
+ 1592 1319
= 11114 8
+ 1699 1428
= 11116 372
imp 11115 11117
imp 1226 11118
all 11119
all 11120
spec 9132 4282 9133
spec 11121 1 11122
spec 11113 10930 11123
spec 11106 8 11124
mp 1213 11125 1255
= 7708 7545
imp 1461 11127
imp 1213 11128
+ 1736 1465
= 11130 1221
imp 6104 11131
imp 1213 11132
all 11133
+ 1744 1473
= 11135 372
imp 1471 11136
imp 1226 11137
all 11138
all 11139
spec 6849 4281 6850
spec 11140 1 11141
spec 11134 5190 11142
spec 11129 20 11143
mp 1213 11144 1255
mp 6098 11145 6121
mp 11100 11126 11146
mp 11072 11098 11147
= 11068 5697
imp 10493 11149
imp 1830 11150
+ 57 10483
= 11152 11
imp 10625 11153
imp 1814 11154
all 11155
spec 1825 10466 1826
spec 11156 5588 11157
spec 11151 5196 11158
mp 5696 11159 5718
mp 10621 11160 10826
subst 11069 11070 10932 11148 11161
spec 353 10466 662
subst 11054 11067 10932 11162 11163
mp 11053 11066 11164
subst 10929 10933 5193 11052 11165
refl 10918
law 11167
subst 10928 10918 5193 11166 11168
= 10919 5193
= 10866 751
= 10926 7029
imp 2564 11172
imp 11171 11173
= 10885 8
+ 10885 1
= 11176 11
imp 2564 11177
imp 11175 11178
all 11179
= 10904 8
+ 10904 20
= 11182 11
imp 281 11183
imp 11181 11184
all 11185
all 11186
spec 351 10919 662
spec 11187 1 11188
spec 11180 5193 11189
spec 11174 6996 11190
= 10866 0
+ 57 10872
+ 57 10865
= 11194 0
= 10872 7054
= 10865 0
= 11194 5697
imp 11197 11198
imp 1830 11199
= 10884 0
+ 57 10884
= 11202 11
imp 11201 11203
imp 1814 11204
all 11205
spec 1825 10872 1826
spec 11206 5588 11207
spec 11200 7054 11208
mp 5696 11209 5718
= 10865 5354
imp 4853 11211
imp 5352 11212
= 10884 11
imp 3200 11214
imp 5358 11215
all 11216
spec 5371 3692 5372
spec 11217 5196 11218
spec 11213 5590 11219
mp 5350 11220 5583
mp 5695 11221 5902
subst 11197 9196 7054 9260 11222
mp 11196 11210 11223
subst 11195 7055 5193 7075 11224
spec 353 10872 662
subst 11192 11193 5193 11225 11226
mp 11170 11191 11227
mp 7026 11228 7315
subst 10927 6997 5193 7025 11229
subst 10927 5193 10918 11169 11230
mp 10924 10925 11231
intro 11232
mp 10883 10922 11233
= 10892 9395
imp 11235 95
all 11236
imp 11237 95
imp 10860 11238
imp 9394 11239
spec 9414 10917 9428
spec 11240 3692 11241
mp 9390 11242 9443
mp 10853 11243 662
mp 10879 11234 11244
mp 10871 10873 11245
intro 11246
mp 10854 10864 11247
mp 10477 10847 11248
intro 11249
gen 11250
gen 11251
gen 11252
gen 11253
spec 10471 237 11254
spec 10464 113 11255
spec 10458 20 11256
spec 10453 0 11257
mp 547 11258 662
mp 10448 10449 11259
intro 11260
mp 8560 10445 11261
intro 11262
intro 11263
mp 8564 9468 11264
intro 11265
mp 8567 8569 11266
intro 11267
imp 8462 8454
imp 8480 8472
all 11270
spec 219 546 662
spec 11271 237 11272
spec 11269 0 11273
mp 8453 11274 662
mp 545 11275 662
mp 547 11268 11276
intro 11277
intro 11278
mp 563 8549 11279
intro 11280
mp 554 662 662
intro 11282
intro 11283
mp 8452 662 11284
intro 11285
dne 11286
mp 554 11281 11287
intro 11288
mp 548 662 662
intro 11290
intro 11291
mp 8452 662 11292
intro 11293
dne 11294
mp 548 11289 11295
intro 11296
mp 540 662 662
intro 11298
intro 11299
mp 8515 662 11300
intro 11301
dne 11302
mp 540 11297 11303
intro 11304
mp 534 662 662
intro 11306
intro 11307
mp 8515 662 11308
intro 11309
dne 11310
mp 534 11305 11311
intro 11312
mp 8302 662 662
intro 11314
intro 11315
mp 8304 662 11316
intro 11317
dne 11318
mp 522 11319 662
mp 526 662 662
intro 11321
intro 11322
mp 8300 11320 11323
intro 11324
dne 11325
intro 11326
mp 527 11313 11327
intro 11328
intro 11329
intro 11330
intro 11331
intro 11332
intro 11333
gen 11334
gen 11335
gen 11336
gen 11337
gen 11338
gen 11339
intro 11340
imp 293 183
+ 149 0
= 11343 128
imp 11344 95
imp 457 11345
imp 11346 95
imp 11347 95
all 11348
imp 11349 95
imp 299 11350
imp 11351 95
imp 11342 11352
imp 11353 95
imp 11354 95
all 11355
= 438 237
imp 11357 95
imp 322 11358
imp 11359 95
imp 11360 95
all 11361
imp 11362 95
imp 479 11363
imp 11364 95
imp 475 11365
imp 11366 95
imp 11367 95
all 11368
imp 11369 95
spec 487 20 662
spec 11370 8 11371
= 28 128
imp 11373 95
all 11374
imp 11375 95
+ 8 76
= 11377 113
spec 11374 76 662
+ 20 149
= 11380 0
imp 8581 452
= 221 128
imp 11383 95
all 11384
imp 11385 95
= 148 237
imp 11387 95
imp 273 11388
imp 11389 95
imp 11390 95
all 11391
imp 11392 95
imp 11386 11393
imp 11394 95
imp 11382 11395
imp 11396 95
= 0 128
imp 8581 11398
+ 395 8
= 11400 237
imp 11401 95
all 11402
imp 11403 95
imp 11404 95
imp 457 11405
imp 11406 95
imp 11386 11407
imp 11408 95
imp 11399 11409
imp 11410 95
imp 11411 11344
imp 11397 11412
= 128 1
imp 11414 452
= 221 237
imp 11416 95
all 11417
imp 11418 95
* 237 20
+ 11420 0
= 11421 362
imp 11422 95
imp 8555 11423
imp 11424 95
imp 11425 95
all 11426
imp 11427 95
imp 11419 11428
imp 11429 95
imp 11415 11430
imp 11431 95
= 0 237
imp 11414 11433
+ 369 8
= 11435 362
imp 11436 95
all 11437
imp 11438 95
imp 11439 95
imp 273 11440
imp 11441 95
imp 11419 11442
imp 11443 95
imp 11434 11444
imp 11445 95
imp 11446 276
imp 11432 11447
all 11448
= 458 587
imp 11450 95
imp 457 11451
imp 11452 95
imp 11453 95
all 11454
imp 11455 95
imp 299 11456
imp 11457 95
imp 453 11458
imp 11459 95
= 0 362
imp 293 11461
= 323 587
imp 11463 95
all 11464
imp 11465 95
imp 11466 95
imp 322 11467
imp 11468 95
imp 299 11469
imp 11470 95
imp 11462 11471
imp 11472 95
= 438 362
imp 11473 11474
imp 11460 11475
all 11476
all 11477
spec 500 113 662
spec 11478 20 11479
spec 11449 0 11480
spec 11413 8 11481
mp 11354 11482 662
mp 316 11483 662
* 0 20
+ 11485 8
+ 149 20
= 0 11487
= 11487 45
* 0 113
= 304 11490
spec 72 20 662
spec 11491 0 11492
refl 372
law 11494
subst 11489 76 11485 11493 11495
subst 11488 372 11486 11496 11495
+ 8 11485
= 28 45
spec 18 8 662
spec 11499 11485 11500
= 11380 28
refl 11377
law 11503
subst 11502 76 11485 11493 11504
subst 11381 11498 11486 11501 11505
subst 11381 11486 372 11497 11506
subst 11381 372 113 11484 11507
mp 11378 11379 11508
intro 11509
mp 11376 662 11510
intro 11511
gen 11512
mp 11356 11372 11513
intro 11514
dne 11515
intro 11516
gen 11517
gen 11518
gen 11519
mp 518 11341 11520
intro 11521
imp 293 95
imp 8581 293
+ 264 0
= 11525 237
imp 11526 95
imp 273 11527
imp 11528 95
imp 11529 95
all 11530
imp 11531 95
imp 11386 11532
imp 11533 95
imp 11524 11534
imp 11535 95
imp 11411 462
imp 11536 11537
imp 11386 11538
imp 11446 279
imp 11432 11540
imp 11419 11541
all 11542
imp 11474 95
imp 322 11544
imp 11545 95
imp 11473 11546
imp 11460 11547
imp 299 11548
all 11549
all 11550
spec 494 113 662
spec 11551 20 11552
spec 11543 8 11553
spec 11539 0 11554
= 1 20
imp 11556 95
= 5 113
imp 11558 95
all 11559
imp 11560 95
imp 2564 95
imp 11562 225
imp 103 11563
spec 202 1 662
spec 11564 20 11565
spec 103 20 662
mp 11561 11566 11567
subst 183 1 20 662 3468
mp 293 662 11569
intro 11570
mp 11557 11568 11571
mp 299 11555 11572
mp 469 11573 662
mp 334 11574 662
mp 439 662 662
intro 11576
intro 11577
mp 441 11575 11578
intro 11579
dne 11580
mp 439 662 11581
intro 11582
+ 383 8
= 11584 0
mp 318 662 662
intro 11586
intro 11587
mp 333 662 11588
intro 11589
dne 11590
mp 293 11591 662
spec 6 0 662
= 11584 16
= 383 0
= 383 11485
refl 75
law 11597
subst 11596 20 1 662 11598
subst 11595 758 1 1945 11599
refl 438
law 11601
subst 11594 75 1 11600 11602
subst 11585 5 0 11593 11603
subst 11585 0 113 11592 11604
mp 439 662 11605
intro 11606
mp 11523 11583 11607
intro 11608
dne 11609
intro 11610
intro 11611
gen 11612
gen 11613
gen 11614
gen 11615
mp 501 11522 11616
intro 11617
mp 466 662 662
intro 11619
intro 11620
mp 468 662 11621
intro 11622
dne 11623
mp 299 11624 662
= 161 128
imp 11626 95
all 11627
imp 11628 95
= 11584 128
imp 11630 95
imp 11629 11631
imp 11632 95
+ 395 20
= 11634 237
imp 11635 95
all 11636
imp 11637 95
imp 11638 95
imp 11629 11639
imp 11640 95
imp 263 11636
imp 11642 95
+ 391 0
= 11644 362
imp 11645 95
imp 8555 11646
imp 11647 95
= 8 20
imp 11649 95
imp 1082 11650
+ 264 8
= 11652 237
imp 11653 95
imp 612 11654
imp 11655 95
= 259 362
imp 11657 95
all 11658
imp 11659 95
+ 391 20
= 11661 362
imp 11662 95
imp 11660 11663
imp 11664 95
* 237 8
+ 11666 0
= 11667 362
imp 11668 95
imp 8555 11669
imp 11670 95
imp 3410 282
imp 11672 95
imp 11671 11673
imp 11665 11674
= 236 587
imp 11676 95
all 11677
imp 11678 95
* 362 237
+ 11680 113
= 11681 587
imp 11682 95
imp 11679 11683
imp 11684 95
* 362 8
+ 11686 0
= 11687 587
imp 11688 95
imp 7444 11689
imp 11690 95
imp 1082 95
imp 3415 11692
imp 11693 95
imp 11691 11694
imp 11685 11695
all 11696
= 259 601
imp 11698 95
all 11699
imp 11700 95
* 587 362
+ 11702 20
= 11703 601
imp 11704 95
imp 11701 11705
imp 11706 95
* 587 8
+ 11708 0
= 11709 601
imp 11710 95
imp 8367 11711
imp 11712 95
imp 2185 282
imp 11714 95
imp 11713 11715
imp 11707 11716
all 11717
all 11718
= 259 619
imp 11720 95
all 11721
imp 11722 95
* 601 113
+ 11724 20
= 11725 619
imp 11726 95
imp 11723 11727
imp 11728 95
* 601 8
+ 11730 0
= 11731 619
imp 11732 95
imp 9494 11733
imp 11734 95
imp 11735 284
imp 11729 11736
all 11737
all 11738
all 11739
= 265 632
imp 11741 95
imp 263 11742
imp 11743 95
= 275 632
imp 11745 95
imp 273 11746
imp 11747 95
imp 11748 284
imp 11744 11749
all 11750
all 11751
all 11752
all 11753
spec 291 237 662
spec 11754 128 11755
spec 11740 113 11756
spec 11719 8 11757
spec 11697 0 11758
spec 11675 20 11759
mp 11656 11760 662
mp 11643 11761 662
mp 11649 662 662
intro 11763
intro 11764
mp 11651 11762 11765
intro 11766
dne 11767
subst 11648 8 20 11768 662
intro 11769
mp 263 662 662
mp 11635 11771 662
intro 11772
mp 11643 11770 11773
mp 269 662 11774
intro 11775
gen 11776
mp 11637 662 11777
intro 11778
dne 11779
intro 11780
mp 11638 662 662
intro 11782
intro 11783
mp 11640 662 11784
intro 11785
dne 11786
mp 11638 11781 11787
intro 11788
mp 11629 662 662
intro 11790
intro 11791
mp 11640 662 11792
intro 11793
dne 11794
mp 11629 11789 11795
intro 11796
= 8 128
imp 8581 11798
imp 11386 11641
imp 11800 95
imp 11799 11801
mp 11800 662 662
intro 11803
intro 11804
mp 11802 662 11805
intro 11806
dne 11807
mp 11386 11808 662
mp 11641 11797 11809
intro 11810
mp 459 662 662
intro 11812
intro 11813
mp 461 662 11814
intro 11815
dne 11816
mp 459 11811 11817
intro 11818
mp 457 662 662
intro 11820
intro 11821
mp 461 662 11822
intro 11823
dne 11824
mp 457 11819 11825
intro 11826
mp 462 11827 662
mp 11633 662 11828
intro 11829
gen 11830
mp 464 11625 11831
intro 11832
dne 11833
intro 11834
intro 11835
intro 11836
gen 11837
gen 11838
gen 11839
gen 11840
mp 495 11618 11841
intro 11842
= 438 128
imp 11844 95
imp 322 11845
imp 11846 95
imp 11847 95
all 11848
imp 11849 95
imp 11850 95
all 11851
imp 11852 95
imp 225 11853
spec 450 8 662
spec 11854 0 11855
spec 11564 0 11565
spec 103 0 662
mp 103 11857 11858
subst 183 1 0 662 3468
mp 183 662 11860
intro 11861
mp 11562 11859 11862
mp 225 11856 11863
imp 11356 95
imp 8581 183
imp 279 95
all 11867
imp 11868 95
imp 11386 11869
imp 11870 95
imp 11866 11871
imp 11872 95
imp 11873 95
all 11874
imp 11875 95
spec 11874 8 662
imp 462 11536
imp 279 11432
all 11879
imp 11546 11460
all 11881
all 11882
spec 473 113 662
spec 11883 20 11884
spec 11880 8 11885
spec 11878 0 11886
mp 442 11887 662
mp 469 11877 11888
intro 11889
mp 11876 662 11890
intro 11891
gen 11892
mp 444 662 11893
intro 11894
dne 11895
mp 11865 662 11896
intro 11897
gen 11898
mp 447 11864 11899
intro 11900
dne 11901
mp 486 662 11902
intro 11903
imp 183 3462
* 8 1
+ 11906 0
= 11907 20
imp 11908 95
imp 231 11909
imp 11910 95
imp 11911 95
all 11912
imp 11913 95
imp 225 11914
imp 11915 95
imp 11905 11916
imp 11917 95
spec 484 1 662
intro 3468
mp 11905 662 11920
imp 225 11562
spec 181 1 662
spec 11922 0 11923
mp 225 11924 662
= 0 8
refl 0
law 11927
subst 11926 0 1 662 11928
mp 2564 11925 11929
intro 11930
dne 11931
intro 11932
mp 11915 11921 11933
intro 11934
mp 11918 11919 11935
intro 11936
mp 486 662 11937
intro 11938
mp 184 11904 11939
intro 11940
dne 11941
gen 11942
gen 11943
mp 488 11843 11944
intro 11945
spec 11922 20 11923
= 221 160
imp 11948 95
all 11949
imp 11950 95
imp 178 225
imp 11951 11952
imp 109 225
imp 479 11954
all 11955
spec 126 57 662
spec 11956 185 11957
spec 11953 20 11958
imp 103 418
spec 167 1 662
spec 11960 0 11961
mp 103 11962 11858
mp 418 11959 11963
mp 322 662 662
intro 11965
intro 11966
mp 441 662 11967
intro 11968
dne 11969
mp 322 11964 11970
mp 299 11947 11971
refl 20
law 11973
subst 317 20 1 662 11974
mp 11556 11972 11975
intro 11976
dne 11977
intro 11978
mp 453 662 11979
spec 463 0 662
mp 442 11981 662
intro 11982
intro 11983
mp 466 11980 11984
intro 11985
intro 11986
gen 11987
gen 11988
gen 11989
gen 11990
mp 474 11946 11991
intro 11992
spec 226 0 662
mp 225 11994 662
imp 11350 95
all 11996
imp 11997 95
imp 11363 95
all 11999
imp 12000 95
refl 8
law 12002
subst 502 8 185 662 12003
= 10 160
imp 12005 95
all 12006
imp 12007 95
* 160 0
+ 12009 8
= 12010 128
imp 12011 95
all 12012
imp 12013 95
imp 12014 95
imp 12008 12015
imp 12016 95
imp 12017 95
all 12018
spec 436 0 662
spec 435 20 12020
= 10 235
imp 12022 95
all 12023
imp 12024 95
* 258 8
+ 12026 0
= 12027 237
imp 12028 95
imp 12025 12029
imp 12030 95
imp 12031 95
all 12032
imp 12033 95
imp 12034 95
all 12035
imp 12036 95
= 10 238
imp 12038 95
all 12039
imp 12040 95
+ 243 0
= 12042 362
imp 12043 95
imp 12041 12044
imp 12045 95
imp 12046 95
all 12047
imp 12048 95
imp 12049 95
all 12050
imp 12051 95
spec 12050 0 662
= 161 258
imp 12054 95
all 12055
imp 12056 95
imp 12057 12012
imp 12058 95
spec 12032 8 662
mp 12057 662 662
mp 12011 12061 662
intro 12062
mp 12059 12060 12063
intro 12064
mp 12034 12053 12065
intro 12066
mp 12052 662 12067
intro 12068
gen 12069
mp 12013 662 12070
intro 12071
dne 12072
intro 12073
mp 12014 662 662
intro 12075
intro 12076
mp 12016 662 12077
intro 12078
dne 12079
mp 12014 12074 12080
intro 12081
mp 12008 662 662
intro 12083
intro 12084
mp 12016 662 12085
intro 12086
dne 12087
mp 12008 12082 12088
intro 12089
mp 12017 12090 662
mp 12037 662 12091
intro 12092
gen 12093
mp 12019 12021 12094
intro 12095
dne 12096
subst 12001 185 8 12004 12097
mp 11998 662 12098
intro 12099
gen 12100
mp 188 11995 12101
intro 12102
dne 12103
intro 12104
gen 12105
gen 12106
mp 451 11993 12107
intro 12108
= 425 160
imp 12110 95
all 12111
imp 12112 95
imp 12113 95
imp 423 12114
imp 12115 95
imp 12116 95
all 12117
imp 12118 95
imp 435 12119
all 12120
= 12010 1
imp 12122 95
all 12123
imp 12124 95
imp 12125 95
imp 12008 12126
imp 12127 95
imp 12128 95
all 12129
imp 12130 95
ind 435
+ 64 1
= 12133 1
imp 12134 95
all 12135
imp 12136 95
imp 12137 95
imp 418 12138
imp 12139 95
spec 12129 1 662
spec 418 0 662
mp 418 662 12142
* 185 1
+ 12144 1
= 12145 1
spec 12135 1 662
* 9 1
+ 12148 1
= 12149 0
mul0 185
law 12151
add0 12144
law 12153
subst 12150 12144 1 12152 12154
mp 12146 12147 12155
intro 12156
mp 12137 12143 12157
intro 12158
mp 12140 12141 12159
intro 12160
mp 12131 12132 12161
+ 246 8
= 12163 258
imp 12164 95
all 12165
imp 12166 95
imp 12167 95
imp 12025 12168
imp 12169 95
imp 12170 95
all 12171
imp 12172 95
mp 429 662 662
intro 12174
intro 12175
mp 431 662 12176
intro 12177
dne 12178
* 238 0
+ 12180 8
= 12181 235
imp 12182 95
all 12183
imp 12184 95
imp 12185 95
imp 12041 12186
imp 12187 95
imp 12188 95
all 12189
imp 12190 95
= 9 258
imp 12192 95
s 160
+ 12194 0
= 12195 235
imp 12196 95
all 12197
imp 12198 95
+ 246 160
= 12200 258
imp 12201 95
all 12202
imp 12203 95
imp 12204 95
imp 12199 12205
imp 12206 95
spec 12189 9 662
= 161 235
imp 12209 95
all 12210
imp 12211 95
imp 4094 95
s 258
+ 12214 0
= 12215 8
imp 12216 95
all 12217
imp 12218 95
imp 12213 12219
imp 7451 12220
spec 202 9 662
spec 12221 258 12222
mp 12212 12223 662
mp 12193 12224 662
mp 12199 662 12225
+ 424 9
= 12227 160
spec 12202 0 662
+ 243 160
= 12230 0
s 425
+ 243 20
s 12233
= 12234 185
refl 12232
law 12236
subst 12235 425 20 662 12237
addS 424 8
law 12239
subst 12231 12232 160 12238 12240
mp 12228 12229 12241
intro 12242
mp 12204 12226 12243
intro 12244
mp 12207 12208 12245
intro 12246
mp 12191 662 12247
intro 12248
= 221 235
imp 12250 95
all 12251
imp 12252 95
+ 246 1
= 12254 258
imp 12255 95
all 12256
imp 12257 95
imp 12258 95
imp 12253 12259
imp 12260 95
spec 12189 1 662
spec 418 113 662
mp 12253 662 12263
* 258 185
+ 12265 1
= 12266 160
spec 12256 185 662
* 235 9
+ 12269 1
= 12270 0
+ 424 258
+ 243 235
= 12273 0
+ 70 0
+ 70 160
= 12275 12276
= 0 235
= 0 160
refl 9
law 12280
subst 12279 9 258 662 12281
refl 258
law 12283
subst 12278 258 9 12282 12284
+ 64 9
refl 12286
law 12287
subst 12277 9 258 12285 12288
subst 12274 12227 160 12241 12289
mulS 258 0
law 12291
add0 12265
law 12293
subst 12271 12265 12272 12292 12294
subst 12271 12272 160 12290 12295
mp 12267 12268 12296
intro 12297
mp 12258 12264 12298
intro 12299
mp 12261 12262 12300
intro 12301
mp 12191 662 12302
intro 12303
mp 12193 12249 12304
intro 12305
dne 12306
mp 12191 662 12307
intro 12308
gen 12309
mp 428 12179 12310
intro 12311
dne 12312
intro 12313
mp 423 662 662
intro 12315
intro 12316
mp 431 662 12317
intro 12318
dne 12319
mp 423 12314 12320
mp 12173 662 12321
intro 12322
gen 12323
mp 434 662 12324
intro 12325
dne 12326
intro 12327
gen 12328
mp 12121 12162 12329
gen 12330
mp 437 12109 12331
intro 12332
gen 11963
mp 419 12333 12334
intro 12335
= 16 20
spec 408 8 662
mp 212 662 662
intro 12339
intro 12340
mp 215 662 12341
intro 12342
dne 12343
= 11 128
imp 12345 95
all 12346
imp 12347 95
imp 660 12348
spec 198 20 662
spec 12349 8 12350
mp 655 12351 662
mp 211 12344 12352
spec 18 0 662
spec 17 8 12354
subst 4847 11 20 12353 12355
mp 12337 12338 12356
intro 12357
mp 410 662 12358
intro 12359
mp 213 662 662
intro 12361
intro 12362
mp 215 662 12363
intro 12364
dne 12365
mp 118 12366 662
subst 11926 0 1 12367 11928
subst 12348 1 0 12368 11567
mp 410 662 12369
intro 12370
mp 655 12360 12371
intro 12372
dne 12373
intro 12374
gen 12375
gen 12376
gen 12377
mp 414 12336 12378
intro 12379
+ 11666 128
* 362 12381
= 12382 0
* 391 0
+ 12384 393
* 11680 8
* 362 128
+ 12386 12387
= 12388 0
+ 76 393
+ 149 12387
= 12391 11343
refl 12390
law 12393
subst 12392 393 8 662 12394
+ 70 12387
= 12388 12396
refl 12385
law 12398
subst 12397 391 20 662 12399
subst 12389 12390 372 12395 12400
* 128 237
* 0 12402
* 113 237
+ 12403 12404
= 0 12388
+ 12403 393
* 237 362
* 8 12408
+ 12409 12387
+ 12409 0
= 12410 12411
* 0 362
= 367 12413
spec 72 237 662
spec 12414 113 12415
refl 12407
law 12417
subst 12412 393 12404 12416 12418
+ 0 12387
= 12388 12420
= 12386 0
* 12402 0
* 12408 8
= 12424 0
* 0 237
* 128 12426
* 8 362
* 237 12428
= 12429 0
* 10819 237
* 8 237
* 12432 0
* 8 369
= 12433 12434
spec 92 0 662
spec 91 128 12436
spec 12435 237 12437
* 395 237
* 11666 362
= 12440 12413
= 369 12426
spec 72 128 662
spec 12442 0 12443
refl 12439
law 12445
subst 12441 395 10819 12444 12446
= 0 12440
* 11666 0
* 237 65
= 12449 12450
* 11686 0
* 362 65
= 12452 12453
all 12454
spec 92 128 662
spec 12455 0 12456
spec 12451 237 12457
subst 12448 12439 12427 12458 12446
subst 12430 12439 12431 12447 12459
subst 12430 12431 12403 12438 12460
* 128 369
* 237 11686
= 12463 369
spec 12414 0 12415
refl 12462
law 12466
subst 12464 369 12426 12465 12467
* 12408 0
* 237 367
= 12469 12470
spec 12455 237 12456
spec 12471 0 12472
subst 12425 12462 12427 12468 12473
subst 12425 12427 12403 12461 12474
= 12386 70
spec 12414 128 12415
refl 12384
law 12478
subst 12476 391 12402 12477 12479
subst 12422 12423 12403 12475 12480
subst 12421 12384 12403 12481 12399
subst 12389 12407 12405 12419 12482
subst 12406 12385 12405 12483 12399
+ 10819 113
* 237 12485
+ 12432 128
* 362 12487
= 12488 0
* 237 10819
+ 12490 393
* 362 12432
+ 12492 12387
= 12493 0
= 12493 12420
= 12492 0
* 0 391
* 8 11680
= 12498 65
refl 12497
law 12500
subst 12499 391 12402 12477 12501
* 12426 128
* 12428 0
* 8 367
= 12504 12505
spec 91 237 12436
spec 12506 128 12507
* 369 128
* 11686 237
= 12510 12426
refl 12509
law 12512
subst 12511 369 12426 12465 12513
= 0 12510
* 11708 0
* 587 65
= 12516 12517
all 12518
spec 92 237 662
spec 12519 0 12520
spec 12454 128 12521
subst 12515 12509 12490 12522 12513
subst 12496 12509 12503 12514 12523
subst 12496 12503 12497 12508 12524
subst 12496 12497 12403 12502 12525
refl 12491
law 12527
subst 12495 12490 12403 12526 12528
subst 12494 12407 12405 12419 12529
+ 12432 0
* 362 12531
+ 12492 367
= 12532 12533
* 587 11
+ 11708 8313
= 12535 12536
all 12537
spec 80 237 662
spec 12538 10819 12539
spec 12534 113 12540
subst 12489 12491 12405 12530 12541
= 12382 367
+ 0 128
= 12381 12544
refl 396
law 12546
subst 12545 395 10819 12444 12547
refl 397
law 12549
subst 12543 396 12485 12548 12550
subst 12383 12486 12405 12542 12551
subst 12383 12405 12385 12484 12552
subst 12383 12385 372 12401 12553
intro 12554
intro 12555
gen 12556
gen 12557
gen 12558
gen 12559
gen 12560
gen 12561
mp 406 12380 12562
intro 12563
= 264 0
* 8 20
* 20 113
= 12567 76
refl 12566
law 12569
subst 12568 20 0 662 12570
= 264 11490
refl 383
law 12573
subst 12572 113 8 662 12574
subst 12565 12566 65 12571 12575
intro 12576
intro 12577
gen 12578
gen 12579
gen 12580
gen 12581
mp 390 12564 12582
intro 12583
+ 11708 237
+ 11686 128
+ 12585 12586
= 12587 0
* 363 0
+ 12589 365
+ 587 362
* 12591 8
+ 237 128
+ 12592 12593
= 12594 0
+ 76 365
+ 149 12593
= 12597 11343
refl 12596
law 12599
subst 12598 365 8 662 12600
+ 70 12593
= 12594 12602
refl 12590
law 12604
subst 12603 363 20 662 12605
subst 12595 12596 372 12601 12606
+ 12413 541
+ 12426 12608
= 0 12594
+ 12426 12413
+ 12611 541
* 8 587
+ 12428 12613
+ 12614 0
+ 12613 0
+ 12428 12616
= 12615 12617
* 20 587
+ 12619 8
+ 12620 0
+ 12619 11
= 12621 12622
all 12623
spec 26 12426 662
spec 12624 12413 12625
spec 12618 541 12626
+ 12611 365
+ 12614 12593
= 12629 12615
+ 0 237
= 528 12631
spec 18 128 662
spec 12632 113 12633
refl 12628
law 12635
subst 12630 365 541 12634 12636
+ 0 12593
= 12594 12638
= 12592 0
* 715 0
* 7352 8
= 12642 0
+ 369 367
+ 11686 11708
= 12645 0
+ 12426 367
+ 12428 11708
+ 12428 0
= 12648 12649
* 0 587
= 8313 12651
spec 72 362 662
spec 12652 0 12653
refl 12647
law 12655
subst 12650 367 12413 12654 12656
+ 0 11708
= 12645 12658
refl 12644
law 12660
subst 12659 369 12426 12465 12661
subst 12646 12647 12611 12657 12662
* 7352 0
+ 367 8313
= 12664 12665
* 3609 0
+ 8313 65
= 12667 12668
all 12669
spec 86 237 662
spec 12670 362 12671
spec 12666 0 12672
subst 12643 12644 12611 12663 12673
= 12592 70
+ 0 587
= 606 12676
spec 18 362 662
spec 12677 237 12678
refl 12589
law 12680
subst 12675 363 715 12679 12681
subst 12640 12641 12611 12674 12682
subst 12639 12589 12611 12683 12605
subst 12595 12628 12612 12637 12684
subst 12595 12612 12609 12627 12685
subst 12610 12590 12609 12686 12605
+ 12413 128
+ 12426 113
+ 12688 12689
+ 12613 237
+ 12428 128
+ 12691 12692
= 12693 0
+ 12426 541
+ 12413 12695
+ 12613 12649
= 12697 12617
* 20 601
+ 12699 11
+ 12699 0
+ 8 12701
= 12700 12702
all 12703
spec 37 12413 662
spec 12704 12426 12705
spec 12698 541 12706
+ 128 12689
+ 12413 12708
+ 237 12692
+ 12613 12710
= 12711 12616
= 12710 0
+ 12426 365
+ 12428 12593
= 12715 12649
refl 12714
law 12717
subst 12716 365 541 12634 12718
+ 237 12649
+ 12428 528
= 12720 12721
+ 362 11
+ 8 535
= 12723 12724
all 12725
spec 37 128 662
spec 12726 12426 12727
spec 12722 113 12728
subst 12713 12714 12695 12719 12729
refl 12709
law 12731
subst 12712 12708 12695 12730 12732
+ 12691 0
+ 12613 528
= 12734 12735
+ 12699 8
+ 12737 0
= 12738 12700
all 12739
spec 26 12413 662
spec 12740 128 12741
spec 12736 12689 12742
subst 12694 12709 12696 12733 12743
subst 12694 12696 12609 12707 12744
+ 12688 370
+ 12691 12586
= 12747 12734
= 12586 12544
refl 370
law 12750
subst 12749 369 12426 12465 12751
refl 12746
law 12753
subst 12748 370 12689 12752 12754
+ 0 12586
= 12587 12756
= 12585 12631
refl 368
law 12759
subst 12758 367 12413 12654 12760
refl 371
law 12762
subst 12757 368 12688 12761 12763
subst 12588 12746 12690 12755 12764
subst 12588 12690 12609 12745 12765
subst 12588 12609 12590 12687 12766
subst 12588 12590 372 12607 12767
intro 12768
intro 12769
gen 12770
gen 12771
gen 12772
gen 12773
gen 12774
gen 12775
gen 12776
mp 382 12584 12777
intro 12778
+ 759 8
= 0 12780
= 12780 0
= 12780 16
refl 356
law 12784
subst 12783 355 1 1934 12785
subst 12782 5 0 11593 12786
subst 12781 356 0 12787 12785
subst 281 0 356 12788 662
intro 12789
gen 12790
gen 12791
gen 12792
mp 361 12779 12793
intro 12794
+ 0 57
spec 17 57 12354
+ 8 57
= 0 12798
= 12798 0
s 2
= 8062 185
refl 12801
law 12803
subst 12802 2 0 2277 12804
addS 0 1
law 12806
subst 12800 12801 185 12805 12807
refl 12796
law 12809
subst 12799 12796 185 12808 12810
subst 7607 12796 221 12797 12811
gen 12812
mp 354 12795 12813
intro 12814
= 365 0
= 546 28
refl 3692
law 12818
subst 12817 20 0 662 12819
+ 0 113
= 365 12821
refl 345
law 12823
subst 12822 113 8 662 12824
subst 12816 3692 11 12820 12825
intro 12826
intro 12827
gen 12828
gen 12829
gen 12830
gen 12831
mp 352 12815 12832
intro 12833
imp 196 95
spec 233 0 662
spec 232 8 12836
mp 12835 12837 662
mp 178 662 12838
intro 12839
dne 12840
intro 12841
gen 12842
gen 12843
mp 344 12834 12844
intro 12845
imp 595 307
imp 12847 95
= 113 20
imp 12849 95
imp 105 12850
+ 274 113
= 12852 237
imp 12853 95
imp 647 12854
imp 12855 95
+ 11420 128
= 12857 362
imp 12858 95
imp 3591 12859
imp 12860 95
imp 1088 95
imp 40 12862
imp 12863 95
imp 11671 12864
imp 12861 12865
* 362 113
+ 12867 237
= 12868 587
imp 12869 95
imp 3607 12870
imp 12871 95
imp 1815 95
imp 280 12873
imp 12874 95
imp 11691 12875
imp 12872 12876
all 12877
* 587 128
+ 12879 20
= 12880 601
imp 12881 95
imp 11701 12882
imp 12883 95
imp 11713 11673
imp 12884 12885
all 12886
all 12887
spec 11740 8 11756
spec 12888 113 12889
spec 12878 0 12890
spec 12866 20 12891
mp 12856 12892 662
mp 11643 12893 662
mp 12849 662 662
intro 12895
intro 12896
mp 12851 12894 12897
intro 12898
dne 12899
intro 12900
mp 11643 12901 11773
mp 12849 662 12902
intro 12903
gen 12904
mp 11637 662 12905
intro 12906
dne 12907
intro 12908
mp 11638 12909 11787
intro 12910
mp 11629 12911 11795
intro 12912
= 1 113
imp 12914 95
= 5 128
imp 12916 95
all 12917
imp 12918 95
spec 11564 113 11565
spec 103 113 662
mp 12919 12920 12921
subst 183 1 113 662 3468
mp 8581 662 12923
intro 12924
mp 12915 12922 12925
mp 11386 11808 12926
mp 11641 12913 12927
intro 12928
mp 595 662 662
mp 306 12930 662
intro 12931
mp 12848 12929 12932
mp 40 662 12933
intro 12934
gen 12935
mp 308 662 12936
intro 12937
dne 12938
intro 12939
mp 309 662 662
intro 12941
intro 12942
mp 311 662 12943
intro 12944
dne 12945
mp 309 12940 12946
intro 12947
mp 303 662 662
intro 12949
intro 12950
mp 311 662 12951
intro 12952
dne 12953
mp 303 12948 12954
intro 12955
mp 313 662 662
intro 12957
intro 12958
mp 315 662 12959
intro 12960
dne 12961
mp 299 12962 11572
mp 312 12956 12963
mp 105 662 12964
intro 12965
subst 11926 0 113 11592 11928
mp 295 662 662
intro 12968
intro 12969
mp 315 662 12970
intro 12971
dne 12972
mp 293 12973 662
subst 281 113 0 12967 12974
mp 105 662 12975
intro 12976
mp 11523 12966 12977
intro 12978
dne 12979
intro 12980
intro 12981
gen 12982
gen 12983
gen 12984
gen 12985
mp 340 12846 12986
intro 12987
= 237 185
imp 12989 95
all 12990
spec 226 128 662
= 221 258
imp 12993 95
all 12994
imp 12995 95
= 236 8
imp 12997 95
all 12998
imp 12999 95
imp 13000 225
imp 12253 13001
spec 11956 160 11957
spec 13002 128 13003
spec 11960 20 11961
mp 11561 13005 11567
mp 12996 13004 13006
intro 11771
intro 13008
mp 268 662 13009
intro 13010
dne 13011
mp 263 13007 13012
mp 11419 12992 13013
= 128 20
imp 280 95
imp 13015 13016
imp 13017 95
= 236 9
imp 13019 95
all 13020
imp 13021 95
* 185 128
+ 13023 113
= 13024 362
imp 13025 95
imp 13022 13026
imp 13027 95
* 185 20
+ 13029 8
= 13030 362
imp 13031 95
imp 165 13032
imp 13033 95
= 114 237
imp 13035 95
all 13036
imp 13037 95
= 528 113
imp 13039 95
all 13040
imp 13041 95
= 535 8
imp 13043 95
all 13044
imp 13045 95
= 11 362
imp 13047 95
all 13048
imp 13049 95
imp 13050 1815
imp 13046 13051
spec 206 128 662
spec 13052 20 13053
= 259 160
imp 13055 95
all 13056
imp 13057 95
* 9 113
+ 13059 20
= 13060 587
+ 64 128
= 13062 587
imp 13063 12348
imp 13061 13064
imp 13058 13065
= 236 258
imp 13067 95
all 13068
imp 13069 95
* 160 8
+ 13071 113
= 13072 601
+ 12009 237
= 13074 601
imp 13075 196
imp 13073 13076
imp 13070 13077
all 13078
= 586 235
imp 13080 95
all 13081
imp 13082 95
+ 12026 128
= 13084 619
+ 424 20
= 13086 619
imp 13087 196
imp 13085 13088
imp 13083 13089
all 13090
all 13091
= 244 632
= 247 632
imp 13094 196
imp 13093 13095
imp 242 13096
all 13097
all 13098
all 13099
v n11
= 244 13101
= 247 13101
imp 13103 196
imp 13102 13104
imp 242 13105
all 13106
all 13107
all 13108
all 13109
spec 256 362 662
spec 13110 0 13111
spec 13100 8 13112
spec 13092 113 13113
spec 13079 20 13114
spec 13066 128 13115
mp 165 13116 662
mp 13031 13117 662
mp 13025 13118 662
mp 13042 13054 13119
= 586 160
imp 13121 95
all 13122
imp 13123 95
* 9 237
+ 13125 128
= 13126 587
+ 64 20
= 13128 587
imp 13129 13050
imp 13127 13130
imp 13124 13131
= 600 258
imp 13133 95
all 13134
imp 13135 95
+ 13071 237
= 13137 601
+ 12009 113
= 13139 601
imp 13140 196
imp 13138 13141
imp 13136 13142
all 13143
= 618 235
imp 13145 95
all 13146
imp 13147 95
+ 12026 362
= 13149 619
imp 13150 13088
imp 13148 13151
all 13152
all 13153
spec 13100 113 13112
spec 13154 8 13155
spec 13144 128 13156
spec 13132 20 13157
mp 13022 13158 662
mp 13025 13159 662
mp 13031 13160 662
mp 13038 13120 13161
mp 13015 662 13162
+ 13023 8
= 13024 13164
= 12544 45
imp 13166 13015
= 12631 16
imp 13168 3415
all 13169
spec 49 113 662
spec 13170 8 13171
spec 13167 13023 13172
= 13126 0
= 587 0
= 13060 13128
refl 128
law 13177
subst 11433 128 20 13162 13178
refl 13030
law 13180
subst 13176 20 128 13179 13181
= 0 13060
subst 13183 13030 362 662 13181
subst 13175 13030 13164 13182 13184
subst 13174 362 13164 13185 662
mp 13165 13173 13186
mp 280 13163 13187
intro 13188
intro 13189
mp 13031 662 662
intro 13191
intro 13192
mp 13033 662 13193
intro 13194
dne 13195
mp 13031 13190 13196
intro 13197
mp 165 662 662
intro 13199
intro 13200
mp 13033 662 13201
intro 13202
dne 13203
mp 165 13198 13204
intro 13205
+ 11490 20
= 13207 587
imp 13208 95
imp 7451 13209
imp 13210 95
subst 13211 237 185 662 662
mp 13034 13206 13212
intro 13213
mp 13025 662 662
intro 13215
intro 13216
mp 13027 662 13217
intro 13218
dne 13219
mp 13025 13214 13220
intro 13221
mp 13022 662 662
intro 13223
intro 13224
mp 13027 662 13225
intro 13226
dne 13227
mp 13022 13222 13228
intro 13229
= 586 8
imp 13231 95
all 13232
imp 13233 95
+ 12426 128
= 13235 587
imp 13236 95
imp 13234 13237
imp 13238 95
subst 13239 237 185 662 662
mp 13028 13230 13240
mp 13018 662 13241
intro 13242
gen 13243
mp 12991 13014 13244
intro 13245
dne 13246
intro 13247
intro 13248
gen 13249
gen 13250
gen 13251
gen 13252
gen 13253
gen 13254
mp 292 12988 13255
intro 13256
* 238 20
+ 13258 128
s 13259
+ 13260 0
= 13261 13259
imp 13262 95
all 13263
imp 13264 95
spec 173 244 662
* 238 8
+ 13267 113
+ 13268 0
= 13269 13259
imp 13270 95
all 13271
imp 13272 95
= 13261 13268
imp 13274 95
all 13275
imp 13276 95
* 599 113
+ 13278 237
s 13279
+ 13280 0
* 599 20
+ 13282 128
= 13281 13283
imp 13284 95
all 13285
imp 13286 95
+ 13283 0
= 13288 8
imp 13289 95
all 13290
imp 13291 95
= 13281 8
imp 13293 95
all 13294
imp 13295 95
imp 13292 13296
imp 13287 13297
* 617 128
+ 13299 362
s 13300
+ 13301 0
= 13302 20
imp 13303 95
all 13304
imp 13305 95
= 13302 8
imp 13307 95
all 13308
imp 13309 95
imp 109 13310
imp 13306 13311
all 13312
s 244
spec 126 13314 662
spec 13313 247 13315
spec 13298 244 13316
+ 13258 238
+ 13318 0
= 13319 13268
imp 13320 95
all 13321
imp 13322 95
= 13261 13318
imp 13324 95
all 13325
imp 13326 95
+ 13278 599
= 13281 13328
imp 13329 95
all 13330
imp 13331 95
+ 13328 0
= 13333 8
imp 13334 95
all 13335
imp 13336 95
imp 13337 13296
imp 13332 13338
spec 13313 12273 13315
spec 13339 247 13340
+ 13258 235
+ 13342 0
= 13343 13318
imp 13344 95
all 13345
imp 13346 95
= 13261 13342
imp 13348 95
all 13349
imp 13350 95
+ 13278 238
= 13281 13352
imp 13353 95
all 13354
imp 13355 95
+ 13352 0
= 13357 8
imp 13358 95
all 13359
imp 13360 95
imp 13361 13296
imp 13356 13362
+ 243 258
spec 13313 13364 13315
spec 13363 12273 13365
= 13314 13364
= 13260 0
imp 13368 13296
spec 111 13314 662
spec 13369 13364 13370
= 0 13342
addS 243 113
law 13373
refl 13364
law 13375
subst 13372 13364 13314 13374 13376
mp 13367 13371 13377
mp 13351 13366 13378
+ 13258 0
= 13380 13258
imp 13381 95
all 13382
imp 13383 95
+ 13278 0
= 13385 13278
imp 13386 95
all 13387
imp 13388 95
+ 13278 8
= 13357 13390
imp 13391 95
all 13392
imp 13393 95
imp 13234 13394
imp 13389 13395
+ 13299 0
= 13397 13299
imp 13398 95
all 13399
imp 13400 95
+ 13299 20
+ 13402 0
+ 13299 8
= 13403 13404
imp 13405 95
all 13406
imp 13407 95
imp 109 13408
imp 13401 13409
all 13410
s 601
* 13412 237
+ 13413 0
= 13414 113
imp 13415 95
all 13416
imp 13417 95
+ 13413 20
+ 13419 0
= 13420 136
imp 13421 95
all 13422
imp 13423 95
imp 109 13424
imp 13418 13425
all 13426
all 13427
spec 145 243 662
spec 13428 243 13429
spec 13411 258 13430
spec 13396 235 13431
spec 98 243 662
mp 13384 13432 13433
mp 242 13434 662
mp 13347 13379 13435
mp 13327 13341 13436
+ 13267 0
= 13438 13268
imp 13439 95
all 13440
imp 13441 95
= 13319 13267
imp 13443 95
all 13444
imp 13445 95
= 13333 13282
imp 13447 95
all 13448
imp 13449 95
+ 13282 0
= 13451 8
imp 13452 95
all 13453
imp 13454 95
imp 13455 13337
imp 13450 13456
+ 13299 617
+ 13458 0
= 13459 20
imp 13460 95
all 13461
imp 13462 95
= 13459 8
imp 13464 95
all 13465
imp 13466 95
imp 109 13467
imp 13463 13468
all 13469
spec 126 12273 662
spec 13470 246 13471
spec 13457 247 13472
* 238 160
+ 13474 0
= 13475 13267
imp 13476 95
all 13477
imp 13478 95
= 13319 13474
imp 13480 95
all 13481
imp 13482 95
* 599 258
= 13333 13484
imp 13485 95
all 13486
imp 13487 95
+ 13484 0
= 13489 8
imp 13490 95
all 13491
imp 13492 95
imp 13493 13337
imp 13488 13494
spec 13470 12269 13471
spec 13495 246 13496
= 12273 12269
= 13318 0
imp 13499 13337
spec 111 12273 662
spec 13500 12269 13501
= 0 13474
mulS 235 8
law 13504
refl 12269
law 13506
subst 13503 12269 12273 13505 13507
mp 13498 13502 13508
mp 13483 13497 13509
= 586 238
imp 13511 95
all 13512
imp 13513 95
= 600 599
imp 13515 95
all 13516
imp 13517 95
* 599 8
= 13489 13519
imp 13520 95
all 13521
imp 13522 95
imp 7451 13523
imp 13518 13524
= 618 617
imp 13526 95
all 13527
imp 13528 95
* 617 20
+ 13530 0
* 617 8
= 13531 13532
imp 13533 95
all 13534
imp 13535 95
imp 109 13536
imp 13529 13537
all 13538
+ 13412 0
= 13540 113
imp 13541 95
all 13542
imp 13543 95
* 13412 20
+ 13545 0
= 13546 149
imp 13547 95
all 13548
imp 13549 95
imp 109 13550
imp 13544 13551
all 13552
all 13553
spec 158 235 662
spec 13554 235 13555
spec 13539 9 13556
spec 13525 0 13557
spec 98 235 662
mp 13514 13558 13559
mp 178 13560 662
mp 13479 13510 13561
mp 13446 13473 13562
= 247 247
spec 13440 20 662
refl 247
law 13566
mp 13564 13565 13567
intro 13568
mp 13442 13563 13569
mp 13323 13437 13570
mp 13277 13317 13571
= 247 244
= 13268 0
imp 13574 13292
spec 111 247 662
spec 13575 244 13576
= 0 13259
refl 244
law 13579
subst 13578 244 237 662 13580
subst 13574 237 244 13581 662
mp 13573 13577 13582
mp 13273 13572 13583
mp 13265 13266 13584
intro 13585
mp 178 13586 12838
intro 13587
dne 13588
intro 13589
intro 13590
intro 13591
gen 13592
gen 13593
gen 13594
gen 13595
gen 13596
gen 13597
mp 257 13257 13598
intro 13599
imp 11926 95
spec 202 0 662
spec 201 8 13602
imp 8009 410
spec 198 8 662
spec 13604 0 13605
mp 192 13606 662
mp 196 13603 13607
subst 11926 0 8 662 11928
mp 105 3644 13609
mp 109 662 13610
intro 13611
mp 13601 13608 13612
intro 13613
gen 13614
gen 13615
mp 234 13600 13616
intro 13617
spec 190 0 662
mp 184 13619 11931
intro 13620
gen 13621
mp 227 13618 13622
intro 13623
mp 211 12344 662
intro 13625
intro 13626
gen 13627
gen 13628
gen 13629
mp 220 13624 13630
intro 13631
= 161 20
imp 13633 95
all 13634
imp 13635 95
spec 173 8 662
= 259 20
imp 13638 95
all 13639
imp 13640 95
imp 109 7451
imp 13641 13642
= 236 20
imp 13644 95
all 13645
imp 13646 95
imp 109 13000
imp 13647 13648
all 13649
spec 126 9 662
spec 13650 0 13651
spec 13643 8 13652
imp 282 7451
imp 122 13654
spec 202 8 662
spec 13655 0 13656
mp 109 13657 662
mp 179 13658 662
mp 178 13653 13659
mp 196 13660 662
mp 13636 13637 13661
intro 13662
dne 13663
intro 13664
intro 13665
gen 13666
gen 13667
mp 207 13632 13668
intro 13669
mp 184 13619 662
spec 7967 0 662
+ 235 8
= 13673 0
= 0 134
refl 136
law 13676
subst 13675 136 20 662 13677
subst 317 20 136 13678 11974
= 13673 129
+ 57 12821
+ 113 185
+ 128 9
= 0 13683
= 13683 0
+ 113 221
+ 128 4095
= 13687 0
+ 57 114
+ 57 5034
= 13690 221
= 129 12544
spec 18 113 662
spec 13692 0 13693
refl 13689
law 13695
subst 13691 114 12821 13694 13696
+ 128 221
+ 57 129
= 13698 13699
+ 237 11
+ 8 528
= 13701 13702
all 13703
spec 37 113 662
spec 13704 57 13705
spec 13700 0 13706
subst 13688 13689 13681 13697 13707
= 13683 129
refl 13682
law 13710
subst 13709 185 221 12812 13711
subst 13685 13686 13681 13708 13712
subst 13684 13682 13681 13713 13711
+ 1058 0
+ 1565 8
= 13716 0
+ 1565 0
= 13718 13699
+ 4095 0
= 13720 7854
all 13721
spec 26 57 662
spec 13722 113 13723
spec 13719 0 13724
subst 13717 13689 13681 13697 13725
= 13673 16
+ 113 57
spec 13692 57 13693
+ 128 57
= 0 13730
= 13730 0
= 8048 185
refl 8030
law 13734
subst 13733 1903 113 1905 13735
addS 113 1
law 13737
subst 13732 8030 258 13736 13738
refl 13728
law 13740
subst 13731 13728 258 13739 13741
subst 1564 13728 1058 13729 13742
refl 259
law 13744
subst 13727 258 1058 13743 13745
subst 13674 13715 13681 13726 13746
subst 13674 13681 13682 13714 13747
subst 13680 185 8 12004 13748
subst 13674 136 20 13679 13749
mp 13638 13672 13750
intro 13751
mp 7969 662 13752
intro 13753
gen 13754
mp 188 13671 13755
intro 13756
dne 13757
mp 13641 662 13758
intro 13759
= 113 114
= 0 1903
refl 2391
law 13763
subst 13762 2391 20 2393 13764
subst 13761 1 0 11929 13765
subst 1082 28 8 662 13766
mp 40 662 13767
intro 13768
dne 13769
mp 13641 662 13770
intro 13771
mp 184 13760 13772
intro 13773
dne 13774
mp 13641 662 13775
intro 13776
gen 13777
mp 108 662 13778
intro 13779
dne 13780
intro 13781
intro 13782
gen 13783
gen 13784
mp 203 13670 13785
intro 13786
= 11 160
imp 13788 95
all 13789
imp 13790 95
imp 341 13791
all 13792
imp 198 13793
all 13794
imp 103 95
= 11 1
imp 13797 95
all 13798
imp 13799 95
imp 13796 13800
all 13801
ind 198
mp 103 662 11858
intro 13804
dne 13805
intro 13806
gen 13807
mp 13802 13803 13808
= 28 258
imp 13810 95
all 13811
imp 13812 95
= 11 235
imp 13814 95
all 13815
imp 13816 95
spec 167 0 662
spec 166 20 13818
spec 12349 0 662
imp 659 13022
spec 167 20 662
spec 13821 0 13822
mp 122 13823 662
subst 13000 185 8 12004 13824
mp 13641 662 13825
intro 13826
mp 8009 13820 13827
mp 410 13819 13828
subst 13817 185 8 12004 13829
mp 13813 662 13830
intro 13831
gen 13832
mp 188 13671 13833
intro 13834
dne 13835
mp 13791 662 13836
intro 13837
= 11 258
imp 13839 95
all 13840
imp 13841 95
spec 103 9 662
subst 13842 1 0 11929 13843
mp 13791 662 13844
intro 13845
mp 184 13838 13846
intro 13847
dne 13848
intro 13849
gen 13850
intro 13851
gen 13852
mp 13795 13809 13853
mp 199 13787 13854
intro 13855
= 185 1
imp 13857 95
= 9 185
imp 13859 95
all 13860
imp 13861 95
imp 13858 13862
imp 190 13863
all 13864
imp 3462 95
= 1 185
imp 13867 95
all 13868
imp 13869 95
imp 13866 13870
ind 190
mp 3462 662 3468
intro 13873
dne 13874
intro 13875
mp 13871 13872 13876
= 185 185
spec 13860 0 662
refl 185
law 13880
mp 13878 13879 13881
intro 13882
intro 13883
intro 13884
gen 13885
mp 13865 13877 13886
mp 191 13856 13887
intro 13888
mp 178 13653 662
spec 111 0 662
spec 110 8 13891
subst 502 8 0 662 12003
mp 11926 13892 13893
mp 196 13890 13894
mp 13636 13637 13895
intro 13896
intro 13897
gen 13898
gen 13899
mp 182 13889 13900
intro 13901
nz 0
law 13903
+ 8 185
= 13905 2348
+ 0 9
= 13907 2
= 9 1
imp 13908 13909
+ 0 160
= 13911 16
imp 13912 7596
all 13913
spec 49 185 662
spec 13914 1 13915
spec 13910 8 13916
+ 20 9
= 13918 0
= 0 2391
refl 2348
law 13921
subst 13920 2348 8 2350 13922
subst 3989 8 2348 13923 662
= 0 3742
+ 1820 8
= 13926 0
= 7855 221
spec 11499 0 11500
refl 7854
law 13930
subst 13928 11 16 13929 13931
+ 1820 0
+ 57 28
= 13933 13934
spec 13722 8 13723
spec 13935 0 13936
subst 13927 7854 6757 13932 13937
= 3742 16
spec 11499 57 11500
+ 20 57
= 0 13941
= 13941 0
= 8013 185
refl 8062
law 13945
subst 13944 2348 8 2350 13946
addS 8 1
law 13948
subst 13943 8062 9 13947 13949
refl 12798
law 13951
subst 13942 12798 9 13950 13952
subst 4094 12798 4095 13940 13953
refl 10
law 13955
subst 13939 9 4095 13954 13956
subst 3989 13720 6757 13938 13957
subst 13925 10 6757 13958 13956
+ 8 221
+ 20 4095
= 13961 0
+ 20 221
= 13963 13934
+ 113 11
+ 8 114
= 13965 13966
all 13967
spec 37 8 662
spec 13968 57 13969
spec 13964 0 13970
subst 13962 7854 6757 13932 13971
= 13918 28
refl 13905
law 13974
subst 13973 185 221 12812 13975
subst 13919 13960 6757 13972 13976
subst 13919 6757 10 13959 13977
subst 13919 10 2348 13924 13978
mp 13906 13917 13979
mp 13857 13904 13980
mp 95 662 13981
intro 13982
gen 13983
mp 171 662 13984
intro 13985
dne 13986
intro 13987
gen 13988
mp 174 13902 13989
intro 13990
spec 13056 0 662
+ 258 8
= 13993 185
subst 7414 28 8 662 7416
subst 502 8 28 13995 12003
= 13993 0
+ 57 45
s 28
s 136
= 0 14000
= 14000 0
+ 45 57
+ 8 113
+ 14004 57
= 14005 0
+ 0 1820
= 13960 7854
spec 37 0 662
spec 36 57 14009
spec 14008 20 14010
+ 0 13941
+ 8 13728
= 14013 11
= 114 12821
spec 18 20 662
spec 14015 57 14016
refl 14012
law 14018
subst 14014 13941 1820 14017 14019
+ 14004 0
= 14021 13966
spec 26 0 662
spec 25 20 14023
spec 14022 57 14024
subst 14006 14012 14007 14020 14025
subst 14006 14007 13998 14011 14026
s 45
= 0 14005
+ 45 1
s 14030
+ 14004 1
s 14032
= 14033 185
add0 45
law 14035
refl 14031
law 14037
subst 14034 14030 45 14036 14038
addS 45 1
law 14040
subst 14006 14031 14028 14039 14041
refl 14003
law 14043
subst 14029 14003 14028 14042 14044
= 14000 185
spec 14015 0 14016
refl 13999
law 14048
subst 14046 28 45 14047 14049
subst 14002 14028 14003 14045 14050
subst 14002 14003 13998 14027 14051
subst 14001 13999 13998 14052 14049
+ 1058 8
= 14054 0
+ 57 136
= 14056 221
refl 13934
law 14058
subst 14057 28 45 14047 14059
= 13715 13689
spec 13722 20 13723
spec 14061 0 14062
subst 14055 13934 13998 14060 14063
= 13993 16
= 0 13728
= 13728 0
= 8030 185
refl 8013
law 14069
subst 14068 2391 20 2393 14070
addS 20 1
law 14072
subst 14067 8013 160 14071 14073
refl 13941
law 14075
subst 14066 13941 160 14074 14076
subst 7597 13941 1820 14017 14077
refl 161
law 14079
subst 14065 160 1820 14078 14080
subst 13997 13933 13998 14064 14081
subst 13997 13998 13999 14053 14082
subst 13994 28 8 13996 14083
mp 162 13992 14084
intro 14085
mp 13058 662 14086
intro 14087
gen 14088
mp 108 662 14089
intro 14090
dne 14091
intro 14092
gen 14093
gen 14094
mp 168 13991 14095
intro 14096
+ 393 0
= 14098 147
imp 14099 95
all 14100
imp 14101 95
+ 12387 0
= 14103 393
imp 14104 95
all 14105
imp 14106 95
* 8 113
+ 14108 395
+ 393 14109
= 14110 147
spec 14105 14109 662
* 20 128
+ 14113 70
+ 12387 14114
= 14115 11490
= 0 696
refl 678
law 14118
subst 14117 678 128 662 14119
subst 11433 128 678 14120 13178
* 696 8
+ 14113 14122
+ 12387 14123
* 696 0
= 14124 14125
subst 9439 114 20 662 9441
subst 317 20 114 14127 11974
= 14124 0
+ 14108 12404
+ 12426 14130
+ 70 14131
* 678 114
* 696 5034
= 0 14134
= 14134 0
* 3674 12821
+ 8 128
* 625 14138
= 14139 0
+ 70 14108
+ 12426 12404
+ 14141 14142
+ 12566 14113
* 128 362
+ 12428 14145
+ 14144 14146
= 14147 0
+ 14108 14142
+ 70 14149
+ 14113 14146
+ 12566 14151
+ 12566 0
= 14152 14153
+ 14113 12649
+ 14113 0
+ 12428 14156
= 14155 14157
+ 12404 11
+ 12404 0
+ 8 14160
= 14159 14161
all 14162
spec 37 14108 662
spec 14163 12426 14164
spec 14158 12404 14165
refl 14150
law 14167
subst 14154 14149 14131 14166 14168
+ 14144 0
+ 12566 14156
= 14170 14171
+ 12567 8
+ 14173 0
+ 12567 11
= 14174 14175
all 14176
spec 26 70 662
spec 14177 14108 14178
spec 14172 14142 14179
subst 14148 14150 14132 14169 14180
* 8 12821
* 237 12821
+ 14182 14183
* 20 14138
* 362 14138
+ 14185 14186
= 14187 0
+ 14141 14183
+ 14144 14186
= 14190 14170
= 14186 0
+ 369 393
+ 11686 12387
= 14194 0
+ 12426 393
+ 12428 12387
= 14197 12649
refl 14196
law 14199
subst 14198 393 12404 12416 14200
= 14194 12420
refl 14193
law 14203
subst 14202 369 12426 12465 14204
subst 14195 14196 14142 14201 14205
* 362 11
+ 11686 367
= 14207 14208
spec 12538 0 12539
spec 14209 113 14210
subst 14192 14193 14142 14206 14211
refl 14189
law 14213
subst 14191 14183 14142 14212 14214
+ 0 14186
= 14187 14216
= 14185 0
+ 65 14108
+ 75 14113
+ 0 14113
= 14220 14221
= 76 11485
spec 72 8 662
spec 14223 0 14224
refl 14219
law 14226
subst 14222 65 70 14225 14227
* 113 11
+ 149 304
= 14229 14230
all 14231
spec 80 8 662
spec 14232 0 14233
spec 78 113 14234
subst 14218 14219 14141 14228 14235
refl 14184
law 14237
subst 14217 14182 14141 14236 14238
subst 14188 14189 14143 14215 14239
* 625 0
+ 76 367
= 14241 14242
* 136 0
+ 304 65
= 14244 14245
all 14246
spec 86 8 662
spec 14247 237 14248
spec 14243 12821 14249
subst 14140 14184 14143 14240 14250
subst 14140 14143 14132 14181 14251
* 3674 114
* 625 5034
= 14254 14241
refl 14253
law 14256
subst 14255 114 12821 13694 14257
* 0 5034
= 14134 14259
+ 0 362
= 535 14261
spec 18 237 662
spec 14262 8 14263
refl 14133
law 14265
subst 14260 678 3674 14264 14266
subst 14136 14253 14137 14258 14267
subst 14136 14137 14132 14252 14268
subst 14135 14133 14132 14269 14266
+ 12426 14108
+ 70 14271
+ 12404 14272
+ 12428 14113
+ 12566 14274
+ 14145 14275
= 14276 0
+ 12404 14271
+ 70 14278
+ 14145 14274
+ 12566 14280
= 14281 14153
= 14280 0
+ 12404 14108
+ 12426 14284
+ 14145 14113
+ 12428 14286
= 14287 12649
+ 14145 0
+ 0 14145
= 14289 14290
spec 18 12404 662
spec 14291 14108 14292
refl 14285
law 14294
subst 14288 14284 14130 14293 14295
+ 14145 12649
+ 12428 14289
= 14297 14298
* 237 587
+ 14300 11
+ 14300 0
+ 8 14302
= 14301 14303
all 14304
spec 37 12404 662
spec 14305 12426 14306
spec 14299 14108 14307
subst 14283 14285 14131 14296 14308
refl 14279
law 14310
subst 14282 14278 14131 14309 14311
+ 14145 14153
+ 12566 14289
= 14313 14314
spec 14305 70 14306
spec 14315 14271 14316
subst 14277 14279 14132 14312 14317
* 678 0
+ 14108 14319
+ 12404 14320
+ 14145 14123
= 14322 14289
= 14123 0
+ 70 12426
+ 14108 14325
+ 12566 12428
+ 14113 14327
= 14328 0
+ 14108 12426
+ 70 14330
+ 14113 12428
+ 12566 14332
= 14333 14153
= 14156 14221
spec 18 14108 662
spec 14335 12426 14336
refl 14331
law 14338
subst 14334 14330 14271 14337 14339
+ 14113 14153
= 14341 14171
spec 14163 70 14164
spec 14342 12426 14343
subst 14329 14331 14272 14340 14344
= 14123 14156
= 14122 0
* 3674 0
* 625 8
= 14349 0
+ 65 369
+ 75 11686
= 14352 0
+ 70 369
+ 12566 11686
= 14355 14153
refl 14354
law 14357
subst 14356 369 12426 12465 14358
+ 0 11686
= 14352 14360
refl 14351
law 14362
subst 14361 65 70 14225 14363
subst 14353 14354 14325 14359 14364
spec 14243 0 14249
subst 14350 14351 14325 14365 14366
= 14122 70
refl 14319
law 14369
subst 14368 678 3674 14264 14370
subst 14347 14348 14325 14367 14371
refl 14320
law 14373
subst 14346 14319 14325 14372 14374
subst 14324 14326 14272 14345 14375
refl 14321
law 14377
subst 14323 14320 14272 14376 14378
+ 0 14123
= 14124 14380
+ 393 14320
refl 14382
law 14383
subst 14381 393 12404 12416 14384
subst 14129 14321 14273 14379 14385
subst 14129 14273 14132 14318 14386
subst 14129 14132 14133 14270 14387
subst 14126 114 20 14128 14388
subst 14116 678 128 14121 14389
mp 14111 14112 14390
intro 14391
mp 14107 662 14392
intro 14393
gen 14394
mp 117 662 14395
intro 14396
dne 14397
mp 14102 662 14398
intro 14399
gen 14400
mp 132 662 14401
intro 14402
dne 14403
intro 14404
intro 14405
gen 14406
gen 14407
gen 14408
gen 14409
mp 159 14097 14410
intro 14411
+ 6491 0
= 14413 134
imp 14414 95
all 14415
imp 14416 95
+ 362 128
+ 14418 0
= 14419 6491
imp 14420 95
all 14421
imp 14422 95
+ 6491 11
= 14424 134
spec 14421 11 662
+ 14418 21
= 14427 12821
= 14427 3592
= 14427 0
+ 113 237
+ 8 14431
+ 0 14432
+ 678 114
+ 696 5034
= 0 14435
= 14435 0
+ 3674 12821
+ 625 14138
= 14439 0
+ 0 14431
+ 8 14441
spec 13968 0 13969
spec 35 14431 14443
+ 237 12821
+ 8 14445
+ 362 14138
+ 20 14447
= 14448 28
= 14447 0
+ 0 6491
+ 8 14418
= 14452 11
spec 14262 113 14263
refl 14451
law 14455
subst 14453 6491 14431 14454 14456
+ 587 11
+ 8 606
= 14458 14459
all 14460
spec 37 237 662
spec 14461 0 14462
spec 12725 113 14463
subst 14450 14451 14441 14457 14464
refl 14446
law 14466
subst 14449 14445 14441 14465 14467
+ 625 0
+ 20 535
= 14469 14470
+ 136 0
= 14472 13965
all 14473
spec 26 8 662
spec 14474 237 14475
spec 14471 12821 14476
subst 14440 14446 14442 14468 14477
subst 14440 14442 14433 14444 14478
+ 3674 114
+ 625 5034
= 14481 14469
refl 14480
law 14483
subst 14482 114 12821 13694 14484
+ 0 5034
= 14435 14486
refl 14434
law 14488
subst 14487 678 3674 14264 14489
subst 14437 14480 14438 14485 14490
subst 14437 14438 14433 14479 14491
subst 14436 14434 14433 14492 14489
+ 14431 16
+ 128 362
+ 14495 3692
= 14496 0
+ 0 3674
+ 113 14498
+ 8 625
+ 128 14500
= 14501 0
+ 113 3674
+ 0 14503
+ 128 625
+ 8 14505
= 14506 11
+ 128 28
+ 20 129
= 14508 14509
spec 13704 8 13705
spec 14510 237 14511
refl 14504
law 14513
subst 14507 14503 14432 14512 14514
+ 128 11
+ 8 129
= 14516 14517
spec 13704 0 13705
spec 14518 3674 14519
subst 14502 14504 14433 14515 14520
+ 237 16
+ 113 14522
+ 362 3692
+ 128 14524
= 14525 129
= 14524 0
+ 0 678
+ 8 696
= 14529 11
refl 14528
law 14531
subst 14530 678 3674 14264 14532
spec 12725 8 14463
subst 14527 14528 14498 14533 14534
refl 14523
law 14536
subst 14526 14522 14498 14535 14537
+ 14495 0
+ 128 535
= 14539 14540
= 3583 13701
all 14542
spec 26 113 662
spec 14543 237 14544
spec 14541 16 14545
subst 14497 14523 14499 14538 14546
subst 14497 14499 14433 14521 14547
+ 14431 11
+ 14495 21
= 14550 14539
refl 14549
law 14552
subst 14551 11 16 13929 14553
+ 0 21
= 14427 14555
refl 14424
law 14557
subst 14556 6491 14431 14454 14558
subst 14430 14549 14494 14554 14559
subst 14430 14494 14433 14548 14560
subst 14430 14433 14434 14493 14561
subst 14429 114 20 14128 14562
subst 14428 678 128 14121 14563
mp 14425 14426 14564
intro 14565
mp 14423 662 14566
intro 14567
gen 14568
mp 117 662 14569
intro 14570
dne 14571
mp 14417 662 14572
intro 14573
gen 14574
mp 132 662 14575
intro 14576
dne 14577
intro 14578
intro 14579
gen 14580
gen 14581
gen 14582
gen 14583
mp 146 14412 14584
intro 14585
= 129 20
imp 14587 95
all 14588
imp 14589 95
= 14516 20
spec 13040 11 662
+ 237 21
= 14593 0
= 14593 16
= 0 3416
refl 5034
law 14597
subst 14596 5034 113 662 14598
refl 113
law 14600
subst 11398 113 5034 14599 14601
+ 0 14138
= 0 9395
= 9395 0
+ 14138 0
+ 20 237
+ 14607 8
= 14608 0
+ 8 12544
spec 35 128 14443
+ 20 678
= 14612 28
spec 12632 0 12633
refl 14517
law 14615
subst 14613 129 12544 14614 14616
+ 14607 0
+ 20 528
= 14618 14619
spec 14474 128 14475
spec 14620 0 14621
subst 14609 14517 14610 14617 14622
subst 14609 14610 14603 14611 14623
= 9395 16
spec 12632 8 12633
refl 6318
law 14627
subst 14625 5034 14138 14626 14628
subst 14605 14606 14603 14624 14629
subst 14604 6318 14603 14630 14628
+ 128 16
+ 237 3692
= 14633 0
+ 8 3416
= 14635 11
refl 14486
law 14637
subst 14636 5034 14138 14626 14638
spec 12726 0 12727
spec 13703 8 14640
subst 14634 14486 14603 14639 14641
= 14593 528
refl 14516
law 14644
subst 14643 11 16 13929 14645
subst 14594 14632 14603 14642 14646
subst 14594 14603 6318 14631 14647
subst 14595 5034 113 14602 14648
subst 14594 114 20 14128 14649
mp 14591 14592 14650
intro 14651
mp 13042 662 14652
intro 14653
gen 14654
mp 117 662 14655
intro 14656
dne 14657
mp 14590 662 14658
intro 14659
gen 14660
mp 117 662 14661
intro 14662
dne 14663
intro 14664
intro 14665
gen 14666
gen 14667
gen 14668
mp 127 14586 14669
intro 14670
= 2348 0
spec 107 1 662
subst 8180 8 0 662 2350
mp 14672 14673 14674
intro 14675
intro 14676
gen 14677
gen 14678
mp 112 14671 14679
intro 14680
spec 101 0 662
mp 6 14682 11593
intro 14683
gen 14684
mp 104 14681 14685
intro 14686
spec 96 1 662
mp 3 14688 2277
intro 14689
gen 14690
mp 99 14687 14691
intro 14692
* 75 185
* 8 185
* 20 14695
= 14694 14696
imp 90 14697
all 14698
* 65 1
* 8 51
= 14700 14701
ind 90
* 75 1
= 14704 0
* 20 1
= 14706 76
= 0 11906
mul0 0
law 14709
refl 51
law 14711
subst 14708 51 1 14710 14712
refl 11906
law 14714
subst 14707 1 51 14713 14715
= 0 14706
mul0 8
law 14718
subst 14717 11906 1 14719 14715
subst 2564 11906 14701 14716 14720
mul0 65
law 14722
subst 14705 1 14701 14721 14723
mp 14702 14703 14724
* 383 9
= 14726 0
+ 88 75
* 383 8
+ 14729 383
= 14730 0
+ 89 75
* 113 75
+ 14733 383
= 14734 0
+ 65 8
* 20 14736
+ 75 20
* 113 14738
= 14739 304
* 20 9
= 0 14741
mulS 8 0
law 14743
refl 14695
law 14745
subst 14742 14695 14736 14744 14746
refl 14737
law 14748
subst 14740 14736 14695 14747 14749
= 0 14739
* 113 438
+ 14733 304
= 14752 14753
* 128 11
+ 274 395
= 14755 14756
all 14757
spec 80 20 662
spec 14758 65 14759
spec 14754 8 14760
subst 14751 14737 14732 14761 14749
subst 14735 14737 14696 14750 14762
+ 0 383
= 14730 14764
refl 14728
law 14766
subst 14765 88 89 662 14767
subst 14731 14732 14696 14763 14768
mulS 75 0
law 14770
subst 14727 14728 14696 14769 14771
intro 14772
gen 14773
mp 14699 14725 14774
gen 14775
gen 14776
mp 93 14693 14777
intro 14778
* 345 8
= 14780 0
* 0 21
* 8 345
= 14783 0
+ 11485 70
+ 14108 12566
= 14786 0
+ 76 70
+ 149 12566
= 14789 11343
spec 72 0 662
spec 71 8 14791
refl 14788
law 14793
subst 14790 70 65 14792 14794
+ 0 12566
= 14786 14796
spec 71 20 14791
refl 14785
law 14799
subst 14797 11485 76 14798 14800
subst 14787 14788 83 14795 14801
* 8 114
+ 14108 65
= 14803 14804
spec 80 0 662
spec 79 20 14806
spec 14805 8 14807
subst 14784 14785 83 14802 14808
* 345 0
* 0 345
= 14810 14811
spec 72 21 662
spec 14812 0 14813
subst 14781 14782 83 14809 14814
gen 14815
gen 14816
gen 14817
mp 87 14779 14818
intro 14819
* 20 13905
* 20 185
+ 75 14822
= 14821 14823
imp 78 14824
all 14825
* 8 2
+ 65 11906
= 14827 14828
ind 78
* 20 2348
= 14831 0
= 75 0
+ 65 1
+ 75 1
= 14835 438
refl 14834
law 14837
subst 14836 1 11906 14720 14838
= 0 14835
add0 65
law 14841
subst 14840 14834 65 14842 14838
subst 14833 14834 14828 14839 14843
= 14831 76
refl 14827
law 14846
subst 14845 2 0 2277 14847
subst 14832 65 14828 14844 14848
mp 14829 14830 14849
* 113 13918
= 14851 0
* 20 12
* 113 7456
= 14854 0
+ 74 20
* 113 21
+ 14857 113
= 14858 0
+ 77 20
+ 383 149
+ 14861 113
= 14862 0
+ 76 20
+ 75 14864
+ 149 113
+ 383 14866
= 14867 458
* 113 9
= 0 14869
mulS 20 0
law 14871
refl 14822
law 14873
subst 14870 14822 14864 14872 14874
refl 14865
law 14876
subst 14868 14864 14822 14875 14877
+ 14861 0
+ 383 11343
= 14879 14880
+ 11652 0
+ 264 11
= 14882 14883
all 14884
spec 26 75 662
spec 14885 76 14886
spec 14881 20 14887
subst 14863 14865 14823 14878 14888
= 14858 12821
refl 14856
law 14891
subst 14890 74 77 662 14892
subst 14859 14860 14823 14889 14893
mulS 20 11
law 14895
subst 14855 14856 14823 14894 14896
= 14851 304
addS 8 0
law 14899
refl 14821
law 14901
subst 14898 13905 12 14900 14902
subst 14852 14853 14823 14897 14903
intro 14904
gen 14905
mp 14826 14850 14906
gen 14907
gen 14908
mp 81 14820 14909
intro 14910
* 185 8
= 14695 14912
imp 71 14913
all 14914
= 51 54
ind 71
= 11906 0
= 0 758
refl 54
law 14920
subst 14919 54 1 1956 14921
subst 14918 1 54 14922 14710
mp 14916 14917 14923
= 14741 0
= 14738 0
+ 70 8
* 9 20
= 0 14928
spec 68 0 662
spec 67 8 14930
refl 14912
law 14932
subst 14929 14912 14927 14931 14933
= 14738 45
refl 14736
law 14936
subst 14935 65 70 662 14937
subst 14926 14927 14912 14934 14938
subst 14925 14736 14912 14939 14744
intro 14940
gen 14941
mp 14915 14924 14942
gen 14943
mp 73 14911 14944
intro 14945
* 9 185
+ 14695 185
= 14947 14948
imp 67 14949
all 14950
+ 51 1
= 12144 14952
ind 67
= 12148 0
+ 11906 1
= 0 14956
add0 51
law 14958
refl 14952
law 14960
subst 14957 14952 51 14959 14961
subst 2564 51 14952 14962 14713
subst 14955 1 14952 14963 12152
mp 14953 14954 14964
* 160 9
= 14966 0
+ 13071 160
= 14968 0
+ 66 9
+ 75 8
+ 14971 160
= 14972 0
+ 66 8
s 14974
+ 14971 20
s 14976
= 14977 0
+ 14736 0
s 14979
+ 14738 8
s 14981
= 14982 0
+ 14736 185
+ 14738 9
= 14985 13907
refl 14984
law 14987
subst 14986 14736 14695 14747 14988
= 0 14985
addS 14736 0
law 14991
subst 14990 14984 14980 14992 14988
subst 14983 14984 14948 14989 14993
= 14977 185
+ 14971 0
+ 438 8
= 14996 14997
+ 11584 0
+ 458 8
= 14999 15000
all 15001
spec 32 65 662
spec 15002 0 15003
spec 14998 8 15004
refl 14975
law 15006
subst 14995 14974 14979 15005 15007
subst 14978 14980 14948 14994 15008
addS 66 8
law 15010
subst 14973 14975 14948 15009 15011
= 14968 13911
subst 15013 64 66 662 12288
subst 14969 14970 14948 15012 15014
mulS 9 0
law 15016
subst 14967 12286 14948 15015 15017
intro 15018
gen 15019
mp 14951 14965 15020
gen 15021
mp 69 14946 15022
intro 15023
* 57 185
= 15025 185
imp 62 15026
all 15027
ind 62
mul0 57
law 15030
mp 10661 15029 15031
* 57 9
= 15033 0
= 7519 0
s 1506
s 7689
= 15037 0
s 61
s 744
= 15040 185
refl 15039
law 15042
subst 15041 61 0 662 15043
= 15037 185
add0 61
law 15046
refl 15036
law 15048
subst 15045 1506 61 15047 15049
subst 15038 15039 185 15044 15050
addS 61 1
law 15052
subst 15035 15036 185 15051 15053
mulS 57 0
law 15055
subst 15034 1042 185 15054 15056
intro 15057
gen 15058
mp 15028 15032 15059
mp 63 15024 15060
intro 15061
* 8 57
= 15063 0
+ 51 0
+ 11906 8
= 15066 0
= 15066 16
refl 15065
law 15069
subst 15068 51 1 14710 15070
subst 15067 5 0 11593 15071
mulS 0 1
law 15073
subst 15064 15065 0 15072 15074
gen 15075
mp 60 15062 15076
intro 15077
* 1 185
= 15079 1
imp 55 15080
all 15081
* 1 1
= 15083 1
ind 55
mul0 1
law 15086
mp 15084 15085 15087
* 1 9
= 15089 0
= 7610 0
add0 54
law 15092
subst 15091 54 1 662 15093
mulS 1 0
law 15095
subst 15090 1043 1 15094 15096
intro 15097
gen 15098
mp 15082 15088 15099
mp 56 15078 15100
intro 15101
gen 14710
mp 53 15102 15103
intro 15104
= 114 28
imp 15106 12849
= 129 11
imp 15108 3410
all 15109
spec 43 20 662
spec 15110 8 15111
spec 15107 0 15112
= 14004 0
subst 15114 16 11 12355 662
subst 7185 45 11 15115 14047
mp 39 15113 15116
intro 15117
gen 15118
gen 15119
gen 15120
mp 50 15105 15121
intro 15122
+ 20 185
= 15124 13905
imp 15125 40
imp 41 15126
all 15127
= 2348 2
imp 15129 105
ind 41
subst 8180 2 0 2277 662
subst 281 2348 0 15132 13923
intro 15133
mp 15130 15131 15134
= 13999 12
inj 28 11
law 15137
+ 113 9
= 15139 0
subst 15140 13905 12 14900 662
= 0 15139
addS 20 0
law 15143
refl 15124
law 15145
subst 15142 15124 13999 15144 15146
subst 14002 15124 12 15141 15147
mp 15136 15138 15148
mp 39 662 15149
intro 15150
intro 15151
gen 15152
mp 15128 15135 15153
gen 15154
gen 15155
mp 44 15123 15156
intro 15157
+ 113 21
= 15159 0
+ 345 8
= 15161 0
+ 20 114
= 8587 15163
spec 14474 20 14475
spec 15164 0 15165
= 15161 16
spec 14015 8 14016
refl 22
law 15169
subst 15167 21 3692 15168 15170
subst 15162 8602 34 15166 15171
= 0 15161
+ 345 0
+ 113 28
= 15174 15175
= 6318 14516
all 15177
spec 26 20 662
spec 15178 8 15179
spec 15176 0 15180
subst 15173 22 23 15181 15170
subst 15160 22 34 15172 15182
gen 15183
gen 15184
gen 15185
mp 38 15158 15186
intro 15187
+ 20 16
+ 136 20
= 0 15190
spec 15178 0 15179
spec 14473 8 15192
refl 29
law 15194
subst 15191 29 15189 15193 15195
= 15159 114
refl 23
law 15198
subst 15197 11 16 13929 15199
subst 15160 15189 29 15196 15200
subst 15162 23 29 15201 15181
gen 15202
gen 15203
gen 15204
mp 33 15188 15205
intro 15206
+ 21 185
+ 20 13905
= 15208 15209
imp 24 15210
all 15211
+ 11 1
+ 8 2
= 15213 15214
ind 24
+ 21 1
= 15217 0
= 21 28
= 0 2348
refl 2
law 15221
subst 15220 2 0 2277 15222
refl 11
law 15224
subst 15219 0 2 15223 15225
add0 11
law 15227
subst 15218 11 15214 15226 15228
mp 15215 15216 15229
+ 345 9
= 15231 0
s 22
s 15161
= 15234 0
s 23
s 15159
= 15237 0
+ 20 12
+ 113 7456
= 15240 114
= 0 13918
subst 15242 13905 12 14900 13975
refl 15239
law 15244
subst 15241 12 13905 15243 15245
= 0 15240
addS 20 11
law 15248
subst 15247 15239 15236 15249 15245
subst 15238 15239 15209 15246 15250
= 15234 185
refl 15233
law 15253
subst 15252 22 23 662 15254
subst 15235 15236 15209 15251 15255
addS 21 0
law 15257
subst 15232 15233 15209 15256 15258
intro 15259
gen 15260
mp 15212 15230 15261
gen 15262
gen 15263
mp 27 15207 15264
intro 15265
= 13905 8061
imp 17 15267
all 15268
= 2 5
ind 17
= 0 2342
refl 5
law 15273
subst 15272 5 0 11593 15274
subst 14672 0 5 15275 2277
mp 15270 15271 15276
spec 14 0 662
spec 13 8 15278
subst 8071 8061 6507 15279 8109
= 7456 185
refl 12
law 15282
subst 15281 11 16 662 15283
subst 7853 6507 8061 15280 15284
subst 13919 12 8061 15285 14900
intro 15286
gen 15287
mp 15269 15277 15288
gen 15289
mp 19 15266 15290
intro 15291
+ 9 185
s 13905
= 15293 15294
imp 13 15295
all 15296
+ 185 1
= 15298 12801
ind 13
+ 9 1
= 15301 0
subst 13859 0 2 15223 13881
add0 185
law 15304
subst 15302 185 12801 15303 15305
mp 15299 15300 15306
+ 160 9
= 15308 0
s 10
s 3742
= 15311 0
s 12
s 7456
= 15314 185
refl 15313
law 15316
subst 15315 12 13905 15243 15317
= 15311 185
refl 15310
law 15320
subst 15319 10 12 662 15321
subst 15312 15313 15294 15318 15322
addS 9 0
law 15324
subst 15309 15310 15294 15323 15325
intro 15326
gen 15327
mp 15297 15307 15328
gen 15329
mp 15 15292 15330
intro 15331
+ 1 185
= 15333 185
imp 6 15334
all 15335
ind 6
mp 1213 15337 1911
+ 1 9
= 15339 0
s 5
s 2342
= 15342 185
refl 15341
law 15344
subst 15343 5 0 662 15345
addS 1 0
law 15347
subst 15340 15341 185 15346 15348
intro 15349
gen 15350
mp 15336 15338 15351
mp 7 15332 15352
intro 15353
gen 2277
mp 4 15354 15355"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((n1 + n3) = n0)) → ((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → (((((n0 = 0) → (n4 = (n3 + n2))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((n0 * n6) + n4) = (n3 + n2)) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, (((n0 + n6) = (n3 + n2)) → False)) → False) → ((n0 + n5) = (n3 + n2))) → ((((∀ n6 : Nat, ((((n3 + n2) + n6) = n0) → False)) → False) → (n5 = 0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n1 + n6) = n2) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n3) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n1 + n6) = n0)) → ((n1 + n3) = n0)) ∧ ((∃ n6 : Nat, ((n0 + n6) = n1)) → (n3 = 0))) → ((((n0 = 0) → (n4 = (n3 + n2))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) ∧ (∃ n6 : Nat, (((n0 * n6) + n4) = (n3 + n2)))))) → ((((∃ n6 : Nat, ((n0 + n6) = (n3 + n2))) → ((n0 + n5) = (n3 + n2))) ∧ ((∃ n6 : Nat, (((n3 + n2) + n6) = n0)) → (n5 = 0))) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n2) + n6) = n0)) → ((∃ n6 : Nat, ((n1 + n6) = n2)) → (∃ n6 : Nat, (((Nat.succ n4) + n6) = n3)))))))))))))) :=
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
