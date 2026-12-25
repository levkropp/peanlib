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
v n7
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
v n2
+ 9 10
v n6
= 11 12
imp 8 13
+ 3 1
= 15 0
imp 16 5
all 17
imp 18 5
z
= 10 20
imp 19 21
imp 22 5
imp 14 23
imp 24 5
= 12 20
v n1
+ 10 0
= 27 28
imp 26 29
s 20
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
v n5
+ 9 45
= 44 46
imp 47 5
all 48
imp 49 5
imp 50 5
imp 42 51
imp 52 5
imp 36 53
imp 54 5
imp 30 55
imp 56 5
= 15 46
imp 58 5
all 59
imp 60 5
+ 12 1
= 62 28
imp 61 63
+ 46 1
= 65 3
imp 66 5
all 67
imp 68 5
= 1 20
imp 69 70
imp 71 5
imp 64 72
imp 73 5
s 45
+ 75 1
= 76 3
imp 77 5
all 78
imp 79 5
s 0
+ 81 1
= 82 3
imp 83 5
all 84
imp 85 5
= 76 12
imp 87 5
all 88
imp 89 5
= 2 45
imp 91 5
all 92
imp 93 5
= 38 12
imp 95 5
all 96
imp 97 5
imp 94 98
imp 90 99
imp 86 100
imp 80 101
imp 74 102
imp 57 103
imp 25 104
all 105
all 106
all 107
all 108
all 109
all 110
all 111"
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
v n7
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
= 345 362
imp 532 533
+ 519 0
= 535 128
imp 536 95
all 537
imp 538 95
imp 539 293
+ 113 237
= 535 541
imp 542 95
all 543
imp 544 95
+ 362 0
+ 20 128
= 546 547
imp 545 548
+ 541 0
= 550 519
imp 551 95
all 552
imp 553 95
imp 554 183
s 541
+ 556 0
+ 519 519
= 557 558
imp 559 95
all 560
imp 561 95
imp 562 105
imp 545 563
= 114 519
imp 565 95
all 566
imp 567 95
= 28 541
imp 569 95
all 570
imp 571 95
= 11 541
imp 573 95
all 574
imp 575 95
= 557 519
imp 577 95
all 578
imp 579 95
= 8 547
imp 580 581
+ 238 0
= 583 362
imp 584 95
all 585
imp 586 95
s 362
+ 588 0
= 589 519
imp 590 95
all 591
imp 592 95
v n8
= 129 594
imp 595 95
all 596
imp 597 95
= 259 519
imp 599 95
all 600
imp 601 95
imp 281 602
imp 542 603
imp 598 604
imp 593 605
s 519
+ 607 0
= 608 594
imp 609 95
all 610
imp 611 95
+ 237 0
v n9
= 613 614
imp 615 95
all 616
imp 617 95
+ 594 0
+ 128 362
= 619 620
= 161 594
imp 622 95
all 623
imp 624 95
imp 105 625
imp 621 626
imp 618 627
imp 612 628
all 629
s 594
+ 631 0
= 632 614
imp 633 95
all 634
imp 635 95
v n10
= 114 637
imp 638 95
all 639
imp 640 95
+ 614 0
+ 20 519
= 642 643
= 161 614
imp 645 95
all 646
imp 647 95
imp 105 648
imp 644 649
imp 641 650
imp 636 651
all 652
all 653
= 236 637
imp 655 95
all 656
imp 657 95
v n11
= 114 659
imp 660 95
all 661
imp 662 95
+ 637 0
+ 20 113
= 664 665
= 161 637
imp 667 95
all 668
imp 669 95
imp 105 670
imp 666 671
imp 663 672
imp 658 673
all 674
all 675
all 676
= 236 237
imp 678 95
all 679
imp 680 95
v n12
= 114 682
imp 683 95
all 684
imp 685 95
+ 659 0
= 687 665
= 161 237
imp 689 95
all 690
imp 691 95
imp 105 692
imp 688 693
imp 686 694
imp 681 695
all 696
all 697
all 698
all 699
= 114 362
imp 701 95
all 702
imp 703 95
= 613 665
imp 705 693
imp 704 706
imp 681 707
all 708
all 709
all 710
all 711
all 712
= 613 20
imp 714 95
all 715
imp 716 95
imp 717 95
= 546 8
imp 719 95
all 720
imp 721 95
imp 722 95
= 10 362
imp 724 95
all 725
imp 726 95
imp 723 727
hyp
spec 233 128 729
spec 728 8 730
+ 237 362
+ 113 128
+ 732 733
+ 734 8
+ 735 20
s 736
+ 737 0
= 738 736
imp 739 95
all 740
imp 741 95
+ 128 237
+ 743 665
+ 744 0
+ 745 8
spec 173 746 729
+ 235 113
+ 362 8
+ 748 749
+ 750 20
+ 751 237
+ 752 0
= 753 736
imp 754 95
all 755
imp 756 95
= 738 752
imp 758 95
all 759
imp 760 95
+ 362 519
+ 762 743
+ 763 20
+ 764 113
s 765
+ 766 0
+ 238 128
+ 519 20
+ 768 769
+ 770 113
+ 771 362
= 767 772
imp 773 95
all 774
imp 775 95
+ 772 0
= 777 8
imp 778 95
all 779
imp 780 95
= 767 8
imp 782 95
all 783
imp 784 95
imp 781 785
imp 776 786
+ 519 594
+ 788 732
+ 789 113
+ 790 128
s 791
+ 792 0
= 793 20
imp 794 95
all 795
imp 796 95
= 793 8
imp 798 95
all 799
imp 800 95
imp 109 801
imp 797 802
all 803
+ 258 20
+ 805 613
+ 806 8
+ 807 128
s 746
spec 126 809 729
spec 804 808 810
spec 787 746 811
+ 809 1
= 813 808
spec 759 1 729
+ 737 1
= 816 0
* 57 8
* 57 20
* 57 113
* 57 128
* 57 237
+ 822 57
+ 821 823
+ 820 824
+ 819 825
+ 818 826
+ 61 827
= 0 752
= 752 0
* 1 128
+ 831 823
+ 820 832
+ 819 833
+ 818 834
+ 61 835
* 1 8
* 1 113
* 1 237
+ 839 1
+ 821 840
+ 838 841
+ 355 842
+ 837 843
+ 54 844
+ 836 845
+ 835 844
= 847 827
+ 57 1
= 849 57
* 57 362
+ 851 57
+ 839 852
+ 821 853
+ 820 854
+ 819 855
* 1 362
+ 857 1
+ 822 858
+ 831 859
+ 838 860
+ 355 861
+ 856 862
+ 822 852
+ 821 864
+ 820 865
+ 819 866
= 863 867
+ 61 856
+ 54 862
+ 869 870
+ 61 867
= 871 872
imp 868 873
imp 850 874
* 57 519
+ 876 57
+ 857 877
+ 822 878
+ 821 879
+ 820 880
* 1 519
+ 882 1
+ 851 883
+ 839 884
+ 831 885
+ 838 886
+ 881 887
= 888 8
+ 61 881
+ 54 887
+ 890 891
+ 61 8
= 892 893
imp 889 894
imp 850 895
all 896
= 849 20
* 57 594
+ 899 57
+ 882 900
+ 851 901
+ 822 902
+ 821 903
* 1 594
+ 905 1
+ 876 906
+ 857 907
+ 839 908
+ 831 909
+ 904 910
= 911 8
+ 61 904
+ 54 910
+ 913 914
= 915 372
imp 912 916
imp 898 917
all 918
all 919
* 57 614
+ 921 57
+ 905 922
+ 876 923
+ 851 924
+ 822 925
+ 926 113
= 927 8
+ 61 926
+ 54 113
+ 929 930
= 931 372
imp 928 932
imp 898 933
all 934
all 935
all 936
+ 61 128
+ 938 930
= 939 372
imp 366 940
imp 898 941
all 942
all 943
all 944
all 945
+ 57 237
= 947 20
+ 938 370
= 949 372
imp 366 950
imp 948 951
all 952
all 953
all 954
all 955
all 956
spec 381 57 729
spec 957 1 958
spec 946 835 959
spec 937 844 960
spec 920 57 961
spec 897 827 962
spec 875 0 963
spec 3 57 729
mp 850 964 965
+ 834 843
= 967 826
+ 855 861
= 969 866
+ 61 855
+ 54 861
+ 971 972
+ 61 866
= 973 974
imp 970 975
imp 850 976
+ 880 886
= 978 8
+ 61 880
+ 54 886
+ 980 981
= 982 893
imp 979 983
imp 850 984
all 985
+ 903 909
= 987 8
+ 61 903
+ 54 909
+ 989 990
= 991 372
imp 988 992
imp 898 993
all 994
all 995
+ 925 113
= 997 8
+ 61 925
+ 999 930
= 1000 372
imp 998 1001
imp 898 1002
all 1003
all 1004
all 1005
spec 946 834 959
spec 1006 843 1007
spec 996 57 1008
spec 986 826 1009
spec 977 8 1010
mp 850 1011 965
+ 833 842
= 1013 825
+ 854 860
= 1015 865
+ 61 854
+ 54 860
+ 1017 1018
+ 61 865
= 1019 1020
imp 1016 1021
imp 850 1022
+ 879 885
= 1024 8
+ 61 879
+ 54 885
+ 1026 1027
= 1028 893
imp 1025 1029
imp 850 1030
all 1031
+ 902 908
= 1033 8
+ 61 902
+ 54 908
+ 1035 1036
= 1037 372
imp 1034 1038
imp 898 1039
all 1040
all 1041
+ 924 113
= 1043 8
+ 61 924
+ 1045 930
= 1046 372
imp 1044 1047
imp 898 1048
all 1049
all 1050
all 1051
spec 946 833 959
spec 1052 842 1053
spec 1042 57 1054
spec 1032 825 1055
spec 1023 20 1056
mp 850 1057 965
+ 832 841
= 1059 824
+ 853 859
= 1061 864
+ 61 853
+ 54 859
+ 1063 1064
+ 61 864
= 1065 1066
imp 1062 1067
imp 850 1068
+ 878 884
= 1070 8
+ 61 878
+ 54 884
+ 1072 1073
= 1074 893
imp 1071 1075
imp 850 1076
all 1077
+ 901 907
= 1079 8
+ 61 901
+ 54 907
+ 1081 1082
= 1083 372
imp 1080 1084
imp 898 1085
all 1086
all 1087
+ 923 113
= 1089 8
+ 61 923
+ 1091 930
= 1092 372
imp 1090 1093
imp 898 1094
all 1095
all 1096
all 1097
spec 946 832 959
spec 1098 841 1099
spec 1088 57 1100
spec 1078 824 1101
spec 1069 113 1102
mp 850 1103 965
+ 823 840
= 1105 823
+ 1 57
= 1107 57
+ 852 858
= 1109 852
+ 54 852
+ 61 858
+ 1111 1112
+ 61 852
= 1113 1114
imp 1110 1115
imp 1108 1116
+ 877 883
= 1118 8
+ 54 877
+ 61 883
+ 1120 1121
= 1122 893
imp 1119 1123
imp 1108 1124
all 1125
= 1107 20
+ 900 906
= 1128 8
+ 54 900
+ 61 906
+ 1130 1131
= 1132 372
imp 1129 1133
imp 1127 1134
all 1135
all 1136
+ 922 113
= 1138 8
+ 54 922
+ 61 113
+ 1140 1141
= 1142 372
imp 1139 1143
imp 1127 1144
all 1145
all 1146
all 1147
+ 54 128
+ 1149 1141
= 1150 372
imp 366 1151
imp 1127 1152
all 1153
all 1154
all 1155
all 1156
+ 1 237
= 1158 20
+ 1149 370
= 1160 372
imp 366 1161
imp 1159 1162
all 1163
all 1164
all 1165
all 1166
all 1167
spec 381 1 729
spec 1168 57 1169
spec 1157 823 1170
spec 1148 840 1171
spec 1137 57 1172
spec 1126 823 1173
spec 1117 128 1174
spec 6 57 729
mp 1108 1175 1176
+ 61 57
+ 54 1
+ 1178 1179
= 1180 1178
imp 850 1181
imp 850 1182
= 849 8
= 1180 893
imp 1184 1185
imp 850 1186
all 1187
= 1180 372
imp 1184 1189
imp 898 1190
all 1191
all 1192
+ 57 113
= 1194 8
+ 1178 930
= 1196 372
imp 1195 1197
imp 898 1198
all 1199
all 1200
all 1201
spec 946 57 959
spec 1202 1 1203
spec 1193 57 1204
spec 1188 57 1205
spec 1183 237 1206
mp 850 1207 965
mp 850 1208 965
mp 1106 1177 1209
mp 1060 1104 1210
mp 1014 1058 1211
mp 968 1012 1212
mp 848 966 1213
= 128 845
= 807 836
+ 818 856
= 751 1217
= 237 0
+ 1217 0
= 752 1220
imp 1219 1221
imp 1218 1222
= 771 8
= 362 0
= 772 11
imp 1225 1226
imp 1224 1227
all 1228
+ 588 237
+ 594 113
+ 1230 1231
+ 1232 128
= 1233 8
+ 1233 20
= 1235 11
imp 281 1236
imp 1234 1237
all 1238
all 1239
spec 351 807 729
spec 1240 128 1241
spec 1229 836 1242
spec 1223 845 1243
= 751 0
+ 837 834
+ 61 1246
+ 831 840
+ 838 1248
+ 355 1249
+ 818 1250
+ 54 1251
+ 1247 1252
+ 1246 1251
= 1254 835
+ 355 855
+ 839 858
+ 831 1257
+ 838 1258
+ 819 1259
+ 1256 1260
= 1261 856
+ 61 1256
+ 54 1260
+ 1263 1264
= 1265 869
imp 1262 1266
imp 850 1267
+ 838 880
+ 857 883
+ 839 1270
+ 831 1271
+ 820 1272
+ 1269 1273
= 1274 8
+ 61 1269
+ 54 1273
+ 1276 1277
= 1278 893
imp 1275 1279
imp 850 1280
all 1281
+ 831 903
+ 882 906
+ 857 1284
+ 839 1285
+ 821 1286
+ 1283 1287
= 1288 8
+ 61 1283
+ 54 1287
+ 1290 1291
= 1292 372
imp 1289 1293
imp 898 1294
all 1295
all 1296
+ 839 925
+ 1298 113
= 1299 8
+ 61 1298
+ 1301 930
= 1302 372
imp 1300 1303
imp 898 1304
all 1305
all 1306
all 1307
spec 946 1246 959
spec 1308 1251 1309
spec 1297 57 1310
spec 1282 835 1311
spec 1268 0 1312
mp 850 1313 965
+ 834 1250
= 1315 834
+ 855 1259
= 1317 855
+ 54 855
+ 61 1259
+ 1319 1320
= 1321 971
imp 1318 1322
imp 1108 1323
+ 880 1272
= 1325 8
+ 54 880
+ 61 1272
+ 1327 1328
= 1329 893
imp 1326 1330
imp 1108 1331
all 1332
+ 903 1286
= 1334 8
+ 54 903
+ 61 1286
+ 1336 1337
= 1338 372
imp 1335 1339
imp 1127 1340
all 1341
all 1342
+ 54 925
+ 1344 1141
= 1345 372
imp 998 1346
imp 1127 1347
all 1348
all 1349
all 1350
spec 1157 834 1170
spec 1351 1250 1352
spec 1343 57 1353
spec 1333 834 1354
spec 1324 8 1355
mp 1108 1356 1176
+ 833 1249
= 1358 833
+ 854 1258
= 1360 854
+ 54 1258
+ 1017 1362
= 1363 1017
imp 1361 1364
imp 850 1365
+ 879 1271
= 1367 8
+ 54 1271
+ 1026 1369
= 1370 893
imp 1368 1371
imp 850 1372
all 1373
+ 902 1285
= 1375 8
+ 54 1285
+ 1035 1377
= 1378 372
imp 1376 1379
imp 898 1380
all 1381
all 1382
spec 1052 1249 1053
spec 1383 57 1384
spec 1374 833 1385
spec 1366 20 1386
mp 850 1387 965
+ 832 1248
= 1389 832
+ 853 1257
= 1391 853
+ 54 1257
+ 1063 1393
= 1394 1063
imp 1392 1395
imp 850 1396
+ 878 1270
= 1398 8
+ 54 1270
+ 1072 1400
= 1401 893
imp 1399 1402
imp 850 1403
all 1404
+ 901 1284
= 1406 8
+ 54 1284
+ 1081 1408
= 1409 372
imp 1407 1410
imp 898 1411
all 1412
all 1413
spec 1098 1248 1099
spec 1414 57 1415
spec 1405 832 1416
spec 1397 113 1417
mp 850 1418 965
+ 1 1
= 1420 1
+ 54 858
+ 1111 1422
= 1423 1111
imp 1110 1424
imp 1421 1425
+ 54 883
+ 1120 1427
+ 54 8
= 1428 1429
imp 1119 1430
imp 1421 1431
all 1432
= 1420 20
+ 54 906
+ 1130 1435
= 1436 372
imp 1129 1437
imp 1434 1438
all 1439
all 1440
+ 1140 930
= 1442 372
imp 1139 1443
imp 1434 1444
all 1445
all 1446
all 1447
+ 1149 930
= 1449 372
imp 366 1450
imp 1434 1451
all 1452
all 1453
all 1454
all 1455
spec 1168 1 1169
spec 1456 823 1457
spec 1448 840 1458
spec 1441 1 1459
spec 1433 823 1460
spec 1426 128 1461
spec 3 1 729
mp 1421 1462 1463
mp 1106 1464 1209
mp 1390 1419 1465
mp 1359 1388 1466
mp 1316 1357 1467
mp 1255 1314 1468
= 8 1252
= 806 1247
+ 818 1256
= 750 1472
+ 1472 0
= 751 1474
imp 281 1475
imp 1473 1476
= 770 8
= 113 0
= 771 11
imp 1479 1480
imp 1478 1481
all 1482
= 1232 8
+ 1232 20
= 1485 11
imp 281 1486
imp 1484 1487
all 1488
all 1489
spec 351 806 729
spec 1490 8 1491
spec 1483 1247 1492
spec 1477 1252 1493
= 750 0
+ 839 57
+ 831 1496
+ 820 1497
+ 819 1498
+ 837 1499
+ 54 1500
+ 822 1
+ 831 1502
+ 838 1503
+ 355 1504
+ 837 1505
+ 61 1506
+ 1501 1507
+ 1500 1506
= 1509 1246
+ 857 57
+ 839 1511
+ 821 1512
+ 820 1513
+ 355 1514
+ 851 1
+ 839 1516
+ 831 1517
+ 838 1518
+ 355 1519
+ 1515 1520
= 1521 1256
+ 54 1515
+ 61 1520
+ 1523 1524
= 1525 1263
imp 1522 1526
imp 1108 1527
+ 882 57
+ 857 1529
+ 822 1530
+ 821 1531
+ 838 1532
+ 876 1
+ 857 1534
+ 839 1535
+ 831 1536
+ 838 1537
+ 1533 1538
= 1539 8
+ 54 1533
+ 61 1538
+ 1541 1542
= 1543 893
imp 1540 1544
imp 1108 1545
all 1546
+ 905 57
+ 882 1548
+ 851 1549
+ 822 1550
+ 831 1551
+ 899 1
+ 882 1553
+ 857 1554
+ 839 1555
+ 831 1556
+ 1552 1557
= 1558 8
+ 54 1552
+ 61 1557
+ 1560 1561
= 1562 372
imp 1559 1563
imp 1127 1564
all 1565
all 1566
* 1 614
+ 1568 57
+ 905 1569
+ 876 1570
+ 851 1571
+ 839 1572
+ 1573 113
= 1574 8
+ 54 1573
+ 1576 1141
= 1577 372
imp 1575 1578
imp 1127 1579
all 1580
all 1581
all 1582
spec 1157 1500 1170
spec 1583 1506 1584
spec 1567 57 1585
spec 1547 1246 1586
spec 1528 0 1587
mp 1108 1588 1176
+ 1499 1505
= 1590 834
+ 1514 1519
= 1592 855
+ 54 1514
+ 54 1519
+ 1594 1595
= 1596 1319
imp 1593 1597
imp 1421 1598
+ 1532 1537
= 1600 8
+ 54 1532
+ 54 1537
+ 1602 1603
= 1604 1429
imp 1601 1605
imp 1421 1606
all 1607
+ 1551 1556
= 1609 8
+ 54 1551
+ 54 1556
+ 1611 1612
= 1613 372
imp 1610 1614
imp 1434 1615
all 1616
all 1617
+ 1572 113
= 1619 8
+ 54 1572
+ 1621 930
= 1622 372
imp 1620 1623
imp 1434 1624
all 1625
all 1626
all 1627
spec 1456 1499 1457
spec 1628 1505 1629
spec 1618 1 1630
spec 1608 834 1631
spec 1599 8 1632
mp 1421 1633 1463
+ 1498 1504
= 1635 833
+ 1513 1518
= 1637 854
+ 61 1513
+ 54 1518
+ 1639 1640
= 1641 1017
imp 1638 1642
imp 850 1643
+ 1531 1536
= 1645 8
+ 61 1531
+ 54 1536
+ 1647 1648
= 1649 893
imp 1646 1650
imp 850 1651
all 1652
+ 1550 1555
= 1654 8
+ 61 1550
+ 54 1555
+ 1656 1657
= 1658 372
imp 1655 1659
imp 898 1660
all 1661
all 1662
+ 1571 113
= 1664 8
+ 61 1571
+ 1666 930
= 1667 372
imp 1665 1668
imp 898 1669
all 1670
all 1671
all 1672
spec 946 1498 959
spec 1673 1504 1674
spec 1663 57 1675
spec 1653 833 1676
spec 1644 20 1677
mp 850 1678 965
+ 1497 1503
= 1680 832
+ 1512 1517
= 1682 853
+ 61 1512
+ 54 1517
+ 1684 1685
= 1686 1063
imp 1683 1687
imp 850 1688
+ 1530 1535
= 1690 8
+ 61 1530
+ 54 1535
+ 1692 1693
= 1694 893
imp 1691 1695
imp 850 1696
all 1697
+ 1549 1554
= 1699 8
+ 61 1549
+ 54 1554
+ 1701 1702
= 1703 372
imp 1700 1704
imp 898 1705
all 1706
all 1707
+ 1570 113
= 1709 8
+ 61 1570
+ 1711 930
= 1712 372
imp 1710 1713
imp 898 1714
all 1715
all 1716
all 1717
spec 946 1497 959
spec 1718 1503 1719
spec 1708 57 1720
spec 1698 832 1721
spec 1689 113 1722
mp 850 1723 965
+ 1496 1502
= 1725 823
+ 1511 1516
= 1727 852
+ 54 1511
+ 54 1516
+ 1729 1730
= 1731 1111
imp 1728 1732
imp 1421 1733
+ 1529 1534
= 1735 8
+ 54 1529
+ 54 1534
+ 1737 1738
= 1739 1429
imp 1736 1740
imp 1421 1741
all 1742
+ 1548 1553
= 1744 8
+ 54 1548
+ 54 1553
+ 1746 1747
= 1748 372
imp 1745 1749
imp 1434 1750
all 1751
all 1752
+ 1569 113
= 1754 8
+ 54 1569
+ 1756 930
= 1757 372
imp 1755 1758
imp 1434 1759
all 1760
all 1761
all 1762
spec 1456 1496 1457
spec 1763 1502 1764
spec 1753 1 1765
spec 1743 823 1766
spec 1734 128 1767
mp 1421 1768 1463
+ 54 57
+ 61 1
+ 1770 1771
= 1772 1178
imp 850 1773
imp 1108 1774
= 1772 893
imp 1184 1776
imp 1108 1777
all 1778
= 1772 372
imp 1184 1780
imp 1127 1781
all 1782
all 1783
+ 1770 1141
= 1785 372
imp 1195 1786
imp 1127 1787
all 1788
all 1789
all 1790
spec 1157 57 1170
spec 1791 1 1792
spec 1784 57 1793
spec 1779 57 1794
spec 1775 237 1795
mp 1108 1796 1176
mp 850 1797 965
mp 1726 1769 1798
mp 1681 1724 1799
mp 1636 1679 1800
mp 1591 1634 1801
mp 1510 1589 1802
= 613 1507
= 805 1501
+ 837 1515
= 748 1806
= 749 0
+ 1806 0
= 750 1809
imp 1808 1810
imp 1807 1811
= 768 8
= 769 0
= 770 11
imp 1814 1815
imp 1813 1816
all 1817
= 1230 8
+ 1230 20
= 1820 11
imp 281 1821
imp 1819 1822
all 1823
all 1824
spec 351 805 729
spec 1825 613 1826
spec 1818 1501 1827
spec 1812 1507 1828
= 748 0
+ 355 1498
+ 837 1831
+ 54 1832
+ 819 1249
+ 837 1834
+ 54 1835
+ 1833 1836
+ 1832 1835
= 1838 1500
+ 838 1513
+ 355 1840
+ 820 1258
+ 355 1842
+ 1841 1843
= 1844 1515
+ 54 1841
+ 54 1843
+ 1846 1847
= 1848 1523
imp 1845 1849
imp 1421 1850
+ 831 1531
+ 838 1852
+ 821 1271
+ 838 1854
+ 1853 1855
= 1856 8
+ 54 1853
+ 54 1855
+ 1858 1859
= 1860 1429
imp 1857 1861
imp 1421 1862
all 1863
+ 839 1550
+ 831 1865
+ 822 1285
+ 831 1867
+ 1866 1868
= 1869 8
+ 54 1866
+ 54 1868
+ 1871 1872
= 1873 372
imp 1870 1874
imp 1434 1875
all 1876
all 1877
+ 857 1571
+ 839 1879
+ 1880 113
= 1881 8
+ 54 1880
+ 1883 930
= 1884 372
imp 1882 1885
imp 1434 1886
all 1887
all 1888
all 1889
spec 1456 1832 1457
spec 1890 1835 1891
spec 1878 1 1892
spec 1864 1500 1893
spec 1851 0 1894
mp 1421 1895 1463
+ 1831 1834
= 1897 1499
+ 1840 1842
= 1899 1514
+ 54 1840
+ 54 1842
+ 1901 1902
= 1903 1594
imp 1900 1904
imp 1421 1905
+ 1852 1854
= 1907 8
+ 54 1852
+ 54 1854
+ 1909 1910
= 1911 1429
imp 1908 1912
imp 1421 1913
all 1914
+ 1865 1867
= 1916 8
+ 54 1865
+ 54 1867
+ 1918 1919
= 1920 372
imp 1917 1921
imp 1434 1922
all 1923
all 1924
+ 1879 113
= 1926 8
+ 54 1879
+ 1928 930
= 1929 372
imp 1927 1930
imp 1434 1931
all 1932
all 1933
all 1934
spec 1456 1831 1457
spec 1935 1834 1936
spec 1925 1 1937
spec 1915 1499 1938
spec 1906 8 1939
mp 1421 1940 1463
+ 1498 1249
= 1942 1498
+ 1513 1258
= 1944 1513
+ 54 1513
+ 61 1258
+ 1946 1947
= 1948 1639
imp 1945 1949
imp 1108 1950
+ 1531 1271
= 1952 8
+ 54 1531
+ 61 1271
+ 1954 1955
= 1956 893
imp 1953 1957
imp 1108 1958
all 1959
+ 1550 1285
= 1961 8
+ 54 1550
+ 61 1285
+ 1963 1964
= 1965 372
imp 1962 1966
imp 1127 1967
all 1968
all 1969
+ 54 1571
+ 1971 1141
= 1972 372
imp 1665 1973
imp 1127 1974
all 1975
all 1976
all 1977
spec 1157 1498 1170
spec 1978 1249 1979
spec 1970 57 1980
spec 1960 1498 1981
spec 1951 20 1982
mp 1108 1983 1176
+ 1497 1248
= 1985 1497
+ 1512 1257
= 1987 1512
+ 1684 1393
= 1989 1684
imp 1988 1990
imp 850 1991
+ 1530 1270
= 1993 8
+ 1692 1400
= 1995 893
imp 1994 1996
imp 850 1997
all 1998
+ 1549 1284
= 2000 8
+ 1701 1408
= 2002 372
imp 2001 2003
imp 898 2004
all 2005
all 2006
spec 1718 1248 1719
spec 2007 57 2008
spec 1999 1497 2009
spec 1992 113 2010
mp 850 2011 965
+ 1496 840
= 2013 1496
+ 1511 858
= 2015 1511
+ 1729 1422
= 2017 1729
imp 2016 2018
imp 1421 2019
+ 1529 883
= 2021 8
+ 1737 1427
= 2023 1429
imp 2022 2024
imp 1421 2025
all 2026
+ 1548 906
= 2028 8
+ 1746 1435
= 2030 372
imp 2029 2031
imp 1434 2032
all 2033
all 2034
spec 1763 840 1764
spec 2035 1 2036
spec 2027 1496 2037
spec 2020 128 2038
mp 1421 2039 1463
+ 1770 1179
= 2041 1770
imp 850 2042
imp 1421 2043
= 2041 1429
imp 1184 2045
imp 1421 2046
all 2047
= 2041 372
imp 1184 2049
imp 1434 2050
all 2051
all 2052
+ 1770 930
= 2054 372
imp 1195 2055
imp 1434 2056
all 2057
all 2058
all 2059
spec 1456 57 1457
spec 2060 1 2061
spec 2053 1 2062
spec 2048 57 2063
spec 2044 237 2064
mp 1421 2065 1463
mp 850 2066 965
mp 2014 2040 2067
mp 1986 2012 2068
mp 1943 1984 2069
mp 1898 1941 2070
mp 1839 1896 2071
= 20 1836
= 258 1833
+ 837 1841
= 235 2075
+ 2075 0
= 748 2077
imp 1479 2078
imp 2076 2079
= 238 8
= 128 0
= 768 11
imp 2082 2083
imp 2081 2084
all 2085
= 588 8
+ 588 20
= 2088 11
imp 281 2089
imp 2087 2090
all 2091
all 2092
spec 351 258 729
spec 2093 20 2094
spec 2086 1833 2095
spec 2080 1836 2096
= 235 0
+ 57 128
= 2099 0
+ 838 1497
+ 355 2101
+ 837 2102
+ 54 2103
+ 820 1248
+ 355 2105
+ 837 2106
+ 54 2107
+ 2104 2108
+ 2103 2107
= 2110 1832
+ 831 1512
+ 838 2112
+ 355 2113
+ 821 1257
+ 838 2115
+ 355 2116
+ 2114 2117
= 2118 1841
+ 54 2114
+ 54 2117
+ 2120 2121
= 2122 1846
imp 2119 2123
imp 1421 2124
+ 839 1530
+ 831 2126
+ 838 2127
+ 822 1270
+ 831 2129
+ 838 2130
+ 2128 2131
= 2132 8
+ 54 2128
+ 54 2131
+ 2134 2135
= 2136 1429
imp 2133 2137
imp 1421 2138
all 2139
+ 857 1549
+ 839 2141
+ 831 2142
+ 851 1284
+ 839 2144
+ 831 2145
+ 2143 2146
= 2147 8
+ 54 2143
+ 54 2146
+ 2149 2150
= 2151 372
imp 2148 2152
imp 1434 2153
all 2154
all 2155
+ 882 1570
+ 857 2157
+ 839 2158
+ 2159 113
= 2160 8
+ 54 2159
+ 2162 930
= 2163 372
imp 2161 2164
imp 1434 2165
all 2166
all 2167
all 2168
spec 1456 2103 1457
spec 2169 2107 2170
spec 2156 1 2171
spec 2140 1832 2172
spec 2125 0 2173
mp 1421 2174 1463
+ 2102 2106
= 2176 1831
+ 2113 2116
= 2178 1840
+ 54 2113
+ 54 2116
+ 2180 2181
= 2182 1901
imp 2179 2183
imp 1421 2184
+ 2127 2130
= 2186 8
+ 54 2127
+ 54 2130
+ 2188 2189
= 2190 1429
imp 2187 2191
imp 1421 2192
all 2193
+ 2142 2145
= 2195 8
+ 54 2142
+ 54 2145
+ 2197 2198
= 2199 372
imp 2196 2200
imp 1434 2201
all 2202
all 2203
+ 2158 113
= 2205 8
+ 54 2158
+ 2207 930
= 2208 372
imp 2206 2209
imp 1434 2210
all 2211
all 2212
all 2213
spec 1456 2102 1457
spec 2214 2106 2215
spec 2204 1 2216
spec 2194 1831 2217
spec 2185 8 2218
mp 1421 2219 1463
+ 2101 2105
= 2221 1498
+ 2112 2115
= 2223 1513
+ 54 2112
+ 54 2115
+ 2225 2226
= 2227 1946
imp 2224 2228
imp 1421 2229
+ 2126 2129
= 2231 8
+ 54 2126
+ 54 2129
+ 2233 2234
= 2235 1429
imp 2232 2236
imp 1421 2237
all 2238
+ 2141 2144
= 2240 8
+ 54 2141
+ 54 2144
+ 2242 2243
= 2244 372
imp 2241 2245
imp 1434 2246
all 2247
all 2248
+ 2157 113
= 2250 8
+ 54 2157
+ 2252 930
= 2253 372
imp 2251 2254
imp 1434 2255
all 2256
all 2257
all 2258
spec 1456 2101 1457
spec 2259 2105 2260
spec 2249 1 2261
spec 2239 1498 2262
spec 2230 20 2263
mp 1421 2264 1463
+ 54 1512
+ 61 1257
+ 2266 2267
= 2268 1684
imp 1988 2269
imp 1108 2270
+ 54 1530
+ 61 1270
+ 2272 2273
= 2274 893
imp 1994 2275
imp 1108 2276
all 2277
+ 54 1549
+ 61 1284
+ 2279 2280
= 2281 372
imp 2001 2282
imp 1127 2283
all 2284
all 2285
+ 54 1570
+ 2287 1141
= 2288 372
imp 1710 2289
imp 1127 2290
all 2291
all 2292
all 2293
spec 1157 1497 1170
spec 2294 1248 2295
spec 2286 57 2296
spec 2278 1497 2297
spec 2271 113 2298
mp 1108 2299 1176
mp 1986 2300 2068
mp 2222 2265 2301
mp 2177 2220 2302
mp 2111 2175 2303
= 113 2108
= 57 2104
+ 837 2114
= 57 2307
+ 2307 0
= 2099 2309
imp 2082 2310
imp 2308 2311
= 57 8
= 947 11
imp 1219 2314
imp 2313 2315
all 2316
+ 57 20
= 2318 11
imp 281 2319
imp 2313 2320
all 2321
all 2322
spec 351 57 729
spec 2323 113 2324
spec 2317 2104 2325
spec 2312 2108 2326
= 57 2103
= 57 0
+ 837 0
= 57 2330
imp 2329 2331
spec 360 0 729
spec 359 57 2333
spec 2332 2103 2334
= 57 2102
= 57 356
imp 2329 2337
+ 838 0
= 8 2339
imp 105 2340
all 2341
spec 360 8 729
spec 2342 57 2343
spec 2338 2102 2344
= 57 2101
= 57 2339
imp 2329 2347
+ 831 0
= 8 2349
imp 105 2350
all 2351
spec 360 20 729
spec 2352 57 2353
spec 2348 2101 2354
= 57 1497
= 57 2349
imp 2329 2357
+ 839 0
= 8 2359
imp 105 2360
all 2361
spec 360 113 729
spec 2362 57 2363
spec 2358 1497 2364
= 57 1496
= 57 2359
imp 2329 2367
+ 857 0
= 8 2369
imp 105 2370
all 2371
spec 360 128 729
spec 2372 57 2373
spec 2368 1496 2374
= 57 57
= 57 2369
imp 2329 2377
+ 882 0
= 8 2379
imp 105 2380
all 2381
spec 360 237 729
spec 2382 57 2383
spec 2378 57 2384
refl 57
law 2386
mp 2376 2385 2387
mp 2366 2375 2388
mp 2356 2365 2389
mp 2346 2355 2390
mp 2336 2345 2391
mp 2328 2335 2392
mp 2306 2327 2393
+ 837 2117
= 0 2395
= 2395 0
+ 1 113
spec 6 113 729
+ 1 2107
+ 1 2117
= 2401 5
= 2117 0
+ 1 2106
+ 1 2116
= 2405 5
= 2116 0
+ 1 2105
+ 1 2115
= 2409 5
= 2115 0
+ 113 1
add0 113
law 2413
+ 113 1248
+ 128 1257
= 2416 129
= 1257 0
add0 1
law 2419
+ 1 840
+ 1 858
= 2422 5
= 858 0
= 858 2
spec 55 237 729
refl 840
law 2427
subst 2425 839 1 2426 2428
subst 2424 1420 1 2420 2429
refl 2421
law 2431
subst 2423 840 1 2430 2432
+ 0 858
= 1257 2434
spec 55 128 729
refl 1248
law 2437
subst 2435 831 1 2436 2438
subst 2418 2421 1420 2433 2439
subst 2418 1420 1 2420 2440
refl 2415
law 2442
subst 2417 1248 1 2441 2443
+ 0 1257
= 2115 2445
spec 62 113 729
refl 2105
law 2448
subst 2446 820 113 2447 2449
subst 2411 2415 2412 2444 2450
subst 2411 2412 113 2414 2451
refl 2408
law 2453
subst 2410 2105 113 2452 2454
+ 0 2115
= 2116 2456
spec 55 20 729
refl 2106
law 2459
subst 2457 355 1 2458 2460
subst 2407 2408 2398 2455 2461
subst 2407 2398 113 2399 2462
refl 2404
law 2464
subst 2406 2106 113 2463 2465
+ 0 2116
= 2117 2467
spec 55 8 729
refl 2107
law 2470
subst 2468 837 1 2469 2471
subst 2403 2404 2398 2466 2472
subst 2403 2398 113 2399 2473
refl 2400
law 2475
subst 2402 2107 113 2474 2476
+ 0 2117
= 2395 2478
spec 55 0 729
refl 2108
law 2481
subst 2479 54 1 2480 2482
subst 2397 2400 2398 2477 2483
subst 2397 2398 113 2399 2484
subst 2396 2108 113 2485 2482
mp 2305 2394 2486
subst 2100 2109 1833 2304 2487
spec 353 113 729
subst 2098 1194 1833 2488 2489
mp 2074 2097 2490
+ 837 1843
= 0 2492
= 2492 0
+ 1 20
spec 6 20 729
+ 1 1835
+ 1 1843
= 2498 5
= 1843 0
+ 1 1834
+ 1 1842
= 2502 5
= 1842 0
+ 20 1
add0 20
law 2506
+ 20 1249
+ 113 1258
= 2509 114
= 1258 0
+ 1 1248
+ 1 1257
= 2513 5
refl 2512
law 2515
subst 2514 1248 1 2441 2516
= 1258 2445
spec 55 113 729
refl 1249
law 2520
subst 2518 838 1 2519 2521
subst 2511 2512 1420 2517 2522
subst 2511 1420 1 2420 2523
refl 2508
law 2525
subst 2510 1249 1 2524 2526
+ 0 1258
= 1842 2528
spec 62 20 729
refl 1834
law 2531
subst 2529 819 20 2530 2532
subst 2504 2508 2505 2527 2533
subst 2504 2505 20 2507 2534
refl 2501
law 2536
subst 2503 1834 20 2535 2537
+ 0 1842
= 1843 2539
refl 1835
law 2541
subst 2540 837 1 2469 2542
subst 2500 2501 2495 2538 2543
subst 2500 2495 20 2496 2544
refl 2497
law 2546
subst 2499 1835 20 2545 2547
+ 0 1843
= 2492 2549
refl 1836
law 2551
subst 2550 54 1 2480 2552
subst 2494 2497 2495 2548 2553
subst 2494 2495 20 2496 2554
subst 2493 1836 20 2555 2552
mp 2073 2491 2556
subst 1830 1837 1501 2072 2557
mp 1805 1829 2558
+ 54 1506
+ 837 1250
+ 61 2561
+ 2560 2562
+ 1506 2561
= 2564 1506
+ 355 1259
+ 1520 2566
= 2567 1520
+ 54 1520
+ 61 2566
+ 2569 2570
= 2571 1524
imp 2568 2572
imp 1108 2573
+ 838 1272
+ 1538 2575
= 2576 8
+ 54 1538
+ 61 2575
+ 2578 2579
= 2580 893
imp 2577 2581
imp 1108 2582
all 2583
+ 831 1286
+ 1557 2585
= 2586 8
+ 54 1557
+ 61 2585
+ 2588 2589
= 2590 372
imp 2587 2591
imp 1127 2592
all 2593
all 2594
+ 921 1
+ 905 2596
+ 882 2597
+ 857 2598
+ 839 2599
+ 2600 113
= 2601 8
+ 54 2600
+ 2603 1141
= 2604 372
imp 2602 2605
imp 1127 2606
all 2607
all 2608
all 2609
spec 1157 1506 1170
spec 2610 2561 2611
spec 2595 57 2612
spec 2584 1506 2613
spec 2574 0 2614
mp 1108 2615 1176
+ 1505 1250
= 2617 1505
+ 1519 1259
= 2619 1519
+ 54 1259
+ 1595 2621
= 2622 1595
imp 2620 2623
imp 1421 2624
+ 1537 1272
= 2626 8
+ 54 1272
+ 1603 2628
= 2629 1429
imp 2627 2630
imp 1421 2631
all 2632
+ 1556 1286
= 2634 8
+ 54 1286
+ 1612 2636
= 2637 372
imp 2635 2638
imp 1434 2639
all 2640
all 2641
+ 2599 113
= 2643 8
+ 54 2599
+ 2645 930
= 2646 372
imp 2644 2647
imp 1434 2648
all 2649
all 2650
all 2651
spec 1456 1505 1457
spec 2652 1250 2653
spec 2642 1 2654
spec 2633 1505 2655
spec 2625 8 2656
mp 1421 2657 1463
+ 1504 1249
= 2659 1504
+ 1518 1258
= 2661 1518
+ 1640 1362
= 2663 1640
imp 2662 2664
imp 1421 2665
+ 1536 1271
= 2667 8
+ 1648 1369
= 2669 1429
imp 2668 2670
imp 1421 2671
all 2672
+ 1555 1285
= 2674 8
+ 1657 1377
= 2676 372
imp 2675 2677
imp 1434 2678
all 2679
all 2680
+ 2598 113
= 2682 8
+ 54 2598
+ 2684 930
= 2685 372
imp 2683 2686
imp 1434 2687
all 2688
all 2689
all 2690
spec 1456 1504 1457
spec 2691 1249 2692
spec 2681 1 2693
spec 2673 1504 2694
spec 2666 20 2695
mp 1421 2696 1463
+ 1503 1248
= 2698 1503
+ 1517 1257
= 2700 1517
+ 1685 1393
= 2702 1685
imp 2701 2703
imp 1421 2704
+ 1535 1270
= 2706 8
+ 1693 1400
= 2708 1429
imp 2707 2709
imp 1421 2710
all 2711
+ 1554 1284
= 2713 8
+ 1702 1408
= 2715 372
imp 2714 2716
imp 1434 2717
all 2718
all 2719
+ 2597 113
= 2721 8
+ 54 2597
+ 2723 930
= 2724 372
imp 2722 2725
imp 1434 2726
all 2727
all 2728
all 2729
spec 1456 1503 1457
spec 2730 1248 2731
spec 2720 1 2732
spec 2712 1503 2733
spec 2705 113 2734
mp 1421 2735 1463
+ 1502 840
= 2737 1502
+ 1516 858
= 2739 1516
+ 1730 1422
= 2741 1730
imp 2740 2742
imp 1421 2743
+ 1534 883
= 2745 8
+ 1738 1427
= 2747 1429
imp 2746 2748
imp 1421 2749
all 2750
+ 1553 906
= 2752 8
+ 1747 1435
= 2754 372
imp 2753 2755
imp 1434 2756
all 2757
all 2758
+ 2596 113
= 2760 8
+ 54 2596
+ 2762 930
= 2763 372
imp 2761 2764
imp 1434 2765
all 2766
all 2767
all 2768
spec 1456 1502 1457
spec 2769 840 2770
spec 2759 1 2771
spec 2751 1502 2772
spec 2744 128 2773
mp 1421 2774 1463
+ 1771 1179
= 2776 1771
imp 1421 2777
imp 850 2778
= 1420 8
= 2776 893
imp 2780 2781
imp 850 2782
all 2783
= 2776 372
imp 2780 2785
imp 898 2786
all 2787
all 2788
= 2398 8
+ 1771 930
= 2791 372
imp 2790 2792
imp 898 2793
all 2794
all 2795
all 2796
spec 946 1 959
spec 2797 1 2798
spec 2789 57 2799
spec 2784 1 2800
spec 2779 237 2801
mp 850 2802 965
mp 1421 2803 1463
mp 2738 2775 2804
mp 2699 2736 2805
mp 2660 2697 2806
mp 2618 2658 2807
mp 2565 2616 2808
= 0 2562
= 237 2560
+ 837 1520
= 362 2812
+ 2812 0
= 749 2814
imp 105 2815
imp 2813 2816
= 519 8
= 769 11
imp 281 2819
imp 2818 2820
all 2821
= 594 8
+ 594 20
= 2824 11
imp 281 2825
imp 2823 2826
all 2827
all 2828
spec 351 237 729
spec 2829 0 2830
spec 2822 2560 2831
spec 2817 2562 2832
= 0 2812
= 2812 0
spec 6 237 729
+ 1 1506
+ 1 1520
= 2838 5
= 1520 0
+ 1 1505
+ 1 1519
= 2842 5
= 1519 0
+ 1 1504
+ 1 1518
= 2846 5
= 1518 0
+ 1 1503
+ 1 1517
= 2850 5
= 1517 0
+ 1 1502
+ 1 1516
= 2854 5
= 1516 0
+ 237 1
add0 237
law 2858
= 1516 2
spec 62 237 729
refl 1502
law 2862
subst 2860 822 237 2861 2863
subst 2856 2857 237 2859 2864
refl 2853
law 2866
subst 2855 1502 237 2865 2867
+ 0 1516
= 1517 2869
refl 1503
law 2871
subst 2870 831 1 2436 2872
subst 2852 2853 1158 2868 2873
subst 2852 1158 237 2836 2874
refl 2849
law 2876
subst 2851 1503 237 2875 2877
+ 0 1517
= 1518 2879
refl 1504
law 2881
subst 2880 838 1 2519 2882
subst 2848 2849 1158 2878 2883
subst 2848 1158 237 2836 2884
refl 2845
law 2886
subst 2847 1504 237 2885 2887
+ 0 1518
= 1519 2889
refl 1505
law 2891
subst 2890 355 1 2458 2892
subst 2844 2845 1158 2888 2893
subst 2844 1158 237 2836 2894
refl 2841
law 2896
subst 2843 1505 237 2895 2897
+ 0 1519
= 1520 2899
refl 1506
law 2901
subst 2900 837 1 2469 2902
subst 2840 2841 1158 2898 2903
subst 2840 1158 237 2836 2904
refl 2837
law 2906
subst 2839 1506 237 2905 2907
+ 0 1520
= 2812 2909
refl 2560
law 2911
subst 2910 54 1 2480 2912
subst 2835 2837 1158 2908 2913
subst 2835 1158 237 2836 2914
subst 2834 2560 237 2915 2912
mp 2811 2833 2916
+ 818 2566
= 0 2918
= 2918 0
add0 0
law 2921
+ 0 2561
+ 8 2566
= 2924 11
= 2566 0
+ 1 1250
+ 1 1259
= 2928 5
= 1259 0
+ 1 1249
+ 1 1258
= 2932 5
refl 2931
law 2934
subst 2933 1249 1 2524 2935
= 1259 2528
refl 1250
law 2938
subst 2937 355 1 2458 2939
subst 2930 2931 1420 2936 2940
subst 2930 1420 1 2420 2941
refl 2927
law 2943
subst 2929 1250 1 2942 2944
+ 0 1259
= 2566 2946
refl 2561
law 2948
subst 2947 837 1 2469 2949
subst 2926 2927 1420 2945 2950
subst 2926 1420 1 2420 2951
refl 2923
law 2953
subst 2925 2561 1 2952 2954
+ 0 2566
= 2918 2956
spec 62 0 729
refl 2562
law 2959
subst 2957 61 0 2958 2960
subst 2920 2923 2 2955 2961
subst 2920 2 0 2922 2962
subst 2919 2562 0 2963 2960
mp 2810 2917 2964
subst 1808 2563 1507 2809 2965
mp 1804 2559 2966
subst 1495 1508 1247 1803 2967
mp 1471 1494 2968
+ 837 1260
= 0 2970
= 2970 0
+ 1 8
spec 6 8 729
+ 1 1251
+ 1 1260
= 2976 5
= 1260 0
+ 8 1
add0 8
law 2980
+ 8 1250
+ 20 1259
= 2983 28
refl 2982
law 2985
subst 2984 1250 1 2942 2986
= 1260 2946
spec 62 8 729
refl 1251
law 2990
subst 2988 818 8 2989 2991
subst 2978 2982 2979 2987 2992
subst 2978 2979 8 2981 2993
refl 2975
law 2995
subst 2977 1251 8 2994 2996
+ 0 1260
= 2970 2998
refl 1252
law 3000
subst 2999 54 1 2480 3001
subst 2972 2975 2973 2997 3002
subst 2972 2973 8 2974 3003
subst 2971 1252 8 3004 3001
mp 1470 2969 3005
subst 1245 1253 836 1469 3006
mp 1216 1244 3007
+ 837 862
= 0 3009
= 3009 0
+ 1 128
spec 6 128 729
+ 1 844
+ 1 862
= 3015 5
= 862 0
+ 1 843
+ 1 861
= 3019 5
= 861 0
+ 1 842
+ 1 860
= 3023 5
= 860 0
+ 1 841
+ 1 859
= 3027 5
= 859 0
+ 128 1
add0 128
law 3031
+ 128 840
+ 237 858
= 3034 613
refl 3033
law 3036
subst 3035 840 1 2430 3037
= 859 2434
spec 62 128 729
refl 841
law 3041
subst 3039 821 128 3040 3042
subst 3029 3033 3030 3038 3043
subst 3029 3030 128 3032 3044
refl 3026
law 3046
subst 3028 841 128 3045 3047
+ 0 859
= 860 3049
refl 842
law 3051
subst 3050 838 1 2519 3052
subst 3025 3026 3012 3048 3053
subst 3025 3012 128 3013 3054
refl 3022
law 3056
subst 3024 842 128 3055 3057
+ 0 860
= 861 3059
refl 843
law 3061
subst 3060 355 1 2458 3062
subst 3021 3022 3012 3058 3063
subst 3021 3012 128 3013 3064
refl 3018
law 3066
subst 3020 843 128 3065 3067
+ 0 861
= 862 3069
refl 844
law 3071
subst 3070 837 1 2469 3072
subst 3017 3018 3012 3068 3073
subst 3017 3012 128 3013 3074
refl 3014
law 3076
subst 3016 844 128 3075 3077
+ 0 862
= 3009 3079
refl 845
law 3081
subst 3080 54 1 2480 3082
subst 3011 3014 3012 3078 3083
subst 3011 3012 128 3013 3084
subst 3010 845 128 3085 3082
mp 1215 3008 3086
subst 830 846 828 1214 3087
refl 808
law 3089
subst 829 808 828 3088 3090
+ 54 2561
+ 828 3092
+ 827 2561
= 3094 827
+ 867 2566
= 3096 867
+ 54 2566
+ 872 3098
= 3099 872
imp 3097 3100
imp 850 3101
+ 851 877
+ 822 3103
+ 821 3104
+ 820 3105
+ 3106 2575
= 3107 8
+ 61 3106
+ 54 2575
+ 3109 3110
= 3111 893
imp 3108 3112
imp 850 3113
all 3114
+ 876 900
+ 851 3116
+ 822 3117
+ 821 3118
+ 3119 2585
= 3120 8
+ 61 3119
+ 54 2585
+ 3122 3123
= 3124 372
imp 3121 3125
imp 898 3126
all 3127
all 3128
+ 899 922
+ 876 3130
+ 851 3131
+ 822 3132
+ 3133 113
= 3134 8
+ 61 3133
+ 3136 930
= 3137 372
imp 3135 3138
imp 898 3139
all 3140
all 3141
all 3142
spec 946 827 959
spec 3143 2561 3144
spec 3129 57 3145
spec 3115 827 3146
spec 3102 0 3147
mp 850 3148 965
+ 826 1250
= 3150 826
+ 866 1259
= 3152 866
+ 974 2621
= 3154 974
imp 3153 3155
imp 850 3156
+ 3105 1272
= 3158 8
+ 61 3105
+ 3160 2628
= 3161 893
imp 3159 3162
imp 850 3163
all 3164
+ 3118 1286
= 3166 8
+ 61 3118
+ 3168 2636
= 3169 372
imp 3167 3170
imp 898 3171
all 3172
all 3173
+ 3132 113
= 3175 8
+ 61 3132
+ 3177 930
= 3178 372
imp 3176 3179
imp 898 3180
all 3181
all 3182
all 3183
spec 946 826 959
spec 3184 1250 3185
spec 3174 57 3186
spec 3165 826 3187
spec 3157 8 3188
mp 850 3189 965
+ 825 1249
= 3191 825
+ 865 1258
= 3193 865
+ 1020 1362
= 3195 1020
imp 3194 3196
imp 850 3197
+ 3104 1271
= 3199 8
+ 61 3104
+ 3201 1369
= 3202 893
imp 3200 3203
imp 850 3204
all 3205
+ 3117 1285
= 3207 8
+ 61 3117
+ 3209 1377
= 3210 372
imp 3208 3211
imp 898 3212
all 3213
all 3214
+ 3131 113
= 3216 8
+ 61 3131
+ 3218 930
= 3219 372
imp 3217 3220
imp 898 3221
all 3222
all 3223
all 3224
spec 946 825 959
spec 3225 1249 3226
spec 3215 57 3227
spec 3206 825 3228
spec 3198 20 3229
mp 850 3230 965
+ 824 1248
= 3232 824
+ 864 1257
= 3234 864
+ 1066 1393
= 3236 1066
imp 3235 3237
imp 850 3238
+ 3103 1270
= 3240 8
+ 61 3103
+ 3242 1400
= 3243 893
imp 3241 3244
imp 850 3245
all 3246
+ 3116 1284
= 3248 8
+ 61 3116
+ 3250 1408
= 3251 372
imp 3249 3252
imp 898 3253
all 3254
all 3255
+ 3130 113
= 3257 8
+ 61 3130
+ 3259 930
= 3260 372
imp 3258 3261
imp 898 3262
all 3263
all 3264
all 3265
spec 946 824 959
spec 3266 1248 3267
spec 3256 57 3268
spec 3247 824 3269
spec 3239 113 3270
mp 850 3271 965
+ 1114 1422
= 3273 1114
imp 1110 3274
imp 850 3275
+ 61 877
+ 3277 1427
= 3278 893
imp 1119 3279
imp 850 3280
all 3281
+ 61 900
+ 3283 1435
= 3284 372
imp 1129 3285
imp 898 3286
all 3287
all 3288
+ 61 922
+ 3290 930
= 3291 372
imp 1139 3292
imp 898 3293
all 3294
all 3295
all 3296
spec 946 823 959
spec 3297 840 3298
spec 3289 57 3299
spec 3282 823 3300
spec 3276 128 3301
mp 850 3302 965
mp 1106 3303 1209
mp 3233 3272 3304
mp 3192 3231 3305
mp 3151 3190 3306
mp 3095 3149 3307
= 1 3092
= 809 828
+ 818 867
= 737 3311
= 1 0
+ 3311 0
= 816 3314
imp 3313 3315
imp 3312 3316
= 766 8
+ 766 1
= 3319 11
imp 3313 3320
imp 3318 3321
all 3322
= 792 8
+ 792 20
= 3325 11
imp 281 3326
imp 3324 3327
all 3328
all 3329
spec 351 809 729
spec 3330 1 3331
spec 3323 828 3332
spec 3317 3092 3333
= 737 0
+ 57 746
+ 57 736
= 3337 0
+ 821 1502
+ 820 3339
+ 819 3340
+ 818 3341
+ 61 3342
+ 2104 3343
+ 2103 3342
= 3345 827
+ 822 1516
+ 821 3347
+ 820 3348
+ 819 3349
+ 2114 3350
= 3351 867
+ 61 3350
+ 2120 3353
= 3354 872
imp 3352 3355
imp 1108 3356
+ 851 1534
+ 822 3358
+ 821 3359
+ 820 3360
+ 2128 3361
= 3362 8
+ 61 3361
+ 2134 3364
= 3365 893
imp 3363 3366
imp 1108 3367
all 3368
+ 876 1553
+ 851 3370
+ 822 3371
+ 821 3372
+ 2143 3373
= 3374 8
+ 61 3373
+ 2149 3376
= 3377 372
imp 3375 3378
imp 1127 3379
all 3380
all 3381
+ 2162 1141
= 3383 372
imp 2161 3384
imp 1127 3385
all 3386
all 3387
all 3388
spec 1157 2103 1170
spec 3389 3342 3390
spec 3382 57 3391
spec 3369 827 3392
spec 3357 0 3393
mp 1108 3394 1176
+ 2102 3341
= 3396 826
+ 2113 3349
= 3398 866
+ 61 3349
+ 2180 3400
= 3401 974
imp 3399 3402
imp 1108 3403
+ 2127 3360
= 3405 8
+ 61 3360
+ 2188 3407
= 3408 893
imp 3406 3409
imp 1108 3410
all 3411
+ 2142 3372
= 3413 8
+ 61 3372
+ 2197 3415
= 3416 372
imp 3414 3417
imp 1127 3418
all 3419
all 3420
+ 2207 1141
= 3422 372
imp 2206 3423
imp 1127 3424
all 3425
all 3426
all 3427
spec 1157 2102 1170
spec 3428 3341 3429
spec 3421 57 3430
spec 3412 826 3431
spec 3404 8 3432
mp 1108 3433 1176
+ 2101 3340
= 3435 825
+ 2112 3348
= 3437 865
+ 61 3348
+ 2225 3439
= 3440 1020
imp 3438 3441
imp 1108 3442
+ 2126 3359
= 3444 8
+ 61 3359
+ 2233 3446
= 3447 893
imp 3445 3448
imp 1108 3449
all 3450
+ 2141 3371
= 3452 8
+ 61 3371
+ 2242 3454
= 3455 372
imp 3453 3456
imp 1127 3457
all 3458
all 3459
+ 2252 1141
= 3461 372
imp 2251 3462
imp 1127 3463
all 3464
all 3465
all 3466
spec 1157 2101 1170
spec 3467 3340 3468
spec 3460 57 3469
spec 3451 825 3470
spec 3443 20 3471
mp 1108 3472 1176
+ 1497 3339
= 3474 824
+ 1512 3347
= 3476 864
+ 61 3347
+ 2266 3478
= 3479 1066
imp 3477 3480
imp 1108 3481
+ 1530 3358
= 3483 8
+ 61 3358
+ 2272 3485
= 3486 893
imp 3484 3487
imp 1108 3488
all 3489
+ 1549 3370
= 3491 8
+ 61 3370
+ 2279 3493
= 3494 372
imp 3492 3495
imp 1127 3496
all 3497
all 3498
spec 2294 3339 2295
spec 3499 57 3500
spec 3490 824 3501
spec 3482 113 3502
mp 1108 3503 1176
+ 61 1516
+ 1729 3505
= 3506 1114
imp 1728 3507
imp 1108 3508
+ 61 1534
+ 1737 3510
= 3511 893
imp 1736 3512
imp 1108 3513
all 3514
+ 61 1553
+ 1746 3516
= 3517 372
imp 1745 3518
imp 1127 3519
all 3520
all 3521
+ 1756 1141
= 3523 372
imp 1755 3524
imp 1127 3525
all 3526
all 3527
all 3528
spec 1157 1496 1170
spec 3529 1502 3530
spec 3522 57 3531
spec 3515 823 3532
spec 3509 128 3533
mp 1108 3534 1176
mp 1726 3535 1798
mp 3475 3504 3536
mp 3436 3473 3537
mp 3397 3434 3538
mp 3346 3395 3539
= 746 3343
= 736 0
= 3337 2309
imp 3542 3543
imp 2308 3544
= 765 0
+ 57 765
= 3547 11
imp 3546 3548
imp 2313 3549
all 3550
spec 2323 746 2324
spec 3551 2104 3552
spec 3545 3343 3553
mp 2306 3554 2393
+ 837 3341
+ 61 3556
+ 3557 1252
+ 3556 1251
= 3559 3342
+ 355 3349
+ 3561 1260
= 3562 3350
+ 61 3561
+ 3564 1264
= 3565 3353
imp 3563 3566
imp 850 3567
+ 838 3360
+ 3569 1273
= 3570 8
+ 61 3569
+ 3572 1277
= 3573 893
imp 3571 3574
imp 850 3575
all 3576
+ 831 3372
+ 3578 1287
= 3579 8
+ 61 3578
+ 3581 1291
= 3582 372
imp 3580 3583
imp 898 3584
all 3585
all 3586
+ 899 2596
+ 876 3588
+ 851 3589
+ 839 3590
+ 3591 113
= 3592 8
+ 61 3591
+ 3594 930
= 3595 372
imp 3593 3596
imp 898 3597
all 3598
all 3599
all 3600
spec 946 3556 959
spec 3601 1251 3602
spec 3587 57 3603
spec 3577 3342 3604
spec 3568 0 3605
mp 850 3606 965
+ 3341 1250
= 3608 3341
+ 3349 1259
= 3610 3349
+ 54 3349
+ 3612 1320
= 3613 3400
imp 3611 3614
imp 1108 3615
+ 3360 1272
= 3617 8
+ 54 3360
+ 3619 1328
= 3620 893
imp 3618 3621
imp 1108 3622
all 3623
+ 3372 1286
= 3625 8
+ 54 3372
+ 3627 1337
= 3628 372
imp 3626 3629
imp 1127 3630
all 3631
all 3632
+ 3590 113
= 3634 8
+ 54 3590
+ 3636 1141
= 3637 372
imp 3635 3638
imp 1127 3639
all 3640
all 3641
all 3642
spec 1157 3341 1170
spec 3643 1250 3644
spec 3633 57 3645
spec 3624 3341 3646
spec 3616 8 3647
mp 1108 3648 1176
+ 3340 1249
= 3650 3340
+ 3348 1258
= 3652 3348
+ 3439 1362
= 3654 3439
imp 3653 3655
imp 850 3656
+ 3359 1271
= 3658 8
+ 3446 1369
= 3660 893
imp 3659 3661
imp 850 3662
all 3663
+ 3371 1285
= 3665 8
+ 3454 1377
= 3667 372
imp 3666 3668
imp 898 3669
all 3670
all 3671
+ 3589 113
= 3673 8
+ 61 3589
+ 3675 930
= 3676 372
imp 3674 3677
imp 898 3678
all 3679
all 3680
all 3681
spec 946 3340 959
spec 3682 1249 3683
spec 3672 57 3684
spec 3664 3340 3685
spec 3657 20 3686
mp 850 3687 965
+ 3339 1248
= 3689 3339
+ 3347 1257
= 3691 3347
+ 3478 1393
= 3693 3478
imp 3692 3694
imp 850 3695
+ 3358 1270
= 3697 8
+ 3485 1400
= 3699 893
imp 3698 3700
imp 850 3701
all 3702
+ 3370 1284
= 3704 8
+ 3493 1408
= 3706 372
imp 3705 3707
imp 898 3708
all 3709
all 3710
+ 3588 113
= 3712 8
+ 61 3588
+ 3714 930
= 3715 372
imp 3713 3716
imp 898 3717
all 3718
all 3719
all 3720
spec 946 3339 959
spec 3721 1248 3722
spec 3711 57 3723
spec 3703 3339 3724
spec 3696 113 3725
mp 850 3726 965
+ 3505 1422
= 3728 3505
imp 2740 3729
imp 850 3730
+ 3510 1427
= 3732 893
imp 2746 3733
imp 850 3734
all 3735
+ 3516 1435
= 3737 372
imp 2753 3738
imp 898 3739
all 3740
all 3741
+ 61 2596
+ 3743 930
= 3744 372
imp 2761 3745
imp 898 3746
all 3747
all 3748
all 3749
spec 946 1502 959
spec 3750 840 3751
spec 3742 57 3752
spec 3736 1502 3753
spec 3731 128 3754
mp 850 3755 965
mp 2738 3756 2804
mp 3690 3727 3757
mp 3651 3688 3758
mp 3609 3649 3759
mp 3560 3607 3760
= 745 3557
+ 818 3561
= 735 3763
+ 3763 0
= 736 3765
imp 281 3766
imp 3764 3767
= 764 8
= 765 11
imp 1479 3770
imp 3769 3771
all 3772
= 790 8
+ 790 20
= 3775 11
imp 281 3776
imp 3774 3777
all 3778
all 3779
spec 351 745 729
spec 3780 8 3781
spec 3773 3557 3782
spec 3768 1252 3783
= 735 0
+ 54 3556
+ 3786 2562
+ 3556 2561
= 3788 3556
+ 3561 2566
= 3790 3561
+ 54 3561
+ 3792 2570
= 3793 3564
imp 3791 3794
imp 1108 3795
+ 3569 2575
= 3797 8
+ 54 3569
+ 3799 2579
= 3800 893
imp 3798 3801
imp 1108 3802
all 3803
+ 3578 2585
= 3805 8
+ 54 3578
+ 3807 2589
= 3808 372
imp 3806 3809
imp 1127 3810
all 3811
all 3812
+ 54 3591
+ 3814 1141
= 3815 372
imp 3593 3816
imp 1127 3817
all 3818
all 3819
all 3820
spec 1157 3556 1170
spec 3821 2561 3822
spec 3813 57 3823
spec 3804 3556 3824
spec 3796 0 3825
mp 1108 3826 1176
+ 3612 2621
= 3828 3612
imp 3611 3829
imp 1421 3830
+ 3619 2628
= 3832 1429
imp 3618 3833
imp 1421 3834
all 3835
+ 3627 2636
= 3837 372
imp 3626 3838
imp 1434 3839
all 3840
all 3841
+ 3636 930
= 3843 372
imp 3635 3844
imp 1434 3845
all 3846
all 3847
all 3848
spec 1456 3341 1457
spec 3849 1250 3850
spec 3842 1 3851
spec 3836 3341 3852
spec 3831 8 3853
mp 1421 3854 1463
mp 3609 3855 3759
mp 3789 3827 3856
= 744 3786
+ 837 3561
= 734 3859
+ 3859 0
= 735 3861
imp 105 3862
imp 3860 3863
= 763 8
= 764 11
imp 281 3866
imp 3865 3867
all 3868
= 789 8
+ 789 20
= 3871 11
imp 281 3872
imp 3870 3873
all 3874
all 3875
spec 351 744 729
spec 3876 0 3877
spec 3869 3786 3878
spec 3864 2562 3879
= 734 0
+ 838 3339
+ 355 3882
+ 837 3883
+ 54 3884
+ 819 2105
+ 837 3886
+ 54 3887
+ 3885 3888
+ 3884 3887
= 3890 3556
+ 831 3347
+ 838 3892
+ 355 3893
+ 820 2115
+ 355 3895
+ 3894 3896
= 3897 3561
+ 54 3894
+ 54 3896
+ 3899 3900
= 3901 3792
imp 3898 3902
imp 1421 3903
+ 839 3358
+ 831 3905
+ 838 3906
+ 821 2129
+ 838 3908
+ 3907 3909
= 3910 8
+ 54 3907
+ 54 3909
+ 3912 3913
= 3914 1429
imp 3911 3915
imp 1421 3916
all 3917
+ 857 3370
+ 839 3919
+ 831 3920
+ 822 2144
+ 831 3922
+ 3921 3923
= 3924 8
+ 54 3921
+ 54 3923
+ 3926 3927
= 3928 372
imp 3925 3929
imp 1434 3930
all 3931
all 3932
+ 882 3588
+ 857 3934
+ 839 3935
+ 3936 113
= 3937 8
+ 54 3936
+ 3939 930
= 3940 372
imp 3938 3941
imp 1434 3942
all 3943
all 3944
all 3945
spec 1456 3884 1457
spec 3946 3887 3947
spec 3933 1 3948
spec 3918 3556 3949
spec 3904 0 3950
mp 1421 3951 1463
+ 3883 3886
= 3953 3341
+ 3893 3895
= 3955 3349
+ 54 3893
+ 54 3895
+ 3957 3958
= 3959 3612
imp 3956 3960
imp 1421 3961
+ 3906 3908
= 3963 8
+ 54 3906
+ 54 3908
+ 3965 3966
= 3967 1429
imp 3964 3968
imp 1421 3969
all 3970
+ 3920 3922
= 3972 8
+ 54 3920
+ 54 3922
+ 3974 3975
= 3976 372
imp 3973 3977
imp 1434 3978
all 3979
all 3980
+ 3935 113
= 3982 8
+ 54 3935
+ 3984 930
= 3985 372
imp 3983 3986
imp 1434 3987
all 3988
all 3989
all 3990
spec 1456 3883 1457
spec 3991 3886 3992
spec 3981 1 3993
spec 3971 3341 3994
spec 3962 8 3995
mp 1421 3996 1463
+ 3882 2105
= 3998 3340
+ 3892 2115
= 4000 3348
+ 54 3892
+ 61 2115
+ 4002 4003
= 4004 3439
imp 4001 4005
imp 1108 4006
+ 3905 2129
= 4008 8
+ 54 3905
+ 61 2129
+ 4010 4011
= 4012 893
imp 4009 4013
imp 1108 4014
all 4015
+ 3919 2144
= 4017 8
+ 54 3919
+ 61 2144
+ 4019 4020
= 4021 372
imp 4018 4022
imp 1127 4023
all 4024
all 4025
+ 3934 113
= 4027 8
+ 54 3934
+ 4029 1141
= 4030 372
imp 4028 4031
imp 1127 4032
all 4033
all 4034
all 4035
spec 1157 3882 1170
spec 4036 2105 4037
spec 4026 57 4038
spec 4016 3340 4039
spec 4007 20 4040
mp 1108 4041 1176
+ 54 3347
+ 4043 2267
= 4044 3478
imp 3692 4045
imp 1108 4046
+ 54 3358
+ 4048 2273
= 4049 893
imp 3698 4050
imp 1108 4051
all 4052
+ 54 3370
+ 4054 2280
= 4055 372
imp 3705 4056
imp 1127 4057
all 4058
all 4059
+ 54 3588
+ 4061 1141
= 4062 372
imp 3713 4063
imp 1127 4064
all 4065
all 4066
all 4067
spec 1157 3339 1170
spec 4068 1248 4069
spec 4060 57 4070
spec 4053 3339 4071
spec 4047 113 4072
mp 1108 4073 1176
mp 3690 4074 3757
mp 3999 4042 4075
mp 3954 3997 4076
mp 3891 3952 4077
= 665 3888
= 743 3885
+ 837 3894
= 732 4081
= 733 0
+ 4081 0
= 734 4084
imp 4083 4085
imp 4082 4086
= 762 8
= 743 0
= 763 11
imp 4089 4090
imp 4088 4091
all 4092
= 788 8
+ 788 20
= 4095 11
imp 281 4096
imp 4094 4097
all 4098
all 4099
spec 351 743 729
spec 4100 665 4101
spec 4093 3885 4102
spec 4087 3888 4103
= 732 0
+ 845 2560
+ 844 1506
= 4107 3884
+ 862 1520
= 4109 3894
+ 870 2569
= 4111 3899
imp 4110 4112
imp 1421 4113
+ 887 1538
= 4115 8
+ 891 2578
= 4117 1429
imp 4116 4118
imp 1421 4119
all 4120
+ 910 1557
= 4122 8
+ 914 2588
= 4124 372
imp 4123 4125
imp 1434 4126
all 4127
all 4128
+ 1568 1
+ 899 4130
+ 882 4131
+ 857 4132
+ 839 4133
+ 4134 113
= 4135 8
+ 54 4134
+ 4137 930
= 4138 372
imp 4136 4139
imp 1434 4140
all 4141
all 4142
all 4143
spec 1456 844 1457
spec 4144 1506 4145
spec 4129 1 4146
spec 4121 3884 4147
spec 4114 0 4148
mp 1421 4149 1463
+ 843 1505
= 4151 3883
+ 861 1519
= 4153 3893
+ 972 1595
= 4155 3957
imp 4154 4156
imp 1421 4157
+ 886 1537
= 4159 8
+ 981 1603
= 4161 1429
imp 4160 4162
imp 1421 4163
all 4164
+ 909 1556
= 4166 8
+ 990 1612
= 4168 372
imp 4167 4169
imp 1434 4170
all 4171
all 4172
+ 4133 113
= 4174 8
+ 54 4133
+ 4176 930
= 4177 372
imp 4175 4178
imp 1434 4179
all 4180
all 4181
all 4182
spec 1456 843 1457
spec 4183 1505 4184
spec 4173 1 4185
spec 4165 3883 4186
spec 4158 8 4187
mp 1421 4188 1463
+ 842 1504
= 4190 3882
+ 860 1518
= 4192 3892
+ 1018 1640
= 4194 4002
imp 4193 4195
imp 1421 4196
+ 885 1536
= 4198 8
+ 1027 1648
= 4200 1429
imp 4199 4201
imp 1421 4202
all 4203
+ 908 1555
= 4205 8
+ 1036 1657
= 4207 372
imp 4206 4208
imp 1434 4209
all 4210
all 4211
+ 4132 113
= 4213 8
+ 54 4132
+ 4215 930
= 4216 372
imp 4214 4217
imp 1434 4218
all 4219
all 4220
all 4221
spec 1456 842 1457
spec 4222 1504 4223
spec 4212 1 4224
spec 4204 3882 4225
spec 4197 20 4226
mp 1421 4227 1463
+ 841 1503
= 4229 3339
+ 859 1517
= 4231 3347
+ 1064 1685
= 4233 4043
imp 4232 4234
imp 1421 4235
+ 884 1535
= 4237 8
+ 1073 1693
= 4239 1429
imp 4238 4240
imp 1421 4241
all 4242
+ 907 1554
= 4244 8
+ 1082 1702
= 4246 372
imp 4245 4247
imp 1434 4248
all 4249
all 4250
+ 4131 113
= 4252 8
+ 54 4131
+ 4254 930
= 4255 372
imp 4253 4256
imp 1434 4257
all 4258
all 4259
all 4260
spec 1456 841 1457
spec 4261 1503 4262
spec 4251 1 4263
spec 4243 3339 4264
spec 4236 113 4265
mp 1421 4266 1463
+ 840 1502
= 4268 1502
+ 858 1516
= 4270 1516
+ 1112 1730
= 4272 3505
imp 4271 4273
imp 850 4274
+ 883 1534
= 4276 8
+ 1121 1738
= 4278 893
imp 4277 4279
imp 850 4280
all 4281
+ 906 1553
= 4283 8
+ 1131 1747
= 4285 372
imp 4284 4286
imp 898 4287
all 4288
all 4289
+ 4130 113
= 4291 8
+ 61 4130
+ 4293 930
= 4294 372
imp 4292 4295
imp 898 4296
all 4297
all 4298
all 4299
spec 946 840 959
spec 4300 1502 4301
spec 4290 57 4302
spec 4282 1502 4303
spec 4275 128 4304
mp 850 4305 965
+ 1179 1771
= 4307 1771
imp 1421 4308
imp 1108 4309
= 4307 893
imp 2780 4311
imp 1108 4312
all 4313
= 4307 372
imp 2780 4315
imp 1127 4316
all 4317
all 4318
+ 1179 1141
= 4320 372
imp 2790 4321
imp 1127 4322
all 4323
all 4324
all 4325
spec 1157 1 1170
spec 4326 1 4327
spec 4319 57 4328
spec 4314 1 4329
spec 4310 237 4330
mp 1108 4331 1176
mp 1421 4332 1463
mp 4269 4306 4333
mp 4230 4267 4334
mp 4191 4228 4335
mp 4152 4189 4336
mp 4108 4150 4337
= 237 3009
+ 3009 0
= 732 4340
imp 1225 4341
imp 4339 4342
= 362 8
= 519 0
= 762 11
imp 4345 4346
imp 4344 4347
all 4348
all 2822
spec 351 128 729
spec 4350 237 4351
spec 4349 845 4352
spec 4343 2560 4353
mp 1215 4354 3086
mp 2811 4355 2916
subst 4105 4106 3885 4338 4356
mp 4080 4104 4357
+ 1836 2108
+ 1835 2107
= 4360 3887
+ 1843 2117
= 4362 3896
+ 1847 2121
= 4364 3900
imp 4363 4365
imp 1421 4366
+ 1855 2131
= 4368 8
+ 1859 2135
= 4370 1429
imp 4369 4371
imp 1421 4372
all 4373
+ 1868 2146
= 4375 8
+ 1872 2150
= 4377 372
imp 4376 4378
imp 1434 4379
all 4380
all 4381
+ 905 4130
+ 882 4383
+ 851 4384
+ 839 4385
+ 4386 113
= 4387 8
+ 54 4386
+ 4389 930
= 4390 372
imp 4388 4391
imp 1434 4392
all 4393
all 4394
all 4395
spec 1456 1835 1457
spec 4396 2107 4397
spec 4382 1 4398
spec 4374 3887 4399
spec 4367 0 4400
mp 1421 4401 1463
+ 1834 2106
= 4403 3886
+ 1842 2116
= 4405 3895
+ 1902 2181
= 4407 3958
imp 4406 4408
imp 1421 4409
+ 1854 2130
= 4411 8
+ 1910 2189
= 4413 1429
imp 4412 4414
imp 1421 4415
all 4416
+ 1867 2145
= 4418 8
+ 1919 2198
= 4420 372
imp 4419 4421
imp 1434 4422
all 4423
all 4424
+ 4385 113
= 4426 8
+ 54 4385
+ 4428 930
= 4429 372
imp 4427 4430
imp 1434 4431
all 4432
all 4433
all 4434
spec 1456 1834 1457
spec 4435 2106 4436
spec 4425 1 4437
spec 4417 3886 4438
spec 4410 8 4439
mp 1421 4440 1463
+ 1249 2105
= 4442 2105
+ 1258 2115
= 4444 2115
+ 1947 2226
= 4446 4003
imp 4445 4447
imp 850 4448
+ 1271 2129
= 4450 8
+ 1955 2234
= 4452 893
imp 4451 4453
imp 850 4454
all 4455
+ 1285 2144
= 4457 8
+ 1964 2243
= 4459 372
imp 4458 4460
imp 898 4461
all 4462
all 4463
+ 4384 113
= 4465 8
+ 61 4384
+ 4467 930
= 4468 372
imp 4466 4469
imp 898 4470
all 4471
all 4472
all 4473
spec 946 1249 959
spec 4474 2105 4475
spec 4464 57 4476
spec 4456 2105 4477
spec 4449 20 4478
mp 850 4479 965
+ 1248 1248
= 4481 1248
+ 1257 1257
= 4483 1257
+ 1393 2267
= 4485 2267
imp 4484 4486
imp 1108 4487
+ 1270 1270
= 4489 8
+ 1400 2273
= 4491 893
imp 4490 4492
imp 1108 4493
all 4494
+ 1284 1284
= 4496 8
+ 1408 2280
= 4498 372
imp 4497 4499
imp 1127 4500
all 4501
all 4502
+ 4383 113
= 4504 8
+ 54 4383
+ 4506 1141
= 4507 372
imp 4505 4508
imp 1127 4509
all 4510
all 4511
all 4512
spec 1157 1248 1170
spec 4513 1248 4514
spec 4503 57 4515
spec 4495 1248 4516
spec 4488 113 4517
mp 1108 4518 1176
+ 840 840
= 4520 840
+ 858 858
= 4522 858
+ 1422 1422
= 4524 1422
imp 4523 4525
imp 1421 4526
+ 883 883
= 4528 8
+ 1427 1427
= 4530 1429
imp 4529 4531
imp 1421 4532
all 4533
+ 906 906
= 4535 8
+ 1435 1435
= 4537 372
imp 4536 4538
imp 1434 4539
all 4540
all 4541
+ 54 4130
+ 4543 930
= 4544 372
imp 4292 4545
imp 1434 4546
all 4547
all 4548
all 4549
spec 1456 840 1457
spec 4550 840 4551
spec 4542 1 4552
spec 4534 840 4553
spec 4527 128 4554
mp 1421 4555 1463
+ 1179 1179
= 4557 1179
imp 1421 4558
imp 1421 4559
= 4557 1429
imp 2780 4561
imp 1421 4562
all 4563
= 4557 372
imp 2780 4565
imp 1434 4566
all 4567
all 4568
+ 1179 930
= 4570 372
imp 2790 4571
imp 1434 4572
all 4573
all 4574
all 4575
spec 1456 1 1457
spec 4576 1 4577
spec 4569 1 4578
spec 4564 1 4579
spec 4560 237 4580
mp 1421 4581 1463
mp 1421 4582 1463
mp 4521 4556 4583
mp 4482 4519 4584
mp 4443 4480 4585
mp 4404 4441 4586
mp 4361 4402 4587
= 113 2492
+ 2492 0
= 733 4590
imp 2082 4591
imp 4589 4592
= 128 8
= 743 11
imp 1219 4595
imp 4594 4596
all 4597
= 237 8
+ 237 20
= 4600 11
imp 281 4601
imp 4599 4602
all 4603
all 4604
spec 351 20 729
spec 4605 113 4606
spec 4598 1836 4607
spec 4593 2108 4608
mp 2073 4609 2556
mp 2305 4610 2486
subst 4083 4359 3888 4588 4611
mp 4079 4358 4612
subst 3881 3889 3786 4078 4613
mp 3858 3880 4614
mp 2810 4615 2964
subst 3785 3787 3557 3857 4616
mp 3762 3784 4617
mp 1470 4618 3005
subst 3542 3558 3343 3761 4619
mp 3541 3555 4620
subst 3338 3344 828 3540 4621
spec 353 746 729
subst 3335 3336 828 4622 4623
mp 3310 3334 4624
= 1 2561
= 1 2330
imp 3313 4627
spec 359 1 2333
spec 4628 2561 4629
= 1 1250
= 1 356
imp 3313 4632
spec 2342 1 2343
spec 4633 1250 4634
= 1 1249
= 1 2339
imp 3313 4637
spec 2352 1 2353
spec 4638 1249 4639
= 1 1248
= 1 2349
imp 3313 4642
spec 2362 1 2363
spec 4643 1248 4644
= 1 840
= 1 2359
imp 3313 4647
spec 2372 1 2373
spec 4648 840 4649
= 1 1
= 1 2369
imp 3313 4652
spec 2382 1 2383
spec 4653 1 4654
refl 1
law 4656
mp 4651 4655 4657
mp 4646 4650 4658
mp 4641 4645 4659
mp 4636 4640 4660
mp 4631 4635 4661
mp 4626 4630 4662
mp 3309 4625 4663
subst 817 3093 828 3308 4664
subst 817 828 808 3091 4665
mp 814 815 4666
intro 4667
mp 761 812 4668
+ 751 0
= 4670 735
imp 4671 95
all 4672
imp 4673 95
+ 771 0
= 4675 764
imp 4676 95
all 4677
imp 4678 95
+ 764 8
= 777 4680
imp 4681 95
all 4682
imp 4683 95
imp 722 4684
imp 4679 4685
+ 1233 0
= 4687 790
imp 4688 95
all 4689
imp 4690 95
+ 1235 0
+ 790 8
= 4692 4693
imp 4694 95
all 4695
imp 4696 95
imp 109 4697
imp 4691 4698
all 4699
+ 607 362
+ 614 128
+ 4701 4702
+ 4703 237
+ 4704 0
= 4705 113
imp 4706 95
all 4707
imp 4708 95
+ 4704 20
+ 4710 0
= 4711 136
imp 4712 95
all 4713
imp 4714 95
imp 109 4715
imp 4709 4716
all 4717
all 4718
spec 145 807 729
spec 4719 745 4720
spec 4700 128 4721
spec 4686 8 4722
+ 750 0
= 4724 734
imp 4725 95
all 4726
imp 4727 95
+ 770 0
= 4729 763
imp 4730 95
all 4731
imp 4732 95
+ 763 8
= 4675 4734
imp 4735 95
all 4736
imp 4737 95
imp 122 4738
imp 4733 4739
+ 1232 0
= 4741 789
imp 4742 95
all 4743
imp 4744 95
+ 1485 0
+ 789 8
= 4746 4747
imp 4748 95
all 4749
imp 4750 95
imp 109 4751
imp 4745 4752
all 4753
+ 4703 0
= 4755 113
imp 4756 95
all 4757
imp 4758 95
+ 4703 20
+ 4760 0
= 4761 136
imp 4762 95
all 4763
imp 4764 95
imp 109 4765
imp 4759 4766
all 4767
all 4768
spec 145 806 729
spec 4769 744 4770
spec 4754 8 4771
spec 4740 0 4772
+ 749 0
= 4774 733
imp 4775 95
all 4776
imp 4777 95
+ 748 0
= 4779 732
imp 4780 95
all 4781
imp 4782 95
+ 768 0
= 4784 762
imp 4785 95
all 4786
imp 4787 95
+ 769 0
= 4789 8
imp 4790 95
all 4791
imp 4792 95
+ 762 8
= 4729 4794
imp 4795 95
all 4796
imp 4797 95
imp 4793 4798
imp 4788 4799
+ 1230 0
= 4801 788
imp 4802 95
all 4803
imp 4804 95
+ 1820 0
+ 788 8
= 4806 4807
imp 4808 95
all 4809
imp 4810 95
imp 109 4811
imp 4805 4812
all 4813
+ 4701 0
= 4815 113
imp 4816 95
all 4817
imp 4818 95
+ 4701 20
+ 4820 0
= 4821 136
imp 4822 95
all 4823
imp 4824 95
imp 109 4825
imp 4819 4826
all 4827
all 4828
spec 145 805 729
spec 4829 743 4830
spec 4814 613 4831
spec 4800 665 4832
= 129 8
imp 4834 95
all 4835
imp 4836 95
= 4784 749
imp 4838 95
all 4839
imp 4840 95
imp 4837 4841
imp 587 4842
+ 2088 0
+ 519 8
= 4844 4845
imp 4846 95
all 4847
imp 4848 95
imp 109 4849
imp 593 4850
all 4851
= 608 113
imp 4853 95
all 4854
imp 4855 95
+ 607 20
+ 4857 0
= 4858 136
imp 4859 95
all 4860
imp 4861 95
imp 109 4862
imp 4856 4863
all 4864
all 4865
spec 145 258 729
spec 4866 128 4867
spec 4852 20 4868
spec 4843 237 4869
mp 681 4870 729
mp 704 4871 729
mp 4783 4833 4872
imp 1808 4793
spec 111 613 729
spec 4874 665 4875
mp 705 4876 729
mp 4778 4873 4877
mp 4728 4773 4878
imp 281 122
spec 111 8 729
spec 4880 0 4881
mp 105 4882 729
mp 109 4879 4883
mp 4674 4723 4884
mp 717 4885 729
mp 757 4669 4886
mp 742 747 4887
intro 4888
mp 718 731 4889
intro 4890
intro 4891
intro 4892
intro 4893
gen 4894
gen 4895
gen 4896
gen 4897
gen 4898
gen 4899
spec 713 362 4900
spec 700 237 4901
spec 677 128 4902
spec 654 20 4903
spec 630 8 4904
spec 606 0 4905
mp 587 4906 729
mp 568 4907 729
mp 548 4908 729
mp 105 4909 729
intro 4910
= 583 519
imp 4912 95
all 4913
imp 4914 95
= 589 594
imp 4916 95
all 4917
imp 4918 95
= 11 594
imp 4920 95
all 4921
imp 4922 95
+ 8 362
s 4924
+ 4925 0
+ 594 594
= 4926 4927
imp 4928 95
all 4929
imp 4930 95
imp 4923 4931
imp 4919 4932
= 11 614
imp 4934 95
all 4935
imp 4936 95
+ 8 20
s 4938
+ 4939 0
+ 614 614
= 4940 4941
imp 4942 95
all 4943
imp 4944 95
imp 4937 4945
imp 648 4946
all 4947
+ 113 113
= 4940 4949
imp 4950 95
all 4951
imp 4952 95
imp 410 4953
imp 303 4954
all 4955
all 4956
+ 4949 0
= 4958 4938
imp 4959 95
all 4960
imp 4961 95
imp 4962 95
+ 128 128
+ 4964 0
= 4965 8
imp 4966 95
all 4967
imp 4968 95
imp 4969 95
= 10 4964
imp 4971 95
all 4972
imp 4973 95
imp 4970 4974
+ 20 20
spec 233 4976 729
spec 4975 16 4977
+ 4949 4938
s 4979
+ 4980 0
= 4981 4979
imp 4982 95
all 4983
imp 4984 95
+ 4976 16
spec 173 4986 729
+ 160 8
+ 4988 4949
+ 4989 0
= 4990 4979
imp 4991 95
all 4992
imp 4993 95
= 4981 4989
imp 4995 95
all 4996
imp 4997 95
+ 4964 665
s 4999
+ 5000 0
+ 805 4964
= 5001 5002
imp 5003 95
all 5004
imp 5005 95
+ 5002 0
= 5007 8
imp 5008 95
all 5009
imp 5010 95
= 5001 8
imp 5012 95
all 5013
imp 5014 95
imp 5011 5015
imp 5006 5016
+ 237 237
+ 5018 733
s 5019
+ 5020 0
= 5021 20
imp 5022 95
all 5023
imp 5024 95
= 5021 8
imp 5026 95
all 5027
imp 5028 95
imp 109 5029
imp 5025 5030
all 5031
+ 10 4976
s 4986
spec 126 5034 729
spec 5032 5033 5035
spec 5017 4986 5036
+ 5034 1
= 5038 5033
spec 4996 1 729
+ 4980 1
= 5041 0
s 57
* 5043 20
+ 5044 57
+ 818 5045
+ 61 5046
= 0 4989
= 4989 0
+ 355 57
+ 818 5050
+ 61 5051
+ 5044 1
+ 837 5053
+ 54 5054
+ 5052 5055
+ 5051 5054
= 5057 5046
+ 838 57
+ 819 5059
* 5043 113
+ 5061 1
+ 355 5062
+ 5060 5063
+ 5061 57
+ 819 5065
= 5064 5066
+ 61 5060
+ 54 5063
+ 5068 5069
+ 61 5066
= 5070 5071
imp 5067 5072
imp 850 5073
+ 831 57
+ 820 5075
* 5043 128
+ 5077 1
+ 838 5078
+ 5076 5079
= 5080 8
+ 61 5076
+ 54 5079
+ 5082 5083
= 5084 893
imp 5081 5085
imp 850 5086
all 5087
+ 821 1496
* 5043 237
+ 5090 1
+ 831 5091
+ 5089 5092
= 5093 8
+ 61 5089
+ 54 5092
+ 5095 5096
= 5097 372
imp 5094 5098
imp 898 5099
all 5100
all 5101
+ 822 1511
+ 5103 113
= 5104 8
+ 61 5103
+ 5106 930
= 5107 372
imp 5105 5108
imp 898 5109
all 5110
all 5111
all 5112
spec 946 5051 959
spec 5113 5054 5114
spec 5102 57 5115
spec 5088 5046 5116
spec 5074 0 5117
mp 850 5118 965
+ 5050 5053
= 5120 5045
+ 5059 5062
= 5122 5065
+ 61 5059
+ 54 5062
+ 5124 5125
+ 61 5065
= 5126 5127
imp 5123 5128
imp 850 5129
+ 5075 5078
= 5131 8
+ 61 5075
+ 54 5078
+ 5133 5134
= 5135 893
imp 5132 5136
imp 850 5137
all 5138
+ 1496 5091
= 5140 8
+ 61 1496
+ 54 5091
+ 5142 5143
= 5144 372
imp 5141 5145
imp 898 5146
all 5147
all 5148
+ 1511 113
= 5150 8
+ 61 1511
+ 5152 930
= 5153 372
imp 5151 5154
imp 898 5155
all 5156
all 5157
all 5158
spec 946 5050 959
spec 5159 5053 5160
spec 5149 57 5161
spec 5139 5045 5162
spec 5130 8 5163
mp 850 5164 965
+ 1 5043
= 5166 5043
* 5043 0
+ 5168 1
+ 1770 5169
+ 5168 57
= 5170 5171
imp 850 5172
imp 5167 5173
+ 5168 8
= 5170 5175
imp 1184 5176
imp 5167 5177
all 5178
= 5166 20
= 5170 372
imp 1184 5181
imp 5180 5182
all 5183
all 5184
+ 5168 113
+ 1770 5186
= 5187 372
imp 1195 5188
imp 5180 5189
all 5190
all 5191
all 5192
+ 1149 5186
= 5194 372
imp 366 5195
imp 5180 5196
all 5197
all 5198
all 5199
all 5200
spec 1168 5043 1169
spec 5201 57 5202
spec 5193 1 5203
spec 5185 5043 5204
spec 5179 57 5205
spec 5174 20 5206
spec 6 5043 729
mp 5167 5207 5208
mp 850 5209 965
mp 5121 5165 5210
mp 5058 5119 5211
= 4976 5055
= 10 5052
+ 818 5060
= 4988 5215
= 4949 0
+ 5215 0
= 4989 5218
imp 5217 5219
imp 5216 5220
= 805 8
= 4964 0
= 5002 11
imp 5223 5224
imp 5222 5225
all 5226
= 748 8
+ 748 20
= 5229 11
imp 281 5230
imp 5228 5231
all 5232
all 5233
spec 351 10 729
spec 5234 4976 5235
spec 5227 5052 5236
spec 5221 5055 5237
= 4988 0
+ 54 5051
+ 355 1
+ 837 5241
+ 61 5242
+ 5240 5243
+ 5051 5242
= 5245 5051
+ 838 1
+ 355 5247
+ 5060 5248
= 5249 5060
+ 54 5060
+ 61 5248
+ 5251 5252
= 5253 5068
imp 5250 5254
imp 1108 5255
+ 831 1
+ 838 5257
+ 5076 5258
= 5259 8
+ 54 5076
+ 61 5258
+ 5261 5262
= 5263 893
imp 5260 5264
imp 1108 5265
all 5266
+ 5089 1248
= 5268 8
+ 54 5089
+ 61 1248
+ 5270 5271
= 5272 372
imp 5269 5273
imp 1127 5274
all 5275
all 5276
+ 54 5103
+ 5278 1141
= 5279 372
imp 5105 5280
imp 1127 5281
all 5282
all 5283
all 5284
spec 1157 5051 1170
spec 5285 5242 5286
spec 5277 57 5287
spec 5267 5051 5288
spec 5256 0 5289
mp 1108 5290 1176
+ 5050 5241
= 5292 5050
+ 5059 5247
= 5294 5059
+ 54 5247
+ 5124 5296
= 5297 5124
imp 5295 5298
imp 850 5299
+ 5075 5257
= 5301 8
+ 54 5257
+ 5133 5303
= 5304 893
imp 5302 5305
imp 850 5306
all 5307
= 2013 8
+ 54 840
+ 5142 5310
= 5311 372
imp 5309 5312
imp 898 5313
all 5314
all 5315
spec 5159 5241 5160
spec 5316 57 5317
spec 5308 5050 5318
spec 5300 8 5319
mp 850 5320 965
spec 2044 20 2064
mp 1421 5322 1463
mp 850 5323 965
mp 5293 5321 5324
mp 5246 5291 5325
= 0 5243
= 9 5240
+ 837 5060
= 160 5329
+ 5329 0
= 4988 5331
imp 105 5332
imp 5330 5333
= 258 8
= 805 11
imp 281 5336
imp 5335 5337
all 5338
= 235 8
+ 235 20
= 5341 11
imp 281 5342
imp 5340 5343
all 5344
all 5345
spec 351 9 729
spec 5346 0 5347
spec 5339 5240 5348
spec 5334 5243 5349
= 160 0
+ 57 8
= 2318 0
+ 837 5050
+ 54 5354
+ 818 5241
+ 54 5356
+ 5355 5357
+ 5354 5356
= 5359 5051
+ 355 5059
+ 819 5247
+ 5361 5362
= 5363 5060
+ 54 5361
+ 54 5362
+ 5365 5366
= 5367 5251
imp 5364 5368
imp 1421 5369
+ 838 5075
+ 820 5257
+ 5371 5372
= 5373 8
+ 54 5371
+ 54 5372
+ 5375 5376
= 5377 1429
imp 5374 5378
imp 1421 5379
all 5380
+ 1497 841
= 5382 8
+ 54 1497
+ 54 841
+ 5384 5385
= 5386 372
imp 5383 5387
imp 1434 5388
all 5389
all 5390
+ 1512 113
= 5392 8
+ 2266 930
= 5394 372
imp 5393 5395
imp 1434 5396
all 5397
all 5398
all 5399
spec 1456 5354 1457
spec 5400 5356 5401
spec 5391 1 5402
spec 5381 5051 5403
spec 5370 0 5404
mp 1421 5405 1463
+ 54 5059
+ 61 5247
+ 5407 5408
= 5409 5124
imp 5295 5410
imp 1108 5411
+ 54 5075
+ 61 5257
+ 5413 5414
= 5415 893
imp 5302 5416
imp 1108 5417
all 5418
+ 54 1496
+ 61 840
+ 5420 5421
= 5422 372
imp 5309 5423
imp 1127 5424
all 5425
all 5426
+ 1729 1141
= 5428 372
imp 5151 5429
imp 1127 5430
all 5431
all 5432
all 5433
spec 1157 5050 1170
spec 5434 5241 5435
spec 5427 57 5436
spec 5419 5050 5437
spec 5412 8 5438
mp 1108 5439 1176
mp 5293 5440 5324
mp 5360 5406 5441
= 8 5357
= 57 5355
+ 837 5361
= 57 5445
+ 5445 0
= 2318 5447
imp 281 5448
imp 5446 5449
= 1194 11
imp 1479 5451
imp 2313 5452
all 5453
spec 2323 8 2324
spec 5454 5355 5455
spec 5450 5357 5456
= 57 5354
spec 2332 5354 2334
= 57 5050
spec 2338 5050 2344
spec 2348 57 2354
mp 2376 5462 2387
mp 5460 5461 5463
mp 5458 5459 5464
mp 5444 5457 5465
+ 837 5362
= 0 5467
= 5467 0
+ 1 5356
+ 1 5362
= 5471 5
= 5362 0
+ 8 5241
+ 20 5247
= 5475 28
= 5247 0
= 5247 2
refl 5241
law 5479
subst 5478 355 1 2458 5480
subst 5477 1420 1 2420 5481
refl 5474
law 5483
subst 5476 5241 1 5482 5484
+ 0 5247
= 5362 5486
refl 5356
law 5488
subst 5487 818 8 2989 5489
subst 5473 5474 2979 5485 5490
subst 5473 2979 8 2981 5491
refl 5470
law 5493
subst 5472 5356 8 5492 5494
+ 0 5362
= 5467 5496
refl 5357
law 5498
subst 5497 54 1 2480 5499
subst 5469 5470 2973 5495 5500
subst 5469 2973 8 2974 5501
subst 5468 5357 8 5502 5499
mp 5443 5466 5503
subst 5353 5358 5240 5442 5504
spec 353 8 729
subst 5351 5352 5240 5505 5506
mp 5328 5350 5507
+ 818 5248
= 0 5509
= 5509 0
+ 0 5242
+ 8 5248
= 5513 11
= 5248 0
+ 1 5241
+ 1 5247
= 5517 5
refl 5516
law 5519
subst 5518 5241 1 5482 5520
= 5248 5486
refl 5242
law 5523
subst 5522 837 1 2469 5524
subst 5515 5516 1420 5521 5525
subst 5515 1420 1 2420 5526
refl 5512
law 5528
subst 5514 5242 1 5527 5529
+ 0 5248
= 5509 5531
refl 5243
law 5533
subst 5532 61 0 2958 5534
subst 5511 5512 2 5530 5535
subst 5511 2 0 2922 5536
subst 5510 5243 0 5537 5534
mp 5327 5508 5538
subst 5239 5244 5052 5326 5539
mp 5214 5238 5540
+ 819 1
+ 837 5542
+ 54 5543
+ 5544 5544
+ 5543 5543
= 5546 5054
+ 820 1
+ 355 5548
+ 5549 5549
= 5550 5063
+ 54 5549
+ 5552 5552
= 5553 5069
imp 5551 5554
imp 1421 5555
+ 821 1
+ 838 5557
+ 5558 5558
= 5559 8
+ 54 5558
+ 5561 5561
= 5562 1429
imp 5560 5563
imp 1421 5564
all 5565
+ 1503 1503
= 5567 8
+ 54 1503
+ 5569 5569
= 5570 372
imp 5568 5571
imp 1434 5572
all 5573
all 5574
+ 1517 113
= 5576 8
+ 1685 930
= 5578 372
imp 5577 5579
imp 1434 5580
all 5581
all 5582
all 5583
spec 1456 5543 1457
spec 5584 5543 5585
spec 5575 1 5586
spec 5566 5054 5587
spec 5556 0 5588
mp 1421 5589 1463
+ 5542 5542
= 5591 5053
+ 5548 5548
= 5593 5062
+ 54 5548
+ 5595 5595
= 5596 5125
imp 5594 5597
imp 1421 5598
+ 5557 5557
= 5600 8
+ 54 5557
+ 5602 5602
= 5603 1429
imp 5601 5604
imp 1421 5605
all 5606
+ 1502 1502
= 5608 8
+ 54 1502
+ 5610 5610
= 5611 372
imp 5609 5612
imp 1434 5613
all 5614
all 5615
+ 1516 113
= 5617 8
+ 1730 930
= 5619 372
imp 5618 5620
imp 1434 5621
all 5622
all 5623
all 5624
spec 1456 5542 1457
spec 5625 5542 5626
spec 5616 1 5627
spec 5607 5053 5628
spec 5599 8 5629
mp 1421 5630 1463
+ 57 57
= 5632 5043
+ 1771 1771
= 5634 5169
imp 1421 5635
imp 5633 5636
= 5634 5175
imp 2780 5638
imp 5633 5639
all 5640
= 5632 20
= 5634 372
imp 2780 5643
imp 5642 5644
all 5645
all 5646
+ 1771 1141
= 5648 372
imp 2790 5649
imp 5642 5650
all 5651
all 5652
all 5653
+ 938 1141
= 5655 372
imp 366 5656
imp 5642 5657
all 5658
all 5659
all 5660
all 5661
spec 957 57 958
spec 5662 1 5663
spec 5654 1 5664
spec 5647 5043 5665
spec 5641 1 5666
spec 5637 20 5667
= 5632 0
s 849
= 5670 185
refl 5670
law 5672
subst 5671 849 57 965 5673
addS 57 1
law 5675
subst 5669 5670 5043 5674 5676
mp 5633 5668 5677
mp 1421 5678 1463
mp 5592 5631 5679
mp 5547 5590 5680
= 20 5544
+ 837 5549
= 113 5683
+ 5683 0
= 4949 5685
imp 1479 5686
imp 5684 5687
= 4964 11
imp 2082 5689
imp 4594 5690
all 5691
spec 4605 20 4606
spec 5692 5544 5693
spec 5688 5544 5694
= 0 5683
= 5683 0
+ 1 5543
+ 1 5549
= 5699 5
= 5549 0
+ 1 5542
+ 1 5548
= 5703 5
= 5548 0
= 5548 2
refl 5542
law 5707
subst 5706 819 20 2530 5708
subst 5705 2505 20 2507 5709
refl 5702
law 5711
subst 5704 5542 20 5710 5712
+ 0 5548
= 5549 5714
refl 5543
law 5716
subst 5715 837 1 2469 5717
subst 5701 5702 2495 5713 5718
subst 5701 2495 20 2496 5719
refl 5698
law 5721
subst 5700 5543 20 5720 5722
+ 0 5549
= 5683 5724
refl 5544
law 5726
subst 5725 54 1 2480 5727
subst 5697 5698 2495 5723 5728
subst 5697 2495 20 2496 5729
subst 5696 5544 20 5730 5727
mp 5682 5695 5731
mp 5682 5732 5731
subst 5217 5545 5055 5681 5733
mp 5213 5541 5734
subst 5049 5056 5047 5212 5735
refl 5033
law 5737
subst 5048 5033 5047 5736 5738
+ 54 5242
+ 5047 5740
+ 5046 5242
= 5742 5046
+ 5066 5248
= 5744 5066
+ 54 5248
+ 5071 5746
= 5747 5071
imp 5745 5748
imp 850 5749
+ 5077 57
+ 820 5751
+ 5752 5258
= 5753 8
+ 61 5752
+ 54 5258
+ 5755 5756
= 5757 893
imp 5754 5758
imp 850 5759
all 5760
+ 5090 57
+ 821 5762
+ 5763 1248
= 5764 8
+ 61 5763
+ 54 1248
+ 5766 5767
= 5768 372
imp 5765 5769
imp 898 5770
all 5771
all 5772
* 5043 362
+ 5774 57
+ 822 5775
+ 5776 113
= 5777 8
+ 61 5776
+ 5779 930
= 5780 372
imp 5778 5781
imp 898 5782
all 5783
all 5784
all 5785
spec 946 5046 959
spec 5786 5242 5787
spec 5773 57 5788
spec 5761 5046 5789
spec 5750 0 5790
mp 850 5791 965
+ 5045 5241
= 5793 5045
+ 5065 5247
= 5795 5065
+ 5127 5296
= 5797 5127
imp 5796 5798
imp 850 5799
+ 5751 5257
= 5801 8
+ 61 5751
+ 5803 5303
= 5804 893
imp 5802 5805
imp 850 5806
all 5807
+ 5762 840
= 5809 8
+ 61 5762
+ 5811 5310
= 5812 372
imp 5810 5813
imp 898 5814
all 5815
all 5816
+ 5775 113
= 5818 8
+ 61 5775
+ 5820 930
= 5821 372
imp 5819 5822
imp 898 5823
all 5824
all 5825
all 5826
spec 946 5045 959
spec 5827 5241 5828
spec 5817 57 5829
spec 5808 5045 5830
spec 5800 8 5831
mp 850 5832 965
+ 5043 1
= 5834 5043
+ 5171 1179
= 5836 5171
imp 850 5837
imp 5835 5838
= 5836 5175
imp 1184 5840
imp 5835 5841
all 5842
= 5834 20
= 5836 372
imp 1184 5845
imp 5844 5846
all 5847
all 5848
+ 5171 930
= 5850 372
imp 1195 5851
imp 5844 5852
all 5853
all 5854
all 5855
+ 5168 128
+ 5857 930
= 5858 372
imp 366 5859
imp 5844 5860
all 5861
all 5862
all 5863
all 5864
+ 5043 237
= 5866 20
+ 5857 370
= 5868 372
imp 366 5869
imp 5867 5870
all 5871
all 5872
all 5873
all 5874
all 5875
spec 381 5043 729
spec 5876 1 5877
spec 5865 57 5878
spec 5856 1 5879
spec 5849 5043 5880
spec 5843 57 5881
spec 5839 20 5882
spec 3 5043 729
mp 5835 5883 5884
mp 850 5885 965
mp 5794 5833 5886
mp 5743 5792 5887
= 1 5740
= 5034 5047
+ 818 5066
= 4980 5891
+ 5891 0
= 5041 5893
imp 3313 5894
imp 5892 5895
= 5000 8
+ 5000 1
= 5898 11
imp 3313 5899
imp 5897 5900
all 5901
= 5020 8
+ 5020 20
= 5904 11
imp 281 5905
imp 5903 5906
all 5907
all 5908
spec 351 5034 729
spec 5909 1 5910
spec 5902 5047 5911
spec 5896 5740 5912
= 4980 0
+ 57 4986
+ 57 4979
= 5916 0
+ 818 5053
+ 61 5918
+ 5355 5919
+ 5354 5918
= 5921 5046
+ 819 5062
+ 5361 5923
= 5924 5066
+ 61 5923
+ 5365 5926
= 5927 5071
imp 5925 5928
imp 1108 5929
+ 820 5078
+ 5371 5931
= 5932 8
+ 61 5931
+ 5375 5934
= 5935 893
imp 5933 5936
imp 1108 5937
all 5938
+ 821 5091
+ 1497 5940
= 5941 8
+ 61 5940
+ 5384 5943
= 5944 372
imp 5942 5945
imp 1127 5946
all 5947
all 5948
+ 2266 1141
= 5950 372
imp 5393 5951
imp 1127 5952
all 5953
all 5954
all 5955
spec 1157 5354 1170
spec 5956 5918 5957
spec 5949 57 5958
spec 5939 5046 5959
spec 5930 0 5960
mp 1108 5961 1176
+ 61 5062
+ 5407 5963
= 5964 5127
imp 5123 5965
imp 1108 5966
+ 61 5078
+ 5413 5968
= 5969 893
imp 5132 5970
imp 1108 5971
all 5972
+ 61 5091
+ 5420 5974
= 5975 372
imp 5141 5976
imp 1127 5977
all 5978
all 5979
spec 5434 5053 5435
spec 5980 57 5981
spec 5973 5045 5982
spec 5967 8 5983
mp 1108 5984 1176
mp 5121 5985 5210
mp 5922 5962 5986
= 4986 5919
= 4979 0
= 5916 5447
imp 5989 5990
imp 5446 5991
= 4999 0
+ 57 4999
= 5994 11
imp 5993 5995
imp 2313 5996
all 5997
spec 2323 4986 2324
spec 5998 5355 5999
spec 5992 5919 6000
mp 5444 6001 5465
+ 61 5356
+ 5055 6003
+ 5054 5356
= 6005 5918
+ 5063 5362
= 6007 5923
+ 61 5362
+ 5069 6009
= 6010 5926
imp 6008 6011
imp 1108 6012
+ 5079 5372
= 6014 8
+ 61 5372
+ 5083 6016
= 6017 893
imp 6015 6018
imp 1108 6019
all 6020
+ 5092 841
= 6022 8
+ 61 841
+ 5096 6024
= 6025 372
imp 6023 6026
imp 1127 6027
all 6028
all 6029
+ 5774 1
+ 839 6031
+ 6032 113
= 6033 8
+ 54 6032
+ 6035 1141
= 6036 372
imp 6034 6037
imp 1127 6038
all 6039
all 6040
all 6041
spec 1157 5054 1170
spec 6042 5356 6043
spec 6030 57 6044
spec 6021 5918 6045
spec 6013 0 6046
mp 1108 6047 1176
+ 5053 5241
= 6049 5053
+ 5062 5247
= 6051 5062
+ 5125 5408
= 6053 5963
imp 6052 6054
imp 1108 6055
+ 5078 5257
= 6057 8
+ 5134 5414
= 6059 893
imp 6058 6060
imp 1108 6061
all 6062
+ 5091 840
= 6064 8
+ 5143 5421
= 6066 372
imp 6065 6067
imp 1127 6068
all 6069
all 6070
+ 6031 113
= 6072 8
+ 54 6031
+ 6074 1141
= 6075 372
imp 6073 6076
imp 1127 6077
all 6078
all 6079
all 6080
spec 1157 5053 1170
spec 6081 5241 6082
spec 6071 57 6083
spec 6063 5053 6084
spec 6056 8 6085
mp 1108 6086 1176
+ 5169 1179
= 6088 5169
imp 1421 6089
imp 5835 6090
= 6088 5175
imp 2780 6092
imp 5835 6093
all 6094
= 6088 372
imp 2780 6096
imp 5844 6097
all 6098
all 6099
+ 5169 930
= 6101 372
imp 2790 6102
imp 5844 6103
all 6104
all 6105
all 6106
spec 5865 1 5878
spec 6107 1 6108
spec 6100 5043 6109
spec 6095 1 6110
spec 6091 20 6111
mp 5835 6112 5884
mp 1421 6113 1463
mp 6050 6087 6114
mp 6006 6048 6115
= 16 6003
+ 837 5063
= 4949 6118
= 4938 0
+ 6118 0
= 4979 6121
imp 6120 6122
imp 6119 6123
= 4964 8
= 665 0
= 4999 11
imp 6126 6127
imp 6125 6128
all 6129
= 5018 8
+ 5018 20
= 6132 11
imp 281 6133
imp 6131 6134
all 6135
all 6136
spec 351 4976 729
spec 6137 16 6138
spec 6130 5055 6139
spec 6124 6003 6140
mp 5213 6141 5734
+ 5243 5357
+ 5242 5356
= 6144 5356
+ 5248 5362
= 6146 5362
+ 5252 5366
= 6148 6009
imp 6147 6149
imp 850 6150
+ 5258 5372
= 6152 8
+ 5262 5376
= 6154 893
imp 6153 6155
imp 850 6156
all 6157
+ 1248 841
= 6159 8
+ 5271 5385
= 6161 372
imp 6160 6162
imp 898 6163
all 6164
all 6165
+ 1257 113
= 6167 8
+ 2267 930
= 6169 372
imp 6168 6170
imp 898 6171
all 6172
all 6173
all 6174
spec 946 5242 959
spec 6175 5356 6176
spec 6166 57 6177
spec 6158 5356 6178
spec 6151 0 6179
mp 850 6180 965
+ 5241 5241
= 6182 5241
+ 5247 5247
= 6184 5247
+ 5296 5408
= 6186 5408
imp 6185 6187
imp 1108 6188
+ 5257 5257
= 6190 8
+ 5303 5414
= 6192 893
imp 6191 6193
imp 1108 6194
all 6195
= 4520 8
+ 5310 5421
= 6198 372
imp 6197 6199
imp 1127 6200
all 6201
all 6202
+ 858 113
= 6204 8
+ 1422 1141
= 6206 372
imp 6205 6207
imp 1127 6208
all 6209
all 6210
all 6211
spec 1157 5241 1170
spec 6212 5241 6213
spec 6203 57 6214
spec 6196 5241 6215
spec 6189 8 6216
mp 1108 6217 1176
spec 4560 20 4580
mp 1421 6219 1463
mp 1421 6220 1463
mp 6183 6218 6221
mp 6145 6181 6222
= 8 5509
+ 5509 0
= 4938 6225
imp 281 6226
imp 6224 6227
= 665 11
imp 1479 6229
imp 40 6230
all 6231
spec 351 0 729
spec 350 8 6233
spec 6232 5243 6234
spec 6228 5357 6235
mp 5327 6236 5538
mp 5443 6237 5503
subst 6120 6143 6003 6223 6238
mp 6117 6142 6239
subst 5989 6004 5919 6116 6240
mp 5988 6002 6241
subst 5917 5920 5047 5987 6242
spec 353 4986 729
subst 5914 5915 5047 6243 6244
mp 5890 5913 6245
= 1 5242
spec 4628 5242 4629
= 1 5241
spec 4633 5241 4634
spec 4638 1 4639
mp 4651 6251 4657
mp 6249 6250 6252
mp 6247 6248 6253
mp 5889 6246 6254
subst 5042 5741 5047 5888 6255
subst 5042 5047 5033 5739 6256
mp 5039 5040 6257
intro 6258
mp 4998 5037 6259
+ 4988 0
= 6261 4949
imp 6262 95
all 6263
imp 6264 95
+ 805 0
= 6266 4964
imp 6267 95
all 6268
imp 6269 95
+ 4964 8
= 5007 6271
imp 6272 95
all 6273
imp 6274 95
imp 4969 6275
imp 6270 6276
= 4779 5018
imp 6278 95
all 6279
imp 6280 95
+ 5229 0
+ 5018 8
= 6282 6283
imp 6284 95
all 6285
imp 6286 95
imp 109 6287
imp 6281 6288
all 6289
= 4784 113
imp 6291 95
all 6292
imp 6293 95
+ 768 20
+ 6295 0
= 6296 136
imp 6297 95
all 6298
imp 6299 95
imp 109 6300
imp 6294 6301
all 6302
all 6303
spec 145 10 729
spec 6304 4976 6305
spec 6290 4976 6306
spec 6277 16 6307
= 259 128
imp 6309 95
all 6310
imp 6311 95
+ 128 8
= 6266 6313
imp 6314 95
all 6315
imp 6316 95
imp 109 6317
imp 6312 6318
+ 5341 0
+ 237 8
= 6320 6321
imp 6322 95
all 6323
imp 6324 95
imp 109 6325
imp 681 6326
all 6327
= 583 113
imp 6329 95
all 6330
imp 6331 95
+ 238 20
+ 6333 0
= 6334 136
imp 6335 95
all 6336
imp 6337 95
imp 109 6338
imp 6332 6339
all 6340
all 6341
spec 145 9 729
spec 6342 20 6343
spec 6328 0 6344
spec 6319 20 6345
mp 303 6346 729
mp 410 6347 729
mp 6265 6308 6348
mp 4962 6349 729
mp 4994 6260 6350
mp 4985 4987 6351
intro 6352
mp 4963 4978 6353
intro 6354
intro 6355
gen 6356
gen 6357
gen 6358
spec 4957 362 6359
spec 4948 128 6360
spec 4933 20 6361
mp 4915 6362 729
mp 568 6363 729
mp 562 729 6364
mp 105 4911 6365
intro 6366
imp 621 95
all 6368
imp 6369 95
imp 542 6370
= 619 4924
imp 644 95
all 6373
imp 6374 95
imp 6372 6375
all 6376
= 642 4938
imp 666 95
all 6379
imp 6380 95
imp 6378 6381
all 6382
all 6383
= 114 4938
= 129 665
imp 6386 95
all 6387
imp 6388 95
imp 6385 6389
all 6390
all 6391
all 6392
s 665
+ 6394 0
= 6395 128
imp 6396 95
all 6397
imp 6398 95
imp 6399 95
s 733
+ 6401 0
= 6402 8
imp 6403 95
all 6404
imp 6405 95
imp 6406 95
= 11 733
imp 6408 95
all 6409
imp 6410 95
imp 6407 6411
spec 343 4938 729
spec 6412 113 6413
+ 665 128
s 6415
+ 6416 0
= 6417 6415
imp 6418 95
all 6419
imp 6420 95
+ 4938 113
spec 173 6422 729
+ 6313 6394
+ 6424 0
= 6425 6415
imp 6426 95
all 6427
imp 6428 95
= 6417 6424
imp 6430 95
all 6431
imp 6432 95
+ 733 237
s 6434
+ 6435 0
+ 4600 6401
= 6436 6437
imp 6438 95
all 6439
imp 6440 95
+ 6437 0
= 6442 8
imp 6443 95
all 6444
imp 6445 95
= 6436 8
imp 6447 95
all 6448
imp 6449 95
imp 6446 6450
imp 6441 6451
+ 743 362
s 6453
+ 6454 0
= 6455 20
imp 6456 95
all 6457
imp 6458 95
= 6455 8
imp 6460 95
all 6461
imp 6462 95
imp 109 6463
imp 6459 6464
all 6465
+ 114 4939
s 6422
spec 126 6468 729
spec 6466 6467 6469
spec 6452 6422 6470
+ 6468 0
= 6472 6467
spec 6431 0 729
+ 6416 8
= 6475 0
+ 820 57
+ 819 6477
+ 818 6478
+ 61 6479
= 0 6424
= 6424 0
+ 61 5683
+ 54 5215
+ 6483 6484
+ 5683 5215
= 6486 6479
+ 355 5558
+ 819 5076
+ 6488 6489
+ 821 57
+ 820 6491
+ 819 6492
= 6490 6493
+ 61 6488
+ 54 6489
+ 6495 6496
+ 61 6493
= 6497 6498
imp 6494 6499
imp 850 6500
+ 820 5089
+ 1504 6502
= 6503 8
+ 61 1504
+ 54 6502
+ 6505 6506
= 6507 893
imp 6504 6508
imp 850 6509
all 6510
+ 821 5103
+ 1518 6512
= 6513 8
+ 61 1518
+ 54 6512
+ 6515 6516
= 6517 372
imp 6514 6518
imp 898 6519
all 6520
all 6521
+ 1536 113
= 6523 8
+ 61 1536
+ 6525 930
= 6526 372
imp 6524 6527
imp 898 6528
all 6529
all 6530
all 6531
spec 946 5683 959
spec 6532 5215 6533
spec 6522 57 6534
spec 6511 6479 6535
spec 6501 0 6536
mp 850 6537 965
+ 5549 5060
= 6539 6478
+ 5558 5076
= 6541 6492
+ 5561 5082
+ 61 6492
= 6543 6544
imp 6542 6545
imp 1108 6546
+ 1503 5089
= 6548 8
+ 5569 5095
= 6550 893
imp 6549 6551
imp 1108 6552
all 6553
+ 1517 5103
= 6555 8
+ 1685 5106
= 6557 372
imp 6556 6558
imp 1127 6559
all 6560
all 6561
+ 1535 113
= 6563 8
+ 1693 1141
= 6565 372
imp 6564 6566
imp 1127 6567
all 6568
all 6569
all 6570
spec 1157 5549 1170
spec 6571 5060 6572
spec 6562 57 6573
spec 6554 6478 6574
spec 6547 8 6575
mp 1108 6576 1176
+ 5548 5059
= 6578 6477
+ 5557 5075
= 6580 6491
+ 5602 5133
+ 61 6491
= 6582 6583
imp 6581 6584
imp 1108 6585
+ 1502 1496
= 6587 8
+ 5610 5142
= 6589 893
imp 6588 6590
imp 1108 6591
all 6592
+ 1516 1511
= 6594 8
+ 1730 5152
= 6596 372
imp 6595 6597
imp 1127 6598
all 6599
all 6600
+ 1534 113
= 6602 8
+ 1738 1141
= 6604 372
imp 6603 6605
imp 1127 6606
all 6607
all 6608
all 6609
spec 1157 5548 1170
spec 6610 5059 6611
spec 6601 57 6612
spec 6593 6477 6613
spec 6586 20 6614
mp 1108 6615 1176
+ 1771 1770
= 6617 1178
imp 1108 6618
imp 850 6619
= 1107 8
= 6617 893
imp 6621 6622
imp 850 6623
all 6624
= 6617 372
imp 6621 6626
imp 898 6627
all 6628
all 6629
spec 2797 57 2798
spec 6630 57 6631
spec 6625 57 6632
spec 6620 113 6633
mp 850 6634 965
mp 1108 6635 1176
mp 6579 6616 6636
mp 6540 6577 6637
mp 6487 6538 6638
= 4939 6484
= 114 6483
+ 818 6488
= 6313 6642
= 6394 0
+ 6642 0
= 6424 6645
imp 6644 6646
imp 6643 6647
= 4600 8
= 6401 0
= 6437 11
imp 6650 6651
imp 6649 6652
all 6653
+ 362 113
= 6655 8
+ 6655 20
= 6657 11
imp 281 6658
imp 6656 6659
all 6660
all 6661
spec 351 114 729
spec 6662 4939 6663
spec 6654 6483 6664
spec 6648 6484 6665
= 6313 0
+ 54 5683
+ 837 5248
+ 61 6669
+ 6668 6670
+ 5683 6669
= 6672 5683
+ 355 5258
+ 6488 6674
= 6675 6488
+ 54 6488
+ 61 6674
+ 6677 6678
= 6679 6495
imp 6676 6680
imp 1108 6681
= 2659 8
+ 54 1504
+ 61 1249
+ 6684 6685
= 6686 893
imp 6683 6687
imp 1108 6688
all 6689
= 2661 8
+ 1640 1947
= 6692 372
imp 6691 6693
imp 1127 6694
all 6695
all 6696
+ 1648 1141
= 6698 372
imp 6524 6699
imp 1127 6700
all 6701
all 6702
all 6703
spec 1157 5683 1170
spec 6704 6669 6705
spec 6697 57 6706
spec 6690 5683 6707
spec 6682 0 6708
mp 1108 6709 1176
+ 5549 5248
= 6711 5549
+ 5558 5258
= 6713 5558
+ 5561 5756
= 6715 5561
imp 6714 6716
imp 1421 6717
= 2698 8
+ 5569 5767
= 6720 1429
imp 6719 6721
imp 1421 6722
all 6723
= 2700 8
= 2702 372
imp 6725 6726
imp 1434 6727
all 6728
all 6729
+ 1693 930
= 6731 372
imp 6564 6732
imp 1434 6733
all 6734
all 6735
all 6736
spec 1456 5549 1457
spec 6737 5248 6738
spec 6730 1 6739
spec 6724 5549 6740
spec 6718 8 6741
mp 1421 6742 1463
+ 5548 5247
= 6744 5548
+ 5557 5257
= 6746 5557
+ 5602 5303
= 6748 5602
imp 6747 6749
imp 1421 6750
= 2737 8
+ 5610 5310
= 6753 1429
imp 6752 6754
imp 1421 6755
all 6756
= 2739 8
= 2741 372
imp 6758 6759
imp 1434 6760
all 6761
all 6762
+ 1738 930
= 6764 372
imp 6603 6765
imp 1434 6766
all 6767
all 6768
all 6769
spec 1456 5548 1457
spec 6770 5247 6771
spec 6763 1 6772
spec 6757 5548 6773
spec 6751 20 6774
mp 1421 6775 1463
spec 2779 113 2801
mp 850 6777 965
mp 1421 6778 1463
mp 6745 6776 6779
mp 6712 6743 6780
mp 6673 6710 6781
= 0 6670
= 113 6668
+ 837 6488
= 128 6785
+ 6785 0
= 6313 6787
imp 105 6788
imp 6786 6789
+ 362 20
= 6791 11
imp 281 6792
imp 4344 6793
all 6794
all 6795
spec 351 113 729
spec 6796 0 6797
spec 4604 6668 6798
spec 6790 6670 6799
= 0 6785
= 6785 0
+ 1 5683
+ 1 6488
= 6804 5
= 6488 0
+ 1 5558
= 6807 5
= 5558 0
+ 1 5557
= 6810 5
= 5557 0
= 5557 2
refl 5548
law 6814
subst 6813 820 113 2447 6815
subst 6812 2412 113 2414 6816
refl 5703
law 6818
subst 6811 5548 113 6817 6819
+ 0 5557
= 5558 6821
refl 5549
law 6823
subst 6822 355 1 2458 6824
subst 6809 5703 2398 6820 6825
subst 6809 2398 113 2399 6826
refl 5699
law 6828
subst 6808 5549 113 6827 6829
+ 0 5558
= 6488 6831
refl 5683
law 6833
subst 6832 837 1 2469 6834
subst 6806 5699 2398 6830 6835
subst 6806 2398 113 2399 6836
refl 6803
law 6838
subst 6805 5683 113 6837 6839
+ 0 6488
= 6785 6841
refl 6668
law 6843
subst 6842 54 1 2480 6844
subst 6802 6803 2398 6840 6845
subst 6802 2398 113 2399 6846
subst 6801 6668 113 6847 6844
mp 6784 6800 6848
+ 818 6674
= 0 6850
= 6850 0
+ 0 6669
+ 8 6674
= 6854 11
= 6674 0
+ 1 5248
+ 1 5258
= 6858 5
= 5258 0
+ 1 5257
= 6861 5
= 5257 0
= 5257 2
refl 5247
law 6865
subst 6864 838 1 2519 6866
subst 6863 1420 1 2420 6867
refl 5517
law 6869
subst 6862 5247 1 6868 6870
+ 0 5257
= 5258 6872
refl 5248
law 6874
subst 6873 355 1 2458 6875
subst 6860 5517 1420 6871 6876
subst 6860 1420 1 2420 6877
refl 6857
law 6879
subst 6859 5248 1 6878 6880
+ 0 5258
= 6674 6882
refl 6669
law 6884
subst 6883 837 1 2469 6885
subst 6856 6857 1420 6881 6886
subst 6856 1420 1 2420 6887
refl 6853
law 6889
subst 6855 6669 1 6888 6890
+ 0 6674
= 6850 6892
refl 6670
law 6894
subst 6893 61 0 2958 6895
subst 6852 6853 2 6891 6896
subst 6852 2 0 2922 6897
subst 6851 6670 0 6898 6895
mp 6783 6849 6899
subst 6667 6671 6483 6782 6900
mp 6641 6666 6901
+ 57 4938
+ 57 665
= 6904 0
+ 54 5445
+ 818 5362
+ 54 6907
+ 6906 6908
+ 5445 6907
= 6910 5215
+ 355 5371
+ 819 5372
+ 6912 6913
= 6914 6489
+ 54 6912
+ 54 6913
+ 6916 6917
= 6918 6496
imp 6915 6919
imp 1421 6920
+ 820 841
+ 2101 6922
= 6923 8
+ 54 2101
+ 54 6922
+ 6925 6926
= 6927 1429
imp 6924 6928
imp 1421 6929
all 6930
+ 821 859
+ 2112 6932
= 6933 8
+ 54 6932
+ 2225 6935
= 6936 372
imp 6934 6937
imp 1434 6938
all 6939
all 6940
+ 2126 113
= 6942 8
+ 2233 930
= 6944 372
imp 6943 6945
imp 1434 6946
all 6947
all 6948
all 6949
spec 1456 5445 1457
spec 6950 6907 6951
spec 6941 1 6952
spec 6931 5215 6953
spec 6921 0 6954
mp 1421 6955 1463
= 5373 5076
+ 5375 6016
= 6958 5082
imp 6957 6959
imp 1108 6960
+ 5384 6024
= 6962 893
imp 5383 6963
imp 1108 6964
all 6965
+ 1512 859
= 6967 8
+ 61 859
+ 2266 6969
= 6970 372
imp 6968 6971
imp 1127 6972
all 6973
all 6974
+ 1530 113
= 6976 8
+ 2272 1141
= 6978 372
imp 6977 6979
imp 1127 6980
all 6981
all 6982
all 6983
spec 1157 5361 1170
spec 6984 5362 6985
spec 6975 57 6986
spec 6966 5060 6987
spec 6961 8 6988
mp 1108 6989 1176
= 5301 5075
= 5415 5133
imp 6991 6992
imp 1108 6993
= 5422 893
imp 5309 6995
imp 1108 6996
all 6997
= 2015 8
+ 1729 1112
= 7000 372
imp 6999 7001
imp 1127 7002
all 7003
all 7004
+ 1529 113
= 7006 8
+ 1737 1141
= 7008 372
imp 7007 7009
imp 1127 7010
all 7011
all 7012
all 7013
spec 1157 5059 1170
spec 7014 5247 7015
spec 7005 57 7016
spec 6998 5059 7017
spec 6994 20 7018
mp 1108 7019 1176
spec 2044 113 2064
mp 1421 7021 1463
mp 850 7022 965
mp 5295 7020 7023
mp 5364 6990 7024
mp 6911 6956 7025
= 4938 6908
= 57 6906
+ 837 6912
= 57 7029
+ 7029 0
= 6904 7031
imp 6126 7032
imp 7030 7033
+ 57 733
= 7035 11
imp 4083 7036
imp 2313 7037
all 7038
spec 2323 4938 2324
spec 7039 6906 7040
spec 7034 6908 7041
spec 2332 5445 2334
= 57 5361
spec 2338 5361 2344
= 57 5059
spec 2348 5059 2354
spec 2358 57 2364
mp 2376 7048 2387
mp 7046 7047 7049
mp 7044 7045 7050
mp 5446 7043 7051
mp 7028 7042 7052
+ 54 5509
+ 54 5467
+ 7054 7055
+ 5509 5467
= 7057 6907
+ 819 5258
+ 355 5372
+ 7059 7060
= 7061 6913
+ 54 7059
+ 54 7060
+ 7063 7064
= 7065 6917
imp 7062 7066
imp 1421 7067
+ 2105 842
= 7069 8
+ 54 2105
+ 54 842
+ 7071 7072
= 7073 1429
imp 7070 7074
imp 1421 7075
all 7076
+ 2115 860
= 7078 8
+ 2226 1018
= 7080 372
imp 7079 7081
imp 1434 7082
all 7083
all 7084
+ 2129 113
= 7086 8
+ 2234 930
= 7088 372
imp 7087 7089
imp 1434 7090
all 7091
all 7092
all 7093
spec 1456 5509 1457
spec 7094 5467 7095
spec 7085 1 7096
spec 7077 6907 7097
spec 7068 0 7098
mp 1421 7099 1463
= 6152 5372
= 6154 6016
imp 7101 7102
imp 850 7103
= 6161 893
imp 6160 7105
imp 850 7106
all 7107
+ 1257 859
= 7109 8
+ 2267 1064
= 7111 372
imp 7110 7112
imp 898 7113
all 7114
all 7115
+ 1270 113
= 7117 8
+ 2273 930
= 7119 372
imp 7118 7120
imp 898 7121
all 7122
all 7123
all 7124
spec 946 5248 959
spec 7125 5362 7126
spec 7116 57 7127
spec 7108 5362 7128
spec 7104 8 7129
mp 850 7130 965
= 6190 5257
= 6192 5414
imp 7132 7133
imp 1108 7134
= 6198 893
imp 6197 7136
imp 1108 7137
all 7138
= 4522 8
+ 1422 1112
= 7141 372
imp 7140 7142
imp 1127 7143
all 7144
all 7145
+ 883 113
= 7147 8
+ 1427 1141
= 7149 372
imp 7148 7150
imp 1127 7151
all 7152
all 7153
all 7154
spec 1157 5247 1170
spec 7155 5247 7156
spec 7146 57 7157
spec 7139 5247 7158
spec 7135 20 7159
mp 1108 7160 1176
spec 4560 113 4580
mp 1421 7162 1463
mp 1421 7163 1463
mp 6185 7161 7164
mp 6147 7131 7165
mp 7058 7100 7166
= 20 7055
= 8 7054
+ 837 7059
= 20 7170
+ 7170 0
= 665 7172
imp 1479 7173
imp 7171 7174
= 733 11
imp 2082 7176
imp 280 7177
all 7178
= 134 11
imp 281 7180
imp 4594 7181
all 7182
all 7183
spec 351 8 729
spec 7184 20 7185
spec 7179 7054 7186
spec 7175 7055 7187
= 0 7170
= 7170 0
+ 1 5509
+ 1 7059
= 7192 5
= 7059 0
+ 20 5258
= 7195 28
refl 5513
law 7197
subst 7196 5248 1 6878 7198
= 7059 6882
refl 5509
law 7201
subst 7200 818 8 2989 7202
subst 7194 5513 2979 7199 7203
subst 7194 2979 8 2981 7204
refl 7191
law 7206
subst 7193 5509 8 7205 7207
+ 0 7059
= 7170 7209
refl 7054
law 7211
subst 7210 54 1 2480 7212
subst 7190 7191 2973 7208 7213
subst 7190 2973 8 2974 7214
subst 7189 7054 8 7215 7212
mp 7169 7188 7216
+ 837 7060
= 0 7218
= 7218 0
+ 1 5467
+ 1 7060
= 7222 5
= 7060 0
+ 1 5372
= 7225 5
= 5372 0
+ 113 5257
= 7228 114
refl 5475
law 7230
subst 7229 5247 1 6868 7231
= 5372 6872
refl 5362
law 7234
subst 7233 819 20 2530 7235
subst 7227 5475 2505 7232 7236
subst 7227 2505 20 2507 7237
refl 5471
law 7239
subst 7226 5362 20 7238 7240
+ 0 5372
= 7060 7242
refl 5467
law 7244
subst 7243 837 1 2469 7245
subst 7224 5471 2495 7241 7246
subst 7224 2495 20 2496 7247
refl 7221
law 7249
subst 7223 5467 20 7248 7250
+ 0 7060
= 7218 7252
refl 7055
law 7254
subst 7253 54 1 2480 7255
subst 7220 7221 2495 7251 7256
subst 7220 2495 20 2496 7257
subst 7219 7055 20 7258 7255
mp 7168 7217 7259
subst 6126 7056 6908 7167 7260
mp 7027 7053 7261
subst 6905 6909 6484 7026 7262
spec 353 4938 729
subst 6644 6903 6484 7263 7264
mp 6640 6902 7265
subst 6482 6485 6480 6639 7266
refl 6467
law 7268
subst 6481 6467 6480 7267 7269
+ 54 6479
+ 7271 6670
+ 6479 6669
= 7273 6479
+ 6493 6674
= 7275 6493
+ 54 6493
+ 7277 6678
= 7278 6498
imp 7276 7279
imp 1108 7280
= 3191 8
+ 54 825
+ 7283 6685
= 7284 893
imp 7282 7285
imp 1108 7286
all 7287
= 3193 8
+ 54 865
+ 7290 1947
= 7291 372
imp 7289 7292
imp 1127 7293
all 7294
all 7295
+ 3104 113
= 7297 8
+ 54 3104
+ 7299 1141
= 7300 372
imp 7298 7301
imp 1127 7302
all 7303
all 7304
all 7305
spec 1157 6479 1170
spec 7306 6669 7307
spec 7296 57 7308
spec 7288 6479 7309
spec 7281 0 7310
mp 1108 7311 1176
+ 6478 5248
= 7313 6478
+ 6492 5258
= 7315 6492
+ 6544 5756
= 7317 6544
imp 7316 7318
imp 850 7319
= 3232 8
+ 61 824
+ 7322 5767
= 7323 893
imp 7321 7324
imp 850 7325
all 7326
= 3234 8
= 3236 372
imp 7328 7329
imp 898 7330
all 7331
all 7332
+ 3103 113
= 7334 8
+ 3242 930
= 7336 372
imp 7335 7337
imp 898 7338
all 7339
all 7340
all 7341
spec 946 6478 959
spec 7342 5248 7343
spec 7333 57 7344
spec 7327 6478 7345
spec 7320 8 7346
mp 850 7347 965
+ 6477 5247
= 7349 6477
+ 6491 5257
= 7351 6491
+ 6583 5303
= 7353 6583
imp 7352 7354
imp 850 7355
= 1105 8
+ 61 823
+ 7358 5310
= 7359 893
imp 7357 7360
imp 850 7361
all 7362
= 1109 8
= 3273 372
imp 7364 7365
imp 898 7366
all 7367
all 7368
+ 877 113
= 7370 8
+ 3277 930
= 7372 372
imp 7371 7373
imp 898 7374
all 7375
all 7376
all 7377
spec 946 6477 959
spec 7378 5247 7379
spec 7369 57 7380
spec 7363 6477 7381
spec 7356 20 7382
mp 850 7383 965
spec 1183 113 1206
mp 850 7385 965
mp 850 7386 965
mp 7350 7384 7387
mp 7314 7348 7388
mp 7274 7312 7389
= 6468 7271
+ 837 6493
= 6416 7392
+ 7392 0
= 6475 7394
imp 105 7395
imp 7393 7396
= 6435 8
+ 6435 20
= 7399 11
imp 281 7400
imp 7398 7401
all 7402
= 6454 8
+ 6454 20
= 7405 11
imp 281 7406
imp 7404 7407
all 7408
all 7409
spec 351 6468 729
spec 7410 0 7411
spec 7403 7271 7412
spec 7397 6670 7413
= 6416 0
+ 57 6422
+ 57 6415
= 7417 0
+ 819 5548
+ 818 7419
+ 54 7420
+ 6906 7421
+ 5445 7420
= 7423 6479
+ 820 5557
+ 819 7425
+ 6912 7426
= 7427 6493
+ 54 7426
+ 6916 7429
= 7430 7277
imp 7428 7431
imp 1421 7432
= 3435 8
+ 54 3340
+ 6925 7435
= 7436 1429
imp 7434 7437
imp 1421 7438
all 7439
= 3437 8
+ 54 3348
+ 2225 7442
= 7443 372
imp 7441 7444
imp 1434 7445
all 7446
all 7447
spec 6950 7420 6951
spec 7448 1 7449
spec 7440 6479 7450
spec 7433 0 7451
mp 1421 7452 1463
+ 5361 7419
= 7454 6478
+ 5371 7425
= 7456 6492
+ 61 7425
+ 5375 7458
= 7459 6544
imp 7457 7460
imp 1108 7461
= 3474 8
+ 61 3339
+ 5384 7464
= 7465 893
imp 7463 7466
imp 1108 7467
all 7468
= 3476 8
= 3479 372
imp 7470 7471
imp 1127 7472
all 7473
all 7474
spec 6984 7419 6985
spec 7475 57 7476
spec 7469 6478 7477
spec 7462 8 7478
mp 1108 7479 1176
+ 5059 5548
= 7481 6477
+ 5075 5557
= 7483 6491
+ 61 5557
+ 5413 7485
= 7486 6583
imp 7484 7487
imp 1108 7488
= 1725 8
+ 61 1502
+ 5420 7491
= 7492 893
imp 7490 7493
imp 1108 7494
all 7495
= 1727 8
= 3506 372
imp 7497 7498
imp 1127 7499
all 7500
all 7501
spec 7014 5548 7015
spec 7502 57 7503
spec 7496 6477 7504
spec 7489 20 7505
mp 1108 7506 1176
spec 1775 113 1795
mp 1108 7508 1176
mp 850 7509 965
mp 7482 7507 7510
mp 7455 7480 7511
mp 7424 7453 7512
= 6422 7421
= 6415 0
= 7417 7031
imp 7515 7516
imp 7030 7517
= 6434 0
+ 57 6434
= 7520 11
imp 7519 7521
imp 2313 7522
all 7523
spec 2323 6422 2324
spec 7524 6906 7525
spec 7518 7421 7526
mp 7028 7527 7052
+ 6908 6668
+ 6907 5683
= 7530 7420
+ 6913 6488
= 7532 7426
+ 6917 6677
= 7534 7429
imp 7533 7535
imp 1421 7536
+ 6922 1504
= 7538 8
+ 6926 6684
= 7540 1429
imp 7539 7541
imp 1421 7542
all 7543
+ 6932 1518
= 7545 8
+ 6935 1640
= 7547 372
imp 7546 7548
imp 1434 7549
all 7550
all 7551
+ 822 884
+ 7553 113
= 7554 8
+ 54 7553
+ 7556 930
= 7557 372
imp 7555 7558
imp 1434 7559
all 7560
all 7561
all 7562
spec 1456 6907 1457
spec 7563 5683 7564
spec 7552 1 7565
spec 7544 7420 7566
spec 7537 0 7567
mp 1421 7568 1463
+ 5362 5549
= 7570 7419
+ 5372 5558
= 7572 7425
+ 6016 5561
= 7574 7458
imp 7573 7575
imp 850 7576
= 4229 8
+ 6024 5569
= 7579 893
imp 7578 7580
imp 850 7581
all 7582
= 4231 8
+ 6969 1685
= 7585 372
imp 7584 7586
imp 898 7587
all 7588
all 7589
+ 884 113
= 7591 8
+ 61 884
+ 7593 930
= 7594 372
imp 7592 7595
imp 898 7596
all 7597
all 7598
all 7599
spec 946 5362 959
spec 7600 5549 7601
spec 7590 57 7602
spec 7583 7419 7603
spec 7577 8 7604
mp 850 7605 965
+ 5247 5548
= 7607 5548
+ 5257 5557
= 7609 5557
+ 5414 5602
= 7611 7485
imp 7610 7612
imp 850 7613
= 4268 8
+ 5421 5610
= 7616 893
imp 7615 7617
imp 850 7618
all 7619
= 4270 8
= 4272 372
imp 7621 7622
imp 898 7623
all 7624
all 7625
+ 1121 930
= 7627 372
imp 7148 7628
imp 898 7629
all 7630
all 7631
all 7632
spec 946 5247 959
spec 7633 5548 7634
spec 7626 57 7635
spec 7620 5548 7636
spec 7614 20 7637
mp 850 7638 965
spec 4310 113 4330
mp 1108 7640 1176
mp 1421 7641 1463
mp 7608 7639 7642
mp 7571 7606 7643
mp 7531 7569 7644
+ 837 6913
= 665 7646
+ 7646 0
= 6415 7648
imp 2082 7649
imp 7647 7650
= 733 8
= 6434 11
imp 1219 7653
imp 7652 7654
all 7655
= 743 8
+ 743 20
= 7658 11
imp 281 7659
imp 7657 7660
all 7661
all 7662
spec 351 4938 729
spec 7663 113 7664
spec 7656 6908 7665
spec 7651 6668 7666
mp 7027 7667 7261
mp 6784 7668 6848
subst 7515 7529 7421 7645 7669
mp 7514 7528 7670
subst 7418 7422 7271 7513 7671
spec 353 6422 729
subst 7415 7416 7271 7672 7673
mp 7391 7414 7674
mp 6783 7675 6899
subst 6476 7272 6480 7390 7676
subst 6476 6480 6467 7270 7677
mp 6473 6474 7678
intro 7679
mp 6433 6471 7680
+ 6313 0
= 7682 665
imp 7683 95
all 7684
imp 7685 95
+ 4600 0
= 7687 733
imp 7688 95
all 7689
imp 7690 95
+ 733 8
= 6442 7692
imp 7693 95
all 7694
imp 7695 95
imp 6406 7696
imp 7691 7697
+ 6655 0
= 7699 743
imp 7700 95
all 7701
imp 7702 95
+ 6657 0
+ 743 8
= 7704 7705
imp 7706 95
all 7707
imp 7708 95
imp 109 7709
imp 7703 7710
all 7711
+ 519 128
+ 7713 0
= 7714 113
imp 7715 95
all 7716
imp 7717 95
+ 7713 20
+ 7719 0
= 7720 136
imp 7721 95
all 7722
imp 7723 95
imp 109 7724
imp 7718 7725
all 7726
all 7727
spec 145 114 729
spec 7728 4938 7729
spec 7712 4939 7730
spec 7698 113 7731
= 7687 8
imp 7733 95
all 7734
imp 7735 95
imp 6667 7736
spec 111 114 729
spec 7737 4938 7738
mp 6385 7739 729
mp 7686 7732 7740
mp 6399 7741 729
mp 6429 7681 7742
mp 6421 6423 7743
intro 7744
mp 6400 6414 7745
intro 7746
gen 7747
gen 7748
gen 7749
gen 7750
spec 6393 362 7751
spec 6384 128 7752
spec 6377 20 7753
spec 6371 0 7754
mp 548 7755 729
mp 545 729 7756
mp 563 6367 7757
intro 7758
= 129 237
imp 7760 95
all 7761
imp 7762 95
= 613 362
imp 7764 95
all 7765
imp 7766 95
imp 6372 95
all 7768
imp 7769 95
imp 529 7770
imp 7767 7771
= 28 519
imp 7773 95
all 7774
imp 7775 95
+ 8 519
= 642 7777
imp 7778 95
all 7779
imp 7780 95
imp 4920 7781
imp 7776 7782
all 7783
+ 8 113
= 664 7785
imp 7786 95
all 7787
imp 7788 95
imp 4934 7789
imp 211 7790
all 7791
all 7792
= 129 7785
imp 7794 95
all 7795
imp 7796 95
imp 407 7797
imp 211 7798
all 7799
all 7800
all 7801
s 7785
+ 7803 0
= 7804 128
imp 7805 95
all 7806
imp 7807 95
imp 7808 95
s 547
+ 7810 0
= 7811 8
imp 7812 95
all 7813
imp 7814 95
imp 7815 95
= 11 547
imp 7817 95
all 7818
imp 7819 95
imp 7816 7820
spec 343 45 729
spec 7821 113 7822
+ 113 21
+ 7824 128
s 7825
+ 7826 0
= 7827 7825
imp 7828 95
all 7829
imp 7830 95
+ 23 113
spec 173 7832 729
+ 547 7803
+ 7834 0
= 7835 7825
imp 7836 95
all 7837
imp 7838 95
= 7827 7834
imp 7840 95
all 7841
imp 7842 95
+ 128 345
+ 7844 237
s 7845
+ 7846 0
+ 541 7810
= 7847 7848
imp 7849 95
all 7850
imp 7851 95
+ 7848 0
= 7853 8
imp 7854 95
all 7855
imp 7856 95
= 7847 8
imp 7858 95
all 7859
imp 7860 95
imp 7857 7861
imp 7852 7862
+ 237 365
+ 7864 362
s 7865
+ 7866 0
= 7867 20
imp 7868 95
all 7869
imp 7870 95
= 7867 8
imp 7872 95
all 7873
imp 7874 95
imp 109 7875
imp 7871 7876
all 7877
s 45
+ 7785 7879
s 7832
spec 126 7881 729
spec 7878 7880 7882
spec 7863 7832 7883
+ 7881 1
= 7885 7880
spec 7841 1 729
+ 7826 1
= 7888 0
= 0 7834
= 7834 0
+ 818 5549
+ 54 7892
+ 61 5329
+ 7893 7894
+ 7892 5329
= 7896 6479
+ 819 5558
+ 355 5076
+ 7898 7899
= 7900 6493
+ 54 7898
+ 61 7899
+ 7902 7903
= 7904 6498
imp 7901 7905
imp 1108 7906
+ 820 1503
+ 838 5089
+ 7908 7909
= 7910 8
+ 54 7908
+ 61 7909
+ 7912 7913
= 7914 893
imp 7911 7915
imp 1108 7916
all 7917
+ 821 1517
+ 831 5103
+ 7919 7920
= 7921 8
+ 54 7919
+ 61 7920
+ 7923 7924
= 7925 372
imp 7922 7926
imp 1127 7927
all 7928
all 7929
+ 822 1535
+ 7931 113
= 7932 8
+ 54 7931
+ 7934 1141
= 7935 372
imp 7933 7936
imp 1127 7937
all 7938
all 7939
all 7940
spec 1157 7892 1170
spec 7941 5329 7942
spec 7930 57 7943
spec 7918 6479 7944
spec 7907 0 7945
mp 1108 7946 1176
+ 61 5558
+ 7948 5261
= 7949 6544
imp 6542 7950
imp 850 7951
+ 61 1503
+ 7953 5270
= 7954 893
imp 6549 7955
imp 850 7956
all 7957
+ 61 1517
+ 7959 5278
= 7960 372
imp 6556 7961
imp 898 7962
all 7963
all 7964
+ 61 1535
+ 7966 930
= 7967 372
imp 6564 7968
imp 898 7969
all 7970
all 7971
all 7972
spec 946 5549 959
spec 7973 5060 7974
spec 7965 57 7975
spec 7958 6478 7976
spec 7952 8 7977
mp 850 7978 965
mp 6540 7979 6637
mp 7897 7947 7980
= 7879 7894
= 7785 7893
+ 837 7898
= 547 7984
= 7803 0
+ 7984 0
= 7834 7987
imp 7986 7988
imp 7985 7989
= 541 8
= 7810 0
= 7848 11
imp 7992 7993
imp 7991 7994
all 7995
= 620 8
+ 620 20
= 7998 11
imp 281 7999
imp 7997 8000
all 8001
all 8002
spec 351 7785 729
spec 8003 7879 8004
spec 7996 7893 8005
spec 7990 7894 8006
= 547 0
+ 7054 6668
+ 5509 5683
= 8010 7892
+ 7059 6488
= 8012 7898
+ 7063 6677
= 8014 7902
imp 8013 8015
imp 1421 8016
+ 2105 1504
= 8018 8
+ 7071 6684
= 8020 1429
imp 8019 8021
imp 1421 8022
all 8023
+ 2115 1518
= 8025 8
+ 2226 1640
= 8027 372
imp 8026 8028
imp 1434 8029
all 8030
all 8031
spec 7094 5683 7095
spec 8032 1 8033
spec 8024 7892 8034
spec 8017 0 8035
mp 1421 8036 1463
+ 5248 5549
= 8038 5549
+ 5258 5558
= 8040 5558
+ 5262 5561
= 8042 7948
imp 8041 8043
imp 850 8044
+ 1248 1503
= 8046 8
+ 5271 5569
= 8048 893
imp 8047 8049
imp 850 8050
all 8051
+ 1257 1517
= 8053 8
+ 2267 1685
= 8055 372
imp 8054 8056
imp 898 8057
all 8058
all 8059
spec 7125 5549 7126
spec 8060 57 8061
spec 8052 5549 8062
spec 8045 8 8063
mp 850 8064 965
+ 5303 5602
= 8066 5602
imp 7610 8067
imp 1421 8068
+ 5310 5610
= 8070 1429
imp 7615 8071
imp 1421 8072
all 8073
+ 1422 1730
= 8075 372
imp 7621 8076
imp 1434 8077
all 8078
all 8079
+ 1427 930
= 8081 372
imp 7148 8082
imp 1434 8083
all 8084
all 8085
all 8086
spec 1456 5247 1457
spec 8087 5548 8088
spec 8080 1 8089
spec 8074 5548 8090
spec 8069 20 8091
mp 1421 8092 1463
mp 7608 8093 7642
mp 8039 8065 8094
mp 8011 8037 8095
= 547 7172
imp 2082 8097
imp 7171 8098
= 541 11
imp 1219 8100
imp 280 8101
all 8102
spec 7184 113 7185
spec 8103 7054 8104
spec 8099 6668 8105
mp 7169 8106 7216
mp 6784 8107 6848
subst 8008 8009 7893 8096 8108
mp 7983 8007 8109
+ 57 45
+ 57 7785
= 8112 0
+ 61 5467
+ 6906 8114
+ 5445 5467
= 8116 5329
+ 6912 7060
= 8118 7899
+ 61 7060
+ 6916 8120
= 8121 7903
imp 8119 8122
imp 1108 8123
+ 2101 842
= 8125 8
+ 61 842
+ 6925 8127
= 8128 893
imp 8126 8129
imp 1108 8130
all 8131
+ 2112 860
= 8133 8
+ 61 860
+ 2225 8135
= 8136 372
imp 8134 8137
imp 1127 8138
all 8139
all 8140
+ 2233 1141
= 8142 372
imp 6943 8143
imp 1127 8144
all 8145
all 8146
all 8147
spec 1157 5445 1170
spec 8148 5467 8149
spec 8141 57 8150
spec 8132 5329 8151
spec 8124 0 8152
mp 1108 8153 1176
= 5377 5261
imp 6957 8155
imp 1421 8156
= 5386 1429
imp 5383 8158
imp 1421 8159
all 8160
+ 2266 1064
= 8162 372
imp 6968 8163
imp 1434 8164
all 8165
all 8166
+ 2272 930
= 8168 372
imp 6977 8169
imp 1434 8170
all 8171
all 8172
all 8173
spec 1456 5361 1457
spec 8174 5362 8175
spec 8167 1 8176
spec 8161 5060 8177
spec 8157 8 8178
mp 1421 8179 1463
mp 5364 8180 7024
mp 8117 8154 8181
= 45 8114
= 7785 0
= 8112 7031
imp 8184 8185
imp 7030 8186
+ 57 547
= 8188 11
imp 8008 8189
imp 2313 8190
all 8191
spec 2323 45 2324
spec 8192 6906 8193
spec 8187 8114 8194
mp 7028 8195 7052
+ 6670 7055
+ 6669 5467
= 8198 5467
+ 6674 7060
= 8200 7060
+ 6678 7064
= 8202 8120
imp 8201 8203
imp 850 8204
+ 1249 842
= 8206 8
+ 6685 7072
= 8208 893
imp 8207 8209
imp 850 8210
all 8211
+ 1258 860
= 8213 8
+ 1947 1018
= 8215 372
imp 8214 8216
imp 898 8217
all 8218
all 8219
+ 1271 113
= 8221 8
+ 1955 930
= 8223 372
imp 8222 8224
imp 898 8225
all 8226
all 8227
all 8228
spec 946 6669 959
spec 8229 5467 8230
spec 8220 57 8231
spec 8212 5467 8232
spec 8205 0 8233
mp 850 8234 965
+ 5756 5376
= 8236 5376
imp 7101 8237
imp 1421 8238
+ 5767 5385
= 8240 1429
imp 6160 8241
imp 1421 8242
all 8243
+ 1393 1064
= 8245 372
imp 7110 8246
imp 1434 8247
all 8248
all 8249
+ 1400 930
= 8251 372
imp 7118 8252
imp 1434 8253
all 8254
all 8255
all 8256
spec 1456 5248 1457
spec 8257 5362 8258
spec 8250 1 8259
spec 8244 5362 8260
spec 8239 8 8261
mp 1421 8262 1463
mp 6147 8263 7165
mp 8199 8235 8264
= 8 6850
+ 6850 0
= 7785 8267
imp 1479 8268
imp 8266 8269
= 547 11
imp 2082 8271
imp 40 8272
all 8273
spec 350 20 6233
spec 8274 6670 8275
spec 8270 7055 8276
mp 6783 8277 6899
mp 7168 8278 7259
subst 8184 8197 8114 8265 8279
mp 8183 8196 8280
subst 8113 8115 7894 8182 8281
spec 353 45 729
subst 7986 8111 7894 8282 8283
mp 7982 8110 8284
subst 7891 7895 6480 7981 8285
refl 7880
law 8287
subst 7890 7880 6480 8286 8288
+ 54 6669
+ 6480 8290
+ 54 6674
+ 6498 8292
= 8293 6498
imp 7276 8294
imp 850 8295
+ 61 825
+ 54 1249
+ 8297 8298
= 8299 893
imp 7282 8300
imp 850 8301
all 8302
= 3195 372
imp 7289 8304
imp 898 8305
all 8306
all 8307
+ 3201 930
= 8309 372
imp 7298 8310
imp 898 8311
all 8312
all 8313
all 8314
spec 946 6479 959
spec 8315 6669 8316
spec 8308 57 8317
spec 8303 6479 8318
spec 8296 0 8319
mp 850 8320 965
mp 7274 8321 7389
= 1 8290
= 7881 6480
+ 818 6493
= 7826 8325
+ 8325 0
= 7888 8327
imp 3313 8328
imp 8326 8329
= 7846 8
+ 7846 1
= 8332 11
imp 3313 8333
imp 8331 8334
all 8335
= 7866 8
+ 7866 20
= 8338 11
imp 281 8339
imp 8337 8340
all 8341
all 8342
spec 351 7881 729
spec 8343 1 8344
spec 8336 6480 8345
spec 8330 8290 8346
= 7826 0
+ 57 7832
+ 57 7825
= 8350 0
+ 61 7420
+ 6906 8352
+ 61 7426
+ 6916 8354
= 8355 6498
imp 7428 8356
imp 1108 8357
+ 61 3340
+ 6925 8359
= 8360 893
imp 7434 8361
imp 1108 8362
all 8363
= 3440 372
imp 7441 8365
imp 1127 8366
all 8367
all 8368
spec 8148 7420 8149
spec 8369 57 8370
spec 8364 6479 8371
spec 8358 0 8372
mp 1108 8373 1176
mp 7424 8374 7512
= 7832 8352
= 7825 0
= 8350 7031
imp 8377 8378
imp 7030 8379
= 7845 0
+ 57 7845
= 8382 11
imp 8381 8383
imp 2313 8384
all 8385
spec 2323 7832 2324
spec 8386 6906 8387
spec 8380 8352 8388
mp 7028 8389 7052
+ 61 6907
+ 8391 6668
+ 61 6913
+ 8393 6677
= 8394 8354
imp 7533 8395
imp 850 8396
+ 61 6922
+ 8398 6684
= 8399 893
imp 7539 8400
imp 850 8401
all 8402
+ 61 6932
+ 8404 1640
= 8405 372
imp 7546 8406
imp 898 8407
all 8408
all 8409
+ 61 7553
+ 8411 930
= 8412 372
imp 7555 8413
imp 898 8414
all 8415
all 8416
all 8417
spec 946 6907 959
spec 8418 5683 8419
spec 8410 57 8420
spec 8403 7420 8421
spec 8397 0 8422
mp 850 8423 965
mp 7531 8424 7644
= 23 8391
+ 818 6913
= 7824 8427
+ 8427 0
= 7825 8429
imp 2082 8430
imp 8428 8431
= 7844 8
= 7845 11
imp 1219 8434
imp 8433 8435
all 8436
= 7864 8
+ 7864 20
= 8439 11
imp 281 8440
imp 8438 8441
all 8442
all 8443
spec 351 23 729
spec 8444 113 8445
spec 8437 8391 8446
spec 8432 6668 8447
= 7824 0
+ 61 5509
+ 7055 8450
+ 5467 5509
= 8452 6907
+ 7060 7059
= 8454 6913
+ 61 7059
+ 7064 8456
= 8457 8393
imp 8455 8458
imp 1108 8459
+ 842 2105
= 8461 8
+ 61 2105
+ 7072 8463
= 8464 893
imp 8462 8465
imp 1108 8466
all 8467
+ 860 2115
= 8469 8
+ 1018 4003
= 8471 372
imp 8470 8472
imp 1127 8473
all 8474
all 8475
+ 885 113
= 8477 8
+ 1027 1141
= 8479 372
imp 8478 8480
imp 1127 8481
all 8482
all 8483
all 8484
spec 1157 5467 1170
spec 8485 5509 8486
spec 8476 57 8487
spec 8468 6907 8488
spec 8460 0 8489
mp 1108 8490 1176
+ 5362 5248
= 8492 5362
+ 5372 5258
= 8494 5372
+ 5376 5262
= 8496 6016
imp 8495 8497
imp 1108 8498
+ 841 1248
= 8500 8
+ 5385 5271
= 8502 893
imp 8501 8503
imp 1108 8504
all 8505
+ 859 1257
= 8507 8
+ 1064 2267
= 8509 372
imp 8508 8510
imp 1127 8511
all 8512
all 8513
+ 1073 1141
= 8515 372
imp 7592 8516
imp 1127 8517
all 8518
all 8519
all 8520
spec 1157 5362 1170
spec 8521 5248 8522
spec 8514 57 8523
spec 8506 5362 8524
spec 8499 8 8525
mp 1108 8526 1176
+ 5414 5303
= 8528 5414
imp 7132 8529
imp 850 8530
+ 5421 5310
= 8532 893
imp 6197 8533
imp 850 8534
all 8535
+ 1112 1422
= 8537 372
imp 7140 8538
imp 898 8539
all 8540
all 8541
spec 7633 5247 7634
spec 8542 57 8543
spec 8536 5247 8544
spec 8531 20 8545
mp 850 8546 965
mp 6185 8547 7164
mp 8493 8527 8548
mp 8453 8491 8549
= 11 8450
= 113 7218
= 21 0
+ 7218 0
= 7824 8554
imp 8553 8555
imp 8552 8556
= 345 0
= 7844 11
imp 8558 8559
imp 4594 8560
all 8561
spec 4605 11 4606
spec 8562 7055 8563
spec 8557 8450 8564
mp 7168 8565 7259
+ 7054 6670
+ 5509 6669
= 8568 5509
+ 7059 6674
= 8570 7059
+ 7063 6678
= 8572 8456
imp 8571 8573
imp 1108 8574
+ 2105 1249
= 8576 8
+ 7071 6685
= 8578 893
imp 8577 8579
imp 1108 8580
all 8581
+ 2115 1258
= 8583 8
+ 2226 1947
= 8585 372
imp 8584 8586
imp 1127 8587
all 8588
all 8589
+ 2234 1141
= 8591 372
imp 7087 8592
imp 1127 8593
all 8594
all 8595
all 8596
spec 1157 5509 1170
spec 8597 6669 8598
spec 8590 57 8599
spec 8582 5509 8600
spec 8575 0 8601
mp 1108 8602 1176
+ 5248 5248
= 8604 5248
+ 5258 5258
= 8606 5258
+ 5262 5756
= 8608 5262
imp 8607 8609
imp 850 8610
= 4481 8
+ 5271 5767
= 8613 893
imp 8612 8614
imp 850 8615
all 8616
= 4483 8
+ 2267 1393
= 8619 372
imp 8618 8620
imp 898 8621
all 8622
all 8623
spec 7125 5248 7126
spec 8624 57 8625
spec 8617 5248 8626
spec 8611 8 8627
mp 850 8628 965
+ 5303 5303
= 8630 5303
imp 7132 8631
imp 1421 8632
+ 5310 5310
= 8634 1429
imp 6197 8635
imp 1421 8636
all 8637
= 4524 372
imp 7140 8639
imp 1434 8640
all 8641
all 8642
spec 8087 5247 8088
spec 8643 1 8644
spec 8638 5247 8645
spec 8633 20 8646
mp 1421 8647 1463
mp 6185 8648 7164
mp 8605 8629 8649
mp 8569 8603 8650
= 21 7172
imp 105 8652
imp 7171 8653
spec 7184 0 7185
spec 349 7054 8655
spec 8654 6670 8656
mp 7169 8657 7216
mp 6783 8658 6899
subst 8553 8567 8450 8651 8659
mp 8551 8566 8660
subst 8449 8451 8391 8550 8661
mp 8426 8448 8662
mp 6784 8663 6848
subst 8377 8392 8352 8425 8664
mp 8376 8390 8665
subst 8351 8353 6480 8375 8666
spec 353 7832 729
subst 8348 8349 6480 8667 8668
mp 8324 8347 8669
= 1 6669
spec 4628 6669 4629
= 1 5248
spec 4633 5248 4634
= 1 5247
spec 4638 5247 4639
spec 4643 1 4644
mp 4651 8677 4657
mp 8675 8676 8678
mp 8673 8674 8679
mp 8671 8672 8680
mp 8323 8670 8681
subst 7889 8291 6480 8322 8682
subst 7889 6480 7880 8289 8683
mp 7886 7887 8684
intro 8685
mp 7843 7884 8686
+ 547 0
= 8688 7824
imp 8689 95
all 8690
imp 8691 95
= 550 7844
imp 8693 95
all 8694
imp 8695 95
+ 7844 8
= 7853 8697
imp 8698 95
all 8699
imp 8700 95
imp 7815 8701
imp 8696 8702
+ 620 0
= 8704 7864
imp 8705 95
all 8706
imp 8707 95
+ 7998 0
+ 7864 8
= 8709 8710
imp 8711 95
all 8712
imp 8713 95
imp 109 8714
imp 8708 8715
all 8716
+ 237 519
+ 8718 0
= 8719 113
imp 8720 95
all 8721
imp 8722 95
+ 8718 20
+ 8724 0
= 8725 136
imp 8726 95
all 8727
imp 8728 95
imp 109 8729
imp 8723 8730
all 8731
all 8732
spec 145 7785 729
spec 8733 23 8734
spec 8717 7879 8735
spec 8703 113 8736
= 129 21
imp 8738 95
all 8739
imp 8740 95
= 114 128
imp 8742 95
all 8743
imp 8744 95
= 613 8
imp 8746 95
all 8747
imp 8748 95
= 550 6313
imp 8750 95
all 8751
imp 8752 95
imp 8749 8753
imp 8745 8754
= 135 6321
imp 8756 95
all 8757
imp 8758 95
imp 109 8759
imp 7763 8760
all 8761
= 613 113
imp 8763 95
all 8764
imp 8765 95
= 7687 136
imp 8767 95
all 8768
imp 8769 95
imp 109 8770
imp 8766 8771
all 8772
all 8773
spec 145 8 729
spec 8774 20 8775
spec 8762 113 8776
spec 8755 11 8777
mp 211 8778 729
= 113 11
imp 2082 8749
spec 111 113 729
spec 8781 11 8782
= 0 21
refl 11
law 8785
subst 8784 11 113 729 8786
mp 8780 8783 8787
mp 8741 8779 8788
mp 8692 8737 8789
mp 7808 8790 729
mp 7839 8687 8791
mp 7831 7833 8792
intro 8793
mp 7809 7823 8794
intro 8795
intro 8796
gen 8797
gen 8798
gen 8799
gen 8800
spec 7802 362 8801
spec 7793 128 8802
spec 7784 113 8803
spec 7772 20 8804
mp 7763 8805 729
mp 533 8806 729
mp 545 729 8807
mp 548 7759 8808
intro 8809
= 236 519
imp 8811 95
all 8812
imp 8813 95
= 10 594
imp 8815 95
all 8816
imp 8817 95
imp 8818 4923
imp 231 196
all 8820
= 259 8
imp 8822 95
all 8823
imp 8824 95
imp 8825 95
imp 8826 410
spec 343 8 729
spec 8827 0 8828
s 21
+ 8830 0
= 8831 21
imp 8832 95
all 8833
imp 8834 95
spec 173 11 729
+ 9 160
+ 8837 0
= 8838 21
imp 8839 95
all 8840
imp 8841 95
= 8831 8837
imp 8843 95
all 8844
imp 8845 95
s 345
+ 8847 0
+ 160 258
= 8848 8849
imp 8850 95
all 8851
imp 8852 95
+ 8849 0
= 8854 8
imp 8855 95
all 8856
imp 8857 95
= 8848 8
imp 8859 95
all 8860
imp 8861 95
imp 8858 8862
imp 8853 8863
s 365
+ 8865 0
= 8866 20
imp 8867 95
all 8868
imp 8869 95
= 8866 8
imp 8871 95
all 8872
imp 8873 95
imp 109 8874
imp 8870 8875
all 8876
+ 185 9
spec 126 12 729
spec 8877 8878 8879
spec 8864 11 8880
+ 12 57
= 8882 8878
spec 8844 57 729
+ 8830 57
= 8885 0
+ 818 5043
+ 61 8887
= 0 8837
= 8837 0
+ 837 57
+ 61 8891
+ 818 57
+ 54 8893
+ 8892 8894
+ 8891 8893
= 8896 8887
+ 819 57
+ 5050 8898
+ 819 5043
= 8899 8900
+ 61 5050
+ 54 8898
+ 8902 8903
+ 61 8900
= 8904 8905
imp 8901 8906
imp 850 8907
+ 5059 6477
= 8909 8
+ 54 6477
+ 5124 8911
= 8912 893
imp 8910 8913
imp 850 8914
all 8915
+ 5075 6491
= 8917 8
+ 54 6491
+ 5133 8919
= 8920 372
imp 8918 8921
imp 898 8922
all 8923
all 8924
+ 1496 113
= 8926 8
+ 5142 930
= 8928 372
imp 8927 8929
imp 898 8930
all 8931
all 8932
all 8933
spec 946 8891 959
spec 8934 8893 8935
spec 8925 57 8936
spec 8916 8887 8937
spec 8908 0 8938
mp 850 8939 965
+ 1770 1178
+ 61 5043
= 8941 8942
imp 5633 8943
imp 1108 8944
= 5632 8
= 8941 893
imp 8946 8947
imp 1108 8948
all 8949
= 8941 372
imp 8946 8951
imp 1127 8952
all 8953
all 8954
spec 1791 57 1792
spec 8955 57 8956
spec 8950 5043 8957
spec 8945 8 8958
mp 1108 8959 1176
mp 5633 8960 5677
mp 8897 8940 8961
= 9 8894
= 185 8892
= 9 5051
+ 5051 0
= 8837 8966
imp 5351 8967
imp 8965 8968
= 160 8
= 258 0
= 8849 11
imp 8971 8972
imp 8970 8973
all 8974
all 5339
spec 351 185 729
spec 8976 9 8977
spec 8975 8892 8978
spec 8969 8894 8979
= 9 0
= 5352 0
+ 54 8891
+ 837 1
+ 61 8984
+ 8983 8985
+ 8891 8984
= 8987 8891
+ 54 5050
+ 61 5241
+ 8989 8990
= 8991 8902
imp 5293 8992
imp 1108 8993
= 5294 8
= 5409 893
imp 8995 8996
imp 1108 8997
all 8998
= 5415 372
imp 5302 9000
imp 1127 9001
all 9002
all 9003
+ 5420 1141
= 9005 372
imp 8927 9006
imp 1127 9007
all 9008
all 9009
all 9010
spec 1157 8891 1170
spec 9011 8984 9012
spec 9004 57 9013
spec 8999 8891 9014
spec 8994 0 9015
mp 1108 9016 1176
spec 2044 8 2064
mp 1421 9018 1463
mp 850 9019 965
mp 8988 9017 9020
= 0 8985
= 57 8983
+ 5354 0
= 5352 9024
imp 105 9025
imp 5458 9026
spec 2323 0 2324
spec 2322 8983 9028
spec 9027 8985 9029
= 57 8891
spec 2332 8891 2334
spec 2338 57 2344
mp 2376 9033 2387
mp 9031 9032 9034
mp 9023 9030 9035
= 0 5356
= 5356 0
+ 0 8984
= 5474 11
= 5241 0
= 5241 2
refl 8984
law 9043
subst 9042 837 1 2469 9044
subst 9041 1420 1 2420 9045
refl 9039
law 9047
subst 9040 8984 1 9046 9048
+ 0 5241
= 5356 9050
refl 8985
law 9052
subst 9051 61 0 2958 9053
subst 9038 9039 2 9049 9054
subst 9038 2 0 2922 9055
subst 9037 8985 0 9056 9053
mp 9022 9036 9057
subst 8982 8986 8892 9021 9058
spec 353 0 729
subst 8981 221 8892 9059 9060
mp 8964 8980 9061
+ 818 1
+ 54 9063
+ 8983 9064
+ 8891 9063
= 9066 8893
+ 5050 5542
= 9068 8898
+ 54 5542
+ 8989 9070
= 9071 8903
imp 9069 9072
imp 1421 9073
= 7481 8
+ 5407 5595
= 9076 1429
imp 9075 9077
imp 1421 9078
all 9079
= 7483 8
+ 5413 5602
= 9082 372
imp 9081 9083
imp 1434 9084
all 9085
all 9086
+ 5420 930
= 9088 372
imp 8927 9089
imp 1434 9090
all 9091
all 9092
all 9093
spec 1456 8891 1457
spec 9094 9063 9095
spec 9087 1 9096
spec 9080 8893 9097
spec 9074 0 9098
mp 1421 9099 1463
spec 1775 8 1795
mp 1108 9101 1176
mp 850 9102 965
mp 9067 9100 9103
= 8 9064
= 2318 9024
imp 281 9106
imp 5458 9107
spec 5454 8983 5455
spec 9108 9064 9109
mp 9023 9110 9035
= 0 5543
= 5543 0
+ 1 9063
= 5702 5
= 5542 0
= 5542 2
refl 9063
law 9118
subst 9117 818 8 2989 9119
subst 9116 2979 8 2981 9120
refl 9114
law 9122
subst 9115 9063 8 9121 9123
+ 0 5542
= 5543 9125
refl 9064
law 9127
subst 9126 54 1 2480 9128
subst 9113 9114 2973 9124 9129
subst 9113 2973 8 2974 9130
subst 9112 9064 8 9131 9128
mp 9105 9111 9132
subst 5353 9065 8894 9104 9133
subst 5351 5352 8894 9134 5506
mp 8963 9062 9135
subst 8890 8895 8888 8962 9136
refl 8878
law 9138
subst 8889 8878 8888 9137 9139
+ 61 8893
+ 9141 8983
+ 8893 8891
= 9143 8887
+ 8898 5050
= 9145 8900
+ 61 8898
+ 9147 8989
= 9148 8905
imp 9146 9149
imp 850 9150
+ 6477 5059
= 9152 8
+ 61 6477
+ 9154 5407
= 9155 893
imp 9153 9156
imp 850 9157
all 9158
+ 6491 5075
= 9160 8
+ 6583 5413
= 9162 372
imp 9161 9163
imp 898 9164
all 9165
all 9166
+ 823 113
= 9168 8
+ 7358 930
= 9170 372
imp 9169 9171
imp 898 9172
all 9173
all 9174
all 9175
spec 946 8893 959
spec 9176 8891 9177
spec 9167 57 9178
spec 9159 8887 9179
spec 9151 0 9180
mp 850 9181 965
+ 1178 1770
= 9183 8942
imp 5633 9184
imp 850 9185
= 9183 893
imp 8946 9187
imp 850 9188
all 9189
= 9183 372
imp 8946 9191
imp 898 9192
all 9193
all 9194
spec 1202 57 1203
spec 9195 57 9196
spec 9190 5043 9197
spec 9186 8 9198
mp 850 9199 965
mp 5633 9200 5677
mp 9144 9182 9201
= 12 9141
+ 818 8898
= 8830 9204
+ 9204 0
= 8885 9206
imp 2329 9207
imp 9205 9208
= 8847 8
+ 8847 57
= 9211 11
imp 2329 9212
imp 9210 9213
all 9214
= 8865 8
+ 8865 20
= 9217 11
imp 281 9218
imp 9216 9219
all 9220
all 9221
spec 351 12 729
spec 9222 57 9223
spec 9215 9141 9224
spec 9209 8983 9225
= 8830 0
+ 57 11
+ 57 21
= 9229 0
+ 61 9063
+ 8983 9231
+ 61 5542
+ 8989 9233
= 9234 9147
imp 9069 9235
imp 1108 9236
+ 61 5548
+ 5407 9238
= 9239 893
imp 9075 9240
imp 1108 9241
all 9242
= 7486 372
imp 9081 9244
imp 1127 9245
all 9246
all 9247
spec 9011 9063 9012
spec 9248 57 9249
spec 9243 8893 9250
spec 9237 0 9251
mp 1108 9252 1176
mp 9067 9253 9103
= 11 9231
= 9229 9024
imp 8553 9256
imp 5458 9257
+ 57 345
= 9259 11
imp 8558 9260
imp 2313 9261
all 9262
spec 2323 11 2324
spec 9263 8983 9264
spec 9258 9231 9265
mp 9023 9266 9035
+ 9064 8985
+ 9063 8984
= 9269 9063
+ 5542 5241
= 9271 5542
+ 9070 8990
= 9273 9233
imp 9272 9274
imp 1108 9275
= 6744 8
+ 5595 5408
= 9278 893
imp 9277 9279
imp 1108 9280
all 9281
= 6746 8
+ 5602 5414
= 9284 372
imp 9283 9285
imp 1127 9286
all 9287
all 9288
+ 1502 113
= 9290 8
+ 5610 1141
= 9292 372
imp 9291 9293
imp 1127 9294
all 9295
all 9296
all 9297
spec 1157 9063 1170
spec 9298 8984 9299
spec 9289 57 9300
spec 9282 9063 9301
spec 9276 0 9302
mp 1108 9303 1176
spec 2779 8 2801
mp 850 9305 965
mp 1421 9306 1463
mp 9270 9304 9307
= 20 5543
+ 5543 0
= 21 9310
imp 105 9311
imp 9309 9312
spec 349 9064 8655
spec 9313 8985 9314
mp 9105 9315 9132
mp 9022 9316 9057
subst 8553 9268 9231 9308 9317
mp 9255 9267 9318
subst 9230 9232 9141 9254 9319
spec 353 11 729
subst 9227 9228 9141 9320 9321
mp 9203 9226 9322
mp 9023 9323 9035
subst 8886 9142 8888 9202 9324
subst 8886 8888 8878 9140 9325
mp 8883 8884 9326
intro 9327
mp 8846 8881 9328
= 8854 136
imp 9330 95
all 9331
imp 9332 95
imp 8825 9333
imp 303 9334
all 6319
= 236 113
imp 9337 95
all 9338
imp 9339 95
= 6320 136
imp 9341 95
all 9342
imp 9343 95
imp 109 9344
imp 9340 9345
all 9346
all 9347
spec 145 185 729
spec 9348 8 9349
spec 9336 9 9350
spec 9335 0 9351
mp 231 9352 729
mp 178 9353 729
mp 8842 9329 9354
mp 8835 8836 9355
intro 9356
mp 341 8829 9357
intro 9358
gen 9359
gen 9360
spec 8821 362 9361
spec 8819 113 9362
mp 8814 9363 729
mp 532 729 9364
mp 533 8810 9365
intro 9366
= 221 594
imp 9368 95
all 9369
imp 9370 95
imp 8818 9371
imp 231 479
all 9373
= 28 1
imp 9375 95
all 9376
imp 9377 95
imp 9378 95
imp 122 95
imp 9380 322
spec 233 8 729
spec 9381 1 9382
s 2505
+ 9384 0
= 9385 2505
imp 9386 95
all 9387
imp 9388 95
spec 173 2979 729
+ 9 20
+ 9391 0
= 9392 2505
imp 9393 95
all 9394
imp 9395 95
= 9385 9391
imp 9397 95
all 9398
imp 9399 95
s 2412
+ 9401 0
+ 160 113
= 9402 9403
imp 9404 95
all 9405
imp 9406 95
+ 9403 0
= 9408 8
imp 9409 95
all 9410
imp 9411 95
= 9402 8
imp 9413 95
all 9414
imp 9415 95
imp 9412 9416
imp 9407 9417
s 3030
+ 9419 0
= 9420 20
imp 9421 95
all 9422
imp 9423 95
= 9420 8
imp 9425 95
all 9426
imp 9427 95
imp 109 9428
imp 9424 9429
all 9430
+ 185 8
s 2979
spec 126 9433 729
spec 9431 9432 9434
spec 9418 2979 9435
+ 9433 0
= 9437 9432
spec 9398 0 729
+ 9384 8
= 9440 0
= 0 9391
= 9391 0
+ 8892 9064
+ 8902 9070
= 9445 9147
imp 9069 9446
imp 850 9447
+ 5124 5595
= 9449 893
imp 9075 9450
imp 850 9451
all 9452
+ 5133 5602
= 9454 372
imp 9081 9455
imp 898 9456
all 9457
all 9458
spec 8934 9063 8935
spec 9459 57 9460
spec 9453 8893 9461
spec 9448 0 9462
mp 850 9463 965
mp 9067 9464 9103
= 9391 8966
imp 281 9466
imp 8965 9467
= 9403 11
imp 1479 9469
imp 8970 9470
all 9471
spec 8976 8 8977
spec 9472 8892 9473
spec 9468 9064 9474
mp 8964 9475 9061
mp 9105 9476 9132
subst 9443 9444 9141 9465 9477
refl 9432
law 9479
subst 9442 9432 9141 9478 9480
+ 8894 8985
+ 8893 8984
= 9483 8893
+ 8898 5241
= 9485 8898
+ 8903 8990
= 9487 9147
imp 9486 9488
imp 1108 9489
= 7349 8
+ 8911 5408
= 9492 893
imp 9491 9493
imp 1108 9494
all 9495
= 7351 8
+ 8919 5414
= 9498 372
imp 9497 9499
imp 1127 9500
all 9501
all 9502
+ 54 823
+ 9504 1141
= 9505 372
imp 9169 9506
imp 1127 9507
all 9508
all 9509
all 9510
spec 1157 8893 1170
spec 9511 8984 9512
spec 9503 57 9513
spec 9496 8893 9514
spec 9490 0 9515
mp 1108 9516 1176
spec 1183 8 1206
mp 850 9518 965
mp 850 9519 965
mp 9484 9517 9520
= 9433 8894
+ 837 8898
= 9384 9523
+ 9523 0
= 9440 9525
imp 105 9526
imp 9524 9527
= 9401 8
+ 9401 20
= 9530 11
imp 281 9531
imp 9529 9532
all 9533
= 9419 8
+ 9419 20
= 9536 11
imp 281 9537
imp 9535 9538
all 9539
all 9540
spec 351 9433 729
spec 9541 0 9542
spec 9534 8894 9543
spec 9528 8985 9544
= 9384 0
+ 57 2979
+ 57 2505
= 9548 0
= 2979 9064
= 2505 0
= 9548 9024
imp 9551 9552
imp 5458 9553
= 2412 0
+ 57 2412
= 9556 11
imp 9555 9557
imp 2313 9558
all 9559
spec 2323 2979 2324
spec 9560 8983 9561
spec 9554 9064 9562
mp 9023 9563 9035
+ 54 8984
+ 9064 9565
+ 54 5241
+ 9070 9567
= 9568 9070
imp 9272 9569
imp 1421 9570
+ 5595 5296
= 9572 1429
imp 9277 9573
imp 1421 9574
all 9575
= 6748 372
imp 9283 9577
imp 1434 9578
all 9579
all 9580
+ 5610 930
= 9582 372
imp 9291 9583
imp 1434 9584
all 9585
all 9586
all 9587
spec 1456 9063 1457
spec 9588 8984 9589
spec 9581 1 9590
spec 9576 9063 9591
spec 9571 0 9592
mp 1421 9593 1463
mp 9270 9594 9307
= 1 9565
= 2505 9310
imp 3313 9597
imp 9309 9598
= 2412 11
imp 3313 9600
imp 280 9601
all 9602
spec 7184 1 7185
spec 9603 9064 9604
spec 9599 9565 9605
mp 9105 9606 9132
= 1 8984
spec 4628 8984 4629
spec 4633 1 4634
mp 4651 9610 4657
mp 9608 9609 9611
mp 9596 9607 9612
subst 9551 9566 9064 9595 9613
mp 9550 9564 9614
subst 9549 9065 8894 9104 9615
spec 353 2979 729
subst 9546 9547 8894 9616 9617
mp 9522 9545 9618
mp 9022 9619 9057
subst 9441 9482 9141 9521 9620
subst 9441 9141 9432 9481 9621
mp 9438 9439 9622
intro 9623
mp 9400 9436 9624
= 9408 136
imp 9626 95
all 9627
imp 9628 95
imp 122 9629
imp 303 9630
spec 9336 8 9350
spec 9631 1 9632
mp 231 9633 729
mp 9378 9634 729
mp 9396 9625 9635
mp 9389 9390 9636
intro 9637
mp 9379 9383 9638
intro 9639
gen 9640
gen 9641
spec 9374 362 9642
spec 9372 128 9643
mp 4915 9644 729
mp 523 729 9645
mp 527 9367 9646
intro 9647
= 362 1
= 547 547
imp 9649 9650
* 519 0
+ 9652 541
= 9653 541
imp 9654 95
all 9655
imp 9656 95
imp 9657 95
imp 580 9658
imp 9659 95
imp 523 9660
imp 9661 95
imp 9651 9662
imp 9663 95
imp 9649 581
+ 9652 20
= 9666 541
imp 9667 95
all 9668
imp 9669 95
imp 9670 95
imp 527 9671
imp 9672 95
imp 523 9673
imp 9674 95
imp 9665 9675
imp 9676 95
= 519 1
= 20 541
imp 9678 9679
= 259 594
imp 9681 95
all 9682
imp 9683 95
* 594 0
+ 9685 113
= 9686 620
imp 9687 95
all 9688
imp 9689 95
imp 9690 95
imp 9684 9691
imp 9692 95
imp 9371 9693
imp 9694 95
imp 9680 9695
imp 9696 95
= 0 541
imp 9678 9698
+ 9685 8
= 9700 620
imp 9701 95
all 9702
imp 9703 95
imp 9704 95
imp 8818 9705
imp 9706 95
imp 9371 9707
imp 9708 95
imp 9699 9709
imp 9710 95
imp 9711 281
imp 9697 9712
= 594 1
= 8 620
imp 9714 9715
= 221 614
imp 9717 95
all 9718
imp 9719 95
* 614 0
+ 9721 20
= 9722 8718
imp 9723 95
all 9724
imp 9725 95
imp 9726 95
imp 648 9727
imp 9728 95
imp 9720 9729
imp 9730 95
imp 9716 9731
imp 9732 95
= 0 620
imp 9714 9734
= 10 614
imp 9736 95
all 9737
imp 9738 95
+ 9721 8
= 9740 8718
imp 9741 95
all 9742
imp 9743 95
imp 9744 95
imp 9739 9745
imp 9746 95
imp 9720 9747
imp 9748 95
imp 9735 9749
imp 9750 95
imp 9751 105
imp 9733 9752
all 9753
= 8 8718
imp 293 9755
+ 362 594
= 305 9757
imp 9758 95
all 9759
imp 9760 95
imp 9761 95
imp 303 9762
imp 9763 95
imp 299 9764
imp 9765 95
imp 9756 9766
imp 9767 95
= 0 8718
imp 293 9769
= 323 9757
imp 9771 95
all 9772
imp 9773 95
imp 9774 95
imp 322 9775
imp 9776 95
imp 299 9777
imp 9778 95
imp 9770 9779
imp 9780 95
imp 9781 105
imp 9768 9782
all 9783
all 9784
spec 339 547 729
spec 9785 362 9786
spec 9754 8 9787
spec 9713 547 9788
mp 9677 9789 729
refl 547
law 9791
intro 9792
mp 9651 729 9793
mp 580 729 729
* 362 1
+ 9796 547
= 9797 547
spec 9655 1 729
* 519 1
+ 9800 541
= 9801 0
+ 1 547
spec 6 547 729
+ 0 541
= 9801 9805
mul0 362
law 9807
refl 9797
law 9809
subst 9806 9796 1 9808 9810
subst 9802 9803 547 9804 9811
mp 9798 9799 9812
intro 9813
mp 9657 9795 9814
intro 9815
intro 9816
mp 9661 9794 9817
intro 9818
mp 9664 9790 9819
intro 9820
mp 582 9648 9821
intro 9822
imp 555 95
imp 549 9824
imp 9825 95
imp 6370 542
= 8704 594
imp 9828 95
all 9829
imp 9830 95
imp 9831 183
imp 9832 95
imp 9827 9833
imp 9834 95
= 11 620
imp 9836 95
all 9837
imp 9838 95
imp 9835 9839
= 28 8718
imp 9841 95
all 9842
imp 9843 95
imp 9844 9836
= 8719 20
imp 9846 95
all 9847
imp 9848 95
imp 9849 183
imp 9850 95
imp 9845 9851
imp 9852 95
= 11 8718
imp 9854 95
all 9855
imp 9856 95
imp 9853 9857
all 9858
spec 413 547 729
spec 9859 362 9860
spec 9840 0 9861
mp 9826 9862 729
mp 576 9823 9863
intro 9864
imp 9711 9839
imp 452 9734
= 372 8718
imp 9868 95
all 9869
imp 9870 95
imp 9871 95
imp 231 9872
imp 9873 95
imp 479 9874
imp 9875 95
imp 9867 9876
imp 9877 95
imp 9878 9857
all 9879
spec 517 547 729
spec 9880 362 9881
spec 9866 8 9882
mp 9677 9883 729
mp 572 9865 9884
intro 9885
imp 540 95
imp 534 9887
imp 9888 95
= 613 594
imp 9890 95
all 9891
imp 9892 95
imp 9893 529
= 619 237
imp 9895 95
all 9896
imp 9897 95
imp 9898 183
imp 9899 95
imp 9894 9900
imp 9901 95
imp 9902 4923
= 28 614
imp 9904 95
all 9905
imp 9906 95
imp 9907 4920
= 642 20
imp 9909 95
all 9910
imp 9911 95
imp 9912 183
imp 9913 95
imp 9908 9914
imp 9915 95
imp 9916 4937
all 9917
spec 413 362 729
spec 9918 113 9919
spec 9903 20 9920
mp 9889 9921 729
mp 568 9886 9922
intro 9923
= 0 547
imp 9649 9925
= 10 519
imp 9927 95
all 9928
imp 9929 95
+ 9652 8
= 9931 541
imp 9932 95
all 9933
imp 9934 95
imp 9935 95
imp 9930 9936
imp 9937 95
imp 523 9938
imp 9939 95
imp 9926 9940
imp 9941 95
spec 9713 0 9788
mp 9677 9943 729
imp 542 9699
= 0 4924
imp 9714 9946
imp 6372 9947
all 9948
= 614 1
= 0 4938
imp 9950 9951
imp 6378 9952
all 9953
all 9954
= 113 1
imp 9956 9951
imp 6385 9957
all 9958
all 9959
all 9960
+ 665 0
= 9962 8
imp 9963 95
all 9964
imp 9965 95
= 11 665
imp 9967 95
all 9968
imp 9969 95
spec 206 0 729
spec 205 4938 9971
= 6395 8
imp 9973 95
all 9974
imp 9975 95
imp 9976 95
spec 6412 0 6413
+ 665 8
s 9979
+ 9980 0
= 9981 9979
imp 9982 95
all 9983
imp 9984 95
+ 4938 0
spec 173 9986 729
= 6425 9979
imp 9988 95
all 9989
imp 9990 95
= 9981 6424
imp 9992 95
all 9993
imp 9994 95
+ 733 20
s 9996
+ 9997 0
= 9998 6437
imp 9999 95
all 10000
imp 10001 95
= 9998 8
imp 10003 95
all 10004
imp 10005 95
imp 6446 10006
imp 10002 10007
+ 743 113
s 10009
+ 10010 0
= 10011 20
imp 10012 95
all 10013
imp 10014 95
= 10011 8
imp 10016 95
all 10017
imp 10018 95
imp 109 10019
imp 10015 10020
all 10021
s 9986
spec 126 10023 729
spec 10022 6467 10024
spec 10008 9986 10025
+ 10023 113
= 10027 6467
spec 9993 113 729
+ 9980 128
= 10030 0
+ 61 5215
+ 10032 6668
+ 5215 5683
= 10034 6479
+ 6489 6488
= 10036 6493
+ 61 6489
+ 10038 6677
= 10039 6498
imp 10037 10040
imp 850 10041
+ 6502 1504
= 10043 8
+ 61 6502
+ 10045 6684
= 10046 893
imp 10044 10047
imp 850 10048
all 10049
+ 6512 1518
= 10051 8
+ 61 6512
+ 10053 1640
= 10054 372
imp 10052 10055
imp 898 10056
all 10057
all 10058
+ 851 1529
+ 822 10060
+ 10061 113
= 10062 8
+ 61 10061
+ 10064 930
= 10065 372
imp 10063 10066
imp 898 10067
all 10068
all 10069
all 10070
spec 946 5215 959
spec 10071 5683 10072
spec 10059 57 10073
spec 10050 6479 10074
spec 10042 0 10075
mp 850 10076 965
+ 5060 5549
= 10078 6478
+ 5076 5558
= 10080 6492
+ 5082 5561
= 10082 6544
imp 10081 10083
imp 850 10084
+ 5089 1503
= 10086 8
+ 5095 5569
= 10088 893
imp 10087 10089
imp 850 10090
all 10091
+ 5103 1517
= 10093 8
+ 5106 1685
= 10095 372
imp 10094 10096
imp 898 10097
all 10098
all 10099
+ 10060 113
= 10101 8
+ 61 10060
+ 10103 930
= 10104 372
imp 10102 10105
imp 898 10106
all 10107
all 10108
all 10109
spec 946 5060 959
spec 10110 5549 10111
spec 10100 57 10112
spec 10092 6478 10113
spec 10085 8 10114
mp 850 10115 965
= 9454 6583
imp 7484 10117
imp 850 10118
+ 5142 5610
= 10120 893
imp 7490 10121
imp 850 10122
all 10123
+ 5152 1730
= 10125 372
imp 7497 10126
imp 898 10127
all 10128
all 10129
+ 61 1529
+ 10131 930
= 10132 372
imp 7007 10133
imp 898 10134
all 10135
all 10136
all 10137
spec 946 5059 959
spec 10138 5548 10139
spec 10130 57 10140
spec 10124 6477 10141
spec 10119 20 10142
mp 850 10143 965
mp 7482 10144 7510
mp 10079 10116 10145
mp 10035 10077 10146
= 10023 10032
+ 818 6489
= 9980 10149
+ 10149 0
= 10030 10151
imp 2082 10152
imp 10150 10153
= 9997 8
+ 9997 237
= 10156 11
imp 1219 10157
imp 10155 10158
all 10159
= 10010 8
+ 10010 20
= 10162 11
imp 281 10163
imp 10161 10164
all 10165
all 10166
spec 351 10023 729
spec 10167 113 10168
spec 10160 10032 10169
spec 10154 6668 10170
= 9980 0
+ 57 9986
+ 57 9979
= 10174 0
+ 6906 8391
+ 6916 8393
= 10177 10038
imp 6915 10178
imp 1108 10179
+ 6925 8398
= 10181 893
imp 6924 10182
imp 1108 10183
all 10184
+ 2225 8404
= 10186 372
imp 6934 10187
imp 1127 10188
all 10189
all 10190
spec 8148 6907 8149
spec 10191 57 10192
spec 10185 5215 10193
spec 10180 0 10194
mp 1108 10195 1176
mp 6911 10196 7025
= 9986 8391
= 9979 0
= 10174 7031
imp 10199 10200
imp 7030 10201
= 9996 0
+ 57 9996
= 10204 11
imp 10203 10205
imp 2313 10206
all 10207
spec 2323 9986 2324
spec 10208 6906 10209
spec 10202 8391 10210
mp 7028 10211 7052
+ 6908 6670
+ 6907 6669
= 10214 6907
+ 6913 6674
= 10216 6913
+ 6917 6678
= 10218 8393
imp 10217 10219
imp 1108 10220
+ 6922 1249
= 10222 8
+ 6926 6685
= 10224 893
imp 10223 10225
imp 1108 10226
all 10227
+ 6932 1258
= 10229 8
+ 6935 1947
= 10231 372
imp 10230 10232
imp 1127 10233
all 10234
all 10235
+ 7556 1141
= 10237 372
imp 7555 10238
imp 1127 10239
all 10240
all 10241
all 10242
spec 1157 6907 1170
spec 10243 6669 10244
spec 10236 57 10245
spec 10228 6907 10246
spec 10221 0 10247
mp 1108 10248 1176
+ 6016 5756
= 10250 6016
imp 8495 10251
imp 850 10252
+ 6024 5767
= 10254 893
imp 8501 10255
imp 850 10256
all 10257
+ 6969 1393
= 10259 372
imp 8508 10260
imp 898 10261
all 10262
all 10263
spec 7600 5248 7601
spec 10264 57 10265
spec 10258 5362 10266
spec 10253 8 10267
mp 850 10268 965
mp 8493 10269 8548
mp 10215 10249 10270
= 9979 7648
imp 105 10272
imp 7647 10273
= 9996 11
imp 281 10275
imp 7652 10276
all 10277
spec 7663 0 7664
spec 10278 6908 10279
spec 10274 6670 10280
mp 7027 10281 7261
mp 6783 10282 6899
subst 10199 10213 8391 10271 10283
mp 10198 10212 10284
subst 10175 10176 10032 10197 10285
spec 353 9986 729
subst 10172 10173 10032 10286 10287
mp 10148 10171 10288
mp 6784 10289 6848
subst 10031 10033 6480 10147 10290
subst 10031 6480 6467 7270 10291
mp 10028 10029 10292
intro 10293
mp 9995 10026 10294
spec 7698 0 7731
mp 7686 10296 7740
mp 9976 10297 729
mp 9991 10295 10298
mp 9985 9987 10299
intro 10300
mp 9977 9978 10301
mp 9970 9972 10302
= 10 665
imp 10304 95
all 10305
imp 10306 95
imp 10307 95
spec 343 0 729
spec 342 4938 10309
+ 6313 1
+ 10311 665
s 10312
+ 10313 0
= 10314 10312
imp 10315 95
all 10316
imp 10317 95
+ 114 1
+ 10319 4938
spec 173 10320 729
+ 6415 9
+ 10322 0
= 10323 10312
imp 10324 95
all 10325
imp 10326 95
= 10314 10322
imp 10328 95
all 10329
imp 10330 95
+ 4600 1
+ 10332 733
s 10333
+ 10334 0
+ 6434 160
= 10335 10336
imp 10337 95
all 10338
imp 10339 95
+ 10336 0
= 10341 8
imp 10342 95
all 10343
imp 10344 95
= 10335 8
imp 10346 95
all 10347
imp 10348 95
imp 10345 10349
imp 10340 10350
+ 6655 1
+ 10352 743
s 10353
+ 10354 0
= 10355 20
imp 10356 95
all 10357
imp 10358 95
= 10355 8
imp 10360 95
all 10361
imp 10362 95
imp 109 10363
imp 10359 10364
all 10365
+ 6422 185
s 10320
spec 126 10368 729
spec 10366 10367 10369
spec 10351 10320 10370
+ 10368 1
= 10372 10367
spec 10329 1 729
+ 10313 1
= 10375 0
= 0 10322
= 10322 0
+ 61 5445
+ 7421 10379
+ 7420 5445
= 10381 6479
+ 7426 6912
= 10383 6493
+ 61 6912
+ 7429 10385
= 10386 6498
imp 10384 10387
imp 1108 10388
+ 3340 2101
= 10390 8
+ 61 2101
+ 7435 10392
= 10393 893
imp 10391 10394
imp 1108 10395
all 10396
+ 3348 2112
= 10398 8
+ 61 2112
+ 7442 10400
= 10401 372
imp 10399 10402
imp 1127 10403
all 10404
all 10405
+ 3359 113
= 10407 8
+ 54 3359
+ 10409 1141
= 10410 372
imp 10408 10411
imp 1127 10412
all 10413
all 10414
all 10415
spec 1157 7420 1170
spec 10416 5445 10417
spec 10406 57 10418
spec 10397 6479 10419
spec 10389 0 10420
mp 1108 10421 1176
+ 7419 5361
= 10423 6478
+ 7425 5371
= 10425 6492
+ 7458 5375
= 10427 6544
imp 10426 10428
imp 850 10429
+ 3339 1497
= 10431 8
+ 7464 5384
= 10433 893
imp 10432 10434
imp 850 10435
all 10436
+ 3347 1512
= 10438 8
+ 3478 2266
= 10440 372
imp 10439 10441
imp 898 10442
all 10443
all 10444
+ 3358 113
= 10446 8
+ 3485 930
= 10448 372
imp 10447 10449
imp 898 10450
all 10451
all 10452
all 10453
spec 946 7419 959
spec 10454 5361 10455
spec 10445 57 10456
spec 10437 6478 10457
spec 10430 8 10458
mp 850 10459 965
+ 7485 5413
= 10461 6583
imp 6581 10462
imp 850 10463
+ 7491 5420
= 10465 893
imp 6588 10466
imp 850 10467
all 10468
+ 3505 1729
= 10470 372
imp 6595 10471
imp 898 10472
all 10473
all 10474
+ 3510 930
= 10476 372
imp 6603 10477
imp 898 10478
all 10479
all 10480
all 10481
spec 946 5548 959
spec 10482 5059 10483
spec 10475 57 10484
spec 10469 6477 10485
spec 10464 20 10486
mp 850 10487 965
mp 6579 10488 6636
mp 10424 10460 10489
mp 10382 10422 10490
= 185 10379
+ 837 7426
= 6415 10493
+ 10493 0
= 10322 10495
imp 8981 10496
imp 10494 10497
= 6434 8
= 10336 11
imp 5351 10500
imp 10499 10501
all 10502
= 6453 8
+ 6453 20
= 10505 11
imp 281 10506
imp 10504 10507
all 10508
all 10509
spec 351 6422 729
spec 10510 185 10511
spec 10503 7421 10512
spec 10498 10379 10513
mp 7514 10514 7670
+ 6906 6670
+ 5445 6669
= 10517 5445
+ 6912 6674
= 10519 6912
+ 6916 6678
= 10521 10385
imp 10520 10522
imp 1108 10523
+ 2101 1249
= 10525 8
+ 6925 6685
= 10527 893
imp 10526 10528
imp 1108 10529
all 10530
+ 2112 1258
= 10532 8
+ 2225 1947
= 10534 372
imp 10533 10535
imp 1127 10536
all 10537
all 10538
spec 8148 6669 8149
spec 10539 57 10540
spec 10531 5445 10541
spec 10524 0 10542
mp 1108 10543 1176
+ 5361 5248
= 10545 5361
+ 5371 5258
= 10547 5371
+ 5375 5756
= 10549 5375
imp 10548 10550
imp 1421 10551
= 1985 8
+ 5384 5767
= 10554 1429
imp 10553 10555
imp 1421 10556
all 10557
= 1987 8
+ 2266 1393
= 10560 372
imp 10559 10561
imp 1434 10562
all 10563
all 10564
spec 8174 5248 8175
spec 10565 1 10566
spec 10558 5361 10567
spec 10552 8 10568
mp 1421 10569 1463
+ 5413 5303
= 10571 5413
imp 6991 10572
imp 1421 10573
+ 5420 5310
= 10575 1429
imp 5309 10576
imp 1421 10577
all 10578
= 2017 372
imp 6999 10580
imp 1434 10581
all 10582
all 10583
+ 1737 930
= 10585 372
imp 7007 10586
imp 1434 10587
all 10588
all 10589
all 10590
spec 1456 5059 1457
spec 10591 5247 10592
spec 10584 1 10593
spec 10579 5059 10594
spec 10574 20 10595
mp 1421 10596 1463
mp 5295 10597 7023
mp 10546 10570 10598
mp 10518 10544 10599
= 5352 7031
imp 105 10601
imp 7030 10602
spec 2322 6906 9028
spec 10603 6670 10604
mp 7028 10605 7052
mp 6783 10606 6899
subst 8982 10516 10379 10600 10607
subst 8981 221 10379 10608 9060
mp 10492 10515 10609
subst 10378 10380 6480 10491 10610
refl 10367
law 10612
subst 10377 10367 6480 10611 10613
= 10368 6480
= 10313 8325
= 10375 8327
imp 3313 10617
imp 10616 10618
= 10334 8
+ 10334 1
= 10621 11
imp 3313 10622
imp 10620 10623
all 10624
= 10354 8
+ 10354 20
= 10627 11
imp 281 10628
imp 10626 10629
all 10630
all 10631
spec 351 10368 729
spec 10632 1 10633
spec 10625 6480 10634
spec 10619 8290 10635
= 10313 0
+ 57 10320
+ 57 10312
= 10639 0
= 10320 8352
= 10312 0
= 10639 7031
imp 10642 10643
imp 7030 10644
= 10333 0
+ 57 10333
= 10647 11
imp 10646 10648
imp 2313 10649
all 10650
spec 2323 10320 2324
spec 10651 6906 10652
spec 10645 8352 10653
mp 7028 10654 7052
+ 6483 6908
+ 5683 6907
= 10657 7420
+ 6488 6913
= 10659 7426
+ 6495 6917
= 10661 8354
imp 10660 10662
imp 850 10663
+ 1504 6922
= 10665 8
+ 6505 6926
= 10667 893
imp 10666 10668
imp 850 10669
all 10670
+ 1518 6932
= 10672 8
+ 6515 6935
= 10674 372
imp 10673 10675
imp 898 10676
all 10677
all 10678
spec 6532 6907 6533
spec 10679 57 10680
spec 10671 7420 10681
spec 10664 0 10682
mp 850 10683 965
+ 5549 5362
= 10685 7419
+ 5558 5372
= 10687 7425
+ 5561 6016
= 10689 7458
imp 10688 10690
imp 1108 10691
+ 1503 841
= 10693 8
+ 5569 6024
= 10695 893
imp 10694 10696
imp 1108 10697
all 10698
+ 1517 859
= 10700 8
+ 1685 6969
= 10702 372
imp 10701 10703
imp 1127 10704
all 10705
all 10706
spec 6571 5362 6572
spec 10707 57 10708
spec 10699 7419 10709
spec 10692 8 10710
mp 1108 10711 1176
= 9284 7485
imp 6747 10713
imp 1108 10714
+ 5610 5421
= 10716 893
imp 6752 10717
imp 1108 10718
all 10719
+ 1730 1112
= 10721 372
imp 6758 10722
imp 1127 10723
all 10724
all 10725
spec 6610 5247 6611
spec 10726 57 10727
spec 10720 5548 10728
spec 10715 20 10729
mp 1108 10730 1176
mp 6745 10731 6779
mp 10686 10712 10732
mp 10658 10684 10733
= 10319 6483
= 10311 6642
= 10312 6645
imp 6126 10737
imp 10736 10738
= 10332 8
= 10333 11
imp 4083 10741
imp 10740 10742
all 10743
= 10352 8
+ 10352 20
= 10746 11
imp 281 10747
imp 10745 10748
all 10749
all 10750
spec 351 10319 729
spec 10751 4938 10752
spec 10744 6483 10753
spec 10739 6908 10754
= 10311 0
+ 6483 8290
+ 6495 8292
= 10758 6495
imp 6676 10759
imp 850 10760
+ 6505 8298
= 10762 893
imp 6683 10763
imp 850 10764
all 10765
+ 6515 1362
= 10767 372
imp 6691 10768
imp 898 10769
all 10770
all 10771
spec 6532 6669 6533
spec 10772 57 10773
spec 10766 5683 10774
spec 10761 0 10775
mp 850 10776 965
mp 6673 10777 6781
= 10311 6645
imp 3313 10779
imp 6643 10780
= 10332 11
imp 3313 10782
imp 6649 10783
all 10784
spec 6662 1 6663
spec 10785 6483 10786
spec 10781 8290 10787
mp 6641 10788 6901
mp 8323 10789 8681
subst 10756 10757 6483 10778 10790
mp 10735 10755 10791
mp 7027 10792 7261
subst 10642 10656 8352 10734 10793
mp 10641 10655 10794
subst 10640 8353 6480 8375 10795
spec 353 10320 729
subst 10637 10638 6480 10796 10797
mp 10615 10636 10798
mp 8323 10799 8681
subst 10376 8291 6480 8322 10800
subst 10376 6480 10367 10614 10801
mp 10373 10374 10802
intro 10803
mp 10331 10371 10804
+ 6415 0
= 10806 10311
imp 10807 95
all 10808
imp 10809 95
+ 6434 0
= 10811 10332
imp 10812 95
all 10813
imp 10814 95
+ 10332 8
= 10341 10816
imp 10817 95
all 10818
imp 10819 95
imp 178 10820
imp 10815 10821
+ 6453 0
= 10823 10352
imp 10824 95
all 10825
imp 10826 95
+ 10505 0
+ 10352 8
= 10828 10829
imp 10830 95
all 10831
imp 10832 95
imp 109 10833
imp 10827 10834
all 10835
+ 732 519
+ 10837 0
= 10838 113
imp 10839 95
all 10840
imp 10841 95
+ 10837 20
+ 10843 0
= 10844 136
imp 10845 95
all 10846
imp 10847 95
imp 109 10848
imp 10842 10849
all 10850
all 10851
spec 145 6422 729
spec 10852 10319 10853
spec 10836 185 10854
spec 10822 4938 10855
= 129 1
imp 10857 95
all 10858
imp 10859 95
= 9962 6313
imp 10861 95
all 10862
imp 10863 95
+ 733 0
= 10865 4600
imp 10866 95
all 10867
imp 10868 95
+ 4600 8
= 10811 10870
imp 10871 95
all 10872
imp 10873 95
imp 8749 10874
imp 10869 10875
+ 743 0
= 10877 6655
imp 10878 95
all 10879
imp 10880 95
+ 7658 0
+ 6655 8
= 10882 10883
imp 10884 95
all 10885
imp 10886 95
imp 109 10887
imp 10881 10888
all 10889
+ 732 0
= 10891 113
imp 10892 95
all 10893
imp 10894 95
+ 732 20
+ 10896 0
= 10897 136
imp 10898 95
all 10899
imp 10900 95
imp 109 10901
imp 10895 10902
all 10903
all 10904
spec 145 4938 729
spec 10905 114 10906
spec 10890 113 10907
spec 10876 1 10908
= 4938 114
= 10865 8
imp 10911 95
all 10912
imp 10913 95
imp 6126 10914
spec 111 4938 729
spec 10915 114 10916
= 0 6313
refl 114
law 10919
subst 10918 114 4938 729 10920
mp 10910 10917 10921
mp 10864 10909 10922
spec 8781 1 8782
mp 9956 10924 729
mp 10860 10923 10925
mp 10810 10856 10926
mp 10307 10927 729
mp 10327 10805 10928
mp 10318 10321 10929
intro 10930
mp 10308 10310 10931
mp 9966 10303 10932
intro 10933
intro 10934
gen 10935
gen 10936
gen 10937
gen 10938
spec 9961 362 10939
spec 9955 128 10940
spec 9949 20 10941
spec 9945 0 10942
mp 548 10943 729
mp 9649 10944 729
intro 10945
mp 9926 729 10946
s 620
+ 10948 0
= 10949 4927
imp 10950 95
all 10951
imp 10952 95
imp 10953 8818
imp 542 10954
s 643
+ 10956 0
= 10957 4941
imp 10958 95
all 10959
imp 10960 95
imp 10961 9739
imp 6372 10962
all 10963
+ 637 637
= 6395 10965
imp 10966 95
all 10967
imp 10968 95
= 10 637
imp 10970 95
all 10971
imp 10972 95
imp 10969 10973
imp 6378 10974
all 10975
all 10976
= 6395 4964
imp 10978 95
all 10979
imp 10980 95
imp 10981 457
imp 6385 10982
all 10983
all 10984
all 10985
imp 4837 95
imp 8749 95
imp 10988 273
spec 233 113 729
spec 10989 0 10990
+ 665 4964
+ 10992 8
s 10993
+ 10994 0
= 10995 10993
imp 10996 95
all 10997
imp 10998 95
+ 4938 4949
+ 11000 0
spec 173 11001 729
+ 6424 128
+ 11003 0
= 11004 10993
imp 11005 95
all 11006
imp 11007 95
= 10995 11003
imp 11009 95
all 11010
imp 11011 95
+ 733 5018
+ 11013 20
s 11014
+ 11015 0
+ 6437 237
= 11016 11017
imp 11018 95
all 11019
imp 11020 95
+ 11017 0
= 11022 8
imp 11023 95
all 11024
imp 11025 95
= 11016 8
imp 11027 95
all 11028
imp 11029 95
imp 11026 11030
imp 11021 11031
+ 362 362
+ 743 11033
+ 11034 113
s 11035
+ 11036 0
= 11037 20
imp 11038 95
all 11039
imp 11040 95
= 11037 8
imp 11042 95
all 11043
imp 11044 95
imp 109 11045
imp 11041 11046
all 11047
+ 6467 113
s 11001
spec 126 11050 729
spec 11048 11049 11051
spec 11032 11001 11052
+ 11050 1
= 11054 11049
spec 11010 1 729
+ 10994 1
= 11057 0
+ 61 5891
= 0 11003
= 11003 0
+ 6480 6668
+ 6479 5683
= 11063 5891
+ 6493 6488
+ 819 5752
= 11065 11066
+ 6498 6677
+ 61 11066
= 11068 11069
imp 11067 11070
imp 850 11071
+ 825 1504
= 11073 8
+ 8297 6684
= 11075 893
imp 11074 11076
imp 850 11077
all 11078
+ 865 1518
= 11080 8
+ 1020 1640
= 11082 372
imp 11081 11083
imp 898 11084
all 11085
all 11086
spec 8315 5683 8316
spec 11087 57 11088
spec 11079 5891 11089
spec 11072 0 11090
mp 850 11091 965
+ 6478 5549
= 11093 5066
+ 6492 5558
= 11095 5752
+ 6544 5561
= 11097 5755
imp 11096 11098
imp 850 11099
+ 824 1503
= 11101 8
+ 7322 5569
= 11103 893
imp 11102 11104
imp 850 11105
all 11106
+ 864 1517
= 11108 8
+ 1066 1685
= 11110 372
imp 11109 11111
imp 898 11112
all 11113
all 11114
spec 7342 5549 7343
spec 11115 57 11116
spec 11107 5066 11117
spec 11100 8 11118
mp 850 11119 965
+ 6477 5548
= 11121 5065
+ 6491 5557
= 11123 5751
+ 6583 5602
= 11125 5803
imp 11124 11126
imp 850 11127
+ 823 1502
= 11129 8
+ 7358 5610
= 11131 893
imp 11130 11132
imp 850 11133
all 11134
+ 852 1516
= 11136 8
+ 1114 1730
= 11138 372
imp 11137 11139
imp 898 11140
all 11141
all 11142
spec 7378 5548 7379
spec 11143 57 11144
spec 11135 5065 11145
spec 11128 20 11146
mp 850 11147 965
+ 1178 1771
= 11149 5171
imp 850 11150
imp 5633 11151
= 11149 5175
imp 1184 11153
imp 5633 11154
all 11155
= 11149 372
imp 1184 11157
imp 5642 11158
all 11159
all 11160
+ 1178 1141
= 11162 372
imp 1195 11163
imp 5642 11164
all 11165
all 11166
all 11167
spec 5662 57 5663
spec 11168 1 11169
spec 11161 5043 11170
spec 11156 57 11171
spec 11152 113 11172
mp 5633 11173 5677
mp 850 11174 965
mp 11122 11148 11175
mp 11094 11120 11176
mp 11064 11092 11177
= 6467 6480
= 6424 8325
= 11003 8327
imp 2082 11181
imp 11180 11182
= 6437 8
= 11017 11
imp 1219 11185
imp 11184 11186
all 11187
s 743
+ 6655 11189
= 11190 8
+ 11190 20
= 11192 11
imp 281 11193
imp 11191 11194
all 11195
all 11196
spec 351 6467 729
spec 11197 113 11198
spec 11188 6480 11199
spec 11183 6668 11200
mp 11179 11201 7267
mp 6784 11202 6848
subst 11061 11062 11059 11178 11203
refl 11049
law 11205
subst 11060 11049 11059 11204 11206
+ 11059 8290
+ 5891 6669
= 11209 5891
+ 11066 6674
= 11211 11066
+ 11069 8292
= 11213 11069
imp 11212 11214
imp 850 11215
+ 820 5763
+ 11217 1249
= 11218 8
+ 61 11217
+ 11220 8298
= 11221 893
imp 11219 11222
imp 850 11223
all 11224
+ 821 5776
+ 11226 1258
= 11227 8
+ 61 11226
+ 11229 1362
= 11230 372
imp 11228 11231
imp 898 11232
all 11233
all 11234
* 5043 519
+ 11236 57
+ 851 11237
+ 822 11238
+ 11239 113
= 11240 8
+ 61 11239
+ 11242 930
= 11243 372
imp 11241 11244
imp 898 11245
all 11246
all 11247
all 11248
spec 946 5891 959
spec 11249 6669 11250
spec 11235 57 11251
spec 11225 5891 11252
spec 11216 0 11253
mp 850 11254 965
= 5753 5752
= 5757 5755
imp 11256 11257
imp 850 11258
= 5768 893
imp 5765 11260
imp 850 11261
all 11262
+ 5776 1257
= 11264 8
+ 5779 1393
= 11266 372
imp 11265 11267
imp 898 11268
all 11269
all 11270
+ 11238 113
= 11272 8
+ 61 11238
+ 11274 930
= 11275 372
imp 11273 11276
imp 898 11277
all 11278
all 11279
all 11280
spec 946 5066 959
spec 11281 5248 11282
spec 11271 57 11283
spec 11263 5066 11284
spec 11259 8 11285
mp 850 11286 965
= 5801 5751
= 5804 5803
imp 11288 11289
imp 850 11290
= 5812 893
imp 5810 11292
imp 850 11293
all 11294
+ 5775 858
= 11296 8
+ 5820 1422
= 11298 372
imp 11297 11299
imp 898 11300
all 11301
all 11302
+ 11237 113
= 11304 8
+ 61 11237
+ 11306 930
= 11307 372
imp 11305 11308
imp 898 11309
all 11310
all 11311
all 11312
spec 946 5065 959
spec 11313 5247 11314
spec 11303 57 11315
spec 11295 5065 11316
spec 11291 20 11317
mp 850 11318 965
spec 5839 113 5882
mp 5835 11320 5884
mp 850 11321 965
mp 5796 11319 11322
mp 5745 11287 11323
mp 11210 11255 11324
= 11050 11059
+ 818 11066
= 10994 11327
+ 11327 0
= 11057 11329
imp 3313 11330
imp 11328 11331
= 11015 8
+ 11015 1
= 11334 11
imp 3313 11335
imp 11333 11336
all 11337
= 11036 8
+ 11036 20
= 11340 11
imp 281 11341
imp 11339 11342
all 11343
all 11344
spec 351 11050 729
spec 11345 1 11346
spec 11338 11059 11347
spec 11332 8290 11348
= 10994 0
+ 57 11001
+ 57 10993
= 11352 0
+ 818 5923
+ 61 11354
+ 6906 11355
+ 5445 11354
= 11357 5891
+ 819 5931
+ 6912 11359
= 11360 11066
+ 61 11359
+ 6916 11362
= 11363 11069
imp 11361 11364
imp 1108 11365
+ 820 5940
+ 2101 11367
= 11368 8
+ 61 11367
+ 6925 11370
= 11371 893
imp 11369 11372
imp 1108 11373
all 11374
+ 822 6031
+ 821 11376
+ 2112 11377
= 11378 8
+ 61 11377
+ 2225 11380
= 11381 372
imp 11379 11382
imp 1127 11383
all 11384
all 11385
spec 8148 11354 8149
spec 11386 57 11387
spec 11375 5891 11388
spec 11366 0 11389
mp 1108 11390 1176
= 5932 5752
= 5935 5755
imp 11392 11393
imp 1108 11394
= 5944 893
imp 5942 11396
imp 1108 11397
all 11398
+ 1512 11376
= 11400 8
+ 61 11376
+ 2266 11402
= 11403 372
imp 11401 11404
imp 1127 11405
all 11406
all 11407
spec 6984 5923 6985
spec 11408 57 11409
spec 11399 5066 11410
spec 11395 8 11411
mp 1108 11412 1176
= 5131 5751
= 5969 5803
imp 11414 11415
imp 1108 11416
= 5975 893
imp 5141 11418
imp 1108 11419
all 11420
+ 1511 6031
= 11422 8
+ 61 6031
+ 1729 11424
= 11425 372
imp 11423 11426
imp 1127 11427
all 11428
all 11429
spec 7014 5062 7015
spec 11430 57 11431
spec 11421 5065 11432
spec 11417 20 11433
mp 1108 11434 1176
spec 5174 113 5206
mp 5167 11436 5208
mp 850 11437 965
mp 5123 11435 11438
mp 5925 11413 11439
mp 11358 11391 11440
= 11001 11355
= 10993 0
= 11352 7031
imp 11443 11444
imp 7030 11445
= 11014 0
+ 57 11014
= 11448 11
imp 11447 11449
imp 2313 11450
all 11451
spec 2323 11001 2324
spec 11452 6906 11453
spec 11446 11355 11454
mp 7028 11455 7052
+ 54 11354
+ 11457 6670
+ 11354 6669
= 11459 11354
+ 11359 6674
= 11461 11359
+ 54 11359
+ 11463 6678
= 11464 11362
imp 11462 11465
imp 1108 11466
+ 11367 1249
= 11468 8
+ 54 11367
+ 11470 6685
= 11471 893
imp 11469 11472
imp 1108 11473
all 11474
+ 11377 1258
= 11476 8
+ 54 11377
+ 11478 1947
= 11479 372
imp 11477 11480
imp 1127 11481
all 11482
all 11483
+ 11236 1
+ 851 11485
+ 822 11486
+ 11487 113
= 11488 8
+ 54 11487
+ 11490 1141
= 11491 372
imp 11489 11492
imp 1127 11493
all 11494
all 11495
all 11496
spec 1157 11354 1170
spec 11497 6669 11498
spec 11484 57 11499
spec 11475 11354 11500
spec 11467 0 11501
mp 1108 11502 1176
+ 5923 5248
= 11504 5923
+ 5931 5258
= 11506 5931
+ 5934 5756
= 11508 5934
imp 11507 11509
imp 850 11510
+ 5940 1248
= 11512 8
+ 5943 5767
= 11514 893
imp 11513 11515
imp 850 11516
all 11517
+ 11376 1257
= 11519 8
+ 11402 1393
= 11521 372
imp 11520 11522
imp 898 11523
all 11524
all 11525
+ 11486 113
= 11527 8
+ 61 11486
+ 11529 930
= 11530 372
imp 11528 11531
imp 898 11532
all 11533
all 11534
all 11535
spec 946 5923 959
spec 11536 5248 11537
spec 11526 57 11538
spec 11518 5923 11539
spec 11511 8 11540
mp 850 11541 965
= 6057 5078
+ 5968 5303
= 11544 5968
imp 11543 11545
imp 850 11546
+ 5974 5310
= 11548 893
imp 6065 11549
imp 850 11550
all 11551
+ 6031 858
= 11553 8
+ 11424 1422
= 11555 372
imp 11554 11556
imp 898 11557
all 11558
all 11559
+ 11485 113
= 11561 8
+ 61 11485
+ 11563 930
= 11564 372
imp 11562 11565
imp 898 11566
all 11567
all 11568
all 11569
spec 946 5062 959
spec 11570 5247 11571
spec 11560 57 11572
spec 11552 5062 11573
spec 11547 20 11574
mp 850 11575 965
spec 6091 113 6111
mp 5835 11577 5884
mp 1421 11578 1463
mp 6052 11576 11579
mp 11505 11542 11580
mp 11460 11503 11581
= 11000 11457
+ 837 11359
= 10992 11584
+ 11584 0
= 10993 11586
imp 105 11587
imp 11585 11588
= 11013 8
= 11014 11
imp 281 11591
imp 11590 11592
all 11593
= 11034 8
+ 11034 20
= 11596 11
imp 281 11597
imp 11595 11598
all 11599
all 11600
spec 351 11000 729
spec 11601 0 11602
spec 11594 11457 11603
spec 11589 6670 11604
= 10992 0
+ 54 6118
+ 6908 11607
+ 6907 6118
= 11609 11354
+ 355 5079
+ 6913 11611
= 11612 11359
+ 54 11611
+ 6917 11614
= 11615 11463
imp 11613 11616
imp 1421 11617
+ 838 5092
+ 6922 11619
= 11620 8
+ 54 11619
+ 6926 11622
= 11623 1429
imp 11621 11624
imp 1421 11625
all 11626
+ 831 6032
+ 6932 11628
= 11629 8
+ 54 11628
+ 6935 11631
= 11632 372
imp 11630 11633
imp 1434 11634
all 11635
all 11636
spec 7563 6118 7564
spec 11637 1 11638
spec 11627 11354 11639
spec 11618 0 11640
mp 1421 11641 1463
+ 5362 5063
= 11643 5923
+ 5372 5079
= 11645 5931
+ 6016 5083
= 11647 5934
imp 11646 11648
imp 850 11649
+ 841 5092
= 11651 8
+ 6024 5096
= 11653 893
imp 11652 11654
imp 850 11655
all 11656
+ 859 6032
= 11658 8
+ 6969 6035
= 11660 372
imp 11659 11661
imp 898 11662
all 11663
all 11664
spec 7600 5063 7601
spec 11665 57 11666
spec 11657 5923 11667
spec 11650 8 11668
mp 850 11669 965
+ 5247 5062
= 11671 5062
+ 5257 5078
= 11673 5078
+ 5414 5134
= 11675 5968
imp 11674 11676
imp 850 11677
+ 840 5091
= 11679 8
+ 5421 5143
= 11681 893
imp 11680 11682
imp 850 11683
all 11684
+ 858 6031
= 11686 8
+ 1112 6074
= 11688 372
imp 11687 11689
imp 898 11690
all 11691
all 11692
spec 7633 5062 7634
spec 11693 57 11694
spec 11685 5062 11695
spec 11678 20 11696
mp 850 11697 965
+ 1179 5169
= 11699 5169
imp 1421 11700
imp 5167 11701
= 11699 5175
imp 2780 11703
imp 5167 11704
all 11705
= 11699 372
imp 2780 11707
imp 5180 11708
all 11709
all 11710
+ 1179 5186
= 11712 372
imp 2790 11713
imp 5180 11714
all 11715
all 11716
all 11717
spec 5201 1 5202
spec 11718 1 11719
spec 11711 5043 11720
spec 11706 1 11721
spec 11702 113 11722
mp 5167 11723 5208
mp 1421 11724 1463
mp 11672 11698 11725
mp 11644 11670 11726
mp 11610 11642 11727
= 4949 11607
= 10992 7648
imp 5223 11730
imp 7647 11731
= 5018 0
= 11013 11
imp 11733 11734
imp 7652 11735
all 11736
spec 7663 4949 7664
spec 11737 6908 11738
spec 11732 11607 11739
mp 7027 11740 7261
+ 6668 6668
+ 5683 5683
= 11743 6118
+ 6488 6488
= 11745 11611
+ 6677 6677
= 11747 11614
imp 11746 11748
imp 1421 11749
+ 1504 1504
= 11751 8
+ 6684 6684
= 11753 1429
imp 11752 11754
imp 1421 11755
all 11756
+ 1518 1518
= 11758 8
+ 1640 1640
= 11760 372
imp 11759 11761
imp 1434 11762
all 11763
all 11764
+ 1648 930
= 11766 372
imp 6524 11767
imp 1434 11768
all 11769
all 11770
all 11771
spec 1456 5683 1457
spec 11772 5683 11773
spec 11765 1 11774
spec 11757 6118 11775
spec 11750 0 11776
mp 1421 11777 1463
= 5559 5079
= 5562 5083
imp 11779 11780
imp 1421 11781
= 5570 1429
imp 5568 11783
imp 1421 11784
all 11785
+ 1517 1517
= 11787 8
+ 1685 1685
= 11789 372
imp 11788 11790
imp 1434 11791
all 11792
all 11793
spec 6737 5549 6738
spec 11794 1 11795
spec 11786 5063 11796
spec 11782 8 11797
mp 1421 11798 1463
= 5600 5078
= 5603 5134
imp 11800 11801
imp 1421 11802
= 5611 1429
imp 5609 11804
imp 1421 11805
all 11806
+ 1516 1516
= 11808 8
+ 1730 1730
= 11810 372
imp 11809 11811
imp 1434 11812
all 11813
all 11814
spec 6770 5548 6771
spec 11815 1 11816
spec 11807 5062 11817
spec 11803 20 11818
mp 1421 11819 1463
spec 5637 113 5667
mp 5633 11821 5677
mp 1421 11822 1463
mp 5594 11820 11823
mp 5551 11799 11824
mp 11744 11778 11825
= 4964 6787
imp 2082 11827
imp 6786 11828
= 5018 11
imp 1219 11830
imp 4599 11831
all 11832
spec 6796 113 6797
spec 11833 6668 11834
spec 11829 6668 11835
mp 6784 11836 6848
mp 6784 11837 6848
subst 5223 11742 11607 11826 11838
mp 11729 11741 11839
subst 11606 11608 11457 11728 11840
mp 11583 11605 11841
mp 6783 11842 6899
subst 11443 11458 11355 11582 11843
mp 11442 11456 11844
subst 11353 11356 11059 11441 11845
spec 353 11001 729
subst 11350 11351 11059 11846 11847
mp 11326 11349 11848
mp 8323 11849 8681
subst 11058 11208 11059 11325 11850
subst 11058 11059 11049 11207 11851
mp 11055 11056 11852
intro 11853
mp 11012 11053 11854
= 6425 10992
imp 11856 95
all 11857
imp 11858 95
= 6442 11013
imp 11860 95
all 11861
imp 11862 95
+ 11013 8
= 11022 11864
imp 11865 95
all 11866
imp 11867 95
imp 8749 11868
imp 11863 11869
+ 11190 0
= 11871 11034
imp 11872 95
all 11873
imp 11874 95
+ 11192 0
+ 11034 8
= 11876 11877
imp 11878 95
all 11879
imp 11880 95
imp 109 11881
imp 11875 11882
all 11883
s 732
+ 7713 11885
+ 11886 0
= 11887 113
imp 11888 95
all 11889
imp 11890 95
+ 11886 20
+ 11892 0
= 11893 136
imp 11894 95
all 11895
imp 11896 95
imp 109 11897
imp 11891 11898
all 11899
all 11900
spec 145 6467 729
spec 11901 11000 11902
spec 11884 113 11903
spec 11870 0 11904
spec 7698 4949 7731
mp 7686 11906 7740
mp 10981 11907 729
mp 11859 11905 11908
mp 4837 11909 729
mp 11008 11855 11910
mp 10999 11002 11911
intro 11912
mp 10987 10991 11913
intro 11914
intro 11915
gen 11916
gen 11917
gen 11918
gen 11919
spec 10986 362 11920
spec 10977 128 11921
spec 10964 20 11922
spec 10955 0 11923
mp 548 11924 729
mp 562 11925 729
mp 9930 729 11926
* 362 57
+ 11928 0
= 11929 547
spec 9933 57 729
* 519 57
+ 11932 0
= 11933 541
imp 542 11934
* 594 57
+ 11936 0
= 11937 4924
imp 6372 11938
all 11939
* 614 57
+ 11941 0
= 11942 4938
imp 6378 11943
all 11944
all 11945
* 113 57
+ 11947 0
= 11948 4938
imp 6385 11949
all 11950
all 11951
all 11952
* 128 57
+ 11954 8
= 9962 11955
imp 11956 95
all 11957
imp 11958 95
+ 11955 0
= 11960 665
imp 11961 95
all 11962
imp 11963 95
* 237 57
+ 11965 20
+ 11966 0
= 11967 8
imp 11968 95
all 11969
imp 11970 95
= 11 11966
imp 11972 95
all 11973
imp 11974 95
= 11955 0
imp 11975 11976
imp 11971 11977
spec 206 11948 729
spec 11978 4938 11979
= 6395 11955
imp 11981 95
all 11982
imp 11983 95
imp 11984 95
spec 6412 11948 6413
+ 665 11955
s 11987
+ 11988 0
= 11989 11987
imp 11990 95
all 11991
imp 11992 95
+ 4938 11948
spec 173 11994 729
= 6425 11987
imp 11996 95
all 11997
imp 11998 95
= 11989 6424
imp 12000 95
all 12001
imp 12002 95
+ 733 11966
s 12004
+ 12005 0
= 12006 6437
imp 12007 95
all 12008
imp 12009 95
= 12006 8
imp 12011 95
all 12012
imp 12013 95
imp 6446 12014
imp 12010 12015
+ 11928 113
+ 743 12017
s 12018
+ 12019 0
= 12020 20
imp 12021 95
all 12022
imp 12023 95
= 12020 8
imp 12025 95
all 12026
imp 12027 95
imp 109 12028
imp 12024 12029
all 12030
s 11994
spec 126 12032 729
spec 12031 6467 12033
spec 12016 11994 12034
+ 12032 1
= 12036 6467
spec 12001 1 729
+ 11988 1
= 12039 0
= 12032 6480
= 11988 8325
= 12039 8327
imp 3313 12043
imp 12042 12044
= 12005 8
+ 12005 1
= 12047 11
imp 3313 12048
imp 12046 12049
all 12050
= 12019 8
+ 12019 20
= 12053 11
imp 281 12054
imp 12052 12055
all 12056
all 12057
spec 351 12032 729
spec 12058 1 12059
spec 12051 6480 12060
spec 12045 8290 12061
= 11988 0
+ 57 11994
+ 57 11987
= 12065 0
= 11994 8352
= 11987 0
= 12065 7031
imp 12068 12069
imp 7030 12070
= 12004 0
+ 57 12004
= 12073 11
imp 12072 12074
imp 2313 12075
all 12076
spec 2323 11994 2324
spec 12077 6906 12078
spec 12071 8352 12079
mp 7028 12080 7052
+ 6908 6483
+ 6917 6495
= 12083 8354
imp 7533 12084
imp 1108 12085
+ 6926 6505
= 12087 893
imp 7539 12088
imp 1108 12089
all 12090
+ 6935 6515
= 12092 372
imp 7546 12093
imp 1127 12094
all 12095
all 12096
spec 10243 5683 10244
spec 12097 57 12098
spec 12091 7420 12099
spec 12086 0 12100
mp 1108 12101 1176
mp 7531 12102 7644
= 11948 6483
= 11987 7648
imp 11976 12105
imp 7647 12106
= 11966 0
= 12004 11
imp 12108 12109
imp 7652 12110
all 12111
spec 7663 11948 7664
spec 12112 6908 12113
spec 12107 6483 12114
mp 7027 12115 7261
= 11947 6668
= 11954 6785
= 11955 6787
imp 105 12119
imp 12118 12120
= 11965 8
= 11966 11
imp 281 12123
imp 12122 12124
all 12125
= 11928 8
+ 11928 20
= 12128 11
imp 281 12129
imp 12127 12130
all 12131
all 12132
spec 351 11947 729
spec 12133 0 12134
spec 12126 6668 12135
spec 12121 6670 12136
= 11954 0
= 821 0
* 57 6668
* 57 5683
= 12141 5683
* 57 1
= 12143 1
* 57 6488
= 12145 6488
* 57 6677
= 12147 6677
imp 12146 12148
imp 12144 12149
* 57 1504
= 12151 8
* 57 6684
= 12153 1429
imp 12152 12154
imp 12144 12155
all 12156
= 12143 20
* 57 1518
= 12159 8
* 57 1640
= 12161 372
imp 12160 12162
imp 12158 12163
all 12164
all 12165
= 820 8
* 57 930
= 12168 372
imp 12167 12169
imp 12158 12170
all 12171
all 12172
all 12173
= 821 20
* 57 396
= 12176 372
imp 12167 12177
imp 12175 12178
all 12179
all 12180
all 12181
all 12182
spec 405 57 729
spec 12183 1 12184
spec 12174 5683 12185
spec 12166 1 12186
spec 12157 5683 12187
spec 12150 0 12188
spec 52 57 729
mp 12144 12189 12190
* 57 5549
= 12192 5549
* 57 5558
= 12194 5558
* 57 5561
= 12196 5561
imp 12195 12197
imp 12144 12198
* 57 1503
= 12200 8
* 57 5569
= 12202 1429
imp 12201 12203
imp 12144 12204
all 12205
* 57 1517
= 12207 8
* 57 1685
= 12209 372
imp 12208 12210
imp 12158 12211
all 12212
all 12213
spec 12174 5549 12185
spec 12214 1 12215
spec 12206 5549 12216
spec 12199 8 12217
mp 12144 12218 12190
* 57 5548
= 12220 5548
* 57 5557
= 12222 5557
* 57 5602
= 12224 5602
imp 12223 12225
imp 12144 12226
* 57 1502
= 12228 8
* 57 5610
= 12230 1429
imp 12229 12231
imp 12144 12232
all 12233
* 57 1516
= 12235 8
* 57 1730
= 12237 372
imp 12236 12238
imp 12158 12239
all 12240
all 12241
spec 12174 5548 12185
spec 12242 1 12243
spec 12234 5548 12244
spec 12227 20 12245
mp 12144 12246 12190
* 57 57
= 12248 57
* 57 1771
= 12250 1771
imp 12144 12251
imp 12249 12252
= 12143 8
= 12250 893
imp 12254 12255
imp 12249 12256
all 12257
= 12248 20
= 12250 372
imp 12254 12260
imp 12259 12261
all 12262
all 12263
* 57 1141
= 12265 372
imp 12167 12266
imp 12259 12267
all 12268
all 12269
all 12270
spec 12183 57 12184
spec 12271 1 12272
spec 12264 57 12273
spec 12258 1 12274
spec 12253 113 12275
spec 59 57 729
mp 12249 12276 12277
mp 12144 12278 12190
mp 12221 12247 12279
mp 12193 12219 12280
mp 12142 12191 12281
= 821 61
imp 2082 12283
imp 2376 12284
= 822 65
imp 1219 12286
imp 2313 12287
all 12288
= 819 65
imp 281 12290
imp 2313 12291
all 12292
all 12293
spec 389 57 729
spec 12294 113 12295
spec 12289 57 12296
spec 12285 6668 12297
mp 2376 12298 2387
mp 6784 12299 6848
subst 12139 12140 6668 12282 12300
* 0 128
= 395 12302
spec 72 113 729
spec 12303 57 12304
subst 12138 820 6668 12301 12305
mp 12117 12137 12306
mp 6783 12307 6899
subst 11976 6671 6483 6782 12308
mp 12104 12116 12309
subst 12068 12082 8352 12103 12310
mp 12067 12081 12311
subst 12066 8353 6480 8375 12312
spec 353 11994 729
subst 12063 12064 6480 12313 12314
mp 12041 12062 12315
mp 8323 12316 8681
subst 12040 8291 6480 8322 12317
subst 12040 6480 6467 7270 12318
mp 12037 12038 12319
intro 12320
mp 12003 12035 12321
spec 7698 11948 7731
mp 7686 12323 7740
mp 11984 12324 729
mp 11999 12322 12325
mp 11993 11995 12326
intro 12327
mp 11985 11986 12328
mp 11964 11980 12329
s 11955
+ 12331 0
= 12332 665
imp 12333 95
all 12334
imp 12335 95
imp 12336 95
s 11966
+ 12338 0
= 12339 8
imp 12340 95
all 12341
imp 12342 95
imp 12343 95
imp 12344 11975
spec 343 11948 729
spec 12345 4938 12346
+ 6313 665
s 12348
+ 12349 0
= 12350 12348
imp 12351 95
all 12352
imp 12353 95
+ 114 4938
spec 173 12355 729
+ 665 12331
+ 12357 0
= 12358 12348
imp 12359 95
all 12360
imp 12361 95
= 12350 12357
imp 12363 95
all 12364
imp 12365 95
+ 4600 733
s 12367
+ 12368 0
+ 733 12338
= 12369 12370
imp 12371 95
all 12372
imp 12373 95
+ 12370 0
= 12375 8
imp 12376 95
all 12377
imp 12378 95
= 12369 8
imp 12380 95
all 12381
imp 12382 95
imp 12379 12383
imp 12374 12384
+ 6655 743
s 12386
+ 12387 0
= 12388 20
imp 12389 95
all 12390
imp 12391 95
= 12388 8
imp 12393 95
all 12394
imp 12395 95
imp 109 12396
imp 12392 12397
all 12398
s 11948
+ 4938 12400
s 12355
spec 126 12402 729
spec 12399 12401 12403
spec 12385 12355 12404
+ 12402 1
= 12406 12401
spec 12364 1 729
+ 12349 1
= 12409 0
= 0 12357
= 12357 0
+ 355 6477
+ 837 12413
+ 61 12414
+ 6908 12415
+ 6907 12414
= 12417 6479
+ 838 6491
+ 355 12419
+ 6913 12420
= 12421 6493
+ 61 12420
+ 6917 12423
= 12424 6498
imp 12422 12425
imp 1108 12426
+ 838 832
+ 6922 12428
= 12429 8
+ 61 12428
+ 6926 12431
= 12432 893
imp 12430 12433
imp 1108 12434
all 12435
+ 831 853
+ 6932 12437
= 12438 8
+ 61 12437
+ 6935 12440
= 12441 372
imp 12439 12442
imp 1127 12443
all 12444
all 12445
spec 10243 12414 10244
spec 12446 57 12447
spec 12436 6479 12448
spec 12427 0 12449
mp 1108 12450 1176
+ 5362 12413
= 12452 6478
+ 5372 12419
= 12454 6492
+ 54 12419
+ 6016 12456
= 12457 6544
imp 12455 12458
imp 850 12459
+ 841 832
= 12461 8
+ 54 832
+ 6024 12463
= 12464 893
imp 12462 12465
imp 850 12466
all 12467
+ 859 853
= 12469 8
+ 54 853
+ 6969 12471
= 12472 372
imp 12470 12473
imp 898 12474
all 12475
all 12476
spec 7600 12413 7601
spec 12477 57 12478
spec 12468 6478 12479
spec 12460 8 12480
mp 850 12481 965
+ 5247 6477
= 12483 6477
+ 5257 6491
= 12485 6491
+ 5414 8919
= 12487 6583
imp 12486 12488
imp 850 12489
+ 840 823
= 12491 8
+ 5421 9504
= 12493 893
imp 12492 12494
imp 850 12495
all 12496
+ 858 852
= 12498 8
+ 1112 1111
= 12500 372
imp 12499 12501
imp 898 12502
all 12503
all 12504
spec 7633 6477 7634
spec 12505 57 12506
spec 12497 6477 12507
spec 12490 20 12508
mp 850 12509 965
+ 1179 1178
= 12511 1178
imp 1108 12512
imp 1108 12513
= 12511 893
imp 6621 12515
imp 1108 12516
all 12517
= 12511 372
imp 6621 12519
imp 1127 12520
all 12521
all 12522
spec 4326 57 4327
spec 12523 57 12524
spec 12518 57 12525
spec 12514 113 12526
mp 1108 12527 1176
mp 1108 12528 1176
mp 12484 12510 12529
mp 12453 12482 12530
mp 12418 12451 12531
= 12400 12415
= 12331 0
= 12357 7648
imp 12534 12535
imp 7647 12536
= 12338 0
= 12370 11
imp 12538 12539
imp 7652 12540
all 12541
spec 7663 12400 7664
spec 12542 6908 12543
spec 12537 12415 12544
mp 7027 12545 7261
+ 57 11948
+ 57 11955
= 12548 0
+ 6906 6483
+ 5445 5683
= 12551 12414
+ 6912 6488
= 12553 12420
+ 6916 6495
= 12555 12423
imp 12554 12556
imp 1108 12557
+ 2101 1504
= 12559 8
+ 6925 6505
= 12561 893
imp 12560 12562
imp 1108 12563
all 12564
+ 2112 1518
= 12566 8
+ 2225 6515
= 12568 372
imp 12567 12569
imp 1127 12570
all 12571
all 12572
spec 8148 5683 8149
spec 12573 57 12574
spec 12565 12414 12575
spec 12558 0 12576
mp 1108 12577 1176
+ 5361 5549
= 12579 12413
+ 5371 5558
= 12581 12419
+ 5375 5561
= 12583 12456
imp 12582 12584
imp 1421 12585
= 1680 8
+ 5384 5569
= 12588 1429
imp 12587 12589
imp 1421 12590
all 12591
= 1682 8
+ 2266 1685
= 12594 372
imp 12593 12595
imp 1434 12596
all 12597
all 12598
spec 8174 5549 8175
spec 12599 1 12600
spec 12592 12413 12601
spec 12586 8 12602
mp 1421 12603 1463
= 9082 8919
imp 7484 12605
imp 1421 12606
+ 5420 5610
= 12608 1429
imp 7490 12609
imp 1421 12610
all 12611
= 1731 372
imp 7497 12613
imp 1434 12614
all 12615
all 12616
spec 10591 5548 10592
spec 12617 1 12618
spec 12612 6477 12619
spec 12607 20 12620
mp 1421 12621 1463
mp 7482 12622 7510
mp 12580 12604 12623
mp 12552 12578 12624
= 12548 7031
imp 11976 12626
imp 7030 12627
+ 57 11966
= 12629 11
imp 12108 12630
imp 2313 12631
all 12632
spec 2323 11948 2324
spec 12633 6906 12634
spec 12628 6483 12635
mp 7028 12636 7052
mp 12104 12637 12309
subst 12549 12550 12415 12625 12638
spec 353 11948 729
subst 12534 12547 12415 12639 12640
mp 12533 12546 12641
subst 12412 12416 6480 12532 12642
refl 12401
law 12644
subst 12411 12401 6480 12643 12645
= 12402 6480
= 12349 8325
= 12409 8327
imp 3313 12649
imp 12648 12650
= 12368 8
+ 12368 1
= 12653 11
imp 3313 12654
imp 12652 12655
all 12656
= 12387 8
+ 12387 20
= 12659 11
imp 281 12660
imp 12658 12661
all 12662
all 12663
spec 351 12402 729
spec 12664 1 12665
spec 12657 6480 12666
spec 12651 8290 12667
= 12349 0
+ 57 12355
+ 57 12348
= 12671 0
= 12355 8352
= 12348 0
= 12671 7031
imp 12674 12675
imp 7030 12676
= 12367 0
+ 57 12367
= 12679 11
imp 12678 12680
imp 2313 12681
all 12682
spec 2323 12355 2324
spec 12683 6906 12684
spec 12677 8352 12685
mp 7028 12686 7052
= 12348 6645
imp 6126 12688
imp 6643 12689
= 12367 11
imp 4083 12691
imp 6649 12692
all 12693
spec 6662 4938 6663
spec 12694 6483 12695
spec 12690 6908 12696
mp 6641 12697 6901
mp 7027 12698 7261
subst 12674 10656 8352 10734 12699
mp 12673 12687 12700
subst 12672 8353 6480 8375 12701
spec 353 12355 729
subst 12669 12670 6480 12702 12703
mp 12647 12668 12704
mp 8323 12705 8681
subst 12410 8291 6480 8322 12706
subst 12410 6480 12401 12646 12707
mp 12407 12408 12708
intro 12709
mp 12366 12405 12710
= 12375 10870
imp 12712 95
all 12713
imp 12714 95
imp 12343 12715
imp 10869 12716
spec 10890 12400 10907
spec 12717 4938 12718
mp 10864 12719 10922
mp 12336 12720 729
mp 12362 12711 12721
mp 12354 12356 12722
intro 12723
mp 12337 12347 12724
mp 11959 12330 12725
intro 12726
gen 12727
gen 12728
gen 12729
gen 12730
spec 11953 362 12731
spec 11946 128 12732
spec 11940 20 12733
spec 11935 0 12734
mp 548 12735 729
mp 11930 11931 12736
intro 12737
mp 9935 11927 12738
intro 12739
intro 12740
mp 9939 10947 12741
intro 12742
mp 9942 9944 12743
intro 12744
imp 9835 9827
imp 9853 9845
all 12747
spec 219 547 729
spec 12748 362 12749
spec 12746 0 12750
mp 9826 12751 729
mp 545 12752 729
mp 548 12745 12753
intro 12754
intro 12755
mp 564 9924 12756
intro 12757
mp 555 729 729
intro 12759
intro 12760
mp 9825 729 12761
intro 12762
dne 12763
mp 555 12758 12764
intro 12765
mp 549 729 729
intro 12767
intro 12768
mp 9825 729 12769
intro 12770
dne 12771
mp 549 12766 12772
intro 12773
mp 540 729 729
intro 12775
intro 12776
mp 9888 729 12777
intro 12778
dne 12779
mp 540 12774 12780
intro 12781
mp 534 729 729
intro 12783
intro 12784
mp 9888 729 12785
intro 12786
dne 12787
mp 534 12782 12788
intro 12789
mp 9674 729 729
intro 12791
intro 12792
mp 9676 729 12793
intro 12794
dne 12795
mp 523 12796 729
mp 527 729 729
intro 12798
intro 12799
mp 9672 12797 12800
intro 12801
dne 12802
intro 12803
mp 528 12790 12804
intro 12805
intro 12806
intro 12807
intro 12808
intro 12809
intro 12810
intro 12811
gen 12812
gen 12813
gen 12814
gen 12815
gen 12816
gen 12817
gen 12818
intro 12819
imp 293 183
+ 149 0
= 12822 128
imp 12823 95
imp 457 12824
imp 12825 95
imp 12826 95
all 12827
imp 12828 95
imp 299 12829
imp 12830 95
imp 12821 12831
imp 12832 95
imp 12833 95
all 12834
= 438 237
imp 12836 95
imp 322 12837
imp 12838 95
imp 12839 95
all 12840
imp 12841 95
imp 479 12842
imp 12843 95
imp 475 12844
imp 12845 95
imp 12846 95
all 12847
imp 12848 95
spec 487 20 729
spec 12849 8 12850
= 28 128
imp 12852 95
all 12853
imp 12854 95
+ 8 76
= 12856 113
spec 12853 76 729
+ 20 149
= 12859 0
imp 9956 452
= 221 128
imp 12862 95
all 12863
imp 12864 95
= 148 237
imp 12866 95
imp 273 12867
imp 12868 95
imp 12869 95
all 12870
imp 12871 95
imp 12865 12872
imp 12873 95
imp 12861 12874
imp 12875 95
= 0 128
imp 9956 12877
+ 395 8
= 12879 237
imp 12880 95
all 12881
imp 12882 95
imp 12883 95
imp 457 12884
imp 12885 95
imp 12865 12886
imp 12887 95
imp 12878 12888
imp 12889 95
imp 12890 12823
imp 12876 12891
= 128 1
imp 12893 452
= 221 237
imp 12895 95
all 12896
imp 12897 95
* 237 20
+ 12899 0
= 12900 362
imp 12901 95
imp 727 12902
imp 12903 95
imp 12904 95
all 12905
imp 12906 95
imp 12898 12907
imp 12908 95
imp 12894 12909
imp 12910 95
= 0 237
imp 12893 12912
+ 369 8
= 12914 362
imp 12915 95
all 12916
imp 12917 95
imp 12918 95
imp 273 12919
imp 12920 95
imp 12898 12921
imp 12922 95
imp 12913 12923
imp 12924 95
imp 12925 276
imp 12911 12926
all 12927
= 458 519
imp 12929 95
imp 457 12930
imp 12931 95
imp 12932 95
all 12933
imp 12934 95
imp 299 12935
imp 12936 95
imp 453 12937
imp 12938 95
= 0 362
imp 293 12940
= 323 519
imp 12942 95
all 12943
imp 12944 95
imp 12945 95
imp 322 12946
imp 12947 95
imp 299 12948
imp 12949 95
imp 12941 12950
imp 12951 95
= 438 362
imp 12952 12953
imp 12939 12954
all 12955
all 12956
spec 500 113 729
spec 12957 20 12958
spec 12928 0 12959
spec 12892 8 12960
mp 12833 12961 729
mp 316 12962 729
* 0 20
+ 12964 8
+ 149 20
= 0 12966
= 12966 45
* 0 113
= 304 12969
spec 72 20 729
spec 12970 0 12971
refl 372
law 12973
subst 12968 76 12964 12972 12974
subst 12967 372 12965 12975 12974
+ 8 12964
= 28 45
spec 18 8 729
spec 12978 12964 12979
= 12859 28
refl 12856
law 12982
subst 12981 76 12964 12972 12983
subst 12860 12977 12965 12980 12984
subst 12860 12965 372 12976 12985
subst 12860 372 113 12963 12986
mp 12857 12858 12987
intro 12988
mp 12855 729 12989
intro 12990
gen 12991
mp 12835 12851 12992
intro 12993
dne 12994
intro 12995
gen 12996
gen 12997
gen 12998
mp 518 12820 12999
intro 13000
imp 293 95
imp 9956 293
+ 264 0
= 13004 237
imp 13005 95
imp 273 13006
imp 13007 95
imp 13008 95
all 13009
imp 13010 95
imp 12865 13011
imp 13012 95
imp 13003 13013
imp 13014 95
imp 12890 462
imp 13015 13016
imp 12865 13017
imp 12925 279
imp 12911 13019
imp 12898 13020
all 13021
imp 12953 95
imp 322 13023
imp 13024 95
imp 12952 13025
imp 12939 13026
imp 299 13027
all 13028
all 13029
spec 494 113 729
spec 13030 20 13031
spec 13022 8 13032
spec 13018 0 13033
= 1 20
imp 13035 95
= 5 113
imp 13037 95
all 13038
imp 13039 95
imp 3313 95
imp 13041 225
imp 103 13042
spec 202 1 729
spec 13043 20 13044
spec 103 20 729
mp 13040 13045 13046
subst 183 1 20 729 4657
mp 293 729 13048
intro 13049
mp 13036 13047 13050
mp 299 13034 13051
mp 469 13052 729
mp 334 13053 729
mp 439 729 729
intro 13055
intro 13056
mp 441 13054 13057
intro 13058
dne 13059
mp 439 729 13060
intro 13061
+ 383 8
= 13063 0
mp 318 729 729
intro 13065
intro 13066
mp 333 729 13067
intro 13068
dne 13069
mp 293 13070 729
spec 6 0 729
= 13063 16
= 383 0
= 383 12964
refl 75
law 13076
subst 13075 20 1 729 13077
subst 13074 837 1 2469 13078
refl 438
law 13080
subst 13073 75 1 13079 13081
subst 13064 5 0 13072 13082
subst 13064 0 113 13071 13083
mp 439 729 13084
intro 13085
mp 13002 13062 13086
intro 13087
dne 13088
intro 13089
intro 13090
gen 13091
gen 13092
gen 13093
gen 13094
mp 501 13001 13095
intro 13096
mp 466 729 729
intro 13098
intro 13099
mp 468 729 13100
intro 13101
dne 13102
mp 299 13103 729
= 161 128
imp 13105 95
all 13106
imp 13107 95
= 13063 128
imp 13109 95
imp 13108 13110
imp 13111 95
+ 395 20
= 13113 237
imp 13114 95
all 13115
imp 13116 95
imp 13117 95
imp 13108 13118
imp 13119 95
imp 263 13115
imp 13121 95
+ 391 0
= 13123 362
imp 13124 95
imp 727 13125
imp 13126 95
= 8 20
imp 13128 95
imp 1479 13129
+ 264 8
= 13131 237
imp 13132 95
imp 692 13133
imp 13134 95
= 259 362
imp 13136 95
all 13137
imp 13138 95
+ 391 20
= 13140 362
imp 13141 95
imp 13139 13142
imp 13143 95
* 237 8
+ 13145 0
= 13146 362
imp 13147 95
imp 727 13148
imp 13149 95
imp 4594 282
imp 13151 95
imp 13150 13152
imp 13144 13153
* 362 237
+ 13155 113
= 13156 519
imp 13157 95
imp 8814 13158
imp 13159 95
* 362 8
+ 13161 0
= 13162 519
imp 13163 95
imp 9930 13164
imp 13165 95
imp 1479 95
imp 4599 13167
imp 13168 95
imp 13166 13169
imp 13160 13170
all 13171
* 519 362
+ 13173 20
= 13174 594
imp 13175 95
imp 9684 13176
imp 13177 95
* 519 8
+ 13179 0
= 13180 594
imp 13181 95
imp 8818 13182
imp 13183 95
imp 4344 282
imp 13185 95
imp 13184 13186
imp 13178 13187
all 13188
all 13189
= 259 614
imp 13191 95
all 13192
imp 13193 95
* 594 113
+ 13195 20
= 13196 614
imp 13197 95
imp 13194 13198
imp 13199 95
* 594 8
+ 13201 0
= 13202 614
imp 13203 95
imp 9739 13204
imp 13205 95
imp 13206 284
imp 13200 13207
all 13208
all 13209
all 13210
= 265 637
imp 13212 95
imp 263 13213
imp 13214 95
= 275 637
imp 13216 95
imp 273 13217
imp 13218 95
imp 13219 284
imp 13215 13220
all 13221
all 13222
all 13223
all 13224
spec 291 237 729
spec 13225 128 13226
spec 13211 113 13227
spec 13190 8 13228
spec 13172 0 13229
spec 13154 20 13230
mp 13135 13231 729
mp 13122 13232 729
mp 13128 729 729
intro 13234
intro 13235
mp 13130 13233 13236
intro 13237
dne 13238
subst 13127 8 20 13239 729
intro 13240
mp 263 729 729
mp 13114 13242 729
intro 13243
mp 13122 13241 13244
mp 269 729 13245
intro 13246
gen 13247
mp 13116 729 13248
intro 13249
dne 13250
intro 13251
mp 13117 729 729
intro 13253
intro 13254
mp 13119 729 13255
intro 13256
dne 13257
mp 13117 13252 13258
intro 13259
mp 13108 729 729
intro 13261
intro 13262
mp 13119 729 13263
intro 13264
dne 13265
mp 13108 13260 13266
intro 13267
= 8 128
imp 9956 13269
imp 12865 13120
imp 13271 95
imp 13270 13272
mp 13271 729 729
intro 13274
intro 13275
mp 13273 729 13276
intro 13277
dne 13278
mp 12865 13279 729
mp 13120 13268 13280
intro 13281
mp 459 729 729
intro 13283
intro 13284
mp 461 729 13285
intro 13286
dne 13287
mp 459 13282 13288
intro 13289
mp 457 729 729
intro 13291
intro 13292
mp 461 729 13293
intro 13294
dne 13295
mp 457 13290 13296
intro 13297
mp 462 13298 729
mp 13112 729 13299
intro 13300
gen 13301
mp 464 13104 13302
intro 13303
dne 13304
intro 13305
intro 13306
intro 13307
gen 13308
gen 13309
gen 13310
gen 13311
mp 495 13097 13312
intro 13313
= 438 128
imp 13315 95
imp 322 13316
imp 13317 95
imp 13318 95
all 13319
imp 13320 95
imp 13321 95
all 13322
imp 13323 95
imp 225 13324
spec 450 8 729
spec 13325 0 13326
spec 13043 0 13044
spec 103 0 729
mp 103 13328 13329
subst 183 1 0 729 4657
mp 183 729 13331
intro 13332
mp 13041 13330 13333
mp 225 13327 13334
imp 12835 95
imp 9956 183
imp 279 95
all 13338
imp 13339 95
imp 12865 13340
imp 13341 95
imp 13337 13342
imp 13343 95
imp 13344 95
all 13345
imp 13346 95
spec 13345 8 729
imp 462 13015
imp 279 12911
all 13350
imp 13025 12939
all 13352
all 13353
spec 473 113 729
spec 13354 20 13355
spec 13351 8 13356
spec 13349 0 13357
mp 442 13358 729
mp 469 13348 13359
intro 13360
mp 13347 729 13361
intro 13362
gen 13363
mp 444 729 13364
intro 13365
dne 13366
mp 13336 729 13367
intro 13368
gen 13369
mp 447 13335 13370
intro 13371
dne 13372
mp 486 729 13373
intro 13374
imp 183 4651
* 8 1
+ 13377 0
= 13378 20
imp 13379 95
imp 231 13380
imp 13381 95
imp 13382 95
all 13383
imp 13384 95
imp 225 13385
imp 13386 95
imp 13376 13387
imp 13388 95
spec 484 1 729
intro 4657
mp 13376 729 13391
imp 225 13041
spec 181 1 729
spec 13393 0 13394
mp 225 13395 729
= 0 8
refl 0
law 13398
subst 13397 0 1 729 13399
mp 3313 13396 13400
intro 13401
dne 13402
intro 13403
mp 13386 13392 13404
intro 13405
mp 13389 13390 13406
intro 13407
mp 486 729 13408
intro 13409
mp 184 13375 13410
intro 13411
dne 13412
gen 13413
gen 13414
mp 488 13314 13415
intro 13416
spec 13393 20 13394
= 221 160
imp 13419 95
all 13420
imp 13421 95
imp 178 225
imp 13422 13423
imp 109 225
imp 479 13425
all 13426
spec 126 57 729
spec 13427 185 13428
spec 13424 20 13429
imp 103 418
spec 167 1 729
spec 13431 0 13432
mp 103 13433 13329
mp 418 13430 13434
mp 322 729 729
intro 13436
intro 13437
mp 441 729 13438
intro 13439
dne 13440
mp 322 13435 13441
mp 299 13418 13442
refl 20
law 13444
subst 317 20 1 729 13445
mp 13035 13443 13446
intro 13447
dne 13448
intro 13449
mp 453 729 13450
spec 463 0 729
mp 442 13452 729
intro 13453
intro 13454
mp 466 13451 13455
intro 13456
intro 13457
gen 13458
gen 13459
gen 13460
gen 13461
mp 474 13417 13462
intro 13463
spec 226 0 729
mp 225 13465 729
imp 12829 95
all 13467
imp 13468 95
imp 12842 95
all 13470
imp 13471 95
refl 8
law 13473
subst 502 8 185 729 13474
= 10 160
imp 13476 95
all 13477
imp 13478 95
* 160 0
+ 13480 8
= 13481 128
imp 13482 95
all 13483
imp 13484 95
imp 13485 95
imp 13479 13486
imp 13487 95
imp 13488 95
all 13489
spec 436 0 729
spec 435 20 13491
= 10 235
imp 13493 95
all 13494
imp 13495 95
* 258 8
+ 13497 0
= 13498 237
imp 13499 95
imp 13496 13500
imp 13501 95
imp 13502 95
all 13503
imp 13504 95
imp 13505 95
all 13506
imp 13507 95
= 10 238
imp 13509 95
all 13510
imp 13511 95
+ 243 0
= 13513 362
imp 13514 95
imp 13512 13515
imp 13516 95
imp 13517 95
all 13518
imp 13519 95
imp 13520 95
all 13521
imp 13522 95
spec 13521 0 729
= 161 258
imp 13525 95
all 13526
imp 13527 95
imp 13528 13483
imp 13529 95
spec 13503 8 729
mp 13528 729 729
mp 13482 13532 729
intro 13533
mp 13530 13531 13534
intro 13535
mp 13505 13524 13536
intro 13537
mp 13523 729 13538
intro 13539
gen 13540
mp 13484 729 13541
intro 13542
dne 13543
intro 13544
mp 13485 729 729
intro 13546
intro 13547
mp 13487 729 13548
intro 13549
dne 13550
mp 13485 13545 13551
intro 13552
mp 13479 729 729
intro 13554
intro 13555
mp 13487 729 13556
intro 13557
dne 13558
mp 13479 13553 13559
intro 13560
mp 13488 13561 729
mp 13508 729 13562
intro 13563
gen 13564
mp 13490 13492 13565
intro 13566
dne 13567
subst 13472 185 8 13475 13568
mp 13469 729 13569
intro 13570
gen 13571
mp 188 13466 13572
intro 13573
dne 13574
intro 13575
gen 13576
gen 13577
mp 451 13464 13578
intro 13579
= 425 160
imp 13581 95
all 13582
imp 13583 95
imp 13584 95
imp 423 13585
imp 13586 95
imp 13587 95
all 13588
imp 13589 95
imp 435 13590
all 13591
= 13481 1
imp 13593 95
all 13594
imp 13595 95
imp 13596 95
imp 13479 13597
imp 13598 95
imp 13599 95
all 13600
imp 13601 95
ind 435
+ 64 1
= 13604 1
imp 13605 95
all 13606
imp 13607 95
imp 13608 95
imp 418 13609
imp 13610 95
spec 13600 1 729
spec 418 0 729
mp 418 729 13613
* 185 1
+ 13615 1
= 13616 1
spec 13606 1 729
* 9 1
+ 13619 1
= 13620 0
mul0 185
law 13622
add0 13615
law 13624
subst 13621 13615 1 13623 13625
mp 13617 13618 13626
intro 13627
mp 13608 13614 13628
intro 13629
mp 13611 13612 13630
intro 13631
mp 13602 13603 13632
+ 246 8
= 13634 258
imp 13635 95
all 13636
imp 13637 95
imp 13638 95
imp 13496 13639
imp 13640 95
imp 13641 95
all 13642
imp 13643 95
mp 429 729 729
intro 13645
intro 13646
mp 431 729 13647
intro 13648
dne 13649
* 238 0
+ 13651 8
= 13652 235
imp 13653 95
all 13654
imp 13655 95
imp 13656 95
imp 13512 13657
imp 13658 95
imp 13659 95
all 13660
imp 13661 95
= 9 258
imp 13663 95
s 160
+ 13665 0
= 13666 235
imp 13667 95
all 13668
imp 13669 95
+ 246 160
= 13671 258
imp 13672 95
all 13673
imp 13674 95
imp 13675 95
imp 13670 13676
imp 13677 95
spec 13660 9 729
= 161 235
imp 13680 95
all 13681
imp 13682 95
imp 5351 95
s 258
+ 13685 0
= 13686 8
imp 13687 95
all 13688
imp 13689 95
imp 13684 13690
imp 8825 13691
spec 202 9 729
spec 13692 258 13693
mp 13683 13694 729
mp 13664 13695 729
mp 13670 729 13696
+ 424 9
= 13698 160
spec 13673 0 729
+ 243 160
= 13701 0
s 425
+ 243 20
s 13704
= 13705 185
refl 13703
law 13707
subst 13706 425 20 729 13708
addS 424 8
law 13710
subst 13702 13703 160 13709 13711
mp 13699 13700 13712
intro 13713
mp 13675 13697 13714
intro 13715
mp 13678 13679 13716
intro 13717
mp 13662 729 13718
intro 13719
= 221 235
imp 13721 95
all 13722
imp 13723 95
+ 246 1
= 13725 258
imp 13726 95
all 13727
imp 13728 95
imp 13729 95
imp 13724 13730
imp 13731 95
spec 13660 1 729
spec 418 113 729
mp 13724 729 13734
* 258 185
+ 13736 1
= 13737 160
spec 13727 185 729
* 235 9
+ 13740 1
= 13741 0
+ 424 258
+ 243 235
= 13744 0
+ 70 0
+ 70 160
= 13746 13747
= 0 235
= 0 160
refl 9
law 13751
subst 13750 9 258 729 13752
refl 258
law 13754
subst 13749 258 9 13753 13755
+ 64 9
refl 13757
law 13758
subst 13748 9 258 13756 13759
subst 13745 13698 160 13712 13760
mulS 258 0
law 13762
add0 13736
law 13764
subst 13742 13736 13743 13763 13765
subst 13742 13743 160 13761 13766
mp 13738 13739 13767
intro 13768
mp 13729 13735 13769
intro 13770
mp 13732 13733 13771
intro 13772
mp 13662 729 13773
intro 13774
mp 13664 13720 13775
intro 13776
dne 13777
mp 13662 729 13778
intro 13779
gen 13780
mp 428 13650 13781
intro 13782
dne 13783
intro 13784
mp 423 729 729
intro 13786
intro 13787
mp 431 729 13788
intro 13789
dne 13790
mp 423 13785 13791
mp 13644 729 13792
intro 13793
gen 13794
mp 434 729 13795
intro 13796
dne 13797
intro 13798
gen 13799
mp 13592 13633 13800
gen 13801
mp 437 13580 13802
intro 13803
gen 13434
mp 419 13804 13805
intro 13806
imp 118 95
= 16 20
spec 408 8 729
mp 212 729 729
intro 13811
intro 13812
mp 215 729 13813
intro 13814
dne 13815
= 11 128
imp 13817 95
all 13818
imp 13819 95
imp 10987 13820
spec 198 20 729
spec 13821 8 13822
mp 13808 13823 729
mp 211 13816 13824
spec 18 0 729
spec 17 8 13826
subst 6120 11 20 13825 13827
mp 13809 13810 13828
intro 13829
mp 410 729 13830
intro 13831
mp 213 729 729
intro 13833
intro 13834
mp 215 729 13835
intro 13836
dne 13837
mp 118 13838 729
subst 13397 0 1 13839 13399
subst 13820 1 0 13840 13046
mp 410 729 13841
intro 13842
mp 13808 13832 13843
intro 13844
dne 13845
intro 13846
gen 13847
gen 13848
gen 13849
mp 414 13807 13850
intro 13851
+ 13145 128
* 362 13853
= 13854 0
* 391 0
+ 13856 393
* 13155 8
* 362 128
+ 13858 13859
= 13860 0
+ 76 393
+ 149 13859
= 13863 12822
refl 13862
law 13865
subst 13864 393 8 729 13866
+ 70 13859
= 13860 13868
refl 13857
law 13870
subst 13869 391 20 729 13871
subst 13861 13862 372 13867 13872
* 128 237
* 0 13874
* 113 237
+ 13875 13876
= 0 13860
+ 13875 393
* 237 362
* 8 13880
+ 13881 13859
+ 13881 0
= 13882 13883
* 0 362
= 367 13885
spec 72 237 729
spec 13886 113 13887
refl 13879
law 13889
subst 13884 393 13876 13888 13890
+ 0 13859
= 13860 13892
= 13858 0
* 13874 0
* 13880 8
= 13896 0
* 0 237
* 128 13898
* 8 362
* 237 13900
= 13901 0
* 12302 237
* 8 237
* 13904 0
* 8 369
= 13905 13906
spec 92 0 729
spec 91 128 13908
spec 13907 237 13909
* 395 237
* 13145 362
= 13912 13885
= 369 13898
spec 72 128 729
spec 13914 0 13915
refl 13911
law 13917
subst 13913 395 12302 13916 13918
= 0 13912
* 13145 0
* 237 65
= 13921 13922
* 13161 0
* 362 65
= 13924 13925
all 13926
spec 92 128 729
spec 13927 0 13928
spec 13923 237 13929
subst 13920 13911 13899 13930 13918
subst 13902 13911 13903 13919 13931
subst 13902 13903 13875 13910 13932
* 128 369
* 237 13161
= 13935 369
spec 13886 0 13887
refl 13934
law 13938
subst 13936 369 13898 13937 13939
* 13880 0
* 237 367
= 13941 13942
spec 13927 237 13928
spec 13943 0 13944
subst 13897 13934 13899 13940 13945
subst 13897 13899 13875 13933 13946
= 13858 70
spec 13886 128 13887
refl 13856
law 13950
subst 13948 391 13874 13949 13951
subst 13894 13895 13875 13947 13952
subst 13893 13856 13875 13953 13871
subst 13861 13879 13877 13891 13954
subst 13878 13857 13877 13955 13871
+ 12302 113
* 237 13957
+ 13904 128
* 362 13959
= 13960 0
* 237 12302
+ 13962 393
* 362 13904
+ 13964 13859
= 13965 0
= 13965 13892
= 13964 0
* 0 391
* 8 13155
= 13970 65
refl 13969
law 13972
subst 13971 391 13874 13949 13973
* 13898 128
* 13900 0
* 8 367
= 13976 13977
spec 91 237 13908
spec 13978 128 13979
* 369 128
* 13161 237
= 13982 13898
refl 13981
law 13984
subst 13983 369 13898 13937 13985
= 0 13982
* 13179 0
* 519 65
= 13988 13989
all 13990
spec 92 237 729
spec 13991 0 13992
spec 13926 128 13993
subst 13987 13981 13962 13994 13985
subst 13968 13981 13975 13986 13995
subst 13968 13975 13969 13980 13996
subst 13968 13969 13875 13974 13997
refl 13963
law 13999
subst 13967 13962 13875 13998 14000
subst 13966 13879 13877 13891 14001
+ 13904 0
* 362 14003
+ 13964 367
= 14004 14005
* 519 11
+ 13179 9652
= 14007 14008
all 14009
spec 80 237 729
spec 14010 12302 14011
spec 14006 113 14012
subst 13961 13963 13877 14002 14013
= 13854 367
+ 0 128
= 13853 14016
refl 396
law 14018
subst 14017 395 12302 13916 14019
refl 397
law 14021
subst 14015 396 13957 14020 14022
subst 13855 13958 13877 14014 14023
subst 13855 13877 13857 13956 14024
subst 13855 13857 372 13873 14025
intro 14026
intro 14027
gen 14028
gen 14029
gen 14030
gen 14031
gen 14032
gen 14033
mp 406 13852 14034
intro 14035
= 264 0
* 8 20
* 20 113
= 14039 76
refl 14038
law 14041
subst 14040 20 0 729 14042
= 264 12969
refl 383
law 14045
subst 14044 113 8 729 14046
subst 14037 14038 65 14043 14047
intro 14048
intro 14049
gen 14050
gen 14051
gen 14052
gen 14053
mp 390 14036 14054
intro 14055
+ 13179 237
+ 13161 128
+ 14057 14058
= 14059 0
* 363 0
+ 14061 365
+ 519 362
* 14063 8
+ 237 128
+ 14064 14065
= 14066 0
+ 76 365
+ 149 14065
= 14069 12822
refl 14068
law 14071
subst 14070 365 8 729 14072
+ 70 14065
= 14066 14074
refl 14062
law 14076
subst 14075 363 20 729 14077
subst 14067 14068 372 14073 14078
+ 13885 733
+ 13898 14080
= 0 14066
+ 13898 13885
+ 14083 733
* 8 519
+ 13900 14085
+ 14086 0
+ 14085 0
+ 13900 14088
= 14087 14089
* 20 519
+ 14091 8
+ 14092 0
+ 14091 11
= 14093 14094
all 14095
spec 26 13898 729
spec 14096 13885 14097
spec 14090 733 14098
+ 14083 365
+ 14086 14065
= 14101 14087
+ 0 237
= 613 14103
spec 18 128 729
spec 14104 113 14105
refl 14100
law 14107
subst 14102 365 733 14106 14108
+ 0 14065
= 14066 14110
= 14064 0
* 732 0
* 762 8
= 14114 0
+ 369 367
+ 13161 13179
= 14117 0
+ 13898 367
+ 13900 13179
+ 13900 0
= 14120 14121
* 0 519
= 9652 14123
spec 72 362 729
spec 14124 0 14125
refl 14119
law 14127
subst 14122 367 13885 14126 14128
+ 0 13179
= 14117 14130
refl 14116
law 14132
subst 14131 369 13898 13937 14133
subst 14118 14119 14083 14129 14134
* 762 0
+ 367 9652
= 14136 14137
* 4845 0
+ 9652 65
= 14139 14140
all 14141
spec 86 237 729
spec 14142 362 14143
spec 14138 0 14144
subst 14115 14116 14083 14135 14145
= 14064 70
+ 0 519
= 535 14148
spec 18 362 729
spec 14149 237 14150
refl 14061
law 14152
subst 14147 363 732 14151 14153
subst 14112 14113 14083 14146 14154
subst 14111 14061 14083 14155 14077
subst 14067 14100 14084 14109 14156
subst 14067 14084 14081 14099 14157
subst 14082 14062 14081 14158 14077
+ 13885 128
+ 13898 113
+ 14160 14161
+ 14085 237
+ 13900 128
+ 14163 14164
= 14165 0
+ 13898 733
+ 13885 14167
+ 14085 14121
= 14169 14089
* 20 594
+ 14171 11
+ 14171 0
+ 8 14173
= 14172 14174
all 14175
spec 37 13885 729
spec 14176 13898 14177
spec 14170 733 14178
+ 128 14161
+ 13885 14180
+ 237 14164
+ 14085 14182
= 14183 14088
= 14182 0
+ 13898 365
+ 13900 14065
= 14187 14121
refl 14186
law 14189
subst 14188 365 733 14106 14190
+ 237 14121
+ 13900 613
= 14192 14193
+ 362 11
+ 8 546
= 14195 14196
all 14197
spec 37 128 729
spec 14198 13898 14199
spec 14194 113 14200
subst 14185 14186 14167 14191 14201
refl 14181
law 14203
subst 14184 14180 14167 14202 14204
+ 14163 0
+ 14085 613
= 14206 14207
+ 14171 8
+ 14209 0
= 14210 14172
all 14211
spec 26 13885 729
spec 14212 128 14213
spec 14208 14161 14214
subst 14166 14181 14168 14205 14215
subst 14166 14168 14081 14179 14216
+ 14160 370
+ 14163 14058
= 14219 14206
= 14058 14016
refl 370
law 14222
subst 14221 369 13898 13937 14223
refl 14218
law 14225
subst 14220 370 14161 14224 14226
+ 0 14058
= 14059 14228
= 14057 14103
refl 368
law 14231
subst 14230 367 13885 14126 14232
refl 371
law 14234
subst 14229 368 14160 14233 14235
subst 14060 14218 14162 14227 14236
subst 14060 14162 14081 14217 14237
subst 14060 14081 14062 14159 14238
subst 14060 14062 372 14079 14239
intro 14240
intro 14241
gen 14242
gen 14243
gen 14244
gen 14245
gen 14246
gen 14247
gen 14248
mp 382 14056 14249
intro 14250
+ 838 8
= 0 14252
= 14252 0
= 14252 16
refl 356
law 14256
subst 14255 355 1 2458 14257
subst 14254 5 0 13072 14258
subst 14253 356 0 14259 14257
subst 281 0 356 14260 729
intro 14261
gen 14262
gen 14263
gen 14264
mp 361 14251 14265
intro 14266
+ 0 57
spec 17 57 13826
+ 8 57
= 0 14270
= 14270 0
s 2
= 9433 185
refl 14273
law 14275
subst 14274 2 0 2922 14276
addS 0 1
law 14278
subst 14272 14273 185 14277 14279
refl 14268
law 14281
subst 14271 14268 185 14280 14282
subst 8981 14268 221 14269 14283
gen 14284
mp 354 14267 14285
intro 14286
= 365 0
= 665 28
refl 4938
law 14290
subst 14289 20 0 729 14291
+ 0 113
= 365 14293
refl 345
law 14295
subst 14294 113 8 729 14296
subst 14288 4938 11 14292 14297
intro 14298
intro 14299
gen 14300
gen 14301
gen 14302
gen 14303
mp 352 14287 14304
intro 14305
imp 196 95
spec 233 0 729
spec 232 8 14308
mp 14307 14309 729
mp 178 729 14310
intro 14311
dne 14312
intro 14313
gen 14314
gen 14315
mp 344 14306 14316
intro 14317
imp 6312 307
imp 14319 95
= 113 20
imp 14321 95
imp 105 14322
+ 274 113
= 14324 237
imp 14325 95
imp 681 14326
imp 14327 95
+ 12899 128
= 14329 362
imp 14330 95
imp 587 14331
imp 14332 95
imp 2082 95
imp 40 14334
imp 14335 95
imp 13150 14336
imp 14333 14337
* 362 113
+ 14339 237
= 14340 519
imp 14341 95
imp 593 14342
imp 14343 95
imp 1219 95
imp 280 14345
imp 14346 95
imp 13166 14347
imp 14344 14348
all 14349
* 519 128
+ 14351 20
= 14352 594
imp 14353 95
imp 9684 14354
imp 14355 95
imp 13184 13152
imp 14356 14357
all 14358
all 14359
spec 13211 8 13227
spec 14360 113 14361
spec 14350 0 14362
spec 14338 20 14363
mp 14328 14364 729
mp 13122 14365 729
mp 14321 729 729
intro 14367
intro 14368
mp 14323 14366 14369
intro 14370
dne 14371
intro 14372
mp 13122 14373 13244
mp 14321 729 14374
intro 14375
gen 14376
mp 13116 729 14377
intro 14378
dne 14379
intro 14380
mp 13117 14381 13258
intro 14382
mp 13108 14383 13266
intro 14384
= 1 113
imp 14386 95
= 5 128
imp 14388 95
all 14389
imp 14390 95
spec 13043 113 13044
spec 103 113 729
mp 14391 14392 14393
subst 183 1 113 729 4657
mp 9956 729 14395
intro 14396
mp 14387 14394 14397
mp 12865 13279 14398
mp 13120 14385 14399
intro 14400
mp 6312 729 729
mp 306 14402 729
intro 14403
mp 14320 14401 14404
mp 40 729 14405
intro 14406
gen 14407
mp 308 729 14408
intro 14409
dne 14410
intro 14411
mp 309 729 729
intro 14413
intro 14414
mp 311 729 14415
intro 14416
dne 14417
mp 309 14412 14418
intro 14419
mp 303 729 729
intro 14421
intro 14422
mp 311 729 14423
intro 14424
dne 14425
mp 303 14420 14426
intro 14427
mp 313 729 729
intro 14429
intro 14430
mp 315 729 14431
intro 14432
dne 14433
mp 299 14434 13051
mp 312 14428 14435
mp 105 729 14436
intro 14437
subst 13397 0 113 13071 13399
mp 295 729 729
intro 14440
intro 14441
mp 315 729 14442
intro 14443
dne 14444
mp 293 14445 729
subst 281 113 0 14439 14446
mp 105 729 14447
intro 14448
mp 13002 14438 14449
intro 14450
dne 14451
intro 14452
intro 14453
gen 14454
gen 14455
gen 14456
gen 14457
mp 340 14318 14458
intro 14459
= 237 185
imp 14461 95
all 14462
spec 226 128 729
= 221 258
imp 14465 95
all 14466
imp 14467 95
= 236 8
imp 14469 95
all 14470
imp 14471 95
imp 14472 225
imp 13724 14473
spec 13427 160 13428
spec 14474 128 14475
spec 13431 20 13432
mp 13040 14477 13046
mp 14468 14476 14478
intro 13242
intro 14480
mp 268 729 14481
intro 14482
dne 14483
mp 263 14479 14484
mp 12898 14464 14485
= 128 20
imp 280 95
imp 14487 14488
imp 14489 95
= 236 9
imp 14491 95
all 14492
imp 14493 95
* 185 128
+ 14495 113
= 14496 362
imp 14497 95
imp 14494 14498
imp 14499 95
* 185 20
+ 14501 8
= 14502 362
imp 14503 95
imp 165 14504
imp 14505 95
= 114 237
imp 14507 95
all 14508
imp 14509 95
= 11 362
imp 14511 95
all 14512
imp 14513 95
imp 14514 1219
imp 722 14515
spec 206 128 729
spec 14516 20 14517
= 259 160
imp 14519 95
all 14520
imp 14521 95
* 9 113
+ 14523 20
= 14524 519
+ 64 128
= 14526 519
imp 14527 13820
imp 14525 14528
imp 14522 14529
= 236 258
imp 14531 95
all 14532
imp 14533 95
* 160 8
+ 14535 113
= 14536 594
+ 13480 237
= 14538 594
imp 14539 196
imp 14537 14540
imp 14534 14541
all 14542
= 583 235
imp 14544 95
all 14545
imp 14546 95
+ 13497 128
= 14548 614
+ 424 20
= 14550 614
imp 14551 196
imp 14549 14552
imp 14547 14553
all 14554
all 14555
= 244 637
= 247 637
imp 14558 196
imp 14557 14559
imp 242 14560
all 14561
all 14562
all 14563
= 244 659
= 247 659
imp 14566 196
imp 14565 14567
imp 242 14568
all 14569
all 14570
all 14571
all 14572
spec 256 362 729
spec 14573 0 14574
spec 14564 8 14575
spec 14556 113 14576
spec 14543 20 14577
spec 14530 128 14578
mp 165 14579 729
mp 14503 14580 729
mp 14497 14581 729
mp 8766 14518 14582
= 583 160
imp 14584 95
all 14585
imp 14586 95
* 9 237
+ 14588 128
= 14589 519
+ 64 20
= 14591 519
imp 14592 14514
imp 14590 14593
imp 14587 14594
= 589 258
imp 14596 95
all 14597
imp 14598 95
+ 14535 237
= 14600 594
+ 13480 113
= 14602 594
imp 14603 196
imp 14601 14604
imp 14599 14605
all 14606
= 608 235
imp 14608 95
all 14609
imp 14610 95
+ 13497 362
= 14612 614
imp 14613 14552
imp 14611 14614
all 14615
all 14616
spec 14564 113 14575
spec 14617 8 14618
spec 14607 128 14619
spec 14595 20 14620
mp 14494 14621 729
mp 14497 14622 729
mp 14503 14623 729
mp 14510 14583 14624
mp 14487 729 14625
+ 14495 8
= 14496 14627
= 14016 45
imp 14629 14487
= 14103 16
imp 14631 4599
all 14632
spec 49 113 729
spec 14633 8 14634
spec 14630 14495 14635
= 14589 0
= 14524 14591
refl 128
law 14639
subst 12912 128 20 14625 14640
refl 14502
law 14642
subst 14638 20 128 14641 14643
= 0 14524
subst 14645 14502 362 729 14643
subst 4345 14502 14627 14644 14646
subst 14637 362 14627 14647 729
mp 14628 14636 14648
mp 280 14626 14649
intro 14650
intro 14651
mp 14503 729 729
intro 14653
intro 14654
mp 14505 729 14655
intro 14656
dne 14657
mp 14503 14652 14658
intro 14659
mp 165 729 729
intro 14661
intro 14662
mp 14505 729 14663
intro 14664
dne 14665
mp 165 14660 14666
intro 14667
+ 12969 20
= 14669 519
imp 14670 95
imp 8825 14671
imp 14672 95
subst 14673 237 185 729 729
mp 14506 14668 14674
intro 14675
mp 14497 729 729
intro 14677
intro 14678
mp 14499 729 14679
intro 14680
dne 14681
mp 14497 14676 14682
intro 14683
mp 14494 729 729
intro 14685
intro 14686
mp 14499 729 14687
intro 14688
dne 14689
mp 14494 14684 14690
intro 14691
= 583 8
imp 14693 95
all 14694
imp 14695 95
+ 13898 128
= 14697 519
imp 14698 95
imp 14696 14699
imp 14700 95
subst 14701 237 185 729 729
mp 14500 14692 14702
mp 14490 729 14703
intro 14704
gen 14705
mp 14463 14486 14706
intro 14707
dne 14708
intro 14709
intro 14710
gen 14711
gen 14712
gen 14713
gen 14714
gen 14715
gen 14716
mp 292 14460 14717
intro 14718
* 238 20
+ 14720 128
s 14721
+ 14722 0
= 14723 14721
imp 14724 95
all 14725
imp 14726 95
spec 173 244 729
* 238 8
+ 14729 113
+ 14730 0
= 14731 14721
imp 14732 95
all 14733
imp 14734 95
= 14723 14730
imp 14736 95
all 14737
imp 14738 95
* 588 113
+ 14740 237
s 14741
+ 14742 0
* 588 20
+ 14744 128
= 14743 14745
imp 14746 95
all 14747
imp 14748 95
+ 14745 0
= 14750 8
imp 14751 95
all 14752
imp 14753 95
= 14743 8
imp 14755 95
all 14756
imp 14757 95
imp 14754 14758
imp 14749 14759
* 607 128
+ 14761 362
s 14762
+ 14763 0
= 14764 20
imp 14765 95
all 14766
imp 14767 95
= 14764 8
imp 14769 95
all 14770
imp 14771 95
imp 109 14772
imp 14768 14773
all 14774
s 244
spec 126 14776 729
spec 14775 247 14777
spec 14760 244 14778
+ 14720 238
+ 14780 0
= 14781 14730
imp 14782 95
all 14783
imp 14784 95
= 14723 14780
imp 14786 95
all 14787
imp 14788 95
+ 14740 588
= 14743 14790
imp 14791 95
all 14792
imp 14793 95
+ 14790 0
= 14795 8
imp 14796 95
all 14797
imp 14798 95
imp 14799 14758
imp 14794 14800
spec 14775 13744 14777
spec 14801 247 14802
+ 14720 235
+ 14804 0
= 14805 14780
imp 14806 95
all 14807
imp 14808 95
= 14723 14804
imp 14810 95
all 14811
imp 14812 95
+ 14740 238
= 14743 14814
imp 14815 95
all 14816
imp 14817 95
+ 14814 0
= 14819 8
imp 14820 95
all 14821
imp 14822 95
imp 14823 14758
imp 14818 14824
+ 243 258
spec 14775 14826 14777
spec 14825 13744 14827
= 14776 14826
= 14722 0
imp 14830 14758
spec 111 14776 729
spec 14831 14826 14832
= 0 14804
addS 243 113
law 14835
refl 14826
law 14837
subst 14834 14826 14776 14836 14838
mp 14829 14833 14839
mp 14813 14828 14840
+ 14720 0
= 14842 14720
imp 14843 95
all 14844
imp 14845 95
+ 14740 0
= 14847 14740
imp 14848 95
all 14849
imp 14850 95
+ 14740 8
= 14819 14852
imp 14853 95
all 14854
imp 14855 95
imp 14696 14856
imp 14851 14857
+ 14761 0
= 14859 14761
imp 14860 95
all 14861
imp 14862 95
+ 14761 20
+ 14864 0
+ 14761 8
= 14865 14866
imp 14867 95
all 14868
imp 14869 95
imp 109 14870
imp 14863 14871
all 14872
* 631 237
+ 14874 0
= 14875 113
imp 14876 95
all 14877
imp 14878 95
+ 14874 20
+ 14880 0
= 14881 136
imp 14882 95
all 14883
imp 14884 95
imp 109 14885
imp 14879 14886
all 14887
all 14888
spec 145 243 729
spec 14889 243 14890
spec 14873 258 14891
spec 14858 235 14892
spec 98 243 729
mp 14846 14893 14894
mp 242 14895 729
mp 14809 14841 14896
mp 14789 14803 14897
+ 14729 0
= 14899 14730
imp 14900 95
all 14901
imp 14902 95
= 14781 14729
imp 14904 95
all 14905
imp 14906 95
= 14795 14744
imp 14908 95
all 14909
imp 14910 95
+ 14744 0
= 14912 8
imp 14913 95
all 14914
imp 14915 95
imp 14916 14799
imp 14911 14917
+ 14761 607
+ 14919 0
= 14920 20
imp 14921 95
all 14922
imp 14923 95
= 14920 8
imp 14925 95
all 14926
imp 14927 95
imp 109 14928
imp 14924 14929
all 14930
spec 126 13744 729
spec 14931 246 14932
spec 14918 247 14933
* 238 160
+ 14935 0
= 14936 14729
imp 14937 95
all 14938
imp 14939 95
= 14781 14935
imp 14941 95
all 14942
imp 14943 95
* 588 258
= 14795 14945
imp 14946 95
all 14947
imp 14948 95
+ 14945 0
= 14950 8
imp 14951 95
all 14952
imp 14953 95
imp 14954 14799
imp 14949 14955
spec 14931 13740 14932
spec 14956 246 14957
= 13744 13740
= 14780 0
imp 14960 14799
spec 111 13744 729
spec 14961 13740 14962
= 0 14935
mulS 235 8
law 14965
refl 13740
law 14967
subst 14964 13740 13744 14966 14968
mp 14959 14963 14969
mp 14944 14958 14970
= 583 238
imp 14972 95
all 14973
imp 14974 95
= 589 588
imp 14976 95
all 14977
imp 14978 95
* 588 8
= 14950 14980
imp 14981 95
all 14982
imp 14983 95
imp 8825 14984
imp 14979 14985
= 608 607
imp 14987 95
all 14988
imp 14989 95
* 607 20
+ 14991 0
* 607 8
= 14992 14993
imp 14994 95
all 14995
imp 14996 95
imp 109 14997
imp 14990 14998
all 14999
= 632 113
imp 15001 95
all 15002
imp 15003 95
* 631 20
+ 15005 0
= 15006 149
imp 15007 95
all 15008
imp 15009 95
imp 109 15010
imp 15004 15011
all 15012
all 15013
spec 158 235 729
spec 15014 235 15015
spec 15000 9 15016
spec 14986 0 15017
spec 98 235 729
mp 14975 15018 15019
mp 178 15020 729
mp 14940 14971 15021
mp 14907 14934 15022
= 247 247
spec 14901 20 729
refl 247
law 15026
mp 15024 15025 15027
intro 15028
mp 14903 15023 15029
mp 14785 14898 15030
mp 14739 14779 15031
= 247 244
= 14730 0
imp 15034 14754
spec 111 247 729
spec 15035 244 15036
= 0 14721
refl 244
law 15039
subst 15038 244 237 729 15040
subst 15034 237 244 15041 729
mp 15033 15037 15042
mp 14735 15032 15043
mp 14727 14728 15044
intro 15045
mp 178 15046 14310
intro 15047
dne 15048
intro 15049
intro 15050
intro 15051
gen 15052
gen 15053
gen 15054
gen 15055
gen 15056
gen 15057
mp 257 14719 15058
intro 15059
imp 13397 95
spec 202 0 729
spec 201 8 15062
imp 9380 410
spec 198 8 729
spec 15064 0 15065
mp 192 15066 729
mp 196 15063 15067
subst 13397 0 8 729 13399
mp 105 4882 15069
mp 109 729 15070
intro 15071
mp 15061 15068 15072
intro 15073
gen 15074
gen 15075
mp 234 15060 15076
intro 15077
spec 190 0 729
mp 184 15079 13402
intro 15080
gen 15081
mp 227 15078 15082
intro 15083
mp 211 13816 729
intro 15085
intro 15086
gen 15087
gen 15088
gen 15089
mp 220 15084 15090
intro 15091
= 161 20
imp 15093 95
all 15094
imp 15095 95
spec 173 8 729
= 259 20
imp 15098 95
all 15099
imp 15100 95
imp 109 8825
imp 15101 15102
= 236 20
imp 15104 95
all 15105
imp 15106 95
imp 109 14472
imp 15107 15108
all 15109
spec 126 9 729
spec 15110 0 15111
spec 15103 8 15112
imp 282 8825
imp 122 15114
spec 202 8 729
spec 15115 0 15116
mp 109 15117 729
mp 179 15118 729
mp 178 15113 15119
mp 196 15120 729
mp 15096 15097 15121
intro 15122
dne 15123
intro 15124
intro 15125
gen 15126
gen 15127
mp 207 15092 15128
intro 15129
mp 184 15079 729
spec 9338 0 729
+ 235 8
= 15133 0
= 0 134
refl 136
law 15136
subst 15135 136 20 729 15137
subst 317 20 136 15138 13445
= 15133 129
+ 57 14293
+ 113 185
+ 128 9
= 0 15143
= 15143 0
+ 113 221
+ 128 5352
= 15147 0
+ 57 114
+ 57 6313
= 15150 221
= 129 14016
spec 18 113 729
spec 15152 0 15153
refl 15149
law 15155
subst 15151 114 14293 15154 15156
+ 128 221
+ 57 129
= 15158 15159
+ 237 11
+ 8 613
= 15161 15162
all 15163
spec 37 113 729
spec 15164 57 15165
spec 15160 0 15166
subst 15148 15149 15141 15157 15167
= 15143 129
refl 15142
law 15170
subst 15169 185 221 14284 15171
subst 15145 15146 15141 15168 15172
subst 15144 15142 15141 15173 15171
+ 1194 0
+ 2099 8
= 15176 0
+ 2099 0
= 15178 15159
+ 5352 0
= 15180 9228
all 15181
spec 26 57 729
spec 15182 113 15183
spec 15179 0 15184
subst 15177 15149 15141 15157 15185
= 15133 16
+ 113 57
spec 15152 57 15153
+ 128 57
= 0 15190
= 15190 0
= 9419 185
refl 9401
law 15194
subst 15193 2412 113 2414 15195
addS 113 1
law 15197
subst 15192 9401 258 15196 15198
refl 15188
law 15200
subst 15191 15188 258 15199 15201
subst 2098 15188 1194 15189 15202
refl 259
law 15204
subst 15187 258 1194 15203 15205
subst 15134 15175 15141 15186 15206
subst 15134 15141 15142 15174 15207
subst 15140 185 8 13475 15208
subst 15134 136 20 15139 15209
mp 15098 15132 15210
intro 15211
mp 9340 729 15212
intro 15213
gen 15214
mp 188 15131 15215
intro 15216
dne 15217
mp 15101 729 15218
intro 15219
= 113 114
= 0 2412
refl 2505
law 15223
subst 15222 2505 20 2507 15224
subst 15221 1 0 13400 15225
subst 1479 28 8 729 15226
mp 40 729 15227
intro 15228
dne 15229
mp 15101 729 15230
intro 15231
mp 184 15220 15232
intro 15233
dne 15234
mp 15101 729 15235
intro 15236
gen 15237
mp 108 729 15238
intro 15239
dne 15240
intro 15241
intro 15242
gen 15243
gen 15244
mp 203 15130 15245
intro 15246
= 11 160
imp 15248 95
all 15249
imp 15250 95
imp 341 15251
all 15252
imp 198 15253
all 15254
imp 103 95
= 11 1
imp 15257 95
all 15258
imp 15259 95
imp 15256 15260
all 15261
ind 198
mp 103 729 13329
intro 15264
dne 15265
intro 15266
gen 15267
mp 15262 15263 15268
= 28 258
imp 15270 95
all 15271
imp 15272 95
= 11 235
imp 15274 95
all 15275
imp 15276 95
spec 167 0 729
spec 166 20 15278
spec 13821 0 729
imp 4837 14494
spec 167 20 729
spec 15281 0 15282
mp 122 15283 729
subst 14472 185 8 13475 15284
mp 15101 729 15285
intro 15286
mp 9380 15280 15287
mp 410 15279 15288
subst 15277 185 8 13475 15289
mp 15273 729 15290
intro 15291
gen 15292
mp 188 15131 15293
intro 15294
dne 15295
mp 15251 729 15296
intro 15297
= 11 258
imp 15299 95
all 15300
imp 15301 95
spec 103 9 729
subst 15302 1 0 13400 15303
mp 15251 729 15304
intro 15305
mp 184 15298 15306
intro 15307
dne 15308
intro 15309
gen 15310
intro 15311
gen 15312
mp 15255 15269 15313
mp 199 15247 15314
intro 15315
= 185 1
imp 15317 95
= 9 185
imp 15319 95
all 15320
imp 15321 95
imp 15318 15322
imp 190 15323
all 15324
imp 4651 95
= 1 185
imp 15327 95
all 15328
imp 15329 95
imp 15326 15330
ind 190
mp 4651 729 4657
intro 15333
dne 15334
intro 15335
mp 15331 15332 15336
= 185 185
spec 15320 0 729
refl 185
law 15340
mp 15338 15339 15341
intro 15342
intro 15343
intro 15344
gen 15345
mp 15325 15337 15346
mp 191 15316 15347
intro 15348
mp 178 15113 729
spec 111 0 729
spec 110 8 15351
subst 502 8 0 729 13474
mp 13397 15352 15353
mp 196 15350 15354
mp 15096 15097 15355
intro 15356
intro 15357
gen 15358
gen 15359
mp 182 15349 15360
intro 15361
nz 0
law 15363
+ 8 185
= 15365 2979
+ 0 9
= 15367 2
= 9 1
imp 15368 15369
+ 0 160
= 15371 16
imp 15372 8970
all 15373
spec 49 185 729
spec 15374 1 15375
spec 15370 8 15376
+ 20 9
= 15378 0
= 0 2505
refl 2979
law 15381
subst 15380 2979 8 2981 15382
subst 5239 8 2979 15383 729
+ 57 16
= 0 4988
+ 2318 8
= 15387 0
= 9229 221
spec 12978 0 12979
refl 9228
law 15391
subst 15389 11 16 15390 15392
+ 2318 0
+ 57 28
= 15394 15395
spec 15182 8 15183
spec 15396 0 15397
subst 15388 9228 15385 15393 15398
= 4988 16
spec 12978 57 12979
+ 20 57
= 0 15402
= 15402 0
= 9384 185
refl 9433
law 15406
subst 15405 2979 8 2981 15407
addS 8 1
law 15409
subst 15404 9433 9 15408 15410
refl 14270
law 15412
subst 15403 14270 9 15411 15413
subst 5351 14270 5352 15401 15414
refl 10
law 15416
subst 15400 9 5352 15415 15417
subst 5239 15180 15385 15399 15418
subst 15386 10 15385 15419 15417
+ 8 221
+ 20 5352
= 15422 0
+ 20 221
= 15424 15395
+ 113 11
+ 8 114
= 15426 15427
all 15428
spec 37 8 729
spec 15429 57 15430
spec 15425 0 15431
subst 15423 9228 15385 15393 15432
= 15378 28
refl 15365
law 15435
subst 15434 185 221 14284 15436
subst 15379 15421 15385 15433 15437
subst 15379 15385 10 15420 15438
subst 15379 10 2979 15384 15439
mp 15366 15377 15440
mp 15317 15364 15441
mp 95 729 15442
intro 15443
gen 15444
mp 171 729 15445
intro 15446
dne 15447
intro 15448
gen 15449
mp 174 15362 15450
intro 15451
spec 14520 0 729
+ 258 8
= 15454 185
= 0 136
refl 28
law 15457
subst 15456 28 8 729 15458
subst 502 8 28 15459 13474
= 15454 0
s 28
s 136
= 0 15463
= 15463 0
+ 45 57
+ 7785 57
= 15467 0
+ 0 2318
= 15421 9228
spec 37 0 729
spec 36 57 15471
spec 15470 20 15472
+ 0 15402
+ 8 15188
= 15475 11
= 114 14293
spec 18 20 729
spec 15477 57 15478
refl 15474
law 15480
subst 15476 15402 2318 15479 15481
+ 7785 0
= 15483 15427
spec 26 0 729
spec 25 20 15485
spec 15484 57 15486
subst 15468 15474 15469 15482 15487
subst 15468 15469 8111 15473 15488
= 0 15467
+ 45 1
s 15491
+ 7785 1
s 15493
= 15494 185
add0 45
law 15496
refl 15492
law 15498
subst 15495 15491 45 15497 15499
addS 45 1
law 15501
subst 15468 15492 7879 15500 15502
refl 15466
law 15504
subst 15490 15466 7879 15503 15505
= 15463 185
spec 15477 0 15478
refl 15462
law 15509
subst 15507 28 45 15508 15510
subst 15465 7879 15466 15506 15511
subst 15465 15466 8111 15489 15512
subst 15464 15462 8111 15513 15510
+ 1194 8
= 15515 0
+ 57 136
= 15517 221
refl 15395
law 15519
subst 15518 28 45 15508 15520
= 15175 15149
spec 15182 20 15183
spec 15522 0 15523
subst 15516 15395 8111 15521 15524
= 15454 16
= 0 15188
= 15188 0
= 9401 185
refl 9384
law 15530
subst 15529 2505 20 2507 15531
addS 20 1
law 15533
subst 15528 9384 160 15532 15534
refl 15402
law 15536
subst 15527 15402 160 15535 15537
subst 8971 15402 2318 15479 15538
refl 161
law 15540
subst 15526 160 2318 15539 15541
subst 15461 15394 8111 15525 15542
subst 15461 8111 15462 15514 15543
subst 15455 28 8 15460 15544
mp 162 15453 15545
intro 15546
mp 14522 729 15547
intro 15548
gen 15549
mp 108 729 15550
intro 15551
dne 15552
intro 15553
gen 15554
gen 15555
mp 168 15452 15556
intro 15557
+ 393 0
= 15559 147
imp 15560 95
all 15561
imp 15562 95
+ 13859 0
= 15564 393
imp 15565 95
all 15566
imp 15567 95
* 8 113
+ 15569 395
+ 393 15570
= 15571 147
spec 15566 15570 729
* 20 128
+ 15574 70
+ 13859 15575
= 15576 12969
= 0 6791
refl 6321
law 15579
subst 15578 6321 128 729 15580
subst 12912 128 6321 15581 14640
* 6791 8
+ 15574 15583
+ 13859 15584
* 6791 0
= 15585 15586
subst 10918 114 20 729 10920
subst 317 20 114 15588 13445
= 15585 0
+ 15569 13876
+ 13898 15591
+ 70 15592
* 6321 114
* 6791 6313
= 0 15595
= 15595 0
+ 8 237
* 15598 14293
+ 20 362
+ 8 128
* 15600 15601
= 15602 0
+ 70 15569
+ 13898 13876
+ 15604 15605
+ 14038 15574
* 128 362
+ 13900 15608
+ 15607 15609
= 15610 0
+ 15569 15605
+ 70 15612
+ 15574 15609
+ 14038 15614
+ 14038 0
= 15615 15616
+ 15574 14121
+ 15574 0
+ 13900 15619
= 15618 15620
+ 13876 11
+ 13876 0
+ 8 15623
= 15622 15624
all 15625
spec 37 15569 729
spec 15626 13898 15627
spec 15621 13876 15628
refl 15613
law 15630
subst 15617 15612 15592 15629 15631
+ 15607 0
+ 14038 15619
= 15633 15634
+ 14039 8
+ 15636 0
+ 14039 11
= 15637 15638
all 15639
spec 26 70 729
spec 15640 15569 15641
spec 15635 15605 15642
subst 15611 15613 15593 15632 15643
* 8 14293
* 237 14293
+ 15645 15646
* 20 15601
* 362 15601
+ 15648 15649
= 15650 0
+ 15604 15646
+ 15607 15649
= 15653 15633
= 15649 0
+ 369 393
+ 13161 13859
= 15657 0
+ 13898 393
+ 13900 13859
= 15660 14121
refl 15659
law 15662
subst 15661 393 13876 13888 15663
= 15657 13892
refl 15656
law 15666
subst 15665 369 13898 13937 15667
subst 15658 15659 15605 15664 15668
* 362 11
+ 13161 367
= 15670 15671
spec 14010 0 14011
spec 15672 113 15673
subst 15655 15656 15605 15669 15674
refl 15652
law 15676
subst 15654 15646 15605 15675 15677
+ 0 15649
= 15650 15679
= 15648 0
+ 65 15569
+ 75 15574
+ 0 15574
= 15683 15684
= 76 12964
spec 72 8 729
spec 15686 0 15687
refl 15682
law 15689
subst 15685 65 70 15688 15690
* 113 11
+ 149 304
= 15692 15693
all 15694
spec 80 8 729
spec 15695 0 15696
spec 78 113 15697
subst 15681 15682 15604 15691 15698
refl 15647
law 15700
subst 15680 15645 15604 15699 15701
subst 15651 15652 15606 15678 15702
* 15600 0
+ 76 367
= 15704 15705
* 136 0
+ 304 65
= 15707 15708
all 15709
spec 86 8 729
spec 15710 237 15711
spec 15706 14293 15712
subst 15603 15647 15606 15703 15713
subst 15603 15606 15593 15644 15714
* 15598 114
* 15600 6313
= 15717 15704
refl 15716
law 15719
subst 15718 114 14293 15154 15720
* 0 6313
= 15595 15722
+ 0 362
= 546 15724
spec 18 237 729
spec 15725 8 15726
refl 15594
law 15728
subst 15723 6321 15598 15727 15729
subst 15597 15716 15599 15721 15730
subst 15597 15599 15593 15715 15731
subst 15596 15594 15593 15732 15729
+ 13898 15569
+ 70 15734
+ 13876 15735
+ 13900 15574
+ 14038 15737
+ 15608 15738
= 15739 0
+ 13876 15734
+ 70 15741
+ 15608 15737
+ 14038 15743
= 15744 15616
= 15743 0
+ 13876 15569
+ 13898 15747
+ 15608 15574
+ 13900 15749
= 15750 14121
+ 15608 0
+ 0 15608
= 15752 15753
spec 18 13876 729
spec 15754 15569 15755
refl 15748
law 15757
subst 15751 15747 15591 15756 15758
+ 15608 14121
+ 13900 15752
= 15760 15761
* 237 519
+ 15763 11
+ 15763 0
+ 8 15765
= 15764 15766
all 15767
spec 37 13876 729
spec 15768 13898 15769
spec 15762 15569 15770
subst 15746 15748 15592 15759 15771
refl 15742
law 15773
subst 15745 15741 15592 15772 15774
+ 15608 15616
+ 14038 15752
= 15776 15777
spec 15768 70 15769
spec 15778 15734 15779
subst 15740 15742 15593 15775 15780
* 6321 0
+ 15569 15782
+ 13876 15783
+ 15608 15584
= 15785 15752
= 15584 0
+ 70 13898
+ 15569 15788
+ 14038 13900
+ 15574 15790
= 15791 0
+ 15569 13898
+ 70 15793
+ 15574 13900
+ 14038 15795
= 15796 15616
= 15619 15684
spec 18 15569 729
spec 15798 13898 15799
refl 15794
law 15801
subst 15797 15793 15734 15800 15802
+ 15574 15616
= 15804 15634
spec 15626 70 15627
spec 15805 13898 15806
subst 15792 15794 15735 15803 15807
= 15584 15619
= 15583 0
* 15598 0
* 15600 8
= 15812 0
+ 65 369
+ 75 13161
= 15815 0
+ 70 369
+ 14038 13161
= 15818 15616
refl 15817
law 15820
subst 15819 369 13898 13937 15821
+ 0 13161
= 15815 15823
refl 15814
law 15825
subst 15824 65 70 15688 15826
subst 15816 15817 15788 15822 15827
spec 15706 0 15712
subst 15813 15814 15788 15828 15829
= 15583 70
refl 15782
law 15832
subst 15831 6321 15598 15727 15833
subst 15810 15811 15788 15830 15834
refl 15783
law 15836
subst 15809 15782 15788 15835 15837
subst 15787 15789 15735 15808 15838
refl 15784
law 15840
subst 15786 15783 15735 15839 15841
+ 0 15584
= 15585 15843
+ 393 15783
refl 15845
law 15846
subst 15844 393 13876 13888 15847
subst 15590 15784 15736 15842 15848
subst 15590 15736 15593 15781 15849
subst 15590 15593 15594 15733 15850
subst 15587 114 20 15589 15851
subst 15577 6321 128 15582 15852
mp 15572 15573 15853
intro 15854
mp 15568 729 15855
intro 15856
gen 15857
mp 117 729 15858
intro 15859
dne 15860
mp 15563 729 15861
intro 15862
gen 15863
mp 132 729 15864
intro 15865
dne 15866
intro 15867
intro 15868
gen 15869
gen 15870
gen 15871
gen 15872
mp 159 15558 15873
intro 15874
+ 237 113
+ 15876 0
= 15877 134
imp 15878 95
all 15879
imp 15880 95
+ 362 128
+ 15882 0
= 15883 15876
imp 15884 95
all 15885
imp 15886 95
+ 15876 11
= 15888 134
spec 15885 11 729
+ 15882 21
= 15891 14293
+ 6791 0
= 15891 15893
= 15891 0
+ 8 541
+ 0 15896
+ 6321 114
+ 6791 6313
= 0 15899
= 15899 0
+ 15598 14293
+ 15600 15601
= 15903 0
+ 8 9805
spec 15429 0 15430
spec 35 541 15906
+ 237 14293
+ 8 15908
+ 362 15601
+ 20 15910
= 15911 28
= 15910 0
+ 0 15876
+ 8 15882
= 15915 11
spec 15725 113 15726
refl 15914
law 15918
subst 15916 15876 541 15917 15919
+ 519 11
+ 8 535
= 15921 15922
all 15923
spec 37 237 729
spec 15924 0 15925
spec 14197 113 15926
subst 15913 15914 9805 15920 15927
refl 15909
law 15929
subst 15912 15908 9805 15928 15930
+ 15600 0
+ 20 546
= 15932 15933
+ 136 0
= 15935 15426
all 15936
spec 26 8 729
spec 15937 237 15938
spec 15934 14293 15939
subst 15904 15909 15905 15931 15940
subst 15904 15905 15897 15907 15941
+ 15598 114
+ 15600 6313
= 15944 15932
refl 15943
law 15946
subst 15945 114 14293 15154 15947
+ 0 6313
= 15899 15949
refl 15898
law 15951
subst 15950 6321 15598 15727 15952
subst 15901 15943 15902 15948 15953
subst 15901 15902 15897 15942 15954
subst 15900 15898 15897 15955 15952
+ 541 16
+ 620 4938
= 15958 0
+ 0 15598
+ 113 15960
+ 8 15600
+ 128 15962
= 15963 0
+ 113 15598
+ 0 15965
+ 128 15600
+ 8 15967
= 15968 11
+ 128 28
+ 20 129
= 15970 15971
spec 15164 8 15165
spec 15972 237 15973
refl 15966
law 15975
subst 15969 15965 15896 15974 15976
+ 128 11
+ 8 129
= 15978 15979
spec 15164 0 15165
spec 15980 15598 15981
subst 15964 15966 15897 15977 15982
+ 237 16
+ 113 15984
+ 362 4938
+ 128 15986
= 15987 129
= 15986 0
+ 0 6321
+ 8 6791
= 15991 11
refl 15990
law 15993
subst 15992 6321 15598 15727 15994
spec 14197 8 15926
subst 15989 15990 15960 15995 15996
refl 15985
law 15998
subst 15988 15984 15960 15997 15999
+ 128 546
= 8704 16001
+ 6321 0
= 16003 15161
all 16004
spec 26 113 729
spec 16005 237 16006
spec 16002 16 16007
subst 15959 15985 15961 16000 16008
subst 15959 15961 15897 15983 16009
+ 541 11
+ 620 21
= 16012 8704
refl 16011
law 16014
subst 16013 11 16 15390 16015
+ 0 21
= 15891 16017
refl 15888
law 16019
subst 16018 15876 541 15917 16020
subst 15895 16011 15957 16016 16021
subst 15895 15957 15897 16010 16022
subst 15895 15897 15898 15956 16023
subst 15894 114 20 15589 16024
subst 15892 6321 128 15582 16025
mp 15889 15890 16026
intro 16027
mp 15887 729 16028
intro 16029
gen 16030
mp 117 729 16031
intro 16032
dne 16033
mp 15881 729 16034
intro 16035
gen 16036
mp 132 729 16037
intro 16038
dne 16039
intro 16040
intro 16041
gen 16042
gen 16043
gen 16044
gen 16045
mp 146 15875 16046
intro 16047
= 129 20
imp 16049 95
all 16050
imp 16051 95
= 15978 20
spec 8764 11 729
+ 237 21
= 16055 0
= 16055 16
= 0 4600
refl 6313
law 16059
subst 16058 6313 113 729 16060
refl 113
law 16062
subst 12877 113 6313 16061 16063
+ 0 15601
= 0 10870
= 10870 0
+ 15601 0
+ 20 237
+ 16069 8
= 16070 0
+ 8 14016
spec 35 128 15906
+ 20 6321
= 16074 28
spec 14104 0 14105
refl 15979
law 16077
subst 16075 129 14016 16076 16078
+ 16069 0
+ 20 613
= 16080 16081
spec 15937 128 15938
spec 16082 0 16083
subst 16071 15979 16072 16079 16084
subst 16071 16072 16065 16073 16085
= 10870 16
spec 14104 8 14105
refl 7682
law 16089
subst 16087 6313 15601 16088 16090
subst 16067 16068 16065 16086 16091
subst 16066 7682 16065 16092 16090
+ 128 16
+ 237 4938
= 16095 0
+ 8 4600
= 16097 11
refl 15949
law 16099
subst 16098 6313 15601 16088 16100
spec 14198 0 14199
spec 15163 8 16102
subst 16096 15949 16065 16101 16103
= 16055 613
refl 15978
law 16106
subst 16105 11 16 15390 16107
subst 16056 16094 16065 16104 16108
subst 16056 16065 7682 16093 16109
subst 16057 6313 113 16064 16110
subst 16056 114 20 15589 16111
mp 16053 16054 16112
intro 16113
mp 8766 729 16114
intro 16115
gen 16116
mp 117 729 16117
intro 16118
dne 16119
mp 16052 729 16120
intro 16121
gen 16122
mp 117 729 16123
intro 16124
dne 16125
intro 16126
intro 16127
gen 16128
gen 16129
gen 16130
mp 127 16048 16131
intro 16132
= 2979 0
spec 107 1 729
subst 9551 8 0 729 2981
mp 16134 16135 16136
intro 16137
intro 16138
gen 16139
gen 16140
mp 112 16133 16141
intro 16142
spec 101 0 729
mp 6 16144 13072
intro 16145
gen 16146
mp 104 16143 16147
intro 16148
spec 96 1 729
mp 3 16150 2922
intro 16151
gen 16152
mp 99 16149 16153
intro 16154
* 75 185
* 8 185
* 20 16157
= 16156 16158
imp 90 16159
all 16160
* 65 1
* 8 51
= 16162 16163
ind 90
* 75 1
= 16166 0
* 20 1
= 16168 76
= 0 13377
mul0 0
law 16171
refl 51
law 16173
subst 16170 51 1 16172 16174
refl 13377
law 16176
subst 16169 1 51 16175 16177
= 0 16168
mul0 8
law 16180
subst 16179 13377 1 16181 16177
subst 3313 13377 16163 16178 16182
mul0 65
law 16184
subst 16167 1 16163 16183 16185
mp 16164 16165 16186
* 383 9
= 16188 0
+ 88 75
* 383 8
+ 16191 383
= 16192 0
+ 89 75
* 113 75
+ 16195 383
= 16196 0
+ 65 8
* 20 16198
+ 75 20
* 113 16200
= 16201 304
* 20 9
= 0 16203
mulS 8 0
law 16205
refl 16157
law 16207
subst 16204 16157 16198 16206 16208
refl 16199
law 16210
subst 16202 16198 16157 16209 16211
= 0 16201
* 113 438
+ 16195 304
= 16214 16215
* 128 11
+ 274 395
= 16217 16218
all 16219
spec 80 20 729
spec 16220 65 16221
spec 16216 8 16222
subst 16213 16199 16194 16223 16211
subst 16197 16199 16158 16212 16224
+ 0 383
= 16192 16226
refl 16190
law 16228
subst 16227 88 89 729 16229
subst 16193 16194 16158 16225 16230
mulS 75 0
law 16232
subst 16189 16190 16158 16231 16233
intro 16234
gen 16235
mp 16161 16187 16236
gen 16237
gen 16238
mp 93 16155 16239
intro 16240
* 345 8
= 16242 0
* 0 21
* 8 345
= 16245 0
+ 12964 70
+ 15569 14038
= 16248 0
+ 76 70
+ 149 14038
= 16251 12822
spec 72 0 729
spec 71 8 16253
refl 16250
law 16255
subst 16252 70 65 16254 16256
+ 0 14038
= 16248 16258
spec 71 20 16253
refl 16247
law 16261
subst 16259 12964 76 16260 16262
subst 16249 16250 83 16257 16263
* 8 114
+ 15569 65
= 16265 16266
spec 80 0 729
spec 79 20 16268
spec 16267 8 16269
subst 16246 16247 83 16264 16270
* 345 0
* 0 345
= 16272 16273
spec 72 21 729
spec 16274 0 16275
subst 16243 16244 83 16271 16276
gen 16277
gen 16278
gen 16279
mp 87 16241 16280
intro 16281
* 20 15365
* 20 185
+ 75 16284
= 16283 16285
imp 78 16286
all 16287
* 8 2
+ 65 13377
= 16289 16290
ind 78
* 20 2979
= 16293 0
= 75 0
+ 65 1
+ 75 1
= 16297 438
refl 16296
law 16299
subst 16298 1 13377 16182 16300
= 0 16297
add0 65
law 16303
subst 16302 16296 65 16304 16300
subst 16295 16296 16290 16301 16305
= 16293 76
refl 16289
law 16308
subst 16307 2 0 2922 16309
subst 16294 65 16290 16306 16310
mp 16291 16292 16311
* 113 15378
= 16313 0
* 20 12
* 113 8830
= 16316 0
+ 74 20
* 113 21
+ 16319 113
= 16320 0
+ 77 20
+ 383 149
+ 16323 113
= 16324 0
+ 76 20
+ 75 16326
+ 149 113
+ 383 16328
= 16329 458
* 113 9
= 0 16331
mulS 20 0
law 16333
refl 16284
law 16335
subst 16332 16284 16326 16334 16336
refl 16327
law 16338
subst 16330 16326 16284 16337 16339
+ 16323 0
+ 383 12822
= 16341 16342
+ 13131 0
+ 264 11
= 16344 16345
all 16346
spec 26 75 729
spec 16347 76 16348
spec 16343 20 16349
subst 16325 16327 16285 16340 16350
= 16320 14293
refl 16318
law 16353
subst 16352 74 77 729 16354
subst 16321 16322 16285 16351 16355
mulS 20 11
law 16357
subst 16317 16318 16285 16356 16358
= 16313 304
addS 8 0
law 16361
refl 16283
law 16363
subst 16360 15365 12 16362 16364
subst 16314 16315 16285 16359 16365
intro 16366
gen 16367
mp 16288 16312 16368
gen 16369
gen 16370
mp 81 16282 16371
intro 16372
* 185 8
= 16157 16374
imp 71 16375
all 16376
= 51 54
ind 71
= 13377 0
= 0 837
refl 54
law 16382
subst 16381 54 1 2480 16383
subst 16380 1 54 16384 16172
mp 16378 16379 16385
= 16203 0
= 16200 0
+ 70 8
* 9 20
= 0 16390
spec 68 0 729
spec 67 8 16392
refl 16374
law 16394
subst 16391 16374 16389 16393 16395
= 16200 45
refl 16198
law 16398
subst 16397 65 70 729 16399
subst 16388 16389 16374 16396 16400
subst 16387 16198 16374 16401 16206
intro 16402
gen 16403
mp 16377 16386 16404
gen 16405
mp 73 16373 16406
intro 16407
* 9 185
+ 16157 185
= 16409 16410
imp 67 16411
all 16412
+ 51 1
= 13615 16414
ind 67
= 13619 0
+ 13377 1
= 0 16418
add0 51
law 16420
refl 16414
law 16422
subst 16419 16414 51 16421 16423
subst 3313 51 16414 16424 16175
subst 16417 1 16414 16425 13623
mp 16415 16416 16426
* 160 9
= 16428 0
+ 14535 160
= 16430 0
+ 66 9
+ 75 8
+ 16433 160
= 16434 0
+ 66 8
s 16436
+ 16433 20
s 16438
= 16439 0
+ 16198 0
s 16441
+ 16200 8
s 16443
= 16444 0
+ 16198 185
+ 16200 9
= 16447 15367
refl 16446
law 16449
subst 16448 16198 16157 16209 16450
= 0 16447
addS 16198 0
law 16453
subst 16452 16446 16442 16454 16450
subst 16445 16446 16410 16451 16455
= 16439 185
+ 16433 0
+ 438 8
= 16458 16459
+ 13063 0
+ 458 8
= 16461 16462
all 16463
spec 32 65 729
spec 16464 0 16465
spec 16460 8 16466
refl 16437
law 16468
subst 16457 16436 16441 16467 16469
subst 16440 16442 16410 16456 16470
addS 66 8
law 16472
subst 16435 16437 16410 16471 16473
= 16430 15371
subst 16475 64 66 729 13759
subst 16431 16432 16410 16474 16476
mulS 9 0
law 16478
subst 16429 13757 16410 16477 16479
intro 16480
gen 16481
mp 16413 16427 16482
gen 16483
mp 69 16408 16484
intro 16485
* 57 185
= 16487 185
imp 62 16488
all 16489
ind 62
mul0 57
law 16492
mp 12144 16491 16493
* 57 9
= 16495 0
= 8893 0
s 1771
s 9063
= 16499 0
s 61
s 818
= 16502 185
refl 16501
law 16504
subst 16503 61 0 729 16505
= 16499 185
add0 61
law 16508
refl 16498
law 16510
subst 16507 1771 61 16509 16511
subst 16500 16501 185 16506 16512
addS 61 1
law 16514
subst 16497 16498 185 16513 16515
mulS 57 0
law 16517
subst 16496 1178 185 16516 16518
intro 16519
gen 16520
mp 16490 16494 16521
mp 63 16486 16522
intro 16523
* 8 57
= 16525 0
+ 51 0
+ 13377 8
= 16528 0
= 16528 16
refl 16527
law 16531
subst 16530 51 1 16172 16532
subst 16529 5 0 13072 16533
mulS 0 1
law 16535
subst 16526 16527 0 16534 16536
gen 16537
mp 60 16524 16538
intro 16539
* 1 185
= 16541 1
imp 55 16542
all 16543
* 1 1
= 16545 1
ind 55
mul0 1
law 16548
mp 16546 16547 16549
* 1 9
= 16551 0
= 8984 0
add0 54
law 16554
subst 16553 54 1 729 16555
mulS 1 0
law 16557
subst 16552 1179 1 16556 16558
intro 16559
gen 16560
mp 16544 16550 16561
mp 56 16540 16562
intro 16563
gen 16172
mp 53 16564 16565
intro 16566
= 114 28
imp 16568 14321
= 129 11
imp 16570 4594
all 16571
spec 43 20 729
spec 16572 8 16573
spec 16569 0 16574
= 136 0
subst 8184 16 11 13827 729
subst 16576 45 11 16577 15508
mp 39 16575 16578
intro 16579
gen 16580
gen 16581
gen 16582
mp 50 16567 16583
intro 16584
+ 20 185
= 16586 15365
imp 16587 40
imp 41 16588
all 16589
= 2979 2
imp 16591 105
ind 41
subst 9551 2 0 2922 729
subst 281 2979 0 16594 15383
intro 16595
mp 16592 16593 16596
= 15462 12
inj 28 11
law 16599
+ 113 9
= 16601 0
subst 16602 15365 12 16362 729
= 0 16601
addS 20 0
law 16605
refl 16586
law 16607
subst 16604 16586 15462 16606 16608
subst 15465 16586 12 16603 16609
mp 16598 16600 16610
mp 39 729 16611
intro 16612
intro 16613
gen 16614
mp 16590 16597 16615
gen 16616
gen 16617
mp 44 16585 16618
intro 16619
+ 345 8
= 16621 0
+ 20 114
= 9962 16623
spec 15937 20 15938
spec 16624 0 16625
= 16621 16
spec 15477 8 15478
refl 22
law 16629
subst 16627 21 4938 16628 16630
subst 16622 9986 34 16626 16631
= 0 16621
+ 345 0
+ 113 28
= 16634 16635
= 7682 15978
all 16637
spec 26 20 729
spec 16638 8 16639
spec 16636 0 16640
subst 16633 22 23 16641 16630
subst 8449 22 34 16632 16642
gen 16643
gen 16644
gen 16645
mp 38 16620 16646
intro 16647
+ 20 16
+ 136 20
= 0 16650
spec 16638 0 16639
spec 15936 8 16652
refl 29
law 16654
subst 16651 29 16649 16653 16655
= 7824 114
refl 23
law 16658
subst 16657 11 16 15390 16659
subst 8449 16649 29 16656 16660
subst 16622 23 29 16661 16641
gen 16662
gen 16663
gen 16664
mp 33 16648 16665
intro 16666
+ 21 185
+ 20 15365
= 16668 16669
imp 24 16670
all 16671
+ 11 1
+ 8 2
= 16673 16674
ind 24
+ 21 1
= 16677 0
= 21 28
= 0 2979
refl 2
law 16681
subst 16680 2 0 2922 16682
subst 16679 0 2 16683 8786
add0 11
law 16685
subst 16678 11 16674 16684 16686
mp 16675 16676 16687
+ 345 9
= 16689 0
s 22
s 16621
= 16692 0
s 23
s 7824
= 16695 0
+ 20 12
+ 113 8830
= 16698 114
= 0 15378
subst 16700 15365 12 16362 15436
refl 16697
law 16702
subst 16699 12 15365 16701 16703
= 0 16698
addS 20 11
law 16706
subst 16705 16697 16694 16707 16703
subst 16696 16697 16669 16704 16708
= 16692 185
refl 16691
law 16711
subst 16710 22 23 729 16712
subst 16693 16694 16669 16709 16713
addS 21 0
law 16715
subst 16690 16691 16669 16714 16716
intro 16717
gen 16718
mp 16672 16688 16719
gen 16720
gen 16721
mp 27 16667 16722
intro 16723
= 15365 9432
imp 17 16725
all 16726
= 2 5
ind 17
= 0 2973
refl 5
law 16731
subst 16730 5 0 13072 16732
subst 16134 0 5 16733 2922
mp 16728 16729 16734
s 16
spec 14 0 729
spec 13 8 16737
subst 9442 9432 16736 16738 9480
= 8830 185
refl 12
law 16741
subst 16740 11 16 729 16742
subst 9227 16736 9432 16739 16743
subst 15379 12 9432 16744 16362
intro 16745
gen 16746
mp 16727 16735 16747
gen 16748
mp 19 16724 16749
intro 16750
+ 9 185
s 15365
= 16752 16753
imp 13 16754
all 16755
+ 185 1
= 16757 14273
ind 13
+ 9 1
= 16760 0
subst 15319 0 2 16683 15341
add0 185
law 16763
subst 16761 185 14273 16762 16764
mp 16758 16759 16765
+ 160 9
= 16767 0
s 10
s 4988
= 16770 0
s 12
s 8830
= 16773 185
refl 16772
law 16775
subst 16774 12 15365 16701 16776
= 16770 185
refl 16769
law 16779
subst 16778 10 12 729 16780
subst 16771 16772 16753 16777 16781
addS 9 0
law 16783
subst 16768 16769 16753 16782 16784
intro 16785
gen 16786
mp 16756 16766 16787
gen 16788
mp 15 16751 16789
intro 16790
+ 1 185
= 16792 185
imp 6 16793
all 16794
ind 6
mp 1421 16796 2420
+ 1 9
= 16798 0
s 5
s 2973
= 16801 185
refl 16800
law 16803
subst 16802 5 0 729 16804
addS 1 0
law 16806
subst 16799 16800 185 16805 16807
intro 16808
gen 16809
mp 16795 16797 16810
mp 7 16791 16811
intro 16812
gen 2922
mp 4 16813 16814"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((((∀ n7 : Nat, (((n3 + n7) = n0) → False)) → False) → ((n3 + n4) = n0)) → ((((∀ n7 : Nat, (((n0 + n7) = n3) → False)) → False) → (n4 = 0)) → False)) → False) → (((((n0 = 0) → (n5 = (n4 + n2))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n5) = (n4 + n2)) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n7 : Nat, (((n0 + n7) = (n4 + n2)) → False)) → False) → ((n0 + n6) = (n4 + n2))) → ((((∀ n7 : Nat, ((((n4 + n2) + n7) = n0) → False)) → False) → (n6 = 0)) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n2) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n2) + n7) = n1) → False)) → False) → (((∀ n7 : Nat, (((n3 + n7) = n2) → False)) → False) → ((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, ((n3 + n7) = n0)) → ((n3 + n4) = n0)) ∧ ((∃ n7 : Nat, ((n0 + n7) = n3)) → (n4 = 0))) → ((((n0 = 0) → (n5 = (n4 + n2))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n5) = (n4 + n2)))))) → ((((∃ n7 : Nat, ((n0 + n7) = (n4 + n2))) → ((n0 + n6) = (n4 + n2))) ∧ ((∃ n7 : Nat, (((n4 + n2) + n7) = n0)) → (n6 = 0))) → ((∃ n7 : Nat, (((Nat.succ n2) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n2) + n7) = n1)) → ((∃ n7 : Nat, ((n3 + n7) = n2)) → (∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)))))))))))))))) :=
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
