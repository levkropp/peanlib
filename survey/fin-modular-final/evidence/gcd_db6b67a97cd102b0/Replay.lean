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
s 2
+ 0 3
= 4 1
v n6
= 6 2
imp 5 7
v n0
+ 2 9
v n9
+ 11 3
= 10 12
bot
imp 13 14
all 15
imp 16 14
v n7
s 18
+ 19 9
= 20 12
imp 21 14
all 22
imp 23 14
* 12 9
+ 25 18
= 26 2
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
+ 18 9
= 38 12
imp 39 14
all 40
imp 41 14
v n5
+ 6 43
= 44 4
imp 42 45
+ 12 9
= 47 18
imp 48 14
all 49
imp 50 14
= 43 1
imp 51 52
imp 53 14
imp 46 54
imp 55 14
v n4
+ 43 18
= 57 58
imp 5 59
s 43
+ 61 9
= 62 12
imp 63 14
all 64
imp 65 14
+ 25 43
+ 6 0
= 67 68
imp 69 14
all 70
imp 71 14
imp 72 14
imp 66 73
imp 74 14
imp 17 75
imp 76 14
imp 60 77
imp 78 14
v n3
= 80 1
imp 5 81
s 57
+ 83 9
= 84 12
imp 85 14
all 86
imp 87 14
+ 25 57
= 89 1
imp 90 14
all 91
imp 92 14
imp 93 14
imp 88 94
imp 95 14
imp 17 96
imp 97 14
imp 82 98
imp 99 14
= 47 2
imp 101 14
all 102
imp 103 14
v n2
+ 4 105
= 106 2
imp 104 107
= 105 1
imp 17 109
imp 110 14
imp 108 111
imp 112 14
= 47 68
imp 114 14
all 115
imp 116 14
v n1
+ 4 118
= 119 58
imp 117 120
+ 68 9
= 122 12
imp 123 14
all 124
imp 125 14
= 118 1
imp 126 127
imp 128 14
imp 121 129
imp 130 14
= 47 1
imp 132 14
all 133
imp 134 14
+ 4 9
= 136 1
imp 135 137
+ 1 9
= 139 12
imp 140 14
all 141
imp 142 14
= 9 1
imp 143 144
imp 145 14
imp 138 146
imp 147 14
s 0
+ 149 9
= 150 12
imp 151 14
all 152
imp 153 14
= 150 43
imp 155 14
all 156
imp 157 14
= 18 80
imp 158 159
imp 159 158
imp 161 14
imp 160 162
imp 163 14
imp 154 164
imp 148 165
imp 131 166
imp 113 167
imp 100 168
imp 79 169
imp 56 170
imp 37 171
all 172
all 173
all 174
all 175
all 176
all 177
all 178
all 179
all 180"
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
s 57
+ 533 534
= 221 535
imp 536 95
all 537
imp 538 95
v n7
s 540
+ 541 0
= 542 535
imp 543 95
all 544
imp 545 95
imp 539 546
+ 238 0
= 548 535
imp 549 95
all 550
imp 551 95
imp 539 552
= 236 535
imp 554 95
all 555
imp 556 95
imp 539 557
+ 540 0
= 559 535
imp 560 95
all 561
imp 562 95
v n8
+ 564 534
= 363 565
imp 563 566
+ 535 0
= 568 540
imp 569 95
all 570
imp 571 95
= 237 1
imp 572 573
= 568 57
imp 575 95
all 576
imp 577 95
+ 565 20
= 579 57
imp 578 580
imp 539 293
+ 362 564
= 568 583
imp 584 95
all 585
imp 586 95
+ 565 8
+ 237 540
= 588 589
imp 587 590
+ 583 0
= 592 535
imp 593 95
all 594
imp 595 95
imp 596 444
= 568 1
imp 598 95
all 599
imp 600 95
+ 565 0
= 602 1
imp 601 603
= 5 535
imp 605 95
all 606
imp 607 95
imp 608 183
+ 534 0
+ 535 535
= 610 611
imp 612 95
all 613
imp 614 95
= 362 20
imp 615 616
imp 578 617
s 583
+ 619 0
= 620 611
imp 621 95
all 622
imp 623 95
= 128 8
imp 624 625
imp 587 626
= 221 611
imp 628 95
all 629
imp 630 95
= 113 0
imp 631 632
imp 601 633
= 559 57
imp 635 95
all 636
imp 637 95
+ 362 0
= 639 535
imp 640 95
all 641
imp 642 95
+ 237 0
= 644 583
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
= 28 583
imp 657 95
all 658
imp 659 95
= 11 1
imp 661 95
all 662
imp 663 95
= 610 535
imp 665 95
all 666
imp 667 95
= 362 57
imp 668 669
= 620 535
imp 671 95
all 672
imp 673 95
= 128 589
imp 674 675
= 113 1
imp 539 677
= 540 113
s 564
+ 680 0
= 681 237
imp 682 95
all 683
imp 684 95
imp 679 685
imp 685 679
hyp
imp 587 95
+ 564 0
= 690 57
imp 691 95
all 692
imp 693 95
+ 540 362
= 695 535
+ 540 533
s 697
+ 698 0
v n10
+ 700 534
= 699 701
imp 702 95
all 703
imp 704 95
= 564 0
imp 705 706
imp 696 707
imp 664 708
imp 694 709
+ 533 0
= 711 57
imp 712 95
all 713
imp 714 95
+ 564 8
= 716 701
+ 20 700
s 718
+ 719 0
v n11
+ 721 534
= 720 722
imp 723 95
all 724
imp 725 95
= 533 0
imp 726 727
imp 717 728
imp 664 729
imp 715 730
all 731
= 21 722
+ 20 721
s 734
+ 735 0
v n12
+ 737 534
= 736 738
imp 739 95
all 740
imp 741 95
= 700 0
imp 742 743
imp 733 744
imp 664 745
imp 656 746
all 747
all 748
= 21 738
+ 20 128
s 751
+ 752 0
v n13
+ 754 534
= 753 755
imp 756 95
all 757
imp 758 95
imp 759 632
imp 750 760
imp 664 761
imp 656 762
all 763
all 764
all 765
+ 128 534
= 21 767
+ 237 534
= 753 769
imp 770 95
all 771
imp 772 95
imp 773 632
imp 768 774
imp 664 775
imp 656 776
all 777
all 778
all 779
all 780
= 11 128
imp 782 95
all 783
imp 784 95
= 129 8
imp 786 95
all 787
imp 788 95
= 644 8
imp 790 95
all 791
imp 792 95
= 11 237
imp 794 95
all 795
imp 796 95
= 128 0
imp 797 798
imp 793 799
spec 206 113 688
spec 800 0 801
imp 449 95
spec 343 0 688
spec 342 113 804
+ 57 345
+ 806 769
+ 807 128
s 808
+ 809 0
= 810 808
imp 811 95
all 812
imp 813 95
+ 57 21
+ 815 767
+ 816 113
spec 173 817 688
+ 113 769
+ 819 752
+ 820 9
+ 821 0
= 822 808
imp 823 95
all 824
imp 825 95
= 810 821
imp 827 95
all 828
imp 829 95
+ 57 365
+ 362 534
+ 831 832
+ 833 237
s 834
+ 835 0
+ 128 832
+ 113 237
s 838
+ 837 839
+ 840 160
= 836 841
imp 842 95
all 843
imp 844 95
+ 841 0
= 846 8
imp 847 95
all 848
imp 849 95
= 836 8
imp 851 95
all 852
imp 853 95
imp 850 854
imp 845 855
+ 237 128
+ 57 857
+ 540 534
+ 858 859
+ 860 362
s 861
+ 862 0
= 863 20
imp 864 95
all 865
imp 866 95
= 863 8
imp 868 95
all 869
imp 870 95
imp 109 871
imp 867 872
all 873
+ 20 767
+ 8 113
s 876
+ 875 877
+ 878 185
s 817
spec 126 880 688
spec 874 879 881
spec 856 817 882
+ 880 0
= 884 879
spec 828 0 688
+ 809 8
= 887 0
* 57 8
* 57 20
* 57 113
* 57 128
s 534
s 893
+ 892 894
+ 891 895
+ 890 896
+ 889 897
+ 61 898
= 0 821
= 821 0
+ 892 893
+ 891 902
+ 890 903
+ 889 904
+ 54 905
* 1 8
* 1 113
* 1 128
+ 909 57
+ 908 910
+ 355 911
+ 907 912
+ 61 913
+ 906 914
+ 905 913
= 916 898
+ 1 57
= 918 57
* 57 237
+ 920 893
+ 892 921
+ 891 922
+ 890 923
* 1 237
+ 925 57
+ 909 926
+ 908 927
+ 355 928
+ 924 929
+ 920 894
+ 892 931
+ 891 932
+ 890 933
= 930 934
+ 54 924
+ 61 929
+ 936 937
+ 61 934
= 938 939
imp 935 940
imp 919 941
* 57 362
+ 943 893
+ 920 944
+ 892 945
+ 891 946
* 1 362
+ 948 57
+ 925 949
+ 909 950
+ 908 951
+ 947 952
= 953 8
+ 54 947
+ 61 952
+ 955 956
+ 61 8
= 957 958
imp 954 959
imp 919 960
all 961
= 918 20
* 57 540
+ 964 893
+ 943 965
+ 920 966
+ 892 967
* 1 540
+ 969 57
+ 948 970
+ 925 971
+ 909 972
+ 968 973
= 974 8
+ 54 968
+ 61 973
+ 976 977
= 978 372
imp 975 979
imp 963 980
all 981
all 982
* 57 564
+ 984 893
+ 964 985
+ 943 986
+ 920 987
+ 988 113
= 989 8
+ 54 988
+ 61 113
+ 991 992
= 993 372
imp 990 994
imp 963 995
all 996
all 997
all 998
+ 54 128
+ 1000 992
= 1001 372
imp 366 1002
imp 963 1003
all 1004
all 1005
all 1006
all 1007
+ 1 237
= 1009 20
+ 1000 370
= 1011 372
imp 366 1012
imp 1010 1013
all 1014
all 1015
all 1016
all 1017
all 1018
spec 381 1 688
spec 1019 57 1020
spec 1008 905 1021
spec 999 913 1022
spec 983 57 1023
spec 962 898 1024
spec 942 0 1025
spec 6 57 688
mp 919 1026 1027
+ 904 912
= 1029 897
+ 57 1
= 1031 57
+ 923 928
= 1033 933
+ 61 923
+ 54 928
+ 1035 1036
+ 61 933
= 1037 1038
imp 1034 1039
imp 1032 1040
+ 946 951
= 1042 8
+ 61 946
+ 54 951
+ 1044 1045
= 1046 958
imp 1043 1047
imp 1032 1048
all 1049
= 1031 20
+ 967 972
= 1052 8
+ 61 967
+ 54 972
+ 1054 1055
= 1056 372
imp 1053 1057
imp 1051 1058
all 1059
all 1060
+ 987 113
= 1062 8
+ 61 987
+ 54 113
+ 1064 1065
= 1066 372
imp 1063 1067
imp 1051 1068
all 1069
all 1070
all 1071
+ 61 128
+ 1073 1065
= 1074 372
imp 366 1075
imp 1051 1076
all 1077
all 1078
all 1079
all 1080
+ 57 237
= 1082 20
+ 1073 370
= 1084 372
imp 366 1085
imp 1083 1086
all 1087
all 1088
all 1089
all 1090
all 1091
spec 381 57 688
spec 1092 1 1093
spec 1081 904 1094
spec 1072 912 1095
spec 1061 57 1096
spec 1050 897 1097
spec 1041 8 1098
spec 3 57 688
mp 1032 1099 1100
+ 903 911
= 1102 896
+ 922 927
= 1104 932
+ 61 922
+ 54 927
+ 1106 1107
+ 61 932
= 1108 1109
imp 1105 1110
imp 1032 1111
+ 945 950
= 1113 8
+ 61 945
+ 54 950
+ 1115 1116
= 1117 958
imp 1114 1118
imp 1032 1119
all 1120
+ 966 971
= 1122 8
+ 61 966
+ 54 971
+ 1124 1125
= 1126 372
imp 1123 1127
imp 1051 1128
all 1129
all 1130
+ 986 113
= 1132 8
+ 61 986
+ 1134 1065
= 1135 372
imp 1133 1136
imp 1051 1137
all 1138
all 1139
all 1140
spec 1081 903 1094
spec 1141 911 1142
spec 1131 57 1143
spec 1121 896 1144
spec 1112 20 1145
mp 1032 1146 1100
+ 902 910
= 1148 895
+ 921 926
= 1150 931
+ 61 921
+ 54 926
+ 1152 1153
+ 61 931
= 1154 1155
imp 1151 1156
imp 1032 1157
+ 944 949
= 1159 8
+ 61 944
+ 54 949
+ 1161 1162
= 1163 958
imp 1160 1164
imp 1032 1165
all 1166
+ 965 970
= 1168 8
+ 61 965
+ 54 970
+ 1170 1171
= 1172 372
imp 1169 1173
imp 1051 1174
all 1175
all 1176
+ 985 113
= 1178 8
+ 61 985
+ 1180 1065
= 1181 372
imp 1179 1182
imp 1051 1183
all 1184
all 1185
all 1186
spec 1081 902 1094
spec 1187 910 1188
spec 1177 57 1189
spec 1167 895 1190
spec 1158 113 1191
mp 1032 1192 1100
+ 893 57
= 1194 894
+ 61 893
+ 54 57
+ 1196 1197
+ 61 894
= 1198 1199
imp 1195 1200
imp 1032 1201
= 1194 8
= 1198 958
imp 1203 1204
imp 1032 1205
all 1206
= 1198 372
imp 1203 1208
imp 1051 1209
all 1210
all 1211
+ 893 113
= 1213 8
+ 1196 1065
= 1215 372
imp 1214 1216
imp 1051 1217
all 1218
all 1219
all 1220
spec 1081 893 1094
spec 1221 57 1222
spec 1212 57 1223
spec 1207 894 1224
spec 1202 128 1225
mp 1032 1226 1100
= 1194 0
+ 893 1
s 1229
= 1230 185
spec 3 893 688
refl 1230
law 1233
subst 1231 1229 893 1232 1234
addS 893 1
law 1236
subst 1228 1230 894 1235 1237
mp 1195 1227 1238
mp 1149 1193 1239
mp 1103 1147 1240
mp 1030 1101 1241
mp 917 1028 1242
= 185 914
= 878 906
+ 907 924
= 820 1246
= 9 0
+ 1246 0
= 821 1249
imp 1248 1250
imp 1247 1251
= 840 8
= 160 0
= 841 11
imp 1254 1255
imp 1253 1256
all 1257
+ 237 859
+ 128 362
s 1260
+ 1259 1261
= 1262 8
+ 1262 20
= 1264 11
imp 281 1265
imp 1263 1266
all 1267
all 1268
spec 351 878 688
spec 1269 185 1270
spec 1258 906 1271
spec 1252 914 1272
= 820 0
+ 892 534
+ 908 1275
+ 890 1276
+ 907 1277
+ 54 1278
+ 891 910
+ 355 1280
+ 889 1281
+ 54 1282
+ 1279 1283
+ 1278 1282
= 1285 905
+ 1 1
= 1287 1
+ 920 534
+ 909 1289
+ 891 1290
+ 355 1291
+ 892 926
+ 908 1293
+ 890 1294
+ 1292 1295
= 1296 924
+ 54 1292
+ 54 1295
+ 1298 1299
= 1300 936
imp 1297 1301
imp 1288 1302
+ 943 534
+ 925 1304
+ 892 1305
+ 908 1306
+ 920 949
+ 909 1308
+ 891 1309
+ 1307 1310
= 1311 8
+ 54 1307
+ 54 1310
+ 1313 1314
+ 54 8
= 1315 1316
imp 1312 1317
imp 1288 1318
all 1319
= 1287 20
+ 964 534
+ 948 1322
+ 920 1323
+ 909 1324
+ 943 970
+ 925 1326
+ 892 1327
+ 1325 1328
= 1329 8
+ 54 1325
+ 54 1328
+ 1331 1332
= 1333 372
imp 1330 1334
imp 1321 1335
all 1336
all 1337
+ 984 534
+ 969 1339
+ 943 1340
+ 925 1341
+ 1342 113
= 1343 8
+ 54 1342
+ 1345 1065
= 1346 372
imp 1344 1347
imp 1321 1348
all 1349
all 1350
all 1351
+ 1000 1065
= 1353 372
imp 366 1354
imp 1321 1355
all 1356
all 1357
all 1358
all 1359
spec 1019 1 1020
spec 1360 1278 1361
spec 1352 1282 1362
spec 1338 1 1363
spec 1320 905 1364
spec 1303 0 1365
spec 3 1 688
mp 1288 1366 1367
+ 1277 1281
= 1369 904
+ 1291 1294
= 1371 923
+ 54 1291
+ 61 1294
+ 1373 1374
= 1375 1035
imp 1372 1376
imp 919 1377
+ 1306 1309
= 1379 8
+ 54 1306
+ 61 1309
+ 1381 1382
= 1383 958
imp 1380 1384
imp 919 1385
all 1386
+ 1324 1327
= 1388 8
+ 54 1324
+ 61 1327
+ 1390 1391
= 1392 372
imp 1389 1393
imp 963 1394
all 1395
all 1396
+ 1341 113
= 1398 8
+ 54 1341
+ 1400 992
= 1401 372
imp 1399 1402
imp 963 1403
all 1404
all 1405
all 1406
spec 1008 1277 1021
spec 1407 1281 1408
spec 1397 57 1409
spec 1387 904 1410
spec 1378 8 1411
mp 919 1412 1027
+ 1276 1280
= 1414 903
+ 1290 1293
= 1416 922
+ 61 1290
+ 54 1293
+ 1418 1419
= 1420 1106
imp 1417 1421
imp 1032 1422
+ 1305 1308
= 1424 8
+ 61 1305
+ 54 1308
+ 1426 1427
= 1428 958
imp 1425 1429
imp 1032 1430
all 1431
+ 1323 1326
= 1433 8
+ 61 1323
+ 54 1326
+ 1435 1436
= 1437 372
imp 1434 1438
imp 1051 1439
all 1440
all 1441
+ 1340 113
= 1443 8
+ 61 1340
+ 1445 1065
= 1446 372
imp 1444 1447
imp 1051 1448
all 1449
all 1450
all 1451
spec 1081 1276 1094
spec 1452 1280 1453
spec 1442 57 1454
spec 1432 903 1455
spec 1423 20 1456
mp 1032 1457 1100
+ 1275 910
= 1459 902
+ 1289 926
= 1461 921
+ 54 1289
+ 61 926
+ 1463 1464
= 1465 1152
imp 1462 1466
imp 919 1467
+ 1304 949
= 1469 8
+ 54 1304
+ 61 949
+ 1471 1472
= 1473 958
imp 1470 1474
imp 919 1475
all 1476
+ 1322 970
= 1478 8
+ 54 1322
+ 61 970
+ 1480 1481
= 1482 372
imp 1479 1483
imp 963 1484
all 1485
all 1486
+ 1339 113
= 1488 8
+ 54 1339
+ 1490 992
= 1491 372
imp 1489 1492
imp 963 1493
all 1494
all 1495
all 1496
spec 1008 1275 1021
spec 1497 910 1498
spec 1487 57 1499
spec 1477 902 1500
spec 1468 113 1501
mp 919 1502 1027
+ 534 57
= 1504 893
+ 61 534
+ 1506 1197
= 1507 1196
imp 1505 1508
imp 1032 1509
= 1504 8
= 1507 958
imp 1511 1512
imp 1032 1513
all 1514
= 1507 372
imp 1511 1516
imp 1051 1517
all 1518
all 1519
+ 534 113
= 1521 8
+ 1506 1065
= 1523 372
imp 1522 1524
imp 1051 1525
all 1526
all 1527
all 1528
spec 1081 534 1094
spec 1529 57 1530
spec 1520 57 1531
spec 1515 893 1532
spec 1510 128 1533
mp 1032 1534 1100
= 1504 0
+ 534 1
s 1537
= 1538 185
spec 3 534 688
refl 1538
law 1541
subst 1539 1537 534 1540 1542
addS 534 1
law 1544
subst 1536 1538 893 1543 1545
mp 1505 1535 1546
mp 1460 1503 1547
mp 1415 1458 1548
mp 1370 1413 1549
mp 1286 1368 1550
= 877 1283
= 875 1279
+ 907 1292
= 819 1554
= 752 0
+ 1554 0
= 820 1557
imp 1556 1558
imp 1555 1559
= 837 8
= 839 0
= 840 11
imp 1562 1563
imp 1561 1564
all 1565
= 1259 8
+ 1259 20
= 1568 11
imp 281 1569
imp 1567 1570
all 1571
all 1572
spec 351 875 688
spec 1573 877 1574
spec 1566 1279 1575
spec 1560 1283 1576
= 819 0
+ 909 1
+ 908 1579
+ 890 1580
+ 907 1581
+ 54 1582
+ 355 1276
+ 907 1584
+ 54 1585
+ 1583 1586
+ 1582 1585
= 1588 1278
+ 925 1
+ 909 1590
+ 891 1591
+ 355 1592
+ 908 1290
+ 355 1594
+ 1593 1595
= 1596 1292
+ 54 1593
+ 54 1595
+ 1598 1599
= 1600 1298
imp 1597 1601
imp 1288 1602
+ 948 1
+ 925 1604
+ 892 1605
+ 908 1606
+ 909 1305
+ 908 1608
+ 1607 1609
= 1610 8
+ 54 1607
+ 54 1609
+ 1612 1613
= 1614 1316
imp 1611 1615
imp 1288 1616
all 1617
+ 969 1
+ 948 1619
+ 920 1620
+ 909 1621
+ 925 1323
+ 909 1623
+ 1622 1624
= 1625 8
+ 54 1622
+ 54 1624
+ 1627 1628
= 1629 372
imp 1626 1630
imp 1321 1631
all 1632
all 1633
* 1 564
+ 1635 1
+ 969 1636
+ 943 1637
+ 925 1638
+ 1639 113
= 1640 8
+ 54 1639
+ 1642 1065
= 1643 372
imp 1641 1644
imp 1321 1645
all 1646
all 1647
all 1648
spec 1360 1582 1361
spec 1649 1585 1650
spec 1634 1 1651
spec 1618 1278 1652
spec 1603 0 1653
mp 1288 1654 1367
+ 1581 1584
= 1656 1277
+ 1592 1594
= 1658 1291
+ 54 1592
+ 54 1594
+ 1660 1661
= 1662 1373
imp 1659 1663
imp 1288 1664
+ 1606 1608
= 1666 8
+ 54 1606
+ 54 1608
+ 1668 1669
= 1670 1316
imp 1667 1671
imp 1288 1672
all 1673
+ 1621 1623
= 1675 8
+ 54 1621
+ 54 1623
+ 1677 1678
= 1679 372
imp 1676 1680
imp 1321 1681
all 1682
all 1683
+ 1638 113
= 1685 8
+ 54 1638
+ 1687 1065
= 1688 372
imp 1686 1689
imp 1321 1690
all 1691
all 1692
all 1693
spec 1360 1581 1361
spec 1694 1584 1695
spec 1684 1 1696
spec 1674 1277 1697
spec 1665 8 1698
mp 1288 1699 1367
+ 1580 1276
= 1701 1276
+ 1591 1290
= 1703 1290
+ 61 1591
+ 54 1290
+ 1705 1706
= 1707 1418
imp 1704 1708
imp 1032 1709
+ 1605 1305
= 1711 8
+ 61 1605
+ 54 1305
+ 1713 1714
= 1715 958
imp 1712 1716
imp 1032 1717
all 1718
+ 1620 1323
= 1720 8
+ 61 1620
+ 54 1323
+ 1722 1723
= 1724 372
imp 1721 1725
imp 1051 1726
all 1727
all 1728
+ 1637 113
= 1730 8
+ 61 1637
+ 1732 1065
= 1733 372
imp 1731 1734
imp 1051 1735
all 1736
all 1737
all 1738
spec 1081 1580 1094
spec 1739 1276 1740
spec 1729 57 1741
spec 1719 1276 1742
spec 1710 20 1743
mp 1032 1744 1100
+ 1579 1275
= 1746 1275
+ 1590 1289
= 1748 1289
+ 54 1590
+ 1750 1463
= 1751 1463
imp 1749 1752
imp 1288 1753
+ 1604 1304
= 1755 8
+ 54 1604
+ 1757 1471
= 1758 1316
imp 1756 1759
imp 1288 1760
all 1761
+ 1619 1322
= 1763 8
+ 54 1619
+ 1765 1480
= 1766 372
imp 1764 1767
imp 1321 1768
all 1769
all 1770
+ 1636 113
= 1772 8
+ 54 1636
+ 1774 1065
= 1775 372
imp 1773 1776
imp 1321 1777
all 1778
all 1779
all 1780
spec 1360 1579 1361
spec 1781 1275 1782
spec 1771 1 1783
spec 1762 1275 1784
spec 1754 113 1785
mp 1288 1786 1367
+ 1 534
= 1788 534
+ 54 1
+ 1790 1506
= 1791 1506
imp 1789 1792
imp 919 1793
= 1788 8
= 1791 958
imp 1795 1796
imp 919 1797
all 1798
= 1791 372
imp 1795 1800
imp 963 1801
all 1802
all 1803
+ 1 113
= 1805 8
+ 1790 992
= 1807 372
imp 1806 1808
imp 963 1809
all 1810
all 1811
all 1812
spec 1008 1 1021
spec 1813 534 1814
spec 1804 57 1815
spec 1799 534 1816
spec 1794 128 1817
mp 919 1818 1027
spec 6 534 688
mp 1789 1819 1820
mp 1747 1787 1821
mp 1702 1745 1822
mp 1657 1700 1823
mp 1589 1655 1824
= 767 1586
= 20 1583
+ 907 1593
= 113 1828
= 769 0
+ 1828 0
= 819 1831
imp 1830 1832
imp 1829 1833
= 832 0
= 837 11
imp 1835 1836
imp 625 1837
all 1838
= 237 8
+ 237 20
= 1841 11
imp 281 1842
imp 1840 1843
all 1844
all 1845
spec 351 20 688
spec 1846 767 1847
spec 1839 1583 1848
spec 1834 1586 1849
= 0 1828
= 1828 0
+ 1 20
spec 6 20 688
+ 1 1582
+ 1 1593
= 1856 5
= 1593 0
+ 1 1581
+ 1 1592
= 1860 5
= 1592 0
+ 20 1
add0 20
law 1864
+ 20 1580
+ 113 1591
= 1867 114
= 1591 0
add0 1
law 1870
+ 1 1579
+ 1 1590
= 1873 5
= 1590 0
= 1590 2
spec 55 128 688
refl 1579
law 1878
subst 1876 909 1 1877 1879
subst 1875 1287 1 1871 1880
refl 1872
law 1882
subst 1874 1579 1 1881 1883
+ 0 1590
= 1591 1885
spec 55 113 688
refl 1580
law 1888
subst 1886 908 1 1887 1889
subst 1869 1872 1287 1884 1890
subst 1869 1287 1 1871 1891
refl 1866
law 1893
subst 1868 1580 1 1892 1894
+ 0 1591
= 1592 1896
spec 62 20 688
refl 1581
law 1899
subst 1897 890 20 1898 1900
subst 1862 1866 1863 1895 1901
subst 1862 1863 20 1865 1902
refl 1859
law 1904
subst 1861 1581 20 1903 1905
+ 0 1592
= 1593 1907
spec 55 8 688
refl 1582
law 1910
subst 1908 907 1 1909 1911
subst 1858 1859 1853 1906 1912
subst 1858 1853 20 1854 1913
refl 1855
law 1915
subst 1857 1582 20 1914 1916
+ 0 1593
= 1828 1918
spec 55 0 688
refl 1583
law 1921
subst 1919 54 1 1920 1922
subst 1852 1855 1853 1917 1923
subst 1852 1853 20 1854 1924
subst 1851 1583 20 1925 1922
mp 1827 1850 1926
+ 892 1
+ 908 1928
+ 355 1929
+ 907 1930
+ 54 1931
+ 909 534
+ 908 1933
+ 355 1934
+ 907 1935
+ 54 1936
+ 1932 1937
+ 1931 1936
= 1939 1585
+ 920 1
+ 909 1941
+ 908 1942
+ 355 1943
+ 925 534
+ 909 1945
+ 908 1946
+ 355 1947
+ 1944 1948
= 1949 1595
+ 54 1944
+ 54 1948
+ 1951 1952
= 1953 1599
imp 1950 1954
imp 1288 1955
+ 943 1
+ 925 1957
+ 909 1958
+ 908 1959
+ 948 534
+ 925 1961
+ 909 1962
+ 908 1963
+ 1960 1964
= 1965 8
+ 54 1960
+ 54 1964
+ 1967 1968
= 1969 1316
imp 1966 1970
imp 1288 1971
all 1972
+ 964 1
+ 948 1974
+ 925 1975
+ 909 1976
+ 969 534
+ 948 1978
+ 925 1979
+ 909 1980
+ 1977 1981
= 1982 8
+ 54 1977
+ 54 1981
+ 1984 1985
= 1986 372
imp 1983 1987
imp 1321 1988
all 1989
all 1990
+ 984 1
+ 969 1992
+ 948 1993
+ 925 1994
+ 1995 113
= 1996 8
+ 54 1995
+ 1998 1065
= 1999 372
imp 1997 2000
imp 1321 2001
all 2002
all 2003
all 2004
spec 1360 1931 1361
spec 2005 1936 2006
spec 1991 1 2007
spec 1973 1585 2008
spec 1956 0 2009
mp 1288 2010 1367
+ 1930 1935
= 2012 1584
+ 1943 1947
= 2014 1594
+ 54 1943
+ 54 1947
+ 2016 2017
= 2018 1661
imp 2015 2019
imp 1288 2020
+ 1959 1963
= 2022 8
+ 54 1959
+ 54 1963
+ 2024 2025
= 2026 1316
imp 2023 2027
imp 1288 2028
all 2029
+ 1976 1980
= 2031 8
+ 54 1976
+ 54 1980
+ 2033 2034
= 2035 372
imp 2032 2036
imp 1321 2037
all 2038
all 2039
+ 1994 113
= 2041 8
+ 54 1994
+ 2043 1065
= 2044 372
imp 2042 2045
imp 1321 2046
all 2047
all 2048
all 2049
spec 1360 1930 1361
spec 2050 1935 2051
spec 2040 1 2052
spec 2030 1584 2053
spec 2021 8 2054
mp 1288 2055 1367
+ 1929 1934
= 2057 1276
+ 1942 1946
= 2059 1290
+ 54 1942
+ 54 1946
+ 2061 2062
= 2063 1706
imp 2060 2064
imp 1288 2065
+ 1958 1962
= 2067 8
+ 54 1958
+ 54 1962
+ 2069 2070
= 2071 1316
imp 2068 2072
imp 1288 2073
all 2074
+ 1975 1979
= 2076 8
+ 54 1975
+ 54 1979
+ 2078 2079
= 2080 372
imp 2077 2081
imp 1321 2082
all 2083
all 2084
+ 1993 113
= 2086 8
+ 54 1993
+ 2088 1065
= 2089 372
imp 2087 2090
imp 1321 2091
all 2092
all 2093
all 2094
spec 1360 1929 1361
spec 2095 1934 2096
spec 2085 1 2097
spec 2075 1276 2098
spec 2066 20 2099
mp 1288 2100 1367
+ 1928 1933
= 2102 1275
+ 1941 1945
= 2104 1289
+ 54 1941
+ 54 1945
+ 2106 2107
= 2108 1463
imp 2105 2109
imp 1288 2110
+ 1957 1961
= 2112 8
+ 54 1957
+ 54 1961
+ 2114 2115
= 2116 1316
imp 2113 2117
imp 1288 2118
all 2119
+ 1974 1978
= 2121 8
+ 54 1974
+ 54 1978
+ 2123 2124
= 2125 372
imp 2122 2126
imp 1321 2127
all 2128
all 2129
+ 1992 113
= 2131 8
+ 54 1992
+ 2133 1065
= 2134 372
imp 2132 2135
imp 1321 2136
all 2137
all 2138
all 2139
spec 1360 1928 1361
spec 2140 1933 2141
spec 2130 1 2142
spec 2120 1275 2143
spec 2111 113 2144
mp 1288 2145 1367
+ 61 1
+ 54 534
+ 2147 2148
= 2149 1506
imp 1789 2150
imp 1032 2151
= 2149 958
imp 1795 2153
imp 1032 2154
all 2155
= 2149 372
imp 1795 2157
imp 1051 2158
all 2159
all 2160
+ 2147 1065
= 2162 372
imp 1806 2163
imp 1051 2164
all 2165
all 2166
all 2167
spec 1081 1 1094
spec 2168 534 2169
spec 2161 57 2170
spec 2156 534 2171
spec 2152 128 2172
mp 1032 2173 1100
mp 1789 2174 1820
mp 2103 2146 2175
mp 2058 2101 2176
mp 2013 2056 2177
mp 1940 2011 2178
= 534 1937
= 128 1932
+ 907 1944
= 237 2182
= 534 0
+ 2182 0
= 769 2185
imp 2184 2186
imp 2183 2187
= 362 8
= 832 11
imp 2184 2190
imp 2189 2191
all 2192
= 540 8
+ 540 20
= 2195 11
imp 281 2196
imp 2194 2197
all 2198
all 2199
spec 351 128 688
spec 2200 534 2201
spec 2193 1932 2202
spec 2188 1937 2203
= 0 2182
= 2182 0
+ 1 128
spec 6 128 688
+ 1 1931
+ 1 1944
= 2210 5
= 1944 0
+ 1 1930
+ 1 1943
= 2214 5
= 1943 0
+ 1 1929
+ 1 1942
= 2218 5
= 1942 0
+ 1 1928
+ 1 1941
= 2222 5
= 1941 0
+ 128 1
add0 128
law 2226
= 1941 2
spec 62 128 688
refl 1928
law 2230
subst 2228 892 128 2229 2231
subst 2224 2225 128 2227 2232
refl 2221
law 2234
subst 2223 1928 128 2233 2235
+ 0 1941
= 1942 2237
refl 1929
law 2239
subst 2238 908 1 1887 2240
subst 2220 2221 2207 2236 2241
subst 2220 2207 128 2208 2242
refl 2217
law 2244
subst 2219 1929 128 2243 2245
+ 0 1942
= 1943 2247
spec 55 20 688
refl 1930
law 2250
subst 2248 355 1 2249 2251
subst 2216 2217 2207 2246 2252
subst 2216 2207 128 2208 2253
refl 2213
law 2255
subst 2215 1930 128 2254 2256
+ 0 1943
= 1944 2258
refl 1931
law 2260
subst 2259 907 1 1909 2261
subst 2212 2213 2207 2257 2262
subst 2212 2207 128 2208 2263
refl 2209
law 2265
subst 2211 1931 128 2264 2266
+ 0 1944
= 2182 2268
refl 1932
law 2270
subst 2269 54 1 1920 2271
subst 2206 2209 2207 2267 2272
subst 2206 2207 128 2208 2273
subst 2205 1932 128 2274 2271
mp 2181 2204 2275
= 534 1936
+ 907 0
= 534 2278
imp 2184 2279
spec 360 0 688
spec 359 534 2281
spec 2280 1936 2282
= 534 1935
= 534 356
imp 2184 2285
+ 908 0
= 8 2287
imp 105 2288
all 2289
spec 360 8 688
spec 2290 534 2291
spec 2286 1935 2292
= 534 1934
= 534 2287
imp 2184 2295
+ 909 0
= 8 2297
imp 105 2298
all 2299
spec 360 20 688
spec 2300 534 2301
spec 2296 1934 2302
= 534 1933
= 534 2297
imp 2184 2305
+ 925 0
= 8 2307
imp 105 2308
all 2309
spec 360 113 688
spec 2310 534 2311
spec 2306 1933 2312
= 534 534
= 534 2307
imp 2184 2315
+ 948 0
= 8 2317
imp 105 2318
all 2319
spec 360 128 688
spec 2320 534 2321
spec 2316 534 2322
refl 534
law 2324
mp 2314 2323 2325
mp 2304 2313 2326
mp 2294 2303 2327
mp 2284 2293 2328
mp 2277 2283 2329
mp 2180 2276 2330
subst 1830 1938 1586 2179 2331
mp 1826 1927 2332
subst 1578 1587 1279 1825 2333
mp 1553 1577 2334
+ 57 876
+ 57 751
= 2337 0
+ 54 913
+ 891 1579
+ 355 2340
+ 889 2341
+ 54 2342
+ 2339 2343
+ 913 2342
= 2345 1282
+ 892 1590
+ 908 2347
+ 890 2348
+ 929 2349
= 2350 1295
+ 54 929
+ 54 2349
+ 2352 2353
= 2354 1299
imp 2351 2355
imp 1288 2356
+ 920 1604
+ 909 2358
+ 891 2359
+ 952 2360
= 2361 8
+ 54 952
+ 54 2360
+ 2363 2364
= 2365 1316
imp 2362 2366
imp 1288 2367
all 2368
+ 943 1619
+ 925 2370
+ 892 2371
+ 973 2372
= 2373 8
+ 54 973
+ 54 2372
+ 2375 2376
= 2377 372
imp 2374 2378
imp 1321 2379
all 2380
all 2381
+ 1635 57
+ 969 2383
+ 948 2384
+ 925 2385
+ 2386 113
= 2387 8
+ 54 2386
+ 2389 1065
= 2390 372
imp 2388 2391
imp 1321 2392
all 2393
all 2394
all 2395
spec 1360 913 1361
spec 2396 2342 2397
spec 2382 1 2398
spec 2369 1282 2399
spec 2357 0 2400
mp 1288 2401 1367
+ 912 2341
= 2403 1281
+ 928 2348
= 2405 1294
+ 61 2348
+ 1036 2407
= 2408 1374
imp 2406 2409
imp 919 2410
+ 951 2359
= 2412 8
+ 61 2359
+ 1045 2414
= 2415 958
imp 2413 2416
imp 919 2417
all 2418
+ 972 2371
= 2420 8
+ 61 2371
+ 1055 2422
= 2423 372
imp 2421 2424
imp 963 2425
all 2426
all 2427
+ 2385 113
= 2429 8
+ 54 2385
+ 2431 992
= 2432 372
imp 2430 2433
imp 963 2434
all 2435
all 2436
all 2437
spec 1008 912 1021
spec 2438 2341 2439
spec 2428 57 2440
spec 2419 1281 2441
spec 2411 8 2442
mp 919 2443 1027
+ 911 2340
= 2445 1280
+ 927 2347
= 2447 1293
+ 54 2347
+ 1107 2449
= 2450 1419
imp 2448 2451
imp 1288 2452
+ 950 2358
= 2454 8
+ 54 2358
+ 1116 2456
= 2457 1316
imp 2455 2458
imp 1288 2459
all 2460
+ 971 2370
= 2462 8
+ 54 2370
+ 1125 2464
= 2465 372
imp 2463 2466
imp 1321 2467
all 2468
all 2469
+ 2384 113
= 2471 8
+ 54 2384
+ 2473 1065
= 2474 372
imp 2472 2475
imp 1321 2476
all 2477
all 2478
all 2479
spec 1360 911 1361
spec 2480 2340 2481
spec 2470 1 2482
spec 2461 1280 2483
spec 2453 20 2484
mp 1288 2485 1367
+ 910 1579
= 2487 910
+ 926 1590
= 2489 926
+ 61 1590
+ 1153 2491
= 2492 1464
imp 2490 2493
imp 919 2494
+ 949 1604
= 2496 8
+ 61 1604
+ 1162 2498
= 2499 958
imp 2497 2500
imp 919 2501
all 2502
+ 970 1619
= 2504 8
+ 61 1619
+ 1171 2506
= 2507 372
imp 2505 2508
imp 963 2509
all 2510
all 2511
+ 2383 113
= 2513 8
+ 54 2383
+ 2515 992
= 2516 372
imp 2514 2517
imp 963 2518
all 2519
all 2520
all 2521
spec 1008 910 1021
spec 2522 1579 2523
spec 2512 57 2524
spec 2503 910 2525
spec 2495 113 2526
mp 919 2527 1027
+ 1197 1790
= 2529 1197
imp 1032 2530
imp 1288 2531
= 1031 8
= 2529 1316
imp 2533 2534
imp 1288 2535
all 2536
= 2529 372
imp 2533 2538
imp 1321 2539
all 2540
all 2541
+ 57 113
= 2543 8
+ 1197 1065
= 2545 372
imp 2544 2546
imp 1321 2547
all 2548
all 2549
all 2550
spec 1360 57 1361
spec 2551 1 2552
spec 2542 1 2553
spec 2537 57 2554
spec 2532 128 2555
mp 1288 2556 1367
mp 1032 2557 1100
mp 2488 2528 2558
mp 2446 2486 2559
mp 2404 2444 2560
mp 2346 2402 2561
= 876 2343
= 57 2339
+ 907 929
= 57 2565
= 751 0
+ 2565 0
= 2337 2568
imp 2567 2569
imp 2566 2570
= 57 8
= 838 0
+ 57 838
= 2574 11
imp 2573 2575
imp 2572 2576
all 2577
+ 57 20
= 2579 11
imp 281 2580
imp 2572 2581
all 2582
all 2583
spec 351 57 688
spec 2584 876 2585
spec 2578 2339 2586
spec 2571 2343 2587
= 57 913
= 57 0
= 57 2278
imp 2590 2591
spec 359 57 2281
spec 2592 913 2593
= 57 912
= 57 356
imp 2590 2596
spec 2290 57 2291
spec 2597 912 2598
= 57 911
= 57 2287
imp 2590 2601
spec 2300 57 2301
spec 2602 911 2603
= 57 910
= 57 2297
imp 2590 2606
spec 2310 57 2311
spec 2607 910 2608
= 57 57
= 57 2307
imp 2590 2611
spec 2320 57 2321
spec 2612 57 2613
refl 57
law 2615
mp 2610 2614 2616
mp 2605 2609 2617
mp 2600 2604 2618
mp 2595 2599 2619
mp 2589 2594 2620
mp 2564 2588 2621
+ 355 1580
+ 889 2623
+ 54 2624
+ 907 2341
+ 54 2626
+ 2625 2627
+ 2624 2626
= 2629 2342
+ 908 1591
+ 890 2631
+ 355 2348
+ 2632 2633
= 2634 2349
+ 54 2632
+ 54 2633
+ 2636 2637
= 2638 2353
imp 2635 2639
imp 1288 2640
+ 909 1605
+ 891 2642
+ 908 2359
+ 2643 2644
= 2645 8
+ 54 2643
+ 54 2644
+ 2647 2648
= 2649 1316
imp 2646 2650
imp 1288 2651
all 2652
+ 925 1620
+ 892 2654
+ 909 2371
+ 2655 2656
= 2657 8
+ 54 2655
+ 54 2656
+ 2659 2660
= 2661 372
imp 2658 2662
imp 1321 2663
all 2664
all 2665
+ 948 1637
+ 920 2667
+ 2668 113
= 2669 8
+ 54 2668
+ 2671 1065
= 2672 372
imp 2670 2673
imp 1321 2674
all 2675
all 2676
all 2677
spec 1360 2624 1361
spec 2678 2626 2679
spec 2666 1 2680
spec 2653 2342 2681
spec 2641 0 2682
mp 1288 2683 1367
+ 2623 2341
= 2685 2341
+ 2631 2348
= 2687 2348
+ 61 2631
+ 54 2348
+ 2689 2690
= 2691 2407
imp 2688 2692
imp 1032 2693
+ 2642 2359
= 2695 8
+ 61 2642
+ 54 2359
+ 2697 2698
= 2699 958
imp 2696 2700
imp 1032 2701
all 2702
+ 2654 2371
= 2704 8
+ 61 2654
+ 54 2371
+ 2706 2707
= 2708 372
imp 2705 2709
imp 1051 2710
all 2711
all 2712
+ 2667 113
= 2714 8
+ 61 2667
+ 2716 1065
= 2717 372
imp 2715 2718
imp 1051 2719
all 2720
all 2721
all 2722
spec 1081 2623 1094
spec 2723 2341 2724
spec 2713 57 2725
spec 2703 2341 2726
spec 2694 8 2727
mp 1032 2728 1100
+ 1580 2340
= 2730 2340
+ 1591 2347
= 2732 2347
+ 54 1591
+ 2734 2449
= 2735 2449
imp 2733 2736
imp 1288 2737
+ 1605 2358
= 2739 8
+ 54 1605
+ 2741 2456
= 2742 1316
imp 2740 2743
imp 1288 2744
all 2745
+ 1620 2370
= 2747 8
+ 54 1620
+ 2749 2464
= 2750 372
imp 2748 2751
imp 1321 2752
all 2753
all 2754
+ 54 1637
+ 2756 1065
= 2757 372
imp 1731 2758
imp 1321 2759
all 2760
all 2761
all 2762
spec 1360 1580 1361
spec 2763 2340 2764
spec 2755 1 2765
spec 2746 2340 2766
spec 2738 20 2767
mp 1288 2768 1367
+ 1579 1579
= 2770 1579
+ 1590 1590
= 2772 1590
+ 1750 2491
= 2774 2491
imp 2773 2775
imp 919 2776
+ 1604 1604
= 2778 8
+ 1757 2498
= 2780 958
imp 2779 2781
imp 919 2782
all 2783
+ 1619 1619
= 2785 8
+ 1765 2506
= 2787 372
imp 2786 2788
imp 963 2789
all 2790
all 2791
+ 1774 992
= 2793 372
imp 1773 2794
imp 963 2795
all 2796
all 2797
all 2798
spec 1008 1579 1021
spec 2799 1579 2800
spec 2792 57 2801
spec 2784 1579 2802
spec 2777 113 2803
mp 919 2804 1027
+ 1790 1790
= 2806 1790
imp 1288 2807
imp 1288 2808
= 1287 8
= 2806 1316
imp 2810 2811
imp 1288 2812
all 2813
= 2806 372
imp 2810 2815
imp 1321 2816
all 2817
all 2818
+ 1790 1065
= 2820 372
imp 1806 2821
imp 1321 2822
all 2823
all 2824
all 2825
spec 1360 1 1361
spec 2826 1 2827
spec 2819 1 2828
spec 2814 1 2829
spec 2809 128 2830
mp 1288 2831 1367
mp 1288 2832 1367
mp 2771 2805 2833
mp 2731 2769 2834
mp 2686 2729 2835
mp 2630 2684 2836
= 113 2627
= 8 2625
+ 907 2632
= 20 2840
+ 2840 0
= 751 2842
imp 798 2843
imp 2841 2844
= 237 0
= 838 11
imp 2846 2847
imp 280 2848
all 2849
= 134 11
imp 281 2851
imp 625 2852
all 2853
all 2854
spec 351 8 688
spec 2855 113 2856
spec 2850 2625 2857
spec 2845 2627 2858
= 0 2840
= 2840 0
+ 1 8
spec 6 8 688
+ 1 2624
+ 1 2632
= 2865 5
= 2632 0
+ 8 1
add0 8
law 2869
+ 8 2623
+ 20 2631
= 2872 28
= 2631 0
+ 1 1580
+ 1 1591
= 2876 5
refl 2875
law 2878
subst 2877 1580 1 1892 2879
= 2631 1896
refl 2623
law 2882
subst 2881 355 1 2249 2883
subst 2874 2875 1287 2880 2884
subst 2874 1287 1 1871 2885
refl 2871
law 2887
subst 2873 2623 1 2886 2888
+ 0 2631
= 2632 2890
spec 62 8 688
refl 2624
law 2893
subst 2891 889 8 2892 2894
subst 2867 2871 2868 2889 2895
subst 2867 2868 8 2870 2896
refl 2864
law 2898
subst 2866 2624 8 2897 2899
+ 0 2632
= 2840 2901
refl 2625
law 2903
subst 2902 54 1 1920 2904
subst 2861 2864 2862 2900 2905
subst 2861 2862 8 2863 2906
subst 2860 2625 8 2907 2904
mp 2839 2859 2908
+ 907 2633
= 0 2910
= 2910 0
spec 6 113 688
+ 1 2626
+ 1 2633
= 2915 5
= 2633 0
+ 1 2341
+ 1 2348
= 2919 5
= 2348 0
+ 1 2340
+ 1 2347
= 2923 5
= 2347 0
+ 113 1
add0 113
law 2927
+ 113 1579
+ 128 1590
= 2930 129
refl 2929
law 2932
subst 2931 1579 1 1881 2933
= 2347 1885
spec 62 113 688
refl 2340
law 2937
subst 2935 891 113 2936 2938
subst 2925 2929 2926 2934 2939
subst 2925 2926 113 2928 2940
refl 2922
law 2942
subst 2924 2340 113 2941 2943
+ 0 2347
= 2348 2945
refl 2341
law 2947
subst 2946 355 1 2249 2948
subst 2921 2922 1805 2944 2949
subst 2921 1805 113 2913 2950
refl 2918
law 2952
subst 2920 2341 113 2951 2953
+ 0 2348
= 2633 2955
refl 2626
law 2957
subst 2956 907 1 1909 2958
subst 2917 2918 1805 2954 2959
subst 2917 1805 113 2913 2960
refl 2914
law 2962
subst 2916 2626 113 2961 2963
+ 0 2633
= 2910 2965
refl 2627
law 2967
subst 2966 54 1 1920 2968
subst 2912 2914 1805 2964 2969
subst 2912 1805 113 2913 2970
subst 2911 2627 113 2971 2968
mp 2838 2909 2972
subst 2567 2628 2343 2837 2973
mp 2563 2622 2974
subst 2338 2344 1283 2562 2975
spec 353 876 688
subst 1556 2336 1283 2976 2977
mp 1552 2335 2978
subst 1274 1284 906 1551 2979
mp 1245 1273 2980
+ 57 8
= 2982 0
+ 907 2623
+ 61 2984
+ 2339 2985
+ 913 2984
= 2987 913
+ 355 2631
+ 929 2989
= 2990 929
+ 61 2989
+ 2352 2992
= 2993 937
imp 2991 2994
imp 919 2995
+ 908 2642
+ 952 2997
= 2998 8
+ 61 2997
+ 2363 3000
= 3001 958
imp 2999 3002
imp 919 3003
all 3004
+ 909 2654
+ 973 3006
= 3007 8
+ 61 3006
+ 2375 3009
= 3010 372
imp 3008 3011
imp 963 3012
all 3013
all 3014
+ 2389 992
= 3016 372
imp 2388 3017
imp 963 3018
all 3019
all 3020
all 3021
spec 1008 913 1021
spec 3022 2984 3023
spec 3015 57 3024
spec 3005 913 3025
spec 2996 0 3026
mp 919 3027 1027
+ 912 2623
= 3029 912
+ 928 2631
= 3031 928
+ 54 2631
+ 1036 3033
= 3034 1036
imp 3032 3035
imp 1288 3036
+ 951 2642
= 3038 8
+ 54 2642
+ 1045 3040
= 3041 1316
imp 3039 3042
imp 1288 3043
all 3044
+ 972 2654
= 3046 8
+ 54 2654
+ 1055 3048
= 3049 372
imp 3047 3050
imp 1321 3051
all 3052
all 3053
+ 2431 1065
= 3055 372
imp 2430 3056
imp 1321 3057
all 3058
all 3059
all 3060
spec 1360 912 1361
spec 3061 2623 3062
spec 3054 1 3063
spec 3045 912 3064
spec 3037 8 3065
mp 1288 3066 1367
+ 911 1580
= 3068 911
+ 927 1591
= 3070 927
+ 1107 2734
= 3072 1107
imp 3071 3073
imp 1288 3074
+ 950 1605
= 3076 8
+ 1116 2741
= 3078 1316
imp 3077 3079
imp 1288 3080
all 3081
+ 971 1620
= 3083 8
+ 1125 2749
= 3085 372
imp 3084 3086
imp 1321 3087
all 3088
all 3089
spec 2480 1580 2481
spec 3090 1 3091
spec 3082 911 3092
spec 3075 20 3093
mp 1288 3094 1367
+ 1153 1750
= 3096 1153
imp 2490 3097
imp 1288 3098
+ 1162 1757
= 3100 1316
imp 2497 3101
imp 1288 3102
all 3103
+ 1171 1765
= 3105 372
imp 2505 3106
imp 1321 3107
all 3108
all 3109
+ 2515 1065
= 3111 372
imp 2514 3112
imp 1321 3113
all 3114
all 3115
all 3116
spec 1360 910 1361
spec 3117 1579 3118
spec 3110 1 3119
spec 3104 910 3120
spec 3099 113 3121
mp 1288 3122 1367
mp 2488 3123 2558
mp 3069 3095 3124
mp 3030 3067 3125
mp 2988 3028 3126
= 0 2985
= 2982 2568
imp 105 3129
imp 2566 3130
spec 2584 0 2585
spec 2583 2339 3132
spec 3131 2985 3133
mp 2564 3134 2621
+ 889 2989
= 0 3136
= 3136 0
add0 0
law 3139
+ 0 2984
+ 8 2989
= 3142 11
= 2989 0
+ 1 2623
+ 1 2631
= 3146 5
refl 3145
law 3148
subst 3147 2623 1 2886 3149
= 2989 2890
refl 2984
law 3152
subst 3151 907 1 1909 3153
subst 3144 3145 1287 3150 3154
subst 3144 1287 1 1871 3155
refl 3141
law 3157
subst 3143 2984 1 3156 3158
+ 0 2989
= 3136 3160
spec 62 0 688
refl 2985
law 3163
subst 3161 61 0 3162 3164
subst 3138 3141 2 3159 3165
subst 3138 2 0 3140 3166
subst 3137 2985 0 3167 3164
mp 3128 3135 3168
subst 2983 2986 914 3127 3169
spec 353 0 688
subst 1248 221 914 3170 3171
mp 1244 2981 3172
subst 901 915 899 1243 3173
refl 879
law 3175
subst 900 879 899 3174 3176
+ 54 898
+ 3178 2985
+ 898 2984
= 3180 898
+ 934 2989
= 3182 934
+ 54 934
+ 3184 2992
= 3185 939
imp 3183 3186
imp 919 3187
+ 943 894
+ 920 3189
+ 892 3190
+ 891 3191
+ 3192 2997
= 3193 8
+ 54 3192
+ 3195 3000
= 3196 958
imp 3194 3197
imp 919 3198
all 3199
+ 964 894
+ 943 3201
+ 920 3202
+ 892 3203
+ 3204 3006
= 3205 8
+ 54 3204
+ 3207 3009
= 3208 372
imp 3206 3209
imp 963 3210
all 3211
all 3212
+ 984 894
+ 964 3214
+ 943 3215
+ 920 3216
+ 3217 113
= 3218 8
+ 54 3217
+ 3220 992
= 3221 372
imp 3219 3222
imp 963 3223
all 3224
all 3225
all 3226
spec 1008 898 1021
spec 3227 2984 3228
spec 3213 57 3229
spec 3200 898 3230
spec 3188 0 3231
mp 919 3232 1027
+ 897 2623
= 3234 897
+ 933 2631
= 3236 933
+ 1038 3033
= 3238 1038
imp 3237 3239
imp 1032 3240
+ 3191 2642
= 3242 8
+ 61 3191
+ 3244 3040
= 3245 958
imp 3243 3246
imp 1032 3247
all 3248
+ 3203 2654
= 3250 8
+ 61 3203
+ 3252 3048
= 3253 372
imp 3251 3254
imp 1051 3255
all 3256
all 3257
+ 3216 113
= 3259 8
+ 61 3216
+ 3261 1065
= 3262 372
imp 3260 3263
imp 1051 3264
all 3265
all 3266
all 3267
spec 1081 897 1094
spec 3268 2623 3269
spec 3258 57 3270
spec 3249 897 3271
spec 3241 8 3272
mp 1032 3273 1100
+ 896 1580
= 3275 896
+ 932 1591
= 3277 932
+ 1109 2734
= 3279 1109
imp 3278 3280
imp 1032 3281
+ 3190 1605
= 3283 8
+ 61 3190
+ 3285 2741
= 3286 958
imp 3284 3287
imp 1032 3288
all 3289
+ 3202 1620
= 3291 8
+ 61 3202
+ 3293 2749
= 3294 372
imp 3292 3295
imp 1051 3296
all 3297
all 3298
+ 3215 113
= 3300 8
+ 61 3215
+ 3302 1065
= 3303 372
imp 3301 3304
imp 1051 3305
all 3306
all 3307
all 3308
spec 1081 896 1094
spec 3309 1580 3310
spec 3299 57 3311
spec 3290 896 3312
spec 3282 20 3313
mp 1032 3314 1100
+ 895 1579
= 3316 895
+ 931 1590
= 3318 931
+ 1155 1750
= 3320 1155
imp 3319 3321
imp 1032 3322
+ 3189 1604
= 3324 8
+ 61 3189
+ 3326 1757
= 3327 958
imp 3325 3328
imp 1032 3329
all 3330
+ 3201 1619
= 3332 8
+ 61 3201
+ 3334 1765
= 3335 372
imp 3333 3336
imp 1051 3337
all 3338
all 3339
+ 3214 113
= 3341 8
+ 61 3214
+ 3343 1065
= 3344 372
imp 3342 3345
imp 1051 3346
all 3347
all 3348
all 3349
spec 1081 895 1094
spec 3350 1579 3351
spec 3340 57 3352
spec 3331 895 3353
spec 3323 113 3354
mp 1032 3355 1100
+ 894 1
= 3357 894
+ 1199 1790
= 3359 1199
imp 3358 3360
imp 1032 3361
= 3357 8
= 3359 958
imp 3363 3364
imp 1032 3365
all 3366
= 3359 372
imp 3363 3368
imp 1051 3369
all 3370
all 3371
+ 894 113
= 3373 8
+ 1199 1065
= 3375 372
imp 3374 3376
imp 1051 3377
all 3378
all 3379
all 3380
spec 1081 894 1094
spec 3381 1 3382
spec 3372 57 3383
spec 3367 894 3384
spec 3362 128 3385
mp 1032 3386 1100
spec 3 894 688
mp 3358 3387 3388
mp 3317 3356 3389
mp 3276 3315 3390
mp 3235 3274 3391
mp 3181 3233 3392
= 880 3178
+ 907 934
= 809 3395
+ 3395 0
= 887 3397
imp 105 3398
imp 3396 3399
= 835 8
+ 835 20
= 3402 11
imp 281 3403
imp 3401 3404
all 3405
= 862 8
+ 862 20
= 3408 11
imp 281 3409
imp 3407 3410
all 3411
all 3412
spec 351 880 688
spec 3413 0 3414
spec 3406 3178 3415
spec 3400 2985 3416
= 809 0
+ 57 817
+ 57 808
= 3420 0
+ 2339 906
+ 913 905
= 3423 898
+ 929 924
= 3425 934
+ 2352 936
= 3427 3184
imp 3426 3428
imp 1288 3429
+ 952 947
= 3431 8
+ 2363 955
= 3433 1316
imp 3432 3434
imp 1288 3435
all 3436
+ 973 968
= 3438 8
+ 2375 976
= 3440 372
imp 3439 3441
imp 1321 3442
all 3443
all 3444
spec 2396 905 2397
spec 3445 1 3446
spec 3437 898 3447
spec 3430 0 3448
mp 1288 3449 1367
+ 912 904
= 3451 897
+ 928 923
= 3453 933
+ 1036 1035
= 3455 1038
imp 3454 3456
imp 919 3457
+ 951 946
= 3459 8
+ 1045 1044
= 3461 958
imp 3460 3462
imp 919 3463
all 3464
+ 972 967
= 3466 8
+ 1055 1054
= 3468 372
imp 3467 3469
imp 963 3470
all 3471
all 3472
spec 2438 904 2439
spec 3473 57 3474
spec 3465 897 3475
spec 3458 8 3476
mp 919 3477 1027
+ 911 903
= 3479 896
+ 927 922
= 3481 932
+ 1107 1106
= 3483 1109
imp 3482 3484
imp 919 3485
+ 950 945
= 3487 8
+ 1116 1115
= 3489 958
imp 3488 3490
imp 919 3491
all 3492
+ 971 966
= 3494 8
+ 1125 1124
= 3496 372
imp 3495 3497
imp 963 3498
all 3499
all 3500
+ 2473 992
= 3502 372
imp 2472 3503
imp 963 3504
all 3505
all 3506
all 3507
spec 1008 911 1021
spec 3508 903 3509
spec 3501 57 3510
spec 3493 896 3511
spec 3486 20 3512
mp 919 3513 1027
+ 910 902
= 3515 895
+ 926 921
= 3517 931
+ 1153 1152
= 3519 1155
imp 3518 3520
imp 919 3521
+ 949 944
= 3523 8
+ 1162 1161
= 3525 958
imp 3524 3526
imp 919 3527
all 3528
+ 970 965
= 3530 8
+ 1171 1170
= 3532 372
imp 3531 3533
imp 963 3534
all 3535
all 3536
spec 2522 902 2523
spec 3537 57 3538
spec 3529 895 3539
spec 3522 113 3540
mp 919 3541 1027
+ 57 893
= 3543 894
+ 1197 1196
= 3545 1199
imp 3544 3546
imp 919 3547
= 3543 8
= 3545 958
imp 3549 3550
imp 919 3551
all 3552
= 3545 372
imp 3549 3554
imp 963 3555
all 3556
all 3557
+ 1197 992
= 3559 372
imp 2544 3560
imp 963 3561
all 3562
all 3563
all 3564
spec 1008 57 1021
spec 3565 893 3566
spec 3558 57 3567
spec 3553 894 3568
spec 3548 128 3569
mp 919 3570 1027
= 3543 0
+ 0 57
= 221 3573
spec 18 57 688
spec 3574 893 3575
subst 3572 1194 894 1238 3576
mp 3544 3571 3577
mp 3516 3542 3578
mp 3480 3514 3579
mp 3452 3478 3580
mp 3424 3450 3581
= 817 906
= 808 0
= 3420 2568
imp 3584 3585
imp 2566 3586
= 834 0
+ 57 834
= 3589 11
imp 3588 3590
imp 2572 3591
all 3592
spec 2584 817 2585
spec 3593 2339 3594
spec 3587 906 3595
mp 2564 3596 2621
+ 908 902
+ 890 3598
+ 889 3599
+ 54 3600
+ 3601 2627
+ 3600 2626
= 3603 905
+ 909 921
+ 891 3605
+ 890 3606
+ 3607 2633
= 3608 924
+ 54 3607
+ 3610 2637
= 3611 936
imp 3609 3612
imp 1288 3613
+ 925 944
+ 892 3615
+ 891 3616
+ 3617 2644
= 3618 8
+ 54 3617
+ 3620 2648
= 3621 1316
imp 3619 3622
imp 1288 3623
all 3624
+ 948 965
+ 920 3626
+ 892 3627
+ 3628 2656
= 3629 8
+ 54 3628
+ 3631 2660
= 3632 372
imp 3630 3633
imp 1321 3634
all 3635
all 3636
+ 969 985
+ 943 3638
+ 920 3639
+ 3640 113
= 3641 8
+ 54 3640
+ 3643 1065
= 3644 372
imp 3642 3645
imp 1321 3646
all 3647
all 3648
all 3649
spec 1360 3600 1361
spec 3650 2626 3651
spec 3637 1 3652
spec 3625 905 3653
spec 3614 0 3654
mp 1288 3655 1367
+ 3599 2341
= 3657 904
+ 3606 2348
= 3659 923
+ 61 3606
+ 3661 2690
= 3662 1035
imp 3660 3663
imp 1032 3664
+ 3616 2359
= 3666 8
+ 61 3616
+ 3668 2698
= 3669 958
imp 3667 3670
imp 1032 3671
all 3672
+ 3627 2371
= 3674 8
+ 61 3627
+ 3676 2707
= 3677 372
imp 3675 3678
imp 1051 3679
all 3680
all 3681
+ 3639 113
= 3683 8
+ 61 3639
+ 3685 1065
= 3686 372
imp 3684 3687
imp 1051 3688
all 3689
all 3690
all 3691
spec 1081 3599 1094
spec 3692 2341 3693
spec 3682 57 3694
spec 3673 904 3695
spec 3665 8 3696
mp 1032 3697 1100
+ 3598 2340
= 3699 903
+ 3605 2347
= 3701 922
+ 61 3605
+ 3703 2449
= 3704 1106
imp 3702 3705
imp 1032 3706
+ 3615 2358
= 3708 8
+ 61 3615
+ 3710 2456
= 3711 958
imp 3709 3712
imp 1032 3713
all 3714
+ 3626 2370
= 3716 8
+ 61 3626
+ 3718 2464
= 3719 372
imp 3717 3720
imp 1051 3721
all 3722
all 3723
+ 3638 113
= 3725 8
+ 61 3638
+ 3727 1065
= 3728 372
imp 3726 3729
imp 1051 3730
all 3731
all 3732
all 3733
spec 1081 3598 1094
spec 3734 2340 3735
spec 3724 57 3736
spec 3715 903 3737
spec 3707 20 3738
mp 1032 3739 1100
+ 902 1579
= 3741 902
+ 921 1590
= 3743 921
+ 54 921
+ 3745 2491
= 3746 1152
imp 3744 3747
imp 919 3748
+ 944 1604
= 3750 8
+ 54 944
+ 3752 2498
= 3753 958
imp 3751 3754
imp 919 3755
all 3756
+ 965 1619
= 3758 8
+ 54 965
+ 3760 2506
= 3761 372
imp 3759 3762
imp 963 3763
all 3764
all 3765
+ 54 985
+ 3767 992
= 3768 372
imp 1179 3769
imp 963 3770
all 3771
all 3772
all 3773
spec 1008 902 1021
spec 3774 1579 3775
spec 3766 57 3776
spec 3757 902 3777
spec 3749 113 3778
mp 919 3779 1027
= 1229 893
+ 1196 1790
= 3782 1196
imp 3781 3783
imp 1032 3784
= 1229 8
= 3782 958
imp 3786 3787
imp 1032 3788
all 3789
= 3782 372
imp 3786 3791
imp 1051 3792
all 3793
all 3794
spec 1221 1 1222
spec 3795 57 3796
spec 3790 893 3797
spec 3785 128 3798
mp 1032 3799 1100
mp 3781 3800 1232
mp 3742 3780 3801
mp 3700 3740 3802
mp 3658 3698 3803
mp 3604 3656 3804
= 816 3601
+ 907 3607
= 807 3807
+ 3807 0
= 808 3809
imp 798 3810
imp 3808 3811
= 833 8
= 834 11
imp 2846 3814
imp 3813 3815
all 3816
= 860 8
+ 860 20
= 3819 11
imp 281 3820
imp 3818 3821
all 3822
all 3823
spec 351 816 688
spec 3824 113 3825
spec 3817 3601 3826
spec 3812 2627 3827
= 807 0
+ 890 911
+ 889 3830
+ 54 3831
+ 3832 1586
+ 3831 1585
= 3834 3600
+ 891 927
+ 890 3836
+ 3837 1595
= 3838 3607
+ 54 3837
+ 3840 1599
= 3841 3610
imp 3839 3842
imp 1288 3843
+ 892 950
+ 891 3845
+ 3846 1609
= 3847 8
+ 54 3846
+ 3849 1613
= 3850 1316
imp 3848 3851
imp 1288 3852
all 3853
+ 920 971
+ 892 3855
+ 3856 1624
= 3857 8
+ 54 3856
+ 3859 1628
= 3860 372
imp 3858 3861
imp 1321 3862
all 3863
all 3864
+ 943 2384
+ 920 3866
+ 3867 113
= 3868 8
+ 54 3867
+ 3870 1065
= 3871 372
imp 3869 3872
imp 1321 3873
all 3874
all 3875
all 3876
spec 1360 3831 1361
spec 3877 1585 3878
spec 3865 1 3879
spec 3854 3600 3880
spec 3844 0 3881
mp 1288 3882 1367
+ 3830 1584
= 3884 3599
+ 3836 1594
= 3886 3606
+ 61 3836
+ 3888 1661
= 3889 3661
imp 3887 3890
imp 1032 3891
+ 3845 1608
= 3893 8
+ 61 3845
+ 3895 1669
= 3896 958
imp 3894 3897
imp 1032 3898
all 3899
+ 3855 1623
= 3901 8
+ 61 3855
+ 3903 1678
= 3904 372
imp 3902 3905
imp 1051 3906
all 3907
all 3908
+ 3866 113
= 3910 8
+ 61 3866
+ 3912 1065
= 3913 372
imp 3911 3914
imp 1051 3915
all 3916
all 3917
all 3918
spec 1081 3830 1094
spec 3919 1584 3920
spec 3909 57 3921
spec 3900 3599 3922
spec 3892 8 3923
mp 1032 3924 1100
+ 911 1276
= 3926 3598
+ 927 1290
= 3928 3605
+ 61 927
+ 3930 1706
= 3931 3703
imp 3929 3932
imp 1032 3933
+ 950 1305
= 3935 8
+ 61 950
+ 3937 1714
= 3938 958
imp 3936 3939
imp 1032 3940
all 3941
+ 971 1323
= 3943 8
+ 61 971
+ 3945 1723
= 3946 372
imp 3944 3947
imp 1051 3948
all 3949
all 3950
+ 61 2384
+ 3952 1065
= 3953 372
imp 2472 3954
imp 1051 3955
all 3956
all 3957
all 3958
spec 1081 911 1094
spec 3959 1276 3960
spec 3951 57 3961
spec 3942 3598 3962
spec 3934 20 3963
mp 1032 3964 1100
+ 910 1275
= 3966 902
+ 926 1289
= 3968 921
+ 1153 1463
= 3970 3745
imp 3969 3971
imp 1288 3972
+ 949 1304
= 3974 8
+ 1162 1471
= 3976 1316
imp 3975 3977
imp 1288 3978
all 3979
+ 970 1322
= 3981 8
+ 1171 1480
= 3983 372
imp 3982 3984
imp 1321 3985
all 3986
all 3987
spec 3117 1275 3118
spec 3988 1 3989
spec 3980 902 3990
spec 3973 113 3991
mp 1288 3992 1367
+ 57 534
= 3994 893
+ 1197 1506
= 3996 1196
imp 3995 3997
imp 919 3998
= 3994 8
= 3996 958
imp 4000 4001
imp 919 4002
all 4003
= 3996 372
imp 4000 4005
imp 963 4006
all 4007
all 4008
spec 3565 534 3566
spec 4009 57 4010
spec 4004 893 4011
spec 3999 128 4012
mp 919 4013 1027
= 3994 0
spec 3574 534 3575
subst 4015 1504 893 1546 4016
mp 3995 4014 4017
mp 3967 3993 4018
mp 3927 3965 4019
mp 3885 3925 4020
mp 3835 3883 4021
= 815 3832
+ 907 3837
= 806 4024
+ 4024 0
= 807 4026
imp 1830 4027
imp 4025 4028
= 831 8
= 833 11
imp 1835 4031
imp 4030 4032
all 4033
= 858 8
+ 858 20
= 4036 11
imp 281 4037
imp 4035 4038
all 4039
all 4040
spec 351 815 688
spec 4041 767 4042
spec 4034 3832 4043
spec 4029 1586 4044
= 806 0
+ 889 1581
+ 54 4047
+ 2339 4048
+ 913 4047
= 4050 3831
+ 890 1592
+ 929 4052
= 4053 3837
+ 54 4052
+ 2352 4055
= 4056 3840
imp 4054 4057
imp 1288 4058
+ 891 1606
+ 952 4060
= 4061 8
+ 54 4060
+ 2363 4063
= 4064 1316
imp 4062 4065
imp 1288 4066
all 4067
+ 892 1621
+ 973 4069
= 4070 8
+ 54 4069
+ 2375 4072
= 4073 372
imp 4071 4074
imp 1321 4075
all 4076
all 4077
spec 2396 4047 2397
spec 4078 1 4079
spec 4068 3831 4080
spec 4059 0 4081
mp 1288 4082 1367
+ 912 1581
= 4084 3830
+ 928 1592
= 4086 3836
+ 61 1592
+ 1036 4088
= 4089 3888
imp 4087 4090
imp 919 4091
+ 951 1606
= 4093 8
+ 61 1606
+ 1045 4095
= 4096 958
imp 4094 4097
imp 919 4098
all 4099
+ 972 1621
= 4101 8
+ 61 1621
+ 1055 4103
= 4104 372
imp 4102 4105
imp 963 4106
all 4107
all 4108
spec 2438 1581 2439
spec 4109 57 4110
spec 4100 3830 4111
spec 4092 8 4112
mp 919 4113 1027
+ 1107 1705
= 4115 3930
imp 3071 4116
imp 919 4117
+ 1116 1713
= 4119 958
imp 3077 4120
imp 919 4121
all 4122
+ 1125 1722
= 4124 372
imp 3084 4125
imp 963 4126
all 4127
all 4128
spec 3508 1580 3509
spec 4129 57 4130
spec 4123 911 4131
spec 4118 20 4132
mp 919 4133 1027
mp 3069 4134 3124
mp 4085 4114 4135
mp 4051 4083 4136
= 21 4048
= 345 0
= 806 2568
imp 4139 4140
imp 2566 4141
= 365 0
= 831 11
imp 4143 4144
imp 2572 4145
all 4146
spec 2584 21 2585
spec 4147 2339 4148
spec 4142 4048 4149
mp 2564 4150 2621
+ 1583 2625
+ 1582 2624
= 4153 4047
+ 1593 2632
= 4155 4052
+ 1598 2636
= 4157 4055
imp 4156 4158
imp 1288 4159
+ 1607 2643
= 4161 8
+ 1612 2647
= 4163 1316
imp 4162 4164
imp 1288 4165
all 4166
+ 1622 2655
= 4168 8
+ 1627 2659
= 4170 372
imp 4169 4171
imp 1321 4172
all 4173
all 4174
spec 1649 2624 1650
spec 4175 1 4176
spec 4167 4047 4177
spec 4160 0 4178
mp 1288 4179 1367
+ 1581 2623
= 4181 1581
+ 1592 2631
= 4183 1592
+ 1660 2689
= 4185 4088
imp 4184 4186
imp 919 4187
+ 1606 2642
= 4189 8
+ 1668 2697
= 4191 958
imp 4190 4192
imp 919 4193
all 4194
+ 1621 2654
= 4196 8
+ 1677 2706
= 4198 372
imp 4197 4199
imp 963 4200
all 4201
all 4202
+ 1687 992
= 4204 372
imp 1686 4205
imp 963 4206
all 4207
all 4208
all 4209
spec 1008 1581 1021
spec 4210 2623 4211
spec 4203 57 4212
spec 4195 1581 4213
spec 4188 8 4214
mp 919 4215 1027
+ 1580 1580
= 4217 1580
+ 1591 1591
= 4219 1591
+ 1705 2734
= 4221 1705
imp 4220 4222
imp 1032 4223
+ 1605 1605
= 4225 8
+ 1713 2741
= 4227 958
imp 4226 4228
imp 1032 4229
all 4230
+ 1620 1620
= 4232 8
+ 1722 2749
= 4234 372
imp 4233 4235
imp 1051 4236
all 4237
all 4238
spec 1739 1580 1740
spec 4239 57 4240
spec 4231 1580 4241
spec 4224 20 4242
mp 1032 4243 1100
+ 1750 1750
= 4245 1750
imp 2773 4246
imp 1288 4247
+ 1757 1757
= 4249 1316
imp 2779 4250
imp 1288 4251
all 4252
+ 1765 1765
= 4254 372
imp 2786 4255
imp 1321 4256
all 4257
all 4258
spec 1781 1579 1782
spec 4259 1 4260
spec 4253 1579 4261
spec 4248 113 4262
mp 1288 4263 1367
mp 2771 4264 2833
mp 4218 4244 4265
mp 4182 4216 4266
mp 4154 4180 4267
= 345 1831
imp 281 4269
imp 1829 4270
= 365 11
imp 632 4272
imp 625 4273
all 4274
spec 1846 8 1847
spec 4275 1583 4276
spec 4271 2625 4277
mp 1827 4278 1926
mp 2839 4279 2908
subst 4139 4152 4048 4268 4280
mp 4138 4151 4281
subst 4046 4049 3832 4137 4282
mp 4023 4045 4283
mp 1826 4284 2332
subst 3829 3833 3601 4022 4285
mp 3806 3828 4286
mp 2838 4287 2972
subst 3584 3602 906 3805 4288
mp 3583 3597 4289
subst 3421 3422 3178 3582 4290
spec 353 817 688
subst 3418 3419 3178 4291 4292
mp 3394 3417 4293
mp 3128 4294 3168
subst 888 3179 899 3393 4295
subst 888 899 879 3177 4296
mp 885 886 4297
intro 4298
mp 830 883 4299
+ 820 0
= 4301 807
imp 4302 95
all 4303
imp 4304 95
+ 840 0
= 4306 833
imp 4307 95
all 4308
imp 4309 95
+ 833 8
= 846 4311
imp 4312 95
all 4313
imp 4314 95
imp 178 4315
imp 4310 4316
+ 1262 0
= 4318 860
imp 4319 95
all 4320
imp 4321 95
+ 1264 0
+ 860 8
= 4323 4324
imp 4325 95
all 4326
imp 4327 95
imp 109 4328
imp 4322 4329
all 4330
+ 362 565
s 589
+ 4332 4333
+ 4334 0
= 4335 113
imp 4336 95
all 4337
imp 4338 95
+ 4334 20
+ 4340 0
= 4341 136
imp 4342 95
all 4343
imp 4344 95
imp 109 4345
imp 4339 4346
all 4347
all 4348
spec 145 878 688
spec 4349 816 4350
spec 4331 185 4351
spec 4317 113 4352
+ 819 0
= 4354 806
imp 4355 95
all 4356
imp 4357 95
+ 837 0
= 4359 831
imp 4360 95
all 4361
imp 4362 95
+ 839 0
= 4364 8
imp 4365 95
all 4366
imp 4367 95
+ 831 8
= 4306 4369
imp 4370 95
all 4371
imp 4372 95
imp 4368 4373
imp 4363 4374
+ 1259 0
= 4376 858
imp 4377 95
all 4378
imp 4379 95
+ 1568 0
+ 858 8
= 4381 4382
imp 4383 95
all 4384
imp 4385 95
imp 109 4386
imp 4380 4387
all 4388
+ 4332 0
= 4390 113
imp 4391 95
all 4392
imp 4393 95
+ 4332 20
+ 4395 0
= 4396 136
imp 4397 95
all 4398
imp 4399 95
imp 109 4400
imp 4394 4401
all 4402
all 4403
spec 145 875 688
spec 4404 815 4405
spec 4389 877 4406
spec 4375 767 4407
+ 769 0
= 4409 345
imp 4410 95
all 4411
imp 4412 95
= 129 57
imp 4414 95
all 4415
imp 4416 95
+ 832 0
= 4418 8
imp 4419 95
all 4420
imp 4421 95
= 4359 2982
imp 4423 95
all 4424
imp 4425 95
imp 4422 4426
imp 4417 4427
= 644 57
imp 4429 95
all 4430
imp 4431 95
+ 1841 0
= 4433 2982
imp 4434 95
all 4435
imp 4436 95
imp 109 4437
imp 4432 4438
all 4439
= 639 113
imp 4441 95
all 4442
imp 4443 95
+ 362 20
+ 4445 0
= 4446 136
imp 4447 95
all 4448
imp 4449 95
imp 109 4450
imp 4444 4451
all 4452
all 4453
spec 145 20 688
spec 4454 57 4455
spec 4440 767 4456
spec 4428 21 4457
mp 656 4458 688
= 767 21
imp 1830 4422
spec 111 767 688
spec 4461 21 4462
= 0 345
refl 21
law 4465
subst 4464 21 767 688 4466
mp 4460 4463 4467
mp 4413 4459 4468
mp 4358 4408 4469
mp 773 4470 688
mp 4305 4353 4471
mp 449 4472 688
mp 826 4300 4473
mp 814 818 4474
intro 4475
mp 803 805 4476
mp 789 802 4477
= 236 8
imp 4479 95
all 4480
imp 4481 95
imp 4482 95
= 548 8
imp 4484 95
all 4485
imp 4486 95
imp 4487 95
imp 4488 797
spec 343 113 688
spec 4489 0 4490
s 2862
+ 4492 0
= 4493 2862
imp 4494 95
all 4495
imp 4496 95
spec 173 5 688
+ 8 235
+ 4499 0
= 4500 2862
imp 4501 95
all 4502
imp 4503 95
= 4493 4499
imp 4505 95
all 4506
imp 4507 95
s 1853
+ 4509 0
+ 20 238
= 4510 4511
imp 4512 95
all 4513
imp 4514 95
+ 4511 0
= 4516 8
imp 4517 95
all 4518
imp 4519 95
= 4510 8
imp 4521 95
all 4522
imp 4523 95
imp 4520 4524
imp 4515 4525
s 1805
+ 4527 0
= 4528 20
imp 4529 95
all 4530
imp 4531 95
= 4528 8
imp 4533 95
all 4534
imp 4535 95
imp 109 4536
imp 4532 4537
all 4538
+ 0 258
s 5
spec 126 4541 688
spec 4539 4540 4542
spec 4526 5 4543
+ 4541 113
= 4545 4540
spec 4506 113 688
+ 4492 128
= 4548 0
+ 907 1281
+ 61 4550
= 0 4499
= 4499 0
+ 54 4550
+ 2985 4554
+ 2984 4550
= 4556 4550
+ 355 1294
+ 2989 4558
= 4559 4558
+ 54 4558
+ 2992 4561
+ 61 4558
= 4562 4563
imp 4560 4564
imp 1032 4565
+ 908 1309
+ 2997 4567
= 4568 8
+ 54 4567
+ 3000 4570
= 4571 958
imp 4569 4572
imp 1032 4573
all 4574
+ 909 1327
+ 3006 4576
= 4577 8
+ 54 4576
+ 3009 4579
= 4580 372
imp 4578 4581
imp 1051 4582
all 4583
all 4584
+ 925 2667
+ 4586 113
= 4587 8
+ 61 4586
+ 4589 1065
= 4590 372
imp 4588 4591
imp 1051 4592
all 4593
all 4594
all 4595
spec 1081 2984 1094
spec 4596 4550 4597
spec 4585 57 4598
spec 4575 4550 4599
spec 4566 0 4600
mp 1032 4601 1100
+ 2623 1281
= 4603 1281
+ 2631 1294
= 4605 1294
+ 54 1294
+ 3033 4607
= 4608 4607
imp 4606 4609
imp 1288 4610
+ 2642 1309
= 4612 8
+ 54 1309
+ 3040 4614
= 4615 1316
imp 4613 4616
imp 1288 4617
all 4618
+ 2654 1327
= 4620 8
+ 54 1327
+ 3048 4622
= 4623 372
imp 4621 4624
imp 1321 4625
all 4626
all 4627
+ 54 2667
+ 4629 1065
= 4630 372
imp 2715 4631
imp 1321 4632
all 4633
all 4634
all 4635
spec 1360 2623 1361
spec 4636 1281 4637
spec 4628 1 4638
spec 4619 1281 4639
spec 4611 8 4640
mp 1288 4641 1367
+ 1580 1280
= 4643 1280
+ 1591 1293
= 4645 1293
+ 2734 1419
= 4647 1419
imp 4646 4648
imp 1288 4649
+ 1605 1308
= 4651 8
+ 2741 1427
= 4653 1316
imp 4652 4654
imp 1288 4655
all 4656
+ 1620 1326
= 4658 8
+ 2749 1436
= 4660 372
imp 4659 4661
imp 1321 4662
all 4663
all 4664
spec 2763 1280 2764
spec 4665 1 4666
spec 4657 1280 4667
spec 4650 20 4668
mp 1288 4669 1367
+ 1579 910
= 4671 910
+ 1590 926
= 4673 926
+ 1750 1464
= 4675 1464
imp 4674 4676
imp 919 4677
+ 1604 949
= 4679 8
+ 1757 1472
= 4681 958
imp 4680 4682
imp 919 4683
all 4684
+ 1619 970
= 4686 8
+ 1765 1481
= 4688 372
imp 4687 4689
imp 963 4690
all 4691
all 4692
spec 2799 910 2800
spec 4693 57 4694
spec 4685 910 4695
spec 4678 113 4696
mp 919 4697 1027
+ 1790 1197
= 4699 1197
imp 919 4700
imp 1288 4701
= 918 8
= 4699 1316
imp 4703 4704
imp 1288 4705
all 4706
= 4699 372
imp 4703 4708
imp 1321 4709
all 4710
all 4711
spec 2826 57 2827
spec 4712 1 4713
spec 4707 57 4714
spec 4702 128 4715
mp 1288 4716 1367
mp 919 4717 1027
mp 4672 4698 4718
mp 4644 4670 4719
mp 4604 4642 4720
mp 4557 4602 4721
= 258 4554
= 8 3136
= 235 0
+ 3136 0
= 4499 4726
imp 4725 4727
imp 4724 4728
= 238 0
= 4511 11
imp 4730 4731
imp 40 4732
all 4733
spec 351 0 688
spec 350 258 4735
spec 4734 2985 4736
spec 4729 4554 4737
mp 3128 4738 3168
+ 57 128
= 4740 0
+ 2339 2627
+ 913 2626
= 4743 4550
+ 929 2633
= 4745 4558
+ 2352 2637
= 4747 4561
imp 4746 4748
imp 1288 4749
+ 952 2644
= 4751 8
+ 2363 2648
= 4753 1316
imp 4752 4754
imp 1288 4755
all 4756
+ 973 2656
= 4758 8
+ 2375 2660
= 4760 372
imp 4759 4761
imp 1321 4762
all 4763
all 4764
spec 2396 2626 2397
spec 4765 1 4766
spec 4757 4550 4767
spec 4750 0 4768
mp 1288 4769 1367
+ 1036 2690
= 4771 4607
imp 2406 4772
imp 1288 4773
+ 1045 2698
= 4775 1316
imp 2413 4776
imp 1288 4777
all 4778
+ 1055 2707
= 4780 372
imp 2421 4781
imp 1321 4782
all 4783
all 4784
spec 3061 2341 3062
spec 4785 1 4786
spec 4779 1281 4787
spec 4774 8 4788
mp 1288 4789 1367
mp 2404 4790 2560
mp 4744 4770 4791
= 4740 2568
imp 798 4793
imp 2566 4794
= 1082 11
imp 2846 4796
imp 2572 4797
all 4798
spec 2584 113 2585
spec 4799 2339 4800
spec 4795 2627 4801
mp 2564 4802 2621
mp 2838 4803 2972
subst 4741 4742 4554 4792 4804
spec 353 113 688
subst 4725 2543 4554 4805 4806
mp 4723 4739 4807
subst 4553 4555 4551 4722 4808
refl 4540
law 4810
subst 4552 4540 4551 4809 4811
+ 914 2627
+ 937 2637
= 4814 4563
imp 4746 4815
imp 1032 4816
+ 956 2648
= 4818 958
imp 4752 4819
imp 1032 4820
all 4821
+ 977 2660
= 4823 372
imp 4759 4824
imp 1051 4825
all 4826
all 4827
+ 61 2386
+ 4829 1065
= 4830 372
imp 2388 4831
imp 1051 4832
all 4833
all 4834
all 4835
spec 1081 913 1094
spec 4836 2626 4837
spec 4828 57 4838
spec 4822 4550 4839
spec 4817 0 4840
mp 1032 4841 1100
mp 4744 4842 4791
= 4541 914
+ 889 929
= 4492 4845
+ 4845 0
= 4548 4847
imp 798 4848
imp 4846 4849
= 4509 8
+ 4509 237
= 4852 11
imp 2846 4853
imp 4851 4854
all 4855
= 4527 8
+ 4527 20
= 4858 11
imp 281 4859
imp 4857 4860
all 4861
all 4862
spec 351 4541 688
spec 4863 113 4864
spec 4856 914 4865
spec 4850 2627 4866
= 4492 0
+ 57 5
+ 57 2862
= 4870 0
= 5 2985
= 2862 0
= 4870 2568
imp 4873 4874
imp 2566 4875
= 1853 0
+ 57 1853
= 4878 11
imp 4877 4879
imp 2572 4880
all 4881
spec 2584 5 2585
spec 4882 2339 4883
spec 4876 2985 4884
mp 2564 4885 2621
+ 54 2984
+ 4887 2985
+ 2984 2984
= 4889 2984
+ 2989 2989
= 4891 2989
+ 54 2989
+ 4893 2992
= 4894 2992
imp 4892 4895
imp 919 4896
+ 2997 2997
= 4898 8
+ 54 2997
+ 4900 3000
= 4901 958
imp 4899 4902
imp 919 4903
all 4904
+ 3006 3006
= 4906 8
+ 54 3006
+ 4908 3009
= 4909 372
imp 4907 4910
imp 963 4911
all 4912
all 4913
+ 54 4586
+ 4915 992
= 4916 372
imp 4588 4917
imp 963 4918
all 4919
all 4920
all 4921
spec 1008 2984 1021
spec 4922 2984 4923
spec 4914 57 4924
spec 4905 2984 4925
spec 4897 0 4926
mp 919 4927 1027
+ 2623 2623
= 4929 2623
+ 2631 2631
= 4931 2631
+ 3033 3033
= 4933 3033
imp 4932 4934
imp 1288 4935
+ 2642 2642
= 4937 8
+ 3040 3040
= 4939 1316
imp 4938 4940
imp 1288 4941
all 4942
+ 2654 2654
= 4944 8
+ 3048 3048
= 4946 372
imp 4945 4947
imp 1321 4948
all 4949
all 4950
spec 4636 2623 4637
spec 4951 1 4952
spec 4943 2623 4953
spec 4936 8 4954
mp 1288 4955 1367
+ 2734 2734
= 4957 2734
imp 4220 4958
imp 1288 4959
+ 2741 2741
= 4961 1316
imp 4226 4962
imp 1288 4963
all 4964
+ 2749 2749
= 4966 372
imp 4233 4967
imp 1321 4968
all 4969
all 4970
spec 2763 1580 2764
spec 4971 1 4972
spec 4965 1580 4973
spec 4960 20 4974
mp 1288 4975 1367
mp 4218 4976 4265
mp 4930 4956 4977
mp 4890 4928 4978
= 1 4887
+ 907 2989
= 1 4981
+ 4981 0
= 2862 4983
imp 105 4984
imp 4982 4985
= 1 8
= 1853 11
imp 281 4988
imp 4987 4989
all 4990
all 4991
spec 351 1 688
spec 4992 0 4993
spec 4991 4887 4994
spec 4986 2985 4995
= 1 2984
= 1 0
= 1 2278
imp 4998 4999
spec 359 1 2281
spec 5000 2984 5001
= 1 2623
= 1 356
imp 4998 5004
spec 2290 1 2291
spec 5005 2623 5006
= 1 1580
= 1 2287
imp 4998 5009
spec 2300 1 2301
spec 5010 1580 5011
= 1 1579
= 1 2297
imp 4998 5014
spec 2310 1 2311
spec 5015 1579 5016
= 1 1
= 1 2307
imp 4998 5019
spec 2320 1 2321
spec 5020 1 5021
refl 1
law 5023
mp 5018 5022 5024
mp 5013 5017 5025
mp 5008 5012 5026
mp 5003 5007 5027
mp 4997 5002 5028
mp 4980 4996 5029
mp 3128 5030 3168
subst 4873 4888 2985 4979 5031
mp 4872 4886 5032
subst 4871 2986 914 3127 5033
spec 353 5 688
subst 4868 4869 914 5034 5035
mp 4844 4867 5036
mp 2838 5037 2972
subst 4549 4813 4551 4843 5038
subst 4549 4551 4540 4812 5039
mp 4546 4547 5040
intro 5041
mp 4508 4544 5042
= 28 1
imp 5044 95
all 5045
imp 5046 95
= 4516 2862
imp 5048 95
all 5049
imp 5050 95
imp 4487 5051
imp 5047 5052
= 114 1
imp 5054 95
all 5055
imp 5056 95
+ 345 0
= 5058 2862
imp 5059 95
all 5060
imp 5061 95
imp 109 5062
imp 5057 5063
all 5064
spec 145 0 688
spec 144 1 5066
spec 5065 258 5067
spec 5053 0 5068
mp 664 5069 688
mp 4482 5070 688
mp 4504 5043 5071
mp 4497 4498 5072
intro 5073
mp 4483 4491 5074
mp 785 4478 5075
intro 5076
intro 5077
intro 5078
intro 5079
gen 5080
gen 5081
gen 5082
gen 5083
gen 5084
spec 781 564 5085
spec 766 540 5086
spec 749 362 5087
spec 732 237 5088
spec 710 113 5089
mp 638 5090 688
mp 652 5091 688
mp 566 5092 688
mp 674 5093 688
intro 5094
+ 701 0
= 5096 8
imp 5097 95
all 5098
imp 5099 95
imp 5100 95
= 10 701
imp 5102 95
all 5103
imp 5104 95
imp 5101 5105
spec 233 565 688
spec 5106 589 5107
mp 689 5108 688
mp 674 5095 5109
mp 679 688 5110
intro 5111
= 559 701
imp 5113 95
all 5114
imp 5115 95
s 533
+ 5117 0
= 5118 362
imp 5119 95
all 5120
imp 5121 95
= 564 128
imp 2846 5123
imp 584 5124
imp 5122 5125
imp 5116 5126
= 690 722
imp 5128 95
all 5129
imp 5130 95
s 700
+ 5132 0
= 5133 540
imp 5134 95
all 5135
imp 5136 95
= 5096 697
= 362 0
= 533 8
imp 5139 5140
imp 5138 5141
imp 5137 5142
imp 5131 5143
all 5144
= 711 738
imp 5146 95
all 5147
imp 5148 95
s 721
+ 5150 0
= 5151 113
imp 5152 95
all 5153
imp 5154 95
+ 722 0
+ 564 700
= 5156 5157
= 700 8
imp 281 5159
imp 5158 5160
imp 5155 5161
imp 5149 5162
all 5163
all 5164
= 129 755
imp 5166 95
all 5167
imp 5168 95
s 737
+ 5170 0
= 5171 113
imp 5172 95
all 5173
imp 5174 95
+ 738 0
+ 113 721
= 5176 5177
= 721 8
imp 281 5179
imp 5178 5180
imp 5175 5181
imp 5169 5182
all 5183
all 5184
all 5185
v n14
+ 5187 534
= 129 5188
imp 5189 95
all 5190
imp 5191 95
= 548 113
imp 5193 95
all 5194
imp 5195 95
+ 755 0
+ 113 128
= 5197 5198
imp 281 625
imp 5199 5200
imp 5196 5201
imp 5192 5202
all 5203
all 5204
all 5205
all 5206
= 129 832
imp 5208 95
all 5209
imp 5210 95
= 4409 5198
imp 5212 5200
imp 5196 5213
imp 5211 5214
all 5215
all 5216
all 5217
all 5218
all 5219
= 28 237
imp 5221 95
all 5222
imp 5223 95
= 644 20
imp 5225 95
all 5226
imp 5227 95
= 639 8
imp 5229 95
all 5230
imp 5231 95
= 11 362
imp 5233 95
all 5234
imp 5235 95
imp 5236 2846
imp 5232 5237
spec 206 128 688
spec 5238 8 5239
= 161 237
imp 5241 95
all 5242
imp 5243 95
imp 5244 95
= 259 8
imp 5246 95
all 5247
imp 5248 95
imp 5249 95
imp 5250 510
spec 343 8 688
spec 5251 128 5252
+ 832 113
+ 128 237
+ 5254 5255
+ 5256 8
s 5257
+ 5258 0
= 5259 5257
imp 5260 95
all 5261
imp 5262 95
+ 769 20
+ 5264 5198
+ 5265 0
spec 173 5266 688
+ 128 238
+ 832 8
+ 5268 5269
+ 5270 113
+ 5271 0
= 5272 5257
imp 5273 95
all 5274
imp 5275 95
= 5259 5271
imp 5277 95
all 5278
imp 5279 95
+ 859 128
+ 237 362
+ 5281 5282
+ 5283 20
s 5284
+ 5285 0
s 362
+ 237 5287
+ 859 20
+ 5288 5289
+ 5290 128
= 5286 5291
imp 5292 95
all 5293
imp 5294 95
+ 5291 0
= 5296 8
imp 5297 95
all 5298
imp 5299 95
= 5286 8
imp 5301 95
all 5302
imp 5303 95
imp 5300 5304
imp 5295 5305
+ 565 237
+ 362 540
+ 5307 5308
+ 5309 113
s 5310
+ 5311 0
= 5312 20
imp 5313 95
all 5314
imp 5315 95
= 5312 8
imp 5317 95
all 5318
imp 5319 95
imp 109 5320
imp 5316 5321
all 5322
+ 113 235
+ 5324 4409
+ 5325 20
s 5266
spec 126 5327 688
spec 5323 5326 5328
spec 5306 5266 5329
+ 5327 1
= 5331 5326
spec 5278 1 688
+ 5258 1
= 5334 0
+ 61 1246
= 0 5271
= 5271 0
+ 355 923
+ 907 5339
+ 61 5340
+ 54 2840
+ 5341 5342
+ 5340 2840
= 5344 1246
+ 908 946
+ 355 5346
+ 355 2643
+ 5347 5348
+ 355 947
= 5349 5350
+ 61 5347
+ 54 5348
+ 5352 5353
+ 61 5350
= 5354 5355
imp 5351 5356
imp 1032 5357
+ 909 967
+ 908 5359
+ 908 2655
+ 5360 5361
= 5362 8
+ 61 5360
+ 54 5361
+ 5364 5365
= 5366 958
imp 5363 5367
imp 1032 5368
all 5369
+ 925 987
+ 909 5371
+ 909 2668
+ 5372 5373
= 5374 8
+ 61 5372
+ 54 5373
+ 5376 5377
= 5378 372
imp 5375 5379
imp 1051 5380
all 5381
all 5382
* 57 533
+ 5384 893
+ 984 5385
+ 964 5386
+ 948 5387
+ 925 5388
+ 5389 113
= 5390 8
+ 61 5389
+ 5392 1065
= 5393 372
imp 5391 5394
imp 1051 5395
all 5396
all 5397
all 5398
spec 1081 5340 1094
spec 5399 2840 5400
spec 5383 57 5401
spec 5370 1246 5402
spec 5358 0 5403
mp 1032 5404 1100
+ 5339 2632
= 5406 924
+ 5346 2643
= 5408 947
+ 54 5346
+ 5410 2647
= 5411 955
imp 5409 5412
imp 1288 5413
+ 5359 2655
= 5415 8
+ 54 5359
+ 5417 2659
= 5418 1316
imp 5416 5419
imp 1288 5420
all 5421
+ 5371 2668
= 5423 8
+ 54 5371
+ 5425 2671
= 5426 372
imp 5424 5427
imp 1321 5428
all 5429
all 5430
+ 5388 113
= 5432 8
+ 54 5388
+ 5434 1065
= 5435 372
imp 5433 5436
imp 1321 5437
all 5438
all 5439
all 5440
spec 1360 5339 1361
spec 5441 2632 5442
spec 5431 1 5443
spec 5422 924 5444
spec 5414 8 5445
mp 1288 5446 1367
+ 923 2631
= 5448 923
+ 946 2642
= 5450 946
+ 54 946
+ 5452 2697
= 5453 1044
imp 5451 5454
imp 919 5455
+ 967 2654
= 5457 8
+ 54 967
+ 5459 2706
= 5460 958
imp 5458 5461
imp 919 5462
all 5463
+ 987 2667
= 5465 8
+ 54 987
+ 5467 2716
= 5468 372
imp 5466 5469
imp 963 5470
all 5471
all 5472
+ 5387 113
= 5474 8
+ 54 5387
+ 5476 992
= 5477 372
imp 5475 5478
imp 963 5479
all 5480
all 5481
all 5482
spec 1008 923 1021
spec 5483 2631 5484
spec 5473 57 5485
spec 5464 923 5486
spec 5456 20 5487
mp 919 5488 1027
+ 922 1591
= 5490 922
+ 945 1605
= 5492 945
+ 1115 2741
= 5494 1115
imp 5493 5495
imp 1032 5496
+ 966 1620
= 5498 8
+ 1124 2749
= 5500 958
imp 5499 5501
imp 1032 5502
all 5503
+ 986 1637
= 5505 8
+ 1134 2756
= 5507 372
imp 5506 5508
imp 1051 5509
all 5510
all 5511
+ 5386 113
= 5513 8
+ 61 5386
+ 5515 1065
= 5516 372
imp 5514 5517
imp 1051 5518
all 5519
all 5520
all 5521
spec 1081 922 1094
spec 5522 1591 5523
spec 5512 57 5524
spec 5504 922 5525
spec 5497 113 5526
mp 1032 5527 1100
= 3750 944
+ 1161 1757
= 5530 1161
imp 5529 5531
imp 1032 5532
+ 1170 1765
= 5534 958
imp 3759 5535
imp 1032 5536
all 5537
+ 985 1636
= 5539 8
+ 1180 1774
= 5541 372
imp 5540 5542
imp 1051 5543
all 5544
all 5545
+ 5385 113
= 5547 8
+ 61 5385
+ 5549 1065
= 5550 372
imp 5548 5551
imp 1051 5552
all 5553
all 5554
all 5555
spec 1081 921 1094
spec 5556 1590 5557
spec 5546 57 5558
spec 5538 921 5559
spec 5533 128 5560
mp 1032 5561 1100
spec 3785 237 3798
mp 1032 5563 1100
mp 3781 5564 1232
mp 3744 5562 5565
mp 5491 5528 5566
mp 5449 5489 5567
mp 5407 5447 5568
mp 5345 5405 5569
= 20 5342
= 5325 5341
+ 889 5347
= 5270 5573
+ 5573 0
= 5271 5575
imp 632 5576
imp 5574 5577
= 5290 8
= 5291 11
imp 798 5580
imp 5579 5581
all 5582
+ 362 541
+ 565 113
+ 5584 5585
= 5586 8
+ 5586 20
= 5588 11
imp 281 5589
imp 5587 5590
all 5591
all 5592
spec 351 5325 688
spec 5593 20 5594
spec 5583 5341 5595
spec 5578 5342 5596
= 5270 0
+ 891 1293
+ 355 5599
+ 907 5600
+ 54 5601
+ 907 1595
+ 61 5603
+ 5602 5604
+ 5601 5603
= 5606 5340
+ 892 1308
+ 908 5608
+ 355 5609
+ 355 1609
+ 5610 5611
= 5612 5347
+ 54 5610
+ 61 5611
+ 5614 5615
= 5616 5352
imp 5613 5617
imp 919 5618
+ 920 1326
+ 909 5620
+ 908 5621
+ 908 1624
+ 5622 5623
= 5624 8
+ 54 5622
+ 61 5623
+ 5626 5627
= 5628 958
imp 5625 5629
imp 919 5630
all 5631
+ 964 2383
+ 943 5633
+ 925 5634
+ 909 5635
+ 948 1340
+ 925 5637
+ 909 5638
+ 5636 5639
= 5640 8
+ 54 5636
+ 61 5639
+ 5642 5643
= 5644 372
imp 5641 5645
imp 963 5646
all 5647
all 5648
* 1 533
+ 5650 57
+ 984 5651
+ 964 5652
+ 948 5653
+ 925 5654
+ 5655 113
= 5656 8
+ 54 5655
+ 5658 992
= 5659 372
imp 5657 5660
imp 963 5661
all 5662
all 5663
all 5664
spec 1008 5601 1021
spec 5665 5603 5666
spec 5649 57 5667
spec 5632 5340 5668
spec 5619 0 5669
mp 919 5670 1027
+ 5600 1595
= 5672 5339
+ 5609 1609
= 5674 5346
+ 54 5609
+ 5676 1613
= 5677 5410
imp 5675 5678
imp 1288 5679
+ 5621 1624
= 5681 8
+ 54 5621
+ 5683 1628
= 5684 1316
imp 5682 5685
imp 1288 5686
all 5687
+ 5635 5638
= 5689 8
+ 54 5635
+ 54 5638
+ 5691 5692
= 5693 372
imp 5690 5694
imp 1321 5695
all 5696
all 5697
+ 5654 113
= 5699 8
+ 54 5654
+ 5701 1065
= 5702 372
imp 5700 5703
imp 1321 5704
all 5705
all 5706
all 5707
spec 1360 5600 1361
spec 5708 1595 5709
spec 5698 1 5710
spec 5688 5339 5711
spec 5680 8 5712
mp 1288 5713 1367
+ 5599 1594
= 5715 923
+ 5608 1608
= 5717 946
+ 54 5608
+ 5719 1669
= 5720 5452
imp 5718 5721
imp 1288 5722
+ 5620 1623
= 5724 8
+ 54 5620
+ 5726 1678
= 5727 1316
imp 5725 5728
imp 1288 5729
all 5730
+ 5634 5637
= 5732 8
+ 54 5634
+ 54 5637
+ 5734 5735
= 5736 372
imp 5733 5737
imp 1321 5738
all 5739
all 5740
+ 5653 113
= 5742 8
+ 54 5653
+ 5744 1065
= 5745 372
imp 5743 5746
imp 1321 5747
all 5748
all 5749
all 5750
spec 1360 5599 1361
spec 5751 1594 5752
spec 5741 1 5753
spec 5731 923 5754
spec 5723 20 5755
mp 1288 5756 1367
+ 1293 1290
= 5758 922
+ 1308 1305
= 5760 945
+ 61 1308
+ 5762 1714
= 5763 1115
imp 5761 5764
imp 1032 5765
+ 1326 1323
= 5767 8
+ 61 1326
+ 5769 1723
= 5770 958
imp 5768 5771
imp 1032 5772
all 5773
+ 5633 1340
= 5775 8
+ 61 5633
+ 54 1340
+ 5777 5778
= 5779 372
imp 5776 5780
imp 1051 5781
all 5782
all 5783
+ 5652 113
= 5785 8
+ 61 5652
+ 5787 1065
= 5788 372
imp 5786 5789
imp 1051 5790
all 5791
all 5792
all 5793
spec 1081 1293 1094
spec 5794 1290 5795
spec 5784 57 5796
spec 5774 922 5797
spec 5766 113 5798
mp 1032 5799 1100
= 3974 944
+ 1472 1471
= 5802 1161
imp 5801 5803
imp 1032 5804
+ 1481 1480
= 5806 958
imp 3982 5807
imp 1032 5808
all 5809
+ 2383 1339
= 5811 8
+ 61 2383
+ 5813 1490
= 5814 372
imp 5812 5815
imp 1051 5816
all 5817
all 5818
+ 5651 113
= 5820 8
+ 61 5651
+ 5822 1065
= 5823 372
imp 5821 5824
imp 1051 5825
all 5826
all 5827
all 5828
spec 1081 926 1094
spec 5829 1289 5830
spec 5819 57 5831
spec 5810 921 5832
spec 5805 128 5833
mp 1032 5834 1100
spec 3999 237 4012
mp 919 5836 1027
mp 3995 5837 4017
mp 3969 5835 5838
mp 5759 5800 5839
mp 5716 5757 5840
mp 5673 5714 5841
mp 5607 5671 5842
= 4409 5604
= 5324 5602
+ 907 5610
= 5268 5846
= 5269 0
+ 5846 0
= 5270 5849
imp 5848 5850
imp 5847 5851
= 5288 8
= 5289 0
= 5290 11
imp 5854 5855
imp 5853 5856
all 5857
= 5584 8
+ 5584 20
= 5860 11
imp 281 5861
imp 5859 5862
all 5863
all 5864
spec 351 5324 688
spec 5865 4409 5866
spec 5858 5602 5867
spec 5852 5604 5868
= 5268 0
+ 54 1828
+ 907 4558
+ 54 5872
+ 5871 5873
+ 1828 5872
= 5875 5601
+ 355 1607
+ 355 4567
+ 5877 5878
= 5879 5610
+ 54 5877
+ 54 5878
+ 5881 5882
= 5883 5614
imp 5880 5884
imp 1288 5885
+ 908 1622
+ 908 4576
+ 5887 5888
= 5889 8
+ 54 5887
+ 54 5888
+ 5891 5892
= 5893 1316
imp 5890 5894
imp 1288 5895
all 5896
+ 909 1639
+ 948 5633
+ 925 5899
+ 909 5900
+ 5898 5901
= 5902 8
+ 54 5898
+ 54 5901
+ 5904 5905
= 5906 372
imp 5903 5907
imp 1321 5908
all 5909
all 5910
+ 5650 1
+ 1635 5912
+ 964 5913
+ 948 5914
+ 925 5915
+ 5916 113
= 5917 8
+ 54 5916
+ 5919 1065
= 5920 372
imp 5918 5921
imp 1321 5922
all 5923
all 5924
all 5925
spec 1360 1828 1361
spec 5926 5872 5927
spec 5911 1 5928
spec 5897 5601 5929
spec 5886 0 5930
mp 1288 5931 1367
+ 1593 4558
= 5933 5600
+ 1607 4567
= 5935 5609
+ 1612 4570
= 5937 5676
imp 5936 5938
imp 1288 5939
+ 1622 4576
= 5941 8
+ 1627 4579
= 5943 1316
imp 5942 5944
imp 1288 5945
all 5946
+ 1639 5900
= 5948 8
+ 54 5900
+ 1642 5950
= 5951 372
imp 5949 5952
imp 1321 5953
all 5954
all 5955
+ 5915 113
= 5957 8
+ 54 5915
+ 5959 1065
= 5960 372
imp 5958 5961
imp 1321 5962
all 5963
all 5964
all 5965
spec 1360 1593 1361
spec 5966 4558 5967
spec 5956 1 5968
spec 5947 5600 5969
spec 5940 8 5970
mp 1288 5971 1367
+ 1592 1294
= 5973 5599
+ 1606 1309
= 5975 5608
+ 1668 4614
= 5977 5719
imp 5976 5978
imp 1288 5979
+ 1621 1327
= 5981 8
+ 1677 4622
= 5983 1316
imp 5982 5984
imp 1288 5985
all 5986
+ 1638 5899
= 5988 8
+ 54 5899
+ 1687 5990
= 5991 372
imp 5989 5992
imp 1321 5993
all 5994
all 5995
+ 5914 113
= 5997 8
+ 54 5914
+ 5999 1065
= 6000 372
imp 5998 6001
imp 1321 6002
all 6003
all 6004
all 6005
spec 1360 1592 1361
spec 6006 1294 6007
spec 5996 1 6008
spec 5987 5599 6009
spec 5980 20 6010
mp 1288 6011 1367
= 4651 1308
+ 1713 1427
= 6014 5762
imp 6013 6015
imp 1032 6016
+ 1722 1436
= 6018 958
imp 4659 6019
imp 1032 6020
all 6021
+ 1637 5633
= 6023 8
+ 54 5633
+ 1732 6025
= 6026 372
imp 6024 6027
imp 1051 6028
all 6029
all 6030
+ 5913 113
= 6032 8
+ 61 5913
+ 6034 1065
= 6035 372
imp 6033 6036
imp 1051 6037
all 6038
all 6039
all 6040
spec 1081 1591 1094
spec 6041 1293 6042
spec 6031 57 6043
spec 6022 1293 6044
spec 6017 113 6045
mp 1032 6046 1100
= 4679 949
= 4681 1472
imp 6048 6049
imp 919 6050
= 4688 958
imp 4687 6052
imp 919 6053
all 6054
+ 1636 2383
= 6056 8
+ 1774 5813
= 6058 372
imp 6057 6059
imp 963 6060
all 6061
all 6062
+ 5912 113
= 6064 8
+ 54 5912
+ 6066 992
= 6067 372
imp 6065 6068
imp 963 6069
all 6070
all 6071
all 6072
spec 1008 1590 1021
spec 6073 926 6074
spec 6063 57 6075
spec 6055 926 6076
spec 6051 128 6077
mp 919 6078 1027
spec 4702 237 4715
mp 1288 6080 1367
mp 919 6081 1027
mp 4674 6079 6082
mp 4646 6047 6083
mp 5974 6012 6084
mp 5934 5972 6085
mp 5876 5932 6086
= 235 5873
= 113 5871
+ 907 5877
= 128 6090
+ 6090 0
= 5268 6092
imp 4730 6093
imp 6091 6094
= 5287 0
= 5288 11
imp 6096 6097
imp 1840 6098
all 6099
= 4445 11
imp 281 6101
imp 2189 6102
all 6103
all 6104
spec 351 113 688
spec 6105 235 6106
spec 6100 5871 6107
spec 6095 5873 6108
= 0 6090
= 6090 0
+ 1 1828
+ 1 5877
= 6113 5
= 5877 0
+ 1 1607
= 6116 5
= 1607 0
+ 1 1606
= 6119 5
= 1606 0
+ 128 1605
= 6122 129
= 1605 0
+ 1 1604
= 6125 5
= 1604 0
= 1604 2
spec 55 237 688
refl 1590
law 6130
subst 6128 925 1 6129 6131
subst 6127 1287 1 1871 6132
refl 1873
law 6134
subst 6126 1590 1 6133 6135
+ 0 1604
= 1605 6137
refl 1591
law 6139
subst 6138 909 1 1877 6140
subst 6124 1873 1287 6136 6141
subst 6124 1287 1 1871 6142
refl 1867
law 6144
subst 6123 1591 1 6143 6145
+ 0 1605
= 1606 6147
refl 1592
law 6149
subst 6148 891 113 2936 6150
subst 6121 1867 2926 6146 6151
subst 6121 2926 113 2928 6152
refl 1860
law 6154
subst 6120 1592 113 6153 6155
+ 0 1606
= 1607 6157
refl 1593
law 6159
subst 6158 355 1 2249 6160
subst 6118 1860 1805 6156 6161
subst 6118 1805 113 2913 6162
refl 1856
law 6164
subst 6117 1593 113 6163 6165
+ 0 1607
= 5877 6167
refl 1828
law 6169
subst 6168 907 1 1909 6170
subst 6115 1856 1805 6166 6171
subst 6115 1805 113 2913 6172
refl 6112
law 6174
subst 6114 1828 113 6173 6175
+ 0 5877
= 6090 6177
refl 5871
law 6179
subst 6178 54 1 1920 6180
subst 6111 6112 1805 6176 6181
subst 6111 1805 113 2913 6182
subst 6110 5871 113 6183 6180
mp 6089 6109 6184
= 1082 0
+ 54 2565
+ 54 2910
+ 6187 6188
+ 2565 2910
= 6190 5872
+ 355 952
+ 355 2644
+ 6192 6193
= 6194 5878
+ 54 6192
+ 54 6193
+ 6196 6197
= 6198 5882
imp 6195 6199
imp 1288 6200
+ 908 973
+ 908 2656
+ 6202 6203
= 6204 8
+ 54 6202
+ 54 6203
+ 6206 6207
= 6208 1316
imp 6205 6209
imp 1288 6210
all 6211
+ 909 2386
+ 964 1636
+ 948 6214
+ 925 6215
+ 909 6216
+ 6213 6217
= 6218 8
+ 54 6213
+ 54 6217
+ 6220 6221
= 6222 372
imp 6219 6223
imp 1321 6224
all 6225
all 6226
+ 1635 5651
+ 969 6228
+ 948 6229
+ 925 6230
+ 6231 113
= 6232 8
+ 54 6231
+ 6234 1065
= 6235 372
imp 6233 6236
imp 1321 6237
all 6238
all 6239
all 6240
spec 1360 2565 1361
spec 6241 2910 6242
spec 6227 1 6243
spec 6212 5872 6244
spec 6201 0 6245
mp 1288 6246 1367
= 4751 4567
= 4753 4570
imp 6248 6249
imp 1288 6250
= 4760 1316
imp 4759 6252
imp 1288 6253
all 6254
+ 2386 6216
= 6256 8
+ 54 6216
+ 2389 6258
= 6259 372
imp 6257 6260
imp 1321 6261
all 6262
all 6263
+ 6230 113
= 6265 8
+ 54 6230
+ 6267 1065
= 6268 372
imp 6266 6269
imp 1321 6270
all 6271
all 6272
all 6273
spec 1360 929 1361
spec 6274 2633 6275
spec 6264 1 6276
spec 6255 4558 6277
spec 6251 8 6278
mp 1288 6279 1367
= 2412 1309
= 4775 4614
imp 6281 6282
imp 1288 6283
= 4780 1316
imp 2421 6285
imp 1288 6286
all 6287
+ 2385 6215
= 6289 8
+ 54 6215
+ 2431 6291
= 6292 372
imp 6290 6293
imp 1321 6294
all 6295
all 6296
+ 6229 113
= 6298 8
+ 54 6229
+ 6300 1065
= 6301 372
imp 6299 6302
imp 1321 6303
all 6304
all 6305
all 6306
spec 1360 928 1361
spec 6307 2348 6308
spec 6297 1 6309
spec 6288 1294 6310
spec 6284 20 6311
mp 1288 6312 1367
= 2454 1308
= 2457 1427
imp 6314 6315
imp 1288 6316
= 2465 1316
imp 2463 6318
imp 1288 6319
all 6320
+ 2384 6214
= 6322 8
+ 54 6214
+ 2473 6324
= 6325 372
imp 6323 6326
imp 1321 6327
all 6328
all 6329
+ 6228 113
= 6331 8
+ 54 6228
+ 6333 1065
= 6334 372
imp 6332 6335
imp 1321 6336
all 6337
all 6338
all 6339
spec 1360 927 1361
spec 6340 2347 6341
spec 6330 1 6342
spec 6321 1293 6343
spec 6317 113 6344
mp 1288 6345 1367
= 2496 949
= 2499 1472
imp 6347 6348
imp 919 6349
= 2507 958
imp 2505 6351
imp 919 6352
all 6353
+ 2383 1636
= 6355 8
+ 61 1636
+ 2515 6357
= 6358 372
imp 6356 6359
imp 963 6360
all 6361
all 6362
+ 54 5651
+ 6364 992
= 6365 372
imp 5821 6366
imp 963 6367
all 6368
all 6369
all 6370
spec 1008 926 1021
spec 6371 1590 6372
spec 6363 57 6373
spec 6354 926 6374
spec 6350 128 6375
mp 919 6376 1027
spec 2532 237 2555
mp 1288 6378 1367
mp 1032 6379 1100
mp 2490 6377 6380
mp 2448 6346 6381
mp 2406 6313 6382
mp 4746 6280 6383
mp 6191 6247 6384
= 128 6188
= 57 6187
+ 907 6192
= 57 6388
+ 6388 0
= 1082 6390
imp 2846 6391
imp 6389 6392
+ 57 362
= 6394 11
imp 5139 6395
imp 2572 6396
all 6397
spec 2584 128 2585
spec 6398 6187 6399
spec 6393 6188 6400
spec 2592 2565 2593
= 57 929
spec 2597 929 2598
= 57 928
spec 2602 928 2603
= 57 927
spec 2607 927 2608
= 57 926
spec 2612 926 2613
= 57 2317
imp 2590 6411
+ 969 0
= 8 6413
imp 105 6414
all 6415
spec 360 237 688
spec 6416 57 6417
spec 6412 57 6418
mp 2610 6419 2616
mp 6409 6410 6420
mp 6407 6408 6421
mp 6405 6406 6422
mp 6403 6404 6423
mp 2566 6402 6424
mp 6387 6401 6425
+ 907 6193
= 0 6427
= 6427 0
+ 1 2910
+ 1 6193
= 6431 5
= 6193 0
+ 1 2644
= 6434 5
= 2644 0
+ 1 2359
= 6437 5
= 2359 0
+ 1 2358
= 6440 5
= 2358 0
+ 237 1604
= 6443 644
refl 2930
law 6445
subst 6444 1590 1 6133 6446
= 2358 6137
refl 2347
law 6449
subst 6448 892 128 2229 6450
subst 6442 2930 2225 6447 6451
subst 6442 2225 128 2227 6452
refl 2923
law 6454
subst 6441 2347 128 6453 6455
+ 0 2358
= 2359 6457
refl 2348
law 6459
subst 6458 908 1 1887 6460
subst 6439 2923 2207 6456 6461
subst 6439 2207 128 2208 6462
refl 2919
law 6464
subst 6438 2348 128 6463 6465
+ 0 2359
= 2644 6467
refl 2633
law 6469
subst 6468 355 1 2249 6470
subst 6436 2919 2207 6466 6471
subst 6436 2207 128 2208 6472
refl 2915
law 6474
subst 6435 2633 128 6473 6475
+ 0 2644
= 6193 6477
refl 2910
law 6479
subst 6478 907 1 1909 6480
subst 6433 2915 2207 6476 6481
subst 6433 2207 128 2208 6482
refl 6430
law 6484
subst 6432 2910 128 6483 6485
+ 0 6193
= 6427 6487
refl 6188
law 6489
subst 6488 54 1 1920 6490
subst 6429 6430 2207 6486 6491
subst 6429 2207 128 2208 6492
subst 6428 6188 128 6493 6490
mp 6386 6426 6494
subst 6186 6189 5873 6385 6495
spec 353 128 688
subst 4730 4740 5873 6496 6497
mp 6088 6185 6498
subst 5870 5874 5602 6087 6499
mp 5845 5869 6500
+ 54 5603
+ 61 4981
+ 6502 6503
+ 5603 4981
= 6505 5603
+ 355 2997
+ 5611 6507
= 6508 5611
+ 54 5611
+ 61 6507
+ 6510 6511
= 6512 5615
imp 6509 6513
imp 919 6514
+ 908 3006
+ 5623 6516
= 6517 8
+ 54 5623
+ 61 6516
+ 6519 6520
= 6521 958
imp 6518 6522
imp 919 6523
all 6524
+ 909 4586
+ 5639 6526
= 6527 8
+ 54 5639
+ 61 6526
+ 6529 6530
= 6531 372
imp 6528 6532
imp 963 6533
all 6534
all 6535
+ 5384 534
+ 1635 6537
+ 969 6538
+ 948 6539
+ 925 6540
+ 6541 113
= 6542 8
+ 54 6541
+ 6544 992
= 6545 372
imp 6543 6546
imp 963 6547
all 6548
all 6549
all 6550
spec 1008 5603 1021
spec 6551 4981 6552
spec 6536 57 6553
spec 6525 5603 6554
spec 6515 0 6555
mp 919 6556 1027
+ 1595 2989
= 6558 1595
+ 1609 2997
= 6560 1609
+ 1613 4900
= 6562 1613
imp 6561 6563
imp 1288 6564
+ 1624 3006
= 6566 8
+ 1628 4908
= 6568 1316
imp 6567 6569
imp 1288 6570
all 6571
+ 5638 4586
= 6573 8
+ 5692 4915
= 6575 372
imp 6574 6576
imp 1321 6577
all 6578
all 6579
+ 6540 113
= 6581 8
+ 54 6540
+ 6583 1065
= 6584 372
imp 6582 6585
imp 1321 6586
all 6587
all 6588
all 6589
spec 1360 1595 1361
spec 6590 2989 6591
spec 6580 1 6592
spec 6572 1595 6593
spec 6565 8 6594
mp 1288 6595 1367
+ 1594 2631
= 6597 1594
+ 1608 2642
= 6599 1608
+ 1669 3040
= 6601 1669
imp 6600 6602
imp 1288 6603
+ 1623 2654
= 6605 8
+ 1678 3048
= 6607 1316
imp 6606 6608
imp 1288 6609
all 6610
+ 5637 2667
= 6612 8
+ 5735 4629
= 6614 372
imp 6613 6615
imp 1321 6616
all 6617
all 6618
+ 6539 113
= 6620 8
+ 54 6539
+ 6622 1065
= 6623 372
imp 6621 6624
imp 1321 6625
all 6626
all 6627
all 6628
spec 1360 1594 1361
spec 6629 2631 6630
spec 6619 1 6631
spec 6611 1594 6632
spec 6604 20 6633
mp 1288 6634 1367
+ 1290 1591
= 6636 1290
+ 1305 1605
= 6638 1305
+ 1714 2741
= 6640 1714
imp 6639 6641
imp 1288 6642
+ 1323 1620
= 6644 8
+ 1723 2749
= 6646 1316
imp 6645 6647
imp 1288 6648
all 6649
+ 1340 1637
= 6651 8
+ 5778 2756
= 6653 372
imp 6652 6654
imp 1321 6655
all 6656
all 6657
+ 6538 113
= 6659 8
+ 54 6538
+ 6661 1065
= 6662 372
imp 6660 6663
imp 1321 6664
all 6665
all 6666
all 6667
spec 1360 1290 1361
spec 6668 1591 6669
spec 6658 1 6670
spec 6650 1290 6671
spec 6643 113 6672
mp 1288 6673 1367
+ 1289 1590
= 6675 1289
+ 1304 1604
= 6677 1304
+ 1471 1757
= 6679 1471
imp 6678 6680
imp 1288 6681
+ 1322 1619
= 6683 8
+ 1480 1765
= 6685 1316
imp 6684 6686
imp 1288 6687
all 6688
+ 1339 1636
= 6690 8
+ 1490 1774
= 6692 372
imp 6691 6693
imp 1321 6694
all 6695
all 6696
+ 6537 113
= 6698 8
+ 54 6537
+ 6700 1065
= 6701 372
imp 6699 6702
imp 1321 6703
all 6704
all 6705
all 6706
spec 1360 1289 1361
spec 6707 1590 6708
spec 6697 1 6709
spec 6689 1289 6710
spec 6682 128 6711
mp 1288 6712 1367
= 1537 534
+ 1506 1790
= 6715 1506
imp 6714 6716
imp 1032 6717
= 1537 8
= 6715 958
imp 6719 6720
imp 1032 6721
all 6722
= 6715 372
imp 6719 6724
imp 1051 6725
all 6726
all 6727
spec 1529 1 1530
spec 6728 57 6729
spec 6723 534 6730
spec 6718 237 6731
mp 1032 6732 1100
mp 6714 6733 1540
mp 6676 6713 6734
mp 6637 6674 6735
mp 6598 6635 6736
mp 6559 6596 6737
mp 6506 6557 6738
= 0 6503
= 769 6502
+ 907 5611
= 832 6742
+ 6742 0
= 5269 6744
imp 105 6745
imp 6743 6746
= 859 8
= 5289 11
imp 281 6749
imp 6748 6750
all 6751
= 565 8
= 579 11
imp 281 6754
imp 6753 6755
all 6756
all 6757
spec 351 769 688
spec 6758 0 6759
spec 6752 6502 6760
spec 6747 6503 6761
+ 54 2182
+ 907 1948
+ 54 6764
+ 6763 6765
+ 2182 6764
= 6767 5603
+ 355 1960
+ 355 1964
+ 6769 6770
= 6771 5611
+ 54 6769
+ 54 6770
+ 6773 6774
= 6775 6510
imp 6772 6776
imp 1288 6777
+ 908 1977
+ 908 1981
+ 6779 6780
= 6781 8
+ 54 6779
+ 54 6780
+ 6783 6784
= 6785 1316
imp 6782 6786
imp 1288 6787
all 6788
+ 909 1995
+ 1635 534
+ 969 6791
+ 948 6792
+ 925 6793
+ 909 6794
+ 6790 6795
= 6796 8
+ 54 6790
+ 54 6795
+ 6798 6799
= 6800 372
imp 6797 6801
imp 1321 6802
all 6803
all 6804
+ 5384 1
+ 1635 6806
+ 969 6807
+ 948 6808
+ 925 6809
+ 6810 113
= 6811 8
+ 54 6810
+ 6813 1065
= 6814 372
imp 6812 6815
imp 1321 6816
all 6817
all 6818
all 6819
spec 1360 2182 1361
spec 6820 6764 6821
spec 6805 1 6822
spec 6789 5603 6823
spec 6778 0 6824
mp 1288 6825 1367
= 1965 1609
= 1969 1613
imp 6827 6828
imp 1288 6829
= 1986 1316
imp 1983 6831
imp 1288 6832
all 6833
+ 1995 6794
= 6835 8
+ 54 6794
+ 1998 6837
= 6838 372
imp 6836 6839
imp 1321 6840
all 6841
all 6842
+ 6809 113
= 6844 8
+ 54 6809
+ 6846 1065
= 6847 372
imp 6845 6848
imp 1321 6849
all 6850
all 6851
all 6852
spec 1360 1944 1361
spec 6853 1948 6854
spec 6843 1 6855
spec 6834 1595 6856
spec 6830 8 6857
mp 1288 6858 1367
= 2022 1608
= 2026 1669
imp 6860 6861
imp 1288 6862
= 2035 1316
imp 2032 6864
imp 1288 6865
all 6866
+ 1994 6793
= 6868 8
+ 54 6793
+ 2043 6870
= 6871 372
imp 6869 6872
imp 1321 6873
all 6874
all 6875
+ 6808 113
= 6877 8
+ 54 6808
+ 6879 1065
= 6880 372
imp 6878 6881
imp 1321 6882
all 6883
all 6884
all 6885
spec 1360 1943 1361
spec 6886 1947 6887
spec 6876 1 6888
spec 6867 1594 6889
spec 6863 20 6890
mp 1288 6891 1367
= 2067 1305
= 2071 1714
imp 6893 6894
imp 1288 6895
= 2080 1316
imp 2077 6897
imp 1288 6898
all 6899
+ 1993 6792
= 6901 8
+ 54 6792
+ 2088 6903
= 6904 372
imp 6902 6905
imp 1321 6906
all 6907
all 6908
+ 6807 113
= 6910 8
+ 54 6807
+ 6912 1065
= 6913 372
imp 6911 6914
imp 1321 6915
all 6916
all 6917
all 6918
spec 1360 1942 1361
spec 6919 1946 6920
spec 6909 1 6921
spec 6900 1290 6922
spec 6896 113 6923
mp 1288 6924 1367
= 2112 1304
= 2116 1471
imp 6926 6927
imp 1288 6928
= 2125 1316
imp 2122 6930
imp 1288 6931
all 6932
+ 1992 6791
= 6934 8
+ 54 6791
+ 2133 6936
= 6937 372
imp 6935 6938
imp 1321 6939
all 6940
all 6941
+ 6806 113
= 6943 8
+ 54 6806
+ 6945 1065
= 6946 372
imp 6944 6947
imp 1321 6948
all 6949
all 6950
all 6951
spec 1360 1941 1361
spec 6952 1945 6953
spec 6942 1 6954
spec 6933 1289 6955
spec 6929 128 6956
mp 1288 6957 1367
spec 2152 237 2172
mp 1032 6959 1100
mp 1789 6960 1820
mp 2105 6958 6961
mp 2060 6925 6962
mp 2015 6892 6963
mp 1950 6859 6964
mp 6768 6826 6965
= 534 6765
= 237 6763
+ 907 6769
= 362 6969
+ 6969 0
= 832 6971
imp 2184 6972
imp 6970 6973
= 859 11
imp 2184 6975
imp 2194 6976
all 6977
= 564 8
+ 564 20
= 6980 11
imp 281 6981
imp 6979 6982
all 6983
all 6984
spec 351 237 688
spec 6985 534 6986
spec 6978 6763 6987
spec 6974 6765 6988
= 0 6969
= 6969 0
spec 6 237 688
+ 1 2182
+ 1 6769
= 6994 5
= 6769 0
+ 1 1960
= 6997 5
= 1960 0
+ 1 1959
= 7000 5
= 1959 0
+ 1 1958
= 7003 5
= 1958 0
+ 1 1957
= 7006 5
= 1957 0
+ 237 1
add0 237
law 7010
= 1957 2
spec 62 237 688
refl 1941
law 7014
subst 7012 920 237 7013 7015
subst 7008 7009 237 7011 7016
refl 2222
law 7018
subst 7007 1941 237 7017 7019
+ 0 1957
= 1958 7021
refl 1942
law 7023
subst 7022 909 1 1877 7024
subst 7005 2222 1009 7020 7025
subst 7005 1009 237 6992 7026
refl 2218
law 7028
subst 7004 1942 237 7027 7029
+ 0 1958
= 1959 7031
refl 1943
law 7033
subst 7032 908 1 1887 7034
subst 7002 2218 1009 7030 7035
subst 7002 1009 237 6992 7036
refl 2214
law 7038
subst 7001 1943 237 7037 7039
+ 0 1959
= 1960 7041
refl 1944
law 7043
subst 7042 355 1 2249 7044
subst 6999 2214 1009 7040 7045
subst 6999 1009 237 6992 7046
refl 2210
law 7048
subst 6998 1944 237 7047 7049
+ 0 1960
= 6769 7051
refl 2182
law 7053
subst 7052 907 1 1909 7054
subst 6996 2210 1009 7050 7055
subst 6996 1009 237 6992 7056
refl 6993
law 7058
subst 6995 2182 237 7057 7059
+ 0 6769
= 6969 7061
refl 6763
law 7063
subst 7062 54 1 1920 7064
subst 6991 6993 1009 7060 7065
subst 6991 1009 237 6992 7066
subst 6990 6763 237 7067 7064
mp 6968 6989 7068
= 534 6764
spec 2280 6764 2282
= 534 1948
spec 2286 1948 2292
= 534 1947
spec 2296 1947 2302
= 534 1946
spec 2306 1946 2312
= 534 1945
spec 2316 1945 2322
= 534 2317
imp 2184 7080
spec 6416 534 6417
spec 7081 534 7082
mp 2314 7083 2325
mp 7078 7079 7084
mp 7076 7077 7085
mp 7074 7075 7086
mp 7072 7073 7087
mp 7070 7071 7088
mp 6967 7069 7089
subst 1835 6766 6502 6966 7090
mp 6741 6762 7091
+ 889 6507
= 0 7093
= 7093 0
+ 0 4981
+ 8 6507
= 7097 11
= 6507 0
+ 1 2989
+ 1 2997
= 7101 5
= 2997 0
+ 1 2642
= 7104 5
= 2642 0
+ 1 1605
= 7107 5
refl 2876
law 7109
subst 7108 1591 1 6143 7110
= 2642 6147
refl 2631
law 7113
subst 7112 908 1 1887 7114
subst 7106 2876 1287 7111 7115
subst 7106 1287 1 1871 7116
refl 3146
law 7118
subst 7105 2631 1 7117 7119
+ 0 2642
= 2997 7121
refl 2989
law 7123
subst 7122 355 1 2249 7124
subst 7103 3146 1287 7120 7125
subst 7103 1287 1 1871 7126
refl 7100
law 7128
subst 7102 2989 1 7127 7129
+ 0 2997
= 6507 7131
refl 4981
law 7133
subst 7132 907 1 1909 7134
subst 7099 7100 1287 7130 7135
subst 7099 1287 1 1871 7136
refl 7096
law 7138
subst 7098 4981 1 7137 7139
+ 0 6507
= 7093 7141
refl 6503
law 7143
subst 7142 61 0 3162 7144
subst 7095 7096 2 7140 7145
subst 7095 2 0 3140 7146
subst 7094 6503 0 7147 7144
mp 6740 7092 7148
subst 5848 6504 5604 6739 7149
mp 5844 6501 7150
subst 5598 5605 5341 5843 7151
mp 5572 5597 7152
+ 907 5348
= 0 7154
= 7154 0
+ 1 2840
+ 1 5348
= 7158 5
= 5348 0
+ 1 2643
= 7161 5
= 2643 0
+ 113 2642
= 7164 114
refl 2872
law 7166
subst 7165 2631 1 7117 7167
= 2643 7121
refl 2632
law 7170
subst 7169 890 20 1898 7171
subst 7163 2872 1863 7168 7172
subst 7163 1863 20 1865 7173
refl 2865
law 7175
subst 7162 2632 20 7174 7176
+ 0 2643
= 5348 7178
refl 2840
law 7180
subst 7179 907 1 1909 7181
subst 7160 2865 1853 7177 7182
subst 7160 1853 20 1854 7183
refl 7157
law 7185
subst 7159 2840 20 7184 7186
+ 0 5348
= 7154 7188
refl 5342
law 7190
subst 7189 54 1 1920 7191
subst 7156 7157 1853 7187 7192
subst 7156 1853 20 1854 7193
subst 7155 5342 20 7194 7191
mp 5571 7153 7195
subst 5338 5343 5336 5570 7196
refl 5326
law 7198
subst 5337 5326 5336 7197 7199
+ 54 4981
+ 5336 7201
+ 1246 4981
= 7203 1246
+ 5350 6507
= 7205 5350
+ 54 6507
+ 5355 7207
= 7208 5355
imp 7206 7209
imp 1032 7210
+ 908 968
+ 7212 6516
= 7213 8
+ 61 7212
+ 54 6516
+ 7215 7216
= 7217 958
imp 7214 7218
imp 1032 7219
all 7220
+ 909 988
+ 7222 6526
= 7223 8
+ 61 7222
+ 54 6526
+ 7225 7226
= 7227 372
imp 7224 7228
imp 1051 7229
all 7230
all 7231
+ 943 5387
+ 925 7233
+ 7234 113
= 7235 8
+ 61 7234
+ 7237 1065
= 7238 372
imp 7236 7239
imp 1051 7240
all 7241
all 7242
all 7243
spec 1081 1246 1094
spec 7244 4981 7245
spec 7232 57 7246
spec 7221 1246 7247
spec 7211 0 7248
mp 1032 7249 1100
+ 924 2989
= 7251 924
+ 947 2997
= 7253 947
+ 955 4900
= 7255 955
imp 7254 7256
imp 1288 7257
+ 968 3006
= 7259 8
+ 976 4908
= 7261 1316
imp 7260 7262
imp 1288 7263
all 7264
+ 988 4586
= 7266 8
+ 991 4915
= 7268 372
imp 7267 7269
imp 1321 7270
all 7271
all 7272
+ 7233 113
= 7274 8
+ 54 7233
+ 7276 1065
= 7277 372
imp 7275 7278
imp 1321 7279
all 7280
all 7281
all 7282
spec 1360 924 1361
spec 7283 2989 7284
spec 7273 1 7285
spec 7265 924 7286
spec 7258 8 7287
mp 1288 7288 1367
+ 1044 3040
= 7290 1044
imp 5451 7291
imp 1032 7292
+ 1054 3048
= 7294 958
imp 5458 7295
imp 1032 7296
all 7297
+ 1064 4629
= 7299 372
imp 5466 7300
imp 1051 7301
all 7302
all 7303
+ 61 5387
+ 7305 1065
= 7306 372
imp 5475 7307
imp 1051 7308
all 7309
all 7310
all 7311
spec 1081 923 1094
spec 7312 2631 7313
spec 7304 57 7314
spec 7298 923 7315
spec 7293 20 7316
mp 1032 7317 1100
mp 5449 7318 5567
mp 7252 7289 7319
mp 7204 7250 7320
= 1 7201
= 5327 5336
+ 889 5350
= 5258 7324
+ 7324 0
= 5334 7326
imp 4998 7327
imp 7325 7328
= 5285 8
+ 5285 1
= 7331 11
imp 4998 7332
imp 7330 7333
all 7334
= 5311 8
+ 5311 20
= 7337 11
imp 281 7338
imp 7336 7339
all 7340
all 7341
spec 351 5327 688
spec 7342 1 7343
spec 7335 5336 7344
spec 7329 7201 7345
= 5258 0
+ 57 5266
+ 57 5257
= 7349 0
+ 892 1289
+ 891 7351
+ 890 7352
+ 907 7353
+ 61 7354
+ 6187 7355
+ 2565 7354
= 7357 1246
+ 920 1304
+ 892 7359
+ 891 7360
+ 355 7361
+ 6192 7362
= 7363 5350
+ 61 7362
+ 6196 7365
= 7366 5355
imp 7364 7367
imp 919 7368
+ 943 1322
+ 920 7370
+ 892 7371
+ 908 7372
+ 6202 7373
= 7374 8
+ 61 7373
+ 6206 7376
= 7377 958
imp 7375 7378
imp 919 7379
all 7380
+ 964 1339
+ 943 7382
+ 920 7383
+ 909 7384
+ 6213 7385
= 7386 8
+ 61 7385
+ 6220 7388
= 7389 372
imp 7387 7390
imp 963 7391
all 7392
all 7393
+ 6234 992
= 7395 372
imp 6233 7396
imp 963 7397
all 7398
all 7399
all 7400
spec 1008 2565 1021
spec 7401 7354 7402
spec 7394 57 7403
spec 7381 1246 7404
spec 7369 0 7405
mp 919 7406 1027
+ 929 7353
= 7408 924
+ 952 7361
= 7410 947
+ 54 7361
+ 2363 7412
= 7413 955
imp 7411 7414
imp 1288 7415
+ 973 7372
= 7417 8
+ 54 7372
+ 2375 7419
= 7420 1316
imp 7418 7421
imp 1288 7422
all 7423
+ 2386 7384
= 7425 8
+ 54 7384
+ 2389 7427
= 7428 372
imp 7426 7429
imp 1321 7430
all 7431
all 7432
spec 6274 7353 6275
spec 7433 1 7434
spec 7424 924 7435
spec 7416 8 7436
mp 1288 7437 1367
+ 928 7352
= 7439 923
+ 951 7360
= 7441 946
+ 61 7360
+ 1045 7443
= 7444 1044
imp 7442 7445
imp 919 7446
+ 972 7371
= 7448 8
+ 61 7371
+ 1055 7450
= 7451 958
imp 7449 7452
imp 919 7453
all 7454
+ 2385 7383
= 7456 8
+ 61 7383
+ 2431 7458
= 7459 372
imp 7457 7460
imp 963 7461
all 7462
all 7463
+ 6300 992
= 7465 372
imp 6299 7466
imp 963 7467
all 7468
all 7469
all 7470
spec 1008 928 1021
spec 7471 7352 7472
spec 7464 57 7473
spec 7455 923 7474
spec 7447 20 7475
mp 919 7476 1027
+ 927 7351
= 7478 922
+ 950 7359
= 7480 945
+ 61 7359
+ 1116 7482
= 7483 1115
imp 7481 7484
imp 919 7485
+ 971 7370
= 7487 8
+ 61 7370
+ 1125 7489
= 7490 958
imp 7488 7491
imp 919 7492
all 7493
+ 2384 7382
= 7495 8
+ 61 7382
+ 2473 7497
= 7498 372
imp 7496 7499
imp 963 7500
all 7501
all 7502
+ 6333 992
= 7504 372
imp 6332 7505
imp 963 7506
all 7507
all 7508
all 7509
spec 1008 927 1021
spec 7510 7351 7511
spec 7503 57 7512
spec 7494 922 7513
spec 7486 113 7514
mp 919 7515 1027
+ 61 1304
+ 1162 7517
= 7518 1161
imp 5801 7519
imp 919 7520
+ 61 1322
+ 1171 7522
= 7523 958
imp 3982 7524
imp 919 7525
all 7526
+ 61 1339
+ 2515 7528
= 7529 372
imp 5812 7530
imp 963 7531
all 7532
all 7533
spec 6371 1289 6372
spec 7534 57 7535
spec 7527 921 7536
spec 7521 128 7537
mp 919 7538 1027
mp 3969 7539 5838
mp 7479 7516 7540
mp 7440 7477 7541
mp 7409 7438 7542
mp 7358 7407 7543
= 5266 7355
= 5257 0
= 7349 6390
imp 7546 7547
imp 6389 7548
= 5284 0
+ 57 5284
= 7551 11
imp 7550 7552
imp 2572 7553
all 7554
spec 2584 5266 2585
spec 7555 6187 7556
spec 7549 7355 7557
mp 6387 7558 6425
+ 54 7354
+ 7560 6503
+ 7354 4981
= 7562 7354
+ 7362 6507
= 7564 7362
+ 54 7362
+ 7566 6511
= 7567 7365
imp 7565 7568
imp 919 7569
+ 7373 6516
= 7571 8
+ 54 7373
+ 7573 6520
= 7574 958
imp 7572 7575
imp 919 7576
all 7577
+ 7385 6526
= 7579 8
+ 54 7385
+ 7581 6530
= 7582 372
imp 7580 7583
imp 963 7584
all 7585
all 7586
+ 984 6537
+ 964 7588
+ 943 7589
+ 925 7590
+ 7591 113
= 7592 8
+ 54 7591
+ 7594 992
= 7595 372
imp 7593 7596
imp 963 7597
all 7598
all 7599
all 7600
spec 1008 7354 1021
spec 7601 4981 7602
spec 7587 57 7603
spec 7578 7354 7604
spec 7570 0 7605
mp 919 7606 1027
+ 7353 2989
= 7608 7353
+ 7361 2997
= 7610 7361
+ 7412 4900
= 7612 7412
imp 7611 7613
imp 1288 7614
+ 7372 3006
= 7616 8
+ 7419 4908
= 7618 1316
imp 7617 7619
imp 1288 7620
all 7621
+ 7384 4586
= 7623 8
+ 7427 4915
= 7625 372
imp 7624 7626
imp 1321 7627
all 7628
all 7629
+ 7590 113
= 7631 8
+ 54 7590
+ 7633 1065
= 7634 372
imp 7632 7635
imp 1321 7636
all 7637
all 7638
all 7639
spec 1360 7353 1361
spec 7640 2989 7641
spec 7630 1 7642
spec 7622 7353 7643
spec 7615 8 7644
mp 1288 7645 1367
+ 7352 2631
= 7647 7352
+ 7360 2642
= 7649 7360
+ 7443 3040
= 7651 7443
imp 7650 7652
imp 1032 7653
+ 7371 2654
= 7655 8
+ 7450 3048
= 7657 958
imp 7656 7658
imp 1032 7659
all 7660
+ 7383 2667
= 7662 8
+ 7458 4629
= 7664 372
imp 7663 7665
imp 1051 7666
all 7667
all 7668
+ 7589 113
= 7670 8
+ 61 7589
+ 7672 1065
= 7673 372
imp 7671 7674
imp 1051 7675
all 7676
all 7677
all 7678
spec 1081 7352 1094
spec 7679 2631 7680
spec 7669 57 7681
spec 7661 7352 7682
spec 7654 20 7683
mp 1032 7684 1100
+ 7351 1591
= 7686 7351
+ 7359 1605
= 7688 7359
+ 7482 2741
= 7690 7482
imp 7689 7691
imp 1032 7692
+ 7370 1620
= 7694 8
+ 7489 2749
= 7696 958
imp 7695 7697
imp 1032 7698
all 7699
+ 7382 1637
= 7701 8
+ 7497 2756
= 7703 372
imp 7702 7704
imp 1051 7705
all 7706
all 7707
+ 7588 113
= 7709 8
+ 61 7588
+ 7711 1065
= 7712 372
imp 7710 7713
imp 1051 7714
all 7715
all 7716
all 7717
spec 1081 7351 1094
spec 7718 1591 7719
spec 7708 57 7720
spec 7700 7351 7721
spec 7693 113 7722
mp 1032 7723 1100
+ 7517 1757
= 7725 7517
imp 6678 7726
imp 1032 7727
+ 7522 1765
= 7729 958
imp 6684 7730
imp 1032 7731
all 7732
+ 7528 1774
= 7734 372
imp 6691 7735
imp 1051 7736
all 7737
all 7738
+ 61 6537
+ 7740 1065
= 7741 372
imp 6699 7742
imp 1051 7743
all 7744
all 7745
all 7746
spec 1081 1289 1094
spec 7747 1590 7748
spec 7739 57 7749
spec 7733 1289 7750
spec 7728 128 7751
mp 1032 7752 1100
mp 6676 7753 6734
mp 7687 7724 7754
mp 7648 7685 7755
mp 7609 7646 7756
mp 7563 7607 7757
= 5265 7560
+ 907 7362
= 5256 7760
+ 7760 0
= 5257 7762
imp 105 7763
imp 7761 7764
= 5283 8
= 5284 11
imp 281 7767
imp 7766 7768
all 7769
= 5309 8
+ 5309 20
= 7772 11
imp 281 7773
imp 7771 7774
all 7775
all 7776
spec 351 5265 688
spec 7777 0 7778
spec 7770 7560 7779
spec 7765 6503 7780
= 5256 0
+ 890 1594
+ 907 7783
+ 54 7784
+ 891 2347
+ 355 7786
+ 907 7787
+ 54 7788
+ 7785 7789
+ 7784 7788
= 7791 7354
+ 891 1608
+ 355 7793
+ 892 2358
+ 908 7795
+ 355 7796
+ 7794 7797
= 7798 7362
+ 54 7794
+ 54 7797
+ 7800 7801
= 7802 7566
imp 7799 7803
imp 1288 7804
+ 892 1623
+ 908 7806
+ 920 2370
+ 909 7808
+ 908 7809
+ 7807 7810
= 7811 8
+ 54 7807
+ 54 7810
+ 7813 7814
= 7815 1316
imp 7812 7816
imp 1288 7817
all 7818
+ 920 5637
+ 909 7820
+ 943 6214
+ 925 7822
+ 909 7823
+ 7821 7824
= 7825 8
+ 54 7821
+ 54 7824
+ 7827 7828
= 7829 372
imp 7826 7830
imp 1321 7831
all 7832
all 7833
+ 943 6539
+ 925 7835
+ 7836 113
= 7837 8
+ 54 7836
+ 7839 1065
= 7840 372
imp 7838 7841
imp 1321 7842
all 7843
all 7844
all 7845
spec 1360 7784 1361
spec 7846 7788 7847
spec 7834 1 7848
spec 7819 7354 7849
spec 7805 0 7850
mp 1288 7851 1367
+ 7783 7787
= 7853 7353
+ 7793 7796
= 7855 7361
+ 54 7793
+ 54 7796
+ 7857 7858
= 7859 7412
imp 7856 7860
imp 1288 7861
+ 7806 7809
= 7863 8
+ 54 7806
+ 54 7809
+ 7865 7866
= 7867 1316
imp 7864 7868
imp 1288 7869
all 7870
+ 7820 7823
= 7872 8
+ 54 7820
+ 54 7823
+ 7874 7875
= 7876 372
imp 7873 7877
imp 1321 7878
all 7879
all 7880
+ 7835 113
= 7882 8
+ 54 7835
+ 7884 1065
= 7885 372
imp 7883 7886
imp 1321 7887
all 7888
all 7889
all 7890
spec 1360 7783 1361
spec 7891 7787 7892
spec 7881 1 7893
spec 7871 7353 7894
spec 7862 8 7895
mp 1288 7896 1367
+ 1594 7786
= 7898 7352
+ 1608 7795
= 7900 7360
+ 61 1608
+ 54 7795
+ 7902 7903
= 7904 7443
imp 7901 7905
imp 1032 7906
+ 1623 7808
= 7908 8
+ 61 1623
+ 54 7808
+ 7910 7911
= 7912 958
imp 7909 7913
imp 1032 7914
all 7915
+ 5637 7822
= 7917 8
+ 61 5637
+ 54 7822
+ 7919 7920
= 7921 372
imp 7918 7922
imp 1051 7923
all 7924
all 7925
+ 61 6539
+ 7927 1065
= 7928 372
imp 6621 7929
imp 1051 7930
all 7931
all 7932
all 7933
spec 1081 1594 1094
spec 7934 7786 7935
spec 7926 57 7936
spec 7916 7352 7937
spec 7907 20 7938
mp 1032 7939 1100
+ 1290 2347
= 7941 7351
+ 1305 2358
= 7943 7359
+ 61 2358
+ 1714 7945
= 7946 7482
imp 7944 7947
imp 919 7948
+ 1323 2370
= 7950 8
+ 61 2370
+ 1723 7952
= 7953 958
imp 7951 7954
imp 919 7955
all 7956
+ 1340 6214
= 7958 8
+ 61 6214
+ 5778 7960
= 7961 372
imp 7959 7962
imp 963 7963
all 7964
all 7965
+ 6661 992
= 7967 372
imp 6660 7968
imp 963 7969
all 7970
all 7971
all 7972
spec 1008 1290 1021
spec 7973 2347 7974
spec 7966 57 7975
spec 7957 7351 7976
spec 7949 113 7977
mp 919 7978 1027
+ 1471 2498
= 7980 7517
imp 6678 7981
imp 919 7982
+ 1480 2506
= 7984 958
imp 6684 7985
imp 919 7986
all 7987
+ 1490 6357
= 7989 372
imp 6691 7990
imp 963 7991
all 7992
all 7993
+ 6700 992
= 7995 372
imp 6699 7996
imp 963 7997
all 7998
all 7999
all 8000
spec 1008 1289 1021
spec 8001 1590 8002
spec 7994 57 8003
spec 7988 1289 8004
spec 7983 128 8005
mp 919 8006 1027
mp 6676 8007 6734
mp 7942 7979 8008
mp 7899 7940 8009
mp 7854 7897 8010
mp 7792 7852 8011
= 5198 7789
= 5264 7785
+ 907 7794
= 5254 8015
= 5255 0
+ 8015 0
= 5256 8018
imp 8017 8019
imp 8016 8020
= 5281 8
= 5282 0
= 5283 11
imp 8023 8024
imp 8022 8025
all 8026
= 5307 8
+ 5307 20
= 8029 11
imp 281 8030
imp 8028 8031
all 8032
all 8033
spec 351 5264 688
spec 8034 5198 8035
spec 8027 7785 8036
spec 8021 7789 8037
= 5254 0
+ 6502 5342
+ 5603 2840
= 8041 7784
+ 5611 5348
= 8043 7794
+ 6510 5353
= 8045 7800
imp 8044 8046
imp 1288 8047
+ 5623 5361
= 8049 8
+ 6519 5365
= 8051 1316
imp 8050 8052
imp 1288 8053
all 8054
+ 5639 5373
= 8056 8
+ 6529 5377
= 8058 372
imp 8057 8059
imp 1321 8060
all 8061
all 8062
+ 6544 1065
= 8064 372
imp 6543 8065
imp 1321 8066
all 8067
all 8068
all 8069
spec 1360 5603 1361
spec 8070 2840 8071
spec 8063 1 8072
spec 8055 7784 8073
spec 8048 0 8074
mp 1288 8075 1367
+ 1595 2632
= 8077 7783
+ 1609 2643
= 8079 7793
+ 1613 2647
= 8081 7857
imp 8080 8082
imp 1288 8083
+ 1624 2655
= 8085 8
+ 1628 2659
= 8087 1316
imp 8086 8088
imp 1288 8089
all 8090
+ 5638 2668
= 8092 8
+ 5692 2671
= 8094 372
imp 8093 8095
imp 1321 8096
all 8097
all 8098
spec 6590 2632 6591
spec 8099 1 8100
spec 8091 7783 8101
spec 8084 8 8102
mp 1288 8103 1367
+ 1669 2697
= 8105 7902
imp 6600 8106
imp 919 8107
+ 1678 2706
= 8109 958
imp 6606 8110
imp 919 8111
all 8112
+ 5735 2716
= 8114 372
imp 6613 8115
imp 963 8116
all 8117
all 8118
+ 6622 992
= 8120 372
imp 6621 8121
imp 963 8122
all 8123
all 8124
all 8125
spec 1008 1594 1021
spec 8126 2631 8127
spec 8119 57 8128
spec 8113 1594 8129
spec 8108 20 8130
mp 919 8131 1027
mp 6598 8132 6736
mp 8078 8104 8133
mp 8042 8076 8134
= 5254 6744
imp 632 8136
imp 6743 8137
= 5281 11
imp 798 8139
imp 6748 8140
all 8141
spec 6758 20 6759
spec 8142 6502 8143
spec 8138 5342 8144
mp 6741 8145 7091
mp 5571 8146 7195
subst 8039 8040 7785 8135 8147
mp 8014 8038 8148
+ 5871 6188
+ 1828 2910
= 8151 7788
+ 5877 6193
= 8153 7797
+ 5881 6197
= 8155 7801
imp 8154 8156
imp 1288 8157
+ 5887 6203
= 8159 8
+ 5891 6207
= 8161 1316
imp 8160 8162
imp 1288 8163
all 8164
+ 5898 6217
= 8166 8
+ 5904 6221
= 8168 372
imp 8167 8169
imp 1321 8170
all 8171
all 8172
spec 5926 2910 5927
spec 8173 1 8174
spec 8165 7788 8175
spec 8158 0 8176
mp 1288 8177 1367
+ 1593 2633
= 8179 7787
+ 1607 2644
= 8181 7796
+ 1612 2648
= 8183 7858
imp 8182 8184
imp 1288 8185
+ 1622 2656
= 8187 8
+ 1627 2660
= 8189 1316
imp 8188 8190
imp 1288 8191
all 8192
+ 1639 6216
= 8194 8
+ 1642 6258
= 8196 372
imp 8195 8197
imp 1321 8198
all 8199
all 8200
spec 5966 2633 5967
spec 8201 1 8202
spec 8193 7787 8203
spec 8186 8 8204
mp 1288 8205 1367
+ 1592 2348
= 8207 7786
+ 1606 2359
= 8209 7795
+ 1668 2698
= 8211 7903
imp 8210 8212
imp 1288 8213
+ 1621 2371
= 8215 8
+ 1677 2707
= 8217 1316
imp 8216 8218
imp 1288 8219
all 8220
+ 1638 6215
= 8222 8
+ 1687 6291
= 8224 372
imp 8223 8225
imp 1321 8226
all 8227
all 8228
spec 6006 2348 6007
spec 8229 1 8230
spec 8221 7786 8231
spec 8214 20 8232
mp 1288 8233 1367
= 2739 2358
+ 1713 2456
= 8236 7945
imp 8235 8237
imp 1032 8238
+ 1722 2464
= 8240 958
imp 2748 8241
imp 1032 8242
all 8243
+ 1637 6214
= 8245 8
+ 1732 6324
= 8247 372
imp 8246 8248
imp 1051 8249
all 8250
all 8251
spec 6041 2347 6042
spec 8252 57 8253
spec 8244 2347 8254
spec 8239 113 8255
mp 1032 8256 1100
= 2778 1604
= 2780 2498
imp 8258 8259
imp 919 8260
= 2787 958
imp 2786 8262
imp 919 8263
all 8264
+ 1636 1636
= 8266 8
+ 1774 6357
= 8268 372
imp 8267 8269
imp 963 8270
all 8271
all 8272
spec 6073 1590 6074
spec 8273 57 8274
spec 8265 1590 8275
spec 8261 128 8276
mp 919 8277 1027
spec 2809 237 2830
mp 1288 8279 1367
mp 1288 8280 1367
mp 2773 8278 8281
mp 2733 8257 8282
mp 8208 8234 8283
mp 8180 8206 8284
mp 8152 8178 8285
= 5255 6092
imp 2846 8287
imp 6091 8288
= 5282 11
imp 5139 8290
imp 1840 8291
all 8292
spec 6105 128 6106
spec 8293 5871 8294
spec 8289 6188 8295
mp 6089 8296 6184
mp 6386 8297 6494
subst 8017 8150 7789 8286 8298
mp 8013 8149 8299
subst 7782 7790 7560 8012 8300
mp 7759 7781 8301
mp 6740 8302 7148
subst 7546 7561 7355 7758 8303
mp 7545 7559 8304
subst 7350 7356 5336 7544 8305
spec 353 5266 688
subst 7347 7348 5336 8306 8307
mp 7323 7346 8308
spec 5000 4981 5001
= 1 2989
spec 5005 2989 5006
= 1 2631
spec 5010 2631 5011
= 1 1591
spec 5015 1591 5016
= 1 1590
spec 5020 1590 5021
= 1 2317
imp 4998 8319
spec 6416 1 6417
spec 8320 1 8321
mp 5018 8322 5024
mp 8317 8318 8323
mp 8315 8316 8324
mp 8313 8314 8325
mp 8311 8312 8326
mp 4982 8310 8327
mp 7322 8309 8328
subst 5335 7202 5336 7321 8329
subst 5335 5336 5326 7200 8330
mp 5332 5333 8331
intro 8332
mp 5280 5330 8333
+ 5270 0
= 8335 5256
imp 8336 95
all 8337
imp 8338 95
+ 5290 0
= 8340 5283
imp 8341 95
all 8342
imp 8343 95
+ 5283 8
= 5296 8345
imp 8346 95
all 8347
imp 8348 95
imp 789 8349
imp 8344 8350
+ 5586 0
= 8352 5309
imp 8353 95
all 8354
imp 8355 95
+ 5588 0
+ 5309 8
= 8357 8358
imp 8359 95
all 8360
imp 8361 95
imp 109 8362
imp 8356 8363
all 8364
+ 540 680
+ 535 128
+ 8366 8367
+ 8368 0
= 8369 113
imp 8370 95
all 8371
imp 8372 95
+ 8368 20
+ 8374 0
= 8375 136
imp 8376 95
all 8377
imp 8378 95
imp 109 8379
imp 8373 8380
all 8381
all 8382
spec 145 5325 688
spec 8383 5265 8384
spec 8365 20 8385
spec 8351 0 8386
+ 5269 0
= 8388 5255
imp 8389 95
all 8390
imp 8391 95
+ 5268 0
= 8393 5254
imp 8394 95
all 8395
imp 8396 95
+ 5288 0
= 8398 5281
imp 8399 95
all 8400
imp 8401 95
+ 5289 0
= 8403 8
imp 8404 95
all 8405
imp 8406 95
+ 5281 8
= 8340 8408
imp 8409 95
all 8410
imp 8411 95
imp 8407 8412
imp 8402 8413
+ 5584 0
= 8415 5307
imp 8416 95
all 8417
imp 8418 95
+ 5860 0
+ 5307 8
= 8420 8421
imp 8422 95
all 8423
imp 8424 95
imp 109 8425
imp 8419 8426
all 8427
+ 8366 0
= 8429 113
imp 8430 95
all 8431
imp 8432 95
+ 8366 20
+ 8434 0
= 8435 136
imp 8436 95
all 8437
imp 8438 95
imp 109 8439
imp 8433 8440
all 8441
all 8442
spec 145 5324 688
spec 8443 5264 8444
spec 8428 4409 8445
spec 8414 5198 8446
= 644 859
imp 8448 95
all 8449
imp 8450 95
+ 5287 0
= 8452 8
imp 8453 95
all 8454
imp 8455 95
+ 859 8
= 8398 8457
imp 8458 95
all 8459
imp 8460 95
imp 8456 8461
imp 8451 8462
= 639 565
imp 8464 95
all 8465
imp 8466 95
= 4446 588
imp 8468 95
all 8469
imp 8470 95
imp 109 8471
imp 8467 8472
all 8473
= 559 113
imp 8475 95
all 8476
imp 8477 95
+ 2195 0
= 8479 136
imp 8480 95
all 8481
imp 8482 95
imp 109 8483
imp 8478 8484
all 8485
all 8486
spec 145 113 688
spec 8487 769 8488
spec 8474 235 8489
spec 8463 20 8490
mp 5211 8491 688
mp 5196 8492 688
mp 8397 8447 8493
imp 5848 8407
spec 111 4409 688
spec 8495 5198 8496
mp 5212 8497 688
mp 8392 8494 8498
mp 8339 8387 8499
imp 632 789
spec 111 20 688
spec 8501 0 8502
mp 281 8503 688
mp 122 8500 8504
mp 5276 8334 8505
mp 5263 5267 8506
intro 8507
mp 5245 5253 8508
mp 5228 5240 8509
= 548 20
imp 8511 95
all 8512
imp 8513 95
imp 8514 95
imp 8456 95
imp 8516 5236
spec 343 128 688
spec 8517 8 8518
mp 8515 8519 8508
mp 5224 8510 8520
intro 8521
intro 8522
intro 8523
intro 8524
gen 8525
gen 8526
gen 8527
gen 8528
gen 8529
gen 8530
spec 5220 564 8531
spec 5207 540 8532
spec 5186 237 8533
spec 5165 128 8534
spec 5145 113 8535
spec 5127 8 8536
mp 643 8537 688
mp 685 8538 688
mp 590 8539 688
mp 625 8540 688
intro 8541
= 681 535
imp 8543 95
all 8544
imp 8545 95
= 5118 701
imp 8547 95
all 8548
imp 8549 95
= 11 701
imp 8551 95
all 8552
imp 8553 95
+ 8 533
s 8555
+ 8556 0
+ 701 701
= 8557 8558
imp 8559 95
all 8560
imp 8561 95
imp 8554 8562
imp 8550 8563
= 161 722
imp 8565 95
all 8566
imp 8567 95
= 11 722
imp 8569 95
all 8570
imp 8571 95
+ 8 20
s 8573
+ 8574 0
+ 722 722
= 8575 8576
imp 8577 95
all 8578
imp 8579 95
imp 8572 8580
imp 8568 8581
all 8582
+ 113 534
= 161 8584
imp 8585 95
all 8586
imp 8587 95
= 11 8584
imp 8589 95
all 8590
imp 8591 95
+ 8584 8584
= 8575 8593
imp 8594 95
all 8595
imp 8596 95
imp 8592 8597
imp 8588 8598
all 8599
all 8600
+ 8593 0
= 8602 8573
imp 8603 95
all 8604
imp 8605 95
imp 8606 95
+ 767 767
+ 8608 0
= 8609 8
imp 8610 95
all 8611
imp 8612 95
imp 8613 95
= 10 8608
imp 8615 95
all 8616
imp 8617 95
imp 8614 8618
+ 20 534
+ 8620 8620
spec 233 8621 688
spec 8619 16 8622
+ 8593 8573
s 8624
+ 8625 0
= 8626 8624
imp 8627 95
all 8628
imp 8629 95
+ 8621 16
spec 173 8631 688
+ 160 8
+ 8633 8593
+ 8634 0
= 8635 8624
imp 8636 95
all 8637
imp 8638 95
= 8626 8634
imp 8640 95
all 8641
imp 8642 95
+ 20 113
+ 8608 8644
s 8645
+ 8646 0
+ 258 20
+ 8648 8608
= 8647 8649
imp 8650 95
all 8651
imp 8652 95
+ 8649 0
= 8654 8
imp 8655 95
all 8656
imp 8657 95
= 8647 8
imp 8659 95
all 8660
imp 8661 95
imp 8658 8662
imp 8653 8663
+ 769 769
+ 8665 5198
s 8666
+ 8667 0
= 8668 20
imp 8669 95
all 8670
imp 8671 95
= 8668 8
imp 8673 95
all 8674
imp 8675 95
imp 109 8676
imp 8672 8677
all 8678
+ 10 8621
s 8631
spec 126 8681 688
spec 8679 8680 8682
spec 8664 8631 8683
+ 8681 1
= 8685 8680
spec 8641 1 688
+ 8625 1
= 8688 0
* 534 20
s 894
+ 8690 8691
+ 889 8692
+ 61 8693
= 0 8634
= 8634 0
+ 355 57
+ 889 8697
+ 61 8698
+ 8690 894
+ 907 8700
+ 54 8701
+ 8699 8702
+ 8698 8701
= 8704 8693
+ 908 57
+ 890 8706
* 534 113
+ 8708 894
+ 355 8709
+ 8707 8710
+ 8708 8691
+ 890 8712
= 8711 8713
+ 61 8707
+ 54 8710
+ 8715 8716
+ 61 8713
= 8717 8718
imp 8714 8719
imp 1032 8720
* 534 128
+ 8722 894
+ 908 8723
+ 1280 8724
= 8725 8
+ 61 1280
+ 54 8724
+ 8727 8728
= 8729 958
imp 8726 8730
imp 1032 8731
all 8732
* 534 237
+ 8734 894
+ 909 8735
+ 1293 8736
= 8737 8
+ 61 1293
+ 54 8736
+ 8739 8740
= 8741 372
imp 8738 8742
imp 1051 8743
all 8744
all 8745
+ 1308 113
= 8747 8
+ 5762 1065
= 8749 372
imp 8748 8750
imp 1051 8751
all 8752
all 8753
all 8754
spec 1081 8698 1094
spec 8755 8701 8756
spec 8746 57 8757
spec 8733 8693 8758
spec 8721 0 8759
mp 1032 8760 1100
+ 8697 8700
= 8762 8692
+ 8706 8709
= 8764 8712
+ 61 8706
+ 54 8709
+ 8766 8767
+ 61 8712
= 8768 8769
imp 8765 8770
imp 1032 8771
+ 910 8723
= 8773 8
+ 61 910
+ 54 8723
+ 8775 8776
= 8777 958
imp 8774 8778
imp 1032 8779
all 8780
+ 926 8735
= 8782 8
+ 54 8735
+ 1464 8784
= 8785 372
imp 8783 8786
imp 1051 8787
all 8788
all 8789
+ 949 113
= 8791 8
+ 1472 1065
= 8793 372
imp 8792 8794
imp 1051 8795
all 8796
all 8797
all 8798
spec 1081 8697 1094
spec 8799 8700 8800
spec 8790 57 8801
spec 8781 8692 8802
spec 8772 8 8803
mp 1032 8804 1100
+ 57 894
= 8806 8691
* 534 0
+ 8808 894
+ 1197 8809
+ 8808 8691
= 8810 8811
imp 8807 8812
imp 1789 8813
= 8806 8
+ 8808 8
= 8810 8816
imp 8815 8817
imp 1789 8818
all 8819
= 1788 20
= 8810 372
imp 8815 8822
imp 8821 8823
all 8824
all 8825
+ 8808 113
+ 1197 8827
= 8828 372
imp 2544 8829
imp 8821 8830
all 8831
all 8832
all 8833
+ 1000 8827
= 8835 372
imp 366 8836
imp 8821 8837
all 8838
all 8839
all 8840
all 8841
spec 1019 534 1020
spec 8842 57 8843
spec 8834 894 8844
spec 8826 534 8845
spec 8820 8691 8846
spec 8814 20 8847
mp 1789 8848 1820
= 8806 0
+ 894 57
= 8851 0
s 3357
= 8853 185
refl 8853
law 8855
subst 8854 3357 894 3388 8856
addS 894 1
law 8858
subst 8852 8853 8691 8857 8859
spec 3574 894 3575
subst 8850 8851 8691 8860 8861
mp 8807 8849 8862
mp 8763 8805 8863
mp 8705 8761 8864
= 8621 8702
= 10 8699
+ 889 8707
= 8633 8868
= 8593 0
+ 8868 0
= 8634 8871
imp 8870 8872
imp 8869 8873
= 8648 8
= 8608 0
= 8649 11
imp 8876 8877
imp 8875 8878
all 8879
+ 235 113
= 8881 8
+ 8881 20
= 8883 11
imp 281 8884
imp 8882 8885
all 8886
all 8887
spec 351 10 688
spec 8888 8621 8889
spec 8880 8699 8890
spec 8874 8702 8891
= 8633 0
+ 54 8698
+ 355 1
+ 907 8895
+ 61 8896
+ 8894 8897
+ 8698 8896
= 8899 8698
+ 908 1
+ 355 8901
+ 8707 8902
= 8903 8707
+ 54 8707
+ 61 8902
+ 8905 8906
= 8907 8715
imp 8904 8908
imp 919 8909
+ 1280 1580
= 8911 8
+ 54 1280
+ 61 1580
+ 8913 8914
= 8915 958
imp 8912 8916
imp 919 8917
all 8918
+ 1293 1591
= 8920 8
+ 1419 1705
= 8922 372
imp 8921 8923
imp 963 8924
all 8925
all 8926
+ 1427 992
= 8928 372
imp 8748 8929
imp 963 8930
all 8931
all 8932
all 8933
spec 1008 8698 1021
spec 8934 8896 8935
spec 8927 57 8936
spec 8919 8698 8937
spec 8910 0 8938
mp 919 8939 1027
+ 8697 8895
= 8941 8697
+ 8706 8901
= 8943 8706
+ 54 8901
+ 8766 8945
= 8946 8766
imp 8944 8947
imp 1032 8948
= 2487 8
+ 54 1579
+ 8775 8951
= 8952 958
imp 8950 8953
imp 1032 8954
all 8955
= 2489 8
+ 1464 1750
= 8958 372
imp 8957 8959
imp 1051 8960
all 8961
all 8962
spec 8799 8895 8800
spec 8963 57 8964
spec 8956 8697 8965
spec 8949 8 8966
mp 1032 8967 1100
spec 2532 20 2555
mp 1288 8969 1367
mp 1032 8970 1100
mp 8942 8968 8971
mp 8900 8940 8972
= 0 8897
= 9 8894
+ 907 8707
= 160 8976
+ 8976 0
= 8633 8978
imp 105 8979
imp 8977 8980
= 258 8
= 8648 11
imp 281 8983
imp 8982 8984
all 8985
= 235 8
+ 235 20
= 8988 11
imp 281 8989
imp 8987 8990
all 8991
all 8992
spec 351 9 688
spec 8993 0 8994
spec 8986 8894 8995
spec 8981 8897 8996
= 2579 0
+ 907 8697
+ 54 8999
+ 889 8895
+ 54 9001
+ 9000 9002
+ 8999 9001
= 9004 8698
+ 355 8706
+ 890 8901
+ 9006 9007
= 9008 8707
+ 54 9006
+ 54 9007
+ 9010 9011
= 9012 8905
imp 9009 9013
imp 1288 9014
= 2445 8
+ 54 911
+ 54 2340
+ 9017 9018
= 9019 1316
imp 9016 9020
imp 1288 9021
all 9022
= 2447 8
= 2450 372
imp 9024 9025
imp 1321 9026
all 9027
all 9028
+ 950 113
= 9030 8
+ 1116 1065
= 9032 372
imp 9031 9033
imp 1321 9034
all 9035
all 9036
all 9037
spec 1360 8999 1361
spec 9038 9001 9039
spec 9029 1 9040
spec 9023 8698 9041
spec 9015 0 9042
mp 1288 9043 1367
+ 54 8706
+ 61 8901
+ 9045 9046
= 9047 8766
imp 8944 9048
imp 919 9049
+ 54 910
+ 61 1579
+ 9051 9052
= 9053 958
imp 8950 9054
imp 919 9055
all 9056
= 2492 372
imp 8957 9058
imp 963 9059
all 9060
all 9061
+ 1162 992
= 9063 372
imp 8792 9064
imp 963 9065
all 9066
all 9067
all 9068
spec 1008 8697 1021
spec 9069 8895 9070
spec 9062 57 9071
spec 9057 8697 9072
spec 9050 8 9073
mp 919 9074 1027
mp 8942 9075 8971
mp 9005 9044 9076
= 8 9002
= 57 9000
+ 907 9006
= 57 9080
+ 9080 0
= 2579 9082
imp 281 9083
imp 9081 9084
= 2543 11
imp 632 9086
imp 2572 9087
all 9088
spec 2584 8 2585
spec 9089 9000 9090
spec 9085 9002 9091
= 57 8999
spec 2592 8999 2593
= 57 8697
spec 2597 8697 2598
spec 2602 57 2603
mp 2610 9097 2616
mp 9095 9096 9098
mp 9093 9094 9099
mp 9079 9092 9100
+ 907 9007
= 0 9102
= 9102 0
+ 1 9001
+ 1 9007
= 9106 5
= 9007 0
+ 8 8895
+ 20 8901
= 9110 28
= 8901 0
= 8901 2
refl 8895
law 9114
subst 9113 355 1 2249 9115
subst 9112 1287 1 1871 9116
refl 9109
law 9118
subst 9111 8895 1 9117 9119
+ 0 8901
= 9007 9121
refl 9001
law 9123
subst 9122 889 8 2892 9124
subst 9108 9109 2868 9120 9125
subst 9108 2868 8 2870 9126
refl 9105
law 9128
subst 9107 9001 8 9127 9129
+ 0 9007
= 9102 9131
refl 9002
law 9133
subst 9132 54 1 1920 9134
subst 9104 9105 2862 9130 9135
subst 9104 2862 8 2863 9136
subst 9103 9002 8 9137 9134
mp 9078 9101 9138
subst 8998 9003 8894 9077 9139
spec 353 8 688
subst 1254 2982 8894 9140 9141
mp 8975 8997 9142
+ 889 8902
= 0 9144
= 9144 0
+ 0 8896
+ 8 8902
= 9148 11
= 8902 0
+ 1 8895
+ 1 8901
= 9152 5
refl 9151
law 9154
subst 9153 8895 1 9117 9155
= 8902 9121
refl 8896
law 9158
subst 9157 907 1 1909 9159
subst 9150 9151 1287 9156 9160
subst 9150 1287 1 1871 9161
refl 9147
law 9163
subst 9149 8896 1 9162 9164
+ 0 8902
= 9144 9166
refl 8897
law 9168
subst 9167 61 0 3162 9169
subst 9146 9147 2 9165 9170
subst 9146 2 0 3140 9171
subst 9145 8897 0 9172 9169
mp 8974 9143 9173
subst 8893 8898 8699 8973 9174
mp 8867 8892 9175
+ 890 534
+ 907 9177
+ 54 9178
+ 9179 9179
+ 9178 9178
= 9181 8701
+ 891 534
+ 355 9183
+ 9184 9184
= 9185 8710
+ 54 9184
+ 9187 9187
= 9188 8716
imp 9186 9189
imp 1288 9190
+ 1276 1276
= 9192 8
+ 54 1276
+ 9194 9194
= 9195 1316
imp 9193 9196
imp 1288 9197
all 9198
+ 1290 1290
= 9200 8
+ 1706 1706
= 9202 372
imp 9201 9203
imp 1321 9204
all 9205
all 9206
+ 1305 113
= 9208 8
+ 1714 1065
= 9210 372
imp 9209 9211
imp 1321 9212
all 9213
all 9214
all 9215
spec 1360 9178 1361
spec 9216 9178 9217
spec 9207 1 9218
spec 9199 8701 9219
spec 9191 0 9220
mp 1288 9221 1367
+ 9177 9177
= 9223 8700
+ 9183 9183
= 9225 8709
+ 54 9183
+ 9227 9227
= 9228 8767
imp 9226 9229
imp 1288 9230
+ 1275 1275
= 9232 8
+ 54 1275
+ 9234 9234
= 9235 1316
imp 9233 9236
imp 1288 9237
all 9238
+ 1289 1289
= 9240 8
+ 1463 1463
= 9242 372
imp 9241 9243
imp 1321 9244
all 9245
all 9246
+ 1304 113
= 9248 8
+ 1471 1065
= 9250 372
imp 9249 9251
imp 1321 9252
all 9253
all 9254
all 9255
spec 1360 9177 1361
spec 9256 9177 9257
spec 9247 1 9258
spec 9239 8700 9259
spec 9231 8 9260
mp 1288 9261 1367
+ 534 534
= 9263 894
+ 57 57
= 9265 534
+ 1506 1506
= 9267 8809
imp 9264 9268
imp 9266 9269
= 9263 8
= 9267 8816
imp 9271 9272
imp 9266 9273
all 9274
= 9265 20
= 9267 372
imp 9271 9277
imp 9276 9278
all 9279
all 9280
+ 1506 992
= 9282 372
imp 1522 9283
imp 9276 9284
all 9285
all 9286
all 9287
+ 1073 992
= 9289 372
imp 366 9290
imp 9276 9291
all 9292
all 9293
all 9294
all 9295
spec 1092 57 1093
spec 9296 534 9297
spec 9288 534 9298
spec 9281 534 9299
spec 9275 894 9300
spec 9270 20 9301
= 9265 0
s 1031
= 9304 185
refl 9304
law 9306
subst 9305 1031 57 1100 9307
addS 57 1
law 9309
subst 9303 9304 534 9308 9310
mp 9266 9302 9311
= 9263 0
s 1504
= 9314 185
refl 9314
law 9316
subst 9315 1504 893 1546 9317
addS 534 57
law 9319
subst 9313 9314 894 9318 9320
mp 9264 9312 9321
mp 9224 9262 9322
mp 9182 9222 9323
= 8620 9179
+ 907 9184
= 8584 9326
= 8584 0
+ 9326 0
= 8593 9329
imp 9328 9330
imp 9327 9331
= 767 8
= 767 0
= 8608 11
imp 9334 9335
imp 9333 9336
all 9337
= 769 8
= 5264 11
imp 281 9340
imp 9339 9341
all 9342
all 9343
spec 351 8620 688
spec 9344 8620 9345
spec 9338 9179 9346
spec 9332 9179 9347
+ 890 1
+ 907 9349
+ 54 9350
+ 355 534
+ 907 9352
+ 54 9353
+ 9351 9354
+ 9350 9353
= 9356 9178
+ 891 1
+ 355 9358
+ 908 534
+ 355 9360
+ 9359 9361
= 9362 9184
+ 54 9359
+ 54 9361
+ 9364 9365
= 9366 9187
imp 9363 9367
imp 1288 9368
= 2057 8
+ 54 1929
+ 54 1934
+ 9371 9372
= 9373 1316
imp 9370 9374
imp 1288 9375
all 9376
= 2059 8
= 2063 372
imp 9378 9379
imp 1321 9380
all 9381
all 9382
+ 1958 113
= 9384 8
+ 2069 1065
= 9386 372
imp 9385 9387
imp 1321 9388
all 9389
all 9390
all 9391
spec 1360 9350 1361
spec 9392 9353 9393
spec 9383 1 9394
spec 9377 9178 9395
spec 9369 0 9396
mp 1288 9397 1367
+ 9349 9352
= 9399 9177
+ 9358 9360
= 9401 9183
+ 54 9358
+ 54 9360
+ 9403 9404
= 9405 9227
imp 9402 9406
imp 1288 9407
= 2102 8
+ 54 1928
+ 54 1933
+ 9410 9411
= 9412 1316
imp 9409 9413
imp 1288 9414
all 9415
= 2104 8
= 2108 372
imp 9417 9418
imp 1321 9419
all 9420
all 9421
+ 1957 113
= 9423 8
+ 2114 1065
= 9425 372
imp 9424 9426
imp 1321 9427
all 9428
all 9429
all 9430
spec 1360 9349 1361
spec 9431 9352 9432
spec 9422 1 9433
spec 9416 9177 9434
spec 9408 8 9435
mp 1288 9436 1367
spec 2152 20 2172
mp 1032 9438 1100
mp 1789 9439 1820
mp 9400 9437 9440
mp 9357 9398 9441
= 534 9354
= 20 9351
+ 907 9359
= 113 9445
+ 9445 0
= 8584 9447
imp 2184 9448
imp 9446 9449
= 767 11
imp 2184 9451
imp 625 9452
all 9453
spec 1846 534 1847
spec 9454 9351 9455
spec 9450 9354 9456
= 0 9445
= 9445 0
+ 1 9350
+ 1 9359
= 9461 5
= 9359 0
+ 1 9349
+ 1 9358
= 9465 5
= 9358 0
= 9358 2
refl 9349
law 9469
subst 9468 890 20 1898 9470
subst 9467 1863 20 1865 9471
refl 9464
law 9473
subst 9466 9349 20 9472 9474
+ 0 9358
= 9359 9476
refl 9350
law 9478
subst 9477 907 1 1909 9479
subst 9463 9464 1853 9475 9480
subst 9463 1853 20 1854 9481
refl 9460
law 9483
subst 9462 9350 20 9482 9484
+ 0 9359
= 9445 9486
refl 9351
law 9488
subst 9487 54 1 1920 9489
subst 9459 9460 1853 9485 9490
subst 9459 1853 20 1854 9491
subst 9458 9351 20 9492 9489
mp 9444 9457 9493
= 534 9353
spec 2280 9353 2282
= 534 9352
spec 2286 9352 2292
spec 2296 534 2302
mp 2314 9499 2325
mp 9497 9498 9500
mp 9495 9496 9501
mp 9443 9494 9502
subst 9328 9355 9179 9442 9503
mp 9325 9348 9504
mp 9325 9505 9504
subst 8870 9180 8702 9324 9506
mp 8866 9176 9507
subst 8696 8703 8694 8865 9508
refl 8680
law 9510
subst 8695 8680 8694 9509 9511
+ 54 8896
+ 8694 9513
+ 8693 8896
= 9515 8693
+ 8713 8902
= 9517 8713
+ 54 8902
+ 8718 9519
= 9520 8718
imp 9518 9521
imp 1032 9522
+ 8722 8691
+ 891 9524
+ 9525 1580
= 9526 8
+ 61 9525
+ 54 1580
+ 9528 9529
= 9530 958
imp 9527 9531
imp 1032 9532
all 9533
+ 8734 8691
+ 892 9535
+ 9536 1591
= 9537 8
+ 61 9536
+ 9539 2734
= 9540 372
imp 9538 9541
imp 1051 9542
all 9543
all 9544
* 534 362
+ 9546 8691
+ 920 9547
+ 9548 113
= 9549 8
+ 61 9548
+ 9551 1065
= 9552 372
imp 9550 9553
imp 1051 9554
all 9555
all 9556
all 9557
spec 1081 8693 1094
spec 9558 8896 9559
spec 9545 57 9560
spec 9534 8693 9561
spec 9523 0 9562
mp 1032 9563 1100
+ 8692 8895
= 9565 8692
+ 8712 8901
= 9567 8712
+ 8769 8945
= 9569 8769
imp 9568 9570
imp 1032 9571
+ 9524 1579
= 9573 8
+ 61 9524
+ 9575 8951
= 9576 958
imp 9574 9577
imp 1032 9578
all 9579
+ 9535 1590
= 9581 8
+ 61 9535
+ 9583 1750
= 9584 372
imp 9582 9585
imp 1051 9586
all 9587
all 9588
+ 9547 113
= 9590 8
+ 61 9547
+ 9592 1065
= 9593 372
imp 9591 9594
imp 1051 9595
all 9596
all 9597
all 9598
spec 1081 8692 1094
spec 9599 8895 9600
spec 9589 57 9601
spec 9580 8692 9602
spec 9572 8 9603
mp 1032 9604 1100
+ 8691 1
= 9606 8691
+ 8811 1790
= 9608 8811
imp 9607 9609
imp 6714 9610
= 9606 8
= 9608 8816
imp 9612 9613
imp 6714 9614
all 9615
= 1537 20
= 9608 372
imp 9612 9618
imp 9617 9619
all 9620
all 9621
+ 8691 113
= 9623 8
+ 8811 1065
= 9625 372
imp 9624 9626
imp 9617 9627
all 9628
all 9629
all 9630
+ 8808 128
+ 9632 1065
= 9633 372
imp 366 9634
imp 9617 9635
all 9636
all 9637
all 9638
all 9639
+ 534 237
= 9641 20
+ 9632 370
= 9643 372
imp 366 9644
imp 9642 9645
all 9646
all 9647
all 9648
all 9649
all 9650
spec 381 534 688
spec 9651 1 9652
spec 9640 8691 9653
spec 9631 1 9654
spec 9622 534 9655
spec 9616 8691 9656
spec 9611 20 9657
mp 6714 9658 1540
spec 3 8691 688
mp 9607 9659 9660
mp 9566 9605 9661
mp 9516 9564 9662
= 1 9513
= 8681 8694
+ 889 8713
= 8625 9666
+ 9666 0
= 8688 9668
imp 4998 9669
imp 9667 9670
= 8646 8
+ 8646 1
= 9673 11
imp 4998 9674
imp 9672 9675
all 9676
= 8667 8
+ 8667 20
= 9679 11
imp 281 9680
imp 9678 9681
all 9682
all 9683
spec 351 8681 688
spec 9684 1 9685
spec 9677 8694 9686
spec 9671 9513 9687
= 8625 0
+ 57 8631
+ 57 8624
= 9691 0
+ 889 8700
+ 61 9693
+ 9000 9694
+ 8999 9693
= 9696 8693
+ 890 8709
+ 9006 9698
= 9699 8713
+ 61 9698
+ 9010 9701
= 9702 8718
imp 9700 9703
imp 919 9704
+ 891 8723
+ 911 9706
= 9707 8
+ 61 9706
+ 9017 9709
= 9710 958
imp 9708 9711
imp 919 9712
all 9713
+ 892 8735
+ 927 9715
= 9716 8
+ 61 9715
+ 1107 9718
= 9719 372
imp 9717 9720
imp 963 9721
all 9722
all 9723
+ 1116 992
= 9725 372
imp 9031 9726
imp 963 9727
all 9728
all 9729
all 9730
spec 1008 8999 1021
spec 9731 9693 9732
spec 9724 57 9733
spec 9714 8693 9734
spec 9705 0 9735
mp 919 9736 1027
+ 61 8709
+ 9045 9738
= 9739 8769
imp 8765 9740
imp 919 9741
+ 61 8723
+ 9051 9743
= 9744 958
imp 8774 9745
imp 919 9746
all 9747
+ 61 8735
+ 1153 9749
= 9750 372
imp 8783 9751
imp 963 9752
all 9753
all 9754
spec 9069 8700 9070
spec 9755 57 9756
spec 9748 8692 9757
spec 9742 8 9758
mp 919 9759 1027
mp 8763 9760 8863
mp 9697 9737 9761
= 8631 9694
= 8624 0
= 9691 9082
imp 9764 9765
imp 9081 9766
= 8645 0
+ 57 8645
= 9769 11
imp 9768 9770
imp 2572 9771
all 9772
spec 2584 8631 2585
spec 9773 9000 9774
spec 9767 9694 9775
mp 9079 9776 9100
+ 61 9001
+ 8702 9778
+ 8701 9001
= 9780 9693
+ 8710 9007
= 9782 9698
+ 61 9007
+ 8716 9784
= 9785 9701
imp 9783 9786
imp 919 9787
+ 8724 2340
= 9789 8
+ 61 2340
+ 8728 9791
= 9792 958
imp 9790 9793
imp 919 9794
all 9795
+ 8736 2347
= 9797 8
+ 61 2347
+ 8740 9799
= 9800 372
imp 9798 9801
imp 963 9802
all 9803
all 9804
+ 9546 894
+ 925 9806
+ 9807 113
= 9808 8
+ 54 9807
+ 9810 992
= 9811 372
imp 9809 9812
imp 963 9813
all 9814
all 9815
all 9816
spec 1008 8701 1021
spec 9817 9001 9818
spec 9805 57 9819
spec 9796 9693 9820
spec 9788 0 9821
mp 919 9822 1027
+ 8700 8895
= 9824 8700
+ 8709 8901
= 9826 8709
+ 8767 9046
= 9828 9738
imp 9827 9829
imp 919 9830
+ 8723 1579
= 9832 8
+ 8776 9052
= 9834 958
imp 9833 9835
imp 919 9836
all 9837
+ 8735 1590
= 9839 8
+ 8784 2491
= 9841 372
imp 9840 9842
imp 963 9843
all 9844
all 9845
+ 9806 113
= 9847 8
+ 54 9806
+ 9849 992
= 9850 372
imp 9848 9851
imp 963 9852
all 9853
all 9854
all 9855
spec 1008 8700 1021
spec 9856 8895 9857
spec 9846 57 9858
spec 9838 8700 9859
spec 9831 8 9860
mp 919 9861 1027
+ 8809 1790
= 9863 8809
imp 3358 9864
imp 6714 9865
= 9863 8816
imp 3363 9867
imp 6714 9868
all 9869
= 9863 372
imp 3363 9871
imp 9617 9872
all 9873
all 9874
+ 8809 1065
= 9876 372
imp 3374 9877
imp 9617 9878
all 9879
all 9880
all 9881
spec 9640 894 9653
spec 9882 1 9883
spec 9875 534 9884
spec 9870 894 9885
spec 9866 20 9886
mp 6714 9887 1540
mp 3358 9888 3388
mp 9825 9862 9889
mp 9781 9823 9890
= 16 9778
+ 907 8710
= 8593 9893
= 8573 0
+ 9893 0
= 8624 9896
imp 9895 9897
imp 9894 9898
= 8608 8
= 8644 0
= 8645 11
imp 9901 9902
imp 9900 9903
all 9904
= 8665 8
+ 8665 20
= 9907 11
imp 281 9908
imp 9906 9909
all 9910
all 9911
spec 351 8621 688
spec 9912 16 9913
spec 9905 8702 9914
spec 9899 9778 9915
mp 8866 9916 9507
+ 8897 9002
+ 8896 9001
= 9919 9001
+ 8902 9007
= 9921 9007
+ 8906 9011
= 9923 9784
imp 9922 9924
imp 1032 9925
= 2730 8
+ 8914 9018
= 9928 958
imp 9927 9929
imp 1032 9930
all 9931
= 2732 8
+ 1705 2449
= 9934 372
imp 9933 9935
imp 1051 9936
all 9937
all 9938
+ 1605 113
= 9940 8
+ 1713 1065
= 9942 372
imp 9941 9943
imp 1051 9944
all 9945
all 9946
all 9947
spec 1081 8896 1094
spec 9948 9001 9949
spec 9939 57 9950
spec 9932 9001 9951
spec 9926 0 9952
mp 1032 9953 1100
+ 8895 8895
= 9955 8895
+ 8901 8901
= 9957 8901
+ 8945 9046
= 9959 9046
imp 9958 9960
imp 919 9961
= 2770 8
+ 8951 9052
= 9964 958
imp 9963 9965
imp 919 9966
all 9967
= 2772 8
= 2774 372
imp 9969 9970
imp 963 9971
all 9972
all 9973
+ 1604 113
= 9975 8
+ 1757 992
= 9977 372
imp 9976 9978
imp 963 9979
all 9980
all 9981
all 9982
spec 1008 8895 1021
spec 9983 8895 9984
spec 9974 57 9985
spec 9968 8895 9986
spec 9962 8 9987
mp 919 9988 1027
spec 2809 20 2830
mp 1288 9990 1367
mp 1288 9991 1367
mp 9956 9989 9992
mp 9920 9954 9993
= 8 9144
+ 9144 0
= 8573 9996
imp 281 9997
imp 9995 9998
= 8644 11
imp 632 10000
imp 40 10001
all 10002
spec 350 8 4735
spec 10003 8897 10004
spec 9999 9002 10005
mp 8974 10006 9173
mp 9078 10007 9138
subst 9895 9918 9778 9994 10008
mp 9892 9917 10009
subst 9764 9779 9694 9891 10010
mp 9763 9777 10011
subst 9692 9695 8694 9762 10012
spec 353 8631 688
subst 9689 9690 8694 10013 10014
mp 9665 9688 10015
= 1 8896
spec 5000 8896 5001
= 1 8895
spec 5005 8895 5006
spec 5010 1 5011
mp 5018 10021 5024
mp 10019 10020 10022
mp 10017 10018 10023
mp 9664 10016 10024
subst 8689 9514 8694 9663 10025
subst 8689 8694 8680 9512 10026
mp 8686 8687 10027
intro 10028
mp 8643 8684 10029
+ 8633 0
= 10031 8593
imp 10032 95
all 10033
imp 10034 95
+ 8648 0
= 10036 8608
imp 10037 95
all 10038
imp 10039 95
+ 8608 8
= 8654 10041
imp 10042 95
all 10043
imp 10044 95
imp 8613 10045
imp 10040 10046
+ 8881 0
= 10048 8665
imp 10049 95
all 10050
imp 10051 95
+ 8883 0
+ 8665 8
= 10053 10054
imp 10055 95
all 10056
imp 10057 95
imp 109 10058
imp 10052 10059
all 10060
+ 238 128
+ 10062 0
= 10063 113
imp 10064 95
all 10065
imp 10066 95
+ 10062 20
+ 10068 0
= 10069 136
imp 10070 95
all 10071
imp 10072 95
imp 109 10073
imp 10067 10074
all 10075
all 10076
spec 145 10 688
spec 10077 8621 10078
spec 10061 8621 10079
spec 10047 16 10080
= 259 767
imp 10082 95
all 10083
imp 10084 95
+ 767 8
= 10036 10086
imp 10087 95
all 10088
imp 10089 95
imp 109 10090
imp 10085 10091
= 236 769
imp 10093 95
all 10094
imp 10095 95
+ 8988 0
+ 769 8
= 10097 10098
imp 10099 95
all 10100
imp 10101 95
imp 109 10102
imp 10096 10103
all 10104
+ 238 20
+ 10106 0
= 10107 136
imp 10108 95
all 10109
imp 10110 95
imp 109 10111
imp 5196 10112
all 10113
all 10114
spec 145 9 688
spec 10115 8620 10116
spec 10105 0 10117
spec 10092 8620 10118
mp 8588 10119 688
mp 8592 10120 688
mp 10035 10081 10121
mp 8606 10122 688
mp 8639 10030 10123
mp 8630 8632 10124
intro 10125
mp 8607 8623 10126
intro 10127
intro 10128
gen 10129
gen 10130
gen 10131
spec 8601 564 10132
spec 8583 540 10133
spec 8564 237 10134
mp 8546 10135 688
mp 643 10136 688
mp 624 688 10137
mp 625 8542 10138
intro 10139
mp 587 688 688
mp 626 10140 10141
intro 10142
mp 590 10143 10141
mp 679 688 10144
intro 10145
mp 689 5112 10146
intro 10147
dne 10148
intro 10149
= 610 701
imp 10151 95
all 10152
imp 10153 95
imp 5105 10154
= 10 8620
imp 10156 95
all 10157
imp 10158 95
= 610 8620
imp 10160 95
all 10161
imp 10162 95
imp 10159 10163
all 10164
+ 8620 0
= 10166 57
imp 10167 95
all 10168
imp 10169 95
imp 10170 95
+ 8584 0
= 10172 8
imp 10173 95
all 10174
imp 10175 95
imp 10176 95
= 10 8584
imp 10178 95
all 10179
imp 10180 95
imp 10177 10181
+ 8 534
spec 233 10183 688
spec 10182 57 10184
= 610 57
imp 10186 95
all 10187
imp 10188 95
spec 173 57 688
= 610 8584
imp 10191 95
all 10192
imp 10193 95
= 610 8
imp 10195 95
all 10196
imp 10197 95
imp 10176 10198
imp 10194 10199
= 610 20
imp 10201 95
all 10202
imp 10203 95
imp 109 10198
imp 10204 10205
all 10206
spec 126 534 688
spec 10207 10183 10208
spec 10200 57 10209
+ 534 8
= 10211 10183
spec 10161 8 688
+ 534 20
= 10214 0
+ 889 534
+ 54 10216
= 0 8620
= 8620 0
+ 889 1
+ 54 10220
+ 907 534
+ 54 10222
+ 10221 10223
+ 10220 10222
= 10225 10216
+ 54 9349
+ 54 9352
+ 10227 10228
+ 54 9177
= 10229 10230
imp 9400 10231
imp 1288 10232
= 9401 8
= 9405 1316
imp 10234 10235
imp 1288 10236
all 10237
= 9412 372
imp 9409 10239
imp 1321 10240
all 10241
all 10242
+ 1941 113
= 10244 8
+ 2106 1065
= 10246 372
imp 10245 10247
imp 1321 10248
all 10249
all 10250
all 10251
spec 1360 10220 1361
spec 10252 10222 10253
spec 10243 1 10254
spec 10238 10216 10255
spec 10233 0 10256
mp 1288 10257 1367
spec 2152 8 2172
mp 1032 10259 1100
mp 1789 10260 1820
mp 10226 10258 10261
= 534 10223
= 8 10221
= 20 9350
+ 9350 0
= 8620 10266
imp 2184 10267
imp 10265 10268
= 8584 11
imp 2184 10270
imp 280 10271
all 10272
spec 2855 534 2856
spec 10273 10221 10274
spec 10269 10223 10275
= 0 9350
= 9350 0
+ 1 10220
= 9464 5
= 9349 0
= 9349 2
refl 10220
law 10283
subst 10282 889 8 2892 10284
subst 10281 2868 8 2870 10285
refl 10279
law 10287
subst 10280 10220 8 10286 10288
+ 0 9349
= 9350 10290
refl 10221
law 10292
subst 10291 54 1 1920 10293
subst 10278 10279 2862 10289 10294
subst 10278 2862 8 2863 10295
subst 10277 10221 8 10296 10293
mp 10264 10276 10297
= 534 10222
spec 2280 10222 2282
spec 2286 534 2292
mp 2314 10301 2325
mp 10299 10300 10302
mp 10263 10298 10303
subst 10219 10224 10217 10262 10304
refl 10183
law 10306
subst 10218 10183 10217 10305 10307
+ 10223 10221
+ 10222 10220
= 10310 10216
+ 9352 9349
= 10312 9177
+ 10228 10227
= 10314 10230
imp 10313 10315
imp 1288 10316
+ 9360 9358
= 10318 8
+ 9404 9403
= 10320 1316
imp 10319 10321
imp 1288 10322
all 10323
+ 1933 1928
= 10325 8
+ 9411 9410
= 10327 372
imp 10326 10328
imp 1321 10329
all 10330
all 10331
+ 1945 113
= 10333 8
+ 2107 1065
= 10335 372
imp 10334 10336
imp 1321 10337
all 10338
all 10339
all 10340
spec 1360 10222 1361
spec 10341 10220 10342
spec 10332 1 10343
spec 10324 10216 10344
spec 10317 0 10345
mp 1288 10346 1367
+ 2148 2147
= 10348 1506
imp 6714 10349
imp 919 10350
= 10348 958
imp 6719 10352
imp 919 10353
all 10354
= 10348 372
imp 6719 10356
imp 963 10357
all 10358
all 10359
+ 2148 992
= 10361 372
imp 1522 10362
imp 963 10363
all 10364
all 10365
all 10366
spec 1008 534 1021
spec 10367 1 10368
spec 10360 57 10369
spec 10355 534 10370
spec 10351 8 10371
mp 919 10372 1027
mp 6714 10373 1540
mp 10311 10347 10374
+ 9353 0
= 10214 10376
imp 281 10377
imp 9495 10378
= 534 8
= 1521 11
imp 632 10381
imp 10380 10382
all 10383
= 10214 11
imp 281 10385
imp 10380 10386
all 10387
all 10388
spec 351 534 688
spec 10389 8 10390
spec 10384 10223 10391
spec 10379 10221 10392
+ 907 57
+ 54 10394
+ 10395 10395
+ 10394 10394
= 10397 10222
+ 8697 8697
= 10399 9352
+ 54 8697
+ 10401 10401
= 10402 10228
imp 10400 10403
imp 1288 10404
+ 8706 8706
= 10406 8
+ 9045 9045
= 10408 1316
imp 10407 10409
imp 1288 10410
all 10411
+ 910 910
= 10413 8
+ 9051 9051
= 10415 372
imp 10414 10416
imp 1321 10417
all 10418
all 10419
+ 926 113
= 10421 8
+ 1153 1065
= 10423 372
imp 10422 10424
imp 1321 10425
all 10426
all 10427
all 10428
spec 1360 10394 1361
spec 10429 10394 10430
spec 10420 1 10431
spec 10412 10222 10432
spec 10405 0 10433
mp 1288 10434 1367
+ 1197 1197
= 10436 2148
imp 9266 10437
imp 1288 10438
= 9265 8
= 10436 1316
imp 10440 10441
imp 1288 10442
all 10443
= 10436 372
imp 10440 10445
imp 1321 10446
all 10447
all 10448
spec 2551 57 2552
spec 10449 1 10450
spec 10444 534 10451
spec 10439 8 10452
mp 1288 10453 1367
mp 9266 10454 9311
mp 10398 10435 10455
= 57 10395
+ 8999 0
= 9265 10458
imp 2590 10459
imp 9093 10460
= 9265 11
imp 2590 10462
imp 2572 10463
all 10464
spec 2584 57 2585
spec 10465 10395 10466
spec 10461 10395 10467
= 57 10394
spec 2592 10394 2593
spec 2597 57 2598
mp 2610 10471 2616
mp 10469 10470 10472
mp 10457 10468 10473
mp 10457 10474 10473
subst 9303 10396 10223 10456 10475
spec 353 57 688
subst 2184 9265 10223 10476 10477
mp 10263 10393 10478
mp 10264 10479 10297
subst 10215 10309 10217 10375 10480
subst 10215 10217 10183 10308 10481
mp 10212 10213 10482
intro 10483
mp 10163 10210 10484
mp 10170 10485 688
mp 10189 10190 10486
intro 10487
mp 10171 10185 10488
intro 10489
gen 10490
gen 10491
spec 10165 564 10492
spec 10155 540 10493
mp 8546 10494 688
mp 668 688 10495
mp 669 10150 10496
intro 10497
= 5 701
imp 10499 95
all 10500
imp 10501 95
imp 5105 10502
= 5 8620
imp 10504 95
all 10505
imp 10506 95
imp 10159 10507
all 10508
s 8620
+ 10510 0
= 10511 1
imp 10512 95
all 10513
imp 10514 95
imp 10515 95
s 8584
+ 10517 0
= 10518 8
imp 10519 95
all 10520
imp 10521 95
imp 10522 95
imp 10523 8592
spec 343 10183 688
spec 10524 1 10525
= 221 1
imp 10527 95
all 10528
imp 10529 95
spec 173 1 688
= 221 10510
imp 10532 95
all 10533
imp 10534 95
= 221 10517
imp 10536 95
all 10537
imp 10538 95
imp 10522 225
imp 10539 10540
imp 109 225
imp 471 10542
all 10543
s 10183
spec 126 57 688
spec 10544 10545 10546
spec 10541 1 10547
+ 57 10211
= 10549 10545
spec 10533 10211 688
+ 57 10214
= 10552 0
+ 889 893
+ 54 10554
= 0 10510
= 10510 0
+ 57 10183
+ 57 8620
= 10559 0
+ 10395 10217
+ 10394 10216
= 10562 10554
+ 8697 9177
+ 890 893
= 10564 10565
+ 10401 10230
+ 54 10565
= 10567 10568
imp 10566 10569
imp 1288 10570
+ 8706 9183
= 10572 8
+ 9045 9227
= 10574 1316
imp 10573 10575
imp 1288 10576
all 10577
= 3966 8
+ 9051 9234
= 10580 372
imp 10579 10581
imp 1321 10582
all 10583
all 10584
spec 10429 10216 10430
spec 10585 1 10586
spec 10578 10554 10587
spec 10571 0 10588
mp 1288 10589 1367
spec 3999 8 4012
mp 919 10591 1027
mp 3995 10592 4017
mp 10563 10590 10593
= 10183 10217
= 10559 10458
imp 10219 10596
imp 9093 10597
+ 57 8584
= 10599 11
imp 9328 10600
imp 2572 10601
all 10602
spec 2584 10183 2585
spec 10603 10395 10604
spec 10598 10217 10605
mp 10457 10606 10473
mp 10595 10607 10305
subst 10560 10561 10555 10594 10608
spec 353 10183 688
subst 10557 10558 10555 10609 10610
refl 10545
law 10612
subst 10556 10545 10555 10611 10613
= 10211 10217
= 10552 10458
imp 10215 10616
imp 9093 10617
= 1521 0
+ 57 1521
= 10620 11
imp 10619 10621
imp 2572 10622
all 10623
spec 2584 10211 2585
spec 10624 10395 10625
spec 10618 10217 10626
= 1031 0
+ 907 1
+ 54 10629
+ 10395 10630
+ 10394 10629
= 10632 10394
+ 54 8895
+ 10401 10634
= 10635 10401
imp 8942 10636
imp 1288 10637
= 8943 8
+ 9045 8945
= 10640 1316
imp 10639 10641
imp 1288 10642
all 10643
+ 9051 8951
= 10645 372
imp 8950 10646
imp 1321 10647
all 10648
all 10649
spec 10429 10629 10430
spec 10650 1 10651
spec 10644 10394 10652
spec 10638 0 10653
mp 1288 10654 1367
spec 2532 8 2555
mp 1288 10656 1367
mp 1032 10657 1100
mp 10633 10655 10658
= 1 10630
= 1031 10458
imp 4998 10661
imp 9093 10662
= 1031 11
imp 4998 10664
imp 2572 10665
all 10666
spec 2584 1 2585
spec 10667 10395 10668
spec 10663 10630 10669
mp 10457 10670 10473
= 1 10629
spec 5000 10629 5001
spec 5005 1 5006
mp 5018 10674 5024
mp 10672 10673 10675
mp 10660 10671 10676
subst 10628 10631 10395 10659 10677
spec 353 1 688
subst 2590 1031 10395 10678 10679
mp 10457 10627 10680
mp 10263 10393 10303
mp 10264 10682 10297
subst 10215 10309 10217 10375 10683
mp 10615 10681 10684
subst 10553 10561 10555 10594 10685
subst 10553 10555 10545 10614 10686
mp 10550 10551 10687
intro 10688
mp 10535 10548 10689
mp 10515 10690 688
mp 10530 10531 10691
intro 10692
mp 10516 10526 10693
intro 10694
gen 10695
gen 10696
spec 10509 564 10697
spec 10503 540 10698
mp 8546 10699 688
mp 608 688 10700
mp 183 10498 10701
intro 10702
= 221 701
imp 10704 95
all 10705
imp 10706 95
imp 5105 10707
= 221 8620
imp 10709 95
all 10710
imp 10711 95
imp 10159 10712
all 10713
= 10511 57
imp 10715 95
all 10716
imp 10717 95
imp 10718 95
spec 10524 57 10525
= 610 10510
imp 10721 95
all 10722
imp 10723 95
= 610 10517
imp 10725 95
all 10726
imp 10727 95
imp 10522 10198
imp 10728 10729
spec 10207 10545 10208
spec 10730 57 10731
+ 534 2982
= 10733 10545
spec 10722 2982 688
+ 534 2579
= 10736 0
+ 889 57
+ 54 10738
+ 10223 10739
+ 10222 10738
= 10741 10554
+ 890 57
+ 9352 10743
= 10744 10565
+ 54 10743
+ 10228 10746
= 10747 10568
imp 10745 10748
imp 1288 10749
+ 891 57
+ 9360 10751
= 10752 8
+ 54 10751
+ 9404 10754
= 10755 1316
imp 10753 10756
imp 1288 10757
all 10758
+ 892 57
+ 1933 10760
= 10761 8
+ 54 10760
+ 9411 10763
= 10764 372
imp 10762 10765
imp 1321 10766
all 10767
all 10768
spec 10341 10738 10342
spec 10769 1 10770
spec 10759 10554 10771
spec 10750 0 10772
mp 1288 10773 1367
+ 61 57
+ 2148 10775
= 10776 1196
imp 1505 10777
imp 919 10778
= 10776 958
imp 1511 10780
imp 919 10781
all 10782
= 10776 372
imp 1511 10784
imp 963 10785
all 10786
all 10787
spec 10367 57 10368
spec 10788 57 10789
spec 10783 893 10790
spec 10779 8 10791
mp 919 10792 1027
mp 1505 10793 1546
mp 10742 10774 10794
= 2982 10739
= 10736 10376
imp 8998 10797
imp 9495 10798
= 2543 0
+ 534 2543
= 10801 11
imp 10800 10802
imp 10380 10803
all 10804
spec 10389 2982 10390
spec 10805 10223 10806
spec 10799 10739 10807
mp 10263 10808 10478
+ 10395 10221
+ 10394 10220
= 10811 10738
+ 8697 9349
= 10813 10743
+ 10401 10227
= 10815 10746
imp 10814 10816
imp 1288 10817
+ 8706 9358
= 10819 8
+ 9045 9403
= 10821 1316
imp 10820 10822
imp 1288 10823
all 10824
+ 910 1928
= 10826 8
+ 9051 9410
= 10828 372
imp 10827 10829
imp 1321 10830
all 10831
all 10832
spec 10429 10220 10430
spec 10833 1 10834
spec 10825 10738 10835
spec 10818 0 10836
mp 1288 10837 1367
+ 1197 2147
= 10839 10775
imp 1032 10840
imp 919 10841
= 10839 958
imp 2533 10843
imp 919 10844
all 10845
= 10839 372
imp 2533 10847
imp 963 10848
all 10849
all 10850
spec 3565 1 3566
spec 10851 57 10852
spec 10846 57 10853
spec 10842 8 10854
mp 919 10855 1027
mp 1032 10856 1100
mp 10812 10838 10857
= 2579 10458
imp 281 10859
imp 9093 10860
spec 9089 10395 9090
spec 10861 10221 10862
mp 10457 10863 10473
mp 10264 10864 10297
subst 8998 10810 10739 10858 10865
mp 10796 10809 10866
subst 10737 10740 10555 10795 10867
subst 10737 10555 10545 10614 10868
mp 10734 10735 10869
intro 10870
mp 10724 10732 10871
mp 10718 10872 688
mp 10189 10190 10873
intro 10874
mp 10719 10720 10875
intro 10876
gen 10877
gen 10878
spec 10714 564 10879
spec 10708 540 10880
mp 8546 10881 688
mp 539 688 10882
mp 293 10703 10883
intro 10884
= 11 57
imp 10886 95
all 10887
imp 10888 95
imp 10889 8554
= 11 8620
imp 10891 95
all 10892
imp 10893 95
imp 10889 10894
all 10895
= 10511 8
imp 10897 95
all 10898
imp 10899 95
imp 10900 95
spec 10524 0 10525
s 2982
+ 10903 0
= 10904 2982
imp 10905 95
all 10906
imp 10907 95
spec 173 221 688
+ 8 10510
+ 10910 0
= 10911 2982
imp 10912 95
all 10913
imp 10914 95
= 10904 10910
imp 10916 95
all 10917
imp 10918 95
s 2579
+ 10920 0
+ 20 10517
= 10921 10922
imp 10923 95
all 10924
imp 10925 95
+ 10922 0
= 10927 8
imp 10928 95
all 10929
imp 10930 95
= 10921 8
imp 10932 95
all 10933
imp 10934 95
imp 10931 10935
imp 10926 10936
s 2543
+ 10938 0
= 10939 20
imp 10940 95
all 10941
imp 10942 95
= 10939 8
imp 10944 95
all 10945
imp 10946 95
imp 109 10947
imp 10943 10948
all 10949
+ 0 10545
s 221
spec 126 10952 688
spec 10950 10951 10953
spec 10937 221 10954
+ 10952 2982
= 10956 10951
spec 10917 2982 688
+ 10903 2579
= 10959 0
+ 61 10554
= 0 10910
= 10910 0
+ 61 10629
+ 10964 10555
+ 10629 10554
= 10966 10554
+ 8895 10565
= 10968 10565
+ 61 8895
+ 10970 10568
+ 61 10565
= 10971 10972
imp 10969 10973
imp 1032 10974
+ 891 893
+ 8901 10976
= 10977 8
+ 54 10976
+ 9046 10979
= 10980 958
imp 10978 10981
imp 1032 10982
all 10983
+ 1579 902
= 10985 8
+ 54 902
+ 9052 10987
= 10988 372
imp 10986 10989
imp 1051 10990
all 10991
all 10992
+ 1590 113
= 10994 8
+ 2491 1065
= 10996 372
imp 10995 10997
imp 1051 10998
all 10999
all 11000
all 11001
spec 1081 10629 1094
spec 11002 10554 11003
spec 10993 57 11004
spec 10984 10554 11005
spec 10975 0 11006
mp 1032 11007 1100
+ 1 893
= 11009 893
+ 1790 1196
= 11011 1196
imp 11010 11012
imp 919 11013
= 11009 8
= 11011 958
imp 11015 11016
imp 919 11017
all 11018
= 11011 372
imp 11015 11020
imp 963 11021
all 11022
all 11023
spec 1813 893 1814
spec 11024 57 11025
spec 11019 893 11026
spec 11014 8 11027
mp 919 11028 1027
spec 6 893 688
mp 11010 11029 11030
mp 10967 11008 11031
= 10545 10555
= 0 10964
= 8 9001
+ 9001 0
= 10910 11036
imp 10557 11037
imp 11035 11038
= 10517 0
= 10922 11
imp 11040 11041
imp 40 11042
all 11043
spec 350 10545 4735
spec 11044 10964 11045
spec 11039 10555 11046
= 0 9001
= 9001 0
+ 0 10629
= 9109 11
= 8895 0
= 8895 2
refl 10629
law 11054
subst 11053 907 1 1909 11055
subst 11052 1287 1 1871 11056
refl 11050
law 11058
subst 11051 10629 1 11057 11059
+ 0 8895
= 9001 11061
refl 10964
law 11063
subst 11062 61 0 3162 11064
subst 11049 11050 2 11060 11065
subst 11049 2 0 3140 11066
subst 11048 10964 0 11067 11064
mp 11034 11047 11068
mp 11033 11069 10611
subst 10963 10965 10961 11032 11070
refl 10951
law 11072
subst 10962 10951 10961 11071 11073
+ 61 10222
+ 11075 10739
+ 61 9352
+ 11077 10746
= 11078 10972
imp 10745 11079
imp 1032 11080
+ 61 9360
+ 11082 10754
= 11083 958
imp 10753 11084
imp 1032 11085
all 11086
+ 61 1933
+ 11088 10763
= 11089 372
imp 10762 11090
imp 1051 11091
all 11092
all 11093
+ 61 1945
+ 11095 1065
= 11096 372
imp 10334 11097
imp 1051 11098
all 11099
all 11100
all 11101
spec 1081 10222 1094
spec 11102 10738 11103
spec 11094 57 11104
spec 11087 10554 11105
spec 11081 0 11106
mp 1032 11107 1100
mp 10742 11108 10794
= 10952 11075
+ 889 9352
= 10903 11111
+ 11111 0
= 10959 11113
imp 8998 11114
imp 11112 11115
= 10920 8
+ 10920 2543
= 11118 11
imp 10800 11119
imp 11117 11120
all 11121
= 10938 8
+ 10938 20
= 11124 11
imp 281 11125
imp 11123 11126
all 11127
all 11128
spec 351 10952 688
spec 11129 2982 11130
spec 11122 11075 11131
spec 11116 10739 11132
= 10903 0
+ 57 221
+ 57 2982
= 11136 0
+ 61 10394
+ 10395 11138
+ 61 8697
+ 10401 11140
= 11141 11077
imp 10400 11142
imp 919 11143
+ 9045 8766
= 11145 958
imp 10407 11146
imp 919 11147
all 11148
+ 9051 8775
= 11150 372
imp 10414 11151
imp 963 11152
all 11153
all 11154
+ 1153 992
= 11156 372
imp 10422 11157
imp 963 11158
all 11159
all 11160
all 11161
spec 1008 10394 1021
spec 11162 10394 11163
spec 11155 57 11164
spec 11149 10222 11165
spec 11144 0 11166
mp 919 11167 1027
mp 10398 11168 10455
= 221 11138
= 11136 10458
imp 2983 11171
imp 9093 11172
+ 57 2579
= 11174 11
imp 8998 11175
imp 2572 11176
all 11177
spec 2584 221 2585
spec 11178 10395 11179
spec 11173 11138 11180
mp 10457 11181 10473
+ 10395 10964
+ 10401 10970
= 11184 11140
imp 8942 11185
imp 919 11186
= 9047 958
imp 10639 11188
imp 919 11189
all 11190
= 9053 372
imp 8950 11192
imp 963 11193
all 11194
all 11195
spec 11162 10629 11163
spec 11196 57 11197
spec 11191 10394 11198
spec 11187 0 11199
mp 919 11200 1027
mp 10633 11201 10658
= 2982 10458
imp 105 11203
imp 9093 11204
spec 2583 10395 3132
spec 11205 10964 11206
mp 10457 11207 10473
mp 11034 11208 11068
subst 2983 11183 11138 11202 11209
mp 11170 11182 11210
subst 11137 11139 11075 11169 11211
spec 353 221 688
subst 11134 11135 11075 11212 11213
mp 11110 11133 11214
mp 10796 11215 10866
subst 10960 11076 10961 11109 11216
subst 10960 10961 10951 11074 11217
mp 10957 10958 11218
intro 11219
mp 10919 10955 11220
= 28 57
imp 11222 95
all 11223
imp 11224 95
= 10927 2982
imp 11226 95
all 11227
imp 11228 95
imp 10522 11229
imp 11225 11230
= 5058 2982
imp 11232 95
all 11233
imp 11234 95
imp 109 11235
imp 656 11236
all 11237
spec 144 57 5066
spec 11238 10545 11239
spec 11231 0 11240
mp 10889 11241 688
mp 10900 11242 688
mp 10915 11221 11243
mp 10908 10909 11244
intro 11245
mp 10901 10902 11246
intro 11247
gen 11248
gen 11249
spec 10896 564 11250
spec 10890 362 11251
mp 638 11252 688
mp 563 688 11253
mp 566 10885 11254
intro 11255
= 10166 1
imp 11257 95
all 11258
imp 11259 95
imp 11260 95
spec 10182 1 10184
= 221 8584
imp 11263 95
all 11264
imp 11265 95
imp 10176 225
imp 11266 11267
spec 10544 10183 10546
spec 11268 1 11269
= 11136 10183
spec 10710 2982 688
= 11174 0
+ 10395 10739
+ 10394 10738
= 11275 10216
+ 8697 10743
= 11277 9177
+ 10401 10746
= 11279 10230
imp 11278 11280
imp 1288 11281
+ 8706 10751
= 11283 8
+ 9045 10754
= 11285 1316
imp 11284 11286
imp 1288 11287
all 11288
+ 910 10760
= 11290 8
+ 9051 10763
= 11292 372
imp 11291 11293
imp 1321 11294
all 11295
all 11296
spec 10429 10738 10430
spec 11297 1 11298
spec 11289 10216 11299
spec 11282 0 11300
mp 1288 11301 1367
+ 1197 10775
= 11303 1506
imp 9266 11304
imp 919 11305
= 11303 958
imp 10440 11307
imp 919 11308
all 11309
= 11303 372
imp 10440 11311
imp 963 11312
all 11313
all 11314
spec 3565 57 3566
spec 11315 57 11316
spec 11310 534 11317
spec 11306 8 11318
mp 919 11319 1027
mp 9266 11320 9311
mp 11276 11302 11321
= 11174 10458
imp 8998 11323
imp 9093 11324
+ 57 2543
= 11326 11
imp 10800 11327
imp 2572 11328
all 11329
spec 2584 2982 2585
spec 11330 10395 11331
spec 11325 10739 11332
mp 10457 11333 10680
mp 10796 11334 10866
subst 11273 11274 10217 11322 11335
subst 11273 10217 10183 10308 11336
mp 11271 11272 11337
intro 11338
mp 10712 11270 11339
mp 11260 11340 688
mp 10530 10531 11341
intro 11342
mp 11261 11262 11343
intro 11344
gen 11345
gen 11346
spec 10714 564 11347
spec 10708 540 11348
mp 8546 11349 688
mp 539 688 11350
mp 557 11256 11351
intro 11352
mp 552 11353 11351
intro 11354
mp 546 11355 11351
intro 11356
mp 687 688 11357
= 0 583
= 5118 8
imp 11360 95
all 11361
imp 11362 95
imp 11359 11363
imp 696 11364
imp 694 11365
= 0 8555
= 5133 8
imp 11368 95
all 11369
imp 11370 95
imp 11367 11371
imp 717 11372
imp 715 11373
all 11374
+ 8 700
= 0 11376
= 5151 8
imp 11378 95
all 11379
imp 11380 95
imp 11377 11381
imp 733 11382
imp 656 11383
all 11384
all 11385
= 0 876
imp 11387 4482
imp 750 11388
imp 656 11389
all 11390
all 11391
all 11392
imp 768 11388
imp 656 11394
all 11395
all 11396
all 11397
all 11398
imp 785 95
spec 233 0 688
spec 232 113 11401
+ 806 8
+ 11403 128
s 11404
+ 11405 0
= 11406 11404
imp 11407 95
all 11408
imp 11409 95
+ 815 0
+ 11411 113
spec 173 11412 688
+ 819 751
+ 11414 8
+ 11415 0
= 11416 11404
imp 11417 95
all 11418
imp 11419 95
= 11406 11415
imp 11421 95
all 11422
imp 11423 95
+ 831 20
+ 11425 237
s 11426
+ 11427 0
+ 837 838
+ 11429 20
= 11428 11430
imp 11431 95
all 11432
imp 11433 95
+ 11430 0
= 11435 8
imp 11436 95
all 11437
imp 11438 95
= 11428 8
imp 11440 95
all 11441
imp 11442 95
imp 11439 11443
imp 11434 11444
+ 858 113
+ 11446 362
s 11447
+ 11448 0
= 11449 20
imp 11450 95
all 11451
imp 11452 95
= 11449 8
imp 11454 95
all 11455
imp 11456 95
imp 109 11457
imp 11453 11458
all 11459
+ 875 876
+ 11461 0
s 11412
spec 126 11463 688
spec 11460 11462 11464
spec 11445 11412 11465
+ 11463 128
= 11467 11462
spec 11422 128 688
+ 11405 237
= 11470 0
+ 891 1275
+ 890 11472
+ 889 11473
+ 61 11474
= 0 11415
= 11415 0
+ 54 11474
+ 11478 2985
+ 11474 2984
= 11480 11474
+ 54 7353
+ 11482 2992
+ 61 7353
= 11483 11484
imp 7609 11485
imp 919 11486
= 7610 8
+ 7412 3000
= 11489 958
imp 11488 11490
imp 919 11491
all 11492
+ 7419 3009
= 11494 372
imp 7617 11495
imp 963 11496
all 11497
all 11498
+ 7384 113
= 11500 8
+ 7427 992
= 11502 372
imp 11501 11503
imp 963 11504
all 11505
all 11506
all 11507
spec 1008 11474 1021
spec 11508 2984 11509
spec 11499 57 11510
spec 11493 11474 11511
spec 11487 0 11512
mp 919 11513 1027
+ 11473 2623
= 11515 11473
+ 61 7352
+ 11517 3033
= 11518 11517
imp 7648 11519
imp 1032 11520
= 7649 8
= 7651 958
imp 11522 11523
imp 1032 11524
all 11525
= 7657 372
imp 7656 11527
imp 1051 11528
all 11529
all 11530
+ 7383 113
= 11532 8
+ 7458 1065
= 11534 372
imp 11533 11535
imp 1051 11536
all 11537
all 11538
all 11539
spec 1081 11473 1094
spec 11540 2623 11541
spec 11531 57 11542
spec 11526 11473 11543
spec 11521 8 11544
mp 1032 11545 1100
+ 11472 1580
= 11547 11472
+ 61 7351
+ 11549 2734
= 11550 11549
imp 7687 11551
imp 1032 11552
= 7688 8
= 7690 958
imp 11554 11555
imp 1032 11556
all 11557
= 7696 372
imp 7695 11559
imp 1051 11560
all 11561
all 11562
+ 7382 113
= 11564 8
+ 7497 1065
= 11566 372
imp 11565 11567
imp 1051 11568
all 11569
all 11570
all 11571
spec 1081 11472 1094
spec 11572 1580 11573
spec 11563 57 11574
spec 11558 11472 11575
spec 11553 20 11576
mp 1032 11577 1100
+ 1275 1579
= 11579 1275
+ 61 1289
+ 11581 1750
= 11582 11581
imp 6676 11583
imp 1032 11584
= 6677 8
= 7725 958
imp 11586 11587
imp 1032 11588
all 11589
= 7729 372
imp 6684 11591
imp 1051 11592
all 11593
all 11594
+ 7528 1065
= 11596 372
imp 1489 11597
imp 1051 11598
all 11599
all 11600
all 11601
spec 1081 1275 1094
spec 11602 1579 11603
spec 11595 57 11604
spec 11590 1275 11605
spec 11585 113 11606
mp 1032 11607 1100
spec 6718 128 6731
mp 1032 11609 1100
mp 6714 11610 1540
mp 11580 11608 11611
mp 11548 11578 11612
mp 11516 11546 11613
mp 11481 11514 11614
= 11461 11478
= 11414 7354
+ 7354 0
= 11415 11618
imp 105 11619
imp 11617 11620
= 11429 8
= 11430 11
imp 281 11623
imp 11622 11624
all 11625
+ 1259 1260
= 11627 8
+ 11627 20
= 11629 11
imp 281 11630
imp 11628 11631
all 11632
all 11633
spec 351 11461 688
spec 11634 0 11635
spec 11626 11478 11636
spec 11621 2985 11637
= 11414 0
+ 1279 2343
+ 1278 2342
= 11641 11474
+ 1292 2349
= 11643 7353
+ 1298 2353
= 11645 11482
imp 11644 11646
imp 1288 11647
+ 1307 2360
= 11649 8
+ 1313 2364
= 11651 1316
imp 11650 11652
imp 1288 11653
all 11654
+ 1325 2372
= 11656 8
+ 1331 2376
= 11658 372
imp 11657 11659
imp 1321 11660
all 11661
all 11662
spec 1352 2342 1362
spec 11663 1 11664
spec 11655 11474 11665
spec 11648 0 11666
mp 1288 11667 1367
+ 1277 2341
= 11669 11473
+ 1291 2348
= 11671 7352
+ 1373 2407
= 11673 11517
imp 11672 11674
imp 919 11675
+ 1306 2359
= 11677 8
+ 1381 2414
= 11679 958
imp 11678 11680
imp 919 11681
all 11682
+ 1324 2371
= 11684 8
+ 1390 2422
= 11686 372
imp 11685 11687
imp 963 11688
all 11689
all 11690
spec 1407 2341 1408
spec 11691 57 11692
spec 11683 11473 11693
spec 11676 8 11694
mp 919 11695 1027
+ 1276 2340
= 11697 11472
+ 1418 2449
= 11699 11549
imp 7942 11700
imp 1032 11701
= 7943 8
+ 1426 2456
= 11704 958
imp 11703 11705
imp 1032 11706
all 11707
+ 1435 2464
= 11709 372
imp 7951 11710
imp 1051 11711
all 11712
all 11713
spec 1452 2340 1453
spec 11714 57 11715
spec 11708 11472 11716
spec 11702 20 11717
mp 1032 11718 1100
+ 1463 2491
= 11720 11581
imp 6676 11721
imp 919 11722
= 7980 958
imp 11586 11724
imp 919 11725
all 11726
= 7984 372
imp 6684 11728
imp 963 11729
all 11730
all 11731
spec 1497 1579 1498
spec 11732 57 11733
spec 11727 1275 11734
spec 11723 113 11735
mp 919 11736 1027
mp 11580 11737 11611
mp 11698 11719 11738
mp 11670 11696 11739
mp 11642 11668 11740
= 11414 1557
imp 2567 11742
imp 1555 11743
= 11429 11
imp 2573 11745
imp 1561 11746
all 11747
spec 1573 876 1574
spec 11748 1279 11749
spec 11744 2343 11750
mp 1553 11751 2334
mp 2563 11752 2974
subst 11639 11640 11478 11741 11753
mp 11616 11638 11754
mp 3128 11755 3168
subst 11477 11479 11475 11615 11756
refl 11462
law 11758
subst 11476 11462 11475 11757 11759
+ 891 1933
+ 890 11761
+ 889 11762
+ 61 11763
+ 11764 1932
+ 11763 1931
= 11766 11474
+ 892 1945
+ 891 11768
+ 890 11769
+ 11770 1944
= 11771 7353
+ 61 11770
+ 11773 1951
= 11774 11484
imp 11772 11775
imp 1032 11776
+ 920 1961
+ 892 11778
+ 891 11779
+ 11780 1960
= 11781 8
+ 61 11780
+ 11783 1967
= 11784 958
imp 11782 11785
imp 1032 11786
all 11787
+ 943 1978
+ 920 11789
+ 892 11790
+ 11791 1977
= 11792 8
+ 61 11791
+ 11794 1984
= 11795 372
imp 11793 11796
imp 1051 11797
all 11798
all 11799
+ 964 6791
+ 943 11801
+ 920 11802
+ 11803 113
= 11804 8
+ 61 11803
+ 11806 1065
= 11807 372
imp 11805 11808
imp 1051 11809
all 11810
all 11811
all 11812
spec 1081 11763 1094
spec 11813 1931 11814
spec 11800 57 11815
spec 11788 11474 11816
spec 11777 0 11817
mp 1032 11818 1100
+ 11762 1930
= 11820 11473
+ 11769 1943
= 11822 7352
+ 61 11769
+ 11824 2016
= 11825 11517
imp 11823 11826
imp 1032 11827
+ 11779 1959
= 11829 8
+ 61 11779
+ 11831 2024
= 11832 958
imp 11830 11833
imp 1032 11834
all 11835
+ 11790 1976
= 11837 8
+ 61 11790
+ 11839 2033
= 11840 372
imp 11838 11841
imp 1051 11842
all 11843
all 11844
+ 11802 113
= 11846 8
+ 61 11802
+ 11848 1065
= 11849 372
imp 11847 11850
imp 1051 11851
all 11852
all 11853
all 11854
spec 1081 11762 1094
spec 11855 1930 11856
spec 11845 57 11857
spec 11836 11473 11858
spec 11828 8 11859
mp 1032 11860 1100
+ 11761 1929
= 11862 11472
+ 11768 1942
= 11864 7351
+ 61 11768
+ 11866 2061
= 11867 11549
imp 11865 11868
imp 1032 11869
+ 11778 1958
= 11871 8
+ 61 11778
+ 11873 2069
= 11874 958
imp 11872 11875
imp 1032 11876
all 11877
+ 11789 1975
= 11879 8
+ 61 11789
+ 11881 2078
= 11882 372
imp 11880 11883
imp 1051 11884
all 11885
all 11886
+ 11801 113
= 11888 8
+ 61 11801
+ 11890 1065
= 11891 372
imp 11889 11892
imp 1051 11893
all 11894
all 11895
all 11896
spec 1081 11761 1094
spec 11897 1929 11898
spec 11887 57 11899
spec 11878 11472 11900
spec 11870 20 11901
mp 1032 11902 1100
= 10325 1275
+ 1945 1941
= 11905 1289
+ 11095 2106
= 11907 11581
imp 11906 11908
imp 1032 11909
+ 1961 1957
= 11911 8
+ 61 1961
+ 11913 2114
= 11914 958
imp 11912 11915
imp 1032 11916
all 11917
+ 1978 1974
= 11919 8
+ 61 1978
+ 11921 2123
= 11922 372
imp 11920 11923
imp 1051 11924
all 11925
all 11926
+ 6791 113
= 11928 8
+ 61 6791
+ 11930 1065
= 11931 372
imp 11929 11932
imp 1051 11933
all 11934
all 11935
all 11936
spec 1081 1933 1094
spec 11937 1928 11938
spec 11927 57 11939
spec 11918 1275 11940
spec 11910 113 11941
mp 1032 11942 1100
spec 10351 128 10371
mp 919 11944 1027
mp 6714 11945 1540
mp 11904 11943 11946
mp 11863 11903 11947
mp 11821 11861 11948
mp 11767 11819 11949
= 11463 11764
+ 889 11770
= 11405 11952
+ 11952 0
= 11470 11954
imp 2846 11955
imp 11953 11956
= 11427 8
+ 11427 362
= 11959 11
imp 5139 11960
imp 11958 11961
all 11962
= 11448 8
+ 11448 20
= 11965 11
imp 281 11966
imp 11964 11967
all 11968
all 11969
spec 351 11463 688
spec 11970 128 11971
spec 11963 11764 11972
spec 11957 1932 11973
= 11405 0
+ 57 11412
+ 57 11404
= 11977 0
+ 890 1280
+ 889 11979
+ 61 11980
+ 2339 11981
+ 913 11980
= 11983 11763
+ 890 5599
+ 929 11985
= 11986 11770
+ 61 11985
+ 2352 11988
= 11989 11773
imp 11987 11990
imp 919 11991
+ 891 5608
+ 952 11993
= 11994 8
+ 61 11993
+ 2363 11996
= 11997 958
imp 11995 11998
imp 919 11999
all 12000
+ 892 5620
+ 973 12002
= 12003 8
+ 61 12002
+ 2375 12005
= 12006 372
imp 12004 12007
imp 963 12008
all 12009
all 12010
spec 3022 11980 3023
spec 12011 57 12012
spec 12001 11763 12013
spec 11992 0 12014
mp 919 12015 1027
+ 912 11979
= 12017 11762
+ 928 5599
= 12019 11769
+ 61 5599
+ 1036 12021
= 12022 11824
imp 12020 12023
imp 919 12024
+ 951 5608
= 12026 8
+ 61 5608
+ 1045 12028
= 12029 958
imp 12027 12030
imp 919 12031
all 12032
+ 972 5620
= 12034 8
+ 61 5620
+ 1055 12036
= 12037 372
imp 12035 12038
imp 963 12039
all 12040
all 12041
spec 2438 11979 2439
spec 12042 57 12043
spec 12033 11762 12044
spec 12025 8 12045
mp 919 12046 1027
+ 911 1280
= 12048 11761
+ 927 1293
= 12050 11768
+ 1107 8739
= 12052 11866
imp 12051 12053
imp 919 12054
+ 950 1308
= 12056 8
+ 1116 5762
= 12058 958
imp 12057 12059
imp 919 12060
all 12061
+ 971 1326
= 12063 8
+ 1125 5769
= 12065 372
imp 12064 12066
imp 963 12067
all 12068
all 12069
spec 3508 1280 3509
spec 12070 57 12071
spec 12062 11761 12072
spec 12055 20 12073
mp 919 12074 1027
= 10413 1933
+ 926 926
= 12077 1945
+ 1153 1464
= 12079 11095
imp 12078 12080
imp 919 12081
+ 949 949
= 12083 8
+ 1162 1472
= 12085 958
imp 12084 12086
imp 919 12087
all 12088
+ 970 970
= 12090 8
+ 1171 1481
= 12092 372
imp 12091 12093
imp 963 12094
all 12095
all 12096
spec 2522 910 2523
spec 12097 57 12098
spec 12089 1933 12099
spec 12082 113 12100
mp 919 12101 1027
spec 10439 128 10452
mp 1288 12103 1367
mp 9266 12104 9311
mp 12076 12102 12105
mp 12049 12075 12106
mp 12018 12047 12107
mp 11984 12016 12108
= 11412 11981
= 11404 0
= 11977 2568
imp 12111 12112
imp 2566 12113
= 11426 0
+ 57 11426
= 12116 11
imp 12115 12117
imp 2572 12118
all 12119
spec 2584 11412 2585
spec 12120 2339 12121
spec 12114 11981 12122
mp 2564 12123 2621
+ 61 3831
+ 12125 2627
+ 3831 2626
= 12127 11980
+ 3837 2633
= 12129 11985
+ 61 3837
+ 12131 2637
= 12132 11988
imp 12130 12133
imp 1032 12134
+ 3846 2644
= 12136 8
+ 61 3846
+ 12138 2648
= 12139 958
imp 12137 12140
imp 1032 12141
all 12142
+ 3856 2656
= 12144 8
+ 61 3856
+ 12146 2660
= 12147 372
imp 12145 12148
imp 1051 12149
all 12150
all 12151
+ 61 3867
+ 12153 1065
= 12154 372
imp 3869 12155
imp 1051 12156
all 12157
all 12158
all 12159
spec 1081 3831 1094
spec 12160 2626 12161
spec 12152 57 12162
spec 12143 11980 12163
spec 12135 0 12164
mp 1032 12165 1100
+ 3830 2341
= 12167 11979
+ 3836 2348
= 12169 5599
+ 3888 2690
= 12171 12021
imp 12170 12172
imp 1032 12173
+ 3845 2359
= 12175 8
+ 3895 2698
= 12177 958
imp 12176 12178
imp 1032 12179
all 12180
+ 3855 2371
= 12182 8
+ 3903 2707
= 12184 372
imp 12183 12185
imp 1051 12186
all 12187
all 12188
spec 3919 2341 3920
spec 12189 57 12190
spec 12181 11979 12191
spec 12174 8 12192
mp 1032 12193 1100
+ 3930 2449
= 12195 8739
imp 2448 12196
imp 1032 12197
+ 3937 2456
= 12199 958
imp 2455 12200
imp 1032 12201
all 12202
+ 3945 2464
= 12204 372
imp 2463 12205
imp 1051 12206
all 12207
all 12208
spec 3959 2340 3960
spec 12209 57 12210
spec 12203 1280 12211
spec 12198 20 12212
mp 1032 12213 1100
mp 2446 12214 2559
mp 12168 12194 12215
mp 12128 12166 12216
= 11411 12125
+ 889 3837
= 11403 12219
+ 12219 0
= 11404 12221
imp 798 12222
imp 12220 12223
= 11425 8
= 11426 11
imp 2846 12226
imp 12225 12227
all 12228
= 11446 8
+ 11446 20
= 12231 11
imp 281 12232
imp 12230 12233
all 12234
all 12235
spec 351 11411 688
spec 12236 113 12237
spec 12229 12125 12238
spec 12224 2627 12239
= 11403 0
+ 3832 2985
+ 3831 2984
= 12243 3831
+ 3837 2989
= 12245 3837
+ 3840 2992
= 12247 12131
imp 12246 12248
imp 919 12249
+ 3846 2997
= 12251 8
+ 3849 3000
= 12253 958
imp 12252 12254
imp 919 12255
all 12256
+ 3856 3006
= 12258 8
+ 3859 3009
= 12260 372
imp 12259 12261
imp 963 12262
all 12263
all 12264
+ 3870 992
= 12266 372
imp 3869 12267
imp 963 12268
all 12269
all 12270
all 12271
spec 1008 3831 1021
spec 12272 2984 12273
spec 12265 57 12274
spec 12257 3831 12275
spec 12250 0 12276
mp 919 12277 1027
+ 3830 2623
= 12279 3830
+ 3836 2631
= 12281 3836
+ 3888 3033
= 12283 3888
imp 12282 12284
imp 1032 12285
+ 3845 2642
= 12287 8
+ 3895 3040
= 12289 958
imp 12288 12290
imp 1032 12291
all 12292
+ 3855 2654
= 12294 8
+ 3903 3048
= 12296 372
imp 12295 12297
imp 1051 12298
all 12299
all 12300
spec 3919 2623 3920
spec 12301 57 12302
spec 12293 3830 12303
spec 12286 8 12304
mp 1032 12305 1100
+ 3930 2734
= 12307 3930
imp 3071 12308
imp 1032 12309
+ 3937 2741
= 12311 958
imp 3077 12312
imp 1032 12313
all 12314
+ 3945 2749
= 12316 372
imp 3084 12317
imp 1051 12318
all 12319
all 12320
spec 3959 1580 3960
spec 12321 57 12322
spec 12315 911 12323
spec 12310 20 12324
mp 1032 12325 1100
mp 3069 12326 3124
mp 12280 12306 12327
mp 12244 12278 12328
= 11403 4026
imp 105 12330
imp 4025 12331
= 11425 11
imp 281 12333
imp 4030 12334
all 12335
spec 4041 0 4042
spec 12336 3832 12337
spec 12332 2985 12338
mp 4023 12339 4283
mp 3128 12340 3168
subst 12241 12242 12125 12329 12341
mp 12218 12240 12342
mp 2838 12343 2972
subst 12111 12126 11981 12217 12344
mp 12110 12124 12345
subst 11978 11982 11764 12109 12346
spec 353 11412 688
subst 11975 11976 11764 12347 12348
mp 11951 11974 12349
mp 2181 12350 2275
subst 11471 11765 11475 11950 12351
subst 11471 11475 11462 11760 12352
mp 11468 11469 12353
intro 12354
mp 11424 11466 12355
+ 11414 0
= 12357 11403
imp 12358 95
all 12359
imp 12360 95
+ 11429 0
= 12362 11425
imp 12363 95
all 12364
imp 12365 95
+ 11425 8
= 11435 12367
imp 12368 95
all 12369
imp 12370 95
imp 109 12371
imp 12366 12372
+ 11627 0
= 12374 11446
imp 12375 95
all 12376
imp 12377 95
+ 11629 0
+ 11446 8
= 12379 12380
imp 12381 95
all 12382
imp 12383 95
imp 109 12384
imp 12378 12385
all 12386
+ 4332 589
+ 12388 0
= 12389 113
imp 12390 95
all 12391
imp 12392 95
+ 12388 20
+ 12394 0
= 12395 136
imp 12396 95
all 12397
imp 12398 95
imp 109 12399
imp 12393 12400
all 12401
all 12402
spec 145 11461 688
spec 12403 11411 12404
spec 12387 0 12405
spec 12373 113 12406
+ 751 0
= 12408 8
imp 12409 95
all 12410
imp 12411 95
+ 838 0
= 12413 8
imp 12414 95
all 12415
imp 12416 95
= 12362 4369
imp 12418 95
all 12419
imp 12420 95
imp 12417 12421
imp 4363 12422
spec 4389 876 4406
spec 12423 0 12424
mp 4358 12425 4469
= 876 0
imp 2567 12417
spec 111 876 688
spec 12428 0 12429
= 0 8
refl 0
law 12432
subst 12431 0 876 688 12433
mp 12427 12430 12434
mp 12412 12426 12435
mp 12361 12407 12436
mp 785 12437 688
mp 11420 12356 12438
mp 11410 11413 12439
intro 12440
mp 11400 11402 12441
intro 12442
intro 12443
intro 12444
gen 12445
gen 12446
gen 12447
gen 12448
gen 12449
spec 11399 564 12450
spec 11393 540 12451
spec 11386 362 12452
spec 11375 237 12453
spec 11366 128 12454
mp 638 12455 688
mp 566 12456 688
mp 675 12457 688
intro 12458
= 540 57
imp 12460 705
imp 696 12461
imp 706 12462
imp 664 12463
= 564 57
imp 12465 726
imp 717 12466
imp 727 12467
imp 664 12468
all 12469
= 20 57
imp 12471 742
imp 733 12472
imp 743 12473
imp 664 12474
all 12475
all 12476
imp 12471 759
imp 750 12478
imp 632 12479
imp 664 12480
all 12481
all 12482
all 12483
imp 12471 773
imp 768 12485
imp 632 12486
imp 664 12487
all 12488
all 12489
all 12490
all 12491
= 4409 751
imp 12493 95
all 12494
imp 12495 95
imp 12496 95
imp 4422 95
= 10 832
imp 12499 95
all 12500
imp 12501 95
imp 12498 12502
spec 233 767 688
spec 12503 876 12504
+ 2862 769
+ 12506 113
+ 12507 751
s 12508
+ 12509 0
= 12510 12508
imp 12511 95
all 12512
imp 12513 95
+ 5 767
+ 12515 20
+ 12516 876
spec 173 12517 688
+ 8 128
+ 12519 345
+ 12520 57
+ 12521 769
+ 12522 0
= 12523 12508
imp 12524 95
all 12525
imp 12526 95
= 12510 12522
imp 12528 95
all 12529
imp 12530 95
+ 1853 832
+ 12532 128
+ 12533 838
s 12534
+ 12535 0
+ 20 237
+ 12537 365
+ 12538 57
+ 12539 832
= 12536 12540
imp 12541 95
all 12542
imp 12543 95
+ 12540 0
= 12545 8
imp 12546 95
all 12547
imp 12548 95
= 12536 8
imp 12550 95
all 12551
imp 12552 95
imp 12549 12553
imp 12544 12554
+ 1805 859
+ 12556 237
+ 12557 1260
s 12558
+ 12559 0
= 12560 20
imp 12561 95
all 12562
imp 12563 95
= 12560 8
imp 12565 95
all 12566
imp 12567 95
imp 109 12568
imp 12564 12569
all 12570
+ 0 113
+ 12572 21
+ 12573 57
+ 12574 767
s 12517
spec 126 12576 688
spec 12571 12575 12577
spec 12555 12517 12578
+ 12576 1
= 12580 12575
spec 12529 1 688
+ 12509 1
= 12583 0
+ 61 905
= 0 12522
= 12522 0
+ 11981 1586
+ 11980 1585
= 12589 905
+ 11985 1595
= 12591 924
+ 11988 1599
+ 61 924
= 12593 12594
imp 12592 12595
imp 1032 12596
+ 11993 1609
= 12598 8
+ 11996 1613
= 12600 958
imp 12599 12601
imp 1032 12602
all 12603
+ 12002 1624
= 12605 8
+ 12005 1628
= 12607 372
imp 12606 12608
imp 1051 12609
all 12610
all 12611
+ 920 5634
+ 12613 113
= 12614 8
+ 61 12613
+ 12616 1065
= 12617 372
imp 12615 12618
imp 1051 12619
all 12620
all 12621
all 12622
spec 1081 11980 1094
spec 12623 1585 12624
spec 12612 57 12625
spec 12604 905 12626
spec 12597 0 12627
mp 1032 12628 1100
+ 11979 1584
= 12630 904
+ 12021 1661
= 12632 1035
imp 5716 12633
imp 1032 12634
= 5717 8
+ 12028 1669
= 12637 958
imp 12636 12638
imp 1032 12639
all 12640
+ 12036 1678
= 12642 372
imp 5725 12643
imp 1051 12644
all 12645
all 12646
+ 5634 113
= 12648 8
+ 61 5634
+ 12650 1065
= 12651 372
imp 12649 12652
imp 1051 12653
all 12654
all 12655
all 12656
spec 1081 11979 1094
spec 12657 1584 12658
spec 12647 57 12659
spec 12641 904 12660
spec 12635 8 12661
mp 1032 12662 1100
+ 1280 1276
= 12664 903
+ 8739 1706
= 12666 1106
imp 5759 12667
imp 1032 12668
= 5760 8
= 5763 958
imp 12670 12671
imp 1032 12672
all 12673
= 5770 372
imp 5768 12675
imp 1051 12676
all 12677
all 12678
+ 5633 113
= 12680 8
+ 5777 1065
= 12682 372
imp 12681 12683
imp 1051 12684
all 12685
all 12686
all 12687
spec 1081 1280 1094
spec 12688 1276 12689
spec 12679 57 12690
spec 12674 903 12691
spec 12669 20 12692
mp 1032 12693 1100
+ 1464 1463
= 12695 1152
imp 3969 12696
imp 1032 12697
= 5802 958
imp 3975 12699
imp 1032 12700
all 12701
= 5806 372
imp 3982 12703
imp 1051 12704
all 12705
all 12706
+ 5813 1065
= 12708 372
imp 2514 12709
imp 1051 12710
all 12711
all 12712
all 12713
spec 1081 910 1094
spec 12714 1275 12715
spec 12707 57 12716
spec 12702 902 12717
spec 12698 113 12718
mp 1032 12719 1100
mp 3967 12720 4018
mp 12665 12694 12721
mp 12631 12663 12722
mp 12590 12629 12723
= 12574 11981
+ 889 11985
= 12521 12726
+ 12726 0
= 12522 12728
imp 1830 12729
imp 12727 12730
= 12539 8
= 12540 11
imp 1835 12733
imp 12732 12734
all 12735
+ 113 362
+ 12737 857
+ 12738 57
= 12739 8
+ 12739 20
= 12741 11
imp 281 12742
imp 12740 12743
all 12744
all 12745
spec 351 12574 688
spec 12746 767 12747
spec 12736 11981 12748
spec 12731 1586 12749
= 12521 0
+ 890 2340
+ 889 12752
+ 61 12753
+ 12754 2339
+ 12753 913
= 12756 11980
+ 890 7786
+ 12758 929
= 12759 11985
+ 61 12758
+ 12761 2352
= 12762 11988
imp 12760 12763
imp 1032 12764
+ 891 7795
+ 12766 952
= 12767 8
+ 61 12766
+ 12769 2363
= 12770 958
imp 12768 12771
imp 1032 12772
all 12773
+ 892 7808
+ 12775 973
= 12776 8
+ 61 12775
+ 12778 2375
= 12779 372
imp 12777 12780
imp 1051 12781
all 12782
all 12783
+ 920 7822
+ 12785 113
= 12786 8
+ 61 12785
+ 12788 1065
= 12789 372
imp 12787 12790
imp 1051 12791
all 12792
all 12793
all 12794
spec 1081 12753 1094
spec 12795 913 12796
spec 12784 57 12797
spec 12774 11980 12798
spec 12765 0 12799
mp 1032 12800 1100
+ 12752 912
= 12802 11979
+ 7786 928
= 12804 5599
+ 61 7786
+ 12806 1036
= 12807 12021
imp 12805 12808
imp 1032 12809
+ 7795 951
= 12811 8
+ 61 7795
+ 12813 1045
= 12814 958
imp 12812 12815
imp 1032 12816
all 12817
+ 7808 972
= 12819 8
+ 61 7808
+ 12821 1055
= 12822 372
imp 12820 12823
imp 1051 12824
all 12825
all 12826
+ 7822 113
= 12828 8
+ 61 7822
+ 12830 1065
= 12831 372
imp 12829 12832
imp 1051 12833
all 12834
all 12835
all 12836
spec 1081 12752 1094
spec 12837 912 12838
spec 12827 57 12839
spec 12818 11979 12840
spec 12810 8 12841
mp 1032 12842 1100
+ 2340 911
= 12844 1280
+ 2347 927
= 12846 1293
+ 9799 1107
= 12848 8739
imp 12847 12849
imp 1032 12850
+ 2358 950
= 12852 8
+ 7945 1116
= 12854 958
imp 12853 12855
imp 1032 12856
all 12857
+ 2370 971
= 12859 8
+ 7952 1125
= 12861 372
imp 12860 12862
imp 1051 12863
all 12864
all 12865
+ 6214 113
= 12867 8
+ 7960 1065
= 12869 372
imp 12868 12870
imp 1051 12871
all 12872
all 12873
all 12874
spec 1081 2340 1094
spec 12875 911 12876
spec 12866 57 12877
spec 12858 1280 12878
spec 12851 20 12879
mp 1032 12880 1100
+ 2491 1153
= 12882 1464
imp 4674 12883
imp 1032 12884
+ 2498 1162
= 12886 958
imp 4680 12887
imp 1032 12888
all 12889
+ 2506 1171
= 12891 372
imp 4687 12892
imp 1051 12893
all 12894
all 12895
+ 6357 1065
= 12897 372
imp 1773 12898
imp 1051 12899
all 12900
all 12901
all 12902
spec 1081 1579 1094
spec 12903 910 12904
spec 12896 57 12905
spec 12890 910 12906
spec 12885 113 12907
mp 1032 12908 1100
mp 4672 12909 4718
mp 12845 12881 12910
mp 12803 12843 12911
mp 12757 12801 12912
= 12573 12754
+ 889 12758
= 12520 12915
+ 12915 0
= 12521 12917
imp 2590 12918
imp 12916 12919
= 12538 8
= 12539 11
imp 2590 12922
imp 12921 12923
all 12924
= 12738 8
+ 12738 20
= 12927 11
imp 281 12928
imp 12926 12929
all 12930
all 12931
spec 351 12573 688
spec 12932 57 12933
spec 12925 12754 12934
spec 12920 2339 12935
= 12520 0
+ 61 2626
+ 12938 4048
+ 2626 4047
= 12940 12753
+ 2633 4052
= 12942 12758
+ 61 2633
+ 12944 4055
= 12945 12761
imp 12943 12946
imp 1032 12947
+ 2644 4060
= 12949 8
+ 61 2644
+ 12951 4063
= 12952 958
imp 12950 12953
imp 1032 12954
all 12955
+ 2656 4069
= 12957 8
+ 61 2656
+ 12959 4072
= 12960 372
imp 12958 12961
imp 1051 12962
all 12963
all 12964
+ 6216 113
= 12966 8
+ 61 6216
+ 12968 1065
= 12969 372
imp 12967 12970
imp 1051 12971
all 12972
all 12973
all 12974
spec 1081 2626 1094
spec 12975 4047 12976
spec 12965 57 12977
spec 12956 12753 12978
spec 12948 0 12979
mp 1032 12980 1100
+ 2341 1581
= 12982 12752
+ 2348 1592
= 12984 7786
+ 2690 4088
= 12986 12806
imp 12985 12987
imp 919 12988
+ 2359 1606
= 12990 8
+ 2698 4095
= 12992 958
imp 12991 12993
imp 919 12994
all 12995
+ 2371 1621
= 12997 8
+ 2707 4103
= 12999 372
imp 12998 13000
imp 963 13001
all 13002
all 13003
+ 6215 113
= 13005 8
+ 6291 992
= 13007 372
imp 13006 13008
imp 963 13009
all 13010
all 13011
all 13012
spec 1008 2341 1021
spec 13013 1581 13014
spec 13004 57 13015
spec 12996 12752 13016
spec 12989 8 13017
mp 919 13018 1027
+ 2340 1580
= 13020 2340
+ 2347 1591
= 13022 2347
+ 2449 1705
= 13024 9799
imp 13023 13025
imp 919 13026
+ 2358 1605
= 13028 8
+ 2456 1713
= 13030 958
imp 13029 13031
imp 919 13032
all 13033
+ 2370 1620
= 13035 8
+ 2464 1722
= 13037 372
imp 13036 13038
imp 963 13039
all 13040
all 13041
+ 6324 992
= 13043 372
imp 12868 13044
imp 963 13045
all 13046
all 13047
all 13048
spec 1008 2340 1021
spec 13049 1580 13050
spec 13042 57 13051
spec 13034 2340 13052
spec 13027 20 13053
mp 919 13054 1027
+ 2491 1750
= 13056 2491
imp 2773 13057
imp 1032 13058
+ 2498 1757
= 13060 958
imp 2779 13061
imp 1032 13062
all 13063
+ 2506 1765
= 13065 372
imp 2786 13066
imp 1051 13067
all 13068
all 13069
spec 12903 1579 12904
spec 13070 57 13071
spec 13064 1579 13072
spec 13059 113 13073
mp 1032 13074 1100
mp 2771 13075 2833
mp 13021 13055 13076
mp 12983 13019 13077
mp 12941 12981 13078
= 12572 12938
+ 889 2633
= 12519 13081
+ 13081 0
= 12520 13083
imp 4139 13084
imp 13082 13085
= 12537 8
= 12538 11
imp 4143 13088
imp 13087 13089
all 13090
= 12737 8
+ 12737 20
= 13093 11
imp 281 13094
imp 13092 13095
all 13096
all 13097
spec 351 12572 688
spec 13098 21 13099
spec 13091 12938 13100
spec 13086 4048 13101
= 12519 0
+ 2985 2627
+ 2984 2626
= 13105 2626
+ 2989 2633
= 13107 2633
+ 2992 2637
= 13109 12944
imp 13108 13110
imp 1032 13111
+ 2997 2644
= 13113 8
+ 3000 2648
= 13115 958
imp 13114 13116
imp 1032 13117
all 13118
+ 3006 2656
= 13120 8
+ 3009 2660
= 13122 372
imp 13121 13123
imp 1051 13124
all 13125
all 13126
spec 4596 2626 4597
spec 13127 57 13128
spec 13119 2626 13129
spec 13112 0 13130
mp 1032 13131 1100
+ 3033 2690
= 13133 2690
imp 2688 13134
imp 1288 13135
+ 3040 2698
= 13137 1316
imp 2696 13138
imp 1288 13139
all 13140
+ 3048 2707
= 13142 372
imp 2705 13143
imp 1321 13144
all 13145
all 13146
spec 4636 2341 4637
spec 13147 1 13148
spec 13141 2341 13149
spec 13136 8 13150
mp 1288 13151 1367
mp 2686 13152 2835
mp 13106 13132 13153
= 12519 4726
imp 798 13155
imp 4724 13156
= 12537 11
imp 2846 13158
imp 40 13159
all 13160
spec 350 113 4735
spec 13161 2985 13162
spec 13157 2627 13163
mp 3128 13164 3168
mp 2838 13165 2972
subst 13103 13104 12938 13154 13166
mp 13080 13102 13167
mp 4138 13168 4281
subst 12937 12939 12754 13079 13169
mp 12914 12936 13170
mp 2564 13171 2621
subst 12751 12755 11981 12913 13172
mp 12725 12750 13173
mp 1826 13174 2332
subst 12587 12588 12585 12724 13175
refl 12575
law 13177
subst 12586 12575 12585 13176 13178
+ 12585 4887
+ 905 2984
= 13181 905
+ 12594 4893
= 13183 12594
imp 7252 13184
imp 1032 13185
= 7253 8
+ 61 947
+ 13188 4900
= 13189 958
imp 13187 13190
imp 1032 13191
all 13192
+ 61 968
+ 13194 4908
= 13195 372
imp 7260 13196
imp 1051 13197
all 13198
all 13199
+ 61 988
+ 13201 1065
= 13202 372
imp 990 13203
imp 1051 13204
all 13205
all 13206
all 13207
spec 1081 905 1094
spec 13208 2984 13209
spec 13200 57 13210
spec 13193 905 13211
spec 13186 0 13212
mp 1032 13213 1100
+ 904 2623
= 13215 904
+ 1035 3033
= 13217 1035
imp 5449 13218
imp 1032 13219
= 5450 8
= 7290 958
imp 13221 13222
imp 1032 13223
all 13224
= 7294 372
imp 5458 13226
imp 1051 13227
all 13228
all 13229
spec 1072 2623 1095
spec 13230 57 13231
spec 13225 904 13232
spec 13220 8 13233
mp 1032 13234 1100
+ 903 1580
= 13236 903
+ 1106 2734
= 13238 1106
imp 5491 13239
imp 1032 13240
= 5492 8
= 5494 958
imp 13242 13243
imp 1032 13244
all 13245
= 5500 372
imp 5499 13247
imp 1051 13248
all 13249
all 13250
spec 1141 1580 1142
spec 13251 57 13252
spec 13246 903 13253
spec 13241 20 13254
mp 1032 13255 1100
+ 1152 1750
= 13257 1152
imp 3744 13258
imp 1032 13259
= 5530 958
imp 3751 13261
imp 1032 13262
all 13263
= 5534 372
imp 3759 13265
imp 1051 13266
all 13267
all 13268
spec 1187 1579 1188
spec 13269 57 13270
spec 13264 902 13271
spec 13260 113 13272
mp 1032 13273 1100
mp 3742 13274 3801
mp 13237 13256 13275
mp 13216 13235 13276
mp 13182 13214 13277
= 12576 12585
+ 889 924
= 12509 13280
+ 13280 0
= 12583 13282
imp 4998 13283
imp 13281 13284
= 12535 8
+ 12535 1
= 13287 11
imp 4998 13288
imp 13286 13289
all 13290
= 12559 8
+ 12559 20
= 13293 11
imp 281 13294
imp 13292 13295
all 13296
all 13297
spec 351 12576 688
spec 13298 1 13299
spec 13291 12585 13300
spec 13285 4887 13301
= 12509 0
+ 57 12517
+ 57 12508
= 13305 0
+ 2339 11475
+ 913 11474
= 13308 905
+ 2352 11484
= 13310 12594
imp 7409 13311
imp 919 13312
= 7410 8
+ 61 7361
+ 2363 13315
= 13316 958
imp 13314 13317
imp 919 13318
all 13319
+ 61 7372
+ 2375 13321
= 13322 372
imp 7418 13323
imp 963 13324
all 13325
all 13326
spec 3022 11474 3023
spec 13327 57 13328
spec 13320 905 13329
spec 13313 0 13330
mp 919 13331 1027
+ 912 11473
= 13333 904
+ 1036 11517
= 13335 1035
imp 7440 13336
imp 919 13337
= 7441 8
= 7444 958
imp 13339 13340
imp 919 13341
all 13342
= 7451 372
imp 7449 13344
imp 963 13345
all 13346
all 13347
spec 2438 11473 2439
spec 13348 57 13349
spec 13343 904 13350
spec 13338 8 13351
mp 919 13352 1027
+ 911 11472
= 13354 903
+ 1107 11549
= 13356 1106
imp 7479 13357
imp 919 13358
= 7480 8
= 7483 958
imp 13360 13361
imp 919 13362
all 13363
= 7490 372
imp 7488 13365
imp 963 13366
all 13367
all 13368
spec 3508 11472 3509
spec 13369 57 13370
spec 13364 903 13371
spec 13359 20 13372
mp 919 13373 1027
+ 1153 11581
= 13375 1152
imp 3969 13376
imp 919 13377
= 7518 958
imp 3975 13379
imp 919 13380
all 13381
= 7523 372
imp 3982 13383
imp 963 13384
all 13385
all 13386
spec 2522 1275 2523
spec 13387 57 13388
spec 13382 902 13389
spec 13378 113 13390
mp 919 13391 1027
mp 3967 13392 4018
mp 13355 13374 13393
mp 13334 13353 13394
mp 13309 13332 13395
= 12517 11475
= 12508 0
= 13305 2568
imp 13398 13399
imp 2566 13400
= 12534 0
+ 57 12534
= 13403 11
imp 13402 13404
imp 2572 13405
all 13406
spec 2584 12517 2585
spec 13407 2339 13408
spec 13401 11475 13409
mp 2564 13410 2621
+ 61 1278
+ 13412 2343
+ 61 1292
+ 13414 2353
= 13415 11484
imp 11644 13416
imp 1032 13417
+ 61 1307
+ 13419 2364
= 13420 958
imp 11650 13421
imp 1032 13422
all 13423
+ 61 1325
+ 13425 2376
= 13426 372
imp 11657 13427
imp 1051 13428
all 13429
all 13430
+ 61 1342
+ 13432 1065
= 13433 372
imp 1344 13434
imp 1051 13435
all 13436
all 13437
all 13438
spec 1081 1278 1094
spec 13439 2342 13440
spec 13431 57 13441
spec 13424 11474 13442
spec 13418 0 13443
mp 1032 13444 1100
mp 11642 13445 11740
= 12516 13412
+ 889 1292
= 12507 13448
+ 13448 0
= 12508 13450
imp 2567 13451
imp 13449 13452
= 12533 8
= 12534 11
imp 2573 13455
imp 13454 13456
all 13457
= 12557 8
+ 12557 20
= 13460 11
imp 281 13461
imp 13459 13462
all 13463
all 13464
spec 351 12516 688
spec 13465 876 13466
spec 13458 13412 13467
spec 13453 2343 13468
= 12507 0
+ 61 1585
+ 13471 1583
+ 1585 1582
= 13473 1278
+ 1595 1593
= 13475 1292
+ 61 1595
+ 13477 1598
= 13478 13414
imp 13476 13479
imp 1032 13480
+ 1609 1607
= 13482 8
+ 61 1609
+ 13484 1612
= 13485 958
imp 13483 13486
imp 1032 13487
all 13488
+ 1624 1622
= 13490 8
+ 61 1624
+ 13492 1627
= 13493 372
imp 13491 13494
imp 1051 13495
all 13496
all 13497
+ 5638 113
= 13499 8
+ 61 5638
+ 13501 1065
= 13502 372
imp 13500 13503
imp 1051 13504
all 13505
all 13506
all 13507
spec 1081 1585 1094
spec 13508 1582 13509
spec 13498 57 13510
spec 13489 1278 13511
spec 13481 0 13512
mp 1032 13513 1100
+ 1584 1581
= 13515 1277
+ 1594 1592
= 13517 1291
+ 1661 1660
= 13519 1373
imp 13518 13520
imp 1288 13521
+ 1608 1606
= 13523 8
+ 1669 1668
= 13525 1316
imp 13524 13526
imp 1288 13527
all 13528
+ 1623 1621
= 13530 8
+ 1678 1677
= 13532 372
imp 13531 13533
imp 1321 13534
all 13535
all 13536
+ 5637 113
= 13538 8
+ 5735 1065
= 13540 372
imp 13539 13541
imp 1321 13542
all 13543
all 13544
all 13545
spec 1360 1584 1361
spec 13546 1581 13547
spec 13537 1 13548
spec 13529 1277 13549
spec 13522 8 13550
mp 1288 13551 1367
+ 1276 1580
= 13553 1276
+ 1706 1705
= 13555 1418
imp 6637 13556
imp 919 13557
= 6638 8
+ 1714 1713
= 13560 958
imp 13559 13561
imp 919 13562
all 13563
+ 1723 1722
= 13565 372
imp 6645 13566
imp 963 13567
all 13568
all 13569
+ 5778 992
= 13571 372
imp 1444 13572
imp 963 13573
all 13574
all 13575
all 13576
spec 1008 1276 1021
spec 13577 1580 13578
spec 13570 57 13579
spec 13564 1276 13580
spec 13558 20 13581
mp 919 13582 1027
+ 1463 1750
= 13584 1463
imp 6676 13585
imp 1288 13586
= 6679 1316
imp 11586 13588
imp 1288 13589
all 13590
= 6685 372
imp 6684 13592
imp 1321 13593
all 13594
all 13595
+ 1490 1065
= 13597 372
imp 1489 13598
imp 1321 13599
all 13600
all 13601
all 13602
spec 1360 1275 1361
spec 13603 1579 13604
spec 13596 1 13605
spec 13591 1275 13606
spec 13587 113 13607
mp 1288 13608 1367
mp 11580 13609 11611
mp 13554 13583 13610
mp 13516 13552 13611
mp 13474 13514 13612
= 12515 13471
+ 889 1595
= 12506 13615
+ 13615 0
= 12507 13617
imp 632 13618
imp 13616 13619
= 12532 8
= 12533 11
imp 798 13622
imp 13621 13623
all 13624
= 12556 8
+ 12556 20
= 13627 11
imp 281 13628
imp 13626 13629
all 13630
all 13631
spec 351 12515 688
spec 13632 20 13633
spec 13625 13471 13634
spec 13620 1583 13635
= 12506 0
+ 2985 1586
+ 2984 1585
= 13639 1585
+ 2989 1595
= 13641 1595
+ 2992 1599
= 13643 13477
imp 13642 13644
imp 1032 13645
+ 2997 1609
= 13647 8
+ 3000 1613
= 13649 958
imp 13648 13650
imp 1032 13651
all 13652
+ 3006 1624
= 13654 8
+ 3009 1628
= 13656 372
imp 13655 13657
imp 1051 13658
all 13659
all 13660
spec 4596 1585 4597
spec 13661 57 13662
spec 13653 1585 13663
spec 13646 0 13664
mp 1032 13665 1100
+ 2623 1584
= 13667 1584
+ 2631 1594
= 13669 1594
+ 3033 1661
= 13671 1661
imp 13670 13672
imp 1288 13673
+ 2642 1608
= 13675 8
+ 3040 1669
= 13677 1316
imp 13676 13678
imp 1288 13679
all 13680
+ 2654 1623
= 13682 8
+ 3048 1678
= 13684 372
imp 13683 13685
imp 1321 13686
all 13687
all 13688
spec 4636 1584 4637
spec 13689 1 13690
spec 13681 1584 13691
spec 13674 8 13692
mp 1288 13693 1367
+ 2734 1706
= 13695 1706
imp 1704 13696
imp 1288 13697
+ 2741 1714
= 13699 1316
imp 1712 13700
imp 1288 13701
all 13702
+ 2749 1723
= 13704 372
imp 1721 13705
imp 1321 13706
all 13707
all 13708
spec 2763 1276 2764
spec 13709 1 13710
spec 13703 1276 13711
spec 13698 20 13712
mp 1288 13713 1367
mp 1702 13714 1822
mp 13668 13694 13715
mp 13640 13666 13716
= 2862 3136
= 12506 4726
imp 1830 13719
imp 13718 13720
= 1853 8
= 12532 11
imp 1835 13723
imp 13722 13724
all 13725
+ 1805 20
= 13727 11
imp 281 13728
imp 1806 13729
all 13730
all 13731
spec 351 5 688
spec 13732 767 13733
spec 13726 2985 13734
spec 13721 1586 13735
mp 4872 13736 5032
mp 1826 13737 2332
subst 13637 13638 13471 13717 13738
mp 13614 13636 13739
mp 1827 13740 1926
subst 13470 13472 13412 13613 13741
mp 13447 13469 13742
mp 2563 13743 2974
subst 13398 13413 11475 13446 13744
mp 13397 13411 13745
subst 13306 13307 12585 13396 13746
spec 353 12517 688
subst 13303 13304 12585 13747 13748
mp 13279 13302 13749
mp 4980 13750 5029
subst 12584 13180 12585 13278 13751
subst 12584 12585 12575 13179 13752
mp 12581 12582 13753
intro 13754
mp 12531 12579 13755
+ 12521 0
= 13757 12507
imp 13758 95
all 13759
imp 13760 95
+ 12539 0
= 13762 12533
imp 13763 95
all 13764
imp 13765 95
+ 12533 8
= 12545 13767
imp 13768 95
all 13769
imp 13770 95
imp 4422 13771
imp 13766 13772
+ 12739 0
= 13774 12557
imp 13775 95
all 13776
imp 13777 95
+ 12741 0
+ 12557 8
= 13779 13780
imp 13781 95
all 13782
imp 13783 95
imp 109 13784
imp 13778 13785
all 13786
+ 128 540
+ 13788 363
+ 13789 57
+ 13790 0
= 13791 113
imp 13792 95
all 13793
imp 13794 95
+ 13790 20
+ 13796 0
= 13797 136
imp 13798 95
all 13799
imp 13800 95
imp 109 13801
imp 13795 13802
all 13803
all 13804
spec 145 12574 688
spec 13805 12516 13806
spec 13787 767 13807
spec 13773 876 13808
+ 12520 0
= 13810 12506
imp 13811 95
all 13812
imp 13813 95
+ 12538 0
= 13815 12532
imp 13816 95
all 13817
imp 13818 95
+ 12532 8
= 13762 13820
imp 13821 95
all 13822
imp 13823 95
imp 225 13824
imp 13819 13825
+ 12738 0
= 13827 12556
imp 13828 95
all 13829
imp 13830 95
+ 12927 0
+ 12556 8
= 13832 13833
imp 13834 95
all 13835
imp 13836 95
imp 109 13837
imp 13831 13838
all 13839
+ 13789 0
= 13841 113
imp 13842 95
all 13843
imp 13844 95
+ 13789 20
+ 13846 0
= 13847 136
imp 13848 95
all 13849
imp 13850 95
imp 109 13851
imp 13845 13852
all 13853
all 13854
spec 145 12573 688
spec 13855 12515 13856
spec 13840 57 13857
spec 13826 20 13858
= 5058 769
imp 13860 95
all 13861
imp 13862 95
+ 12519 0
= 13864 2862
imp 13865 95
all 13866
imp 13867 95
+ 12537 0
= 13869 1853
imp 13870 95
all 13871
imp 13872 95
+ 365 0
= 13874 8
imp 13875 95
all 13876
imp 13877 95
+ 1853 8
= 13815 13879
imp 13880 95
all 13881
imp 13882 95
imp 13878 13883
imp 13873 13884
+ 12737 0
= 13886 1805
imp 13887 95
all 13888
imp 13889 95
+ 13093 0
+ 1805 8
= 13891 13892
imp 13893 95
all 13894
imp 13895 95
imp 109 13896
imp 13890 13897
all 13898
+ 13788 0
= 13900 113
imp 13901 95
all 13902
imp 13903 95
+ 13788 20
+ 13905 0
= 13906 136
imp 13907 95
all 13908
imp 13909 95
imp 109 13910
imp 13904 13911
all 13912
all 13913
spec 145 12572 688
spec 13914 5 13915
spec 13899 21 13916
spec 13885 767 13917
= 13869 2862
imp 13919 95
all 13920
imp 13921 95
imp 793 13922
imp 5047 13923
spec 5065 113 5067
spec 13924 0 13925
mp 664 13926 688
imp 798 793
spec 111 113 688
spec 13928 0 13929
mp 632 13930 688
mp 789 13927 13931
mp 13868 13918 13932
imp 4139 13878
spec 111 21 688
spec 13934 767 13935
mp 768 13936 688
mp 13863 13933 13937
mp 13814 13859 13938
= 57 20
imp 2590 225
spec 111 57 688
spec 13941 20 13942
refl 20
law 13944
subst 317 20 57 688 13945
mp 13940 13943 13946
mp 299 13939 13947
mp 13761 13809 13948
mp 12496 13949 688
mp 12527 13756 13950
mp 12514 12518 13951
intro 13952
mp 12497 12505 13953
intro 13954
intro 13955
intro 13956
intro 13957
gen 13958
gen 13959
gen 13960
gen 13961
gen 13962
spec 12492 564 13963
spec 12484 540 13964
spec 12477 362 13965
spec 12470 237 13966
spec 12464 113 13967
mp 652 13968 688
mp 679 13969 688
mp 566 13970 688
mp 669 13971 688
mp 674 688 13972
mp 675 12459 13973
intro 13974
mp 669 13975 10496
intro 13976
mp 183 13977 10701
intro 13978
+ 697 0
= 13980 701
imp 13981 95
all 13982
imp 13983 95
imp 706 13984
imp 664 13985
imp 5116 13986
= 28 722
imp 13988 95
all 13989
imp 13990 95
+ 718 0
= 13992 722
imp 13993 95
all 13994
imp 13995 95
imp 727 13996
imp 664 13997
imp 13991 13998
all 13999
= 28 738
imp 14001 95
all 14002
imp 14003 95
+ 8644 0
= 14005 738
imp 14006 95
all 14007
imp 14008 95
imp 281 14009
imp 664 14010
imp 14004 14011
all 14012
all 14013
= 28 767
imp 14015 95
all 14016
imp 14017 95
= 14005 767
imp 14019 95
all 14020
imp 14021 95
imp 281 14022
imp 664 14023
imp 14018 14024
all 14025
all 14026
all 14027
s 767
+ 14029 0
= 14030 8644
imp 14031 95
all 14032
imp 14033 95
imp 14034 95
s 769
+ 14036 0
= 14037 8
imp 14038 95
all 14039
imp 14040 95
imp 14041 95
= 11 769
imp 14043 95
all 14044
imp 14045 95
imp 14042 14046
spec 343 8584 688
spec 14047 8573 14048
+ 767 1
+ 14050 8
+ 14051 8644
s 14052
+ 14053 0
= 14054 14052
imp 14055 95
all 14056
imp 14057 95
+ 8584 1
+ 14059 0
+ 14060 8573
spec 173 14061 688
+ 21 113
+ 14063 14029
+ 14064 0
= 14065 14052
imp 14066 95
all 14067
imp 14068 95
= 14054 14064
imp 14070 95
all 14071
imp 14072 95
+ 769 1
+ 14074 20
+ 14075 5198
s 14076
+ 14077 0
+ 345 128
+ 14079 14036
= 14078 14080
imp 14081 95
all 14082
imp 14083 95
+ 14080 0
= 14085 8
imp 14086 95
all 14087
imp 14088 95
= 14078 8
imp 14090 95
all 14091
imp 14092 95
imp 14089 14093
imp 14084 14094
+ 832 1
+ 14096 113
+ 14097 5255
s 14098
+ 14099 0
= 14100 20
imp 14101 95
all 14102
imp 14103 95
= 14100 8
imp 14105 95
all 14106
imp 14107 95
imp 109 14108
imp 14104 14109
all 14110
+ 11 20
+ 14112 10517
s 14061
spec 126 14114 688
spec 14111 14113 14115
spec 14095 14061 14116
+ 14114 1
= 14118 14113
spec 14071 1 688
+ 14053 1
= 14121 0
+ 890 10976
+ 889 14123
+ 61 14124
= 0 14064
= 14064 0
+ 889 9007
+ 61 14128
+ 355 10976
+ 907 14130
+ 54 14131
+ 14129 14132
+ 14128 14131
= 14134 14124
+ 355 3598
+ 12752 14136
= 14137 904
+ 61 12752
+ 54 14136
+ 14139 14140
+ 61 904
= 14141 14142
imp 14138 14143
imp 1032 14144
+ 908 3605
+ 7786 14146
= 14147 8
+ 54 14146
+ 12806 14149
= 14150 958
imp 14148 14151
imp 1032 14152
all 14153
+ 909 3615
+ 7795 14155
= 14156 8
+ 54 14155
+ 12813 14158
= 14159 372
imp 14157 14160
imp 1051 14161
all 14162
all 14163
+ 7808 113
= 14165 8
+ 12821 1065
= 14167 372
imp 14166 14168
imp 1051 14169
all 14170
all 14171
all 14172
spec 1081 14128 1094
spec 14173 14131 14174
spec 14164 57 14175
spec 14154 14124 14176
spec 14145 0 14177
mp 1032 14178 1100
+ 9007 14130
= 14180 14123
+ 2340 3598
= 14182 903
+ 54 3598
+ 9791 14184
+ 61 903
= 14185 14186
imp 14183 14187
imp 1032 14188
+ 2347 3605
= 14190 8
+ 54 3605
+ 9799 14192
= 14193 958
imp 14191 14194
imp 1032 14195
all 14196
+ 2358 3615
= 14198 8
+ 54 3615
+ 7945 14200
= 14201 372
imp 14199 14202
imp 1051 14203
all 14204
all 14205
+ 2370 113
= 14207 8
+ 7952 1065
= 14209 372
imp 14208 14210
imp 1051 14211
all 14212
all 14213
all 14214
spec 1081 9007 1094
spec 14215 14130 14216
spec 14206 57 14217
spec 14197 14123 14218
spec 14189 8 14219
mp 1032 14220 1100
= 10977 10976
= 10985 902
+ 61 902
= 10988 14224
imp 14223 14225
imp 1032 14226
+ 1590 921
= 14228 8
+ 2491 3745
= 14230 958
imp 14229 14231
imp 1032 14232
all 14233
+ 1604 944
= 14235 8
+ 2498 3752
= 14237 372
imp 14236 14238
imp 1051 14239
all 14240
all 14241
+ 1619 113
= 14243 8
+ 2506 1065
= 14245 372
imp 14244 14246
imp 1051 14247
all 14248
all 14249
all 14250
spec 1081 8901 1094
spec 14251 10976 14252
spec 14242 57 14253
spec 14234 10976 14254
spec 14227 20 14255
mp 1032 14256 1100
spec 11014 113 11027
mp 919 14258 1027
mp 11010 14259 11030
mp 14222 14257 14260
mp 14181 14221 14261
mp 14135 14179 14262
= 10517 14132
= 14112 14129
= 14063 12753
= 14029 0
+ 12753 0
= 14064 14268
imp 14267 14269
imp 14266 14270
= 14079 8
= 14036 0
= 14080 11
imp 14273 14274
imp 14272 14275
all 14276
+ 365 237
= 14278 8
+ 14278 20
= 14280 11
imp 281 14281
imp 14279 14282
all 14283
all 14284
spec 351 14112 688
spec 14285 10517 14286
spec 14277 14129 14287
spec 14271 14132 14288
= 14063 0
+ 61 9144
+ 54 9102
+ 14291 14292
+ 9144 9102
= 14294 14128
+ 1581 2341
= 14296 12752
+ 61 1581
+ 54 2341
+ 14298 14299
= 14300 14139
imp 14297 14301
imp 1032 14302
= 8207 8
+ 4088 2690
= 14305 958
imp 14304 14306
imp 1032 14307
all 14308
= 8209 8
+ 4095 2698
= 14311 372
imp 14310 14312
imp 1051 14313
all 14314
all 14315
+ 1621 113
= 14317 8
+ 4103 1065
= 14319 372
imp 14318 14320
imp 1051 14321
all 14322
all 14323
all 14324
spec 1081 9144 1094
spec 14325 9102 14326
spec 14316 57 14327
spec 14309 14128 14328
spec 14303 0 14329
mp 1032 14330 1100
= 9928 9791
imp 2731 14332
imp 1032 14333
= 9934 958
imp 9933 14335
imp 1032 14336
all 14337
= 8236 372
imp 2740 14339
imp 1051 14340
all 14341
all 14342
+ 1620 113
= 14344 8
+ 1722 1065
= 14346 372
imp 14345 14347
imp 1051 14348
all 14349
all 14350
all 14351
spec 1081 8902 1094
spec 14352 9007 14353
spec 14343 57 14354
spec 14338 9007 14355
spec 14334 8 14356
mp 1032 14357 1100
= 9964 9052
imp 2771 14359
imp 919 14360
= 2774 958
imp 9969 14362
imp 919 14363
all 14364
= 2780 372
imp 2779 14366
imp 963 14367
all 14368
all 14369
+ 1765 992
= 14371 372
imp 14244 14372
imp 963 14373
all 14374
all 14375
all 14376
spec 1008 8901 1021
spec 14377 8901 14378
spec 14370 57 14379
spec 14365 8901 14380
spec 14361 20 14381
mp 919 14382 1027
spec 2809 113 2830
mp 1288 14384 1367
mp 1288 14385 1367
mp 9958 14383 14386
mp 9922 14358 14387
mp 14295 14331 14388
= 20 14292
= 11 14291
= 21 4047
+ 4047 0
= 14063 14393
imp 632 14394
imp 14392 14395
= 345 8
= 14079 11
imp 798 14398
imp 14397 14399
all 14400
+ 365 20
= 14402 11
imp 281 14403
imp 366 14404
all 14405
all 14406
spec 351 11 688
spec 14407 20 14408
spec 14401 14291 14409
spec 14396 14292 14410
= 21 0
+ 54 9144
+ 907 8902
+ 61 14414
+ 14413 14415
+ 9144 14414
= 14417 9144
+ 54 1581
+ 61 2623
+ 14419 14420
= 14421 14298
imp 4182 14422
imp 919 14423
= 4183 8
= 4185 958
imp 14425 14426
imp 919 14427
all 14428
= 4191 372
imp 4190 14430
imp 963 14431
all 14432
all 14433
+ 1677 992
= 14435 372
imp 14318 14436
imp 963 14437
all 14438
all 14439
all 14440
spec 1008 9144 1021
spec 14441 14414 14442
spec 14434 57 14443
spec 14429 9144 14444
spec 14424 0 14445
mp 919 14446 1027
+ 8902 8902
= 14448 8902
+ 8914 9529
= 14450 8914
imp 4218 14451
imp 1032 14452
= 4219 8
= 4221 958
imp 14454 14455
imp 1032 14456
all 14457
= 4227 372
imp 4226 14459
imp 1051 14460
all 14461
all 14462
spec 14352 8902 14353
spec 14463 57 14464
spec 14458 8902 14465
spec 14453 8 14466
mp 1032 14467 1100
+ 8951 8951
= 14469 8951
imp 2771 14470
imp 1288 14471
= 4245 1316
imp 9969 14473
imp 1288 14474
all 14475
= 4249 372
imp 2779 14477
imp 1321 14478
all 14479
all 14480
+ 1765 1065
= 14482 372
imp 14244 14483
imp 1321 14484
all 14485
all 14486
all 14487
spec 1360 8901 1361
spec 14488 8901 14489
spec 14481 1 14490
spec 14476 8901 14491
spec 14472 20 14492
mp 1288 14493 1367
mp 9958 14494 14386
mp 14449 14468 14495
mp 14418 14447 14496
= 0 14415
= 8 14413
= 20 1582
+ 1582 0
= 21 14501
imp 105 14502
imp 14500 14503
spec 2855 0 2856
spec 349 14413 14505
spec 14504 14415 14506
= 0 1582
= 1582 0
+ 1 9144
= 1859 5
= 1581 0
= 1866 28
= 1580 0
= 1872 5
= 1579 0
= 1579 2
refl 8901
law 14518
subst 14517 908 1 1887 14519
subst 14516 1287 1 1871 14520
refl 9152
law 14522
subst 14515 8901 1 14521 14523
+ 0 1579
= 1580 14525
refl 8902
law 14527
subst 14526 355 1 2249 14528
subst 14514 9152 1287 14524 14529
subst 14514 1287 1 1871 14530
refl 9148
law 14532
subst 14513 8902 1 14531 14533
+ 0 1580
= 1581 14535
refl 9144
law 14537
subst 14536 889 8 2892 14538
subst 14512 9148 2868 14534 14539
subst 14512 2868 8 2870 14540
refl 14510
law 14542
subst 14511 9144 8 14541 14543
+ 0 1581
= 1582 14545
refl 14413
law 14547
subst 14546 54 1 1920 14548
subst 14509 14510 2862 14544 14549
subst 14509 2862 8 2863 14550
subst 14508 14413 8 14551 14548
mp 14499 14507 14552
= 0 2624
= 2624 0
+ 0 14414
= 2871 11
= 2623 0
+ 1 8902
= 2875 5
refl 14559
law 14561
subst 14560 8902 1 14531 14562
= 2623 14535
refl 14414
law 14565
subst 14564 907 1 1909 14566
subst 14558 14559 1287 14563 14567
subst 14558 1287 1 1871 14568
refl 14556
law 14570
subst 14557 14414 1 14569 14571
+ 0 2623
= 2624 14573
refl 14415
law 14575
subst 14574 61 0 3162 14576
subst 14555 14556 2 14572 14577
subst 14555 2 0 3140 14578
subst 14554 14415 0 14579 14576
mp 14498 14553 14580
subst 14412 14416 14291 14497 14581
mp 14391 14411 14582
= 0 2626
= 2626 0
+ 1 9102
= 2918 5
= 2341 0
= 2922 5
= 2340 0
= 2929 114
refl 9110
law 14592
subst 14591 8901 1 14521 14593
= 2340 14525
refl 9007
law 14596
subst 14595 890 20 1898 14597
subst 14590 9110 1863 14594 14598
subst 14590 1863 20 1865 14599
refl 9106
law 14601
subst 14589 9007 20 14600 14602
+ 0 2340
= 2341 14604
refl 9102
law 14606
subst 14605 907 1 1909 14607
subst 14588 9106 1853 14603 14608
subst 14588 1853 20 1854 14609
refl 14586
law 14611
subst 14587 9102 20 14610 14612
+ 0 2341
= 2626 14614
refl 14292
law 14616
subst 14615 54 1 1920 14617
subst 14585 14586 1853 14613 14618
subst 14585 1853 20 1854 14619
subst 14584 14292 20 14620 14617
mp 14390 14583 14621
subst 14290 14293 14129 14389 14622
mp 14265 14289 14623
+ 57 767
= 14625 0
+ 54 9080
+ 54 9326
+ 14627 14628
+ 9080 9326
= 14630 14131
+ 912 1584
= 14632 14136
+ 54 912
+ 54 1584
+ 14634 14635
= 14636 14140
imp 14633 14637
imp 1288 14638
+ 928 1594
= 14640 8
+ 1036 1661
= 14642 1316
imp 14641 14643
imp 1288 14644
all 14645
+ 951 1608
= 14647 8
+ 1045 1669
= 14649 372
imp 14648 14650
imp 1321 14651
all 14652
all 14653
+ 972 113
= 14655 8
+ 1055 1065
= 14657 372
imp 14656 14658
imp 1321 14659
all 14660
all 14661
all 14662
spec 1360 9080 1361
spec 14663 9326 14664
spec 14654 1 14665
spec 14646 14131 14666
spec 14639 0 14667
mp 1288 14668 1367
+ 9006 9184
= 14670 14130
+ 9017 9194
= 14672 14184
imp 3927 14673
imp 1288 14674
= 3928 8
+ 1107 1706
= 14677 1316
imp 14676 14678
imp 1288 14679
all 14680
+ 1116 1714
= 14682 372
imp 3936 14683
imp 1321 14684
all 14685
all 14686
+ 971 113
= 14688 8
+ 1125 1065
= 14690 372
imp 14689 14691
imp 1321 14692
all 14693
all 14694
all 14695
spec 1360 9006 1361
spec 14696 9184 14697
spec 14687 1 14698
spec 14681 14130 14699
spec 14675 8 14700
mp 1288 14701 1367
= 10572 10976
= 10580 10987
imp 3967 14704
imp 1288 14705
= 3968 8
= 3970 1316
imp 14707 14708
imp 1288 14709
all 14710
= 3976 372
imp 3975 14712
imp 1321 14713
all 14714
all 14715
+ 970 113
= 14717 8
+ 1171 1065
= 14719 372
imp 14718 14720
imp 1321 14721
all 14722
all 14723
all 14724
spec 1360 8706 1361
spec 14725 9183 14726
spec 14716 1 14727
spec 14711 10976 14728
spec 14706 20 14729
mp 1288 14730 1367
spec 3999 113 4012
mp 919 14732 1027
mp 3995 14733 4017
mp 14703 14731 14734
mp 14671 14702 14735
mp 14631 14669 14736
= 8584 14628
= 57 14627
+ 913 0
= 14625 14740
imp 9334 14741
imp 2589 14742
+ 57 769
= 14744 11
imp 1830 14745
imp 2572 14746
all 14747
spec 2584 8584 2585
spec 14748 14627 14749
spec 14743 14628 14750
spec 2592 9080 2593
= 57 9006
spec 2597 9006 2598
= 57 8706
spec 2602 8706 2603
spec 2607 57 2608
mp 2610 14757 2616
mp 14755 14756 14758
mp 14753 14754 14759
mp 9081 14752 14760
mp 14739 14751 14761
+ 54 9445
+ 907 9361
+ 54 14764
+ 14763 14765
+ 9445 14764
= 14767 9326
+ 54 1930
+ 54 1935
+ 14769 14770
= 14771 14635
imp 2013 14772
imp 1288 14773
= 2014 8
= 2018 1316
imp 14775 14776
imp 1288 14777
all 14778
= 2026 372
imp 2023 14780
imp 1321 14781
all 14782
all 14783
+ 1976 113
= 14785 8
+ 2033 1065
= 14787 372
imp 14786 14788
imp 1321 14789
all 14790
all 14791
all 14792
spec 1360 9445 1361
spec 14793 14764 14794
spec 14784 1 14795
spec 14779 9326 14796
spec 14774 0 14797
mp 1288 14798 1367
= 9373 9194
imp 2058 14800
imp 1288 14801
= 2063 1316
imp 9378 14803
imp 1288 14804
all 14805
= 2071 372
imp 2068 14807
imp 1321 14808
all 14809
all 14810
+ 1975 113
= 14812 8
+ 2078 1065
= 14814 372
imp 14813 14815
imp 1321 14816
all 14817
all 14818
all 14819
spec 1360 9359 1361
spec 14820 9361 14821
spec 14811 1 14822
spec 14806 9184 14823
spec 14802 8 14824
mp 1288 14825 1367
= 9412 9234
imp 2103 14827
imp 1288 14828
= 2108 1316
imp 9417 14830
imp 1288 14831
all 14832
= 2116 372
imp 2113 14834
imp 1321 14835
all 14836
all 14837
+ 1974 113
= 14839 8
+ 2123 1065
= 14841 372
imp 14840 14842
imp 1321 14843
all 14844
all 14845
all 14846
spec 1360 9358 1361
spec 14847 9360 14848
spec 14838 1 14849
spec 14833 9183 14850
spec 14829 20 14851
mp 1288 14852 1367
spec 2152 113 2172
mp 1032 14854 1100
mp 1789 14855 1820
mp 9402 14853 14856
mp 9363 14826 14857
mp 14768 14799 14858
= 534 14765
= 113 14763
= 128 1931
+ 1931 0
= 767 14863
imp 2184 14864
imp 14862 14865
= 769 11
imp 2184 14867
imp 1840 14868
all 14869
spec 6105 534 6106
spec 14870 14763 14871
spec 14866 14765 14872
= 0 1931
= 1931 0
+ 1 9445
= 2213 5
= 1930 0
= 2217 5
= 1929 0
= 2221 5
= 1928 0
= 1928 2
refl 9358
law 14884
subst 14883 891 113 2936 14885
subst 14882 2926 113 2928 14886
refl 9465
law 14888
subst 14881 9358 113 14887 14889
+ 0 1928
= 1929 14891
refl 9359
law 14893
subst 14892 355 1 2249 14894
subst 14880 9465 1805 14890 14895
subst 14880 1805 113 2913 14896
refl 9461
law 14898
subst 14879 9359 113 14897 14899
+ 0 1929
= 1930 14901
refl 9445
law 14903
subst 14902 907 1 1909 14904
subst 14878 9461 1805 14900 14905
subst 14878 1805 113 2913 14906
refl 14876
law 14908
subst 14877 9445 113 14907 14909
+ 0 1930
= 1931 14911
refl 14763
law 14913
subst 14912 54 1 1920 14914
subst 14875 14876 1805 14910 14915
subst 14875 1805 113 2913 14916
subst 14874 14763 113 14917 14914
mp 14861 14873 14918
= 534 14764
spec 2280 14764 2282
= 534 9361
spec 2286 9361 2292
= 534 9360
spec 2296 9360 2302
spec 2306 534 2312
mp 2314 14926 2325
mp 14924 14925 14927
mp 14922 14923 14928
mp 14920 14921 14929
mp 14860 14919 14930
subst 9334 14766 14628 14859 14931
mp 14738 14762 14932
subst 14626 14629 14132 14737 14933
spec 353 8584 688
subst 14267 10599 14132 14934 14935
mp 14264 14624 14936
subst 14127 14133 14125 14263 14937
refl 14113
law 14939
subst 14126 14113 14125 14938 14940
+ 54 14414
+ 14125 14942
+ 14124 14414
= 14944 14124
+ 54 2623
+ 14142 14946
= 14947 14142
imp 13216 14948
imp 1032 14949
= 5448 8
= 13217 958
imp 14951 14952
imp 1032 14953
all 14954
= 7290 372
imp 13221 14956
imp 1051 14957
all 14958
all 14959
+ 967 113
= 14961 8
+ 1054 1065
= 14963 372
imp 14962 14964
imp 1051 14965
all 14966
all 14967
all 14968
spec 1081 14124 1094
spec 14969 14414 14970
spec 14960 57 14971
spec 14955 14124 14972
spec 14950 0 14973
mp 1032 14974 1100
+ 14123 8902
= 14976 14123
+ 14186 9529
= 14978 14186
imp 13237 14979
imp 1032 14980
= 5490 8
= 13238 958
imp 14982 14983
imp 1032 14984
all 14985
= 5494 372
imp 13242 14987
imp 1051 14988
all 14989
all 14990
+ 966 113
= 14992 8
+ 1124 1065
= 14994 372
imp 14993 14995
imp 1051 14996
all 14997
all 14998
all 14999
spec 1081 14123 1094
spec 15000 8902 15001
spec 14991 57 15002
spec 14986 14123 15003
spec 14981 8 15004
mp 1032 15005 1100
+ 10976 8901
= 15007 10976
+ 14224 8951
= 15009 14224
imp 3742 15010
imp 1032 15011
= 3743 8
= 13257 958
imp 15013 15014
imp 1032 15015
all 15016
= 5530 372
imp 3751 15018
imp 1051 15019
all 15020
all 15021
+ 965 113
= 15023 8
+ 1170 1065
= 15025 372
imp 15024 15026
imp 1051 15027
all 15028
all 15029
all 15030
spec 1081 10976 1094
spec 15031 8901 15032
spec 15022 57 15033
spec 15017 10976 15034
spec 15012 20 15035
mp 1032 15036 1100
spec 3785 113 3798
mp 1032 15038 1100
mp 3781 15039 1232
mp 15008 15037 15040
mp 14977 15006 15041
mp 14945 14975 15042
= 1 14942
= 14114 14125
= 14053 905
+ 905 0
= 14121 15047
imp 4998 15048
imp 15046 15049
= 14077 8
+ 14077 1
= 15052 11
imp 4998 15053
imp 15051 15054
all 15055
= 14099 8
+ 14099 20
= 15058 11
imp 281 15059
imp 15057 15060
all 15061
all 15062
spec 351 14114 688
spec 15063 1 15064
spec 15056 14125 15065
spec 15050 14942 15066
= 14053 0
+ 57 14061
+ 57 14052
= 15070 0
+ 890 9183
+ 889 15072
+ 61 15073
+ 14627 15074
+ 9080 15073
= 15076 14124
+ 61 11473
+ 14634 15078
= 15079 14142
imp 13334 15080
imp 919 15081
= 7439 8
= 13335 958
imp 15083 15084
imp 919 15085
all 15086
= 7444 372
imp 13339 15088
imp 963 15089
all 15090
all 15091
+ 1055 992
= 15093 372
imp 14656 15094
imp 963 15095
all 15096
all 15097
all 15098
spec 1008 9080 1021
spec 15099 15073 15100
spec 15092 57 15101
spec 15087 14124 15102
spec 15082 0 15103
mp 919 15104 1027
+ 9006 15072
= 15106 14123
+ 61 11472
+ 9017 15108
= 15109 14186
imp 13355 15110
imp 919 15111
= 7478 8
= 13356 958
imp 15113 15114
imp 919 15115
all 15116
= 7483 372
imp 13360 15118
imp 963 15119
all 15120
all 15121
+ 1125 992
= 15123 372
imp 14689 15124
imp 963 15125
all 15126
all 15127
all 15128
spec 1008 9006 1021
spec 15129 15072 15130
spec 15122 57 15131
spec 15117 14123 15132
spec 15112 8 15133
mp 919 15134 1027
+ 61 1275
+ 9051 15136
= 15137 14224
imp 3967 15138
imp 919 15139
= 13375 958
imp 14707 15141
imp 919 15142
all 15143
= 7518 372
imp 3975 15145
imp 963 15146
all 15147
all 15148
+ 1171 992
= 15150 372
imp 14718 15151
imp 963 15152
all 15153
all 15154
all 15155
spec 1008 8706 1021
spec 15156 9183 15157
spec 15149 57 15158
spec 15144 10976 15159
spec 15140 20 15160
mp 919 15161 1027
mp 14703 15162 14734
mp 15107 15135 15163
mp 15077 15105 15164
= 14061 15074
= 14052 0
= 15070 14740
imp 15167 15168
imp 2589 15169
= 14076 0
+ 57 14076
= 15172 11
imp 15171 15173
imp 2572 15174
all 15175
spec 2584 14061 2585
spec 15176 14627 15177
spec 15170 15074 15178
mp 14739 15179 14761
+ 61 9326
+ 54 14128
+ 15181 15182
+ 9326 14128
= 15184 15073
+ 1584 12752
= 15186 11473
+ 61 1584
+ 54 12752
+ 15188 15189
= 15190 15078
imp 15187 15191
imp 1032 15192
= 7898 8
+ 61 1594
+ 54 7786
+ 15195 15196
= 15197 958
imp 15194 15198
imp 1032 15199
all 15200
= 7900 8
= 7904 372
imp 15202 15203
imp 1051 15204
all 15205
all 15206
+ 1623 113
= 15208 8
+ 7910 1065
= 15210 372
imp 15209 15211
imp 1051 15212
all 15213
all 15214
all 15215
spec 1081 9326 1094
spec 15216 14128 15217
spec 15207 57 15218
spec 15201 15073 15219
spec 15193 0 15220
mp 1032 15221 1100
+ 9184 9007
= 15223 15072
+ 9194 9791
= 15225 15108
imp 11698 15226
imp 919 15227
= 7941 8
+ 1706 9799
= 15230 958
imp 15229 15231
imp 919 15232
all 15233
= 7946 372
imp 11703 15235
imp 963 15236
all 15237
all 15238
+ 1323 113
= 15240 8
+ 1723 992
= 15242 372
imp 15241 15243
imp 963 15244
all 15245
all 15246
all 15247
spec 1008 9184 1021
spec 15248 9007 15249
spec 15239 57 15250
spec 15234 15072 15251
spec 15228 8 15252
mp 919 15253 1027
+ 9183 8901
= 15255 9183
+ 9234 9052
= 15257 15136
imp 11580 15258
imp 919 15259
= 6675 8
= 11720 958
imp 15261 15262
imp 919 15263
all 15264
= 7980 372
imp 11586 15266
imp 963 15267
all 15268
all 15269
+ 1322 113
= 15271 8
+ 1480 992
= 15273 372
imp 15272 15274
imp 963 15275
all 15276
all 15277
all 15278
spec 1008 9183 1021
spec 15279 8901 15280
spec 15270 57 15281
spec 15265 9183 15282
spec 15260 20 15283
mp 919 15284 1027
spec 6718 113 6731
mp 1032 15286 1100
mp 6714 15287 1540
mp 15256 15285 15288
mp 15224 15254 15289
mp 15185 15222 15290
= 8573 15182
= 14060 15181
+ 889 1584
= 14051 15294
+ 15294 0
= 14052 15296
imp 9901 15297
imp 15295 15298
= 14075 8
= 5198 0
= 14076 11
imp 15301 15302
imp 15300 15303
all 15304
= 14097 8
+ 14097 20
= 15307 11
imp 281 15308
imp 15306 15309
all 15310
all 15311
spec 351 14060 688
spec 15312 8573 15313
spec 15305 15181 15314
spec 15299 15182 15315
= 14051 0
+ 14628 14415
+ 9326 14414
= 15319 9326
+ 1584 2623
= 15321 1584
+ 14635 14420
= 15323 15188
imp 15322 15324
imp 919 15325
= 6597 8
+ 1661 2689
= 15328 958
imp 15327 15329
imp 919 15330
all 15331
= 6599 8
= 8105 372
imp 15333 15334
imp 963 15335
all 15336
all 15337
+ 1678 992
= 15339 372
imp 15209 15340
imp 963 15341
all 15342
all 15343
all 15344
spec 1008 9326 1021
spec 15345 14414 15346
spec 15338 57 15347
spec 15332 9326 15348
spec 15326 0 15349
mp 919 15350 1027
+ 9184 8902
= 15352 9184
+ 9194 9529
= 15354 9194
imp 13554 15355
imp 1288 15356
= 6636 8
+ 1706 2734
= 15359 1316
imp 15358 15360
imp 1288 15361
all 15362
= 6640 372
imp 13559 15364
imp 1321 15365
all 15366
all 15367
+ 1723 1065
= 15369 372
imp 15241 15370
imp 1321 15371
all 15372
all 15373
all 15374
spec 1360 9184 1361
spec 15375 8902 15376
spec 15368 1 15377
spec 15363 9184 15378
spec 15357 8 15379
mp 1288 15380 1367
+ 9234 8951
= 15382 9234
imp 11580 15383
imp 1288 15384
= 13584 1316
imp 15261 15386
imp 1288 15387
all 15388
= 6679 372
imp 11586 15390
imp 1321 15391
all 15392
all 15393
+ 1480 1065
= 15395 372
imp 15272 15396
imp 1321 15397
all 15398
all 15399
all 15400
spec 1360 9183 1361
spec 15401 8901 15402
spec 15394 1 15403
spec 15389 9183 15404
spec 15385 20 15405
mp 1288 15406 1367
mp 15256 15407 15288
mp 15353 15381 15408
mp 15320 15351 15409
= 14059 14628
= 14050 1585
+ 1585 0
= 14051 15413
imp 105 15414
imp 15412 15415
= 14074 8
= 14075 11
imp 281 15418
imp 15417 15419
all 15420
= 14096 8
+ 14096 20
= 15423 11
imp 281 15424
imp 15422 15425
all 15426
all 15427
spec 351 14059 688
spec 15428 0 15429
spec 15421 14628 15430
spec 15416 14415 15431
= 14050 0
+ 14628 14942
+ 14635 14946
= 15435 14635
imp 15322 15436
imp 1288 15437
+ 1661 3033
= 15439 1316
imp 15327 15440
imp 1288 15441
all 15442
= 6601 372
imp 15333 15444
imp 1321 15445
all 15446
all 15447
+ 1678 1065
= 15449 372
imp 15209 15450
imp 1321 15451
all 15452
all 15453
all 15454
spec 1360 9326 1361
spec 15455 14414 15456
spec 15448 1 15457
spec 15443 9326 15458
spec 15438 0 15459
mp 1288 15460 1367
mp 15320 15461 15409
= 767 1585
= 14050 15413
imp 4998 15464
imp 15463 15465
= 14074 11
imp 4998 15467
imp 9339 15468
all 15469
= 832 8
+ 832 20
= 15472 11
imp 281 15473
imp 15471 15474
all 15475
all 15476
spec 351 8584 688
spec 15477 1 15478
spec 15470 14628 15479
spec 15466 14942 15480
mp 14738 15481 14932
= 1 14414
spec 5000 14414 5001
= 1 8902
spec 5005 8902 5006
= 1 8901
spec 5010 8901 5011
spec 5015 1 5016
mp 5018 15489 5024
mp 15487 15488 15490
mp 15485 15486 15491
mp 15483 15484 15492
mp 15044 15482 15493
subst 15433 15434 14628 15462 15494
mp 15411 15432 15495
mp 14498 15496 14580
subst 15317 15318 15181 15410 15497
mp 15293 15316 15498
+ 14413 14292
+ 14419 14299
= 15501 15189
imp 14297 15502
imp 1288 15503
+ 1660 2690
= 15505 1316
imp 14304 15506
imp 1288 15507
all 15508
= 8211 372
imp 14310 15510
imp 1321 15511
all 15512
all 15513
+ 1677 1065
= 15515 372
imp 14318 15516
imp 1321 15517
all 15518
all 15519
all 15520
spec 1360 9144 1361
spec 15521 9102 15522
spec 15514 1 15523
spec 15509 14128 15524
spec 15504 0 15525
mp 1288 15526 1367
mp 14295 15527 14388
= 8644 14501
imp 632 15529
imp 14500 15530
= 5198 11
imp 798 15532
imp 280 15533
all 15534
spec 2855 20 2856
spec 15535 14413 15536
spec 15531 14292 15537
mp 14499 15538 14552
mp 14390 15539 14621
subst 9901 15500 15182 15528 15540
mp 15292 15499 15541
subst 15167 15183 15074 15291 15542
mp 15166 15180 15543
subst 15071 15075 14125 15165 15544
spec 353 14061 688
subst 15068 15069 14125 15545 15546
mp 15045 15067 15547
mp 15044 15548 15493
subst 14122 14943 14125 15043 15549
subst 14122 14125 14113 14941 15550
mp 14119 14120 15551
intro 15552
mp 14073 14117 15553
+ 14063 0
= 15555 14051
imp 15556 95
all 15557
imp 15558 95
+ 14079 0
= 15560 14075
imp 15561 95
all 15562
imp 15563 95
+ 14075 8
= 14085 15565
imp 15566 95
all 15567
imp 15568 95
imp 14041 15569
imp 15564 15570
+ 14278 0
= 15572 14097
imp 15573 95
all 15574
imp 15575 95
+ 14280 0
+ 14097 8
= 15577 15578
imp 15579 95
all 15580
imp 15581 95
imp 109 15582
imp 15576 15583
all 15584
+ 857 362
+ 15586 0
= 15587 113
imp 15588 95
all 15589
imp 15590 95
+ 15586 20
+ 15592 0
= 15593 136
imp 15594 95
all 15595
imp 15596 95
imp 109 15597
imp 15591 15598
all 15599
all 15600
spec 145 14112 688
spec 15601 14060 15602
spec 15585 10517 15603
spec 15571 8573 15604
= 22 14050
imp 15606 95
all 15607
imp 15608 95
= 5058 14074
imp 15610 95
all 15611
imp 15612 95
+ 14074 8
= 15560 15614
imp 15615 95
all 15616
imp 15617 95
imp 789 15618
imp 15613 15619
= 13874 14096
imp 15621 95
all 15622
imp 15623 95
+ 14402 0
+ 14096 8
= 15625 15626
imp 15627 95
all 15628
imp 15629 95
imp 109 15630
imp 15624 15631
all 15632
+ 857 0
= 15634 113
imp 15635 95
all 15636
imp 15637 95
+ 857 20
+ 15639 0
= 15640 136
imp 15641 95
all 15642
imp 15643 95
imp 109 15644
imp 15638 15645
all 15646
all 15647
spec 145 11 688
spec 15648 14059 15649
spec 15633 20 15650
spec 15620 0 15651
= 114 769
imp 15653 95
all 15654
imp 15655 95
= 5058 10098
imp 15657 95
all 15658
imp 15659 95
imp 109 15660
imp 15656 15661
= 135 5269
imp 15663 95
all 15664
imp 15665 95
imp 109 15666
imp 5211 15667
all 15668
= 644 113
imp 15670 95
all 15671
imp 15672 95
= 4433 136
imp 15674 95
all 15675
imp 15676 95
imp 109 15677
imp 15673 15678
all 15679
all 15680
spec 145 8 688
spec 15681 8584 15682
spec 15669 0 15683
spec 15662 1 15684
mp 14018 15685 688
mp 664 15686 688
mp 15609 15652 15687
mp 122 15688 8504
mp 15559 15605 15689
mp 14034 15690 688
mp 14069 15554 15691
mp 14058 14062 15692
intro 15693
mp 14035 14049 15694
intro 15695
intro 15696
intro 15697
gen 15698
gen 15699
gen 15700
gen 15701
spec 14028 564 15702
spec 14014 540 15703
spec 14000 237 15704
spec 13987 113 15705
mp 643 15706 688
mp 652 15707 688
mp 679 15708 688
mp 596 688 15709
mp 444 13979 15710
intro 15711
mp 293 15712 10883
intro 15713
mp 566 15714 11254
intro 15715
mp 557 15716 11351
intro 15717
mp 552 15718 11351
intro 15719
mp 546 15720 11351
intro 15721
mp 686 11358 15722
intro 15723
intro 15724
= 565 1
imp 15726 5018
* 535 0
+ 15728 1
= 15729 1
imp 15730 95
all 15731
imp 15732 95
imp 15733 95
imp 539 15734
imp 15735 95
imp 539 15736
imp 15737 95
imp 15727 15738
imp 15739 95
imp 15726 677
+ 15728 128
= 15742 1
imp 15743 95
all 15744
imp 15745 95
imp 15746 95
imp 557 15747
imp 15748 95
imp 539 15749
imp 15750 95
imp 15741 15751
imp 15752 95
= 535 1
= 128 1
imp 15754 15755
= 548 701
imp 15757 95
all 15758
imp 15759 95
* 701 0
+ 15761 237
= 15762 1
imp 15763 95
all 15764
imp 15765 95
imp 15766 95
imp 15760 15767
imp 15768 95
imp 10707 15769
imp 15770 95
imp 15756 15771
imp 15772 95
imp 15754 183
+ 15761 8
= 15775 1
imp 15776 95
all 15777
imp 15778 95
imp 15779 95
imp 5105 15780
imp 15781 95
imp 10707 15782
imp 15783 95
imp 15774 15784
imp 15785 95
imp 15786 798
imp 15773 15787
= 701 1
imp 15789 444
= 221 722
imp 15791 95
all 15792
imp 15793 95
* 722 0
+ 15795 20
= 15796 1
imp 15797 95
all 15798
imp 15799 95
imp 15800 95
imp 8568 15801
imp 15802 95
imp 15794 15803
imp 15804 95
imp 15790 15805
imp 15806 95
imp 15789 183
= 10 722
imp 15809 95
all 15810
imp 15811 95
+ 15795 8
= 15813 1
imp 15814 95
all 15815
imp 15816 95
imp 15817 95
imp 15812 15818
imp 15819 95
imp 15794 15820
imp 15821 95
imp 15808 15822
imp 15823 95
imp 15824 105
imp 15807 15825
all 15826
= 305 1
imp 15828 95
all 15829
imp 15830 95
imp 15831 95
imp 303 15832
imp 15833 95
imp 299 15834
imp 15835 95
imp 445 15836
imp 15837 95
imp 293 183
= 323 1
imp 15840 95
all 15841
imp 15842 95
imp 15843 95
imp 322 15844
imp 15845 95
imp 299 15846
imp 15847 95
imp 15839 15848
imp 15849 95
imp 15850 105
imp 15838 15851
all 15852
all 15853
spec 339 1 688
spec 15854 565 15855
spec 15827 113 15856
spec 15788 1 15857
mp 15753 15858 688
intro 5024
mp 15727 688 15860
mp 539 688 688
* 565 1
+ 15863 1
= 15864 1
spec 15731 1 688
* 535 1
+ 15867 1
= 15868 0
= 15868 2
= 15867 0
+ 57 564
+ 57 15872
* 15873 1
mul0 15873
law 15875
= 15867 51
= 535 0
+ 564 9265
+ 533 9265
= 15880 0
+ 564 57
+ 57 15882
+ 533 57
+ 57 15884
= 15885 221
+ 0 533
= 711 15887
spec 18 564 688
spec 15888 57 15889
refl 15883
law 15891
subst 15886 15882 15872 15890 15892
+ 533 221
+ 57 711
= 15894 15895
+ 700 11
+ 700 0
+ 8 15898
= 15897 15899
all 15900
spec 37 564 688
spec 15901 57 15902
spec 15896 57 15903
subst 15881 15883 15873 15893 15904
= 535 711
= 0 9265
add0 57
law 15908
subst 9305 1031 57 15909 9307
subst 9303 9304 534 15910 9310
refl 9265
law 15912
subst 15907 9265 534 15911 15913
refl 565
law 15915
subst 15906 534 9265 15914 15916
subst 15878 15879 15873 15905 15917
refl 15863
law 15919
subst 15877 565 15873 15918 15920
subst 15871 15874 1 15876 15921
refl 15864
law 15923
subst 15870 15863 1 15922 15924
subst 15869 1287 1 1871 15925
mp 15865 15866 15926
intro 15927
mp 15733 15862 15928
intro 15929
intro 15930
mp 15737 15861 15931
intro 15932
mp 15740 15859 15933
intro 15934
mp 678 15725 15935
intro 15936
imp 15786 183
spec 531 565 688
spec 15938 113 15939
mp 15753 15940 688
mp 677 15937 15941
intro 15942
= 589 589
imp 15726 15944
+ 15728 583
= 15946 583
imp 15947 95
all 15948
imp 15949 95
imp 15950 95
imp 674 15951
imp 15952 95
imp 539 15953
imp 15954 95
imp 15945 15955
imp 15956 95
imp 15726 675
+ 15728 237
= 15959 583
imp 15960 95
all 15961
imp 15962 95
imp 15963 95
imp 552 15964
imp 15965 95
imp 539 15966
imp 15967 95
imp 15958 15968
imp 15969 95
= 237 583
imp 15754 15971
= 8452 701
imp 15973 95
all 15974
imp 15975 95
+ 15761 362
= 15977 697
imp 15978 95
all 15979
imp 15980 95
imp 15981 95
imp 15976 15982
imp 15983 95
imp 10707 15984
imp 15985 95
imp 15972 15986
imp 15987 95
imp 15754 11359
= 15775 697
imp 15990 95
all 15991
imp 15992 95
imp 15993 95
imp 5105 15994
imp 15995 95
imp 10707 15996
imp 15997 95
imp 15989 15998
imp 15999 95
imp 16000 2846
imp 15988 16001
= 8 697
imp 15789 16003
= 15796 5157
imp 16005 95
all 16006
imp 16007 95
imp 16008 95
imp 8568 16009
imp 16010 95
imp 15794 16011
imp 16012 95
imp 16004 16013
imp 16014 95
= 0 697
imp 15789 16016
= 15813 5157
imp 16018 95
all 16019
imp 16020 95
imp 16021 95
imp 15812 16022
imp 16023 95
imp 15794 16024
imp 16025 95
imp 16017 16026
imp 16027 95
imp 16028 105
imp 16015 16029
all 16030
= 8 5157
imp 293 16032
+ 533 721
= 305 16034
imp 16035 95
all 16036
imp 16037 95
imp 16038 95
imp 303 16039
imp 16040 95
imp 299 16041
imp 16042 95
imp 16033 16043
imp 16044 95
= 0 5157
imp 293 16046
= 323 16034
imp 16048 95
all 16049
imp 16050 95
imp 16051 95
imp 322 16052
imp 16053 95
imp 299 16054
imp 16055 95
imp 16047 16056
imp 16057 95
imp 16058 105
imp 16045 16059
all 16060
all 16061
spec 339 589 688
spec 16062 565 16063
spec 16031 128 16064
spec 16002 589 16065
mp 15970 16066 688
refl 589
law 16068
intro 16069
mp 15945 688 16070
mp 674 688 688
+ 15863 589
= 16073 589
spec 15948 1 688
+ 15867 583
= 16076 0
+ 1 589
spec 6 589 688
+ 0 583
= 16076 16080
refl 16073
law 16082
subst 16081 15863 1 15922 16083
subst 16077 16078 589 16079 16084
mp 16074 16075 16085
intro 16086
mp 15950 16072 16087
intro 16088
intro 16089
mp 15954 16071 16090
intro 16091
mp 15957 16067 16092
intro 16093
mp 676 15943 16094
intro 16095
imp 15726 2610
+ 15728 57
= 16098 57
imp 16099 95
all 16100
imp 16101 95
imp 16102 95
imp 668 16103
imp 16104 95
imp 539 16105
imp 16106 95
imp 16097 16107
imp 16108 95
imp 15726 669
+ 15728 540
= 16111 57
imp 16112 95
all 16113
imp 16114 95
imp 16115 95
imp 546 16116
imp 16117 95
imp 539 16118
imp 16119 95
imp 16110 16120
imp 16121 95
imp 15754 12460
= 681 701
imp 16124 95
all 16125
imp 16126 95
+ 15761 564
= 16128 57
imp 16129 95
all 16130
imp 16131 95
imp 16132 95
imp 16127 16133
imp 16134 95
imp 10707 16135
imp 16136 95
imp 16123 16137
imp 16138 95
= 0 57
imp 15754 16140
= 15775 57
imp 16142 95
all 16143
imp 16144 95
imp 16145 95
imp 5105 16146
imp 16147 95
imp 10707 16148
imp 16149 95
imp 16141 16150
imp 16151 95
= 540 0
imp 16152 16153
imp 16139 16154
= 8 57
imp 15789 16156
= 15796 57
imp 16158 95
all 16159
imp 16160 95
imp 16161 95
imp 8568 16162
imp 16163 95
imp 15794 16164
imp 16165 95
imp 16157 16166
imp 16167 95
imp 15789 16140
= 15813 57
imp 16170 95
all 16171
imp 16172 95
imp 16173 95
imp 15812 16174
imp 16175 95
imp 15794 16176
imp 16177 95
imp 16169 16178
imp 16179 95
imp 16180 105
imp 16168 16181
all 16182
imp 293 16156
= 305 57
imp 16185 95
all 16186
imp 16187 95
imp 16188 95
imp 303 16189
imp 16190 95
imp 299 16191
imp 16192 95
imp 16184 16193
imp 16194 95
imp 293 16140
= 323 57
imp 16197 95
all 16198
imp 16199 95
imp 16200 95
imp 322 16201
imp 16202 95
imp 299 16203
imp 16204 95
imp 16196 16205
imp 16206 95
imp 16207 105
imp 16195 16208
all 16209
all 16210
spec 339 57 688
spec 16211 565 16212
spec 16183 362 16213
spec 16155 57 16214
mp 16122 16215 688
intro 2616
mp 16097 688 16217
mp 668 688 688
+ 15863 57
= 16220 57
spec 16100 1 688
+ 15867 57
= 16223 0
= 16223 3573
refl 16220
law 16226
subst 16225 15863 1 15922 16227
subst 16224 918 57 1027 16228
mp 16221 16222 16229
intro 16230
mp 16102 16219 16231
intro 16232
intro 16233
mp 16106 16218 16234
intro 16235
mp 16109 16216 16236
intro 16237
mp 670 16096 16238
intro 16239
imp 609 95
imp 604 16241
imp 16242 95
= 5096 1
imp 16244 95
all 16245
imp 16246 95
imp 16247 598
imp 10502 183
imp 16249 95
imp 16248 16250
imp 16251 95
imp 16252 664
imp 5047 661
= 5 20
imp 16255 95
all 16256
imp 16257 95
imp 16258 183
imp 16259 95
imp 16254 16260
imp 16261 95
imp 16262 664
all 16263
spec 517 1 688
spec 16264 565 16265
spec 16253 0 16266
mp 16243 16267 688
mp 664 16240 16268
intro 16269
imp 597 95
imp 591 16271
imp 16272 95
imp 5138 95
all 16274
imp 16275 95
imp 16276 584
imp 13984 183
imp 16278 95
imp 16277 16279
imp 16280 95
= 11 697
imp 16282 95
all 16283
imp 16284 95
imp 16281 16285
= 28 5157
imp 16287 95
all 16288
imp 16289 95
imp 16290 16282
+ 5157 0
= 16292 20
imp 16293 95
all 16294
imp 16295 95
imp 16296 183
imp 16297 95
imp 16291 16298
imp 16299 95
= 11 5157
imp 16301 95
all 16302
imp 16303 95
imp 16300 16304
all 16305
spec 517 589 688
spec 16306 565 16307
spec 16286 8 16308
mp 16273 16309 688
mp 660 16270 16310
intro 16311
imp 582 95
imp 581 16313
imp 16314 95
= 5096 57
imp 16316 95
all 16317
imp 16318 95
imp 16319 575
imp 10707 183
imp 16321 95
imp 16320 16322
imp 16323 95
imp 16324 10889
imp 11225 10886
imp 471 183
imp 16327 95
imp 16326 16328
imp 16329 95
imp 16330 10889
all 16331
spec 517 57 688
spec 16332 565 16333
spec 16325 20 16334
mp 16315 16335 688
mp 656 16312 16336
intro 16337
imp 15786 664
imp 529 664
all 16340
spec 513 1 688
spec 16341 565 16342
spec 16339 113 16343
mp 15753 16344 688
mp 652 16338 16345
intro 16346
imp 16000 16285
imp 444 16016
= 372 5157
imp 16350 95
all 16351
imp 16352 95
imp 16353 95
imp 231 16354
imp 16355 95
imp 471 16356
imp 16357 95
imp 16349 16358
imp 16359 95
imp 16360 16304
all 16361
spec 513 589 688
spec 16362 565 16363
spec 16348 128 16364
mp 15970 16365 688
mp 648 16347 16366
intro 16367
imp 574 95
imp 567 16369
imp 16370 95
= 690 701
imp 16372 95
all 16373
imp 16374 95
imp 16375 560
= 5096 564
imp 16377 95
all 16378
imp 16379 95
imp 16380 183
imp 16381 95
imp 16376 16382
imp 16383 95
imp 16384 8554
imp 13991 8551
= 5156 20
imp 16387 95
all 16388
imp 16389 95
imp 16390 183
imp 16391 95
imp 16386 16392
imp 16393 95
imp 16394 8572
all 16395
spec 517 565 688
spec 16396 362 16397
spec 16385 237 16398
mp 16371 16399 688
mp 643 16368 16400
intro 16401
imp 16152 10889
imp 444 16140
= 372 57
imp 16405 95
all 16406
imp 16407 95
imp 16408 95
imp 231 16409
imp 16410 95
imp 471 16411
imp 16412 95
imp 16404 16413
imp 16414 95
imp 16415 10889
all 16416
spec 513 57 688
spec 16417 565 16418
spec 16403 362 16419
mp 16122 16420 688
mp 638 16402 16421
intro 16422
imp 15726 183
= 10 535
imp 16425 95
all 16426
imp 16427 95
+ 15728 8
= 16429 1
imp 16430 95
all 16431
imp 16432 95
imp 16433 95
imp 16428 16434
imp 16435 95
imp 539 16436
imp 16437 95
imp 16424 16438
imp 16439 95
spec 15788 0 15857
mp 15753 16441 688
imp 598 183
+ 10183 0
= 16444 1
imp 16445 183
all 16446
spec 206 0 688
spec 205 1 16448
imp 225 95
imp 16450 664
spec 343 1 688
spec 16451 0 16452
+ 8620 8
+ 16454 0
= 16455 1
imp 16456 95
all 16457
imp 16458 95
= 221 16454
imp 16460 95
all 16461
imp 16462 95
+ 8584 20
= 221 16464
imp 16465 95
all 16466
imp 16467 95
+ 16464 0
= 16469 8
imp 16470 95
all 16471
imp 16472 95
imp 16473 225
imp 16468 16474
spec 10544 16444 10546
spec 16475 1 16476
+ 221 8
+ 57 16478
= 16479 16444
spec 16461 16478 688
+ 2982 20
+ 57 16482
= 16483 0
+ 61 10216
= 0 16454
= 16454 0
+ 10217 10964
+ 10216 10629
= 16489 10216
+ 9177 8895
= 16491 9177
+ 10230 10970
+ 61 9177
= 16493 16494
imp 16492 16495
imp 919 16496
= 15255 8
+ 9227 9046
= 16499 958
imp 16498 16500
imp 919 16501
all 16502
= 11579 8
= 15257 372
imp 16504 16505
imp 963 16506
all 16507
all 16508
+ 1289 113
= 16510 8
+ 1463 992
= 16512 372
imp 16511 16513
imp 963 16514
all 16515
all 16516
all 16517
spec 1008 10216 1021
spec 16518 10629 16519
spec 16509 57 16520
spec 16503 10216 16521
spec 16497 0 16522
mp 919 16523 1027
spec 6718 8 6731
mp 1032 16525 1100
mp 6714 16526 1540
mp 16490 16524 16527
= 8620 9178
+ 9178 0
= 16454 16530
imp 105 16531
imp 16529 16532
= 8584 8
= 16464 11
imp 281 16535
imp 16534 16536
all 16537
+ 767 20
= 16539 11
imp 281 16540
imp 9333 16541
all 16542
all 16543
spec 351 10183 688
spec 16544 0 16545
spec 16538 10217 16546
spec 16533 10964 16547
mp 10595 16548 10305
mp 11034 16549 11068
subst 16487 16488 16485 16528 16550
refl 16444
law 16552
subst 16486 16444 16485 16551 16553
+ 61 10738
+ 10395 16555
+ 61 10743
+ 10401 16557
= 16558 16494
imp 11278 16559
imp 919 16560
+ 61 10751
+ 9045 16562
= 16563 958
imp 11284 16564
imp 919 16565
all 16566
+ 61 10760
+ 9051 16568
= 16569 372
imp 11291 16570
imp 963 16571
all 16572
all 16573
spec 11162 10738 11163
spec 16574 57 16575
spec 16567 10216 16576
spec 16561 0 16577
mp 919 16578 1027
mp 11276 16579 11321
= 16478 16555
= 16482 0
= 16483 10458
imp 16582 16583
imp 9093 16584
+ 2579 113
= 16586 0
+ 57 16586
= 16588 11
imp 16587 16589
imp 2572 16590
all 16591
spec 2584 16478 2585
spec 16592 10395 16593
spec 16585 16555 16594
mp 10457 16595 10680
+ 11138 10221
+ 11140 10227
= 16598 16557
imp 10814 16599
imp 1032 16600
+ 8766 9403
= 16602 958
imp 10820 16603
imp 1032 16604
all 16605
+ 8775 9410
= 16607 372
imp 10827 16608
imp 1051 16609
all 16610
all 16611
+ 1464 1065
= 16613 372
imp 10422 16614
imp 1051 16615
all 16616
all 16617
all 16618
spec 1081 10394 1094
spec 16619 10220 16620
spec 16612 57 16621
spec 16606 10738 16622
spec 16601 0 16623
mp 1032 16624 1100
mp 10812 16625 10857
= 2982 8698
+ 8698 0
= 16482 16628
imp 281 16629
imp 16627 16630
= 2579 8
= 16586 11
imp 632 16633
imp 16632 16634
all 16635
+ 2543 20
= 16637 11
imp 281 16638
imp 2544 16639
all 16640
all 16641
spec 351 221 688
spec 16642 8 16643
spec 16636 11138 16644
spec 16631 10221 16645
mp 11170 16646 11210
mp 10264 16647 10297
subst 16582 16597 16555 16626 16648
mp 16581 16596 16649
subst 16484 16556 16485 16580 16650
subst 16484 16485 16444 16554 16651
mp 16480 16481 16652
intro 16653
mp 16463 16477 16654
imp 16487 16473
spec 111 16444 688
spec 16656 1 16657
mp 16445 16658 688
mp 16459 16655 16659
mp 10530 10531 16660
intro 16661
mp 16450 16453 16662
mp 664 16449 16663
= 10 1
imp 16665 95
all 16666
imp 16667 95
imp 16668 95
spec 342 1 804
mp 16669 16670 16662
mp 103 16664 16671
intro 16672
gen 16673
gen 16674
spec 16447 564 16675
spec 16443 0 16676
mp 603 16677 688
intro 16678
mp 16424 688 16679
imp 598 5105
imp 16445 10159
all 16682
= 10166 8
imp 16684 95
all 16685
imp 16686 95
imp 16687 95
spec 10182 0 10184
mp 16688 16689 16662
intro 16690
gen 16691
gen 16692
spec 16683 564 16693
spec 16681 0 16694
mp 603 16695 688
mp 16428 688 16696
* 565 57
+ 16698 0
= 16699 1
spec 16431 57 688
* 535 57
+ 16702 0
= 16703 1
imp 598 16704
* 10183 57
+ 16706 0
= 16707 1
imp 16445 16708
all 16709
* 8620 57
+ 16711 8
= 5 16712
imp 16713 95
all 16714
imp 16715 95
+ 16712 0
= 16717 1
imp 16718 95
all 16719
imp 16720 95
* 8584 57
+ 16722 20
+ 16723 0
= 16724 8
imp 16725 95
all 16726
imp 16727 95
= 11 16723
imp 16729 95
all 16730
imp 16731 95
= 16712 0
imp 16732 16733
imp 16728 16734
spec 206 16707 688
spec 16735 1 16736
= 221 16712
imp 16738 95
all 16739
imp 16740 95
imp 16741 95
spec 16451 16707 16452
mp 16742 16743 16662
mp 16721 16737 16744
s 16712
+ 16746 0
= 16747 1
imp 16748 95
all 16749
imp 16750 95
imp 16751 95
s 16723
+ 16753 0
= 16754 8
imp 16755 95
all 16756
imp 16757 95
imp 16758 95
imp 16759 16732
spec 343 16707 688
spec 16760 1 16761
mp 16752 16762 16662
mp 16716 16745 16763
intro 16764
gen 16765
gen 16766
spec 16710 564 16767
spec 16705 0 16768
mp 603 16769 688
mp 16700 16701 16770
intro 16771
mp 16433 16697 16772
intro 16773
intro 16774
mp 16437 16680 16775
intro 16776
mp 16440 16442 16777
intro 16778
imp 16252 16248
imp 16262 16254
all 16781
spec 219 1 688
spec 16782 565 16783
spec 16780 0 16784
mp 16243 16785 688
mp 601 16786 688
mp 603 16779 16787
intro 16788
intro 16789
mp 634 16423 16790
intro 16791
= 8 589
imp 15726 16793
= 161 535
imp 16795 95
all 16796
imp 16797 95
+ 15728 20
= 16799 583
imp 16800 95
all 16801
imp 16802 95
imp 16803 95
imp 16798 16804
imp 16805 95
imp 539 16806
imp 16807 95
imp 16794 16808
imp 16809 95
spec 16002 8 16065
mp 15970 16811 688
imp 15789 11367
all 16813
= 722 1
= 0 8573
imp 16815 16816
all 16817
all 16818
= 8584 1
imp 16820 16816
all 16821
all 16822
all 16823
= 14005 8
imp 16825 95
all 16826
imp 16827 95
= 11 8644
imp 16829 95
all 16830
imp 16831 95
spec 205 8573 16448
s 8644
+ 16834 0
= 16835 8
imp 16836 95
all 16837
imp 16838 95
imp 16839 95
s 5198
+ 16841 0
= 16842 8
imp 16843 95
all 16844
imp 16845 95
imp 16846 95
= 11 5198
imp 16848 95
all 16849
imp 16850 95
imp 16847 16851
spec 343 8573 688
spec 16852 0 16853
+ 767 0
= 16855 1
imp 16856 95
all 16857
imp 16858 95
= 221 767
imp 16860 95
all 16861
imp 16862 95
= 221 769
imp 16864 95
all 16865
imp 16866 95
= 4409 8
imp 16868 95
all 16869
imp 16870 95
imp 16871 225
imp 16867 16872
spec 10544 8584 10546
spec 16873 1 16874
= 11326 8584
spec 16861 2543 688
+ 57 4740
= 16878 0
= 0 767
refl 8584
law 16881
subst 16880 8584 14628 14932 16882
+ 355 10751
+ 907 16884
+ 54 16885
+ 14627 16886
+ 9080 16885
= 16888 9326
+ 908 10760
+ 355 16890
+ 912 16891
= 16892 1584
+ 54 16891
+ 14634 16894
= 16895 14635
imp 16893 16896
imp 1288 16897
+ 920 57
+ 909 16899
+ 908 16900
+ 928 16901
= 16902 8
+ 54 16901
+ 1036 16904
= 16905 1316
imp 16903 16906
imp 1288 16907
all 16908
+ 943 57
+ 925 16910
+ 909 16911
+ 951 16912
= 16913 8
+ 54 16912
+ 1045 16915
= 16916 372
imp 16914 16917
imp 1321 16918
all 16919
all 16920
spec 14663 16885 14664
spec 16921 1 16922
spec 16909 9326 16923
spec 16898 0 16924
mp 1288 16925 1367
+ 9006 16884
= 16927 9184
+ 911 16890
= 16929 1276
+ 54 16890
+ 9017 16931
= 16932 9194
imp 16930 16933
imp 1288 16934
+ 927 16900
= 16936 8
+ 54 16900
+ 1107 16938
= 16939 1316
imp 16937 16940
imp 1288 16941
all 16942
+ 950 16911
= 16944 8
+ 54 16911
+ 1116 16946
= 16947 372
imp 16945 16948
imp 1321 16949
all 16950
all 16951
spec 14696 16884 14697
spec 16952 1 16953
spec 16943 9184 16954
spec 16935 8 16955
mp 1288 16956 1367
= 11283 9183
= 11290 1275
= 11292 9234
imp 16959 16960
imp 1288 16961
+ 926 16899
= 16963 8
+ 54 16899
+ 1153 16965
= 16966 1316
imp 16964 16967
imp 1288 16968
all 16969
+ 949 16910
= 16971 8
+ 54 16910
+ 1162 16973
= 16974 372
imp 16972 16975
imp 1321 16976
all 16977
all 16978
spec 14725 10751 14726
spec 16979 1 16980
spec 16970 9183 16981
spec 16962 20 16982
mp 1288 16983 1367
spec 11306 113 11318
mp 919 16985 1027
mp 9266 16986 9311
mp 16958 16984 16987
mp 16928 16957 16988
mp 16889 16926 16989
= 2543 16886
= 16878 14740
imp 4741 16992
imp 2589 16993
+ 57 1082
= 16995 11
imp 6186 16996
imp 2572 16997
all 16998
spec 2584 2543 2585
spec 16999 14627 17000
spec 16994 16886 17001
+ 14627 14942
+ 9080 14414
= 17004 9080
+ 14634 14946
= 17006 14634
imp 3030 17007
imp 1288 17008
= 3031 8
= 3034 1316
imp 17010 17011
imp 1288 17012
all 17013
= 3041 372
imp 3039 17015
imp 1321 17016
all 17017
all 17018
spec 14663 14414 14664
spec 17019 1 17020
spec 17014 9080 17021
spec 17009 0 17022
mp 1288 17023 1367
+ 9006 8902
= 17025 9006
+ 9017 9529
= 17027 9017
imp 3069 17028
imp 1288 17029
= 3070 8
= 3072 1316
imp 17031 17032
imp 1288 17033
all 17034
= 3078 372
imp 3077 17036
imp 1321 17037
all 17038
all 17039
spec 14696 8902 14697
spec 17040 1 17041
spec 17035 9006 17042
spec 17030 8 17043
mp 1288 17044 1367
= 10645 9051
imp 2488 17046
imp 1288 17047
= 3096 1316
imp 8957 17049
imp 1288 17050
all 17051
= 3100 372
imp 2497 17053
imp 1321 17054
all 17055
all 17056
spec 14725 8901 14726
spec 17057 1 17058
spec 17052 8706 17059
spec 17048 20 17060
mp 1288 17061 1367
spec 2532 113 2555
mp 1288 17063 1367
mp 1032 17064 1100
mp 8944 17062 17065
mp 17026 17045 17066
mp 17005 17024 17067
= 1031 14740
imp 4998 17069
imp 2589 17070
spec 10667 14627 10668
spec 17071 14942 17072
mp 14739 17073 14761
mp 15044 17074 15493
subst 10628 17003 14627 17068 17075
subst 2590 1031 14627 17076 10679
mp 14739 17002 17077
+ 14627 14763
+ 9080 9445
= 17080 16885
+ 912 1930
= 17082 16891
+ 14634 14769
= 17084 16894
imp 17083 17085
imp 1288 17086
+ 928 1943
= 17088 8
+ 1036 2016
= 17090 1316
imp 17089 17091
imp 1288 17092
all 17093
+ 951 1959
= 17095 8
+ 1045 2024
= 17097 372
imp 17096 17098
imp 1321 17099
all 17100
all 17101
spec 14663 9445 14664
spec 17102 1 17103
spec 17094 16885 17104
spec 17087 0 17105
mp 1288 17106 1367
+ 9006 9359
= 17108 16884
+ 911 1929
= 17110 16890
+ 9017 9371
= 17112 16931
imp 17111 17113
imp 1288 17114
+ 927 1942
= 17116 8
+ 1107 2061
= 17118 1316
imp 17117 17119
imp 1288 17120
all 17121
+ 950 1958
= 17123 8
+ 1116 2069
= 17125 372
imp 17124 17126
imp 1321 17127
all 17128
all 17129
spec 14696 9359 14697
spec 17130 1 17131
spec 17122 16884 17132
spec 17115 8 17133
mp 1288 17134 1367
= 10819 10751
= 10826 10760
= 10828 10763
imp 17137 17138
imp 1288 17139
+ 926 1941
= 17141 8
+ 1153 2106
= 17143 1316
imp 17142 17144
imp 1288 17145
all 17146
+ 949 1957
= 17148 8
+ 1162 2114
= 17150 372
imp 17149 17151
imp 1321 17152
all 17153
all 17154
spec 14725 9358 14726
spec 17155 1 17156
spec 17147 10751 17157
spec 17140 20 17158
mp 1288 17159 1367
spec 10842 113 10854
mp 919 17161 1027
mp 1032 17162 1100
mp 17136 17160 17163
mp 17109 17135 17164
mp 17081 17107 17165
= 4740 14740
imp 798 17167
imp 2589 17168
spec 4799 14627 4800
spec 17169 14763 17170
mp 14739 17171 14761
mp 14861 17172 14918
subst 4741 17079 16886 17166 17173
mp 16991 17078 17174
subst 16879 16887 14628 16990 17175
subst 16879 14628 8584 16883 17176
mp 16876 16877 17177
intro 17178
mp 16863 16875 17179
imp 9334 16871
spec 111 8584 688
spec 17181 1 17182
mp 16820 17183 688
mp 16859 17180 17184
mp 10530 10531 17185
intro 17186
mp 16840 16854 17187
mp 16832 16833 17188
= 10 8644
imp 17190 95
all 17191
imp 17192 95
imp 17193 95
spec 342 8573 804
mp 17194 17195 17187
mp 16828 17189 17196
intro 17197
gen 17198
gen 17199
gen 17200
gen 17201
spec 16824 564 17202
spec 16819 540 17203
spec 16814 237 17204
spec 15989 8 17205
mp 15726 17206 688
intro 17207
mp 16794 688 17208
= 699 8558
imp 17210 95
all 17211
imp 17212 95
imp 17213 5105
imp 584 17214
= 5096 8555
= 720 8576
imp 17217 95
all 17218
imp 17219 95
imp 17220 15812
imp 17216 17221
all 17222
= 5156 8573
+ 738 738
= 16835 17225
imp 17226 95
all 17227
imp 17228 95
= 10 738
imp 17230 95
all 17231
imp 17232 95
imp 17229 17233
imp 17224 17234
all 17235
all 17236
= 10172 8573
= 16835 8608
imp 17239 95
all 17240
imp 17241 95
= 10 767
imp 17243 95
all 17244
imp 17245 95
imp 17242 17246
imp 17238 17247
all 17248
all 17249
all 17250
= 16855 8
imp 17252 95
all 17253
imp 17254 95
imp 17255 95
imp 16871 95
= 10 769
imp 17258 95
all 17259
imp 17260 95
imp 17257 17261
spec 233 8584 688
spec 17262 0 17263
+ 8644 8608
+ 17265 8
s 17266
+ 17267 0
= 17268 17266
imp 17269 95
all 17270
imp 17271 95
+ 8573 8593
+ 17273 0
spec 173 17274 688
+ 10086 16834
+ 17276 767
+ 17277 0
= 17278 17266
imp 17279 95
all 17280
imp 17281 95
= 17268 17277
imp 17283 95
all 17284
imp 17285 95
+ 5198 8665
+ 17287 20
s 17288
+ 17289 0
+ 5264 16841
+ 17291 769
= 17290 17292
imp 17293 95
all 17294
imp 17295 95
+ 17292 0
= 17297 8
imp 17298 95
all 17299
imp 17300 95
= 17290 8
imp 17302 95
all 17303
imp 17304 95
imp 17301 17305
imp 17296 17306
+ 832 832
+ 5255 17308
+ 17309 113
s 17310
+ 17311 0
= 17312 20
imp 17313 95
all 17314
imp 17315 95
= 17312 8
imp 17317 95
all 17318
imp 17319 95
imp 109 17320
imp 17316 17321
all 17322
+ 10172 8574
+ 17324 8584
s 17274
spec 126 17326 688
spec 17323 17325 17327
spec 17307 17274 17328
+ 17326 1
= 17330 17325
spec 17284 1 688
+ 17267 1
= 17333 0
+ 61 9666
= 0 17277
= 17277 0
+ 14125 14628
+ 14124 9326
= 17339 9666
+ 904 1584
+ 890 9525
= 17341 17342
+ 14142 14635
+ 61 17342
= 17344 17345
imp 17343 17346
imp 1032 17347
+ 923 1594
= 17349 8
+ 1035 1661
= 17351 958
imp 17350 17352
imp 1032 17353
all 17354
+ 946 1608
= 17356 8
+ 1044 1669
= 17358 372
imp 17357 17359
imp 1051 17360
all 17361
all 17362
spec 14969 9326 14970
spec 17363 57 17364
spec 17355 9666 17365
spec 17348 0 17366
mp 1032 17367 1100
+ 14123 9184
= 17369 8713
+ 903 1276
= 17371 9525
+ 14186 9194
= 17373 9528
imp 17372 17374
imp 1032 17375
+ 922 1290
= 17377 8
+ 1106 1706
= 17379 958
imp 17378 17380
imp 1032 17381
all 17382
+ 945 1305
= 17384 8
+ 1115 1714
= 17386 372
imp 17385 17387
imp 1051 17388
all 17389
all 17390
spec 15000 9184 15001
spec 17391 57 17392
spec 17383 8713 17393
spec 17376 8 17394
mp 1032 17395 1100
+ 10976 9183
= 17397 8712
+ 902 1275
= 17399 9524
+ 14224 9234
= 17401 9575
imp 17400 17402
imp 1032 17403
+ 921 1289
= 17405 8
+ 1152 1463
= 17407 958
imp 17406 17408
imp 1032 17409
all 17410
+ 944 1304
= 17412 8
+ 1161 1471
= 17414 372
imp 17413 17415
imp 1051 17416
all 17417
all 17418
spec 15031 9183 15032
spec 17419 57 17420
spec 17411 8712 17421
spec 17404 20 17422
mp 1032 17423 1100
+ 893 534
= 17425 8691
+ 1196 1506
= 17427 8811
imp 17426 17428
imp 9266 17429
= 17425 8
= 17427 8816
imp 17431 17432
imp 9266 17433
all 17434
= 17427 372
imp 17431 17436
imp 9276 17437
all 17438
all 17439
+ 1196 992
= 17441 372
imp 1214 17442
imp 9276 17443
all 17444
all 17445
all 17446
spec 9296 893 9297
spec 17447 534 17448
spec 17440 534 17449
spec 17435 8691 17450
spec 17430 113 17451
mp 9266 17452 9311
= 17425 0
s 1194
= 17455 185
refl 17455
law 17457
subst 17456 1194 894 1238 17458
addS 893 57
law 17460
subst 17454 17455 8691 17459 17461
mp 17426 17453 17462
mp 17398 17424 17463
mp 17370 17396 17464
mp 17340 17368 17465
= 17324 14125
= 17276 905
= 17277 15047
imp 9334 17469
imp 17468 17470
= 17291 8
= 17292 11
imp 1830 17473
imp 17472 17474
all 17475
s 5255
+ 5254 17477
= 17478 8
+ 17478 20
= 17480 11
imp 281 17481
imp 17479 17482
all 17483
all 17484
spec 351 17324 688
spec 17485 8584 17486
spec 17476 14125 17487
spec 17471 14628 17488
= 17276 0
+ 54 8868
+ 15181 17491
+ 9326 8868
= 17493 14124
+ 1584 11979
= 17495 904
+ 54 11979
+ 15188 17497
= 17498 14142
imp 17496 17499
imp 1032 17500
+ 1594 5599
= 17502 8
+ 54 5599
+ 15195 17504
= 17505 958
imp 17503 17506
imp 1032 17507
all 17508
+ 1608 5608
= 17510 8
+ 7902 5719
= 17512 372
imp 17511 17513
imp 1051 17514
all 17515
all 17516
spec 15216 8868 15217
spec 17517 57 17518
spec 17509 14124 17519
spec 17501 0 17520
mp 1032 17521 1100
+ 9184 8707
= 17523 14123
+ 9194 8727
= 17525 14186
imp 1415 17526
imp 919 17527
= 1416 8
+ 1706 8739
= 17530 958
imp 17529 17531
imp 919 17532
all 17533
+ 1714 5762
= 17535 372
imp 1425 17536
imp 963 17537
all 17538
all 17539
spec 15248 8707 15249
spec 17540 57 17541
spec 17534 14123 17542
spec 17528 8 17543
mp 919 17544 1027
+ 9183 8706
= 17546 10976
+ 9234 8775
= 17548 14224
imp 1460 17549
imp 919 17550
= 1461 8
= 1465 958
imp 17552 17553
imp 919 17554
all 17555
= 1473 372
imp 1470 17557
imp 963 17558
all 17559
all 17560
spec 15279 8706 15280
spec 17561 57 17562
spec 17556 10976 17563
spec 17551 20 17564
mp 919 17565 1027
spec 1510 113 1533
mp 1032 17567 1100
mp 1505 17568 1546
mp 17547 17566 17569
mp 17524 17545 17570
mp 17494 17522 17571
= 8574 17491
= 10172 15181
= 10086 15294
= 16834 0
= 17276 15296
imp 17576 17577
imp 17575 17578
= 5264 8
= 16841 0
= 17291 11
imp 17581 17582
imp 17580 17583
all 17584
= 5254 8
+ 5254 20
= 17587 11
imp 281 17588
imp 17586 17589
all 17590
all 17591
spec 351 10172 688
spec 17592 8574 17593
spec 17585 15181 17594
spec 17579 17491 17595
= 10086 0
= 10086 15413
imp 105 17598
imp 15463 17599
spec 15477 0 15478
spec 9343 14628 17601
spec 17600 14415 17602
mp 14738 17603 14932
mp 14498 17604 14580
subst 17597 15318 15181 15410 17605
mp 17574 17596 17606
+ 57 8573
+ 57 8644
= 17609 0
+ 14627 15182
+ 9080 14128
= 17612 8868
+ 912 12752
= 17614 11979
+ 14634 15189
= 17616 17497
imp 17615 17617
imp 1288 17618
+ 928 7786
= 17620 8
+ 1036 15196
= 17622 1316
imp 17621 17623
imp 1288 17624
all 17625
+ 951 7795
= 17627 8
+ 1045 7903
= 17629 372
imp 17628 17630
imp 1321 17631
all 17632
all 17633
spec 14663 14128 14664
spec 17634 1 17635
spec 17626 8868 17636
spec 17619 0 17637
mp 1288 17638 1367
+ 9017 9791
= 17640 8727
imp 2446 17641
imp 919 17642
+ 1107 9799
= 17644 958
imp 9024 17645
imp 919 17646
all 17647
+ 1116 7945
= 17649 372
imp 2455 17650
imp 963 17651
all 17652
all 17653
spec 15129 9007 15130
spec 17654 57 17655
spec 17648 8707 17656
spec 17643 8 17657
mp 919 17658 1027
= 9053 8775
imp 2488 17660
imp 919 17661
= 2492 958
imp 8957 17663
imp 919 17664
all 17665
= 2499 372
imp 2497 17667
imp 963 17668
all 17669
all 17670
spec 15156 8901 15157
spec 17671 57 17672
spec 17666 8706 17673
spec 17662 20 17674
mp 919 17675 1027
mp 8944 17676 17065
mp 9009 17659 17677
mp 17613 17639 17678
= 17609 14740
imp 9901 17680
imp 2589 17681
+ 57 5198
= 17683 11
imp 15301 17684
imp 2572 17685
all 17686
spec 2584 8573 2585
spec 17687 14627 17688
spec 17682 15182 17689
mp 14739 17690 14761
mp 15292 17691 15541
subst 17610 17611 17491 17679 17692
spec 353 8573 688
subst 17576 17608 17491 17693 17694
mp 17573 17607 17695
subst 17490 17492 14125 17572 17696
mp 17467 17489 17697
mp 14738 17698 14932
subst 17337 17338 17335 17466 17699
refl 17325
law 17701
subst 17336 17325 17335 17700 17702
+ 17335 14942
+ 9666 14414
= 17705 9666
+ 17342 2623
= 17707 17342
+ 17345 14946
= 17709 17345
imp 17708 17710
imp 1032 17711
+ 891 9536
+ 17713 2631
= 17714 8
+ 61 17713
+ 17716 3033
= 17717 958
imp 17715 17718
imp 1032 17719
all 17720
+ 892 9548
+ 17722 2642
= 17723 8
+ 61 17722
+ 17725 3040
= 17726 372
imp 17724 17727
imp 1051 17728
all 17729
all 17730
* 534 540
+ 17732 8691
+ 943 17733
+ 920 17734
+ 17735 113
= 17736 8
+ 61 17735
+ 17738 1065
= 17739 372
imp 17737 17740
imp 1051 17741
all 17742
all 17743
all 17744
spec 1081 9666 1094
spec 17745 14414 17746
spec 17731 57 17747
spec 17721 9666 17748
spec 17712 0 17749
mp 1032 17750 1100
= 9526 9525
= 9530 9528
imp 17752 17753
imp 1032 17754
= 9540 958
imp 9538 17756
imp 1032 17757
all 17758
+ 9548 1605
= 17760 8
+ 9551 2741
= 17762 372
imp 17761 17763
imp 1051 17764
all 17765
all 17766
+ 17734 113
= 17768 8
+ 61 17734
+ 17770 1065
= 17771 372
imp 17769 17772
imp 1051 17773
all 17774
all 17775
all 17776
spec 1081 8713 1094
spec 17777 8902 17778
spec 17767 57 17779
spec 17759 8713 17780
spec 17755 8 17781
mp 1032 17782 1100
= 9573 9524
= 9576 9575
imp 17784 17785
imp 1032 17786
= 9584 958
imp 9582 17788
imp 1032 17789
all 17790
+ 9547 1604
= 17792 8
+ 9592 1757
= 17794 372
imp 17793 17795
imp 1051 17796
all 17797
all 17798
+ 17733 113
= 17800 8
+ 61 17733
+ 17802 1065
= 17803 372
imp 17801 17804
imp 1051 17805
all 17806
all 17807
all 17808
spec 1081 8712 1094
spec 17809 8901 17810
spec 17799 57 17811
spec 17791 8712 17812
spec 17787 20 17813
mp 1032 17814 1100
spec 9611 113 9657
mp 6714 17816 1540
mp 9607 17817 9660
mp 9568 17815 17818
mp 9518 17783 17819
mp 17706 17751 17820
= 17326 17335
+ 889 17342
= 17267 17823
+ 17823 0
= 17333 17825
imp 4998 17826
imp 17824 17827
= 17289 8
+ 17289 1
= 17830 11
imp 4998 17831
imp 17829 17832
all 17833
= 17311 8
+ 17311 20
= 17836 11
imp 281 17837
imp 17835 17838
all 17839
all 17840
spec 351 17326 688
spec 17841 1 17842
spec 17834 17335 17843
spec 17828 14942 17844
= 17267 0
+ 57 17274
+ 57 17266
= 17848 0
+ 889 9698
+ 61 17850
+ 14627 17851
+ 9080 17850
= 17853 9666
+ 890 9706
+ 912 17855
= 17856 17342
+ 61 17855
+ 14634 17858
= 17859 17345
imp 17857 17860
imp 919 17861
+ 891 9715
+ 928 17863
= 17864 8
+ 61 17863
+ 1036 17866
= 17867 958
imp 17865 17868
imp 919 17869
all 17870
+ 920 9806
+ 892 17872
+ 951 17873
= 17874 8
+ 61 17873
+ 1045 17876
= 17877 372
imp 17875 17878
imp 963 17879
all 17880
all 17881
spec 15099 17850 15100
spec 17882 57 17883
spec 17871 9666 17884
spec 17862 0 17885
mp 919 17886 1027
= 9707 9525
= 9710 9528
imp 17888 17889
imp 919 17890
= 9719 958
imp 9717 17892
imp 919 17893
all 17894
+ 950 17872
= 17896 8
+ 61 17872
+ 1116 17898
= 17899 372
imp 17897 17900
imp 963 17901
all 17902
all 17903
spec 15129 9698 15130
spec 17904 57 17905
spec 17895 8713 17906
spec 17891 8 17907
mp 919 17908 1027
= 8773 9524
= 9744 9575
imp 17910 17911
imp 919 17912
= 9750 958
imp 8783 17914
imp 919 17915
all 17916
+ 949 9806
= 17918 8
+ 61 9806
+ 1162 17920
= 17921 372
imp 17919 17922
imp 963 17923
all 17924
all 17925
spec 15156 8709 15157
spec 17926 57 17927
spec 17917 8712 17928
spec 17913 20 17929
mp 919 17930 1027
spec 8814 113 8847
mp 1789 17932 1820
mp 8807 17933 8862
mp 8765 17931 17934
mp 9700 17909 17935
mp 17854 17887 17936
= 17274 17851
= 17266 0
= 17848 14740
imp 17939 17940
imp 2589 17941
= 17288 0
+ 57 17288
= 17944 11
imp 17943 17945
imp 2572 17946
all 17947
spec 2584 17274 2585
spec 17948 14627 17949
spec 17942 17851 17950
mp 14739 17951 14761
+ 54 17850
+ 17953 14415
+ 17850 14414
= 17955 17850
+ 17855 2623
= 17957 17855
+ 54 17855
+ 17959 14420
= 17960 17858
imp 17958 17961
imp 919 17962
+ 17863 2631
= 17964 8
+ 54 17863
+ 17966 2689
= 17967 958
imp 17965 17968
imp 919 17969
all 17970
+ 17873 2642
= 17972 8
+ 54 17873
+ 17974 2697
= 17975 372
imp 17973 17976
imp 963 17977
all 17978
all 17979
+ 17732 894
+ 943 17981
+ 920 17982
+ 17983 113
= 17984 8
+ 54 17983
+ 17986 992
= 17987 372
imp 17985 17988
imp 963 17989
all 17990
all 17991
all 17992
spec 1008 17850 1021
spec 17993 14414 17994
spec 17980 57 17995
spec 17971 17850 17996
spec 17963 0 17997
mp 919 17998 1027
+ 9698 8902
= 18000 9698
+ 9706 1580
= 18002 9706
+ 9709 9529
= 18004 9709
imp 18003 18005
imp 1032 18006
+ 9715 1591
= 18008 8
+ 9718 2734
= 18010 958
imp 18009 18011
imp 1032 18012
all 18013
+ 17872 1605
= 18015 8
+ 17898 2741
= 18017 372
imp 18016 18018
imp 1051 18019
all 18020
all 18021
+ 17982 113
= 18023 8
+ 61 17982
+ 18025 1065
= 18026 372
imp 18024 18027
imp 1051 18028
all 18029
all 18030
all 18031
spec 1081 9698 1094
spec 18032 8902 18033
spec 18022 57 18034
spec 18014 9698 18035
spec 18007 8 18036
mp 1032 18037 1100
= 9832 8723
+ 9743 8951
= 18040 9743
imp 18039 18041
imp 1032 18042
+ 9749 1750
= 18044 958
imp 9840 18045
imp 1032 18046
all 18047
+ 9806 1604
= 18049 8
+ 17920 1757
= 18051 372
imp 18050 18052
imp 1051 18053
all 18054
all 18055
+ 17981 113
= 18057 8
+ 61 17981
+ 18059 1065
= 18060 372
imp 18058 18061
imp 1051 18062
all 18063
all 18064
all 18065
spec 1081 8709 1094
spec 18066 8901 18067
spec 18056 57 18068
spec 18048 8709 18069
spec 18043 20 18070
mp 1032 18071 1100
spec 9866 113 9886
mp 6714 18073 1540
mp 3358 18074 3388
mp 9827 18072 18075
mp 18001 18038 18076
mp 17956 17999 18077
= 17273 17953
+ 907 17855
= 17265 18080
+ 18080 0
= 17266 18082
imp 105 18083
imp 18081 18084
= 17287 8
= 17288 11
imp 281 18087
imp 18086 18088
all 18089
= 17309 8
+ 17309 20
= 18092 11
imp 281 18093
imp 18091 18094
all 18095
all 18096
spec 351 17273 688
spec 18097 0 18098
spec 18090 17953 18099
spec 18085 14415 18100
= 17265 0
+ 54 9893
+ 15182 18103
+ 14128 9893
= 18105 17850
+ 355 8724
+ 12752 18107
= 18108 17855
+ 54 18107
+ 15189 18110
= 18111 17959
imp 18109 18112
imp 1288 18113
+ 908 8736
+ 7786 18115
= 18116 8
+ 54 18115
+ 15196 18118
= 18119 1316
imp 18117 18120
imp 1288 18121
all 18122
+ 909 9807
+ 7795 18124
= 18125 8
+ 54 18124
+ 7903 18127
= 18128 372
imp 18126 18129
imp 1321 18130
all 18131
all 18132
+ 7911 1065
= 18134 372
imp 14166 18135
imp 1321 18136
all 18137
all 18138
all 18139
spec 1360 14128 1361
spec 18140 9893 18141
spec 18133 1 18142
spec 18123 17850 18143
spec 18114 0 18144
mp 1288 18145 1367
+ 9007 8710
= 18147 9698
+ 2340 8724
= 18149 9706
+ 9791 8728
= 18151 9709
imp 18150 18152
imp 1032 18153
+ 2347 8736
= 18155 8
+ 9799 8740
= 18157 958
imp 18156 18158
imp 1032 18159
all 18160
+ 2358 9807
= 18162 8
+ 7945 9810
= 18164 372
imp 18163 18165
imp 1051 18166
all 18167
all 18168
spec 14215 8710 14216
spec 18169 57 18170
spec 18161 9698 18171
spec 18154 8 18172
mp 1032 18173 1100
+ 8901 8709
= 18175 8709
+ 1579 8723
= 18177 8723
+ 9052 8776
= 18179 9743
imp 18178 18180
imp 1032 18181
+ 1590 8735
= 18183 8
+ 2491 8784
= 18185 958
imp 18184 18186
imp 1032 18187
all 18188
+ 1604 9806
= 18190 8
+ 2498 9849
= 18192 372
imp 18191 18193
imp 1051 18194
all 18195
all 18196
spec 14251 8709 14252
spec 18197 57 18198
spec 18189 8709 18199
spec 18182 20 18200
mp 1032 18201 1100
+ 1 894
= 18203 894
+ 1790 8809
= 18205 8809
imp 18204 18206
imp 1789 18207
= 18203 8
= 18205 8816
imp 18209 18210
imp 1789 18211
all 18212
= 18205 372
imp 18209 18214
imp 8821 18215
all 18216
all 18217
+ 1790 8827
= 18219 372
imp 1806 18220
imp 8821 18221
all 18222
all 18223
all 18224
spec 8842 1 8843
spec 18225 894 18226
spec 18218 534 18227
spec 18213 894 18228
spec 18208 113 18229
mp 1789 18230 1820
spec 6 894 688
mp 18204 18231 18232
mp 18176 18202 18233
mp 18148 18174 18234
mp 18106 18146 18235
= 8593 18103
+ 907 12752
= 8644 18238
+ 18238 0
= 17265 18240
imp 8876 18241
imp 18239 18242
= 5198 8
= 8665 0
= 17287 11
imp 18245 18246
imp 18244 18247
all 18248
= 5255 8
+ 5255 20
= 18251 11
imp 281 18252
imp 18250 18253
all 18254
all 18255
spec 351 8573 688
spec 18256 8593 18257
spec 18249 15182 18258
spec 18243 18103 18259
mp 15292 18260 15541
+ 14628 14628
+ 9326 9326
= 18263 9893
+ 1584 1584
= 18265 18107
+ 14635 14635
= 18267 18110
imp 18266 18268
imp 1288 18269
+ 1594 1594
= 18271 8
+ 1661 1661
= 18273 1316
imp 18272 18274
imp 1288 18275
all 18276
+ 1608 1608
= 18278 8
+ 1669 1669
= 18280 372
imp 18279 18281
imp 1321 18282
all 18283
all 18284
spec 15455 9326 15456
spec 18285 1 18286
spec 18277 9893 18287
spec 18270 0 18288
mp 1288 18289 1367
= 9192 8724
= 9195 8728
imp 18291 18292
imp 1288 18293
= 9202 1316
imp 9201 18295
imp 1288 18296
all 18297
+ 1305 1305
= 18299 8
+ 1714 1714
= 18301 372
imp 18300 18302
imp 1321 18303
all 18304
all 18305
spec 15375 9184 15376
spec 18306 1 18307
spec 18298 8710 18308
spec 18294 8 18309
mp 1288 18310 1367
= 9232 8723
= 9235 8776
imp 18312 18313
imp 1288 18314
= 9242 1316
imp 9241 18316
imp 1288 18317
all 18318
+ 1304 1304
= 18320 8
+ 1471 1471
= 18322 372
imp 18321 18323
imp 1321 18324
all 18325
all 18326
spec 15401 9183 15402
spec 18327 1 18328
spec 18319 8709 18329
spec 18315 20 18330
mp 1288 18331 1367
spec 9270 113 9301
mp 9266 18333 9311
mp 9264 18334 9321
mp 9226 18332 18335
mp 9186 18311 18336
mp 18264 18290 18337
= 8608 15413
imp 9334 18339
imp 15463 18340
= 8665 11
imp 1830 18342
imp 9339 18343
all 18344
spec 15477 8584 15478
spec 18345 14628 18346
spec 18341 14628 18347
mp 14738 18348 14932
mp 14738 18349 14932
subst 8876 18262 18103 18338 18350
mp 18237 18261 18351
subst 18102 18104 17953 18236 18352
mp 18079 18101 18353
mp 14498 18354 14580
subst 17939 17954 17851 18078 18355
mp 17938 17952 18356
subst 17849 17852 17335 17937 18357
spec 353 17274 688
subst 17846 17847 17335 18358 18359
mp 17822 17845 18360
mp 15044 18361 15493
subst 17334 17704 17335 17821 18362
subst 17334 17335 17325 17703 18363
mp 17331 17332 18364
intro 18365
mp 17286 17329 18366
+ 17276 0
= 18368 17265
imp 18369 95
all 18370
imp 18371 95
+ 17291 0
= 18373 17287
imp 18374 95
all 18375
imp 18376 95
+ 17287 8
= 17297 18378
imp 18379 95
all 18380
imp 18381 95
imp 16871 18382
imp 18377 18383
+ 17478 0
= 18385 17309
imp 18386 95
all 18387
imp 18388 95
+ 17480 0
+ 17309 8
= 18390 18391
imp 18392 95
all 18393
imp 18394 95
imp 109 18395
imp 18389 18396
all 18397
s 5282
+ 5281 18399
+ 18400 0
= 18401 113
imp 18402 95
all 18403
imp 18404 95
+ 18400 20
+ 18406 0
= 18407 136
imp 18408 95
all 18409
imp 18410 95
imp 109 18411
imp 18405 18412
all 18413
all 18414
spec 145 17324 688
spec 18415 17273 18416
spec 18398 8584 18417
spec 18384 0 18418
+ 10086 0
= 18420 8644
imp 18421 95
all 18422
imp 18423 95
+ 5264 0
= 18425 5198
imp 18426 95
all 18427
imp 18428 95
+ 5198 8
= 18373 18430
imp 18431 95
all 18432
imp 18433 95
imp 16846 18434
imp 18429 18435
+ 5254 0
= 18437 5255
imp 18438 95
all 18439
imp 18440 95
+ 17587 0
+ 5255 8
= 18442 18443
imp 18444 95
all 18445
imp 18446 95
imp 109 18447
imp 18441 18448
all 18449
+ 5281 0
= 18451 113
imp 18452 95
all 18453
imp 18454 95
+ 5281 20
+ 18456 0
= 18457 136
imp 18458 95
all 18459
imp 18460 95
imp 109 18461
imp 18455 18462
all 18463
all 18464
spec 145 10172 688
spec 18465 8573 18466
spec 18450 8574 18467
spec 18436 8593 18468
= 18425 8
imp 18470 95
all 18471
imp 18472 95
imp 17597 18473
spec 111 10172 688
spec 18474 8573 18475
mp 17238 18476 688
mp 18424 18469 18477
mp 17242 18478 688
mp 18372 18419 18479
mp 17255 18480 688
mp 17282 18367 18481
mp 17272 17275 18482
intro 18483
mp 17256 17264 18484
intro 18485
intro 18486
gen 18487
gen 18488
gen 18489
gen 18490
spec 17251 564 18491
spec 17237 540 18492
spec 17223 237 18493
spec 17215 8 18494
mp 590 18495 688
mp 624 18496 688
mp 16798 688 18497
+ 16698 8
= 18499 589
spec 16801 57 688
= 16703 583
imp 584 18502
* 701 57
+ 18504 0
= 18505 8555
imp 17216 18506
all 18507
* 722 57
+ 18509 0
= 18510 8573
imp 17224 18511
all 18512
all 18513
+ 16722 0
= 18515 8573
imp 17238 18516
all 18517
all 18518
all 18519
* 767 57
+ 18521 8
= 14005 18522
imp 18523 95
all 18524
imp 18525 95
+ 18522 0
= 18527 8644
imp 18528 95
all 18529
imp 18530 95
* 769 57
+ 18532 20
+ 18533 0
= 18534 8
imp 18535 95
all 18536
imp 18537 95
= 11 18533
imp 18539 95
all 18540
imp 18541 95
= 18522 0
imp 18542 18543
imp 18538 18544
spec 206 18515 688
spec 18545 8573 18546
= 16835 18522
imp 18548 95
all 18549
imp 18550 95
imp 18551 95
spec 16852 18515 16853
+ 8644 18522
s 18554
+ 18555 0
= 18556 18554
imp 18557 95
all 18558
imp 18559 95
+ 8573 18515
spec 173 18561 688
= 18368 18554
imp 18563 95
all 18564
imp 18565 95
= 18556 17276
imp 18567 95
all 18568
imp 18569 95
+ 5198 18533
s 18571
+ 18572 0
= 18573 17291
imp 18574 95
all 18575
imp 18576 95
= 18373 8
imp 18578 95
all 18579
imp 18580 95
= 18573 8
imp 18582 95
all 18583
imp 18584 95
imp 18581 18585
imp 18577 18586
* 832 57
+ 18588 113
+ 5255 18589
s 18590
+ 18591 0
= 18592 20
imp 18593 95
all 18594
imp 18595 95
= 18592 8
imp 18597 95
all 18598
imp 18599 95
imp 109 18600
imp 18596 18601
all 18602
s 18561
spec 126 18604 688
spec 18603 17324 18605
spec 18587 18561 18606
+ 18604 1
= 18608 17324
spec 18568 1 688
+ 18555 1
= 18611 0
= 0 17276
refl 17324
law 18614
subst 18613 17324 14125 17697 18615
= 18604 14125
= 18555 905
= 18611 15047
imp 4998 18619
imp 18618 18620
= 18572 8
+ 18572 1
= 18623 11
imp 4998 18624
imp 18622 18625
all 18626
= 18591 8
+ 18591 20
= 18629 11
imp 281 18630
imp 18628 18631
all 18632
all 18633
spec 351 18604 688
spec 18634 1 18635
spec 18627 14125 18636
spec 18621 14942 18637
= 18555 0
+ 57 18561
+ 57 18554
= 18641 0
= 18561 15074
= 18554 0
= 18641 14740
imp 18644 18645
imp 2589 18646
= 18571 0
+ 57 18571
= 18649 11
imp 18648 18650
imp 2572 18651
all 18652
spec 2584 18561 2585
spec 18653 14627 18654
spec 18647 15074 18655
mp 14739 18656 14761
+ 15182 15181
+ 14128 9326
= 18659 15073
+ 12752 1584
= 18661 11473
+ 15189 15188
= 18663 15078
imp 18662 18664
imp 919 18665
+ 7786 1594
= 18667 8
+ 15196 15195
= 18669 958
imp 18668 18670
imp 919 18671
all 18672
+ 7795 1608
= 18674 8
+ 7903 7902
= 18676 372
imp 18675 18677
imp 963 18678
all 18679
all 18680
+ 7911 992
= 18682 372
imp 14166 18683
imp 963 18684
all 18685
all 18686
all 18687
spec 1008 14128 1021
spec 18688 9326 18689
spec 18681 57 18690
spec 18673 15073 18691
spec 18666 0 18692
mp 919 18693 1027
+ 9007 9184
= 18695 15072
+ 2340 1276
= 18697 11472
+ 9791 9194
= 18699 15108
imp 18698 18700
imp 1032 18701
+ 2347 1290
= 18703 8
+ 9799 1706
= 18705 958
imp 18704 18706
imp 1032 18707
all 18708
+ 2358 1305
= 18710 8
+ 7945 1714
= 18712 372
imp 18711 18713
imp 1051 18714
all 18715
all 18716
spec 14215 9184 14216
spec 18717 57 18718
spec 18709 15072 18719
spec 18702 8 18720
mp 1032 18721 1100
+ 8901 9183
= 18723 9183
+ 9052 9234
= 18725 15136
imp 1747 18726
imp 1032 18727
= 1748 8
+ 2491 1463
= 18730 958
imp 18729 18731
imp 1032 18732
all 18733
+ 2498 1471
= 18735 372
imp 1756 18736
imp 1051 18737
all 18738
all 18739
spec 14251 9183 14252
spec 18740 57 18741
spec 18734 9183 18742
spec 18728 20 18743
mp 1032 18744 1100
spec 1794 113 1817
mp 919 18746 1027
mp 1789 18747 1820
mp 18724 18745 18748
mp 18696 18722 18749
mp 18660 18694 18750
= 18515 15181
= 18554 18240
imp 18543 18753
imp 18239 18754
= 18533 0
= 18571 11
imp 18756 18757
imp 18244 18758
all 18759
spec 18256 18515 18257
spec 18760 15182 18761
spec 18755 15181 18762
mp 15292 18763 15541
= 16722 14628
= 18521 1585
= 18522 15413
imp 105 18767
imp 18766 18768
= 18532 8
= 18533 11
imp 281 18771
imp 18770 18772
all 18773
= 18588 8
+ 18588 20
= 18776 11
imp 281 18777
imp 18775 18778
all 18779
all 18780
spec 351 16722 688
spec 18781 0 18782
spec 18774 14628 18783
spec 18769 14415 18784
= 18521 0
* 57 8584
* 57 767
= 18788 0
* 57 14628
* 57 9326
= 18791 9326
* 57 1
= 18793 1
* 57 1584
= 18795 1584
* 57 14635
= 18797 14635
imp 18796 18798
imp 18794 18799
* 57 1594
= 18801 8
* 57 1661
= 18803 1316
imp 18802 18804
imp 18794 18805
all 18806
= 18793 20
* 57 1608
= 18809 8
* 57 1669
= 18811 372
imp 18810 18812
imp 18808 18813
all 18814
all 18815
= 891 8
* 57 1065
= 18818 372
imp 18817 18819
imp 18808 18820
all 18821
all 18822
all 18823
= 892 20
* 57 396
= 18826 372
imp 18817 18827
imp 18825 18828
all 18829
all 18830
all 18831
all 18832
spec 405 57 688
spec 18833 1 18834
spec 18824 9326 18835
spec 18816 1 18836
spec 18807 9326 18837
spec 18800 0 18838
spec 52 57 688
mp 18794 18839 18840
* 57 9184
= 18842 9184
* 57 1276
= 18844 1276
* 57 9194
= 18846 9194
imp 18845 18847
imp 18794 18848
* 57 1290
= 18850 8
* 57 1706
= 18852 1316
imp 18851 18853
imp 18794 18854
all 18855
* 57 1305
= 18857 8
* 57 1714
= 18859 372
imp 18858 18860
imp 18808 18861
all 18862
all 18863
spec 18824 9184 18835
spec 18864 1 18865
spec 18856 9184 18866
spec 18849 8 18867
mp 18794 18868 18840
* 57 9183
= 18870 9183
* 57 1275
= 18872 1275
* 57 9234
= 18874 9234
imp 18873 18875
imp 18794 18876
* 57 1289
= 18878 8
* 57 1463
= 18880 1316
imp 18879 18881
imp 18794 18882
all 18883
* 57 1304
= 18885 8
* 57 1471
= 18887 372
imp 18886 18888
imp 18808 18889
all 18890
all 18891
spec 18824 9183 18835
spec 18892 1 18893
spec 18884 9183 18894
spec 18877 20 18895
mp 18794 18896 18840
* 57 534
= 18898 534
* 57 57
= 18900 57
* 57 1506
= 18902 1506
imp 18899 18903
imp 18901 18904
= 18898 8
= 18902 958
imp 18906 18907
imp 18901 18908
all 18909
= 18900 20
= 18902 372
imp 18906 18912
imp 18911 18913
all 18914
all 18915
* 57 992
= 18917 372
imp 18817 18918
imp 18911 18919
all 18920
all 18921
all 18922
spec 18833 57 18834
spec 18923 534 18924
spec 18916 57 18925
spec 18910 534 18926
spec 18905 113 18927
spec 59 57 688
mp 18901 18928 18929
spec 62 534 688
mp 18899 18930 18931
mp 18871 18897 18932
mp 18843 18869 18933
mp 18792 18841 18934
= 18788 61
imp 9334 18936
imp 2610 18937
* 57 769
= 18939 65
imp 1830 18940
imp 2572 18941
all 18942
= 890 65
imp 281 18944
imp 2572 18945
all 18946
all 18947
spec 389 57 688
spec 18948 8584 18949
spec 18943 57 18950
spec 18938 14628 18951
mp 2610 18952 2616
mp 14738 18953 14932
subst 18789 18790 14628 18935 18954
* 767 0
* 0 767
= 18956 18957
spec 72 8584 688
spec 18958 57 18959
subst 18786 18787 14628 18955 18960
mp 18765 18785 18961
mp 14498 18962 14580
subst 18543 15318 15181 15410 18963
mp 18752 18764 18964
subst 18644 18658 15074 18751 18965
mp 18643 18657 18966
subst 18642 15075 14125 15165 18967
spec 353 18561 688
subst 18639 18640 14125 18968 18969
mp 18617 18638 18970
mp 15044 18971 15493
subst 18612 14943 14125 15043 18972
subst 18612 14125 17324 18616 18973
mp 18609 18610 18974
intro 18975
mp 18570 18607 18976
spec 18436 18515 18468
mp 18424 18978 18477
mp 18551 18979 688
mp 18566 18977 18980
mp 18560 18562 18981
intro 18982
mp 18552 18553 18983
mp 18531 18547 18984
s 18522
+ 18986 0
= 18987 8644
imp 18988 95
all 18989
imp 18990 95
imp 18991 95
s 18533
+ 18993 0
= 18994 8
imp 18995 95
all 18996
imp 18997 95
imp 18998 95
imp 18999 18542
spec 343 18515 688
spec 19000 8573 19001
+ 10086 8644
s 19003
+ 19004 0
= 19005 19003
imp 19006 95
all 19007
imp 19008 95
+ 10172 8573
spec 173 19010 688
+ 8644 18986
+ 19012 0
= 19013 19003
imp 19014 95
all 19015
imp 19016 95
= 19005 19012
imp 19018 95
all 19019
imp 19020 95
s 5265
+ 19022 0
+ 5198 18993
= 19023 19024
imp 19025 95
all 19026
imp 19027 95
+ 19024 0
= 19029 8
imp 19030 95
all 19031
imp 19032 95
= 19023 8
imp 19034 95
all 19035
imp 19036 95
imp 19033 19037
imp 19028 19038
s 5256
+ 19040 0
= 19041 20
imp 19042 95
all 19043
imp 19044 95
= 19041 8
imp 19046 95
all 19047
imp 19048 95
imp 109 19049
imp 19045 19050
all 19051
s 18515
+ 8573 19053
s 19010
spec 126 19055 688
spec 19052 19054 19056
spec 19039 19010 19057
+ 19055 1
= 19059 19054
spec 19019 1 688
+ 19004 1
= 19062 0
= 0 19012
= 19012 0
+ 61 14131
+ 15182 19066
+ 61 14136
+ 15189 19068
= 19069 14142
imp 14138 19070
imp 919 19071
+ 61 14146
+ 15196 19073
= 19074 958
imp 14148 19075
imp 919 19076
all 19077
+ 61 14155
+ 7903 19079
= 19080 372
imp 14157 19081
imp 963 19082
all 19083
all 19084
spec 18688 14131 18689
spec 19085 57 19086
spec 19078 14124 19087
spec 19072 0 19088
mp 919 19089 1027
mp 14135 19090 14262
= 19053 19066
= 18986 0
= 19012 18240
imp 19093 19094
imp 18239 19095
= 18993 0
= 19024 11
imp 19097 19098
imp 18244 19099
all 19100
spec 18256 19053 18257
spec 19101 15182 19102
spec 19096 19066 19103
mp 15292 19104 15541
+ 57 18515
+ 57 18522
= 19107 0
+ 14627 15181
+ 14634 15188
= 19110 19068
imp 14633 19111
imp 919 19112
+ 1036 15195
= 19114 958
imp 14641 19115
imp 919 19116
all 19117
+ 1045 7902
= 19119 372
imp 14648 19120
imp 963 19121
all 19122
all 19123
spec 15099 9326 15100
spec 19124 57 19125
spec 19118 14131 19126
spec 19113 0 19127
mp 919 19128 1027
mp 14631 19129 14736
= 19107 14740
imp 18543 19131
imp 2589 19132
+ 57 18533
= 19134 11
imp 18756 19135
imp 2572 19136
all 19137
spec 2584 18515 2585
spec 19138 14627 19139
spec 19133 15181 19140
mp 14739 19141 14761
mp 18752 19142 18964
subst 19108 19109 19066 19130 19143
spec 353 18515 688
subst 19093 19106 19066 19144 19145
mp 19092 19105 19146
subst 19065 19067 14125 19091 19147
refl 19054
law 19149
subst 19064 19054 14125 19148 19150
= 19055 14125
= 19004 905
= 19062 15047
imp 4998 19154
imp 19153 19155
= 19022 8
+ 19022 1
= 19158 11
imp 4998 19159
imp 19157 19160
all 19161
= 19040 8
+ 19040 20
= 19164 11
imp 281 19165
imp 19163 19166
all 19167
all 19168
spec 351 19055 688
spec 19169 1 19170
spec 19162 14125 19171
spec 19156 14942 19172
= 19004 0
+ 57 19010
+ 57 19003
= 19176 0
= 19010 15074
= 19003 0
= 19176 14740
imp 19179 19180
imp 2589 19181
= 5265 0
+ 57 5265
= 19184 11
imp 19183 19185
imp 2572 19186
all 19187
spec 2584 19010 2585
spec 19188 14627 19189
spec 19182 15074 19190
mp 14739 19191 14761
= 19003 15296
imp 9901 19193
imp 17575 19194
= 5265 11
imp 15301 19196
imp 17580 19197
all 19198
spec 17592 8573 17593
spec 19199 15181 19200
spec 19195 15182 19201
mp 17574 19202 17606
mp 15292 19203 15541
subst 19179 15183 15074 15291 19204
mp 19178 19192 19205
subst 19177 15075 14125 15165 19206
spec 353 19010 688
subst 19174 19175 14125 19207 19208
mp 19152 19173 19209
mp 15044 19210 15493
subst 19063 14943 14125 15043 19211
subst 19063 14125 19054 19151 19212
mp 19060 19061 19213
intro 19214
mp 19021 19058 19215
= 14005 10086
imp 19217 95
all 19218
imp 19219 95
+ 5198 0
= 19221 5264
imp 19222 95
all 19223
imp 19224 95
+ 5264 8
= 19029 19226
imp 19227 95
all 19228
imp 19229 95
imp 18998 19230
imp 19225 19231
+ 5255 0
= 19233 5254
imp 19234 95
all 19235
imp 19236 95
+ 18251 0
+ 5254 8
= 19238 19239
imp 19240 95
all 19241
imp 19242 95
imp 109 19243
imp 19237 19244
all 19245
+ 5282 0
= 19247 113
imp 19248 95
all 19249
imp 19250 95
+ 5282 20
+ 19252 0
= 19253 136
imp 19254 95
all 19255
imp 19256 95
imp 109 19257
imp 19251 19258
all 19259
all 19260
spec 145 8573 688
spec 19261 10172 19262
spec 19246 19053 19263
spec 19232 8573 19264
= 8573 10172
= 19221 8
imp 19267 95
all 19268
imp 19269 95
imp 9901 19270
spec 111 8573 688
spec 19271 10172 19272
= 0 10086
refl 10172
law 19275
subst 19274 10172 8573 688 19276
mp 19266 19273 19277
mp 19220 19265 19278
mp 18991 19279 688
mp 19017 19216 19280
mp 19009 19011 19281
intro 19282
mp 18992 19002 19283
mp 18526 18985 19284
intro 19285
gen 19286
gen 19287
gen 19288
gen 19289
spec 18520 564 19290
spec 18514 540 19291
spec 18508 237 19292
spec 18503 8 19293
mp 590 19294 688
mp 18500 18501 19295
intro 19296
mp 16803 18498 19297
intro 19298
intro 19299
mp 16807 17209 19300
intro 19301
mp 16810 16812 19302
intro 19303
imp 16281 16277
imp 16300 16291
all 19306
spec 219 589 688
spec 19307 565 19308
spec 19305 8 19309
mp 16273 19310 688
mp 587 19311 688
mp 590 19304 19312
intro 19313
intro 19314
mp 627 16792 19315
intro 19316
imp 15726 12471
= 259 535
imp 19319 95
all 19320
imp 19321 95
+ 15728 113
= 19323 57
imp 19324 95
all 19325
imp 19326 95
imp 19327 95
imp 19322 19328
imp 19329 95
imp 539 19330
imp 19331 95
imp 19318 19332
imp 19333 95
spec 16155 20 16214
mp 16122 19335 688
imp 575 16140
= 16444 57
imp 19338 16140
all 19339
spec 205 57 16448
imp 10198 95
imp 19342 10889
spec 343 57 688
spec 19343 0 19344
= 16455 57
imp 19346 95
all 19347
imp 19348 95
= 610 16454
imp 19350 95
all 19351
imp 19352 95
= 610 16464
imp 19354 95
all 19355
imp 19356 95
imp 16473 10198
imp 19357 19358
spec 10207 16444 10208
spec 19359 57 19360
+ 534 16
= 19362 16444
spec 19351 16 688
+ 534 8573
= 19365 0
+ 61 10220
+ 10223 19367
+ 61 9349
+ 10228 19369
= 19370 16494
imp 10313 19371
imp 919 19372
+ 61 9358
+ 9404 19374
= 19375 958
imp 10319 19376
imp 919 19377
all 19378
+ 61 1928
+ 9411 19380
= 19381 372
imp 10326 19382
imp 963 19383
all 19384
all 19385
+ 2107 992
= 19387 372
imp 10334 19388
imp 963 19389
all 19390
all 19391
all 19392
spec 1008 10222 1021
spec 19393 10220 19394
spec 19386 57 19395
spec 19379 10216 19396
spec 19373 0 19397
mp 919 19398 1027
mp 10311 19399 10374
= 16 19367
= 19365 10376
imp 9895 19402
imp 9495 19403
+ 534 8644
= 19405 11
imp 9901 19406
imp 10380 19407
all 19408
spec 10389 16 10390
spec 19409 10223 19410
spec 19404 19367 19411
mp 10263 19412 10478
+ 10964 10221
+ 10629 10220
= 19415 10220
+ 8895 9349
= 19417 9349
+ 10970 10227
= 19419 19369
imp 19418 19420
imp 1032 19421
+ 8901 9358
= 19423 8
+ 9046 9403
= 19425 958
imp 19424 19426
imp 1032 19427
all 19428
+ 1579 1928
= 19430 8
+ 9052 9410
= 19432 372
imp 19431 19433
imp 1051 19434
all 19435
all 19436
spec 11002 10220 11003
spec 19437 57 19438
spec 19429 10220 19439
spec 19422 0 19440
mp 1032 19441 1100
+ 1790 2147
= 19443 2147
imp 1288 19444
imp 919 19445
= 19443 958
imp 2810 19447
imp 919 19448
all 19449
= 19443 372
imp 2810 19451
imp 963 19452
all 19453
all 19454
spec 1813 1 1814
spec 19455 57 19456
spec 19450 1 19457
spec 19446 8 19458
mp 919 19459 1027
mp 1288 19460 1367
mp 19416 19442 19461
= 8573 11036
imp 281 19463
imp 11035 19464
spec 10003 10964 10004
spec 19465 10221 19466
mp 11034 19467 11068
mp 10264 19468 10297
subst 9895 19414 19367 19462 19469
mp 19401 19413 19470
subst 19366 19368 16485 19400 19471
subst 19366 16485 16444 16554 19472
mp 19363 19364 19473
intro 19474
mp 19353 19361 19475
spec 16656 57 16657
mp 19338 19477 688
mp 19349 19476 19478
mp 10189 10190 19479
intro 19480
mp 19342 19345 19481
mp 10889 19341 19482
= 10 57
imp 19484 95
all 19485
imp 19486 95
imp 19487 95
spec 342 57 804
mp 19488 19489 19481
mp 225 19483 19490
intro 19491
gen 19492
gen 19493
spec 19340 564 19494
spec 19337 20 19495
mp 580 19496 688
intro 19497
mp 19318 688 19498
imp 575 5105
imp 19338 10159
all 19501
mp 16688 16689 19481
intro 19503
gen 19504
gen 19505
spec 19502 564 19506
spec 19500 20 19507
mp 580 19508 688
mp 19322 688 19509
+ 16698 20
= 19511 57
spec 19325 57 688
= 16703 57
imp 575 19514
= 16707 57
imp 19338 19516
all 19517
= 16717 57
imp 19519 95
all 19520
imp 19521 95
spec 16735 57 16736
= 610 16712
imp 19524 95
all 19525
imp 19526 95
imp 19527 95
spec 19343 16707 19344
mp 19528 19529 19481
mp 19522 19523 19530
= 16747 57
imp 19532 95
all 19533
imp 19534 95
imp 19535 95
spec 16760 57 16761
mp 19536 19537 19481
mp 16741 19531 19538
intro 19539
gen 19540
gen 19541
spec 19518 564 19542
spec 19515 20 19543
mp 580 19544 688
mp 19512 19513 19545
intro 19546
mp 19327 19510 19547
intro 19548
intro 19549
mp 19331 19499 19550
intro 19551
mp 19334 19336 19552
intro 19553
imp 16324 16320
imp 16330 16326
all 19556
spec 219 57 688
spec 19557 565 19558
spec 19555 20 19559
mp 16315 19560 688
mp 578 19561 688
mp 580 19554 19562
intro 19563
intro 19564
mp 618 19317 19565
intro 19566
mp 609 688 688
intro 19568
intro 19569
mp 16242 688 19570
intro 19571
dne 19572
mp 609 19567 19573
intro 19574
mp 604 688 688
intro 19576
intro 19577
mp 16242 688 19578
intro 19579
dne 19580
mp 604 19575 19581
intro 19582
mp 597 688 688
intro 19584
intro 19585
mp 16272 688 19586
intro 19587
dne 19588
mp 597 19583 19589
intro 19590
mp 591 688 688
intro 19592
intro 19593
mp 16272 688 19594
intro 19595
dne 19596
mp 591 19591 19597
intro 19598
mp 582 688 688
intro 19600
intro 19601
mp 16314 688 19602
intro 19603
dne 19604
mp 582 19599 19605
intro 19606
mp 581 688 688
intro 19608
intro 19609
mp 16314 688 19610
intro 19611
dne 19612
mp 581 19607 19613
intro 19614
mp 574 688 688
intro 19616
intro 19617
mp 16370 688 19618
intro 19619
dne 19620
mp 574 19615 19621
intro 19622
mp 567 688 688
intro 19624
intro 19625
mp 16370 688 19626
intro 19627
dne 19628
mp 567 19623 19629
intro 19630
mp 15750 688 688
intro 19632
intro 19633
mp 15752 688 19634
intro 19635
dne 19636
mp 539 19637 688
mp 557 688 688
intro 19639
intro 19640
mp 15748 19638 19641
intro 19642
dne 19643
intro 19644
mp 558 19631 19645
intro 19646
mp 15967 688 688
intro 19648
intro 19649
mp 15969 688 19650
intro 19651
dne 19652
mp 539 19653 688
mp 552 688 688
intro 19655
intro 19656
mp 15965 19654 19657
intro 19658
dne 19659
intro 19660
mp 553 19647 19661
intro 19662
mp 16119 688 688
intro 19664
intro 19665
mp 16121 688 19666
intro 19667
dne 19668
mp 539 19669 688
mp 546 688 688
intro 19671
intro 19672
mp 16117 19670 19673
intro 19674
dne 19675
intro 19676
mp 547 19663 19677
intro 19678
intro 19679
intro 19680
intro 19681
intro 19682
intro 19683
intro 19684
intro 19685
gen 19686
gen 19687
gen 19688
gen 19689
gen 19690
gen 19691
gen 19692
gen 19693
gen 19694
intro 19695
imp 444 5018
+ 76 1
= 19698 1
imp 19699 95
all 19700
imp 19701 95
imp 19702 95
imp 471 19703
imp 19704 95
imp 471 19705
imp 19706 95
imp 19697 19707
imp 19708 95
imp 677 444
= 221 128
imp 19711 95
all 19712
imp 19713 95
= 161 128
imp 19715 95
all 19716
imp 19717 95
+ 395 20
= 19719 1
imp 19720 95
all 19721
imp 19722 95
imp 19723 95
imp 19718 19724
imp 19725 95
imp 19714 19726
imp 19727 95
imp 19710 19728
imp 19729 95
imp 677 183
+ 395 8
= 19732 1
imp 19733 95
all 19734
imp 19735 95
imp 19736 95
imp 449 19737
imp 19738 95
imp 19714 19739
imp 19740 95
imp 19731 19741
imp 19742 95
imp 19743 105
imp 19730 19744
all 19745
spec 15854 8 15855
spec 19746 0 19747
spec 15852 1 19748
mp 529 19749 688
mp 19697 688 15860
mp 471 688 688
* 8 1
+ 19753 1
= 19754 1
spec 19700 1 688
* 20 1
+ 19757 1
= 19758 0
= 19758 2
mul0 8
law 19761
refl 19754
law 19763
subst 19760 19753 1 19762 19764
subst 19759 1287 1 1871 19765
mp 19755 19756 19766
intro 19767
mp 19702 19752 19768
intro 19769
intro 19770
mp 19706 19751 19771
intro 19772
mp 19709 19750 19773
intro 19774
gen 19775
gen 19776
mp 532 19696 19777
intro 19778
imp 118 95
= 16 20
spec 508 8 688
mp 212 688 688
intro 19783
intro 19784
mp 215 688 19785
intro 19786
dne 19787
imp 789 95
imp 19789 785
spec 198 20 688
spec 19790 8 19791
mp 19780 19792 688
mp 211 19788 19793
spec 18 0 688
spec 17 8 19795
subst 9895 11 20 19794 19796
mp 19781 19782 19797
intro 19798
mp 510 688 19799
intro 19800
mp 213 688 688
intro 19802
intro 19803
mp 215 688 19804
intro 19805
dne 19806
mp 118 19807 688
subst 12431 0 1 19808 12433
spec 103 20 688
subst 785 1 0 19809 19810
mp 510 688 19811
intro 19812
mp 19780 19801 19813
intro 19814
dne 19815
intro 19816
gen 19817
gen 19818
gen 19819
mp 518 19779 19820
intro 19821
+ 149 0
= 19823 128
imp 19824 95
imp 449 19825
imp 19826 95
imp 19827 95
all 19828
imp 19829 95
imp 299 19830
imp 19831 95
imp 15839 19832
imp 19833 95
imp 19834 95
all 19835
= 430 237
imp 19837 95
imp 322 19838
imp 19839 95
imp 19840 95
all 19841
imp 19842 95
imp 471 19843
imp 19844 95
imp 467 19845
imp 19846 95
imp 19847 95
all 19848
imp 19849 95
spec 479 20 688
spec 19850 8 19851
= 28 128
imp 19853 95
all 19854
imp 19855 95
+ 8 76
= 19857 113
spec 19854 76 688
+ 20 149
= 19860 0
= 148 237
imp 19862 95
imp 273 19863
imp 19864 95
imp 19865 95
all 19866
imp 19867 95
imp 19714 19868
imp 19869 95
imp 19710 19870
imp 19871 95
= 0 128
imp 677 19873
= 19732 237
imp 19875 95
all 19876
imp 19877 95
imp 19878 95
imp 449 19879
imp 19880 95
imp 19714 19881
imp 19882 95
imp 19874 19883
imp 19884 95
imp 19885 19824
imp 19872 19886
imp 15755 444
= 221 237
imp 19889 95
all 19890
imp 19891 95
= 10 362
imp 19893 95
all 19894
imp 19895 95
* 237 20
+ 19897 0
= 19898 362
imp 19899 95
imp 19896 19900
imp 19901 95
imp 19902 95
all 19903
imp 19904 95
imp 19892 19905
imp 19906 95
imp 19888 19907
imp 19908 95
= 0 237
imp 15755 19910
+ 369 8
= 19912 362
imp 19913 95
all 19914
imp 19915 95
imp 19916 95
imp 273 19917
imp 19918 95
imp 19892 19919
imp 19920 95
imp 19911 19921
imp 19922 95
imp 19923 276
imp 19909 19924
all 19925
= 450 540
imp 19927 95
imp 449 19928
imp 19929 95
imp 19930 95
all 19931
imp 19932 95
imp 299 19933
imp 19934 95
imp 445 19935
imp 19936 95
= 0 362
imp 293 19938
= 323 540
imp 19940 95
all 19941
imp 19942 95
imp 19943 95
imp 322 19944
imp 19945 95
imp 299 19946
imp 19947 95
imp 19939 19948
imp 19949 95
= 430 362
imp 19950 19951
imp 19937 19952
all 19953
all 19954
spec 492 113 688
spec 19955 20 19956
spec 19926 0 19957
spec 19887 8 19958
mp 19834 19959 688
mp 316 19960 688
* 0 20
+ 19962 8
+ 149 20
= 0 19964
= 19964 45
* 0 113
= 304 19967
spec 72 20 688
spec 19968 0 19969
refl 372
law 19971
subst 19966 76 19962 19970 19972
subst 19965 372 19963 19973 19972
+ 8 19962
= 28 45
spec 18 8 688
spec 19976 19962 19977
= 19860 28
refl 19857
law 19980
subst 19979 76 19962 19970 19981
subst 19861 19975 19963 19978 19982
subst 19861 19963 372 19974 19983
subst 19861 372 113 19961 19984
mp 19858 19859 19985
intro 19986
mp 19856 688 19987
intro 19988
gen 19989
mp 19836 19852 19990
intro 19991
dne 19992
intro 19993
gen 19994
gen 19995
gen 19996
mp 514 19822 19997
intro 19998
imp 293 95
imp 677 293
+ 264 0
= 20002 237
imp 20003 95
imp 273 20004
imp 20005 95
imp 20006 95
all 20007
imp 20008 95
imp 19714 20009
imp 20010 95
imp 20001 20011
imp 20012 95
imp 19885 454
imp 20013 20014
imp 19714 20015
imp 19923 279
imp 19909 20017
imp 19892 20018
all 20019
imp 19951 95
imp 322 20021
imp 20022 95
imp 19950 20023
imp 19937 20024
imp 299 20025
all 20026
all 20027
spec 486 113 688
spec 20028 20 20029
spec 20020 8 20030
spec 20016 0 20031
= 1 20
imp 20033 95
= 5 113
imp 20035 95
all 20036
imp 20037 95
imp 4998 95
imp 20039 225
imp 103 20040
spec 202 1 688
spec 20041 20 20042
mp 20038 20043 19810
subst 183 1 20 688 5024
mp 293 688 20045
intro 20046
mp 20034 20044 20047
mp 299 20032 20048
mp 461 20049 688
mp 334 20050 688
mp 431 688 688
intro 20052
intro 20053
mp 433 20051 20054
intro 20055
dne 20056
mp 431 688 20057
intro 20058
+ 383 8
= 20060 0
mp 318 688 688
intro 20062
intro 20063
mp 333 688 20064
intro 20065
dne 20066
mp 293 20067 688
spec 6 0 688
= 20060 16
= 383 0
= 383 19962
refl 75
law 20073
subst 20072 20 1 688 20074
subst 20071 907 1 1909 20075
refl 430
law 20077
subst 20070 75 1 20076 20078
subst 20061 5 0 20069 20079
subst 20061 0 113 20068 20080
mp 431 688 20081
intro 20082
mp 20000 20059 20083
intro 20084
dne 20085
intro 20086
intro 20087
gen 20088
gen 20089
gen 20090
gen 20091
mp 493 19999 20092
intro 20093
mp 458 688 688
intro 20095
intro 20096
mp 460 688 20097
intro 20098
dne 20099
mp 299 20100 688
= 20060 128
imp 20102 95
imp 19718 20103
imp 20104 95
= 19719 237
imp 20106 95
all 20107
imp 20108 95
imp 20109 95
imp 19718 20110
imp 20111 95
imp 263 20107
imp 20113 95
+ 391 0
= 20115 362
imp 20116 95
imp 19896 20117
imp 20118 95
= 8 20
imp 20120 95
imp 632 20121
+ 264 8
= 20123 237
imp 20124 95
imp 5244 20125
imp 20126 95
= 259 362
imp 20128 95
all 20129
imp 20130 95
+ 391 20
= 20132 362
imp 20133 95
imp 20131 20134
imp 20135 95
* 237 8
+ 20137 0
= 20138 362
imp 20139 95
imp 19896 20140
imp 20141 95
imp 625 282
imp 20143 95
imp 20142 20144
imp 20136 20145
= 236 540
imp 20147 95
all 20148
imp 20149 95
* 362 237
+ 20151 113
= 20152 540
imp 20153 95
imp 20150 20154
imp 20155 95
= 10 540
imp 20157 95
all 20158
imp 20159 95
* 362 8
+ 20161 0
= 20162 540
imp 20163 95
imp 20160 20164
imp 20165 95
imp 632 95
imp 1840 20167
imp 20168 95
imp 20166 20169
imp 20156 20170
all 20171
= 259 564
imp 20173 95
all 20174
imp 20175 95
* 540 362
+ 20177 20
= 20178 564
imp 20179 95
imp 20176 20180
imp 20181 95
= 10 564
imp 20183 95
all 20184
imp 20185 95
* 540 8
+ 20187 0
= 20188 564
imp 20189 95
imp 20186 20190
imp 20191 95
imp 2189 282
imp 20193 95
imp 20192 20194
imp 20182 20195
all 20196
all 20197
= 259 533
imp 20199 95
all 20200
imp 20201 95
* 564 113
+ 20203 20
= 20204 533
imp 20205 95
imp 20202 20206
imp 20207 95
= 10 533
imp 20209 95
all 20210
imp 20211 95
* 564 8
+ 20213 0
= 20214 533
imp 20215 95
imp 20212 20216
imp 20217 95
imp 20218 284
imp 20208 20219
all 20220
all 20221
all 20222
= 265 700
imp 20224 95
imp 263 20225
imp 20226 95
= 275 700
imp 20228 95
imp 273 20229
imp 20230 95
imp 20231 284
imp 20227 20232
all 20233
all 20234
all 20235
all 20236
spec 291 237 688
spec 20237 128 20238
spec 20223 113 20239
spec 20198 8 20240
spec 20172 0 20241
spec 20146 20 20242
mp 20127 20243 688
mp 20114 20244 688
mp 20120 688 688
intro 20246
intro 20247
mp 20122 20245 20248
intro 20249
dne 20250
subst 20119 8 20 20251 688
intro 20252
mp 263 688 688
mp 20106 20254 688
intro 20255
mp 20114 20253 20256
mp 269 688 20257
intro 20258
gen 20259
mp 20108 688 20260
intro 20261
dne 20262
intro 20263
mp 20109 688 688
intro 20265
intro 20266
mp 20111 688 20267
intro 20268
dne 20269
mp 20109 20264 20270
intro 20271
mp 19718 688 688
intro 20273
intro 20274
mp 20111 688 20275
intro 20276
dne 20277
mp 19718 20272 20278
intro 20279
= 8 128
imp 677 20281
imp 19714 20112
imp 20283 95
imp 20282 20284
mp 20283 688 688
intro 20286
intro 20287
mp 20285 688 20288
intro 20289
dne 20290
mp 19714 20291 688
mp 20112 20280 20292
intro 20293
mp 451 688 688
intro 20295
intro 20296
mp 453 688 20297
intro 20298
dne 20299
mp 451 20294 20300
intro 20301
mp 449 688 688
intro 20303
intro 20304
mp 453 688 20305
intro 20306
dne 20307
mp 449 20302 20308
intro 20309
mp 454 20310 688
mp 20105 688 20311
intro 20312
gen 20313
mp 456 20101 20314
intro 20315
dne 20316
intro 20317
intro 20318
intro 20319
gen 20320
gen 20321
gen 20322
gen 20323
mp 487 20094 20324
intro 20325
= 430 128
imp 20327 95
imp 322 20328
imp 20329 95
imp 20330 95
all 20331
imp 20332 95
imp 20333 95
all 20334
imp 20335 95
imp 225 20336
spec 442 8 688
spec 20337 0 20338
spec 20041 0 20042
spec 103 0 688
mp 103 20340 20341
subst 183 1 0 688 5024
mp 183 688 20343
intro 20344
mp 20039 20342 20345
mp 225 20339 20346
imp 19836 95
imp 279 95
all 20349
imp 20350 95
imp 19714 20351
imp 20352 95
imp 19731 20353
imp 20354 95
imp 20355 95
all 20356
imp 20357 95
spec 20356 8 688
imp 454 20013
imp 279 19909
all 20361
imp 20023 19937
all 20363
all 20364
spec 465 113 688
spec 20365 20 20366
spec 20362 8 20367
spec 20360 0 20368
mp 434 20369 688
mp 461 20359 20370
intro 20371
mp 20358 688 20372
intro 20373
gen 20374
mp 436 688 20375
intro 20376
dne 20377
mp 20348 688 20378
intro 20379
gen 20380
mp 439 20347 20381
intro 20382
dne 20383
mp 478 688 20384
intro 20385
imp 183 5018
+ 19753 0
= 20388 20
imp 20389 95
imp 231 20390
imp 20391 95
imp 20392 95
all 20393
imp 20394 95
imp 225 20395
imp 20396 95
imp 20387 20397
imp 20398 95
spec 476 1 688
mp 20387 688 15860
imp 225 20039
spec 181 1 688
spec 20402 0 20403
mp 225 20404 688
subst 12431 0 1 688 12433
mp 4998 20405 20406
intro 20407
dne 20408
intro 20409
mp 20396 20401 20410
intro 20411
mp 20399 20400 20412
intro 20413
mp 478 688 20414
intro 20415
mp 184 20386 20416
intro 20417
dne 20418
gen 20419
gen 20420
mp 480 20326 20421
intro 20422
spec 20402 20 20403
= 221 160
imp 20425 95
all 20426
imp 20427 95
imp 178 225
imp 20428 20429
spec 10544 185 10546
spec 20430 20 20431
imp 103 410
spec 167 1 688
spec 20433 0 20434
mp 103 20435 20341
mp 410 20432 20436
mp 322 688 688
intro 20438
intro 20439
mp 433 688 20440
intro 20441
dne 20442
mp 322 20437 20443
mp 299 20424 20444
subst 317 20 1 688 13945
mp 20033 20445 20446
intro 20447
dne 20448
intro 20449
mp 445 688 20450
spec 455 0 688
mp 434 20452 688
intro 20453
intro 20454
mp 458 20451 20455
intro 20456
intro 20457
gen 20458
gen 20459
gen 20460
gen 20461
mp 466 20423 20462
intro 20463
spec 226 0 688
mp 225 20465 688
imp 19830 95
all 20467
imp 20468 95
imp 19843 95
all 20470
imp 20471 95
refl 8
law 20473
subst 494 8 185 688 20474
= 10 160
imp 20476 95
all 20477
imp 20478 95
* 160 0
+ 20480 8
= 20481 128
imp 20482 95
all 20483
imp 20484 95
imp 20485 95
imp 20479 20486
imp 20487 95
imp 20488 95
all 20489
spec 428 0 688
spec 427 20 20491
= 10 235
imp 20493 95
all 20494
imp 20495 95
* 258 8
+ 20497 0
= 20498 237
imp 20499 95
imp 20496 20500
imp 20501 95
imp 20502 95
all 20503
imp 20504 95
imp 20505 95
all 20506
imp 20507 95
= 10 238
imp 20509 95
all 20510
imp 20511 95
+ 243 0
= 20513 362
imp 20514 95
imp 20512 20515
imp 20516 95
imp 20517 95
all 20518
imp 20519 95
imp 20520 95
all 20521
imp 20522 95
spec 20521 0 688
= 161 258
imp 20525 95
all 20526
imp 20527 95
imp 20528 20483
imp 20529 95
spec 20503 8 688
mp 20528 688 688
mp 20482 20532 688
intro 20533
mp 20530 20531 20534
intro 20535
mp 20505 20524 20536
intro 20537
mp 20523 688 20538
intro 20539
gen 20540
mp 20484 688 20541
intro 20542
dne 20543
intro 20544
mp 20485 688 688
intro 20546
intro 20547
mp 20487 688 20548
intro 20549
dne 20550
mp 20485 20545 20551
intro 20552
mp 20479 688 688
intro 20554
intro 20555
mp 20487 688 20556
intro 20557
dne 20558
mp 20479 20553 20559
intro 20560
mp 20488 20561 688
mp 20508 688 20562
intro 20563
gen 20564
mp 20490 20492 20565
intro 20566
dne 20567
subst 20472 185 8 20475 20568
mp 20469 688 20569
intro 20570
gen 20571
mp 188 20466 20572
intro 20573
dne 20574
intro 20575
gen 20576
gen 20577
mp 443 20464 20578
intro 20579
= 417 160
imp 20581 95
all 20582
imp 20583 95
imp 20584 95
imp 415 20585
imp 20586 95
imp 20587 95
all 20588
imp 20589 95
imp 427 20590
all 20591
= 20481 1
imp 20593 95
all 20594
imp 20595 95
imp 20596 95
imp 20479 20597
imp 20598 95
imp 20599 95
all 20600
imp 20601 95
ind 427
+ 64 1
= 20604 1
imp 20605 95
all 20606
imp 20607 95
imp 20608 95
imp 410 20609
imp 20610 95
spec 20600 1 688
spec 410 0 688
mp 410 688 20613
* 185 1
+ 20615 1
= 20616 1
spec 20606 1 688
* 9 1
+ 20619 1
= 20620 0
mul0 185
law 20622
add0 20615
law 20624
subst 20621 20615 1 20623 20625
mp 20617 20618 20626
intro 20627
mp 20608 20614 20628
intro 20629
mp 20611 20612 20630
intro 20631
mp 20602 20603 20632
+ 246 8
= 20634 258
imp 20635 95
all 20636
imp 20637 95
imp 20638 95
imp 20496 20639
imp 20640 95
imp 20641 95
all 20642
imp 20643 95
mp 421 688 688
intro 20645
intro 20646
mp 423 688 20647
intro 20648
dne 20649
* 238 0
+ 20651 8
= 20652 235
imp 20653 95
all 20654
imp 20655 95
imp 20656 95
imp 20512 20657
imp 20658 95
imp 20659 95
all 20660
imp 20661 95
= 9 258
imp 20663 95
s 160
+ 20665 0
= 20666 235
imp 20667 95
all 20668
imp 20669 95
+ 246 160
= 20671 258
imp 20672 95
all 20673
imp 20674 95
imp 20675 95
imp 20670 20676
imp 20677 95
spec 20660 9 688
= 161 235
imp 20680 95
all 20681
imp 20682 95
imp 1254 95
s 258
+ 20685 0
= 20686 8
imp 20687 95
all 20688
imp 20689 95
imp 20684 20690
imp 5249 20691
spec 202 9 688
spec 20692 258 20693
mp 20683 20694 688
mp 20664 20695 688
mp 20670 688 20696
+ 416 9
= 20698 160
spec 20673 0 688
+ 243 160
= 20701 0
s 417
+ 243 20
s 20704
= 20705 185
refl 20703
law 20707
subst 20706 417 20 688 20708
addS 416 8
law 20710
subst 20702 20703 160 20709 20711
mp 20699 20700 20712
intro 20713
mp 20675 20697 20714
intro 20715
mp 20678 20679 20716
intro 20717
mp 20662 688 20718
intro 20719
= 221 235
imp 20721 95
all 20722
imp 20723 95
+ 246 1
= 20725 258
imp 20726 95
all 20727
imp 20728 95
imp 20729 95
imp 20724 20730
imp 20731 95
spec 20660 1 688
spec 410 113 688
mp 20724 688 20734
* 258 185
+ 20736 1
= 20737 160
spec 20727 185 688
* 235 9
+ 20740 1
= 20741 0
+ 416 258
+ 243 235
= 20744 0
+ 70 0
+ 70 160
= 20746 20747
= 0 235
= 0 160
refl 9
law 20751
subst 20750 9 258 688 20752
refl 258
law 20754
subst 20749 258 9 20753 20755
+ 64 9
refl 20757
law 20758
subst 20748 9 258 20756 20759
subst 20745 20698 160 20712 20760
mulS 258 0
law 20762
add0 20736
law 20764
subst 20742 20736 20743 20763 20765
subst 20742 20743 160 20761 20766
mp 20738 20739 20767
intro 20768
mp 20729 20735 20769
intro 20770
mp 20732 20733 20771
intro 20772
mp 20662 688 20773
intro 20774
mp 20664 20720 20775
intro 20776
dne 20777
mp 20662 688 20778
intro 20779
gen 20780
mp 420 20650 20781
intro 20782
dne 20783
intro 20784
mp 415 688 688
intro 20786
intro 20787
mp 423 688 20788
intro 20789
dne 20790
mp 415 20785 20791
mp 20644 688 20792
intro 20793
gen 20794
mp 426 688 20795
intro 20796
dne 20797
intro 20798
gen 20799
mp 20592 20633 20800
gen 20801
mp 429 20580 20802
intro 20803
gen 20436
mp 411 20804 20805
intro 20806
+ 20137 128
* 362 20808
= 20809 0
* 391 0
+ 20811 393
* 20151 8
* 362 128
+ 20813 20814
= 20815 0
+ 76 393
+ 149 20814
= 20818 19823
refl 20817
law 20820
subst 20819 393 8 688 20821
+ 70 20814
= 20815 20823
refl 20812
law 20825
subst 20824 391 20 688 20826
subst 20816 20817 372 20822 20827
* 128 237
* 0 20829
* 113 237
+ 20830 20831
= 0 20815
+ 20830 393
* 237 362
* 8 20835
+ 20836 20814
+ 20836 0
= 20837 20838
* 0 362
= 367 20840
spec 72 237 688
spec 20841 113 20842
refl 20834
law 20844
subst 20839 393 20831 20843 20845
+ 0 20814
= 20815 20847
= 20813 0
* 20829 0
* 20835 8
= 20851 0
* 0 237
* 128 20853
* 8 362
* 237 20855
= 20856 0
* 0 128
* 20858 237
* 8 237
* 20860 0
* 8 369
= 20861 20862
spec 92 0 688
spec 91 128 20864
spec 20863 237 20865
* 395 237
* 20137 362
= 20868 20840
= 369 20853
spec 72 128 688
spec 20870 0 20871
refl 20867
law 20873
subst 20869 395 20858 20872 20874
= 0 20868
* 20137 0
* 237 65
= 20877 20878
* 20161 0
* 362 65
= 20880 20881
all 20882
spec 92 128 688
spec 20883 0 20884
spec 20879 237 20885
subst 20876 20867 20854 20886 20874
subst 20857 20867 20859 20875 20887
subst 20857 20859 20830 20866 20888
* 128 369
* 237 20161
= 20891 369
spec 20841 0 20842
refl 20890
law 20894
subst 20892 369 20853 20893 20895
* 20835 0
* 237 367
= 20897 20898
spec 20883 237 20884
spec 20899 0 20900
subst 20852 20890 20854 20896 20901
subst 20852 20854 20830 20889 20902
= 20813 70
spec 20841 128 20842
refl 20811
law 20906
subst 20904 391 20829 20905 20907
subst 20849 20850 20830 20903 20908
subst 20848 20811 20830 20909 20826
subst 20816 20834 20832 20846 20910
subst 20833 20812 20832 20911 20826
+ 20858 113
* 237 20913
+ 20860 128
* 362 20915
= 20916 0
* 237 20858
+ 20918 393
* 362 20860
+ 20920 20814
= 20921 0
= 20921 20847
= 20920 0
* 0 391
* 8 20151
= 20926 65
refl 20925
law 20928
subst 20927 391 20829 20905 20929
* 20853 128
* 20855 0
* 8 367
= 20932 20933
spec 91 237 20864
spec 20934 128 20935
* 369 128
* 20161 237
= 20938 20853
refl 20937
law 20940
subst 20939 369 20853 20893 20941
= 0 20938
* 20187 0
* 540 65
= 20944 20945
all 20946
spec 92 237 688
spec 20947 0 20948
spec 20882 128 20949
subst 20943 20937 20918 20950 20941
subst 20924 20937 20931 20942 20951
subst 20924 20931 20925 20936 20952
subst 20924 20925 20830 20930 20953
refl 20919
law 20955
subst 20923 20918 20830 20954 20956
subst 20922 20834 20832 20846 20957
+ 20860 0
* 362 20959
+ 20920 367
= 20960 20961
* 540 11
* 540 0
+ 20187 20964
= 20963 20965
all 20966
spec 80 237 688
spec 20967 20858 20968
spec 20962 113 20969
subst 20917 20919 20832 20958 20970
= 20809 367
+ 0 128
= 20808 20973
refl 396
law 20975
subst 20974 395 20858 20872 20976
refl 397
law 20978
subst 20972 396 20913 20977 20979
subst 20810 20914 20832 20971 20980
subst 20810 20832 20812 20912 20981
subst 20810 20812 372 20828 20982
intro 20983
intro 20984
gen 20985
gen 20986
gen 20987
gen 20988
gen 20989
gen 20990
mp 406 20807 20991
intro 20992
= 264 0
* 8 20
* 20 113
= 20996 76
refl 20995
law 20998
subst 20997 20 0 688 20999
= 264 19967
refl 383
law 21002
subst 21001 113 8 688 21003
subst 20994 20995 65 21000 21004
intro 21005
intro 21006
gen 21007
gen 21008
gen 21009
gen 21010
mp 390 20993 21011
intro 21012
+ 20187 237
+ 20161 128
+ 21014 21015
= 21016 0
* 363 0
+ 21018 365
* 695 8
+ 21020 857
= 21021 0
+ 76 365
+ 149 857
= 21024 19823
refl 21023
law 21026
subst 21025 365 8 688 21027
+ 70 857
= 21021 21029
refl 21019
law 21031
subst 21030 363 20 688 21032
subst 21022 21023 372 21028 21033
+ 20840 5198
+ 20853 21035
= 0 21021
+ 20853 20840
+ 21038 5198
* 8 540
+ 20855 21040
+ 21041 0
+ 21040 0
+ 20855 21043
= 21042 21044
* 20 540
+ 21046 8
+ 21047 0
+ 21046 11
= 21048 21049
all 21050
spec 26 20853 688
spec 21051 20840 21052
spec 21045 5198 21053
+ 21038 365
+ 21041 857
= 21056 21042
+ 0 237
= 644 21058
spec 18 128 688
spec 21059 113 21060
refl 21055
law 21062
subst 21057 365 5198 21061 21063
+ 0 857
= 21021 21065
= 21020 0
* 5282 0
* 5308 8
= 21069 0
+ 369 367
+ 20161 20187
= 21072 0
+ 20853 367
+ 20855 20187
+ 20855 0
= 21075 21076
* 0 540
= 20964 21078
spec 72 362 688
spec 21079 0 21080
refl 21074
law 21082
subst 21077 367 20840 21081 21083
+ 0 20187
= 21072 21085
refl 21071
law 21087
subst 21086 369 20853 20893 21088
subst 21073 21074 21038 21084 21089
* 5308 0
+ 367 20964
= 21091 21092
+ 540 8
* 21094 0
+ 20964 65
= 21095 21096
all 21097
spec 86 237 688
spec 21098 362 21099
spec 21093 0 21100
subst 21070 21071 21038 21090 21101
= 21020 70
+ 0 540
= 559 21104
spec 18 362 688
spec 21105 237 21106
refl 21018
law 21108
subst 21103 363 5282 21107 21109
subst 21067 21068 21038 21102 21110
subst 21066 21018 21038 21111 21032
subst 21022 21055 21039 21064 21112
subst 21022 21039 21036 21054 21113
subst 21037 21019 21036 21114 21032
+ 20840 128
+ 20853 113
+ 21116 21117
+ 21040 237
+ 20855 128
+ 21119 21120
= 21121 0
+ 20853 5198
+ 20840 21123
+ 21040 21076
= 21125 21044
* 20 564
+ 21127 11
+ 21127 0
+ 8 21129
= 21128 21130
all 21131
spec 37 20840 688
spec 21132 20853 21133
spec 21126 5198 21134
+ 128 21117
+ 20840 21136
+ 237 21120
+ 21040 21138
= 21139 21043
= 21138 0
+ 20853 365
+ 20855 857
= 21143 21076
refl 21142
law 21145
subst 21144 365 5198 21061 21146
+ 237 21076
+ 20855 644
= 21148 21149
+ 362 11
+ 8 639
= 21151 21152
all 21153
spec 37 128 688
spec 21154 20853 21155
spec 21150 113 21156
subst 21141 21142 21123 21147 21157
refl 21137
law 21159
subst 21140 21136 21123 21158 21160
+ 21119 0
+ 21040 644
= 21162 21163
+ 21127 8
+ 21165 0
= 21166 21128
all 21167
spec 26 20840 688
spec 21168 128 21169
spec 21164 21117 21170
subst 21122 21137 21124 21161 21171
subst 21122 21124 21036 21135 21172
+ 21116 370
+ 21119 21015
= 21175 21162
= 21015 20973
refl 370
law 21178
subst 21177 369 20853 20893 21179
refl 21174
law 21181
subst 21176 370 21117 21180 21182
+ 0 21015
= 21016 21184
= 21014 21058
refl 368
law 21187
subst 21186 367 20840 21081 21188
refl 371
law 21190
subst 21185 368 21116 21189 21191
subst 21017 21174 21118 21183 21192
subst 21017 21118 21036 21173 21193
subst 21017 21036 21019 21115 21194
subst 21017 21019 372 21034 21195
intro 21196
intro 21197
gen 21198
gen 21199
gen 21200
gen 21201
gen 21202
gen 21203
gen 21204
mp 382 21013 21205
intro 21206
+ 908 8
= 0 21208
= 21208 0
= 21208 16
refl 356
law 21212
subst 21211 355 1 2249 21213
subst 21210 5 0 20069 21214
subst 21209 356 0 21215 21213
subst 281 0 356 21216 688
intro 21217
gen 21218
gen 21219
gen 21220
mp 361 21207 21221
intro 21222
spec 17 57 19795
+ 8 57
= 0 21225
= 21225 0
s 2
s 2868
= 21229 185
refl 21228
law 21231
subst 21230 2 0 3140 21232
addS 0 1
law 21234
subst 21227 21228 185 21233 21235
refl 3573
law 21237
subst 21226 3573 185 21236 21238
subst 1248 3573 221 21224 21239
gen 21240
mp 354 21223 21241
intro 21242
= 8644 28
refl 8573
law 21245
subst 21244 20 0 688 21246
= 365 12572
refl 345
law 21249
subst 21248 113 8 688 21250
subst 4143 8573 11 21247 21251
intro 21252
intro 21253
gen 21254
gen 21255
gen 21256
gen 21257
mp 352 21243 21258
intro 21259
imp 196 95
spec 232 8 11401
mp 21261 21262 688
mp 178 688 21263
intro 21264
dne 21265
intro 21266
gen 21267
gen 21268
mp 344 21260 21269
intro 21270
= 259 128
imp 21272 95
all 21273
imp 21274 95
imp 21275 307
imp 21276 95
= 113 20
imp 21278 95
imp 105 21279
= 236 237
imp 21281 95
all 21282
imp 21283 95
+ 274 113
= 21285 237
imp 21286 95
imp 21284 21287
imp 21288 95
= 548 362
imp 21290 95
all 21291
imp 21292 95
+ 19897 128
= 21294 362
imp 21295 95
imp 21293 21296
imp 21297 95
imp 798 95
imp 40 21299
imp 21300 95
imp 20142 21301
imp 21298 21302
= 8452 540
imp 21304 95
all 21305
imp 21306 95
* 362 113
+ 21308 237
= 21309 540
imp 21310 95
imp 21307 21311
imp 21312 95
imp 2846 95
imp 280 21314
imp 21315 95
imp 20166 21316
imp 21313 21317
all 21318
* 540 128
+ 21320 20
= 21321 564
imp 21322 95
imp 20176 21323
imp 21324 95
imp 20192 20144
imp 21325 21326
all 21327
all 21328
spec 20223 8 20239
spec 21329 113 21330
spec 21319 0 21331
spec 21303 20 21332
mp 21289 21333 688
mp 20114 21334 688
mp 21278 688 688
intro 21336
intro 21337
mp 21280 21335 21338
intro 21339
dne 21340
intro 21341
mp 20114 21342 20256
mp 21278 688 21343
intro 21344
gen 21345
mp 20108 688 21346
intro 21347
dne 21348
intro 21349
mp 20109 21350 20270
intro 21351
mp 19718 21352 20278
intro 21353
= 1 113
imp 21355 95
= 5 128
imp 21357 95
all 21358
imp 21359 95
spec 20041 113 20042
spec 103 113 688
mp 21360 21361 21362
subst 183 1 113 688 5024
mp 677 688 21364
intro 21365
mp 21356 21363 21366
mp 19714 20291 21367
mp 20112 21354 21368
intro 21369
mp 21275 688 688
mp 306 21371 688
intro 21372
mp 21277 21370 21373
mp 40 688 21374
intro 21375
gen 21376
mp 308 688 21377
intro 21378
dne 21379
intro 21380
mp 309 688 688
intro 21382
intro 21383
mp 311 688 21384
intro 21385
dne 21386
mp 309 21381 21387
intro 21388
mp 303 688 688
intro 21390
intro 21391
mp 311 688 21392
intro 21393
dne 21394
mp 303 21389 21395
intro 21396
mp 313 688 688
intro 21398
intro 21399
mp 315 688 21400
intro 21401
dne 21402
mp 299 21403 20048
mp 312 21397 21404
mp 105 688 21405
intro 21406
subst 12431 0 113 20068 12433
mp 295 688 688
intro 21409
intro 21410
mp 315 688 21411
intro 21412
dne 21413
mp 293 21414 688
subst 281 113 0 21408 21415
mp 105 688 21416
intro 21417
mp 20000 21407 21418
intro 21419
dne 21420
intro 21421
intro 21422
gen 21423
gen 21424
gen 21425
gen 21426
mp 340 21271 21427
intro 21428
= 237 185
imp 21430 95
all 21431
spec 226 128 688
= 221 258
imp 21434 95
all 21435
imp 21436 95
imp 4482 225
imp 20724 21438
spec 10544 160 10546
spec 21439 128 21440
spec 20433 20 20434
mp 20038 21442 19810
mp 21437 21441 21443
intro 20254
intro 21445
mp 268 688 21446
intro 21447
dne 21448
mp 263 21444 21449
mp 19892 21433 21450
= 128 20
imp 280 95
imp 21452 21453
imp 21454 95
= 236 9
imp 21456 95
all 21457
imp 21458 95
* 185 128
+ 21460 113
= 21461 362
imp 21462 95
imp 21459 21463
imp 21464 95
* 185 20
+ 21466 8
= 21467 362
imp 21468 95
imp 165 21469
imp 21470 95
= 114 237
imp 21472 95
all 21473
imp 21474 95
spec 5238 20 5239
= 259 160
imp 21477 95
all 21478
imp 21479 95
* 9 113
+ 21481 20
= 21482 540
+ 64 128
= 21484 540
imp 21485 785
imp 21483 21486
imp 21480 21487
= 236 258
imp 21489 95
all 21490
imp 21491 95
* 160 8
+ 21493 113
= 21494 564
+ 20480 237
= 21496 564
imp 21497 196
imp 21495 21498
imp 21492 21499
all 21500
= 548 235
imp 21502 95
all 21503
imp 21504 95
+ 20497 128
= 21506 533
+ 416 20
= 21508 533
imp 21509 196
imp 21507 21510
imp 21505 21511
all 21512
all 21513
= 244 700
= 247 700
imp 21516 196
imp 21515 21517
imp 242 21518
all 21519
all 21520
all 21521
= 244 721
= 247 721
imp 21524 196
imp 21523 21525
imp 242 21526
all 21527
all 21528
all 21529
all 21530
spec 256 362 688
spec 21531 0 21532
spec 21522 8 21533
spec 21514 113 21534
spec 21501 20 21535
spec 21488 128 21536
mp 165 21537 688
mp 21468 21538 688
mp 21462 21539 688
mp 15673 21476 21540
= 548 160
imp 21542 95
all 21543
imp 21544 95
* 9 237
+ 21546 128
= 21547 540
+ 64 20
= 21549 540
imp 21550 5236
imp 21548 21551
imp 21545 21552
= 8452 258
imp 21554 95
all 21555
imp 21556 95
+ 21493 237
= 21558 564
+ 20480 113
= 21560 564
imp 21561 196
imp 21559 21562
imp 21557 21563
all 21564
= 542 235
imp 21566 95
all 21567
imp 21568 95
+ 20497 362
= 21570 533
imp 21571 21510
imp 21569 21572
all 21573
all 21574
spec 21522 113 21533
spec 21575 8 21576
spec 21565 128 21577
spec 21553 20 21578
mp 21459 21579 688
mp 21462 21580 688
mp 21468 21581 688
mp 21475 21541 21582
mp 21452 688 21583
+ 21460 8
= 21461 21585
= 20973 45
imp 21587 21452
= 21058 16
imp 21589 1840
all 21590
spec 49 113 688
spec 21591 8 21592
spec 21588 21460 21593
= 21547 0
= 21482 21549
refl 128
law 21597
subst 19910 128 20 21583 21598
refl 21467
law 21600
subst 21596 20 128 21599 21601
= 0 21482
subst 21603 21467 362 688 21601
subst 16153 21467 21585 21602 21604
subst 21595 362 21585 21605 688
mp 21586 21594 21606
mp 280 21584 21607
intro 21608
intro 21609
mp 21468 688 688
intro 21611
intro 21612
mp 21470 688 21613
intro 21614
dne 21615
mp 21468 21610 21616
intro 21617
mp 165 688 688
intro 21619
intro 21620
mp 21470 688 21621
intro 21622
dne 21623
mp 165 21618 21624
intro 21625
+ 19967 20
= 21627 540
imp 21628 95
imp 5249 21629
imp 21630 95
subst 21631 237 185 688 688
mp 21471 21626 21632
intro 21633
mp 21462 688 688
intro 21635
intro 21636
mp 21464 688 21637
intro 21638
dne 21639
mp 21462 21634 21640
intro 21641
mp 21459 688 688
intro 21643
intro 21644
mp 21464 688 21645
intro 21646
dne 21647
mp 21459 21642 21648
intro 21649
+ 20853 128
= 21651 540
imp 21652 95
imp 4487 21653
imp 21654 95
subst 21655 237 185 688 688
mp 21465 21650 21656
mp 21455 688 21657
intro 21658
gen 21659
mp 21432 21451 21660
intro 21661
dne 21662
intro 21663
intro 21664
gen 21665
gen 21666
gen 21667
gen 21668
gen 21669
gen 21670
mp 292 21429 21671
intro 21672
* 238 20
+ 21674 128
s 21675
+ 21676 0
= 21677 21675
imp 21678 95
all 21679
imp 21680 95
spec 173 244 688
* 238 8
+ 21683 113
+ 21684 0
= 21685 21675
imp 21686 95
all 21687
imp 21688 95
= 21677 21684
imp 21690 95
all 21691
imp 21692 95
* 5287 113
+ 21694 237
s 21695
+ 21696 0
* 5287 20
+ 21698 128
= 21697 21699
imp 21700 95
all 21701
imp 21702 95
+ 21699 0
= 21704 8
imp 21705 95
all 21706
imp 21707 95
= 21697 8
imp 21709 95
all 21710
imp 21711 95
imp 21708 21712
imp 21703 21713
* 541 128
+ 21715 362
s 21716
+ 21717 0
= 21718 20
imp 21719 95
all 21720
imp 21721 95
= 21718 8
imp 21723 95
all 21724
imp 21725 95
imp 109 21726
imp 21722 21727
all 21728
s 244
spec 126 21730 688
spec 21729 247 21731
spec 21714 244 21732
+ 21674 238
+ 21734 0
= 21735 21684
imp 21736 95
all 21737
imp 21738 95
= 21677 21734
imp 21740 95
all 21741
imp 21742 95
+ 21694 5287
= 21697 21744
imp 21745 95
all 21746
imp 21747 95
+ 21744 0
= 21749 8
imp 21750 95
all 21751
imp 21752 95
imp 21753 21712
imp 21748 21754
spec 21729 20744 21731
spec 21755 247 21756
+ 21674 235
+ 21758 0
= 21759 21734
imp 21760 95
all 21761
imp 21762 95
= 21677 21758
imp 21764 95
all 21765
imp 21766 95
+ 21694 238
= 21697 21768
imp 21769 95
all 21770
imp 21771 95
+ 21768 0
= 21773 8
imp 21774 95
all 21775
imp 21776 95
imp 21777 21712
imp 21772 21778
+ 243 258
spec 21729 21780 21731
spec 21779 20744 21781
= 21730 21780
= 21676 0
imp 21784 21712
spec 111 21730 688
spec 21785 21780 21786
= 0 21758
addS 243 113
law 21789
refl 21780
law 21791
subst 21788 21780 21730 21790 21792
mp 21783 21787 21793
mp 21767 21782 21794
+ 21674 0
= 21796 21674
imp 21797 95
all 21798
imp 21799 95
+ 21694 0
= 21801 21694
imp 21802 95
all 21803
imp 21804 95
+ 21694 8
= 21773 21806
imp 21807 95
all 21808
imp 21809 95
imp 4487 21810
imp 21805 21811
+ 21715 0
= 21813 21715
imp 21814 95
all 21815
imp 21816 95
+ 21715 20
+ 21818 0
+ 21715 8
= 21819 21820
imp 21821 95
all 21822
imp 21823 95
imp 109 21824
imp 21817 21825
all 21826
* 680 237
+ 21828 0
= 21829 113
imp 21830 95
all 21831
imp 21832 95
+ 21828 20
+ 21834 0
= 21835 136
imp 21836 95
all 21837
imp 21838 95
imp 109 21839
imp 21833 21840
all 21841
all 21842
spec 145 243 688
spec 21843 243 21844
spec 21827 258 21845
spec 21812 235 21846
spec 98 243 688
mp 21800 21847 21848
mp 242 21849 688
mp 21763 21795 21850
mp 21743 21757 21851
+ 21683 0
= 21853 21684
imp 21854 95
all 21855
imp 21856 95
= 21735 21683
imp 21858 95
all 21859
imp 21860 95
= 21749 21698
imp 21862 95
all 21863
imp 21864 95
+ 21698 0
= 21866 8
imp 21867 95
all 21868
imp 21869 95
imp 21870 21753
imp 21865 21871
+ 21715 541
+ 21873 0
= 21874 20
imp 21875 95
all 21876
imp 21877 95
= 21874 8
imp 21879 95
all 21880
imp 21881 95
imp 109 21882
imp 21878 21883
all 21884
spec 126 20744 688
spec 21885 246 21886
spec 21872 247 21887
* 238 160
+ 21889 0
= 21890 21683
imp 21891 95
all 21892
imp 21893 95
= 21735 21889
imp 21895 95
all 21896
imp 21897 95
* 5287 258
= 21749 21899
imp 21900 95
all 21901
imp 21902 95
+ 21899 0
= 21904 8
imp 21905 95
all 21906
imp 21907 95
imp 21908 21753
imp 21903 21909
spec 21885 20740 21886
spec 21910 246 21911
= 20744 20740
= 21734 0
imp 21914 21753
spec 111 20744 688
spec 21915 20740 21916
= 0 21889
mulS 235 8
law 21919
refl 20740
law 21921
subst 21918 20740 20744 21920 21922
mp 21913 21917 21923
mp 21898 21912 21924
= 548 238
imp 21926 95
all 21927
imp 21928 95
= 8452 5287
imp 21930 95
all 21931
imp 21932 95
* 5287 8
= 21904 21934
imp 21935 95
all 21936
imp 21937 95
imp 5249 21938
imp 21933 21939
= 542 541
imp 21941 95
all 21942
imp 21943 95
* 541 20
+ 21945 0
* 541 8
= 21946 21947
imp 21948 95
all 21949
imp 21950 95
imp 109 21951
imp 21944 21952
all 21953
= 681 113
imp 21955 95
all 21956
imp 21957 95
* 680 20
+ 21959 0
= 21960 149
imp 21961 95
all 21962
imp 21963 95
imp 109 21964
imp 21958 21965
all 21966
all 21967
spec 158 235 688
spec 21968 235 21969
spec 21954 9 21970
spec 21940 0 21971
spec 98 235 688
mp 21929 21972 21973
mp 178 21974 688
mp 21894 21925 21975
mp 21861 21888 21976
= 247 247
spec 21855 20 688
refl 247
law 21980
mp 21978 21979 21981
intro 21982
mp 21857 21977 21983
mp 21739 21852 21984
mp 21693 21733 21985
= 247 244
= 21684 0
imp 21988 21708
spec 111 247 688
spec 21989 244 21990
= 0 21675
refl 244
law 21993
subst 21992 244 237 688 21994
subst 21988 237 244 21995 688
mp 21987 21991 21996
mp 21689 21986 21997
mp 21681 21682 21998
intro 21999
mp 178 22000 21263
intro 22001
dne 22002
intro 22003
intro 22004
intro 22005
gen 22006
gen 22007
gen 22008
gen 22009
gen 22010
gen 22011
mp 257 21673 22012
intro 22013
imp 12431 95
spec 202 0 688
spec 201 8 22016
imp 122 95
imp 22018 510
spec 198 8 688
spec 22019 0 22020
mp 192 22021 688
mp 196 22017 22022
imp 281 122
spec 111 8 688
spec 22024 0 22025
subst 12431 0 8 688 12433
mp 105 22026 22027
mp 109 688 22028
intro 22029
mp 22015 22023 22030
intro 22031
gen 22032
gen 22033
mp 234 22014 22034
intro 22035
spec 190 0 688
mp 184 22037 20408
intro 22038
gen 22039
mp 227 22036 22040
intro 22041
mp 211 19788 688
intro 22043
intro 22044
gen 22045
gen 22046
gen 22047
mp 220 22042 22048
intro 22049
= 161 20
imp 22051 95
all 22052
imp 22053 95
spec 173 8 688
= 259 20
imp 22056 95
all 22057
imp 22058 95
imp 109 5249
imp 22059 22060
= 236 20
imp 22062 95
all 22063
imp 22064 95
imp 109 4482
imp 22065 22066
all 22067
spec 126 9 688
spec 22068 0 22069
spec 22061 8 22070
imp 282 5249
imp 122 22072
spec 202 8 688
spec 22073 0 22074
mp 109 22075 688
mp 179 22076 688
mp 178 22071 22077
mp 196 22078 688
mp 22054 22055 22079
intro 22080
dne 22081
intro 22082
intro 22083
gen 22084
gen 22085
mp 207 22050 22086
intro 22087
mp 184 22037 688
= 236 113
imp 22090 95
all 22091
imp 22092 95
spec 22091 0 688
+ 235 8
= 22095 0
= 0 134
refl 136
law 22098
subst 22097 136 20 688 22099
subst 317 20 136 22100 13945
= 22095 129
+ 57 12572
+ 113 185
+ 128 9
= 0 22105
= 22105 0
+ 113 221
+ 128 2982
= 22109 0
+ 57 114
+ 128 8
+ 57 22112
= 22113 221
= 129 20973
spec 18 113 688
spec 22115 0 22116
refl 22111
law 22118
subst 22114 114 12572 22117 22119
+ 128 221
+ 57 129
= 22121 22122
+ 237 11
+ 8 644
= 22124 22125
all 22126
spec 37 113 688
spec 22127 57 22128
spec 22123 0 22129
subst 22110 22111 22103 22120 22130
= 22105 129
refl 22104
law 22133
subst 22132 185 221 21240 22134
subst 22107 22108 22103 22131 22135
subst 22106 22104 22103 22136 22134
+ 2543 0
+ 4740 8
= 22139 0
+ 4740 0
= 22141 22122
+ 2982 0
+ 57 11
= 22143 22144
all 22145
spec 26 57 688
spec 22146 113 22147
spec 22142 0 22148
subst 22140 22111 22103 22120 22149
= 22095 16
+ 113 57
spec 22115 57 22116
+ 128 57
= 0 22154
= 22154 0
s 2926
s 2225
= 22158 185
refl 22157
law 22160
subst 22159 2926 113 2928 22161
addS 113 1
law 22163
subst 22156 22157 258 22162 22164
refl 22152
law 22166
subst 22155 22152 258 22165 22167
subst 4725 22152 2543 22153 22168
refl 259
law 22170
subst 22151 258 2543 22169 22171
subst 22096 22138 22103 22150 22172
subst 22096 22103 22104 22137 22173
subst 22102 185 8 20475 22174
subst 22096 136 20 22101 22175
mp 22056 22094 22176
intro 22177
mp 22093 688 22178
intro 22179
gen 22180
mp 188 22089 22181
intro 22182
dne 22183
mp 22059 688 22184
intro 22185
= 113 114
= 0 2926
refl 1863
law 22189
subst 22188 1863 20 1865 22190
subst 22187 1 0 20406 22191
subst 632 28 8 688 22192
mp 40 688 22193
intro 22194
dne 22195
mp 22059 688 22196
intro 22197
mp 184 22186 22198
intro 22199
dne 22200
mp 22059 688 22201
intro 22202
gen 22203
mp 108 688 22204
intro 22205
dne 22206
intro 22207
intro 22208
gen 22209
gen 22210
mp 203 22088 22211
intro 22212
= 11 160
imp 22214 95
all 22215
imp 22216 95
imp 341 22217
all 22218
imp 198 22219
all 22220
imp 103 95
imp 22222 664
all 22223
ind 198
mp 103 688 20341
intro 22226
dne 22227
intro 22228
gen 22229
mp 22224 22225 22230
= 28 258
imp 22232 95
all 22233
imp 22234 95
= 11 235
imp 22236 95
all 22237
imp 22238 95
spec 167 0 688
spec 166 20 22240
spec 19790 0 688
imp 789 21459
spec 167 20 688
spec 22243 0 22244
mp 122 22245 688
subst 4482 185 8 20475 22246
mp 22059 688 22247
intro 22248
mp 22018 22242 22249
mp 510 22241 22250
subst 22239 185 8 20475 22251
mp 22235 688 22252
intro 22253
gen 22254
mp 188 22089 22255
intro 22256
dne 22257
mp 22217 688 22258
intro 22259
= 11 258
imp 22261 95
all 22262
imp 22263 95
spec 103 9 688
subst 22264 1 0 20406 22265
mp 22217 688 22266
intro 22267
mp 184 22260 22268
intro 22269
dne 22270
intro 22271
gen 22272
intro 22273
gen 22274
mp 22221 22231 22275
mp 199 22213 22276
intro 22277
= 185 1
imp 22279 95
= 9 185
imp 22281 95
all 22282
imp 22283 95
imp 22280 22284
imp 190 22285
all 22286
imp 5018 95
= 1 185
imp 22289 95
all 22290
imp 22291 95
imp 22288 22292
ind 190
mp 5018 688 5024
intro 22295
dne 22296
intro 22297
mp 22293 22294 22298
= 185 185
spec 22282 0 688
refl 185
law 22302
mp 22300 22301 22303
intro 22304
intro 22305
intro 22306
gen 22307
mp 22287 22299 22308
mp 191 22278 22309
intro 22310
mp 178 22071 688
spec 111 0 688
spec 110 8 22313
subst 494 8 0 688 20474
mp 12431 22314 22315
mp 196 22312 22316
mp 22054 22055 22317
intro 22318
intro 22319
gen 22320
gen 22321
mp 182 22311 22322
intro 22323
nz 0
law 22325
+ 8 185
= 22327 2868
+ 0 9
= 22329 2
= 9 1
imp 22330 22331
+ 0 160
= 22333 16
= 160 8
imp 22334 22335
all 22336
spec 49 185 688
spec 22337 1 22338
spec 22332 8 22339
+ 20 9
= 22341 0
= 0 1863
refl 2868
law 22344
subst 22343 2868 8 2870 22345
subst 8893 8 2868 22346 688
+ 57 16
= 0 8633
+ 2579 8
= 22350 0
= 815 221
spec 19976 0 19977
refl 22144
law 22354
subst 22352 11 16 22353 22355
+ 2579 0
+ 57 28
= 22357 22358
spec 22146 8 22147
spec 22359 0 22360
subst 22351 22144 22348 22356 22361
= 8633 16
spec 19976 57 19977
+ 20 57
= 0 22365
= 22365 0
s 1863
= 22368 185
refl 21229
law 22370
subst 22369 2868 8 2870 22371
addS 8 1
law 22373
subst 22367 21229 9 22372 22374
refl 21225
law 22376
subst 22366 21225 9 22375 22377
subst 1254 21225 2982 22364 22378
refl 10
law 22380
subst 22363 9 2982 22379 22381
subst 8893 22143 22348 22362 22382
subst 22349 10 22348 22383 22381
+ 8 221
+ 20 2982
= 22386 0
+ 20 221
= 22388 22358
+ 113 11
+ 8 114
= 22390 22391
all 22392
spec 37 8 688
spec 22393 57 22394
spec 22389 0 22395
subst 22387 22144 22348 22356 22396
= 22341 28
refl 22327
law 22399
subst 22398 185 221 21240 22400
subst 22342 22385 22348 22397 22401
subst 22342 22348 10 22384 22402
subst 22342 10 2868 22347 22403
mp 22328 22340 22404
mp 22279 22326 22405
mp 95 688 22406
intro 22407
gen 22408
mp 171 688 22409
intro 22410
dne 22411
intro 22412
gen 22413
mp 174 22324 22414
intro 22415
spec 21478 0 688
+ 258 8
= 22418 185
= 0 136
refl 28
law 22421
subst 22420 28 8 688 22422
subst 494 8 28 22423 20474
= 22418 0
+ 57 45
s 28
s 136
= 0 22428
= 22428 0
+ 45 57
+ 876 57
= 22432 0
+ 0 2579
= 22385 22144
spec 37 0 688
spec 36 57 22436
spec 22435 20 22437
+ 0 22365
+ 8 22152
= 22440 11
= 114 12572
spec 18 20 688
spec 22442 57 22443
refl 22439
law 22445
subst 22441 22365 2579 22444 22446
+ 876 0
= 22448 22391
spec 26 0 688
spec 25 20 22450
spec 22449 57 22451
subst 22433 22439 22434 22447 22452
subst 22433 22434 22426 22438 22453
s 45
= 0 22432
+ 45 1
s 22457
+ 876 1
s 22459
= 22460 185
add0 45
law 22462
refl 22458
law 22464
subst 22461 22457 45 22463 22465
addS 45 1
law 22467
subst 22433 22458 22455 22466 22468
refl 22431
law 22470
subst 22456 22431 22455 22469 22471
= 22428 185
spec 22442 0 22443
refl 22427
law 22475
subst 22473 28 45 22474 22476
subst 22430 22455 22431 22472 22477
subst 22430 22431 22426 22454 22478
subst 22429 22427 22426 22479 22476
+ 2543 8
= 22481 0
+ 57 136
= 22483 221
refl 22358
law 22485
subst 22484 28 45 22474 22486
= 22138 22111
spec 22146 20 22147
spec 22488 0 22489
subst 22482 22358 22426 22487 22490
= 22418 16
= 258 0
= 0 22152
= 22152 0
= 22157 185
refl 22368
law 22497
subst 22496 1863 20 1865 22498
addS 20 1
law 22500
subst 22495 22368 160 22499 22501
refl 22365
law 22503
subst 22494 22365 160 22502 22504
subst 22493 22365 2579 22444 22505
refl 161
law 22507
subst 22492 160 2579 22506 22508
subst 22425 22357 22426 22491 22509
subst 22425 22426 22427 22480 22510
subst 22419 28 8 22424 22511
mp 162 22417 22512
intro 22513
mp 21480 688 22514
intro 22515
gen 22516
mp 108 688 22517
intro 22518
dne 22519
intro 22520
gen 22521
gen 22522
mp 168 22416 22523
intro 22524
+ 393 0
= 22526 147
imp 22527 95
all 22528
imp 22529 95
+ 20814 0
= 22531 393
imp 22532 95
all 22533
imp 22534 95
* 8 113
+ 22536 395
+ 393 22537
= 22538 147
spec 22533 22537 688
* 20 128
+ 22541 70
+ 20814 22542
= 22543 19967
+ 237 8
= 0 4445
refl 22545
law 22547
subst 22546 22545 128 688 22548
subst 19910 128 22545 22549 21598
* 4445 8
+ 22541 22551
+ 20814 22552
* 4445 0
= 22553 22554
= 0 22112
refl 114
law 22557
subst 22556 114 20 688 22558
subst 317 20 114 22559 13945
= 22553 0
+ 22536 20831
+ 20853 22562
+ 70 22563
* 22545 114
* 4445 22112
= 0 22566
= 22566 0
+ 8 237
* 22569 12572
+ 20 362
* 22571 12519
= 22572 0
+ 70 22536
+ 20853 20831
+ 22574 22575
+ 20995 22541
* 128 362
+ 20855 22578
+ 22577 22579
= 22580 0
+ 22536 22575
+ 70 22582
+ 22541 22579
+ 20995 22584
+ 20995 0
= 22585 22586
+ 22541 21076
+ 22541 0
+ 20855 22589
= 22588 22590
+ 20831 11
+ 20831 0
+ 8 22593
= 22592 22594
all 22595
spec 37 22536 688
spec 22596 20853 22597
spec 22591 20831 22598
refl 22583
law 22600
subst 22587 22582 22563 22599 22601
+ 22577 0
+ 20995 22589
= 22603 22604
+ 20996 8
+ 22606 0
+ 20996 11
= 22607 22608
all 22609
spec 26 70 688
spec 22610 22536 22611
spec 22605 22575 22612
subst 22581 22583 22564 22602 22613
* 8 12572
* 237 12572
+ 22615 22616
* 20 12519
* 362 12519
+ 22618 22619
= 22620 0
+ 22574 22616
+ 22577 22619
= 22623 22603
= 22619 0
+ 369 393
+ 20161 20814
= 22627 0
+ 20853 393
+ 20855 20814
= 22630 21076
refl 22629
law 22632
subst 22631 393 20831 20843 22633
= 22627 20847
refl 22626
law 22636
subst 22635 369 20853 20893 22637
subst 22628 22629 22575 22634 22638
* 362 11
+ 20161 367
= 22640 22641
spec 20967 0 20968
spec 22642 113 22643
subst 22625 22626 22575 22639 22644
refl 22622
law 22646
subst 22624 22616 22575 22645 22647
+ 0 22619
= 22620 22649
= 22618 0
+ 65 22536
+ 75 22541
+ 0 22541
= 22653 22654
= 76 19962
spec 72 8 688
spec 22656 0 22657
refl 22652
law 22659
subst 22655 65 70 22658 22660
* 113 11
+ 149 304
= 22662 22663
all 22664
spec 80 8 688
spec 22665 0 22666
spec 78 113 22667
subst 22651 22652 22574 22661 22668
refl 22617
law 22670
subst 22650 22615 22574 22669 22671
subst 22621 22622 22576 22648 22672
* 22571 0
+ 76 367
= 22674 22675
* 136 0
+ 304 65
= 22677 22678
all 22679
spec 86 8 688
spec 22680 237 22681
spec 22676 12572 22682
subst 22573 22617 22576 22673 22683
subst 22573 22576 22564 22614 22684
* 22569 114
* 22571 22112
= 22687 22674
refl 22686
law 22689
subst 22688 114 12572 22117 22690
* 0 22112
= 22566 22692
+ 0 362
= 639 22694
spec 18 237 688
spec 22695 8 22696
refl 22565
law 22698
subst 22693 22545 22569 22697 22699
subst 22568 22686 22570 22691 22700
subst 22568 22570 22564 22685 22701
subst 22567 22565 22564 22702 22699
+ 20853 22536
+ 70 22704
+ 20831 22705
+ 20855 22541
+ 20995 22707
+ 22578 22708
= 22709 0
+ 20831 22704
+ 70 22711
+ 22578 22707
+ 20995 22713
= 22714 22586
= 22713 0
+ 20831 22536
+ 20853 22717
+ 22578 22541
+ 20855 22719
= 22720 21076
+ 22578 0
+ 0 22578
= 22722 22723
spec 18 20831 688
spec 22724 22536 22725
refl 22718
law 22727
subst 22721 22717 22562 22726 22728
+ 22578 21076
+ 20855 22722
= 22730 22731
* 237 540
+ 22733 11
+ 22733 0
+ 8 22735
= 22734 22736
all 22737
spec 37 20831 688
spec 22738 20853 22739
spec 22732 22536 22740
subst 22716 22718 22563 22729 22741
refl 22712
law 22743
subst 22715 22711 22563 22742 22744
+ 22578 22586
+ 20995 22722
= 22746 22747
spec 22738 70 22739
spec 22748 22704 22749
subst 22710 22712 22564 22745 22750
* 22545 0
+ 22536 22752
+ 20831 22753
+ 22578 22552
= 22755 22722
= 22552 0
+ 70 20853
+ 22536 22758
+ 20995 20855
+ 22541 22760
= 22761 0
+ 22536 20853
+ 70 22763
+ 22541 20855
+ 20995 22765
= 22766 22586
= 22589 22654
spec 18 22536 688
spec 22768 20853 22769
refl 22764
law 22771
subst 22767 22763 22704 22770 22772
+ 22541 22586
= 22774 22604
spec 22596 70 22597
spec 22775 20853 22776
subst 22762 22764 22705 22773 22777
= 22552 22589
= 22551 0
* 22569 0
* 22571 8
= 22782 0
+ 65 369
+ 75 20161
= 22785 0
+ 70 369
+ 20995 20161
= 22788 22586
refl 22787
law 22790
subst 22789 369 20853 20893 22791
+ 0 20161
= 22785 22793
refl 22784
law 22795
subst 22794 65 70 22658 22796
subst 22786 22787 22758 22792 22797
spec 22676 0 22682
subst 22783 22784 22758 22798 22799
= 22551 70
refl 22752
law 22802
subst 22801 22545 22569 22697 22803
subst 22780 22781 22758 22800 22804
refl 22753
law 22806
subst 22779 22752 22758 22805 22807
subst 22757 22759 22705 22778 22808
refl 22754
law 22810
subst 22756 22753 22705 22809 22811
+ 0 22552
= 22553 22813
+ 393 22753
refl 22815
law 22816
subst 22814 393 20831 20843 22817
subst 22561 22754 22706 22812 22818
subst 22561 22706 22564 22751 22819
subst 22561 22564 22565 22703 22820
subst 22555 114 20 22560 22821
subst 22544 22545 128 22550 22822
mp 22539 22540 22823
intro 22824
mp 22535 688 22825
intro 22826
gen 22827
mp 117 688 22828
intro 22829
dne 22830
mp 22530 688 22831
intro 22832
gen 22833
mp 132 688 22834
intro 22835
dne 22836
intro 22837
intro 22838
gen 22839
gen 22840
gen 22841
gen 22842
mp 159 22525 22843
intro 22844
+ 237 113
+ 22846 0
= 22847 134
imp 22848 95
all 22849
imp 22850 95
+ 362 128
+ 22852 0
= 22853 22846
imp 22854 95
all 22855
imp 22856 95
+ 22846 11
= 22858 134
spec 22855 11 688
+ 22852 21
= 22861 12572
= 22861 4446
= 22861 0
+ 8 838
+ 0 22865
+ 22545 114
+ 4445 22112
= 0 22868
= 22868 0
+ 22569 12572
+ 22571 12519
= 22872 0
+ 0 838
+ 8 22874
spec 22393 0 22394
spec 35 838 22876
+ 237 12572
+ 8 22878
+ 362 12519
+ 20 22880
= 22881 28
= 22880 0
+ 0 22846
+ 8 22852
= 22885 11
spec 22695 113 22696
refl 22884
law 22888
subst 22886 22846 838 22887 22889
+ 540 11
+ 8 559
= 22891 22892
all 22893
spec 37 237 688
spec 22894 0 22895
spec 21153 113 22896
subst 22883 22884 22874 22890 22897
refl 22879
law 22899
subst 22882 22878 22874 22898 22900
+ 22571 0
+ 20 639
= 22902 22903
+ 136 0
= 22905 22390
all 22906
spec 26 8 688
spec 22907 237 22908
spec 22904 12572 22909
subst 22873 22879 22875 22901 22910
subst 22873 22875 22866 22877 22911
+ 22569 114
+ 22571 22112
= 22914 22902
refl 22913
law 22916
subst 22915 114 12572 22117 22917
+ 0 22112
= 22868 22919
refl 22867
law 22921
subst 22920 22545 22569 22697 22922
subst 22870 22913 22871 22918 22923
subst 22870 22871 22866 22912 22924
subst 22869 22867 22866 22925 22922
+ 838 16
+ 1260 8573
= 22928 0
+ 0 22569
+ 113 22930
+ 8 22571
+ 128 22932
= 22933 0
+ 113 22569
+ 0 22935
+ 128 22571
+ 8 22937
= 22938 11
+ 128 28
+ 20 129
= 22940 22941
spec 22127 8 22128
spec 22942 237 22943
refl 22936
law 22945
subst 22939 22935 22865 22944 22946
+ 128 11
+ 8 129
= 22948 22949
spec 22127 0 22128
spec 22950 22569 22951
subst 22934 22936 22866 22947 22952
+ 237 16
+ 113 22954
+ 362 8573
+ 128 22956
= 22957 129
= 22956 0
+ 0 22545
+ 8 4445
= 22961 11
refl 22960
law 22963
subst 22962 22545 22569 22697 22964
spec 21153 8 22896
subst 22959 22960 22930 22965 22966
refl 22955
law 22968
subst 22958 22954 22930 22967 22969
+ 1260 0
+ 128 639
= 22971 22972
+ 22545 0
= 22974 22124
all 22975
spec 26 113 688
spec 22976 237 22977
spec 22973 16 22978
subst 22929 22955 22931 22970 22979
subst 22929 22931 22866 22953 22980
+ 838 11
+ 1260 21
= 22983 22971
refl 22982
law 22985
subst 22984 11 16 22353 22986
+ 0 21
= 22861 22988
refl 22858
law 22990
subst 22989 22846 838 22887 22991
subst 22864 22982 22927 22987 22992
subst 22864 22927 22866 22981 22993
subst 22864 22866 22867 22926 22994
subst 22863 114 20 22560 22995
subst 22862 22545 128 22550 22996
mp 22859 22860 22997
intro 22998
mp 22857 688 22999
intro 23000
gen 23001
mp 117 688 23002
intro 23003
dne 23004
mp 22851 688 23005
intro 23006
gen 23007
mp 132 688 23008
intro 23009
dne 23010
intro 23011
intro 23012
gen 23013
gen 23014
gen 23015
gen 23016
mp 146 22845 23017
intro 23018
= 129 20
imp 23020 95
all 23021
imp 23022 95
= 22948 20
spec 15671 11 688
+ 237 21
= 23026 0
= 23026 16
= 0 1841
refl 22112
law 23030
subst 23029 22112 113 688 23031
refl 113
law 23033
subst 19873 113 22112 23032 23034
+ 0 12519
+ 22112 0
+ 1841 8
= 0 23038
= 23038 0
+ 12537 8
= 23041 0
+ 8 20973
spec 35 128 22876
+ 20 22545
= 23045 28
spec 21059 0 21060
refl 22949
law 23048
subst 23046 129 20973 23047 23049
+ 20 644
= 13869 23051
spec 22907 128 22908
spec 23052 0 23053
subst 23042 22949 23043 23050 23054
subst 23042 23043 23036 23044 23055
= 23038 16
spec 21059 8 21060
refl 23037
law 23059
subst 23057 22112 12519 23058 23060
subst 23040 13864 23036 23056 23061
subst 23039 23037 23036 23062 23060
+ 128 16
+ 237 8573
= 23065 0
+ 8 1841
= 23067 11
refl 22919
law 23069
subst 23068 22112 12519 23058 23070
spec 21154 0 21155
spec 22126 8 23072
subst 23066 22919 23036 23071 23073
= 23026 644
refl 22948
law 23076
subst 23075 11 16 22353 23077
subst 23027 23064 23036 23074 23078
subst 23027 23036 23037 23063 23079
subst 23028 22112 113 23035 23080
subst 23027 114 20 22560 23081
mp 23024 23025 23082
intro 23083
mp 15673 688 23084
intro 23085
gen 23086
mp 117 688 23087
intro 23088
dne 23089
mp 23023 688 23090
intro 23091
gen 23092
mp 117 688 23093
intro 23094
dne 23095
intro 23096
intro 23097
gen 23098
gen 23099
gen 23100
mp 127 23019 23101
intro 23102
= 2868 0
spec 107 1 688
= 1863 0
subst 23106 8 0 688 2870
mp 23104 23105 23107
intro 23108
intro 23109
gen 23110
gen 23111
mp 112 23103 23112
intro 23113
spec 101 0 688
mp 6 23115 20069
intro 23116
gen 23117
mp 104 23114 23118
intro 23119
spec 96 1 688
mp 3 23121 3140
intro 23122
gen 23123
mp 99 23120 23124
intro 23125
* 75 185
* 8 185
* 20 23128
= 23127 23129
imp 90 23130
all 23131
* 65 1
* 8 51
= 23133 23134
ind 90
* 75 1
= 23137 0
= 19757 76
= 0 19753
mul0 0
law 23141
refl 51
law 23143
subst 23140 51 1 23142 23144
refl 19753
law 23146
subst 23139 1 51 23145 23147
= 0 19757
subst 23149 19753 1 19762 23147
subst 4998 19753 23134 23148 23150
mul0 65
law 23152
subst 23138 1 23134 23151 23153
mp 23135 23136 23154
* 383 9
= 23156 0
+ 88 75
* 383 8
+ 23159 383
= 23160 0
+ 89 75
* 113 75
+ 23163 383
= 23164 0
+ 65 8
* 20 23166
+ 75 20
* 113 23168
= 23169 304
* 20 9
= 0 23171
mulS 8 0
law 23173
refl 23128
law 23175
subst 23172 23128 23166 23174 23176
refl 23167
law 23178
subst 23170 23166 23128 23177 23179
= 0 23169
* 113 430
+ 23163 304
= 23182 23183
* 128 11
+ 274 395
= 23185 23186
all 23187
spec 80 20 688
spec 23188 65 23189
spec 23184 8 23190
subst 23181 23167 23162 23191 23179
subst 23165 23167 23129 23180 23192
+ 0 383
= 23160 23194
refl 23158
law 23196
subst 23195 88 89 688 23197
subst 23161 23162 23129 23193 23198
mulS 75 0
law 23200
subst 23157 23158 23129 23199 23201
intro 23202
gen 23203
mp 23132 23155 23204
gen 23205
gen 23206
mp 93 23126 23207
intro 23208
* 345 8
= 23210 0
* 0 21
* 8 345
= 23213 0
+ 19962 70
+ 22536 20995
= 23216 0
+ 76 70
+ 149 20995
= 23219 19823
spec 72 0 688
spec 71 8 23221
refl 23218
law 23223
subst 23220 70 65 23222 23224
+ 0 20995
= 23216 23226
spec 71 20 23221
refl 23215
law 23229
subst 23227 19962 76 23228 23230
subst 23217 23218 83 23225 23231
* 8 114
+ 22536 65
= 23233 23234
spec 80 0 688
spec 79 20 23236
spec 23235 8 23237
subst 23214 23215 83 23232 23238
* 345 0
* 0 345
= 23240 23241
spec 72 21 688
spec 23242 0 23243
subst 23211 23212 83 23239 23244
gen 23245
gen 23246
gen 23247
mp 87 23209 23248
intro 23249
* 20 22327
* 20 185
+ 75 23252
= 23251 23253
imp 78 23254
all 23255
* 8 2
+ 65 19753
= 23257 23258
ind 78
* 20 2868
= 23261 0
= 75 0
+ 65 1
+ 75 1
= 23265 430
refl 23264
law 23267
subst 23266 1 19753 23150 23268
= 0 23265
add0 65
law 23271
subst 23270 23264 65 23272 23268
subst 23263 23264 23258 23269 23273
= 23261 76
refl 23257
law 23276
subst 23275 2 0 3140 23277
subst 23262 65 23258 23274 23278
mp 23259 23260 23279
* 113 22341
= 23281 0
* 20 12
s 21
* 113 23284
= 23285 0
+ 74 20
* 113 21
+ 23288 113
= 23289 0
+ 77 20
+ 383 149
+ 23292 113
= 23293 0
+ 76 20
+ 75 23295
+ 149 113
+ 383 23297
= 23298 450
* 113 9
= 0 23300
mulS 20 0
law 23302
refl 23252
law 23304
subst 23301 23252 23295 23303 23305
refl 23296
law 23307
subst 23299 23295 23252 23306 23308
+ 23292 0
+ 383 19823
= 23310 23311
+ 20123 0
+ 264 11
= 23313 23314
all 23315
spec 26 75 688
spec 23316 76 23317
spec 23312 20 23318
subst 23294 23296 23253 23309 23319
= 23289 12572
refl 23287
law 23322
subst 23321 74 77 688 23323
subst 23290 23291 23253 23320 23324
mulS 20 11
law 23326
subst 23286 23287 23253 23325 23327
= 23281 304
addS 8 0
law 23330
refl 23251
law 23332
subst 23329 22327 12 23331 23333
subst 23282 23283 23253 23328 23334
intro 23335
gen 23336
mp 23256 23280 23337
gen 23338
gen 23339
mp 81 23250 23340
intro 23341
* 185 8
= 23128 23343
imp 71 23344
all 23345
= 51 54
ind 71
= 19753 0
= 0 907
refl 54
law 23351
subst 23350 54 1 1920 23352
subst 23349 1 54 23353 23142
mp 23347 23348 23354
= 23171 0
= 23168 0
+ 70 8
* 9 20
= 0 23359
spec 68 0 688
spec 67 8 23361
refl 23343
law 23363
subst 23360 23343 23358 23362 23364
= 23168 45
refl 23166
law 23367
subst 23366 65 70 688 23368
subst 23357 23358 23343 23365 23369
subst 23356 23166 23343 23370 23174
intro 23371
gen 23372
mp 23346 23355 23373
gen 23374
mp 73 23342 23375
intro 23376
* 9 185
+ 23128 185
= 23378 23379
imp 67 23380
all 23381
+ 51 1
= 20615 23383
ind 67
= 20619 0
= 0 19754
add0 51
law 23388
refl 23383
law 23390
subst 23387 23383 51 23389 23391
subst 4998 51 23383 23392 23145
subst 23386 1 23383 23393 20623
mp 23384 23385 23394
* 160 9
= 23396 0
+ 21493 160
= 23398 0
+ 66 9
+ 75 8
+ 23401 160
= 23402 0
+ 66 8
s 23404
+ 23401 20
s 23406
= 23407 0
+ 23166 0
s 23409
+ 23168 8
s 23411
= 23412 0
+ 23166 185
+ 23168 9
= 23415 22329
refl 23414
law 23417
subst 23416 23166 23128 23177 23418
= 0 23415
addS 23166 0
law 23421
subst 23420 23414 23410 23422 23418
subst 23413 23414 23379 23419 23423
= 23407 185
+ 23401 0
+ 430 8
= 23426 23427
+ 20060 0
+ 450 8
= 23429 23430
all 23431
spec 32 65 688
spec 23432 0 23433
spec 23428 8 23434
refl 23405
law 23436
subst 23425 23404 23409 23435 23437
subst 23408 23410 23379 23424 23438
addS 66 8
law 23440
subst 23403 23405 23379 23439 23441
= 23398 22333
subst 23443 64 66 688 20759
subst 23399 23400 23379 23442 23444
mulS 9 0
law 23446
subst 23397 20757 23379 23445 23447
intro 23448
gen 23449
mp 23382 23395 23450
gen 23451
mp 69 23377 23452
intro 23453
* 57 185
= 23455 185
imp 62 23456
all 23457
ind 62
mul0 57
law 23460
mp 18794 23459 23461
* 57 9
= 23463 0
= 10738 0
s 2147
s 10220
= 23467 0
s 61
s 889
= 23470 185
refl 23469
law 23472
subst 23471 61 0 688 23473
= 23467 185
add0 61
law 23476
refl 23466
law 23478
subst 23475 2147 61 23477 23479
subst 23468 23469 185 23474 23480
addS 61 1
law 23482
subst 23465 23466 185 23481 23483
mulS 57 0
law 23485
subst 23464 10775 185 23484 23486
intro 23487
gen 23488
mp 23458 23462 23489
mp 63 23454 23490
intro 23491
* 8 57
= 23493 0
+ 51 0
+ 19753 8
= 23496 0
= 23496 16
refl 23495
law 23499
subst 23498 51 1 23142 23500
subst 23497 5 0 20069 23501
mulS 0 1
law 23503
subst 23494 23495 0 23502 23504
gen 23505
mp 60 23492 23506
intro 23507
* 1 185
= 23509 1
imp 55 23510
all 23511
* 1 1
= 23513 1
ind 55
mul0 1
law 23516
mp 23514 23515 23517
* 1 9
= 23519 0
= 10629 0
add0 54
law 23522
subst 23521 54 1 688 23523
mulS 1 0
law 23525
subst 23520 1790 1 23524 23526
intro 23527
gen 23528
mp 23512 23518 23529
mp 56 23508 23530
intro 23531
gen 23142
mp 53 23532 23533
intro 23534
= 114 28
imp 23536 21278
= 129 11
imp 23538 625
all 23539
spec 43 20 688
spec 23540 8 23541
spec 23537 0 23542
= 136 0
subst 12427 16 11 19796 688
subst 23544 45 11 23545 22474
mp 39 23543 23546
intro 23547
gen 23548
gen 23549
gen 23550
mp 50 23535 23551
intro 23552
+ 20 185
= 23554 22327
imp 23555 40
imp 41 23556
all 23557
= 2868 2
imp 23559 105
ind 41
subst 23106 2 0 3140 688
subst 281 2868 0 23562 22346
intro 23563
mp 23560 23561 23564
= 22427 12
inj 28 11
law 23567
+ 113 9
= 23569 0
subst 23570 22327 12 23331 688
= 0 23569
addS 20 0
law 23573
refl 23554
law 23575
subst 23572 23554 22427 23574 23576
subst 22430 23554 12 23571 23577
mp 23566 23568 23578
mp 39 688 23579
intro 23580
intro 23581
gen 23582
mp 23558 23565 23583
gen 23584
gen 23585
mp 44 23553 23586
intro 23587
+ 113 21
= 23589 0
+ 345 8
= 23591 0
+ 8573 0
+ 20 114
= 14005 23594
spec 22907 20 22908
spec 23595 0 23596
= 23591 16
spec 22442 8 22443
refl 22
law 23600
subst 23598 21 8573 23599 23601
subst 23592 23593 34 23597 23602
= 0 23591
+ 113 28
= 5058 23605
= 23037 22948
all 23607
spec 26 20 688
spec 23608 8 23609
spec 23606 0 23610
subst 23604 22 23 23611 23601
subst 23590 22 34 23603 23612
gen 23613
gen 23614
gen 23615
mp 38 23588 23616
intro 23617
+ 20 16
+ 136 20
= 0 23620
spec 23608 0 23609
spec 22906 8 23622
refl 29
law 23624
subst 23621 29 23619 23623 23625
= 23589 114
refl 23
law 23628
subst 23627 11 16 22353 23629
subst 23590 23619 29 23626 23630
subst 23592 23 29 23631 23611
gen 23632
gen 23633
gen 23634
mp 33 23618 23635
intro 23636
+ 21 185
+ 20 22327
= 23638 23639
imp 24 23640
all 23641
+ 11 1
+ 8 2
= 23643 23644
ind 24
+ 21 1
= 23647 0
= 21 28
= 0 2868
refl 2
law 23651
subst 23650 2 0 3140 23652
refl 11
law 23654
subst 23649 0 2 23653 23655
add0 11
law 23657
subst 23648 11 23644 23656 23658
mp 23645 23646 23659
+ 345 9
= 23661 0
s 22
s 23591
= 23664 0
s 23
s 23589
= 23667 0
+ 20 12
+ 113 23284
= 23670 114
= 0 22341
subst 23672 22327 12 23331 22400
refl 23669
law 23674
subst 23671 12 22327 23673 23675
= 0 23670
addS 20 11
law 23678
subst 23677 23669 23666 23679 23675
subst 23668 23669 23639 23676 23680
= 23664 185
refl 23663
law 23683
subst 23682 22 23 688 23684
subst 23665 23666 23639 23681 23685
addS 21 0
law 23687
subst 23662 23663 23639 23686 23688
intro 23689
gen 23690
mp 23642 23660 23691
gen 23692
gen 23693
mp 27 23637 23694
intro 23695
+ 185 8
= 22327 23697
imp 17 23698
all 23699
= 2 5
ind 17
= 0 2862
refl 5
law 23704
subst 23703 5 0 20069 23705
subst 23104 0 5 23706 3140
mp 23701 23702 23707
= 23284 0
s 16
+ 9 20
= 0 23711
spec 14 0 688
spec 13 8 23713
refl 23697
law 23715
subst 23712 23697 23710 23714 23716
= 23284 185
refl 12
law 23719
subst 23718 11 16 688 23720
subst 23709 23710 23697 23717 23721
subst 22342 12 23697 23722 23331
intro 23723
gen 23724
mp 23700 23708 23725
gen 23726
mp 19 23696 23727
intro 23728
+ 9 185
s 22327
= 23730 23731
imp 13 23732
all 23733
+ 185 1
= 23735 21228
ind 13
+ 9 1
= 23738 0
subst 22281 0 2 23653 22303
add0 185
law 23741
subst 23739 185 21228 23740 23742
mp 23736 23737 23743
+ 160 9
= 23745 0
s 10
s 8633
= 23748 0
s 12
s 23284
= 23751 185
refl 23750
law 23753
subst 23752 12 22327 23673 23754
= 23748 185
refl 23747
law 23757
subst 23756 10 12 688 23758
subst 23749 23750 23731 23755 23759
addS 9 0
law 23761
subst 23746 23747 23731 23760 23762
intro 23763
gen 23764
mp 23734 23744 23765
gen 23766
mp 15 23729 23767
intro 23768
+ 1 185
= 23770 185
imp 6 23771
all 23772
ind 6
mp 1288 23774 1871
+ 1 9
= 23776 0
= 4492 185
refl 4541
law 23779
subst 23778 5 0 688 23780
addS 1 0
law 23782
subst 23777 4541 185 23781 23783
intro 23784
gen 23785
mp 23773 23775 23786
mp 7 23769 23787
intro 23788
gen 3140
mp 4 23789 23790"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((((n0 + (Nat.succ (Nat.succ 0))) = 0) → (n2 = (Nat.succ 0))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n9 : Nat, (((((n0 + (Nat.succ (Nat.succ 0))) * n9) + n2) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n9 : Nat, (((n2 + n9) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((n2 + n3) = (n0 + (Nat.succ (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((n0 + (Nat.succ (Nat.succ 0))) + n9) = n2) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((n0 + (Nat.succ (Nat.succ 0))) = 0) → (n4 = (n3 + n1))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n9 : Nat, (((((n0 + (Nat.succ (Nat.succ 0))) * n9) + n4) = (n3 + n1)) → False)) → False) → False)) → False)) → False)) → False) → ((((((n0 + (Nat.succ (Nat.succ 0))) = 0) → (n5 = 0)) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n9 : Nat, (((((n0 + (Nat.succ (Nat.succ 0))) * n9) + n5) = 0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n9 : Nat, ((((n0 + (Nat.succ (Nat.succ 0))) + n9) = (Nat.succ 0)) → False)) → False) → (((n0 + (Nat.succ (Nat.succ 0))) + n6) = (Nat.succ 0))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((n0 + (Nat.succ (Nat.succ 0))) + n9) = (n3 + n1)) → False)) → False) → (((n0 + (Nat.succ (Nat.succ 0))) + n7) = (n3 + n1))) → ((((∀ n9 : Nat, ((((n3 + n1) + n9) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (n7 = 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((n0 + (Nat.succ (Nat.succ 0))) + n9) = 0) → False)) → False) → (((n0 + (Nat.succ (Nat.succ 0))) + n8) = 0)) → ((((∀ n9 : Nat, (((0 + n9) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (n8 = 0)) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n1) + n9) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n1) + n9) = n4) → False)) → False) → (n1 = n5)) → (((n1 = n5) → ((∀ n9 : Nat, ((((Nat.succ n1) + n9) = n4) → False)) → False)) → False)) → False)))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((n0 + (Nat.succ (Nat.succ 0))) = 0) → (n2 = (Nat.succ 0))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (n0 + (Nat.succ (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ n2) + n9) = (n0 + (Nat.succ (Nat.succ 0))))) ∧ (∃ n9 : Nat, ((((n0 + (Nat.succ (Nat.succ 0))) * n9) + n2) = (Nat.succ 0)))))) → ((((∃ n9 : Nat, ((n2 + n9) = (n0 + (Nat.succ (Nat.succ 0))))) → ((n2 + n3) = (n0 + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n9 : Nat, (((n0 + (Nat.succ (Nat.succ 0))) + n9) = n2)) → (n3 = 0))) → (((((n0 + (Nat.succ (Nat.succ 0))) = 0) → (n4 = (n3 + n1))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (n0 + (Nat.succ (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (n0 + (Nat.succ (Nat.succ 0))))) ∧ (∃ n9 : Nat, ((((n0 + (Nat.succ (Nat.succ 0))) * n9) + n4) = (n3 + n1)))))) → (((((n0 + (Nat.succ (Nat.succ 0))) = 0) → (n5 = 0)) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (n0 + (Nat.succ (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (n0 + (Nat.succ (Nat.succ 0))))) ∧ (∃ n9 : Nat, ((((n0 + (Nat.succ (Nat.succ 0))) * n9) + n5) = 0))))) → ((((∃ n9 : Nat, (((n0 + (Nat.succ (Nat.succ 0))) + n9) = (Nat.succ 0))) → (((n0 + (Nat.succ (Nat.succ 0))) + n6) = (Nat.succ 0))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (n0 + (Nat.succ (Nat.succ 0))))) → (n6 = 0))) → ((((∃ n9 : Nat, (((n0 + (Nat.succ (Nat.succ 0))) + n9) = (n3 + n1))) → (((n0 + (Nat.succ (Nat.succ 0))) + n7) = (n3 + n1))) ∧ ((∃ n9 : Nat, (((n3 + n1) + n9) = (n0 + (Nat.succ (Nat.succ 0))))) → (n7 = 0))) → ((((∃ n9 : Nat, (((n0 + (Nat.succ (Nat.succ 0))) + n9) = 0)) → (((n0 + (Nat.succ (Nat.succ 0))) + n8) = 0)) ∧ ((∃ n9 : Nat, ((0 + n9) = (n0 + (Nat.succ (Nat.succ 0))))) → (n8 = 0))) → ((∃ n9 : Nat, (((Nat.succ n1) + n9) = (n0 + (Nat.succ (Nat.succ 0))))) → (((∃ n9 : Nat, (((Nat.succ n1) + n9) = n4)) → (n1 = n5)) ∧ ((n1 = n5) → (∃ n9 : Nat, (((Nat.succ n1) + n9) = n4))))))))))))))))))))) :=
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
