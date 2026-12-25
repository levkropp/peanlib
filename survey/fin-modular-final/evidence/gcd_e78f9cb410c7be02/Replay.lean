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
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
v n2
+ 9 10
v n5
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
+ 9 12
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
= 15 45
imp 57 5
all 58
imp 59 5
+ 12 1
= 61 28
imp 60 62
+ 45 1
= 64 3
imp 65 5
all 66
imp 67 5
= 1 20
imp 68 69
imp 70 5
imp 63 71
imp 72 5
s 12
+ 74 1
= 75 3
imp 76 5
all 77
imp 78 5
s 0
+ 80 1
= 81 3
imp 82 5
all 83
imp 84 5
+ 10 1
= 86 12
imp 87 5
all 88
imp 89 5
= 2 12
imp 91 5
all 92
imp 93 5
imp 90 94
imp 94 90
imp 96 5
imp 95 97
imp 98 5
imp 85 99
imp 79 100
imp 73 101
imp 56 102
imp 25 103
all 104
all 105
all 106
all 107
all 108
all 109"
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
= 129 362
imp 528 95
all 529
imp 530 95
= 345 237
imp 531 532
+ 362 0
= 534 128
imp 535 95
all 536
imp 537 95
imp 538 293
+ 113 237
= 534 540
imp 541 95
all 542
imp 543 95
+ 237 0
+ 20 128
= 545 546
imp 544 547
+ 540 0
= 549 362
imp 550 95
all 551
imp 552 95
imp 553 183
s 540
+ 555 0
+ 362 362
= 556 557
imp 558 95
all 559
imp 560 95
imp 561 105
imp 544 562
= 114 362
imp 564 95
all 565
imp 566 95
= 28 540
imp 568 95
all 569
imp 570 95
= 11 540
imp 572 95
all 573
imp 574 95
= 556 362
imp 576 95
all 577
imp 578 95
= 8 546
imp 579 580
= 129 237
imp 582 95
all 583
imp 584 95
= 28 237
imp 586 95
all 587
imp 588 95
imp 585 589
imp 589 585
hyp
imp 544 95
= 236 362
imp 594 95
all 595
imp 596 95
+ 238 0
v n7
= 598 599
imp 600 95
all 601
imp 602 95
= 11 362
imp 604 95
all 605
imp 606 95
= 365 362
= 0 540
= 545 362
imp 610 95
all 611
imp 612 95
imp 609 613
imp 608 614
imp 607 615
imp 603 616
s 362
+ 618 0
v n8
= 619 620
imp 621 95
all 622
imp 623 95
= 11 599
imp 625 95
all 626
imp 627 95
+ 237 8
= 629 599
+ 8 362
= 0 631
= 534 599
imp 633 95
all 634
imp 635 95
imp 632 636
imp 630 637
imp 628 638
imp 624 639
all 640
v n9
= 259 642
imp 643 95
all 644
imp 645 95
= 11 620
imp 647 95
all 648
imp 649 95
= 21 620
+ 8 599
= 0 652
= 114 620
imp 654 95
all 655
imp 656 95
imp 653 657
imp 651 658
imp 650 659
imp 646 660
all 661
all 662
v n10
= 259 664
imp 665 95
all 666
imp 667 95
= 11 128
imp 669 95
all 670
imp 671 95
= 21 642
+ 8 113
= 0 674
= 114 128
imp 676 95
all 677
imp 678 95
imp 675 679
imp 673 680
imp 672 681
imp 668 682
all 683
all 684
all 685
= 21 128
imp 687 680
imp 672 688
imp 263 689
all 690
all 691
all 692
all 693
= 236 113
imp 695 95
all 696
imp 697 95
imp 698 95
= 598 8
imp 700 95
all 701
imp 702 95
imp 703 95
= 11 237
imp 705 95
all 706
imp 707 95
imp 704 708
spec 343 113 592
spec 709 20 710
+ 237 128
+ 712 345
+ 713 8
s 714
+ 715 0
= 716 714
imp 717 95
all 718
imp 719 95
+ 365 21
+ 721 0
spec 173 722 592
+ 258 8
+ 724 237
+ 725 546
+ 726 0
= 727 714
imp 728 95
all 729
imp 730 95
= 716 726
imp 732 95
all 733
imp 734 95
+ 363 365
+ 736 20
s 737
+ 738 0
+ 235 20
+ 740 362
+ 741 540
= 739 742
imp 743 95
all 744
imp 745 95
+ 742 0
= 747 8
imp 748 95
all 749
imp 750 95
= 739 8
imp 752 95
all 753
imp 754 95
imp 751 755
imp 746 756
+ 599 362
+ 758 712
+ 759 113
s 760
+ 761 0
= 762 20
imp 763 95
all 764
imp 765 95
= 762 8
imp 767 95
all 768
imp 769 95
imp 109 770
imp 766 771
all 772
+ 161 128
+ 774 674
s 722
spec 126 776 592
spec 773 775 777
spec 757 722 778
+ 776 1
= 780 775
spec 733 1 592
+ 715 1
= 783 0
* 57 8
* 57 20
* 57 113
* 57 128
+ 788 57
+ 787 789
+ 786 790
+ 785 791
+ 61 792
= 0 726
= 726 0
* 1 8
* 1 113
+ 797 789
+ 786 798
+ 796 799
+ 61 800
* 1 128
+ 802 1
+ 787 803
+ 355 804
+ 785 805
+ 54 806
+ 801 807
+ 800 806
= 809 792
+ 57 1
= 811 57
* 57 237
+ 813 57
+ 802 814
+ 787 815
+ 355 816
* 1 237
+ 818 1
+ 788 819
+ 797 820
+ 786 821
+ 817 822
+ 788 814
+ 787 824
+ 786 825
= 823 826
+ 61 817
+ 54 822
+ 828 829
+ 61 826
= 830 831
imp 827 832
imp 812 833
* 57 362
+ 835 57
+ 818 836
+ 788 837
+ 797 838
* 1 362
+ 840 1
+ 813 841
+ 802 842
+ 787 843
+ 839 844
= 845 8
+ 61 839
+ 54 844
+ 847 848
+ 61 8
= 849 850
imp 846 851
imp 812 852
all 853
= 811 20
* 57 599
+ 856 57
+ 840 857
+ 813 858
+ 802 859
* 1 599
+ 861 1
+ 835 862
+ 818 863
+ 788 864
+ 860 865
= 866 8
+ 61 860
+ 54 865
+ 868 869
= 870 372
imp 867 871
imp 855 872
all 873
all 874
* 57 620
+ 876 57
+ 861 877
+ 835 878
+ 818 879
+ 880 113
= 881 8
+ 61 880
+ 54 113
+ 883 884
= 885 372
imp 882 886
imp 855 887
all 888
all 889
all 890
+ 61 128
+ 892 884
= 893 372
imp 366 894
imp 855 895
all 896
all 897
all 898
all 899
+ 57 237
= 901 20
+ 892 370
= 903 372
imp 366 904
imp 902 905
all 906
all 907
all 908
all 909
all 910
spec 381 57 592
spec 911 1 912
spec 900 800 913
spec 891 806 914
spec 875 57 915
spec 854 792 916
spec 834 0 917
spec 3 57 592
mp 812 918 919
+ 799 805
= 921 791
+ 1 57
= 923 57
+ 816 821
= 925 825
+ 54 816
+ 61 821
+ 927 928
+ 61 825
= 929 930
imp 926 931
imp 924 932
+ 838 843
= 934 8
+ 54 838
+ 61 843
+ 936 937
= 938 850
imp 935 939
imp 924 940
all 941
= 923 20
+ 859 864
= 944 8
+ 54 859
+ 61 864
+ 946 947
= 948 372
imp 945 949
imp 943 950
all 951
all 952
+ 879 113
= 954 8
+ 54 879
+ 61 113
+ 956 957
= 958 372
imp 955 959
imp 943 960
all 961
all 962
all 963
+ 54 128
+ 965 957
= 966 372
imp 366 967
imp 943 968
all 969
all 970
all 971
all 972
+ 1 237
= 974 20
+ 965 370
= 976 372
imp 366 977
imp 975 978
all 979
all 980
all 981
all 982
all 983
spec 381 1 592
spec 984 57 985
spec 973 799 986
spec 964 805 987
spec 953 57 988
spec 942 791 989
spec 933 8 990
spec 6 57 592
mp 924 991 992
+ 798 804
= 994 790
+ 815 820
= 996 824
+ 61 815
+ 54 820
+ 998 999
+ 61 824
= 1000 1001
imp 997 1002
imp 812 1003
+ 837 842
= 1005 8
+ 61 837
+ 54 842
+ 1007 1008
= 1009 850
imp 1006 1010
imp 812 1011
all 1012
+ 858 863
= 1014 8
+ 61 858
+ 54 863
+ 1016 1017
= 1018 372
imp 1015 1019
imp 855 1020
all 1021
all 1022
+ 878 113
= 1024 8
+ 61 878
+ 1026 884
= 1027 372
imp 1025 1028
imp 855 1029
all 1030
all 1031
all 1032
spec 900 798 913
spec 1033 804 1034
spec 1023 57 1035
spec 1013 790 1036
spec 1004 20 1037
mp 812 1038 919
+ 789 803
= 1040 789
+ 814 819
= 1042 814
+ 54 814
+ 61 819
+ 1044 1045
+ 61 814
= 1046 1047
imp 1043 1048
imp 924 1049
+ 836 841
= 1051 8
+ 54 836
+ 61 841
+ 1053 1054
= 1055 850
imp 1052 1056
imp 924 1057
all 1058
+ 857 862
= 1060 8
+ 54 857
+ 61 862
+ 1062 1063
= 1064 372
imp 1061 1065
imp 943 1066
all 1067
all 1068
+ 877 113
= 1070 8
+ 54 877
+ 1072 957
= 1073 372
imp 1071 1074
imp 943 1075
all 1076
all 1077
all 1078
spec 973 789 986
spec 1079 803 1080
spec 1069 57 1081
spec 1059 789 1082
spec 1050 113 1083
mp 924 1084 992
+ 61 57
+ 54 1
+ 1086 1087
= 1088 1086
imp 812 1089
imp 812 1090
= 811 8
= 1088 850
imp 1092 1093
imp 812 1094
all 1095
= 1088 372
imp 1092 1097
imp 855 1098
all 1099
all 1100
+ 57 113
= 1102 8
+ 1086 884
= 1104 372
imp 1103 1105
imp 855 1106
all 1107
all 1108
all 1109
spec 900 57 913
spec 1110 1 1111
spec 1101 57 1112
spec 1096 57 1113
spec 1091 128 1114
mp 812 1115 919
mp 812 1116 919
mp 1041 1085 1117
mp 995 1039 1118
mp 922 993 1119
mp 810 920 1120
= 674 807
= 774 801
+ 785 817
= 725 1124
= 546 0
+ 1124 0
= 726 1127
imp 1126 1128
imp 1125 1129
= 741 8
= 540 0
= 742 11
imp 1132 1133
imp 1131 1134
all 1135
+ 238 113
+ 1137 599
= 1138 8
+ 1138 20
= 1140 11
imp 281 1141
imp 1139 1142
all 1143
all 1144
spec 351 774 592
spec 1145 674 1146
spec 1136 801 1147
spec 1130 807 1148
= 725 0
+ 802 57
+ 797 1151
+ 786 1152
+ 796 1153
+ 61 1154
+ 788 1
+ 797 1156
+ 355 1157
+ 796 1158
+ 54 1159
+ 1155 1160
+ 1154 1159
= 1162 800
+ 818 57
+ 802 1164
+ 787 1165
+ 355 1166
+ 813 1
+ 802 1168
+ 797 1169
+ 355 1170
+ 1167 1171
= 1172 817
+ 61 1167
+ 54 1171
+ 1174 1175
= 1176 828
imp 1173 1177
imp 812 1178
+ 840 57
+ 818 1180
+ 788 1181
+ 797 1182
+ 835 1
+ 818 1184
+ 802 1185
+ 797 1186
+ 1183 1187
= 1188 8
+ 61 1183
+ 54 1187
+ 1190 1191
= 1192 850
imp 1189 1193
imp 812 1194
all 1195
+ 861 57
+ 840 1197
+ 813 1198
+ 802 1199
+ 856 1
+ 840 1201
+ 818 1202
+ 802 1203
+ 1200 1204
= 1205 8
+ 61 1200
+ 54 1204
+ 1207 1208
= 1209 372
imp 1206 1210
imp 855 1211
all 1212
all 1213
* 1 620
+ 1215 57
+ 861 1216
+ 835 1217
+ 818 1218
+ 1219 113
= 1220 8
+ 61 1219
+ 1222 884
= 1223 372
imp 1221 1224
imp 855 1225
all 1226
all 1227
all 1228
spec 900 1154 913
spec 1229 1159 1230
spec 1214 57 1231
spec 1196 800 1232
spec 1179 0 1233
mp 812 1234 919
+ 1153 1158
= 1236 799
+ 1 1
= 1238 1
+ 1166 1170
= 1240 816
+ 54 1166
+ 54 1170
+ 1242 1243
= 1244 927
imp 1241 1245
imp 1239 1246
+ 1182 1186
= 1248 8
+ 54 1182
+ 54 1186
+ 1250 1251
+ 54 8
= 1252 1253
imp 1249 1254
imp 1239 1255
all 1256
= 1238 20
+ 1199 1203
= 1259 8
+ 54 1199
+ 54 1203
+ 1261 1262
= 1263 372
imp 1260 1264
imp 1258 1265
all 1266
all 1267
+ 1218 113
= 1269 8
+ 54 1218
+ 1271 884
= 1272 372
imp 1270 1273
imp 1258 1274
all 1275
all 1276
all 1277
+ 965 884
= 1279 372
imp 366 1280
imp 1258 1281
all 1282
all 1283
all 1284
all 1285
spec 984 1 985
spec 1286 1153 1287
spec 1278 1158 1288
spec 1268 1 1289
spec 1257 799 1290
spec 1247 8 1291
spec 3 1 592
mp 1239 1292 1293
+ 1152 1157
= 1295 798
+ 1165 1169
= 1297 815
+ 61 1165
+ 54 1169
+ 1299 1300
= 1301 998
imp 1298 1302
imp 812 1303
+ 1181 1185
= 1305 8
+ 61 1181
+ 54 1185
+ 1307 1308
= 1309 850
imp 1306 1310
imp 812 1311
all 1312
+ 1198 1202
= 1314 8
+ 61 1198
+ 54 1202
+ 1316 1317
= 1318 372
imp 1315 1319
imp 855 1320
all 1321
all 1322
+ 1217 113
= 1324 8
+ 61 1217
+ 1326 884
= 1327 372
imp 1325 1328
imp 855 1329
all 1330
all 1331
all 1332
spec 900 1152 913
spec 1333 1157 1334
spec 1323 57 1335
spec 1313 798 1336
spec 1304 20 1337
mp 812 1338 919
+ 1151 1156
= 1340 789
+ 1164 1168
= 1342 814
+ 54 1164
+ 54 1168
+ 1344 1345
= 1346 1044
imp 1343 1347
imp 1239 1348
+ 1180 1184
= 1350 8
+ 54 1180
+ 54 1184
+ 1352 1353
= 1354 1253
imp 1351 1355
imp 1239 1356
all 1357
+ 1197 1201
= 1359 8
+ 54 1197
+ 54 1201
+ 1361 1362
= 1363 372
imp 1360 1364
imp 1258 1365
all 1366
all 1367
+ 1216 113
= 1369 8
+ 54 1216
+ 1371 884
= 1372 372
imp 1370 1373
imp 1258 1374
all 1375
all 1376
all 1377
spec 1286 1151 1287
spec 1378 1156 1379
spec 1368 1 1380
spec 1358 789 1381
spec 1349 113 1382
mp 1239 1383 1293
+ 54 57
+ 61 1
+ 1385 1386
= 1387 1086
imp 812 1388
imp 924 1389
= 1387 850
imp 1092 1391
imp 924 1392
all 1393
= 1387 372
imp 1092 1395
imp 943 1396
all 1397
all 1398
+ 1385 957
= 1400 372
imp 1103 1401
imp 943 1402
all 1403
all 1404
all 1405
spec 973 57 986
spec 1406 1 1407
spec 1399 57 1408
spec 1394 57 1409
spec 1390 128 1410
mp 924 1411 992
mp 812 1412 919
mp 1341 1384 1413
mp 1296 1339 1414
mp 1237 1294 1415
mp 1163 1235 1416
= 128 1160
= 161 1155
+ 785 1167
= 724 1420
= 237 0
+ 1420 0
= 725 1423
imp 1422 1424
imp 1421 1425
= 740 8
= 362 0
= 741 11
imp 1428 1429
imp 1427 1430
all 1431
= 1137 8
+ 1137 20
= 1434 11
imp 281 1435
imp 1433 1436
all 1437
all 1438
spec 351 161 592
spec 1439 128 1440
spec 1432 1155 1441
spec 1426 1160 1442
= 724 0
+ 54 1154
+ 797 803
+ 355 1446
+ 796 1447
+ 61 1448
+ 1445 1449
+ 1154 1448
= 1451 1154
+ 802 819
+ 797 1453
+ 355 1454
+ 1167 1455
= 1456 1167
+ 54 1167
+ 61 1455
+ 1458 1459
= 1460 1174
imp 1457 1461
imp 924 1462
+ 818 841
+ 802 1464
+ 797 1465
+ 1183 1466
= 1467 8
+ 54 1183
+ 61 1466
+ 1469 1470
= 1471 850
imp 1468 1472
imp 924 1473
all 1474
+ 840 862
+ 818 1476
+ 802 1477
+ 1200 1478
= 1479 8
+ 54 1200
+ 61 1478
+ 1481 1482
= 1483 372
imp 1480 1484
imp 943 1485
all 1486
all 1487
+ 54 1219
+ 1489 957
= 1490 372
imp 1221 1491
imp 943 1492
all 1493
all 1494
all 1495
spec 973 1154 986
spec 1496 1448 1497
spec 1488 57 1498
spec 1475 1154 1499
spec 1463 0 1500
mp 924 1501 992
+ 1153 1447
= 1503 1153
+ 1166 1454
= 1505 1166
+ 54 1454
+ 1242 1507
= 1508 1242
imp 1506 1509
imp 1239 1510
+ 1182 1465
= 1512 8
+ 54 1465
+ 1250 1514
= 1515 1253
imp 1513 1516
imp 1239 1517
all 1518
+ 1199 1477
= 1520 8
+ 54 1477
+ 1261 1522
= 1523 372
imp 1521 1524
imp 1258 1525
all 1526
all 1527
spec 1278 1447 1288
spec 1528 1 1529
spec 1519 1153 1530
spec 1511 8 1531
mp 1239 1532 1293
+ 1152 1446
= 1534 1152
+ 1165 1453
= 1536 1165
+ 54 1453
+ 1299 1538
= 1539 1299
imp 1537 1540
imp 812 1541
+ 1181 1464
= 1543 8
+ 54 1464
+ 1307 1545
= 1546 850
imp 1544 1547
imp 812 1548
all 1549
+ 1198 1476
= 1551 8
+ 54 1476
+ 1316 1553
= 1554 372
imp 1552 1555
imp 855 1556
all 1557
all 1558
spec 1333 1446 1334
spec 1559 57 1560
spec 1550 1152 1561
spec 1542 20 1562
mp 812 1563 919
+ 1151 803
= 1565 1151
+ 1164 819
= 1567 1164
+ 54 819
+ 1344 1569
= 1570 1344
imp 1568 1571
imp 1239 1572
+ 1180 841
= 1574 8
+ 54 841
+ 1352 1576
= 1577 1253
imp 1575 1578
imp 1239 1579
all 1580
+ 1197 862
= 1582 8
+ 54 862
+ 1361 1584
= 1585 372
imp 1583 1586
imp 1258 1587
all 1588
all 1589
spec 1378 803 1379
spec 1590 1 1591
spec 1581 1151 1592
spec 1573 113 1593
mp 1239 1594 1293
+ 1385 1087
= 1596 1385
imp 812 1597
imp 1239 1598
= 1596 1253
imp 1092 1600
imp 1239 1601
all 1602
= 1596 372
imp 1092 1604
imp 1258 1605
all 1606
all 1607
+ 1385 884
= 1609 372
imp 1103 1610
imp 1258 1611
all 1612
all 1613
all 1614
spec 1286 57 1287
spec 1615 1 1616
spec 1608 1 1617
spec 1603 57 1618
spec 1599 128 1619
mp 1239 1620 1293
mp 812 1621 919
mp 1566 1595 1622
mp 1535 1564 1623
mp 1504 1533 1624
mp 1452 1502 1625
= 0 1449
= 160 1445
+ 796 1167
= 258 1629
+ 1629 0
= 724 1631
imp 105 1632
imp 1630 1633
= 235 8
= 740 11
imp 281 1636
imp 1635 1637
all 1638
= 238 8
+ 238 20
= 1641 11
imp 281 1642
imp 1640 1643
all 1644
all 1645
spec 351 160 592
spec 1646 0 1647
spec 1639 1445 1648
spec 1634 1449 1649
= 258 0
+ 57 20
= 1102 0
+ 355 1152
+ 796 1654
+ 54 1655
+ 786 1446
+ 796 1657
+ 54 1658
+ 1656 1659
+ 1655 1658
= 1661 1154
+ 797 1165
+ 355 1663
+ 787 1453
+ 355 1665
+ 1664 1666
= 1667 1167
+ 54 1664
+ 54 1666
+ 1669 1670
= 1671 1458
imp 1668 1672
imp 1239 1673
+ 802 1181
+ 797 1675
+ 788 1464
+ 797 1677
+ 1676 1678
= 1679 8
+ 54 1676
+ 54 1678
+ 1681 1682
= 1683 1253
imp 1680 1684
imp 1239 1685
all 1686
+ 818 1198
+ 802 1688
+ 813 1476
+ 802 1690
+ 1689 1691
= 1692 8
+ 54 1689
+ 54 1691
+ 1694 1695
= 1696 372
imp 1693 1697
imp 1258 1698
all 1699
all 1700
+ 840 1217
+ 818 1702
+ 1703 113
= 1704 8
+ 54 1703
+ 1706 884
= 1707 372
imp 1705 1708
imp 1258 1709
all 1710
all 1711
all 1712
spec 1286 1655 1287
spec 1713 1658 1714
spec 1701 1 1715
spec 1687 1154 1716
spec 1674 0 1717
mp 1239 1718 1293
+ 1654 1657
= 1720 1153
+ 1663 1665
= 1722 1166
+ 54 1663
+ 54 1665
+ 1724 1725
= 1726 1242
imp 1723 1727
imp 1239 1728
+ 1675 1677
= 1730 8
+ 54 1675
+ 54 1677
+ 1732 1733
= 1734 1253
imp 1731 1735
imp 1239 1736
all 1737
+ 1688 1690
= 1739 8
+ 54 1688
+ 54 1690
+ 1741 1742
= 1743 372
imp 1740 1744
imp 1258 1745
all 1746
all 1747
+ 1702 113
= 1749 8
+ 54 1702
+ 1751 884
= 1752 372
imp 1750 1753
imp 1258 1754
all 1755
all 1756
all 1757
spec 1286 1654 1287
spec 1758 1657 1759
spec 1748 1 1760
spec 1738 1153 1761
spec 1729 8 1762
mp 1239 1763 1293
+ 54 1165
+ 61 1453
+ 1765 1766
= 1767 1299
imp 1537 1768
imp 924 1769
+ 54 1181
+ 61 1464
+ 1771 1772
= 1773 850
imp 1544 1774
imp 924 1775
all 1776
+ 54 1198
+ 61 1476
+ 1778 1779
= 1780 372
imp 1552 1781
imp 943 1782
all 1783
all 1784
+ 54 1217
+ 1786 957
= 1787 372
imp 1325 1788
imp 943 1789
all 1790
all 1791
all 1792
spec 973 1152 986
spec 1793 1446 1794
spec 1785 57 1795
spec 1777 1152 1796
spec 1770 20 1797
mp 924 1798 992
mp 1535 1799 1623
mp 1721 1764 1800
mp 1662 1719 1801
= 20 1659
= 57 1656
+ 796 1664
= 57 1805
= 113 0
+ 1805 0
= 1102 1808
imp 1807 1809
imp 1806 1810
= 57 8
= 128 0
+ 57 128
= 1814 11
imp 1813 1815
imp 1812 1816
all 1817
= 1652 11
imp 281 1819
imp 1812 1820
all 1821
all 1822
spec 351 57 592
spec 1823 20 1824
spec 1818 1656 1825
spec 1811 1659 1826
= 57 1655
= 57 0
+ 796 0
= 57 1830
imp 1829 1831
spec 360 0 592
spec 359 57 1833
spec 1832 1655 1834
= 57 1654
= 57 356
imp 1829 1837
+ 797 0
= 8 1839
imp 105 1840
all 1841
spec 360 8 592
spec 1842 57 1843
spec 1838 1654 1844
= 57 1152
= 57 1839
imp 1829 1847
+ 802 0
= 8 1849
imp 105 1850
all 1851
spec 360 20 592
spec 1852 57 1853
spec 1848 1152 1854
= 57 1151
= 57 1849
imp 1829 1857
+ 818 0
= 8 1859
imp 105 1860
all 1861
spec 360 113 592
spec 1862 57 1863
spec 1858 1151 1864
= 57 57
= 57 1859
imp 1829 1867
+ 840 0
= 8 1869
imp 105 1870
all 1871
spec 360 128 592
spec 1872 57 1873
spec 1868 57 1874
refl 57
law 1876
mp 1866 1875 1877
mp 1856 1865 1878
mp 1846 1855 1879
mp 1836 1845 1880
mp 1828 1835 1881
mp 1804 1827 1882
+ 796 1666
= 0 1884
= 1884 0
+ 1 20
spec 6 20 592
+ 1 1658
+ 1 1666
= 1890 5
= 1666 0
+ 1 1657
+ 1 1665
= 1894 5
= 1665 0
+ 20 1
add0 20
law 1898
+ 20 1446
+ 113 1453
= 1901 114
= 1453 0
add0 1
law 1904
+ 1 803
+ 1 819
= 1907 5
= 819 0
= 819 2
spec 55 128 592
refl 803
law 1912
subst 1910 802 1 1911 1913
subst 1909 1238 1 1905 1914
refl 1906
law 1916
subst 1908 803 1 1915 1917
+ 0 819
= 1453 1919
spec 55 113 592
refl 1446
law 1922
subst 1920 797 1 1921 1923
subst 1903 1906 1238 1918 1924
subst 1903 1238 1 1905 1925
refl 1900
law 1927
subst 1902 1446 1 1926 1928
+ 0 1453
= 1665 1930
spec 62 20 592
refl 1657
law 1933
subst 1931 786 20 1932 1934
subst 1896 1900 1897 1929 1935
subst 1896 1897 20 1899 1936
refl 1893
law 1938
subst 1895 1657 20 1937 1939
+ 0 1665
= 1666 1941
spec 55 8 592
refl 1658
law 1944
subst 1942 796 1 1943 1945
subst 1892 1893 1887 1940 1946
subst 1892 1887 20 1888 1947
refl 1889
law 1949
subst 1891 1658 20 1948 1950
+ 0 1666
= 1884 1952
spec 55 0 592
refl 1659
law 1955
subst 1953 54 1 1954 1956
subst 1886 1889 1887 1951 1957
subst 1886 1887 20 1888 1958
subst 1885 1659 20 1959 1956
mp 1803 1883 1960
subst 1653 1660 1445 1802 1961
spec 353 20 592
subst 1651 1652 1445 1962 1963
mp 1628 1650 1964
+ 785 1455
= 0 1966
= 1966 0
add0 0
law 1969
+ 0 1448
+ 8 1455
= 1972 11
= 1455 0
+ 1 1447
+ 1 1454
= 1976 5
= 1454 0
+ 1 1446
+ 1 1453
= 1980 5
refl 1979
law 1982
subst 1981 1446 1 1926 1983
= 1454 1930
spec 55 20 592
refl 1447
law 1987
subst 1985 355 1 1986 1988
subst 1978 1979 1238 1984 1989
subst 1978 1238 1 1905 1990
refl 1975
law 1992
subst 1977 1447 1 1991 1993
+ 0 1454
= 1455 1995
refl 1448
law 1997
subst 1996 796 1 1943 1998
subst 1974 1975 1238 1994 1999
subst 1974 1238 1 1905 2000
refl 1971
law 2002
subst 1973 1448 1 2001 2003
+ 0 1455
= 1966 2005
spec 62 0 592
refl 1449
law 2008
subst 2006 61 0 2007 2009
subst 1968 1971 2 2004 2010
subst 1968 2 0 1970 2011
subst 1967 1449 0 2012 2009
mp 1627 1965 2013
subst 1444 1450 1155 1626 2014
mp 1419 1443 2015
+ 796 1171
= 0 2017
= 2017 0
+ 1 128
spec 6 128 592
+ 1 1159
+ 1 1171
= 2023 5
= 1171 0
+ 1 1158
+ 1 1170
= 2027 5
= 1170 0
+ 1 1157
+ 1 1169
= 2031 5
= 1169 0
+ 1 1156
+ 1 1168
= 2035 5
= 1168 0
+ 128 1
add0 128
law 2039
= 1168 2
spec 62 128 592
refl 1156
law 2043
subst 2041 788 128 2042 2044
subst 2037 2038 128 2040 2045
refl 2034
law 2047
subst 2036 1156 128 2046 2048
+ 0 1168
= 1169 2050
refl 1157
law 2052
subst 2051 797 1 1921 2053
subst 2033 2034 2020 2049 2054
subst 2033 2020 128 2021 2055
refl 2030
law 2057
subst 2032 1157 128 2056 2058
+ 0 1169
= 1170 2060
refl 1158
law 2062
subst 2061 355 1 1986 2063
subst 2029 2030 2020 2059 2064
subst 2029 2020 128 2021 2065
refl 2026
law 2067
subst 2028 1158 128 2066 2068
+ 0 1170
= 1171 2070
refl 1159
law 2072
subst 2071 796 1 1943 2073
subst 2025 2026 2020 2069 2074
subst 2025 2020 128 2021 2075
refl 2022
law 2077
subst 2024 1159 128 2076 2078
+ 0 1171
= 2017 2080
refl 1160
law 2082
subst 2081 54 1 1954 2083
subst 2019 2022 2020 2079 2084
subst 2019 2020 128 2021 2085
subst 2018 1160 128 2086 2083
mp 1418 2016 2087
subst 1150 1161 801 1417 2088
mp 1123 1149 2089
+ 785 1447
+ 54 2091
+ 796 805
+ 54 2093
+ 2092 2094
+ 2091 2093
= 2096 806
+ 786 1454
+ 355 821
+ 2098 2099
= 2100 822
+ 54 2098
+ 54 2099
+ 2102 2103
= 2104 829
imp 2101 2105
imp 1239 2106
+ 787 1465
+ 797 843
+ 2108 2109
= 2110 8
+ 54 2108
+ 54 2109
+ 2112 2113
= 2114 1253
imp 2111 2115
imp 1239 2116
all 2117
+ 788 1477
+ 802 864
+ 2119 2120
= 2121 8
+ 54 2119
+ 54 2120
+ 2123 2124
= 2125 372
imp 2122 2126
imp 1258 2127
all 2128
all 2129
+ 1215 1
+ 861 2131
+ 840 2132
+ 813 2133
+ 2134 113
= 2135 8
+ 54 2134
+ 2137 884
= 2138 372
imp 2136 2139
imp 1258 2140
all 2141
all 2142
all 2143
spec 1286 2091 1287
spec 2144 2093 2145
spec 2130 1 2146
spec 2118 806 2147
spec 2107 0 2148
mp 1239 2149 1293
+ 1447 805
= 2151 805
+ 1454 821
= 2153 821
+ 61 1454
+ 54 821
+ 2155 2156
= 2157 928
imp 2154 2158
imp 812 2159
+ 1465 843
= 2161 8
+ 61 1465
+ 54 843
+ 2163 2164
= 2165 850
imp 2162 2166
imp 812 2167
all 2168
+ 1477 864
= 2170 8
+ 61 1477
+ 54 864
+ 2172 2173
= 2174 372
imp 2171 2175
imp 855 2176
all 2177
all 2178
+ 2133 113
= 2180 8
+ 61 2133
+ 2182 884
= 2183 372
imp 2181 2184
imp 855 2185
all 2186
all 2187
all 2188
spec 900 1447 913
spec 2189 805 2190
spec 2179 57 2191
spec 2169 805 2192
spec 2160 8 2193
mp 812 2194 919
+ 1446 804
= 2196 804
+ 1453 820
= 2198 820
+ 1538 999
= 2200 999
imp 2199 2201
imp 1239 2202
+ 1464 842
= 2204 8
+ 1545 1008
= 2206 1253
imp 2205 2207
imp 1239 2208
all 2209
+ 1476 863
= 2211 8
+ 1553 1017
= 2213 372
imp 2212 2214
imp 1258 2215
all 2216
all 2217
+ 2132 113
= 2219 8
+ 54 2132
+ 2221 884
= 2222 372
imp 2220 2223
imp 1258 2224
all 2225
all 2226
all 2227
spec 1286 1446 1287
spec 2228 804 2229
spec 2218 1 2230
spec 2210 804 2231
spec 2203 20 2232
mp 1239 2233 1293
+ 803 803
= 2235 803
+ 819 819
= 2237 819
+ 1569 1045
= 2239 1045
imp 2238 2240
imp 924 2241
+ 841 841
= 2243 8
+ 1576 1054
= 2245 850
imp 2244 2246
imp 924 2247
all 2248
+ 862 862
= 2250 8
+ 1584 1063
= 2252 372
imp 2251 2253
imp 943 2254
all 2255
all 2256
+ 2131 113
= 2258 8
+ 54 2131
+ 2260 957
= 2261 372
imp 2259 2262
imp 943 2263
all 2264
all 2265
all 2266
spec 973 803 986
spec 2267 803 2268
spec 2257 57 2269
spec 2249 803 2270
spec 2242 113 2271
mp 924 2272 992
+ 1087 1087
= 2274 1087
imp 1239 2275
imp 1239 2276
= 1238 8
= 2274 1253
imp 2278 2279
imp 1239 2280
all 2281
= 2274 372
imp 2278 2283
imp 1258 2284
all 2285
all 2286
+ 1 113
= 2288 8
+ 1087 884
= 2290 372
imp 2289 2291
imp 1258 2292
all 2293
all 2294
all 2295
spec 1286 1 1287
spec 2296 1 2297
spec 2287 1 2298
spec 2282 1 2299
spec 2277 128 2300
mp 1239 2301 1293
mp 1239 2302 1293
mp 2236 2273 2303
mp 2197 2234 2304
mp 2152 2195 2305
mp 2097 2150 2306
= 113 2094
= 8 2092
+ 796 2098
= 20 2310
+ 2310 0
= 546 2312
imp 1813 2313
imp 2311 2314
= 540 11
imp 1422 2316
imp 280 2317
all 2318
= 128 8
= 134 11
imp 281 2321
imp 2320 2322
all 2323
all 2324
spec 351 8 592
spec 2325 113 2326
spec 2319 2092 2327
spec 2315 2094 2328
= 0 2310
= 2310 0
+ 1 8
spec 6 8 592
+ 1 2091
+ 1 2098
= 2335 5
= 2098 0
+ 8 1
add0 8
law 2339
+ 8 1447
+ 20 1454
= 2342 28
refl 2341
law 2344
subst 2343 1447 1 1991 2345
= 2098 1995
spec 62 8 592
refl 2091
law 2349
subst 2347 785 8 2348 2350
subst 2337 2341 2338 2346 2351
subst 2337 2338 8 2340 2352
refl 2334
law 2354
subst 2336 2091 8 2353 2355
+ 0 2098
= 2310 2357
refl 2092
law 2359
subst 2358 54 1 1954 2360
subst 2331 2334 2332 2356 2361
subst 2331 2332 8 2333 2362
subst 2330 2092 8 2363 2360
mp 2309 2329 2364
+ 796 2099
= 0 2366
= 2366 0
spec 6 113 592
+ 1 2093
+ 1 2099
= 2371 5
= 2099 0
+ 1 805
+ 1 821
= 2375 5
= 821 0
+ 1 804
+ 1 820
= 2379 5
= 820 0
+ 113 1
add0 113
law 2383
+ 113 803
+ 128 819
= 2386 129
refl 2385
law 2388
subst 2387 803 1 1915 2389
= 820 1919
spec 62 113 592
refl 804
law 2393
subst 2391 787 113 2392 2394
subst 2381 2385 2382 2390 2395
subst 2381 2382 113 2384 2396
refl 2378
law 2398
subst 2380 804 113 2397 2399
+ 0 820
= 821 2401
refl 805
law 2403
subst 2402 355 1 1986 2404
subst 2377 2378 2288 2400 2405
subst 2377 2288 113 2369 2406
refl 2374
law 2408
subst 2376 805 113 2407 2409
+ 0 821
= 2099 2411
refl 2093
law 2413
subst 2412 796 1 1943 2414
subst 2373 2374 2288 2410 2415
subst 2373 2288 113 2369 2416
refl 2370
law 2418
subst 2372 2093 113 2417 2419
+ 0 2099
= 2366 2421
refl 2094
law 2423
subst 2422 54 1 1954 2424
subst 2368 2370 2288 2420 2425
subst 2368 2288 113 2369 2426
subst 2367 2094 113 2427 2424
mp 2308 2365 2428
subst 1126 2095 807 2307 2429
mp 1122 2090 2430
subst 795 808 793 1121 2431
refl 775
law 2433
subst 794 775 793 2432 2434
+ 54 1448
+ 793 2436
+ 792 1448
= 2438 792
+ 826 1455
= 2440 826
+ 54 1455
+ 831 2442
= 2443 831
imp 2441 2444
imp 812 2445
+ 813 836
+ 788 2447
+ 787 2448
+ 2449 1466
= 2450 8
+ 61 2449
+ 54 1466
+ 2452 2453
= 2454 850
imp 2451 2455
imp 812 2456
all 2457
+ 835 857
+ 813 2459
+ 788 2460
+ 2461 1478
= 2462 8
+ 61 2461
+ 54 1478
+ 2464 2465
= 2466 372
imp 2463 2467
imp 855 2468
all 2469
all 2470
+ 856 877
+ 835 2472
+ 813 2473
+ 2474 113
= 2475 8
+ 61 2474
+ 2477 884
= 2478 372
imp 2476 2479
imp 855 2480
all 2481
all 2482
all 2483
spec 900 792 913
spec 2484 1448 2485
spec 2471 57 2486
spec 2458 792 2487
spec 2446 0 2488
mp 812 2489 919
+ 791 1447
= 2491 791
+ 825 1454
= 2493 825
+ 930 1507
= 2495 930
imp 2494 2496
imp 812 2497
+ 2448 1465
= 2499 8
+ 61 2448
+ 2501 1514
= 2502 850
imp 2500 2503
imp 812 2504
all 2505
+ 2460 1477
= 2507 8
+ 61 2460
+ 2509 1522
= 2510 372
imp 2508 2511
imp 855 2512
all 2513
all 2514
+ 2473 113
= 2516 8
+ 61 2473
+ 2518 884
= 2519 372
imp 2517 2520
imp 855 2521
all 2522
all 2523
all 2524
spec 900 791 913
spec 2525 1447 2526
spec 2515 57 2527
spec 2506 791 2528
spec 2498 8 2529
mp 812 2530 919
+ 790 1446
= 2532 790
+ 824 1453
= 2534 824
+ 1001 1538
= 2536 1001
imp 2535 2537
imp 812 2538
+ 2447 1464
= 2540 8
+ 61 2447
+ 2542 1545
= 2543 850
imp 2541 2544
imp 812 2545
all 2546
+ 2459 1476
= 2548 8
+ 61 2459
+ 2550 1553
= 2551 372
imp 2549 2552
imp 855 2553
all 2554
all 2555
+ 2472 113
= 2557 8
+ 61 2472
+ 2559 884
= 2560 372
imp 2558 2561
imp 855 2562
all 2563
all 2564
all 2565
spec 900 790 913
spec 2566 1446 2567
spec 2556 57 2568
spec 2547 790 2569
spec 2539 20 2570
mp 812 2571 919
+ 1047 1569
= 2573 1047
imp 1043 2574
imp 812 2575
+ 61 836
+ 2577 1576
= 2578 850
imp 1052 2579
imp 812 2580
all 2581
+ 61 857
+ 2583 1584
= 2584 372
imp 1061 2585
imp 855 2586
all 2587
all 2588
+ 61 877
+ 2590 884
= 2591 372
imp 1071 2592
imp 855 2593
all 2594
all 2595
all 2596
spec 900 789 913
spec 2597 803 2598
spec 2589 57 2599
spec 2582 789 2600
spec 2576 113 2601
mp 812 2602 919
mp 1041 2603 1117
mp 2533 2572 2604
mp 2492 2531 2605
mp 2439 2490 2606
= 1 2436
= 776 793
+ 785 826
= 715 2610
= 1 0
+ 2610 0
= 783 2613
imp 2612 2614
imp 2611 2615
= 738 8
+ 738 1
= 2618 11
imp 2612 2619
imp 2617 2620
all 2621
= 761 8
+ 761 20
= 2624 11
imp 281 2625
imp 2623 2626
all 2627
all 2628
spec 351 776 592
spec 2629 1 2630
spec 2622 793 2631
spec 2616 2436 2632
= 715 0
+ 57 722
+ 57 714
= 2636 0
+ 787 1156
+ 786 2638
+ 785 2639
+ 61 2640
+ 1656 2641
+ 1655 2640
= 2643 792
+ 788 1168
+ 787 2645
+ 786 2646
+ 1664 2647
= 2648 826
+ 61 2647
+ 1669 2650
= 2651 831
imp 2649 2652
imp 924 2653
+ 813 1184
+ 788 2655
+ 787 2656
+ 1676 2657
= 2658 8
+ 61 2657
+ 1681 2660
= 2661 850
imp 2659 2662
imp 924 2663
all 2664
+ 835 1201
+ 813 2666
+ 788 2667
+ 1689 2668
= 2669 8
+ 61 2668
+ 1694 2671
= 2672 372
imp 2670 2673
imp 943 2674
all 2675
all 2676
+ 1706 957
= 2678 372
imp 1705 2679
imp 943 2680
all 2681
all 2682
all 2683
spec 973 1655 986
spec 2684 2640 2685
spec 2677 57 2686
spec 2665 792 2687
spec 2654 0 2688
mp 924 2689 992
+ 1654 2639
= 2691 791
+ 1663 2646
= 2693 825
+ 61 2646
+ 1724 2695
= 2696 930
imp 2694 2697
imp 924 2698
+ 1675 2656
= 2700 8
+ 61 2656
+ 1732 2702
= 2703 850
imp 2701 2704
imp 924 2705
all 2706
+ 1688 2667
= 2708 8
+ 61 2667
+ 1741 2710
= 2711 372
imp 2709 2712
imp 943 2713
all 2714
all 2715
+ 1751 957
= 2717 372
imp 1750 2718
imp 943 2719
all 2720
all 2721
all 2722
spec 973 1654 986
spec 2723 2639 2724
spec 2716 57 2725
spec 2707 791 2726
spec 2699 8 2727
mp 924 2728 992
+ 1152 2638
= 2730 790
+ 1165 2645
= 2732 824
+ 61 2645
+ 1765 2734
= 2735 1001
imp 2733 2736
imp 924 2737
+ 1181 2655
= 2739 8
+ 61 2655
+ 1771 2741
= 2742 850
imp 2740 2743
imp 924 2744
all 2745
+ 1198 2666
= 2747 8
+ 61 2666
+ 1778 2749
= 2750 372
imp 2748 2751
imp 943 2752
all 2753
all 2754
spec 1793 2638 1794
spec 2755 57 2756
spec 2746 790 2757
spec 2738 20 2758
mp 924 2759 992
+ 61 1168
+ 1344 2761
= 2762 1047
imp 1343 2763
imp 924 2764
+ 61 1184
+ 1352 2766
= 2767 850
imp 1351 2768
imp 924 2769
all 2770
+ 61 1201
+ 1361 2772
= 2773 372
imp 1360 2774
imp 943 2775
all 2776
all 2777
+ 1371 957
= 2779 372
imp 1370 2780
imp 943 2781
all 2782
all 2783
all 2784
spec 973 1151 986
spec 2785 1156 2786
spec 2778 57 2787
spec 2771 789 2788
spec 2765 113 2789
mp 924 2790 992
mp 1341 2791 1413
mp 2731 2760 2792
mp 2692 2729 2793
mp 2644 2690 2794
= 722 2641
= 714 0
= 2636 1808
imp 2797 2798
imp 1806 2799
= 737 0
+ 57 737
= 2802 11
imp 2801 2803
imp 1812 2804
all 2805
spec 1823 722 1824
spec 2806 1656 2807
spec 2800 2641 2808
mp 1804 2809 1882
+ 54 2640
+ 2811 1449
+ 2640 1448
= 2813 2640
+ 2647 1455
= 2815 2647
+ 54 2647
+ 2817 1459
= 2818 2650
imp 2816 2819
imp 924 2820
+ 2657 1466
= 2822 8
+ 54 2657
+ 2824 1470
= 2825 850
imp 2823 2826
imp 924 2827
all 2828
+ 2668 1478
= 2830 8
+ 54 2668
+ 2832 1482
= 2833 372
imp 2831 2834
imp 943 2835
all 2836
all 2837
+ 876 1
+ 856 2839
+ 835 2840
+ 813 2841
+ 2842 113
= 2843 8
+ 54 2842
+ 2845 957
= 2846 372
imp 2844 2847
imp 943 2848
all 2849
all 2850
all 2851
spec 973 2640 986
spec 2852 1448 2853
spec 2838 57 2854
spec 2829 2640 2855
spec 2821 0 2856
mp 924 2857 992
+ 2639 1447
= 2859 2639
+ 2646 1454
= 2861 2646
+ 2695 1507
= 2863 2695
imp 2862 2864
imp 812 2865
+ 2656 1465
= 2867 8
+ 2702 1514
= 2869 850
imp 2868 2870
imp 812 2871
all 2872
+ 2667 1477
= 2874 8
+ 2710 1522
= 2876 372
imp 2875 2877
imp 855 2878
all 2879
all 2880
+ 2841 113
= 2882 8
+ 61 2841
+ 2884 884
= 2885 372
imp 2883 2886
imp 855 2887
all 2888
all 2889
all 2890
spec 900 2639 913
spec 2891 1447 2892
spec 2881 57 2893
spec 2873 2639 2894
spec 2866 8 2895
mp 812 2896 919
+ 2638 1446
= 2898 2638
+ 2645 1453
= 2900 2645
+ 2734 1538
= 2902 2734
imp 2901 2903
imp 812 2904
+ 2655 1464
= 2906 8
+ 2741 1545
= 2908 850
imp 2907 2909
imp 812 2910
all 2911
+ 2666 1476
= 2913 8
+ 2749 1553
= 2915 372
imp 2914 2916
imp 855 2917
all 2918
all 2919
+ 2840 113
= 2921 8
+ 61 2840
+ 2923 884
= 2924 372
imp 2922 2925
imp 855 2926
all 2927
all 2928
all 2929
spec 900 2638 913
spec 2930 1446 2931
spec 2920 57 2932
spec 2912 2638 2933
spec 2905 20 2934
mp 812 2935 919
+ 1156 803
= 2937 1156
+ 1168 819
= 2939 1168
+ 2761 1569
= 2941 2761
imp 2940 2942
imp 812 2943
+ 1184 841
= 2945 8
+ 2766 1576
= 2947 850
imp 2946 2948
imp 812 2949
all 2950
+ 1201 862
= 2952 8
+ 2772 1584
= 2954 372
imp 2953 2955
imp 855 2956
all 2957
all 2958
+ 2839 113
= 2960 8
+ 61 2839
+ 2962 884
= 2963 372
imp 2961 2964
imp 855 2965
all 2966
all 2967
all 2968
spec 900 1156 913
spec 2969 803 2970
spec 2959 57 2971
spec 2951 1156 2972
spec 2944 113 2973
mp 812 2974 919
+ 1386 1087
= 2976 1386
imp 1239 2977
imp 812 2978
= 2976 850
imp 2278 2980
imp 812 2981
all 2982
= 2976 372
imp 2278 2984
imp 855 2985
all 2986
all 2987
+ 1386 884
= 2989 372
imp 2289 2990
imp 855 2991
all 2992
all 2993
all 2994
spec 900 1 913
spec 2995 1 2996
spec 2988 57 2997
spec 2983 1 2998
spec 2979 128 2999
mp 812 3000 919
mp 1239 3001 1293
mp 2938 2975 3002
mp 2899 2936 3003
mp 2860 2897 3004
mp 2814 2858 3005
= 721 2811
+ 796 2647
= 713 3008
+ 3008 0
= 714 3010
imp 105 3011
imp 3009 3012
= 736 8
= 737 11
imp 281 3015
imp 3014 3016
all 3017
= 759 8
+ 759 20
= 3020 11
imp 281 3021
imp 3019 3022
all 3023
all 3024
spec 351 721 592
spec 3025 0 3026
spec 3018 2811 3027
spec 3013 1449 3028
= 713 0
+ 355 2638
+ 796 3031
+ 54 3032
+ 785 1657
+ 54 3034
+ 3033 3035
+ 3032 3034
= 3037 2640
+ 797 2645
+ 355 3039
+ 786 1665
+ 3040 3041
= 3042 2647
+ 54 3040
+ 54 3041
+ 3044 3045
= 3046 2817
imp 3043 3047
imp 1239 3048
+ 802 2655
+ 797 3050
+ 787 1677
+ 3051 3052
= 3053 8
+ 54 3051
+ 54 3052
+ 3055 3056
= 3057 1253
imp 3054 3058
imp 1239 3059
all 3060
+ 818 2666
+ 802 3062
+ 788 1690
+ 3063 3064
= 3065 8
+ 54 3063
+ 54 3064
+ 3067 3068
= 3069 372
imp 3066 3070
imp 1258 3071
all 3072
all 3073
+ 840 2840
+ 818 3075
+ 3076 113
= 3077 8
+ 54 3076
+ 3079 884
= 3080 372
imp 3078 3081
imp 1258 3082
all 3083
all 3084
all 3085
spec 1286 3032 1287
spec 3086 3034 3087
spec 3074 1 3088
spec 3061 2640 3089
spec 3049 0 3090
mp 1239 3091 1293
+ 3031 1657
= 3093 2639
+ 3039 1665
= 3095 2646
+ 54 3039
+ 61 1665
+ 3097 3098
= 3099 2695
imp 3096 3100
imp 924 3101
+ 3050 1677
= 3103 8
+ 54 3050
+ 61 1677
+ 3105 3106
= 3107 850
imp 3104 3108
imp 924 3109
all 3110
+ 3062 1690
= 3112 8
+ 54 3062
+ 61 1690
+ 3114 3115
= 3116 372
imp 3113 3117
imp 943 3118
all 3119
all 3120
+ 3075 113
= 3122 8
+ 54 3075
+ 3124 957
= 3125 372
imp 3123 3126
imp 943 3127
all 3128
all 3129
all 3130
spec 973 3031 986
spec 3131 1657 3132
spec 3121 57 3133
spec 3111 2639 3134
spec 3102 8 3135
mp 924 3136 992
+ 54 2645
+ 3138 1766
= 3139 2734
imp 2901 3140
imp 924 3141
+ 54 2655
+ 3143 1772
= 3144 850
imp 2907 3145
imp 924 3146
all 3147
+ 54 2666
+ 3149 1779
= 3150 372
imp 2914 3151
imp 943 3152
all 3153
all 3154
+ 54 2840
+ 3156 957
= 3157 372
imp 2922 3158
imp 943 3159
all 3160
all 3161
all 3162
spec 973 2638 986
spec 3163 1446 3164
spec 3155 57 3165
spec 3148 2638 3166
spec 3142 20 3167
mp 924 3168 992
mp 2899 3169 3003
mp 3094 3137 3170
mp 3038 3092 3171
= 21 3035
= 365 3033
+ 796 3040
= 712 3175
= 345 0
+ 3175 0
= 713 3178
imp 3177 3179
imp 3176 3180
= 363 8
= 365 0
= 736 11
imp 3183 3184
imp 3182 3185
all 3186
= 758 8
+ 758 20
= 3189 11
imp 281 3190
imp 3188 3191
all 3192
all 3193
spec 351 365 592
spec 3194 21 3195
spec 3187 3033 3196
spec 3181 3035 3197
= 712 0
+ 1160 2094
+ 1159 2093
= 3201 3032
+ 1171 2099
= 3203 3040
+ 1175 2103
= 3205 3044
imp 3204 3206
imp 1239 3207
+ 1187 2109
= 3209 8
+ 1191 2113
= 3211 1253
imp 3210 3212
imp 1239 3213
all 3214
+ 1204 2120
= 3216 8
+ 1208 2124
= 3218 372
imp 3217 3219
imp 1258 3220
all 3221
all 3222
+ 861 2839
+ 840 3224
+ 818 3225
+ 3226 113
= 3227 8
+ 54 3226
+ 3229 884
= 3230 372
imp 3228 3231
imp 1258 3232
all 3233
all 3234
all 3235
spec 1286 1159 1287
spec 3236 2093 3237
spec 3223 1 3238
spec 3215 3032 3239
spec 3208 0 3240
mp 1239 3241 1293
+ 1158 805
= 3243 3031
+ 1170 821
= 3245 3039
+ 1243 2156
= 3247 3097
imp 3246 3248
imp 1239 3249
+ 1186 843
= 3251 8
+ 1251 2164
= 3253 1253
imp 3252 3254
imp 1239 3255
all 3256
+ 1203 864
= 3258 8
+ 1262 2173
= 3260 372
imp 3259 3261
imp 1258 3262
all 3263
all 3264
+ 3225 113
= 3266 8
+ 54 3225
+ 3268 884
= 3269 372
imp 3267 3270
imp 1258 3271
all 3272
all 3273
all 3274
spec 1286 1158 1287
spec 3275 805 3276
spec 3265 1 3277
spec 3257 3031 3278
spec 3250 8 3279
mp 1239 3280 1293
+ 1157 804
= 3282 2638
+ 1169 820
= 3284 2645
+ 1300 999
= 3286 3138
imp 3285 3287
imp 1239 3288
+ 1185 842
= 3290 8
+ 1308 1008
= 3292 1253
imp 3291 3293
imp 1239 3294
all 3295
+ 1202 863
= 3297 8
+ 1317 1017
= 3299 372
imp 3298 3300
imp 1258 3301
all 3302
all 3303
+ 3224 113
= 3305 8
+ 54 3224
+ 3307 884
= 3308 372
imp 3306 3309
imp 1258 3310
all 3311
all 3312
all 3313
spec 1286 1157 1287
spec 3314 804 3315
spec 3304 1 3316
spec 3296 2638 3317
spec 3289 20 3318
mp 1239 3319 1293
+ 1345 1045
= 3321 2761
imp 2940 3322
imp 924 3323
+ 1353 1054
= 3325 850
imp 2946 3326
imp 924 3327
all 3328
+ 1362 1063
= 3330 372
imp 2953 3331
imp 943 3332
all 3333
all 3334
+ 54 2839
+ 3336 957
= 3337 372
imp 2961 3338
imp 943 3339
all 3340
all 3341
all 3342
spec 973 1156 986
spec 3343 803 3344
spec 3335 57 3345
spec 3329 1156 3346
spec 3324 113 3347
mp 924 3348 992
mp 2938 3349 3002
mp 3283 3320 3350
mp 3244 3281 3351
mp 3202 3242 3352
= 237 2017
+ 2017 0
= 712 3355
imp 1813 3356
imp 3354 3357
= 362 8
= 363 11
imp 1422 3360
imp 3359 3361
all 3362
= 599 8
+ 599 20
= 3365 11
imp 281 3366
imp 3364 3367
all 3368
all 3369
spec 351 128 592
spec 3370 113 3371
spec 3363 1160 3372
spec 3358 2094 3373
mp 1418 3374 2087
mp 2308 3375 2428
subst 3199 3200 3033 3353 3376
mp 3174 3198 3377
+ 1659 2092
+ 1658 2091
= 3380 3034
+ 1666 2098
= 3382 3041
+ 1670 2102
= 3384 3045
imp 3383 3385
imp 1239 3386
+ 1678 2108
= 3388 8
+ 1682 2112
= 3390 1253
imp 3389 3391
imp 1239 3392
all 3393
+ 1691 2119
= 3395 8
+ 1695 2123
= 3397 372
imp 3396 3398
imp 1258 3399
all 3400
all 3401
+ 835 2132
+ 818 3403
+ 3404 113
= 3405 8
+ 54 3404
+ 3407 884
= 3408 372
imp 3406 3409
imp 1258 3410
all 3411
all 3412
all 3413
spec 1286 1658 1287
spec 3414 2091 3415
spec 3402 1 3416
spec 3394 3034 3417
spec 3387 0 3418
mp 1239 3419 1293
+ 1657 1447
= 3421 1657
+ 1665 1454
= 3423 1665
+ 1725 2155
= 3425 3098
imp 3424 3426
imp 924 3427
+ 1677 1465
= 3429 8
+ 1733 2163
= 3431 850
imp 3430 3432
imp 924 3433
all 3434
+ 1690 1477
= 3436 8
+ 1742 2172
= 3438 372
imp 3437 3439
imp 943 3440
all 3441
all 3442
+ 3403 113
= 3444 8
+ 54 3403
+ 3446 957
= 3447 372
imp 3445 3448
imp 943 3449
all 3450
all 3451
all 3452
spec 973 1657 986
spec 3453 1447 3454
spec 3443 57 3455
spec 3435 1657 3456
spec 3428 8 3457
mp 924 3458 992
+ 1446 1446
= 3460 1446
+ 1453 1453
= 3462 1453
+ 1766 1538
= 3464 1766
imp 3463 3465
imp 812 3466
+ 1464 1464
= 3468 8
+ 1772 1545
= 3470 850
imp 3469 3471
imp 812 3472
all 3473
+ 1476 1476
= 3475 8
+ 1779 1553
= 3477 372
imp 3476 3478
imp 855 3479
all 3480
all 3481
+ 61 2132
+ 3483 884
= 3484 372
imp 2220 3485
imp 855 3486
all 3487
all 3488
all 3489
spec 900 1446 913
spec 3490 1446 3491
spec 3482 57 3492
spec 3474 1446 3493
spec 3467 20 3494
mp 812 3495 919
+ 1569 1569
= 3497 1569
imp 2238 3498
imp 1239 3499
+ 1576 1576
= 3501 1253
imp 2244 3502
imp 1239 3503
all 3504
+ 1584 1584
= 3506 372
imp 2251 3507
imp 1258 3508
all 3509
all 3510
+ 2260 884
= 3512 372
imp 2259 3513
imp 1258 3514
all 3515
all 3516
all 3517
spec 1286 803 1287
spec 3518 803 3519
spec 3511 1 3520
spec 3505 803 3521
spec 3500 113 3522
mp 1239 3523 1293
mp 2236 3524 2303
mp 3461 3496 3525
mp 3422 3459 3526
mp 3381 3420 3527
= 113 1884
+ 1884 0
= 345 3530
imp 281 3531
imp 3529 3532
= 365 11
imp 1807 3534
imp 2320 3535
all 3536
= 237 8
+ 237 20
= 3539 11
imp 281 3540
imp 3538 3541
all 3542
all 3543
spec 351 20 592
spec 3544 8 3545
spec 3537 1659 3546
spec 3533 2092 3547
mp 1803 3548 1960
mp 2309 3549 2364
subst 3177 3379 3035 3528 3550
mp 3173 3378 3551
subst 3030 3036 2811 3172 3552
mp 3007 3029 3553
mp 1627 3554 2013
subst 2797 2812 2641 3006 3555
mp 2796 2810 3556
subst 2637 2642 793 2795 3557
spec 353 722 592
subst 2634 2635 793 3558 3559
mp 2609 2633 3560
= 1 1448
= 1 1830
imp 2612 3563
spec 359 1 1833
spec 3564 1448 3565
= 1 1447
= 1 356
imp 2612 3568
spec 1842 1 1843
spec 3569 1447 3570
= 1 1446
= 1 1839
imp 2612 3573
spec 1852 1 1853
spec 3574 1446 3575
= 1 803
= 1 1849
imp 2612 3578
spec 1862 1 1863
spec 3579 803 3580
= 1 1
= 1 1859
imp 2612 3583
spec 1872 1 1873
spec 3584 1 3585
refl 1
law 3587
mp 3582 3586 3588
mp 3577 3581 3589
mp 3572 3576 3590
mp 3567 3571 3591
mp 3562 3566 3592
mp 2608 3561 3593
subst 784 2437 793 2607 3594
subst 784 793 775 2435 3595
mp 781 782 3596
intro 3597
mp 735 779 3598
+ 546 0
= 3600 8
imp 3601 95
all 3602
imp 3603 95
+ 725 0
= 3605 713
imp 3606 95
all 3607
imp 3608 95
+ 741 0
= 3610 736
imp 3611 95
all 3612
imp 3613 95
= 549 8
imp 3615 95
all 3616
imp 3617 95
+ 736 8
= 747 3619
imp 3620 95
all 3621
imp 3622 95
imp 3618 3623
imp 3614 3624
+ 1138 0
= 3626 759
imp 3627 95
all 3628
imp 3629 95
+ 1140 0
+ 759 8
= 3631 3632
imp 3633 95
all 3634
imp 3635 95
imp 109 3636
imp 3630 3637
all 3638
+ 618 128
+ 3640 620
+ 3641 0
= 3642 113
imp 3643 95
all 3644
imp 3645 95
+ 3641 20
+ 3647 0
= 3648 136
imp 3649 95
all 3650
imp 3651 95
imp 109 3652
imp 3646 3653
all 3654
all 3655
spec 145 774 592
spec 3656 721 3657
spec 3639 674 3658
spec 3625 0 3659
= 545 345
imp 3661 95
all 3662
imp 3663 95
+ 724 0
= 3665 712
imp 3666 95
all 3667
imp 3668 95
+ 740 0
= 3670 363
imp 3671 95
all 3672
imp 3673 95
= 534 8
imp 3675 95
all 3676
imp 3677 95
+ 363 8
= 3610 3679
imp 3680 95
all 3681
imp 3682 95
imp 3678 3683
imp 3674 3684
+ 1137 0
= 3686 758
imp 3687 95
all 3688
imp 3689 95
+ 1434 0
+ 758 8
= 3691 3692
imp 3693 95
all 3694
imp 3695 95
imp 109 3696
imp 3690 3697
all 3698
+ 3640 0
= 3700 113
imp 3701 95
all 3702
imp 3703 95
+ 3640 20
+ 3705 0
= 3706 136
imp 3707 95
all 3708
imp 3709 95
imp 109 3710
imp 3704 3711
all 3712
all 3713
spec 145 161 592
spec 3714 365 3715
spec 3699 128 3716
spec 3685 21 3717
+ 362 8
= 3670 3719
imp 3720 95
all 3721
imp 3722 95
imp 109 3723
imp 597 3724
+ 1641 0
+ 599 8
= 3726 3727
imp 3728 95
all 3729
imp 3730 95
imp 109 3731
imp 603 3732
all 3733
= 619 113
imp 3735 95
all 3736
imp 3737 95
+ 618 20
+ 3739 0
= 3740 136
imp 3741 95
all 3742
imp 3743 95
imp 109 3744
imp 3738 3745
all 3746
all 3747
spec 145 160 592
spec 3748 128 3749
spec 3734 0 3750
spec 3725 113 3751
mp 263 3752 592
mp 672 3753 592
mp 3669 3718 3754
= 128 21
imp 1422 3678
spec 111 128 592
spec 3757 21 3758
= 0 345
refl 21
law 3761
subst 3760 21 128 592 3762
mp 3756 3759 3763
mp 3664 3755 3764
mp 3609 3660 3765
= 674 0
imp 1126 3618
spec 111 674 592
spec 3768 0 3769
= 0 8
refl 0
law 3772
subst 3771 0 674 592 3773
mp 3767 3770 3774
mp 3604 3766 3775
mp 731 3599 3776
mp 720 723 3777
intro 3778
mp 699 711 3779
intro 3780
intro 3781
intro 3782
intro 3783
gen 3784
gen 3785
gen 3786
gen 3787
gen 3788
spec 694 237 3789
spec 686 128 3790
spec 663 113 3791
spec 641 20 3792
spec 617 8 3793
mp 597 3794 592
mp 589 3795 592
mp 532 3796 592
mp 580 3797 592
intro 3798
mp 579 592 592
mp 580 3799 3800
intro 3801
s 631
+ 3803 0
= 3804 599
imp 3805 95
all 3806
imp 3807 95
+ 631 0
= 3809 599
imp 3810 95
all 3811
imp 3812 95
imp 3808 3813
+ 8 20
s 3815
+ 3816 0
= 3817 620
imp 3818 95
all 3819
imp 3820 95
+ 3815 0
= 3822 620
imp 3823 95
all 3824
imp 3825 95
imp 3821 3826
all 3827
= 3817 113
imp 3829 95
all 3830
imp 3831 95
= 3822 113
imp 3833 95
all 3834
imp 3835 95
imp 3832 3836
all 3837
all 3838
= 259 3815
imp 3840 95
all 3841
imp 3842 95
imp 3843 95
= 236 8
imp 3845 95
all 3846
imp 3847 95
imp 3848 95
imp 3849 672
spec 343 20 592
spec 3850 16 3851
+ 113 3815
s 3853
+ 3854 0
= 3855 3853
imp 3856 95
all 3857
imp 3858 95
+ 20 16
spec 173 3860 592
+ 3816 258
+ 3862 0
= 3863 3853
imp 3864 95
all 3865
imp 3866 95
= 3855 3862
imp 3868 95
all 3869
imp 3870 95
+ 20 113
+ 128 3872
s 3873
+ 3874 0
s 3872
+ 3876 235
= 3875 3877
imp 3878 95
all 3879
imp 3880 95
+ 3877 0
= 3882 8
imp 3883 95
all 3884
imp 3885 95
= 3875 8
imp 3887 95
all 3888
imp 3889 95
imp 3886 3890
imp 3881 3891
+ 113 128
+ 237 3893
s 3894
+ 3895 0
= 3896 20
imp 3897 95
all 3898
imp 3899 95
= 3896 8
imp 3901 95
all 3902
imp 3903 95
imp 109 3904
imp 3900 3905
all 3906
s 16
+ 3908 160
s 3860
spec 126 3910 592
spec 3907 3909 3911
spec 3892 3860 3912
+ 3910 57
= 3914 3909
spec 3869 57 592
+ 3854 57
= 3917 0
s 57
+ 786 3919
+ 785 3920
+ 61 3921
= 0 3862
= 3862 0
+ 355 57
+ 785 3925
+ 61 3926
+ 786 57
+ 796 3928
+ 54 3929
+ 3927 3930
+ 3926 3929
= 3932 3921
+ 797 57
+ 786 3934
+ 787 57
+ 355 3936
+ 3935 3937
+ 787 3919
+ 786 3939
= 3938 3940
+ 61 3935
+ 54 3937
+ 3942 3943
+ 61 3940
= 3944 3945
imp 3941 3946
imp 812 3947
+ 787 1151
+ 3949 798
= 3950 8
+ 61 3949
+ 54 798
+ 3952 3953
= 3954 850
imp 3951 3955
imp 812 3956
all 3957
+ 788 1164
+ 3959 815
= 3960 8
+ 61 3959
+ 54 815
+ 3962 3963
= 3964 372
imp 3961 3965
imp 855 3966
all 3967
all 3968
+ 813 1180
+ 3970 113
= 3971 8
+ 61 3970
+ 3973 884
= 3974 372
imp 3972 3975
imp 855 3976
all 3977
all 3978
all 3979
spec 900 3926 913
spec 3980 3929 3981
spec 3969 57 3982
spec 3958 3921 3983
spec 3948 0 3984
mp 812 3985 919
+ 3925 3928
= 3987 3920
+ 3934 3936
= 3989 3939
+ 61 3934
+ 54 3936
+ 3991 3992
+ 61 3939
= 3993 3994
imp 3990 3995
imp 812 3996
+ 1151 789
= 3998 8
+ 61 1151
+ 54 789
+ 4000 4001
= 4002 850
imp 3999 4003
imp 812 4004
all 4005
+ 1164 814
= 4007 8
+ 61 1164
+ 4009 1044
= 4010 372
imp 4008 4011
imp 855 4012
all 4013
all 4014
+ 1180 113
= 4016 8
+ 61 1180
+ 4018 884
= 4019 372
imp 4017 4020
imp 855 4021
all 4022
all 4023
all 4024
spec 900 3925 913
spec 4025 3928 4026
spec 4015 57 4027
spec 4006 3920 4028
spec 3997 8 4029
mp 812 4030 919
+ 57 57
= 4032 3919
+ 1385 1086
+ 61 3919
= 4034 4035
imp 4033 4036
imp 924 4037
= 4032 8
= 4034 850
imp 4039 4040
imp 924 4041
all 4042
= 4034 372
imp 4039 4044
imp 943 4045
all 4046
all 4047
spec 1406 57 1407
spec 4048 57 4049
spec 4043 3919 4050
spec 4038 20 4051
mp 924 4052 992
= 4032 0
s 811
= 4055 185
refl 4055
law 4057
subst 4056 811 57 919 4058
addS 57 1
law 4060
subst 4054 4055 3919 4059 4061
mp 4033 4053 4062
mp 3988 4031 4063
mp 3933 3986 4064
= 160 3930
= 3908 3927
+ 785 3935
= 3816 4068
+ 4068 0
= 3862 4070
imp 1651 4071
imp 4069 4072
= 3876 8
= 235 0
= 3877 11
imp 4075 4076
imp 4074 4077
all 4078
s 3893
= 4080 8
+ 4080 20
= 4082 11
imp 281 4083
imp 4081 4084
all 4085
all 4086
spec 351 3908 592
spec 4087 160 4088
spec 4079 3927 4089
spec 4073 3930 4090
= 3816 0
+ 57 16
+ 57 3815
= 4094 0
+ 796 3925
+ 54 4096
+ 355 1
+ 785 4098
+ 61 4099
+ 4097 4100
+ 4096 4099
= 4102 3926
+ 355 3934
+ 797 1
+ 786 4105
+ 4104 4106
= 4107 3935
+ 54 4104
+ 61 4106
+ 4109 4110
= 4111 3942
imp 4108 4112
imp 924 4113
+ 1152 804
= 4115 8
+ 54 1152
+ 61 804
+ 4117 4118
= 4119 850
imp 4116 4120
imp 924 4121
all 4122
+ 1165 820
= 4124 8
+ 61 820
+ 1765 4126
= 4127 372
imp 4125 4128
imp 943 4129
all 4130
all 4131
+ 1181 113
= 4133 8
+ 1771 957
= 4135 372
imp 4134 4136
imp 943 4137
all 4138
all 4139
all 4140
spec 973 4096 986
spec 4141 4099 4142
spec 4132 57 4143
spec 4123 3926 4144
spec 4114 0 4145
mp 924 4146 992
+ 3925 4098
= 4148 3925
+ 3934 4105
= 4150 3934
+ 54 3934
+ 61 4105
+ 4152 4153
= 4154 3991
imp 4151 4155
imp 924 4156
= 1565 8
+ 54 1151
+ 61 803
+ 4159 4160
= 4161 850
imp 4158 4162
imp 924 4163
all 4164
= 1567 8
+ 1344 1045
= 4167 372
imp 4166 4168
imp 943 4169
all 4170
all 4171
+ 1352 957
= 4173 372
imp 4017 4174
imp 943 4175
all 4176
all 4177
all 4178
spec 973 3925 986
spec 4179 4098 4180
spec 4172 57 4181
spec 4165 3925 4182
spec 4157 8 4183
mp 924 4184 992
spec 1599 20 1619
mp 1239 4186 1293
mp 812 4187 919
mp 4149 4185 4188
mp 4103 4147 4189
= 16 4100
= 57 4097
+ 796 4104
= 57 4193
= 3815 0
+ 4193 0
= 4094 4196
imp 4195 4197
imp 4194 4198
= 3872 0
+ 57 3872
= 4201 11
imp 4200 4202
imp 1812 4203
all 4204
spec 1823 16 1824
spec 4205 4097 4206
spec 4199 4100 4207
= 57 4096
spec 1832 4096 1834
= 57 3925
spec 1838 3925 1844
spec 1848 57 1854
mp 1866 4213 1877
mp 4211 4212 4214
mp 4209 4210 4215
mp 4192 4208 4216
+ 796 4098
+ 61 4218
+ 54 4099
+ 4219 4220
+ 4218 4099
= 4222 4099
+ 355 4105
+ 4224 4106
= 4225 4106
+ 61 4224
+ 54 4106
+ 4227 4228
= 4229 4110
imp 4226 4230
imp 812 4231
= 2196 8
+ 61 1446
+ 54 804
+ 4234 4235
= 4236 850
imp 4233 4237
imp 812 4238
all 4239
= 2198 8
+ 1766 999
= 4242 372
imp 4241 4243
imp 855 4244
all 4245
all 4246
+ 1464 113
= 4248 8
+ 1772 884
= 4250 372
imp 4249 4251
imp 855 4252
all 4253
all 4254
all 4255
spec 900 4218 913
spec 4256 4099 4257
spec 4247 57 4258
spec 4240 4099 4259
spec 4232 0 4260
mp 812 4261 919
+ 4098 4098
= 4263 4098
+ 4105 4105
= 4265 4105
+ 54 4105
+ 4267 4153
= 4268 4153
imp 4266 4269
imp 924 4270
= 2235 8
+ 54 803
+ 4273 4160
= 4274 850
imp 4272 4275
imp 924 4276
all 4277
= 2237 8
= 2239 372
imp 4279 4280
imp 943 4281
all 4282
all 4283
+ 841 113
= 4285 8
+ 1576 957
= 4287 372
imp 4286 4288
imp 943 4289
all 4290
all 4291
all 4292
spec 973 4098 986
spec 4293 4098 4294
spec 4284 57 4295
spec 4278 4098 4296
spec 4271 8 4297
mp 924 4298 992
spec 2277 20 2300
mp 1239 4300 1293
mp 1239 4301 1293
mp 4264 4299 4302
mp 4223 4262 4303
= 8 4220
= 0 4219
+ 785 4224
= 8 4307
+ 4307 0
= 3815 4309
imp 281 4310
imp 4308 4311
= 3872 11
imp 1807 4313
imp 40 4314
all 4315
spec 351 0 592
spec 350 8 4317
spec 4316 4219 4318
spec 4312 4220 4319
= 0 4307
= 4307 0
+ 0 4218
+ 8 4224
= 4324 11
= 4224 0
+ 1 4098
+ 1 4105
= 4328 5
= 4105 0
= 4105 2
refl 4098
law 4332
subst 4331 355 1 1986 4333
subst 4330 1238 1 1905 4334
refl 4327
law 4336
subst 4329 4098 1 4335 4337
+ 0 4105
= 4224 4339
refl 4218
law 4341
subst 4340 796 1 1943 4342
subst 4326 4327 1238 4338 4343
subst 4326 1238 1 1905 4344
refl 4323
law 4346
subst 4325 4218 1 4345 4347
+ 0 4224
= 4307 4349
refl 4219
law 4351
subst 4350 61 0 2007 4352
subst 4322 4323 2 4348 4353
subst 4322 2 0 1970 4354
subst 4321 4219 0 4355 4352
mp 4306 4320 4356
+ 796 4106
= 0 4358
= 4358 0
+ 1 4099
+ 1 4106
= 4362 5
= 4106 0
+ 8 4098
+ 20 4105
= 4366 28
refl 4365
law 4368
subst 4367 4098 1 4335 4369
= 4106 4339
refl 4099
law 4372
subst 4371 785 8 2348 4373
subst 4364 4365 2338 4370 4374
subst 4364 2338 8 2340 4375
refl 4361
law 4377
subst 4363 4099 8 4376 4378
+ 0 4106
= 4358 4380
refl 4220
law 4382
subst 4381 54 1 1954 4383
subst 4360 4361 2332 4379 4384
subst 4360 2332 8 2333 4385
subst 4359 4220 8 4386 4383
mp 4305 4357 4387
subst 4195 4221 4100 4304 4388
mp 4191 4217 4389
subst 4095 4101 3927 4190 4390
spec 353 16 592
subst 4092 4093 3927 4391 4392
mp 4067 4091 4393
+ 786 1
+ 796 4395
+ 54 4396
+ 4097 4397
+ 4096 4396
= 4399 3929
+ 787 1
+ 355 4401
+ 4104 4402
= 4403 3937
+ 54 4402
+ 4109 4405
= 4406 3943
imp 4404 4407
imp 1239 4408
= 1295 8
+ 54 1157
+ 4117 4411
= 4412 1253
imp 4410 4413
imp 1239 4414
all 4415
= 1297 8
+ 1765 1300
= 4418 372
imp 4417 4419
imp 1258 4420
all 4421
all 4422
+ 1771 884
= 4424 372
imp 4134 4425
imp 1258 4426
all 4427
all 4428
all 4429
spec 1286 4096 1287
spec 4430 4396 4431
spec 4423 1 4432
spec 4416 3929 4433
spec 4409 0 4434
mp 1239 4435 1293
+ 3925 4395
= 4437 3928
+ 3934 4401
= 4439 3936
+ 54 4401
+ 4152 4441
= 4442 3992
imp 4440 4443
imp 1239 4444
= 1340 8
+ 54 1156
+ 4159 4447
= 4448 1253
imp 4446 4449
imp 1239 4450
all 4451
= 1342 8
= 1346 372
imp 4453 4454
imp 1258 4455
all 4456
all 4457
+ 1352 884
= 4459 372
imp 4017 4460
imp 1258 4461
all 4462
all 4463
all 4464
spec 1286 3925 1287
spec 4465 4395 4466
spec 4458 1 4467
spec 4452 3928 4468
spec 4445 8 4469
mp 1239 4470 1293
spec 1390 20 1410
mp 924 4472 992
mp 812 4473 919
mp 4438 4471 4474
mp 4400 4436 4475
= 20 4397
= 1102 4196
imp 1807 4478
imp 4194 4479
spec 1818 4097 1825
spec 4480 4397 4481
mp 4192 4482 4216
+ 796 4402
= 0 4484
= 4484 0
+ 1 4396
+ 1 4402
= 4488 5
= 4402 0
+ 1 4395
+ 1 4401
= 4492 5
= 4401 0
= 4401 2
refl 4395
law 4496
subst 4495 786 20 1932 4497
subst 4494 1897 20 1899 4498
refl 4491
law 4500
subst 4493 4395 20 4499 4501
+ 0 4401
= 4402 4503
refl 4396
law 4505
subst 4504 796 1 1943 4506
subst 4490 4491 1887 4502 4507
subst 4490 1887 20 1888 4508
refl 4487
law 4510
subst 4489 4396 20 4509 4511
+ 0 4402
= 4484 4513
refl 4397
law 4515
subst 4514 54 1 1954 4516
subst 4486 4487 1887 4512 4517
subst 4486 1887 20 1888 4518
subst 4485 4397 20 4519 4516
mp 4477 4483 4520
subst 1653 4398 3930 4476 4521
subst 1651 1652 3930 4522 1963
mp 4066 4394 4523
subst 3924 3931 3922 4065 4524
refl 3909
law 4526
subst 3923 3909 3922 4525 4527
+ 785 3928
+ 61 4529
+ 4530 4097
+ 4529 4096
= 4532 3921
+ 786 3936
+ 4534 4104
= 4535 3940
+ 61 4534
+ 4537 4109
= 4538 3945
imp 4536 4539
imp 812 4540
+ 790 1152
= 4542 8
+ 61 790
+ 4544 4117
= 4545 850
imp 4543 4546
imp 812 4547
all 4548
+ 824 1165
= 4550 8
+ 1001 1765
= 4552 372
imp 4551 4553
imp 855 4554
all 4555
all 4556
+ 2447 113
= 4558 8
+ 2542 884
= 4560 372
imp 4559 4561
imp 855 4562
all 4563
all 4564
all 4565
spec 900 4529 913
spec 4566 4096 4567
spec 4557 57 4568
spec 4549 3921 4569
spec 4541 0 4570
mp 812 4571 919
+ 3928 3925
= 4573 3920
+ 3936 3934
= 4575 3939
+ 61 3936
+ 4577 4152
= 4578 3994
imp 4576 4579
imp 812 4580
+ 789 1151
= 4582 8
+ 61 789
+ 4584 4159
= 4585 850
imp 4583 4586
imp 812 4587
all 4588
+ 814 1164
= 4590 8
+ 1047 1344
= 4592 372
imp 4591 4593
imp 855 4594
all 4595
all 4596
+ 836 113
= 4598 8
+ 2577 884
= 4600 372
imp 4599 4601
imp 855 4602
all 4603
all 4604
all 4605
spec 900 3928 913
spec 4606 3925 4607
spec 4597 57 4608
spec 4589 3920 4609
spec 4581 8 4610
mp 812 4611 919
+ 1086 1385
= 4613 4035
imp 4033 4614
imp 812 4615
= 4613 850
imp 4039 4617
imp 812 4618
all 4619
= 4613 372
imp 4039 4621
imp 855 4622
all 4623
all 4624
spec 1110 57 1111
spec 4625 57 4626
spec 4620 3919 4627
spec 4616 20 4628
mp 812 4629 919
mp 4033 4630 4062
mp 4574 4612 4631
mp 4533 4572 4632
= 3910 4530
+ 785 4534
= 3854 4635
+ 4635 0
= 3917 4637
imp 1829 4638
imp 4636 4639
= 3874 8
+ 3874 57
= 4642 11
imp 1829 4643
imp 4641 4644
all 4645
= 3895 8
+ 3895 20
= 4648 11
imp 281 4649
imp 4647 4650
all 4651
all 4652
spec 351 3910 592
spec 4653 57 4654
spec 4646 4530 4655
spec 4640 4097 4656
= 3854 0
+ 57 3860
+ 57 3853
= 4660 0
+ 785 4395
+ 61 4662
+ 4097 4663
+ 4096 4662
= 4665 4529
+ 786 4401
+ 4104 4667
= 4668 4534
+ 61 4667
+ 4109 4670
= 4671 4537
imp 4669 4672
imp 924 4673
= 2730 8
+ 61 2638
+ 4117 4676
= 4677 850
imp 4675 4678
imp 924 4679
all 4680
= 2732 8
= 2735 372
imp 4682 4683
imp 943 4684
all 4685
all 4686
spec 4141 4662 4142
spec 4687 57 4688
spec 4681 4529 4689
spec 4674 0 4690
mp 924 4691 992
+ 61 4401
+ 4152 4693
= 4694 4577
imp 4440 4695
imp 924 4696
+ 61 1156
+ 4159 4698
= 4699 850
imp 4446 4700
imp 924 4701
all 4702
= 2762 372
imp 4453 4704
imp 943 4705
all 4706
all 4707
spec 4179 4395 4180
spec 4708 57 4709
spec 4703 3928 4710
spec 4697 8 4711
mp 924 4712 992
mp 4438 4713 4474
mp 4666 4692 4714
= 3860 4663
= 3853 0
= 4660 4196
imp 4717 4718
imp 4194 4719
= 3873 0
+ 57 3873
= 4722 11
imp 4721 4723
imp 1812 4724
all 4725
spec 1823 3860 1824
spec 4726 4097 4727
spec 4720 4663 4728
mp 4192 4729 4216
+ 4397 4100
+ 4396 4099
= 4732 4662
+ 4402 4106
= 4734 4667
+ 4405 4110
= 4736 4670
imp 4735 4737
imp 924 4738
= 3282 8
+ 4411 4118
= 4741 850
imp 4740 4742
imp 924 4743
all 4744
= 3284 8
+ 1300 4126
= 4747 372
imp 4746 4748
imp 943 4749
all 4750
all 4751
+ 1185 113
= 4753 8
+ 1308 957
= 4755 372
imp 4754 4756
imp 943 4757
all 4758
all 4759
all 4760
spec 973 4396 986
spec 4761 4099 4762
spec 4752 57 4763
spec 4745 4662 4764
spec 4739 0 4765
mp 924 4766 992
+ 4395 4098
= 4768 4395
+ 4401 4105
= 4770 4401
+ 4441 4153
= 4772 4693
imp 4771 4773
imp 924 4774
= 2937 8
+ 4447 4160
= 4777 850
imp 4776 4778
imp 924 4779
all 4780
= 2939 8
= 3321 372
imp 4782 4783
imp 943 4784
all 4785
all 4786
+ 1184 113
= 4788 8
+ 1353 957
= 4790 372
imp 4789 4791
imp 943 4792
all 4793
all 4794
all 4795
spec 973 4395 986
spec 4796 4098 4797
spec 4787 57 4798
spec 4781 4395 4799
spec 4775 8 4800
mp 924 4801 992
spec 2979 20 2999
mp 812 4803 919
mp 1239 4804 1293
mp 4769 4802 4805
mp 4733 4767 4806
= 113 4484
+ 4484 0
= 3853 4809
imp 4195 4810
imp 4808 4811
= 3873 11
imp 4200 4813
imp 2320 4814
all 4815
spec 3544 16 3545
spec 4816 4397 4817
spec 4812 4100 4818
mp 4477 4819 4520
mp 4191 4820 4389
subst 4717 4731 4663 4807 4821
mp 4716 4730 4822
subst 4661 4664 4530 4715 4823
spec 353 3860 592
subst 4658 4659 4530 4824 4825
mp 4634 4657 4826
mp 4192 4827 4216
subst 3918 4531 3922 4633 4828
subst 3918 3922 3909 4528 4829
mp 3915 3916 4830
intro 4831
mp 3871 3913 4832
+ 3876 0
= 4834 128
imp 4835 95
all 4836
imp 4837 95
+ 128 8
= 3882 4839
imp 4840 95
all 4841
imp 4842 95
imp 3848 4843
imp 4838 4844
+ 4080 0
= 4846 237
imp 4847 95
all 4848
imp 4849 95
+ 4082 0
= 4851 629
imp 4852 95
all 4853
imp 4854 95
imp 109 4855
imp 4850 4856
all 4857
+ 128 237
s 4859
+ 4860 0
= 4861 113
imp 4862 95
all 4863
imp 4864 95
+ 4860 20
+ 4866 0
= 4867 136
imp 4868 95
all 4869
imp 4870 95
imp 109 4871
imp 4865 4872
all 4873
all 4874
spec 145 3908 592
spec 4875 20 4876
spec 4858 160 4877
spec 4845 16 4878
mp 3832 4879 592
mp 3843 4880 592
mp 3867 4833 4881
mp 3859 3861 4882
intro 4883
mp 3844 3852 4884
intro 4885
gen 4886
gen 4887
gen 4888
spec 3839 237 4889
spec 3828 128 4890
spec 3814 20 4891
mp 579 4892 592
mp 553 592 4893
mp 183 3802 4894
intro 4895
+ 599 0
= 4897 8
imp 4898 95
all 4899
imp 4900 95
imp 4901 95
= 10 599
imp 4903 95
all 4904
imp 4905 95
imp 4902 4906
spec 233 237 592
spec 4907 546 4908
mp 593 4909 592
mp 579 4896 4910
mp 585 592 4911
intro 4912
= 4897 631
imp 4914 95
all 4915
imp 4916 95
imp 4917 613
imp 528 4918
+ 620 0
= 4920 652
imp 4921 95
all 4922
imp 4923 95
= 28 599
imp 4925 95
all 4926
imp 4927 95
imp 4924 4928
imp 625 4929
all 4930
+ 642 0
= 4932 674
imp 4933 95
all 4934
imp 4935 95
imp 4936 211
imp 647 4937
all 4938
all 4939
= 129 674
imp 4941 95
all 4942
imp 4943 95
imp 4944 211
imp 407 4945
all 4946
all 4947
all 4948
= 259 20
imp 4950 95
all 4951
imp 4952 95
imp 4953 95
spec 3850 8 3851
+ 128 674
+ 4956 20
s 4957
+ 4958 0
= 4959 4957
imp 4960 95
all 4961
imp 4962 95
+ 113 45
+ 4964 8
spec 173 4965 592
+ 21 128
+ 4967 258
+ 4968 0
= 4969 4957
imp 4970 95
all 4971
imp 4972 95
= 4959 4968
imp 4974 95
all 4975
imp 4976 95
+ 237 546
+ 4978 113
s 4979
+ 4980 0
+ 345 237
+ 4982 235
= 4981 4983
imp 4984 95
all 4985
imp 4986 95
+ 4983 0
= 4988 8
imp 4989 95
all 4990
imp 4991 95
= 4981 8
imp 4993 95
all 4994
imp 4995 95
imp 4992 4996
imp 4987 4997
+ 362 540
+ 4999 128
s 5000
+ 5001 0
= 5002 20
imp 5003 95
all 5004
imp 5005 95
= 5002 8
imp 5007 95
all 5008
imp 5009 95
imp 109 5010
imp 5006 5011
all 5012
+ 11 113
+ 5014 160
s 4965
spec 126 5016 592
spec 5013 5015 5017
spec 4998 4965 5018
+ 5016 1
= 5020 5015
spec 4975 1 592
+ 4958 1
= 5023 0
+ 61 4635
= 0 4968
= 4968 0
+ 785 4402
+ 61 5028
+ 796 3935
+ 54 5030
+ 5029 5031
+ 5028 5030
= 5033 4635
+ 786 1157
+ 355 3949
+ 5035 5036
= 5037 791
+ 61 5035
+ 54 5036
+ 5039 5040
+ 61 791
= 5041 5042
imp 5038 5043
imp 812 5044
+ 787 1169
+ 797 3959
+ 5046 5047
= 5048 8
+ 61 5046
+ 54 5047
+ 5050 5051
= 5052 850
imp 5049 5053
imp 812 5054
all 5055
+ 788 1185
+ 802 3970
+ 5057 5058
= 5059 8
+ 61 5057
+ 54 5058
+ 5061 5062
= 5063 372
imp 5060 5064
imp 855 5065
all 5066
all 5067
+ 813 1202
+ 5069 113
= 5070 8
+ 61 5069
+ 5072 884
= 5073 372
imp 5071 5074
imp 855 5075
all 5076
all 5077
all 5078
spec 900 5028 913
spec 5079 5030 5080
spec 5068 57 5081
spec 5056 4635 5082
spec 5045 0 5083
mp 812 5084 919
+ 4402 3935
= 5086 4534
+ 1157 3949
= 5088 790
+ 61 1157
+ 54 3949
+ 5090 5091
= 5092 4544
imp 5089 5093
imp 812 5094
+ 1169 3959
= 5096 8
+ 61 1169
+ 54 3959
+ 5098 5099
= 5100 850
imp 5097 5101
imp 812 5102
all 5103
+ 1185 3970
= 5105 8
+ 61 1185
+ 54 3970
+ 5107 5108
= 5109 372
imp 5106 5110
imp 855 5111
all 5112
all 5113
+ 1202 113
= 5115 8
+ 61 1202
+ 5117 884
= 5118 372
imp 5116 5119
imp 855 5120
all 5121
all 5122
all 5123
spec 900 4402 913
spec 5124 3935 5125
spec 5114 57 5126
spec 5104 4534 5127
spec 5095 8 5128
mp 812 5129 919
+ 4401 3934
= 5131 3936
+ 1156 1151
= 5133 789
+ 4447 4000
= 5135 4584
imp 5134 5136
imp 924 5137
+ 1168 1164
= 5139 8
+ 1345 4009
= 5141 850
imp 5140 5142
imp 924 5143
all 5144
+ 1184 1180
= 5146 8
+ 1353 4018
= 5148 372
imp 5147 5149
imp 943 5150
all 5151
all 5152
+ 1201 113
= 5154 8
+ 1362 957
= 5156 372
imp 5155 5157
imp 943 5158
all 5159
all 5160
all 5161
spec 973 4401 986
spec 5162 3934 5163
spec 5153 57 5164
spec 5145 3936 5165
spec 5138 20 5166
mp 924 5167 992
+ 1386 1385
= 5169 1086
imp 924 5170
imp 812 5171
= 923 8
= 5169 850
imp 5173 5174
imp 812 5175
all 5176
= 5169 372
imp 5173 5178
imp 855 5179
all 5180
all 5181
spec 2995 57 2996
spec 5182 57 5183
spec 5177 57 5184
spec 5172 113 5185
mp 812 5186 919
mp 924 5187 992
mp 5132 5168 5188
mp 5087 5130 5189
mp 5034 5085 5190
= 160 5031
= 5014 5029
+ 785 5035
= 4967 5194
+ 5194 0
= 4968 5196
imp 1651 5197
imp 5195 5198
= 4982 8
= 4983 11
imp 4075 5201
imp 5200 5202
all 5203
+ 365 362
= 5205 8
+ 5205 20
= 5207 11
imp 281 5208
imp 5206 5209
all 5210
all 5211
spec 351 5014 592
spec 5212 160 5213
spec 5204 5029 5214
spec 5199 5031 5215
= 4967 0
+ 61 4307
+ 54 4484
+ 5218 5219
+ 4307 4484
= 5221 5028
+ 1657 1158
= 5223 5035
+ 61 1657
+ 54 1158
+ 5225 5226
= 5227 5039
imp 5224 5228
imp 812 5229
+ 1665 1170
= 5231 8
+ 3098 1243
= 5233 850
imp 5232 5234
imp 812 5235
all 5236
+ 1677 1186
= 5238 8
+ 3106 1251
= 5240 372
imp 5239 5241
imp 855 5242
all 5243
all 5244
+ 1690 113
= 5246 8
+ 3115 884
= 5248 372
imp 5247 5249
imp 855 5250
all 5251
all 5252
all 5253
spec 900 4307 913
spec 5254 4484 5255
spec 5245 57 5256
spec 5237 5028 5257
spec 5230 0 5258
mp 812 5259 919
+ 4224 4402
= 5261 4402
+ 1446 1157
= 5263 1157
+ 4234 4411
= 5265 5090
imp 5264 5266
imp 812 5267
+ 1453 1169
= 5269 8
+ 1766 1300
= 5271 850
imp 5270 5272
imp 812 5273
all 5274
+ 1464 1185
= 5276 8
+ 1772 1308
= 5278 372
imp 5277 5279
imp 855 5280
all 5281
all 5282
+ 1476 113
= 5284 8
+ 1779 884
= 5286 372
imp 5285 5287
imp 855 5288
all 5289
all 5290
all 5291
spec 900 4224 913
spec 5292 4402 5293
spec 5283 57 5294
spec 5275 4402 5295
spec 5268 8 5296
mp 812 5297 919
+ 4105 4401
= 5299 4401
+ 803 1156
= 5301 1156
+ 4273 4447
= 5303 4447
imp 5302 5304
imp 1239 5305
+ 819 1168
= 5307 8
+ 1569 1345
= 5309 1253
imp 5308 5310
imp 1239 5311
all 5312
+ 841 1184
= 5314 8
+ 1576 1353
= 5316 372
imp 5315 5317
imp 1258 5318
all 5319
all 5320
+ 862 113
= 5322 8
+ 1584 884
= 5324 372
imp 5323 5325
imp 1258 5326
all 5327
all 5328
all 5329
spec 1286 4105 1287
spec 5330 4401 5331
spec 5321 1 5332
spec 5313 4401 5333
spec 5306 20 5334
mp 1239 5335 1293
+ 1087 1386
= 5337 1386
imp 1239 5338
imp 924 5339
= 5337 850
imp 2278 5341
imp 924 5342
all 5343
= 5337 372
imp 2278 5345
imp 943 5346
all 5347
all 5348
+ 1087 957
= 5350 372
imp 2289 5351
imp 943 5352
all 5353
all 5354
all 5355
spec 973 1 986
spec 5356 1 5357
spec 5349 57 5358
spec 5344 1 5359
spec 5340 113 5360
mp 924 5361 992
mp 1239 5362 1293
mp 5300 5336 5363
mp 5262 5298 5364
mp 5222 5260 5365
= 113 5219
= 11 5218
= 21 3034
+ 3034 0
= 4967 5370
imp 1813 5371
imp 5369 5372
= 345 8
= 4982 11
imp 1422 5375
imp 5374 5376
all 5377
+ 365 20
= 5379 11
imp 281 5380
imp 366 5381
all 5382
all 5383
spec 351 11 592
spec 5384 113 5385
spec 5378 5218 5386
spec 5373 5219 5387
= 21 0
+ 54 4307
+ 796 4224
+ 61 5391
+ 5390 5392
+ 4307 5391
= 5394 4307
+ 54 1657
+ 61 1447
+ 5396 5397
= 5398 5225
imp 3422 5399
imp 924 5400
= 3423 8
= 3425 850
imp 5402 5403
imp 924 5404
all 5405
= 3431 372
imp 3430 5407
imp 943 5408
all 5409
all 5410
+ 1742 957
= 5412 372
imp 5247 5413
imp 943 5414
all 5415
all 5416
all 5417
spec 973 4307 986
spec 5418 5391 5419
spec 5411 57 5420
spec 5406 4307 5421
spec 5401 0 5422
mp 924 5423 992
+ 4224 4224
= 5425 4224
+ 54 1446
+ 4234 5427
= 5428 4234
imp 3461 5429
imp 812 5430
= 3462 8
= 3464 850
imp 5432 5433
imp 812 5434
all 5435
= 3470 372
imp 3469 5437
imp 855 5438
all 5439
all 5440
spec 5292 4224 5293
spec 5441 57 5442
spec 5436 4224 5443
spec 5431 8 5444
mp 812 5445 919
+ 4273 4273
= 5447 4273
imp 2236 5448
imp 1239 5449
= 3497 1253
imp 4279 5451
imp 1239 5452
all 5453
= 3501 372
imp 2244 5455
imp 1258 5456
all 5457
all 5458
spec 5330 4105 5331
spec 5459 1 5460
spec 5454 4105 5461
spec 5450 20 5462
mp 1239 5463 1293
spec 2277 113 2300
mp 1239 5465 1293
mp 1239 5466 1293
mp 4266 5464 5467
mp 5426 5446 5468
mp 5395 5424 5469
= 0 5392
= 8 5390
= 20 1658
+ 1658 0
= 21 5474
imp 105 5475
imp 5473 5476
spec 2325 0 2326
spec 349 5390 5478
spec 5477 5392 5479
= 0 1658
= 1658 0
+ 1 4307
= 1893 5
= 1657 0
= 1900 28
= 1446 0
= 1906 5
= 803 0
= 803 2
refl 4105
law 5491
subst 5490 797 1 1921 5492
subst 5489 1238 1 1905 5493
refl 4328
law 5495
subst 5488 4105 1 5494 5496
+ 0 803
= 1446 5498
refl 4224
law 5500
subst 5499 355 1 1986 5501
subst 5487 4328 1238 5497 5502
subst 5487 1238 1 1905 5503
refl 4324
law 5505
subst 5486 4224 1 5504 5506
+ 0 1446
= 1657 5508
refl 4307
law 5510
subst 5509 785 8 2348 5511
subst 5485 4324 2338 5507 5512
subst 5485 2338 8 2340 5513
refl 5483
law 5515
subst 5484 4307 8 5514 5516
+ 0 1657
= 1658 5518
refl 5390
law 5520
subst 5519 54 1 1954 5521
subst 5482 5483 2332 5517 5522
subst 5482 2332 8 2333 5523
subst 5481 5390 8 5524 5521
mp 5472 5480 5525
= 0 2091
= 2091 0
+ 0 5391
= 2341 11
= 1447 0
+ 1 4224
= 1979 5
refl 5532
law 5534
subst 5533 4224 1 5504 5535
= 1447 5508
refl 5391
law 5538
subst 5537 796 1 1943 5539
subst 5531 5532 1238 5536 5540
subst 5531 1238 1 1905 5541
refl 5529
law 5543
subst 5530 5391 1 5542 5544
+ 0 1447
= 2091 5546
refl 5392
law 5548
subst 5547 61 0 2007 5549
subst 5528 5529 2 5545 5550
subst 5528 2 0 1970 5551
subst 5527 5392 0 5552 5549
mp 5471 5526 5553
subst 5389 5393 5218 5470 5554
mp 5368 5388 5555
= 0 1159
= 1159 0
+ 1 4484
= 2026 5
= 1158 0
= 2030 5
= 1157 0
= 2034 5
= 1156 0
= 1156 2
refl 4401
law 5567
subst 5566 787 113 2392 5568
subst 5565 2382 113 2384 5569
refl 4492
law 5571
subst 5564 4401 113 5570 5572
+ 0 1156
= 1157 5574
refl 4402
law 5576
subst 5575 355 1 1986 5577
subst 5563 4492 2288 5573 5578
subst 5563 2288 113 2369 5579
refl 4488
law 5581
subst 5562 4402 113 5580 5582
+ 0 1157
= 1158 5584
refl 4484
law 5586
subst 5585 796 1 1943 5587
subst 5561 4488 2288 5583 5588
subst 5561 2288 113 2369 5589
refl 5559
law 5591
subst 5560 4484 113 5590 5592
+ 0 1158
= 1159 5594
refl 5219
law 5596
subst 5595 54 1 1954 5597
subst 5558 5559 2288 5593 5598
subst 5558 2288 113 2369 5599
subst 5557 5219 113 5600 5597
mp 5367 5556 5601
subst 5217 5220 5029 5366 5602
mp 5193 5216 5603
+ 54 4193
+ 54 4358
+ 5605 5606
+ 4193 4358
= 5608 5030
+ 1654 805
= 5610 5036
+ 54 1654
+ 54 805
+ 5612 5613
= 5614 5040
imp 5611 5615
imp 1239 5616
+ 1663 821
= 5618 8
+ 1724 2156
= 5620 1253
imp 5619 5621
imp 1239 5622
all 5623
+ 1675 843
= 5625 8
+ 1732 2164
= 5627 372
imp 5626 5628
imp 1258 5629
all 5630
all 5631
+ 1688 113
= 5633 8
+ 1741 884
= 5635 372
imp 5634 5636
imp 1258 5637
all 5638
all 5639
all 5640
spec 1286 4193 1287
spec 5641 4358 5642
spec 5632 1 5643
spec 5624 5030 5644
spec 5617 0 5645
mp 1239 5646 1293
= 4115 3949
+ 4117 4235
= 5649 5091
imp 5648 5650
imp 1239 5651
+ 1765 999
= 5653 1253
imp 4125 5654
imp 1239 5655
all 5656
+ 1181 842
= 5658 8
+ 1771 1008
= 5660 372
imp 5659 5661
imp 1258 5662
all 5663
all 5664
+ 1198 113
= 5666 8
+ 1778 884
= 5668 372
imp 5667 5669
imp 1258 5670
all 5671
all 5672
all 5673
spec 1286 4104 1287
spec 5674 4106 5675
spec 5665 1 5676
spec 5657 3935 5677
spec 5652 8 5678
mp 1239 5679 1293
= 4161 4000
imp 1566 5681
imp 924 5682
= 4167 850
imp 4166 5684
imp 924 5685
all 5686
+ 1352 1054
= 5688 372
imp 1575 5689
imp 943 5690
all 5691
all 5692
+ 1197 113
= 5694 8
+ 1361 957
= 5696 372
imp 5695 5697
imp 943 5698
all 5699
all 5700
all 5701
spec 973 3934 986
spec 5702 4105 5703
spec 5693 57 5704
spec 5687 3934 5705
spec 5683 20 5706
mp 924 5707 992
spec 1599 113 1619
mp 1239 5709 1293
mp 812 5710 919
mp 4151 5708 5711
mp 4108 5680 5712
mp 5609 5647 5713
= 20 5606
= 57 5605
+ 1655 0
= 1102 5717
imp 1807 5718
imp 1828 5719
spec 1818 5605 1825
spec 5720 5606 5721
spec 1832 4193 1834
= 57 4104
spec 1838 4104 1844
= 57 3934
spec 1848 3934 1854
spec 1858 57 1864
mp 1866 5728 1877
mp 5726 5727 5729
mp 5724 5725 5730
mp 4194 5723 5731
mp 5716 5722 5732
= 0 2093
= 2093 0
+ 1 4358
= 2374 5
= 805 0
= 2378 5
= 804 0
= 2385 114
refl 4366
law 5742
subst 5741 4105 1 5494 5743
= 804 5498
refl 4106
law 5746
subst 5745 786 20 1932 5747
subst 5740 4366 1897 5744 5748
subst 5740 1897 20 1899 5749
refl 4362
law 5751
subst 5739 4106 20 5750 5752
+ 0 804
= 805 5754
refl 4358
law 5756
subst 5755 796 1 1943 5757
subst 5738 4362 1887 5753 5758
subst 5738 1887 20 1888 5759
refl 5736
law 5761
subst 5737 4358 20 5760 5762
+ 0 805
= 2093 5764
refl 5606
law 5766
subst 5765 54 1 1954 5767
subst 5735 5736 1887 5763 5768
subst 5735 1887 20 1888 5769
subst 5734 5606 20 5770 5767
mp 5715 5733 5771
subst 1653 5607 5031 5714 5772
subst 1651 1652 5031 5773 1963
mp 5192 5604 5774
subst 5027 5032 5025 5191 5775
refl 5015
law 5777
subst 5026 5015 5025 5776 5778
+ 54 5391
+ 5025 5780
+ 4635 5391
= 5782 4635
+ 54 1447
+ 5042 5784
= 5785 5042
imp 2492 5786
imp 812 5787
= 2493 8
= 2495 850
imp 5789 5790
imp 812 5791
all 5792
= 2502 372
imp 2500 5794
imp 855 5795
all 5796
all 5797
+ 2460 113
= 5799 8
+ 2509 884
= 5801 372
imp 5800 5802
imp 855 5803
all 5804
all 5805
all 5806
spec 900 4635 913
spec 5807 5391 5808
spec 5798 57 5809
spec 5793 4635 5810
spec 5788 0 5811
mp 812 5812 919
+ 4534 4224
= 5814 4534
+ 4544 5427
= 5816 4544
imp 2533 5817
imp 812 5818
= 2534 8
= 2536 850
imp 5820 5821
imp 812 5822
all 5823
= 2543 372
imp 2541 5825
imp 855 5826
all 5827
all 5828
+ 2459 113
= 5830 8
+ 2550 884
= 5832 372
imp 5831 5833
imp 855 5834
all 5835
all 5836
all 5837
spec 900 4534 913
spec 5838 4224 5839
spec 5829 57 5840
spec 5824 4534 5841
spec 5819 8 5842
mp 812 5843 919
+ 3936 4105
= 5845 3936
+ 4584 4273
= 5847 4584
imp 1041 5848
imp 812 5849
= 1042 8
= 2573 850
imp 5851 5852
imp 812 5853
all 5854
= 2578 372
imp 1052 5856
imp 855 5857
all 5858
all 5859
+ 857 113
= 5861 8
+ 2583 884
= 5863 372
imp 5862 5864
imp 855 5865
all 5866
all 5867
all 5868
spec 900 3936 913
spec 5869 4105 5870
spec 5860 57 5871
spec 5855 3936 5872
spec 5850 20 5873
mp 812 5874 919
spec 1091 113 1114
mp 812 5876 919
mp 812 5877 919
mp 5846 5875 5878
mp 5815 5844 5879
mp 5783 5813 5880
= 1 5780
= 5016 5025
= 4958 792
+ 792 0
= 5023 5885
imp 2612 5886
imp 5884 5887
= 4980 8
+ 4980 1
= 5890 11
imp 2612 5891
imp 5889 5892
all 5893
= 5001 8
+ 5001 20
= 5896 11
imp 281 5897
imp 5895 5898
all 5899
all 5900
spec 351 5016 592
spec 5901 1 5902
spec 5894 5025 5903
spec 5888 5780 5904
= 4958 0
+ 57 4965
+ 57 4957
= 5908 0
+ 785 4667
+ 61 5910
+ 5605 5911
+ 4193 5910
= 5913 4635
+ 61 2639
+ 5612 5915
= 5916 5042
imp 2692 5917
imp 924 5918
= 2693 8
= 2696 850
imp 5920 5921
imp 924 5922
all 5923
= 2703 372
imp 2701 5925
imp 943 5926
all 5927
all 5928
+ 1741 957
= 5930 372
imp 5634 5931
imp 943 5932
all 5933
all 5934
all 5935
spec 973 4193 986
spec 5936 5910 5937
spec 5929 57 5938
spec 5924 4635 5939
spec 5919 0 5940
mp 924 5941 992
= 4677 4544
imp 2731 5943
imp 924 5944
= 2735 850
imp 4682 5946
imp 924 5947
all 5948
= 2742 372
imp 2740 5950
imp 943 5951
all 5952
all 5953
+ 1778 957
= 5955 372
imp 5667 5956
imp 943 5957
all 5958
all 5959
all 5960
spec 973 4104 986
spec 5961 4667 5962
spec 5954 57 5963
spec 5949 4534 5964
spec 5945 8 5965
mp 924 5966 992
= 4699 4584
imp 1341 5968
imp 924 5969
= 2762 850
imp 4453 5971
imp 924 5972
all 5973
= 2767 372
imp 1351 5975
imp 943 5976
all 5977
all 5978
spec 5702 4401 5703
spec 5979 57 5980
spec 5974 3936 5981
spec 5970 20 5982
mp 924 5983 992
spec 1390 113 1410
mp 924 5985 992
mp 812 5986 919
mp 4440 5984 5987
mp 4669 5967 5988
mp 5914 5942 5989
= 4965 5911
= 4957 0
= 5908 5717
imp 5992 5993
imp 1828 5994
= 4979 0
+ 57 4979
= 5997 11
imp 5996 5998
imp 1812 5999
all 6000
spec 1823 4965 1824
spec 6001 5605 6002
spec 5995 5911 6003
mp 5716 6004 5732
+ 796 4667
+ 61 6006
+ 6007 5390
+ 6006 4307
= 6009 5910
+ 61 3031
+ 6011 5396
= 6012 5915
imp 3094 6013
imp 812 6014
= 3095 8
+ 61 3039
+ 6017 1725
= 6018 850
imp 6016 6019
imp 812 6020
all 6021
+ 61 3050
+ 6023 1733
= 6024 372
imp 3104 6025
imp 855 6026
all 6027
all 6028
+ 3062 113
= 6030 8
+ 61 3062
+ 6032 884
= 6033 372
imp 6031 6034
imp 855 6035
all 6036
all 6037
all 6038
spec 900 6006 913
spec 6039 4307 6040
spec 6029 57 6041
spec 6022 5910 6042
spec 6015 0 6043
mp 812 6044 919
+ 4667 4224
= 6046 4667
+ 54 2638
+ 6048 4234
= 6049 4676
imp 2899 6050
imp 924 6051
= 2900 8
= 3139 850
imp 6053 6054
imp 924 6055
all 6056
= 3144 372
imp 2907 6058
imp 943 6059
all 6060
all 6061
+ 2666 113
= 6063 8
+ 3149 957
= 6065 372
imp 6064 6066
imp 943 6067
all 6068
all 6069
all 6070
spec 973 4667 986
spec 6071 4224 6072
spec 6062 57 6073
spec 6057 4667 6074
spec 6052 8 6075
mp 924 6076 992
+ 4698 4273
= 6078 4698
imp 2938 6079
imp 812 6080
= 2941 850
imp 4782 6082
imp 812 6083
all 6084
= 2947 372
imp 2946 6086
imp 855 6087
all 6088
all 6089
+ 2772 884
= 6091 372
imp 5155 6092
imp 855 6093
all 6094
all 6095
all 6096
spec 900 4401 913
spec 6097 4105 6098
spec 6090 57 6099
spec 6085 4401 6100
spec 6081 20 6101
mp 812 6102 919
spec 2979 113 2999
mp 812 6104 919
mp 1239 6105 1293
mp 4771 6103 6106
mp 6047 6077 6107
mp 6010 6045 6108
= 4964 6007
+ 785 3031
= 4956 6111
+ 6111 0
= 4957 6113
imp 281 6114
imp 6112 6115
= 4978 8
= 4979 11
imp 1807 6118
imp 6117 6119
all 6120
= 4999 8
+ 4999 20
= 6123 11
imp 281 6124
imp 6122 6125
all 6126
all 6127
spec 351 4964 592
spec 6128 8 6129
spec 6121 6007 6130
spec 6116 5390 6131
= 4956 0
+ 61 4358
+ 5219 6134
+ 4484 4358
= 6136 6006
+ 61 805
+ 5226 6138
= 6139 6011
imp 3244 6140
imp 924 6141
= 3245 8
+ 1243 928
= 6144 850
imp 6143 6145
imp 924 6146
all 6147
+ 1251 937
= 6149 372
imp 3252 6150
imp 943 6151
all 6152
all 6153
+ 1203 113
= 6155 8
+ 1262 957
= 6157 372
imp 6156 6158
imp 943 6159
all 6160
all 6161
all 6162
spec 973 4484 986
spec 6163 4358 6164
spec 6154 57 6165
spec 6148 6006 6166
spec 6142 0 6167
mp 924 6168 992
+ 4411 4235
= 6170 6048
imp 3283 6171
imp 1239 6172
= 3286 1253
imp 4746 6174
imp 1239 6175
all 6176
= 3292 372
imp 3291 6178
imp 1258 6179
all 6180
all 6181
+ 1317 884
= 6183 372
imp 5116 6184
imp 1258 6185
all 6186
all 6187
all 6188
spec 1286 4402 1287
spec 6189 4106 6190
spec 6182 1 6191
spec 6177 4667 6192
spec 6173 8 6193
mp 1239 6194 1293
= 4777 4698
imp 2938 6196
imp 924 6197
= 3321 850
imp 4782 6199
imp 924 6200
all 6201
= 3325 372
imp 2946 6203
imp 943 6204
all 6205
all 6206
spec 5162 4105 5163
spec 6207 57 6208
spec 6202 4401 6209
spec 6198 20 6210
mp 924 6211 992
mp 4771 6212 6106
mp 4735 6195 6213
mp 6137 6169 6214
= 45 6134
= 128 1159
+ 1159 0
= 4956 6218
imp 3767 6219
imp 6217 6220
= 4978 11
imp 1126 6222
imp 3538 6223
all 6224
+ 362 20
= 6226 11
imp 281 6227
imp 3359 6228
all 6229
all 6230
spec 351 113 592
spec 6231 45 6232
spec 6225 5219 6233
spec 6221 6134 6234
mp 5367 6235 5601
+ 5392 5606
+ 5391 4358
= 6238 4358
+ 5397 5613
= 6240 6138
imp 2152 6241
imp 812 6242
= 2153 8
= 2157 850
imp 6244 6245
imp 812 6246
all 6247
= 2165 372
imp 2162 6249
imp 855 6250
all 6251
all 6252
+ 1477 113
= 6254 8
+ 2172 884
= 6256 372
imp 6255 6257
imp 855 6258
all 6259
all 6260
all 6261
spec 900 5391 913
spec 6262 4358 6263
spec 6253 57 6264
spec 6248 4358 6265
spec 6243 0 6266
mp 812 6267 919
+ 5427 4235
= 6269 4235
imp 2197 6270
imp 1239 6271
= 2200 1253
imp 4241 6273
imp 1239 6274
all 6275
= 2206 372
imp 2205 6277
imp 1258 6278
all 6279
all 6280
+ 1553 884
= 6282 372
imp 5285 6283
imp 1258 6284
all 6285
all 6286
all 6287
spec 1286 4224 1287
spec 6288 4106 6289
spec 6281 1 6290
spec 6276 4106 6291
spec 6272 8 6292
mp 1239 6293 1293
= 4274 4160
imp 2236 6295
imp 924 6296
= 2239 850
imp 4279 6298
imp 924 6299
all 6300
= 2245 372
imp 2244 6302
imp 943 6303
all 6304
all 6305
+ 1584 957
= 6307 372
imp 5323 6308
imp 943 6309
all 6310
all 6311
all 6312
spec 973 4105 986
spec 6313 4105 6314
spec 6306 57 6315
spec 6301 4105 6316
spec 6297 20 6317
mp 924 6318 992
mp 4266 6319 5467
mp 4226 6294 6320
mp 6239 6268 6321
= 8 2091
+ 2091 0
= 674 6324
imp 1807 6325
imp 6323 6326
= 546 11
imp 1813 6328
imp 40 6329
all 6330
spec 350 20 4317
spec 6331 5392 6332
spec 6327 5606 6333
mp 5471 6334 5553
mp 5715 6335 5771
subst 3767 6237 6134 6322 6336
mp 6216 6236 6337
subst 6133 6135 6007 6215 6338
mp 6110 6132 6339
mp 5472 6340 5525
subst 5992 6008 5911 6109 6341
mp 5991 6005 6342
subst 5909 5912 5025 5990 6343
spec 353 4965 592
subst 5906 5907 5025 6344 6345
mp 5883 5905 6346
= 1 5391
spec 3564 5391 3565
= 1 4224
spec 3569 4224 3570
= 1 4105
spec 3574 4105 3575
spec 3579 1 3580
mp 3582 6354 3588
mp 6352 6353 6355
mp 6350 6351 6356
mp 6348 6349 6357
mp 5882 6347 6358
subst 5024 5781 5025 5881 6359
subst 5024 5025 5015 5779 6360
mp 5021 5022 6361
intro 6362
mp 4977 5019 6363
+ 4967 0
= 6365 4956
imp 6366 95
all 6367
imp 6368 95
+ 4982 0
= 6370 4978
imp 6371 95
all 6372
imp 6373 95
+ 4978 8
= 4988 6375
imp 6376 95
all 6377
imp 6378 95
imp 3848 6379
imp 6374 6380
+ 5205 0
= 6382 4999
imp 6383 95
all 6384
imp 6385 95
+ 5207 0
+ 4999 8
= 6387 6388
imp 6389 95
all 6390
imp 6391 95
imp 109 6392
imp 6386 6393
all 6394
+ 712 599
+ 6396 0
= 6397 113
imp 6398 95
all 6399
imp 6400 95
+ 6396 20
+ 6402 0
= 6403 136
imp 6404 95
all 6405
imp 6406 95
imp 109 6407
imp 6401 6408
all 6409
all 6410
spec 145 5014 592
spec 6411 4964 6412
spec 6395 160 6413
spec 6381 8 6414
= 22 128
imp 6416 95
all 6417
imp 6418 95
+ 345 0
= 6420 237
imp 6421 95
all 6422
imp 6423 95
= 545 8
imp 6425 95
all 6426
imp 6427 95
= 6370 629
imp 6429 95
all 6430
imp 6431 95
imp 6428 6432
imp 6424 6433
+ 365 0
= 6435 362
imp 6436 95
all 6437
imp 6438 95
+ 5379 0
= 6440 3719
imp 6441 95
all 6442
imp 6443 95
imp 109 6444
imp 6439 6445
all 6446
+ 712 0
= 6448 113
imp 6449 95
all 6450
imp 6451 95
+ 712 20
+ 6453 0
= 6454 136
imp 6455 95
all 6456
imp 6457 95
imp 109 6458
imp 6452 6459
all 6460
all 6461
spec 145 11 592
spec 6462 113 6463
spec 6447 113 6464
spec 6434 45 6465
= 6420 8
imp 6467 95
all 6468
imp 6469 95
imp 5389 6470
spec 111 11 592
spec 6471 113 6472
mp 407 6473 592
mp 6419 6466 6474
mp 4944 6475 592
mp 6369 6415 6476
mp 4953 6477 592
mp 4973 6364 6478
mp 4963 4966 6479
intro 6480
mp 4954 4955 6481
intro 6482
intro 6483
gen 6484
gen 6485
gen 6486
gen 6487
spec 4949 237 6488
spec 4940 128 6489
spec 4931 113 6490
spec 4919 20 6491
mp 532 6492 592
mp 544 6493 592
mp 585 592 6494
intro 6495
mp 593 4913 6496
intro 6497
dne 6498
intro 6499
imp 4906 628
imp 231 196
all 6502
= 259 8
imp 6504 95
all 6505
imp 6506 95
imp 6507 95
imp 6508 410
spec 343 8 592
spec 6509 0 6510
s 21
+ 6512 0
= 6513 21
imp 6514 95
all 6515
imp 6516 95
spec 173 11 592
+ 9 160
+ 6519 0
= 6520 21
imp 6521 95
all 6522
imp 6523 95
= 6513 6519
imp 6525 95
all 6526
imp 6527 95
s 345
+ 6529 0
+ 160 258
= 6530 6531
imp 6532 95
all 6533
imp 6534 95
+ 6531 0
= 6536 8
imp 6537 95
all 6538
imp 6539 95
= 6530 8
imp 6541 95
all 6542
imp 6543 95
imp 6540 6544
imp 6535 6545
s 365
+ 6547 0
= 6548 20
imp 6549 95
all 6550
imp 6551 95
= 6548 8
imp 6553 95
all 6554
imp 6555 95
imp 109 6556
imp 6552 6557
all 6558
+ 185 9
spec 126 12 592
spec 6559 6560 6561
spec 6546 11 6562
+ 12 57
= 6564 6560
spec 6526 57 592
+ 6512 57
= 6567 0
+ 785 3919
+ 61 6569
= 0 6519
= 6519 0
+ 796 57
+ 61 6573
+ 785 57
+ 54 6575
+ 6574 6576
+ 6573 6575
= 6578 6569
+ 61 3925
+ 54 3928
+ 6580 6581
+ 61 3920
= 6582 6583
imp 3988 6584
imp 812 6585
= 3989 8
= 3993 850
imp 6587 6588
imp 812 6589
all 6590
= 4002 372
imp 3999 6592
imp 855 6593
all 6594
all 6595
+ 1164 113
= 6597 8
+ 4009 884
= 6599 372
imp 6598 6600
imp 855 6601
all 6602
all 6603
all 6604
spec 900 6573 913
spec 6605 6575 6606
spec 6596 57 6607
spec 6591 6569 6608
spec 6586 0 6609
mp 812 6610 919
spec 4038 8 4051
mp 924 6612 992
mp 4033 6613 4062
mp 6579 6611 6614
= 9 6576
= 185 6574
= 9 3926
= 160 0
+ 3926 0
= 6519 6620
imp 6619 6621
imp 6618 6622
= 160 8
= 6531 11
imp 1651 6625
imp 6624 6626
all 6627
= 258 8
+ 258 20
= 6630 11
imp 281 6631
imp 6629 6632
all 6633
all 6634
spec 351 185 592
spec 6635 9 6636
spec 6628 6574 6637
spec 6623 6576 6638
= 9 0
+ 57 8
= 6641 0
+ 54 6573
+ 796 1
+ 61 6644
+ 6643 6645
+ 6573 6644
= 6647 6573
+ 54 3925
+ 61 4098
+ 6649 6650
= 6651 6580
imp 4149 6652
imp 924 6653
= 4150 8
= 4154 850
imp 6655 6656
imp 924 6657
all 6658
= 4161 372
imp 4158 6660
imp 943 6661
all 6662
all 6663
+ 1344 957
= 6665 372
imp 6598 6666
imp 943 6667
all 6668
all 6669
all 6670
spec 973 6573 986
spec 6671 6644 6672
spec 6664 57 6673
spec 6659 6573 6674
spec 6654 0 6675
mp 924 6676 992
spec 1599 8 1619
mp 1239 6678 1293
mp 812 6679 919
mp 6648 6677 6680
= 0 6645
= 57 6643
+ 4096 0
= 6641 6684
imp 105 6685
imp 4209 6686
spec 1823 0 1824
spec 1822 6643 6688
spec 6687 6645 6689
= 57 6573
spec 1832 6573 1834
spec 1838 57 1844
mp 1866 6693 1877
mp 6691 6692 6694
mp 6683 6690 6695
= 0 4099
= 4099 0
+ 0 6644
= 4365 11
= 4098 0
= 4098 2
refl 6644
law 6703
subst 6702 796 1 1943 6704
subst 6701 1238 1 1905 6705
refl 6699
law 6707
subst 6700 6644 1 6706 6708
+ 0 4098
= 4099 6710
refl 6645
law 6712
subst 6711 61 0 2007 6713
subst 6698 6699 2 6709 6714
subst 6698 2 0 1970 6715
subst 6697 6645 0 6716 6713
mp 6682 6696 6717
subst 6642 6646 6574 6681 6718
spec 353 0 592
subst 6640 221 6574 6719 6720
mp 6617 6639 6721
= 1652 0
+ 785 1
+ 54 6724
+ 6643 6725
+ 6573 6724
= 6727 6575
+ 54 4395
+ 6649 6729
= 6730 6581
imp 4438 6731
imp 1239 6732
= 4439 8
= 4442 1253
imp 6734 6735
imp 1239 6736
all 6737
= 4448 372
imp 4446 6739
imp 1258 6740
all 6741
all 6742
+ 1344 884
= 6744 372
imp 6598 6745
imp 1258 6746
all 6747
all 6748
all 6749
spec 1286 6573 1287
spec 6750 6724 6751
spec 6743 1 6752
spec 6738 6575 6753
spec 6733 0 6754
mp 1239 6755 1293
spec 1390 8 1410
mp 924 6757 992
mp 812 6758 919
mp 6728 6756 6759
= 8 6725
= 1652 6684
imp 281 6762
imp 4209 6763
= 1102 11
imp 1807 6765
imp 1812 6766
all 6767
spec 1823 8 1824
spec 6768 6643 6769
spec 6764 6725 6770
mp 6683 6771 6695
= 0 4396
= 4396 0
+ 1 6724
= 4491 5
= 4395 0
= 4395 2
refl 6724
law 6779
subst 6778 785 8 2348 6780
subst 6777 2338 8 2340 6781
refl 6775
law 6783
subst 6776 6724 8 6782 6784
+ 0 4395
= 4396 6786
refl 6725
law 6788
subst 6787 54 1 1954 6789
subst 6774 6775 2332 6785 6790
subst 6774 2332 8 2333 6791
subst 6773 6725 8 6792 6789
mp 6761 6772 6793
subst 6723 6726 6576 6760 6794
spec 353 8 592
subst 6619 6641 6576 6795 6796
mp 6616 6722 6797
subst 6572 6577 6570 6615 6798
refl 6560
law 6800
subst 6571 6560 6570 6799 6801
+ 61 6575
+ 6803 6643
+ 6575 6573
= 6805 6569
+ 61 3928
+ 6807 6649
= 6808 6583
imp 4574 6809
imp 812 6810
= 4575 8
= 4578 850
imp 6812 6813
imp 812 6814
all 6815
= 4585 372
imp 4583 6817
imp 855 6818
all 6819
all 6820
+ 814 113
= 6822 8
+ 1047 884
= 6824 372
imp 6823 6825
imp 855 6826
all 6827
all 6828
all 6829
spec 900 6575 913
spec 6830 6573 6831
spec 6821 57 6832
spec 6816 6569 6833
spec 6811 0 6834
mp 812 6835 919
spec 4616 8 4628
mp 812 6837 919
mp 4033 6838 4062
mp 6806 6836 6839
= 12 6803
= 6512 4529
+ 4529 0
= 6567 6843
imp 1829 6844
imp 6842 6845
= 6529 8
+ 6529 57
= 6848 11
imp 1829 6849
imp 6847 6850
all 6851
= 6547 8
+ 6547 20
= 6854 11
imp 281 6855
imp 6853 6856
all 6857
all 6858
spec 351 12 592
spec 6859 57 6860
spec 6852 6803 6861
spec 6846 6643 6862
= 6512 0
+ 57 11
+ 57 21
= 6866 0
+ 61 6724
+ 6643 6868
+ 61 4395
+ 6649 6870
= 6871 6807
imp 4438 6872
imp 924 6873
= 4694 850
imp 6734 6875
imp 924 6876
all 6877
= 4699 372
imp 4446 6879
imp 943 6880
all 6881
all 6882
spec 6671 6724 6672
spec 6883 57 6884
spec 6878 6575 6885
spec 6874 0 6886
mp 924 6887 992
mp 6728 6888 6759
= 11 6868
= 6866 6684
imp 5389 6891
imp 4209 6892
+ 57 345
= 6894 11
imp 3177 6895
imp 1812 6896
all 6897
spec 1823 11 1824
spec 6898 6643 6899
spec 6893 6868 6900
mp 6683 6901 6695
+ 6725 6645
+ 6724 6644
= 6904 6724
+ 6729 6650
= 6906 6870
imp 4769 6907
imp 924 6908
= 4770 8
= 4772 850
imp 6910 6911
imp 924 6912
all 6913
= 4777 372
imp 4776 6915
imp 943 6916
all 6917
all 6918
+ 1168 113
= 6920 8
+ 1345 957
= 6922 372
imp 6921 6923
imp 943 6924
all 6925
all 6926
all 6927
spec 973 6724 986
spec 6928 6644 6929
spec 6919 57 6930
spec 6914 6724 6931
spec 6909 0 6932
mp 924 6933 992
spec 2979 8 2999
mp 812 6935 919
mp 1239 6936 1293
mp 6905 6934 6937
= 20 4396
+ 4396 0
= 21 6940
imp 105 6941
imp 6939 6942
spec 349 6725 5478
spec 6943 6645 6944
mp 6761 6945 6793
mp 6682 6946 6717
subst 5389 6903 6868 6938 6947
mp 6890 6902 6948
subst 6867 6869 6803 6889 6949
spec 353 11 592
subst 6864 6865 6803 6950 6951
mp 6841 6863 6952
mp 6683 6953 6695
subst 6568 6804 6570 6840 6954
subst 6568 6570 6560 6802 6955
mp 6565 6566 6956
intro 6957
mp 6528 6563 6958
= 6536 136
imp 6960 95
all 6961
imp 6962 95
imp 6507 6963
imp 303 6964
= 259 128
imp 6966 95
all 6967
imp 6968 95
+ 6630 0
= 6970 4839
imp 6971 95
all 6972
imp 6973 95
imp 109 6974
imp 6969 6975
all 6976
= 3670 136
imp 6978 95
all 6979
imp 6980 95
imp 109 6981
imp 698 6982
all 6983
all 6984
spec 145 185 592
spec 6985 8 6986
spec 6977 9 6987
spec 6965 0 6988
mp 231 6989 592
mp 178 6990 592
mp 6524 6959 6991
mp 6517 6518 6992
intro 6993
mp 341 6511 6994
intro 6995
gen 6996
gen 6997
spec 6503 237 6998
spec 6501 113 6999
mp 597 7000 592
mp 531 592 7001
mp 532 6500 7002
intro 7003
= 598 362
imp 7005 95
all 7006
imp 7007 95
= 221 599
imp 7009 95
all 7010
imp 7011 95
imp 4906 7012
imp 231 479
all 7014
= 28 1
imp 7016 95
all 7017
imp 7018 95
imp 7019 95
imp 122 95
imp 7021 322
spec 233 8 592
spec 7022 1 7023
s 1897
+ 7025 0
= 7026 1897
imp 7027 95
all 7028
imp 7029 95
spec 173 2338 592
+ 9 20
+ 7032 0
= 7033 1897
imp 7034 95
all 7035
imp 7036 95
= 7026 7032
imp 7038 95
all 7039
imp 7040 95
s 2382
+ 7042 0
+ 160 113
= 7043 7044
imp 7045 95
all 7046
imp 7047 95
+ 7044 0
= 7049 8
imp 7050 95
all 7051
imp 7052 95
= 7043 8
imp 7054 95
all 7055
imp 7056 95
imp 7053 7057
imp 7048 7058
s 2038
+ 7060 0
= 7061 20
imp 7062 95
all 7063
imp 7064 95
= 7061 8
imp 7066 95
all 7067
imp 7068 95
imp 109 7069
imp 7065 7070
all 7071
+ 185 8
s 2338
spec 126 7074 592
spec 7072 7073 7075
spec 7059 2338 7076
+ 7074 0
= 7078 7073
spec 7039 0 592
+ 7025 8
= 7081 0
= 0 7032
= 7032 0
+ 6574 6725
+ 6580 6729
= 7086 6807
imp 4438 7087
imp 812 7088
+ 3991 4441
= 7090 850
imp 6734 7091
imp 812 7092
all 7093
+ 4000 4447
= 7095 372
imp 4446 7096
imp 855 7097
all 7098
all 7099
spec 6605 6724 6606
spec 7100 57 7101
spec 7094 6575 7102
spec 7089 0 7103
mp 812 7104 919
mp 6728 7105 6759
= 7032 6620
imp 281 7107
imp 6618 7108
= 7044 11
imp 1807 7110
imp 6624 7111
all 7112
spec 6635 8 6636
spec 7113 6574 7114
spec 7109 6725 7115
mp 6617 7116 6721
mp 6761 7117 6793
subst 7084 7085 6803 7106 7118
refl 7073
law 7120
subst 7083 7073 6803 7119 7121
+ 6576 6645
+ 6575 6644
= 7124 6575
+ 3928 4098
= 7126 3928
+ 6581 6650
= 7128 6807
imp 7127 7129
imp 924 7130
= 5845 8
+ 3992 4153
= 7133 850
imp 7132 7134
imp 924 7135
all 7136
= 1040 8
+ 4001 4160
= 7139 372
imp 7138 7140
imp 943 7141
all 7142
all 7143
+ 1044 957
= 7145 372
imp 6823 7146
imp 943 7147
all 7148
all 7149
all 7150
spec 973 6575 986
spec 7151 6644 7152
spec 7144 57 7153
spec 7137 6575 7154
spec 7131 0 7155
mp 924 7156 992
spec 1091 8 1114
mp 812 7158 919
mp 812 7159 919
mp 7125 7157 7160
= 7074 6576
= 7025 3929
+ 3929 0
= 7081 7164
imp 105 7165
imp 7163 7166
= 7042 8
+ 7042 20
= 7169 11
imp 281 7170
imp 7168 7171
all 7172
= 7060 8
+ 7060 20
= 7175 11
imp 281 7176
imp 7174 7177
all 7178
all 7179
spec 351 7074 592
spec 7180 0 7181
spec 7173 6576 7182
spec 7167 6645 7183
= 7025 0
+ 57 2338
+ 57 1897
= 7187 0
= 2338 6725
= 1897 0
= 7187 6684
imp 7190 7191
imp 4209 7192
= 2382 0
+ 57 2382
= 7195 11
imp 7194 7196
imp 1812 7197
all 7198
spec 1823 2338 1824
spec 7199 6643 7200
spec 7193 6725 7201
mp 6683 7202 6695
+ 54 6644
+ 6725 7204
+ 54 4098
+ 6729 7206
= 7207 6729
imp 4769 7208
imp 1239 7209
+ 4441 4267
= 7211 1253
imp 6910 7212
imp 1239 7213
all 7214
+ 4447 4273
= 7216 372
imp 4776 7217
imp 1258 7218
all 7219
all 7220
+ 1345 884
= 7222 372
imp 6921 7223
imp 1258 7224
all 7225
all 7226
all 7227
spec 1286 6724 1287
spec 7228 6644 7229
spec 7221 1 7230
spec 7215 6724 7231
spec 7210 0 7232
mp 1239 7233 1293
mp 6905 7234 6937
= 1 7204
= 1897 6940
imp 2612 7237
imp 6939 7238
= 2382 11
imp 2612 7240
imp 280 7241
all 7242
spec 2325 1 2326
spec 7243 6725 7244
spec 7239 7204 7245
mp 6761 7246 6793
= 1 6644
spec 3564 6644 3565
spec 3569 1 3570
mp 3582 7250 3588
mp 7248 7249 7251
mp 7236 7247 7252
subst 7190 7205 6725 7235 7253
mp 7189 7203 7254
subst 7188 6726 6576 6760 7255
spec 353 2338 592
subst 7185 7186 6576 7256 7257
mp 7162 7184 7258
mp 6682 7259 6717
subst 7082 7123 6803 7161 7260
subst 7082 6803 7073 7122 7261
mp 7079 7080 7262
intro 7263
mp 7041 7077 7264
= 7049 136
imp 7266 95
all 7267
imp 7268 95
imp 122 7269
imp 303 7270
spec 6977 8 6987
spec 7271 1 7272
mp 231 7273 592
mp 7019 7274 592
mp 7037 7265 7275
mp 7030 7031 7276
intro 7277
mp 7020 7024 7278
intro 7279
gen 7280
gen 7281
spec 7015 237 7282
spec 7013 128 7283
mp 7008 7284 592
mp 522 592 7285
mp 526 7004 7286
intro 7287
mp 591 592 7288
= 129 599
imp 7290 95
all 7291
imp 7292 95
imp 281 567
imp 541 7294
imp 7293 7295
= 545 620
imp 7297 95
all 7298
imp 7299 95
+ 128 362
= 4897 7301
imp 105 4928
imp 7302 7303
imp 7300 7304
all 7305
= 114 642
imp 7307 95
all 7308
imp 7309 95
+ 20 599
= 4920 7311
= 28 620
imp 7313 95
all 7314
imp 7315 95
imp 105 7316
imp 7312 7317
imp 7310 7318
all 7319
all 7320
= 114 664
imp 7322 95
all 7323
imp 7324 95
= 4932 3872
= 28 128
imp 7327 95
all 7328
imp 7329 95
imp 105 7330
imp 7326 7331
imp 7325 7332
all 7333
all 7334
all 7335
= 114 237
imp 7337 95
all 7338
imp 7339 95
= 129 3872
imp 7341 7331
imp 7340 7342
all 7343
all 7344
all 7345
all 7346
= 236 20
imp 7348 95
all 7349
imp 7350 95
imp 7351 95
spec 709 8 710
+ 3894 8
+ 7354 20
s 7355
+ 7356 0
= 7357 7355
imp 7358 95
all 7359
imp 7360 95
+ 3873 0
+ 7362 8
spec 173 7363 592
+ 113 629
+ 7365 20
+ 7366 235
+ 7367 0
= 7368 7355
imp 7369 95
all 7370
imp 7371 95
= 7357 7367
imp 7373 95
all 7374
imp 7375 95
+ 362 4859
+ 7377 20
+ 7378 113
s 7379
+ 7380 0
+ 128 6226
+ 7382 113
+ 7383 238
= 7381 7384
imp 7385 95
all 7386
imp 7387 95
+ 7384 0
= 7389 8
imp 7390 95
all 7391
imp 7392 95
= 7381 8
imp 7394 95
all 7395
imp 7396 95
imp 7393 7397
imp 7388 7398
+ 237 362
+ 599 7400
+ 7401 113
+ 7402 128
s 7403
+ 7404 0
= 7405 20
imp 7406 95
all 7407
imp 7408 95
= 7405 8
imp 7410 95
all 7411
imp 7412 95
imp 109 7413
imp 7409 7414
all 7415
+ 20 129
+ 7417 8
+ 7418 258
s 7363
spec 126 7420 592
spec 7416 7419 7421
spec 7399 7363 7422
+ 7420 1
= 7424 7419
spec 7374 1 592
+ 7356 1
= 7427 0
= 0 7367
= 7367 0
+ 61 5194
+ 796 5036
+ 54 7432
+ 7431 7433
+ 5194 7432
= 7435 792
+ 786 5046
+ 355 5047
+ 7437 7438
= 7439 826
+ 61 7437
+ 54 7438
+ 7441 7442
= 7443 831
imp 7440 7444
imp 812 7445
+ 787 5057
+ 797 5058
+ 7447 7448
= 7449 8
+ 61 7447
+ 54 7448
+ 7451 7452
= 7453 850
imp 7450 7454
imp 812 7455
all 7456
+ 788 5069
+ 835 1197
+ 818 7459
+ 802 7460
+ 7458 7461
= 7462 8
+ 61 7458
+ 54 7461
+ 7464 7465
= 7466 372
imp 7463 7467
imp 855 7468
all 7469
all 7470
+ 835 3224
+ 813 7472
+ 7473 113
= 7474 8
+ 61 7473
+ 7476 884
= 7477 372
imp 7475 7478
imp 855 7479
all 7480
all 7481
all 7482
spec 900 5194 913
spec 7483 7432 7484
spec 7471 57 7485
spec 7457 792 7486
spec 7446 0 7487
mp 812 7488 919
= 5048 825
= 5052 930
imp 7490 7491
imp 812 7492
= 5063 850
imp 5060 7494
imp 812 7495
all 7496
+ 5069 7460
= 7498 8
+ 54 7460
+ 5072 7500
= 7501 372
imp 7499 7502
imp 855 7503
all 7504
all 7505
+ 7472 113
= 7507 8
+ 61 7472
+ 7509 884
= 7510 372
imp 7508 7511
imp 855 7512
all 7513
all 7514
all 7515
spec 900 5035 913
spec 7516 5036 7517
spec 7506 57 7518
spec 7497 791 7519
spec 7493 8 7520
mp 812 7521 919
= 5096 824
= 5100 1001
imp 7523 7524
imp 812 7525
= 5109 850
imp 5106 7527
imp 812 7528
all 7529
+ 1202 7459
= 7531 8
+ 54 7459
+ 5117 7533
= 7534 372
imp 7532 7535
imp 855 7536
all 7537
all 7538
+ 61 3224
+ 7540 884
= 7541 372
imp 3306 7542
imp 855 7543
all 7544
all 7545
all 7546
spec 900 1157 913
spec 7547 3949 7548
spec 7539 57 7549
spec 7530 790 7550
spec 7526 20 7551
mp 812 7552 919
= 5139 814
= 5141 1047
imp 7554 7555
imp 924 7556
= 5148 850
imp 5147 7558
imp 924 7559
all 7560
+ 1201 1197
= 7562 8
+ 61 1197
+ 1362 7564
= 7565 372
imp 7563 7566
imp 943 7567
all 7568
all 7569
spec 3343 1151 3344
spec 7570 57 7571
spec 7561 789 7572
spec 7557 113 7573
mp 924 7574 992
spec 5172 128 5185
mp 812 7576 919
mp 924 7577 992
mp 5134 7575 7578
mp 5089 7553 7579
mp 5038 7522 7580
mp 7436 7489 7581
= 258 7433
= 7418 7431
+ 785 7437
= 7366 7585
+ 7585 0
= 7367 7587
imp 4075 7588
imp 7586 7589
= 7383 8
= 238 0
= 7384 11
imp 7592 7593
imp 7591 7594
all 7595
+ 599 113
+ 237 7597
+ 7598 128
= 7599 8
+ 7599 20
= 7601 11
imp 281 7602
imp 7600 7603
all 7604
all 7605
spec 351 7418 592
spec 7606 258 7607
spec 7596 7431 7608
spec 7590 7433 7609
= 7366 0
+ 796 5035
+ 61 7612
+ 7613 2092
+ 7612 2091
= 7615 5194
+ 355 5046
+ 7617 2098
= 7618 7437
+ 61 7617
+ 7620 2102
= 7621 7441
imp 7619 7622
imp 812 7623
+ 797 5057
+ 7625 2108
= 7626 8
+ 61 7625
+ 7628 2112
= 7629 850
imp 7627 7630
imp 812 7631
all 7632
+ 802 5069
+ 7634 2119
= 7635 8
+ 61 7634
+ 7637 2123
= 7638 372
imp 7636 7639
imp 855 7640
all 7641
all 7642
+ 818 7472
+ 7644 113
= 7645 8
+ 61 7644
+ 7647 884
= 7648 372
imp 7646 7649
imp 855 7650
all 7651
all 7652
all 7653
spec 900 7612 913
spec 7654 2091 7655
spec 7643 57 7656
spec 7633 5194 7657
spec 7624 0 7658
mp 812 7659 919
+ 5035 1447
= 7661 5035
+ 5046 1454
= 7663 5046
+ 54 5046
+ 7665 2155
= 7666 5050
imp 7664 7667
imp 924 7668
+ 5057 1465
= 7670 8
+ 54 5057
+ 7672 2163
= 7673 850
imp 7671 7674
imp 924 7675
all 7676
+ 5069 1477
= 7678 8
+ 54 5069
+ 7680 2172
= 7681 372
imp 7679 7682
imp 943 7683
all 7684
all 7685
+ 54 7472
+ 7687 957
= 7688 372
imp 7508 7689
imp 943 7690
all 7691
all 7692
all 7693
spec 973 5035 986
spec 7694 1447 7695
spec 7686 57 7696
spec 7677 5035 7697
spec 7669 8 7698
mp 924 7699 992
+ 1157 1446
= 7701 1157
+ 1169 1453
= 7703 1169
+ 5098 1538
= 7705 5098
imp 7704 7706
imp 812 7707
+ 1185 1464
= 7709 8
+ 5107 1545
= 7711 850
imp 7710 7712
imp 812 7713
all 7714
+ 1202 1476
= 7716 8
+ 5117 1553
= 7718 372
imp 7717 7719
imp 855 7720
all 7721
all 7722
spec 7547 1446 7548
spec 7723 57 7724
spec 7715 1157 7725
spec 7708 20 7726
mp 812 7727 919
+ 1345 1569
= 7729 1345
imp 2940 7730
imp 1239 7731
+ 1353 1576
= 7733 1253
imp 2946 7734
imp 1239 7735
all 7736
+ 1362 1584
= 7738 372
imp 2953 7739
imp 1258 7740
all 7741
all 7742
+ 3336 884
= 7744 372
imp 2961 7745
imp 1258 7746
all 7747
all 7748
all 7749
spec 1286 1156 1287
spec 7750 803 7751
spec 7743 1 7752
spec 7737 1156 7753
spec 7732 113 7754
mp 1239 7755 1293
mp 2938 7756 3002
mp 7702 7728 7757
mp 7662 7700 7758
mp 7616 7660 7759
= 7417 7613
+ 785 7617
= 7365 7762
+ 7762 0
= 7366 7764
imp 281 7765
imp 7763 7766
= 7382 8
= 7383 11
imp 1807 7769
imp 7768 7770
all 7771
= 7598 8
+ 7598 20
= 7774 11
imp 281 7775
imp 7773 7776
all 7777
all 7778
spec 351 7417 592
spec 7779 8 7780
spec 7772 7613 7781
spec 7767 2092 7782
= 7365 0
+ 61 1159
+ 1659 7785
+ 1658 1159
= 7787 7612
+ 1666 1171
= 7789 7617
+ 61 1171
+ 1670 7791
= 7792 7620
imp 7790 7793
imp 924 7794
+ 1678 1187
= 7796 8
+ 61 1187
+ 1682 7798
= 7799 850
imp 7797 7800
imp 924 7801
all 7802
+ 1691 1204
= 7804 8
+ 61 1204
+ 1695 7806
= 7807 372
imp 7805 7808
imp 943 7809
all 7810
all 7811
+ 3407 957
= 7813 372
imp 3406 7814
imp 943 7815
all 7816
all 7817
all 7818
spec 973 1658 986
spec 7819 1159 7820
spec 7812 57 7821
spec 7803 7612 7822
spec 7795 0 7823
mp 924 7824 992
= 5231 5046
+ 1725 1243
= 7827 7665
imp 7826 7828
imp 1239 7829
+ 1733 1251
= 7831 1253
imp 5239 7832
imp 1239 7833
all 7834
+ 1690 1203
= 7836 8
+ 1742 1262
= 7838 372
imp 7837 7839
imp 1258 7840
all 7841
all 7842
+ 3446 884
= 7844 372
imp 3445 7845
imp 1258 7846
all 7847
all 7848
all 7849
spec 1286 1657 1287
spec 7850 1158 7851
spec 7843 1 7852
spec 7835 5035 7853
spec 7830 8 7854
mp 1239 7855 1293
= 5269 1169
= 5271 5098
imp 7857 7858
imp 812 7859
= 5278 850
imp 5277 7861
imp 812 7862
all 7863
+ 1476 1202
= 7865 8
+ 1779 1317
= 7867 372
imp 7866 7868
imp 855 7869
all 7870
all 7871
spec 3490 1157 3491
spec 7872 57 7873
spec 7864 1157 7874
spec 7860 20 7875
mp 812 7876 919
= 5307 1168
= 5309 1345
imp 7878 7879
imp 1239 7880
= 5316 1253
imp 5315 7882
imp 1239 7883
all 7884
+ 862 1201
= 7886 8
+ 1584 1362
= 7888 372
imp 7887 7889
imp 1258 7890
all 7891
all 7892
spec 3518 1156 3519
spec 7893 1 7894
spec 7885 1156 7895
spec 7881 113 7896
mp 1239 7897 1293
spec 5340 128 5360
mp 924 7899 992
mp 1239 7900 1293
mp 5302 7898 7901
mp 5264 7877 7902
mp 5224 7856 7903
mp 7788 7825 7904
= 129 7785
= 629 0
= 7365 3530
imp 7907 7908
imp 3529 7909
= 6226 0
= 7382 11
imp 7911 7912
imp 2320 7913
all 7914
spec 3544 129 3545
spec 7915 1659 7916
spec 7910 7785 7917
mp 1803 7918 1960
+ 1160 1449
+ 1159 1448
= 7921 1159
+ 1171 1455
= 7923 1171
+ 1175 1459
= 7925 7791
imp 7924 7926
imp 924 7927
+ 1187 1466
= 7929 8
+ 1191 1470
= 7931 850
imp 7930 7932
imp 924 7933
all 7934
+ 1204 1478
= 7936 8
+ 1208 1482
= 7938 372
imp 7937 7939
imp 943 7940
all 7941
all 7942
+ 3229 957
= 7944 372
imp 3228 7945
imp 943 7946
all 7947
all 7948
all 7949
spec 973 1159 986
spec 7950 1448 7951
spec 7943 57 7952
spec 7935 1159 7953
spec 7928 0 7954
mp 924 7955 992
+ 1158 1447
= 7957 1158
+ 1170 1454
= 7959 1170
+ 1243 1507
= 7961 1243
imp 7960 7962
imp 1239 7963
+ 1186 1465
= 7965 8
+ 1251 1514
= 7967 1253
imp 7966 7968
imp 1239 7969
all 7970
+ 1203 1477
= 7972 8
+ 1262 1522
= 7974 372
imp 7973 7975
imp 1258 7976
all 7977
all 7978
spec 3275 1447 3276
spec 7979 1 7980
spec 7971 1158 7981
spec 7964 8 7982
mp 1239 7983 1293
+ 1300 1538
= 7985 1300
imp 7704 7986
imp 1239 7987
+ 1308 1545
= 7989 1253
imp 7710 7990
imp 1239 7991
all 7992
+ 1317 1553
= 7994 372
imp 7717 7995
imp 1258 7996
all 7997
all 7998
spec 3314 1446 3315
spec 7999 1 8000
spec 7993 1157 8001
spec 7988 20 8002
mp 1239 8003 1293
mp 7702 8004 7757
mp 7958 7984 8005
mp 7922 7956 8006
= 629 3355
imp 105 8008
imp 3354 8009
spec 3370 0 3371
spec 6230 1160 8011
spec 8010 1449 8012
mp 1418 8013 2087
mp 1627 8014 2013
subst 7907 7920 7785 8007 8015
mp 7906 7919 8016
subst 7784 7786 7613 7905 8017
mp 7761 7783 8018
mp 2309 8019 2364
subst 7611 7614 7431 7760 8020
mp 7584 7610 8021
= 1814 0
+ 1656 2094
+ 1655 2093
= 8025 7432
+ 1664 2099
= 8027 7438
+ 1669 2103
= 8029 7442
imp 8028 8030
imp 1239 8031
+ 1676 2109
= 8033 8
+ 1681 2113
= 8035 1253
imp 8034 8036
imp 1239 8037
all 8038
+ 1689 2120
= 8040 8
+ 1694 2124
= 8042 372
imp 8041 8043
imp 1258 8044
all 8045
all 8046
spec 1713 2093 1714
spec 8047 1 8048
spec 8039 7432 8049
spec 8032 0 8050
mp 1239 8051 1293
= 5618 5047
= 5620 5051
imp 8053 8054
imp 1239 8055
= 5627 1253
imp 5626 8057
imp 1239 8058
all 8059
+ 1688 864
= 8061 8
+ 1741 2173
= 8063 372
imp 8062 8064
imp 1258 8065
all 8066
all 8067
spec 1758 805 1759
spec 8068 1 8069
spec 8060 5036 8070
spec 8056 8 8071
mp 1239 8072 1293
= 4124 3959
= 5653 5099
imp 8074 8075
imp 1239 8076
= 5660 1253
imp 5659 8078
imp 1239 8079
all 8080
+ 1198 863
= 8082 8
+ 1778 1017
= 8084 372
imp 8083 8085
imp 1258 8086
all 8087
all 8088
+ 1786 884
= 8090 372
imp 1325 8091
imp 1258 8092
all 8093
all 8094
all 8095
spec 1286 1152 1287
spec 8096 804 8097
spec 8089 1 8098
spec 8081 3949 8099
spec 8077 20 8100
mp 1239 8101 1293
= 4167 4009
imp 1568 8103
imp 924 8104
= 5688 850
imp 1575 8106
imp 924 8107
all 8108
+ 1361 1063
= 8110 372
imp 1583 8111
imp 943 8112
all 8113
all 8114
spec 2785 803 2786
spec 8115 57 8116
spec 8109 1151 8117
spec 8105 113 8118
mp 924 8119 992
mp 1566 8120 1622
mp 5648 8102 8121
mp 5611 8073 8122
mp 8026 8052 8123
= 1814 1808
imp 1813 8125
imp 1806 8126
= 901 11
imp 1422 8128
imp 1812 8129
all 8130
spec 1823 113 1824
spec 8131 1656 8132
spec 8127 2094 8133
mp 1804 8134 1882
mp 2308 8135 2428
subst 8023 8024 7433 8124 8136
spec 353 113 592
subst 4075 1102 7433 8137 8138
mp 7583 8022 8139
subst 7430 7434 793 7582 8140
refl 7419
law 8142
subst 7429 7419 793 8141 8143
= 7420 793
= 7356 2610
= 7427 2613
imp 2612 8147
imp 8146 8148
= 7380 8
+ 7380 1
= 8151 11
imp 2612 8152
imp 8150 8153
all 8154
= 7404 8
+ 7404 20
= 8157 11
imp 281 8158
imp 8156 8159
all 8160
all 8161
spec 351 7420 592
spec 8162 1 8163
spec 8155 793 8164
spec 8149 2436 8165
= 7356 0
+ 57 7363
+ 57 7355
= 8169 0
= 7363 2641
= 7355 0
= 8169 1808
imp 8172 8173
imp 1806 8174
= 7379 0
+ 57 7379
= 8177 11
imp 8176 8178
imp 1812 8179
all 8180
spec 1823 7363 1824
spec 8181 1656 8182
spec 8175 2641 8183
mp 1804 8184 1882
+ 796 2639
+ 61 8186
+ 8187 2092
+ 8186 2091
= 8189 2640
+ 355 2646
+ 8191 2098
= 8192 2647
+ 61 8191
+ 8194 2102
= 8195 2650
imp 8193 8196
imp 812 8197
+ 797 2656
+ 8199 2108
= 8200 8
+ 61 8199
+ 8202 2112
= 8203 850
imp 8201 8204
imp 812 8205
all 8206
+ 802 2667
+ 8208 2119
= 8209 8
+ 61 8208
+ 8211 2123
= 8212 372
imp 8210 8213
imp 855 8214
all 8215
all 8216
+ 818 2841
+ 8218 113
= 8219 8
+ 61 8218
+ 8221 884
= 8222 372
imp 8220 8223
imp 855 8224
all 8225
all 8226
all 8227
spec 900 8186 913
spec 8228 2091 8229
spec 8217 57 8230
spec 8207 2640 8231
spec 8198 0 8232
mp 812 8233 919
+ 54 2646
+ 8235 2155
= 8236 2695
imp 2862 8237
imp 924 8238
+ 54 2656
+ 8240 2163
= 8241 850
imp 2868 8242
imp 924 8243
all 8244
+ 54 2667
+ 8246 2172
= 8247 372
imp 2875 8248
imp 943 8249
all 8250
all 8251
+ 54 2841
+ 8253 957
= 8254 372
imp 2883 8255
imp 943 8256
all 8257
all 8258
all 8259
spec 973 2639 986
spec 8260 1447 8261
spec 8252 57 8262
spec 8245 2639 8263
spec 8239 8 8264
mp 924 8265 992
mp 2860 8266 3004
mp 8190 8234 8267
= 7362 8187
+ 785 8191
= 7354 8270
+ 8270 0
= 7355 8272
imp 281 8273
imp 8271 8274
= 7378 8
= 7379 11
imp 1807 8277
imp 8276 8278
all 8279
= 7402 8
+ 7402 20
= 8282 11
imp 281 8283
imp 8281 8284
all 8285
all 8286
spec 351 7362 592
spec 8287 8 8288
spec 8280 8187 8289
spec 8275 2092 8290
= 7354 0
+ 54 8186
+ 8293 1449
+ 8186 1448
= 8295 8186
+ 8191 1455
= 8297 8191
+ 54 8191
+ 8299 1459
= 8300 8194
imp 8298 8301
imp 924 8302
+ 8199 1466
= 8304 8
+ 54 8199
+ 8306 1470
= 8307 850
imp 8305 8308
imp 924 8309
all 8310
+ 8208 1478
= 8312 8
+ 54 8208
+ 8314 1482
= 8315 372
imp 8313 8316
imp 943 8317
all 8318
all 8319
+ 54 8218
+ 8321 957
= 8322 372
imp 8220 8323
imp 943 8324
all 8325
all 8326
all 8327
spec 973 8186 986
spec 8328 1448 8329
spec 8320 57 8330
spec 8311 8186 8331
spec 8303 0 8332
mp 924 8333 992
+ 8235 1507
= 8335 8235
imp 2862 8336
imp 1239 8337
+ 8240 1514
= 8339 1253
imp 2868 8340
imp 1239 8341
all 8342
+ 8246 1522
= 8344 372
imp 2875 8345
imp 1258 8346
all 8347
all 8348
+ 8253 884
= 8350 372
imp 2883 8351
imp 1258 8352
all 8353
all 8354
all 8355
spec 1286 2639 1287
spec 8356 1447 8357
spec 8349 1 8358
spec 8343 2639 8359
spec 8338 8 8360
mp 1239 8361 1293
mp 2860 8362 3004
mp 8296 8334 8363
= 3873 8293
+ 796 8191
= 3894 8366
+ 8366 0
= 7354 8368
imp 105 8369
imp 8367 8370
= 7377 8
= 7378 11
imp 281 8373
imp 8372 8374
all 8375
= 7401 8
+ 7401 20
= 8378 11
imp 281 8379
imp 8377 8380
all 8381
all 8382
spec 351 3873 592
spec 8383 0 8384
spec 8376 8293 8385
spec 8371 1449 8386
= 3894 0
+ 786 804
+ 796 8389
+ 54 8390
+ 1160 8391
+ 1159 8390
= 8393 8186
+ 787 820
+ 355 8395
+ 1171 8396
= 8397 8191
+ 54 8396
+ 1175 8399
= 8400 8299
imp 8398 8401
imp 1239 8402
+ 788 842
+ 797 8404
+ 1187 8405
= 8406 8
+ 54 8405
+ 1191 8408
= 8409 1253
imp 8407 8410
imp 1239 8411
all 8412
+ 813 863
+ 802 8414
+ 1204 8415
= 8416 8
+ 54 8415
+ 1208 8418
= 8419 372
imp 8417 8420
imp 1258 8421
all 8422
all 8423
spec 3236 8390 3237
spec 8424 1 8425
spec 8413 8186 8426
spec 8403 0 8427
mp 1239 8428 1293
+ 1158 8389
= 8430 2639
+ 1170 8395
= 8432 2646
+ 54 8395
+ 1243 8434
= 8435 8235
imp 8433 8436
imp 1239 8437
+ 1186 8404
= 8439 8
+ 54 8404
+ 1251 8441
= 8442 1253
imp 8440 8443
imp 1239 8444
all 8445
+ 1203 8414
= 8447 8
+ 54 8414
+ 1262 8449
= 8450 372
imp 8448 8451
imp 1258 8452
all 8453
all 8454
spec 3275 8389 3276
spec 8455 1 8456
spec 8446 2639 8457
spec 8438 8 8458
mp 1239 8459 1293
= 4747 2734
imp 3285 8461
imp 924 8462
+ 61 842
+ 1308 8464
= 8465 850
imp 3291 8466
imp 924 8467
all 8468
+ 61 863
+ 1317 8470
= 8471 372
imp 3298 8472
imp 943 8473
all 8474
all 8475
+ 3307 957
= 8477 372
imp 3306 8478
imp 943 8479
all 8480
all 8481
all 8482
spec 973 1157 986
spec 8483 804 8484
spec 8476 57 8485
spec 8469 2638 8486
spec 8463 20 8487
mp 924 8488 992
mp 3283 8489 3350
mp 8431 8460 8490
mp 8394 8429 8491
= 3872 8391
= 3893 0
= 3894 3355
imp 8494 8495
imp 3354 8496
= 4859 0
= 7377 11
imp 8498 8499
imp 3359 8500
all 8501
spec 3370 3872 3371
spec 8502 1160 8503
spec 8497 8391 8504
mp 1418 8505 2087
+ 1659 2094
+ 1658 2093
= 8508 8390
+ 1666 2099
= 8510 8396
+ 1670 2103
= 8512 8399
imp 8511 8513
imp 1239 8514
+ 1678 2109
= 8516 8
+ 1682 2113
= 8518 1253
imp 8517 8519
imp 1239 8520
all 8521
+ 1691 2120
= 8523 8
+ 1695 2124
= 8525 372
imp 8524 8526
imp 1258 8527
all 8528
all 8529
spec 3414 2093 3415
spec 8530 1 8531
spec 8522 8390 8532
spec 8515 0 8533
mp 1239 8534 1293
+ 1657 805
= 8536 8389
+ 1665 821
= 8538 8395
+ 1725 2156
= 8540 8434
imp 8539 8541
imp 1239 8542
+ 1677 843
= 8544 8
+ 1733 2164
= 8546 1253
imp 8545 8547
imp 1239 8548
all 8549
+ 1690 864
= 8551 8
+ 1742 2173
= 8553 372
imp 8552 8554
imp 1258 8555
all 8556
all 8557
spec 7850 805 7851
spec 8558 1 8559
spec 8550 8389 8560
spec 8543 8 8561
mp 1239 8562 1293
= 4242 4126
imp 2199 8564
imp 812 8565
+ 1772 1008
= 8567 850
imp 2205 8568
imp 812 8569
all 8570
+ 1779 1017
= 8572 372
imp 2212 8573
imp 855 8574
all 8575
all 8576
spec 3490 804 3491
spec 8577 57 8578
spec 8571 804 8579
spec 8566 20 8580
mp 812 8581 919
mp 2197 8582 2304
mp 8537 8563 8583
mp 8509 8535 8584
= 3893 3530
imp 1813 8586
imp 3529 8587
= 4859 11
imp 1422 8589
imp 2320 8590
all 8591
spec 3544 113 3545
spec 8592 1659 8593
spec 8588 2094 8594
mp 1803 8595 1960
mp 2308 8596 2428
subst 8494 8507 8391 8585 8597
mp 8493 8506 8598
subst 8388 8392 8293 8492 8599
mp 8365 8387 8600
mp 1627 8601 2013
subst 8292 8294 8187 8364 8602
mp 8269 8291 8603
mp 2309 8604 2364
subst 8172 8188 2641 8268 8605
mp 8171 8185 8606
subst 8170 2642 793 2795 8607
spec 353 7363 592
subst 8167 8168 793 8608 8609
mp 8145 8166 8610
mp 2608 8611 3593
subst 7428 2437 793 2607 8612
subst 7428 793 7419 8144 8613
mp 7425 7426 8614
intro 8615
mp 7376 7423 8616
+ 7366 0
= 8618 7354
imp 8619 95
all 8620
imp 8621 95
+ 7383 0
= 8623 7378
imp 8624 95
all 8625
imp 8626 95
+ 7378 8
= 7389 8628
imp 8629 95
all 8630
imp 8631 95
imp 703 8632
imp 8627 8633
+ 7599 0
= 8635 7402
imp 8636 95
all 8637
imp 8638 95
+ 7601 0
+ 7402 8
= 8640 8641
imp 8642 95
all 8643
imp 8644 95
imp 109 8645
imp 8639 8646
all 8647
+ 620 128
+ 362 8649
+ 8650 237
+ 8651 0
= 8652 113
imp 8653 95
all 8654
imp 8655 95
+ 8651 20
+ 8657 0
= 8658 136
imp 8659 95
all 8660
imp 8661 95
imp 109 8662
imp 8656 8663
all 8664
all 8665
spec 145 7418 592
spec 8666 7362 8667
spec 8648 258 8668
spec 8634 8 8669
+ 7365 0
= 8671 3894
imp 8672 95
all 8673
imp 8674 95
+ 7382 0
= 8676 7377
imp 8677 95
all 8678
imp 8679 95
+ 7377 8
= 8623 8681
imp 8682 95
all 8683
imp 8684 95
imp 122 8685
imp 8680 8686
+ 7598 0
= 8688 7401
imp 8689 95
all 8690
imp 8691 95
+ 7774 0
+ 7401 8
= 8693 8694
imp 8695 95
all 8696
imp 8697 95
imp 109 8698
imp 8692 8699
all 8700
+ 8650 0
= 8702 113
imp 8703 95
all 8704
imp 8705 95
+ 8650 20
+ 8707 0
= 8708 136
imp 8709 95
all 8710
imp 8711 95
imp 109 8712
imp 8706 8713
all 8714
all 8715
spec 145 7417 592
spec 8716 3873 8717
spec 8701 8 8718
spec 8687 0 8719
+ 629 0
= 8721 3893
imp 8722 95
all 8723
imp 8724 95
+ 6226 0
= 8726 8
imp 8727 95
all 8728
imp 8729 95
= 8676 3719
imp 8731 95
all 8732
imp 8733 95
imp 8730 8734
imp 531 8735
= 545 599
imp 8737 95
all 8738
imp 8739 95
+ 3539 0
= 8741 3727
imp 8742 95
all 8743
imp 8744 95
imp 109 8745
imp 8740 8746
all 8747
= 534 113
imp 8749 95
all 8750
imp 8751 95
= 8726 136
imp 8753 95
all 8754
imp 8755 95
imp 109 8756
imp 8752 8757
all 8758
all 8759
spec 145 20 592
spec 8760 128 8761
spec 8748 129 8762
spec 8736 3872 8763
mp 7340 8764 592
imp 7907 8730
spec 111 129 592
spec 8766 3872 8767
mp 7341 8768 592
mp 8725 8765 8769
mp 8675 8720 8770
imp 281 122
spec 111 8 592
spec 8772 0 8773
mp 105 8774 592
mp 109 8771 8775
mp 8622 8670 8776
mp 7351 8777 592
mp 7372 8617 8778
mp 7361 7364 8779
intro 8780
mp 7352 7353 8781
intro 8782
intro 8783
intro 8784
gen 8785
gen 8786
gen 8787
gen 8788
gen 8789
spec 7347 237 8790
spec 7336 128 8791
spec 7321 20 8792
spec 7306 8 8793
spec 7296 0 8794
mp 567 8795 592
mp 547 8796 592
mp 105 8797 592
intro 8798
= 619 599
imp 8800 95
all 8801
imp 8802 95
+ 599 599
= 3804 8804
imp 8805 95
all 8806
imp 8807 95
imp 628 8808
imp 8803 8809
= 161 620
imp 8811 95
all 8812
imp 8813 95
+ 620 620
= 3817 8815
imp 8816 95
all 8817
imp 8818 95
imp 650 8819
imp 8814 8820
all 8821
+ 113 113
= 3817 8823
imp 8824 95
all 8825
imp 8826 95
imp 410 8827
imp 303 8828
all 8829
all 8830
+ 8823 0
= 8832 3815
imp 8833 95
all 8834
imp 8835 95
imp 8836 95
+ 128 128
+ 8838 0
= 8839 8
imp 8840 95
all 8841
imp 8842 95
imp 8843 95
= 10 8838
imp 8845 95
all 8846
imp 8847 95
imp 8844 8848
+ 20 20
spec 233 8850 592
spec 8849 16 8851
+ 8823 3815
s 8853
+ 8854 0
= 8855 8853
imp 8856 95
all 8857
imp 8858 95
+ 8850 16
spec 173 8860 592
+ 160 8
+ 8862 8823
+ 8863 0
= 8864 8853
imp 8865 95
all 8866
imp 8867 95
= 8855 8863
imp 8869 95
all 8870
imp 8871 95
+ 8838 3872
s 8873
+ 8874 0
+ 6630 8838
= 8875 8876
imp 8877 95
all 8878
imp 8879 95
+ 8876 0
= 8881 8
imp 8882 95
all 8883
imp 8884 95
= 8875 8
imp 8886 95
all 8887
imp 8888 95
imp 8885 8889
imp 8880 8890
+ 237 237
+ 8892 3893
s 8893
+ 8894 0
= 8895 20
imp 8896 95
all 8897
imp 8898 95
= 8895 8
imp 8900 95
all 8901
imp 8902 95
imp 109 8903
imp 8899 8904
all 8905
+ 10 8850
s 8860
spec 126 8908 592
spec 8906 8907 8909
spec 8891 8860 8910
+ 8908 1
= 8912 8907
spec 8870 1 592
+ 8854 1
= 8915 0
* 3919 20
+ 8917 57
+ 785 8918
+ 61 8919
= 0 8863
= 8863 0
+ 8917 1
+ 796 8923
+ 54 8924
+ 3927 8925
+ 3926 8924
= 8927 8919
* 3919 113
+ 8929 1
+ 355 8930
+ 3935 8931
+ 8929 57
+ 786 8933
= 8932 8934
+ 54 8931
+ 3942 8936
+ 61 8934
= 8937 8938
imp 8935 8939
imp 812 8940
* 3919 128
+ 8942 1
+ 797 8943
+ 3949 8944
= 8945 8
+ 54 8944
+ 3952 8947
= 8948 850
imp 8946 8949
imp 812 8950
all 8951
* 3919 237
+ 8953 1
+ 802 8954
+ 3959 8955
= 8956 8
+ 54 8955
+ 3962 8958
= 8959 372
imp 8957 8960
imp 855 8961
all 8962
all 8963
spec 3980 8924 3981
spec 8964 57 8965
spec 8952 8919 8966
spec 8941 0 8967
mp 812 8968 919
+ 3925 8923
= 8970 8918
+ 3934 8930
= 8972 8933
+ 54 8930
+ 3991 8974
+ 61 8933
= 8975 8976
imp 8973 8977
imp 812 8978
+ 1151 8943
= 8980 8
+ 54 8943
+ 4000 8982
= 8983 850
imp 8981 8984
imp 812 8985
all 8986
+ 1164 8954
= 8988 8
+ 54 8954
+ 4009 8990
= 8991 372
imp 8989 8992
imp 855 8993
all 8994
all 8995
spec 4025 8923 4026
spec 8996 57 8997
spec 8987 8918 8998
spec 8979 8 8999
mp 812 9000 919
+ 1 3919
= 9002 3919
* 3919 0
+ 9004 1
+ 1385 9005
+ 9004 57
= 9006 9007
imp 812 9008
imp 9003 9009
+ 9004 8
= 9006 9011
imp 1092 9012
imp 9003 9013
all 9014
= 9002 20
= 9006 372
imp 1092 9017
imp 9016 9018
all 9019
all 9020
+ 9004 113
+ 1385 9022
= 9023 372
imp 1103 9024
imp 9016 9025
all 9026
all 9027
all 9028
+ 965 9022
= 9030 372
imp 366 9031
imp 9016 9032
all 9033
all 9034
all 9035
all 9036
spec 984 3919 985
spec 9037 57 9038
spec 9029 1 9039
spec 9021 3919 9040
spec 9015 57 9041
spec 9010 20 9042
spec 6 3919 592
mp 9003 9043 9044
mp 812 9045 919
mp 8971 9001 9046
mp 8928 8969 9047
= 8850 8925
= 10 3927
= 8862 4068
= 8823 0
= 8863 4070
imp 9052 9053
imp 9051 9054
= 6630 8
= 8838 0
= 8876 11
imp 9057 9058
imp 9056 9059
all 9060
+ 235 113
= 9062 8
+ 9062 20
= 9064 11
imp 281 9065
imp 9063 9066
all 9067
all 9068
spec 351 10 592
spec 9069 8850 9070
spec 9061 3927 9071
spec 9055 8925 9072
= 8862 0
+ 54 3926
+ 9075 4219
+ 3926 4218
= 9077 3926
+ 3935 4224
= 9079 3935
+ 54 3935
+ 9081 4227
= 9082 3942
imp 9080 9083
imp 924 9084
+ 3949 1446
= 9086 8
+ 5091 4234
= 9088 850
imp 9087 9089
imp 924 9090
all 9091
+ 3959 1453
= 9093 8
+ 5099 1766
= 9095 372
imp 9094 9096
imp 943 9097
all 9098
all 9099
+ 5108 957
= 9101 372
imp 3972 9102
imp 943 9103
all 9104
all 9105
all 9106
spec 973 3926 986
spec 9107 4218 9108
spec 9100 57 9109
spec 9092 3926 9110
spec 9085 0 9111
mp 924 9112 992
+ 3991 4267
= 9114 3991
imp 4151 9115
imp 812 9116
+ 4000 4273
= 9118 850
imp 4158 9119
imp 812 9120
all 9121
+ 4009 1569
= 9123 372
imp 4166 9124
imp 855 9125
all 9126
all 9127
spec 4025 4098 4026
spec 9128 57 9129
spec 9122 3925 9130
spec 9117 8 9131
mp 812 9132 919
mp 4149 9133 4188
mp 9078 9113 9134
= 9 9075
= 160 5030
+ 5030 0
= 8862 9138
imp 105 9139
imp 9137 9140
all 1639
spec 351 9 592
spec 9142 0 9143
spec 6634 9075 9144
spec 9141 4219 9145
+ 4097 4220
+ 4109 4228
= 9148 9081
imp 4108 9149
imp 1239 9150
= 5649 1253
imp 4116 9152
imp 1239 9153
all 9154
= 5653 372
imp 4125 9156
imp 1258 9157
all 9158
all 9159
spec 4430 4099 4431
spec 9160 1 9161
spec 9155 3926 9162
spec 9151 0 9163
mp 1239 9164 1293
mp 4103 9165 4189
= 1652 4196
imp 281 9167
imp 4194 9168
spec 6768 4097 6769
spec 9169 4220 9170
mp 4192 9171 4216
mp 4305 9172 4387
subst 6723 9147 9075 9166 9173
subst 6619 6641 9075 9174 6796
mp 9136 9146 9175
mp 4306 9176 4356
subst 9074 9076 3927 9135 9177
mp 9050 9073 9178
+ 4397 4397
+ 4396 4396
= 9181 8924
+ 4402 4402
= 9183 8931
+ 4405 4405
= 9185 8936
imp 9184 9186
imp 1239 9187
+ 1157 1157
= 9189 8
+ 4411 4411
= 9191 1253
imp 9190 9192
imp 1239 9193
all 9194
+ 1169 1169
= 9196 8
+ 1300 1300
= 9198 372
imp 9197 9199
imp 1258 9200
all 9201
all 9202
+ 1308 884
= 9204 372
imp 4754 9205
imp 1258 9206
all 9207
all 9208
all 9209
spec 1286 4396 1287
spec 9210 4396 9211
spec 9203 1 9212
spec 9195 8924 9213
spec 9188 0 9214
mp 1239 9215 1293
+ 4395 4395
= 9217 8923
+ 4401 4401
= 9219 8930
+ 4441 4441
= 9221 8974
imp 9220 9222
imp 1239 9223
+ 1156 1156
= 9225 8
+ 4447 4447
= 9227 1253
imp 9226 9228
imp 1239 9229
all 9230
+ 1168 1168
= 9232 8
+ 1345 1345
= 9234 372
imp 9233 9235
imp 1258 9236
all 9237
all 9238
+ 1353 884
= 9240 372
imp 4789 9241
imp 1258 9242
all 9243
all 9244
all 9245
spec 1286 4395 1287
spec 9246 4395 9247
spec 9239 1 9248
spec 9231 8923 9249
spec 9224 8 9250
mp 1239 9251 1293
+ 1386 1386
= 9253 9005
imp 1239 9254
imp 4033 9255
= 9253 9011
imp 2278 9257
imp 4033 9258
all 9259
= 4032 20
= 9253 372
imp 2278 9262
imp 9261 9263
all 9264
all 9265
+ 1386 957
= 9267 372
imp 2289 9268
imp 9261 9269
all 9270
all 9271
all 9272
+ 892 957
= 9274 372
imp 366 9275
imp 9261 9276
all 9277
all 9278
all 9279
all 9280
spec 911 57 912
spec 9281 1 9282
spec 9273 1 9283
spec 9266 3919 9284
spec 9260 1 9285
spec 9256 20 9286
mp 4033 9287 4062
mp 1239 9288 1293
mp 9218 9252 9289
mp 9182 9216 9290
= 8823 4809
imp 1807 9292
imp 4808 9293
= 8838 11
imp 1813 9295
imp 2320 9296
all 9297
spec 3544 20 3545
spec 9298 4397 9299
spec 9294 4397 9300
mp 4477 9301 4520
mp 4477 9302 4520
subst 9052 9180 8925 9291 9303
mp 9049 9179 9304
subst 8922 8926 8920 9048 9305
refl 8907
law 9307
subst 8921 8907 8920 9306 9308
+ 54 4218
+ 8920 9310
+ 8919 4218
= 9312 8919
+ 8934 4224
= 9314 8934
+ 54 4224
+ 8938 9316
= 9317 8938
imp 9315 9318
imp 812 9319
+ 8942 57
+ 787 9321
+ 9322 1446
= 9323 8
+ 61 9322
+ 9325 5427
= 9326 850
imp 9324 9327
imp 812 9328
all 9329
+ 8953 57
+ 788 9331
+ 9332 1453
= 9333 8
+ 61 9332
+ 9335 1538
= 9336 372
imp 9334 9337
imp 855 9338
all 9339
all 9340
* 3919 362
+ 9342 57
+ 813 9343
+ 9344 113
= 9345 8
+ 61 9344
+ 9347 884
= 9348 372
imp 9346 9349
imp 855 9350
all 9351
all 9352
all 9353
spec 900 8919 913
spec 9354 4218 9355
spec 9341 57 9356
spec 9330 8919 9357
spec 9320 0 9358
mp 812 9359 919
+ 8918 4098
= 9361 8918
+ 8933 4105
= 9363 8933
+ 8976 4267
= 9365 8976
imp 9364 9366
imp 812 9367
+ 9321 803
= 9369 8
+ 61 9321
+ 9371 4273
= 9372 850
imp 9370 9373
imp 812 9374
all 9375
+ 9331 819
= 9377 8
+ 61 9331
+ 9379 1569
= 9380 372
imp 9378 9381
imp 855 9382
all 9383
all 9384
+ 9343 113
= 9386 8
+ 61 9343
+ 9388 884
= 9389 372
imp 9387 9390
imp 855 9391
all 9392
all 9393
all 9394
spec 900 8918 913
spec 9395 4098 9396
spec 9385 57 9397
spec 9376 8918 9398
spec 9368 8 9399
mp 812 9400 919
+ 3919 1
= 9402 3919
+ 9007 1087
= 9404 9007
imp 812 9405
imp 9403 9406
= 9404 9011
imp 1092 9408
imp 9403 9409
all 9410
= 9402 20
= 9404 372
imp 1092 9413
imp 9412 9414
all 9415
all 9416
+ 9007 884
= 9418 372
imp 1103 9419
imp 9412 9420
all 9421
all 9422
all 9423
+ 9004 128
+ 9425 884
= 9426 372
imp 366 9427
imp 9412 9428
all 9429
all 9430
all 9431
all 9432
+ 3919 237
= 9434 20
+ 9425 370
= 9436 372
imp 366 9437
imp 9435 9438
all 9439
all 9440
all 9441
all 9442
all 9443
spec 381 3919 592
spec 9444 1 9445
spec 9433 57 9446
spec 9424 1 9447
spec 9417 3919 9448
spec 9411 57 9449
spec 9407 20 9450
spec 3 3919 592
mp 9403 9451 9452
mp 812 9453 919
mp 9362 9401 9454
mp 9313 9360 9455
= 1 9310
= 8908 8920
+ 785 8934
= 8854 9459
+ 9459 0
= 8915 9461
imp 2612 9462
imp 9460 9463
= 8874 8
+ 8874 1
= 9466 11
imp 2612 9467
imp 9465 9468
all 9469
= 8894 8
+ 8894 20
= 9472 11
imp 281 9473
imp 9471 9474
all 9475
all 9476
spec 351 8908 592
spec 9477 1 9478
spec 9470 8920 9479
spec 9464 9310 9480
= 8854 0
+ 57 8860
+ 57 8853
= 9484 0
+ 785 8923
+ 61 9486
+ 4097 9487
+ 4096 9486
= 9489 8919
+ 786 8930
+ 4104 9491
= 9492 8934
+ 61 9491
+ 4109 9494
= 9495 8938
imp 9493 9496
imp 924 9497
+ 787 8943
+ 1152 9499
= 9500 8
+ 61 9499
+ 4117 9502
= 9503 850
imp 9501 9504
imp 924 9505
all 9506
+ 788 8954
+ 1165 9508
= 9509 8
+ 61 9508
+ 1765 9511
= 9512 372
imp 9510 9513
imp 943 9514
all 9515
all 9516
spec 4141 9486 4142
spec 9517 57 9518
spec 9507 8919 9519
spec 9498 0 9520
mp 924 9521 992
+ 61 8930
+ 4152 9523
= 9524 8976
imp 8973 9525
imp 924 9526
+ 61 8943
+ 4159 9528
= 9529 850
imp 8981 9530
imp 924 9531
all 9532
+ 61 8954
+ 1344 9534
= 9535 372
imp 8989 9536
imp 943 9537
all 9538
all 9539
spec 4179 8923 4180
spec 9540 57 9541
spec 9533 8918 9542
spec 9527 8 9543
mp 924 9544 992
mp 8971 9545 9046
mp 9490 9522 9546
= 8860 9487
= 8853 0
= 9484 4196
imp 9549 9550
imp 4194 9551
= 8873 0
+ 57 8873
= 9554 11
imp 9553 9555
imp 1812 9556
all 9557
spec 1823 8860 1824
spec 9558 4097 9559
spec 9552 9487 9560
mp 4192 9561 4216
+ 8925 4100
+ 8924 4099
= 9564 9486
+ 8931 4106
= 9566 9491
+ 8936 4110
= 9568 9494
imp 9567 9569
imp 924 9570
+ 8944 804
= 9572 8
+ 8947 4118
= 9574 850
imp 9573 9575
imp 924 9576
all 9577
+ 8955 820
= 9579 8
+ 8958 4126
= 9581 372
imp 9580 9582
imp 943 9583
all 9584
all 9585
+ 9342 1
+ 818 9587
+ 9588 113
= 9589 8
+ 54 9588
+ 9591 957
= 9592 372
imp 9590 9593
imp 943 9594
all 9595
all 9596
all 9597
spec 973 8924 986
spec 9598 4099 9599
spec 9586 57 9600
spec 9578 9486 9601
spec 9571 0 9602
mp 924 9603 992
+ 8923 4098
= 9605 8923
+ 8930 4105
= 9607 8930
+ 8974 4153
= 9609 9523
imp 9608 9610
imp 924 9611
+ 8943 803
= 9613 8
+ 8982 4160
= 9615 850
imp 9614 9616
imp 924 9617
all 9618
+ 8954 819
= 9620 8
+ 8990 1045
= 9622 372
imp 9621 9623
imp 943 9624
all 9625
all 9626
+ 9587 113
= 9628 8
+ 54 9587
+ 9630 957
= 9631 372
imp 9629 9632
imp 943 9633
all 9634
all 9635
all 9636
spec 973 8923 986
spec 9637 4098 9638
spec 9627 57 9639
spec 9619 8923 9640
spec 9612 8 9641
mp 924 9642 992
+ 9005 1087
= 9644 9005
imp 1239 9645
imp 9403 9646
= 9644 9011
imp 2278 9648
imp 9403 9649
all 9650
= 9644 372
imp 2278 9652
imp 9412 9653
all 9654
all 9655
+ 9005 884
= 9657 372
imp 2289 9658
imp 9412 9659
all 9660
all 9661
all 9662
spec 9433 1 9446
spec 9663 1 9664
spec 9656 3919 9665
spec 9651 1 9666
spec 9647 20 9667
mp 9403 9668 9452
mp 1239 9669 1293
mp 9606 9643 9670
mp 9565 9604 9671
+ 796 8931
= 8823 9673
+ 9673 0
= 8853 9675
imp 4195 9676
imp 9674 9677
= 8838 8
= 8873 11
imp 4200 9680
imp 9679 9681
all 9682
= 8892 8
+ 8892 20
= 9685 11
imp 281 9686
imp 9684 9687
all 9688
all 9689
spec 351 8850 592
spec 9690 16 9691
spec 9683 8925 9692
spec 9678 4100 9693
mp 9049 9694 9304
mp 4191 9695 4389
subst 9549 9563 9487 9672 9696
mp 9548 9562 9697
subst 9485 9488 8920 9547 9698
spec 353 8860 592
subst 9482 9483 8920 9699 9700
mp 9458 9481 9701
= 1 4218
spec 3564 4218 3565
= 1 4098
spec 3569 4098 3570
spec 3574 1 3575
mp 3582 9707 3588
mp 9705 9706 9708
mp 9703 9704 9709
mp 9457 9702 9710
subst 8916 9311 8920 9456 9711
subst 8916 8920 8907 9309 9712
mp 8913 8914 9713
intro 9714
mp 8872 8911 9715
+ 8862 0
= 9717 8823
imp 9718 95
all 9719
imp 9720 95
= 6970 8838
imp 9722 95
all 9723
imp 9724 95
+ 8838 8
= 8881 9726
imp 9727 95
all 9728
imp 9729 95
imp 8843 9730
imp 9725 9731
+ 9062 0
= 9733 8892
imp 9734 95
all 9735
imp 9736 95
+ 9064 0
+ 8892 8
= 9738 9739
imp 9740 95
all 9741
imp 9742 95
imp 109 9743
imp 9737 9744
all 9745
+ 238 128
+ 9747 0
= 9748 113
imp 9749 95
all 9750
imp 9751 95
+ 9747 20
+ 9753 0
= 9754 136
imp 9755 95
all 9756
imp 9757 95
imp 109 9758
imp 9752 9759
all 9760
all 9761
spec 145 10 592
spec 9762 8850 9763
spec 9746 8850 9764
spec 9732 16 9765
= 236 237
imp 9767 95
all 9768
imp 9769 95
= 3670 629
imp 9771 95
all 9772
imp 9773 95
imp 109 9774
imp 9770 9775
all 9776
= 598 113
imp 9778 95
all 9779
imp 9780 95
= 3726 136
imp 9782 95
all 9783
imp 9784 95
imp 109 9785
imp 9781 9786
all 9787
all 9788
spec 145 9 592
spec 9789 20 9790
spec 9777 0 9791
spec 6976 20 9792
mp 303 9793 592
mp 410 9794 592
mp 9721 9766 9795
mp 8836 9796 592
mp 8868 9716 9797
mp 8859 8861 9798
intro 9799
mp 8837 8852 9800
intro 9801
intro 9802
gen 9803
gen 9804
gen 9805
spec 8831 237 9806
spec 8822 128 9807
spec 8810 20 9808
mp 7008 9809 592
mp 567 9810 592
mp 561 592 9811
mp 105 8799 9812
intro 9813
imp 7302 95
all 9815
imp 9816 95
imp 541 9817
imp 7312 95
all 9819
imp 9820 95
imp 4914 9821
all 9822
= 4920 3815
imp 7326 95
all 9825
imp 9826 95
imp 9824 9827
all 9828
all 9829
= 114 3815
imp 7341 95
all 9832
imp 9833 95
imp 9831 9834
all 9835
all 9836
all 9837
imp 4838 95
= 4846 8
imp 9840 95
all 9841
imp 9842 95
imp 9843 95
= 11 3893
imp 9845 95
all 9846
imp 9847 95
imp 9844 9848
spec 343 3815 592
spec 9849 113 9850
+ 3872 128
s 9852
+ 9853 0
= 9854 9852
imp 9855 95
all 9856
imp 9857 95
+ 3815 113
spec 173 9859 592
+ 4839 3876
+ 9861 0
= 9862 9852
imp 9863 95
all 9864
imp 9865 95
= 9854 9861
imp 9867 95
all 9868
imp 9869 95
+ 3893 237
s 9871
+ 9872 0
+ 3539 4080
= 9873 9874
imp 9875 95
all 9876
imp 9877 95
+ 9874 0
= 9879 8
imp 9880 95
all 9881
imp 9882 95
= 9873 8
imp 9884 95
all 9885
imp 9886 95
imp 9883 9887
imp 9878 9888
+ 4859 362
s 9890
+ 9891 0
= 9892 20
imp 9893 95
all 9894
imp 9895 95
= 9892 8
imp 9897 95
all 9898
imp 9899 95
imp 109 9900
imp 9896 9901
all 9902
+ 114 3816
s 9859
spec 126 9905 592
spec 9903 9904 9906
spec 9889 9859 9907
+ 9905 0
= 9909 9904
spec 9868 0 592
+ 9853 8
= 9912 0
= 0 9861
= 9861 0
+ 61 4484
+ 54 4068
+ 9916 9917
+ 4484 4068
= 9919 4635
+ 786 3949
+ 1158 9921
= 9922 791
+ 61 1158
+ 54 9921
+ 9924 9925
= 9926 5042
imp 9923 9927
imp 812 9928
+ 787 3959
+ 1170 9930
= 9931 8
+ 61 1170
+ 54 9930
+ 9933 9934
= 9935 850
imp 9932 9936
imp 812 9937
all 9938
+ 788 3970
+ 1186 9940
= 9941 8
+ 61 1186
+ 54 9940
+ 9943 9944
= 9945 372
imp 9942 9946
imp 855 9947
all 9948
all 9949
+ 61 1203
+ 9951 884
= 9952 372
imp 6156 9953
imp 855 9954
all 9955
all 9956
all 9957
spec 900 4484 913
spec 9958 4068 9959
spec 9950 57 9960
spec 9939 4635 9961
spec 9929 0 9962
mp 812 9963 919
+ 4411 3952
= 9965 4544
imp 5089 9966
imp 924 9967
+ 1300 3962
= 9969 850
imp 5097 9970
imp 924 9971
all 9972
+ 1308 3973
= 9974 372
imp 5106 9975
imp 943 9976
all 9977
all 9978
+ 1317 957
= 9980 372
imp 5116 9981
imp 943 9982
all 9983
all 9984
all 9985
spec 973 4402 986
spec 9986 3935 9987
spec 9979 57 9988
spec 9973 4534 9989
spec 9968 8 9990
mp 924 9991 992
mp 5087 9992 5189
mp 9920 9964 9993
= 3816 9917
= 114 9916
+ 785 1158
= 4839 9997
= 3876 0
+ 9997 0
= 9861 10000
imp 9999 10001
imp 9998 10002
= 3539 8
= 4080 0
= 9874 11
imp 10005 10006
imp 10004 10007
all 10008
+ 362 113
= 10010 8
+ 10010 20
= 10012 11
imp 281 10013
imp 10011 10014
all 10015
all 10016
spec 351 114 592
spec 10017 3816 10018
spec 10009 9916 10019
spec 10003 9917 10020
= 4839 0
+ 5219 5392
+ 4484 5391
= 10024 4484
+ 5226 5397
= 10026 9924
imp 7958 10027
imp 924 10028
= 7959 8
+ 1243 2155
= 10031 850
imp 10030 10032
imp 924 10033
all 10034
+ 1251 2163
= 10036 372
imp 7966 10037
imp 943 10038
all 10039
all 10040
spec 6163 5391 6164
spec 10041 57 10042
spec 10035 4484 10043
spec 10029 0 10044
mp 924 10045 992
+ 4402 4224
= 10047 4402
+ 4411 5427
= 10049 4411
imp 7702 10050
imp 1239 10051
= 7703 8
= 7985 1253
imp 10053 10054
imp 1239 10055
all 10056
= 7989 372
imp 7710 10058
imp 1258 10059
all 10060
all 10061
spec 6189 4224 6190
spec 10062 1 10063
spec 10057 4402 10064
spec 10052 8 10065
mp 1239 10066 1293
= 7216 4447
imp 2938 10068
imp 1239 10069
= 7729 1253
imp 4782 10071
imp 1239 10072
all 10073
= 7733 372
imp 2946 10075
imp 1258 10076
all 10077
all 10078
+ 1362 884
= 10080 372
imp 5155 10081
imp 1258 10082
all 10083
all 10084
all 10085
spec 1286 4401 1287
spec 10086 4105 10087
spec 10079 1 10088
spec 10074 4401 10089
spec 10070 20 10090
mp 1239 10091 1293
mp 4771 10092 6106
mp 10048 10067 10093
mp 10025 10046 10094
= 4839 6218
imp 105 10096
imp 6217 10097
spec 6231 0 6232
spec 3543 5219 10099
spec 10098 5392 10100
mp 5367 10101 5601
mp 5471 10102 5553
subst 10022 10023 9916 10095 10103
mp 9996 10021 10104
= 4201 0
+ 785 4106
+ 54 10107
+ 5605 10108
+ 4193 10107
= 10110 4068
+ 1654 8389
= 10112 9921
+ 54 8389
+ 5612 10114
= 10115 9925
imp 10113 10116
imp 1239 10117
+ 1663 8395
= 10119 8
+ 1724 8434
= 10121 1253
imp 10120 10122
imp 1239 10123
all 10124
+ 1675 8404
= 10126 8
+ 1732 8441
= 10128 372
imp 10127 10129
imp 1258 10130
all 10131
all 10132
spec 5641 10107 5642
spec 10133 1 10134
spec 10125 4068 10135
spec 10118 0 10136
mp 1239 10137 1293
= 4119 3952
imp 5648 10139
imp 924 10140
= 4127 850
imp 4125 10142
imp 924 10143
all 10144
+ 1771 8464
= 10146 372
imp 5659 10147
imp 943 10148
all 10149
all 10150
spec 5961 4106 5962
spec 10151 57 10152
spec 10145 3935 10153
spec 10141 8 10154
mp 924 10155 992
mp 4108 10156 5712
mp 10111 10138 10157
= 3815 10108
= 4201 5717
imp 4200 10160
imp 1828 10161
+ 57 3893
= 10163 11
imp 8494 10164
imp 1812 10165
all 10166
spec 1823 3815 1824
spec 10167 5605 10168
spec 10162 10108 10169
mp 5716 10170 5732
+ 5390 5606
+ 4307 4358
= 10173 10107
+ 5396 5613
= 10175 10114
imp 8537 10176
imp 1239 10177
= 8538 8
= 8540 1253
imp 10179 10180
imp 1239 10181
all 10182
= 8546 372
imp 8545 10184
imp 1258 10185
all 10186
all 10187
+ 1742 884
= 10189 372
imp 5247 10190
imp 1258 10191
all 10192
all 10193
all 10194
spec 1286 4307 1287
spec 10195 4358 10196
spec 10188 1 10197
spec 10183 10107 10198
spec 10178 0 10199
mp 1239 10200 1293
= 4236 4118
imp 2197 10202
imp 812 10203
= 4242 850
imp 4241 10205
imp 812 10206
all 10207
= 8567 372
imp 2205 10209
imp 855 10210
all 10211
all 10212
spec 5292 4106 5293
spec 10213 57 10214
spec 10208 4106 10215
spec 10204 8 10216
mp 812 10217 919
mp 4226 10218 6320
mp 10174 10201 10219
= 3872 5474
imp 1807 10221
imp 5473 10222
= 3893 11
imp 1813 10224
imp 280 10225
all 10226
spec 2325 20 2326
spec 10227 5390 10228
spec 10223 5606 10229
mp 5472 10230 5525
mp 5715 10231 5771
subst 4200 10172 10108 10220 10232
mp 10159 10171 10233
subst 10106 10109 9917 10158 10234
spec 353 3815 592
subst 9999 4094 9917 10235 10236
mp 9995 10105 10237
subst 9915 9918 5025 9994 10238
refl 9904
law 10240
subst 9914 9904 5025 10239 10241
+ 54 4635
+ 10243 5392
+ 54 791
+ 10245 5397
= 10246 5042
imp 2492 10247
imp 924 10248
+ 54 825
+ 10250 2155
= 10251 850
imp 5789 10252
imp 924 10253
all 10254
+ 54 2448
+ 10256 2163
= 10257 372
imp 2500 10258
imp 943 10259
all 10260
all 10261
+ 54 2460
+ 10263 957
= 10264 372
imp 5800 10265
imp 943 10266
all 10267
all 10268
all 10269
spec 973 4635 986
spec 10270 5391 10271
spec 10262 57 10272
spec 10255 4635 10273
spec 10249 0 10274
mp 924 10275 992
mp 5783 10276 5880
= 9905 10243
+ 796 791
= 9853 10279
+ 10279 0
= 9912 10281
imp 105 10282
imp 10280 10283
= 9872 8
+ 9872 20
= 10286 11
imp 281 10287
imp 10285 10288
all 10289
= 9891 8
+ 9891 20
= 10292 11
imp 281 10293
imp 10291 10294
all 10295
all 10296
spec 351 9905 592
spec 10297 0 10298
spec 10290 10243 10299
spec 10284 5392 10300
= 9853 0
+ 57 9859
+ 57 9852
= 10304 0
+ 54 5910
+ 5605 10306
+ 54 2639
+ 5612 10308
= 10309 10245
imp 2692 10310
imp 1239 10311
+ 1724 8235
= 10313 1253
imp 5920 10314
imp 1239 10315
all 10316
+ 1732 8240
= 10318 372
imp 2701 10319
imp 1258 10320
all 10321
all 10322
spec 5641 5910 5642
spec 10323 1 10324
spec 10317 4635 10325
spec 10312 0 10326
mp 1239 10327 1293
mp 5914 10328 5989
= 9859 10306
= 9852 0
= 10304 5717
imp 10331 10332
imp 1828 10333
= 9871 0
+ 57 9871
= 10336 11
imp 10335 10337
imp 1812 10338
all 10339
spec 1823 9859 1824
spec 10340 5605 10341
spec 10334 10306 10342
mp 5716 10343 5732
+ 10108 5219
+ 10107 4484
= 10346 5910
+ 8389 1158
= 10348 2639
+ 10114 5226
= 10350 10308
imp 10349 10351
imp 1239 10352
+ 8395 1170
= 10354 8
+ 8434 1243
= 10356 1253
imp 10355 10357
imp 1239 10358
all 10359
+ 8404 1186
= 10361 8
+ 8441 1251
= 10363 372
imp 10362 10364
imp 1258 10365
all 10366
all 10367
+ 8414 113
= 10369 8
+ 8449 884
= 10371 372
imp 10370 10372
imp 1258 10373
all 10374
all 10375
all 10376
spec 1286 10107 1287
spec 10377 4484 10378
spec 10368 1 10379
spec 10360 5910 10380
spec 10353 0 10381
mp 1239 10382 1293
+ 4106 4402
= 10384 4667
+ 804 1157
= 10386 2638
+ 4118 4411
= 10388 4676
imp 10387 10389
imp 812 10390
+ 820 1169
= 10392 8
+ 4126 1300
= 10394 850
imp 10393 10395
imp 812 10396
all 10397
+ 842 1185
= 10399 8
+ 8464 1308
= 10401 372
imp 10400 10402
imp 855 10403
all 10404
all 10405
+ 863 113
= 10407 8
+ 8470 884
= 10409 372
imp 10408 10410
imp 855 10411
all 10412
all 10413
all 10414
spec 900 4106 913
spec 10415 4402 10416
spec 10406 57 10417
spec 10398 4667 10418
spec 10391 8 10419
mp 812 10420 919
+ 4160 4447
= 10422 4698
imp 5302 10423
imp 812 10424
+ 1045 1345
= 10426 850
imp 5308 10427
imp 812 10428
all 10429
+ 1054 1353
= 10431 372
imp 5315 10432
imp 855 10433
all 10434
all 10435
+ 1063 884
= 10437 372
imp 5323 10438
imp 855 10439
all 10440
all 10441
all 10442
spec 900 4105 913
spec 10443 4401 10444
spec 10436 57 10445
spec 10430 4401 10446
spec 10425 20 10447
mp 812 10448 919
mp 5300 10449 5363
mp 10385 10421 10450
mp 10347 10383 10451
= 3872 8390
+ 8390 0
= 9852 10454
imp 1813 10455
imp 10453 10456
= 3893 8
= 9871 11
imp 1422 10459
imp 10458 10460
all 10461
= 4859 8
+ 4859 20
= 10464 11
imp 281 10465
imp 10463 10466
all 10467
all 10468
spec 351 3815 592
spec 10469 113 10470
spec 10462 10108 10471
spec 10457 5219 10472
mp 10159 10473 10233
mp 5367 10474 5601
subst 10331 10345 10306 10452 10475
mp 10330 10344 10476
subst 10305 10307 10243 10329 10477
spec 353 9859 592
subst 10302 10303 10243 10478 10479
mp 10278 10301 10480
mp 5471 10481 5553
subst 9913 10244 5025 10277 10482
subst 9913 5025 9904 10242 10483
mp 9910 9911 10484
intro 10485
mp 9870 9908 10486
+ 4839 0
= 10488 3872
imp 10489 95
all 10490
imp 10491 95
= 8741 3893
imp 10493 95
all 10494
imp 10495 95
+ 3893 8
= 9879 10497
imp 10498 95
all 10499
imp 10500 95
imp 9843 10501
imp 10496 10502
+ 10010 0
= 10504 4859
imp 10505 95
all 10506
imp 10507 95
+ 10012 0
+ 4859 8
= 10509 10510
imp 10511 95
all 10512
imp 10513 95
imp 109 10514
imp 10508 10515
all 10516
+ 599 128
+ 10518 0
= 10519 113
imp 10520 95
all 10521
imp 10522 95
+ 10518 20
+ 10524 0
= 10525 136
imp 10526 95
all 10527
imp 10528 95
imp 109 10529
imp 10523 10530
all 10531
all 10532
spec 145 114 592
spec 10533 3815 10534
spec 10517 3816 10535
spec 10503 113 10536
= 8741 8
imp 10538 95
all 10539
imp 10540 95
imp 10022 10541
spec 111 114 592
spec 10542 3815 10543
mp 9831 10544 592
mp 10492 10537 10545
mp 4838 10546 592
mp 9866 10487 10547
mp 9858 9860 10548
intro 10549
mp 9839 9851 10550
intro 10551
gen 10552
gen 10553
gen 10554
gen 10555
spec 9838 237 10556
spec 9830 128 10557
spec 9823 20 10558
spec 9818 0 10559
mp 547 10560 592
mp 544 592 10561
mp 562 9814 10562
intro 10563
imp 528 4917
imp 613 10565
imp 625 4924
imp 4928 10567
all 10568
imp 647 4936
imp 211 10570
all 10571
all 10572
imp 407 4944
imp 211 10574
all 10575
all 10576
all 10577
s 674
+ 10579 0
= 10580 128
imp 10581 95
all 10582
imp 10583 95
imp 10584 95
s 546
+ 10586 0
= 10587 8
imp 10588 95
all 10589
imp 10590 95
imp 10591 95
= 11 546
imp 10593 95
all 10594
imp 10595 95
imp 10592 10596
spec 343 45 592
spec 10597 113 10598
+ 113 21
+ 10600 128
s 10601
+ 10602 0
= 10603 10601
imp 10604 95
all 10605
imp 10606 95
+ 23 113
spec 173 10608 592
+ 546 10579
+ 10610 0
= 10611 10601
imp 10612 95
all 10613
imp 10614 95
= 10603 10610
imp 10616 95
all 10617
imp 10618 95
+ 128 345
+ 10620 237
s 10621
+ 10622 0
+ 540 10586
= 10623 10624
imp 10625 95
all 10626
imp 10627 95
+ 10624 0
= 10629 8
imp 10630 95
all 10631
imp 10632 95
= 10623 8
imp 10634 95
all 10635
imp 10636 95
imp 10633 10637
imp 10628 10638
+ 237 365
+ 10640 362
s 10641
+ 10642 0
= 10643 20
imp 10644 95
all 10645
imp 10646 95
= 10643 8
imp 10648 95
all 10649
imp 10650 95
imp 109 10651
imp 10647 10652
all 10653
s 45
+ 674 10655
s 10608
spec 126 10657 592
spec 10654 10656 10658
spec 10639 10608 10659
+ 10657 1
= 10661 10656
spec 10617 1 592
+ 10602 1
= 10664 0
= 0 10610
= 10610 0
+ 54 5028
+ 61 5030
+ 10668 10669
+ 54 5035
+ 61 5036
+ 10671 10672
= 10673 5042
imp 5038 10674
imp 924 10675
+ 61 5047
+ 7665 10677
= 10678 850
imp 5049 10679
imp 924 10680
all 10681
+ 61 5058
+ 7672 10683
= 10684 372
imp 5060 10685
imp 943 10686
all 10687
all 10688
+ 7680 957
= 10690 372
imp 5071 10691
imp 943 10692
all 10693
all 10694
all 10695
spec 973 5028 986
spec 10696 5030 10697
spec 10689 57 10698
spec 10682 4635 10699
spec 10676 0 10700
mp 924 10701 992
mp 5034 10702 5190
= 10655 10669
= 674 10668
= 546 7612
= 10579 0
+ 7612 0
= 10610 10708
imp 10707 10709
imp 10706 10710
= 540 8
= 10586 0
= 10624 11
imp 10713 10714
imp 10712 10715
all 10716
= 7301 8
+ 7301 20
= 10719 11
imp 281 10720
imp 10718 10721
all 10722
all 10723
spec 351 674 592
spec 10724 10655 10725
spec 10717 10668 10726
spec 10711 10669 10727
+ 5390 5219
+ 5396 5226
= 10730 10671
imp 5224 10731
imp 1239 10732
= 7827 1253
imp 5232 10734
imp 1239 10735
all 10736
= 7831 372
imp 5239 10738
imp 1258 10739
all 10740
all 10741
spec 10195 4484 10196
spec 10742 1 10743
spec 10737 5028 10744
spec 10733 0 10745
mp 1239 10746 1293
mp 5222 10747 5365
= 546 5474
imp 1813 10749
imp 5473 10750
spec 2319 5390 2327
spec 10751 5219 10752
mp 5472 10753 5525
mp 5367 10754 5601
subst 1126 10729 10668 10748 10755
mp 10705 10728 10756
+ 57 45
+ 57 674
= 10759 0
+ 5605 6134
+ 5612 6138
= 10762 10672
imp 5611 10763
imp 924 10764
+ 1724 928
= 10766 850
imp 5619 10767
imp 924 10768
all 10769
+ 1732 937
= 10771 372
imp 5626 10772
imp 943 10773
all 10774
all 10775
spec 5936 4358 5937
spec 10776 57 10777
spec 10770 5030 10778
spec 10765 0 10779
mp 924 10780 992
mp 5609 10781 5713
= 10759 5717
imp 3767 10783
imp 1828 10784
+ 57 546
= 10786 11
imp 1126 10787
imp 1812 10788
all 10789
spec 1823 45 1824
spec 10790 5605 10791
spec 10785 6134 10792
mp 5716 10793 5732
mp 6216 10794 6337
subst 10760 10761 10669 10782 10795
spec 353 45 592
subst 10707 10758 10669 10796 10797
mp 10704 10757 10798
subst 10667 10670 5025 10703 10799
refl 10656
law 10801
subst 10666 10656 5025 10800 10802
= 10657 5025
= 10602 792
= 10664 5885
imp 2612 10806
imp 10805 10807
= 10622 8
+ 10622 1
= 10810 11
imp 2612 10811
imp 10809 10812
all 10813
= 10642 8
+ 10642 20
= 10816 11
imp 281 10817
imp 10815 10818
all 10819
all 10820
spec 351 10657 592
spec 10821 1 10822
spec 10814 5025 10823
spec 10808 5780 10824
= 10602 0
+ 57 10608
+ 57 10601
= 10828 0
= 10608 5911
= 10601 0
= 10828 5717
imp 10831 10832
imp 1828 10833
= 10621 0
+ 57 10621
= 10836 11
imp 10835 10837
imp 1812 10838
all 10839
spec 1823 10608 1824
spec 10840 5605 10841
spec 10834 5911 10842
mp 5716 10843 5732
+ 61 10107
+ 10845 5219
+ 61 8389
+ 10847 5226
= 10848 5915
imp 10349 10849
imp 812 10850
+ 61 8395
+ 10852 1243
= 10853 850
imp 10355 10854
imp 812 10855
all 10856
+ 61 8404
+ 10858 1251
= 10859 372
imp 10362 10860
imp 855 10861
all 10862
all 10863
+ 61 8414
+ 10865 884
= 10866 372
imp 10370 10867
imp 855 10868
all 10869
all 10870
all 10871
spec 900 10107 913
spec 10872 4484 10873
spec 10864 57 10874
spec 10857 5910 10875
spec 10851 0 10876
mp 812 10877 919
mp 10347 10878 10451
= 23 10845
+ 785 8389
= 10600 10881
+ 10881 0
= 10601 10883
imp 1813 10884
imp 10882 10885
= 10620 8
= 10621 11
imp 1422 10888
imp 10887 10889
all 10890
= 10640 8
+ 10640 20
= 10893 11
imp 281 10894
imp 10892 10895
all 10896
all 10897
spec 351 23 592
spec 10898 113 10899
spec 10891 10845 10900
spec 10886 5219 10901
= 10600 0
+ 5606 5218
+ 4358 4307
= 10905 10107
+ 805 1657
= 10907 8389
+ 5613 5225
= 10909 10847
imp 10908 10910
imp 924 10911
+ 821 1665
= 10913 8
+ 2156 3098
= 10915 850
imp 10914 10916
imp 924 10917
all 10918
+ 843 1677
= 10920 8
+ 2164 3106
= 10922 372
imp 10921 10923
imp 943 10924
all 10925
all 10926
+ 864 113
= 10928 8
+ 2173 957
= 10930 372
imp 10929 10931
imp 943 10932
all 10933
all 10934
all 10935
spec 973 4358 986
spec 10936 4307 10937
spec 10927 57 10938
spec 10919 10107 10939
spec 10912 0 10940
mp 924 10941 992
+ 4106 4224
= 10943 4106
+ 804 1446
= 10945 804
+ 4235 4234
= 10947 4118
imp 10946 10948
imp 924 10949
+ 820 1453
= 10951 8
+ 999 1766
= 10953 850
imp 10952 10954
imp 924 10955
all 10956
+ 842 1464
= 10958 8
+ 1008 1772
= 10960 372
imp 10959 10961
imp 943 10962
all 10963
all 10964
+ 1017 957
= 10966 372
imp 10408 10967
imp 943 10968
all 10969
all 10970
all 10971
spec 973 4106 986
spec 10972 4224 10973
spec 10965 57 10974
spec 10957 4106 10975
spec 10950 8 10976
mp 924 10977 992
+ 4160 4273
= 10979 4160
imp 2236 10980
imp 812 10981
+ 1045 1569
= 10983 850
imp 4279 10984
imp 812 10985
all 10986
+ 1054 1576
= 10988 372
imp 2244 10989
imp 855 10990
all 10991
all 10992
spec 10443 4105 10444
spec 10993 57 10994
spec 10987 4105 10995
spec 10982 20 10996
mp 812 10997 919
mp 4266 10998 5467
mp 10944 10978 10999
mp 10906 10942 11000
= 113 2093
+ 2093 0
= 10600 11003
imp 5389 11004
imp 11002 11005
= 10620 11
imp 3177 11007
imp 2320 11008
all 11009
spec 3544 11 3545
spec 11010 5606 11011
spec 11006 5218 11012
mp 5715 11013 5771
mp 5368 11014 5555
subst 10903 10904 10845 11001 11015
mp 10880 10902 11016
mp 5367 11017 5601
subst 10831 10846 5911 10879 11018
mp 10830 10844 11019
subst 10829 5912 5025 5990 11020
spec 353 10608 592
subst 10826 10827 5025 11021 11022
mp 10804 10825 11023
mp 5882 11024 6358
subst 10665 5781 5025 5881 11025
subst 10665 5025 10656 10803 11026
mp 10662 10663 11027
intro 11028
mp 10619 10660 11029
= 3600 10600
imp 11031 95
all 11032
imp 11033 95
= 549 10620
imp 11035 95
all 11036
imp 11037 95
+ 10620 8
= 10629 11039
imp 11040 95
all 11041
imp 11042 95
imp 10591 11043
imp 11038 11044
+ 7301 0
= 11046 10640
imp 11047 95
all 11048
imp 11049 95
+ 10719 0
+ 10640 8
= 11051 11052
imp 11053 95
all 11054
imp 11055 95
imp 109 11056
imp 11050 11057
all 11058
+ 237 599
+ 11060 0
= 11061 113
imp 11062 95
all 11063
imp 11064 95
+ 11060 20
+ 11066 0
= 11067 136
imp 11068 95
all 11069
imp 11070 95
imp 109 11071
imp 11065 11072
all 11073
all 11074
spec 145 674 592
spec 11075 23 11076
spec 11059 10655 11077
spec 11045 113 11078
= 129 21
imp 11080 95
all 11081
imp 11082 95
= 549 4839
imp 11084 95
all 11085
imp 11086 95
imp 6428 11087
imp 679 11088
= 135 629
imp 11090 95
all 11091
imp 11092 95
imp 109 11093
imp 585 11094
all 11095
= 545 113
imp 11097 95
all 11098
imp 11099 95
= 8741 136
imp 11101 95
all 11102
imp 11103 95
imp 109 11104
imp 11100 11105
all 11106
all 11107
spec 145 8 592
spec 11108 20 11109
spec 11096 113 11110
spec 11089 11 11111
mp 211 11112 592
= 113 11
imp 1813 6428
spec 111 113 592
spec 11115 11 11116
= 0 21
refl 11
law 11119
subst 11118 11 113 592 11120
mp 11114 11117 11121
mp 11083 11113 11122
mp 11034 11079 11123
mp 10584 11124 592
mp 10615 11030 11125
mp 10607 10609 11126
intro 11127
mp 10585 10599 11128
intro 11129
intro 11130
gen 11131
gen 11132
gen 11133
gen 11134
spec 10578 237 11135
spec 10573 128 11136
spec 10569 113 11137
spec 10566 20 11138
mp 585 11139 592
mp 532 11140 592
mp 544 592 11141
mp 547 10564 11142
intro 11143
mp 532 11144 7002
intro 11145
mp 526 11146 7286
intro 11147
mp 590 7289 11148
intro 11149
intro 11150
= 237 1
= 546 546
imp 11152 11153
+ 367 540
= 11155 540
imp 11156 95
all 11157
imp 11158 95
imp 11159 95
imp 579 11160
imp 11161 95
imp 522 11162
imp 11163 95
imp 11154 11164
imp 11165 95
imp 11152 580
+ 367 20
= 11168 540
imp 11169 95
all 11170
imp 11171 95
imp 11172 95
imp 526 11173
imp 11174 95
imp 522 11175
imp 11176 95
imp 11167 11177
imp 11178 95
= 362 1
= 20 540
imp 11180 11181
= 259 599
imp 11183 95
all 11184
imp 11185 95
* 599 0
+ 11187 113
= 11188 7301
imp 11189 95
all 11190
imp 11191 95
imp 11192 95
imp 11186 11193
imp 11194 95
imp 7012 11195
imp 11196 95
imp 11182 11197
imp 11198 95
imp 11180 609
+ 11187 8
= 11201 7301
imp 11202 95
all 11203
imp 11204 95
imp 11205 95
imp 4906 11206
imp 11207 95
imp 7012 11208
imp 11209 95
imp 11200 11210
imp 11211 95
imp 11212 281
imp 11199 11213
= 599 1
= 8 7301
imp 11215 11216
= 221 620
imp 11218 95
all 11219
imp 11220 95
* 620 0
+ 11222 20
= 11223 11060
imp 11224 95
all 11225
imp 11226 95
imp 11227 95
imp 8814 11228
imp 11229 95
imp 11221 11230
imp 11231 95
imp 11217 11232
imp 11233 95
= 0 7301
imp 11215 11235
= 10 620
imp 11237 95
all 11238
imp 11239 95
+ 11222 8
= 11241 11060
imp 11242 95
all 11243
imp 11244 95
imp 11245 95
imp 11240 11246
imp 11247 95
imp 11221 11248
imp 11249 95
imp 11236 11250
imp 11251 95
imp 11252 105
imp 11234 11253
all 11254
= 8 11060
imp 293 11256
+ 362 620
= 305 11258
imp 11259 95
all 11260
imp 11261 95
imp 11262 95
imp 303 11263
imp 11264 95
imp 299 11265
imp 11266 95
imp 11257 11267
imp 11268 95
= 0 11060
imp 293 11270
= 323 11258
imp 11272 95
all 11273
imp 11274 95
imp 11275 95
imp 322 11276
imp 11277 95
imp 299 11278
imp 11279 95
imp 11271 11280
imp 11281 95
imp 11282 105
imp 11269 11283
all 11284
all 11285
spec 339 546 592
spec 11286 237 11287
spec 11255 8 11288
spec 11214 546 11289
mp 11179 11290 592
refl 546
law 11292
intro 11293
mp 11154 592 11294
* 237 1
+ 11296 546
= 11297 546
spec 11157 1 592
* 362 1
+ 11300 540
= 11301 0
+ 1 546
spec 6 546 592
+ 0 540
= 11301 11305
mul0 237
law 11307
refl 11297
law 11309
subst 11306 11296 1 11308 11310
subst 11302 11303 546 11304 11311
mp 11298 11299 11312
intro 11313
mp 11159 3800 11314
intro 11315
intro 11316
mp 11163 11295 11317
intro 11318
mp 11166 11291 11319
intro 11320
mp 581 11151 11321
intro 11322
imp 554 95
imp 548 11324
imp 11325 95
imp 9817 541
= 11046 599
imp 11328 95
all 11329
imp 11330 95
imp 11331 183
imp 11332 95
imp 11327 11333
imp 11334 95
= 11 7301
imp 11336 95
all 11337
imp 11338 95
imp 11335 11339
= 28 11060
imp 11341 95
all 11342
imp 11343 95
imp 11344 11336
= 11061 20
imp 11346 95
all 11347
imp 11348 95
imp 11349 183
imp 11350 95
imp 11345 11351
imp 11352 95
= 11 11060
imp 11354 95
all 11355
imp 11356 95
imp 11353 11357
all 11358
spec 413 546 592
spec 11359 237 11360
spec 11340 0 11361
mp 11326 11362 592
mp 575 11323 11363
intro 11364
imp 11212 11339
imp 452 11235
= 372 11060
imp 11368 95
all 11369
imp 11370 95
imp 11371 95
imp 231 11372
imp 11373 95
imp 479 11374
imp 11375 95
imp 11367 11376
imp 11377 95
imp 11378 11357
all 11379
spec 517 546 592
spec 11380 237 11381
spec 11366 8 11382
mp 11179 11383 592
mp 571 11365 11384
intro 11385
imp 539 95
imp 533 11387
imp 11388 95
imp 8740 528
= 4897 237
imp 11391 95
all 11392
imp 11393 95
imp 11394 183
imp 11395 95
imp 11390 11396
imp 11397 95
imp 11398 628
imp 7316 625
= 4920 20
imp 11401 95
all 11402
imp 11403 95
imp 11404 183
imp 11405 95
imp 11400 11406
imp 11407 95
imp 11408 650
all 11409
spec 413 237 592
spec 11410 113 11411
spec 11399 20 11412
mp 11389 11413 592
mp 567 11386 11414
intro 11415
= 0 546
imp 11152 11417
= 10 362
imp 11419 95
all 11420
imp 11421 95
+ 367 8
= 11423 540
imp 11424 95
all 11425
imp 11426 95
imp 11427 95
imp 11422 11428
imp 11429 95
imp 522 11430
imp 11431 95
imp 11418 11432
imp 11433 95
spec 11214 0 11289
mp 11179 11435 592
imp 541 11200
imp 11215 632
imp 4914 11438
all 11439
= 620 1
= 0 3815
imp 11441 11442
imp 9824 11443
all 11444
all 11445
= 113 1
imp 11447 11442
imp 9831 11448
all 11449
all 11450
all 11451
+ 3872 0
= 11453 8
imp 11454 95
all 11455
imp 11456 95
= 11 3872
imp 11458 95
all 11459
imp 11460 95
spec 206 0 592
spec 205 3815 11462
= 4834 8
imp 11464 95
all 11465
imp 11466 95
imp 11467 95
spec 9849 0 9850
+ 3872 8
s 11470
+ 11471 0
= 11472 11470
imp 11473 95
all 11474
imp 11475 95
spec 173 3822 592
= 9862 11470
imp 11478 95
all 11479
imp 11480 95
= 11472 9861
imp 11482 95
all 11483
imp 11484 95
+ 3893 20
s 11486
+ 11487 0
= 11488 9874
imp 11489 95
all 11490
imp 11491 95
= 11488 8
imp 11493 95
all 11494
imp 11495 95
imp 9883 11496
imp 11492 11497
+ 4859 113
s 11499
+ 11500 0
= 11501 20
imp 11502 95
all 11503
imp 11504 95
= 11501 8
imp 11506 95
all 11507
imp 11508 95
imp 109 11509
imp 11505 11510
all 11511
s 3822
spec 126 11513 592
spec 11512 9904 11514
spec 11498 3822 11515
+ 11513 113
= 11517 9904
spec 11483 113 592
+ 11471 128
= 11520 0
+ 61 4068
+ 11522 5219
+ 4068 4484
= 11524 4635
+ 9921 1158
= 11526 791
+ 61 9921
+ 11528 5226
= 11529 5042
imp 11527 11530
imp 812 11531
+ 9930 1170
= 11533 8
+ 61 9930
+ 11535 1243
= 11536 850
imp 11534 11537
imp 812 11538
all 11539
+ 9940 1186
= 11541 8
+ 61 9940
+ 11543 1251
= 11544 372
imp 11542 11545
imp 855 11546
all 11547
all 11548
+ 813 7459
+ 11550 113
= 11551 8
+ 61 11550
+ 11553 884
= 11554 372
imp 11552 11555
imp 855 11556
all 11557
all 11558
all 11559
spec 900 4068 913
spec 11560 4484 11561
spec 11549 57 11562
spec 11540 4635 11563
spec 11532 0 11564
mp 812 11565 919
+ 3935 4402
= 11567 4534
+ 3949 1157
= 11569 790
+ 3952 4411
= 11571 4544
imp 11570 11572
imp 812 11573
+ 3959 1169
= 11575 8
+ 3962 1300
= 11577 850
imp 11576 11578
imp 812 11579
all 11580
+ 3970 1185
= 11582 8
+ 3973 1308
= 11584 372
imp 11583 11585
imp 855 11586
all 11587
all 11588
+ 7459 113
= 11590 8
+ 61 7459
+ 11592 884
= 11593 372
imp 11591 11594
imp 855 11595
all 11596
all 11597
all 11598
spec 900 3935 913
spec 11599 4402 11600
spec 11589 57 11601
spec 11581 4534 11602
spec 11574 8 11603
mp 812 11604 919
= 7095 4584
imp 1341 11606
imp 812 11607
+ 4009 1345
= 11609 850
imp 4453 11610
imp 812 11611
all 11612
+ 4018 1353
= 11614 372
imp 1351 11615
imp 855 11616
all 11617
all 11618
+ 7564 884
= 11620 372
imp 5695 11621
imp 855 11622
all 11623
all 11624
all 11625
spec 900 3934 913
spec 11626 4401 11627
spec 11619 57 11628
spec 11613 3936 11629
spec 11608 20 11630
mp 812 11631 919
mp 4440 11632 5987
mp 11568 11605 11633
mp 11525 11566 11634
= 11513 11522
+ 785 9921
= 11471 11637
+ 11637 0
= 11520 11639
imp 1813 11640
imp 11638 11641
= 11487 8
+ 11487 237
= 11644 11
imp 1422 11645
imp 11643 11646
all 11647
= 11500 8
+ 11500 20
= 11650 11
imp 281 11651
imp 11649 11652
all 11653
all 11654
spec 351 11513 592
spec 11655 113 11656
spec 11648 11522 11657
spec 11642 5219 11658
= 11471 0
+ 57 3822
+ 57 11470
= 11662 0
+ 5605 10845
+ 5612 10847
= 11665 11528
imp 10113 11666
imp 924 11667
+ 1724 10852
= 11669 850
imp 10120 11670
imp 924 11671
all 11672
+ 1732 10858
= 11674 372
imp 10127 11675
imp 943 11676
all 11677
all 11678
spec 5936 10107 5937
spec 11679 57 11680
spec 11673 4068 11681
spec 11668 0 11682
mp 924 11683 992
mp 10111 11684 10157
= 3822 10845
= 11470 0
= 11662 5717
imp 11687 11688
imp 1828 11689
= 11486 0
+ 57 11486
= 11692 11
imp 11691 11693
imp 1812 11694
all 11695
spec 1823 3822 1824
spec 11696 5605 11697
spec 11690 10845 11698
mp 5716 11699 5732
+ 10108 5392
+ 10107 5391
= 11702 10107
+ 8389 1447
= 11704 8389
+ 10114 5397
= 11706 10847
imp 11705 11707
imp 924 11708
+ 8395 1454
= 11710 8
+ 8434 2155
= 11712 850
imp 11711 11713
imp 924 11714
all 11715
+ 8404 1465
= 11717 8
+ 8441 2163
= 11719 372
imp 11718 11720
imp 943 11721
all 11722
all 11723
+ 8449 957
= 11725 372
imp 10370 11726
imp 943 11727
all 11728
all 11729
all 11730
spec 973 10107 986
spec 11731 5391 11732
spec 11724 57 11733
spec 11716 10107 11734
spec 11709 0 11735
mp 924 11736 992
+ 4118 5427
= 11738 4118
imp 10946 11739
imp 812 11740
+ 4126 1538
= 11742 850
imp 10952 11743
imp 812 11744
all 11745
+ 8464 1545
= 11747 372
imp 10959 11748
imp 855 11749
all 11750
all 11751
spec 10415 4224 10416
spec 11752 57 11753
spec 11746 4106 11754
spec 11741 8 11755
mp 812 11756 919
mp 10944 11757 10999
mp 11703 11737 11758
= 11470 10454
imp 105 11760
imp 10453 11761
= 11486 11
imp 281 11763
imp 10458 11764
all 11765
spec 10469 0 10470
spec 11766 10108 11767
spec 11762 5392 11768
mp 10159 11769 10233
mp 5471 11770 5553
subst 11687 11701 10845 11759 11771
mp 11686 11700 11772
subst 11663 11664 11522 11685 11773
spec 353 3822 592
subst 11660 11661 11522 11774 11775
mp 11636 11659 11776
mp 5367 11777 5601
subst 11521 11523 5025 11635 11778
subst 11521 5025 9904 10242 11779
mp 11518 11519 11780
intro 11781
mp 11485 11516 11782
spec 10503 0 10536
mp 10492 11784 10545
mp 11467 11785 592
mp 11481 11783 11786
mp 11476 11477 11787
intro 11788
mp 11468 11469 11789
mp 11461 11463 11790
= 10 3872
imp 11792 95
all 11793
imp 11794 95
imp 11795 95
spec 343 0 592
spec 342 3815 11797
+ 4839 1
+ 11799 3872
s 11800
+ 11801 0
= 11802 11800
imp 11803 95
all 11804
imp 11805 95
+ 114 1
+ 11807 3815
spec 173 11808 592
+ 9852 9
+ 11810 0
= 11811 11800
imp 11812 95
all 11813
imp 11814 95
= 11802 11810
imp 11816 95
all 11817
imp 11818 95
+ 3539 1
+ 11820 3893
s 11821
+ 11822 0
+ 9871 160
= 11823 11824
imp 11825 95
all 11826
imp 11827 95
+ 11824 0
= 11829 8
imp 11830 95
all 11831
imp 11832 95
= 11823 8
imp 11834 95
all 11835
imp 11836 95
imp 11833 11837
imp 11828 11838
+ 10010 1
+ 11840 4859
s 11841
+ 11842 0
= 11843 20
imp 11844 95
all 11845
imp 11846 95
= 11843 8
imp 11848 95
all 11849
imp 11850 95
imp 109 11851
imp 11847 11852
all 11853
+ 9859 185
s 11808
spec 126 11856 592
spec 11854 11855 11857
spec 11839 11808 11858
+ 11856 1
= 11860 11855
spec 11817 1 592
+ 11801 1
= 11863 0
= 0 11810
= 11810 0
+ 61 4193
+ 10306 11867
+ 5910 4193
= 11869 4635
+ 2639 1654
= 11871 791
+ 61 1654
+ 10308 11873
= 11874 5042
imp 11872 11875
imp 924 11876
+ 2646 1663
= 11878 8
+ 61 1663
+ 8235 11880
= 11881 850
imp 11879 11882
imp 924 11883
all 11884
+ 2656 1675
= 11886 8
+ 61 1675
+ 8240 11888
= 11889 372
imp 11887 11890
imp 943 11891
all 11892
all 11893
+ 2667 113
= 11895 8
+ 8246 957
= 11897 372
imp 11896 11898
imp 943 11899
all 11900
all 11901
all 11902
spec 973 5910 986
spec 11903 4193 11904
spec 11894 57 11905
spec 11885 4635 11906
spec 11877 0 11907
mp 924 11908 992
+ 4667 4104
= 11910 4534
+ 2638 1152
= 11912 790
+ 4676 4117
= 11914 4544
imp 11913 11915
imp 812 11916
+ 2645 1165
= 11918 8
+ 2734 1765
= 11920 850
imp 11919 11921
imp 812 11922
all 11923
+ 2655 1181
= 11925 8
+ 2741 1771
= 11927 372
imp 11926 11928
imp 855 11929
all 11930
all 11931
+ 2749 884
= 11933 372
imp 6064 11934
imp 855 11935
all 11936
all 11937
all 11938
spec 900 4667 913
spec 11939 4104 11940
spec 11932 57 11941
spec 11924 4534 11942
spec 11917 8 11943
mp 812 11944 919
+ 4698 4159
= 11946 4584
imp 5134 11947
imp 812 11948
+ 2761 1344
= 11950 850
imp 5140 11951
imp 812 11952
all 11953
+ 2766 1352
= 11955 372
imp 5147 11956
imp 855 11957
all 11958
all 11959
spec 6097 3934 6098
spec 11960 57 11961
spec 11954 3936 11962
spec 11949 20 11963
mp 812 11964 919
mp 5132 11965 5188
mp 11911 11945 11966
mp 11870 11909 11967
= 185 11867
= 9852 8186
+ 8186 0
= 11810 11971
imp 6640 11972
imp 11970 11973
= 9871 8
= 11824 11
imp 6619 11976
imp 11975 11977
all 11978
= 9890 8
+ 9890 20
= 11981 11
imp 281 11982
imp 11980 11983
all 11984
all 11985
spec 351 9859 592
spec 11986 185 11987
spec 11979 10306 11988
spec 11974 11867 11989
mp 10330 11990 10476
+ 5605 5392
+ 4193 5391
= 11993 4193
+ 1654 1447
= 11995 1654
+ 5612 5397
= 11997 11873
imp 11996 11998
imp 924 11999
+ 1663 1454
= 12001 8
+ 1724 2155
= 12003 850
imp 12002 12004
imp 924 12005
all 12006
+ 1675 1465
= 12008 8
+ 1732 2163
= 12010 372
imp 12009 12011
imp 943 12012
all 12013
all 12014
spec 5936 5391 5937
spec 12015 57 12016
spec 12007 4193 12017
spec 12000 0 12018
mp 924 12019 992
+ 4104 4224
= 12021 4104
+ 4117 5427
= 12023 4117
imp 1535 12024
imp 1239 12025
= 1536 8
+ 1765 1538
= 12028 1253
imp 12027 12029
imp 1239 12030
all 12031
+ 1771 1545
= 12033 372
imp 1544 12034
imp 1258 12035
all 12036
all 12037
spec 5674 4224 5675
spec 12038 1 12039
spec 12032 4104 12040
spec 12026 8 12041
mp 1239 12042 1293
+ 4159 4273
= 12044 4159
imp 1566 12045
imp 1239 12046
= 1570 1253
imp 4166 12048
imp 1239 12049
all 12050
= 1577 372
imp 1575 12052
imp 1258 12053
all 12054
all 12055
+ 1361 884
= 12057 372
imp 5695 12058
imp 1258 12059
all 12060
all 12061
all 12062
spec 1286 3934 1287
spec 12063 4105 12064
spec 12056 1 12065
spec 12051 3934 12066
spec 12047 20 12067
mp 1239 12068 1293
mp 4151 12069 5711
mp 12022 12043 12070
mp 11994 12020 12071
= 6641 5717
imp 105 12073
imp 1828 12074
spec 1822 5605 6688
spec 12075 5392 12076
mp 5716 12077 5732
mp 5471 12078 5553
subst 6642 11992 11867 12072 12079
subst 6640 221 11867 12080 6720
mp 11969 11991 12081
subst 11866 11868 5025 11968 12082
refl 11855
law 12084
subst 11865 11855 5025 12083 12085
= 11856 5025
= 11801 792
= 11863 5885
imp 2612 12089
imp 12088 12090
= 11822 8
+ 11822 1
= 12093 11
imp 2612 12094
imp 12092 12095
all 12096
= 11842 8
+ 11842 20
= 12099 11
imp 281 12100
imp 12098 12101
all 12102
all 12103
spec 351 11856 592
spec 12104 1 12105
spec 12097 5025 12106
spec 12091 5780 12107
= 11801 0
+ 57 11808
+ 57 11800
= 12111 0
= 11808 5911
= 11800 0
= 12111 5717
imp 12114 12115
imp 1828 12116
= 11821 0
+ 57 11821
= 12119 11
imp 12118 12120
imp 1812 12121
all 12122
spec 1823 11808 1824
spec 12123 5605 12124
spec 12117 5911 12125
mp 5716 12126 5732
+ 9916 10108
+ 4484 10107
= 12129 5910
+ 9924 10114
= 12131 5915
imp 8431 12132
imp 812 12133
= 8432 8
+ 9933 8434
= 12136 850
imp 12135 12137
imp 812 12138
all 12139
+ 9943 8441
= 12141 372
imp 8440 12142
imp 855 12143
all 12144
all 12145
spec 9958 10107 9959
spec 12146 57 12147
spec 12140 5910 12148
spec 12134 0 12149
mp 812 12150 919
= 4741 4676
imp 3283 12152
imp 924 12153
= 4747 850
imp 4746 12155
imp 924 12156
all 12157
= 8465 372
imp 3291 12159
imp 943 12160
all 12161
all 12162
spec 9986 4106 9987
spec 12163 57 12164
spec 12158 4667 12165
spec 12154 8 12166
mp 924 12167 992
mp 4735 12168 6213
mp 12130 12151 12169
= 11807 9916
= 11799 9997
= 11800 10000
imp 4200 12173
imp 12172 12174
= 11820 8
= 11821 11
imp 8494 12177
imp 12176 12178
all 12179
= 11840 8
+ 11840 20
= 12182 11
imp 281 12183
imp 12181 12184
all 12185
all 12186
spec 351 11807 592
spec 12187 3815 12188
spec 12180 9916 12189
spec 12175 10108 12190
= 11799 0
+ 9916 5780
+ 9924 5784
= 12194 9924
imp 7958 12195
imp 812 12196
+ 9933 1507
= 12198 850
imp 10030 12199
imp 812 12200
all 12201
+ 9943 1514
= 12203 372
imp 7966 12204
imp 855 12205
all 12206
all 12207
spec 9958 5391 9959
spec 12208 57 12209
spec 12202 4484 12210
spec 12197 0 12211
mp 812 12212 919
mp 10025 12213 10094
= 11799 10000
imp 2612 12215
imp 9998 12216
= 11820 11
imp 2612 12218
imp 10004 12219
all 12220
spec 10017 1 10018
spec 12221 9916 12222
spec 12217 5780 12223
mp 9996 12224 10104
mp 5882 12225 6358
subst 12192 12193 9916 12214 12226
mp 12171 12191 12227
mp 10159 12228 10233
subst 12114 12128 5911 12170 12229
mp 12113 12127 12230
subst 12112 5912 5025 5990 12231
spec 353 11808 592
subst 12109 12110 5025 12232 12233
mp 12087 12108 12234
mp 5882 12235 6358
subst 11864 5781 5025 5881 12236
subst 11864 5025 11855 12086 12237
mp 11861 11862 12238
intro 12239
mp 11819 11859 12240
+ 9852 0
= 12242 11799
imp 12243 95
all 12244
imp 12245 95
+ 9871 0
= 12247 11820
imp 12248 95
all 12249
imp 12250 95
+ 11820 8
= 11829 12252
imp 12253 95
all 12254
imp 12255 95
imp 178 12256
imp 12251 12257
+ 9890 0
= 12259 11840
imp 12260 95
all 12261
imp 12262 95
+ 11981 0
+ 11840 8
= 12264 12265
imp 12266 95
all 12267
imp 12268 95
imp 109 12269
imp 12263 12270
all 12271
+ 7400 599
+ 12273 0
= 12274 113
imp 12275 95
all 12276
imp 12277 95
+ 12273 20
+ 12279 0
= 12280 136
imp 12281 95
all 12282
imp 12283 95
imp 109 12284
imp 12278 12285
all 12286
all 12287
spec 145 9859 592
spec 12288 11807 12289
spec 12272 185 12290
spec 12258 3815 12291
= 129 1
imp 12293 95
all 12294
imp 12295 95
= 11453 4839
imp 12297 95
all 12298
imp 12299 95
+ 3893 0
= 12301 3539
imp 12302 95
all 12303
imp 12304 95
+ 3539 8
= 12247 12306
imp 12307 95
all 12308
imp 12309 95
imp 6428 12310
imp 12305 12311
+ 4859 0
= 12313 10010
imp 12314 95
all 12315
imp 12316 95
+ 10464 0
+ 10010 8
= 12318 12319
imp 12320 95
all 12321
imp 12322 95
imp 109 12323
imp 12317 12324
all 12325
+ 7400 0
= 12327 113
imp 12328 95
all 12329
imp 12330 95
+ 7400 20
+ 12332 0
= 12333 136
imp 12334 95
all 12335
imp 12336 95
imp 109 12337
imp 12331 12338
all 12339
all 12340
spec 145 3815 592
spec 12341 114 12342
spec 12326 113 12343
spec 12312 1 12344
= 3815 114
= 12301 8
imp 12347 95
all 12348
imp 12349 95
imp 4200 12350
spec 111 3815 592
spec 12351 114 12352
= 0 4839
refl 114
law 12355
subst 12354 114 3815 592 12356
mp 12346 12353 12357
mp 12300 12345 12358
spec 11115 1 11116
mp 11447 12360 592
mp 12296 12359 12361
mp 12246 12292 12362
mp 11795 12363 592
mp 11815 12241 12364
mp 11806 11809 12365
intro 12366
mp 11796 11798 12367
mp 11457 11791 12368
intro 12369
intro 12370
gen 12371
gen 12372
gen 12373
gen 12374
spec 11452 237 12375
spec 11446 128 12376
spec 11440 20 12377
spec 11437 0 12378
mp 547 12379 592
mp 11152 12380 592
intro 12381
mp 11418 592 12382
s 7301
+ 12384 0
= 12385 8804
imp 12386 95
all 12387
imp 12388 95
imp 12389 4906
imp 541 12390
s 7311
+ 12392 0
= 12393 8815
imp 12394 95
all 12395
imp 12396 95
imp 12397 11240
imp 4914 12398
all 12399
+ 642 642
= 4834 12401
imp 12402 95
all 12403
imp 12404 95
= 10 642
imp 12406 95
all 12407
imp 12408 95
imp 12405 12409
imp 9824 12410
all 12411
all 12412
= 4834 8838
imp 12414 95
all 12415
imp 12416 95
imp 12417 457
imp 9831 12418
all 12419
all 12420
all 12421
= 129 8
imp 12423 95
all 12424
imp 12425 95
imp 12426 95
imp 6428 95
imp 12428 273
spec 233 113 592
spec 12429 0 12430
+ 3872 8838
+ 12432 8
s 12433
+ 12434 0
= 12435 12433
imp 12436 95
all 12437
imp 12438 95
+ 3815 8823
+ 12440 0
spec 173 12441 592
+ 9861 128
+ 12443 0
= 12444 12433
imp 12445 95
all 12446
imp 12447 95
= 12435 12443
imp 12449 95
all 12450
imp 12451 95
+ 3893 8892
+ 12453 20
s 12454
+ 12455 0
+ 9874 237
= 12456 12457
imp 12458 95
all 12459
imp 12460 95
+ 12457 0
= 12462 8
imp 12463 95
all 12464
imp 12465 95
= 12456 8
imp 12467 95
all 12468
imp 12469 95
imp 12466 12470
imp 12461 12471
+ 4859 557
+ 12473 113
s 12474
+ 12475 0
= 12476 20
imp 12477 95
all 12478
imp 12479 95
= 12476 8
imp 12481 95
all 12482
imp 12483 95
imp 109 12484
imp 12480 12485
all 12486
+ 9904 113
s 12441
spec 126 12489 592
spec 12487 12488 12490
spec 12472 12441 12491
+ 12489 1
= 12493 12488
spec 12450 1 592
+ 12434 1
= 12496 0
+ 61 9459
= 0 12443
= 12443 0
+ 5025 5219
+ 4635 4484
= 12502 9459
+ 791 1158
+ 786 9322
= 12504 12505
+ 5042 5226
+ 61 12505
= 12507 12508
imp 12506 12509
imp 812 12510
+ 825 1170
= 12512 8
+ 930 1243
= 12514 850
imp 12513 12515
imp 812 12516
all 12517
+ 2448 1186
= 12519 8
+ 2501 1251
= 12521 372
imp 12520 12522
imp 855 12523
all 12524
all 12525
spec 5807 4484 5808
spec 12526 57 12527
spec 12518 9459 12528
spec 12511 0 12529
mp 812 12530 919
+ 4534 4402
= 12532 8934
+ 790 1157
= 12534 9322
+ 4544 4411
= 12536 9325
imp 12535 12537
imp 812 12538
+ 824 1169
= 12540 8
+ 1001 1300
= 12542 850
imp 12541 12543
imp 812 12544
all 12545
+ 2447 1185
= 12547 8
+ 2542 1308
= 12549 372
imp 12548 12550
imp 855 12551
all 12552
all 12553
spec 5838 4402 5839
spec 12554 57 12555
spec 12546 8934 12556
spec 12539 8 12557
mp 812 12558 919
+ 3936 4401
= 12560 8933
+ 789 1156
= 12562 9321
+ 4584 4447
= 12564 9371
imp 12563 12565
imp 812 12566
+ 814 1168
= 12568 8
+ 1047 1345
= 12570 850
imp 12569 12571
imp 812 12572
all 12573
+ 836 1184
= 12575 8
+ 2577 1353
= 12577 372
imp 12576 12578
imp 855 12579
all 12580
all 12581
spec 5869 4401 5870
spec 12582 57 12583
spec 12574 8933 12584
spec 12567 20 12585
mp 812 12586 919
+ 1086 1386
= 12588 9007
imp 812 12589
imp 4033 12590
= 12588 9011
imp 1092 12592
imp 4033 12593
all 12594
= 12588 372
imp 1092 12596
imp 9261 12597
all 12598
all 12599
+ 1086 957
= 12601 372
imp 1103 12602
imp 9261 12603
all 12604
all 12605
all 12606
spec 9281 57 9282
spec 12607 1 12608
spec 12600 3919 12609
spec 12595 57 12610
spec 12591 113 12611
mp 4033 12612 4062
mp 812 12613 919
mp 12561 12587 12614
mp 12533 12559 12615
mp 12503 12531 12616
= 9904 5025
= 9861 792
= 12443 5885
imp 1813 12620
imp 12619 12621
= 9874 8
= 12457 11
imp 1422 12624
imp 12623 12625
all 12626
+ 10010 4860
= 12628 8
+ 12628 20
= 12630 11
imp 281 12631
imp 12629 12632
all 12633
all 12634
spec 351 9904 592
spec 12635 113 12636
spec 12627 5025 12637
spec 12622 5219 12638
mp 12618 12639 10239
mp 5367 12640 5601
subst 12500 12501 12498 12617 12641
refl 12488
law 12643
subst 12499 12488 12498 12642 12644
+ 12498 5780
+ 9459 5391
= 12647 9459
+ 12505 1447
= 12649 12505
+ 12508 5784
= 12651 12508
imp 12650 12652
imp 812 12653
+ 787 9332
+ 12655 1454
= 12656 8
+ 61 12655
+ 12658 1507
= 12659 850
imp 12657 12660
imp 812 12661
all 12662
+ 788 9344
+ 12664 1465
= 12665 8
+ 61 12664
+ 12667 1514
= 12668 372
imp 12666 12669
imp 855 12670
all 12671
all 12672
* 3919 599
+ 12674 57
+ 835 12675
+ 813 12676
+ 12677 113
= 12678 8
+ 61 12677
+ 12680 884
= 12681 372
imp 12679 12682
imp 855 12683
all 12684
all 12685
all 12686
spec 900 9459 913
spec 12687 5391 12688
spec 12673 57 12689
spec 12663 9459 12690
spec 12654 0 12691
mp 812 12692 919
= 9323 9322
= 9326 9325
imp 12694 12695
imp 812 12696
= 9336 850
imp 9334 12698
imp 812 12699
all 12700
+ 9344 1464
= 12702 8
+ 9347 1545
= 12704 372
imp 12703 12705
imp 855 12706
all 12707
all 12708
+ 12676 113
= 12710 8
+ 61 12676
+ 12712 884
= 12713 372
imp 12711 12714
imp 855 12715
all 12716
all 12717
all 12718
spec 900 8934 913
spec 12719 4224 12720
spec 12709 57 12721
spec 12701 8934 12722
spec 12697 8 12723
mp 812 12724 919
= 9369 9321
= 9372 9371
imp 12726 12727
imp 812 12728
= 9380 850
imp 9378 12730
imp 812 12731
all 12732
+ 9343 841
= 12734 8
+ 9388 1576
= 12736 372
imp 12735 12737
imp 855 12738
all 12739
all 12740
+ 12675 113
= 12742 8
+ 61 12675
+ 12744 884
= 12745 372
imp 12743 12746
imp 855 12747
all 12748
all 12749
all 12750
spec 900 8933 913
spec 12751 4105 12752
spec 12741 57 12753
spec 12733 8933 12754
spec 12729 20 12755
mp 812 12756 919
spec 9407 113 9450
mp 9403 12758 9452
mp 812 12759 919
mp 9364 12757 12760
mp 9315 12725 12761
mp 12648 12693 12762
= 12489 12498
+ 785 12505
= 12434 12765
+ 12765 0
= 12496 12767
imp 2612 12768
imp 12766 12769
= 12455 8
+ 12455 1
= 12772 11
imp 2612 12773
imp 12771 12774
all 12775
= 12475 8
+ 12475 20
= 12778 11
imp 281 12779
imp 12777 12780
all 12781
all 12782
spec 351 12489 592
spec 12783 1 12784
spec 12776 12498 12785
spec 12770 5780 12786
= 12434 0
+ 57 12441
+ 57 12433
= 12790 0
+ 785 9491
+ 61 12792
+ 5605 12793
+ 4193 12792
= 12795 9459
+ 786 9499
+ 1654 12797
= 12798 12505
+ 61 12797
+ 5612 12800
= 12801 12508
imp 12799 12802
imp 924 12803
+ 787 9508
+ 1663 12805
= 12806 8
+ 61 12805
+ 1724 12808
= 12809 850
imp 12807 12810
imp 924 12811
all 12812
+ 813 9587
+ 788 12814
+ 1675 12815
= 12816 8
+ 61 12815
+ 1732 12818
= 12819 372
imp 12817 12820
imp 943 12821
all 12822
all 12823
spec 5936 12792 5937
spec 12824 57 12825
spec 12813 9459 12826
spec 12804 0 12827
mp 924 12828 992
= 9500 9322
= 9503 9325
imp 12830 12831
imp 924 12832
= 9512 850
imp 9510 12834
imp 924 12835
all 12836
+ 1181 12814
= 12838 8
+ 61 12814
+ 1771 12840
= 12841 372
imp 12839 12842
imp 943 12843
all 12844
all 12845
spec 5961 9491 5962
spec 12846 57 12847
spec 12837 8934 12848
spec 12833 8 12849
mp 924 12850 992
= 8980 9321
= 9529 9371
imp 12852 12853
imp 924 12854
= 9535 850
imp 8989 12856
imp 924 12857
all 12858
+ 1180 9587
= 12860 8
+ 61 9587
+ 1352 12862
= 12863 372
imp 12861 12864
imp 943 12865
all 12866
all 12867
spec 5702 8930 5703
spec 12868 57 12869
spec 12859 8933 12870
spec 12855 20 12871
mp 924 12872 992
spec 9010 113 9042
mp 9003 12874 9044
mp 812 12875 919
mp 8973 12873 12876
mp 9493 12851 12877
mp 12796 12829 12878
= 12441 12793
= 12433 0
= 12790 5717
imp 12881 12882
imp 1828 12883
= 12454 0
+ 57 12454
= 12886 11
imp 12885 12887
imp 1812 12888
all 12889
spec 1823 12441 1824
spec 12890 5605 12891
spec 12884 12793 12892
mp 5716 12893 5732
+ 54 12792
+ 12895 5392
+ 12792 5391
= 12897 12792
+ 12797 1447
= 12899 12797
+ 54 12797
+ 12901 5397
= 12902 12800
imp 12900 12903
imp 924 12904
+ 12805 1454
= 12906 8
+ 54 12805
+ 12908 2155
= 12909 850
imp 12907 12910
imp 924 12911
all 12912
+ 12815 1465
= 12914 8
+ 54 12815
+ 12916 2163
= 12917 372
imp 12915 12918
imp 943 12919
all 12920
all 12921
+ 12674 1
+ 835 12923
+ 813 12924
+ 12925 113
= 12926 8
+ 54 12925
+ 12928 957
= 12929 372
imp 12927 12930
imp 943 12931
all 12932
all 12933
all 12934
spec 973 12792 986
spec 12935 5391 12936
spec 12922 57 12937
spec 12913 12792 12938
spec 12905 0 12939
mp 924 12940 992
+ 9491 4224
= 12942 9491
+ 9499 1446
= 12944 9499
+ 9502 5427
= 12946 9502
imp 12945 12947
imp 812 12948
+ 9508 1453
= 12950 8
+ 9511 1538
= 12952 850
imp 12951 12953
imp 812 12954
all 12955
+ 12814 1464
= 12957 8
+ 12840 1545
= 12959 372
imp 12958 12960
imp 855 12961
all 12962
all 12963
+ 12924 113
= 12965 8
+ 61 12924
+ 12967 884
= 12968 372
imp 12966 12969
imp 855 12970
all 12971
all 12972
all 12973
spec 900 9491 913
spec 12974 4224 12975
spec 12964 57 12976
spec 12956 9491 12977
spec 12949 8 12978
mp 812 12979 919
= 9613 8943
+ 9528 4273
= 12982 9528
imp 12981 12983
imp 812 12984
+ 9534 1569
= 12986 850
imp 9621 12987
imp 812 12988
all 12989
+ 9587 841
= 12991 8
+ 12862 1576
= 12993 372
imp 12992 12994
imp 855 12995
all 12996
all 12997
+ 12923 113
= 12999 8
+ 61 12923
+ 13001 884
= 13002 372
imp 13000 13003
imp 855 13004
all 13005
all 13006
all 13007
spec 900 8930 913
spec 13008 4105 13009
spec 12998 57 13010
spec 12990 8930 13011
spec 12985 20 13012
mp 812 13013 919
spec 9647 113 9667
mp 9403 13015 9452
mp 1239 13016 1293
mp 9608 13014 13017
mp 12943 12980 13018
mp 12898 12941 13019
= 12440 12895
+ 796 12797
= 12432 13022
+ 13022 0
= 12433 13024
imp 105 13025
imp 13023 13026
= 12453 8
= 12454 11
imp 281 13029
imp 13028 13030
all 13031
= 12473 8
+ 12473 20
= 13034 11
imp 281 13035
imp 13033 13036
all 13037
all 13038
spec 351 12440 592
spec 13039 0 13040
spec 13032 12895 13041
spec 13027 5392 13042
= 12432 0
+ 54 9673
+ 10108 13045
+ 10107 9673
= 13047 12792
+ 355 8944
+ 8389 13049
= 13050 12797
+ 54 13049
+ 10114 13052
= 13053 12901
imp 13051 13054
imp 1239 13055
+ 797 8955
+ 8395 13057
= 13058 8
+ 54 13057
+ 8434 13060
= 13061 1253
imp 13059 13062
imp 1239 13063
all 13064
+ 802 9588
+ 8404 13066
= 13067 8
+ 54 13066
+ 8441 13069
= 13070 372
imp 13068 13071
imp 1258 13072
all 13073
all 13074
spec 10377 9673 10378
spec 13075 1 13076
spec 13065 12792 13077
spec 13056 0 13078
mp 1239 13079 1293
+ 4106 8931
= 13081 9491
+ 804 8944
= 13083 9499
+ 4118 8947
= 13085 9502
imp 13084 13086
imp 812 13087
+ 820 8955
= 13089 8
+ 4126 8958
= 13091 850
imp 13090 13092
imp 812 13093
all 13094
+ 842 9588
= 13096 8
+ 8464 9591
= 13098 372
imp 13097 13099
imp 855 13100
all 13101
all 13102
spec 10415 8931 10416
spec 13103 57 13104
spec 13095 9491 13105
spec 13088 8 13106
mp 812 13107 919
+ 4105 8930
= 13109 8930
+ 803 8943
= 13111 8943
+ 4160 8982
= 13113 9528
imp 13112 13114
imp 812 13115
+ 819 8954
= 13117 8
+ 1045 8990
= 13119 850
imp 13118 13120
imp 812 13121
all 13122
+ 841 9587
= 13124 8
+ 1054 9630
= 13126 372
imp 13125 13127
imp 855 13128
all 13129
all 13130
spec 10443 8930 10444
spec 13131 57 13132
spec 13123 8930 13133
spec 13116 20 13134
mp 812 13135 919
+ 1087 9005
= 13137 9005
imp 1239 13138
imp 9003 13139
= 13137 9011
imp 2278 13141
imp 9003 13142
all 13143
= 13137 372
imp 2278 13145
imp 9016 13146
all 13147
all 13148
+ 1087 9022
= 13150 372
imp 2289 13151
imp 9016 13152
all 13153
all 13154
all 13155
spec 9037 1 9038
spec 13156 1 13157
spec 13149 3919 13158
spec 13144 1 13159
spec 13140 113 13160
mp 9003 13161 9044
mp 1239 13162 1293
mp 13110 13136 13163
mp 13082 13108 13164
mp 13048 13080 13165
= 8823 13045
= 12432 10454
imp 9057 13168
imp 10453 13169
= 8892 0
= 12453 11
imp 13171 13172
imp 10458 13173
all 13174
spec 10469 8823 10470
spec 13175 10108 13176
spec 13170 13045 13177
mp 10159 13178 10233
+ 5219 5219
+ 4484 4484
= 13181 9673
+ 1158 1158
= 13183 13049
+ 5226 5226
= 13185 13052
imp 13184 13186
imp 1239 13187
+ 1170 1170
= 13189 8
+ 1243 1243
= 13191 1253
imp 13190 13192
imp 1239 13193
all 13194
+ 1186 1186
= 13196 8
+ 1251 1251
= 13198 372
imp 13197 13199
imp 1258 13200
all 13201
all 13202
+ 1262 884
= 13204 372
imp 6156 13205
imp 1258 13206
all 13207
all 13208
all 13209
spec 1286 4484 1287
spec 13210 4484 13211
spec 13203 1 13212
spec 13195 9673 13213
spec 13188 0 13214
mp 1239 13215 1293
= 9189 8944
= 9191 8947
imp 13217 13218
imp 1239 13219
= 9198 1253
imp 9197 13221
imp 1239 13222
all 13223
+ 1185 1185
= 13225 8
+ 1308 1308
= 13227 372
imp 13226 13228
imp 1258 13229
all 13230
all 13231
spec 6189 4402 6190
spec 13232 1 13233
spec 13224 8931 13234
spec 13220 8 13235
mp 1239 13236 1293
= 9225 8943
= 9227 8982
imp 13238 13239
imp 1239 13240
= 9234 1253
imp 9233 13242
imp 1239 13243
all 13244
+ 1184 1184
= 13246 8
+ 1353 1353
= 13248 372
imp 13247 13249
imp 1258 13250
all 13251
all 13252
spec 10086 4401 10087
spec 13253 1 13254
spec 13245 8930 13255
spec 13241 20 13256
mp 1239 13257 1293
spec 9256 113 9286
mp 4033 13259 4062
mp 1239 13260 1293
mp 9220 13258 13261
mp 9184 13237 13262
mp 13182 13216 13263
= 8838 6218
imp 1813 13265
imp 6217 13266
= 8892 11
imp 1422 13268
imp 3538 13269
all 13270
spec 6231 113 6232
spec 13271 5219 13272
spec 13267 5219 13273
mp 5367 13274 5601
mp 5367 13275 5601
subst 9057 13180 13045 13264 13276
mp 13167 13179 13277
subst 13044 13046 12895 13166 13278
mp 13021 13043 13279
mp 5471 13280 5553
subst 12881 12896 12793 13020 13281
mp 12880 12894 13282
subst 12791 12794 12498 12879 13283
spec 353 12441 592
subst 12788 12789 12498 13284 13285
mp 12764 12787 13286
mp 5882 13287 6358
subst 12497 12646 12498 12763 13288
subst 12497 12498 12488 12645 13289
mp 12494 12495 13290
intro 13291
mp 12452 12492 13292
= 9862 12432
imp 13294 95
all 13295
imp 13296 95
= 9879 12453
imp 13298 95
all 13299
imp 13300 95
+ 12453 8
= 12462 13302
imp 13303 95
all 13304
imp 13305 95
imp 6428 13306
imp 13301 13307
+ 12628 0
= 13309 12473
imp 13310 95
all 13311
imp 13312 95
+ 12630 0
+ 12473 8
= 13314 13315
imp 13316 95
all 13317
imp 13318 95
imp 109 13319
imp 13313 13320
all 13321
s 7400
+ 10518 13323
+ 13324 0
= 13325 113
imp 13326 95
all 13327
imp 13328 95
+ 13324 20
+ 13330 0
= 13331 136
imp 13332 95
all 13333
imp 13334 95
imp 109 13335
imp 13329 13336
all 13337
all 13338
spec 145 9904 592
spec 13339 12440 13340
spec 13322 113 13341
spec 13308 0 13342
spec 10503 8823 10536
mp 10492 13344 10545
mp 12417 13345 592
mp 13297 13343 13346
mp 12426 13347 592
mp 12448 13293 13348
mp 12439 12442 13349
intro 13350
mp 12427 12431 13351
intro 13352
intro 13353
gen 13354
gen 13355
gen 13356
gen 13357
spec 12422 237 13358
spec 12413 128 13359
spec 12400 20 13360
spec 12391 0 13361
mp 547 13362 592
mp 561 13363 592
mp 11422 592 13364
* 237 57
+ 13366 0
= 13367 546
spec 11425 57 592
* 362 57
+ 13370 0
= 13371 540
imp 541 13372
* 599 57
+ 13374 0
= 13375 631
imp 4914 13376
all 13377
* 620 57
+ 13379 0
= 13380 3815
imp 9824 13381
all 13382
all 13383
* 113 57
+ 13385 0
= 13386 3815
imp 9831 13387
all 13388
all 13389
all 13390
* 128 57
+ 13392 8
= 11453 13393
imp 13394 95
all 13395
imp 13396 95
+ 13393 0
= 13398 3872
imp 13399 95
all 13400
imp 13401 95
+ 13366 20
+ 13403 0
= 13404 8
imp 13405 95
all 13406
imp 13407 95
= 11 13403
imp 13409 95
all 13410
imp 13411 95
= 13393 0
imp 13412 13413
imp 13408 13414
spec 206 13386 592
spec 13415 3815 13416
= 4834 13393
imp 13418 95
all 13419
imp 13420 95
imp 13421 95
spec 9849 13386 9850
+ 3872 13393
s 13424
+ 13425 0
= 13426 13424
imp 13427 95
all 13428
imp 13429 95
+ 3815 13386
spec 173 13431 592
= 9862 13424
imp 13433 95
all 13434
imp 13435 95
= 13426 9861
imp 13437 95
all 13438
imp 13439 95
+ 3893 13403
s 13441
+ 13442 0
= 13443 9874
imp 13444 95
all 13445
imp 13446 95
= 13443 8
imp 13448 95
all 13449
imp 13450 95
imp 9883 13451
imp 13447 13452
+ 13370 113
+ 4859 13454
s 13455
+ 13456 0
= 13457 20
imp 13458 95
all 13459
imp 13460 95
= 13457 8
imp 13462 95
all 13463
imp 13464 95
imp 109 13465
imp 13461 13466
all 13467
s 13431
spec 126 13469 592
spec 13468 9904 13470
spec 13453 13431 13471
+ 13469 1
= 13473 9904
spec 13438 1 592
+ 13425 1
= 13476 0
= 13469 5025
= 13425 792
= 13476 5885
imp 2612 13480
imp 13479 13481
= 13442 8
+ 13442 1
= 13484 11
imp 2612 13485
imp 13483 13486
all 13487
= 13456 8
+ 13456 20
= 13490 11
imp 281 13491
imp 13489 13492
all 13493
all 13494
spec 351 13469 592
spec 13495 1 13496
spec 13488 5025 13497
spec 13482 5780 13498
= 13425 0
+ 57 13431
+ 57 13424
= 13502 0
= 13431 5911
= 13424 0
= 13502 5717
imp 13505 13506
imp 1828 13507
= 13441 0
+ 57 13441
= 13510 11
imp 13509 13511
imp 1812 13512
all 13513
spec 1823 13431 1824
spec 13514 5605 13515
spec 13508 5911 13516
mp 5716 13517 5732
+ 10108 9916
+ 10114 9924
= 13520 5915
imp 10349 13521
imp 924 13522
+ 8434 9933
= 13524 850
imp 10355 13525
imp 924 13526
all 13527
+ 8441 9943
= 13529 372
imp 10362 13530
imp 943 13531
all 13532
all 13533
spec 11731 4484 11732
spec 13534 57 13535
spec 13528 5910 13536
spec 13523 0 13537
mp 924 13538 992
mp 10347 13539 10451
= 13386 9916
= 13424 10454
imp 13413 13542
imp 10453 13543
= 13403 0
= 13441 11
imp 13545 13546
imp 10458 13547
all 13548
spec 10469 13386 10470
spec 13549 10108 13550
spec 13544 9916 13551
mp 10159 13552 10233
= 13385 5219
= 13392 1159
= 13393 6218
imp 105 13556
imp 13555 13557
= 13366 8
= 13403 11
imp 281 13560
imp 13559 13561
all 13562
= 13370 8
+ 13370 20
= 13565 11
imp 281 13566
imp 13564 13567
all 13568
all 13569
spec 351 13385 592
spec 13570 0 13571
spec 13563 5219 13572
spec 13558 5392 13573
= 13392 0
= 788 0
* 57 5219
* 57 4484
= 13578 4484
* 57 1
= 13580 1
* 57 1158
= 13582 1158
* 57 5226
= 13584 5226
imp 13583 13585
imp 13581 13586
* 57 1170
= 13588 8
* 57 1243
= 13590 1253
imp 13589 13591
imp 13581 13592
all 13593
= 13580 20
* 57 1186
= 13596 8
* 57 1251
= 13598 372
imp 13597 13599
imp 13595 13600
all 13601
all 13602
= 787 8
* 57 884
= 13605 372
imp 13604 13606
imp 13595 13607
all 13608
all 13609
all 13610
= 788 20
* 57 396
= 13613 372
imp 13604 13614
imp 13612 13615
all 13616
all 13617
all 13618
all 13619
spec 405 57 592
spec 13620 1 13621
spec 13611 4484 13622
spec 13603 1 13623
spec 13594 4484 13624
spec 13587 0 13625
spec 52 57 592
mp 13581 13626 13627
* 57 4402
= 13629 4402
* 57 1157
= 13631 1157
* 57 4411
= 13633 4411
imp 13632 13634
imp 13581 13635
* 57 1169
= 13637 8
* 57 1300
= 13639 1253
imp 13638 13640
imp 13581 13641
all 13642
* 57 1185
= 13644 8
* 57 1308
= 13646 372
imp 13645 13647
imp 13595 13648
all 13649
all 13650
spec 13611 4402 13622
spec 13651 1 13652
spec 13643 4402 13653
spec 13636 8 13654
mp 13581 13655 13627
* 57 4401
= 13657 4401
* 57 1156
= 13659 1156
* 57 4447
= 13661 4447
imp 13660 13662
imp 13581 13663
* 57 1168
= 13665 8
* 57 1345
= 13667 1253
imp 13666 13668
imp 13581 13669
all 13670
* 57 1184
= 13672 8
* 57 1353
= 13674 372
imp 13673 13675
imp 13595 13676
all 13677
all 13678
spec 13611 4401 13622
spec 13679 1 13680
spec 13671 4401 13681
spec 13664 20 13682
mp 13581 13683 13627
* 57 57
= 13685 57
* 57 1386
= 13687 1386
imp 13581 13688
imp 13686 13689
= 13580 8
= 13687 850
imp 13691 13692
imp 13686 13693
all 13694
= 13685 20
= 13687 372
imp 13691 13697
imp 13696 13698
all 13699
all 13700
* 57 957
= 13702 372
imp 13604 13703
imp 13696 13704
all 13705
all 13706
all 13707
spec 13620 57 13621
spec 13708 1 13709
spec 13701 57 13710
spec 13695 1 13711
spec 13690 113 13712
spec 59 57 592
mp 13686 13713 13714
mp 13581 13715 13627
mp 13658 13684 13716
mp 13630 13656 13717
mp 13579 13628 13718
= 788 61
imp 1813 13720
imp 1866 13721
= 813 65
imp 1422 13723
imp 1812 13724
all 13725
= 786 65
imp 281 13727
imp 1812 13728
all 13729
all 13730
spec 389 57 592
spec 13731 113 13732
spec 13726 57 13733
spec 13722 5219 13734
mp 1866 13735 1877
mp 5367 13736 5601
subst 13576 13577 5219 13719 13737
* 0 128
= 395 13739
spec 72 113 592
spec 13740 57 13741
subst 13575 787 5219 13738 13742
mp 13554 13574 13743
mp 5471 13744 5553
subst 13413 10023 9916 10095 13745
mp 13541 13553 13746
subst 13505 13519 5911 13540 13747
mp 13504 13518 13748
subst 13503 5912 5025 5990 13749
spec 353 13431 592
subst 13500 13501 5025 13750 13751
mp 13478 13499 13752
mp 5882 13753 6358
subst 13477 5781 5025 5881 13754
subst 13477 5025 9904 10242 13755
mp 13474 13475 13756
intro 13757
mp 13440 13472 13758
spec 10503 13386 10536
mp 10492 13760 10545
mp 13421 13761 592
mp 13436 13759 13762
mp 13430 13432 13763
intro 13764
mp 13422 13423 13765
mp 13402 13417 13766
s 13393
+ 13768 0
= 13769 3872
imp 13770 95
all 13771
imp 13772 95
imp 13773 95
s 13403
+ 13775 0
= 13776 8
imp 13777 95
all 13778
imp 13779 95
imp 13780 95
imp 13781 13412
spec 343 13386 592
spec 13782 3815 13783
+ 4839 3872
s 13785
+ 13786 0
= 13787 13785
imp 13788 95
all 13789
imp 13790 95
+ 114 3815
spec 173 13792 592
+ 3872 13768
+ 13794 0
= 13795 13785
imp 13796 95
all 13797
imp 13798 95
= 13787 13794
imp 13800 95
all 13801
imp 13802 95
+ 3539 3893
s 13804
+ 13805 0
+ 3893 13775
= 13806 13807
imp 13808 95
all 13809
imp 13810 95
+ 13807 0
= 13812 8
imp 13813 95
all 13814
imp 13815 95
= 13806 8
imp 13817 95
all 13818
imp 13819 95
imp 13816 13820
imp 13811 13821
+ 10010 4859
s 13823
+ 13824 0
= 13825 20
imp 13826 95
all 13827
imp 13828 95
= 13825 8
imp 13830 95
all 13831
imp 13832 95
imp 109 13833
imp 13829 13834
all 13835
s 13386
+ 3815 13837
s 13792
spec 126 13839 592
spec 13836 13838 13840
spec 13822 13792 13841
+ 13839 1
= 13843 13838
spec 13801 1 592
+ 13786 1
= 13846 0
= 0 13794
= 13794 0
+ 796 3937
+ 61 13850
+ 10108 13851
+ 10107 13850
= 13853 4635
+ 355 798
+ 8389 13855
= 13856 791
+ 61 13855
+ 10114 13858
= 13859 5042
imp 13857 13860
imp 924 13861
+ 797 815
+ 8395 13863
= 13864 8
+ 61 13863
+ 8434 13866
= 13867 850
imp 13865 13868
imp 924 13869
all 13870
+ 802 837
+ 8404 13872
= 13873 8
+ 61 13872
+ 8441 13875
= 13876 372
imp 13874 13877
imp 943 13878
all 13879
all 13880
spec 11731 13850 11732
spec 13881 57 13882
spec 13871 4635 13883
spec 13862 0 13884
mp 924 13885 992
+ 4106 3937
= 13887 4534
+ 804 798
= 13889 790
+ 4118 3953
= 13891 4544
imp 13890 13892
imp 812 13893
+ 820 815
= 13895 8
+ 4126 3963
= 13897 850
imp 13896 13898
imp 812 13899
all 13900
+ 842 837
= 13902 8
+ 54 837
+ 8464 13904
= 13905 372
imp 13903 13906
imp 855 13907
all 13908
all 13909
spec 10415 3937 10416
spec 13910 57 13911
spec 13901 4534 13912
spec 13894 8 13913
mp 812 13914 919
+ 4105 3936
= 13916 3936
+ 803 789
= 13918 789
+ 4160 4001
= 13920 4584
imp 13919 13921
imp 812 13922
+ 819 814
= 13924 8
+ 1045 1044
= 13926 850
imp 13925 13927
imp 812 13928
all 13929
+ 841 836
= 13931 8
+ 1054 1053
= 13933 372
imp 13932 13934
imp 855 13935
all 13936
all 13937
spec 10443 3936 10444
spec 13938 57 13939
spec 13930 3936 13940
spec 13923 20 13941
mp 812 13942 919
+ 1087 1086
= 13944 1086
imp 924 13945
imp 924 13946
= 13944 850
imp 5173 13948
imp 924 13949
all 13950
= 13944 372
imp 5173 13952
imp 943 13953
all 13954
all 13955
spec 5356 57 5357
spec 13956 57 13957
spec 13951 57 13958
spec 13947 113 13959
mp 924 13960 992
mp 924 13961 992
mp 13917 13943 13962
mp 13888 13915 13963
mp 13854 13886 13964
= 13837 13851
= 13768 0
= 13794 10454
imp 13967 13968
imp 10453 13969
= 13775 0
= 13807 11
imp 13971 13972
imp 10458 13973
all 13974
spec 10469 13837 10470
spec 13975 10108 13976
spec 13970 13851 13977
mp 10159 13978 10233
+ 57 13386
+ 57 13393
= 13981 0
+ 5605 9916
+ 4193 4484
= 13984 13850
+ 1654 1158
= 13986 13855
+ 5612 9924
= 13988 13858
imp 13987 13989
imp 924 13990
+ 1663 1170
= 13992 8
+ 1724 9933
= 13994 850
imp 13993 13995
imp 924 13996
all 13997
+ 1675 1186
= 13999 8
+ 1732 9943
= 14001 372
imp 14000 14002
imp 943 14003
all 14004
all 14005
spec 5936 4484 5937
spec 14006 57 14007
spec 13998 13850 14008
spec 13991 0 14009
mp 924 14010 992
= 4412 3953
imp 1296 14012
imp 1239 14013
= 4418 1253
imp 4417 14015
imp 1239 14016
all 14017
+ 1771 1308
= 14019 372
imp 1306 14020
imp 1258 14021
all 14022
all 14023
spec 5674 4402 5675
spec 14024 1 14025
spec 14018 3937 14026
spec 14014 8 14027
mp 1239 14028 1293
= 4448 4001
imp 1341 14030
imp 1239 14031
= 1346 1253
imp 4453 14033
imp 1239 14034
all 14035
= 1354 372
imp 1351 14037
imp 1258 14038
all 14039
all 14040
spec 12063 4401 12064
spec 14041 1 14042
spec 14036 3936 14043
spec 14032 20 14044
mp 1239 14045 1293
mp 4440 14046 5987
mp 4404 14029 14047
mp 13985 14011 14048
= 13981 5717
imp 13413 14050
imp 1828 14051
+ 57 13403
= 14053 11
imp 13545 14054
imp 1812 14055
all 14056
spec 1823 13386 1824
spec 14057 5605 14058
spec 14052 9916 14059
mp 5716 14060 5732
mp 13541 14061 13746
subst 13982 13983 13851 14049 14062
spec 353 13386 592
subst 13967 13980 13851 14063 14064
mp 13966 13979 14065
subst 13849 13852 5025 13965 14066
refl 13838
law 14068
subst 13848 13838 5025 14067 14069
= 13839 5025
= 13786 792
= 13846 5885
imp 2612 14073
imp 14072 14074
= 13805 8
+ 13805 1
= 14077 11
imp 2612 14078
imp 14076 14079
all 14080
= 13824 8
+ 13824 20
= 14083 11
imp 281 14084
imp 14082 14085
all 14086
all 14087
spec 351 13839 592
spec 14088 1 14089
spec 14081 5025 14090
spec 14075 5780 14091
= 13786 0
+ 57 13792
+ 57 13785
= 14095 0
= 13792 5911
= 13785 0
= 14095 5717
imp 14098 14099
imp 1828 14100
= 13804 0
+ 57 13804
= 14103 11
imp 14102 14104
imp 1812 14105
all 14106
spec 1823 13792 1824
spec 14107 5605 14108
spec 14101 5911 14109
mp 5716 14110 5732
= 13785 10000
imp 4200 14112
imp 9998 14113
= 13804 11
imp 8494 14115
imp 10004 14116
all 14117
spec 10017 3815 10018
spec 14118 9916 14119
spec 14114 10108 14120
mp 9996 14121 10104
mp 10159 14122 10233
subst 14098 12128 5911 12170 14123
mp 14097 14111 14124
subst 14096 5912 5025 5990 14125
spec 353 13792 592
subst 14093 14094 5025 14126 14127
mp 14071 14092 14128
mp 5882 14129 6358
subst 13847 5781 5025 5881 14130
subst 13847 5025 13838 14070 14131
mp 13844 13845 14132
intro 14133
mp 13803 13842 14134
= 13812 12306
imp 14136 95
all 14137
imp 14138 95
imp 13780 14139
imp 12305 14140
spec 12326 13837 12343
spec 14141 3815 14142
mp 12300 14143 12358
mp 13773 14144 592
mp 13799 14135 14145
mp 13791 13793 14146
intro 14147
mp 13774 13784 14148
mp 13397 13767 14149
intro 14150
gen 14151
gen 14152
gen 14153
gen 14154
spec 13391 237 14155
spec 13384 128 14156
spec 13378 20 14157
spec 13373 0 14158
mp 547 14159 592
mp 13368 13369 14160
intro 14161
mp 11427 13365 14162
intro 14163
intro 14164
mp 11431 12383 14165
intro 14166
mp 11434 11436 14167
intro 14168
imp 11335 11327
imp 11353 11345
all 14171
spec 219 546 592
spec 14172 237 14173
spec 14170 0 14174
mp 11326 14175 592
mp 544 14176 592
mp 547 14169 14177
intro 14178
intro 14179
mp 563 11416 14180
intro 14181
mp 554 592 592
intro 14183
intro 14184
mp 11325 592 14185
intro 14186
dne 14187
mp 554 14182 14188
intro 14189
mp 548 592 592
intro 14191
intro 14192
mp 11325 592 14193
intro 14194
dne 14195
mp 548 14190 14196
intro 14197
mp 539 592 592
intro 14199
intro 14200
mp 11388 592 14201
intro 14202
dne 14203
mp 539 14198 14204
intro 14205
mp 533 592 592
intro 14207
intro 14208
mp 11388 592 14209
intro 14210
dne 14211
mp 533 14206 14212
intro 14213
mp 11176 592 592
intro 14215
intro 14216
mp 11178 592 14217
intro 14218
dne 14219
mp 522 14220 592
mp 526 592 592
intro 14222
intro 14223
mp 11174 14221 14224
intro 14225
dne 14226
intro 14227
mp 527 14214 14228
intro 14229
intro 14230
intro 14231
intro 14232
intro 14233
gen 14234
gen 14235
gen 14236
gen 14237
gen 14238
gen 14239
intro 14240
imp 293 183
+ 149 0
= 14243 128
imp 14244 95
imp 457 14245
imp 14246 95
imp 14247 95
all 14248
imp 14249 95
imp 299 14250
imp 14251 95
imp 14242 14252
imp 14253 95
imp 14254 95
all 14255
= 438 237
imp 14257 95
imp 322 14258
imp 14259 95
imp 14260 95
all 14261
imp 14262 95
imp 479 14263
imp 14264 95
imp 475 14265
imp 14266 95
imp 14267 95
all 14268
imp 14269 95
spec 487 20 592
spec 14270 8 14271
+ 8 76
= 14273 113
spec 7328 76 592
+ 20 149
= 14276 0
imp 11447 452
= 221 128
imp 14279 95
all 14280
imp 14281 95
= 148 237
imp 14283 95
imp 273 14284
imp 14285 95
imp 14286 95
all 14287
imp 14288 95
imp 14282 14289
imp 14290 95
imp 14278 14291
imp 14292 95
= 0 128
imp 11447 14294
+ 395 8
= 14296 237
imp 14297 95
all 14298
imp 14299 95
imp 14300 95
imp 457 14301
imp 14302 95
imp 14282 14303
imp 14304 95
imp 14295 14305
imp 14306 95
imp 14307 14244
imp 14293 14308
= 128 1
imp 14310 452
= 221 237
imp 14312 95
all 14313
imp 14314 95
* 237 20
+ 14316 0
= 14317 362
imp 14318 95
imp 11422 14319
imp 14320 95
imp 14321 95
all 14322
imp 14323 95
imp 14315 14324
imp 14325 95
imp 14311 14326
imp 14327 95
= 0 237
imp 14310 14329
+ 369 8
= 14331 362
imp 14332 95
all 14333
imp 14334 95
imp 14335 95
imp 273 14336
imp 14337 95
imp 14315 14338
imp 14339 95
imp 14330 14340
imp 14341 95
imp 14342 276
imp 14328 14343
all 14344
= 458 599
imp 14346 95
imp 457 14347
imp 14348 95
imp 14349 95
all 14350
imp 14351 95
imp 299 14352
imp 14353 95
imp 453 14354
imp 14355 95
= 0 362
imp 293 14357
= 323 599
imp 14359 95
all 14360
imp 14361 95
imp 14362 95
imp 322 14363
imp 14364 95
imp 299 14365
imp 14366 95
imp 14358 14367
imp 14368 95
= 438 362
imp 14369 14370
imp 14356 14371
all 14372
all 14373
spec 500 113 592
spec 14374 20 14375
spec 14345 0 14376
spec 14309 8 14377
mp 14254 14378 592
mp 316 14379 592
* 0 20
+ 14381 8
+ 149 20
= 0 14383
= 14383 45
* 0 113
= 304 14386
spec 72 20 592
spec 14387 0 14388
refl 372
law 14390
subst 14385 76 14381 14389 14391
subst 14384 372 14382 14392 14391
+ 8 14381
= 28 45
spec 18 8 592
spec 14395 14381 14396
= 14276 28
refl 14273
law 14399
subst 14398 76 14381 14389 14400
subst 14277 14394 14382 14397 14401
subst 14277 14382 372 14393 14402
subst 14277 372 113 14380 14403
mp 14274 14275 14404
intro 14405
mp 7330 592 14406
intro 14407
gen 14408
mp 14256 14272 14409
intro 14410
dne 14411
intro 14412
gen 14413
gen 14414
gen 14415
mp 518 14241 14416
intro 14417
imp 293 95
imp 11447 293
+ 264 0
= 14421 237
imp 14422 95
imp 273 14423
imp 14424 95
imp 14425 95
all 14426
imp 14427 95
imp 14282 14428
imp 14429 95
imp 14420 14430
imp 14431 95
imp 14307 462
imp 14432 14433
imp 14282 14434
imp 14342 279
imp 14328 14436
imp 14315 14437
all 14438
imp 14370 95
imp 322 14440
imp 14441 95
imp 14369 14442
imp 14356 14443
imp 299 14444
all 14445
all 14446
spec 494 113 592
spec 14447 20 14448
spec 14439 8 14449
spec 14435 0 14450
= 1 20
imp 14452 95
= 5 113
imp 14454 95
all 14455
imp 14456 95
imp 2612 95
imp 14458 225
imp 103 14459
spec 202 1 592
spec 14460 20 14461
spec 103 20 592
mp 14457 14462 14463
subst 183 1 20 592 3588
mp 293 592 14465
intro 14466
mp 14453 14464 14467
mp 299 14451 14468
mp 469 14469 592
mp 334 14470 592
mp 439 592 592
intro 14472
intro 14473
mp 441 14471 14474
intro 14475
dne 14476
mp 439 592 14477
intro 14478
+ 383 8
= 14480 0
mp 318 592 592
intro 14482
intro 14483
mp 333 592 14484
intro 14485
dne 14486
mp 293 14487 592
spec 6 0 592
= 14480 16
= 383 0
= 383 14381
refl 75
law 14493
subst 14492 20 1 592 14494
subst 14491 796 1 1943 14495
refl 438
law 14497
subst 14490 75 1 14496 14498
subst 14481 5 0 14489 14499
subst 14481 0 113 14488 14500
mp 439 592 14501
intro 14502
mp 14419 14479 14503
intro 14504
dne 14505
intro 14506
intro 14507
gen 14508
gen 14509
gen 14510
gen 14511
mp 501 14418 14512
intro 14513
mp 466 592 592
intro 14515
intro 14516
mp 468 592 14517
intro 14518
dne 14519
mp 299 14520 592
= 161 128
imp 14522 95
all 14523
imp 14524 95
= 14480 128
imp 14526 95
imp 14525 14527
imp 14528 95
+ 395 20
= 14530 237
imp 14531 95
all 14532
imp 14533 95
imp 14534 95
imp 14525 14535
imp 14536 95
imp 263 14532
imp 14538 95
+ 391 0
= 14540 362
imp 14541 95
imp 11422 14542
imp 14543 95
= 8 20
imp 14545 95
imp 1807 14546
= 161 237
imp 14548 95
all 14549
imp 14550 95
+ 264 8
= 14552 237
imp 14553 95
imp 14551 14554
imp 14555 95
= 259 362
imp 14557 95
all 14558
imp 14559 95
+ 391 20
= 14561 362
imp 14562 95
imp 14560 14563
imp 14564 95
* 237 8
+ 14566 0
= 14567 362
imp 14568 95
imp 11422 14569
imp 14570 95
imp 2320 282
imp 14572 95
imp 14571 14573
imp 14565 14574
= 236 599
imp 14576 95
all 14577
imp 14578 95
* 362 237
+ 14580 113
= 14581 599
imp 14582 95
imp 14579 14583
imp 14584 95
* 362 8
+ 14586 0
= 14587 599
imp 14588 95
imp 4906 14589
imp 14590 95
imp 1807 95
imp 3538 14592
imp 14593 95
imp 14591 14594
imp 14585 14595
all 14596
= 259 620
imp 14598 95
all 14599
imp 14600 95
* 599 362
+ 14602 20
= 14603 620
imp 14604 95
imp 14601 14605
imp 14606 95
* 599 8
+ 14608 0
= 14609 620
imp 14610 95
imp 11240 14611
imp 14612 95
imp 3359 282
imp 14614 95
imp 14613 14615
imp 14607 14616
all 14617
all 14618
* 620 113
+ 14620 20
= 14621 642
imp 14622 95
imp 646 14623
imp 14624 95
* 620 8
+ 14626 0
= 14627 642
imp 14628 95
imp 12409 14629
imp 14630 95
imp 14631 284
imp 14625 14632
all 14633
all 14634
all 14635
= 265 664
imp 14637 95
imp 263 14638
imp 14639 95
= 275 664
imp 14641 95
imp 273 14642
imp 14643 95
imp 14644 284
imp 14640 14645
all 14646
all 14647
all 14648
all 14649
spec 291 237 592
spec 14650 128 14651
spec 14636 113 14652
spec 14619 8 14653
spec 14597 0 14654
spec 14575 20 14655
mp 14556 14656 592
mp 14539 14657 592
mp 14545 592 592
intro 14659
intro 14660
mp 14547 14658 14661
intro 14662
dne 14663
subst 14544 8 20 14664 592
intro 14665
mp 263 592 592
mp 14531 14667 592
intro 14668
mp 14539 14666 14669
mp 269 592 14670
intro 14671
gen 14672
mp 14533 592 14673
intro 14674
dne 14675
intro 14676
mp 14534 592 592
intro 14678
intro 14679
mp 14536 592 14680
intro 14681
dne 14682
mp 14534 14677 14683
intro 14684
mp 14525 592 592
intro 14686
intro 14687
mp 14536 592 14688
intro 14689
dne 14690
mp 14525 14685 14691
intro 14692
= 8 128
imp 11447 14694
imp 14282 14537
imp 14696 95
imp 14695 14697
mp 14696 592 592
intro 14699
intro 14700
mp 14698 592 14701
intro 14702
dne 14703
mp 14282 14704 592
mp 14537 14693 14705
intro 14706
mp 459 592 592
intro 14708
intro 14709
mp 461 592 14710
intro 14711
dne 14712
mp 459 14707 14713
intro 14714
mp 457 592 592
intro 14716
intro 14717
mp 461 592 14718
intro 14719
dne 14720
mp 457 14715 14721
intro 14722
mp 462 14723 592
mp 14529 592 14724
intro 14725
gen 14726
mp 464 14521 14727
intro 14728
dne 14729
intro 14730
intro 14731
intro 14732
gen 14733
gen 14734
gen 14735
gen 14736
mp 495 14514 14737
intro 14738
= 438 128
imp 14740 95
imp 322 14741
imp 14742 95
imp 14743 95
all 14744
imp 14745 95
imp 14746 95
all 14747
imp 14748 95
imp 225 14749
spec 450 8 592
spec 14750 0 14751
spec 14460 0 14461
spec 103 0 592
mp 103 14753 14754
subst 183 1 0 592 3588
mp 183 592 14756
intro 14757
mp 14458 14755 14758
mp 225 14752 14759
imp 14256 95
imp 11447 183
imp 279 95
all 14763
imp 14764 95
imp 14282 14765
imp 14766 95
imp 14762 14767
imp 14768 95
imp 14769 95
all 14770
imp 14771 95
spec 14770 8 592
imp 462 14432
imp 279 14328
all 14775
imp 14442 14356
all 14777
all 14778
spec 473 113 592
spec 14779 20 14780
spec 14776 8 14781
spec 14774 0 14782
mp 442 14783 592
mp 469 14773 14784
intro 14785
mp 14772 592 14786
intro 14787
gen 14788
mp 444 592 14789
intro 14790
dne 14791
mp 14761 592 14792
intro 14793
gen 14794
mp 447 14760 14795
intro 14796
dne 14797
mp 486 592 14798
intro 14799
imp 183 3582
* 8 1
+ 14802 0
= 14803 20
imp 14804 95
imp 231 14805
imp 14806 95
imp 14807 95
all 14808
imp 14809 95
imp 225 14810
imp 14811 95
imp 14801 14812
imp 14813 95
spec 484 1 592
intro 3588
mp 14801 592 14816
imp 225 14458
spec 181 1 592
spec 14818 0 14819
mp 225 14820 592
subst 3771 0 1 592 3773
mp 2612 14821 14822
intro 14823
dne 14824
intro 14825
mp 14811 14817 14826
intro 14827
mp 14814 14815 14828
intro 14829
mp 486 592 14830
intro 14831
mp 184 14800 14832
intro 14833
dne 14834
gen 14835
gen 14836
mp 488 14739 14837
intro 14838
spec 14818 20 14819
= 221 160
imp 14841 95
all 14842
imp 14843 95
imp 178 225
imp 14844 14845
imp 109 225
imp 479 14847
all 14848
spec 126 57 592
spec 14849 185 14850
spec 14846 20 14851
imp 103 418
spec 167 1 592
spec 14853 0 14854
mp 103 14855 14754
mp 418 14852 14856
mp 322 592 592
intro 14858
intro 14859
mp 441 592 14860
intro 14861
dne 14862
mp 322 14857 14863
mp 299 14840 14864
refl 20
law 14866
subst 317 20 1 592 14867
mp 14452 14865 14868
intro 14869
dne 14870
intro 14871
mp 453 592 14872
spec 463 0 592
mp 442 14874 592
intro 14875
intro 14876
mp 466 14873 14877
intro 14878
intro 14879
gen 14880
gen 14881
gen 14882
gen 14883
mp 474 14839 14884
intro 14885
spec 226 0 592
mp 225 14887 592
imp 14250 95
all 14889
imp 14890 95
imp 14263 95
all 14892
imp 14893 95
refl 8
law 14895
subst 502 8 185 592 14896
= 10 160
imp 14898 95
all 14899
imp 14900 95
* 160 0
+ 14902 8
= 14903 128
imp 14904 95
all 14905
imp 14906 95
imp 14907 95
imp 14901 14908
imp 14909 95
imp 14910 95
all 14911
spec 436 0 592
spec 435 20 14913
= 10 235
imp 14915 95
all 14916
imp 14917 95
* 258 8
+ 14919 0
= 14920 237
imp 14921 95
imp 14918 14922
imp 14923 95
imp 14924 95
all 14925
imp 14926 95
imp 14927 95
all 14928
imp 14929 95
= 10 238
imp 14931 95
all 14932
imp 14933 95
+ 243 0
= 14935 362
imp 14936 95
imp 14934 14937
imp 14938 95
imp 14939 95
all 14940
imp 14941 95
imp 14942 95
all 14943
imp 14944 95
spec 14943 0 592
= 161 258
imp 14947 95
all 14948
imp 14949 95
imp 14950 14905
imp 14951 95
spec 14925 8 592
mp 14950 592 592
mp 14904 14954 592
intro 14955
mp 14952 14953 14956
intro 14957
mp 14927 14946 14958
intro 14959
mp 14945 592 14960
intro 14961
gen 14962
mp 14906 592 14963
intro 14964
dne 14965
intro 14966
mp 14907 592 592
intro 14968
intro 14969
mp 14909 592 14970
intro 14971
dne 14972
mp 14907 14967 14973
intro 14974
mp 14901 592 592
intro 14976
intro 14977
mp 14909 592 14978
intro 14979
dne 14980
mp 14901 14975 14981
intro 14982
mp 14910 14983 592
mp 14930 592 14984
intro 14985
gen 14986
mp 14912 14914 14987
intro 14988
dne 14989
subst 14894 185 8 14897 14990
mp 14891 592 14991
intro 14992
gen 14993
mp 188 14888 14994
intro 14995
dne 14996
intro 14997
gen 14998
gen 14999
mp 451 14886 15000
intro 15001
= 425 160
imp 15003 95
all 15004
imp 15005 95
imp 15006 95
imp 423 15007
imp 15008 95
imp 15009 95
all 15010
imp 15011 95
imp 435 15012
all 15013
= 14903 1
imp 15015 95
all 15016
imp 15017 95
imp 15018 95
imp 14901 15019
imp 15020 95
imp 15021 95
all 15022
imp 15023 95
ind 435
+ 64 1
= 15026 1
imp 15027 95
all 15028
imp 15029 95
imp 15030 95
imp 418 15031
imp 15032 95
spec 15022 1 592
spec 418 0 592
mp 418 592 15035
* 185 1
+ 15037 1
= 15038 1
spec 15028 1 592
* 9 1
+ 15041 1
= 15042 0
mul0 185
law 15044
add0 15037
law 15046
subst 15043 15037 1 15045 15047
mp 15039 15040 15048
intro 15049
mp 15030 15036 15050
intro 15051
mp 15033 15034 15052
intro 15053
mp 15024 15025 15054
+ 246 8
= 15056 258
imp 15057 95
all 15058
imp 15059 95
imp 15060 95
imp 14918 15061
imp 15062 95
imp 15063 95
all 15064
imp 15065 95
mp 429 592 592
intro 15067
intro 15068
mp 431 592 15069
intro 15070
dne 15071
* 238 0
+ 15073 8
= 15074 235
imp 15075 95
all 15076
imp 15077 95
imp 15078 95
imp 14934 15079
imp 15080 95
imp 15081 95
all 15082
imp 15083 95
= 9 258
imp 15085 95
s 160
+ 15087 0
= 15088 235
imp 15089 95
all 15090
imp 15091 95
+ 246 160
= 15093 258
imp 15094 95
all 15095
imp 15096 95
imp 15097 95
imp 15092 15098
imp 15099 95
spec 15082 9 592
= 161 235
imp 15102 95
all 15103
imp 15104 95
imp 6619 95
s 258
+ 15107 0
= 15108 8
imp 15109 95
all 15110
imp 15111 95
imp 15106 15112
imp 6507 15113
spec 202 9 592
spec 15114 258 15115
mp 15105 15116 592
mp 15086 15117 592
mp 15092 592 15118
+ 424 9
= 15120 160
spec 15095 0 592
+ 243 160
= 15123 0
s 425
+ 243 20
s 15126
= 15127 185
refl 15125
law 15129
subst 15128 425 20 592 15130
addS 424 8
law 15132
subst 15124 15125 160 15131 15133
mp 15121 15122 15134
intro 15135
mp 15097 15119 15136
intro 15137
mp 15100 15101 15138
intro 15139
mp 15084 592 15140
intro 15141
= 221 235
imp 15143 95
all 15144
imp 15145 95
+ 246 1
= 15147 258
imp 15148 95
all 15149
imp 15150 95
imp 15151 95
imp 15146 15152
imp 15153 95
spec 15082 1 592
spec 418 113 592
mp 15146 592 15156
* 258 185
+ 15158 1
= 15159 160
spec 15149 185 592
* 235 9
+ 15162 1
= 15163 0
+ 424 258
+ 243 235
= 15166 0
+ 70 0
+ 70 160
= 15168 15169
= 0 235
= 0 160
refl 9
law 15173
subst 15172 9 258 592 15174
refl 258
law 15176
subst 15171 258 9 15175 15177
+ 64 9
refl 15179
law 15180
subst 15170 9 258 15178 15181
subst 15167 15120 160 15134 15182
mulS 258 0
law 15184
add0 15158
law 15186
subst 15164 15158 15165 15185 15187
subst 15164 15165 160 15183 15188
mp 15160 15161 15189
intro 15190
mp 15151 15157 15191
intro 15192
mp 15154 15155 15193
intro 15194
mp 15084 592 15195
intro 15196
mp 15086 15142 15197
intro 15198
dne 15199
mp 15084 592 15200
intro 15201
gen 15202
mp 428 15072 15203
intro 15204
dne 15205
intro 15206
mp 423 592 592
intro 15208
intro 15209
mp 431 592 15210
intro 15211
dne 15212
mp 423 15207 15213
mp 15066 592 15214
intro 15215
gen 15216
mp 434 592 15217
intro 15218
dne 15219
intro 15220
gen 15221
mp 15014 15055 15222
gen 15223
mp 437 15002 15224
intro 15225
gen 14856
mp 419 15226 15227
intro 15228
imp 118 95
= 16 20
spec 408 8 592
mp 212 592 592
intro 15233
intro 15234
mp 215 592 15235
intro 15236
dne 15237
imp 12427 672
spec 198 20 592
spec 15239 8 15240
mp 15230 15241 592
mp 211 15238 15242
spec 18 0 592
spec 17 8 15244
subst 4195 11 20 15243 15245
mp 15231 15232 15246
intro 15247
mp 410 592 15248
intro 15249
mp 213 592 592
intro 15251
intro 15252
mp 215 592 15253
intro 15254
dne 15255
mp 118 15256 592
subst 3771 0 1 15257 3773
subst 672 1 0 15258 14463
mp 410 592 15259
intro 15260
mp 15230 15250 15261
intro 15262
dne 15263
intro 15264
gen 15265
gen 15266
gen 15267
mp 414 15229 15268
intro 15269
+ 14566 128
* 362 15271
= 15272 0
* 391 0
+ 15274 393
* 14580 8
* 362 128
+ 15276 15277
= 15278 0
+ 76 393
+ 149 15277
= 15281 14243
refl 15280
law 15283
subst 15282 393 8 592 15284
+ 70 15277
= 15278 15286
refl 15275
law 15288
subst 15287 391 20 592 15289
subst 15279 15280 372 15285 15290
* 128 237
* 0 15292
* 113 237
+ 15293 15294
= 0 15278
+ 15293 393
* 237 362
* 8 15298
+ 15299 15277
+ 15299 0
= 15300 15301
* 0 362
= 367 15303
spec 72 237 592
spec 15304 113 15305
refl 15297
law 15307
subst 15302 393 15294 15306 15308
+ 0 15277
= 15278 15310
= 15276 0
* 15292 0
* 15298 8
= 15314 0
* 0 237
* 128 15316
* 8 362
* 237 15318
= 15319 0
* 13739 237
* 8 237
* 15322 0
* 8 369
= 15323 15324
spec 92 0 592
spec 91 128 15326
spec 15325 237 15327
* 395 237
* 14566 362
= 15330 15303
= 369 15316
spec 72 128 592
spec 15332 0 15333
refl 15329
law 15335
subst 15331 395 13739 15334 15336
= 0 15330
* 14566 0
* 237 65
= 15339 15340
* 14586 0
* 362 65
= 15342 15343
all 15344
spec 92 128 592
spec 15345 0 15346
spec 15341 237 15347
subst 15338 15329 15317 15348 15336
subst 15320 15329 15321 15337 15349
subst 15320 15321 15293 15328 15350
* 128 369
* 237 14586
= 15353 369
spec 15304 0 15305
refl 15352
law 15356
subst 15354 369 15316 15355 15357
* 15298 0
* 237 367
= 15359 15360
spec 15345 237 15346
spec 15361 0 15362
subst 15315 15352 15317 15358 15363
subst 15315 15317 15293 15351 15364
= 15276 70
spec 15304 128 15305
refl 15274
law 15368
subst 15366 391 15292 15367 15369
subst 15312 15313 15293 15365 15370
subst 15311 15274 15293 15371 15289
subst 15279 15297 15295 15309 15372
subst 15296 15275 15295 15373 15289
+ 13739 113
* 237 15375
+ 15322 128
* 362 15377
= 15378 0
* 237 13739
+ 15380 393
* 362 15322
+ 15382 15277
= 15383 0
= 15383 15310
= 15382 0
* 0 391
* 8 14580
= 15388 65
refl 15387
law 15390
subst 15389 391 15292 15367 15391
* 15316 128
* 15318 0
* 8 367
= 15394 15395
spec 91 237 15326
spec 15396 128 15397
* 369 128
* 14586 237
= 15400 15316
refl 15399
law 15402
subst 15401 369 15316 15355 15403
= 0 15400
* 14608 0
* 599 65
= 15406 15407
all 15408
spec 92 237 592
spec 15409 0 15410
spec 15344 128 15411
subst 15405 15399 15380 15412 15403
subst 15386 15399 15393 15404 15413
subst 15386 15393 15387 15398 15414
subst 15386 15387 15293 15392 15415
refl 15381
law 15417
subst 15385 15380 15293 15416 15418
subst 15384 15297 15295 15309 15419
+ 15322 0
* 362 15421
+ 15382 367
= 15422 15423
* 599 11
+ 14608 11187
= 15425 15426
all 15427
spec 80 237 592
spec 15428 13739 15429
spec 15424 113 15430
subst 15379 15381 15295 15420 15431
= 15272 367
+ 0 128
= 15271 15434
refl 396
law 15436
subst 15435 395 13739 15334 15437
refl 397
law 15439
subst 15433 396 15375 15438 15440
subst 15273 15376 15295 15432 15441
subst 15273 15295 15275 15374 15442
subst 15273 15275 372 15291 15443
intro 15444
intro 15445
gen 15446
gen 15447
gen 15448
gen 15449
gen 15450
gen 15451
mp 406 15270 15452
intro 15453
= 264 0
* 8 20
* 20 113
= 15457 76
refl 15456
law 15459
subst 15458 20 0 592 15460
= 264 14386
refl 383
law 15463
subst 15462 113 8 592 15464
subst 15455 15456 65 15461 15465
intro 15466
intro 15467
gen 15468
gen 15469
gen 15470
gen 15471
mp 390 15454 15472
intro 15473
+ 14608 237
+ 14586 128
+ 15475 15476
= 15477 0
* 363 0
+ 15479 365
* 758 8
+ 15481 712
= 15482 0
+ 76 365
+ 149 712
= 15485 14243
refl 15484
law 15487
subst 15486 365 8 592 15488
+ 70 712
= 15482 15490
refl 15480
law 15492
subst 15491 363 20 592 15493
subst 15483 15484 372 15489 15494
+ 15303 3893
+ 15316 15496
= 0 15482
+ 15316 15303
+ 15499 3893
* 8 599
+ 15318 15501
+ 15502 0
+ 15501 0
+ 15318 15504
= 15503 15505
* 20 599
+ 15507 8
+ 15508 0
+ 15507 11
= 15509 15510
all 15511
spec 26 15316 592
spec 15512 15303 15513
spec 15506 3893 15514
+ 15499 365
+ 15502 712
= 15517 15503
+ 0 237
= 545 15519
spec 18 128 592
spec 15520 113 15521
refl 15516
law 15523
subst 15518 365 3893 15522 15524
+ 0 712
= 15482 15526
= 15481 0
* 7400 0
+ 362 599
* 15530 8
= 15531 0
+ 369 367
+ 14586 14608
= 15534 0
+ 15316 367
+ 15318 14608
+ 15318 0
= 15537 15538
* 0 599
= 11187 15540
spec 72 362 592
spec 15541 0 15542
refl 15536
law 15544
subst 15539 367 15303 15543 15545
+ 0 14608
= 15534 15547
refl 15533
law 15549
subst 15548 369 15316 15355 15550
subst 15535 15536 15499 15546 15551
* 15530 0
+ 367 11187
= 15553 15554
* 3727 0
+ 11187 65
= 15556 15557
all 15558
spec 86 237 592
spec 15559 362 15560
spec 15555 0 15561
subst 15532 15533 15499 15552 15562
= 15481 70
+ 0 599
= 4897 15565
spec 18 362 592
spec 15566 237 15567
refl 15479
law 15569
subst 15564 363 7400 15568 15570
subst 15528 15529 15499 15563 15571
subst 15527 15479 15499 15572 15493
subst 15483 15516 15500 15525 15573
subst 15483 15500 15497 15515 15574
subst 15498 15480 15497 15575 15493
+ 15303 128
+ 15316 113
+ 15577 15578
+ 15501 237
+ 15318 128
+ 15580 15581
= 15582 0
+ 15316 3893
+ 15303 15584
+ 15501 15538
= 15586 15505
* 20 620
+ 15588 11
+ 15588 0
+ 8 15590
= 15589 15591
all 15592
spec 37 15303 592
spec 15593 15316 15594
spec 15587 3893 15595
+ 128 15578
+ 15303 15597
+ 237 15581
+ 15501 15599
= 15600 15504
= 15599 0
+ 15316 365
+ 15318 712
= 15604 15538
refl 15603
law 15606
subst 15605 365 3893 15522 15607
+ 237 15538
+ 15318 545
= 15609 15610
+ 362 11
+ 8 534
= 15612 15613
all 15614
spec 37 128 592
spec 15615 15316 15616
spec 15611 113 15617
subst 15602 15603 15584 15608 15618
refl 15598
law 15620
subst 15601 15597 15584 15619 15621
+ 15580 0
+ 15501 545
= 15623 15624
+ 15588 8
+ 15626 0
= 15627 15589
all 15628
spec 26 15303 592
spec 15629 128 15630
spec 15625 15578 15631
subst 15583 15598 15585 15622 15632
subst 15583 15585 15497 15596 15633
+ 15577 370
+ 15580 15476
= 15636 15623
= 15476 15434
refl 370
law 15639
subst 15638 369 15316 15355 15640
refl 15635
law 15642
subst 15637 370 15578 15641 15643
+ 0 15476
= 15477 15645
= 15475 15519
refl 368
law 15648
subst 15647 367 15303 15543 15649
refl 371
law 15651
subst 15646 368 15577 15650 15652
subst 15478 15635 15579 15644 15653
subst 15478 15579 15497 15634 15654
subst 15478 15497 15480 15576 15655
subst 15478 15480 372 15495 15656
intro 15657
intro 15658
gen 15659
gen 15660
gen 15661
gen 15662
gen 15663
gen 15664
gen 15665
mp 382 15474 15666
intro 15667
+ 797 8
= 0 15669
= 15669 0
= 15669 16
refl 356
law 15673
subst 15672 355 1 1986 15674
subst 15671 5 0 14489 15675
subst 15670 356 0 15676 15674
subst 281 0 356 15677 592
intro 15678
gen 15679
gen 15680
gen 15681
mp 361 15668 15682
intro 15683
+ 0 57
spec 17 57 15244
+ 8 57
= 0 15687
= 15687 0
s 2
= 7074 185
refl 15690
law 15692
subst 15691 2 0 1970 15693
addS 0 1
law 15695
subst 15689 15690 185 15694 15696
refl 15685
law 15698
subst 15688 15685 185 15697 15699
subst 6640 15685 221 15686 15700
gen 15701
mp 354 15684 15702
intro 15703
= 3872 28
refl 3815
law 15706
subst 15705 20 0 592 15707
+ 0 113
= 365 15709
refl 345
law 15711
subst 15710 113 8 592 15712
subst 3183 3815 11 15708 15713
intro 15714
intro 15715
gen 15716
gen 15717
gen 15718
gen 15719
mp 352 15704 15720
intro 15721
imp 196 95
spec 233 0 592
spec 232 8 15724
mp 15723 15725 592
mp 178 592 15726
intro 15727
dne 15728
intro 15729
gen 15730
gen 15731
mp 344 15722 15732
intro 15733
imp 6969 307
imp 15735 95
= 113 20
imp 15737 95
imp 105 15738
+ 274 113
= 15740 237
imp 15741 95
imp 9770 15742
imp 15743 95
+ 14316 128
= 15745 362
imp 15746 95
imp 7008 15747
imp 15748 95
imp 1813 95
imp 40 15750
imp 15751 95
imp 14571 15752
imp 15749 15753
* 362 113
+ 15755 237
= 15756 599
imp 15757 95
imp 8803 15758
imp 15759 95
imp 1422 95
imp 280 15761
imp 15762 95
imp 14591 15763
imp 15760 15764
all 15765
* 599 128
+ 15767 20
= 15768 620
imp 15769 95
imp 14601 15770
imp 15771 95
imp 14613 14573
imp 15772 15773
all 15774
all 15775
spec 14636 8 14652
spec 15776 113 15777
spec 15766 0 15778
spec 15754 20 15779
mp 15744 15780 592
mp 14539 15781 592
mp 15737 592 592
intro 15783
intro 15784
mp 15739 15782 15785
intro 15786
dne 15787
intro 15788
mp 14539 15789 14669
mp 15737 592 15790
intro 15791
gen 15792
mp 14533 592 15793
intro 15794
dne 15795
intro 15796
mp 14534 15797 14683
intro 15798
mp 14525 15799 14691
intro 15800
= 1 113
imp 15802 95
= 5 128
imp 15804 95
all 15805
imp 15806 95
spec 14460 113 14461
spec 103 113 592
mp 15807 15808 15809
subst 183 1 113 592 3588
mp 11447 592 15811
intro 15812
mp 15803 15810 15813
mp 14282 14704 15814
mp 14537 15801 15815
intro 15816
mp 6969 592 592
mp 306 15818 592
intro 15819
mp 15736 15817 15820
mp 40 592 15821
intro 15822
gen 15823
mp 308 592 15824
intro 15825
dne 15826
intro 15827
mp 309 592 592
intro 15829
intro 15830
mp 311 592 15831
intro 15832
dne 15833
mp 309 15828 15834
intro 15835
mp 303 592 592
intro 15837
intro 15838
mp 311 592 15839
intro 15840
dne 15841
mp 303 15836 15842
intro 15843
mp 313 592 592
intro 15845
intro 15846
mp 315 592 15847
intro 15848
dne 15849
mp 299 15850 14468
mp 312 15844 15851
mp 105 592 15852
intro 15853
subst 3771 0 113 14488 3773
mp 295 592 592
intro 15856
intro 15857
mp 315 592 15858
intro 15859
dne 15860
mp 293 15861 592
subst 281 113 0 15855 15862
mp 105 592 15863
intro 15864
mp 14419 15854 15865
intro 15866
dne 15867
intro 15868
intro 15869
gen 15870
gen 15871
gen 15872
gen 15873
mp 340 15734 15874
intro 15875
= 237 185
imp 15877 95
all 15878
spec 226 128 592
= 221 258
imp 15881 95
all 15882
imp 15883 95
imp 3848 225
imp 15146 15885
spec 14849 160 14850
spec 15886 128 15887
spec 14853 20 14854
mp 14457 15889 14463
mp 15884 15888 15890
intro 14667
intro 15892
mp 268 592 15893
intro 15894
dne 15895
mp 263 15891 15896
mp 14315 15880 15897
= 128 20
imp 280 95
imp 15899 15900
imp 15901 95
= 236 9
imp 15903 95
all 15904
imp 15905 95
* 185 128
+ 15907 113
= 15908 362
imp 15909 95
imp 15906 15910
imp 15911 95
* 185 20
+ 15913 8
= 15914 362
imp 15915 95
imp 165 15916
imp 15917 95
imp 607 1422
imp 3678 15919
spec 206 128 592
spec 15920 20 15921
= 259 160
imp 15923 95
all 15924
imp 15925 95
* 9 113
+ 15927 20
= 15928 599
+ 64 128
= 15930 599
imp 15931 672
imp 15929 15932
imp 15926 15933
= 236 258
imp 15935 95
all 15936
imp 15937 95
* 160 8
+ 15939 113
= 15940 620
+ 14902 237
= 15942 620
imp 15943 196
imp 15941 15944
imp 15938 15945
all 15946
= 598 235
imp 15948 95
all 15949
imp 15950 95
+ 14919 128
= 15952 642
+ 424 20
= 15954 642
imp 15955 196
imp 15953 15956
imp 15951 15957
all 15958
all 15959
= 244 664
= 247 664
imp 15962 196
imp 15961 15963
imp 242 15964
all 15965
all 15966
all 15967
v n11
= 244 15969
= 247 15969
imp 15971 196
imp 15970 15972
imp 242 15973
all 15974
all 15975
all 15976
all 15977
spec 256 362 592
spec 15978 0 15979
spec 15968 8 15980
spec 15960 113 15981
spec 15947 20 15982
spec 15934 128 15983
mp 165 15984 592
mp 15915 15985 592
mp 15909 15986 592
mp 11100 15922 15987
= 598 160
imp 15989 95
all 15990
imp 15991 95
* 9 237
+ 15993 128
= 15994 599
+ 64 20
= 15996 599
imp 15997 607
imp 15995 15998
imp 15992 15999
= 619 258
imp 16001 95
all 16002
imp 16003 95
+ 15939 237
= 16005 620
+ 14902 113
= 16007 620
imp 16008 196
imp 16006 16009
imp 16004 16010
all 16011
s 599
+ 16013 0
= 16014 235
imp 16015 95
all 16016
imp 16017 95
+ 14919 362
= 16019 642
imp 16020 15956
imp 16018 16021
all 16022
all 16023
spec 15968 113 15980
spec 16024 8 16025
spec 16012 128 16026
spec 16000 20 16027
mp 15906 16028 592
mp 15909 16029 592
mp 15915 16030 592
mp 7340 15988 16031
mp 15899 592 16032
+ 15907 8
= 15908 16034
= 15434 45
imp 16036 15899
= 15519 16
imp 16038 3538
all 16039
spec 49 113 592
spec 16040 8 16041
spec 16037 15907 16042
= 15994 0
= 599 0
= 15928 15996
refl 128
law 16047
subst 14329 128 20 16032 16048
refl 15914
law 16050
subst 16046 20 128 16049 16051
= 0 15928
subst 16053 15914 362 592 16051
subst 16045 15914 16034 16052 16054
subst 16044 362 16034 16055 592
mp 16035 16043 16056
mp 280 16033 16057
intro 16058
intro 16059
mp 15915 592 592
intro 16061
intro 16062
mp 15917 592 16063
intro 16064
dne 16065
mp 15915 16060 16066
intro 16067
mp 165 592 592
intro 16069
intro 16070
mp 15917 592 16071
intro 16072
dne 16073
mp 165 16068 16074
intro 16075
+ 14386 20
= 16077 599
imp 16078 95
imp 6507 16079
imp 16080 95
subst 16081 237 185 592 592
mp 15918 16076 16082
intro 16083
mp 15909 592 592
intro 16085
intro 16086
mp 15911 592 16087
intro 16088
dne 16089
mp 15909 16084 16090
intro 16091
mp 15906 592 592
intro 16093
intro 16094
mp 15911 592 16095
intro 16096
dne 16097
mp 15906 16092 16098
intro 16099
+ 15316 128
= 16101 599
imp 16102 95
imp 703 16103
imp 16104 95
subst 16105 237 185 592 592
mp 15912 16100 16106
mp 15902 592 16107
intro 16108
gen 16109
mp 15879 15898 16110
intro 16111
dne 16112
intro 16113
intro 16114
gen 16115
gen 16116
gen 16117
gen 16118
gen 16119
gen 16120
mp 292 15876 16121
intro 16122
* 238 20
+ 16124 128
s 16125
+ 16126 0
= 16127 16125
imp 16128 95
all 16129
imp 16130 95
spec 173 244 592
* 238 8
+ 16133 113
+ 16134 0
= 16135 16125
imp 16136 95
all 16137
imp 16138 95
= 16127 16134
imp 16140 95
all 16141
imp 16142 95
* 618 113
+ 16144 237
s 16145
+ 16146 0
* 618 20
+ 16148 128
= 16147 16149
imp 16150 95
all 16151
imp 16152 95
+ 16149 0
= 16154 8
imp 16155 95
all 16156
imp 16157 95
= 16147 8
imp 16159 95
all 16160
imp 16161 95
imp 16158 16162
imp 16153 16163
* 16013 128
+ 16165 362
s 16166
+ 16167 0
= 16168 20
imp 16169 95
all 16170
imp 16171 95
= 16168 8
imp 16173 95
all 16174
imp 16175 95
imp 109 16176
imp 16172 16177
all 16178
s 244
spec 126 16180 592
spec 16179 247 16181
spec 16164 244 16182
+ 16124 238
+ 16184 0
= 16185 16134
imp 16186 95
all 16187
imp 16188 95
= 16127 16184
imp 16190 95
all 16191
imp 16192 95
+ 16144 618
= 16147 16194
imp 16195 95
all 16196
imp 16197 95
+ 16194 0
= 16199 8
imp 16200 95
all 16201
imp 16202 95
imp 16203 16162
imp 16198 16204
spec 16179 15166 16181
spec 16205 247 16206
+ 16124 235
+ 16208 0
= 16209 16184
imp 16210 95
all 16211
imp 16212 95
= 16127 16208
imp 16214 95
all 16215
imp 16216 95
+ 16144 238
= 16147 16218
imp 16219 95
all 16220
imp 16221 95
+ 16218 0
= 16223 8
imp 16224 95
all 16225
imp 16226 95
imp 16227 16162
imp 16222 16228
+ 243 258
spec 16179 16230 16181
spec 16229 15166 16231
= 16180 16230
= 16126 0
imp 16234 16162
spec 111 16180 592
spec 16235 16230 16236
= 0 16208
addS 243 113
law 16239
refl 16230
law 16241
subst 16238 16230 16180 16240 16242
mp 16233 16237 16243
mp 16217 16232 16244
+ 16124 0
= 16246 16124
imp 16247 95
all 16248
imp 16249 95
+ 16144 0
= 16251 16144
imp 16252 95
all 16253
imp 16254 95
+ 16144 8
= 16223 16256
imp 16257 95
all 16258
imp 16259 95
imp 703 16260
imp 16255 16261
+ 16165 0
= 16263 16165
imp 16264 95
all 16265
imp 16266 95
+ 16165 20
+ 16268 0
+ 16165 8
= 16269 16270
imp 16271 95
all 16272
imp 16273 95
imp 109 16274
imp 16267 16275
all 16276
s 620
* 16278 237
+ 16279 0
= 16280 113
imp 16281 95
all 16282
imp 16283 95
+ 16279 20
+ 16285 0
= 16286 136
imp 16287 95
all 16288
imp 16289 95
imp 109 16290
imp 16284 16291
all 16292
all 16293
spec 145 243 592
spec 16294 243 16295
spec 16277 258 16296
spec 16262 235 16297
spec 98 243 592
mp 16250 16298 16299
mp 242 16300 592
mp 16213 16245 16301
mp 16193 16207 16302
+ 16133 0
= 16304 16134
imp 16305 95
all 16306
imp 16307 95
= 16185 16133
imp 16309 95
all 16310
imp 16311 95
= 16199 16148
imp 16313 95
all 16314
imp 16315 95
+ 16148 0
= 16317 8
imp 16318 95
all 16319
imp 16320 95
imp 16321 16203
imp 16316 16322
+ 16165 16013
+ 16324 0
= 16325 20
imp 16326 95
all 16327
imp 16328 95
= 16325 8
imp 16330 95
all 16331
imp 16332 95
imp 109 16333
imp 16329 16334
all 16335
spec 126 15166 592
spec 16336 246 16337
spec 16323 247 16338
* 238 160
+ 16340 0
= 16341 16133
imp 16342 95
all 16343
imp 16344 95
= 16185 16340
imp 16346 95
all 16347
imp 16348 95
* 618 258
= 16199 16350
imp 16351 95
all 16352
imp 16353 95
+ 16350 0
= 16355 8
imp 16356 95
all 16357
imp 16358 95
imp 16359 16203
imp 16354 16360
spec 16336 15162 16337
spec 16361 246 16362
= 15166 15162
= 16184 0
imp 16365 16203
spec 111 15166 592
spec 16366 15162 16367
= 0 16340
mulS 235 8
law 16370
refl 15162
law 16372
subst 16369 15162 15166 16371 16373
mp 16364 16368 16374
mp 16349 16363 16375
= 598 238
imp 16377 95
all 16378
imp 16379 95
= 619 618
imp 16381 95
all 16382
imp 16383 95
* 618 8
= 16355 16385
imp 16386 95
all 16387
imp 16388 95
imp 6507 16389
imp 16384 16390
= 16014 16013
imp 16392 95
all 16393
imp 16394 95
* 16013 20
+ 16396 0
* 16013 8
= 16397 16398
imp 16399 95
all 16400
imp 16401 95
imp 109 16402
imp 16395 16403
all 16404
+ 16278 0
= 16406 113
imp 16407 95
all 16408
imp 16409 95
* 16278 20
+ 16411 0
= 16412 149
imp 16413 95
all 16414
imp 16415 95
imp 109 16416
imp 16410 16417
all 16418
all 16419
spec 158 235 592
spec 16420 235 16421
spec 16405 9 16422
spec 16391 0 16423
spec 98 235 592
mp 16380 16424 16425
mp 178 16426 592
mp 16345 16376 16427
mp 16312 16339 16428
= 247 247
spec 16306 20 592
refl 247
law 16432
mp 16430 16431 16433
intro 16434
mp 16308 16429 16435
mp 16189 16303 16436
mp 16143 16183 16437
= 247 244
= 16134 0
imp 16440 16158
spec 111 247 592
spec 16441 244 16442
= 0 16125
refl 244
law 16445
subst 16444 244 237 592 16446
subst 16440 237 244 16447 592
mp 16439 16443 16448
mp 16139 16438 16449
mp 16131 16132 16450
intro 16451
mp 178 16452 15726
intro 16453
dne 16454
intro 16455
intro 16456
intro 16457
gen 16458
gen 16459
gen 16460
gen 16461
gen 16462
gen 16463
mp 257 16123 16464
intro 16465
imp 3771 95
spec 202 0 592
spec 201 8 16468
imp 7021 410
spec 198 8 592
spec 16470 0 16471
mp 192 16472 592
mp 196 16469 16473
subst 3771 0 8 592 3773
mp 105 8774 16475
mp 109 592 16476
intro 16477
mp 16467 16474 16478
intro 16479
gen 16480
gen 16481
mp 234 16466 16482
intro 16483
spec 190 0 592
mp 184 16485 14824
intro 16486
gen 16487
mp 227 16484 16488
intro 16489
mp 211 15238 592
intro 16491
intro 16492
gen 16493
gen 16494
gen 16495
mp 220 16490 16496
intro 16497
= 161 20
imp 16499 95
all 16500
imp 16501 95
spec 173 8 592
imp 109 6507
imp 4953 16504
imp 109 3848
imp 7351 16506
all 16507
spec 126 9 592
spec 16508 0 16509
spec 16505 8 16510
imp 282 6507
imp 122 16512
spec 202 8 592
spec 16513 0 16514
mp 109 16515 592
mp 179 16516 592
mp 178 16511 16517
mp 196 16518 592
mp 16502 16503 16519
intro 16520
dne 16521
intro 16522
intro 16523
gen 16524
gen 16525
mp 207 16498 16526
intro 16527
mp 184 16485 592
spec 696 0 592
+ 235 8
= 16531 0
= 0 134
refl 136
law 16534
subst 16533 136 20 592 16535
subst 317 20 136 16536 14867
= 16531 129
+ 57 15709
+ 113 185
+ 128 9
= 0 16541
= 16541 0
+ 113 221
+ 128 6641
= 16545 0
+ 57 114
+ 57 4839
= 16548 221
= 129 15434
spec 18 113 592
spec 16550 0 16551
refl 16547
law 16553
subst 16549 114 15709 16552 16554
+ 128 221
+ 57 129
= 16556 16557
+ 237 11
+ 8 545
= 16559 16560
all 16561
spec 37 113 592
spec 16562 57 16563
spec 16558 0 16564
subst 16546 16547 16539 16555 16565
= 16541 129
refl 16540
law 16568
subst 16567 185 221 15701 16569
subst 16543 16544 16539 16566 16570
subst 16542 16540 16539 16571 16569
+ 1102 0
+ 1814 8
= 16574 0
+ 1814 0
= 16576 16557
+ 6641 0
= 16578 6865
all 16579
spec 26 57 592
spec 16580 113 16581
spec 16577 0 16582
subst 16575 16547 16539 16555 16583
= 16531 16
+ 113 57
spec 16550 57 16551
+ 128 57
= 0 16588
= 16588 0
= 7060 185
refl 7042
law 16592
subst 16591 2382 113 2384 16593
addS 113 1
law 16595
subst 16590 7042 258 16594 16596
refl 16586
law 16598
subst 16589 16586 258 16597 16599
subst 4075 16586 1102 16587 16600
refl 259
law 16602
subst 16585 258 1102 16601 16603
subst 16532 16573 16539 16584 16604
subst 16532 16539 16540 16572 16605
subst 16538 185 8 14897 16606
subst 16532 136 20 16537 16607
mp 4950 16530 16608
intro 16609
mp 698 592 16610
intro 16611
gen 16612
mp 188 16529 16613
intro 16614
dne 16615
mp 4953 592 16616
intro 16617
= 113 114
= 0 2382
refl 1897
law 16621
subst 16620 1897 20 1899 16622
subst 16619 1 0 14822 16623
subst 1807 28 8 592 16624
mp 40 592 16625
intro 16626
dne 16627
mp 4953 592 16628
intro 16629
mp 184 16618 16630
intro 16631
dne 16632
mp 4953 592 16633
intro 16634
gen 16635
mp 108 592 16636
intro 16637
dne 16638
intro 16639
intro 16640
gen 16641
gen 16642
mp 203 16528 16643
intro 16644
= 11 160
imp 16646 95
all 16647
imp 16648 95
imp 341 16649
all 16650
imp 198 16651
all 16652
imp 103 95
= 11 1
imp 16655 95
all 16656
imp 16657 95
imp 16654 16658
all 16659
ind 198
mp 103 592 14754
intro 16662
dne 16663
intro 16664
gen 16665
mp 16660 16661 16666
= 28 258
imp 16668 95
all 16669
imp 16670 95
= 11 235
imp 16672 95
all 16673
imp 16674 95
spec 167 0 592
spec 166 20 16676
spec 15239 0 592
imp 12426 15906
spec 167 20 592
spec 16679 0 16680
mp 122 16681 592
subst 3848 185 8 14897 16682
mp 4953 592 16683
intro 16684
mp 7021 16678 16685
mp 410 16677 16686
subst 16675 185 8 14897 16687
mp 16671 592 16688
intro 16689
gen 16690
mp 188 16529 16691
intro 16692
dne 16693
mp 16649 592 16694
intro 16695
= 11 258
imp 16697 95
all 16698
imp 16699 95
spec 103 9 592
subst 16700 1 0 14822 16701
mp 16649 592 16702
intro 16703
mp 184 16696 16704
intro 16705
dne 16706
intro 16707
gen 16708
intro 16709
gen 16710
mp 16653 16667 16711
mp 199 16645 16712
intro 16713
= 185 1
imp 16715 95
= 9 185
imp 16717 95
all 16718
imp 16719 95
imp 16716 16720
imp 190 16721
all 16722
imp 3582 95
= 1 185
imp 16725 95
all 16726
imp 16727 95
imp 16724 16728
ind 190
mp 3582 592 3588
intro 16731
dne 16732
intro 16733
mp 16729 16730 16734
= 185 185
spec 16718 0 592
refl 185
law 16738
mp 16736 16737 16739
intro 16740
intro 16741
intro 16742
gen 16743
mp 16723 16735 16744
mp 191 16714 16745
intro 16746
mp 178 16511 592
spec 111 0 592
spec 110 8 16749
subst 502 8 0 592 14896
mp 3771 16750 16751
mp 196 16748 16752
mp 16502 16503 16753
intro 16754
intro 16755
gen 16756
gen 16757
mp 182 16747 16758
intro 16759
nz 0
law 16761
+ 8 185
= 16763 2338
+ 0 9
= 16765 2
= 9 1
imp 16766 16767
+ 0 160
= 16769 16
imp 16770 6624
all 16771
spec 49 185 592
spec 16772 1 16773
spec 16768 8 16774
+ 20 9
= 16776 0
= 0 1897
refl 2338
law 16779
subst 16778 2338 8 2340 16780
subst 9074 8 2338 16781 592
= 0 8862
+ 1652 8
= 16784 0
= 6866 221
spec 14395 0 14396
refl 6865
law 16788
subst 16786 11 16 16787 16789
+ 1652 0
+ 57 28
= 16791 16792
spec 16580 8 16581
spec 16793 0 16794
subst 16785 6865 4093 16790 16795
= 8862 16
spec 14395 57 14396
+ 20 57
= 0 16799
= 16799 0
= 7025 185
refl 7074
law 16803
subst 16802 2338 8 2340 16804
addS 8 1
law 16806
subst 16801 7074 9 16805 16807
refl 15687
law 16809
subst 16800 15687 9 16808 16810
subst 6619 15687 6641 16798 16811
refl 10
law 16813
subst 16797 9 6641 16812 16814
subst 9074 16578 4093 16796 16815
subst 16783 10 4093 16816 16814
+ 8 221
+ 20 6641
= 16819 0
+ 20 221
= 16821 16792
+ 113 11
+ 8 114
= 16823 16824
all 16825
spec 37 8 592
spec 16826 57 16827
spec 16822 0 16828
subst 16820 6865 4093 16790 16829
= 16776 28
refl 16763
law 16832
subst 16831 185 221 15701 16833
subst 16777 16818 4093 16830 16834
subst 16777 4093 10 16817 16835
subst 16777 10 2338 16782 16836
mp 16764 16775 16837
mp 16715 16762 16838
mp 95 592 16839
intro 16840
gen 16841
mp 171 592 16842
intro 16843
dne 16844
intro 16845
gen 16846
mp 174 16760 16847
intro 16848
spec 15924 0 592
= 724 185
= 0 136
refl 28
law 16853
subst 16852 28 8 592 16854
subst 502 8 28 16855 14896
s 28
s 136
= 0 16858
= 16858 0
+ 45 57
+ 674 57
= 16862 0
+ 0 1652
= 16818 6865
spec 37 0 592
spec 36 57 16866
spec 16865 20 16867
+ 0 16799
+ 8 16586
= 16870 11
= 114 15709
spec 18 20 592
spec 16872 57 16873
refl 16869
law 16875
subst 16871 16799 1652 16874 16876
+ 674 0
= 16878 16824
spec 26 0 592
spec 25 20 16880
spec 16879 57 16881
subst 16863 16869 16864 16877 16882
subst 16863 16864 10758 16868 16883
= 0 16862
+ 45 1
s 16886
+ 674 1
s 16888
= 16889 185
add0 45
law 16891
refl 16887
law 16893
subst 16890 16886 45 16892 16894
addS 45 1
law 16896
subst 16863 16887 10655 16895 16897
refl 16861
law 16899
subst 16885 16861 10655 16898 16900
= 16858 185
spec 16872 0 16873
refl 16857
law 16904
subst 16902 28 45 16903 16905
subst 16860 10655 16861 16901 16906
subst 16860 16861 10758 16884 16907
subst 16859 16857 10758 16908 16905
+ 1102 8
= 16910 0
+ 57 136
= 16912 221
refl 16792
law 16914
subst 16913 28 45 16903 16915
= 16573 16547
spec 16580 20 16581
spec 16917 0 16918
subst 16911 16792 10758 16916 16919
= 724 16
= 0 16586
= 16586 0
= 7042 185
refl 7025
law 16925
subst 16924 1897 20 1899 16926
addS 20 1
law 16928
subst 16923 7025 160 16927 16929
refl 16799
law 16931
subst 16922 16799 160 16930 16932
subst 1651 16799 1652 16874 16933
refl 161
law 16935
subst 16921 160 1652 16934 16936
subst 1444 16791 10758 16920 16937
subst 1444 10758 16857 16909 16938
subst 16851 28 8 16856 16939
mp 162 16850 16940
intro 16941
mp 15926 592 16942
intro 16943
gen 16944
mp 108 592 16945
intro 16946
dne 16947
intro 16948
gen 16949
gen 16950
mp 168 16849 16951
intro 16952
+ 393 0
= 16954 147
imp 16955 95
all 16956
imp 16957 95
+ 15277 0
= 16959 393
imp 16960 95
all 16961
imp 16962 95
* 8 113
+ 16964 395
+ 393 16965
= 16966 147
spec 16961 16965 592
* 20 128
+ 16969 70
+ 15277 16970
= 16971 14386
= 0 6226
refl 629
law 16974
subst 16973 629 128 592 16975
subst 14329 128 629 16976 16048
* 6226 8
+ 16969 16978
+ 15277 16979
* 6226 0
= 16980 16981
subst 12354 114 20 592 12356
subst 317 20 114 16983 14867
= 16980 0
+ 16964 15294
+ 15316 16986
+ 70 16987
* 629 114
* 6226 4839
= 0 16990
= 16990 0
+ 8 237
* 16993 15709
+ 20 362
+ 8 128
* 16995 16996
= 16997 0
+ 70 16964
+ 15316 15294
+ 16999 17000
+ 15456 16969
* 128 362
+ 15318 17003
+ 17002 17004
= 17005 0
+ 16964 17000
+ 70 17007
+ 16969 17004
+ 15456 17009
+ 15456 0
= 17010 17011
+ 16969 15538
+ 16969 0
+ 15318 17014
= 17013 17015
+ 15294 11
+ 15294 0
+ 8 17018
= 17017 17019
all 17020
spec 37 16964 592
spec 17021 15316 17022
spec 17016 15294 17023
refl 17008
law 17025
subst 17012 17007 16987 17024 17026
+ 17002 0
+ 15456 17014
= 17028 17029
+ 15457 8
+ 17031 0
+ 15457 11
= 17032 17033
all 17034
spec 26 70 592
spec 17035 16964 17036
spec 17030 17000 17037
subst 17006 17008 16988 17027 17038
* 8 15709
* 237 15709
+ 17040 17041
* 20 16996
* 362 16996
+ 17043 17044
= 17045 0
+ 16999 17041
+ 17002 17044
= 17048 17028
= 17044 0
+ 369 393
+ 14586 15277
= 17052 0
+ 15316 393
+ 15318 15277
= 17055 15538
refl 17054
law 17057
subst 17056 393 15294 15306 17058
= 17052 15310
refl 17051
law 17061
subst 17060 369 15316 15355 17062
subst 17053 17054 17000 17059 17063
* 362 11
+ 14586 367
= 17065 17066
spec 15428 0 15429
spec 17067 113 17068
subst 17050 17051 17000 17064 17069
refl 17047
law 17071
subst 17049 17041 17000 17070 17072
+ 0 17044
= 17045 17074
= 17043 0
+ 65 16964
+ 75 16969
+ 0 16969
= 17078 17079
= 76 14381
spec 72 8 592
spec 17081 0 17082
refl 17077
law 17084
subst 17080 65 70 17083 17085
* 113 11
+ 149 304
= 17087 17088
all 17089
spec 80 8 592
spec 17090 0 17091
spec 78 113 17092
subst 17076 17077 16999 17086 17093
refl 17042
law 17095
subst 17075 17040 16999 17094 17096
subst 17046 17047 17001 17073 17097
* 16995 0
+ 76 367
= 17099 17100
* 136 0
+ 304 65
= 17102 17103
all 17104
spec 86 8 592
spec 17105 237 17106
spec 17101 15709 17107
subst 16998 17042 17001 17098 17108
subst 16998 17001 16988 17039 17109
* 16993 114
* 16995 4839
= 17112 17099
refl 17111
law 17114
subst 17113 114 15709 16552 17115
* 0 4839
= 16990 17117
+ 0 362
= 534 17119
spec 18 237 592
spec 17120 8 17121
refl 16989
law 17123
subst 17118 629 16993 17122 17124
subst 16992 17111 16994 17116 17125
subst 16992 16994 16988 17110 17126
subst 16991 16989 16988 17127 17124
+ 15316 16964
+ 70 17129
+ 15294 17130
+ 15318 16969
+ 15456 17132
+ 17003 17133
= 17134 0
+ 15294 17129
+ 70 17136
+ 17003 17132
+ 15456 17138
= 17139 17011
= 17138 0
+ 15294 16964
+ 15316 17142
+ 17003 16969
+ 15318 17144
= 17145 15538
+ 17003 0
+ 0 17003
= 17147 17148
spec 18 15294 592
spec 17149 16964 17150
refl 17143
law 17152
subst 17146 17142 16986 17151 17153
+ 17003 15538
+ 15318 17147
= 17155 17156
* 237 599
+ 17158 11
+ 17158 0
+ 8 17160
= 17159 17161
all 17162
spec 37 15294 592
spec 17163 15316 17164
spec 17157 16964 17165
subst 17141 17143 16987 17154 17166
refl 17137
law 17168
subst 17140 17136 16987 17167 17169
+ 17003 17011
+ 15456 17147
= 17171 17172
spec 17163 70 17164
spec 17173 17129 17174
subst 17135 17137 16988 17170 17175
* 629 0
+ 16964 17177
+ 15294 17178
+ 17003 16979
= 17180 17147
= 16979 0
+ 70 15316
+ 16964 17183
+ 15456 15318
+ 16969 17185
= 17186 0
+ 16964 15316
+ 70 17188
+ 16969 15318
+ 15456 17190
= 17191 17011
= 17014 17079
spec 18 16964 592
spec 17193 15316 17194
refl 17189
law 17196
subst 17192 17188 17129 17195 17197
+ 16969 17011
= 17199 17029
spec 17021 70 17022
spec 17200 15316 17201
subst 17187 17189 17130 17198 17202
= 16979 17014
= 16978 0
* 16993 0
* 16995 8
= 17207 0
+ 65 369
+ 75 14586
= 17210 0
+ 70 369
+ 15456 14586
= 17213 17011
refl 17212
law 17215
subst 17214 369 15316 15355 17216
+ 0 14586
= 17210 17218
refl 17209
law 17220
subst 17219 65 70 17083 17221
subst 17211 17212 17183 17217 17222
spec 17101 0 17107
subst 17208 17209 17183 17223 17224
= 16978 70
refl 17177
law 17227
subst 17226 629 16993 17122 17228
subst 17205 17206 17183 17225 17229
refl 17178
law 17231
subst 17204 17177 17183 17230 17232
subst 17182 17184 17130 17203 17233
refl 17179
law 17235
subst 17181 17178 17130 17234 17236
+ 0 16979
= 16980 17238
+ 393 17178
refl 17240
law 17241
subst 17239 393 15294 15306 17242
subst 16985 17179 17131 17237 17243
subst 16985 17131 16988 17176 17244
subst 16985 16988 16989 17128 17245
subst 16982 114 20 16984 17246
subst 16972 629 128 16977 17247
mp 16967 16968 17248
intro 17249
mp 16963 592 17250
intro 17251
gen 17252
mp 117 592 17253
intro 17254
dne 17255
mp 16958 592 17256
intro 17257
gen 17258
mp 132 592 17259
intro 17260
dne 17261
intro 17262
intro 17263
gen 17264
gen 17265
gen 17266
gen 17267
mp 159 16953 17268
intro 17269
+ 237 113
+ 17271 0
= 17272 134
imp 17273 95
all 17274
imp 17275 95
+ 362 128
+ 17277 0
= 17278 17271
imp 17279 95
all 17280
imp 17281 95
+ 17271 11
= 17283 134
spec 17280 11 592
+ 17277 21
= 17286 15709
= 17286 8726
= 17286 0
+ 8 540
+ 0 17290
+ 629 114
+ 6226 4839
= 0 17293
= 17293 0
+ 16993 15709
+ 16995 16996
= 17297 0
+ 8 11305
spec 16826 0 16827
spec 35 540 17300
+ 237 15709
+ 8 17302
+ 362 16996
+ 20 17304
= 17305 28
= 17304 0
+ 0 17271
+ 8 17277
= 17309 11
spec 17120 113 17121
refl 17308
law 17312
subst 17310 17271 540 17311 17313
+ 599 11
+ 8 4897
= 17315 17316
all 17317
spec 37 237 592
spec 17318 0 17319
spec 15614 113 17320
subst 17307 17308 11305 17314 17321
refl 17303
law 17323
subst 17306 17302 11305 17322 17324
+ 16995 0
+ 20 534
= 17326 17327
+ 136 0
= 17329 16823
all 17330
spec 26 8 592
spec 17331 237 17332
spec 17328 15709 17333
subst 17298 17303 17299 17325 17334
subst 17298 17299 17291 17301 17335
+ 16993 114
+ 16995 4839
= 17338 17326
refl 17337
law 17340
subst 17339 114 15709 16552 17341
+ 0 4839
= 17293 17343
refl 17292
law 17345
subst 17344 629 16993 17122 17346
subst 17295 17337 17296 17342 17347
subst 17295 17296 17291 17336 17348
subst 17294 17292 17291 17349 17346
+ 540 16
+ 7301 3815
= 17352 0
+ 0 16993
+ 113 17354
+ 8 16995
+ 128 17356
= 17357 0
+ 113 16993
+ 0 17359
+ 128 16995
+ 8 17361
= 17362 11
+ 128 28
= 17364 7417
spec 16562 8 16563
spec 17365 237 17366
refl 17360
law 17368
subst 17363 17359 17290 17367 17369
+ 128 11
+ 8 129
= 17371 17372
spec 16562 0 16563
spec 17373 16993 17374
subst 17358 17360 17291 17370 17375
+ 237 16
+ 113 17377
+ 362 3815
+ 128 17379
= 17380 129
= 17379 0
+ 0 629
+ 8 6226
= 17384 11
refl 17383
law 17386
subst 17385 629 16993 17122 17387
spec 15614 8 17320
subst 17382 17383 17354 17388 17389
refl 17378
law 17391
subst 17381 17377 17354 17390 17392
+ 128 534
= 11046 17394
= 8721 16559
all 17396
spec 26 113 592
spec 17397 237 17398
spec 17395 16 17399
subst 17353 17378 17355 17393 17400
subst 17353 17355 17291 17376 17401
+ 540 11
+ 7301 21
= 17404 11046
refl 17403
law 17406
subst 17405 11 16 16787 17407
+ 0 21
= 17286 17409
refl 17283
law 17411
subst 17410 17271 540 17311 17412
subst 17289 17403 17351 17408 17413
subst 17289 17351 17291 17402 17414
subst 17289 17291 17292 17350 17415
subst 17288 114 20 16984 17416
subst 17287 629 128 16977 17417
mp 17284 17285 17418
intro 17419
mp 17282 592 17420
intro 17421
gen 17422
mp 117 592 17423
intro 17424
dne 17425
mp 17276 592 17426
intro 17427
gen 17428
mp 132 592 17429
intro 17430
dne 17431
intro 17432
intro 17433
gen 17434
gen 17435
gen 17436
gen 17437
mp 146 17270 17438
intro 17439
= 129 20
imp 17441 95
all 17442
imp 17443 95
= 17371 20
spec 11098 11 592
+ 237 21
= 17447 0
= 17447 16
= 0 3539
refl 4839
law 17451
subst 17450 4839 113 592 17452
refl 113
law 17454
subst 14294 113 4839 17453 17455
+ 0 16996
= 0 12306
= 12306 0
+ 16996 0
+ 20 237
+ 17461 8
= 17462 0
+ 8 15434
spec 35 128 17300
+ 20 629
= 17466 28
spec 15520 0 15521
refl 17372
law 17469
subst 17467 129 15434 17468 17470
+ 17461 0
+ 20 545
= 17472 17473
spec 17331 128 17332
spec 17474 0 17475
subst 17463 17372 17464 17471 17476
subst 17463 17464 17457 17465 17477
= 12306 16
spec 15520 8 15521
refl 10488
law 17481
subst 17479 4839 16996 17480 17482
subst 17459 17460 17457 17478 17483
subst 17458 10488 17457 17484 17482
+ 128 16
+ 237 3815
= 17487 0
+ 8 3539
= 17489 11
refl 17343
law 17491
subst 17490 4839 16996 17480 17492
spec 15615 0 15616
spec 16561 8 17494
subst 17488 17343 17457 17493 17495
= 17447 545
refl 17371
law 17498
subst 17497 11 16 16787 17499
subst 17448 17486 17457 17496 17500
subst 17448 17457 10488 17485 17501
subst 17449 4839 113 17456 17502
subst 17448 114 20 16984 17503
mp 17445 17446 17504
intro 17505
mp 11100 592 17506
intro 17507
gen 17508
mp 117 592 17509
intro 17510
dne 17511
mp 17444 592 17512
intro 17513
gen 17514
mp 117 592 17515
intro 17516
dne 17517
intro 17518
intro 17519
gen 17520
gen 17521
gen 17522
mp 127 17440 17523
intro 17524
= 2338 0
spec 107 1 592
subst 7190 8 0 592 2340
mp 17526 17527 17528
intro 17529
intro 17530
gen 17531
gen 17532
mp 112 17525 17533
intro 17534
spec 101 0 592
mp 6 17536 14489
intro 17537
gen 17538
mp 104 17535 17539
intro 17540
spec 96 1 592
mp 3 17542 1970
intro 17543
gen 17544
mp 99 17541 17545
intro 17546
* 75 185
* 8 185
* 20 17549
= 17548 17550
imp 90 17551
all 17552
* 65 1
* 8 51
= 17554 17555
ind 90
* 75 1
= 17558 0
* 20 1
= 17560 76
= 0 14802
mul0 0
law 17563
refl 51
law 17565
subst 17562 51 1 17564 17566
refl 14802
law 17568
subst 17561 1 51 17567 17569
= 0 17560
mul0 8
law 17572
subst 17571 14802 1 17573 17569
subst 2612 14802 17555 17570 17574
mul0 65
law 17576
subst 17559 1 17555 17575 17577
mp 17556 17557 17578
* 383 9
= 17580 0
+ 88 75
* 383 8
+ 17583 383
= 17584 0
+ 89 75
* 113 75
+ 17587 383
= 17588 0
+ 65 8
* 20 17590
+ 75 20
* 113 17592
= 17593 304
* 20 9
= 0 17595
mulS 8 0
law 17597
refl 17549
law 17599
subst 17596 17549 17590 17598 17600
refl 17591
law 17602
subst 17594 17590 17549 17601 17603
= 0 17593
* 113 438
+ 17587 304
= 17606 17607
* 128 11
+ 274 395
= 17609 17610
all 17611
spec 80 20 592
spec 17612 65 17613
spec 17608 8 17614
subst 17605 17591 17586 17615 17603
subst 17589 17591 17550 17604 17616
+ 0 383
= 17584 17618
refl 17582
law 17620
subst 17619 88 89 592 17621
subst 17585 17586 17550 17617 17622
mulS 75 0
law 17624
subst 17581 17582 17550 17623 17625
intro 17626
gen 17627
mp 17553 17579 17628
gen 17629
gen 17630
mp 93 17547 17631
intro 17632
* 345 8
= 17634 0
* 0 21
* 8 345
= 17637 0
+ 14381 70
+ 16964 15456
= 17640 0
+ 76 70
+ 149 15456
= 17643 14243
spec 72 0 592
spec 71 8 17645
refl 17642
law 17647
subst 17644 70 65 17646 17648
+ 0 15456
= 17640 17650
spec 71 20 17645
refl 17639
law 17653
subst 17651 14381 76 17652 17654
subst 17641 17642 83 17649 17655
* 8 114
+ 16964 65
= 17657 17658
spec 80 0 592
spec 79 20 17660
spec 17659 8 17661
subst 17638 17639 83 17656 17662
* 345 0
* 0 345
= 17664 17665
spec 72 21 592
spec 17666 0 17667
subst 17635 17636 83 17663 17668
gen 17669
gen 17670
gen 17671
mp 87 17633 17672
intro 17673
* 20 16763
* 20 185
+ 75 17676
= 17675 17677
imp 78 17678
all 17679
* 8 2
+ 65 14802
= 17681 17682
ind 78
* 20 2338
= 17685 0
= 75 0
+ 65 1
+ 75 1
= 17689 438
refl 17688
law 17691
subst 17690 1 14802 17574 17692
= 0 17689
add0 65
law 17695
subst 17694 17688 65 17696 17692
subst 17687 17688 17682 17693 17697
= 17685 76
refl 17681
law 17700
subst 17699 2 0 1970 17701
subst 17686 65 17682 17698 17702
mp 17683 17684 17703
* 113 16776
= 17705 0
* 20 12
* 113 6512
= 17708 0
+ 74 20
* 113 21
+ 17711 113
= 17712 0
+ 77 20
+ 383 149
+ 17715 113
= 17716 0
+ 76 20
+ 75 17718
+ 149 113
+ 383 17720
= 17721 458
* 113 9
= 0 17723
mulS 20 0
law 17725
refl 17676
law 17727
subst 17724 17676 17718 17726 17728
refl 17719
law 17730
subst 17722 17718 17676 17729 17731
+ 17715 0
+ 383 14243
= 17733 17734
+ 14552 0
+ 264 11
= 17736 17737
all 17738
spec 26 75 592
spec 17739 76 17740
spec 17735 20 17741
subst 17717 17719 17677 17732 17742
= 17712 15709
refl 17710
law 17745
subst 17744 74 77 592 17746
subst 17713 17714 17677 17743 17747
mulS 20 11
law 17749
subst 17709 17710 17677 17748 17750
= 17705 304
addS 8 0
law 17753
refl 17675
law 17755
subst 17752 16763 12 17754 17756
subst 17706 17707 17677 17751 17757
intro 17758
gen 17759
mp 17680 17704 17760
gen 17761
gen 17762
mp 81 17674 17763
intro 17764
* 185 8
= 17549 17766
imp 71 17767
all 17768
= 51 54
ind 71
= 14802 0
= 0 796
refl 54
law 17774
subst 17773 54 1 1954 17775
subst 17772 1 54 17776 17564
mp 17770 17771 17777
= 17595 0
= 17592 0
+ 70 8
* 9 20
= 0 17782
spec 68 0 592
spec 67 8 17784
refl 17766
law 17786
subst 17783 17766 17781 17785 17787
= 17592 45
refl 17590
law 17790
subst 17789 65 70 592 17791
subst 17780 17781 17766 17788 17792
subst 17779 17590 17766 17793 17598
intro 17794
gen 17795
mp 17769 17778 17796
gen 17797
mp 73 17765 17798
intro 17799
* 9 185
+ 17549 185
= 17801 17802
imp 67 17803
all 17804
+ 51 1
= 15037 17806
ind 67
= 15041 0
+ 14802 1
= 0 17810
add0 51
law 17812
refl 17806
law 17814
subst 17811 17806 51 17813 17815
subst 2612 51 17806 17816 17567
subst 17809 1 17806 17817 15045
mp 17807 17808 17818
* 160 9
= 17820 0
+ 15939 160
= 17822 0
+ 66 9
+ 75 8
+ 17825 160
= 17826 0
+ 66 8
s 17828
+ 17825 20
s 17830
= 17831 0
+ 17590 0
s 17833
+ 17592 8
s 17835
= 17836 0
+ 17590 185
+ 17592 9
= 17839 16765
refl 17838
law 17841
subst 17840 17590 17549 17601 17842
= 0 17839
addS 17590 0
law 17845
subst 17844 17838 17834 17846 17842
subst 17837 17838 17802 17843 17847
= 17831 185
+ 17825 0
+ 438 8
= 17850 17851
+ 14480 0
+ 458 8
= 17853 17854
all 17855
spec 32 65 592
spec 17856 0 17857
spec 17852 8 17858
refl 17829
law 17860
subst 17849 17828 17833 17859 17861
subst 17832 17834 17802 17848 17862
addS 66 8
law 17864
subst 17827 17829 17802 17863 17865
= 17822 16769
subst 17867 64 66 592 15181
subst 17823 17824 17802 17866 17868
mulS 9 0
law 17870
subst 17821 15179 17802 17869 17871
intro 17872
gen 17873
mp 17805 17819 17874
gen 17875
mp 69 17800 17876
intro 17877
* 57 185
= 17879 185
imp 62 17880
all 17881
ind 62
mul0 57
law 17884
mp 13581 17883 17885
* 57 9
= 17887 0
= 6575 0
s 1386
s 6724
= 17891 0
s 61
s 785
= 17894 185
refl 17893
law 17896
subst 17895 61 0 592 17897
= 17891 185
add0 61
law 17900
refl 17890
law 17902
subst 17899 1386 61 17901 17903
subst 17892 17893 185 17898 17904
addS 61 1
law 17906
subst 17889 17890 185 17905 17907
mulS 57 0
law 17909
subst 17888 1086 185 17908 17910
intro 17911
gen 17912
mp 17882 17886 17913
mp 63 17878 17914
intro 17915
* 8 57
= 17917 0
+ 51 0
+ 14802 8
= 17920 0
= 17920 16
refl 17919
law 17923
subst 17922 51 1 17564 17924
subst 17921 5 0 14489 17925
mulS 0 1
law 17927
subst 17918 17919 0 17926 17928
gen 17929
mp 60 17916 17930
intro 17931
* 1 185
= 17933 1
imp 55 17934
all 17935
* 1 1
= 17937 1
ind 55
mul0 1
law 17940
mp 17938 17939 17941
* 1 9
= 17943 0
= 6644 0
add0 54
law 17946
subst 17945 54 1 592 17947
mulS 1 0
law 17949
subst 17944 1087 1 17948 17950
intro 17951
gen 17952
mp 17936 17942 17953
mp 56 17932 17954
intro 17955
gen 17564
mp 53 17956 17957
intro 17958
= 114 28
imp 17960 15737
= 129 11
imp 17962 2320
all 17963
spec 43 20 592
spec 17964 8 17965
spec 17961 0 17966
= 136 0
subst 3767 16 11 15245 592
subst 17968 45 11 17969 16903
mp 39 17967 17970
intro 17971
gen 17972
gen 17973
gen 17974
mp 50 17959 17975
intro 17976
+ 20 185
= 17978 16763
imp 17979 40
imp 41 17980
all 17981
= 2338 2
imp 17983 105
ind 41
subst 7190 2 0 1970 592
subst 281 2338 0 17986 16781
intro 17987
mp 17984 17985 17988
= 16857 12
inj 28 11
law 17991
+ 113 9
= 17993 0
subst 17994 16763 12 17754 592
= 0 17993
addS 20 0
law 17997
refl 17978
law 17999
subst 17996 17978 16857 17998 18000
subst 16860 17978 12 17995 18001
mp 17990 17992 18002
mp 39 592 18003
intro 18004
intro 18005
gen 18006
mp 17982 17989 18007
gen 18008
gen 18009
mp 44 17977 18010
intro 18011
+ 345 8
= 18013 0
+ 20 114
= 11453 18015
spec 17331 20 17332
spec 18016 0 18017
= 18013 16
spec 16872 8 16873
refl 22
law 18021
subst 18019 21 3815 18020 18022
subst 18014 3822 34 18018 18023
= 0 18013
+ 113 28
= 6420 18026
= 10488 17371
all 18028
spec 26 20 592
spec 18029 8 18030
spec 18027 0 18031
subst 18025 22 23 18032 18022
subst 10903 22 34 18024 18033
gen 18034
gen 18035
gen 18036
mp 38 18012 18037
intro 18038
+ 136 20
= 0 18040
spec 18029 0 18030
spec 17330 8 18042
refl 29
law 18044
subst 18041 29 3860 18043 18045
= 10600 114
refl 23
law 18048
subst 18047 11 16 16787 18049
subst 10903 3860 29 18046 18050
subst 18014 23 29 18051 18032
gen 18052
gen 18053
gen 18054
mp 33 18039 18055
intro 18056
+ 21 185
+ 20 16763
= 18058 18059
imp 24 18060
all 18061
+ 11 1
+ 8 2
= 18063 18064
ind 24
+ 21 1
= 18067 0
= 21 28
= 0 2338
refl 2
law 18071
subst 18070 2 0 1970 18072
subst 18069 0 2 18073 11120
add0 11
law 18075
subst 18068 11 18064 18074 18076
mp 18065 18066 18077
+ 345 9
= 18079 0
s 22
s 18013
= 18082 0
s 23
s 10600
= 18085 0
+ 20 12
+ 113 6512
= 18088 114
= 0 16776
subst 18090 16763 12 17754 16833
refl 18087
law 18092
subst 18089 12 16763 18091 18093
= 0 18088
addS 20 11
law 18096
subst 18095 18087 18084 18097 18093
subst 18086 18087 18059 18094 18098
= 18082 185
refl 18081
law 18101
subst 18100 22 23 592 18102
subst 18083 18084 18059 18099 18103
addS 21 0
law 18105
subst 18080 18081 18059 18104 18106
intro 18107
gen 18108
mp 18062 18078 18109
gen 18110
gen 18111
mp 27 18057 18112
intro 18113
= 16763 7073
imp 17 18115
all 18116
= 2 5
ind 17
= 0 2332
refl 5
law 18121
subst 18120 5 0 14489 18122
subst 17526 0 5 18123 1970
mp 18118 18119 18124
spec 14 0 592
spec 13 8 18126
subst 7083 7073 3908 18127 7121
= 6512 185
refl 12
law 18130
subst 18129 11 16 592 18131
subst 6864 3908 7073 18128 18132
subst 16777 12 7073 18133 17754
intro 18134
gen 18135
mp 18117 18125 18136
gen 18137
mp 19 18114 18138
intro 18139
+ 9 185
s 16763
= 18141 18142
imp 13 18143
all 18144
+ 185 1
= 18146 15690
ind 13
+ 9 1
= 18149 0
subst 16717 0 2 18073 16739
add0 185
law 18152
subst 18150 185 15690 18151 18153
mp 18147 18148 18154
+ 160 9
= 18156 0
s 10
s 8862
= 18159 0
s 12
s 6512
= 18162 185
refl 18161
law 18164
subst 18163 12 16763 18091 18165
= 18159 185
refl 18158
law 18168
subst 18167 10 12 592 18169
subst 18160 18161 18142 18166 18170
addS 9 0
law 18172
subst 18157 18158 18142 18171 18173
intro 18174
gen 18175
mp 18145 18155 18176
gen 18177
mp 15 18140 18178
intro 18179
+ 1 185
= 18181 185
imp 6 18182
all 18183
ind 6
mp 1239 18185 1905
+ 1 9
= 18187 0
s 5
s 2332
= 18190 185
refl 18189
law 18192
subst 18191 5 0 592 18193
addS 1 0
law 18195
subst 18188 18189 185 18194 18196
intro 18197
gen 18198
mp 18184 18186 18199
mp 7 18180 18200
intro 18201
gen 1970
mp 4 18202 18203"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n2 + n6) = n0) → False)) → False) → ((n2 + n3) = n0)) → ((((∀ n6 : Nat, (((n0 + n6) = n2) → False)) → False) → (n3 = 0)) → False)) → False) → (((((n0 = 0) → (n4 = (n3 + n1))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((n0 * n6) + n4) = (n3 + n1)) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, (((n0 + n6) = (n3 + n1)) → False)) → False) → ((n0 + n5) = (n3 + n1))) → ((((∀ n6 : Nat, ((((n3 + n1) + n6) = n0) → False)) → False) → (n5 = 0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, (((n4 + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n2 + n6) = n1) → False)) → False)) → ((((∀ n6 : Nat, (((n2 + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n4 + n6) = n1) → False)) → False)) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n2 + n6) = n0)) → ((n2 + n3) = n0)) ∧ ((∃ n6 : Nat, ((n0 + n6) = n2)) → (n3 = 0))) → ((((n0 = 0) → (n4 = (n3 + n1))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) ∧ (∃ n6 : Nat, (((n0 * n6) + n4) = (n3 + n1)))))) → ((((∃ n6 : Nat, ((n0 + n6) = (n3 + n1))) → ((n0 + n5) = (n3 + n1))) ∧ ((∃ n6 : Nat, (((n3 + n1) + n6) = n0)) → (n5 = 0))) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n2) + n6) = n0)) → (((∃ n6 : Nat, ((n4 + n6) = n1)) → (∃ n6 : Nat, ((n2 + n6) = n1))) ∧ ((∃ n6 : Nat, ((n2 + n6) = n1)) → (∃ n6 : Nat, ((n4 + n6) = n1))))))))))))))) :=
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
