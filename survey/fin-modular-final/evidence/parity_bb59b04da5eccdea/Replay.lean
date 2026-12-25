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
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
v n2
= 10 11
imp 9 12
+ 4 2
= 14 0
imp 15 6
all 16
imp 17 6
s 11
= 10 19
imp 18 20
imp 21 6
imp 13 22
imp 23 6
z
s 25
+ 2 26
= 27 0
imp 9 28
= 2 0
imp 18 30
imp 31 6
imp 29 32
imp 33 6
+ 11 10
+ 2 2
= 35 36
imp 37 6
all 38
imp 39 6
+ 4 0
s 26
* 42 2
+ 43 26
= 41 44
imp 45 6
all 46
imp 47 6
imp 40 48
imp 48 40
imp 50 6
imp 49 51
imp 52 6
imp 34 53
imp 24 54
all 55
all 56
all 57
all 58"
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
= 10 20
imp 208 95
all 209
imp 210 95
imp 192 211
all 212
all 213
imp 178 95
imp 215 196
all 216
all 217
= 113 8
= 20 0
+ 113 20
= 221 11
imp 220 222
imp 219 223
all 224
all 225
all 226
all 227
+ 57 0
= 185 229
all 230
* 1 20
+ 232 0
= 8 233
imp 105 234
all 235
all 236
all 237
v n6
v n5
+ 239 240
= 241 20
+ 128 113
= 243 8
* 239 0
+ 245 128
* 240 0
+ 247 113
+ 246 248
+ 76 8
= 249 250
imp 244 251
imp 242 252
all 253
all 254
all 255
all 256
all 257
all 258
all 259
= 229 8
imp 261 95
all 262
imp 263 95
imp 264 189
all 265
* 113 20
= 267 65
imp 220 268
imp 219 269
all 270
all 271
all 272
all 273
* 240 128
= 275 20
* 240 113
= 277 8
* 128 0
+ 279 113
* 240 280
= 281 250
imp 278 282
imp 276 283
all 284
all 285
all 286
all 287
all 288
all 289
s 113
+ 291 0
= 292 128
imp 293 95
all 294
imp 295 95
imp 296 95
+ 0 0
= 21 298
imp 299 95
all 300
imp 301 95
s 57
* 303 0
+ 304 57
= 243 305
imp 306 95
all 307
imp 308 95
imp 302 309
imp 309 302
imp 311 95
imp 310 312
imp 313 95
hyp
= 8 160
= 0 113
+ 221 57
= 11 318
+ 240 128
= 320 305
imp 321 95
all 322
imp 323 95
spec 265 0 315
= 11 1
imp 326 95
all 327
imp 328 95
imp 329 95
spec 213 0 315
spec 212 1 331
+ 8 8
+ 221 333
* 1 303
+ 334 335
s 336
+ 337 0
= 338 336
imp 339 95
all 340
imp 341 95
+ 21 298
+ 343 335
spec 173 344 315
+ 320 57
+ 346 221
* 8 303
+ 347 348
+ 349 0
= 350 336
imp 351 95
all 352
imp 353 95
= 338 349
imp 355 95
all 356
imp 357 95
+ 20 20
+ 243 359
+ 360 335
s 361
+ 362 0
+ 241 57
+ 364 243
* 20 303
+ 365 366
= 363 367
imp 368 95
all 369
imp 370 95
+ 367 0
= 372 8
imp 373 95
all 374
imp 375 95
= 363 8
imp 377 95
all 378
imp 379 95
imp 376 380
imp 371 381
+ 113 113
+ 320 383
+ 384 335
s 385
+ 386 0
= 387 20
imp 388 95
all 389
imp 390 95
= 387 8
imp 392 95
all 393
imp 394 95
imp 109 395
imp 391 396
all 397
+ 243 57
+ 399 21
* 0 303
+ 400 401
s 344
spec 126 403 315
spec 398 402 404
spec 382 344 405
+ 113 128
+ 403 407
= 408 402
spec 356 407 315
+ 128 240
+ 337 411
= 412 0
* 57 8
* 57 20
* 57 113
* 57 128
+ 417 57
+ 416 418
+ 415 419
+ 414 420
+ 304 421
= 0 349
= 349 0
+ 54 421
* 1 8
* 1 113
* 1 128
+ 428 1
+ 427 429
+ 232 430
+ 426 431
+ 304 432
+ 425 433
+ 421 432
= 435 421
+ 1 303
= 437 303
* 57 240
+ 439 57
+ 417 440
+ 416 441
+ 415 442
* 1 240
+ 444 1
+ 428 445
+ 427 446
+ 232 447
+ 443 448
= 449 443
+ 54 443
+ 304 448
+ 451 452
+ 304 443
= 453 454
imp 450 455
imp 438 456
* 57 239
+ 458 57
+ 439 459
+ 417 460
+ 416 461
* 1 239
+ 463 1
+ 444 464
+ 428 465
+ 427 466
+ 462 467
= 468 8
+ 54 462
+ 304 467
+ 470 471
+ 304 8
= 472 473
imp 469 474
imp 438 475
all 476
= 437 20
v n7
* 57 479
+ 480 57
+ 458 481
+ 439 482
+ 417 483
* 1 479
+ 485 1
+ 463 486
+ 444 487
+ 428 488
+ 484 489
= 490 8
+ 54 484
+ 304 489
+ 492 493
= 494 250
imp 491 495
imp 478 496
all 497
all 498
v n8
* 57 500
+ 501 57
+ 480 502
+ 458 503
+ 439 504
+ 505 113
= 506 8
+ 54 505
+ 304 113
+ 508 509
= 510 250
imp 507 511
imp 478 512
all 513
all 514
all 515
+ 54 128
+ 517 509
= 518 250
imp 244 519
imp 478 520
all 521
all 522
all 523
all 524
+ 1 240
= 526 20
+ 517 248
= 528 250
imp 244 529
imp 527 530
all 531
all 532
all 533
all 534
all 535
spec 259 1 315
spec 536 303 537
spec 525 421 538
spec 516 432 539
spec 499 303 540
spec 477 421 541
spec 457 0 542
spec 6 303 315
mp 438 543 544
+ 420 431
= 546 420
+ 57 1
= 548 57
+ 442 447
= 550 442
+ 61 442
+ 54 447
+ 552 553
= 554 552
imp 551 555
imp 549 556
+ 461 466
= 558 8
+ 61 461
+ 54 466
+ 560 561
+ 61 8
= 562 563
imp 559 564
imp 549 565
all 566
= 548 20
+ 483 488
= 569 8
+ 61 483
+ 54 488
+ 571 572
= 573 250
imp 570 574
imp 568 575
all 576
all 577
+ 504 113
= 579 8
+ 61 504
+ 54 113
+ 581 582
= 583 250
imp 580 584
imp 568 585
all 586
all 587
all 588
+ 61 128
+ 590 582
= 591 250
imp 244 592
imp 568 593
all 594
all 595
all 596
all 597
+ 57 240
= 599 20
+ 590 248
= 601 250
imp 244 602
imp 600 603
all 604
all 605
all 606
all 607
all 608
spec 259 57 315
spec 609 1 610
spec 598 420 611
spec 589 431 612
spec 578 57 613
spec 567 420 614
spec 557 8 615
spec 3 57 315
mp 549 616 617
+ 419 430
= 619 419
+ 441 446
= 621 441
+ 61 441
+ 54 446
+ 623 624
= 625 623
imp 622 626
imp 549 627
+ 460 465
= 629 8
+ 61 460
+ 54 465
+ 631 632
= 633 563
imp 630 634
imp 549 635
all 636
+ 482 487
= 638 8
+ 61 482
+ 54 487
+ 640 641
= 642 250
imp 639 643
imp 568 644
all 645
all 646
+ 503 113
= 648 8
+ 61 503
+ 650 582
= 651 250
imp 649 652
imp 568 653
all 654
all 655
all 656
spec 598 419 611
spec 657 430 658
spec 647 57 659
spec 637 419 660
spec 628 20 661
mp 549 662 617
+ 418 429
= 664 418
+ 440 445
= 666 440
+ 61 440
+ 54 445
+ 668 669
= 670 668
imp 667 671
imp 549 672
+ 459 464
= 674 8
+ 61 459
+ 54 464
+ 676 677
= 678 563
imp 675 679
imp 549 680
all 681
+ 481 486
= 683 8
+ 61 481
+ 54 486
+ 685 686
= 687 250
imp 684 688
imp 568 689
all 690
all 691
+ 502 113
= 693 8
+ 61 502
+ 695 582
= 696 250
imp 694 697
imp 568 698
all 699
all 700
all 701
spec 598 418 611
spec 702 429 703
spec 692 57 704
spec 682 418 705
spec 673 113 706
mp 549 707 617
+ 61 57
+ 54 1
+ 709 710
= 711 709
imp 549 712
imp 549 713
= 548 8
= 711 563
imp 715 716
imp 549 717
all 718
= 711 250
imp 715 720
imp 568 721
all 722
all 723
+ 57 113
= 725 8
+ 709 582
= 727 250
imp 726 728
imp 568 729
all 730
all 731
all 732
spec 598 57 611
spec 733 1 734
spec 724 57 735
spec 719 57 736
spec 714 128 737
mp 549 738 617
mp 549 739 617
mp 665 708 740
mp 620 663 741
mp 547 618 742
mp 436 545 743
= 401 433
= 400 425
+ 426 443
= 347 747
= 348 0
+ 747 0
= 349 750
imp 749 751
imp 748 752
= 365 8
= 366 0
= 367 11
imp 755 756
imp 754 757
all 758
+ 479 239
+ 760 57
+ 761 320
= 762 8
+ 762 20
= 764 11
imp 220 765
imp 763 766
all 767
all 768
spec 227 400 315
spec 769 401 770
spec 759 425 771
spec 753 433 772
= 347 0
+ 232 419
+ 426 775
+ 54 776
+ 415 430
+ 414 778
+ 54 779
+ 777 780
+ 776 779
= 782 421
+ 1 1
= 784 1
+ 427 441
+ 232 786
+ 416 446
+ 415 788
+ 787 789
= 790 443
+ 54 787
+ 54 789
+ 792 793
= 794 451
imp 791 795
imp 785 796
+ 428 460
+ 427 798
+ 417 465
+ 416 800
+ 799 801
= 802 8
+ 54 799
+ 54 801
+ 804 805
+ 54 8
= 806 807
imp 803 808
imp 785 809
all 810
= 784 20
+ 444 482
+ 428 813
+ 439 487
+ 417 815
+ 814 816
= 817 8
+ 54 814
+ 54 816
+ 819 820
= 821 250
imp 818 822
imp 812 823
all 824
all 825
+ 463 503
+ 444 827
+ 828 113
= 829 8
+ 54 828
+ 831 582
= 832 250
imp 830 833
imp 812 834
all 835
all 836
all 837
+ 517 582
= 839 250
imp 244 840
imp 812 841
all 842
all 843
all 844
all 845
spec 536 1 537
spec 846 776 847
spec 838 779 848
spec 826 1 849
spec 811 421 850
spec 797 0 851
spec 3 1 315
mp 785 852 853
+ 775 778
= 855 420
+ 1 57
= 857 57
+ 786 788
= 859 442
+ 54 786
+ 61 788
+ 861 862
= 863 552
imp 860 864
imp 858 865
+ 798 800
= 867 8
+ 54 798
+ 61 800
+ 869 870
= 871 563
imp 868 872
imp 858 873
all 874
= 857 20
+ 813 815
= 877 8
+ 54 813
+ 61 815
+ 879 880
= 881 250
imp 878 882
imp 876 883
all 884
all 885
+ 827 113
= 887 8
+ 54 827
+ 61 113
+ 889 890
= 891 250
imp 888 892
imp 876 893
all 894
all 895
all 896
+ 517 890
= 898 250
imp 244 899
imp 876 900
all 901
all 902
all 903
all 904
spec 536 57 537
spec 905 775 906
spec 897 778 907
spec 886 57 908
spec 875 420 909
spec 866 8 910
spec 6 57 315
mp 858 911 912
+ 54 441
+ 61 446
+ 914 915
= 916 623
imp 622 917
imp 858 918
+ 54 460
+ 61 465
+ 920 921
= 922 563
imp 630 923
imp 858 924
all 925
+ 54 482
+ 61 487
+ 927 928
= 929 250
imp 639 930
imp 876 931
all 932
all 933
+ 54 503
+ 935 890
= 936 250
imp 649 937
imp 876 938
all 939
all 940
all 941
spec 905 419 906
spec 942 430 943
spec 934 57 944
spec 926 419 945
spec 919 20 946
mp 858 947 912
mp 620 948 741
mp 856 913 949
mp 783 854 950
= 21 780
= 399 777
+ 426 787
= 346 954
= 221 0
+ 954 0
= 347 957
imp 956 958
imp 955 959
= 364 8
= 243 0
= 365 11
imp 962 963
imp 961 964
all 965
= 761 8
+ 761 20
= 968 11
imp 220 969
imp 967 970
all 971
all 972
spec 227 399 315
spec 973 21 974
spec 966 777 975
spec 960 780 976
= 346 0
+ 417 1
+ 416 979
+ 232 980
+ 426 981
+ 54 982
+ 428 57
+ 427 984
+ 232 985
+ 426 986
+ 54 987
+ 983 988
+ 982 987
= 990 776
+ 439 1
+ 417 992
+ 427 993
+ 232 994
+ 444 57
+ 428 996
+ 427 997
+ 232 998
+ 995 999
= 1000 787
+ 54 995
+ 54 999
+ 1002 1003
= 1004 792
imp 1001 1005
imp 785 1006
+ 458 1
+ 439 1008
+ 428 1009
+ 427 1010
+ 463 57
+ 444 1012
+ 428 1013
+ 427 1014
+ 1011 1015
= 1016 8
+ 54 1011
+ 54 1015
+ 1018 1019
= 1020 807
imp 1017 1021
imp 785 1022
all 1023
+ 480 1
+ 458 1025
+ 444 1026
+ 428 1027
+ 485 57
+ 463 1029
+ 444 1030
+ 428 1031
+ 1028 1032
= 1033 8
+ 54 1028
+ 54 1032
+ 1035 1036
= 1037 250
imp 1034 1038
imp 812 1039
all 1040
all 1041
+ 501 1
+ 480 1043
+ 463 1044
+ 444 1045
+ 1046 113
= 1047 8
+ 54 1046
+ 1049 582
= 1050 250
imp 1048 1051
imp 812 1052
all 1053
all 1054
all 1055
spec 846 982 847
spec 1056 987 1057
spec 1042 1 1058
spec 1024 776 1059
spec 1007 0 1060
mp 785 1061 853
+ 981 986
= 1063 775
+ 994 998
= 1065 786
+ 54 994
+ 54 998
+ 1067 1068
= 1069 861
imp 1066 1070
imp 785 1071
+ 1010 1014
= 1073 8
+ 54 1010
+ 54 1014
+ 1075 1076
= 1077 807
imp 1074 1078
imp 785 1079
all 1080
+ 1027 1031
= 1082 8
+ 54 1027
+ 54 1031
+ 1084 1085
= 1086 250
imp 1083 1087
imp 812 1088
all 1089
all 1090
+ 1045 113
= 1092 8
+ 54 1045
+ 1094 582
= 1095 250
imp 1093 1096
imp 812 1097
all 1098
all 1099
all 1100
spec 846 981 847
spec 1101 986 1102
spec 1091 1 1103
spec 1081 775 1104
spec 1072 8 1105
mp 785 1106 853
+ 980 985
= 1108 419
+ 993 997
= 1110 441
+ 54 993
+ 54 997
+ 1112 1113
= 1114 914
imp 1111 1115
imp 785 1116
+ 1009 1013
= 1118 8
+ 54 1009
+ 54 1013
+ 1120 1121
= 1122 807
imp 1119 1123
imp 785 1124
all 1125
+ 1026 1030
= 1127 8
+ 54 1026
+ 54 1030
+ 1129 1130
= 1131 250
imp 1128 1132
imp 812 1133
all 1134
all 1135
+ 1044 113
= 1137 8
+ 54 1044
+ 1139 582
= 1140 250
imp 1138 1141
imp 812 1142
all 1143
all 1144
all 1145
spec 846 980 847
spec 1146 985 1147
spec 1136 1 1148
spec 1126 419 1149
spec 1117 20 1150
mp 785 1151 853
+ 979 984
= 1153 418
+ 992 996
= 1155 440
+ 61 992
+ 54 996
+ 1157 1158
= 1159 668
imp 1156 1160
imp 549 1161
+ 1008 1012
= 1163 8
+ 61 1008
+ 54 1012
+ 1165 1166
= 1167 563
imp 1164 1168
imp 549 1169
all 1170
+ 1025 1029
= 1172 8
+ 61 1025
+ 54 1029
+ 1174 1175
= 1176 250
imp 1173 1177
imp 568 1178
all 1179
all 1180
+ 1043 113
= 1182 8
+ 61 1043
+ 1184 582
= 1185 250
imp 1183 1186
imp 568 1187
all 1188
all 1189
all 1190
spec 598 979 611
spec 1191 984 1192
spec 1181 57 1193
spec 1171 418 1194
spec 1162 113 1195
mp 549 1196 617
+ 61 1
+ 54 57
+ 1198 1199
= 1200 709
imp 858 1201
imp 549 1202
= 857 8
= 1200 563
imp 1204 1205
imp 549 1206
all 1207
= 1200 250
imp 1204 1209
imp 568 1210
all 1211
all 1212
+ 1 113
= 1214 8
+ 1198 582
= 1216 250
imp 1215 1217
imp 568 1218
all 1219
all 1220
all 1221
spec 598 1 611
spec 1222 57 1223
spec 1213 57 1224
spec 1208 57 1225
spec 1203 128 1226
mp 549 1227 617
mp 858 1228 912
mp 1154 1197 1229
mp 1109 1152 1230
mp 1064 1107 1231
mp 991 1062 1232
= 57 988
= 243 983
+ 426 995
= 320 1236
= 57 0
+ 1236 0
= 346 1239
imp 1238 1240
imp 1237 1241
= 241 8
= 364 11
imp 1238 1244
imp 1243 1245
all 1246
= 760 8
+ 760 20
= 1249 11
imp 220 1250
imp 1248 1251
all 1252
all 1253
spec 227 243 315
spec 1254 57 1255
spec 1247 983 1256
spec 1242 988 1257
= 320 0
+ 427 979
+ 232 1260
+ 426 1261
+ 54 1262
+ 416 429
+ 232 1264
+ 426 1265
+ 54 1266
+ 1263 1267
+ 1262 1266
= 1269 982
+ 428 992
+ 427 1271
+ 232 1272
+ 417 445
+ 427 1274
+ 232 1275
+ 1273 1276
= 1277 995
+ 54 1273
+ 54 1276
+ 1279 1280
= 1281 1002
imp 1278 1282
imp 785 1283
+ 444 1008
+ 428 1285
+ 427 1286
+ 439 464
+ 428 1288
+ 427 1289
+ 1287 1290
= 1291 8
+ 54 1287
+ 54 1290
+ 1293 1294
= 1295 807
imp 1292 1296
imp 785 1297
all 1298
+ 463 1025
+ 444 1300
+ 428 1301
+ 458 486
+ 444 1303
+ 428 1304
+ 1302 1305
= 1306 8
+ 54 1302
+ 54 1305
+ 1308 1309
= 1310 250
imp 1307 1311
imp 812 1312
all 1313
all 1314
+ 485 1043
+ 463 1316
+ 444 1317
+ 1318 113
= 1319 8
+ 54 1318
+ 1321 582
= 1322 250
imp 1320 1323
imp 812 1324
all 1325
all 1326
all 1327
spec 846 1262 847
spec 1328 1266 1329
spec 1315 1 1330
spec 1299 982 1331
spec 1284 0 1332
mp 785 1333 853
+ 1261 1265
= 1335 981
+ 1272 1275
= 1337 994
+ 54 1272
+ 54 1275
+ 1339 1340
= 1341 1067
imp 1338 1342
imp 785 1343
+ 1286 1289
= 1345 8
+ 54 1286
+ 54 1289
+ 1347 1348
= 1349 807
imp 1346 1350
imp 785 1351
all 1352
+ 1301 1304
= 1354 8
+ 54 1301
+ 54 1304
+ 1356 1357
= 1358 250
imp 1355 1359
imp 812 1360
all 1361
all 1362
+ 1317 113
= 1364 8
+ 54 1317
+ 1366 582
= 1367 250
imp 1365 1368
imp 812 1369
all 1370
all 1371
all 1372
spec 846 1261 847
spec 1373 1265 1374
spec 1363 1 1375
spec 1353 981 1376
spec 1344 8 1377
mp 785 1378 853
+ 1260 1264
= 1380 980
+ 1271 1274
= 1382 993
+ 54 1271
+ 54 1274
+ 1384 1385
= 1386 1112
imp 1383 1387
imp 785 1388
+ 1285 1288
= 1390 8
+ 54 1285
+ 54 1288
+ 1392 1393
= 1394 807
imp 1391 1395
imp 785 1396
all 1397
+ 1300 1303
= 1399 8
+ 54 1300
+ 54 1303
+ 1401 1402
= 1403 250
imp 1400 1404
imp 812 1405
all 1406
all 1407
+ 1316 113
= 1409 8
+ 54 1316
+ 1411 582
= 1412 250
imp 1410 1413
imp 812 1414
all 1415
all 1416
all 1417
spec 846 1260 847
spec 1418 1264 1419
spec 1408 1 1420
spec 1398 980 1421
spec 1389 20 1422
mp 785 1423 853
+ 979 429
= 1425 979
+ 992 445
= 1427 992
+ 54 992
+ 61 445
+ 1429 1430
= 1431 1157
imp 1428 1432
imp 858 1433
+ 1008 464
= 1435 8
+ 54 1008
+ 61 464
+ 1437 1438
= 1439 563
imp 1436 1440
imp 858 1441
all 1442
+ 1025 486
= 1444 8
+ 54 1025
+ 61 486
+ 1446 1447
= 1448 250
imp 1445 1449
imp 876 1450
all 1451
all 1452
+ 54 1043
+ 1454 890
= 1455 250
imp 1183 1456
imp 876 1457
all 1458
all 1459
all 1460
spec 905 979 906
spec 1461 429 1462
spec 1453 57 1463
spec 1443 979 1464
spec 1434 113 1465
mp 858 1466 912
+ 1198 710
= 1468 1198
imp 785 1469
imp 549 1470
= 784 8
= 1468 563
imp 1472 1473
imp 549 1474
all 1475
= 1468 250
imp 1472 1477
imp 568 1478
all 1479
all 1480
spec 1222 1 1223
spec 1481 57 1482
spec 1476 1 1483
spec 1471 128 1484
mp 549 1485 617
mp 785 1486 853
mp 1426 1467 1487
mp 1381 1424 1488
mp 1336 1379 1489
mp 1270 1334 1490
= 113 1267
= 128 1263
+ 426 1273
= 240 1494
= 128 0
+ 1494 0
= 320 1497
imp 1496 1498
imp 1495 1499
= 239 8
= 240 0
= 241 11
imp 1502 1503
imp 1501 1504
all 1505
= 479 8
+ 479 20
= 1508 11
imp 220 1509
imp 1507 1510
all 1511
all 1512
spec 227 128 315
spec 1513 113 1514
spec 1506 1263 1515
spec 1500 1267 1516
= 0 1494
= 1494 0
+ 1 128
spec 6 128 315
+ 1 1262
+ 1 1273
= 1523 5
= 1273 0
+ 1 1261
+ 1 1272
= 1527 5
= 1272 0
+ 1 1260
+ 1 1271
= 1531 5
= 1271 0
+ 1 979
+ 1 992
= 1535 5
= 992 0
+ 128 1
add0 128
law 1539
= 992 2
spec 62 128 315
refl 979
law 1543
subst 1541 417 128 1542 1544
subst 1537 1538 128 1540 1545
refl 1534
law 1547
subst 1536 979 128 1546 1548
+ 0 992
= 1271 1550
spec 55 113 315
refl 1260
law 1553
subst 1551 427 1 1552 1554
subst 1533 1534 1520 1549 1555
subst 1533 1520 128 1521 1556
refl 1530
law 1558
subst 1532 1260 128 1557 1559
+ 0 1271
= 1272 1561
spec 55 20 315
refl 1261
law 1564
subst 1562 232 1 1563 1565
subst 1529 1530 1520 1560 1566
subst 1529 1520 128 1521 1567
refl 1526
law 1569
subst 1528 1261 128 1568 1570
+ 0 1272
= 1273 1572
spec 55 8 315
refl 1262
law 1575
subst 1573 426 1 1574 1576
subst 1525 1526 1520 1571 1577
subst 1525 1520 128 1521 1578
refl 1522
law 1580
subst 1524 1262 128 1579 1581
+ 0 1273
= 1494 1583
spec 55 0 315
refl 1263
law 1586
subst 1584 54 1 1585 1587
subst 1519 1522 1520 1582 1588
subst 1519 1520 128 1521 1589
subst 1518 1263 128 1590 1587
mp 1493 1517 1591
+ 426 1276
= 0 1593
= 1593 0
spec 6 113 315
+ 1 1266
+ 1 1276
= 1598 5
= 1276 0
+ 1 1265
+ 1 1275
= 1602 5
= 1275 0
+ 1 1264
+ 1 1274
= 1606 5
= 1274 0
+ 113 1
add0 113
law 1610
+ 113 429
+ 128 445
= 1613 129
= 445 0
add0 1
law 1616
= 445 2
spec 55 128 315
refl 429
law 1620
subst 1618 428 1 1619 1621
subst 1615 784 1 1617 1622
refl 1612
law 1624
subst 1614 429 1 1623 1625
+ 0 445
= 1274 1627
spec 62 113 315
refl 1264
law 1630
subst 1628 416 113 1629 1631
subst 1608 1612 1609 1626 1632
subst 1608 1609 113 1611 1633
refl 1605
law 1635
subst 1607 1264 113 1634 1636
+ 0 1274
= 1275 1638
refl 1265
law 1640
subst 1639 232 1 1563 1641
subst 1604 1605 1214 1637 1642
subst 1604 1214 113 1596 1643
refl 1601
law 1645
subst 1603 1265 113 1644 1646
+ 0 1275
= 1276 1648
refl 1266
law 1650
subst 1649 426 1 1574 1651
subst 1600 1601 1214 1647 1652
subst 1600 1214 113 1596 1653
refl 1597
law 1655
subst 1599 1266 113 1654 1656
+ 0 1276
= 1593 1658
refl 1267
law 1660
subst 1659 54 1 1585 1661
subst 1595 1597 1214 1657 1662
subst 1595 1214 113 1596 1663
subst 1594 1267 113 1664 1661
mp 1492 1592 1665
subst 1259 1268 983 1491 1666
mp 1235 1258 1667
= 57 987
+ 426 0
= 57 1670
imp 1238 1671
spec 237 0 315
spec 236 57 1673
spec 1672 987 1674
= 57 986
= 57 233
imp 1238 1677
+ 427 0
= 8 1679
imp 105 1680
all 1681
spec 237 8 315
spec 1682 57 1683
spec 1678 986 1684
= 57 985
= 57 1679
imp 1238 1687
+ 428 0
= 8 1689
imp 105 1690
all 1691
spec 237 20 315
spec 1692 57 1693
spec 1688 985 1694
= 57 984
= 57 1689
imp 1238 1697
+ 444 0
= 8 1699
imp 105 1700
all 1701
spec 237 113 315
spec 1702 57 1703
spec 1698 984 1704
= 57 57
= 57 1699
imp 1238 1707
+ 463 0
= 8 1709
imp 105 1710
all 1711
spec 237 128 315
spec 1712 57 1713
spec 1708 57 1714
refl 57
law 1716
mp 1706 1715 1717
mp 1696 1705 1718
mp 1686 1695 1719
mp 1676 1685 1720
mp 1669 1675 1721
mp 1234 1668 1722
subst 978 989 777 1233 1723
mp 953 977 1724
+ 426 778
+ 54 1726
+ 414 431
+ 54 1728
+ 1727 1729
+ 1726 1728
= 1731 779
+ 232 788
+ 415 447
+ 1733 1734
= 1735 789
+ 54 1733
+ 54 1734
+ 1737 1738
= 1739 793
imp 1736 1740
imp 785 1741
+ 427 800
+ 416 466
+ 1743 1744
= 1745 8
+ 54 1743
+ 54 1744
+ 1747 1748
= 1749 807
imp 1746 1750
imp 785 1751
all 1752
+ 428 815
+ 417 488
+ 1754 1755
= 1756 8
+ 54 1754
+ 54 1755
+ 1758 1759
= 1760 250
imp 1757 1761
imp 812 1762
all 1763
all 1764
* 1 500
+ 1766 1
+ 485 1767
+ 458 1768
+ 444 1769
+ 1770 113
= 1771 8
+ 54 1770
+ 1773 582
= 1774 250
imp 1772 1775
imp 812 1776
all 1777
all 1778
all 1779
spec 846 1726 847
spec 1780 1728 1781
spec 1765 1 1782
spec 1753 779 1783
spec 1742 0 1784
mp 785 1785 853
+ 778 431
= 1787 778
+ 788 447
= 1789 788
+ 54 788
+ 61 447
+ 1791 1792
= 1793 862
imp 1790 1794
imp 858 1795
+ 800 466
= 1797 8
+ 54 800
+ 61 466
+ 1799 1800
= 1801 563
imp 1798 1802
imp 858 1803
all 1804
+ 815 488
= 1806 8
+ 54 815
+ 61 488
+ 1808 1809
= 1810 250
imp 1807 1811
imp 876 1812
all 1813
all 1814
+ 1769 113
= 1816 8
+ 54 1769
+ 1818 890
= 1819 250
imp 1817 1820
imp 876 1821
all 1822
all 1823
all 1824
spec 905 778 906
spec 1825 431 1826
spec 1815 57 1827
spec 1805 778 1828
spec 1796 8 1829
mp 858 1830 912
+ 430 430
= 1832 430
+ 446 446
= 1834 446
+ 915 624
= 1836 915
imp 1835 1837
imp 549 1838
+ 465 465
= 1840 8
+ 921 632
= 1842 563
imp 1841 1843
imp 549 1844
all 1845
+ 487 487
= 1847 8
+ 928 641
= 1849 250
imp 1848 1850
imp 568 1851
all 1852
all 1853
+ 1768 113
= 1855 8
+ 61 1768
+ 1857 582
= 1858 250
imp 1856 1859
imp 568 1860
all 1861
all 1862
all 1863
spec 598 430 611
spec 1864 430 1865
spec 1854 57 1866
spec 1846 430 1867
spec 1839 20 1868
mp 549 1869 617
+ 429 429
= 1871 429
+ 445 445
= 1873 445
+ 669 669
= 1875 669
imp 1874 1876
imp 785 1877
+ 464 464
= 1879 8
+ 677 677
= 1881 807
imp 1880 1882
imp 785 1883
all 1884
+ 486 486
= 1886 8
+ 686 686
= 1888 250
imp 1887 1889
imp 812 1890
all 1891
all 1892
+ 1767 113
= 1894 8
+ 54 1767
+ 1896 582
= 1897 250
imp 1895 1898
imp 812 1899
all 1900
all 1901
all 1902
spec 846 429 847
spec 1903 429 1904
spec 1893 1 1905
spec 1885 429 1906
spec 1878 113 1907
mp 785 1908 853
+ 710 710
= 1910 710
imp 785 1911
imp 785 1912
= 1910 807
imp 1472 1914
imp 785 1915
all 1916
= 1910 250
imp 1472 1918
imp 812 1919
all 1920
all 1921
+ 710 582
= 1923 250
imp 1215 1924
imp 812 1925
all 1926
all 1927
all 1928
spec 846 1 847
spec 1929 1 1930
spec 1922 1 1931
spec 1917 1 1932
spec 1913 128 1933
mp 785 1934 853
mp 785 1935 853
mp 1872 1909 1936
mp 1833 1870 1937
mp 1788 1831 1938
mp 1732 1786 1939
= 8 1729
= 20 1727
+ 426 1733
= 113 1943
+ 1943 0
= 221 1945
imp 220 1946
imp 1944 1947
= 128 8
= 113 0
= 243 11
imp 1950 1951
imp 1949 1952
all 1953
= 240 8
+ 240 20
= 1956 11
imp 220 1957
imp 1955 1958
all 1959
all 1960
spec 227 20 315
spec 1961 8 1962
spec 1954 1727 1963
spec 1948 1729 1964
= 0 1943
= 1943 0
+ 1 20
spec 6 20 315
+ 1 1726
+ 1 1733
= 1971 5
= 1733 0
+ 1 778
+ 1 788
= 1975 5
= 788 0
+ 20 1
add0 20
law 1979
+ 20 430
+ 113 446
= 1982 114
= 446 0
+ 1 429
+ 1 445
= 1986 5
refl 1985
law 1988
subst 1987 429 1 1623 1989
= 446 1627
refl 430
law 1992
subst 1991 427 1 1552 1993
subst 1984 1985 784 1990 1994
subst 1984 784 1 1617 1995
refl 1981
law 1997
subst 1983 430 1 1996 1998
+ 0 446
= 788 2000
spec 62 20 315
refl 778
law 2003
subst 2001 415 20 2002 2004
subst 1977 1981 1978 1999 2005
subst 1977 1978 20 1980 2006
refl 1974
law 2008
subst 1976 778 20 2007 2009
+ 0 788
= 1733 2011
refl 1726
law 2013
subst 2012 426 1 1574 2014
subst 1973 1974 1968 2010 2015
subst 1973 1968 20 1969 2016
refl 1970
law 2018
subst 1972 1726 20 2017 2019
+ 0 1733
= 1943 2021
refl 1727
law 2023
subst 2022 54 1 1585 2024
subst 1967 1970 1968 2020 2025
subst 1967 1968 20 1969 2026
subst 1966 1727 20 2027 2024
mp 1942 1965 2028
+ 426 1734
= 0 2030
= 2030 0
+ 1 8
spec 6 8 315
+ 1 1728
+ 1 1734
= 2036 5
= 1734 0
+ 8 1
add0 8
law 2040
+ 8 431
+ 20 447
= 2043 28
= 447 0
+ 1 430
+ 1 446
= 2047 5
refl 2046
law 2049
subst 2048 430 1 1996 2050
= 447 2000
refl 431
law 2053
subst 2052 232 1 1563 2054
subst 2045 2046 784 2051 2055
subst 2045 784 1 1617 2056
refl 2042
law 2058
subst 2044 431 1 2057 2059
+ 0 447
= 1734 2061
spec 62 8 315
refl 1728
law 2064
subst 2062 414 8 2063 2065
subst 2038 2042 2039 2060 2066
subst 2038 2039 8 2041 2067
refl 2035
law 2069
subst 2037 1728 8 2068 2070
+ 0 1734
= 2030 2072
refl 1729
law 2074
subst 2073 54 1 1585 2075
subst 2032 2035 2033 2071 2076
subst 2032 2033 8 2034 2077
subst 2031 1729 8 2078 2075
mp 1941 2029 2079
subst 956 1730 780 1940 2080
mp 952 1725 2081
subst 774 781 425 951 2082
mp 746 773 2083
* 303 8
= 2085 0
+ 61 432
* 303 2087
* 303 432
= 2089 432
* 303 57
= 2091 303
* 303 448
= 2093 448
+ 61 448
* 303 2095
= 2096 452
imp 2094 2097
imp 2092 2098
* 303 467
= 2100 8
+ 61 467
* 303 2102
= 2103 473
imp 2101 2104
imp 2092 2105
all 2106
= 2091 20
* 303 489
= 2109 8
+ 61 489
* 303 2111
= 2112 250
imp 2110 2113
imp 2108 2114
all 2115
all 2116
* 303 113
= 2118 8
* 303 890
= 2120 250
imp 2119 2121
imp 2108 2122
all 2123
all 2124
all 2125
* 303 128
= 2127 20
* 303 280
= 2129 250
imp 2119 2130
imp 2128 2131
all 2132
all 2133
all 2134
all 2135
spec 289 303 315
spec 2136 57 2137
spec 2126 432 2138
spec 2117 303 2139
spec 2107 432 2140
spec 2099 0 2141
spec 59 303 315
mp 2092 2142 2143
* 303 431
= 2145 431
* 303 1
= 2147 1
* 303 447
= 2149 447
* 303 553
= 2151 553
imp 2150 2152
imp 2148 2153
* 303 466
= 2155 8
* 303 561
= 2157 807
imp 2156 2158
imp 2148 2159
all 2160
= 2147 20
* 303 488
= 2163 8
* 303 572
= 2165 250
imp 2164 2166
imp 2162 2167
all 2168
all 2169
* 303 582
= 2171 250
imp 2119 2172
imp 2162 2173
all 2174
all 2175
all 2176
spec 2136 1 2137
spec 2177 431 2178
spec 2170 1 2179
spec 2161 431 2180
spec 2154 8 2181
spec 52 303 315
mp 2148 2182 2183
* 303 430
= 2185 430
* 303 446
= 2187 446
* 303 624
= 2189 624
imp 2188 2190
imp 2148 2191
* 303 465
= 2193 8
* 303 632
= 2195 807
imp 2194 2196
imp 2148 2197
all 2198
* 303 487
= 2200 8
* 303 641
= 2202 250
imp 2201 2203
imp 2162 2204
all 2205
all 2206
spec 2177 430 2178
spec 2207 1 2208
spec 2199 430 2209
spec 2192 20 2210
mp 2148 2211 2183
* 303 429
= 2213 429
* 303 445
= 2215 445
* 303 669
= 2217 669
imp 2216 2218
imp 2148 2219
* 303 464
= 2221 8
* 303 677
= 2223 807
imp 2222 2224
imp 2148 2225
all 2226
* 303 486
= 2228 8
* 303 686
= 2230 250
imp 2229 2231
imp 2162 2232
all 2233
all 2234
spec 2177 429 2178
spec 2235 1 2236
spec 2227 429 2237
spec 2220 113 2238
mp 2148 2239 2183
* 303 710
= 2241 710
imp 2148 2242
imp 2148 2243
= 2147 8
= 2241 807
imp 2245 2246
imp 2148 2247
all 2248
= 2241 250
imp 2245 2250
imp 2162 2251
all 2252
all 2253
spec 2177 1 2178
spec 2254 1 2255
spec 2249 1 2256
spec 2244 128 2257
mp 2148 2258 2183
mp 2148 2259 2183
mp 2214 2240 2260
mp 2186 2212 2261
mp 2146 2184 2262
mp 2090 2144 2263
= 0 2087
= 303 303
= 2085 304
imp 105 2267
imp 2266 2268
= 303 8
* 303 20
= 2271 65
imp 220 2272
imp 2270 2273
all 2274
all 2275
spec 273 303 315
spec 2276 0 2277
spec 2275 303 2278
spec 2269 2087 2279
refl 303
law 2281
mp 2266 2280 2282
+ 414 448
= 0 2284
= 2284 0
add0 0
law 2287
+ 0 432
+ 8 448
= 2290 11
= 448 0
+ 1 431
+ 1 447
= 2294 5
refl 2293
law 2296
subst 2295 431 1 2057 2297
= 448 2061
refl 432
law 2300
subst 2299 426 1 1574 2301
subst 2292 2293 784 2298 2302
subst 2292 784 1 1617 2303
refl 2289
law 2305
subst 2291 432 1 2304 2306
+ 0 448
= 2284 2308
spec 62 0 315
refl 2087
law 2311
subst 2309 61 0 2310 2312
subst 2286 2289 2 2307 2313
subst 2286 2 0 2288 2314
subst 2285 2087 0 2315 2312
mp 2265 2283 2316
subst 2086 2088 433 2264 2317
spec 72 0 315
spec 71 303 2319
subst 749 304 433 2318 2320
mp 745 2084 2321
subst 424 434 422 744 2322
refl 402
law 2324
subst 423 402 422 2323 2325
+ 415 985
+ 414 2327
+ 304 2328
+ 2329 983
+ 2328 982
= 2331 421
+ 303 1
= 2333 303
+ 416 997
+ 415 2335
+ 2336 995
= 2337 443
+ 304 2336
+ 2339 1002
= 2340 454
imp 2338 2341
imp 2334 2342
+ 417 1013
+ 416 2344
+ 2345 1011
= 2346 8
+ 304 2345
+ 2348 1018
= 2349 473
imp 2347 2350
imp 2334 2351
all 2352
= 2333 20
+ 439 1030
+ 417 2355
+ 2356 1028
= 2357 8
+ 304 2356
+ 2359 1035
= 2360 250
imp 2358 2361
imp 2354 2362
all 2363
all 2364
+ 1766 57
+ 485 2366
+ 458 2367
+ 439 2368
+ 2369 113
= 2370 8
+ 304 2369
+ 2372 582
= 2373 250
imp 2371 2374
imp 2354 2375
all 2376
all 2377
all 2378
+ 304 128
+ 2380 582
= 2381 250
imp 244 2382
imp 2354 2383
all 2384
all 2385
all 2386
all 2387
+ 303 240
= 2389 20
+ 2380 248
= 2391 250
imp 244 2392
imp 2390 2393
all 2394
all 2395
all 2396
all 2397
all 2398
spec 259 303 315
spec 2399 1 2400
spec 2388 2328 2401
spec 2379 982 2402
spec 2365 303 2403
spec 2353 421 2404
spec 2343 0 2405
spec 3 303 315
mp 2334 2406 2407
+ 2327 981
= 2409 420
+ 2335 994
= 2411 442
+ 61 2335
+ 2413 1067
= 2414 552
imp 2412 2415
imp 549 2416
+ 2344 1010
= 2418 8
+ 61 2344
+ 2420 1075
= 2421 563
imp 2419 2422
imp 549 2423
all 2424
+ 2355 1027
= 2426 8
+ 61 2355
+ 2428 1084
= 2429 250
imp 2427 2430
imp 568 2431
all 2432
all 2433
+ 2368 113
= 2435 8
+ 61 2368
+ 2437 582
= 2438 250
imp 2436 2439
imp 568 2440
all 2441
all 2442
all 2443
spec 598 2327 611
spec 2444 981 2445
spec 2434 57 2446
spec 2425 420 2447
spec 2417 8 2448
mp 549 2449 617
+ 985 980
= 2451 419
+ 997 993
= 2453 441
+ 61 997
+ 2455 1112
= 2456 623
imp 2454 2457
imp 549 2458
+ 1013 1009
= 2460 8
+ 61 1013
+ 2462 1120
= 2463 563
imp 2461 2464
imp 549 2465
all 2466
+ 1030 1026
= 2468 8
+ 61 1030
+ 2470 1129
= 2471 250
imp 2469 2472
imp 568 2473
all 2474
all 2475
+ 2367 113
= 2477 8
+ 61 2367
+ 2479 582
= 2480 250
imp 2478 2481
imp 568 2482
all 2483
all 2484
all 2485
spec 598 985 611
spec 2486 980 2487
spec 2476 57 2488
spec 2467 419 2489
spec 2459 20 2490
mp 549 2491 617
+ 984 979
= 2493 418
+ 996 992
= 2495 440
+ 1158 1157
= 2497 668
imp 2496 2498
imp 858 2499
+ 1012 1008
= 2501 8
+ 1166 1165
= 2503 563
imp 2502 2504
imp 858 2505
all 2506
+ 1029 1025
= 2508 8
+ 1175 1174
= 2510 250
imp 2509 2511
imp 876 2512
all 2513
all 2514
+ 2366 113
= 2516 8
+ 54 2366
+ 2518 890
= 2519 250
imp 2517 2520
imp 876 2521
all 2522
all 2523
all 2524
spec 905 984 906
spec 2525 979 2526
spec 2515 57 2527
spec 2507 418 2528
spec 2500 113 2529
mp 858 2530 912
+ 1199 1198
= 2532 709
imp 549 2533
imp 858 2534
= 2532 563
imp 715 2536
imp 858 2537
all 2538
= 2532 250
imp 715 2540
imp 876 2541
all 2542
all 2543
+ 1199 890
= 2545 250
imp 726 2546
imp 876 2547
all 2548
all 2549
all 2550
spec 905 57 906
spec 2551 1 2552
spec 2544 57 2553
spec 2539 57 2554
spec 2535 128 2555
mp 858 2556 912
mp 549 2557 617
mp 2494 2531 2558
mp 2452 2492 2559
mp 2410 2450 2560
mp 2332 2408 2561
= 407 983
= 403 2329
+ 2085 2336
= 337 2565
= 411 0
+ 2565 0
= 412 2568
imp 2567 2569
imp 2566 2570
= 362 8
+ 240 239
= 2573 0
+ 362 2573
= 2575 11
imp 2574 2576
imp 2572 2577
all 2578
= 386 8
+ 386 20
= 2581 11
imp 220 2582
imp 2580 2583
all 2584
all 2585
spec 227 403 315
spec 2586 407 2587
spec 2579 2329 2588
spec 2571 983 2589
= 337 0
+ 57 344
+ 57 336
= 2593 0
+ 304 779
+ 988 2595
+ 987 779
= 2597 2328
+ 999 789
= 2599 2336
+ 304 789
+ 1003 2601
= 2602 2339
imp 2600 2603
imp 438 2604
+ 1015 801
= 2606 8
+ 304 801
+ 1019 2608
= 2609 473
imp 2607 2610
imp 438 2611
all 2612
+ 1032 816
= 2614 8
+ 304 816
+ 1036 2616
= 2617 250
imp 2615 2618
imp 478 2619
all 2620
all 2621
+ 463 2367
+ 444 2623
+ 2624 113
= 2625 8
+ 54 2624
+ 2627 509
= 2628 250
imp 2626 2629
imp 478 2630
all 2631
all 2632
all 2633
spec 525 987 538
spec 2634 779 2635
spec 2622 303 2636
spec 2613 2328 2637
spec 2605 0 2638
mp 438 2639 544
+ 986 778
= 2641 2327
+ 998 788
= 2643 2335
+ 1068 862
= 2645 2413
imp 2644 2646
imp 858 2647
+ 1014 800
= 2649 8
+ 1076 870
= 2651 563
imp 2650 2652
imp 858 2653
all 2654
+ 1031 815
= 2656 8
+ 1085 880
= 2658 250
imp 2657 2659
imp 876 2660
all 2661
all 2662
+ 2623 113
= 2664 8
+ 54 2623
+ 2666 890
= 2667 250
imp 2665 2668
imp 876 2669
all 2670
all 2671
all 2672
spec 905 986 906
spec 2673 778 2674
spec 2663 57 2675
spec 2655 2327 2676
spec 2648 8 2677
mp 858 2678 912
+ 985 430
= 2680 985
+ 997 446
= 2682 997
+ 1113 915
= 2684 2455
imp 2683 2685
imp 858 2686
+ 1013 465
= 2688 8
+ 1121 921
= 2690 563
imp 2689 2691
imp 858 2692
all 2693
+ 1030 487
= 2695 8
+ 1130 928
= 2697 250
imp 2696 2698
imp 876 2699
all 2700
all 2701
+ 54 2367
+ 2703 890
= 2704 250
imp 2478 2705
imp 876 2706
all 2707
all 2708
all 2709
spec 905 985 906
spec 2710 430 2711
spec 2702 57 2712
spec 2694 985 2713
spec 2687 20 2714
mp 858 2715 912
+ 984 429
= 2717 984
+ 996 445
= 2719 996
+ 1158 669
= 2721 1158
imp 2720 2722
imp 785 2723
+ 1012 464
= 2725 8
+ 1166 677
= 2727 807
imp 2726 2728
imp 785 2729
all 2730
+ 1029 486
= 2732 8
+ 1175 686
= 2734 250
imp 2733 2735
imp 812 2736
all 2737
all 2738
+ 2518 582
= 2740 250
imp 2517 2741
imp 812 2742
all 2743
all 2744
all 2745
spec 846 984 847
spec 2746 429 2747
spec 2739 1 2748
spec 2731 984 2749
spec 2724 113 2750
mp 785 2751 853
+ 1199 710
= 2753 1199
imp 549 2754
imp 785 2755
= 2753 807
imp 715 2757
imp 785 2758
all 2759
= 2753 250
imp 715 2761
imp 812 2762
all 2763
all 2764
+ 1199 582
= 2766 250
imp 726 2767
imp 812 2768
all 2769
all 2770
all 2771
spec 846 57 847
spec 2772 1 2773
spec 2765 1 2774
spec 2760 57 2775
spec 2756 128 2776
mp 785 2777 853
mp 549 2778 617
mp 2718 2752 2779
mp 2681 2716 2780
mp 2642 2679 2781
mp 2598 2640 2782
= 344 2595
+ 426 999
= 57 2785
= 336 0
+ 2785 0
= 2593 2788
imp 2787 2789
imp 2786 2790
= 57 8
= 361 0
+ 57 361
= 2794 11
imp 2793 2795
imp 2792 2796
all 2797
+ 57 20
= 2799 11
imp 220 2800
imp 2792 2801
all 2802
all 2803
spec 227 57 315
spec 2804 344 2805
spec 2798 988 2806
spec 2791 2595 2807
mp 1234 2808 1722
+ 54 432
+ 2595 2810
+ 779 432
= 2812 779
+ 789 448
= 2814 789
+ 54 448
+ 2601 2816
= 2817 2601
imp 2815 2818
imp 2334 2819
+ 801 467
= 2821 8
+ 54 467
+ 2608 2823
= 2824 473
imp 2822 2825
imp 2334 2826
all 2827
+ 816 489
= 2829 8
+ 54 489
+ 2616 2831
= 2832 250
imp 2830 2833
imp 2354 2834
all 2835
all 2836
+ 439 1769
+ 2838 113
= 2839 8
+ 304 2838
+ 2841 582
= 2842 250
imp 2840 2843
imp 2354 2844
all 2845
all 2846
all 2847
spec 2388 779 2401
spec 2848 432 2849
spec 2837 303 2850
spec 2828 779 2851
spec 2820 0 2852
mp 2334 2853 2407
+ 862 553
= 2855 862
imp 1790 2856
imp 549 2857
+ 870 561
= 2859 563
imp 1798 2860
imp 549 2861
all 2862
+ 880 572
= 2864 250
imp 1807 2865
imp 568 2866
all 2867
all 2868
+ 61 1769
+ 2870 582
= 2871 250
imp 1817 2872
imp 568 2873
all 2874
all 2875
all 2876
spec 598 778 611
spec 2877 431 2878
spec 2869 57 2879
spec 2863 778 2880
spec 2858 8 2881
mp 549 2882 617
mp 1788 2883 1938
mp 2813 2854 2884
= 335 2810
= 343 2595
+ 2085 789
= 334 2888
= 335 0
+ 2888 0
= 336 2891
imp 2890 2892
imp 2889 2893
= 360 8
= 361 11
imp 2890 2896
imp 2895 2897
all 2898
= 384 8
+ 384 20
= 2901 11
imp 220 2902
imp 2900 2903
all 2904
all 2905
spec 227 343 315
spec 2906 335 2907
spec 2899 2595 2908
spec 2894 2810 2909
= 334 0
+ 780 433
+ 793 452
= 2913 2601
imp 2815 2914
imp 438 2915
+ 805 471
= 2917 473
imp 2822 2918
imp 438 2919
all 2920
+ 820 493
= 2922 250
imp 2830 2923
imp 478 2924
all 2925
all 2926
+ 54 2838
+ 2928 509
= 2929 250
imp 2840 2930
imp 478 2931
all 2932
all 2933
all 2934
spec 525 779 538
spec 2935 432 2936
spec 2927 303 2937
spec 2921 779 2938
spec 2916 0 2939
mp 438 2940 544
mp 2813 2941 2884
= 298 433
+ 426 789
= 221 2944
= 333 0
+ 2944 0
= 334 2947
imp 2946 2948
imp 2945 2949
= 359 0
= 360 11
imp 2951 2952
imp 244 2953
all 2954
= 320 8
+ 320 20
= 2957 11
imp 220 2958
imp 2956 2959
all 2960
all 2961
spec 227 21 315
spec 2962 298 2963
spec 2955 780 2964
spec 2950 433 2965
mp 952 2966 2081
+ 2087 2087
+ 432 432
= 2969 432
+ 57 57
= 2971 303
+ 448 448
= 2973 448
+ 2095 2095
= 2975 452
imp 2974 2976
imp 2972 2977
+ 467 467
= 2979 8
+ 2102 2102
= 2981 473
imp 2980 2982
imp 2972 2983
all 2984
= 2971 20
+ 489 489
= 2987 8
+ 2111 2111
= 2989 250
imp 2988 2990
imp 2986 2991
all 2992
all 2993
+ 463 1768
+ 444 2995
+ 2996 113
= 2997 8
+ 61 2996
+ 2999 890
= 3000 250
imp 2998 3001
imp 2986 3002
all 3003
all 3004
all 3005
+ 590 890
= 3007 250
imp 244 3008
imp 2986 3009
all 3010
all 3011
all 3012
all 3013
spec 609 57 610
spec 3014 432 3015
spec 3006 432 3016
spec 2994 303 3017
spec 2985 432 3018
spec 2978 0 3019
= 2971 0
s 548
= 3022 185
refl 3022
law 3024
subst 3023 548 57 617 3025
addS 57 1
law 3027
subst 3021 3022 303 3026 3028
mp 2972 3020 3029
+ 431 431
= 3031 431
+ 447 447
= 3033 447
+ 553 553
= 3035 553
imp 3034 3036
imp 785 3037
+ 466 466
= 3039 8
+ 561 561
= 3041 807
imp 3040 3042
imp 785 3043
all 3044
+ 488 488
= 3046 8
+ 572 572
= 3048 250
imp 3047 3049
imp 812 3050
all 3051
all 3052
+ 2995 113
= 3054 8
+ 54 2995
+ 3056 582
= 3057 250
imp 3055 3058
imp 812 3059
all 3060
all 3061
all 3062
spec 846 431 847
spec 3063 431 3064
spec 3053 1 3065
spec 3045 431 3066
spec 3038 8 3067
mp 785 3068 853
+ 624 624
= 3070 624
imp 1835 3071
imp 785 3072
+ 632 632
= 3074 807
imp 1841 3075
imp 785 3076
all 3077
+ 641 641
= 3079 250
imp 1848 3080
imp 812 3081
all 3082
all 3083
+ 54 1768
+ 3085 582
= 3086 250
imp 1856 3087
imp 812 3088
all 3089
all 3090
all 3091
spec 846 430 847
spec 3092 430 3093
spec 3084 1 3094
spec 3078 430 3095
spec 3073 20 3096
mp 785 3097 853
mp 1833 3098 1937
mp 3032 3069 3099
mp 2970 3030 3100
= 8 2284
+ 2284 0
= 333 3103
imp 105 3104
imp 3102 3105
= 359 11
imp 220 3107
imp 40 3108
all 3109
spec 227 0 315
spec 226 0 3111
spec 3110 2087 3112
spec 3106 2087 3113
mp 2265 3114 2316
mp 2265 3115 2316
subst 2946 2968 433 3101 3116
mp 2943 2967 3117
subst 2911 2912 2595 2942 3118
mp 2887 2910 3119
+ 428 303
+ 427 3121
+ 232 3122
+ 426 3123
+ 54 3124
* 1 3125
* 1 3124
= 3127 432
* 1 1
= 3129 1
+ 444 303
+ 428 3131
+ 427 3132
+ 232 3133
* 1 3134
= 3135 448
+ 54 3134
* 1 3137
= 3138 2816
imp 3136 3139
imp 3130 3140
+ 463 303
+ 444 3142
+ 428 3143
+ 427 3144
* 1 3145
= 3146 8
+ 54 3145
* 1 3148
= 3149 807
imp 3147 3150
imp 3130 3151
all 3152
= 3129 20
+ 485 303
+ 463 3155
+ 444 3156
+ 428 3157
* 1 3158
= 3159 8
+ 54 3158
* 1 3161
= 3162 250
imp 3160 3163
imp 3154 3164
all 3165
all 3166
= 427 8
* 1 582
= 3169 250
imp 3168 3170
imp 3154 3171
all 3172
all 3173
all 3174
= 428 20
* 1 280
= 3177 250
imp 3168 3178
imp 3176 3179
all 3180
all 3181
all 3182
all 3183
spec 289 1 315
spec 3184 1 3185
spec 3175 3124 3186
spec 3167 1 3187
spec 3153 432 3188
spec 3141 0 3189
spec 52 1 315
mp 3130 3190 3191
* 1 3123
= 3193 431
* 1 3133
= 3195 447
+ 54 3133
* 1 3197
= 3198 553
imp 3196 3199
imp 3130 3200
* 1 3144
= 3202 8
+ 54 3144
* 1 3204
= 3205 807
imp 3203 3206
imp 3130 3207
all 3208
* 1 3157
= 3210 8
+ 54 3157
* 1 3212
= 3213 250
imp 3211 3214
imp 3154 3215
all 3216
all 3217
spec 3175 3123 3186
spec 3218 1 3219
spec 3209 431 3220
spec 3201 8 3221
mp 3130 3222 3191
* 1 3122
= 3224 430
* 1 3132
= 3226 446
+ 54 3132
* 1 3228
= 3229 624
imp 3227 3230
imp 3130 3231
* 1 3143
= 3233 8
+ 54 3143
* 1 3235
= 3236 807
imp 3234 3237
imp 3130 3238
all 3239
* 1 3156
= 3241 8
+ 54 3156
* 1 3243
= 3244 250
imp 3242 3245
imp 3154 3246
all 3247
all 3248
spec 3175 3122 3186
spec 3249 1 3250
spec 3240 430 3251
spec 3232 20 3252
mp 3130 3253 3191
* 1 3121
= 3255 429
* 1 3131
= 3257 445
+ 54 3131
* 1 3259
= 3260 669
imp 3258 3261
imp 3130 3262
* 1 3142
= 3264 8
+ 54 3142
* 1 3266
= 3267 807
imp 3265 3268
imp 3130 3269
all 3270
* 1 3155
= 3272 8
+ 54 3155
* 1 3274
= 3275 250
imp 3273 3276
imp 3154 3277
all 3278
all 3279
spec 3175 3121 3186
spec 3280 1 3281
spec 3271 429 3282
spec 3263 113 3283
mp 3130 3284 3191
= 335 1
+ 54 303
* 1 3287
= 3288 710
imp 3286 3289
imp 3130 3290
= 335 8
= 3288 807
imp 3292 3293
imp 3130 3294
all 3295
= 3288 250
imp 3292 3297
imp 3154 3298
all 3299
all 3300
spec 3175 303 3186
spec 3301 1 3302
spec 3296 1 3303
spec 3291 128 3304
mp 3130 3305 3191
spec 55 303 315
mp 3286 3306 3307
mp 3256 3285 3308
mp 3225 3254 3309
mp 3194 3223 3310
mp 3128 3192 3311
= 303 3125
= 1 1
= 303 0
= 335 54
imp 3315 3316
imp 3314 3317
= 1 8
= 335 65
imp 3315 3320
imp 3319 3321
all 3322
= 232 65
imp 220 3324
imp 3319 3325
all 3326
all 3327
spec 273 1 315
spec 3328 303 3329
spec 3323 1 3330
spec 3318 3125 3331
refl 1
law 3333
mp 3314 3332 3334
= 303 3124
= 303 1670
imp 3315 3337
spec 236 303 1673
spec 3338 3124 3339
= 303 3123
= 303 233
imp 3315 3342
spec 1682 303 1683
spec 3343 3123 3344
= 303 3122
= 303 1679
imp 3315 3347
spec 1692 303 1693
spec 3348 3122 3349
= 303 3121
= 303 1689
imp 3315 3352
spec 1702 303 1703
spec 3353 3121 3354
= 303 1699
imp 3315 3356
spec 1712 303 1713
spec 3357 303 3358
mp 2266 3359 2282
mp 3351 3355 3360
mp 3346 3350 3361
mp 3341 3345 3362
mp 3336 3340 3363
mp 3313 3335 3364
subst 2890 3126 2810 3312 3365
mp 2886 3120 3366
subst 2787 2811 2595 2885 3367
mp 2784 2809 3368
subst 2594 2596 2329 2783 3369
spec 230 344 315
subst 2591 2592 2329 3370 3371
mp 2564 2590 3372
+ 1267 1263
+ 1266 1262
= 3375 982
+ 1276 1273
= 3377 995
+ 1280 1279
= 3379 1002
imp 3378 3380
imp 785 3381
+ 1290 1287
= 3383 8
+ 1294 1293
= 3385 807
imp 3384 3386
imp 785 3387
all 3388
+ 1305 1302
= 3390 8
+ 1309 1308
= 3392 250
imp 3391 3393
imp 812 3394
all 3395
all 3396
+ 480 1767
+ 463 3398
+ 444 3399
+ 3400 113
= 3401 8
+ 54 3400
+ 3403 582
= 3404 250
imp 3402 3405
imp 812 3406
all 3407
all 3408
all 3409
spec 846 1266 847
spec 3410 1262 3411
spec 3397 1 3412
spec 3389 982 3413
spec 3382 0 3414
mp 785 3415 853
+ 1265 1261
= 3417 981
+ 1275 1272
= 3419 994
+ 1340 1339
= 3421 1067
imp 3420 3422
imp 785 3423
+ 1289 1286
= 3425 8
+ 1348 1347
= 3427 807
imp 3426 3428
imp 785 3429
all 3430
+ 1304 1301
= 3432 8
+ 1357 1356
= 3434 250
imp 3433 3435
imp 812 3436
all 3437
all 3438
+ 3399 113
= 3440 8
+ 54 3399
+ 3442 582
= 3443 250
imp 3441 3444
imp 812 3445
all 3446
all 3447
all 3448
spec 846 1265 847
spec 3449 1261 3450
spec 3439 1 3451
spec 3431 981 3452
spec 3424 8 3453
mp 785 3454 853
+ 1264 1260
= 3456 980
+ 1274 1271
= 3458 993
+ 1385 1384
= 3460 1112
imp 3459 3461
imp 785 3462
+ 1288 1285
= 3464 8
+ 1393 1392
= 3466 807
imp 3465 3467
imp 785 3468
all 3469
+ 1303 1300
= 3471 8
+ 1402 1401
= 3473 250
imp 3472 3474
imp 812 3475
all 3476
all 3477
+ 3398 113
= 3479 8
+ 54 3398
+ 3481 582
= 3482 250
imp 3480 3483
imp 812 3484
all 3485
all 3486
all 3487
spec 846 1264 847
spec 3488 1260 3489
spec 3478 1 3490
spec 3470 980 3491
spec 3463 20 3492
mp 785 3493 853
+ 429 979
= 3495 979
+ 445 992
= 3497 992
+ 1430 1429
= 3499 1157
imp 3498 3500
imp 549 3501
+ 464 1008
= 3503 8
+ 1438 1437
= 3505 563
imp 3504 3506
imp 549 3507
all 3508
+ 486 1025
= 3510 8
+ 1447 1446
= 3512 250
imp 3511 3513
imp 568 3514
all 3515
all 3516
+ 61 1767
+ 3518 582
= 3519 250
imp 1895 3520
imp 568 3521
all 3522
all 3523
all 3524
spec 598 429 611
spec 3525 979 3526
spec 3517 57 3527
spec 3509 979 3528
spec 3502 113 3529
mp 549 3530 617
+ 710 1198
= 3532 1198
imp 785 3533
imp 858 3534
= 3532 563
imp 1472 3536
imp 858 3537
all 3538
= 3532 250
imp 1472 3540
imp 876 3541
all 3542
all 3543
+ 710 890
= 3545 250
imp 1215 3546
imp 876 3547
all 3548
all 3549
all 3550
spec 905 1 906
spec 3551 1 3552
spec 3544 57 3553
spec 3539 1 3554
spec 3535 128 3555
mp 858 3556 912
mp 785 3557 853
mp 3496 3531 3558
mp 3457 3494 3559
mp 3418 3455 3560
mp 3376 3416 3561
= 128 1593
+ 1593 0
= 411 3564
imp 1502 3565
imp 3563 3566
= 239 0
= 2573 11
imp 3568 3569
imp 1955 3570
all 3571
+ 239 20
= 3573 11
imp 220 3574
imp 1501 3575
all 3576
all 3577
spec 227 113 315
spec 3578 128 3579
spec 3572 1267 3580
spec 3567 1263 3581
mp 1492 3582 1665
mp 1493 3583 1591
subst 2567 3374 983 3562 3584
mp 2563 3373 3585
subst 413 2330 422 2562 3586
subst 413 422 402 2326 3587
mp 409 410 3588
intro 3589
mp 358 406 3590
+ 348 0
= 3592 335
imp 3593 95
all 3594
imp 3595 95
+ 347 0
= 3597 334
imp 3598 95
all 3599
imp 3600 95
+ 365 0
= 3602 360
imp 3603 95
all 3604
imp 3605 95
+ 366 0
= 3607 8
imp 3608 95
all 3609
imp 3610 95
+ 360 8
= 372 3612
imp 3613 95
all 3614
imp 3615 95
imp 3611 3616
imp 3606 3617
+ 762 0
= 3619 384
imp 3620 95
all 3621
imp 3622 95
+ 764 0
+ 384 8
= 3624 3625
imp 3626 95
all 3627
imp 3628 95
imp 109 3629
imp 3623 3630
all 3631
+ 500 479
+ 3633 57
+ 3634 241
+ 3635 0
= 3636 113
imp 3637 95
all 3638
imp 3639 95
+ 3635 20
+ 3641 0
= 3642 136
imp 3643 95
all 3644
imp 3645 95
imp 109 3646
imp 3640 3647
all 3648
all 3649
spec 145 400 315
spec 3650 343 3651
spec 3632 401 3652
spec 3618 335 3653
+ 221 0
= 3655 333
imp 3656 95
all 3657
imp 3658 95
+ 346 0
= 3660 221
imp 3661 95
all 3662
imp 3663 95
+ 364 0
= 3665 243
imp 3666 95
all 3667
imp 3668 95
+ 243 0
= 3670 8
imp 3671 95
all 3672
imp 3673 95
+ 243 8
= 3602 3675
imp 3676 95
all 3677
imp 3678 95
imp 3674 3679
imp 3669 3680
+ 761 0
= 3682 320
imp 3683 95
all 3684
imp 3685 95
+ 968 0
+ 320 8
= 3687 3688
imp 3689 95
all 3690
imp 3691 95
imp 109 3692
imp 3686 3693
all 3694
+ 3634 0
= 3696 113
imp 3697 95
all 3698
imp 3699 95
+ 3634 20
+ 3701 0
= 3702 136
imp 3703 95
all 3704
imp 3705 95
imp 109 3706
imp 3700 3707
all 3708
all 3709
spec 145 399 315
spec 3710 21 3711
spec 3695 21 3712
spec 3681 298 3713
= 399 21
= 3665 8
imp 3716 95
all 3717
imp 3718 95
imp 978 3719
spec 111 399 315
spec 3720 21 3721
= 0 221
refl 21
law 3724
subst 3723 21 399 315 3725
mp 3715 3722 3726
mp 3664 3714 3727
imp 956 3674
spec 111 21 315
spec 3729 298 3730
mp 299 3731 315
mp 3659 3728 3732
mp 3601 3654 3733
+ 303 0
= 3735 303
imp 3736 95
all 3737
imp 3738 95
= 28 1
imp 3740 95
all 3741
imp 3742 95
= 3735 8
imp 3744 95
all 3745
imp 3746 95
= 3607 426
imp 3748 95
all 3749
imp 3750 95
imp 3747 3751
imp 3743 3752
= 114 1
imp 3754 95
all 3755
imp 3756 95
+ 267 0
= 3758 426
imp 3759 95
all 3760
imp 3761 95
imp 109 3762
imp 3757 3763
all 3764
spec 158 0 315
spec 157 1 3766
spec 3765 303 3767
spec 3753 303 3768
mp 329 3769 315
spec 98 303 315
mp 3739 3770 3771
mp 3596 3734 3772
mp 354 3591 3773
mp 342 345 3774
intro 3775
mp 330 332 3776
mp 264 325 3777
= 241 305
imp 3779 95
all 3780
imp 3781 95
spec 3780 0 315
+ 2085 57
+ 3784 0
= 3785 241
imp 3786 95
all 3787
imp 3788 95
+ 241 0
= 3790 3784
imp 3791 95
all 3792
imp 3793 95
+ 760 0
= 3795 8
imp 3796 95
all 3797
imp 3798 95
= 11 760
imp 3800 95
all 3801
imp 3802 95
= 241 0
imp 3803 3804
imp 3799 3805
spec 206 320 315
spec 3806 305 3807
s 3784
+ 3809 0
= 3810 241
imp 3811 95
all 3812
imp 3813 95
imp 3814 95
+ 2271 57
s 3816
+ 3817 0
= 3818 8
imp 3819 95
all 3820
imp 3821 95
imp 3822 95
= 11 3816
imp 3824 95
all 3825
imp 3826 95
imp 3823 3827
spec 217 305 315
spec 3828 320 3829
* 9 303
+ 360 3831
+ 3832 241
s 3833
+ 3834 0
= 3835 3833
imp 3836 95
all 3837
imp 3838 95
* 185 303
+ 334 3840
+ 3841 320
spec 173 3842 315
+ 367 3809
+ 3844 0
= 3845 3833
imp 3846 95
all 3847
imp 3848 95
= 3835 3844
imp 3850 95
all 3851
imp 3852 95
* 160 303
+ 384 3854
+ 3855 760
s 3856
+ 3857 0
* 113 303
+ 762 3859
+ 3860 3817
= 3858 3861
imp 3862 95
all 3863
imp 3864 95
+ 3861 0
= 3866 8
imp 3867 95
all 3868
imp 3869 95
= 3858 8
imp 3871 95
all 3872
imp 3873 95
imp 3870 3874
imp 3865 3875
+ 128 128
+ 241 3877
* 291 303
+ 3878 3879
+ 3880 3633
s 3881
+ 3882 0
= 3883 20
imp 3884 95
all 3885
imp 3886 95
= 3883 8
imp 3888 95
all 3889
imp 3890 95
imp 109 3891
imp 3887 3892
all 3893
s 305
+ 349 3895
s 3842
spec 126 3897 315
spec 3894 3896 3898
spec 3876 3842 3899
+ 3897 1
= 3901 3896
spec 3851 1 315
+ 3834 1
= 3904 0
s 303
+ 439 3906
+ 417 3907
+ 416 3908
+ 415 3909
+ 2085 3910
+ 304 3911
= 0 3844
= 3844 0
+ 2085 443
+ 54 3915
+ 426 3134
+ 304 3917
+ 3916 3918
+ 3915 3917
= 3920 3911
+ 2271 462
+ 232 3145
+ 3922 3923
+ 458 3906
+ 439 3925
+ 417 3926
+ 416 3927
+ 2271 3928
= 3924 3929
+ 54 3922
+ 304 3923
+ 3931 3932
+ 304 3929
= 3933 3934
imp 3930 3935
imp 438 3936
+ 2118 484
+ 427 3158
+ 3938 3939
= 3940 8
+ 54 3938
+ 304 3939
+ 3942 3943
= 3944 473
imp 3941 3945
imp 438 3946
all 3947
+ 2127 505
+ 1766 303
+ 485 3950
+ 463 3951
+ 444 3952
+ 428 3953
+ 3949 3954
= 3955 8
+ 54 3949
+ 304 3954
+ 3957 3958
= 3959 250
imp 3956 3960
imp 478 3961
all 3962
all 3963
* 303 240
v n9
* 57 3966
+ 3967 57
+ 501 3968
+ 480 3969
+ 458 3970
+ 3965 3971
+ 3972 113
= 3973 8
+ 54 3972
+ 3975 509
= 3976 250
imp 3974 3977
imp 478 3978
all 3979
all 3980
all 3981
spec 525 3915 538
spec 3982 3917 3983
spec 3964 303 3984
spec 3948 3911 3985
spec 3937 0 3986
mp 438 3987 544
+ 443 3134
= 3989 3910
+ 462 3145
= 3991 3928
+ 304 462
+ 3993 3148
+ 304 3928
= 3994 3995
imp 3992 3996
imp 2334 3997
+ 484 3158
= 3999 8
+ 304 484
+ 4001 3161
= 4002 473
imp 4000 4003
imp 2334 4004
all 4005
+ 505 3953
= 4007 8
+ 304 505
+ 54 3953
+ 4009 4010
= 4011 250
imp 4008 4012
imp 2354 4013
all 4014
all 4015
+ 3971 113
= 4017 8
+ 304 3971
+ 4019 582
= 4020 250
imp 4018 4021
imp 2354 4022
all 4023
all 4024
all 4025
spec 2388 443 2401
spec 4026 3134 4027
spec 4016 303 4028
spec 4006 3910 4029
spec 3998 8 4030
mp 2334 4031 2407
+ 442 3133
= 4033 3909
+ 461 3144
= 4035 3927
+ 560 3204
+ 61 3927
= 4037 4038
imp 4036 4039
imp 549 4040
+ 483 3157
= 4042 8
+ 571 3212
= 4044 563
imp 4043 4045
imp 549 4046
all 4047
+ 504 3952
= 4049 8
+ 54 3952
+ 581 4051
= 4052 250
imp 4050 4053
imp 568 4054
all 4055
all 4056
+ 3970 113
= 4058 8
+ 61 3970
+ 4060 582
= 4061 250
imp 4059 4062
imp 568 4063
all 4064
all 4065
all 4066
spec 598 442 611
spec 4067 3133 4068
spec 4057 57 4069
spec 4048 3909 4070
spec 4041 20 4071
mp 549 4072 617
+ 441 3132
= 4074 3908
+ 460 3143
= 4076 3926
+ 631 3235
+ 61 3926
= 4078 4079
imp 4077 4080
imp 549 4081
+ 482 3156
= 4083 8
+ 640 3243
= 4085 563
imp 4084 4086
imp 549 4087
all 4088
+ 503 3951
= 4090 8
+ 54 3951
+ 650 4092
= 4093 250
imp 4091 4094
imp 568 4095
all 4096
all 4097
+ 3969 113
= 4099 8
+ 61 3969
+ 4101 582
= 4102 250
imp 4100 4103
imp 568 4104
all 4105
all 4106
all 4107
spec 598 441 611
spec 4108 3132 4109
spec 4098 57 4110
spec 4089 3908 4111
spec 4082 113 4112
mp 549 4113 617
+ 440 3131
= 4115 3907
+ 459 3142
= 4117 3925
+ 676 3266
+ 61 3925
= 4119 4120
imp 4118 4121
imp 549 4122
+ 481 3155
= 4124 8
+ 685 3274
= 4126 563
imp 4125 4127
imp 549 4128
all 4129
+ 502 3950
= 4131 8
+ 54 3950
+ 695 4133
= 4134 250
imp 4132 4135
imp 568 4136
all 4137
all 4138
+ 3968 113
= 4140 8
+ 61 3968
+ 4142 582
= 4143 250
imp 4141 4144
imp 568 4145
all 4146
all 4147
all 4148
spec 598 440 611
spec 4149 3131 4150
spec 4139 57 4151
spec 4130 3907 4152
spec 4123 128 4153
mp 549 4154 617
+ 57 303
= 4156 3906
+ 709 3287
+ 61 3906
= 4158 4159
imp 4157 4160
imp 549 4161
= 4156 8
= 4158 563
imp 4163 4164
imp 549 4165
all 4166
= 4158 250
imp 4163 4168
imp 568 4169
all 4170
all 4171
spec 733 303 734
spec 4172 57 4173
spec 4167 3906 4174
spec 4162 240 4175
mp 549 4176 617
= 4156 0
+ 303 57
= 4179 0
s 2333
= 4181 185
refl 4181
law 4183
subst 4182 2333 303 2407 4184
addS 303 1
law 4186
subst 4180 4181 3906 4185 4187
+ 0 57
= 229 4189
spec 18 57 315
spec 4190 303 4191
subst 4178 4179 3906 4188 4192
mp 4157 4177 4193
mp 4116 4155 4194
mp 4075 4114 4195
mp 4034 4073 4196
mp 3990 4032 4197
mp 3921 3988 4198
= 3895 3918
= 349 3916
+ 426 3922
= 367 4202
= 3809 0
+ 4202 0
= 3844 4205
imp 4204 4206
imp 4203 4207
= 3860 8
= 3817 0
= 3861 11
imp 4210 4211
imp 4209 4212
all 4213
* 128 303
+ 3635 4215
= 4216 8
+ 4216 20
= 4218 11
imp 220 4219
imp 4217 4220
all 4221
all 4222
spec 227 349 315
spec 4223 3895 4224
spec 4214 3916 4225
spec 4208 3918 4226
= 367 0
+ 54 747
+ 2085 448
+ 54 4230
+ 4229 4231
+ 747 4230
= 4233 3915
+ 232 462
+ 2271 467
+ 4235 4236
= 4237 3922
+ 54 4235
+ 54 4236
+ 4239 4240
= 4241 3931
imp 4238 4242
imp 785 4243
+ 427 484
+ 2118 489
+ 4245 4246
= 4247 8
+ 54 4245
+ 54 4246
+ 4249 4250
= 4251 807
imp 4248 4252
imp 785 4253
all 4254
+ 428 505
+ 2127 2996
+ 4256 4257
= 4258 8
+ 54 4256
+ 54 4257
+ 4260 4261
= 4262 250
imp 4259 4263
imp 812 4264
all 4265
all 4266
+ 444 3971
+ 4268 113
= 4269 8
+ 54 4268
+ 4271 582
= 4272 250
imp 4270 4273
imp 812 4274
all 4275
all 4276
all 4277
spec 846 747 847
spec 4278 4230 4279
spec 4267 1 4280
spec 4255 3915 4281
spec 4244 0 4282
mp 785 4283 853
= 468 462
= 472 3993
imp 4285 4286
imp 438 4287
= 494 473
imp 491 4289
imp 438 4290
all 4291
+ 505 2996
= 4293 8
+ 304 2996
+ 508 4295
= 4296 250
imp 4294 4297
imp 478 4298
all 4299
all 4300
+ 54 3971
+ 4302 509
= 4303 250
imp 4018 4304
imp 478 4305
all 4306
all 4307
all 4308
spec 525 443 538
spec 4309 448 4310
spec 4301 303 4311
spec 4292 443 4312
spec 4288 8 4313
mp 438 4314 544
= 558 461
= 562 560
imp 4316 4317
imp 549 4318
= 573 563
imp 570 4320
imp 549 4321
all 4322
+ 504 2995
= 4324 8
+ 581 3056
= 4326 250
imp 4325 4327
imp 568 4328
all 4329
all 4330
spec 4067 447 4068
spec 4331 57 4332
spec 4323 442 4333
spec 4319 20 4334
mp 549 4335 617
= 629 460
= 633 631
imp 4337 4338
imp 549 4339
= 642 563
imp 639 4341
imp 549 4342
all 4343
+ 503 1768
= 4345 8
+ 650 3085
= 4347 250
imp 4346 4348
imp 568 4349
all 4350
all 4351
spec 4108 446 4109
spec 4352 57 4353
spec 4344 441 4354
spec 4340 113 4355
mp 549 4356 617
= 674 459
= 678 676
imp 4358 4359
imp 549 4360
= 687 563
imp 684 4362
imp 549 4363
all 4364
+ 502 1767
= 4366 8
+ 695 1896
= 4368 250
imp 4367 4369
imp 568 4370
all 4371
all 4372
spec 4149 445 4150
spec 4373 57 4374
spec 4365 440 4375
spec 4361 128 4376
mp 549 4377 617
spec 714 240 737
mp 549 4379 617
mp 549 4380 617
mp 667 4378 4381
mp 622 4357 4382
mp 551 4336 4383
mp 450 4315 4384
mp 4234 4284 4385
= 348 4231
= 347 4229
+ 426 4235
= 365 4389
+ 4389 0
= 367 4391
imp 755 4392
imp 4390 4393
= 3859 0
= 3860 11
imp 4395 4396
imp 763 4397
all 4398
= 3635 8
= 3641 11
imp 220 4401
imp 4400 4402
all 4403
all 4404
spec 227 347 315
spec 4405 348 4406
spec 4399 4229 4407
spec 4394 4231 4408
= 365 0
+ 54 954
+ 54 2944
+ 4411 4412
+ 954 2944
= 4414 747
+ 232 799
+ 232 801
+ 4416 4417
= 4418 4235
+ 54 4416
+ 54 4417
+ 4420 4421
= 4422 4239
imp 4419 4423
imp 785 4424
+ 427 814
+ 427 816
+ 4426 4427
= 4428 8
+ 54 4426
+ 54 4427
+ 4430 4431
= 4432 807
imp 4429 4433
imp 785 4434
all 4435
+ 428 828
+ 428 2838
+ 4437 4438
= 4439 8
+ 54 4437
+ 54 4438
+ 4441 4442
= 4443 250
imp 4440 4444
imp 812 4445
all 4446
all 4447
+ 485 3969
+ 463 4449
+ 444 4450
+ 4451 113
= 4452 8
+ 54 4451
+ 4454 582
= 4455 250
imp 4453 4456
imp 812 4457
all 4458
all 4459
all 4460
spec 846 954 847
spec 4461 2944 4462
spec 4448 1 4463
spec 4436 747 4464
spec 4425 0 4465
mp 785 4466 853
= 802 462
= 806 470
imp 4468 4469
imp 785 4470
= 821 807
imp 818 4472
imp 785 4473
all 4474
+ 828 2838
= 4476 8
+ 831 2928
= 4478 250
imp 4477 4479
imp 812 4480
all 4481
all 4482
+ 4450 113
= 4484 8
+ 54 4450
+ 4486 582
= 4487 250
imp 4485 4488
imp 812 4489
all 4490
all 4491
all 4492
spec 846 787 847
spec 4493 789 4494
spec 4483 1 4495
spec 4475 443 4496
spec 4471 8 4497
mp 785 4498 853
= 867 461
= 871 560
imp 4500 4501
imp 858 4502
= 881 563
imp 878 4504
imp 858 4505
all 4506
+ 827 1769
= 4508 8
+ 889 2870
= 4510 250
imp 4509 4511
imp 876 4512
all 4513
all 4514
+ 4449 113
= 4516 8
+ 54 4449
+ 4518 890
= 4519 250
imp 4517 4520
imp 876 4521
all 4522
all 4523
all 4524
spec 905 786 906
spec 4525 788 4526
spec 4515 57 4527
spec 4507 442 4528
spec 4503 20 4529
mp 858 4530 912
= 922 631
imp 4337 4532
imp 858 4533
= 929 563
imp 639 4535
imp 858 4536
all 4537
+ 935 1857
= 4539 250
imp 4346 4540
imp 876 4541
all 4542
all 4543
+ 54 3969
+ 4545 890
= 4546 250
imp 4100 4547
imp 876 4548
all 4549
all 4550
all 4551
spec 905 441 906
spec 4552 446 4553
spec 4544 57 4554
spec 4538 441 4555
spec 4534 113 4556
mp 858 4557 912
mp 622 4558 4382
mp 860 4531 4559
mp 791 4499 4560
mp 4415 4467 4561
= 221 4412
= 346 4411
+ 426 4416
= 364 4565
+ 4565 0
= 365 4567
imp 962 4568
imp 4566 4569
= 762 11
imp 1259 4571
imp 967 4572
all 4573
= 3634 8
= 3701 11
imp 220 4576
imp 4575 4577
all 4578
all 4579
spec 227 346 315
spec 4580 221 4581
spec 4574 4411 4582
spec 4570 4412 4583
= 364 0
+ 54 1236
+ 54 2785
+ 4586 4587
+ 1236 2785
= 4589 954
+ 232 1011
+ 232 1015
+ 4591 4592
= 4593 4416
+ 54 4591
+ 54 4592
+ 4595 4596
= 4597 4420
imp 4594 4598
imp 785 4599
+ 427 1028
+ 427 1032
+ 4601 4602
= 4603 8
+ 54 4601
+ 54 4602
+ 4605 4606
= 4607 807
imp 4604 4608
imp 785 4609
all 4610
+ 428 1046
+ 428 2624
+ 4612 4613
= 4614 8
+ 54 4612
+ 54 4613
+ 4616 4617
= 4618 250
imp 4615 4619
imp 812 4620
all 4621
all 4622
+ 3967 1
+ 501 4624
+ 485 4625
+ 463 4626
+ 444 4627
+ 4628 113
= 4629 8
+ 54 4628
+ 4631 582
= 4632 250
imp 4630 4633
imp 812 4634
all 4635
all 4636
all 4637
spec 846 1236 847
spec 4638 2785 4639
spec 4623 1 4640
spec 4611 954 4641
spec 4600 0 4642
mp 785 4643 853
= 1016 799
= 1020 804
imp 4645 4646
imp 785 4647
= 1037 807
imp 1034 4649
imp 785 4650
all 4651
+ 1046 2624
= 4653 8
+ 1049 2627
= 4655 250
imp 4654 4656
imp 812 4657
all 4658
all 4659
+ 4627 113
= 4661 8
+ 54 4627
+ 4663 582
= 4664 250
imp 4662 4665
imp 812 4666
all 4667
all 4668
all 4669
spec 846 995 847
spec 4670 999 4671
spec 4660 1 4672
spec 4652 787 4673
spec 4648 8 4674
mp 785 4675 853
= 1073 798
= 1077 869
imp 4677 4678
imp 785 4679
= 1086 807
imp 1083 4681
imp 785 4682
all 4683
+ 1045 2623
= 4685 8
+ 1094 2666
= 4687 250
imp 4686 4688
imp 812 4689
all 4690
all 4691
+ 4626 113
= 4693 8
+ 54 4626
+ 4695 582
= 4696 250
imp 4694 4697
imp 812 4698
all 4699
all 4700
all 4701
spec 846 994 847
spec 4702 998 4703
spec 4692 1 4704
spec 4684 786 4705
spec 4680 20 4706
mp 785 4707 853
= 1118 460
= 1122 920
imp 4709 4710
imp 785 4711
= 1131 807
imp 1128 4713
imp 785 4714
all 4715
+ 1044 2367
= 4717 8
+ 1139 2703
= 4719 250
imp 4718 4720
imp 812 4721
all 4722
all 4723
+ 4625 113
= 4725 8
+ 54 4625
+ 4727 582
= 4728 250
imp 4726 4729
imp 812 4730
all 4731
all 4732
all 4733
spec 846 993 847
spec 4734 997 4735
spec 4724 1 4736
spec 4716 441 4737
spec 4712 113 4738
mp 785 4739 853
= 1163 459
= 1167 676
imp 4741 4742
imp 549 4743
= 1176 563
imp 1173 4745
imp 549 4746
all 4747
+ 1043 2366
= 4749 8
+ 1184 2518
= 4751 250
imp 4750 4752
imp 568 4753
all 4754
all 4755
+ 4624 113
= 4757 8
+ 61 4624
+ 4759 582
= 4760 250
imp 4758 4761
imp 568 4762
all 4763
all 4764
all 4765
spec 598 992 611
spec 4766 996 4767
spec 4756 57 4768
spec 4748 440 4769
spec 4744 128 4770
mp 549 4771 617
spec 1203 240 1226
mp 549 4773 617
mp 858 4774 912
mp 1156 4772 4775
mp 1111 4740 4776
mp 1066 4708 4777
mp 1001 4676 4778
mp 4590 4644 4779
= 57 4587
= 320 4586
+ 426 4591
= 241 4783
+ 4783 0
= 364 4785
imp 1238 4786
imp 4784 4787
= 761 11
imp 1238 4789
imp 1248 4790
all 4791
= 3633 8
+ 3633 20
= 4794 11
imp 220 4795
imp 4793 4796
all 4797
all 4798
spec 227 320 315
spec 4799 57 4800
spec 4792 4586 4801
spec 4788 4587 4802
+ 54 1494
+ 54 1593
+ 4804 4805
+ 1494 1593
= 4807 1236
+ 232 1287
+ 232 1290
+ 4809 4810
= 4811 4591
+ 54 4809
+ 54 4810
+ 4813 4814
= 4815 4595
imp 4812 4816
imp 785 4817
+ 427 1302
+ 427 1305
+ 4819 4820
= 4821 8
+ 54 4819
+ 54 4820
+ 4823 4824
= 4825 807
imp 4822 4826
imp 785 4827
all 4828
+ 428 1318
+ 428 3400
+ 4830 4831
= 4832 8
+ 54 4830
+ 54 4831
+ 4834 4835
= 4836 250
imp 4833 4837
imp 812 4838
all 4839
all 4840
+ 1766 4624
+ 485 4842
+ 463 4843
+ 444 4844
+ 4845 113
= 4846 8
+ 54 4845
+ 4848 582
= 4849 250
imp 4847 4850
imp 812 4851
all 4852
all 4853
all 4854
spec 846 1494 847
spec 4855 1593 4856
spec 4841 1 4857
spec 4829 1236 4858
spec 4818 0 4859
mp 785 4860 853
= 1291 1011
= 1295 1018
imp 4862 4863
imp 785 4864
= 1310 807
imp 1307 4866
imp 785 4867
all 4868
+ 1318 3400
= 4870 8
+ 1321 3403
= 4872 250
imp 4871 4873
imp 812 4874
all 4875
all 4876
+ 4844 113
= 4878 8
+ 54 4844
+ 4880 582
= 4881 250
imp 4879 4882
imp 812 4883
all 4884
all 4885
all 4886
spec 846 1273 847
spec 4887 1276 4888
spec 4877 1 4889
spec 4869 995 4890
spec 4865 8 4891
mp 785 4892 853
= 1345 1010
= 1349 1075
imp 4894 4895
imp 785 4896
= 1358 807
imp 1355 4898
imp 785 4899
all 4900
+ 1317 3399
= 4902 8
+ 1366 3442
= 4904 250
imp 4903 4905
imp 812 4906
all 4907
all 4908
+ 4843 113
= 4910 8
+ 54 4843
+ 4912 582
= 4913 250
imp 4911 4914
imp 812 4915
all 4916
all 4917
all 4918
spec 846 1272 847
spec 4919 1275 4920
spec 4909 1 4921
spec 4901 994 4922
spec 4897 20 4923
mp 785 4924 853
= 1390 1009
= 1394 1120
imp 4926 4927
imp 785 4928
= 1403 807
imp 1400 4930
imp 785 4931
all 4932
+ 1316 3398
= 4934 8
+ 1411 3481
= 4936 250
imp 4935 4937
imp 812 4938
all 4939
all 4940
+ 4842 113
= 4942 8
+ 54 4842
+ 4944 582
= 4945 250
imp 4943 4946
imp 812 4947
all 4948
all 4949
all 4950
spec 846 1271 847
spec 4951 1274 4952
spec 4941 1 4953
spec 4933 993 4954
spec 4929 113 4955
mp 785 4956 853
= 1435 1008
= 1439 1165
imp 4958 4959
imp 858 4960
= 1448 563
imp 1445 4962
imp 858 4963
all 4964
+ 1043 1767
= 4966 8
+ 1454 3518
= 4968 250
imp 4967 4969
imp 876 4970
all 4971
all 4972
+ 54 4624
+ 4974 890
= 4975 250
imp 4758 4976
imp 876 4977
all 4978
all 4979
all 4980
spec 905 992 906
spec 4981 445 4982
spec 4973 57 4983
spec 4965 992 4984
spec 4961 128 4985
mp 858 4986 912
spec 1471 240 1484
mp 549 4988 617
mp 785 4989 853
mp 1428 4987 4990
mp 1383 4957 4991
mp 1338 4925 4992
mp 1278 4893 4993
mp 4808 4861 4994
= 128 4805
= 240 4804
+ 426 4809
= 239 4998
+ 4998 0
= 241 5000
imp 1502 5001
imp 4999 5002
= 760 11
imp 3568 5004
imp 1507 5005
all 5006
= 500 8
+ 500 20
= 5009 11
imp 220 5010
imp 5008 5011
all 5012
all 5013
spec 227 240 315
spec 5014 128 5015
spec 5007 4804 5016
spec 5003 4805 5017
= 0 4998
= 4998 0
spec 6 240 315
+ 1 1494
+ 1 4809
= 5023 5
= 4809 0
+ 1 1287
= 5026 5
= 1287 0
+ 1 1286
= 5029 5
= 1286 0
+ 1 1285
= 5032 5
= 1285 0
+ 1 1008
= 5035 5
= 1008 0
+ 240 1
add0 240
law 5039
= 1008 2
spec 62 240 315
refl 992
law 5043
subst 5041 439 240 5042 5044
subst 5037 5038 240 5040 5045
refl 1535
law 5047
subst 5036 992 240 5046 5048
+ 0 1008
= 1285 5050
refl 1271
law 5052
subst 5051 428 1 1619 5053
subst 5034 1535 526 5049 5054
subst 5034 526 240 5021 5055
refl 1531
law 5057
subst 5033 1271 240 5056 5058
+ 0 1285
= 1286 5060
refl 1272
law 5062
subst 5061 427 1 1552 5063
subst 5031 1531 526 5059 5064
subst 5031 526 240 5021 5065
refl 1527
law 5067
subst 5030 1272 240 5066 5068
+ 0 1286
= 1287 5070
refl 1273
law 5072
subst 5071 232 1 1563 5073
subst 5028 1527 526 5069 5074
subst 5028 526 240 5021 5075
refl 1523
law 5077
subst 5027 1273 240 5076 5078
+ 0 1287
= 4809 5080
refl 1494
law 5082
subst 5081 426 1 1574 5083
subst 5025 1523 526 5079 5084
subst 5025 526 240 5021 5085
refl 5022
law 5087
subst 5024 1494 240 5086 5088
+ 0 4809
= 4998 5090
refl 4804
law 5092
subst 5091 54 1 1585 5093
subst 5020 5022 526 5089 5094
subst 5020 526 240 5021 5095
subst 5019 4804 240 5096 5093
mp 4997 5018 5097
+ 426 4810
= 0 5099
= 5099 0
+ 1 1593
+ 1 4810
= 5103 5
= 4810 0
+ 1 1290
= 5106 5
= 1290 0
+ 1 1289
= 5109 5
= 1289 0
+ 1 1288
= 5112 5
= 1288 0
+ 240 464
+ 240 0
= 5115 5116
= 464 0
= 464 2
spec 55 240 315
refl 445
law 5121
subst 5119 444 1 5120 5122
subst 5118 784 1 1617 5123
refl 1613
law 5125
subst 5117 445 1 5124 5126
+ 0 464
= 1288 5128
refl 1274
law 5130
subst 5129 417 128 1542 5131
subst 5114 1613 1538 5127 5132
subst 5114 1538 128 1540 5133
refl 1606
law 5135
subst 5113 1274 128 5134 5136
+ 0 1288
= 1289 5138
refl 1275
law 5140
subst 5139 427 1 1552 5141
subst 5111 1606 1520 5137 5142
subst 5111 1520 128 1521 5143
refl 1602
law 5145
subst 5110 1275 128 5144 5146
+ 0 1289
= 1290 5148
refl 1276
law 5150
subst 5149 232 1 1563 5151
subst 5108 1602 1520 5147 5152
subst 5108 1520 128 1521 5153
refl 1598
law 5155
subst 5107 1276 128 5154 5156
+ 0 1290
= 4810 5158
refl 1593
law 5160
subst 5159 426 1 1574 5161
subst 5105 1598 1520 5157 5162
subst 5105 1520 128 1521 5163
refl 5102
law 5165
subst 5104 1593 128 5164 5166
+ 0 4810
= 5099 5168
refl 4805
law 5170
subst 5169 54 1 1585 5171
subst 5101 5102 1520 5167 5172
subst 5101 1520 128 1521 5173
subst 5100 4805 128 5174 5171
mp 4996 5098 5175
subst 3804 4806 4586 4995 5176
mp 4782 4803 5177
spec 1672 2785 1674
= 57 999
spec 1678 999 1684
= 57 998
spec 1688 998 1694
= 57 997
spec 1698 997 1704
= 57 996
spec 1708 996 1714
= 57 1709
imp 1238 5188
+ 485 0
= 8 5190
imp 105 5191
all 5192
spec 237 240 315
spec 5193 57 5194
spec 5189 57 5195
mp 1706 5196 1717
mp 5186 5187 5197
mp 5184 5185 5198
mp 5182 5183 5199
mp 5180 5181 5200
mp 2786 5179 5201
mp 4781 5178 5202
subst 4585 4588 4411 4780 5203
mp 4564 4584 5204
+ 54 1943
+ 54 2030
+ 5206 5207
+ 1943 2030
= 5209 2944
+ 232 1743
+ 232 1744
+ 5211 5212
= 5213 4417
+ 54 5211
+ 54 5212
+ 5215 5216
= 5217 4421
imp 5214 5218
imp 785 5219
+ 427 1754
+ 427 1755
+ 5221 5222
= 5223 8
+ 54 5221
+ 54 5222
+ 5225 5226
= 5227 807
imp 5224 5228
imp 785 5229
all 5230
+ 428 1770
+ 439 2995
+ 428 5233
+ 5232 5234
= 5235 8
+ 54 5232
+ 54 5234
+ 5237 5238
= 5239 250
imp 5236 5240
imp 812 5241
all 5242
all 5243
* 1 3966
+ 5245 1
+ 1766 5246
+ 480 5247
+ 463 5248
+ 444 5249
+ 5250 113
= 5251 8
+ 54 5250
+ 5253 582
= 5254 250
imp 5252 5255
imp 812 5256
all 5257
all 5258
all 5259
spec 846 1943 847
spec 5260 2030 5261
spec 5244 1 5262
spec 5231 2944 5263
spec 5220 0 5264
mp 785 5265 853
= 1745 801
= 1749 805
imp 5267 5268
imp 785 5269
= 1760 807
imp 1757 5271
imp 785 5272
all 5273
+ 1770 5233
= 5275 8
+ 54 5233
+ 1773 5277
= 5278 250
imp 5276 5279
imp 812 5280
all 5281
all 5282
+ 5249 113
= 5284 8
+ 54 5249
+ 5286 582
= 5287 250
imp 5285 5288
imp 812 5289
all 5290
all 5291
all 5292
spec 846 1733 847
spec 5293 1734 5294
spec 5283 1 5295
spec 5274 789 5296
spec 5270 8 5297
mp 785 5298 853
= 1797 800
= 1801 870
imp 5300 5301
imp 858 5302
= 1810 563
imp 1807 5304
imp 858 5305
all 5306
+ 1769 2995
= 5308 8
+ 61 2995
+ 1818 5310
= 5311 250
imp 5309 5312
imp 876 5313
all 5314
all 5315
+ 5248 113
= 5317 8
+ 54 5248
+ 5319 890
= 5320 250
imp 5318 5321
imp 876 5322
all 5323
all 5324
all 5325
spec 905 788 906
spec 5326 447 5327
spec 5316 57 5328
spec 5307 788 5329
spec 5303 20 5330
mp 858 5331 912
= 1840 465
= 1842 921
imp 5333 5334
imp 549 5335
= 1849 563
imp 1848 5337
imp 549 5338
all 5339
+ 1768 1768
= 5341 8
+ 1857 3085
= 5343 250
imp 5342 5344
imp 568 5345
all 5346
all 5347
+ 5247 113
= 5349 8
+ 61 5247
+ 5351 582
= 5352 250
imp 5350 5353
imp 568 5354
all 5355
all 5356
all 5357
spec 598 446 611
spec 5358 446 5359
spec 5348 57 5360
spec 5340 446 5361
spec 5336 113 5362
mp 549 5363 617
= 1879 464
= 1881 677
imp 5365 5366
imp 785 5367
= 1888 807
imp 1887 5369
imp 785 5370
all 5371
+ 1767 1767
= 5373 8
+ 1896 1896
= 5375 250
imp 5374 5376
imp 812 5377
all 5378
all 5379
+ 5246 113
= 5381 8
+ 54 5246
+ 5383 582
= 5384 250
imp 5382 5385
imp 812 5386
all 5387
all 5388
all 5389
spec 846 445 847
spec 5390 445 5391
spec 5380 1 5392
spec 5372 445 5393
spec 5368 128 5394
mp 785 5395 853
spec 1913 240 1933
mp 785 5397 853
mp 785 5398 853
mp 1874 5396 5399
mp 1835 5364 5400
mp 1790 5332 5401
mp 1736 5299 5402
mp 5210 5266 5403
= 20 5207
= 113 5206
+ 426 5211
= 128 5407
+ 5407 0
= 243 5409
imp 1950 5410
imp 5408 5411
= 320 11
imp 1496 5413
imp 1955 5414
all 5415
spec 3578 20 3579
spec 5416 5206 5417
spec 5412 5207 5418
= 0 5407
= 5407 0
+ 1 1943
+ 1 5211
= 5423 5
= 5211 0
+ 1 1743
= 5426 5
= 1743 0
+ 1 800
= 5429 5
= 800 0
+ 128 465
= 5432 129
= 465 0
+ 1 464
= 5435 5
refl 1986
law 5437
subst 5436 445 1 5124 5438
= 465 5128
refl 446
law 5441
subst 5440 428 1 1619 5442
subst 5434 1986 784 5439 5443
subst 5434 784 1 1617 5444
refl 1982
law 5446
subst 5433 446 1 5445 5447
+ 0 465
= 800 5449
refl 788
law 5451
subst 5450 416 113 1629 5452
subst 5431 1982 1609 5448 5453
subst 5431 1609 113 1611 5454
refl 1975
law 5456
subst 5430 788 113 5455 5457
+ 0 800
= 1743 5459
refl 1733
law 5461
subst 5460 232 1 1563 5462
subst 5428 1975 1214 5458 5463
subst 5428 1214 113 1596 5464
refl 1971
law 5466
subst 5427 1733 113 5465 5467
+ 0 1743
= 5211 5469
refl 1943
law 5471
subst 5470 426 1 1574 5472
subst 5425 1971 1214 5468 5473
subst 5425 1214 113 1596 5474
refl 5422
law 5476
subst 5424 1943 113 5475 5477
+ 0 5211
= 5407 5479
refl 5206
law 5481
subst 5480 54 1 1585 5482
subst 5421 5422 1214 5478 5483
subst 5421 1214 113 1596 5484
subst 5420 5206 113 5485 5482
mp 5406 5419 5486
+ 426 5212
= 0 5488
= 5488 0
+ 1 2030
+ 1 5212
= 5492 5
= 5212 0
+ 1 1744
= 5495 5
= 1744 0
+ 113 466
= 5498 114
= 466 0
+ 1 465
= 5501 5
refl 2047
law 5503
subst 5502 446 1 5445 5504
= 466 5449
refl 447
law 5507
subst 5506 427 1 1552 5508
subst 5500 2047 784 5505 5509
subst 5500 784 1 1617 5510
refl 2043
law 5512
subst 5499 447 1 5511 5513
+ 0 466
= 1744 5515
refl 1734
law 5517
subst 5516 415 20 2002 5518
subst 5497 2043 1978 5514 5519
subst 5497 1978 20 1980 5520
refl 2036
law 5522
subst 5496 1734 20 5521 5523
+ 0 1744
= 5212 5525
refl 2030
law 5527
subst 5526 426 1 1574 5528
subst 5494 2036 1968 5524 5529
subst 5494 1968 20 1969 5530
refl 5491
law 5532
subst 5493 2030 20 5531 5533
+ 0 5212
= 5488 5535
refl 5207
law 5537
subst 5536 54 1 1585 5538
subst 5490 5491 1968 5534 5539
subst 5490 1968 20 1969 5540
subst 5489 5207 20 5541 5538
mp 5405 5487 5542
subst 962 5208 4412 5404 5543
mp 4563 5205 5544
subst 4410 4413 4229 4562 5545
mp 4388 4409 5546
= 2271 0
+ 54 2284
* 303 5549
* 303 2284
= 5551 4230
+ 415 467
* 303 5553
= 5554 4236
+ 54 5553
* 303 5556
= 5557 4240
imp 5555 5558
imp 2148 5559
+ 416 489
* 303 5561
= 5562 8
+ 54 5561
* 303 5564
= 5565 807
imp 5563 5566
imp 2148 5567
all 5568
+ 417 2996
* 303 5570
= 5571 8
+ 54 5570
* 303 5573
= 5574 250
imp 5572 5575
imp 2162 5576
all 5577
all 5578
spec 2177 2284 2178
spec 5579 1 5580
spec 5569 4230 5581
spec 5560 0 5582
mp 2148 5583 2183
= 2100 467
= 2103 471
imp 5585 5586
imp 2092 5587
= 2112 473
imp 2110 5589
imp 2092 5590
all 5591
* 303 2996
= 5593 8
* 303 2999
= 5595 250
imp 5594 5596
imp 2108 5597
all 5598
all 5599
spec 2126 448 2138
spec 5600 303 5601
spec 5592 448 5602
spec 5588 8 5603
mp 2092 5604 2143
= 2155 466
= 2157 561
imp 5606 5607
imp 2148 5608
= 2165 807
imp 2164 5610
imp 2148 5611
all 5612
* 303 2995
= 5614 8
* 303 3056
= 5616 250
imp 5615 5617
imp 2162 5618
all 5619
all 5620
spec 2177 447 2178
spec 5621 1 5622
spec 5613 447 5623
spec 5609 20 5624
mp 2148 5625 2183
= 2193 465
= 2195 632
imp 5627 5628
imp 2148 5629
= 2202 807
imp 2201 5631
imp 2148 5632
all 5633
* 303 1768
= 5635 8
* 303 3085
= 5637 250
imp 5636 5638
imp 2162 5639
all 5640
all 5641
spec 2177 446 2178
spec 5642 1 5643
spec 5634 446 5644
spec 5630 113 5645
mp 2148 5646 2183
= 2221 464
= 2223 677
imp 5648 5649
imp 2148 5650
= 2230 807
imp 2229 5652
imp 2148 5653
all 5654
* 303 1767
= 5656 8
* 303 1896
= 5658 250
imp 5657 5659
imp 2162 5660
all 5661
all 5662
spec 2177 445 2178
spec 5663 1 5664
spec 5655 445 5665
spec 5651 128 5666
mp 2148 5667 2183
spec 2244 240 2257
mp 2148 5669 2183
mp 2148 5670 2183
mp 2216 5668 5671
mp 2188 5647 5672
mp 2150 5626 5673
mp 2094 5605 5674
mp 5552 5584 5675
= 8 5549
= 2271 304
imp 220 5678
imp 2266 5679
= 2118 65
imp 1950 5681
imp 2270 5682
all 5683
spec 2276 8 2277
spec 5684 303 5685
spec 5680 5549 5686
mp 2266 5687 2282
+ 426 5553
= 0 5689
= 5689 0
+ 1 2284
+ 1 5553
= 5693 5
= 5553 0
+ 20 467
= 5696 28
= 467 0
+ 1 466
= 5699 5
refl 2294
law 5701
subst 5700 447 1 5511 5702
= 467 5515
refl 448
law 5705
subst 5704 232 1 1563 5706
subst 5698 2294 784 5703 5707
subst 5698 784 1 1617 5708
refl 2290
law 5710
subst 5697 448 1 5709 5711
+ 0 467
= 5553 5713
refl 2284
law 5715
subst 5714 414 8 2063 5716
subst 5695 2290 2039 5712 5717
subst 5695 2039 8 2041 5718
refl 5692
law 5720
subst 5694 2284 8 5719 5721
+ 0 5553
= 5689 5723
refl 5549
law 5725
subst 5724 54 1 1585 5726
subst 5691 5692 2033 5722 5727
subst 5691 2033 8 2034 5728
subst 5690 5549 8 5729 5726
mp 5677 5688 5730
subst 5548 5550 4231 5676 5731
* 0 20
= 76 5733
spec 72 8 315
spec 5734 303 5735
subst 755 2085 4231 5732 5736
mp 4387 5547 5737
subst 4228 4232 3916 4386 5738
mp 4201 4227 5739
+ 57 305
+ 57 3784
= 5742 0
+ 304 2785
+ 4587 5744
+ 2785 2785
= 5746 3917
+ 4592 4592
= 5748 3923
+ 304 4592
+ 4596 5750
= 5751 3932
imp 5749 5752
imp 438 5753
+ 4602 4602
= 5755 8
+ 304 4602
+ 4606 5757
= 5758 473
imp 5756 5759
imp 438 5760
all 5761
+ 4613 4613
= 5763 8
+ 304 4613
+ 4617 5765
= 5766 250
imp 5764 5767
imp 478 5768
all 5769
all 5770
+ 5245 57
+ 1766 5772
+ 485 5773
+ 463 5774
+ 444 5775
+ 5776 113
= 5777 8
+ 54 5776
+ 5779 509
= 5780 250
imp 5778 5781
imp 478 5782
all 5783
all 5784
all 5785
spec 525 2785 538
spec 5786 2785 5787
spec 5771 303 5788
spec 5762 3917 5789
spec 5754 0 5790
mp 438 5791 544
+ 999 999
= 5793 3134
+ 1015 1015
= 5795 3145
+ 1019 1019
= 5797 3148
imp 5796 5798
imp 785 5799
+ 1032 1032
= 5801 8
+ 1036 1036
= 5803 807
imp 5802 5804
imp 785 5805
all 5806
+ 2624 2624
= 5808 8
+ 2627 2627
= 5810 250
imp 5809 5811
imp 812 5812
all 5813
all 5814
+ 5775 113
= 5816 8
+ 54 5775
+ 5818 582
= 5819 250
imp 5817 5820
imp 812 5821
all 5822
all 5823
all 5824
spec 846 999 847
spec 5825 999 5826
spec 5815 1 5827
spec 5807 3134 5828
spec 5800 8 5829
mp 785 5830 853
+ 998 998
= 5832 3133
+ 1014 1014
= 5834 3144
+ 1076 1076
= 5836 3204
imp 5835 5837
imp 785 5838
+ 1031 1031
= 5840 8
+ 1085 1085
= 5842 807
imp 5841 5843
imp 785 5844
all 5845
+ 2623 2623
= 5847 8
+ 2666 2666
= 5849 250
imp 5848 5850
imp 812 5851
all 5852
all 5853
+ 5774 113
= 5855 8
+ 54 5774
+ 5857 582
= 5858 250
imp 5856 5859
imp 812 5860
all 5861
all 5862
all 5863
spec 846 998 847
spec 5864 998 5865
spec 5854 1 5866
spec 5846 3133 5867
spec 5839 20 5868
mp 785 5869 853
+ 997 997
= 5871 3132
+ 1013 1013
= 5873 3143
+ 1121 1121
= 5875 3235
imp 5874 5876
imp 785 5877
+ 1030 1030
= 5879 8
+ 1130 1130
= 5881 807
imp 5880 5882
imp 785 5883
all 5884
+ 2367 2367
= 5886 8
+ 2703 2703
= 5888 250
imp 5887 5889
imp 812 5890
all 5891
all 5892
+ 5773 113
= 5894 8
+ 54 5773
+ 5896 582
= 5897 250
imp 5895 5898
imp 812 5899
all 5900
all 5901
all 5902
spec 846 997 847
spec 5903 997 5904
spec 5893 1 5905
spec 5885 3132 5906
spec 5878 113 5907
mp 785 5908 853
+ 996 996
= 5910 3131
+ 1012 1012
= 5912 3142
+ 1166 1166
= 5914 3266
imp 5913 5915
imp 785 5916
+ 1029 1029
= 5918 8
+ 1175 1175
= 5920 807
imp 5919 5921
imp 785 5922
all 5923
+ 2366 2366
= 5925 8
+ 2518 2518
= 5927 250
imp 5926 5928
imp 812 5929
all 5930
all 5931
+ 5772 113
= 5933 8
+ 54 5772
+ 5935 582
= 5936 250
imp 5934 5937
imp 812 5938
all 5939
all 5940
all 5941
spec 846 996 847
spec 5942 996 5943
spec 5932 1 5944
spec 5924 3131 5945
spec 5917 128 5946
mp 785 5947 853
+ 1199 1199
= 5949 3287
imp 2972 5950
imp 785 5951
= 2971 8
= 5949 807
imp 5953 5954
imp 785 5955
all 5956
= 5949 250
imp 5953 5958
imp 812 5959
all 5960
all 5961
spec 2772 57 2773
spec 5962 1 5963
spec 5957 303 5964
spec 5952 240 5965
mp 785 5966 853
mp 2972 5967 3029
mp 5911 5948 5968
mp 5872 5909 5969
mp 5833 5870 5970
mp 5794 5831 5971
mp 5747 5792 5972
= 305 5744
+ 426 4592
= 57 5975
= 3784 0
+ 5975 0
= 5742 5978
imp 5977 5979
imp 5976 5980
= 3816 0
+ 57 3816
= 5983 11
imp 5982 5984
imp 2792 5985
all 5986
spec 2804 305 2805
spec 5987 4587 5988
spec 5981 5744 5989
mp 4781 5990 5202
+ 426 448
+ 304 5992
+ 5993 4587
+ 5992 2785
= 5995 2785
+ 232 467
+ 5997 4592
= 5998 4592
+ 304 5997
+ 6000 4596
= 6001 5750
imp 5999 6002
imp 2334 6003
+ 427 489
+ 6005 4602
= 6006 8
+ 304 6005
+ 6008 4606
= 6009 473
imp 6007 6010
imp 2334 6011
all 6012
+ 428 2996
+ 6014 4613
= 6015 8
+ 304 6014
+ 6017 4617
= 6018 250
imp 6016 6019
imp 2354 6020
all 6021
all 6022
+ 485 5247
+ 463 6024
+ 444 6025
+ 6026 113
= 6027 8
+ 304 6026
+ 6029 582
= 6030 250
imp 6028 6031
imp 2354 6032
all 6033
all 6034
all 6035
spec 2388 5992 2401
spec 6036 2785 6037
spec 6023 303 6038
spec 6013 2785 6039
spec 6004 0 6040
mp 2334 6041 2407
+ 448 999
= 6043 999
+ 467 1015
= 6045 1015
+ 2823 1019
= 6047 1019
imp 6046 6048
imp 785 6049
+ 489 1032
= 6051 8
+ 2831 1036
= 6053 807
imp 6052 6054
imp 785 6055
all 6056
+ 2996 2624
= 6058 8
+ 54 2996
+ 6060 2627
= 6061 250
imp 6059 6062
imp 812 6063
all 6064
all 6065
+ 6025 113
= 6067 8
+ 54 6025
+ 6069 582
= 6070 250
imp 6068 6071
imp 812 6072
all 6073
all 6074
all 6075
spec 846 448 847
spec 6076 999 6077
spec 6066 1 6078
spec 6057 999 6079
spec 6050 8 6080
mp 785 6081 853
+ 447 998
= 6083 998
+ 466 1014
= 6085 1014
+ 561 1076
= 6087 1076
imp 6086 6088
imp 785 6089
+ 488 1031
= 6091 8
+ 572 1085
= 6093 807
imp 6092 6094
imp 785 6095
all 6096
+ 2995 2623
= 6098 8
+ 3056 2666
= 6100 250
imp 6099 6101
imp 812 6102
all 6103
all 6104
+ 6024 113
= 6106 8
+ 54 6024
+ 6108 582
= 6109 250
imp 6107 6110
imp 812 6111
all 6112
all 6113
all 6114
spec 846 447 847
spec 6115 998 6116
spec 6105 1 6117
spec 6097 998 6118
spec 6090 20 6119
mp 785 6120 853
+ 446 997
= 6122 997
+ 465 1013
= 6124 1013
+ 632 1121
= 6126 1121
imp 6125 6127
imp 785 6128
+ 487 1030
= 6130 8
+ 641 1130
= 6132 807
imp 6131 6133
imp 785 6134
all 6135
+ 1768 2367
= 6137 8
+ 3085 2703
= 6139 250
imp 6138 6140
imp 812 6141
all 6142
all 6143
+ 54 5247
+ 6145 582
= 6146 250
imp 5350 6147
imp 812 6148
all 6149
all 6150
all 6151
spec 846 446 847
spec 6152 997 6153
spec 6144 1 6154
spec 6136 997 6155
spec 6129 113 6156
mp 785 6157 853
+ 445 996
= 6159 996
+ 464 1012
= 6161 1012
+ 677 1166
= 6163 1166
imp 6162 6164
imp 785 6165
+ 486 1029
= 6167 8
+ 686 1175
= 6169 807
imp 6168 6170
imp 785 6171
all 6172
+ 1767 2366
= 6174 8
+ 1896 2518
= 6176 250
imp 6175 6177
imp 812 6178
all 6179
all 6180
spec 5390 996 5391
spec 6181 1 6182
spec 6173 996 6183
spec 6166 128 6184
mp 785 6185 853
+ 710 1199
= 6187 1199
imp 858 6188
imp 785 6189
= 6187 807
imp 1204 6191
imp 785 6192
all 6193
= 6187 250
imp 1204 6195
imp 812 6196
all 6197
all 6198
spec 1929 57 1930
spec 6199 1 6200
spec 6194 57 6201
spec 6190 240 6202
mp 785 6203 853
mp 858 6204 912
mp 6160 6186 6205
mp 6123 6158 6206
mp 6084 6121 6207
mp 6044 6082 6208
mp 5996 6042 6209
= 304 5993
+ 2085 5997
= 2085 6212
+ 6212 0
= 3784 6214
imp 1238 6215
imp 6213 6216
= 2271 8
= 3816 11
imp 1238 6219
imp 6218 6220
all 6221
+ 2118 20
= 6223 11
imp 220 6224
imp 2119 6225
all 6226
all 6227
spec 227 304 315
spec 6228 57 6229
spec 6222 5993 6230
spec 6217 4587 6231
+ 61 5992
* 303 6233
* 303 5992
= 6235 5992
* 303 5997
= 6237 5997
+ 61 5997
* 303 6239
= 6240 6000
imp 6238 6241
imp 2092 6242
* 303 6005
= 6244 8
+ 61 6005
* 303 6246
= 6247 473
imp 6245 6248
imp 2092 6249
all 6250
* 303 6014
= 6252 8
+ 61 6014
* 303 6254
= 6255 250
imp 6253 6256
imp 2108 6257
all 6258
all 6259
spec 2126 5992 2138
spec 6260 303 6261
spec 6251 5992 6262
spec 6243 0 6263
mp 2092 6264 2143
* 303 2823
= 6266 2823
imp 5585 6267
imp 2148 6268
* 303 2831
= 6270 807
imp 2110 6271
imp 2148 6272
all 6273
* 303 6060
= 6275 250
imp 5594 6276
imp 2162 6277
all 6278
all 6279
spec 2177 448 2178
spec 6280 1 6281
spec 6274 448 6282
spec 6269 8 6283
mp 2148 6284 2183
mp 2094 6285 5674
mp 6236 6265 6286
= 0 6233
spec 2269 6233 2279
mp 2266 6289 2282
+ 414 5997
= 0 6291
= 6291 0
+ 0 5992
+ 8 5997
= 6295 11
= 5997 0
+ 1 448
+ 1 467
= 6299 5
refl 6298
law 6301
subst 6300 448 1 5709 6302
= 5997 5713
refl 5992
law 6305
subst 6304 426 1 1574 6306
subst 6297 6298 784 6303 6307
subst 6297 784 1 1617 6308
refl 6294
law 6310
subst 6296 5992 1 6309 6311
+ 0 5997
= 6291 6313
refl 6233
law 6315
subst 6314 61 0 2310 6316
subst 6293 6294 2 6312 6317
subst 6293 2 0 2288 6318
subst 6292 6233 0 6319 6316
mp 6288 6290 6320
subst 2086 6234 5993 6287 6321
mp 6211 6232 6322
mp 4781 6323 5202
subst 5977 5994 5744 6210 6324
mp 5974 5991 6325
subst 5743 5745 3918 5973 6326
spec 230 305 315
subst 4204 5741 3918 6327 6328
mp 4200 5740 6329
subst 3914 3919 3912 4199 6330
refl 3896
law 6332
subst 3913 3896 3912 6331 6333
+ 54 5992
+ 3912 6335
+ 3911 5992
= 6337 3911
+ 3929 5997
= 6339 3929
+ 54 5997
+ 3934 6341
= 6342 3934
imp 6340 6343
imp 2334 6344
+ 480 3906
+ 458 6346
+ 439 6347
+ 417 6348
+ 2118 6349
+ 6350 6005
= 6351 8
+ 304 6350
+ 54 6005
+ 6353 6354
= 6355 473
imp 6352 6356
imp 2334 6357
all 6358
+ 501 3906
+ 480 6360
+ 458 6361
+ 439 6362
+ 2127 6363
+ 6364 6014
= 6365 8
+ 304 6364
+ 54 6014
+ 6367 6368
= 6369 250
imp 6366 6370
imp 2354 6371
all 6372
all 6373
+ 3967 3906
+ 501 6375
+ 480 6376
+ 458 6377
+ 3965 6378
+ 6379 113
= 6380 8
+ 304 6379
+ 6382 582
= 6383 250
imp 6381 6384
imp 2354 6385
all 6386
all 6387
all 6388
spec 2388 3911 2401
spec 6389 5992 6390
spec 6374 303 6391
spec 6359 3911 6392
spec 6345 0 6393
mp 2334 6394 2407
+ 3910 448
= 6396 3910
+ 3928 467
= 6398 3928
+ 3995 2823
= 6400 3995
imp 6399 6401
imp 2334 6402
+ 6349 489
= 6404 8
+ 304 6349
+ 6406 2831
= 6407 473
imp 6405 6408
imp 2334 6409
all 6410
+ 6363 2996
= 6412 8
+ 304 6363
+ 6414 6060
= 6415 250
imp 6413 6416
imp 2354 6417
all 6418
all 6419
+ 6378 113
= 6421 8
+ 304 6378
+ 6423 582
= 6424 250
imp 6422 6425
imp 2354 6426
all 6427
all 6428
all 6429
spec 2388 3910 2401
spec 6430 448 6431
spec 6420 303 6432
spec 6411 3910 6433
spec 6403 8 6434
mp 2334 6435 2407
+ 3909 447
= 6437 3909
+ 3927 466
= 6439 3927
+ 4038 561
= 6441 4038
imp 6440 6442
imp 549 6443
+ 6348 488
= 6445 8
+ 61 6348
+ 6447 572
= 6448 563
imp 6446 6449
imp 549 6450
all 6451
+ 6362 2995
= 6453 8
+ 61 6362
+ 6455 3056
= 6456 250
imp 6454 6457
imp 568 6458
all 6459
all 6460
+ 6377 113
= 6462 8
+ 61 6377
+ 6464 582
= 6465 250
imp 6463 6466
imp 568 6467
all 6468
all 6469
all 6470
spec 598 3909 611
spec 6471 447 6472
spec 6461 57 6473
spec 6452 3909 6474
spec 6444 20 6475
mp 549 6476 617
+ 3908 446
= 6478 3908
+ 3926 465
= 6480 3926
+ 4079 632
= 6482 4079
imp 6481 6483
imp 549 6484
+ 6347 487
= 6486 8
+ 61 6347
+ 6488 641
= 6489 563
imp 6487 6490
imp 549 6491
all 6492
+ 6361 1768
= 6494 8
+ 61 6361
+ 6496 3085
= 6497 250
imp 6495 6498
imp 568 6499
all 6500
all 6501
+ 6376 113
= 6503 8
+ 61 6376
+ 6505 582
= 6506 250
imp 6504 6507
imp 568 6508
all 6509
all 6510
all 6511
spec 598 3908 611
spec 6512 446 6513
spec 6502 57 6514
spec 6493 3908 6515
spec 6485 113 6516
mp 549 6517 617
+ 3907 445
= 6519 3907
+ 3925 464
= 6521 3925
+ 4120 677
= 6523 4120
imp 6522 6524
imp 549 6525
+ 6346 486
= 6527 8
+ 61 6346
+ 6529 686
= 6530 563
imp 6528 6531
imp 549 6532
all 6533
+ 6360 1767
= 6535 8
+ 61 6360
+ 6537 1896
= 6538 250
imp 6536 6539
imp 568 6540
all 6541
all 6542
+ 6375 113
= 6544 8
+ 61 6375
+ 6546 582
= 6547 250
imp 6545 6548
imp 568 6549
all 6550
all 6551
all 6552
spec 598 3907 611
spec 6553 445 6554
spec 6543 57 6555
spec 6534 3907 6556
spec 6526 128 6557
mp 549 6558 617
+ 3906 1
= 6560 3906
+ 4159 710
= 6562 4159
imp 6561 6563
imp 549 6564
= 6560 8
= 6562 563
imp 6566 6567
imp 549 6568
all 6569
= 6562 250
imp 6566 6571
imp 568 6572
all 6573
all 6574
+ 3906 113
= 6576 8
+ 4159 582
= 6578 250
imp 6577 6579
imp 568 6580
all 6581
all 6582
all 6583
spec 598 3906 611
spec 6584 1 6585
spec 6575 57 6586
spec 6570 3906 6587
spec 6565 240 6588
mp 549 6589 617
spec 3 3906 315
mp 6561 6590 6591
mp 6520 6559 6592
mp 6479 6518 6593
mp 6438 6477 6594
mp 6397 6436 6595
mp 6338 6395 6596
= 1 6335
= 3897 3912
+ 2085 3929
= 3834 6600
= 1 0
+ 6600 0
= 3904 6603
imp 6602 6604
imp 6601 6605
= 3857 8
+ 3857 1
= 6608 11
imp 6602 6609
imp 6607 6610
all 6611
= 3882 8
+ 3882 20
= 6614 11
imp 220 6615
imp 6613 6616
all 6617
all 6618
spec 227 3897 315
spec 6619 1 6620
spec 6612 3912 6621
spec 6606 6335 6622
= 3834 0
+ 57 3842
+ 57 3833
= 6626 0
+ 439 303
+ 417 6628
+ 416 6629
+ 415 6630
+ 2085 6631
+ 304 6632
+ 4587 6633
+ 2785 6632
= 6635 3911
+ 458 303
+ 439 6637
+ 417 6638
+ 416 6639
+ 2271 6640
+ 4592 6641
= 6642 3929
+ 304 6641
+ 4596 6644
= 6645 3934
imp 6643 6646
imp 438 6647
+ 480 303
+ 458 6649
+ 439 6650
+ 417 6651
+ 2118 6652
+ 4602 6653
= 6654 8
+ 304 6653
+ 4606 6656
= 6657 473
imp 6655 6658
imp 438 6659
all 6660
+ 501 303
+ 480 6662
+ 458 6663
+ 439 6664
+ 2127 6665
+ 4613 6666
= 6667 8
+ 304 6666
+ 4617 6669
= 6670 250
imp 6668 6671
imp 478 6672
all 6673
all 6674
spec 5786 6632 5787
spec 6675 303 6676
spec 6661 3911 6677
spec 6648 0 6678
mp 438 6679 544
+ 999 6631
= 6681 3910
+ 1015 6640
= 6683 3928
+ 304 6640
+ 1019 6685
= 6686 3995
imp 6684 6687
imp 438 6688
+ 1032 6652
= 6690 8
+ 304 6652
+ 1036 6692
= 6693 473
imp 6691 6694
imp 438 6695
all 6696
+ 2624 6665
= 6698 8
+ 304 6665
+ 2627 6700
= 6701 250
imp 6699 6702
imp 478 6703
all 6704
all 6705
+ 5818 509
= 6707 250
imp 5817 6708
imp 478 6709
all 6710
all 6711
all 6712
spec 525 999 538
spec 6713 6631 6714
spec 6706 303 6715
spec 6697 3910 6716
spec 6689 8 6717
mp 438 6718 544
+ 998 6630
= 6720 3909
+ 1014 6639
= 6722 3927
+ 61 6639
+ 1076 6724
= 6725 4038
imp 6723 6726
imp 858 6727
+ 1031 6651
= 6729 8
+ 61 6651
+ 1085 6731
= 6732 563
imp 6730 6733
imp 858 6734
all 6735
+ 2623 6664
= 6737 8
+ 61 6664
+ 2666 6739
= 6740 250
imp 6738 6741
imp 876 6742
all 6743
all 6744
+ 5857 890
= 6746 250
imp 5856 6747
imp 876 6748
all 6749
all 6750
all 6751
spec 905 998 906
spec 6752 6630 6753
spec 6745 57 6754
spec 6736 3909 6755
spec 6728 20 6756
mp 858 6757 912
+ 997 6629
= 6759 3908
+ 1013 6638
= 6761 3926
+ 61 6638
+ 1121 6763
= 6764 4079
imp 6762 6765
imp 858 6766
+ 1030 6650
= 6768 8
+ 61 6650
+ 1130 6770
= 6771 563
imp 6769 6772
imp 858 6773
all 6774
+ 2367 6663
= 6776 8
+ 61 6663
+ 2703 6778
= 6779 250
imp 6777 6780
imp 876 6781
all 6782
all 6783
+ 5896 890
= 6785 250
imp 5895 6786
imp 876 6787
all 6788
all 6789
all 6790
spec 905 997 906
spec 6791 6629 6792
spec 6784 57 6793
spec 6775 3908 6794
spec 6767 113 6795
mp 858 6796 912
+ 996 6628
= 6798 3907
+ 1012 6637
= 6800 3925
+ 61 6637
+ 1166 6802
= 6803 4120
imp 6801 6804
imp 858 6805
+ 1029 6649
= 6807 8
+ 61 6649
+ 1175 6809
= 6810 563
imp 6808 6811
imp 858 6812
all 6813
+ 2366 6662
= 6815 8
+ 61 6662
+ 2518 6817
= 6818 250
imp 6816 6819
imp 876 6820
all 6821
all 6822
+ 5935 890
= 6824 250
imp 5934 6825
imp 876 6826
all 6827
all 6828
all 6829
spec 905 996 906
spec 6830 6628 6831
spec 6823 57 6832
spec 6814 3907 6833
spec 6806 128 6834
mp 858 6835 912
+ 61 303
+ 1199 6837
= 6838 4159
imp 4157 6839
imp 858 6840
= 6838 563
imp 4163 6842
imp 858 6843
all 6844
= 6838 250
imp 4163 6846
imp 876 6847
all 6848
all 6849
spec 2551 303 2552
spec 6850 57 6851
spec 6845 3906 6852
spec 6841 240 6853
mp 858 6854 912
mp 4157 6855 4193
mp 6799 6836 6856
mp 6760 6797 6857
mp 6721 6758 6858
mp 6682 6719 6859
mp 6636 6680 6860
= 3842 6633
= 3833 0
= 6626 5978
imp 6863 6864
imp 5976 6865
= 3856 0
+ 57 3856
= 6868 11
imp 6867 6869
imp 2792 6870
all 6871
spec 2804 3842 2805
spec 6872 4587 6873
spec 6866 6633 6874
mp 4781 6875 5202
+ 416 3132
+ 415 6877
+ 2085 6878
+ 304 6879
+ 6880 4586
+ 6879 1236
= 6882 6632
+ 417 3143
+ 416 6884
+ 2271 6885
+ 6886 4591
= 6887 6641
+ 304 6886
+ 6889 4595
= 6890 6644
imp 6888 6891
imp 2334 6892
+ 439 3156
+ 417 6894
+ 2118 6895
+ 6896 4601
= 6897 8
+ 304 6896
+ 6899 4605
= 6900 473
imp 6898 6901
imp 2334 6902
all 6903
+ 458 3951
+ 439 6905
+ 2127 6906
+ 6907 4612
= 6908 8
+ 304 6907
+ 6910 4616
= 6911 250
imp 6909 6912
imp 2354 6913
all 6914
all 6915
+ 5245 303
+ 1766 6917
+ 480 6918
+ 458 6919
+ 3965 6920
+ 6921 113
= 6922 8
+ 304 6921
+ 6924 582
= 6925 250
imp 6923 6926
imp 2354 6927
all 6928
all 6929
all 6930
spec 2388 6879 2401
spec 6931 1236 6932
spec 6916 303 6933
spec 6904 6632 6934
spec 6893 0 6935
mp 2334 6936 2407
+ 6878 995
= 6938 6631
+ 6885 1011
= 6940 6640
+ 304 6885
+ 6942 1018
= 6943 6685
imp 6941 6944
imp 2334 6945
+ 6895 1028
= 6947 8
+ 304 6895
+ 6949 1035
= 6950 473
imp 6948 6951
imp 2334 6952
all 6953
+ 6906 1046
= 6955 8
+ 304 6906
+ 6957 1049
= 6958 250
imp 6956 6959
imp 2354 6960
all 6961
all 6962
+ 6920 113
= 6964 8
+ 304 6920
+ 6966 582
= 6967 250
imp 6965 6968
imp 2354 6969
all 6970
all 6971
all 6972
spec 2388 6878 2401
spec 6973 995 6974
spec 6963 303 6975
spec 6954 6631 6976
spec 6946 8 6977
mp 2334 6978 2407
+ 6877 994
= 6980 6630
+ 6884 1010
= 6982 6639
+ 61 6884
+ 6984 1075
= 6985 6724
imp 6983 6986
imp 549 6987
+ 6894 1027
= 6989 8
+ 61 6894
+ 6991 1084
= 6992 563
imp 6990 6993
imp 549 6994
all 6995
+ 6905 1045
= 6997 8
+ 61 6905
+ 6999 1094
= 7000 250
imp 6998 7001
imp 568 7002
all 7003
all 7004
+ 6919 113
= 7006 8
+ 61 6919
+ 7008 582
= 7009 250
imp 7007 7010
imp 568 7011
all 7012
all 7013
all 7014
spec 598 6877 611
spec 7015 994 7016
spec 7005 57 7017
spec 6996 6630 7018
spec 6988 20 7019
mp 549 7020 617
+ 3132 993
= 7022 6629
+ 3143 1009
= 7024 6638
+ 61 3143
+ 7026 1120
= 7027 6763
imp 7025 7028
imp 549 7029
+ 3156 1026
= 7031 8
+ 61 3156
+ 7033 1129
= 7034 563
imp 7032 7035
imp 549 7036
all 7037
+ 3951 1044
= 7039 8
+ 61 3951
+ 7041 1139
= 7042 250
imp 7040 7043
imp 568 7044
all 7045
all 7046
+ 6918 113
= 7048 8
+ 61 6918
+ 7050 582
= 7051 250
imp 7049 7052
imp 568 7053
all 7054
all 7055
all 7056
spec 598 3132 611
spec 7057 993 7058
spec 7047 57 7059
spec 7038 6629 7060
spec 7030 113 7061
mp 549 7062 617
+ 3131 992
= 7064 6628
+ 3142 1008
= 7066 6637
+ 3266 1165
= 7068 6802
imp 7067 7069
imp 858 7070
+ 3155 1025
= 7072 8
+ 3274 1174
= 7074 563
imp 7073 7075
imp 858 7076
all 7077
+ 3950 1043
= 7079 8
+ 4133 1184
= 7081 250
imp 7080 7082
imp 876 7083
all 7084
all 7085
+ 6917 113
= 7087 8
+ 54 6917
+ 7089 890
= 7090 250
imp 7088 7091
imp 876 7092
all 7093
all 7094
all 7095
spec 905 3131 906
spec 7096 992 7097
spec 7086 57 7098
spec 7078 6628 7099
spec 7071 128 7100
mp 858 7101 912
+ 3287 1198
= 7103 6837
imp 2334 7104
imp 858 7105
= 2333 8
= 7103 563
imp 7107 7108
imp 858 7109
all 7110
= 7103 250
imp 7107 7112
imp 876 7113
all 7114
all 7115
+ 303 113
= 7117 8
+ 3287 890
= 7119 250
imp 7118 7120
imp 876 7121
all 7122
all 7123
all 7124
spec 905 303 906
spec 7125 1 7126
spec 7116 57 7127
spec 7111 303 7128
spec 7106 240 7129
mp 858 7130 912
mp 2334 7131 2407
mp 7065 7102 7132
mp 7023 7063 7133
mp 6981 7021 7134
mp 6939 6979 7135
mp 6883 6937 7136
= 3841 6880
+ 2085 6886
= 3832 7139
+ 7139 0
= 3833 7141
imp 3804 7142
imp 7140 7143
= 3855 8
= 760 0
= 3856 11
imp 7146 7147
imp 7145 7148
all 7149
= 3880 8
+ 3880 20
= 7152 11
imp 220 7153
imp 7151 7154
all 7155
all 7156
spec 227 3841 315
spec 7157 320 7158
spec 7150 6880 7159
spec 7144 4586 7160
= 3832 0
+ 54 2888
+ 7163 3918
+ 2888 3917
= 7165 6879
+ 2271 801
+ 7167 3923
= 7168 6886
+ 54 7167
+ 7170 3932
= 7171 6889
imp 7169 7172
imp 438 7173
+ 2118 816
+ 7175 3939
= 7176 8
+ 54 7175
+ 7178 3943
= 7179 473
imp 7177 7180
imp 438 7181
all 7182
+ 2127 2838
+ 7184 3954
= 7185 8
+ 54 7184
+ 7187 3958
= 7188 250
imp 7186 7189
imp 478 7190
all 7191
all 7192
+ 458 5248
+ 3965 7194
+ 7195 113
= 7196 8
+ 54 7195
+ 7198 509
= 7199 250
imp 7197 7200
imp 478 7201
all 7202
all 7203
all 7204
spec 525 2888 538
spec 7205 3917 7206
spec 7193 303 7207
spec 7183 6879 7208
spec 7174 0 7209
mp 438 7210 544
+ 789 3134
= 7212 6878
+ 801 3145
= 7214 6885
+ 2608 3148
= 7216 6942
imp 7215 7217
imp 2334 7218
+ 816 3158
= 7220 8
+ 2616 3161
= 7222 473
imp 7221 7223
imp 2334 7224
all 7225
+ 2838 3953
= 7227 8
+ 2841 4010
= 7229 250
imp 7228 7230
imp 2354 7231
all 7232
all 7233
+ 7194 113
= 7235 8
+ 304 7194
+ 7237 582
= 7238 250
imp 7236 7239
imp 2354 7240
all 7241
all 7242
all 7243
spec 2388 789 2401
spec 7244 3134 7245
spec 7234 303 7246
spec 7226 6878 7247
spec 7219 8 7248
mp 2334 7249 2407
+ 788 3133
= 7251 6877
+ 800 3144
= 7253 6884
+ 870 3204
= 7255 6984
imp 7254 7256
imp 549 7257
+ 815 3157
= 7259 8
+ 880 3212
= 7261 563
imp 7260 7262
imp 549 7263
all 7264
+ 1769 3952
= 7266 8
+ 2870 4051
= 7268 250
imp 7267 7269
imp 568 7270
all 7271
all 7272
+ 61 5248
+ 7274 582
= 7275 250
imp 5318 7276
imp 568 7277
all 7278
all 7279
all 7280
spec 598 788 611
spec 7281 3133 7282
spec 7273 57 7283
spec 7265 6877 7284
spec 7258 20 7285
mp 549 7286 617
+ 446 3132
= 7288 3132
+ 465 3143
= 7290 3143
+ 921 3235
= 7292 7026
imp 7291 7293
imp 549 7294
+ 487 3156
= 7296 8
+ 928 3243
= 7298 563
imp 7297 7299
imp 549 7300
all 7301
+ 1768 3951
= 7303 8
+ 1857 4092
= 7305 250
imp 7304 7306
imp 568 7307
all 7308
all 7309
spec 5358 3132 5359
spec 7310 57 7311
spec 7302 3132 7312
spec 7295 113 7313
mp 549 7314 617
+ 445 3131
= 7316 3131
+ 464 3142
= 7318 3142
+ 677 3266
= 7320 3266
imp 7319 7321
imp 785 7322
+ 486 3155
= 7324 8
+ 686 3274
= 7326 807
imp 7325 7327
imp 785 7328
all 7329
+ 1767 3950
= 7331 8
+ 1896 4133
= 7333 250
imp 7332 7334
imp 812 7335
all 7336
all 7337
spec 5390 3131 5391
spec 7338 1 7339
spec 7330 3131 7340
spec 7323 128 7341
mp 785 7342 853
+ 710 3287
= 7344 3287
imp 438 7345
imp 785 7346
= 437 8
= 7344 807
imp 7348 7349
imp 785 7350
all 7351
= 7344 250
imp 7348 7353
imp 812 7354
all 7355
all 7356
spec 1929 303 1930
spec 7357 1 7358
spec 7352 303 7359
spec 7347 240 7360
mp 785 7361 853
mp 438 7362 544
mp 7317 7343 7363
mp 7289 7315 7364
mp 7252 7287 7365
mp 7213 7250 7366
mp 7166 7211 7367
= 3840 3918
= 334 7163
+ 426 7167
= 360 7371
= 3831 0
+ 7371 0
= 3832 7374
imp 7373 7375
imp 7372 7376
= 3854 0
= 3855 11
imp 7378 7379
imp 2900 7380
all 7381
= 3878 8
+ 3878 20
= 7384 11
imp 220 7385
imp 7383 7386
all 7387
all 7388
spec 227 334 315
spec 7389 3840 7390
spec 7382 7163 7391
spec 7377 3918 7392
= 360 0
+ 4412 4231
+ 2944 4230
= 7396 2888
+ 4417 4236
= 7398 7167
+ 4421 4240
= 7400 7170
imp 7399 7401
imp 785 7402
+ 4427 4246
= 7404 8
+ 4431 4250
= 7406 807
imp 7405 7407
imp 785 7408
all 7409
+ 4438 4257
= 7411 8
+ 4442 4261
= 7413 250
imp 7412 7414
imp 812 7415
all 7416
all 7417
+ 444 7194
+ 7419 113
= 7420 8
+ 54 7419
+ 7422 582
= 7423 250
imp 7421 7424
imp 812 7425
all 7426
all 7427
all 7428
spec 846 2944 847
spec 7429 4230 7430
spec 7418 1 7431
spec 7410 2888 7432
spec 7403 0 7433
mp 785 7434 853
= 2821 801
= 2917 2608
imp 7436 7437
imp 438 7438
= 2922 473
imp 2830 7440
imp 438 7441
all 7442
+ 2838 2996
= 7444 8
+ 2928 4295
= 7446 250
imp 7445 7447
imp 478 7448
all 7449
all 7450
+ 54 7194
+ 7452 509
= 7453 250
imp 7236 7454
imp 478 7455
all 7456
all 7457
all 7458
spec 525 789 538
spec 7459 448 7460
spec 7451 303 7461
spec 7443 789 7462
spec 7439 8 7463
mp 438 7464 544
= 2859 870
imp 5300 7466
imp 549 7467
= 2864 563
imp 1807 7469
imp 549 7470
all 7471
+ 2870 3056
= 7473 250
imp 5309 7474
imp 568 7475
all 7476
all 7477
spec 7281 447 7282
spec 7478 57 7479
spec 7472 788 7480
spec 7468 20 7481
mp 549 7482 617
mp 1790 7483 5401
mp 2815 7465 7484
mp 7397 7435 7485
= 333 4231
+ 426 4417
= 243 7488
+ 7488 0
= 360 7490
imp 2951 7491
imp 7489 7492
= 383 0
= 384 11
imp 7494 7495
imp 2956 7496
all 7497
+ 241 20
= 7499 11
imp 220 7500
imp 1243 7501
all 7502
all 7503
spec 227 221 315
spec 7504 333 7505
spec 7498 4412 7506
spec 7493 4231 7507
mp 4563 7508 5544
+ 5549 5549
+ 2284 2284
= 7511 4230
+ 5553 5553
= 7513 4236
+ 5556 5556
= 7515 4240
imp 7514 7516
imp 785 7517
+ 5561 5561
= 7519 8
+ 5564 5564
= 7521 807
imp 7520 7522
imp 785 7523
all 7524
+ 5570 5570
= 7526 8
+ 5573 5573
= 7528 250
imp 7527 7529
imp 812 7530
all 7531
all 7532
+ 439 6025
+ 7534 113
= 7535 8
+ 54 7534
+ 7537 582
= 7538 250
imp 7536 7539
imp 812 7540
all 7541
all 7542
all 7543
spec 846 2284 847
spec 7544 2284 7545
spec 7533 1 7546
spec 7525 4230 7547
spec 7518 0 7548
mp 785 7549 853
= 2979 467
= 2981 471
imp 7551 7552
imp 2972 7553
= 2989 473
imp 2988 7555
imp 2972 7556
all 7557
+ 2996 2996
= 7559 8
+ 2999 2999
= 7561 250
imp 7560 7562
imp 2986 7563
all 7564
all 7565
+ 61 6025
+ 7567 890
= 7568 250
imp 6068 7569
imp 2986 7570
all 7571
all 7572
all 7573
spec 3014 448 3015
spec 7574 448 7575
spec 7566 303 7576
spec 7558 448 7577
spec 7554 8 7578
mp 2972 7579 3029
= 3039 466
= 3041 561
imp 7581 7582
imp 785 7583
= 3048 807
imp 3047 7585
imp 785 7586
all 7587
+ 2995 2995
= 7589 8
+ 3056 3056
= 7591 250
imp 7590 7592
imp 812 7593
all 7594
all 7595
spec 6115 447 6116
spec 7596 1 7597
spec 7588 447 7598
spec 7584 20 7599
mp 785 7600 853
= 3074 632
imp 5333 7602
imp 785 7603
= 3079 807
imp 1848 7605
imp 785 7606
all 7607
+ 3085 3085
= 7609 250
imp 5342 7610
imp 812 7611
all 7612
all 7613
spec 6152 446 6153
spec 7614 1 7615
spec 7608 446 7616
spec 7604 113 7617
mp 785 7618 853
mp 1835 7619 5400
mp 3034 7601 7620
mp 2974 7580 7621
mp 7512 7550 7622
= 20 5689
+ 5689 0
= 359 7625
imp 220 7626
imp 7624 7627
= 383 11
imp 1950 7629
imp 219 7630
all 7631
= 134 11
imp 220 7633
imp 1949 7634
all 7635
all 7636
spec 227 8 315
spec 7637 8 7638
spec 7632 5549 7639
spec 7628 5549 7640
mp 5677 7641 5730
mp 5677 7642 5730
subst 2951 7510 4231 7623 7643
mp 7487 7509 7644
subst 7394 7395 7163 7486 7645
mp 7370 7393 7646
* 303 185
* 303 9
= 7649 0
+ 61 2785
* 303 7651
* 303 2785
= 7653 3917
* 303 4592
= 7655 3923
+ 61 4592
* 303 7657
= 7658 3932
imp 7656 7659
imp 2092 7660
* 303 4602
= 7662 8
+ 61 4602
* 303 7664
= 7665 473
imp 7663 7666
imp 2092 7667
all 7668
* 303 4613
= 7670 8
+ 61 4613
* 303 7672
= 7673 250
imp 7671 7674
imp 2108 7675
all 7676
all 7677
spec 2126 2785 2138
spec 7678 303 7679
spec 7669 3917 7680
spec 7661 0 7681
mp 2092 7682 2143
* 303 999
= 7684 3134
* 303 1015
= 7686 3145
* 303 1019
= 7688 3148
imp 7687 7689
imp 2148 7690
* 303 1032
= 7692 8
* 303 1036
= 7694 807
imp 7693 7695
imp 2148 7696
all 7697
* 303 2624
= 7699 8
* 303 2627
= 7701 250
imp 7700 7702
imp 2162 7703
all 7704
all 7705
spec 2177 999 2178
spec 7706 1 7707
spec 7698 3134 7708
spec 7691 8 7709
mp 2148 7710 2183
* 303 998
= 7712 3133
* 303 1014
= 7714 3144
* 303 1076
= 7716 3204
imp 7715 7717
imp 2148 7718
* 303 1031
= 7720 8
* 303 1085
= 7722 807
imp 7721 7723
imp 2148 7724
all 7725
* 303 2623
= 7727 8
* 303 2666
= 7729 250
imp 7728 7730
imp 2162 7731
all 7732
all 7733
spec 2177 998 2178
spec 7734 1 7735
spec 7726 3133 7736
spec 7719 20 7737
mp 2148 7738 2183
* 303 997
= 7740 3132
* 303 1013
= 7742 3143
* 303 1121
= 7744 3235
imp 7743 7745
imp 2148 7746
* 303 1030
= 7748 8
* 303 1130
= 7750 807
imp 7749 7751
imp 2148 7752
all 7753
* 303 2367
= 7755 8
* 303 2703
= 7757 250
imp 7756 7758
imp 2162 7759
all 7760
all 7761
spec 2177 997 2178
spec 7762 1 7763
spec 7754 3132 7764
spec 7747 113 7765
mp 2148 7766 2183
* 303 996
= 7768 3131
* 303 1012
= 7770 3142
* 303 1166
= 7772 3266
imp 7771 7773
imp 2148 7774
* 303 1029
= 7776 8
* 303 1175
= 7778 807
imp 7777 7779
imp 2148 7780
all 7781
* 303 2366
= 7783 8
* 303 2518
= 7785 250
imp 7784 7786
imp 2162 7787
all 7788
all 7789
spec 2177 996 2178
spec 7790 1 7791
spec 7782 3131 7792
spec 7775 128 7793
mp 2148 7794 2183
* 303 1199
= 7796 3287
imp 2092 7797
imp 2148 7798
= 2091 8
= 7796 807
imp 7800 7801
imp 2148 7802
all 7803
= 7796 250
imp 7800 7805
imp 2162 7806
all 7807
all 7808
spec 2177 57 2178
spec 7809 1 7810
spec 7804 303 7811
spec 7799 240 7812
mp 2148 7813 2183
mp 2092 7814 2143
mp 7769 7795 7815
mp 7741 7767 7816
mp 7713 7739 7817
mp 7685 7711 7818
mp 7654 7683 7819
= 185 7651
= 9 0
= 7649 304
imp 7822 7823
imp 2266 7824
= 160 0
* 303 160
= 7827 65
imp 7826 7828
imp 2270 7829
all 7830
spec 2276 185 2277
spec 7831 303 7832
spec 7825 7651 7833
mp 2266 7834 2282
+ 57 8
= 7836 0
+ 4587 6233
+ 2785 5992
= 7839 2785
+ 4592 5997
= 7841 4592
+ 4596 6239
= 7843 7657
imp 7842 7844
imp 858 7845
+ 4602 6005
= 7847 8
+ 4606 6246
= 7849 563
imp 7848 7850
imp 858 7851
all 7852
+ 4613 6014
= 7854 8
+ 4617 6254
= 7856 250
imp 7855 7857
imp 876 7858
all 7859
all 7860
+ 5779 890
= 7862 250
imp 5778 7863
imp 876 7864
all 7865
all 7866
all 7867
spec 905 2785 906
spec 7868 5992 7869
spec 7861 57 7870
spec 7853 2785 7871
spec 7846 0 7872
mp 858 7873 912
+ 999 448
= 7875 999
+ 1015 467
= 7877 1015
+ 1019 2823
= 7879 1019
imp 7878 7880
imp 785 7881
+ 1032 489
= 7883 8
+ 1036 2831
= 7885 807
imp 7884 7886
imp 785 7887
all 7888
+ 2624 2996
= 7890 8
+ 2627 6060
= 7892 250
imp 7891 7893
imp 812 7894
all 7895
all 7896
spec 5825 448 5826
spec 7897 1 7898
spec 7889 999 7899
spec 7882 8 7900
mp 785 7901 853
+ 998 447
= 7903 998
+ 1014 466
= 7905 1014
+ 1076 561
= 7907 1076
imp 7906 7908
imp 785 7909
+ 1031 488
= 7911 8
+ 1085 572
= 7913 807
imp 7912 7914
imp 785 7915
all 7916
+ 2623 2995
= 7918 8
+ 2666 3056
= 7920 250
imp 7919 7921
imp 812 7922
all 7923
all 7924
spec 5864 447 5865
spec 7925 1 7926
spec 7917 998 7927
spec 7910 20 7928
mp 785 7929 853
= 2688 1013
+ 1121 632
= 7932 1121
imp 7931 7933
imp 785 7934
+ 1130 641
= 7936 807
imp 2696 7937
imp 785 7938
all 7939
+ 2367 1768
= 7941 8
+ 2703 3085
= 7943 250
imp 7942 7944
imp 812 7945
all 7946
all 7947
spec 5903 446 5904
spec 7948 1 7949
spec 7940 997 7950
spec 7935 113 7951
mp 785 7952 853
= 2725 1012
= 2727 1166
imp 7954 7955
imp 785 7956
= 2734 807
imp 2733 7958
imp 785 7959
all 7960
+ 2366 1767
= 7962 8
+ 2518 1896
= 7964 250
imp 7963 7965
imp 812 7966
all 7967
all 7968
spec 5942 445 5943
spec 7969 1 7970
spec 7961 996 7971
spec 7957 128 7972
mp 785 7973 853
spec 2756 240 2776
mp 785 7975 853
mp 549 7976 617
mp 2720 7974 7977
mp 2683 7953 7978
mp 7904 7930 7979
mp 7876 7902 7980
mp 7840 7874 7981
= 7836 5978
imp 105 7983
imp 5976 7984
spec 2804 0 2805
spec 2803 4587 7986
spec 7985 6233 7987
mp 4781 7988 5202
mp 6288 7989 6320
subst 7837 7838 7651 7982 7990
spec 230 0 315
subst 7822 229 7651 7991 7992
mp 7821 7835 7993
subst 7650 7652 3918 7820 7994
* 0 9
= 64 7996
spec 72 185 315
spec 7997 303 7998
subst 7373 7648 3918 7995 7999
mp 7369 7647 8000
subst 7162 7164 6880 7368 8001
mp 7138 7161 8002
mp 4782 8003 5177
subst 6863 6881 6633 7137 8004
mp 6862 6876 8005
subst 6627 6634 3912 6861 8006
spec 230 3842 315
subst 6624 6625 3912 8007 8008
mp 6599 6623 8009
= 1 5992
= 1 1670
imp 6602 8012
spec 236 1 1673
spec 8013 5992 8014
= 1 448
= 1 233
imp 6602 8017
spec 1682 1 1683
spec 8018 448 8019
= 1 447
= 1 1679
imp 6602 8022
spec 1692 1 1693
spec 8023 447 8024
= 1 446
= 1 1689
imp 6602 8027
spec 1702 1 1703
spec 8028 446 8029
= 1 445
= 1 1699
imp 6602 8032
spec 1712 1 1713
spec 8033 445 8034
= 1 1709
imp 6602 8036
spec 5193 1 5194
spec 8037 1 8038
mp 3314 8039 3334
mp 8031 8035 8040
mp 8026 8030 8041
mp 8021 8025 8042
mp 8016 8020 8043
mp 8011 8015 8044
mp 6598 8010 8045
subst 3905 6336 3912 6597 8046
subst 3905 3912 3896 6334 8047
mp 3902 3903 8048
intro 8049
mp 3853 3900 8050
= 372 3832
imp 8052 95
all 8053
imp 8054 95
+ 3860 0
= 8056 3855
imp 8057 95
all 8058
imp 8059 95
+ 3855 8
= 3866 8061
imp 8062 95
all 8063
imp 8064 95
imp 3822 8065
imp 8060 8066
+ 4216 0
= 8068 3880
imp 8069 95
all 8070
imp 8071 95
+ 4218 0
+ 3880 8
= 8073 8074
imp 8075 95
all 8076
imp 8077 95
imp 109 8078
imp 8072 8079
all 8080
+ 3966 500
+ 8082 57
+ 8083 760
* 240 303
+ 8084 8085
+ 8086 0
= 8087 113
imp 8088 95
all 8089
imp 8090 95
+ 8086 20
+ 8092 0
= 8093 136
imp 8094 95
all 8095
imp 8096 95
imp 109 8097
imp 8091 8098
all 8099
all 8100
spec 145 349 315
spec 8101 3841 8102
spec 8081 3895 8103
spec 8067 320 8104
= 3607 3831
imp 8106 95
all 8107
imp 8108 95
+ 3859 0
= 8110 8
imp 8111 95
all 8112
imp 8113 95
= 8056 3625
imp 8115 95
all 8116
imp 8117 95
imp 8114 8118
imp 3623 8119
= 3636 3878
imp 8121 95
all 8122
imp 8123 95
+ 3878 8
= 3642 8125
imp 8126 95
all 8127
imp 8128 95
imp 109 8129
imp 8124 8130
all 8131
+ 8084 0
= 8133 113
imp 8134 95
all 8135
imp 8136 95
+ 8084 20
+ 8138 0
= 8139 136
imp 8140 95
all 8141
imp 8142 95
imp 109 8143
imp 8137 8144
all 8145
all 8146
spec 145 347 315
spec 8147 334 8148
spec 8132 348 8149
spec 8120 3840 8150
= 3670 359
imp 8152 95
all 8153
imp 8154 95
+ 320 0
= 8156 8
imp 8157 95
all 8158
imp 8159 95
= 3619 3688
imp 8161 95
all 8162
imp 8163 95
imp 8160 8164
imp 3686 8165
= 3696 241
imp 8167 95
all 8168
imp 8169 95
+ 241 8
= 3702 8171
imp 8172 95
all 8173
imp 8174 95
imp 109 8175
imp 8170 8176
all 8177
+ 8083 0
= 8179 113
imp 8180 95
all 8181
imp 8182 95
+ 8083 20
+ 8184 0
= 8185 136
imp 8186 95
all 8187
imp 8188 95
imp 109 8189
imp 8183 8190
all 8191
all 8192
spec 145 346 315
spec 8193 221 8194
spec 8178 221 8195
spec 8166 333 8196
= 346 221
= 3682 8
imp 8199 95
all 8200
imp 8201 95
imp 4585 8202
spec 111 346 315
spec 8203 221 8204
= 0 243
refl 221
law 8207
subst 8206 221 346 315 8208
mp 8198 8205 8209
mp 3669 8197 8210
= 221 333
imp 962 8160
spec 111 221 315
spec 8213 333 8214
mp 8212 8215 315
mp 8155 8211 8216
mp 3606 8151 8217
= 28 9
imp 8219 95
all 8220
imp 8221 95
= 114 160
imp 8223 95
all 8224
imp 8225 95
* 160 8
= 8110 8227
imp 8228 95
all 8229
imp 8230 95
imp 3747 8231
imp 8226 8232
= 129 291
imp 8234 95
all 8235
imp 8236 95
* 291 8
= 148 8238
imp 8239 95
all 8240
imp 8241 95
imp 109 8242
imp 8237 8243
all 8244
= 5116 113
imp 8246 95
all 8247
imp 8248 95
* 240 20
+ 8250 0
= 8251 149
imp 8252 95
all 8253
imp 8254 95
imp 109 8255
imp 8249 8256
all 8257
all 8258
spec 158 8 315
spec 8259 185 8260
spec 8245 303 8261
spec 8233 303 8262
imp 220 122
spec 111 8 315
spec 8264 185 8265
mp 186 8266 315
mp 8222 8263 8267
mp 3739 8268 3771
mp 8109 8218 8269
mp 8055 8105 8270
mp 3814 8271 315
mp 3849 8051 8272
mp 3839 3843 8273
intro 8274
mp 3815 3830 8275
mp 3794 3808 8276
s 241
+ 8278 0
= 8279 3784
imp 8280 95
all 8281
imp 8282 95
imp 8283 95
s 760
+ 8285 0
= 8286 8
imp 8287 95
all 8288
imp 8289 95
imp 8290 95
imp 8291 3803
spec 217 320 315
spec 8292 305 8293
+ 367 3784
s 8295
+ 8296 0
= 8297 8295
imp 8298 95
all 8299
imp 8300 95
+ 349 305
spec 173 8302 315
+ 3832 8278
+ 8304 0
= 8305 8295
imp 8306 95
all 8307
imp 8308 95
= 8297 8304
imp 8310 95
all 8311
imp 8312 95
+ 3860 3816
s 8314
+ 8315 0
+ 3855 8285
= 8316 8317
imp 8318 95
all 8319
imp 8320 95
+ 8317 0
= 8322 8
imp 8323 95
all 8324
imp 8325 95
= 8316 8
imp 8327 95
all 8328
imp 8329 95
imp 8326 8330
imp 8321 8331
+ 2118 57
+ 4216 8333
s 8334
+ 8335 0
= 8336 20
imp 8337 95
all 8338
imp 8339 95
= 8336 8
imp 8341 95
all 8342
imp 8343 95
imp 109 8344
imp 8340 8345
all 8346
s 320
+ 3841 8348
s 8302
spec 126 8350 315
spec 8347 8349 8351
spec 8332 8302 8352
+ 8350 1
= 8354 8349
spec 8311 1 315
+ 8296 1
= 8357 0
= 0 8304
= 8304 0
+ 6880 4411
+ 6879 954
= 8362 3911
+ 6886 4416
= 8364 3929
+ 6889 4420
= 8366 3934
imp 8365 8367
imp 2334 8368
+ 6896 4426
= 8370 8
+ 6899 4430
= 8372 473
imp 8371 8373
imp 2334 8374
all 8375
+ 6907 4437
= 8377 8
+ 6910 4441
= 8379 250
imp 8378 8380
imp 2354 8381
all 8382
all 8383
spec 6931 954 6932
spec 8384 303 8385
spec 8376 3911 8386
spec 8369 0 8387
mp 2334 8388 2407
+ 6878 787
= 8390 3910
+ 6885 799
= 8392 3928
+ 6942 804
= 8394 3995
imp 8393 8395
imp 2334 8396
+ 6895 814
= 8398 8
+ 6949 819
= 8400 473
imp 8399 8401
imp 2334 8402
all 8403
+ 6906 828
= 8405 8
+ 6957 831
= 8407 250
imp 8406 8408
imp 2354 8409
all 8410
all 8411
spec 6973 787 6974
spec 8412 303 8413
spec 8404 3910 8414
spec 8397 8 8415
mp 2334 8416 2407
+ 6877 786
= 8418 3909
+ 6884 798
= 8420 3927
+ 6984 869
= 8422 4038
imp 8421 8423
imp 549 8424
+ 6894 813
= 8426 8
+ 6991 879
= 8428 563
imp 8427 8429
imp 549 8430
all 8431
+ 6905 827
= 8433 8
+ 6999 889
= 8435 250
imp 8434 8436
imp 568 8437
all 8438
all 8439
spec 7015 786 7016
spec 8440 57 8441
spec 8432 3909 8442
spec 8425 20 8443
mp 549 8444 617
+ 3132 441
= 8446 3908
+ 3143 460
= 8448 3926
+ 7026 920
= 8450 4079
imp 8449 8451
imp 549 8452
+ 3156 482
= 8454 8
+ 7033 927
= 8456 563
imp 8455 8457
imp 549 8458
all 8459
+ 3951 503
= 8461 8
+ 7041 935
= 8463 250
imp 8462 8464
imp 568 8465
all 8466
all 8467
spec 7057 441 7058
spec 8468 57 8469
spec 8460 3908 8470
spec 8453 113 8471
mp 549 8472 617
+ 3131 440
= 8474 3907
+ 3142 459
= 8476 3925
+ 3266 676
= 8478 4120
imp 8477 8479
imp 858 8480
+ 3155 481
= 8482 8
+ 3274 685
= 8484 563
imp 8483 8485
imp 858 8486
all 8487
+ 3950 502
= 8489 8
+ 4133 695
= 8491 250
imp 8490 8492
imp 876 8493
all 8494
all 8495
spec 7096 440 7097
spec 8496 57 8497
spec 8488 3907 8498
spec 8481 128 8499
mp 858 8500 912
= 4179 3906
+ 3287 709
= 8503 4159
imp 8502 8504
imp 858 8505
= 4179 8
= 8503 563
imp 8507 8508
imp 858 8509
all 8510
= 8503 250
imp 8507 8512
imp 876 8513
all 8514
all 8515
spec 7125 57 7126
spec 8516 57 8517
spec 8511 3906 8518
spec 8506 240 8519
mp 858 8520 912
mp 8502 8521 4188
mp 8475 8501 8522
mp 8447 8473 8523
mp 8419 8445 8524
mp 8391 8417 8525
mp 8363 8389 8526
= 8348 4411
= 8278 0
= 8304 7141
imp 8529 8530
imp 7140 8531
= 8285 0
= 8317 11
imp 8533 8534
imp 7145 8535
all 8536
spec 7157 8348 7158
spec 8537 6880 8538
spec 8532 4411 8539
mp 7138 8540 8002
+ 57 320
+ 57 241
= 8543 0
+ 4587 4586
+ 2785 1236
= 8546 954
+ 4592 4591
= 8548 4416
+ 4596 4595
= 8550 4420
imp 8549 8551
imp 785 8552
+ 4602 4601
= 8554 8
+ 4606 4605
= 8556 807
imp 8555 8557
imp 785 8558
all 8559
+ 4613 4612
= 8561 8
+ 4617 4616
= 8563 250
imp 8562 8564
imp 812 8565
all 8566
all 8567
+ 5779 582
= 8569 250
imp 5778 8570
imp 812 8571
all 8572
all 8573
all 8574
spec 846 2785 847
spec 8575 1236 8576
spec 8568 1 8577
spec 8560 954 8578
spec 8553 0 8579
mp 785 8580 853
+ 999 995
= 8582 787
+ 1015 1011
= 8584 799
+ 1019 1018
= 8586 804
imp 8585 8587
imp 785 8588
+ 1032 1028
= 8590 8
+ 1036 1035
= 8592 807
imp 8591 8593
imp 785 8594
all 8595
+ 2624 1046
= 8597 8
+ 2627 1049
= 8599 250
imp 8598 8600
imp 812 8601
all 8602
all 8603
spec 5825 995 5826
spec 8604 1 8605
spec 8596 787 8606
spec 8589 8 8607
mp 785 8608 853
+ 998 994
= 8610 786
+ 1014 1010
= 8612 798
+ 1076 1075
= 8614 869
imp 8613 8615
imp 785 8616
+ 1031 1027
= 8618 8
+ 1085 1084
= 8620 807
imp 8619 8621
imp 785 8622
all 8623
+ 2623 1045
= 8625 8
+ 2666 1094
= 8627 250
imp 8626 8628
imp 812 8629
all 8630
all 8631
spec 5864 994 5865
spec 8632 1 8633
spec 8624 786 8634
spec 8617 20 8635
mp 785 8636 853
= 2460 460
+ 1121 1120
= 8639 920
imp 8638 8640
imp 785 8641
+ 1130 1129
= 8643 807
imp 2469 8644
imp 785 8645
all 8646
+ 2367 1044
= 8648 8
+ 2703 1139
= 8650 250
imp 8649 8651
imp 812 8652
all 8653
all 8654
spec 5903 993 5904
spec 8655 1 8656
spec 8647 441 8657
spec 8642 113 8658
mp 785 8659 853
= 2501 459
= 2503 676
imp 8661 8662
imp 858 8663
= 2510 563
imp 2509 8665
imp 858 8666
all 8667
+ 2366 1043
= 8669 8
+ 2518 1184
= 8671 250
imp 8670 8672
imp 876 8673
all 8674
all 8675
spec 6830 992 6831
spec 8676 57 8677
spec 8668 440 8678
spec 8664 128 8679
mp 858 8680 912
spec 2535 240 2555
mp 858 8682 912
mp 549 8683 617
mp 2496 8681 8684
mp 2454 8660 8685
mp 8611 8637 8686
mp 8583 8609 8687
mp 8547 8581 8688
= 8543 5978
imp 3804 8690
imp 5976 8691
+ 57 760
= 8693 11
imp 7146 8694
imp 2792 8695
all 8696
spec 2804 320 2805
spec 8697 4587 8698
spec 8692 4586 8699
mp 4781 8700 5202
mp 4782 8701 5177
subst 8544 8545 4411 8689 8702
spec 230 320 315
subst 8529 8542 4411 8703 8704
mp 8528 8541 8705
subst 8360 8361 3912 8527 8706
refl 8349
law 8708
subst 8359 8349 3912 8707 8709
= 8350 3912
= 8296 6600
= 8357 6603
imp 6602 8713
imp 8712 8714
= 8315 8
+ 8315 1
= 8717 11
imp 6602 8718
imp 8716 8719
all 8720
= 8335 8
+ 8335 20
= 8723 11
imp 220 8724
imp 8722 8725
all 8726
all 8727
spec 227 8350 315
spec 8728 1 8729
spec 8721 3912 8730
spec 8715 6335 8731
= 8296 0
+ 57 8302
+ 57 8295
= 8735 0
= 8302 6633
= 8295 0
= 8735 5978
imp 8738 8739
imp 5976 8740
= 8314 0
+ 57 8314
= 8743 11
imp 8742 8744
imp 2792 8745
all 8746
spec 2804 8302 2805
spec 8747 4587 8748
spec 8741 6633 8749
mp 4781 8750 5202
+ 3916 5744
+ 3915 2785
= 8753 6632
+ 3922 4592
= 8755 6641
+ 3931 5750
= 8757 6644
imp 8756 8758
imp 438 8759
+ 3938 4602
= 8761 8
+ 3942 5757
= 8763 473
imp 8762 8764
imp 438 8765
all 8766
+ 3949 4613
= 8768 8
+ 3957 5765
= 8770 250
imp 8769 8771
imp 478 8772
all 8773
all 8774
spec 3982 2785 3983
spec 8775 303 8776
spec 8767 6632 8777
spec 8760 0 8778
mp 438 8779 544
+ 443 999
= 8781 6631
+ 462 1015
= 8783 6640
+ 3993 1019
= 8785 6685
imp 8784 8786
imp 2334 8787
+ 484 1032
= 8789 8
+ 4001 1036
= 8791 473
imp 8790 8792
imp 2334 8793
all 8794
+ 505 2624
= 8796 8
+ 4009 2627
= 8798 250
imp 8797 8799
imp 2354 8800
all 8801
all 8802
spec 4026 999 4027
spec 8803 303 8804
spec 8795 6631 8805
spec 8788 8 8806
mp 2334 8807 2407
+ 442 998
= 8809 6630
+ 461 1014
= 8811 6639
+ 560 1076
= 8813 6724
imp 8812 8814
imp 549 8815
+ 483 1031
= 8817 8
+ 571 1085
= 8819 563
imp 8818 8820
imp 549 8821
all 8822
+ 504 2623
= 8824 8
+ 581 2666
= 8826 250
imp 8825 8827
imp 568 8828
all 8829
all 8830
spec 4067 998 4068
spec 8831 57 8832
spec 8823 6630 8833
spec 8816 20 8834
mp 549 8835 617
+ 441 997
= 8837 6629
+ 460 1013
= 8839 6638
+ 631 1121
= 8841 6763
imp 8840 8842
imp 549 8843
+ 482 1030
= 8845 8
+ 640 1130
= 8847 563
imp 8846 8848
imp 549 8849
all 8850
+ 503 2367
= 8852 8
+ 650 2703
= 8854 250
imp 8853 8855
imp 568 8856
all 8857
all 8858
spec 4108 997 4109
spec 8859 57 8860
spec 8851 6629 8861
spec 8844 113 8862
mp 549 8863 617
+ 440 996
= 8865 6628
+ 459 1012
= 8867 6637
+ 676 1166
= 8869 6802
imp 8868 8870
imp 549 8871
+ 481 1029
= 8873 8
+ 685 1175
= 8875 563
imp 8874 8876
imp 549 8877
all 8878
+ 502 2366
= 8880 8
+ 695 2518
= 8882 250
imp 8881 8883
imp 568 8884
all 8885
all 8886
spec 4149 996 4150
spec 8887 57 8888
spec 8879 6628 8889
spec 8872 128 8890
mp 549 8891 617
+ 709 1199
= 8893 6837
imp 2972 8894
imp 549 8895
= 8893 563
imp 5953 8897
imp 549 8898
all 8899
= 8893 250
imp 5953 8901
imp 568 8902
all 8903
all 8904
spec 733 57 734
spec 8905 57 8906
spec 8900 303 8907
spec 8896 240 8908
mp 549 8909 617
mp 2972 8910 3029
mp 8866 8892 8911
mp 8838 8864 8912
mp 8810 8836 8913
mp 8782 8808 8914
mp 8754 8780 8915
= 8295 4205
imp 5977 8917
imp 4203 8918
= 8314 11
imp 5982 8920
imp 4209 8921
all 8922
spec 4223 305 4224
spec 8923 3916 8924
spec 8919 5744 8925
mp 4201 8926 5739
mp 5974 8927 6325
subst 8738 8752 6633 8916 8928
mp 8737 8751 8929
subst 8736 6634 3912 6861 8930
spec 230 8302 315
subst 8733 8734 3912 8931 8932
mp 8711 8732 8933
mp 6598 8934 8045
subst 8358 6336 3912 6597 8935
subst 8358 3912 8349 8710 8936
mp 8355 8356 8937
intro 8938
mp 8313 8353 8939
+ 3832 0
= 8941 367
imp 8942 95
all 8943
imp 8944 95
+ 3855 0
= 8946 3860
imp 8947 95
all 8948
imp 8949 95
+ 3860 8
= 8322 8951
imp 8952 95
all 8953
imp 8954 95
imp 8290 8955
imp 8950 8956
+ 3880 0
= 8958 4216
imp 8959 95
all 8960
imp 8961 95
+ 7152 0
+ 4216 8
= 8963 8964
imp 8965 95
all 8966
imp 8967 95
imp 109 8968
imp 8962 8969
all 8970
+ 240 240
+ 760 8972
s 128
* 8974 303
+ 8973 8975
+ 8976 0
= 8977 113
imp 8978 95
all 8979
imp 8980 95
+ 8976 20
+ 8982 0
= 8983 136
imp 8984 95
all 8985
imp 8986 95
imp 109 8987
imp 8981 8988
all 8989
all 8990
spec 145 3841 315
spec 8991 349 8992
spec 8971 8348 8993
spec 8957 305 8994
+ 3831 0
= 8996 366
imp 8997 95
all 8998
imp 8999 95
+ 360 0
= 9001 365
imp 9002 95
all 9003
imp 9004 95
+ 384 0
= 9006 762
imp 9007 95
all 9008
imp 9009 95
+ 3854 0
= 9011 8
imp 9012 95
all 9013
imp 9014 95
+ 762 8
= 8946 9016
imp 9017 95
all 9018
imp 9019 95
imp 9015 9020
imp 9010 9021
+ 3878 0
= 9023 3635
imp 9024 95
all 9025
imp 9026 95
+ 7384 0
+ 3635 8
= 9028 9029
imp 9030 95
all 9031
imp 9032 95
imp 109 9033
imp 9027 9034
all 9035
+ 8973 0
= 9037 113
imp 9038 95
all 9039
imp 9040 95
+ 8973 20
+ 9042 0
= 9043 136
imp 9044 95
all 9045
imp 9046 95
imp 109 9047
imp 9041 9048
all 9049
all 9050
spec 145 334 315
spec 9051 347 9052
spec 9036 3840 9053
spec 9022 348 9054
+ 359 0
= 9056 243
imp 9057 95
all 9058
imp 9059 95
= 3670 364
imp 9061 95
all 9062
imp 9063 95
= 8156 761
imp 9065 95
all 9066
imp 9067 95
+ 383 0
= 9069 8
imp 9070 95
all 9071
imp 9072 95
+ 761 8
= 9006 9074
imp 9075 95
all 9076
imp 9077 95
imp 9073 9078
imp 9068 9079
= 3790 3634
imp 9081 95
all 9082
imp 9083 95
+ 7499 0
+ 3634 8
= 9085 9086
imp 9087 95
all 9088
imp 9089 95
imp 109 9090
imp 9084 9091
all 9092
= 3795 113
imp 9094 95
all 9095
imp 9096 95
+ 1249 0
= 9098 136
imp 9099 95
all 9100
imp 9101 95
imp 109 9102
imp 9097 9103
all 9104
all 9105
spec 145 221 315
spec 9106 346 9107
spec 9093 333 9108
spec 9080 221 9109
= 221 346
spec 8213 346 8214
mp 9111 9112 315
mp 9064 9110 9113
= 333 221
imp 2951 9073
spec 111 333 315
spec 9116 221 9117
subst 8206 221 333 315 8208
mp 9115 9118 9119
mp 9060 9114 9120
mp 9005 9055 9121
= 161 113
imp 9123 95
all 9124
imp 9125 95
= 9011 149
imp 9127 95
all 9128
imp 9129 95
imp 3747 9130
imp 9126 9131
* 291 20
+ 9133 0
* 128 8
= 9134 9135
imp 9136 95
all 9137
imp 9138 95
imp 109 9139
imp 296 9140
all 9141
+ 8974 0
= 9143 113
imp 9144 95
all 9145
imp 9146 95
* 8974 20
+ 9148 0
= 9149 149
imp 9150 95
all 9151
imp 9152 95
imp 109 9153
imp 9147 9154
all 9155
all 9156
spec 158 185 315
spec 9157 8 9158
spec 9142 303 9159
spec 9132 303 9160
= 185 8
imp 7822 178
spec 111 185 315
spec 9163 8 9164
= 0 20
refl 8
law 9167
subst 9166 8 185 315 9168
mp 9162 9165 9169
mp 211 9161 9170
mp 3739 9171 3771
mp 9000 9122 9172
mp 8945 8995 9173
mp 8283 9174 315
mp 8309 8940 9175
mp 8301 8303 9176
intro 9177
mp 8284 8294 9178
mp 3789 8277 9179
mp 321 3783 9180
intro 9181
mp 3782 315 9182
intro 9183
gen 9184
mp 188 3778 9185
intro 9186
dne 9187
mp 324 315 9188
intro 9189
gen 9190
mp 301 315 9191
intro 9192
dne 9193
intro 9194
mp 310 315 9195
= 221 298
imp 9197 95
all 9198
imp 9199 95
+ 185 185
= 21 9201
spec 9198 185 315
+ 9 9
+ 9204 0
= 9205 221
imp 9206 95
all 9207
imp 9208 95
= 3655 9204
imp 9210 95
all 9211
imp 9212 95
= 11 243
imp 9214 95
all 9215
imp 9216 95
imp 9217 956
imp 3674 9218
spec 206 21 315
spec 9219 9201 9220
s 9204
+ 9222 0
= 9223 221
imp 9224 95
all 9225
imp 9226 95
imp 9227 95
+ 160 160
s 9229
+ 9230 0
= 9231 8
imp 9232 95
all 9233
imp 9234 95
imp 9235 95
= 11 9229
imp 9237 95
all 9238
imp 9239 95
imp 9236 9240
spec 217 9201 315
spec 9241 21 9242
+ 346 3784
+ 9244 221
s 9245
+ 9246 0
= 9247 9245
imp 9248 95
all 9249
imp 9250 95
+ 399 305
+ 9252 21
spec 173 9253 315
+ 221 320
+ 9255 9222
+ 9256 0
= 9257 9245
imp 9258 95
all 9259
imp 9260 95
= 9247 9256
imp 9262 95
all 9263
imp 9264 95
+ 364 3816
+ 9266 243
s 9267
+ 9268 0
+ 243 241
+ 9270 9230
= 9269 9271
imp 9272 95
all 9273
imp 9274 95
+ 9271 0
= 9276 8
imp 9277 95
all 9278
imp 9279 95
= 9269 8
imp 9281 95
all 9282
imp 9283 95
imp 9280 9284
imp 9275 9285
+ 761 8333
+ 9287 320
s 9288
+ 9289 0
= 9290 20
imp 9291 95
all 9292
imp 9293 95
= 9290 8
imp 9295 95
all 9296
imp 9297 95
imp 109 9298
imp 9294 9299
all 9300
+ 21 243
s 9201
+ 9302 9303
s 9253
spec 126 9305 315
spec 9301 9304 9306
spec 9286 9253 9307
+ 9305 1
= 9309 9304
spec 9263 1 315
+ 9246 1
= 9312 0
+ 417 3906
+ 416 9314
+ 415 9315
+ 414 9316
+ 304 9317
= 0 9256
= 9256 0
+ 415 980
+ 414 9321
+ 54 9322
+ 428 3906
+ 427 9324
+ 232 9325
+ 426 9326
+ 304 9327
+ 9323 9328
+ 9322 9327
= 9330 9317
+ 416 993
+ 415 9332
+ 444 3906
+ 428 9334
+ 427 9335
+ 232 9336
+ 9333 9337
= 9338 3910
+ 54 9333
+ 304 9337
+ 9340 9341
+ 304 3910
= 9342 9343
imp 9339 9344
imp 438 9345
+ 417 1009
+ 416 9347
+ 463 3906
+ 444 9349
+ 428 9350
+ 427 9351
+ 9348 9352
= 9353 8
+ 54 9348
+ 304 9352
+ 9355 9356
= 9357 473
imp 9354 9358
imp 438 9359
all 9360
+ 439 1026
+ 417 9362
+ 485 3906
+ 463 9364
+ 444 9365
+ 428 9366
+ 9363 9367
= 9368 8
+ 54 9363
+ 304 9367
+ 9370 9371
= 9372 250
imp 9369 9373
imp 478 9374
all 9375
all 9376
+ 458 1044
+ 439 9378
+ 9379 113
= 9380 8
+ 54 9379
+ 9382 509
= 9383 250
imp 9381 9384
imp 478 9385
all 9386
all 9387
all 9388
spec 525 9322 538
spec 9389 9327 9390
spec 9377 303 9391
spec 9361 9317 9392
spec 9346 0 9393
mp 438 9394 544
+ 9321 9326
= 9396 9316
+ 9332 9336
= 9398 3909
+ 61 9332
+ 54 9336
+ 9400 9401
+ 61 3909
= 9402 9403
imp 9399 9404
imp 549 9405
+ 9347 9351
= 9407 8
+ 61 9347
+ 54 9351
+ 9409 9410
= 9411 563
imp 9408 9412
imp 549 9413
all 9414
+ 9362 9366
= 9416 8
+ 61 9362
+ 54 9366
+ 9418 9419
= 9420 250
imp 9417 9421
imp 568 9422
all 9423
all 9424
+ 9378 113
= 9426 8
+ 61 9378
+ 9428 582
= 9429 250
imp 9427 9430
imp 568 9431
all 9432
all 9433
all 9434
spec 598 9321 611
spec 9435 9326 9436
spec 9425 57 9437
spec 9415 9316 9438
spec 9406 8 9439
mp 549 9440 617
+ 980 9325
= 9442 9315
+ 993 9335
= 9444 3908
+ 61 993
+ 54 9335
+ 9446 9447
+ 61 3908
= 9448 9449
imp 9445 9450
imp 549 9451
+ 1009 9350
= 9453 8
+ 61 1009
+ 54 9350
+ 9455 9456
= 9457 563
imp 9454 9458
imp 549 9459
all 9460
+ 1026 9365
= 9462 8
+ 61 1026
+ 54 9365
+ 9464 9465
= 9466 250
imp 9463 9467
imp 568 9468
all 9469
all 9470
+ 61 1044
+ 9472 582
= 9473 250
imp 1138 9474
imp 568 9475
all 9476
all 9477
all 9478
spec 598 980 611
spec 9479 9325 9480
spec 9471 57 9481
spec 9461 9315 9482
spec 9452 20 9483
mp 549 9484 617
+ 979 9324
= 9486 9314
+ 992 9334
= 9488 3907
+ 54 9334
+ 1157 9490
+ 61 3907
= 9491 9492
imp 9489 9493
imp 549 9494
+ 1008 9349
= 9496 8
+ 54 9349
+ 1165 9498
= 9499 563
imp 9497 9500
imp 549 9501
all 9502
+ 1025 9364
= 9504 8
+ 54 9364
+ 1174 9506
= 9507 250
imp 9505 9508
imp 568 9509
all 9510
all 9511
spec 1191 9324 1192
spec 9512 57 9513
spec 9503 9314 9514
spec 9495 113 9515
mp 549 9516 617
+ 1 3906
= 9518 3906
+ 54 3906
+ 1198 9520
= 9521 4159
imp 9519 9522
imp 549 9523
= 9518 8
= 9521 563
imp 9525 9526
imp 549 9527
all 9528
= 9521 250
imp 9525 9530
imp 568 9531
all 9532
all 9533
spec 1222 3906 1223
spec 9534 57 9535
spec 9529 3906 9536
spec 9524 128 9537
mp 549 9538 617
spec 6 3906 315
mp 9519 9539 9540
mp 9487 9517 9541
mp 9443 9485 9542
mp 9397 9441 9543
mp 9331 9395 9544
= 9303 9328
= 9302 9323
+ 426 9333
= 9255 9548
= 9222 0
+ 9548 0
= 9256 9551
imp 9550 9552
imp 9549 9553
= 9270 8
= 9230 0
= 9271 11
imp 9556 9557
imp 9555 9558
all 9559
+ 320 760
= 9561 8
+ 9561 20
= 9563 11
imp 220 9564
imp 9562 9565
all 9566
all 9567
spec 227 9302 315
spec 9568 9303 9569
spec 9560 9323 9570
spec 9554 9328 9571
= 9255 0
+ 780 983
+ 779 982
= 9575 9322
+ 789 995
= 9577 9333
+ 793 1002
= 9579 9340
imp 9578 9580
imp 785 9581
+ 801 1011
= 9583 8
+ 805 1018
= 9585 807
imp 9584 9586
imp 785 9587
all 9588
+ 816 1028
= 9590 8
+ 820 1035
= 9592 250
imp 9591 9593
imp 812 9594
all 9595
all 9596
+ 2928 582
= 9598 250
imp 2840 9599
imp 812 9600
all 9601
all 9602
all 9603
spec 846 779 847
spec 9604 982 9605
spec 9597 1 9606
spec 9589 9322 9607
spec 9582 0 9608
mp 785 9609 853
+ 778 981
= 9611 9321
+ 788 994
= 9613 9332
+ 862 1067
= 9615 9400
imp 9614 9616
imp 549 9617
+ 800 1010
= 9619 8
+ 870 1075
= 9621 563
imp 9620 9622
imp 549 9623
all 9624
+ 815 1027
= 9626 8
+ 880 1084
= 9628 250
imp 9627 9629
imp 568 9630
all 9631
all 9632
spec 2877 981 2878
spec 9633 57 9634
spec 9625 9321 9635
spec 9618 8 9636
mp 549 9637 617
+ 430 980
= 9639 980
+ 446 993
= 9641 993
+ 915 1112
= 9643 9446
imp 9642 9644
imp 549 9645
+ 465 1009
= 9647 8
+ 921 1120
= 9649 563
imp 9648 9650
imp 549 9651
all 9652
+ 487 1026
= 9654 8
+ 928 1129
= 9656 250
imp 9655 9657
imp 568 9658
all 9659
all 9660
spec 1864 980 1865
spec 9661 57 9662
spec 9653 980 9663
spec 9646 20 9664
mp 549 9665 617
+ 669 1157
= 9667 1157
imp 3498 9668
imp 858 9669
+ 677 1165
= 9671 563
imp 3504 9672
imp 858 9673
all 9674
+ 686 1174
= 9676 250
imp 3511 9677
imp 876 9678
all 9679
all 9680
+ 1896 890
= 9682 250
imp 1895 9683
imp 876 9684
all 9685
all 9686
all 9687
spec 905 429 906
spec 9688 979 9689
spec 9681 57 9690
spec 9675 979 9691
spec 9670 113 9692
mp 858 9693 912
mp 3496 9694 3558
mp 9640 9666 9695
mp 9612 9638 9696
mp 9576 9610 9697
= 9255 2947
imp 1259 9699
imp 2945 9700
= 9270 11
imp 3804 9702
imp 244 9703
all 9704
spec 2962 243 2963
spec 9705 780 9706
spec 9701 983 9707
mp 952 9708 2081
mp 1235 9709 1667
subst 9573 9574 9323 9698 9710
mp 9547 9572 9711
+ 57 9201
+ 57 9204
= 9714 0
+ 304 3124
+ 988 9716
+ 987 3124
= 9718 9327
+ 999 3134
= 9720 9337
+ 304 3134
+ 1003 9722
= 9723 9341
imp 9721 9724
imp 438 9725
+ 1015 3145
= 9727 8
+ 304 3145
+ 1019 9729
= 9730 473
imp 9728 9731
imp 438 9732
all 9733
+ 1032 3158
= 9735 8
+ 304 3158
+ 1036 9737
= 9738 250
imp 9736 9739
imp 478 9740
all 9741
all 9742
spec 2634 3124 2635
spec 9743 303 9744
spec 9734 9327 9745
spec 9726 0 9746
mp 438 9747 544
+ 986 3123
= 9749 9326
+ 998 3133
= 9751 9336
+ 1068 3197
= 9753 9401
imp 9752 9754
imp 785 9755
+ 1014 3144
= 9757 8
+ 1076 3204
= 9759 807
imp 9758 9760
imp 785 9761
all 9762
+ 1031 3157
= 9764 8
+ 1085 3212
= 9766 250
imp 9765 9767
imp 812 9768
all 9769
all 9770
+ 2666 582
= 9772 250
imp 2665 9773
imp 812 9774
all 9775
all 9776
all 9777
spec 846 986 847
spec 9778 3123 9779
spec 9771 1 9780
spec 9763 9326 9781
spec 9756 8 9782
mp 785 9783 853
+ 985 3122
= 9785 9325
+ 997 3132
= 9787 9335
+ 1113 3228
= 9789 9447
imp 9788 9790
imp 785 9791
+ 1013 3143
= 9793 8
+ 1121 3235
= 9795 807
imp 9794 9796
imp 785 9797
all 9798
+ 1030 3156
= 9800 8
+ 1130 3243
= 9802 250
imp 9801 9803
imp 812 9804
all 9805
all 9806
+ 2703 582
= 9808 250
imp 2478 9809
imp 812 9810
all 9811
all 9812
all 9813
spec 846 985 847
spec 9814 3122 9815
spec 9807 1 9816
spec 9799 9325 9817
spec 9792 20 9818
mp 785 9819 853
+ 984 3121
= 9821 9324
+ 996 3131
= 9823 9334
+ 1158 3259
= 9825 9490
imp 9824 9826
imp 785 9827
+ 1012 3142
= 9829 8
+ 1166 3266
= 9831 807
imp 9830 9832
imp 785 9833
all 9834
+ 1029 3155
= 9836 8
+ 1175 3274
= 9838 250
imp 9837 9839
imp 812 9840
all 9841
all 9842
spec 2746 3121 2747
spec 9843 1 9844
spec 9835 9324 9845
spec 9828 113 9846
mp 785 9847 853
+ 1199 3287
= 9849 9520
imp 4157 9850
imp 785 9851
= 9849 807
imp 4163 9853
imp 785 9854
all 9855
= 9849 250
imp 4163 9857
imp 812 9858
all 9859
all 9860
spec 2772 303 2773
spec 9861 1 9862
spec 9856 3906 9863
spec 9852 128 9864
mp 785 9865 853
mp 4157 9866 4193
mp 9822 9848 9867
mp 9786 9820 9868
mp 9750 9784 9869
mp 9719 9748 9870
= 9201 9716
= 9204 0
= 9714 2788
imp 9873 9874
imp 2786 9875
= 9229 0
+ 57 9229
= 9878 11
imp 9877 9879
imp 2792 9880
all 9881
spec 2804 9201 2805
spec 9882 988 9883
spec 9876 9716 9884
mp 1234 9885 1722
+ 61 987
+ 9887 9887
+ 987 987
= 9889 3124
+ 61 999
+ 9891 9891
= 9892 9722
imp 5794 9893
imp 2972 9894
= 5795 8
+ 61 1015
+ 9897 9897
= 9898 473
imp 9896 9899
imp 2972 9900
all 9901
+ 61 1032
+ 9903 9903
= 9904 250
imp 5802 9905
imp 2986 9906
all 9907
all 9908
+ 61 2624
+ 9910 890
= 9911 250
imp 2626 9912
imp 2986 9913
all 9914
all 9915
all 9916
spec 3014 987 3015
spec 9917 987 9918
spec 9909 303 9919
spec 9902 3124 9920
spec 9895 0 9921
mp 2972 9922 3029
+ 986 986
= 9924 3123
+ 1068 1068
= 9926 3197
imp 5833 9927
imp 785 9928
= 5834 8
= 5836 807
imp 9930 9931
imp 785 9932
all 9933
= 5842 250
imp 5841 9935
imp 812 9936
all 9937
all 9938
spec 9778 986 9779
spec 9939 1 9940
spec 9934 3123 9941
spec 9929 8 9942
mp 785 9943 853
+ 985 985
= 9945 3122
+ 1113 1113
= 9947 3228
imp 5872 9948
imp 785 9949
= 5873 8
= 5875 807
imp 9951 9952
imp 785 9953
all 9954
= 5881 250
imp 5880 9956
imp 812 9957
all 9958
all 9959
spec 9814 985 9815
spec 9960 1 9961
spec 9955 3122 9962
spec 9950 20 9963
mp 785 9964 853
+ 984 984
= 9966 3121
+ 1158 1158
= 9968 3259
imp 5911 9969
imp 785 9970
= 5912 8
= 5914 807
imp 9972 9973
imp 785 9974
all 9975
= 5920 250
imp 5919 9977
imp 812 9978
all 9979
all 9980
spec 2746 984 2747
spec 9981 1 9982
spec 9976 3121 9983
spec 9971 113 9984
mp 785 9985 853
spec 5952 128 5965
mp 785 9987 853
mp 2972 9988 3029
mp 9967 9986 9989
mp 9946 9965 9990
mp 9925 9944 9991
mp 9890 9923 9992
= 185 9887
+ 414 999
= 9 9995
+ 9995 0
= 9204 9997
imp 7822 9998
imp 9996 9999
= 160 8
= 9229 11
imp 7826 10002
imp 10001 10003
all 10004
= 291 8
+ 291 20
= 10007 11
imp 220 10008
imp 10006 10009
all 10010
all 10011
spec 227 185 315
spec 10012 185 10013
spec 10005 9887 10014
spec 10000 9887 10015
+ 988 2087
+ 987 432
= 10018 987
+ 1003 2095
= 10020 9891
imp 7876 10021
imp 858 10022
= 7877 8
+ 1019 2102
= 10025 563
imp 10024 10026
imp 858 10027
all 10028
+ 1036 2111
= 10030 250
imp 7884 10031
imp 876 10032
all 10033
all 10034
+ 2627 890
= 10036 250
imp 2626 10037
imp 876 10038
all 10039
all 10040
all 10041
spec 905 987 906
spec 10042 432 10043
spec 10035 57 10044
spec 10029 987 10045
spec 10023 0 10046
mp 858 10047 912
+ 986 431
= 10049 986
+ 1068 553
= 10051 1068
imp 7904 10052
imp 785 10053
= 7905 8
= 7907 807
imp 10055 10056
imp 785 10057
all 10058
= 7913 250
imp 7912 10060
imp 812 10061
all 10062
all 10063
spec 9778 431 9779
spec 10064 1 10065
spec 10059 986 10066
spec 10054 8 10067
mp 785 10068 853
+ 1113 624
= 10070 1113
imp 2683 10071
imp 785 10072
= 7932 807
imp 2689 10074
imp 785 10075
all 10076
= 7936 250
imp 2696 10078
imp 812 10079
all 10080
all 10081
spec 9814 430 9815
spec 10082 1 10083
spec 10077 985 10084
spec 10073 20 10085
mp 785 10086 853
mp 2681 10087 2780
mp 10050 10069 10088
mp 10019 10048 10089
= 7836 2788
imp 105 10091
imp 2786 10092
spec 2803 988 7986
spec 10093 2087 10094
mp 1234 10095 1722
mp 2265 10096 2316
subst 7837 10017 9887 10090 10097
subst 7822 229 9887 10098 7992
mp 9994 10016 10099
mp 9994 10100 10099
subst 9873 9888 9716 9993 10101
mp 9872 9886 10102
subst 9715 9717 9328 9871 10103
spec 230 9201 315
subst 9550 9713 9328 10104 10105
mp 9546 9712 10106
subst 9320 9329 9318 9545 10107
refl 9304
law 10109
subst 9319 9304 9318 10108 10110
+ 9318 2810
+ 9317 432
= 10113 9317
+ 9343 2816
= 10115 9343
imp 6397 10116
imp 2334 10117
= 6398 8
= 6400 473
imp 10119 10120
imp 2334 10121
all 10122
= 6407 250
imp 6405 10124
imp 2354 10125
all 10126
all 10127
+ 6363 113
= 10129 8
+ 6414 582
= 10131 250
imp 10130 10132
imp 2354 10133
all 10134
all 10135
all 10136
spec 2388 9317 2401
spec 10137 432 10138
spec 10128 303 10139
spec 10123 9317 10140
spec 10118 0 10141
mp 2334 10142 2407
+ 9316 431
= 10144 9316
+ 9403 553
= 10146 9403
imp 6438 10147
imp 549 10148
= 6439 8
= 6441 563
imp 10150 10151
imp 549 10152
all 10153
= 6448 250
imp 6446 10155
imp 568 10156
all 10157
all 10158
+ 6362 113
= 10160 8
+ 6455 582
= 10162 250
imp 10161 10163
imp 568 10164
all 10165
all 10166
all 10167
spec 598 9316 611
spec 10168 431 10169
spec 10159 57 10170
spec 10154 9316 10171
spec 10149 8 10172
mp 549 10173 617
+ 9315 430
= 10175 9315
+ 9449 624
= 10177 9449
imp 6479 10178
imp 549 10179
= 6480 8
= 6482 563
imp 10181 10182
imp 549 10183
all 10184
= 6489 250
imp 6487 10186
imp 568 10187
all 10188
all 10189
+ 6361 113
= 10191 8
+ 6496 582
= 10193 250
imp 10192 10194
imp 568 10195
all 10196
all 10197
all 10198
spec 598 9315 611
spec 10199 430 10200
spec 10190 57 10201
spec 10185 9315 10202
spec 10180 20 10203
mp 549 10204 617
+ 9314 429
= 10206 9314
+ 9492 669
= 10208 9492
imp 6520 10209
imp 549 10210
= 6521 8
= 6523 563
imp 10212 10213
imp 549 10214
all 10215
= 6530 250
imp 6528 10217
imp 568 10218
all 10219
all 10220
+ 6360 113
= 10222 8
+ 6537 582
= 10224 250
imp 10223 10225
imp 568 10226
all 10227
all 10228
all 10229
spec 598 9314 611
spec 10230 429 10231
spec 10221 57 10232
spec 10216 9314 10233
spec 10211 113 10234
mp 549 10235 617
spec 6565 128 6588
mp 549 10237 617
mp 6561 10238 6591
mp 10207 10236 10239
mp 10176 10205 10240
mp 10145 10174 10241
mp 10114 10143 10242
= 1 2810
= 9305 9318
= 9246 3911
+ 3911 0
= 9312 10247
imp 6602 10248
imp 10246 10249
= 9268 8
+ 9268 1
= 10252 11
imp 6602 10253
imp 10251 10254
all 10255
= 9289 8
+ 9289 20
= 10258 11
imp 220 10259
imp 10257 10260
all 10261
all 10262
spec 227 9305 315
spec 10263 1 10264
spec 10256 9318 10265
spec 10250 2810 10266
= 9246 0
+ 57 9253
+ 57 9245
= 10270 0
+ 417 303
+ 416 10272
+ 415 10273
+ 414 10274
+ 304 10275
+ 988 10276
+ 987 10275
= 10278 9317
+ 304 6631
+ 1003 10280
= 10281 9343
imp 6682 10282
imp 438 10283
= 6683 8
= 6686 473
imp 10285 10286
imp 438 10287
all 10288
= 6693 250
imp 6691 10290
imp 478 10291
all 10292
all 10293
spec 2634 10275 2635
spec 10294 303 10295
spec 10289 9317 10296
spec 10284 0 10297
mp 438 10298 544
+ 986 10274
= 10300 9316
+ 61 6630
+ 1068 10302
= 10303 9403
imp 6721 10304
imp 858 10305
= 6722 8
= 6725 563
imp 10307 10308
imp 858 10309
all 10310
= 6732 250
imp 6730 10312
imp 876 10313
all 10314
all 10315
spec 2673 10274 2674
spec 10316 57 10317
spec 10311 9316 10318
spec 10306 8 10319
mp 858 10320 912
+ 985 10273
= 10322 9315
+ 61 6629
+ 1113 10324
= 10325 9449
imp 6760 10326
imp 858 10327
= 6761 8
= 6764 563
imp 10329 10330
imp 858 10331
all 10332
= 6771 250
imp 6769 10334
imp 876 10335
all 10336
all 10337
spec 2710 10273 2711
spec 10338 57 10339
spec 10333 9315 10340
spec 10328 20 10341
mp 858 10342 912
+ 984 10272
= 10344 9314
+ 61 6628
+ 1158 10346
= 10347 9492
imp 6799 10348
imp 858 10349
= 6800 8
= 6803 563
imp 10351 10352
imp 858 10353
all 10354
= 6810 250
imp 6808 10356
imp 876 10357
all 10358
all 10359
spec 2525 10272 2526
spec 10360 57 10361
spec 10355 9314 10362
spec 10350 113 10363
mp 858 10364 912
spec 6841 128 6853
mp 858 10366 912
mp 4157 10367 4193
mp 10345 10365 10368
mp 10323 10343 10369
mp 10301 10321 10370
mp 10279 10299 10371
= 9253 10276
= 9245 0
= 10270 2788
imp 10374 10375
imp 2786 10376
= 9267 0
+ 57 9267
= 10379 11
imp 10378 10380
imp 2792 10381
all 10382
spec 2804 9253 2805
spec 10383 988 10384
spec 10377 10276 10385
mp 1234 10386 1722
+ 232 10273
+ 426 10388
+ 304 10389
+ 10390 780
+ 10389 779
= 10392 10275
+ 427 6629
+ 232 10394
+ 10395 789
= 10396 6631
+ 304 10395
+ 10398 793
= 10399 10280
imp 10397 10400
imp 2334 10401
+ 428 6638
+ 427 10403
+ 10404 801
= 10405 8
+ 304 10404
+ 10407 805
= 10408 473
imp 10406 10409
imp 2334 10410
all 10411
+ 444 6650
+ 428 10413
+ 10414 816
= 10415 8
+ 304 10414
+ 10417 820
= 10418 250
imp 10416 10419
imp 2354 10420
all 10421
all 10422
+ 463 6663
+ 444 10424
+ 10425 113
= 10426 8
+ 304 10425
+ 10428 582
= 10429 250
imp 10427 10430
imp 2354 10431
all 10432
all 10433
all 10434
spec 2388 10389 2401
spec 10435 779 10436
spec 10423 303 10437
spec 10412 10275 10438
spec 10402 0 10439
mp 2334 10440 2407
+ 10388 778
= 10442 10274
+ 10394 788
= 10444 6630
+ 54 10394
+ 10446 862
= 10447 10302
imp 10445 10448
imp 858 10449
+ 10403 800
= 10451 8
+ 54 10403
+ 10453 870
= 10454 563
imp 10452 10455
imp 858 10456
all 10457
+ 10413 815
= 10459 8
+ 54 10413
+ 10461 880
= 10462 250
imp 10460 10463
imp 876 10464
all 10465
all 10466
+ 10424 113
= 10468 8
+ 54 10424
+ 10470 890
= 10471 250
imp 10469 10472
imp 876 10473
all 10474
all 10475
all 10476
spec 905 10388 906
spec 10477 778 10478
spec 10467 57 10479
spec 10458 10274 10480
spec 10450 8 10481
mp 858 10482 912
+ 10273 430
= 10484 10273
+ 6629 446
= 10486 6629
+ 54 6629
+ 10488 915
= 10489 10324
imp 10487 10490
imp 858 10491
+ 6638 465
= 10493 8
+ 54 6638
+ 10495 921
= 10496 563
imp 10494 10497
imp 858 10498
all 10499
+ 6650 487
= 10501 8
+ 54 6650
+ 10503 928
= 10504 250
imp 10502 10505
imp 876 10506
all 10507
all 10508
+ 6663 113
= 10510 8
+ 54 6663
+ 10512 890
= 10513 250
imp 10511 10514
imp 876 10515
all 10516
all 10517
all 10518
spec 905 10273 906
spec 10519 430 10520
spec 10509 57 10521
spec 10500 10273 10522
spec 10492 20 10523
mp 858 10524 912
+ 10272 429
= 10526 10272
+ 6628 445
= 10528 6628
+ 10346 669
= 10530 10346
imp 10529 10531
imp 549 10532
+ 6637 464
= 10534 8
+ 6802 677
= 10536 563
imp 10535 10537
imp 549 10538
all 10539
+ 6649 486
= 10541 8
+ 6809 686
= 10543 250
imp 10542 10544
imp 568 10545
all 10546
all 10547
+ 6662 113
= 10549 8
+ 6817 582
= 10551 250
imp 10550 10552
imp 568 10553
all 10554
all 10555
all 10556
spec 598 10272 611
spec 10557 429 10558
spec 10548 57 10559
spec 10540 10272 10560
spec 10533 113 10561
mp 549 10562 617
+ 6837 710
= 10564 6837
imp 2334 10565
imp 549 10566
= 10564 563
imp 7107 10568
imp 549 10569
all 10570
= 10564 250
imp 7107 10572
imp 568 10573
all 10574
all 10575
+ 6837 582
= 10577 250
imp 7118 10578
imp 568 10579
all 10580
all 10581
all 10582
spec 598 303 611
spec 10583 1 10584
spec 10576 57 10585
spec 10571 303 10586
spec 10567 128 10587
mp 549 10588 617
mp 2334 10589 2407
mp 10527 10563 10590
mp 10485 10525 10591
mp 10443 10483 10592
mp 10393 10441 10593
= 9252 10390
+ 2085 10395
= 9244 10596
+ 10596 0
= 9245 10598
imp 956 10599
imp 10597 10600
= 9266 8
= 9267 11
imp 962 10603
imp 10602 10604
all 10605
= 9287 8
+ 9287 20
= 10608 11
imp 220 10609
imp 10607 10610
all 10611
all 10612
spec 227 9252 315
spec 10613 21 10614
spec 10606 10390 10615
spec 10601 780 10616
= 9244 0
+ 304 987
+ 777 10619
+ 776 987
= 10621 10389
+ 787 999
= 10623 10395
+ 304 999
+ 792 10625
= 10626 10398
imp 10624 10627
imp 438 10628
+ 799 1015
= 10630 8
+ 304 1015
+ 804 10632
= 10633 473
imp 10631 10634
imp 438 10635
all 10636
+ 814 1032
= 10638 8
+ 304 1032
+ 819 10640
= 10641 250
imp 10639 10642
imp 478 10643
all 10644
all 10645
+ 831 509
= 10647 250
imp 830 10648
imp 478 10649
all 10650
all 10651
all 10652
spec 525 776 538
spec 10653 987 10654
spec 10646 303 10655
spec 10637 10389 10656
spec 10629 0 10657
mp 438 10658 544
+ 775 986
= 10660 10388
+ 786 998
= 10662 10394
+ 861 1068
= 10664 10446
imp 10663 10665
imp 785 10666
+ 798 1014
= 10668 8
+ 869 1076
= 10670 807
imp 10669 10671
imp 785 10672
all 10673
+ 813 1031
= 10675 8
+ 879 1085
= 10677 250
imp 10676 10678
imp 812 10679
all 10680
all 10681
+ 889 582
= 10683 250
imp 888 10684
imp 812 10685
all 10686
all 10687
all 10688
spec 846 775 847
spec 10689 986 10690
spec 10682 1 10691
spec 10674 10388 10692
spec 10667 8 10693
mp 785 10694 853
+ 419 985
= 10696 10273
+ 914 1113
= 10698 10488
imp 8838 10699
imp 785 10700
= 8839 8
+ 920 1121
= 10703 807
imp 10702 10704
imp 785 10705
all 10706
+ 927 1130
= 10708 250
imp 8846 10709
imp 812 10710
all 10711
all 10712
+ 935 582
= 10714 250
imp 649 10715
imp 812 10716
all 10717
all 10718
all 10719
spec 846 419 847
spec 10720 985 10721
spec 10713 1 10722
spec 10707 10273 10723
spec 10701 20 10724
mp 785 10725 853
+ 418 984
= 10727 10272
+ 668 1158
= 10729 10346
imp 8866 10730
imp 549 10731
= 8867 8
= 8869 563
imp 10733 10734
imp 549 10735
all 10736
= 8875 250
imp 8874 10738
imp 568 10739
all 10740
all 10741
spec 702 984 703
spec 10742 57 10743
spec 10737 10272 10744
spec 10732 113 10745
mp 549 10746 617
spec 8896 128 8908
mp 549 10748 617
mp 2972 10749 3029
mp 10728 10747 10750
mp 10697 10726 10751
mp 10661 10695 10752
mp 10622 10659 10753
= 305 10619
= 9244 957
imp 5977 10756
imp 955 10757
= 9266 11
imp 5982 10759
imp 961 10760
all 10761
spec 973 305 974
spec 10762 777 10763
spec 10758 10619 10764
mp 953 10765 1724
+ 433 988
+ 432 987
= 10768 987
+ 452 1003
= 10770 10625
imp 6044 10771
imp 2334 10772
= 6045 8
+ 471 1019
= 10775 473
imp 10774 10776
imp 2334 10777
all 10778
+ 493 1036
= 10780 250
imp 6052 10781
imp 2354 10782
all 10783
all 10784
+ 4295 582
= 10786 250
imp 2998 10787
imp 2354 10788
all 10789
all 10790
all 10791
spec 2388 432 2401
spec 10792 987 10793
spec 10785 303 10794
spec 10779 987 10795
spec 10773 0 10796
mp 2334 10797 2407
+ 431 986
= 10799 986
+ 553 1068
= 10801 1068
imp 6084 10802
imp 785 10803
= 6085 8
= 6087 807
imp 10805 10806
imp 785 10807
all 10808
= 6093 250
imp 6092 10810
imp 812 10811
all 10812
all 10813
spec 3063 986 3064
spec 10814 1 10815
spec 10809 986 10816
spec 10804 8 10817
mp 785 10818 853
+ 430 985
= 10820 985
+ 624 1113
= 10822 1113
imp 6123 10823
imp 785 10824
= 6124 8
= 6126 807
imp 10826 10827
imp 785 10828
all 10829
= 6132 250
imp 6131 10831
imp 812 10832
all 10833
all 10834
spec 3092 985 3093
spec 10835 1 10836
spec 10830 985 10837
spec 10825 20 10838
mp 785 10839 853
+ 429 984
= 10841 984
+ 669 1158
= 10843 1158
imp 6160 10844
imp 785 10845
= 6161 8
= 6163 807
imp 10847 10848
imp 785 10849
all 10850
= 6169 250
imp 6168 10852
imp 812 10853
all 10854
all 10855
spec 1903 984 1904
spec 10856 1 10857
spec 10851 984 10858
spec 10846 113 10859
mp 785 10860 853
spec 6190 128 6202
mp 785 10862 853
mp 858 10863 912
mp 10842 10861 10864
mp 10821 10840 10865
mp 10800 10819 10866
mp 10769 10798 10867
= 304 433
= 2085 4230
+ 4230 0
= 3784 10871
imp 1238 10872
imp 10870 10873
spec 6222 433 6230
spec 10874 988 10875
mp 10869 10876 2318
mp 1234 10877 1722
subst 5977 10767 10619 10868 10878
mp 10755 10766 10879
subst 10618 10620 10390 10754 10880
mp 10595 10617 10881
mp 952 10882 2081
subst 10374 10391 10276 10594 10883
mp 10373 10387 10884
subst 10271 10277 9318 10372 10885
spec 230 9253 315
subst 10268 10269 9318 10886 10887
mp 10245 10267 10888
= 1 432
spec 8013 432 8014
= 1 431
spec 8018 431 8019
= 1 430
spec 8023 430 8024
= 1 429
spec 8028 429 8029
spec 8033 1 8034
mp 3314 10898 3334
mp 10896 10897 10899
mp 10894 10895 10900
mp 10892 10893 10901
mp 10890 10891 10902
mp 10244 10889 10903
subst 9313 10112 9318 10243 10904
subst 9313 9318 9304 10111 10905
mp 9310 9311 10906
intro 10907
mp 9265 9308 10908
+ 9255 0
= 10910 9244
imp 10911 95
all 10912
imp 10913 95
+ 9270 0
= 10915 9266
imp 10916 95
all 10917
imp 10918 95
+ 9266 8
= 9276 10920
imp 10921 95
all 10922
imp 10923 95
imp 9235 10924
imp 10919 10925
+ 9561 0
= 10927 9287
imp 10928 95
all 10929
imp 10930 95
+ 9563 0
+ 9287 8
= 10932 10933
imp 10934 95
all 10935
imp 10936 95
imp 109 10937
imp 10931 10938
all 10939
+ 241 3633
+ 10941 0
= 10942 113
imp 10943 95
all 10944
imp 10945 95
+ 10941 20
+ 10947 0
= 10948 136
imp 10949 95
all 10950
imp 10951 95
imp 109 10952
imp 10946 10953
all 10954
all 10955
spec 145 9302 315
spec 10956 9252 10957
spec 10940 9303 10958
spec 10926 21 10959
= 8156 3784
imp 10961 95
all 10962
imp 10963 95
= 3655 346
imp 10965 95
all 10966
imp 10967 95
= 3790 8
imp 10969 95
all 10970
imp 10971 95
+ 364 8
= 10915 10973
imp 10974 95
all 10975
imp 10976 95
imp 10972 10977
imp 9064 10978
+ 2957 0
= 10980 9074
imp 10981 95
all 10982
imp 10983 95
imp 109 10984
imp 9068 10985
all 10986
= 3790 113
imp 10988 95
all 10989
imp 10990 95
= 9085 136
imp 10992 95
all 10993
imp 10994 95
imp 109 10995
imp 10991 10996
all 10997
all 10998
spec 145 21 315
spec 10999 399 11000
spec 10987 243 11001
spec 10979 305 11002
= 21 399
spec 3729 399 3730
mp 11004 11005 315
mp 10968 11003 11006
imp 1259 10972
spec 111 243 315
spec 11008 305 11009
mp 306 11010 315
mp 10964 11007 11011
mp 10914 10960 11012
mp 9227 11013 315
mp 9261 10909 11014
mp 9251 9254 11015
intro 11016
mp 9228 9243 11017
mp 9213 9221 11018
s 221
+ 11020 0
= 11021 9204
imp 11022 95
all 11023
imp 11024 95
imp 11025 95
s 243
+ 11027 0
= 11028 8
imp 11029 95
all 11030
imp 11031 95
imp 11032 95
imp 11033 9217
spec 217 21 315
spec 11034 9201 11035
+ 9255 9204
s 11037
+ 11038 0
= 11039 11037
imp 11040 95
all 11041
imp 11042 95
+ 9302 9201
spec 173 11044 315
+ 9244 11020
+ 11046 0
= 11047 11037
imp 11048 95
all 11049
imp 11050 95
= 11039 11046
imp 11052 95
all 11053
imp 11054 95
+ 9270 9229
s 11056
+ 11057 0
+ 9266 11027
= 11058 11059
imp 11060 95
all 11061
imp 11062 95
+ 11059 0
= 11064 8
imp 11065 95
all 11066
imp 11067 95
= 11058 8
imp 11069 95
all 11070
imp 11071 95
imp 11068 11072
imp 11063 11073
+ 291 291
+ 9561 11075
s 11076
+ 11077 0
= 11078 20
imp 11079 95
all 11080
imp 11081 95
= 11078 8
imp 11083 95
all 11084
imp 11085 95
imp 109 11086
imp 11082 11087
all 11088
s 21
+ 9252 11090
s 11044
spec 126 11092 315
spec 11089 11091 11093
spec 11074 11044 11094
+ 11092 1
= 11096 11091
spec 11053 1 315
+ 11038 1
= 11099 0
= 0 11046
= 11046 0
+ 54 2328
+ 10390 11103
+ 10389 2328
= 11105 9317
+ 10395 2336
= 11107 3910
+ 54 2336
+ 10398 11109
= 11110 9343
imp 11108 11111
imp 2334 11112
+ 10404 2345
= 11114 8
+ 54 2345
+ 10407 11116
= 11117 473
imp 11115 11118
imp 2334 11119
all 11120
+ 10414 2356
= 11122 8
+ 54 2356
+ 10417 11124
= 11125 250
imp 11123 11126
imp 2354 11127
all 11128
all 11129
spec 10435 2328 10436
spec 11130 303 11131
spec 11121 9317 11132
spec 11113 0 11133
mp 2334 11134 2407
+ 10388 2327
= 11136 9316
+ 10394 2335
= 11138 3909
+ 10446 2413
= 11140 9403
imp 11139 11141
imp 858 11142
+ 10403 2344
= 11144 8
+ 10453 2420
= 11146 563
imp 11145 11147
imp 858 11148
all 11149
+ 10413 2355
= 11151 8
+ 10461 2428
= 11153 250
imp 11152 11154
imp 876 11155
all 11156
all 11157
spec 10477 2327 10478
spec 11158 57 11159
spec 11150 9316 11160
spec 11143 8 11161
mp 858 11162 912
+ 10273 985
= 11164 9315
+ 6629 997
= 11166 3908
+ 10488 2455
= 11168 9449
imp 11167 11169
imp 858 11170
+ 6638 1013
= 11172 8
+ 10495 2462
= 11174 563
imp 11173 11175
imp 858 11176
all 11177
+ 6650 1030
= 11179 8
+ 10503 2470
= 11181 250
imp 11180 11182
imp 876 11183
all 11184
all 11185
spec 10519 985 10520
spec 11186 57 11187
spec 11178 9315 11188
spec 11171 20 11189
mp 858 11190 912
+ 10272 984
= 11192 9314
+ 6628 996
= 11194 3907
+ 10346 1158
= 11196 9492
imp 11195 11197
imp 549 11198
+ 6637 1012
= 11200 8
+ 6802 1166
= 11202 563
imp 11201 11203
imp 549 11204
all 11205
+ 6649 1029
= 11207 8
+ 6809 1175
= 11209 250
imp 11208 11210
imp 568 11211
all 11212
all 11213
spec 10557 984 10558
spec 11214 57 11215
spec 11206 9314 11216
spec 11199 113 11217
mp 549 11218 617
+ 6837 1199
= 11220 4159
imp 8502 11221
imp 549 11222
= 11220 563
imp 8507 11224
imp 549 11225
all 11226
= 11220 250
imp 8507 11228
imp 568 11229
all 11230
all 11231
spec 10583 57 10584
spec 11232 57 11233
spec 11227 3906 11234
spec 11223 128 11235
mp 549 11236 617
mp 8502 11237 4188
mp 11193 11219 11238
mp 11165 11191 11239
mp 11137 11163 11240
mp 11106 11135 11241
= 11090 11103
= 11020 0
= 11046 10598
imp 11244 11245
imp 10597 11246
= 11027 0
= 11059 11
imp 11248 11249
imp 10602 11250
all 11251
spec 10613 11090 10614
spec 11252 10390 11253
spec 11247 11103 11254
mp 10595 11255 10881
+ 57 21
+ 57 221
= 11258 0
+ 988 780
+ 1003 793
= 11261 11109
imp 2600 11262
imp 785 11263
+ 1019 805
= 11265 807
imp 2607 11266
imp 785 11267
all 11268
+ 1036 820
= 11270 250
imp 2615 11271
imp 812 11272
all 11273
all 11274
+ 2627 582
= 11276 250
imp 2626 11277
imp 812 11278
all 11279
all 11280
all 11281
spec 846 987 847
spec 11282 779 11283
spec 11275 1 11284
spec 11269 2328 11285
spec 11264 0 11286
mp 785 11287 853
mp 2598 11288 2782
= 11258 2788
imp 956 11290
imp 2786 11291
+ 57 243
= 11293 11
imp 962 11294
imp 2792 11295
all 11296
spec 2804 21 2805
spec 11297 988 11298
spec 11292 780 11299
mp 1234 11300 1722
mp 952 11301 2081
subst 11259 11260 11103 11289 11302
spec 230 21 315
subst 11244 11257 11103 11303 11304
mp 11243 11256 11305
subst 11102 11104 9318 11242 11306
refl 11091
law 11308
subst 11101 11091 9318 11307 11309
= 11092 9318
= 11038 3911
= 11099 10247
imp 6602 11313
imp 11312 11314
= 11057 8
+ 11057 1
= 11317 11
imp 6602 11318
imp 11316 11319
all 11320
= 11077 8
+ 11077 20
= 11323 11
imp 220 11324
imp 11322 11325
all 11326
all 11327
spec 227 11092 315
spec 11328 1 11329
spec 11321 9318 11330
spec 11315 2810 11331
= 11038 0
+ 57 11044
+ 57 11037
= 11335 0
= 11044 10276
= 11037 0
= 11335 2788
imp 11338 11339
imp 2786 11340
= 11056 0
+ 57 11056
= 11343 11
imp 11342 11344
imp 2792 11345
all 11346
spec 2804 11044 2805
spec 11347 988 11348
spec 11341 10276 11349
mp 1234 11350 1722
+ 9323 9716
+ 9322 3124
= 11353 10275
+ 9333 3134
= 11355 6631
+ 9340 9722
= 11357 10280
imp 11356 11358
imp 438 11359
+ 9348 3145
= 11361 8
+ 9355 9729
= 11363 473
imp 11362 11364
imp 438 11365
all 11366
+ 9363 3158
= 11368 8
+ 9370 9737
= 11370 250
imp 11369 11371
imp 478 11372
all 11373
all 11374
spec 9389 3124 9390
spec 11375 303 11376
spec 11367 10275 11377
spec 11360 0 11378
mp 438 11379 544
+ 9321 3123
= 11381 10274
+ 9332 3133
= 11383 6630
+ 9400 3197
= 11385 10302
imp 11384 11386
imp 549 11387
+ 9347 3144
= 11389 8
+ 9409 3204
= 11391 563
imp 11390 11392
imp 549 11393
all 11394
+ 9362 3157
= 11396 8
+ 9418 3212
= 11398 250
imp 11397 11399
imp 568 11400
all 11401
all 11402
spec 9435 3123 9436
spec 11403 57 11404
spec 11395 10274 11405
spec 11388 8 11406
mp 549 11407 617
+ 980 3122
= 11409 10273
+ 993 3132
= 11411 6629
+ 9446 3228
= 11413 10324
imp 11412 11414
imp 549 11415
+ 1009 3143
= 11417 8
+ 9455 3235
= 11419 563
imp 11418 11420
imp 549 11421
all 11422
+ 1026 3156
= 11424 8
+ 9464 3243
= 11426 250
imp 11425 11427
imp 568 11428
all 11429
all 11430
spec 9479 3122 9480
spec 11431 57 11432
spec 11423 10273 11433
spec 11416 20 11434
mp 549 11435 617
+ 979 3121
= 11437 10272
+ 992 3131
= 11439 6628
+ 1157 3259
= 11441 10346
imp 11440 11442
imp 549 11443
+ 1008 3142
= 11445 8
+ 1165 3266
= 11447 563
imp 11446 11448
imp 549 11449
all 11450
+ 1025 3155
= 11452 8
+ 1174 3274
= 11454 250
imp 11453 11455
imp 568 11456
all 11457
all 11458
spec 1191 3121 1192
spec 11459 57 11460
spec 11451 10272 11461
spec 11444 113 11462
mp 549 11463 617
+ 1198 3287
= 11465 6837
imp 438 11466
imp 549 11467
= 11465 563
imp 7348 11469
imp 549 11470
all 11471
= 11465 250
imp 7348 11473
imp 568 11474
all 11475
all 11476
spec 1222 303 1223
spec 11477 57 11478
spec 11472 303 11479
spec 11468 128 11480
mp 549 11481 617
mp 438 11482 544
mp 11438 11464 11483
mp 11410 11436 11484
mp 11382 11408 11485
mp 11354 11380 11486
= 11037 9551
imp 9873 11488
imp 9549 11489
= 11056 11
imp 9877 11491
imp 9555 11492
all 11493
spec 9568 9201 9569
spec 11494 9323 11495
spec 11490 9716 11496
mp 9547 11497 9711
mp 9872 11498 10102
subst 11338 11352 10276 11487 11499
mp 11337 11351 11500
subst 11336 10277 9318 10372 11501
spec 230 11044 315
subst 11333 11334 9318 11502 11503
mp 11311 11332 11504
mp 10244 11505 10903
subst 11100 10112 9318 10243 11506
subst 11100 9318 11091 11310 11507
mp 11097 11098 11508
intro 11509
mp 11055 11095 11510
+ 9244 0
= 11512 9255
imp 11513 95
all 11514
imp 11515 95
+ 9266 0
= 11517 9270
imp 11518 95
all 11519
imp 11520 95
+ 9270 8
= 11064 11522
imp 11523 95
all 11524
imp 11525 95
imp 11032 11526
imp 11521 11527
+ 9287 0
= 11529 9561
imp 11530 95
all 11531
imp 11532 95
+ 10608 0
+ 9561 8
= 11534 11535
imp 11536 95
all 11537
imp 11538 95
imp 109 11539
imp 11533 11540
all 11541
+ 2127 57
+ 3634 11543
+ 11544 0
= 11545 113
imp 11546 95
all 11547
imp 11548 95
+ 11544 20
+ 11550 0
= 11551 136
imp 11552 95
all 11553
imp 11554 95
imp 109 11555
imp 11549 11556
all 11557
all 11558
spec 145 9252 315
spec 11559 9302 11560
spec 11542 11090 11561
spec 11528 9201 11562
= 3785 320
imp 11564 95
all 11565
imp 11566 95
+ 3816 0
= 11568 8
imp 11569 95
all 11570
imp 11571 95
= 11517 3675
imp 11573 95
all 11574
imp 11575 95
imp 11572 11576
imp 3669 11577
spec 3695 305 3712
spec 11578 243 11579
mp 3664 11580 3727
= 305 243
imp 5977 11572
spec 111 305 315
spec 11583 243 11584
= 0 320
refl 243
law 11587
subst 11586 243 305 315 11588
mp 11582 11585 11589
mp 11567 11581 11590
mp 11516 11563 11591
mp 11025 11592 315
mp 11051 11511 11593
mp 11043 11045 11594
intro 11595
mp 11026 11036 11596
mp 9209 11019 11597
mp 9202 9203 11598
intro 11599
mp 9200 315 11600
intro 11601
gen 11602
mp 308 315 11603
intro 11604
dne 11605
intro 11606
mp 311 9196 11607
intro 11608
intro 11609
+ 399 0
= 11611 21
imp 11612 95
all 11613
imp 11614 95
= 22 399
imp 11616 95
all 11617
imp 11618 95
= 3655 8
imp 11620 95
all 11621
imp 11622 95
= 11 221
imp 11624 95
all 11625
imp 11626 95
= 21 0
imp 11627 11628
imp 11623 11629
spec 206 11 315
spec 11630 318 11631
s 399
+ 11633 0
= 11634 21
imp 11635 95
all 11636
imp 11637 95
imp 11638 95
s 346
+ 11640 0
= 11641 8
imp 11642 95
all 11643
imp 11644 95
imp 11645 95
= 11 346
imp 11647 95
all 11648
imp 11649 95
imp 11646 11650
spec 217 318 315
spec 11651 11 11652
+ 291 128
+ 11654 21
s 11655
+ 11656 0
= 11657 11655
imp 11658 95
all 11659
imp 11660 95
+ 160 113
+ 11662 11
spec 173 11663 315
+ 21 11633
+ 11665 0
= 11666 11655
imp 11667 95
all 11668
imp 11669 95
= 11657 11665
imp 11671 95
all 11672
imp 11673 95
+ 8974 240
+ 11675 221
s 11676
+ 11677 0
+ 221 11640
= 11678 11679
imp 11680 95
all 11681
imp 11682 95
+ 11679 0
= 11684 8
imp 11685 95
all 11686
imp 11687 95
= 11678 8
imp 11689 95
all 11690
imp 11691 95
imp 11688 11692
imp 11683 11693
s 240
+ 11695 239
+ 11696 243
s 11697
+ 11698 0
= 11699 20
imp 11700 95
all 11701
imp 11702 95
= 11699 8
imp 11704 95
all 11705
imp 11706 95
imp 109 11707
imp 11703 11708
all 11709
s 318
+ 11 11711
s 11663
spec 126 11713 315
spec 11710 11712 11714
spec 11694 11663 11715
+ 11713 1
= 11717 11712
spec 11672 1 315
+ 11656 1
= 11720 0
+ 416 303
+ 415 11722
+ 414 11723
+ 61 11724
= 0 11665
= 11665 0
+ 427 1
+ 232 11728
+ 414 11729
+ 61 11730
+ 426 11723
+ 54 11732
+ 11731 11733
+ 11730 11732
= 11735 11724
+ 778 10388
= 11737 10274
+ 61 778
+ 54 10388
+ 11739 11740
+ 61 10274
= 11741 11742
imp 11738 11743
imp 549 11744
+ 788 10394
= 11746 8
+ 862 10446
= 11748 563
imp 11747 11749
imp 549 11750
all 11751
+ 800 10403
= 11753 8
+ 870 10453
= 11755 250
imp 11754 11756
imp 568 11757
all 11758
all 11759
+ 815 113
= 11761 8
+ 880 582
= 11763 250
imp 11762 11764
imp 568 11765
all 11766
all 11767
all 11768
spec 598 11730 611
spec 11769 11732 11770
spec 11760 57 11771
spec 11752 11724 11772
spec 11745 0 11773
mp 549 11774 617
+ 11729 11723
= 11776 11723
+ 430 10273
= 11778 10273
+ 61 430
+ 54 10273
+ 11780 11781
+ 61 10273
= 11782 11783
imp 11779 11784
imp 549 11785
+ 446 6629
= 11787 8
+ 915 10488
= 11789 563
imp 11788 11790
imp 549 11791
all 11792
+ 465 6638
= 11794 8
+ 921 10495
= 11796 250
imp 11795 11797
imp 568 11798
all 11799
all 11800
+ 487 113
= 11802 8
+ 928 582
= 11804 250
imp 11803 11805
imp 568 11806
all 11807
all 11808
all 11809
spec 598 11729 611
spec 11810 11723 11811
spec 11801 57 11812
spec 11793 11723 11813
spec 11786 8 11814
mp 549 11815 617
+ 11728 11722
= 11817 11722
+ 429 10272
= 11819 10272
+ 54 429
+ 61 10272
+ 11821 11822
= 11823 11822
imp 11820 11824
imp 858 11825
+ 445 6628
= 11827 8
+ 669 10346
= 11829 563
imp 11828 11830
imp 858 11831
all 11832
+ 464 6637
= 11834 8
+ 677 6802
= 11836 250
imp 11835 11837
imp 876 11838
all 11839
all 11840
+ 486 113
= 11842 8
+ 686 890
= 11844 250
imp 11843 11845
imp 876 11846
all 11847
all 11848
all 11849
spec 905 11728 906
spec 11850 11722 11851
spec 11841 57 11852
spec 11833 11722 11853
spec 11826 20 11854
mp 858 11855 912
+ 710 6837
= 11857 6837
imp 438 11858
imp 858 11859
= 11857 563
imp 7348 11861
imp 858 11862
all 11863
= 11857 250
imp 7348 11865
imp 876 11866
all 11867
all 11868
spec 3551 303 3552
spec 11869 57 11870
spec 11864 303 11871
spec 11860 113 11872
mp 858 11873 912
mp 438 11874 544
mp 11818 11856 11875
mp 11777 11816 11876
mp 11736 11775 11877
= 11711 11733
= 11 11731
= 21 779
= 11633 0
+ 779 0
= 11665 11883
imp 11882 11884
imp 11881 11885
= 221 8
= 11640 0
= 11679 11
imp 11888 11889
imp 11887 11890
all 11891
+ 243 20
= 11893 11
imp 220 11894
imp 244 11895
all 11896
all 11897
spec 227 11 315
spec 11898 11711 11899
spec 11892 11731 11900
spec 11886 11733 11901
+ 54 11730
+ 426 11729
+ 61 11904
+ 11903 11905
+ 11730 11904
= 11907 11730
+ 54 778
+ 61 431
+ 11909 11910
= 11911 11739
imp 1788 11912
imp 858 11913
= 1789 8
= 1793 563
imp 11915 11916
imp 858 11917
all 11918
= 1801 250
imp 1798 11920
imp 876 11921
all 11922
all 11923
+ 1808 890
= 11925 250
imp 11762 11926
imp 876 11927
all 11928
all 11929
all 11930
spec 905 11730 906
spec 11931 11904 11932
spec 11924 57 11933
spec 11919 11730 11934
spec 11914 0 11935
mp 858 11936 912
+ 11729 11729
= 11938 11729
+ 54 430
+ 11780 11940
= 11941 11780
imp 1833 11942
imp 549 11943
= 1834 8
= 1836 563
imp 11945 11946
imp 549 11947
all 11948
= 1842 250
imp 1841 11950
imp 568 11951
all 11952
all 11953
spec 11810 11729 11811
spec 11954 57 11955
spec 11949 11729 11956
spec 11944 8 11957
mp 549 11958 617
+ 11728 11728
= 11960 11728
+ 11821 11821
= 11962 11821
imp 1872 11963
imp 785 11964
= 1873 8
= 1875 807
imp 11966 11967
imp 785 11968
all 11969
= 1881 250
imp 1880 11971
imp 812 11972
all 11973
all 11974
+ 686 582
= 11976 250
imp 11843 11977
imp 812 11978
all 11979
all 11980
all 11981
spec 846 11728 847
spec 11982 11728 11983
spec 11975 1 11984
spec 11970 11728 11985
spec 11965 20 11986
mp 785 11987 853
spec 1913 113 1933
mp 785 11989 853
mp 785 11990 853
mp 11961 11988 11991
mp 11939 11959 11992
mp 11908 11937 11993
= 0 11905
= 8 11903
= 20 1726
+ 1726 0
= 21 11998
imp 105 11999
imp 11997 12000
spec 7637 0 7638
spec 225 11903 12002
spec 12001 11905 12003
= 0 1726
= 1726 0
+ 1 11730
= 1974 5
= 778 0
+ 8 11729
= 1981 28
= 430 0
+ 1 11728
= 1985 5
= 429 0
= 429 2
refl 11728
law 12017
subst 12016 427 1 1552 12018
subst 12015 784 1 1617 12019
refl 12013
law 12021
subst 12014 11728 1 12020 12022
+ 0 429
= 430 12024
refl 11729
law 12026
subst 12025 232 1 1563 12027
subst 12012 12013 784 12023 12028
subst 12012 784 1 1617 12029
refl 12010
law 12031
subst 12011 11729 1 12030 12032
+ 0 430
= 778 12034
refl 11730
law 12036
subst 12035 414 8 2063 12037
subst 12009 12010 2039 12033 12038
subst 12009 2039 8 2041 12039
refl 12007
law 12041
subst 12008 11730 8 12040 12042
+ 0 778
= 1726 12044
refl 11903
law 12046
subst 12045 54 1 1585 12047
subst 12006 12007 2033 12043 12048
subst 12006 2033 8 2034 12049
subst 12005 11903 8 12050 12047
mp 11996 12004 12051
= 0 1728
= 1728 0
+ 0 11904
= 2042 11
= 431 0
+ 1 11729
= 2046 5
refl 12058
law 12060
subst 12059 11729 1 12030 12061
= 431 12034
refl 11904
law 12064
subst 12063 426 1 1574 12065
subst 12057 12058 784 12062 12066
subst 12057 784 1 1617 12067
refl 12055
law 12069
subst 12056 11904 1 12068 12070
+ 0 431
= 1728 12072
refl 11905
law 12074
subst 12073 61 0 2310 12075
subst 12054 12055 2 12071 12076
subst 12054 2 0 2288 12077
subst 12053 11905 0 12078 12075
mp 11995 12052 12079
subst 11628 11906 11731 11994 12080
mp 11880 11902 12081
+ 57 318
+ 57 399
= 12084 0
+ 427 57
+ 232 12086
+ 426 12087
+ 54 12088
+ 416 57
+ 415 12090
+ 426 12091
+ 54 12092
+ 12089 12093
+ 12088 12092
= 12095 11732
+ 986 775
= 12097 10388
+ 54 986
+ 54 775
+ 12099 12100
= 12101 11740
imp 12098 12102
imp 785 12103
+ 998 786
= 12105 8
+ 1068 861
= 12107 807
imp 12106 12108
imp 785 12109
all 12110
+ 1014 798
= 12112 8
+ 1076 869
= 12114 250
imp 12113 12115
imp 812 12116
all 12117
all 12118
+ 1031 113
= 12120 8
+ 1085 582
= 12122 250
imp 12121 12123
imp 812 12124
all 12125
all 12126
all 12127
spec 846 12088 847
spec 12128 12092 12129
spec 12119 1 12130
spec 12111 11732 12131
spec 12104 0 12132
mp 785 12133 853
+ 12087 12091
= 12135 11723
+ 985 419
= 12137 10273
+ 54 985
+ 54 419
+ 12139 12140
= 12141 11781
imp 12138 12142
imp 785 12143
+ 997 441
= 12145 8
+ 1113 914
= 12147 807
imp 12146 12148
imp 785 12149
all 12150
+ 1013 460
= 12152 8
+ 1121 920
= 12154 250
imp 12153 12155
imp 812 12156
all 12157
all 12158
+ 1030 113
= 12160 8
+ 1130 582
= 12162 250
imp 12161 12163
imp 812 12164
all 12165
all 12166
all 12167
spec 846 12087 847
spec 12168 12091 12169
spec 12159 1 12170
spec 12151 11723 12171
spec 12144 8 12172
mp 785 12173 853
+ 12086 12090
= 12175 11722
+ 984 418
= 12177 10272
+ 54 984
+ 61 418
+ 12179 12180
= 12181 11822
imp 12178 12182
imp 858 12183
+ 996 440
= 12185 8
+ 1158 668
= 12187 563
imp 12186 12188
imp 858 12189
all 12190
+ 1012 459
= 12192 8
+ 1166 676
= 12194 250
imp 12193 12195
imp 876 12196
all 12197
all 12198
+ 1029 113
= 12200 8
+ 1175 890
= 12202 250
imp 12201 12203
imp 876 12204
all 12205
all 12206
all 12207
spec 905 12086 906
spec 12208 12090 12209
spec 12199 57 12210
spec 12191 11722 12211
spec 12184 20 12212
mp 858 12213 912
+ 1199 709
= 12215 6837
imp 2972 12216
imp 858 12217
= 12215 563
imp 5953 12219
imp 858 12220
all 12221
= 12215 250
imp 5953 12223
imp 876 12224
all 12225
all 12226
spec 2551 57 2552
spec 12227 57 12228
spec 12222 303 12229
spec 12218 113 12230
mp 858 12231 912
mp 2972 12232 3029
mp 12176 12214 12233
mp 12136 12174 12234
mp 12096 12134 12235
= 318 12093
= 57 12089
= 399 0
+ 987 0
= 12084 12240
imp 12239 12241
imp 1669 12242
+ 57 346
= 12244 11
imp 978 12245
imp 2792 12246
all 12247
spec 2804 318 2805
spec 12248 12089 12249
spec 12243 12093 12250
= 57 12088
spec 1672 12088 1674
= 57 12087
spec 1678 12087 1684
= 57 12086
spec 1688 12086 1694
spec 1698 57 1704
mp 1706 12258 1717
mp 12256 12257 12259
mp 12254 12255 12260
mp 12252 12253 12261
mp 12238 12251 12262
+ 416 1
+ 415 12264
+ 426 12265
+ 54 12266
+ 12267 12089
+ 12266 12088
= 12269 12092
+ 54 981
+ 12271 12099
= 12272 12100
imp 1064 12273
imp 785 12274
= 1065 8
= 1069 807
imp 12276 12277
imp 785 12278
all 12279
= 1077 250
imp 1074 12281
imp 812 12282
all 12283
all 12284
+ 1027 113
= 12286 8
+ 1084 582
= 12288 250
imp 12287 12289
imp 812 12290
all 12291
all 12292
all 12293
spec 846 12266 847
spec 12294 12088 12295
spec 12285 1 12296
spec 12280 12092 12297
spec 12275 0 12298
mp 785 12299 853
+ 12265 12087
= 12301 12091
+ 54 980
+ 12303 12139
= 12304 12140
imp 1109 12305
imp 785 12306
= 1110 8
= 1114 807
imp 12308 12309
imp 785 12310
all 12311
= 1122 250
imp 1119 12313
imp 812 12314
all 12315
all 12316
+ 1026 113
= 12318 8
+ 1129 582
= 12320 250
imp 12319 12321
imp 812 12322
all 12323
all 12324
all 12325
spec 846 12265 847
spec 12326 12087 12327
spec 12317 1 12328
spec 12312 12091 12329
spec 12307 8 12330
mp 785 12331 853
+ 12264 12086
= 12333 12090
+ 61 979
+ 12335 12179
= 12336 12180
imp 1154 12337
imp 549 12338
= 1155 8
= 1159 563
imp 12340 12341
imp 549 12342
all 12343
= 1167 250
imp 1164 12345
imp 568 12346
all 12347
all 12348
+ 1025 113
= 12350 8
+ 1174 582
= 12352 250
imp 12351 12353
imp 568 12354
all 12355
all 12356
all 12357
spec 598 12264 611
spec 12358 12086 12359
spec 12349 57 12360
spec 12344 12090 12361
spec 12339 20 12362
mp 549 12363 617
spec 1203 113 1226
mp 549 12365 617
mp 858 12366 912
mp 12334 12364 12367
mp 12302 12332 12368
mp 12270 12300 12369
= 221 12267
= 243 982
+ 982 0
= 399 12373
imp 1238 12374
imp 12372 12375
= 346 11
imp 1238 12377
imp 2956 12378
all 12379
spec 7504 57 7505
spec 12380 12267 12381
spec 12376 12089 12382
+ 232 12264
+ 426 12384
+ 54 12385
+ 415 11728
+ 426 12387
+ 54 12388
+ 12386 12389
+ 12385 12388
= 12391 12266
+ 54 1261
+ 54 1265
+ 12393 12394
= 12395 12271
imp 1336 12396
imp 785 12397
= 1337 8
= 1341 807
imp 12399 12400
imp 785 12401
all 12402
= 1349 250
imp 1346 12404
imp 812 12405
all 12406
all 12407
+ 1301 113
= 12409 8
+ 1356 582
= 12411 250
imp 12410 12412
imp 812 12413
all 12414
all 12415
all 12416
spec 846 12385 847
spec 12417 12388 12418
spec 12408 1 12419
spec 12403 12266 12420
spec 12398 0 12421
mp 785 12422 853
+ 12384 12387
= 12424 12265
+ 54 1260
+ 54 1264
+ 12426 12427
= 12428 12303
imp 1381 12429
imp 785 12430
= 1382 8
= 1386 807
imp 12432 12433
imp 785 12434
all 12435
= 1394 250
imp 1391 12437
imp 812 12438
all 12439
all 12440
+ 1300 113
= 12442 8
+ 1401 582
= 12444 250
imp 12443 12445
imp 812 12446
all 12447
all 12448
all 12449
spec 846 12384 847
spec 12450 12387 12451
spec 12441 1 12452
spec 12436 12265 12453
spec 12431 8 12454
mp 785 12455 853
+ 12264 11728
= 12457 12264
+ 54 979
+ 61 429
+ 12459 12460
= 12461 12335
imp 1426 12462
imp 858 12463
= 1427 8
= 1431 563
imp 12465 12466
imp 858 12467
all 12468
= 1439 250
imp 1436 12470
imp 876 12471
all 12472
all 12473
+ 1446 890
= 12475 250
imp 12351 12476
imp 876 12477
all 12478
all 12479
all 12480
spec 905 12264 906
spec 12481 11728 12482
spec 12474 57 12483
spec 12469 12264 12484
spec 12464 20 12485
mp 858 12486 912
spec 1471 113 1484
mp 549 12488 617
mp 785 12489 853
mp 12458 12487 12490
mp 12425 12456 12491
mp 12392 12423 12492
= 20 12389
= 113 12386
= 128 1262
+ 1262 0
= 243 12497
imp 1950 12498
imp 12496 12499
spec 5416 12386 5417
spec 12500 12389 12501
= 0 1262
= 1262 0
+ 1 12385
= 1526 5
= 1261 0
+ 1 12384
= 1530 5
= 1260 0
+ 1 12264
= 1534 5
= 979 0
= 979 2
refl 12264
law 12515
subst 12514 416 113 1629 12516
subst 12513 1609 113 1611 12517
refl 12511
law 12519
subst 12512 12264 113 12518 12520
+ 0 979
= 1260 12522
refl 12384
law 12524
subst 12523 232 1 1563 12525
subst 12510 12511 1214 12521 12526
subst 12510 1214 113 1596 12527
refl 12508
law 12529
subst 12509 12384 113 12528 12530
+ 0 1260
= 1261 12532
refl 12385
law 12534
subst 12533 426 1 1574 12535
subst 12507 12508 1214 12531 12536
subst 12507 1214 113 1596 12537
refl 12505
law 12539
subst 12506 12385 113 12538 12540
+ 0 1261
= 1262 12542
refl 12386
law 12544
subst 12543 54 1 1585 12545
subst 12504 12505 1214 12541 12546
subst 12504 1214 113 1596 12547
subst 12503 12386 113 12548 12545
mp 12495 12502 12549
= 0 1266
= 1266 0
+ 1 12388
= 1601 5
= 1265 0
+ 1 12387
= 1605 5
= 1264 0
+ 20 11728
= 1612 114
refl 12559
law 12561
subst 12560 11728 1 12020 12562
= 1264 12024
refl 12387
law 12565
subst 12564 415 20 2002 12566
subst 12558 12559 1978 12563 12567
subst 12558 1978 20 1980 12568
refl 12556
law 12570
subst 12557 12387 20 12569 12571
+ 0 1264
= 1265 12573
refl 12388
law 12575
subst 12574 426 1 1574 12576
subst 12555 12556 1968 12572 12577
subst 12555 1968 20 1969 12578
refl 12553
law 12580
subst 12554 12388 20 12579 12581
+ 0 1265
= 1266 12583
refl 12389
law 12585
subst 12584 54 1 1585 12586
subst 12552 12553 1968 12582 12587
subst 12552 1968 20 1969 12588
subst 12551 12389 20 12589 12586
mp 12494 12550 12590
subst 962 12390 12267 12493 12591
mp 12371 12383 12592
mp 12238 12593 12262
subst 12239 12268 12093 12370 12594
mp 12237 12263 12595
subst 12085 12094 11733 12236 12596
spec 230 318 315
subst 11882 12083 11733 12597 12598
mp 11879 12082 12599
subst 11727 11734 11725 11878 12600
refl 11712
law 12602
subst 11726 11712 11725 12601 12603
+ 54 11904
+ 11725 12605
+ 11724 11904
= 12607 11724
+ 10274 431
= 12609 10274
+ 54 431
+ 11742 12611
= 12612 11742
imp 12610 12613
imp 549 12614
+ 6630 447
= 12616 8
+ 10302 553
= 12618 563
imp 12617 12619
imp 549 12620
all 12621
+ 6639 466
= 12623 8
+ 6724 561
= 12625 250
imp 12624 12626
imp 568 12627
all 12628
all 12629
+ 6651 113
= 12631 8
+ 6731 582
= 12633 250
imp 12632 12634
imp 568 12635
all 12636
all 12637
all 12638
spec 598 11724 611
spec 12639 11904 12640
spec 12630 57 12641
spec 12622 11724 12642
spec 12615 0 12643
mp 549 12644 617
+ 11723 11729
= 12646 11723
+ 11783 11940
= 12648 11783
imp 10485 12649
imp 549 12650
= 10486 8
+ 10324 624
= 12653 563
imp 12652 12654
imp 549 12655
all 12656
+ 6763 632
= 12658 250
imp 10494 12659
imp 568 12660
all 12661
all 12662
+ 6650 113
= 12664 8
+ 6770 582
= 12666 250
imp 12665 12667
imp 568 12668
all 12669
all 12670
all 12671
spec 598 11723 611
spec 12672 11729 12673
spec 12663 57 12674
spec 12657 11723 12675
spec 12651 8 12676
mp 549 12677 617
+ 11722 11728
= 12679 11722
+ 11822 11821
= 12681 11822
imp 10527 12682
imp 549 12683
= 10528 8
= 10530 563
imp 12685 12686
imp 549 12687
all 12688
= 10536 250
imp 10535 12690
imp 568 12691
all 12692
all 12693
+ 6649 113
= 12695 8
+ 6809 582
= 12697 250
imp 12696 12698
imp 568 12699
all 12700
all 12701
all 12702
spec 598 11722 611
spec 12703 11728 12704
spec 12694 57 12705
spec 12689 11722 12706
spec 12684 20 12707
mp 549 12708 617
spec 10567 113 10587
mp 549 12710 617
mp 2334 12711 2407
mp 12680 12709 12712
mp 12647 12678 12713
mp 12608 12645 12714
= 1 12605
= 11713 11725
= 11656 10275
+ 10275 0
= 11720 12719
imp 6602 12720
imp 12718 12721
= 11677 8
+ 11677 1
= 12724 11
imp 6602 12725
imp 12723 12726
all 12727
= 11698 8
+ 11698 20
= 12730 11
imp 220 12731
imp 12729 12732
all 12733
all 12734
spec 227 11713 315
spec 12735 1 12736
spec 12728 11725 12737
spec 12722 12605 12738
= 11656 0
+ 57 11663
+ 57 11655
= 12742 0
+ 414 12091
+ 61 12744
+ 12089 12745
+ 12088 12744
= 12747 11724
+ 986 420
= 12749 10274
+ 61 420
+ 12099 12751
= 12752 11742
imp 12750 12753
imp 858 12754
+ 998 442
= 12756 8
+ 1068 552
= 12758 563
imp 12757 12759
imp 858 12760
all 12761
+ 1014 461
= 12763 8
+ 1076 560
= 12765 250
imp 12764 12766
imp 876 12767
all 12768
all 12769
+ 1085 890
= 12771 250
imp 12121 12772
imp 876 12773
all 12774
all 12775
all 12776
spec 905 12088 906
spec 12777 12744 12778
spec 12770 57 12779
spec 12762 11724 12780
spec 12755 0 12781
mp 858 12782 912
+ 61 419
+ 12139 12784
= 12785 11783
imp 12138 12786
imp 858 12787
+ 1113 623
= 12789 563
imp 12146 12790
imp 858 12791
all 12792
+ 1121 631
= 12794 250
imp 12153 12795
imp 876 12796
all 12797
all 12798
+ 1130 890
= 12800 250
imp 12161 12801
imp 876 12802
all 12803
all 12804
all 12805
spec 905 12087 906
spec 12806 12091 12807
spec 12799 57 12808
spec 12793 11723 12809
spec 12788 8 12810
mp 858 12811 912
mp 12136 12812 12234
mp 12748 12783 12813
= 11663 12745
= 11655 0
= 12742 12240
imp 12816 12817
imp 1669 12818
= 11676 0
+ 57 11676
= 12821 11
imp 12820 12822
imp 2792 12823
all 12824
spec 2804 11663 2805
spec 12825 12089 12826
spec 12819 12745 12827
mp 12238 12828 12262
+ 12093 11731
+ 12092 11730
= 12831 12744
+ 12100 11739
= 12833 12751
imp 856 12834
imp 858 12835
= 859 8
= 863 563
imp 12837 12838
imp 858 12839
all 12840
= 871 250
imp 868 12842
imp 876 12843
all 12844
all 12845
+ 813 113
= 12847 8
+ 879 890
= 12849 250
imp 12848 12850
imp 876 12851
all 12852
all 12853
all 12854
spec 905 12092 906
spec 12855 11730 12856
spec 12846 57 12857
spec 12841 12744 12858
spec 12836 0 12859
mp 858 12860 912
+ 12091 11729
= 12862 12091
+ 12140 11780
= 12864 12784
imp 620 12865
imp 858 12866
= 621 8
= 916 563
imp 12868 12869
imp 858 12870
all 12871
= 922 250
imp 630 12873
imp 876 12874
all 12875
all 12876
+ 482 113
= 12878 8
+ 927 890
= 12880 250
imp 12879 12881
imp 876 12882
all 12883
all 12884
all 12885
spec 905 12091 906
spec 12886 11729 12887
spec 12877 57 12888
spec 12872 12091 12889
spec 12867 8 12890
mp 858 12891 912
+ 12090 11728
= 12893 12090
+ 12180 11821
= 12895 12180
imp 665 12896
imp 549 12897
= 666 8
= 670 563
imp 12899 12900
imp 549 12901
all 12902
= 678 250
imp 675 12904
imp 568 12905
all 12906
all 12907
+ 481 113
= 12909 8
+ 685 582
= 12911 250
imp 12910 12912
imp 568 12913
all 12914
all 12915
all 12916
spec 598 12090 611
spec 12917 11728 12918
spec 12908 57 12919
spec 12903 12090 12920
spec 12898 20 12921
mp 549 12922 617
spec 714 113 737
mp 549 12924 617
mp 549 12925 617
mp 12894 12923 12926
mp 12863 12892 12927
mp 12832 12861 12928
= 11662 12093
= 11654 776
+ 776 0
= 11655 12932
imp 11628 12933
imp 12931 12934
= 11675 8
= 11676 11
imp 956 12937
imp 12936 12938
all 12939
= 11696 8
+ 11696 20
= 12942 11
imp 220 12943
imp 12941 12944
all 12945
all 12946
spec 227 11662 315
spec 12947 11 12948
spec 12940 12093 12949
spec 12935 11731 12950
= 11654 0
+ 415 12086
+ 426 12953
+ 54 12954
+ 12955 12386
+ 12954 12385
= 12957 12092
+ 416 984
+ 232 12959
+ 12960 1261
= 12961 775
+ 54 12960
+ 12963 12393
= 12964 12100
imp 12962 12965
imp 785 12966
+ 417 996
+ 427 12968
+ 12969 1272
= 12970 8
+ 54 12969
+ 12972 1339
= 12973 807
imp 12971 12974
imp 785 12975
all 12976
+ 439 1012
+ 428 12978
+ 12979 1286
= 12980 8
+ 54 12979
+ 12982 1347
= 12983 250
imp 12981 12984
imp 812 12985
all 12986
all 12987
+ 458 1029
+ 444 12989
+ 12990 113
= 12991 8
+ 54 12990
+ 12993 582
= 12994 250
imp 12992 12995
imp 812 12996
all 12997
all 12998
all 12999
spec 846 12954 847
spec 13000 12385 13001
spec 12988 1 13002
spec 12977 12092 13003
spec 12967 0 13004
mp 785 13005 853
+ 12953 12384
= 13007 12091
+ 12959 1260
= 13009 419
+ 54 12959
+ 13011 12426
= 13012 12140
imp 13010 13013
imp 785 13014
+ 12968 1271
= 13016 8
+ 54 12968
+ 13018 1384
= 13019 807
imp 13017 13020
imp 785 13021
all 13022
+ 12978 1285
= 13024 8
+ 54 12978
+ 13026 1392
= 13027 250
imp 13025 13028
imp 812 13029
all 13030
all 13031
+ 12989 113
= 13033 8
+ 54 12989
+ 13035 582
= 13036 250
imp 13034 13037
imp 812 13038
all 13039
all 13040
all 13041
spec 846 12953 847
spec 13042 12384 13043
spec 13032 1 13044
spec 13023 12091 13045
spec 13015 8 13046
mp 785 13047 853
+ 12086 12264
= 13049 12090
+ 61 984
+ 13051 12459
= 13052 12180
imp 2494 13053
imp 549 13054
= 2495 8
+ 61 996
+ 13057 1429
= 13058 563
imp 13056 13059
imp 549 13060
all 13061
+ 61 1012
+ 13063 1437
= 13064 250
imp 2502 13065
imp 568 13066
all 13067
all 13068
+ 61 1029
+ 13070 582
= 13071 250
imp 12201 13072
imp 568 13073
all 13074
all 13075
all 13076
spec 598 12086 611
spec 13077 12264 13078
spec 13069 57 13079
spec 13062 12090 13080
spec 13055 20 13081
mp 549 13082 617
spec 2535 113 2555
mp 858 13084 912
mp 549 13085 617
mp 13050 13083 13086
mp 13008 13048 13087
mp 12958 13006 13088
= 160 12955
+ 426 12960
= 291 13091
+ 13091 0
= 11654 13093
imp 1496 13094
imp 13092 13095
= 8974 8
= 11675 11
imp 1502 13098
imp 13097 13099
all 13100
= 11695 8
+ 11695 20
= 13103 11
imp 220 13104
imp 13102 13105
all 13106
all 13107
spec 227 160 315
spec 13108 113 13109
spec 13101 12955 13110
spec 13096 12386 13111
= 291 0
= 725 0
+ 12089 12389
+ 12088 12388
= 13116 12954
+ 986 1265
= 13118 12960
+ 12099 12394
= 13120 12963
imp 13119 13121
imp 785 13122
+ 998 1275
= 13124 8
+ 1068 1340
= 13126 807
imp 13125 13127
imp 785 13128
all 13129
+ 1014 1289
= 13131 8
+ 1076 1348
= 13133 250
imp 13132 13134
imp 812 13135
all 13136
all 13137
spec 12128 12388 12129
spec 13138 1 13139
spec 13130 12954 13140
spec 13123 0 13141
mp 785 13142 853
+ 12087 12387
= 13144 12953
+ 985 1264
= 13146 12959
+ 12139 12427
= 13148 13011
imp 13147 13149
imp 785 13150
+ 997 1274
= 13152 8
+ 1113 1385
= 13154 807
imp 13153 13155
imp 785 13156
all 13157
+ 1013 1288
= 13159 8
+ 1121 1393
= 13161 250
imp 13160 13162
imp 812 13163
all 13164
all 13165
spec 12168 12387 12169
spec 13166 1 13167
spec 13158 12953 13168
spec 13151 8 13169
mp 785 13170 853
+ 12086 11728
= 13172 12086
+ 12179 12460
= 13174 13051
imp 2718 13175
imp 858 13176
= 2719 8
+ 1158 1430
= 13179 563
imp 13178 13180
imp 858 13181
all 13182
+ 1166 1438
= 13184 250
imp 2726 13185
imp 876 13186
all 13187
all 13188
spec 12208 11728 12209
spec 13189 57 13190
spec 13183 12086 13191
spec 13177 20 13192
mp 858 13193 912
spec 2756 113 2776
mp 785 13195 853
mp 549 13196 617
mp 13173 13194 13197
mp 13145 13171 13198
mp 13117 13143 13199
= 725 12240
imp 1950 13201
imp 1669 13202
+ 57 128
= 13204 11
imp 1496 13205
imp 2792 13206
all 13207
spec 2804 20 2805
spec 13208 12089 13209
spec 13203 12389 13210
mp 12238 13211 12262
mp 12494 13212 12590
subst 13114 13115 12955 13200 13213
spec 230 20 315
subst 13113 2799 12955 13214 13215
mp 13090 13112 13216
mp 12495 13217 12549
subst 12952 12956 12093 13089 13218
mp 12930 12951 13219
mp 11880 13220 12081
subst 12816 12830 12745 12929 13221
mp 12815 12829 13222
subst 12743 12746 11725 12814 13223
spec 230 11663 315
subst 12740 12741 11725 13224 13225
mp 12717 12739 13226
= 1 11904
spec 8013 11904 8014
= 1 11729
spec 8018 11729 8019
= 1 11728
spec 8023 11728 8024
spec 8028 1 8029
mp 3314 13234 3334
mp 13232 13233 13235
mp 13230 13231 13236
mp 13228 13229 13237
mp 12716 13227 13238
subst 11721 12606 11725 12715 13239
subst 11721 11725 11712 12604 13240
mp 11718 11719 13241
intro 13242
mp 11674 11716 13243
= 22 11654
imp 13245 95
all 13246
imp 13247 95
= 3655 11675
imp 13249 95
all 13250
imp 13251 95
+ 11675 8
= 11684 13253
imp 13254 95
all 13255
imp 13256 95
imp 11645 13257
imp 13252 13258
= 3670 11696
imp 13260 95
all 13261
imp 13262 95
+ 11893 0
+ 11696 8
= 13264 13265
imp 13266 95
all 13267
imp 13268 95
imp 109 13269
imp 13263 13270
all 13271
= 8156 113
imp 13273 95
all 13274
imp 13275 95
= 10980 136
imp 13277 95
all 13278
imp 13279 95
imp 109 13280
imp 13276 13281
all 13282
all 13283
spec 145 11 315
spec 13284 11662 13285
spec 13272 11711 13286
spec 13259 11 13287
= 11 128
imp 13289 95
all 13290
imp 13291 95
= 28 291
imp 13293 95
all 13294
imp 13295 95
= 114 8974
imp 13297 95
all 13298
imp 13299 95
+ 8974 8
= 3655 13301
imp 13302 95
all 13303
imp 13304 95
imp 109 13305
imp 13300 13306
= 129 11695
imp 13308 95
all 13309
imp 13310 95
+ 11695 8
= 135 13312
imp 13313 95
all 13314
imp 13315 95
imp 109 13316
imp 13311 13317
all 13318
+ 1956 0
= 13320 136
imp 13321 95
all 13322
imp 13323 95
imp 109 13324
imp 8249 13325
all 13326
all 13327
spec 145 8 315
spec 13328 160 13329
spec 13319 0 13330
spec 13307 113 13331
spec 8264 160 8265
mp 316 13333 315
mp 13296 13332 13334
spec 111 0 315
spec 110 113 13336
mp 317 13337 315
mp 13292 13335 13338
mp 13248 13288 13339
mp 11638 13340 315
mp 11670 13244 13341
mp 11661 11664 13342
intro 13343
mp 11639 11653 13344
mp 11619 11632 13345
+ 11090 0
= 13347 399
imp 13348 95
all 13349
imp 13350 95
imp 13351 95
= 11021 8
imp 13353 95
all 13354
imp 13355 95
imp 13356 95
imp 13357 11627
spec 217 11 315
spec 13358 318 13359
+ 21 399
s 13361
+ 13362 0
= 13363 13361
imp 13364 95
all 13365
imp 13366 95
+ 11 318
spec 173 13368 315
+ 11654 11090
+ 13370 0
= 13371 13361
imp 13372 95
all 13373
imp 13374 95
= 13363 13370
imp 13376 95
all 13377
imp 13378 95
+ 221 346
s 13380
+ 13381 0
+ 11675 11020
= 13382 13383
imp 13384 95
all 13385
imp 13386 95
+ 13383 0
= 13388 8
imp 13389 95
all 13390
imp 13391 95
= 13382 8
imp 13393 95
all 13394
imp 13395 95
imp 13392 13396
imp 13387 13397
+ 243 364
s 13399
+ 13400 0
= 13401 20
imp 13402 95
all 13403
imp 13404 95
= 13401 8
imp 13406 95
all 13407
imp 13408 95
imp 109 13409
imp 13405 13410
all 13411
+ 11662 12
s 13368
spec 126 13414 315
spec 13412 13413 13415
spec 13398 13368 13416
+ 13414 1
= 13418 13413
spec 13377 1 315
+ 13362 1
= 13421 0
= 0 13370
= 13370 0
+ 414 12087
+ 61 13425
+ 12093 13426
+ 12092 13425
= 13428 11724
+ 775 2327
= 13430 10274
+ 61 2327
+ 12100 13432
= 13433 11742
imp 13431 13434
imp 858 13435
+ 786 2335
= 13437 8
+ 861 2413
= 13439 563
imp 13438 13440
imp 858 13441
all 13442
+ 798 2344
= 13444 8
+ 869 2420
= 13446 250
imp 13445 13447
imp 876 13448
all 13449
all 13450
spec 12855 13425 12856
spec 13451 57 13452
spec 13443 11724 13453
spec 13436 0 13454
mp 858 13455 912
+ 12091 12087
= 13457 11723
+ 61 985
+ 12140 13459
= 13460 11783
imp 10697 13461
imp 858 13462
= 8837 8
+ 914 2455
= 13465 563
imp 13464 13466
imp 858 13467
all 13468
+ 920 2462
= 13470 250
imp 10702 13471
imp 876 13472
all 13473
all 13474
spec 12886 12087 12887
spec 13475 57 13476
spec 13469 11723 13477
spec 13463 8 13478
mp 858 13479 912
+ 12090 12086
= 13481 11722
+ 12180 12179
= 13483 11822
imp 10728 13484
imp 549 13485
= 8865 8
= 10729 563
imp 13487 13488
imp 549 13489
all 13490
= 8869 250
imp 10733 13492
imp 568 13493
all 13494
all 13495
spec 12917 12086 12918
spec 13496 57 13497
spec 13491 11722 13498
spec 13486 20 13499
mp 549 13500 617
spec 8896 113 8908
mp 549 13502 617
mp 2972 13503 3029
mp 13482 13501 13504
mp 13458 13480 13505
mp 13429 13456 13506
= 12 13426
= 11090 0
= 13370 12932
imp 13509 13510
imp 12931 13511
= 13383 11
imp 11244 13513
imp 12936 13514
all 13515
spec 12947 12 12948
spec 13516 12093 13517
spec 13512 13426 13518
mp 12930 13519 13219
+ 57 11
= 11257 0
+ 12089 11731
+ 12088 11730
= 13524 13425
+ 12099 11739
= 13526 13432
imp 2642 13527
imp 858 13528
= 2643 8
= 2645 563
imp 13530 13531
imp 858 13532
all 13533
= 2651 250
imp 2650 13535
imp 876 13536
all 13537
all 13538
spec 12777 11730 12778
spec 13539 57 13540
spec 13534 13425 13541
spec 13529 0 13542
mp 858 13543 912
+ 12087 11729
= 13545 12087
+ 12139 11780
= 13547 13459
imp 2681 13548
imp 858 13549
= 2682 8
= 2684 563
imp 13551 13552
imp 858 13553
all 13554
= 2690 250
imp 2689 13556
imp 876 13557
all 13558
all 13559
spec 12806 11729 12807
spec 13560 57 13561
spec 13555 12087 13562
spec 13550 8 13563
mp 858 13564 912
+ 12179 11821
= 13566 12179
imp 2718 13567
imp 785 13568
= 2721 807
imp 13178 13570
imp 785 13571
all 13572
= 2727 250
imp 2726 13574
imp 812 13575
all 13576
all 13577
+ 1175 582
= 13579 250
imp 12201 13580
imp 812 13581
all 13582
all 13583
all 13584
spec 846 12086 847
spec 13585 11728 13586
spec 13578 1 13587
spec 13573 12086 13588
spec 13569 20 13589
mp 785 13590 853
mp 13173 13591 13197
mp 13546 13565 13592
mp 13525 13544 13593
= 11257 12240
imp 11628 13595
imp 1669 13596
= 11258 11
imp 956 13598
imp 2792 13599
all 13600
spec 2804 11 2805
spec 13601 12089 13602
spec 13597 11731 13603
mp 12238 13604 12262
mp 11880 13605 12081
subst 13522 13523 13426 13594 13606
spec 230 11 315
subst 13509 13521 13426 13607 13608
mp 13508 13520 13609
subst 13424 13427 11725 13507 13610
refl 13413
law 13612
subst 13423 13413 11725 13611 13613
= 13414 11725
= 13362 10275
= 13421 12719
imp 6602 13617
imp 13616 13618
= 13381 8
+ 13381 1
= 13621 11
imp 6602 13622
imp 13620 13623
all 13624
= 13400 8
+ 13400 20
= 13627 11
imp 220 13628
imp 13626 13629
all 13630
all 13631
spec 227 13414 315
spec 13632 1 13633
spec 13625 11725 13634
spec 13619 12605 13635
= 13362 0
+ 57 13368
+ 57 13361
= 13639 0
= 13368 12745
= 13361 0
= 13639 12240
imp 13642 13643
imp 1669 13644
= 13380 0
+ 57 13380
= 13647 11
imp 13646 13648
imp 2792 13649
all 13650
spec 2804 13368 2805
spec 13651 12089 13652
spec 13645 12745 13653
mp 12238 13654 12262
+ 11731 12093
+ 11730 12092
= 13657 12744
+ 778 775
= 13659 420
+ 11739 12100
= 13661 12751
imp 13660 13662
imp 549 13663
+ 788 786
= 13665 8
+ 862 861
= 13667 563
imp 13666 13668
imp 549 13669
all 13670
+ 800 798
= 13672 8
+ 870 869
= 13674 250
imp 13673 13675
imp 568 13676
all 13677
all 13678
spec 11769 12092 11770
spec 13679 57 13680
spec 13671 12744 13681
spec 13664 0 13682
mp 549 13683 617
+ 11729 12091
= 13685 12091
+ 430 419
= 13687 419
+ 11780 12140
= 13689 12784
imp 13688 13690
imp 549 13691
+ 446 441
= 13693 8
+ 915 914
= 13695 563
imp 13694 13696
imp 549 13697
all 13698
+ 465 460
= 13700 8
+ 921 920
= 13702 250
imp 13701 13703
imp 568 13704
all 13705
all 13706
spec 11810 12091 11811
spec 13707 57 13708
spec 13699 12091 13709
spec 13692 8 13710
mp 549 13711 617
+ 11728 12090
= 13713 12090
+ 429 418
= 13715 418
+ 11821 12180
= 13717 12180
imp 13716 13718
imp 858 13719
+ 445 440
= 13721 8
+ 669 668
= 13723 563
imp 13722 13724
imp 858 13725
all 13726
+ 464 459
= 13728 8
+ 677 676
= 13730 250
imp 13729 13731
imp 876 13732
all 13733
all 13734
spec 11850 12090 11851
spec 13735 57 13736
spec 13727 12090 13737
spec 13720 20 13738
mp 858 13739 912
+ 710 709
= 13741 709
imp 858 13742
imp 858 13743
= 13741 563
imp 1204 13745
imp 858 13746
all 13747
= 13741 250
imp 1204 13749
imp 876 13750
all 13751
all 13752
spec 3551 57 3552
spec 13753 57 13754
spec 13748 57 13755
spec 13744 113 13756
mp 858 13757 912
mp 858 13758 912
mp 13714 13740 13759
mp 13686 13712 13760
mp 13658 13684 13761
= 13361 11883
imp 12239 13763
imp 11881 13764
= 13380 11
imp 978 13766
imp 11887 13767
all 13768
spec 11898 318 11899
spec 13769 11731 13770
spec 13765 12093 13771
mp 11880 13772 12081
mp 12237 13773 12595
subst 13642 13656 12745 13762 13774
mp 13641 13655 13775
subst 13640 12746 11725 12814 13776
spec 230 13368 315
subst 13637 13638 11725 13777 13778
mp 13615 13636 13779
mp 12716 13780 13238
subst 13422 12606 11725 12715 13781
subst 13422 11725 13413 13614 13782
mp 13419 13420 13783
intro 13784
mp 13379 13417 13785
+ 11654 0
= 13787 21
imp 13788 95
all 13789
imp 13790 95
+ 11675 0
= 13792 221
imp 13793 95
all 13794
imp 13795 95
+ 221 8
= 13388 13797
imp 13798 95
all 13799
imp 13800 95
imp 13356 13801
imp 13796 13802
+ 11696 0
= 13804 243
imp 13805 95
all 13806
imp 13807 95
+ 12942 0
= 13809 3675
imp 13810 95
all 13811
imp 13812 95
imp 109 13813
imp 13808 13814
all 13815
s 239
+ 13817 479
+ 13818 0
= 13819 113
imp 13820 95
all 13821
imp 13822 95
+ 13818 20
+ 13824 0
= 13825 136
imp 13826 95
all 13827
imp 13828 95
imp 109 13829
imp 13823 13830
all 13831
all 13832
spec 145 11662 315
spec 13833 11 13834
spec 13816 12 13835
spec 13803 318 13836
= 129 8
imp 13838 95
all 13839
imp 13840 95
= 292 20
imp 13842 95
all 13843
imp 13844 95
= 5116 8
imp 13846 95
all 13847
imp 13848 95
= 13792 136
imp 13850 95
all 13851
imp 13852 95
imp 13849 13853
imp 9147 13854
+ 11695 0
= 13856 128
imp 13857 95
all 13858
imp 13859 95
+ 13103 0
+ 128 8
= 13861 13862
imp 13863 95
all 13864
imp 13865 95
imp 109 13866
imp 13860 13867
all 13868
+ 13817 0
= 13870 113
imp 13871 95
all 13872
imp 13873 95
+ 13817 20
+ 13875 0
= 13876 136
imp 13877 95
all 13878
imp 13879 95
imp 109 13880
imp 13874 13881
all 13882
all 13883
spec 145 160 315
spec 13884 8 13885
spec 13869 113 13886
spec 13855 0 13887
= 9143 8
imp 13889 95
all 13890
imp 13891 95
imp 13113 13892
spec 111 160 315
spec 13893 8 13894
subst 9166 8 160 315 9168
mp 10001 13895 13896
mp 13845 13888 13897
imp 1496 13849
spec 111 113 315
spec 13899 0 13900
= 0 8
refl 0
law 13903
subst 13902 0 113 315 13904
mp 1950 13901 13905
mp 13841 13898 13906
mp 13791 13837 13907
mp 13351 13908 315
mp 13375 13786 13909
mp 13367 13369 13910
intro 13911
mp 13352 13360 13912
mp 11615 13346 13913
mp 319 11610 13914
intro 13915
= 4189 113
imp 296 13917
imp 133 317
imp 13919 95
imp 13918 13920
mp 13919 315 315
intro 13922
intro 13923
mp 13921 315 13924
intro 13925
dne 13926
mp 133 13927 315
mp 317 13916 13928
intro 13929
= 8 20
imp 296 13931
imp 133 316
imp 13933 95
imp 13932 13934
mp 13933 315 315
intro 13936
intro 13937
mp 13935 315 13938
intro 13939
dne 13940
mp 133 13941 315
mp 316 13930 13942
intro 13943
imp 13892 95
imp 13945 13292
spec 217 20 315
spec 13946 113 13947
mp 297 13948 315
mp 133 13944 13949
mp 314 315 13950
intro 13951
+ 11 57
= 13953 221
spec 322 0 315
= 11 241
imp 13956 95
all 13957
imp 13958 95
imp 13959 1259
imp 10972 13960
spec 206 243 315
spec 13961 305 13962
= 3810 320
imp 13964 95
all 13965
imp 13966 95
imp 13967 95
spec 3828 243 3829
+ 318 333
+ 13970 320
s 13971
+ 13972 0
= 13973 13971
imp 13974 95
all 13975
imp 13976 95
+ 21 57
+ 13978 298
+ 13979 243
spec 173 13980 315
+ 320 221
+ 13982 3809
+ 13983 0
= 13984 13971
imp 13985 95
all 13986
imp 13987 95
= 13973 13983
imp 13989 95
all 13990
imp 13991 95
+ 399 359
+ 13993 241
s 13994
+ 13995 0
+ 241 243
+ 13997 3817
= 13996 13998
imp 13999 95
all 14000
imp 14001 95
+ 13998 0
= 14003 8
imp 14004 95
all 14005
imp 14006 95
= 13996 8
imp 14008 95
all 14009
imp 14010 95
imp 14007 14011
imp 14002 14012
+ 346 383
+ 14014 760
s 14015
+ 14016 0
= 14017 20
imp 14018 95
all 14019
imp 14020 95
= 14017 8
imp 14022 95
all 14023
imp 14024 95
imp 109 14025
imp 14021 14026
all 14027
+ 243 21
+ 14029 3895
s 13980
spec 126 14031 315
spec 14028 14030 14032
spec 14013 13980 14033
+ 14031 1
= 14035 14030
spec 13990 1 315
+ 13972 1
= 14038 0
= 0 13983
= 13983 0
= 3895 9716
= 14029 9323
= 13982 9548
= 13983 9551
imp 4204 14045
imp 14044 14046
= 13997 8
= 13998 11
imp 4210 14049
imp 14048 14050
all 14051
+ 760 320
= 14053 8
+ 14053 20
= 14055 11
imp 220 14056
imp 14054 14057
all 14058
all 14059
spec 227 14029 315
spec 14060 3895 14061
spec 14052 9323 14062
spec 14047 9716 14063
= 13982 0
+ 983 780
+ 982 779
= 14067 9322
+ 995 789
= 14069 9333
+ 1002 793
= 14071 9340
imp 14070 14072
imp 785 14073
+ 1011 801
= 14075 8
+ 1018 805
= 14077 807
imp 14076 14078
imp 785 14079
all 14080
+ 1028 816
= 14082 8
+ 1035 820
= 14084 250
imp 14083 14085
imp 812 14086
all 14087
all 14088
spec 1056 779 1057
spec 14089 1 14090
spec 14081 9322 14091
spec 14074 0 14092
mp 785 14093 853
+ 981 778
= 14095 9321
+ 994 788
= 14097 9332
+ 1067 862
= 14099 9400
imp 14098 14100
imp 858 14101
+ 1010 800
= 14103 8
+ 1075 870
= 14105 563
imp 14104 14106
imp 858 14107
all 14108
+ 1027 815
= 14110 8
+ 1084 880
= 14112 250
imp 14111 14113
imp 876 14114
all 14115
all 14116
+ 1094 890
= 14118 250
imp 1093 14119
imp 876 14120
all 14121
all 14122
all 14123
spec 905 981 906
spec 14124 778 14125
spec 14117 57 14126
spec 14109 9321 14127
spec 14102 8 14128
mp 858 14129 912
+ 980 430
= 14131 980
+ 993 446
= 14133 993
+ 1112 915
= 14135 9446
imp 14134 14136
imp 858 14137
+ 1009 465
= 14139 8
+ 1120 921
= 14141 563
imp 14140 14142
imp 858 14143
all 14144
+ 1026 487
= 14146 8
+ 1129 928
= 14148 250
imp 14147 14149
imp 876 14150
all 14151
all 14152
+ 1139 890
= 14154 250
imp 1138 14155
imp 876 14156
all 14157
all 14158
all 14159
spec 905 980 906
spec 14160 430 14161
spec 14153 57 14162
spec 14145 980 14163
spec 14138 20 14164
mp 858 14165 912
+ 1157 669
= 14167 1157
imp 1428 14168
imp 549 14169
+ 1165 677
= 14171 563
imp 1436 14172
imp 549 14173
all 14174
+ 1174 686
= 14176 250
imp 1445 14177
imp 568 14178
all 14179
all 14180
spec 1191 429 1192
spec 14181 57 14182
spec 14175 979 14183
spec 14170 113 14184
mp 549 14185 617
mp 1426 14186 1487
mp 14132 14166 14187
mp 14096 14130 14188
mp 14068 14094 14189
= 13982 1239
imp 956 14191
imp 1237 14192
= 13997 11
imp 962 14194
imp 1243 14195
all 14196
spec 1254 21 1255
spec 14197 983 14198
spec 14193 780 14199
mp 1235 14200 1667
mp 952 14201 2081
subst 14065 14066 9323 14190 14202
mp 14043 14064 14203
+ 988 10619
+ 1003 10625
= 14206 9722
imp 5794 14207
imp 438 14208
+ 1019 10632
= 14210 473
imp 9896 14211
imp 438 14212
all 14213
+ 1036 10640
= 14215 250
imp 5802 14216
imp 478 14217
all 14218
all 14219
spec 2634 987 2635
spec 14220 303 14221
spec 14214 3124 14222
spec 14209 0 14223
mp 438 14224 544
mp 9890 14225 9992
= 5742 2788
imp 5977 14227
imp 2786 14228
spec 5987 988 5988
spec 14229 10619 14230
mp 1234 14231 1722
mp 10755 14232 10879
subst 5743 14205 9716 14226 14233
subst 4204 5741 9716 14234 6328
mp 14042 14204 14235
subst 14041 11352 10276 11487 14236
refl 14030
law 14238
subst 14040 14030 10276 14237 14239
+ 10276 2810
+ 10275 432
= 14242 10275
+ 6631 448
= 14244 6631
+ 10280 2816
= 14246 10280
imp 14245 14247
imp 2334 14248
+ 6640 467
= 14250 8
+ 6685 2823
= 14252 473
imp 14251 14253
imp 2334 14254
all 14255
+ 6652 489
= 14257 8
+ 6692 2831
= 14259 250
imp 14258 14260
imp 2354 14261
all 14262
all 14263
+ 6665 113
= 14265 8
+ 6700 582
= 14267 250
imp 14266 14268
imp 2354 14269
all 14270
all 14271
all 14272
spec 2388 10275 2401
spec 14273 432 14274
spec 14264 303 14275
spec 14256 10275 14276
spec 14249 0 14277
mp 2334 14278 2407
= 12616 6630
= 12618 10302
imp 14280 14281
imp 549 14282
= 12625 563
imp 12624 14284
imp 549 14285
all 14286
+ 6651 488
= 14288 8
+ 6731 572
= 14290 250
imp 14289 14291
imp 568 14292
all 14293
all 14294
+ 6664 113
= 14296 8
+ 6739 582
= 14298 250
imp 14297 14299
imp 568 14300
all 14301
all 14302
all 14303
spec 598 10274 611
spec 14304 431 14305
spec 14295 57 14306
spec 14287 10274 14307
spec 14283 8 14308
mp 549 14309 617
= 12653 10324
imp 10487 14311
imp 549 14312
= 12658 563
imp 10494 14314
imp 549 14315
all 14316
+ 6770 641
= 14318 250
imp 10502 14319
imp 568 14320
all 14321
all 14322
+ 6778 582
= 14324 250
imp 10511 14325
imp 568 14326
all 14327
all 14328
all 14329
spec 598 10273 611
spec 14330 430 14331
spec 14323 57 14332
spec 14317 10273 14333
spec 14313 20 14334
mp 549 14335 617
mp 10485 14336 10591
mp 12610 14310 14337
mp 14243 14279 14338
= 14031 10276
= 13972 6632
+ 6632 0
= 14038 14342
imp 6602 14343
imp 14341 14344
= 13995 8
+ 13995 1
= 14347 11
imp 6602 14348
imp 14346 14349
all 14350
= 14016 8
+ 14016 20
= 14353 11
imp 220 14354
imp 14352 14355
all 14356
all 14357
spec 227 14031 315
spec 14358 1 14359
spec 14351 10276 14360
spec 14345 2810 14361
= 13972 0
+ 57 13980
+ 57 13971
= 14365 0
+ 988 422
+ 987 421
= 14368 10275
+ 999 443
= 14370 6631
+ 1003 454
= 14372 10280
imp 14371 14373
imp 438 14374
+ 1015 462
= 14376 8
+ 1019 3993
= 14378 473
imp 14377 14379
imp 438 14380
all 14381
+ 1032 484
= 14383 8
+ 1036 4001
= 14385 250
imp 14384 14386
imp 478 14387
all 14388
all 14389
spec 2634 421 2635
spec 14390 303 14391
spec 14382 10275 14392
spec 14375 0 14393
mp 438 14394 544
= 12756 6630
= 12758 10302
imp 14396 14397
imp 858 14398
= 12765 563
imp 12764 14400
imp 858 14401
all 14402
+ 1031 483
= 14404 8
+ 1085 571
= 14406 250
imp 14405 14407
imp 876 14408
all 14409
all 14410
spec 2673 420 2674
spec 14411 57 14412
spec 14403 10274 14413
spec 14399 8 14414
mp 858 14415 912
= 12145 6629
= 12789 10324
imp 14417 14418
imp 858 14419
= 12794 563
imp 12153 14421
imp 858 14422
all 14423
+ 1030 482
= 14425 8
+ 1130 640
= 14427 250
imp 14426 14428
imp 876 14429
all 14430
all 14431
spec 2710 419 2711
spec 14432 57 14433
spec 14424 10273 14434
spec 14420 20 14435
mp 858 14436 912
= 12185 6628
= 12187 10346
imp 14438 14439
imp 858 14440
= 12194 563
imp 12193 14442
imp 858 14443
all 14444
+ 1029 481
= 14446 8
+ 1175 685
= 14448 250
imp 14447 14449
imp 876 14450
all 14451
all 14452
spec 2525 418 2526
spec 14453 57 14454
spec 14445 10272 14455
spec 14441 113 14456
mp 858 14457 912
spec 12218 128 12230
mp 858 14459 912
mp 2972 14460 3029
mp 12178 14458 14461
mp 12138 14437 14462
mp 12750 14416 14463
mp 14369 14395 14464
= 13980 422
= 13971 0
= 14365 2788
imp 14467 14468
imp 2786 14469
= 13994 0
+ 57 13994
= 14472 11
imp 14471 14473
imp 2792 14474
all 14475
spec 2804 13980 2805
spec 14476 988 14477
spec 14470 422 14478
mp 1234 14479 1722
= 13979 2329
= 13970 2565
= 13971 2568
imp 1259 14483
imp 14482 14484
= 13993 8
= 13994 11
imp 3804 14487
imp 14486 14488
all 14489
= 14014 8
+ 14014 20
= 14492 11
imp 220 14493
imp 14491 14494
all 14495
all 14496
spec 227 13979 315
spec 14497 243 14498
spec 14490 2329 14499
spec 14485 983 14500
= 13970 0
+ 11103 433
+ 2328 432
= 14504 2328
+ 2336 448
= 14506 2336
+ 11109 452
= 14508 2339
imp 14507 14509
imp 438 14510
+ 2345 467
= 14512 8
+ 11116 471
= 14514 473
imp 14513 14515
imp 438 14516
all 14517
+ 2356 489
= 14519 8
+ 11124 493
= 14521 250
imp 14520 14522
imp 478 14523
all 14524
all 14525
+ 54 2369
+ 14527 509
= 14528 250
imp 2371 14529
imp 478 14530
all 14531
all 14532
all 14533
spec 525 2328 538
spec 14534 432 14535
spec 14526 303 14536
spec 14518 2328 14537
spec 14511 0 14538
mp 438 14539 544
+ 2327 431
= 14541 2327
+ 2335 447
= 14543 2335
+ 2413 553
= 14545 2413
imp 14544 14546
imp 549 14547
+ 2344 466
= 14549 8
+ 2420 561
= 14551 563
imp 14550 14552
imp 549 14553
all 14554
+ 2355 488
= 14556 8
+ 2428 572
= 14558 250
imp 14557 14559
imp 568 14560
all 14561
all 14562
spec 2444 431 2445
spec 14563 57 14564
spec 14555 2327 14565
spec 14548 8 14566
mp 549 14567 617
+ 2455 624
= 14569 2455
imp 2683 14570
imp 549 14571
+ 2462 632
= 14573 563
imp 2689 14574
imp 549 14575
all 14576
+ 2470 641
= 14578 250
imp 2696 14579
imp 568 14580
all 14581
all 14582
spec 2486 430 2487
spec 14583 57 14584
spec 14577 985 14585
spec 14572 20 14586
mp 549 14587 617
mp 2681 14588 2780
mp 14542 14568 14589
mp 14505 14540 14590
= 13978 11103
+ 426 2336
= 318 14593
+ 14593 0
= 13970 14595
imp 2946 14596
imp 14594 14597
= 399 8
= 13993 11
imp 2951 14600
imp 14599 14601
all 14602
= 346 8
+ 346 20
= 14605 11
imp 220 14606
imp 14604 14607
all 14608
all 14609
spec 227 13978 315
spec 14610 298 14611
spec 14603 11103 14612
spec 14598 433 14613
= 318 0
+ 780 988
+ 779 987
= 14617 2328
+ 789 999
= 14619 2336
+ 793 1003
= 14621 11109
imp 14620 14622
imp 785 14623
+ 801 1015
= 14625 8
+ 805 1019
= 14627 807
imp 14626 14628
imp 785 14629
all 14630
+ 816 1032
= 14632 8
+ 820 1036
= 14634 250
imp 14633 14635
imp 812 14636
all 14637
all 14638
spec 9604 987 9605
spec 14639 1 14640
spec 14631 2328 14641
spec 14624 0 14642
mp 785 14643 853
+ 778 986
= 14645 2327
+ 788 998
= 14647 2335
+ 862 1068
= 14649 2413
imp 14648 14650
imp 549 14651
+ 800 1014
= 14653 8
+ 870 1076
= 14655 563
imp 14654 14656
imp 549 14657
all 14658
+ 815 1031
= 14660 8
+ 880 1085
= 14662 250
imp 14661 14663
imp 568 14664
all 14665
all 14666
spec 2877 986 2878
spec 14667 57 14668
spec 14659 2327 14669
spec 14652 8 14670
mp 549 14671 617
+ 915 1113
= 14673 2455
imp 6123 14674
imp 549 14675
+ 921 1121
= 14677 563
imp 10826 14678
imp 549 14679
all 14680
+ 928 1130
= 14682 250
imp 6131 14683
imp 568 14684
all 14685
all 14686
spec 1864 985 1865
spec 14687 57 14688
spec 14681 985 14689
spec 14676 20 14690
mp 549 14691 617
mp 10821 14692 10865
mp 14646 14672 14693
mp 14618 14644 14694
= 318 2947
imp 1238 14696
imp 2945 14697
= 399 11
imp 1238 14699
imp 244 14700
all 14701
spec 2962 57 2963
spec 14702 780 14703
spec 14698 988 14704
mp 952 14705 2081
mp 1234 14706 1722
subst 14615 14616 11103 14695 14707
mp 14592 14614 14708
mp 2943 14709 3117
subst 14502 14503 2329 14591 14710
mp 14481 14501 14711
mp 1235 14712 1667
subst 14467 2330 422 2562 14713
mp 14466 14480 14714
subst 14366 14367 10276 14465 14715
spec 230 13980 315
subst 14363 14364 10276 14716 14717
mp 14340 14362 14718
mp 10244 14719 10903
subst 14039 14241 10276 14339 14720
subst 14039 10276 14030 14240 14721
mp 14036 14037 14722
intro 14723
mp 13992 14034 14724
+ 13982 0
= 14726 13970
imp 14727 95
all 14728
imp 14729 95
+ 13997 0
= 14731 13993
imp 14732 95
all 14733
imp 14734 95
+ 13993 8
= 14003 14736
imp 14737 95
all 14738
imp 14739 95
imp 3822 14740
imp 14735 14741
+ 14053 0
= 14743 14014
imp 14744 95
all 14745
imp 14746 95
+ 14055 0
+ 14014 8
= 14748 14749
imp 14750 95
all 14751
imp 14752 95
imp 109 14753
imp 14747 14754
all 14755
+ 3633 241
+ 14757 0
= 14758 113
imp 14759 95
all 14760
imp 14761 95
+ 14757 20
+ 14763 0
= 14764 136
imp 14765 95
all 14766
imp 14767 95
imp 109 14768
imp 14762 14769
all 14770
all 14771
spec 145 14029 315
spec 14772 13979 14773
spec 14756 3895 14774
spec 14742 243 14775
= 8156 318
imp 14777 95
all 14778
imp 14779 95
= 3790 399
imp 14781 95
all 14782
imp 14783 95
+ 399 8
= 14731 14785
imp 14786 95
all 14787
imp 14788 95
imp 3674 14789
imp 14784 14790
= 3795 346
imp 14792 95
all 14793
imp 14794 95
+ 346 8
= 9098 14796
imp 14797 95
all 14798
imp 14799 95
imp 109 14800
imp 14795 14801
all 14802
+ 3633 0
= 14804 113
imp 14805 95
all 14806
imp 14807 95
+ 4794 0
= 14809 136
imp 14810 95
all 14811
imp 14812 95
imp 109 14813
imp 14808 14814
all 14815
all 14816
spec 145 243 315
spec 14817 13978 14818
spec 14803 21 14819
spec 14791 298 14820
= 243 13978
spec 11008 13978 11009
= 0 318
refl 13978
law 14825
subst 14824 13978 243 315 14826
mp 14822 14823 14827
mp 14780 14821 14828
mp 3659 14829 3732
mp 14730 14776 14830
mp 13967 14831 315
mp 13988 14725 14832
mp 13977 13981 14833
intro 14834
mp 13968 13969 14835
mp 10964 13963 14836
+ 8348 0
= 14838 3784
imp 14839 95
all 14840
imp 14841 95
imp 14842 95
= 8279 8
imp 14844 95
all 14845
imp 14846 95
imp 14847 95
imp 14848 13959
spec 217 243 315
spec 14849 305 14850
+ 13982 3784
s 14852
+ 14853 0
= 14854 14852
imp 14855 95
all 14856
imp 14857 95
+ 14029 305
spec 173 14859 315
+ 13970 8348
+ 14861 0
= 14862 14852
imp 14863 95
all 14864
imp 14865 95
= 14854 14861
imp 14867 95
all 14868
imp 14869 95
+ 13997 3816
s 14871
+ 14872 0
+ 13993 8278
= 14873 14874
imp 14875 95
all 14876
imp 14877 95
+ 14874 0
= 14879 8
imp 14880 95
all 14881
imp 14882 95
= 14873 8
imp 14884 95
all 14885
imp 14886 95
imp 14883 14887
imp 14878 14888
+ 14053 8333
s 14890
+ 14891 0
= 14892 20
imp 14893 95
all 14894
imp 14895 95
= 14892 8
imp 14897 95
all 14898
imp 14899 95
imp 109 14900
imp 14896 14901
all 14902
+ 13979 11027
s 14859
spec 126 14905 315
spec 14903 14904 14906
spec 14889 14859 14907
+ 14905 1
= 14909 14904
spec 14868 1 315
+ 14853 1
= 14912 0
= 0 14861
= 14861 0
+ 2329 777
+ 2328 776
= 14917 10275
+ 2336 787
= 14919 6631
+ 2339 792
= 14921 10280
imp 14920 14922
imp 2334 14923
+ 2345 799
= 14925 8
+ 2348 804
= 14927 473
imp 14926 14928
imp 2334 14929
all 14930
+ 2356 814
= 14932 8
+ 2359 819
= 14934 250
imp 14933 14935
imp 2354 14936
all 14937
all 14938
spec 2379 776 2402
spec 14939 303 14940
spec 14931 10275 14941
spec 14924 0 14942
mp 2334 14943 2407
+ 2327 775
= 14945 10274
+ 2335 786
= 14947 6630
+ 2413 861
= 14949 10302
imp 14948 14950
imp 549 14951
+ 2344 798
= 14953 8
+ 2420 869
= 14955 563
imp 14954 14956
imp 549 14957
all 14958
+ 2355 813
= 14960 8
+ 2428 879
= 14962 250
imp 14961 14963
imp 568 14964
all 14965
all 14966
spec 2444 775 2445
spec 14967 57 14968
spec 14959 10274 14969
spec 14952 8 14970
mp 549 14971 617
+ 2455 914
= 14973 10324
imp 14417 14974
imp 549 14975
+ 2462 920
= 14977 563
imp 12153 14978
imp 549 14979
all 14980
+ 2470 927
= 14982 250
imp 14426 14983
imp 568 14984
all 14985
all 14986
spec 2486 419 2487
spec 14987 57 14988
spec 14981 10273 14989
spec 14976 20 14990
mp 549 14991 617
mp 12138 14992 14462
mp 14946 14972 14993
mp 14918 14944 14994
= 11027 777
= 8348 0
= 14861 2568
imp 14997 14998
imp 14482 14999
= 14874 11
imp 8529 15001
imp 14486 15002
all 15003
spec 14497 11027 14498
spec 15004 2329 15005
spec 15000 777 15006
mp 14481 15007 14711
= 8542 0
+ 988 983
+ 987 982
= 15011 776
+ 1003 1002
= 15013 792
imp 8583 15014
imp 785 15015
= 8584 8
= 8586 807
imp 15017 15018
imp 785 15019
all 15020
= 8592 250
imp 8591 15022
imp 812 15023
all 15024
all 15025
spec 11282 982 11283
spec 15026 1 15027
spec 15021 776 15028
spec 15016 0 15029
mp 785 15030 853
+ 986 981
= 15032 775
+ 1068 1067
= 15034 861
imp 8611 15035
imp 785 15036
= 8612 8
= 8614 807
imp 15038 15039
imp 785 15040
all 15041
= 8620 250
imp 8619 15043
imp 812 15044
all 15045
all 15046
spec 9778 981 9779
spec 15047 1 15048
spec 15042 775 15049
spec 15037 8 15050
mp 785 15051 853
+ 1113 1112
= 15053 914
imp 2454 15054
imp 785 15055
= 8639 807
imp 2461 15057
imp 785 15058
all 15059
= 8643 250
imp 2469 15061
imp 812 15062
all 15063
all 15064
spec 9814 980 9815
spec 15065 1 15066
spec 15060 419 15067
spec 15056 20 15068
mp 785 15069 853
mp 2452 15070 2559
mp 15033 15052 15071
mp 15012 15031 15072
= 8542 2788
imp 1259 15074
imp 2786 15075
= 8543 11
imp 3804 15077
imp 2792 15078
all 15079
spec 2804 243 2805
spec 15080 988 15081
spec 15076 983 15082
mp 1234 15083 1722
mp 1235 15084 1667
subst 15009 15010 777 15073 15085
spec 230 243 315
subst 14997 11293 777 15086 15087
mp 14996 15008 15088
subst 14915 14916 10276 14995 15089
refl 14904
law 15091
subst 14914 14904 10276 15090 15092
= 14905 10276
= 14853 6632
= 14912 14342
imp 6602 15096
imp 15095 15097
= 14872 8
+ 14872 1
= 15100 11
imp 6602 15101
imp 15099 15102
all 15103
= 14891 8
+ 14891 20
= 15106 11
imp 220 15107
imp 15105 15108
all 15109
all 15110
spec 227 14905 315
spec 15111 1 15112
spec 15104 10276 15113
spec 15098 2810 15114
= 14853 0
+ 57 14859
+ 57 14852
= 15118 0
= 14859 422
= 14852 0
= 15118 2788
imp 15121 15122
imp 2786 15123
= 14871 0
+ 57 14871
= 15126 11
imp 15125 15127
imp 2792 15128
all 15129
spec 2804 14859 2805
spec 15130 988 15131
spec 15124 422 15132
mp 1234 15133 1722
+ 9323 10619
+ 9322 987
= 15136 421
+ 9333 999
= 15138 443
+ 9340 10625
= 15140 454
imp 15139 15141
imp 438 15142
+ 9348 1015
= 15144 8
+ 9355 10632
= 15146 473
imp 15145 15147
imp 438 15148
all 15149
+ 9363 1032
= 15151 8
+ 9370 10640
= 15153 250
imp 15152 15154
imp 478 15155
all 15156
all 15157
spec 9389 987 9390
spec 15158 303 15159
spec 15150 421 15160
spec 15143 0 15161
mp 438 15162 544
+ 9321 986
= 15164 420
+ 9332 998
= 15166 442
+ 9400 1068
= 15168 552
imp 15167 15169
imp 549 15170
+ 9347 1014
= 15172 8
+ 9409 1076
= 15174 563
imp 15173 15175
imp 549 15176
all 15177
+ 9362 1031
= 15179 8
+ 9418 1085
= 15181 250
imp 15180 15182
imp 568 15183
all 15184
all 15185
spec 9435 986 9436
spec 15186 57 15187
spec 15178 420 15188
spec 15171 8 15189
mp 549 15190 617
+ 9446 1113
= 15192 623
imp 1111 15193
imp 549 15194
+ 9455 1121
= 15196 563
imp 1119 15197
imp 549 15198
all 15199
+ 9464 1130
= 15201 250
imp 1128 15202
imp 568 15203
all 15204
all 15205
spec 9479 985 9480
spec 15206 57 15207
spec 15200 419 15208
spec 15195 20 15209
mp 549 15210 617
mp 1109 15211 1230
mp 15165 15191 15212
mp 15137 15163 15213
= 14852 9551
imp 5977 15215
imp 14044 15216
= 14871 11
imp 5982 15218
imp 14048 15219
all 15220
spec 14060 305 14061
spec 15221 9323 15222
spec 15217 10619 15223
mp 14043 15224 14203
mp 10755 15225 10879
subst 15121 15135 422 15214 15226
mp 15120 15134 15227
subst 15119 14367 10276 14465 15228
spec 230 14859 315
subst 15116 15117 10276 15229 15230
mp 15094 15115 15231
mp 10244 15232 10903
subst 14913 14241 10276 14339 15233
subst 14913 10276 14904 15093 15234
mp 14910 14911 15235
intro 15236
mp 14870 14908 15237
+ 13970 0
= 15239 13982
imp 15240 95
all 15241
imp 15242 95
+ 13993 0
= 15244 13997
imp 15245 95
all 15246
imp 15247 95
+ 13997 8
= 14879 15249
imp 15250 95
all 15251
imp 15252 95
imp 14847 15253
imp 15248 15254
+ 14014 0
= 15256 14053
imp 15257 95
all 15258
imp 15259 95
+ 14492 0
+ 14053 8
= 15261 15262
imp 15263 95
all 15264
imp 15265 95
imp 109 15266
imp 15260 15267
all 15268
+ 364 3877
+ 15270 0
= 15271 113
imp 15272 95
all 15273
imp 15274 95
+ 15270 20
+ 15276 0
= 15277 136
imp 15278 95
all 15279
imp 15280 95
imp 109 15281
imp 15275 15282
all 15283
all 15284
spec 145 13979 315
spec 15285 14029 15286
spec 15269 11027 15287
spec 15255 305 15288
+ 333 0
= 15290 221
imp 15291 95
all 15292
imp 15293 95
+ 318 0
= 15295 320
imp 15296 95
all 15297
imp 15298 95
= 11611 241
imp 15300 95
all 15301
imp 15302 95
= 9056 8
imp 15304 95
all 15305
imp 15306 95
= 15244 8171
imp 15308 95
all 15309
imp 15310 95
imp 15307 15311
imp 15303 15312
= 3660 760
imp 15314 95
all 15315
imp 15316 95
+ 14605 0
+ 760 8
= 15318 15319
imp 15320 95
all 15321
imp 15322 95
imp 109 15323
imp 15317 15324
all 15325
= 3665 113
imp 15327 95
all 15328
imp 15329 95
+ 364 20
+ 15331 0
= 15332 136
imp 15333 95
all 15334
imp 15335 95
imp 109 15336
imp 15330 15337
all 15338
all 15339
spec 145 13978 315
spec 15340 243 15341
spec 15326 298 15342
spec 15313 21 15343
= 13978 243
= 11611 8
imp 15346 95
all 15347
imp 15348 95
imp 14615 15349
spec 111 13978 315
spec 15350 243 15351
mp 15345 15352 315
mp 15299 15344 15353
= 298 21
imp 2946 15307
spec 111 298 315
spec 15356 21 15357
subst 3723 21 298 315 3725
mp 15355 15358 15359
mp 15294 15354 15360
mp 15243 15289 15361
mp 14842 15362 315
mp 14866 15238 15363
mp 14858 14860 15364
intro 15365
mp 14843 14851 15366
mp 11567 14837 15367
mp 306 13955 15368
intro 15369
mp 324 315 15370
intro 15371
gen 15372
mp 301 315 15373
intro 15374
dne 15375
intro 15376
mp 310 315 15377
spec 9198 0 315
spec 9219 298 9220
s 333
+ 15381 0
= 15382 221
imp 15383 95
all 15384
imp 15385 95
imp 15386 95
s 359
+ 15388 0
= 15389 8
imp 15390 95
all 15391
imp 15392 95
imp 15393 95
= 11 359
imp 15395 95
all 15396
imp 15397 95
imp 15394 15398
spec 217 298 315
spec 15399 21 15400
+ 320 3784
+ 15402 221
s 15403
+ 15404 0
= 15405 15403
imp 15406 95
all 15407
imp 15408 95
+ 243 305
+ 15410 21
spec 173 15411 315
+ 318 320
+ 15413 15381
+ 15414 0
= 15415 15403
imp 15416 95
all 15417
imp 15418 95
= 15405 15414
imp 15420 95
all 15421
imp 15422 95
+ 241 3816
+ 15424 243
s 15425
+ 15426 0
+ 399 241
+ 15428 15388
= 15427 15429
imp 15430 95
all 15431
imp 15432 95
+ 15429 0
= 15434 8
imp 15435 95
all 15436
imp 15437 95
= 15427 8
imp 15439 95
all 15440
imp 15441 95
imp 15438 15442
imp 15433 15443
+ 760 8333
+ 15445 320
s 15446
+ 15447 0
= 15448 20
imp 15449 95
all 15450
imp 15451 95
= 15448 8
imp 15453 95
all 15454
imp 15455 95
imp 109 15456
imp 15452 15457
all 15458
+ 13978 243
s 298
+ 15460 15461
s 15411
spec 126 15463 315
spec 15459 15462 15464
spec 15444 15411 15465
+ 15463 1
= 15467 15462
spec 15421 1 315
+ 15404 1
= 15470 0
= 0 15414
= 15414 0
+ 425 10619
+ 421 987
= 15475 10275
+ 451 10625
= 15477 10280
imp 8782 15478
imp 438 15479
= 8783 8
+ 470 10632
= 15482 473
imp 15481 15483
imp 438 15484
all 15485
+ 492 10640
= 15487 250
imp 8790 15488
imp 478 15489
all 15490
all 15491
spec 516 987 539
spec 15492 303 15493
spec 15486 10275 15494
spec 15480 0 15495
mp 438 15496 544
+ 420 986
= 15498 10274
+ 552 1068
= 15500 10302
imp 8810 15501
imp 549 15502
= 8811 8
= 8813 563
imp 15504 15505
imp 549 15506
all 15507
= 8819 250
imp 8818 15509
imp 568 15510
all 15511
all 15512
spec 589 986 612
spec 15513 57 15514
spec 15508 10274 15515
spec 15503 8 15516
mp 549 15517 617
+ 623 1113
= 15519 10324
imp 8838 15520
imp 549 15521
= 8841 563
imp 10702 15523
imp 549 15524
all 15525
= 8847 250
imp 8846 15527
imp 568 15528
all 15529
all 15530
spec 657 985 658
spec 15531 57 15532
spec 15526 10273 15533
spec 15522 20 15534
mp 549 15535 617
mp 10697 15536 10751
mp 15499 15518 15537
mp 15476 15497 15538
= 15461 10619
= 15460 425
= 15413 747
= 15381 0
= 15414 750
imp 15543 15544
imp 15542 15545
= 15428 8
= 15388 0
= 15429 11
imp 15548 15549
imp 15547 15550
all 15551
+ 346 760
= 15553 8
+ 15553 20
= 15555 11
imp 220 15556
imp 15554 15557
all 15558
all 15559
spec 227 15460 315
spec 15560 15461 15561
spec 15552 425 15562
spec 15546 10619 15563
= 15413 0
+ 11103 983
+ 11109 1002
= 15567 451
imp 2338 15568
imp 785 15569
+ 11116 1018
= 15571 807
imp 2347 15572
imp 785 15573
all 15574
+ 11124 1035
= 15576 250
imp 2358 15577
imp 812 15578
all 15579
all 15580
+ 14527 582
= 15582 250
imp 2371 15583
imp 812 15584
all 15585
all 15586
all 15587
spec 846 2328 847
spec 15588 982 15589
spec 15581 1 15590
spec 15575 421 15591
spec 15570 0 15592
mp 785 15593 853
mp 2332 15594 2561
= 15413 14595
imp 1259 15596
imp 14594 15597
= 15428 11
imp 3804 15599
imp 14599 15600
all 15601
spec 14610 243 14611
spec 15602 11103 15603
spec 15598 983 15604
mp 14592 15605 14708
mp 1235 15606 1667
subst 15565 15566 425 15595 15607
mp 15541 15564 15608
+ 57 298
+ 57 333
= 15611 0
+ 988 433
+ 1003 452
= 15614 10625
imp 7876 15615
imp 438 15616
+ 1019 471
= 15618 473
imp 10024 15619
imp 438 15620
all 15621
+ 1036 493
= 15623 250
imp 7884 15624
imp 478 15625
all 15626
all 15627
spec 2634 432 2635
spec 15628 303 15629
spec 15622 987 15630
spec 15617 0 15631
mp 438 15632 544
mp 10019 15633 10089
= 15611 2788
imp 2946 15635
imp 2786 15636
+ 57 359
= 15638 11
imp 2951 15639
imp 2792 15640
all 15641
spec 2804 298 2805
spec 15642 988 15643
spec 15637 433 15644
mp 1234 15645 1722
mp 2943 15646 3117
subst 15612 15613 10619 15634 15647
spec 230 298 315
subst 15543 15610 10619 15648 15649
mp 15540 15609 15650
subst 15473 15474 10276 15539 15651
refl 15462
law 15653
subst 15472 15462 10276 15652 15654
= 15463 10276
= 15404 6632
= 15470 14342
imp 6602 15658
imp 15657 15659
= 15426 8
+ 15426 1
= 15662 11
imp 6602 15663
imp 15661 15664
all 15665
= 15447 8
+ 15447 20
= 15668 11
imp 220 15669
imp 15667 15670
all 15671
all 15672
spec 227 15463 315
spec 15673 1 15674
spec 15666 10276 15675
spec 15660 2810 15676
= 15404 0
+ 57 15411
+ 57 15403
= 15680 0
= 15411 422
= 15403 0
= 15680 2788
imp 15683 15684
imp 2786 15685
= 15425 0
+ 57 15425
= 15688 11
imp 15687 15689
imp 2792 15690
all 15691
spec 2804 15411 2805
spec 15692 988 15693
spec 15686 422 15694
mp 1234 15695 1722
+ 304 776
+ 15697 780
+ 304 787
+ 15699 793
= 15700 454
imp 791 15701
imp 2334 15702
+ 304 799
+ 15704 805
= 15705 473
imp 803 15706
imp 2334 15707
all 15708
+ 304 814
+ 15710 820
= 15711 250
imp 818 15712
imp 2354 15713
all 15714
all 15715
+ 304 828
+ 15717 582
= 15718 250
imp 830 15719
imp 2354 15720
all 15721
all 15722
all 15723
spec 2388 776 2401
spec 15724 779 15725
spec 15716 303 15726
spec 15709 421 15727
spec 15703 0 15728
mp 2334 15729 2407
mp 783 15730 950
= 15410 15697
+ 2085 787
= 15402 15733
+ 15733 0
= 15403 15735
imp 956 15736
imp 15734 15737
= 15424 8
= 15425 11
imp 962 15740
imp 15739 15741
all 15742
= 15445 8
+ 15445 20
= 15745 11
imp 220 15746
imp 15744 15747
all 15748
all 15749
spec 227 15410 315
spec 15750 21 15751
spec 15743 15697 15752
spec 15738 780 15753
= 15402 0
+ 983 10619
+ 1002 10625
= 15757 15699
imp 1001 15758
imp 438 15759
+ 1018 10632
= 15761 473
imp 1017 15762
imp 438 15763
all 15764
+ 1035 10640
= 15766 250
imp 1034 15767
imp 478 15768
all 15769
all 15770
+ 1049 509
= 15772 250
imp 1048 15773
imp 478 15774
all 15775
all 15776
all 15777
spec 525 982 538
spec 15778 987 15779
spec 15771 303 15780
spec 15765 776 15781
spec 15760 0 15782
mp 438 15783 544
mp 991 15784 1232
= 15402 1239
imp 5977 15786
imp 1237 15787
= 15424 11
imp 5982 15789
imp 1243 15790
all 15791
spec 1254 305 1255
spec 15792 983 15793
spec 15788 10619 15794
mp 1235 15795 1667
mp 10755 15796 10879
subst 15755 15756 15697 15785 15797
mp 15732 15754 15798
mp 952 15799 2081
subst 15683 15698 422 15731 15800
mp 15682 15696 15801
subst 15681 14367 10276 14465 15802
spec 230 15411 315
subst 15678 15679 10276 15803 15804
mp 15656 15677 15805
mp 10244 15806 10903
subst 15471 14241 10276 14339 15807
subst 15471 10276 15462 15655 15808
mp 15468 15469 15809
intro 15810
mp 15423 15466 15811
+ 15413 0
= 15813 15402
imp 15814 95
all 15815
imp 15816 95
+ 15428 0
= 15818 15424
imp 15819 95
all 15820
imp 15821 95
+ 15424 8
= 15434 15823
imp 15824 95
all 15825
imp 15826 95
imp 15393 15827
imp 15822 15828
+ 15553 0
= 15830 15445
imp 15831 95
all 15832
imp 15833 95
+ 15555 0
+ 15445 8
= 15835 15836
imp 15837 95
all 15838
imp 15839 95
imp 109 15840
imp 15834 15841
all 15842
+ 364 3633
+ 15844 0
= 15845 113
imp 15846 95
all 15847
imp 15848 95
+ 15844 20
+ 15850 0
= 15851 136
imp 15852 95
all 15853
imp 15854 95
imp 109 15855
imp 15849 15856
all 15857
all 15858
spec 145 15460 315
spec 15859 15410 15860
spec 15843 15461 15861
spec 15829 21 15862
= 15818 8171
imp 15864 95
all 15865
imp 15866 95
imp 10972 15867
imp 15303 15868
spec 15326 243 15342
spec 15869 305 15870
mp 15299 15871 15353
mp 10964 15872 11011
mp 15817 15863 15873
mp 15386 15874 315
mp 15419 15812 15875
mp 15409 15412 15876
intro 15877
mp 15387 15401 15878
mp 3659 15380 15879
= 11021 333
imp 15881 95
all 15882
imp 15883 95
imp 15884 95
spec 11034 298 11035
+ 15413 333
s 15887
+ 15888 0
= 15889 15887
imp 15890 95
all 15891
imp 15892 95
+ 15460 298
spec 173 15894 315
+ 15402 11020
+ 15896 0
= 15897 15887
imp 15898 95
all 15899
imp 15900 95
= 15889 15896
imp 15902 95
all 15903
imp 15904 95
+ 15428 359
s 15906
+ 15907 0
+ 15424 11027
= 15908 15909
imp 15910 95
all 15911
imp 15912 95
+ 15909 0
= 15914 8
imp 15915 95
all 15916
imp 15917 95
= 15908 8
imp 15919 95
all 15920
imp 15921 95
imp 15918 15922
imp 15913 15923
+ 15553 383
s 15925
+ 15926 0
= 15927 20
imp 15928 95
all 15929
imp 15930 95
= 15927 8
imp 15932 95
all 15933
imp 15934 95
imp 109 15935
imp 15931 15936
all 15937
+ 15410 11090
s 15894
spec 126 15940 315
spec 15938 15939 15941
spec 15924 15894 15942
+ 15940 1
= 15944 15939
spec 15903 1 315
+ 15888 1
= 15947 0
= 0 15896
= 15896 0
+ 15697 11103
+ 776 2328
= 15952 10275
+ 787 2336
= 15954 6631
+ 15699 11109
= 15956 10280
imp 15955 15957
imp 2334 15958
+ 799 2345
= 15960 8
+ 15704 11116
= 15962 473
imp 15961 15963
imp 2334 15964
all 15965
+ 814 2356
= 15967 8
+ 15710 11124
= 15969 250
imp 15968 15970
imp 2354 15971
all 15972
all 15973
spec 15724 2328 15725
spec 15974 303 15975
spec 15966 10275 15976
spec 15959 0 15977
mp 2334 15978 2407
= 13437 6630
= 13439 10302
imp 15980 15981
imp 858 15982
= 13446 563
imp 13445 15984
imp 858 15985
all 15986
+ 813 2355
= 15988 8
+ 879 2428
= 15990 250
imp 15989 15991
imp 876 15992
all 15993
all 15994
spec 897 2327 907
spec 15995 57 15996
spec 15987 10274 15997
spec 15983 8 15998
mp 858 15999 912
= 13465 10324
imp 8838 16001
imp 858 16002
= 13470 563
imp 10702 16004
imp 858 16005
all 16006
+ 927 2470
= 16008 250
imp 8846 16009
imp 876 16010
all 16011
all 16012
spec 942 985 943
spec 16013 57 16014
spec 16007 10273 16015
spec 16003 20 16016
mp 858 16017 912
mp 10697 16018 10751
mp 13431 16000 16019
mp 15953 15979 16020
= 15896 15735
imp 11244 16022
imp 15734 16023
= 15909 11
imp 11248 16025
imp 15739 16026
all 16027
spec 15750 11090 15751
spec 16028 15697 16029
spec 16024 11103 16030
mp 15732 16031 15798
mp 11243 16032 11305
subst 15950 15951 10276 16021 16033
refl 15939
law 16035
subst 15949 15939 10276 16034 16036
= 15940 10276
= 15888 6632
= 15947 14342
imp 6602 16040
imp 16039 16041
= 15907 8
+ 15907 1
= 16044 11
imp 6602 16045
imp 16043 16046
all 16047
= 15926 8
+ 15926 20
= 16050 11
imp 220 16051
imp 16049 16052
all 16053
all 16054
spec 227 15940 315
spec 16055 1 16056
spec 16048 10276 16057
spec 16042 2810 16058
= 15888 0
+ 57 15894
+ 57 15887
= 16062 0
= 15894 422
= 15887 0
= 16062 2788
imp 16065 16066
imp 2786 16067
= 15906 0
+ 57 15906
= 16070 11
imp 16069 16071
imp 2792 16072
all 16073
spec 2804 15894 2805
spec 16074 988 16075
spec 16068 422 16076
mp 1234 16077 1722
= 15887 750
imp 2946 16079
imp 15542 16080
= 15906 11
imp 2951 16082
imp 15547 16083
all 16084
spec 15560 298 15561
spec 16085 425 16086
spec 16081 433 16087
mp 15541 16088 15608
mp 2943 16089 3117
subst 16065 434 422 744 16090
mp 16064 16078 16091
subst 16063 14367 10276 14465 16092
spec 230 15894 315
subst 16060 16061 10276 16093 16094
mp 16038 16059 16095
mp 10244 16096 10903
subst 15948 14241 10276 14339 16097
subst 15948 10276 15939 16037 16098
mp 15945 15946 16099
intro 16100
mp 15905 15943 16101
+ 15402 0
= 16103 15413
imp 16104 95
all 16105
imp 16106 95
+ 15424 0
= 16108 15428
imp 16109 95
all 16110
imp 16111 95
+ 15428 8
= 15914 16113
imp 16114 95
all 16115
imp 16116 95
imp 11032 16117
imp 16112 16118
+ 15445 0
= 16120 15553
imp 16121 95
all 16122
imp 16123 95
+ 15745 0
+ 15553 8
= 16125 16126
imp 16127 95
all 16128
imp 16129 95
imp 109 16130
imp 16124 16131
all 16132
+ 3633 11543
+ 16134 0
= 16135 113
imp 16136 95
all 16137
imp 16138 95
+ 16134 20
+ 16140 0
= 16141 136
imp 16142 95
all 16143
imp 16144 95
imp 109 16145
imp 16139 16146
all 16147
all 16148
spec 145 15410 315
spec 16149 15460 16150
spec 16133 11090 16151
spec 16119 298 16152
= 16108 14785
imp 16154 95
all 16155
imp 16156 95
imp 11572 16157
imp 14784 16158
spec 14803 305 14819
spec 16159 243 16160
mp 14780 16161 14828
mp 11567 16162 11590
mp 16107 16153 16163
mp 15884 16164 315
mp 15901 16102 16165
mp 15893 15895 16166
intro 16167
mp 15885 15886 16168
mp 15294 15880 16169
mp 299 15379 16170
intro 16171
mp 9200 315 16172
intro 16173
gen 16174
mp 308 315 16175
intro 16176
dne 16177
intro 16178
mp 311 15378 16179
intro 16180
intro 16181
= 3670 13978
imp 16183 95
all 16184
imp 16185 95
+ 13978 0
= 16187 243
imp 16188 95
all 16189
imp 16190 95
= 15295 8
imp 16192 95
all 16193
imp 16194 95
imp 319 95
all 16196
imp 16197 95
= 13978 0
imp 16198 16199
imp 16195 16200
spec 206 13953 315
spec 16201 221 16202
= 11028 13978
imp 16204 95
all 16205
imp 16206 95
imp 16207 95
= 14838 8
imp 16209 95
all 16210
imp 16211 95
imp 16212 95
= 11 320
imp 16214 95
all 16215
imp 16216 95
imp 16213 16217
spec 217 221 315
spec 16218 13953 16219
+ 407 13978
s 16221
+ 16222 0
= 16223 16221
imp 16224 95
all 16225
imp 16226 95
+ 20 113
+ 16228 13953
spec 173 16229 315
+ 8 57
+ 20 16231
+ 16232 11027
+ 16233 0
= 16234 16221
imp 16235 95
all 16236
imp 16237 95
= 16223 16233
imp 16239 95
all 16240
imp 16241 95
+ 411 318
s 16243
+ 16244 0
+ 20 57
+ 113 16246
+ 16247 8348
= 16245 16248
imp 16249 95
all 16250
imp 16251 95
+ 16248 0
= 16253 8
imp 16254 95
all 16255
imp 16256 95
= 16245 8
imp 16258 95
all 16259
imp 16260 95
imp 16257 16261
imp 16252 16262
+ 2573 399
s 16264
+ 16265 0
= 16266 20
imp 16267 95
all 16268
imp 16269 95
= 16266 8
imp 16271 95
all 16272
imp 16273 95
imp 109 16274
imp 16270 16275
all 16276
+ 8 4189
+ 16278 11020
s 16229
spec 126 16280 315
spec 16277 16279 16281
spec 16263 16229 16282
+ 16280 1
= 16284 16279
spec 16240 1 315
+ 16222 1
= 16287 0
= 0 16233
= 16233 0
+ 13426 12093
+ 13425 12092
= 16292 11724
+ 13432 12100
= 16294 11742
imp 14946 16295
imp 549 16296
= 14947 8
= 14949 563
imp 16298 16299
imp 549 16300
all 16301
= 14955 250
imp 14954 16303
imp 568 16304
all 16305
all 16306
+ 2355 113
= 16308 8
+ 2428 582
= 16310 250
imp 16309 16311
imp 568 16312
all 16313
all 16314
all 16315
spec 598 13425 611
spec 16316 12092 16317
spec 16307 57 16318
spec 16302 11724 16319
spec 16297 0 16320
mp 549 16321 617
+ 13459 12140
= 16323 11783
imp 12138 16324
imp 549 16325
= 14973 563
imp 12146 16327
imp 549 16328
all 16329
= 14977 250
imp 12153 16331
imp 568 16332
all 16333
all 16334
+ 2470 582
= 16336 250
imp 12161 16337
imp 568 16338
all 16339
all 16340
all 16341
spec 598 12087 611
spec 16342 12091 16343
spec 16335 57 16344
spec 16330 11723 16345
spec 16326 8 16346
mp 549 16347 617
mp 12136 16348 12234
mp 16293 16322 16349
= 11020 12093
= 16278 13426
= 16232 2328
+ 2328 0
= 16233 16354
imp 11248 16355
imp 16353 16356
= 16247 8
= 16248 11
imp 14997 16359
imp 16358 16360
all 16361
+ 113 57
+ 128 16363
= 16364 8
+ 16364 20
= 16366 11
imp 220 16367
imp 16365 16368
all 16369
all 16370
spec 227 16278 315
spec 16371 11020 16372
spec 16362 13426 16373
spec 16357 12093 16374
= 16232 0
+ 61 12088
+ 11903 16377
+ 11730 12088
= 16379 13425
+ 61 986
+ 11909 16381
= 16382 13432
imp 14646 16383
imp 858 16384
= 14647 8
+ 61 998
+ 1791 16387
= 16388 563
imp 16386 16389
imp 858 16390
all 16391
+ 61 1014
+ 1799 16393
= 16394 250
imp 14654 16395
imp 876 16396
all 16397
all 16398
spec 11931 12088 11932
spec 16399 57 16400
spec 16392 13425 16401
spec 16385 0 16402
mp 858 16403 912
+ 11729 12087
= 16405 12087
+ 11780 12139
= 16407 13459
imp 10821 16408
imp 549 16409
= 6122 8
= 14673 563
imp 16411 16412
imp 549 16413
all 16414
= 14677 250
imp 10826 16416
imp 568 16417
all 16418
all 16419
spec 11810 12087 11811
spec 16420 57 16421
spec 16415 12087 16422
spec 16410 8 16423
mp 549 16424 617
+ 11728 12086
= 16426 12086
+ 11821 12179
= 16428 12179
imp 10842 16429
imp 785 16430
= 6159 8
= 10843 807
imp 16432 16433
imp 785 16434
all 16435
= 6163 250
imp 10847 16437
imp 812 16438
all 16439
all 16440
spec 11982 12086 11983
spec 16441 1 16442
spec 16436 12086 16443
spec 16431 20 16444
mp 785 16445 853
spec 6190 113 6202
mp 785 16447 853
mp 858 16448 912
mp 16427 16446 16449
mp 16406 16425 16450
mp 16380 16404 16451
= 4189 16377
= 16231 0
= 16232 11998
imp 16454 16455
imp 11997 16456
= 16246 0
= 16247 11
imp 16458 16459
imp 219 16460
all 16461
spec 7637 4189 7638
spec 16462 11903 16463
spec 16457 16377 16464
mp 11996 16465 12051
+ 11905 12089
+ 11904 12088
= 16468 12088
+ 11910 12099
= 16470 16381
imp 10800 16471
imp 549 16472
= 6083 8
+ 1792 1068
= 16475 563
imp 16474 16476
imp 549 16477
all 16478
+ 1800 1076
= 16480 250
imp 10805 16481
imp 568 16482
all 16483
all 16484
+ 488 113
= 16486 8
+ 1809 582
= 16488 250
imp 16487 16489
imp 568 16490
all 16491
all 16492
all 16493
spec 598 11904 611
spec 16494 12088 16495
spec 16485 57 16496
spec 16479 12088 16497
spec 16473 0 16498
mp 549 16499 617
+ 11940 12139
= 16501 12139
imp 10821 16502
imp 785 16503
= 10822 807
imp 16411 16505
imp 785 16506
all 16507
= 6126 250
imp 10826 16509
imp 812 16510
all 16511
all 16512
+ 641 582
= 16514 250
imp 11803 16515
imp 812 16516
all 16517
all 16518
all 16519
spec 846 11729 847
spec 16520 12087 16521
spec 16513 1 16522
spec 16508 12087 16523
spec 16504 8 16524
mp 785 16525 853
mp 16406 16526 16450
mp 16469 16500 16527
= 8 1728
+ 1728 0
= 16231 16530
imp 1238 16531
imp 16529 16532
= 16246 11
imp 1238 16534
imp 40 16535
all 16536
spec 226 57 3111
spec 16537 11905 16538
spec 16533 12089 16539
mp 11995 16540 12079
mp 12238 16541 12262
subst 16454 16467 16377 16528 16542
mp 16453 16466 16543
subst 16376 16378 13426 16452 16544
mp 16352 16375 16545
= 11293 0
+ 12089 12267
+ 12088 12266
= 16549 12092
+ 12099 12271
= 16551 12100
imp 15033 16552
imp 785 16553
= 8610 8
= 15034 807
imp 16555 16556
imp 785 16557
all 16558
= 8614 250
imp 15038 16560
imp 812 16561
all 16562
all 16563
spec 12128 12266 12129
spec 16564 1 16565
spec 16559 12092 16566
spec 16554 0 16567
mp 785 16568 853
+ 12087 12265
= 16570 12091
+ 12139 12303
= 16572 12140
imp 2452 16573
imp 785 16574
= 2453 8
= 15053 807
imp 16576 16577
imp 785 16578
all 16579
= 8639 250
imp 2461 16581
imp 812 16582
all 16583
all 16584
spec 12168 12265 12169
spec 16585 1 16586
spec 16580 12091 16587
spec 16575 8 16588
mp 785 16589 853
+ 12179 12335
= 16591 12180
imp 2494 16592
imp 858 16593
= 2497 563
imp 13056 16595
imp 858 16596
all 16597
= 2503 250
imp 2502 16599
imp 876 16600
all 16601
all 16602
spec 12208 12264 12209
spec 16603 57 16604
spec 16598 12090 16605
spec 16594 20 16606
mp 858 16607 912
mp 13050 16608 13086
mp 16571 16590 16609
mp 16550 16569 16610
= 11293 12240
imp 962 16612
imp 1669 16613
= 8542 11
imp 1259 16615
imp 2792 16616
all 16617
spec 2804 221 2805
spec 16618 12089 16619
spec 16614 12267 16620
mp 12238 16621 12262
mp 12371 16622 12592
subst 16547 16548 12093 16611 16623
spec 230 221 315
subst 11248 11258 12093 16624 16625
mp 16351 16546 16626
subst 16290 16291 11725 16350 16627
refl 16279
law 16629
subst 16289 16279 11725 16628 16630
= 16280 11725
= 16222 10275
= 16287 12719
imp 6602 16634
imp 16633 16635
= 16244 8
+ 16244 1
= 16638 11
imp 6602 16639
imp 16637 16640
all 16641
= 16265 8
+ 16265 20
= 16644 11
imp 220 16645
imp 16643 16646
all 16647
all 16648
spec 227 16280 315
spec 16649 1 16650
spec 16642 11725 16651
spec 16636 12605 16652
= 16222 0
+ 57 16229
+ 57 16221
= 16656 0
= 16229 12745
= 16221 0
= 16656 12240
imp 16659 16660
imp 1669 16661
= 16243 0
+ 57 16243
= 16664 11
imp 16663 16665
imp 2792 16666
all 16667
spec 2804 16229 2805
spec 16668 12089 16669
spec 16662 12745 16670
mp 12238 16671 12262
+ 12267 13426
+ 12266 13425
= 16674 12744
+ 981 2327
= 16676 420
+ 12271 13432
= 16678 12751
imp 16677 16679
imp 858 16680
+ 994 2335
= 16682 8
+ 1067 2413
= 16684 563
imp 16683 16685
imp 858 16686
all 16687
+ 1010 2344
= 16689 8
+ 1075 2420
= 16691 250
imp 16690 16692
imp 876 16693
all 16694
all 16695
+ 1084 890
= 16697 250
imp 12287 16698
imp 876 16699
all 16700
all 16701
all 16702
spec 905 12266 906
spec 16703 13425 16704
spec 16696 57 16705
spec 16688 12744 16706
spec 16681 0 16707
mp 858 16708 912
+ 12303 13459
= 16710 12784
imp 1109 16711
imp 858 16712
+ 1112 2455
= 16714 563
imp 12308 16715
imp 858 16716
all 16717
+ 1120 2462
= 16719 250
imp 1119 16720
imp 876 16721
all 16722
all 16723
+ 1129 890
= 16725 250
imp 12319 16726
imp 876 16727
all 16728
all 16729
all 16730
spec 905 12265 906
spec 16731 12087 16732
spec 16724 57 16733
spec 16718 12091 16734
spec 16713 8 16735
mp 858 16736 912
mp 12302 16737 12368
mp 16675 16709 16738
= 13953 13426
= 16228 12267
= 407 982
= 16221 12373
imp 16199 16743
imp 16742 16744
= 411 8
= 16243 11
imp 14615 16747
imp 16746 16748
all 16749
= 2573 8
+ 2573 20
= 16752 11
imp 220 16753
imp 16751 16754
all 16755
all 16756
spec 227 16228 315
spec 16757 13953 16758
spec 16750 12267 16759
spec 16745 13426 16760
= 407 0
+ 12389 12386
+ 12388 12385
= 16764 12266
+ 12394 12393
= 16766 12271
imp 3418 16767
imp 785 16768
= 3419 8
= 3421 807
imp 16770 16771
imp 785 16772
all 16773
= 3427 250
imp 3426 16775
imp 812 16776
all 16777
all 16778
+ 1304 113
= 16780 8
+ 1357 582
= 16782 250
imp 16781 16783
imp 812 16784
all 16785
all 16786
all 16787
spec 846 12388 847
spec 16788 12385 16789
spec 16779 1 16790
spec 16774 12266 16791
spec 16769 0 16792
mp 785 16793 853
+ 12387 12384
= 16795 12265
+ 12427 12426
= 16797 12303
imp 3457 16798
imp 785 16799
= 3458 8
= 3460 807
imp 16801 16802
imp 785 16803
all 16804
= 3466 250
imp 3465 16806
imp 812 16807
all 16808
all 16809
+ 1303 113
= 16811 8
+ 1402 582
= 16813 250
imp 16812 16814
imp 812 16815
all 16816
all 16817
all 16818
spec 846 12387 847
spec 16819 12384 16820
spec 16810 1 16821
spec 16805 12265 16822
spec 16800 8 16823
mp 785 16824 853
+ 11728 12264
= 16826 12264
+ 12460 12459
= 16828 12335
imp 3496 16829
imp 549 16830
= 3497 8
= 3499 563
imp 16832 16833
imp 549 16834
all 16835
= 3505 250
imp 3504 16837
imp 568 16838
all 16839
all 16840
+ 1447 582
= 16842 250
imp 11843 16843
imp 568 16844
all 16845
all 16846
all 16847
spec 598 11728 611
spec 16848 12264 16849
spec 16841 57 16850
spec 16836 12264 16851
spec 16831 20 16852
mp 549 16853 617
spec 3535 113 3555
mp 858 16855 912
mp 785 16856 853
mp 16827 16854 16857
mp 16796 16825 16858
mp 16765 16794 16859
= 113 1266
+ 1266 0
= 407 16862
imp 1496 16863
imp 16861 16864
= 411 11
imp 1502 16866
imp 1949 16867
all 16868
spec 1961 113 1962
spec 16869 12389 16870
spec 16865 12386 16871
mp 12494 16872 12590
mp 12495 16873 12549
subst 16762 16763 12267 16860 16874
mp 16741 16761 16875
+ 11731 12089
+ 11739 12099
= 16878 13432
imp 14646 16879
imp 549 16880
= 14649 563
imp 16386 16882
imp 549 16883
all 16884
= 14655 250
imp 14654 16886
imp 568 16887
all 16888
all 16889
spec 11769 12088 11770
spec 16890 57 16891
spec 16885 13425 16892
spec 16881 0 16893
mp 549 16894 617
mp 16380 16895 16451
= 13978 11883
imp 1238 16897
imp 11881 16898
= 318 11
imp 1238 16900
imp 11887 16901
all 16902
spec 11898 57 11899
spec 16903 11731 16904
spec 16899 12089 16905
mp 11880 16906 12081
mp 12238 16907 12262
subst 16199 16877 13426 16896 16908
mp 16740 16876 16909
subst 16659 16673 12745 16739 16910
mp 16658 16672 16911
subst 16657 12746 11725 12814 16912
spec 230 16229 315
subst 16654 16655 11725 16913 16914
mp 16632 16653 16915
mp 12716 16916 13238
subst 16288 12606 11725 12715 16917
subst 16288 11725 16279 16631 16918
mp 16285 16286 16919
intro 16920
mp 16242 16283 16921
+ 16232 0
= 16923 407
imp 16924 95
all 16925
imp 16926 95
+ 16247 0
= 16928 411
imp 16929 95
all 16930
imp 16931 95
+ 411 8
= 16253 16933
imp 16934 95
all 16935
imp 16936 95
imp 16212 16937
imp 16932 16938
+ 16364 0
= 16940 2573
imp 16941 95
all 16942
imp 16943 95
+ 16366 0
+ 2573 8
= 16945 16946
imp 16947 95
all 16948
imp 16949 95
imp 109 16950
imp 16944 16951
all 16952
+ 128 57
+ 240 16954
+ 16955 0
= 16956 113
imp 16957 95
all 16958
imp 16959 95
+ 16955 20
+ 16961 0
= 16962 136
imp 16963 95
all 16964
imp 16965 95
imp 109 16966
imp 16960 16967
all 16968
all 16969
spec 145 16278 315
spec 16970 16228 16971
spec 16953 11020 16972
spec 16939 13953 16973
+ 16231 0
= 16975 128
imp 16976 95
all 16977
imp 16978 95
= 28 113
imp 16980 95
all 16981
imp 16982 95
= 114 128
imp 16984 95
all 16985
imp 16986 95
+ 16246 0
= 16988 8
imp 16989 95
all 16990
imp 16991 95
= 16928 13862
imp 16993 95
all 16994
imp 16995 95
imp 16992 16996
imp 16987 16997
= 129 240
imp 16999 95
all 17000
imp 17001 95
+ 240 8
= 135 17003
imp 17004 95
all 17005
imp 17006 95
imp 109 17007
imp 17002 17008
all 17009
spec 13328 20 13329
spec 17010 4189 17011
spec 16998 113 17012
spec 8264 20 8265
mp 13931 17014 315
mp 16983 17013 17015
imp 16454 16992
spec 111 4189 315
spec 17017 113 17018
mp 13917 17019 315
mp 16979 17016 17020
mp 16927 16974 17021
mp 16207 17022 315
mp 16238 16922 17023
mp 16227 16230 17024
intro 17025
mp 16208 16220 17026
mp 16191 16203 17027
s 13978
+ 17029 0
= 17030 243
imp 17031 95
all 17032
imp 17033 95
imp 17034 95
+ 11711 0
= 17036 8
imp 17037 95
all 17038
imp 17039 95
imp 17040 95
imp 17041 16198
spec 217 13953 315
spec 17042 221 17043
+ 16232 243
s 17045
+ 17046 0
= 17047 17045
imp 17048 95
all 17049
imp 17050 95
+ 16278 221
spec 173 17052 315
+ 407 17029
+ 17054 0
= 17055 17045
imp 17056 95
all 17057
imp 17058 95
= 17047 17054
imp 17060 95
all 17061
imp 17062 95
+ 16247 320
s 17064
+ 17065 0
+ 411 11711
= 17066 17067
imp 17068 95
all 17069
imp 17070 95
+ 17067 0
= 17072 8
imp 17073 95
all 17074
imp 17075 95
= 17066 8
imp 17077 95
all 17078
imp 17079 95
imp 17076 17080
imp 17071 17081
+ 16364 241
s 17083
+ 17084 0
= 17085 20
imp 17086 95
all 17087
imp 17088 95
= 17085 8
imp 17090 95
all 17091
imp 17092 95
imp 109 17093
imp 17089 17094
all 17095
s 13953
+ 16228 17097
s 17052
spec 126 17099 315
spec 17096 17098 17100
spec 17082 17052 17101
+ 17099 1
= 17103 17098
spec 17061 1 315
+ 17046 1
= 17106 0
= 0 17054
= 17054 0
+ 427 303
+ 232 17110
+ 414 17111
+ 61 17112
+ 12267 17113
+ 12266 17112
= 17115 11724
+ 415 3122
+ 981 17117
= 17118 10274
+ 61 17117
+ 12271 17120
= 17121 11742
imp 17119 17122
imp 858 17123
+ 994 6877
= 17125 8
+ 61 6877
+ 1067 17127
= 17128 563
imp 17126 17129
imp 858 17130
all 17131
+ 1010 6884
= 17133 8
+ 1075 6984
= 17135 250
imp 17134 17136
imp 876 17137
all 17138
all 17139
spec 16703 17112 16704
spec 17140 57 17141
spec 17132 11724 17142
spec 17124 0 17143
mp 858 17144 912
+ 12265 17111
= 17146 11723
+ 61 3122
+ 12303 17148
= 17149 11783
imp 11410 17150
imp 858 17151
= 11411 8
+ 61 3132
+ 1112 17154
= 17155 563
imp 17153 17156
imp 858 17157
all 17158
+ 1120 7026
= 17160 250
imp 11418 17161
imp 876 17162
all 17163
all 17164
spec 16731 17111 16732
spec 17165 57 17166
spec 17159 11723 17167
spec 17152 8 17168
mp 858 17169 912
+ 12264 17110
= 17171 11722
+ 54 3121
+ 12335 17173
= 17174 11822
imp 11438 17175
imp 549 17176
= 11439 8
= 11441 563
imp 17178 17179
imp 549 17180
all 17181
= 11447 250
imp 11446 17183
imp 568 17184
all 17185
all 17186
spec 12358 17110 12359
spec 17187 57 17188
spec 17182 11722 17189
spec 17177 20 17190
mp 549 17191 617
spec 11468 113 11480
mp 549 17193 617
mp 438 17194 544
mp 17172 17192 17195
mp 17147 17170 17196
mp 17116 17145 17197
= 17097 17113
= 17029 0
= 17054 12373
imp 17200 17201
imp 16742 17202
= 11711 0
= 17067 11
imp 17204 17205
imp 16746 17206
all 17207
spec 16757 17097 16758
spec 17208 12267 17209
spec 17203 17113 17210
mp 16741 17211 16875
+ 57 13953
+ 57 13978
= 17214 0
+ 12089 13426
+ 12088 13425
= 17217 17112
+ 986 2327
= 17219 17117
+ 12099 13432
= 17221 17120
imp 17220 17222
imp 858 17223
+ 998 2335
= 17225 8
+ 1068 2413
= 17227 563
imp 17226 17228
imp 858 17229
all 17230
+ 1014 2344
= 17232 8
+ 1076 2420
= 17234 250
imp 17233 17235
imp 876 17236
all 17237
all 17238
spec 12777 13425 12778
spec 17239 57 17240
spec 17231 17112 17241
spec 17224 0 17242
mp 858 17243 912
+ 12087 12087
= 17245 17111
+ 12139 13459
= 17247 17148
imp 9946 17248
imp 858 17249
= 5871 8
+ 1113 2455
= 17252 563
imp 17251 17253
imp 858 17254
all 17255
+ 1121 2462
= 17257 250
imp 9951 17258
imp 876 17259
all 17260
all 17261
spec 12806 12087 12807
spec 17262 57 17263
spec 17256 17111 17264
spec 17250 8 17265
mp 858 17266 912
+ 12086 12086
= 17268 17110
+ 12179 12179
= 17270 17173
imp 9967 17271
imp 785 17272
= 5910 8
= 9968 807
imp 17274 17275
imp 785 17276
all 17277
= 5914 250
imp 9972 17279
imp 812 17280
all 17281
all 17282
spec 13585 12086 13586
spec 17283 1 17284
spec 17278 17110 17285
spec 17273 20 17286
mp 785 17287 853
spec 5952 113 5965
mp 785 17289 853
mp 2972 17290 3029
mp 17269 17288 17291
mp 17246 17267 17292
mp 17218 17244 17293
= 17214 12240
imp 16199 17295
imp 1669 17296
= 12083 11
imp 14615 17298
imp 2792 17299
all 17300
spec 2804 13953 2805
spec 17301 12089 17302
spec 17297 13426 17303
mp 12238 17304 12262
mp 16740 17305 16909
subst 17215 17216 17113 17294 17306
spec 230 13953 315
subst 17200 17213 17113 17307 17308
mp 17199 17212 17309
subst 17109 17114 11725 17198 17310
refl 17098
law 17312
subst 17108 17098 11725 17311 17313
= 17099 11725
= 17046 10275
= 17106 12719
imp 6602 17317
imp 17316 17318
= 17065 8
+ 17065 1
= 17321 11
imp 6602 17322
imp 17320 17323
all 17324
= 17084 8
+ 17084 20
= 17327 11
imp 220 17328
imp 17326 17329
all 17330
all 17331
spec 227 17099 315
spec 17332 1 17333
spec 17325 11725 17334
spec 17319 12605 17335
= 17046 0
+ 57 17052
+ 57 17045
= 17339 0
= 17052 12745
= 17045 0
= 17339 12240
imp 17342 17343
imp 1669 17344
= 17064 0
+ 57 17064
= 17347 11
imp 17346 17348
imp 2792 17349
all 17350
spec 2804 17052 2805
spec 17351 12089 17352
spec 17345 12745 17353
mp 12238 17354 12262
+ 13426 12267
+ 13425 12266
= 17357 12744
+ 13432 12271
= 17359 12751
imp 2410 17360
imp 549 17361
= 2411 8
= 2414 563
imp 17363 17364
imp 549 17365
all 17366
= 2421 250
imp 2419 17368
imp 568 17369
all 17370
all 17371
spec 16316 12266 16317
spec 17372 57 17373
spec 17367 12744 17374
spec 17362 0 17375
mp 549 17376 617
+ 13459 12303
= 17378 12784
imp 2452 17379
imp 549 17380
= 2456 563
imp 16576 17382
imp 549 17383
all 17384
= 2463 250
imp 2461 17386
imp 568 17387
all 17388
all 17389
spec 16342 12265 16343
spec 17390 57 17391
spec 17385 12091 17392
spec 17381 8 17393
mp 549 17394 617
mp 16571 17395 16609
mp 17358 17377 17396
= 17045 16354
imp 962 17398
imp 16353 17399
= 17064 11
imp 1259 17401
imp 16358 17402
all 17403
spec 16371 221 16372
spec 17404 13426 17405
spec 17400 12267 17406
mp 16352 17407 16545
mp 12371 17408 12592
subst 17342 17356 12745 17397 17409
mp 17341 17355 17410
subst 17340 12746 11725 12814 17411
spec 230 17052 315
subst 17337 17338 11725 17412 17413
mp 17315 17336 17414
mp 12716 17415 13238
subst 17107 12606 11725 12715 17416
subst 17107 11725 17098 17314 17417
mp 17104 17105 17418
intro 17419
mp 17063 17102 17420
+ 407 0
= 17422 16232
imp 17423 95
all 17424
imp 17425 95
+ 411 0
= 17427 16247
imp 17428 95
all 17429
imp 17430 95
+ 16247 8
= 17072 17432
imp 17433 95
all 17434
imp 17435 95
imp 17040 17436
imp 17431 17437
+ 2573 0
= 17439 16364
imp 17440 95
all 17441
imp 17442 95
+ 16752 0
+ 16364 8
= 17444 17445
imp 17446 95
all 17447
imp 17448 95
imp 109 17449
imp 17443 17450
all 17451
+ 239 479
+ 17453 0
= 17454 113
imp 17455 95
all 17456
imp 17457 95
+ 17453 20
+ 17459 0
= 17460 136
imp 17461 95
all 17462
imp 17463 95
imp 109 17464
imp 17458 17465
all 17466
all 17467
spec 145 16228 315
spec 17468 16278 17469
spec 17452 17097 17470
spec 17438 221 17471
= 129 16231
imp 17473 95
all 17474
imp 17475 95
= 17427 136
imp 17477 95
all 17478
imp 17479 95
imp 13849 17480
imp 133 17481
= 5116 128
imp 17483 95
all 17484
imp 17485 95
= 13320 13862
imp 17487 95
all 17488
imp 17489 95
imp 109 17490
imp 17486 17491
all 17492
+ 239 0
= 17494 113
imp 17495 95
all 17496
imp 17497 95
+ 3573 0
= 17499 136
imp 17500 95
all 17501
imp 17502 95
imp 109 17503
imp 17498 17504
all 17505
all 17506
spec 145 20 315
spec 17507 8 17508
spec 17493 113 17509
spec 17482 4189 17510
imp 1950 13841
spec 111 20 315
spec 17512 8 17513
subst 9166 8 20 315 9168
mp 40 17514 17515
mp 118 17511 17516
= 113 4189
spec 13899 4189 13900
= 0 16231
refl 4189
law 17521
subst 17520 4189 113 315 17522
mp 17518 17519 17523
mp 17476 17517 17524
mp 17426 17472 17525
mp 17034 17526 315
mp 17059 17421 17527
mp 17051 17053 17528
intro 17529
mp 17035 17044 17530
mp 16186 17028 17531
mp 13954 16182 17532
intro 17533
mp 13918 315 315
intro 17535
intro 17536
mp 13921 315 17537
intro 17538
dne 17539
mp 296 17540 315
mp 13917 17534 17541
intro 17542
mp 13932 315 315
intro 17544
intro 17545
mp 13935 315 17546
intro 17547
dne 17548
mp 296 17549 315
mp 13931 17543 17550
mp 314 315 17551
intro 17552
mp 297 13952 17553
intro 17554
dne 17555
intro 17556
intro 17557
gen 17558
gen 17559
gen 17560
gen 17561
intro 17562
* 240 8
+ 17564 128
* 239 17565
= 17566 0
* 275 0
+ 17568 277
* 239 240
* 17570 8
* 239 128
+ 17571 17572
= 17573 0
+ 76 277
+ 149 17572
+ 149 0
= 17576 17577
refl 17575
law 17579
subst 17578 277 8 315 17580
+ 70 17572
= 17573 17582
refl 17569
law 17584
subst 17583 275 20 315 17585
subst 17574 17575 250 17581 17586
* 128 240
* 0 17588
* 113 240
+ 17589 17590
= 0 17573
+ 17589 277
* 240 239
* 8 17594
+ 17595 17572
+ 17595 0
= 17596 17597
* 0 239
= 245 17599
spec 72 240 315
spec 17600 113 17601
refl 17593
law 17603
subst 17598 277 17590 17602 17604
+ 0 17572
= 17573 17606
= 17571 0
* 17588 0
* 17594 8
= 17610 0
* 0 240
* 128 17612
* 8 239
* 240 17614
= 17615 0
* 0 128
* 17617 240
* 8 240
* 17619 0
* 8 247
= 17620 17621
spec 92 0 315
spec 91 128 17623
spec 17622 240 17624
* 279 240
* 17564 239
= 17627 17599
= 247 17612
spec 72 128 315
spec 17629 0 17630
refl 17626
law 17632
subst 17628 279 17617 17631 17633
= 0 17627
* 17564 0
* 240 65
= 17636 17637
* 239 8
* 17639 0
* 239 65
= 17640 17641
all 17642
spec 92 128 315
spec 17643 0 17644
spec 17638 240 17645
subst 17635 17626 17613 17646 17633
subst 17616 17626 17618 17634 17647
subst 17616 17618 17589 17625 17648
* 128 247
* 240 17639
= 17651 247
spec 17600 0 17601
refl 17650
law 17654
subst 17652 247 17612 17653 17655
* 17594 0
* 240 245
= 17657 17658
spec 17643 240 17644
spec 17659 0 17660
subst 17611 17650 17613 17656 17661
subst 17611 17613 17589 17649 17662
= 17571 70
spec 17600 128 17601
refl 17568
law 17666
subst 17664 275 17588 17665 17667
subst 17608 17609 17589 17663 17668
subst 17607 17568 17589 17669 17585
subst 17574 17593 17591 17605 17670
subst 17592 17569 17591 17671 17585
+ 17617 113
* 240 17673
+ 17619 128
* 239 17675
= 17676 0
* 240 17617
+ 17678 277
* 239 17619
+ 17680 17572
= 17681 0
= 17681 17606
= 17680 0
* 0 275
* 8 17570
= 17686 65
refl 17685
law 17688
subst 17687 275 17588 17665 17689
* 17612 128
* 17614 0
* 8 245
= 17692 17693
spec 91 240 17623
spec 17694 128 17695
* 247 128
* 17639 240
= 17698 17612
refl 17697
law 17700
subst 17699 247 17612 17653 17701
= 0 17698
* 479 8
* 17704 0
* 479 65
= 17705 17706
all 17707
spec 92 240 315
spec 17708 0 17709
spec 17642 128 17710
subst 17703 17697 17678 17711 17701
subst 17684 17697 17691 17702 17712
subst 17684 17691 17685 17696 17713
subst 17684 17685 17589 17690 17714
refl 17679
law 17716
subst 17683 17678 17589 17715 17717
subst 17682 17593 17591 17605 17718
+ 17619 0
* 239 17720
+ 17680 245
= 17721 17722
* 479 11
* 479 0
+ 17704 17725
= 17724 17726
all 17727
spec 80 240 315
spec 17728 17617 17729
spec 17723 113 17730
subst 17677 17679 17591 17719 17731
= 17566 245
+ 0 128
= 17565 17734
refl 280
law 17736
subst 17735 279 17617 17631 17737
refl 281
law 17739
subst 17733 280 17673 17738 17740
subst 17567 17674 17591 17732 17741
subst 17567 17591 17569 17672 17742
subst 17567 17569 250 17587 17743
intro 17744
intro 17745
gen 17746
gen 17747
gen 17748
gen 17749
gen 17750
gen 17751
mp 290 17563 17752
intro 17753
* 128 113
= 17755 0
* 8 20
* 20 113
= 17758 76
refl 17757
law 17760
subst 17759 20 0 315 17761
* 0 113
= 17755 17763
refl 267
law 17765
subst 17764 113 8 315 17766
subst 17756 17757 65 17762 17767
intro 17768
intro 17769
gen 17770
gen 17771
gen 17772
gen 17773
mp 274 17754 17774
intro 17775
spec 190 0 315
imp 6602 95
imp 264 17778
spec 181 1 315
spec 17779 0 17780
mp 264 17781 315
subst 13902 0 1 315 13904
mp 6602 17782 17783
intro 17784
mp 184 17777 17785
intro 17786
gen 17787
mp 266 17776 17788
intro 17789
+ 17704 240
+ 17639 128
+ 17791 17792
= 17793 0
* 241 0
+ 17795 243
* 760 8
+ 17797 320
= 17798 0
+ 76 243
+ 149 320
= 17801 17577
refl 17800
law 17803
subst 17802 243 8 315 17804
+ 70 320
= 17798 17806
refl 17796
law 17808
subst 17807 241 20 315 17809
subst 17799 17800 250 17805 17810
+ 17599 407
+ 17612 17812
= 0 17798
+ 17612 17599
+ 17815 407
* 8 479
+ 17614 17817
+ 17818 0
+ 17817 0
+ 17614 17820
= 17819 17821
* 20 479
+ 17823 8
+ 17824 0
+ 17823 11
= 17825 17826
all 17827
spec 26 17612 315
spec 17828 17599 17829
spec 17822 407 17830
+ 17815 243
+ 17818 320
= 17833 17819
+ 0 240
= 5116 17835
spec 18 128 315
spec 17836 113 17837
refl 17832
law 17839
subst 17834 243 407 17838 17840
+ 0 320
= 17798 17842
= 17797 0
* 2573 0
* 17453 8
= 17846 0
+ 247 245
+ 17639 17704
= 17849 0
+ 17612 245
+ 17614 17704
+ 17614 0
= 17852 17853
* 0 479
= 17725 17855
spec 72 239 315
spec 17856 0 17857
refl 17851
law 17859
subst 17854 245 17599 17858 17860
+ 0 17704
= 17849 17862
refl 17848
law 17864
subst 17863 247 17612 17653 17865
subst 17850 17851 17815 17861 17866
* 17453 0
+ 245 17725
= 17868 17869
+ 479 8
* 17871 0
+ 17725 65
= 17872 17873
all 17874
spec 86 240 315
spec 17875 239 17876
spec 17870 0 17877
subst 17847 17848 17815 17867 17878
= 17797 70
+ 479 0
+ 0 479
= 17881 17882
spec 18 239 315
spec 17883 240 17884
refl 17795
law 17886
subst 17880 241 2573 17885 17887
subst 17844 17845 17815 17879 17888
subst 17843 17795 17815 17889 17809
subst 17799 17832 17816 17841 17890
subst 17799 17816 17813 17831 17891
subst 17814 17796 17813 17892 17809
+ 17599 128
+ 17612 113
+ 17894 17895
+ 17817 240
+ 17614 128
+ 17897 17898
= 17899 0
+ 17612 407
+ 17599 17901
+ 17817 17853
= 17903 17821
* 20 500
+ 17905 11
+ 17905 0
+ 8 17907
= 17906 17908
all 17909
spec 37 17599 315
spec 17910 17612 17911
spec 17904 407 17912
+ 128 17895
+ 17599 17914
+ 240 17898
+ 17817 17916
= 17917 17820
= 17916 0
+ 17612 243
+ 17614 320
= 17921 17853
refl 17920
law 17923
subst 17922 243 407 17838 17924
+ 240 17853
+ 17614 5116
= 17926 17927
+ 239 11
+ 8 17494
= 17929 17930
all 17931
spec 37 128 315
spec 17932 17612 17933
spec 17928 113 17934
subst 17919 17920 17901 17925 17935
refl 17915
law 17937
subst 17918 17914 17901 17936 17938
+ 17897 0
+ 17817 5116
= 17940 17941
+ 17905 8
+ 17943 0
= 17944 17906
all 17945
spec 26 17599 315
spec 17946 128 17947
spec 17942 17895 17948
subst 17900 17915 17902 17939 17949
subst 17900 17902 17813 17913 17950
+ 17894 248
+ 17897 17792
= 17953 17940
= 17792 17734
refl 248
law 17956
subst 17955 247 17612 17653 17957
refl 17952
law 17959
subst 17954 248 17895 17958 17960
+ 0 17792
= 17793 17962
= 17791 17835
refl 246
law 17965
subst 17964 245 17599 17858 17966
refl 249
law 17968
subst 17963 246 17894 17967 17969
subst 17794 17952 17896 17961 17970
subst 17794 17896 17813 17951 17971
subst 17794 17813 17796 17893 17972
subst 17794 17796 250 17811 17973
intro 17974
intro 17975
gen 17976
gen 17977
gen 17978
gen 17979
gen 17980
gen 17981
gen 17982
mp 260 17790 17983
intro 17984
+ 427 8
= 0 17986
= 17986 0
spec 6 0 315
= 17986 16
refl 233
law 17991
subst 17990 232 1 1563 17992
subst 17988 5 0 17989 17993
subst 17987 233 0 17994 17992
subst 220 0 233 17995 315
intro 17996
gen 17997
gen 17998
gen 17999
mp 238 17985 18000
intro 18001
spec 18 0 315
spec 17 57 18003
s 2
s 2039
= 18006 185
refl 18005
law 18008
subst 18007 2 0 2288 18009
addS 0 1
law 18011
subst 16454 18005 185 18010 18012
subst 17520 4189 185 18013 17522
subst 7822 4189 229 18004 18014
gen 18015
mp 231 18002 18016
intro 18017
+ 8 20
= 16228 28
refl 18019
law 18021
subst 18020 20 0 315 18022
+ 0 113
= 243 18024
subst 18025 113 8 315 8208
subst 962 18019 11 18023 18026
intro 18027
intro 18028
gen 18029
gen 18030
gen 18031
gen 18032
mp 228 18018 18033
intro 18034
imp 196 95
spec 212 8 331
mp 18036 18037 315
mp 178 315 18038
intro 18039
dne 18040
intro 18041
gen 18042
gen 18043
mp 218 18035 18044
intro 18045
imp 13902 95
spec 202 0 315
spec 201 8 18048
imp 122 95
= 11 113
imp 18051 95
all 18052
imp 18053 95
imp 18050 18054
spec 198 8 315
spec 18055 0 18056
mp 192 18057 315
mp 196 18049 18058
spec 8264 0 8265
subst 13902 0 8 315 13904
mp 105 18060 18061
mp 109 315 18062
intro 18063
mp 18047 18059 18064
intro 18065
gen 18066
gen 18067
mp 214 18046 18068
intro 18069
= 161 20
imp 18071 95
all 18072
imp 18073 95
spec 173 8 315
= 292 8
imp 18076 95
all 18077
imp 18078 95
imp 109 18079
imp 13845 18080
= 9143 20
imp 18082 95
all 18083
imp 18084 95
imp 109 13892
imp 18085 18086
all 18087
spec 126 9 315
spec 18088 0 18089
spec 18081 8 18090
imp 220 95
imp 18092 18079
imp 122 18093
spec 202 8 315
spec 18094 0 18095
mp 109 18096 315
mp 179 18097 315
mp 178 18091 18098
mp 196 18099 315
mp 18074 18075 18100
intro 18101
dne 18102
intro 18103
intro 18104
gen 18105
gen 18106
mp 207 18070 18107
intro 18108
mp 184 17777 315
spec 9145 0 315
= 13301 0
= 0 134
refl 136
law 18114
subst 18113 136 20 315 18115
refl 20
law 18117
subst 317 20 136 18116 18118
= 13301 129
+ 57 18024
+ 113 185
+ 128 9
= 0 18123
= 18123 0
+ 113 229
+ 128 7836
= 18127 0
+ 57 114
+ 57 13862
= 18130 229
= 129 17734
spec 18 113 315
spec 18132 0 18133
refl 18129
law 18135
subst 18131 114 18024 18134 18136
+ 128 229
+ 57 129
= 18138 18139
+ 240 11
+ 8 5116
= 18141 18142
all 18143
spec 37 113 315
spec 18144 57 18145
spec 18140 0 18146
subst 18128 18129 18121 18137 18147
= 18123 129
refl 18122
law 18150
subst 18149 185 229 18015 18151
subst 18125 18126 18121 18148 18152
subst 18124 18122 18121 18153 18151
+ 725 0
+ 13204 8
= 18156 0
+ 13204 0
= 18158 18139
+ 7836 0
= 18160 13521
all 18161
spec 26 57 315
spec 18162 113 18163
spec 18159 0 18164
subst 18157 18129 18121 18137 18165
= 13301 16
= 8974 0
spec 18132 57 18133
= 0 16954
= 16954 0
s 1609
s 1538
= 18173 185
refl 18172
law 18175
subst 18174 1609 113 1611 18176
addS 113 1
law 18178
subst 18171 18172 291 18177 18179
refl 16363
law 18181
subst 18170 16363 291 18180 18182
subst 18168 16363 725 18169 18183
refl 292
law 18185
subst 18167 291 725 18184 18186
subst 18112 18155 18121 18166 18187
subst 18112 18121 18122 18154 18188
subst 18120 185 8 9169 18189
subst 18112 136 20 18119 18190
mp 13842 18111 18191
intro 18192
mp 9147 315 18193
intro 18194
gen 18195
mp 188 18110 18196
intro 18197
dne 18198
mp 13845 315 18199
intro 18200
= 113 114
= 0 1609
refl 1978
law 18204
subst 18203 1978 20 1980 18205
subst 18202 1 0 17783 18206
subst 1950 28 8 315 18207
mp 40 315 18208
intro 18209
dne 18210
mp 13845 315 18211
intro 18212
mp 184 18201 18213
intro 18214
dne 18215
mp 13845 315 18216
intro 18217
gen 18218
mp 108 315 18219
intro 18220
dne 18221
intro 18222
intro 18223
gen 18224
gen 18225
mp 203 18109 18226
intro 18227
= 11 160
imp 18229 95
all 18230
imp 18231 95
imp 215 18232
all 18233
imp 198 18234
all 18235
imp 103 95
imp 18237 329
all 18238
ind 198
spec 103 0 315
mp 103 315 18241
intro 18242
dne 18243
intro 18244
gen 18245
mp 18239 18240 18246
= 11 8974
imp 18248 95
all 18249
imp 18250 95
spec 167 0 315
spec 166 20 18252
imp 13841 95
imp 18254 13292
spec 18255 0 315
= 9143 9
imp 18257 95
all 18258
imp 18259 95
imp 13841 18260
spec 167 20 315
spec 18261 0 18262
mp 122 18263 315
subst 13892 185 8 9169 18264
mp 13845 315 18265
intro 18266
mp 18050 18256 18267
mp 18054 18253 18268
subst 18251 185 8 9169 18269
mp 13296 315 18270
intro 18271
gen 18272
mp 188 18110 18273
intro 18274
dne 18275
mp 18232 315 18276
intro 18277
= 11 291
imp 18279 95
all 18280
imp 18281 95
spec 103 9 315
subst 18282 1 0 17783 18283
mp 18232 315 18284
intro 18285
mp 184 18278 18286
intro 18287
dne 18288
intro 18289
gen 18290
intro 18291
gen 18292
mp 18236 18247 18293
mp 199 18228 18294
intro 18295
= 185 1
imp 18297 95
= 9 185
imp 18299 95
all 18300
imp 18301 95
imp 18298 18302
imp 190 18303
all 18304
imp 3314 95
= 1 185
imp 18307 95
all 18308
imp 18309 95
imp 18306 18310
ind 190
mp 3314 315 3334
intro 18313
dne 18314
intro 18315
mp 18311 18312 18316
= 185 185
spec 18300 0 315
refl 185
law 18320
mp 18318 18319 18321
intro 18322
intro 18323
intro 18324
gen 18325
mp 18305 18317 18326
mp 191 18296 18327
intro 18328
mp 178 18091 315
spec 110 8 13336
subst 9166 8 0 315 9168
mp 13902 18331 18332
mp 196 18330 18333
mp 18074 18075 18334
intro 18335
intro 18336
gen 18337
gen 18338
mp 182 18329 18339
intro 18340
nz 0
law 18342
+ 8 185
= 18344 2039
+ 0 9
= 18346 2
= 9 1
imp 18347 18348
+ 0 160
= 18350 16
imp 18351 10001
all 18352
spec 49 185 315
spec 18353 1 18354
spec 18349 8 18355
+ 20 9
= 18357 0
+ 160 8
= 18359 0
= 0 1978
refl 2039
law 18362
subst 18361 2039 8 2041 18363
subst 18360 8 2039 18364 315
+ 57 16
= 0 18359
+ 2799 8
= 18368 0
= 11257 229
= 28 45
spec 18 8 315
spec 18371 0 18372
refl 13521
law 18374
subst 18370 11 16 18373 18375
+ 2799 0
+ 57 28
= 18377 18378
spec 18162 8 18163
spec 18379 0 18380
subst 18369 13521 18366 18376 18381
= 18359 16
spec 18371 57 18372
= 0 16246
s 1978
= 18386 185
refl 18006
law 18388
subst 18387 2039 8 2041 18389
addS 8 1
law 18391
subst 16458 18006 9 18390 18392
refl 16231
law 18394
subst 18385 16231 9 18393 18395
subst 7826 16231 7836 18384 18396
refl 10
law 18398
subst 18383 9 7836 18397 18399
subst 18360 18160 18366 18382 18400
subst 18367 10 18366 18401 18399
+ 8 229
+ 20 7836
= 18404 0
+ 20 229
= 18406 18378
+ 113 11
+ 8 114
= 18408 18409
all 18410
spec 37 8 315
spec 18411 57 18412
spec 18407 0 18413
subst 18405 13521 18366 18376 18414
= 18357 28
refl 18344
law 18417
subst 18416 185 229 18015 18418
subst 18358 18403 18366 18415 18419
subst 18358 18366 10 18402 18420
subst 18358 10 2039 18365 18421
mp 18345 18356 18422
mp 18297 18343 18423
mp 95 315 18424
intro 18425
gen 18426
mp 171 315 18427
intro 18428
dne 18429
intro 18430
gen 18431
mp 174 18341 18432
intro 18433
= 292 160
imp 18435 95
all 18436
imp 18437 95
spec 18436 0 315
+ 291 8
= 18440 185
= 0 136
refl 28
law 18443
subst 18442 28 8 315 18444
subst 9166 8 28 18445 9168
= 18440 0
+ 57 45
s 28
s 136
= 0 18450
= 18450 0
+ 45 57
+ 8 113
+ 18454 57
= 18455 0
+ 0 2799
= 18403 13521
spec 37 0 315
spec 36 57 18459
spec 18458 20 18460
+ 0 16246
+ 8 16363
= 18463 11
= 114 18024
spec 18 20 315
spec 18465 57 18466
refl 18462
law 18468
subst 18464 16246 2799 18467 18469
+ 18454 0
= 18471 18409
spec 26 0 315
spec 25 20 18473
spec 18472 57 18474
subst 18456 18462 18457 18470 18475
subst 18456 18457 18448 18461 18476
s 45
= 0 18455
+ 45 1
s 18480
+ 18454 1
s 18482
= 18483 185
add0 45
law 18485
refl 18481
law 18487
subst 18484 18480 45 18486 18488
addS 45 1
law 18490
subst 18456 18481 18478 18489 18491
refl 18453
law 18493
subst 18479 18453 18478 18492 18494
= 18450 185
spec 18465 0 18466
refl 18449
law 18498
subst 18496 28 45 18497 18499
subst 18452 18478 18453 18495 18500
subst 18452 18453 18448 18477 18501
subst 18451 18449 18448 18502 18499
+ 725 8
= 18504 0
+ 57 136
= 18506 229
refl 18378
law 18508
subst 18507 28 45 18497 18509
= 18155 18129
spec 18162 20 18163
spec 18511 0 18512
subst 18505 18378 18448 18510 18513
= 18440 16
= 0 16363
= 16363 0
= 18172 185
refl 18386
law 18519
subst 18518 1978 20 1980 18520
addS 20 1
law 18522
subst 18517 18386 160 18521 18523
refl 16246
law 18525
subst 18516 16246 160 18524 18526
subst 13113 16246 2799 18467 18527
refl 161
law 18529
subst 18515 160 2799 18528 18530
subst 18447 18377 18448 18514 18531
subst 18447 18448 18449 18503 18532
subst 18441 28 8 18446 18533
mp 162 18439 18534
intro 18535
mp 18438 315 18536
intro 18537
gen 18538
mp 108 315 18539
intro 18540
dne 18541
intro 18542
gen 18543
gen 18544
mp 168 18434 18545
intro 18546
+ 277 0
= 18548 147
imp 18549 95
all 18550
imp 18551 95
+ 17572 0
= 18553 277
imp 18554 95
all 18555
imp 18556 95
* 8 113
+ 18558 279
+ 277 18559
= 18560 147
spec 18555 18559 315
* 20 128
+ 18563 70
+ 17572 18564
= 18565 17763
= 0 240
= 0 3573
refl 17003
law 18569
subst 18568 17003 128 315 18570
refl 128
law 18572
subst 18567 128 17003 18571 18573
* 3573 8
+ 18563 18575
+ 17572 18576
* 3573 0
= 18577 18578
= 0 13862
refl 114
law 18581
subst 18580 114 20 315 18582
subst 317 20 114 18583 18118
= 18577 0
+ 18558 17590
+ 17612 18586
+ 70 18587
* 17003 114
* 3573 13862
= 0 18590
= 18590 0
+ 8 240
* 18593 18024
+ 20 239
+ 8 128
* 18595 18596
= 18597 0
+ 70 18558
+ 17612 17590
+ 18599 18600
+ 17757 18563
* 128 239
+ 17614 18603
+ 18602 18604
= 18605 0
+ 18558 18600
+ 70 18607
+ 18563 18604
+ 17757 18609
+ 17757 0
= 18610 18611
+ 18563 17853
+ 18563 0
+ 17614 18614
= 18613 18615
+ 17590 11
+ 17590 0
+ 8 18618
= 18617 18619
all 18620
spec 37 18558 315
spec 18621 17612 18622
spec 18616 17590 18623
refl 18608
law 18625
subst 18612 18607 18587 18624 18626
+ 18602 0
+ 17757 18614
= 18628 18629
+ 17758 8
+ 18631 0
+ 17758 11
= 18632 18633
all 18634
spec 26 70 315
spec 18635 18558 18636
spec 18630 18600 18637
subst 18606 18608 18588 18627 18638
* 8 18024
* 240 18024
+ 18640 18641
* 20 18596
* 239 18596
+ 18643 18644
= 18645 0
+ 18599 18641
+ 18602 18644
= 18648 18628
= 18644 0
+ 247 277
+ 17639 17572
= 18652 0
+ 17612 277
+ 17614 17572
= 18655 17853
refl 18654
law 18657
subst 18656 277 17590 17602 18658
= 18652 17606
refl 18651
law 18661
subst 18660 247 17612 17653 18662
subst 18653 18654 18600 18659 18663
* 239 11
+ 17639 245
= 18665 18666
spec 17728 0 17729
spec 18667 113 18668
subst 18650 18651 18600 18664 18669
refl 18647
law 18671
subst 18649 18641 18600 18670 18672
+ 0 18644
= 18645 18674
= 18643 0
+ 65 18558
+ 75 18563
+ 0 18563
= 18678 18679
spec 5734 0 5735
refl 18677
law 18682
subst 18680 65 70 18681 18683
* 113 11
* 113 0
+ 149 18686
= 18685 18687
all 18688
spec 80 8 315
spec 18689 0 18690
spec 78 113 18691
subst 18676 18677 18599 18684 18692
refl 18642
law 18694
subst 18675 18640 18599 18693 18695
subst 18646 18647 18601 18673 18696
* 18595 0
+ 76 245
= 18698 18699
* 136 0
+ 18686 65
= 18701 18702
all 18703
spec 86 8 315
spec 18704 240 18705
spec 18700 18024 18706
subst 18598 18642 18601 18697 18707
subst 18598 18601 18588 18639 18708
* 18593 114
* 18595 13862
= 18711 18698
refl 18710
law 18713
subst 18712 114 18024 18134 18714
* 0 13862
= 18590 18716
+ 0 239
= 17494 18718
spec 18 240 315
spec 18719 8 18720
refl 18589
law 18722
subst 18717 17003 18593 18721 18723
subst 18592 18710 18594 18715 18724
subst 18592 18594 18588 18709 18725
subst 18591 18589 18588 18726 18723
+ 17612 18558
+ 70 18728
+ 17590 18729
+ 17614 18563
+ 17757 18731
+ 18603 18732
= 18733 0
+ 17590 18728
+ 70 18735
+ 18603 18731
+ 17757 18737
= 18738 18611
= 18737 0
+ 17590 18558
+ 17612 18741
+ 18603 18563
+ 17614 18743
= 18744 17853
+ 18603 0
+ 0 18603
= 18746 18747
spec 18 17590 315
spec 18748 18558 18749
refl 18742
law 18751
subst 18745 18741 18586 18750 18752
+ 18603 17853
+ 17614 18746
= 18754 18755
* 240 479
+ 18757 11
+ 18757 0
+ 8 18759
= 18758 18760
all 18761
spec 37 17590 315
spec 18762 17612 18763
spec 18756 18558 18764
subst 18740 18742 18587 18753 18765
refl 18736
law 18767
subst 18739 18735 18587 18766 18768
+ 18603 18611
+ 17757 18746
= 18770 18771
spec 18762 70 18763
spec 18772 18728 18773
subst 18734 18736 18588 18769 18774
* 17003 0
+ 18558 18776
+ 17590 18777
+ 18603 18576
= 18779 18746
= 18576 0
+ 70 17612
+ 18558 18782
+ 17757 17614
+ 18563 18784
= 18785 0
+ 18558 17612
+ 70 18787
+ 18563 17614
+ 17757 18789
= 18790 18611
= 18614 18679
spec 18 18558 315
spec 18792 17612 18793
refl 18788
law 18795
subst 18791 18787 18728 18794 18796
+ 18563 18611
= 18798 18629
spec 18621 70 18622
spec 18799 17612 18800
subst 18786 18788 18729 18797 18801
= 18576 18614
= 18575 0
* 18593 0
* 18595 8
= 18806 0
+ 65 247
+ 75 17639
= 18809 0
+ 70 247
+ 17757 17639
= 18812 18611
refl 18811
law 18814
subst 18813 247 17612 17653 18815
+ 0 17639
= 18809 18817
refl 18808
law 18819
subst 18818 65 70 18681 18820
subst 18810 18811 18782 18816 18821
spec 18700 0 18706
subst 18807 18808 18782 18822 18823
= 18575 70
refl 18776
law 18826
subst 18825 17003 18593 18721 18827
subst 18804 18805 18782 18824 18828
refl 18777
law 18830
subst 18803 18776 18782 18829 18831
subst 18781 18783 18729 18802 18832
refl 18778
law 18834
subst 18780 18777 18729 18833 18835
+ 0 18576
= 18577 18837
+ 277 18777
refl 18839
law 18840
subst 18838 277 17590 17602 18841
subst 18585 18778 18730 18836 18842
subst 18585 18730 18588 18775 18843
subst 18585 18588 18589 18727 18844
subst 18579 114 20 18584 18845
subst 18566 17003 128 18574 18846
mp 18561 18562 18847
intro 18848
mp 18557 315 18849
intro 18850
gen 18851
mp 117 315 18852
intro 18853
dne 18854
mp 18552 315 18855
intro 18856
gen 18857
mp 132 315 18858
intro 18859
dne 18860
intro 18861
intro 18862
gen 18863
gen 18864
gen 18865
gen 18866
mp 159 18547 18867
intro 18868
+ 240 113
+ 18870 0
= 18871 134
imp 18872 95
all 18873
imp 18874 95
+ 239 128
+ 18876 0
= 18877 18870
imp 18878 95
all 18879
imp 18880 95
+ 18870 11
= 18882 134
spec 18879 11 315
+ 18876 21
= 18885 18024
= 18885 17499
= 18885 0
+ 113 240
+ 8 18889
+ 0 18890
+ 17003 114
+ 3573 13862
= 0 18893
= 18893 0
+ 18593 18024
+ 18595 18596
= 18897 0
+ 0 18889
+ 8 18899
spec 18411 0 18412
spec 35 18889 18901
+ 240 18024
+ 8 18903
+ 239 18596
+ 20 18905
= 18906 28
= 18905 0
+ 0 18870
+ 8 18876
= 18910 11
spec 18719 113 18720
refl 18909
law 18913
subst 18911 18870 18889 18912 18914
+ 479 11
+ 8 17881
= 18916 18917
all 18918
spec 37 240 315
spec 18919 0 18920
spec 17931 113 18921
subst 18908 18909 18899 18915 18922
refl 18904
law 18924
subst 18907 18903 18899 18923 18925
+ 18595 0
+ 20 17494
= 18927 18928
+ 136 0
= 18930 18408
all 18931
spec 26 8 315
spec 18932 240 18933
spec 18929 18024 18934
subst 18898 18904 18900 18926 18935
subst 18898 18900 18891 18902 18936
+ 18593 114
+ 18595 13862
= 18939 18927
refl 18938
law 18941
subst 18940 114 18024 18134 18942
+ 0 13862
= 18893 18944
refl 18892
law 18946
subst 18945 17003 18593 18721 18947
subst 18895 18938 18896 18943 18948
subst 18895 18896 18891 18937 18949
subst 18894 18892 18891 18950 18947
+ 18889 16
+ 128 239
+ 18953 18019
= 18954 0
+ 0 18593
+ 113 18956
+ 8 18595
+ 128 18958
= 18959 0
+ 113 18593
+ 0 18961
+ 128 18595
+ 8 18963
= 18964 11
+ 128 28
+ 20 129
= 18966 18967
spec 18144 8 18145
spec 18968 240 18969
refl 18962
law 18971
subst 18965 18961 18890 18970 18972
+ 128 11
+ 8 129
= 18974 18975
spec 18144 0 18145
spec 18976 18593 18977
subst 18960 18962 18891 18973 18978
+ 240 16
+ 113 18980
+ 239 18019
+ 128 18982
= 18983 129
= 18982 0
+ 0 17003
+ 8 3573
= 18987 11
refl 18986
law 18989
subst 18988 17003 18593 18721 18990
spec 17931 8 18921
subst 18985 18986 18956 18991 18992
refl 18981
law 18994
subst 18984 18980 18956 18993 18995
+ 18953 0
+ 128 17494
= 18997 18998
+ 17003 0
= 19000 18141
all 19001
spec 26 113 315
spec 19002 240 19003
spec 18999 16 19004
subst 18955 18981 18957 18996 19005
subst 18955 18957 18891 18979 19006
+ 18889 11
+ 18953 21
= 19009 18997
refl 19008
law 19011
subst 19010 11 16 18373 19012
+ 0 21
= 18885 19014
refl 18882
law 19016
subst 19015 18870 18889 18912 19017
subst 18888 19008 18952 19013 19018
subst 18888 18952 18891 19007 19019
subst 18888 18891 18892 18951 19020
subst 18887 114 20 18584 19021
subst 18886 17003 128 18574 19022
mp 18883 18884 19023
intro 19024
mp 18881 315 19025
intro 19026
gen 19027
mp 117 315 19028
intro 19029
dne 19030
mp 18875 315 19031
intro 19032
gen 19033
mp 132 315 19034
intro 19035
dne 19036
intro 19037
intro 19038
gen 19039
gen 19040
gen 19041
gen 19042
mp 146 18869 19043
intro 19044
= 129 20
imp 19046 95
all 19047
imp 19048 95
= 18974 20
spec 8247 11 315
+ 240 21
= 19052 0
= 19052 16
= 0 128
= 0 1956
refl 13862
law 19057
subst 19056 13862 113 315 19058
refl 113
law 19060
subst 19055 113 13862 19059 19061
+ 0 18596
+ 13862 0
+ 1956 8
= 0 19065
= 19065 0
+ 18596 0
+ 20 240
+ 19069 8
= 19070 0
+ 8 17734
spec 35 128 18901
+ 20 17003
= 19074 28
spec 17836 0 17837
refl 18975
law 19077
subst 19075 129 17734 19076 19078
+ 19069 0
+ 20 5116
= 19080 19081
spec 18932 128 18933
spec 19082 0 19083
subst 19071 18975 19072 19079 19084
subst 19071 19072 19063 19073 19085
= 19065 16
spec 17836 8 17837
refl 19064
law 19089
subst 19087 13862 18596 19088 19090
subst 19067 19068 19063 19086 19091
subst 19066 19064 19063 19092 19090
+ 128 16
+ 240 18019
= 19095 0
+ 8 1956
= 19097 11
refl 18944
law 19099
subst 19098 13862 18596 19088 19100
spec 17932 0 17933
spec 18143 8 19102
subst 19096 18944 19063 19101 19103
= 19052 5116
refl 18974
law 19106
subst 19105 11 16 18373 19107
subst 19053 19094 19063 19104 19108
subst 19053 19063 19064 19093 19109
subst 19054 13862 113 19062 19110
subst 19053 114 20 18584 19111
mp 19050 19051 19112
intro 19113
mp 8249 315 19114
intro 19115
gen 19116
mp 117 315 19117
intro 19118
dne 19119
mp 19049 315 19120
intro 19121
gen 19122
mp 117 315 19123
intro 19124
dne 19125
intro 19126
intro 19127
gen 19128
gen 19129
gen 19130
mp 127 19045 19131
intro 19132
= 2039 0
spec 107 1 315
= 1978 0
subst 19136 8 0 315 2041
mp 19134 19135 19137
intro 19138
intro 19139
gen 19140
gen 19141
mp 112 19133 19142
intro 19143
spec 101 0 315
mp 6 19145 17989
intro 19146
gen 19147
mp 104 19144 19148
intro 19149
spec 96 1 315
mp 3 19151 2288
intro 19152
gen 19153
mp 99 19150 19154
intro 19155
* 75 185
* 8 185
* 20 19158
= 19157 19159
imp 90 19160
all 19161
* 65 1
* 8 51
= 19163 19164
ind 90
* 75 1
= 19167 0
* 8 1
* 20 1
= 19170 76
= 0 19169
mul0 0
law 19173
refl 51
law 19175
subst 19172 51 1 19174 19176
refl 19169
law 19178
subst 19171 1 51 19177 19179
= 0 19170
mul0 8
law 19182
subst 19181 19169 1 19183 19179
subst 6602 19169 19164 19180 19184
mul0 65
law 19186
subst 19168 1 19164 19185 19187
mp 19165 19166 19188
* 267 9
= 19190 0
+ 88 75
* 267 8
+ 19193 267
= 19194 0
+ 89 75
* 113 75
+ 19197 267
= 19198 0
+ 65 8
* 20 19200
+ 75 20
* 113 19202
= 19203 18686
* 20 9
= 0 19205
mulS 8 0
law 19207
refl 19158
law 19209
subst 19206 19158 19200 19208 19210
refl 19201
law 19212
subst 19204 19200 19158 19211 19213
= 0 19203
+ 75 0
* 113 19216
+ 19197 18686
= 19217 19218
* 128 11
+ 9135 279
= 19220 19221
all 19222
spec 80 20 315
spec 19223 65 19224
spec 19219 8 19225
subst 19215 19201 19196 19226 19213
subst 19199 19201 19159 19214 19227
+ 0 267
= 19194 19229
refl 19192
law 19231
subst 19230 88 89 315 19232
subst 19195 19196 19159 19228 19233
mulS 75 0
law 19235
subst 19191 19192 19159 19234 19236
intro 19237
gen 19238
mp 19162 19189 19239
gen 19240
gen 19241
mp 93 19156 19242
intro 19243
* 221 8
= 19245 0
* 0 21
* 8 221
= 19248 0
+ 5733 70
+ 18558 17757
= 19251 0
+ 76 70
+ 149 17757
= 19254 17577
spec 71 8 2319
refl 19253
law 19257
subst 19255 70 65 19256 19258
+ 0 17757
= 19251 19260
spec 71 20 2319
refl 19250
law 19263
subst 19261 5733 76 19262 19264
subst 19252 19253 83 19259 19265
* 8 114
+ 18558 65
= 19267 19268
spec 80 0 315
spec 79 20 19270
spec 19269 8 19271
subst 19249 19250 83 19266 19272
* 221 0
* 0 221
= 19274 19275
spec 72 21 315
spec 19276 0 19277
subst 19246 19247 83 19273 19278
gen 19279
gen 19280
gen 19281
mp 87 19244 19282
intro 19283
* 20 18344
* 20 185
+ 75 19286
= 19285 19287
imp 78 19288
all 19289
* 8 2
+ 65 19169
= 19291 19292
ind 78
* 20 2039
= 19295 0
= 75 0
+ 65 1
+ 75 1
= 19299 19216
refl 19298
law 19301
subst 19300 1 19169 19184 19302
= 0 19299
add0 65
law 19305
subst 19304 19298 65 19306 19302
subst 19297 19298 19292 19303 19307
= 19295 76
refl 19291
law 19310
subst 19309 2 0 2288 19311
subst 19296 65 19292 19308 19312
mp 19293 19294 19313
* 113 18357
= 19315 0
* 20 12
* 113 11090
= 19318 0
+ 74 20
* 113 21
+ 19321 113
= 19322 0
+ 77 20
+ 267 149
+ 19325 113
= 19326 0
+ 76 20
+ 75 19328
+ 149 113
+ 267 19330
= 19331 3758
* 113 9
= 0 19333
mulS 20 0
law 19335
refl 19286
law 19337
subst 19334 19286 19328 19336 19338
refl 19329
law 19340
subst 19332 19328 19286 19339 19341
+ 19325 0
+ 267 17577
= 19343 19344
+ 17755 8
+ 19346 0
+ 17755 11
= 19347 19348
all 19349
spec 26 75 315
spec 19350 76 19351
spec 19345 20 19352
subst 19327 19329 19287 19342 19353
= 19322 18024
refl 19320
law 19356
subst 19355 74 77 315 19357
subst 19323 19324 19287 19354 19358
mulS 20 11
law 19360
subst 19319 19320 19287 19359 19361
= 19315 18686
addS 8 0
law 19364
refl 19285
law 19366
subst 19363 18344 12 19365 19367
subst 19316 19317 19287 19362 19368
intro 19369
gen 19370
mp 19290 19314 19371
gen 19372
gen 19373
mp 81 19284 19374
intro 19375
* 185 8
= 19158 19377
imp 71 19378
all 19379
= 51 54
ind 71
= 19169 0
= 0 426
refl 54
law 19385
subst 19384 54 1 1585 19386
subst 19383 1 54 19387 19174
mp 19381 19382 19388
= 19205 0
= 19202 0
+ 70 8
* 9 20
= 0 19393
spec 68 0 315
spec 67 8 19395
refl 19377
law 19397
subst 19394 19377 19392 19396 19398
= 19202 45
refl 19200
law 19401
subst 19400 65 70 315 19402
subst 19391 19392 19377 19399 19403
subst 19390 19200 19377 19404 19208
intro 19405
gen 19406
mp 19380 19389 19407
gen 19408
mp 73 19376 19409
intro 19410
* 9 185
+ 19158 185
= 19412 19413
imp 67 19414
all 19415
* 185 1
+ 51 1
= 19417 19418
ind 67
* 9 1
= 19421 0
+ 19169 1
= 0 19423
add0 51
law 19425
refl 19418
law 19427
subst 19424 19418 51 19426 19428
subst 6602 51 19418 19429 19177
mul0 185
law 19431
subst 19422 1 19418 19430 19432
mp 19419 19420 19433
* 160 9
= 19435 0
+ 64 9
+ 8227 160
= 19438 0
+ 66 9
+ 75 8
+ 19441 160
= 19442 0
+ 66 8
s 19444
+ 19441 20
s 19446
= 19447 0
+ 19200 0
s 19449
+ 19202 8
s 19451
= 19452 0
+ 19200 185
+ 19202 9
= 19455 18346
refl 19454
law 19457
subst 19456 19200 19158 19211 19458
= 0 19455
addS 19200 0
law 19461
subst 19460 19454 19450 19462 19458
subst 19453 19454 19413 19459 19463
= 19447 185
+ 19441 0
+ 19216 8
= 19466 19467
+ 267 8
+ 19469 0
+ 3758 8
= 19470 19471
all 19472
spec 32 65 315
spec 19473 0 19474
spec 19468 8 19475
refl 19445
law 19477
subst 19465 19444 19449 19476 19478
subst 19448 19450 19413 19464 19479
addS 66 8
law 19481
subst 19443 19445 19413 19480 19482
= 19438 18350
refl 19437
law 19485
subst 19484 64 66 315 19486
subst 19439 19440 19413 19483 19487
mulS 9 0
law 19489
subst 19436 19437 19413 19488 19490
intro 19491
gen 19492
mp 19416 19434 19493
gen 19494
mp 69 19411 19495
intro 19496
* 57 185
= 19498 185
imp 62 19499
all 19500
* 57 1
= 19502 1
ind 62
mul0 57
law 19505
mp 19503 19504 19506
* 57 9
= 19508 0
+ 414 57
= 19510 0
s 1198
+ 414 1
s 19513
= 19514 0
s 61
s 414
= 19517 185
refl 19516
law 19519
subst 19518 61 0 315 19520
= 19514 185
add0 61
law 19523
refl 19512
law 19525
subst 19522 1198 61 19524 19526
subst 19515 19516 185 19521 19527
addS 61 1
law 19529
subst 19511 19512 185 19528 19530
mulS 57 0
law 19532
subst 19509 709 185 19531 19533
intro 19534
gen 19535
mp 19501 19507 19536
mp 63 19497 19537
intro 19538
* 8 57
= 19540 0
+ 51 0
+ 19169 8
= 19543 0
= 19543 16
refl 19542
law 19546
subst 19545 51 1 19174 19547
subst 19544 5 0 17989 19548
mulS 0 1
law 19550
subst 19541 19542 0 19549 19551
gen 19552
mp 60 19539 19553
intro 19554
* 1 185
= 19556 1
imp 55 19557
all 19558
ind 55
mul0 1
law 19561
mp 3130 19560 19562
* 1 9
= 19564 0
+ 426 1
= 19566 0
add0 54
law 19568
subst 19567 54 1 315 19569
mulS 1 0
law 19571
subst 19565 710 1 19570 19572
intro 19573
gen 19574
mp 19559 19563 19575
mp 56 19555 19576
intro 19577
gen 19174
mp 53 19578 19579
intro 19580
= 114 28
= 113 20
imp 19582 19583
= 129 11
imp 19585 1949
all 19586
spec 43 20 315
spec 19587 8 19588
spec 19584 0 19589
= 136 0
= 18454 0
spec 17 8 18003
subst 19592 16 11 19593 315
subst 19591 45 11 19594 18497
mp 39 19590 19595
intro 19596
gen 19597
gen 19598
gen 19599
mp 50 19581 19600
intro 19601
+ 20 185
= 19603 18344
imp 19604 40
imp 41 19605
all 19606
= 2039 2
imp 19608 105
ind 41
subst 19136 2 0 2288 315
subst 220 2039 0 19611 18364
intro 19612
mp 19609 19610 19613
= 18449 12
inj 28 11
law 19616
+ 113 9
= 19618 0
subst 19619 18344 12 19365 315
= 0 19618
addS 20 0
law 19622
refl 19603
law 19624
subst 19621 19603 18449 19623 19625
subst 18452 19603 12 19620 19626
mp 19615 19617 19627
mp 39 315 19628
intro 19629
intro 19630
gen 19631
mp 19607 19614 19632
gen 19633
gen 19634
mp 44 19602 19635
intro 19636
+ 113 21
= 19638 0
= 13797 0
+ 18019 0
+ 16228 0
+ 20 114
= 19642 19643
spec 18932 20 18933
spec 19644 0 19645
= 13797 16
spec 18465 8 18466
refl 22
law 19649
subst 19647 21 18019 19648 19650
subst 19640 19641 34 19646 19651
= 0 13797
+ 113 28
= 3655 19654
= 19064 18974
all 19656
spec 26 20 315
spec 19657 8 19658
spec 19655 0 19659
subst 19653 22 23 19660 19650
subst 19639 22 34 19652 19661
gen 19662
gen 19663
gen 19664
mp 38 19637 19665
intro 19666
+ 20 16
+ 136 20
= 0 19669
spec 19657 0 19658
spec 18931 8 19671
refl 29
law 19673
subst 19670 29 19668 19672 19674
= 19638 114
refl 23
law 19677
subst 19676 11 16 18373 19678
subst 19639 19668 29 19675 19679
subst 19640 23 29 19680 19660
gen 19681
gen 19682
gen 19683
mp 33 19667 19684
intro 19685
+ 21 185
+ 20 18344
= 19687 19688
imp 24 19689
all 19690
+ 11 1
+ 8 2
= 19692 19693
ind 24
+ 21 1
= 19696 0
= 21 28
= 0 2039
refl 2
law 19700
subst 19699 2 0 2288 19701
refl 11
law 19703
subst 19698 0 2 19702 19704
add0 11
law 19706
subst 19697 11 19693 19705 19707
mp 19694 19695 19708
+ 221 9
= 19710 0
s 22
s 13797
= 19713 0
s 23
s 19638
= 19716 0
+ 20 12
+ 113 11090
= 19719 114
= 0 18357
subst 19721 18344 12 19365 18418
refl 19718
law 19723
subst 19720 12 18344 19722 19724
= 0 19719
addS 20 11
law 19727
subst 19726 19718 19715 19728 19724
subst 19717 19718 19688 19725 19729
= 19713 185
refl 19712
law 19732
subst 19731 22 23 315 19733
subst 19714 19715 19688 19730 19734
addS 21 0
law 19736
subst 19711 19712 19688 19735 19737
intro 19738
gen 19739
mp 19691 19709 19740
gen 19741
gen 19742
mp 27 19686 19743
intro 19744
+ 185 8
= 18344 19746
imp 17 19747
all 19748
= 2 5
ind 17
= 0 2033
refl 5
law 19753
subst 19752 5 0 17989 19754
subst 19134 0 5 19755 2288
mp 19750 19751 19756
s 16
+ 9 20
= 0 19759
spec 14 0 315
spec 13 8 19761
refl 19746
law 19763
subst 19760 19746 19758 19762 19764
= 11090 185
refl 12
law 19767
subst 19766 11 16 315 19768
subst 13509 19758 19746 19765 19769
subst 18358 12 19746 19770 19365
intro 19771
gen 19772
mp 19749 19757 19773
gen 19774
mp 19 19745 19775
intro 19776
+ 9 185
s 18344
= 19778 19779
imp 13 19780
all 19781
+ 185 1
= 19783 18005
ind 13
+ 9 1
= 19786 0
subst 18299 0 2 19702 18321
add0 185
law 19789
subst 19787 185 18005 19788 19790
mp 19784 19785 19791
+ 160 9
= 19793 0
s 10
s 18359
= 19796 0
s 12
s 11090
= 19799 185
refl 19798
law 19801
subst 19800 12 18344 19722 19802
= 19796 185
refl 19795
law 19805
subst 19804 10 12 315 19806
subst 19797 19798 19779 19803 19807
addS 9 0
law 19809
subst 19794 19795 19779 19808 19810
intro 19811
gen 19812
mp 19782 19792 19813
gen 19814
mp 15 19777 19815
intro 19816
+ 1 185
= 19818 185
imp 6 19819
all 19820
ind 6
mp 785 19822 1617
+ 1 9
= 19824 0
s 5
s 2033
= 19827 185
refl 19826
law 19829
subst 19828 5 0 315 19830
addS 1 0
law 19832
subst 19825 19826 185 19831 19833
intro 19834
gen 19835
mp 19821 19823 19836
mp 7 19817 19837
intro 19838
gen 2288
mp 4 19839 19840"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 16 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → ((n3 + (Nat.succ 0)) = n0)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n3 = n0)) → False)) → False) → (((((∀ n4 : Nat, (((n2 + n3) = (n4 + n4)) → False)) → False) → ((∀ n4 : Nat, (((n0 + n1) = (((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0))) → False)) → False)) → ((((∀ n4 : Nat, (((n0 + n1) = (((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((n2 + n3) = (n4 + n4)) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n2 = n1)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n2 = (Nat.succ n1)))) → ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → ((n3 + (Nat.succ 0)) = n0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n3 = n0))) → (((∃ n4 : Nat, ((n2 + n3) = (n4 + n4))) → (∃ n4 : Nat, ((n0 + n1) = (((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0))))) ∧ ((∃ n4 : Nat, ((n0 + n1) = (((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)))) → (∃ n4 : Nat, ((n2 + n3) = (n4 + n4))))))))))) :=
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
