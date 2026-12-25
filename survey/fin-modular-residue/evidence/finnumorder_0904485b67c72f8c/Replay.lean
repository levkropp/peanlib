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
z
= 0 1
v n2
= 3 1
s 0
v n1
+ 5 6
v n4
= 7 8
s 3
v n0
+ 10 11
s 8
= 12 13
s 6
= 15 11
imp 14 16
imp 9 17
imp 4 18
imp 2 19
all 20
all 21
all 22
all 23
all 24"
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
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 0
= 28 8
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 0
= 97 20
imp 98 83
all 99
imp 100 83
= 97 8
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
v n4
+ 111 0
= 112 96
imp 113 83
all 114
imp 115 83
+ 111 20
+ 117 0
+ 96 8
= 118 119
imp 120 83
all 121
imp 122 83
imp 92 123
imp 116 124
all 125
all 126
all 127
all 128
s 20
+ 130 0
= 131 9
imp 132 83
all 133
imp 134 83
imp 92 135
all 136
all 137
= 10 8
imp 139 83
all 140
imp 141 83
imp 142 83
all 143
= 0 1
imp 145 83
s 0
= 8 147
imp 148 83
all 149
imp 150 83
imp 146 151
all 152
imp 92 83
= 11 20
imp 155 83
all 156
imp 157 83
imp 154 158
all 159
all 160
imp 88 83
= 131 8
imp 163 83
all 164
imp 165 83
imp 162 166
imp 92 167
all 168
all 169
imp 158 88
imp 92 171
all 172
all 173
= 10 20
imp 175 83
all 176
imp 177 83
imp 154 178
all 179
all 180
imp 166 83
imp 182 158
all 183
all 184
= 96 8
= 20 0
+ 96 20
= 188 11
imp 187 189
imp 186 190
all 191
all 192
all 193
all 194
+ 54 0
= 147 196
all 197
* 1 20
+ 199 0
= 8 200
imp 88 201
all 202
all 203
all 204
v n6
v n5
+ 206 207
= 208 20
+ 111 96
= 210 8
* 206 0
+ 212 111
* 207 0
+ 214 96
+ 213 215
+ 70 8
= 216 217
imp 211 218
imp 209 219
all 220
all 221
all 222
all 223
all 224
all 225
all 226
= 11 130
imp 228 83
all 229
imp 230 83
s 96
+ 232 0
= 233 8
imp 234 83
all 235
imp 236 83
= 11 232
imp 238 83
all 239
imp 240 83
= 130 0
imp 241 242
imp 237 243
hyp
spec 173 9 245
spec 244 0 246
= 10 130
imp 248 83
all 249
imp 250 83
imp 251 83
spec 184 0 245
spec 183 9 253
+ 1 207
+ 232 8
+ 255 256
+ 257 130
s 258
+ 259 0
= 260 258
imp 261 83
all 262
imp 263 83
+ 1 111
+ 265 131
+ 266 9
spec 143 267 245
s 111
+ 269 20
+ 96 270
s 207
+ 271 272
+ 273 9
+ 274 0
= 275 258
imp 276 83
all 277
imp 278 83
= 260 274
imp 280 83
all 281
imp 282 83
+ 1 206
+ 284 270
+ 285 232
s 286
+ 287 0
+ 272 96
+ 111 289
s 206
+ 290 291
+ 292 130
= 288 293
imp 294 83
all 295
imp 296 83
+ 293 0
= 298 8
imp 299 83
all 300
imp 301 83
= 288 8
imp 303 83
all 304
imp 305 83
imp 302 306
imp 297 307
v n7
+ 1 309
+ 310 289
+ 311 269
s 312
+ 313 0
= 314 20
imp 315 83
all 316
imp 317 83
= 314 8
imp 319 83
all 320
imp 321 83
imp 92 322
imp 318 323
all 324
+ 20 256
+ 326 269
+ 327 147
s 267
spec 109 329 245
spec 325 328 330
spec 308 267 331
+ 329 96
= 333 328
spec 281 96 245
+ 259 111
= 336 0
* 54 8
* 54 20
* 54 96
* 54 111
s 54
s 342
+ 341 343
+ 340 344
+ 339 345
+ 338 346
+ 55 347
= 0 274
= 274 0
+ 341 342
+ 340 351
+ 339 352
+ 338 353
+ 51 354
* 1 8
* 1 96
* 1 111
+ 358 54
+ 357 359
+ 199 360
+ 356 361
+ 55 362
+ 355 363
+ 354 362
= 365 347
+ 1 54
= 367 54
* 54 207
+ 369 342
+ 341 370
+ 340 371
+ 339 372
* 1 207
+ 374 54
+ 358 375
+ 357 376
+ 199 377
+ 373 378
+ 369 343
+ 341 380
+ 340 381
+ 339 382
= 379 383
+ 51 373
+ 55 378
+ 385 386
+ 55 383
= 387 388
imp 384 389
imp 368 390
* 54 206
+ 392 342
+ 369 393
+ 341 394
+ 340 395
* 1 206
+ 397 54
+ 374 398
+ 358 399
+ 357 400
+ 396 401
= 402 8
+ 51 396
+ 55 401
+ 404 405
+ 55 8
= 406 407
imp 403 408
imp 368 409
all 410
= 367 20
* 54 309
+ 413 342
+ 392 414
+ 369 415
+ 341 416
* 1 309
+ 418 54
+ 397 419
+ 374 420
+ 358 421
+ 417 422
= 423 8
+ 51 417
+ 55 422
+ 425 426
= 427 217
imp 424 428
imp 412 429
all 430
all 431
v n8
* 54 433
+ 434 342
+ 413 435
+ 392 436
+ 369 437
+ 438 96
= 439 8
+ 51 438
+ 55 96
+ 441 442
= 443 217
imp 440 444
imp 412 445
all 446
all 447
all 448
+ 51 111
+ 450 442
= 451 217
imp 211 452
imp 412 453
all 454
all 455
all 456
all 457
= 255 20
+ 450 215
= 460 217
imp 211 461
imp 459 462
all 463
all 464
all 465
all 466
all 467
spec 226 1 245
spec 468 54 469
spec 458 354 470
spec 449 362 471
spec 432 54 472
spec 411 347 473
spec 391 0 474
spec 6 54 245
mp 368 475 476
+ 353 361
= 478 346
+ 54 1
= 480 54
+ 372 377
= 482 382
+ 55 372
+ 51 377
+ 484 485
+ 55 382
= 486 487
imp 483 488
imp 481 489
+ 395 400
= 491 8
+ 55 395
+ 51 400
+ 493 494
= 495 407
imp 492 496
imp 481 497
all 498
= 480 20
+ 416 421
= 501 8
+ 55 416
+ 51 421
+ 503 504
= 505 217
imp 502 506
imp 500 507
all 508
all 509
+ 437 96
= 511 8
+ 55 437
+ 51 96
+ 513 514
= 515 217
imp 512 516
imp 500 517
all 518
all 519
all 520
+ 55 111
+ 522 514
= 523 217
imp 211 524
imp 500 525
all 526
all 527
all 528
all 529
+ 54 207
= 531 20
+ 522 215
= 533 217
imp 211 534
imp 532 535
all 536
all 537
all 538
all 539
all 540
spec 226 54 245
spec 541 1 542
spec 530 353 543
spec 521 361 544
spec 510 54 545
spec 499 346 546
spec 490 8 547
spec 3 54 245
mp 481 548 549
+ 352 360
= 551 345
+ 371 376
= 553 381
+ 55 371
+ 51 376
+ 555 556
+ 55 381
= 557 558
imp 554 559
imp 481 560
+ 394 399
= 562 8
+ 55 394
+ 51 399
+ 564 565
= 566 407
imp 563 567
imp 481 568
all 569
+ 415 420
= 571 8
+ 55 415
+ 51 420
+ 573 574
= 575 217
imp 572 576
imp 500 577
all 578
all 579
+ 436 96
= 581 8
+ 55 436
+ 583 514
= 584 217
imp 582 585
imp 500 586
all 587
all 588
all 589
spec 530 352 543
spec 590 360 591
spec 580 54 592
spec 570 345 593
spec 561 20 594
mp 481 595 549
+ 351 359
= 597 344
+ 370 375
= 599 380
+ 55 370
+ 51 375
+ 601 602
+ 55 380
= 603 604
imp 600 605
imp 481 606
+ 393 398
= 608 8
+ 55 393
+ 51 398
+ 610 611
= 612 407
imp 609 613
imp 481 614
all 615
+ 414 419
= 617 8
+ 55 414
+ 51 419
+ 619 620
= 621 217
imp 618 622
imp 500 623
all 624
all 625
+ 435 96
= 627 8
+ 55 435
+ 629 514
= 630 217
imp 628 631
imp 500 632
all 633
all 634
all 635
spec 530 351 543
spec 636 359 637
spec 626 54 638
spec 616 344 639
spec 607 96 640
mp 481 641 549
+ 342 54
= 643 343
+ 55 342
+ 51 54
+ 645 646
+ 55 343
= 647 648
imp 644 649
imp 481 650
= 643 8
= 647 407
imp 652 653
imp 481 654
all 655
= 647 217
imp 652 657
imp 500 658
all 659
all 660
+ 342 96
= 662 8
+ 645 514
= 664 217
imp 663 665
imp 500 666
all 667
all 668
all 669
spec 530 342 543
spec 670 54 671
spec 661 54 672
spec 656 343 673
spec 651 111 674
mp 481 675 549
= 643 0
+ 342 1
s 678
= 679 147
spec 3 342 245
refl 679
law 682
subst 680 678 342 681 683
addS 342 1
law 685
subst 677 679 343 684 686
mp 644 676 687
mp 598 642 688
mp 552 596 689
mp 479 550 690
mp 366 477 691
= 147 363
= 327 355
+ 356 373
= 273 695
= 9 0
+ 695 0
= 274 698
imp 697 699
imp 696 700
= 292 8
= 293 11
imp 242 703
imp 702 704
all 705
+ 291 111
+ 207 707
s 309
+ 708 709
= 710 8
+ 710 20
= 712 11
imp 187 713
imp 711 714
all 715
all 716
spec 194 327 245
spec 717 147 718
spec 706 355 719
spec 701 363 720
= 273 0
+ 340 359
+ 339 723
+ 338 724
+ 51 725
+ 341 54
+ 357 727
+ 199 728
+ 356 729
+ 51 730
+ 726 731
+ 725 730
= 733 354
+ 1 1
= 735 1
+ 341 375
+ 340 737
+ 339 738
+ 369 54
+ 358 740
+ 357 741
+ 199 742
+ 739 743
= 744 373
+ 51 739
+ 51 743
+ 746 747
= 748 385
imp 745 749
imp 736 750
+ 369 398
+ 341 752
+ 340 753
+ 392 54
+ 374 755
+ 358 756
+ 357 757
+ 754 758
= 759 8
+ 51 754
+ 51 758
+ 761 762
+ 51 8
= 763 764
imp 760 765
imp 736 766
all 767
= 735 20
+ 392 419
+ 369 770
+ 341 771
+ 413 54
+ 397 773
+ 374 774
+ 358 775
+ 772 776
= 777 8
+ 51 772
+ 51 776
+ 779 780
= 781 217
imp 778 782
imp 769 783
all 784
all 785
* 1 433
+ 787 54
+ 413 788
+ 392 789
+ 369 790
+ 791 96
= 792 8
+ 51 791
+ 794 514
= 795 217
imp 793 796
imp 769 797
all 798
all 799
all 800
+ 450 514
= 802 217
imp 211 803
imp 769 804
all 805
all 806
all 807
all 808
spec 468 1 469
spec 809 725 810
spec 801 730 811
spec 786 1 812
spec 768 354 813
spec 751 0 814
spec 3 1 245
mp 736 815 816
+ 724 729
= 818 353
+ 738 742
= 820 372
+ 55 738
+ 51 742
+ 822 823
= 824 484
imp 821 825
imp 481 826
+ 753 757
= 828 8
+ 55 753
+ 51 757
+ 830 831
= 832 407
imp 829 833
imp 481 834
all 835
+ 771 775
= 837 8
+ 55 771
+ 51 775
+ 839 840
= 841 217
imp 838 842
imp 500 843
all 844
all 845
+ 790 96
= 847 8
+ 55 790
+ 849 514
= 850 217
imp 848 851
imp 500 852
all 853
all 854
all 855
spec 530 724 543
spec 856 729 857
spec 846 54 858
spec 836 353 859
spec 827 8 860
mp 481 861 549
+ 723 728
= 863 352
+ 737 741
= 865 371
+ 55 737
+ 51 741
+ 867 868
= 869 555
imp 866 870
imp 481 871
+ 752 756
= 873 8
+ 55 752
+ 51 756
+ 875 876
= 877 407
imp 874 878
imp 481 879
all 880
+ 770 774
= 882 8
+ 55 770
+ 51 774
+ 884 885
= 886 217
imp 883 887
imp 500 888
all 889
all 890
+ 789 96
= 892 8
+ 55 789
+ 894 514
= 895 217
imp 893 896
imp 500 897
all 898
all 899
all 900
spec 530 723 543
spec 901 728 902
spec 891 54 903
spec 881 352 904
spec 872 20 905
mp 481 906 549
+ 359 727
= 908 351
+ 375 740
= 910 370
+ 55 375
+ 51 740
+ 912 913
= 914 601
imp 911 915
imp 481 916
+ 398 755
= 918 8
+ 55 398
+ 51 755
+ 920 921
= 922 407
imp 919 923
imp 481 924
all 925
+ 419 773
= 927 8
+ 55 419
+ 51 773
+ 929 930
= 931 217
imp 928 932
imp 500 933
all 934
all 935
+ 788 96
= 937 8
+ 55 788
+ 939 514
= 940 217
imp 938 941
imp 500 942
all 943
all 944
all 945
spec 530 359 543
spec 946 727 947
spec 936 54 948
spec 926 351 949
spec 917 96 950
mp 481 951 549
+ 54 54
= 953 342
+ 55 54
+ 646 955
= 956 645
imp 954 957
imp 368 958
= 953 8
= 956 407
imp 960 961
imp 368 962
all 963
= 956 217
imp 960 965
imp 412 966
all 967
all 968
+ 54 96
= 970 8
+ 646 442
= 972 217
imp 971 973
imp 412 974
all 975
all 976
all 977
spec 458 54 470
spec 978 54 979
spec 969 54 980
spec 964 342 981
spec 959 111 982
mp 368 983 476
= 953 0
s 480
= 986 147
refl 986
law 988
subst 987 480 54 549 989
addS 54 1
law 991
subst 985 986 342 990 992
mp 954 984 993
mp 909 952 994
mp 864 907 995
mp 819 862 996
mp 734 817 997
= 269 731
= 326 726
+ 356 739
= 271 1001
= 272 0
+ 1001 0
= 273 1004
imp 1003 1005
imp 1002 1006
= 290 8
= 291 0
= 292 11
imp 1009 1010
imp 1008 1011
all 1012
= 708 8
+ 708 20
= 1015 11
imp 187 1016
imp 1014 1017
all 1018
all 1019
spec 194 326 245
spec 1020 269 1021
spec 1013 726 1022
spec 1007 731 1023
= 271 0
+ 358 1
+ 357 1026
+ 339 1027
+ 356 1028
+ 51 1029
+ 199 723
+ 338 1031
+ 51 1032
+ 1030 1033
+ 1029 1032
= 1035 725
+ 374 1
+ 358 1037
+ 340 1038
+ 199 1039
+ 357 737
+ 339 1041
+ 1040 1042
= 1043 739
+ 51 1040
+ 51 1042
+ 1045 1046
= 1047 746
imp 1044 1048
imp 736 1049
+ 397 1
+ 374 1051
+ 341 1052
+ 357 1053
+ 358 752
+ 340 1055
+ 1054 1056
= 1057 8
+ 51 1054
+ 51 1056
+ 1059 1060
= 1061 764
imp 1058 1062
imp 736 1063
all 1064
+ 418 1
+ 397 1066
+ 369 1067
+ 358 1068
+ 374 770
+ 341 1070
+ 1069 1071
= 1072 8
+ 51 1069
+ 51 1071
+ 1074 1075
= 1076 217
imp 1073 1077
imp 769 1078
all 1079
all 1080
+ 787 1
+ 418 1082
+ 392 1083
+ 374 1084
+ 1085 96
= 1086 8
+ 51 1085
+ 1088 514
= 1089 217
imp 1087 1090
imp 769 1091
all 1092
all 1093
all 1094
spec 809 1029 810
spec 1095 1032 1096
spec 1081 1 1097
spec 1065 725 1098
spec 1050 0 1099
mp 736 1100 816
+ 1028 1031
= 1102 724
+ 1039 1041
= 1104 738
+ 51 1039
+ 55 1041
+ 1106 1107
= 1108 822
imp 1105 1109
imp 368 1110
+ 1053 1055
= 1112 8
+ 51 1053
+ 55 1055
+ 1114 1115
= 1116 407
imp 1113 1117
imp 368 1118
all 1119
+ 1068 1070
= 1121 8
+ 51 1068
+ 55 1070
+ 1123 1124
= 1125 217
imp 1122 1126
imp 412 1127
all 1128
all 1129
+ 1084 96
= 1131 8
+ 51 1084
+ 1133 442
= 1134 217
imp 1132 1135
imp 412 1136
all 1137
all 1138
all 1139
spec 458 1028 470
spec 1140 1031 1141
spec 1130 54 1142
spec 1120 724 1143
spec 1111 8 1144
mp 368 1145 476
+ 1027 723
= 1147 723
+ 1038 737
= 1149 737
+ 55 1038
+ 51 737
+ 1151 1152
= 1153 867
imp 1150 1154
imp 481 1155
+ 1052 752
= 1157 8
+ 55 1052
+ 51 752
+ 1159 1160
= 1161 407
imp 1158 1162
imp 481 1163
all 1164
+ 1067 770
= 1166 8
+ 55 1067
+ 51 770
+ 1168 1169
= 1170 217
imp 1167 1171
imp 500 1172
all 1173
all 1174
+ 1083 96
= 1176 8
+ 55 1083
+ 1178 514
= 1179 217
imp 1177 1180
imp 500 1181
all 1182
all 1183
all 1184
spec 530 1027 543
spec 1185 723 1186
spec 1175 54 1187
spec 1165 723 1188
spec 1156 20 1189
mp 481 1190 549
+ 1026 359
= 1192 359
+ 1037 375
= 1194 375
+ 51 1037
+ 1196 912
= 1197 912
imp 1195 1198
imp 368 1199
+ 1051 398
= 1201 8
+ 51 1051
+ 1203 920
= 1204 407
imp 1202 1205
imp 368 1206
all 1207
+ 1066 419
= 1209 8
+ 51 1066
+ 1211 929
= 1212 217
imp 1210 1213
imp 412 1214
all 1215
all 1216
+ 1082 96
= 1218 8
+ 51 1082
+ 1220 442
= 1221 217
imp 1219 1222
imp 412 1223
all 1224
all 1225
all 1226
spec 458 1026 470
spec 1227 359 1228
spec 1217 54 1229
spec 1208 359 1230
spec 1200 96 1231
mp 368 1232 476
+ 51 1
+ 1234 646
= 1235 646
imp 368 1236
imp 736 1237
= 367 8
= 1235 764
imp 1239 1240
imp 736 1241
all 1242
= 1235 217
imp 1239 1244
imp 769 1245
all 1246
all 1247
+ 1 96
= 1249 8
+ 1234 514
= 1251 217
imp 1250 1252
imp 769 1253
all 1254
all 1255
all 1256
spec 809 1 810
spec 1257 54 1258
spec 1248 1 1259
spec 1243 54 1260
spec 1238 111 1261
mp 736 1262 816
mp 368 1263 476
mp 1193 1233 1264
mp 1148 1191 1265
mp 1103 1146 1266
mp 1036 1101 1267
= 256 1033
= 20 1030
+ 356 1040
= 96 1271
= 270 0
+ 1271 0
= 271 1274
imp 1273 1275
imp 1272 1276
= 111 8
= 289 0
= 290 11
imp 1279 1280
imp 1278 1281
all 1282
= 207 8
+ 207 20
= 1285 11
imp 187 1286
imp 1284 1287
all 1288
all 1289
spec 194 20 245
spec 1290 256 1291
spec 1283 1030 1292
spec 1277 1033 1293
= 0 1271
= 1271 0
+ 1 20
spec 6 20 245
+ 1 1029
+ 1 1040
= 1300 5
= 1040 0
+ 1 1028
+ 1 1039
= 1304 5
= 1039 0
+ 20 1
add0 20
law 1308
+ 20 1027
+ 96 1038
= 1311 97
= 1038 0
add0 1
law 1314
+ 1 1026
+ 1 1037
= 1317 5
= 1037 0
= 1037 2
spec 52 111 245
refl 1026
law 1322
subst 1320 358 1 1321 1323
subst 1319 735 1 1315 1324
refl 1316
law 1326
subst 1318 1026 1 1325 1327
+ 0 1037
= 1038 1329
spec 52 96 245
refl 1027
law 1332
subst 1330 357 1 1331 1333
subst 1313 1316 735 1328 1334
subst 1313 735 1 1315 1335
refl 1310
law 1337
subst 1312 1027 1 1336 1338
+ 0 1038
= 1039 1340
spec 56 20 245
refl 1028
law 1343
subst 1341 339 20 1342 1344
subst 1306 1310 1307 1339 1345
subst 1306 1307 20 1309 1346
refl 1303
law 1348
subst 1305 1028 20 1347 1349
+ 0 1039
= 1040 1351
spec 52 8 245
refl 1029
law 1354
subst 1352 356 1 1353 1355
subst 1302 1303 1297 1350 1356
subst 1302 1297 20 1298 1357
refl 1299
law 1359
subst 1301 1029 20 1358 1360
+ 0 1040
= 1271 1362
spec 52 0 245
refl 1030
law 1365
subst 1363 51 1 1364 1366
subst 1296 1299 1297 1361 1367
subst 1296 1297 20 1298 1368
subst 1295 1030 20 1369 1366
mp 1270 1294 1370
+ 356 1031
+ 51 1372
+ 199 1027
+ 338 1374
+ 51 1375
+ 1373 1376
+ 1372 1375
= 1378 1032
+ 199 1041
+ 357 1038
+ 339 1381
+ 1380 1382
= 1383 1042
+ 51 1380
+ 51 1382
+ 1385 1386
= 1387 1046
imp 1384 1388
imp 736 1389
+ 357 1055
+ 358 1052
+ 340 1392
+ 1391 1393
= 1394 8
+ 51 1391
+ 51 1393
+ 1396 1397
= 1398 764
imp 1395 1399
imp 736 1400
all 1401
+ 358 1070
+ 374 1067
+ 341 1404
+ 1403 1405
= 1406 8
+ 51 1403
+ 51 1405
+ 1408 1409
= 1410 217
imp 1407 1411
imp 769 1412
all 1413
all 1414
+ 397 789
+ 374 1416
+ 1417 96
= 1418 8
+ 51 1417
+ 1420 514
= 1421 217
imp 1419 1422
imp 769 1423
all 1424
all 1425
all 1426
spec 809 1372 810
spec 1427 1375 1428
spec 1415 1 1429
spec 1402 1032 1430
spec 1390 0 1431
mp 736 1432 816
+ 1031 1374
= 1434 1031
+ 1041 1381
= 1436 1041
+ 51 1041
+ 55 1381
+ 1438 1439
= 1440 1107
imp 1437 1441
imp 368 1442
+ 1055 1392
= 1444 8
+ 51 1055
+ 55 1392
+ 1446 1447
= 1448 407
imp 1445 1449
imp 368 1450
all 1451
+ 1070 1404
= 1453 8
+ 51 1070
+ 55 1404
+ 1455 1456
= 1457 217
imp 1454 1458
imp 412 1459
all 1460
all 1461
+ 1416 96
= 1463 8
+ 51 1416
+ 1465 442
= 1466 217
imp 1464 1467
imp 412 1468
all 1469
all 1470
all 1471
spec 458 1031 470
spec 1472 1374 1473
spec 1462 54 1474
spec 1452 1031 1475
spec 1443 8 1476
mp 368 1477 476
+ 723 1027
= 1479 723
+ 737 1038
= 1481 737
+ 51 1038
+ 1152 1483
= 1484 1152
imp 1482 1485
imp 736 1486
+ 752 1052
= 1488 8
+ 51 1052
+ 1160 1490
= 1491 764
imp 1489 1492
imp 736 1493
all 1494
+ 770 1067
= 1496 8
+ 51 1067
+ 1169 1498
= 1499 217
imp 1497 1500
imp 769 1501
all 1502
all 1503
+ 51 789
+ 1505 514
= 1506 217
imp 893 1507
imp 769 1508
all 1509
all 1510
all 1511
spec 809 723 810
spec 1512 1027 1513
spec 1504 1 1514
spec 1495 723 1515
spec 1487 20 1516
mp 736 1517 816
+ 359 1026
= 1519 359
+ 375 1037
= 1521 375
+ 912 1196
= 1523 912
imp 1522 1524
imp 481 1525
+ 398 1051
= 1527 8
+ 920 1203
= 1529 407
imp 1528 1530
imp 481 1531
all 1532
+ 419 1066
= 1534 8
+ 929 1211
= 1536 217
imp 1535 1537
imp 500 1538
all 1539
all 1540
spec 946 1026 947
spec 1541 54 1542
spec 1533 359 1543
spec 1526 96 1544
mp 481 1545 549
+ 646 1234
= 1547 646
imp 481 1548
imp 736 1549
= 480 8
= 1547 764
imp 1551 1552
imp 736 1553
all 1554
= 1547 217
imp 1551 1556
imp 769 1557
all 1558
all 1559
+ 646 514
= 1561 217
imp 971 1562
imp 769 1563
all 1564
all 1565
all 1566
spec 809 54 810
spec 1567 1 1568
spec 1560 1 1569
spec 1555 54 1570
spec 1550 111 1571
mp 736 1572 816
mp 481 1573 549
mp 1520 1546 1574
mp 1480 1518 1575
mp 1435 1478 1576
mp 1379 1433 1577
= 8 1376
= 232 1373
+ 356 1380
= 269 1581
+ 1581 0
= 270 1583
imp 187 1584
imp 1582 1585
= 272 8
= 96 0
= 289 11
imp 1588 1589
imp 1587 1590
all 1591
= 291 8
+ 291 20
= 1594 11
imp 187 1595
imp 1593 1596
all 1597
all 1598
spec 194 232 245
spec 1599 8 1600
spec 1592 1373 1601
spec 1586 1376 1602
= 269 0
+ 54 111
= 1605 0
+ 51 362
+ 340 1026
+ 199 1608
+ 356 1609
+ 51 1610
+ 1607 1611
+ 362 1610
= 1613 1372
+ 341 1037
+ 357 1615
+ 199 1616
+ 378 1617
= 1618 1380
+ 51 378
+ 51 1617
+ 1620 1621
= 1622 1385
imp 1619 1623
imp 736 1624
+ 369 1051
+ 358 1626
+ 357 1627
+ 401 1628
= 1629 8
+ 51 401
+ 51 1628
+ 1631 1632
= 1633 764
imp 1630 1634
imp 736 1635
all 1636
+ 392 1066
+ 374 1638
+ 358 1639
+ 422 1640
= 1641 8
+ 51 422
+ 51 1640
+ 1643 1644
= 1645 217
imp 1642 1646
imp 769 1647
all 1648
all 1649
+ 418 788
+ 397 1651
+ 374 1652
+ 1653 96
= 1654 8
+ 51 1653
+ 1656 514
= 1657 217
imp 1655 1658
imp 769 1659
all 1660
all 1661
all 1662
spec 809 362 810
spec 1663 1610 1664
spec 1650 1 1665
spec 1637 1372 1666
spec 1625 0 1667
mp 736 1668 816
+ 361 1609
= 1670 1031
+ 377 1616
= 1672 1041
+ 51 1616
+ 485 1674
= 1675 1438
imp 1673 1676
imp 736 1677
+ 400 1627
= 1679 8
+ 51 1627
+ 494 1681
= 1682 764
imp 1680 1683
imp 736 1684
all 1685
+ 421 1639
= 1687 8
+ 51 1639
+ 504 1689
= 1690 217
imp 1688 1691
imp 769 1692
all 1693
all 1694
+ 1652 96
= 1696 8
+ 51 1652
+ 1698 514
= 1699 217
imp 1697 1700
imp 769 1701
all 1702
all 1703
all 1704
spec 809 361 810
spec 1705 1609 1706
spec 1695 1 1707
spec 1686 1031 1708
spec 1678 8 1709
mp 736 1710 816
+ 360 1608
= 1712 723
+ 376 1615
= 1714 737
+ 51 1615
+ 556 1716
= 1717 1152
imp 1715 1718
imp 736 1719
+ 399 1626
= 1721 8
+ 51 1626
+ 565 1723
= 1724 764
imp 1722 1725
imp 736 1726
all 1727
+ 420 1638
= 1729 8
+ 51 1638
+ 574 1731
= 1732 217
imp 1730 1733
imp 769 1734
all 1735
all 1736
+ 1651 96
= 1738 8
+ 51 1651
+ 1740 514
= 1741 217
imp 1739 1742
imp 769 1743
all 1744
all 1745
all 1746
spec 809 360 810
spec 1747 1608 1748
spec 1737 1 1749
spec 1728 723 1750
spec 1720 20 1751
mp 736 1752 816
+ 55 1037
+ 602 1754
= 1755 912
imp 1522 1756
imp 368 1757
+ 55 1051
+ 611 1759
= 1760 407
imp 1528 1761
imp 368 1762
all 1763
+ 55 1066
+ 620 1765
= 1766 217
imp 1535 1767
imp 412 1768
all 1769
all 1770
+ 51 788
+ 1772 442
= 1773 217
imp 938 1774
imp 412 1775
all 1776
all 1777
all 1778
spec 458 359 470
spec 1779 1026 1780
spec 1771 54 1781
spec 1764 359 1782
spec 1758 96 1783
mp 368 1784 476
mp 1520 1785 1574
mp 1713 1753 1786
mp 1671 1711 1787
mp 1614 1669 1788
= 96 1611
= 54 1607
+ 356 378
= 54 1792
= 111 0
+ 1792 0
= 1605 1795
imp 1794 1796
imp 1793 1797
= 54 8
= 207 0
= 531 11
imp 1800 1801
imp 1799 1802
all 1803
+ 54 20
= 1805 11
imp 187 1806
imp 1799 1807
all 1808
all 1809
spec 194 54 245
spec 1810 96 1811
spec 1804 1607 1812
spec 1798 1611 1813
= 54 362
= 54 0
+ 356 0
= 54 1817
imp 1816 1818
spec 204 0 245
spec 203 54 1820
spec 1819 362 1821
= 54 361
= 54 200
imp 1816 1824
+ 357 0
= 8 1826
imp 88 1827
all 1828
spec 204 8 245
spec 1829 54 1830
spec 1825 361 1831
= 54 360
= 54 1826
imp 1816 1834
+ 358 0
= 8 1836
imp 88 1837
all 1838
spec 204 20 245
spec 1839 54 1840
spec 1835 360 1841
= 54 359
= 54 1836
imp 1816 1844
+ 374 0
= 8 1846
imp 88 1847
all 1848
spec 204 96 245
spec 1849 54 1850
spec 1845 359 1851
= 54 54
= 54 1846
imp 1816 1854
+ 397 0
= 8 1856
imp 88 1857
all 1858
spec 204 111 245
spec 1859 54 1860
spec 1855 54 1861
refl 54
law 1863
mp 1853 1862 1864
mp 1843 1852 1865
mp 1833 1842 1866
mp 1823 1832 1867
mp 1815 1822 1868
mp 1791 1814 1869
+ 356 1617
= 0 1871
= 1871 0
spec 6 96 245
+ 1 1610
+ 1 1617
= 1876 5
= 1617 0
+ 1 1609
+ 1 1616
= 1880 5
= 1616 0
+ 1 1608
+ 1 1615
= 1884 5
= 1615 0
+ 96 1
add0 96
law 1888
+ 96 1026
+ 111 1037
= 1891 112
refl 1890
law 1893
subst 1892 1026 1 1325 1894
= 1615 1329
spec 56 96 245
refl 1608
law 1898
subst 1896 340 96 1897 1899
subst 1886 1890 1887 1895 1900
subst 1886 1887 96 1889 1901
refl 1883
law 1903
subst 1885 1608 96 1902 1904
+ 0 1615
= 1616 1906
spec 52 20 245
refl 1609
law 1909
subst 1907 199 1 1908 1910
subst 1882 1883 1249 1905 1911
subst 1882 1249 96 1874 1912
refl 1879
law 1914
subst 1881 1609 96 1913 1915
+ 0 1616
= 1617 1917
refl 1610
law 1919
subst 1918 356 1 1353 1920
subst 1878 1879 1249 1916 1921
subst 1878 1249 96 1874 1922
refl 1875
law 1924
subst 1877 1610 96 1923 1925
+ 0 1617
= 1871 1927
refl 1611
law 1929
subst 1928 51 1 1364 1930
subst 1873 1875 1249 1926 1931
subst 1873 1249 96 1874 1932
subst 1872 1611 96 1933 1930
mp 1790 1870 1934
subst 1606 1612 1373 1789 1935
spec 197 96 245
subst 1604 970 1373 1936 1937
mp 1580 1603 1938
+ 356 1382
= 0 1940
= 1940 0
+ 1 8
spec 6 8 245
+ 1 1375
+ 1 1382
= 1946 5
= 1382 0
+ 8 1
add0 8
law 1950
+ 8 1374
+ 20 1381
= 1953 28
= 1381 0
+ 1 1027
+ 1 1038
= 1957 5
refl 1956
law 1959
subst 1958 1027 1 1336 1960
= 1381 1340
refl 1374
law 1963
subst 1962 199 1 1908 1964
subst 1955 1956 735 1961 1965
subst 1955 735 1 1315 1966
refl 1952
law 1968
subst 1954 1374 1 1967 1969
+ 0 1381
= 1382 1971
spec 56 8 245
refl 1375
law 1974
subst 1972 338 8 1973 1975
subst 1948 1952 1949 1970 1976
subst 1948 1949 8 1951 1977
refl 1945
law 1979
subst 1947 1375 8 1978 1980
+ 0 1382
= 1940 1982
refl 1376
law 1984
subst 1983 51 1 1364 1985
subst 1942 1945 1943 1981 1986
subst 1942 1943 8 1944 1987
subst 1941 1376 8 1988 1985
mp 1579 1939 1989
subst 1273 1377 1033 1578 1990
mp 1269 1371 1991
subst 1025 1034 726 1268 1992
mp 1000 1024 1993
= 531 0
+ 341 1
+ 357 1996
+ 199 1997
+ 356 1998
+ 51 1999
+ 1607 2000
+ 362 1999
= 2002 730
+ 369 1
+ 358 2004
+ 357 2005
+ 199 2006
+ 378 2007
= 2008 743
+ 51 2007
+ 1620 2010
= 2011 747
imp 2009 2012
imp 736 2013
+ 392 1
+ 374 2015
+ 358 2016
+ 357 2017
+ 401 2018
= 2019 8
+ 51 2018
+ 1631 2021
= 2022 764
imp 2020 2023
imp 736 2024
all 2025
+ 413 1
+ 397 2027
+ 374 2028
+ 358 2029
+ 422 2030
= 2031 8
+ 51 2030
+ 1643 2033
= 2034 217
imp 2032 2035
imp 769 2036
all 2037
all 2038
spec 1663 1999 1664
spec 2039 1 2040
spec 2026 730 2041
spec 2014 0 2042
mp 736 2043 816
+ 361 1998
= 2045 729
+ 377 2006
= 2047 742
+ 51 2006
+ 485 2049
= 2050 823
imp 2048 2051
imp 736 2052
+ 400 2017
= 2054 8
+ 51 2017
+ 494 2056
= 2057 764
imp 2055 2058
imp 736 2059
all 2060
+ 421 2029
= 2062 8
+ 51 2029
+ 504 2064
= 2065 217
imp 2063 2066
imp 769 2067
all 2068
all 2069
spec 1705 1998 1706
spec 2070 1 2071
spec 2061 729 2072
spec 2053 8 2073
mp 736 2074 816
+ 360 1997
= 2076 728
+ 376 2005
= 2078 741
+ 51 2005
+ 556 2080
= 2081 868
imp 2079 2082
imp 736 2083
+ 399 2016
= 2085 8
+ 51 2016
+ 565 2087
= 2088 764
imp 2086 2089
imp 736 2090
all 2091
+ 420 2028
= 2093 8
+ 51 2028
+ 574 2095
= 2096 217
imp 2094 2097
imp 769 2098
all 2099
all 2100
spec 1747 1997 1748
spec 2101 1 2102
spec 2092 728 2103
spec 2084 20 2104
mp 736 2105 816
+ 359 1996
= 2107 727
+ 375 2004
= 2109 740
+ 51 2004
+ 602 2111
= 2112 913
imp 2110 2113
imp 736 2114
+ 398 2015
= 2116 8
+ 51 2015
+ 611 2118
= 2119 764
imp 2117 2120
imp 736 2121
all 2122
+ 419 2027
= 2124 8
+ 51 2027
+ 620 2126
= 2127 217
imp 2125 2128
imp 769 2129
all 2130
all 2131
+ 1772 514
= 2133 217
imp 938 2134
imp 769 2135
all 2136
all 2137
all 2138
spec 809 359 810
spec 2139 1996 2140
spec 2132 1 2141
spec 2123 727 2142
spec 2115 96 2143
mp 736 2144 816
+ 55 1
+ 646 2146
= 2147 955
imp 481 2148
imp 368 2149
= 2147 407
imp 1551 2151
imp 368 2152
all 2153
= 2147 217
imp 1551 2155
imp 412 2156
all 2157
all 2158
spec 978 1 979
spec 2159 54 2160
spec 2154 54 2161
spec 2150 111 2162
mp 368 2163 476
mp 481 2164 549
mp 2108 2145 2165
mp 2077 2106 2166
mp 2046 2075 2167
mp 2003 2044 2168
= 111 2000
= 531 1795
imp 1800 2171
imp 1793 2172
= 206 0
+ 54 206
= 2175 11
imp 2174 2176
imp 1799 2177
all 2178
spec 1810 111 1811
spec 2179 1607 2180
spec 2173 2000 2181
mp 1791 2182 1869
+ 356 2007
= 0 2184
= 2184 0
spec 6 111 245
+ 1 1999
+ 1 2007
= 2189 5
= 2007 0
+ 1 1998
+ 1 2006
= 2193 5
= 2006 0
+ 1 1997
+ 1 2005
= 2197 5
= 2005 0
+ 1 1996
+ 1 2004
= 2201 5
= 2004 0
+ 111 1
add0 111
law 2205
= 2004 2
spec 56 111 245
refl 1996
law 2209
subst 2207 341 111 2208 2210
subst 2203 2204 111 2206 2211
refl 2200
law 2213
subst 2202 1996 111 2212 2214
+ 0 2004
= 2005 2216
refl 1997
law 2218
subst 2217 357 1 1331 2219
subst 2199 2200 265 2215 2220
subst 2199 265 111 2187 2221
refl 2196
law 2223
subst 2198 1997 111 2222 2224
+ 0 2005
= 2006 2226
refl 1998
law 2228
subst 2227 199 1 1908 2229
subst 2195 2196 265 2225 2230
subst 2195 265 111 2187 2231
refl 2192
law 2233
subst 2194 1998 111 2232 2234
+ 0 2006
= 2007 2236
refl 1999
law 2238
subst 2237 356 1 1353 2239
subst 2191 2192 265 2235 2240
subst 2191 265 111 2187 2241
refl 2188
law 2243
subst 2190 1999 111 2242 2244
+ 0 2007
= 2184 2246
refl 2000
law 2248
subst 2247 51 1 1364 2249
subst 2186 2188 265 2245 2250
subst 2186 265 111 2187 2251
subst 2185 2000 111 2252 2249
mp 2170 2183 2253
subst 1995 2001 731 2169 2254
spec 197 111 245
subst 1003 1605 731 2255 2256
mp 999 1994 2257
subst 722 732 355 998 2258
mp 694 721 2259
+ 54 8
= 2261 0
+ 356 1374
+ 55 2263
+ 1607 2264
+ 362 2263
= 2266 362
+ 199 1381
+ 378 2268
= 2269 378
+ 55 2268
+ 1620 2271
= 2272 386
imp 2270 2273
imp 368 2274
+ 357 1392
+ 401 2276
= 2277 8
+ 55 2276
+ 1631 2279
= 2280 407
imp 2278 2281
imp 368 2282
all 2283
+ 358 1404
+ 422 2285
= 2286 8
+ 55 2285
+ 1643 2288
= 2289 217
imp 2287 2290
imp 412 2291
all 2292
all 2293
+ 1656 442
= 2295 217
imp 1655 2296
imp 412 2297
all 2298
all 2299
all 2300
spec 458 362 470
spec 2301 2263 2302
spec 2294 54 2303
spec 2284 362 2304
spec 2275 0 2305
mp 368 2306 476
+ 361 1374
= 2308 361
+ 377 1381
= 2310 377
+ 51 1381
+ 485 2312
= 2313 485
imp 2311 2314
imp 736 2315
+ 400 1392
= 2317 8
+ 51 1392
+ 494 2319
= 2320 764
imp 2318 2321
imp 736 2322
all 2323
+ 421 1404
= 2325 8
+ 51 1404
+ 504 2327
= 2328 217
imp 2326 2329
imp 769 2330
all 2331
all 2332
spec 1705 1374 1706
spec 2333 1 2334
spec 2324 361 2335
spec 2316 8 2336
mp 736 2337 816
+ 360 1027
= 2339 360
+ 376 1038
= 2341 376
+ 556 1483
= 2343 556
imp 2342 2344
imp 736 2345
+ 399 1052
= 2347 8
+ 565 1490
= 2349 764
imp 2348 2350
imp 736 2351
all 2352
+ 420 1067
= 2354 8
+ 574 1498
= 2356 217
imp 2355 2357
imp 769 2358
all 2359
all 2360
spec 1747 1027 1748
spec 2361 1 2362
spec 2353 360 2363
spec 2346 20 2364
mp 736 2365 816
+ 602 1196
= 2367 602
imp 1522 2368
imp 736 2369
+ 611 1203
= 2371 764
imp 1528 2372
imp 736 2373
all 2374
+ 620 1211
= 2376 217
imp 1535 2377
imp 769 2378
all 2379
all 2380
spec 2139 1026 2140
spec 2381 1 2382
spec 2375 359 2383
spec 2370 96 2384
mp 736 2385 816
mp 1520 2386 1574
mp 2340 2366 2387
mp 2309 2338 2388
mp 2267 2307 2389
= 0 2264
= 2261 1795
imp 88 2392
imp 1793 2393
spec 1810 0 1811
spec 1809 1607 2395
spec 2394 2264 2396
mp 1791 2397 1869
+ 338 2268
= 0 2399
= 2399 0
add0 0
law 2402
+ 0 2263
+ 8 2268
= 2405 11
= 2268 0
+ 1 1374
+ 1 1381
= 2409 5
refl 2408
law 2411
subst 2410 1374 1 1967 2412
= 2268 1971
refl 2263
law 2415
subst 2414 356 1 1353 2416
subst 2407 2408 735 2413 2417
subst 2407 735 1 1315 2418
refl 2404
law 2420
subst 2406 2263 1 2419 2421
+ 0 2268
= 2399 2423
spec 56 0 245
refl 2264
law 2426
subst 2424 55 0 2425 2427
subst 2401 2404 2 2422 2428
subst 2401 2 0 2403 2429
subst 2400 2264 0 2430 2427
mp 2391 2398 2431
subst 2262 2265 363 2390 2432
spec 197 0 245
subst 697 196 363 2433 2434
mp 693 2260 2435
subst 350 364 348 692 2436
refl 328
law 2438
subst 349 328 348 2437 2439
+ 357 344
+ 339 2441
+ 338 2442
+ 55 2443
+ 2444 1611
+ 2443 1610
= 2446 347
+ 358 380
+ 340 2448
+ 339 2449
+ 2450 1617
= 2451 383
+ 55 2450
+ 2453 1621
= 2454 388
imp 2452 2455
imp 481 2456
+ 392 343
+ 374 2458
+ 341 2459
+ 340 2460
+ 2461 1628
= 2462 8
+ 55 2461
+ 2464 1632
= 2465 407
imp 2463 2466
imp 481 2467
all 2468
+ 413 343
+ 397 2470
+ 369 2471
+ 341 2472
+ 2473 1640
= 2474 8
+ 55 2473
+ 2476 1644
= 2477 217
imp 2475 2478
imp 500 2479
all 2480
all 2481
+ 434 343
+ 418 2483
+ 392 2484
+ 369 2485
+ 2486 96
= 2487 8
+ 55 2486
+ 2489 514
= 2490 217
imp 2488 2491
imp 500 2492
all 2493
all 2494
all 2495
spec 530 2443 543
spec 2496 1610 2497
spec 2482 54 2498
spec 2469 347 2499
spec 2457 0 2500
mp 481 2501 549
+ 2442 1609
= 2503 346
+ 2449 1616
= 2505 382
+ 55 2449
+ 2507 1674
= 2508 487
imp 2506 2509
imp 481 2510
+ 2460 1627
= 2512 8
+ 55 2460
+ 2514 1681
= 2515 407
imp 2513 2516
imp 481 2517
all 2518
+ 2472 1639
= 2520 8
+ 55 2472
+ 2522 1689
= 2523 217
imp 2521 2524
imp 500 2525
all 2526
all 2527
+ 2485 96
= 2529 8
+ 55 2485
+ 2531 514
= 2532 217
imp 2530 2533
imp 500 2534
all 2535
all 2536
all 2537
spec 530 2442 543
spec 2538 1609 2539
spec 2528 54 2540
spec 2519 346 2541
spec 2511 8 2542
mp 481 2543 549
+ 2441 1608
= 2545 345
+ 2448 1615
= 2547 381
+ 55 2448
+ 2549 1716
= 2550 558
imp 2548 2551
imp 481 2552
+ 2459 1626
= 2554 8
+ 55 2459
+ 2556 1723
= 2557 407
imp 2555 2558
imp 481 2559
all 2560
+ 2471 1638
= 2562 8
+ 55 2471
+ 2564 1731
= 2565 217
imp 2563 2566
imp 500 2567
all 2568
all 2569
+ 2484 96
= 2571 8
+ 55 2484
+ 2573 514
= 2574 217
imp 2572 2575
imp 500 2576
all 2577
all 2578
all 2579
spec 530 2441 543
spec 2580 1608 2581
spec 2570 54 2582
spec 2561 345 2583
spec 2553 20 2584
mp 481 2585 549
+ 344 1026
= 2587 344
+ 380 1037
= 2589 380
+ 51 380
+ 2591 1754
= 2592 604
imp 2590 2593
imp 368 2594
+ 2458 1051
= 2596 8
+ 51 2458
+ 2598 1759
= 2599 407
imp 2597 2600
imp 368 2601
all 2602
+ 2470 1066
= 2604 8
+ 51 2470
+ 2606 1765
= 2607 217
imp 2605 2608
imp 412 2609
all 2610
all 2611
+ 2483 96
= 2613 8
+ 51 2483
+ 2615 442
= 2616 217
imp 2614 2617
imp 412 2618
all 2619
all 2620
all 2621
spec 458 344 470
spec 2622 1026 2623
spec 2612 54 2624
spec 2603 344 2625
spec 2595 96 2626
mp 368 2627 476
+ 343 1
= 2629 343
+ 648 1234
= 2631 648
imp 2630 2632
imp 481 2633
= 2629 8
= 2631 407
imp 2635 2636
imp 481 2637
all 2638
= 2631 217
imp 2635 2640
imp 500 2641
all 2642
all 2643
+ 343 96
= 2645 8
+ 648 514
= 2647 217
imp 2646 2648
imp 500 2649
all 2650
all 2651
all 2652
spec 530 343 543
spec 2653 1 2654
spec 2644 54 2655
spec 2639 343 2656
spec 2634 111 2657
mp 481 2658 549
spec 3 343 245
mp 2630 2659 2660
mp 2588 2628 2661
mp 2546 2586 2662
mp 2504 2544 2663
mp 2447 2502 2664
= 329 2444
+ 338 2450
= 259 2667
+ 2667 0
= 336 2669
imp 1794 2670
imp 2668 2671
= 287 8
+ 287 207
= 2674 11
imp 1800 2675
imp 2673 2676
all 2677
= 313 8
+ 313 20
= 2680 11
imp 187 2681
imp 2679 2682
all 2683
all 2684
spec 194 329 245
spec 2685 96 2686
spec 2678 2444 2687
spec 2672 1611 2688
= 259 0
+ 54 267
+ 54 258
= 2692 0
+ 357 351
+ 339 2694
+ 338 2695
+ 55 2696
+ 1607 2697
+ 362 2696
= 2699 2443
+ 358 370
+ 340 2701
+ 339 2702
+ 378 2703
= 2704 2450
+ 55 2703
+ 1620 2706
= 2707 2453
imp 2705 2708
imp 368 2709
+ 374 393
+ 341 2711
+ 340 2712
+ 401 2713
= 2714 8
+ 55 2713
+ 1631 2716
= 2717 407
imp 2715 2718
imp 368 2719
all 2720
+ 397 414
+ 369 2722
+ 341 2723
+ 422 2724
= 2725 8
+ 55 2724
+ 1643 2727
= 2728 217
imp 2726 2729
imp 412 2730
all 2731
all 2732
spec 2301 2696 2302
spec 2733 54 2734
spec 2721 2443 2735
spec 2710 0 2736
mp 368 2737 476
+ 361 2695
= 2739 2442
+ 377 2702
= 2741 2449
+ 55 2702
+ 485 2743
= 2744 2507
imp 2742 2745
imp 368 2746
+ 400 2712
= 2748 8
+ 55 2712
+ 494 2750
= 2751 407
imp 2749 2752
imp 368 2753
all 2754
+ 421 2723
= 2756 8
+ 55 2723
+ 504 2758
= 2759 217
imp 2757 2760
imp 412 2761
all 2762
all 2763
+ 1698 442
= 2765 217
imp 1697 2766
imp 412 2767
all 2768
all 2769
all 2770
spec 458 361 470
spec 2771 2695 2772
spec 2764 54 2773
spec 2755 2442 2774
spec 2747 8 2775
mp 368 2776 476
+ 360 2694
= 2778 2441
+ 376 2701
= 2780 2448
+ 55 2701
+ 556 2782
= 2783 2549
imp 2781 2784
imp 368 2785
+ 399 2711
= 2787 8
+ 55 2711
+ 565 2789
= 2790 407
imp 2788 2791
imp 368 2792
all 2793
+ 420 2722
= 2795 8
+ 55 2722
+ 574 2797
= 2798 217
imp 2796 2799
imp 412 2800
all 2801
all 2802
+ 1740 442
= 2804 217
imp 1739 2805
imp 412 2806
all 2807
all 2808
all 2809
spec 458 360 470
spec 2810 2694 2811
spec 2803 54 2812
spec 2794 2441 2813
spec 2786 20 2814
mp 368 2815 476
+ 359 351
= 2817 344
+ 375 370
= 2819 380
+ 51 370
+ 602 2821
= 2822 2591
imp 2820 2823
imp 736 2824
+ 398 393
= 2826 8
+ 51 393
+ 611 2828
= 2829 764
imp 2827 2830
imp 736 2831
all 2832
+ 419 414
= 2834 8
+ 51 414
+ 620 2836
= 2837 217
imp 2835 2838
imp 769 2839
all 2840
all 2841
spec 2139 351 2140
spec 2842 1 2843
spec 2833 344 2844
spec 2825 96 2845
mp 736 2846 816
+ 54 342
= 2848 343
+ 646 645
= 2850 648
imp 2849 2851
imp 368 2852
= 2848 8
= 2850 407
imp 2854 2855
imp 368 2856
all 2857
= 2850 217
imp 2854 2859
imp 412 2860
all 2861
all 2862
spec 978 342 979
spec 2863 54 2864
spec 2858 343 2865
spec 2853 111 2866
mp 368 2867 476
= 2848 0
+ 0 54
= 196 2870
spec 18 54 245
spec 2871 342 2872
subst 2869 643 343 687 2873
mp 2849 2868 2874
mp 2818 2847 2875
mp 2779 2816 2876
mp 2740 2777 2877
mp 2700 2738 2878
= 267 2697
= 258 0
= 2692 1795
imp 2881 2882
imp 1793 2883
= 286 0
+ 54 286
= 2886 11
imp 2885 2887
imp 1799 2888
all 2889
spec 1810 267 1811
spec 2890 1607 2891
spec 2884 2697 2892
mp 1791 2893 1869
+ 339 728
+ 356 2895
+ 55 2896
+ 338 361
+ 51 2898
+ 2897 2899
+ 2896 2898
= 2901 2696
+ 340 741
+ 199 2903
+ 339 377
+ 2904 2905
= 2906 2703
+ 55 2904
+ 51 2905
+ 2908 2909
= 2910 2706
imp 2907 2911
imp 481 2912
+ 341 756
+ 357 2914
+ 340 400
+ 2915 2916
= 2917 8
+ 55 2915
+ 51 2916
+ 2919 2920
= 2921 407
imp 2918 2922
imp 481 2923
all 2924
+ 369 774
+ 358 2926
+ 341 421
+ 2927 2928
= 2929 8
+ 55 2927
+ 51 2928
+ 2931 2932
= 2933 217
imp 2930 2934
imp 500 2935
all 2936
all 2937
+ 434 54
+ 418 2939
+ 392 2940
+ 374 2941
+ 2942 96
= 2943 8
+ 55 2942
+ 2945 514
= 2946 217
imp 2944 2947
imp 500 2948
all 2949
all 2950
all 2951
spec 530 2896 543
spec 2952 2898 2953
spec 2938 54 2954
spec 2925 2696 2955
spec 2913 0 2956
mp 481 2957 549
+ 2895 361
= 2959 2695
+ 2903 377
= 2961 2702
+ 51 2903
+ 55 377
+ 2963 2964
= 2965 2743
imp 2962 2966
imp 368 2967
+ 2914 400
= 2969 8
+ 51 2914
+ 55 400
+ 2971 2972
= 2973 407
imp 2970 2974
imp 368 2975
all 2976
+ 2926 421
= 2978 8
+ 51 2926
+ 55 421
+ 2980 2981
= 2982 217
imp 2979 2983
imp 412 2984
all 2985
all 2986
+ 2941 96
= 2988 8
+ 51 2941
+ 2990 442
= 2991 217
imp 2989 2992
imp 412 2993
all 2994
all 2995
all 2996
spec 458 2895 470
spec 2997 361 2998
spec 2987 54 2999
spec 2977 2695 3000
spec 2968 8 3001
mp 368 3002 476
+ 728 360
= 3004 2694
+ 741 376
= 3006 2701
+ 55 741
+ 3008 556
= 3009 2782
imp 3007 3010
imp 481 3011
+ 756 399
= 3013 8
+ 55 756
+ 3015 565
= 3016 407
imp 3014 3017
imp 481 3018
all 3019
+ 774 420
= 3021 8
+ 55 774
+ 3023 574
= 3024 217
imp 3022 3025
imp 500 3026
all 3027
all 3028
+ 2940 96
= 3030 8
+ 55 2940
+ 3032 514
= 3033 217
imp 3031 3034
imp 500 3035
all 3036
all 3037
all 3038
spec 530 728 543
spec 3039 360 3040
spec 3029 54 3041
spec 3020 2694 3042
spec 3012 20 3043
mp 481 3044 549
+ 727 359
= 3046 351
+ 740 375
= 3048 370
+ 913 602
= 3050 2821
imp 3049 3051
imp 736 3052
+ 755 398
= 3054 8
+ 921 611
= 3056 764
imp 3055 3057
imp 736 3058
all 3059
+ 773 419
= 3061 8
+ 930 620
= 3063 217
imp 3062 3064
imp 769 3065
all 3066
all 3067
+ 2939 96
= 3069 8
+ 51 2939
+ 3071 514
= 3072 217
imp 3070 3073
imp 769 3074
all 3075
all 3076
all 3077
spec 809 727 810
spec 3078 359 3079
spec 3068 1 3080
spec 3060 351 3081
spec 3053 96 3082
mp 736 3083 816
+ 955 646
= 3085 645
imp 954 3086
imp 481 3087
= 3085 407
imp 960 3089
imp 481 3090
all 3091
= 3085 217
imp 960 3093
imp 500 3094
all 3095
all 3096
+ 955 514
= 3098 217
imp 971 3099
imp 500 3100
all 3101
all 3102
all 3103
spec 530 54 543
spec 3104 54 3105
spec 3097 54 3106
spec 3092 342 3107
spec 3088 111 3108
mp 481 3109 549
mp 954 3110 993
mp 3047 3084 3111
mp 3005 3045 3112
mp 2960 3003 3113
mp 2902 2958 3114
= 9 2899
= 266 2897
+ 338 2904
= 257 3118
+ 3118 0
= 258 3120
imp 242 3121
imp 3119 3122
= 285 8
= 232 0
= 286 11
imp 3125 3126
imp 3124 3127
all 3128
= 311 8
+ 311 20
= 3131 11
imp 187 3132
imp 3130 3133
all 3134
all 3135
spec 194 266 245
spec 3136 9 3137
spec 3129 2897 3138
spec 3123 2899 3139
= 257 0
+ 339 360
+ 356 3142
+ 55 3143
+ 2000 3144
+ 1999 3143
= 3146 2896
+ 340 376
+ 199 3148
+ 2007 3149
= 3150 2904
+ 55 3149
+ 2010 3152
= 3153 2908
imp 3151 3154
imp 368 3155
+ 341 399
+ 357 3157
+ 2018 3158
= 3159 8
+ 55 3158
+ 2021 3161
= 3162 407
imp 3160 3163
imp 368 3164
all 3165
+ 369 420
+ 358 3167
+ 2030 3168
= 3169 8
+ 55 3168
+ 2033 3171
= 3172 217
imp 3170 3173
imp 412 3174
all 3175
all 3176
+ 434 1
+ 418 3178
+ 397 3179
+ 374 3180
+ 3181 96
= 3182 8
+ 51 3181
+ 3184 442
= 3185 217
imp 3183 3186
imp 412 3187
all 3188
all 3189
all 3190
spec 458 1999 470
spec 3191 3143 3192
spec 3177 54 3193
spec 3166 2896 3194
spec 3156 0 3195
mp 368 3196 476
+ 1998 3142
= 3198 2895
+ 2006 3148
= 3200 2903
+ 51 3148
+ 2049 3202
= 3203 2963
imp 3201 3204
imp 736 3205
+ 2017 3157
= 3207 8
+ 51 3157
+ 2056 3209
= 3210 764
imp 3208 3211
imp 736 3212
all 3213
+ 2029 3167
= 3215 8
+ 51 3167
+ 2064 3217
= 3218 217
imp 3216 3219
imp 769 3220
all 3221
all 3222
+ 3180 96
= 3224 8
+ 51 3180
+ 3226 514
= 3227 217
imp 3225 3228
imp 769 3229
all 3230
all 3231
all 3232
spec 809 1998 810
spec 3233 3142 3234
spec 3223 1 3235
spec 3214 2895 3236
spec 3206 8 3237
mp 736 3238 816
+ 1997 360
= 3240 728
+ 2005 376
= 3242 741
+ 55 376
+ 2080 3244
= 3245 3008
imp 3243 3246
imp 368 3247
+ 2016 399
= 3249 8
+ 55 399
+ 2087 3251
= 3252 407
imp 3250 3253
imp 368 3254
all 3255
+ 2028 420
= 3257 8
+ 55 420
+ 2095 3259
= 3260 217
imp 3258 3261
imp 412 3262
all 3263
all 3264
+ 3179 96
= 3266 8
+ 51 3179
+ 3268 442
= 3269 217
imp 3267 3270
imp 412 3271
all 3272
all 3273
all 3274
spec 458 1997 470
spec 3275 360 3276
spec 3265 54 3277
spec 3256 728 3278
spec 3248 20 3279
mp 368 3280 476
+ 1996 359
= 3282 727
+ 2004 375
= 3284 740
+ 2111 602
= 3286 913
imp 3285 3287
imp 736 3288
+ 2015 398
= 3290 8
+ 2118 611
= 3292 764
imp 3291 3293
imp 736 3294
all 3295
+ 2027 419
= 3297 8
+ 2126 620
= 3299 217
imp 3298 3300
imp 769 3301
all 3302
all 3303
+ 3178 96
= 3305 8
+ 51 3178
+ 3307 514
= 3308 217
imp 3306 3309
imp 769 3310
all 3311
all 3312
all 3313
spec 809 1996 810
spec 3314 359 3315
spec 3304 1 3316
spec 3296 727 3317
spec 3289 96 3318
mp 736 3319 816
+ 2146 646
= 3321 955
imp 368 3322
imp 481 3323
= 3321 407
imp 1239 3325
imp 481 3326
all 3327
= 3321 217
imp 1239 3329
imp 500 3330
all 3331
all 3332
+ 2146 514
= 3334 217
imp 1250 3335
imp 500 3336
all 3337
all 3338
all 3339
spec 530 1 543
spec 3340 54 3341
spec 3333 54 3342
spec 3328 54 3343
spec 3324 111 3344
mp 481 3345 549
mp 368 3346 476
mp 3283 3320 3347
mp 3241 3281 3348
mp 3199 3239 3349
mp 3147 3197 3350
= 131 3144
= 265 2000
= 255 2184
= 256 0
+ 2184 0
= 257 3356
imp 3355 3357
imp 3354 3358
= 284 8
= 285 11
imp 1273 3361
imp 3360 3362
all 3363
= 310 8
+ 310 20
= 3366 11
imp 187 3367
imp 3365 3368
all 3369
all 3370
spec 194 265 245
spec 3371 131 3372
spec 3364 2000 3373
spec 3359 3144 3374
= 255 0
+ 51 2263
+ 3377 2000
+ 2263 1999
= 3379 1999
+ 2268 2007
= 3381 2007
+ 51 2268
+ 3383 2010
= 3384 2010
imp 3382 3385
imp 736 3386
+ 2276 2018
= 3388 8
+ 51 2276
+ 3390 2021
= 3391 764
imp 3389 3392
imp 736 3393
all 3394
+ 2285 2030
= 3396 8
+ 51 2285
+ 3398 2033
= 3399 217
imp 3397 3400
imp 769 3401
all 3402
all 3403
+ 397 1083
+ 374 3405
+ 3406 96
= 3407 8
+ 51 3406
+ 3409 514
= 3410 217
imp 3408 3411
imp 769 3412
all 3413
all 3414
all 3415
spec 809 2263 810
spec 3416 1999 3417
spec 3404 1 3418
spec 3395 1999 3419
spec 3387 0 3420
mp 736 3421 816
+ 1374 1998
= 3423 1998
+ 1381 2006
= 3425 2006
+ 2312 2049
= 3427 2049
imp 3426 3428
imp 736 3429
+ 1392 2017
= 3431 8
+ 2319 2056
= 3433 764
imp 3432 3434
imp 736 3435
all 3436
+ 1404 2029
= 3438 8
+ 2327 2064
= 3440 217
imp 3439 3441
imp 769 3442
all 3443
all 3444
+ 3405 96
= 3446 8
+ 51 3405
+ 3448 514
= 3449 217
imp 3447 3450
imp 769 3451
all 3452
all 3453
all 3454
spec 809 1374 810
spec 3455 1998 3456
spec 3445 1 3457
spec 3437 1998 3458
spec 3430 8 3459
mp 736 3460 816
+ 1027 1997
= 3462 1997
+ 1038 2005
= 3464 2005
+ 1483 2080
= 3466 2080
imp 3465 3467
imp 736 3468
+ 1052 2016
= 3470 8
+ 1490 2087
= 3472 764
imp 3471 3473
imp 736 3474
all 3475
+ 1067 2028
= 3477 8
+ 1498 2095
= 3479 217
imp 3478 3480
imp 769 3481
all 3482
all 3483
+ 51 1083
+ 3485 514
= 3486 217
imp 1177 3487
imp 769 3488
all 3489
all 3490
all 3491
spec 809 1027 810
spec 3492 1997 3493
spec 3484 1 3494
spec 3476 1997 3495
spec 3469 20 3496
mp 736 3497 816
+ 1026 1996
= 3499 1996
+ 1037 2004
= 3501 2004
+ 1196 2111
= 3503 2111
imp 3502 3504
imp 736 3505
+ 1051 2015
= 3507 8
+ 1203 2118
= 3509 764
imp 3508 3510
imp 736 3511
all 3512
+ 1066 2027
= 3514 8
+ 1211 2126
= 3516 217
imp 3515 3517
imp 769 3518
all 3519
all 3520
+ 1220 514
= 3522 217
imp 1219 3523
imp 769 3524
all 3525
all 3526
all 3527
spec 809 1026 810
spec 3528 1996 3529
spec 3521 1 3530
spec 3513 1996 3531
spec 3506 96 3532
mp 736 3533 816
+ 1234 2146
= 3535 2146
imp 736 3536
imp 368 3537
= 735 8
= 3535 407
imp 3539 3540
imp 368 3541
all 3542
= 3535 217
imp 3539 3544
imp 412 3545
all 3546
all 3547
+ 1234 442
= 3549 217
imp 1250 3550
imp 412 3551
all 3552
all 3553
all 3554
spec 458 1 470
spec 3555 1 3556
spec 3548 54 3557
spec 3543 1 3558
spec 3538 111 3559
mp 368 3560 476
mp 736 3561 816
mp 3500 3534 3562
mp 3463 3498 3563
mp 3424 3461 3564
mp 3380 3422 3565
= 1 3377
+ 356 2268
= 1 3568
+ 3568 0
= 255 3570
imp 1800 3571
imp 3569 3572
= 1 8
= 284 11
imp 2174 3575
imp 3574 3576
all 3577
= 1297 11
imp 187 3579
imp 3574 3580
all 3581
all 3582
spec 194 1 245
spec 3583 111 3584
spec 3578 3377 3585
spec 3573 2000 3586
= 1 2263
= 1 0
= 1 1817
imp 3589 3590
spec 203 1 1820
spec 3591 2263 3592
= 1 1374
= 1 200
imp 3589 3595
spec 1829 1 1830
spec 3596 1374 3597
= 1 1027
= 1 1826
imp 3589 3600
spec 1839 1 1840
spec 3601 1027 3602
= 1 1026
= 1 1836
imp 3589 3605
spec 1849 1 1850
spec 3606 1026 3607
= 1 1
= 1 1846
imp 3589 3610
spec 1859 1 1860
spec 3611 1 3612
refl 1
law 3614
mp 3609 3613 3615
mp 3604 3608 3616
mp 3599 3603 3617
mp 3594 3598 3618
mp 3588 3593 3619
mp 3567 3587 3620
mp 2170 3621 2253
subst 3376 3378 2000 3566 3622
mp 3353 3375 3623
+ 51 3143
+ 3625 2264
+ 3143 2263
= 3627 3143
+ 3149 2268
= 3629 3149
+ 51 3149
+ 3631 2271
= 3632 3152
imp 3630 3633
imp 368 3634
+ 3158 2276
= 3636 8
+ 51 3158
+ 3638 2279
= 3639 407
imp 3637 3640
imp 368 3641
all 3642
+ 3168 2285
= 3644 8
+ 51 3168
+ 3646 2288
= 3647 217
imp 3645 3648
imp 412 3649
all 3650
all 3651
+ 392 1651
+ 374 3653
+ 3654 96
= 3655 8
+ 51 3654
+ 3657 442
= 3658 217
imp 3656 3659
imp 412 3660
all 3661
all 3662
all 3663
spec 458 3143 470
spec 3664 2263 3665
spec 3652 54 3666
spec 3643 3143 3667
spec 3635 0 3668
mp 368 3669 476
+ 3142 1374
= 3671 3142
+ 3148 1381
= 3673 3148
+ 3202 2312
= 3675 3202
imp 3674 3676
imp 736 3677
+ 3157 1392
= 3679 8
+ 3209 2319
= 3681 764
imp 3680 3682
imp 736 3683
all 3684
+ 3167 1404
= 3686 8
+ 3217 2327
= 3688 217
imp 3687 3689
imp 769 3690
all 3691
all 3692
+ 3653 96
= 3694 8
+ 51 3653
+ 3696 514
= 3697 217
imp 3695 3698
imp 769 3699
all 3700
all 3701
all 3702
spec 809 3142 810
spec 3703 1374 3704
spec 3693 1 3705
spec 3685 3142 3706
spec 3678 8 3707
mp 736 3708 816
+ 3244 1483
= 3710 3244
imp 2342 3711
imp 481 3712
+ 3251 1490
= 3714 407
imp 2348 3715
imp 481 3716
all 3717
+ 3259 1498
= 3719 217
imp 2355 3720
imp 500 3721
all 3722
all 3723
+ 55 1651
+ 3725 514
= 3726 217
imp 1739 3727
imp 500 3728
all 3729
all 3730
all 3731
spec 530 360 543
spec 3732 1027 3733
spec 3724 54 3734
spec 3718 360 3735
spec 3713 20 3736
mp 481 3737 549
mp 2340 3738 2387
mp 3672 3709 3739
mp 3628 3670 3740
= 130 3625
+ 356 3149
= 232 3743
+ 3743 0
= 256 3745
imp 88 3746
imp 3744 3747
= 269 8
= 270 11
imp 187 3750
imp 3749 3751
all 3752
+ 272 20
= 3754 11
imp 187 3755
imp 1587 3756
all 3757
all 3758
spec 194 130 245
spec 3759 0 3760
spec 3753 3625 3761
spec 3748 2264 3762
= 970 0
+ 1607 1030
+ 362 1029
= 3766 3143
+ 378 1040
= 3768 3149
+ 1620 1045
= 3770 3631
imp 3769 3771
imp 736 3772
+ 401 1054
= 3774 8
+ 1631 1059
= 3776 764
imp 3775 3777
imp 736 3778
all 3779
+ 422 1069
= 3781 8
+ 1643 1074
= 3783 217
imp 3782 3784
imp 769 3785
all 3786
all 3787
spec 1663 1029 1664
spec 3788 1 3789
spec 3780 3143 3790
spec 3773 0 3791
mp 736 3792 816
+ 361 1028
= 3794 3142
+ 377 1039
= 3796 3148
+ 485 1106
= 3798 3202
imp 3797 3799
imp 736 3800
+ 400 1053
= 3802 8
+ 494 1114
= 3804 764
imp 3803 3805
imp 736 3806
all 3807
+ 421 1068
= 3809 8
+ 504 1123
= 3811 217
imp 3810 3812
imp 769 3813
all 3814
all 3815
spec 1705 1028 1706
spec 3816 1 3817
spec 3808 3142 3818
spec 3801 8 3819
mp 736 3820 816
+ 556 1151
= 3822 3244
imp 2342 3823
imp 368 3824
+ 565 1159
= 3826 407
imp 2348 3827
imp 368 3828
all 3829
+ 574 1168
= 3831 217
imp 2355 3832
imp 412 3833
all 3834
all 3835
spec 2810 1027 2811
spec 3836 54 3837
spec 3830 360 3838
spec 3825 20 3839
mp 368 3840 476
mp 2340 3841 2387
mp 3795 3821 3842
mp 3767 3793 3843
= 970 1795
imp 1588 3845
imp 1793 3846
= 1605 11
imp 1794 3848
imp 1799 3849
all 3850
spec 1810 20 1811
spec 3851 1607 3852
spec 3847 1030 3853
mp 1791 3854 1869
mp 1270 3855 1370
subst 3764 3765 3625 3844 3856
spec 197 20 245
subst 3125 1805 3625 3857 3858
mp 3742 3763 3859
mp 2391 3860 2431
subst 3355 3626 3144 3741 3861
mp 3352 3624 3862
subst 3141 3145 2897 3351 3863
mp 3117 3140 3864
= 1805 0
+ 1607 1376
+ 362 1375
= 3868 2898
+ 378 1382
= 3870 2905
+ 1620 1386
= 3872 2909
imp 3871 3873
imp 736 3874
+ 401 1393
= 3876 8
+ 1631 1397
= 3878 764
imp 3877 3879
imp 736 3880
all 3881
+ 422 1405
= 3883 8
+ 1643 1409
= 3885 217
imp 3884 3886
imp 769 3887
all 3888
all 3889
spec 1663 1375 1664
spec 3890 1 3891
spec 3882 2898 3892
spec 3875 0 3893
mp 736 3894 816
+ 485 1439
= 3896 2964
imp 2311 3897
imp 368 3898
+ 494 1447
= 3900 407
imp 2318 3901
imp 368 3902
all 3903
+ 504 1456
= 3905 217
imp 2326 3906
imp 412 3907
all 3908
all 3909
spec 2771 1374 2772
spec 3910 54 3911
spec 3904 361 3912
spec 3899 8 3913
mp 368 3914 476
mp 2309 3915 2388
mp 3869 3895 3916
= 1805 1795
imp 187 3918
imp 1793 3919
= 970 11
imp 1588 3921
imp 1799 3922
all 3923
spec 1810 8 1811
spec 3924 1607 3925
spec 3920 1376 3926
mp 1791 3927 1869
mp 1579 3928 1989
subst 3866 3867 2899 3917 3929
spec 197 8 245
subst 242 2261 2899 3930 3931
mp 3116 3865 3932
subst 2881 2900 2697 3115 3933
mp 2880 2894 3934
subst 2693 2698 2444 2879 3935
spec 197 267 245
subst 2690 2691 2444 3936 3937
mp 2666 2689 3938
mp 1790 3939 1934
subst 337 2445 348 2665 3940
subst 337 348 328 2440 3941
mp 334 335 3942
intro 3943
mp 283 332 3944
+ 273 0
= 3946 257
imp 3947 83
all 3948
imp 3949 83
+ 292 0
= 3951 285
imp 3952 83
all 3953
imp 3954 83
+ 285 8
= 298 3956
imp 3957 83
all 3958
imp 3959 83
imp 166 3960
imp 3955 3961
+ 710 0
= 3963 311
imp 3964 83
all 3965
imp 3966 83
+ 712 0
+ 311 8
= 3968 3969
imp 3970 83
all 3971
imp 3972 83
imp 92 3973
imp 3967 3974
all 3975
+ 709 207
+ 206 3977
s 433
+ 3978 3979
+ 3980 0
= 3981 96
imp 3982 83
all 3983
imp 3984 83
+ 3980 20
+ 3986 0
= 3987 119
imp 3988 83
all 3989
imp 3990 83
imp 92 3991
imp 3985 3992
all 3993
all 3994
spec 128 327 245
spec 3995 266 3996
spec 3976 147 3997
spec 3962 9 3998
+ 272 0
= 4000 256
imp 4001 83
all 4002
imp 4003 83
+ 271 0
= 4005 255
imp 4006 83
all 4007
imp 4008 83
+ 290 0
= 4010 284
imp 4011 83
all 4012
imp 4013 83
+ 291 0
= 4015 8
imp 4016 83
all 4017
imp 4018 83
+ 284 8
= 3951 4020
imp 4021 83
all 4022
imp 4023 83
imp 4019 4024
imp 4014 4025
+ 708 0
= 4027 310
imp 4028 83
all 4029
imp 4030 83
+ 1015 0
+ 310 8
= 4032 4033
imp 4034 83
all 4035
imp 4036 83
imp 92 4037
imp 4031 4038
all 4039
+ 3978 0
= 4041 96
imp 4042 83
all 4043
imp 4044 83
+ 3978 20
+ 4046 0
= 4047 119
imp 4048 83
all 4049
imp 4050 83
imp 92 4051
imp 4045 4052
all 4053
all 4054
spec 128 326 245
spec 4055 265 4056
spec 4040 269 4057
spec 4026 131 4058
+ 270 0
= 4060 207
imp 4061 83
all 4062
imp 4063 83
= 97 1
imp 4065 83
all 4066
imp 4067 83
= 112 1
imp 4069 83
all 4070
imp 4071 83
+ 289 0
= 4073 8
imp 4074 83
all 4075
imp 4076 83
= 4010 1943
imp 4078 83
all 4079
imp 4080 83
imp 4077 4081
imp 4072 4082
+ 207 0
= 4084 1
imp 4085 83
all 4086
imp 4087 83
+ 1285 0
= 4089 1943
imp 4090 83
all 4091
imp 4092 83
imp 92 4093
imp 4088 4094
all 4095
+ 206 0
= 4097 96
imp 4098 83
all 4099
imp 4100 83
+ 206 20
+ 4102 0
= 4103 119
imp 4104 83
all 4105
imp 4106 83
imp 92 4107
imp 4101 4108
all 4109
all 4110
spec 128 20 245
spec 4111 1 4112
spec 4096 256 4113
spec 4083 111 4114
= 20 1
= 112 8
imp 4117 83
all 4118
imp 4119 83
imp 1588 4120
spec 94 20 245
spec 4121 1 4122
mp 4116 4123 245
mp 4068 4115 4124
= 256 111
imp 1273 4077
spec 94 256 245
spec 4127 111 4128
mp 4126 4129 245
mp 4064 4125 4130
mp 4009 4059 4131
= 269 131
imp 1003 4019
spec 94 269 245
spec 4134 131 4135
= 0 256
refl 131
law 4138
subst 4137 131 269 245 4139
mp 4133 4136 4140
mp 4004 4132 4141
mp 3950 3999 4142
mp 251 4143 245
mp 279 3945 4144
mp 264 268 4145
intro 4146
mp 252 254 4147
mp 166 247 4148
s 130
+ 4150 0
= 4151 8
imp 4152 83
all 4153
imp 4154 83
imp 4155 83
s 232
+ 4157 0
= 4158 8
imp 4159 83
all 4160
imp 4161 83
imp 4162 83
imp 4163 241
spec 184 9 245
spec 4164 0 4165
+ 1 270
+ 4167 272
+ 4168 8
s 4169
+ 4170 0
= 4171 4169
imp 4172 83
all 4173
imp 4174 83
+ 1 256
+ 4176 269
+ 4177 0
spec 143 4178 245
+ 111 207
+ 4180 256
+ 4181 4150
+ 4182 0
= 4183 4169
imp 4184 83
all 4185
imp 4186 83
= 4171 4182
imp 4188 83
all 4189
imp 4190 83
+ 1 289
+ 4192 291
+ 4193 20
s 4194
+ 4195 0
+ 207 206
+ 4197 270
+ 4198 4157
= 4196 4199
imp 4200 83
all 4201
imp 4202 83
+ 4199 0
= 4204 8
imp 4205 83
all 4206
imp 4207 83
= 4196 8
imp 4209 83
all 4210
imp 4211 83
imp 4208 4212
imp 4203 4213
+ 1 707
+ 4215 709
+ 4216 96
s 4217
+ 4218 0
= 4219 20
imp 4220 83
all 4221
imp 4222 83
= 4219 8
imp 4224 83
all 4225
imp 4226 83
imp 92 4227
imp 4223 4228
all 4229
+ 96 111
+ 4231 131
s 9
+ 4232 4233
s 4178
spec 109 4235 245
spec 4230 4234 4236
spec 4214 4178 4237
+ 4235 20
= 4239 4234
spec 4189 20 245
+ 4170 96
= 4242 0
= 0 4182
= 4182 0
+ 340 727
+ 339 4246
+ 356 4247
+ 55 4248
+ 358 342
+ 357 4250
+ 199 4251
+ 338 4252
+ 51 4253
+ 4249 4254
+ 4248 4253
= 4256 347
+ 341 740
+ 340 4258
+ 199 4259
+ 374 342
+ 358 4261
+ 357 4262
+ 339 4263
+ 4260 4264
= 4265 383
+ 55 4260
+ 51 4264
+ 4267 4268
= 4269 388
imp 4266 4270
imp 481 4271
+ 369 755
+ 341 4273
+ 357 4274
+ 397 342
+ 374 4276
+ 358 4277
+ 340 4278
+ 4275 4279
= 4280 8
+ 55 4275
+ 51 4279
+ 4282 4283
= 4284 407
imp 4281 4285
imp 481 4286
all 4287
+ 392 773
+ 369 4289
+ 358 4290
+ 418 342
+ 397 4292
+ 374 4293
+ 341 4294
+ 4291 4295
= 4296 8
+ 55 4291
+ 51 4295
+ 4298 4299
= 4300 217
imp 4297 4301
imp 500 4302
all 4303
all 4304
+ 413 2939
+ 392 4306
+ 374 4307
+ 4308 96
= 4309 8
+ 55 4308
+ 4311 514
= 4312 217
imp 4310 4313
imp 500 4314
all 4315
all 4316
all 4317
spec 530 4248 543
spec 4318 4253 4319
spec 4305 54 4320
spec 4288 347 4321
spec 4272 0 4322
mp 481 4323 549
+ 4247 4252
= 4325 346
+ 4259 4263
= 4327 382
+ 51 4259
+ 55 4263
+ 4329 4330
= 4331 487
imp 4328 4332
imp 368 4333
+ 4274 4278
= 4335 8
+ 51 4274
+ 55 4278
+ 4337 4338
= 4339 407
imp 4336 4340
imp 368 4341
all 4342
+ 4290 4294
= 4344 8
+ 51 4290
+ 55 4294
+ 4346 4347
= 4348 217
imp 4345 4349
imp 412 4350
all 4351
all 4352
+ 4307 96
= 4354 8
+ 51 4307
+ 4356 442
= 4357 217
imp 4355 4358
imp 412 4359
all 4360
all 4361
all 4362
spec 458 4247 470
spec 4363 4252 4364
spec 4353 54 4365
spec 4343 346 4366
spec 4334 8 4367
mp 368 4368 476
+ 4246 4251
= 4370 345
+ 4258 4262
= 4372 381
+ 55 4258
+ 51 4262
+ 4374 4375
= 4376 558
imp 4373 4377
imp 481 4378
+ 4273 4277
= 4380 8
+ 55 4273
+ 51 4277
+ 4382 4383
= 4384 407
imp 4381 4385
imp 481 4386
all 4387
+ 4289 4293
= 4389 8
+ 55 4289
+ 51 4293
+ 4391 4392
= 4393 217
imp 4390 4394
imp 500 4395
all 4396
all 4397
+ 4306 96
= 4399 8
+ 55 4306
+ 4401 514
= 4402 217
imp 4400 4403
imp 500 4404
all 4405
all 4406
all 4407
spec 530 4246 543
spec 4408 4251 4409
spec 4398 54 4410
spec 4388 345 4411
spec 4379 20 4412
mp 481 4413 549
+ 727 4250
= 4415 344
+ 740 4261
= 4417 380
+ 55 740
+ 51 4261
+ 4419 4420
= 4421 604
imp 4418 4422
imp 481 4423
+ 755 4276
= 4425 8
+ 55 755
+ 51 4276
+ 4427 4428
= 4429 407
imp 4426 4430
imp 481 4431
all 4432
+ 773 4292
= 4434 8
+ 55 773
+ 51 4292
+ 4436 4437
= 4438 217
imp 4435 4439
imp 500 4440
all 4441
all 4442
+ 55 2939
+ 4444 514
= 4445 217
imp 3070 4446
imp 500 4447
all 4448
all 4449
all 4450
spec 530 727 543
spec 4451 4250 4452
spec 4443 54 4453
spec 4433 344 4454
spec 4424 96 4455
mp 481 4456 549
+ 51 342
+ 955 4458
= 4459 648
imp 2849 4460
imp 481 4461
= 4459 407
imp 2854 4463
imp 481 4464
all 4465
= 4459 217
imp 2854 4467
imp 500 4468
all 4469
all 4470
spec 3104 342 3105
spec 4471 54 4472
spec 4466 343 4473
spec 4462 111 4474
mp 481 4475 549
mp 2849 4476 2874
mp 4416 4457 4477
mp 4371 4414 4478
mp 4326 4369 4479
mp 4257 4324 4480
= 4233 4254
= 4232 4249
+ 338 4260
= 4181 4484
= 4150 0
+ 4484 0
= 4182 4487
imp 4486 4488
imp 4485 4489
= 4198 8
= 4157 0
= 4199 11
imp 4492 4493
imp 4491 4494
all 4495
+ 206 309
+ 4497 289
= 4498 8
+ 4498 20
= 4500 11
imp 187 4501
imp 4499 4502
all 4503
all 4504
spec 194 4232 245
spec 4505 4233 4506
spec 4496 4249 4507
spec 4490 4254 4508
= 4181 0
+ 340 1996
+ 199 4511
+ 356 4512
+ 51 4513
+ 4514 3144
+ 4513 3143
= 4516 4248
+ 341 2004
+ 357 4518
+ 199 4519
+ 4520 3149
= 4521 4260
+ 51 4520
+ 4523 3152
= 4524 4267
imp 4522 4525
imp 368 4526
+ 369 2015
+ 358 4528
+ 357 4529
+ 4530 3158
= 4531 8
+ 51 4530
+ 4533 3161
= 4534 407
imp 4532 4535
imp 368 4536
all 4537
+ 392 2027
+ 374 4539
+ 358 4540
+ 4541 3168
= 4542 8
+ 51 4541
+ 4544 3171
= 4545 217
imp 4543 4546
imp 412 4547
all 4548
all 4549
+ 413 3178
+ 397 4551
+ 374 4552
+ 4553 96
= 4554 8
+ 51 4553
+ 4556 442
= 4557 217
imp 4555 4558
imp 412 4559
all 4560
all 4561
all 4562
spec 458 4513 470
spec 4563 3143 4564
spec 4550 54 4565
spec 4538 4248 4566
spec 4527 0 4567
mp 368 4568 476
+ 4512 3142
= 4570 4247
+ 4519 3148
= 4572 4259
+ 51 4519
+ 4574 3202
= 4575 4329
imp 4573 4576
imp 736 4577
+ 4529 3157
= 4579 8
+ 51 4529
+ 4581 3209
= 4582 764
imp 4580 4583
imp 736 4584
all 4585
+ 4540 3167
= 4587 8
+ 51 4540
+ 4589 3217
= 4590 217
imp 4588 4591
imp 769 4592
all 4593
all 4594
+ 4552 96
= 4596 8
+ 51 4552
+ 4598 514
= 4599 217
imp 4597 4600
imp 769 4601
all 4602
all 4603
all 4604
spec 809 4512 810
spec 4605 3142 4606
spec 4595 1 4607
spec 4586 4247 4608
spec 4578 8 4609
mp 736 4610 816
+ 4511 360
= 4612 4246
+ 4518 376
= 4614 4258
+ 51 4518
+ 4616 3244
= 4617 4374
imp 4615 4618
imp 368 4619
+ 4528 399
= 4621 8
+ 51 4528
+ 4623 3251
= 4624 407
imp 4622 4625
imp 368 4626
all 4627
+ 4539 420
= 4629 8
+ 51 4539
+ 4631 3259
= 4632 217
imp 4630 4633
imp 412 4634
all 4635
all 4636
+ 4551 96
= 4638 8
+ 51 4551
+ 4640 442
= 4641 217
imp 4639 4642
imp 412 4643
all 4644
all 4645
all 4646
spec 458 4511 470
spec 4647 360 4648
spec 4637 54 4649
spec 4628 4246 4650
spec 4620 20 4651
mp 368 4652 476
+ 55 2004
+ 4654 602
= 4655 4419
imp 3285 4656
imp 481 4657
+ 55 2015
+ 4659 611
= 4660 407
imp 3291 4661
imp 481 4662
all 4663
+ 55 2027
+ 4665 620
= 4666 217
imp 3298 4667
imp 500 4668
all 4669
all 4670
+ 55 3178
+ 4672 514
= 4673 217
imp 3306 4674
imp 500 4675
all 4676
all 4677
all 4678
spec 530 1996 543
spec 4679 359 4680
spec 4671 54 4681
spec 4664 727 4682
spec 4658 96 4683
mp 481 4684 549
mp 3283 4685 3347
mp 4613 4653 4686
mp 4571 4611 4687
mp 4517 4569 4688
= 4231 4514
+ 356 4520
= 4180 4691
+ 4691 0
= 4181 4693
imp 3355 4694
imp 4692 4695
= 4197 8
= 4198 11
imp 1273 4698
imp 4697 4699
all 4700
= 4497 8
+ 4497 20
= 4703 11
imp 187 4704
imp 4702 4705
all 4706
all 4707
spec 194 4231 245
spec 4708 131 4709
spec 4701 4514 4710
spec 4696 3144 4711
= 4180 0
+ 1611 2000
+ 1610 1999
= 4715 4513
+ 1617 2007
= 4717 4520
+ 1621 2010
= 4719 4523
imp 4718 4720
imp 736 4721
+ 1628 2018
= 4723 8
+ 1632 2021
= 4725 764
imp 4724 4726
imp 736 4727
all 4728
+ 1640 2030
= 4730 8
+ 1644 2033
= 4732 217
imp 4731 4733
imp 769 4734
all 4735
all 4736
+ 413 1082
+ 397 4738
+ 374 4739
+ 4740 96
= 4741 8
+ 51 4740
+ 4743 514
= 4744 217
imp 4742 4745
imp 769 4746
all 4747
all 4748
all 4749
spec 809 1610 810
spec 4750 1999 4751
spec 4737 1 4752
spec 4729 4513 4753
spec 4722 0 4754
mp 736 4755 816
+ 1609 1998
= 4757 4512
+ 1616 2006
= 4759 4519
+ 1674 2049
= 4761 4574
imp 4760 4762
imp 736 4763
+ 1627 2017
= 4765 8
+ 1681 2056
= 4767 764
imp 4766 4768
imp 736 4769
all 4770
+ 1639 2029
= 4772 8
+ 1689 2064
= 4774 217
imp 4773 4775
imp 769 4776
all 4777
all 4778
+ 4739 96
= 4780 8
+ 51 4739
+ 4782 514
= 4783 217
imp 4781 4784
imp 769 4785
all 4786
all 4787
all 4788
spec 809 1609 810
spec 4789 1998 4790
spec 4779 1 4791
spec 4771 4512 4792
spec 4764 8 4793
mp 736 4794 816
+ 1608 1997
= 4796 4511
+ 1615 2005
= 4798 4518
+ 1716 2080
= 4800 4616
imp 4799 4801
imp 736 4802
+ 1626 2016
= 4804 8
+ 1723 2087
= 4806 764
imp 4805 4807
imp 736 4808
all 4809
+ 1638 2028
= 4811 8
+ 1731 2095
= 4813 217
imp 4812 4814
imp 769 4815
all 4816
all 4817
+ 4738 96
= 4819 8
+ 51 4738
+ 4821 514
= 4822 217
imp 4820 4823
imp 769 4824
all 4825
all 4826
all 4827
spec 809 1608 810
spec 4828 1997 4829
spec 4818 1 4830
spec 4810 4511 4831
spec 4803 20 4832
mp 736 4833 816
+ 1754 2111
= 4835 4654
imp 3502 4836
imp 481 4837
+ 1759 2118
= 4839 407
imp 3508 4840
imp 481 4841
all 4842
+ 1765 2126
= 4844 217
imp 3515 4845
imp 500 4846
all 4847
all 4848
+ 55 1082
+ 4850 514
= 4851 217
imp 1219 4852
imp 500 4853
all 4854
all 4855
all 4856
spec 530 1026 543
spec 4857 1996 4858
spec 4849 54 4859
spec 4843 1996 4860
spec 4838 96 4861
mp 481 4862 549
mp 3500 4863 3562
mp 4797 4834 4864
mp 4758 4795 4865
mp 4716 4756 4866
= 111 1871
+ 1871 0
= 4180 4869
imp 1800 4870
imp 4868 4871
= 4197 11
imp 2174 4873
imp 1284 4874
all 4875
= 206 8
= 4102 11
imp 187 4878
imp 4877 4879
all 4880
all 4881
spec 194 96 245
spec 4882 111 4883
spec 4876 1611 4884
spec 4872 2000 4885
mp 1790 4886 1934
mp 2170 4887 2253
subst 4713 4714 4514 4867 4888
mp 4690 4712 4889
mp 3352 4890 3862
subst 4510 4515 4249 4689 4891
mp 4483 4509 4892
+ 54 9
+ 54 130
= 4895 0
+ 1607 2899
+ 362 2898
= 4898 4253
+ 378 2905
= 4900 4264
+ 1620 2909
= 4902 4268
imp 4901 4903
imp 736 4904
+ 401 2916
= 4906 8
+ 1631 2920
= 4908 764
imp 4907 4909
imp 736 4910
all 4911
+ 422 2928
= 4913 8
+ 1643 2932
= 4915 217
imp 4914 4916
imp 769 4917
all 4918
all 4919
spec 1663 2898 1664
spec 4920 1 4921
spec 4912 4253 4922
spec 4905 0 4923
mp 736 4924 816
+ 361 361
= 4926 4252
+ 377 377
= 4928 4263
+ 485 2964
= 4930 4330
imp 4929 4931
imp 368 4932
+ 400 400
= 4934 8
+ 494 2972
= 4936 407
imp 4935 4937
imp 368 4938
all 4939
+ 421 421
= 4941 8
+ 504 2981
= 4943 217
imp 4942 4944
imp 412 4945
all 4946
all 4947
spec 2771 361 2772
spec 4948 54 4949
spec 4940 4252 4950
spec 4933 8 4951
mp 368 4952 476
+ 360 360
= 4954 4251
+ 376 376
= 4956 4262
+ 556 556
= 4958 4375
imp 4957 4959
imp 736 4960
+ 399 399
= 4962 8
+ 565 565
= 4964 764
imp 4963 4965
imp 736 4966
all 4967
+ 420 420
= 4969 8
+ 574 574
= 4971 217
imp 4970 4972
imp 769 4973
all 4974
all 4975
spec 1747 360 1748
spec 4976 1 4977
spec 4968 4251 4978
spec 4961 20 4979
mp 736 4980 816
+ 359 359
= 4982 4250
+ 375 375
= 4984 4261
+ 602 602
= 4986 4420
imp 4985 4987
imp 736 4988
+ 398 398
= 4990 8
+ 611 611
= 4992 764
imp 4991 4993
imp 736 4994
all 4995
+ 419 419
= 4997 8
+ 620 620
= 4999 217
imp 4998 5000
imp 769 5001
all 5002
all 5003
spec 2139 359 2140
spec 5004 1 5005
spec 4996 4250 5006
spec 4989 96 5007
mp 736 5008 816
+ 646 646
= 5010 4458
imp 954 5011
imp 736 5012
= 5010 764
imp 960 5014
imp 736 5015
all 5016
= 5010 217
imp 960 5018
imp 769 5019
all 5020
all 5021
spec 1567 54 1568
spec 5022 1 5023
spec 5017 342 5024
spec 5013 111 5025
mp 736 5026 816
mp 954 5027 993
mp 4983 5009 5028
mp 4955 4981 5029
mp 4927 4953 5030
mp 4899 4925 5031
= 4895 1795
imp 242 5033
imp 1793 5034
+ 54 232
= 5036 11
imp 3125 5037
imp 1799 5038
all 5039
spec 1810 9 1811
spec 5040 1607 5041
spec 5035 2899 5042
mp 1791 5043 1869
mp 3116 5044 3932
subst 4896 4897 4254 5032 5045
spec 197 9 245
subst 4486 4894 4254 5046 5047
mp 4482 4893 5048
subst 4245 4255 348 4481 5049
refl 4234
law 5051
subst 4244 4234 348 5050 5052
+ 199 345
+ 338 5054
+ 55 5055
+ 5056 1030
+ 5055 1029
= 5058 347
+ 357 381
+ 339 5060
+ 5061 1040
= 5062 383
+ 55 5061
+ 5064 1045
= 5065 388
imp 5063 5066
imp 481 5067
+ 369 2458
+ 358 5069
+ 340 5070
+ 5071 1054
= 5072 8
+ 55 5071
+ 5074 1059
= 5075 407
imp 5073 5076
imp 481 5077
all 5078
+ 392 2470
+ 374 5080
+ 341 5081
+ 5082 1069
= 5083 8
+ 55 5082
+ 5085 1074
= 5086 217
imp 5084 5087
imp 500 5088
all 5089
all 5090
+ 413 2483
+ 397 5092
+ 369 5093
+ 5094 96
= 5095 8
+ 55 5094
+ 5097 514
= 5098 217
imp 5096 5099
imp 500 5100
all 5101
all 5102
all 5103
spec 530 5055 543
spec 5104 1029 5105
spec 5091 54 5106
spec 5079 347 5107
spec 5068 0 5108
mp 481 5109 549
+ 5054 1028
= 5111 346
+ 5060 1039
= 5113 382
+ 55 5060
+ 5115 1106
= 5116 487
imp 5114 5117
imp 481 5118
+ 5070 1053
= 5120 8
+ 55 5070
+ 5122 1114
= 5123 407
imp 5121 5124
imp 481 5125
all 5126
+ 5081 1068
= 5128 8
+ 55 5081
+ 5130 1123
= 5131 217
imp 5129 5132
imp 500 5133
all 5134
all 5135
+ 5093 96
= 5137 8
+ 55 5093
+ 5139 514
= 5140 217
imp 5138 5141
imp 500 5142
all 5143
all 5144
all 5145
spec 530 5054 543
spec 5146 1028 5147
spec 5136 54 5148
spec 5127 346 5149
spec 5119 8 5150
mp 481 5151 549
+ 345 1027
= 5153 345
+ 381 1038
= 5155 381
+ 51 381
+ 5157 1151
= 5158 558
imp 5156 5159
imp 368 5160
+ 5069 1052
= 5162 8
+ 51 5069
+ 5164 1159
= 5165 407
imp 5163 5166
imp 368 5167
all 5168
+ 5080 1067
= 5170 8
+ 51 5080
+ 5172 1168
= 5173 217
imp 5171 5174
imp 412 5175
all 5176
all 5177
+ 5092 96
= 5179 8
+ 51 5092
+ 5181 442
= 5182 217
imp 5180 5183
imp 412 5184
all 5185
all 5186
all 5187
spec 458 345 470
spec 5188 1027 5189
spec 5178 54 5190
spec 5169 345 5191
spec 5161 20 5192
mp 368 5193 476
+ 604 1196
= 5195 604
imp 2590 5196
imp 481 5197
+ 55 2458
+ 5199 1203
= 5200 407
imp 2597 5201
imp 481 5202
all 5203
+ 55 2470
+ 5205 1211
= 5206 217
imp 2605 5207
imp 500 5208
all 5209
all 5210
+ 55 2483
+ 5212 514
= 5213 217
imp 2614 5214
imp 500 5215
all 5216
all 5217
all 5218
spec 530 344 543
spec 5219 1026 5220
spec 5211 54 5221
spec 5204 344 5222
spec 5198 96 5223
mp 481 5224 549
mp 2588 5225 2661
mp 5154 5194 5226
mp 5112 5152 5227
mp 5059 5110 5228
= 4235 5056
+ 338 5061
= 4170 5231
+ 5231 0
= 4242 5233
imp 1588 5234
imp 5232 5235
= 4195 8
+ 4195 111
= 5238 11
imp 1794 5239
imp 5237 5240
all 5241
= 4218 8
+ 4218 20
= 5244 11
imp 187 5245
imp 5243 5246
all 5247
all 5248
spec 194 4235 245
spec 5249 20 5250
spec 5242 5056 5251
spec 5236 1030 5252
= 4170 0
+ 54 4178
+ 54 4169
= 5256 0
+ 199 352
+ 338 5258
+ 55 5259
+ 1607 5260
+ 362 5259
= 5262 5055
+ 357 371
+ 339 5264
+ 378 5265
= 5266 5061
+ 55 5265
+ 1620 5268
= 5269 5064
imp 5267 5270
imp 368 5271
+ 358 394
+ 340 5273
+ 401 5274
= 5275 8
+ 55 5274
+ 1631 5277
= 5278 407
imp 5276 5279
imp 368 5280
all 5281
+ 374 415
+ 341 5283
+ 422 5284
= 5285 8
+ 55 5284
+ 1643 5287
= 5288 217
imp 5286 5289
imp 412 5290
all 5291
all 5292
spec 2301 5259 2302
spec 5293 54 5294
spec 5282 5055 5295
spec 5272 0 5296
mp 368 5297 476
+ 361 5258
= 5299 5054
+ 377 5264
= 5301 5060
+ 55 5264
+ 485 5303
= 5304 5115
imp 5302 5305
imp 368 5306
+ 400 5273
= 5308 8
+ 55 5273
+ 494 5310
= 5311 407
imp 5309 5312
imp 368 5313
all 5314
+ 421 5283
= 5316 8
+ 55 5283
+ 504 5318
= 5319 217
imp 5317 5320
imp 412 5321
all 5322
all 5323
spec 2771 5258 2772
spec 5324 54 5325
spec 5315 5054 5326
spec 5307 8 5327
mp 368 5328 476
+ 360 352
= 5330 345
+ 376 371
= 5332 381
+ 51 371
+ 556 5334
= 5335 5157
imp 5333 5336
imp 736 5337
+ 399 394
= 5339 8
+ 51 394
+ 565 5341
= 5342 764
imp 5340 5343
imp 736 5344
all 5345
+ 420 415
= 5347 8
+ 51 415
+ 574 5349
= 5350 217
imp 5348 5351
imp 769 5352
all 5353
all 5354
spec 1747 352 1748
spec 5355 1 5356
spec 5346 345 5357
spec 5338 20 5358
mp 736 5359 816
+ 602 601
= 5361 604
imp 2820 5362
imp 368 5363
+ 611 610
= 5365 407
imp 2827 5366
imp 368 5367
all 5368
+ 620 619
= 5370 217
imp 2835 5371
imp 412 5372
all 5373
all 5374
spec 1779 351 1780
spec 5375 54 5376
spec 5369 344 5377
spec 5364 96 5378
mp 368 5379 476
mp 2818 5380 2875
mp 5331 5360 5381
mp 5300 5329 5382
mp 5263 5298 5383
= 4178 5260
= 4169 0
= 5256 1795
imp 5386 5387
imp 1793 5388
= 4194 0
+ 54 4194
= 5391 11
imp 5390 5392
imp 1799 5393
all 5394
spec 1810 4178 1811
spec 5395 1607 5396
spec 5389 5260 5397
mp 1791 5398 1869
+ 51 5259
+ 5400 2264
+ 5259 2263
= 5402 5259
+ 5265 2268
= 5404 5265
+ 51 5265
+ 5406 2271
= 5407 5268
imp 5405 5408
imp 368 5409
+ 5274 2276
= 5411 8
+ 51 5274
+ 5413 2279
= 5414 407
imp 5412 5415
imp 368 5416
all 5417
+ 5284 2285
= 5419 8
+ 51 5284
+ 5421 2288
= 5422 217
imp 5420 5423
imp 412 5424
all 5425
all 5426
+ 397 436
+ 369 5428
+ 5429 96
= 5430 8
+ 51 5429
+ 5432 442
= 5433 217
imp 5431 5434
imp 412 5435
all 5436
all 5437
all 5438
spec 458 5259 470
spec 5439 2263 5440
spec 5427 54 5441
spec 5418 5259 5442
spec 5410 0 5443
mp 368 5444 476
+ 5258 1374
= 5446 5258
+ 5264 1381
= 5448 5264
+ 5303 2312
= 5450 5303
imp 5449 5451
imp 481 5452
+ 5273 1392
= 5454 8
+ 5310 2319
= 5456 407
imp 5455 5457
imp 481 5458
all 5459
+ 5283 1404
= 5461 8
+ 5318 2327
= 5463 217
imp 5462 5464
imp 500 5465
all 5466
all 5467
+ 5428 96
= 5469 8
+ 55 5428
+ 5471 514
= 5472 217
imp 5470 5473
imp 500 5474
all 5475
all 5476
all 5477
spec 530 5258 543
spec 5478 1374 5479
spec 5468 54 5480
spec 5460 5258 5481
spec 5453 8 5482
mp 481 5483 549
+ 352 1027
= 5485 352
+ 371 1038
= 5487 371
+ 5334 1483
= 5489 5334
imp 5488 5490
imp 736 5491
+ 394 1052
= 5493 8
+ 5341 1490
= 5495 764
imp 5494 5496
imp 736 5497
all 5498
+ 415 1067
= 5500 8
+ 5349 1498
= 5502 217
imp 5501 5503
imp 769 5504
all 5505
all 5506
+ 51 436
+ 5508 514
= 5509 217
imp 582 5510
imp 769 5511
all 5512
all 5513
all 5514
spec 809 352 810
spec 5515 1027 5516
spec 5507 1 5517
spec 5499 352 5518
spec 5492 20 5519
mp 736 5520 816
+ 351 1026
= 5522 351
+ 370 1037
= 5524 370
+ 601 1196
= 5526 601
imp 5525 5527
imp 481 5528
+ 393 1051
= 5530 8
+ 610 1203
= 5532 407
imp 5531 5533
imp 481 5534
all 5535
+ 414 1066
= 5537 8
+ 619 1211
= 5539 217
imp 5538 5540
imp 500 5541
all 5542
all 5543
spec 636 1026 637
spec 5544 54 5545
spec 5536 351 5546
spec 5529 96 5547
mp 481 5548 549
= 678 342
+ 645 1234
= 5551 645
imp 5550 5552
imp 481 5553
= 678 8
= 5551 407
imp 5555 5556
imp 481 5557
all 5558
= 5551 217
imp 5555 5560
imp 500 5561
all 5562
all 5563
spec 670 1 671
spec 5564 54 5565
spec 5559 342 5566
spec 5554 111 5567
mp 481 5568 549
mp 5550 5569 681
mp 5523 5549 5570
mp 5486 5521 5571
mp 5447 5484 5572
mp 5403 5445 5573
= 4177 5400
+ 356 5265
= 4168 5576
+ 5576 0
= 4169 5578
imp 88 5579
imp 5577 5580
= 4193 8
= 4194 11
imp 187 5583
imp 5582 5584
all 5585
= 4216 8
+ 4216 20
= 5588 11
imp 187 5589
imp 5587 5590
all 5591
all 5592
spec 194 4177 245
spec 5593 0 5594
spec 5586 5400 5595
spec 5581 2264 5596
= 4168 0
+ 1033 731
+ 1032 730
= 5600 5259
+ 1042 743
= 5602 5265
+ 1046 747
= 5604 5406
imp 5603 5605
imp 736 5606
+ 1056 758
= 5608 8
+ 1060 762
= 5610 764
imp 5609 5611
imp 736 5612
all 5613
+ 1071 776
= 5615 8
+ 1075 780
= 5617 217
imp 5616 5618
imp 769 5619
all 5620
all 5621
+ 369 1416
+ 5623 96
= 5624 8
+ 51 5623
+ 5626 514
= 5627 217
imp 5625 5628
imp 769 5629
all 5630
all 5631
all 5632
spec 809 1032 810
spec 5633 730 5634
spec 5622 1 5635
spec 5614 5259 5636
spec 5607 0 5637
mp 736 5638 816
+ 1031 729
= 5640 5258
+ 1041 742
= 5642 5264
+ 1107 823
= 5644 5303
imp 5643 5645
imp 481 5646
+ 1055 757
= 5648 8
+ 1115 831
= 5650 407
imp 5649 5651
imp 481 5652
all 5653
+ 1070 775
= 5655 8
+ 1124 840
= 5657 217
imp 5656 5658
imp 500 5659
all 5660
all 5661
+ 55 1416
+ 5663 514
= 5664 217
imp 1464 5665
imp 500 5666
all 5667
all 5668
all 5669
spec 530 1031 543
spec 5670 729 5671
spec 5662 54 5672
spec 5654 5258 5673
spec 5647 8 5674
mp 481 5675 549
+ 1152 868
= 5677 5334
imp 866 5678
imp 736 5679
+ 1160 876
= 5681 764
imp 874 5682
imp 736 5683
all 5684
+ 1169 885
= 5686 217
imp 883 5687
imp 769 5688
all 5689
all 5690
spec 1512 728 1513
spec 5691 1 5692
spec 5685 352 5693
spec 5680 20 5694
mp 736 5695 816
mp 864 5696 995
mp 5641 5676 5697
mp 5601 5639 5698
= 4176 1033
+ 356 1042
= 4167 5701
+ 5701 0
= 4168 5703
imp 1003 5704
imp 5702 5705
= 4192 8
= 4193 11
imp 1009 5708
imp 5707 5709
all 5710
= 4215 8
+ 4215 20
= 5713 11
imp 187 5714
imp 5712 5715
all 5716
all 5717
spec 194 4176 245
spec 5718 269 5719
spec 5711 1033 5720
spec 5706 731 5721
= 4167 0
+ 3377 1033
+ 2263 1032
= 5725 1032
+ 2268 1042
= 5727 1042
+ 3383 1046
= 5729 1046
imp 5728 5730
imp 736 5731
+ 2276 1056
= 5733 8
+ 3390 1060
= 5735 764
imp 5734 5736
imp 736 5737
all 5738
+ 2285 1071
= 5740 8
+ 3398 1075
= 5742 217
imp 5741 5743
imp 769 5744
all 5745
all 5746
spec 3416 1032 3417
spec 5747 1 5748
spec 5739 1032 5749
spec 5732 0 5750
mp 736 5751 816
+ 1374 1031
= 5753 1031
+ 1381 1041
= 5755 1041
+ 2312 1107
= 5757 1107
imp 5756 5758
imp 368 5759
+ 1392 1055
= 5761 8
+ 2319 1115
= 5763 407
imp 5762 5764
imp 368 5765
all 5766
+ 1404 1070
= 5768 8
+ 2327 1124
= 5770 217
imp 5769 5771
imp 412 5772
all 5773
all 5774
+ 3448 442
= 5776 217
imp 3447 5777
imp 412 5778
all 5779
all 5780
all 5781
spec 458 1374 470
spec 5782 1031 5783
spec 5775 54 5784
spec 5767 1031 5785
spec 5760 8 5786
mp 368 5787 476
+ 1483 1152
= 5789 1152
imp 1150 5790
imp 736 5791
+ 1490 1160
= 5793 764
imp 1158 5794
imp 736 5795
all 5796
+ 1498 1169
= 5798 217
imp 1167 5799
imp 769 5800
all 5801
all 5802
spec 3492 723 3493
spec 5803 1 5804
spec 5797 723 5805
spec 5792 20 5806
mp 736 5807 816
mp 1148 5808 1265
mp 5754 5788 5809
mp 5726 5752 5810
= 4167 3570
imp 1273 5812
imp 3569 5813
= 4192 11
imp 1279 5815
imp 3574 5816
all 5817
spec 3583 256 3584
spec 5818 3377 5819
spec 5814 1033 5820
mp 3567 5821 3620
mp 1269 5822 1991
subst 5723 5724 1033 5811 5823
mp 5700 5722 5824
mp 999 5825 2257
subst 5598 5599 5400 5699 5826
mp 5575 5597 5827
mp 2391 5828 2431
subst 5386 5401 5260 5574 5829
mp 5385 5399 5830
subst 5257 5261 5056 5384 5831
spec 197 4178 245
subst 5254 5255 5056 5832 5833
mp 5230 5253 5834
mp 1270 5835 1370
subst 4243 5057 348 5229 5836
subst 4243 348 4234 5053 5837
mp 4240 4241 5838
intro 5839
mp 4191 4238 5840
+ 4181 0
= 5842 4168
imp 5843 83
all 5844
imp 5845 83
+ 4198 0
= 5847 4193
imp 5848 83
all 5849
imp 5850 83
+ 4193 8
= 4204 5852
imp 5853 83
all 5854
imp 5855 83
imp 4162 5856
imp 5851 5857
+ 4498 0
= 5859 4216
imp 5860 83
all 5861
imp 5862 83
+ 4500 0
+ 4216 8
= 5864 5865
imp 5866 83
all 5867
imp 5868 83
imp 92 5869
imp 5863 5870
all 5871
+ 309 433
+ 5873 707
+ 5874 0
= 5875 96
imp 5876 83
all 5877
imp 5878 83
+ 5874 20
+ 5880 0
= 5881 119
imp 5882 83
all 5883
imp 5884 83
imp 92 5885
imp 5879 5886
all 5887
all 5888
spec 128 4232 245
spec 5889 4177 5890
spec 5872 4233 5891
spec 5858 0 5892
+ 256 0
= 5894 272
imp 5895 83
all 5896
imp 5897 83
+ 4180 0
= 5899 4167
imp 5900 83
all 5901
imp 5902 83
+ 4197 0
= 5904 4192
imp 5905 83
all 5906
imp 5907 83
= 4060 8
imp 5909 83
all 5910
imp 5911 83
+ 4192 8
= 5847 5913
imp 5914 83
all 5915
imp 5916 83
imp 5912 5917
imp 5908 5918
+ 4497 0
= 5920 4215
imp 5921 83
all 5922
imp 5923 83
+ 4703 0
+ 4215 8
= 5925 5926
imp 5927 83
all 5928
imp 5929 83
imp 92 5930
imp 5924 5931
all 5932
+ 5873 0
= 5934 96
imp 5935 83
all 5936
imp 5937 83
+ 5873 20
+ 5939 0
= 5940 119
imp 5941 83
all 5942
imp 5943 83
imp 92 5944
imp 5938 5945
all 5946
all 5947
spec 128 4231 245
spec 5948 4176 5949
spec 5933 131 5950
spec 5919 269 5951
= 4084 270
imp 5953 83
all 5954
imp 5955 83
= 4097 8
imp 5957 83
all 5958
imp 5959 83
= 5904 1943
imp 5961 83
all 5962
imp 5963 83
imp 5960 5964
imp 4088 5965
= 4097 1
imp 5967 83
all 5968
imp 5969 83
= 4103 1943
imp 5971 83
all 5972
imp 5973 83
imp 92 5974
imp 5970 5975
all 5976
+ 309 0
= 5978 96
imp 5979 83
all 5980
imp 5981 83
+ 309 20
+ 5983 0
= 5984 119
imp 5985 83
all 5986
imp 5987 83
imp 92 5988
imp 5982 5989
all 5990
all 5991
spec 128 96 245
spec 5992 1 5993
spec 5977 111 5994
spec 5966 256 5995
= 96 1
= 4084 8
imp 5998 83
all 5999
imp 6000 83
imp 1794 6001
spec 94 96 245
spec 6002 1 6003
mp 5997 6004 245
mp 4072 5996 6005
= 111 256
imp 1800 5960
spec 94 111 245
spec 6008 256 6009
= 0 270
refl 256
law 6012
subst 6011 256 111 245 6013
mp 6007 6010 6014
mp 5956 6006 6015
mp 5903 5952 6016
= 131 269
imp 3355 5912
spec 94 131 245
spec 6019 269 6020
mp 6018 6021 245
mp 5898 6017 6022
mp 5846 5893 6023
mp 4155 6024 245
mp 4187 5841 6025
mp 4175 4179 6026
intro 6027
mp 4156 4166 6028
mp 231 4149 6029
intro 6030
intro 6031
intro 6032
intro 6033
gen 6034
gen 6035
gen 6036
gen 6037
gen 6038
intro 6039
* 309 8
+ 6041 207
* 206 8
+ 6043 111
+ 6042 6044
= 6045 0
* 208 0
+ 6047 210
+ 309 206
* 6049 8
+ 207 111
+ 6050 6051
= 6052 0
+ 70 210
* 96 8
+ 6055 6051
+ 6055 0
= 6056 6057
refl 6054
law 6059
subst 6058 210 8 245 6060
+ 64 6051
= 6052 6062
refl 6048
law 6064
subst 6063 208 20 245 6065
subst 6053 6054 217 6061 6066
* 0 207
* 0 206
+ 6069 4231
+ 6068 6070
= 0 6052
+ 6068 6069
+ 6073 4231
* 8 206
* 8 309
+ 6075 6076
+ 6077 0
+ 6076 0
+ 6075 6079
= 6078 6080
* 20 309
+ 6082 8
+ 6083 0
+ 6082 11
= 6084 6085
all 6086
spec 26 6068 245
spec 6087 6069 6088
spec 6081 4231 6089
+ 6073 210
+ 6077 6051
= 6092 6078
+ 0 207
= 4084 6094
spec 18 111 245
spec 6095 96 6096
refl 6091
law 6098
subst 6093 210 4231 6097 6099
+ 0 6051
= 6052 6101
= 6050 0
* 4197 0
* 4497 8
= 6105 0
+ 214 212
+ 6043 6041
= 6108 0
+ 6068 212
+ 6075 6041
+ 6075 0
= 6111 6112
* 309 0
* 0 309
= 6114 6115
spec 66 206 245
spec 6116 0 6117
refl 6110
law 6119
subst 6113 212 6069 6118 6120
+ 0 6041
= 6108 6122
= 212 6069
spec 66 207 245
spec 6124 0 6125
refl 6107
law 6127
subst 6123 214 6068 6126 6128
subst 6109 6110 6073 6121 6129
* 4497 0
+ 212 6114
= 6131 6132
+ 309 8
* 6134 0
+ 6114 59
= 6135 6136
all 6137
spec 80 207 245
spec 6138 206 6139
spec 6133 0 6140
subst 6106 6107 6073 6130 6141
= 6050 64
+ 0 309
= 5978 6144
spec 18 206 245
spec 6145 207 6146
refl 6047
law 6148
subst 6143 208 4197 6147 6149
subst 6103 6104 6073 6142 6150
subst 6102 6047 6073 6151 6065
subst 6053 6091 6074 6100 6152
subst 6053 6074 6071 6090 6153
subst 6072 6048 6071 6154 6065
+ 6069 111
+ 6068 96
+ 6156 6157
+ 6076 207
+ 6075 111
+ 6159 6160
= 6161 0
+ 6068 4231
+ 6069 6163
+ 6076 6112
= 6165 6080
* 20 433
+ 6167 11
+ 6167 0
+ 8 6169
= 6168 6170
all 6171
spec 37 6069 245
spec 6172 6068 6173
spec 6166 4231 6174
+ 111 6157
+ 6069 6176
+ 207 6160
+ 6076 6178
= 6179 6079
= 6178 0
+ 6068 210
+ 6075 6051
= 6183 6112
refl 6182
law 6185
subst 6184 210 4231 6097 6186
+ 207 6112
+ 6075 4084
= 6188 6189
+ 206 11
+ 8 4097
= 6191 6192
all 6193
spec 37 111 245
spec 6194 6068 6195
spec 6190 96 6196
subst 6181 6182 6163 6187 6197
refl 6177
law 6199
subst 6180 6176 6163 6198 6200
+ 6159 0
+ 6076 4084
= 6202 6203
+ 6167 8
+ 6205 0
= 6206 6168
all 6207
spec 26 6069 245
spec 6208 111 6209
spec 6204 6157 6210
subst 6162 6177 6164 6201 6211
subst 6162 6164 6071 6175 6212
+ 6156 215
+ 6159 6044
= 6215 6202
+ 0 111
= 6044 6217
refl 215
law 6219
subst 6218 214 6068 6126 6220
refl 6214
law 6222
subst 6216 215 6157 6221 6223
+ 0 6044
= 6045 6225
= 6042 6094
refl 213
law 6228
subst 6227 212 6069 6118 6229
refl 216
law 6231
subst 6226 213 6156 6230 6232
subst 6046 6214 6158 6224 6233
subst 6046 6158 6071 6213 6234
subst 6046 6071 6048 6155 6235
subst 6046 6048 217 6067 6236
intro 6237
intro 6238
gen 6239
gen 6240
gen 6241
gen 6242
gen 6243
gen 6244
gen 6245
mp 227 6040 6246
intro 6247
+ 357 8
= 0 6249
= 6249 0
spec 6 0 245
= 6249 16
refl 200
law 6254
subst 6253 199 1 1908 6255
subst 6251 5 0 6252 6256
subst 6250 200 0 6257 6255
subst 187 0 200 6258 245
intro 6259
gen 6260
gen 6261
gen 6262
mp 205 6248 6263
intro 6264
spec 18 0 245
spec 17 54 6266
+ 8 54
= 0 6268
= 6268 0
s 2
s 1949
= 6272 147
refl 6271
law 6274
subst 6273 2 0 2403 6275
addS 0 1
law 6277
subst 6270 6271 147 6276 6278
refl 2870
law 6280
subst 6269 2870 147 6279 6281
subst 697 2870 196 6267 6282
gen 6283
mp 198 6265 6284
intro 6285
= 210 0
+ 8 20
+ 20 96
= 6289 28
refl 6288
law 6291
subst 6290 20 0 245 6292
+ 0 96
= 210 6294
refl 188
law 6296
subst 6295 96 8 245 6297
subst 6287 6288 11 6293 6298
intro 6299
intro 6300
gen 6301
gen 6302
gen 6303
gen 6304
mp 195 6286 6305
intro 6306
imp 158 83
spec 180 0 245
spec 179 8 6309
mp 6308 6310 245
mp 166 245 6311
intro 6312
dne 6313
intro 6314
gen 6315
gen 6316
mp 185 6307 6317
intro 6318
= 0 8
imp 6320 83
spec 169 0 245
spec 168 8 6322
imp 105 83
= 11 96
imp 6325 83
all 6326
imp 6327 83
imp 6324 6328
spec 160 8 245
spec 6329 0 6330
mp 154 6331 245
mp 158 6323 6332
imp 187 105
spec 94 8 245
spec 6334 0 6335
refl 0
law 6337
subst 6320 0 8 245 6338
mp 88 6336 6339
mp 92 245 6340
intro 6341
mp 6321 6333 6342
intro 6343
gen 6344
gen 6345
mp 181 6319 6346
intro 6347
= 131 20
imp 6349 83
all 6350
imp 6351 83
spec 143 8 245
= 233 20
imp 6354 83
all 6355
imp 6356 83
imp 92 237
imp 6357 6358
+ 269 0
= 6360 20
imp 6361 83
all 6362
imp 6363 83
= 6360 8
imp 6365 83
all 6366
imp 6367 83
imp 92 6368
imp 6364 6369
all 6370
spec 109 9 245
spec 6371 0 6372
spec 6359 8 6373
imp 187 83
imp 6375 237
imp 105 6376
spec 169 8 245
spec 6377 0 6378
mp 92 6379 245
mp 162 6380 245
mp 166 6374 6381
mp 158 6382 245
mp 6352 6353 6383
intro 6384
dne 6385
intro 6386
intro 6387
gen 6388
gen 6389
mp 174 6348 6390
intro 6391
spec 152 0 245
mp 146 6393 245
= 6360 96
imp 6395 83
all 6396
imp 6397 83
spec 6396 0 245
+ 269 8
= 6400 0
= 0 96
= 0 117
refl 119
law 6404
subst 6403 119 20 245 6405
refl 20
law 6407
subst 6402 20 119 6406 6408
= 6400 112
= 0 20
refl 8
law 6412
subst 6411 8 147 245 6413
+ 54 6294
+ 96 147
+ 111 9
= 0 6417
= 6417 0
+ 96 196
+ 111 2261
= 6421 0
+ 54 97
+ 111 8
+ 54 6424
= 6425 196
= 112 6217
spec 18 96 245
spec 6427 0 6428
refl 6423
law 6430
subst 6426 97 6294 6429 6431
+ 111 196
+ 54 112
= 6433 6434
+ 207 11
+ 8 4084
= 6436 6437
all 6438
spec 37 96 245
spec 6439 54 6440
spec 6435 0 6441
subst 6422 6423 6415 6432 6442
= 6417 112
refl 6416
law 6445
subst 6444 147 196 6283 6446
subst 6419 6420 6415 6443 6447
subst 6418 6416 6415 6448 6446
+ 970 0
+ 1605 8
= 6451 0
+ 1605 0
= 6453 6434
+ 2261 0
+ 54 11
= 6455 6456
all 6457
spec 26 54 245
spec 6458 96 6459
spec 6454 0 6460
subst 6452 6423 6415 6432 6461
= 6400 16
+ 96 54
spec 6427 54 6428
+ 111 54
= 0 6466
= 6466 0
s 1887
s 2204
= 6470 147
refl 6469
law 6472
subst 6471 1887 96 1889 6473
addS 96 1
law 6475
subst 6468 6469 232 6474 6476
refl 6464
law 6478
subst 6467 6464 232 6477 6479
subst 1604 6464 970 6465 6480
refl 233
law 6482
subst 6463 232 970 6481 6483
subst 6401 6450 6415 6462 6484
subst 6401 6415 6416 6449 6485
subst 6410 147 8 6414 6486
subst 6401 119 20 6409 6487
mp 6354 6399 6488
intro 6489
mp 6398 245 6490
intro 6491
gen 6492
mp 150 6394 6493
intro 6494
dne 6495
mp 6357 245 6496
intro 6497
= 96 97
subst 6320 0 1 245 6338
= 0 1887
refl 1307
law 6502
subst 6501 1307 20 1309 6503
subst 6499 1 0 6500 6504
subst 1588 28 8 245 6505
mp 40 245 6506
intro 6507
dne 6508
mp 6357 245 6509
intro 6510
mp 146 6498 6511
intro 6512
dne 6513
mp 6357 245 6514
intro 6515
gen 6516
mp 91 245 6517
intro 6518
dne 6519
intro 6520
intro 6521
gen 6522
gen 6523
mp 170 6392 6524
intro 6525
imp 182 231
all 6527
imp 160 6528
all 6529
imp 86 83
= 11 1
imp 6532 83
all 6533
imp 6534 83
imp 6531 6535
all 6536
ind 160
spec 86 0 245
mp 86 245 6539
intro 6540
dne 6541
intro 6542
gen 6543
mp 6537 6538 6544
= 28 232
imp 6546 83
all 6547
imp 6548 83
= 11 269
imp 6550 83
all 6551
imp 6552 83
spec 137 0 245
spec 136 20 6554
imp 4120 83
= 11 111
imp 6557 83
all 6558
imp 6559 83
imp 6556 6560
spec 6561 0 245
= 6360 9
imp 6563 83
all 6564
imp 6565 83
imp 4120 6566
spec 137 20 245
spec 6567 0 6568
mp 105 6569 245
subst 6368 147 8 6414 6570
mp 6357 245 6571
intro 6572
mp 6324 6562 6573
mp 6328 6555 6574
subst 6553 147 8 6414 6575
mp 6549 245 6576
intro 6577
gen 6578
mp 150 6394 6579
intro 6580
dne 6581
mp 231 245 6582
intro 6583
spec 86 9 245
subst 241 1 0 6500 6585
mp 231 245 6586
intro 6587
mp 146 6584 6588
intro 6589
dne 6590
intro 6591
gen 6592
intro 6593
gen 6594
mp 6530 6545 6595
mp 161 6526 6596
intro 6597
= 147 1
imp 6599 83
= 9 147
imp 6601 83
all 6602
imp 6603 83
imp 6600 6604
imp 152 6605
all 6606
imp 3609 83
= 1 147
imp 6609 83
all 6610
imp 6611 83
imp 6608 6612
ind 152
mp 3609 245 3615
intro 6615
dne 6616
intro 6617
mp 6613 6614 6618
= 147 147
spec 6602 0 245
refl 147
law 6622
mp 6620 6621 6623
intro 6624
intro 6625
intro 6626
gen 6627
mp 6607 6619 6628
mp 153 6598 6629
intro 6630
nz 0
law 6632
+ 8 147
= 6634 1949
+ 0 9
= 6636 2
= 9 1
imp 6637 6638
+ 0 130
= 6640 16
= 130 8
imp 6641 6642
all 6643
spec 49 147 245
spec 6644 1 6645
spec 6639 8 6646
+ 20 9
= 6648 0
+ 130 8
= 6650 0
= 0 1307
refl 1949
law 6653
subst 6652 1949 8 1951 6654
subst 6651 8 1949 6655 245
+ 54 16
= 0 6650
+ 1805 8
= 6659 0
+ 54 21
= 6661 196
= 28 45
spec 18 8 245
spec 6663 0 6664
refl 6456
law 6666
subst 6662 11 16 6665 6667
+ 1805 0
+ 54 28
= 6669 6670
spec 6458 8 6459
spec 6671 0 6672
subst 6660 6456 6657 6668 6673
= 6650 16
spec 6663 54 6664
+ 20 54
= 0 6677
= 6677 0
s 1307
= 6680 147
refl 6272
law 6682
subst 6681 1949 8 1951 6683
addS 8 1
law 6685
subst 6679 6272 9 6684 6686
refl 6268
law 6688
subst 6678 6268 9 6687 6689
subst 242 6268 2261 6676 6690
refl 10
law 6692
subst 6675 9 2261 6691 6693
subst 6651 6455 6657 6674 6694
subst 6658 10 6657 6695 6693
+ 8 196
+ 20 2261
= 6698 0
+ 20 196
= 6700 6670
+ 96 11
+ 8 97
= 6702 6703
all 6704
spec 37 8 245
spec 6705 54 6706
spec 6701 0 6707
subst 6699 6456 6657 6668 6708
= 6648 28
refl 6634
law 6711
subst 6710 147 196 6283 6712
subst 6649 6697 6657 6709 6713
subst 6649 6657 10 6696 6714
subst 6649 10 1949 6656 6715
mp 6635 6647 6716
mp 6599 6633 6717
mp 83 245 6718
intro 6719
gen 6720
mp 141 245 6721
intro 6722
dne 6723
intro 6724
gen 6725
mp 144 6631 6726
intro 6727
= 233 130
imp 6729 83
all 6730
imp 6731 83
spec 6730 0 245
= 256 147
= 0 119
refl 28
law 6736
subst 6735 28 8 245 6737
subst 6411 8 28 6738 6413
+ 54 45
s 28
s 119
= 0 6742
= 6742 0
+ 45 54
+ 8 96
+ 6746 54
= 6747 0
+ 0 1805
= 6697 6456
spec 37 0 245
spec 36 54 6751
spec 6750 20 6752
+ 0 6677
+ 8 6464
= 6755 11
= 97 6294
spec 18 20 245
spec 6757 54 6758
refl 6754
law 6760
subst 6756 6677 1805 6759 6761
+ 6746 0
= 6763 6703
spec 26 0 245
spec 25 20 6765
spec 6764 54 6766
subst 6748 6754 6749 6762 6767
subst 6748 6749 6740 6753 6768
s 45
= 0 6747
+ 45 1
s 6772
+ 6746 1
s 6774
= 6775 147
add0 45
law 6777
refl 6773
law 6779
subst 6776 6772 45 6778 6780
addS 45 1
law 6782
subst 6748 6773 6770 6781 6783
refl 6745
law 6785
subst 6771 6745 6770 6784 6786
= 6742 147
spec 6757 0 6758
refl 6741
law 6790
subst 6788 28 45 6789 6791
subst 6744 6770 6745 6787 6792
subst 6744 6745 6740 6769 6793
subst 6743 6741 6740 6794 6791
+ 970 8
= 6796 0
+ 54 119
= 6798 196
refl 6670
law 6800
subst 6799 28 45 6789 6801
= 6450 6423
spec 6458 20 6459
spec 6803 0 6804
subst 6797 6670 6740 6802 6805
= 256 16
= 0 6464
= 6464 0
= 6469 147
refl 6680
law 6811
subst 6810 1307 20 1309 6812
addS 20 1
law 6814
subst 6809 6680 130 6813 6815
refl 6677
law 6817
subst 6808 6677 130 6816 6818
subst 3125 6677 1805 6759 6819
subst 6807 130 1805 6820 4139
subst 3355 6669 6740 6806 6821
subst 3355 6740 6741 6795 6822
subst 6734 28 8 6739 6823
mp 132 6733 6824
intro 6825
mp 6732 245 6826
intro 6827
gen 6828
mp 91 245 6829
intro 6830
dne 6831
intro 6832
gen 6833
gen 6834
mp 138 6728 6835
intro 6836
+ 207 96
+ 6838 0
= 6839 117
imp 6840 83
all 6841
imp 6842 83
+ 206 111
+ 6844 0
= 6845 6838
imp 6846 83
all 6847
imp 6848 83
+ 6838 11
= 6850 117
spec 6847 11 245
+ 6844 21
= 6853 6294
+ 207 8
= 0 207
= 0 4102
refl 6855
law 6858
subst 6857 6855 111 245 6859
refl 111
law 6861
subst 6856 111 6855 6860 6862
= 6853 4103
= 0 6424
refl 97
law 6866
subst 6865 97 20 245 6867
subst 6402 20 97 6868 6408
= 6853 0
+ 96 207
+ 8 6871
+ 0 6872
+ 6855 97
+ 4102 6424
= 0 6875
= 6875 0
+ 8 207
+ 6878 6294
+ 20 206
+ 8 111
+ 6880 6881
= 6882 0
+ 0 6871
+ 8 6884
spec 6705 0 6706
spec 35 6871 6886
+ 207 6294
+ 8 6888
+ 206 6881
+ 20 6890
= 6891 28
= 6890 0
+ 0 6838
+ 8 6844
= 6895 11
+ 0 206
= 4097 6897
spec 18 207 245
spec 6898 96 6899
refl 6894
law 6901
subst 6896 6838 6871 6900 6902
+ 309 11
+ 8 5978
= 6904 6905
all 6906
spec 37 207 245
spec 6907 0 6908
spec 6193 96 6909
subst 6893 6894 6884 6903 6910
refl 6889
law 6912
subst 6892 6888 6884 6911 6913
+ 6880 0
+ 20 4097
= 6915 6916
+ 119 0
= 6918 6702
all 6919
spec 26 8 245
spec 6920 207 6921
spec 6917 6294 6922
subst 6883 6889 6885 6914 6923
subst 6883 6885 6873 6887 6924
+ 6878 97
+ 6880 6424
= 6927 6915
refl 6926
law 6929
subst 6928 97 6294 6429 6930
+ 0 6424
= 6875 6932
spec 6898 8 6899
refl 6874
law 6935
subst 6933 6855 6878 6934 6936
subst 6877 6926 6879 6931 6937
subst 6877 6879 6873 6925 6938
subst 6876 6874 6873 6939 6936
+ 6871 16
+ 111 206
+ 6942 6288
= 6943 0
+ 0 6878
+ 96 6945
+ 8 6880
+ 111 6947
= 6948 0
+ 96 6878
+ 0 6950
+ 111 6880
+ 8 6952
= 6953 11
+ 111 28
+ 20 112
= 6955 6956
spec 6439 8 6440
spec 6957 207 6958
refl 6951
law 6960
subst 6954 6950 6872 6959 6961
+ 111 11
+ 8 112
= 6963 6964
spec 6439 0 6440
spec 6965 6878 6966
subst 6949 6951 6873 6962 6967
+ 207 16
+ 96 6969
+ 206 6288
+ 111 6971
= 6972 112
= 6971 0
+ 0 6855
+ 8 4102
= 6976 11
refl 6975
law 6978
subst 6977 6855 6878 6934 6979
spec 6193 8 6909
subst 6974 6975 6945 6980 6981
refl 6970
law 6983
subst 6973 6969 6945 6982 6984
+ 6942 0
+ 111 4097
= 6986 6987
+ 6855 0
= 6989 6436
all 6990
spec 26 96 245
spec 6991 207 6992
spec 6988 16 6993
subst 6944 6970 6946 6985 6994
subst 6944 6946 6873 6968 6995
+ 6871 11
+ 6942 21
= 6998 6986
refl 6997
law 7000
subst 6999 11 16 6665 7001
+ 0 21
= 6853 7003
refl 6850
law 7005
subst 7004 6838 6871 6900 7006
subst 6870 6997 6941 7002 7007
subst 6870 6941 6873 6996 7008
subst 6870 6873 6874 6940 7009
subst 6864 97 20 6869 7010
subst 6854 6855 111 6863 7011
mp 6851 6852 7012
intro 7013
mp 6849 245 7014
intro 7015
gen 7016
mp 100 245 7017
intro 7018
dne 7019
mp 6843 245 7020
intro 7021
gen 7022
mp 115 245 7023
intro 7024
dne 7025
intro 7026
intro 7027
gen 7028
gen 7029
gen 7030
gen 7031
mp 129 6837 7032
intro 7033
= 112 20
imp 7035 83
all 7036
imp 7037 83
= 4084 96
imp 7039 83
all 7040
imp 7041 83
= 6963 20
spec 7040 11 245
+ 207 21
= 7045 0
= 7045 16
= 0 111
= 0 1285
refl 6424
law 7050
subst 7049 6424 96 245 7051
refl 96
law 7053
subst 7048 96 6424 7052 7054
+ 0 6881
+ 6424 0
+ 1285 8
= 0 7058
= 7058 0
+ 6881 0
+ 20 207
+ 7062 8
= 7063 0
+ 8 6217
spec 35 111 6886
+ 20 6855
= 7067 28
spec 6095 0 6096
refl 6964
law 7070
subst 7068 112 6217 7069 7071
+ 7062 0
+ 20 4084
= 7073 7074
spec 6920 111 6921
spec 7075 0 7076
subst 7064 6964 7065 7072 7077
subst 7064 7065 7056 7066 7078
= 7058 16
spec 6095 8 6096
refl 7057
law 7082
subst 7080 6424 6881 7081 7083
subst 7060 7061 7056 7079 7084
subst 7059 7057 7056 7085 7083
+ 111 16
+ 207 6288
= 7088 0
+ 8 1285
= 7090 11
refl 6932
law 7092
subst 7091 6424 6881 7081 7093
spec 6194 0 6195
spec 6438 8 7095
subst 7089 6932 7056 7094 7096
= 7045 4084
refl 6963
law 7099
subst 7098 11 16 6665 7100
subst 7046 7087 7056 7097 7101
subst 7046 7056 7057 7086 7102
subst 7047 6424 96 7055 7103
subst 7046 97 20 6869 7104
mp 7043 7044 7105
intro 7106
mp 7042 245 7107
intro 7108
gen 7109
mp 100 245 7110
intro 7111
dne 7112
mp 7038 245 7113
intro 7114
gen 7115
mp 100 245 7116
intro 7117
dne 7118
intro 7119
intro 7120
gen 7121
gen 7122
gen 7123
mp 110 7034 7124
intro 7125
= 1949 0
spec 90 1 245
= 1307 0
subst 7129 8 0 245 1951
mp 7127 7128 7130
intro 7131
intro 7132
gen 7133
gen 7134
mp 95 7126 7135
intro 7136
spec 84 0 245
mp 6 7138 6252
intro 7139
gen 7140
mp 87 7137 7141
intro 7142
* 188 8
= 7144 0
* 0 21
* 8 188
= 7147 0
* 0 20
+ 7149 64
* 8 96
* 8 20
+ 7151 7152
= 7153 0
+ 70 64
+ 6055 7152
= 7156 6057
spec 66 0 245
spec 65 8 7158
refl 7155
law 7160
subst 7157 64 59 7159 7161
+ 0 7152
= 7153 7163
spec 65 20 7158
refl 7150
law 7166
subst 7164 7149 70 7165 7167
subst 7154 7155 77 7162 7168
* 8 97
+ 7151 59
= 7170 7171
spec 74 0 245
spec 73 20 7173
spec 7172 8 7174
subst 7148 7150 77 7169 7175
* 188 0
* 0 188
= 7177 7178
spec 66 21 245
spec 7179 0 7180
subst 7145 7146 77 7176 7181
gen 7182
gen 7183
gen 7184
mp 81 7143 7185
intro 7186
* 20 6634
* 20 147
+ 69 7189
= 7188 7190
imp 72 7191
all 7192
* 8 2
* 8 1
+ 59 7195
= 7194 7196
ind 72
* 20 1949
= 7199 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 7203 7204
* 20 1
= 0 7206
mul0 8
law 7208
refl 7195
law 7210
subst 7207 7195 1 7209 7211
refl 7202
law 7213
subst 7205 1 7195 7212 7214
= 0 7203
add0 59
law 7217
subst 7216 7202 59 7218 7214
subst 7201 7202 7196 7215 7219
= 7199 70
refl 7194
law 7222
subst 7221 2 0 2403 7223
subst 7200 59 7196 7220 7224
mp 7197 7198 7225
* 96 6648
= 7227 0
* 20 12
s 21
* 96 7230
= 7231 0
+ 68 20
* 96 21
+ 7234 96
= 7235 0
+ 71 20
* 96 20
+ 7238 6055
+ 7239 96
= 7240 0
+ 70 20
+ 69 7242
+ 6055 96
+ 7238 7244
+ 7238 0
= 7245 7246
* 96 9
= 0 7248
mulS 20 0
law 7250
refl 7189
law 7252
subst 7249 7189 7242 7251 7253
refl 7243
law 7255
subst 7247 7242 7189 7254 7256
+ 7239 0
+ 7238 6057
= 7258 7259
* 111 96
+ 7261 8
+ 7262 0
+ 7261 11
= 7263 7264
all 7265
spec 26 69 245
spec 7266 70 7267
spec 7260 20 7268
subst 7241 7243 7190 7257 7269
= 7235 6294
refl 7233
law 7272
subst 7271 68 71 245 7273
subst 7236 7237 7190 7270 7274
mulS 20 11
law 7276
subst 7232 7233 7190 7275 7277
* 96 0
= 7227 7279
addS 8 0
law 7281
refl 7188
law 7283
subst 7280 6634 12 7282 7284
subst 7228 7229 7190 7278 7285
intro 7286
gen 7287
mp 7193 7226 7288
gen 7289
gen 7290
mp 75 7187 7291
intro 7292
* 8 147
* 147 8
= 7294 7295
imp 65 7296
all 7297
* 0 1
= 7299 51
ind 65
= 7195 0
= 0 356
refl 51
law 7304
subst 7303 51 1 1364 7305
mul0 0
law 7307
subst 7302 1 51 7306 7308
mp 7300 7301 7309
* 20 9
= 7311 0
+ 59 8
+ 69 20
= 7314 0
+ 64 8
* 9 20
= 0 7317
spec 62 0 245
spec 61 8 7319
refl 7295
law 7321
subst 7318 7295 7316 7320 7322
= 7314 45
refl 7313
law 7325
subst 7324 59 64 245 7326
subst 7315 7316 7295 7323 7327
mulS 8 0
law 7329
subst 7312 7313 7295 7328 7330
intro 7331
gen 7332
mp 7298 7310 7333
gen 7334
mp 67 7293 7335
intro 7336
* 9 147
+ 7294 147
= 7338 7339
imp 61 7340
all 7341
* 147 1
+ 7299 1
= 7343 7344
ind 61
* 9 1
= 7347 0
+ 7195 1
= 0 7349
add0 7299
law 7351
refl 7344
law 7353
subst 7350 7344 7299 7352 7354
= 0 7195
refl 7299
law 7357
subst 7356 7299 1 7308 7358
subst 3589 7299 7344 7355 7359
mul0 147
law 7361
subst 7348 1 7344 7360 7362
mp 7345 7346 7363
* 130 9
= 7365 0
+ 58 9
* 130 8
+ 7368 130
= 7369 0
+ 60 9
+ 69 8
+ 7372 130
= 7373 0
+ 60 8
s 7375
+ 7372 20
s 7377
= 7378 0
+ 7313 0
s 7380
+ 7314 8
s 7382
= 7383 0
+ 7313 147
+ 7314 9
= 7386 6636
= 0 7311
refl 7294
law 7389
subst 7388 7294 7313 7330 7390
refl 7385
law 7392
subst 7387 7313 7294 7391 7393
= 0 7386
addS 7313 0
law 7396
subst 7395 7385 7381 7397 7393
subst 7384 7385 7339 7394 7398
= 7378 147
+ 7372 0
+ 7204 8
= 7401 7402
+ 7238 8
+ 7404 0
+ 7246 8
= 7405 7406
all 7407
spec 32 59 245
spec 7408 0 7409
spec 7403 8 7410
refl 7376
law 7412
subst 7400 7375 7380 7411 7413
subst 7379 7381 7339 7399 7414
addS 60 8
law 7416
subst 7374 7376 7339 7415 7417
= 7369 6640
refl 7367
law 7420
subst 7419 58 60 245 7421
subst 7370 7371 7339 7418 7422
mulS 9 0
law 7424
subst 7366 7367 7339 7423 7425
intro 7426
gen 7427
mp 7342 7364 7428
gen 7429
mp 63 7337 7430
intro 7431
* 54 147
= 7433 147
imp 56 7434
all 7435
* 54 1
= 7437 1
ind 56
mul0 54
law 7440
mp 7438 7439 7441
* 54 9
= 7443 0
+ 338 54
= 7445 0
s 2146
+ 338 1
s 7448
= 7449 0
s 55
s 338
= 7452 147
refl 7451
law 7454
subst 7453 55 0 245 7455
= 7449 147
add0 55
law 7458
refl 7447
law 7460
subst 7457 2146 55 7459 7461
subst 7450 7451 147 7456 7462
addS 55 1
law 7464
subst 7446 7447 147 7463 7465
mulS 54 0
law 7467
subst 7444 955 147 7466 7468
intro 7469
gen 7470
mp 7436 7442 7471
mp 57 7432 7472
intro 7473
* 1 147
= 7475 1
imp 52 7476
all 7477
* 1 1
= 7479 1
ind 52
mul0 1
law 7482
mp 7480 7481 7483
* 1 9
= 7485 0
+ 356 1
= 7487 0
add0 51
law 7489
subst 7488 51 1 245 7490
mulS 1 0
law 7492
subst 7486 1234 1 7491 7493
intro 7494
gen 7495
mp 7478 7484 7496
mp 53 7474 7497
intro 7498
= 97 28
= 96 20
imp 7500 7501
= 112 11
imp 7503 1278
all 7504
spec 43 20 245
spec 7505 8 7506
spec 7502 0 7507
= 119 0
= 6746 0
spec 17 8 6266
subst 7510 16 11 7511 245
subst 7509 45 11 7512 6789
mp 39 7508 7513
intro 7514
gen 7515
gen 7516
gen 7517
mp 50 7499 7518
intro 7519
+ 20 147
= 7521 6634
imp 7522 40
imp 41 7523
all 7524
= 1949 2
imp 7526 88
ind 41
subst 7129 2 0 2403 245
subst 187 1949 0 7529 6655
intro 7530
mp 7527 7528 7531
= 6741 12
inj 28 11
law 7534
+ 96 9
= 7536 0
subst 7537 6634 12 7282 245
= 0 7536
addS 20 0
law 7540
refl 7521
law 7542
subst 7539 7521 6741 7541 7543
subst 6744 7521 12 7538 7544
mp 7533 7535 7545
mp 39 245 7546
intro 7547
intro 7548
gen 7549
mp 7525 7532 7550
gen 7551
gen 7552
mp 44 7520 7553
intro 7554
+ 96 21
= 7556 0
+ 188 8
= 7558 0
+ 6288 0
+ 6289 0
+ 20 97
= 7561 7562
spec 6920 20 6921
spec 7563 0 7564
= 7558 16
spec 6757 8 6758
refl 22
law 7568
subst 7566 21 6288 7567 7569
subst 7559 7560 34 7565 7570
= 0 7558
+ 188 0
+ 96 28
= 7573 7574
= 7057 6963
all 7576
spec 26 20 245
spec 7577 8 7578
spec 7575 0 7579
subst 7572 22 23 7580 7569
subst 7557 22 34 7571 7581
gen 7582
gen 7583
gen 7584
mp 38 7555 7585
intro 7586
+ 20 16
+ 119 20
= 0 7589
spec 7577 0 7578
spec 6919 8 7591
refl 29
law 7593
subst 7590 29 7588 7592 7594
= 7556 97
refl 23
law 7597
subst 7596 11 16 6665 7598
subst 7557 7588 29 7595 7599
subst 7559 23 29 7600 7580
gen 7601
gen 7602
gen 7603
mp 33 7587 7604
intro 7605
+ 21 147
+ 20 6634
= 7607 7608
imp 24 7609
all 7610
+ 11 1
+ 8 2
= 7612 7613
ind 24
+ 21 1
= 7616 0
= 21 28
= 0 1949
refl 2
law 7620
subst 7619 2 0 2403 7621
refl 11
law 7623
subst 7618 0 2 7622 7624
add0 11
law 7626
subst 7617 11 7613 7625 7627
mp 7614 7615 7628
+ 188 9
= 7630 0
s 22
s 7558
= 7633 0
s 23
s 7556
= 7636 0
+ 20 12
+ 96 7230
= 7639 97
= 0 6648
subst 7641 6634 12 7282 6712
refl 7638
law 7643
subst 7640 12 6634 7642 7644
= 0 7639
addS 20 11
law 7647
subst 7646 7638 7635 7648 7644
subst 7637 7638 7608 7645 7649
= 7633 147
refl 7632
law 7652
subst 7651 22 23 245 7653
subst 7634 7635 7608 7650 7654
addS 21 0
law 7656
subst 7631 7632 7608 7655 7657
intro 7658
gen 7659
mp 7611 7629 7660
gen 7661
gen 7662
mp 27 7606 7663
intro 7664
+ 147 8
= 6634 7666
imp 17 7667
all 7668
= 2 5
ind 17
= 0 1943
refl 5
law 7673
subst 7672 5 0 6252 7674
subst 7127 0 5 7675 2403
mp 7670 7671 7676
= 7230 0
s 16
+ 9 20
= 0 7680
spec 14 0 245
spec 13 8 7682
refl 7666
law 7684
subst 7681 7666 7679 7683 7685
= 7230 147
refl 12
law 7688
subst 7687 11 16 245 7689
subst 7678 7679 7666 7686 7690
subst 6649 12 7666 7691 7282
intro 7692
gen 7693
mp 7669 7677 7694
gen 7695
mp 19 7665 7696
intro 7697
+ 9 147
s 6634
= 7699 7700
imp 13 7701
all 7702
+ 147 1
= 7704 6271
ind 13
+ 9 1
= 7707 0
subst 6601 0 2 7622 6623
add0 147
law 7710
subst 7708 147 6271 7709 7711
mp 7705 7706 7712
+ 130 9
= 7714 0
s 10
s 6650
= 7717 0
s 12
s 7230
= 7720 147
refl 7719
law 7722
subst 7721 12 6634 7642 7723
= 7717 147
refl 7716
law 7726
subst 7725 10 12 245 7727
subst 7718 7719 7700 7724 7728
addS 9 0
law 7730
subst 7715 7716 7700 7729 7731
intro 7732
gen 7733
mp 7703 7713 7734
gen 7735
mp 15 7698 7736
intro 7737
+ 1 147
= 7739 147
imp 6 7740
all 7741
ind 6
mp 736 7743 1315
+ 1 9
= 7745 0
s 5
s 1943
= 7748 147
refl 7747
law 7750
subst 7749 5 0 245 7751
addS 1 0
law 7753
subst 7746 7747 147 7752 7754
intro 7755
gen 7756
mp 7742 7744 7757
mp 7 7738 7758
intro 7759
gen 2403
mp 4 7760 7761"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 8 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n1 = 0) → ((n2 = 0) → ((((Nat.succ n1) + n3) = n0) → ((((Nat.succ n2) + n4) = (Nat.succ n0)) → ((Nat.succ n3) = n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n1 = 0) → ((n2 = 0) → ((((Nat.succ n1) + n3) = n0) → ((((Nat.succ n2) + n4) = (Nat.succ n0)) → ((Nat.succ n3) = n4)))))))))) :=
  exportedNegative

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
