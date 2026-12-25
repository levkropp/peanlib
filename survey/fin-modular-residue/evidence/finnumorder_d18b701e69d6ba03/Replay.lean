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
  peanis_table% "v n0
z
= 0 1
bot
imp 2 3
s 1
+ 5 0
v n1
= 6 7
imp 8 3
all 9
imp 10 3
imp 4 11
all 12"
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
= 11 1
imp 228 83
all 229
imp 230 83
imp 231 83
hyp
spec 180 0 233
spec 179 1 234
spec 173 0 233
spec 172 1 236
= 196 8
imp 238 83
all 239
imp 240 83
imp 241 83
imp 242 231
spec 184 1 233
spec 243 0 244
+ 1 8
s 246
+ 247 0
= 248 246
imp 249 83
all 250
imp 251 83
spec 143 5 233
+ 8 54
+ 254 0
= 255 246
imp 256 83
all 257
imp 258 83
= 248 254
imp 260 83
all 261
imp 262 83
+ 1 20
s 264
+ 265 0
+ 20 54
= 266 267
imp 268 83
all 269
imp 270 83
+ 267 0
= 272 8
imp 273 83
all 274
imp 275 83
= 266 8
imp 277 83
all 278
imp 279 83
imp 276 280
imp 271 281
+ 1 96
s 283
+ 284 0
= 285 20
imp 286 83
all 287
imp 288 83
= 285 8
imp 290 83
all 291
imp 292 83
imp 92 293
imp 289 294
all 295
+ 0 54
s 5
spec 109 298 233
spec 296 297 299
spec 282 5 300
+ 298 1
= 302 297
spec 261 1 233
+ 247 1
= 305 0
+ 55 54
= 0 254
= 254 0
+ 55 1
+ 51 54
+ 310 311
+ 1 54
= 313 54
+ 54 1
= 315 54
= 312 307
imp 314 317
imp 316 318
= 313 8
+ 55 8
= 312 321
imp 320 322
imp 316 323
all 324
= 315 20
= 312 217
imp 320 327
imp 326 328
all 329
all 330
= 283 8
+ 51 96
+ 310 333
= 334 217
imp 332 335
imp 326 336
all 337
all 338
all 339
+ 55 111
+ 341 333
= 342 217
imp 211 343
imp 326 344
all 345
all 346
all 347
all 348
+ 54 207
= 350 20
+ 341 215
= 352 217
imp 211 353
imp 351 354
all 355
all 356
all 357
all 358
all 359
spec 226 54 233
spec 360 1 361
spec 349 1 362
spec 340 54 363
spec 331 54 364
spec 325 54 365
spec 319 0 366
spec 3 54 233
mp 316 367 368
spec 6 54 233
mp 314 369 370
= 54 311
= 0 310
* 54 8
+ 374 1
= 8 375
= 54 0
+ 375 0
= 254 378
imp 377 379
imp 376 380
= 267 11
imp 377 382
imp 40 383
all 384
spec 194 0 233
spec 193 54 386
spec 385 310 387
spec 381 311 388
= 0 375
= 375 0
add0 0
law 392
= 375 2
spec 56 0 233
refl 310
law 396
subst 394 55 0 395 397
subst 391 2 0 393 398
subst 390 310 0 399 397
mp 373 389 400
= 315 0
+ 51 1
+ 311 403
+ 1 1
= 405 1
= 404 311
imp 316 407
imp 406 408
= 315 8
+ 51 8
= 404 411
imp 410 412
imp 406 413
all 414
= 405 20
= 404 217
imp 410 417
imp 416 418
all 419
all 420
+ 54 96
= 422 8
+ 311 333
= 424 217
imp 423 425
imp 416 426
all 427
all 428
all 429
+ 51 111
+ 431 333
= 432 217
imp 211 433
imp 416 434
all 435
all 436
all 437
all 438
+ 1 207
= 440 20
+ 431 215
= 442 217
imp 211 443
imp 441 444
all 445
all 446
all 447
all 448
all 449
spec 226 1 233
spec 450 1 451
spec 439 54 452
spec 430 1 453
spec 421 1 454
spec 415 54 455
spec 409 0 456
spec 3 1 233
mp 406 457 458
mp 316 459 368
= 1 403
* 1 8
+ 462 54
= 54 463
= 1 0
+ 463 0
= 315 466
imp 465 467
imp 464 468
= 54 8
= 315 11
imp 465 471
imp 470 472
all 473
+ 54 20
= 475 11
imp 187 476
imp 470 477
all 478
all 479
spec 194 54 233
spec 480 1 481
spec 474 311 482
spec 469 403 483
= 54 54
+ 462 0
= 54 486
imp 377 487
spec 204 0 233
spec 203 54 489
spec 488 54 490
refl 54
law 492
mp 485 491 493
mp 372 484 494
= 1 1
= 1 486
imp 465 497
spec 203 1 489
spec 498 1 499
refl 1
law 501
mp 496 500 502
mp 461 495 503
subst 402 404 311 460 504
spec 197 1 233
subst 377 315 311 505 506
mp 372 401 507
subst 309 312 307 371 508
refl 297
law 510
subst 308 297 307 509 511
+ 307 403
= 513 307
imp 316 514
imp 316 515
= 513 321
imp 410 517
imp 316 518
all 519
= 513 217
imp 410 521
imp 326 522
all 523
all 524
+ 307 333
= 526 217
imp 423 527
imp 326 528
all 529
all 530
all 531
spec 349 54 362
spec 532 1 533
spec 525 54 534
spec 520 54 535
spec 516 0 536
mp 316 537 368
mp 316 538 368
= 298 307
+ 374 54
= 247 541
+ 541 0
= 305 543
imp 465 544
imp 542 545
= 265 8
+ 265 1
= 548 11
imp 465 549
imp 547 550
all 551
= 284 8
+ 284 20
= 554 11
imp 187 555
imp 553 556
all 557
all 558
spec 194 298 233
spec 559 1 560
spec 552 307 561
spec 546 403 562
= 247 0
+ 54 5
+ 54 246
= 566 0
+ 311 310
= 568 307
imp 316 569
imp 314 570
= 568 321
imp 410 572
imp 314 573
all 574
= 313 20
= 568 217
imp 410 577
imp 576 578
all 579
all 580
+ 55 96
+ 311 582
= 583 217
imp 423 584
imp 576 585
all 586
all 587
all 588
+ 431 582
= 590 217
imp 211 591
imp 576 592
all 593
all 594
all 595
all 596
spec 450 54 451
spec 597 54 598
spec 589 1 599
spec 581 54 600
spec 575 54 601
spec 571 0 602
mp 314 603 370
mp 316 604 368
= 5 310
= 246 0
= 566 466
imp 607 608
imp 464 609
= 264 0
+ 54 264
= 612 11
imp 611 613
imp 470 614
all 615
spec 480 5 481
spec 616 311 617
spec 610 310 618
mp 372 619 494
+ 403 310
= 621 310
imp 406 622
imp 314 623
= 405 8
= 621 321
imp 625 626
imp 314 627
all 628
= 621 217
imp 625 630
imp 576 631
all 632
all 633
+ 403 582
= 635 217
imp 332 636
imp 576 637
all 638
all 639
all 640
spec 597 1 598
spec 641 1 642
spec 634 54 643
spec 629 1 644
spec 624 0 645
mp 314 646 370
mp 406 647 458
+ 462 1
= 1 649
+ 649 0
= 246 651
imp 88 652
imp 650 653
= 1 8
= 264 11
imp 187 656
imp 655 657
all 658
all 659
spec 194 1 233
spec 660 0 661
spec 659 403 662
spec 654 310 663
mp 461 664 503
mp 373 665 400
subst 607 621 310 648 666
mp 606 620 667
subst 567 568 307 605 668
spec 197 5 233
subst 564 565 307 669 670
mp 540 563 671
mp 461 672 503
subst 306 513 307 539 673
subst 306 307 297 512 674
mp 303 304 675
intro 676
mp 263 301 677
= 28 1
imp 679 83
all 680
imp 681 83
= 272 246
imp 683 83
all 684
imp 685 83
imp 241 686
imp 682 687
= 97 1
imp 689 83
all 690
imp 691 83
+ 188 0
= 693 246
imp 694 83
all 695
imp 696 83
imp 92 697
imp 692 698
all 699
spec 128 0 233
spec 127 1 701
spec 700 54 702
spec 688 0 703
mp 231 704 233
mp 241 705 233
mp 259 678 706
mp 252 253 707
intro 708
mp 242 245 709
mp 231 237 710
= 10 1
imp 712 83
all 713
imp 714 83
imp 715 83
spec 184 0 233
spec 183 1 717
= 196 1
imp 719 83
all 720
imp 721 83
spec 143 1 233
= 196 9
imp 724 83
all 725
imp 726 83
= 196 130
imp 728 83
all 729
imp 730 83
imp 166 241
imp 731 732
= 196 20
imp 734 83
all 735
imp 736 83
imp 92 241
imp 737 738
all 739
spec 109 54 233
spec 740 147 741
spec 733 1 742
= 196 147
spec 725 0 233
+ 54 8
= 746 0
= 0 9
= 9 0
= 746 466
imp 88 750
imp 464 751
spec 480 0 481
spec 479 311 753
spec 752 310 754
mp 372 755 494
mp 373 756 400
subst 747 568 307 605 757
spec 197 0 233
subst 749 196 307 758 759
refl 147
law 761
subst 748 147 307 760 762
mp 372 755 507
mp 373 764 400
subst 747 568 307 605 765
subst 747 307 147 763 766
mp 744 745 767
intro 768
mp 727 743 769
mp 715 770 233
mp 722 723 771
intro 772
mp 716 718 773
mp 86 711 774
mp 145 233 775
intro 776
mp 232 235 777
intro 778
gen 779
intro 780
v n7
* 782 8
+ 783 207
* 206 8
+ 785 111
+ 784 786
= 787 0
* 208 0
+ 789 210
+ 782 206
* 791 8
+ 207 111
+ 792 793
= 794 0
+ 70 210
* 96 8
+ 797 793
+ 797 0
= 798 799
refl 796
law 801
subst 800 210 8 233 802
+ 64 793
= 794 804
refl 790
law 806
subst 805 208 20 233 807
subst 795 796 217 803 808
* 0 207
* 0 206
+ 96 111
+ 811 812
+ 810 813
= 0 794
+ 810 811
+ 816 812
* 8 206
* 8 782
+ 818 819
+ 820 0
+ 819 0
+ 818 822
= 821 823
* 20 782
+ 825 8
+ 826 0
+ 825 11
= 827 828
all 829
spec 26 810 233
spec 830 811 831
spec 824 812 832
+ 816 210
+ 820 793
= 835 821
+ 207 0
+ 0 207
= 837 838
spec 18 111 233
spec 839 96 840
refl 834
law 842
subst 836 210 812 841 843
+ 0 793
= 794 845
= 792 0
+ 207 206
* 848 0
+ 206 782
* 850 8
= 851 0
+ 214 212
+ 785 783
= 854 0
+ 810 212
+ 818 783
+ 818 0
= 857 858
* 782 0
* 0 782
= 860 861
spec 66 206 233
spec 862 0 863
refl 856
law 865
subst 859 212 811 864 866
+ 0 783
= 854 868
= 212 811
spec 66 207 233
spec 870 0 871
refl 853
law 873
subst 869 214 810 872 874
subst 855 856 816 867 875
* 850 0
+ 212 860
= 877 878
+ 782 8
* 880 0
+ 860 59
= 881 882
all 883
spec 80 207 233
spec 884 206 885
spec 879 0 886
subst 852 853 816 876 887
= 792 64
+ 782 0
+ 0 782
= 890 891
spec 18 206 233
spec 892 207 893
refl 789
law 895
subst 889 208 848 894 896
subst 847 849 816 888 897
subst 846 789 816 898 807
subst 795 834 817 844 899
subst 795 817 814 833 900
subst 815 790 814 901 807
+ 811 111
+ 810 96
+ 903 904
+ 819 207
+ 818 111
+ 906 907
= 908 0
+ 810 812
+ 811 910
+ 819 858
= 912 823
v n8
* 20 914
+ 915 11
+ 915 0
+ 8 917
= 916 918
all 919
spec 37 811 233
spec 920 810 921
spec 913 812 922
+ 111 904
+ 811 924
+ 207 907
+ 819 926
= 927 822
= 926 0
+ 810 210
+ 818 793
= 931 858
refl 930
law 933
subst 932 210 812 841 934
+ 207 858
+ 818 837
= 936 937
+ 206 11
+ 206 0
+ 8 940
= 939 941
all 942
spec 37 111 233
spec 943 810 944
spec 938 96 945
subst 929 930 910 935 946
refl 925
law 948
subst 928 924 910 947 949
+ 906 0
+ 819 837
= 951 952
+ 915 8
+ 954 0
= 955 916
all 956
spec 26 811 233
spec 957 111 958
spec 953 904 959
subst 909 925 911 950 960
subst 909 911 814 923 961
+ 903 215
+ 906 786
= 964 951
+ 0 111
= 786 966
refl 215
law 968
subst 967 214 810 872 969
refl 963
law 971
subst 965 215 904 970 972
+ 0 786
= 787 974
= 784 838
refl 213
law 977
subst 976 212 811 864 978
refl 216
law 980
subst 975 213 903 979 981
subst 788 963 905 973 982
subst 788 905 814 962 983
subst 788 814 790 902 984
subst 788 790 217 809 985
intro 986
intro 987
gen 988
gen 989
gen 990
gen 991
gen 992
gen 993
gen 994
mp 227 781 995
intro 996
* 1 96
+ 998 8
= 0 999
= 999 0
spec 6 0 233
= 999 16
spec 52 20 233
refl 200
law 1005
subst 1003 199 1 1004 1006
subst 1001 5 0 1002 1007
subst 1000 200 0 1008 1006
subst 187 0 200 1009 233
intro 1010
gen 1011
gen 1012
gen 1013
mp 205 997 1014
intro 1015
spec 18 0 233
spec 17 54 1017
s 2
+ 8 1
s 1020
= 1021 147
refl 1019
law 1023
subst 1022 2 0 393 1024
addS 0 1
law 1026
subst 309 1019 147 1025 1027
subst 308 297 147 1028 511
subst 749 297 196 1018 1029
gen 1030
mp 198 1016 1031
intro 1032
= 210 0
+ 8 20
+ 20 96
= 1036 28
refl 1035
law 1038
subst 1037 20 0 233 1039
+ 0 96
= 210 1041
refl 188
law 1043
subst 1042 96 8 233 1044
subst 1034 1035 11 1040 1045
intro 1046
intro 1047
gen 1048
gen 1049
gen 1050
gen 1051
mp 195 1033 1052
intro 1053
imp 158 83
spec 179 8 234
mp 1055 1056 233
mp 166 233 1057
intro 1058
dne 1059
intro 1060
gen 1061
gen 1062
mp 185 1054 1063
intro 1064
= 0 8
imp 1066 83
spec 169 0 233
spec 168 8 1068
imp 105 83
= 11 96
imp 1071 83
all 1072
imp 1073 83
imp 1070 1074
spec 160 8 233
spec 1075 0 1076
mp 154 1077 233
mp 158 1069 1078
imp 187 105
spec 94 8 233
spec 1080 0 1081
refl 0
law 1083
subst 1066 0 8 233 1084
mp 88 1082 1085
mp 92 233 1086
intro 1087
mp 1067 1079 1088
intro 1089
gen 1090
gen 1091
mp 181 1065 1092
intro 1093
= 131 20
imp 1095 83
all 1096
imp 1097 83
spec 143 8 233
s 96
+ 1100 0
= 1101 20
imp 1102 83
all 1103
imp 1104 83
= 1101 8
imp 1106 83
all 1107
imp 1108 83
imp 92 1109
imp 1105 1110
s 111
+ 1112 0
= 1113 20
imp 1114 83
all 1115
imp 1116 83
= 1113 8
imp 1118 83
all 1119
imp 1120 83
imp 92 1121
imp 1117 1122
all 1123
spec 109 9 233
spec 1124 0 1125
spec 1111 8 1126
imp 187 83
imp 1128 1109
imp 105 1129
spec 169 8 233
spec 1130 0 1131
mp 92 1132 233
mp 162 1133 233
mp 166 1127 1134
mp 158 1135 233
mp 1098 1099 1136
intro 1137
dne 1138
intro 1139
intro 1140
gen 1141
gen 1142
mp 174 1094 1143
intro 1144
spec 152 0 233
mp 146 1146 233
= 1113 96
imp 1148 83
all 1149
imp 1150 83
spec 1149 0 233
+ 1112 8
= 1153 0
= 0 96
= 0 117
refl 119
law 1157
subst 1156 119 20 233 1158
refl 20
law 1160
subst 1155 20 119 1159 1161
= 1153 112
= 0 20
refl 8
law 1165
subst 1164 8 147 233 1166
+ 54 1041
+ 96 147
+ 111 9
= 0 1170
= 1170 0
+ 96 196
+ 111 746
= 1174 0
+ 54 97
+ 111 8
+ 54 1177
= 1178 196
= 112 966
spec 18 96 233
spec 1180 0 1181
refl 1176
law 1183
subst 1179 97 1041 1182 1184
+ 111 196
+ 54 112
= 1186 1187
+ 207 11
+ 8 837
= 1189 1190
all 1191
spec 37 96 233
spec 1192 54 1193
spec 1188 0 1194
subst 1175 1176 1168 1185 1195
= 1170 112
refl 1169
law 1198
subst 1197 147 196 1030 1199
subst 1172 1173 1168 1196 1200
subst 1171 1169 1168 1201 1199
+ 422 0
+ 54 111
+ 1204 8
= 1205 0
+ 1204 0
= 1207 1187
+ 746 0
+ 54 11
= 1209 1210
all 1211
spec 26 54 233
spec 1212 96 1213
spec 1208 0 1214
subst 1206 1176 1168 1185 1215
= 1153 16
= 1112 0
+ 96 54
spec 1180 54 1181
+ 111 54
= 0 1221
= 1221 0
+ 96 1
s 1224
+ 111 1
s 1226
= 1227 147
add0 96
law 1229
refl 1225
law 1231
subst 1228 1224 96 1230 1232
addS 96 1
law 1234
subst 1223 1225 1100 1233 1235
refl 1219
law 1237
subst 1222 1219 1100 1236 1238
subst 1218 1219 422 1220 1239
refl 1101
law 1241
subst 1217 1100 422 1240 1242
subst 1154 1203 1168 1216 1243
subst 1154 1168 1169 1202 1244
subst 1163 147 8 1167 1245
subst 1154 119 20 1162 1246
mp 1102 1152 1247
intro 1248
mp 1151 233 1249
intro 1250
gen 1251
mp 150 1147 1252
intro 1253
dne 1254
mp 1105 233 1255
intro 1256
= 96 0
= 96 97
subst 1066 0 1 233 1084
= 0 1224
+ 20 1
add0 20
law 1263
refl 1262
law 1265
subst 1261 1262 20 1264 1266
subst 1259 1 0 1260 1267
subst 1258 28 8 233 1268
mp 40 233 1269
intro 1270
dne 1271
mp 1105 233 1272
intro 1273
mp 146 1257 1274
intro 1275
dne 1276
mp 1105 233 1277
intro 1278
gen 1279
mp 91 233 1280
intro 1281
dne 1282
intro 1283
intro 1284
gen 1285
gen 1286
mp 170 1145 1287
intro 1288
= 11 130
imp 1290 83
all 1291
imp 1292 83
imp 182 1293
all 1294
imp 160 1295
all 1296
imp 86 83
imp 1298 231
all 1299
ind 160
spec 86 0 233
mp 86 233 1302
intro 1303
dne 1304
intro 1305
gen 1306
mp 1300 1301 1307
= 28 1100
imp 1309 83
all 1310
imp 1311 83
= 11 1112
imp 1313 83
all 1314
imp 1315 83
spec 137 0 233
spec 136 20 1317
= 112 8
imp 1319 83
all 1320
imp 1321 83
imp 1322 83
= 11 111
imp 1324 83
all 1325
imp 1326 83
imp 1323 1327
spec 1328 0 233
= 1113 9
imp 1330 83
all 1331
imp 1332 83
imp 1322 1333
spec 137 20 233
spec 1334 0 1335
mp 105 1336 233
subst 1121 147 8 1167 1337
mp 1105 233 1338
intro 1339
mp 1070 1329 1340
mp 1074 1318 1341
subst 1316 147 8 1167 1342
mp 1312 233 1343
intro 1344
gen 1345
mp 150 1147 1346
intro 1347
dne 1348
mp 1293 233 1349
intro 1350
= 11 1100
imp 1352 83
all 1353
imp 1354 83
spec 86 9 233
subst 1355 1 0 1260 1356
mp 1293 233 1357
intro 1358
mp 146 1351 1359
intro 1360
dne 1361
intro 1362
gen 1363
intro 1364
gen 1365
mp 1297 1308 1366
mp 161 1289 1367
intro 1368
= 147 1
imp 1370 83
= 9 147
imp 1372 83
all 1373
imp 1374 83
imp 1371 1375
imp 152 1376
all 1377
imp 496 83
= 1 147
imp 1380 83
all 1381
imp 1382 83
imp 1379 1383
ind 152
mp 496 233 502
intro 1386
dne 1387
intro 1388
mp 1384 1385 1389
= 147 147
spec 1373 0 233
mp 1391 1392 762
intro 1393
intro 1394
intro 1395
gen 1396
mp 1378 1390 1397
mp 153 1369 1398
intro 1399
nz 0
law 1401
+ 8 147
= 1403 1020
+ 0 9
= 1405 2
= 9 1
imp 1406 1407
+ 0 130
= 1409 16
= 130 8
imp 1410 1411
all 1412
spec 49 147 233
spec 1413 1 1414
spec 1408 8 1415
+ 20 9
= 1417 0
+ 130 8
= 1419 0
= 0 1262
add0 8
law 1422
refl 1020
law 1424
subst 1421 1020 8 1423 1425
subst 1420 8 1020 1426 233
+ 54 16
= 0 1419
+ 475 8
= 1430 0
+ 54 21
= 1432 196
= 28 45
spec 18 8 233
spec 1434 0 1435
refl 1210
law 1437
subst 1433 11 16 1436 1438
+ 475 0
+ 54 28
= 1440 1441
spec 1212 8 1213
spec 1442 0 1443
subst 1431 1210 1428 1439 1444
= 1419 16
= 130 0
spec 1434 54 1435
= 0 267
= 267 0
s 1262
= 1451 147
refl 1021
law 1453
subst 1452 1020 8 1423 1454
addS 8 1
law 1456
subst 1450 1021 9 1455 1457
refl 254
law 1459
subst 1449 254 9 1458 1460
subst 1447 254 746 1448 1461
refl 10
law 1463
subst 1446 9 746 1462 1464
subst 1420 1209 1428 1445 1465
subst 1429 10 1428 1466 1464
+ 8 196
+ 20 746
= 1469 0
+ 20 196
= 1471 1441
+ 96 11
+ 8 97
= 1473 1474
all 1475
spec 37 8 233
spec 1476 54 1477
spec 1472 0 1478
subst 1470 1210 1428 1439 1479
= 1417 28
refl 1403
law 1482
subst 1481 147 196 1030 1483
subst 1418 1468 1428 1480 1484
subst 1418 1428 10 1467 1485
subst 1418 10 1020 1427 1486
mp 1404 1416 1487
mp 1370 1402 1488
mp 83 233 1489
intro 1490
gen 1491
mp 141 233 1492
intro 1493
dne 1494
intro 1495
gen 1496
mp 144 1400 1497
intro 1498
= 1101 130
imp 1500 83
all 1501
imp 1502 83
spec 1501 0 233
+ 1100 8
= 1505 147
= 0 119
refl 28
law 1508
subst 1507 28 8 233 1509
subst 1164 8 28 1510 1166
= 1505 0
+ 54 45
s 28
s 119
= 0 1515
= 1515 0
+ 45 54
+ 8 96
+ 1519 54
= 1520 0
+ 0 475
= 1468 1210
spec 37 0 233
spec 36 54 1524
spec 1523 20 1525
+ 0 267
+ 8 1219
= 1528 11
= 97 1041
spec 18 20 233
spec 1530 54 1531
refl 1527
law 1533
subst 1529 267 475 1532 1534
+ 1519 0
= 1536 1474
spec 26 0 233
spec 25 20 1538
spec 1537 54 1539
subst 1521 1527 1522 1535 1540
subst 1521 1522 1513 1526 1541
s 45
= 0 1520
+ 45 1
s 1545
+ 1519 1
s 1547
= 1548 147
add0 45
law 1550
refl 1546
law 1552
subst 1549 1545 45 1551 1553
addS 45 1
law 1555
subst 1521 1546 1543 1554 1556
refl 1518
law 1558
subst 1544 1518 1543 1557 1559
= 1515 147
spec 1530 0 1531
refl 1514
law 1563
subst 1561 28 45 1562 1564
subst 1517 1543 1518 1560 1565
subst 1517 1518 1513 1542 1566
subst 1516 1514 1513 1567 1564
+ 422 8
= 1569 0
+ 54 119
= 1571 196
refl 1441
law 1573
subst 1572 28 45 1562 1574
= 1203 1176
spec 1212 20 1213
spec 1576 0 1577
subst 1570 1441 1513 1575 1578
= 1505 16
= 1100 0
= 0 1219
= 1219 0
= 1225 147
refl 1451
law 1585
subst 1584 1262 20 1264 1586
addS 20 1
law 1588
subst 1583 1451 130 1587 1589
refl 267
law 1591
subst 1582 267 130 1590 1592
subst 1581 267 475 1532 1593
refl 131
law 1595
subst 1580 130 475 1594 1596
subst 1512 1440 1513 1579 1597
subst 1512 1513 1514 1568 1598
subst 1506 28 8 1511 1599
mp 132 1504 1600
intro 1601
mp 1503 233 1602
intro 1603
gen 1604
mp 91 233 1605
intro 1606
dne 1607
intro 1608
gen 1609
gen 1610
mp 138 1499 1611
intro 1612
+ 207 96
+ 1614 0
= 1615 117
imp 1616 83
all 1617
imp 1618 83
+ 206 111
+ 1620 0
= 1621 1614
imp 1622 83
all 1623
imp 1624 83
+ 1614 11
= 1626 117
spec 1623 11 233
+ 1620 21
= 1629 1041
+ 207 8
= 0 207
+ 206 20
= 0 1633
refl 1631
law 1635
subst 1634 1631 111 233 1636
refl 111
law 1638
subst 1632 111 1631 1637 1639
+ 1633 0
= 1629 1641
= 0 1177
refl 97
law 1644
subst 1643 97 20 233 1645
subst 1155 20 97 1646 1161
= 1629 0
+ 96 207
+ 8 1649
+ 0 1650
+ 1631 97
+ 1633 1177
= 0 1653
= 1653 0
+ 8 207
+ 1656 1041
+ 20 206
+ 8 111
+ 1658 1659
= 1660 0
+ 0 1649
+ 8 1662
spec 1476 0 1477
spec 35 1649 1664
+ 207 1041
+ 8 1666
+ 206 1659
+ 20 1668
= 1669 28
= 1668 0
+ 0 1614
+ 8 1620
= 1673 11
+ 0 206
= 940 1675
spec 18 207 233
spec 1676 96 1677
refl 1672
law 1679
subst 1674 1614 1649 1678 1680
+ 782 11
+ 8 890
= 1682 1683
all 1684
spec 37 207 233
spec 1685 0 1686
spec 942 96 1687
subst 1671 1672 1662 1681 1688
refl 1667
law 1690
subst 1670 1666 1662 1689 1691
+ 1658 0
+ 20 940
= 1693 1694
+ 119 0
= 1696 1473
all 1697
spec 26 8 233
spec 1698 207 1699
spec 1695 1041 1700
subst 1661 1667 1663 1692 1701
subst 1661 1663 1651 1665 1702
+ 1656 97
+ 1658 1177
= 1705 1693
refl 1704
law 1707
subst 1706 97 1041 1182 1708
+ 0 1177
= 1653 1710
spec 1676 8 1677
refl 1652
law 1713
subst 1711 1631 1656 1712 1714
subst 1655 1704 1657 1709 1715
subst 1655 1657 1651 1703 1716
subst 1654 1652 1651 1717 1714
+ 1649 16
+ 111 206
+ 1720 1035
= 1721 0
+ 0 1656
+ 96 1723
+ 8 1658
+ 111 1725
= 1726 0
+ 96 1656
+ 0 1728
+ 111 1658
+ 8 1730
= 1731 11
+ 111 28
+ 20 112
= 1733 1734
spec 1192 8 1193
spec 1735 207 1736
refl 1729
law 1738
subst 1732 1728 1650 1737 1739
+ 111 11
+ 8 112
= 1741 1742
spec 1192 0 1193
spec 1743 1656 1744
subst 1727 1729 1651 1740 1745
+ 207 16
+ 96 1747
+ 206 1035
+ 111 1749
= 1750 112
= 1749 0
+ 0 1631
+ 8 1633
= 1754 11
refl 1753
law 1756
subst 1755 1631 1656 1712 1757
spec 942 8 1687
subst 1752 1753 1723 1758 1759
refl 1748
law 1761
subst 1751 1747 1723 1760 1762
+ 1720 0
+ 111 940
= 1764 1765
+ 1631 0
= 1767 1189
all 1768
spec 26 96 233
spec 1769 207 1770
spec 1766 16 1771
subst 1722 1748 1724 1763 1772
subst 1722 1724 1651 1746 1773
+ 1649 11
+ 1720 21
= 1776 1764
refl 1775
law 1778
subst 1777 11 16 1436 1779
+ 0 21
= 1629 1781
refl 1626
law 1783
subst 1782 1614 1649 1678 1784
subst 1648 1775 1719 1780 1785
subst 1648 1719 1651 1774 1786
subst 1648 1651 1652 1718 1787
subst 1642 97 20 1647 1788
subst 1630 1631 111 1640 1789
mp 1627 1628 1790
intro 1791
mp 1625 233 1792
intro 1793
gen 1794
mp 100 233 1795
intro 1796
dne 1797
mp 1619 233 1798
intro 1799
gen 1800
mp 115 233 1801
intro 1802
dne 1803
intro 1804
intro 1805
gen 1806
gen 1807
gen 1808
gen 1809
mp 129 1613 1810
intro 1811
= 112 20
imp 1813 83
all 1814
imp 1815 83
= 837 96
imp 1817 83
all 1818
imp 1819 83
= 1741 20
spec 1818 11 233
+ 207 21
= 1823 0
= 1823 16
= 0 111
+ 207 20
= 0 1827
refl 1177
law 1829
subst 1828 1177 96 233 1830
refl 96
law 1832
subst 1826 96 1177 1831 1833
+ 0 1659
+ 1177 0
+ 1827 8
= 0 1837
= 1837 0
+ 1659 0
+ 20 207
+ 1841 8
= 1842 0
+ 8 966
spec 35 111 1664
+ 20 1631
= 1846 28
spec 839 0 840
refl 1742
law 1849
subst 1847 112 966 1848 1850
+ 1841 0
+ 20 837
= 1852 1853
spec 1698 111 1699
spec 1854 0 1855
subst 1843 1742 1844 1851 1856
subst 1843 1844 1835 1845 1857
= 1837 16
spec 839 8 840
refl 1836
law 1861
subst 1859 1177 1659 1860 1862
subst 1839 1840 1835 1858 1863
subst 1838 1836 1835 1864 1862
+ 111 16
+ 207 1035
= 1867 0
+ 8 1827
= 1869 11
refl 1710
law 1871
subst 1870 1177 1659 1860 1872
spec 943 0 944
spec 1191 8 1874
subst 1868 1710 1835 1873 1875
= 1823 837
refl 1741
law 1878
subst 1877 11 16 1436 1879
subst 1824 1866 1835 1876 1880
subst 1824 1835 1836 1865 1881
subst 1825 1177 96 1834 1882
subst 1824 97 20 1647 1883
mp 1821 1822 1884
intro 1885
mp 1820 233 1886
intro 1887
gen 1888
mp 100 233 1889
intro 1890
dne 1891
mp 1816 233 1892
intro 1893
gen 1894
mp 100 233 1895
intro 1896
dne 1897
intro 1898
intro 1899
gen 1900
gen 1901
gen 1902
mp 110 1812 1903
intro 1904
= 1020 0
spec 90 1 233
= 1262 0
subst 1908 8 0 233 1423
mp 1906 1907 1909
intro 1910
intro 1911
gen 1912
gen 1913
mp 95 1905 1914
intro 1915
spec 84 0 233
mp 6 1917 1002
intro 1918
gen 1919
mp 87 1916 1920
intro 1921
* 188 8
= 1923 0
* 0 21
* 8 188
= 1926 0
* 0 20
+ 1928 64
* 8 96
* 8 20
+ 1930 1931
= 1932 0
+ 70 64
+ 797 1931
= 1935 799
spec 66 0 233
spec 65 8 1937
refl 1934
law 1939
subst 1936 64 59 1938 1940
+ 0 1931
= 1932 1942
spec 65 20 1937
refl 1929
law 1945
subst 1943 1928 70 1944 1946
subst 1933 1934 77 1941 1947
* 8 97
+ 1930 59
= 1949 1950
spec 74 0 233
spec 73 20 1952
spec 1951 8 1953
subst 1927 1929 77 1948 1954
* 188 0
* 0 188
= 1956 1957
spec 66 21 233
spec 1958 0 1959
subst 1924 1925 77 1955 1960
gen 1961
gen 1962
gen 1963
mp 81 1922 1964
intro 1965
* 20 1403
* 20 147
+ 69 1968
= 1967 1969
imp 72 1970
all 1971
* 8 2
* 8 1
+ 59 1974
= 1973 1975
ind 72
* 20 1020
= 1978 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 1982 1983
* 20 1
= 0 1985
mul0 8
law 1987
refl 1974
law 1989
subst 1986 1974 1 1988 1990
refl 1981
law 1992
subst 1984 1 1974 1991 1993
= 0 1982
add0 59
law 1996
subst 1995 1981 59 1997 1993
subst 1980 1981 1975 1994 1998
= 1978 70
refl 1973
law 2001
subst 2000 2 0 393 2002
subst 1979 59 1975 1999 2003
mp 1976 1977 2004
* 96 1417
= 2006 0
* 20 12
s 21
* 96 2009
= 2010 0
+ 68 20
* 96 21
+ 2013 96
= 2014 0
+ 71 20
* 96 20
+ 2017 797
+ 2018 96
= 2019 0
+ 70 20
+ 69 2021
+ 797 96
+ 2017 2023
+ 2017 0
= 2024 2025
* 96 9
= 0 2027
mulS 20 0
law 2029
refl 1968
law 2031
subst 2028 1968 2021 2030 2032
refl 2022
law 2034
subst 2026 2021 1968 2033 2035
+ 2018 0
+ 2017 799
= 2037 2038
* 111 96
+ 2040 8
+ 2041 0
+ 2040 11
= 2042 2043
all 2044
spec 26 69 233
spec 2045 70 2046
spec 2039 20 2047
subst 2020 2022 1969 2036 2048
= 2014 1041
refl 2012
law 2051
subst 2050 68 71 233 2052
subst 2015 2016 1969 2049 2053
mulS 20 11
law 2055
subst 2011 2012 1969 2054 2056
* 96 0
= 2006 2058
addS 8 0
law 2060
refl 1967
law 2062
subst 2059 1403 12 2061 2063
subst 2007 2008 1969 2057 2064
intro 2065
gen 2066
mp 1972 2005 2067
gen 2068
gen 2069
mp 75 1966 2070
intro 2071
* 8 147
* 147 8
= 2073 2074
imp 65 2075
all 2076
* 0 1
= 2078 51
ind 65
= 1974 0
= 0 462
spec 52 0 233
refl 51
law 2084
subst 2082 51 1 2083 2085
mul0 0
law 2087
subst 2081 1 51 2086 2088
mp 2079 2080 2089
* 20 9
= 2091 0
+ 59 8
+ 69 20
= 2094 0
+ 64 8
* 9 20
= 0 2097
spec 62 0 233
spec 61 8 2099
refl 2074
law 2101
subst 2098 2074 2096 2100 2102
= 2094 45
refl 2093
law 2105
subst 2104 59 64 233 2106
subst 2095 2096 2074 2103 2107
mulS 8 0
law 2109
subst 2092 2093 2074 2108 2110
intro 2111
gen 2112
mp 2077 2090 2113
gen 2114
mp 67 2072 2115
intro 2116
* 9 147
+ 2073 147
= 2118 2119
imp 61 2120
all 2121
* 147 1
+ 2078 1
= 2123 2124
ind 61
* 9 1
= 2127 0
+ 1974 1
= 0 2129
add0 2078
law 2131
refl 2124
law 2133
subst 2130 2124 2078 2132 2134
= 0 1974
refl 2078
law 2137
subst 2136 2078 1 2088 2138
subst 465 2078 2124 2135 2139
mul0 147
law 2141
subst 2128 1 2124 2140 2142
mp 2125 2126 2143
* 130 9
= 2145 0
+ 58 9
* 130 8
+ 2148 130
= 2149 0
+ 60 9
+ 69 8
+ 2152 130
= 2153 0
+ 60 8
s 2155
+ 2152 20
s 2157
= 2158 0
+ 2093 0
s 2160
+ 2094 8
s 2162
= 2163 0
+ 2093 147
+ 2094 9
= 2166 1405
= 0 2091
refl 2073
law 2169
subst 2168 2073 2093 2110 2170
refl 2165
law 2172
subst 2167 2093 2073 2171 2173
= 0 2166
addS 2093 0
law 2176
subst 2175 2165 2161 2177 2173
subst 2164 2165 2119 2174 2178
= 2158 147
+ 2152 0
+ 1983 8
= 2181 2182
+ 2017 8
+ 2184 0
+ 2025 8
= 2185 2186
all 2187
spec 32 59 233
spec 2188 0 2189
spec 2183 8 2190
refl 2156
law 2192
subst 2180 2155 2160 2191 2193
subst 2159 2161 2119 2179 2194
addS 60 8
law 2196
subst 2154 2156 2119 2195 2197
= 2149 1409
refl 2147
law 2200
subst 2199 58 60 233 2201
subst 2150 2151 2119 2198 2202
mulS 9 0
law 2204
subst 2146 2147 2119 2203 2205
intro 2206
gen 2207
mp 2122 2144 2208
gen 2209
mp 63 2117 2210
intro 2211
* 54 147
= 2213 147
imp 56 2214
all 2215
* 54 1
= 2217 1
ind 56
mul0 54
law 2220
mp 2218 2219 2221
* 54 9
= 2223 0
= 541 0
s 310
s 375
= 2227 0
s 55
s 374
= 2230 147
refl 2229
law 2232
subst 2231 55 0 233 2233
= 2227 147
add0 55
law 2236
refl 2226
law 2238
subst 2235 310 55 2237 2239
subst 2228 2229 147 2234 2240
addS 55 1
law 2242
subst 2225 2226 147 2241 2243
mulS 54 0
law 2245
subst 2224 307 147 2244 2246
intro 2247
gen 2248
mp 2216 2222 2249
mp 57 2212 2250
intro 2251
* 1 147
= 2253 1
imp 52 2254
all 2255
* 1 1
= 2257 1
ind 52
mul0 1
law 2260
mp 2258 2259 2261
* 1 9
= 2263 0
= 649 0
add0 51
law 2266
subst 2265 51 1 233 2267
mulS 1 0
law 2269
subst 2264 403 1 2268 2270
intro 2271
gen 2272
mp 2256 2262 2273
mp 53 2252 2274
intro 2275
= 97 28
= 96 20
imp 2277 2278
= 112 11
= 111 8
imp 2280 2281
all 2282
spec 43 20 233
spec 2283 8 2284
spec 2279 0 2285
= 119 0
= 1519 0
spec 17 8 1017
subst 2288 16 11 2289 233
subst 2287 45 11 2290 1562
mp 39 2286 2291
intro 2292
gen 2293
gen 2294
gen 2295
mp 50 2276 2296
intro 2297
+ 20 147
= 2299 1403
imp 2300 40
imp 41 2301
all 2302
= 1020 2
imp 2304 88
ind 41
subst 1908 2 0 393 233
subst 187 1020 0 2307 1426
intro 2308
mp 2305 2306 2309
= 1514 12
inj 28 11
law 2312
+ 96 9
= 2314 0
subst 2315 1403 12 2061 233
= 0 2314
addS 20 0
law 2318
refl 2299
law 2320
subst 2317 2299 1514 2319 2321
subst 1517 2299 12 2316 2322
mp 2311 2313 2323
mp 39 233 2324
intro 2325
intro 2326
gen 2327
mp 2303 2310 2328
gen 2329
gen 2330
mp 44 2298 2331
intro 2332
+ 96 21
= 2334 0
+ 188 8
= 2336 0
+ 1035 0
+ 1036 0
+ 20 97
= 2339 2340
spec 1698 20 1699
spec 2341 0 2342
= 2336 16
spec 1530 8 1531
refl 22
law 2346
subst 2344 21 1035 2345 2347
subst 2337 2338 34 2343 2348
= 0 2336
+ 96 28
= 693 2351
= 1836 1741
all 2353
spec 26 20 233
spec 2354 8 2355
spec 2352 0 2356
subst 2350 22 23 2357 2347
subst 2335 22 34 2349 2358
gen 2359
gen 2360
gen 2361
mp 38 2333 2362
intro 2363
+ 20 16
+ 119 20
= 0 2366
spec 2354 0 2355
spec 1697 8 2368
refl 29
law 2370
subst 2367 29 2365 2369 2371
= 2334 97
refl 23
law 2374
subst 2373 11 16 1436 2375
subst 2335 2365 29 2372 2376
subst 2337 23 29 2377 2357
gen 2378
gen 2379
gen 2380
mp 33 2364 2381
intro 2382
+ 21 147
+ 20 1403
= 2384 2385
imp 24 2386
all 2387
+ 11 1
+ 8 2
= 2389 2390
ind 24
+ 21 1
= 2393 0
= 21 28
= 0 1020
refl 2
law 2397
subst 2396 2 0 393 2398
refl 11
law 2400
subst 2395 0 2 2399 2401
add0 11
law 2403
subst 2394 11 2390 2402 2404
mp 2391 2392 2405
+ 188 9
= 2407 0
s 22
s 2336
= 2410 0
s 23
s 2334
= 2413 0
+ 20 12
+ 96 2009
= 2416 97
= 0 1417
subst 2418 1403 12 2061 1483
refl 2415
law 2420
subst 2417 12 1403 2419 2421
= 0 2416
addS 20 11
law 2424
subst 2423 2415 2412 2425 2421
subst 2414 2415 2385 2422 2426
= 2410 147
refl 2409
law 2429
subst 2428 22 23 233 2430
subst 2411 2412 2385 2427 2431
addS 21 0
law 2433
subst 2408 2409 2385 2432 2434
intro 2435
gen 2436
mp 2388 2406 2437
gen 2438
gen 2439
mp 27 2383 2440
intro 2441
+ 147 8
= 1403 2443
imp 17 2444
all 2445
= 2 5
ind 17
= 0 246
refl 5
law 2450
subst 2449 5 0 1002 2451
subst 1906 0 5 2452 393
mp 2447 2448 2453
= 2009 0
s 16
+ 9 20
= 0 2457
spec 14 0 233
spec 13 8 2459
refl 2443
law 2461
subst 2458 2443 2456 2460 2462
= 2009 147
refl 12
law 2465
subst 2464 11 16 233 2466
subst 2455 2456 2443 2463 2467
subst 1418 12 2443 2468 2061
intro 2469
gen 2470
mp 2446 2454 2471
gen 2472
mp 19 2442 2473
intro 2474
+ 9 147
s 1403
= 2476 2477
imp 13 2478
all 2479
+ 147 1
= 2481 1019
ind 13
+ 9 1
= 2484 0
subst 1372 0 2 2399 762
add0 147
law 2487
subst 2485 147 1019 2486 2488
mp 2482 2483 2489
+ 130 9
= 2491 0
s 10
s 1419
= 2494 0
s 12
s 2009
= 2497 147
refl 2496
law 2499
subst 2498 12 1403 2419 2500
= 2494 147
refl 2493
law 2503
subst 2502 10 12 233 2504
subst 2495 2496 2477 2501 2505
addS 9 0
law 2507
subst 2492 2493 2477 2506 2508
intro 2509
gen 2510
mp 2480 2490 2511
gen 2512
mp 15 2475 2513
intro 2514
+ 1 147
= 2516 147
imp 6 2517
all 2518
ind 6
add0 1
law 2521
mp 406 2520 2522
+ 1 9
= 2524 0
= 247 147
refl 298
law 2527
subst 2526 5 0 233 2528
addS 1 0
law 2530
subst 2525 298 147 2529 2531
intro 2532
gen 2533
mp 2519 2523 2534
mp 7 2515 2535
intro 2536
gen 393
mp 4 2537 2538"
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
    (∀ n0 : Nat, (((n0 = 0) → False) → ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((n0 = 0) → False) → (∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)))) :=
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
