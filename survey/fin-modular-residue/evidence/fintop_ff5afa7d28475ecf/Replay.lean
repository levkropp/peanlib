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
  peanis_table% "v n1
z
s 1
+ 0 2
v n0
+ 3 4
v n2
= 5 6
= 0 1
= 0 4
= 6 2
imp 9 10
imp 10 9
bot
imp 12 13
imp 11 14
imp 15 13
imp 8 16
imp 7 17
all 18
all 19
all 20"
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
= 0 1
imp 175 95
s 0
= 8 177
imp 178 95
all 179
imp 180 95
imp 176 181
all 182
imp 109 95
= 11 20
imp 185 95
all 186
imp 187 95
imp 184 188
all 189
all 190
imp 105 95
= 161 8
imp 193 95
all 194
imp 195 95
imp 192 196
imp 109 197
all 198
all 199
imp 188 105
imp 109 201
all 202
all 203
= 10 20
imp 205 95
all 206
imp 207 95
imp 184 208
all 209
all 210
imp 196 95
imp 212 188
all 213
all 214
= 113 8
= 20 0
+ 113 20
= 218 11
imp 217 219
imp 216 220
all 221
all 222
all 223
all 224
+ 57 0
= 177 226
all 227
* 1 20
+ 229 0
= 8 230
imp 105 231
all 232
all 233
all 234
v n6
v n5
+ 236 237
= 238 20
+ 128 113
= 240 8
* 236 0
+ 242 128
* 237 0
+ 244 113
+ 243 245
+ 76 8
= 246 247
imp 241 248
imp 239 249
all 250
all 251
all 252
all 253
all 254
all 255
all 256
* 113 20
= 258 65
imp 217 259
imp 216 260
all 261
all 262
all 263
all 264
* 237 128
= 266 20
* 237 113
= 268 8
* 128 0
+ 270 113
* 237 271
= 272 247
imp 269 273
imp 267 274
all 275
all 276
all 277
all 278
all 279
all 280
= 20 57
imp 282 105
imp 105 282
hyp
= 226 113
imp 286 95
all 287
imp 288 95
= 114 57
imp 290 95
all 291
imp 292 95
= 129 8
imp 294 95
all 295
imp 296 95
= 11 128
imp 298 95
all 299
imp 300 95
= 113 0
imp 301 302
imp 297 303
spec 203 20 285
spec 304 57 305
s 57
+ 307 0
= 308 113
imp 309 95
all 310
imp 311 95
imp 312 95
= 308 8
imp 314 95
all 315
imp 316 95
imp 317 95
= 11 57
imp 319 95
all 320
imp 321 95
imp 318 322
spec 214 57 285
spec 323 20 324
+ 20 57
+ 326 8
* 1 307
+ 327 328
+ 329 20
+ 330 113
s 331
+ 332 0
= 333 331
imp 334 95
all 335
imp 336 95
+ 8 57
+ 338 0
+ 339 328
+ 340 8
+ 341 20
spec 173 342 285
* 20 307
+ 113 344
+ 345 8
+ 346 307
+ 347 0
= 348 331
imp 349 95
all 350
imp 351 95
= 333 347
imp 353 95
all 354
imp 355 95
+ 113 57
+ 357 20
+ 358 328
+ 359 113
+ 360 128
s 361
+ 362 0
* 113 307
+ 128 364
+ 365 20
+ 366 307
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
+ 128 57
+ 383 113
+ 384 328
+ 385 128
+ 386 237
s 387
+ 388 0
= 389 20
imp 390 95
all 391
imp 392 95
= 389 8
imp 394 95
all 395
imp 396 95
imp 109 397
imp 393 398
all 399
* 8 307
+ 20 401
+ 402 0
+ 403 307
s 342
spec 126 405 285
spec 400 404 406
spec 382 342 407
+ 405 1
= 409 404
spec 354 1 285
+ 332 1
= 412 0
* 307 8
* 57 20
+ 415 307
+ 414 416
+ 61 417
= 0 347
= 347 0
+ 415 1
+ 414 421
+ 61 422
* 1 8
+ 229 307
+ 424 425
+ 54 426
+ 423 427
+ 422 426
= 429 417
+ 57 1
= 431 57
* 307 20
* 57 113
+ 434 1
+ 433 435
* 1 113
+ 437 307
+ 229 438
+ 436 439
+ 434 307
+ 433 441
= 440 442
+ 61 436
+ 54 439
+ 444 445
+ 61 442
= 446 447
imp 443 448
imp 432 449
* 307 113
* 57 128
+ 452 1
+ 451 453
* 1 128
+ 455 307
+ 437 456
+ 454 457
= 458 8
+ 61 454
+ 54 457
+ 460 461
+ 61 8
= 462 463
imp 459 464
imp 432 465
all 466
= 431 20
* 307 128
* 57 237
+ 470 1
+ 469 471
* 1 237
+ 473 307
+ 455 474
+ 472 475
= 476 8
+ 61 472
+ 54 475
+ 478 479
= 480 247
imp 477 481
imp 468 482
all 483
all 484
* 307 237
* 57 236
+ 487 1
+ 486 488
+ 489 113
= 490 8
+ 61 489
+ 54 113
+ 492 493
= 494 247
imp 491 495
imp 468 496
all 497
all 498
all 499
+ 61 128
+ 501 493
= 502 247
imp 241 503
imp 468 504
all 505
all 506
all 507
all 508
+ 57 237
= 510 20
+ 501 245
= 512 247
imp 241 513
imp 511 514
all 515
all 516
all 517
all 518
all 519
spec 256 57 285
spec 520 1 521
spec 509 422 522
spec 500 426 523
spec 485 57 524
spec 467 417 525
spec 450 0 526
spec 3 57 285
mp 432 527 528
+ 421 425
= 530 416
+ 307 1
= 532 307
+ 435 438
= 534 441
* 307 0
+ 536 435
+ 54 438
+ 537 538
+ 536 441
= 539 540
imp 535 541
imp 533 542
+ 453 456
= 544 8
+ 536 453
+ 54 456
+ 546 547
+ 536 8
= 548 549
imp 545 550
imp 533 551
all 552
= 532 20
+ 471 474
= 555 8
+ 536 471
+ 54 474
+ 557 558
= 559 247
imp 556 560
imp 554 561
all 562
all 563
+ 488 113
= 565 8
+ 536 488
+ 567 493
= 568 247
imp 566 569
imp 554 570
all 571
all 572
all 573
+ 536 128
+ 575 493
= 576 247
imp 241 577
imp 554 578
all 579
all 580
all 581
all 582
+ 307 237
= 584 20
+ 575 245
= 586 247
imp 241 587
imp 585 588
all 589
all 590
all 591
all 592
all 593
spec 256 307 285
spec 594 1 595
spec 583 421 596
spec 574 425 597
spec 564 307 598
spec 553 416 599
spec 543 8 600
spec 3 307 285
mp 533 601 602
+ 1 307
= 604 307
+ 61 1
+ 54 307
+ 606 607
+ 61 307
= 608 609
imp 605 610
imp 432 611
= 604 8
= 608 463
imp 613 614
imp 432 615
all 616
= 608 247
imp 613 618
imp 468 619
all 620
all 621
+ 1 113
= 623 8
+ 606 493
= 625 247
imp 624 626
imp 468 627
all 628
all 629
all 630
spec 509 1 522
spec 631 307 632
spec 622 57 633
spec 617 307 634
spec 612 20 635
mp 432 636 528
spec 6 307 285
mp 605 637 638
mp 531 603 639
mp 430 529 640
= 307 427
= 403 423
* 57 8
+ 644 436
= 346 645
= 307 0
+ 645 0
= 347 648
imp 647 649
imp 646 650
= 366 8
= 367 11
imp 647 653
imp 652 654
all 655
* 128 307
+ 237 657
+ 658 113
= 659 8
+ 659 20
= 661 11
imp 217 662
imp 660 663
all 664
all 665
spec 224 403 285
spec 666 307 667
spec 656 423 668
spec 651 427 669
= 346 0
+ 54 422
+ 229 1
+ 424 673
+ 61 674
+ 672 675
+ 422 674
= 677 422
+ 1 57
= 679 57
+ 437 1
+ 229 681
+ 436 682
= 683 436
+ 54 436
+ 61 682
+ 685 686
= 687 444
imp 684 688
imp 680 689
+ 455 1
+ 437 691
+ 454 692
= 693 8
+ 54 454
+ 61 692
+ 695 696
= 697 463
imp 694 698
imp 680 699
all 700
= 679 20
+ 473 1
+ 455 703
+ 472 704
= 705 8
+ 54 472
+ 61 704
+ 707 708
= 709 247
imp 706 710
imp 702 711
all 712
all 713
+ 54 489
+ 61 113
+ 715 716
= 717 247
imp 491 718
imp 702 719
all 720
all 721
all 722
+ 54 128
+ 724 716
= 725 247
imp 241 726
imp 702 727
all 728
all 729
all 730
all 731
+ 1 237
= 733 20
+ 724 245
= 735 247
imp 241 736
imp 734 737
all 738
all 739
all 740
all 741
all 742
spec 256 1 285
spec 743 57 744
spec 732 422 745
spec 723 674 746
spec 714 57 747
spec 701 422 748
spec 690 0 749
spec 6 57 285
mp 680 750 751
+ 421 673
= 753 421
+ 435 681
= 755 435
+ 54 681
+ 537 757
= 758 537
imp 756 759
imp 533 760
+ 453 691
= 762 8
+ 54 691
+ 546 764
= 765 549
imp 763 766
imp 533 767
all 768
+ 471 703
= 770 8
+ 54 703
+ 557 772
= 773 247
imp 771 774
imp 554 775
all 776
all 777
spec 574 673 597
spec 778 307 779
spec 769 421 780
spec 761 8 781
mp 533 782 602
+ 1 1
= 784 1
+ 54 1
+ 606 786
= 787 606
imp 785 788
imp 432 789
= 784 8
= 787 463
imp 791 792
imp 432 793
all 794
= 787 247
imp 791 796
imp 468 797
all 798
all 799
spec 631 1 632
spec 800 57 801
spec 795 1 802
spec 790 20 803
mp 432 804 528
spec 3 1 285
mp 785 805 806
mp 754 783 807
mp 678 752 808
= 0 675
= 402 672
+ 424 436
= 345 812
+ 812 0
= 346 814
imp 105 815
imp 813 816
= 365 8
= 366 11
imp 217 819
imp 818 820
all 821
= 658 8
+ 658 20
= 824 11
imp 217 825
imp 823 826
all 827
all 828
spec 224 402 285
spec 829 0 830
spec 822 672 831
spec 817 675 832
= 345 0
+ 424 421
+ 54 835
+ 414 673
+ 54 837
+ 836 838
+ 835 837
= 840 422
+ 229 435
+ 433 681
+ 842 843
= 844 436
+ 54 842
+ 54 843
+ 846 847
= 848 685
imp 845 849
imp 785 850
+ 437 453
+ 451 691
+ 852 853
= 854 8
+ 54 852
+ 54 853
+ 856 857
+ 54 8
= 858 859
imp 855 860
imp 785 861
all 862
= 784 20
+ 455 471
+ 469 703
+ 865 866
= 867 8
+ 54 865
+ 54 866
+ 869 870
= 871 247
imp 868 872
imp 864 873
all 874
all 875
+ 473 488
+ 877 113
= 878 8
+ 54 877
+ 880 493
= 881 247
imp 879 882
imp 864 883
all 884
all 885
all 886
+ 724 493
= 888 247
imp 241 889
imp 864 890
all 891
all 892
all 893
all 894
spec 743 1 744
spec 895 835 896
spec 887 837 897
spec 876 1 898
spec 863 422 899
spec 851 0 900
mp 785 901 806
+ 54 435
+ 536 681
+ 903 904
= 905 537
imp 756 906
imp 605 907
+ 54 453
+ 536 691
+ 909 910
= 911 549
imp 763 912
imp 605 913
all 914
= 604 20
+ 54 471
+ 536 703
+ 917 918
= 919 247
imp 771 920
imp 916 921
all 922
all 923
+ 54 488
+ 536 113
+ 925 926
= 927 247
imp 566 928
imp 916 929
all 930
all 931
all 932
+ 724 926
= 934 247
imp 241 935
imp 916 936
all 937
all 938
all 939
all 940
spec 743 307 744
spec 941 421 942
spec 933 673 943
spec 924 307 944
spec 915 421 945
spec 908 8 946
mp 605 947 638
mp 754 948 807
mp 841 902 949
= 401 838
= 20 836
+ 424 842
= 113 953
= 344 0
+ 953 0
= 345 956
imp 955 957
imp 954 958
= 128 8
= 364 0
= 365 11
imp 961 962
imp 960 963
all 964
= 237 8
+ 237 20
= 967 11
imp 217 968
imp 966 969
all 970
all 971
spec 224 20 285
spec 972 401 973
spec 965 836 974
spec 959 838 975
= 0 953
= 953 0
+ 1 20
spec 6 20 285
+ 1 835
+ 1 842
= 982 5
= 842 0
+ 1 421
+ 1 435
= 986 5
= 435 0
+ 20 1
add0 20
law 990
= 435 2
spec 62 20 285
refl 421
law 994
subst 992 415 20 993 995
subst 988 989 20 991 996
refl 985
law 998
subst 987 421 20 997 999
+ 0 435
= 842 1001
spec 55 8 285
refl 835
law 1004
subst 1002 424 1 1003 1005
subst 984 985 979 1000 1006
subst 984 979 20 980 1007
refl 981
law 1009
subst 983 835 20 1008 1010
+ 0 842
= 953 1012
spec 55 0 285
refl 836
law 1015
subst 1013 54 1 1014 1016
subst 978 981 979 1011 1017
subst 978 979 20 980 1018
subst 977 836 20 1019 1016
mp 952 976 1020
= 433 0
+ 644 673
+ 54 1023
* 307 1024
* 307 1023
= 1026 837
* 307 1
= 1028 1
+ 415 681
* 307 1030
= 1031 843
+ 54 1030
* 307 1033
= 1034 847
imp 1032 1035
imp 1029 1036
+ 434 691
* 307 1038
= 1039 8
+ 54 1038
* 307 1041
= 1042 859
imp 1040 1043
imp 1029 1044
all 1045
= 1028 20
+ 452 703
* 307 1048
= 1049 8
+ 54 1048
* 307 1051
= 1052 247
imp 1050 1053
imp 1047 1054
all 1055
all 1056
= 451 8
* 307 493
= 1059 247
imp 1058 1060
imp 1047 1061
all 1062
all 1063
all 1064
= 469 20
* 307 271
= 1067 247
imp 1058 1068
imp 1066 1069
all 1070
all 1071
all 1072
all 1073
spec 280 307 285
spec 1074 1 1075
spec 1065 1023 1076
spec 1057 1 1077
spec 1046 837 1078
spec 1037 0 1079
spec 52 307 285
mp 1029 1080 1081
* 307 673
= 1083 673
* 307 57
= 1085 307
* 307 681
= 1087 681
+ 61 681
* 307 1089
= 1090 904
imp 1088 1091
imp 1086 1092
* 307 691
= 1094 8
+ 61 691
* 307 1096
= 1097 549
imp 1095 1098
imp 1086 1099
all 1100
= 1085 20
* 307 703
= 1103 8
+ 61 703
* 307 1105
= 1106 247
imp 1104 1107
imp 1102 1108
all 1109
all 1110
* 307 716
= 1112 247
imp 1058 1113
imp 1102 1114
all 1115
all 1116
all 1117
spec 1074 57 1075
spec 1118 673 1119
spec 1111 307 1120
spec 1101 673 1121
spec 1093 8 1122
spec 59 307 285
mp 1086 1123 1124
* 307 786
= 1126 786
imp 1029 1127
imp 1029 1128
= 1028 8
= 1126 859
imp 1130 1131
imp 1029 1132
all 1133
= 1126 247
imp 1130 1135
imp 1047 1136
all 1137
all 1138
spec 1065 1 1076
spec 1139 1 1140
spec 1134 1 1141
spec 1129 20 1142
mp 1029 1143 1081
mp 1029 1144 1081
mp 1084 1125 1145
mp 1027 1082 1146
= 8 1024
= 307 307
= 433 536
imp 217 1150
imp 1149 1151
= 307 8
= 451 65
imp 302 1154
imp 1153 1155
all 1156
= 433 65
imp 217 1158
imp 1153 1159
all 1160
all 1161
spec 264 307 285
spec 1162 8 1163
spec 1157 307 1164
spec 1152 1024 1165
refl 307
law 1167
mp 1149 1166 1168
+ 424 1030
= 0 1170
= 1170 0
+ 1 8
spec 6 8 285
+ 1 1023
+ 1 1030
= 1176 5
= 1030 0
+ 8 1
add0 8
law 1180
+ 8 673
+ 20 681
= 1183 28
= 681 0
add0 1
law 1186
= 681 2
spec 55 20 285
refl 673
law 1190
subst 1188 229 1 1189 1191
subst 1185 784 1 1187 1192
refl 1182
law 1194
subst 1184 673 1 1193 1195
+ 0 681
= 1030 1197
spec 62 8 285
refl 1023
law 1200
subst 1198 644 8 1199 1201
subst 1178 1182 1179 1196 1202
subst 1178 1179 8 1181 1203
refl 1175
law 1205
subst 1177 1023 8 1204 1206
+ 0 1030
= 1170 1208
refl 1024
law 1210
subst 1209 54 1 1014 1211
subst 1172 1175 1173 1207 1212
subst 1172 1173 8 1174 1213
subst 1171 1024 8 1214 1211
mp 1148 1169 1215
subst 1022 1025 838 1147 1216
* 0 20
= 76 1218
spec 72 8 285
spec 1219 307 1220
subst 955 414 838 1217 1221
mp 951 1021 1222
subst 834 839 672 950 1223
mp 811 833 1224
+ 644 682
= 0 1226
= 1226 0
add0 0
law 1229
+ 0 674
+ 8 682
= 1232 11
= 682 0
+ 1 673
+ 1 681
= 1236 5
refl 1235
law 1238
subst 1237 673 1 1193 1239
= 682 1197
refl 674
law 1242
subst 1241 424 1 1003 1243
subst 1234 1235 784 1240 1244
subst 1234 784 1 1187 1245
refl 1231
law 1247
subst 1233 674 1 1246 1248
+ 0 682
= 1226 1250
spec 62 0 285
refl 675
law 1253
subst 1251 61 0 1252 1254
subst 1228 1231 2 1249 1255
subst 1228 2 0 1230 1256
subst 1227 675 0 1257 1254
mp 810 1225 1258
subst 671 676 423 809 1259
mp 643 670 1260
+ 57 57
= 1262 0
+ 229 57
+ 424 1264
+ 54 1265
+ 1266 1266
+ 1265 1265
= 1268 426
+ 437 57
+ 229 1270
+ 1271 1271
= 1272 439
+ 54 1271
+ 1274 1274
= 1275 445
imp 1273 1276
imp 785 1277
+ 455 57
+ 437 1279
+ 1280 1280
= 1281 8
+ 54 1280
+ 1283 1283
= 1284 859
imp 1282 1285
imp 785 1286
all 1287
+ 473 57
+ 455 1289
+ 1290 1290
= 1291 8
+ 54 1290
+ 1293 1293
= 1294 247
imp 1292 1295
imp 864 1296
all 1297
all 1298
* 1 236
+ 1300 57
+ 473 1301
+ 1302 113
= 1303 8
+ 54 1302
+ 1305 493
= 1306 247
imp 1304 1307
imp 864 1308
all 1309
all 1310
all 1311
spec 895 1265 896
spec 1312 1265 1313
spec 1299 1 1314
spec 1288 426 1315
spec 1278 0 1316
mp 785 1317 806
+ 1264 1264
= 1319 425
+ 1270 1270
= 1321 438
+ 54 1270
+ 1323 1323
= 1324 538
imp 1322 1325
imp 785 1326
+ 1279 1279
= 1328 8
+ 54 1279
+ 1330 1330
= 1331 859
imp 1329 1332
imp 785 1333
all 1334
+ 1289 1289
= 1336 8
+ 54 1289
+ 1338 1338
= 1339 247
imp 1337 1340
imp 864 1341
all 1342
all 1343
+ 1301 113
= 1345 8
+ 54 1301
+ 1347 493
= 1348 247
imp 1346 1349
imp 864 1350
all 1351
all 1352
all 1353
spec 895 1264 896
spec 1354 1264 1355
spec 1344 1 1356
spec 1335 425 1357
spec 1327 8 1358
mp 785 1359 806
= 1262 307
+ 54 57
+ 1362 1362
= 1363 607
imp 1361 1364
imp 785 1365
= 1262 8
= 1363 859
imp 1367 1368
imp 785 1369
all 1370
= 1363 247
imp 1367 1372
imp 864 1373
all 1374
all 1375
+ 57 113
= 1377 8
+ 1362 493
= 1379 247
imp 1378 1380
imp 864 1381
all 1382
all 1383
all 1384
spec 895 57 896
spec 1385 57 1386
spec 1376 1 1387
spec 1371 307 1388
spec 1366 20 1389
mp 785 1390 806
s 431
= 1392 177
refl 1392
law 1394
subst 1393 431 57 528 1395
addS 57 1
law 1397
subst 1263 1392 307 1396 1398
mp 1361 1391 1399
mp 1320 1360 1400
mp 1269 1318 1401
= 57 1266
+ 424 1271
= 57 1404
= 57 0
+ 1404 0
= 1262 1407
imp 1406 1408
imp 1405 1409
= 57 8
= 1262 11
imp 1406 1412
imp 1411 1413
all 1414
+ 57 20
= 1416 11
imp 217 1417
imp 1411 1418
all 1419
all 1420
spec 224 57 285
spec 1421 57 1422
spec 1415 1266 1423
spec 1410 1266 1424
= 57 1265
+ 424 0
= 57 1427
imp 1406 1428
spec 234 0 285
spec 233 57 1430
spec 1429 1265 1431
= 57 1264
= 57 230
imp 1406 1434
+ 437 0
= 8 1436
imp 105 1437
all 1438
spec 234 8 285
spec 1439 57 1440
spec 1435 1264 1441
= 57 57
= 57 1436
imp 1406 1444
+ 455 0
= 8 1446
imp 105 1447
all 1448
spec 234 20 285
spec 1449 57 1450
spec 1445 57 1451
refl 57
law 1453
mp 1443 1452 1454
mp 1433 1442 1455
mp 1426 1432 1456
mp 1403 1425 1457
mp 1403 1458 1457
subst 1263 1267 427 1402 1459
spec 227 57 285
subst 647 1262 427 1460 1461
mp 642 1261 1462
subst 420 428 418 641 1463
refl 404
law 1465
subst 419 404 418 1464 1466
+ 54 674
+ 418 1468
+ 417 674
= 1470 417
+ 442 682
= 1472 442
+ 54 682
+ 447 1474
= 1475 447
imp 1473 1476
imp 432 1477
+ 452 307
+ 451 1479
+ 1480 692
= 1481 8
+ 61 1480
+ 54 692
+ 1483 1484
= 1485 463
imp 1482 1486
imp 432 1487
all 1488
+ 470 307
+ 469 1490
+ 1491 704
= 1492 8
+ 61 1491
+ 54 704
+ 1494 1495
= 1496 247
imp 1493 1497
imp 468 1498
all 1499
all 1500
+ 487 307
+ 486 1502
+ 1503 113
= 1504 8
+ 61 1503
+ 1506 493
= 1507 247
imp 1505 1508
imp 468 1509
all 1510
all 1511
all 1512
spec 509 417 522
spec 1513 674 1514
spec 1501 57 1515
spec 1489 417 1516
spec 1478 0 1517
mp 432 1518 528
+ 416 673
= 1520 416
+ 441 681
= 1522 441
+ 540 757
= 1524 540
imp 1523 1525
imp 533 1526
+ 1479 691
= 1528 8
+ 536 1479
+ 1530 764
= 1531 549
imp 1529 1532
imp 533 1533
all 1534
+ 1490 703
= 1536 8
+ 536 1490
+ 1538 772
= 1539 247
imp 1537 1540
imp 554 1541
all 1542
all 1543
+ 1502 113
= 1545 8
+ 536 1502
+ 1547 493
= 1548 247
imp 1546 1549
imp 554 1550
all 1551
all 1552
all 1553
spec 583 416 596
spec 1554 673 1555
spec 1544 307 1556
spec 1535 416 1557
spec 1527 8 1558
mp 533 1559 602
+ 609 786
= 1561 609
imp 533 1562
imp 432 1563
= 532 8
= 1561 463
imp 1565 1566
imp 432 1567
all 1568
= 1561 247
imp 1565 1570
imp 468 1571
all 1572
all 1573
+ 307 113
= 1575 8
+ 609 493
= 1577 247
imp 1576 1578
imp 468 1579
all 1580
all 1581
all 1582
spec 509 307 522
spec 1583 1 1584
spec 1574 57 1585
spec 1569 307 1586
spec 1564 20 1587
mp 432 1588 528
mp 533 1589 602
mp 1521 1560 1590
mp 1471 1519 1591
= 1 1468
= 405 418
+ 644 442
= 332 1595
= 1 0
+ 1595 0
= 412 1598
imp 1597 1599
imp 1596 1600
= 362 8
+ 362 1
= 1603 11
imp 1597 1604
imp 1602 1605
all 1606
= 388 8
+ 388 20
= 1609 11
imp 217 1610
imp 1608 1611
all 1612
all 1613
spec 224 405 285
spec 1614 1 1615
spec 1607 418 1616
spec 1601 1468 1617
= 332 0
+ 57 342
+ 57 331
= 1621 0
+ 415 57
+ 414 1623
+ 61 1624
+ 1266 1625
+ 1265 1624
= 1627 417
+ 434 57
+ 433 1629
+ 1271 1630
= 1631 442
+ 61 1630
+ 1274 1633
= 1634 447
imp 1632 1635
imp 680 1636
+ 452 57
+ 451 1638
+ 1280 1639
= 1640 8
+ 61 1639
+ 1283 1642
= 1643 463
imp 1641 1644
imp 680 1645
all 1646
+ 470 57
+ 469 1648
+ 1290 1649
= 1650 8
+ 61 1649
+ 1293 1652
= 1653 247
imp 1651 1654
imp 702 1655
all 1656
all 1657
+ 1305 716
= 1659 247
imp 1304 1660
imp 702 1661
all 1662
all 1663
all 1664
spec 732 1265 745
spec 1665 1624 1666
spec 1658 57 1667
spec 1647 417 1668
spec 1637 0 1669
mp 680 1670 751
+ 1264 1623
= 1672 416
+ 1270 1629
= 1674 441
+ 536 1629
+ 1323 1676
= 1677 540
imp 1675 1678
imp 605 1679
+ 1279 1638
= 1681 8
+ 536 1638
+ 1330 1683
= 1684 549
imp 1682 1685
imp 605 1686
all 1687
+ 1289 1648
= 1689 8
+ 536 1648
+ 1338 1691
= 1692 247
imp 1690 1693
imp 916 1694
all 1695
all 1696
+ 1347 926
= 1698 247
imp 1346 1699
imp 916 1700
all 1701
all 1702
all 1703
spec 941 1264 942
spec 1704 1623 1705
spec 1697 307 1706
spec 1688 416 1707
spec 1680 8 1708
mp 605 1709 638
+ 61 57
+ 1362 1711
= 1712 609
imp 1361 1713
imp 680 1714
= 1712 463
imp 1367 1716
imp 680 1717
all 1718
= 1712 247
imp 1367 1720
imp 702 1721
all 1722
all 1723
+ 1362 716
= 1725 247
imp 1378 1726
imp 702 1727
all 1728
all 1729
all 1730
spec 732 57 745
spec 1731 57 1732
spec 1724 57 1733
spec 1719 307 1734
spec 1715 20 1735
mp 680 1736 751
mp 1361 1737 1399
mp 1673 1710 1738
mp 1628 1671 1739
= 342 1625
= 331 0
= 1621 1407
imp 1742 1743
imp 1405 1744
= 361 0
+ 57 361
= 1747 11
imp 1746 1748
imp 1411 1749
all 1750
spec 1421 342 1422
spec 1751 1266 1752
spec 1745 1625 1753
mp 1403 1754 1457
+ 414 1264
+ 61 1756
+ 1757 836
+ 1756 835
= 1759 1624
+ 433 1270
+ 1761 842
= 1762 1630
+ 61 1761
+ 1764 846
= 1765 1633
imp 1763 1766
imp 432 1767
+ 451 1279
+ 1769 852
= 1770 8
+ 61 1769
+ 1772 856
= 1773 463
imp 1771 1774
imp 432 1775
all 1776
+ 469 1289
+ 1778 865
= 1779 8
+ 61 1778
+ 1781 869
= 1782 247
imp 1780 1783
imp 468 1784
all 1785
all 1786
+ 486 1301
+ 1788 113
= 1789 8
+ 61 1788
+ 1791 493
= 1792 247
imp 1790 1793
imp 468 1794
all 1795
all 1796
all 1797
spec 509 1756 522
spec 1798 835 1799
spec 1787 57 1800
spec 1777 1624 1801
spec 1768 0 1802
mp 432 1803 528
+ 1264 421
= 1805 1623
+ 1270 435
= 1807 1629
+ 536 1270
+ 1809 903
= 1810 1676
imp 1808 1811
imp 533 1812
+ 1279 453
= 1814 8
+ 536 1279
+ 1816 909
= 1817 549
imp 1815 1818
imp 533 1819
all 1820
+ 1289 471
= 1822 8
+ 536 1289
+ 1824 917
= 1825 247
imp 1823 1826
imp 554 1827
all 1828
all 1829
+ 536 1301
+ 1831 493
= 1832 247
imp 1346 1833
imp 554 1834
all 1835
all 1836
all 1837
spec 583 1264 596
spec 1838 421 1839
spec 1830 307 1840
spec 1821 1623 1841
spec 1813 8 1842
mp 533 1843 602
+ 1362 606
= 1845 1711
imp 432 1846
imp 680 1847
= 431 8
= 1845 463
imp 1849 1850
imp 680 1851
all 1852
= 1845 247
imp 1849 1854
imp 702 1855
all 1856
all 1857
spec 1731 1 1732
spec 1858 57 1859
spec 1853 57 1860
spec 1848 20 1861
mp 680 1862 751
mp 432 1863 528
mp 1806 1844 1864
mp 1760 1804 1865
= 341 1757
+ 644 1761
= 330 1868
+ 1868 0
= 331 1870
imp 302 1871
imp 1869 1872
= 360 8
= 128 0
= 361 11
imp 1875 1876
imp 1874 1877
all 1878
= 386 8
+ 386 20
= 1881 11
imp 217 1882
imp 1880 1883
all 1884
all 1885
spec 224 341 285
spec 1886 20 1887
spec 1879 1757 1888
spec 1873 836 1889
= 330 0
+ 644 1264
+ 61 1892
+ 1893 1024
+ 1892 1023
= 1895 1756
+ 415 1270
+ 1897 1030
= 1898 1761
+ 61 1897
+ 1900 1033
= 1901 1764
imp 1899 1902
imp 432 1903
+ 434 1279
+ 1905 1038
= 1906 8
+ 61 1905
+ 1908 1041
= 1909 463
imp 1907 1910
imp 432 1911
all 1912
+ 452 1289
+ 1914 1048
= 1915 8
+ 61 1914
+ 1917 1051
= 1918 247
imp 1916 1919
imp 468 1920
all 1921
all 1922
+ 470 1301
+ 1924 113
= 1925 8
+ 61 1924
+ 1927 493
= 1928 247
imp 1926 1929
imp 468 1930
all 1931
all 1932
all 1933
spec 509 1892 522
spec 1934 1023 1935
spec 1923 57 1936
spec 1913 1756 1937
spec 1904 0 1938
mp 432 1939 528
+ 1264 673
= 1941 1264
+ 1270 681
= 1943 1270
+ 61 1270
+ 1945 1089
= 1946 1809
imp 1944 1947
imp 1361 1948
+ 1279 691
= 1950 8
+ 61 1279
+ 1952 1096
= 1953 549
imp 1951 1954
imp 1361 1955
all 1956
= 1262 20
+ 1289 703
= 1959 8
+ 61 1289
+ 1961 1105
= 1962 247
imp 1960 1963
imp 1958 1964
all 1965
all 1966
+ 61 1301
+ 1968 716
= 1969 247
imp 1346 1970
imp 1958 1971
all 1972
all 1973
all 1974
+ 501 716
= 1976 247
imp 241 1977
imp 1958 1978
all 1979
all 1980
all 1981
all 1982
spec 520 57 521
spec 1983 1264 1984
spec 1975 673 1985
spec 1967 307 1986
spec 1957 1264 1987
spec 1949 8 1988
mp 1361 1989 1399
+ 1362 786
= 1991 1362
imp 432 1992
imp 785 1993
= 1991 859
imp 1849 1995
imp 785 1996
all 1997
= 1991 247
imp 1849 1999
imp 864 2000
all 2001
all 2002
spec 1385 1 1386
spec 2003 1 2004
spec 1998 57 2005
spec 1994 20 2006
mp 785 2007 806
mp 432 2008 528
mp 1942 1990 2009
mp 1896 1940 2010
= 340 1893
+ 644 1897
= 329 2013
+ 2013 0
= 330 2015
imp 217 2016
imp 2014 2017
= 359 8
= 360 11
imp 302 2020
imp 2019 2021
all 2022
= 385 8
+ 385 20
= 2025 11
imp 217 2026
imp 2024 2027
all 2028
all 2029
spec 224 340 285
spec 2030 8 2031
spec 2023 1893 2032
spec 2018 1024 2033
= 329 0
+ 1893 1468
+ 1892 674
= 2037 1892
+ 1897 682
= 2039 1897
+ 1900 1474
= 2041 1900
imp 2040 2042
imp 432 2043
+ 1905 692
= 2045 8
+ 1908 1484
= 2047 463
imp 2046 2048
imp 432 2049
all 2050
+ 1914 704
= 2052 8
+ 1917 1495
= 2054 247
imp 2053 2055
imp 468 2056
all 2057
all 2058
spec 1934 674 1935
spec 2059 57 2060
spec 2051 1892 2061
spec 2044 0 2062
mp 432 2063 528
+ 1945 757
= 2065 1945
imp 1944 2066
imp 432 2067
+ 1952 764
= 2069 463
imp 1951 2070
imp 432 2071
all 2072
+ 1961 772
= 2074 247
imp 1960 2075
imp 468 2076
all 2077
all 2078
+ 1968 493
= 2080 247
imp 1346 2081
imp 468 2082
all 2083
all 2084
all 2085
spec 509 1264 522
spec 2086 673 2087
spec 2079 57 2088
spec 2073 1264 2089
spec 2068 8 2090
mp 432 2091 528
mp 1942 2092 2009
mp 2038 2064 2093
= 328 1468
= 339 1893
= 327 2013
= 328 0
= 329 2015
imp 2098 2099
imp 2097 2100
= 358 8
= 359 11
imp 2098 2103
imp 2102 2104
all 2105
= 384 8
+ 384 20
= 2108 11
imp 217 2109
imp 2107 2110
all 2111
all 2112
spec 224 339 285
spec 2113 328 2114
spec 2106 1893 2115
spec 2101 1468 2116
= 327 0
+ 54 1892
+ 2119 675
+ 54 1897
+ 2121 686
= 2122 1900
imp 2040 2123
imp 680 2124
+ 54 1905
+ 2126 696
= 2127 463
imp 2046 2128
imp 680 2129
all 2130
+ 54 1914
+ 2132 708
= 2133 247
imp 2053 2134
imp 702 2135
all 2136
all 2137
+ 54 1924
+ 2139 716
= 2140 247
imp 1926 2141
imp 702 2142
all 2143
all 2144
all 2145
spec 732 1892 745
spec 2146 674 2147
spec 2138 57 2148
spec 2131 1892 2149
spec 2125 0 2150
mp 680 2151 751
mp 2038 2152 2093
= 338 2119
+ 424 1897
= 326 2155
+ 2155 0
= 327 2157
imp 105 2158
imp 2156 2159
= 357 8
= 358 11
imp 217 2162
imp 2161 2163
all 2164
= 383 8
+ 383 20
= 2167 11
imp 217 2168
imp 2166 2169
all 2170
all 2171
spec 224 338 285
spec 2172 0 2173
spec 2165 2119 2174
spec 2160 675 2175
= 326 0
+ 1024 1266
+ 1023 1265
= 2179 1892
+ 1030 1271
= 2181 1897
+ 1033 1274
= 2183 2121
imp 2182 2184
imp 785 2185
+ 1038 1280
= 2187 8
+ 1041 1283
= 2189 859
imp 2188 2190
imp 785 2191
all 2192
+ 1048 1290
= 2194 8
+ 1051 1293
= 2196 247
imp 2195 2197
imp 864 2198
all 2199
all 2200
+ 1300 1
+ 470 2202
+ 2203 113
= 2204 8
+ 54 2203
+ 2206 493
= 2207 247
imp 2205 2208
imp 864 2209
all 2210
all 2211
all 2212
spec 895 1023 896
spec 2213 1265 2214
spec 2201 1 2215
spec 2193 1892 2216
spec 2186 0 2217
mp 785 2218 806
+ 673 1264
= 2220 1264
+ 681 1270
= 2222 1270
+ 1089 1323
= 2224 1945
imp 2223 2225
imp 432 2226
+ 691 1279
= 2228 8
+ 1096 1330
= 2230 463
imp 2229 2231
imp 432 2232
all 2233
+ 703 1289
= 2235 8
+ 1105 1338
= 2237 247
imp 2236 2238
imp 468 2239
all 2240
all 2241
+ 2202 113
= 2243 8
+ 61 2202
+ 2245 493
= 2246 247
imp 2244 2247
imp 468 2248
all 2249
all 2250
all 2251
spec 509 673 522
spec 2252 1264 2253
spec 2242 57 2254
spec 2234 1264 2255
spec 2227 8 2256
mp 432 2257 528
+ 786 1362
= 2259 1362
imp 680 2260
imp 785 2261
= 679 8
= 2259 859
imp 2263 2264
imp 785 2265
all 2266
= 2259 247
imp 2263 2268
imp 864 2269
all 2270
all 2271
+ 786 493
= 2273 247
imp 624 2274
imp 864 2275
all 2276
all 2277
all 2278
spec 895 1 896
spec 2279 57 2280
spec 2272 1 2281
spec 2267 57 2282
spec 2262 20 2283
mp 785 2284 806
mp 680 2285 751
mp 2221 2258 2286
mp 2180 2219 2287
= 20 1170
+ 1170 0
= 326 2290
imp 1406 2291
imp 2289 2292
= 357 11
imp 1406 2294
imp 216 2295
all 2296
= 134 11
imp 217 2298
imp 960 2299
all 2300
all 2301
spec 224 8 285
spec 2302 57 2303
spec 2297 1024 2304
spec 2293 1266 2305
mp 1148 2306 1215
mp 1403 2307 1457
subst 2177 2178 2119 2288 2308
mp 2154 2176 2309
mp 810 2310 1258
subst 2118 2120 1893 2153 2311
mp 2096 2117 2312
* 1 427
* 1 426
= 2315 674
* 1 1
= 2317 1
* 1 439
= 2319 682
* 1 445
= 2321 1474
imp 2320 2322
imp 2318 2323
* 1 457
= 2325 8
* 1 461
= 2327 859
imp 2326 2328
imp 2318 2329
all 2330
= 2317 20
* 1 475
= 2333 8
* 1 479
= 2335 247
imp 2334 2336
imp 2332 2337
all 2338
all 2339
= 437 8
* 1 493
= 2342 247
imp 2341 2343
imp 2332 2344
all 2345
all 2346
all 2347
= 455 20
* 1 271
= 2350 247
imp 2341 2351
imp 2349 2352
all 2353
all 2354
all 2355
all 2356
spec 280 1 285
spec 2357 1 2358
spec 2348 426 2359
spec 2340 1 2360
spec 2331 674 2361
spec 2324 0 2362
spec 52 1 285
mp 2318 2363 2364
* 1 425
= 2366 673
* 1 438
= 2368 681
* 1 538
= 2370 757
imp 2369 2371
imp 2318 2372
* 1 456
= 2374 8
* 1 547
= 2376 859
imp 2375 2377
imp 2318 2378
all 2379
* 1 474
= 2381 8
* 1 558
= 2383 247
imp 2382 2384
imp 2332 2385
all 2386
all 2387
spec 2348 425 2359
spec 2388 1 2389
spec 2380 673 2390
spec 2373 8 2391
mp 2318 2392 2364
= 328 1
* 1 607
= 2395 786
imp 2394 2396
imp 2318 2397
= 328 8
= 2395 859
imp 2399 2400
imp 2318 2401
all 2402
= 2395 247
imp 2399 2404
imp 2332 2405
all 2406
all 2407
spec 2348 307 2359
spec 2408 1 2409
spec 2403 1 2410
spec 2398 20 2411
mp 2318 2412 2364
spec 55 307 285
mp 2394 2413 2414
mp 2367 2393 2415
mp 2316 2365 2416
= 1 1
= 328 54
imp 647 2419
imp 2418 2420
= 1 8
= 328 65
imp 647 2423
imp 2422 2424
all 2425
= 229 65
imp 217 2427
imp 2422 2428
all 2429
all 2430
spec 264 1 285
spec 2431 307 2432
spec 2426 1 2433
spec 2421 427 2434
refl 1
law 2436
mp 2418 2435 2437
= 307 426
= 307 1427
imp 647 2440
spec 233 307 1430
spec 2441 426 2442
= 307 425
= 307 230
imp 647 2445
spec 1439 307 1440
spec 2446 425 2447
= 307 1436
imp 647 2449
spec 1449 307 1450
spec 2450 307 2451
mp 1149 2452 1168
mp 2444 2448 2453
mp 2439 2443 2454
mp 642 2438 2455
subst 2098 2314 1468 2417 2456
mp 2095 2313 2457
subst 2035 2036 1893 2094 2458
mp 2012 2034 2459
mp 1148 2460 1215
subst 1891 1894 1757 2011 2461
mp 1867 1890 2462
mp 952 2463 1020
subst 1742 1758 1625 1866 2464
mp 1741 1755 2465
subst 1622 1626 418 1740 2466
spec 227 342 285
subst 1619 1620 418 2467 2468
mp 1594 1618 2469
= 1 674
= 1 1427
imp 1597 2472
spec 233 1 1430
spec 2473 674 2474
= 1 673
= 1 230
imp 1597 2477
spec 1439 1 1440
spec 2478 673 2479
= 1 1436
imp 1597 2481
spec 1449 1 1450
spec 2482 1 2483
mp 2418 2484 2437
mp 2476 2480 2485
mp 2471 2475 2486
mp 1593 2470 2487
subst 413 1469 418 1592 2488
subst 413 418 404 1467 2489
mp 410 411 2490
intro 2491
mp 356 408 2492
+ 346 0
= 2494 330
imp 2495 95
all 2496
imp 2497 95
+ 366 0
= 2499 360
imp 2500 95
all 2501
imp 2502 95
+ 360 8
= 372 2504
imp 2505 95
all 2506
imp 2507 95
imp 317 2508
imp 2503 2509
+ 659 0
= 2511 386
imp 2512 95
all 2513
imp 2514 95
+ 661 0
+ 386 8
= 2516 2517
imp 2518 95
all 2519
imp 2520 95
imp 109 2521
imp 2515 2522
all 2523
* 237 307
+ 236 2525
+ 2526 128
+ 2527 0
= 2528 113
imp 2529 95
all 2530
imp 2531 95
+ 2527 20
+ 2533 0
= 2534 136
imp 2535 95
all 2536
imp 2537 95
imp 109 2538
imp 2532 2539
all 2540
all 2541
spec 145 403 285
spec 2542 341 2543
spec 2524 307 2544
spec 2510 20 2545
+ 345 0
= 2547 329
imp 2548 95
all 2549
imp 2550 95
+ 365 0
= 2552 359
imp 2553 95
all 2554
imp 2555 95
+ 359 8
= 2499 2557
imp 2558 95
all 2559
imp 2560 95
imp 109 2561
imp 2556 2562
+ 658 0
= 2564 385
imp 2565 95
all 2566
imp 2567 95
+ 824 0
+ 385 8
= 2569 2570
imp 2571 95
all 2572
imp 2573 95
imp 109 2574
imp 2568 2575
all 2576
+ 2526 0
= 2578 113
imp 2579 95
all 2580
imp 2581 95
+ 2526 20
+ 2583 0
= 2584 136
imp 2585 95
all 2586
imp 2587 95
imp 109 2588
imp 2582 2589
all 2590
all 2591
spec 145 402 285
spec 2592 340 2593
spec 2577 0 2594
spec 2563 8 2595
+ 344 0
= 2597 328
imp 2598 95
all 2599
imp 2600 95
= 114 327
imp 2602 95
all 2603
imp 2604 95
= 129 358
imp 2606 95
all 2607
imp 2608 95
+ 364 0
= 2610 8
imp 2611 95
all 2612
imp 2613 95
+ 358 8
= 2552 2615
imp 2616 95
all 2617
imp 2618 95
imp 2614 2619
imp 2609 2620
+ 237 0
= 2622 384
imp 2623 95
all 2624
imp 2625 95
+ 967 0
+ 384 8
= 2627 2628
imp 2629 95
all 2630
imp 2631 95
imp 109 2632
imp 2626 2633
all 2634
+ 236 0
= 2636 113
imp 2637 95
all 2638
imp 2639 95
+ 236 20
+ 2641 0
= 2642 136
imp 2643 95
all 2644
imp 2645 95
imp 109 2646
imp 2640 2647
all 2648
all 2649
spec 145 20 285
spec 2650 339 2651
spec 2635 401 2652
spec 2621 328 2653
= 20 339
imp 302 297
spec 111 20 285
spec 2656 339 2657
= 0 327
refl 339
law 2660
subst 2659 339 20 285 2661
mp 2655 2658 2662
mp 2605 2654 2663
= 308 307
imp 2665 95
all 2666
imp 2667 95
= 28 1
imp 2669 95
all 2670
imp 2671 95
= 114 1
imp 2673 95
all 2674
imp 2675 95
= 2610 424
imp 2677 95
all 2678
imp 2679 95
imp 317 2680
imp 2676 2681
= 129 1
imp 2683 95
all 2684
imp 2685 95
= 148 424
imp 2687 95
all 2688
imp 2689 95
imp 109 2690
imp 2686 2691
all 2692
= 2622 113
imp 2694 95
all 2695
imp 2696 95
* 237 20
+ 2698 0
= 2699 149
imp 2700 95
all 2701
imp 2702 95
imp 109 2703
imp 2697 2704
all 2705
all 2706
spec 158 8 285
spec 2707 1 2708
spec 2693 307 2709
spec 2682 307 2710
= 8 1
imp 217 122
spec 111 8 285
spec 2713 1 2714
mp 2712 2715 285
mp 2672 2711 2716
spec 98 307 285
mp 2668 2717 2718
mp 2601 2664 2719
mp 2551 2596 2720
= 0 8
spec 111 0 285
spec 110 8 2723
= 0 20
refl 8
law 2726
subst 2725 8 0 285 2727
mp 2722 2724 2728
mp 188 2721 2729
mp 2498 2546 2730
mp 312 2731 285
mp 352 2493 2732
mp 337 343 2733
intro 2734
mp 313 325 2735
mp 293 306 2736
s 113
+ 2738 0
= 2739 57
imp 2740 95
all 2741
imp 2742 95
imp 2743 95
s 128
+ 2745 0
= 2746 8
imp 2747 95
all 2748
imp 2749 95
imp 2750 95
imp 2751 301
spec 214 20 285
spec 2752 57 2753
s 357
+ 2755 0
= 2756 357
imp 2757 95
all 2758
imp 2759 95
spec 173 326 285
+ 327 2738
+ 2762 0
= 2763 357
imp 2764 95
all 2765
imp 2766 95
= 2756 2762
imp 2768 95
all 2769
imp 2770 95
s 383
+ 2772 0
+ 358 2745
= 2773 2774
imp 2775 95
all 2776
imp 2777 95
+ 2774 0
= 2779 8
imp 2780 95
all 2781
imp 2782 95
= 2773 8
imp 2784 95
all 2785
imp 2786 95
imp 2783 2787
imp 2778 2788
+ 237 57
s 2790
+ 2791 0
= 2792 20
imp 2793 95
all 2794
imp 2795 95
= 2792 8
imp 2797 95
all 2798
imp 2799 95
imp 109 2800
imp 2796 2801
all 2802
+ 339 160
s 326
spec 126 2805 285
spec 2803 2804 2806
spec 2789 326 2807
+ 2805 16
= 2809 2804
spec 2769 16 285
+ 8 20
+ 2755 2812
= 2813 0
+ 644 416
+ 61 2815
= 0 2762
= 2762 0
+ 424 1623
+ 54 2819
+ 1893 2820
+ 1892 2819
= 2822 2815
+ 229 1629
+ 1897 2824
+ 415 441
= 2825 2826
+ 54 2824
+ 1900 2828
+ 61 2826
= 2829 2830
imp 2827 2831
imp 432 2832
+ 437 1638
+ 1905 2834
= 2835 8
+ 54 2834
+ 1908 2837
= 2838 463
imp 2836 2839
imp 432 2840
all 2841
+ 455 1648
+ 1914 2843
= 2844 8
+ 54 2843
+ 1917 2846
= 2847 247
imp 2845 2848
imp 468 2849
all 2850
all 2851
spec 1934 2819 1935
spec 2852 57 2853
spec 2842 2815 2854
spec 2833 0 2855
mp 432 2856 528
+ 54 1629
+ 1945 2858
+ 61 441
= 2859 2860
imp 1675 2861
imp 432 2862
+ 54 1638
+ 1952 2864
= 2865 463
imp 1682 2866
imp 432 2867
all 2868
+ 54 1648
+ 1961 2870
= 2871 247
imp 1690 2872
imp 468 2873
all 2874
all 2875
spec 2086 1623 2087
spec 2876 57 2877
spec 2869 416 2878
spec 2863 8 2879
mp 432 2880 528
mp 1673 2881 1738
mp 2823 2857 2882
= 160 2820
= 2738 0
= 2762 2015
imp 2885 2886
imp 2097 2887
= 2745 0
= 2774 11
imp 2889 2890
imp 2102 2891
all 2892
spec 2113 160 2114
spec 2893 1893 2894
spec 2888 2820 2895
mp 2096 2896 2312
= 1377 0
+ 1266 836
+ 1265 835
= 2900 2819
+ 1271 842
= 2902 2824
+ 1274 846
= 2904 2828
imp 2903 2905
imp 785 2906
+ 1280 852
= 2908 8
+ 1283 856
= 2910 859
imp 2909 2911
imp 785 2912
all 2913
+ 1290 865
= 2915 8
+ 1293 869
= 2917 247
imp 2916 2918
imp 864 2919
all 2920
all 2921
spec 1312 835 1313
spec 2922 1 2923
spec 2914 2819 2924
spec 2907 0 2925
mp 785 2926 806
+ 1323 903
= 2928 2858
imp 1808 2929
imp 785 2930
+ 1330 909
= 2932 859
imp 1815 2933
imp 785 2934
all 2935
+ 1338 917
= 2937 247
imp 1823 2938
imp 864 2939
all 2940
all 2941
spec 1354 421 1355
spec 2942 1 2943
spec 2936 1623 2944
spec 2931 8 2945
mp 785 2946 806
mp 1806 2947 1864
mp 2901 2927 2948
= 1377 1407
imp 302 2950
imp 1405 2951
+ 57 128
= 2953 11
imp 1875 2954
imp 1411 2955
all 2956
spec 1421 20 1422
spec 2957 1266 2958
spec 2952 836 2959
mp 1403 2960 1457
mp 952 2961 1020
subst 2898 2899 2820 2949 2962
spec 227 20 285
subst 2885 1416 2820 2963 2964
mp 2884 2897 2965
subst 2818 2821 2816 2883 2966
refl 2804
law 2968
subst 2817 2804 2816 2967 2969
+ 424 416
+ 54 2971
+ 61 1023
+ 2972 2973
+ 2971 1023
= 2975 2815
+ 229 441
+ 2977 1030
= 2978 2826
+ 54 2977
+ 61 1030
+ 2980 2981
= 2982 2830
imp 2979 2983
imp 680 2984
+ 437 1479
+ 2986 1038
= 2987 8
+ 54 2986
+ 61 1038
+ 2989 2990
= 2991 463
imp 2988 2992
imp 680 2993
all 2994
+ 455 1490
+ 2996 1048
= 2997 8
+ 54 2996
+ 61 1048
+ 2999 3000
= 3001 247
imp 2998 3002
imp 702 3003
all 3004
all 3005
+ 473 1502
+ 3007 113
= 3008 8
+ 54 3007
+ 3010 716
= 3011 247
imp 3009 3012
imp 702 3013
all 3014
all 3015
all 3016
spec 732 2971 745
spec 3017 1023 3018
spec 3006 57 3019
spec 2995 2815 3020
spec 2985 0 3021
mp 680 3022 751
+ 54 441
+ 3024 1089
= 3025 2860
imp 1523 3026
imp 680 3027
+ 54 1479
+ 3029 1096
= 3030 463
imp 1529 3031
imp 680 3032
all 3033
+ 54 1490
+ 3035 1105
= 3036 247
imp 1537 3037
imp 702 3038
all 3039
all 3040
+ 54 1502
+ 3042 716
= 3043 247
imp 1546 3044
imp 702 3045
all 3046
all 3047
all 3048
spec 732 416 745
spec 3049 673 3050
spec 3041 57 3051
spec 3034 416 3052
spec 3028 8 3053
mp 680 3054 751
mp 1521 3055 1590
mp 2976 3023 3056
= 16 2973
= 2805 2972
+ 424 2977
= 2755 3060
= 2812 0
+ 3060 0
= 2813 3063
imp 3062 3064
imp 3061 3065
= 2772 8
+ 20 113
= 3068 0
+ 2772 3068
= 3070 11
imp 3069 3071
imp 3067 3072
all 3073
= 2791 8
+ 2791 20
= 3076 11
imp 217 3077
imp 3075 3078
all 3079
all 3080
spec 224 2805 285
spec 3081 16 3082
spec 3074 2972 3083
spec 3066 2973 3084
= 2755 0
+ 57 326
+ 57 357
= 3088 0
+ 1266 2820
+ 1265 2819
= 3091 2971
+ 1271 2824
= 3093 2977
+ 1274 2828
= 3095 2980
imp 3094 3096
imp 785 3097
+ 1280 2834
= 3099 8
+ 1283 2837
= 3101 859
imp 3100 3102
imp 785 3103
all 3104
+ 1290 2843
= 3106 8
+ 1293 2846
= 3108 247
imp 3107 3109
imp 864 3110
all 3111
all 3112
spec 1312 2819 1313
spec 3113 1 3114
spec 3105 2971 3115
spec 3098 0 3116
mp 785 3117 806
+ 1323 2858
= 3119 3024
imp 1675 3120
imp 785 3121
+ 1330 2864
= 3123 859
imp 1682 3124
imp 785 3125
all 3126
+ 1338 2870
= 3128 247
imp 1690 3129
imp 864 3130
all 3131
all 3132
spec 1354 1623 1355
spec 3133 1 3134
spec 3127 416 3135
spec 3122 8 3136
mp 785 3137 806
mp 1673 3138 1738
mp 3092 3118 3139
= 326 2820
= 357 0
= 3088 1407
imp 3142 3143
imp 1405 3144
= 383 0
+ 57 383
= 3147 11
imp 3146 3148
imp 1411 3149
all 3150
spec 1421 326 1422
spec 3151 1266 3152
spec 3145 2820 3153
mp 1403 3154 1457
+ 836 1266
+ 835 1265
= 3157 2819
+ 842 1271
= 3159 2824
+ 846 1274
= 3161 2828
imp 3160 3162
imp 785 3163
+ 852 1280
= 3165 8
+ 856 1283
= 3167 859
imp 3166 3168
imp 785 3169
all 3170
+ 865 1290
= 3172 8
+ 869 1293
= 3174 247
imp 3173 3175
imp 864 3176
all 3177
all 3178
spec 887 1265 897
spec 3179 1 3180
spec 3171 2819 3181
spec 3164 0 3182
mp 785 3183 806
+ 421 1264
= 3185 1623
+ 435 1270
= 3187 1629
+ 903 1323
= 3189 2858
imp 3188 3190
imp 785 3191
+ 453 1279
= 3193 8
+ 909 1330
= 3195 859
imp 3194 3196
imp 785 3197
all 3198
+ 471 1289
= 3200 8
+ 917 1338
= 3202 247
imp 3201 3203
imp 864 3204
all 3205
all 3206
+ 925 493
= 3208 247
imp 566 3209
imp 864 3210
all 3211
all 3212
all 3213
spec 895 421 896
spec 3214 1264 3215
spec 3207 1 3216
spec 3199 1623 3217
spec 3192 8 3218
mp 785 3219 806
+ 606 1362
= 3221 1711
imp 680 3222
imp 432 3223
= 3221 463
imp 2263 3225
imp 432 3226
all 3227
= 3221 247
imp 2263 3229
imp 468 3230
all 3231
all 3232
spec 631 57 632
spec 3233 57 3234
spec 3228 57 3235
spec 3224 20 3236
mp 432 3237 528
mp 680 3238 751
mp 3186 3220 3239
mp 3158 3184 3240
= 357 956
imp 1406 3242
imp 954 3243
= 383 11
imp 1406 3245
imp 960 3246
all 3247
spec 972 57 973
spec 3248 836 3249
spec 3244 1266 3250
mp 952 3251 1020
mp 1403 3252 1457
subst 3142 3156 2820 3241 3253
mp 3141 3155 3254
subst 3089 3090 2972 3140 3255
spec 227 326 285
subst 3086 3087 2972 3256 3257
mp 3059 3085 3258
+ 675 1024
+ 674 1023
= 3261 1023
+ 682 1030
= 3263 1030
+ 686 1033
= 3265 2981
imp 3264 3266
imp 432 3267
+ 692 1038
= 3269 8
+ 696 1041
= 3271 463
imp 3270 3272
imp 432 3273
all 3274
+ 704 1048
= 3276 8
+ 708 1051
= 3278 247
imp 3277 3279
imp 468 3280
all 3281
all 3282
+ 473 2202
+ 3284 113
= 3285 8
+ 61 3284
+ 3287 493
= 3288 247
imp 3286 3289
imp 468 3290
all 3291
all 3292
all 3293
spec 509 674 522
spec 3294 1023 3295
spec 3283 57 3296
spec 3275 1023 3297
spec 3268 0 3298
mp 432 3299 528
+ 673 673
= 3301 673
+ 681 681
= 3303 681
+ 757 1089
= 3305 1089
imp 3304 3306
imp 680 3307
+ 691 691
= 3309 8
+ 764 1096
= 3311 463
imp 3310 3312
imp 680 3313
all 3314
+ 703 703
= 3316 8
+ 772 1105
= 3318 247
imp 3317 3319
imp 702 3320
all 3321
all 3322
+ 54 2202
+ 3324 716
= 3325 247
imp 2244 3326
imp 702 3327
all 3328
all 3329
all 3330
spec 732 673 745
spec 3331 673 3332
spec 3323 57 3333
spec 3315 673 3334
spec 3308 8 3335
mp 680 3336 751
+ 786 786
= 3338 786
imp 785 3339
imp 785 3340
= 3338 859
imp 791 3342
imp 785 3343
all 3344
= 3338 247
imp 791 3346
imp 864 3347
all 3348
all 3349
spec 2279 1 2280
spec 3350 1 3351
spec 3345 1 3352
spec 3341 20 3353
mp 785 3354 806
mp 785 3355 806
mp 3302 3337 3356
mp 3262 3300 3357
= 8 1226
+ 1226 0
= 2812 3360
imp 217 3361
imp 3359 3362
= 3068 11
imp 302 3364
imp 40 3365
all 3366
spec 224 0 285
spec 223 8 3368
spec 3367 675 3369
spec 3363 1024 3370
mp 810 3371 1258
mp 1148 3372 1215
subst 3062 3260 2973 3358 3373
mp 3058 3259 3374
subst 2814 2974 2816 3057 3375
subst 2814 2816 2804 2970 3376
mp 2810 2811 3377
intro 3378
mp 2771 2808 3379
+ 327 0
= 3381 113
imp 3382 95
all 3383
imp 3384 95
+ 358 0
= 3386 128
imp 3387 95
all 3388
imp 3389 95
+ 128 8
= 2779 3391
imp 3392 95
all 3393
imp 3394 95
imp 2750 3395
imp 3390 3396
+ 384 0
= 3398 237
imp 3399 95
all 3400
imp 3401 95
+ 2108 0
+ 237 8
= 3403 3404
imp 3405 95
all 3406
imp 3407 95
imp 109 3408
imp 3402 3409
all 3410
+ 2790 128
+ 3412 0
= 3413 113
imp 3414 95
all 3415
imp 3416 95
+ 3412 20
+ 3418 0
= 3419 136
imp 3420 95
all 3421
imp 3422 95
imp 109 3423
imp 3417 3424
all 3425
all 3426
spec 145 339 285
spec 3427 20 3428
spec 3411 160 3429
spec 3397 57 3430
= 339 20
= 3386 8
imp 3433 95
all 3434
imp 3435 95
imp 2118 3436
spec 111 339 285
spec 3437 20 3438
mp 3432 3439 285
mp 3385 3431 3440
mp 2743 3441 285
mp 2767 3380 3442
mp 2760 2761 3443
intro 3444
mp 2744 2754 3445
mp 289 2737 3446
intro 3447
mp 284 285 3448
= 11 113
imp 3450 95
all 3451
imp 3452 95
imp 3453 217
imp 122 3454
spec 203 8 285
spec 3455 0 3456
imp 208 95
spec 214 0 285
spec 213 8 3459
s 979
+ 3461 0
= 3462 979
imp 3463 95
all 3464
imp 3465 95
spec 173 1173 285
+ 20 9
+ 3468 0
= 3469 979
imp 3470 95
all 3471
imp 3472 95
= 3462 3468
imp 3474 95
all 3475
imp 3476 95
s 623
+ 3478 0
+ 113 160
= 3479 3480
imp 3481 95
all 3482
imp 3483 95
+ 3480 0
= 3485 8
imp 3486 95
all 3487
imp 3488 95
= 3479 8
imp 3490 95
all 3491
imp 3492 95
imp 3489 3493
imp 3484 3494
+ 1 128
s 3496
+ 3497 0
= 3498 20
imp 3499 95
all 3500
imp 3501 95
= 3498 8
imp 3503 95
all 3504
imp 3505 95
imp 109 3506
imp 3502 3507
all 3508
+ 8 177
s 1173
spec 126 3511 285
spec 3509 3510 3512
spec 3495 1173 3513
+ 3511 0
= 3515 3510
spec 3475 0 285
+ 3461 8
= 3518 0
= 0 3468
= 3468 0
+ 61 1265
+ 1024 3522
+ 61 1271
+ 1033 3524
= 3525 1900
imp 2182 3526
imp 680 3527
+ 61 1280
+ 1041 3529
= 3530 463
imp 2188 3531
imp 680 3532
all 3533
+ 61 1290
+ 1051 3535
= 3536 247
imp 2195 3537
imp 702 3538
all 3539
all 3540
+ 2206 716
= 3542 247
imp 2205 3543
imp 702 3544
all 3545
all 3546
all 3547
spec 732 1023 745
spec 3548 1265 3549
spec 3541 57 3550
spec 3534 1892 3551
spec 3528 0 3552
mp 680 3553 751
mp 2180 3554 2287
= 177 3522
= 9 0
= 3468 2290
imp 3557 3558
imp 2289 3559
= 160 0
= 3480 11
imp 3561 3562
imp 216 3563
all 3564
spec 2302 177 2303
spec 3565 1024 3566
spec 3560 3522 3567
mp 1148 3568 1215
+ 57 8
= 3570 0
+ 1266 675
+ 1265 674
= 3573 1265
+ 1271 682
= 3575 1271
+ 1274 686
= 3577 3524
imp 3576 3578
imp 680 3579
+ 1280 692
= 3581 8
+ 1283 696
= 3583 463
imp 3582 3584
imp 680 3585
all 3586
+ 1290 704
= 3588 8
+ 1293 708
= 3590 247
imp 3589 3591
imp 702 3592
all 3593
all 3594
spec 1665 674 1666
spec 3595 57 3596
spec 3587 1265 3597
spec 3580 0 3598
mp 680 3599 751
+ 1323 757
= 3601 1323
imp 1944 3602
imp 785 3603
+ 1330 764
= 3605 859
imp 1951 3606
imp 785 3607
all 3608
+ 1338 772
= 3610 247
imp 1960 3611
imp 864 3612
all 3613
all 3614
spec 1354 673 1355
spec 3615 1 3616
spec 3609 1264 3617
spec 3604 8 3618
mp 785 3619 806
mp 1942 3620 2009
mp 3574 3600 3621
= 3570 1407
imp 105 3623
imp 1405 3624
spec 1421 0 1422
spec 1420 1266 3626
spec 3625 675 3627
mp 1403 3628 1457
mp 810 3629 1258
subst 3571 3572 3522 3622 3630
spec 227 0 285
subst 3557 226 3522 3631 3632
mp 3556 3569 3633
subst 3521 3523 1893 3555 3634
refl 3510
law 3636
subst 3520 3510 1893 3635 3637
= 3511 2119
= 3461 2155
= 3518 2157
imp 105 3641
imp 3640 3642
= 3478 8
+ 3478 20
= 3645 11
imp 217 3646
imp 3644 3647
all 3648
= 3497 8
+ 3497 20
= 3651 11
imp 217 3652
imp 3650 3653
all 3654
all 3655
spec 224 3511 285
spec 3656 0 3657
spec 3649 2119 3658
spec 3643 675 3659
= 3461 0
+ 57 1173
+ 57 979
= 3663 0
+ 1266 1024
+ 1265 1023
= 3666 1892
+ 1271 1030
= 3668 1897
+ 1274 1033
= 3670 2121
imp 3669 3671
imp 785 3672
+ 1280 1038
= 3674 8
+ 1283 1041
= 3676 859
imp 3675 3677
imp 785 3678
all 3679
+ 1290 1048
= 3681 8
+ 1293 1051
= 3683 247
imp 3682 3684
imp 864 3685
all 3686
all 3687
spec 1312 1023 1313
spec 3688 1 3689
spec 3680 1892 3690
spec 3673 0 3691
mp 785 3692 806
+ 1323 1089
= 3694 1945
imp 1944 3695
imp 680 3696
+ 1330 1096
= 3698 463
imp 1951 3699
imp 680 3700
all 3701
+ 1338 1105
= 3703 247
imp 1960 3704
imp 702 3705
all 3706
all 3707
+ 1347 716
= 3709 247
imp 1346 3710
imp 702 3711
all 3712
all 3713
all 3714
spec 732 1264 745
spec 3715 673 3716
spec 3708 57 3717
spec 3702 1264 3718
spec 3697 8 3719
mp 680 3720 751
mp 1942 3721 2009
mp 3667 3693 3722
= 1173 1024
= 979 0
= 3663 1407
imp 3725 3726
imp 1405 3727
= 623 0
+ 57 623
= 3730 11
imp 3729 3731
imp 1411 3732
all 3733
spec 1421 1173 1422
spec 3734 1266 3735
spec 3728 1024 3736
mp 1403 3737 1457
+ 1468 1024
+ 1474 1033
= 3740 1033
imp 3264 3741
imp 785 3742
+ 1484 1041
= 3744 859
imp 3270 3745
imp 785 3746
all 3747
+ 1495 1051
= 3749 247
imp 3277 3750
imp 864 3751
all 3752
all 3753
+ 54 3284
+ 3755 493
= 3756 247
imp 3286 3757
imp 864 3758
all 3759
all 3760
all 3761
spec 895 674 896
spec 3762 1023 3763
spec 3754 1 3764
spec 3748 1023 3765
spec 3743 0 3766
mp 785 3767 806
mp 3262 3768 3357
+ 424 682
= 1 3770
+ 3770 0
= 979 3772
imp 217 3773
imp 3771 3774
= 623 11
imp 302 3776
imp 2422 3777
all 3778
= 979 11
imp 217 3780
imp 2422 3781
all 3782
all 3783
spec 224 1 285
spec 3784 8 3785
spec 3779 1468 3786
spec 3775 1024 3787
mp 1593 3788 2487
mp 1148 3789 1215
subst 3725 3739 1024 3769 3790
mp 3724 3738 3791
subst 3664 3665 2119 3723 3792
spec 227 1173 285
subst 3661 3662 2119 3793 3794
mp 3639 3660 3795
mp 810 3796 1258
subst 3519 2120 1893 2153 3797
subst 3519 1893 3510 3638 3798
mp 3516 3517 3799
intro 3800
mp 3477 3514 3801
= 3485 1173
imp 3803 95
all 3804
imp 3805 95
imp 196 3806
imp 2676 3807
= 135 1173
imp 3809 95
all 3810
imp 3811 95
imp 109 3812
imp 2686 3813
all 3814
= 2627 136
imp 3816 95
all 3817
imp 3818 95
imp 109 3819
imp 2697 3820
all 3821
all 3822
spec 145 8 285
spec 3823 1 3824
spec 3815 177 3825
spec 3808 8 3826
mp 2672 3827 2716
mp 208 3828 285
mp 3473 3802 3829
mp 3466 3467 3830
intro 3831
mp 3458 3460 3832
mp 109 3457 3833
= 2739 8
imp 3835 95
all 3836
imp 3837 95
imp 3838 95
imp 3839 3453
spec 214 8 285
spec 3840 0 3841
+ 357 8
s 3843
+ 3844 0
= 3845 3843
imp 3846 95
all 3847
imp 3848 95
+ 326 0
spec 173 3850 285
+ 327 113
+ 3852 160
+ 3853 0
= 3854 3843
imp 3855 95
all 3856
imp 3857 95
= 3845 3853
imp 3859 95
all 3860
imp 3861 95
s 2167
+ 3863 0
+ 358 128
+ 3865 2738
= 3864 3866
imp 3867 95
all 3868
imp 3869 95
+ 3866 0
= 3871 8
imp 3872 95
all 3873
imp 3874 95
= 3864 8
imp 3876 95
all 3877
imp 3878 95
imp 3875 3879
imp 3870 3880
+ 2790 113
s 3882
+ 3883 0
= 3884 20
imp 3885 95
all 3886
imp 3887 95
= 3884 8
imp 3889 95
all 3890
imp 3891 95
imp 109 3892
imp 3888 3893
all 3894
+ 339 20
+ 3896 9
s 3850
spec 126 3898 285
spec 3895 3897 3899
spec 3881 3850 3900
+ 3898 414
= 3902 3897
spec 3860 414 285
+ 3844 433
= 3905 0
= 0 3853
= 3853 0
+ 644 1623
+ 61 3909
+ 3910 2119
+ 3909 1892
= 3912 417
+ 415 1629
+ 3914 1897
= 3915 442
+ 61 3914
+ 3917 2121
= 3918 447
imp 3916 3919
imp 432 3920
+ 434 1638
+ 3922 1905
= 3923 8
+ 61 3922
+ 3925 2126
= 3926 463
imp 3924 3927
imp 432 3928
all 3929
+ 452 1648
+ 3931 1914
= 3932 8
+ 61 3931
+ 3934 2132
= 3935 247
imp 3933 3936
imp 468 3937
all 3938
all 3939
+ 487 57
+ 470 3941
+ 3942 113
= 3943 8
+ 61 3942
+ 3945 493
= 3946 247
imp 3944 3947
imp 468 3948
all 3949
all 3950
all 3951
spec 509 3909 522
spec 3952 1892 3953
spec 3940 57 3954
spec 3930 417 3955
spec 3921 0 3956
mp 432 3957 528
+ 1623 1264
= 3959 416
+ 1629 1270
= 3961 441
+ 61 1629
+ 3963 1945
= 3964 540
imp 3962 3965
imp 1361 3966
+ 1638 1279
= 3968 8
+ 61 1638
+ 3970 1952
= 3971 549
imp 3969 3972
imp 1361 3973
all 3974
+ 1648 1289
= 3976 8
+ 61 1648
+ 3978 1961
= 3979 247
imp 3977 3980
imp 1958 3981
all 3982
all 3983
+ 3941 113
= 3985 8
+ 61 3941
+ 3987 716
= 3988 247
imp 3986 3989
imp 1958 3990
all 3991
all 3992
all 3993
spec 1983 1623 1984
spec 3994 1264 3995
spec 3984 307 3996
spec 3975 416 3997
spec 3967 8 3998
mp 1361 3999 1399
+ 1711 1362
= 4001 609
imp 1361 4002
imp 432 4003
= 4001 463
imp 1367 4005
imp 432 4006
all 4007
= 4001 247
imp 1367 4009
imp 468 4010
all 4011
all 4012
+ 1711 493
= 4014 247
imp 1378 4015
imp 468 4016
all 4017
all 4018
all 4019
spec 509 57 522
spec 4020 57 4021
spec 4013 57 4022
spec 4008 307 4023
spec 4004 20 4024
mp 432 4025 528
mp 1361 4026 1399
mp 3960 4000 4027
mp 3913 3958 4028
= 9 2119
= 3896 3910
+ 644 3914
= 3852 4032
+ 4032 0
= 3853 4034
imp 3561 4035
imp 4033 4036
= 3865 8
= 3866 11
imp 2885 4039
imp 4038 4040
all 4041
+ 384 237
= 4043 8
+ 4043 20
= 4045 11
imp 217 4046
imp 4044 4047
all 4048
all 4049
spec 224 3896 285
spec 4050 9 4051
spec 4042 3910 4052
spec 4037 2119 4053
= 3852 0
+ 1893 836
+ 1892 835
= 4057 3909
+ 1897 842
= 4059 3914
+ 1900 846
= 4061 3917
imp 4060 4062
imp 432 4063
+ 1905 852
= 4065 8
+ 1908 856
= 4067 463
imp 4066 4068
imp 432 4069
all 4070
+ 1914 865
= 4072 8
+ 1917 869
= 4074 247
imp 4073 4075
imp 468 4076
all 4077
all 4078
spec 1934 835 1935
spec 4079 57 4080
spec 4071 3909 4081
spec 4064 0 4082
mp 432 4083 528
+ 1945 903
= 4085 3963
imp 1808 4086
imp 432 4087
+ 1952 909
= 4089 463
imp 1815 4090
imp 432 4091
all 4092
+ 1961 917
= 4094 247
imp 1823 4095
imp 468 4096
all 4097
all 4098
spec 2086 421 2087
spec 4099 57 4100
spec 4093 1623 4101
spec 4088 8 4102
mp 432 4103 528
mp 1806 4104 1864
mp 4058 4084 4105
= 3852 2015
imp 302 4107
imp 2097 4108
= 3865 11
imp 1875 4110
imp 2102 4111
all 4112
spec 2113 20 2114
spec 4113 1893 4114
spec 4109 836 4115
mp 2096 4116 2312
mp 952 4117 1020
subst 4055 4056 3910 4106 4118
mp 4031 4054 4119
= 1416 0
= 1416 1407
imp 217 4122
imp 1405 4123
= 1377 11
imp 302 4125
imp 1411 4126
all 4127
spec 1421 8 1422
spec 4128 1266 4129
spec 4124 1024 4130
mp 1403 4131 1457
mp 1148 4132 1215
subst 4121 3665 2119 3723 4133
spec 227 8 285
subst 3561 3570 2119 4134 4135
mp 4030 4120 4136
subst 3908 3911 418 4029 4137
refl 3897
law 4139
subst 3907 3897 418 4138 4140
+ 61 2971
+ 4142 838
+ 2971 837
= 4144 417
+ 2977 843
= 4146 442
+ 61 2977
+ 4148 847
= 4149 447
imp 4147 4150
imp 432 4151
+ 2986 853
= 4153 8
+ 61 2986
+ 4155 857
= 4156 463
imp 4154 4157
imp 432 4158
all 4159
+ 2996 866
= 4161 8
+ 61 2996
+ 4163 870
= 4164 247
imp 4162 4165
imp 468 4166
all 4167
all 4168
+ 61 3007
+ 4170 493
= 4171 247
imp 3009 4172
imp 468 4173
all 4174
all 4175
all 4176
spec 509 2971 522
spec 4177 837 4178
spec 4169 57 4179
spec 4160 417 4180
spec 4152 0 4181
mp 432 4182 528
+ 3024 904
= 4184 540
imp 1523 4185
imp 605 4186
+ 3029 910
= 4188 549
imp 1529 4189
imp 605 4190
all 4191
+ 3035 918
= 4193 247
imp 1537 4194
imp 916 4195
all 4196
all 4197
+ 3042 926
= 4199 247
imp 1546 4200
imp 916 4201
all 4202
all 4203
all 4204
spec 941 416 942
spec 4205 673 4206
spec 4198 307 4207
spec 4192 416 4208
spec 4187 8 4209
mp 605 4210 638
mp 1521 4211 1590
mp 4145 4183 4212
= 414 838
= 3898 4142
+ 644 2977
= 3844 4216
+ 4216 0
= 3905 4218
imp 1022 4219
imp 4217 4220
= 3863 8
= 451 0
+ 3863 451
= 4224 11
imp 4223 4225
imp 4222 4226
all 4227
= 3883 8
+ 3883 20
= 4230 11
imp 217 4231
imp 4229 4232
all 4233
all 4234
spec 224 3898 285
spec 4235 414 4236
spec 4228 4142 4237
spec 4221 838 4238
= 3844 0
+ 57 3850
+ 57 3843
= 4242 0
+ 61 2819
+ 1266 4244
+ 61 2824
+ 1274 4246
= 4247 4148
imp 3094 4248
imp 680 4249
+ 61 2834
+ 1283 4251
= 4252 463
imp 3100 4253
imp 680 4254
all 4255
+ 61 2843
+ 1293 4257
= 4258 247
imp 3107 4259
imp 702 4260
all 4261
all 4262
spec 1665 2819 1666
spec 4263 57 4264
spec 4256 2971 4265
spec 4250 0 4266
mp 680 4267 751
mp 3092 4268 3139
= 3850 4244
= 3843 0
= 4242 1407
imp 4271 4272
imp 1405 4273
= 2167 0
+ 57 2167
= 4276 11
imp 4275 4277
imp 1411 4278
all 4279
spec 1421 3850 1422
spec 4280 1266 4281
spec 4274 4244 4282
mp 1403 4283 1457
+ 2820 675
+ 2819 674
= 4286 2819
+ 2824 682
= 4288 2824
+ 2828 686
= 4290 4246
imp 4289 4291
imp 680 4292
+ 2834 692
= 4294 8
+ 2837 696
= 4296 463
imp 4295 4297
imp 680 4298
all 4299
+ 2843 704
= 4301 8
+ 2846 708
= 4303 247
imp 4302 4304
imp 702 4305
all 4306
all 4307
+ 473 3941
+ 4309 113
= 4310 8
+ 54 4309
+ 4312 716
= 4313 247
imp 4311 4314
imp 702 4315
all 4316
all 4317
all 4318
spec 732 2819 745
spec 4319 674 4320
spec 4308 57 4321
spec 4300 2819 4322
spec 4293 0 4323
mp 680 4324 751
+ 1623 673
= 4326 1623
+ 1629 681
= 4328 1629
+ 2858 757
= 4330 2858
imp 4329 4331
imp 785 4332
+ 1638 691
= 4334 8
+ 2864 764
= 4336 859
imp 4335 4337
imp 785 4338
all 4339
+ 1648 703
= 4341 8
+ 2870 772
= 4343 247
imp 4342 4344
imp 864 4345
all 4346
all 4347
+ 54 3941
+ 4349 493
= 4350 247
imp 3986 4351
imp 864 4352
all 4353
all 4354
all 4355
spec 895 1623 896
spec 4356 673 4357
spec 4348 1 4358
spec 4340 1623 4359
spec 4333 8 4360
mp 785 4361 806
+ 1711 786
= 4363 1711
imp 432 4364
imp 432 4365
= 4363 463
imp 1849 4367
imp 432 4368
all 4369
= 4363 247
imp 1849 4371
imp 468 4372
all 4373
all 4374
spec 4020 1 4021
spec 4375 57 4376
spec 4370 57 4377
spec 4366 20 4378
mp 432 4379 528
mp 432 4380 528
mp 4327 4362 4381
mp 4287 4325 4382
+ 424 2824
= 357 4384
+ 4384 0
= 3843 4386
imp 105 4387
imp 4385 4388
= 2790 8
+ 2790 20
= 4391 11
imp 217 4392
imp 4390 4393
all 4394
all 4395
spec 224 326 285
spec 4396 0 4397
spec 2171 2820 4398
spec 4389 675 4399
mp 3141 4400 3254
mp 810 4401 1258
subst 4271 4285 4244 4383 4402
mp 4270 4284 4403
subst 4243 4245 4142 4269 4404
spec 227 3850 285
subst 4240 4241 4142 4405 4406
mp 4215 4239 4407
mp 4214 4408 1217
subst 3906 4143 418 4213 4409
subst 3906 418 3897 4141 4410
mp 3903 3904 4411
intro 4412
mp 3862 3901 4413
+ 3852 0
= 4415 357
imp 4416 95
all 4417
imp 4418 95
+ 3865 0
= 4420 383
imp 4421 95
all 4422
imp 4423 95
+ 383 8
= 3871 4425
imp 4426 95
all 4427
imp 4428 95
imp 3838 4429
imp 4424 4430
+ 4043 0
= 4432 2790
imp 4433 95
all 4434
imp 4435 95
+ 4045 0
+ 2790 8
= 4437 4438
imp 4439 95
all 4440
imp 4441 95
imp 109 4442
imp 4436 4443
all 4444
+ 3412 236
+ 4446 0
= 4447 113
imp 4448 95
all 4449
imp 4450 95
+ 4446 20
+ 4452 0
= 4453 136
imp 4454 95
all 4455
imp 4456 95
imp 109 4457
imp 4451 4458
all 4459
all 4460
spec 145 3896 285
spec 4461 326 4462
spec 4445 9 4463
spec 4431 0 4464
= 4420 3391
imp 4466 95
all 4467
imp 4468 95
imp 297 4469
imp 3390 4470
spec 3411 20 3429
spec 4471 57 4472
mp 3385 4473 3440
spec 2656 57 2657
mp 282 4475 285
mp 293 4474 4476
mp 4419 4465 4477
mp 196 4478 285
mp 3858 4414 4479
mp 3849 3851 4480
intro 4481
mp 212 3842 4482
mp 188 3834 4483
intro 4484
mp 283 3449 4485
intro 4486
intro 4487
intro 4488
gen 4489
gen 4490
gen 4491
intro 4492
* 237 8
+ 4494 128
* 236 4495
= 4496 0
* 266 0
+ 4498 268
* 236 237
* 4500 8
* 236 128
+ 4501 4502
= 4503 0
+ 76 268
+ 149 4502
+ 149 0
= 4506 4507
refl 4505
law 4509
subst 4508 268 8 285 4510
+ 70 4502
= 4503 4512
refl 4499
law 4514
subst 4513 266 20 285 4515
subst 4504 4505 247 4511 4516
* 128 237
* 0 4518
* 113 237
+ 4519 4520
= 0 4503
+ 4519 268
* 237 236
* 8 4524
+ 4525 4502
+ 4525 0
= 4526 4527
* 0 236
= 242 4529
spec 72 237 285
spec 4530 113 4531
refl 4523
law 4533
subst 4528 268 4520 4532 4534
+ 0 4502
= 4503 4536
= 4501 0
* 4518 0
* 4524 8
= 4540 0
* 0 237
* 128 4542
* 8 236
* 237 4544
= 4545 0
* 0 128
* 4547 237
* 8 237
* 4549 0
* 8 244
= 4550 4551
spec 92 0 285
spec 91 128 4553
spec 4552 237 4554
* 270 237
* 4494 236
= 4557 4529
= 244 4542
spec 72 128 285
spec 4559 0 4560
refl 4556
law 4562
subst 4558 270 4547 4561 4563
= 0 4557
* 4494 0
* 237 65
= 4566 4567
* 236 8
* 4569 0
* 236 65
= 4570 4571
all 4572
spec 92 128 285
spec 4573 0 4574
spec 4568 237 4575
subst 4565 4556 4543 4576 4563
subst 4546 4556 4548 4564 4577
subst 4546 4548 4519 4555 4578
* 128 244
* 237 4569
= 4581 244
spec 4530 0 4531
refl 4580
law 4584
subst 4582 244 4542 4583 4585
* 4524 0
* 237 242
= 4587 4588
spec 4573 237 4574
spec 4589 0 4590
subst 4541 4580 4543 4586 4591
subst 4541 4543 4519 4579 4592
= 4501 70
spec 4530 128 4531
refl 4498
law 4596
subst 4594 266 4518 4595 4597
subst 4538 4539 4519 4593 4598
subst 4537 4498 4519 4599 4515
subst 4504 4523 4521 4535 4600
subst 4522 4499 4521 4601 4515
+ 4547 113
* 237 4603
+ 4549 128
* 236 4605
= 4606 0
* 237 4547
+ 4608 268
* 236 4549
+ 4610 4502
= 4611 0
= 4611 4536
= 4610 0
* 0 266
* 8 4500
= 4616 65
refl 4615
law 4618
subst 4617 266 4518 4595 4619
* 4542 128
* 4544 0
* 8 242
= 4622 4623
spec 91 237 4553
spec 4624 128 4625
* 244 128
* 4569 237
= 4628 4542
refl 4627
law 4630
subst 4629 244 4542 4583 4631
= 0 4628
v n7
* 4634 8
* 4635 0
* 4634 65
= 4636 4637
all 4638
spec 92 237 285
spec 4639 0 4640
spec 4572 128 4641
subst 4633 4627 4608 4642 4631
subst 4614 4627 4621 4632 4643
subst 4614 4621 4615 4626 4644
subst 4614 4615 4519 4620 4645
refl 4609
law 4647
subst 4613 4608 4519 4646 4648
subst 4612 4523 4521 4535 4649
+ 4549 0
* 236 4651
+ 4610 242
= 4652 4653
* 4634 11
* 4634 0
+ 4635 4656
= 4655 4657
all 4658
spec 80 237 285
spec 4659 4547 4660
spec 4654 113 4661
subst 4607 4609 4521 4650 4662
= 4496 242
+ 0 128
= 4495 4665
refl 271
law 4667
subst 4666 270 4547 4561 4668
refl 272
law 4670
subst 4664 271 4603 4669 4671
subst 4497 4604 4521 4663 4672
subst 4497 4521 4499 4602 4673
subst 4497 4499 247 4517 4674
intro 4675
intro 4676
gen 4677
gen 4678
gen 4679
gen 4680
gen 4681
gen 4682
mp 281 4493 4683
intro 4684
* 128 113
= 4686 0
* 8 20
* 20 113
= 4689 76
refl 4688
law 4691
subst 4690 20 0 285 4692
* 0 113
= 4686 4694
refl 258
law 4696
subst 4695 113 8 285 4697
subst 4687 4688 65 4693 4698
intro 4699
intro 4700
gen 4701
gen 4702
gen 4703
gen 4704
mp 265 4685 4705
intro 4706
+ 4635 237
+ 4569 128
+ 4708 4709
= 4710 0
* 238 0
+ 4712 240
+ 4634 236
* 4714 8
+ 237 128
+ 4715 4716
= 4717 0
+ 76 240
+ 149 4716
= 4720 4507
refl 4719
law 4722
subst 4721 240 8 285 4723
+ 70 4716
= 4717 4725
refl 4713
law 4727
subst 4726 238 20 285 4728
subst 4718 4719 247 4724 4729
+ 113 128
+ 4529 4731
+ 4542 4732
= 0 4717
+ 4542 4529
+ 4735 4731
* 8 4634
+ 4544 4737
+ 4738 0
+ 4737 0
+ 4544 4740
= 4739 4741
* 20 4634
+ 4743 8
+ 4744 0
+ 4743 11
= 4745 4746
all 4747
spec 26 4542 285
spec 4748 4529 4749
spec 4742 4731 4750
+ 4735 240
+ 4738 4716
= 4753 4739
+ 0 237
= 2622 4755
spec 18 128 285
spec 4756 113 4757
refl 4752
law 4759
subst 4754 240 4731 4758 4760
+ 0 4716
= 4717 4762
= 4715 0
+ 237 236
* 4765 0
+ 236 4634
* 4767 8
= 4768 0
+ 244 242
+ 4569 4635
= 4771 0
+ 4542 242
+ 4544 4635
+ 4544 0
= 4774 4775
* 0 4634
= 4656 4777
spec 72 236 285
spec 4778 0 4779
refl 4773
law 4781
subst 4776 242 4529 4780 4782
+ 0 4635
= 4771 4784
refl 4770
law 4786
subst 4785 244 4542 4583 4787
subst 4772 4773 4735 4783 4788
* 4767 0
+ 242 4656
= 4790 4791
+ 4634 8
* 4793 0
+ 4656 65
= 4794 4795
all 4796
spec 86 237 285
spec 4797 236 4798
spec 4792 0 4799
subst 4769 4770 4735 4789 4800
= 4715 70
+ 4634 0
+ 0 4634
= 4803 4804
spec 18 236 285
spec 4805 237 4806
refl 4712
law 4808
subst 4802 238 4765 4807 4809
subst 4764 4766 4735 4801 4810
subst 4763 4712 4735 4811 4728
subst 4718 4752 4736 4761 4812
subst 4718 4736 4733 4751 4813
subst 4734 4713 4733 4814 4728
+ 4529 128
+ 4542 113
+ 4816 4817
+ 4737 237
+ 4544 128
+ 4819 4820
= 4821 0
+ 4542 4731
+ 4529 4823
+ 4737 4775
= 4825 4741
v n8
* 20 4827
+ 4828 11
+ 4828 0
+ 8 4830
= 4829 4831
all 4832
spec 37 4529 285
spec 4833 4542 4834
spec 4826 4731 4835
+ 128 4817
+ 4529 4837
+ 237 4820
+ 4737 4839
= 4840 4740
= 4839 0
+ 4542 240
+ 4544 4716
= 4844 4775
refl 4843
law 4846
subst 4845 240 4731 4758 4847
+ 237 4775
+ 4544 2622
= 4849 4850
+ 236 11
+ 8 2636
= 4852 4853
all 4854
spec 37 128 285
spec 4855 4542 4856
spec 4851 113 4857
subst 4842 4843 4823 4848 4858
refl 4838
law 4860
subst 4841 4837 4823 4859 4861
+ 4819 0
+ 4737 2622
= 4863 4864
+ 4828 8
+ 4866 0
= 4867 4829
all 4868
spec 26 4529 285
spec 4869 128 4870
spec 4865 4817 4871
subst 4822 4838 4824 4862 4872
subst 4822 4824 4733 4836 4873
+ 4816 245
+ 4819 4709
= 4876 4863
= 4709 4665
refl 245
law 4879
subst 4878 244 4542 4583 4880
refl 4875
law 4882
subst 4877 245 4817 4881 4883
+ 0 4709
= 4710 4885
= 4708 4755
refl 243
law 4888
subst 4887 242 4529 4780 4889
refl 246
law 4891
subst 4886 243 4816 4890 4892
subst 4711 4875 4818 4884 4893
subst 4711 4818 4733 4874 4894
subst 4711 4733 4713 4815 4895
subst 4711 4713 247 4730 4896
intro 4897
intro 4898
gen 4899
gen 4900
gen 4901
gen 4902
gen 4903
gen 4904
gen 4905
mp 257 4707 4906
intro 4907
+ 437 8
= 0 4909
= 4909 0
spec 6 0 285
= 4909 16
refl 230
law 4914
subst 4913 229 1 1189 4915
subst 4911 5 0 4912 4916
subst 4910 230 0 4917 4915
subst 217 0 230 4918 285
intro 4919
gen 4920
gen 4921
gen 4922
mp 235 4908 4923
intro 4924
+ 0 57
spec 18 0 285
spec 17 57 4927
= 0 338
= 338 0
s 2
s 1179
= 4932 177
refl 4931
law 4934
subst 4933 2 0 1230 4935
addS 0 1
law 4937
subst 4930 4931 177 4936 4938
refl 4926
law 4940
subst 4929 4926 177 4939 4941
subst 3557 4926 226 4928 4942
gen 4943
mp 228 4925 4944
intro 4945
= 240 0
= 3068 28
refl 2812
law 4949
subst 4948 20 0 285 4950
+ 0 113
= 240 4952
refl 218
law 4954
subst 4953 113 8 285 4955
subst 4947 2812 11 4951 4956
intro 4957
intro 4958
gen 4959
gen 4960
gen 4961
gen 4962
mp 225 4946 4963
intro 4964
imp 188 95
spec 210 0 285
spec 209 8 4967
mp 4966 4968 285
mp 196 285 4969
intro 4970
dne 4971
intro 4972
gen 4973
gen 4974
mp 215 4965 4975
intro 4976
imp 2722 95
spec 199 0 285
spec 198 8 4979
imp 122 95
imp 4981 3453
spec 190 8 285
spec 4982 0 4983
mp 184 4984 285
mp 188 4980 4985
spec 2713 0 2714
refl 0
law 4988
subst 2722 0 8 285 4989
mp 105 4987 4990
mp 109 285 4991
intro 4992
mp 4978 4986 4993
intro 4994
gen 4995
gen 4996
mp 211 4977 4997
intro 4998
= 161 20
imp 5000 95
all 5001
imp 5002 95
spec 173 8 285
= 2739 20
imp 5005 95
all 5006
imp 5007 95
imp 109 3838
imp 5008 5009
= 2746 20
imp 5011 95
all 5012
imp 5013 95
imp 109 2750
imp 5014 5015
all 5016
spec 126 9 285
spec 5017 0 5018
spec 5010 8 5019
imp 217 95
imp 5021 3838
imp 122 5022
spec 199 8 285
spec 5023 0 5024
mp 109 5025 285
mp 192 5026 285
mp 196 5020 5027
mp 188 5028 285
mp 5003 5004 5029
intro 5030
dne 5031
intro 5032
intro 5033
gen 5034
gen 5035
mp 204 4999 5036
intro 5037
spec 182 0 285
mp 176 5039 285
= 2746 113
imp 5041 95
all 5042
imp 5043 95
spec 5042 0 285
+ 2745 8
= 5046 0
= 0 113
= 0 134
refl 136
law 5050
subst 5049 136 20 285 5051
refl 20
law 5053
subst 5048 20 136 5052 5054
= 5046 129
subst 2725 8 177 285 2727
+ 57 4952
+ 113 177
+ 128 9
= 0 5060
= 5060 0
+ 113 226
+ 128 3570
= 5064 0
+ 57 114
+ 57 3391
= 5067 226
= 129 4665
spec 18 113 285
spec 5069 0 5070
refl 5066
law 5072
subst 5068 114 4952 5071 5073
+ 128 226
+ 57 129
= 5075 5076
+ 237 11
+ 8 2622
= 5078 5079
all 5080
spec 37 113 285
spec 5081 57 5082
spec 5077 0 5083
subst 5065 5066 5058 5074 5084
= 5060 129
refl 5059
law 5087
subst 5086 177 226 4943 5088
subst 5062 5063 5058 5085 5089
subst 5061 5059 5058 5090 5088
+ 1377 0
+ 2953 8
= 5093 0
+ 2953 0
= 5095 5076
+ 3570 0
+ 57 11
= 5097 5098
all 5099
spec 26 57 285
spec 5100 113 5101
spec 5096 0 5102
subst 5094 5066 5058 5074 5103
= 5046 16
spec 5069 57 5070
= 0 383
+ 113 1
s 5108
+ 128 1
s 5110
= 5111 177
add0 113
law 5113
refl 5109
law 5115
subst 5112 5108 113 5114 5116
addS 113 1
law 5118
subst 3146 5109 2738 5117 5119
refl 357
law 5121
subst 5107 357 2738 5120 5122
subst 2889 357 1377 5106 5123
refl 2739
law 5125
subst 5105 2738 1377 5124 5126
subst 5047 5092 5058 5104 5127
subst 5047 5058 5059 5091 5128
subst 5056 177 8 5057 5129
subst 5047 136 20 5055 5130
mp 5005 5045 5131
intro 5132
mp 5044 285 5133
intro 5134
gen 5135
mp 180 5040 5136
intro 5137
dne 5138
mp 5008 285 5139
intro 5140
= 113 114
subst 2722 0 1 285 4989
= 0 5108
refl 989
law 5145
subst 5144 989 20 991 5146
subst 5142 1 0 5143 5147
subst 302 28 8 285 5148
mp 40 285 5149
intro 5150
dne 5151
mp 5008 285 5152
intro 5153
mp 176 5141 5154
intro 5155
dne 5156
mp 5008 285 5157
intro 5158
gen 5159
mp 108 285 5160
intro 5161
dne 5162
intro 5163
intro 5164
gen 5165
gen 5166
mp 200 5038 5167
intro 5168
= 11 160
imp 5170 95
all 5171
imp 5172 95
imp 212 5173
all 5174
imp 190 5175
all 5176
imp 103 95
= 11 1
imp 5179 95
all 5180
imp 5181 95
imp 5178 5182
all 5183
ind 190
spec 103 0 285
mp 103 285 5186
intro 5187
dne 5188
intro 5189
gen 5190
mp 5184 5185 5191
= 28 2738
imp 5193 95
all 5194
imp 5195 95
= 11 2745
imp 5197 95
all 5198
imp 5199 95
spec 167 0 285
spec 166 20 5201
imp 297 95
imp 5203 301
spec 5204 0 285
= 2746 9
imp 5206 95
all 5207
imp 5208 95
imp 297 5209
spec 167 20 285
spec 5210 0 5211
mp 122 5212 285
subst 2750 177 8 5057 5213
mp 5008 285 5214
intro 5215
mp 4981 5205 5216
mp 3453 5202 5217
subst 5200 177 8 5057 5218
mp 5196 285 5219
intro 5220
gen 5221
mp 180 5040 5222
intro 5223
dne 5224
mp 5173 285 5225
intro 5226
= 11 2738
imp 5228 95
all 5229
imp 5230 95
spec 103 9 285
subst 5231 1 0 5143 5232
mp 5173 285 5233
intro 5234
mp 176 5227 5235
intro 5236
dne 5237
intro 5238
gen 5239
intro 5240
gen 5241
mp 5177 5192 5242
mp 191 5169 5243
intro 5244
= 177 1
imp 5246 95
= 9 177
imp 5248 95
all 5249
imp 5250 95
imp 5247 5251
imp 182 5252
all 5253
imp 2418 95
= 1 177
imp 5256 95
all 5257
imp 5258 95
imp 5255 5259
ind 182
mp 2418 285 2437
intro 5262
dne 5263
intro 5264
mp 5260 5261 5265
= 177 177
spec 5249 0 285
refl 177
law 5269
mp 5267 5268 5270
intro 5271
intro 5272
intro 5273
gen 5274
mp 5254 5266 5275
mp 183 5245 5276
intro 5277
nz 0
law 5279
= 3510 1179
+ 0 9
= 5282 2
= 9 1
imp 5283 5284
+ 0 160
= 5286 16
= 160 8
imp 5287 5288
all 5289
spec 49 177 285
spec 5290 1 5291
spec 5285 8 5292
+ 160 8
= 5294 0
= 0 989
refl 1179
law 5297
subst 5296 1179 8 1181 5298
subst 5295 8 1179 5299 285
+ 57 16
= 0 5294
+ 1416 8
= 5303 0
+ 57 21
= 5305 226
= 28 45
spec 18 8 285
spec 5307 0 5308
refl 5098
law 5310
subst 5306 11 16 5309 5311
+ 1416 0
+ 57 28
= 5313 5314
spec 5100 8 5101
spec 5315 0 5316
subst 5304 5098 5301 5312 5317
= 5294 16
spec 5307 57 5308
= 0 326
s 989
= 5322 177
refl 4932
law 5324
subst 5323 1179 8 1181 5325
addS 8 1
law 5327
subst 2177 4932 9 5326 5328
refl 338
law 5330
subst 5321 338 9 5329 5331
subst 3561 338 3570 5320 5332
refl 10
law 5334
subst 5319 9 3570 5333 5335
subst 5295 5097 5301 5318 5336
subst 5302 10 5301 5337 5335
+ 8 226
+ 20 3570
= 5340 0
+ 20 226
= 5342 5314
+ 113 11
+ 8 114
= 5344 5345
all 5346
spec 37 8 285
spec 5347 57 5348
spec 5343 0 5349
subst 5341 5098 5301 5312 5350
= 3468 28
subst 5352 177 226 4943 3637
subst 3521 5339 5301 5351 5353
subst 3521 5301 10 5338 5354
subst 3521 10 1179 5300 5355
mp 5281 5293 5356
mp 5246 5280 5357
mp 95 285 5358
intro 5359
gen 5360
mp 171 285 5361
intro 5362
dne 5363
intro 5364
gen 5365
mp 174 5278 5366
intro 5367
= 2739 160
imp 5369 95
all 5370
imp 5371 95
spec 5370 0 285
+ 2738 8
= 5374 177
= 0 136
refl 28
law 5377
subst 5376 28 8 285 5378
subst 2725 8 28 5379 2727
= 5374 0
+ 57 45
s 28
s 136
= 0 5384
= 5384 0
+ 45 57
+ 8 113
+ 5388 57
= 5389 0
+ 0 1416
= 5339 5098
spec 37 0 285
spec 36 57 5393
spec 5392 20 5394
+ 0 326
+ 8 357
= 5397 11
= 114 4952
spec 18 20 285
spec 5399 57 5400
refl 5396
law 5402
subst 5398 326 1416 5401 5403
+ 5388 0
= 5405 5345
spec 26 0 285
spec 25 20 5407
spec 5406 57 5408
subst 5390 5396 5391 5404 5409
subst 5390 5391 5382 5395 5410
s 45
= 0 5389
+ 45 1
s 5414
+ 5388 1
s 5416
= 5417 177
add0 45
law 5419
refl 5415
law 5421
subst 5418 5414 45 5420 5422
addS 45 1
law 5424
subst 5390 5415 5412 5423 5425
refl 5387
law 5427
subst 5413 5387 5412 5426 5428
= 5384 177
spec 5399 0 5400
refl 5383
law 5432
subst 5430 28 45 5431 5433
subst 5386 5412 5387 5429 5434
subst 5386 5387 5382 5411 5435
subst 5385 5383 5382 5436 5433
+ 1377 8
= 5438 0
+ 57 136
= 5440 226
refl 5314
law 5442
subst 5441 28 45 5431 5443
= 5092 5066
spec 5100 20 5101
spec 5445 0 5446
subst 5439 5314 5382 5444 5447
= 5374 16
= 0 357
= 5109 177
refl 5322
law 5452
subst 5451 989 20 991 5453
addS 20 1
law 5455
subst 3142 5322 160 5454 5456
refl 326
law 5458
subst 5450 326 160 5457 5459
subst 2885 326 1416 5401 5460
refl 161
law 5462
subst 5449 160 1416 5461 5463
subst 5381 5313 5382 5448 5464
subst 5381 5382 5383 5437 5465
subst 5375 28 8 5380 5466
mp 162 5373 5467
intro 5468
mp 5372 285 5469
intro 5470
gen 5471
mp 108 285 5472
intro 5473
dne 5474
intro 5475
gen 5476
gen 5477
mp 168 5368 5478
intro 5479
+ 268 0
= 5481 147
imp 5482 95
all 5483
imp 5484 95
+ 4502 0
= 5486 268
imp 5487 95
all 5488
imp 5489 95
* 8 113
+ 5491 270
+ 268 5492
= 5493 147
spec 5488 5492 285
* 20 128
+ 5496 70
+ 4502 5497
= 5498 4694
= 0 237
= 0 2641
refl 3404
law 5502
subst 5501 3404 128 285 5503
refl 128
law 5505
subst 5500 128 3404 5504 5506
* 2641 8
+ 5496 5508
+ 4502 5509
* 2641 0
= 5510 5511
= 0 3391
refl 114
law 5514
subst 5513 114 20 285 5515
subst 5048 20 114 5516 5054
= 5510 0
+ 5491 4520
+ 4542 5519
+ 70 5520
* 3404 114
* 2641 3391
= 0 5523
= 5523 0
+ 8 237
* 5526 4952
+ 20 236
+ 8 128
* 5528 5529
= 5530 0
+ 70 5491
+ 4542 4520
+ 5532 5533
+ 4688 5496
* 128 236
+ 4544 5536
+ 5535 5537
= 5538 0
+ 5491 5533
+ 70 5540
+ 5496 5537
+ 4688 5542
+ 4688 0
= 5543 5544
+ 5496 4775
+ 5496 0
+ 4544 5547
= 5546 5548
+ 4520 11
+ 4520 0
+ 8 5551
= 5550 5552
all 5553
spec 37 5491 285
spec 5554 4542 5555
spec 5549 4520 5556
refl 5541
law 5558
subst 5545 5540 5520 5557 5559
+ 5535 0
+ 4688 5547
= 5561 5562
+ 4689 8
+ 5564 0
+ 4689 11
= 5565 5566
all 5567
spec 26 70 285
spec 5568 5491 5569
spec 5563 5533 5570
subst 5539 5541 5521 5560 5571
* 8 4952
* 237 4952
+ 5573 5574
* 20 5529
* 236 5529
+ 5576 5577
= 5578 0
+ 5532 5574
+ 5535 5577
= 5581 5561
= 5577 0
+ 244 268
+ 4569 4502
= 5585 0
+ 4542 268
+ 4544 4502
= 5588 4775
refl 5587
law 5590
subst 5589 268 4520 4532 5591
= 5585 4536
refl 5584
law 5594
subst 5593 244 4542 4583 5595
subst 5586 5587 5533 5592 5596
* 236 11
+ 4569 242
= 5598 5599
spec 4659 0 4660
spec 5600 113 5601
subst 5583 5584 5533 5597 5602
refl 5580
law 5604
subst 5582 5574 5533 5603 5605
+ 0 5577
= 5578 5607
= 5576 0
+ 65 5491
+ 75 5496
+ 0 5496
= 5611 5612
spec 1219 0 1220
refl 5610
law 5615
subst 5613 65 70 5614 5616
* 113 11
* 113 0
+ 149 5619
= 5618 5620
all 5621
spec 80 8 285
spec 5622 0 5623
spec 78 113 5624
subst 5609 5610 5532 5617 5625
refl 5575
law 5627
subst 5608 5573 5532 5626 5628
subst 5579 5580 5534 5606 5629
* 5528 0
+ 76 242
= 5631 5632
* 136 0
+ 5619 65
= 5634 5635
all 5636
spec 86 8 285
spec 5637 237 5638
spec 5633 4952 5639
subst 5531 5575 5534 5630 5640
subst 5531 5534 5521 5572 5641
* 5526 114
* 5528 3391
= 5644 5631
refl 5643
law 5646
subst 5645 114 4952 5071 5647
* 0 3391
= 5523 5649
+ 0 236
= 2636 5651
spec 18 237 285
spec 5652 8 5653
refl 5522
law 5655
subst 5650 3404 5526 5654 5656
subst 5525 5643 5527 5648 5657
subst 5525 5527 5521 5642 5658
subst 5524 5522 5521 5659 5656
+ 4542 5491
+ 70 5661
+ 4520 5662
+ 4544 5496
+ 4688 5664
+ 5536 5665
= 5666 0
+ 4520 5661
+ 70 5668
+ 5536 5664
+ 4688 5670
= 5671 5544
= 5670 0
+ 4520 5491
+ 4542 5674
+ 5536 5496
+ 4544 5676
= 5677 4775
+ 5536 0
+ 0 5536
= 5679 5680
spec 18 4520 285
spec 5681 5491 5682
refl 5675
law 5684
subst 5678 5674 5519 5683 5685
+ 5536 4775
+ 4544 5679
= 5687 5688
* 237 4634
+ 5690 11
+ 5690 0
+ 8 5692
= 5691 5693
all 5694
spec 37 4520 285
spec 5695 4542 5696
spec 5689 5491 5697
subst 5673 5675 5520 5686 5698
refl 5669
law 5700
subst 5672 5668 5520 5699 5701
+ 5536 5544
+ 4688 5679
= 5703 5704
spec 5695 70 5696
spec 5705 5661 5706
subst 5667 5669 5521 5702 5707
* 3404 0
+ 5491 5709
+ 4520 5710
+ 5536 5509
= 5712 5679
= 5509 0
+ 70 4542
+ 5491 5715
+ 4688 4544
+ 5496 5717
= 5718 0
+ 5491 4542
+ 70 5720
+ 5496 4544
+ 4688 5722
= 5723 5544
= 5547 5612
spec 18 5491 285
spec 5725 4542 5726
refl 5721
law 5728
subst 5724 5720 5661 5727 5729
+ 5496 5544
= 5731 5562
spec 5554 70 5555
spec 5732 4542 5733
subst 5719 5721 5662 5730 5734
= 5509 5547
= 5508 0
* 5526 0
* 5528 8
= 5739 0
+ 65 244
+ 75 4569
= 5742 0
+ 70 244
+ 4688 4569
= 5745 5544
refl 5744
law 5747
subst 5746 244 4542 4583 5748
+ 0 4569
= 5742 5750
refl 5741
law 5752
subst 5751 65 70 5614 5753
subst 5743 5744 5715 5749 5754
spec 5633 0 5639
subst 5740 5741 5715 5755 5756
= 5508 70
refl 5709
law 5759
subst 5758 3404 5526 5654 5760
subst 5737 5738 5715 5757 5761
refl 5710
law 5763
subst 5736 5709 5715 5762 5764
subst 5714 5716 5662 5735 5765
refl 5711
law 5767
subst 5713 5710 5662 5766 5768
+ 0 5509
= 5510 5770
+ 268 5710
refl 5772
law 5773
subst 5771 268 4520 4532 5774
subst 5518 5711 5663 5769 5775
subst 5518 5663 5521 5708 5776
subst 5518 5521 5522 5660 5777
subst 5512 114 20 5517 5778
subst 5499 3404 128 5507 5779
mp 5494 5495 5780
intro 5781
mp 5490 285 5782
intro 5783
gen 5784
mp 117 285 5785
intro 5786
dne 5787
mp 5485 285 5788
intro 5789
gen 5790
mp 132 285 5791
intro 5792
dne 5793
intro 5794
intro 5795
gen 5796
gen 5797
gen 5798
gen 5799
mp 159 5480 5800
intro 5801
+ 237 113
+ 5803 0
= 5804 134
imp 5805 95
all 5806
imp 5807 95
+ 236 128
+ 5809 0
= 5810 5803
imp 5811 95
all 5812
imp 5813 95
+ 5803 11
= 5815 134
spec 5812 11 285
+ 5809 21
= 5818 4952
= 5818 2642
= 5818 0
+ 113 237
+ 8 5822
+ 0 5823
+ 3404 114
+ 2641 3391
= 0 5826
= 5826 0
+ 5526 4952
+ 5528 5529
= 5830 0
+ 0 5822
+ 8 5832
spec 5347 0 5348
spec 35 5822 5834
+ 237 4952
+ 8 5836
+ 236 5529
+ 20 5838
= 5839 28
= 5838 0
+ 0 5803
+ 8 5809
= 5843 11
spec 5652 113 5653
refl 5842
law 5846
subst 5844 5803 5822 5845 5847
+ 4634 11
+ 8 4803
= 5849 5850
all 5851
spec 37 237 285
spec 5852 0 5853
spec 4854 113 5854
subst 5841 5842 5832 5848 5855
refl 5837
law 5857
subst 5840 5836 5832 5856 5858
+ 5528 0
+ 20 2636
= 5860 5861
+ 136 0
= 5863 5344
all 5864
spec 26 8 285
spec 5865 237 5866
spec 5862 4952 5867
subst 5831 5837 5833 5859 5868
subst 5831 5833 5824 5835 5869
+ 5526 114
+ 5528 3391
= 5872 5860
refl 5871
law 5874
subst 5873 114 4952 5071 5875
+ 0 3391
= 5826 5877
refl 5825
law 5879
subst 5878 3404 5526 5654 5880
subst 5828 5871 5829 5876 5881
subst 5828 5829 5824 5870 5882
subst 5827 5825 5824 5883 5880
+ 5822 16
+ 128 236
+ 5886 2812
= 5887 0
+ 0 5526
+ 113 5889
+ 8 5528
+ 128 5891
= 5892 0
+ 113 5526
+ 0 5894
+ 128 5528
+ 8 5896
= 5897 11
+ 128 28
+ 20 129
= 5899 5900
spec 5081 8 5082
spec 5901 237 5902
refl 5895
law 5904
subst 5898 5894 5823 5903 5905
+ 128 11
+ 8 129
= 5907 5908
spec 5081 0 5082
spec 5909 5526 5910
subst 5893 5895 5824 5906 5911
+ 237 16
+ 113 5913
+ 236 2812
+ 128 5915
= 5916 129
= 5915 0
+ 0 3404
+ 8 2641
= 5920 11
refl 5919
law 5922
subst 5921 3404 5526 5654 5923
spec 4854 8 5854
subst 5918 5919 5889 5924 5925
refl 5914
law 5927
subst 5917 5913 5889 5926 5928
+ 5886 0
+ 128 2636
= 5930 5931
+ 3404 0
= 5933 5078
all 5934
spec 26 113 285
spec 5935 237 5936
spec 5932 16 5937
subst 5888 5914 5890 5929 5938
subst 5888 5890 5824 5912 5939
+ 5822 11
+ 5886 21
= 5942 5930
refl 5941
law 5944
subst 5943 11 16 5309 5945
+ 0 21
= 5818 5947
refl 5815
law 5949
subst 5948 5803 5822 5845 5950
subst 5821 5941 5885 5946 5951
subst 5821 5885 5824 5940 5952
subst 5821 5824 5825 5884 5953
subst 5820 114 20 5517 5954
subst 5819 3404 128 5507 5955
mp 5816 5817 5956
intro 5957
mp 5814 285 5958
intro 5959
gen 5960
mp 117 285 5961
intro 5962
dne 5963
mp 5808 285 5964
intro 5965
gen 5966
mp 132 285 5967
intro 5968
dne 5969
intro 5970
intro 5971
gen 5972
gen 5973
gen 5974
gen 5975
mp 146 5802 5976
intro 5977
= 129 20
imp 5979 95
all 5980
imp 5981 95
= 5907 20
spec 2695 11 285
+ 237 21
= 5985 0
= 5985 16
= 0 128
= 0 967
refl 3391
law 5990
subst 5989 3391 113 285 5991
refl 113
law 5993
subst 5988 113 3391 5992 5994
+ 0 5529
+ 3391 0
+ 967 8
= 0 5998
= 5998 0
+ 5529 0
+ 20 237
+ 6002 8
= 6003 0
+ 8 4665
spec 35 128 5834
+ 20 3404
= 6007 28
spec 4756 0 4757
refl 5908
law 6010
subst 6008 129 4665 6009 6011
+ 6002 0
+ 20 2622
= 6013 6014
spec 5865 128 5866
spec 6015 0 6016
subst 6004 5908 6005 6012 6017
subst 6004 6005 5996 6006 6018
= 5998 16
spec 4756 8 4757
refl 5997
law 6022
subst 6020 3391 5529 6021 6023
subst 6000 6001 5996 6019 6024
subst 5999 5997 5996 6025 6023
+ 128 16
+ 237 2812
= 6028 0
+ 8 967
= 6030 11
refl 5877
law 6032
subst 6031 3391 5529 6021 6033
spec 4855 0 4856
spec 5080 8 6035
subst 6029 5877 5996 6034 6036
= 5985 2622
refl 5907
law 6039
subst 6038 11 16 5309 6040
subst 5986 6027 5996 6037 6041
subst 5986 5996 5997 6026 6042
subst 5987 3391 113 5995 6043
subst 5986 114 20 5517 6044
mp 5983 5984 6045
intro 6046
mp 2697 285 6047
intro 6048
gen 6049
mp 117 285 6050
intro 6051
dne 6052
mp 5982 285 6053
intro 6054
gen 6055
mp 117 285 6056
intro 6057
dne 6058
intro 6059
intro 6060
gen 6061
gen 6062
gen 6063
mp 127 5978 6064
intro 6065
= 1179 0
spec 107 1 285
= 989 0
subst 6069 8 0 285 1181
mp 6067 6068 6070
intro 6071
intro 6072
gen 6073
gen 6074
mp 112 6066 6075
intro 6076
spec 101 0 285
mp 6 6078 4912
intro 6079
gen 6080
mp 104 6077 6081
intro 6082
spec 96 1 285
mp 3 6084 1230
intro 6085
gen 6086
mp 99 6083 6087
intro 6088
* 75 177
* 8 177
* 20 6091
= 6090 6092
imp 90 6093
all 6094
* 65 1
* 8 51
= 6096 6097
ind 90
* 75 1
= 6100 0
* 8 1
* 20 1
= 6103 76
= 0 6102
mul0 0
law 6106
refl 51
law 6108
subst 6105 51 1 6107 6109
refl 6102
law 6111
subst 6104 1 51 6110 6112
= 0 6103
mul0 8
law 6115
subst 6114 6102 1 6116 6112
subst 1597 6102 6097 6113 6117
mul0 65
law 6119
subst 6101 1 6097 6118 6120
mp 6098 6099 6121
* 258 9
= 6123 0
+ 88 75
* 258 8
+ 6126 258
= 6127 0
+ 89 75
* 113 75
+ 6130 258
= 6131 0
+ 65 8
* 20 6133
+ 75 20
* 113 6135
= 6136 5619
* 20 9
= 0 6138
mulS 8 0
law 6140
refl 6091
law 6142
subst 6139 6091 6133 6141 6143
refl 6134
law 6145
subst 6137 6133 6091 6144 6146
= 0 6136
+ 75 0
* 113 6149
+ 6130 5619
= 6150 6151
* 128 11
* 128 8
+ 6154 270
= 6153 6155
all 6156
spec 80 20 285
spec 6157 65 6158
spec 6152 8 6159
subst 6148 6134 6129 6160 6146
subst 6132 6134 6092 6147 6161
+ 0 258
= 6127 6163
refl 6125
law 6165
subst 6164 88 89 285 6166
subst 6128 6129 6092 6162 6167
mulS 75 0
law 6169
subst 6124 6125 6092 6168 6170
intro 6171
gen 6172
mp 6095 6122 6173
gen 6174
gen 6175
mp 93 6089 6176
intro 6177
* 218 8
= 6179 0
* 0 21
* 8 218
= 6182 0
+ 1218 70
+ 5491 4688
= 6185 0
+ 76 70
+ 149 4688
= 6188 4507
spec 72 0 285
spec 71 8 6190
refl 6187
law 6192
subst 6189 70 65 6191 6193
+ 0 4688
= 6185 6195
spec 71 20 6190
refl 6184
law 6198
subst 6196 1218 76 6197 6199
subst 6186 6187 83 6194 6200
* 8 114
+ 5491 65
= 6202 6203
spec 80 0 285
spec 79 20 6205
spec 6204 8 6206
subst 6183 6184 83 6201 6207
* 218 0
* 0 218
= 6209 6210
spec 72 21 285
spec 6211 0 6212
subst 6180 6181 83 6208 6213
gen 6214
gen 6215
gen 6216
mp 87 6178 6217
intro 6218
* 20 3510
* 20 177
+ 75 6221
= 6220 6222
imp 78 6223
all 6224
* 8 2
+ 65 6102
= 6226 6227
ind 78
* 20 1179
= 6230 0
= 75 0
+ 65 1
+ 75 1
= 6234 6149
refl 6233
law 6236
subst 6235 1 6102 6117 6237
= 0 6234
add0 65
law 6240
subst 6239 6233 65 6241 6237
subst 6232 6233 6227 6238 6242
= 6230 76
refl 6226
law 6245
subst 6244 2 0 1230 6246
subst 6231 65 6227 6243 6247
mp 6228 6229 6248
* 113 3468
= 6250 0
* 20 12
s 21
* 113 6253
= 6254 0
+ 74 20
* 113 21
+ 6257 113
= 6258 0
+ 77 20
+ 258 149
+ 6261 113
= 6262 0
+ 76 20
+ 75 6264
+ 149 113
+ 258 6266
+ 258 0
= 6267 6268
* 113 9
= 0 6270
mulS 20 0
law 6272
refl 6221
law 6274
subst 6271 6221 6264 6273 6275
refl 6265
law 6277
subst 6269 6264 6221 6276 6278
+ 6261 0
+ 258 4507
= 6280 6281
+ 4686 8
+ 6283 0
+ 4686 11
= 6284 6285
all 6286
spec 26 75 285
spec 6287 76 6288
spec 6282 20 6289
subst 6263 6265 6222 6279 6290
= 6258 4952
refl 6256
law 6293
subst 6292 74 77 285 6294
subst 6259 6260 6222 6291 6295
mulS 20 11
law 6297
subst 6255 6256 6222 6296 6298
= 6250 5619
addS 8 0
law 6301
refl 6220
law 6303
subst 6300 3510 12 6302 6304
subst 6251 6252 6222 6299 6305
intro 6306
gen 6307
mp 6225 6249 6308
gen 6309
gen 6310
mp 81 6219 6311
intro 6312
* 177 8
= 6091 6314
imp 71 6315
all 6316
= 51 54
ind 71
= 6102 0
= 0 424
refl 54
law 6322
subst 6321 54 1 1014 6323
subst 6320 1 54 6324 6107
mp 6318 6319 6325
= 6138 0
= 6135 0
+ 70 8
* 9 20
= 0 6330
spec 68 0 285
spec 67 8 6332
refl 6314
law 6334
subst 6331 6314 6329 6333 6335
= 6135 45
refl 6133
law 6338
subst 6337 65 70 285 6339
subst 6328 6329 6314 6336 6340
subst 6327 6133 6314 6341 6141
intro 6342
gen 6343
mp 6317 6326 6344
gen 6345
mp 73 6313 6346
intro 6347
* 9 177
+ 6091 177
= 6349 6350
imp 67 6351
all 6352
* 177 1
+ 51 1
= 6354 6355
ind 67
* 9 1
= 6358 0
+ 6102 1
= 0 6360
add0 51
law 6362
refl 6355
law 6364
subst 6361 6355 51 6363 6365
subst 1597 51 6355 6366 6110
mul0 177
law 6368
subst 6359 1 6355 6367 6369
mp 6356 6357 6370
* 160 9
= 6372 0
+ 64 9
* 160 8
+ 6375 160
= 6376 0
+ 66 9
+ 75 8
+ 6379 160
= 6380 0
+ 66 8
s 6382
+ 6379 20
s 6384
= 6385 0
+ 6133 0
s 6387
+ 6135 8
s 6389
= 6390 0
+ 6133 177
+ 6135 9
= 6393 5282
refl 6392
law 6395
subst 6394 6133 6091 6144 6396
= 0 6393
addS 6133 0
law 6399
subst 6398 6392 6388 6400 6396
subst 6391 6392 6350 6397 6401
= 6385 177
+ 6379 0
+ 6149 8
= 6404 6405
+ 258 8
+ 6407 0
+ 6268 8
= 6408 6409
all 6410
spec 32 65 285
spec 6411 0 6412
spec 6406 8 6413
refl 6383
law 6415
subst 6403 6382 6387 6414 6416
subst 6386 6388 6350 6402 6417
addS 66 8
law 6419
subst 6381 6383 6350 6418 6420
= 6376 5286
refl 6374
law 6423
subst 6422 64 66 285 6424
subst 6377 6378 6350 6421 6425
mulS 9 0
law 6427
subst 6373 6374 6350 6426 6428
intro 6429
gen 6430
mp 6353 6371 6431
gen 6432
mp 69 6348 6433
intro 6434
* 57 177
= 6436 177
imp 62 6437
all 6438
* 57 1
= 6440 1
ind 62
mul0 57
law 6443
mp 6441 6442 6444
* 57 9
= 6446 0
+ 644 57
= 6448 0
s 606
+ 644 1
s 6451
= 6452 0
s 61
s 644
= 6455 177
refl 6454
law 6457
subst 6456 61 0 285 6458
= 6452 177
add0 61
law 6461
refl 6450
law 6463
subst 6460 606 61 6462 6464
subst 6453 6454 177 6459 6465
addS 61 1
law 6467
subst 6449 6450 177 6466 6468
mulS 57 0
law 6470
subst 6447 1711 177 6469 6471
intro 6472
gen 6473
mp 6439 6445 6474
mp 63 6435 6475
intro 6476
* 8 57
= 6478 0
+ 51 0
+ 6102 8
= 6481 0
= 6481 16
refl 6480
law 6484
subst 6483 51 1 6107 6485
subst 6482 5 0 4912 6486
mulS 0 1
law 6488
subst 6479 6480 0 6487 6489
gen 6490
mp 60 6477 6491
intro 6492
* 1 177
= 6494 1
imp 55 6495
all 6496
ind 55
mul0 1
law 6499
mp 2318 6498 6500
* 1 9
= 6502 0
+ 424 1
= 6504 0
add0 54
law 6506
subst 6505 54 1 285 6507
mulS 1 0
law 6509
subst 6503 786 1 6508 6510
intro 6511
gen 6512
mp 6497 6501 6513
mp 56 6493 6514
intro 6515
gen 6107
mp 53 6516 6517
intro 6518
= 114 28
= 113 20
imp 6520 6521
= 129 11
imp 6523 960
all 6524
spec 43 20 285
spec 6525 8 6526
spec 6522 0 6527
= 136 0
= 5388 0
spec 17 8 4927
subst 6530 16 11 6531 285
subst 6529 45 11 6532 5431
mp 39 6528 6533
intro 6534
gen 6535
gen 6536
gen 6537
mp 50 6519 6538
intro 6539
+ 20 177
= 6541 3510
imp 6542 40
imp 41 6543
all 6544
= 1179 2
imp 6546 105
ind 41
subst 6069 2 0 1230 285
subst 217 1179 0 6549 5299
intro 6550
mp 6547 6548 6551
= 5383 12
inj 28 11
law 6554
+ 113 9
= 6556 0
subst 6557 3510 12 6302 285
= 0 6556
addS 20 0
law 6560
refl 6541
law 6562
subst 6559 6541 5383 6561 6563
subst 5386 6541 12 6558 6564
mp 6553 6555 6565
mp 39 285 6566
intro 6567
intro 6568
gen 6569
mp 6545 6552 6570
gen 6571
gen 6572
mp 44 6540 6573
intro 6574
+ 113 21
= 6576 0
+ 218 8
= 6578 0
+ 2812 0
+ 3068 0
+ 20 114
= 6581 6582
spec 5865 20 5866
spec 6583 0 6584
= 6578 16
spec 5399 8 5400
refl 22
law 6588
subst 6586 21 2812 6587 6589
subst 6579 6580 34 6585 6590
= 0 6578
+ 218 0
+ 113 28
= 6593 6594
= 5997 5907
all 6596
spec 26 20 285
spec 6597 8 6598
spec 6595 0 6599
subst 6592 22 23 6600 6589
subst 6577 22 34 6591 6601
gen 6602
gen 6603
gen 6604
mp 38 6575 6605
intro 6606
+ 20 16
+ 136 20
= 0 6609
spec 6597 0 6598
spec 5864 8 6611
refl 29
law 6613
subst 6610 29 6608 6612 6614
= 6576 114
refl 23
law 6617
subst 6616 11 16 5309 6618
subst 6577 6608 29 6615 6619
subst 6579 23 29 6620 6600
gen 6621
gen 6622
gen 6623
mp 33 6607 6624
intro 6625
+ 21 177
+ 20 3510
= 6627 6628
imp 24 6629
all 6630
+ 11 1
+ 8 2
= 6632 6633
ind 24
+ 21 1
= 6636 0
= 21 28
= 0 1179
refl 2
law 6640
subst 6639 2 0 1230 6641
refl 11
law 6643
subst 6638 0 2 6642 6644
add0 11
law 6646
subst 6637 11 6633 6645 6647
mp 6634 6635 6648
+ 218 9
= 6650 0
s 22
s 6578
= 6653 0
s 23
s 6576
= 6656 0
+ 20 12
+ 113 6253
= 6659 114
subst 3520 3510 12 6302 3637
refl 6658
law 6662
subst 6660 12 3510 6661 6663
= 0 6659
addS 20 11
law 6666
subst 6665 6658 6655 6667 6663
subst 6657 6658 6628 6664 6668
= 6653 177
refl 6652
law 6671
subst 6670 22 23 285 6672
subst 6654 6655 6628 6669 6673
addS 21 0
law 6675
subst 6651 6652 6628 6674 6676
intro 6677
gen 6678
mp 6631 6649 6679
gen 6680
gen 6681
mp 27 6626 6682
intro 6683
+ 177 8
= 3510 6685
imp 17 6686
all 6687
= 2 5
ind 17
= 0 1173
refl 5
law 6692
subst 6691 5 0 4912 6693
subst 6067 0 5 6694 1230
mp 6689 6690 6695
= 6253 0
s 16
+ 9 20
= 0 6699
spec 14 0 285
spec 13 8 6701
refl 6685
law 6703
subst 6700 6685 6698 6702 6704
= 6253 177
refl 12
law 6707
subst 6706 11 16 285 6708
subst 6697 6698 6685 6705 6709
subst 3521 12 6685 6710 6302
intro 6711
gen 6712
mp 6688 6696 6713
gen 6714
mp 19 6684 6715
intro 6716
+ 9 177
s 3510
= 6718 6719
imp 13 6720
all 6721
+ 177 1
= 6723 4931
ind 13
+ 9 1
= 6726 0
subst 5248 0 2 6642 5270
add0 177
law 6729
subst 6727 177 4931 6728 6730
mp 6724 6725 6731
+ 160 9
= 6733 0
s 10
s 5294
= 6736 0
s 12
s 6253
= 6739 177
refl 6738
law 6741
subst 6740 12 3510 6661 6742
= 6736 177
refl 6735
law 6745
subst 6744 10 12 285 6746
subst 6737 6738 6719 6743 6747
addS 9 0
law 6749
subst 6734 6735 6719 6748 6750
intro 6751
gen 6752
mp 6722 6732 6753
gen 6754
mp 15 6717 6755
intro 6756
+ 1 177
= 6758 177
imp 6 6759
all 6760
ind 6
mp 785 6762 1187
+ 1 9
= 6764 0
s 5
= 3511 177
refl 6766
law 6768
subst 6767 5 0 285 6769
addS 1 0
law 6771
subst 6765 6766 177 6770 6772
intro 6773
gen 6774
mp 6761 6763 6775
mp 7 6757 6776
intro 6777
gen 1230
mp 4 6778 6779"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 + (Nat.succ 0)) + n2) = n0) → ((n1 = 0) → ((((n1 = n2) → (n0 = (Nat.succ 0))) → (((n0 = (Nat.succ 0)) → (n1 = n2)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 + (Nat.succ 0)) + n2) = n0) → ((n1 = 0) → (((n1 = n2) → (n0 = (Nat.succ 0))) ∧ ((n0 = (Nat.succ 0)) → (n1 = n2)))))))) :=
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
