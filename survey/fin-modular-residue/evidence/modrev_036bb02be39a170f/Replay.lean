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
v n5
+ 0 1
z
s 3
+ 2 4
v n8
v n7
* 6 7
= 5 8
v n4
* 7 10
v n2
+ 11 12
= 13 0
v n3
* 7 15
v n1
+ 16 17
= 18 1
s 15
v n0
+ 20 21
= 22 6
bot
imp 23 24
all 25
imp 26 24
s 12
+ 28 21
= 29 6
imp 30 24
all 31
imp 32 24
+ 12 21
+ 34 4
= 35 7
= 17 21
imp 36 37
imp 33 38
imp 27 39
imp 19 40
imp 14 41
imp 9 42
all 43
all 44
all 45
all 46
all 47
all 48
all 49
all 50
all 51"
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
= 0 1
imp 163 83
s 0
= 8 165
imp 166 83
all 167
imp 168 83
imp 164 169
all 170
imp 97 83
= 11 20
imp 173 83
all 174
imp 175 83
imp 172 176
all 177
all 178
imp 93 83
= 149 8
imp 181 83
all 182
imp 183 83
imp 180 184
imp 97 185
all 186
all 187
imp 176 93
imp 97 189
all 190
all 191
= 10 20
imp 193 83
all 194
imp 195 83
imp 172 196
all 197
all 198
imp 184 83
imp 200 176
all 201
all 202
= 101 8
= 20 0
+ 101 20
= 206 11
imp 205 207
imp 204 208
all 209
all 210
all 211
all 212
+ 54 0
= 165 214
all 215
* 1 20
+ 217 0
= 8 218
imp 93 219
all 220
all 221
all 222
v n6
v n5
+ 224 225
= 226 20
+ 116 101
= 228 8
* 224 0
+ 230 116
* 225 0
+ 232 101
+ 231 233
+ 70 8
= 234 235
imp 229 236
imp 227 237
all 238
all 239
all 240
all 241
all 242
all 243
all 244
v n7
* 246 116
* 246 101
+ 247 248
* 228 246
= 249 250
s 228
* 252 246
+ 250 246
= 253 254
s 252
* 256 246
+ 254 246
= 257 258
+ 21 54
+ 250 260
v n8
* 262 246
= 261 263
+ 225 116
s 265
+ 266 0
v n9
= 267 268
imp 269 83
all 270
imp 271 83
s 268
+ 273 0
s 266
= 274 275
imp 276 83
all 277
imp 278 83
= 252 262
= 253 263
+ 28 54
= 282 246
+ 206 54
+ 0 284
* 268 262
= 285 286
* 266 262
+ 0 262
= 288 289
= 288 286
+ 124 54
= 292 262
imp 293 40
imp 291 294
imp 290 295
imp 287 296
+ 8 101
+ 298 54
+ 0 299
v n10
* 301 268
= 300 302
s 226
* 304 268
+ 0 268
= 305 306
= 305 302
+ 8 20
+ 309 54
= 310 268
= 101 20
imp 311 312
imp 308 313
imp 307 314
imp 303 315
all 316
+ 0 310
v n11
* 319 301
= 318 320
+ 246 224
s 322
* 323 301
+ 0 301
= 324 325
= 324 320
= 299 301
= 20 101
imp 328 329
imp 327 330
imp 326 331
imp 321 332
all 333
all 334
= 318 101
+ 262 246
s 337
* 338 319
+ 0 319
= 339 340
= 339 101
+ 8 116
+ 343 54
= 344 319
= 20 116
imp 345 346
imp 342 347
imp 341 348
imp 336 349
all 350
all 351
all 352
v n12
+ 0 354
= 116 355
= 116 101
+ 8 225
+ 358 54
= 359 354
= 20 225
imp 360 361
imp 357 362
imp 356 363
imp 336 364
all 365
all 366
all 367
all 368
+ 0 225
= 116 370
+ 8 224
+ 372 54
= 373 225
= 20 224
imp 374 375
imp 357 376
imp 371 377
imp 336 378
all 379
all 380
all 381
all 382
all 383
all 384
+ 246 0
= 386 101
imp 387 83
all 388
imp 389 83
= 102 246
imp 391 83
all 392
imp 393 83
= 117 8
imp 395 83
all 396
imp 397 83
= 11 116
imp 399 83
all 400
imp 401 83
= 101 0
imp 402 403
imp 398 404
hyp
spec 191 20 406
spec 405 224 407
s 246
+ 409 0
= 410 101
imp 411 83
all 412
imp 413 83
imp 414 83
s 262
+ 416 0
= 417 8
imp 418 83
all 419
imp 420 83
imp 421 83
= 11 262
imp 423 83
all 424
imp 425 83
imp 422 426
spec 202 224 406
spec 427 20 428
+ 116 372
+ 430 225
+ 20 246
+ 432 54
+ 431 433
+ 434 101
s 435
+ 436 0
= 437 435
imp 438 83
all 439
imp 440 83
+ 101 370
+ 442 116
+ 443 373
+ 444 20
spec 161 445 406
+ 20 101
+ 447 54
+ 8 448
+ 449 225
+ 450 116
+ 451 224
+ 452 409
+ 453 0
= 454 435
imp 455 83
all 456
imp 457 83
= 437 453
imp 459 83
all 460
imp 461 83
+ 225 432
+ 463 224
+ 101 262
+ 465 54
+ 464 466
+ 467 116
s 468
+ 469 0
+ 101 116
+ 471 54
+ 20 472
+ 473 224
+ 474 225
+ 475 246
+ 476 416
= 470 477
imp 478 83
all 479
imp 480 83
+ 477 0
= 482 8
imp 483 83
all 484
imp 485 83
= 470 8
imp 487 83
all 488
imp 489 83
imp 486 490
imp 481 491
+ 224 465
+ 493 246
+ 116 268
+ 495 54
+ 494 496
+ 497 225
s 498
+ 499 0
= 500 20
imp 501 83
all 502
imp 503 83
= 500 8
imp 505 83
all 506
imp 507 83
imp 97 508
imp 504 509
all 510
+ 318 116
+ 512 101
+ 513 225
s 224
+ 514 515
s 445
spec 114 517 406
spec 511 516 518
spec 492 445 519
+ 517 1
= 521 516
spec 460 1 406
+ 436 1
= 524 0
* 54 8
* 54 20
* 54 101
* 54 116
* 54 225
* 54 224
s 54
+ 531 532
+ 530 533
+ 529 534
+ 528 535
+ 527 536
+ 526 537
+ 55 538
= 0 453
= 453 0
* 1 224
+ 542 54
+ 530 543
+ 529 544
+ 528 545
+ 527 546
+ 526 547
+ 55 548
* 1 8
* 1 101
* 1 116
* 1 225
+ 531 54
+ 553 554
+ 552 555
+ 551 556
+ 217 557
+ 550 558
+ 51 559
+ 549 560
+ 548 559
= 562 538
+ 54 1
= 564 54
* 1 246
+ 566 54
+ 531 567
+ 530 568
+ 529 569
+ 528 570
+ 527 571
* 54 246
+ 573 54
+ 542 574
+ 553 575
+ 552 576
+ 551 577
+ 217 578
+ 572 579
+ 573 532
+ 531 581
+ 530 582
+ 529 583
+ 528 584
+ 527 585
= 580 586
+ 55 572
+ 51 579
+ 588 589
+ 55 586
= 590 591
imp 587 592
imp 565 593
* 1 262
+ 595 54
+ 573 596
+ 531 597
+ 530 598
+ 529 599
+ 528 600
* 54 262
+ 602 54
+ 566 603
+ 542 604
+ 553 605
+ 552 606
+ 551 607
+ 601 608
= 609 8
+ 55 601
+ 51 608
+ 611 612
+ 55 8
= 613 614
imp 610 615
imp 565 616
all 617
= 564 20
* 1 268
+ 620 54
+ 602 621
+ 573 622
+ 531 623
+ 530 624
+ 529 625
* 54 268
+ 627 54
+ 595 628
+ 566 629
+ 542 630
+ 553 631
+ 552 632
+ 626 633
= 634 8
+ 55 626
+ 51 633
+ 636 637
= 638 235
imp 635 639
imp 619 640
all 641
all 642
* 1 301
+ 644 54
+ 627 645
+ 602 646
+ 573 647
+ 531 648
+ 530 649
+ 650 101
= 651 8
+ 55 650
+ 51 101
+ 653 654
= 655 235
imp 652 656
imp 619 657
all 658
all 659
all 660
+ 55 116
+ 662 654
= 663 235
imp 229 664
imp 619 665
all 666
all 667
all 668
all 669
+ 54 225
= 671 20
+ 662 233
= 673 235
imp 229 674
imp 672 675
all 676
all 677
all 678
all 679
all 680
spec 244 54 406
spec 681 1 682
spec 670 548 683
spec 661 559 684
spec 643 54 685
spec 618 538 686
spec 594 0 687
spec 3 54 406
mp 565 688 689
+ 547 558
= 691 537
+ 571 578
= 693 585
+ 55 571
+ 51 578
+ 695 696
+ 55 585
= 697 698
imp 694 699
imp 565 700
+ 600 607
= 702 8
+ 55 600
+ 51 607
+ 704 705
= 706 614
imp 703 707
imp 565 708
all 709
+ 625 632
= 711 8
+ 55 625
+ 51 632
+ 713 714
= 715 235
imp 712 716
imp 619 717
all 718
all 719
+ 649 101
= 721 8
+ 55 649
+ 723 654
= 724 235
imp 722 725
imp 619 726
all 727
all 728
all 729
spec 670 547 683
spec 730 558 731
spec 720 54 732
spec 710 537 733
spec 701 8 734
mp 565 735 689
+ 546 557
= 737 536
+ 570 577
= 739 584
+ 55 570
+ 51 577
+ 741 742
+ 55 584
= 743 744
imp 740 745
imp 565 746
+ 599 606
= 748 8
+ 55 599
+ 51 606
+ 750 751
= 752 614
imp 749 753
imp 565 754
all 755
+ 624 631
= 757 8
+ 55 624
+ 51 631
+ 759 760
= 761 235
imp 758 762
imp 619 763
all 764
all 765
+ 648 101
= 767 8
+ 55 648
+ 769 654
= 770 235
imp 768 771
imp 619 772
all 773
all 774
all 775
spec 670 546 683
spec 776 557 777
spec 766 54 778
spec 756 536 779
spec 747 20 780
mp 565 781 689
+ 545 556
= 783 535
+ 569 576
= 785 583
+ 55 569
+ 51 576
+ 787 788
+ 55 583
= 789 790
imp 786 791
imp 565 792
+ 598 605
= 794 8
+ 55 598
+ 51 605
+ 796 797
= 798 614
imp 795 799
imp 565 800
all 801
+ 623 630
= 803 8
+ 55 623
+ 51 630
+ 805 806
= 807 235
imp 804 808
imp 619 809
all 810
all 811
+ 647 101
= 813 8
+ 55 647
+ 815 654
= 816 235
imp 814 817
imp 619 818
all 819
all 820
all 821
spec 670 545 683
spec 822 556 823
spec 812 54 824
spec 802 535 825
spec 793 101 826
mp 565 827 689
+ 544 555
= 829 534
+ 568 575
= 831 582
+ 55 568
+ 51 575
+ 833 834
+ 55 582
= 835 836
imp 832 837
imp 565 838
+ 597 604
= 840 8
+ 55 597
+ 51 604
+ 842 843
= 844 614
imp 841 845
imp 565 846
all 847
+ 622 629
= 849 8
+ 55 622
+ 51 629
+ 851 852
= 853 235
imp 850 854
imp 619 855
all 856
all 857
+ 646 101
= 859 8
+ 55 646
+ 861 654
= 862 235
imp 860 863
imp 619 864
all 865
all 866
all 867
spec 670 544 683
spec 868 555 869
spec 858 54 870
spec 848 534 871
spec 839 116 872
mp 565 873 689
+ 543 554
= 875 533
+ 567 574
= 877 581
+ 55 567
+ 51 574
+ 879 880
+ 55 581
= 881 882
imp 878 883
imp 565 884
+ 596 603
= 886 8
+ 55 596
+ 51 603
+ 888 889
= 890 614
imp 887 891
imp 565 892
all 893
+ 621 628
= 895 8
+ 55 621
+ 51 628
+ 897 898
= 899 235
imp 896 900
imp 619 901
all 902
all 903
+ 645 101
= 905 8
+ 55 645
+ 907 654
= 908 235
imp 906 909
imp 619 910
all 911
all 912
all 913
spec 670 543 683
spec 914 554 915
spec 904 54 916
spec 894 533 917
spec 885 225 918
mp 565 919 689
+ 54 54
= 921 532
+ 1 54
= 923 54
+ 51 54
+ 55 54
+ 925 926
+ 55 532
= 927 928
imp 922 929
imp 924 930
= 921 8
= 927 614
imp 932 933
imp 924 934
all 935
= 923 20
= 927 235
imp 932 938
imp 937 939
all 940
all 941
+ 54 101
= 943 8
+ 55 101
+ 925 945
= 946 235
imp 944 947
imp 937 948
all 949
all 950
all 951
+ 51 116
+ 953 945
= 954 235
imp 229 955
imp 937 956
all 957
all 958
all 959
all 960
+ 1 225
= 962 20
+ 953 233
= 964 235
imp 229 965
imp 963 966
all 967
all 968
all 969
all 970
all 971
spec 244 1 406
spec 972 54 973
spec 961 54 974
spec 952 54 975
spec 942 54 976
spec 936 532 977
spec 931 224 978
spec 6 54 406
mp 924 979 980
= 921 0
s 564
= 983 165
refl 983
law 985
subst 984 564 54 689 986
addS 54 1
law 988
subst 982 983 532 987 989
mp 922 981 990
mp 876 920 991
mp 830 874 992
mp 784 828 993
mp 738 782 994
mp 692 736 995
mp 563 690 996
= 515 560
= 514 549
+ 526 572
= 452 1000
= 409 0
+ 1000 0
= 453 1003
imp 1002 1004
imp 1001 1005
= 476 8
= 416 0
= 477 11
imp 1008 1009
imp 1007 1010
all 1011
+ 116 225
+ 1013 54
+ 101 1014
+ 1015 246
+ 1016 224
+ 1017 262
= 1018 8
+ 1018 20
= 1020 11
imp 205 1021
imp 1019 1022
all 1023
all 1024
spec 212 514 406
spec 1025 515 1026
spec 1012 549 1027
spec 1006 560 1028
= 452 0
+ 553 543
+ 529 1031
+ 528 1032
+ 527 1033
+ 526 1034
+ 55 1035
+ 542 1
+ 530 1037
+ 552 1038
+ 551 1039
+ 217 1040
+ 550 1041
+ 51 1042
+ 1036 1043
+ 1035 1042
= 1045 548
+ 542 567
+ 530 1047
+ 529 1048
+ 528 1049
+ 527 1050
+ 566 1
+ 531 1052
+ 553 1053
+ 552 1054
+ 551 1055
+ 217 1056
+ 1051 1057
= 1058 572
+ 55 1051
+ 51 1057
+ 1060 1061
= 1062 588
imp 1059 1063
imp 565 1064
+ 566 596
+ 531 1066
+ 530 1067
+ 529 1068
+ 528 1069
+ 595 1
+ 573 1071
+ 542 1072
+ 553 1073
+ 552 1074
+ 551 1075
+ 1070 1076
= 1077 8
+ 55 1070
+ 51 1076
+ 1079 1080
= 1081 614
imp 1078 1082
imp 565 1083
all 1084
+ 595 621
+ 573 1086
+ 531 1087
+ 530 1088
+ 529 1089
+ 620 1
+ 602 1091
+ 566 1092
+ 542 1093
+ 553 1094
+ 552 1095
+ 1090 1096
= 1097 8
+ 55 1090
+ 51 1096
+ 1099 1100
= 1101 235
imp 1098 1102
imp 619 1103
all 1104
all 1105
+ 620 645
+ 602 1107
+ 573 1108
+ 531 1109
+ 530 1110
+ 1111 101
= 1112 8
+ 55 1111
+ 1114 654
= 1115 235
imp 1113 1116
imp 619 1117
all 1118
all 1119
all 1120
spec 670 1035 683
spec 1121 1042 1122
spec 1106 54 1123
spec 1085 548 1124
spec 1065 0 1125
mp 565 1126 689
+ 1034 1041
= 1128 547
+ 1050 1056
= 1130 571
+ 55 1050
+ 51 1056
+ 1132 1133
= 1134 695
imp 1131 1135
imp 565 1136
+ 1069 1075
= 1138 8
+ 55 1069
+ 51 1075
+ 1140 1141
= 1142 614
imp 1139 1143
imp 565 1144
all 1145
+ 1089 1095
= 1147 8
+ 55 1089
+ 51 1095
+ 1149 1150
= 1151 235
imp 1148 1152
imp 619 1153
all 1154
all 1155
+ 1110 101
= 1157 8
+ 55 1110
+ 1159 654
= 1160 235
imp 1158 1161
imp 619 1162
all 1163
all 1164
all 1165
spec 670 1034 683
spec 1166 1041 1167
spec 1156 54 1168
spec 1146 547 1169
spec 1137 8 1170
mp 565 1171 689
+ 1033 1040
= 1173 546
+ 1049 1055
= 1175 570
+ 55 1049
+ 51 1055
+ 1177 1178
= 1179 741
imp 1176 1180
imp 565 1181
+ 1068 1074
= 1183 8
+ 55 1068
+ 51 1074
+ 1185 1186
= 1187 614
imp 1184 1188
imp 565 1189
all 1190
+ 1088 1094
= 1192 8
+ 55 1088
+ 51 1094
+ 1194 1195
= 1196 235
imp 1193 1197
imp 619 1198
all 1199
all 1200
+ 1109 101
= 1202 8
+ 55 1109
+ 1204 654
= 1205 235
imp 1203 1206
imp 619 1207
all 1208
all 1209
all 1210
spec 670 1033 683
spec 1211 1040 1212
spec 1201 54 1213
spec 1191 546 1214
spec 1182 20 1215
mp 565 1216 689
+ 1032 1039
= 1218 545
+ 1048 1054
= 1220 569
+ 55 1048
+ 51 1054
+ 1222 1223
= 1224 787
imp 1221 1225
imp 565 1226
+ 1067 1073
= 1228 8
+ 55 1067
+ 51 1073
+ 1230 1231
= 1232 614
imp 1229 1233
imp 565 1234
all 1235
+ 1087 1093
= 1237 8
+ 55 1087
+ 51 1093
+ 1239 1240
= 1241 235
imp 1238 1242
imp 619 1243
all 1244
all 1245
+ 1108 101
= 1247 8
+ 55 1108
+ 1249 654
= 1250 235
imp 1248 1251
imp 619 1252
all 1253
all 1254
all 1255
spec 670 1032 683
spec 1256 1039 1257
spec 1246 54 1258
spec 1236 545 1259
spec 1227 101 1260
mp 565 1261 689
+ 1031 1038
= 1263 544
+ 1047 1053
= 1265 568
+ 55 1047
+ 51 1053
+ 1267 1268
= 1269 833
imp 1266 1270
imp 565 1271
+ 1066 1072
= 1273 8
+ 55 1066
+ 51 1072
+ 1275 1276
= 1277 614
imp 1274 1278
imp 565 1279
all 1280
+ 1086 1092
= 1282 8
+ 55 1086
+ 51 1092
+ 1284 1285
= 1286 235
imp 1283 1287
imp 619 1288
all 1289
all 1290
+ 1107 101
= 1292 8
+ 55 1107
+ 1294 654
= 1295 235
imp 1293 1296
imp 619 1297
all 1298
all 1299
all 1300
spec 670 1031 683
spec 1301 1038 1302
spec 1291 54 1303
spec 1281 544 1304
spec 1272 116 1305
mp 565 1306 689
+ 543 1037
= 1308 543
+ 567 1052
= 1310 567
+ 51 567
+ 55 1052
+ 1312 1313
= 1314 879
imp 1311 1315
imp 924 1316
+ 596 1071
= 1318 8
+ 51 596
+ 55 1071
+ 1320 1321
= 1322 614
imp 1319 1323
imp 924 1324
all 1325
+ 621 1091
= 1327 8
+ 51 621
+ 55 1091
+ 1329 1330
= 1331 235
imp 1328 1332
imp 937 1333
all 1334
all 1335
+ 51 645
+ 1337 945
= 1338 235
imp 906 1339
imp 937 1340
all 1341
all 1342
all 1343
spec 961 543 974
spec 1344 1037 1345
spec 1336 54 1346
spec 1326 543 1347
spec 1317 225 1348
mp 924 1349 980
+ 1 1
= 1351 1
+ 51 1
+ 925 1353
= 1354 925
imp 565 1355
imp 1352 1356
= 564 8
+ 51 8
= 1354 1359
imp 1358 1360
imp 1352 1361
all 1362
= 1351 20
= 1354 235
imp 1358 1365
imp 1364 1366
all 1367
all 1368
+ 925 654
= 1370 235
imp 944 1371
imp 1364 1372
all 1373
all 1374
all 1375
+ 953 654
= 1377 235
imp 229 1378
imp 1364 1379
all 1380
all 1381
all 1382
all 1383
spec 972 1 973
spec 1384 54 1385
spec 1376 1 1386
spec 1369 1 1387
spec 1363 54 1388
spec 1357 224 1389
spec 3 1 406
mp 1352 1390 1391
mp 565 1392 689
mp 1309 1350 1393
mp 1264 1307 1394
mp 1219 1262 1395
mp 1174 1217 1396
mp 1129 1172 1397
mp 1046 1127 1398
= 225 1043
= 513 1036
+ 526 1051
= 451 1402
= 224 0
+ 1402 0
= 452 1405
imp 1404 1406
imp 1403 1407
= 475 8
= 246 0
= 476 11
imp 1410 1411
imp 1409 1412
all 1413
= 1017 8
+ 1017 20
= 1416 11
imp 205 1417
imp 1415 1418
all 1419
all 1420
spec 212 513 406
spec 1421 225 1422
spec 1414 1036 1423
spec 1408 1043 1424
= 451 0
+ 551 1032
+ 527 1427
+ 526 1428
+ 55 1429
+ 553 1037
+ 552 1431
+ 528 1432
+ 217 1433
+ 550 1434
+ 51 1435
+ 1430 1436
+ 1429 1435
= 1438 1035
+ 552 1048
+ 528 1440
+ 527 1441
+ 542 1052
+ 553 1443
+ 529 1444
+ 551 1445
+ 217 1446
+ 1442 1447
= 1448 1051
+ 55 1442
+ 51 1447
+ 1450 1451
= 1452 1060
imp 1449 1453
imp 565 1454
+ 553 1067
+ 529 1456
+ 528 1457
+ 566 1071
+ 542 1459
+ 530 1460
+ 552 1461
+ 551 1462
+ 1458 1463
= 1464 8
+ 55 1458
+ 51 1463
+ 1466 1467
= 1468 614
imp 1465 1469
imp 565 1470
all 1471
+ 542 1087
+ 530 1473
+ 529 1474
+ 595 1091
+ 566 1476
+ 531 1477
+ 553 1478
+ 552 1479
+ 1475 1480
= 1481 8
+ 55 1475
+ 51 1480
+ 1483 1484
= 1485 235
imp 1482 1486
imp 619 1487
all 1488
all 1489
+ 566 1108
+ 531 1491
+ 530 1492
+ 1493 101
= 1494 8
+ 55 1493
+ 1496 654
= 1497 235
imp 1495 1498
imp 619 1499
all 1500
all 1501
all 1502
spec 670 1429 683
spec 1503 1435 1504
spec 1490 54 1505
spec 1472 1035 1506
spec 1455 0 1507
mp 565 1508 689
+ 1428 1434
= 1510 1034
+ 1441 1446
= 1512 1050
+ 55 1441
+ 51 1446
+ 1514 1515
= 1516 1132
imp 1513 1517
imp 565 1518
+ 1457 1462
= 1520 8
+ 55 1457
+ 51 1462
+ 1522 1523
= 1524 614
imp 1521 1525
imp 565 1526
all 1527
+ 1474 1479
= 1529 8
+ 55 1474
+ 51 1479
+ 1531 1532
= 1533 235
imp 1530 1534
imp 619 1535
all 1536
all 1537
+ 1492 101
= 1539 8
+ 55 1492
+ 1541 654
= 1542 235
imp 1540 1543
imp 619 1544
all 1545
all 1546
all 1547
spec 670 1428 683
spec 1548 1434 1549
spec 1538 54 1550
spec 1528 1034 1551
spec 1519 8 1552
mp 565 1553 689
+ 1427 1433
= 1555 1033
+ 1440 1445
= 1557 1049
+ 55 1440
+ 51 1445
+ 1559 1560
= 1561 1177
imp 1558 1562
imp 565 1563
+ 1456 1461
= 1565 8
+ 55 1456
+ 51 1461
+ 1567 1568
= 1569 614
imp 1566 1570
imp 565 1571
all 1572
+ 1473 1478
= 1574 8
+ 55 1473
+ 51 1478
+ 1576 1577
= 1578 235
imp 1575 1579
imp 619 1580
all 1581
all 1582
+ 1491 101
= 1584 8
+ 55 1491
+ 1586 654
= 1587 235
imp 1585 1588
imp 619 1589
all 1590
all 1591
all 1592
spec 670 1427 683
spec 1593 1433 1594
spec 1583 54 1595
spec 1573 1033 1596
spec 1564 20 1597
mp 565 1598 689
+ 1032 1432
= 1600 1032
+ 1048 1444
= 1602 1048
+ 51 1048
+ 55 1444
+ 1604 1605
= 1606 1222
imp 1603 1607
imp 924 1608
+ 1067 1460
= 1610 8
+ 51 1067
+ 55 1460
+ 1612 1613
= 1614 614
imp 1611 1615
imp 924 1616
all 1617
+ 1087 1477
= 1619 8
+ 51 1087
+ 55 1477
+ 1621 1622
= 1623 235
imp 1620 1624
imp 937 1625
all 1626
all 1627
+ 51 1108
+ 1629 945
= 1630 235
imp 1248 1631
imp 937 1632
all 1633
all 1634
all 1635
spec 961 1032 974
spec 1636 1432 1637
spec 1628 54 1638
spec 1618 1032 1639
spec 1609 101 1640
mp 924 1641 980
+ 1031 1431
= 1643 1031
+ 1047 1443
= 1645 1047
+ 51 1443
+ 1267 1647
= 1648 1267
imp 1646 1649
imp 565 1650
+ 1066 1459
= 1652 8
+ 51 1459
+ 1275 1654
= 1655 614
imp 1653 1656
imp 565 1657
all 1658
+ 1086 1476
= 1660 8
+ 51 1476
+ 1284 1662
= 1663 235
imp 1661 1664
imp 619 1665
all 1666
all 1667
spec 1301 1431 1302
spec 1668 54 1669
spec 1659 1031 1670
spec 1651 116 1671
mp 565 1672 689
+ 51 1052
+ 1312 1674
= 1675 1312
imp 1311 1676
imp 1352 1677
+ 51 1071
+ 1320 1679
= 1680 1359
imp 1319 1681
imp 1352 1682
all 1683
+ 51 1091
+ 1329 1685
= 1686 235
imp 1328 1687
imp 1364 1688
all 1689
all 1690
+ 1337 654
= 1692 235
imp 906 1693
imp 1364 1694
all 1695
all 1696
all 1697
spec 1384 543 1385
spec 1698 1037 1699
spec 1691 1 1700
spec 1684 543 1701
spec 1678 225 1702
mp 1352 1703 1391
mp 1309 1704 1393
mp 1644 1673 1705
mp 1601 1642 1706
mp 1556 1599 1707
mp 1511 1554 1708
mp 1439 1509 1709
= 101 1436
= 512 1430
+ 526 1442
= 450 1713
= 116 0
+ 1713 0
= 451 1716
imp 1715 1717
imp 1714 1718
= 474 8
= 225 0
= 475 11
imp 1721 1722
imp 1720 1723
all 1724
= 1016 8
+ 1016 20
= 1727 11
imp 205 1728
imp 1726 1729
all 1730
all 1731
spec 212 512 406
spec 1732 101 1733
spec 1725 1430 1734
spec 1719 1436 1735
= 450 0
+ 552 1031
+ 551 1738
+ 527 1739
+ 526 1740
+ 55 1741
+ 529 1431
+ 551 1743
+ 217 1744
+ 550 1745
+ 51 1746
+ 1742 1747
+ 1741 1746
= 1749 1429
+ 553 1047
+ 552 1751
+ 528 1752
+ 527 1753
+ 530 1443
+ 552 1755
+ 551 1756
+ 217 1757
+ 1754 1758
= 1759 1442
+ 55 1754
+ 51 1758
+ 1761 1762
= 1763 1450
imp 1760 1764
imp 565 1765
+ 542 1066
+ 553 1767
+ 529 1768
+ 528 1769
+ 531 1459
+ 553 1771
+ 552 1772
+ 551 1773
+ 1770 1774
= 1775 8
+ 55 1770
+ 51 1774
+ 1777 1778
= 1779 614
imp 1776 1780
imp 565 1781
all 1782
+ 566 1086
+ 542 1784
+ 530 1785
+ 529 1786
+ 573 1476
+ 542 1788
+ 553 1789
+ 552 1790
+ 1787 1791
= 1792 8
+ 55 1787
+ 51 1791
+ 1794 1795
= 1796 235
imp 1793 1797
imp 619 1798
all 1799
all 1800
+ 595 1107
+ 566 1802
+ 531 1803
+ 530 1804
+ 1805 101
= 1806 8
+ 55 1805
+ 1808 654
= 1809 235
imp 1807 1810
imp 619 1811
all 1812
all 1813
all 1814
spec 670 1741 683
spec 1815 1746 1816
spec 1801 54 1817
spec 1783 1429 1818
spec 1766 0 1819
mp 565 1820 689
+ 1740 1745
= 1822 1428
+ 1753 1757
= 1824 1441
+ 55 1753
+ 51 1757
+ 1826 1827
= 1828 1514
imp 1825 1829
imp 565 1830
+ 1769 1773
= 1832 8
+ 55 1769
+ 51 1773
+ 1834 1835
= 1836 614
imp 1833 1837
imp 565 1838
all 1839
+ 1786 1790
= 1841 8
+ 55 1786
+ 51 1790
+ 1843 1844
= 1845 235
imp 1842 1846
imp 619 1847
all 1848
all 1849
+ 1804 101
= 1851 8
+ 55 1804
+ 1853 654
= 1854 235
imp 1852 1855
imp 619 1856
all 1857
all 1858
all 1859
spec 670 1740 683
spec 1860 1745 1861
spec 1850 54 1862
spec 1840 1428 1863
spec 1831 8 1864
mp 565 1865 689
+ 1739 1744
= 1867 1427
+ 1752 1756
= 1869 1440
+ 55 1752
+ 51 1756
+ 1871 1872
= 1873 1559
imp 1870 1874
imp 565 1875
+ 1768 1772
= 1877 8
+ 55 1768
+ 51 1772
+ 1879 1880
= 1881 614
imp 1878 1882
imp 565 1883
all 1884
+ 1785 1789
= 1886 8
+ 55 1785
+ 51 1789
+ 1888 1889
= 1890 235
imp 1887 1891
imp 619 1892
all 1893
all 1894
+ 1803 101
= 1896 8
+ 55 1803
+ 1898 654
= 1899 235
imp 1897 1900
imp 619 1901
all 1902
all 1903
all 1904
spec 670 1739 683
spec 1905 1744 1906
spec 1895 54 1907
spec 1885 1427 1908
spec 1876 20 1909
mp 565 1910 689
+ 1738 1743
= 1912 1032
+ 1751 1755
= 1914 1048
+ 51 1751
+ 51 1755
+ 1916 1917
= 1918 1604
imp 1915 1919
imp 1352 1920
+ 1767 1771
= 1922 8
+ 51 1767
+ 51 1771
+ 1924 1925
= 1926 1359
imp 1923 1927
imp 1352 1928
all 1929
+ 1784 1788
= 1931 8
+ 51 1784
+ 51 1788
+ 1933 1934
= 1935 235
imp 1932 1936
imp 1364 1937
all 1938
all 1939
+ 1802 101
= 1941 8
+ 51 1802
+ 1943 654
= 1944 235
imp 1942 1945
imp 1364 1946
all 1947
all 1948
all 1949
spec 1384 1738 1385
spec 1950 1743 1951
spec 1940 1 1952
spec 1930 1032 1953
spec 1921 101 1954
mp 1352 1955 1391
+ 51 1047
+ 55 1443
+ 1957 1958
= 1959 1267
imp 1646 1960
imp 924 1961
+ 51 1066
+ 55 1459
+ 1963 1964
= 1965 614
imp 1653 1966
imp 924 1967
all 1968
+ 51 1086
+ 55 1476
+ 1970 1971
= 1972 235
imp 1661 1973
imp 937 1974
all 1975
all 1976
+ 51 1107
+ 1978 945
= 1979 235
imp 1293 1980
imp 937 1981
all 1982
all 1983
all 1984
spec 961 1031 974
spec 1985 1431 1986
spec 1977 54 1987
spec 1969 1031 1988
spec 1962 116 1989
mp 924 1990 980
mp 1644 1991 1705
mp 1913 1956 1992
mp 1868 1911 1993
mp 1823 1866 1994
mp 1750 1821 1995
= 116 1747
= 318 1742
+ 526 1754
= 449 1999
+ 1999 0
= 450 2001
imp 1721 2002
imp 2000 2003
= 473 8
= 474 11
imp 1404 2006
imp 2005 2007
all 2008
= 1015 8
+ 1015 20
= 2011 11
imp 205 2012
imp 2010 2013
all 2014
all 2015
spec 212 318 406
spec 2016 116 2017
spec 2009 1742 2018
spec 2004 1747 2019
= 449 0
+ 551 1432
+ 217 2022
+ 550 2023
+ 55 2024
+ 51 1741
+ 2025 2026
+ 2024 1741
= 2028 1741
+ 552 1444
+ 551 2030
+ 217 2031
+ 2032 1754
= 2033 1754
+ 55 2032
+ 51 1754
+ 2035 2036
= 2037 1761
imp 2034 2038
imp 565 2039
+ 553 1460
+ 552 2041
+ 551 2042
+ 2043 1770
= 2044 8
+ 55 2043
+ 51 1770
+ 2046 2047
= 2048 614
imp 2045 2049
imp 565 2050
all 2051
+ 542 1477
+ 553 2053
+ 552 2054
+ 2055 1787
= 2056 8
+ 55 2055
+ 51 1787
+ 2058 2059
= 2060 235
imp 2057 2061
imp 619 2062
all 2063
all 2064
+ 644 1
+ 620 2066
+ 595 2067
+ 566 2068
+ 542 2069
+ 553 2070
+ 2071 101
= 2072 8
+ 55 2071
+ 2074 654
= 2075 235
imp 2073 2076
imp 619 2077
all 2078
all 2079
all 2080
spec 670 2024 683
spec 2081 1741 2082
spec 2065 54 2083
spec 2052 1741 2084
spec 2040 0 2085
mp 565 2086 689
+ 2023 1740
= 2088 1740
+ 2031 1753
= 2090 1753
+ 51 2031
+ 2092 1826
= 2093 1826
imp 2091 2094
imp 924 2095
+ 2042 1769
= 2097 8
+ 51 2042
+ 2099 1834
= 2100 614
imp 2098 2101
imp 924 2102
all 2103
+ 2054 1786
= 2105 8
+ 51 2054
+ 2107 1843
= 2108 235
imp 2106 2109
imp 937 2110
all 2111
all 2112
+ 2070 101
= 2114 8
+ 51 2070
+ 2116 945
= 2117 235
imp 2115 2118
imp 937 2119
all 2120
all 2121
all 2122
spec 961 2023 974
spec 2123 1740 2124
spec 2113 54 2125
spec 2104 1740 2126
spec 2096 8 2127
mp 924 2128 980
+ 2022 1739
= 2130 1739
+ 2030 1752
= 2132 1752
+ 51 2030
+ 2134 1871
= 2135 1871
imp 2133 2136
imp 924 2137
+ 2041 1768
= 2139 8
+ 51 2041
+ 2141 1879
= 2142 614
imp 2140 2143
imp 924 2144
all 2145
+ 2053 1785
= 2147 8
+ 51 2053
+ 2149 1888
= 2150 235
imp 2148 2151
imp 937 2152
all 2153
all 2154
+ 2069 101
= 2156 8
+ 51 2069
+ 2158 945
= 2159 235
imp 2157 2160
imp 937 2161
all 2162
all 2163
all 2164
spec 961 2022 974
spec 2165 1739 2166
spec 2155 54 2167
spec 2146 1739 2168
spec 2138 20 2169
mp 924 2170 980
+ 1432 1738
= 2172 1738
+ 1444 1751
= 2174 1751
+ 51 1444
+ 2176 1916
= 2177 1916
imp 2175 2178
imp 1352 2179
+ 1460 1767
= 2181 8
+ 51 1460
+ 2183 1924
= 2184 1359
imp 2182 2185
imp 1352 2186
all 2187
+ 1477 1784
= 2189 8
+ 51 1477
+ 2191 1933
= 2192 235
imp 2190 2193
imp 1364 2194
all 2195
all 2196
+ 2068 101
= 2198 8
+ 51 2068
+ 2200 654
= 2201 235
imp 2199 2202
imp 1364 2203
all 2204
all 2205
all 2206
spec 1384 1432 1385
spec 2207 1738 2208
spec 2197 1 2209
spec 2188 1738 2210
spec 2180 101 2211
mp 1352 2212 1391
+ 1431 1031
= 2214 1031
+ 1443 1047
= 2216 1047
+ 1647 1957
= 2218 1957
imp 2217 2219
imp 1352 2220
+ 1459 1066
= 2222 8
+ 1654 1963
= 2224 1359
imp 2223 2225
imp 1352 2226
all 2227
+ 1476 1086
= 2229 8
+ 1662 1970
= 2231 235
imp 2230 2232
imp 1364 2233
all 2234
all 2235
+ 2067 101
= 2237 8
+ 51 2067
+ 2239 654
= 2240 235
imp 2238 2241
imp 1364 2242
all 2243
all 2244
all 2245
spec 1384 1431 1385
spec 2246 1031 2247
spec 2236 1 2248
spec 2228 1031 2249
spec 2221 116 2250
mp 1352 2251 1391
+ 1037 543
= 2253 543
+ 1052 567
= 2255 567
+ 1674 1312
= 2257 1312
imp 2256 2258
imp 1352 2259
+ 1071 596
= 2261 8
+ 1679 1320
= 2263 1359
imp 2262 2264
imp 1352 2265
all 2266
+ 1091 621
= 2268 8
+ 1685 1329
= 2270 235
imp 2269 2271
imp 1364 2272
all 2273
all 2274
+ 2066 101
= 2276 8
+ 51 2066
+ 2278 654
= 2279 235
imp 2277 2280
imp 1364 2281
all 2282
all 2283
all 2284
spec 1384 1037 1385
spec 2285 543 2286
spec 2275 1 2287
spec 2267 543 2288
spec 2260 225 2289
mp 1352 2290 1391
+ 1353 925
= 2292 925
imp 924 2293
imp 1352 2294
= 923 8
= 2292 1359
imp 2296 2297
imp 1352 2298
all 2299
= 2292 235
imp 2296 2301
imp 1364 2302
all 2303
all 2304
+ 1 101
= 2306 8
+ 1353 654
= 2308 235
imp 2307 2309
imp 1364 2310
all 2311
all 2312
all 2313
spec 1384 1 1385
spec 2314 54 2315
spec 2305 1 2316
spec 2300 54 2317
spec 2295 224 2318
mp 1352 2319 1391
mp 924 2320 980
mp 2254 2291 2321
mp 2215 2252 2322
mp 2173 2213 2323
mp 2131 2171 2324
mp 2089 2129 2325
mp 2029 2087 2326
= 310 2026
= 0 2025
+ 526 2032
= 8 2330
= 448 0
+ 2330 0
= 449 2333
imp 2332 2334
imp 2331 2335
= 472 0
= 473 11
imp 2337 2338
imp 40 2339
all 2340
spec 212 0 406
spec 211 310 2342
spec 2341 2025 2343
spec 2336 2026 2344
= 0 2330
= 2330 0
add0 0
law 2348
+ 0 2024
+ 8 2032
= 2351 11
= 2032 0
add0 1
law 2354
+ 1 2023
+ 1 2031
= 2357 5
= 2031 0
+ 1 2022
+ 1 2030
= 2361 5
= 2030 0
+ 1 1432
+ 1 1444
= 2365 5
= 1444 0
+ 1 1431
+ 1 1443
= 2369 5
= 1443 0
+ 1 1037
+ 1 1052
= 2373 5
= 1052 0
= 1052 2
spec 52 224 406
refl 1037
law 2378
subst 2376 542 1 2377 2379
subst 2375 1351 1 2355 2380
refl 2372
law 2382
subst 2374 1037 1 2381 2383
+ 0 1052
= 1443 2385
spec 52 225 406
refl 1431
law 2388
subst 2386 553 1 2387 2389
subst 2371 2372 1351 2384 2390
subst 2371 1351 1 2355 2391
refl 2368
law 2393
subst 2370 1431 1 2392 2394
+ 0 1443
= 1444 2396
spec 52 116 406
refl 1432
law 2399
subst 2397 552 1 2398 2400
subst 2367 2368 1351 2395 2401
subst 2367 1351 1 2355 2402
refl 2364
law 2404
subst 2366 1432 1 2403 2405
+ 0 1444
= 2030 2407
spec 52 101 406
refl 2022
law 2410
subst 2408 551 1 2409 2411
subst 2363 2364 1351 2406 2412
subst 2363 1351 1 2355 2413
refl 2360
law 2415
subst 2362 2022 1 2414 2416
+ 0 2030
= 2031 2418
spec 52 20 406
refl 2023
law 2421
subst 2419 217 1 2420 2422
subst 2359 2360 1351 2417 2423
subst 2359 1351 1 2355 2424
refl 2356
law 2426
subst 2358 2023 1 2425 2427
+ 0 2031
= 2032 2429
spec 52 8 406
refl 2024
law 2432
subst 2430 550 1 2431 2433
subst 2353 2356 1351 2428 2434
subst 2353 1351 1 2355 2435
refl 2350
law 2437
subst 2352 2024 1 2436 2438
+ 0 2032
= 2330 2440
spec 56 0 406
refl 2025
law 2443
subst 2441 55 0 2442 2444
subst 2347 2350 2 2439 2445
subst 2347 2 0 2349 2446
subst 2346 2025 0 2447 2444
mp 2329 2345 2448
+ 527 2022
+ 526 2450
+ 51 2451
+ 217 1739
+ 550 2453
+ 51 2454
+ 2452 2455
+ 2451 2454
= 2457 1741
+ 528 2030
+ 527 2459
+ 551 1752
+ 217 2461
+ 2460 2462
= 2463 1754
+ 51 2460
+ 51 2462
+ 2465 2466
= 2467 2036
imp 2464 2468
imp 1352 2469
+ 529 2041
+ 528 2471
+ 552 1768
+ 551 2473
+ 2472 2474
= 2475 8
+ 51 2472
+ 51 2474
+ 2477 2478
= 2479 1359
imp 2476 2480
imp 1352 2481
all 2482
+ 530 2053
+ 529 2484
+ 553 1785
+ 552 2486
+ 2485 2487
= 2488 8
+ 51 2485
+ 51 2487
+ 2490 2491
= 2492 235
imp 2489 2493
imp 1364 2494
all 2495
all 2496
+ 531 2069
+ 530 2498
+ 2499 101
= 2500 8
+ 51 2499
+ 2502 654
= 2503 235
imp 2501 2504
imp 1364 2505
all 2506
all 2507
all 2508
spec 1384 2451 1385
spec 2509 2454 2510
spec 2497 1 2511
spec 2483 1741 2512
spec 2470 0 2513
mp 1352 2514 1391
+ 2450 2453
= 2516 1740
+ 2459 2461
= 2518 1753
+ 55 2459
+ 51 2461
+ 2520 2521
= 2522 1826
imp 2519 2523
imp 565 2524
+ 2471 2473
= 2526 8
+ 55 2471
+ 51 2473
+ 2528 2529
= 2530 614
imp 2527 2531
imp 565 2532
all 2533
+ 2484 2486
= 2535 8
+ 55 2484
+ 51 2486
+ 2537 2538
= 2539 235
imp 2536 2540
imp 619 2541
all 2542
all 2543
+ 2498 101
= 2545 8
+ 55 2498
+ 2547 654
= 2548 235
imp 2546 2549
imp 619 2550
all 2551
all 2552
all 2553
spec 670 2450 683
spec 2554 2453 2555
spec 2544 54 2556
spec 2534 1740 2557
spec 2525 8 2558
mp 565 2559 689
+ 55 2030
+ 51 1752
+ 2561 2562
= 2563 1871
imp 2133 2564
imp 565 2565
+ 55 2041
+ 51 1768
+ 2567 2568
= 2569 614
imp 2140 2570
imp 565 2571
all 2572
+ 55 2053
+ 51 1785
+ 2574 2575
= 2576 235
imp 2148 2577
imp 619 2578
all 2579
all 2580
+ 55 2069
+ 2582 654
= 2583 235
imp 2157 2584
imp 619 2585
all 2586
all 2587
all 2588
spec 670 2022 683
spec 2589 1739 2590
spec 2581 54 2591
spec 2573 1739 2592
spec 2566 20 2593
mp 565 2594 689
mp 2131 2595 2324
mp 2517 2560 2596
mp 2458 2515 2597
= 54 2455
= 309 2452
+ 550 2460
= 447 2601
= 54 0
+ 2601 0
= 448 2604
imp 2603 2605
imp 2602 2606
= 471 8
= 472 11
imp 2603 2609
imp 2608 2610
all 2611
= 1013 8
+ 1013 20
= 2614 11
imp 205 2615
imp 2613 2616
all 2617
all 2618
spec 212 309 406
spec 2619 54 2620
spec 2612 2452 2621
spec 2607 2455 2622
= 447 0
+ 526 2023
+ 51 2625
+ 550 2450
+ 51 2627
+ 2626 2628
+ 2625 2627
= 2630 2451
+ 527 2031
+ 217 2459
+ 2632 2633
= 2634 2460
+ 51 2632
+ 51 2633
+ 2636 2637
= 2638 2465
imp 2635 2639
imp 1352 2640
+ 528 2042
+ 551 2471
+ 2642 2643
= 2644 8
+ 51 2642
+ 51 2643
+ 2646 2647
= 2648 1359
imp 2645 2649
imp 1352 2650
all 2651
+ 529 2054
+ 552 2484
+ 2653 2654
= 2655 8
+ 51 2653
+ 51 2654
+ 2657 2658
= 2659 235
imp 2656 2660
imp 1364 2661
all 2662
all 2663
+ 530 2070
+ 2665 101
= 2666 8
+ 51 2665
+ 2668 654
= 2669 235
imp 2667 2670
imp 1364 2671
all 2672
all 2673
all 2674
spec 1384 2625 1385
spec 2675 2627 2676
spec 2664 1 2677
spec 2652 2451 2678
spec 2641 0 2679
mp 1352 2680 1391
+ 2023 2450
= 2682 2450
+ 2031 2459
= 2684 2459
+ 55 2031
+ 51 2459
+ 2686 2687
= 2688 2520
imp 2685 2689
imp 565 2690
+ 2042 2471
= 2692 8
+ 55 2042
+ 51 2471
+ 2694 2695
= 2696 614
imp 2693 2697
imp 565 2698
all 2699
+ 2054 2484
= 2701 8
+ 55 2054
+ 51 2484
+ 2703 2704
= 2705 235
imp 2702 2706
imp 619 2707
all 2708
all 2709
+ 55 2070
+ 2711 654
= 2712 235
imp 2115 2713
imp 619 2714
all 2715
all 2716
all 2717
spec 670 2023 683
spec 2718 2450 2719
spec 2710 54 2720
spec 2700 2450 2721
spec 2691 8 2722
mp 565 2723 689
+ 2022 2022
= 2725 2022
+ 2030 2030
= 2727 2030
+ 2134 2561
= 2729 2561
imp 2728 2730
imp 924 2731
+ 2041 2041
= 2733 8
+ 2141 2567
= 2735 614
imp 2734 2736
imp 924 2737
all 2738
+ 2053 2053
= 2740 8
+ 2149 2574
= 2742 235
imp 2741 2743
imp 937 2744
all 2745
all 2746
spec 2165 2022 2166
spec 2747 54 2748
spec 2739 2022 2749
spec 2732 20 2750
mp 924 2751 980
+ 1432 1432
= 2753 1432
+ 1444 1444
= 2755 1444
+ 2176 2176
= 2757 2176
imp 2756 2758
imp 1352 2759
+ 1460 1460
= 2761 8
+ 2183 2183
= 2763 1359
imp 2762 2764
imp 1352 2765
all 2766
+ 1477 1477
= 2768 8
+ 2191 2191
= 2770 235
imp 2769 2771
imp 1364 2772
all 2773
all 2774
spec 2207 1432 2208
spec 2775 1 2776
spec 2767 1432 2777
spec 2760 101 2778
mp 1352 2779 1391
+ 1431 1431
= 2781 1431
+ 1443 1443
= 2783 1443
+ 1647 1647
= 2785 1647
imp 2784 2786
imp 1352 2787
+ 1459 1459
= 2789 8
+ 1654 1654
= 2791 1359
imp 2790 2792
imp 1352 2793
all 2794
+ 1476 1476
= 2796 8
+ 1662 1662
= 2798 235
imp 2797 2799
imp 1364 2800
all 2801
all 2802
spec 2246 1431 2247
spec 2803 1 2804
spec 2795 1431 2805
spec 2788 116 2806
mp 1352 2807 1391
+ 1037 1037
= 2809 1037
+ 1052 1052
= 2811 1052
+ 1674 1674
= 2813 1674
imp 2812 2814
imp 1352 2815
+ 1071 1071
= 2817 8
+ 1679 1679
= 2819 1359
imp 2818 2820
imp 1352 2821
all 2822
+ 1091 1091
= 2824 8
+ 1685 1685
= 2826 235
imp 2825 2827
imp 1364 2828
all 2829
all 2830
spec 2285 1037 2286
spec 2831 1 2832
spec 2823 1037 2833
spec 2816 225 2834
mp 1352 2835 1391
+ 1353 1353
= 2837 1353
imp 1352 2838
imp 1352 2839
= 1351 8
= 2837 1359
imp 2841 2842
imp 1352 2843
all 2844
= 2837 235
imp 2841 2846
imp 1364 2847
all 2848
all 2849
spec 2314 1 2315
spec 2850 1 2851
spec 2845 1 2852
spec 2840 224 2853
mp 1352 2854 1391
mp 1352 2855 1391
mp 2810 2836 2856
mp 2782 2808 2857
mp 2754 2780 2858
mp 2726 2752 2859
mp 2683 2724 2860
mp 2631 2681 2861
= 20 2628
= 8 2626
+ 550 2632
= 20 2865
+ 2865 0
= 447 2867
imp 403 2868
imp 2866 2869
= 471 11
imp 1715 2871
imp 204 2872
all 2873
= 116 8
= 122 11
imp 205 2876
imp 2875 2877
all 2878
all 2879
spec 212 8 406
spec 2880 20 2881
spec 2874 2626 2882
spec 2870 2628 2883
= 0 2865
= 2865 0
+ 1 8
spec 6 8 406
+ 1 2625
+ 1 2632
= 2890 5
= 2632 0
+ 8 1
add0 8
law 2894
+ 8 2023
+ 20 2031
= 2897 28
refl 2896
law 2899
subst 2898 2023 1 2425 2900
= 2632 2429
spec 56 8 406
refl 2625
law 2904
subst 2902 526 8 2903 2905
subst 2892 2896 2893 2901 2906
subst 2892 2893 8 2895 2907
refl 2889
law 2909
subst 2891 2625 8 2908 2910
+ 0 2632
= 2865 2912
spec 52 0 406
refl 2626
law 2915
subst 2913 51 1 2914 2916
subst 2886 2889 2887 2911 2917
subst 2886 2887 8 2888 2918
subst 2885 2626 8 2919 2916
mp 2864 2884 2920
+ 550 2633
= 0 2922
= 2922 0
+ 1 20
spec 6 20 406
+ 1 2627
+ 1 2633
= 2928 5
= 2633 0
+ 1 2450
+ 1 2459
= 2932 5
= 2459 0
+ 20 1
add0 20
law 2936
+ 20 2022
+ 101 2030
= 2939 102
refl 2938
law 2941
subst 2940 2022 1 2414 2942
= 2459 2418
spec 56 20 406
refl 2450
law 2946
subst 2944 527 20 2945 2947
subst 2934 2938 2935 2943 2948
subst 2934 2935 20 2937 2949
refl 2931
law 2951
subst 2933 2450 20 2950 2952
+ 0 2459
= 2633 2954
refl 2627
law 2956
subst 2955 550 1 2431 2957
subst 2930 2931 2925 2953 2958
subst 2930 2925 20 2926 2959
refl 2927
law 2961
subst 2929 2627 20 2960 2962
+ 0 2633
= 2922 2964
refl 2628
law 2966
subst 2965 51 1 2914 2967
subst 2924 2927 2925 2963 2968
subst 2924 2925 20 2926 2969
subst 2923 2628 20 2970 2967
mp 2863 2921 2971
subst 2624 2629 2452 2862 2972
mp 2600 2623 2973
= 54 2454
+ 550 0
= 54 2976
imp 2603 2977
spec 222 0 406
spec 221 54 2979
spec 2978 2454 2980
= 54 2453
= 54 218
imp 2603 2983
+ 551 0
= 8 2985
imp 93 2986
all 2987
spec 222 8 406
spec 2988 54 2989
spec 2984 2453 2990
= 54 1739
= 54 2985
imp 2603 2993
+ 552 0
= 8 2995
imp 93 2996
all 2997
spec 222 20 406
spec 2998 54 2999
spec 2994 1739 3000
= 54 1738
= 54 2995
imp 2603 3003
+ 553 0
= 8 3005
imp 93 3006
all 3007
spec 222 101 406
spec 3008 54 3009
spec 3004 1738 3010
= 54 1031
= 54 3005
imp 2603 3013
+ 542 0
= 8 3015
imp 93 3016
all 3017
spec 222 116 406
spec 3018 54 3019
spec 3014 1031 3020
= 54 543
= 54 3015
imp 2603 3023
+ 566 0
= 8 3025
imp 93 3026
all 3027
spec 222 225 406
spec 3028 54 3029
spec 3024 543 3030
= 54 54
= 54 3025
imp 2603 3033
+ 595 0
= 8 3035
imp 93 3036
all 3037
spec 222 224 406
spec 3038 54 3039
spec 3034 54 3040
refl 54
law 3042
mp 3032 3041 3043
mp 3022 3031 3044
mp 3012 3021 3045
mp 3002 3011 3046
mp 2992 3001 3047
mp 2982 2991 3048
mp 2975 2981 3049
mp 2599 2974 3050
subst 2332 2456 2026 2598 3051
mp 2328 2449 3052
subst 2021 2027 1742 2327 3053
mp 1998 2020 3054
+ 550 1758
= 0 3056
= 3056 0
+ 1 116
spec 6 116 406
+ 1 1746
+ 1 1758
= 3062 5
= 1758 0
+ 1 1745
+ 1 1757
= 3066 5
= 1757 0
+ 1 1744
+ 1 1756
= 3070 5
= 1756 0
+ 1 1743
+ 1 1755
= 3074 5
= 1755 0
+ 116 1
add0 116
law 3078
+ 116 1431
+ 225 1443
+ 225 0
= 3081 3082
refl 3080
law 3084
subst 3083 1431 1 2392 3085
= 1755 2396
spec 56 116 406
refl 1743
law 3089
subst 3087 529 116 3088 3090
subst 3076 3080 3077 3086 3091
subst 3076 3077 116 3079 3092
refl 3073
law 3094
subst 3075 1743 116 3093 3095
+ 0 1755
= 1756 3097
refl 1744
law 3099
subst 3098 551 1 2409 3100
subst 3072 3073 3059 3096 3101
subst 3072 3059 116 3060 3102
refl 3069
law 3104
subst 3071 1744 116 3103 3105
+ 0 1756
= 1757 3107
refl 1745
law 3109
subst 3108 217 1 2420 3110
subst 3068 3069 3059 3106 3111
subst 3068 3059 116 3060 3112
refl 3065
law 3114
subst 3067 1745 116 3113 3115
+ 0 1757
= 1758 3117
refl 1746
law 3119
subst 3118 550 1 2431 3120
subst 3064 3065 3059 3116 3121
subst 3064 3059 116 3060 3122
refl 3061
law 3124
subst 3063 1746 116 3123 3125
+ 0 1758
= 3056 3127
refl 1747
law 3129
subst 3128 51 1 2914 3130
subst 3058 3061 3059 3126 3131
subst 3058 3059 116 3060 3132
subst 3057 1747 116 3133 3130
mp 1997 3055 3134
subst 1737 1748 1430 1996 3135
mp 1712 1736 3136
+ 550 1447
= 0 3138
= 3138 0
spec 6 101 406
+ 1 1435
+ 1 1447
= 3143 5
= 1447 0
+ 1 1434
+ 1 1446
= 3147 5
= 1446 0
+ 1 1433
+ 1 1445
= 3151 5
= 1445 0
+ 101 1
add0 101
law 3155
+ 101 1432
+ 116 1444
= 3158 117
refl 3157
law 3160
subst 3159 1432 1 2403 3161
= 1445 2407
spec 56 101 406
refl 1433
law 3165
subst 3163 528 101 3164 3166
subst 3153 3157 3154 3162 3167
subst 3153 3154 101 3156 3168
refl 3150
law 3170
subst 3152 1433 101 3169 3171
+ 0 1445
= 1446 3173
refl 1434
law 3175
subst 3174 217 1 2420 3176
subst 3149 3150 2306 3172 3177
subst 3149 2306 101 3141 3178
refl 3146
law 3180
subst 3148 1434 101 3179 3181
+ 0 1446
= 1447 3183
refl 1435
law 3185
subst 3184 550 1 2431 3186
subst 3145 3146 2306 3182 3187
subst 3145 2306 101 3141 3188
refl 3142
law 3190
subst 3144 1435 101 3189 3191
+ 0 1447
= 3138 3193
refl 1436
law 3195
subst 3194 51 1 2914 3196
subst 3140 3142 2306 3192 3197
subst 3140 2306 101 3141 3198
subst 3139 1436 101 3199 3196
mp 1711 3137 3200
subst 1426 1437 1036 1710 3201
mp 1401 1425 3202
+ 550 1057
= 0 3204
= 3204 0
spec 6 225 406
+ 1 1042
+ 1 1057
= 3209 5
= 1057 0
+ 1 1041
+ 1 1056
= 3213 5
= 1056 0
+ 1 1040
+ 1 1055
= 3217 5
= 1055 0
+ 1 1039
+ 1 1054
= 3221 5
= 1054 0
+ 1 1038
+ 1 1053
= 3225 5
= 1053 0
+ 225 1
add0 225
law 3229
+ 225 1037
+ 224 1052
+ 224 0
= 3232 3233
refl 3231
law 3235
subst 3234 1037 1 2381 3236
= 1053 2385
spec 56 225 406
refl 1038
law 3240
subst 3238 530 225 3239 3241
subst 3227 3231 3228 3237 3242
subst 3227 3228 225 3230 3243
refl 3224
law 3245
subst 3226 1038 225 3244 3246
+ 0 1053
= 1054 3248
refl 1039
law 3250
subst 3249 552 1 2398 3251
subst 3223 3224 962 3247 3252
subst 3223 962 225 3207 3253
refl 3220
law 3255
subst 3222 1039 225 3254 3256
+ 0 1054
= 1055 3258
refl 1040
law 3260
subst 3259 551 1 2409 3261
subst 3219 3220 962 3257 3262
subst 3219 962 225 3207 3263
refl 3216
law 3265
subst 3218 1040 225 3264 3266
+ 0 1055
= 1056 3268
refl 1041
law 3270
subst 3269 217 1 2420 3271
subst 3215 3216 962 3267 3272
subst 3215 962 225 3207 3273
refl 3212
law 3275
subst 3214 1041 225 3274 3276
+ 0 1056
= 1057 3278
refl 1042
law 3280
subst 3279 550 1 2431 3281
subst 3211 3212 962 3277 3282
subst 3211 962 225 3207 3283
refl 3208
law 3285
subst 3210 1042 225 3284 3286
+ 0 1057
= 3204 3288
refl 1043
law 3290
subst 3289 51 1 2914 3291
subst 3206 3208 962 3287 3292
subst 3206 962 225 3207 3293
subst 3205 1043 225 3294 3291
mp 1400 3203 3295
subst 1030 1044 549 1399 3296
mp 999 1029 3297
+ 54 224
+ 54 246
= 3300 0
+ 531 1
+ 553 3302
+ 552 3303
+ 551 3304
+ 217 3305
+ 550 3306
+ 51 3307
+ 2455 3308
+ 2454 3307
= 3310 559
+ 573 1
+ 542 3312
+ 553 3313
+ 552 3314
+ 551 3315
+ 217 3316
+ 2462 3317
= 3318 579
+ 51 3317
+ 2466 3320
= 3321 589
imp 3319 3322
imp 1352 3323
+ 602 1
+ 566 3325
+ 542 3326
+ 553 3327
+ 552 3328
+ 551 3329
+ 2474 3330
= 3331 8
+ 51 3330
+ 2478 3333
= 3334 1359
imp 3332 3335
imp 1352 3336
all 3337
+ 627 1
+ 595 3339
+ 566 3340
+ 542 3341
+ 553 3342
+ 552 3343
+ 2487 3344
= 3345 8
+ 51 3344
+ 2491 3347
= 3348 235
imp 3346 3349
imp 1364 3350
all 3351
all 3352
+ 542 1803
+ 553 3354
+ 3355 101
= 3356 8
+ 51 3355
+ 3358 654
= 3359 235
imp 3357 3360
imp 1364 3361
all 3362
all 3363
all 3364
spec 1384 2454 1385
spec 3365 3307 3366
spec 3353 1 3367
spec 3338 559 3368
spec 3324 0 3369
mp 1352 3370 1391
+ 2453 3306
= 3372 558
+ 2461 3316
= 3374 578
+ 51 3316
+ 2521 3376
= 3377 696
imp 3375 3378
imp 1352 3379
+ 2473 3329
= 3381 8
+ 51 3329
+ 2529 3383
= 3384 1359
imp 3382 3385
imp 1352 3386
all 3387
+ 2486 3343
= 3389 8
+ 51 3343
+ 2538 3391
= 3392 235
imp 3390 3393
imp 1364 3394
all 3395
all 3396
+ 3354 101
= 3398 8
+ 51 3354
+ 3400 654
= 3401 235
imp 3399 3402
imp 1364 3403
all 3404
all 3405
all 3406
spec 1384 2453 1385
spec 3407 3306 3408
spec 3397 1 3409
spec 3388 558 3410
spec 3380 8 3411
mp 1352 3412 1391
+ 1739 3305
= 3414 557
+ 1752 3315
= 3416 577
+ 51 3315
+ 2562 3418
= 3419 742
imp 3417 3420
imp 1352 3421
+ 1768 3328
= 3423 8
+ 51 3328
+ 2568 3425
= 3426 1359
imp 3424 3427
imp 1352 3428
all 3429
+ 1785 3342
= 3431 8
+ 51 3342
+ 2575 3433
= 3434 235
imp 3432 3435
imp 1364 3436
all 3437
all 3438
+ 51 1803
+ 3440 654
= 3441 235
imp 1897 3442
imp 1364 3443
all 3444
all 3445
all 3446
spec 1384 1739 1385
spec 3447 3305 3448
spec 3439 1 3449
spec 3430 557 3450
spec 3422 20 3451
mp 1352 3452 1391
+ 1738 3304
= 3454 556
+ 1751 3314
= 3456 576
+ 51 3314
+ 1916 3458
= 3459 788
imp 3457 3460
imp 1352 3461
+ 1767 3327
= 3463 8
+ 51 3327
+ 1924 3465
= 3466 1359
imp 3464 3467
imp 1352 3468
all 3469
+ 1784 3341
= 3471 8
+ 51 3341
+ 1933 3473
= 3474 235
imp 3472 3475
imp 1364 3476
all 3477
all 3478
spec 1950 3304 1951
spec 3479 1 3480
spec 3470 556 3481
spec 3462 101 3482
mp 1352 3483 1391
+ 1031 3303
= 3485 555
+ 1047 3313
= 3487 575
+ 51 3313
+ 1957 3489
= 3490 834
imp 3488 3491
imp 1352 3492
+ 1066 3326
= 3494 8
+ 51 3326
+ 1963 3496
= 3497 1359
imp 3495 3498
imp 1352 3499
all 3500
+ 1086 3340
= 3502 8
+ 51 3340
+ 1970 3504
= 3505 235
imp 3503 3506
imp 1364 3507
all 3508
all 3509
+ 1978 654
= 3511 235
imp 1293 3512
imp 1364 3513
all 3514
all 3515
all 3516
spec 1384 1031 1385
spec 3517 3303 3518
spec 3510 1 3519
spec 3501 555 3520
spec 3493 116 3521
mp 1352 3522 1391
+ 543 3302
= 3524 554
+ 567 3312
= 3526 574
+ 51 3312
+ 1312 3528
= 3529 880
imp 3527 3530
imp 1352 3531
+ 596 3325
= 3533 8
+ 51 3325
+ 1320 3535
= 3536 1359
imp 3534 3537
imp 1352 3538
all 3539
+ 621 3339
= 3541 8
+ 51 3339
+ 1329 3543
= 3544 235
imp 3542 3545
imp 1364 3546
all 3547
all 3548
spec 1698 3302 1699
spec 3549 1 3550
spec 3540 554 3551
spec 3532 225 3552
mp 1352 3553 1391
+ 55 1
+ 925 3555
= 3556 926
imp 565 3557
imp 924 3558
= 3556 614
imp 1358 3560
imp 924 3561
all 3562
= 3556 235
imp 1358 3564
imp 937 3565
all 3566
all 3567
spec 952 1 975
spec 3568 54 3569
spec 3563 54 3570
spec 3559 224 3571
mp 924 3572 980
mp 565 3573 689
mp 3525 3554 3574
mp 3486 3523 3575
mp 3455 3484 3576
mp 3415 3453 3577
mp 3373 3413 3578
mp 3311 3371 3579
= 224 3308
+ 550 2462
= 54 3582
+ 3582 0
= 3300 3584
imp 1410 3585
imp 3583 3586
= 54 8
= 262 0
+ 54 262
= 3590 11
imp 3589 3591
imp 3588 3592
all 3593
+ 54 20
= 3595 11
imp 205 3596
imp 3588 3597
all 3598
all 3599
spec 212 54 406
spec 3600 224 3601
spec 3594 2455 3602
spec 3587 3308 3603
mp 2599 3604 3050
+ 550 3317
= 0 3606
= 3606 0
+ 1 224
spec 6 224 406
+ 1 3307
+ 1 3317
= 3612 5
= 3317 0
+ 1 3306
+ 1 3316
= 3616 5
= 3316 0
+ 1 3305
+ 1 3315
= 3620 5
= 3315 0
+ 1 3304
+ 1 3314
= 3624 5
= 3314 0
+ 1 3303
+ 1 3313
= 3628 5
= 3313 0
+ 1 3302
+ 1 3312
= 3632 5
= 3312 0
+ 224 1
add0 224
law 3636
= 3312 2
spec 56 224 406
refl 3302
law 3640
subst 3638 531 224 3639 3641
subst 3634 3635 224 3637 3642
refl 3631
law 3644
subst 3633 3302 224 3643 3645
+ 0 3312
= 3313 3647
refl 3303
law 3649
subst 3648 553 1 2387 3650
subst 3630 3631 3609 3646 3651
subst 3630 3609 224 3610 3652
refl 3627
law 3654
subst 3629 3303 224 3653 3655
+ 0 3313
= 3314 3657
refl 3304
law 3659
subst 3658 552 1 2398 3660
subst 3626 3627 3609 3656 3661
subst 3626 3609 224 3610 3662
refl 3623
law 3664
subst 3625 3304 224 3663 3665
+ 0 3314
= 3315 3667
refl 3305
law 3669
subst 3668 551 1 2409 3670
subst 3622 3623 3609 3666 3671
subst 3622 3609 224 3610 3672
refl 3619
law 3674
subst 3621 3305 224 3673 3675
+ 0 3315
= 3316 3677
refl 3306
law 3679
subst 3678 217 1 2420 3680
subst 3618 3619 3609 3676 3681
subst 3618 3609 224 3610 3682
refl 3615
law 3684
subst 3617 3306 224 3683 3685
+ 0 3316
= 3317 3687
refl 3307
law 3689
subst 3688 550 1 2431 3690
subst 3614 3615 3609 3686 3691
subst 3614 3609 224 3610 3692
refl 3611
law 3694
subst 3613 3307 224 3693 3695
+ 0 3317
= 3606 3697
refl 3308
law 3699
subst 3698 51 1 2914 3700
subst 3608 3611 3609 3696 3701
subst 3608 3609 224 3610 3702
subst 3607 3308 224 3703 3700
mp 3581 3605 3704
subst 3301 3309 560 3580 3705
spec 215 224 406
subst 1002 3299 560 3706 3707
mp 998 3298 3708
subst 541 561 539 997 3709
refl 516
law 3711
subst 540 516 539 3710 3712
+ 51 2024
+ 539 3714
+ 538 2024
= 3716 538
+ 586 2032
= 3718 586
+ 51 2032
+ 591 3720
= 3721 591
imp 3719 3722
imp 565 3723
+ 602 532
+ 573 3725
+ 531 3726
+ 530 3727
+ 529 3728
+ 528 3729
+ 3730 2043
= 3731 8
+ 55 3730
+ 51 2043
+ 3733 3734
= 3735 614
imp 3732 3736
imp 565 3737
all 3738
+ 627 532
+ 602 3740
+ 573 3741
+ 531 3742
+ 530 3743
+ 529 3744
+ 3745 2055
= 3746 8
+ 55 3745
+ 51 2055
+ 3748 3749
= 3750 235
imp 3747 3751
imp 619 3752
all 3753
all 3754
* 54 301
+ 3756 532
+ 627 3757
+ 602 3758
+ 573 3759
+ 531 3760
+ 530 3761
+ 3762 101
= 3763 8
+ 55 3762
+ 3765 654
= 3766 235
imp 3764 3767
imp 619 3768
all 3769
all 3770
all 3771
spec 670 538 683
spec 3772 2024 3773
spec 3755 54 3774
spec 3739 538 3775
spec 3724 0 3776
mp 565 3777 689
+ 537 2023
= 3779 537
+ 585 2031
= 3781 585
+ 698 2092
= 3783 698
imp 3782 3784
imp 565 3785
+ 3729 2042
= 3787 8
+ 55 3729
+ 3789 2099
= 3790 614
imp 3788 3791
imp 565 3792
all 3793
+ 3744 2054
= 3795 8
+ 55 3744
+ 3797 2107
= 3798 235
imp 3796 3799
imp 619 3800
all 3801
all 3802
+ 3761 101
= 3804 8
+ 55 3761
+ 3806 654
= 3807 235
imp 3805 3808
imp 619 3809
all 3810
all 3811
all 3812
spec 670 537 683
spec 3813 2023 3814
spec 3803 54 3815
spec 3794 537 3816
spec 3786 8 3817
mp 565 3818 689
+ 536 2022
= 3820 536
+ 584 2030
= 3822 584
+ 744 2134
= 3824 744
imp 3823 3825
imp 565 3826
+ 3728 2041
= 3828 8
+ 55 3728
+ 3830 2141
= 3831 614
imp 3829 3832
imp 565 3833
all 3834
+ 3743 2053
= 3836 8
+ 55 3743
+ 3838 2149
= 3839 235
imp 3837 3840
imp 619 3841
all 3842
all 3843
+ 3760 101
= 3845 8
+ 55 3760
+ 3847 654
= 3848 235
imp 3846 3849
imp 619 3850
all 3851
all 3852
all 3853
spec 670 536 683
spec 3854 2022 3855
spec 3844 54 3856
spec 3835 536 3857
spec 3827 20 3858
mp 565 3859 689
+ 535 1432
= 3861 535
+ 583 1444
= 3863 583
+ 790 2176
= 3865 790
imp 3864 3866
imp 565 3867
+ 3727 1460
= 3869 8
+ 55 3727
+ 3871 2183
= 3872 614
imp 3870 3873
imp 565 3874
all 3875
+ 3742 1477
= 3877 8
+ 55 3742
+ 3879 2191
= 3880 235
imp 3878 3881
imp 619 3882
all 3883
all 3884
+ 3759 101
= 3886 8
+ 55 3759
+ 3888 654
= 3889 235
imp 3887 3890
imp 619 3891
all 3892
all 3893
all 3894
spec 670 535 683
spec 3895 1432 3896
spec 3885 54 3897
spec 3876 535 3898
spec 3868 101 3899
mp 565 3900 689
+ 534 1431
= 3902 534
+ 582 1443
= 3904 582
+ 836 1647
= 3906 836
imp 3905 3907
imp 565 3908
+ 3726 1459
= 3910 8
+ 55 3726
+ 3912 1654
= 3913 614
imp 3911 3914
imp 565 3915
all 3916
+ 3741 1476
= 3918 8
+ 55 3741
+ 3920 1662
= 3921 235
imp 3919 3922
imp 619 3923
all 3924
all 3925
+ 3758 101
= 3927 8
+ 55 3758
+ 3929 654
= 3930 235
imp 3928 3931
imp 619 3932
all 3933
all 3934
all 3935
spec 670 534 683
spec 3936 1431 3937
spec 3926 54 3938
spec 3917 534 3939
spec 3909 116 3940
mp 565 3941 689
+ 533 1037
= 3943 533
+ 581 1052
= 3945 581
+ 882 1674
= 3947 882
imp 3946 3948
imp 565 3949
+ 3725 1071
= 3951 8
+ 55 3725
+ 3953 1679
= 3954 614
imp 3952 3955
imp 565 3956
all 3957
+ 3740 1091
= 3959 8
+ 55 3740
+ 3961 1685
= 3962 235
imp 3960 3963
imp 619 3964
all 3965
all 3966
+ 3757 101
= 3968 8
+ 55 3757
+ 3970 654
= 3971 235
imp 3969 3972
imp 619 3973
all 3974
all 3975
all 3976
spec 670 533 683
spec 3977 1037 3978
spec 3967 54 3979
spec 3958 533 3980
spec 3950 225 3981
mp 565 3982 689
+ 532 1
= 3984 532
+ 928 1353
= 3986 928
imp 3985 3987
imp 565 3988
= 3984 8
= 3986 614
imp 3990 3991
imp 565 3992
all 3993
= 3986 235
imp 3990 3995
imp 619 3996
all 3997
all 3998
+ 532 101
= 4000 8
+ 928 654
= 4002 235
imp 4001 4003
imp 619 4004
all 4005
all 4006
all 4007
spec 670 532 683
spec 4008 1 4009
spec 3999 54 4010
spec 3994 532 4011
spec 3989 224 4012
mp 565 4013 689
spec 3 532 406
mp 3985 4014 4015
mp 3944 3983 4016
mp 3903 3942 4017
mp 3862 3901 4018
mp 3821 3860 4019
mp 3780 3819 4020
mp 3717 3778 4021
= 1 3714
= 517 539
+ 526 586
= 436 4025
= 1 0
+ 4025 0
= 524 4028
imp 4027 4029
imp 4026 4030
= 469 8
+ 469 1
= 4033 11
imp 4027 4034
imp 4032 4035
all 4036
= 499 8
+ 499 20
= 4039 11
imp 205 4040
imp 4038 4041
all 4042
all 4043
spec 212 517 406
spec 4044 1 4045
spec 4037 539 4046
spec 4031 3714 4047
= 436 0
+ 54 445
+ 54 435
= 4051 0
+ 530 554
+ 529 4053
+ 528 4054
+ 527 4055
+ 526 4056
+ 55 4057
+ 2455 4058
+ 2454 4057
= 4060 538
+ 531 574
+ 530 4062
+ 529 4063
+ 528 4064
+ 527 4065
+ 2462 4066
= 4067 586
+ 55 4066
+ 2466 4069
= 4070 591
imp 4068 4071
imp 924 4072
+ 573 603
+ 531 4074
+ 530 4075
+ 529 4076
+ 528 4077
+ 2474 4078
= 4079 8
+ 55 4078
+ 2478 4081
= 4082 614
imp 4080 4083
imp 924 4084
all 4085
+ 602 628
+ 573 4087
+ 531 4088
+ 530 4089
+ 529 4090
+ 2487 4091
= 4092 8
+ 55 4091
+ 2491 4094
= 4095 235
imp 4093 4096
imp 937 4097
all 4098
all 4099
+ 3358 945
= 4101 235
imp 3357 4102
imp 937 4103
all 4104
all 4105
all 4106
spec 961 2454 974
spec 4107 4057 4108
spec 4100 54 4109
spec 4086 538 4110
spec 4073 0 4111
mp 924 4112 980
+ 2453 4056
= 4114 537
+ 2461 4065
= 4116 585
+ 55 4065
+ 2521 4118
= 4119 698
imp 4117 4120
imp 924 4121
+ 2473 4077
= 4123 8
+ 55 4077
+ 2529 4125
= 4126 614
imp 4124 4127
imp 924 4128
all 4129
+ 2486 4090
= 4131 8
+ 55 4090
+ 2538 4133
= 4134 235
imp 4132 4135
imp 937 4136
all 4137
all 4138
+ 3400 945
= 4140 235
imp 3399 4141
imp 937 4142
all 4143
all 4144
all 4145
spec 961 2453 974
spec 4146 4056 4147
spec 4139 54 4148
spec 4130 537 4149
spec 4122 8 4150
mp 924 4151 980
+ 1739 4055
= 4153 536
+ 1752 4064
= 4155 584
+ 55 4064
+ 2562 4157
= 4158 744
imp 4156 4159
imp 924 4160
+ 1768 4076
= 4162 8
+ 55 4076
+ 2568 4164
= 4165 614
imp 4163 4166
imp 924 4167
all 4168
+ 1785 4089
= 4170 8
+ 55 4089
+ 2575 4172
= 4173 235
imp 4171 4174
imp 937 4175
all 4176
all 4177
+ 3440 945
= 4179 235
imp 1897 4180
imp 937 4181
all 4182
all 4183
all 4184
spec 961 1739 974
spec 4185 4055 4186
spec 4178 54 4187
spec 4169 536 4188
spec 4161 20 4189
mp 924 4190 980
+ 1738 4054
= 4192 535
+ 1751 4063
= 4194 583
+ 55 4063
+ 1916 4196
= 4197 790
imp 4195 4198
imp 924 4199
+ 1767 4075
= 4201 8
+ 55 4075
+ 1924 4203
= 4204 614
imp 4202 4205
imp 924 4206
all 4207
+ 1784 4088
= 4209 8
+ 55 4088
+ 1933 4211
= 4212 235
imp 4210 4213
imp 937 4214
all 4215
all 4216
+ 1943 945
= 4218 235
imp 1942 4219
imp 937 4220
all 4221
all 4222
all 4223
spec 961 1738 974
spec 4224 4054 4225
spec 4217 54 4226
spec 4208 535 4227
spec 4200 101 4228
mp 924 4229 980
+ 1031 4053
= 4231 534
+ 1047 4062
= 4233 582
+ 55 4062
+ 1957 4235
= 4236 836
imp 4234 4237
imp 924 4238
+ 1066 4074
= 4240 8
+ 55 4074
+ 1963 4242
= 4243 614
imp 4241 4244
imp 924 4245
all 4246
+ 1086 4087
= 4248 8
+ 55 4087
+ 1970 4250
= 4251 235
imp 4249 4252
imp 937 4253
all 4254
all 4255
spec 1985 4053 1986
spec 4256 54 4257
spec 4247 534 4258
spec 4239 116 4259
mp 924 4260 980
+ 55 574
+ 1312 4262
= 4263 882
imp 878 4264
imp 924 4265
+ 55 603
+ 1320 4267
= 4268 614
imp 887 4269
imp 924 4270
all 4271
+ 55 628
+ 1329 4273
= 4274 235
imp 896 4275
imp 937 4276
all 4277
all 4278
spec 1344 554 1345
spec 4279 54 4280
spec 4272 533 4281
spec 4266 225 4282
mp 924 4283 980
mp 876 4284 991
mp 4232 4261 4285
mp 4193 4230 4286
mp 4154 4191 4287
mp 4115 4152 4288
mp 4061 4113 4289
= 445 4058
= 435 0
= 4051 3584
imp 4292 4293
imp 3583 4294
= 468 0
+ 54 468
= 4297 11
imp 4296 4298
imp 3588 4299
all 4300
spec 3600 445 3601
spec 4301 2455 4302
spec 4295 4058 4303
mp 2599 4304 3050
+ 217 4055
+ 526 4306
+ 55 4307
+ 4308 2628
+ 4307 2627
= 4310 4057
+ 551 4064
+ 527 4312
+ 4313 2633
= 4314 4066
+ 55 4313
+ 4316 2637
= 4317 4069
imp 4315 4318
imp 565 4319
+ 552 4076
+ 528 4321
+ 4322 2643
= 4323 8
+ 55 4322
+ 4325 2647
= 4326 614
imp 4324 4327
imp 565 4328
all 4329
+ 553 4089
+ 529 4331
+ 4332 2654
= 4333 8
+ 55 4332
+ 4335 2658
= 4336 235
imp 4334 4337
imp 619 4338
all 4339
all 4340
+ 3756 54
+ 627 4342
+ 602 4343
+ 573 4344
+ 542 4345
+ 530 4346
+ 4347 101
= 4348 8
+ 55 4347
+ 4350 654
= 4351 235
imp 4349 4352
imp 619 4353
all 4354
all 4355
all 4356
spec 670 4307 683
spec 4357 2627 4358
spec 4341 54 4359
spec 4330 4057 4360
spec 4320 0 4361
mp 565 4362 689
+ 4306 2450
= 4364 4056
+ 4312 2459
= 4366 4065
+ 55 4312
+ 4368 2687
= 4369 4118
imp 4367 4370
imp 565 4371
+ 4321 2471
= 4373 8
+ 55 4321
+ 4375 2695
= 4376 614
imp 4374 4377
imp 565 4378
all 4379
+ 4331 2484
= 4381 8
+ 55 4331
+ 4383 2704
= 4384 235
imp 4382 4385
imp 619 4386
all 4387
all 4388
+ 4346 101
= 4390 8
+ 55 4346
+ 4392 654
= 4393 235
imp 4391 4394
imp 619 4395
all 4396
all 4397
all 4398
spec 670 4306 683
spec 4399 2450 4400
spec 4389 54 4401
spec 4380 4056 4402
spec 4372 8 4403
mp 565 4404 689
+ 4055 2022
= 4406 4055
+ 4064 2030
= 4408 4064
+ 51 4064
+ 4410 2561
= 4411 4157
imp 4409 4412
imp 924 4413
+ 4076 2041
= 4415 8
+ 51 4076
+ 4417 2567
= 4418 614
imp 4416 4419
imp 924 4420
all 4421
+ 4089 2053
= 4423 8
+ 51 4089
+ 4425 2574
= 4426 235
imp 4424 4427
imp 937 4428
all 4429
all 4430
+ 4345 101
= 4432 8
+ 51 4345
+ 4434 945
= 4435 235
imp 4433 4436
imp 937 4437
all 4438
all 4439
all 4440
spec 961 4055 974
spec 4441 2022 4442
spec 4431 54 4443
spec 4422 4055 4444
spec 4414 20 4445
mp 924 4446 980
+ 4054 1432
= 4448 4054
+ 4063 1444
= 4450 4063
+ 4196 2176
= 4452 4196
imp 4451 4453
imp 565 4454
+ 4075 1460
= 4456 8
+ 4203 2183
= 4458 614
imp 4457 4459
imp 565 4460
all 4461
+ 4088 1477
= 4463 8
+ 4211 2191
= 4465 235
imp 4464 4466
imp 619 4467
all 4468
all 4469
+ 4344 101
= 4471 8
+ 55 4344
+ 4473 654
= 4474 235
imp 4472 4475
imp 619 4476
all 4477
all 4478
all 4479
spec 670 4054 683
spec 4480 1432 4481
spec 4470 54 4482
spec 4462 4054 4483
spec 4455 101 4484
mp 565 4485 689
+ 4053 1431
= 4487 4053
+ 4062 1443
= 4489 4062
+ 4235 1647
= 4491 4235
imp 4490 4492
imp 565 4493
+ 4074 1459
= 4495 8
+ 4242 1654
= 4497 614
imp 4496 4498
imp 565 4499
all 4500
+ 4087 1476
= 4502 8
+ 4250 1662
= 4504 235
imp 4503 4505
imp 619 4506
all 4507
all 4508
+ 4343 101
= 4510 8
+ 55 4343
+ 4512 654
= 4513 235
imp 4511 4514
imp 619 4515
all 4516
all 4517
all 4518
spec 670 4053 683
spec 4519 1431 4520
spec 4509 54 4521
spec 4501 4053 4522
spec 4494 116 4523
mp 565 4524 689
+ 554 1037
= 4526 554
+ 574 1052
= 4528 574
+ 4262 1674
= 4530 4262
imp 4529 4531
imp 565 4532
+ 603 1071
= 4534 8
+ 4267 1679
= 4536 614
imp 4535 4537
imp 565 4538
all 4539
+ 628 1091
= 4541 8
+ 4273 1685
= 4543 235
imp 4542 4544
imp 619 4545
all 4546
all 4547
+ 4342 101
= 4549 8
+ 55 4342
+ 4551 654
= 4552 235
imp 4550 4553
imp 619 4554
all 4555
all 4556
all 4557
spec 670 554 683
spec 4558 1037 4559
spec 4548 54 4560
spec 4540 554 4561
spec 4533 225 4562
mp 565 4563 689
+ 926 1353
= 4565 926
imp 565 4566
imp 565 4567
= 4565 614
imp 1358 4569
imp 565 4570
all 4571
= 4565 235
imp 1358 4573
imp 619 4574
all 4575
all 4576
+ 926 654
= 4578 235
imp 944 4579
imp 619 4580
all 4581
all 4582
all 4583
spec 670 54 683
spec 4584 1 4585
spec 4577 54 4586
spec 4572 54 4587
spec 4568 224 4588
mp 565 4589 689
mp 565 4590 689
mp 4527 4564 4591
mp 4488 4525 4592
mp 4449 4486 4593
mp 4407 4447 4594
mp 4365 4405 4595
mp 4311 4363 4596
= 444 4308
+ 526 4313
= 434 4599
+ 4599 0
= 435 4601
imp 403 4602
imp 4600 4603
= 467 8
= 468 11
imp 1715 4606
imp 4605 4607
all 4608
= 497 8
+ 497 20
= 4611 11
imp 205 4612
imp 4610 4613
all 4614
all 4615
spec 212 444 406
spec 4616 20 4617
spec 4609 4308 4618
spec 4604 2628 4619
= 434 0
+ 529 1038
+ 528 4622
+ 217 4623
+ 550 4624
+ 55 4625
+ 526 558
+ 51 4627
+ 4626 4628
+ 4625 4627
= 4630 4307
+ 530 1053
+ 529 4632
+ 551 4633
+ 217 4634
+ 527 578
+ 4635 4636
= 4637 4313
+ 55 4635
+ 51 4636
+ 4639 4640
= 4641 4316
imp 4638 4642
imp 565 4643
+ 531 1072
+ 530 4645
+ 552 4646
+ 551 4647
+ 528 607
+ 4648 4649
= 4650 8
+ 55 4648
+ 51 4649
+ 4652 4653
= 4654 614
imp 4651 4655
imp 565 4656
all 4657
+ 573 1092
+ 531 4659
+ 553 4660
+ 552 4661
+ 529 632
+ 4662 4663
= 4664 8
+ 55 4662
+ 51 4663
+ 4666 4667
= 4668 235
imp 4665 4669
imp 619 4670
all 4671
all 4672
+ 627 2066
+ 602 4674
+ 573 4675
+ 542 4676
+ 553 4677
+ 4678 101
= 4679 8
+ 55 4678
+ 4681 654
= 4682 235
imp 4680 4683
imp 619 4684
all 4685
all 4686
all 4687
spec 670 4625 683
spec 4688 4627 4689
spec 4673 54 4690
spec 4658 4307 4691
spec 4644 0 4692
mp 565 4693 689
+ 4624 558
= 4695 4306
+ 4634 578
= 4697 4312
+ 51 4634
+ 55 578
+ 4699 4700
= 4701 4368
imp 4698 4702
imp 924 4703
+ 4647 607
= 4705 8
+ 51 4647
+ 55 607
+ 4707 4708
= 4709 614
imp 4706 4710
imp 924 4711
all 4712
+ 4661 632
= 4714 8
+ 51 4661
+ 55 632
+ 4716 4717
= 4718 235
imp 4715 4719
imp 937 4720
all 4721
all 4722
+ 4677 101
= 4724 8
+ 51 4677
+ 4726 945
= 4727 235
imp 4725 4728
imp 937 4729
all 4730
all 4731
all 4732
spec 961 4624 974
spec 4733 558 4734
spec 4723 54 4735
spec 4713 4306 4736
spec 4704 8 4737
mp 924 4738 980
+ 4623 557
= 4740 4055
+ 4633 577
= 4742 4064
+ 51 4633
+ 4744 742
= 4745 4410
imp 4743 4746
imp 1352 4747
+ 4646 606
= 4749 8
+ 51 4646
+ 4751 751
= 4752 1359
imp 4750 4753
imp 1352 4754
all 4755
+ 4660 631
= 4757 8
+ 51 4660
+ 4759 760
= 4760 235
imp 4758 4761
imp 1364 4762
all 4763
all 4764
+ 4676 101
= 4766 8
+ 51 4676
+ 4768 654
= 4769 235
imp 4767 4770
imp 1364 4771
all 4772
all 4773
all 4774
spec 1384 4623 1385
spec 4775 557 4776
spec 4765 1 4777
spec 4756 4055 4778
spec 4748 20 4779
mp 1352 4780 1391
+ 4622 556
= 4782 4054
+ 4632 576
= 4784 4063
+ 55 4632
+ 4786 788
= 4787 4196
imp 4785 4788
imp 565 4789
+ 4645 605
= 4791 8
+ 55 4645
+ 4793 797
= 4794 614
imp 4792 4795
imp 565 4796
all 4797
+ 4659 630
= 4799 8
+ 55 4659
+ 4801 806
= 4802 235
imp 4800 4803
imp 619 4804
all 4805
all 4806
+ 4675 101
= 4808 8
+ 55 4675
+ 4810 654
= 4811 235
imp 4809 4812
imp 619 4813
all 4814
all 4815
all 4816
spec 670 4622 683
spec 4817 556 4818
spec 4807 54 4819
spec 4798 4054 4820
spec 4790 101 4821
mp 565 4822 689
+ 1038 555
= 4824 4053
+ 1053 575
= 4826 4062
+ 55 1053
+ 4828 834
= 4829 4235
imp 4827 4830
imp 565 4831
+ 1072 604
= 4833 8
+ 55 1072
+ 4835 843
= 4836 614
imp 4834 4837
imp 565 4838
all 4839
+ 1092 629
= 4841 8
+ 55 1092
+ 4843 852
= 4844 235
imp 4842 4845
imp 619 4846
all 4847
all 4848
+ 4674 101
= 4850 8
+ 55 4674
+ 4852 654
= 4853 235
imp 4851 4854
imp 619 4855
all 4856
all 4857
all 4858
spec 670 1038 683
spec 4859 555 4860
spec 4849 54 4861
spec 4840 4053 4862
spec 4832 116 4863
mp 565 4864 689
+ 1037 554
= 4866 554
+ 1052 574
= 4868 574
+ 1313 880
= 4870 4262
imp 4869 4871
imp 565 4872
+ 1071 603
= 4874 8
+ 1321 889
= 4876 614
imp 4875 4877
imp 565 4878
all 4879
+ 1091 628
= 4881 8
+ 1330 898
= 4883 235
imp 4882 4884
imp 619 4885
all 4886
all 4887
+ 55 2066
+ 4889 654
= 4890 235
imp 2277 4891
imp 619 4892
all 4893
all 4894
all 4895
spec 670 1037 683
spec 4896 554 4897
spec 4888 54 4898
spec 4880 554 4899
spec 4873 225 4900
mp 565 4901 689
+ 1353 926
= 4903 926
imp 924 4904
imp 924 4905
= 4903 614
imp 2296 4907
imp 924 4908
all 4909
= 4903 235
imp 2296 4911
imp 937 4912
all 4913
all 4914
+ 1353 945
= 4916 235
imp 2307 4917
imp 937 4918
all 4919
all 4920
all 4921
spec 961 1 974
spec 4922 54 4923
spec 4915 54 4924
spec 4910 54 4925
spec 4906 224 4926
mp 924 4927 980
mp 924 4928 980
mp 4867 4902 4929
mp 4825 4865 4930
mp 4783 4823 4931
mp 4741 4781 4932
mp 4696 4739 4933
mp 4631 4694 4934
= 373 4628
= 443 4626
+ 526 4635
= 431 4938
= 433 0
+ 4938 0
= 434 4941
imp 4940 4942
imp 4939 4943
= 464 8
= 466 0
= 467 11
imp 4946 4947
imp 4945 4948
all 4949
= 494 8
+ 494 20
= 4952 11
imp 205 4953
imp 4951 4954
all 4955
all 4956
spec 212 443 406
spec 4957 373 4958
spec 4950 4626 4959
spec 4944 4628 4960
= 431 0
+ 528 1039
+ 217 4963
+ 550 4964
+ 55 4965
+ 4966 1747
+ 4965 1746
= 4968 4625
+ 529 1054
+ 551 4970
+ 217 4971
+ 4972 1758
= 4973 4635
+ 55 4972
+ 4975 1762
= 4976 4639
imp 4974 4977
imp 565 4978
+ 530 1073
+ 552 4980
+ 551 4981
+ 4982 1774
= 4983 8
+ 55 4982
+ 4985 1778
= 4986 614
imp 4984 4987
imp 565 4988
all 4989
+ 531 1093
+ 553 4991
+ 552 4992
+ 4993 1791
= 4994 8
+ 55 4993
+ 4996 1795
= 4997 235
imp 4995 4998
imp 619 4999
all 5000
all 5001
+ 595 4674
+ 573 5003
+ 542 5004
+ 553 5005
+ 5006 101
= 5007 8
+ 55 5006
+ 5009 654
= 5010 235
imp 5008 5011
imp 619 5012
all 5013
all 5014
all 5015
spec 670 4965 683
spec 5016 1746 5017
spec 5002 54 5018
spec 4990 4625 5019
spec 4979 0 5020
mp 565 5021 689
+ 4964 1745
= 5023 4624
+ 4971 1757
= 5025 4634
+ 51 4971
+ 5027 1827
= 5028 4699
imp 5026 5029
imp 1352 5030
+ 4981 1773
= 5032 8
+ 51 4981
+ 5034 1835
= 5035 1359
imp 5033 5036
imp 1352 5037
all 5038
+ 4992 1790
= 5040 8
+ 51 4992
+ 5042 1844
= 5043 235
imp 5041 5044
imp 1364 5045
all 5046
all 5047
+ 5005 101
= 5049 8
+ 51 5005
+ 5051 654
= 5052 235
imp 5050 5053
imp 1364 5054
all 5055
all 5056
all 5057
spec 1384 4964 1385
spec 5058 1745 5059
spec 5048 1 5060
spec 5039 4624 5061
spec 5031 8 5062
mp 1352 5063 1391
+ 4963 1744
= 5065 4623
+ 4970 1756
= 5067 4633
+ 51 4970
+ 5069 1872
= 5070 4744
imp 5068 5071
imp 1352 5072
+ 4980 1772
= 5074 8
+ 51 4980
+ 5076 1880
= 5077 1359
imp 5075 5078
imp 1352 5079
all 5080
+ 4991 1789
= 5082 8
+ 51 4991
+ 5084 1889
= 5085 235
imp 5083 5086
imp 1364 5087
all 5088
all 5089
+ 5004 101
= 5091 8
+ 51 5004
+ 5093 654
= 5094 235
imp 5092 5095
imp 1364 5096
all 5097
all 5098
all 5099
spec 1384 4963 1385
spec 5100 1744 5101
spec 5090 1 5102
spec 5081 4623 5103
spec 5073 20 5104
mp 1352 5105 1391
+ 1039 1743
= 5107 4622
+ 1054 1755
= 5109 4632
+ 55 1054
+ 5111 1917
= 5112 4786
imp 5110 5113
imp 565 5114
+ 1073 1771
= 5116 8
+ 55 1073
+ 5118 1925
= 5119 614
imp 5117 5120
imp 565 5121
all 5122
+ 1093 1788
= 5124 8
+ 55 1093
+ 5126 1934
= 5127 235
imp 5125 5128
imp 619 5129
all 5130
all 5131
+ 5003 101
= 5133 8
+ 55 5003
+ 5135 654
= 5136 235
imp 5134 5137
imp 619 5138
all 5139
all 5140
all 5141
spec 670 1039 683
spec 5142 1743 5143
spec 5132 54 5144
spec 5123 4622 5145
spec 5115 101 5146
mp 565 5147 689
+ 1038 1431
= 5149 1038
+ 1053 1443
= 5151 1053
+ 1268 1958
= 5153 4828
imp 5152 5154
imp 924 5155
+ 1072 1459
= 5157 8
+ 1276 1964
= 5159 614
imp 5158 5160
imp 924 5161
all 5162
+ 1092 1476
= 5164 8
+ 1285 1971
= 5166 235
imp 5165 5167
imp 937 5168
all 5169
all 5170
+ 51 4674
+ 5172 945
= 5173 235
imp 4851 5174
imp 937 5175
all 5176
all 5177
all 5178
spec 961 1038 974
spec 5179 1431 5180
spec 5171 54 5181
spec 5163 1038 5182
spec 5156 116 5183
mp 924 5184 980
+ 1313 1674
= 5186 1313
imp 2812 5187
imp 565 5188
+ 1321 1679
= 5190 614
imp 2818 5191
imp 565 5192
all 5193
+ 1330 1685
= 5195 235
imp 2825 5196
imp 619 5197
all 5198
all 5199
spec 4896 1037 4897
spec 5200 54 5201
spec 5194 1037 5202
spec 5189 225 5203
mp 565 5204 689
mp 2810 5205 2856
mp 5150 5185 5206
mp 5108 5148 5207
mp 5066 5106 5208
mp 5024 5064 5209
mp 4969 5022 5210
= 442 4966
+ 526 4972
= 430 5213
+ 5213 0
= 431 5215
imp 1721 5216
imp 5214 5217
= 463 8
= 464 11
imp 1404 5220
imp 5219 5221
all 5222
= 493 8
+ 493 20
= 5225 11
imp 205 5226
imp 5224 5227
all 5228
all 5229
spec 212 442 406
spec 5230 116 5231
spec 5223 4966 5232
spec 5218 1747 5233
= 430 0
+ 55 1042
+ 1436 5236
+ 1435 1042
= 5238 4965
+ 1447 1057
= 5240 4972
+ 55 1057
+ 1451 5242
= 5243 4975
imp 5241 5244
imp 924 5245
+ 1463 1076
= 5247 8
+ 55 1076
+ 1467 5249
= 5250 614
imp 5248 5251
imp 924 5252
all 5253
+ 1480 1096
= 5255 8
+ 55 1096
+ 1484 5257
= 5258 235
imp 5256 5259
imp 937 5260
all 5261
all 5262
+ 573 2068
+ 542 5264
+ 553 5265
+ 5266 101
= 5267 8
+ 51 5266
+ 5269 945
= 5270 235
imp 5268 5271
imp 937 5272
all 5273
all 5274
all 5275
spec 961 1435 974
spec 5276 1042 5277
spec 5263 54 5278
spec 5254 4965 5279
spec 5246 0 5280
mp 924 5281 980
+ 1434 1041
= 5283 4964
+ 1446 1056
= 5285 4971
+ 1515 1133
= 5287 5027
imp 5286 5288
imp 1352 5289
+ 1462 1075
= 5291 8
+ 1523 1141
= 5293 1359
imp 5292 5294
imp 1352 5295
all 5296
+ 1479 1095
= 5298 8
+ 1532 1150
= 5300 235
imp 5299 5301
imp 1364 5302
all 5303
all 5304
+ 5265 101
= 5306 8
+ 51 5265
+ 5308 654
= 5309 235
imp 5307 5310
imp 1364 5311
all 5312
all 5313
all 5314
spec 1384 1434 1385
spec 5315 1041 5316
spec 5305 1 5317
spec 5297 4964 5318
spec 5290 8 5319
mp 1352 5320 1391
+ 1433 1040
= 5322 4963
+ 1445 1055
= 5324 4970
+ 1560 1178
= 5326 5069
imp 5325 5327
imp 1352 5328
+ 1461 1074
= 5330 8
+ 1568 1186
= 5332 1359
imp 5331 5333
imp 1352 5334
all 5335
+ 1478 1094
= 5337 8
+ 1577 1195
= 5339 235
imp 5338 5340
imp 1364 5341
all 5342
all 5343
+ 5264 101
= 5345 8
+ 51 5264
+ 5347 654
= 5348 235
imp 5346 5349
imp 1364 5350
all 5351
all 5352
all 5353
spec 1384 1433 1385
spec 5354 1040 5355
spec 5344 1 5356
spec 5336 4963 5357
spec 5329 20 5358
mp 1352 5359 1391
+ 1432 1039
= 5361 1039
+ 1444 1054
= 5363 1054
+ 1605 1223
= 5365 5111
imp 5364 5366
imp 565 5367
+ 1460 1073
= 5369 8
+ 1613 1231
= 5371 614
imp 5370 5372
imp 565 5373
all 5374
+ 1477 1093
= 5376 8
+ 1622 1240
= 5378 235
imp 5377 5379
imp 619 5380
all 5381
all 5382
+ 55 2068
+ 5384 654
= 5385 235
imp 2199 5386
imp 619 5387
all 5388
all 5389
all 5390
spec 670 1432 683
spec 5391 1039 5392
spec 5383 54 5393
spec 5375 1039 5394
spec 5368 101 5395
mp 565 5396 689
+ 1431 1038
= 5398 1038
+ 1443 1053
= 5400 1053
+ 1647 1268
= 5402 1268
imp 5401 5403
imp 1352 5404
+ 1459 1072
= 5406 8
+ 1654 1276
= 5408 1359
imp 5407 5409
imp 1352 5410
all 5411
+ 1476 1092
= 5413 8
+ 1662 1285
= 5415 235
imp 5414 5416
imp 1364 5417
all 5418
all 5419
spec 2246 1038 2247
spec 5420 1 5421
spec 5412 1038 5422
spec 5405 116 5423
mp 1352 5424 1391
+ 1674 1313
= 5426 1313
imp 2812 5427
imp 924 5428
+ 1679 1321
= 5430 614
imp 2818 5431
imp 924 5432
all 5433
+ 1685 1330
= 5435 235
imp 2825 5436
imp 937 5437
all 5438
all 5439
+ 2278 945
= 5441 235
imp 2277 5442
imp 937 5443
all 5444
all 5445
all 5446
spec 961 1037 974
spec 5447 1037 5448
spec 5440 54 5449
spec 5434 1037 5450
spec 5429 225 5451
mp 924 5452 980
mp 2810 5453 2856
mp 5399 5425 5454
mp 5362 5397 5455
mp 5323 5360 5456
mp 5284 5321 5457
mp 5239 5282 5458
= 370 5236
= 116 3138
= 372 0
+ 3138 0
= 430 5463
imp 5462 5464
imp 5461 5465
= 225 8
= 432 0
= 463 11
imp 5468 5469
imp 5467 5470
all 5471
= 224 8
+ 224 20
= 5474 11
imp 205 5475
imp 5473 5476
all 5477
all 5478
spec 212 101 406
spec 5479 370 5480
spec 5472 1436 5481
spec 5466 5236 5482
mp 1711 5483 3200
+ 2025 1043
+ 2024 1042
= 5486 1042
+ 2032 1057
= 5488 1057
+ 2035 1061
= 5490 5242
imp 5489 5491
imp 565 5492
+ 2043 1076
= 5494 8
+ 2046 1080
= 5496 614
imp 5495 5497
imp 565 5498
all 5499
+ 2055 1096
= 5501 8
+ 2058 1100
= 5503 235
imp 5502 5504
imp 619 5505
all 5506
all 5507
spec 2081 1042 2082
spec 5508 54 5509
spec 5500 1042 5510
spec 5493 0 5511
mp 565 5512 689
+ 2023 1041
= 5514 1041
+ 2031 1056
= 5516 1056
+ 2092 1133
= 5518 1133
imp 5517 5519
imp 1352 5520
+ 2042 1075
= 5522 8
+ 2099 1141
= 5524 1359
imp 5523 5525
imp 1352 5526
all 5527
+ 2054 1095
= 5529 8
+ 2107 1150
= 5531 235
imp 5530 5532
imp 1364 5533
all 5534
all 5535
+ 2116 654
= 5537 235
imp 2115 5538
imp 1364 5539
all 5540
all 5541
all 5542
spec 1384 2023 1385
spec 5543 1041 5544
spec 5536 1 5545
spec 5528 1041 5546
spec 5521 8 5547
mp 1352 5548 1391
+ 2022 1040
= 5550 1040
+ 2030 1055
= 5552 1055
+ 2134 1178
= 5554 1178
imp 5553 5555
imp 1352 5556
+ 2041 1074
= 5558 8
+ 2141 1186
= 5560 1359
imp 5559 5561
imp 1352 5562
all 5563
+ 2053 1094
= 5565 8
+ 2149 1195
= 5567 235
imp 5566 5568
imp 1364 5569
all 5570
all 5571
+ 2158 654
= 5573 235
imp 2157 5574
imp 1364 5575
all 5576
all 5577
all 5578
spec 1384 2022 1385
spec 5579 1040 5580
spec 5572 1 5581
spec 5564 1040 5582
spec 5557 20 5583
mp 1352 5584 1391
+ 2176 1223
= 5586 1223
imp 5364 5587
imp 1352 5588
+ 2183 1231
= 5590 1359
imp 5370 5591
imp 1352 5592
all 5593
+ 2191 1240
= 5595 235
imp 5377 5596
imp 1364 5597
all 5598
all 5599
spec 2207 1039 2208
spec 5600 1 5601
spec 5594 1039 5602
spec 5589 101 5603
mp 1352 5604 1391
mp 5362 5605 5455
mp 5551 5585 5606
mp 5515 5549 5607
mp 5487 5513 5608
= 372 2333
imp 1404 5610
imp 2331 5611
= 432 11
imp 1410 5613
imp 40 5614
all 5615
spec 211 225 2342
spec 5616 2025 5617
spec 5612 1043 5618
mp 2329 5619 2448
mp 1400 5620 3295
subst 5462 5485 5236 5609 5621
mp 5460 5484 5622
subst 5235 5237 4966 5459 5623
mp 5212 5234 5624
mp 1997 5625 3134
subst 4962 4967 4626 5211 5626
mp 4937 4961 5627
+ 526 3306
+ 51 5629
+ 5630 2455
+ 5629 2454
= 5632 4627
+ 527 3316
+ 5634 2462
= 5635 4636
+ 51 5634
+ 5637 2466
= 5638 4640
imp 5636 5639
imp 1352 5640
+ 528 3329
+ 5642 2474
= 5643 8
+ 51 5642
+ 5645 2478
= 5646 1359
imp 5644 5647
imp 1352 5648
all 5649
+ 529 3343
+ 5651 2487
= 5652 8
+ 51 5651
+ 5654 2491
= 5655 235
imp 5653 5656
imp 1364 5657
all 5658
all 5659
+ 3756 1
+ 620 5661
+ 595 5662
+ 566 5663
+ 542 5664
+ 530 5665
+ 5666 101
= 5667 8
+ 51 5666
+ 5669 654
= 5670 235
imp 5668 5671
imp 1364 5672
all 5673
all 5674
all 5675
spec 1384 5629 1385
spec 5676 2454 5677
spec 5660 1 5678
spec 5650 4627 5679
spec 5641 0 5680
mp 1352 5681 1391
+ 3306 2453
= 5683 558
+ 3316 2461
= 5685 578
+ 55 3316
+ 5687 2521
= 5688 4700
imp 5686 5689
imp 565 5690
+ 3329 2473
= 5692 8
+ 55 3329
+ 5694 2529
= 5695 614
imp 5693 5696
imp 565 5697
all 5698
+ 3343 2486
= 5700 8
+ 55 3343
+ 5702 2538
= 5703 235
imp 5701 5704
imp 619 5705
all 5706
all 5707
+ 5665 101
= 5709 8
+ 55 5665
+ 5711 654
= 5712 235
imp 5710 5713
imp 619 5714
all 5715
all 5716
all 5717
spec 670 3306 683
spec 5718 2453 5719
spec 5708 54 5720
spec 5699 558 5721
spec 5691 8 5722
mp 565 5723 689
+ 3305 1739
= 5725 557
+ 3315 1752
= 5727 577
+ 3418 2562
= 5729 742
imp 5728 5730
imp 1352 5731
+ 3328 1768
= 5733 8
+ 3425 2568
= 5735 1359
imp 5734 5736
imp 1352 5737
all 5738
+ 3342 1785
= 5740 8
+ 3433 2575
= 5742 235
imp 5741 5743
imp 1364 5744
all 5745
all 5746
+ 5664 101
= 5748 8
+ 51 5664
+ 5750 654
= 5751 235
imp 5749 5752
imp 1364 5753
all 5754
all 5755
all 5756
spec 1384 3305 1385
spec 5757 1739 5758
spec 5747 1 5759
spec 5739 557 5760
spec 5732 20 5761
mp 1352 5762 1391
+ 3304 1738
= 5764 556
+ 3314 1751
= 5766 576
+ 3458 1916
= 5768 788
imp 5767 5769
imp 1352 5770
+ 3327 1767
= 5772 8
+ 3465 1924
= 5774 1359
imp 5773 5775
imp 1352 5776
all 5777
+ 3341 1784
= 5779 8
+ 3473 1933
= 5781 235
imp 5780 5782
imp 1364 5783
all 5784
all 5785
+ 5663 101
= 5787 8
+ 51 5663
+ 5789 654
= 5790 235
imp 5788 5791
imp 1364 5792
all 5793
all 5794
all 5795
spec 1384 3304 1385
spec 5796 1738 5797
spec 5786 1 5798
spec 5778 556 5799
spec 5771 101 5800
mp 1352 5801 1391
+ 3303 1031
= 5803 555
+ 3313 1047
= 5805 575
+ 3489 1957
= 5807 834
imp 5806 5808
imp 1352 5809
+ 3326 1066
= 5811 8
+ 3496 1963
= 5813 1359
imp 5812 5814
imp 1352 5815
all 5816
+ 3340 1086
= 5818 8
+ 3504 1970
= 5820 235
imp 5819 5821
imp 1364 5822
all 5823
all 5824
+ 5662 101
= 5826 8
+ 51 5662
+ 5828 654
= 5829 235
imp 5827 5830
imp 1364 5831
all 5832
all 5833
all 5834
spec 1384 3303 1385
spec 5835 1031 5836
spec 5825 1 5837
spec 5817 555 5838
spec 5810 116 5839
mp 1352 5840 1391
+ 3302 543
= 5842 554
+ 3312 567
= 5844 574
+ 3528 1312
= 5846 880
imp 5845 5847
imp 1352 5848
+ 3325 596
= 5850 8
+ 3535 1320
= 5852 1359
imp 5851 5853
imp 1352 5854
all 5855
+ 3339 621
= 5857 8
+ 3543 1329
= 5859 235
imp 5858 5860
imp 1364 5861
all 5862
all 5863
+ 5661 101
= 5865 8
+ 51 5661
+ 5867 654
= 5868 235
imp 5866 5869
imp 1364 5870
all 5871
all 5872
all 5873
spec 1384 3302 1385
spec 5874 543 5875
spec 5864 1 5876
spec 5856 554 5877
spec 5849 225 5878
mp 1352 5879 1391
+ 3555 925
= 5881 926
imp 924 5882
imp 565 5883
= 5881 614
imp 2296 5885
imp 565 5886
all 5887
= 5881 235
imp 2296 5889
imp 619 5890
all 5891
all 5892
+ 3555 654
= 5894 235
imp 2307 5895
imp 619 5896
all 5897
all 5898
all 5899
spec 670 1 683
spec 5900 54 5901
spec 5893 54 5902
spec 5888 54 5903
spec 5884 224 5904
mp 565 5905 689
mp 924 5906 980
mp 5843 5880 5907
mp 5804 5841 5908
mp 5765 5802 5909
mp 5726 5763 5910
mp 5684 5724 5911
mp 5633 5682 5912
= 372 5630
+ 550 5634
= 432 5915
+ 5915 0
= 433 5917
imp 2603 5918
imp 5916 5919
= 465 8
= 466 11
imp 2603 5922
imp 5921 5923
all 5924
= 495 8
+ 495 20
= 5927 11
imp 205 5928
imp 5926 5929
all 5930
all 5931
spec 212 372 406
spec 5932 54 5933
spec 5925 5630 5934
spec 5920 2455 5935
+ 2626 3308
+ 2625 3307
= 5938 5629
+ 2632 3317
= 5940 5634
+ 2636 3320
= 5942 5637
imp 5941 5943
imp 1352 5944
+ 2642 3330
= 5946 8
+ 2646 3333
= 5948 1359
imp 5947 5949
imp 1352 5950
all 5951
+ 2653 3344
= 5953 8
+ 2657 3347
= 5955 235
imp 5954 5956
imp 1364 5957
all 5958
all 5959
spec 2675 3307 2676
spec 5960 1 5961
spec 5952 5629 5962
spec 5945 0 5963
mp 1352 5964 1391
+ 2023 3306
= 5966 3306
+ 2031 3316
= 5968 3316
+ 2686 3376
= 5970 5687
imp 5969 5971
imp 565 5972
+ 2042 3329
= 5974 8
+ 2694 3383
= 5976 614
imp 5975 5977
imp 565 5978
all 5979
+ 2054 3343
= 5981 8
+ 2703 3391
= 5983 235
imp 5982 5984
imp 619 5985
all 5986
all 5987
spec 2718 3306 2719
spec 5988 54 5989
spec 5980 3306 5990
spec 5973 8 5991
mp 565 5992 689
+ 2022 3305
= 5994 3305
+ 2030 3315
= 5996 3315
+ 2134 3418
= 5998 3418
imp 5997 5999
imp 1352 6000
+ 2041 3328
= 6002 8
+ 2141 3425
= 6004 1359
imp 6003 6005
imp 1352 6006
all 6007
+ 2053 3342
= 6009 8
+ 2149 3433
= 6011 235
imp 6010 6012
imp 1364 6013
all 6014
all 6015
spec 5579 3305 5580
spec 6016 1 6017
spec 6008 3305 6018
spec 6001 20 6019
mp 1352 6020 1391
+ 1432 3304
= 6022 3304
+ 1444 3314
= 6024 3314
+ 2176 3458
= 6026 3458
imp 6025 6027
imp 1352 6028
+ 1460 3327
= 6030 8
+ 2183 3465
= 6032 1359
imp 6031 6033
imp 1352 6034
all 6035
+ 1477 3341
= 6037 8
+ 2191 3473
= 6039 235
imp 6038 6040
imp 1364 6041
all 6042
all 6043
spec 2207 3304 2208
spec 6044 1 6045
spec 6036 3304 6046
spec 6029 101 6047
mp 1352 6048 1391
+ 1431 3303
= 6050 3303
+ 1443 3313
= 6052 3313
+ 1647 3489
= 6054 3489
imp 6053 6055
imp 1352 6056
+ 1459 3326
= 6058 8
+ 1654 3496
= 6060 1359
imp 6059 6061
imp 1352 6062
all 6063
+ 1476 3340
= 6065 8
+ 1662 3504
= 6067 235
imp 6066 6068
imp 1364 6069
all 6070
all 6071
spec 2246 3303 2247
spec 6072 1 6073
spec 6064 3303 6074
spec 6057 116 6075
mp 1352 6076 1391
+ 1037 3302
= 6078 3302
+ 1052 3312
= 6080 3312
+ 1674 3528
= 6082 3528
imp 6081 6083
imp 1352 6084
+ 1071 3325
= 6086 8
+ 1679 3535
= 6088 1359
imp 6087 6089
imp 1352 6090
all 6091
+ 1091 3339
= 6093 8
+ 1685 3543
= 6095 235
imp 6094 6096
imp 1364 6097
all 6098
all 6099
spec 2285 3302 2286
spec 6100 1 6101
spec 6092 3302 6102
spec 6085 225 6103
mp 1352 6104 1391
+ 1353 3555
= 6106 3555
imp 1352 6107
imp 924 6108
= 6106 614
imp 2841 6110
imp 924 6111
all 6112
= 6106 235
imp 2841 6114
imp 937 6115
all 6116
all 6117
spec 4922 1 4923
spec 6118 54 6119
spec 6113 1 6120
spec 6109 224 6121
mp 924 6122 980
mp 1352 6123 1391
mp 6079 6105 6124
mp 6051 6077 6125
mp 6023 6049 6126
mp 5995 6021 6127
mp 5967 5993 6128
mp 5939 5965 6129
= 432 2867
imp 1410 6131
imp 2866 6132
= 465 11
imp 3589 6134
imp 204 6135
all 6136
spec 2880 224 2881
spec 6137 2626 6138
spec 6133 3308 6139
mp 2864 6140 2920
mp 3581 6141 3704
subst 5468 5937 5630 6130 6142
mp 5914 5936 6143
mp 2599 6144 3050
subst 4940 5631 4628 5913 6145
mp 4936 5628 6146
subst 4621 4629 4308 4935 6147
mp 4598 4620 6148
mp 2863 6149 2971
subst 4292 4309 4058 4597 6150
mp 4291 4305 6151
subst 4052 4059 539 4290 6152
spec 215 445 406
subst 4049 4050 539 6153 6154
mp 4024 4048 6155
= 1 2024
= 1 2976
imp 4027 6158
spec 221 1 2979
spec 6159 2024 6160
= 1 2023
= 1 218
imp 4027 6163
spec 2988 1 2989
spec 6164 2023 6165
= 1 2022
= 1 2985
imp 4027 6168
spec 2998 1 2999
spec 6169 2022 6170
= 1 1432
= 1 2995
imp 4027 6173
spec 3008 1 3009
spec 6174 1432 6175
= 1 1431
= 1 3005
imp 4027 6178
spec 3018 1 3019
spec 6179 1431 6180
= 1 1037
= 1 3015
imp 4027 6183
spec 3028 1 3029
spec 6184 1037 6185
= 1 1
= 1 3025
imp 4027 6188
spec 3038 1 3039
spec 6189 1 6190
refl 1
law 6192
mp 6187 6191 6193
mp 6182 6186 6194
mp 6177 6181 6195
mp 6172 6176 6196
mp 6167 6171 6197
mp 6162 6166 6198
mp 6157 6161 6199
mp 4023 6156 6200
subst 525 3715 539 4022 6201
subst 525 539 516 3713 6202
mp 522 523 6203
intro 6204
mp 462 520 6205
+ 452 0
= 6207 434
imp 6208 83
all 6209
imp 6210 83
+ 476 0
= 6212 467
imp 6213 83
all 6214
imp 6215 83
+ 467 8
= 482 6217
imp 6218 83
all 6219
imp 6220 83
imp 421 6221
imp 6216 6222
+ 1018 0
= 6224 497
imp 6225 83
all 6226
imp 6227 83
+ 1020 0
+ 497 8
= 6229 6230
imp 6231 83
all 6232
imp 6233 83
imp 97 6234
imp 6228 6235
all 6236
+ 225 224
+ 6238 54
+ 116 6239
+ 6240 262
+ 6241 246
+ 6242 268
+ 6243 0
= 6244 101
imp 6245 83
all 6246
imp 6247 83
+ 6243 20
+ 6249 0
= 6250 124
imp 6251 83
all 6252
imp 6253 83
imp 97 6254
imp 6248 6255
all 6256
all 6257
spec 133 514 406
spec 6258 444 6259
spec 6237 515 6260
spec 6223 20 6261
= 3233 433
imp 6263 83
all 6264
imp 6265 83
+ 451 0
= 6267 431
imp 6268 83
all 6269
imp 6270 83
+ 475 0
= 6272 464
imp 6273 83
all 6274
imp 6275 83
= 386 8
imp 6277 83
all 6278
imp 6279 83
+ 464 8
= 6212 6281
imp 6282 83
all 6283
imp 6284 83
imp 6280 6285
imp 6276 6286
+ 1017 0
= 6288 494
imp 6289 83
all 6290
imp 6291 83
+ 1416 0
+ 494 8
= 6293 6294
imp 6295 83
all 6296
imp 6297 83
imp 97 6298
imp 6292 6299
all 6300
+ 6242 0
= 6302 101
imp 6303 83
all 6304
imp 6305 83
+ 6242 20
+ 6307 0
= 6308 124
imp 6309 83
all 6310
imp 6311 83
imp 97 6312
imp 6306 6313
all 6314
all 6315
spec 133 513 406
spec 6316 443 6317
spec 6301 225 6318
spec 6287 373 6319
= 117 225
imp 6321 83
all 6322
imp 6323 83
+ 450 0
= 6325 430
imp 6326 83
all 6327
imp 6328 83
+ 474 0
= 6330 463
imp 6331 83
all 6332
imp 6333 83
= 3082 8
imp 6335 83
all 6336
imp 6337 83
+ 463 8
= 6272 6339
imp 6340 83
all 6341
imp 6342 83
imp 6338 6343
imp 6334 6344
+ 1016 0
= 6346 493
imp 6347 83
all 6348
imp 6349 83
+ 1727 0
+ 493 8
= 6351 6352
imp 6353 83
all 6354
imp 6355 83
imp 97 6356
imp 6350 6357
all 6358
+ 6241 0
= 6360 101
imp 6361 83
all 6362
imp 6363 83
+ 6241 20
+ 6365 0
= 6366 124
imp 6367 83
all 6368
imp 6369 83
imp 97 6370
imp 6364 6371
all 6372
all 6373
spec 133 512 406
spec 6374 442 6375
spec 6359 101 6376
spec 6345 116 6377
= 3082 372
imp 6379 83
all 6380
imp 6381 83
+ 449 0
= 6383 116
imp 6384 83
all 6385
imp 6386 83
+ 473 0
= 6388 225
imp 6389 83
all 6390
imp 6391 83
= 3233 8
imp 6393 83
all 6394
imp 6395 83
+ 225 8
= 6330 6397
imp 6398 83
all 6399
imp 6400 83
imp 6396 6401
imp 6392 6402
+ 1015 0
= 6404 224
imp 6405 83
all 6406
imp 6407 83
+ 2011 0
+ 224 8
= 6409 6410
imp 6411 83
all 6412
imp 6413 83
imp 97 6414
imp 6408 6415
all 6416
+ 6240 0
= 6418 101
imp 6419 83
all 6420
imp 6421 83
+ 6240 20
+ 6423 0
= 6424 124
imp 6425 83
all 6426
imp 6427 83
imp 97 6428
imp 6422 6429
all 6430
all 6431
spec 133 318 406
spec 6432 101 6433
spec 6417 116 6434
spec 6403 370 6435
= 6388 8
imp 6437 83
all 6438
imp 6439 83
imp 2021 6440
spec 99 318 406
spec 6441 101 6442
mp 336 6443 406
mp 6387 6436 6444
imp 1721 6396
spec 99 116 406
spec 6446 370 6447
mp 371 6448 406
mp 6382 6445 6449
mp 6329 6378 6450
= 101 116
imp 1715 6338
spec 99 101 406
spec 6453 116 6454
= 0 225
refl 116
law 6457
subst 6456 116 101 406 6458
mp 6452 6455 6459
mp 6324 6451 6460
mp 6271 6320 6461
= 225 373
imp 1404 6280
spec 99 225 406
spec 6464 373 6465
= 0 433
refl 373
law 6468
subst 6467 373 225 406 6469
mp 6463 6466 6470
mp 6266 6462 6471
mp 6211 6262 6472
mp 414 6473 406
mp 458 6206 6474
mp 441 446 6475
intro 6476
mp 415 429 6477
mp 394 408 6478
s 101
+ 6480 0
= 6481 246
imp 6482 83
all 6483
imp 6484 83
imp 6485 83
s 116
+ 6487 0
= 6488 8
imp 6489 83
all 6490
imp 6491 83
imp 6492 83
imp 6493 402
spec 202 20 406
spec 6494 224 6495
+ 452 246
s 6497
+ 6498 0
= 6499 6497
imp 6500 83
all 6501
imp 6502 83
+ 514 224
spec 161 6504 406
+ 434 6480
+ 6506 0
= 6507 6497
imp 6508 83
all 6509
imp 6510 83
= 6499 6506
imp 6512 83
all 6513
imp 6514 83
+ 476 262
s 6516
+ 6517 0
+ 467 6487
= 6518 6519
imp 6520 83
all 6521
imp 6522 83
+ 6519 0
= 6524 8
imp 6525 83
all 6526
imp 6527 83
= 6518 8
imp 6529 83
all 6530
imp 6531 83
imp 6528 6532
imp 6523 6533
+ 1018 268
s 6535
+ 6536 0
= 6537 20
imp 6538 83
all 6539
imp 6540 83
= 6537 8
imp 6542 83
all 6543
imp 6544 83
imp 97 6545
imp 6541 6546
all 6547
+ 444 148
s 6504
spec 114 6550 406
spec 6548 6549 6551
spec 6534 6504 6552
+ 6550 1
= 6554 6549
spec 6513 1 406
+ 6498 1
= 6557 0
= 0 6506
= 6506 0
+ 550 1740
+ 51 6561
+ 4308 6562
+ 4307 6561
= 6564 538
+ 217 1753
+ 4313 6566
= 6567 586
+ 51 6566
+ 4316 6569
= 6570 591
imp 6568 6571
imp 565 6572
+ 551 1769
+ 4322 6574
= 6575 8
+ 51 6574
+ 4325 6577
= 6578 614
imp 6576 6579
imp 565 6580
all 6581
+ 552 1786
+ 4332 6583
= 6584 8
+ 51 6583
+ 4335 6586
= 6587 235
imp 6585 6588
imp 619 6589
all 6590
all 6591
spec 4357 6561 4358
spec 6592 54 6593
spec 6582 538 6594
spec 6573 0 6595
mp 565 6596 689
+ 4306 1740
= 6598 537
+ 4312 1753
= 6600 585
+ 51 1753
+ 4368 6602
= 6603 698
imp 6601 6604
imp 565 6605
+ 4321 1769
= 6607 8
+ 51 1769
+ 4375 6609
= 6610 614
imp 6608 6611
imp 565 6612
all 6613
+ 4331 1786
= 6615 8
+ 51 1786
+ 4383 6617
= 6618 235
imp 6616 6619
imp 619 6620
all 6621
all 6622
spec 4399 1740 4400
spec 6623 54 6624
spec 6614 537 6625
spec 6606 8 6626
mp 565 6627 689
+ 4055 1739
= 6629 536
+ 4064 1752
= 6631 584
+ 4410 1871
= 6633 744
imp 6632 6634
imp 924 6635
+ 4076 1768
= 6637 8
+ 4417 1879
= 6639 614
imp 6638 6640
imp 924 6641
all 6642
+ 4089 1785
= 6644 8
+ 4425 1888
= 6646 235
imp 6645 6647
imp 937 6648
all 6649
all 6650
spec 4441 1739 4442
spec 6651 54 6652
spec 6643 536 6653
spec 6636 20 6654
mp 924 6655 980
+ 4054 1738
= 6657 535
+ 4063 1751
= 6659 583
+ 4196 1916
= 6661 790
imp 6660 6662
imp 565 6663
+ 4075 1767
= 6665 8
+ 4203 1924
= 6667 614
imp 6666 6668
imp 565 6669
all 6670
+ 4088 1784
= 6672 8
+ 4211 1933
= 6674 235
imp 6673 6675
imp 619 6676
all 6677
all 6678
spec 4480 1738 4481
spec 6679 54 6680
spec 6671 535 6681
spec 6664 101 6682
mp 565 6683 689
+ 4053 1031
= 6685 534
+ 4062 1047
= 6687 582
+ 4235 1957
= 6689 836
imp 6688 6690
imp 565 6691
+ 4074 1066
= 6693 8
+ 4242 1963
= 6695 614
imp 6694 6696
imp 565 6697
all 6698
+ 4087 1086
= 6700 8
+ 4250 1970
= 6702 235
imp 6701 6703
imp 619 6704
all 6705
all 6706
spec 4519 1031 4520
spec 6707 54 6708
spec 6699 534 6709
spec 6692 116 6710
mp 565 6711 689
+ 554 543
= 6713 533
+ 574 567
= 6715 581
+ 4262 1312
= 6717 882
imp 6716 6718
imp 565 6719
+ 603 596
= 6721 8
+ 4267 1320
= 6723 614
imp 6722 6724
imp 565 6725
all 6726
+ 628 621
= 6728 8
+ 4273 1329
= 6730 235
imp 6729 6731
imp 619 6732
all 6733
all 6734
spec 4558 543 4559
spec 6735 54 6736
spec 6727 533 6737
spec 6720 225 6738
mp 565 6739 689
+ 926 925
= 6741 928
imp 922 6742
imp 565 6743
= 6741 614
imp 932 6745
imp 565 6746
all 6747
= 6741 235
imp 932 6749
imp 619 6750
all 6751
all 6752
spec 4584 54 4585
spec 6753 54 6754
spec 6748 532 6755
spec 6744 224 6756
mp 565 6757 689
mp 922 6758 990
mp 6714 6740 6759
mp 6686 6712 6760
mp 6658 6684 6761
mp 6630 6656 6762
mp 6599 6628 6763
mp 6565 6597 6764
= 148 6562
= 6480 0
= 6506 4601
imp 6767 6768
imp 4600 6769
= 6487 0
= 6519 11
imp 6771 6772
imp 4605 6773
all 6774
spec 4616 148 4617
spec 6775 4308 6776
spec 6770 6562 6777
mp 4598 6778 6148
= 943 0
+ 2455 2628
+ 2454 2627
= 6782 6561
+ 2462 2633
= 6784 6566
+ 2466 2637
= 6786 6569
imp 6785 6787
imp 1352 6788
+ 2474 2643
= 6790 8
+ 2478 2647
= 6792 1359
imp 6791 6793
imp 1352 6794
all 6795
+ 2487 2654
= 6797 8
+ 2491 2658
= 6799 235
imp 6798 6800
imp 1364 6801
all 6802
all 6803
spec 3365 2627 3366
spec 6804 1 6805
spec 6796 6561 6806
spec 6789 0 6807
mp 1352 6808 1391
+ 2453 2450
= 6810 1740
+ 2461 2459
= 6812 1753
+ 2521 2687
= 6814 6602
imp 6813 6815
imp 1352 6816
+ 2473 2471
= 6818 8
+ 2529 2695
= 6820 1359
imp 6819 6821
imp 1352 6822
all 6823
+ 2486 2484
= 6825 8
+ 2538 2704
= 6827 235
imp 6826 6828
imp 1364 6829
all 6830
all 6831
spec 3407 2450 3408
spec 6832 1 6833
spec 6824 1740 6834
spec 6817 8 6835
mp 1352 6836 1391
+ 1739 2022
= 6838 1739
+ 1752 2030
= 6840 1752
+ 2562 2561
= 6842 1871
imp 6841 6843
imp 924 6844
+ 1768 2041
= 6846 8
+ 2568 2567
= 6848 614
imp 6847 6849
imp 924 6850
all 6851
+ 1785 2053
= 6853 8
+ 2575 2574
= 6855 235
imp 6854 6856
imp 937 6857
all 6858
all 6859
spec 4185 2022 4186
spec 6860 54 6861
spec 6852 1739 6862
spec 6845 20 6863
mp 924 6864 980
+ 1738 1432
= 6866 1738
+ 1751 1444
= 6868 1751
+ 1916 2176
= 6870 1916
imp 6869 6871
imp 1352 6872
+ 1767 1460
= 6874 8
+ 1924 2183
= 6876 1359
imp 6875 6877
imp 1352 6878
all 6879
+ 1784 1477
= 6881 8
+ 1933 2191
= 6883 235
imp 6882 6884
imp 1364 6885
all 6886
all 6887
spec 1950 1432 1951
spec 6888 1 6889
spec 6880 1738 6890
spec 6873 101 6891
mp 1352 6892 1391
+ 1957 1647
= 6894 1957
imp 1646 6895
imp 1352 6896
+ 1963 1654
= 6898 1359
imp 1653 6899
imp 1352 6900
all 6901
+ 1970 1662
= 6903 235
imp 1661 6904
imp 1364 6905
all 6906
all 6907
spec 3517 1431 3518
spec 6908 1 6909
spec 6902 1031 6910
spec 6897 116 6911
mp 1352 6912 1391
mp 1644 6913 1705
mp 6867 6893 6914
mp 6839 6865 6915
mp 6811 6837 6916
mp 6783 6809 6917
= 943 3584
imp 403 6919
imp 3583 6920
+ 54 116
= 6922 11
imp 1715 6923
imp 3588 6924
all 6925
spec 3600 20 3601
spec 6926 2455 6927
spec 6921 2628 6928
mp 2599 6929 3050
mp 2863 6930 2971
subst 6780 6781 6562 6918 6931
spec 215 20 406
subst 6767 3595 6562 6932 6933
mp 6766 6779 6934
subst 6560 6563 539 6765 6935
refl 6549
law 6937
subst 6559 6549 539 6936 6938
= 6550 539
= 6498 4025
= 6557 4028
imp 4027 6942
imp 6941 6943
= 6517 8
+ 6517 1
= 6946 11
imp 4027 6947
imp 6945 6948
all 6949
= 6536 8
+ 6536 20
= 6952 11
imp 205 6953
imp 6951 6954
all 6955
all 6956
spec 212 6550 406
spec 6957 1 6958
spec 6950 539 6959
spec 6944 3714 6960
= 6498 0
+ 54 6504
+ 54 6497
= 6964 0
= 6504 4058
= 6497 0
= 6964 3584
imp 6967 6968
imp 3583 6969
= 6516 0
+ 54 6516
= 6972 11
imp 6971 6973
imp 3588 6974
all 6975
spec 3600 6504 3601
spec 6976 2455 6977
spec 6970 4058 6978
mp 2599 6979 3050
+ 549 3308
+ 548 3307
= 6982 4057
+ 572 3317
= 6984 4066
+ 588 3320
= 6986 4069
imp 6985 6987
imp 565 6988
+ 601 3330
= 6990 8
+ 611 3333
= 6992 614
imp 6991 6993
imp 565 6994
all 6995
+ 626 3344
= 6997 8
+ 636 3347
= 6999 235
imp 6998 7000
imp 619 7001
all 7002
all 7003
spec 661 3307 684
spec 7004 54 7005
spec 6996 4057 7006
spec 6989 0 7007
mp 565 7008 689
+ 547 3306
= 7010 4056
+ 571 3316
= 7012 4065
+ 695 3376
= 7014 4118
imp 7013 7015
imp 565 7016
+ 600 3329
= 7018 8
+ 704 3383
= 7020 614
imp 7019 7021
imp 565 7022
all 7023
+ 625 3343
= 7025 8
+ 713 3391
= 7027 235
imp 7026 7028
imp 619 7029
all 7030
all 7031
spec 730 3306 731
spec 7032 54 7033
spec 7024 4056 7034
spec 7017 8 7035
mp 565 7036 689
+ 546 3305
= 7038 4055
+ 570 3315
= 7040 4064
+ 741 3418
= 7042 4157
imp 7041 7043
imp 565 7044
+ 599 3328
= 7046 8
+ 750 3425
= 7048 614
imp 7047 7049
imp 565 7050
all 7051
+ 624 3342
= 7053 8
+ 759 3433
= 7055 235
imp 7054 7056
imp 619 7057
all 7058
all 7059
spec 776 3305 777
spec 7060 54 7061
spec 7052 4055 7062
spec 7045 20 7063
mp 565 7064 689
+ 545 3304
= 7066 4054
+ 569 3314
= 7068 4063
+ 787 3458
= 7070 4196
imp 7069 7071
imp 565 7072
+ 598 3327
= 7074 8
+ 796 3465
= 7076 614
imp 7075 7077
imp 565 7078
all 7079
+ 623 3341
= 7081 8
+ 805 3473
= 7083 235
imp 7082 7084
imp 619 7085
all 7086
all 7087
spec 822 3304 823
spec 7088 54 7089
spec 7080 4054 7090
spec 7073 101 7091
mp 565 7092 689
+ 544 3303
= 7094 4053
+ 568 3313
= 7096 4062
+ 833 3489
= 7098 4235
imp 7097 7099
imp 565 7100
+ 597 3326
= 7102 8
+ 842 3496
= 7104 614
imp 7103 7105
imp 565 7106
all 7107
+ 622 3340
= 7109 8
+ 851 3504
= 7111 235
imp 7110 7112
imp 619 7113
all 7114
all 7115
spec 868 3303 869
spec 7116 54 7117
spec 7108 4053 7118
spec 7101 116 7119
mp 565 7120 689
+ 879 3528
= 7122 4262
imp 3527 7123
imp 565 7124
+ 888 3535
= 7126 614
imp 3534 7127
imp 565 7128
all 7129
+ 897 3543
= 7131 235
imp 3542 7132
imp 619 7133
all 7134
all 7135
spec 914 3302 915
spec 7136 54 7137
spec 7130 554 7138
spec 7125 225 7139
mp 565 7140 689
mp 3525 7141 3574
mp 7095 7121 7142
mp 7067 7093 7143
mp 7039 7065 7144
mp 7011 7037 7145
mp 6983 7009 7146
= 6497 1003
imp 1410 7148
imp 1001 7149
= 6516 11
imp 3589 7151
imp 1007 7152
all 7153
spec 1025 224 1026
spec 7154 549 7155
spec 7150 3308 7156
mp 999 7157 3297
mp 3581 7158 3704
subst 6967 6981 4058 7147 7159
mp 6966 6980 7160
subst 6965 4059 539 4290 7161
spec 215 6504 406
subst 6962 6963 539 7162 7163
mp 6940 6961 7164
mp 4023 7165 6200
subst 6558 3715 539 4022 7166
subst 6558 539 6549 6939 7167
mp 6555 6556 7168
intro 7169
mp 6515 6553 7170
+ 434 0
= 7172 452
imp 7173 83
all 7174
imp 7175 83
+ 467 0
= 7177 476
imp 7178 83
all 7179
imp 7180 83
+ 476 8
= 6524 7182
imp 7183 83
all 7184
imp 7185 83
imp 6492 7186
imp 7181 7187
+ 497 0
= 7189 1018
imp 7190 83
all 7191
imp 7192 83
+ 4611 0
+ 1018 8
= 7194 7195
imp 7196 83
all 7197
imp 7198 83
imp 97 7199
imp 7193 7200
all 7201
+ 246 495
+ 7203 262
+ 225 301
+ 7205 54
+ 7204 7206
+ 7207 0
= 7208 101
imp 7209 83
all 7210
imp 7211 83
+ 7207 20
+ 7213 0
= 7214 124
imp 7215 83
all 7216
imp 7217 83
imp 97 7218
imp 7212 7219
all 7220
all 7221
spec 133 444 406
spec 7222 514 7223
spec 7202 148 7224
spec 7188 224 7225
+ 433 0
= 7227 224
imp 7228 83
all 7229
imp 7230 83
+ 431 0
= 7232 451
imp 7233 83
all 7234
imp 7235 83
+ 464 0
= 7237 475
imp 7238 83
all 7239
imp 7240 83
+ 466 0
= 7242 8
imp 7243 83
all 7244
imp 7245 83
+ 475 8
= 7177 7247
imp 7248 83
all 7249
imp 7250 83
imp 7246 7251
imp 7241 7252
+ 494 0
= 7254 1017
imp 7255 83
all 7256
imp 7257 83
+ 4952 0
+ 1017 8
= 7259 7260
imp 7261 83
all 7262
imp 7263 83
imp 97 7264
imp 7258 7265
all 7266
+ 7204 0
= 7268 101
imp 7269 83
all 7270
imp 7271 83
+ 7204 20
+ 7273 0
= 7274 124
imp 7275 83
all 7276
imp 7277 83
imp 97 7278
imp 7272 7279
all 7280
all 7281
spec 133 443 406
spec 7282 513 7283
spec 7267 373 7284
spec 7253 225 7285
= 3082 116
imp 7287 83
all 7288
imp 7289 83
+ 430 0
= 7291 450
imp 7292 83
all 7293
imp 7294 83
+ 463 0
= 7296 474
imp 7297 83
all 7298
imp 7299 83
+ 474 8
= 7237 7301
imp 7302 83
all 7303
imp 7304 83
imp 6396 7305
imp 7300 7306
+ 493 0
= 7308 1016
imp 7309 83
all 7310
imp 7311 83
+ 5225 0
+ 1016 8
= 7313 7314
imp 7315 83
all 7316
imp 7317 83
imp 97 7318
imp 7312 7319
all 7320
+ 7203 0
= 7322 101
imp 7323 83
all 7324
imp 7325 83
+ 7203 20
+ 7327 0
= 7328 124
imp 7329 83
all 7330
imp 7331 83
imp 97 7332
imp 7326 7333
all 7334
all 7335
spec 133 442 406
spec 7336 512 7337
spec 7321 116 7338
spec 7307 101 7339
+ 372 0
= 7341 225
imp 7342 83
all 7343
imp 7344 83
= 117 449
imp 7346 83
all 7347
imp 7348 83
= 3082 473
imp 7350 83
all 7351
imp 7352 83
+ 432 0
= 7354 8
imp 7355 83
all 7356
imp 7357 83
+ 473 8
= 7296 7359
imp 7360 83
all 7361
imp 7362 83
imp 7358 7363
imp 7353 7364
= 3233 1015
imp 7366 83
all 7367
imp 7368 83
+ 5474 0
+ 1015 8
= 7370 7371
imp 7372 83
all 7373
imp 7374 83
imp 97 7375
imp 7369 7376
all 7377
+ 246 20
+ 7379 0
= 7380 124
imp 7381 83
all 7382
imp 7383 83
imp 97 7384
imp 390 7385
all 7386
all 7387
spec 133 101 406
spec 7388 318 7389
spec 7378 370 7390
spec 7365 116 7391
= 101 318
spec 6453 318 6454
= 0 449
refl 318
law 7396
subst 7395 318 101 406 7397
mp 7393 7394 7398
mp 7349 7392 7399
= 370 116
imp 5462 7358
spec 99 370 406
spec 7402 116 7403
subst 6456 116 370 406 6458
mp 7401 7404 7405
mp 7345 7400 7406
mp 7295 7340 7407
spec 6446 101 6447
mp 357 7409 406
mp 7290 7408 7410
mp 7236 7286 7411
imp 4940 7246
spec 99 373 406
spec 7413 225 7414
mp 374 7415 406
mp 7231 7412 7416
mp 7176 7226 7417
mp 6485 7418 406
mp 6511 7171 7419
mp 6503 6505 7420
intro 7421
mp 6486 6496 7422
mp 390 6479 7423
intro 7424
intro 7425
intro 7426
intro 7427
gen 7428
gen 7429
gen 7430
gen 7431
gen 7432
gen 7433
gen 7434
spec 385 0 7435
spec 384 246 7436
spec 369 253 7437
spec 353 263 7438
spec 335 8 7439
spec 317 20 7440
spec 297 250 7441
mp 264 7442 406
mp 255 7443 406
mp 281 7444 406
mp 283 7445 406
intro 7446
* 0 262
= 288 7448
refl 253
law 7450
subst 7449 252 262 406 7451
mp 281 7447 7452
intro 7453
s 358
+ 7455 0
= 7456 301
imp 7457 83
all 7458
imp 7459 83
s 301
+ 7461 0
s 7455
= 7462 7463
imp 7464 83
all 7465
imp 7466 83
+ 0 116
s 7468
= 7469 268
imp 7467 7470
imp 7460 7471
s 309
+ 7473 0
= 7474 319
imp 7475 83
all 7476
imp 7477 83
s 319
+ 7479 0
s 7473
= 7480 7481
imp 7482 83
all 7483
imp 7484 83
s 16
= 7486 301
imp 7485 7487
imp 7478 7488
all 7489
= 7474 101
imp 7491 83
all 7492
imp 7493 83
= 6481 7481
imp 7495 83
all 7496
imp 7497 83
= 7486 20
imp 7498 7499
imp 7494 7500
all 7501
all 7502
= 102 7473
imp 7504 83
all 7505
imp 7506 83
s 447
+ 7508 0
= 7509 8
imp 7510 83
all 7511
imp 7512 83
= 11 7508
imp 7514 83
all 7515
imp 7516 83
= 7473 0
imp 7517 7518
imp 7513 7519
spec 191 7486 406
spec 7520 20 7521
= 6481 7473
imp 7523 83
all 7524
imp 7525 83
imp 7526 83
spec 6494 7486 6495
+ 101 7473
s 7529
+ 7530 0
= 7531 7529
imp 7532 83
all 7533
imp 7534 83
+ 20 7486
spec 161 7536 406
+ 7473 6480
+ 7538 0
= 7539 7529
imp 7540 83
all 7541
imp 7542 83
= 7531 7538
imp 7544 83
all 7545
imp 7546 83
+ 116 7508
s 7548
+ 7549 0
+ 7508 6487
= 7550 7551
imp 7552 83
all 7553
imp 7554 83
+ 7551 0
= 7556 8
imp 7557 83
all 7558
imp 7559 83
= 7550 8
imp 7561 83
all 7562
imp 7563 83
imp 7560 7564
imp 7555 7565
s 471
+ 225 7567
s 7568
+ 7569 0
= 7570 20
imp 7571 83
all 7572
imp 7573 83
= 7570 8
imp 7575 83
all 7576
imp 7577 83
imp 97 7578
imp 7574 7579
all 7580
+ 7486 148
s 7536
spec 114 7583 406
spec 7581 7582 7584
spec 7566 7536 7585
+ 7583 1
= 7587 7582
spec 7545 1 406
+ 7530 1
= 7590 0
+ 527 532
+ 526 7592
+ 55 7593
= 0 7538
= 7538 0
+ 217 54
+ 526 7597
+ 55 7598
+ 527 54
+ 550 7600
+ 51 7601
+ 7599 7602
+ 7598 7601
= 7604 7593
+ 551 54
+ 527 7606
+ 528 54
+ 217 7608
+ 7607 7609
+ 528 532
+ 527 7611
= 7610 7612
+ 55 7607
+ 51 7609
+ 7614 7615
+ 55 7612
= 7616 7617
imp 7613 7618
imp 565 7619
+ 552 54
+ 528 7621
+ 529 54
+ 551 7623
+ 7622 7624
= 7625 8
+ 55 7622
+ 51 7624
+ 7627 7628
= 7629 614
imp 7626 7630
imp 565 7631
all 7632
+ 553 54
+ 529 7634
+ 530 54
+ 552 7636
+ 7635 7637
= 7638 8
+ 55 7635
+ 51 7637
+ 7640 7641
= 7642 235
imp 7639 7643
imp 619 7644
all 7645
all 7646
+ 544 101
= 7648 8
+ 55 544
+ 7650 654
= 7651 235
imp 7649 7652
imp 619 7653
all 7654
all 7655
all 7656
spec 670 7598 683
spec 7657 7601 7658
spec 7647 54 7659
spec 7633 7593 7660
spec 7620 0 7661
mp 565 7662 689
+ 7597 7600
= 7664 7592
+ 7606 7608
= 7666 7611
+ 55 7606
+ 51 7608
+ 7668 7669
+ 55 7611
= 7670 7671
imp 7667 7672
imp 565 7673
+ 7621 7623
= 7675 8
+ 55 7621
+ 51 7623
+ 7677 7678
= 7679 614
imp 7676 7680
imp 565 7681
all 7682
+ 7634 7636
= 7684 8
+ 55 7634
+ 51 7636
+ 7686 7687
= 7688 235
imp 7685 7689
imp 619 7690
all 7691
all 7692
+ 543 101
= 7694 8
+ 55 543
+ 7696 654
= 7697 235
imp 7695 7698
imp 619 7699
all 7700
all 7701
all 7702
spec 670 7597 683
spec 7703 7600 7704
spec 7693 54 7705
spec 7683 7592 7706
spec 7674 8 7707
mp 565 7708 689
spec 931 20 978
mp 924 7710 980
mp 922 7711 990
mp 7665 7709 7712
mp 7605 7663 7713
= 148 7602
= 7486 7599
+ 526 7607
= 7473 7717
+ 7717 0
= 7538 7719
imp 6767 7720
imp 7718 7721
= 7508 8
= 7551 11
imp 6771 7724
imp 7723 7725
all 7726
= 7567 8
+ 7567 20
= 7729 11
imp 205 7730
imp 7728 7731
all 7732
all 7733
spec 212 7486 406
spec 7734 148 7735
spec 7727 7599 7736
spec 7722 7602 7737
+ 54 16
+ 54 309
= 7740 0
+ 550 7597
+ 51 7742
+ 217 1
+ 526 7744
+ 55 7745
+ 7743 7746
+ 7742 7745
= 7748 7598
+ 217 7606
+ 551 1
+ 527 7751
+ 7750 7752
= 7753 7607
+ 51 7750
+ 55 7752
+ 7755 7756
= 7757 7614
imp 7754 7758
imp 924 7759
+ 551 7621
+ 552 1
+ 528 7762
+ 7761 7763
= 7764 8
+ 51 7761
+ 55 7763
+ 7766 7767
= 7768 614
imp 7765 7769
imp 924 7770
all 7771
+ 552 7634
+ 553 1
+ 529 7774
+ 7773 7775
= 7776 8
+ 51 7773
+ 55 7775
+ 7778 7779
= 7780 235
imp 7777 7781
imp 937 7782
all 7783
all 7784
+ 1031 101
= 7786 8
+ 51 1031
+ 7788 945
= 7789 235
imp 7787 7790
imp 937 7791
all 7792
all 7793
all 7794
spec 961 7742 974
spec 7795 7745 7796
spec 7785 54 7797
spec 7772 7598 7798
spec 7760 0 7799
mp 924 7800 980
+ 7597 7744
= 7802 7597
+ 7606 7751
= 7804 7606
+ 51 7606
+ 55 7751
+ 7806 7807
= 7808 7668
imp 7805 7809
imp 924 7810
+ 7621 7762
= 7812 8
+ 51 7621
+ 55 7762
+ 7814 7815
= 7816 614
imp 7813 7817
imp 924 7818
all 7819
+ 7634 7774
= 7821 8
+ 51 7634
+ 55 7774
+ 7823 7824
= 7825 235
imp 7822 7826
imp 937 7827
all 7828
all 7829
+ 51 543
+ 7831 945
= 7832 235
imp 7695 7833
imp 937 7834
all 7835
all 7836
all 7837
spec 961 7597 974
spec 7838 7744 7839
spec 7830 54 7840
spec 7820 7597 7841
spec 7811 8 7842
mp 924 7843 980
spec 1357 20 1389
mp 1352 7845 1391
mp 565 7846 689
mp 7803 7844 7847
mp 7749 7801 7848
= 16 7746
= 54 7743
+ 550 7750
= 54 7852
= 309 0
+ 7852 0
= 7740 7855
imp 7854 7856
imp 7853 7857
+ 54 447
= 7859 11
imp 2624 7860
imp 3588 7861
all 7862
spec 3600 16 3601
spec 7863 7743 7864
spec 7858 7746 7865
= 54 7742
spec 2978 7742 2980
= 54 7597
spec 2984 7597 2990
spec 2994 54 3000
mp 3032 7871 3043
mp 7869 7870 7872
mp 7867 7868 7873
mp 7851 7866 7874
+ 550 7744
+ 55 7876
+ 51 7745
+ 7877 7878
+ 7876 7745
= 7880 7745
+ 217 7751
+ 7882 7752
= 7883 7752
+ 55 7882
+ 51 7752
+ 7885 7886
= 7887 7756
imp 7884 7888
imp 565 7889
+ 551 7762
+ 7891 7763
= 7892 8
+ 55 7891
+ 51 7763
+ 7894 7895
= 7896 614
imp 7893 7897
imp 565 7898
all 7899
+ 552 7774
+ 7901 7775
= 7902 8
+ 55 7901
+ 51 7775
+ 7904 7905
= 7906 235
imp 7903 7907
imp 619 7908
all 7909
all 7910
+ 1431 101
= 7912 8
+ 55 1431
+ 7914 654
= 7915 235
imp 7913 7916
imp 619 7917
all 7918
all 7919
all 7920
spec 670 7876 683
spec 7921 7745 7922
spec 7911 54 7923
spec 7900 7745 7924
spec 7890 0 7925
mp 565 7926 689
+ 7744 7744
= 7928 7744
+ 7751 7751
= 7930 7751
+ 51 7751
+ 7932 7807
= 7933 7807
imp 7931 7934
imp 924 7935
+ 7762 7762
= 7937 8
+ 51 7762
+ 7939 7815
= 7940 614
imp 7938 7941
imp 924 7942
all 7943
+ 7774 7774
= 7945 8
+ 51 7774
+ 7947 7824
= 7948 235
imp 7946 7949
imp 937 7950
all 7951
all 7952
+ 1037 101
= 7954 8
+ 51 1037
+ 7956 945
= 7957 235
imp 7955 7958
imp 937 7959
all 7960
all 7961
all 7962
spec 961 7744 974
spec 7963 7744 7964
spec 7953 54 7965
spec 7944 7744 7966
spec 7936 8 7967
mp 924 7968 980
spec 2840 20 2853
mp 1352 7970 1391
mp 1352 7971 1391
mp 7929 7969 7972
mp 7881 7927 7973
= 8 7878
= 0 7877
+ 526 7882
= 8 7977
+ 7977 0
= 309 7979
imp 205 7980
imp 7978 7981
= 447 11
imp 403 7983
imp 40 7984
all 7985
spec 211 8 2342
spec 7986 7877 7987
spec 7982 7878 7988
= 0 7977
= 7977 0
+ 0 7876
+ 8 7882
= 7993 11
= 7882 0
+ 1 7744
+ 1 7751
= 7997 5
= 7751 0
= 7751 2
refl 7744
law 8001
subst 8000 217 1 2420 8002
subst 7999 1351 1 2355 8003
refl 7996
law 8005
subst 7998 7744 1 8004 8006
+ 0 7751
= 7882 8008
refl 7876
law 8010
subst 8009 550 1 2431 8011
subst 7995 7996 1351 8007 8012
subst 7995 1351 1 2355 8013
refl 7992
law 8015
subst 7994 7876 1 8014 8016
+ 0 7882
= 7977 8018
refl 7877
law 8020
subst 8019 55 0 2442 8021
subst 7991 7992 2 8017 8022
subst 7991 2 0 2349 8023
subst 7990 7877 0 8024 8021
mp 7976 7989 8025
+ 550 7752
= 0 8027
= 8027 0
+ 1 7745
+ 1 7752
= 8031 5
= 7752 0
+ 8 7744
+ 20 7751
= 8035 28
refl 8034
law 8037
subst 8036 7744 1 8004 8038
= 7752 8008
refl 7745
law 8041
subst 8040 526 8 2903 8042
subst 8033 8034 2893 8039 8043
subst 8033 2893 8 2895 8044
refl 8030
law 8046
subst 8032 7745 8 8045 8047
+ 0 7752
= 8027 8049
refl 7878
law 8051
subst 8050 51 1 2914 8052
subst 8029 8030 2887 8048 8053
subst 8029 2887 8 2888 8054
subst 8028 7878 8 8055 8052
mp 7975 8026 8056
subst 7854 7879 7746 7974 8057
mp 7850 7875 8058
subst 7741 7747 7599 7849 8059
spec 215 16 406
subst 7518 7739 7599 8060 8061
mp 7716 7738 8062
+ 527 1
+ 550 8064
+ 51 8065
+ 7743 8066
+ 7742 8065
= 8068 7601
+ 528 1
+ 217 8070
+ 7750 8071
= 8072 7609
+ 51 8071
+ 7755 8074
= 8075 7615
imp 8073 8076
imp 1352 8077
+ 529 1
+ 551 8079
+ 7761 8080
= 8081 8
+ 51 8080
+ 7766 8083
= 8084 1359
imp 8082 8085
imp 1352 8086
all 8087
+ 530 1
+ 552 8089
+ 7773 8090
= 8091 8
+ 51 8090
+ 7778 8093
= 8094 235
imp 8092 8095
imp 1364 8096
all 8097
all 8098
+ 7788 654
= 8100 235
imp 7787 8101
imp 1364 8102
all 8103
all 8104
all 8105
spec 1384 7742 1385
spec 8106 8065 8107
spec 8099 1 8108
spec 8088 7601 8109
spec 8078 0 8110
mp 1352 8111 1391
+ 7597 8064
= 8113 7600
+ 7606 8070
= 8115 7608
+ 51 8070
+ 7806 8117
= 8118 7669
imp 8116 8119
imp 1352 8120
+ 7621 8079
= 8122 8
+ 51 8079
+ 7814 8124
= 8125 1359
imp 8123 8126
imp 1352 8127
all 8128
+ 7634 8089
= 8130 8
+ 51 8089
+ 7823 8132
= 8133 235
imp 8131 8134
imp 1364 8135
all 8136
all 8137
+ 7831 654
= 8139 235
imp 7695 8140
imp 1364 8141
all 8142
all 8143
all 8144
spec 1384 7597 1385
spec 8145 8064 8146
spec 8138 1 8147
spec 8129 7600 8148
spec 8121 8 8149
mp 1352 8150 1391
spec 3559 20 3571
mp 924 8152 980
mp 565 8153 689
mp 8114 8151 8154
mp 8069 8112 8155
= 20 8066
= 943 7855
imp 403 8158
imp 7853 8159
spec 6926 7743 6927
spec 8160 8066 8161
mp 7851 8162 7874
+ 550 8071
= 0 8164
= 8164 0
+ 1 8065
+ 1 8071
= 8168 5
= 8071 0
+ 1 8064
+ 1 8070
= 8172 5
= 8070 0
= 8070 2
refl 8064
law 8176
subst 8175 527 20 2945 8177
subst 8174 2935 20 2937 8178
refl 8171
law 8180
subst 8173 8064 20 8179 8181
+ 0 8070
= 8071 8183
refl 8065
law 8185
subst 8184 550 1 2431 8186
subst 8170 8171 2925 8182 8187
subst 8170 2925 20 2926 8188
refl 8167
law 8190
subst 8169 8065 20 8189 8191
+ 0 8071
= 8164 8193
refl 8066
law 8195
subst 8194 51 1 2914 8196
subst 8166 8167 2925 8192 8197
subst 8166 2925 20 2926 8198
subst 8165 8066 20 8199 8196
mp 8157 8163 8200
subst 6780 8067 7602 8156 8201
subst 6767 3595 7602 8202 6933
mp 7715 8063 8203
subst 7596 7603 7594 7714 8204
refl 7582
law 8206
subst 7595 7582 7594 8205 8207
+ 51 7876
+ 7594 8209
+ 7593 7876
= 8211 7593
+ 7612 7882
= 8213 7612
+ 51 7882
+ 7617 8215
= 8216 7617
imp 8214 8217
imp 565 8218
+ 529 532
+ 528 8220
+ 8221 7891
= 8222 8
+ 55 8221
+ 51 7891
+ 8224 8225
= 8226 614
imp 8223 8227
imp 565 8228
all 8229
+ 530 532
+ 529 8231
+ 8232 7901
= 8233 8
+ 55 8232
+ 51 7901
+ 8235 8236
= 8237 235
imp 8234 8238
imp 619 8239
all 8240
all 8241
+ 534 101
= 8243 8
+ 55 534
+ 8245 654
= 8246 235
imp 8244 8247
imp 619 8248
all 8249
all 8250
all 8251
spec 670 7593 683
spec 8252 7876 8253
spec 8242 54 8254
spec 8230 7593 8255
spec 8219 0 8256
mp 565 8257 689
+ 7592 7744
= 8259 7592
+ 7611 7751
= 8261 7611
+ 7671 7932
= 8263 7671
imp 8262 8264
imp 565 8265
+ 8220 7762
= 8267 8
+ 55 8220
+ 8269 7939
= 8270 614
imp 8268 8271
imp 565 8272
all 8273
+ 8231 7774
= 8275 8
+ 55 8231
+ 8277 7947
= 8278 235
imp 8276 8279
imp 619 8280
all 8281
all 8282
+ 533 101
= 8284 8
+ 55 533
+ 8286 654
= 8287 235
imp 8285 8288
imp 619 8289
all 8290
all 8291
all 8292
spec 670 7592 683
spec 8293 7744 8294
spec 8283 54 8295
spec 8274 7592 8296
spec 8266 8 8297
mp 565 8298 689
spec 3989 20 4012
mp 565 8300 689
mp 3985 8301 4015
mp 8260 8299 8302
mp 8212 8258 8303
= 1 8209
= 7583 7594
+ 526 7612
= 7530 8307
+ 8307 0
= 7590 8309
imp 4027 8310
imp 8308 8311
= 7549 8
+ 7549 1
= 8314 11
imp 4027 8315
imp 8313 8316
all 8317
= 7569 8
+ 7569 20
= 8320 11
imp 205 8321
imp 8319 8322
all 8323
all 8324
spec 212 7583 406
spec 8325 1 8326
spec 8318 7594 8327
spec 8312 8209 8328
= 7530 0
+ 54 7536
+ 54 7529
= 8332 0
+ 526 7600
+ 55 8334
+ 7743 8335
+ 7742 8334
= 8337 7593
+ 527 7608
+ 7750 8339
= 8340 7612
+ 55 8339
+ 7755 8342
= 8343 7617
imp 8341 8344
imp 924 8345
+ 528 7623
+ 7761 8347
= 8348 8
+ 55 8347
+ 7766 8350
= 8351 614
imp 8349 8352
imp 924 8353
all 8354
+ 529 7636
+ 7773 8356
= 8357 8
+ 55 8356
+ 7778 8359
= 8360 235
imp 8358 8361
imp 937 8362
all 8363
all 8364
spec 7795 8334 7796
spec 8365 54 8366
spec 8355 7593 8367
spec 8346 0 8368
mp 924 8369 980
+ 55 7608
+ 7806 8371
= 8372 7671
imp 7667 8373
imp 924 8374
+ 55 7623
+ 7814 8376
= 8377 614
imp 7676 8378
imp 924 8379
all 8380
+ 55 7636
+ 7823 8382
= 8383 235
imp 7685 8384
imp 937 8385
all 8386
all 8387
spec 7838 7600 7839
spec 8388 54 8389
spec 8381 7592 8390
spec 8375 8 8391
mp 924 8392 980
mp 7665 8393 7712
mp 8338 8370 8394
= 7536 8335
= 7529 0
= 8332 7855
imp 8397 8398
imp 7853 8399
= 7548 0
+ 54 7548
= 8402 11
imp 8401 8403
imp 3588 8404
all 8405
spec 3600 7536 3601
spec 8406 7743 8407
spec 8400 8335 8408
mp 7851 8409 7874
+ 8066 7599
+ 8065 7598
= 8412 8334
+ 8071 7607
= 8414 8339
+ 8074 7614
= 8416 8342
imp 8415 8417
imp 924 8418
+ 8080 7622
= 8420 8
+ 8083 7627
= 8422 614
imp 8421 8423
imp 924 8424
all 8425
+ 8090 7635
= 8427 8
+ 8093 7640
= 8429 235
imp 8428 8430
imp 937 8431
all 8432
all 8433
+ 3303 101
= 8435 8
+ 51 3303
+ 8437 945
= 8438 235
imp 8436 8439
imp 937 8440
all 8441
all 8442
all 8443
spec 961 8065 974
spec 8444 7598 8445
spec 8434 54 8446
spec 8426 8334 8447
spec 8419 0 8448
mp 924 8449 980
+ 8064 7597
= 8451 7600
+ 8070 7606
= 8453 7608
+ 8117 7668
= 8455 8371
imp 8454 8456
imp 924 8457
+ 8079 7621
= 8459 8
+ 8124 7677
= 8461 614
imp 8460 8462
imp 924 8463
all 8464
+ 8089 7634
= 8466 8
+ 8132 7686
= 8468 235
imp 8467 8469
imp 937 8470
all 8471
all 8472
+ 3302 101
= 8474 8
+ 51 3302
+ 8476 945
= 8477 235
imp 8475 8478
imp 937 8479
all 8480
all 8481
all 8482
spec 961 8064 974
spec 8483 7597 8484
spec 8473 54 8485
spec 8465 7600 8486
spec 8458 8 8487
mp 924 8488 980
spec 5884 20 5904
mp 565 8490 689
mp 924 8491 980
mp 8452 8489 8492
mp 8413 8450 8493
= 101 8164
+ 8164 0
= 7529 8496
imp 7518 8497
imp 8495 8498
= 7508 0
= 7548 11
imp 8500 8501
imp 2875 8502
all 8503
+ 225 20
= 8505 11
imp 205 8506
imp 5467 8507
all 8508
all 8509
spec 212 20 406
spec 8510 7486 8511
spec 8504 8066 8512
spec 8499 7599 8513
mp 8157 8514 8200
mp 7716 8515 8062
subst 8397 8411 8335 8494 8516
mp 8396 8410 8517
subst 8333 8336 7594 8395 8518
spec 215 7536 406
subst 8330 8331 7594 8519 8520
mp 8306 8329 8521
= 1 7876
spec 6159 7876 6160
= 1 7744
spec 6164 7744 6165
spec 6169 1 6170
mp 6187 8527 6193
mp 8525 8526 8528
mp 8523 8524 8529
mp 8305 8522 8530
subst 7591 8210 7594 8304 8531
subst 7591 7594 7582 8208 8532
mp 7588 7589 8533
intro 8534
mp 7547 7586 8535
= 7509 116
imp 8537 83
all 8538
imp 8539 83
+ 116 8
= 7556 8541
imp 8542 83
all 8543
imp 8544 83
imp 6492 8545
imp 8540 8546
+ 7567 0
= 8548 225
imp 8549 83
all 8550
imp 8551 83
+ 7729 0
= 8553 6397
imp 8554 83
all 8555
imp 8556 83
imp 97 8557
imp 8552 8558
all 8559
s 1013
+ 8561 0
= 8562 101
imp 8563 83
all 8564
imp 8565 83
+ 8561 20
+ 8567 0
= 8568 124
imp 8569 83
all 8570
imp 8571 83
imp 97 8572
imp 8566 8573
all 8574
all 8575
spec 133 7486 406
spec 8576 20 8577
spec 8560 148 8578
spec 8547 7486 8579
mp 7494 8580 406
mp 7526 8581 406
mp 7543 8536 8582
mp 7535 7537 8583
intro 8584
mp 7527 7528 8585
mp 7494 7522 8586
+ 7481 0
= 8588 101
imp 8589 83
all 8590
imp 8591 83
imp 8592 83
s 7508
+ 8594 0
= 8595 8
imp 8596 83
all 8597
imp 8598 83
imp 8599 83
imp 8600 7517
spec 202 7486 406
spec 8601 20 8602
+ 7481 101
s 8604
+ 8605 0
= 8606 8604
imp 8607 83
all 8608
imp 8609 83
s 7486
+ 8611 20
spec 161 8612 406
+ 6480 7481
+ 8614 0
= 8615 8604
imp 8616 83
all 8617
imp 8618 83
= 8606 8614
imp 8620 83
all 8621
imp 8622 83
+ 8594 116
s 8624
+ 8625 0
+ 6487 8594
= 8626 8627
imp 8628 83
all 8629
imp 8630 83
+ 8627 0
= 8632 8
imp 8633 83
all 8634
imp 8635 83
= 8626 8
imp 8637 83
all 8638
imp 8639 83
imp 8636 8640
imp 8631 8641
s 7567
+ 8643 225
s 8644
+ 8645 0
= 8646 20
imp 8647 83
all 8648
imp 8649 83
= 8646 8
imp 8651 83
all 8652
imp 8653 83
imp 97 8654
imp 8650 8655
all 8656
+ 148 8611
s 8612
spec 114 8659 406
spec 8657 8658 8660
spec 8642 8612 8661
+ 8659 1
= 8663 8658
spec 8621 1 406
+ 8605 1
= 8666 0
s 532
+ 527 8668
+ 526 8669
+ 55 8670
= 0 8614
= 8614 0
+ 217 532
+ 526 8674
+ 55 8675
+ 7602 8676
+ 7601 8675
= 8678 8670
+ 551 532
+ 527 8680
+ 7609 8681
+ 528 8668
+ 527 8683
= 8682 8684
+ 55 8681
+ 7615 8686
+ 55 8684
= 8687 8688
imp 8685 8689
imp 924 8690
+ 552 532
+ 528 8692
+ 7624 8693
= 8694 8
+ 55 8693
+ 7628 8696
= 8697 614
imp 8695 8698
imp 924 8699
all 8700
+ 553 532
+ 529 8702
+ 7637 8703
= 8704 8
+ 55 8703
+ 7641 8706
= 8707 235
imp 8705 8708
imp 937 8709
all 8710
all 8711
+ 555 101
= 8713 8
+ 51 555
+ 8715 945
= 8716 235
imp 8714 8717
imp 937 8718
all 8719
all 8720
all 8721
spec 961 7601 974
spec 8722 8675 8723
spec 8712 54 8724
spec 8701 8670 8725
spec 8691 0 8726
mp 924 8727 980
+ 7600 8674
= 8729 8669
+ 7608 8680
= 8731 8683
+ 55 8680
+ 7669 8733
+ 55 8683
= 8734 8735
imp 8732 8736
imp 924 8737
+ 7623 8692
= 8739 8
+ 55 8692
+ 7678 8741
= 8742 614
imp 8740 8743
imp 924 8744
all 8745
+ 7636 8702
= 8747 8
+ 55 8702
+ 7687 8749
= 8750 235
imp 8748 8751
imp 937 8752
all 8753
all 8754
+ 554 101
= 8756 8
+ 51 554
+ 8758 945
= 8759 235
imp 8757 8760
imp 937 8761
all 8762
all 8763
all 8764
spec 961 7600 974
spec 8765 8674 8766
spec 8755 54 8767
spec 8746 8669 8768
spec 8738 8 8769
mp 924 8770 980
+ 54 532
= 8772 8668
+ 51 532
+ 926 8774
+ 55 8668
= 8775 8776
imp 8773 8777
imp 565 8778
= 8772 8
= 8775 614
imp 8780 8781
imp 565 8782
all 8783
= 8775 235
imp 8780 8785
imp 619 8786
all 8787
all 8788
spec 4584 532 4585
spec 8789 54 8790
spec 8784 8668 8791
spec 8779 20 8792
mp 565 8793 689
= 8772 0
+ 532 54
= 8796 0
s 3984
= 8798 165
refl 8798
law 8800
subst 8799 3984 532 4015 8801
addS 532 1
law 8803
subst 8797 8798 8668 8802 8804
+ 0 54
= 214 8806
spec 18 54 406
spec 8807 532 8808
subst 8795 8796 8668 8805 8809
mp 8773 8794 8810
mp 8730 8771 8811
mp 8679 8728 8812
= 8611 8676
+ 550 7609
= 6480 8815
= 7481 0
+ 8815 0
= 8614 8818
imp 8817 8819
imp 8816 8820
= 6487 8
= 8594 0
= 8627 11
imp 8823 8824
imp 8822 8825
all 8826
s 225
= 8828 8
+ 8828 20
= 8830 11
imp 205 8831
imp 8829 8832
all 8833
all 8834
spec 212 148 406
spec 8835 8611 8836
spec 8827 7602 8837
spec 8821 8676 8838
mp 7715 8839 8203
+ 54 7486
+ 54 7473
= 8842 0
+ 7743 7599
+ 7742 7598
= 8845 8675
+ 7750 7607
= 8847 8681
+ 7755 7614
= 8849 8686
imp 8848 8850
imp 924 8851
+ 7761 7622
= 8853 8
+ 7766 7627
= 8855 614
imp 8854 8856
imp 924 8857
all 8858
+ 7773 7635
= 8860 8
+ 7778 7640
= 8862 235
imp 8861 8863
imp 937 8864
all 8865
all 8866
spec 7795 7598 7796
spec 8867 54 8868
spec 8859 8675 8869
spec 8852 0 8870
mp 924 8871 980
+ 7597 7597
= 8873 8674
+ 7606 7606
= 8875 8680
+ 7806 7668
= 8877 8733
imp 8876 8878
imp 924 8879
+ 7621 7621
= 8881 8
+ 7814 7677
= 8883 614
imp 8882 8884
imp 924 8885
all 8886
+ 7634 7634
= 8888 8
+ 7823 7686
= 8890 235
imp 8889 8891
imp 937 8892
all 8893
all 8894
spec 7838 7597 7839
spec 8895 54 8896
spec 8887 8674 8897
spec 8880 8 8898
mp 924 8899 980
+ 925 925
= 8901 8774
imp 922 8902
imp 1352 8903
= 8901 1359
imp 932 8905
imp 1352 8906
all 8907
= 8901 235
imp 932 8909
imp 1364 8910
all 8911
all 8912
spec 1376 54 1386
spec 8913 1 8914
spec 8908 532 8915
spec 8904 20 8916
mp 1352 8917 1391
mp 922 8918 990
mp 8874 8900 8919
mp 8846 8872 8920
= 8842 7855
imp 7518 8922
imp 7853 8923
+ 54 7508
= 8925 11
imp 8500 8926
imp 3588 8927
all 8928
spec 3600 7486 3601
spec 8929 7743 8930
spec 8924 7599 8931
mp 7851 8932 7874
mp 7716 8933 8062
subst 8843 8844 8676 8921 8934
spec 215 7486 406
subst 8817 8841 8676 8935 8936
mp 8814 8840 8937
subst 8673 8677 8671 8813 8938
refl 8658
law 8940
subst 8672 8658 8671 8939 8941
+ 8671 8209
+ 8670 7876
= 8944 8670
+ 8684 7882
= 8946 8684
+ 8688 8215
= 8948 8688
imp 8947 8949
imp 565 8950
+ 529 8668
+ 528 8952
+ 8953 7891
= 8954 8
+ 55 8953
+ 8956 8225
= 8957 614
imp 8955 8958
imp 565 8959
all 8960
+ 530 8668
+ 529 8962
+ 8963 7901
= 8964 8
+ 55 8963
+ 8966 8236
= 8967 235
imp 8965 8968
imp 619 8969
all 8970
all 8971
+ 531 8668
+ 530 8973
+ 8974 101
= 8975 8
+ 55 8974
+ 8977 654
= 8978 235
imp 8976 8979
imp 619 8980
all 8981
all 8982
all 8983
spec 670 8670 683
spec 8984 7876 8985
spec 8972 54 8986
spec 8961 8670 8987
spec 8951 0 8988
mp 565 8989 689
+ 8669 7744
= 8991 8669
+ 8683 7751
= 8993 8683
+ 8735 7932
= 8995 8735
imp 8994 8996
imp 565 8997
+ 8952 7762
= 8999 8
+ 55 8952
+ 9001 7939
= 9002 614
imp 9000 9003
imp 565 9004
all 9005
+ 8962 7774
= 9007 8
+ 55 8962
+ 9009 7947
= 9010 235
imp 9008 9011
imp 619 9012
all 9013
all 9014
+ 8973 101
= 9016 8
+ 55 8973
+ 9018 654
= 9019 235
imp 9017 9020
imp 619 9021
all 9022
all 9023
all 9024
spec 670 8669 683
spec 9025 7744 9026
spec 9015 54 9027
spec 9006 8669 9028
spec 8998 8 9029
mp 565 9030 689
+ 8668 1
= 9032 8668
+ 8776 1353
= 9034 8776
imp 9033 9035
imp 565 9036
= 9032 8
= 9034 614
imp 9038 9039
imp 565 9040
all 9041
= 9034 235
imp 9038 9043
imp 619 9044
all 9045
all 9046
+ 8668 101
= 9048 8
+ 8776 654
= 9050 235
imp 9049 9051
imp 619 9052
all 9053
all 9054
all 9055
spec 670 8668 683
spec 9056 1 9057
spec 9047 54 9058
spec 9042 8668 9059
spec 9037 20 9060
mp 565 9061 689
spec 3 8668 406
mp 9033 9062 9063
mp 8992 9031 9064
mp 8945 8990 9065
= 8659 8671
+ 526 8684
= 8605 9068
+ 9068 0
= 8666 9070
imp 4027 9071
imp 9069 9072
= 8625 8
+ 8625 1
= 9075 11
imp 4027 9076
imp 9074 9077
all 9078
= 8645 8
+ 8645 20
= 9081 11
imp 205 9082
imp 9080 9083
all 9084
all 9085
spec 212 8659 406
spec 9086 1 9087
spec 9079 8671 9088
spec 9073 8209 9089
= 8605 0
+ 54 8612
+ 54 8604
= 9093 0
+ 7743 7594
+ 7742 7593
= 9096 8670
+ 7750 7612
= 9098 8684
+ 7755 7617
= 9100 8688
imp 9099 9101
imp 924 9102
+ 7761 8221
= 9104 8
+ 7766 8224
= 9106 614
imp 9105 9107
imp 924 9108
all 9109
+ 7773 8232
= 9111 8
+ 7778 8235
= 9113 235
imp 9112 9114
imp 937 9115
all 9116
all 9117
spec 7795 7593 7796
spec 9118 54 9119
spec 9110 8670 9120
spec 9103 0 9121
mp 924 9122 980
+ 7597 7592
= 9124 8669
+ 7606 7611
= 9126 8683
+ 7806 7671
= 9128 8735
imp 9127 9129
imp 924 9130
+ 7621 8220
= 9132 8
+ 7814 8269
= 9134 614
imp 9133 9135
imp 924 9136
all 9137
+ 7634 8231
= 9139 8
+ 7823 8277
= 9141 235
imp 9140 9142
imp 937 9143
all 9144
all 9145
spec 7838 7592 7839
spec 9146 54 9147
spec 9138 8669 9148
spec 9131 8 9149
mp 924 9150 980
+ 925 928
= 9152 8776
imp 8773 9153
imp 924 9154
= 9152 614
imp 8780 9156
imp 924 9157
all 9158
= 9152 235
imp 8780 9160
imp 937 9161
all 9162
all 9163
spec 952 532 975
spec 9164 54 9165
spec 9159 8668 9166
spec 9155 20 9167
mp 924 9168 980
mp 8773 9169 8810
mp 9125 9151 9170
mp 9097 9123 9171
= 8612 7594
= 8604 0
= 9093 7855
imp 9174 9175
imp 7853 9176
= 8624 0
+ 54 8624
= 9179 11
imp 9178 9180
imp 3588 9181
all 9182
spec 3600 8612 3601
spec 9183 7743 9184
spec 9177 7594 9185
mp 7851 9186 7874
+ 8676 8066
+ 8675 8065
= 9189 7593
+ 8681 8071
= 9191 7612
+ 8686 8074
= 9193 7617
imp 9192 9194
imp 565 9195
+ 8693 8080
= 9197 8
+ 8696 8083
= 9199 614
imp 9198 9200
imp 565 9201
all 9202
+ 8703 8090
= 9204 8
+ 8706 8093
= 9206 235
imp 9205 9207
imp 619 9208
all 9209
all 9210
+ 542 532
+ 530 9212
+ 9213 101
= 9214 8
+ 55 9213
+ 9216 654
= 9217 235
imp 9215 9218
imp 619 9219
all 9220
all 9221
all 9222
spec 670 8675 683
spec 9223 8065 9224
spec 9211 54 9225
spec 9203 7593 9226
spec 9196 0 9227
mp 565 9228 689
+ 8674 8064
= 9230 7592
+ 8680 8070
= 9232 7611
+ 8733 8117
= 9234 7671
imp 9233 9235
imp 565 9236
+ 8692 8079
= 9238 8
+ 8741 8124
= 9240 614
imp 9239 9241
imp 565 9242
all 9243
+ 8702 8089
= 9245 8
+ 8749 8132
= 9247 235
imp 9246 9248
imp 619 9249
all 9250
all 9251
+ 9212 101
= 9253 8
+ 55 9212
+ 9255 654
= 9256 235
imp 9254 9257
imp 619 9258
all 9259
all 9260
all 9261
spec 670 8674 683
spec 9262 8064 9263
spec 9252 54 9264
spec 9244 7592 9265
spec 9237 8 9266
mp 565 9267 689
+ 8774 3555
= 9269 928
imp 3985 9270
imp 924 9271
= 9269 614
imp 3990 9273
imp 924 9274
all 9275
= 9269 235
imp 3990 9277
imp 937 9278
all 9279
all 9280
+ 8774 945
= 9282 235
imp 4001 9283
imp 937 9284
all 9285
all 9286
all 9287
spec 961 532 974
spec 9288 1 9289
spec 9281 54 9290
spec 9276 532 9291
spec 9272 20 9292
mp 924 9293 980
mp 3985 9294 4015
mp 9231 9268 9295
mp 9190 9229 9296
+ 526 8681
= 7481 9298
+ 9298 0
= 8604 9300
imp 403 9301
imp 9299 9302
= 8594 8
= 8624 11
imp 1715 9305
imp 9304 9306
all 9307
= 8643 8
+ 8643 20
= 9310 11
imp 205 9311
imp 9309 9312
all 9313
all 9314
spec 212 8611 406
spec 9315 20 9316
spec 9308 8676 9317
spec 9303 8066 9318
mp 8814 9319 8937
mp 8157 9320 8200
subst 9174 9188 7594 9297 9321
mp 9173 9187 9322
subst 9094 9095 8671 9172 9323
spec 215 8612 406
subst 9091 9092 8671 9324 9325
mp 9067 9090 9326
mp 8305 9327 8530
subst 8667 8943 8671 9066 9328
subst 8667 8671 8658 8942 9329
mp 8664 8665 9330
intro 9331
mp 8623 8662 9332
= 6488 8594
imp 9334 83
all 9335
imp 9336 83
+ 8594 8
= 8632 9338
imp 9339 83
all 9340
imp 9341 83
imp 8599 9342
imp 9337 9343
+ 8828 0
= 9345 8643
imp 9346 83
all 9347
imp 9348 83
+ 8830 0
+ 8643 8
= 9350 9351
imp 9352 83
all 9353
imp 9354 83
imp 97 9355
imp 9349 9356
all 9357
+ 515 0
= 9359 101
imp 9360 83
all 9361
imp 9362 83
+ 515 20
+ 9364 0
= 9365 124
imp 9366 83
all 9367
imp 9368 83
imp 97 9369
imp 9363 9370
all 9371
all 9372
spec 133 148 406
spec 9373 8611 9374
spec 9358 8611 9375
spec 9344 20 9376
mp 7498 9377 406
mp 8592 9378 406
mp 8619 9333 9379
mp 8610 8613 9380
intro 9381
mp 8593 8603 9382
mp 7507 8587 9383
intro 9384
intro 9385
gen 9386
gen 9387
gen 9388
spec 7503 262 9389
spec 7490 101 9390
spec 7472 116 9391
mp 272 9392 406
mp 279 9393 406
mp 280 7454 9394
intro 9395
+ 275 0
= 9397 268
imp 9398 83
all 9399
imp 9400 83
imp 9401 83
s 304
+ 9403 0
= 9404 8
imp 9405 83
all 9406
imp 9407 83
imp 9408 83
= 10 9403
imp 9410 83
all 9411
imp 9412 83
imp 9409 9413
spec 198 256 406
spec 9414 262 9415
* 275 262
+ 9417 0
= 9418 286
imp 9419 83
all 9420
imp 9421 83
= 149 262
imp 9423 83
all 9424
imp 9425 83
= 6481 262
imp 9427 83
all 9428
imp 9429 83
* 9403 268
+ 9431 0
= 9432 302
imp 9433 83
all 9434
imp 9435 83
+ 289 262
= 9417 9437
= 6488 268
imp 9439 83
all 9440
imp 9441 83
= 6481 268
imp 9443 83
all 9444
imp 9445 83
imp 9446 83
imp 9442 9447
imp 9438 9448
imp 9436 9449
imp 287 9450
s 323
* 9452 301
+ 9453 0
= 9454 320
imp 9455 83
all 9456
imp 9457 83
+ 306 268
= 9431 9459
= 149 301
imp 9461 83
all 9462
imp 9463 83
= 6488 301
imp 9465 83
all 9466
imp 9467 83
imp 9468 83
imp 9464 9469
imp 9460 9470
imp 9458 9471
imp 303 9472
all 9473
s 338
* 9475 319
+ 9476 0
* 354 319
= 9477 9478
imp 9479 83
all 9480
imp 9481 83
+ 325 301
= 9453 9483
= 149 319
imp 9485 83
all 9486
imp 9487 83
= 6481 319
imp 9489 83
all 9490
imp 9491 83
imp 9492 83
imp 9488 9493
imp 9484 9494
imp 9482 9495
imp 321 9496
all 9497
all 9498
+ 268 262
s 9500
s 9501
* 9502 354
+ 9503 0
= 9504 116
imp 9505 83
all 9506
imp 9507 83
+ 340 319
= 9476 9509
= 149 354
imp 9511 83
all 9512
imp 9513 83
= 6481 354
imp 9515 83
all 9516
imp 9517 83
imp 9518 83
imp 9514 9519
imp 9510 9520
imp 9508 9521
imp 336 9522
all 9523
all 9524
all 9525
+ 355 354
= 116 9527
v n13
= 149 9529
imp 9530 83
all 9531
imp 9532 83
= 6481 9529
imp 9534 83
all 9535
imp 9536 83
imp 9537 83
imp 9533 9538
imp 9528 9539
imp 7290 9540
imp 336 9541
all 9542
all 9543
all 9544
all 9545
+ 370 225
= 116 9547
= 149 224
imp 9549 83
all 9550
imp 9551 83
= 6481 224
imp 9553 83
all 9554
imp 9555 83
imp 9556 83
imp 9552 9557
imp 9548 9558
imp 7290 9559
imp 336 9560
all 9561
all 9562
all 9563
all 9564
all 9565
+ 449 116
+ 9567 225
+ 9568 224
+ 9569 224
s 9570
+ 9571 0
= 9572 9570
imp 9573 83
all 9574
imp 9575 83
+ 318 101
+ 9577 116
+ 9578 225
+ 9579 225
spec 161 9580 406
+ 372 224
+ 1013 9582
+ 9583 148
+ 9584 6480
+ 9585 0
= 9586 9570
imp 9587 83
all 9588
imp 9589 83
= 9572 9585
imp 9591 83
all 9592
imp 9593 83
+ 473 225
+ 9595 224
+ 9596 246
+ 9597 246
s 9598
+ 9599 0
+ 432 246
+ 6238 9601
+ 9602 6480
+ 9603 6487
= 9600 9604
imp 9605 83
all 9606
imp 9607 83
+ 9604 0
= 9609 8
imp 9610 83
all 9611
imp 9612 83
= 9600 8
imp 9614 83
all 9615
imp 9616 83
imp 9613 9617
imp 9608 9618
+ 1015 224
+ 9620 246
+ 9621 262
+ 9622 262
s 9623
+ 9624 0
= 9625 20
imp 9626 83
all 9627
imp 9628 83
= 9625 8
imp 9630 83
all 9631
imp 9632 83
imp 97 9633
imp 9629 9634
all 9635
+ 471 9547
+ 9637 9
+ 9638 148
s 9580
spec 114 9640 406
spec 9636 9639 9641
spec 9619 9580 9642
+ 9640 1
= 9644 9639
spec 9592 1 406
+ 9571 1
= 9647 0
* 532 225
+ 9649 532
+ 529 9650
+ 528 9651
+ 527 9652
+ 526 9653
+ 55 9654
= 0 9585
= 9585 0
+ 9649 54
+ 529 9658
+ 528 9659
+ 217 9660
+ 526 9661
+ 55 9662
+ 551 7773
+ 527 9664
+ 550 9665
+ 51 9666
+ 9663 9667
+ 9662 9666
= 9669 9654
* 532 224
+ 9671 54
+ 530 9672
+ 529 9673
+ 551 9674
+ 527 9675
+ 528 1738
+ 217 9677
+ 9676 9678
+ 9671 532
+ 530 9680
+ 529 9681
+ 528 9682
+ 527 9683
= 9679 9684
+ 55 9676
+ 51 9678
+ 9686 9687
+ 55 9684
= 9688 9689
imp 9685 9690
imp 565 9691
* 532 246
+ 9693 54
+ 531 9694
+ 530 9695
+ 552 9696
+ 528 9697
+ 529 1751
+ 551 9699
+ 9698 9700
= 9701 8
+ 55 9698
+ 51 9700
+ 9703 9704
= 9705 614
imp 9702 9706
imp 565 9707
all 9708
* 532 262
+ 9710 54
+ 573 9711
+ 531 9712
+ 553 9713
+ 529 9714
+ 530 1767
+ 552 9716
+ 9715 9717
= 9718 8
+ 55 9715
+ 51 9717
+ 9720 9721
= 9722 235
imp 9719 9723
imp 619 9724
all 9725
all 9726
* 532 268
+ 9728 54
+ 602 9729
+ 573 9730
+ 542 9731
+ 530 9732
+ 9733 101
= 9734 8
+ 55 9733
+ 9736 654
= 9737 235
imp 9735 9738
imp 619 9739
all 9740
all 9741
all 9742
spec 670 9662 683
spec 9743 9666 9744
spec 9727 54 9745
spec 9709 9654 9746
spec 9692 0 9747
mp 565 9748 689
+ 9661 9665
= 9750 9653
+ 9675 9677
= 9752 9683
+ 55 9675
+ 51 9677
+ 9754 9755
+ 55 9683
= 9756 9757
imp 9753 9758
imp 565 9759
+ 9697 9699
= 9761 8
+ 55 9697
+ 51 9699
+ 9763 9764
= 9765 614
imp 9762 9766
imp 565 9767
all 9768
+ 9714 9716
= 9770 8
+ 55 9714
+ 51 9716
+ 9772 9773
= 9774 235
imp 9771 9775
imp 619 9776
all 9777
all 9778
+ 9732 101
= 9780 8
+ 55 9732
+ 9782 654
= 9783 235
imp 9781 9784
imp 619 9785
all 9786
all 9787
all 9788
spec 670 9661 683
spec 9789 9665 9790
spec 9779 54 9791
spec 9769 9653 9792
spec 9760 8 9793
mp 565 9794 689
+ 9660 9664
= 9796 9652
+ 9674 1738
= 9798 9682
+ 51 9674
+ 55 1738
+ 9800 9801
+ 55 9682
= 9802 9803
imp 9799 9804
imp 924 9805
+ 9696 1751
= 9807 8
+ 51 9696
+ 55 1751
+ 9809 9810
= 9811 614
imp 9808 9812
imp 924 9813
all 9814
+ 9713 1767
= 9816 8
+ 51 9713
+ 55 1767
+ 9818 9819
= 9820 235
imp 9817 9821
imp 937 9822
all 9823
all 9824
+ 9731 101
= 9826 8
+ 51 9731
+ 9828 945
= 9829 235
imp 9827 9830
imp 937 9831
all 9832
all 9833
all 9834
spec 961 9660 974
spec 9835 9664 9836
spec 9825 54 9837
spec 9815 9652 9838
spec 9806 20 9839
mp 924 9840 980
+ 9659 7773
= 9842 9651
+ 9673 1031
= 9844 9681
+ 55 9673
+ 9846 7788
+ 55 9681
= 9847 9848
imp 9845 9849
imp 565 9850
+ 9695 1047
= 9852 8
+ 55 9695
+ 9854 1957
= 9855 614
imp 9853 9856
imp 565 9857
all 9858
+ 9712 1066
= 9860 8
+ 55 9712
+ 9862 1963
= 9863 235
imp 9861 9864
imp 619 9865
all 9866
all 9867
+ 9730 101
= 9869 8
+ 55 9730
+ 9871 654
= 9872 235
imp 9870 9873
imp 619 9874
all 9875
all 9876
all 9877
spec 670 9659 683
spec 9878 7773 9879
spec 9868 54 9880
spec 9859 9651 9881
spec 9851 101 9882
mp 565 9883 689
+ 9658 7634
= 9885 9650
+ 9672 543
= 9887 9680
+ 55 9672
+ 9889 7831
+ 55 9680
= 9890 9891
imp 9888 9892
imp 565 9893
+ 9694 567
= 9895 8
+ 55 9694
+ 9897 1312
= 9898 614
imp 9896 9899
imp 565 9900
all 9901
+ 9711 596
= 9903 8
+ 55 9711
+ 9905 1320
= 9906 235
imp 9904 9907
imp 619 9908
all 9909
all 9910
+ 9729 101
= 9912 8
+ 55 9729
+ 9914 654
= 9915 235
imp 9913 9916
imp 619 9917
all 9918
all 9919
all 9920
spec 670 9658 683
spec 9921 7634 9922
spec 9911 54 9923
spec 9902 9650 9924
spec 9894 116 9925
mp 565 9926 689
* 532 0
+ 9928 54
+ 9929 925
+ 9928 532
= 9930 9931
imp 922 9932
imp 3985 9933
+ 9928 8
= 9930 9935
imp 932 9936
imp 3985 9937
all 9938
= 3984 20
= 9930 235
imp 932 9941
imp 9940 9942
all 9943
all 9944
+ 9929 654
= 9946 235
imp 944 9947
imp 9940 9948
all 9949
all 9950
all 9951
+ 9928 116
+ 9953 654
= 9954 235
imp 229 9955
imp 9940 9956
all 9957
all 9958
all 9959
all 9960
+ 532 225
= 9962 20
+ 9953 233
= 9964 235
imp 229 9965
imp 9963 9966
all 9967
all 9968
all 9969
all 9970
all 9971
spec 244 532 406
spec 9972 1 9973
spec 9961 54 9974
spec 9952 54 9975
spec 9945 532 9976
spec 9939 532 9977
spec 9934 225 9978
mp 3985 9979 4015
mp 922 9980 990
mp 9886 9927 9981
mp 9843 9884 9982
mp 9797 9841 9983
mp 9751 9795 9984
mp 9670 9749 9985
= 148 9667
= 9638 9663
+ 526 9676
= 9584 9989
+ 9989 0
= 9585 9991
imp 6767 9992
imp 9990 9993
= 9603 8
= 9604 11
imp 6771 9996
imp 9995 9997
all 9998
+ 224 246
+ 465 262
+ 10000 10001
+ 10002 6487
= 10003 8
+ 10003 20
= 10005 11
imp 205 10006
imp 10004 10007
all 10008
all 10009
spec 212 9638 406
spec 10010 148 10011
spec 9999 9663 10012
spec 9994 9667 10013
= 9584 0
+ 9649 1
+ 529 10016
+ 528 10017
+ 217 10018
+ 550 10019
+ 55 10020
+ 217 9664
+ 526 10022
+ 51 10023
+ 10021 10024
+ 10020 10023
= 10026 9662
+ 9671 1
+ 530 10028
+ 529 10029
+ 551 10030
+ 217 10031
+ 10032 1740
= 10033 9676
+ 55 10032
+ 51 1740
+ 10035 10036
= 10037 9686
imp 10034 10038
imp 565 10039
+ 9693 1
+ 531 10041
+ 530 10042
+ 552 10043
+ 551 10044
+ 10045 1753
= 10046 8
+ 55 10045
+ 10048 6602
= 10049 614
imp 10047 10050
imp 565 10051
all 10052
+ 9710 1
+ 573 10054
+ 531 10055
+ 553 10056
+ 552 10057
+ 10058 1769
= 10059 8
+ 55 10058
+ 10061 6609
= 10062 235
imp 10060 10063
imp 619 10064
all 10065
all 10066
+ 9728 1
+ 602 10068
+ 573 10069
+ 542 10070
+ 553 10071
+ 10072 101
= 10073 8
+ 55 10072
+ 10075 654
= 10076 235
imp 10074 10077
imp 619 10078
all 10079
all 10080
all 10081
spec 670 10020 683
spec 10082 10023 10083
spec 10067 54 10084
spec 10053 9662 10085
spec 10040 0 10086
mp 565 10087 689
+ 10019 10022
= 10089 9661
+ 10031 1739
= 10091 9675
+ 51 10031
+ 55 1739
+ 10093 10094
= 10095 9754
imp 10092 10096
imp 924 10097
+ 10044 1752
= 10099 8
+ 51 10044
+ 10101 1871
= 10102 614
imp 10100 10103
imp 924 10104
all 10105
+ 10057 1768
= 10107 8
+ 51 10057
+ 10109 1879
= 10110 235
imp 10108 10111
imp 937 10112
all 10113
all 10114
+ 10071 101
= 10116 8
+ 51 10071
+ 10118 945
= 10119 235
imp 10117 10120
imp 937 10121
all 10122
all 10123
all 10124
spec 961 10019 974
spec 10125 10022 10126
spec 10115 54 10127
spec 10106 9661 10128
spec 10098 8 10129
mp 924 10130 980
+ 10018 9664
= 10132 9660
+ 10030 1738
= 10134 9674
+ 51 10030
+ 51 1738
+ 10136 10137
= 10138 9800
imp 10135 10139
imp 1352 10140
+ 10043 1751
= 10142 8
+ 51 10043
+ 10144 1916
= 10145 1359
imp 10143 10146
imp 1352 10147
all 10148
+ 10056 1767
= 10150 8
+ 51 10056
+ 10152 1924
= 10153 235
imp 10151 10154
imp 1364 10155
all 10156
all 10157
+ 10070 101
= 10159 8
+ 51 10070
+ 10161 654
= 10162 235
imp 10160 10163
imp 1364 10164
all 10165
all 10166
all 10167
spec 1384 10018 1385
spec 10168 9664 10169
spec 10158 1 10170
spec 10149 9660 10171
spec 10141 20 10172
mp 1352 10173 1391
+ 10017 7773
= 10175 9659
+ 10029 1031
= 10177 9673
+ 55 10029
+ 10179 7788
= 10180 9846
imp 10178 10181
imp 565 10182
+ 10042 1047
= 10184 8
+ 55 10042
+ 10186 1957
= 10187 614
imp 10185 10188
imp 565 10189
all 10190
+ 10055 1066
= 10192 8
+ 55 10055
+ 10194 1963
= 10195 235
imp 10193 10196
imp 619 10197
all 10198
all 10199
+ 10069 101
= 10201 8
+ 55 10069
+ 10203 654
= 10204 235
imp 10202 10205
imp 619 10206
all 10207
all 10208
all 10209
spec 670 10017 683
spec 10210 7773 10211
spec 10200 54 10212
spec 10191 9659 10213
spec 10183 101 10214
mp 565 10215 689
+ 10016 7634
= 10217 9658
+ 10028 543
= 10219 9672
+ 55 10028
+ 10221 7831
= 10222 9889
imp 10220 10223
imp 565 10224
+ 10041 567
= 10226 8
+ 55 10041
+ 10228 1312
= 10229 614
imp 10227 10230
imp 565 10231
all 10232
+ 10054 596
= 10234 8
+ 55 10054
+ 10236 1320
= 10237 235
imp 10235 10238
imp 619 10239
all 10240
all 10241
+ 10068 101
= 10243 8
+ 55 10068
+ 10245 654
= 10246 235
imp 10244 10247
imp 619 10248
all 10249
all 10250
all 10251
spec 670 10016 683
spec 10252 7634 10253
spec 10242 54 10254
spec 10233 9658 10255
spec 10225 116 10256
mp 565 10257 689
+ 9928 1
+ 10259 925
= 10260 9929
imp 924 10261
imp 3985 10262
= 10260 9935
imp 2296 10264
imp 3985 10265
all 10266
= 10260 235
imp 2296 10268
imp 9940 10269
all 10270
all 10271
+ 10259 654
= 10273 235
imp 2307 10274
imp 9940 10275
all 10276
all 10277
all 10278
spec 9961 1 9974
spec 10279 54 10280
spec 10272 532 10281
spec 10267 54 10282
spec 10263 225 10283
mp 3985 10284 4015
mp 924 10285 980
mp 10218 10258 10286
mp 10176 10216 10287
mp 10133 10174 10288
mp 10090 10131 10289
mp 10027 10088 10290
= 9 10024
= 9637 10021
+ 526 10032
= 9583 10294
= 148 0
+ 10294 0
= 9584 10297
imp 10296 10298
imp 10295 10299
= 9602 8
= 9603 11
imp 6767 10302
imp 10301 10303
all 10304
= 10002 8
+ 10002 20
= 10307 11
imp 205 10308
imp 10306 10309
all 10310
all 10311
spec 212 9637 406
spec 10312 9 10313
spec 10305 10021 10314
spec 10300 10024 10315
= 9583 0
+ 528 7775
+ 217 10318
+ 550 10319
+ 51 10320
+ 552 10016
+ 551 10322
+ 217 10323
+ 550 10324
+ 55 10325
+ 10321 10326
+ 10320 10325
= 10328 10020
+ 551 4622
+ 217 10330
+ 553 10028
+ 552 10332
+ 551 10333
+ 217 10334
+ 10331 10335
= 10336 10032
+ 51 10331
+ 55 10335
+ 10338 10339
= 10340 10035
imp 10337 10341
imp 924 10342
+ 552 4632
+ 551 10344
+ 542 10041
+ 553 10346
+ 552 10347
+ 551 10348
+ 10345 10349
= 10350 8
+ 51 10345
+ 55 10349
+ 10352 10353
= 10354 614
imp 10351 10355
imp 924 10356
all 10357
+ 553 4645
+ 552 10359
+ 566 10054
+ 542 10361
+ 553 10362
+ 552 10363
+ 10360 10364
= 10365 8
+ 51 10360
+ 55 10364
+ 10367 10368
= 10369 235
imp 10366 10370
imp 937 10371
all 10372
all 10373
+ 542 4659
+ 553 10375
+ 10376 101
= 10377 8
+ 51 10376
+ 10379 945
= 10380 235
imp 10378 10381
imp 937 10382
all 10383
all 10384
all 10385
spec 961 10320 974
spec 10386 10325 10387
spec 10374 54 10388
spec 10358 10020 10389
spec 10343 0 10390
mp 924 10391 980
+ 10319 10324
= 10393 10019
+ 10330 10334
= 10395 10031
+ 51 10330
+ 51 10334
+ 10397 10398
= 10399 10093
imp 10396 10400
imp 1352 10401
+ 10344 10348
= 10403 8
+ 51 10344
+ 51 10348
+ 10405 10406
= 10407 1359
imp 10404 10408
imp 1352 10409
all 10410
+ 10359 10363
= 10412 8
+ 51 10359
+ 51 10363
+ 10414 10415
= 10416 235
imp 10413 10417
imp 1364 10418
all 10419
all 10420
+ 10375 101
= 10422 8
+ 51 10375
+ 10424 654
= 10425 235
imp 10423 10426
imp 1364 10427
all 10428
all 10429
all 10430
spec 1384 10319 1385
spec 10431 10324 10432
spec 10421 1 10433
spec 10411 10019 10434
spec 10402 8 10435
mp 1352 10436 1391
+ 10318 10323
= 10438 10018
+ 4622 10333
= 10440 10030
+ 51 4622
+ 51 10333
+ 10442 10443
= 10444 10136
imp 10441 10445
imp 1352 10446
+ 4632 10347
= 10448 8
+ 51 4632
+ 51 10347
+ 10450 10451
= 10452 1359
imp 10449 10453
imp 1352 10454
all 10455
+ 4645 10362
= 10457 8
+ 51 4645
+ 51 10362
+ 10459 10460
= 10461 235
imp 10458 10462
imp 1364 10463
all 10464
all 10465
+ 4659 101
= 10467 8
+ 51 4659
+ 10469 654
= 10470 235
imp 10468 10471
imp 1364 10472
all 10473
all 10474
all 10475
spec 1384 10318 1385
spec 10476 10323 10477
spec 10466 1 10478
spec 10456 10018 10479
spec 10447 20 10480
mp 1352 10481 1391
+ 7775 10322
= 10483 10017
+ 1038 10332
= 10485 10029
+ 55 1038
+ 51 10332
+ 10487 10488
= 10489 10179
imp 10486 10490
imp 565 10491
+ 1053 10346
= 10493 8
+ 51 10346
+ 4828 10495
= 10496 614
imp 10494 10497
imp 565 10498
all 10499
+ 1072 10361
= 10501 8
+ 51 10361
+ 4835 10503
= 10504 235
imp 10502 10505
imp 619 10506
all 10507
all 10508
+ 1092 101
= 10510 8
+ 4843 654
= 10512 235
imp 10511 10513
imp 619 10514
all 10515
all 10516
all 10517
spec 670 7775 683
spec 10518 10322 10519
spec 10509 54 10520
spec 10500 10017 10521
spec 10492 101 10522
mp 565 10523 689
+ 7774 10016
= 10525 10016
+ 1037 10028
= 10527 10028
+ 55 1037
+ 51 10028
+ 10529 10530
= 10531 10221
imp 10528 10532
imp 565 10533
+ 1052 10041
= 10535 8
+ 51 10041
+ 1313 10537
= 10538 614
imp 10536 10539
imp 565 10540
all 10541
+ 1071 10054
= 10543 8
+ 51 10054
+ 1321 10545
= 10546 235
imp 10544 10547
imp 619 10548
all 10549
all 10550
+ 1091 101
= 10552 8
+ 1330 654
= 10554 235
imp 10553 10555
imp 619 10556
all 10557
all 10558
all 10559
spec 670 7774 683
spec 10560 10016 10561
spec 10551 54 10562
spec 10542 10016 10563
spec 10534 116 10564
mp 565 10565 689
+ 1 532
= 10567 532
+ 1353 10259
= 10569 10259
imp 1352 10570
imp 10568 10571
= 10569 9935
imp 2841 10573
imp 10568 10574
all 10575
= 10567 20
= 10569 235
imp 2841 10578
imp 10577 10579
all 10580
all 10581
+ 9928 101
+ 1353 10583
= 10584 235
imp 2307 10585
imp 10577 10586
all 10587
all 10588
all 10589
+ 953 10583
= 10591 235
imp 229 10592
imp 10577 10593
all 10594
all 10595
all 10596
all 10597
spec 972 532 973
spec 10598 1 10599
spec 10590 1 10600
spec 10582 532 10601
spec 10576 1 10602
spec 10572 225 10603
spec 6 532 406
mp 10568 10604 10605
mp 1352 10606 1391
mp 10526 10566 10607
mp 10484 10524 10608
mp 10439 10482 10609
mp 10394 10437 10610
mp 10329 10392 10611
= 9547 10326
= 471 10321
+ 550 10331
= 1013 10615
= 9582 0
+ 10615 0
= 9583 10618
imp 10617 10619
imp 10616 10620
= 6238 8
= 9601 0
= 9602 11
imp 10623 10624
imp 10622 10625
all 10626
= 10000 8
+ 10000 20
= 10629 11
imp 205 10630
imp 10628 10631
all 10632
all 10633
spec 212 471 406
spec 10634 9547 10635
spec 10627 10321 10636
spec 10621 10326 10637
= 1013 0
+ 528 7901
+ 217 10640
+ 550 10641
+ 51 10642
+ 551 7775
+ 217 10644
+ 550 10645
+ 51 10646
+ 10643 10647
+ 10642 10646
= 10649 10320
+ 1745 1041
= 10651 10331
+ 51 1745
+ 51 1041
+ 10653 10654
= 10655 10338
imp 10652 10656
imp 1352 10657
+ 1757 1056
= 10659 8
+ 1827 1133
= 10661 1359
imp 10660 10662
imp 1352 10663
all 10664
+ 1773 1075
= 10666 8
+ 1835 1141
= 10668 235
imp 10667 10669
imp 1364 10670
all 10671
all 10672
+ 1790 101
= 10674 8
+ 1844 654
= 10676 235
imp 10675 10677
imp 1364 10678
all 10679
all 10680
all 10681
spec 1384 10642 1385
spec 10682 10646 10683
spec 10673 1 10684
spec 10665 10320 10685
spec 10658 0 10686
mp 1352 10687 1391
+ 10641 10645
= 10689 10319
+ 1744 1040
= 10691 10330
+ 51 1744
+ 51 1040
+ 10693 10694
= 10695 10397
imp 10692 10696
imp 1352 10697
+ 1756 1055
= 10699 8
+ 1872 1178
= 10701 1359
imp 10700 10702
imp 1352 10703
all 10704
+ 1772 1074
= 10706 8
+ 1880 1186
= 10708 235
imp 10707 10709
imp 1364 10710
all 10711
all 10712
+ 1789 101
= 10714 8
+ 1889 654
= 10716 235
imp 10715 10717
imp 1364 10718
all 10719
all 10720
all 10721
spec 1384 10641 1385
spec 10722 10645 10723
spec 10713 1 10724
spec 10705 10319 10725
spec 10698 8 10726
mp 1352 10727 1391
+ 10640 10644
= 10729 10318
+ 1743 1039
= 10731 4622
+ 51 1743
+ 51 1039
+ 10733 10734
= 10735 10442
imp 10732 10736
imp 1352 10737
+ 1755 1054
= 10739 8
+ 1917 1223
= 10741 1359
imp 10740 10742
imp 1352 10743
all 10744
+ 1771 1073
= 10746 8
+ 1925 1231
= 10748 235
imp 10747 10749
imp 1364 10750
all 10751
all 10752
+ 1788 101
= 10754 8
+ 1934 654
= 10756 235
imp 10755 10757
imp 1364 10758
all 10759
all 10760
all 10761
spec 1384 10640 1385
spec 10762 10644 10763
spec 10753 1 10764
spec 10745 10318 10765
spec 10738 20 10766
mp 1352 10767 1391
= 7902 7775
+ 51 1038
+ 7914 10770
= 10771 10487
imp 5399 10772
imp 565 10773
= 5400 8
+ 1958 1268
= 10776 614
imp 10775 10777
imp 565 10778
all 10779
+ 1964 1276
= 10781 235
imp 5407 10782
imp 619 10783
all 10784
all 10785
+ 1476 101
= 10787 8
+ 1971 654
= 10789 235
imp 10788 10790
imp 619 10791
all 10792
all 10793
all 10794
spec 670 7901 683
spec 10795 7775 10796
spec 10786 54 10797
spec 10780 7775 10798
spec 10774 101 10799
mp 565 10800 689
= 7945 7774
+ 7956 10529
= 10803 10529
imp 2810 10804
imp 924 10805
= 2811 8
= 5426 614
imp 10807 10808
imp 924 10809
all 10810
= 5430 235
imp 2818 10812
imp 937 10813
all 10814
all 10815
+ 1685 945
= 10817 235
imp 10553 10818
imp 937 10819
all 10820
all 10821
all 10822
spec 961 7774 974
spec 10823 7774 10824
spec 10816 54 10825
spec 10811 7774 10826
spec 10806 116 10827
mp 924 10828 980
spec 2840 225 2853
mp 1352 10830 1391
mp 1352 10831 1391
mp 10802 10829 10832
mp 10769 10801 10833
mp 10730 10768 10834
mp 10690 10728 10835
mp 10650 10688 10836
= 116 10647
= 101 10643
= 116 1746
+ 1746 0
= 1013 10841
imp 1721 10842
imp 10840 10843
= 6238 11
imp 1404 10845
imp 5467 10846
all 10847
spec 5479 116 5480
spec 10848 10643 10849
spec 10844 10647 10850
= 0 1746
= 1746 0
+ 1 10642
= 3065 5
= 1745 0
+ 1 10641
= 3069 5
= 1744 0
+ 1 10640
= 3073 5
= 1743 0
+ 101 7901
= 3080 117
= 1431 0
+ 1 7774
= 2372 5
= 1037 0
= 1037 2
refl 7774
law 10870
subst 10869 553 1 2387 10871
subst 10868 1351 1 2355 10872
refl 10866
law 10874
subst 10867 7774 1 10873 10875
+ 0 1037
= 1431 10877
refl 7901
law 10879
subst 10878 552 1 2398 10880
subst 10865 10866 1351 10876 10881
subst 10865 1351 1 2355 10882
refl 10863
law 10884
subst 10864 7901 1 10883 10885
+ 0 1431
= 1743 10887
refl 10640
law 10889
subst 10888 528 101 3164 10890
subst 10862 10863 3154 10886 10891
subst 10862 3154 101 3156 10892
refl 10860
law 10894
subst 10861 10640 101 10893 10895
+ 0 1743
= 1744 10897
refl 10641
law 10899
subst 10898 217 1 2420 10900
subst 10859 10860 2306 10896 10901
subst 10859 2306 101 3141 10902
refl 10857
law 10904
subst 10858 10641 101 10903 10905
+ 0 1744
= 1745 10907
refl 10642
law 10909
subst 10908 550 1 2431 10910
subst 10856 10857 2306 10906 10911
subst 10856 2306 101 3141 10912
refl 10854
law 10914
subst 10855 10642 101 10913 10915
+ 0 1745
= 1746 10917
refl 10643
law 10919
subst 10918 51 1 2914 10920
subst 10853 10854 2306 10916 10921
subst 10853 2306 101 3141 10922
subst 10852 10643 101 10923 10920
mp 10839 10851 10924
= 0 1042
= 1042 0
+ 1 10646
= 3212 5
= 1041 0
+ 1 10645
= 3216 5
= 1040 0
+ 1 10644
= 3220 5
= 1039 0
+ 1 7775
= 3224 5
= 1038 0
+ 116 7774
= 3231 3082
refl 10940
law 10942
subst 10941 7774 1 10873 10943
= 1038 10877
refl 7775
law 10946
subst 10945 529 116 3088 10947
subst 10939 10940 3077 10944 10948
subst 10939 3077 116 3079 10949
refl 10937
law 10951
subst 10938 7775 116 10950 10952
+ 0 1038
= 1039 10954
refl 10644
law 10956
subst 10955 551 1 2409 10957
subst 10936 10937 3059 10953 10958
subst 10936 3059 116 3060 10959
refl 10934
law 10961
subst 10935 10644 116 10960 10962
+ 0 1039
= 1040 10964
refl 10645
law 10966
subst 10965 217 1 2420 10967
subst 10933 10934 3059 10963 10968
subst 10933 3059 116 3060 10969
refl 10931
law 10971
subst 10932 10645 116 10970 10972
+ 0 1040
= 1041 10974
refl 10646
law 10976
subst 10975 550 1 2431 10977
subst 10930 10931 3059 10973 10978
subst 10930 3059 116 3060 10979
refl 10928
law 10981
subst 10929 10646 116 10980 10982
+ 0 1041
= 1042 10984
refl 10647
law 10986
subst 10985 51 1 2914 10987
subst 10927 10928 3059 10983 10988
subst 10927 3059 116 3060 10989
subst 10926 10647 116 10990 10987
mp 10838 10925 10991
subst 10639 10648 10321 10837 10992
mp 10614 10638 10993
+ 551 8090
+ 217 10995
+ 550 10996
+ 55 10997
+ 51 10997
+ 10998 10999
+ 10997 10997
= 11001 10325
+ 3306 3306
= 11003 10335
+ 55 3306
+ 51 3306
+ 11005 11006
= 11007 10339
imp 11004 11008
imp 565 11009
+ 3316 3316
= 11011 8
+ 5687 3376
= 11013 614
imp 11012 11014
imp 565 11015
all 11016
+ 3329 3329
= 11018 8
+ 5694 3383
= 11020 235
imp 11019 11021
imp 619 11022
all 11023
all 11024
+ 3343 101
= 11026 8
+ 5702 654
= 11028 235
imp 11027 11029
imp 619 11030
all 11031
all 11032
all 11033
spec 670 10997 683
spec 11034 10997 11035
spec 11025 54 11036
spec 11017 10325 11037
spec 11010 0 11038
mp 565 11039 689
+ 10996 10996
= 11041 10324
+ 3305 3305
= 11043 10334
+ 51 3305
+ 11045 11045
= 11046 10398
imp 11044 11047
imp 1352 11048
+ 3315 3315
= 11050 8
+ 3418 3418
= 11052 1359
imp 11051 11053
imp 1352 11054
all 11055
+ 3328 3328
= 11057 8
+ 3425 3425
= 11059 235
imp 11058 11060
imp 1364 11061
all 11062
all 11063
+ 3342 101
= 11065 8
+ 3433 654
= 11067 235
imp 11066 11068
imp 1364 11069
all 11070
all 11071
all 11072
spec 1384 10996 1385
spec 11073 10996 11074
spec 11064 1 11075
spec 11056 10324 11076
spec 11049 8 11077
mp 1352 11078 1391
+ 10995 10995
= 11080 10323
+ 3304 3304
= 11082 10333
+ 51 3304
+ 11084 11084
= 11085 10443
imp 11083 11086
imp 1352 11087
+ 3314 3314
= 11089 8
+ 3458 3458
= 11091 1359
imp 11090 11092
imp 1352 11093
all 11094
+ 3327 3327
= 11096 8
+ 3465 3465
= 11098 235
imp 11097 11099
imp 1364 11100
all 11101
all 11102
+ 3341 101
= 11104 8
+ 3473 654
= 11106 235
imp 11105 11107
imp 1364 11108
all 11109
all 11110
all 11111
spec 1384 10995 1385
spec 11112 10995 11113
spec 11103 1 11114
spec 11095 10323 11115
spec 11088 20 11116
mp 1352 11117 1391
+ 8090 8090
= 11119 10322
+ 3303 3303
= 11121 10332
+ 8437 8437
= 11123 10488
imp 11122 11124
imp 1352 11125
+ 3313 3313
= 11127 8
+ 3489 3489
= 11129 1359
imp 11128 11130
imp 1352 11131
all 11132
+ 3326 3326
= 11134 8
+ 3496 3496
= 11136 235
imp 11135 11137
imp 1364 11138
all 11139
all 11140
+ 3340 101
= 11142 8
+ 3504 654
= 11144 235
imp 11143 11145
imp 1364 11146
all 11147
all 11148
all 11149
spec 1384 8090 1385
spec 11150 8090 11151
spec 11141 1 11152
spec 11133 10322 11153
spec 11126 101 11154
mp 1352 11155 1391
+ 8089 8089
= 11157 10016
+ 3302 3302
= 11159 10028
+ 8476 8476
= 11161 10530
imp 11160 11162
imp 1352 11163
+ 3312 3312
= 11165 8
+ 3528 3528
= 11167 1359
imp 11166 11168
imp 1352 11169
all 11170
+ 3325 3325
= 11172 8
+ 3535 3535
= 11174 235
imp 11173 11175
imp 1364 11176
all 11177
all 11178
+ 3339 101
= 11180 8
+ 3543 654
= 11182 235
imp 11181 11183
imp 1364 11184
all 11185
all 11186
all 11187
spec 1384 8089 1385
spec 11188 8089 11189
spec 11179 1 11190
spec 11171 10016 11191
spec 11164 116 11192
mp 1352 11193 1391
+ 3555 3555
= 11195 10259
imp 1352 11196
imp 922 11197
= 11195 9935
imp 2841 11199
imp 922 11200
all 11201
= 921 20
= 11195 235
imp 2841 11204
imp 11203 11205
all 11206
all 11207
+ 3555 945
= 11209 235
imp 2307 11210
imp 11203 11211
all 11212
all 11213
all 11214
+ 662 945
= 11216 235
imp 229 11217
imp 11203 11218
all 11219
all 11220
all 11221
all 11222
spec 681 54 682
spec 11223 1 11224
spec 11215 1 11225
spec 11208 532 11226
spec 11202 1 11227
spec 11198 225 11228
mp 922 11229 990
mp 1352 11230 1391
mp 11158 11194 11231
mp 11120 11156 11232
mp 11081 11118 11233
mp 11042 11079 11234
mp 11002 11040 11235
= 225 10999
= 370 10998
= 372 5629
+ 5629 0
= 9582 11240
imp 1404 11241
imp 11239 11242
= 432 8
= 9601 11
imp 1410 11245
imp 11244 11246
all 11247
+ 465 20
= 11249 11
imp 205 11250
imp 5921 11251
all 11252
all 11253
spec 212 370 406
spec 11254 225 11255
spec 11248 10998 11256
spec 11243 10999 11257
+ 551 7901
+ 217 11259
+ 550 11260
+ 55 11261
+ 11262 10999
+ 11261 10997
= 11264 10997
+ 55 2023
+ 11266 11006
= 11267 11005
imp 5967 11268
imp 565 11269
= 5968 8
= 5970 614
imp 11271 11272
imp 565 11273
all 11274
= 5976 235
imp 5975 11276
imp 619 11277
all 11278
all 11279
+ 2054 101
= 11281 8
+ 2703 654
= 11283 235
imp 11282 11284
imp 619 11285
all 11286
all 11287
all 11288
spec 670 11261 683
spec 11289 10997 11290
spec 11280 54 11291
spec 11275 10997 11292
spec 11270 0 11293
mp 565 11294 689
+ 11260 10996
= 11296 10996
+ 51 2022
+ 11298 11045
= 11299 11045
imp 5995 11300
imp 1352 11301
= 5996 8
= 5998 1359
imp 11303 11304
imp 1352 11305
all 11306
= 6004 235
imp 6003 11308
imp 1364 11309
all 11310
all 11311
+ 2053 101
= 11313 8
+ 2149 654
= 11315 235
imp 11314 11316
imp 1364 11317
all 11318
all 11319
all 11320
spec 1384 11260 1385
spec 11321 10996 11322
spec 11312 1 11323
spec 11307 10996 11324
spec 11302 8 11325
mp 1352 11326 1391
+ 11259 10995
= 11328 10995
+ 51 1432
+ 11330 11084
= 11331 11084
imp 6023 11332
imp 1352 11333
= 6024 8
= 6026 1359
imp 11335 11336
imp 1352 11337
all 11338
= 6032 235
imp 6031 11340
imp 1364 11341
all 11342
all 11343
+ 1477 101
= 11345 8
+ 2191 654
= 11347 235
imp 11346 11348
imp 1364 11349
all 11350
all 11351
all 11352
spec 1384 11259 1385
spec 11353 10995 11354
spec 11344 1 11355
spec 11339 10995 11356
spec 11334 20 11357
mp 1352 11358 1391
+ 7901 8090
= 11360 8090
+ 51 1431
+ 11362 8437
= 11363 8437
imp 6051 11364
imp 1352 11365
= 6052 8
= 6054 1359
imp 11367 11368
imp 1352 11369
all 11370
= 6060 235
imp 6059 11372
imp 1364 11373
all 11374
all 11375
+ 1662 654
= 11377 235
imp 10788 11378
imp 1364 11379
all 11380
all 11381
all 11382
spec 1384 7901 1385
spec 11383 8090 11384
spec 11376 1 11385
spec 11371 8090 11386
spec 11366 101 11387
mp 1352 11388 1391
+ 7774 8089
= 11390 8089
+ 7956 8476
= 11392 8476
imp 6079 11393
imp 1352 11394
= 6080 8
= 6082 1359
imp 11396 11397
imp 1352 11398
all 11399
= 6088 235
imp 6087 11401
imp 1364 11402
all 11403
all 11404
+ 1685 654
= 11406 235
imp 10553 11407
imp 1364 11408
all 11409
all 11410
all 11411
spec 1384 7774 1385
spec 11412 8089 11413
spec 11405 1 11414
spec 11400 8089 11415
spec 11395 116 11416
mp 1352 11417 1391
spec 6109 225 6121
mp 924 11419 980
mp 1352 11420 1391
mp 11391 11418 11421
mp 11361 11389 11422
mp 11329 11359 11423
mp 11297 11327 11424
mp 11265 11295 11425
= 0 11262
= 8 2625
+ 2625 0
= 372 11429
imp 1404 11430
imp 11428 11431
spec 5616 11262 5617
spec 11432 10999 11433
= 0 2625
= 2625 0
+ 0 11261
= 2896 11
= 2023 0
+ 1 11260
= 2360 5
= 2022 0
+ 1 11259
= 2364 5
= 1432 0
+ 1 7901
= 2368 5
refl 11446
law 11448
subst 11447 7901 1 10883 11449
= 1432 10887
refl 11259
law 11452
subst 11451 551 1 2409 11453
subst 11445 11446 1351 11450 11454
subst 11445 1351 1 2355 11455
refl 11443
law 11457
subst 11444 11259 1 11456 11458
+ 0 1432
= 2022 11460
refl 11260
law 11462
subst 11461 217 1 2420 11463
subst 11442 11443 1351 11459 11464
subst 11442 1351 1 2355 11465
refl 11440
law 11467
subst 11441 11260 1 11466 11468
+ 0 2022
= 2023 11470
refl 11261
law 11472
subst 11471 550 1 2431 11473
subst 11439 11440 1351 11469 11474
subst 11439 1351 1 2355 11475
refl 11437
law 11477
subst 11438 11261 1 11476 11478
+ 0 2023
= 2625 11480
refl 11262
law 11482
subst 11481 55 0 2442 11483
subst 11436 11437 2 11479 11484
subst 11436 2 0 2349 11485
subst 11435 11262 0 11486 11483
mp 11427 11434 11487
= 0 3307
= 3307 0
+ 1 10997
= 3615 5
= 3306 0
+ 1 10996
= 3619 5
= 3305 0
+ 1 10995
= 3623 5
= 3304 0
+ 1 8090
= 3627 5
= 3303 0
+ 1 8089
= 3631 5
= 3302 0
= 3302 2
refl 8089
law 11507
subst 11506 530 225 3239 11508
subst 11505 3228 225 3230 11509
refl 11503
law 11511
subst 11504 8089 225 11510 11512
+ 0 3302
= 3303 11514
refl 8090
law 11516
subst 11515 552 1 2398 11517
subst 11502 11503 962 11513 11518
subst 11502 962 225 3207 11519
refl 11500
law 11521
subst 11501 8090 225 11520 11522
+ 0 3303
= 3304 11524
refl 10995
law 11526
subst 11525 551 1 2409 11527
subst 11499 11500 962 11523 11528
subst 11499 962 225 3207 11529
refl 11497
law 11531
subst 11498 10995 225 11530 11532
+ 0 3304
= 3305 11534
refl 10996
law 11536
subst 11535 217 1 2420 11537
subst 11496 11497 962 11533 11538
subst 11496 962 225 3207 11539
refl 11494
law 11541
subst 11495 10996 225 11540 11542
+ 0 3305
= 3306 11544
refl 10997
law 11546
subst 11545 550 1 2431 11547
subst 11493 11494 962 11543 11548
subst 11493 962 225 3207 11549
refl 11491
law 11551
subst 11492 10997 225 11550 11552
+ 0 3306
= 3307 11554
refl 10999
law 11556
subst 11555 51 1 2914 11557
subst 11490 11491 962 11553 11558
subst 11490 962 225 3207 11559
subst 11489 10999 225 11560 11557
mp 11237 11488 11561
subst 5462 11263 10998 11426 11562
mp 11238 11258 11563
mp 11237 11564 11561
subst 10617 11000 10326 11236 11565
mp 10613 10994 11566
subst 10317 10327 10021 10612 11567
mp 10293 10316 11568
+ 54 8
= 3595 0
+ 550 10022
+ 51 11572
+ 526 11260
+ 51 11574
+ 11573 11575
+ 11572 11574
= 11577 10023
+ 51 2453
+ 51 2450
+ 11579 11580
= 11581 10036
imp 6811 11582
imp 1352 11583
= 6812 8
= 6814 1359
imp 11585 11586
imp 1352 11587
all 11588
= 6820 235
imp 6819 11590
imp 1364 11591
all 11592
all 11593
+ 2486 101
= 11595 8
+ 2538 654
= 11597 235
imp 11596 11598
imp 1364 11599
all 11600
all 11601
all 11602
spec 1384 11572 1385
spec 11603 11574 11604
spec 11594 1 11605
spec 11589 10023 11606
spec 11584 0 11607
mp 1352 11608 1391
+ 10022 11260
= 11610 10022
+ 51 1739
+ 55 2022
+ 11612 11613
= 11614 10094
imp 6839 11615
imp 924 11616
= 6840 8
= 6842 614
imp 11618 11619
imp 924 11620
all 11621
= 6848 235
imp 6847 11623
imp 937 11624
all 11625
all 11626
+ 1785 101
= 11628 8
+ 2575 945
= 11630 235
imp 11629 11631
imp 937 11632
all 11633
all 11634
all 11635
spec 961 10022 974
spec 11636 11260 11637
spec 11627 54 11638
spec 11622 10022 11639
spec 11617 8 11640
mp 924 11641 980
+ 9664 11259
= 11643 9664
+ 10137 11330
= 11645 10137
imp 6867 11646
imp 1352 11647
= 6868 8
= 6870 1359
imp 11649 11650
imp 1352 11651
all 11652
= 6876 235
imp 6875 11654
imp 1364 11655
all 11656
all 11657
+ 1784 101
= 11659 8
+ 1933 654
= 11661 235
imp 11660 11662
imp 1364 11663
all 11664
all 11665
all 11666
spec 1384 9664 1385
spec 11667 11259 11668
spec 11658 1 11669
spec 11653 9664 11670
spec 11648 20 11671
mp 1352 11672 1391
+ 7773 7901
= 11674 7773
+ 7788 11362
= 11676 7788
imp 1644 11677
imp 1352 11678
= 1645 8
= 6894 1359
imp 11680 11681
imp 1352 11682
all 11683
= 6898 235
imp 1653 11685
imp 1364 11686
all 11687
all 11688
+ 1086 101
= 11690 8
+ 1970 654
= 11692 235
imp 11691 11693
imp 1364 11694
all 11695
all 11696
all 11697
spec 1384 7773 1385
spec 11698 7901 11699
spec 11689 1 11700
spec 11684 7773 11701
spec 11679 101 11702
mp 1352 11703 1391
= 7821 7634
+ 7831 7956
= 11706 7831
imp 1309 11707
imp 1352 11708
= 1310 8
= 1675 1359
imp 11710 11711
imp 1352 11712
all 11713
= 1680 235
imp 1319 11715
imp 1364 11716
all 11717
all 11718
+ 621 101
= 11720 8
+ 1329 654
= 11722 235
imp 11721 11723
imp 1364 11724
all 11725
all 11726
all 11727
spec 1384 7634 1385
spec 11728 7774 11729
spec 11719 1 11730
spec 11714 7634 11731
spec 11709 116 11732
mp 1352 11733 1391
spec 1357 225 1389
mp 1352 11735 1391
mp 565 11736 689
mp 11705 11734 11737
mp 11675 11704 11738
mp 11644 11673 11739
mp 11611 11642 11740
mp 11578 11609 11741
= 8 11575
= 54 11573
+ 2454 0
= 3595 11745
imp 205 11746
imp 2975 11747
= 943 11
imp 403 11749
imp 3588 11750
all 11751
spec 3600 8 3601
spec 11752 11573 11753
spec 11748 11575 11754
= 54 11572
spec 2978 11572 2980
= 54 10022
spec 2984 10022 2990
= 54 9664
spec 2994 9664 3000
= 54 7773
spec 3004 7773 3010
= 54 7634
spec 3014 7634 3020
spec 3024 54 3030
mp 3032 11766 3043
mp 11764 11765 11767
mp 11762 11763 11768
mp 11760 11761 11769
mp 11758 11759 11770
mp 11756 11757 11771
mp 11744 11755 11772
= 0 2627
= 2627 0
+ 1 11574
= 2931 5
= 2450 0
+ 8 11260
= 2938 28
refl 11779
law 11781
subst 11780 11260 1 11466 11782
= 2450 11470
refl 11574
law 11785
subst 11784 526 8 2903 11786
subst 11778 11779 2893 11783 11787
subst 11778 2893 8 2895 11788
refl 11776
law 11790
subst 11777 11574 8 11789 11791
+ 0 2450
= 2627 11793
refl 11575
law 11795
subst 11794 51 1 2914 11796
subst 11775 11776 2887 11792 11797
subst 11775 2887 8 2888 11798
subst 11774 11575 8 11799 11796
mp 11743 11773 11800
subst 11571 11576 10024 11742 11801
spec 215 8 406
subst 10296 11570 10024 11802 11803
mp 10292 11569 11804
subst 10015 10025 9663 10291 11805
mp 9988 10014 11806
+ 527 11259
+ 550 11808
+ 51 11809
+ 11573 11810
+ 11572 11809
= 11812 9666
+ 2453 1434
= 11814 9678
+ 51 1434
+ 11579 11816
= 11817 9687
imp 11815 11818
imp 1352 11819
+ 2461 1446
= 11821 8
+ 2521 1515
= 11823 1359
imp 11822 11824
imp 1352 11825
all 11826
+ 2473 1462
= 11828 8
+ 2529 1523
= 11830 235
imp 11829 11831
imp 1364 11832
all 11833
all 11834
spec 11603 11809 11604
spec 11835 1 11836
spec 11827 9666 11837
spec 11820 0 11838
mp 1352 11839 1391
+ 10022 11808
= 11841 9665
+ 1739 1433
= 11843 9677
+ 51 1433
+ 11612 11845
= 11846 9755
imp 11844 11847
imp 1352 11848
+ 1752 1445
= 11850 8
+ 2562 1560
= 11852 1359
imp 11851 11853
imp 1352 11854
all 11855
+ 1768 1461
= 11857 8
+ 2568 1568
= 11859 235
imp 11858 11860
imp 1364 11861
all 11862
all 11863
+ 2575 654
= 11865 235
imp 11629 11866
imp 1364 11867
all 11868
all 11869
all 11870
spec 1384 10022 1385
spec 11871 11808 11872
spec 11864 1 11873
spec 11856 9665 11874
spec 11849 8 11875
mp 1352 11876 1391
+ 55 1432
+ 10137 11878
= 11879 9801
imp 6867 11880
imp 924 11881
+ 1916 1605
= 11883 614
imp 11649 11884
imp 924 11885
all 11886
+ 1924 1613
= 11888 235
imp 6875 11889
imp 937 11890
all 11891
all 11892
+ 1933 945
= 11894 235
imp 11660 11895
imp 937 11896
all 11897
all 11898
all 11899
spec 961 9664 974
spec 11900 11259 11901
spec 11893 54 11902
spec 11887 9664 11903
spec 11882 20 11904
mp 924 11905 980
mp 11644 11906 11739
mp 11842 11877 11907
mp 11813 11840 11908
= 20 11810
= 943 11745
imp 403 11911
imp 2975 11912
spec 6926 11573 6927
spec 11913 11810 11914
mp 11744 11915 11772
= 0 1435
= 1435 0
+ 1 11809
= 3146 5
= 1434 0
+ 1 11808
= 3150 5
= 1433 0
+ 20 11259
= 3157 102
refl 11925
law 11927
subst 11926 11259 1 11456 11928
= 1433 11460
refl 11808
law 11931
subst 11930 527 20 2945 11932
subst 11924 11925 2935 11929 11933
subst 11924 2935 20 2937 11934
refl 11922
law 11936
subst 11923 11808 20 11935 11937
+ 0 1433
= 1434 11939
refl 11809
law 11941
subst 11940 550 1 2431 11942
subst 11921 11922 2925 11938 11943
subst 11921 2925 20 2926 11944
refl 11919
law 11946
subst 11920 11809 20 11945 11947
+ 0 1434
= 1435 11949
refl 11810
law 11951
subst 11950 51 1 2914 11952
subst 11918 11919 2925 11948 11953
subst 11918 2925 20 2926 11954
subst 11917 11810 20 11955 11952
mp 11910 11916 11956
subst 6780 11811 9667 11909 11957
subst 6767 3595 9667 11958 6933
mp 9987 11807 11959
subst 9657 9668 9655 9986 11960
refl 9639
law 11962
subst 9656 9639 9655 11961 11963
+ 51 11261
+ 9655 11965
+ 9654 11261
= 11967 9654
+ 9684 2023
= 11969 9684
+ 51 2023
+ 9689 11971
= 11972 9689
imp 11970 11973
imp 565 11974
+ 9693 532
+ 531 11976
+ 530 11977
+ 529 11978
+ 528 11979
+ 11980 2031
= 11981 8
+ 55 11980
+ 11983 2092
= 11984 614
imp 11982 11985
imp 565 11986
all 11987
+ 9710 532
+ 573 11989
+ 531 11990
+ 530 11991
+ 529 11992
+ 11993 2042
= 11994 8
+ 55 11993
+ 11996 2099
= 11997 235
imp 11995 11998
imp 619 11999
all 12000
all 12001
+ 9728 532
+ 602 12003
+ 573 12004
+ 531 12005
+ 530 12006
+ 12007 101
= 12008 8
+ 55 12007
+ 12010 654
= 12011 235
imp 12009 12012
imp 619 12013
all 12014
all 12015
all 12016
spec 670 9654 683
spec 12017 11261 12018
spec 12002 54 12019
spec 11988 9654 12020
spec 11975 0 12021
mp 565 12022 689
+ 9653 11260
= 12024 9653
+ 9683 2022
= 12026 9683
+ 9757 11298
= 12028 9757
imp 12027 12029
imp 565 12030
+ 11979 2030
= 12032 8
+ 55 11979
+ 12034 2134
= 12035 614
imp 12033 12036
imp 565 12037
all 12038
+ 11992 2041
= 12040 8
+ 55 11992
+ 12042 2141
= 12043 235
imp 12041 12044
imp 619 12045
all 12046
all 12047
+ 12006 101
= 12049 8
+ 55 12006
+ 12051 654
= 12052 235
imp 12050 12053
imp 619 12054
all 12055
all 12056
all 12057
spec 670 9653 683
spec 12058 11260 12059
spec 12048 54 12060
spec 12039 9653 12061
spec 12031 8 12062
mp 565 12063 689
+ 9652 11259
= 12065 9652
+ 9682 1432
= 12067 9682
+ 9803 11330
= 12069 9803
imp 12068 12070
imp 565 12071
+ 11978 1444
= 12073 8
+ 55 11978
+ 12075 2176
= 12076 614
imp 12074 12077
imp 565 12078
all 12079
+ 11991 1460
= 12081 8
+ 55 11991
+ 12083 2183
= 12084 235
imp 12082 12085
imp 619 12086
all 12087
all 12088
+ 12005 101
= 12090 8
+ 55 12005
+ 12092 654
= 12093 235
imp 12091 12094
imp 619 12095
all 12096
all 12097
all 12098
spec 670 9652 683
spec 12099 11259 12100
spec 12089 54 12101
spec 12080 9652 12102
spec 12072 20 12103
mp 565 12104 689
+ 9651 7901
= 12106 9651
+ 9681 1431
= 12108 9681
+ 9848 11362
= 12110 9848
imp 12109 12111
imp 565 12112
+ 11977 1443
= 12114 8
+ 55 11977
+ 12116 1647
= 12117 614
imp 12115 12118
imp 565 12119
all 12120
+ 11990 1459
= 12122 8
+ 55 11990
+ 12124 1654
= 12125 235
imp 12123 12126
imp 619 12127
all 12128
all 12129
+ 12004 101
= 12131 8
+ 55 12004
+ 12133 654
= 12134 235
imp 12132 12135
imp 619 12136
all 12137
all 12138
all 12139
spec 670 9651 683
spec 12140 7901 12141
spec 12130 54 12142
spec 12121 9651 12143
spec 12113 101 12144
mp 565 12145 689
+ 9650 7774
= 12147 9650
+ 9680 1037
= 12149 9680
+ 9891 7956
= 12151 9891
imp 12150 12152
imp 565 12153
+ 11976 1052
= 12155 8
+ 55 11976
+ 12157 1674
= 12158 614
imp 12156 12159
imp 565 12160
all 12161
+ 11989 1071
= 12163 8
+ 55 11989
+ 12165 1679
= 12166 235
imp 12164 12167
imp 619 12168
all 12169
all 12170
+ 12003 101
= 12172 8
+ 55 12003
+ 12174 654
= 12175 235
imp 12173 12176
imp 619 12177
all 12178
all 12179
all 12180
spec 670 9650 683
spec 12181 7774 12182
spec 12171 54 12183
spec 12162 9650 12184
spec 12154 116 12185
mp 565 12186 689
+ 9931 1353
= 12188 9931
imp 3985 12189
imp 3985 12190
= 12188 9935
imp 3990 12192
imp 3985 12193
all 12194
= 12188 235
imp 3990 12196
imp 9940 12197
all 12198
all 12199
+ 9931 654
= 12201 235
imp 4001 12202
imp 9940 12203
all 12204
all 12205
all 12206
spec 9961 532 9974
spec 12207 1 12208
spec 12200 532 12209
spec 12195 532 12210
spec 12191 225 12211
mp 3985 12212 4015
mp 3985 12213 4015
mp 12148 12187 12214
mp 12107 12146 12215
mp 12066 12105 12216
mp 12025 12064 12217
mp 11968 12023 12218
= 1 11965
= 9640 9655
+ 526 9684
= 9571 12222
+ 12222 0
= 9647 12224
imp 4027 12225
imp 12223 12226
= 9599 8
+ 9599 1
= 12229 11
imp 4027 12230
imp 12228 12231
all 12232
= 9624 8
+ 9624 20
= 12235 11
imp 205 12236
imp 12234 12237
all 12238
all 12239
spec 212 9640 406
spec 12240 1 12241
spec 12233 9655 12242
spec 12227 11965 12243
= 9571 0
+ 54 9580
+ 54 9570
= 12247 0
+ 527 9660
+ 526 12249
+ 55 12250
+ 11573 12251
+ 11572 12250
= 12253 9654
+ 528 9674
+ 527 12255
+ 2453 12256
= 12257 9684
+ 55 12256
+ 11579 12259
= 12260 9689
imp 12258 12261
imp 924 12262
+ 529 9696
+ 528 12264
+ 2461 12265
= 12266 8
+ 55 12265
+ 2521 12268
= 12269 614
imp 12267 12270
imp 924 12271
all 12272
+ 530 9713
+ 529 12274
+ 2473 12275
= 12276 8
+ 55 12275
+ 2529 12278
= 12279 235
imp 12277 12280
imp 937 12281
all 12282
all 12283
+ 2538 945
= 12285 235
imp 11596 12286
imp 937 12287
all 12288
all 12289
all 12290
spec 961 11572 974
spec 12291 12250 12292
spec 12284 54 12293
spec 12273 9654 12294
spec 12263 0 12295
mp 924 12296 980
+ 10022 12249
= 12298 9653
+ 1739 12255
= 12300 9683
+ 55 12255
+ 11612 12302
= 12303 9757
imp 12301 12304
imp 924 12305
+ 1752 12264
= 12307 8
+ 55 12264
+ 2562 12309
= 12310 614
imp 12308 12311
imp 924 12312
all 12313
+ 1768 12274
= 12315 8
+ 55 12274
+ 2568 12317
= 12318 235
imp 12316 12319
imp 937 12320
all 12321
all 12322
spec 11636 12249 11637
spec 12323 54 12324
spec 12314 9653 12325
spec 12306 8 12326
mp 924 12327 980
+ 9664 9660
= 12329 9652
+ 1738 9674
= 12331 9682
+ 55 9674
+ 10137 12333
= 12334 9803
imp 12332 12335
imp 924 12336
+ 1751 9696
= 12338 8
+ 55 9696
+ 1916 12340
= 12341 614
imp 12339 12342
imp 924 12343
all 12344
+ 1767 9713
= 12346 8
+ 55 9713
+ 1924 12348
= 12349 235
imp 12347 12350
imp 937 12351
all 12352
all 12353
spec 11900 9660 11901
spec 12354 54 12355
spec 12345 9652 12356
spec 12337 20 12357
mp 924 12358 980
+ 7773 9659
= 12360 9651
+ 1031 9673
= 12362 9681
+ 7788 9846
= 12364 9848
imp 12363 12365
imp 924 12366
+ 1047 9695
= 12368 8
+ 1957 9854
= 12370 614
imp 12369 12371
imp 924 12372
all 12373
+ 1066 9712
= 12375 8
+ 1963 9862
= 12377 235
imp 12376 12378
imp 937 12379
all 12380
all 12381
+ 1970 945
= 12383 235
imp 11691 12384
imp 937 12385
all 12386
all 12387
all 12388
spec 961 7773 974
spec 12389 9659 12390
spec 12382 54 12391
spec 12374 9651 12392
spec 12367 101 12393
mp 924 12394 980
+ 7634 9658
= 12396 9650
+ 543 9672
= 12398 9680
+ 7831 9889
= 12400 9891
imp 12399 12401
imp 924 12402
+ 567 9694
= 12404 8
+ 1312 9897
= 12406 614
imp 12405 12407
imp 924 12408
all 12409
+ 596 9711
= 12411 8
+ 1320 9905
= 12413 235
imp 12412 12414
imp 937 12415
all 12416
all 12417
+ 1329 945
= 12419 235
imp 11721 12420
imp 937 12421
all 12422
all 12423
all 12424
spec 961 7634 974
spec 12425 9658 12426
spec 12418 54 12427
spec 12410 9650 12428
spec 12403 116 12429
mp 924 12430 980
+ 925 9929
= 12432 9931
imp 922 12433
imp 10568 12434
= 12432 9935
imp 932 12436
imp 10568 12437
all 12438
= 12432 235
imp 932 12440
imp 10577 12441
all 12442
all 12443
+ 925 10583
= 12445 235
imp 944 12446
imp 10577 12447
all 12448
all 12449
all 12450
spec 10598 54 10599
spec 12451 54 12452
spec 12444 532 12453
spec 12439 532 12454
spec 12435 225 12455
mp 10568 12456 10605
mp 922 12457 990
mp 12397 12431 12458
mp 12361 12395 12459
mp 12330 12359 12460
mp 12299 12328 12461
mp 12254 12297 12462
= 9580 12251
= 9570 0
= 12247 11745
imp 12465 12466
imp 2975 12467
= 9598 0
+ 54 9598
= 12470 11
imp 12469 12471
imp 3588 12472
all 12473
spec 3600 9580 3601
spec 12474 11573 12475
spec 12468 12251 12476
mp 11744 12477 11772
+ 528 8356
+ 527 12479
+ 526 12480
+ 55 12481
+ 12482 10999
+ 12481 10997
= 12484 12250
+ 4056 3306
= 12486 12256
+ 55 4056
+ 12488 11006
= 12489 12259
imp 12487 12490
imp 565 12491
+ 4065 3316
= 12493 8
+ 4118 3376
= 12495 614
imp 12494 12496
imp 565 12497
all 12498
+ 4077 3329
= 12500 8
+ 4125 3383
= 12502 235
imp 12501 12503
imp 619 12504
all 12505
all 12506
+ 4090 101
= 12508 8
+ 4133 654
= 12510 235
imp 12509 12511
imp 619 12512
all 12513
all 12514
all 12515
spec 670 12481 683
spec 12516 10997 12517
spec 12507 54 12518
spec 12499 12250 12519
spec 12492 0 12520
mp 565 12521 689
+ 12480 10996
= 12523 12249
+ 4055 3305
= 12525 12255
+ 55 4055
+ 12527 11045
= 12528 12302
imp 12526 12529
imp 565 12530
+ 4064 3315
= 12532 8
+ 4157 3418
= 12534 614
imp 12533 12535
imp 565 12536
all 12537
+ 4076 3328
= 12539 8
+ 4164 3425
= 12541 235
imp 12540 12542
imp 619 12543
all 12544
all 12545
+ 4089 101
= 12547 8
+ 4172 654
= 12549 235
imp 12548 12550
imp 619 12551
all 12552
all 12553
all 12554
spec 670 12480 683
spec 12555 10996 12556
spec 12546 54 12557
spec 12538 12249 12558
spec 12531 8 12559
mp 565 12560 689
+ 12479 10995
= 12562 9660
+ 4054 3304
= 12564 9674
+ 55 4054
+ 12566 11084
= 12567 12333
imp 12565 12568
imp 565 12569
+ 4063 3314
= 12571 8
+ 4196 3458
= 12573 614
imp 12572 12574
imp 565 12575
all 12576
+ 4075 3327
= 12578 8
+ 4203 3465
= 12580 235
imp 12579 12581
imp 619 12582
all 12583
all 12584
+ 4088 101
= 12586 8
+ 4211 654
= 12588 235
imp 12587 12589
imp 619 12590
all 12591
all 12592
all 12593
spec 670 12479 683
spec 12594 10995 12595
spec 12585 54 12596
spec 12577 9660 12597
spec 12570 20 12598
mp 565 12599 689
+ 8356 8090
= 12601 9659
+ 4053 3303
= 12603 9673
+ 55 4053
+ 12605 8437
= 12606 9846
imp 12604 12607
imp 565 12608
+ 4062 3313
= 12610 8
+ 4235 3489
= 12612 614
imp 12611 12613
imp 565 12614
all 12615
+ 4074 3326
= 12617 8
+ 4242 3496
= 12619 235
imp 12618 12620
imp 619 12621
all 12622
all 12623
+ 4087 101
= 12625 8
+ 4250 654
= 12627 235
imp 12626 12628
imp 619 12629
all 12630
all 12631
all 12632
spec 670 8356 683
spec 12633 8090 12634
spec 12624 54 12635
spec 12616 9659 12636
spec 12609 101 12637
mp 565 12638 689
+ 7636 8089
= 12640 9658
+ 554 3302
= 12642 9672
+ 55 554
+ 12644 8476
= 12645 9889
imp 12643 12646
imp 565 12647
+ 574 3312
= 12649 8
+ 4262 3528
= 12651 614
imp 12650 12652
imp 565 12653
all 12654
+ 603 3325
= 12656 8
+ 4267 3535
= 12658 235
imp 12657 12659
imp 619 12660
all 12661
all 12662
+ 628 101
= 12664 8
+ 4273 654
= 12666 235
imp 12665 12667
imp 619 12668
all 12669
all 12670
all 12671
spec 670 7636 683
spec 12672 8089 12673
spec 12663 54 12674
spec 12655 9658 12675
spec 12648 116 12676
mp 565 12677 689
+ 926 3555
= 12679 9929
imp 565 12680
imp 922 12681
= 12679 9935
imp 1358 12683
imp 922 12684
all 12685
= 12679 235
imp 1358 12687
imp 11203 12688
all 12689
all 12690
+ 926 945
= 12692 235
imp 944 12693
imp 11203 12694
all 12695
all 12696
all 12697
spec 11223 54 11224
spec 12698 1 12699
spec 12691 532 12700
spec 12686 54 12701
spec 12682 225 12702
mp 922 12703 990
mp 565 12704 689
mp 12641 12678 12705
mp 12602 12639 12706
mp 12563 12600 12707
mp 12524 12561 12708
mp 12485 12522 12709
= 9579 12482
= 9569 4057
+ 4057 0
= 9570 12713
imp 1404 12714
imp 12712 12715
= 9597 8
= 9598 11
imp 1410 12718
imp 12717 12719
all 12720
= 9622 8
+ 9622 20
= 12723 11
imp 205 12724
imp 12722 12725
all 12726
all 12727
spec 212 9579 406
spec 12728 225 12729
spec 12721 12482 12730
spec 12716 10999 12731
= 9569 0
+ 528 7635
+ 527 12734
+ 526 12735
+ 55 12736
+ 12737 10999
+ 12736 10997
= 12739 12481
+ 55 547
+ 12741 11006
= 12742 12488
imp 7011 12743
imp 565 12744
= 7012 8
= 7014 614
imp 12746 12747
imp 565 12748
all 12749
= 7020 235
imp 7019 12751
imp 619 12752
all 12753
all 12754
+ 625 101
= 12756 8
+ 713 654
= 12758 235
imp 12757 12759
imp 619 12760
all 12761
all 12762
all 12763
spec 670 12736 683
spec 12764 10997 12765
spec 12755 54 12766
spec 12750 12481 12767
spec 12745 0 12768
mp 565 12769 689
+ 12735 10996
= 12771 12480
+ 55 546
+ 12773 11045
= 12774 12527
imp 7039 12775
imp 565 12776
= 7040 8
= 7042 614
imp 12778 12779
imp 565 12780
all 12781
= 7048 235
imp 7047 12783
imp 619 12784
all 12785
all 12786
+ 624 101
= 12788 8
+ 759 654
= 12790 235
imp 12789 12791
imp 619 12792
all 12793
all 12794
all 12795
spec 670 12735 683
spec 12796 10996 12797
spec 12787 54 12798
spec 12782 12480 12799
spec 12777 8 12800
mp 565 12801 689
+ 12734 10995
= 12803 12479
+ 55 545
+ 12805 11084
= 12806 12566
imp 7067 12807
imp 565 12808
= 7068 8
= 7070 614
imp 12810 12811
imp 565 12812
all 12813
= 7076 235
imp 7075 12815
imp 619 12816
all 12817
all 12818
+ 623 101
= 12820 8
+ 805 654
= 12822 235
imp 12821 12823
imp 619 12824
all 12825
all 12826
all 12827
spec 670 12734 683
spec 12828 10995 12829
spec 12819 54 12830
spec 12814 12479 12831
spec 12809 20 12832
mp 565 12833 689
+ 7635 8090
= 12835 8356
+ 7650 8437
= 12837 12605
imp 7095 12838
imp 565 12839
= 7096 8
= 7098 614
imp 12841 12842
imp 565 12843
all 12844
= 7104 235
imp 7103 12846
imp 619 12847
all 12848
all 12849
+ 622 101
= 12851 8
+ 851 654
= 12853 235
imp 12852 12854
imp 619 12855
all 12856
all 12857
all 12858
spec 670 7635 683
spec 12859 8090 12860
spec 12850 54 12861
spec 12845 8356 12862
spec 12840 101 12863
mp 565 12864 689
= 8130 7636
+ 7696 8476
= 12867 12644
imp 3525 12868
imp 565 12869
= 3526 8
= 7122 614
imp 12871 12872
imp 565 12873
all 12874
= 7126 235
imp 3534 12876
imp 619 12877
all 12878
all 12879
+ 897 654
= 12881 235
imp 11721 12882
imp 619 12883
all 12884
all 12885
all 12886
spec 670 7634 683
spec 12887 8089 12888
spec 12880 54 12889
spec 12875 7636 12890
spec 12870 116 12891
mp 565 12892 689
spec 3559 225 3571
mp 924 12894 980
mp 565 12895 689
mp 12866 12893 12896
mp 12836 12865 12897
mp 12804 12834 12898
mp 12772 12802 12899
mp 12740 12770 12900
= 9578 12737
= 9568 548
+ 548 0
= 9569 12904
imp 1404 12905
imp 12903 12906
= 9596 8
= 9597 11
imp 1410 12909
imp 12908 12910
all 12911
= 9621 8
+ 9621 20
= 12914 11
imp 205 12915
imp 12913 12916
all 12917
all 12918
spec 212 9578 406
spec 12919 225 12920
spec 12912 12737 12921
spec 12907 10999 12922
= 9568 0
+ 528 7773
+ 527 12925
+ 526 12926
+ 55 12927
+ 12928 10647
+ 12927 10646
= 12930 12736
+ 55 1034
+ 12932 10654
= 12933 12741
imp 1129 12934
imp 565 12935
= 1130 8
= 1134 614
imp 12937 12938
imp 565 12939
all 12940
= 1142 235
imp 1139 12942
imp 619 12943
all 12944
all 12945
+ 1089 101
= 12947 8
+ 1149 654
= 12949 235
imp 12948 12950
imp 619 12951
all 12952
all 12953
all 12954
spec 670 12927 683
spec 12955 10646 12956
spec 12946 54 12957
spec 12941 12736 12958
spec 12936 0 12959
mp 565 12960 689
+ 12926 10645
= 12962 12735
+ 55 1033
+ 12964 10694
= 12965 12773
imp 1174 12966
imp 565 12967
= 1175 8
= 1179 614
imp 12969 12970
imp 565 12971
all 12972
= 1187 235
imp 1184 12974
imp 619 12975
all 12976
all 12977
+ 1088 101
= 12979 8
+ 1194 654
= 12981 235
imp 12980 12982
imp 619 12983
all 12984
all 12985
all 12986
spec 670 12926 683
spec 12987 10645 12988
spec 12978 54 12989
spec 12973 12735 12990
spec 12968 8 12991
mp 565 12992 689
+ 12925 10644
= 12994 12734
+ 55 1032
+ 12996 10734
= 12997 12805
imp 1219 12998
imp 565 12999
= 1220 8
= 1224 614
imp 13001 13002
imp 565 13003
all 13004
= 1232 235
imp 1229 13006
imp 619 13007
all 13008
all 13009
+ 1087 101
= 13011 8
+ 1239 654
= 13013 235
imp 13012 13014
imp 619 13015
all 13016
all 13017
all 13018
spec 670 12925 683
spec 13019 10644 13020
spec 13010 54 13021
spec 13005 12734 13022
spec 13000 20 13023
mp 565 13024 689
= 7776 7635
+ 55 1031
+ 13027 10770
= 13028 7650
imp 1264 13029
imp 565 13030
= 1265 8
= 1269 614
imp 13032 13033
imp 565 13034
all 13035
= 1277 235
imp 1274 13037
imp 619 13038
all 13039
all 13040
+ 1284 654
= 13042 235
imp 11691 13043
imp 619 13044
all 13045
all 13046
all 13047
spec 670 7773 683
spec 13048 7775 13049
spec 13041 54 13050
spec 13036 7635 13051
spec 13031 101 13052
mp 565 13053 689
+ 7831 10529
= 13055 7696
imp 1309 13056
imp 924 13057
= 1314 614
imp 11710 13059
imp 924 13060
all 13061
= 1322 235
imp 1319 13063
imp 937 13064
all 13065
all 13066
spec 12425 7774 12426
spec 13067 54 13068
spec 13062 7634 13069
spec 13058 116 13070
mp 924 13071 980
mp 11705 13072 11737
mp 13026 13054 13073
mp 12995 13025 13074
mp 12963 12993 13075
mp 12931 12961 13076
= 9577 12928
= 9567 1035
+ 1035 0
= 9568 13080
imp 1721 13081
imp 13079 13082
= 9595 8
= 9596 11
imp 1404 13085
imp 13084 13086
all 13087
= 9620 8
+ 9620 20
= 13090 11
imp 205 13091
imp 13089 13092
all 13093
all 13094
spec 212 9577 406
spec 13095 116 13096
spec 13088 12928 13097
spec 13083 10647 13098
= 9567 0
+ 526 9665
+ 55 13101
+ 13102 10643
+ 13101 10642
= 13104 12927
+ 527 9677
+ 13106 1745
= 13107 1034
+ 55 13106
+ 13109 10653
= 13110 12932
imp 13108 13111
imp 565 13112
+ 528 9699
+ 13114 1757
= 13115 8
+ 55 13114
+ 13117 1827
= 13118 614
imp 13116 13119
imp 565 13120
all 13121
+ 529 9716
+ 13123 1773
= 13124 8
+ 55 13123
+ 13126 1835
= 13127 235
imp 13125 13128
imp 619 13129
all 13130
all 13131
+ 531 1784
+ 530 13133
+ 13134 101
= 13135 8
+ 55 13134
+ 13137 654
= 13138 235
imp 13136 13139
imp 619 13140
all 13141
all 13142
all 13143
spec 670 13101 683
spec 13144 10642 13145
spec 13132 54 13146
spec 13122 12927 13147
spec 13113 0 13148
mp 565 13149 689
+ 9665 10641
= 13151 12926
+ 9677 1744
= 13153 1033
+ 55 9677
+ 13155 10693
= 13156 12964
imp 13154 13157
imp 565 13158
+ 9699 1756
= 13160 8
+ 55 9699
+ 13162 1872
= 13163 614
imp 13161 13164
imp 565 13165
all 13166
+ 9716 1772
= 13168 8
+ 55 9716
+ 13170 1880
= 13171 235
imp 13169 13172
imp 619 13173
all 13174
all 13175
+ 13133 101
= 13177 8
+ 55 13133
+ 13179 654
= 13180 235
imp 13178 13181
imp 619 13182
all 13183
all 13184
all 13185
spec 670 9665 683
spec 13186 10641 13187
spec 13176 54 13188
spec 13167 12926 13189
spec 13159 8 13190
mp 565 13191 689
+ 9664 10640
= 13193 12925
+ 9801 10733
= 13195 12996
imp 1913 13196
imp 565 13197
= 1914 8
+ 9810 1917
= 13200 614
imp 13199 13201
imp 565 13202
all 13203
+ 9819 1925
= 13205 235
imp 1923 13206
imp 619 13207
all 13208
all 13209
+ 55 1784
+ 13211 654
= 13212 235
imp 11660 13213
imp 619 13214
all 13215
all 13216
all 13217
spec 670 9664 683
spec 13218 10640 13219
spec 13210 54 13220
spec 13204 12925 13221
spec 13198 20 13222
mp 565 13223 689
+ 7788 7914
= 13225 13027
imp 1644 13226
imp 924 13227
= 1959 614
imp 11680 13229
imp 924 13230
all 13231
= 1965 235
imp 1653 13233
imp 937 13234
all 13235
all 13236
spec 12389 7901 12390
spec 13237 54 13238
spec 13232 7773 13239
spec 13228 101 13240
mp 924 13241 980
mp 11675 13242 11738
mp 13194 13224 13243
mp 13152 13192 13244
mp 13105 13150 13245
= 318 13102
+ 526 13106
= 449 13248
+ 13248 0
= 9567 13250
imp 1715 13251
imp 13249 13252
= 9595 11
imp 1721 13254
imp 2005 13255
all 13256
spec 2016 101 2017
spec 13257 13102 13258
spec 13253 10643 13259
+ 51 13101
+ 11262 13261
+ 11261 13101
= 13263 13101
+ 2023 13106
= 13265 13106
+ 51 13106
+ 11266 13267
= 13268 13109
imp 13266 13269
imp 565 13270
+ 2031 13114
= 13272 8
+ 51 13114
+ 2686 13274
= 13275 614
imp 13273 13276
imp 565 13277
all 13278
+ 2042 13123
= 13280 8
+ 51 13123
+ 2694 13282
= 13283 235
imp 13281 13284
imp 619 13285
all 13286
all 13287
spec 11289 13101 11290
spec 13288 54 13289
spec 13279 13101 13290
spec 13271 0 13291
mp 565 13292 689
+ 11260 9665
= 13294 9665
+ 2022 9677
= 13296 9677
+ 11298 13155
= 13298 13155
imp 13297 13299
imp 924 13300
+ 2030 9699
= 13302 8
+ 2134 13162
= 13304 614
imp 13303 13305
imp 924 13306
all 13307
+ 2041 9716
= 13309 8
+ 2141 13170
= 13311 235
imp 13310 13312
imp 937 13313
all 13314
all 13315
+ 2149 945
= 13317 235
imp 11314 13318
imp 937 13319
all 13320
all 13321
all 13322
spec 961 11260 974
spec 13323 9665 13324
spec 13316 54 13325
spec 13308 9665 13326
spec 13301 8 13327
mp 924 13328 980
+ 11259 9664
= 13330 9664
+ 11330 9801
= 13332 9801
imp 2173 13333
imp 924 13334
= 2174 8
+ 2176 9810
= 13337 614
imp 13336 13338
imp 924 13339
all 13340
+ 2183 9819
= 13342 235
imp 2182 13343
imp 937 13344
all 13345
all 13346
+ 2191 945
= 13348 235
imp 11346 13349
imp 937 13350
all 13351
all 13352
all 13353
spec 961 11259 974
spec 13354 9664 13355
spec 13347 54 13356
spec 13341 9664 13357
spec 13335 20 13358
mp 924 13359 980
+ 7901 7773
= 13361 7773
+ 11362 7788
= 13363 7788
imp 2215 13364
imp 1352 13365
= 2216 8
= 2218 1359
imp 13367 13368
imp 1352 13369
all 13370
= 2224 235
imp 2223 13372
imp 1364 13373
all 13374
all 13375
spec 11383 7773 11384
spec 13376 1 13377
spec 13371 7773 13378
spec 13366 101 13379
mp 1352 13380 1391
+ 7774 7634
= 13382 7634
+ 7956 7831
= 13384 7831
imp 2254 13385
imp 1352 13386
= 2255 8
= 2257 1359
imp 13388 13389
imp 1352 13390
all 13391
= 2263 235
imp 2262 13393
imp 1364 13394
all 13395
all 13396
spec 11412 7634 11413
spec 13397 1 13398
spec 13392 7634 13399
spec 13387 116 13400
mp 1352 13401 1391
spec 2295 225 2318
mp 1352 13403 1391
mp 924 13404 980
mp 13383 13402 13405
mp 13362 13381 13406
mp 13331 13360 13407
mp 13295 13329 13408
mp 13264 13293 13409
= 310 13261
= 449 11429
imp 2332 13412
imp 11428 13413
spec 2341 11262 2343
spec 13414 13261 13415
mp 11427 13416 11487
+ 526 11808
+ 51 13418
+ 13419 11573
+ 13418 11572
= 13421 13101
+ 527 1433
+ 13423 2453
= 13424 13106
+ 51 13423
+ 13426 11579
= 13427 13267
imp 13425 13428
imp 1352 13429
+ 528 1445
+ 13431 2461
= 13432 8
+ 51 13431
+ 13434 2521
= 13435 1359
imp 13433 13436
imp 1352 13437
all 13438
+ 529 1461
+ 13440 2473
= 13441 8
+ 51 13440
+ 13443 2529
= 13444 235
imp 13442 13445
imp 1364 13446
all 13447
all 13448
+ 530 1478
+ 13450 101
= 13451 8
+ 51 13450
+ 13453 654
= 13454 235
imp 13452 13455
imp 1364 13456
all 13457
all 13458
all 13459
spec 1384 13418 1385
spec 13460 11572 13461
spec 13449 1 13462
spec 13439 13101 13463
spec 13430 0 13464
mp 1352 13465 1391
+ 11808 10022
= 13467 9665
+ 1433 1739
= 13469 9677
+ 55 1433
+ 13471 11612
= 13472 13155
imp 13470 13473
imp 565 13474
+ 1445 1752
= 13476 8
+ 55 1445
+ 13478 2562
= 13479 614
imp 13477 13480
imp 565 13481
all 13482
+ 1461 1768
= 13484 8
+ 55 1461
+ 13486 2568
= 13487 235
imp 13485 13488
imp 619 13489
all 13490
all 13491
+ 1478 101
= 13493 8
+ 55 1478
+ 13495 654
= 13496 235
imp 13494 13497
imp 619 13498
all 13499
all 13500
all 13501
spec 670 11808 683
spec 13502 10022 13503
spec 13492 54 13504
spec 13483 9665 13505
spec 13475 8 13506
mp 565 13507 689
+ 11878 10137
= 13509 9801
imp 2173 13510
imp 565 13511
+ 1605 1916
= 13513 614
imp 13336 13514
imp 565 13515
all 13516
+ 1613 1924
= 13518 235
imp 2182 13519
imp 619 13520
all 13521
all 13522
+ 1622 654
= 13524 235
imp 11346 13525
imp 619 13526
all 13527
all 13528
all 13529
spec 670 11259 683
spec 13530 9664 13531
spec 13523 54 13532
spec 13517 9664 13533
spec 13512 20 13534
mp 565 13535 689
mp 13331 13536 13407
mp 13468 13508 13537
mp 13422 13466 13538
= 309 13419
+ 550 13423
= 447 13541
+ 13541 0
= 448 13543
imp 2603 13544
imp 13542 13545
spec 2612 13419 2621
spec 13546 11573 13547
+ 11575 11810
+ 11574 11809
= 13550 13418
+ 2450 1434
= 13552 13423
+ 11580 11816
= 13554 13426
imp 13553 13555
imp 1352 13556
+ 2459 1446
= 13558 8
+ 2687 1515
= 13560 1359
imp 13559 13561
imp 1352 13562
all 13563
+ 2471 1462
= 13565 8
+ 2695 1523
= 13567 235
imp 13566 13568
imp 1364 13569
all 13570
all 13571
+ 2484 101
= 13573 8
+ 2704 654
= 13575 235
imp 13574 13576
imp 1364 13577
all 13578
all 13579
all 13580
spec 1384 11574 1385
spec 13581 11809 13582
spec 13572 1 13583
spec 13564 13418 13584
spec 13557 0 13585
mp 1352 13586 1391
+ 11260 11808
= 13588 11808
+ 2022 1433
= 13590 1433
+ 11613 11845
= 13592 13471
imp 13591 13593
imp 565 13594
+ 2030 1445
= 13596 8
+ 2561 1560
= 13598 614
imp 13597 13599
imp 565 13600
all 13601
+ 2041 1461
= 13603 8
+ 2567 1568
= 13605 235
imp 13604 13606
imp 619 13607
all 13608
all 13609
+ 2574 654
= 13611 235
imp 11314 13612
imp 619 13613
all 13614
all 13615
all 13616
spec 670 11260 683
spec 13617 11808 13618
spec 13610 54 13619
spec 13602 11808 13620
spec 13595 8 13621
mp 565 13622 689
+ 11259 11259
= 13624 11259
+ 11330 11878
= 13626 11878
imp 2754 13627
imp 924 13628
= 2755 8
+ 2176 1605
= 13631 614
imp 13630 13632
imp 924 13633
all 13634
+ 2183 1613
= 13636 235
imp 2762 13637
imp 937 13638
all 13639
all 13640
spec 13354 11259 13355
spec 13641 54 13642
spec 13635 11259 13643
spec 13629 20 13644
mp 924 13645 980
+ 7901 7901
= 13647 7901
+ 11362 11362
= 13649 11362
imp 2782 13650
imp 1352 13651
= 2783 8
= 2785 1359
imp 13653 13654
imp 1352 13655
all 13656
= 2791 235
imp 2790 13658
imp 1364 13659
all 13660
all 13661
spec 11383 7901 11384
spec 13662 1 13663
spec 13657 7901 13664
spec 13652 101 13665
mp 1352 13666 1391
+ 7956 7956
= 13668 7956
imp 2810 13669
imp 1352 13670
= 2813 1359
imp 10807 13672
imp 1352 13673
all 13674
= 2819 235
imp 2818 13676
imp 1364 13677
all 13678
all 13679
spec 11412 7774 11413
spec 13680 1 13681
spec 13675 7774 13682
spec 13671 116 13683
mp 1352 13684 1391
mp 10802 13685 10832
mp 13648 13667 13686
mp 13625 13646 13687
mp 13589 13623 13688
mp 13551 13587 13689
= 20 2627
+ 2627 0
= 447 13692
imp 403 13693
imp 13691 13694
spec 2874 11575 2882
spec 13695 11810 13696
mp 11743 13697 11800
mp 11910 13698 11956
subst 2624 13549 13419 13690 13699
mp 13540 13548 13700
mp 11744 13701 11772
subst 2332 13420 13261 13539 13702
mp 13411 13417 13703
subst 2021 13262 13102 13410 13704
mp 13247 13260 13705
mp 10839 13706 10924
subst 13100 13103 12928 13246 13707
mp 13078 13099 13708
mp 10838 13709 10991
subst 12924 12929 12737 13077 13710
mp 12902 12923 13711
mp 11237 13712 11561
subst 12733 12738 12482 12901 13713
mp 12711 12732 13714
mp 11237 13715 11561
subst 12465 12483 12251 12710 13716
mp 12464 12478 13717
subst 12248 12252 9655 12463 13718
spec 215 9580 406
subst 12245 12246 9655 13719 13720
mp 12221 12244 13721
= 1 11261
spec 6159 11261 6160
= 1 11260
spec 6164 11260 6165
= 1 11259
spec 6169 11259 6170
= 1 7901
spec 6174 7901 6175
= 1 7774
spec 6179 7774 6180
spec 6184 1 6185
mp 6187 13733 6193
mp 13731 13732 13734
mp 13729 13730 13735
mp 13727 13728 13736
mp 13725 13726 13737
mp 13723 13724 13738
mp 12220 13722 13739
subst 9648 11966 9655 12219 13740
subst 9648 9655 9639 11964 13741
mp 9645 9646 13742
intro 13743
mp 9594 9643 13744
+ 9584 0
= 13746 9569
imp 13747 83
all 13748
imp 13749 83
+ 9603 0
= 13751 9597
imp 13752 83
all 13753
imp 13754 83
+ 9597 8
= 9609 13756
imp 13757 83
all 13758
imp 13759 83
imp 6492 13760
imp 13755 13761
+ 10003 0
= 13763 9622
imp 13764 83
all 13765
imp 13766 83
+ 10005 0
+ 9622 8
= 13768 13769
imp 13770 83
all 13771
imp 13772 83
imp 97 13773
imp 13767 13774
all 13775
+ 246 262
+ 495 268
+ 13777 13778
+ 13779 8828
+ 13780 0
= 13781 101
imp 13782 83
all 13783
imp 13784 83
+ 13780 20
+ 13786 0
= 13787 124
imp 13788 83
all 13789
imp 13790 83
imp 97 13791
imp 13785 13792
all 13793
all 13794
spec 133 9638 406
spec 13795 9579 13796
spec 13776 148 13797
spec 13762 225 13798
+ 9583 0
= 13800 9568
imp 13801 83
all 13802
imp 13803 83
+ 9602 0
= 13805 9596
imp 13806 83
all 13807
imp 13808 83
= 6481 8
imp 13810 83
all 13811
imp 13812 83
+ 9596 8
= 13751 13814
imp 13815 83
all 13816
imp 13817 83
imp 13813 13818
imp 13809 13819
+ 10002 0
= 13821 9621
imp 13822 83
all 13823
imp 13824 83
+ 10307 0
+ 9621 8
= 13826 13827
imp 13828 83
all 13829
imp 13830 83
imp 97 13831
imp 13825 13832
all 13833
+ 13779 0
= 13835 101
imp 13836 83
all 13837
imp 13838 83
+ 13779 20
+ 13840 0
= 13841 124
imp 13842 83
all 13843
imp 13844 83
imp 97 13845
imp 13839 13846
all 13847
all 13848
spec 133 9637 406
spec 13849 9578 13850
spec 13834 9 13851
spec 13820 225 13852
+ 9582 0
= 13854 225
imp 13855 83
all 13856
imp 13857 83
+ 1013 0
= 13859 9567
imp 13860 83
all 13861
imp 13862 83
+ 6238 0
= 13864 9595
imp 13865 83
all 13866
imp 13867 83
+ 9601 0
= 13869 8
imp 13870 83
all 13871
imp 13872 83
+ 9595 8
= 13805 13874
imp 13875 83
all 13876
imp 13877 83
imp 13873 13878
imp 13868 13879
+ 10000 0
= 13881 9620
imp 13882 83
all 13883
imp 13884 83
+ 10629 0
+ 9620 8
= 13886 13887
imp 13888 83
all 13889
imp 13890 83
imp 97 13891
imp 13885 13892
all 13893
+ 13777 0
= 13895 101
imp 13896 83
all 13897
imp 13898 83
+ 13777 20
+ 13900 0
= 13901 124
imp 13902 83
all 13903
imp 13904 83
imp 97 13905
imp 13899 13906
all 13907
all 13908
spec 133 471 406
spec 13909 9577 13910
spec 13894 9547 13911
spec 13880 116 13912
= 13864 7359
imp 13914 83
all 13915
imp 13916 83
imp 6396 13917
imp 7353 13918
spec 7378 116 7390
spec 13919 101 13920
mp 7349 13921 7399
mp 7290 13922 406
mp 13863 13913 13923
= 9547 116
imp 10617 13873
spec 99 9547 406
spec 13926 116 13927
subst 6456 116 9547 406 6458
mp 13925 13928 13929
mp 13858 13924 13930
mp 13804 13853 13931
mp 9552 13932 406
mp 13750 13799 13933
mp 9556 13934 406
mp 9590 13745 13935
mp 9576 9581 13936
intro 13937
intro 13938
intro 13939
intro 13940
intro 13941
gen 13942
gen 13943
gen 13944
gen 13945
gen 13946
gen 13947
spec 9566 246 13948
spec 9546 257 13949
spec 9526 263 13950
spec 9499 8 13951
spec 9474 20 13952
spec 9451 250 13953
mp 264 13954 406
mp 9422 13955 406
mp 259 13956 406
mp 9430 13957 406
mp 9426 13958 406
intro 13959
+ 262 0
= 13961 262
imp 13962 83
all 13963
imp 13964 83
= 9404 301
imp 13966 83
all 13967
imp 13968 83
+ 268 0
= 13970 8
imp 13971 83
all 13972
imp 13973 83
* 301 8
= 9432 13975
imp 13976 83
all 13977
imp 13978 83
imp 13974 13979
imp 13969 13980
+ 9452 0
= 13982 319
imp 13983 83
all 13984
imp 13985 83
* 9452 20
+ 13987 0
* 319 8
= 13988 13989
imp 13990 83
all 13991
imp 13992 83
imp 97 13993
imp 13986 13994
all 13995
+ 9475 0
= 13997 101
imp 13998 83
all 13999
imp 14000 83
* 9475 20
+ 14002 0
= 14003 137
imp 14004 83
all 14005
imp 14006 83
imp 97 14007
imp 14001 14008
all 14009
all 14010
spec 146 256 406
spec 14011 262 14012
spec 13996 246 14013
spec 13981 246 14014
mp 9401 14015 406
spec 86 246 406
mp 13965 14016 14017
mp 9422 13960 14018
intro 14019
mp 9402 9416 14020
mp 279 9396 14021
intro 14022
= 13970 265
imp 14024 83
all 14025
imp 14026 83
imp 14027 83
+ 301 0
= 14029 8
imp 14030 83
all 14031
imp 14032 83
imp 14033 83
= 10 301
imp 14035 83
all 14036
imp 14037 83
imp 14034 14038
spec 198 262 406
spec 14039 228 14040
+ 286 0
* 265 262
= 14042 14043
imp 14044 83
all 14045
imp 14046 83
+ 302 0
= 14048 8
imp 14049 83
all 14050
imp 14051 83
imp 14052 83
imp 287 14053
+ 320 0
= 14055 8
imp 14056 83
all 14057
imp 14058 83
imp 14059 83
imp 303 14060
all 14061
+ 9478 0
= 14063 8
imp 14064 83
all 14065
imp 14066 83
imp 14067 83
imp 321 14068
all 14069
all 14070
imp 398 83
imp 336 14072
all 14073
all 14074
all 14075
s 8541
+ 14077 0
= 14078 8541
imp 14079 83
all 14080
imp 14081 83
spec 161 102 406
+ 9567 0
= 14084 8541
imp 14085 83
all 14086
imp 14087 83
= 14078 9567
imp 14089 83
all 14090
imp 14091 83
s 8505
+ 14093 0
= 14094 9595
imp 14095 83
all 14096
imp 14097 83
+ 9595 0
= 14099 8
imp 14100 83
all 14101
imp 14102 83
= 14094 8
imp 14104 83
all 14105
imp 14106 83
imp 14103 14107
imp 14098 14108
+ 224 101
s 14110
+ 14111 0
= 14112 20
imp 14113 83
all 14114
imp 14115 83
= 14112 8
imp 14117 83
all 14118
imp 14119 83
imp 97 14120
imp 14116 14121
all 14122
s 102
spec 114 14124 406
spec 14123 9577 14125
spec 14109 102 14126
+ 14124 309
= 14128 9577
spec 14090 309 406
+ 14077 447
= 14131 0
+ 526 8339
+ 55 14133
= 0 9567
+ 55 7717
+ 51 8164
+ 14136 14137
+ 7717 8164
= 14139 14133
+ 527 7622
+ 217 8080
+ 14141 14142
+ 527 8347
= 14143 14144
+ 55 14141
+ 51 14142
+ 14146 14147
+ 55 14144
= 14148 14149
imp 14145 14150
imp 565 14151
= 12803 8
+ 55 12734
+ 51 10995
+ 14154 14155
= 14156 614
imp 14153 14157
imp 565 14158
all 14159
= 7066 8
= 12806 235
imp 14161 14162
imp 619 14163
all 14164
all 14165
+ 569 101
= 14167 8
+ 787 654
= 14169 235
imp 14168 14170
imp 619 14171
all 14172
all 14173
all 14174
spec 670 7717 683
spec 14175 8164 14176
spec 14166 54 14177
spec 14160 14133 14178
spec 14152 0 14179
mp 565 14180 689
+ 7607 8071
= 14182 8339
+ 7622 8080
= 14184 8347
+ 7627 8083
= 14186 8350
imp 14185 14187
imp 565 14188
= 12835 8
+ 7640 8093
= 14191 614
imp 14190 14192
imp 565 14193
all 14194
= 7094 8
= 12837 235
imp 14196 14197
imp 619 14198
all 14199
all 14200
+ 568 101
= 14202 8
+ 833 654
= 14204 235
imp 14203 14205
imp 619 14206
all 14207
all 14208
all 14209
spec 670 7607 683
spec 14210 8071 14211
spec 14201 54 14212
spec 14195 8339 14213
spec 14189 8 14214
mp 565 14215 689
= 8122 7623
+ 7677 8124
= 14218 8376
imp 14217 14219
imp 565 14220
+ 7686 8132
= 14222 614
imp 8131 14223
imp 565 14224
all 14225
= 3524 8
= 12867 235
imp 14227 14228
imp 619 14229
all 14230
all 14231
+ 567 101
= 14233 8
+ 879 654
= 14235 235
imp 14234 14236
imp 619 14237
all 14238
all 14239
all 14240
spec 670 7606 683
spec 14241 8070 14242
spec 14232 54 14243
spec 14226 7608 14244
spec 14221 20 14245
mp 565 14246 689
spec 3559 101 3571
mp 924 14248 980
mp 565 14249 689
mp 8116 14247 14250
mp 14183 14216 14251
mp 14140 14181 14252
= 101 14137
= 318 14136
+ 526 14141
= 449 14256
+ 14256 0
= 9567 14258
imp 1715 14259
imp 14257 14260
spec 13257 14136 13258
spec 14261 14137 14262
+ 550 7882
+ 55 14264
+ 51 7717
+ 14265 14266
+ 14264 7717
= 14268 7717
+ 217 7891
+ 14270 14141
= 14271 14141
+ 55 14270
+ 51 14141
+ 14273 14274
= 14275 14146
imp 14272 14276
imp 565 14277
+ 11259 12734
= 14279 8
+ 55 11259
+ 51 12734
+ 14281 14282
= 14283 614
imp 14280 14284
imp 565 14285
all 14286
+ 1432 545
= 14288 8
+ 51 545
+ 11878 14290
= 14291 235
imp 14289 14292
imp 619 14293
all 14294
all 14295
+ 1444 101
= 14297 8
+ 1605 654
= 14299 235
imp 14298 14300
imp 619 14301
all 14302
all 14303
all 14304
spec 670 14264 683
spec 14305 7717 14306
spec 14296 54 14307
spec 14287 7717 14308
spec 14278 0 14309
mp 565 14310 689
+ 7882 7607
= 14312 7607
+ 7891 7622
= 14314 7622
+ 8225 7627
= 14316 7627
imp 14315 14317
imp 924 14318
+ 7901 7635
= 14320 8
+ 8236 7640
= 14322 614
imp 14321 14323
imp 924 14324
all 14325
+ 1431 544
= 14327 8
+ 11362 7650
= 14329 235
imp 14328 14330
imp 937 14331
all 14332
all 14333
+ 1443 101
= 14335 8
+ 1647 945
= 14337 235
imp 14336 14338
imp 937 14339
all 14340
all 14341
all 14342
spec 961 7882 974
spec 14343 7607 14344
spec 14334 54 14345
spec 14326 7607 14346
spec 14319 8 14347
mp 924 14348 980
+ 7751 7606
= 14350 7606
+ 7762 7621
= 14352 7621
+ 7939 7677
= 14354 7677
imp 14353 14355
imp 924 14356
= 13382 8
+ 7947 7686
= 14359 614
imp 14358 14360
imp 924 14361
all 14362
= 2253 8
+ 7956 7696
= 14365 235
imp 14364 14366
imp 937 14367
all 14368
all 14369
+ 1052 101
= 14371 8
+ 1674 945
= 14373 235
imp 14372 14374
imp 937 14375
all 14376
all 14377
all 14378
spec 961 7751 974
spec 14379 7606 14380
spec 14370 54 14381
spec 14363 7606 14382
spec 14357 20 14383
mp 924 14384 980
spec 2295 101 2318
mp 1352 14386 1391
mp 924 14387 980
mp 14351 14385 14388
mp 14313 14349 14389
mp 14269 14311 14390
= 310 14266
= 0 14265
+ 526 14270
= 8 14394
+ 14394 0
= 449 14396
imp 2332 14397
imp 14395 14398
spec 2341 14265 2343
spec 14399 14266 14400
= 0 14394
= 14394 0
+ 0 14264
+ 8 14270
= 14405 11
= 14270 0
+ 1 7882
+ 1 7891
= 14409 5
= 7891 0
+ 1 7762
= 14412 5
= 7762 0
= 7762 2
refl 7751
law 14416
subst 14415 551 1 2409 14417
subst 14414 1351 1 2355 14418
refl 7997
law 14420
subst 14413 7751 1 14419 14421
+ 0 7762
= 7891 14423
refl 7882
law 14425
subst 14424 217 1 2420 14426
subst 14411 7997 1351 14422 14427
subst 14411 1351 1 2355 14428
refl 14408
law 14430
subst 14410 7882 1 14429 14431
+ 0 7891
= 14270 14433
refl 14264
law 14435
subst 14434 550 1 2431 14436
subst 14407 14408 1351 14432 14437
subst 14407 1351 1 2355 14438
refl 14404
law 14440
subst 14406 14264 1 14439 14441
+ 0 14270
= 14394 14443
refl 14265
law 14445
subst 14444 55 0 2442 14446
subst 14403 14404 2 14442 14447
subst 14403 2 0 2349 14448
subst 14402 14265 0 14449 14446
mp 14393 14401 14450
+ 526 7752
+ 51 14452
+ 51 7852
+ 14453 14454
+ 14452 7852
= 14456 7717
+ 527 7763
+ 217 7761
+ 14458 14459
= 14460 14141
+ 51 14458
+ 51 14459
+ 14462 14463
= 14464 14274
imp 14461 14465
imp 1352 14466
+ 10318 9664
= 14468 8
+ 51 10318
+ 51 9664
+ 14470 14471
= 14472 1359
imp 14469 14473
imp 1352 14474
all 14475
+ 4622 1738
= 14477 8
+ 10442 10137
= 14479 235
imp 14478 14480
imp 1364 14481
all 14482
all 14483
+ 4632 101
= 14485 8
+ 10450 654
= 14487 235
imp 14486 14488
imp 1364 14489
all 14490
all 14491
all 14492
spec 1384 14452 1385
spec 14493 7852 14494
spec 14484 1 14495
spec 14476 7717 14496
spec 14467 0 14497
mp 1352 14498 1391
+ 7752 7750
= 14500 7607
+ 7763 7761
= 14502 7622
+ 7767 7766
= 14504 7627
imp 14503 14505
imp 565 14506
+ 7775 7773
= 14508 8
+ 7779 7778
= 14510 614
imp 14509 14511
imp 565 14512
all 14513
+ 1038 1031
= 14515 8
+ 10487 7788
= 14517 235
imp 14516 14518
imp 619 14519
all 14520
all 14521
+ 1053 101
= 14523 8
+ 4828 654
= 14525 235
imp 14524 14526
imp 619 14527
all 14528
all 14529
all 14530
spec 670 7752 683
spec 14531 7750 14532
spec 14522 54 14533
spec 14514 7607 14534
spec 14507 8 14535
mp 565 14536 689
+ 7815 7814
= 14538 7677
imp 14353 14539
imp 565 14540
+ 7824 7823
= 14542 614
imp 14358 14543
imp 565 14544
all 14545
+ 10529 7831
= 14547 235
imp 14364 14548
imp 619 14549
all 14550
all 14551
+ 1313 654
= 14553 235
imp 14372 14554
imp 619 14555
all 14556
all 14557
all 14558
spec 670 7751 683
spec 14559 7606 14560
spec 14552 54 14561
spec 14546 7606 14562
spec 14541 20 14563
mp 565 14564 689
mp 14351 14565 14388
mp 14501 14537 14566
mp 14457 14499 14567
= 54 14454
= 309 14453
+ 550 14458
= 447 14571
+ 14571 0
= 448 14573
imp 2603 14574
imp 14572 14575
spec 2612 14453 2621
spec 14576 14454 14577
+ 51 7977
+ 51 8027
+ 14579 14580
+ 7977 8027
= 14582 14452
+ 527 7891
+ 217 7763
+ 14584 14585
= 14586 14458
+ 51 14584
+ 51 14585
+ 14588 14589
= 14590 14462
imp 14587 14591
imp 1352 14592
= 10729 8
+ 51 10640
+ 51 10644
+ 14595 14596
= 14597 1359
imp 14594 14598
imp 1352 14599
all 14600
= 10731 8
= 10735 235
imp 14602 14603
imp 1364 14604
all 14605
all 14606
+ 1755 101
= 14608 8
+ 1917 654
= 14610 235
imp 14609 14611
imp 1364 14612
all 14613
all 14614
all 14615
spec 1384 7977 1385
spec 14616 8027 14617
spec 14607 1 14618
spec 14601 14452 14619
spec 14593 0 14620
mp 1352 14621 1391
= 7892 7763
= 7896 7767
imp 14623 14624
imp 565 14625
= 7906 614
imp 7903 14627
imp 565 14628
all 14629
= 5398 8
= 10771 235
imp 14631 14632
imp 619 14633
all 14634
all 14635
+ 1958 654
= 14637 235
imp 14336 14638
imp 619 14639
all 14640
all 14641
all 14642
spec 670 7882 683
spec 14643 7752 14644
spec 14636 54 14645
spec 14630 7752 14646
spec 14626 8 14647
mp 565 14648 689
= 7937 7762
= 7940 7815
imp 14650 14651
imp 924 14652
= 7948 614
imp 7946 14654
imp 924 14655
all 14656
= 2809 8
= 10803 235
imp 14658 14659
imp 937 14660
all 14661
all 14662
spec 14379 7751 14380
spec 14663 54 14664
spec 14657 7751 14665
spec 14653 20 14666
mp 924 14667 980
spec 2840 101 2853
mp 1352 14669 1391
mp 1352 14670 1391
mp 7931 14668 14671
mp 7884 14649 14672
mp 14583 14622 14673
= 20 14580
= 8 14579
+ 550 14584
= 20 14677
+ 14677 0
= 447 14679
imp 403 14680
imp 14678 14681
spec 2874 14579 2882
spec 14682 14580 14683
= 0 14677
= 14677 0
+ 1 7977
+ 1 14584
= 14688 5
= 14584 0
+ 20 7891
= 14691 28
refl 7993
law 14693
subst 14692 7882 1 14429 14694
= 14584 14433
refl 7977
law 14697
subst 14696 526 8 2903 14698
subst 14690 7993 2893 14695 14699
subst 14690 2893 8 2895 14700
refl 14687
law 14702
subst 14689 7977 8 14701 14703
+ 0 14584
= 14677 14705
refl 14579
law 14707
subst 14706 51 1 2914 14708
subst 14686 14687 2887 14704 14709
subst 14686 2887 8 2888 14710
subst 14685 14579 8 14711 14708
mp 14676 14684 14712
+ 550 14585
= 0 14714
= 14714 0
+ 1 8027
+ 1 14585
= 14718 5
= 14585 0
+ 1 7763
= 14721 5
= 7763 0
+ 101 7762
= 14724 102
refl 8035
law 14726
subst 14725 7751 1 14419 14727
= 7763 14423
refl 7752
law 14730
subst 14729 527 20 2945 14731
subst 14723 8035 2935 14728 14732
subst 14723 2935 20 2937 14733
refl 8031
law 14735
subst 14722 7752 20 14734 14736
+ 0 7763
= 14585 14738
refl 8027
law 14740
subst 14739 550 1 2431 14741
subst 14720 8031 2925 14737 14742
subst 14720 2925 20 2926 14743
refl 14717
law 14745
subst 14719 8027 20 14744 14746
+ 0 14585
= 14714 14748
refl 14580
law 14750
subst 14749 51 1 2914 14751
subst 14716 14717 2925 14747 14752
subst 14716 2925 20 2926 14753
subst 14715 14580 20 14754 14751
mp 14675 14713 14755
subst 2624 14581 14453 14674 14756
mp 14570 14578 14757
spec 2978 7852 2980
= 54 7750
spec 2984 7750 2990
= 54 7606
spec 2994 7606 3000
spec 3004 54 3010
mp 3032 14764 3043
mp 14762 14763 14765
mp 14760 14761 14766
mp 7853 14759 14767
mp 14569 14758 14768
subst 2332 14455 14266 14568 14769
mp 14392 14451 14770
subst 2021 14267 14136 14391 14771
mp 14255 14263 14772
+ 550 14142
= 0 14774
= 14774 0
+ 1 8164
+ 1 14142
= 14778 5
= 14142 0
+ 1 8080
= 14781 5
= 8080 0
+ 1 8079
= 14784 5
= 8079 0
= 8079 2
refl 8070
law 14788
subst 14787 528 101 3164 14789
subst 14786 3154 101 3156 14790
refl 8172
law 14792
subst 14785 8070 101 14791 14793
+ 0 8079
= 8080 14795
refl 8071
law 14797
subst 14796 217 1 2420 14798
subst 14783 8172 2306 14794 14799
subst 14783 2306 101 3141 14800
refl 8168
law 14802
subst 14782 8071 101 14801 14803
+ 0 8080
= 14142 14805
refl 8164
law 14807
subst 14806 550 1 2431 14808
subst 14780 8168 2306 14804 14809
subst 14780 2306 101 3141 14810
refl 14777
law 14812
subst 14779 8164 101 14811 14813
+ 0 14142
= 14774 14815
refl 14137
law 14817
subst 14816 51 1 2914 14818
subst 14776 14777 2306 14814 14819
subst 14776 2306 101 3141 14820
subst 14775 14137 101 14821 14818
mp 14254 14773 14822
subst 13100 14138 14134 14253 14823
refl 9577
law 14825
subst 14135 9577 14134 14824 14826
+ 55 8815
+ 14828 14453
+ 8815 14452
= 14830 14133
+ 217 7624
+ 14832 14458
= 14833 14144
+ 55 14832
+ 14835 14462
= 14836 14149
imp 14834 14837
imp 565 14838
+ 551 7637
+ 14840 10318
= 14841 8
+ 55 14840
+ 14843 14470
= 14844 614
imp 14842 14845
imp 565 14846
all 14847
+ 556 4622
= 14849 8
+ 55 556
+ 14851 10442
= 14852 235
imp 14850 14853
imp 619 14854
all 14855
all 14856
+ 576 101
= 14858 8
+ 55 576
+ 14860 654
= 14861 235
imp 14859 14862
imp 619 14863
all 14864
all 14865
all 14866
spec 670 8815 683
spec 14867 14452 14868
spec 14857 54 14869
spec 14848 14133 14870
spec 14839 0 14871
mp 565 14872 689
+ 7609 7752
= 14874 8339
+ 7624 7763
= 14876 8347
+ 7628 7767
= 14878 8350
imp 14877 14879
imp 924 14880
+ 7637 7775
= 14882 8
+ 7641 7779
= 14884 614
imp 14883 14885
imp 924 14886
all 14887
+ 555 1038
= 14889 8
+ 8715 10487
= 14891 235
imp 14890 14892
imp 937 14893
all 14894
all 14895
+ 575 101
= 14897 8
+ 834 945
= 14899 235
imp 14898 14900
imp 937 14901
all 14902
all 14903
all 14904
spec 961 7609 974
spec 14905 7752 14906
spec 14896 54 14907
spec 14888 8339 14908
spec 14881 8 14909
mp 924 14910 980
+ 7608 7751
= 14912 7608
+ 7623 7762
= 14914 7623
+ 7678 7815
= 14916 8376
imp 14915 14917
imp 924 14918
+ 7636 7774
= 14920 8
+ 7687 7824
= 14922 614
imp 14921 14923
imp 924 14924
all 14925
= 4526 8
+ 8758 10529
= 14928 235
imp 14927 14929
imp 937 14930
all 14931
all 14932
+ 574 101
= 14934 8
+ 880 945
= 14936 235
imp 14935 14937
imp 937 14938
all 14939
all 14940
all 14941
spec 961 7608 974
spec 14942 7751 14943
spec 14933 54 14944
spec 14926 7608 14945
spec 14919 20 14946
mp 924 14947 980
spec 4568 101 4588
mp 565 14949 689
mp 565 14950 689
mp 14913 14948 14951
mp 14875 14911 14952
mp 14831 14873 14953
= 14124 14828
+ 526 14832
= 14077 14956
+ 14956 0
= 14131 14958
imp 2624 14959
imp 14957 14960
= 14093 8
= 471 0
+ 14093 471
= 14964 11
imp 14963 14965
imp 14962 14966
all 14967
= 14111 8
+ 14111 20
= 14970 11
imp 205 14971
imp 14969 14972
all 14973
all 14974
spec 212 14124 406
spec 14975 309 14976
spec 14968 14828 14977
spec 14961 14453 14978
= 14077 0
+ 54 102
+ 54 8541
= 14982 0
+ 55 8164
+ 14454 14984
+ 7852 8164
= 14986 8815
+ 14459 14142
= 14988 14832
+ 55 14142
+ 14463 14990
= 14991 14835
imp 14989 14992
imp 924 14993
+ 9664 10995
= 14995 8
+ 55 10995
+ 14471 14997
= 14998 614
imp 14996 14999
imp 924 15000
all 15001
= 3454 8
+ 55 3304
+ 10137 15004
= 15005 235
imp 15003 15006
imp 937 15007
all 15008
all 15009
+ 1751 101
= 15011 8
+ 1916 945
= 15013 235
imp 15012 15014
imp 937 15015
all 15016
all 15017
all 15018
spec 961 7852 974
spec 15019 8164 15020
spec 15010 54 15021
spec 15002 8815 15022
spec 14994 0 15023
mp 924 15024 980
= 8081 7624
= 8084 7628
imp 15026 15027
imp 1352 15028
= 8094 1359
imp 8092 15030
imp 1352 15031
all 15032
= 3485 8
+ 7788 8437
= 15035 235
imp 15034 15036
imp 1364 15037
all 15038
all 15039
+ 1047 101
= 15041 8
+ 1957 654
= 15043 235
imp 15042 15044
imp 1364 15045
all 15046
all 15047
all 15048
spec 1384 7750 1385
spec 15049 8071 15050
spec 15040 1 15051
spec 15033 7609 15052
spec 15029 8 15053
mp 1352 15054 1391
= 8125 7678
imp 14217 15056
imp 1352 15057
= 8133 1359
imp 8131 15059
imp 1352 15060
all 15061
+ 7831 8476
= 15063 235
imp 14227 15064
imp 1364 15065
all 15066
all 15067
+ 1312 654
= 15069 235
imp 14234 15070
imp 1364 15071
all 15072
all 15073
all 15074
spec 1384 7606 1385
spec 15075 8070 15076
spec 15068 1 15077
spec 15062 7608 15078
spec 15058 20 15079
mp 1352 15080 1391
mp 8116 15081 14250
mp 8073 15055 15082
mp 14987 15025 15083
= 102 14984
+ 550 14459
= 54 15086
= 8541 0
+ 15086 0
= 14982 15089
imp 15088 15090
imp 15087 15091
= 8505 0
+ 54 8505
= 15094 11
imp 15093 15095
imp 3588 15096
all 15097
spec 3600 102 3601
spec 15098 14454 15099
spec 15092 14984 15100
mp 14569 15101 14768
+ 14137 14265
+ 8164 14264
= 15104 8164
+ 14142 14270
= 15106 14142
+ 14147 14273
= 15108 14990
imp 15107 15109
imp 924 15110
+ 10995 11259
= 15112 8
+ 14155 14281
= 15114 614
imp 15113 15115
imp 924 15116
all 15117
+ 3304 1432
= 15119 8
+ 11084 11878
= 15121 235
imp 15120 15122
imp 937 15123
all 15124
all 15125
+ 3314 101
= 15127 8
+ 3458 945
= 15129 235
imp 15128 15130
imp 937 15131
all 15132
all 15133
all 15134
spec 961 8164 974
spec 15135 14264 15136
spec 15126 54 15137
spec 15118 8164 15138
spec 15111 0 15139
mp 924 15140 980
+ 8071 7882
= 15142 8071
+ 8080 7891
= 15144 8080
+ 8083 8225
= 15146 8083
imp 15145 15147
imp 1352 15148
+ 8090 7901
= 15150 8
+ 8093 8236
= 15152 1359
imp 15151 15153
imp 1352 15154
all 15155
+ 3303 1431
= 15157 8
+ 8437 11362
= 15159 235
imp 15158 15160
imp 1364 15161
all 15162
all 15163
+ 3313 101
= 15165 8
+ 3489 654
= 15167 235
imp 15166 15168
imp 1364 15169
all 15170
all 15171
all 15172
spec 1384 8071 1385
spec 15173 7882 15174
spec 15164 1 15175
spec 15156 8071 15176
spec 15149 8 15177
mp 1352 15178 1391
+ 8070 7751
= 15180 8070
+ 8079 7762
= 15182 8079
+ 8124 7939
= 15184 8124
imp 15183 15185
imp 1352 15186
+ 8089 7774
= 15188 8
+ 8132 7947
= 15190 1359
imp 15189 15191
imp 1352 15192
all 15193
+ 3302 1037
= 15195 8
+ 8476 7956
= 15197 235
imp 15196 15198
imp 1364 15199
all 15200
all 15201
+ 3312 101
= 15203 8
+ 3528 654
= 15205 235
imp 15204 15206
imp 1364 15207
all 15208
all 15209
all 15210
spec 1384 8070 1385
spec 15211 7751 15212
spec 15202 1 15213
spec 15194 8070 15214
spec 15187 20 15215
mp 1352 15216 1391
+ 3555 1353
= 15218 3555
imp 1352 15219
imp 565 15220
= 15218 614
imp 2841 15222
imp 565 15223
all 15224
= 15218 235
imp 2841 15226
imp 619 15227
all 15228
all 15229
spec 5900 1 5901
spec 15230 54 15231
spec 15225 1 15232
spec 15221 101 15233
mp 565 15234 689
mp 1352 15235 1391
mp 15181 15217 15236
mp 15143 15179 15237
mp 15105 15141 15238
= 116 14774
+ 14774 0
= 8541 15241
imp 93 15242
imp 15240 15243
spec 5479 0 5480
spec 8509 14137 15245
spec 15244 14265 15246
mp 14254 15247 14822
mp 14393 15248 14450
subst 15088 15103 14984 15239 15249
mp 15085 15102 15250
subst 14983 14985 14828 15084 15251
spec 215 102 406
subst 14980 14981 14828 15252 15253
mp 14955 14979 15254
mp 14570 15255 14757
subst 14132 14829 14134 14954 15256
subst 14132 14134 9577 14827 15257
mp 14129 14130 15258
intro 15259
mp 14092 14127 15260
= 14099 6397
imp 15262 83
all 15263
imp 15264 83
imp 6338 15265
imp 6392 15266
spec 6417 101 6434
spec 15267 0 15268
mp 6387 15269 6444
mp 398 15270 406
mp 14088 15261 15271
mp 14082 14083 15272
intro 15273
intro 15274
gen 15275
gen 15276
gen 15277
gen 15278
spec 14076 263 15279
spec 14071 8 15280
spec 14062 20 15281
spec 14054 250 15282
mp 264 15283 406
mp 14047 15284 406
intro 15285
= 14029 226
imp 15287 83
all 15288
imp 15289 83
* 226 8
= 14048 15291
imp 15292 83
all 15293
imp 15294 83
imp 13974 15295
imp 15290 15296
+ 319 0
= 15298 322
imp 15299 83
all 15300
imp 15301 83
* 319 20
+ 15303 0
* 322 8
= 15304 15305
imp 15306 83
all 15307
imp 15308 83
imp 97 15309
imp 15302 15310
all 15311
+ 354 0
= 15313 101
imp 15314 83
all 15315
imp 15316 83
* 354 20
+ 15318 0
= 15319 137
imp 15320 83
all 15321
imp 15322 83
imp 97 15323
imp 15317 15324
all 15325
all 15326
spec 146 262 406
spec 15327 228 15328
spec 15312 246 15329
spec 15297 246 15330
mp 14027 15331 406
mp 13965 15332 14017
mp 14047 15286 15333
intro 15334
mp 14028 14041 15335
mp 272 14023 15336
intro 15337
+ 248 8
= 15339 225
+ 247 20
= 15341 224
+ 226 54
= 15343 263
+ 0 224
+ 15345 54
= 15346 286
* 262 225
+ 15348 101
= 15349 0
* 262 116
+ 15351 20
= 15352 224
+ 15348 15351
= 15354 14043
+ 14043 284
= 15356 286
imp 15355 15357
imp 15353 15358
imp 15350 15359
imp 15347 15360
+ 16 54
= 15362 302
* 268 224
+ 15364 116
= 15365 0
* 268 225
+ 15367 101
= 15368 8
+ 15364 15367
* 226 268
= 15370 15371
+ 228 54
+ 15371 15373
= 15374 302
imp 15372 15375
imp 15369 15376
imp 15366 15377
imp 15363 15378
all 15379
= 15362 20
* 301 246
+ 15382 225
= 15383 0
* 301 224
+ 15385 116
= 15386 8
+ 15382 15385
* 322 301
= 15388 15389
+ 265 54
+ 15389 15391
= 15392 20
imp 15390 15393
imp 15387 15394
imp 15384 15395
imp 15381 15396
all 15397
all 15398
+ 101 224
= 15400 0
* 319 246
+ 15402 225
= 15403 8
+ 101 15402
* 337 319
= 15405 15406
+ 15406 15343
= 15408 20
imp 15407 15409
imp 15404 15410
imp 15401 15411
imp 15381 15412
all 15413
all 15414
all 15415
* 354 262
+ 15417 224
= 15418 8
+ 101 15417
* 9500 354
= 15420 15421
+ 116 224
+ 15423 54
+ 15421 15424
= 15425 20
imp 15422 15426
imp 15419 15427
imp 14963 15428
imp 15381 15429
all 15430
all 15431
all 15432
all 15433
+ 225 246
= 15435 8
+ 101 225
+ 301 268
* 15438 9529
= 15437 15439
+ 116 246
+ 15441 54
+ 15439 15442
= 15443 20
imp 15440 15444
imp 15436 15445
imp 14963 15446
imp 15381 15447
all 15448
all 15449
all 15450
all 15451
all 15452
+ 319 301
v n14
* 15454 15455
= 15437 15456
+ 15456 15424
= 15458 20
imp 15457 15459
imp 10622 15460
imp 14963 15461
imp 15381 15462
all 15463
all 15464
all 15465
all 15466
all 15467
all 15468
= 15437 246
+ 246 15424
= 15471 20
imp 15470 15472
imp 10622 15473
imp 14963 15474
imp 15381 15475
all 15476
all 15477
all 15478
all 15479
all 15480
all 15481
all 15482
+ 15435 54
+ 262 15484
= 102 15485
imp 15486 83
all 15487
imp 15488 83
+ 15485 0
= 15490 101
imp 15491 83
all 15492
imp 15493 83
+ 224 262
+ 15495 54
+ 268 15496
+ 15497 0
= 15498 8
imp 15499 83
all 15500
imp 15501 83
= 11 15497
imp 15503 83
all 15504
imp 15505 83
= 15485 0
imp 15506 15507
imp 15502 15508
spec 191 15471 406
spec 15509 20 15510
= 6481 15485
imp 15512 83
all 15513
imp 15514 83
imp 15515 83
spec 6494 15471 6495
+ 124 20
+ 15518 15423
+ 15519 15485
s 15520
+ 15521 0
= 15522 15520
imp 15523 83
all 15524
imp 15525 83
+ 29 15437
+ 15527 15471
spec 161 15528 406
+ 310 1013
+ 15530 10000
+ 15531 262
+ 15532 6480
+ 15533 0
= 15534 15520
imp 15535 83
all 15536
imp 15537 83
= 15522 15533
imp 15539 83
all 15540
imp 15541 83
+ 122 101
+ 15543 15435
+ 15544 15497
s 15545
+ 15546 0
+ 448 6238
+ 15548 13777
+ 15549 268
+ 15550 6487
= 15547 15551
imp 15552 83
all 15553
imp 15554 83
+ 15551 0
= 15556 8
imp 15557 83
all 15558
imp 15559 83
= 15547 8
imp 15561 83
all 15562
imp 15563 83
imp 15560 15564
imp 15555 15565
+ 225 101
+ 15567 116
+ 15568 15495
+ 246 268
+ 15570 54
+ 301 15571
+ 15569 15572
s 15573
+ 15574 0
= 15575 20
imp 15576 83
all 15577
imp 15578 83
= 15575 8
imp 15580 83
all 15581
imp 15582 83
imp 97 15583
imp 15579 15584
all 15585
+ 15362 471
+ 15587 6238
+ 15588 246
+ 15589 148
s 15528
spec 114 15591 406
spec 15586 15590 15592
spec 15566 15528 15593
+ 15591 1
= 15595 15590
spec 15540 1 406
+ 15521 1
= 15598 0
+ 55 4025
= 0 15533
= 15533 0
+ 217 4065
+ 526 15603
+ 55 15604
+ 527 2461
+ 550 15606
+ 51 15607
+ 15605 15608
+ 15604 15607
= 15610 4025
+ 551 4077
+ 527 15612
+ 528 2473
+ 217 15614
+ 15613 15615
+ 527 3730
= 15616 15617
+ 55 15613
+ 51 15615
+ 15619 15620
+ 55 15617
= 15621 15622
imp 15618 15623
imp 565 15624
+ 552 4090
+ 528 15626
+ 529 2486
+ 551 15628
+ 15627 15629
= 15630 8
+ 55 15627
+ 51 15629
+ 15632 15633
= 15634 614
imp 15631 15635
imp 565 15636
all 15637
+ 531 4345
+ 553 15639
+ 529 15640
+ 530 3354
+ 552 15642
+ 15641 15643
= 15644 8
+ 55 15641
+ 51 15643
+ 15646 15647
= 15648 235
imp 15645 15649
imp 619 15650
all 15651
all 15652
* 54 319
+ 15654 54
+ 3756 15655
+ 627 15656
+ 602 15657
+ 573 15658
+ 542 15659
+ 530 15660
+ 15661 101
= 15662 8
+ 55 15661
+ 15664 654
= 15665 235
imp 15663 15666
imp 619 15667
all 15668
all 15669
all 15670
spec 670 15604 683
spec 15671 15607 15672
spec 15653 54 15673
spec 15638 4025 15674
spec 15625 0 15675
mp 565 15676 689
+ 15603 15606
= 15678 586
+ 15612 15614
= 15680 3730
+ 55 15612
+ 51 15614
+ 15682 15683
= 15684 3733
imp 15681 15685
imp 565 15686
+ 15626 15628
= 15688 8
+ 55 15626
+ 51 15628
+ 15690 15691
= 15692 614
imp 15689 15693
imp 565 15694
all 15695
+ 15640 15642
= 15697 8
+ 55 15640
+ 51 15642
+ 15699 15700
= 15701 235
imp 15698 15702
imp 619 15703
all 15704
all 15705
+ 15660 101
= 15707 8
+ 55 15660
+ 15709 654
= 15710 235
imp 15708 15711
imp 619 15712
all 15713
all 15714
all 15715
spec 670 15603 683
spec 15716 15606 15717
spec 15706 54 15718
spec 15696 586 15719
spec 15687 8 15720
mp 565 15721 689
+ 4065 2461
= 15723 585
+ 4077 2473
= 15725 3729
+ 51 4077
+ 55 2473
+ 15727 15728
= 15729 3789
imp 15726 15730
imp 924 15731
+ 4090 2486
= 15733 8
+ 51 4090
+ 55 2486
+ 15735 15736
= 15737 614
imp 15734 15738
imp 924 15739
all 15740
+ 15639 3354
= 15742 8
+ 51 15639
+ 55 3354
+ 15744 15745
= 15746 235
imp 15743 15747
imp 937 15748
all 15749
all 15750
+ 15659 101
= 15752 8
+ 51 15659
+ 15754 945
= 15755 235
imp 15753 15756
imp 937 15757
all 15758
all 15759
all 15760
spec 961 4065 974
spec 15761 2461 15762
spec 15751 54 15763
spec 15741 585 15764
spec 15732 20 15765
mp 924 15766 980
= 6637 3728
+ 4164 2568
= 15769 3830
imp 15768 15770
imp 565 15771
+ 4172 2575
= 15773 614
imp 6645 15774
imp 565 15775
all 15776
+ 4345 1803
= 15778 8
+ 55 4345
+ 15780 3440
= 15781 235
imp 15779 15782
imp 619 15783
all 15784
all 15785
+ 15658 101
= 15787 8
+ 55 15658
+ 15789 654
= 15790 235
imp 15788 15791
imp 619 15792
all 15793
all 15794
all 15795
spec 670 4064 683
spec 15796 1752 15797
spec 15786 54 15798
spec 15777 584 15799
spec 15772 101 15800
mp 565 15801 689
= 6665 3727
= 6667 3871
imp 15803 15804
imp 565 15805
= 6674 614
imp 6673 15807
imp 565 15808
all 15809
+ 4344 1802
= 15811 8
+ 4473 1943
= 15813 235
imp 15812 15814
imp 619 15815
all 15816
all 15817
+ 15657 101
= 15819 8
+ 55 15657
+ 15821 654
= 15822 235
imp 15820 15823
imp 619 15824
all 15825
all 15826
all 15827
spec 670 4063 683
spec 15828 1751 15829
spec 15818 54 15830
spec 15810 583 15831
spec 15806 116 15832
mp 565 15833 689
= 6693 3726
= 6695 3912
imp 15835 15836
imp 565 15837
= 6702 614
imp 6701 15839
imp 565 15840
all 15841
+ 4343 1107
= 15843 8
+ 4512 1978
= 15845 235
imp 15844 15846
imp 619 15847
all 15848
all 15849
+ 15656 101
= 15851 8
+ 55 15656
+ 15853 654
= 15854 235
imp 15852 15855
imp 619 15856
all 15857
all 15858
all 15859
spec 670 4062 683
spec 15860 1047 15861
spec 15850 54 15862
spec 15842 582 15863
spec 15838 225 15864
mp 565 15865 689
= 6721 3725
= 6723 3953
imp 15867 15868
imp 565 15869
= 6730 614
imp 6729 15871
imp 565 15872
all 15873
+ 4342 645
= 15875 8
+ 4551 1337
= 15877 235
imp 15876 15878
imp 619 15879
all 15880
all 15881
+ 15655 101
= 15883 8
+ 55 15655
+ 15885 654
= 15886 235
imp 15884 15887
imp 619 15888
all 15889
all 15890
all 15891
spec 670 574 683
spec 15892 567 15893
spec 15882 54 15894
spec 15874 581 15895
spec 15870 224 15896
mp 565 15897 689
spec 6744 246 6756
mp 565 15899 689
mp 922 15900 990
mp 6716 15898 15901
mp 6688 15866 15902
mp 6660 15834 15903
mp 6632 15802 15904
mp 15724 15767 15905
mp 15679 15722 15906
mp 15611 15677 15907
= 148 15608
= 15589 15605
+ 526 15613
= 15532 15911
+ 15911 0
= 15533 15913
imp 6767 15914
imp 15912 15915
= 15550 8
= 15551 11
imp 6771 15918
imp 15917 15919
all 15920
+ 472 10000
+ 262 268
+ 15922 15923
+ 15924 301
= 15925 8
+ 15925 20
= 15927 11
imp 205 15928
imp 15926 15929
all 15930
all 15931
spec 212 15589 406
spec 15932 148 15933
spec 15921 15605 15934
spec 15916 15608 15935
= 15532 0
+ 217 571
+ 526 15938
+ 55 15939
+ 51 3606
+ 15940 15941
+ 15939 3606
= 15943 15604
+ 551 600
+ 527 15945
+ 217 3330
+ 15946 15947
= 15948 15613
+ 55 15946
+ 51 15947
+ 15950 15951
= 15952 15619
imp 15949 15953
imp 565 15954
+ 552 625
+ 528 15956
+ 551 3344
+ 15957 15958
= 15959 8
+ 55 15957
+ 51 15958
+ 15961 15962
= 15963 614
imp 15960 15964
imp 565 15965
all 15966
+ 553 649
+ 529 15968
+ 553 5665
+ 552 15970
+ 15969 15971
= 15972 8
+ 55 15969
+ 51 15971
+ 15974 15975
= 15976 235
imp 15973 15977
imp 619 15978
all 15979
all 15980
* 1 319
+ 15982 54
+ 3756 15983
+ 627 15984
+ 602 15985
+ 573 15986
+ 542 15987
+ 530 15988
+ 15989 101
= 15990 8
+ 55 15989
+ 15992 654
= 15993 235
imp 15991 15994
imp 619 15995
all 15996
all 15997
all 15998
spec 670 15939 683
spec 15999 3606 16000
spec 15981 54 16001
spec 15967 15604 16002
spec 15955 0 16003
mp 565 16004 689
+ 15938 3317
= 16006 15603
+ 15945 3330
= 16008 15612
+ 55 15945
+ 16010 3333
= 16011 15682
imp 16009 16012
imp 565 16013
+ 15956 3344
= 16015 8
+ 55 15956
+ 16017 3347
= 16018 614
imp 16016 16019
imp 565 16020
all 16021
+ 15968 15970
= 16023 8
+ 55 15968
+ 51 15970
+ 16025 16026
= 16027 235
imp 16024 16028
imp 619 16029
all 16030
all 16031
+ 15988 101
= 16033 8
+ 55 15988
+ 16035 654
= 16036 235
imp 16034 16037
imp 619 16038
all 16039
all 16040
all 16041
spec 670 15938 683
spec 16042 3317 16043
spec 16032 54 16044
spec 16022 15603 16045
spec 16014 8 16046
mp 565 16047 689
= 7018 4077
+ 51 600
+ 16050 3383
= 16051 15727
imp 16049 16052
imp 1352 16053
+ 51 625
+ 16055 3391
= 16056 1359
imp 7026 16057
imp 1352 16058
all 16059
+ 649 5665
= 16061 8
+ 51 649
+ 51 5665
+ 16063 16064
= 16065 235
imp 16062 16066
imp 1364 16067
all 16068
all 16069
+ 15987 101
= 16071 8
+ 51 15987
+ 16073 654
= 16074 235
imp 16072 16075
imp 1364 16076
all 16077
all 16078
all 16079
spec 1384 571 1385
spec 16080 3316 16081
spec 16070 1 16082
spec 16060 4065 16083
spec 16054 20 16084
mp 1352 16085 1391
= 7046 4076
= 7048 4164
imp 16087 16088
imp 565 16089
= 7055 614
imp 7054 16091
imp 565 16092
all 16093
+ 648 5664
= 16095 8
+ 769 5750
= 16097 235
imp 16096 16098
imp 619 16099
all 16100
all 16101
+ 15986 101
= 16103 8
+ 55 15986
+ 16105 654
= 16106 235
imp 16104 16107
imp 619 16108
all 16109
all 16110
all 16111
spec 670 570 683
spec 16112 3315 16113
spec 16102 54 16114
spec 16094 4064 16115
spec 16090 101 16116
mp 565 16117 689
= 7074 4075
= 7076 4203
imp 16119 16120
imp 565 16121
= 7083 614
imp 7082 16123
imp 565 16124
all 16125
+ 647 5663
= 16127 8
+ 815 5789
= 16129 235
imp 16128 16130
imp 619 16131
all 16132
all 16133
+ 15985 101
= 16135 8
+ 55 15985
+ 16137 654
= 16138 235
imp 16136 16139
imp 619 16140
all 16141
all 16142
all 16143
spec 670 569 683
spec 16144 3314 16145
spec 16134 54 16146
spec 16126 4063 16147
spec 16122 116 16148
mp 565 16149 689
= 7102 4074
= 7104 4242
imp 16151 16152
imp 565 16153
= 7111 614
imp 7110 16155
imp 565 16156
all 16157
+ 646 5662
= 16159 8
+ 861 5828
= 16161 235
imp 16160 16162
imp 619 16163
all 16164
all 16165
+ 15984 101
= 16167 8
+ 55 15984
+ 16169 654
= 16170 235
imp 16168 16171
imp 619 16172
all 16173
all 16174
all 16175
spec 670 568 683
spec 16176 3313 16177
spec 16166 54 16178
spec 16158 4062 16179
spec 16154 225 16180
mp 565 16181 689
= 3533 603
= 7126 4267
imp 16183 16184
imp 565 16185
= 7131 614
imp 3542 16187
imp 565 16188
all 16189
+ 645 5661
= 16191 8
+ 907 5867
= 16193 235
imp 16192 16194
imp 619 16195
all 16196
all 16197
+ 15983 101
= 16199 8
+ 55 15983
+ 16201 654
= 16202 235
imp 16200 16203
imp 619 16204
all 16205
all 16206
all 16207
spec 670 567 683
spec 16208 3312 16209
spec 16198 54 16210
spec 16190 574 16211
spec 16186 224 16212
mp 565 16213 689
spec 3559 246 3571
mp 924 16215 980
mp 565 16216 689
mp 3527 16214 16217
mp 7097 16182 16218
mp 7069 16150 16219
mp 7041 16118 16220
mp 7013 16086 16221
mp 16007 16048 16222
mp 15944 16005 16223
= 246 15941
= 15588 15940
+ 526 15946
= 15531 16227
+ 16227 0
= 15532 16229
imp 3589 16230
imp 16228 16231
= 15549 8
= 268 0
= 15550 11
imp 16234 16235
imp 16233 16236
all 16237
= 15924 8
+ 15924 20
= 16240 11
imp 205 16241
imp 16239 16242
all 16243
all 16244
spec 212 15588 406
spec 16245 246 16246
spec 16238 15940 16247
spec 16232 15941 16248
= 15531 0
+ 217 13114
+ 526 16251
+ 55 16252
+ 217 10345
+ 550 16254
+ 51 16255
+ 16253 16256
+ 16252 16255
= 16258 15939
+ 551 13123
+ 527 16260
+ 551 10360
+ 217 16262
+ 16261 16263
= 16264 15946
+ 55 16261
+ 51 16263
+ 16266 16267
= 16268 15950
imp 16265 16269
imp 565 16270
+ 552 13134
+ 528 16272
+ 552 10376
+ 551 16274
+ 16273 16275
= 16276 8
+ 55 16273
+ 51 16275
+ 16278 16279
= 16280 614
imp 16277 16281
imp 565 16282
all 16283
+ 573 1802
+ 531 16285
+ 553 16286
+ 529 16287
+ 566 4675
+ 542 16289
+ 553 16290
+ 552 16291
+ 16288 16292
= 16293 8
+ 55 16288
+ 51 16292
+ 16295 16296
= 16297 235
imp 16294 16298
imp 619 16299
all 16300
all 16301
+ 644 15983
+ 620 16303
+ 602 16304
+ 573 16305
+ 542 16306
+ 530 16307
+ 16308 101
= 16309 8
+ 55 16308
+ 16311 654
= 16312 235
imp 16310 16313
imp 619 16314
all 16315
all 16316
all 16317
spec 670 16252 683
spec 16318 16255 16319
spec 16302 54 16320
spec 16284 15939 16321
spec 16271 0 16322
mp 565 16323 689
+ 16251 16254
= 16325 15938
+ 16260 16262
= 16327 15945
+ 55 16260
+ 51 16262
+ 16329 16330
= 16331 16010
imp 16328 16332
imp 565 16333
+ 16272 16274
= 16335 8
+ 55 16272
+ 51 16274
+ 16337 16338
= 16339 614
imp 16336 16340
imp 565 16341
all 16342
+ 16287 16291
= 16344 8
+ 55 16287
+ 51 16291
+ 16346 16347
= 16348 235
imp 16345 16349
imp 619 16350
all 16351
all 16352
+ 16307 101
= 16354 8
+ 55 16307
+ 16356 654
= 16357 235
imp 16355 16358
imp 619 16359
all 16360
all 16361
all 16362
spec 670 16251 683
spec 16363 16254 16364
spec 16353 54 16365
spec 16343 15938 16366
spec 16334 8 16367
mp 565 16368 689
+ 13114 10345
= 16370 571
+ 13123 10360
= 16372 600
+ 13282 10367
= 16374 16050
imp 16373 16375
imp 1352 16376
+ 13134 10376
= 16378 8
+ 51 13134
+ 16380 10379
= 16381 1359
imp 16379 16382
imp 1352 16383
all 16384
+ 16286 16290
= 16386 8
+ 51 16286
+ 51 16290
+ 16388 16389
= 16390 235
imp 16387 16391
imp 1364 16392
all 16393
all 16394
+ 16306 101
= 16396 8
+ 51 16306
+ 16398 654
= 16399 235
imp 16397 16400
imp 1364 16401
all 16402
all 16403
all 16404
spec 1384 13114 1385
spec 16405 10345 16406
spec 16395 1 16407
spec 16385 571 16408
spec 16377 20 16409
mp 1352 16410 1391
+ 9699 10344
= 16412 570
+ 9716 10359
= 16414 599
+ 13170 10414
= 16416 750
imp 16415 16417
imp 565 16418
+ 13133 10375
= 16420 8
+ 13179 10424
= 16422 614
imp 16421 16423
imp 565 16424
all 16425
+ 16285 16289
= 16427 8
+ 55 16285
+ 51 16289
+ 16429 16430
= 16431 235
imp 16428 16432
imp 619 16433
all 16434
all 16435
+ 16305 101
= 16437 8
+ 55 16305
+ 16439 654
= 16440 235
imp 16438 16441
imp 619 16442
all 16443
all 16444
all 16445
spec 670 9699 683
spec 16446 10344 16447
spec 16436 54 16448
spec 16426 570 16449
spec 16419 101 16450
mp 565 16451 689
+ 1751 4632
= 16453 569
+ 1767 4645
= 16455 598
+ 9819 10459
= 16457 796
imp 16456 16458
imp 565 16459
+ 1784 4659
= 16461 8
+ 13211 10469
= 16463 614
imp 16462 16464
imp 565 16465
all 16466
+ 1802 4675
= 16468 8
+ 55 1802
+ 51 4675
+ 16470 16471
= 16472 235
imp 16469 16473
imp 619 16474
all 16475
all 16476
+ 16304 101
= 16478 8
+ 55 16304
+ 16480 654
= 16481 235
imp 16479 16482
imp 619 16483
all 16484
all 16485
all 16486
spec 670 1751 683
spec 16487 4632 16488
spec 16477 54 16489
spec 16467 569 16490
spec 16460 116 16491
mp 565 16492 689
= 1273 597
+ 1963 4835
= 16495 842
imp 16494 16496
imp 924 16497
+ 1970 4843
= 16499 614
imp 1283 16500
imp 924 16501
all 16502
+ 1107 4674
= 16504 8
+ 1978 4852
= 16506 235
imp 16505 16507
imp 937 16508
all 16509
all 16510
+ 16303 101
= 16512 8
+ 51 16303
+ 16514 945
= 16515 235
imp 16513 16516
imp 937 16517
all 16518
all 16519
all 16520
spec 961 1047 974
spec 16521 1053 16522
spec 16511 54 16523
spec 16503 568 16524
spec 16498 225 16525
mp 924 16526 980
= 1318 596
= 1322 888
imp 16528 16529
imp 924 16530
= 1331 614
imp 1328 16532
imp 924 16533
all 16534
+ 645 2066
= 16536 8
+ 1337 4889
= 16538 235
imp 16537 16539
imp 937 16540
all 16541
all 16542
+ 51 15983
+ 16544 945
= 16545 235
imp 16200 16546
imp 937 16547
all 16548
all 16549
all 16550
spec 961 567 974
spec 16551 1052 16552
spec 16543 54 16553
spec 16535 567 16554
spec 16531 224 16555
mp 924 16556 980
spec 1357 246 1389
mp 1352 16558 1391
mp 565 16559 689
mp 1311 16557 16560
mp 1266 16527 16561
mp 16454 16493 16562
mp 16413 16452 16563
mp 16371 16411 16564
mp 16326 16369 16565
mp 16259 16324 16566
= 6238 16256
= 15587 16253
+ 526 16261
= 15530 16570
= 10000 0
+ 16570 0
= 15531 16573
imp 16572 16574
imp 16571 16575
= 15548 8
= 13777 0
= 15549 11
imp 16578 16579
imp 16577 16580
all 16581
= 15922 8
+ 15922 20
= 16584 11
imp 205 16585
imp 16583 16586
all 16587
all 16588
spec 212 15587 406
spec 16589 6238 16590
spec 16582 16253 16591
spec 16576 16256 16592
= 15530 0
+ 526 2462
+ 55 16595
+ 217 13431
+ 550 16597
+ 51 16598
+ 16596 16599
+ 16595 16598
= 16601 16252
+ 527 2474
+ 551 13440
+ 217 16604
+ 16603 16605
= 16606 16261
+ 55 16603
+ 51 16605
+ 16608 16609
= 16610 16266
imp 16607 16611
imp 565 16612
+ 528 2487
+ 552 13450
+ 551 16615
+ 16614 16616
= 16617 8
+ 55 16614
+ 51 16616
+ 16619 16620
= 16621 614
imp 16618 16622
imp 565 16623
all 16624
+ 529 3355
+ 531 5264
+ 553 16627
+ 552 16628
+ 16626 16629
= 16630 8
+ 55 16626
+ 51 16629
+ 16632 16633
= 16634 235
imp 16631 16635
imp 619 16636
all 16637
all 16638
+ 595 16304
+ 566 16640
+ 542 16641
+ 530 16642
+ 16643 101
= 16644 8
+ 55 16643
+ 16646 654
= 16647 235
imp 16645 16648
imp 619 16649
all 16650
all 16651
all 16652
spec 670 16595 683
spec 16653 16598 16654
spec 16639 54 16655
spec 16625 16252 16656
spec 16613 0 16657
mp 565 16658 689
+ 2462 16597
= 16660 16251
+ 2474 16604
= 16662 16260
+ 55 2474
+ 51 16604
+ 16664 16665
= 16666 16329
imp 16663 16667
imp 565 16668
+ 2487 16615
= 16670 8
+ 55 2487
+ 51 16615
+ 16672 16673
= 16674 614
imp 16671 16675
imp 565 16676
all 16677
+ 3355 16628
= 16679 8
+ 55 3355
+ 51 16628
+ 16681 16682
= 16683 235
imp 16680 16684
imp 619 16685
all 16686
all 16687
+ 16642 101
= 16689 8
+ 55 16642
+ 16691 654
= 16692 235
imp 16690 16693
imp 619 16694
all 16695
all 16696
all 16697
spec 670 2462 683
spec 16698 16597 16699
spec 16688 54 16700
spec 16678 16251 16701
spec 16669 8 16702
mp 565 16703 689
+ 2461 13431
= 16705 13114
+ 2473 13440
= 16707 13123
+ 2529 13443
= 16709 13282
imp 16708 16710
imp 1352 16711
+ 2486 13450
= 16713 8
+ 2538 13453
= 16715 1359
imp 16714 16716
imp 1352 16717
all 16718
+ 3354 16627
= 16720 8
+ 51 16627
+ 3400 16722
= 16723 235
imp 16721 16724
imp 1364 16725
all 16726
all 16727
+ 16641 101
= 16729 8
+ 51 16641
+ 16731 654
= 16732 235
imp 16730 16733
imp 1364 16734
all 16735
all 16736
all 16737
spec 1384 2461 1385
spec 16738 13431 16739
spec 16728 1 16740
spec 16719 13114 16741
spec 16712 20 16742
mp 1352 16743 1391
= 11850 9699
= 11857 9716
+ 2568 13486
= 16747 13170
imp 16746 16748
imp 924 16749
+ 1785 1478
= 16751 8
+ 2575 13495
= 16753 614
imp 16752 16754
imp 924 16755
all 16756
+ 1803 5264
= 16758 8
+ 55 5264
+ 3440 16760
= 16761 235
imp 16759 16762
imp 937 16763
all 16764
all 16765
+ 16640 101
= 16767 8
+ 51 16640
+ 16769 945
= 16770 235
imp 16768 16771
imp 937 16772
all 16773
all 16774
all 16775
spec 961 1752 974
spec 16776 1445 16777
spec 16766 54 16778
spec 16757 9699 16779
spec 16750 101 16780
mp 924 16781 980
= 6874 1767
= 11888 9819
imp 16783 16784
imp 924 16785
+ 1933 1622
= 16787 614
imp 6882 16788
imp 924 16789
all 16790
+ 1802 2068
= 16792 8
+ 1943 5384
= 16794 235
imp 16793 16795
imp 937 16796
all 16797
all 16798
+ 51 16304
+ 16800 945
= 16801 235
imp 16479 16802
imp 937 16803
all 16804
all 16805
all 16806
spec 961 1751 974
spec 16807 1444 16808
spec 16799 54 16809
spec 16791 1751 16810
spec 16786 116 16811
mp 924 16812 980
= 1652 1066
= 6898 1963
imp 16814 16815
imp 1352 16816
= 6903 1359
imp 1661 16818
imp 1352 16819
all 16820
+ 1107 2067
= 16822 8
+ 1978 2239
= 16824 235
imp 16823 16825
imp 1364 16826
all 16827
all 16828
+ 16514 654
= 16830 235
imp 16513 16831
imp 1364 16832
all 16833
all 16834
all 16835
spec 1384 1047 1385
spec 16836 1443 16837
spec 16829 1 16838
spec 16821 1047 16839
spec 16817 225 16840
mp 1352 16841 1391
= 1680 1320
imp 16528 16843
imp 1352 16844
= 1686 1359
imp 1328 16846
imp 1352 16847
all 16848
+ 1337 2278
= 16850 235
imp 16537 16851
imp 1364 16852
all 16853
all 16854
+ 16544 654
= 16856 235
imp 16200 16857
imp 1364 16858
all 16859
all 16860
all 16861
spec 1384 567 1385
spec 16862 1052 16863
spec 16855 1 16864
spec 16849 567 16865
spec 16845 224 16866
mp 1352 16867 1391
mp 1311 16868 16560
mp 1646 16842 16869
mp 6869 16813 16870
mp 16745 16782 16871
mp 16706 16744 16872
mp 16661 16704 16873
mp 16602 16659 16874
= 471 16599
= 15362 16596
+ 526 16603
= 310 16878
+ 16878 0
= 15530 16880
imp 10639 16881
imp 16879 16882
= 448 8
= 6238 0
= 15548 11
imp 16885 16886
imp 16884 16887
all 16888
= 472 8
+ 472 20
= 16891 11
imp 205 16892
imp 16890 16893
all 16894
all 16895
spec 212 15362 406
spec 16896 471 16897
spec 16889 16596 16898
spec 16883 16599 16899
= 310 0
+ 55 2330
+ 51 3582
+ 16902 16903
+ 2330 3582
= 16905 16595
+ 527 2043
+ 217 2474
+ 16907 16908
= 16909 16603
+ 55 16907
+ 51 16908
+ 16911 16912
= 16913 16608
imp 16910 16914
imp 565 16915
+ 528 2055
+ 551 2487
+ 16917 16918
= 16919 8
+ 55 16917
+ 51 16918
+ 16921 16922
= 16923 614
imp 16920 16924
imp 565 16925
all 16926
+ 529 2071
+ 552 3355
+ 16928 16929
= 16930 8
+ 55 16928
+ 51 16929
+ 16932 16933
= 16934 235
imp 16931 16935
imp 619 16936
all 16937
all 16938
+ 15982 1
+ 644 16940
+ 620 16941
+ 595 16942
+ 566 16943
+ 542 16944
+ 530 16945
+ 16946 101
= 16947 8
+ 55 16946
+ 16949 654
= 16950 235
imp 16948 16951
imp 619 16952
all 16953
all 16954
all 16955
spec 670 2330 683
spec 16956 3582 16957
spec 16939 54 16958
spec 16927 16595 16959
spec 16916 0 16960
mp 565 16961 689
+ 2032 2462
= 16963 2462
+ 2043 2474
= 16965 2474
+ 2046 2478
= 16967 16664
imp 16966 16968
imp 565 16969
+ 2055 2487
= 16971 8
+ 2058 2491
= 16973 614
imp 16972 16974
imp 565 16975
all 16976
+ 2071 3355
= 16978 8
+ 2074 3358
= 16980 235
imp 16979 16981
imp 619 16982
all 16983
all 16984
+ 16945 101
= 16986 8
+ 55 16945
+ 16988 654
= 16989 235
imp 16987 16990
imp 619 16991
all 16992
all 16993
all 16994
spec 670 2032 683
spec 16995 2462 16996
spec 16985 54 16997
spec 16977 2462 16998
spec 16970 8 16999
mp 565 17000 689
+ 2031 2461
= 17002 2461
+ 2042 2473
= 17004 2473
+ 2099 2529
= 17006 2529
imp 17005 17007
imp 1352 17008
+ 2054 2486
= 17010 8
+ 2107 2538
= 17012 1359
imp 17011 17013
imp 1352 17014
all 17015
+ 2070 3354
= 17017 8
+ 2116 3400
= 17019 235
imp 17018 17020
imp 1364 17021
all 17022
all 17023
+ 16944 101
= 17025 8
+ 51 16944
+ 17027 654
= 17028 235
imp 17026 17029
imp 1364 17030
all 17031
all 17032
all 17033
spec 1384 2031 1385
spec 17034 2461 17035
spec 17024 1 17036
spec 17016 2461 17037
spec 17009 20 17038
mp 1352 17039 1391
= 2139 1768
+ 2141 2568
= 17042 2568
imp 17041 17043
imp 1352 17044
+ 2149 2575
= 17046 1359
imp 2148 17047
imp 1352 17048
all 17049
+ 2069 1803
= 17051 8
+ 2158 3440
= 17053 235
imp 17052 17054
imp 1364 17055
all 17056
all 17057
+ 16943 101
= 17059 8
+ 51 16943
+ 17061 654
= 17062 235
imp 17060 17063
imp 1364 17064
all 17065
all 17066
all 17067
spec 1384 2030 1385
spec 17068 1752 17069
spec 17058 1 17070
spec 17050 1752 17071
spec 17045 101 17072
mp 1352 17073 1391
= 2181 1767
= 2184 1924
imp 17075 17076
imp 1352 17077
= 2192 1359
imp 2190 17079
imp 1352 17080
all 17081
+ 2068 1802
= 17083 8
+ 2200 1943
= 17085 235
imp 17084 17086
imp 1364 17087
all 17088
all 17089
+ 16942 101
= 17091 8
+ 51 16942
+ 17093 654
= 17094 235
imp 17092 17095
imp 1364 17096
all 17097
all 17098
all 17099
spec 1384 1444 1385
spec 17100 1751 17101
spec 17090 1 17102
spec 17082 1751 17103
spec 17078 116 17104
mp 1352 17105 1391
= 2222 1066
= 2224 1963
imp 17107 17108
imp 1352 17109
= 2231 1359
imp 2230 17111
imp 1352 17112
all 17113
+ 2067 1107
= 17115 8
+ 2239 1978
= 17117 235
imp 17116 17118
imp 1364 17119
all 17120
all 17121
+ 16941 101
= 17123 8
+ 51 16941
+ 17125 654
= 17126 235
imp 17124 17127
imp 1364 17128
all 17129
all 17130
all 17131
spec 1384 1443 1385
spec 17132 1047 17133
spec 17122 1 17134
spec 17114 1047 17135
spec 17110 225 17136
mp 1352 17137 1391
= 2261 596
= 2263 1320
imp 17139 17140
imp 1352 17141
= 2270 1359
imp 2269 17143
imp 1352 17144
all 17145
+ 2066 645
= 17147 8
+ 2278 1337
= 17149 235
imp 17148 17150
imp 1364 17151
all 17152
all 17153
+ 16940 101
= 17155 8
+ 51 16940
+ 17157 654
= 17158 235
imp 17156 17159
imp 1364 17160
all 17161
all 17162
all 17163
spec 1384 1052 1385
spec 17164 567 17165
spec 17154 1 17166
spec 17146 567 17167
spec 17142 224 17168
mp 1352 17169 1391
spec 2295 246 2318
mp 1352 17171 1391
mp 924 17172 980
mp 2256 17170 17173
mp 2217 17138 17174
mp 2175 17106 17175
mp 2133 17074 17176
mp 17003 17040 17177
mp 16964 17001 17178
mp 16906 16962 17179
= 54 16903
= 16 16902
+ 526 16907
= 309 17183
+ 17183 0
= 310 17185
imp 2603 17186
imp 17184 17187
= 447 8
= 448 11
imp 2603 17190
imp 17189 17191
all 17192
+ 471 20
= 17194 11
imp 205 17195
imp 2608 17196
all 17197
all 17198
spec 212 16 406
spec 17199 54 17200
spec 17193 16902 17201
spec 17188 16903 17202
+ 550 2032
+ 55 17204
+ 51 2330
+ 17205 17206
+ 17204 2330
= 17208 2330
+ 217 2043
+ 17210 16907
= 17211 16907
+ 55 17210
+ 51 16907
+ 17213 17214
= 17215 16911
imp 17212 17216
imp 565 17217
+ 551 2055
+ 17219 16917
= 17220 8
+ 55 17219
+ 51 16917
+ 17222 17223
= 17224 614
imp 17221 17225
imp 565 17226
all 17227
+ 552 2071
+ 17229 16928
= 17230 8
+ 55 17229
+ 51 16928
+ 17232 17233
= 17234 235
imp 17231 17235
imp 619 17236
all 17237
all 17238
+ 553 16945
+ 17240 101
= 17241 8
+ 55 17240
+ 17243 654
= 17244 235
imp 17242 17245
imp 619 17246
all 17247
all 17248
all 17249
spec 670 17204 683
spec 17250 2330 17251
spec 17239 54 17252
spec 17228 2330 17253
spec 17218 0 17254
mp 565 17255 689
+ 2032 2032
= 17257 2032
+ 2043 2043
= 17259 2043
+ 3734 2046
= 17261 2046
imp 17260 17262
imp 924 17263
+ 2055 2055
= 17265 8
+ 3749 2058
= 17267 614
imp 17266 17268
imp 924 17269
all 17270
+ 2071 2071
= 17272 8
+ 51 2071
+ 17274 2074
= 17275 235
imp 17273 17276
imp 937 17277
all 17278
all 17279
+ 51 16945
+ 17281 945
= 17282 235
imp 16987 17283
imp 937 17284
all 17285
all 17286
all 17287
spec 961 2032 974
spec 17288 2032 17289
spec 17280 54 17290
spec 17271 2032 17291
spec 17264 8 17292
mp 924 17293 980
+ 2031 2031
= 17295 2031
+ 2042 2042
= 17297 2042
+ 2099 2099
= 17299 2099
imp 17298 17300
imp 1352 17301
+ 2054 2054
= 17303 8
+ 2107 2107
= 17305 1359
imp 17304 17306
imp 1352 17307
all 17308
+ 2070 2070
= 17310 8
+ 2116 2116
= 17312 235
imp 17311 17313
imp 1364 17314
all 17315
all 17316
spec 17034 2031 17035
spec 17317 1 17318
spec 17309 2031 17319
spec 17302 20 17320
mp 1352 17321 1391
= 2733 2041
+ 2141 2141
= 17324 2141
imp 17323 17325
imp 1352 17326
+ 2149 2149
= 17328 1359
imp 2741 17329
imp 1352 17330
all 17331
+ 2069 2069
= 17333 8
+ 2158 2158
= 17335 235
imp 17334 17336
imp 1364 17337
all 17338
all 17339
spec 17068 2030 17069
spec 17340 1 17341
spec 17332 2030 17342
spec 17327 101 17343
mp 1352 17344 1391
= 2761 1460
= 2763 2183
imp 17346 17347
imp 1352 17348
= 2770 1359
imp 2769 17350
imp 1352 17351
all 17352
+ 2068 2068
= 17354 8
+ 2200 2200
= 17356 235
imp 17355 17357
imp 1364 17358
all 17359
all 17360
spec 17100 1444 17101
spec 17361 1 17362
spec 17353 1444 17363
spec 17349 116 17364
mp 1352 17365 1391
= 2789 1459
= 2791 1654
imp 17367 17368
imp 1352 17369
= 2798 1359
imp 2797 17371
imp 1352 17372
all 17373
+ 2067 2067
= 17375 8
+ 2239 2239
= 17377 235
imp 17376 17378
imp 1364 17379
all 17380
all 17381
spec 17132 1443 17133
spec 17382 1 17383
spec 17374 1443 17384
spec 17370 225 17385
mp 1352 17386 1391
= 2817 1071
= 2819 1679
imp 17388 17389
imp 1352 17390
= 2826 1359
imp 2825 17392
imp 1352 17393
all 17394
+ 2066 2066
= 17396 8
+ 2278 2278
= 17398 235
imp 17397 17399
imp 1364 17400
all 17401
all 17402
spec 17164 1052 17165
spec 17403 1 17404
spec 17395 1052 17405
spec 17391 224 17406
mp 1352 17407 1391
spec 2840 246 2853
mp 1352 17409 1391
mp 1352 17410 1391
mp 2812 17408 17411
mp 2784 17387 17412
mp 2756 17366 17413
mp 2728 17345 17414
mp 17296 17322 17415
mp 17258 17294 17416
mp 17209 17256 17417
= 8 17206
= 0 17205
+ 526 17210
= 8 17421
+ 17421 0
= 309 17423
imp 205 17424
imp 17422 17425
spec 7986 17205 7987
spec 17426 17206 17427
= 0 17421
= 17421 0
+ 0 17204
+ 8 17210
= 17432 11
= 17210 0
+ 1 2032
+ 1 2043
= 17436 5
= 2043 0
+ 1 2042
= 17439 5
= 2042 0
+ 1 2041
= 17442 5
= 2041 0
+ 1 1460
= 17445 5
= 1460 0
+ 1 1459
= 17448 5
= 1459 0
+ 1 1071
= 17451 5
= 1071 0
= 1071 2
spec 52 246 406
refl 1052
law 17456
subst 17454 566 1 17455 17457
subst 17453 1351 1 2355 17458
refl 2373
law 17460
subst 17452 1052 1 17459 17461
+ 0 1071
= 1459 17463
refl 1443
law 17465
subst 17464 542 1 2377 17466
subst 17450 2373 1351 17462 17467
subst 17450 1351 1 2355 17468
refl 2369
law 17470
subst 17449 1443 1 17469 17471
+ 0 1459
= 1460 17473
refl 1444
law 17475
subst 17474 553 1 2387 17476
subst 17447 2369 1351 17472 17477
subst 17447 1351 1 2355 17478
refl 2365
law 17480
subst 17446 1444 1 17479 17481
+ 0 1460
= 2041 17483
refl 2030
law 17485
subst 17484 552 1 2398 17486
subst 17444 2365 1351 17482 17487
subst 17444 1351 1 2355 17488
refl 2361
law 17490
subst 17443 2030 1 17489 17491
+ 0 2041
= 2042 17493
refl 2031
law 17495
subst 17494 551 1 2409 17496
subst 17441 2361 1351 17492 17497
subst 17441 1351 1 2355 17498
refl 2357
law 17500
subst 17440 2031 1 17499 17501
+ 0 2042
= 2043 17503
refl 2032
law 17505
subst 17504 217 1 2420 17506
subst 17438 2357 1351 17502 17507
subst 17438 1351 1 2355 17508
refl 17435
law 17510
subst 17437 2032 1 17509 17511
+ 0 2043
= 17210 17513
refl 17204
law 17515
subst 17514 550 1 2431 17516
subst 17434 17435 1351 17512 17517
subst 17434 1351 1 2355 17518
refl 17431
law 17520
subst 17433 17204 1 17519 17521
+ 0 17210
= 17421 17523
refl 17205
law 17525
subst 17524 55 0 2442 17526
subst 17430 17431 2 17522 17527
subst 17430 2 0 2349 17528
subst 17429 17205 0 17529 17526
mp 17420 17428 17530
+ 550 16907
= 0 17532
= 17532 0
+ 1 2330
+ 1 16907
= 17536 5
= 16907 0
+ 20 2043
= 17539 28
refl 2351
law 17541
subst 17540 2032 1 17509 17542
= 16907 17513
refl 2330
law 17545
subst 17544 526 8 2903 17546
subst 17538 2351 2893 17543 17547
subst 17538 2893 8 2895 17548
refl 17535
law 17550
subst 17537 2330 8 17549 17551
+ 0 16907
= 17532 17553
refl 17206
law 17555
subst 17554 51 1 2914 17556
subst 17534 17535 2887 17552 17557
subst 17534 2887 8 2888 17558
subst 17533 17206 8 17559 17556
mp 17419 17531 17560
subst 7854 17207 16902 17418 17561
mp 17182 17203 17562
spec 2978 3582 2980
= 54 2462
spec 2984 2462 2990
= 54 2461
spec 2994 2461 3000
= 54 1752
spec 3004 1752 3010
= 54 1751
spec 3014 1751 3020
= 54 1047
spec 3024 1047 3030
= 54 567
spec 3034 567 3040
= 54 3035
imp 2603 17577
+ 620 0
= 8 17579
imp 93 17580
all 17581
spec 222 246 406
spec 17582 54 17583
spec 17578 54 17584
mp 3032 17585 3043
mp 17575 17576 17586
mp 17573 17574 17587
mp 17571 17572 17588
mp 17569 17570 17589
mp 17567 17568 17590
mp 17565 17566 17591
mp 3583 17564 17592
mp 17181 17563 17593
subst 16901 16904 16596 17180 17594
mp 16877 16900 17595
+ 51 2922
+ 51 3138
+ 17597 17598
+ 2922 3138
= 17600 16598
+ 217 2643
+ 217 1463
+ 17602 17603
= 17604 16605
+ 51 17602
+ 51 17603
+ 17606 17607
= 17608 16609
imp 17605 17609
imp 1352 17610
+ 551 2654
+ 551 1480
+ 17612 17613
= 17614 8
+ 51 17612
+ 51 17613
+ 17616 17617
= 17618 1359
imp 17615 17619
imp 1352 17620
all 17621
+ 553 2498
+ 552 17623
+ 552 5266
+ 17624 17625
= 17626 8
+ 51 17624
+ 51 17625
+ 17628 17629
= 17630 235
imp 17627 17631
imp 1364 17632
all 17633
all 17634
+ 573 16943
+ 542 17636
+ 553 17637
+ 17638 101
= 17639 8
+ 51 17638
+ 17641 654
= 17642 235
imp 17640 17643
imp 1364 17644
all 17645
all 17646
all 17647
spec 1384 2922 1385
spec 17648 3138 17649
spec 17635 1 17650
spec 17622 16598 17651
spec 17611 0 17652
mp 1352 17653 1391
+ 2633 1447
= 17655 16597
+ 2643 1463
= 17657 16604
+ 2647 1467
= 17659 16665
imp 17658 17660
imp 1352 17661
+ 2654 1480
= 17663 8
+ 2658 1484
= 17665 1359
imp 17664 17666
imp 1352 17667
all 17668
+ 17623 5266
= 17670 8
+ 51 17623
+ 17672 5269
= 17673 235
imp 17671 17674
imp 1364 17675
all 17676
all 17677
+ 17637 101
= 17679 8
+ 51 17637
+ 17681 654
= 17682 235
imp 17680 17683
imp 1364 17684
all 17685
all 17686
all 17687
spec 1384 2633 1385
spec 17688 1447 17689
spec 17678 1 17690
spec 17669 16597 17691
spec 17662 8 17692
mp 1352 17693 1391
= 13558 13431
= 13565 13440
= 13567 13443
imp 17696 17697
imp 1352 17698
+ 2484 1479
= 17700 8
+ 2704 1532
= 17702 1359
imp 17701 17703
imp 1352 17704
all 17705
+ 2498 5265
= 17707 8
+ 51 2498
+ 17709 5308
= 17710 235
imp 17708 17711
imp 1364 17712
all 17713
all 17714
+ 17636 101
= 17716 8
+ 51 17636
+ 17718 654
= 17719 235
imp 17717 17720
imp 1364 17721
all 17722
all 17723
all 17724
spec 1384 2459 1385
spec 17725 1446 17726
spec 17715 1 17727
spec 17706 13431 17728
spec 17699 20 17729
mp 1352 17730 1391
= 13596 1445
= 13603 1461
= 13605 13486
imp 17733 17734
imp 565 17735
+ 2053 1478
= 17737 8
+ 2574 1577
= 17739 614
imp 17738 17740
imp 565 17741
all 17742
+ 2069 5264
= 17744 8
+ 2582 5347
= 17746 235
imp 17745 17747
imp 619 17748
all 17749
all 17750
+ 55 16943
+ 17752 654
= 17753 235
imp 17060 17754
imp 619 17755
all 17756
all 17757
all 17758
spec 670 2030 683
spec 17759 1445 17760
spec 17751 54 17761
spec 17743 1445 17762
spec 17736 101 17763
mp 565 17764 689
= 13636 1613
imp 17346 17766
imp 924 17767
+ 2191 1622
= 17769 614
imp 2769 17770
imp 924 17771
all 17772
+ 2200 5384
= 17774 235
imp 17355 17775
imp 937 17776
all 17777
all 17778
+ 17093 945
= 17780 235
imp 17092 17781
imp 937 17782
all 17783
all 17784
all 17785
spec 961 1444 974
spec 17786 1444 17787
spec 17779 54 17788
spec 17773 1444 17789
spec 17768 116 17790
mp 924 17791 980
mp 2756 17792 17413
mp 17732 17765 17793
mp 17695 17731 17794
mp 17656 17694 17795
mp 17601 17654 17796
= 116 17598
= 101 17597
+ 550 17602
= 116 17800
+ 17800 0
= 1013 17802
imp 1721 17803
imp 17801 17804
spec 10848 17597 10849
spec 17805 17598 17806
= 0 17800
= 17800 0
+ 1 2922
+ 1 17602
= 17811 5
= 17602 0
+ 1 2643
= 17814 5
= 2643 0
+ 1 2471
= 17817 5
= 2471 0
+ 116 2041
= 17820 117
refl 2939
law 17822
subst 17821 2030 1 17489 17823
= 2471 17493
refl 2459
law 17826
subst 17825 528 101 3164 17827
subst 17819 2939 3154 17824 17828
subst 17819 3154 101 3156 17829
refl 2932
law 17831
subst 17818 2459 101 17830 17832
+ 0 2471
= 2643 17834
refl 2633
law 17836
subst 17835 217 1 2420 17837
subst 17816 2932 2306 17833 17838
subst 17816 2306 101 3141 17839
refl 2928
law 17841
subst 17815 2633 101 17840 17842
+ 0 2643
= 17602 17844
refl 2922
law 17846
subst 17845 550 1 2431 17847
subst 17813 2928 2306 17843 17848
subst 17813 2306 101 3141 17849
refl 17810
law 17851
subst 17812 2922 101 17850 17852
+ 0 17602
= 17800 17854
refl 17597
law 17856
subst 17855 51 1 2914 17857
subst 17809 17810 2306 17853 17858
subst 17809 2306 101 3141 17859
subst 17808 17597 101 17860 17857
mp 17799 17807 17861
+ 550 17603
= 0 17863
= 17863 0
+ 1 3138
+ 1 17603
= 17867 5
= 17603 0
+ 1 1463
= 17870 5
= 1463 0
+ 1 1462
= 17873 5
= 1462 0
+ 1 1461
= 17876 5
= 1461 0
+ 225 1460
= 17879 3082
refl 3158
law 17881
subst 17880 1444 1 17479 17882
= 1461 17483
refl 1445
law 17885
subst 17884 529 116 3088 17886
subst 17878 3158 3077 17883 17887
subst 17878 3077 116 3079 17888
refl 3151
law 17890
subst 17877 1445 116 17889 17891
+ 0 1461
= 1462 17893
refl 1446
law 17895
subst 17894 551 1 2409 17896
subst 17875 3151 3059 17892 17897
subst 17875 3059 116 3060 17898
refl 3147
law 17900
subst 17874 1446 116 17899 17901
+ 0 1462
= 1463 17903
refl 1447
law 17905
subst 17904 217 1 2420 17906
subst 17872 3147 3059 17902 17907
subst 17872 3059 116 3060 17908
refl 3143
law 17910
subst 17871 1447 116 17909 17911
+ 0 1463
= 17603 17913
refl 3138
law 17915
subst 17914 550 1 2431 17916
subst 17869 3143 3059 17912 17917
subst 17869 3059 116 3060 17918
refl 17866
law 17920
subst 17868 3138 116 17919 17921
+ 0 17603
= 17863 17923
refl 17598
law 17925
subst 17924 51 1 2914 17926
subst 17865 17866 3059 17922 17927
subst 17865 3059 116 3060 17928
subst 17864 17598 116 17929 17926
mp 17798 17862 17930
subst 10639 17599 16599 17797 17931
mp 16876 17596 17932
subst 16594 16600 16253 16875 17933
mp 16569 16593 17934
+ 51 3056
+ 51 3204
+ 17936 17937
+ 3056 3204
= 17939 16255
+ 217 1774
+ 217 1076
+ 17941 17942
= 17943 16263
+ 51 17941
+ 51 17942
+ 17945 17946
= 17947 16267
imp 17944 17948
imp 1352 17949
+ 551 1791
+ 551 1096
+ 17951 17952
= 17953 8
+ 51 17951
+ 51 17952
+ 17955 17956
= 17957 1359
imp 17954 17958
imp 1352 17959
all 17960
+ 602 2067
+ 566 17962
+ 542 17963
+ 553 17964
+ 552 17965
+ 566 5003
+ 542 17967
+ 553 17968
+ 552 17969
+ 17966 17970
= 17971 8
+ 51 17966
+ 51 17970
+ 17973 17974
= 17975 235
imp 17972 17976
imp 1364 17977
all 17978
all 17979
+ 627 16941
+ 595 17981
+ 566 17982
+ 542 17983
+ 553 17984
+ 17985 101
= 17986 8
+ 51 17985
+ 17988 654
= 17989 235
imp 17987 17990
imp 1364 17991
all 17992
all 17993
all 17994
spec 1384 3056 1385
spec 17995 3204 17996
spec 17980 1 17997
spec 17961 16255 17998
spec 17950 0 17999
mp 1352 18000 1391
+ 1758 1057
= 18002 16254
+ 1774 1076
= 18004 16262
+ 1778 1080
= 18006 16330
imp 18005 18007
imp 1352 18008
+ 1791 1096
= 18010 8
+ 1795 1100
= 18012 1359
imp 18011 18013
imp 1352 18014
all 18015
+ 17965 17969
= 18017 8
+ 51 17965
+ 51 17969
+ 18019 18020
= 18021 235
imp 18018 18022
imp 1364 18023
all 18024
all 18025
+ 17984 101
= 18027 8
+ 51 17984
+ 18029 654
= 18030 235
imp 18028 18031
imp 1364 18032
all 18033
all 18034
all 18035
spec 1384 1758 1385
spec 18036 1057 18037
spec 18026 1 18038
spec 18016 16254 18039
spec 18009 8 18040
mp 1352 18041 1391
= 10659 10345
= 10666 10360
= 10668 10367
imp 18044 18045
imp 1352 18046
+ 1790 1095
= 18048 8
+ 1844 1150
= 18050 1359
imp 18049 18051
imp 1352 18052
all 18053
+ 17964 17968
= 18055 8
+ 51 17964
+ 51 17968
+ 18057 18058
= 18059 235
imp 18056 18060
imp 1364 18061
all 18062
all 18063
+ 17983 101
= 18065 8
+ 51 17983
+ 18067 654
= 18068 235
imp 18066 18069
imp 1364 18070
all 18071
all 18072
all 18073
spec 1384 1757 1385
spec 18074 1056 18075
spec 18064 1 18076
spec 18054 10345 18077
spec 18047 20 18078
mp 1352 18079 1391
= 10699 10344
= 10706 10359
= 10708 10414
imp 18082 18083
imp 1352 18084
+ 1789 1094
= 18086 8
+ 1889 1195
= 18088 1359
imp 18087 18089
imp 1352 18090
all 18091
+ 17963 17967
= 18093 8
+ 51 17963
+ 51 17967
+ 18095 18096
= 18097 235
imp 18094 18098
imp 1364 18099
all 18100
all 18101
+ 17982 101
= 18103 8
+ 51 17982
+ 18105 654
= 18106 235
imp 18104 18107
imp 1364 18108
all 18109
all 18110
all 18111
spec 1384 1756 1385
spec 18112 1055 18113
spec 18102 1 18114
spec 18092 10344 18115
spec 18085 101 18116
mp 1352 18117 1391
= 10739 4632
= 10746 4645
= 10748 10459
imp 18120 18121
imp 1352 18122
+ 1788 1093
= 18124 8
+ 1934 1240
= 18126 1359
imp 18125 18127
imp 1352 18128
all 18129
+ 17962 5003
= 18131 8
+ 51 17962
+ 51 5003
+ 18133 18134
= 18135 235
imp 18132 18136
imp 1364 18137
all 18138
all 18139
+ 17981 101
= 18141 8
+ 51 17981
+ 18143 654
= 18144 235
imp 18142 18145
imp 1364 18146
all 18147
all 18148
all 18149
spec 1384 1755 1385
spec 18150 1054 18151
spec 18140 1 18152
spec 18130 4632 18153
spec 18123 116 18154
mp 1352 18155 1391
= 5406 1072
= 10781 4835
imp 18157 18158
imp 565 18159
+ 1971 1285
= 18161 614
imp 5414 18162
imp 565 18163
all 18164
+ 2067 4674
= 18166 8
+ 55 2067
+ 18168 5172
= 18169 235
imp 18167 18170
imp 619 18171
all 18172
all 18173
+ 55 16941
+ 18175 654
= 18176 235
imp 17124 18177
imp 619 18178
all 18179
all 18180
all 18181
spec 670 1443 683
spec 18182 1053 18183
spec 18174 54 18184
spec 18165 1053 18185
spec 18160 225 18186
mp 565 18187 689
= 5430 1321
imp 17388 18189
imp 924 18190
= 5435 614
imp 2825 18192
imp 924 18193
all 18194
+ 2278 4889
= 18196 235
imp 17397 18197
imp 937 18198
all 18199
all 18200
+ 17157 945
= 18202 235
imp 17156 18203
imp 937 18204
all 18205
all 18206
all 18207
spec 961 1052 974
spec 18208 1052 18209
spec 18201 54 18210
spec 18195 1052 18211
spec 18191 224 18212
mp 924 18213 980
mp 2812 18214 17411
mp 5401 18188 18215
mp 18119 18156 18216
mp 18081 18118 18217
mp 18043 18080 18218
mp 18003 18042 18219
mp 17940 18001 18220
= 224 17937
= 225 17936
+ 550 17941
= 224 18224
+ 18224 0
= 10000 18226
imp 1410 18227
imp 18225 18228
= 246 8
= 13777 11
imp 3589 18231
imp 18230 18232
all 18233
= 262 8
+ 262 20
= 18236 11
imp 205 18237
imp 18235 18238
all 18239
all 18240
spec 212 225 406
spec 18241 224 18242
spec 18234 17936 18243
spec 18229 17937 18244
= 0 18224
= 18224 0
+ 1 3056
+ 1 17941
= 18249 5
= 17941 0
+ 1 1774
= 18252 5
= 1774 0
+ 1 1773
= 18255 5
= 1773 0
+ 1 1772
= 18258 5
= 1772 0
+ 1 1771
= 18261 5
= 1771 0
+ 224 1459
= 18264 3233
refl 3081
law 18266
subst 18265 1443 1 17469 18267
= 1771 17473
refl 1755
law 18270
subst 18269 530 225 3239 18271
subst 18263 3081 3228 18268 18272
subst 18263 3228 225 3230 18273
refl 3074
law 18275
subst 18262 1755 225 18274 18276
+ 0 1771
= 1772 18278
refl 1756
law 18280
subst 18279 552 1 2398 18281
subst 18260 3074 962 18277 18282
subst 18260 962 225 3207 18283
refl 3070
law 18285
subst 18259 1756 225 18284 18286
+ 0 1772
= 1773 18288
refl 1757
law 18290
subst 18289 551 1 2409 18291
subst 18257 3070 962 18287 18292
subst 18257 962 225 3207 18293
refl 3066
law 18295
subst 18256 1757 225 18294 18296
+ 0 1773
= 1774 18298
refl 1758
law 18300
subst 18299 217 1 2420 18301
subst 18254 3066 962 18297 18302
subst 18254 962 225 3207 18303
refl 3062
law 18305
subst 18253 1758 225 18304 18306
+ 0 1774
= 17941 18308
refl 3056
law 18310
subst 18309 550 1 2431 18311
subst 18251 3062 962 18307 18312
subst 18251 962 225 3207 18313
refl 18248
law 18315
subst 18250 3056 225 18314 18316
+ 0 17941
= 18224 18318
refl 17936
law 18320
subst 18319 51 1 2914 18321
subst 18247 18248 962 18317 18322
subst 18247 962 225 3207 18323
subst 18246 17936 225 18324 18321
mp 18223 18245 18325
+ 550 17942
= 0 18327
= 18327 0
+ 1 3204
+ 1 17942
= 18331 5
= 17942 0
+ 1 1076
= 18334 5
= 1076 0
+ 1 1075
= 18337 5
= 1075 0
+ 1 1074
= 18340 5
= 1074 0
+ 1 1073
= 18343 5
= 1073 0
+ 1 1072
= 18346 5
= 1072 0
+ 246 1071
= 18349 386
refl 3232
law 18351
subst 18350 1052 1 17459 18352
= 1072 17463
refl 1053
law 18355
subst 18354 531 224 3639 18356
subst 18348 3232 3635 18353 18357
subst 18348 3635 224 3637 18358
refl 3225
law 18360
subst 18347 1053 224 18359 18361
+ 0 1072
= 1073 18363
refl 1054
law 18365
subst 18364 553 1 2387 18366
subst 18345 3225 3609 18362 18367
subst 18345 3609 224 3610 18368
refl 3221
law 18370
subst 18344 1054 224 18369 18371
+ 0 1073
= 1074 18373
refl 1055
law 18375
subst 18374 552 1 2398 18376
subst 18342 3221 3609 18372 18377
subst 18342 3609 224 3610 18378
refl 3217
law 18380
subst 18341 1055 224 18379 18381
+ 0 1074
= 1075 18383
refl 1056
law 18385
subst 18384 551 1 2409 18386
subst 18339 3217 3609 18382 18387
subst 18339 3609 224 3610 18388
refl 3213
law 18390
subst 18338 1056 224 18389 18391
+ 0 1075
= 1076 18393
refl 1057
law 18395
subst 18394 217 1 2420 18396
subst 18336 3213 3609 18392 18397
subst 18336 3609 224 3610 18398
refl 3209
law 18400
subst 18335 1057 224 18399 18401
+ 0 1076
= 17942 18403
refl 3204
law 18405
subst 18404 550 1 2431 18406
subst 18333 3209 3609 18402 18407
subst 18333 3609 224 3610 18408
refl 18330
law 18410
subst 18332 3204 224 18409 18411
+ 0 17942
= 18327 18413
refl 17937
law 18415
subst 18414 51 1 2914 18416
subst 18329 18330 3609 18412 18417
subst 18329 3609 224 3610 18418
subst 18328 17937 224 18419 18416
mp 18222 18326 18420
subst 16572 17938 16256 18221 18421
mp 16568 17935 18422
subst 16250 16257 15940 16567 18423
mp 16226 16249 18424
+ 550 15947
= 0 18426
= 18426 0
+ 1 246
spec 6 246 406
+ 1 3606
+ 1 15947
= 18432 5
= 15947 0
+ 1 3330
= 18435 5
= 3330 0
+ 1 3329
= 18438 5
= 3329 0
+ 1 3328
= 18441 5
= 3328 0
+ 1 3327
= 18444 5
= 3327 0
+ 1 3326
= 18447 5
= 3326 0
+ 1 3325
= 18450 5
= 3325 0
+ 246 1
add0 246
law 18454
= 3325 2
spec 56 246 406
refl 3312
law 18458
subst 18456 573 246 18457 18459
subst 18452 18453 246 18455 18460
refl 3632
law 18462
subst 18451 3312 246 18461 18463
+ 0 3325
= 3326 18465
refl 3313
law 18467
subst 18466 542 1 2377 18468
subst 18449 3632 18429 18464 18469
subst 18449 18429 246 18430 18470
refl 3628
law 18472
subst 18448 3313 246 18471 18473
+ 0 3326
= 3327 18475
refl 3314
law 18477
subst 18476 553 1 2387 18478
subst 18446 3628 18429 18474 18479
subst 18446 18429 246 18430 18480
refl 3624
law 18482
subst 18445 3314 246 18481 18483
+ 0 3327
= 3328 18485
refl 3315
law 18487
subst 18486 552 1 2398 18488
subst 18443 3624 18429 18484 18489
subst 18443 18429 246 18430 18490
refl 3620
law 18492
subst 18442 3315 246 18491 18493
+ 0 3328
= 3329 18495
refl 3316
law 18497
subst 18496 551 1 2409 18498
subst 18440 3620 18429 18494 18499
subst 18440 18429 246 18430 18500
refl 3616
law 18502
subst 18439 3316 246 18501 18503
+ 0 3329
= 3330 18505
refl 3317
law 18507
subst 18506 217 1 2420 18508
subst 18437 3616 18429 18504 18509
subst 18437 18429 246 18430 18510
refl 3612
law 18512
subst 18436 3317 246 18511 18513
+ 0 3330
= 15947 18515
refl 3606
law 18517
subst 18516 550 1 2431 18518
subst 18434 3612 18429 18514 18519
subst 18434 18429 246 18430 18520
refl 18431
law 18522
subst 18433 3606 246 18521 18523
+ 0 15947
= 18426 18525
refl 15941
law 18527
subst 18526 51 1 2914 18528
subst 18428 18431 18429 18524 18529
subst 18428 18429 246 18430 18530
subst 18427 15941 246 18531 18528
mp 16225 18425 18532
subst 15937 15942 15605 16224 18533
mp 15910 15936 18534
+ 51 2865
+ 16903 18536
+ 3582 2865
= 18538 15607
+ 217 2642
+ 16908 18540
= 18541 15615
+ 51 18540
+ 16912 18543
= 18544 15620
imp 18542 18545
imp 1352 18546
+ 551 2653
+ 16918 18548
= 18549 8
+ 51 18548
+ 16922 18551
= 18552 1359
imp 18550 18553
imp 1352 18554
all 18555
+ 552 2665
+ 16929 18557
= 18558 8
+ 51 18557
+ 16933 18560
= 18561 235
imp 18559 18562
imp 1364 18563
all 18564
all 18565
+ 553 16642
+ 18567 101
= 18568 8
+ 51 18567
+ 18570 654
= 18571 235
imp 18569 18572
imp 1364 18573
all 18574
all 18575
all 18576
spec 1384 3582 1385
spec 18577 2865 18578
spec 18566 1 18579
spec 18556 15607 18580
spec 18547 0 18581
mp 1352 18582 1391
+ 2462 2632
= 18584 15606
+ 2474 2642
= 18586 15614
+ 2478 2646
= 18588 15683
imp 18587 18589
imp 1352 18590
+ 2487 2653
= 18592 8
+ 2491 2657
= 18594 1359
imp 18593 18595
imp 1352 18596
all 18597
+ 3355 2665
= 18599 8
+ 3358 2668
= 18601 235
imp 18600 18602
imp 1364 18603
all 18604
all 18605
+ 51 16642
+ 18607 654
= 18608 235
imp 16690 18609
imp 1364 18610
all 18611
all 18612
all 18613
spec 1384 2462 1385
spec 18614 2632 18615
spec 18606 1 18616
spec 18598 15606 18617
spec 18591 8 18618
mp 1352 18619 1391
+ 2461 2031
= 18621 2461
+ 2473 2042
= 18623 2473
+ 2529 2694
= 18625 15728
imp 18624 18626
imp 924 18627
+ 2486 2054
= 18629 8
+ 2538 2703
= 18631 614
imp 18630 18632
imp 924 18633
all 18634
+ 3354 2070
= 18636 8
+ 3400 2711
= 18638 235
imp 18637 18639
imp 937 18640
all 18641
all 18642
+ 16731 945
= 18644 235
imp 16730 18645
imp 937 18646
all 18647
all 18648
all 18649
spec 961 2461 974
spec 18650 2031 18651
spec 18643 54 18652
spec 18635 2461 18653
spec 18628 20 18654
mp 924 18655 980
= 6846 1768
+ 2568 2141
= 18658 2568
imp 18657 18659
imp 1352 18660
+ 2575 2149
= 18662 1359
imp 6854 18663
imp 1352 18664
all 18665
+ 1803 2069
= 18667 8
+ 3440 2158
= 18669 235
imp 18668 18670
imp 1364 18671
all 18672
all 18673
+ 16769 654
= 18675 235
imp 16768 18676
imp 1364 18677
all 18678
all 18679
all 18680
spec 1384 1752 1385
spec 18681 2030 18682
spec 18674 1 18683
spec 18666 1752 18684
spec 18661 101 18685
mp 1352 18686 1391
= 6876 1924
imp 16783 18688
imp 1352 18689
= 6883 1359
imp 6882 18691
imp 1352 18692
all 18693
+ 1943 2200
= 18695 235
imp 16793 18696
imp 1364 18697
all 18698
all 18699
+ 16800 654
= 18701 235
imp 16479 18702
imp 1364 18703
all 18704
all 18705
all 18706
spec 1384 1751 1385
spec 18707 1444 18708
spec 18700 1 18709
spec 18694 1751 18710
spec 18690 116 18711
mp 1352 18712 1391
mp 6869 18713 16870
mp 6841 18687 18714
mp 18622 18656 18715
mp 18585 18620 18716
mp 18539 18583 18717
= 20 18536
+ 550 16908
= 54 18720
+ 18720 0
= 943 18722
imp 403 18723
imp 18721 18724
spec 6926 16903 6927
spec 18725 18536 18726
mp 17181 18727 17593
+ 550 18540
= 0 18729
= 18729 0
+ 1 2865
+ 1 18540
= 18733 5
= 18540 0
+ 1 2642
= 18736 5
= 2642 0
+ 101 2042
= 18739 102
refl 2897
law 18741
subst 18740 2031 1 17499 18742
= 2642 17503
refl 2632
law 18745
subst 18744 527 20 2945 18746
subst 18738 2897 2935 18743 18747
subst 18738 2935 20 2937 18748
refl 2890
law 18750
subst 18737 2632 20 18749 18751
+ 0 2642
= 18540 18753
refl 2865
law 18755
subst 18754 550 1 2431 18756
subst 18735 2890 2925 18752 18757
subst 18735 2925 20 2926 18758
refl 18732
law 18760
subst 18734 2865 20 18759 18761
+ 0 18540
= 18729 18763
refl 18536
law 18765
subst 18764 51 1 2914 18766
subst 18731 18732 2925 18762 18767
subst 18731 2925 20 2926 18768
subst 18730 18536 20 18769 18766
mp 18719 18728 18770
subst 6780 18537 15608 18718 18771
subst 6767 3595 15608 18772 6933
mp 15909 18535 18773
subst 15602 15609 15600 15908 18774
refl 15590
law 18776
subst 15601 15590 15600 18775 18777
+ 51 17204
+ 15600 18779
+ 4025 17204
= 18781 4025
+ 15617 17210
= 18783 15617
+ 51 17210
+ 15622 18785
= 18786 15622
imp 18784 18787
imp 565 18788
+ 528 3745
+ 18790 17219
= 18791 8
+ 55 18790
+ 51 17219
+ 18793 18794
= 18795 614
imp 18792 18796
imp 565 18797
all 18798
+ 529 3762
+ 18800 17229
= 18801 8
+ 55 18800
+ 51 17229
+ 18803 18804
= 18805 235
imp 18802 18806
imp 619 18807
all 18808
all 18809
+ 15654 532
+ 3756 18811
+ 627 18812
+ 602 18813
+ 573 18814
+ 531 18815
+ 530 18816
+ 18817 101
= 18818 8
+ 55 18817
+ 18820 654
= 18821 235
imp 18819 18822
imp 619 18823
all 18824
all 18825
all 18826
spec 670 4025 683
spec 18827 17204 18828
spec 18810 54 18829
spec 18799 4025 18830
spec 18789 0 18831
mp 565 18832 689
= 3731 3730
= 3735 3733
imp 18834 18835
imp 565 18836
= 3750 614
imp 3747 18838
imp 565 18839
all 18840
+ 3762 2071
= 18842 8
+ 3765 17274
= 18844 235
imp 18843 18845
imp 619 18846
all 18847
all 18848
+ 18816 101
= 18850 8
+ 55 18816
+ 18852 654
= 18853 235
imp 18851 18854
imp 619 18855
all 18856
all 18857
all 18858
spec 670 586 683
spec 18859 2032 18860
spec 18849 54 18861
spec 18841 586 18862
spec 18837 8 18863
mp 565 18864 689
= 3787 3729
= 3790 3789
imp 18866 18867
imp 565 18868
= 3798 614
imp 3796 18870
imp 565 18871
all 18872
+ 3761 2070
= 18874 8
+ 3806 2116
= 18876 235
imp 18875 18877
imp 619 18878
all 18879
all 18880
+ 18815 101
= 18882 8
+ 55 18815
+ 18884 654
= 18885 235
imp 18883 18886
imp 619 18887
all 18888
all 18889
all 18890
spec 670 585 683
spec 18891 2031 18892
spec 18881 54 18893
spec 18873 585 18894
spec 18869 20 18895
mp 565 18896 689
= 3828 3728
= 3831 3830
imp 18898 18899
imp 565 18900
= 3839 614
imp 3837 18902
imp 565 18903
all 18904
+ 3760 2069
= 18906 8
+ 3847 2158
= 18908 235
imp 18907 18909
imp 619 18910
all 18911
all 18912
+ 18814 101
= 18914 8
+ 55 18814
+ 18916 654
= 18917 235
imp 18915 18918
imp 619 18919
all 18920
all 18921
all 18922
spec 670 584 683
spec 18923 2030 18924
spec 18913 54 18925
spec 18905 584 18926
spec 18901 101 18927
mp 565 18928 689
= 3869 3727
= 3872 3871
imp 18930 18931
imp 565 18932
= 3880 614
imp 3878 18934
imp 565 18935
all 18936
+ 3759 2068
= 18938 8
+ 3888 2200
= 18940 235
imp 18939 18941
imp 619 18942
all 18943
all 18944
+ 18813 101
= 18946 8
+ 55 18813
+ 18948 654
= 18949 235
imp 18947 18950
imp 619 18951
all 18952
all 18953
all 18954
spec 670 583 683
spec 18955 1444 18956
spec 18945 54 18957
spec 18937 583 18958
spec 18933 116 18959
mp 565 18960 689
= 3910 3726
= 3913 3912
imp 18962 18963
imp 565 18964
= 3921 614
imp 3919 18966
imp 565 18967
all 18968
+ 3758 2067
= 18970 8
+ 3929 2239
= 18972 235
imp 18971 18973
imp 619 18974
all 18975
all 18976
+ 18812 101
= 18978 8
+ 55 18812
+ 18980 654
= 18981 235
imp 18979 18982
imp 619 18983
all 18984
all 18985
all 18986
spec 670 582 683
spec 18987 1443 18988
spec 18977 54 18989
spec 18969 582 18990
spec 18965 225 18991
mp 565 18992 689
= 3951 3725
= 3954 3953
imp 18994 18995
imp 565 18996
= 3962 614
imp 3960 18998
imp 565 18999
all 19000
+ 3757 2066
= 19002 8
+ 3970 2278
= 19004 235
imp 19003 19005
imp 619 19006
all 19007
all 19008
+ 18811 101
= 19010 8
+ 55 18811
+ 19012 654
= 19013 235
imp 19011 19014
imp 619 19015
all 19016
all 19017
all 19018
spec 670 581 683
spec 19019 1052 19020
spec 19009 54 19021
spec 19001 581 19022
spec 18997 224 19023
mp 565 19024 689
spec 3989 246 4012
mp 565 19026 689
mp 3985 19027 4015
mp 3946 19025 19028
mp 3905 18993 19029
mp 3864 18961 19030
mp 3823 18929 19031
mp 3782 18897 19032
mp 3719 18865 19033
mp 18782 18833 19034
= 1 18779
= 15591 15600
+ 526 15617
= 15521 19038
+ 19038 0
= 15598 19040
imp 4027 19041
imp 19039 19042
= 15546 8
+ 15546 1
= 19045 11
imp 4027 19046
imp 19044 19047
all 19048
= 15574 8
+ 15574 20
= 19051 11
imp 205 19052
imp 19050 19053
all 19054
all 19055
spec 212 15591 406
spec 19056 1 19057
spec 19049 15600 19058
spec 19043 18779 19059
= 15521 0
+ 54 15528
+ 54 15520
= 19063 0
+ 526 4066
+ 55 19065
+ 16903 19066
+ 3582 19065
= 19068 4025
+ 527 4078
+ 16908 19070
= 19071 15617
+ 55 19070
+ 16912 19073
= 19074 15622
imp 19072 19075
imp 924 19076
+ 528 4091
+ 16918 19078
= 19079 8
+ 55 19078
+ 16922 19081
= 19082 614
imp 19080 19083
imp 924 19084
all 19085
+ 530 15639
+ 529 19087
+ 16929 19088
= 19089 8
+ 55 19088
+ 16933 19091
= 19092 235
imp 19090 19093
imp 937 19094
all 19095
all 19096
+ 18570 945
= 19098 235
imp 18569 19099
imp 937 19100
all 19101
all 19102
all 19103
spec 961 3582 974
spec 19104 19065 19105
spec 19097 54 19106
spec 19086 4025 19107
spec 19077 0 19108
mp 924 19109 980
= 4079 3730
= 4082 3733
imp 19111 19112
imp 924 19113
= 4095 614
imp 4093 19115
imp 924 19116
all 19117
+ 3355 19087
= 19119 8
+ 55 19087
+ 3358 19121
= 19122 235
imp 19120 19123
imp 937 19124
all 19125
all 19126
+ 18607 945
= 19128 235
imp 16690 19129
imp 937 19130
all 19131
all 19132
all 19133
spec 961 2462 974
spec 19134 4066 19135
spec 19127 54 19136
spec 19118 586 19137
spec 19114 8 19138
mp 924 19139 980
= 4123 3729
= 4126 3789
imp 19141 19142
imp 924 19143
= 4134 614
imp 4132 19145
imp 924 19146
all 19147
+ 3354 15639
= 19149 8
+ 55 15639
+ 3400 19151
= 19152 235
imp 19150 19153
imp 937 19154
all 19155
all 19156
spec 18650 4065 18651
spec 19157 54 19158
spec 19148 585 19159
spec 19144 20 19160
mp 924 19161 980
= 4162 3728
= 4165 3830
imp 19163 19164
imp 924 19165
= 4173 614
imp 4171 19167
imp 924 19168
all 19169
+ 1803 4345
= 19171 8
+ 3440 15780
= 19173 235
imp 19172 19174
imp 937 19175
all 19176
all 19177
spec 16776 4064 16777
spec 19178 54 19179
spec 19170 584 19180
spec 19166 101 19181
mp 924 19182 980
= 4201 3727
= 4204 3871
imp 19184 19185
imp 924 19186
= 4212 614
imp 4210 19188
imp 924 19189
all 19190
+ 1802 4344
= 19192 8
+ 1943 4473
= 19194 235
imp 19193 19195
imp 937 19196
all 19197
all 19198
spec 16807 4063 16808
spec 19199 54 19200
spec 19191 583 19201
spec 19187 116 19202
mp 924 19203 980
= 4240 3726
= 4243 3912
imp 19205 19206
imp 924 19207
= 4251 614
imp 4249 19209
imp 924 19210
all 19211
+ 1107 4343
= 19213 8
+ 1978 4512
= 19215 235
imp 19214 19216
imp 937 19217
all 19218
all 19219
spec 16521 4062 16522
spec 19220 54 19221
spec 19212 582 19222
spec 19208 225 19223
mp 924 19224 980
= 886 3725
= 4268 3953
imp 19226 19227
imp 924 19228
= 4274 614
imp 896 19230
imp 924 19231
all 19232
+ 645 4342
= 19234 8
+ 1337 4551
= 19236 235
imp 19235 19237
imp 937 19238
all 19239
all 19240
spec 16551 574 16552
spec 19241 54 19242
spec 19233 581 19243
spec 19229 224 19244
mp 924 19245 980
spec 931 246 978
mp 924 19247 980
mp 922 19248 990
mp 878 19246 19249
mp 4234 19225 19250
mp 4195 19204 19251
mp 4156 19183 19252
mp 4117 19162 19253
mp 4068 19140 19254
mp 19069 19110 19255
= 15528 19066
= 15520 0
= 19063 18722
imp 19258 19259
imp 18721 19260
= 15545 0
+ 54 15545
= 19263 11
imp 19262 19264
imp 3588 19265
all 19266
spec 3600 15528 3601
spec 19267 16903 19268
spec 19261 19066 19269
mp 17181 19270 17593
+ 528 1756
+ 527 19272
+ 526 19273
+ 55 19274
+ 553 4062
+ 529 19276
+ 551 19277
+ 217 19278
+ 550 19279
+ 51 19280
+ 19275 19281
+ 19274 19280
= 19283 19065
+ 529 1772
+ 528 19285
+ 527 19286
+ 542 4074
+ 530 19288
+ 552 19289
+ 551 19290
+ 217 19291
+ 19287 19292
= 19293 19070
+ 55 19287
+ 51 19292
+ 19295 19296
= 19297 19073
imp 19294 19298
imp 565 19299
+ 530 1789
+ 529 19301
+ 528 19302
+ 566 4087
+ 531 19304
+ 553 19305
+ 552 19306
+ 551 19307
+ 19303 19308
= 19309 8
+ 55 19303
+ 51 19308
+ 19311 19312
= 19313 614
imp 19310 19314
imp 565 19315
all 19316
+ 531 17963
+ 530 19318
+ 529 19319
+ 595 4343
+ 573 19321
+ 542 19322
+ 553 19323
+ 552 19324
+ 19320 19325
= 19326 8
+ 55 19320
+ 51 19325
+ 19328 19329
= 19330 235
imp 19327 19331
imp 619 19332
all 19333
all 19334
+ 573 17982
+ 531 19336
+ 530 19337
+ 19338 101
= 19339 8
+ 55 19338
+ 19341 654
= 19342 235
imp 19340 19343
imp 619 19344
all 19345
all 19346
all 19347
spec 670 19274 683
spec 19348 19280 19349
spec 19335 54 19350
spec 19317 19065 19351
spec 19300 0 19352
mp 565 19353 689
+ 19273 19279
= 19355 4066
+ 19286 19291
= 19357 4078
+ 55 19286
+ 51 19291
+ 19359 19360
= 19361 4081
imp 19358 19362
imp 565 19363
+ 19302 19307
= 19365 8
+ 55 19302
+ 51 19307
+ 19367 19368
= 19369 614
imp 19366 19370
imp 565 19371
all 19372
+ 19319 19324
= 19374 8
+ 55 19319
+ 51 19324
+ 19376 19377
= 19378 235
imp 19375 19379
imp 619 19380
all 19381
all 19382
+ 19337 101
= 19384 8
+ 55 19337
+ 19386 654
= 19387 235
imp 19385 19388
imp 619 19389
all 19390
all 19391
all 19392
spec 670 19273 683
spec 19393 19279 19394
spec 19383 54 19395
spec 19373 4066 19396
spec 19364 8 19397
mp 565 19398 689
+ 19272 19278
= 19400 4065
+ 19285 19290
= 19402 4077
+ 55 19285
+ 51 19290
+ 19404 19405
= 19406 4125
imp 19403 19407
imp 565 19408
+ 19301 19306
= 19410 8
+ 55 19301
+ 51 19306
+ 19412 19413
= 19414 614
imp 19411 19415
imp 565 19416
all 19417
+ 19318 19323
= 19419 8
+ 55 19318
+ 51 19323
+ 19421 19422
= 19423 235
imp 19420 19424
imp 619 19425
all 19426
all 19427
+ 19336 101
= 19429 8
+ 55 19336
+ 19431 654
= 19432 235
imp 19430 19433
imp 619 19434
all 19435
all 19436
all 19437
spec 670 19272 683
spec 19438 19278 19439
spec 19428 54 19440
spec 19418 4065 19441
spec 19409 20 19442
mp 565 19443 689
+ 1756 19277
= 19445 4064
+ 1772 19289
= 19447 4076
+ 55 1772
+ 51 19289
+ 19449 19450
= 19451 4164
imp 19448 19452
imp 565 19453
+ 1789 19305
= 19455 8
+ 55 1789
+ 51 19305
+ 19457 19458
= 19459 614
imp 19456 19460
imp 565 19461
all 19462
+ 17963 19322
= 19464 8
+ 55 17963
+ 51 19322
+ 19466 19467
= 19468 235
imp 19465 19469
imp 619 19470
all 19471
all 19472
+ 55 17982
+ 19474 654
= 19475 235
imp 18104 19476
imp 619 19477
all 19478
all 19479
all 19480
spec 670 1756 683
spec 19481 19277 19482
spec 19473 54 19483
spec 19463 4064 19484
spec 19454 101 19485
mp 565 19486 689
+ 1755 19276
= 19488 4063
+ 1771 19288
= 19490 4075
+ 55 19288
+ 1925 19492
= 19493 4203
imp 19491 19494
imp 924 19495
+ 1788 19304
= 19497 8
+ 55 19304
+ 1934 19499
= 19500 614
imp 19498 19501
imp 924 19502
all 19503
+ 17962 19321
= 19505 8
+ 55 19321
+ 18133 19507
= 19508 235
imp 19506 19509
imp 937 19510
all 19511
all 19512
+ 18143 945
= 19514 235
imp 18142 19515
imp 937 19516
all 19517
all 19518
all 19519
spec 961 1755 974
spec 19520 19276 19521
spec 19513 54 19522
spec 19504 4063 19523
spec 19496 116 19524
mp 924 19525 980
+ 1443 4062
= 19527 4062
+ 1459 4074
= 19529 4074
+ 51 4074
+ 1964 19531
= 19532 4242
imp 19530 19533
imp 565 19534
+ 1476 4087
= 19536 8
+ 51 4087
+ 1971 19538
= 19539 614
imp 19537 19540
imp 565 19541
all 19542
+ 2067 4343
= 19544 8
+ 51 4343
+ 18168 19546
= 19547 235
imp 19545 19548
imp 619 19549
all 19550
all 19551
spec 18182 4062 18183
spec 19552 54 19553
spec 19543 4062 19554
spec 19535 225 19555
mp 565 19556 689
= 4874 603
+ 1679 4267
= 19559 4267
imp 19558 19560
imp 924 19561
+ 1685 4273
= 19563 614
imp 4882 19564
imp 924 19565
all 19566
+ 2066 4342
= 19568 8
+ 2278 4551
= 19570 235
imp 19569 19571
imp 937 19572
all 19573
all 19574
spec 18208 574 18209
spec 19575 54 19576
spec 19567 574 19577
spec 19562 224 19578
mp 924 19579 980
spec 4906 246 4926
mp 924 19581 980
mp 924 19582 980
mp 4869 19580 19583
mp 19528 19557 19584
mp 19489 19526 19585
mp 19446 19487 19586
mp 19401 19444 19587
mp 19356 19399 19588
mp 19284 19354 19589
= 15471 19281
= 15527 19275
+ 526 19287
= 15519 19593
+ 19593 0
= 15520 19595
imp 15507 19596
imp 19594 19597
= 15544 8
= 15497 0
= 15545 11
imp 19600 19601
imp 19599 19602
all 19603
= 15569 8
+ 15569 20
= 19606 11
imp 205 19607
imp 19605 19608
all 19609
all 19610
spec 212 15527 406
spec 19611 15471 19612
spec 19604 19275 19613
spec 19598 19281 19614
= 15519 0
+ 526 2632
+ 55 19617
+ 217 19272
+ 550 19619
+ 51 19620
+ 19618 19621
+ 19617 19620
= 19623 19274
+ 527 2642
+ 551 19285
+ 217 19626
+ 19625 19627
= 19628 19287
+ 55 19625
+ 51 19627
+ 19630 19631
= 19632 19295
imp 19629 19633
imp 565 19634
+ 528 2653
+ 552 19301
+ 551 19637
+ 19636 19638
= 19639 8
+ 55 19636
+ 51 19638
+ 19641 19642
= 19643 614
imp 19640 19644
imp 565 19645
all 19646
+ 529 2665
+ 553 19318
+ 552 19649
+ 19648 19650
= 19651 8
+ 55 19648
+ 51 19650
+ 19653 19654
= 19655 235
imp 19652 19656
imp 619 19657
all 19658
all 19659
+ 531 16944
+ 530 19661
+ 19662 101
= 19663 8
+ 55 19662
+ 19665 654
= 19666 235
imp 19664 19667
imp 619 19668
all 19669
all 19670
all 19671
spec 670 19617 683
spec 19672 19620 19673
spec 19660 54 19674
spec 19647 19274 19675
spec 19635 0 19676
mp 565 19677 689
+ 2632 19619
= 19679 19273
+ 2642 19626
= 19681 19286
+ 55 2642
+ 51 19626
+ 19683 19684
= 19685 19359
imp 19682 19686
imp 565 19687
+ 2653 19637
= 19689 8
+ 55 2653
+ 51 19637
+ 19691 19692
= 19693 614
imp 19690 19694
imp 565 19695
all 19696
+ 2665 19649
= 19698 8
+ 55 2665
+ 51 19649
+ 19700 19701
= 19702 235
imp 19699 19703
imp 619 19704
all 19705
all 19706
+ 19661 101
= 19708 8
+ 55 19661
+ 19710 654
= 19711 235
imp 19709 19712
imp 619 19713
all 19714
all 19715
all 19716
spec 670 2632 683
spec 19717 19619 19718
spec 19707 54 19719
spec 19697 19273 19720
spec 19688 8 19721
mp 565 19722 689
+ 2031 19272
= 19724 19272
+ 2042 19285
= 19726 19285
+ 51 19285
+ 2694 19728
= 19729 19404
imp 19727 19730
imp 565 19731
+ 2054 19301
= 19733 8
+ 51 19301
+ 2703 19735
= 19736 614
imp 19734 19737
imp 565 19738
all 19739
+ 2070 19318
= 19741 8
+ 51 19318
+ 2711 19743
= 19744 235
imp 19742 19745
imp 619 19746
all 19747
all 19748
+ 55 16944
+ 19750 654
= 19751 235
imp 17026 19752
imp 619 19753
all 19754
all 19755
all 19756
spec 670 2031 683
spec 19757 19272 19758
spec 19749 54 19759
spec 19740 19272 19760
spec 19732 20 19761
mp 565 19762 689
+ 2030 1756
= 19764 1756
+ 2041 1772
= 19766 1772
+ 2141 19449
= 19768 19449
imp 19767 19769
imp 924 19770
+ 2053 1789
= 19772 8
+ 2149 19457
= 19774 614
imp 19773 19775
imp 924 19776
all 19777
+ 2069 17963
= 19779 8
+ 2158 19466
= 19781 235
imp 19780 19782
imp 937 19783
all 19784
all 19785
+ 17061 945
= 19787 235
imp 17060 19788
imp 937 19789
all 19790
all 19791
all 19792
spec 961 2030 974
spec 19793 1756 19794
spec 19786 54 19795
spec 19778 1756 19796
spec 19771 101 19797
mp 924 19798 980
+ 1444 1755
= 19800 1755
+ 1460 1771
= 19802 1771
+ 2183 1925
= 19804 1925
imp 19803 19805
imp 1352 19806
+ 1477 1788
= 19808 8
+ 2191 1934
= 19810 1359
imp 19809 19811
imp 1352 19812
all 19813
+ 2068 17962
= 19815 8
+ 2200 18133
= 19817 235
imp 19816 19818
imp 1364 19819
all 19820
all 19821
spec 17100 1755 17101
spec 19822 1 19823
spec 19814 1755 19824
spec 19807 116 19825
mp 1352 19826 1391
+ 1654 1964
= 19828 1964
imp 17367 19829
imp 924 19830
+ 1662 1971
= 19832 614
imp 2797 19833
imp 924 19834
all 19835
+ 2239 18168
= 19837 235
imp 17376 19838
imp 937 19839
all 19840
all 19841
+ 17125 945
= 19843 235
imp 17124 19844
imp 937 19845
all 19846
all 19847
all 19848
spec 961 1443 974
spec 19849 1443 19850
spec 19842 54 19851
spec 19836 1443 19852
spec 19831 225 19853
mp 924 19854 980
mp 2784 19855 17412
mp 19801 19827 19856
mp 19765 19799 19857
mp 19725 19763 19858
mp 19680 19723 19859
mp 19624 19678 19860
= 15437 19621
= 29 19618
+ 526 19625
= 15518 19864
= 15423 0
+ 19864 0
= 15519 19867
imp 19866 19868
imp 19865 19869
= 15543 8
= 15435 0
= 15544 11
imp 19872 19873
imp 19871 19874
all 19875
= 15568 8
+ 15568 20
= 19878 11
imp 205 19879
imp 19877 19880
all 19881
all 19882
spec 212 29 406
spec 19883 15437 19884
spec 19876 19618 19885
spec 19870 19621 19886
= 15518 0
+ 55 2865
+ 19889 17206
+ 2865 2330
= 19891 19617
+ 18540 16907
= 19893 19625
+ 55 18540
+ 19895 17214
= 19896 19630
imp 19894 19897
imp 565 19898
+ 18548 16917
= 19900 8
+ 55 18548
+ 19902 17223
= 19903 614
imp 19901 19904
imp 565 19905
all 19906
+ 18557 16928
= 19908 8
+ 55 18557
+ 19910 17233
= 19911 235
imp 19909 19912
imp 619 19913
all 19914
all 19915
+ 553 19661
+ 19917 101
= 19918 8
+ 55 19917
+ 19920 654
= 19921 235
imp 19919 19922
imp 619 19923
all 19924
all 19925
all 19926
spec 670 2865 683
spec 19927 2330 19928
spec 19916 54 19929
spec 19907 19617 19930
spec 19899 0 19931
mp 565 19932 689
+ 2632 2032
= 19934 2632
+ 2642 2043
= 19936 2642
+ 2646 2046
= 19938 19683
imp 19937 19939
imp 924 19940
+ 2653 2055
= 19942 8
+ 2657 2058
= 19944 614
imp 19943 19945
imp 924 19946
all 19947
+ 2665 2071
= 19949 8
+ 2668 2074
= 19951 235
imp 19950 19952
imp 937 19953
all 19954
all 19955
+ 51 19661
+ 19957 945
= 19958 235
imp 19709 19959
imp 937 19960
all 19961
all 19962
all 19963
spec 961 2632 974
spec 19964 2032 19965
spec 19956 54 19966
spec 19948 2632 19967
spec 19941 8 19968
mp 924 19969 980
+ 2694 2099
= 19971 2694
imp 17298 19972
imp 565 19973
+ 2703 2107
= 19975 614
imp 17304 19976
imp 565 19977
all 19978
+ 2711 2116
= 19980 235
imp 17311 19981
imp 619 19982
all 19983
all 19984
spec 19757 2031 19758
spec 19985 54 19986
spec 19979 2031 19987
spec 19974 20 19988
mp 565 19989 689
mp 17296 19990 17415
mp 19935 19970 19991
mp 19892 19933 19992
= 28 19889
+ 526 18540
= 124 19995
+ 19995 0
= 15518 19997
imp 205 19998
imp 19996 19999
= 122 8
= 15543 11
imp 403 20002
imp 20001 20003
all 20004
= 15567 8
+ 15567 20
= 20007 11
imp 205 20008
imp 20006 20009
all 20010
all 20011
spec 212 28 406
spec 20012 8 20013
spec 20005 19889 20014
spec 20000 17206 20015
= 124 0
+ 18536 17205
+ 2865 17204
= 20019 2865
+ 18540 17210
= 20021 18540
+ 18543 17213
= 20023 19895
imp 20022 20024
imp 924 20025
+ 18548 17219
= 20027 8
+ 18551 17222
= 20029 614
imp 20028 20030
imp 924 20031
all 20032
+ 18557 17229
= 20034 8
+ 18560 17232
= 20036 235
imp 20035 20037
imp 937 20038
all 20039
all 20040
+ 51 19917
+ 20042 945
= 20043 235
imp 19919 20044
imp 937 20045
all 20046
all 20047
all 20048
spec 961 2865 974
spec 20049 17204 20050
spec 20041 54 20051
spec 20033 2865 20052
spec 20026 0 20053
mp 924 20054 980
+ 2646 3734
= 20056 2646
imp 19937 20057
imp 1352 20058
+ 2657 3749
= 20060 1359
imp 19943 20061
imp 1352 20062
all 20063
+ 2668 17274
= 20065 235
imp 19950 20066
imp 1364 20067
all 20068
all 20069
+ 19957 654
= 20071 235
imp 19709 20072
imp 1364 20073
all 20074
all 20075
all 20076
spec 1384 2632 1385
spec 20077 2032 20078
spec 20070 1 20079
spec 20064 2632 20080
spec 20059 8 20081
mp 1352 20082 1391
mp 19935 20083 19991
mp 20020 20055 20084
= 101 18729
+ 18729 0
= 124 20087
imp 93 20088
imp 20086 20089
spec 8510 0 8511
spec 2879 18536 20091
spec 20090 17205 20092
mp 18719 20093 18770
mp 17420 20094 17530
subst 20017 20018 19889 20085 20095
mp 19994 20016 20096
mp 17419 20097 17560
subst 19888 19890 19618 19993 20098
mp 19863 19887 20099
+ 17597 17936
+ 2922 3056
= 20102 19620
+ 17602 17941
= 20104 19627
+ 17606 17945
= 20106 19631
imp 20105 20107
imp 1352 20108
+ 17612 17951
= 20110 8
+ 17616 17955
= 20112 1359
imp 20111 20113
imp 1352 20114
all 20115
+ 17624 17966
= 20117 8
+ 17628 17973
= 20119 235
imp 20118 20120
imp 1364 20121
all 20122
all 20123
spec 17648 3056 17649
spec 20124 1 20125
spec 20116 19620 20126
spec 20109 0 20127
mp 1352 20128 1391
+ 2633 1758
= 20130 19619
+ 2643 1774
= 20132 19626
+ 2647 1778
= 20134 19684
imp 20133 20135
imp 1352 20136
+ 2654 1791
= 20138 8
+ 2658 1795
= 20140 1359
imp 20139 20141
imp 1352 20142
all 20143
+ 17623 17965
= 20145 8
+ 17672 18019
= 20147 235
imp 20146 20148
imp 1364 20149
all 20150
all 20151
spec 17688 1758 17689
spec 20152 1 20153
spec 20144 19619 20154
spec 20137 8 20155
mp 1352 20156 1391
+ 2459 1757
= 20158 19272
+ 2471 1773
= 20160 19285
+ 2695 1835
= 20162 19728
imp 20161 20163
imp 1352 20164
+ 2484 1790
= 20166 8
+ 2704 1844
= 20168 1359
imp 20167 20169
imp 1352 20170
all 20171
+ 2498 17964
= 20173 8
+ 17709 18057
= 20175 235
imp 20174 20176
imp 1364 20177
all 20178
all 20179
spec 17725 1757 17726
spec 20180 1 20181
spec 20172 19272 20182
spec 20165 20 20183
mp 1352 20184 1391
+ 2567 1880
= 20186 19449
imp 19767 20187
imp 565 20188
+ 2574 1889
= 20190 614
imp 19773 20191
imp 565 20192
all 20193
+ 2582 18095
= 20195 235
imp 19780 20196
imp 619 20197
all 20198
all 20199
spec 17759 1756 17760
spec 20200 54 20201
spec 20194 1756 20202
spec 20189 101 20203
mp 565 20204 689
mp 19765 20205 19857
mp 20159 20185 20206
mp 20131 20157 20207
mp 20103 20129 20208
= 15423 17802
imp 1404 20210
imp 17801 20211
= 15435 11
imp 1410 20213
imp 5467 20214
all 20215
spec 5479 225 5480
spec 20216 17597 20217
spec 20212 17936 20218
mp 17799 20219 17861
mp 18223 20220 18325
subst 19866 20101 19621 20209 20221
mp 19862 20100 20222
subst 19616 19622 19275 19861 20223
mp 19592 19615 20224
+ 553 568
+ 529 20226
+ 551 20227
+ 217 20228
+ 550 20229
+ 51 20230
+ 15941 20231
+ 3606 20230
= 20233 19280
+ 542 597
+ 530 20235
+ 552 20236
+ 551 20237
+ 217 20238
+ 15947 20239
= 20240 19292
+ 51 20239
+ 15951 20242
= 20243 19296
imp 20241 20244
imp 1352 20245
+ 566 622
+ 531 20247
+ 553 20248
+ 552 20249
+ 551 20250
+ 15958 20251
= 20252 8
+ 51 20251
+ 15962 20254
= 20255 1359
imp 20253 20256
imp 1352 20257
all 20258
+ 595 646
+ 573 20260
+ 542 20261
+ 553 20262
+ 552 20263
+ 15971 20264
= 20265 8
+ 51 20264
+ 15975 20267
= 20268 235
imp 20266 20269
imp 1364 20270
all 20271
all 20272
+ 15654 1
+ 644 20274
+ 620 20275
+ 595 20276
+ 566 20277
+ 542 20278
+ 553 20279
+ 20280 101
= 20281 8
+ 51 20280
+ 20283 654
= 20284 235
imp 20282 20285
imp 1364 20286
all 20287
all 20288
all 20289
spec 1384 3606 1385
spec 20290 20230 20291
spec 20273 1 20292
spec 20259 19280 20293
spec 20246 0 20294
mp 1352 20295 1391
+ 3317 20229
= 20297 19279
+ 3330 20238
= 20299 19291
+ 51 20238
+ 3333 20301
= 20302 19360
imp 20300 20303
imp 1352 20304
+ 3344 20250
= 20306 8
+ 51 20250
+ 3347 20308
= 20309 1359
imp 20307 20310
imp 1352 20311
all 20312
+ 15970 20263
= 20314 8
+ 51 20263
+ 16026 20316
= 20317 235
imp 20315 20318
imp 1364 20319
all 20320
all 20321
+ 20279 101
= 20323 8
+ 51 20279
+ 20325 654
= 20326 235
imp 20324 20327
imp 1364 20328
all 20329
all 20330
all 20331
spec 1384 3317 1385
spec 20332 20229 20333
spec 20322 1 20334
spec 20313 19279 20335
spec 20305 8 20336
mp 1352 20337 1391
+ 3316 20228
= 20339 19278
+ 3329 20237
= 20341 19290
+ 51 20237
+ 3383 20343
= 20344 19405
imp 20342 20345
imp 1352 20346
+ 3343 20249
= 20348 8
+ 51 20249
+ 3391 20350
= 20351 1359
imp 20349 20352
imp 1352 20353
all 20354
+ 5665 20262
= 20356 8
+ 51 20262
+ 16064 20358
= 20359 235
imp 20357 20360
imp 1364 20361
all 20362
all 20363
+ 20278 101
= 20365 8
+ 51 20278
+ 20367 654
= 20368 235
imp 20366 20369
imp 1364 20370
all 20371
all 20372
all 20373
spec 1384 3316 1385
spec 20374 20228 20375
spec 20364 1 20376
spec 20355 19278 20377
spec 20347 20 20378
mp 1352 20379 1391
+ 3315 20227
= 20381 19277
+ 3328 20236
= 20383 19289
+ 51 20236
+ 3425 20385
= 20386 19450
imp 20384 20387
imp 1352 20388
+ 3342 20248
= 20390 8
+ 51 20248
+ 3433 20392
= 20393 1359
imp 20391 20394
imp 1352 20395
all 20396
+ 5664 20261
= 20398 8
+ 51 20261
+ 5750 20400
= 20401 235
imp 20399 20402
imp 1364 20403
all 20404
all 20405
+ 20277 101
= 20407 8
+ 51 20277
+ 20409 654
= 20410 235
imp 20408 20411
imp 1364 20412
all 20413
all 20414
all 20415
spec 1384 3315 1385
spec 20416 20227 20417
spec 20406 1 20418
spec 20397 19277 20419
spec 20389 101 20420
mp 1352 20421 1391
+ 3314 20226
= 20423 19276
+ 3327 20235
= 20425 19288
+ 55 20235
+ 3465 20427
= 20428 19492
imp 20426 20429
imp 924 20430
+ 3341 20247
= 20432 8
+ 55 20247
+ 3473 20434
= 20435 614
imp 20433 20436
imp 924 20437
all 20438
+ 5663 20260
= 20440 8
+ 55 20260
+ 5789 20442
= 20443 235
imp 20441 20444
imp 937 20445
all 20446
all 20447
+ 20276 101
= 20449 8
+ 51 20276
+ 20451 945
= 20452 235
imp 20450 20453
imp 937 20454
all 20455
all 20456
all 20457
spec 961 3314 974
spec 20458 20226 20459
spec 20448 54 20460
spec 20439 19276 20461
spec 20431 116 20462
mp 924 20463 980
+ 3313 568
= 20465 4062
+ 3326 597
= 20467 4074
+ 51 597
+ 3496 20469
= 20470 19531
imp 20468 20471
imp 1352 20472
+ 3340 622
= 20474 8
+ 51 622
+ 3504 20476
= 20477 1359
imp 20475 20478
imp 1352 20479
all 20480
+ 5662 646
= 20482 8
+ 51 646
+ 5828 20484
= 20485 235
imp 20483 20486
imp 1364 20487
all 20488
all 20489
+ 20275 101
= 20491 8
+ 51 20275
+ 20493 654
= 20494 235
imp 20492 20495
imp 1364 20496
all 20497
all 20498
all 20499
spec 1384 3313 1385
spec 20500 568 20501
spec 20490 1 20502
spec 20481 4062 20503
spec 20473 225 20504
mp 1352 20505 1391
= 5850 603
+ 3535 888
= 20508 4267
imp 20507 20509
imp 924 20510
+ 3543 897
= 20512 614
imp 5858 20513
imp 924 20514
all 20515
+ 5661 645
= 20517 8
+ 5867 907
= 20519 235
imp 20518 20520
imp 937 20521
all 20522
all 20523
+ 20274 101
= 20525 8
+ 51 20274
+ 20527 945
= 20528 235
imp 20526 20529
imp 937 20530
all 20531
all 20532
all 20533
spec 961 3312 974
spec 20534 567 20535
spec 20524 54 20536
spec 20516 574 20537
spec 20511 224 20538
mp 924 20539 980
spec 5884 246 5904
mp 565 20541 689
mp 924 20542 980
mp 5845 20540 20543
mp 20466 20506 20544
mp 20424 20464 20545
mp 20382 20422 20546
mp 20340 20380 20547
mp 20298 20338 20548
mp 20234 20296 20549
= 15424 20231
= 262 18426
= 15484 0
+ 18426 0
= 15485 20554
imp 20553 20555
imp 20552 20556
= 268 8
= 15496 0
= 15497 11
imp 20559 20560
imp 20558 20561
all 20562
= 301 8
+ 301 20
= 20565 11
imp 205 20566
imp 20564 20567
all 20568
all 20569
spec 212 246 406
spec 20570 15424 20571
spec 20563 15941 20572
spec 20557 20231 20573
mp 16225 20574 18532
+ 550 4972
+ 51 20576
+ 20577 16903
+ 20576 3582
= 20579 20230
+ 217 4982
+ 20581 16908
= 20582 20239
+ 51 20581
+ 20584 16912
= 20585 20242
imp 20583 20586
imp 1352 20587
+ 551 4993
+ 20589 16918
= 20590 8
+ 51 20589
+ 20592 16922
= 20593 1359
imp 20591 20594
imp 1352 20595
all 20596
+ 552 5006
+ 20598 16929
= 20599 8
+ 51 20598
+ 20601 16933
= 20602 235
imp 20600 20603
imp 1364 20604
all 20605
all 20606
+ 3756 16940
+ 620 20608
+ 602 20609
+ 566 20610
+ 542 20611
+ 553 20612
+ 20613 101
= 20614 8
+ 51 20613
+ 20616 654
= 20617 235
imp 20615 20618
imp 1364 20619
all 20620
all 20621
all 20622
spec 1384 20576 1385
spec 20623 3582 20624
spec 20607 1 20625
spec 20597 20230 20626
spec 20588 0 20627
mp 1352 20628 1391
+ 4972 2462
= 20630 20229
+ 4982 2474
= 20632 20238
+ 51 4982
+ 20634 2478
= 20635 20301
imp 20633 20636
imp 1352 20637
+ 4993 2487
= 20639 8
+ 51 4993
+ 20641 2491
= 20642 1359
imp 20640 20643
imp 1352 20644
all 20645
+ 5006 3355
= 20647 8
+ 51 5006
+ 20649 3358
= 20650 235
imp 20648 20651
imp 1364 20652
all 20653
all 20654
+ 20612 101
= 20656 8
+ 51 20612
+ 20658 654
= 20659 235
imp 20657 20660
imp 1364 20661
all 20662
all 20663
all 20664
spec 1384 4972 1385
spec 20665 2462 20666
spec 20655 1 20667
spec 20646 20229 20668
spec 20638 8 20669
mp 1352 20670 1391
+ 4971 2461
= 20672 20228
+ 4981 2473
= 20674 20237
+ 5034 2529
= 20676 20343
imp 20675 20677
imp 1352 20678
+ 4992 2486
= 20680 8
+ 5042 2538
= 20682 1359
imp 20681 20683
imp 1352 20684
all 20685
+ 5005 3354
= 20687 8
+ 5051 3400
= 20689 235
imp 20688 20690
imp 1364 20691
all 20692
all 20693
+ 20611 101
= 20695 8
+ 51 20611
+ 20697 654
= 20698 235
imp 20696 20699
imp 1364 20700
all 20701
all 20702
all 20703
spec 1384 4971 1385
spec 20704 2461 20705
spec 20694 1 20706
spec 20686 20228 20707
spec 20679 20 20708
mp 1352 20709 1391
+ 4970 1752
= 20711 20227
+ 4980 1768
= 20713 20236
+ 5076 2568
= 20715 20385
imp 20714 20716
imp 1352 20717
+ 4991 1785
= 20719 8
+ 5084 2575
= 20721 1359
imp 20720 20722
imp 1352 20723
all 20724
+ 5004 1803
= 20726 8
+ 5093 3440
= 20728 235
imp 20727 20729
imp 1364 20730
all 20731
all 20732
+ 20610 101
= 20734 8
+ 51 20610
+ 20736 654
= 20737 235
imp 20735 20738
imp 1364 20739
all 20740
all 20741
all 20742
spec 1384 4970 1385
spec 20743 1752 20744
spec 20733 1 20745
spec 20725 20227 20746
spec 20718 101 20747
mp 1352 20748 1391
+ 1054 1751
= 20750 20226
+ 1073 1767
= 20752 20235
+ 5118 1924
= 20754 20427
imp 20753 20755
imp 565 20756
+ 1093 1784
= 20758 8
+ 5126 1933
= 20760 614
imp 20759 20761
imp 565 20762
all 20763
+ 5003 1802
= 20765 8
+ 5135 1943
= 20767 235
imp 20766 20768
imp 619 20769
all 20770
all 20771
+ 20609 101
= 20773 8
+ 55 20609
+ 20775 654
= 20776 235
imp 20774 20777
imp 619 20778
all 20779
all 20780
all 20781
spec 670 1054 683
spec 20782 1751 20783
spec 20772 54 20784
spec 20764 20226 20785
spec 20757 116 20786
mp 565 20787 689
+ 1053 1047
= 20789 568
+ 1072 1066
= 20791 597
+ 1276 1963
= 20793 20469
imp 20792 20794
imp 1352 20795
+ 1092 1086
= 20797 8
+ 1285 1970
= 20799 1359
imp 20798 20800
imp 1352 20801
all 20802
+ 4674 1107
= 20804 8
+ 5172 1978
= 20806 235
imp 20805 20807
imp 1364 20808
all 20809
all 20810
+ 20608 101
= 20812 8
+ 51 20608
+ 20814 654
= 20815 235
imp 20813 20816
imp 1364 20817
all 20818
all 20819
all 20820
spec 1384 1053 1385
spec 20821 1047 20822
spec 20811 1 20823
spec 20803 568 20824
spec 20796 225 20825
mp 1352 20826 1391
+ 1321 1320
= 20828 888
imp 17139 20829
imp 565 20830
+ 1330 1329
= 20832 614
imp 2269 20833
imp 565 20834
all 20835
+ 4889 1337
= 20837 235
imp 17148 20838
imp 619 20839
all 20840
all 20841
+ 55 16940
+ 20843 654
= 20844 235
imp 17156 20845
imp 619 20846
all 20847
all 20848
all 20849
spec 670 1052 683
spec 20850 567 20851
spec 20842 54 20852
spec 20836 567 20853
spec 20831 224 20854
mp 565 20855 689
mp 2256 20856 17173
mp 20790 20827 20857
mp 20751 20788 20858
mp 20712 20749 20859
mp 20673 20710 20860
mp 20631 20671 20861
mp 20580 20629 20862
= 15423 20577
+ 550 20581
= 15435 20865
+ 20865 0
= 15484 20867
imp 2603 20868
imp 20866 20869
= 15495 8
= 15496 11
imp 2603 20872
imp 20871 20873
all 20874
= 15570 8
+ 15570 20
= 20877 11
imp 205 20878
imp 20876 20879
all 20880
all 20881
spec 212 15423 406
spec 20882 54 20883
spec 20875 20577 20884
spec 20870 16903 20885
+ 17598 17937
+ 3138 3204
= 20888 20576
+ 17603 17942
= 20890 20581
+ 17607 17946
= 20892 20584
imp 20891 20893
imp 1352 20894
+ 17613 17952
= 20896 8
+ 17617 17956
= 20898 1359
imp 20897 20899
imp 1352 20900
all 20901
+ 17625 17970
= 20903 8
+ 17629 17974
= 20905 235
imp 20904 20906
imp 1364 20907
all 20908
all 20909
+ 602 16942
+ 566 20911
+ 542 20912
+ 553 20913
+ 20914 101
= 20915 8
+ 51 20914
+ 20917 654
= 20918 235
imp 20916 20919
imp 1364 20920
all 20921
all 20922
all 20923
spec 1384 3138 1385
spec 20924 3204 20925
spec 20910 1 20926
spec 20902 20576 20927
spec 20895 0 20928
mp 1352 20929 1391
= 5247 4982
+ 1467 1080
= 20932 20634
imp 20931 20933
imp 1352 20934
+ 1484 1100
= 20936 1359
imp 5256 20937
imp 1352 20938
all 20939
+ 5266 17969
= 20941 8
+ 5269 18020
= 20943 235
imp 20942 20944
imp 1364 20945
all 20946
all 20947
+ 20913 101
= 20949 8
+ 51 20913
+ 20951 654
= 20952 235
imp 20950 20953
imp 1364 20954
all 20955
all 20956
all 20957
spec 1384 1447 1385
spec 20958 1057 20959
spec 20948 1 20960
spec 20940 4972 20961
spec 20935 8 20962
mp 1352 20963 1391
= 5291 4981
= 5293 5034
imp 20965 20966
imp 1352 20967
= 5300 1359
imp 5299 20969
imp 1352 20970
all 20971
+ 5265 17968
= 20973 8
+ 5308 18058
= 20975 235
imp 20974 20976
imp 1364 20977
all 20978
all 20979
+ 20912 101
= 20981 8
+ 51 20912
+ 20983 654
= 20984 235
imp 20982 20985
imp 1364 20986
all 20987
all 20988
all 20989
spec 1384 1446 1385
spec 20990 1056 20991
spec 20980 1 20992
spec 20972 4971 20993
spec 20968 20 20994
mp 1352 20995 1391
= 5330 4980
= 5332 5076
imp 20997 20998
imp 1352 20999
= 5339 1359
imp 5338 21001
imp 1352 21002
all 21003
+ 5264 17967
= 21005 8
+ 5347 18096
= 21007 235
imp 21006 21008
imp 1364 21009
all 21010
all 21011
+ 20911 101
= 21013 8
+ 51 20911
+ 21015 654
= 21016 235
imp 21014 21017
imp 1364 21018
all 21019
all 21020
all 21021
spec 1384 1445 1385
spec 21022 1055 21023
spec 21012 1 21024
spec 21004 4970 21025
spec 21000 101 21026
mp 1352 21027 1391
= 5369 1073
= 5371 5118
imp 21029 21030
imp 565 21031
= 5378 614
imp 5377 21033
imp 565 21034
all 21035
+ 2068 5003
= 21037 8
+ 5384 18134
= 21039 235
imp 21038 21040
imp 619 21041
all 21042
all 21043
+ 55 16942
+ 21045 654
= 21046 235
imp 17092 21047
imp 619 21048
all 21049
all 21050
all 21051
spec 670 1444 683
spec 21052 1054 21053
spec 21044 54 21054
spec 21036 1054 21055
spec 21032 116 21056
mp 565 21057 689
= 5408 1276
imp 18157 21059
imp 1352 21060
= 5415 1359
imp 5414 21062
imp 1352 21063
all 21064
+ 2239 5172
= 21066 235
imp 18167 21067
imp 1364 21068
all 21069
all 21070
spec 17132 1053 17133
spec 21071 1 21072
spec 21065 1053 21073
spec 21061 225 21074
mp 1352 21075 1391
mp 5401 21076 18215
mp 5364 21058 21077
mp 5325 21028 21078
mp 5286 20996 21079
mp 5241 20964 21080
mp 20889 20930 21081
= 225 17863
+ 17863 0
= 15435 21084
imp 1410 21085
imp 21083 21086
= 15495 11
imp 3589 21088
imp 5473 21089
all 21090
= 7379 11
imp 205 21092
imp 18230 21093
all 21094
all 21095
spec 212 116 406
spec 21096 224 21097
spec 21091 17598 21098
spec 21087 17937 21099
mp 17798 21100 17930
mp 18222 21101 18420
subst 19872 20887 20577 21082 21102
mp 20864 20886 21103
mp 17181 21104 17593
subst 20553 20578 20231 20863 21105
mp 20551 20575 21106
subst 15507 20232 19281 20550 21107
mp 19591 20225 21108
subst 19258 19282 19066 19590 21109
mp 19257 19271 21110
subst 19064 19067 15600 19256 21111
spec 215 15528 406
subst 19061 19062 15600 21112 21113
mp 19037 19060 21114
= 1 17204
spec 6159 17204 6160
= 1 2032
spec 6164 2032 6165
= 1 2031
spec 6169 2031 6170
= 1 2030
spec 6174 2030 6175
= 1 1444
spec 6179 1444 6180
= 1 1443
spec 6184 1443 6185
= 1 1052
spec 6189 1052 6190
= 1 3035
imp 4027 21130
spec 17582 1 17583
spec 21131 1 21132
mp 6187 21133 6193
mp 21128 21129 21134
mp 21126 21127 21135
mp 21124 21125 21136
mp 21122 21123 21137
mp 21120 21121 21138
mp 21118 21119 21139
mp 21116 21117 21140
mp 19036 21115 21141
subst 15599 18780 15600 19035 21142
subst 15599 15600 15590 18778 21143
mp 15596 15597 21144
intro 21145
mp 15542 15594 21146
+ 15532 0
= 21148 15519
imp 21149 83
all 21150
imp 21151 83
+ 15550 0
= 21153 15544
imp 21154 83
all 21155
imp 21156 83
+ 15544 8
= 15556 21158
imp 21159 83
all 21160
imp 21161 83
imp 6492 21162
imp 21157 21163
+ 15925 0
= 21165 15569
imp 21166 83
all 21167
imp 21168 83
+ 15927 0
+ 15569 8
= 21170 21171
imp 21172 83
all 21173
imp 21174 83
imp 97 21175
imp 21169 21176
all 21177
+ 1014 13777
+ 268 301
+ 21179 21180
+ 21181 319
+ 21182 0
= 21183 101
imp 21184 83
all 21185
imp 21186 83
+ 21182 20
+ 21188 0
= 21189 124
imp 21190 83
all 21191
imp 21192 83
imp 97 21193
imp 21187 21194
all 21195
all 21196
spec 133 15589 406
spec 21197 15527 21198
spec 21178 148 21199
spec 21164 15471 21200
= 13961 15423
imp 21202 83
all 21203
imp 21204 83
+ 15531 0
= 21206 15518
imp 21207 83
all 21208
imp 21209 83
+ 15549 0
= 21211 15543
imp 21212 83
all 21213
imp 21214 83
+ 15543 8
= 21153 21216
imp 21217 83
all 21218
imp 21219 83
imp 13974 21220
imp 21215 21221
+ 15924 0
= 21223 15568
imp 21224 83
all 21225
imp 21226 83
+ 16240 0
+ 15568 8
= 21228 21229
imp 21230 83
all 21231
imp 21232 83
imp 97 21233
imp 21227 21234
all 21235
+ 21181 0
= 21237 101
imp 21238 83
all 21239
imp 21240 83
+ 21181 20
+ 21242 0
= 21243 124
imp 21244 83
all 21245
imp 21246 83
imp 97 21247
imp 21241 21248
all 21249
all 21250
spec 133 15588 406
spec 21251 29 21252
spec 21236 246 21253
spec 21222 15437 21254
= 13881 20
imp 21256 83
all 21257
imp 21258 83
+ 15530 0
= 21260 124
imp 21261 83
all 21262
imp 21263 83
+ 15548 0
= 21265 122
imp 21266 83
all 21267
imp 21268 83
= 13895 8
imp 21270 83
all 21271
imp 21272 83
+ 122 8
= 21211 21274
imp 21275 83
all 21276
imp 21277 83
imp 21273 21278
imp 21269 21279
+ 15922 0
= 21281 15567
imp 21282 83
all 21283
imp 21284 83
+ 16584 0
+ 15567 8
= 21286 21287
imp 21288 83
all 21289
imp 21290 83
imp 97 21291
imp 21285 21292
all 21293
+ 21179 0
= 21295 101
imp 21296 83
all 21297
imp 21298 83
+ 21179 20
+ 21300 0
= 21301 124
imp 21302 83
all 21303
imp 21304 83
imp 97 21305
imp 21299 21306
all 21307
all 21308
spec 133 15587 406
spec 21309 28 21310
spec 21294 6238 21311
spec 21280 8 21312
= 13859 8
imp 21314 83
all 21315
imp 21316 83
+ 310 0
= 21318 101
imp 21319 83
all 21320
imp 21321 83
+ 448 0
= 21323 116
imp 21324 83
all 21325
imp 21326 83
= 13864 8
imp 21328 83
all 21329
imp 21330 83
= 21265 8541
imp 21332 83
all 21333
imp 21334 83
imp 21331 21335
imp 21327 21336
+ 472 0
= 21338 225
imp 21339 83
all 21340
imp 21341 83
+ 16891 0
= 21343 6397
imp 21344 83
all 21345
imp 21346 83
imp 97 21347
imp 21342 21348
all 21349
+ 1014 0
= 21351 101
imp 21352 83
all 21353
imp 21354 83
+ 1014 20
+ 21356 0
= 21357 124
imp 21358 83
all 21359
imp 21360 83
imp 97 21361
imp 21355 21362
all 21363
all 21364
spec 133 15362 406
spec 21365 20 21366
spec 21350 471 21367
spec 21337 0 21368
= 21323 8
imp 21370 83
all 21371
imp 21372 83
imp 16901 21373
spec 99 15362 406
spec 21374 20 21375
mp 15381 21376 406
mp 21322 21369 21377
imp 10639 21331
spec 99 471 406
spec 21379 0 21380
mp 14963 21381 406
mp 21317 21378 21382
mp 21264 21313 21383
imp 16572 21273
spec 99 6238 406
spec 21385 8 21386
mp 10622 21387 406
mp 21259 21384 21388
mp 21210 21255 21389
= 246 15437
imp 3589 13974
spec 99 246 406
spec 21392 15437 21393
= 0 15423
refl 15437
law 21396
subst 21395 15437 246 406 21397
mp 21391 21394 21398
mp 21205 21390 21399
mp 21152 21201 21400
mp 15515 21401 406
mp 15538 21147 21402
mp 15526 15529 21403
intro 21404
mp 15516 15517 21405
mp 15494 15511 21406
s 15485
+ 21408 0
= 21409 101
imp 21410 83
all 21411
imp 21412 83
imp 21413 83
s 15497
+ 21415 0
= 21416 8
imp 21417 83
all 21418
imp 21419 83
imp 21420 83
imp 21421 15506
spec 202 15471 406
spec 21422 20 21423
+ 15532 101
s 21425
+ 21426 0
= 21427 21425
imp 21428 83
all 21429
imp 21430 83
+ 15589 20
spec 161 21432 406
+ 15519 21408
+ 21434 0
= 21435 21425
imp 21436 83
all 21437
imp 21438 83
= 21427 21434
imp 21440 83
all 21441
imp 21442 83
+ 15550 116
s 21444
+ 21445 0
+ 15544 21415
= 21446 21447
imp 21448 83
all 21449
imp 21450 83
+ 21447 0
= 21452 8
imp 21453 83
all 21454
imp 21455 83
= 21446 8
imp 21457 83
all 21458
imp 21459 83
imp 21456 21460
imp 21451 21461
+ 15925 225
s 21463
+ 21464 0
= 21465 20
imp 21466 83
all 21467
imp 21468 83
= 21465 8
imp 21470 83
all 21471
imp 21472 83
imp 97 21473
imp 21469 21474
all 21475
s 15471
+ 15527 21477
s 21432
spec 114 21479 406
spec 21476 21478 21480
spec 21462 21432 21481
+ 21479 1
= 21483 21478
spec 21441 1 406
+ 21426 1
= 21486 0
= 0 21434
= 21434 0
+ 553 582
+ 529 21490
+ 551 21491
+ 217 21492
+ 550 21493
+ 51 21494
+ 19275 21495
+ 19274 21494
= 21497 4025
+ 542 3726
+ 530 21499
+ 552 21500
+ 551 21501
+ 217 21502
+ 19287 21503
= 21504 15617
+ 51 21503
+ 19295 21506
= 21507 15622
imp 21505 21508
imp 565 21509
+ 566 3741
+ 531 21511
+ 553 21512
+ 552 21513
+ 551 21514
+ 19303 21515
= 21516 8
+ 51 21515
+ 19311 21518
= 21519 614
imp 21517 21520
imp 565 21521
all 21522
+ 595 3758
+ 573 21524
+ 542 21525
+ 553 21526
+ 552 21527
+ 19320 21528
= 21529 8
+ 51 21528
+ 19328 21531
= 21532 235
imp 21530 21533
imp 619 21534
all 21535
all 21536
spec 19348 21494 19349
spec 21537 54 21538
spec 21523 4025 21539
spec 21510 0 21540
mp 565 21541 689
+ 19273 21493
= 21543 586
+ 19286 21502
= 21545 3730
+ 51 21502
+ 19359 21547
= 21548 3733
imp 21546 21549
imp 565 21550
+ 19302 21514
= 21552 8
+ 51 21514
+ 19367 21554
= 21555 614
imp 21553 21556
imp 565 21557
all 21558
+ 19319 21527
= 21560 8
+ 51 21527
+ 19376 21562
= 21563 235
imp 21561 21564
imp 619 21565
all 21566
all 21567
spec 19393 21493 19394
spec 21568 54 21569
spec 21559 586 21570
spec 21551 8 21571
mp 565 21572 689
+ 19272 21492
= 21574 585
+ 19285 21501
= 21576 3729
+ 51 21501
+ 19404 21578
= 21579 3789
imp 21577 21580
imp 565 21581
+ 19301 21513
= 21583 8
+ 51 21513
+ 19412 21585
= 21586 614
imp 21584 21587
imp 565 21588
all 21589
+ 19318 21526
= 21591 8
+ 51 21526
+ 19421 21593
= 21594 235
imp 21592 21595
imp 619 21596
all 21597
all 21598
spec 19438 21492 19439
spec 21599 54 21600
spec 21590 585 21601
spec 21582 20 21602
mp 565 21603 689
+ 1756 21491
= 21605 584
+ 1772 21500
= 21607 3728
+ 51 21500
+ 19449 21609
= 21610 3830
imp 21608 21611
imp 565 21612
+ 1789 21512
= 21614 8
+ 51 21512
+ 19457 21616
= 21617 614
imp 21615 21618
imp 565 21619
all 21620
+ 17963 21525
= 21622 8
+ 51 21525
+ 19466 21624
= 21625 235
imp 21623 21626
imp 619 21627
all 21628
all 21629
spec 19481 21491 19482
spec 21630 54 21631
spec 21621 584 21632
spec 21613 101 21633
mp 565 21634 689
+ 1755 21490
= 21636 583
+ 1771 21499
= 21638 3727
+ 55 21499
+ 1925 21640
= 21641 3871
imp 21639 21642
imp 924 21643
+ 1788 21511
= 21645 8
+ 55 21511
+ 1934 21647
= 21648 614
imp 21646 21649
imp 924 21650
all 21651
+ 17962 21524
= 21653 8
+ 55 21524
+ 18133 21655
= 21656 235
imp 21654 21657
imp 937 21658
all 21659
all 21660
spec 19520 21490 19521
spec 21661 54 21662
spec 21652 583 21663
spec 21644 116 21664
mp 924 21665 980
+ 1443 582
= 21667 582
+ 1459 3726
= 21669 3726
+ 51 3726
+ 1964 21671
= 21672 3912
imp 21670 21673
imp 565 21674
+ 1476 3741
= 21676 8
+ 51 3741
+ 1971 21678
= 21679 614
imp 21677 21680
imp 565 21681
all 21682
+ 2067 3758
= 21684 8
+ 51 3758
+ 18168 21686
= 21687 235
imp 21685 21688
imp 619 21689
all 21690
all 21691
spec 18182 582 18183
spec 21692 54 21693
spec 21683 582 21694
spec 21675 225 21695
mp 565 21696 689
+ 1052 581
= 21698 581
+ 1071 3725
= 21700 3725
+ 1679 3953
= 21702 3953
imp 21701 21703
imp 924 21704
+ 1091 3740
= 21706 8
+ 1685 3961
= 21708 614
imp 21707 21709
imp 924 21710
all 21711
+ 2066 3757
= 21713 8
+ 2278 3970
= 21715 235
imp 21714 21716
imp 937 21717
all 21718
all 21719
spec 18208 581 18209
spec 21720 54 21721
spec 21712 581 21722
spec 21705 224 21723
mp 924 21724 980
+ 1353 928
= 21726 928
imp 10568 21727
imp 924 21728
= 10567 8
= 21726 614
imp 21730 21731
imp 924 21732
all 21733
= 21726 235
imp 21730 21735
imp 937 21736
all 21737
all 21738
spec 4922 532 4923
spec 21739 54 21740
spec 21734 532 21741
spec 21729 246 21742
mp 924 21743 980
mp 10568 21744 10605
mp 21699 21725 21745
mp 21668 21697 21746
mp 21637 21666 21747
mp 21606 21635 21748
mp 21575 21604 21749
mp 21544 21573 21750
mp 21498 21542 21751
= 21477 21495
= 21408 0
= 21434 19595
imp 21754 21755
imp 19594 21756
= 21415 0
= 21447 11
imp 21758 21759
imp 19599 21760
all 21761
spec 19611 21477 19612
spec 21762 19275 21763
spec 21757 21495 21764
mp 19592 21765 20224
+ 54 15471
+ 54 15485
= 21768 0
+ 16903 19281
+ 3582 19280
= 21771 21494
+ 16908 19292
= 21773 21503
+ 16912 19296
= 21775 21506
imp 21774 21776
imp 1352 21777
+ 16918 19308
= 21779 8
+ 16922 19312
= 21781 1359
imp 21780 21782
imp 1352 21783
all 21784
+ 16929 19325
= 21786 8
+ 16933 19329
= 21788 235
imp 21787 21789
imp 1364 21790
all 21791
all 21792
spec 18577 19280 18578
spec 21793 1 21794
spec 21785 21494 21795
spec 21778 0 21796
mp 1352 21797 1391
+ 2462 19279
= 21799 21493
+ 2474 19291
= 21801 21502
+ 2478 19360
= 21803 21547
imp 21802 21804
imp 1352 21805
+ 2487 19307
= 21807 8
+ 2491 19368
= 21809 1359
imp 21808 21810
imp 1352 21811
all 21812
+ 3355 19324
= 21814 8
+ 3358 19377
= 21816 235
imp 21815 21817
imp 1364 21818
all 21819
all 21820
spec 18614 19279 18615
spec 21821 1 21822
spec 21813 21493 21823
spec 21806 8 21824
mp 1352 21825 1391
+ 2461 19278
= 21827 21492
+ 2473 19290
= 21829 21501
+ 2529 19405
= 21831 21578
imp 21830 21832
imp 1352 21833
+ 2486 19306
= 21835 8
+ 2538 19413
= 21837 1359
imp 21836 21838
imp 1352 21839
all 21840
+ 3354 19323
= 21842 8
+ 3400 19422
= 21844 235
imp 21843 21845
imp 1364 21846
all 21847
all 21848
spec 16738 19278 16739
spec 21849 1 21850
spec 21841 21492 21851
spec 21834 20 21852
mp 1352 21853 1391
+ 1752 19277
= 21855 21491
+ 1768 19289
= 21857 21500
+ 2568 19450
= 21859 21609
imp 21858 21860
imp 1352 21861
+ 1785 19305
= 21863 8
+ 2575 19458
= 21865 1359
imp 21864 21866
imp 1352 21867
all 21868
+ 1803 19322
= 21870 8
+ 3440 19467
= 21872 235
imp 21871 21873
imp 1364 21874
all 21875
all 21876
spec 18681 19277 18682
spec 21877 1 21878
spec 21869 21491 21879
spec 21862 101 21880
mp 1352 21881 1391
+ 1751 19276
= 21883 21490
+ 1767 19288
= 21885 21499
+ 1924 19492
= 21887 21640
imp 21886 21888
imp 924 21889
+ 1784 19304
= 21891 8
+ 1933 19499
= 21893 614
imp 21892 21894
imp 924 21895
all 21896
+ 1802 19321
= 21898 8
+ 1943 19507
= 21900 235
imp 21899 21901
imp 937 21902
all 21903
all 21904
spec 16807 19276 16808
spec 21905 54 21906
spec 21897 21490 21907
spec 21890 116 21908
mp 924 21909 980
+ 1963 19531
= 21911 21671
imp 19205 21912
imp 1352 21913
+ 1970 19538
= 21915 1359
imp 4249 21916
imp 1352 21917
all 21918
+ 1978 19546
= 21920 235
imp 19214 21921
imp 1364 21922
all 21923
all 21924
spec 16836 4062 16837
spec 21925 1 21926
spec 21919 582 21927
spec 21914 225 21928
mp 1352 21929 1391
mp 4234 21930 19250
mp 21884 21910 21931
mp 21856 21882 21932
mp 21828 21854 21933
mp 21800 21826 21934
mp 21772 21798 21935
= 21768 18722
imp 15507 21937
imp 18721 21938
+ 54 15497
= 21940 11
imp 19600 21941
imp 3588 21942
all 21943
spec 3600 15471 3601
spec 21944 16903 21945
spec 21939 19281 21946
mp 17181 21947 17593
mp 19591 21948 21108
subst 21769 21770 21495 21936 21949
spec 215 15471 406
subst 21754 21767 21495 21950 21951
mp 21753 21766 21952
subst 21489 21496 15600 21752 21953
refl 21478
law 21955
subst 21488 21478 15600 21954 21956
= 21479 15600
= 21426 19038
= 21486 19040
imp 4027 21960
imp 21959 21961
= 21445 8
+ 21445 1
= 21964 11
imp 4027 21965
imp 21963 21966
all 21967
= 21464 8
+ 21464 20
= 21970 11
imp 205 21971
imp 21969 21972
all 21973
all 21974
spec 212 21479 406
spec 21975 1 21976
spec 21968 15600 21977
spec 21962 18779 21978
= 21426 0
+ 54 21432
+ 54 21425
= 21982 0
= 21432 19066
= 21425 0
= 21982 18722
imp 21985 21986
imp 18721 21987
= 21444 0
+ 54 21444
= 21990 11
imp 21989 21991
imp 3588 21992
all 21993
spec 3600 21432 3601
spec 21994 16903 21995
spec 21988 19066 21996
mp 17181 21997 17593
+ 15605 18536
+ 15604 2865
= 22000 19065
+ 15613 18540
= 22002 19070
+ 15619 18543
= 22004 19073
imp 22003 22005
imp 565 22006
+ 15627 18548
= 22008 8
+ 15632 18551
= 22010 614
imp 22009 22011
imp 565 22012
all 22013
+ 15641 18557
= 22015 8
+ 15646 18560
= 22017 235
imp 22016 22018
imp 619 22019
all 22020
all 22021
spec 15671 2865 15672
spec 22022 54 22023
spec 22014 19065 22024
spec 22007 0 22025
mp 565 22026 689
+ 15603 2632
= 22028 4066
+ 15612 2642
= 22030 4078
+ 15682 2646
= 22032 4081
imp 22031 22033
imp 565 22034
+ 15626 2653
= 22036 8
+ 15690 2657
= 22038 614
imp 22037 22039
imp 565 22040
all 22041
+ 15640 2665
= 22043 8
+ 15699 2668
= 22045 235
imp 22044 22046
imp 619 22047
all 22048
all 22049
spec 15716 2632 15717
spec 22050 54 22051
spec 22042 4066 22052
spec 22035 8 22053
mp 565 22054 689
+ 4065 2031
= 22056 4065
+ 4077 2042
= 22058 4077
+ 15727 2694
= 22060 4125
imp 22059 22061
imp 924 22062
+ 4090 2054
= 22064 8
+ 15735 2703
= 22066 614
imp 22065 22067
imp 924 22068
all 22069
+ 15639 2070
= 22071 8
+ 15744 2711
= 22073 235
imp 22072 22074
imp 937 22075
all 22076
all 22077
spec 15761 2031 15762
spec 22078 54 22079
spec 22070 4065 22080
spec 22063 20 22081
mp 924 22082 980
= 4415 4076
+ 4164 2141
= 22085 4164
imp 22084 22086
imp 565 22087
+ 4172 2149
= 22089 614
imp 4424 22090
imp 565 22091
all 22092
+ 4345 2069
= 22094 8
+ 15780 2158
= 22096 235
imp 22095 22097
imp 619 22098
all 22099
all 22100
spec 15796 2030 15797
spec 22101 54 22102
spec 22093 4064 22103
spec 22088 101 22104
mp 565 22105 689
= 4456 4075
= 4458 4203
imp 22107 22108
imp 565 22109
= 4465 614
imp 4464 22111
imp 565 22112
all 22113
+ 4344 2068
= 22115 8
+ 4473 2200
= 22117 235
imp 22116 22118
imp 619 22119
all 22120
all 22121
spec 15828 1444 15829
spec 22122 54 22123
spec 22114 4063 22124
spec 22110 116 22125
mp 565 22126 689
= 4495 4074
= 4497 4242
imp 22128 22129
imp 565 22130
= 4504 614
imp 4503 22132
imp 565 22133
all 22134
+ 4343 2067
= 22136 8
+ 4512 2239
= 22138 235
imp 22137 22139
imp 619 22140
all 22141
all 22142
spec 15860 1443 15861
spec 22143 54 22144
spec 22135 4062 22145
spec 22131 225 22146
mp 565 22147 689
= 4534 603
= 4536 4267
imp 22149 22150
imp 565 22151
= 4543 614
imp 4542 22153
imp 565 22154
all 22155
+ 4342 2066
= 22157 8
+ 4551 2278
= 22159 235
imp 22158 22160
imp 619 22161
all 22162
all 22163
spec 15892 1052 15893
spec 22164 54 22165
spec 22156 574 22166
spec 22152 224 22167
mp 565 22168 689
spec 4568 246 4588
mp 565 22170 689
mp 565 22171 689
mp 4529 22169 22172
mp 4490 22148 22173
mp 4451 22127 22174
mp 4409 22106 22175
mp 22057 22083 22176
mp 22029 22055 22177
mp 22001 22027 22178
= 21425 15913
imp 403 22180
imp 15912 22181
= 21444 11
imp 1715 22183
imp 15917 22184
all 22185
spec 15932 20 15933
spec 22186 15605 22187
spec 22182 18536 22188
mp 15910 22189 18534
mp 18719 22190 18770
subst 21985 21999 19066 22179 22191
mp 21984 21998 22192
subst 21983 19067 15600 19256 22193
spec 215 21432 406
subst 21980 21981 15600 22194 22195
mp 21958 21979 22196
mp 19036 22197 21141
subst 21487 18780 15600 19035 22198
subst 21487 15600 21478 21957 22199
mp 21484 21485 22200
intro 22201
mp 21443 21482 22202
+ 15519 0
= 22204 15532
imp 22205 83
all 22206
imp 22207 83
+ 15544 0
= 22209 15550
imp 22210 83
all 22211
imp 22212 83
+ 15550 8
= 21452 22214
imp 22215 83
all 22216
imp 22217 83
imp 21420 22218
imp 22213 22219
+ 15569 0
= 22221 15925
imp 22222 83
all 22223
imp 22224 83
+ 19606 0
+ 15925 8
= 22226 22227
imp 22228 83
all 22229
imp 22230 83
imp 97 22231
imp 22225 22232
all 22233
+ 224 116
+ 22235 225
+ 22236 15570
+ 22237 0
= 22238 101
imp 22239 83
all 22240
imp 22241 83
+ 22237 20
+ 22243 0
= 22244 124
imp 22245 83
all 22246
imp 22247 83
imp 97 22248
imp 22242 22249
all 22250
all 22251
spec 133 15527 406
spec 22252 15589 22253
spec 22234 21477 22254
spec 22220 20 22255
+ 15423 0
= 22257 262
imp 22258 83
all 22259
imp 22260 83
+ 15518 0
= 22262 15531
imp 22263 83
all 22264
imp 22265 83
+ 15543 0
= 22267 15549
imp 22268 83
all 22269
imp 22270 83
+ 15435 0
= 22272 8
imp 22273 83
all 22274
imp 22275 83
+ 15549 8
= 22209 22277
imp 22278 83
all 22279
imp 22280 83
imp 22276 22281
imp 22271 22282
+ 15568 0
= 22284 15924
imp 22285 83
all 22286
imp 22287 83
+ 19878 0
+ 15924 8
= 22289 22290
imp 22291 83
all 22292
imp 22293 83
imp 97 22294
imp 22288 22295
all 22296
+ 22236 0
= 22298 101
imp 22299 83
all 22300
imp 22301 83
+ 22236 20
+ 22303 0
= 22304 124
imp 22305 83
all 22306
imp 22307 83
imp 97 22308
imp 22302 22309
all 22310
all 22311
spec 133 29 406
spec 22312 15588 22313
spec 22297 15437 22314
spec 22283 246 22315
= 28 10000
imp 22317 83
all 22318
imp 22319 83
+ 124 0
= 22321 15530
imp 22322 83
all 22323
imp 22324 83
= 123 15548
imp 22326 83
all 22327
imp 22328 83
+ 15548 8
= 22267 22330
imp 22331 83
all 22332
imp 22333 83
imp 110 22334
imp 22329 22335
+ 15567 0
= 22337 15922
imp 22338 83
all 22339
imp 22340 83
+ 20007 0
+ 15922 8
= 22342 22343
imp 22344 83
all 22345
imp 22346 83
imp 97 22347
imp 22341 22348
all 22349
+ 22235 0
= 22351 101
imp 22352 83
all 22353
imp 22354 83
+ 22235 20
+ 22356 0
= 22357 124
imp 22358 83
all 22359
imp 22360 83
imp 97 22361
imp 22355 22362
all 22363
all 22364
spec 133 28 406
spec 22365 15587 22366
spec 22350 8 22367
spec 22336 6238 22368
= 11 1013
imp 22370 83
all 22371
imp 22372 83
= 102 310
imp 22374 83
all 22375
imp 22376 83
= 117 448
imp 22378 83
all 22379
imp 22380 83
+ 448 8
= 123 22382
imp 22383 83
all 22384
imp 22385 83
imp 97 22386
imp 22381 22387
= 3082 472
imp 22389 83
all 22390
imp 22391 83
+ 8505 0
+ 472 8
= 22393 22394
imp 22395 83
all 22396
imp 22397 83
imp 97 22398
imp 22392 22399
all 22400
= 3233 101
imp 22402 83
all 22403
imp 22404 83
= 7370 124
imp 22406 83
all 22407
imp 22408 83
imp 97 22409
imp 22405 22410
all 22411
all 22412
spec 133 20 406
spec 22413 15362 22414
spec 22401 0 22415
spec 22388 471 22416
= 20 15362
imp 403 398
spec 99 20 406
spec 22419 15362 22420
= 0 310
refl 15362
law 22423
subst 22422 15362 20 406 22424
mp 22418 22421 22425
mp 22377 22417 22426
= 0 471
spec 99 0 406
spec 98 471 22429
= 0 1013
refl 471
law 22432
subst 22431 471 0 406 22433
mp 22428 22430 22434
mp 22373 22427 22435
mp 22325 22369 22436
= 8 6238
imp 205 110
spec 99 8 406
spec 22439 6238 22440
= 0 10000
refl 6238
law 22443
subst 22442 6238 8 406 22444
mp 22438 22441 22445
mp 22320 22437 22446
mp 22266 22316 22447
imp 19866 22276
spec 99 15437 406
spec 22449 246 22450
mp 15470 22451 406
mp 22261 22448 22452
mp 22208 22256 22453
mp 21413 22454 406
mp 21439 22203 22455
mp 21431 21433 22456
intro 22457
mp 21414 21424 22458
mp 15489 21407 22459
intro 22460
intro 22461
intro 22462
intro 22463
gen 22464
gen 22465
gen 22466
gen 22467
gen 22468
gen 22469
gen 22470
gen 22471
spec 15483 250 22472
spec 15469 8 22473
spec 15453 248 22474
spec 15434 20 22475
spec 15416 247 22476
spec 15399 263 22477
spec 15380 225 22478
spec 15361 224 22479
mp 15344 22480 406
mp 15342 22481 406
mp 15340 22482 406
mp 251 22483 406
mp 264 15338 22484
intro 22485
= 9417 0
* 101 246
* 116 246
+ 246 246
+ 22489 22490
+ 22488 22491
+ 14043 262
+ 22493 262
= 0 22494
= 22494 0
+ 22489 246
+ 22488 22497
+ 22498 246
* 116 262
* 225 262
+ 22501 262
+ 22500 22502
+ 22503 262
= 22504 0
+ 22497 246
+ 22488 22506
+ 22502 262
+ 22500 22508
+ 22500 0
= 22509 22510
+ 22502 0
+ 22501 13961
= 22512 22513
* 224 268
+ 22515 8
+ 22516 0
+ 22515 11
= 22517 22518
all 22519
spec 26 22489 406
spec 22520 246 22521
spec 22514 246 22522
refl 22507
law 22524
subst 22511 22506 22491 22523 22525
+ 22503 0
+ 22500 22512
= 22527 22528
* 225 268
+ 22530 8
+ 22531 0
+ 22530 11
= 22532 22533
all 22534
spec 26 22488 406
spec 22535 22497 22536
spec 22529 246 22537
subst 22505 22507 22492 22526 22538
= 22494 289
= 22493 0
+ 22488 22489
+ 22542 246
+ 22500 22501
+ 22544 0
+ 22501 0
+ 22500 22546
= 22545 22547
spec 22535 22489 22536
spec 22548 246 22549
= 22493 289
= 14043 0
* 471 246
* 1013 0
* 116 0
+ 22555 232
= 22554 22556
* 6397 0
+ 232 59
= 22558 22559
all 22560
spec 80 101 406
spec 22561 116 22562
spec 22557 246 22563
= 14043 7448
= 3082 370
spec 18 116 406
spec 22566 101 22567
refl 250
law 22569
subst 22565 228 471 22568 22570
subst 22552 22553 22542 22564 22571
refl 254
law 22573
subst 22551 250 22542 22572 22574
subst 22541 22543 22498 22550 22575
refl 258
law 22577
subst 22540 254 22498 22576 22578
subst 22496 22499 22492 22539 22579
subst 22495 258 22492 22580 22578
+ 54 471
+ 54 22582
* 22583 246
+ 54 1013
+ 54 22585
* 22586 262
= 22587 0
+ 246 22498
+ 262 22503
= 22590 0
+ 246 22497
+ 22488 22592
+ 262 22502
+ 22500 22594
= 22595 22510
+ 262 22546
= 22597 22513
+ 268 11
+ 8 13970
= 22599 22600
all 22601
spec 37 246 406
spec 22602 22489 22603
spec 22598 246 22604
refl 22593
law 22606
subst 22596 22592 22491 22605 22607
+ 262 22510
+ 22500 13961
= 22609 22610
spec 22602 22488 22603
spec 22611 22497 22612
subst 22591 22593 22492 22608 22613
* 22582 246
+ 573 22615
* 22585 262
+ 602 22617
= 22618 0
+ 246 22615
+ 262 22617
= 22621 13961
= 22617 0
+ 246 22542
+ 262 22544
= 22625 0
+ 246 22489
+ 22488 22627
+ 262 22501
+ 22500 22629
= 22630 22510
= 13961 289
spec 18 246 406
spec 22632 22489 22633
refl 22628
law 22635
subst 22631 22627 22497 22634 22636
spec 22611 22489 22612
subst 22626 22628 22498 22637 22638
+ 573 22553
* 1013 262
+ 602 22641
= 22642 0
+ 246 22553
+ 262 22641
= 22645 13961
refl 22644
law 22647
subst 22646 22553 22542 22564 22648
+ 0 22641
= 22642 22650
refl 22640
law 22652
subst 22651 573 246 18457 22653
subst 22643 22644 22624 22649 22654
* 22585 0
+ 55 22554
= 22656 22657
* 11570 0
+ 55 59
= 22659 22660
all 22661
spec 80 54 406
spec 22662 471 22663
spec 22658 246 22664
subst 22623 22640 22624 22655 22665
subst 22623 22624 22498 22639 22666
refl 22620
law 22668
subst 22622 22615 22498 22667 22669
+ 0 22617
= 22618 22671
refl 22616
law 22673
subst 22672 573 246 18457 22674
subst 22619 22620 22589 22670 22675
* 22586 0
+ 55 22656
= 22677 22678
spec 22662 22582 22663
spec 22679 246 22680
subst 22588 22616 22589 22676 22681
subst 22588 22589 22492 22614 22682
= 9417 7448
= 275 0
+ 22582 54
+ 22585 54
= 22687 0
+ 54 472
+ 54 1014
= 22690 214
= 1014 0
+ 101 6922
+ 116 214
+ 54 117
= 22694 22695
+ 225 11
+ 8 3082
= 22697 22698
all 22699
spec 37 101 406
spec 22700 54 22701
spec 22696 116 22702
+ 116 54
+ 101 22704
+ 225 54
+ 116 22706
= 22707 117
spec 22566 54 22567
refl 22705
law 22710
subst 22708 22704 6922 22709 22711
+ 116 3082
= 13859 22713
+ 6397 0
= 22715 22697
all 22716
spec 26 101 406
spec 22717 116 22718
spec 22714 54 22719
subst 22692 22705 22693 22712 22720
subst 22692 22693 22582 22703 22721
refl 22689
law 22723
subst 22691 472 22582 22722 22724
+ 22585 0
+ 54 13859
= 22726 22727
+ 11570 0
+ 54 11
= 22729 22730
all 22731
spec 26 54 406
spec 22732 471 22733
spec 22728 54 22734
subst 22688 22689 22583 22725 22735
s 22582
= 0 22687
+ 22582 1
s 22739
+ 22585 1
s 22741
= 22742 165
add0 22582
law 22744
refl 22740
law 22746
subst 22743 22739 22582 22745 22747
addS 22582 1
law 22749
subst 22688 22740 22737 22748 22750
refl 22686
law 22752
subst 22738 22686 22737 22751 22753
= 275 165
= 266 0
= 0 1014
+ 471 1
s 22758
+ 1013 1
s 22760
= 22761 165
add0 471
law 22763
refl 22759
law 22765
subst 22762 22758 471 22764 22766
addS 471 1
law 22768
subst 22692 22759 7567 22767 22769
refl 472
law 22771
subst 22757 472 7567 22770 22772
= 266 165
refl 252
law 22775
subst 22774 228 471 22568 22776
subst 22756 7567 472 22773 22777
subst 22756 472 22582 22722 22778
refl 256
law 22780
subst 22755 252 22582 22779 22781
subst 22685 22737 22686 22754 22782
subst 22685 22686 22583 22736 22783
refl 257
law 22785
subst 22684 256 22583 22784 22786
subst 22487 22584 22492 22683 22787
subst 22487 22492 258 22581 22788
mp 259 22486 22789
intro 22790
= 288 0
= 0 22493
subst 22793 254 22498 22576 22574
subst 7449 252 22582 22779 7451
subst 22792 22615 22498 22667 22795
subst 22792 22498 254 22794 22796
mp 255 22791 22797
intro 22798
= 15354 0
= 0 14043
subst 22801 250 22542 22572 22570
+ 22489 22488
+ 0 22501
= 22546 22804
spec 18 22489 406
spec 22805 22488 22806
+ 22489 248
+ 22501 15351
= 22809 22546
* 262 0
= 22811 7448
spec 66 246 406
spec 22812 101 22813
refl 22808
law 22815
subst 22810 248 22488 22814 22816
+ 0 15351
= 15354 22818
spec 22812 116 22813
refl 249
law 22821
subst 22819 247 22489 22820 22822
subst 22800 22808 22803 22817 22823
subst 22800 22803 22542 22807 22824
subst 22800 22542 250 22802 22825
mp 251 22799 22826
intro 22827
intro 22828
intro 22829
intro 22830
intro 22831
intro 22832
gen 22833
gen 22834
gen 22835
gen 22836
gen 22837
gen 22838
gen 22839
gen 22840
gen 22841
intro 22842
* 246 8
+ 22844 225
* 224 8
+ 22846 116
+ 22845 22847
= 22848 0
* 226 0
+ 22850 228
+ 15305 265
= 22852 0
+ 70 228
+ 137 265
+ 137 0
= 22855 22856
refl 22854
law 22858
subst 22857 228 8 406 22859
+ 64 265
= 22852 22861
refl 22851
law 22863
subst 22862 226 20 406 22864
subst 22853 22854 235 22860 22865
* 0 225
* 0 224
+ 22868 471
+ 22867 22869
= 0 22852
+ 22867 22868
+ 22872 471
* 8 224
* 8 246
+ 22874 22875
+ 22876 0
+ 22875 0
+ 22874 22878
= 22877 22879
* 20 246
+ 22881 8
+ 22882 0
+ 22881 11
= 22883 22884
all 22885
spec 26 22867 406
spec 22886 22868 22887
spec 22880 471 22888
+ 22872 228
+ 22876 265
= 22891 22877
refl 22890
law 22893
subst 22892 228 471 22568 22894
+ 0 265
= 22852 22896
= 15305 0
* 6238 0
* 10000 8
= 22900 0
+ 232 230
+ 22846 22844
= 22903 0
+ 22867 230
+ 22874 22844
+ 22874 0
= 22906 22907
* 246 0
* 0 246
= 22909 22910
spec 66 224 406
spec 22911 0 22912
refl 22905
law 22914
subst 22908 230 22868 22913 22915
+ 0 22844
= 22903 22917
= 230 22868
spec 66 225 406
spec 22919 0 22920
refl 22902
law 22922
subst 22918 232 22867 22921 22923
subst 22904 22905 22872 22916 22924
* 10000 0
+ 230 22909
= 22926 22927
+ 246 8
* 22929 0
+ 22909 59
= 22930 22931
all 22932
spec 80 225 406
spec 22933 224 22934
spec 22928 0 22935
subst 22901 22902 22872 22925 22936
= 15305 64
+ 0 246
= 386 22939
spec 18 224 406
spec 22940 225 22941
refl 22850
law 22943
subst 22938 226 6238 22942 22944
subst 22898 22899 22872 22937 22945
subst 22897 22850 22872 22946 22864
subst 22853 22890 22873 22895 22947
subst 22853 22873 22870 22889 22948
subst 22871 22851 22870 22949 22864
+ 22868 116
+ 22867 101
+ 22951 22952
+ 22875 225
+ 22874 116
+ 22954 22955
= 22956 0
+ 22867 471
+ 22868 22958
+ 22875 22907
= 22960 22879
* 20 262
+ 22962 11
+ 22962 0
+ 8 22964
= 22963 22965
all 22966
spec 37 22868 406
spec 22967 22867 22968
spec 22961 471 22969
+ 116 22952
+ 22868 22971
+ 225 22955
+ 22875 22973
= 22974 22878
= 22973 0
+ 22867 228
+ 22874 265
= 22978 22907
refl 22977
law 22980
subst 22979 228 471 22568 22981
+ 225 22907
+ 22874 3082
= 22983 22984
+ 224 11
+ 8 3233
= 22986 22987
all 22988
spec 37 116 406
spec 22989 22867 22990
spec 22985 101 22991
subst 22976 22977 22958 22982 22992
refl 22972
law 22994
subst 22975 22971 22958 22993 22995
+ 22954 0
+ 22875 3082
= 22997 22998
+ 22962 8
+ 23000 0
= 23001 22963
all 23002
spec 26 22868 406
spec 23003 116 23004
spec 22999 22952 23005
subst 22957 22972 22959 22996 23006
subst 22957 22959 22870 22970 23007
+ 22951 233
+ 22954 22847
= 23010 22997
= 22847 7468
refl 233
law 23013
subst 23012 232 22867 22921 23014
refl 23009
law 23016
subst 23011 233 22952 23015 23017
+ 0 22847
= 22848 23019
= 22845 370
refl 231
law 23022
subst 23021 230 22868 22913 23023
refl 234
law 23025
subst 23020 231 22951 23024 23026
subst 22849 23009 22953 23018 23027
subst 22849 22953 22870 23008 23028
subst 22849 22870 22851 22950 23029
subst 22849 22851 235 22866 23030
intro 23031
intro 23032
gen 23033
gen 23034
gen 23035
gen 23036
gen 23037
gen 23038
gen 23039
mp 245 22843 23040
intro 23041
+ 551 8
= 0 23043
= 23043 0
spec 6 0 406
= 23043 16
refl 218
law 23048
subst 23047 217 1 2420 23049
subst 23045 5 0 23046 23050
subst 23044 218 0 23051 23049
subst 205 0 218 23052 406
intro 23053
gen 23054
gen 23055
gen 23056
mp 223 23042 23057
intro 23058
= 9 0
spec 18 0 406
spec 17 54 23061
+ 8 54
= 0 23063
= 23063 0
s 2
s 2893
= 23067 165
refl 23066
law 23069
subst 23068 2 0 2349 23070
addS 0 1
law 23072
subst 23065 23066 165 23071 23073
refl 8806
law 23075
subst 23064 8806 165 23074 23076
subst 23060 8806 214 23062 23077
gen 23078
mp 216 23059 23079
intro 23080
= 228 0
= 447 28
refl 309
law 23084
subst 23083 20 0 406 23085
+ 0 101
= 228 23087
refl 206
law 23089
subst 23088 101 8 406 23090
subst 23082 309 11 23086 23091
intro 23092
intro 23093
gen 23094
gen 23095
gen 23096
gen 23097
mp 213 23081 23098
intro 23099
imp 176 83
spec 198 0 406
spec 197 8 23102
mp 23101 23103 406
mp 184 406 23104
intro 23105
dne 23106
intro 23107
gen 23108
gen 23109
mp 203 23100 23110
intro 23111
= 0 8
imp 23113 83
spec 187 0 406
spec 186 8 23115
imp 110 83
= 11 101
imp 23118 83
all 23119
imp 23120 83
imp 23117 23121
spec 178 8 406
spec 23122 0 23123
mp 172 23124 406
mp 176 23116 23125
spec 22439 0 22440
refl 0
law 23128
subst 23113 0 8 406 23129
mp 93 23127 23130
mp 97 406 23131
intro 23132
mp 23114 23126 23133
intro 23134
gen 23135
gen 23136
mp 199 23112 23137
intro 23138
= 149 20
imp 23140 83
all 23141
imp 23142 83
spec 161 8 406
= 6481 20
imp 23145 83
all 23146
imp 23147 83
imp 97 13813
imp 23148 23149
= 6488 20
imp 23151 83
all 23152
imp 23153 83
imp 97 6492
imp 23154 23155
all 23156
spec 114 9 406
spec 23157 0 23158
spec 23150 8 23159
imp 205 83
imp 23161 13813
imp 110 23162
spec 187 8 406
spec 23163 0 23164
mp 97 23165 406
mp 180 23166 406
mp 184 23160 23167
mp 176 23168 406
mp 23143 23144 23169
intro 23170
dne 23171
intro 23172
intro 23173
gen 23174
gen 23175
mp 192 23139 23176
intro 23177
spec 170 0 406
mp 164 23179 406
= 6488 101
imp 23181 83
all 23182
imp 23183 83
spec 23182 0 406
+ 6487 8
= 23186 0
= 0 101
= 0 122
refl 124
law 23190
subst 23189 124 20 406 23191
refl 20
law 23193
subst 23188 20 124 23192 23194
= 23186 117
= 0 20
refl 8
law 23198
subst 23197 8 165 406 23199
+ 54 23087
+ 101 165
+ 116 9
= 0 23203
= 23203 0
+ 101 214
+ 116 11570
= 23207 0
= 14982 214
= 117 7468
spec 18 101 406
spec 23210 0 23211
refl 14981
law 23213
subst 23209 102 23087 23212 23214
spec 22696 0 22702
subst 23208 14981 23201 23215 23216
= 23203 117
refl 23202
law 23219
subst 23218 165 214 23078 23220
subst 23205 23206 23201 23217 23221
subst 23204 23202 23201 23222 23220
+ 943 0
+ 6922 8
= 23225 0
+ 6922 0
= 23227 22695
spec 22732 101 22733
spec 23228 0 23229
subst 23226 14981 23201 23215 23230
= 23186 16
+ 101 54
spec 23210 54 23211
= 0 22704
= 22704 0
s 3154
s 3077
= 23238 165
refl 23237
law 23240
subst 23239 3154 101 3156 23241
addS 101 1
law 23243
subst 23236 23237 6480 23242 23244
refl 23233
law 23246
subst 23235 23233 6480 23245 23247
subst 6771 23233 943 23234 23248
refl 6481
law 23250
subst 23232 6480 943 23249 23251
subst 23187 23224 23201 23231 23252
subst 23187 23201 23202 23223 23253
subst 23196 165 8 23200 23254
subst 23187 124 20 23195 23255
mp 23145 23185 23256
intro 23257
mp 23184 406 23258
intro 23259
gen 23260
mp 168 23180 23261
intro 23262
dne 23263
mp 23148 406 23264
intro 23265
= 101 102
subst 23113 0 1 406 23129
= 0 3154
refl 2935
law 23270
subst 23269 2935 20 2937 23271
subst 23267 1 0 23268 23272
subst 403 28 8 406 23273
mp 40 406 23274
intro 23275
dne 23276
mp 23148 406 23277
intro 23278
mp 164 23266 23279
intro 23280
dne 23281
mp 23148 406 23282
intro 23283
gen 23284
mp 96 406 23285
intro 23286
dne 23287
intro 23288
intro 23289
gen 23290
gen 23291
mp 188 23178 23292
intro 23293
= 11 148
imp 23295 83
all 23296
imp 23297 83
imp 200 23298
all 23299
imp 178 23300
all 23301
imp 91 83
= 11 1
imp 23304 83
all 23305
imp 23306 83
imp 23303 23307
all 23308
ind 178
spec 91 0 406
mp 91 406 23311
intro 23312
dne 23313
intro 23314
gen 23315
mp 23309 23310 23316
= 28 6480
imp 23318 83
all 23319
imp 23320 83
= 11 6487
imp 23322 83
all 23323
imp 23324 83
spec 155 0 406
spec 154 20 23326
imp 14072 402
spec 23328 0 406
= 6488 9
imp 23330 83
all 23331
imp 23332 83
imp 398 23333
spec 155 20 406
spec 23334 0 23335
mp 110 23336 406
subst 6492 165 8 23200 23337
mp 23148 406 23338
intro 23339
mp 23117 23329 23340
mp 23121 23327 23341
subst 23325 165 8 23200 23342
mp 23321 406 23343
intro 23344
gen 23345
mp 168 23180 23346
intro 23347
dne 23348
mp 23298 406 23349
intro 23350
= 11 6480
imp 23352 83
all 23353
imp 23354 83
spec 91 9 406
subst 23355 1 0 23268 23356
mp 23298 406 23357
intro 23358
mp 164 23351 23359
intro 23360
dne 23361
intro 23362
gen 23363
intro 23364
gen 23365
mp 23302 23317 23366
mp 179 23294 23367
intro 23368
= 165 1
imp 23370 83
= 9 165
imp 23372 83
all 23373
imp 23374 83
imp 23371 23375
imp 170 23376
all 23377
imp 6187 83
= 1 165
imp 23380 83
all 23381
imp 23382 83
imp 23379 23383
ind 170
mp 6187 406 6193
intro 23386
dne 23387
intro 23388
mp 23384 23385 23389
= 165 165
spec 23373 0 406
refl 165
law 23393
mp 23391 23392 23394
intro 23395
intro 23396
intro 23397
gen 23398
mp 23378 23390 23399
mp 171 23369 23400
intro 23401
nz 0
law 23403
+ 8 165
= 23405 2893
+ 0 9
= 23407 2
= 9 1
imp 23408 23409
+ 0 148
= 23411 16
= 148 8
imp 23412 23413
all 23414
spec 49 165 406
spec 23415 1 23416
spec 23410 8 23417
+ 20 9
= 23419 0
+ 148 8
= 23421 0
= 0 2935
refl 2893
law 23424
subst 23423 2893 8 2895 23425
subst 23422 8 2893 23426 406
= 0 23421
+ 3595 8
= 23429 0
+ 54 21
= 23431 214
= 28 45
spec 18 8 406
spec 23433 0 23434
refl 22730
law 23436
subst 23432 11 16 23435 23437
+ 3595 0
+ 54 28
= 23439 23440
spec 22732 8 22733
spec 23441 0 23442
subst 23430 22730 7739 23438 23443
= 23421 16
spec 23433 54 23434
+ 20 54
= 0 23447
= 23447 0
s 2935
= 23450 165
refl 23067
law 23452
subst 23451 2893 8 2895 23453
addS 8 1
law 23455
subst 23449 23067 9 23454 23456
refl 23063
law 23458
subst 23448 23063 9 23457 23459
subst 10296 23063 11570 23446 23460
refl 10
law 23462
subst 23445 9 11570 23461 23463
subst 23422 22729 7739 23444 23464
subst 23428 10 7739 23465 23463
+ 8 214
+ 20 11570
= 23468 0
+ 20 214
= 23470 23440
+ 101 11
+ 8 102
= 23472 23473
all 23474
spec 37 8 406
spec 23475 54 23476
spec 23471 0 23477
subst 23469 22730 7739 23438 23478
= 23419 28
refl 23405
law 23481
subst 23480 165 214 23078 23482
subst 23420 23467 7739 23479 23483
subst 23420 7739 10 23466 23484
subst 23420 10 2893 23427 23485
mp 23406 23418 23486
mp 23370 23404 23487
mp 83 406 23488
intro 23489
gen 23490
mp 159 406 23491
intro 23492
dne 23493
intro 23494
gen 23495
mp 162 23402 23496
intro 23497
= 6481 148
imp 23499 83
all 23500
imp 23501 83
spec 23500 0 406
+ 6480 8
= 23504 165
= 0 124
refl 28
law 23507
subst 23506 28 8 406 23508
subst 23197 8 28 23509 23199
= 23504 0
+ 54 45
s 28
s 124
= 0 23514
= 23514 0
+ 45 54
= 299 0
+ 0 3595
= 23467 22730
spec 37 0 406
spec 36 54 23521
spec 23520 20 23522
+ 0 23447
+ 8 23233
= 23525 11
= 102 23087
spec 18 20 406
spec 23527 54 23528
refl 23524
law 23530
subst 23526 23447 3595 23529 23531
+ 298 0
= 23533 23473
spec 26 0 406
spec 25 20 23535
spec 23534 54 23536
subst 23518 23524 23519 23532 23537
subst 23518 23519 23512 23523 23538
s 45
= 0 299
+ 45 1
s 23542
+ 298 1
s 23544
= 23545 165
add0 45
law 23547
refl 23543
law 23549
subst 23546 23542 45 23548 23550
addS 45 1
law 23552
subst 23518 23543 23540 23551 23553
refl 23517
law 23555
subst 23541 23517 23540 23554 23556
= 23514 165
spec 23527 0 23528
refl 23513
law 23560
subst 23558 28 45 23559 23561
subst 23516 23540 23517 23557 23562
subst 23516 23517 23512 23539 23563
subst 23515 23513 23512 23564 23561
+ 943 8
= 23566 0
+ 54 124
= 23568 214
refl 23440
law 23570
subst 23569 28 45 23559 23571
= 23224 14981
spec 22732 20 22733
spec 23573 0 23574
subst 23567 23440 23512 23572 23575
= 23504 16
= 0 23233
= 23233 0
= 23237 165
refl 23450
law 23581
subst 23580 2935 20 2937 23582
addS 20 1
law 23584
subst 23579 23450 148 23583 23585
refl 23447
law 23587
subst 23578 23447 148 23586 23588
subst 6767 23447 3595 23529 23589
refl 149
law 23591
subst 23577 148 3595 23590 23592
subst 23511 23439 23512 23576 23593
subst 23511 23512 23513 23565 23594
subst 23505 28 8 23510 23595
mp 150 23503 23596
intro 23597
mp 23502 406 23598
intro 23599
gen 23600
mp 96 406 23601
intro 23602
dne 23603
intro 23604
gen 23605
gen 23606
mp 156 23498 23607
intro 23608
* 225 101
+ 23610 0
= 23611 135
imp 23612 83
all 23613
imp 23614 83
* 224 116
+ 23616 0
= 23617 23610
imp 23618 83
all 23619
imp 23620 83
* 8 101
+ 23622 22555
+ 23610 23623
= 23624 135
spec 23619 23623 406
* 20 116
+ 23627 64
+ 23616 23628
* 0 101
= 23629 23630
= 0 5474
refl 6397
law 23633
subst 23632 6397 116 406 23634
subst 6456 116 6397 23635 6458
* 5474 8
+ 23627 23637
+ 23616 23638
* 5474 0
= 23639 23640
= 0 8541
refl 102
law 23643
subst 23642 102 20 406 23644
subst 23188 20 102 23645 23194
= 23639 0
* 101 225
+ 23622 23648
+ 22867 23649
+ 64 23650
* 6397 102
* 5474 8541
= 0 23653
= 23653 0
* 358 23087
+ 20 224
* 23657 343
= 23658 0
+ 64 23622
+ 22867 23648
+ 23660 23661
* 8 20
+ 23663 23627
* 116 224
+ 22874 23665
+ 23664 23666
= 23667 0
+ 23622 23661
+ 64 23669
+ 23627 23666
+ 23663 23671
+ 23663 0
= 23672 23673
+ 23627 22907
+ 23627 0
+ 22874 23676
= 23675 23677
+ 23648 11
+ 23648 0
+ 8 23680
= 23679 23681
all 23682
spec 37 23622 406
spec 23683 22867 23684
spec 23678 23648 23685
refl 23670
law 23687
subst 23674 23669 23650 23686 23688
+ 23664 0
+ 23663 23676
= 23690 23691
* 20 101
+ 23693 8
+ 23694 0
+ 23693 11
= 23695 23696
all 23697
spec 26 64 406
spec 23698 23622 23699
spec 23692 23661 23700
subst 23668 23670 23651 23689 23701
* 8 23087
* 225 23087
+ 23703 23704
* 20 343
* 224 343
+ 23706 23707
= 23708 0
+ 23660 23704
+ 23664 23707
= 23711 23690
= 23707 0
+ 232 23610
+ 22846 23616
= 23715 0
+ 22867 23610
+ 22874 23616
= 23718 22907
spec 22919 101 22920
refl 23717
law 23721
subst 23719 23610 23648 23720 23722
+ 0 23616
= 23715 23724
refl 23714
law 23726
subst 23725 232 22867 22921 23727
subst 23716 23717 23661 23723 23728
* 224 11
+ 22846 230
= 23730 23731
* 246 11
+ 22844 22909
= 23733 23734
all 23735
spec 74 225 406
spec 23736 0 23737
spec 23732 101 23738
subst 23713 23714 23661 23729 23739
refl 23710
law 23741
subst 23712 23704 23661 23740 23742
+ 0 23707
= 23708 23744
= 23706 0
+ 59 23622
+ 69 23627
+ 0 23627
= 23748 23749
* 0 20
= 70 23751
spec 66 8 406
spec 23752 0 23753
refl 23747
law 23755
subst 23750 59 64 23754 23756
* 101 11
* 101 0
+ 137 23759
= 23758 23760
all 23761
spec 74 8 406
spec 23762 0 23763
spec 72 101 23764
subst 23746 23747 23660 23757 23765
refl 23705
law 23767
subst 23745 23703 23660 23766 23768
subst 23709 23710 23662 23743 23769
* 23657 0
+ 70 230
= 23771 23772
* 124 0
+ 23759 59
= 23774 23775
all 23776
spec 80 8 406
spec 23777 225 23778
spec 23773 23087 23779
subst 23659 23705 23662 23770 23780
subst 23659 23662 23651 23702 23781
* 358 102
* 23657 8541
= 23784 23771
refl 23783
law 23786
subst 23785 102 23087 23212 23787
* 0 8541
= 23653 23789
= 3233 15345
spec 18 225 406
spec 23791 8 23792
refl 23652
law 23794
subst 23790 6397 358 23793 23795
subst 23655 23783 23656 23788 23796
subst 23655 23656 23651 23782 23797
subst 23654 23652 23651 23798 23795
+ 22867 23622
+ 64 23800
+ 23648 23801
+ 22874 23627
+ 23663 23803
+ 23665 23804
= 23805 0
+ 23648 23800
+ 64 23807
+ 23665 23803
+ 23663 23809
= 23810 23673
= 23809 0
+ 23648 23622
+ 22867 23813
+ 23665 23627
+ 22874 23815
= 23816 22907
+ 23665 0
+ 0 23665
= 23818 23819
spec 18 23648 406
spec 23820 23622 23821
refl 23814
law 23823
subst 23817 23813 23649 23822 23824
+ 23665 22907
+ 22874 23818
= 23826 23827
* 225 246
+ 23829 11
+ 23829 0
+ 8 23831
= 23830 23832
all 23833
spec 37 23648 406
spec 23834 22867 23835
spec 23828 23622 23836
subst 23812 23814 23650 23825 23837
refl 23808
law 23839
subst 23811 23807 23650 23838 23840
+ 23665 23673
+ 23663 23818
= 23842 23843
spec 23834 64 23835
spec 23844 23800 23845
subst 23806 23808 23651 23841 23846
+ 23622 22558
+ 23648 23848
+ 23665 23638
= 23850 23818
= 23638 0
+ 64 22867
+ 23622 23853
+ 23663 22874
+ 23627 23855
= 23856 0
+ 23622 22867
+ 64 23858
+ 23627 22874
+ 23663 23860
= 23861 23673
= 23676 23749
spec 18 23622 406
spec 23863 22867 23864
refl 23859
law 23866
subst 23862 23858 23800 23865 23867
+ 23627 23673
= 23869 23691
spec 23683 64 23684
spec 23870 22867 23871
subst 23857 23859 23801 23868 23872
= 23638 23676
= 23637 0
* 358 0
* 23657 8
= 23877 0
+ 59 232
+ 69 22846
= 23880 0
+ 64 232
+ 23663 22846
= 23883 23673
refl 23882
law 23885
subst 23884 232 22867 22921 23886
+ 0 22846
= 23880 23888
refl 23879
law 23890
subst 23889 59 64 23754 23891
subst 23881 23882 23853 23887 23892
spec 23773 0 23779
subst 23878 23879 23853 23893 23894
= 23637 64
refl 22558
law 23897
subst 23896 6397 358 23793 23898
subst 23875 23876 23853 23895 23899
refl 23848
law 23901
subst 23874 22558 23853 23900 23902
subst 23852 23854 23801 23873 23903
refl 23849
law 23905
subst 23851 23848 23801 23904 23906
+ 0 23638
= 23639 23908
+ 23610 23848
refl 23910
law 23911
subst 23909 23610 23648 23720 23912
subst 23647 23849 23802 23907 23913
subst 23647 23802 23651 23847 23914
subst 23647 23651 23652 23799 23915
subst 23641 102 20 23646 23916
subst 23631 6397 116 23636 23917
mp 23625 23626 23918
intro 23919
mp 23621 406 23920
intro 23921
gen 23922
mp 105 406 23923
intro 23924
dne 23925
mp 23615 406 23926
intro 23927
gen 23928
mp 120 406 23929
intro 23930
dne 23931
intro 23932
intro 23933
gen 23934
gen 23935
gen 23936
gen 23937
mp 147 23609 23938
intro 23939
= 22337 122
imp 23941 83
all 23942
imp 23943 83
= 22351 15567
imp 23945 83
all 23946
imp 23947 83
+ 15567 11
= 23949 122
spec 23946 11 406
+ 22235 21
= 23952 23087
= 23952 7370
= 23952 0
+ 8 15437
+ 0 23956
+ 6397 102
+ 5474 8541
= 0 23959
= 23959 0
+ 358 23087
+ 23657 343
= 23963 0
+ 0 15437
+ 8 23965
spec 23475 0 23476
spec 35 15437 23967
+ 225 23087
+ 8 23969
+ 224 343
+ 20 23971
= 23972 28
= 23971 0
+ 0 15567
+ 8 22235
= 23976 11
spec 23791 101 23792
refl 23975
law 23979
subst 23977 15567 15437 23978 23980
+ 246 11
+ 8 386
= 23982 23983
all 23984
spec 37 225 406
spec 23985 0 23986
spec 22988 101 23987
subst 23974 23975 23965 23981 23988
refl 23970
law 23990
subst 23973 23969 23965 23989 23991
+ 23657 0
+ 20 3233
= 23993 23994
= 22321 23472
all 23996
spec 26 8 406
spec 23997 225 23998
spec 23995 23087 23999
subst 23964 23970 23966 23992 24000
subst 23964 23966 23957 23968 24001
+ 358 102
+ 23657 8541
= 24004 23993
refl 24003
law 24006
subst 24005 102 23087 23212 24007
+ 0 8541
= 23959 24009
refl 23958
law 24011
subst 24010 6397 358 23793 24012
subst 23961 24003 23962 24008 24013
subst 23961 23962 23957 24002 24014
subst 23960 23958 23957 24015 24012
+ 15437 16
+ 15423 309
= 24018 0
+ 0 358
+ 101 24020
+ 8 23657
+ 116 24022
= 24023 0
+ 101 358
+ 0 24025
+ 116 23657
+ 8 24027
= 24028 11
+ 116 28
+ 20 117
= 24030 24031
spec 22700 8 22701
spec 24032 225 24033
refl 24026
law 24035
subst 24029 24025 23956 24034 24036
+ 116 11
+ 8 117
= 24038 24039
spec 22700 0 22701
spec 24040 358 24041
subst 24024 24026 23957 24037 24042
+ 225 16
+ 101 24044
+ 224 309
+ 116 24046
= 24047 117
= 24046 0
+ 0 6397
+ 8 5474
= 24051 11
refl 24050
law 24053
subst 24052 6397 358 23793 24054
spec 22988 8 23987
subst 24049 24050 24020 24055 24056
refl 24045
law 24058
subst 24048 24044 24020 24057 24059
+ 116 3233
= 22257 24061
spec 22717 225 22718
spec 24062 16 24063
subst 24019 24045 24021 24060 24064
subst 24019 24021 23957 24043 24065
+ 15437 11
+ 15423 21
= 24068 22257
refl 24067
law 24070
subst 24069 11 16 23435 24071
+ 0 21
= 23952 24073
refl 23949
law 24075
subst 24074 15567 15437 23978 24076
subst 23955 24067 24017 24072 24077
subst 23955 24017 23957 24066 24078
subst 23955 23957 23958 24016 24079
subst 23954 102 20 23646 24080
subst 23953 6397 116 23636 24081
mp 23950 23951 24082
intro 24083
mp 23948 406 24084
intro 24085
gen 24086
mp 105 406 24087
intro 24088
dne 24089
mp 23944 406 24090
intro 24091
gen 24092
mp 120 406 24093
intro 24094
dne 24095
intro 24096
intro 24097
gen 24098
gen 24099
gen 24100
gen 24101
mp 134 23940 24102
intro 24103
= 117 20
imp 24105 83
all 24106
imp 24107 83
= 3082 101
imp 24109 83
all 24110
imp 24111 83
= 24038 20
spec 24110 11 406
+ 225 21
= 24115 0
= 24115 16
= 0 116
= 0 8505
refl 8541
law 24120
subst 24119 8541 101 406 24121
refl 101
law 24123
subst 24118 101 8541 24122 24124
+ 0 343
+ 8541 0
+ 8505 8
= 0 24128
= 24128 0
+ 343 0
+ 20 225
+ 24132 8
= 24133 0
+ 8 7468
spec 35 116 23967
+ 20 6397
= 24137 28
spec 22566 0 22567
refl 24039
law 24140
subst 24138 117 7468 24139 24141
+ 24132 0
+ 20 3082
= 24143 24144
spec 23997 116 23998
spec 24145 0 24146
subst 24134 24039 24135 24142 24147
subst 24134 24135 24126 24136 24148
= 24128 16
spec 22566 8 22567
refl 24127
law 24152
subst 24150 8541 343 24151 24153
subst 24130 24131 24126 24149 24154
subst 24129 24127 24126 24155 24153
+ 116 16
+ 225 309
= 24158 0
+ 8 8505
= 24160 11
refl 24009
law 24162
subst 24161 8541 343 24151 24163
spec 22989 0 22990
spec 22699 8 24165
subst 24159 24009 24126 24164 24166
= 24115 3082
refl 24038
law 24169
subst 24168 11 16 23435 24170
subst 24116 24157 24126 24167 24171
subst 24116 24126 24127 24156 24172
subst 24117 8541 101 24125 24173
subst 24116 102 20 23646 24174
mp 24113 24114 24175
intro 24176
mp 24112 406 24177
intro 24178
gen 24179
mp 105 406 24180
intro 24181
dne 24182
mp 24108 406 24183
intro 24184
gen 24185
mp 105 406 24186
intro 24187
dne 24188
intro 24189
intro 24190
gen 24191
gen 24192
gen 24193
mp 115 24104 24194
intro 24195
= 2893 0
spec 95 1 406
= 2935 0
subst 24199 8 0 406 2895
mp 24197 24198 24200
intro 24201
intro 24202
gen 24203
gen 24204
mp 100 24196 24205
intro 24206
spec 89 0 406
mp 6 24208 23046
intro 24209
gen 24210
mp 92 24207 24211
intro 24212
spec 84 1 406
mp 3 24214 2349
intro 24215
gen 24216
mp 87 24213 24217
intro 24218
* 206 8
= 24220 0
* 0 21
* 8 206
= 24223 0
+ 23751 64
+ 23622 23663
= 24226 0
+ 70 64
+ 137 23663
= 24229 22856
spec 66 0 406
spec 65 8 24231
refl 24228
law 24233
subst 24230 64 59 24232 24234
+ 0 23663
= 24226 24236
spec 65 20 24231
refl 24225
law 24239
subst 24237 23751 70 24238 24240
subst 24227 24228 77 24235 24241
* 8 102
+ 23622 59
= 24243 24244
spec 74 0 406
spec 73 20 24246
spec 24245 8 24247
subst 24224 24225 77 24242 24248
* 206 0
* 0 206
= 24250 24251
spec 66 21 406
spec 24252 0 24253
subst 24221 24222 77 24249 24254
gen 24255
gen 24256
gen 24257
mp 81 24219 24258
intro 24259
* 20 23405
* 20 165
+ 69 24262
= 24261 24263
imp 72 24264
all 24265
* 8 2
* 8 1
+ 59 24268
= 24267 24269
ind 72
* 20 2893
= 24272 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 24276 24277
* 20 1
= 0 24279
mul0 8
law 24281
refl 24268
law 24283
subst 24280 24268 1 24282 24284
refl 24275
law 24286
subst 24278 1 24268 24285 24287
= 0 24276
add0 59
law 24290
subst 24289 24275 59 24291 24287
subst 24274 24275 24269 24288 24292
= 24272 70
refl 24267
law 24295
subst 24294 2 0 2349 24296
subst 24273 59 24269 24293 24297
mp 24270 24271 24298
* 101 23419
= 24300 0
* 20 12
s 21
* 101 24303
= 24304 0
+ 68 20
* 101 21
+ 24307 101
= 24308 0
+ 71 20
* 101 20
+ 24311 137
+ 24312 101
= 24313 0
+ 70 20
+ 69 24315
+ 137 101
+ 24311 24317
+ 24311 0
= 24318 24319
* 101 9
= 0 24321
mulS 20 0
law 24323
refl 24262
law 24325
subst 24322 24262 24315 24324 24326
refl 24316
law 24328
subst 24320 24315 24262 24327 24329
+ 24312 0
+ 24311 22856
= 24331 24332
* 116 101
+ 24334 8
+ 24335 0
+ 24334 11
= 24336 24337
all 24338
spec 26 69 406
spec 24339 70 24340
spec 24333 20 24341
subst 24314 24316 24263 24330 24342
= 24308 23087
refl 24306
law 24345
subst 24344 68 71 406 24346
subst 24309 24310 24263 24343 24347
mulS 20 11
law 24349
subst 24305 24306 24263 24348 24350
= 24300 23759
addS 8 0
law 24353
refl 24261
law 24355
subst 24352 23405 12 24354 24356
subst 24301 24302 24263 24351 24357
intro 24358
gen 24359
mp 24266 24299 24360
gen 24361
gen 24362
mp 75 24260 24363
intro 24364
* 8 165
* 165 8
= 24366 24367
imp 65 24368
all 24369
* 0 1
= 24371 51
ind 65
= 24268 0
= 0 550
refl 51
law 24376
subst 24375 51 1 2914 24377
mul0 0
law 24379
subst 24374 1 51 24378 24380
mp 24372 24373 24381
* 20 9
= 24383 0
+ 59 8
+ 69 20
= 24386 0
+ 64 8
* 9 20
= 0 24389
spec 62 0 406
spec 61 8 24391
refl 24367
law 24393
subst 24390 24367 24388 24392 24394
= 24386 45
refl 24385
law 24397
subst 24396 59 64 406 24398
subst 24387 24388 24367 24395 24399
mulS 8 0
law 24401
subst 24384 24385 24367 24400 24402
intro 24403
gen 24404
mp 24370 24382 24405
gen 24406
mp 67 24365 24407
intro 24408
* 9 165
+ 24366 165
= 24410 24411
imp 61 24412
all 24413
* 165 1
+ 24371 1
= 24415 24416
ind 61
* 9 1
= 24419 0
+ 24268 1
= 0 24421
add0 24371
law 24423
refl 24416
law 24425
subst 24422 24416 24371 24424 24426
= 0 24268
refl 24371
law 24429
subst 24428 24371 1 24380 24430
subst 4027 24371 24416 24427 24431
mul0 165
law 24433
subst 24420 1 24416 24432 24434
mp 24417 24418 24435
* 148 9
= 24437 0
+ 58 9
* 148 8
+ 24440 148
= 24441 0
+ 60 9
+ 69 8
+ 24444 148
= 24445 0
+ 60 8
s 24447
+ 24444 20
s 24449
= 24450 0
+ 24385 0
s 24452
+ 24386 8
s 24454
= 24455 0
+ 24385 165
+ 24386 9
= 24458 23407
= 0 24383
refl 24366
law 24461
subst 24460 24366 24385 24402 24462
refl 24457
law 24464
subst 24459 24385 24366 24463 24465
= 0 24458
addS 24385 0
law 24468
subst 24467 24457 24453 24469 24465
subst 24456 24457 24411 24466 24470
= 24450 165
+ 24444 0
+ 24277 8
= 24473 24474
+ 24311 8
+ 24476 0
+ 24319 8
= 24477 24478
all 24479
spec 32 59 406
spec 24480 0 24481
spec 24475 8 24482
refl 24448
law 24484
subst 24472 24447 24452 24483 24485
subst 24451 24453 24411 24471 24486
addS 60 8
law 24488
subst 24446 24448 24411 24487 24489
= 24441 23411
refl 24439
law 24492
subst 24491 58 60 406 24493
subst 24442 24443 24411 24490 24494
mulS 9 0
law 24496
subst 24438 24439 24411 24495 24497
intro 24498
gen 24499
mp 24414 24436 24500
gen 24501
mp 63 24409 24502
intro 24503
* 54 165
= 24505 165
imp 56 24506
all 24507
* 54 1
= 24509 1
ind 56
mul0 54
law 24512
mp 24510 24511 24513
* 54 9
= 24515 0
+ 526 54
= 24517 0
s 3555
+ 526 1
s 24520
= 24521 0
s 55
s 526
= 24524 165
refl 24523
law 24526
subst 24525 55 0 406 24527
= 24521 165
add0 55
law 24530
refl 24519
law 24532
subst 24529 3555 55 24531 24533
subst 24522 24523 165 24528 24534
addS 55 1
law 24536
subst 24518 24519 165 24535 24537
mulS 54 0
law 24539
subst 24516 926 165 24538 24540
intro 24541
gen 24542
mp 24508 24514 24543
mp 57 24504 24544
intro 24545
* 1 165
= 24547 1
imp 52 24548
all 24549
* 1 1
= 24551 1
ind 52
mul0 1
law 24554
mp 24552 24553 24555
* 1 9
= 24557 0
+ 550 1
= 24559 0
add0 51
law 24561
subst 24560 51 1 406 24562
mulS 1 0
law 24564
subst 24558 1353 1 24563 24565
intro 24566
gen 24567
mp 24550 24556 24568
mp 53 24546 24569
intro 24570
= 102 28
imp 24572 312
= 117 11
imp 24574 2875
all 24575
spec 43 20 406
spec 24576 8 24577
spec 24573 0 24578
= 298 0
spec 17 8 23061
subst 24580 16 11 24581 406
subst 20017 45 11 24582 23559
mp 39 24579 24583
intro 24584
gen 24585
gen 24586
gen 24587
mp 50 24571 24588
intro 24589
+ 20 165
= 24591 23405
imp 24592 40
imp 41 24593
all 24594
= 2893 2
imp 24596 93
ind 41
subst 24199 2 0 2349 406
subst 205 2893 0 24599 23426
intro 24600
mp 24597 24598 24601
= 23513 12
inj 28 11
law 24604
+ 101 9
= 24606 0
subst 24607 23405 12 24354 406
= 0 24606
addS 20 0
law 24610
refl 24591
law 24612
subst 24609 24591 23513 24611 24613
subst 23516 24591 12 24608 24614
mp 24603 24605 24615
mp 39 406 24616
intro 24617
intro 24618
gen 24619
mp 24595 24602 24620
gen 24621
gen 24622
mp 44 24590 24623
intro 24624
+ 101 21
= 24626 0
+ 206 8
= 24628 0
+ 309 0
+ 447 0
+ 20 102
= 24631 24632
spec 23997 20 23998
spec 24633 0 24634
= 24628 16
spec 23527 8 23528
refl 22
law 24638
subst 24636 21 309 24637 24639
subst 24629 24630 34 24635 24640
= 0 24628
+ 206 0
+ 101 28
= 24643 24644
= 24127 24038
all 24646
spec 26 20 406
spec 24647 8 24648
spec 24645 0 24649
subst 24642 22 23 24650 24639
subst 24627 22 34 24641 24651
gen 24652
gen 24653
gen 24654
mp 38 24625 24655
intro 24656
+ 20 16
= 0 15518
spec 24647 0 24648
spec 23996 8 24660
refl 29
law 24662
subst 24659 29 24658 24661 24663
= 24626 102
refl 23
law 24666
subst 24665 11 16 23435 24667
subst 24627 24658 29 24664 24668
subst 24629 23 29 24669 24650
gen 24670
gen 24671
gen 24672
mp 33 24657 24673
intro 24674
+ 21 165
+ 20 23405
= 24676 24677
imp 24 24678
all 24679
+ 11 1
+ 8 2
= 24681 24682
ind 24
+ 21 1
= 24685 0
= 21 28
= 0 2893
refl 2
law 24689
subst 24688 2 0 2349 24690
refl 11
law 24692
subst 24687 0 2 24691 24693
add0 11
law 24695
subst 24686 11 24682 24694 24696
mp 24683 24684 24697
+ 206 9
= 24699 0
s 22
s 24628
= 24702 0
s 23
s 24626
= 24705 0
+ 20 12
+ 101 24303
= 24708 102
= 0 23419
subst 24710 23405 12 24354 23482
refl 24707
law 24712
subst 24709 12 23405 24711 24713
= 0 24708
addS 20 11
law 24716
subst 24715 24707 24704 24717 24713
subst 24706 24707 24677 24714 24718
= 24702 165
refl 24701
law 24721
subst 24720 22 23 406 24722
subst 24703 24704 24677 24719 24723
addS 21 0
law 24725
subst 24700 24701 24677 24724 24726
intro 24727
gen 24728
mp 24680 24698 24729
gen 24730
gen 24731
mp 27 24675 24732
intro 24733
+ 165 8
= 23405 24735
imp 17 24736
all 24737
= 2 5
ind 17
= 0 2887
refl 5
law 24742
subst 24741 5 0 23046 24743
subst 24197 0 5 24744 2349
mp 24739 24740 24745
= 24303 0
+ 9 20
= 0 24748
spec 14 0 406
spec 13 8 24750
refl 24735
law 24752
subst 24749 24735 7486 24751 24753
= 24303 165
refl 12
law 24756
subst 24755 11 16 406 24757
subst 24747 7486 24735 24754 24758
subst 23420 12 24735 24759 24354
intro 24760
gen 24761
mp 24738 24746 24762
gen 24763
mp 19 24734 24764
intro 24765
+ 9 165
s 23405
= 24767 24768
imp 13 24769
all 24770
+ 165 1
= 24772 23066
ind 13
+ 9 1
= 24775 0
subst 23372 0 2 24691 23394
add0 165
law 24778
subst 24776 165 23066 24777 24779
mp 24773 24774 24780
+ 148 9
= 24782 0
s 10
s 23421
= 24785 0
s 12
s 24303
= 24788 165
refl 24787
law 24790
subst 24789 12 23405 24711 24791
= 24785 165
refl 24784
law 24794
subst 24793 10 12 406 24795
subst 24786 24787 24768 24792 24796
addS 9 0
law 24798
subst 24783 24784 24768 24797 24799
intro 24800
gen 24801
mp 24771 24781 24802
gen 24803
mp 15 24766 24804
intro 24805
+ 1 165
= 24807 165
imp 6 24808
all 24809
ind 6
mp 1352 24811 2355
+ 1 9
= 24813 0
s 5
s 2887
= 24816 165
refl 24815
law 24818
subst 24817 5 0 406 24819
addS 1 0
law 24821
subst 24814 24815 165 24820 24822
intro 24823
gen 24824
mp 24810 24812 24825
mp 7 24806 24826
intro 24827
gen 2349
mp 4 24828 24829"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((n2 + n3) + (Nat.succ 0)) = (n0 * n1)) → ((((n1 * n4) + n6) = n2) → ((((n1 * n5) + n7) = n3) → (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n1) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → ((((n6 + n8) + (Nat.succ 0)) = n1) → (n7 = n8)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((n2 + n3) + (Nat.succ 0)) = (n0 * n1)) → ((((n1 * n4) + n6) = n2) → ((((n1 * n5) + n7) = n3) → ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n1)) → ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → ((((n6 + n8) + (Nat.succ 0)) = n1) → (n7 = n8)))))))))))))))) :=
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
