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
  peanis_table% "v n2
s 0
v n0
+ 1 2
= 3 0
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 2 10
v n1
= 11 12
imp 8 13
+ 0 2
= 15 0
imp 16 5
all 17
imp 18 5
= 2 12
imp 19 20
imp 21 5
imp 14 22
imp 23 5
imp 24 20
all 25
all 26"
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
s 20
+ 111 0
= 112 9
imp 113 83
all 114
imp 115 83
imp 92 116
all 117
all 118
= 10 8
imp 120 83
all 121
imp 122 83
imp 123 83
all 124
= 0 1
imp 126 83
s 0
= 8 128
imp 129 83
all 130
imp 131 83
imp 127 132
all 133
imp 92 83
= 11 20
imp 136 83
all 137
imp 138 83
imp 135 139
all 140
all 141
imp 88 83
= 112 8
imp 144 83
all 145
imp 146 83
imp 143 147
imp 92 148
all 149
all 150
= 10 20
imp 152 83
all 153
imp 154 83
imp 135 155
all 156
all 157
imp 147 83
imp 159 139
all 160
all 161
= 96 8
= 20 0
+ 96 20
= 165 11
imp 164 166
imp 163 167
all 168
all 169
all 170
all 171
+ 54 0
= 128 173
all 174
* 1 20
+ 176 0
= 8 177
imp 88 178
all 179
all 180
all 181
v n6
v n5
+ 183 184
= 185 20
v n4
+ 187 96
= 188 8
* 183 0
+ 190 187
* 184 0
+ 192 96
+ 191 193
+ 70 8
= 194 195
imp 189 196
imp 186 197
all 198
all 199
all 200
all 201
all 202
all 203
all 204
= 112 20
imp 206 83
all 207
imp 208 83
+ 0 54
= 210 8
imp 209 211
= 28 20
imp 213 83
all 214
imp 215 83
= 0 8
imp 216 217
hyp
intro 219
imp 209 83
s 96
+ 222 0
= 223 8
imp 224 83
all 225
imp 226 83
imp 227 83
= 11 96
imp 229 83
all 230
imp 231 83
imp 228 232
spec 161 8 219
spec 233 8 234
spec 124 8 219
= 112 111
imp 237 83
all 238
imp 239 83
= 223 222
imp 241 83
all 242
imp 243 83
imp 227 227
imp 244 245
s 187
+ 247 0
= 248 20
imp 249 83
all 250
imp 251 83
= 248 8
imp 253 83
all 254
imp 255 83
imp 92 256
imp 252 257
all 258
spec 109 9 219
spec 259 9 260
spec 246 8 261
+ 9 1
= 263 9
spec 238 1 219
+ 111 1
= 266 0
* 54 8
+ 268 54
+ 51 269
= 0 111
= 111 0
+ 54 8
+ 54 20
= 274 0
* 1 8
+ 276 54
+ 51 277
+ 268 1
+ 51 279
+ 278 280
+ 277 279
= 282 269
+ 1 1
= 284 1
+ 176 54
* 54 20
+ 287 1
+ 286 288
+ 287 54
= 289 290
+ 51 286
+ 51 288
+ 292 293
+ 51 290
= 294 295
imp 291 296
imp 285 297
* 1 96
+ 299 54
* 54 96
+ 301 1
+ 300 302
= 303 8
+ 51 300
+ 51 302
+ 305 306
+ 51 8
= 307 308
imp 304 309
imp 285 310
all 311
= 284 20
* 1 187
+ 314 54
* 54 187
+ 316 1
+ 315 317
= 318 8
+ 51 315
+ 51 317
+ 320 321
= 322 195
imp 319 323
imp 313 324
all 325
all 326
* 1 184
+ 328 54
+ 329 96
= 330 8
+ 51 329
+ 51 96
+ 332 333
= 334 195
imp 331 335
imp 313 336
all 337
all 338
all 339
+ 51 187
+ 341 333
= 342 195
imp 189 343
imp 313 344
all 345
all 346
all 347
all 348
+ 1 184
= 350 20
+ 341 193
= 352 195
imp 189 353
imp 351 354
all 355
all 356
all 357
all 358
all 359
spec 204 1 219
spec 360 1 361
spec 349 277 362
spec 340 279 363
spec 327 1 364
spec 312 269 365
spec 298 0 366
spec 3 1 219
mp 285 367 368
+ 54 1
= 370 54
+ 1 54
= 372 54
+ 51 54
+ 55 1
+ 374 375
+ 55 54
= 376 377
imp 371 378
imp 373 379
= 370 8
+ 55 8
= 376 382
imp 381 383
imp 373 384
all 385
= 372 20
= 376 195
imp 381 388
imp 387 389
all 390
all 391
+ 54 96
= 393 8
+ 55 96
+ 374 395
= 396 195
imp 394 397
imp 387 398
all 399
all 400
all 401
+ 341 395
= 403 195
imp 189 404
imp 387 405
all 406
all 407
all 408
all 409
spec 360 54 361
spec 410 54 411
spec 402 1 412
spec 392 54 413
spec 386 54 414
spec 380 8 415
spec 6 54 219
mp 373 416 417
spec 3 54 219
mp 371 418 419
mp 283 369 420
= 8 280
= 54 278
+ 276 286
= 54 424
+ 424 0
= 274 426
imp 164 427
imp 425 428
= 54 8
= 96 0
= 393 11
imp 431 432
imp 430 433
all 434
= 274 11
imp 164 436
imp 430 437
all 438
all 439
spec 171 54 219
spec 440 8 441
spec 435 278 442
spec 429 280 443
= 54 277
= 54 0
+ 276 0
= 54 447
imp 446 448
spec 181 0 219
spec 180 54 450
spec 449 277 451
= 54 54
= 54 177
imp 446 454
+ 299 0
= 8 456
imp 88 457
all 458
spec 181 8 219
spec 459 54 460
spec 455 54 461
refl 54
law 463
mp 453 462 464
mp 445 452 465
mp 423 444 466
+ 276 288
= 0 468
= 468 0
+ 1 8
spec 6 8 219
+ 1 279
+ 1 288
= 474 5
= 288 0
+ 8 1
add0 8
law 478
= 288 2
spec 56 8 219
refl 279
law 482
subst 480 268 8 481 483
subst 476 477 8 479 484
refl 473
law 486
subst 475 279 8 485 487
+ 0 288
= 468 489
spec 52 0 219
refl 280
law 492
subst 490 51 1 491 493
subst 470 473 471 488 494
subst 470 471 8 472 495
subst 469 280 8 496 493
mp 422 467 497
subst 275 281 270 421 498
spec 174 8 219
subst 272 273 270 499 500
refl 9
law 502
subst 271 9 270 501 503
+ 276 1
+ 51 505
+ 270 506
+ 269 505
= 508 269
+ 176 1
+ 290 510
= 511 290
+ 51 510
+ 295 513
= 514 295
imp 512 515
imp 285 516
+ 301 54
+ 299 1
+ 518 519
= 520 8
+ 51 518
+ 51 519
+ 522 523
= 524 308
imp 521 525
imp 285 526
all 527
+ 316 54
+ 314 1
+ 529 530
= 531 8
+ 51 529
+ 51 530
+ 533 534
= 535 195
imp 532 536
imp 313 537
all 538
all 539
* 54 184
+ 541 54
+ 542 96
= 543 8
+ 51 542
+ 545 333
= 546 195
imp 544 547
imp 313 548
all 549
all 550
all 551
spec 349 269 362
spec 552 505 553
spec 540 1 554
spec 528 269 555
spec 517 0 556
mp 285 557 368
+ 51 1
+ 377 559
= 560 377
imp 371 561
imp 371 562
= 560 382
imp 381 564
imp 371 565
all 566
= 370 20
= 560 195
imp 381 569
imp 568 570
all 571
all 572
+ 377 333
= 574 195
imp 394 575
imp 568 576
all 577
all 578
all 579
+ 55 187
+ 581 333
= 582 195
imp 189 583
imp 568 584
all 585
all 586
all 587
all 588
+ 54 184
= 590 20
+ 581 193
= 592 195
imp 189 593
imp 591 594
all 595
all 596
all 597
all 598
all 599
spec 204 54 219
spec 600 1 601
spec 589 54 602
spec 580 1 603
spec 573 54 604
spec 567 54 605
spec 563 8 606
mp 371 607 419
mp 371 608 419
mp 509 558 609
= 1 506
= 9 270
+ 276 290
= 111 613
= 1 0
+ 613 0
= 266 616
imp 615 617
imp 614 618
= 222 8
+ 222 1
= 621 11
imp 615 622
imp 620 623
all 624
= 247 8
+ 247 20
= 627 11
imp 164 628
imp 626 629
all 630
all 631
spec 171 9 219
spec 632 1 633
spec 625 270 634
spec 619 506 635
mp 612 636 501
= 1 505
= 1 447
imp 615 639
spec 180 1 450
spec 640 505 641
= 1 1
= 1 177
imp 615 644
spec 459 1 460
spec 645 1 646
refl 1
law 648
mp 643 647 649
mp 638 642 650
mp 611 637 651
subst 267 507 270 610 652
subst 267 270 9 504 653
mp 264 265 654
intro 655
mp 240 262 656
mp 209 657 219
mp 209 236 658
intro 659
mp 221 235 660
mp 216 219 661
mp 217 220 662
intro 663
imp 218 83
imp 212 665
mp 218 219 219
intro 667
intro 668
mp 666 219 669
intro 670
dne 671
mp 218 664 672
intro 673
mp 212 219 219
intro 675
intro 676
mp 666 219 677
intro 678
dne 679
mp 212 674 680
intro 681
gen 682
gen 683
intro 684
v n7
* 686 8
+ 687 184
* 183 8
+ 689 187
+ 688 690
= 691 0
* 185 0
+ 693 188
+ 686 183
* 695 8
+ 184 187
+ 696 697
= 698 0
+ 70 188
* 96 8
+ 701 697
+ 701 0
= 702 703
refl 700
law 705
subst 704 188 8 219 706
+ 64 697
= 698 708
refl 694
law 710
subst 709 185 20 219 711
subst 699 700 195 707 712
* 0 184
* 0 183
+ 96 187
+ 715 716
+ 714 717
= 0 698
+ 714 715
+ 720 716
* 8 183
* 8 686
+ 722 723
+ 724 0
+ 723 0
+ 722 726
= 725 727
* 20 686
+ 729 8
+ 730 0
+ 729 11
= 731 732
all 733
spec 26 714 219
spec 734 715 735
spec 728 716 736
+ 720 188
+ 724 697
= 739 725
+ 184 0
+ 0 184
= 741 742
spec 18 187 219
spec 743 96 744
refl 738
law 746
subst 740 188 716 745 747
+ 0 697
= 698 749
= 696 0
+ 184 183
* 752 0
+ 183 686
* 754 8
= 755 0
+ 192 190
+ 689 687
= 758 0
+ 714 190
+ 722 687
+ 722 0
= 761 762
* 686 0
* 0 686
= 764 765
spec 66 183 219
spec 766 0 767
refl 760
law 769
subst 763 190 715 768 770
+ 0 687
= 758 772
= 190 715
spec 66 184 219
spec 774 0 775
refl 757
law 777
subst 773 192 714 776 778
subst 759 760 720 771 779
* 754 0
+ 190 764
= 781 782
+ 686 8
* 784 0
+ 764 59
= 785 786
all 787
spec 80 184 219
spec 788 183 789
spec 783 0 790
subst 756 757 720 780 791
= 696 64
+ 686 0
+ 0 686
= 794 795
spec 18 183 219
spec 796 184 797
refl 693
law 799
subst 793 185 752 798 800
subst 751 753 720 792 801
subst 750 693 720 802 711
subst 699 738 721 748 803
subst 699 721 718 737 804
subst 719 694 718 805 711
+ 715 187
+ 714 96
+ 807 808
+ 723 184
+ 722 187
+ 810 811
= 812 0
+ 714 716
+ 715 814
+ 723 762
= 816 727
v n8
* 20 818
+ 819 11
+ 819 0
+ 8 821
= 820 822
all 823
spec 37 715 219
spec 824 714 825
spec 817 716 826
+ 187 808
+ 715 828
+ 184 811
+ 723 830
= 831 726
= 830 0
+ 714 188
+ 722 697
= 835 762
refl 834
law 837
subst 836 188 716 745 838
+ 184 762
+ 722 741
= 840 841
+ 183 11
+ 183 0
+ 8 844
= 843 845
all 846
spec 37 187 219
spec 847 714 848
spec 842 96 849
subst 833 834 814 839 850
refl 829
law 852
subst 832 828 814 851 853
+ 810 0
+ 723 741
= 855 856
+ 819 8
+ 858 0
= 859 820
all 860
spec 26 715 219
spec 861 187 862
spec 857 808 863
subst 813 829 815 854 864
subst 813 815 718 827 865
+ 807 193
+ 810 690
= 868 855
+ 0 187
= 690 870
refl 193
law 872
subst 871 192 714 776 873
refl 867
law 875
subst 869 193 808 874 876
+ 0 690
= 691 878
= 688 742
refl 191
law 881
subst 880 190 715 768 882
refl 194
law 884
subst 879 191 807 883 885
subst 692 867 809 877 886
subst 692 809 718 866 887
subst 692 718 694 806 888
subst 692 694 195 713 889
intro 890
intro 891
gen 892
gen 893
gen 894
gen 895
gen 896
gen 897
gen 898
mp 205 685 899
intro 900
+ 299 8
= 0 902
= 902 0
spec 6 0 219
= 902 16
spec 52 20 219
refl 177
law 908
subst 906 176 1 907 909
subst 904 5 0 905 910
subst 903 177 0 911 909
subst 164 0 177 912 219
intro 913
gen 914
gen 915
gen 916
mp 182 901 917
intro 918
= 9 0
spec 18 0 219
spec 17 54 921
+ 8 54
= 0 923
= 923 0
s 2
s 477
= 927 128
add0 0
law 929
refl 926
law 931
subst 928 2 0 930 932
addS 0 1
law 934
subst 925 926 128 933 935
refl 210
law 937
subst 924 210 128 936 938
subst 920 210 173 922 939
gen 940
mp 175 919 941
intro 942
= 188 0
+ 8 20
+ 20 96
= 946 28
refl 945
law 948
subst 947 20 0 219 949
+ 0 96
= 188 951
refl 165
law 953
subst 952 96 8 219 954
subst 944 945 11 950 955
intro 956
intro 957
gen 958
gen 959
gen 960
gen 961
mp 172 943 962
intro 963
imp 139 83
spec 157 0 219
spec 156 8 966
mp 965 967 219
mp 147 219 968
intro 969
dne 970
intro 971
gen 972
gen 973
mp 162 964 974
intro 975
imp 217 83
spec 150 0 219
spec 149 8 978
imp 105 83
imp 980 232
spec 141 8 219
spec 981 0 982
mp 135 983 219
mp 139 979 984
imp 164 105
spec 94 8 219
spec 986 0 987
refl 0
law 989
subst 217 0 8 219 990
mp 88 988 991
mp 92 219 992
intro 993
mp 977 985 994
intro 995
gen 996
gen 997
mp 158 976 998
intro 999
= 223 20
imp 1001 83
all 1002
imp 1003 83
spec 133 0 219
mp 127 1005 219
= 248 96
imp 1007 83
all 1008
imp 1009 83
spec 1008 0 219
+ 247 8
= 1012 0
+ 96 8
= 0 96
+ 187 20
= 0 1016
refl 1014
law 1018
subst 1017 1014 20 219 1019
refl 20
law 1021
subst 1015 20 1014 1020 1022
+ 187 0
= 1012 1024
= 0 20
refl 8
law 1027
subst 1026 8 128 219 1028
+ 54 951
+ 96 128
+ 187 9
= 0 1032
= 1032 0
+ 96 173
+ 187 273
= 1036 0
+ 54 97
+ 187 8
+ 54 1039
= 1040 173
= 1024 870
spec 18 96 219
spec 1042 0 1043
refl 1038
law 1045
subst 1041 97 951 1044 1046
+ 187 173
+ 54 1024
= 1048 1049
+ 184 11
+ 8 741
= 1051 1052
all 1053
spec 37 96 219
spec 1054 54 1055
spec 1050 0 1056
subst 1037 1038 1030 1047 1057
= 1032 1024
refl 1031
law 1060
subst 1059 128 173 940 1061
subst 1034 1035 1030 1058 1062
subst 1033 1031 1030 1063 1061
+ 393 0
+ 54 187
+ 1066 8
= 1067 0
+ 1066 0
= 1069 1049
+ 273 0
+ 54 11
= 1071 1072
all 1073
spec 26 54 219
spec 1074 96 1075
spec 1070 0 1076
subst 1068 1038 1030 1047 1077
= 1012 16
= 247 0
+ 96 54
spec 1042 54 1043
+ 187 54
= 0 1083
= 1083 0
+ 96 1
s 1086
+ 187 1
s 1088
= 1089 128
add0 96
law 1091
refl 1087
law 1093
subst 1090 1086 96 1092 1094
addS 96 1
law 1096
subst 1085 1087 222 1095 1097
refl 1081
law 1099
subst 1084 1081 222 1098 1100
subst 1080 1081 393 1082 1101
refl 223
law 1103
subst 1079 222 393 1102 1104
subst 1013 1065 1030 1078 1105
subst 1013 1030 1031 1064 1106
subst 1025 128 8 1029 1107
subst 1013 1014 20 1023 1108
mp 1001 1011 1109
intro 1110
mp 1010 219 1111
intro 1112
gen 1113
mp 131 1006 1114
intro 1115
dne 1116
mp 1004 219 1117
intro 1118
= 96 97
subst 217 0 1 219 990
= 0 1086
+ 20 1
add0 20
law 1124
refl 1123
law 1126
subst 1122 1123 20 1125 1127
subst 1120 1 0 1121 1128
subst 431 28 8 219 1129
mp 40 219 1130
intro 1131
dne 1132
mp 1004 219 1133
intro 1134
mp 127 1119 1135
intro 1136
dne 1137
mp 1004 219 1138
intro 1139
gen 1140
mp 91 219 1141
intro 1142
dne 1143
intro 1144
intro 1145
gen 1146
gen 1147
mp 151 1000 1148
intro 1149
= 11 111
imp 1151 83
all 1152
imp 1153 83
imp 159 1154
all 1155
imp 141 1156
all 1157
imp 86 83
= 11 1
imp 1160 83
all 1161
imp 1162 83
imp 1159 1163
all 1164
ind 141
spec 86 0 219
mp 86 219 1167
intro 1168
dne 1169
intro 1170
gen 1171
mp 1165 1166 1172
= 28 222
imp 1174 83
all 1175
imp 1176 83
= 11 247
imp 1178 83
all 1179
imp 1180 83
spec 118 0 219
spec 117 20 1182
= 1024 8
imp 1184 83
all 1185
imp 1186 83
imp 1187 83
= 11 187
imp 1189 83
all 1190
imp 1191 83
imp 1188 1192
spec 1193 0 219
= 248 9
imp 1195 83
all 1196
imp 1197 83
imp 1187 1198
spec 118 20 219
spec 1199 0 1200
mp 105 1201 219
subst 256 128 8 1029 1202
mp 1004 219 1203
intro 1204
mp 980 1194 1205
mp 232 1183 1206
subst 1181 128 8 1029 1207
mp 1177 219 1208
intro 1209
gen 1210
mp 131 1006 1211
intro 1212
dne 1213
mp 1154 219 1214
intro 1215
= 11 222
imp 1217 83
all 1218
imp 1219 83
spec 86 9 219
subst 1220 1 0 1121 1221
mp 1154 219 1222
intro 1223
mp 127 1216 1224
intro 1225
dne 1226
intro 1227
gen 1228
intro 1229
gen 1230
mp 1158 1173 1231
mp 142 1150 1232
intro 1233
= 128 1
imp 1235 83
= 9 128
imp 1237 83
all 1238
imp 1239 83
imp 1236 1240
imp 133 1241
all 1242
imp 643 83
= 1 128
imp 1245 83
all 1246
imp 1247 83
imp 1244 1248
ind 133
mp 643 219 649
intro 1251
dne 1252
intro 1253
mp 1249 1250 1254
= 128 128
spec 1238 0 219
refl 128
law 1258
mp 1256 1257 1259
intro 1260
intro 1261
intro 1262
gen 1263
mp 1243 1255 1264
mp 134 1234 1265
intro 1266
nz 0
law 1268
+ 8 128
= 1270 477
+ 0 9
= 1272 2
= 9 1
imp 1273 1274
+ 0 111
= 1276 16
= 111 8
imp 1277 1278
all 1279
spec 49 128 219
spec 1280 1 1281
spec 1275 8 1282
+ 20 9
= 1284 0
+ 111 8
= 1286 0
= 0 1123
refl 477
law 1289
subst 1288 477 8 479 1290
subst 1287 8 477 1291 219
+ 54 16
= 0 1286
+ 274 8
= 1295 0
+ 54 21
= 1297 173
= 28 45
spec 18 8 219
spec 1299 0 1300
refl 1072
law 1302
subst 1298 11 16 1301 1303
+ 274 0
+ 54 28
= 1305 1306
spec 1074 8 1075
spec 1307 0 1308
subst 1296 1072 1293 1304 1309
= 1286 16
spec 1299 54 1300
+ 20 54
= 0 1313
= 1313 0
s 1123
= 1316 128
refl 927
law 1318
subst 1317 477 8 479 1319
addS 8 1
law 1321
subst 1315 927 9 1320 1322
refl 923
law 1324
subst 1314 923 9 1323 1325
subst 272 923 273 1312 1326
refl 10
law 1328
subst 1311 9 273 1327 1329
subst 1287 1071 1293 1310 1330
subst 1294 10 1293 1331 1329
+ 8 173
+ 20 273
= 1334 0
+ 20 173
= 1336 1306
+ 96 11
+ 8 97
= 1338 1339
all 1340
spec 37 8 219
spec 1341 54 1342
spec 1337 0 1343
subst 1335 1072 1293 1304 1344
= 1284 28
refl 1270
law 1347
subst 1346 128 173 940 1348
subst 1285 1333 1293 1345 1349
subst 1285 1293 10 1332 1350
subst 1285 10 477 1292 1351
mp 1271 1283 1352
mp 1235 1269 1353
mp 83 219 1354
intro 1355
gen 1356
mp 122 219 1357
intro 1358
dne 1359
intro 1360
gen 1361
mp 125 1267 1362
intro 1363
= 223 111
imp 1365 83
all 1366
imp 1367 83
spec 1366 0 219
+ 222 8
= 1370 128
= 0 1014
refl 28
law 1373
subst 1372 28 8 219 1374
subst 1026 8 28 1375 1028
= 1370 0
+ 54 45
s 28
s 1014
= 0 1380
= 1380 0
+ 45 54
+ 8 96
+ 1384 54
= 1385 0
+ 0 274
= 1333 1072
spec 37 0 219
spec 36 54 1389
spec 1388 20 1390
+ 0 1313
+ 8 1081
= 1393 11
= 97 951
spec 18 20 219
spec 1395 54 1396
refl 1392
law 1398
subst 1394 1313 274 1397 1399
+ 1384 0
= 1401 1339
spec 26 0 219
spec 25 20 1403
spec 1402 54 1404
subst 1386 1392 1387 1400 1405
subst 1386 1387 1378 1391 1406
s 45
= 0 1385
+ 45 1
s 1410
+ 1384 1
s 1412
= 1413 128
add0 45
law 1415
refl 1411
law 1417
subst 1414 1410 45 1416 1418
addS 45 1
law 1420
subst 1386 1411 1408 1419 1421
refl 1383
law 1423
subst 1409 1383 1408 1422 1424
= 1380 128
spec 1395 0 1396
refl 1379
law 1428
subst 1426 28 45 1427 1429
subst 1382 1408 1383 1425 1430
subst 1382 1383 1378 1407 1431
subst 1381 1379 1378 1432 1429
+ 393 8
= 1434 0
+ 54 1014
= 1436 173
refl 1306
law 1438
subst 1437 28 45 1427 1439
= 1065 1038
spec 1074 20 1075
spec 1441 0 1442
subst 1435 1306 1378 1440 1443
= 1370 16
= 222 0
= 0 1081
= 1081 0
= 1087 128
refl 1316
law 1450
subst 1449 1123 20 1125 1451
addS 20 1
law 1453
subst 1448 1316 111 1452 1454
refl 1313
law 1456
subst 1447 1313 111 1455 1457
subst 1446 1313 274 1397 1458
refl 112
law 1460
subst 1445 111 274 1459 1461
subst 1377 1305 1378 1444 1462
subst 1377 1378 1379 1433 1463
subst 1371 28 8 1376 1464
mp 113 1369 1465
intro 1466
mp 1368 219 1467
intro 1468
gen 1469
mp 91 219 1470
intro 1471
dne 1472
intro 1473
gen 1474
gen 1475
mp 119 1364 1476
intro 1477
= 1024 20
imp 1479 83
all 1480
imp 1481 83
= 741 96
imp 1483 83
all 1484
imp 1485 83
+ 187 11
= 1487 20
spec 1484 11 219
+ 184 21
= 1490 0
= 0 1039
refl 97
law 1493
subst 1492 97 20 219 1494
subst 1015 20 97 1495 1022
= 1490 16
= 0 187
+ 184 20
= 0 1499
refl 1039
law 1501
subst 1500 1039 96 219 1502
refl 96
law 1504
subst 1498 96 1039 1503 1505
+ 8 187
+ 0 1507
+ 1039 0
+ 1499 8
= 0 1510
= 1510 0
+ 1507 0
+ 20 184
+ 1514 8
= 1515 0
+ 8 870
spec 1341 0 1342
spec 35 187 1518
+ 8 1024
+ 184 8
+ 20 1521
= 1522 28
spec 743 0 744
refl 1520
law 1525
subst 1523 1024 870 1524 1526
+ 1514 0
+ 20 741
= 1528 1529
+ 1014 0
= 1531 1338
all 1532
spec 26 8 219
spec 1533 187 1534
spec 1530 0 1535
subst 1516 1520 1517 1527 1536
subst 1516 1517 1508 1519 1537
= 1510 16
spec 743 8 744
refl 1509
law 1541
subst 1539 1039 1507 1540 1542
subst 1512 1513 1508 1538 1543
subst 1511 1509 1508 1544 1542
+ 187 16
+ 184 945
= 1547 0
+ 0 1039
+ 8 1499
= 1550 11
refl 1549
law 1552
subst 1551 1039 1507 1540 1553
spec 847 0 848
spec 1053 8 1555
subst 1548 1549 1508 1554 1556
= 1490 741
refl 1487
law 1559
subst 1558 11 16 1301 1560
subst 1491 1546 1508 1557 1561
subst 1491 1508 1509 1545 1562
subst 1497 1039 96 1506 1563
subst 1491 97 20 1496 1564
mp 1488 1489 1565
intro 1566
mp 1486 219 1567
intro 1568
gen 1569
mp 100 219 1570
intro 1571
dne 1572
mp 1482 219 1573
intro 1574
gen 1575
mp 100 219 1576
intro 1577
dne 1578
intro 1579
intro 1580
gen 1581
gen 1582
gen 1583
mp 110 1478 1584
intro 1585
= 477 0
spec 90 1 219
= 1123 0
subst 1589 8 0 219 479
mp 1587 1588 1590
intro 1591
intro 1592
gen 1593
gen 1594
mp 95 1586 1595
intro 1596
spec 84 0 219
mp 6 1598 905
intro 1599
gen 1600
mp 87 1597 1601
intro 1602
* 165 8
= 1604 0
* 0 21
* 8 165
= 1607 0
* 0 20
+ 1609 64
* 8 96
* 8 20
+ 1611 1612
= 1613 0
+ 70 64
+ 701 1612
= 1616 703
spec 66 0 219
spec 65 8 1618
refl 1615
law 1620
subst 1617 64 59 1619 1621
+ 0 1612
= 1613 1623
spec 65 20 1618
refl 1610
law 1626
subst 1624 1609 70 1625 1627
subst 1614 1615 77 1622 1628
* 8 97
+ 1611 59
= 1630 1631
spec 74 0 219
spec 73 20 1633
spec 1632 8 1634
subst 1608 1610 77 1629 1635
* 165 0
* 0 165
= 1637 1638
spec 66 21 219
spec 1639 0 1640
subst 1605 1606 77 1636 1641
gen 1642
gen 1643
gen 1644
mp 81 1603 1645
intro 1646
* 20 1270
* 20 128
+ 69 1649
= 1648 1650
imp 72 1651
all 1652
* 8 2
* 8 1
+ 59 1655
= 1654 1656
ind 72
* 20 477
= 1659 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 1663 1664
* 20 1
= 0 1666
mul0 8
law 1668
refl 1655
law 1670
subst 1667 1655 1 1669 1671
refl 1662
law 1673
subst 1665 1 1655 1672 1674
= 0 1663
add0 59
law 1677
subst 1676 1662 59 1678 1674
subst 1661 1662 1656 1675 1679
= 1659 70
refl 1654
law 1682
subst 1681 2 0 930 1683
subst 1660 59 1656 1680 1684
mp 1657 1658 1685
* 96 1284
= 1687 0
* 20 12
s 21
* 96 1690
= 1691 0
+ 68 20
* 96 21
+ 1694 96
= 1695 0
+ 71 20
* 96 20
+ 1698 701
+ 1699 96
= 1700 0
+ 70 20
+ 69 1702
+ 701 96
+ 1698 1704
+ 1698 0
= 1705 1706
* 96 9
= 0 1708
mulS 20 0
law 1710
refl 1649
law 1712
subst 1709 1649 1702 1711 1713
refl 1703
law 1715
subst 1707 1702 1649 1714 1716
+ 1699 0
+ 1698 703
= 1718 1719
* 187 96
+ 1721 8
+ 1722 0
+ 1721 11
= 1723 1724
all 1725
spec 26 69 219
spec 1726 70 1727
spec 1720 20 1728
subst 1701 1703 1650 1717 1729
= 1695 951
refl 1693
law 1732
subst 1731 68 71 219 1733
subst 1696 1697 1650 1730 1734
mulS 20 11
law 1736
subst 1692 1693 1650 1735 1737
* 96 0
= 1687 1739
addS 8 0
law 1741
refl 1648
law 1743
subst 1740 1270 12 1742 1744
subst 1688 1689 1650 1738 1745
intro 1746
gen 1747
mp 1653 1686 1748
gen 1749
gen 1750
mp 75 1647 1751
intro 1752
* 8 128
* 128 8
= 1754 1755
imp 65 1756
all 1757
* 0 1
= 1759 51
ind 65
= 1655 0
= 0 276
refl 51
law 1764
subst 1763 51 1 491 1765
mul0 0
law 1767
subst 1762 1 51 1766 1768
mp 1760 1761 1769
* 20 9
= 1771 0
+ 59 8
+ 69 20
= 1774 0
+ 64 8
* 9 20
= 0 1777
spec 62 0 219
spec 61 8 1779
refl 1755
law 1781
subst 1778 1755 1776 1780 1782
= 1774 45
refl 1773
law 1785
subst 1784 59 64 219 1786
subst 1775 1776 1755 1783 1787
mulS 8 0
law 1789
subst 1772 1773 1755 1788 1790
intro 1791
gen 1792
mp 1758 1770 1793
gen 1794
mp 67 1753 1795
intro 1796
* 9 128
+ 1754 128
= 1798 1799
imp 61 1800
all 1801
* 128 1
+ 1759 1
= 1803 1804
ind 61
* 9 1
= 1807 0
+ 1655 1
= 0 1809
add0 1759
law 1811
refl 1804
law 1813
subst 1810 1804 1759 1812 1814
= 0 1655
refl 1759
law 1817
subst 1816 1759 1 1768 1818
subst 615 1759 1804 1815 1819
mul0 128
law 1821
subst 1808 1 1804 1820 1822
mp 1805 1806 1823
* 111 9
= 1825 0
+ 58 9
* 111 8
+ 1828 111
= 1829 0
+ 60 9
+ 69 8
+ 1832 111
= 1833 0
+ 60 8
s 1835
+ 1832 20
s 1837
= 1838 0
+ 1773 0
s 1840
+ 1774 8
s 1842
= 1843 0
+ 1773 128
+ 1774 9
= 1846 1272
= 0 1771
refl 1754
law 1849
subst 1848 1754 1773 1790 1850
refl 1845
law 1852
subst 1847 1773 1754 1851 1853
= 0 1846
addS 1773 0
law 1856
subst 1855 1845 1841 1857 1853
subst 1844 1845 1799 1854 1858
= 1838 128
+ 1832 0
+ 1664 8
= 1861 1862
+ 1698 8
+ 1864 0
+ 1706 8
= 1865 1866
all 1867
spec 32 59 219
spec 1868 0 1869
spec 1863 8 1870
refl 1836
law 1872
subst 1860 1835 1840 1871 1873
subst 1839 1841 1799 1859 1874
addS 60 8
law 1876
subst 1834 1836 1799 1875 1877
= 1829 1276
refl 1827
law 1880
subst 1879 58 60 219 1881
subst 1830 1831 1799 1878 1882
mulS 9 0
law 1884
subst 1826 1827 1799 1883 1885
intro 1886
gen 1887
mp 1802 1824 1888
gen 1889
mp 63 1797 1890
intro 1891
* 54 128
= 1893 128
imp 56 1894
all 1895
* 54 1
= 1897 1
ind 56
mul0 54
law 1900
mp 1898 1899 1901
* 54 9
= 1903 0
= 269 0
s 375
s 279
= 1907 0
s 55
s 268
= 1910 128
refl 1909
law 1912
subst 1911 55 0 219 1913
= 1907 128
add0 55
law 1916
refl 1906
law 1918
subst 1915 375 55 1917 1919
subst 1908 1909 128 1914 1920
addS 55 1
law 1922
subst 1905 1906 128 1921 1923
mulS 54 0
law 1925
subst 1904 377 128 1924 1926
intro 1927
gen 1928
mp 1896 1902 1929
mp 57 1892 1930
intro 1931
* 1 128
= 1933 1
imp 52 1934
all 1935
* 1 1
= 1937 1
ind 52
mul0 1
law 1940
mp 1938 1939 1941
* 1 9
= 1943 0
= 505 0
add0 51
law 1946
subst 1945 51 1 219 1947
mulS 1 0
law 1949
subst 1944 559 1 1948 1950
intro 1951
gen 1952
mp 1936 1942 1953
mp 53 1932 1954
intro 1955
= 97 28
= 96 20
imp 1957 1958
= 1024 11
= 187 8
imp 1960 1961
all 1962
spec 43 20 219
spec 1963 8 1964
spec 1959 0 1965
= 1014 0
= 1384 0
spec 17 8 921
subst 1968 16 11 1969 219
subst 1967 45 11 1970 1427
mp 39 1966 1971
intro 1972
gen 1973
gen 1974
gen 1975
mp 50 1956 1976
intro 1977
+ 20 128
= 1979 1270
imp 1980 40
imp 41 1981
all 1982
= 477 2
imp 1984 88
ind 41
subst 1589 2 0 930 219
subst 164 477 0 1987 1291
intro 1988
mp 1985 1986 1989
= 1379 12
inj 28 11
law 1992
+ 96 9
= 1994 0
subst 1995 1270 12 1742 219
= 0 1994
addS 20 0
law 1998
refl 1979
law 2000
subst 1997 1979 1379 1999 2001
subst 1382 1979 12 1996 2002
mp 1991 1993 2003
mp 39 219 2004
intro 2005
intro 2006
gen 2007
mp 1983 1990 2008
gen 2009
gen 2010
mp 44 1978 2011
intro 2012
+ 96 21
= 2014 0
+ 165 8
= 2016 0
+ 945 0
+ 946 0
+ 20 97
= 2019 2020
spec 1533 20 1534
spec 2021 0 2022
= 2016 16
spec 1395 8 1396
refl 22
law 2026
subst 2024 21 945 2025 2027
subst 2017 2018 34 2023 2028
= 0 2016
+ 165 0
+ 96 28
= 2031 2032
= 1509 1487
all 2034
spec 26 20 219
spec 2035 8 2036
spec 2033 0 2037
subst 2030 22 23 2038 2027
subst 2015 22 34 2029 2039
gen 2040
gen 2041
gen 2042
mp 38 2013 2043
intro 2044
+ 20 16
+ 1014 20
= 0 2047
spec 2035 0 2036
spec 1532 8 2049
refl 29
law 2051
subst 2048 29 2046 2050 2052
= 2014 97
refl 23
law 2055
subst 2054 11 16 1301 2056
subst 2015 2046 29 2053 2057
subst 2017 23 29 2058 2038
gen 2059
gen 2060
gen 2061
mp 33 2045 2062
intro 2063
+ 21 128
+ 20 1270
= 2065 2066
imp 24 2067
all 2068
+ 11 1
+ 8 2
= 2070 2071
ind 24
+ 21 1
= 2074 0
= 21 28
= 0 477
refl 2
law 2078
subst 2077 2 0 930 2079
refl 11
law 2081
subst 2076 0 2 2080 2082
add0 11
law 2084
subst 2075 11 2071 2083 2085
mp 2072 2073 2086
+ 165 9
= 2088 0
s 22
s 2016
= 2091 0
s 23
s 2014
= 2094 0
+ 20 12
+ 96 1690
= 2097 97
= 0 1284
subst 2099 1270 12 1742 1348
refl 2096
law 2101
subst 2098 12 1270 2100 2102
= 0 2097
addS 20 11
law 2105
subst 2104 2096 2093 2106 2102
subst 2095 2096 2066 2103 2107
= 2091 128
refl 2090
law 2110
subst 2109 22 23 219 2111
subst 2092 2093 2066 2108 2112
addS 21 0
law 2114
subst 2089 2090 2066 2113 2115
intro 2116
gen 2117
mp 2069 2087 2118
gen 2119
gen 2120
mp 27 2064 2121
intro 2122
+ 128 8
= 1270 2124
imp 17 2125
all 2126
= 2 5
ind 17
= 0 471
refl 5
law 2131
subst 2130 5 0 905 2132
subst 1587 0 5 2133 930
mp 2128 2129 2134
= 1690 0
s 16
+ 9 20
= 0 2138
spec 14 0 219
spec 13 8 2140
refl 2124
law 2142
subst 2139 2124 2137 2141 2143
= 1690 128
refl 12
law 2146
subst 2145 11 16 219 2147
subst 2136 2137 2124 2144 2148
subst 1285 12 2124 2149 1742
intro 2150
gen 2151
mp 2127 2135 2152
gen 2153
mp 19 2123 2154
intro 2155
+ 9 128
s 1270
= 2157 2158
imp 13 2159
all 2160
+ 128 1
= 2162 926
ind 13
= 263 0
subst 1237 0 2 2080 1259
add0 128
law 2167
subst 2165 128 926 2166 2168
mp 2163 2164 2169
+ 111 9
= 2171 0
s 10
s 1286
= 2174 0
s 12
s 1690
= 2177 128
refl 2176
law 2179
subst 2178 12 1270 2100 2180
= 2174 128
refl 2173
law 2183
subst 2182 10 12 219 2184
subst 2175 2176 2158 2181 2185
addS 9 0
law 2187
subst 2172 2173 2158 2186 2188
intro 2189
gen 2190
mp 2161 2170 2191
gen 2192
mp 15 2156 2193
intro 2194
+ 1 128
= 2196 128
imp 6 2197
all 2198
ind 6
add0 1
law 2201
mp 285 2200 2202
+ 1 9
= 2204 0
s 5
s 471
= 2207 128
refl 2206
law 2209
subst 2208 5 0 219 2210
addS 1 0
law 2212
subst 2205 2206 128 2211 2213
intro 2214
gen 2215
mp 2199 2203 2216
mp 7 2195 2217
intro 2218
gen 930
mp 4 2219 2220"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 5
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 5 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n0) → False)) → False) → ((n1 + (Nat.succ 0)) = n0)) → ((((∀ n2 : Nat, (((n0 + n2) = n0) → False)) → False) → (n1 = n0)) → False)) → False) → (n1 = n0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ n0) + n2) = n0)) → ((n1 + (Nat.succ 0)) = n0)) ∧ ((∃ n2 : Nat, ((n0 + n2) = n0)) → (n1 = n0))) → (n1 = n0)))) :=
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
