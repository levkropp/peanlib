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
v n2
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
z
s 11
+ 2 12
v n1
s 14
= 13 15
imp 10 16
+ 5 2
= 18 0
imp 19 7
all 20
imp 21 7
= 2 15
imp 22 23
imp 24 7
imp 17 25
imp 26 7
+ 0 2
= 28 4
imp 29 7
all 30
imp 31 7
= 2 14
imp 32 33
imp 27 34
all 35
all 36
all 37"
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
= 96 8
= 20 0
+ 96 20
= 184 11
imp 183 185
imp 182 186
all 187
all 188
all 189
all 190
+ 54 0
= 147 192
all 193
* 1 20
+ 195 0
= 8 196
imp 88 197
all 198
all 199
all 200
v n6
v n5
+ 202 203
= 204 20
+ 111 96
= 206 8
* 202 0
+ 208 111
* 203 0
+ 210 96
+ 209 211
+ 70 8
= 212 213
imp 207 214
imp 205 215
all 216
all 217
all 218
all 219
all 220
all 221
all 222
imp 166 83
imp 224 158
all 225
all 226
s 96
+ 228 0
= 229 130
imp 230 83
all 231
imp 232 83
+ 0 54
= 234 9
imp 233 235
= 131 96
imp 237 83
all 238
imp 239 83
= 0 9
imp 240 241
hyp
spec 173 0 243
spec 172 8 244
= 229 8
imp 246 83
all 247
imp 248 83
imp 249 83
= 11 96
imp 251 83
all 252
imp 253 83
imp 250 254
spec 226 8 243
spec 255 0 256
+ 130 8
s 258
+ 259 0
= 260 258
imp 261 83
all 262
imp 263 83
spec 143 10 243
+ 8 54
+ 266 130
+ 267 0
= 268 258
imp 269 83
all 270
imp 271 83
= 260 267
imp 273 83
all 274
imp 275 83
+ 228 20
s 277
+ 278 0
+ 20 54
+ 280 228
= 279 281
imp 282 83
all 283
imp 284 83
+ 281 0
= 286 8
imp 287 83
all 288
imp 289 83
= 279 8
imp 291 83
all 292
imp 293 83
imp 290 294
imp 285 295
s 111
+ 297 96
s 298
+ 299 0
= 300 20
imp 301 83
all 302
imp 303 83
= 300 8
imp 305 83
all 306
imp 307 83
imp 92 308
imp 304 309
all 310
+ 234 9
s 10
spec 109 313 243
spec 311 312 314
spec 296 10 315
+ 313 1
= 317 312
spec 274 1 243
+ 259 1
= 320 0
* 54 8
s 54
+ 195 323
+ 322 324
+ 55 325
= 0 267
= 267 0
* 1 8
+ 195 54
+ 329 330
+ 55 331
+ 322 330
+ 51 333
+ 332 334
+ 331 333
= 336 325
+ 54 1
= 338 54
* 1 96
+ 340 54
+ 195 341
* 54 20
+ 343 341
+ 342 344
+ 340 323
+ 343 346
= 345 347
+ 55 342
+ 51 344
+ 349 350
+ 55 347
= 351 352
imp 348 353
imp 339 354
* 1 111
+ 356 54
+ 340 357
* 54 96
+ 359 357
+ 358 360
= 361 8
+ 55 358
+ 51 360
+ 363 364
+ 55 8
= 365 366
imp 362 367
imp 339 368
all 369
= 338 20
* 1 203
+ 372 54
+ 356 373
* 54 111
+ 375 373
+ 374 376
= 377 8
+ 55 374
+ 51 376
+ 379 380
= 381 213
imp 378 382
imp 371 383
all 384
all 385
* 1 202
+ 387 54
+ 372 388
+ 389 96
= 390 8
+ 55 389
+ 51 96
+ 392 393
= 394 213
imp 391 395
imp 371 396
all 397
all 398
all 399
+ 55 111
+ 401 393
= 402 213
imp 207 403
imp 371 404
all 405
all 406
all 407
all 408
+ 54 203
= 410 20
+ 401 211
= 412 213
imp 207 413
imp 411 414
all 415
all 416
all 417
all 418
all 419
spec 222 54 243
spec 420 1 421
spec 409 331 422
spec 400 333 423
spec 386 54 424
spec 370 325 425
spec 355 0 426
spec 3 54 243
mp 339 427 428
+ 330 330
= 430 324
+ 1 54
= 432 54
+ 341 341
= 434 346
+ 51 341
+ 55 341
+ 436 437
+ 55 346
= 438 439
imp 435 440
imp 433 441
+ 357 357
= 443 8
+ 51 357
+ 55 357
+ 445 446
= 447 366
imp 444 448
imp 433 449
all 450
= 432 20
+ 373 373
= 453 8
+ 51 373
+ 55 373
+ 455 456
= 457 213
imp 454 458
imp 452 459
all 460
all 461
+ 388 96
= 463 8
+ 51 388
+ 55 96
+ 465 466
= 467 213
imp 464 468
imp 452 469
all 470
all 471
all 472
+ 51 111
+ 474 466
= 475 213
imp 207 476
imp 452 477
all 478
all 479
all 480
all 481
+ 1 203
= 483 20
+ 474 211
= 485 213
imp 207 486
imp 484 487
all 488
all 489
all 490
all 491
all 492
spec 222 1 243
spec 493 54 494
spec 482 330 495
spec 473 330 496
spec 462 54 497
spec 451 324 498
spec 442 8 499
spec 6 54 243
mp 433 500 501
+ 54 54
= 503 323
+ 1 1
= 505 1
+ 51 54
+ 507 507
+ 51 323
= 508 509
imp 504 510
imp 506 511
= 503 8
+ 51 8
= 508 514
imp 513 515
imp 506 516
all 517
= 505 20
= 508 213
imp 513 520
imp 519 521
all 522
all 523
+ 54 96
= 525 8
+ 507 393
= 527 213
imp 526 528
imp 519 529
all 530
all 531
all 532
+ 474 393
= 534 213
imp 207 535
imp 519 536
all 537
all 538
all 539
all 540
spec 493 1 494
spec 541 54 542
spec 533 54 543
spec 524 1 544
spec 518 323 545
spec 512 20 546
spec 3 1 243
mp 506 547 548
= 503 0
s 338
= 551 147
refl 551
law 553
subst 552 338 54 428 554
addS 54 1
law 556
subst 550 551 323 555 557
mp 504 549 558
mp 431 502 559
mp 337 429 560
= 9 334
= 234 332
+ 322 342
= 266 564
= 130 0
+ 564 0
= 267 567
imp 566 568
imp 565 569
= 280 8
= 228 0
= 281 11
imp 572 573
imp 571 574
all 575
+ 96 54
= 577 8
+ 577 20
= 579 11
imp 183 580
imp 578 581
all 582
all 583
spec 190 234 243
spec 584 9 585
spec 576 332 586
spec 570 334 587
= 266 0
+ 195 1
+ 329 590
+ 55 591
+ 51 331
+ 592 593
+ 591 331
= 595 331
+ 340 1
+ 195 597
+ 598 342
= 599 342
+ 55 598
+ 51 342
+ 601 602
= 603 349
imp 600 604
imp 339 605
+ 356 1
+ 340 607
+ 608 358
= 609 8
+ 55 608
+ 51 358
+ 611 612
= 613 366
imp 610 614
imp 339 615
all 616
+ 372 1
+ 356 618
+ 619 374
= 620 8
+ 55 619
+ 51 374
+ 622 623
= 624 213
imp 621 625
imp 371 626
all 627
all 628
+ 387 1
+ 372 630
+ 631 96
= 632 8
+ 55 631
+ 634 393
= 635 213
imp 633 636
imp 371 637
all 638
all 639
all 640
spec 409 591 422
spec 641 331 642
spec 629 54 643
spec 617 331 644
spec 606 0 645
mp 339 646 428
+ 590 330
= 648 330
+ 597 341
= 650 341
+ 51 597
+ 652 436
= 653 436
imp 651 654
imp 506 655
+ 607 357
= 657 8
+ 51 607
+ 659 445
= 660 514
imp 658 661
imp 506 662
all 663
+ 618 373
= 665 8
+ 51 618
+ 667 455
= 668 213
imp 666 669
imp 519 670
all 671
all 672
+ 630 96
= 674 8
+ 51 630
+ 676 393
= 677 213
imp 675 678
imp 519 679
all 680
all 681
all 682
spec 541 590 542
spec 683 330 684
spec 673 1 685
spec 664 330 686
spec 656 8 687
mp 506 688 548
+ 51 1
+ 690 507
= 691 507
imp 433 692
imp 506 693
= 432 8
= 691 514
imp 695 696
imp 506 697
all 698
= 691 213
imp 695 700
imp 519 701
all 702
all 703
+ 1 96
= 705 8
+ 690 393
= 707 213
imp 706 708
imp 519 709
all 710
all 711
all 712
spec 541 1 542
spec 713 54 714
spec 704 1 715
spec 699 54 716
spec 694 20 717
mp 506 718 548
mp 433 719 501
mp 649 689 720
mp 596 647 721
= 54 593
= 0 592
+ 322 598
= 8 725
= 54 0
+ 725 0
= 266 728
imp 727 729
imp 726 730
= 280 11
imp 727 732
imp 40 733
all 734
spec 190 0 243
spec 189 54 736
spec 735 592 737
spec 731 593 738
= 0 725
= 725 0
add0 0
law 742
+ 0 591
+ 8 598
= 745 11
= 598 0
add0 1
law 748
+ 1 590
+ 1 597
= 751 5
= 597 0
= 597 2
spec 52 20 243
refl 590
law 756
subst 754 195 1 755 757
subst 753 505 1 749 758
refl 750
law 760
subst 752 590 1 759 761
+ 0 597
= 598 763
spec 52 8 243
refl 591
law 766
subst 764 329 1 765 767
subst 747 750 505 762 768
subst 747 505 1 749 769
refl 744
law 771
subst 746 591 1 770 772
+ 0 598
= 725 774
spec 56 0 243
refl 592
law 777
subst 775 55 0 776 778
subst 741 744 2 773 779
subst 741 2 0 743 780
subst 740 592 0 781 778
mp 724 739 782
= 54 331
+ 329 0
= 54 785
imp 727 786
spec 200 0 243
spec 199 54 788
spec 787 331 789
= 54 330
= 54 196
imp 727 792
+ 340 0
= 8 794
imp 88 795
all 796
spec 200 8 243
spec 797 54 798
spec 793 330 799
= 54 54
= 54 794
imp 727 802
+ 356 0
= 8 804
imp 88 805
all 806
spec 200 20 243
spec 807 54 808
spec 803 54 809
refl 54
law 811
mp 801 810 812
mp 791 800 813
mp 784 790 814
mp 723 783 815
subst 589 594 332 722 816
mp 563 588 817
+ 54 8
+ 54 20
= 820 0
+ 322 590
+ 51 822
+ 593 823
+ 331 822
= 825 333
+ 343 597
+ 342 827
= 828 344
+ 51 827
+ 602 830
= 831 350
imp 829 832
imp 506 833
+ 359 607
+ 358 835
= 836 8
+ 51 835
+ 612 838
= 839 514
imp 837 840
imp 506 841
all 842
+ 375 618
+ 374 844
= 845 8
+ 51 844
+ 623 847
= 848 213
imp 846 849
imp 519 850
all 851
all 852
+ 51 389
+ 854 393
= 855 213
imp 391 856
imp 519 857
all 858
all 859
all 860
spec 541 331 542
spec 861 822 862
spec 853 1 863
spec 843 333 864
spec 834 0 865
mp 506 866 548
+ 330 590
= 868 330
+ 341 597
= 870 341
+ 55 597
+ 436 872
= 873 437
imp 871 874
imp 433 875
+ 357 607
= 877 8
+ 55 607
+ 445 879
= 880 366
imp 878 881
imp 433 882
all 883
+ 373 618
= 885 8
+ 55 618
+ 455 887
= 888 213
imp 886 889
imp 452 890
all 891
all 892
spec 473 590 496
spec 893 54 894
spec 884 330 895
spec 876 8 896
mp 433 897 501
+ 507 690
= 899 507
imp 339 900
imp 506 901
= 338 8
= 899 514
imp 903 904
imp 506 905
all 906
= 899 213
imp 903 908
imp 519 909
all 910
all 911
spec 533 1 543
spec 912 1 913
spec 907 54 914
spec 902 20 915
mp 506 916 548
mp 339 917 428
mp 869 898 918
mp 826 867 919
= 8 823
+ 329 342
= 54 922
+ 922 0
= 820 924
imp 183 925
imp 923 926
= 54 8
= 96 0
= 525 11
imp 929 930
imp 928 931
all 932
= 820 11
imp 183 934
imp 928 935
all 936
all 937
spec 190 54 243
spec 938 8 939
spec 933 593 940
spec 927 823 941
mp 723 942 815
+ 329 827
= 0 944
= 944 0
+ 1 8
spec 6 8 243
+ 1 822
+ 1 827
= 950 5
= 827 0
+ 8 1
add0 8
law 954
+ 8 590
+ 20 597
= 957 28
refl 956
law 959
subst 958 590 1 759 960
= 827 763
spec 56 8 243
refl 822
law 964
subst 962 322 8 963 965
subst 952 956 953 961 966
subst 952 953 8 955 967
refl 949
law 969
subst 951 822 8 968 970
+ 0 827
= 944 972
spec 52 0 243
refl 823
law 975
subst 973 51 1 974 976
subst 946 949 947 971 977
subst 946 947 8 948 978
subst 945 823 8 979 976
mp 921 943 980
subst 821 824 334 920 981
spec 193 8 243
subst 566 819 334 982 983
mp 562 818 984
subst 328 335 326 561 985
refl 312
law 987
subst 327 312 326 986 988
+ 51 591
+ 326 990
+ 325 591
= 992 325
+ 347 598
= 994 347
+ 51 598
+ 352 996
= 997 352
imp 995 998
imp 339 999
+ 356 323
+ 359 1001
+ 1002 608
= 1003 8
+ 55 1002
+ 51 608
+ 1005 1006
= 1007 366
imp 1004 1008
imp 339 1009
all 1010
+ 372 323
+ 375 1012
+ 1013 619
= 1014 8
+ 55 1013
+ 51 619
+ 1016 1017
= 1018 213
imp 1015 1019
imp 371 1020
all 1021
all 1022
* 54 203
+ 387 323
+ 1024 1025
+ 1026 96
= 1027 8
+ 55 1026
+ 1029 393
= 1030 213
imp 1028 1031
imp 371 1032
all 1033
all 1034
all 1035
spec 409 325 422
spec 1036 591 1037
spec 1023 54 1038
spec 1011 325 1039
spec 1000 0 1040
mp 339 1041 428
+ 324 590
= 1043 324
+ 346 597
= 1045 346
+ 439 652
= 1047 439
imp 1046 1048
imp 339 1049
+ 1001 607
= 1051 8
+ 55 1001
+ 1053 659
= 1054 366
imp 1052 1055
imp 339 1056
all 1057
+ 1012 618
= 1059 8
+ 55 1012
+ 1061 667
= 1062 213
imp 1060 1063
imp 371 1064
all 1065
all 1066
+ 1025 96
= 1068 8
+ 55 1025
+ 1070 393
= 1071 213
imp 1069 1072
imp 371 1073
all 1074
all 1075
all 1076
spec 409 324 422
spec 1077 590 1078
spec 1067 54 1079
spec 1058 324 1080
spec 1050 8 1081
mp 339 1082 428
+ 323 1
= 1084 323
+ 509 690
= 1086 509
imp 1085 1087
imp 506 1088
= 1084 8
= 1086 514
imp 1090 1091
imp 506 1092
all 1093
= 1086 213
imp 1090 1095
imp 519 1096
all 1097
all 1098
+ 323 96
= 1100 8
+ 509 393
= 1102 213
imp 1101 1103
imp 519 1104
all 1105
all 1106
all 1107
spec 541 323 542
spec 1108 1 1109
spec 1099 1 1110
spec 1094 323 1111
spec 1089 20 1112
mp 506 1113 548
spec 3 323 243
mp 1085 1114 1115
mp 1044 1083 1116
mp 993 1042 1117
= 1 990
= 313 326
+ 322 347
= 259 1121
= 1 0
+ 1121 0
= 320 1124
imp 1123 1125
imp 1122 1126
= 278 8
+ 278 1
= 1129 11
imp 1123 1130
imp 1128 1131
all 1132
= 299 8
+ 299 20
= 1135 11
imp 183 1136
imp 1134 1137
all 1138
all 1139
spec 190 313 243
spec 1140 1 1141
spec 1133 326 1142
spec 1127 990 1143
= 259 0
+ 54 10
+ 54 258
= 1147 0
+ 55 333
+ 593 1149
+ 55 344
+ 602 1151
= 1152 352
imp 348 1153
imp 433 1154
+ 55 360
+ 612 1156
= 1157 366
imp 362 1158
imp 433 1159
all 1160
+ 55 376
+ 623 1162
= 1163 213
imp 378 1164
imp 452 1165
all 1166
all 1167
+ 854 466
= 1169 213
imp 391 1170
imp 452 1171
all 1172
all 1173
all 1174
spec 482 331 495
spec 1175 333 1176
spec 1168 54 1177
spec 1161 325 1178
spec 1155 0 1179
mp 433 1180 501
mp 337 1181 560
= 10 1149
= 258 0
= 1147 924
imp 1184 1185
imp 923 1186
= 277 0
+ 54 277
= 1189 11
imp 1188 1190
imp 928 1191
all 1192
spec 938 10 939
spec 1193 593 1194
spec 1187 1149 1195
mp 723 1196 815
+ 334 592
+ 333 591
= 1199 333
+ 344 598
= 1201 344
+ 350 601
= 1203 1151
imp 1202 1204
imp 433 1205
+ 360 608
= 1207 8
+ 364 611
= 1209 366
imp 1208 1210
imp 433 1211
all 1212
+ 376 619
= 1214 8
+ 380 622
= 1216 213
imp 1215 1217
imp 452 1218
all 1219
all 1220
+ 1024 388
+ 1222 96
= 1223 8
+ 51 1222
+ 1225 466
= 1226 213
imp 1224 1227
imp 452 1228
all 1229
all 1230
all 1231
spec 482 333 495
spec 1232 591 1233
spec 1221 54 1234
spec 1213 333 1235
spec 1206 0 1236
mp 433 1237 501
+ 437 652
= 1239 437
imp 871 1240
imp 339 1241
+ 446 659
= 1243 366
imp 878 1244
imp 339 1245
all 1246
+ 456 667
= 1248 213
imp 886 1249
imp 371 1250
all 1251
all 1252
+ 55 388
+ 1254 393
= 1255 213
imp 464 1256
imp 371 1257
all 1258
all 1259
all 1260
spec 409 330 422
spec 1261 590 1262
spec 1253 54 1263
spec 1247 330 1264
spec 1242 8 1265
mp 339 1266 428
mp 869 1267 918
mp 1200 1238 1268
+ 329 344
= 130 1270
+ 1270 0
= 258 1272
imp 88 1273
imp 1271 1274
= 228 8
= 277 11
imp 183 1277
imp 1276 1278
all 1279
= 297 8
+ 297 20
= 1282 11
imp 183 1283
imp 1281 1284
all 1285
all 1286
spec 190 9 243
spec 1287 0 1288
spec 1280 334 1289
spec 1275 592 1290
mp 562 1291 984
mp 724 1292 782
subst 1184 1198 1149 1269 1293
mp 1183 1197 1294
subst 1148 1150 326 1182 1295
spec 193 10 243
subst 1145 1146 326 1296 1297
mp 1120 1144 1298
= 1 591
= 1 785
imp 1123 1301
spec 199 1 788
spec 1302 591 1303
= 1 590
= 1 196
imp 1123 1306
spec 797 1 798
spec 1307 590 1308
= 1 1
= 1 794
imp 1123 1311
spec 807 1 808
spec 1312 1 1313
refl 1
law 1315
mp 1310 1314 1316
mp 1305 1309 1317
mp 1300 1304 1318
mp 1119 1299 1319
subst 321 991 326 1118 1320
subst 321 326 312 989 1321
mp 318 319 1322
intro 1323
mp 276 316 1324
+ 266 0
= 1326 130
imp 1327 83
all 1328
imp 1329 83
+ 280 0
= 1331 228
imp 1332 83
all 1333
imp 1334 83
+ 228 8
= 286 1336
imp 1337 83
all 1338
imp 1339 83
imp 249 1340
imp 1335 1341
+ 577 0
= 1343 297
imp 1344 83
all 1345
imp 1346 83
+ 579 0
+ 297 8
= 1348 1349
imp 1350 83
all 1351
imp 1352 83
imp 92 1353
imp 1347 1354
all 1355
+ 111 54
+ 1357 0
= 1358 96
imp 1359 83
all 1360
imp 1361 83
+ 1357 20
+ 1363 0
= 1364 119
imp 1365 83
all 1366
imp 1367 83
imp 92 1368
imp 1362 1369
all 1370
all 1371
spec 128 234 243
spec 1372 9 1373
spec 1356 9 1374
spec 1342 0 1375
= 1331 8
imp 1377 83
all 1378
imp 1379 83
imp 589 1380
spec 94 234 243
spec 1381 9 1382
mp 235 1383 243
mp 1330 1376 1384
mp 166 1385 243
mp 272 1325 1386
mp 264 265 1387
intro 1388
mp 224 257 1389
mp 158 245 1390
imp 178 83
spec 226 0 243
spec 225 8 1393
+ 266 20
s 1395
+ 1396 0
= 1397 1395
imp 1398 83
all 1399
imp 1400 83
+ 234 8
spec 143 1402 243
+ 130 9
+ 1404 0
= 1405 1395
imp 1406 83
all 1407
imp 1408 83
= 1397 1404
imp 1410 83
all 1411
imp 1412 83
+ 280 96
s 1414
+ 1415 0
+ 228 130
= 1416 1417
imp 1418 83
all 1419
imp 1420 83
+ 1417 0
= 1422 8
imp 1423 83
all 1424
imp 1425 83
= 1416 8
imp 1427 83
all 1428
imp 1429 83
imp 1426 1430
imp 1421 1431
+ 577 111
s 1433
+ 1434 0
= 1435 20
imp 1436 83
all 1437
imp 1438 83
= 1435 8
imp 1440 83
all 1441
imp 1442 83
imp 92 1443
imp 1439 1444
all 1445
+ 9 147
s 1402
spec 109 1448 243
spec 1446 1447 1449
spec 1432 1402 1450
+ 1448 1
= 1452 1447
spec 1411 1 243
+ 1396 1
= 1455 0
= 0 1404
= 1404 0
+ 334 332
+ 333 331
= 1460 325
+ 344 342
= 1462 347
+ 350 349
= 1464 352
imp 1463 1465
imp 433 1466
+ 360 358
= 1468 8
+ 364 363
= 1470 366
imp 1469 1471
imp 433 1472
all 1473
+ 376 374
= 1475 8
+ 380 379
= 1477 213
imp 1476 1478
imp 452 1479
all 1480
all 1481
spec 1232 331 1233
spec 1482 54 1483
spec 1474 325 1484
spec 1467 0 1485
mp 433 1486 501
+ 437 436
= 1488 439
imp 435 1489
imp 339 1490
+ 446 445
= 1492 366
imp 444 1493
imp 339 1494
all 1495
+ 456 455
= 1497 213
imp 454 1498
imp 371 1499
all 1500
all 1501
spec 1261 330 1262
spec 1502 54 1503
spec 1496 324 1504
spec 1491 8 1505
mp 339 1506 428
mp 431 1507 559
mp 1461 1487 1508
= 147 332
= 9 0
= 1404 1272
imp 1511 1512
imp 1271 1513
= 1417 11
imp 566 1515
imp 1276 1516
all 1517
spec 1287 147 1288
spec 1518 334 1519
spec 1514 332 1520
mp 562 1521 984
= 819 0
+ 593 592
+ 331 591
= 1525 331
+ 342 598
= 1527 342
+ 602 601
= 1529 349
imp 1528 1530
imp 433 1531
+ 358 608
= 1533 8
+ 612 611
= 1535 366
imp 1534 1536
imp 433 1537
all 1538
+ 374 619
= 1540 8
+ 623 622
= 1542 213
imp 1541 1543
imp 452 1544
all 1545
all 1546
spec 1175 591 1176
spec 1547 54 1548
spec 1539 331 1549
spec 1532 0 1550
mp 433 1551 501
+ 436 652
= 1553 436
imp 871 1554
imp 506 1555
+ 445 659
= 1557 514
imp 878 1558
imp 506 1559
all 1560
+ 455 667
= 1562 213
imp 886 1563
imp 519 1564
all 1565
all 1566
+ 465 393
= 1568 213
imp 464 1569
imp 519 1570
all 1571
all 1572
all 1573
spec 541 330 542
spec 1574 590 1575
spec 1567 1 1576
spec 1561 330 1577
spec 1556 8 1578
mp 506 1579 548
mp 869 1580 918
mp 1526 1552 1581
= 819 924
imp 88 1583
imp 923 1584
spec 938 0 939
spec 937 593 1586
spec 1585 592 1587
mp 723 1588 815
mp 724 1589 782
subst 1523 1524 332 1582 1590
spec 193 0 243
subst 1511 192 332 1591 1592
mp 1510 1522 1593
subst 1458 1459 326 1509 1594
refl 1447
law 1596
subst 1457 1447 326 1595 1597
= 1448 326
= 1396 1121
= 1455 1124
imp 1123 1601
imp 1600 1602
= 1415 8
+ 1415 1
= 1605 11
imp 1123 1606
imp 1604 1607
all 1608
= 1434 8
+ 1434 20
= 1611 11
imp 183 1612
imp 1610 1613
all 1614
all 1615
spec 190 1448 243
spec 1616 1 1617
spec 1609 326 1618
spec 1603 990 1619
= 1396 0
+ 54 1402
+ 54 1395
= 1623 0
= 1402 1149
= 1395 0
= 1623 924
imp 1626 1627
imp 923 1628
= 1414 0
+ 54 1414
= 1631 11
imp 1630 1632
imp 928 1633
all 1634
spec 938 1402 939
spec 1635 593 1636
spec 1629 1149 1637
mp 723 1638 815
+ 332 823
+ 349 830
= 1641 1151
imp 829 1642
imp 339 1643
+ 363 838
= 1645 366
imp 837 1646
imp 339 1647
all 1648
+ 379 847
= 1650 213
imp 846 1651
imp 371 1652
all 1653
all 1654
spec 400 822 423
spec 1655 54 1656
spec 1649 333 1657
spec 1644 0 1658
mp 339 1659 428
mp 826 1660 919
= 1395 567
imp 183 1662
imp 565 1663
= 1414 11
imp 929 1665
imp 571 1666
all 1667
spec 584 8 585
spec 1668 332 1669
spec 1664 823 1670
mp 563 1671 817
mp 921 1672 980
subst 1626 1640 1149 1661 1673
mp 1625 1639 1674
subst 1624 1150 326 1182 1675
spec 193 1402 243
subst 1621 1622 326 1676 1677
mp 1599 1620 1678
mp 1119 1679 1319
subst 1456 991 326 1118 1680
subst 1456 326 1447 1598 1681
mp 1453 1454 1682
intro 1683
mp 1413 1451 1684
= 131 266
imp 1686 83
all 1687
imp 1688 83
= 229 280
imp 1690 83
all 1691
imp 1692 83
+ 280 8
= 1422 1694
imp 1695 83
all 1696
imp 1697 83
imp 166 1698
imp 1693 1699
+ 297 0
= 1701 577
imp 1702 83
all 1703
imp 1704 83
+ 1282 0
+ 577 8
= 1706 1707
imp 1708 83
all 1709
imp 1710 83
imp 92 1711
imp 1705 1712
all 1713
s 203
+ 1715 0
= 1716 96
imp 1717 83
all 1718
imp 1719 83
+ 1715 20
+ 1721 0
= 1722 119
imp 1723 83
all 1724
imp 1725 83
imp 92 1726
imp 1720 1727
all 1728
all 1729
spec 128 9 243
spec 1730 234 1731
spec 1714 147 1732
spec 1700 8 1733
= 9 234
imp 566 249
spec 94 9 243
spec 1736 234 1737
= 0 266
refl 234
law 1740
subst 1739 234 9 243 1741
mp 1735 1738 1742
mp 1689 1734 1743
mp 178 1744 243
mp 1409 1685 1745
mp 1401 1403 1746
intro 1747
mp 1392 1394 1748
mp 92 1391 1749
intro 1750
imp 240 83
= 10 228
imp 1753 83
all 1754
imp 1755 83
imp 250 1756
spec 180 9 243
spec 1757 20 1758
+ 20 96
s 1760
+ 1761 0
= 1762 1760
imp 1763 83
all 1764
imp 1765 83
+ 8 20
spec 143 1767 243
+ 96 130
+ 1769 0
= 1770 1760
imp 1771 83
all 1772
imp 1773 83
= 1762 1769
imp 1775 83
all 1776
imp 1777 83
+ 96 111
s 1779
+ 1780 0
+ 111 228
= 1781 1782
imp 1783 83
all 1784
imp 1785 83
+ 1782 0
= 1787 8
imp 1788 83
all 1789
imp 1790 83
= 1781 8
imp 1792 83
all 1793
imp 1794 83
imp 1791 1795
imp 1786 1796
+ 111 203
s 1798
+ 1799 0
= 1800 20
imp 1801 83
all 1802
imp 1803 83
= 1800 8
imp 1805 83
all 1806
imp 1807 83
imp 92 1808
imp 1804 1809
all 1810
+ 20 9
s 1767
spec 109 1813 243
spec 1811 1812 1814
spec 1797 1767 1815
+ 1813 1
= 1817 1812
spec 1776 1 243
+ 1761 1
= 1820 0
+ 343 54
+ 322 1822
+ 51 1823
= 0 1769
= 1769 0
+ 343 1
+ 329 1827
+ 51 1828
+ 1829 334
+ 1828 333
= 1831 1823
+ 359 1
+ 195 1833
+ 1834 344
+ 359 54
+ 343 1836
= 1835 1837
+ 51 1834
+ 1839 350
+ 51 1837
= 1840 1841
imp 1838 1842
imp 506 1843
+ 375 1
+ 340 1845
+ 1846 360
= 1847 8
+ 51 1846
+ 1849 364
= 1850 514
imp 1848 1851
imp 506 1852
all 1853
+ 1024 1
+ 356 1855
+ 1856 376
= 1857 8
+ 51 1856
+ 1859 380
= 1860 213
imp 1858 1861
imp 519 1862
all 1863
all 1864
* 54 202
+ 1866 1
+ 372 1867
+ 1868 96
= 1869 8
+ 51 1868
+ 1871 393
= 1872 213
imp 1870 1873
imp 519 1874
all 1875
all 1876
all 1877
spec 541 1828 542
spec 1878 333 1879
spec 1865 1 1880
spec 1854 1823 1881
spec 1844 0 1882
mp 506 1883 548
+ 1827 330
= 1885 1822
+ 1833 341
= 1887 1836
+ 51 1833
+ 1889 437
+ 55 1836
= 1890 1891
imp 1888 1892
imp 433 1893
+ 1845 357
= 1895 8
+ 51 1845
+ 1897 446
= 1898 366
imp 1896 1899
imp 433 1900
all 1901
+ 1855 373
= 1903 8
+ 51 1855
+ 1905 456
= 1906 213
imp 1904 1907
imp 452 1908
all 1909
all 1910
+ 1867 96
= 1912 8
+ 51 1867
+ 1914 466
= 1915 213
imp 1913 1916
imp 452 1917
all 1918
all 1919
all 1920
spec 482 1827 495
spec 1921 330 1922
spec 1911 54 1923
spec 1902 1822 1924
spec 1894 8 1925
mp 433 1926 501
+ 55 1
+ 1928 507
+ 55 54
= 1929 1930
imp 433 1931
imp 339 1932
= 1929 366
imp 695 1934
imp 339 1935
all 1936
= 1929 213
imp 695 1938
imp 371 1939
all 1940
all 1941
+ 1928 393
= 1943 213
imp 706 1944
imp 371 1945
all 1946
all 1947
all 1948
spec 409 1 422
spec 1949 54 1950
spec 1942 54 1951
spec 1937 54 1952
spec 1933 20 1953
mp 339 1954 428
mp 433 1955 501
mp 1886 1927 1956
mp 1832 1884 1957
= 20 1829
+ 329 1834
= 96 1960
+ 1960 0
= 1769 1962
imp 566 1963
imp 1961 1964
= 111 8
= 1782 11
imp 572 1967
imp 1966 1968
all 1969
= 203 8
+ 203 20
= 1972 11
imp 183 1973
imp 1971 1974
all 1975
all 1976
spec 190 20 243
spec 1977 9 1978
spec 1970 1829 1979
spec 1965 334 1980
= 0 1960
= 1960 0
+ 1 20
spec 6 20 243
+ 1 1828
+ 1 1834
= 1987 5
= 1834 0
+ 1 1827
+ 1 1833
= 1991 5
= 1833 0
+ 20 1
add0 20
law 1995
= 1833 2
spec 56 20 243
refl 1827
law 1999
subst 1997 343 20 1998 2000
subst 1993 1994 20 1996 2001
refl 1990
law 2003
subst 1992 1827 20 2002 2004
+ 0 1833
= 1834 2006
refl 1828
law 2008
subst 2007 329 1 765 2009
subst 1989 1990 1984 2005 2010
subst 1989 1984 20 1985 2011
refl 1986
law 2013
subst 1988 1828 20 2012 2014
+ 0 1834
= 1960 2016
refl 1829
law 2018
subst 2017 51 1 974 2019
subst 1983 1986 1984 2015 2020
subst 1983 1984 20 1985 2021
subst 1982 1829 20 2022 2019
mp 1959 1981 2023
mp 562 2024 984
subst 1826 1830 1824 1958 2025
refl 1812
law 2027
subst 1825 1812 1824 2026 2028
+ 1824 990
+ 1823 591
= 2031 1823
+ 1837 598
= 2033 1837
+ 1841 996
= 2035 1841
imp 2034 2036
imp 506 2037
+ 375 54
+ 359 2039
+ 2040 608
= 2041 8
+ 51 2040
+ 2043 1006
= 2044 514
imp 2042 2045
imp 506 2046
all 2047
+ 1024 54
+ 375 2049
+ 2050 619
= 2051 8
+ 51 2050
+ 2053 1017
= 2054 213
imp 2052 2055
imp 519 2056
all 2057
all 2058
+ 1866 54
+ 1024 2060
+ 2061 96
= 2062 8
+ 51 2061
+ 2064 393
= 2065 213
imp 2063 2066
imp 519 2067
all 2068
all 2069
all 2070
spec 541 1823 542
spec 2071 591 2072
spec 2059 1 2073
spec 2048 1823 2074
spec 2038 0 2075
mp 506 2076 548
+ 1822 590
= 2078 1822
+ 1836 597
= 2080 1836
+ 1891 652
= 2082 1891
imp 2081 2083
imp 339 2084
+ 2039 607
= 2086 8
+ 55 2039
+ 2088 659
= 2089 366
imp 2087 2090
imp 339 2091
all 2092
+ 2049 618
= 2094 8
+ 55 2049
+ 2096 667
= 2097 213
imp 2095 2098
imp 371 2099
all 2100
all 2101
+ 2060 96
= 2103 8
+ 55 2060
+ 2105 393
= 2106 213
imp 2104 2107
imp 371 2108
all 2109
all 2110
all 2111
spec 409 1822 422
spec 2112 590 2113
spec 2102 54 2114
spec 2093 1822 2115
spec 2085 8 2116
mp 339 2117 428
+ 1930 690
= 2119 1930
imp 339 2120
imp 339 2121
= 2119 366
imp 903 2123
imp 339 2124
all 2125
= 2119 213
imp 903 2127
imp 371 2128
all 2129
all 2130
+ 1930 393
= 2132 213
imp 526 2133
imp 371 2134
all 2135
all 2136
all 2137
spec 409 54 422
spec 2138 1 2139
spec 2131 54 2140
spec 2126 54 2141
spec 2122 20 2142
mp 339 2143 428
mp 339 2144 428
mp 2079 2118 2145
mp 2032 2077 2146
= 1813 1824
+ 329 1837
= 1761 2149
+ 2149 0
= 1820 2151
imp 1123 2152
imp 2150 2153
= 1780 8
+ 1780 1
= 2156 11
imp 1123 2157
imp 2155 2158
all 2159
= 1799 8
+ 1799 20
= 2162 11
imp 183 2163
imp 2161 2164
all 2165
all 2166
spec 190 1813 243
spec 2167 1 2168
spec 2160 1824 2169
spec 2154 990 2170
= 1761 0
+ 54 1767
+ 54 1760
= 2174 0
+ 322 1827
+ 51 2176
+ 593 2177
+ 331 2176
= 2179 1823
+ 343 1833
+ 342 2181
= 2182 1837
+ 51 2181
+ 602 2184
= 2185 1841
imp 2183 2186
imp 506 2187
+ 359 1845
+ 358 2189
= 2190 8
+ 51 2189
+ 612 2192
= 2193 514
imp 2191 2194
imp 506 2195
all 2196
+ 375 1855
+ 374 2198
= 2199 8
+ 51 2198
+ 623 2201
= 2202 213
imp 2200 2203
imp 519 2204
all 2205
all 2206
spec 861 2176 862
spec 2207 1 2208
spec 2197 1823 2209
spec 2188 0 2210
mp 506 2211 548
+ 330 1827
= 2213 1822
+ 341 1833
= 2215 1836
+ 55 1833
+ 436 2217
= 2218 1891
imp 2216 2219
imp 433 2220
+ 357 1845
= 2222 8
+ 55 1845
+ 445 2224
= 2225 366
imp 2223 2226
imp 433 2227
all 2228
+ 373 1855
= 2230 8
+ 55 1855
+ 455 2232
= 2233 213
imp 2231 2234
imp 452 2235
all 2236
all 2237
spec 473 1827 496
spec 2238 54 2239
spec 2229 1822 2240
spec 2221 8 2241
mp 433 2242 501
+ 507 1928
= 2244 1930
imp 339 2245
imp 433 2246
= 2244 366
imp 903 2248
imp 433 2249
all 2250
= 2244 213
imp 903 2252
imp 452 2253
all 2254
all 2255
+ 507 466
= 2257 213
imp 526 2258
imp 452 2259
all 2260
all 2261
all 2262
spec 482 54 495
spec 2263 1 2264
spec 2256 54 2265
spec 2251 54 2266
spec 2247 20 2267
mp 433 2268 501
mp 339 2269 428
mp 2214 2243 2270
mp 2180 2212 2271
= 1767 2177
= 1760 0
= 2174 924
imp 2274 2275
imp 923 2276
= 1779 0
+ 54 1779
= 2279 11
imp 2278 2280
imp 928 2281
all 2282
spec 938 1767 939
spec 2283 593 2284
spec 2277 2177 2285
mp 723 2286 815
+ 823 1829
+ 822 1828
= 2289 2176
+ 827 1834
= 2291 2181
+ 830 1839
= 2293 2184
imp 2292 2294
imp 506 2295
+ 835 1846
= 2297 8
+ 838 1849
= 2299 514
imp 2298 2300
imp 506 2301
all 2302
+ 844 1856
= 2304 8
+ 847 1859
= 2306 213
imp 2305 2307
imp 519 2308
all 2309
all 2310
+ 1024 630
+ 2312 96
= 2313 8
+ 51 2312
+ 2315 393
= 2316 213
imp 2314 2317
imp 519 2318
all 2319
all 2320
all 2321
spec 541 822 542
spec 2322 1828 2323
spec 2311 1 2324
spec 2303 2176 2325
spec 2296 0 2326
mp 506 2327 548
+ 590 1827
= 2329 1827
+ 597 1833
= 2331 1833
+ 872 1889
= 2333 2217
imp 2332 2334
imp 339 2335
+ 607 1845
= 2337 8
+ 879 1897
= 2339 366
imp 2338 2340
imp 339 2341
all 2342
+ 618 1855
= 2344 8
+ 887 1905
= 2346 213
imp 2345 2347
imp 371 2348
all 2349
all 2350
+ 55 630
+ 2352 393
= 2353 213
imp 675 2354
imp 371 2355
all 2356
all 2357
all 2358
spec 409 590 422
spec 2359 1827 2360
spec 2351 54 2361
spec 2343 1827 2362
spec 2336 8 2363
mp 339 2364 428
+ 690 1928
= 2366 1928
imp 506 2367
imp 433 2368
= 505 8
= 2366 366
imp 2370 2371
imp 433 2372
all 2373
= 2366 213
imp 2370 2375
imp 452 2376
all 2377
all 2378
+ 690 466
= 2380 213
imp 706 2381
imp 452 2382
all 2383
all 2384
all 2385
spec 482 1 495
spec 2386 1 2387
spec 2379 54 2388
spec 2374 1 2389
spec 2369 20 2390
mp 433 2391 501
mp 506 2392 548
mp 2330 2365 2393
mp 2290 2328 2394
= 20 944
+ 944 0
= 1760 2397
imp 929 2398
imp 2396 2399
= 111 0
= 1779 11
imp 2401 2402
imp 182 2403
all 2404
= 117 11
imp 183 2406
imp 1966 2407
all 2408
all 2409
spec 190 8 243
spec 2410 20 2411
spec 2405 823 2412
spec 2400 1829 2413
mp 921 2414 980
mp 1959 2415 2023
subst 2274 2288 2177 2395 2416
mp 2273 2287 2417
subst 2175 2178 1824 2272 2418
spec 193 1767 243
subst 2172 2173 1824 2419 2420
mp 2148 2171 2421
mp 1119 2422 1319
subst 1821 2030 1824 2147 2423
subst 1821 1824 1812 2029 2424
mp 1818 1819 2425
intro 2426
mp 1778 1816 2427
= 1787 119
imp 2429 83
all 2430
imp 2431 83
imp 249 2432
imp 116 2433
+ 203 0
= 2435 111
imp 2436 83
all 2437
imp 2438 83
+ 1972 0
+ 111 8
= 2440 2441
imp 2442 83
all 2443
imp 2444 83
imp 92 2445
imp 2439 2446
all 2447
+ 202 0
= 2449 96
imp 2450 83
all 2451
imp 2452 83
+ 202 20
+ 2454 0
= 2455 119
imp 2456 83
all 2457
imp 2458 83
imp 92 2459
imp 2453 2460
all 2461
all 2462
spec 128 20 243
spec 2463 8 2464
spec 2448 9 2465
spec 2434 20 2466
mp 101 2467 243
mp 240 2468 243
mp 1774 2428 2469
mp 1766 1768 2470
intro 2471
mp 1752 1759 2472
mp 233 243 2473
mp 235 1751 2474
intro 2475
imp 242 83
imp 236 2477
mp 242 243 243
intro 2479
intro 2480
mp 2478 243 2481
intro 2482
dne 2483
mp 242 2476 2484
intro 2485
mp 236 243 243
intro 2487
intro 2488
mp 2478 243 2489
intro 2490
dne 2491
mp 236 2486 2492
intro 2493
intro 2494
gen 2495
gen 2496
gen 2497
intro 2498
imp 158 83
spec 180 0 243
spec 179 8 2501
mp 2500 2502 243
mp 166 243 2503
intro 2504
dne 2505
intro 2506
gen 2507
gen 2508
mp 227 2499 2509
intro 2510
v n7
* 2512 8
+ 2513 203
* 202 8
+ 2515 111
+ 2514 2516
= 2517 0
* 204 0
+ 2519 206
+ 2512 202
* 2521 8
+ 203 111
+ 2522 2523
= 2524 0
+ 70 206
* 96 8
+ 2527 2523
+ 2527 0
= 2528 2529
refl 2526
law 2531
subst 2530 206 8 243 2532
+ 64 2523
= 2524 2534
refl 2520
law 2536
subst 2535 204 20 243 2537
subst 2525 2526 213 2533 2538
* 0 203
* 0 202
+ 2541 1779
+ 2540 2542
= 0 2524
+ 2540 2541
+ 2545 1779
* 8 202
* 8 2512
+ 2547 2548
+ 2549 0
+ 2548 0
+ 2547 2551
= 2550 2552
* 20 2512
+ 2554 8
+ 2555 0
+ 2554 11
= 2556 2557
all 2558
spec 26 2540 243
spec 2559 2541 2560
spec 2553 1779 2561
+ 2545 206
+ 2549 2523
= 2564 2550
+ 0 203
= 2435 2566
spec 18 111 243
spec 2567 96 2568
refl 2563
law 2570
subst 2565 206 1779 2569 2571
+ 0 2523
= 2524 2573
= 2522 0
+ 203 202
* 2576 0
+ 202 2512
* 2578 8
= 2579 0
+ 210 208
+ 2515 2513
= 2582 0
+ 2540 208
+ 2547 2513
+ 2547 0
= 2585 2586
* 2512 0
* 0 2512
= 2588 2589
spec 66 202 243
spec 2590 0 2591
refl 2584
law 2593
subst 2587 208 2541 2592 2594
+ 0 2513
= 2582 2596
= 208 2541
spec 66 203 243
spec 2598 0 2599
refl 2581
law 2601
subst 2597 210 2540 2600 2602
subst 2583 2584 2545 2595 2603
* 2578 0
+ 208 2588
= 2605 2606
+ 2512 8
* 2608 0
+ 2588 59
= 2609 2610
all 2611
spec 80 203 243
spec 2612 202 2613
spec 2607 0 2614
subst 2580 2581 2545 2604 2615
= 2522 64
+ 2512 0
+ 0 2512
= 2618 2619
spec 18 202 243
spec 2620 203 2621
refl 2519
law 2623
subst 2617 204 2576 2622 2624
subst 2575 2577 2545 2616 2625
subst 2574 2519 2545 2626 2537
subst 2525 2563 2546 2572 2627
subst 2525 2546 2543 2562 2628
subst 2544 2520 2543 2629 2537
+ 2541 111
+ 2540 96
+ 2631 2632
+ 2548 203
+ 2547 111
+ 2634 2635
= 2636 0
+ 2540 1779
+ 2541 2638
+ 2548 2586
= 2640 2552
v n8
* 20 2642
+ 2643 11
+ 2643 0
+ 8 2645
= 2644 2646
all 2647
spec 37 2541 243
spec 2648 2540 2649
spec 2641 1779 2650
+ 111 2632
+ 2541 2652
+ 203 2635
+ 2548 2654
= 2655 2551
= 2654 0
+ 2540 206
+ 2547 2523
= 2659 2586
refl 2658
law 2661
subst 2660 206 1779 2569 2662
+ 203 2586
+ 2547 2435
= 2664 2665
+ 202 11
+ 8 2449
= 2667 2668
all 2669
spec 37 111 243
spec 2670 2540 2671
spec 2666 96 2672
subst 2657 2658 2638 2663 2673
refl 2653
law 2675
subst 2656 2652 2638 2674 2676
+ 2634 0
+ 2548 2435
= 2678 2679
+ 2643 8
+ 2681 0
= 2682 2644
all 2683
spec 26 2541 243
spec 2684 111 2685
spec 2680 2632 2686
subst 2637 2653 2639 2677 2687
subst 2637 2639 2543 2651 2688
+ 2631 211
+ 2634 2516
= 2691 2678
+ 0 111
= 2516 2693
refl 211
law 2695
subst 2694 210 2540 2600 2696
refl 2690
law 2698
subst 2692 211 2632 2697 2699
+ 0 2516
= 2517 2701
= 2514 2566
refl 209
law 2704
subst 2703 208 2541 2592 2705
refl 212
law 2707
subst 2702 209 2631 2706 2708
subst 2518 2690 2633 2700 2709
subst 2518 2633 2543 2689 2710
subst 2518 2543 2520 2630 2711
subst 2518 2520 213 2539 2712
intro 2713
intro 2714
gen 2715
gen 2716
gen 2717
gen 2718
gen 2719
gen 2720
gen 2721
mp 223 2511 2722
intro 2723
+ 340 8
= 0 2725
= 2725 0
spec 6 0 243
= 2725 16
refl 196
law 2730
subst 2729 195 1 755 2731
subst 2727 5 0 2728 2732
subst 2726 196 0 2733 2731
subst 183 0 196 2734 243
intro 2735
gen 2736
gen 2737
gen 2738
mp 201 2724 2739
intro 2740
spec 18 0 243
spec 17 54 2742
s 2
s 953
= 2745 147
refl 2744
law 2747
subst 2746 2 0 743 2748
addS 0 1
law 2750
subst 589 2744 147 2749 2751
subst 1739 234 147 2752 1741
subst 1511 234 192 2743 2753
gen 2754
mp 194 2741 2755
intro 2756
= 206 0
= 1760 28
refl 1767
law 2760
subst 2759 20 0 243 2761
+ 0 96
= 206 2763
refl 184
law 2765
subst 2764 96 8 243 2766
subst 2758 1767 11 2762 2767
intro 2768
intro 2769
gen 2770
gen 2771
gen 2772
gen 2773
mp 191 2757 2774
intro 2775
= 0 8
imp 2777 83
spec 169 0 243
spec 168 8 2779
imp 105 83
imp 2781 254
spec 160 8 243
spec 2782 0 2783
mp 154 2784 243
mp 158 2780 2785
imp 183 105
spec 94 8 243
spec 2787 0 2788
refl 0
law 2790
subst 2777 0 8 243 2791
mp 88 2789 2792
mp 92 243 2793
intro 2794
mp 2778 2786 2795
intro 2796
gen 2797
gen 2798
mp 181 2776 2799
intro 2800
= 131 20
imp 2802 83
all 2803
imp 2804 83
spec 143 8 243
= 229 20
imp 2807 83
all 2808
imp 2809 83
imp 92 249
imp 2810 2811
= 1701 20
imp 2813 83
all 2814
imp 2815 83
= 1701 8
imp 2817 83
all 2818
imp 2819 83
imp 92 2820
imp 2816 2821
all 2822
spec 109 9 243
spec 2823 0 2824
spec 2812 8 2825
imp 183 83
imp 2827 249
imp 105 2828
spec 169 8 243
spec 2829 0 2830
mp 92 2831 243
mp 162 2832 243
mp 166 2826 2833
mp 158 2834 243
mp 2805 2806 2835
intro 2836
dne 2837
intro 2838
intro 2839
gen 2840
gen 2841
mp 174 2801 2842
intro 2843
spec 152 0 243
mp 146 2845 243
= 1701 96
imp 2847 83
all 2848
imp 2849 83
spec 2848 0 243
= 1349 0
= 0 96
= 0 117
refl 119
law 2855
subst 2854 119 20 243 2856
refl 20
law 2858
subst 2853 20 119 2857 2859
= 1349 112
= 0 20
refl 8
law 2863
subst 2862 8 147 243 2864
+ 54 2763
+ 96 147
+ 111 9
= 0 2868
= 2868 0
+ 96 192
+ 111 819
= 2872 0
+ 54 97
+ 54 2441
= 2875 192
= 112 2693
spec 18 96 243
spec 2877 0 2878
refl 2874
law 2880
subst 2876 97 2763 2879 2881
+ 111 192
+ 54 112
= 2883 2884
+ 203 11
+ 8 2435
= 2886 2887
all 2888
spec 37 96 243
spec 2889 54 2890
spec 2885 0 2891
subst 2873 2874 2866 2882 2892
= 2868 112
refl 2867
law 2895
subst 2894 147 192 2754 2896
subst 2870 2871 2866 2893 2897
subst 2869 2867 2866 2898 2896
+ 525 0
+ 54 111
+ 2901 8
= 2902 0
+ 2901 0
= 2904 2884
+ 819 0
+ 54 11
= 2906 2907
all 2908
spec 26 54 243
spec 2909 96 2910
spec 2905 0 2911
subst 2903 2874 2866 2882 2912
= 1349 16
= 297 0
spec 2877 54 2878
= 0 1357
= 1357 0
+ 96 1
s 2919
+ 111 1
s 2921
= 2922 147
add0 96
law 2924
refl 2920
law 2926
subst 2923 2919 96 2925 2927
addS 96 1
law 2929
subst 2918 2920 228 2928 2930
refl 577
law 2932
subst 2917 577 228 2931 2933
subst 2915 577 525 2916 2934
refl 229
law 2936
subst 2914 228 525 2935 2937
subst 2852 2900 2866 2913 2938
subst 2852 2866 2867 2899 2939
subst 2861 147 8 2865 2940
subst 2852 119 20 2860 2941
mp 2807 2851 2942
intro 2943
mp 2850 243 2944
intro 2945
gen 2946
mp 150 2846 2947
intro 2948
dne 2949
mp 2810 243 2950
intro 2951
= 96 97
subst 2777 0 1 243 2791
= 0 2919
refl 1994
law 2956
subst 2955 1994 20 1996 2957
subst 2953 1 0 2954 2958
subst 929 28 8 243 2959
mp 40 243 2960
intro 2961
dne 2962
mp 2810 243 2963
intro 2964
mp 146 2952 2965
intro 2966
dne 2967
mp 2810 243 2968
intro 2969
gen 2970
mp 91 243 2971
intro 2972
dne 2973
intro 2974
intro 2975
gen 2976
gen 2977
mp 170 2844 2978
intro 2979
= 11 130
imp 2981 83
all 2982
imp 2983 83
imp 224 2984
all 2985
imp 160 2986
all 2987
imp 86 83
= 11 1
imp 2990 83
all 2991
imp 2992 83
imp 2989 2993
all 2994
ind 160
spec 86 0 243
mp 86 243 2997
intro 2998
dne 2999
intro 3000
gen 3001
mp 2995 2996 3002
= 28 228
imp 3004 83
all 3005
imp 3006 83
= 11 297
imp 3008 83
all 3009
imp 3010 83
spec 137 0 243
spec 136 20 3012
= 112 8
imp 3014 83
all 3015
imp 3016 83
imp 3017 83
= 11 111
imp 3019 83
all 3020
imp 3021 83
imp 3018 3022
spec 3023 0 243
= 1701 9
imp 3025 83
all 3026
imp 3027 83
imp 3017 3028
spec 137 20 243
spec 3029 0 3030
mp 105 3031 243
subst 2820 147 8 2865 3032
mp 2810 243 3033
intro 3034
mp 2781 3024 3035
mp 254 3013 3036
subst 3011 147 8 2865 3037
mp 3007 243 3038
intro 3039
gen 3040
mp 150 2846 3041
intro 3042
dne 3043
mp 2984 243 3044
intro 3045
= 11 228
imp 3047 83
all 3048
imp 3049 83
spec 86 9 243
subst 3050 1 0 2954 3051
mp 2984 243 3052
intro 3053
mp 146 3046 3054
intro 3055
dne 3056
intro 3057
gen 3058
intro 3059
gen 3060
mp 2988 3003 3061
mp 161 2980 3062
intro 3063
= 147 1
imp 3065 83
= 9 147
imp 3067 83
all 3068
imp 3069 83
imp 3066 3070
imp 152 3071
all 3072
imp 1310 83
= 1 147
imp 3075 83
all 3076
imp 3077 83
imp 3074 3078
ind 152
mp 1310 243 1316
intro 3081
dne 3082
intro 3083
mp 3079 3080 3084
= 147 147
spec 3068 0 243
refl 147
law 3088
mp 3086 3087 3089
intro 3090
intro 3091
intro 3092
gen 3093
mp 3073 3085 3094
mp 153 3064 3095
intro 3096
nz 0
law 3098
+ 8 147
= 3100 953
+ 0 9
= 3102 2
= 9 1
imp 3103 3104
+ 0 130
= 3106 16
= 130 8
imp 3107 3108
all 3109
spec 49 147 243
spec 3110 1 3111
spec 3105 8 3112
= 1812 0
= 0 1994
refl 953
law 3116
subst 3115 953 8 955 3117
subst 1184 8 953 3118 243
+ 54 16
= 0 258
+ 820 8
= 3122 0
+ 54 21
= 3124 192
= 28 45
spec 18 8 243
spec 3126 0 3127
refl 2907
law 3129
subst 3125 11 16 3128 3130
+ 820 0
+ 54 28
= 3132 3133
spec 2909 8 2910
spec 3134 0 3135
subst 3123 2907 3120 3131 3136
= 258 16
spec 3126 54 3127
= 0 280
= 280 0
s 1994
= 3142 147
refl 2745
law 3144
subst 3143 953 8 955 3145
addS 8 1
law 3147
subst 3141 2745 9 3146 3148
refl 266
law 3150
subst 3140 266 9 3149 3151
subst 566 266 819 3139 3152
refl 10
law 3154
subst 3138 9 819 3153 3155
subst 1184 2906 3120 3137 3156
subst 3121 10 3120 3157 3155
+ 8 192
+ 20 819
= 3160 0
+ 20 192
= 3162 3133
+ 96 11
+ 8 97
= 3164 3165
all 3166
spec 37 8 243
spec 3167 54 3168
spec 3163 0 3169
subst 3161 2907 3120 3131 3170
= 1812 28
refl 3100
law 3173
subst 3172 147 192 2754 3174
subst 3114 3159 3120 3171 3175
subst 3114 3120 10 3158 3176
subst 3114 10 953 3119 3177
mp 3101 3113 3178
mp 3065 3099 3179
mp 83 243 3180
intro 3181
gen 3182
mp 141 243 3183
intro 3184
dne 3185
intro 3186
gen 3187
mp 144 3097 3188
intro 3189
spec 231 0 243
= 1336 147
= 0 119
refl 28
law 3194
subst 3193 28 8 243 3195
subst 2862 8 28 3196 2864
= 1336 0
+ 54 45
s 28
s 119
= 0 3201
= 3201 0
+ 45 54
+ 8 96
+ 3205 54
= 3206 0
+ 0 820
= 3159 2907
spec 37 0 243
spec 36 54 3210
spec 3209 20 3211
+ 0 280
+ 8 577
= 3214 11
= 97 2763
spec 18 20 243
spec 3216 54 3217
refl 3213
law 3219
subst 3215 280 820 3218 3220
+ 3205 0
= 3222 3165
spec 26 0 243
spec 25 20 3224
spec 3223 54 3225
subst 3207 3213 3208 3221 3226
subst 3207 3208 3199 3212 3227
s 45
= 0 3206
+ 45 1
s 3231
+ 3205 1
s 3233
= 3234 147
add0 45
law 3236
refl 3232
law 3238
subst 3235 3231 45 3237 3239
addS 45 1
law 3241
subst 3207 3232 3229 3240 3242
refl 3204
law 3244
subst 3230 3204 3229 3243 3245
= 3201 147
spec 3216 0 3217
refl 3200
law 3249
subst 3247 28 45 3248 3250
subst 3203 3229 3204 3246 3251
subst 3203 3204 3199 3228 3252
subst 3202 3200 3199 3253 3250
+ 525 8
= 3255 0
+ 54 119
= 3257 192
refl 3133
law 3259
subst 3258 28 45 3248 3260
= 2900 2874
spec 2909 20 2910
spec 3262 0 3263
subst 3256 3133 3199 3261 3264
= 1336 16
= 0 577
= 577 0
= 2920 147
refl 3142
law 3270
subst 3269 1994 20 1996 3271
addS 20 1
law 3273
subst 3268 3142 130 3272 3274
refl 280
law 3276
subst 3267 280 130 3275 3277
subst 572 280 820 3218 3278
refl 131
law 3280
subst 3266 130 820 3279 3281
subst 3198 3132 3199 3265 3282
subst 3198 3199 3200 3254 3283
subst 3192 28 8 3197 3284
mp 132 3191 3285
intro 3286
mp 233 243 3287
intro 3288
gen 3289
mp 91 243 3290
intro 3291
dne 3292
intro 3293
gen 3294
gen 3295
mp 138 3190 3296
intro 3297
+ 203 96
+ 3299 0
= 3300 117
imp 3301 83
all 3302
imp 3303 83
+ 202 111
+ 3305 0
= 3306 3299
imp 3307 83
all 3308
imp 3309 83
+ 3299 11
= 3311 117
spec 3308 11 243
+ 3305 21
= 3314 2763
+ 203 8
= 0 203
= 0 2454
refl 3316
law 3319
subst 3318 3316 111 243 3320
refl 111
law 3322
subst 3317 111 3316 3321 3323
= 3314 2455
= 0 2441
refl 97
law 3327
subst 3326 97 20 243 3328
subst 2853 20 97 3329 2859
= 3314 0
+ 96 203
+ 8 3332
+ 0 3333
+ 3316 97
+ 2454 2441
= 0 3336
= 3336 0
+ 8 203
+ 3339 2763
+ 20 202
+ 8 111
+ 3341 3342
= 3343 0
+ 0 3332
+ 8 3345
spec 3167 0 3168
spec 35 3332 3347
+ 203 2763
+ 8 3349
+ 202 3342
+ 20 3351
= 3352 28
= 3351 0
+ 0 3299
+ 8 3305
= 3356 11
+ 0 202
= 2449 3358
spec 18 203 243
spec 3359 96 3360
refl 3355
law 3362
subst 3357 3299 3332 3361 3363
+ 2512 11
+ 8 2618
= 3365 3366
all 3367
spec 37 203 243
spec 3368 0 3369
spec 2669 96 3370
subst 3354 3355 3345 3364 3371
refl 3350
law 3373
subst 3353 3349 3345 3372 3374
+ 3341 0
+ 20 2449
= 3376 3377
+ 119 0
= 3379 3164
all 3380
spec 26 8 243
spec 3381 203 3382
spec 3378 2763 3383
subst 3344 3350 3346 3375 3384
subst 3344 3346 3334 3348 3385
+ 3339 97
+ 3341 2441
= 3388 3376
refl 3387
law 3390
subst 3389 97 2763 2879 3391
+ 0 2441
= 3336 3393
spec 3359 8 3360
refl 3335
law 3396
subst 3394 3316 3339 3395 3397
subst 3338 3387 3340 3392 3398
subst 3338 3340 3334 3386 3399
subst 3337 3335 3334 3400 3397
+ 3332 16
+ 111 202
+ 3403 1767
= 3404 0
+ 0 3339
+ 96 3406
+ 8 3341
+ 111 3408
= 3409 0
+ 96 3339
+ 0 3411
+ 111 3341
+ 8 3413
= 3414 11
+ 111 28
+ 20 112
= 3416 3417
spec 2889 8 2890
spec 3418 203 3419
refl 3412
law 3421
subst 3415 3411 3333 3420 3422
+ 111 11
+ 8 112
= 3424 3425
spec 2889 0 2890
spec 3426 3339 3427
subst 3410 3412 3334 3423 3428
+ 203 16
+ 96 3430
+ 202 1767
+ 111 3432
= 3433 112
= 3432 0
+ 0 3316
+ 8 2454
= 3437 11
refl 3436
law 3439
subst 3438 3316 3339 3395 3440
spec 2669 8 3370
subst 3435 3436 3406 3441 3442
refl 3431
law 3444
subst 3434 3430 3406 3443 3445
+ 3403 0
+ 111 2449
= 3447 3448
+ 3316 0
= 3450 2886
all 3451
spec 26 96 243
spec 3452 203 3453
spec 3449 16 3454
subst 3405 3431 3407 3446 3455
subst 3405 3407 3334 3429 3456
+ 3332 11
+ 3403 21
= 3459 3447
refl 3458
law 3461
subst 3460 11 16 3128 3462
+ 0 21
= 3314 3464
refl 3311
law 3466
subst 3465 3299 3332 3361 3467
subst 3331 3458 3402 3463 3468
subst 3331 3402 3334 3457 3469
subst 3331 3334 3335 3401 3470
subst 3325 97 20 3330 3471
subst 3315 3316 111 3324 3472
mp 3312 3313 3473
intro 3474
mp 3310 243 3475
intro 3476
gen 3477
mp 100 243 3478
intro 3479
dne 3480
mp 3304 243 3481
intro 3482
gen 3483
mp 115 243 3484
intro 3485
dne 3486
intro 3487
intro 3488
gen 3489
gen 3490
gen 3491
gen 3492
mp 129 3298 3493
intro 3494
= 112 20
imp 3496 83
all 3497
imp 3498 83
= 2435 96
imp 3500 83
all 3501
imp 3502 83
= 3424 20
spec 3501 11 243
+ 203 21
= 3506 0
= 3506 16
= 0 111
= 0 1972
refl 2441
law 3511
subst 3510 2441 96 243 3512
refl 96
law 3514
subst 3509 96 2441 3513 3515
+ 0 3342
+ 2441 0
+ 1972 8
= 0 3519
= 3519 0
+ 3342 0
+ 20 203
+ 3523 8
= 3524 0
+ 8 2693
spec 35 111 3347
+ 20 3316
= 3528 28
spec 2567 0 2568
refl 3425
law 3531
subst 3529 112 2693 3530 3532
+ 3523 0
+ 20 2435
= 3534 3535
spec 3381 111 3382
spec 3536 0 3537
subst 3525 3425 3526 3533 3538
subst 3525 3526 3517 3527 3539
= 3519 16
spec 2567 8 2568
refl 3518
law 3543
subst 3541 2441 3342 3542 3544
subst 3521 3522 3517 3540 3545
subst 3520 3518 3517 3546 3544
+ 111 16
+ 203 1767
= 3549 0
+ 8 1972
= 3551 11
refl 3393
law 3553
subst 3552 2441 3342 3542 3554
spec 2670 0 2671
spec 2888 8 3556
subst 3550 3393 3517 3555 3557
= 3506 2435
refl 3424
law 3560
subst 3559 11 16 3128 3561
subst 3507 3548 3517 3558 3562
subst 3507 3517 3518 3547 3563
subst 3508 2441 96 3516 3564
subst 3507 97 20 3330 3565
mp 3504 3505 3566
intro 3567
mp 3503 243 3568
intro 3569
gen 3570
mp 100 243 3571
intro 3572
dne 3573
mp 3499 243 3574
intro 3575
gen 3576
mp 100 243 3577
intro 3578
dne 3579
intro 3580
intro 3581
gen 3582
gen 3583
gen 3584
mp 110 3495 3585
intro 3586
= 953 0
spec 90 1 243
= 1994 0
subst 3590 8 0 243 955
mp 3588 3589 3591
intro 3592
intro 3593
gen 3594
gen 3595
mp 95 3587 3596
intro 3597
spec 84 0 243
mp 6 3599 2728
intro 3600
gen 3601
mp 87 3598 3602
intro 3603
* 184 8
= 3605 0
* 0 21
* 8 184
= 3608 0
* 0 20
+ 3610 64
* 8 96
* 8 20
+ 3612 3613
= 3614 0
+ 70 64
+ 2527 3613
= 3617 2529
spec 66 0 243
spec 65 8 3619
refl 3616
law 3621
subst 3618 64 59 3620 3622
+ 0 3613
= 3614 3624
spec 65 20 3619
refl 3611
law 3627
subst 3625 3610 70 3626 3628
subst 3615 3616 77 3623 3629
* 8 97
+ 3612 59
= 3631 3632
spec 74 0 243
spec 73 20 3634
spec 3633 8 3635
subst 3609 3611 77 3630 3636
* 184 0
* 0 184
= 3638 3639
spec 66 21 243
spec 3640 0 3641
subst 3606 3607 77 3637 3642
gen 3643
gen 3644
gen 3645
mp 81 3604 3646
intro 3647
* 20 3100
* 20 147
+ 69 3650
= 3649 3651
imp 72 3652
all 3653
* 8 2
* 8 1
+ 59 3656
= 3655 3657
ind 72
* 20 953
= 3660 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3664 3665
* 20 1
= 0 3667
mul0 8
law 3669
refl 3656
law 3671
subst 3668 3656 1 3670 3672
refl 3663
law 3674
subst 3666 1 3656 3673 3675
= 0 3664
add0 59
law 3678
subst 3677 3663 59 3679 3675
subst 3662 3663 3657 3676 3680
= 3660 70
refl 3655
law 3683
subst 3682 2 0 743 3684
subst 3661 59 3657 3681 3685
mp 3658 3659 3686
* 96 1812
= 3688 0
* 20 12
s 21
* 96 3691
= 3692 0
+ 68 20
* 96 21
+ 3695 96
= 3696 0
+ 71 20
* 96 20
+ 3699 2527
+ 3700 96
= 3701 0
+ 70 20
+ 69 3703
+ 2527 96
+ 3699 3705
+ 3699 0
= 3706 3707
* 96 9
= 0 3709
mulS 20 0
law 3711
refl 3650
law 3713
subst 3710 3650 3703 3712 3714
refl 3704
law 3716
subst 3708 3703 3650 3715 3717
+ 3700 0
+ 3699 2529
= 3719 3720
* 111 96
+ 3722 8
+ 3723 0
+ 3722 11
= 3724 3725
all 3726
spec 26 69 243
spec 3727 70 3728
spec 3721 20 3729
subst 3702 3704 3651 3718 3730
= 3696 2763
refl 3694
law 3733
subst 3732 68 71 243 3734
subst 3697 3698 3651 3731 3735
mulS 20 11
law 3737
subst 3693 3694 3651 3736 3738
* 96 0
= 3688 3740
addS 8 0
law 3742
refl 3649
law 3744
subst 3741 3100 12 3743 3745
subst 3689 3690 3651 3739 3746
intro 3747
gen 3748
mp 3654 3687 3749
gen 3750
gen 3751
mp 75 3648 3752
intro 3753
* 8 147
* 147 8
= 3755 3756
imp 65 3757
all 3758
* 0 1
= 3760 51
ind 65
= 3656 0
= 0 329
refl 51
law 3765
subst 3764 51 1 974 3766
mul0 0
law 3768
subst 3763 1 51 3767 3769
mp 3761 3762 3770
* 20 9
= 3772 0
+ 59 8
+ 69 20
= 3775 0
+ 64 8
* 9 20
= 0 3778
spec 62 0 243
spec 61 8 3780
refl 3756
law 3782
subst 3779 3756 3777 3781 3783
= 3775 45
refl 3774
law 3786
subst 3785 59 64 243 3787
subst 3776 3777 3756 3784 3788
mulS 8 0
law 3790
subst 3773 3774 3756 3789 3791
intro 3792
gen 3793
mp 3759 3771 3794
gen 3795
mp 67 3754 3796
intro 3797
* 9 147
+ 3755 147
= 3799 3800
imp 61 3801
all 3802
* 147 1
+ 3760 1
= 3804 3805
ind 61
* 9 1
= 3808 0
+ 3656 1
= 0 3810
add0 3760
law 3812
refl 3805
law 3814
subst 3811 3805 3760 3813 3815
= 0 3656
refl 3760
law 3818
subst 3817 3760 1 3769 3819
subst 1123 3760 3805 3816 3820
mul0 147
law 3822
subst 3809 1 3805 3821 3823
mp 3806 3807 3824
* 130 9
= 3826 0
+ 58 9
* 130 8
+ 3829 130
= 3830 0
+ 60 9
+ 69 8
+ 3833 130
= 3834 0
+ 60 8
s 3836
+ 3833 20
s 3838
= 3839 0
+ 3774 0
s 3841
+ 3775 8
s 3843
= 3844 0
+ 3774 147
+ 3775 9
= 3847 3102
= 0 3772
refl 3755
law 3850
subst 3849 3755 3774 3791 3851
refl 3846
law 3853
subst 3848 3774 3755 3852 3854
= 0 3847
addS 3774 0
law 3857
subst 3856 3846 3842 3858 3854
subst 3845 3846 3800 3855 3859
= 3839 147
+ 3833 0
+ 3665 8
= 3862 3863
+ 3699 8
+ 3865 0
+ 3707 8
= 3866 3867
all 3868
spec 32 59 243
spec 3869 0 3870
spec 3864 8 3871
refl 3837
law 3873
subst 3861 3836 3841 3872 3874
subst 3840 3842 3800 3860 3875
addS 60 8
law 3877
subst 3835 3837 3800 3876 3878
= 3830 3106
refl 3828
law 3881
subst 3880 58 60 243 3882
subst 3831 3832 3800 3879 3883
mulS 9 0
law 3885
subst 3827 3828 3800 3884 3886
intro 3887
gen 3888
mp 3803 3825 3889
gen 3890
mp 63 3798 3891
intro 3892
* 54 147
= 3894 147
imp 56 3895
all 3896
* 54 1
= 3898 1
ind 56
mul0 54
law 3901
mp 3899 3900 3902
* 54 9
= 3904 0
+ 322 54
= 3906 0
s 1928
+ 322 1
s 3909
= 3910 0
s 55
s 322
= 3913 147
refl 3912
law 3915
subst 3914 55 0 243 3916
= 3910 147
add0 55
law 3919
refl 3908
law 3921
subst 3918 1928 55 3920 3922
subst 3911 3912 147 3917 3923
addS 55 1
law 3925
subst 3907 3908 147 3924 3926
mulS 54 0
law 3928
subst 3905 1930 147 3927 3929
intro 3930
gen 3931
mp 3897 3903 3932
mp 57 3893 3933
intro 3934
* 1 147
= 3936 1
imp 52 3937
all 3938
* 1 1
= 3940 1
ind 52
mul0 1
law 3943
mp 3941 3942 3944
* 1 9
= 3946 0
+ 329 1
= 3948 0
add0 51
law 3950
subst 3949 51 1 243 3951
mulS 1 0
law 3953
subst 3947 690 1 3952 3954
intro 3955
gen 3956
mp 3939 3945 3957
mp 53 3935 3958
intro 3959
= 97 28
= 96 20
imp 3961 3962
= 112 11
imp 3964 1966
all 3965
spec 43 20 243
spec 3966 8 3967
spec 3963 0 3968
= 119 0
= 3205 0
spec 17 8 2742
subst 3971 16 11 3972 243
subst 3970 45 11 3973 3248
mp 39 3969 3974
intro 3975
gen 3976
gen 3977
gen 3978
mp 50 3960 3979
intro 3980
+ 20 147
= 3982 3100
imp 3983 40
imp 41 3984
all 3985
= 953 2
imp 3987 88
ind 41
subst 3590 2 0 743 243
subst 183 953 0 3990 3118
intro 3991
mp 3988 3989 3992
= 3200 12
inj 28 11
law 3995
+ 96 9
= 3997 0
subst 3998 3100 12 3743 243
= 0 3997
addS 20 0
law 4001
refl 3982
law 4003
subst 4000 3982 3200 4002 4004
subst 3203 3982 12 3999 4005
mp 3994 3996 4006
mp 39 243 4007
intro 4008
intro 4009
gen 4010
mp 3986 3993 4011
gen 4012
gen 4013
mp 44 3981 4014
intro 4015
+ 96 21
= 4017 0
+ 184 8
= 4019 0
+ 1767 0
+ 1760 0
+ 20 97
= 4022 4023
spec 3381 20 3382
spec 4024 0 4025
= 4019 16
spec 3216 8 3217
refl 22
law 4029
subst 4027 21 1767 4028 4030
subst 4020 4021 34 4026 4031
= 0 4019
+ 184 0
+ 96 28
= 4034 4035
= 3518 3424
all 4037
spec 26 20 243
spec 4038 8 4039
spec 4036 0 4040
subst 4033 22 23 4041 4030
subst 4018 22 34 4032 4042
gen 4043
gen 4044
gen 4045
mp 38 4016 4046
intro 4047
+ 20 16
+ 119 20
= 0 4050
spec 4038 0 4039
spec 3380 8 4052
refl 29
law 4054
subst 4051 29 4049 4053 4055
= 4017 97
refl 23
law 4058
subst 4057 11 16 3128 4059
subst 4018 4049 29 4056 4060
subst 4020 23 29 4061 4041
gen 4062
gen 4063
gen 4064
mp 33 4048 4065
intro 4066
+ 21 147
+ 20 3100
= 4068 4069
imp 24 4070
all 4071
+ 11 1
+ 8 2
= 4073 4074
ind 24
+ 21 1
= 4077 0
= 21 28
= 0 953
refl 2
law 4081
subst 4080 2 0 743 4082
refl 11
law 4084
subst 4079 0 2 4083 4085
add0 11
law 4087
subst 4078 11 4074 4086 4088
mp 4075 4076 4089
+ 184 9
= 4091 0
s 22
s 4019
= 4094 0
s 23
s 4017
= 4097 0
+ 20 12
+ 96 3691
= 4100 97
= 0 1812
subst 4102 3100 12 3743 3174
refl 4099
law 4104
subst 4101 12 3100 4103 4105
= 0 4100
addS 20 11
law 4108
subst 4107 4099 4096 4109 4105
subst 4098 4099 4069 4106 4110
= 4094 147
refl 4093
law 4113
subst 4112 22 23 243 4114
subst 4095 4096 4069 4111 4115
addS 21 0
law 4117
subst 4092 4093 4069 4116 4118
intro 4119
gen 4120
mp 4072 4090 4121
gen 4122
gen 4123
mp 27 4067 4124
intro 4125
+ 147 8
= 3100 4127
imp 17 4128
all 4129
= 2 5
ind 17
= 0 947
refl 5
law 4134
subst 4133 5 0 2728 4135
subst 3588 0 5 4136 743
mp 4131 4132 4137
= 3691 0
s 16
+ 9 20
= 0 4141
spec 14 0 243
spec 13 8 4143
refl 4127
law 4145
subst 4142 4127 4140 4144 4146
= 3691 147
refl 12
law 4149
subst 4148 11 16 243 4150
subst 4139 4140 4127 4147 4151
subst 3114 12 4127 4152 3743
intro 4153
gen 4154
mp 4130 4138 4155
gen 4156
mp 19 4126 4157
intro 4158
s 3100
= 1447 4160
imp 13 4161
all 4162
+ 147 1
= 4164 2744
ind 13
+ 9 1
= 4167 0
subst 3067 0 2 4083 3089
add0 147
law 4170
subst 4168 147 2744 4169 4171
mp 4165 4166 4172
s 12
s 3691
= 4175 147
refl 4174
law 4177
subst 4176 12 3100 4103 4178
= 259 147
refl 313
law 4181
subst 4180 10 12 243 4182
subst 1145 4174 4160 4179 4183
addS 9 0
law 4185
subst 1458 313 4160 4184 4186
intro 4187
gen 4188
mp 4163 4173 4189
gen 4190
mp 15 4159 4191
intro 4192
+ 1 147
= 4194 147
imp 6 4195
all 4196
ind 6
mp 506 4198 749
+ 1 9
= 4200 0
s 5
s 947
= 4203 147
refl 4202
law 4205
subst 4204 5 0 243 4206
addS 1 0
law 4208
subst 4201 4202 147 4207 4209
intro 4210
gen 4211
mp 4197 4199 4212
mp 7 4193 4213
intro 4214
gen 743
mp 4 4215 4216"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ n1)) → False)) → False) → ((n2 + (Nat.succ 0)) = (Nat.succ n1))) → ((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = n1)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ n1))) → ((n2 + (Nat.succ 0)) = (Nat.succ n1))) ∧ ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = (Nat.succ n1)))) → ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = n1)))))) :=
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
