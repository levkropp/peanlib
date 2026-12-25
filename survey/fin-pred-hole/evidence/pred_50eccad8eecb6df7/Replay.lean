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
v n2
= 3 4
s 4
v n0
+ 6 7
v n3
= 8 9
bot
imp 10 11
all 12
imp 13 11
+ 7 2
= 15 4
imp 14 16
+ 9 7
= 18 4
imp 19 11
all 20
imp 21 11
= 7 4
imp 22 23
imp 24 11
imp 17 25
imp 26 11
= 7 0
imp 27 28
imp 5 29
all 30
all 31
all 32"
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
= 131 96
imp 228 83
all 229
imp 230 83
+ 0 54
= 232 20
imp 231 233
= 0 20
imp 101 235
hyp
spec 173 0 237
spec 172 8 238
s 96
+ 240 0
= 241 8
imp 242 83
all 243
imp 244 83
imp 245 83
= 11 96
imp 247 83
all 248
imp 249 83
imp 246 250
spec 226 8 237
spec 251 0 252
+ 20 54
+ 254 96
+ 255 8
s 256
+ 257 0
= 258 256
imp 259 83
all 260
imp 261 83
+ 8 54
+ 263 20
+ 264 0
spec 143 265 237
+ 96 263
+ 267 130
+ 268 0
= 269 256
imp 270 83
all 271
imp 272 83
= 258 268
imp 274 83
all 275
imp 276 83
+ 96 54
+ 278 111
+ 279 20
s 280
+ 281 0
+ 111 254
+ 283 240
= 282 284
imp 285 83
all 286
imp 287 83
+ 284 0
= 289 8
imp 290 83
all 291
imp 292 83
= 282 8
imp 294 83
all 295
imp 296 83
imp 293 297
imp 288 298
+ 111 54
+ 300 203
+ 301 96
s 302
+ 303 0
= 304 20
imp 305 83
all 306
imp 307 83
= 304 8
imp 309 83
all 310
imp 311 83
imp 92 312
imp 308 313
all 314
+ 20 232
+ 316 9
s 265
spec 109 318 237
spec 315 317 319
spec 299 265 320
+ 318 1
= 322 317
spec 275 1 237
+ 257 1
= 325 0
* 54 8
* 54 20
s 54
+ 328 329
+ 327 330
+ 55 331
= 0 268
= 268 0
* 1 8
+ 328 54
+ 335 336
+ 55 337
+ 195 54
+ 327 339
+ 51 340
+ 338 341
+ 337 340
= 343 331
+ 54 1
= 345 54
* 54 96
+ 347 54
+ 195 348
* 1 96
+ 350 54
+ 328 351
+ 349 352
+ 347 329
+ 328 354
= 353 355
+ 55 349
+ 51 352
+ 357 358
+ 55 355
= 359 360
imp 356 361
imp 346 362
* 54 111
+ 364 54
+ 350 365
* 1 111
+ 367 54
+ 347 368
+ 366 369
= 370 8
+ 55 366
+ 51 369
+ 372 373
+ 55 8
= 374 375
imp 371 376
imp 346 377
all 378
= 345 20
* 54 203
+ 381 54
+ 367 382
* 1 203
+ 384 54
+ 364 385
+ 383 386
= 387 8
+ 55 383
+ 51 386
+ 389 390
= 391 213
imp 388 392
imp 380 393
all 394
all 395
* 54 202
+ 397 54
+ 384 398
+ 399 96
= 400 8
+ 55 399
+ 51 96
+ 402 403
= 404 213
imp 401 405
imp 380 406
all 407
all 408
all 409
+ 55 111
+ 411 403
= 412 213
imp 207 413
imp 380 414
all 415
all 416
all 417
all 418
+ 54 203
= 420 20
+ 411 211
= 422 213
imp 207 423
imp 421 424
all 425
all 426
all 427
all 428
all 429
spec 222 54 237
spec 430 1 431
spec 419 337 432
spec 410 340 433
spec 396 54 434
spec 379 331 435
spec 363 0 436
spec 3 54 237
mp 346 437 438
+ 336 339
= 440 330
+ 1 54
= 442 54
+ 348 351
= 444 354
+ 51 348
+ 55 351
+ 446 447
+ 55 354
= 448 449
imp 445 450
imp 443 451
+ 365 368
= 453 8
+ 51 365
+ 55 368
+ 455 456
= 457 375
imp 454 458
imp 443 459
all 460
= 442 20
+ 382 385
= 463 8
+ 51 382
+ 55 385
+ 465 466
= 467 213
imp 464 468
imp 462 469
all 470
all 471
+ 398 96
= 473 8
+ 51 398
+ 55 96
+ 475 476
= 477 213
imp 474 478
imp 462 479
all 480
all 481
all 482
+ 51 111
+ 484 476
= 485 213
imp 207 486
imp 462 487
all 488
all 489
all 490
all 491
+ 1 203
= 493 20
+ 484 211
= 495 213
imp 207 496
imp 494 497
all 498
all 499
all 500
all 501
all 502
spec 222 1 237
spec 503 54 504
spec 492 336 505
spec 483 339 506
spec 472 54 507
spec 461 330 508
spec 452 8 509
spec 6 54 237
mp 443 510 511
+ 54 54
= 513 329
+ 55 54
+ 51 54
+ 515 516
+ 55 329
= 517 518
imp 514 519
imp 346 520
= 513 8
= 517 375
imp 522 523
imp 346 524
all 525
= 517 213
imp 522 527
imp 380 528
all 529
all 530
+ 54 96
= 532 8
+ 515 403
= 534 213
imp 533 535
imp 380 536
all 537
all 538
all 539
spec 419 54 432
spec 540 54 541
spec 531 54 542
spec 526 329 543
spec 521 20 544
mp 346 545 438
= 513 0
s 345
= 548 147
refl 548
law 550
subst 549 345 54 438 551
addS 54 1
law 553
subst 547 548 329 552 554
mp 514 546 555
mp 441 512 556
mp 344 439 557
= 9 341
= 316 338
+ 327 349
= 267 561
= 130 0
+ 561 0
= 268 564
imp 563 565
imp 562 566
= 283 8
= 240 0
= 284 11
imp 569 570
imp 568 571
all 572
+ 203 278
= 574 8
+ 574 20
= 576 11
imp 183 577
imp 575 578
all 579
all 580
spec 190 316 237
spec 581 9 582
spec 573 338 583
spec 567 341 584
= 267 0
+ 328 1
+ 335 587
+ 51 588
+ 335 339
+ 55 590
+ 589 591
+ 588 590
= 593 337
+ 347 1
+ 195 595
+ 195 351
+ 596 597
= 598 349
+ 51 596
+ 55 597
+ 600 601
= 602 357
imp 599 603
imp 443 604
+ 364 1
+ 350 606
+ 350 368
+ 607 608
= 609 8
+ 51 607
+ 55 608
+ 611 612
= 613 375
imp 610 614
imp 443 615
all 616
+ 381 1
+ 367 618
+ 367 385
+ 619 620
= 621 8
+ 51 619
+ 55 620
+ 623 624
= 625 213
imp 622 626
imp 462 627
all 628
all 629
+ 397 1
+ 384 631
+ 632 96
= 633 8
+ 51 632
+ 635 476
= 636 213
imp 634 637
imp 462 638
all 639
all 640
all 641
spec 492 588 505
spec 642 590 643
spec 630 54 644
spec 617 337 645
spec 605 0 646
mp 443 647 511
+ 587 339
= 649 336
+ 1 1
= 651 1
+ 595 351
= 653 348
+ 51 595
+ 51 351
+ 655 656
= 657 446
imp 654 658
imp 652 659
+ 606 368
= 661 8
+ 51 606
+ 51 368
+ 663 664
+ 51 8
= 665 666
imp 662 667
imp 652 668
all 669
= 651 20
+ 618 385
= 672 8
+ 51 618
+ 51 385
+ 674 675
= 676 213
imp 673 677
imp 671 678
all 679
all 680
+ 631 96
= 682 8
+ 51 631
+ 684 403
= 685 213
imp 683 686
imp 671 687
all 688
all 689
all 690
+ 484 403
= 692 213
imp 207 693
imp 671 694
all 695
all 696
all 697
all 698
spec 503 1 504
spec 699 587 700
spec 691 339 701
spec 681 1 702
spec 670 336 703
spec 660 8 704
spec 3 1 237
mp 652 705 706
+ 55 1
+ 708 516
= 709 515
imp 443 710
imp 346 711
= 442 8
= 709 375
imp 713 714
imp 346 715
all 716
= 709 213
imp 713 718
imp 380 719
all 720
all 721
+ 1 96
= 723 8
+ 708 403
= 725 213
imp 724 726
imp 380 727
all 728
all 729
all 730
spec 419 1 432
spec 731 54 732
spec 722 54 733
spec 717 54 734
spec 712 20 735
mp 346 736 438
mp 443 737 511
mp 650 707 738
mp 594 648 739
= 232 591
= 20 589
+ 335 596
= 96 743
= 263 0
+ 743 0
= 267 746
imp 745 747
imp 744 748
= 111 8
= 254 0
= 283 11
imp 751 752
imp 750 753
all 754
= 203 8
+ 203 20
= 757 11
imp 183 758
imp 756 759
all 760
all 761
spec 190 20 237
spec 762 232 763
spec 755 589 764
spec 749 591 765
= 0 743
= 743 0
+ 1 20
spec 6 20 237
+ 1 588
+ 1 596
= 772 5
= 596 0
+ 1 587
+ 1 595
= 776 5
= 595 0
+ 20 1
add0 20
law 780
= 595 2
spec 56 20 237
refl 587
law 784
subst 782 328 20 783 785
subst 778 779 20 781 786
refl 775
law 788
subst 777 587 20 787 789
+ 0 595
= 596 791
spec 52 8 237
refl 588
law 794
subst 792 335 1 793 795
subst 774 775 769 790 796
subst 774 769 20 770 797
refl 771
law 799
subst 773 588 20 798 800
+ 0 596
= 743 802
spec 52 0 237
refl 589
law 805
subst 803 51 1 804 806
subst 768 771 769 801 807
subst 768 769 20 770 808
subst 767 589 20 809 806
mp 742 766 810
+ 195 1
+ 335 812
+ 55 813
+ 51 590
+ 814 815
+ 813 590
= 817 590
+ 350 1
+ 195 819
+ 820 597
= 821 597
+ 55 820
+ 51 597
+ 823 824
= 825 601
imp 822 826
imp 346 827
+ 367 1
+ 350 829
+ 830 608
= 831 8
+ 55 830
+ 51 608
+ 833 834
= 835 375
imp 832 836
imp 346 837
all 838
+ 384 1
+ 367 840
+ 841 620
= 842 8
+ 55 841
+ 51 620
+ 844 845
= 846 213
imp 843 847
imp 380 848
all 849
all 850
* 1 202
+ 852 1
+ 384 853
+ 854 96
= 855 8
+ 55 854
+ 857 403
= 858 213
imp 856 859
imp 380 860
all 861
all 862
all 863
spec 419 813 432
spec 864 590 865
spec 851 54 866
spec 839 590 867
spec 828 0 868
mp 346 869 438
+ 812 339
= 871 339
+ 819 351
= 873 351
+ 51 819
+ 875 656
= 876 656
imp 874 877
imp 652 878
+ 829 368
= 880 8
+ 51 829
+ 882 664
= 883 666
imp 881 884
imp 652 885
all 886
+ 840 385
= 888 8
+ 51 840
+ 890 675
= 891 213
imp 889 892
imp 671 893
all 894
all 895
+ 853 96
= 897 8
+ 51 853
+ 899 403
= 900 213
imp 898 901
imp 671 902
all 903
all 904
all 905
spec 699 812 700
spec 906 339 907
spec 896 1 908
spec 887 339 909
spec 879 8 910
mp 652 911 706
+ 51 1
+ 913 516
= 914 516
imp 443 915
imp 652 916
= 914 666
imp 713 918
imp 652 919
all 920
= 914 213
imp 713 922
imp 671 923
all 924
all 925
+ 913 403
= 927 213
imp 724 928
imp 671 929
all 930
all 931
all 932
spec 699 1 700
spec 933 54 934
spec 926 1 935
spec 921 54 936
spec 917 20 937
mp 652 938 706
mp 443 939 511
mp 872 912 940
mp 818 870 941
= 54 815
= 0 814
+ 327 820
= 8 945
= 54 0
+ 945 0
= 263 948
imp 947 949
imp 946 950
= 254 11
imp 947 952
imp 40 953
all 954
spec 190 0 237
spec 189 54 956
spec 955 814 957
spec 951 815 958
= 0 945
= 945 0
add0 0
law 962
+ 0 813
+ 8 820
= 965 11
= 820 0
add0 1
law 968
+ 1 812
+ 1 819
= 971 5
= 819 0
= 819 2
spec 52 20 237
refl 812
law 976
subst 974 195 1 975 977
subst 973 651 1 969 978
refl 970
law 980
subst 972 812 1 979 981
+ 0 819
= 820 983
refl 813
law 985
subst 984 335 1 793 986
subst 967 970 651 982 987
subst 967 651 1 969 988
refl 964
law 990
subst 966 813 1 989 991
+ 0 820
= 945 993
spec 56 0 237
refl 814
law 996
subst 994 55 0 995 997
subst 961 964 2 992 998
subst 961 2 0 963 999
subst 960 814 0 1000 997
mp 944 959 1001
= 54 590
+ 335 0
= 54 1004
imp 947 1005
spec 200 0 237
spec 199 54 1007
spec 1006 590 1008
= 54 339
= 54 196
imp 947 1011
+ 350 0
= 8 1013
imp 88 1014
all 1015
spec 200 8 237
spec 1016 54 1017
spec 1012 339 1018
= 54 54
= 54 1013
imp 947 1021
+ 367 0
= 8 1023
imp 88 1024
all 1025
spec 200 20 237
spec 1026 54 1027
spec 1022 54 1028
refl 54
law 1030
mp 1020 1029 1031
mp 1010 1019 1032
mp 1003 1009 1033
mp 943 1002 1034
subst 745 816 591 942 1035
mp 741 811 1036
subst 586 592 338 740 1037
mp 560 585 1038
+ 54 8
+ 54 20
= 1041 0
+ 327 812
+ 51 1043
+ 815 1044
+ 590 1043
= 1046 340
+ 328 819
+ 597 1048
= 1049 352
+ 51 1048
+ 824 1051
= 1052 358
imp 1050 1053
imp 652 1054
+ 347 829
+ 608 1056
= 1057 8
+ 51 1056
+ 834 1059
= 1060 666
imp 1058 1061
imp 652 1062
all 1063
+ 364 840
+ 620 1065
= 1066 8
+ 51 1065
+ 845 1068
= 1069 213
imp 1067 1070
imp 671 1071
all 1072
all 1073
+ 852 54
+ 384 1075
+ 1076 96
= 1077 8
+ 51 1076
+ 1079 403
= 1080 213
imp 1078 1081
imp 671 1082
all 1083
all 1084
all 1085
spec 699 590 700
spec 1086 1043 1087
spec 1074 1 1088
spec 1064 340 1089
spec 1055 0 1090
mp 652 1091 706
+ 339 812
= 1093 339
+ 351 819
= 1095 351
+ 55 819
+ 656 1097
= 1098 447
imp 1096 1099
imp 443 1100
+ 368 829
= 1102 8
+ 55 829
+ 664 1104
= 1105 375
imp 1103 1106
imp 443 1107
all 1108
+ 385 840
= 1110 8
+ 55 840
+ 675 1112
= 1113 213
imp 1111 1114
imp 462 1115
all 1116
all 1117
+ 1075 96
= 1119 8
+ 51 1075
+ 1121 476
= 1122 213
imp 1120 1123
imp 462 1124
all 1125
all 1126
all 1127
spec 492 339 505
spec 1128 812 1129
spec 1118 54 1130
spec 1109 339 1131
spec 1101 8 1132
mp 443 1133 511
+ 516 913
= 1135 516
imp 346 1136
imp 652 1137
= 345 8
= 1135 666
imp 1139 1140
imp 652 1141
all 1142
= 1135 213
imp 1139 1144
imp 671 1145
all 1146
all 1147
+ 516 403
= 1149 213
imp 533 1150
imp 671 1151
all 1152
all 1153
all 1154
spec 699 54 700
spec 1155 1 1156
spec 1148 1 1157
spec 1143 54 1158
spec 1138 20 1159
mp 652 1160 706
mp 346 1161 438
mp 1094 1134 1162
mp 1047 1092 1163
= 8 1044
+ 335 597
= 54 1166
+ 1166 0
= 1041 1168
imp 183 1169
imp 1167 1170
= 54 8
= 96 0
= 532 11
imp 1173 1174
imp 1172 1175
all 1176
= 1041 11
imp 183 1178
imp 1172 1179
all 1180
all 1181
spec 190 54 237
spec 1182 8 1183
spec 1177 815 1184
spec 1171 1044 1185
mp 943 1186 1034
+ 335 1048
= 0 1188
= 1188 0
+ 1 8
spec 6 8 237
+ 1 1043
+ 1 1048
= 1194 5
= 1048 0
+ 8 1
add0 8
law 1198
+ 8 812
+ 20 819
= 1201 28
refl 1200
law 1203
subst 1202 812 1 979 1204
= 1048 983
spec 56 8 237
refl 1043
law 1208
subst 1206 327 8 1207 1209
subst 1196 1200 1197 1205 1210
subst 1196 1197 8 1199 1211
refl 1193
law 1213
subst 1195 1043 8 1212 1214
+ 0 1048
= 1188 1216
refl 1044
law 1218
subst 1217 51 1 804 1219
subst 1190 1193 1191 1215 1220
subst 1190 1191 8 1192 1221
subst 1189 1044 8 1222 1219
mp 1165 1187 1223
subst 1042 1045 341 1164 1224
spec 193 8 237
subst 563 1040 341 1225 1226
mp 559 1039 1227
subst 334 342 332 558 1228
refl 317
law 1230
subst 333 317 332 1229 1231
+ 51 813
+ 332 1233
+ 331 813
= 1235 331
+ 355 820
= 1237 355
+ 51 820
+ 360 1239
= 1240 360
imp 1238 1241
imp 346 1242
+ 364 329
+ 347 1244
+ 1245 830
= 1246 8
+ 55 1245
+ 51 830
+ 1248 1249
= 1250 375
imp 1247 1251
imp 346 1252
all 1253
+ 381 329
+ 364 1255
+ 1256 841
= 1257 8
+ 55 1256
+ 51 841
+ 1259 1260
= 1261 213
imp 1258 1262
imp 380 1263
all 1264
all 1265
+ 397 329
+ 381 1267
+ 1268 96
= 1269 8
+ 55 1268
+ 1271 403
= 1272 213
imp 1270 1273
imp 380 1274
all 1275
all 1276
all 1277
spec 419 331 432
spec 1278 813 1279
spec 1266 54 1280
spec 1254 331 1281
spec 1243 0 1282
mp 346 1283 438
+ 330 812
= 1285 330
+ 354 819
= 1287 354
+ 449 875
= 1289 449
imp 1288 1290
imp 346 1291
+ 1244 829
= 1293 8
+ 55 1244
+ 1295 882
= 1296 375
imp 1294 1297
imp 346 1298
all 1299
+ 1255 840
= 1301 8
+ 55 1255
+ 1303 890
= 1304 213
imp 1302 1305
imp 380 1306
all 1307
all 1308
+ 1267 96
= 1310 8
+ 55 1267
+ 1312 403
= 1313 213
imp 1311 1314
imp 380 1315
all 1316
all 1317
all 1318
spec 419 330 432
spec 1319 812 1320
spec 1309 54 1321
spec 1300 330 1322
spec 1292 8 1323
mp 346 1324 438
+ 329 1
= 1326 329
+ 518 913
= 1328 518
imp 1327 1329
imp 346 1330
= 1326 8
= 1328 375
imp 1332 1333
imp 346 1334
all 1335
= 1328 213
imp 1332 1337
imp 380 1338
all 1339
all 1340
+ 329 96
= 1342 8
+ 518 403
= 1344 213
imp 1343 1345
imp 380 1346
all 1347
all 1348
all 1349
spec 419 329 432
spec 1350 1 1351
spec 1341 54 1352
spec 1336 329 1353
spec 1331 20 1354
mp 346 1355 438
spec 3 329 237
mp 1327 1356 1357
mp 1286 1325 1358
mp 1236 1284 1359
= 1 1233
= 318 332
+ 327 355
= 257 1363
= 1 0
+ 1363 0
= 325 1366
imp 1365 1367
imp 1364 1368
= 281 8
+ 281 1
= 1371 11
imp 1365 1372
imp 1370 1373
all 1374
= 303 8
+ 303 20
= 1377 11
imp 183 1378
imp 1376 1379
all 1380
all 1381
spec 190 318 237
spec 1382 1 1383
spec 1375 332 1384
spec 1369 1233 1385
= 257 0
+ 54 265
+ 54 256
= 1389 0
+ 327 336
+ 55 1391
+ 815 1392
+ 590 1391
= 1394 331
+ 328 348
+ 597 1396
= 1397 355
+ 55 1396
+ 824 1399
= 1400 360
imp 1398 1401
imp 443 1402
+ 347 365
+ 608 1404
= 1405 8
+ 55 1404
+ 834 1407
= 1408 375
imp 1406 1409
imp 443 1410
all 1411
+ 364 382
+ 620 1413
= 1414 8
+ 55 1413
+ 845 1416
= 1417 213
imp 1415 1418
imp 462 1419
all 1420
all 1421
+ 1079 476
= 1423 213
imp 1078 1424
imp 462 1425
all 1426
all 1427
all 1428
spec 492 590 505
spec 1429 1391 1430
spec 1422 54 1431
spec 1412 331 1432
spec 1403 0 1433
mp 443 1434 511
+ 339 336
= 1436 330
+ 351 348
= 1438 354
+ 55 348
+ 656 1440
= 1441 449
imp 1439 1442
imp 443 1443
+ 368 365
= 1445 8
+ 55 365
+ 664 1447
= 1448 375
imp 1446 1449
imp 443 1450
all 1451
+ 385 382
= 1453 8
+ 55 382
+ 675 1455
= 1456 213
imp 1454 1457
imp 462 1458
all 1459
all 1460
spec 1128 336 1129
spec 1461 54 1462
spec 1452 330 1463
spec 1444 8 1464
mp 443 1465 511
+ 516 515
= 1467 518
imp 514 1468
imp 443 1469
= 1467 375
imp 522 1471
imp 443 1472
all 1473
= 1467 213
imp 522 1475
imp 462 1476
all 1477
all 1478
+ 516 476
= 1480 213
imp 533 1481
imp 462 1482
all 1483
all 1484
all 1485
spec 492 54 505
spec 1486 54 1487
spec 1479 54 1488
spec 1474 329 1489
spec 1470 20 1490
mp 443 1491 511
mp 514 1492 555
mp 1437 1466 1493
mp 1395 1435 1494
= 265 1392
= 256 0
= 1389 1168
imp 1497 1498
imp 1167 1499
= 280 0
+ 54 280
= 1502 11
imp 1501 1503
imp 1172 1504
all 1505
spec 1182 265 1183
spec 1506 815 1507
spec 1500 1392 1508
mp 943 1509 1034
+ 51 1391
+ 1511 814
+ 1391 813
= 1513 1391
+ 1396 820
= 1515 1396
+ 51 1396
+ 1517 823
= 1518 1399
imp 1516 1519
imp 443 1520
+ 1404 830
= 1522 8
+ 51 1404
+ 1524 833
= 1525 375
imp 1523 1526
imp 443 1527
all 1528
+ 1413 841
= 1530 8
+ 51 1413
+ 1532 844
= 1533 213
imp 1531 1534
imp 462 1535
all 1536
all 1537
+ 381 398
+ 1539 96
= 1540 8
+ 51 1539
+ 1542 476
= 1543 213
imp 1541 1544
imp 462 1545
all 1546
all 1547
all 1548
spec 492 1391 505
spec 1549 813 1550
spec 1538 54 1551
spec 1529 1391 1552
spec 1521 0 1553
mp 443 1554 511
+ 336 812
= 1556 336
+ 348 819
= 1558 348
+ 1440 875
= 1560 1440
imp 1559 1561
imp 346 1562
+ 365 829
= 1564 8
+ 1447 882
= 1566 375
imp 1565 1567
imp 346 1568
all 1569
+ 382 840
= 1571 8
+ 1455 890
= 1573 213
imp 1572 1574
imp 380 1575
all 1576
all 1577
+ 55 398
+ 1579 403
= 1580 213
imp 474 1581
imp 380 1582
all 1583
all 1584
all 1585
spec 419 336 432
spec 1586 812 1587
spec 1578 54 1588
spec 1570 336 1589
spec 1563 8 1590
mp 346 1591 438
+ 515 913
= 1593 515
imp 346 1594
imp 346 1595
= 1593 375
imp 1139 1597
imp 346 1598
all 1599
= 1593 213
imp 1139 1601
imp 380 1602
all 1603
all 1604
spec 540 1 541
spec 1605 54 1606
spec 1600 54 1607
spec 1596 20 1608
mp 346 1609 438
mp 346 1610 438
mp 1557 1592 1611
mp 1514 1555 1612
= 264 1511
+ 335 1396
= 255 1615
+ 1615 0
= 256 1617
imp 88 1618
imp 1616 1619
= 279 8
= 280 11
imp 183 1622
imp 1621 1623
all 1624
= 301 8
+ 301 20
= 1627 11
imp 183 1628
imp 1626 1629
all 1630
all 1631
spec 190 264 237
spec 1632 0 1633
spec 1625 1511 1634
spec 1620 814 1635
= 255 0
+ 341 589
+ 340 588
= 1639 1391
+ 352 596
= 1641 1396
+ 358 600
= 1643 1517
imp 1642 1644
imp 652 1645
+ 369 607
= 1647 8
+ 373 611
= 1649 666
imp 1648 1650
imp 652 1651
all 1652
+ 386 619
= 1654 8
+ 390 623
= 1656 213
imp 1655 1657
imp 671 1658
all 1659
all 1660
+ 381 1075
+ 1662 96
= 1663 8
+ 51 1662
+ 1665 403
= 1666 213
imp 1664 1667
imp 671 1668
all 1669
all 1670
all 1671
spec 699 340 700
spec 1672 588 1673
spec 1661 1 1674
spec 1653 1391 1675
spec 1646 0 1676
mp 652 1677 706
+ 339 587
= 1679 336
+ 351 595
= 1681 348
+ 447 655
= 1683 1440
imp 1682 1684
imp 346 1685
+ 368 606
= 1687 8
+ 456 663
= 1689 375
imp 1688 1690
imp 346 1691
all 1692
+ 385 618
= 1694 8
+ 466 674
= 1696 213
imp 1695 1697
imp 380 1698
all 1699
all 1700
+ 55 1075
+ 1702 403
= 1703 213
imp 1120 1704
imp 380 1705
all 1706
all 1707
all 1708
spec 419 339 432
spec 1709 587 1710
spec 1701 54 1711
spec 1693 336 1712
spec 1686 8 1713
mp 346 1714 438
+ 516 708
= 1716 515
imp 346 1717
imp 443 1718
= 1716 375
imp 1139 1720
imp 443 1721
all 1722
= 1716 213
imp 1139 1724
imp 462 1725
all 1726
all 1727
spec 1486 1 1487
spec 1728 54 1729
spec 1723 54 1730
spec 1719 20 1731
mp 443 1732 511
mp 346 1733 438
mp 1680 1715 1734
mp 1640 1678 1735
= 263 341
+ 335 352
= 254 1738
+ 1738 0
= 255 1740
imp 1173 1741
imp 1739 1742
= 278 8
= 111 0
= 279 11
imp 1745 1746
imp 1744 1747
all 1748
= 300 8
+ 300 20
= 1751 11
imp 183 1752
imp 1750 1753
all 1754
all 1755
spec 190 263 237
spec 1756 20 1757
spec 1749 341 1758
spec 1743 589 1759
+ 1044 815
+ 1043 590
= 1762 340
+ 1048 597
= 1764 352
+ 1051 824
= 1766 358
imp 1765 1767
imp 652 1768
+ 1056 608
= 1770 8
+ 1059 834
= 1772 666
imp 1771 1773
imp 652 1774
all 1775
+ 1065 620
= 1777 8
+ 1068 845
= 1779 213
imp 1778 1780
imp 671 1781
all 1782
all 1783
+ 381 853
+ 1785 96
= 1786 8
+ 51 1785
+ 1788 403
= 1789 213
imp 1787 1790
imp 671 1791
all 1792
all 1793
all 1794
spec 699 1043 700
spec 1795 590 1796
spec 1784 1 1797
spec 1776 340 1798
spec 1769 0 1799
mp 652 1800 706
+ 1097 656
= 1802 447
imp 874 1803
imp 346 1804
+ 1104 664
= 1806 375
imp 881 1807
imp 346 1808
all 1809
+ 1112 675
= 1811 213
imp 889 1812
imp 380 1813
all 1814
all 1815
+ 55 853
+ 1817 403
= 1818 213
imp 898 1819
imp 380 1820
all 1821
all 1822
all 1823
spec 419 812 432
spec 1824 339 1825
spec 1816 54 1826
spec 1810 339 1827
spec 1805 8 1828
mp 346 1829 438
mp 872 1830 940
mp 1763 1801 1831
= 20 1188
+ 1188 0
= 254 1834
imp 947 1835
imp 1833 1836
= 278 11
imp 947 1838
imp 182 1839
all 1840
= 117 11
imp 183 1842
imp 750 1843
all 1844
all 1845
spec 190 8 237
spec 1846 54 1847
spec 1841 1044 1848
spec 1837 815 1849
mp 1165 1850 1223
mp 943 1851 1034
subst 751 1761 341 1832 1852
mp 1737 1760 1853
mp 742 1854 810
subst 1637 1638 1511 1736 1855
mp 1614 1636 1856
mp 944 1857 1001
subst 1497 1512 1392 1613 1858
mp 1496 1510 1859
subst 1390 1393 332 1495 1860
spec 193 265 237
subst 1387 1388 332 1861 1862
mp 1362 1386 1863
= 1 813
= 1 1004
imp 1365 1866
spec 199 1 1007
spec 1867 813 1868
= 1 812
= 1 196
imp 1365 1871
spec 1016 1 1017
spec 1872 812 1873
= 1 1
= 1 1013
imp 1365 1876
spec 1026 1 1027
spec 1877 1 1878
refl 1
law 1880
mp 1875 1879 1881
mp 1870 1874 1882
mp 1865 1869 1883
mp 1361 1864 1884
subst 326 1234 332 1360 1885
subst 326 332 317 1232 1886
mp 323 324 1887
intro 1888
mp 277 321 1889
+ 267 0
= 1891 255
imp 1892 83
all 1893
imp 1894 83
+ 283 0
= 1896 279
imp 1897 83
all 1898
imp 1899 83
+ 279 8
= 289 1901
imp 1902 83
all 1903
imp 1904 83
imp 245 1905
imp 1900 1906
+ 574 0
= 1908 301
imp 1909 83
all 1910
imp 1911 83
+ 576 0
+ 301 8
= 1913 1914
imp 1915 83
all 1916
imp 1917 83
imp 92 1918
imp 1912 1919
all 1920
+ 202 300
+ 1922 0
= 1923 96
imp 1924 83
all 1925
imp 1926 83
+ 1922 20
+ 1928 0
= 1929 119
imp 1930 83
all 1931
imp 1932 83
imp 92 1933
imp 1927 1934
all 1935
all 1936
spec 128 316 237
spec 1937 264 1938
spec 1921 9 1939
spec 1907 0 1940
+ 263 0
= 1942 96
imp 1943 83
all 1944
imp 1945 83
= 97 254
imp 1947 83
all 1948
imp 1949 83
= 112 278
imp 1951 83
all 1952
imp 1953 83
+ 254 0
= 1955 8
imp 1956 83
all 1957
imp 1958 83
+ 278 8
= 1896 1960
imp 1961 83
all 1962
imp 1963 83
imp 1959 1964
imp 1954 1965
+ 203 0
= 1967 300
imp 1968 83
all 1969
imp 1970 83
+ 757 0
+ 300 8
= 1972 1973
imp 1974 83
all 1975
imp 1976 83
imp 92 1977
imp 1971 1978
all 1979
+ 202 0
= 1981 96
imp 1982 83
all 1983
imp 1984 83
+ 202 20
+ 1986 0
= 1987 119
imp 1988 83
all 1989
imp 1990 83
imp 92 1991
imp 1985 1992
all 1993
all 1994
spec 128 20 237
spec 1995 263 1996
spec 1980 232 1997
spec 1966 20 1998
= 20 263
= 112 8
imp 2001 83
all 2002
imp 2003 83
imp 1173 2004
spec 94 20 237
spec 2005 263 2006
= 0 254
refl 263
law 2009
subst 2008 263 20 237 2010
mp 2000 2007 2011
mp 1950 1999 2012
imp 745 1959
spec 94 232 237
spec 2014 20 2015
mp 233 2016 237
mp 1946 2013 2017
mp 1895 1941 2018
mp 166 2019 237
mp 273 1890 2020
mp 262 266 2021
intro 2022
mp 224 253 2023
mp 158 239 2024
imp 178 83
spec 226 0 237
spec 225 8 2027
+ 267 20
s 2029
+ 2030 0
= 2031 2029
imp 2032 83
all 2033
imp 2034 83
+ 316 8
spec 143 2036 237
+ 255 9
+ 2038 0
= 2039 2029
imp 2040 83
all 2041
imp 2042 83
= 2031 2038
imp 2044 83
all 2045
imp 2046 83
+ 283 96
s 2048
+ 2049 0
+ 279 130
= 2050 2051
imp 2052 83
all 2053
imp 2054 83
+ 2051 0
= 2056 8
imp 2057 83
all 2058
imp 2059 83
= 2050 8
imp 2061 83
all 2062
imp 2063 83
imp 2060 2064
imp 2055 2065
+ 574 111
s 2067
+ 2068 0
= 2069 20
imp 2070 83
all 2071
imp 2072 83
= 2069 8
imp 2074 83
all 2075
imp 2076 83
imp 92 2077
imp 2073 2078
all 2079
+ 264 147
s 2036
spec 109 2082 237
spec 2080 2081 2083
spec 2066 2036 2084
+ 2082 1
= 2086 2081
spec 2045 1 237
+ 2030 1
= 2089 0
= 0 2038
= 2038 0
+ 1511 591
+ 1391 590
= 2094 331
+ 1396 597
= 2096 355
+ 1517 601
= 2098 360
imp 2097 2099
imp 443 2100
+ 1404 608
= 2102 8
+ 1524 612
= 2104 375
imp 2103 2105
imp 443 2106
all 2107
+ 1413 620
= 2109 8
+ 1532 624
= 2111 213
imp 2110 2112
imp 462 2113
all 2114
all 2115
spec 1549 590 1550
spec 2116 54 2117
spec 2108 331 2118
spec 2101 0 2119
mp 443 2120 511
+ 1440 656
= 2122 449
imp 445 2123
imp 346 2124
+ 1447 664
= 2126 375
imp 454 2127
imp 346 2128
all 2129
+ 1455 675
= 2131 213
imp 464 2132
imp 380 2133
all 2134
all 2135
spec 1586 339 1587
spec 2136 54 2137
spec 2130 330 2138
spec 2125 8 2139
mp 346 2140 438
mp 441 2141 556
mp 2095 2121 2142
= 147 591
= 9 0
= 2038 1617
imp 2145 2146
imp 1616 2147
= 2051 11
imp 563 2149
imp 1621 2150
all 2151
spec 1632 147 1633
spec 2152 1511 2153
spec 2148 591 2154
mp 1614 2155 1856
= 1040 0
+ 815 814
+ 590 813
= 2159 590
+ 597 820
= 2161 597
+ 824 823
= 2163 601
imp 2162 2164
imp 443 2165
+ 608 830
= 2167 8
+ 834 833
= 2169 375
imp 2168 2170
imp 443 2171
all 2172
+ 620 841
= 2174 8
+ 845 844
= 2176 213
imp 2175 2177
imp 462 2178
all 2179
all 2180
spec 1429 813 1430
spec 2181 54 2182
spec 2173 590 2183
spec 2166 0 2184
mp 443 2185 511
+ 656 875
= 2187 656
imp 1096 2188
imp 652 2189
+ 664 882
= 2191 666
imp 1103 2192
imp 652 2193
all 2194
+ 675 890
= 2196 213
imp 1111 2197
imp 671 2198
all 2199
all 2200
+ 1121 403
= 2202 213
imp 1120 2203
imp 671 2204
all 2205
all 2206
all 2207
spec 699 339 700
spec 2208 812 2209
spec 2201 1 2210
spec 2195 339 2211
spec 2190 8 2212
mp 652 2213 706
mp 1094 2214 1162
mp 2160 2186 2215
= 1040 1168
imp 88 2217
imp 1167 2218
spec 1182 0 1183
spec 1181 815 2220
spec 2219 814 2221
mp 943 2222 1034
mp 944 2223 1001
subst 2157 2158 591 2216 2224
spec 193 0 237
subst 2145 192 591 2225 2226
mp 2144 2156 2227
subst 2092 2093 332 2143 2228
refl 2081
law 2230
subst 2091 2081 332 2229 2231
= 2082 332
= 2030 1363
= 2089 1366
imp 1365 2235
imp 2234 2236
= 2049 8
+ 2049 1
= 2239 11
imp 1365 2240
imp 2238 2241
all 2242
= 2068 8
+ 2068 20
= 2245 11
imp 183 2246
imp 2244 2247
all 2248
all 2249
spec 190 2082 237
spec 2250 1 2251
spec 2243 332 2252
spec 2237 1233 2253
= 2030 0
+ 54 2036
+ 54 2029
= 2257 0
= 2036 1392
= 2029 0
= 2257 1168
imp 2260 2261
imp 1167 2262
= 2048 0
+ 54 2048
= 2265 11
imp 2264 2266
imp 1172 2267
all 2268
spec 1182 2036 1183
spec 2269 815 2270
spec 2263 1392 2271
mp 943 2272 1034
+ 338 1044
+ 337 1043
= 2275 1391
+ 349 1048
= 2277 1396
+ 357 1051
= 2279 1399
imp 2278 2280
imp 346 2281
+ 366 1056
= 2283 8
+ 372 1059
= 2285 375
imp 2284 2286
imp 346 2287
all 2288
+ 383 1065
= 2290 8
+ 389 1068
= 2292 213
imp 2291 2293
imp 380 2294
all 2295
all 2296
spec 410 1043 433
spec 2297 54 2298
spec 2289 1391 2299
spec 2282 0 2300
mp 346 2301 438
+ 446 1097
= 2303 1440
imp 1559 2304
imp 443 2305
+ 455 1104
= 2307 375
imp 1565 2308
imp 443 2309
all 2310
+ 465 1112
= 2312 213
imp 1572 2313
imp 462 2314
all 2315
all 2316
spec 483 812 506
spec 2317 54 2318
spec 2311 336 2319
spec 2306 8 2320
mp 443 2321 511
mp 1557 2322 1611
mp 2276 2302 2323
= 2029 564
imp 183 2325
imp 562 2326
= 2048 11
imp 1173 2328
imp 568 2329
all 2330
spec 581 8 582
spec 2331 338 2332
spec 2327 1044 2333
mp 560 2334 1038
mp 1165 2335 1223
subst 2260 2274 1392 2324 2336
mp 2259 2273 2337
subst 2258 1393 332 1495 2338
spec 193 2036 237
subst 2255 2256 332 2339 2340
mp 2233 2254 2341
mp 1361 2342 1884
subst 2090 1234 332 1360 2343
subst 2090 332 2081 2232 2344
mp 2087 2088 2345
intro 2346
mp 2047 2085 2347
+ 255 0
= 2349 267
imp 2350 83
all 2351
imp 2352 83
+ 279 0
= 2354 283
imp 2355 83
all 2356
imp 2357 83
+ 283 8
= 2056 2359
imp 2360 83
all 2361
imp 2362 83
imp 166 2363
imp 2358 2364
+ 301 0
= 2366 574
imp 2367 83
all 2368
imp 2369 83
+ 1627 0
+ 574 8
= 2371 2372
imp 2373 83
all 2374
imp 2375 83
imp 92 2376
imp 2370 2377
all 2378
+ 203 54
+ 2380 202
+ 2381 0
= 2382 96
imp 2383 83
all 2384
imp 2385 83
+ 2381 20
+ 2387 0
= 2388 119
imp 2389 83
all 2390
imp 2391 83
imp 92 2392
imp 2386 2393
all 2394
all 2395
spec 128 264 237
spec 2396 316 2397
spec 2379 147 2398
spec 2365 8 2399
= 97 263
imp 2401 83
all 2402
imp 2403 83
= 1955 96
imp 2405 83
all 2406
imp 2407 83
+ 278 0
= 2409 111
imp 2410 83
all 2411
imp 2412 83
+ 111 8
= 2354 2414
imp 2415 83
all 2416
imp 2417 83
imp 2004 2418
imp 2413 2419
+ 300 0
= 2421 203
imp 2422 83
all 2423
imp 2424 83
+ 1751 0
+ 203 8
= 2426 2427
imp 2428 83
all 2429
imp 2430 83
imp 92 2431
imp 2425 2432
all 2433
+ 2380 0
= 2435 96
imp 2436 83
all 2437
imp 2438 83
+ 2380 20
+ 2440 0
= 2441 119
imp 2442 83
all 2443
imp 2444 83
imp 92 2445
imp 2439 2446
all 2447
all 2448
spec 128 263 237
spec 2449 20 2450
spec 2434 20 2451
spec 2420 232 2452
= 263 20
= 2409 8
imp 2455 83
all 2456
imp 2457 83
imp 751 2458
spec 94 263 237
spec 2459 20 2460
mp 2454 2461 237
mp 2408 2453 2462
= 20 232
spec 2005 232 2006
= 0 263
refl 232
law 2467
subst 2466 232 20 237 2468
mp 2464 2465 2469
mp 2404 2463 2470
mp 2353 2400 2471
mp 178 2472 237
mp 2043 2348 2473
mp 2035 2037 2474
intro 2475
mp 2026 2028 2476
mp 92 2025 2477
intro 2478
imp 101 83
imp 2004 83
= 10 111
imp 2482 83
all 2483
imp 2484 83
imp 2481 2485
spec 180 20 237
spec 2486 8 2487
s 184
+ 2489 0
= 2490 184
imp 2491 83
all 2492
imp 2493 83
spec 143 21 237
= 2349 184
imp 2496 83
all 2497
imp 2498 83
= 2490 255
imp 2500 83
all 2501
imp 2502 83
s 206
+ 2504 0
= 2505 279
imp 2506 83
all 2507
imp 2508 83
= 2354 8
imp 2510 83
all 2511
imp 2512 83
= 2505 8
imp 2514 83
all 2515
imp 2516 83
imp 2513 2517
imp 2509 2518
+ 203 111
s 2520
+ 2521 0
= 2522 20
imp 2523 83
all 2524
imp 2525 83
= 2522 8
imp 2527 83
all 2528
imp 2529 83
imp 92 2530
imp 2526 2531
all 2532
s 21
spec 109 2534 237
spec 2533 264 2535
spec 2519 21 2536
+ 2534 1
= 2538 264
spec 2501 1 237
+ 2489 1
= 2541 0
= 0 255
refl 264
law 2544
subst 2543 264 1511 1856 2545
+ 1511 1233
+ 1517 1239
= 2548 1517
imp 1516 2549
imp 652 2550
+ 1524 1249
= 2552 666
imp 1523 2553
imp 652 2554
all 2555
+ 1532 1260
= 2557 213
imp 1531 2558
imp 671 2559
all 2560
all 2561
+ 1542 403
= 2563 213
imp 1541 2564
imp 671 2565
all 2566
all 2567
all 2568
spec 699 1391 700
spec 2569 813 2570
spec 2562 1 2571
spec 2556 1391 2572
spec 2551 0 2573
mp 652 2574 706
mp 1514 2575 1612
= 2534 1511
= 2489 1615
= 2541 1617
imp 1365 2579
imp 2578 2580
= 2504 8
+ 2504 1
= 2583 11
imp 1365 2584
imp 2582 2585
all 2586
= 2521 8
+ 2521 20
= 2589 11
imp 183 2590
imp 2588 2591
all 2592
all 2593
spec 190 2534 237
spec 2594 1 2595
spec 2587 1511 2596
spec 2581 1233 2597
= 2489 0
+ 54 21
+ 54 184
= 2601 0
+ 327 587
+ 51 2603
+ 815 2604
+ 590 2603
= 2606 1391
+ 328 595
+ 597 2608
= 2609 1396
+ 51 2608
+ 824 2611
= 2612 1517
imp 2610 2613
imp 652 2614
+ 347 606
+ 608 2616
= 2617 8
+ 51 2616
+ 834 2619
= 2620 666
imp 2618 2621
imp 652 2622
all 2623
+ 364 618
+ 620 2625
= 2626 8
+ 51 2625
+ 845 2628
= 2629 213
imp 2627 2630
imp 671 2631
all 2632
all 2633
spec 1086 2603 1087
spec 2634 1 2635
spec 2624 1391 2636
spec 2615 0 2637
mp 652 2638 706
+ 55 595
+ 656 2640
= 2641 1440
imp 1682 2642
imp 443 2643
+ 55 606
+ 664 2645
= 2646 375
imp 1688 2647
imp 443 2648
all 2649
+ 55 618
+ 675 2651
= 2652 213
imp 1695 2653
imp 462 2654
all 2655
all 2656
spec 1128 587 1129
spec 2657 54 2658
spec 2650 336 2659
spec 2644 8 2660
mp 443 2661 511
mp 1680 2662 1734
mp 2607 2639 2663
= 21 2604
= 184 0
= 2601 1168
imp 2666 2667
imp 1167 2668
= 206 0
+ 54 206
= 2671 11
imp 2670 2672
imp 1172 2673
all 2674
spec 1182 21 1183
spec 2675 815 2676
spec 2669 2604 2677
mp 943 2678 1034
+ 589 1044
+ 588 1043
= 2681 2603
+ 596 1048
= 2683 2608
+ 600 1051
= 2685 2611
imp 2684 2686
imp 652 2687
+ 607 1056
= 2689 8
+ 611 1059
= 2691 666
imp 2690 2692
imp 652 2693
all 2694
+ 619 1065
= 2696 8
+ 623 1068
= 2698 213
imp 2697 2699
imp 671 2700
all 2701
all 2702
+ 635 403
= 2704 213
imp 634 2705
imp 671 2706
all 2707
all 2708
all 2709
spec 699 588 700
spec 2710 1043 2711
spec 2703 1 2712
spec 2695 2603 2713
spec 2688 0 2714
mp 652 2715 706
+ 587 812
= 2717 587
+ 595 819
= 2719 595
+ 655 1097
= 2721 2640
imp 2720 2722
imp 443 2723
+ 606 829
= 2725 8
+ 663 1104
= 2727 375
imp 2726 2728
imp 443 2729
all 2730
+ 618 840
= 2732 8
+ 674 1112
= 2734 213
imp 2733 2735
imp 462 2736
all 2737
all 2738
+ 684 476
= 2740 213
imp 683 2741
imp 462 2742
all 2743
all 2744
all 2745
spec 492 587 505
spec 2746 812 2747
spec 2739 54 2748
spec 2731 587 2749
spec 2724 8 2750
mp 443 2751 511
+ 708 913
= 2753 708
imp 652 2754
imp 346 2755
= 651 8
= 2753 375
imp 2757 2758
imp 346 2759
all 2760
= 2753 213
imp 2757 2762
imp 380 2763
all 2764
all 2765
spec 731 1 732
spec 2766 54 2767
spec 2761 1 2768
spec 2756 20 2769
mp 346 2770 438
mp 652 2771 706
mp 2718 2752 2772
mp 2682 2716 2773
= 184 746
imp 183 2775
imp 744 2776
= 206 11
imp 1173 2778
imp 750 2779
all 2780
spec 762 8 763
spec 2781 589 2782
spec 2777 1044 2783
mp 742 2784 810
mp 1165 2785 1223
subst 2666 2680 2604 2774 2786
mp 2665 2679 2787
subst 2602 2605 1511 2664 2788
spec 193 21 237
subst 2599 2600 1511 2789 2790
mp 2577 2598 2791
mp 1361 2792 1884
subst 2542 2547 1511 2576 2793
subst 2542 1511 264 2546 2794
mp 2539 2540 2795
intro 2796
mp 2503 2537 2797
spec 2420 8 2452
mp 2408 2799 2462
mp 101 2800 237
mp 2499 2798 2801
mp 2494 2495 2802
intro 2803
mp 2480 2488 2804
mp 231 237 2805
mp 233 2479 2806
intro 2807
imp 236 83
imp 234 2809
mp 236 237 237
intro 2811
intro 2812
mp 2810 237 2813
intro 2814
dne 2815
mp 236 2808 2816
intro 2817
mp 234 237 237
intro 2819
intro 2820
mp 2810 237 2821
intro 2822
dne 2823
mp 234 2818 2824
intro 2825
intro 2826
gen 2827
gen 2828
gen 2829
intro 2830
imp 158 83
spec 180 0 237
spec 179 8 2833
mp 2832 2834 237
mp 166 237 2835
intro 2836
dne 2837
intro 2838
gen 2839
gen 2840
mp 227 2831 2841
intro 2842
v n7
* 2844 8
+ 2845 203
* 202 8
+ 2847 111
+ 2846 2848
= 2849 0
* 204 0
+ 2851 206
+ 2844 202
* 2853 8
+ 2854 2520
= 2855 0
+ 70 206
* 96 8
+ 2858 2520
+ 2858 0
= 2859 2860
refl 2857
law 2862
subst 2861 206 8 237 2863
+ 64 2520
= 2855 2865
refl 2852
law 2867
subst 2866 204 20 237 2868
subst 2856 2857 213 2864 2869
* 0 203
* 0 202
+ 96 111
+ 2872 2873
+ 2871 2874
= 0 2855
+ 2871 2872
+ 2877 2873
* 8 202
* 8 2844
+ 2879 2880
+ 2881 0
+ 2880 0
+ 2879 2883
= 2882 2884
* 20 2844
+ 2886 8
+ 2887 0
+ 2886 11
= 2888 2889
all 2890
spec 26 2871 237
spec 2891 2872 2892
spec 2885 2873 2893
+ 2877 206
+ 2881 2520
= 2896 2882
+ 0 203
= 1967 2898
spec 18 111 237
spec 2899 96 2900
refl 2895
law 2902
subst 2897 206 2873 2901 2903
+ 0 2520
= 2855 2905
= 2854 0
+ 203 202
* 2908 0
+ 202 2844
* 2910 8
= 2911 0
+ 210 208
+ 2847 2845
= 2914 0
+ 2871 208
+ 2879 2845
+ 2879 0
= 2917 2918
* 2844 0
* 0 2844
= 2920 2921
spec 66 202 237
spec 2922 0 2923
refl 2916
law 2925
subst 2919 208 2872 2924 2926
+ 0 2845
= 2914 2928
= 208 2872
spec 66 203 237
spec 2930 0 2931
refl 2913
law 2933
subst 2929 210 2871 2932 2934
subst 2915 2916 2877 2927 2935
* 2910 0
+ 208 2920
= 2937 2938
+ 2844 8
* 2940 0
+ 2920 59
= 2941 2942
all 2943
spec 80 203 237
spec 2944 202 2945
spec 2939 0 2946
subst 2912 2913 2877 2936 2947
= 2854 64
+ 2844 0
+ 0 2844
= 2950 2951
spec 18 202 237
spec 2952 203 2953
refl 2851
law 2955
subst 2949 204 2908 2954 2956
subst 2907 2909 2877 2948 2957
subst 2906 2851 2877 2958 2868
subst 2856 2895 2878 2904 2959
subst 2856 2878 2875 2894 2960
subst 2876 2852 2875 2961 2868
+ 2872 111
+ 2871 96
+ 2963 2964
+ 2880 203
+ 2879 111
+ 2966 2967
= 2968 0
+ 2871 2873
+ 2872 2970
+ 2880 2918
= 2972 2884
v n8
* 20 2974
+ 2975 11
+ 2975 0
+ 8 2977
= 2976 2978
all 2979
spec 37 2872 237
spec 2980 2871 2981
spec 2973 2873 2982
+ 111 2964
+ 2872 2984
+ 203 2967
+ 2880 2986
= 2987 2883
= 2986 0
+ 2871 206
+ 2879 2520
= 2991 2918
refl 2990
law 2993
subst 2992 206 2873 2901 2994
+ 203 2918
+ 2879 1967
= 2996 2997
+ 202 11
+ 8 1981
= 2999 3000
all 3001
spec 37 111 237
spec 3002 2871 3003
spec 2998 96 3004
subst 2989 2990 2970 2995 3005
refl 2985
law 3007
subst 2988 2984 2970 3006 3008
+ 2966 0
+ 2880 1967
= 3010 3011
+ 2975 8
+ 3013 0
= 3014 2976
all 3015
spec 26 2872 237
spec 3016 111 3017
spec 3012 2964 3018
subst 2969 2985 2971 3009 3019
subst 2969 2971 2875 2983 3020
+ 2963 211
+ 2966 2848
= 3023 3010
+ 0 111
= 2848 3025
refl 211
law 3027
subst 3026 210 2871 2932 3028
refl 3022
law 3030
subst 3024 211 2964 3029 3031
+ 0 2848
= 2849 3033
= 2846 2898
refl 209
law 3036
subst 3035 208 2872 2924 3037
refl 212
law 3039
subst 3034 209 2963 3038 3040
subst 2850 3022 2965 3032 3041
subst 2850 2965 2875 3021 3042
subst 2850 2875 2852 2962 3043
subst 2850 2852 213 2870 3044
intro 3045
intro 3046
gen 3047
gen 3048
gen 3049
gen 3050
gen 3051
gen 3052
gen 3053
mp 223 2843 3054
intro 3055
+ 350 8
= 0 3057
= 3057 0
spec 6 0 237
= 3057 16
refl 196
law 3062
subst 3061 195 1 975 3063
subst 3059 5 0 3060 3064
subst 3058 196 0 3065 3063
subst 183 0 196 3066 237
intro 3067
gen 3068
gen 3069
gen 3070
mp 201 3056 3071
intro 3072
spec 18 0 237
spec 17 54 3074
s 2
s 1197
= 3077 147
refl 3076
law 3079
subst 3078 2 0 963 3080
addS 0 1
law 3082
subst 745 3076 147 3081 3083
subst 2466 232 147 3084 2468
subst 2145 232 192 3075 3085
gen 3086
mp 194 3073 3087
intro 3088
+ 8 20
+ 20 96
= 3091 28
refl 3090
law 3093
subst 3092 20 0 237 3094
+ 0 96
= 206 3096
refl 184
law 3098
subst 3097 96 8 237 3099
subst 2670 3090 11 3095 3100
intro 3101
intro 3102
gen 3103
gen 3104
gen 3105
gen 3106
mp 191 3089 3107
intro 3108
= 0 8
imp 3110 83
spec 169 0 237
spec 168 8 3112
imp 105 83
imp 3114 250
spec 160 8 237
spec 3115 0 3116
mp 154 3117 237
mp 158 3113 3118
imp 183 105
spec 94 8 237
spec 3120 0 3121
refl 0
law 3123
subst 3110 0 8 237 3124
mp 88 3122 3125
mp 92 237 3126
intro 3127
mp 3111 3119 3128
intro 3129
gen 3130
gen 3131
mp 181 3109 3132
intro 3133
= 131 20
imp 3135 83
all 3136
imp 3137 83
spec 143 8 237
= 241 20
imp 3140 83
all 3141
imp 3142 83
imp 92 245
imp 3143 3144
s 111
+ 3146 0
= 3147 20
imp 3148 83
all 3149
imp 3150 83
= 3147 8
imp 3152 83
all 3153
imp 3154 83
imp 92 3155
imp 3151 3156
all 3157
spec 109 9 237
spec 3158 0 3159
spec 3145 8 3160
imp 183 83
imp 3162 245
imp 105 3163
spec 169 8 237
spec 3164 0 3165
mp 92 3166 237
mp 162 3167 237
mp 166 3161 3168
mp 158 3169 237
mp 3138 3139 3170
intro 3171
dne 3172
intro 3173
intro 3174
gen 3175
gen 3176
mp 174 3134 3177
intro 3178
spec 152 0 237
mp 146 3180 237
= 3147 96
imp 3182 83
all 3183
imp 3184 83
spec 3183 0 237
+ 3146 8
= 3187 0
= 0 96
= 0 117
refl 119
law 3191
subst 3190 119 20 237 3192
refl 20
law 3194
subst 3189 20 119 3193 3195
= 3187 112
refl 8
law 3198
subst 235 8 147 237 3199
+ 54 3096
+ 96 147
+ 111 9
= 0 3203
= 3203 0
+ 96 192
+ 111 1040
= 3207 0
+ 54 97
+ 54 2414
= 3210 192
= 112 3025
spec 18 96 237
spec 3212 0 3213
refl 3209
law 3215
subst 3211 97 3096 3214 3216
+ 111 192
+ 54 112
= 3218 3219
+ 203 11
+ 8 1967
= 3221 3222
all 3223
spec 37 96 237
spec 3224 54 3225
spec 3220 0 3226
subst 3208 3209 3201 3217 3227
= 3203 112
refl 3202
law 3230
subst 3229 147 192 3086 3231
subst 3205 3206 3201 3228 3232
subst 3204 3202 3201 3233 3231
+ 532 0
+ 54 111
+ 3236 8
= 3237 0
+ 3236 0
= 3239 3219
+ 1040 0
+ 54 11
= 3241 3242
all 3243
spec 26 54 237
spec 3244 96 3245
spec 3240 0 3246
subst 3238 3209 3201 3217 3247
= 3187 16
= 3146 0
spec 3212 54 3213
= 0 300
= 300 0
+ 96 1
s 3254
+ 111 1
s 3256
= 3257 147
add0 96
law 3259
refl 3255
law 3261
subst 3258 3254 96 3260 3262
addS 96 1
law 3264
subst 3253 3255 240 3263 3265
refl 278
law 3267
subst 3252 278 240 3266 3268
subst 3250 278 532 3251 3269
refl 241
law 3271
subst 3249 240 532 3270 3272
subst 3188 3235 3201 3248 3273
subst 3188 3201 3202 3234 3274
subst 3197 147 8 3200 3275
subst 3188 119 20 3196 3276
mp 3140 3186 3277
intro 3278
mp 3185 237 3279
intro 3280
gen 3281
mp 150 3181 3282
intro 3283
dne 3284
mp 3143 237 3285
intro 3286
= 96 97
subst 3110 0 1 237 3124
= 0 3254
refl 779
law 3291
subst 3290 779 20 781 3292
subst 3288 1 0 3289 3293
subst 1173 28 8 237 3294
mp 40 237 3295
intro 3296
dne 3297
mp 3143 237 3298
intro 3299
mp 146 3287 3300
intro 3301
dne 3302
mp 3143 237 3303
intro 3304
gen 3305
mp 91 237 3306
intro 3307
dne 3308
intro 3309
intro 3310
gen 3311
gen 3312
mp 170 3179 3313
intro 3314
= 11 130
imp 3316 83
all 3317
imp 3318 83
imp 224 3319
all 3320
imp 160 3321
all 3322
imp 86 83
= 11 1
imp 3325 83
all 3326
imp 3327 83
imp 3324 3328
all 3329
ind 160
spec 86 0 237
mp 86 237 3332
intro 3333
dne 3334
intro 3335
gen 3336
mp 3330 3331 3337
= 28 240
imp 3339 83
all 3340
imp 3341 83
= 11 3146
imp 3343 83
all 3344
imp 3345 83
spec 137 0 237
spec 136 20 3347
= 11 111
imp 3349 83
all 3350
imp 3351 83
imp 2481 3352
spec 3353 0 237
= 3147 9
imp 3355 83
all 3356
imp 3357 83
imp 2004 3358
spec 137 20 237
spec 3359 0 3360
mp 105 3361 237
subst 3155 147 8 3200 3362
mp 3143 237 3363
intro 3364
mp 3114 3354 3365
mp 250 3348 3366
subst 3346 147 8 3200 3367
mp 3342 237 3368
intro 3369
gen 3370
mp 150 3181 3371
intro 3372
dne 3373
mp 3319 237 3374
intro 3375
= 11 240
imp 3377 83
all 3378
imp 3379 83
spec 86 9 237
subst 3380 1 0 3289 3381
mp 3319 237 3382
intro 3383
mp 146 3376 3384
intro 3385
dne 3386
intro 3387
gen 3388
intro 3389
gen 3390
mp 3323 3338 3391
mp 161 3315 3392
intro 3393
= 147 1
imp 3395 83
= 9 147
imp 3397 83
all 3398
imp 3399 83
imp 3396 3400
imp 152 3401
all 3402
imp 1875 83
= 1 147
imp 3405 83
all 3406
imp 3407 83
imp 3404 3408
ind 152
mp 1875 237 1881
intro 3411
dne 3412
intro 3413
mp 3409 3410 3414
= 147 147
spec 3398 0 237
refl 147
law 3418
mp 3416 3417 3419
intro 3420
intro 3421
intro 3422
gen 3423
mp 3403 3415 3424
mp 153 3394 3425
intro 3426
nz 0
law 3428
+ 8 147
= 3430 1197
+ 0 9
= 3432 2
= 9 1
imp 3433 3434
+ 0 130
= 3436 16
= 130 8
imp 3437 3438
all 3439
spec 49 147 237
spec 3440 1 3441
spec 3435 8 3442
+ 20 9
= 3444 0
+ 130 8
= 3446 0
= 0 779
refl 1197
law 3449
subst 3448 1197 8 1199 3450
subst 3447 8 1197 3451 237
+ 54 16
= 0 3446
+ 1041 8
= 3455 0
= 2600 192
= 28 45
spec 18 8 237
spec 3458 0 3459
refl 3242
law 3461
subst 3457 11 16 3460 3462
+ 1041 0
+ 54 28
= 3464 3465
spec 3244 8 3245
spec 3466 0 3467
subst 3456 3242 3453 3463 3468
= 3446 16
spec 3458 54 3459
s 779
= 3472 147
refl 3077
law 3474
subst 3473 1197 8 1199 3475
addS 8 1
law 3477
subst 751 3077 9 3476 3478
subst 2008 263 9 3479 2010
subst 563 263 1040 3471 3480
refl 10
law 3482
subst 3470 9 1040 3481 3483
subst 3447 3241 3453 3469 3484
subst 3454 10 3453 3485 3483
+ 8 192
+ 20 1040
= 3488 0
+ 20 192
= 3490 3465
+ 96 11
+ 8 97
= 3492 3493
all 3494
spec 37 8 237
spec 3495 54 3496
spec 3491 0 3497
subst 3489 3242 3453 3463 3498
= 3444 28
refl 3430
law 3501
subst 3500 147 192 3086 3502
subst 3445 3487 3453 3499 3503
subst 3445 3453 10 3486 3504
subst 3445 10 1197 3452 3505
mp 3431 3443 3506
mp 3395 3429 3507
mp 83 237 3508
intro 3509
gen 3510
mp 141 237 3511
intro 3512
dne 3513
intro 3514
gen 3515
mp 144 3427 3516
intro 3517
= 241 130
imp 3519 83
all 3520
imp 3521 83
spec 3520 0 237
+ 240 8
= 3524 147
= 0 119
refl 28
law 3527
subst 3526 28 8 237 3528
subst 235 8 28 3529 3199
= 3524 0
+ 54 45
s 28
s 119
= 0 3534
= 3534 0
+ 45 54
+ 8 96
+ 3538 54
= 3539 0
+ 0 1041
= 3487 3242
spec 37 0 237
spec 36 54 3543
spec 3542 20 3544
+ 0 254
+ 8 278
= 3547 11
= 97 3096
spec 18 20 237
spec 3549 54 3550
refl 3546
law 3552
subst 3548 254 1041 3551 3553
+ 3538 0
= 3555 3493
spec 26 0 237
spec 25 20 3557
spec 3556 54 3558
subst 3540 3546 3541 3554 3559
subst 3540 3541 3532 3545 3560
s 45
= 0 3539
+ 45 1
s 3564
+ 3538 1
s 3566
= 3567 147
add0 45
law 3569
refl 3565
law 3571
subst 3568 3564 45 3570 3572
addS 45 1
law 3574
subst 3540 3565 3562 3573 3575
refl 3537
law 3577
subst 3563 3537 3562 3576 3578
= 3534 147
spec 3549 0 3550
refl 3533
law 3582
subst 3580 28 45 3581 3583
subst 3536 3562 3537 3579 3584
subst 3536 3537 3532 3561 3585
subst 3535 3533 3532 3586 3583
+ 532 8
= 3588 0
+ 54 119
= 3590 192
refl 3465
law 3592
subst 3591 28 45 3581 3593
= 3235 3209
spec 3244 20 3245
spec 3595 0 3596
subst 3589 3465 3532 3594 3597
= 3524 16
= 0 278
= 278 0
= 3255 147
refl 3472
law 3603
subst 3602 779 20 781 3604
addS 20 1
law 3606
subst 3601 3472 130 3605 3607
refl 254
law 3609
subst 3600 254 130 3608 3610
subst 569 254 1041 3551 3611
refl 131
law 3613
subst 3599 130 1041 3612 3614
subst 3531 3464 3532 3598 3615
subst 3531 3532 3533 3587 3616
subst 3525 28 8 3530 3617
mp 132 3523 3618
intro 3619
mp 3522 237 3620
intro 3621
gen 3622
mp 91 237 3623
intro 3624
dne 3625
intro 3626
gen 3627
gen 3628
mp 138 3518 3629
intro 3630
+ 203 96
+ 3632 0
= 3633 117
imp 3634 83
all 3635
imp 3636 83
+ 202 111
+ 3638 0
= 3639 3632
imp 3640 83
all 3641
imp 3642 83
+ 3632 11
= 3644 117
spec 3641 11 237
+ 3638 21
= 3647 3096
= 0 203
= 0 1986
refl 2427
law 3651
subst 3650 2427 111 237 3652
refl 111
law 3654
subst 3649 111 2427 3653 3655
= 3647 1987
= 0 2414
refl 97
law 3659
subst 3658 97 20 237 3660
subst 3189 20 97 3661 3195
= 3647 0
+ 96 203
+ 8 3664
+ 0 3665
+ 2427 97
+ 1986 2414
= 0 3668
= 3668 0
+ 8 203
+ 3671 3096
+ 20 202
+ 8 111
+ 3673 3674
= 3675 0
+ 0 3664
+ 8 3677
spec 3495 0 3496
spec 35 3664 3679
+ 203 3096
+ 8 3681
+ 202 3674
+ 20 3683
= 3684 28
= 3683 0
+ 0 3632
+ 8 3638
= 3688 11
+ 0 202
= 1981 3690
spec 18 203 237
spec 3691 96 3692
refl 3687
law 3694
subst 3689 3632 3664 3693 3695
+ 2844 11
+ 8 2950
= 3697 3698
all 3699
spec 37 203 237
spec 3700 0 3701
spec 3001 96 3702
subst 3686 3687 3677 3696 3703
refl 3682
law 3705
subst 3685 3681 3677 3704 3706
+ 3673 0
+ 20 1981
= 3708 3709
+ 119 0
= 3711 3492
all 3712
spec 26 8 237
spec 3713 203 3714
spec 3710 3096 3715
subst 3676 3682 3678 3707 3716
subst 3676 3678 3666 3680 3717
+ 3671 97
+ 3673 2414
= 3720 3708
refl 3719
law 3722
subst 3721 97 3096 3214 3723
+ 0 2414
= 3668 3725
spec 3691 8 3692
refl 3667
law 3728
subst 3726 2427 3671 3727 3729
subst 3670 3719 3672 3724 3730
subst 3670 3672 3666 3718 3731
subst 3669 3667 3666 3732 3729
+ 3664 16
+ 111 202
+ 3735 3090
= 3736 0
+ 0 3671
+ 96 3738
+ 8 3673
+ 111 3740
= 3741 0
+ 96 3671
+ 0 3743
+ 111 3673
+ 8 3745
= 3746 11
+ 111 28
+ 20 112
= 3748 3749
spec 3224 8 3225
spec 3750 203 3751
refl 3744
law 3753
subst 3747 3743 3665 3752 3754
+ 111 11
+ 8 112
= 3756 3757
spec 3224 0 3225
spec 3758 3671 3759
subst 3742 3744 3666 3755 3760
+ 203 16
+ 96 3762
+ 202 3090
+ 111 3764
= 3765 112
= 3764 0
+ 0 2427
+ 8 1986
= 3769 11
refl 3768
law 3771
subst 3770 2427 3671 3727 3772
spec 3001 8 3702
subst 3767 3768 3738 3773 3774
refl 3763
law 3776
subst 3766 3762 3738 3775 3777
+ 3735 0
+ 111 1981
= 3779 3780
+ 2427 0
= 3782 3221
all 3783
spec 26 96 237
spec 3784 203 3785
spec 3781 16 3786
subst 3737 3763 3739 3778 3787
subst 3737 3739 3666 3761 3788
+ 3664 11
+ 3735 21
= 3791 3779
refl 3790
law 3793
subst 3792 11 16 3460 3794
+ 0 21
= 3647 3796
refl 3644
law 3798
subst 3797 3632 3664 3693 3799
subst 3663 3790 3734 3795 3800
subst 3663 3734 3666 3789 3801
subst 3663 3666 3667 3733 3802
subst 3657 97 20 3662 3803
subst 3648 2427 111 3656 3804
mp 3645 3646 3805
intro 3806
mp 3643 237 3807
intro 3808
gen 3809
mp 100 237 3810
intro 3811
dne 3812
mp 3637 237 3813
intro 3814
gen 3815
mp 115 237 3816
intro 3817
dne 3818
intro 3819
intro 3820
gen 3821
gen 3822
gen 3823
gen 3824
mp 129 3631 3825
intro 3826
= 112 20
imp 3828 83
all 3829
imp 3830 83
= 1967 96
imp 3832 83
all 3833
imp 3834 83
= 3756 20
spec 3833 11 237
+ 203 21
= 3838 0
= 3838 16
= 0 111
= 0 757
refl 2414
law 3843
subst 3842 2414 96 237 3844
refl 96
law 3846
subst 3841 96 2414 3845 3847
+ 0 3674
+ 2414 0
+ 757 8
= 0 3851
= 3851 0
+ 3674 0
+ 20 203
+ 3855 8
= 3856 0
+ 8 3025
spec 35 111 3679
+ 20 2427
= 3860 28
spec 2899 0 2900
refl 3757
law 3863
subst 3861 112 3025 3862 3864
+ 3855 0
+ 20 1967
= 3866 3867
spec 3713 111 3714
spec 3868 0 3869
subst 3857 3757 3858 3865 3870
subst 3857 3858 3849 3859 3871
= 3851 16
spec 2899 8 2900
refl 3850
law 3875
subst 3873 2414 3674 3874 3876
subst 3853 3854 3849 3872 3877
subst 3852 3850 3849 3878 3876
+ 111 16
+ 203 3090
= 3881 0
+ 8 757
= 3883 11
refl 3725
law 3885
subst 3884 2414 3674 3874 3886
spec 3002 0 3003
spec 3223 8 3888
subst 3882 3725 3849 3887 3889
= 3838 1967
refl 3756
law 3892
subst 3891 11 16 3460 3893
subst 3839 3880 3849 3890 3894
subst 3839 3849 3850 3879 3895
subst 3840 2414 96 3848 3896
subst 3839 97 20 3662 3897
mp 3836 3837 3898
intro 3899
mp 3835 237 3900
intro 3901
gen 3902
mp 100 237 3903
intro 3904
dne 3905
mp 3831 237 3906
intro 3907
gen 3908
mp 100 237 3909
intro 3910
dne 3911
intro 3912
intro 3913
gen 3914
gen 3915
gen 3916
mp 110 3827 3917
intro 3918
= 1197 0
spec 90 1 237
= 779 0
subst 3922 8 0 237 1199
mp 3920 3921 3923
intro 3924
intro 3925
gen 3926
gen 3927
mp 95 3919 3928
intro 3929
spec 84 0 237
mp 6 3931 3060
intro 3932
gen 3933
mp 87 3930 3934
intro 3935
* 184 8
= 3937 0
* 0 21
* 8 184
= 3940 0
* 0 20
+ 3942 64
* 8 96
* 8 20
+ 3944 3945
= 3946 0
+ 70 64
+ 2858 3945
= 3949 2860
spec 66 0 237
spec 65 8 3951
refl 3948
law 3953
subst 3950 64 59 3952 3954
+ 0 3945
= 3946 3956
spec 65 20 3951
refl 3943
law 3959
subst 3957 3942 70 3958 3960
subst 3947 3948 77 3955 3961
* 8 97
+ 3944 59
= 3963 3964
spec 74 0 237
spec 73 20 3966
spec 3965 8 3967
subst 3941 3943 77 3962 3968
* 184 0
* 0 184
= 3970 3971
spec 66 21 237
spec 3972 0 3973
subst 3938 3939 77 3969 3974
gen 3975
gen 3976
gen 3977
mp 81 3936 3978
intro 3979
* 20 3430
* 20 147
+ 69 3982
= 3981 3983
imp 72 3984
all 3985
* 8 2
* 8 1
+ 59 3988
= 3987 3989
ind 72
* 20 1197
= 3992 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3996 3997
* 20 1
= 0 3999
mul0 8
law 4001
refl 3988
law 4003
subst 4000 3988 1 4002 4004
refl 3995
law 4006
subst 3998 1 3988 4005 4007
= 0 3996
add0 59
law 4010
subst 4009 3995 59 4011 4007
subst 3994 3995 3989 4008 4012
= 3992 70
refl 3987
law 4015
subst 4014 2 0 963 4016
subst 3993 59 3989 4013 4017
mp 3990 3991 4018
* 96 3444
= 4020 0
* 20 12
* 96 2534
= 4023 0
+ 68 20
* 96 21
+ 4026 96
= 4027 0
+ 71 20
* 96 20
+ 4030 2858
+ 4031 96
= 4032 0
+ 70 20
+ 69 4034
+ 2858 96
+ 4030 4036
+ 4030 0
= 4037 4038
* 96 9
= 0 4040
mulS 20 0
law 4042
refl 3982
law 4044
subst 4041 3982 4034 4043 4045
refl 4035
law 4047
subst 4039 4034 3982 4046 4048
+ 4031 0
+ 4030 2860
= 4050 4051
* 111 96
+ 4053 8
+ 4054 0
+ 4053 11
= 4055 4056
all 4057
spec 26 69 237
spec 4058 70 4059
spec 4052 20 4060
subst 4033 4035 3983 4049 4061
= 4027 3096
refl 4025
law 4064
subst 4063 68 71 237 4065
subst 4028 4029 3983 4062 4066
mulS 20 11
law 4068
subst 4024 4025 3983 4067 4069
* 96 0
= 4020 4071
addS 8 0
law 4073
refl 3981
law 4075
subst 4072 3430 12 4074 4076
subst 4021 4022 3983 4070 4077
intro 4078
gen 4079
mp 3986 4019 4080
gen 4081
gen 4082
mp 75 3980 4083
intro 4084
* 8 147
* 147 8
= 4086 4087
imp 65 4088
all 4089
* 0 1
= 4091 51
ind 65
= 3988 0
= 0 335
refl 51
law 4096
subst 4095 51 1 804 4097
mul0 0
law 4099
subst 4094 1 51 4098 4100
mp 4092 4093 4101
* 20 9
= 4103 0
+ 59 8
+ 69 20
= 4106 0
+ 64 8
* 9 20
= 0 4109
spec 62 0 237
spec 61 8 4111
refl 4087
law 4113
subst 4110 4087 4108 4112 4114
= 4106 45
refl 4105
law 4117
subst 4116 59 64 237 4118
subst 4107 4108 4087 4115 4119
mulS 8 0
law 4121
subst 4104 4105 4087 4120 4122
intro 4123
gen 4124
mp 4090 4102 4125
gen 4126
mp 67 4085 4127
intro 4128
* 9 147
+ 4086 147
= 4130 4131
imp 61 4132
all 4133
* 147 1
+ 4091 1
= 4135 4136
ind 61
* 9 1
= 4139 0
+ 3988 1
= 0 4141
add0 4091
law 4143
refl 4136
law 4145
subst 4142 4136 4091 4144 4146
= 0 3988
refl 4091
law 4149
subst 4148 4091 1 4100 4150
subst 1365 4091 4136 4147 4151
mul0 147
law 4153
subst 4140 1 4136 4152 4154
mp 4137 4138 4155
* 130 9
= 4157 0
+ 58 9
* 130 8
+ 4160 130
= 4161 0
+ 60 9
+ 69 8
+ 4164 130
= 4165 0
+ 60 8
s 4167
+ 4164 20
s 4169
= 4170 0
+ 4105 0
s 4172
+ 4106 8
s 4174
= 4175 0
+ 4105 147
+ 4106 9
= 4178 3432
= 0 4103
refl 4086
law 4181
subst 4180 4086 4105 4122 4182
refl 4177
law 4184
subst 4179 4105 4086 4183 4185
= 0 4178
addS 4105 0
law 4188
subst 4187 4177 4173 4189 4185
subst 4176 4177 4131 4186 4190
= 4170 147
+ 4164 0
+ 3997 8
= 4193 4194
+ 4030 8
+ 4196 0
+ 4038 8
= 4197 4198
all 4199
spec 32 59 237
spec 4200 0 4201
spec 4195 8 4202
refl 4168
law 4204
subst 4192 4167 4172 4203 4205
subst 4171 4173 4131 4191 4206
addS 60 8
law 4208
subst 4166 4168 4131 4207 4209
= 4161 3436
refl 4159
law 4212
subst 4211 58 60 237 4213
subst 4162 4163 4131 4210 4214
mulS 9 0
law 4216
subst 4158 4159 4131 4215 4217
intro 4218
gen 4219
mp 4134 4156 4220
gen 4221
mp 63 4129 4222
intro 4223
* 54 147
= 4225 147
imp 56 4226
all 4227
* 54 1
= 4229 1
ind 56
mul0 54
law 4232
mp 4230 4231 4233
* 54 9
= 4235 0
+ 327 54
= 4237 0
s 708
+ 327 1
s 4240
= 4241 0
s 55
s 327
= 4244 147
refl 4243
law 4246
subst 4245 55 0 237 4247
= 4241 147
add0 55
law 4250
refl 4239
law 4252
subst 4249 708 55 4251 4253
subst 4242 4243 147 4248 4254
addS 55 1
law 4256
subst 4238 4239 147 4255 4257
mulS 54 0
law 4259
subst 4236 515 147 4258 4260
intro 4261
gen 4262
mp 4228 4234 4263
mp 57 4224 4264
intro 4265
* 1 147
= 4267 1
imp 52 4268
all 4269
* 1 1
= 4271 1
ind 52
mul0 1
law 4274
mp 4272 4273 4275
* 1 9
= 4277 0
+ 335 1
= 4279 0
add0 51
law 4281
subst 4280 51 1 237 4282
mulS 1 0
law 4284
subst 4278 913 1 4283 4285
intro 4286
gen 4287
mp 4270 4276 4288
mp 53 4266 4289
intro 4290
= 97 28
= 96 20
imp 4292 4293
= 112 11
imp 4295 750
all 4296
spec 43 20 237
spec 4297 8 4298
spec 4294 0 4299
= 119 0
= 3538 0
spec 17 8 3074
subst 4302 16 11 4303 237
subst 4301 45 11 4304 3581
mp 39 4300 4305
intro 4306
gen 4307
gen 4308
gen 4309
mp 50 4291 4310
intro 4311
+ 20 147
= 4313 3430
imp 4314 40
imp 41 4315
all 4316
= 1197 2
imp 4318 88
ind 41
subst 3922 2 0 963 237
subst 183 1197 0 4321 3451
intro 4322
mp 4319 4320 4323
= 3533 12
inj 28 11
law 4326
+ 96 9
= 4328 0
subst 4329 3430 12 4074 237
= 0 4328
addS 20 0
law 4332
refl 4313
law 4334
subst 4331 4313 3533 4333 4335
subst 3536 4313 12 4330 4336
mp 4325 4327 4337
mp 39 237 4338
intro 4339
intro 4340
gen 4341
mp 4317 4324 4342
gen 4343
gen 4344
mp 44 4312 4345
intro 4346
+ 96 21
= 4348 0
+ 184 8
= 4350 0
+ 3090 0
+ 3091 0
+ 20 97
= 4353 4354
spec 3713 20 3714
spec 4355 0 4356
= 4350 16
spec 3549 8 3550
refl 22
law 4360
subst 4358 21 3090 4359 4361
subst 4351 4352 34 4357 4362
= 0 4350
+ 184 0
+ 96 28
= 4365 4366
= 3850 3756
all 4368
spec 26 20 237
spec 4369 8 4370
spec 4367 0 4371
subst 4364 22 23 4372 4361
subst 4349 22 34 4363 4373
gen 4374
gen 4375
gen 4376
mp 38 4347 4377
intro 4378
+ 20 16
+ 119 20
= 0 4381
spec 4369 0 4370
spec 3712 8 4383
refl 29
law 4385
subst 4382 29 4380 4384 4386
= 4348 97
refl 23
law 4389
subst 4388 11 16 3460 4390
subst 4349 4380 29 4387 4391
subst 4351 23 29 4392 4372
gen 4393
gen 4394
gen 4395
mp 33 4379 4396
intro 4397
+ 21 147
+ 20 3430
= 4399 4400
imp 24 4401
all 4402
+ 11 1
+ 8 2
= 4404 4405
ind 24
+ 21 1
= 4408 0
= 21 28
= 0 1197
refl 2
law 4412
subst 4411 2 0 963 4413
refl 11
law 4415
subst 4410 0 2 4414 4416
add0 11
law 4418
subst 4409 11 4405 4417 4419
mp 4406 4407 4420
+ 184 9
= 4422 0
s 22
s 4350
= 4425 0
s 23
s 4348
= 4428 0
+ 20 12
+ 96 2534
= 4431 97
= 0 3444
subst 4433 3430 12 4074 3502
refl 4430
law 4435
subst 4432 12 3430 4434 4436
= 0 4431
addS 20 11
law 4439
subst 4438 4430 4427 4440 4436
subst 4429 4430 4400 4437 4441
= 4425 147
refl 4424
law 4444
subst 4443 22 23 237 4445
subst 4426 4427 4400 4442 4446
addS 21 0
law 4448
subst 4423 4424 4400 4447 4449
intro 4450
gen 4451
mp 4403 4421 4452
gen 4453
gen 4454
mp 27 4398 4455
intro 4456
+ 147 8
= 3430 4458
imp 17 4459
all 4460
= 2 5
ind 17
= 0 1191
refl 5
law 4465
subst 4464 5 0 3060 4466
subst 3920 0 5 4467 963
mp 4462 4463 4468
= 2534 0
s 16
+ 9 20
= 0 4472
spec 14 0 237
spec 13 8 4474
refl 4458
law 4476
subst 4473 4458 4471 4475 4477
= 2534 147
refl 12
law 4480
subst 4479 11 16 237 4481
subst 4470 4471 4458 4478 4482
subst 3445 12 4458 4483 4074
intro 4484
gen 4485
mp 4461 4469 4486
gen 4487
mp 19 4457 4488
intro 4489
+ 9 147
s 3430
= 4491 4492
imp 13 4493
all 4494
+ 147 1
= 4496 3076
ind 13
+ 9 1
= 4499 0
subst 3397 0 2 4414 3419
add0 147
law 4502
subst 4500 147 3076 4501 4503
mp 4497 4498 4504
+ 130 9
= 4506 0
s 10
s 3446
= 4509 0
s 12
s 2534
= 4512 147
refl 4511
law 4514
subst 4513 12 3430 4434 4515
= 4509 147
refl 4508
law 4518
subst 4517 10 12 237 4519
subst 4510 4511 4492 4516 4520
addS 9 0
law 4522
subst 4507 4508 4492 4521 4523
intro 4524
gen 4525
mp 4495 4505 4526
gen 4527
mp 15 4490 4528
intro 4529
+ 1 147
= 4531 147
imp 6 4532
all 4533
ind 6
mp 652 4535 969
+ 1 9
= 4537 0
s 5
s 1191
= 4540 147
refl 4539
law 4542
subst 4541 5 0 237 4543
addS 1 0
law 4545
subst 4538 4539 147 4544 4546
intro 4547
gen 4548
mp 4534 4536 4549
mp 7 4530 4550
intro 4551
gen 963
mp 4 4552 4553"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + (Nat.succ 0)) = n0) → ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → ((n2 + (Nat.succ 0)) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = n0)) → False)) → False) → (n2 = n1)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + (Nat.succ 0)) = n0) → ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → ((n2 + (Nat.succ 0)) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = n0))) → (n2 = n1)))))) :=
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
