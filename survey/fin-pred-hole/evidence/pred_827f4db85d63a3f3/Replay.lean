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
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
z
s 11
+ 10 12
v n2
= 13 14
imp 9 15
+ 4 2
= 17 0
imp 18 6
all 19
imp 20 6
= 10 14
imp 21 22
imp 23 6
imp 16 24
imp 25 6
s 14
+ 27 2
= 28 0
imp 29 6
all 30
imp 31 6
= 2 10
imp 32 33
+ 0 2
= 35 14
imp 36 6
all 37
imp 38 6
s 10
= 2 40
imp 39 41
imp 42 6
imp 34 43
imp 44 6
= 14 4
imp 46 6
= 2 14
imp 47 48
imp 45 49
imp 26 50
all 51
all 52
all 53
all 54"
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
s 111
+ 228 0
= 229 96
imp 230 83
all 231
imp 232 83
+ 8 54
= 234 20
imp 233 235
= 97 111
imp 237 83
all 238
imp 239 83
= 8 20
imp 240 241
= 131 111
imp 243 83
all 244
imp 245 83
= 0 8
imp 246 247
= 112 20
imp 249 83
all 250
imp 251 83
= 0 9
imp 252 253
imp 233 83
= 0 20
hyp
imp 246 83
= 20 96
= 112 8
imp 260 83
all 261
imp 262 83
= 11 111
imp 264 83
all 265
imp 266 83
= 96 0
imp 267 268
imp 263 269
spec 173 20 257
spec 270 96 271
s 207
+ 273 0
= 274 8
imp 275 83
all 276
imp 277 83
imp 278 83
= 11 207
imp 280 83
all 281
imp 282 83
imp 279 283
spec 184 96 257
spec 284 20 285
s 210
+ 287 0
= 288 210
imp 289 83
all 290
imp 291 83
spec 143 188 257
+ 96 228
+ 294 0
= 295 210
imp 296 83
all 297
imp 298 83
= 288 294
imp 300 83
all 301
imp 302 83
+ 207 111
s 304
+ 305 0
+ 111 273
= 306 307
imp 308 83
all 309
imp 310 83
+ 307 0
= 312 8
imp 313 83
all 314
imp 315 83
= 306 8
imp 317 83
all 318
imp 319 83
imp 316 320
imp 311 321
s 208
+ 323 0
= 324 20
imp 325 83
all 326
imp 327 83
= 324 8
imp 329 83
all 330
imp 331 83
imp 92 332
imp 328 333
all 334
s 96
+ 20 336
s 188
spec 109 338 257
spec 335 337 339
spec 322 188 340
+ 338 1
= 342 337
spec 301 1 257
+ 287 1
= 345 0
* 1 8
* 54 20
* 54 96
+ 349 54
+ 348 350
+ 347 351
+ 51 352
= 0 294
= 294 0
* 1 96
+ 356 1
+ 348 357
+ 347 358
+ 51 359
+ 199 350
+ 347 361
+ 51 362
+ 360 363
+ 359 362
= 365 352
+ 1 1
= 367 1
* 1 111
+ 369 1
+ 349 370
+ 199 371
* 54 111
+ 373 54
+ 356 374
+ 199 375
+ 372 376
+ 349 374
+ 199 378
= 377 379
+ 51 372
+ 51 376
+ 381 382
+ 51 379
= 383 384
imp 380 385
imp 368 386
* 1 207
+ 388 1
+ 373 389
+ 356 390
* 54 207
+ 392 54
+ 369 393
+ 356 394
+ 391 395
= 396 8
+ 51 391
+ 51 395
+ 398 399
+ 51 8
= 400 401
imp 397 402
imp 368 403
all 404
= 367 20
* 1 206
+ 407 1
+ 392 408
+ 369 409
* 54 206
+ 411 54
+ 388 412
+ 369 413
+ 410 414
= 415 8
+ 51 410
+ 51 414
+ 417 418
= 419 217
imp 416 420
imp 406 421
all 422
all 423
v n7
* 1 425
+ 426 1
+ 411 427
+ 388 428
+ 429 96
= 430 8
+ 51 429
+ 51 96
+ 432 433
= 434 217
imp 431 435
imp 406 436
all 437
all 438
all 439
+ 51 111
+ 441 433
= 442 217
imp 211 443
imp 406 444
all 445
all 446
all 447
all 448
+ 1 207
= 450 20
+ 441 215
= 452 217
imp 211 453
imp 451 454
all 455
all 456
all 457
all 458
all 459
spec 226 1 257
spec 460 1 461
spec 449 359 462
spec 440 362 463
spec 424 1 464
spec 405 352 465
spec 387 0 466
spec 3 1 257
mp 368 467 468
+ 358 361
= 470 351
+ 371 375
= 472 378
+ 51 371
+ 51 375
+ 474 475
+ 51 378
= 476 477
imp 473 478
imp 368 479
+ 390 394
= 481 8
+ 51 390
+ 51 394
+ 483 484
= 485 401
imp 482 486
imp 368 487
all 488
+ 409 413
= 490 8
+ 51 409
+ 51 413
+ 492 493
= 494 217
imp 491 495
imp 406 496
all 497
all 498
+ 428 96
= 500 8
+ 51 428
+ 502 433
= 503 217
imp 501 504
imp 406 505
all 506
all 507
all 508
spec 449 358 462
spec 509 361 510
spec 499 1 511
spec 489 351 512
spec 480 8 513
mp 368 514 468
+ 357 350
= 516 350
+ 54 1
= 518 54
+ 370 374
= 520 374
+ 55 370
+ 51 374
+ 522 523
+ 55 374
= 524 525
imp 521 526
imp 519 527
+ 389 393
= 529 8
+ 55 389
+ 51 393
+ 531 532
+ 55 8
= 533 534
imp 530 535
imp 519 536
all 537
= 518 20
+ 408 412
= 540 8
+ 55 408
+ 51 412
+ 542 543
= 544 217
imp 541 545
imp 539 546
all 547
all 548
+ 427 96
= 550 8
+ 55 427
+ 552 433
= 553 217
imp 551 554
imp 539 555
all 556
all 557
all 558
+ 55 111
+ 560 433
= 561 217
imp 211 562
imp 539 563
all 564
all 565
all 566
all 567
+ 54 207
= 569 20
+ 560 215
= 571 217
imp 211 572
imp 570 573
all 574
all 575
all 576
all 577
all 578
spec 226 54 257
spec 579 1 580
spec 568 357 581
spec 559 350 582
spec 549 54 583
spec 538 350 584
spec 528 20 585
spec 3 54 257
mp 519 586 587
+ 1 54
= 589 54
+ 51 1
+ 55 54
+ 591 592
= 593 592
imp 590 594
imp 590 595
= 589 8
= 593 534
imp 597 598
imp 590 599
all 600
= 589 20
= 593 217
imp 597 603
imp 602 604
all 605
all 606
+ 1 96
= 608 8
+ 55 96
+ 591 610
= 611 217
imp 609 612
imp 602 613
all 614
all 615
all 616
+ 441 610
= 618 217
imp 211 619
imp 602 620
all 621
all 622
all 623
all 624
spec 460 54 461
spec 625 1 626
spec 617 54 627
spec 607 54 628
spec 601 54 629
spec 596 96 630
spec 6 54 257
mp 590 631 632
mp 590 633 632
mp 517 588 634
mp 471 515 635
mp 366 469 636
= 336 363
= 20 360
+ 347 372
= 96 640
= 228 0
+ 640 0
= 294 643
imp 642 644
imp 641 645
= 111 8
= 273 0
= 307 11
imp 648 649
imp 647 650
all 651
= 207 8
+ 207 20
= 654 11
imp 187 655
imp 653 656
all 657
all 658
spec 194 20 257
spec 659 336 660
spec 652 360 661
spec 646 363 662
= 0 640
= 640 0
+ 1 20
spec 6 20 257
+ 1 359
+ 1 372
= 669 5
= 372 0
+ 1 358
+ 1 371
= 673 5
= 371 0
+ 20 1
add0 20
law 677
+ 20 357
+ 96 370
= 680 97
= 370 0
add0 1
law 683
= 370 2
spec 52 96 257
refl 357
law 687
subst 685 356 1 686 688
subst 682 367 1 684 689
refl 679
law 691
subst 681 357 1 690 692
+ 0 370
= 371 694
spec 56 20 257
refl 358
law 697
subst 695 348 20 696 698
subst 675 679 676 693 699
subst 675 676 20 678 700
refl 672
law 702
subst 674 358 20 701 703
+ 0 371
= 372 705
spec 52 8 257
refl 359
law 708
subst 706 347 1 707 709
subst 671 672 666 704 710
subst 671 666 20 667 711
refl 668
law 713
subst 670 359 20 712 714
+ 0 372
= 640 716
spec 52 0 257
refl 360
law 719
subst 717 51 1 718 720
subst 665 668 666 715 721
subst 665 666 20 667 722
subst 664 360 20 723 720
mp 639 663 724
+ 54 96
+ 54 111
= 727 0
+ 356 54
+ 199 729
+ 347 730
+ 51 731
+ 349 1
+ 199 733
+ 347 734
+ 51 735
+ 732 736
+ 731 735
= 738 362
+ 369 54
+ 356 740
+ 199 741
+ 373 1
+ 356 743
+ 199 744
+ 742 745
= 746 376
+ 51 742
+ 51 745
+ 748 749
= 750 382
imp 747 751
imp 368 752
+ 388 54
+ 369 754
+ 356 755
+ 392 1
+ 369 757
+ 356 758
+ 756 759
= 760 8
+ 51 756
+ 51 759
+ 762 763
= 764 401
imp 761 765
imp 368 766
all 767
+ 407 54
+ 388 769
+ 369 770
+ 411 1
+ 388 772
+ 369 773
+ 771 774
= 775 8
+ 51 771
+ 51 774
+ 777 778
= 779 217
imp 776 780
imp 406 781
all 782
all 783
+ 426 54
+ 407 785
+ 388 786
+ 787 96
= 788 8
+ 51 787
+ 790 433
= 791 217
imp 789 792
imp 406 793
all 794
all 795
all 796
spec 449 731 462
spec 797 735 798
spec 784 1 799
spec 768 362 800
spec 753 0 801
mp 368 802 468
+ 730 734
= 804 361
+ 741 744
= 806 375
+ 51 741
+ 51 744
+ 808 809
= 810 475
imp 807 811
imp 368 812
+ 755 758
= 814 8
+ 51 755
+ 51 758
+ 816 817
= 818 401
imp 815 819
imp 368 820
all 821
+ 770 773
= 823 8
+ 51 770
+ 51 773
+ 825 826
= 827 217
imp 824 828
imp 406 829
all 830
all 831
+ 786 96
= 833 8
+ 51 786
+ 835 433
= 836 217
imp 834 837
imp 406 838
all 839
all 840
all 841
spec 449 730 462
spec 842 734 843
spec 832 1 844
spec 822 361 845
spec 813 8 846
mp 368 847 468
+ 729 733
= 849 350
+ 740 743
= 851 374
+ 51 740
+ 51 743
+ 853 854
= 855 523
imp 852 856
imp 368 857
+ 754 757
= 859 8
+ 51 754
+ 51 757
+ 861 862
= 863 401
imp 860 864
imp 368 865
all 866
+ 769 772
= 868 8
+ 51 769
+ 51 772
+ 870 871
= 872 217
imp 869 873
imp 406 874
all 875
all 876
+ 785 96
= 878 8
+ 51 785
+ 880 433
= 881 217
imp 879 882
imp 406 883
all 884
all 885
all 886
spec 449 729 462
spec 887 733 888
spec 877 1 889
spec 867 350 890
spec 858 20 891
mp 368 892 468
+ 51 54
+ 55 1
+ 894 895
= 896 592
imp 519 897
imp 590 898
= 518 8
= 896 534
imp 900 901
imp 590 902
all 903
= 896 217
imp 900 905
imp 602 906
all 907
all 908
= 726 8
+ 894 610
= 911 217
imp 910 912
imp 602 913
all 914
all 915
all 916
spec 625 54 626
spec 917 1 918
spec 909 54 919
spec 904 54 920
spec 899 96 921
mp 590 922 632
mp 519 923 587
mp 850 893 924
mp 805 848 925
mp 739 803 926
= 96 736
= 54 732
+ 347 742
= 54 930
= 111 0
+ 930 0
= 727 933
imp 932 934
imp 931 935
= 54 8
= 207 0
= 569 11
imp 938 939
imp 937 940
all 941
+ 54 20
= 943 11
imp 187 944
imp 937 945
all 946
all 947
spec 194 54 257
spec 948 96 949
spec 942 732 950
spec 936 736 951
= 54 731
= 54 0
+ 347 0
= 54 955
imp 954 956
spec 204 0 257
spec 203 54 958
spec 957 731 959
= 54 730
= 54 200
imp 954 962
+ 356 0
= 8 964
imp 88 965
all 966
spec 204 8 257
spec 967 54 968
spec 963 730 969
= 54 729
= 54 964
imp 954 972
+ 369 0
= 8 974
imp 88 975
all 976
spec 204 20 257
spec 977 54 978
spec 973 729 979
= 54 54
= 54 974
imp 954 982
+ 388 0
= 8 984
imp 88 985
all 986
spec 204 96 257
spec 987 54 988
spec 983 54 989
refl 54
law 991
mp 981 990 992
mp 971 980 993
mp 961 970 994
mp 953 960 995
mp 929 952 996
+ 347 745
= 0 998
= 998 0
spec 6 96 257
+ 1 735
+ 1 745
= 1003 5
= 745 0
+ 1 734
+ 1 744
= 1007 5
= 744 0
+ 1 733
+ 1 743
= 1011 5
= 743 0
+ 96 1
add0 96
law 1015
= 743 2
spec 56 96 257
refl 733
law 1019
subst 1017 349 96 1018 1020
subst 1013 1014 96 1016 1021
refl 1010
law 1023
subst 1012 733 96 1022 1024
+ 0 743
= 744 1026
spec 52 20 257
refl 734
law 1029
subst 1027 199 1 1028 1030
subst 1009 1010 608 1025 1031
subst 1009 608 96 1001 1032
refl 1006
law 1034
subst 1008 734 96 1033 1035
+ 0 744
= 745 1037
refl 735
law 1039
subst 1038 347 1 707 1040
subst 1005 1006 608 1036 1041
subst 1005 608 96 1001 1042
refl 1002
law 1044
subst 1004 735 96 1043 1045
+ 0 745
= 998 1047
refl 736
law 1049
subst 1048 51 1 718 1050
subst 1000 1002 608 1046 1051
subst 1000 608 96 1001 1052
subst 999 736 96 1053 1050
mp 928 997 1054
subst 728 737 363 927 1055
spec 197 96 257
subst 642 726 363 1056 1057
mp 638 725 1058
subst 355 364 353 637 1059
refl 337
law 1061
subst 354 337 353 1060 1062
+ 199 357
+ 347 1064
+ 51 1065
+ 353 1066
+ 352 1065
= 1068 352
+ 356 370
+ 199 1070
+ 379 1071
= 1072 379
+ 51 1071
+ 384 1074
= 1075 384
imp 1073 1076
imp 368 1077
+ 373 393
+ 356 1079
+ 369 389
+ 356 1081
+ 1080 1082
= 1083 8
+ 51 1080
+ 51 1082
+ 1085 1086
= 1087 401
imp 1084 1088
imp 368 1089
all 1090
+ 392 412
+ 369 1092
+ 388 408
+ 369 1094
+ 1093 1095
= 1096 8
+ 51 1093
+ 51 1095
+ 1098 1099
= 1100 217
imp 1097 1101
imp 406 1102
all 1103
all 1104
* 54 425
+ 1106 54
+ 411 1107
+ 388 1108
+ 1109 96
= 1110 8
+ 51 1109
+ 1112 433
= 1113 217
imp 1111 1114
imp 406 1115
all 1116
all 1117
all 1118
spec 449 352 462
spec 1119 1065 1120
spec 1105 1 1121
spec 1091 352 1122
spec 1078 0 1123
mp 368 1124 468
+ 351 1064
= 1126 351
+ 378 1070
= 1128 378
+ 51 1070
+ 477 1130
= 1131 477
imp 1129 1132
imp 368 1133
+ 1079 1081
= 1135 8
+ 51 1079
+ 51 1081
+ 1137 1138
= 1139 401
imp 1136 1140
imp 368 1141
all 1142
+ 1092 1094
= 1144 8
+ 51 1092
+ 51 1094
+ 1146 1147
= 1148 217
imp 1145 1149
imp 406 1150
all 1151
all 1152
+ 1108 96
= 1154 8
+ 51 1108
+ 1156 433
= 1157 217
imp 1155 1158
imp 406 1159
all 1160
all 1161
all 1162
spec 449 351 462
spec 1163 1064 1164
spec 1153 1 1165
spec 1143 351 1166
spec 1134 8 1167
mp 368 1168 468
+ 350 357
= 1170 350
+ 374 370
= 1172 374
+ 51 370
+ 525 1174
= 1175 525
imp 1173 1176
imp 519 1177
+ 393 389
= 1179 8
+ 55 393
+ 51 389
+ 1181 1182
= 1183 534
imp 1180 1184
imp 519 1185
all 1186
+ 412 408
= 1188 8
+ 55 412
+ 51 408
+ 1190 1191
= 1192 217
imp 1189 1193
imp 539 1194
all 1195
all 1196
+ 1107 96
= 1198 8
+ 55 1107
+ 1200 433
= 1201 217
imp 1199 1202
imp 539 1203
all 1204
all 1205
all 1206
spec 568 350 581
spec 1207 357 1208
spec 1197 54 1209
spec 1187 350 1210
spec 1178 20 1211
mp 519 1212 587
+ 592 591
= 1214 592
imp 519 1215
imp 519 1216
= 1214 534
imp 900 1218
imp 519 1219
all 1220
= 1214 217
imp 900 1222
imp 539 1223
all 1224
all 1225
+ 592 433
= 1227 217
imp 910 1228
imp 539 1229
all 1230
all 1231
all 1232
spec 568 54 581
spec 1233 1 1234
spec 1226 54 1235
spec 1221 54 1236
spec 1217 96 1237
mp 519 1238 587
mp 519 1239 587
mp 1171 1213 1240
mp 1127 1169 1241
mp 1069 1125 1242
= 1 1066
= 338 353
+ 347 379
= 287 1246
= 1 0
+ 1246 0
= 345 1249
imp 1248 1250
imp 1247 1251
= 305 8
+ 305 1
= 1254 11
imp 1248 1255
imp 1253 1256
all 1257
= 323 8
+ 323 20
= 1260 11
imp 187 1261
imp 1259 1262
all 1263
all 1264
spec 194 338 257
spec 1265 1 1266
spec 1258 353 1267
spec 1252 1066 1268
= 287 0
+ 54 188
+ 54 210
= 1272 0
+ 348 733
+ 347 1274
+ 51 1275
+ 732 1276
+ 731 1275
= 1278 352
+ 349 743
+ 199 1280
+ 742 1281
= 1282 379
+ 51 1281
+ 748 1284
= 1285 384
imp 1283 1286
imp 368 1287
+ 373 757
+ 356 1289
+ 756 1290
= 1291 8
+ 51 1290
+ 762 1293
= 1294 401
imp 1292 1295
imp 368 1296
all 1297
+ 392 772
+ 369 1299
+ 771 1300
= 1301 8
+ 51 1300
+ 777 1303
= 1304 217
imp 1302 1305
imp 406 1306
all 1307
all 1308
spec 797 1275 798
spec 1309 1 1310
spec 1298 352 1311
spec 1288 0 1312
mp 368 1313 468
+ 730 1274
= 1315 351
+ 741 1280
= 1317 378
+ 51 1280
+ 808 1319
= 1320 477
imp 1318 1321
imp 368 1322
+ 755 1289
= 1324 8
+ 51 1289
+ 816 1326
= 1327 401
imp 1325 1328
imp 368 1329
all 1330
+ 770 1299
= 1332 8
+ 51 1299
+ 825 1334
= 1335 217
imp 1333 1336
imp 406 1337
all 1338
all 1339
spec 842 1274 843
spec 1340 1 1341
spec 1331 351 1342
spec 1323 8 1343
mp 368 1344 468
+ 55 743
+ 853 1346
= 1347 525
imp 852 1348
imp 590 1349
+ 55 757
+ 861 1351
= 1352 534
imp 860 1353
imp 590 1354
all 1355
+ 55 772
+ 870 1357
= 1358 217
imp 869 1359
imp 602 1360
all 1361
all 1362
+ 880 610
= 1364 217
imp 879 1365
imp 602 1366
all 1367
all 1368
all 1369
spec 625 729 626
spec 1370 733 1371
spec 1363 54 1372
spec 1356 350 1373
spec 1350 20 1374
mp 590 1375 632
mp 850 1376 924
mp 1316 1345 1377
mp 1279 1314 1378
= 188 1276
= 210 0
= 1272 933
imp 1381 1382
imp 931 1383
= 304 0
+ 54 304
= 1386 11
imp 1385 1387
imp 937 1388
all 1389
spec 948 188 949
spec 1390 732 1391
spec 1384 1276 1392
mp 929 1393 996
+ 736 360
+ 735 359
= 1396 1275
+ 745 372
= 1398 1281
+ 749 381
= 1400 1284
imp 1399 1401
imp 368 1402
+ 759 391
= 1404 8
+ 763 398
= 1406 401
imp 1405 1407
imp 368 1408
all 1409
+ 774 410
= 1411 8
+ 778 417
= 1413 217
imp 1412 1414
imp 406 1415
all 1416
all 1417
+ 1106 1
+ 407 1419
+ 388 1420
+ 1421 96
= 1422 8
+ 51 1421
+ 1424 433
= 1425 217
imp 1423 1426
imp 406 1427
all 1428
all 1429
all 1430
spec 449 735 462
spec 1431 359 1432
spec 1418 1 1433
spec 1410 1275 1434
spec 1403 0 1435
mp 368 1436 468
+ 734 358
= 1438 1274
+ 744 371
= 1440 1280
+ 809 474
= 1442 1319
imp 1441 1443
imp 368 1444
+ 758 390
= 1446 8
+ 817 483
= 1448 401
imp 1447 1449
imp 368 1450
all 1451
+ 773 409
= 1453 8
+ 826 492
= 1455 217
imp 1454 1456
imp 406 1457
all 1458
all 1459
+ 1420 96
= 1461 8
+ 51 1420
+ 1463 433
= 1464 217
imp 1462 1465
imp 406 1466
all 1467
all 1468
all 1469
spec 449 734 462
spec 1470 358 1471
spec 1460 1 1472
spec 1452 1274 1473
spec 1445 8 1474
mp 368 1475 468
+ 733 357
= 1477 733
+ 743 370
= 1479 743
+ 854 522
= 1481 1346
imp 1480 1482
imp 590 1483
+ 757 389
= 1485 8
+ 862 531
= 1487 534
imp 1486 1488
imp 590 1489
all 1490
+ 772 408
= 1492 8
+ 871 542
= 1494 217
imp 1493 1495
imp 602 1496
all 1497
all 1498
+ 1419 96
= 1500 8
+ 51 1419
+ 1502 610
= 1503 217
imp 1501 1504
imp 602 1505
all 1506
all 1507
all 1508
spec 625 733 626
spec 1509 357 1510
spec 1499 54 1511
spec 1491 733 1512
spec 1484 20 1513
mp 590 1514 632
+ 895 591
= 1516 895
imp 368 1517
imp 519 1518
= 367 8
= 1516 534
imp 1520 1521
imp 519 1522
all 1523
= 1516 217
imp 1520 1525
imp 539 1526
all 1527
all 1528
+ 895 433
= 1530 217
imp 609 1531
imp 539 1532
all 1533
all 1534
all 1535
spec 568 1 581
spec 1536 1 1537
spec 1529 54 1538
spec 1524 1 1539
spec 1519 96 1540
mp 519 1541 587
mp 368 1542 468
mp 1478 1515 1543
mp 1439 1476 1544
mp 1397 1437 1545
= 111 998
+ 998 0
= 210 1548
imp 268 1549
imp 1547 1550
= 304 11
imp 932 1552
imp 653 1553
all 1554
= 206 8
+ 206 20
= 1557 11
imp 187 1558
imp 1556 1559
all 1560
all 1561
spec 194 96 257
spec 1562 20 1563
spec 1555 736 1564
spec 1551 360 1565
mp 928 1566 1054
mp 639 1567 724
subst 1381 1395 1276 1546 1568
mp 1380 1394 1569
subst 1273 1277 353 1379 1570
spec 197 188 257
subst 1270 1271 353 1571 1572
mp 1245 1269 1573
= 1 1065
= 1 955
imp 1248 1576
spec 203 1 958
spec 1577 1065 1578
= 1 1064
= 1 200
imp 1248 1581
spec 967 1 968
spec 1582 1064 1583
= 1 357
= 1 964
imp 1248 1586
spec 977 1 978
spec 1587 357 1588
= 1 1
= 1 974
imp 1248 1591
spec 987 1 988
spec 1592 1 1593
refl 1
law 1595
mp 1590 1594 1596
mp 1585 1589 1597
mp 1580 1584 1598
mp 1575 1579 1599
mp 1244 1574 1600
subst 346 1067 353 1243 1601
subst 346 353 337 1063 1602
mp 343 344 1603
intro 1604
mp 303 341 1605
= 112 207
imp 1607 83
all 1608
imp 1609 83
+ 207 8
= 312 1611
imp 1612 83
all 1613
imp 1614 83
imp 278 1615
imp 1610 1616
+ 207 0
= 1618 206
imp 1619 83
all 1620
imp 1621 83
+ 654 0
+ 206 8
= 1623 1624
imp 1625 83
all 1626
imp 1627 83
imp 92 1628
imp 1622 1629
all 1630
+ 206 0
= 1632 96
imp 1633 83
all 1634
imp 1635 83
+ 1557 0
= 1637 119
imp 1638 83
all 1639
imp 1640 83
imp 92 1641
imp 1636 1642
all 1643
all 1644
spec 128 20 257
spec 1645 96 1646
spec 1631 336 1647
spec 1617 20 1648
mp 240 1649 257
mp 233 1650 257
mp 299 1606 1651
mp 292 293 1652
intro 1653
mp 255 286 1654
mp 240 272 1655
+ 336 0
= 1657 111
imp 1658 83
all 1659
imp 1660 83
imp 1661 83
= 229 8
imp 1663 83
all 1664
imp 1665 83
imp 1666 83
imp 1667 267
spec 184 20 257
spec 1668 96 1669
+ 188 111
s 1671
+ 1672 0
= 1673 1671
imp 1674 83
all 1675
imp 1676 83
+ 21 96
spec 143 1678 257
+ 20 111
+ 1680 336
+ 1681 0
= 1682 1671
imp 1683 83
all 1684
imp 1685 83
= 1673 1681
imp 1687 83
all 1688
imp 1689 83
+ 210 207
s 1691
+ 1692 0
+ 96 207
+ 1694 228
= 1693 1695
imp 1696 83
all 1697
imp 1698 83
+ 1695 0
= 1700 8
imp 1701 83
all 1702
imp 1703 83
= 1693 8
imp 1705 83
all 1706
imp 1707 83
imp 1704 1708
imp 1699 1709
+ 304 206
s 1711
+ 1712 0
= 1713 20
imp 1714 83
all 1715
imp 1716 83
= 1713 8
imp 1718 83
all 1719
imp 1720 83
imp 92 1721
imp 1717 1722
all 1723
+ 8 96
+ 1725 130
s 1678
spec 109 1727 257
spec 1724 1726 1728
spec 1710 1678 1729
+ 1727 1
= 1731 1726
spec 1688 1 257
+ 1672 1
= 1734 0
* 54 8
+ 1736 351
+ 51 1737
= 0 1681
= 1681 0
+ 1736 734
+ 51 1741
+ 348 729
+ 347 1743
+ 51 1744
+ 1742 1745
+ 1741 1744
= 1747 1737
+ 348 744
+ 349 740
+ 199 1750
+ 1749 1751
+ 348 378
= 1752 1753
+ 51 1749
+ 51 1751
+ 1755 1756
+ 51 1753
= 1757 1758
imp 1754 1759
imp 368 1760
+ 349 758
+ 373 754
+ 356 1763
+ 1762 1764
= 1765 8
+ 51 1762
+ 51 1764
+ 1767 1768
= 1769 401
imp 1766 1770
imp 368 1771
all 1772
+ 373 773
+ 392 769
+ 369 1775
+ 1774 1776
= 1777 8
+ 51 1774
+ 51 1776
+ 1779 1780
= 1781 217
imp 1778 1782
imp 406 1783
all 1784
all 1785
+ 392 1420
+ 1787 96
= 1788 8
+ 51 1787
+ 1790 433
= 1791 217
imp 1789 1792
imp 406 1793
all 1794
all 1795
all 1796
spec 449 1741 462
spec 1797 1744 1798
spec 1786 1 1799
spec 1773 1737 1800
spec 1761 0 1801
mp 368 1802 468
+ 734 1743
= 1804 351
+ 744 1750
= 1806 378
+ 55 744
+ 51 1750
+ 1808 1809
+ 55 378
= 1810 1811
imp 1807 1812
imp 519 1813
+ 758 1763
= 1815 8
+ 55 758
+ 51 1763
+ 1817 1818
= 1819 534
imp 1816 1820
imp 519 1821
all 1822
+ 773 1775
= 1824 8
+ 55 773
+ 51 1775
+ 1826 1827
= 1828 217
imp 1825 1829
imp 539 1830
all 1831
all 1832
+ 55 1420
+ 1834 433
= 1835 217
imp 1462 1836
imp 539 1837
all 1838
all 1839
all 1840
spec 568 734 581
spec 1841 1743 1842
spec 1833 54 1843
spec 1823 351 1844
spec 1814 8 1845
mp 519 1846 587
+ 733 729
= 1848 350
+ 743 740
= 1850 374
+ 55 740
+ 854 1852
= 1853 525
imp 1851 1854
imp 590 1855
+ 757 754
= 1857 8
+ 55 754
+ 862 1859
= 1860 534
imp 1858 1861
imp 590 1862
all 1863
+ 772 769
= 1865 8
+ 55 769
+ 871 1867
= 1868 217
imp 1866 1869
imp 602 1870
all 1871
all 1872
spec 1509 729 1510
spec 1873 54 1874
spec 1864 350 1875
spec 1856 20 1876
mp 590 1877 632
+ 895 894
= 1879 592
imp 590 1880
imp 519 1881
= 1879 534
imp 597 1883
imp 519 1884
all 1885
= 1879 217
imp 597 1887
imp 539 1888
all 1889
all 1890
spec 1536 54 1537
spec 1891 54 1892
spec 1886 54 1893
spec 1882 96 1894
mp 519 1895 587
mp 590 1896 632
mp 1849 1878 1897
mp 1805 1847 1898
mp 1748 1803 1899
= 130 1745
= 1725 1742
+ 347 1749
= 1680 1903
= 336 0
+ 1903 0
= 1681 1906
imp 1905 1907
imp 1904 1908
= 1694 8
= 1695 11
imp 642 1911
imp 1910 1912
all 1913
+ 111 206
= 1915 8
+ 1915 20
= 1917 11
imp 187 1918
imp 1916 1919
all 1920
all 1921
spec 194 1725 257
spec 1922 130 1923
spec 1914 1742 1924
spec 1909 1745 1925
= 1680 0
+ 1736 1064
+ 51 1928
+ 1929 736
+ 1928 735
= 1931 1741
+ 348 1070
+ 1933 745
= 1934 1749
+ 51 1933
+ 1936 749
= 1937 1755
imp 1935 1938
imp 368 1939
+ 349 1081
+ 1941 759
= 1942 8
+ 51 1941
+ 1944 763
= 1945 401
imp 1943 1946
imp 368 1947
all 1948
+ 373 1094
+ 1950 774
= 1951 8
+ 51 1950
+ 1953 778
= 1954 217
imp 1952 1955
imp 406 1956
all 1957
all 1958
+ 407 427
+ 392 1960
+ 1961 96
= 1962 8
+ 51 1961
+ 1964 433
= 1965 217
imp 1963 1966
imp 406 1967
all 1968
all 1969
all 1970
spec 449 1928 462
spec 1971 735 1972
spec 1959 1 1973
spec 1949 1741 1974
spec 1940 0 1975
mp 368 1976 468
+ 1064 734
= 1978 734
+ 1070 744
= 1980 744
+ 55 1070
+ 1982 809
= 1983 1808
imp 1981 1984
imp 519 1985
+ 1081 758
= 1987 8
+ 55 1081
+ 1989 817
= 1990 534
imp 1988 1991
imp 519 1992
all 1993
+ 1094 773
= 1995 8
+ 55 1094
+ 1997 826
= 1998 217
imp 1996 1999
imp 539 2000
all 2001
all 2002
+ 1960 96
= 2004 8
+ 55 1960
+ 2006 433
= 2007 217
imp 2005 2008
imp 539 2009
all 2010
all 2011
all 2012
spec 568 1064 581
spec 2013 734 2014
spec 2003 54 2015
spec 1994 734 2016
spec 1986 8 2017
mp 519 2018 587
+ 357 733
= 2020 733
+ 370 743
= 2022 743
+ 1174 854
= 2024 854
imp 2023 2025
imp 368 2026
+ 389 757
= 2028 8
+ 1182 862
= 2030 401
imp 2029 2031
imp 368 2032
all 2033
+ 408 772
= 2035 8
+ 1191 871
= 2037 217
imp 2036 2038
imp 406 2039
all 2040
all 2041
+ 51 427
+ 2043 433
= 2044 217
imp 551 2045
imp 406 2046
all 2047
all 2048
all 2049
spec 449 357 462
spec 2050 733 2051
spec 2042 1 2052
spec 2034 733 2053
spec 2027 20 2054
mp 368 2055 468
+ 591 895
= 2057 895
imp 368 2058
imp 590 2059
= 2057 534
imp 1520 2061
imp 590 2062
all 2063
= 2057 217
imp 1520 2065
imp 602 2066
all 2067
all 2068
spec 617 1 627
spec 2069 54 2070
spec 2064 1 2071
spec 2060 96 2072
mp 590 2073 632
mp 368 2074 468
mp 2021 2056 2075
mp 1979 2019 2076
mp 1932 1977 2077
= 8 1929
+ 347 1933
= 20 2080
+ 2080 0
= 1680 2082
imp 932 2083
imp 2081 2084
= 1694 11
imp 938 2086
imp 186 2087
all 2088
= 117 11
imp 187 2090
imp 647 2091
all 2092
all 2093
spec 194 8 257
spec 2094 96 2095
spec 2089 1929 2096
spec 2085 736 2097
= 0 2080
= 2080 0
+ 1 8
spec 6 8 257
+ 1 1928
+ 1 1933
= 2104 5
= 1933 0
+ 8 1
add0 8
law 2108
+ 8 1064
+ 20 1070
= 2111 28
= 1070 0
+ 1 357
+ 1 370
= 2115 5
refl 2114
law 2117
subst 2116 357 1 690 2118
= 1070 694
refl 1064
law 2121
subst 2120 199 1 1028 2122
subst 2113 2114 367 2119 2123
subst 2113 367 1 684 2124
refl 2110
law 2126
subst 2112 1064 1 2125 2127
+ 0 1070
= 1933 2129
spec 56 8 257
refl 1928
law 2132
subst 2130 1736 8 2131 2133
subst 2106 2110 2107 2128 2134
subst 2106 2107 8 2109 2135
refl 2103
law 2137
subst 2105 1928 8 2136 2138
+ 0 1933
= 2080 2140
refl 1929
law 2142
subst 2141 51 1 718 2143
subst 2100 2103 2101 2139 2144
subst 2100 2101 8 2102 2145
subst 2099 1929 8 2146 2143
mp 2079 2098 2147
mp 928 2148 1054
subst 1927 1930 1742 2078 2149
mp 1902 1926 2150
= 726 0
+ 732 360
+ 731 359
= 2154 1744
+ 742 372
= 2156 1751
+ 748 381
= 2158 1756
imp 2157 2159
imp 368 2160
+ 756 391
= 2162 8
+ 762 398
= 2164 401
imp 2163 2165
imp 368 2166
all 2167
+ 771 410
= 2169 8
+ 777 417
= 2171 217
imp 2170 2172
imp 406 2173
all 2174
all 2175
spec 797 359 798
spec 2176 1 2177
spec 2168 1744 2178
spec 2161 0 2179
mp 368 2180 468
+ 730 358
= 2182 1743
+ 741 371
= 2184 1750
+ 808 474
= 2186 1809
imp 2185 2187
imp 368 2188
+ 755 390
= 2190 8
+ 816 483
= 2192 401
imp 2191 2193
imp 368 2194
all 2195
+ 770 409
= 2197 8
+ 825 492
= 2199 217
imp 2198 2200
imp 406 2201
all 2202
all 2203
spec 842 358 843
spec 2204 1 2205
spec 2196 1743 2206
spec 2189 8 2207
mp 368 2208 468
+ 729 357
= 2210 729
+ 740 370
= 2212 740
+ 853 522
= 2214 1852
imp 2213 2215
imp 590 2216
+ 754 389
= 2218 8
+ 861 531
= 2220 534
imp 2219 2221
imp 590 2222
all 2223
+ 769 408
= 2225 8
+ 870 542
= 2227 217
imp 2226 2228
imp 602 2229
all 2230
all 2231
spec 1370 357 1371
spec 2232 54 2233
spec 2224 729 2234
spec 2217 20 2235
mp 590 2236 632
+ 894 591
= 2238 894
imp 519 2239
imp 368 2240
= 2238 401
imp 900 2242
imp 368 2243
all 2244
= 2238 217
imp 900 2246
imp 406 2247
all 2248
all 2249
+ 894 433
= 2251 217
imp 910 2252
imp 406 2253
all 2254
all 2255
all 2256
spec 449 54 462
spec 2257 1 2258
spec 2250 1 2259
spec 2245 54 2260
spec 2241 96 2261
mp 368 2262 468
mp 519 2263 587
mp 2211 2237 2264
mp 2183 2209 2265
mp 2155 2181 2266
= 726 933
imp 268 2268
imp 931 2269
= 727 11
imp 932 2271
imp 937 2272
all 2273
spec 948 20 949
spec 2274 732 2275
spec 2270 360 2276
mp 929 2277 996
mp 639 2278 724
subst 2152 2153 1745 2267 2279
spec 197 20 257
subst 1905 943 1745 2280 2281
mp 1901 2151 2282
subst 1740 1746 1738 1900 2283
refl 1726
law 2285
subst 1739 1726 1738 2284 2286
+ 1738 1066
+ 1737 1065
= 2289 1737
+ 1753 1071
= 2291 1753
+ 1758 1074
= 2293 1758
imp 2292 2294
imp 368 2295
+ 349 1079
+ 2297 1082
= 2298 8
+ 51 2297
+ 2300 1086
= 2301 401
imp 2299 2302
imp 368 2303
all 2304
+ 373 1092
+ 2306 1095
= 2307 8
+ 51 2306
+ 2309 1099
= 2310 217
imp 2308 2311
imp 406 2312
all 2313
all 2314
+ 392 1108
+ 2316 96
= 2317 8
+ 51 2316
+ 2319 433
= 2320 217
imp 2318 2321
imp 406 2322
all 2323
all 2324
all 2325
spec 449 1737 462
spec 2326 1065 2327
spec 2315 1 2328
spec 2305 1737 2329
spec 2296 0 2330
mp 368 2331 468
+ 1811 1130
= 2333 1811
imp 1129 2334
imp 519 2335
+ 55 1079
+ 2337 1138
= 2338 534
imp 1136 2339
imp 519 2340
all 2341
+ 55 1092
+ 2343 1147
= 2344 217
imp 1145 2345
imp 539 2346
all 2347
all 2348
+ 55 1108
+ 2350 433
= 2351 217
imp 1155 2352
imp 539 2353
all 2354
all 2355
all 2356
spec 568 351 581
spec 2357 1064 2358
spec 2349 54 2359
spec 2342 351 2360
spec 2336 8 2361
mp 519 2362 587
mp 1127 2363 1241
mp 2290 2332 2364
= 1727 1738
+ 347 1753
= 1672 2367
+ 2367 0
= 1734 2369
imp 1248 2370
imp 2368 2371
= 1692 8
+ 1692 1
= 2374 11
imp 1248 2375
imp 2373 2376
all 2377
= 1712 8
+ 1712 20
= 2380 11
imp 187 2381
imp 2379 2382
all 2383
all 2384
spec 194 1727 257
spec 2385 1 2386
spec 2378 1738 2387
spec 2372 1066 2388
= 1672 0
+ 54 1678
+ 54 1671
= 2392 0
+ 1736 1274
+ 51 2394
+ 732 2395
+ 731 2394
= 2397 1737
+ 348 1280
+ 742 2399
= 2400 1753
+ 51 2399
+ 748 2402
= 2403 1758
imp 2401 2404
imp 368 2405
+ 349 1289
+ 756 2407
= 2408 8
+ 51 2407
+ 762 2410
= 2411 401
imp 2409 2412
imp 368 2413
all 2414
+ 373 1299
+ 771 2416
= 2417 8
+ 51 2416
+ 777 2419
= 2420 217
imp 2418 2421
imp 406 2422
all 2423
all 2424
spec 797 2394 798
spec 2425 1 2426
spec 2415 1737 2427
spec 2406 0 2428
mp 368 2429 468
+ 55 1280
+ 808 2431
= 2432 1811
imp 1318 2433
imp 590 2434
+ 55 1289
+ 816 2436
= 2437 534
imp 1325 2438
imp 590 2439
all 2440
+ 55 1299
+ 825 2442
= 2443 217
imp 1333 2444
imp 602 2445
all 2446
all 2447
+ 835 610
= 2449 217
imp 834 2450
imp 602 2451
all 2452
all 2453
all 2454
spec 625 730 626
spec 2455 1274 2456
spec 2448 54 2457
spec 2441 351 2458
spec 2435 8 2459
mp 590 2460 632
mp 1316 2461 1377
mp 2398 2430 2462
= 1678 2395
= 1671 0
= 2392 933
imp 2465 2466
imp 931 2467
= 1691 0
+ 54 1691
= 2470 11
imp 2469 2471
imp 937 2472
all 2473
spec 948 1678 949
spec 2474 732 2475
spec 2468 2395 2476
mp 929 2477 996
+ 1736 358
+ 51 2479
+ 2480 736
+ 2479 735
= 2482 2394
+ 348 371
+ 2484 745
= 2485 2399
+ 51 2484
+ 2487 749
= 2488 2402
imp 2486 2489
imp 368 2490
+ 349 390
+ 2492 759
= 2493 8
+ 51 2492
+ 2495 763
= 2496 401
imp 2494 2497
imp 368 2498
all 2499
+ 373 409
+ 2501 774
= 2502 8
+ 51 2501
+ 2504 778
= 2505 217
imp 2503 2506
imp 406 2507
all 2508
all 2509
+ 392 428
+ 2511 96
= 2512 8
+ 51 2511
+ 2514 433
= 2515 217
imp 2513 2516
imp 406 2517
all 2518
all 2519
all 2520
spec 449 2479 462
spec 2521 735 2522
spec 2510 1 2523
spec 2500 2394 2524
spec 2491 0 2525
mp 368 2526 468
+ 358 734
= 2528 1274
+ 371 744
= 2530 1280
+ 55 371
+ 2532 809
= 2533 2431
imp 2531 2534
imp 519 2535
+ 390 758
= 2537 8
+ 55 390
+ 2539 817
= 2540 534
imp 2538 2541
imp 519 2542
all 2543
+ 409 773
= 2545 8
+ 55 409
+ 2547 826
= 2548 217
imp 2546 2549
imp 539 2550
all 2551
all 2552
+ 55 428
+ 2554 433
= 2555 217
imp 501 2556
imp 539 2557
all 2558
all 2559
all 2560
spec 568 358 581
spec 2561 734 2562
spec 2553 54 2563
spec 2544 1274 2564
spec 2536 8 2565
mp 519 2566 587
+ 522 854
= 2568 1346
imp 2023 2569
imp 519 2570
+ 531 862
= 2572 534
imp 2029 2573
imp 519 2574
all 2575
+ 542 871
= 2577 217
imp 2036 2578
imp 539 2579
all 2580
all 2581
spec 559 733 582
spec 2582 54 2583
spec 2576 733 2584
spec 2571 20 2585
mp 519 2586 587
mp 2021 2587 2075
mp 2529 2567 2588
mp 2483 2527 2589
= 21 2480
+ 347 2484
= 188 2592
+ 2592 0
= 1671 2594
imp 932 2595
imp 2593 2596
= 1691 11
imp 938 2598
imp 211 2599
all 2600
= 304 8
+ 304 20
= 2603 11
imp 187 2604
imp 2602 2605
all 2606
all 2607
spec 194 21 257
spec 2608 96 2609
spec 2601 2480 2610
spec 2597 736 2611
= 188 0
+ 360 1929
+ 359 1928
= 2615 2479
+ 372 1933
= 2617 2484
+ 381 1936
= 2619 2487
imp 2618 2620
imp 368 2621
+ 391 1941
= 2623 8
+ 398 1944
= 2625 401
imp 2624 2626
imp 368 2627
all 2628
+ 410 1950
= 2630 8
+ 417 1953
= 2632 217
imp 2631 2633
imp 406 2634
all 2635
all 2636
spec 440 1928 463
spec 2637 1 2638
spec 2629 2479 2639
spec 2622 0 2640
mp 368 2641 468
+ 358 1064
= 2643 358
+ 371 1070
= 2645 371
+ 474 1982
= 2647 2532
imp 2646 2648
imp 590 2649
+ 390 1081
= 2651 8
+ 483 1989
= 2653 534
imp 2652 2654
imp 590 2655
all 2656
+ 409 1094
= 2658 8
+ 492 1997
= 2660 217
imp 2659 2661
imp 602 2662
all 2663
all 2664
+ 502 610
= 2666 217
imp 501 2667
imp 602 2668
all 2669
all 2670
all 2671
spec 625 358 626
spec 2672 1064 2673
spec 2665 54 2674
spec 2657 358 2675
spec 2650 8 2676
mp 590 2677 632
+ 357 357
= 2679 357
+ 370 370
= 2681 370
+ 522 1174
= 2683 522
imp 2682 2684
imp 519 2685
+ 389 389
= 2687 8
+ 531 1182
= 2689 534
imp 2688 2690
imp 519 2691
all 2692
+ 408 408
= 2694 8
+ 542 1191
= 2696 217
imp 2695 2697
imp 539 2698
all 2699
all 2700
spec 559 357 582
spec 2701 54 2702
spec 2693 357 2703
spec 2686 20 2704
mp 519 2705 587
+ 591 591
= 2707 591
imp 368 2708
imp 368 2709
= 2707 401
imp 1520 2711
imp 368 2712
all 2713
= 2707 217
imp 1520 2715
imp 406 2716
all 2717
all 2718
+ 591 433
= 2720 217
imp 609 2721
imp 406 2722
all 2723
all 2724
all 2725
spec 449 1 462
spec 2726 1 2727
spec 2719 1 2728
spec 2714 1 2729
spec 2710 96 2730
mp 368 2731 468
mp 368 2732 468
mp 2680 2706 2733
mp 2644 2678 2734
mp 2616 2642 2735
= 188 643
imp 187 2737
imp 641 2738
= 210 11
imp 268 2740
imp 647 2741
all 2742
spec 659 8 660
spec 2743 360 2744
spec 2739 1929 2745
mp 639 2746 724
mp 2079 2747 2147
subst 2613 2614 2480 2736 2748
mp 2591 2612 2749
mp 928 2750 1054
subst 2465 2481 2395 2590 2751
mp 2464 2478 2752
subst 2393 2396 1738 2463 2753
spec 197 1678 257
subst 2390 2391 1738 2754 2755
mp 2366 2389 2756
mp 1244 2757 1600
subst 1735 2288 1738 2365 2758
subst 1735 1738 1726 2287 2759
mp 1732 1733 2760
intro 2761
mp 1690 1730 2762
+ 1680 0
= 2764 188
imp 2765 83
all 2766
imp 2767 83
+ 1694 0
= 2769 210
imp 2770 83
all 2771
imp 2772 83
+ 210 8
= 1700 2774
imp 2775 83
all 2776
imp 2777 83
imp 1666 2778
imp 2773 2779
+ 1915 0
= 2781 304
imp 2782 83
all 2783
imp 2784 83
+ 1917 0
+ 304 8
= 2786 2787
imp 2788 83
all 2789
imp 2790 83
imp 92 2791
imp 2785 2792
all 2793
+ 207 425
+ 2795 0
= 2796 96
imp 2797 83
all 2798
imp 2799 83
+ 2795 20
+ 2801 0
= 2802 119
imp 2803 83
all 2804
imp 2805 83
imp 92 2806
imp 2800 2807
all 2808
all 2809
spec 128 1725 257
spec 2810 21 2811
spec 2794 130 2812
spec 2780 96 2813
= 28 96
imp 2815 83
all 2816
imp 2817 83
= 1618 8
imp 2819 83
all 2820
imp 2821 83
+ 111 8
= 2769 2823
imp 2824 83
all 2825
imp 2826 83
imp 2822 2827
imp 240 2828
= 118 1611
imp 2830 83
all 2831
imp 2832 83
imp 92 2833
imp 1610 2834
all 2835
= 1618 96
imp 2837 83
all 2838
imp 2839 83
= 1623 119
imp 2841 83
all 2842
imp 2843 83
imp 92 2844
imp 2840 2845
all 2846
all 2847
spec 128 8 257
spec 2848 20 2849
spec 2836 96 2850
spec 2829 8 2851
imp 187 105
spec 94 8 257
spec 2853 20 2854
mp 241 2855 257
mp 2818 2852 2856
mp 252 2857 257
mp 2768 2814 2858
mp 1661 2859 257
mp 1686 2763 2860
mp 1677 1679 2861
intro 2862
mp 1662 1670 2863
mp 116 1656 2864
mp 259 257 2865
intro 2866
dne 2867
intro 2868
= 1657 8
imp 2870 83
all 2871
imp 2872 83
imp 2873 83
= 11 96
imp 2875 83
all 2876
imp 2877 83
imp 2874 2878
spec 184 8 257
spec 2879 96 2880
mp 258 2881 257
mp 252 2869 2882
mp 256 257 2883
intro 2884
spec 173 0 257
spec 172 20 2886
spec 1668 0 1669
+ 188 8
s 2889
+ 2890 0
= 2891 2889
imp 2892 83
all 2893
imp 2894 83
spec 143 22 257
+ 21 336
+ 2897 0
= 2898 2889
imp 2899 83
all 2900
imp 2901 83
= 2891 2897
imp 2903 83
all 2904
imp 2905 83
+ 210 20
s 2907
+ 2908 0
+ 188 228
= 2909 2910
imp 2911 83
all 2912
imp 2913 83
+ 2910 0
= 2915 8
imp 2916 83
all 2917
imp 2918 83
= 2909 8
imp 2920 83
all 2921
imp 2922 83
imp 2919 2923
imp 2914 2924
+ 304 96
s 2926
+ 2927 0
= 2928 20
imp 2929 83
all 2930
imp 2931 83
= 2928 8
imp 2933 83
all 2934
imp 2935 83
imp 92 2936
imp 2932 2937
all 2938
+ 11 130
s 22
spec 109 2941 257
spec 2939 2940 2942
spec 2925 22 2943
+ 2941 1
= 2945 2940
spec 2904 1 257
+ 2890 1
= 2948 0
+ 1736 1743
+ 55 2950
= 0 2897
= 2897 0
+ 55 1928
+ 2954 1745
+ 1928 1744
= 2956 2950
+ 1933 1751
+ 348 1750
= 2958 2959
+ 55 1933
+ 2961 1756
+ 55 2959
= 2962 2963
imp 2960 2964
imp 519 2965
+ 1941 1764
= 2967 8
+ 55 1941
+ 2969 1768
= 2970 534
imp 2968 2971
imp 519 2972
all 2973
+ 1950 1776
= 2975 8
+ 55 1950
+ 2977 1780
= 2978 217
imp 2976 2979
imp 539 2980
all 2981
all 2982
+ 55 1961
+ 2984 433
= 2985 217
imp 1963 2986
imp 539 2987
all 2988
all 2989
all 2990
spec 568 1928 581
spec 2991 1744 2992
spec 2983 54 2993
spec 2974 2950 2994
spec 2966 0 2995
mp 519 2996 587
+ 1064 1743
= 2998 1743
+ 1070 1750
= 3000 1750
+ 1982 1809
+ 55 1750
= 3002 3003
imp 3001 3004
imp 519 3005
+ 1081 1763
= 3007 8
+ 1989 1818
= 3009 534
imp 3008 3010
imp 519 3011
all 3012
+ 1094 1775
= 3014 8
+ 1997 1827
= 3016 217
imp 3015 3017
imp 539 3018
all 3019
all 3020
spec 2013 1743 2014
spec 3021 54 3022
spec 3013 1743 3023
spec 3006 8 3024
mp 519 3025 587
+ 357 729
= 3027 729
+ 370 740
= 3029 740
+ 1174 1852
= 3031 1852
imp 3030 3032
imp 590 3033
+ 389 754
= 3035 8
+ 1182 1859
= 3037 534
imp 3036 3038
imp 590 3039
all 3040
+ 408 769
= 3042 8
+ 1191 1867
= 3044 217
imp 3043 3045
imp 602 3046
all 3047
all 3048
+ 2043 610
= 3050 217
imp 551 3051
imp 602 3052
all 3053
all 3054
all 3055
spec 625 357 626
spec 3056 729 3057
spec 3049 54 3058
spec 3041 729 3059
spec 3034 20 3060
mp 590 3061 632
+ 591 894
= 3063 894
imp 590 3064
imp 368 3065
= 3063 401
imp 597 3067
imp 368 3068
all 3069
= 3063 217
imp 597 3071
imp 406 3072
all 3073
all 3074
spec 2726 54 2727
spec 3075 1 3076
spec 3070 54 3077
spec 3066 96 3078
mp 368 3079 468
mp 590 3080 632
mp 3028 3062 3081
mp 2999 3026 3082
mp 2957 2997 3083
= 11 2954
+ 1736 1933
= 21 3086
+ 3086 0
= 2897 3088
imp 1905 3089
imp 3087 3090
= 188 8
= 2910 11
imp 642 3093
imp 3092 3094
all 3095
= 2907 11
imp 187 3097
imp 211 3098
all 3099
all 3100
spec 194 11 257
spec 3101 130 3102
spec 3096 2954 3103
spec 3091 1745 3104
= 21 0
+ 55 1065
+ 1929 3107
+ 1928 1065
= 3109 1928
+ 1933 1071
= 3111 1933
+ 55 1071
+ 1936 3113
= 3114 2961
imp 3112 3115
imp 590 3116
+ 1941 1082
= 3118 8
+ 55 1082
+ 1944 3120
= 3121 534
imp 3119 3122
imp 590 3123
all 3124
+ 1950 1095
= 3126 8
+ 55 1095
+ 1953 3128
= 3129 217
imp 3127 3130
imp 602 3131
all 3132
all 3133
+ 1964 610
= 3135 217
imp 1963 3136
imp 602 3137
all 3138
all 3139
all 3140
spec 625 1928 626
spec 3141 1065 3142
spec 3134 54 3143
spec 3125 1928 3144
spec 3117 0 3145
mp 590 3146 632
+ 1064 1064
= 3148 1064
+ 1070 1070
= 3150 1070
+ 1982 1130
= 3152 1982
imp 3151 3153
imp 519 3154
+ 1081 1081
= 3156 8
+ 1989 1138
= 3158 534
imp 3157 3159
imp 519 3160
all 3161
+ 1094 1094
= 3163 8
+ 1997 1147
= 3165 217
imp 3164 3166
imp 539 3167
all 3168
all 3169
spec 2013 1064 2014
spec 3170 54 3171
spec 3162 1064 3172
spec 3155 8 3173
mp 519 3174 587
+ 1174 1174
= 3176 1174
imp 2682 3177
imp 368 3178
+ 1182 1182
= 3180 401
imp 2688 3181
imp 368 3182
all 3183
+ 1191 1191
= 3185 217
imp 2695 3186
imp 406 3187
all 3188
all 3189
spec 2050 357 2051
spec 3190 1 3191
spec 3184 357 3192
spec 3179 20 3193
mp 368 3194 468
mp 2680 3195 2733
mp 3149 3175 3196
mp 3110 3147 3197
= 0 3107
= 21 2082
imp 88 3200
imp 2081 3201
spec 2094 0 2095
spec 192 1929 3203
spec 3202 3107 3204
mp 2079 3205 2147
+ 1736 1071
= 0 3207
= 3207 0
add0 0
law 3210
+ 0 1065
+ 8 1071
= 3213 11
= 1071 0
+ 1 1064
+ 1 1070
= 3217 5
refl 3216
law 3219
subst 3218 1064 1 2125 3220
= 1071 2129
refl 1065
law 3223
subst 3222 347 1 707 3224
subst 3215 3216 367 3221 3225
subst 3215 367 1 684 3226
refl 3212
law 3228
subst 3214 1065 1 3227 3229
+ 0 1071
= 3207 3231
spec 56 0 257
refl 3107
law 3234
subst 3232 55 0 3233 3235
subst 3209 3212 2 3230 3236
subst 3209 2 0 3211 3237
subst 3208 3107 0 3238 3235
mp 3199 3206 3239
subst 3106 3108 2954 3198 3240
mp 3085 3105 3241
mp 1901 3242 2282
subst 2953 2955 2951 3084 3243
refl 2940
law 3245
subst 2952 2940 2951 3244 3246
+ 2951 1066
+ 2950 1065
= 3249 2950
+ 2959 1071
= 3251 2959
+ 2963 1074
= 3253 2963
imp 3252 3254
imp 519 3255
+ 349 1763
+ 3257 1082
= 3258 8
+ 55 3257
+ 3260 1086
= 3261 534
imp 3259 3262
imp 519 3263
all 3264
+ 373 1775
+ 3266 1095
= 3267 8
+ 55 3266
+ 3269 1099
= 3270 217
imp 3268 3271
imp 539 3272
all 3273
all 3274
+ 411 785
+ 392 3276
+ 3277 96
= 3278 8
+ 55 3277
+ 3280 433
= 3281 217
imp 3279 3282
imp 539 3283
all 3284
all 3285
all 3286
spec 568 2950 581
spec 3287 1065 3288
spec 3275 54 3289
spec 3265 2950 3290
spec 3256 0 3291
mp 519 3292 587
+ 1743 1064
= 3294 1743
+ 1750 1070
= 3296 1750
+ 3003 1130
= 3298 3003
imp 3297 3299
imp 519 3300
+ 1763 1081
= 3302 8
+ 55 1763
+ 3304 1138
= 3305 534
imp 3303 3306
imp 519 3307
all 3308
+ 1775 1094
= 3310 8
+ 55 1775
+ 3312 1147
= 3313 217
imp 3311 3314
imp 539 3315
all 3316
all 3317
+ 3276 96
= 3319 8
+ 55 3276
+ 3321 433
= 3322 217
imp 3320 3323
imp 539 3324
all 3325
all 3326
all 3327
spec 568 1743 581
spec 3328 1064 3329
spec 3318 54 3330
spec 3309 1743 3331
spec 3301 8 3332
mp 519 3333 587
+ 1852 1174
= 3335 1852
imp 2213 3336
imp 519 3337
+ 1859 1182
= 3339 534
imp 2219 3340
imp 519 3341
all 3342
+ 1867 1191
= 3344 217
imp 2226 3345
imp 539 3346
all 3347
all 3348
+ 55 785
+ 3350 433
= 3351 217
imp 879 3352
imp 539 3353
all 3354
all 3355
all 3356
spec 568 729 581
spec 3357 357 3358
spec 3349 54 3359
spec 3343 729 3360
spec 3338 20 3361
mp 519 3362 587
mp 2211 3363 2264
mp 3295 3334 3364
mp 3250 3293 3365
= 2941 2951
+ 1736 2959
= 2890 3368
+ 3368 0
= 2948 3370
imp 1248 3371
imp 3369 3372
= 2908 8
+ 2908 1
= 3375 11
imp 1248 3376
imp 3374 3377
all 3378
= 2927 8
+ 2927 20
= 3381 11
imp 187 3382
imp 3380 3383
all 3384
all 3385
spec 194 2941 257
spec 3386 1 3387
spec 3379 2951 3388
spec 3373 1066 3389
= 2890 0
+ 54 22
+ 54 2889
= 3393 0
+ 55 2479
+ 732 3395
+ 731 2479
= 3397 2950
+ 742 2484
= 3399 2959
+ 55 2484
+ 748 3401
= 3402 2963
imp 3400 3403
imp 590 3404
+ 756 2492
= 3406 8
+ 55 2492
+ 762 3408
= 3409 534
imp 3407 3410
imp 590 3411
all 3412
+ 771 2501
= 3414 8
+ 55 2501
+ 777 3416
= 3417 217
imp 3415 3418
imp 602 3419
all 3420
all 3421
+ 790 610
= 3423 217
imp 789 3424
imp 602 3425
all 3426
all 3427
all 3428
spec 625 731 626
spec 3429 2479 3430
spec 3422 54 3431
spec 3413 2950 3432
spec 3405 0 3433
mp 590 3434 632
+ 808 2532
= 3436 3003
imp 2185 3437
imp 590 3438
+ 816 2539
= 3440 534
imp 2191 3441
imp 590 3442
all 3443
+ 825 2547
= 3445 217
imp 2198 3446
imp 602 3447
all 3448
all 3449
spec 2455 358 2456
spec 3450 54 3451
spec 3444 1743 3452
spec 3439 8 3453
mp 590 3454 632
mp 2183 3455 2265
mp 3398 3435 3456
= 22 3395
= 2889 0
= 3393 933
imp 3459 3460
imp 931 3461
= 2907 0
+ 54 2907
= 3464 11
imp 3463 3465
imp 937 3466
all 3467
spec 948 22 949
spec 3468 732 3469
spec 3462 3395 3470
mp 929 3471 996
+ 2480 3107
+ 2479 1065
= 3474 2479
+ 2484 1071
= 3476 2484
+ 2487 3113
= 3478 3401
imp 3477 3479
imp 590 3480
+ 2492 1082
= 3482 8
+ 2495 3120
= 3484 534
imp 3483 3485
imp 590 3486
all 3487
+ 2501 1095
= 3489 8
+ 2504 3128
= 3491 217
imp 3490 3492
imp 602 3493
all 3494
all 3495
+ 2514 610
= 3497 217
imp 2513 3498
imp 602 3499
all 3500
all 3501
all 3502
spec 625 2479 626
spec 3503 1065 3504
spec 3496 54 3505
spec 3488 2479 3506
spec 3481 0 3507
mp 590 3508 632
+ 2532 1130
= 3510 2532
imp 2646 3511
imp 519 3512
+ 2539 1138
= 3514 534
imp 2652 3515
imp 519 3516
all 3517
+ 2547 1147
= 3519 217
imp 2659 3520
imp 539 3521
all 3522
all 3523
spec 2561 1064 2562
spec 3524 54 3525
spec 3518 358 3526
spec 3513 8 3527
mp 519 3528 587
mp 2644 3529 2734
mp 3475 3509 3530
= 2889 2594
imp 88 3532
imp 2593 3533
spec 2608 0 2609
spec 3100 2480 3535
spec 3534 3107 3536
mp 2591 3537 2749
mp 3199 3538 3239
subst 3459 3473 3395 3531 3539
mp 3458 3472 3540
subst 3394 3396 2951 3457 3541
spec 197 22 257
subst 3391 3392 2951 3542 3543
mp 3367 3390 3544
mp 1244 3545 1600
subst 2949 3248 2951 3366 3546
subst 2949 2951 2940 3247 3547
mp 2946 2947 3548
intro 3549
mp 2906 2944 3550
= 22 188
imp 3552 83
all 3553
imp 3554 83
+ 188 0
= 3556 210
imp 3557 83
all 3558
imp 3559 83
= 2915 2774
imp 3561 83
all 3562
imp 3563 83
imp 1666 3564
imp 3560 3565
+ 210 0
= 3567 304
imp 3568 83
all 3569
imp 3570 83
+ 2907 0
= 3572 2787
imp 3573 83
all 3574
imp 3575 83
imp 92 3576
imp 3571 3577
all 3578
+ 304 0
= 3580 96
imp 3581 83
all 3582
imp 3583 83
+ 2603 0
= 3585 119
imp 3586 83
all 3587
imp 3588 83
imp 92 3589
imp 3584 3590
all 3591
all 3592
spec 128 11 257
spec 3593 21 3594
spec 3579 130 3595
spec 3566 0 3596
= 3556 2823
imp 3598 83
all 3599
imp 3600 83
imp 92 3601
imp 240 3602
spec 2836 0 2850
spec 3603 8 3604
mp 2818 3605 2856
spec 94 0 257
spec 93 8 3607
mp 247 3608 257
mp 158 3606 3609
mp 3555 3597 3610
mp 2873 3611 257
mp 2902 3551 3612
mp 2895 2896 3613
intro 3614
mp 2874 2888 3615
mp 2878 2887 3616
= 10 96
imp 3618 83
all 3619
imp 3620 83
imp 3621 83
spec 184 0 257
spec 183 20 3623
+ 1727 0
= 3625 1678
imp 3626 83
all 3627
imp 3628 83
+ 11 20
spec 143 3630 257
+ 188 9
+ 3632 0
= 3633 1678
imp 3634 83
all 3635
imp 3636 83
= 3625 3632
imp 3638 83
all 3639
imp 3640 83
+ 210 130
= 1673 3642
imp 3643 83
all 3644
imp 3645 83
+ 3642 0
= 3647 8
imp 3648 83
all 3649
imp 3650 83
= 1673 8
imp 3652 83
all 3653
imp 3654 83
imp 3651 3655
imp 3646 3656
= 1693 20
imp 3658 83
all 3659
imp 3660 83
imp 92 1708
imp 3661 3662
all 3663
+ 21 147
s 3630
spec 109 3666 257
spec 3664 3665 3667
spec 3657 3630 3668
+ 3666 1
= 3670 3665
spec 3639 1 257
= 1731 0
= 0 3632
= 3632 0
+ 55 731
+ 2480 3676
+ 2479 731
= 3678 2950
+ 2484 742
= 3680 2959
+ 55 742
+ 2487 3682
= 3683 2963
imp 3681 3684
imp 590 3685
+ 2492 756
= 3687 8
+ 55 756
+ 2495 3689
= 3690 534
imp 3688 3691
imp 590 3692
all 3693
+ 2501 771
= 3695 8
+ 55 771
+ 2504 3697
= 3698 217
imp 3696 3699
imp 602 3700
all 3701
all 3702
spec 3503 731 3504
spec 3703 54 3704
spec 3694 2950 3705
spec 3686 0 3706
mp 590 3707 632
+ 358 730
= 3709 1743
+ 371 741
= 3711 1750
+ 2532 808
= 3713 3003
imp 3712 3714
imp 519 3715
+ 390 755
= 3717 8
+ 2539 816
= 3719 534
imp 3718 3720
imp 519 3721
all 3722
+ 409 770
= 3724 8
+ 2547 825
= 3726 217
imp 3725 3727
imp 539 3728
all 3729
all 3730
spec 2561 730 2562
spec 3731 54 3732
spec 3723 1743 3733
spec 3716 8 3734
mp 519 3735 587
+ 522 853
= 3737 1852
imp 3030 3738
imp 519 3739
+ 531 861
= 3741 534
imp 3036 3742
imp 519 3743
all 3744
+ 542 870
= 3746 217
imp 3043 3747
imp 539 3748
all 3749
all 3750
spec 559 729 582
spec 3751 54 3752
spec 3745 729 3753
spec 3740 20 3754
mp 519 3755 587
mp 3028 3756 3081
mp 3710 3736 3757
mp 3679 3708 3758
= 147 3676
= 9 0
= 3632 2594
imp 3761 3762
imp 2593 3763
= 130 0
= 3642 11
imp 3765 3766
imp 211 3767
all 3768
spec 2608 147 2609
spec 3769 2480 3770
spec 3764 3676 3771
mp 2591 3772 2749
+ 54 8
= 3774 0
+ 732 3107
+ 731 1065
= 3777 731
+ 742 1071
= 3779 742
+ 748 3113
= 3781 3682
imp 3780 3782
imp 590 3783
+ 756 1082
= 3785 8
+ 762 3120
= 3787 534
imp 3786 3788
imp 590 3789
all 3790
+ 771 1095
= 3792 8
+ 777 3128
= 3794 217
imp 3793 3795
imp 602 3796
all 3797
all 3798
spec 3429 1065 3430
spec 3799 54 3800
spec 3791 731 3801
spec 3784 0 3802
mp 590 3803 632
+ 730 1064
= 3805 730
+ 741 1070
= 3807 741
+ 808 1130
= 3809 808
imp 3808 3810
imp 368 3811
+ 755 1081
= 3813 8
+ 816 1138
= 3815 401
imp 3814 3816
imp 368 3817
all 3818
+ 770 1094
= 3820 8
+ 825 1147
= 3822 217
imp 3821 3823
imp 406 3824
all 3825
all 3826
spec 842 1064 843
spec 3827 1 3828
spec 3819 730 3829
spec 3812 8 3830
mp 368 3831 468
+ 853 1174
= 3833 853
imp 2213 3834
imp 368 3835
+ 861 1182
= 3837 401
imp 2219 3838
imp 368 3839
all 3840
+ 870 1191
= 3842 217
imp 2226 3843
imp 406 3844
all 3845
all 3846
spec 887 357 888
spec 3847 1 3848
spec 3841 729 3849
spec 3836 20 3850
mp 368 3851 468
mp 2211 3852 2264
mp 3806 3832 3853
mp 3778 3804 3854
= 3774 933
imp 88 3856
imp 931 3857
spec 948 0 949
spec 947 732 3859
spec 3858 3107 3860
mp 929 3861 996
mp 3199 3862 3239
subst 3775 3776 3676 3855 3863
spec 197 0 257
subst 3761 196 3676 3864 3865
mp 3760 3773 3866
subst 3675 3677 2951 3759 3867
refl 3665
law 3869
subst 3674 3665 2951 3868 3870
= 3666 2951
= 1727 3368
= 1731 3370
imp 1248 3874
imp 3873 3875
= 1672 8
= 1734 11
imp 1248 3878
imp 3877 3879
all 3880
+ 1692 20
= 3882 11
imp 187 3883
imp 2373 3884
all 3885
all 3886
spec 194 3666 257
spec 3887 1 3888
spec 3881 2951 3889
spec 3876 1066 3890
= 1727 0
+ 54 3630
= 2391 0
= 3630 3395
= 1678 0
= 2391 933
imp 3896 3897
imp 931 3898
= 2392 11
imp 2465 3900
imp 937 3901
all 3902
spec 948 3630 949
spec 3903 732 3904
spec 3899 3395 3905
mp 929 3906 996
+ 2954 360
+ 1928 359
= 3909 2479
+ 1933 372
= 3911 2484
+ 2961 381
= 3913 3401
imp 3912 3914
imp 519 3915
+ 1941 391
= 3917 8
+ 2969 398
= 3919 534
imp 3918 3920
imp 519 3921
all 3922
+ 1950 410
= 3924 8
+ 2977 417
= 3926 217
imp 3925 3927
imp 539 3928
all 3929
all 3930
spec 2991 359 2992
spec 3931 54 3932
spec 3923 2479 3933
spec 3916 0 3934
mp 519 3935 587
+ 1064 358
= 3937 358
+ 1070 371
= 3939 371
+ 1982 474
= 3941 2532
imp 3940 3942
imp 519 3943
+ 1081 390
= 3945 8
+ 1989 483
= 3947 534
imp 3946 3948
imp 519 3949
all 3950
+ 1094 409
= 3952 8
+ 1997 492
= 3954 217
imp 3953 3955
imp 539 3956
all 3957
all 3958
spec 2013 358 2014
spec 3959 54 3960
spec 3951 358 3961
spec 3944 8 3962
mp 519 3963 587
+ 1174 522
= 3965 522
imp 2682 3966
imp 590 3967
+ 1182 531
= 3969 534
imp 2688 3970
imp 590 3971
all 3972
+ 1191 542
= 3974 217
imp 2695 3975
imp 602 3976
all 3977
all 3978
spec 3056 357 3057
spec 3979 54 3980
spec 3973 357 3981
spec 3968 20 3982
mp 590 3983 632
mp 2680 3984 2733
mp 3938 3964 3985
mp 3910 3936 3986
= 1678 3088
imp 268 3988
imp 3087 3989
= 1671 11
imp 932 3991
imp 3092 3992
all 3993
spec 3101 20 3102
spec 3994 2954 3995
spec 3990 360 3996
mp 3085 3997 3241
mp 639 3998 724
subst 3896 3908 3395 3987 3999
mp 3895 3907 4000
subst 3894 3396 2951 3457 4001
spec 197 3630 257
subst 3892 3893 2951 4002 4003
mp 3872 3891 4004
mp 1244 4005 1600
subst 3673 3248 2951 3366 4006
subst 3673 2951 3665 3871 4007
mp 3671 3672 4008
intro 4009
mp 3641 3669 4010
= 3556 21
imp 4012 83
all 4013
imp 4014 83
= 3567 188
imp 4016 83
all 4017
imp 4018 83
= 3647 2889
imp 4020 83
all 4021
imp 4022 83
imp 166 4023
imp 4019 4024
= 3580 210
imp 4026 83
all 4027
imp 4028 83
= 3585 2774
imp 4030 83
all 4031
imp 4032 83
imp 92 4033
imp 4029 4034
all 4035
+ 208 0
= 4037 96
imp 4038 83
all 4039
imp 4040 83
+ 208 20
+ 4042 0
= 4043 119
imp 4044 83
all 4045
imp 4046 83
imp 92 4047
imp 4041 4048
all 4049
all 4050
spec 128 21 257
spec 4051 11 4052
spec 4036 147 4053
spec 4025 20 4054
= 3567 119
imp 4056 83
all 4057
imp 4058 83
imp 105 4059
imp 116 4060
= 1618 111
imp 4062 83
all 4063
imp 4064 83
= 1623 2823
imp 4066 83
all 4067
imp 4068 83
imp 92 4069
imp 4065 4070
all 4071
spec 1645 8 1646
spec 4072 8 4073
spec 4061 0 4074
imp 268 263
spec 94 20 257
spec 4076 8 4077
refl 8
law 4079
subst 256 8 20 257 4080
mp 40 4078 4081
mp 101 4075 4082
spec 2853 0 2854
refl 0
law 4085
subst 247 0 8 257 4086
mp 88 4084 4087
mp 92 4083 4088
mp 4015 4055 4089
mp 3621 4090 257
mp 3637 4011 4091
mp 3629 3631 4092
intro 4093
mp 3622 3624 4094
mp 105 3617 4095
intro 4096
imp 252 83
imp 2822 83
= 10 207
imp 4100 83
all 4101
imp 4102 83
imp 4099 4103
spec 180 96 257
spec 4104 8 4105
s 117
+ 4107 0
= 4108 117
imp 4109 83
all 4110
imp 4111 83
spec 143 119 257
+ 130 111
+ 4114 0
= 4115 117
imp 4116 83
all 4117
imp 4118 83
= 4108 4114
imp 4120 83
all 4121
imp 4122 83
+ 207 96
s 4124
+ 4125 0
+ 336 207
= 4126 4127
imp 4128 83
all 4129
imp 4130 83
+ 4127 0
= 4132 8
imp 4133 83
all 4134
imp 4135 83
= 4126 8
imp 4137 83
all 4138
imp 4139 83
imp 4136 4140
imp 4131 4141
+ 206 111
s 4143
+ 4144 0
= 4145 20
imp 4146 83
all 4147
imp 4148 83
= 4145 8
imp 4150 83
all 4151
imp 4152 83
imp 92 4153
imp 4149 4154
all 4155
+ 9 96
s 119
spec 109 4158 257
spec 4156 4157 4159
spec 4142 119 4160
+ 4158 1
= 4162 4157
spec 4121 1 257
+ 4107 1
= 4165 0
+ 1736 361
+ 51 4167
= 0 4114
= 4114 0
+ 1736 730
+ 51 4171
+ 4172 736
+ 4171 735
= 4174 4167
+ 348 741
+ 4176 745
+ 348 375
= 4177 4178
+ 51 4176
+ 4180 749
+ 51 4178
= 4181 4182
imp 4179 4183
imp 368 4184
+ 349 755
+ 4186 759
= 4187 8
+ 51 4186
+ 4189 763
= 4190 401
imp 4188 4191
imp 368 4192
all 4193
+ 373 770
+ 4195 774
= 4196 8
+ 51 4195
+ 4198 778
= 4199 217
imp 4197 4200
imp 406 4201
all 4202
all 4203
+ 392 786
+ 4205 96
= 4206 8
+ 51 4205
+ 4208 433
= 4209 217
imp 4207 4210
imp 406 4211
all 4212
all 4213
all 4214
spec 449 4171 462
spec 4215 735 4216
spec 4204 1 4217
spec 4194 4167 4218
spec 4185 0 4219
mp 368 4220 468
+ 55 741
+ 4222 809
+ 55 375
= 4223 4224
imp 807 4225
imp 519 4226
+ 55 755
+ 4228 817
= 4229 534
imp 815 4230
imp 519 4231
all 4232
+ 55 770
+ 4234 826
= 4235 217
imp 824 4236
imp 539 4237
all 4238
all 4239
+ 55 786
+ 4241 433
= 4242 217
imp 834 4243
imp 539 4244
all 4245
all 4246
all 4247
spec 568 730 581
spec 4248 734 4249
spec 4240 54 4250
spec 4233 361 4251
spec 4227 8 4252
mp 519 4253 587
mp 805 4254 925
mp 4175 4221 4255
= 9 4172
+ 347 4176
= 130 4258
+ 4258 0
= 4114 4260
imp 932 4261
imp 4259 4262
= 336 8
= 4127 11
imp 938 4265
imp 4264 4266
all 4267
= 228 8
+ 228 20
= 4270 11
imp 187 4271
imp 4269 4272
all 4273
all 4274
spec 194 9 257
spec 4275 96 4276
spec 4268 4172 4277
spec 4263 736 4278
= 943 0
+ 732 1929
+ 731 1928
= 4282 4171
+ 742 1933
= 4284 4176
+ 748 1936
= 4286 4180
imp 4285 4287
imp 368 4288
+ 756 1941
= 4290 8
+ 762 1944
= 4292 401
imp 4291 4293
imp 368 4294
all 4295
+ 771 1950
= 4297 8
+ 777 1953
= 4299 217
imp 4298 4300
imp 406 4301
all 4302
all 4303
spec 797 1928 798
spec 4304 1 4305
spec 4296 4171 4306
spec 4289 0 4307
mp 368 4308 468
+ 808 1982
= 4310 4222
imp 3808 4311
imp 590 4312
+ 816 1989
= 4314 534
imp 3814 4315
imp 590 4316
all 4317
+ 825 1997
= 4319 217
imp 3821 4320
imp 602 4321
all 4322
all 4323
spec 2455 1064 2456
spec 4324 54 4325
spec 4318 730 4326
spec 4313 8 4327
mp 590 4328 632
mp 3806 4329 3853
mp 4283 4309 4330
= 943 933
imp 187 4332
imp 931 4333
= 726 11
imp 268 4335
imp 937 4336
all 4337
spec 948 8 949
spec 4338 732 4339
spec 4334 1929 4340
mp 929 4341 996
mp 2079 4342 2147
subst 4280 4281 4172 4331 4343
spec 197 8 257
subst 3765 3774 4172 4344 4345
mp 4257 4279 4346
mp 928 4347 1054
subst 4170 4173 4168 4256 4348
refl 4157
law 4350
subst 4169 4157 4168 4349 4351
+ 4168 1066
+ 4167 1065
= 4354 4167
+ 4178 1071
= 4356 4178
+ 4182 1074
= 4358 4182
imp 4357 4359
imp 368 4360
+ 349 394
+ 4362 1082
= 4363 8
+ 51 4362
+ 4365 1086
= 4366 401
imp 4364 4367
imp 368 4368
all 4369
+ 373 413
+ 4371 1095
= 4372 8
+ 51 4371
+ 4374 1099
= 4375 217
imp 4373 4376
imp 406 4377
all 4378
all 4379
+ 407 1107
+ 392 4381
+ 4382 96
= 4383 8
+ 51 4382
+ 4385 433
= 4386 217
imp 4384 4387
imp 406 4388
all 4389
all 4390
all 4391
spec 449 4167 462
spec 4392 1065 4393
spec 4380 1 4394
spec 4370 4167 4395
spec 4361 0 4396
mp 368 4397 468
+ 361 1064
= 4399 361
+ 375 1070
= 4401 375
+ 4224 1130
= 4403 4224
imp 4402 4404
imp 519 4405
+ 394 1081
= 4407 8
+ 55 394
+ 4409 1138
= 4410 534
imp 4408 4411
imp 519 4412
all 4413
+ 413 1094
= 4415 8
+ 55 413
+ 4417 1147
= 4418 217
imp 4416 4419
imp 539 4420
all 4421
all 4422
+ 4381 96
= 4424 8
+ 55 4381
+ 4426 433
= 4427 217
imp 4425 4428
imp 539 4429
all 4430
all 4431
all 4432
spec 568 361 581
spec 4433 1064 4434
spec 4423 54 4435
spec 4414 361 4436
spec 4406 8 4437
mp 519 4438 587
+ 523 1174
= 4440 523
imp 1173 4441
imp 368 4442
+ 532 1182
= 4444 401
imp 1180 4445
imp 368 4446
all 4447
+ 543 1191
= 4449 217
imp 1189 4450
imp 406 4451
all 4452
all 4453
+ 51 1107
+ 4455 433
= 4456 217
imp 1199 4457
imp 406 4458
all 4459
all 4460
all 4461
spec 449 350 462
spec 4462 357 4463
spec 4454 1 4464
spec 4448 350 4465
spec 4443 20 4466
mp 368 4467 468
mp 1171 4468 1240
mp 4400 4439 4469
mp 4355 4398 4470
= 4158 4168
+ 347 4178
= 4107 4473
+ 4473 0
= 4165 4475
imp 1248 4476
imp 4474 4477
= 4125 8
+ 4125 1
= 4480 11
imp 1248 4481
imp 4479 4482
all 4483
= 4144 8
+ 4144 20
= 4486 11
imp 187 4487
imp 4485 4488
all 4489
all 4490
spec 194 4158 257
spec 4491 1 4492
spec 4484 4168 4493
spec 4478 1066 4494
= 4107 0
+ 54 119
+ 54 117
= 4498 0
+ 732 1742
+ 731 1741
= 4501 4167
+ 742 1749
= 4503 4178
+ 748 1755
= 4505 4182
imp 4504 4506
imp 368 4507
+ 756 1762
= 4509 8
+ 762 1767
= 4511 401
imp 4510 4512
imp 368 4513
all 4514
+ 771 1774
= 4516 8
+ 777 1779
= 4518 217
imp 4517 4519
imp 406 4520
all 4521
all 4522
spec 797 1741 798
spec 4523 1 4524
spec 4515 4167 4525
spec 4508 0 4526
mp 368 4527 468
+ 808 1808
= 4529 4224
imp 807 4530
imp 590 4531
+ 816 1817
= 4533 534
imp 815 4534
imp 590 4535
all 4536
+ 825 1826
= 4538 217
imp 824 4539
imp 602 4540
all 4541
all 4542
spec 2455 734 2456
spec 4543 54 4544
spec 4537 361 4545
spec 4532 8 4546
mp 590 4547 632
mp 805 4548 925
mp 4502 4528 4549
= 119 1742
= 117 0
= 4498 933
imp 4552 4553
imp 931 4554
= 4124 0
+ 54 4124
= 4557 11
imp 4556 4558
imp 937 4559
all 4560
spec 948 119 949
spec 4561 732 4562
spec 4555 1742 4563
mp 929 4564 996
+ 736 1929
+ 735 1928
= 4567 1741
+ 745 1933
= 4569 1749
+ 749 1936
= 4571 1755
imp 4570 4572
imp 368 4573
+ 759 1941
= 4575 8
+ 763 1944
= 4577 401
imp 4576 4578
imp 368 4579
all 4580
+ 774 1950
= 4582 8
+ 778 1953
= 4584 217
imp 4583 4585
imp 406 4586
all 4587
all 4588
spec 1431 1928 1432
spec 4589 1 4590
spec 4581 1741 4591
spec 4574 0 4592
mp 368 4593 468
+ 734 1064
= 4595 734
+ 744 1070
= 4597 744
+ 809 1982
= 4599 1808
imp 4598 4600
imp 590 4601
+ 758 1081
= 4603 8
+ 817 1989
= 4605 534
imp 4604 4606
imp 590 4607
all 4608
+ 773 1094
= 4610 8
+ 826 1997
= 4612 217
imp 4611 4613
imp 602 4614
all 4615
all 4616
+ 1463 610
= 4618 217
imp 1462 4619
imp 602 4620
all 4621
all 4622
all 4623
spec 625 734 626
spec 4624 1064 4625
spec 4617 54 4626
spec 4609 734 4627
spec 4602 8 4628
mp 590 4629 632
+ 854 1174
= 4631 854
imp 1480 4632
imp 368 4633
+ 862 1182
= 4635 401
imp 1486 4636
imp 368 4637
all 4638
+ 871 1191
= 4640 217
imp 1493 4641
imp 406 4642
all 4643
all 4644
+ 1502 433
= 4646 217
imp 1501 4647
imp 406 4648
all 4649
all 4650
all 4651
spec 449 733 462
spec 4652 357 4653
spec 4645 1 4654
spec 4639 733 4655
spec 4634 20 4656
mp 368 4657 468
mp 1478 4658 1543
mp 4596 4630 4659
mp 4568 4594 4660
= 117 1548
imp 187 4662
imp 1547 4663
= 4124 11
imp 268 4665
imp 653 4666
all 4667
spec 1562 8 1563
spec 4668 736 4669
spec 4664 1929 4670
mp 928 4671 1054
mp 2079 4672 2147
subst 4552 4566 1742 4661 4673
mp 4551 4565 4674
subst 4499 4500 4168 4550 4675
spec 197 119 257
subst 4496 4497 4168 4676 4677
mp 4472 4495 4678
mp 1244 4679 1600
subst 4166 4353 4168 4471 4680
subst 4166 4168 4157 4352 4681
mp 4163 4164 4682
intro 4683
mp 4123 4161 4684
= 1657 207
imp 4686 83
all 4687
imp 4688 83
= 4132 1611
imp 4690 83
all 4691
imp 4692 83
imp 2822 4693
imp 4689 4694
= 229 206
imp 4696 83
all 4697
imp 4698 83
+ 4270 0
= 4700 1624
imp 4701 83
all 4702
imp 4703 83
imp 92 4704
imp 4699 4705
all 4706
= 274 96
imp 4708 83
all 4709
imp 4710 83
+ 273 20
+ 4712 0
= 4713 119
imp 4714 83
all 4715
imp 4716 83
imp 92 4717
imp 4711 4718
all 4719
all 4720
spec 128 9 257
spec 4721 96 4722
spec 4707 96 4723
spec 4695 8 4724
mp 246 4725 257
mp 252 4726 257
mp 4119 4685 4727
mp 4112 4113 4728
intro 4729
mp 4098 4106 4730
mp 246 257 4731
mp 247 4097 4732
mp 256 257 4733
intro 4734
mp 258 2885 4735
intro 4736
dne 4737
intro 4738
mp 240 257 1655
mp 241 4739 4740
intro 4741
mp 255 286 257
mp 240 4742 4743
mp 256 257 4744
intro 4745
+ 96 130
+ 4747 8
s 4748
+ 4749 0
= 4750 4748
imp 4751 83
all 4752
imp 4753 83
+ 20 9
+ 4755 0
spec 143 4756 257
+ 20 54
+ 4758 8
+ 4759 336
+ 4760 0
= 4761 4748
imp 4762 83
all 4763
imp 4764 83
= 4750 4760
imp 4766 83
all 4767
imp 4768 83
+ 111 336
+ 4770 20
s 4771
+ 4772 0
+ 96 54
+ 4774 20
+ 4775 228
= 4773 4776
imp 4777 83
all 4778
imp 4779 83
+ 4776 0
= 4781 8
imp 4782 83
all 4783
imp 4784 83
= 4773 8
imp 4786 83
all 4787
imp 4788 83
imp 4785 4789
imp 4780 4790
+ 207 228
+ 4792 96
s 4793
+ 4794 0
= 4795 20
imp 4796 83
all 4797
imp 4798 83
= 4795 8
imp 4800 83
all 4801
imp 4802 83
imp 92 4803
imp 4799 4804
all 4805
+ 234 0
+ 4807 130
s 4756
spec 109 4809 257
spec 4806 4808 4810
spec 4791 4756 4811
+ 4809 1
= 4813 4808
spec 4767 1 257
+ 4749 1
= 4816 0
s 54
+ 356 4818
+ 348 4819
+ 1736 4820
+ 55 4821
= 0 4760
= 4760 0
+ 55 4171
+ 4825 1745
+ 4171 1744
= 4827 4821
+ 4176 1751
+ 369 4818
+ 349 4830
+ 348 4831
= 4829 4832
+ 55 4176
+ 4834 1756
+ 55 4832
= 4835 4836
imp 4833 4837
imp 519 4838
+ 4186 1764
= 4840 8
+ 55 4186
+ 4842 1768
= 4843 534
imp 4841 4844
imp 519 4845
all 4846
+ 4195 1776
= 4848 8
+ 55 4195
+ 4850 1780
= 4851 217
imp 4849 4852
imp 539 4853
all 4854
all 4855
+ 55 4205
+ 4857 433
= 4858 217
imp 4207 4859
imp 539 4860
all 4861
all 4862
all 4863
spec 568 4171 581
spec 4864 1744 4865
spec 4856 54 4866
spec 4847 4821 4867
spec 4839 0 4868
mp 519 4869 587
+ 730 1743
= 4871 4820
+ 741 1750
= 4873 4831
+ 4222 1809
+ 55 4831
= 4875 4876
imp 4874 4877
imp 519 4878
+ 755 1763
= 4880 8
+ 4228 1818
= 4882 534
imp 4881 4883
imp 519 4884
all 4885
+ 770 1775
= 4887 8
+ 4234 1827
= 4889 217
imp 4888 4890
imp 539 4891
all 4892
all 4893
spec 4248 1743 4249
spec 4894 54 4895
spec 4886 4820 4896
spec 4879 8 4897
mp 519 4898 587
+ 729 729
= 4900 4819
+ 740 740
= 4902 4830
+ 853 1852
+ 55 4830
= 4904 4905
imp 4903 4906
imp 590 4907
+ 754 754
= 4909 8
+ 861 1859
= 4911 534
imp 4910 4912
imp 590 4913
all 4914
+ 769 769
= 4916 8
+ 870 1867
= 4918 217
imp 4917 4919
imp 602 4920
all 4921
all 4922
spec 1370 729 1371
spec 4923 54 4924
spec 4915 4819 4925
spec 4908 20 4926
mp 590 4927 632
+ 54 54
= 4929 4818
+ 894 894
+ 51 4818
= 4931 4932
imp 4930 4933
imp 368 4934
= 4929 8
= 4931 401
imp 4936 4937
imp 368 4938
all 4939
= 4931 217
imp 4936 4941
imp 406 4942
all 4943
all 4944
spec 2257 54 2258
spec 4945 1 4946
spec 4940 4818 4947
spec 4935 96 4948
mp 368 4949 468
= 4929 0
s 518
= 4952 147
refl 4952
law 4954
subst 4953 518 54 587 4955
addS 54 1
law 4957
subst 4951 4952 4818 4956 4958
mp 4930 4950 4959
mp 4901 4928 4960
mp 4872 4899 4961
mp 4828 4870 4962
= 4807 4825
+ 1736 4176
= 4759 4965
+ 4965 0
= 4760 4967
imp 1905 4968
imp 4966 4969
= 4775 8
= 4776 11
imp 642 4972
imp 4971 4973
all 4974
+ 111 54
+ 4976 96
= 4977 8
+ 4977 20
= 4979 11
imp 187 4980
imp 4978 4981
all 4982
all 4983
spec 194 4807 257
spec 4984 130 4985
spec 4975 4825 4986
spec 4970 1745 4987
= 4759 0
+ 4172 3107
+ 4171 1065
= 4991 4171
+ 4176 1071
= 4993 4176
+ 4180 3113
= 4995 4834
imp 4994 4996
imp 590 4997
+ 4186 1082
= 4999 8
+ 4189 3120
= 5001 534
imp 5000 5002
imp 590 5003
all 5004
+ 4195 1095
= 5006 8
+ 4198 3128
= 5008 217
imp 5007 5009
imp 602 5010
all 5011
all 5012
+ 4208 610
= 5014 217
imp 4207 5015
imp 602 5016
all 5017
all 5018
all 5019
spec 625 4171 626
spec 5020 1065 5021
spec 5013 54 5022
spec 5005 4171 5023
spec 4998 0 5024
mp 590 5025 632
+ 4222 1130
= 5027 4222
imp 3808 5028
imp 519 5029
+ 4228 1138
= 5031 534
imp 3814 5032
imp 519 5033
all 5034
+ 4234 1147
= 5036 217
imp 3821 5037
imp 539 5038
all 5039
all 5040
spec 4248 1064 4249
spec 5041 54 5042
spec 5035 730 5043
spec 5030 8 5044
mp 519 5045 587
mp 3806 5046 3853
mp 4992 5026 5047
= 234 4172
= 4758 4258
= 4759 4260
imp 88 5051
imp 5050 5052
= 4774 8
= 4775 11
imp 187 5055
imp 5054 5056
all 5057
= 4976 8
+ 4976 20
= 5060 11
imp 187 5061
imp 5059 5062
all 5063
all 5064
spec 194 234 257
spec 5065 0 5066
spec 5058 4172 5067
spec 5053 3107 5068
= 4758 0
+ 1929 732
+ 1928 731
= 5072 4171
+ 1933 742
= 5074 4176
+ 1936 748
= 5076 4180
imp 5075 5077
imp 368 5078
+ 1941 756
= 5080 8
+ 1944 762
= 5082 401
imp 5081 5083
imp 368 5084
all 5085
+ 1950 771
= 5087 8
+ 1953 777
= 5089 217
imp 5088 5090
imp 406 5091
all 5092
all 5093
spec 1971 731 1972
spec 5094 1 5095
spec 5086 4171 5096
spec 5079 0 5097
mp 368 5098 468
+ 1064 730
= 5100 730
+ 1070 741
= 5102 741
+ 1982 808
= 5104 4222
imp 5103 5105
imp 519 5106
+ 1081 755
= 5108 8
+ 1989 816
= 5110 534
imp 5109 5111
imp 519 5112
all 5113
+ 1094 770
= 5115 8
+ 1997 825
= 5117 217
imp 5116 5118
imp 539 5119
all 5120
all 5121
spec 2013 730 2014
spec 5122 54 5123
spec 5114 730 5124
spec 5107 8 5125
mp 519 5126 587
+ 1174 853
= 5128 853
imp 3030 5129
imp 368 5130
+ 1182 861
= 5132 401
imp 3036 5133
imp 368 5134
all 5135
+ 1191 870
= 5137 217
imp 3043 5138
imp 406 5139
all 5140
all 5141
spec 2050 729 2051
spec 5142 1 5143
spec 5136 729 5144
spec 5131 20 5145
mp 368 5146 468
mp 3028 5147 3081
mp 5101 5127 5148
mp 5073 5099 5149
= 4758 2082
imp 954 5151
imp 2081 5152
= 4774 11
imp 954 5154
imp 186 5155
all 5156
spec 2094 54 2095
spec 5157 1929 5158
spec 5153 732 5159
mp 2079 5160 2147
mp 929 5161 996
subst 5070 5071 4172 5150 5162
mp 5049 5069 5163
mp 3199 5164 3239
subst 4989 4990 4825 5048 5165
mp 4964 4988 5166
mp 1901 5167 2282
subst 4824 4826 4822 4963 5168
refl 4808
law 5170
subst 4823 4808 4822 5169 5171
+ 4822 1066
+ 4821 1065
= 5174 4821
+ 4832 1071
= 5176 4832
+ 4836 1074
= 5178 4836
imp 5177 5179
imp 519 5180
+ 388 4818
+ 373 5182
+ 349 5183
+ 5184 1082
= 5185 8
+ 55 5184
+ 5187 1086
= 5188 534
imp 5186 5189
imp 519 5190
all 5191
+ 407 4818
+ 392 5193
+ 373 5194
+ 5195 1095
= 5196 8
+ 55 5195
+ 5198 1099
= 5199 217
imp 5197 5200
imp 539 5201
all 5202
all 5203
+ 426 4818
+ 411 5205
+ 392 5206
+ 5207 96
= 5208 8
+ 55 5207
+ 5210 433
= 5211 217
imp 5209 5212
imp 539 5213
all 5214
all 5215
all 5216
spec 568 4821 581
spec 5217 1065 5218
spec 5204 54 5219
spec 5192 4821 5220
spec 5181 0 5221
mp 519 5222 587
+ 4820 1064
= 5224 4820
+ 4831 1070
= 5226 4831
+ 4876 1130
= 5228 4876
imp 5227 5229
imp 519 5230
+ 5183 1081
= 5232 8
+ 55 5183
+ 5234 1138
= 5235 534
imp 5233 5236
imp 519 5237
all 5238
+ 5194 1094
= 5240 8
+ 55 5194
+ 5242 1147
= 5243 217
imp 5241 5244
imp 539 5245
all 5246
all 5247
+ 5206 96
= 5249 8
+ 55 5206
+ 5251 433
= 5252 217
imp 5250 5253
imp 539 5254
all 5255
all 5256
all 5257
spec 568 4820 581
spec 5258 1064 5259
spec 5248 54 5260
spec 5239 4820 5261
spec 5231 8 5262
mp 519 5263 587
+ 4819 357
= 5265 4819
+ 4830 370
= 5267 4830
+ 4905 1174
= 5269 4905
imp 5268 5270
imp 519 5271
+ 5182 389
= 5273 8
+ 55 5182
+ 5275 1182
= 5276 534
imp 5274 5277
imp 519 5278
all 5279
+ 5193 408
= 5281 8
+ 55 5193
+ 5283 1191
= 5284 217
imp 5282 5285
imp 539 5286
all 5287
all 5288
+ 5205 96
= 5290 8
+ 55 5205
+ 5292 433
= 5293 217
imp 5291 5294
imp 539 5295
all 5296
all 5297
all 5298
spec 568 4819 581
spec 5299 357 5300
spec 5289 54 5301
spec 5280 4819 5302
spec 5272 20 5303
mp 519 5304 587
+ 4818 1
= 5306 4818
+ 4932 591
= 5308 4932
imp 5307 5309
imp 368 5310
= 5306 8
= 5308 401
imp 5312 5313
imp 368 5314
all 5315
= 5308 217
imp 5312 5317
imp 406 5318
all 5319
all 5320
+ 4818 96
= 5322 8
+ 4932 433
= 5324 217
imp 5323 5325
imp 406 5326
all 5327
all 5328
all 5329
spec 449 4818 462
spec 5330 1 5331
spec 5321 1 5332
spec 5316 4818 5333
spec 5311 96 5334
mp 368 5335 468
spec 3 4818 257
mp 5307 5336 5337
mp 5266 5305 5338
mp 5225 5264 5339
mp 5175 5223 5340
= 4809 4822
+ 1736 4832
= 4749 5343
+ 5343 0
= 4816 5345
imp 1248 5346
imp 5344 5347
= 4772 8
+ 4772 1
= 5350 11
imp 1248 5351
imp 5349 5352
all 5353
= 4794 8
+ 4794 20
= 5356 11
imp 187 5357
imp 5355 5358
all 5359
all 5360
spec 194 4809 257
spec 5361 1 5362
spec 5354 4822 5363
spec 5348 1066 5364
= 4749 0
+ 54 4756
+ 54 4748
= 5368 0
+ 732 2951
+ 731 2950
= 5371 4821
+ 742 2959
= 5373 4832
+ 748 2963
= 5375 4836
imp 5374 5376
imp 590 5377
+ 756 3257
= 5379 8
+ 762 3260
= 5381 534
imp 5380 5382
imp 590 5383
all 5384
+ 771 3266
= 5386 8
+ 777 3269
= 5388 217
imp 5387 5389
imp 602 5390
all 5391
all 5392
spec 3429 2950 3430
spec 5393 54 5394
spec 5385 4821 5395
spec 5378 0 5396
mp 590 5397 632
+ 808 3003
= 5399 4876
imp 4874 5400
imp 590 5401
+ 816 3304
= 5403 534
imp 4881 5404
imp 590 5405
all 5406
+ 825 3312
= 5408 217
imp 4888 5409
imp 602 5410
all 5411
all 5412
spec 2455 1743 2456
spec 5413 54 5414
spec 5407 4820 5415
spec 5402 8 5416
mp 590 5417 632
mp 4872 5418 4961
mp 5372 5398 5419
= 4756 2951
= 4748 0
= 5368 933
imp 5422 5423
imp 931 5424
= 4771 0
+ 54 4771
= 5427 11
imp 5426 5428
imp 937 5429
all 5430
spec 948 4756 949
spec 5431 732 5432
spec 5425 2951 5433
mp 929 5434 996
+ 51 2950
+ 5436 3107
+ 51 2959
+ 5438 3113
= 5439 2963
imp 3252 5440
imp 590 5441
+ 51 3257
+ 5443 3120
= 5444 534
imp 3259 5445
imp 590 5446
all 5447
+ 51 3266
+ 5449 3128
= 5450 217
imp 3268 5451
imp 602 5452
all 5453
all 5454
+ 51 3277
+ 5456 610
= 5457 217
imp 3279 5458
imp 602 5459
all 5460
all 5461
all 5462
spec 625 2950 626
spec 5463 1065 5464
spec 5455 54 5465
spec 5448 2950 5466
spec 5442 0 5467
mp 590 5468 632
mp 3250 5469 3365
= 4755 5436
+ 347 2959
= 4747 5472
+ 5472 0
= 4748 5474
imp 88 5475
imp 5473 5476
= 4770 8
= 4771 11
imp 187 5479
imp 5478 5480
all 5481
= 4792 8
+ 4792 20
= 5484 11
imp 187 5485
imp 5483 5486
all 5487
all 5488
spec 194 4755 257
spec 5489 0 5490
spec 5482 5436 5491
spec 5477 3107 5492
= 4747 0
+ 360 4172
+ 359 4171
= 5496 2950
+ 372 4176
= 5498 2959
+ 381 4180
= 5500 5438
imp 5499 5501
imp 368 5502
+ 391 4186
= 5504 8
+ 398 4189
= 5506 401
imp 5505 5507
imp 368 5508
all 5509
+ 410 4195
= 5511 8
+ 417 4198
= 5513 217
imp 5512 5514
imp 406 5515
all 5516
all 5517
spec 440 4171 463
spec 5518 1 5519
spec 5510 2950 5520
spec 5503 0 5521
mp 368 5522 468
+ 474 4222
= 5524 3003
imp 3712 5525
imp 590 5526
+ 483 4228
= 5528 534
imp 3718 5529
imp 590 5530
all 5531
+ 492 4234
= 5533 217
imp 3725 5534
imp 602 5535
all 5536
all 5537
spec 2672 730 2673
spec 5538 54 5539
spec 5532 1743 5540
spec 5527 8 5541
mp 590 5542 632
mp 3710 5543 3757
mp 5497 5523 5544
= 4747 643
imp 3765 5546
imp 641 5547
= 4770 11
imp 1905 5549
imp 647 5550
all 5551
spec 659 9 660
spec 5552 360 5553
spec 5548 4172 5554
mp 639 5555 724
mp 4257 5556 4346
subst 5494 5495 5436 5545 5557
mp 5471 5493 5558
mp 3199 5559 3239
subst 5422 5437 2951 5470 5560
mp 5421 5435 5561
subst 5369 5370 4822 5420 5562
spec 197 4756 257
subst 5366 5367 4822 5563 5564
mp 5342 5365 5565
mp 1244 5566 1600
subst 4817 5173 4822 5341 5567
subst 4817 4822 4808 5172 5568
mp 4814 4815 5569
intro 5570
mp 4769 4812 5571
+ 4759 0
= 5573 4747
imp 5574 83
all 5575
imp 5576 83
+ 4775 0
= 5578 4770
imp 5579 83
all 5580
imp 5581 83
+ 4770 8
= 4781 5583
imp 5584 83
all 5585
imp 5586 83
imp 1666 5587
imp 5582 5588
+ 4977 0
= 5590 4792
imp 5591 83
all 5592
imp 5593 83
+ 4979 0
+ 4792 8
= 5595 5596
imp 5597 83
all 5598
imp 5599 83
imp 92 5600
imp 5594 5601
all 5602
+ 207 54
+ 5604 111
+ 5605 0
= 5606 96
imp 5607 83
all 5608
imp 5609 83
+ 5605 20
+ 5611 0
= 5612 119
imp 5613 83
all 5614
imp 5615 83
imp 92 5616
imp 5610 5617
all 5618
all 5619
spec 128 4807 257
spec 5620 4755 5621
spec 5603 130 5622
spec 5589 0 5623
= 11 130
imp 5625 83
all 5626
imp 5627 83
+ 4758 0
= 5629 96
imp 5630 83
all 5631
imp 5632 83
+ 4774 0
= 5634 111
imp 5635 83
all 5636
imp 5637 83
= 5578 2823
imp 5639 83
all 5640
imp 5641 83
imp 92 5642
imp 5638 5643
+ 4976 0
= 5645 207
imp 5646 83
all 5647
imp 5648 83
+ 5060 0
= 5650 1611
imp 5651 83
all 5652
imp 5653 83
imp 92 5654
imp 5649 5655
all 5656
+ 5604 0
= 5658 96
imp 5659 83
all 5660
imp 5661 83
+ 5604 20
+ 5663 0
= 5664 119
imp 5665 83
all 5666
imp 5667 83
imp 92 5668
imp 5662 5669
all 5670
all 5671
spec 128 234 257
spec 5672 20 5673
spec 5657 0 5674
spec 5644 9 5675
= 5634 8
imp 5677 83
all 5678
imp 5679 83
imp 5070 5680
spec 94 234 257
spec 5681 20 5682
mp 235 5683 257
mp 5633 5676 5684
spec 93 9 3607
mp 253 5686 257
mp 5628 5685 5687
mp 5577 5624 5688
mp 2873 5689 257
mp 4765 5572 5690
mp 4754 4757 5691
intro 5692
mp 2874 2888 5693
mp 2878 2887 5694
+ 4759 96
s 5696
+ 5697 0
= 5698 5696
imp 5699 83
all 5700
imp 5701 83
+ 4807 20
spec 143 5703 257
+ 4747 9
+ 5705 0
= 5706 5696
imp 5707 83
all 5708
imp 5709 83
= 5698 5705
imp 5711 83
all 5712
imp 5713 83
+ 4775 111
s 5715
+ 5716 0
+ 4770 130
= 5717 5718
imp 5719 83
all 5720
imp 5721 83
+ 5718 0
= 5723 8
imp 5724 83
all 5725
imp 5726 83
= 5717 8
imp 5728 83
all 5729
imp 5730 83
imp 5727 5731
imp 5722 5732
+ 4977 207
s 5734
+ 5735 0
= 5736 20
imp 5737 83
all 5738
imp 5739 83
= 5736 8
imp 5741 83
all 5742
imp 5743 83
imp 92 5744
imp 5740 5745
all 5746
+ 4755 147
s 5703
spec 109 5749 257
spec 5747 5748 5750
spec 5733 5703 5751
+ 5749 1
= 5753 5748
spec 5712 1 257
+ 5697 1
= 5756 0
= 0 5705
= 5705 0
+ 5436 3676
+ 2950 731
= 5761 4821
+ 2959 742
= 5763 4832
+ 5438 3682
= 5765 4836
imp 5764 5766
imp 590 5767
+ 3257 756
= 5769 8
+ 5443 3689
= 5771 534
imp 5770 5772
imp 590 5773
all 5774
+ 3266 771
= 5776 8
+ 5449 3697
= 5778 217
imp 5777 5779
imp 602 5780
all 5781
all 5782
spec 5463 731 5464
spec 5783 54 5784
spec 5775 4821 5785
spec 5768 0 5786
mp 590 5787 632
+ 1743 730
= 5789 4820
+ 1750 741
= 5791 4831
+ 3003 808
= 5793 4876
imp 5792 5794
imp 519 5795
+ 1763 755
= 5797 8
+ 3304 816
= 5799 534
imp 5798 5800
imp 519 5801
all 5802
+ 1775 770
= 5804 8
+ 3312 825
= 5806 217
imp 5805 5807
imp 539 5808
all 5809
all 5810
spec 3328 730 3329
spec 5811 54 5812
spec 5803 4820 5813
spec 5796 8 5814
mp 519 5815 587
+ 1852 853
= 5817 4905
imp 4903 5818
imp 519 5819
+ 1859 861
= 5821 534
imp 4910 5822
imp 519 5823
all 5824
+ 1867 870
= 5826 217
imp 4917 5827
imp 539 5828
all 5829
all 5830
spec 3357 729 3358
spec 5831 54 5832
spec 5825 4819 5833
spec 5820 20 5834
mp 519 5835 587
mp 4901 5836 4960
mp 5790 5816 5837
mp 5762 5788 5838
= 5705 5474
imp 3761 5840
imp 5473 5841
= 5718 11
imp 3765 5843
imp 5478 5844
all 5845
spec 5489 147 5490
spec 5846 5436 5847
spec 5842 3676 5848
mp 5471 5849 5558
mp 3760 5850 3866
subst 5759 5760 4822 5839 5851
refl 5748
law 5853
subst 5758 5748 4822 5852 5854
= 5749 4822
= 5697 5343
= 5756 5345
imp 1248 5858
imp 5857 5859
= 5716 8
+ 5716 1
= 5862 11
imp 1248 5863
imp 5861 5864
all 5865
= 5735 8
+ 5735 20
= 5868 11
imp 187 5869
imp 5867 5870
all 5871
all 5872
spec 194 5749 257
spec 5873 1 5874
spec 5866 4822 5875
spec 5860 1066 5876
= 5697 0
+ 54 5703
+ 54 5696
= 5880 0
= 5703 2951
= 5696 0
= 5880 933
imp 5883 5884
imp 931 5885
= 5715 0
+ 54 5715
= 5888 11
imp 5887 5889
imp 937 5890
all 5891
spec 948 5703 949
spec 5892 732 5893
spec 5886 2951 5894
mp 929 5895 996
+ 4825 360
+ 4171 359
= 5898 2950
+ 4176 372
= 5900 2959
+ 4834 381
= 5902 2963
imp 5901 5903
imp 519 5904
+ 4186 391
= 5906 8
+ 4842 398
= 5908 534
imp 5907 5909
imp 519 5910
all 5911
+ 4195 410
= 5913 8
+ 4850 417
= 5915 217
imp 5914 5916
imp 539 5917
all 5918
all 5919
spec 4864 359 4865
spec 5920 54 5921
spec 5912 2950 5922
spec 5905 0 5923
mp 519 5924 587
+ 4222 474
= 5926 3003
imp 2185 5927
imp 519 5928
+ 4228 483
= 5930 534
imp 2191 5931
imp 519 5932
all 5933
+ 4234 492
= 5935 217
imp 2198 5936
imp 539 5937
all 5938
all 5939
spec 4248 358 4249
spec 5940 54 5941
spec 5934 1743 5942
spec 5929 8 5943
mp 519 5944 587
mp 2183 5945 2265
mp 5899 5925 5946
= 5696 4967
imp 268 5948
imp 4966 5949
= 5715 11
imp 932 5951
imp 4971 5952
all 5953
spec 4984 20 4985
spec 5954 4825 5955
spec 5950 360 5956
mp 4964 5957 5166
mp 639 5958 724
subst 5883 5897 2951 5947 5959
mp 5882 5896 5960
subst 5881 5370 4822 5420 5961
spec 197 5703 257
subst 5878 5879 4822 5962 5963
mp 5856 5877 5964
mp 1244 5965 1600
subst 5757 5173 4822 5341 5966
subst 5757 4822 5748 5855 5967
mp 5754 5755 5968
intro 5969
mp 5714 5752 5970
+ 4747 0
= 5972 4759
imp 5973 83
all 5974
imp 5975 83
+ 4770 0
= 5977 4775
imp 5978 83
all 5979
imp 5980 83
+ 4775 8
= 5723 5982
imp 5983 83
all 5984
imp 5985 83
imp 166 5986
imp 5981 5987
+ 4792 0
= 5989 4977
imp 5990 83
all 5991
imp 5992 83
+ 5484 0
+ 4977 8
= 5994 5995
imp 5996 83
all 5997
imp 5998 83
imp 92 5999
imp 5993 6000
all 6001
+ 206 273
+ 6003 0
= 6004 96
imp 6005 83
all 6006
imp 6007 83
+ 6003 20
+ 6009 0
= 6010 119
imp 6011 83
all 6012
imp 6013 83
imp 92 6014
imp 6008 6015
all 6016
all 6017
spec 128 4755 257
spec 6018 4807 6019
spec 6002 147 6020
spec 5988 20 6021
= 97 4758
imp 6023 83
all 6024
imp 6025 83
= 112 4774
imp 6027 83
all 6028
imp 6029 83
+ 4774 8
= 5977 6031
imp 6032 83
all 6033
imp 6034 83
imp 2873 6035
imp 6030 6036
= 1618 4976
imp 6038 83
all 6039
imp 6040 83
+ 4976 8
= 1623 6042
imp 6043 83
all 6044
imp 6045 83
imp 92 6046
imp 6041 6047
all 6048
spec 1645 234 1646
spec 6049 9 6050
spec 6037 0 6051
= 20 234
spec 4076 234 4077
= 0 4758
refl 234
law 6056
subst 6055 234 20 257 6057
mp 6053 6054 6058
mp 6026 6052 6059
imp 3765 2873
spec 94 9 257
spec 6061 0 6062
subst 247 0 9 257 4086
mp 3761 6063 6064
mp 166 6060 6065
mp 5976 6022 6066
mp 3621 6067 257
mp 5710 5971 6068
mp 5702 5704 6069
intro 6070
mp 3622 3624 6071
mp 105 5695 6072
intro 6073
+ 96 4758
+ 6075 111
s 6076
+ 6077 0
= 6078 6076
imp 6079 83
all 6080
imp 6081 83
+ 20 234
+ 6083 96
spec 143 6084 257
+ 228 96
+ 6086 130
+ 6087 0
= 6088 6076
imp 6089 83
all 6090
imp 6091 83
= 6078 6087
imp 6093 83
all 6094
imp 6095 83
+ 111 4774
+ 6097 207
s 6098
+ 6099 0
+ 273 111
+ 6101 336
= 6100 6102
imp 6103 83
all 6104
imp 6105 83
+ 6102 0
= 6107 8
imp 6108 83
all 6109
imp 6110 83
= 6100 8
imp 6112 83
all 6113
imp 6114 83
imp 6111 6115
imp 6106 6116
+ 207 4976
+ 6118 206
s 6119
+ 6120 0
= 6121 20
imp 6122 83
all 6123
imp 6124 83
= 6121 8
imp 6126 83
all 6127
imp 6128 83
imp 92 6129
imp 6125 6130
all 6131
+ 336 20
+ 6133 9
s 6084
spec 109 6135 257
spec 6132 6134 6136
spec 6117 6084 6137
+ 6135 1
= 6139 6134
spec 6094 1 257
+ 6077 1
= 6142 0
+ 349 4818
+ 348 6144
+ 1736 6145
+ 51 6146
= 0 6087
= 6087 0
+ 353 4172
+ 352 4171
= 6151 6146
+ 379 4176
+ 373 4818
+ 349 6154
+ 348 6155
= 6153 6156
+ 384 4180
+ 51 6156
= 6158 6159
imp 6157 6160
imp 368 6161
+ 1080 4186
= 6163 8
+ 1085 4189
= 6165 401
imp 6164 6166
imp 368 6167
all 6168
+ 1093 4195
= 6170 8
+ 1098 4198
= 6172 217
imp 6171 6173
imp 406 6174
all 6175
all 6176
spec 1119 4171 1120
spec 6177 1 6178
spec 6169 6146 6179
spec 6162 0 6180
mp 368 6181 468
+ 351 730
= 6183 6145
+ 378 741
= 6185 6155
+ 477 4222
+ 55 6155
= 6187 6188
imp 6186 6189
imp 590 6190
+ 1079 755
= 6192 8
+ 1137 4228
= 6194 534
imp 6193 6195
imp 590 6196
all 6197
+ 1092 770
= 6199 8
+ 1146 4234
= 6201 217
imp 6200 6202
imp 602 6203
all 6204
all 6205
+ 1156 610
= 6207 217
imp 1155 6208
imp 602 6209
all 6210
all 6211
all 6212
spec 625 351 626
spec 6213 730 6214
spec 6206 54 6215
spec 6198 6145 6216
spec 6191 8 6217
mp 590 6218 632
+ 350 729
= 6220 6144
+ 374 740
= 6222 6154
+ 525 853
+ 55 6154
= 6224 6225
imp 6223 6226
imp 519 6227
+ 393 754
= 6229 8
+ 1181 861
= 6231 534
imp 6230 6232
imp 519 6233
all 6234
+ 412 769
= 6236 8
+ 1190 870
= 6238 217
imp 6237 6239
imp 539 6240
all 6241
all 6242
spec 1207 729 1208
spec 6243 54 6244
spec 6235 6144 6245
spec 6228 20 6246
mp 519 6247 587
+ 592 894
+ 55 4818
= 6249 6250
imp 4930 6251
imp 519 6252
= 6249 534
imp 4936 6254
imp 519 6255
all 6256
= 6249 217
imp 4936 6258
imp 539 6259
all 6260
all 6261
spec 1233 54 1234
spec 6262 54 6263
spec 6257 4818 6264
spec 6253 96 6265
mp 519 6266 587
mp 4930 6267 4959
mp 6221 6248 6268
mp 6184 6219 6269
mp 6152 6182 6270
= 6133 353
= 6086 1246
= 6087 1249
imp 3765 6274
imp 6273 6275
= 6101 8
= 6102 11
imp 1905 6278
imp 6277 6279
all 6280
s 206
+ 6282 207
= 6283 8
+ 6283 20
= 6285 11
imp 187 6286
imp 6284 6287
all 6288
all 6289
spec 194 6133 257
spec 6290 9 6291
spec 6281 353 6292
spec 6276 4172 6293
= 6086 0
+ 363 360
+ 362 359
= 6297 352
+ 376 372
= 6299 379
+ 382 381
= 6301 384
imp 6300 6302
imp 368 6303
+ 395 391
= 6305 8
+ 399 398
= 6307 401
imp 6306 6308
imp 368 6309
all 6310
+ 414 410
= 6312 8
+ 418 417
= 6314 217
imp 6313 6315
imp 406 6316
all 6317
all 6318
+ 388 4381
+ 6320 96
= 6321 8
+ 51 6320
+ 6323 433
= 6324 217
imp 6322 6325
imp 406 6326
all 6327
all 6328
all 6329
spec 449 362 462
spec 6330 359 6331
spec 6319 1 6332
spec 6311 352 6333
spec 6304 0 6334
mp 368 6335 468
+ 361 358
= 6337 351
+ 375 371
= 6339 378
+ 475 474
= 6341 477
imp 6340 6342
imp 368 6343
+ 394 390
= 6345 8
+ 484 483
= 6347 401
imp 6346 6348
imp 368 6349
all 6350
+ 413 409
= 6352 8
+ 493 492
= 6354 217
imp 6353 6355
imp 406 6356
all 6357
all 6358
+ 51 4381
+ 6360 433
= 6361 217
imp 4425 6362
imp 406 6363
all 6364
all 6365
all 6366
spec 449 361 462
spec 6367 358 6368
spec 6359 1 6369
spec 6351 351 6370
spec 6344 8 6371
mp 368 6372 468
+ 523 522
= 6374 525
imp 1173 6375
imp 590 6376
+ 532 531
= 6378 534
imp 1180 6379
imp 590 6380
all 6381
+ 543 542
= 6383 217
imp 1189 6384
imp 602 6385
all 6386
all 6387
+ 4455 610
= 6389 217
imp 1199 6390
imp 602 6391
all 6392
all 6393
all 6394
spec 625 350 626
spec 6395 357 6396
spec 6388 54 6397
spec 6382 350 6398
spec 6377 20 6399
mp 590 6400 632
mp 1171 6401 1240
mp 6338 6373 6402
mp 6298 6336 6403
+ 347 376
= 228 6405
+ 6405 0
= 6086 6407
imp 268 6408
imp 6406 6409
= 273 8
= 6101 11
imp 932 6412
imp 6411 6413
all 6414
= 6282 8
+ 6282 20
= 6417 11
imp 187 6418
imp 6416 6419
all 6420
all 6421
spec 194 336 257
spec 6422 20 6423
spec 6415 363 6424
spec 6410 360 6425
mp 638 6426 1058
mp 639 6427 724
subst 6295 6296 353 6404 6428
mp 6272 6294 6429
mp 4257 6430 4346
subst 6149 6150 6147 6271 6431
refl 6134
law 6433
subst 6148 6134 6147 6432 6434
+ 6147 1066
+ 6146 1065
= 6437 6146
+ 6156 1071
= 6439 6156
+ 6159 1074
= 6441 6159
imp 6440 6442
imp 368 6443
+ 392 4818
+ 373 6445
+ 349 6446
+ 6447 1082
= 6448 8
+ 51 6447
+ 6450 1086
= 6451 401
imp 6449 6452
imp 368 6453
all 6454
+ 411 4818
+ 392 6456
+ 373 6457
+ 6458 1095
= 6459 8
+ 51 6458
+ 6461 1099
= 6462 217
imp 6460 6463
imp 406 6464
all 6465
all 6466
+ 1106 4818
+ 411 6468
+ 392 6469
+ 6470 96
= 6471 8
+ 51 6470
+ 6473 433
= 6474 217
imp 6472 6475
imp 406 6476
all 6477
all 6478
all 6479
spec 449 6146 462
spec 6480 1065 6481
spec 6467 1 6482
spec 6455 6146 6483
spec 6444 0 6484
mp 368 6485 468
+ 6145 1064
= 6487 6145
+ 6155 1070
= 6489 6155
+ 6188 1130
= 6491 6188
imp 6490 6492
imp 519 6493
+ 6446 1081
= 6495 8
+ 55 6446
+ 6497 1138
= 6498 534
imp 6496 6499
imp 519 6500
all 6501
+ 6457 1094
= 6503 8
+ 55 6457
+ 6505 1147
= 6506 217
imp 6504 6507
imp 539 6508
all 6509
all 6510
+ 6469 96
= 6512 8
+ 55 6469
+ 6514 433
= 6515 217
imp 6513 6516
imp 539 6517
all 6518
all 6519
all 6520
spec 568 6145 581
spec 6521 1064 6522
spec 6511 54 6523
spec 6502 6145 6524
spec 6494 8 6525
mp 519 6526 587
+ 6144 357
= 6528 6144
+ 6154 370
= 6530 6154
+ 6225 1174
= 6532 6225
imp 6531 6533
imp 519 6534
+ 6445 389
= 6536 8
+ 55 6445
+ 6538 1182
= 6539 534
imp 6537 6540
imp 519 6541
all 6542
+ 6456 408
= 6544 8
+ 55 6456
+ 6546 1191
= 6547 217
imp 6545 6548
imp 539 6549
all 6550
all 6551
+ 6468 96
= 6553 8
+ 55 6468
+ 6555 433
= 6556 217
imp 6554 6557
imp 539 6558
all 6559
all 6560
all 6561
spec 568 6144 581
spec 6562 357 6563
spec 6552 54 6564
spec 6543 6144 6565
spec 6535 20 6566
mp 519 6567 587
+ 6250 591
= 6569 6250
imp 5307 6570
imp 519 6571
= 6569 534
imp 5312 6573
imp 519 6574
all 6575
= 6569 217
imp 5312 6577
imp 539 6578
all 6579
all 6580
+ 6250 433
= 6582 217
imp 5323 6583
imp 539 6584
all 6585
all 6586
all 6587
spec 568 4818 581
spec 6588 1 6589
spec 6581 54 6590
spec 6576 4818 6591
spec 6572 96 6592
mp 519 6593 587
mp 5307 6594 5337
mp 6529 6568 6595
mp 6488 6527 6596
mp 6438 6486 6597
= 6135 6147
+ 347 6156
= 6077 6600
+ 6600 0
= 6142 6602
imp 1248 6603
imp 6601 6604
= 6099 8
+ 6099 1
= 6607 11
imp 1248 6608
imp 6606 6609
all 6610
= 6120 8
+ 6120 20
= 6613 11
imp 187 6614
imp 6612 6615
all 6616
all 6617
spec 194 6135 257
spec 6618 1 6619
spec 6611 6147 6620
spec 6605 1066 6621
= 6077 0
+ 54 6084
+ 54 6076
= 6625 0
+ 732 1738
+ 731 1737
= 6628 6146
+ 742 1753
= 6630 6156
+ 748 1758
= 6632 6159
imp 6631 6633
imp 368 6634
+ 756 2297
= 6636 8
+ 762 2300
= 6638 401
imp 6637 6639
imp 368 6640
all 6641
+ 771 2306
= 6643 8
+ 777 2309
= 6645 217
imp 6644 6646
imp 406 6647
all 6648
all 6649
spec 797 1737 798
spec 6650 1 6651
spec 6642 6146 6652
spec 6635 0 6653
mp 368 6654 468
+ 730 351
= 6656 6145
+ 741 378
= 6658 6155
+ 808 1811
= 6660 6188
imp 6659 6661
imp 590 6662
+ 755 1079
= 6664 8
+ 816 2337
= 6666 534
imp 6665 6667
imp 590 6668
all 6669
+ 770 1092
= 6671 8
+ 825 2343
= 6673 217
imp 6672 6674
imp 602 6675
all 6676
all 6677
spec 2455 351 2456
spec 6678 54 6679
spec 6670 6145 6680
spec 6663 8 6681
mp 590 6682 632
+ 729 350
= 6684 6144
+ 740 374
= 6686 6154
+ 853 525
= 6688 6225
imp 6687 6689
imp 590 6690
+ 754 393
= 6692 8
+ 861 1181
= 6694 534
imp 6693 6695
imp 590 6696
all 6697
+ 769 412
= 6699 8
+ 870 1190
= 6701 217
imp 6700 6702
imp 602 6703
all 6704
all 6705
spec 1370 350 1371
spec 6706 54 6707
spec 6698 6144 6708
spec 6691 20 6709
mp 590 6710 632
+ 894 592
= 6712 6250
imp 4930 6713
imp 590 6714
= 6712 534
imp 4936 6716
imp 590 6717
all 6718
= 6712 217
imp 4936 6720
imp 602 6721
all 6722
all 6723
spec 917 54 918
spec 6724 54 6725
spec 6719 4818 6726
spec 6715 96 6727
mp 590 6728 632
mp 4930 6729 4959
mp 6685 6711 6730
mp 6657 6683 6731
mp 6629 6655 6732
= 6084 1738
= 6076 0
= 6625 933
imp 6735 6736
imp 931 6737
= 6098 0
+ 54 6098
= 6740 11
imp 6739 6741
imp 937 6742
all 6743
spec 948 6084 949
spec 6744 732 6745
spec 6738 1738 6746
mp 929 6747 996
+ 5436 736
+ 2950 735
= 6750 1737
+ 2959 745
= 6752 1753
+ 5438 749
= 6754 1758
imp 6753 6755
imp 368 6756
+ 3257 759
= 6758 8
+ 5443 763
= 6760 401
imp 6759 6761
imp 368 6762
all 6763
+ 3266 774
= 6765 8
+ 5449 778
= 6767 217
imp 6766 6768
imp 406 6769
all 6770
all 6771
+ 5456 433
= 6773 217
imp 3279 6774
imp 406 6775
all 6776
all 6777
all 6778
spec 449 2950 462
spec 6779 735 6780
spec 6772 1 6781
spec 6764 1737 6782
spec 6757 0 6783
mp 368 6784 468
+ 1743 734
= 6786 351
+ 1750 744
= 6788 378
+ 3003 809
= 6790 1811
imp 6789 6791
imp 519 6792
+ 1763 758
= 6794 8
+ 3304 817
= 6796 534
imp 6795 6797
imp 519 6798
all 6799
+ 1775 773
= 6801 8
+ 3312 826
= 6803 217
imp 6802 6804
imp 539 6805
all 6806
all 6807
spec 3328 734 3329
spec 6808 54 6809
spec 6800 351 6810
spec 6793 8 6811
mp 519 6812 587
+ 1852 854
= 6814 525
imp 852 6815
imp 519 6816
+ 1859 862
= 6818 534
imp 860 6819
imp 519 6820
all 6821
+ 1867 871
= 6823 217
imp 869 6824
imp 539 6825
all 6826
all 6827
spec 3357 733 3358
spec 6828 54 6829
spec 6822 350 6830
spec 6817 20 6831
mp 519 6832 587
mp 850 6833 924
mp 6787 6813 6834
mp 6751 6785 6835
= 6083 5436
= 6075 5472
= 6076 5474
imp 932 6839
imp 6838 6840
= 6097 8
= 6098 11
imp 938 6843
imp 6842 6844
all 6845
= 6118 8
+ 6118 20
= 6848 11
imp 187 6849
imp 6847 6850
all 6851
all 6852
spec 194 6083 257
spec 6853 96 6854
spec 6846 5436 6855
spec 6841 736 6856
= 6075 0
= 6075 643
imp 5070 6859
imp 641 6860
= 4774 0
= 6097 11
imp 6862 6863
imp 647 6864
all 6865
spec 659 234 660
spec 6866 360 6867
spec 6861 4172 6868
mp 639 6869 724
mp 5049 6870 5163
subst 6858 5495 5436 5545 6871
mp 6837 6857 6872
mp 928 6873 1054
subst 6735 6749 1738 6836 6874
mp 6734 6748 6875
subst 6626 6627 6147 6733 6876
spec 197 6084 257
subst 6623 6624 6147 6877 6878
mp 6599 6622 6879
mp 1244 6880 1600
subst 6143 6436 6147 6598 6881
subst 6143 6147 6134 6435 6882
mp 6140 6141 6883
intro 6884
mp 6096 6138 6885
+ 6086 0
= 6887 6075
imp 6888 83
all 6889
imp 6890 83
+ 6101 0
= 6892 6097
imp 6893 83
all 6894
imp 6895 83
+ 6097 8
= 6107 6897
imp 6898 83
all 6899
imp 6900 83
imp 2873 6901
imp 6896 6902
+ 6283 0
= 6904 6118
imp 6905 83
all 6906
imp 6907 83
+ 6285 0
+ 6118 8
= 6909 6910
imp 6911 83
all 6912
imp 6913 83
imp 92 6914
imp 6908 6915
all 6916
s 425
+ 6918 206
+ 6919 0
= 6920 96
imp 6921 83
all 6922
imp 6923 83
+ 6919 20
+ 6925 0
= 6926 119
imp 6927 83
all 6928
imp 6929 83
imp 92 6930
imp 6924 6931
all 6932
all 6933
spec 128 6133 257
spec 6934 6083 6935
spec 6917 9 6936
spec 6903 96 6937
= 274 111
imp 6939 83
all 6940
imp 6941 83
= 6892 2823
imp 6943 83
all 6944
imp 6945 83
imp 263 6946
imp 6942 6947
+ 6282 0
= 6949 207
imp 6950 83
all 6951
imp 6952 83
+ 6417 0
= 6954 1611
imp 6955 83
all 6956
imp 6957 83
imp 92 6958
imp 6953 6959
all 6960
+ 6918 0
= 6962 96
imp 6963 83
all 6964
imp 6965 83
+ 6918 20
+ 6967 0
= 6968 119
imp 6969 83
all 6970
imp 6971 83
imp 92 6972
imp 6966 6973
all 6974
all 6975
spec 128 336 257
spec 6976 20 6977
spec 6961 20 6978
spec 6948 234 6979
mp 233 6980 257
mp 6026 6981 6059
mp 6891 6938 6982
mp 246 6983 257
mp 6092 6886 6984
mp 6082 6085 6985
intro 6986
mp 258 2881 6987
mp 252 257 6988
mp 253 6074 6989
intro 6990
imp 240 83
imp 263 83
= 10 111
imp 6994 83
all 6995
imp 6996 83
imp 6993 6997
spec 180 20 257
spec 6998 96 6999
+ 96 111
s 7001
+ 7002 0
= 7003 7001
imp 7004 83
all 7005
imp 7006 83
+ 20 96
spec 143 7008 257
= 6887 7001
imp 7010 83
all 7011
imp 7012 83
= 7003 6086
imp 7014 83
all 7015
imp 7016 83
+ 111 207
s 7018
+ 7019 0
= 7020 6101
imp 7021 83
all 7022
imp 7023 83
= 6892 8
imp 7025 83
all 7026
imp 7027 83
= 7020 8
imp 7029 83
all 7030
imp 7031 83
imp 7028 7032
imp 7024 7033
+ 207 206
s 7035
+ 7036 0
= 7037 20
imp 7038 83
all 7039
imp 7040 83
= 7037 8
imp 7042 83
all 7043
imp 7044 83
imp 92 7045
imp 7041 7046
all 7047
s 7008
spec 109 7049 257
spec 7048 6133 7050
spec 7034 7008 7051
+ 7049 1
= 7053 6133
spec 7015 1 257
+ 7002 1
= 7056 0
= 0 6086
refl 6133
law 7059
subst 7058 6133 353 6429 7060
= 7049 353
= 7002 1246
= 7056 1249
imp 1248 7064
imp 7063 7065
= 7019 8
+ 7019 1
= 7068 11
imp 1248 7069
imp 7067 7070
all 7071
= 7036 8
+ 7036 20
= 7074 11
imp 187 7075
imp 7073 7076
all 7077
all 7078
spec 194 7049 257
spec 7079 1 7080
spec 7072 353 7081
spec 7066 1066 7082
= 7002 0
+ 54 7008
+ 54 7001
= 7086 0
= 7008 1276
= 7001 0
= 7086 933
imp 7089 7090
imp 931 7091
= 7018 0
+ 54 7018
= 7094 11
imp 7093 7095
imp 937 7096
all 7097
spec 948 7008 949
spec 7098 732 7099
spec 7092 1276 7100
mp 929 7101 996
+ 360 736
+ 359 735
= 7104 1275
+ 372 745
= 7106 1281
+ 381 749
= 7108 1284
imp 7107 7109
imp 368 7110
+ 391 759
= 7112 8
+ 398 763
= 7114 401
imp 7113 7115
imp 368 7116
all 7117
+ 410 774
= 7119 8
+ 417 778
= 7121 217
imp 7120 7122
imp 406 7123
all 7124
all 7125
spec 440 735 463
spec 7126 1 7127
spec 7118 1275 7128
spec 7111 0 7129
mp 368 7130 468
+ 474 809
= 7132 1319
imp 2531 7133
imp 368 7134
+ 483 817
= 7136 401
imp 2538 7137
imp 368 7138
all 7139
+ 492 826
= 7141 217
imp 2546 7142
imp 406 7143
all 7144
all 7145
spec 509 734 510
spec 7146 1 7147
spec 7140 1274 7148
spec 7135 8 7149
mp 368 7150 468
mp 2529 7151 2588
mp 7105 7131 7152
= 7001 643
imp 932 7154
imp 641 7155
= 7018 11
imp 938 7157
imp 647 7158
all 7159
spec 659 96 660
spec 7160 360 7161
spec 7156 736 7162
mp 639 7163 724
mp 928 7164 1054
subst 7089 7103 1276 7153 7165
mp 7088 7102 7166
subst 7087 1277 353 1379 7167
spec 197 7008 257
subst 7084 7085 353 7168 7169
mp 7062 7083 7170
mp 1244 7171 1600
subst 7057 1067 353 1243 7172
subst 7057 353 6133 7061 7173
mp 7054 7055 7174
intro 7175
mp 7017 7052 7176
spec 6948 96 6979
mp 233 7178 257
mp 240 7179 257
mp 7013 7177 7180
mp 7007 7009 7181
intro 7182
mp 6992 7000 7183
mp 233 257 7184
mp 235 6991 7185
mp 256 257 7186
intro 7187
mp 255 4746 7188
intro 7189
dne 7190
intro 7191
imp 254 83
imp 248 7193
mp 254 257 257
intro 7195
intro 7196
mp 7194 257 7197
intro 7198
dne 7199
mp 254 7192 7200
intro 7201
mp 248 257 257
intro 7203
intro 7204
mp 7194 257 7205
intro 7206
dne 7207
mp 248 7202 7208
intro 7209
imp 242 83
imp 236 7211
mp 242 257 257
intro 7213
intro 7214
mp 7212 257 7215
intro 7216
dne 7217
mp 242 7210 7218
intro 7219
mp 236 257 257
intro 7221
intro 7222
mp 7212 257 7223
intro 7224
dne 7225
mp 236 7220 7226
intro 7227
intro 7228
intro 7229
gen 7230
gen 7231
gen 7232
gen 7233
intro 7234
* 425 8
+ 7236 207
* 206 8
+ 7238 111
+ 7237 7239
= 7240 0
* 208 0
+ 7242 210
+ 425 206
* 7244 8
+ 7245 304
= 7246 0
+ 70 210
* 96 8
+ 7249 304
+ 7249 0
= 7250 7251
refl 7248
law 7253
subst 7252 210 8 257 7254
+ 64 304
= 7246 7256
refl 7243
law 7258
subst 7257 208 20 257 7259
subst 7247 7248 217 7255 7260
* 0 207
* 0 206
+ 7263 7001
+ 7262 7264
= 0 7246
+ 7262 7263
+ 7267 7001
* 8 206
* 8 425
+ 7269 7270
+ 7271 0
+ 7270 0
+ 7269 7273
= 7272 7274
* 20 425
+ 7276 8
+ 7277 0
+ 7276 11
= 7278 7279
all 7280
spec 26 7262 257
spec 7281 7263 7282
spec 7275 7001 7283
+ 7267 210
+ 7271 304
= 7286 7272
+ 0 207
= 1618 7288
spec 18 111 257
spec 7289 96 7290
refl 7285
law 7292
subst 7287 210 7001 7291 7293
+ 0 304
= 7246 7295
= 7245 0
* 7035 0
+ 206 425
* 7299 8
= 7300 0
+ 214 212
+ 7238 7236
= 7303 0
+ 7262 212
+ 7269 7236
+ 7269 0
= 7306 7307
* 425 0
* 0 425
= 7309 7310
spec 66 206 257
spec 7311 0 7312
refl 7305
law 7314
subst 7308 212 7263 7313 7315
+ 0 7236
= 7303 7317
= 212 7263
spec 66 207 257
spec 7319 0 7320
refl 7302
law 7322
subst 7318 214 7262 7321 7323
subst 7304 7305 7267 7316 7324
* 7299 0
+ 212 7309
= 7326 7327
+ 425 8
* 7329 0
+ 7309 59
= 7330 7331
all 7332
spec 80 207 257
spec 7333 206 7334
spec 7328 0 7335
subst 7301 7302 7267 7325 7336
= 7245 64
+ 425 0
+ 0 425
= 7339 7340
spec 18 206 257
spec 7341 207 7342
refl 7242
law 7344
subst 7338 208 7035 7343 7345
subst 7297 7298 7267 7337 7346
subst 7296 7242 7267 7347 7259
subst 7247 7285 7268 7294 7348
subst 7247 7268 7265 7284 7349
subst 7266 7243 7265 7350 7259
+ 7263 111
+ 7262 96
+ 7352 7353
+ 7270 207
+ 7269 111
+ 7355 7356
= 7357 0
+ 7262 7001
+ 7263 7359
+ 7270 7307
= 7361 7274
v n8
* 20 7363
+ 7364 11
+ 7364 0
+ 8 7366
= 7365 7367
all 7368
spec 37 7263 257
spec 7369 7262 7370
spec 7362 7001 7371
+ 111 7353
+ 7263 7373
+ 207 7356
+ 7270 7375
= 7376 7273
= 7375 0
+ 7262 210
+ 7269 304
= 7380 7307
refl 7379
law 7382
subst 7381 210 7001 7291 7383
+ 207 7307
+ 7269 1618
= 7385 7386
+ 206 11
+ 8 1632
= 7388 7389
all 7390
spec 37 111 257
spec 7391 7262 7392
spec 7387 96 7393
subst 7378 7379 7359 7384 7394
refl 7374
law 7396
subst 7377 7373 7359 7395 7397
+ 7355 0
+ 7270 1618
= 7399 7400
+ 7364 8
+ 7402 0
= 7403 7365
all 7404
spec 26 7263 257
spec 7405 111 7406
spec 7401 7353 7407
subst 7358 7374 7360 7398 7408
subst 7358 7360 7265 7372 7409
+ 7352 215
+ 7355 7239
= 7412 7399
+ 0 111
= 7239 7414
refl 215
law 7416
subst 7415 214 7262 7321 7417
refl 7411
law 7419
subst 7413 215 7353 7418 7420
+ 0 7239
= 7240 7422
= 7237 7288
refl 213
law 7425
subst 7424 212 7263 7313 7426
refl 216
law 7428
subst 7423 213 7352 7427 7429
subst 7241 7411 7354 7421 7430
subst 7241 7354 7265 7410 7431
subst 7241 7265 7243 7351 7432
subst 7241 7243 217 7261 7433
intro 7434
intro 7435
gen 7436
gen 7437
gen 7438
gen 7439
gen 7440
gen 7441
gen 7442
mp 227 7235 7443
intro 7444
+ 356 8
= 0 7446
= 7446 0
spec 6 0 257
= 7446 16
refl 200
law 7451
subst 7450 199 1 1028 7452
subst 7448 5 0 7449 7453
subst 7447 200 0 7454 7452
subst 187 0 200 7455 257
intro 7456
gen 7457
gen 7458
gen 7459
mp 205 7445 7460
intro 7461
+ 0 54
spec 18 0 257
spec 17 54 7464
= 0 234
= 234 0
s 2
s 2107
= 7469 147
refl 7468
law 7471
subst 7470 2 0 3211 7472
addS 0 1
law 7474
subst 7467 7468 147 7473 7475
refl 7463
law 7477
subst 7466 7463 147 7476 7478
subst 3761 7463 196 7465 7479
gen 7480
mp 198 7462 7481
intro 7482
+ 8 20
= 7008 28
refl 7484
law 7486
subst 7485 20 0 257 7487
+ 0 96
= 210 7489
refl 188
law 7491
subst 7490 96 8 257 7492
subst 1381 7484 11 7488 7493
intro 7494
intro 7495
gen 7496
gen 7497
gen 7498
gen 7499
mp 195 7483 7500
intro 7501
imp 158 83
spec 180 0 257
spec 179 8 7504
mp 7503 7505 257
mp 166 257 7506
intro 7507
dne 7508
intro 7509
gen 7510
gen 7511
mp 185 7502 7512
intro 7513
imp 247 83
spec 169 0 257
spec 168 8 7516
imp 105 83
imp 7518 2878
spec 160 8 257
spec 7519 0 7520
mp 154 7521 257
mp 158 7517 7522
mp 92 257 4088
intro 7524
mp 7515 7523 7525
intro 7526
gen 7527
gen 7528
mp 181 7514 7529
intro 7530
= 131 20
imp 7532 83
all 7533
imp 7534 83
spec 143 8 257
= 1657 20
imp 7537 83
all 7538
imp 7539 83
imp 92 2873
imp 7540 7541
= 229 20
imp 7543 83
all 7544
imp 7545 83
imp 92 1666
imp 7546 7547
all 7548
spec 109 9 257
spec 7549 0 7550
spec 7542 8 7551
imp 187 83
imp 7553 2873
imp 105 7554
spec 169 8 257
spec 7555 0 7556
mp 92 7557 257
mp 162 7558 257
mp 166 7552 7559
mp 158 7560 257
mp 7535 7536 7561
intro 7562
dne 7563
intro 7564
intro 7565
gen 7566
gen 7567
mp 174 7531 7568
intro 7569
spec 152 0 257
mp 146 7571 257
spec 231 0 257
+ 228 8
= 7574 0
= 0 96
= 0 117
refl 119
law 7578
subst 7577 119 20 257 7579
refl 20
law 7581
subst 7576 20 119 7580 7582
= 7574 112
subst 256 8 147 257 4080
+ 54 7489
+ 96 147
+ 111 9
= 0 7588
= 7588 0
+ 96 196
+ 111 3774
= 7592 0
+ 54 97
+ 54 2823
= 7595 196
= 112 7414
spec 18 96 257
spec 7597 0 7598
refl 7594
law 7600
subst 7596 97 7489 7599 7601
+ 111 196
+ 54 112
= 7603 7604
+ 207 11
+ 8 1618
= 7606 7607
all 7608
spec 37 96 257
spec 7609 54 7610
spec 7605 0 7611
subst 7593 7594 7586 7602 7612
= 7588 112
refl 7587
law 7615
subst 7614 147 196 7480 7616
subst 7590 7591 7586 7613 7617
subst 7589 7587 7586 7618 7616
+ 726 0
+ 727 8
= 7621 0
+ 727 0
= 7623 7604
+ 3774 0
+ 54 11
= 7625 7626
all 7627
spec 26 54 257
spec 7628 96 7629
spec 7624 0 7630
subst 7622 7594 7586 7602 7631
= 7574 16
spec 7597 54 7598
= 0 4976
= 4976 0
s 1014
+ 111 1
s 7638
= 7639 147
refl 7637
law 7641
subst 7640 1014 96 1016 7642
addS 96 1
law 7644
subst 7636 7637 336 7643 7645
refl 4774
law 7647
subst 7635 4774 336 7646 7648
subst 642 4774 726 7634 7649
refl 1657
law 7651
subst 7633 336 726 7650 7652
subst 7575 7620 7586 7632 7653
subst 7575 7586 7587 7619 7654
subst 7584 147 8 7585 7655
subst 7575 119 20 7583 7656
mp 7537 7573 7657
intro 7658
mp 233 257 7659
intro 7660
gen 7661
mp 150 7572 7662
intro 7663
dne 7664
mp 7540 257 7665
intro 7666
= 96 97
subst 247 0 1 257 4086
= 0 1014
refl 676
law 7671
subst 7670 676 20 678 7672
subst 7668 1 0 7669 7673
subst 268 28 8 257 7674
mp 40 257 7675
intro 7676
dne 7677
mp 7540 257 7678
intro 7679
mp 146 7667 7680
intro 7681
dne 7682
mp 7540 257 7683
intro 7684
gen 7685
mp 91 257 7686
intro 7687
dne 7688
intro 7689
intro 7690
gen 7691
gen 7692
mp 170 7570 7693
intro 7694
imp 182 5628
all 7696
imp 160 7697
all 7698
imp 86 83
= 11 1
imp 7701 83
all 7702
imp 7703 83
imp 7700 7704
all 7705
ind 160
spec 86 0 257
mp 86 257 7708
intro 7709
dne 7710
intro 7711
gen 7712
mp 7706 7707 7713
= 28 336
imp 7715 83
all 7716
imp 7717 83
= 11 228
imp 7719 83
all 7720
imp 7721 83
spec 137 0 257
spec 136 20 7723
imp 6993 267
spec 7725 0 257
= 229 9
imp 7727 83
all 7728
imp 7729 83
imp 263 7730
spec 137 20 257
spec 7731 0 7732
mp 105 7733 257
subst 1666 147 8 7585 7734
mp 7540 257 7735
intro 7736
mp 7518 7726 7737
mp 2878 7724 7738
subst 7722 147 8 7585 7739
mp 7718 257 7740
intro 7741
gen 7742
mp 150 7572 7743
intro 7744
dne 7745
mp 5628 257 7746
intro 7747
= 11 336
imp 7749 83
all 7750
imp 7751 83
spec 86 9 257
subst 7752 1 0 7669 7753
mp 5628 257 7754
intro 7755
mp 146 7748 7756
intro 7757
dne 7758
intro 7759
gen 7760
intro 7761
gen 7762
mp 7699 7714 7763
mp 161 7695 7764
intro 7765
= 147 1
imp 7767 83
= 9 147
imp 7769 83
all 7770
imp 7771 83
imp 7768 7772
imp 152 7773
all 7774
imp 1590 83
= 1 147
imp 7777 83
all 7778
imp 7779 83
imp 7776 7780
ind 152
mp 1590 257 1596
intro 7783
dne 7784
intro 7785
mp 7781 7782 7786
= 147 147
spec 7770 0 257
refl 147
law 7790
mp 7788 7789 7791
intro 7792
intro 7793
intro 7794
gen 7795
mp 7775 7787 7796
mp 153 7766 7797
intro 7798
nz 0
law 7800
+ 8 147
= 7802 2107
+ 0 9
= 7804 2
= 9 1
imp 7805 7806
+ 0 130
= 7808 16
= 130 8
imp 7809 7810
all 7811
spec 49 147 257
spec 7812 1 7813
spec 7807 8 7814
= 4755 0
+ 130 8
= 7817 0
= 0 676
refl 2107
law 7820
subst 7819 2107 8 2109 7821
subst 7818 8 2107 7822 257
+ 54 16
= 0 7817
+ 943 8
= 7826 0
+ 54 21
= 7828 196
= 28 45
spec 18 8 257
spec 7830 0 7831
refl 7626
law 7833
subst 7829 11 16 7832 7834
+ 943 0
+ 54 28
= 7836 7837
spec 7628 8 7629
spec 7838 0 7839
subst 7827 7626 7824 7835 7840
= 7817 16
spec 7830 54 7831
s 676
= 7844 147
refl 7469
law 7846
subst 7845 2107 8 2109 7847
addS 8 1
law 7849
subst 5070 7469 9 7848 7850
subst 6055 234 9 7851 6057
subst 3765 234 3774 7843 7852
refl 10
law 7854
subst 7842 9 3774 7853 7855
subst 7818 7625 7824 7841 7856
subst 7825 10 7824 7857 7855
+ 8 196
+ 20 3774
= 7860 0
+ 20 196
= 7862 7837
+ 96 11
+ 8 97
= 7864 7865
all 7866
spec 37 8 257
spec 7867 54 7868
spec 7863 0 7869
subst 7861 7626 7824 7835 7870
= 4755 28
refl 7802
law 7873
subst 7872 147 196 7480 7874
subst 7816 7859 7824 7871 7875
subst 7816 7824 10 7858 7876
subst 7816 10 2107 7823 7877
mp 7803 7815 7878
mp 7767 7801 7879
mp 83 257 7880
intro 7881
gen 7882
mp 141 257 7883
intro 7884
dne 7885
intro 7886
gen 7887
mp 144 7799 7888
intro 7889
= 1657 130
imp 7891 83
all 7892
imp 7893 83
spec 7892 0 257
+ 336 8
= 7896 147
= 0 119
refl 28
law 7899
subst 7898 28 8 257 7900
subst 256 8 28 7901 4080
= 7896 0
+ 54 45
s 28
= 0 4158
= 4158 0
+ 45 54
+ 1725 54
= 7909 0
+ 0 943
= 7859 7626
spec 37 0 257
spec 36 54 7913
spec 7912 20 7914
+ 0 4758
+ 8 4774
= 7917 11
= 97 7489
spec 18 20 257
spec 7919 54 7920
refl 7916
law 7922
subst 7918 4758 943 7921 7923
+ 1725 0
= 7925 7865
spec 26 0 257
spec 25 20 7927
spec 7926 54 7928
subst 7910 7916 7911 7924 7929
subst 7910 7911 7904 7915 7930
s 45
= 0 7909
+ 45 1
s 7934
+ 1725 1
s 7936
= 7937 147
add0 45
law 7939
refl 7935
law 7941
subst 7938 7934 45 7940 7942
addS 45 1
law 7944
subst 7910 7935 7932 7943 7945
refl 7908
law 7947
subst 7933 7908 7932 7946 7948
= 4158 147
spec 7919 0 7920
refl 7905
law 7952
subst 7950 28 45 7951 7953
subst 7907 7932 7908 7949 7954
subst 7907 7908 7904 7931 7955
subst 7906 7905 7904 7956 7953
+ 726 8
= 7958 0
= 4497 196
refl 7837
law 7961
subst 7960 28 45 7951 7962
= 7620 7594
spec 7628 20 7629
spec 7964 0 7965
subst 7959 7837 7904 7963 7966
= 7896 16
= 0 4774
= 7637 147
refl 7844
law 7971
subst 7970 676 20 678 7972
addS 20 1
law 7974
subst 6862 7844 130 7973 7975
refl 4758
law 7977
subst 7969 4758 130 7976 7978
subst 1905 4758 943 7921 7979
refl 131
law 7981
subst 7968 130 943 7980 7982
subst 7903 7836 7904 7967 7983
subst 7903 7904 7905 7957 7984
subst 7897 28 8 7902 7985
mp 132 7895 7986
intro 7987
mp 7894 257 7988
intro 7989
gen 7990
mp 91 257 7991
intro 7992
dne 7993
intro 7994
gen 7995
gen 7996
mp 138 7890 7997
intro 7998
+ 4124 0
= 8000 117
imp 8001 83
all 8002
imp 8003 83
+ 4143 0
= 8005 4124
imp 8006 83
all 8007
imp 8008 83
+ 4124 11
= 8010 117
spec 8007 11 257
+ 4143 21
= 8013 7489
= 0 207
= 0 1557
refl 1611
law 8017
subst 8016 1611 111 257 8018
refl 111
law 8020
subst 8015 111 1611 8019 8021
= 8013 1637
= 0 2823
refl 97
law 8025
subst 8024 97 20 257 8026
subst 7576 20 97 8027 7582
= 8013 0
+ 8 1694
+ 0 8030
+ 1611 97
+ 1557 2823
= 0 8033
= 8033 0
+ 8 207
+ 8036 7489
+ 20 206
+ 8 111
+ 8038 8039
= 8040 0
+ 0 1694
+ 8 8042
spec 7867 0 7868
spec 35 1694 8044
+ 207 7489
+ 8 8046
+ 206 8039
+ 20 8048
= 8049 28
= 8048 0
+ 0 4124
+ 8 4143
= 8053 11
+ 0 206
= 1632 8055
spec 18 207 257
spec 8056 96 8057
refl 8052
law 8059
subst 8054 4124 1694 8058 8060
+ 425 11
+ 8 7339
= 8062 8063
all 8064
spec 37 207 257
spec 8065 0 8066
spec 7390 96 8067
subst 8051 8052 8042 8061 8068
refl 8047
law 8070
subst 8050 8046 8042 8069 8071
+ 8038 0
+ 20 1632
= 8073 8074
+ 119 0
= 8076 7864
all 8077
spec 26 8 257
spec 8078 207 8079
spec 8075 7489 8080
subst 8041 8047 8043 8072 8081
subst 8041 8043 8031 8045 8082
+ 8036 97
+ 8038 2823
= 8085 8073
refl 8084
law 8087
subst 8086 97 7489 7599 8088
+ 0 2823
= 8033 8090
spec 8056 8 8057
refl 8032
law 8093
subst 8091 1611 8036 8092 8094
subst 8035 8084 8037 8089 8095
subst 8035 8037 8031 8083 8096
subst 8034 8032 8031 8097 8094
+ 1694 16
+ 1915 7484
= 8100 0
+ 0 8036
+ 96 8102
+ 8 8038
+ 111 8104
= 8105 0
+ 96 8036
+ 0 8107
+ 111 8038
+ 8 8109
= 8110 11
+ 111 28
+ 20 112
= 8112 8113
spec 7609 8 7610
spec 8114 207 8115
refl 8108
law 8117
subst 8111 8107 8030 8116 8118
+ 111 11
+ 8 112
= 8120 8121
spec 7609 0 7610
spec 8122 8036 8123
subst 8106 8108 8031 8119 8124
+ 207 16
+ 96 8126
+ 206 7484
+ 111 8128
= 8129 112
= 8128 0
+ 0 1611
+ 8 1557
= 8133 11
refl 8132
law 8135
subst 8134 1611 8036 8092 8136
spec 7390 8 8067
subst 8131 8132 8102 8137 8138
refl 8127
law 8140
subst 8130 8126 8102 8139 8141
+ 111 1632
= 2781 8143
+ 1611 0
= 8145 7606
all 8146
spec 26 96 257
spec 8147 207 8148
spec 8144 16 8149
subst 8101 8127 8103 8142 8150
subst 8101 8103 8031 8125 8151
+ 1694 11
+ 1915 21
= 8154 2781
refl 8153
law 8156
subst 8155 11 16 7832 8157
+ 0 21
= 8013 8159
refl 8010
law 8161
subst 8160 4124 1694 8058 8162
subst 8029 8153 8099 8158 8163
subst 8029 8099 8031 8152 8164
subst 8029 8031 8032 8098 8165
subst 8023 97 20 8028 8166
subst 8014 1611 111 8022 8167
mp 8011 8012 8168
intro 8169
mp 8009 257 8170
intro 8171
gen 8172
mp 100 257 8173
intro 8174
dne 8175
mp 8004 257 8176
intro 8177
gen 8178
mp 115 257 8179
intro 8180
dne 8181
intro 8182
intro 8183
gen 8184
gen 8185
gen 8186
gen 8187
mp 129 7999 8188
intro 8189
= 8120 20
spec 2838 11 257
+ 207 21
= 8193 0
= 8193 16
= 0 111
= 0 654
refl 2823
law 8198
subst 8197 2823 96 257 8199
refl 96
law 8201
subst 8196 96 2823 8200 8202
+ 0 8039
+ 2823 0
+ 654 8
= 0 8206
= 8206 0
+ 8039 0
+ 20 207
+ 8210 8
= 8211 0
+ 8 7414
spec 35 111 8044
+ 20 1611
= 8215 28
spec 7289 0 7290
refl 8121
law 8218
subst 8216 112 7414 8217 8219
+ 8210 0
+ 20 1618
= 8221 8222
spec 8078 111 8079
spec 8223 0 8224
subst 8212 8121 8213 8220 8225
subst 8212 8213 8204 8214 8226
= 8206 16
spec 7289 8 7290
refl 8205
law 8230
subst 8228 2823 8039 8229 8231
subst 8208 8209 8204 8227 8232
subst 8207 8205 8204 8233 8231
+ 111 16
+ 207 7484
= 8236 0
+ 8 654
= 8238 11
refl 8090
law 8240
subst 8239 2823 8039 8229 8241
spec 7391 0 7392
spec 7608 8 8243
subst 8237 8090 8204 8242 8244
= 8193 1618
refl 8120
law 8247
subst 8246 11 16 7832 8248
subst 8194 8235 8204 8245 8249
subst 8194 8204 8205 8234 8250
subst 8195 2823 96 8203 8251
subst 8194 97 20 8028 8252
mp 8191 8192 8253
intro 8254
mp 2840 257 8255
intro 8256
gen 8257
mp 100 257 8258
intro 8259
dne 8260
mp 252 257 8261
intro 8262
gen 8263
mp 100 257 8264
intro 8265
dne 8266
intro 8267
intro 8268
gen 8269
gen 8270
gen 8271
mp 110 8190 8272
intro 8273
= 2107 0
spec 90 1 257
= 676 0
subst 8277 8 0 257 2109
mp 8275 8276 8278
intro 8279
intro 8280
gen 8281
gen 8282
mp 95 8274 8283
intro 8284
spec 84 0 257
mp 6 8286 7449
intro 8287
gen 8288
mp 87 8285 8289
intro 8290
* 188 8
= 8292 0
* 0 21
* 8 188
= 8295 0
* 0 20
+ 8297 64
* 8 96
* 8 20
+ 8299 8300
= 8301 0
+ 70 64
+ 7249 8300
= 8304 7251
spec 66 0 257
spec 65 8 8306
refl 8303
law 8308
subst 8305 64 59 8307 8309
+ 0 8300
= 8301 8311
spec 65 20 8306
refl 8298
law 8314
subst 8312 8297 70 8313 8315
subst 8302 8303 77 8310 8316
* 8 97
+ 8299 59
= 8318 8319
spec 74 0 257
spec 73 20 8321
spec 8320 8 8322
subst 8296 8298 77 8317 8323
* 188 0
* 0 188
= 8325 8326
spec 66 21 257
spec 8327 0 8328
subst 8293 8294 77 8324 8329
gen 8330
gen 8331
gen 8332
mp 81 8291 8333
intro 8334
* 20 7802
* 20 147
+ 69 8337
= 8336 8338
imp 72 8339
all 8340
* 8 2
* 8 1
+ 59 8343
= 8342 8344
ind 72
* 20 2107
= 8347 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 8351 8352
* 20 1
= 0 8354
mul0 8
law 8356
refl 8343
law 8358
subst 8355 8343 1 8357 8359
refl 8350
law 8361
subst 8353 1 8343 8360 8362
= 0 8351
add0 59
law 8365
subst 8364 8350 59 8366 8362
subst 8349 8350 8344 8363 8367
= 8347 70
refl 8342
law 8370
subst 8369 2 0 3211 8371
subst 8348 59 8344 8368 8372
mp 8345 8346 8373
* 96 4755
= 8375 0
* 20 12
s 21
* 96 8378
= 8379 0
+ 68 20
* 96 21
+ 8382 96
= 8383 0
+ 71 20
* 96 20
+ 8386 7249
+ 8387 96
= 8388 0
+ 70 20
+ 69 8390
+ 7249 96
+ 8386 8392
+ 8386 0
= 8393 8394
* 96 9
= 0 8396
mulS 20 0
law 8398
refl 8337
law 8400
subst 8397 8337 8390 8399 8401
refl 8391
law 8403
subst 8395 8390 8337 8402 8404
+ 8387 0
+ 8386 7251
= 8406 8407
* 111 96
+ 8409 8
+ 8410 0
+ 8409 11
= 8411 8412
all 8413
spec 26 69 257
spec 8414 70 8415
spec 8408 20 8416
subst 8389 8391 8338 8405 8417
= 8383 7489
refl 8381
law 8420
subst 8419 68 71 257 8421
subst 8384 8385 8338 8418 8422
mulS 20 11
law 8424
subst 8380 8381 8338 8423 8425
* 96 0
= 8375 8427
addS 8 0
law 8429
refl 8336
law 8431
subst 8428 7802 12 8430 8432
subst 8376 8377 8338 8426 8433
intro 8434
gen 8435
mp 8341 8374 8436
gen 8437
gen 8438
mp 75 8335 8439
intro 8440
* 8 147
* 147 8
= 8442 8443
imp 65 8444
all 8445
* 0 1
= 8447 51
ind 65
= 8343 0
= 0 347
refl 51
law 8452
subst 8451 51 1 718 8453
mul0 0
law 8455
subst 8450 1 51 8454 8456
mp 8448 8449 8457
* 20 9
= 8459 0
+ 59 8
+ 69 20
= 8462 0
+ 64 8
* 9 20
= 0 8465
spec 62 0 257
spec 61 8 8467
refl 8443
law 8469
subst 8466 8443 8464 8468 8470
= 8462 45
refl 8461
law 8473
subst 8472 59 64 257 8474
subst 8463 8464 8443 8471 8475
mulS 8 0
law 8477
subst 8460 8461 8443 8476 8478
intro 8479
gen 8480
mp 8446 8458 8481
gen 8482
mp 67 8441 8483
intro 8484
* 9 147
+ 8442 147
= 8486 8487
imp 61 8488
all 8489
* 147 1
+ 8447 1
= 8491 8492
ind 61
* 9 1
= 8495 0
+ 8343 1
= 0 8497
add0 8447
law 8499
refl 8492
law 8501
subst 8498 8492 8447 8500 8502
= 0 8343
refl 8447
law 8505
subst 8504 8447 1 8456 8506
subst 1248 8447 8492 8503 8507
mul0 147
law 8509
subst 8496 1 8492 8508 8510
mp 8493 8494 8511
* 130 9
= 8513 0
+ 58 9
* 130 8
+ 8516 130
= 8517 0
+ 60 9
+ 69 8
+ 8520 130
= 8521 0
+ 60 8
s 8523
+ 8520 20
s 8525
= 8526 0
+ 8461 0
s 8528
+ 8462 8
s 8530
= 8531 0
+ 8461 147
+ 8462 9
= 8534 7804
= 0 8459
refl 8442
law 8537
subst 8536 8442 8461 8478 8538
refl 8533
law 8540
subst 8535 8461 8442 8539 8541
= 0 8534
addS 8461 0
law 8544
subst 8543 8533 8529 8545 8541
subst 8532 8533 8487 8542 8546
= 8526 147
+ 8520 0
+ 8352 8
= 8549 8550
+ 8386 8
+ 8552 0
+ 8394 8
= 8553 8554
all 8555
spec 32 59 257
spec 8556 0 8557
spec 8551 8 8558
refl 8524
law 8560
subst 8548 8523 8528 8559 8561
subst 8527 8529 8487 8547 8562
addS 60 8
law 8564
subst 8522 8524 8487 8563 8565
= 8517 7808
refl 8515
law 8568
subst 8567 58 60 257 8569
subst 8518 8519 8487 8566 8570
mulS 9 0
law 8572
subst 8514 8515 8487 8571 8573
intro 8574
gen 8575
mp 8490 8512 8576
gen 8577
mp 63 8485 8578
intro 8579
* 54 147
= 8581 147
imp 56 8582
all 8583
* 54 1
= 8585 1
ind 56
mul0 54
law 8588
mp 8586 8587 8589
* 54 9
= 8591 0
+ 1736 54
= 8593 0
s 895
+ 1736 1
s 8596
= 8597 0
s 55
s 1736
= 8600 147
refl 8599
law 8602
subst 8601 55 0 257 8603
= 8597 147
add0 55
law 8606
refl 8595
law 8608
subst 8605 895 55 8607 8609
subst 8598 8599 147 8604 8610
addS 55 1
law 8612
subst 8594 8595 147 8611 8613
mulS 54 0
law 8615
subst 8592 592 147 8614 8616
intro 8617
gen 8618
mp 8584 8590 8619
mp 57 8580 8620
intro 8621
* 1 147
= 8623 1
imp 52 8624
all 8625
* 1 1
= 8627 1
ind 52
mul0 1
law 8630
mp 8628 8629 8631
* 1 9
= 8633 0
+ 347 1
= 8635 0
add0 51
law 8637
subst 8636 51 1 257 8638
mulS 1 0
law 8640
subst 8634 591 1 8639 8641
intro 8642
gen 8643
mp 8626 8632 8644
mp 53 8622 8645
intro 8646
= 97 28
= 96 20
imp 8648 8649
= 112 11
imp 8651 647
all 8652
spec 43 20 257
spec 8653 8 8654
spec 8650 0 8655
= 119 0
= 1725 0
spec 17 8 7464
subst 8658 16 11 8659 257
subst 8657 45 11 8660 7951
mp 39 8656 8661
intro 8662
gen 8663
gen 8664
gen 8665
mp 50 8647 8666
intro 8667
+ 20 147
= 8669 7802
imp 8670 40
imp 41 8671
all 8672
= 2107 2
imp 8674 88
ind 41
subst 8277 2 0 3211 257
subst 187 2107 0 8677 7822
intro 8678
mp 8675 8676 8679
= 7905 12
inj 28 11
law 8682
+ 96 9
= 8684 0
subst 8685 7802 12 8430 257
= 0 8684
addS 20 0
law 8688
refl 8669
law 8690
subst 8687 8669 7905 8689 8691
subst 7907 8669 12 8686 8692
mp 8681 8683 8693
mp 39 257 8694
intro 8695
intro 8696
gen 8697
mp 8673 8680 8698
gen 8699
gen 8700
mp 44 8668 8701
intro 8702
+ 96 21
= 8704 0
+ 7484 0
+ 7008 0
+ 20 97
= 8707 8708
spec 8078 20 8079
spec 8709 0 8710
= 2889 16
spec 7919 8 7920
refl 22
law 8714
subst 8712 21 7484 8713 8715
subst 3459 8706 34 8711 8716
= 0 2889
+ 96 28
= 3556 8719
= 8205 8120
all 8721
spec 26 20 257
spec 8722 8 8723
spec 8720 0 8724
subst 8718 22 23 8725 8715
subst 8705 22 34 8717 8726
gen 8727
gen 8728
gen 8729
mp 38 8703 8730
intro 8731
+ 20 16
+ 119 20
= 0 8734
spec 8722 0 8723
spec 8077 8 8736
refl 29
law 8738
subst 8735 29 8733 8737 8739
= 8704 97
refl 23
law 8742
subst 8741 11 16 7832 8743
subst 8705 8733 29 8740 8744
subst 3459 23 29 8745 8725
gen 8746
gen 8747
gen 8748
mp 33 8732 8749
intro 8750
+ 20 7802
= 3665 8752
imp 24 8753
all 8754
+ 11 1
+ 8 2
= 8756 8757
ind 24
+ 21 1
= 8760 0
= 21 28
= 0 2107
refl 2
law 8764
subst 8763 2 0 3211 8765
refl 11
law 8767
subst 8762 0 2 8766 8768
add0 11
law 8770
subst 8761 11 8757 8769 8771
mp 8758 8759 8772
s 23
s 8704
= 8775 0
+ 20 12
+ 96 8378
= 8778 97
= 0 4755
subst 8780 7802 12 8430 7874
refl 8777
law 8782
subst 8779 12 7802 8781 8783
= 0 8778
addS 20 11
law 8786
subst 8785 8777 8774 8787 8783
subst 8776 8777 8752 8784 8788
= 2890 147
refl 2941
law 8791
subst 8790 22 23 257 8792
subst 3391 8774 8752 8789 8793
addS 21 0
law 8795
subst 3675 2941 8752 8794 8796
intro 8797
gen 8798
mp 8755 8773 8799
gen 8800
gen 8801
mp 27 8751 8802
intro 8803
+ 147 8
= 7802 8805
imp 17 8806
all 8807
= 2 5
ind 17
= 0 2101
refl 5
law 8812
subst 8811 5 0 7449 8813
subst 8275 0 5 8814 3211
mp 8809 8810 8815
= 8378 0
s 16
+ 9 20
= 0 8819
spec 14 0 257
spec 13 8 8821
refl 8805
law 8823
subst 8820 8805 8818 8822 8824
= 8378 147
refl 12
law 8827
subst 8826 11 16 257 8828
subst 8817 8818 8805 8825 8829
subst 7816 12 8805 8830 8430
intro 8831
gen 8832
mp 8808 8816 8833
gen 8834
mp 19 8804 8835
intro 8836
+ 9 147
s 7802
= 8838 8839
imp 13 8840
all 8841
+ 147 1
= 8843 7468
ind 13
+ 9 1
= 8846 0
subst 7769 0 2 8766 7791
add0 147
law 8849
subst 8847 147 7468 8848 8850
mp 8844 8845 8851
+ 130 9
= 8853 0
s 10
s 7817
= 8856 0
s 12
s 8378
= 8859 147
refl 8858
law 8861
subst 8860 12 7802 8781 8862
= 8856 147
refl 8855
law 8865
subst 8864 10 12 257 8866
subst 8857 8858 8839 8863 8867
addS 9 0
law 8869
subst 8854 8855 8839 8868 8870
intro 8871
gen 8872
mp 8842 8852 8873
gen 8874
mp 15 8837 8875
intro 8876
+ 1 147
= 8878 147
imp 6 8879
all 8880
ind 6
mp 368 8882 684
+ 1 9
= 8884 0
s 5
s 2101
= 8887 147
refl 8886
law 8889
subst 8888 5 0 257 8890
addS 1 0
law 8892
subst 8885 8886 147 8891 8893
intro 8894
gen 8895
mp 8881 8883 8896
mp 7 8877 8897
intro 8898
gen 3211
mp 4 8899 8900"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → ((n2 + (Nat.succ 0)) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (n2 = n1)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (n3 = n2)) → ((((∀ n4 : Nat, (((n0 + n4) = n2) → False)) → False) → (n3 = (Nat.succ n2))) → False)) → False) → (((n1 = n0) → False) → (n3 = n1)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → ((n2 + (Nat.succ 0)) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (n2 = n1))) → ((((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → (n3 = n2)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n2)) → (n3 = (Nat.succ n2)))) → (((n1 = n0) → False) → (n3 = n1)))))))) :=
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
