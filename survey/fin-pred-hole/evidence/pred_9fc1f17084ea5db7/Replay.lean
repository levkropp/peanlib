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
v n3
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
z
s 11
+ 2 12
= 13 1
imp 10 14
+ 5 2
= 16 0
imp 17 7
all 18
imp 19 7
= 2 1
imp 20 21
imp 22 7
imp 15 23
imp 24 7
= 2 0
imp 10 26
imp 25 27
all 28
all 29
all 30"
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
= 131 228
imp 229 83
all 230
imp 231 83
+ 0 54
= 233 130
imp 232 234
+ 228 0
= 236 20
imp 237 83
all 238
imp 239 83
= 0 130
imp 240 241
= 11 96
imp 243 83
all 244
imp 245 83
hyp
spec 173 0 247
spec 172 20 248
= 236 8
imp 250 83
all 251
imp 252 83
imp 253 83
s 111
+ 255 0
= 256 8
imp 257 83
all 258
imp 259 83
imp 260 83
= 11 111
imp 262 83
all 263
imp 264 83
imp 261 265
spec 226 20 247
spec 266 0 267
+ 228 8
s 269
+ 270 0
= 271 269
imp 272 83
all 273
imp 274 83
spec 143 131 247
+ 8 54
+ 277 228
+ 278 0
= 279 269
imp 280 83
all 281
imp 282 83
= 271 278
imp 284 83
all 285
imp 286 83
+ 255 20
s 288
+ 289 0
+ 20 54
+ 291 255
= 290 292
imp 293 83
all 294
imp 295 83
+ 292 0
= 297 8
imp 298 83
all 299
imp 300 83
= 290 8
imp 302 83
all 303
imp 304 83
imp 301 305
imp 296 306
s 203
+ 308 96
s 309
+ 310 0
= 311 20
imp 312 83
all 313
imp 314 83
= 311 8
imp 316 83
all 317
imp 318 83
imp 92 319
imp 315 320
all 321
+ 233 130
s 131
spec 109 324 247
spec 322 323 325
spec 307 131 326
+ 324 1
= 328 323
spec 285 1 247
+ 270 1
= 331 0
* 1 8
* 54 20
s 54
+ 334 335
+ 333 336
+ 55 337
= 0 278
= 278 0
+ 195 54
+ 333 341
+ 55 342
+ 334 54
+ 333 344
+ 51 345
+ 343 346
+ 342 345
= 348 337
+ 54 1
= 350 54
* 1 96
+ 352 54
+ 195 353
* 54 96
+ 355 54
+ 195 356
+ 354 357
+ 355 335
+ 195 359
= 358 360
+ 55 354
+ 51 357
+ 362 363
+ 55 360
= 364 365
imp 361 366
imp 351 367
* 1 111
+ 369 54
+ 352 370
* 54 111
+ 372 54
+ 352 373
+ 371 374
= 375 8
+ 55 371
+ 51 374
+ 377 378
+ 55 8
= 379 380
imp 376 381
imp 351 382
all 383
= 350 20
* 1 203
+ 386 54
+ 369 387
* 54 203
+ 389 54
+ 369 390
+ 388 391
= 392 8
+ 55 388
+ 51 391
+ 394 395
= 396 213
imp 393 397
imp 385 398
all 399
all 400
* 1 202
+ 402 54
+ 386 403
+ 404 96
= 405 8
+ 55 404
+ 51 96
+ 407 408
= 409 213
imp 406 410
imp 385 411
all 412
all 413
all 414
+ 55 111
+ 416 408
= 417 213
imp 207 418
imp 385 419
all 420
all 421
all 422
all 423
+ 54 203
= 425 20
+ 416 211
= 427 213
imp 207 428
imp 426 429
all 430
all 431
all 432
all 433
all 434
spec 222 54 247
spec 435 1 436
spec 424 342 437
spec 415 345 438
spec 401 54 439
spec 384 337 440
spec 368 0 441
spec 3 54 247
mp 351 442 443
+ 341 344
= 445 336
+ 1 1
= 447 1
+ 353 356
= 449 359
+ 51 353
+ 51 356
+ 451 452
+ 51 359
= 453 454
imp 450 455
imp 448 456
+ 370 373
= 458 8
+ 51 370
+ 51 373
+ 460 461
+ 51 8
= 462 463
imp 459 464
imp 448 465
all 466
= 447 20
+ 387 390
= 469 8
+ 51 387
+ 51 390
+ 471 472
= 473 213
imp 470 474
imp 468 475
all 476
all 477
+ 403 96
= 479 8
+ 51 403
+ 481 408
= 482 213
imp 480 483
imp 468 484
all 485
all 486
all 487
+ 51 111
+ 489 408
= 490 213
imp 207 491
imp 468 492
all 493
all 494
all 495
all 496
+ 1 203
= 498 20
+ 489 211
= 500 213
imp 207 501
imp 499 502
all 503
all 504
all 505
all 506
all 507
spec 222 1 247
spec 508 1 509
spec 497 341 510
spec 488 344 511
spec 478 1 512
spec 467 336 513
spec 457 8 514
spec 3 1 247
mp 448 515 516
+ 54 54
= 518 335
+ 1 54
= 520 54
+ 51 54
+ 55 54
+ 522 523
+ 55 335
= 524 525
imp 519 526
imp 521 527
= 518 8
= 524 380
imp 529 530
imp 521 531
all 532
= 520 20
= 524 213
imp 529 535
imp 534 536
all 537
all 538
+ 54 96
= 540 8
+ 55 96
+ 522 542
= 543 213
imp 541 544
imp 534 545
all 546
all 547
all 548
+ 489 542
= 550 213
imp 207 551
imp 534 552
all 553
all 554
all 555
all 556
spec 508 54 509
spec 557 54 558
spec 549 54 559
spec 539 54 560
spec 533 335 561
spec 528 20 562
spec 6 54 247
mp 521 563 564
= 518 0
s 350
= 567 147
refl 567
law 569
subst 568 350 54 443 570
addS 54 1
law 572
subst 566 567 335 571 573
mp 519 565 574
mp 446 517 575
mp 349 444 576
= 130 346
= 233 343
* 54 8
+ 580 354
= 277 581
= 228 0
+ 581 0
= 278 584
imp 583 585
imp 582 586
= 291 8
= 255 0
= 292 11
imp 589 590
imp 588 591
all 592
+ 96 54
= 594 8
+ 594 20
= 596 11
imp 183 597
imp 595 598
all 599
all 600
spec 190 233 247
spec 601 130 602
spec 593 343 603
spec 587 346 604
= 277 0
+ 195 1
+ 333 607
+ 55 608
+ 51 342
+ 609 610
+ 608 342
= 612 342
+ 352 1
+ 195 614
+ 615 354
= 616 354
+ 55 615
+ 51 354
+ 618 619
= 620 362
imp 617 621
imp 351 622
+ 369 1
+ 352 624
+ 625 371
= 626 8
+ 55 625
+ 51 371
+ 628 629
= 630 380
imp 627 631
imp 351 632
all 633
+ 386 1
+ 369 635
+ 636 388
= 637 8
+ 55 636
+ 51 388
+ 639 640
= 641 213
imp 638 642
imp 385 643
all 644
all 645
+ 402 1
+ 386 647
+ 648 96
= 649 8
+ 55 648
+ 651 408
= 652 213
imp 650 653
imp 385 654
all 655
all 656
all 657
spec 424 608 437
spec 658 342 659
spec 646 54 660
spec 634 342 661
spec 623 0 662
mp 351 663 443
+ 607 341
= 665 341
+ 614 353
= 667 353
+ 51 614
+ 669 451
= 670 451
imp 668 671
imp 448 672
+ 624 370
= 674 8
+ 51 624
+ 676 460
= 677 463
imp 675 678
imp 448 679
all 680
+ 635 387
= 682 8
+ 51 635
+ 684 471
= 685 213
imp 683 686
imp 468 687
all 688
all 689
+ 647 96
= 691 8
+ 51 647
+ 693 408
= 694 213
imp 692 695
imp 468 696
all 697
all 698
all 699
spec 497 607 510
spec 700 341 701
spec 690 1 702
spec 681 341 703
spec 673 8 704
mp 448 705 516
+ 51 1
+ 707 522
= 708 522
imp 521 709
imp 448 710
= 520 8
= 708 463
imp 712 713
imp 448 714
all 715
= 708 213
imp 712 717
imp 468 718
all 719
all 720
+ 1 96
= 722 8
+ 707 408
= 724 213
imp 723 725
imp 468 726
all 727
all 728
all 729
spec 497 1 510
spec 730 54 731
spec 721 1 732
spec 716 54 733
spec 711 20 734
mp 448 735 516
mp 521 736 564
mp 666 706 737
mp 613 664 738
= 54 610
= 0 609
+ 580 615
= 8 742
= 54 0
+ 742 0
= 277 745
imp 744 746
imp 743 747
= 291 11
imp 744 749
imp 40 750
all 751
spec 190 0 247
spec 189 54 753
spec 752 609 754
spec 748 610 755
= 0 742
= 742 0
add0 0
law 759
+ 0 608
+ 8 615
= 762 11
= 615 0
add0 1
law 765
+ 1 607
+ 1 614
= 768 5
= 614 0
= 614 2
spec 52 20 247
refl 607
law 773
subst 771 195 1 772 774
subst 770 447 1 766 775
refl 767
law 777
subst 769 607 1 776 778
+ 0 614
= 615 780
spec 52 8 247
refl 608
law 783
subst 781 333 1 782 784
subst 764 767 447 779 785
subst 764 447 1 766 786
refl 761
law 788
subst 763 608 1 787 789
+ 0 615
= 742 791
spec 56 0 247
refl 609
law 794
subst 792 55 0 793 795
subst 758 761 2 790 796
subst 758 2 0 760 797
subst 757 609 0 798 795
mp 741 756 799
= 54 342
+ 333 0
= 54 802
imp 744 803
spec 200 0 247
spec 199 54 805
spec 804 342 806
= 54 341
= 54 196
imp 744 809
+ 352 0
= 8 811
imp 88 812
all 813
spec 200 8 247
spec 814 54 815
spec 810 341 816
= 54 54
= 54 811
imp 744 819
+ 369 0
= 8 821
imp 88 822
all 823
spec 200 20 247
spec 824 54 825
spec 820 54 826
refl 54
law 828
mp 818 827 829
mp 808 817 830
mp 801 807 831
mp 740 800 832
subst 606 611 343 739 833
mp 579 605 834
+ 54 20
= 540 0
+ 334 1
+ 333 838
+ 51 839
+ 610 840
+ 342 839
= 842 345
+ 355 1
+ 195 844
+ 354 845
= 846 357
+ 51 845
+ 619 848
= 849 363
imp 847 850
imp 448 851
+ 372 1
+ 352 853
+ 371 854
= 855 8
+ 51 854
+ 629 857
= 858 463
imp 856 859
imp 448 860
all 861
+ 389 1
+ 369 863
+ 388 864
= 865 8
+ 51 864
+ 640 867
= 868 213
imp 866 869
imp 468 870
all 871
all 872
+ 51 404
+ 874 408
= 875 213
imp 406 876
imp 468 877
all 878
all 879
all 880
spec 497 342 510
spec 881 839 882
spec 873 1 883
spec 862 345 884
spec 852 0 885
mp 448 886 516
+ 341 838
= 888 344
+ 353 844
= 890 356
+ 51 844
+ 451 892
= 893 452
imp 891 894
imp 448 895
+ 370 853
= 897 8
+ 51 853
+ 460 899
= 900 463
imp 898 901
imp 448 902
all 903
+ 387 863
= 905 8
+ 51 863
+ 471 907
= 908 213
imp 906 909
imp 468 910
all 911
all 912
spec 488 838 511
spec 913 1 914
spec 904 344 915
spec 896 8 916
mp 448 917 516
+ 55 1
+ 522 919
= 920 523
imp 351 921
imp 521 922
= 350 8
= 920 380
imp 924 925
imp 521 926
all 927
= 920 213
imp 924 929
imp 534 930
all 931
all 932
spec 549 1 559
spec 933 54 934
spec 928 54 935
spec 923 20 936
mp 521 937 564
mp 351 938 443
mp 889 918 939
mp 843 887 940
= 20 840
+ 333 354
= 54 943
= 96 0
+ 943 0
= 540 946
imp 945 947
imp 944 948
= 54 8
= 111 0
+ 54 111
= 952 11
imp 951 953
imp 950 954
all 955
= 836 11
imp 183 957
imp 950 958
all 959
all 960
spec 190 54 247
spec 961 20 962
spec 956 610 963
spec 949 840 964
mp 740 965 832
+ 333 845
= 0 967
= 967 0
+ 1 20
spec 6 20 247
+ 1 839
+ 1 845
= 973 5
= 845 0
+ 1 838
+ 1 844
= 977 5
= 844 0
+ 20 1
add0 20
law 981
= 844 2
spec 56 20 247
refl 838
law 985
subst 983 334 20 984 986
subst 979 980 20 982 987
refl 976
law 989
subst 978 838 20 988 990
+ 0 844
= 845 992
refl 839
law 994
subst 993 333 1 782 995
subst 975 976 970 991 996
subst 975 970 20 971 997
refl 972
law 999
subst 974 839 20 998 1000
+ 0 845
= 967 1002
spec 52 0 247
refl 840
law 1005
subst 1003 51 1 1004 1006
subst 969 972 970 1001 1007
subst 969 970 20 971 1008
subst 968 840 20 1009 1006
mp 942 966 1010
subst 837 841 346 941 1011
spec 193 20 247
subst 583 836 346 1012 1013
mp 578 835 1014
subst 340 347 338 577 1015
refl 323
law 1017
subst 339 323 338 1016 1018
+ 51 608
+ 338 1020
+ 337 608
= 1022 337
+ 360 615
= 1024 360
+ 51 615
+ 365 1026
= 1027 365
imp 1025 1028
imp 351 1029
+ 372 335
+ 352 1031
+ 1032 625
= 1033 8
+ 55 1032
+ 51 625
+ 1035 1036
= 1037 380
imp 1034 1038
imp 351 1039
all 1040
+ 389 335
+ 369 1042
+ 1043 636
= 1044 8
+ 55 1043
+ 51 636
+ 1046 1047
= 1048 213
imp 1045 1049
imp 385 1050
all 1051
all 1052
* 54 202
+ 1054 335
+ 386 1055
+ 1056 96
= 1057 8
+ 55 1056
+ 1059 408
= 1060 213
imp 1058 1061
imp 385 1062
all 1063
all 1064
all 1065
spec 424 337 437
spec 1066 608 1067
spec 1053 54 1068
spec 1041 337 1069
spec 1030 0 1070
mp 351 1071 443
+ 336 607
= 1073 336
+ 359 614
= 1075 359
+ 454 669
= 1077 454
imp 1076 1078
imp 448 1079
+ 1031 624
= 1081 8
+ 51 1031
+ 1083 676
= 1084 463
imp 1082 1085
imp 448 1086
all 1087
+ 1042 635
= 1089 8
+ 51 1042
+ 1091 684
= 1092 213
imp 1090 1093
imp 468 1094
all 1095
all 1096
+ 1055 96
= 1098 8
+ 51 1055
+ 1100 408
= 1101 213
imp 1099 1102
imp 468 1103
all 1104
all 1105
all 1106
spec 497 336 510
spec 1107 607 1108
spec 1097 1 1109
spec 1088 336 1110
spec 1080 8 1111
mp 448 1112 516
+ 335 1
= 1114 335
+ 525 707
= 1116 525
imp 1115 1117
imp 351 1118
= 1114 8
= 1116 380
imp 1120 1121
imp 351 1122
all 1123
= 1116 213
imp 1120 1125
imp 385 1126
all 1127
all 1128
+ 335 96
= 1130 8
+ 525 408
= 1132 213
imp 1131 1133
imp 385 1134
all 1135
all 1136
all 1137
spec 424 335 437
spec 1138 1 1139
spec 1129 54 1140
spec 1124 335 1141
spec 1119 20 1142
mp 351 1143 443
spec 3 335 247
mp 1115 1144 1145
mp 1074 1113 1146
mp 1023 1072 1147
= 1 1020
= 324 338
+ 580 360
= 270 1151
= 1 0
+ 1151 0
= 331 1154
imp 1153 1155
imp 1152 1156
= 289 8
+ 289 1
= 1159 11
imp 1153 1160
imp 1158 1161
all 1162
= 310 8
+ 310 20
= 1165 11
imp 183 1166
imp 1164 1167
all 1168
all 1169
spec 190 324 247
spec 1170 1 1171
spec 1163 338 1172
spec 1157 1020 1173
= 270 0
+ 54 131
+ 54 269
= 1177 0
+ 55 345
+ 610 1179
+ 55 357
+ 619 1181
= 1182 365
imp 361 1183
imp 521 1184
+ 55 374
+ 629 1186
= 1187 380
imp 376 1188
imp 521 1189
all 1190
+ 55 391
+ 640 1192
= 1193 213
imp 393 1194
imp 534 1195
all 1196
all 1197
+ 874 542
= 1199 213
imp 406 1200
imp 534 1201
all 1202
all 1203
all 1204
spec 557 342 558
spec 1205 345 1206
spec 1198 54 1207
spec 1191 337 1208
spec 1185 0 1209
mp 521 1210 564
mp 349 1211 576
= 131 1179
= 269 0
= 1177 946
imp 1214 1215
imp 944 1216
= 288 0
+ 54 288
= 1219 11
imp 1218 1220
imp 950 1221
all 1222
spec 961 131 962
spec 1223 610 1224
spec 1217 1179 1225
mp 740 1226 832
+ 346 609
+ 345 608
= 1229 345
+ 357 615
= 1231 357
+ 363 618
= 1233 1181
imp 1232 1234
imp 521 1235
+ 374 625
= 1237 8
+ 378 628
= 1239 380
imp 1238 1240
imp 521 1241
all 1242
+ 391 636
= 1244 8
+ 395 639
= 1246 213
imp 1245 1247
imp 534 1248
all 1249
all 1250
+ 1054 54
+ 386 1252
+ 1253 96
= 1254 8
+ 51 1253
+ 1256 542
= 1257 213
imp 1255 1258
imp 534 1259
all 1260
all 1261
all 1262
spec 557 345 558
spec 1263 608 1264
spec 1251 54 1265
spec 1243 345 1266
spec 1236 0 1267
mp 521 1268 564
+ 344 607
= 1270 344
+ 356 614
= 1272 356
+ 452 669
= 1274 452
imp 1273 1275
imp 448 1276
+ 373 624
= 1278 8
+ 461 676
= 1280 463
imp 1279 1281
imp 448 1282
all 1283
+ 390 635
= 1285 8
+ 472 684
= 1287 213
imp 1286 1288
imp 468 1289
all 1290
all 1291
+ 1252 96
= 1293 8
+ 51 1252
+ 1295 408
= 1296 213
imp 1294 1297
imp 468 1298
all 1299
all 1300
all 1301
spec 497 344 510
spec 1302 607 1303
spec 1292 1 1304
spec 1284 344 1305
spec 1277 8 1306
mp 448 1307 516
+ 523 707
= 1309 523
imp 351 1310
imp 351 1311
= 1309 380
imp 924 1313
imp 351 1314
all 1315
= 1309 213
imp 924 1317
imp 385 1318
all 1319
all 1320
+ 523 408
= 1322 213
imp 541 1323
imp 385 1324
all 1325
all 1326
all 1327
spec 424 54 437
spec 1328 1 1329
spec 1321 54 1330
spec 1316 54 1331
spec 1312 20 1332
mp 351 1333 443
mp 351 1334 443
mp 1271 1308 1335
mp 1230 1269 1336
+ 333 357
= 228 1338
+ 1338 0
= 269 1340
imp 88 1341
imp 1339 1342
= 255 8
= 288 11
imp 183 1345
imp 1344 1346
all 1347
= 308 8
+ 308 20
= 1350 11
imp 183 1351
imp 1349 1352
all 1353
all 1354
spec 190 130 247
spec 1355 0 1356
spec 1348 346 1357
spec 1343 609 1358
mp 578 1359 1014
mp 741 1360 799
subst 1214 1228 1179 1337 1361
mp 1213 1227 1362
subst 1178 1180 338 1212 1363
spec 193 131 247
subst 1175 1176 338 1364 1365
mp 1150 1174 1366
= 1 608
= 1 802
imp 1153 1369
spec 199 1 805
spec 1370 608 1371
= 1 607
= 1 196
imp 1153 1374
spec 814 1 815
spec 1375 607 1376
= 1 1
= 1 811
imp 1153 1379
spec 824 1 825
spec 1380 1 1381
refl 1
law 1383
mp 1378 1382 1384
mp 1373 1377 1385
mp 1368 1372 1386
mp 1149 1367 1387
subst 332 1021 338 1148 1388
subst 332 338 323 1019 1389
mp 329 330 1390
intro 1391
mp 287 327 1392
+ 277 0
= 1394 228
imp 1395 83
all 1396
imp 1397 83
+ 291 0
= 1399 255
imp 1400 83
all 1401
imp 1402 83
+ 255 8
= 297 1404
imp 1405 83
all 1406
imp 1407 83
imp 260 1408
imp 1403 1409
+ 594 0
= 1411 308
imp 1412 83
all 1413
imp 1414 83
+ 596 0
+ 308 8
= 1416 1417
imp 1418 83
all 1419
imp 1420 83
imp 92 1421
imp 1415 1422
all 1423
+ 111 54
+ 1425 0
= 1426 96
imp 1427 83
all 1428
imp 1429 83
+ 1425 20
+ 1431 0
= 1432 119
imp 1433 83
all 1434
imp 1435 83
imp 92 1436
imp 1430 1437
all 1438
all 1439
spec 128 233 247
spec 1440 130 1441
spec 1424 130 1442
spec 1410 0 1443
= 1399 8
imp 1445 83
all 1446
imp 1447 83
imp 606 1448
spec 94 233 247
spec 1449 130 1450
mp 234 1451 247
mp 1398 1444 1452
mp 253 1453 247
mp 283 1393 1454
mp 275 276 1455
intro 1456
mp 254 268 1457
mp 246 249 1458
= 10 96
imp 1460 83
all 1461
imp 1462 83
imp 1463 83
spec 226 0 247
spec 225 20 1465
+ 277 96
s 1467
+ 1468 0
= 1469 1467
imp 1470 83
all 1471
imp 1472 83
+ 233 20
spec 143 1474 247
+ 228 9
+ 1476 0
= 1477 1467
imp 1478 83
all 1479
imp 1480 83
= 1469 1476
imp 1482 83
all 1483
imp 1484 83
+ 291 111
s 1486
+ 1487 0
+ 255 130
= 1488 1489
imp 1490 83
all 1491
imp 1492 83
+ 1489 0
= 1494 8
imp 1495 83
all 1496
imp 1497 83
= 1488 8
imp 1499 83
all 1500
imp 1501 83
imp 1498 1502
imp 1493 1503
+ 594 203
s 1505
+ 1506 0
= 1507 20
imp 1508 83
all 1509
imp 1510 83
= 1507 8
imp 1512 83
all 1513
imp 1514 83
imp 92 1515
imp 1511 1516
all 1517
+ 130 147
s 1474
spec 109 1520 247
spec 1518 1519 1521
spec 1504 1474 1522
+ 1520 1
= 1524 1519
spec 1483 1 247
+ 1468 1
= 1527 0
= 0 1476
= 1476 0
+ 346 343
+ 345 342
= 1532 337
+ 357 354
= 1534 360
+ 363 362
= 1536 365
imp 1535 1537
imp 521 1538
+ 374 371
= 1540 8
+ 378 377
= 1542 380
imp 1541 1543
imp 521 1544
all 1545
+ 391 388
= 1547 8
+ 395 394
= 1549 213
imp 1548 1550
imp 534 1551
all 1552
all 1553
spec 1263 342 1264
spec 1554 54 1555
spec 1546 337 1556
spec 1539 0 1557
mp 521 1558 564
+ 344 341
= 1560 336
+ 356 353
= 1562 359
+ 452 451
= 1564 454
imp 1563 1565
imp 448 1566
+ 373 370
= 1568 8
+ 461 460
= 1570 463
imp 1569 1571
imp 448 1572
all 1573
+ 390 387
= 1575 8
+ 472 471
= 1577 213
imp 1576 1578
imp 468 1579
all 1580
all 1581
spec 1302 341 1303
spec 1582 1 1583
spec 1574 336 1584
spec 1567 8 1585
mp 448 1586 516
+ 523 522
= 1588 525
imp 519 1589
imp 351 1590
= 1588 380
imp 529 1592
imp 351 1593
all 1594
= 1588 213
imp 529 1596
imp 385 1597
all 1598
all 1599
spec 1328 54 1329
spec 1600 54 1601
spec 1595 335 1602
spec 1591 20 1603
mp 351 1604 443
mp 519 1605 574
mp 1561 1587 1606
mp 1533 1559 1607
= 147 343
= 9 0
= 1476 1340
imp 1610 1611
imp 1339 1612
= 130 0
= 1489 11
imp 1614 1615
imp 1344 1616
all 1617
spec 1355 147 1356
spec 1618 346 1619
spec 1613 343 1620
mp 578 1621 1014
+ 54 8
= 1623 0
+ 610 609
+ 342 608
= 1626 342
+ 354 615
= 1628 354
+ 619 618
= 1630 362
imp 1629 1631
imp 521 1632
+ 371 625
= 1634 8
+ 629 628
= 1636 380
imp 1635 1637
imp 521 1638
all 1639
+ 388 636
= 1641 8
+ 640 639
= 1643 213
imp 1642 1644
imp 534 1645
all 1646
all 1647
spec 1205 608 1206
spec 1648 54 1649
spec 1640 342 1650
spec 1633 0 1651
mp 521 1652 564
+ 341 607
= 1654 341
+ 353 614
= 1656 353
+ 451 669
= 1658 451
imp 1657 1659
imp 448 1660
+ 370 624
= 1662 8
+ 460 676
= 1664 463
imp 1663 1665
imp 448 1666
all 1667
+ 387 635
= 1669 8
+ 471 684
= 1671 213
imp 1670 1672
imp 468 1673
all 1674
all 1675
spec 488 607 511
spec 1676 1 1677
spec 1668 341 1678
spec 1661 8 1679
mp 448 1680 516
+ 522 707
= 1682 522
imp 351 1683
imp 448 1684
= 1682 463
imp 924 1686
imp 448 1687
all 1688
= 1682 213
imp 924 1690
imp 468 1691
all 1692
all 1693
+ 522 408
= 1695 213
imp 541 1696
imp 468 1697
all 1698
all 1699
all 1700
spec 497 54 510
spec 1701 1 1702
spec 1694 1 1703
spec 1689 54 1704
spec 1685 20 1705
mp 448 1706 516
mp 351 1707 443
mp 1655 1681 1708
mp 1627 1653 1709
= 1623 946
imp 88 1711
imp 944 1712
spec 961 0 962
spec 960 610 1714
spec 1713 609 1715
mp 740 1716 832
mp 741 1717 799
subst 1624 1625 343 1710 1718
spec 193 0 247
subst 1610 192 343 1719 1720
mp 1609 1622 1721
subst 1530 1531 338 1608 1722
refl 1519
law 1724
subst 1529 1519 338 1723 1725
= 1520 338
= 1468 1151
= 1527 1154
imp 1153 1729
imp 1728 1730
= 1487 8
+ 1487 1
= 1733 11
imp 1153 1734
imp 1732 1735
all 1736
= 1506 8
+ 1506 20
= 1739 11
imp 183 1740
imp 1738 1741
all 1742
all 1743
spec 190 1520 247
spec 1744 1 1745
spec 1737 338 1746
spec 1731 1020 1747
= 1468 0
+ 54 1474
+ 54 1467
= 1751 0
= 1474 1179
= 1467 0
= 1751 946
imp 1754 1755
imp 944 1756
= 1486 0
+ 54 1486
= 1759 11
imp 1758 1760
imp 950 1761
all 1762
spec 961 1474 962
spec 1763 610 1764
spec 1757 1179 1765
mp 740 1766 832
+ 343 840
+ 362 848
= 1769 1181
imp 847 1770
imp 351 1771
+ 377 857
= 1773 380
imp 856 1774
imp 351 1775
all 1776
+ 394 867
= 1778 213
imp 866 1779
imp 385 1780
all 1781
all 1782
spec 415 839 438
spec 1783 54 1784
spec 1777 345 1785
spec 1772 0 1786
mp 351 1787 443
mp 843 1788 940
= 1467 584
imp 945 1790
imp 582 1791
= 1486 11
imp 951 1793
imp 588 1794
all 1795
spec 601 20 602
spec 1796 343 1797
spec 1792 840 1798
mp 579 1799 834
mp 942 1800 1010
subst 1754 1768 1179 1789 1801
mp 1753 1767 1802
subst 1752 1180 338 1212 1803
spec 193 1474 247
subst 1749 1750 338 1804 1805
mp 1727 1748 1806
mp 1149 1807 1387
subst 1528 1021 338 1148 1808
subst 1528 338 1519 1726 1809
mp 1525 1526 1810
intro 1811
mp 1485 1523 1812
= 236 277
imp 1814 83
all 1815
imp 1816 83
= 256 291
imp 1818 83
all 1819
imp 1820 83
+ 291 8
= 1494 1822
imp 1823 83
all 1824
imp 1825 83
imp 166 1826
imp 1821 1827
+ 308 0
= 1829 594
imp 1830 83
all 1831
imp 1832 83
+ 1350 0
+ 594 8
= 1834 1835
imp 1836 83
all 1837
imp 1838 83
imp 92 1839
imp 1833 1840
all 1841
s 202
+ 1843 0
= 1844 96
imp 1845 83
all 1846
imp 1847 83
+ 1843 20
+ 1849 0
= 1850 119
imp 1851 83
all 1852
imp 1853 83
imp 92 1854
imp 1848 1855
all 1856
all 1857
spec 128 130 247
spec 1858 233 1859
spec 1842 147 1860
spec 1828 20 1861
= 130 233
imp 583 260
spec 94 130 247
spec 1864 233 1865
= 0 277
refl 233
law 1868
subst 1867 233 130 247 1869
mp 1863 1866 1870
mp 1817 1862 1871
mp 1463 1872 247
mp 1481 1813 1873
mp 1473 1475 1874
intro 1875
mp 1464 1466 1876
mp 105 1459 1877
intro 1878
imp 240 83
= 10 255
imp 1881 83
all 1882
imp 1883 83
imp 261 1884
spec 180 130 247
spec 1885 8 1886
+ 228 20
s 1888
+ 1889 0
= 1890 1888
imp 1891 83
all 1892
imp 1893 83
+ 130 8
spec 143 1895 247
+ 130 228
+ 1897 0
= 1898 1888
imp 1899 83
all 1900
imp 1901 83
= 1890 1897
imp 1903 83
all 1904
imp 1905 83
+ 255 96
s 1907
+ 1908 0
+ 228 255
= 1909 1910
imp 1911 83
all 1912
imp 1913 83
+ 1910 0
= 1915 8
imp 1916 83
all 1917
imp 1918 83
= 1909 8
imp 1920 83
all 1921
imp 1922 83
imp 1919 1923
imp 1914 1924
+ 308 111
s 1926
+ 1927 0
= 1928 20
imp 1929 83
all 1930
imp 1931 83
= 1928 8
imp 1933 83
all 1934
imp 1935 83
imp 92 1936
imp 1932 1937
all 1938
+ 9 130
s 1895
spec 109 1941 247
spec 1939 1940 1942
spec 1925 1895 1943
+ 1941 1
= 1945 1940
spec 1904 1 247
+ 1889 1
= 1948 0
+ 580 336
+ 51 1950
= 0 1897
= 1897 0
+ 580 341
+ 51 1954
+ 1955 346
+ 1954 345
= 1957 1950
+ 334 353
+ 1959 357
+ 334 359
= 1960 1961
+ 51 1959
+ 1963 363
+ 51 1961
= 1964 1965
imp 1962 1966
imp 448 1967
+ 355 370
+ 1969 374
= 1970 8
+ 51 1969
+ 1972 378
= 1973 463
imp 1971 1974
imp 448 1975
all 1976
+ 372 387
+ 1978 391
= 1979 8
+ 51 1978
+ 1981 395
= 1982 213
imp 1980 1983
imp 468 1984
all 1985
all 1986
+ 389 403
+ 1988 96
= 1989 8
+ 51 1988
+ 1991 408
= 1992 213
imp 1990 1993
imp 468 1994
all 1995
all 1996
all 1997
spec 497 1954 510
spec 1998 345 1999
spec 1987 1 2000
spec 1977 1950 2001
spec 1968 0 2002
mp 448 2003 516
+ 55 353
+ 2005 452
+ 55 359
= 2006 2007
imp 450 2008
imp 351 2009
+ 55 370
+ 2011 461
= 2012 380
imp 459 2013
imp 351 2014
all 2015
+ 55 387
+ 2017 472
= 2018 213
imp 470 2019
imp 385 2020
all 2021
all 2022
+ 55 403
+ 2024 408
= 2025 213
imp 480 2026
imp 385 2027
all 2028
all 2029
all 2030
spec 424 341 437
spec 2031 344 2032
spec 2023 54 2033
spec 2016 336 2034
spec 2010 8 2035
mp 351 2036 443
mp 446 2037 575
mp 1958 2004 2038
= 9 1955
+ 333 1959
= 130 2041
+ 2041 0
= 1897 2043
imp 583 2044
imp 2042 2045
= 228 8
= 1910 11
imp 589 2048
imp 2047 2049
all 2050
all 1348
spec 190 9 247
spec 2052 130 2053
spec 2051 1955 2054
spec 2046 346 2055
= 836 0
+ 580 607
+ 51 2058
+ 610 2059
+ 342 2058
= 2061 1954
+ 334 614
+ 354 2063
= 2064 1959
+ 51 2063
+ 619 2066
= 2067 1963
imp 2065 2068
imp 448 2069
+ 355 624
+ 371 2071
= 2072 8
+ 51 2071
+ 629 2074
= 2075 463
imp 2073 2076
imp 448 2077
all 2078
+ 372 635
+ 388 2080
= 2081 8
+ 51 2080
+ 640 2083
= 2084 213
imp 2082 2085
imp 468 2086
all 2087
all 2088
spec 881 2058 882
spec 2089 1 2090
spec 2079 1954 2091
spec 2070 0 2092
mp 448 2093 516
+ 55 614
+ 451 2095
= 2096 2005
imp 1657 2097
imp 521 2098
+ 55 624
+ 460 2100
= 2101 380
imp 1663 2102
imp 521 2103
all 2104
+ 55 635
+ 471 2106
= 2107 213
imp 1670 2108
imp 534 2109
all 2110
all 2111
+ 481 542
= 2113 213
imp 480 2114
imp 534 2115
all 2116
all 2117
all 2118
spec 557 341 558
spec 2119 607 2120
spec 2112 54 2121
spec 2105 341 2122
spec 2099 8 2123
mp 521 2124 564
mp 1655 2125 1708
mp 2062 2094 2126
= 8 2059
= 836 946
imp 183 2129
imp 944 2130
= 540 11
imp 945 2132
imp 950 2133
all 2134
spec 961 8 962
spec 2135 610 2136
spec 2131 2059 2137
mp 740 2138 832
+ 333 2063
= 0 2140
= 2140 0
+ 1 8
spec 6 8 247
+ 1 2058
+ 1 2063
= 2146 5
= 2063 0
+ 8 1
add0 8
law 2150
+ 8 607
+ 20 614
= 2153 28
refl 2152
law 2155
subst 2154 607 1 776 2156
= 2063 780
spec 56 8 247
refl 2058
law 2160
subst 2158 580 8 2159 2161
subst 2148 2152 2149 2157 2162
subst 2148 2149 8 2151 2163
refl 2145
law 2165
subst 2147 2058 8 2164 2166
+ 0 2063
= 2140 2168
refl 2059
law 2170
subst 2169 51 1 1004 2171
subst 2142 2145 2143 2167 2172
subst 2142 2143 8 2144 2173
subst 2141 2059 8 2174 2171
mp 2128 2139 2175
subst 2057 2060 1955 2127 2176
spec 193 8 247
subst 1614 1623 1955 2177 2178
mp 2040 2056 2179
mp 578 2180 1014
subst 1953 1956 1951 2039 2181
refl 1940
law 2183
subst 1952 1940 1951 2182 2184
+ 1951 1020
+ 1950 608
= 2187 1950
+ 1961 615
= 2189 1961
+ 1965 1026
= 2191 1965
imp 2190 2192
imp 448 2193
+ 355 1031
+ 2195 625
= 2196 8
+ 51 2195
+ 2198 1036
= 2199 463
imp 2197 2200
imp 448 2201
all 2202
+ 372 1042
+ 2204 636
= 2205 8
+ 51 2204
+ 2207 1047
= 2208 213
imp 2206 2209
imp 468 2210
all 2211
all 2212
+ 389 1055
+ 2214 96
= 2215 8
+ 51 2214
+ 2217 408
= 2218 213
imp 2216 2219
imp 468 2220
all 2221
all 2222
all 2223
spec 497 1950 510
spec 2224 608 2225
spec 2213 1 2226
spec 2203 1950 2227
spec 2194 0 2228
mp 448 2229 516
+ 2007 669
= 2231 2007
imp 1076 2232
imp 351 2233
+ 55 1031
+ 2235 676
= 2236 380
imp 1082 2237
imp 351 2238
all 2239
+ 55 1042
+ 2241 684
= 2242 213
imp 1090 2243
imp 385 2244
all 2245
all 2246
+ 55 1055
+ 2248 408
= 2249 213
imp 1099 2250
imp 385 2251
all 2252
all 2253
all 2254
spec 424 336 437
spec 2255 607 2256
spec 2247 54 2257
spec 2240 336 2258
spec 2234 8 2259
mp 351 2260 443
mp 1074 2261 1146
mp 2188 2230 2262
= 1941 1951
+ 333 1961
= 1889 2265
+ 2265 0
= 1948 2267
imp 1153 2268
imp 2266 2269
= 1908 8
+ 1908 1
= 2272 11
imp 1153 2273
imp 2271 2274
all 2275
= 1927 8
+ 1927 20
= 2278 11
imp 183 2279
imp 2277 2280
all 2281
all 2282
spec 190 1941 247
spec 2283 1 2284
spec 2276 1951 2285
spec 2270 1020 2286
= 1889 0
+ 54 1895
+ 54 1888
= 2290 0
+ 580 344
+ 51 2292
+ 610 2293
+ 342 2292
= 2295 1950
+ 334 356
+ 354 2297
= 2298 1961
+ 51 2297
+ 619 2300
= 2301 1965
imp 2299 2302
imp 448 2303
+ 355 373
+ 371 2305
= 2306 8
+ 51 2305
+ 629 2308
= 2309 463
imp 2307 2310
imp 448 2311
all 2312
+ 372 390
+ 388 2314
= 2315 8
+ 51 2314
+ 640 2317
= 2318 213
imp 2316 2319
imp 468 2320
all 2321
all 2322
spec 881 2292 882
spec 2323 1 2324
spec 2313 1950 2325
spec 2304 0 2326
mp 448 2327 516
+ 55 356
+ 451 2329
= 2330 2007
imp 450 2331
imp 521 2332
+ 55 373
+ 460 2334
= 2335 380
imp 459 2336
imp 521 2337
all 2338
+ 55 390
+ 471 2340
= 2341 213
imp 470 2342
imp 534 2343
all 2344
all 2345
spec 2119 344 2120
spec 2346 54 2347
spec 2339 336 2348
spec 2333 8 2349
mp 521 2350 564
mp 446 2351 575
mp 2296 2328 2352
= 1895 2293
= 1888 0
= 2290 946
imp 2355 2356
imp 944 2357
= 1907 0
+ 54 1907
= 2360 11
imp 2359 2361
imp 950 2362
all 2363
spec 961 1895 962
spec 2364 610 2365
spec 2358 2293 2366
mp 740 2367 832
+ 346 2059
+ 345 2058
= 2370 2292
+ 357 2063
= 2372 2297
+ 363 2066
= 2374 2300
imp 2373 2375
imp 448 2376
+ 374 2071
= 2378 8
+ 378 2074
= 2380 463
imp 2379 2381
imp 448 2382
all 2383
+ 391 2080
= 2385 8
+ 395 2083
= 2387 213
imp 2386 2388
imp 468 2389
all 2390
all 2391
+ 1256 408
= 2393 213
imp 1255 2394
imp 468 2395
all 2396
all 2397
all 2398
spec 497 345 510
spec 2399 2058 2400
spec 2392 1 2401
spec 2384 2292 2402
spec 2377 0 2403
mp 448 2404 516
+ 452 2095
= 2406 2329
imp 1273 2407
imp 521 2408
+ 461 2100
= 2410 380
imp 1279 2411
imp 521 2412
all 2413
+ 472 2106
= 2415 213
imp 1286 2416
imp 534 2417
all 2418
all 2419
+ 1295 542
= 2421 213
imp 1294 2422
imp 534 2423
all 2424
all 2425
all 2426
spec 557 344 558
spec 2427 607 2428
spec 2420 54 2429
spec 2414 344 2430
spec 2409 8 2431
mp 521 2432 564
mp 1271 2433 1335
mp 2371 2405 2434
= 1888 1340
imp 183 2436
imp 1339 2437
= 1907 11
imp 945 2439
imp 1344 2440
all 2441
spec 1355 8 1356
spec 2442 346 2443
spec 2438 2059 2444
mp 578 2445 1014
mp 2128 2446 2175
subst 2355 2369 2293 2435 2447
mp 2354 2368 2448
subst 2291 2294 1951 2353 2449
spec 193 1895 247
subst 2288 2289 1951 2450 2451
mp 2264 2287 2452
mp 1149 2453 1387
subst 1949 2186 1951 2263 2454
subst 1949 1951 1940 2185 2455
mp 1946 1947 2456
intro 2457
mp 1906 1944 2458
= 236 255
imp 2460 83
all 2461
imp 2462 83
= 1915 1404
imp 2464 83
all 2465
imp 2466 83
imp 260 2467
imp 2463 2468
= 256 308
imp 2470 83
all 2471
imp 2472 83
+ 288 0
= 2474 1417
imp 2475 83
all 2476
imp 2477 83
imp 92 2478
imp 2473 2479
all 2480
= 1829 96
imp 2482 83
all 2483
imp 2484 83
= 1834 119
imp 2486 83
all 2487
imp 2488 83
imp 92 2489
imp 2485 2490
all 2491
all 2492
spec 128 9 247
spec 2493 130 2494
spec 2481 130 2495
spec 2469 8 2496
mp 232 2497 247
mp 240 2498 247
mp 1902 2459 2499
mp 1894 1896 2500
intro 2501
mp 1880 1887 2502
mp 232 247 2503
mp 234 1879 2504
intro 2505
imp 242 83
imp 235 2507
mp 242 247 247
intro 2509
intro 2510
mp 2508 247 2511
intro 2512
dne 2513
mp 242 2506 2514
intro 2515
mp 235 247 247
intro 2517
intro 2518
mp 2508 247 2519
intro 2520
dne 2521
mp 235 2516 2522
intro 2523
intro 2524
gen 2525
gen 2526
gen 2527
intro 2528
imp 158 83
spec 180 0 247
spec 179 8 2531
mp 2530 2532 247
mp 166 247 2533
intro 2534
dne 2535
intro 2536
gen 2537
gen 2538
mp 227 2529 2539
intro 2540
v n7
* 2542 8
+ 2543 203
* 202 8
+ 2545 111
+ 2544 2546
= 2547 0
* 204 0
+ 2549 206
+ 2542 202
* 2551 8
+ 203 111
+ 2552 2553
= 2554 0
+ 70 206
* 96 8
+ 2557 2553
+ 2557 0
= 2558 2559
refl 2556
law 2561
subst 2560 206 8 247 2562
+ 64 2553
= 2554 2564
refl 2550
law 2566
subst 2565 204 20 247 2567
subst 2555 2556 213 2563 2568
* 0 203
* 0 202
+ 96 111
+ 2571 2572
+ 2570 2573
= 0 2554
+ 2570 2571
+ 2576 2572
* 8 202
* 8 2542
+ 2578 2579
+ 2580 0
+ 2579 0
+ 2578 2582
= 2581 2583
* 20 2542
+ 2585 8
+ 2586 0
+ 2585 11
= 2587 2588
all 2589
spec 26 2570 247
spec 2590 2571 2591
spec 2584 2572 2592
+ 2576 206
+ 2580 2553
= 2595 2581
+ 203 0
+ 0 203
= 2597 2598
spec 18 111 247
spec 2599 96 2600
refl 2594
law 2602
subst 2596 206 2572 2601 2603
+ 0 2553
= 2554 2605
= 2552 0
+ 203 202
* 2608 0
+ 202 2542
* 2610 8
= 2611 0
+ 210 208
+ 2545 2543
= 2614 0
+ 2570 208
+ 2578 2543
+ 2578 0
= 2617 2618
* 2542 0
* 0 2542
= 2620 2621
spec 66 202 247
spec 2622 0 2623
refl 2616
law 2625
subst 2619 208 2571 2624 2626
+ 0 2543
= 2614 2628
= 208 2571
spec 66 203 247
spec 2630 0 2631
refl 2613
law 2633
subst 2629 210 2570 2632 2634
subst 2615 2616 2576 2627 2635
* 2610 0
+ 208 2620
= 2637 2638
+ 2542 8
* 2640 0
+ 2620 59
= 2641 2642
all 2643
spec 80 203 247
spec 2644 202 2645
spec 2639 0 2646
subst 2612 2613 2576 2636 2647
= 2552 64
+ 2542 0
+ 0 2542
= 2650 2651
spec 18 202 247
spec 2652 203 2653
refl 2549
law 2655
subst 2649 204 2608 2654 2656
subst 2607 2609 2576 2648 2657
subst 2606 2549 2576 2658 2567
subst 2555 2594 2577 2604 2659
subst 2555 2577 2574 2593 2660
subst 2575 2550 2574 2661 2567
+ 2571 111
+ 2570 96
+ 2663 2664
+ 2579 203
+ 2578 111
+ 2666 2667
= 2668 0
+ 2570 2572
+ 2571 2670
+ 2579 2618
= 2672 2583
v n8
* 20 2674
+ 2675 11
+ 2675 0
+ 8 2677
= 2676 2678
all 2679
spec 37 2571 247
spec 2680 2570 2681
spec 2673 2572 2682
+ 111 2664
+ 2571 2684
+ 203 2667
+ 2579 2686
= 2687 2582
= 2686 0
+ 2570 206
+ 2578 2553
= 2691 2618
refl 2690
law 2693
subst 2692 206 2572 2601 2694
+ 203 2618
+ 2578 2597
= 2696 2697
+ 202 11
+ 202 0
+ 8 2700
= 2699 2701
all 2702
spec 37 111 247
spec 2703 2570 2704
spec 2698 96 2705
subst 2689 2690 2670 2695 2706
refl 2685
law 2708
subst 2688 2684 2670 2707 2709
+ 2666 0
+ 2579 2597
= 2711 2712
+ 2675 8
+ 2714 0
= 2715 2676
all 2716
spec 26 2571 247
spec 2717 111 2718
spec 2713 2664 2719
subst 2669 2685 2671 2710 2720
subst 2669 2671 2574 2683 2721
+ 2663 211
+ 2666 2546
= 2724 2711
+ 0 111
= 2546 2726
refl 211
law 2728
subst 2727 210 2570 2632 2729
refl 2723
law 2731
subst 2725 211 2664 2730 2732
+ 0 2546
= 2547 2734
= 2544 2598
refl 209
law 2737
subst 2736 208 2571 2624 2738
refl 212
law 2740
subst 2735 209 2663 2739 2741
subst 2548 2723 2665 2733 2742
subst 2548 2665 2574 2722 2743
subst 2548 2574 2550 2662 2744
subst 2548 2550 213 2569 2745
intro 2746
intro 2747
gen 2748
gen 2749
gen 2750
gen 2751
gen 2752
gen 2753
gen 2754
mp 223 2541 2755
intro 2756
+ 352 8
= 0 2758
= 2758 0
spec 6 0 247
= 2758 16
refl 196
law 2763
subst 2762 195 1 772 2764
subst 2760 5 0 2761 2765
subst 2759 196 0 2766 2764
subst 183 0 196 2767 247
intro 2768
gen 2769
gen 2770
gen 2771
mp 201 2757 2772
intro 2773
spec 18 0 247
spec 17 54 2775
s 2
s 2149
= 2778 147
refl 2777
law 2780
subst 2779 2 0 760 2781
addS 0 1
law 2783
subst 606 2777 147 2782 2784
subst 1867 233 147 2785 1869
subst 1610 233 192 2776 2786
gen 2787
mp 194 2774 2788
intro 2789
= 206 0
+ 8 20
+ 20 96
= 2793 28
refl 2792
law 2795
subst 2794 20 0 247 2796
+ 0 96
= 206 2798
refl 184
law 2800
subst 2799 96 8 247 2801
subst 2791 2792 11 2797 2802
intro 2803
intro 2804
gen 2805
gen 2806
gen 2807
gen 2808
mp 191 2790 2809
intro 2810
= 0 8
imp 2812 83
spec 169 0 247
spec 168 8 2814
imp 105 83
imp 2816 246
spec 160 8 247
spec 2817 0 2818
mp 154 2819 247
mp 158 2815 2820
imp 183 105
spec 94 8 247
spec 2822 0 2823
refl 0
law 2825
subst 2812 0 8 247 2826
mp 88 2824 2827
mp 92 247 2828
intro 2829
mp 2813 2821 2830
intro 2831
gen 2832
gen 2833
mp 181 2811 2834
intro 2835
= 131 20
imp 2837 83
all 2838
imp 2839 83
spec 143 8 247
imp 92 253
imp 240 2842
= 256 20
imp 2844 83
all 2845
imp 2846 83
imp 92 260
imp 2847 2848
all 2849
spec 109 9 247
spec 2850 0 2851
spec 2843 8 2852
imp 183 83
imp 2854 253
imp 105 2855
spec 169 8 247
spec 2856 0 2857
mp 92 2858 247
mp 162 2859 247
mp 166 2853 2860
mp 158 2861 247
mp 2840 2841 2862
intro 2863
dne 2864
intro 2865
intro 2866
gen 2867
gen 2868
mp 174 2836 2869
intro 2870
spec 152 0 247
mp 146 2872 247
= 256 96
imp 2874 83
all 2875
imp 2876 83
spec 2875 0 247
= 1404 0
= 0 96
= 0 117
refl 119
law 2882
subst 2881 119 20 247 2883
refl 20
law 2885
subst 2880 20 119 2884 2886
= 1404 112
= 0 20
refl 8
law 2890
subst 2889 8 147 247 2891
+ 54 2798
+ 96 147
+ 111 9
= 0 2895
= 2895 0
+ 96 192
+ 111 1623
= 2899 0
+ 54 97
+ 111 8
+ 54 2902
= 2903 192
= 112 2726
spec 18 96 247
spec 2905 0 2906
refl 2901
law 2908
subst 2904 97 2798 2907 2909
+ 111 192
+ 54 112
= 2911 2912
+ 203 11
+ 8 2597
= 2914 2915
all 2916
spec 37 96 247
spec 2917 54 2918
spec 2913 0 2919
subst 2900 2901 2893 2910 2920
= 2895 112
refl 2894
law 2923
subst 2922 147 192 2787 2924
subst 2897 2898 2893 2921 2925
subst 2896 2894 2893 2926 2924
+ 540 0
+ 952 8
= 2929 0
+ 952 0
= 2931 2912
+ 1623 0
+ 54 11
= 2933 2934
all 2935
spec 26 54 247
spec 2936 96 2937
spec 2932 0 2938
subst 2930 2901 2893 2910 2939
= 1404 16
spec 2905 54 2906
= 0 1425
= 1425 0
+ 96 1
s 2945
+ 111 1
s 2947
= 2948 147
add0 96
law 2950
refl 2946
law 2952
subst 2949 2945 96 2951 2953
addS 96 1
law 2955
subst 2944 2946 228 2954 2956
refl 594
law 2958
subst 2943 594 228 2957 2959
subst 589 594 540 2942 2960
refl 236
law 2962
subst 2941 228 540 2961 2963
subst 2879 2928 2893 2940 2964
subst 2879 2893 2894 2927 2965
subst 2888 147 8 2892 2966
subst 2879 119 20 2887 2967
mp 237 2878 2968
intro 2969
mp 2877 247 2970
intro 2971
gen 2972
mp 150 2873 2973
intro 2974
dne 2975
mp 240 247 2976
intro 2977
= 96 97
subst 2812 0 1 247 2826
= 0 2945
refl 980
law 2982
subst 2981 980 20 982 2983
subst 2979 1 0 2980 2984
subst 945 28 8 247 2985
mp 40 247 2986
intro 2987
dne 2988
mp 240 247 2989
intro 2990
mp 146 2978 2991
intro 2992
dne 2993
mp 240 247 2994
intro 2995
gen 2996
mp 91 247 2997
intro 2998
dne 2999
intro 3000
intro 3001
gen 3002
gen 3003
mp 170 2871 3004
intro 3005
= 11 130
imp 3007 83
all 3008
imp 3009 83
imp 224 3010
all 3011
imp 160 3012
all 3013
imp 86 83
= 11 1
imp 3016 83
all 3017
imp 3018 83
imp 3015 3019
all 3020
ind 160
spec 86 0 247
mp 86 247 3023
intro 3024
dne 3025
intro 3026
gen 3027
mp 3021 3022 3028
= 28 228
imp 3030 83
all 3031
imp 3032 83
= 11 255
imp 3034 83
all 3035
imp 3036 83
spec 137 0 247
spec 136 20 3038
= 112 8
imp 3040 83
all 3041
imp 3042 83
imp 3043 83
imp 3044 265
spec 3045 0 247
= 256 9
imp 3047 83
all 3048
imp 3049 83
imp 3043 3050
spec 137 20 247
spec 3051 0 3052
mp 105 3053 247
subst 260 147 8 2892 3054
mp 240 247 3055
intro 3056
mp 2816 3046 3057
mp 246 3039 3058
subst 3037 147 8 2892 3059
mp 3033 247 3060
intro 3061
gen 3062
mp 150 2873 3063
intro 3064
dne 3065
mp 3010 247 3066
intro 3067
= 11 228
imp 3069 83
all 3070
imp 3071 83
spec 86 9 247
subst 3072 1 0 2980 3073
mp 3010 247 3074
intro 3075
mp 146 3068 3076
intro 3077
dne 3078
intro 3079
gen 3080
intro 3081
gen 3082
mp 3014 3029 3083
mp 161 3006 3084
intro 3085
= 147 1
imp 3087 83
= 9 147
imp 3089 83
all 3090
imp 3091 83
imp 3088 3092
imp 152 3093
all 3094
imp 1378 83
= 1 147
imp 3097 83
all 3098
imp 3099 83
imp 3096 3100
ind 152
mp 1378 247 1384
intro 3103
dne 3104
intro 3105
mp 3101 3102 3106
= 147 147
spec 3090 0 247
refl 147
law 3110
mp 3108 3109 3111
intro 3112
intro 3113
intro 3114
gen 3115
mp 3095 3107 3116
mp 153 3086 3117
intro 3118
nz 0
law 3120
+ 8 147
= 3122 2149
+ 0 9
= 3124 2
= 9 1
imp 3125 3126
+ 0 130
= 3128 16
= 130 8
imp 3129 3130
all 3131
spec 49 147 247
spec 3132 1 3133
spec 3127 8 3134
+ 20 9
= 3136 0
= 1895 0
= 0 980
refl 2149
law 3140
subst 3139 2149 8 2151 3141
subst 3138 8 2149 3142 247
+ 54 16
= 0 1895
+ 836 8
= 3146 0
+ 54 21
= 3148 192
= 28 45
spec 18 8 247
spec 3150 0 3151
refl 2934
law 3153
subst 3149 11 16 3152 3154
+ 836 0
+ 54 28
= 3156 3157
spec 2936 8 2937
spec 3158 0 3159
subst 3147 2934 3144 3155 3160
= 1895 16
spec 3150 54 3151
= 0 291
= 291 0
s 980
= 3166 147
refl 2778
law 3168
subst 3167 2149 8 2151 3169
addS 8 1
law 3171
subst 3165 2778 9 3170 3172
refl 277
law 3174
subst 3164 277 9 3173 3175
subst 1614 277 1623 3163 3176
refl 10
law 3178
subst 3162 9 1623 3177 3179
subst 3138 2933 3144 3161 3180
subst 3145 10 3144 3181 3179
+ 8 192
+ 20 1623
= 3184 0
+ 20 192
= 3186 3157
+ 96 11
+ 8 97
= 3188 3189
all 3190
spec 37 8 247
spec 3191 54 3192
spec 3187 0 3193
subst 3185 2934 3144 3155 3194
= 3136 28
refl 3122
law 3197
subst 3196 147 192 2787 3198
subst 3137 3183 3144 3195 3199
subst 3137 3144 10 3182 3200
subst 3137 10 2149 3143 3201
mp 3123 3135 3202
mp 3087 3121 3203
mp 83 247 3204
intro 3205
gen 3206
mp 141 247 3207
intro 3208
dne 3209
intro 3210
gen 3211
mp 144 3119 3212
intro 3213
= 236 130
imp 3215 83
all 3216
imp 3217 83
spec 3216 0 247
= 269 147
= 0 119
refl 28
law 3222
subst 3221 28 8 247 3223
subst 2889 8 28 3224 2891
+ 54 45
s 28
s 119
= 0 3228
= 3228 0
+ 45 54
+ 8 96
+ 3232 54
= 3233 0
+ 0 836
= 3183 2934
spec 37 0 247
spec 36 54 3237
spec 3236 20 3238
+ 0 291
+ 8 594
= 3241 11
= 97 2798
spec 18 20 247
spec 3243 54 3244
refl 3240
law 3246
subst 3242 291 836 3245 3247
+ 3232 0
= 3249 3189
spec 26 0 247
spec 25 20 3251
spec 3250 54 3252
subst 3234 3240 3235 3248 3253
subst 3234 3235 3226 3239 3254
s 45
= 0 3233
+ 45 1
s 3258
+ 3232 1
s 3260
= 3261 147
add0 45
law 3263
refl 3259
law 3265
subst 3262 3258 45 3264 3266
addS 45 1
law 3268
subst 3234 3259 3256 3267 3269
refl 3231
law 3271
subst 3257 3231 3256 3270 3272
= 3228 147
spec 3243 0 3244
refl 3227
law 3276
subst 3274 28 45 3275 3277
subst 3230 3256 3231 3273 3278
subst 3230 3231 3226 3255 3279
subst 3229 3227 3226 3280 3277
+ 540 8
= 3282 0
+ 54 119
= 3284 192
refl 3157
law 3286
subst 3285 28 45 3275 3287
= 2928 2901
spec 2936 20 2937
spec 3289 0 3290
subst 3283 3157 3226 3288 3291
= 269 16
= 0 594
= 594 0
= 2946 147
refl 3166
law 3297
subst 3296 980 20 982 3298
addS 20 1
law 3300
subst 3295 3166 130 3299 3301
refl 291
law 3303
subst 3294 291 130 3302 3304
subst 583 291 836 3245 3305
refl 131
law 3307
subst 3293 130 836 3306 3308
subst 1214 3156 3226 3292 3309
subst 1214 3226 3227 3281 3310
subst 3220 28 8 3225 3311
mp 132 3219 3312
intro 3313
mp 3218 247 3314
intro 3315
gen 3316
mp 91 247 3317
intro 3318
dne 3319
intro 3320
gen 3321
gen 3322
mp 138 3214 3323
intro 3324
+ 203 96
+ 3326 0
= 3327 117
imp 3328 83
all 3329
imp 3330 83
+ 202 111
+ 3332 0
= 3333 3326
imp 3334 83
all 3335
imp 3336 83
+ 3326 11
= 3338 117
spec 3335 11 247
+ 3332 21
= 3341 2798
+ 203 8
= 0 203
+ 202 20
= 0 3345
refl 3343
law 3347
subst 3346 3343 111 247 3348
refl 111
law 3350
subst 3344 111 3343 3349 3351
+ 3345 0
= 3341 3353
= 0 2902
refl 97
law 3356
subst 3355 97 20 247 3357
subst 2880 20 97 3358 2886
= 3341 0
+ 96 203
+ 8 3361
+ 0 3362
+ 3343 97
+ 3345 2902
= 0 3365
= 3365 0
+ 8 203
+ 3368 2798
+ 20 202
+ 8 111
+ 3370 3371
= 3372 0
+ 0 3361
+ 8 3374
spec 3191 0 3192
spec 35 3361 3376
+ 203 2798
+ 8 3378
+ 202 3371
+ 20 3380
= 3381 28
= 3380 0
+ 0 3326
+ 8 3332
= 3385 11
+ 0 202
= 2700 3387
spec 18 203 247
spec 3388 96 3389
refl 3384
law 3391
subst 3386 3326 3361 3390 3392
+ 2542 11
+ 8 2650
= 3394 3395
all 3396
spec 37 203 247
spec 3397 0 3398
spec 2702 96 3399
subst 3383 3384 3374 3393 3400
refl 3379
law 3402
subst 3382 3378 3374 3401 3403
+ 3370 0
+ 20 2700
= 3405 3406
+ 119 0
= 3408 3188
all 3409
spec 26 8 247
spec 3410 203 3411
spec 3407 2798 3412
subst 3373 3379 3375 3404 3413
subst 3373 3375 3363 3377 3414
+ 3368 97
+ 3370 2902
= 3417 3405
refl 3416
law 3419
subst 3418 97 2798 2907 3420
+ 0 2902
= 3365 3422
spec 3388 8 3389
refl 3364
law 3425
subst 3423 3343 3368 3424 3426
subst 3367 3416 3369 3421 3427
subst 3367 3369 3363 3415 3428
subst 3366 3364 3363 3429 3426
+ 3361 16
+ 111 202
+ 3432 2792
= 3433 0
+ 0 3368
+ 96 3435
+ 8 3370
+ 111 3437
= 3438 0
+ 96 3368
+ 0 3440
+ 111 3370
+ 8 3442
= 3443 11
+ 111 28
+ 20 112
= 3445 3446
spec 2917 8 2918
spec 3447 203 3448
refl 3441
law 3450
subst 3444 3440 3362 3449 3451
+ 111 11
+ 8 112
= 3453 3454
spec 2917 0 2918
spec 3455 3368 3456
subst 3439 3441 3363 3452 3457
+ 203 16
+ 96 3459
+ 202 2792
+ 111 3461
= 3462 112
= 3461 0
+ 0 3343
+ 8 3345
= 3466 11
refl 3465
law 3468
subst 3467 3343 3368 3424 3469
spec 2702 8 3399
subst 3464 3465 3435 3470 3471
refl 3460
law 3473
subst 3463 3459 3435 3472 3474
+ 3432 0
+ 111 2700
= 3476 3477
+ 3343 0
= 3479 2914
all 3480
spec 26 96 247
spec 3481 203 3482
spec 3478 16 3483
subst 3434 3460 3436 3475 3484
subst 3434 3436 3363 3458 3485
+ 3361 11
+ 3432 21
= 3488 3476
refl 3487
law 3490
subst 3489 11 16 3152 3491
+ 0 21
= 3341 3493
refl 3338
law 3495
subst 3494 3326 3361 3390 3496
subst 3360 3487 3431 3492 3497
subst 3360 3431 3363 3486 3498
subst 3360 3363 3364 3430 3499
subst 3354 97 20 3359 3500
subst 3342 3343 111 3352 3501
mp 3339 3340 3502
intro 3503
mp 3337 247 3504
intro 3505
gen 3506
mp 100 247 3507
intro 3508
dne 3509
mp 3331 247 3510
intro 3511
gen 3512
mp 115 247 3513
intro 3514
dne 3515
intro 3516
intro 3517
gen 3518
gen 3519
gen 3520
gen 3521
mp 129 3325 3522
intro 3523
= 112 20
imp 3525 83
all 3526
imp 3527 83
= 2597 96
imp 3529 83
all 3530
imp 3531 83
= 3453 20
spec 3530 11 247
+ 203 21
= 3535 0
= 3535 16
= 0 111
+ 203 20
= 0 3539
refl 2902
law 3541
subst 3540 2902 96 247 3542
refl 96
law 3544
subst 3538 96 2902 3543 3545
+ 0 3371
+ 2902 0
+ 3539 8
= 0 3549
= 3549 0
+ 3371 0
+ 20 203
+ 3553 8
= 3554 0
+ 8 2726
spec 35 111 3376
+ 20 3343
= 3558 28
spec 2599 0 2600
refl 3454
law 3561
subst 3559 112 2726 3560 3562
+ 3553 0
+ 20 2597
= 3564 3565
spec 3410 111 3411
spec 3566 0 3567
subst 3555 3454 3556 3563 3568
subst 3555 3556 3547 3557 3569
= 3549 16
spec 2599 8 2600
refl 3548
law 3573
subst 3571 2902 3371 3572 3574
subst 3551 3552 3547 3570 3575
subst 3550 3548 3547 3576 3574
+ 111 16
+ 203 2792
= 3579 0
+ 8 3539
= 3581 11
refl 3422
law 3583
subst 3582 2902 3371 3572 3584
spec 2703 0 2704
spec 2916 8 3586
subst 3580 3422 3547 3585 3587
= 3535 2597
refl 3453
law 3590
subst 3589 11 16 3152 3591
subst 3536 3578 3547 3588 3592
subst 3536 3547 3548 3577 3593
subst 3537 2902 96 3546 3594
subst 3536 97 20 3359 3595
mp 3533 3534 3596
intro 3597
mp 3532 247 3598
intro 3599
gen 3600
mp 100 247 3601
intro 3602
dne 3603
mp 3528 247 3604
intro 3605
gen 3606
mp 100 247 3607
intro 3608
dne 3609
intro 3610
intro 3611
gen 3612
gen 3613
gen 3614
mp 110 3524 3615
intro 3616
= 2149 0
spec 90 1 247
= 980 0
subst 3620 8 0 247 2151
mp 3618 3619 3621
intro 3622
intro 3623
gen 3624
gen 3625
mp 95 3617 3626
intro 3627
spec 84 0 247
mp 6 3629 2761
intro 3630
gen 3631
mp 87 3628 3632
intro 3633
* 184 8
= 3635 0
* 0 21
* 8 184
= 3638 0
* 0 20
+ 3640 64
* 8 96
* 8 20
+ 3642 3643
= 3644 0
+ 70 64
+ 2557 3643
= 3647 2559
spec 66 0 247
spec 65 8 3649
refl 3646
law 3651
subst 3648 64 59 3650 3652
+ 0 3643
= 3644 3654
spec 65 20 3649
refl 3641
law 3657
subst 3655 3640 70 3656 3658
subst 3645 3646 77 3653 3659
* 8 97
+ 3642 59
= 3661 3662
spec 74 0 247
spec 73 20 3664
spec 3663 8 3665
subst 3639 3641 77 3660 3666
* 184 0
* 0 184
= 3668 3669
spec 66 21 247
spec 3670 0 3671
subst 3636 3637 77 3667 3672
gen 3673
gen 3674
gen 3675
mp 81 3634 3676
intro 3677
* 20 3122
* 20 147
+ 69 3680
= 3679 3681
imp 72 3682
all 3683
* 8 2
* 8 1
+ 59 3686
= 3685 3687
ind 72
* 20 2149
= 3690 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3694 3695
* 20 1
= 0 3697
mul0 8
law 3699
refl 3686
law 3701
subst 3698 3686 1 3700 3702
refl 3693
law 3704
subst 3696 1 3686 3703 3705
= 0 3694
add0 59
law 3708
subst 3707 3693 59 3709 3705
subst 3692 3693 3687 3706 3710
= 3690 70
refl 3685
law 3713
subst 3712 2 0 760 3714
subst 3691 59 3687 3711 3715
mp 3688 3689 3716
* 96 3136
= 3718 0
* 20 12
s 21
* 96 3721
= 3722 0
+ 68 20
* 96 21
+ 3725 96
= 3726 0
+ 71 20
* 96 20
+ 3729 2557
+ 3730 96
= 3731 0
+ 70 20
+ 69 3733
+ 2557 96
+ 3729 3735
+ 3729 0
= 3736 3737
* 96 9
= 0 3739
mulS 20 0
law 3741
refl 3680
law 3743
subst 3740 3680 3733 3742 3744
refl 3734
law 3746
subst 3738 3733 3680 3745 3747
+ 3730 0
+ 3729 2559
= 3749 3750
* 111 96
+ 3752 8
+ 3753 0
+ 3752 11
= 3754 3755
all 3756
spec 26 69 247
spec 3757 70 3758
spec 3751 20 3759
subst 3732 3734 3681 3748 3760
= 3726 2798
refl 3724
law 3763
subst 3762 68 71 247 3764
subst 3727 3728 3681 3761 3765
mulS 20 11
law 3767
subst 3723 3724 3681 3766 3768
* 96 0
= 3718 3770
addS 8 0
law 3772
refl 3679
law 3774
subst 3771 3122 12 3773 3775
subst 3719 3720 3681 3769 3776
intro 3777
gen 3778
mp 3684 3717 3779
gen 3780
gen 3781
mp 75 3678 3782
intro 3783
* 8 147
* 147 8
= 3785 3786
imp 65 3787
all 3788
* 0 1
= 3790 51
ind 65
= 3686 0
= 0 333
refl 51
law 3795
subst 3794 51 1 1004 3796
mul0 0
law 3798
subst 3793 1 51 3797 3799
mp 3791 3792 3800
* 20 9
= 3802 0
+ 59 8
+ 69 20
= 3805 0
+ 64 8
* 9 20
= 0 3808
spec 62 0 247
spec 61 8 3810
refl 3786
law 3812
subst 3809 3786 3807 3811 3813
= 3805 45
refl 3804
law 3816
subst 3815 59 64 247 3817
subst 3806 3807 3786 3814 3818
mulS 8 0
law 3820
subst 3803 3804 3786 3819 3821
intro 3822
gen 3823
mp 3789 3801 3824
gen 3825
mp 67 3784 3826
intro 3827
* 9 147
+ 3785 147
= 3829 3830
imp 61 3831
all 3832
* 147 1
+ 3790 1
= 3834 3835
ind 61
* 9 1
= 3838 0
+ 3686 1
= 0 3840
add0 3790
law 3842
refl 3835
law 3844
subst 3841 3835 3790 3843 3845
= 0 3686
refl 3790
law 3848
subst 3847 3790 1 3799 3849
subst 1153 3790 3835 3846 3850
mul0 147
law 3852
subst 3839 1 3835 3851 3853
mp 3836 3837 3854
* 130 9
= 3856 0
+ 58 9
* 130 8
+ 3859 130
= 3860 0
+ 60 9
+ 69 8
+ 3863 130
= 3864 0
+ 60 8
s 3866
+ 3863 20
s 3868
= 3869 0
+ 3804 0
s 3871
+ 3805 8
s 3873
= 3874 0
+ 3804 147
+ 3805 9
= 3877 3124
= 0 3802
refl 3785
law 3880
subst 3879 3785 3804 3821 3881
refl 3876
law 3883
subst 3878 3804 3785 3882 3884
= 0 3877
addS 3804 0
law 3887
subst 3886 3876 3872 3888 3884
subst 3875 3876 3830 3885 3889
= 3869 147
+ 3863 0
+ 3695 8
= 3892 3893
+ 3729 8
+ 3895 0
+ 3737 8
= 3896 3897
all 3898
spec 32 59 247
spec 3899 0 3900
spec 3894 8 3901
refl 3867
law 3903
subst 3891 3866 3871 3902 3904
subst 3870 3872 3830 3890 3905
addS 60 8
law 3907
subst 3865 3867 3830 3906 3908
= 3860 3128
refl 3858
law 3911
subst 3910 58 60 247 3912
subst 3861 3862 3830 3909 3913
mulS 9 0
law 3915
subst 3857 3858 3830 3914 3916
intro 3917
gen 3918
mp 3833 3855 3919
gen 3920
mp 63 3828 3921
intro 3922
* 54 147
= 3924 147
imp 56 3925
all 3926
* 54 1
= 3928 1
ind 56
mul0 54
law 3931
mp 3929 3930 3932
* 54 9
= 3934 0
+ 580 54
= 3936 0
s 919
+ 580 1
s 3939
= 3940 0
s 55
s 580
= 3943 147
refl 3942
law 3945
subst 3944 55 0 247 3946
= 3940 147
add0 55
law 3949
refl 3938
law 3951
subst 3948 919 55 3950 3952
subst 3941 3942 147 3947 3953
addS 55 1
law 3955
subst 3937 3938 147 3954 3956
mulS 54 0
law 3958
subst 3935 523 147 3957 3959
intro 3960
gen 3961
mp 3927 3933 3962
mp 57 3923 3963
intro 3964
* 1 147
= 3966 1
imp 52 3967
all 3968
* 1 1
= 3970 1
ind 52
mul0 1
law 3973
mp 3971 3972 3974
* 1 9
= 3976 0
+ 333 1
= 3978 0
add0 51
law 3980
subst 3979 51 1 247 3981
mulS 1 0
law 3983
subst 3977 707 1 3982 3984
intro 3985
gen 3986
mp 3969 3975 3987
mp 53 3965 3988
intro 3989
= 97 28
= 96 20
imp 3991 3992
= 112 11
= 111 8
imp 3994 3995
all 3996
spec 43 20 247
spec 3997 8 3998
spec 3993 0 3999
= 119 0
= 3232 0
spec 17 8 2775
subst 4002 16 11 4003 247
subst 4001 45 11 4004 3275
mp 39 4000 4005
intro 4006
gen 4007
gen 4008
gen 4009
mp 50 3990 4010
intro 4011
+ 20 147
= 4013 3122
imp 4014 40
imp 41 4015
all 4016
= 2149 2
imp 4018 88
ind 41
subst 3620 2 0 760 247
subst 183 2149 0 4021 3142
intro 4022
mp 4019 4020 4023
= 3227 12
inj 28 11
law 4026
+ 96 9
= 4028 0
subst 4029 3122 12 3773 247
= 0 4028
addS 20 0
law 4032
refl 4013
law 4034
subst 4031 4013 3227 4033 4035
subst 3230 4013 12 4030 4036
mp 4025 4027 4037
mp 39 247 4038
intro 4039
intro 4040
gen 4041
mp 4017 4024 4042
gen 4043
gen 4044
mp 44 4012 4045
intro 4046
+ 96 21
= 4048 0
+ 184 8
= 4050 0
+ 2792 0
+ 2793 0
+ 20 97
= 4053 4054
spec 3410 20 3411
spec 4055 0 4056
= 4050 16
spec 3243 8 3244
refl 22
law 4060
subst 4058 21 2792 4059 4061
subst 4051 4052 34 4057 4062
= 0 4050
+ 184 0
+ 96 28
= 4065 4066
= 3548 3453
all 4068
spec 26 20 247
spec 4069 8 4070
spec 4067 0 4071
subst 4064 22 23 4072 4061
subst 4049 22 34 4063 4073
gen 4074
gen 4075
gen 4076
mp 38 4047 4077
intro 4078
+ 20 16
+ 119 20
= 0 4081
spec 4069 0 4070
spec 3409 8 4083
refl 29
law 4085
subst 4082 29 4080 4084 4086
= 4048 97
refl 23
law 4089
subst 4088 11 16 3152 4090
subst 4049 4080 29 4087 4091
subst 4051 23 29 4092 4072
gen 4093
gen 4094
gen 4095
mp 33 4079 4096
intro 4097
+ 21 147
+ 20 3122
= 4099 4100
imp 24 4101
all 4102
+ 11 1
+ 8 2
= 4104 4105
ind 24
+ 21 1
= 4108 0
= 21 28
= 0 2149
refl 2
law 4112
subst 4111 2 0 760 4113
refl 11
law 4115
subst 4110 0 2 4114 4116
add0 11
law 4118
subst 4109 11 4105 4117 4119
mp 4106 4107 4120
+ 184 9
= 4122 0
s 22
s 4050
= 4125 0
s 23
s 4048
= 4128 0
+ 20 12
+ 96 3721
= 4131 97
= 0 3136
subst 4133 3122 12 3773 3198
refl 4130
law 4135
subst 4132 12 3122 4134 4136
= 0 4131
addS 20 11
law 4139
subst 4138 4130 4127 4140 4136
subst 4129 4130 4100 4137 4141
= 4125 147
refl 4124
law 4144
subst 4143 22 23 247 4145
subst 4126 4127 4100 4142 4146
addS 21 0
law 4148
subst 4123 4124 4100 4147 4149
intro 4150
gen 4151
mp 4103 4121 4152
gen 4153
gen 4154
mp 27 4098 4155
intro 4156
+ 147 8
= 3122 4158
imp 17 4159
all 4160
= 2 5
ind 17
= 0 2143
refl 5
law 4165
subst 4164 5 0 2761 4166
subst 3618 0 5 4167 760
mp 4162 4163 4168
= 3721 0
s 16
+ 9 20
= 0 4172
spec 14 0 247
spec 13 8 4174
refl 4158
law 4176
subst 4173 4158 4171 4175 4177
= 3721 147
refl 12
law 4180
subst 4179 11 16 247 4181
subst 4170 4171 4158 4178 4182
subst 3137 12 4158 4183 3773
intro 4184
gen 4185
mp 4161 4169 4186
gen 4187
mp 19 4157 4188
intro 4189
+ 9 147
s 3122
= 4191 4192
imp 13 4193
all 4194
+ 147 1
= 4196 2777
ind 13
+ 9 1
= 4199 0
subst 3089 0 2 4114 3111
add0 147
law 4202
subst 4200 147 2777 4201 4203
mp 4197 4198 4204
+ 130 9
= 4206 0
s 10
= 1941 0
s 12
s 3721
= 4211 147
refl 4210
law 4213
subst 4212 12 3122 4134 4214
= 1941 147
refl 4208
law 4217
subst 4216 10 12 247 4218
subst 4209 4210 4192 4215 4219
addS 9 0
law 4221
subst 4207 4208 4192 4220 4222
intro 4223
gen 4224
mp 4195 4205 4225
gen 4226
mp 15 4190 4227
intro 4228
+ 1 147
= 4230 147
imp 6 4231
all 4232
ind 6
mp 448 4234 766
+ 1 9
= 4236 0
s 5
s 2143
= 4239 147
refl 4238
law 4241
subst 4240 5 0 247 4242
addS 1 0
law 4244
subst 4237 4238 147 4243 4245
intro 4246
gen 4247
mp 4233 4235 4248
mp 7 4229 4249
intro 4250
gen 760
mp 4 4251 4252"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → False)) → False) → ((n2 + (Nat.succ 0)) = (Nat.succ n0))) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = (Nat.succ n0))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → False)) → False) → (n2 = n0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ n0))) → ((n2 + (Nat.succ 0)) = (Nat.succ n0))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = (Nat.succ n0)))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ n0))) → (n2 = n0)))))) :=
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
