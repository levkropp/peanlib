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
imp 27 24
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
= 10 20
imp 171 83
all 172
imp 173 83
imp 154 174
all 175
all 176
imp 166 83
imp 178 158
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
s 96
+ 224 0
= 225 130
imp 226 83
all 227
imp 228 83
+ 0 54
= 230 9
imp 229 231
= 131 96
imp 233 83
all 234
imp 235 83
= 0 9
imp 236 237
hyp
intro 239
imp 229 83
s 111
+ 242 0
= 243 8
imp 244 83
all 245
imp 246 83
imp 247 83
= 11 111
imp 249 83
all 250
imp 251 83
imp 248 252
spec 180 20 239
spec 253 9 254
+ 96 130
s 256
+ 257 0
= 258 256
imp 259 83
all 260
imp 261 83
+ 20 9
spec 143 263 239
+ 130 224
+ 265 0
= 266 256
imp 267 83
all 268
imp 269 83
= 258 265
imp 271 83
all 272
imp 273 83
+ 111 224
s 275
+ 276 0
+ 224 242
= 277 278
imp 279 83
all 280
imp 281 83
+ 278 0
= 283 8
imp 284 83
all 285
imp 286 83
= 277 8
imp 288 83
all 289
imp 290 83
imp 287 291
imp 282 292
+ 203 242
s 294
+ 295 0
= 296 20
imp 297 83
all 298
imp 299 83
= 296 8
imp 301 83
all 302
imp 303 83
imp 92 304
imp 300 305
all 306
+ 9 130
s 263
spec 109 309 239
spec 307 308 310
spec 293 263 311
+ 309 1
= 313 308
spec 272 1 239
+ 257 1
= 316 0
* 54 8
* 54 20
s 54
+ 319 320
+ 318 321
+ 51 322
= 0 265
= 265 0
+ 195 54
+ 318 326
+ 51 327
* 1 8
+ 319 54
+ 329 330
+ 51 331
+ 328 332
+ 327 331
= 334 322
+ 1 1
= 336 1
* 1 96
+ 338 54
+ 319 339
* 54 96
+ 341 54
+ 195 342
+ 340 343
+ 341 320
+ 319 345
= 344 346
+ 51 340
+ 51 343
+ 348 349
+ 51 346
= 350 351
imp 347 352
imp 337 353
* 1 111
+ 355 54
+ 341 356
* 54 111
+ 358 54
+ 338 359
+ 357 360
= 361 8
+ 51 357
+ 51 360
+ 363 364
+ 51 8
= 365 366
imp 362 367
imp 337 368
all 369
= 336 20
* 1 203
+ 372 54
+ 358 373
* 54 203
+ 375 54
+ 355 376
+ 374 377
= 378 8
+ 51 374
+ 51 377
+ 380 381
= 382 213
imp 379 383
imp 371 384
all 385
all 386
* 1 202
+ 388 54
+ 375 389
+ 390 96
= 391 8
+ 51 390
+ 51 96
+ 393 394
= 395 213
imp 392 396
imp 371 397
all 398
all 399
all 400
+ 51 111
+ 402 394
= 403 213
imp 207 404
imp 371 405
all 406
all 407
all 408
all 409
+ 1 203
= 411 20
+ 402 211
= 413 213
imp 207 414
imp 412 415
all 416
all 417
all 418
all 419
all 420
spec 222 1 239
spec 421 1 422
spec 410 327 423
spec 401 331 424
spec 387 1 425
spec 370 322 426
spec 354 0 427
spec 3 1 239
mp 337 428 429
+ 326 330
= 431 321
+ 54 1
= 433 54
+ 339 342
= 435 345
+ 55 339
+ 51 342
+ 437 438
+ 55 345
= 439 440
imp 436 441
imp 434 442
+ 356 359
= 444 8
+ 55 356
+ 51 359
+ 446 447
+ 55 8
= 448 449
imp 445 450
imp 434 451
all 452
= 433 20
+ 373 376
= 455 8
+ 55 373
+ 51 376
+ 457 458
= 459 213
imp 456 460
imp 454 461
all 462
all 463
+ 389 96
= 465 8
+ 55 389
+ 467 394
= 468 213
imp 466 469
imp 454 470
all 471
all 472
all 473
+ 55 111
+ 475 394
= 476 213
imp 207 477
imp 454 478
all 479
all 480
all 481
all 482
+ 54 203
= 484 20
+ 475 211
= 486 213
imp 207 487
imp 485 488
all 489
all 490
all 491
all 492
all 493
spec 222 54 239
spec 494 1 495
spec 483 326 496
spec 474 330 497
spec 464 54 498
spec 453 321 499
spec 443 8 500
spec 3 54 239
mp 434 501 502
+ 54 54
= 504 320
+ 1 54
= 506 54
+ 51 54
+ 55 54
+ 508 509
+ 55 320
= 510 511
imp 505 512
imp 507 513
= 504 8
= 510 449
imp 515 516
imp 507 517
all 518
= 506 20
= 510 213
imp 515 521
imp 520 522
all 523
all 524
+ 54 96
= 526 8
+ 55 96
+ 508 528
= 529 213
imp 527 530
imp 520 531
all 532
all 533
all 534
+ 402 528
= 536 213
imp 207 537
imp 520 538
all 539
all 540
all 541
all 542
spec 421 54 422
spec 543 54 544
spec 535 54 545
spec 525 54 546
spec 519 320 547
spec 514 20 548
spec 6 54 239
mp 507 549 550
= 504 0
s 433
= 553 147
refl 553
law 555
subst 554 433 54 502 556
addS 54 1
law 558
subst 552 553 320 557 559
mp 505 551 560
mp 432 503 561
mp 335 430 562
= 130 332
= 9 328
+ 329 340
= 130 566
= 224 0
+ 566 0
= 265 569
imp 568 570
imp 567 571
= 224 8
= 242 0
= 278 11
imp 574 575
imp 573 576
all 577
= 242 8
+ 242 20
= 580 11
imp 183 581
imp 579 582
all 583
all 584
spec 190 9 239
spec 585 130 586
spec 578 328 587
spec 572 332 588
= 130 0
+ 54 8
+ 54 20
= 592 0
+ 329 326
+ 51 594
+ 195 1
+ 318 596
+ 51 597
+ 595 598
+ 594 597
= 600 327
+ 195 339
+ 338 1
+ 319 603
+ 602 604
= 605 340
+ 51 602
+ 51 604
+ 607 608
= 609 348
imp 606 610
imp 337 611
+ 338 356
+ 355 1
+ 341 614
+ 613 615
= 616 8
+ 51 613
+ 51 615
+ 618 619
= 620 366
imp 617 621
imp 337 622
all 623
+ 355 373
+ 372 1
+ 358 626
+ 625 627
= 628 8
+ 51 625
+ 51 627
+ 630 631
= 632 213
imp 629 633
imp 371 634
all 635
all 636
+ 372 389
+ 638 96
= 639 8
+ 51 638
+ 641 394
= 642 213
imp 640 643
imp 371 644
all 645
all 646
all 647
spec 410 594 423
spec 648 597 649
spec 637 1 650
spec 624 327 651
spec 612 0 652
mp 337 653 429
+ 326 596
= 655 326
+ 339 603
= 657 339
+ 51 339
+ 55 603
+ 659 660
= 661 437
imp 658 662
imp 507 663
+ 356 614
= 665 8
+ 51 356
+ 55 614
+ 667 668
= 669 449
imp 666 670
imp 507 671
all 672
+ 373 626
= 674 8
+ 51 373
+ 55 626
+ 676 677
= 678 213
imp 675 679
imp 520 680
all 681
all 682
+ 51 389
+ 684 528
= 685 213
imp 466 686
imp 520 687
all 688
all 689
all 690
spec 543 326 544
spec 691 596 692
spec 683 54 693
spec 673 326 694
spec 664 8 695
mp 507 696 550
+ 51 1
+ 508 698
= 699 508
imp 434 700
imp 337 701
= 433 8
= 699 366
imp 703 704
imp 337 705
all 706
= 699 213
imp 703 708
imp 371 709
all 710
all 711
+ 508 394
= 713 213
imp 527 714
imp 371 715
all 716
all 717
all 718
spec 410 54 423
spec 719 1 720
spec 712 1 721
spec 707 54 722
spec 702 20 723
mp 337 724 429
mp 434 725 502
mp 656 697 726
mp 601 654 727
= 8 598
= 54 595
+ 329 602
= 54 731
+ 731 0
= 592 733
imp 183 734
imp 732 735
= 54 8
= 96 0
= 526 11
imp 738 739
imp 737 740
all 741
= 592 11
imp 183 743
imp 737 744
all 745
all 746
spec 190 54 239
spec 747 8 748
spec 742 595 749
spec 736 598 750
= 54 594
= 54 0
+ 329 0
= 54 754
imp 753 755
spec 200 0 239
spec 199 54 757
spec 756 594 758
= 54 326
= 54 196
imp 753 761
+ 338 0
= 8 763
imp 88 764
all 765
spec 200 8 239
spec 766 54 767
spec 762 326 768
= 54 54
= 54 763
imp 753 771
+ 355 0
= 8 773
imp 88 774
all 775
spec 200 20 239
spec 776 54 777
spec 772 54 778
refl 54
law 780
mp 770 779 781
mp 760 769 782
mp 752 759 783
mp 730 751 784
+ 329 604
= 0 786
= 786 0
+ 1 8
spec 6 8 239
+ 1 597
+ 1 604
= 792 5
= 604 0
+ 8 1
add0 8
law 796
+ 8 596
+ 20 603
= 799 28
= 603 0
add0 1
law 802
= 603 2
spec 52 20 239
refl 596
law 806
subst 804 195 1 805 807
subst 801 336 1 803 808
refl 798
law 810
subst 800 596 1 809 811
+ 0 603
= 604 813
spec 56 8 239
refl 597
law 816
subst 814 318 8 815 817
subst 794 798 795 812 818
subst 794 795 8 797 819
refl 791
law 821
subst 793 597 8 820 822
+ 0 604
= 786 824
spec 52 0 239
refl 598
law 827
subst 825 51 1 826 828
subst 788 791 789 823 829
subst 788 789 8 790 830
subst 787 598 8 831 828
mp 729 785 832
subst 593 599 328 728 833
spec 193 8 239
subst 590 591 328 834 835
mp 565 589 836
= 526 0
+ 319 1
+ 329 839
+ 51 840
+ 595 841
+ 594 840
= 843 331
+ 341 1
+ 195 845
+ 602 846
= 847 343
+ 51 846
+ 607 849
= 850 349
imp 848 851
imp 337 852
+ 358 1
+ 338 854
+ 613 855
= 856 8
+ 51 855
+ 618 858
= 859 366
imp 857 860
imp 337 861
all 862
+ 375 1
+ 355 864
+ 625 865
= 866 8
+ 51 865
+ 630 868
= 869 213
imp 867 870
imp 371 871
all 872
all 873
spec 648 840 649
spec 874 1 875
spec 863 331 876
spec 853 0 877
mp 337 878 429
+ 326 839
= 880 330
+ 339 845
= 882 342
+ 51 845
+ 659 884
= 885 438
imp 883 886
imp 337 887
+ 356 854
= 889 8
+ 51 854
+ 667 891
= 892 366
imp 890 893
imp 337 894
all 895
+ 373 864
= 897 8
+ 51 864
+ 676 899
= 900 213
imp 898 901
imp 371 902
all 903
all 904
+ 684 394
= 906 213
imp 466 907
imp 371 908
all 909
all 910
all 911
spec 410 326 423
spec 912 839 913
spec 905 1 914
spec 896 330 915
spec 888 8 916
mp 337 917 429
+ 55 1
+ 508 919
= 920 509
imp 434 921
imp 507 922
= 920 449
imp 703 924
imp 507 925
all 926
= 920 213
imp 703 928
imp 520 929
all 930
all 931
spec 535 1 545
spec 932 54 933
spec 927 54 934
spec 923 20 935
mp 507 936 550
mp 434 937 502
mp 881 918 938
mp 844 879 939
= 20 841
= 526 733
imp 738 942
imp 732 943
= 111 0
+ 54 111
= 946 11
imp 945 947
imp 737 948
all 949
spec 747 20 748
spec 950 595 951
spec 944 841 952
mp 730 953 784
+ 329 846
= 0 955
= 955 0
+ 1 20
spec 6 20 239
+ 1 840
+ 1 846
= 961 5
= 846 0
+ 1 839
+ 1 845
= 965 5
= 845 0
+ 20 1
add0 20
law 969
= 845 2
spec 56 20 239
refl 839
law 973
subst 971 319 20 972 974
subst 967 968 20 970 975
refl 964
law 977
subst 966 839 20 976 978
+ 0 845
= 846 980
spec 52 8 239
refl 840
law 983
subst 981 329 1 982 984
subst 963 964 958 979 985
subst 963 958 20 959 986
refl 960
law 988
subst 962 840 20 987 989
+ 0 846
= 955 991
refl 841
law 993
subst 992 51 1 826 994
subst 957 960 958 990 995
subst 957 958 20 959 996
subst 956 841 20 997 994
mp 941 954 998
subst 838 842 332 940 999
spec 193 20 239
subst 568 592 332 1000 1001
mp 564 837 1002
subst 325 333 323 563 1003
refl 308
law 1005
subst 324 308 323 1004 1006
+ 329 596
+ 51 1008
+ 323 1009
+ 322 1008
= 1011 322
+ 195 603
+ 346 1013
= 1014 346
+ 51 1013
+ 351 1016
= 1017 351
imp 1015 1018
imp 337 1019
+ 358 320
+ 341 1021
+ 338 614
+ 1022 1023
= 1024 8
+ 51 1022
+ 51 1023
+ 1026 1027
= 1028 366
imp 1025 1029
imp 337 1030
all 1031
+ 375 320
+ 358 1033
+ 355 626
+ 1034 1035
= 1036 8
+ 51 1034
+ 51 1035
+ 1038 1039
= 1040 213
imp 1037 1041
imp 371 1042
all 1043
all 1044
* 54 202
+ 1046 320
+ 375 1047
+ 1048 96
= 1049 8
+ 51 1048
+ 1051 394
= 1052 213
imp 1050 1053
imp 371 1054
all 1055
all 1056
all 1057
spec 410 322 423
spec 1058 1008 1059
spec 1045 1 1060
spec 1032 322 1061
spec 1020 0 1062
mp 337 1063 429
+ 321 596
= 1065 321
+ 345 603
= 1067 345
+ 51 603
+ 440 1069
= 1070 440
imp 1068 1071
imp 434 1072
+ 1021 614
= 1074 8
+ 55 1021
+ 51 614
+ 1076 1077
= 1078 449
imp 1075 1079
imp 434 1080
all 1081
+ 1033 626
= 1083 8
+ 55 1033
+ 51 626
+ 1085 1086
= 1087 213
imp 1084 1088
imp 454 1089
all 1090
all 1091
+ 1047 96
= 1093 8
+ 55 1047
+ 1095 394
= 1096 213
imp 1094 1097
imp 454 1098
all 1099
all 1100
all 1101
spec 483 321 496
spec 1102 596 1103
spec 1092 54 1104
spec 1082 321 1105
spec 1073 8 1106
mp 434 1107 502
+ 320 1
= 1109 320
+ 511 698
= 1111 511
imp 1110 1112
imp 434 1113
= 1109 8
= 1111 449
imp 1115 1116
imp 434 1117
all 1118
= 1111 213
imp 1115 1120
imp 454 1121
all 1122
all 1123
+ 320 96
= 1125 8
+ 511 394
= 1127 213
imp 1126 1128
imp 454 1129
all 1130
all 1131
all 1132
spec 483 320 496
spec 1133 1 1134
spec 1124 54 1135
spec 1119 320 1136
spec 1114 20 1137
mp 434 1138 502
spec 3 320 239
mp 1110 1139 1140
mp 1066 1108 1141
mp 1012 1064 1142
= 1 1009
= 309 323
+ 329 346
= 257 1146
= 1 0
+ 1146 0
= 316 1149
imp 1148 1150
imp 1147 1151
= 276 8
+ 276 1
= 1154 11
imp 1148 1155
imp 1153 1156
all 1157
= 295 8
+ 295 20
= 1160 11
imp 183 1161
imp 1159 1162
all 1163
all 1164
spec 190 309 239
spec 1165 1 1166
spec 1158 323 1167
spec 1152 1009 1168
= 257 0
+ 54 263
+ 54 256
= 1172 0
+ 318 330
+ 51 1174
+ 595 1175
+ 594 1174
= 1177 322
+ 319 342
+ 602 1179
= 1180 346
+ 51 1179
+ 607 1182
= 1183 351
imp 1181 1184
imp 337 1185
+ 341 359
+ 613 1187
= 1188 8
+ 51 1187
+ 618 1190
= 1191 366
imp 1189 1192
imp 337 1193
all 1194
+ 358 376
+ 625 1196
= 1197 8
+ 51 1196
+ 630 1199
= 1200 213
imp 1198 1201
imp 371 1202
all 1203
all 1204
spec 648 1174 649
spec 1205 1 1206
spec 1195 322 1207
spec 1186 0 1208
mp 337 1209 429
+ 55 342
+ 659 1211
= 1212 440
imp 436 1213
imp 507 1214
+ 55 359
+ 667 1216
= 1217 449
imp 445 1218
imp 507 1219
all 1220
+ 55 376
+ 676 1222
= 1223 213
imp 456 1224
imp 520 1225
all 1226
all 1227
spec 691 330 692
spec 1228 54 1229
spec 1221 321 1230
spec 1215 8 1231
mp 507 1232 550
mp 432 1233 561
mp 1178 1210 1234
= 263 1175
= 256 0
= 1172 733
imp 1237 1238
imp 732 1239
= 275 0
+ 54 275
= 1242 11
imp 1241 1243
imp 737 1244
all 1245
spec 747 263 748
spec 1246 595 1247
spec 1240 1175 1248
mp 730 1249 784
+ 841 328
+ 840 327
= 1252 1174
+ 846 340
= 1254 1179
+ 849 348
= 1256 1182
imp 1255 1257
imp 337 1258
+ 855 357
= 1260 8
+ 858 363
= 1262 366
imp 1261 1263
imp 337 1264
all 1265
+ 865 374
= 1267 8
+ 868 380
= 1269 213
imp 1268 1270
imp 371 1271
all 1272
all 1273
+ 1046 1
+ 372 1275
+ 1276 96
= 1277 8
+ 51 1276
+ 1279 394
= 1280 213
imp 1278 1281
imp 371 1282
all 1283
all 1284
all 1285
spec 410 840 423
spec 1286 327 1287
spec 1274 1 1288
spec 1266 1174 1289
spec 1259 0 1290
mp 337 1291 429
+ 839 326
= 1293 330
+ 845 339
= 1295 342
+ 884 437
= 1297 1211
imp 1296 1298
imp 507 1299
+ 854 356
= 1301 8
+ 891 446
= 1303 449
imp 1302 1304
imp 507 1305
all 1306
+ 864 373
= 1308 8
+ 899 457
= 1310 213
imp 1309 1311
imp 520 1312
all 1313
all 1314
+ 1275 96
= 1316 8
+ 51 1275
+ 1318 528
= 1319 213
imp 1317 1320
imp 520 1321
all 1322
all 1323
all 1324
spec 543 839 544
spec 1325 326 1326
spec 1315 54 1327
spec 1307 330 1328
spec 1300 8 1329
mp 507 1330 550
+ 919 508
= 1332 509
imp 507 1333
imp 434 1334
= 506 8
= 1332 449
imp 1336 1337
imp 434 1338
all 1339
= 1332 213
imp 1336 1341
imp 454 1342
all 1343
all 1344
+ 1 96
= 1346 8
+ 919 394
= 1348 213
imp 1347 1349
imp 454 1350
all 1351
all 1352
all 1353
spec 483 1 496
spec 1354 54 1355
spec 1345 54 1356
spec 1340 54 1357
spec 1335 20 1358
mp 434 1359 502
mp 507 1360 550
mp 1294 1331 1361
mp 1253 1292 1362
= 96 955
+ 955 0
= 256 1365
imp 590 1366
imp 1364 1367
= 111 8
= 275 11
imp 568 1370
imp 1369 1371
all 1372
= 203 8
+ 203 20
= 1375 11
imp 183 1376
imp 1374 1377
all 1378
all 1379
spec 190 20 239
spec 1380 9 1381
spec 1373 841 1382
spec 1368 328 1383
mp 941 1384 998
mp 565 1385 836
subst 1237 1251 1175 1363 1386
mp 1236 1250 1387
subst 1173 1176 323 1235 1388
spec 193 263 239
subst 1170 1171 323 1389 1390
mp 1145 1169 1391
= 1 1008
= 1 754
imp 1148 1394
spec 199 1 757
spec 1395 1008 1396
= 1 596
= 1 196
imp 1148 1399
spec 766 1 767
spec 1400 596 1401
= 1 1
= 1 763
imp 1148 1404
spec 776 1 777
spec 1405 1 1406
refl 1
law 1408
mp 1403 1407 1409
mp 1398 1402 1410
mp 1393 1397 1411
mp 1144 1392 1412
subst 317 1010 323 1143 1413
subst 317 323 308 1007 1414
mp 314 315 1415
intro 1416
mp 274 312 1417
= 225 111
imp 1419 83
all 1420
imp 1421 83
+ 111 8
= 283 1423
imp 1424 83
all 1425
imp 1426 83
imp 247 1427
imp 1422 1428
= 243 203
imp 1430 83
all 1431
imp 1432 83
+ 580 0
+ 203 8
= 1434 1435
imp 1436 83
all 1437
imp 1438 83
imp 92 1439
imp 1433 1440
all 1441
s 203
+ 1443 0
= 1444 96
imp 1445 83
all 1446
imp 1447 83
+ 1443 20
+ 1449 0
= 1450 119
imp 1451 83
all 1452
imp 1453 83
imp 92 1454
imp 1448 1455
all 1456
all 1457
spec 128 9 239
spec 1458 20 1459
spec 1442 130 1460
spec 1429 9 1461
mp 236 1462 239
mp 229 1463 239
mp 270 1418 1464
mp 262 264 1465
intro 1466
mp 241 255 1467
mp 236 239 1468
mp 237 240 1469
intro 1470
imp 238 83
imp 232 1472
mp 238 239 239
intro 1474
intro 1475
mp 1473 239 1476
intro 1477
dne 1478
mp 238 1471 1479
intro 1480
mp 232 239 239
intro 1482
intro 1483
mp 1473 239 1484
intro 1485
dne 1486
mp 232 1481 1487
intro 1488
intro 1489
gen 1490
gen 1491
gen 1492
intro 1493
v n7
* 1495 8
+ 1496 203
* 202 8
+ 1498 111
+ 1497 1499
= 1500 0
* 204 0
+ 1502 206
+ 1495 202
* 1504 8
+ 203 111
+ 1505 1506
= 1507 0
+ 70 206
* 96 8
+ 1510 1506
+ 1510 0
= 1511 1512
refl 1509
law 1514
subst 1513 206 8 239 1515
+ 64 1506
= 1507 1517
refl 1503
law 1519
subst 1518 204 20 239 1520
subst 1508 1509 213 1516 1521
* 0 203
* 0 202
+ 96 111
+ 1524 1525
+ 1523 1526
= 0 1507
+ 1523 1524
+ 1529 1525
* 8 202
* 8 1495
+ 1531 1532
+ 1533 0
+ 1532 0
+ 1531 1535
= 1534 1536
* 20 1495
+ 1538 8
+ 1539 0
+ 1538 11
= 1540 1541
all 1542
spec 26 1523 239
spec 1543 1524 1544
spec 1537 1525 1545
+ 1529 206
+ 1533 1506
= 1548 1534
+ 203 0
+ 0 203
= 1550 1551
spec 18 111 239
spec 1552 96 1553
refl 1547
law 1555
subst 1549 206 1525 1554 1556
+ 0 1506
= 1507 1558
= 1505 0
+ 203 202
* 1561 0
+ 202 1495
* 1563 8
= 1564 0
+ 210 208
+ 1498 1496
= 1567 0
+ 1523 208
+ 1531 1496
+ 1531 0
= 1570 1571
* 1495 0
* 0 1495
= 1573 1574
spec 66 202 239
spec 1575 0 1576
refl 1569
law 1578
subst 1572 208 1524 1577 1579
+ 0 1496
= 1567 1581
= 208 1524
spec 66 203 239
spec 1583 0 1584
refl 1566
law 1586
subst 1582 210 1523 1585 1587
subst 1568 1569 1529 1580 1588
* 1563 0
+ 208 1573
= 1590 1591
+ 1495 8
* 1593 0
+ 1573 59
= 1594 1595
all 1596
spec 80 203 239
spec 1597 202 1598
spec 1592 0 1599
subst 1565 1566 1529 1589 1600
= 1505 64
+ 1495 0
+ 0 1495
= 1603 1604
spec 18 202 239
spec 1605 203 1606
refl 1502
law 1608
subst 1602 204 1561 1607 1609
subst 1560 1562 1529 1601 1610
subst 1559 1502 1529 1611 1520
subst 1508 1547 1530 1557 1612
subst 1508 1530 1527 1546 1613
subst 1528 1503 1527 1614 1520
+ 1524 111
+ 1523 96
+ 1616 1617
+ 1532 203
+ 1531 111
+ 1619 1620
= 1621 0
+ 1523 1525
+ 1524 1623
+ 1532 1571
= 1625 1536
v n8
* 20 1627
+ 1628 11
+ 1628 0
+ 8 1630
= 1629 1631
all 1632
spec 37 1524 239
spec 1633 1523 1634
spec 1626 1525 1635
+ 111 1617
+ 1524 1637
+ 203 1620
+ 1532 1639
= 1640 1535
= 1639 0
+ 1523 206
+ 1531 1506
= 1644 1571
refl 1643
law 1646
subst 1645 206 1525 1554 1647
+ 203 1571
+ 1531 1550
= 1649 1650
+ 202 11
+ 202 0
+ 8 1653
= 1652 1654
all 1655
spec 37 111 239
spec 1656 1523 1657
spec 1651 96 1658
subst 1642 1643 1623 1648 1659
refl 1638
law 1661
subst 1641 1637 1623 1660 1662
+ 1619 0
+ 1532 1550
= 1664 1665
+ 1628 8
+ 1667 0
= 1668 1629
all 1669
spec 26 1524 239
spec 1670 111 1671
spec 1666 1617 1672
subst 1622 1638 1624 1663 1673
subst 1622 1624 1527 1636 1674
+ 1616 211
+ 1619 1499
= 1677 1664
+ 0 111
= 1499 1679
refl 211
law 1681
subst 1680 210 1523 1585 1682
refl 1676
law 1684
subst 1678 211 1617 1683 1685
+ 0 1499
= 1500 1687
= 1497 1551
refl 209
law 1690
subst 1689 208 1524 1577 1691
refl 212
law 1693
subst 1688 209 1616 1692 1694
subst 1501 1676 1618 1686 1695
subst 1501 1618 1527 1675 1696
subst 1501 1527 1503 1615 1697
subst 1501 1503 213 1522 1698
intro 1699
intro 1700
gen 1701
gen 1702
gen 1703
gen 1704
gen 1705
gen 1706
gen 1707
mp 223 1494 1708
intro 1709
+ 338 8
= 0 1711
= 1711 0
spec 6 0 239
= 1711 16
refl 196
law 1716
subst 1715 195 1 805 1717
subst 1713 5 0 1714 1718
subst 1712 196 0 1719 1717
subst 183 0 196 1720 239
intro 1721
gen 1722
gen 1723
gen 1724
mp 201 1710 1725
intro 1726
= 9 0
spec 18 0 239
spec 17 54 1729
+ 8 54
= 0 1731
= 1731 0
s 2
s 795
= 1735 147
add0 0
law 1737
refl 1734
law 1739
subst 1736 2 0 1738 1740
addS 0 1
law 1742
subst 1733 1734 147 1741 1743
refl 230
law 1745
subst 1732 230 147 1744 1746
subst 1728 230 192 1730 1747
gen 1748
mp 194 1727 1749
intro 1750
= 206 0
+ 8 20
+ 20 96
= 1754 28
refl 1753
law 1756
subst 1755 20 0 239 1757
+ 0 96
= 206 1759
refl 184
law 1761
subst 1760 96 8 239 1762
subst 1752 1753 11 1758 1763
intro 1764
intro 1765
gen 1766
gen 1767
gen 1768
gen 1769
mp 191 1751 1770
intro 1771
imp 158 83
spec 176 0 239
spec 175 8 1774
mp 1773 1775 239
mp 166 239 1776
intro 1777
dne 1778
intro 1779
gen 1780
gen 1781
mp 181 1772 1782
intro 1783
= 0 8
imp 1785 83
spec 169 0 239
spec 168 8 1787
imp 105 83
= 11 96
imp 1790 83
all 1791
imp 1792 83
imp 1789 1793
spec 160 8 239
spec 1794 0 1795
mp 154 1796 239
mp 158 1788 1797
imp 183 105
spec 94 8 239
spec 1799 0 1800
refl 0
law 1802
subst 1785 0 8 239 1803
mp 88 1801 1804
mp 92 239 1805
intro 1806
mp 1786 1798 1807
intro 1808
gen 1809
gen 1810
mp 177 1784 1811
intro 1812
= 225 20
imp 1814 83
all 1815
imp 1816 83
spec 152 0 239
mp 146 1818 239
= 243 96
imp 1820 83
all 1821
imp 1822 83
spec 1821 0 239
+ 242 8
= 1825 0
= 0 96
= 0 117
refl 119
law 1829
subst 1828 119 20 239 1830
refl 20
law 1832
subst 1827 20 119 1831 1833
= 1825 112
= 0 20
refl 8
law 1837
subst 1836 8 147 239 1838
+ 54 1759
+ 96 147
+ 111 9
= 0 1842
= 1842 0
+ 96 192
+ 111 591
= 1846 0
+ 54 97
+ 54 1423
= 1849 192
= 112 1679
spec 18 96 239
spec 1851 0 1852
refl 1848
law 1854
subst 1850 97 1759 1853 1855
+ 111 192
+ 54 112
= 1857 1858
+ 203 11
+ 8 1550
= 1860 1861
all 1862
spec 37 96 239
spec 1863 54 1864
spec 1859 0 1865
subst 1847 1848 1840 1856 1866
= 1842 112
refl 1841
law 1869
subst 1868 147 192 1748 1870
subst 1844 1845 1840 1867 1871
subst 1843 1841 1840 1872 1870
+ 526 0
+ 946 8
= 1875 0
+ 946 0
= 1877 1858
+ 591 0
+ 54 11
= 1879 1880
all 1881
spec 26 54 239
spec 1882 96 1883
spec 1878 0 1884
subst 1876 1848 1840 1856 1885
= 1825 16
+ 96 54
spec 1851 54 1852
+ 111 54
= 0 1890
= 1890 0
+ 96 1
s 1893
+ 111 1
s 1895
= 1896 147
add0 96
law 1898
refl 1894
law 1900
subst 1897 1893 96 1899 1901
addS 96 1
law 1903
subst 1892 1894 224 1902 1904
refl 1888
law 1906
subst 1891 1888 224 1905 1907
subst 574 1888 526 1889 1908
refl 225
law 1910
subst 1887 224 526 1909 1911
subst 1826 1874 1840 1886 1912
subst 1826 1840 1841 1873 1913
subst 1835 147 8 1839 1914
subst 1826 119 20 1834 1915
mp 1814 1824 1916
intro 1917
mp 1823 239 1918
intro 1919
gen 1920
mp 150 1819 1921
intro 1922
dne 1923
mp 1817 239 1924
intro 1925
= 96 97
subst 1785 0 1 239 1803
= 0 1893
refl 968
law 1930
subst 1929 968 20 970 1931
subst 1927 1 0 1928 1932
subst 738 28 8 239 1933
mp 40 239 1934
intro 1935
dne 1936
mp 1817 239 1937
intro 1938
mp 146 1926 1939
intro 1940
dne 1941
mp 1817 239 1942
intro 1943
gen 1944
mp 91 239 1945
intro 1946
dne 1947
intro 1948
intro 1949
gen 1950
gen 1951
mp 170 1813 1952
intro 1953
= 11 130
imp 1955 83
all 1956
imp 1957 83
imp 178 1958
all 1959
imp 160 1960
all 1961
imp 86 83
= 11 1
imp 1964 83
all 1965
imp 1966 83
imp 1963 1967
all 1968
ind 160
spec 86 0 239
mp 86 239 1971
intro 1972
dne 1973
intro 1974
gen 1975
mp 1969 1970 1976
= 28 224
imp 1978 83
all 1979
imp 1980 83
= 11 242
imp 1982 83
all 1983
imp 1984 83
spec 137 0 239
spec 136 20 1986
= 112 8
imp 1988 83
all 1989
imp 1990 83
imp 1991 83
imp 1992 252
spec 1993 0 239
= 243 9
imp 1995 83
all 1996
imp 1997 83
imp 1991 1998
spec 137 20 239
spec 1999 0 2000
mp 105 2001 239
subst 247 147 8 1839 2002
mp 1817 239 2003
intro 2004
mp 1789 1994 2005
mp 1793 1987 2006
subst 1985 147 8 1839 2007
mp 1981 239 2008
intro 2009
gen 2010
mp 150 1819 2011
intro 2012
dne 2013
mp 1958 239 2014
intro 2015
= 11 224
imp 2017 83
all 2018
imp 2019 83
spec 86 9 239
subst 2020 1 0 1928 2021
mp 1958 239 2022
intro 2023
mp 146 2016 2024
intro 2025
dne 2026
intro 2027
gen 2028
intro 2029
gen 2030
mp 1962 1977 2031
mp 161 1954 2032
intro 2033
= 147 1
imp 2035 83
= 9 147
imp 2037 83
all 2038
imp 2039 83
imp 2036 2040
imp 152 2041
all 2042
imp 1403 83
= 1 147
imp 2045 83
all 2046
imp 2047 83
imp 2044 2048
ind 152
mp 1403 239 1409
intro 2051
dne 2052
intro 2053
mp 2049 2050 2054
= 147 147
spec 2038 0 239
refl 147
law 2058
mp 2056 2057 2059
intro 2060
intro 2061
intro 2062
gen 2063
mp 2043 2055 2064
mp 153 2034 2065
intro 2066
nz 0
law 2068
+ 8 147
= 2070 795
+ 0 9
= 2072 2
= 9 1
imp 2073 2074
+ 0 130
= 2076 16
= 130 8
imp 2077 2078
all 2079
spec 49 147 239
spec 2080 1 2081
spec 2075 8 2082
= 263 0
+ 130 8
= 2085 0
= 0 968
refl 795
law 2088
subst 2087 795 8 797 2089
subst 2086 8 795 2090 239
+ 54 16
= 0 2085
+ 592 8
= 2094 0
+ 54 21
= 2096 192
= 28 45
spec 18 8 239
spec 2098 0 2099
refl 1880
law 2101
subst 2097 11 16 2100 2102
+ 592 0
+ 54 28
= 2104 2105
spec 1882 8 1883
spec 2106 0 2107
subst 2095 1880 2092 2103 2108
= 2085 16
spec 2098 54 2099
+ 20 54
= 0 2112
= 2112 0
s 968
= 2115 147
refl 1735
law 2117
subst 2116 795 8 797 2118
addS 8 1
law 2120
subst 2114 1735 9 2119 2121
refl 1731
law 2123
subst 2113 1731 9 2122 2124
subst 590 1731 591 2111 2125
refl 10
law 2127
subst 2110 9 591 2126 2128
subst 2086 1879 2092 2109 2129
subst 2093 10 2092 2130 2128
+ 8 192
+ 20 591
= 2133 0
+ 20 192
= 2135 2105
+ 96 11
+ 8 97
= 2137 2138
all 2139
spec 37 8 239
spec 2140 54 2141
spec 2136 0 2142
subst 2134 1880 2092 2103 2143
= 263 28
refl 2070
law 2146
subst 2145 147 192 1748 2147
subst 2084 2132 2092 2144 2148
subst 2084 2092 10 2131 2149
subst 2084 10 795 2091 2150
mp 2071 2083 2151
mp 2035 2069 2152
mp 83 239 2153
intro 2154
gen 2155
mp 141 239 2156
intro 2157
dne 2158
intro 2159
gen 2160
mp 144 2067 2161
intro 2162
spec 227 0 239
+ 224 8
= 2165 147
= 0 119
refl 28
law 2168
subst 2167 28 8 239 2169
subst 1836 8 28 2170 1838
= 2165 0
+ 54 45
s 28
s 119
= 0 2175
= 2175 0
+ 45 54
+ 8 96
+ 2179 54
= 2180 0
+ 0 592
= 2132 1880
spec 37 0 239
spec 36 54 2184
spec 2183 20 2185
+ 0 2112
+ 8 1888
= 2188 11
= 97 1759
spec 18 20 239
spec 2190 54 2191
refl 2187
law 2193
subst 2189 2112 592 2192 2194
+ 2179 0
= 2196 2138
spec 26 0 239
spec 25 20 2198
spec 2197 54 2199
subst 2181 2187 2182 2195 2200
subst 2181 2182 2173 2186 2201
s 45
= 0 2180
+ 45 1
s 2205
+ 2179 1
s 2207
= 2208 147
add0 45
law 2210
refl 2206
law 2212
subst 2209 2205 45 2211 2213
addS 45 1
law 2215
subst 2181 2206 2203 2214 2216
refl 2178
law 2218
subst 2204 2178 2203 2217 2219
= 2175 147
spec 2190 0 2191
refl 2174
law 2223
subst 2221 28 45 2222 2224
subst 2177 2203 2178 2220 2225
subst 2177 2178 2173 2202 2226
subst 2176 2174 2173 2227 2224
+ 526 8
= 2229 0
+ 54 119
= 2231 192
refl 2105
law 2233
subst 2232 28 45 2222 2234
= 1874 1848
spec 1882 20 1883
spec 2236 0 2237
subst 2230 2105 2173 2235 2238
= 2165 16
= 0 1888
= 1888 0
= 1894 147
refl 2115
law 2244
subst 2243 968 20 970 2245
addS 20 1
law 2247
subst 2242 2115 130 2246 2248
refl 2112
law 2250
subst 2241 2112 130 2249 2251
subst 568 2112 592 2192 2252
refl 131
law 2254
subst 2240 130 592 2253 2255
subst 2172 2104 2173 2239 2256
subst 2172 2173 2174 2228 2257
subst 2166 28 8 2171 2258
mp 132 2164 2259
intro 2260
mp 229 239 2261
intro 2262
gen 2263
mp 91 239 2264
intro 2265
dne 2266
intro 2267
gen 2268
gen 2269
mp 138 2163 2270
intro 2271
+ 203 96
+ 2273 0
= 2274 117
imp 2275 83
all 2276
imp 2277 83
+ 202 111
+ 2279 0
= 2280 2273
imp 2281 83
all 2282
imp 2283 83
+ 2273 11
= 2285 117
spec 2282 11 239
+ 2279 21
= 2288 1759
= 0 203
+ 202 20
= 0 2291
refl 1435
law 2293
subst 2292 1435 111 239 2294
refl 111
law 2296
subst 2290 111 1435 2295 2297
+ 2291 0
= 2288 2299
= 0 1423
refl 97
law 2302
subst 2301 97 20 239 2303
subst 1827 20 97 2304 1833
= 2288 0
+ 96 203
+ 8 2307
+ 0 2308
+ 1435 97
+ 2291 1423
= 0 2311
= 2311 0
+ 8 203
+ 2314 1759
+ 20 202
+ 8 111
+ 2316 2317
= 2318 0
+ 0 2307
+ 8 2320
spec 2140 0 2141
spec 35 2307 2322
+ 203 1759
+ 8 2324
+ 202 2317
+ 20 2326
= 2327 28
= 2326 0
+ 0 2273
+ 8 2279
= 2331 11
+ 0 202
= 1653 2333
spec 18 203 239
spec 2334 96 2335
refl 2330
law 2337
subst 2332 2273 2307 2336 2338
+ 1495 11
+ 8 1603
= 2340 2341
all 2342
spec 37 203 239
spec 2343 0 2344
spec 1655 96 2345
subst 2329 2330 2320 2339 2346
refl 2325
law 2348
subst 2328 2324 2320 2347 2349
+ 2316 0
+ 20 1653
= 2351 2352
+ 119 0
= 2354 2137
all 2355
spec 26 8 239
spec 2356 203 2357
spec 2353 1759 2358
subst 2319 2325 2321 2350 2359
subst 2319 2321 2309 2323 2360
+ 2314 97
+ 2316 1423
= 2363 2351
refl 2362
law 2365
subst 2364 97 1759 1853 2366
+ 0 1423
= 2311 2368
spec 2334 8 2335
refl 2310
law 2371
subst 2369 1435 2314 2370 2372
subst 2313 2362 2315 2367 2373
subst 2313 2315 2309 2361 2374
subst 2312 2310 2309 2375 2372
+ 2307 16
+ 111 202
+ 2378 1753
= 2379 0
+ 0 2314
+ 96 2381
+ 8 2316
+ 111 2383
= 2384 0
+ 96 2314
+ 0 2386
+ 111 2316
+ 8 2388
= 2389 11
+ 111 28
+ 20 112
= 2391 2392
spec 1863 8 1864
spec 2393 203 2394
refl 2387
law 2396
subst 2390 2386 2308 2395 2397
+ 111 11
+ 8 112
= 2399 2400
spec 1863 0 1864
spec 2401 2314 2402
subst 2385 2387 2309 2398 2403
+ 203 16
+ 96 2405
+ 202 1753
+ 111 2407
= 2408 112
= 2407 0
+ 0 1435
+ 8 2291
= 2412 11
refl 2411
law 2414
subst 2413 1435 2314 2370 2415
spec 1655 8 2345
subst 2410 2411 2381 2416 2417
refl 2406
law 2419
subst 2409 2405 2381 2418 2420
+ 2378 0
+ 111 1653
= 2422 2423
+ 1435 0
= 2425 1860
all 2426
spec 26 96 239
spec 2427 203 2428
spec 2424 16 2429
subst 2380 2406 2382 2421 2430
subst 2380 2382 2309 2404 2431
+ 2307 11
+ 2378 21
= 2434 2422
refl 2433
law 2436
subst 2435 11 16 2100 2437
+ 0 21
= 2288 2439
refl 2285
law 2441
subst 2440 2273 2307 2336 2442
subst 2306 2433 2377 2438 2443
subst 2306 2377 2309 2432 2444
subst 2306 2309 2310 2376 2445
subst 2300 97 20 2305 2446
subst 2289 1435 111 2298 2447
mp 2286 2287 2448
intro 2449
mp 2284 239 2450
intro 2451
gen 2452
mp 100 239 2453
intro 2454
dne 2455
mp 2278 239 2456
intro 2457
gen 2458
mp 115 239 2459
intro 2460
dne 2461
intro 2462
intro 2463
gen 2464
gen 2465
gen 2466
gen 2467
mp 129 2272 2468
intro 2469
= 112 20
imp 2471 83
all 2472
imp 2473 83
= 1550 96
imp 2475 83
all 2476
imp 2477 83
= 2399 20
spec 2476 11 239
+ 203 21
= 2481 0
= 2481 16
= 0 111
= 0 1375
refl 1423
law 2486
subst 2485 1423 96 239 2487
refl 96
law 2489
subst 2484 96 1423 2488 2490
+ 0 2317
+ 1423 0
+ 1375 8
= 0 2494
= 2494 0
+ 2317 0
+ 20 203
+ 2498 8
= 2499 0
+ 8 1679
spec 35 111 2322
+ 20 1435
= 2503 28
spec 1552 0 1553
refl 2400
law 2506
subst 2504 112 1679 2505 2507
+ 2498 0
+ 20 1550
= 2509 2510
spec 2356 111 2357
spec 2511 0 2512
subst 2500 2400 2501 2508 2513
subst 2500 2501 2492 2502 2514
= 2494 16
spec 1552 8 1553
refl 2493
law 2518
subst 2516 1423 2317 2517 2519
subst 2496 2497 2492 2515 2520
subst 2495 2493 2492 2521 2519
+ 111 16
+ 203 1753
= 2524 0
+ 8 1375
= 2526 11
refl 2368
law 2528
subst 2527 1423 2317 2517 2529
spec 1656 0 1657
spec 1862 8 2531
subst 2525 2368 2492 2530 2532
= 2481 1550
refl 2399
law 2535
subst 2534 11 16 2100 2536
subst 2482 2523 2492 2533 2537
subst 2482 2492 2493 2522 2538
subst 2483 1423 96 2491 2539
subst 2482 97 20 2305 2540
mp 2479 2480 2541
intro 2542
mp 2478 239 2543
intro 2544
gen 2545
mp 100 239 2546
intro 2547
dne 2548
mp 2474 239 2549
intro 2550
gen 2551
mp 100 239 2552
intro 2553
dne 2554
intro 2555
intro 2556
gen 2557
gen 2558
gen 2559
mp 110 2470 2560
intro 2561
= 795 0
spec 90 1 239
= 968 0
subst 2565 8 0 239 797
mp 2563 2564 2566
intro 2567
intro 2568
gen 2569
gen 2570
mp 95 2562 2571
intro 2572
spec 84 0 239
mp 6 2574 1714
intro 2575
gen 2576
mp 87 2573 2577
intro 2578
* 184 8
= 2580 0
* 0 21
* 8 184
= 2583 0
* 0 20
+ 2585 64
* 8 96
* 8 20
+ 2587 2588
= 2589 0
+ 70 64
+ 1510 2588
= 2592 1512
spec 66 0 239
spec 65 8 2594
refl 2591
law 2596
subst 2593 64 59 2595 2597
+ 0 2588
= 2589 2599
spec 65 20 2594
refl 2586
law 2602
subst 2600 2585 70 2601 2603
subst 2590 2591 77 2598 2604
* 8 97
+ 2587 59
= 2606 2607
spec 74 0 239
spec 73 20 2609
spec 2608 8 2610
subst 2584 2586 77 2605 2611
* 184 0
* 0 184
= 2613 2614
spec 66 21 239
spec 2615 0 2616
subst 2581 2582 77 2612 2617
gen 2618
gen 2619
gen 2620
mp 81 2579 2621
intro 2622
* 20 2070
* 20 147
+ 69 2625
= 2624 2626
imp 72 2627
all 2628
* 8 2
* 8 1
+ 59 2631
= 2630 2632
ind 72
* 20 795
= 2635 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2639 2640
* 20 1
= 0 2642
mul0 8
law 2644
refl 2631
law 2646
subst 2643 2631 1 2645 2647
refl 2638
law 2649
subst 2641 1 2631 2648 2650
= 0 2639
add0 59
law 2653
subst 2652 2638 59 2654 2650
subst 2637 2638 2632 2651 2655
= 2635 70
refl 2630
law 2658
subst 2657 2 0 1738 2659
subst 2636 59 2632 2656 2660
mp 2633 2634 2661
* 96 263
= 2663 0
* 20 12
s 21
* 96 2666
= 2667 0
+ 68 20
* 96 21
+ 2670 96
= 2671 0
+ 71 20
* 96 20
+ 2674 1510
+ 2675 96
= 2676 0
+ 70 20
+ 69 2678
+ 1510 96
+ 2674 2680
+ 2674 0
= 2681 2682
* 96 9
= 0 2684
mulS 20 0
law 2686
refl 2625
law 2688
subst 2685 2625 2678 2687 2689
refl 2679
law 2691
subst 2683 2678 2625 2690 2692
+ 2675 0
+ 2674 1512
= 2694 2695
* 111 96
+ 2697 8
+ 2698 0
+ 2697 11
= 2699 2700
all 2701
spec 26 69 239
spec 2702 70 2703
spec 2696 20 2704
subst 2677 2679 2626 2693 2705
= 2671 1759
refl 2669
law 2708
subst 2707 68 71 239 2709
subst 2672 2673 2626 2706 2710
mulS 20 11
law 2712
subst 2668 2669 2626 2711 2713
* 96 0
= 2663 2715
addS 8 0
law 2717
refl 2624
law 2719
subst 2716 2070 12 2718 2720
subst 2664 2665 2626 2714 2721
intro 2722
gen 2723
mp 2629 2662 2724
gen 2725
gen 2726
mp 75 2623 2727
intro 2728
* 8 147
* 147 8
= 2730 2731
imp 65 2732
all 2733
* 0 1
= 2735 51
ind 65
= 2631 0
= 0 329
refl 51
law 2740
subst 2739 51 1 826 2741
mul0 0
law 2743
subst 2738 1 51 2742 2744
mp 2736 2737 2745
* 20 9
= 2747 0
+ 59 8
+ 69 20
= 2750 0
+ 64 8
* 9 20
= 0 2753
spec 62 0 239
spec 61 8 2755
refl 2731
law 2757
subst 2754 2731 2752 2756 2758
= 2750 45
refl 2749
law 2761
subst 2760 59 64 239 2762
subst 2751 2752 2731 2759 2763
mulS 8 0
law 2765
subst 2748 2749 2731 2764 2766
intro 2767
gen 2768
mp 2734 2746 2769
gen 2770
mp 67 2729 2771
intro 2772
* 9 147
+ 2730 147
= 2774 2775
imp 61 2776
all 2777
* 147 1
+ 2735 1
= 2779 2780
ind 61
* 9 1
= 2783 0
+ 2631 1
= 0 2785
add0 2735
law 2787
refl 2780
law 2789
subst 2786 2780 2735 2788 2790
= 0 2631
refl 2735
law 2793
subst 2792 2735 1 2744 2794
subst 1148 2735 2780 2791 2795
mul0 147
law 2797
subst 2784 1 2780 2796 2798
mp 2781 2782 2799
* 130 9
= 2801 0
+ 58 9
* 130 8
+ 2804 130
= 2805 0
+ 60 9
+ 69 8
+ 2808 130
= 2809 0
+ 60 8
s 2811
+ 2808 20
s 2813
= 2814 0
+ 2749 0
s 2816
+ 2750 8
s 2818
= 2819 0
+ 2749 147
+ 2750 9
= 2822 2072
= 0 2747
refl 2730
law 2825
subst 2824 2730 2749 2766 2826
refl 2821
law 2828
subst 2823 2749 2730 2827 2829
= 0 2822
addS 2749 0
law 2832
subst 2831 2821 2817 2833 2829
subst 2820 2821 2775 2830 2834
= 2814 147
+ 2808 0
+ 2640 8
= 2837 2838
+ 2674 8
+ 2840 0
+ 2682 8
= 2841 2842
all 2843
spec 32 59 239
spec 2844 0 2845
spec 2839 8 2846
refl 2812
law 2848
subst 2836 2811 2816 2847 2849
subst 2815 2817 2775 2835 2850
addS 60 8
law 2852
subst 2810 2812 2775 2851 2853
= 2805 2076
refl 2803
law 2856
subst 2855 58 60 239 2857
subst 2806 2807 2775 2854 2858
mulS 9 0
law 2860
subst 2802 2803 2775 2859 2861
intro 2862
gen 2863
mp 2778 2800 2864
gen 2865
mp 63 2773 2866
intro 2867
* 54 147
= 2869 147
imp 56 2870
all 2871
* 54 1
= 2873 1
ind 56
mul0 54
law 2876
mp 2874 2875 2877
* 54 9
= 2879 0
+ 318 54
= 2881 0
s 919
+ 318 1
s 2884
= 2885 0
s 55
s 318
= 2888 147
refl 2887
law 2890
subst 2889 55 0 239 2891
= 2885 147
add0 55
law 2894
refl 2883
law 2896
subst 2893 919 55 2895 2897
subst 2886 2887 147 2892 2898
addS 55 1
law 2900
subst 2882 2883 147 2899 2901
mulS 54 0
law 2903
subst 2880 509 147 2902 2904
intro 2905
gen 2906
mp 2872 2878 2907
mp 57 2868 2908
intro 2909
* 1 147
= 2911 1
imp 52 2912
all 2913
* 1 1
= 2915 1
ind 52
mul0 1
law 2918
mp 2916 2917 2919
* 1 9
= 2921 0
+ 329 1
= 2923 0
add0 51
law 2925
subst 2924 51 1 239 2926
mulS 1 0
law 2928
subst 2922 698 1 2927 2929
intro 2930
gen 2931
mp 2914 2920 2932
mp 53 2910 2933
intro 2934
= 97 28
= 96 20
imp 2936 2937
= 112 11
imp 2939 1369
all 2940
spec 43 20 239
spec 2941 8 2942
spec 2938 0 2943
= 119 0
= 2179 0
spec 17 8 1729
subst 2946 16 11 2947 239
subst 2945 45 11 2948 2222
mp 39 2944 2949
intro 2950
gen 2951
gen 2952
gen 2953
mp 50 2935 2954
intro 2955
+ 20 147
= 2957 2070
imp 2958 40
imp 41 2959
all 2960
= 795 2
imp 2962 88
ind 41
subst 2565 2 0 1738 239
subst 183 795 0 2965 2090
intro 2966
mp 2963 2964 2967
= 2174 12
inj 28 11
law 2970
+ 96 9
= 2972 0
subst 2973 2070 12 2718 239
= 0 2972
addS 20 0
law 2976
refl 2957
law 2978
subst 2975 2957 2174 2977 2979
subst 2177 2957 12 2974 2980
mp 2969 2971 2981
mp 39 239 2982
intro 2983
intro 2984
gen 2985
mp 2961 2968 2986
gen 2987
gen 2988
mp 44 2956 2989
intro 2990
+ 96 21
= 2992 0
+ 184 8
= 2994 0
+ 1753 0
+ 1754 0
+ 20 97
= 2997 2998
spec 2356 20 2357
spec 2999 0 3000
= 2994 16
spec 2190 8 2191
refl 22
law 3004
subst 3002 21 1753 3003 3005
subst 2995 2996 34 3001 3006
= 0 2994
+ 184 0
+ 96 28
= 3009 3010
= 2493 2399
all 3012
spec 26 20 239
spec 3013 8 3014
spec 3011 0 3015
subst 3008 22 23 3016 3005
subst 2993 22 34 3007 3017
gen 3018
gen 3019
gen 3020
mp 38 2991 3021
intro 3022
+ 20 16
+ 119 20
= 0 3025
spec 3013 0 3014
spec 2355 8 3027
refl 29
law 3029
subst 3026 29 3024 3028 3030
= 2992 97
refl 23
law 3033
subst 3032 11 16 2100 3034
subst 2993 3024 29 3031 3035
subst 2995 23 29 3036 3016
gen 3037
gen 3038
gen 3039
mp 33 3023 3040
intro 3041
+ 21 147
+ 20 2070
= 3043 3044
imp 24 3045
all 3046
+ 11 1
+ 8 2
= 3048 3049
ind 24
+ 21 1
= 3052 0
= 21 28
= 0 795
refl 2
law 3056
subst 3055 2 0 1738 3057
refl 11
law 3059
subst 3054 0 2 3058 3060
add0 11
law 3062
subst 3053 11 3049 3061 3063
mp 3050 3051 3064
+ 184 9
= 3066 0
s 22
s 2994
= 3069 0
s 23
s 2992
= 3072 0
+ 20 12
+ 96 2666
= 3075 97
= 0 263
subst 3077 2070 12 2718 2147
refl 3074
law 3079
subst 3076 12 2070 3078 3080
= 0 3075
addS 20 11
law 3083
subst 3082 3074 3071 3084 3080
subst 3073 3074 3044 3081 3085
= 3069 147
refl 3068
law 3088
subst 3087 22 23 239 3089
subst 3070 3071 3044 3086 3090
addS 21 0
law 3092
subst 3067 3068 3044 3091 3093
intro 3094
gen 3095
mp 3047 3065 3096
gen 3097
gen 3098
mp 27 3042 3099
intro 3100
+ 147 8
= 2070 3102
imp 17 3103
all 3104
= 2 5
ind 17
= 0 789
refl 5
law 3109
subst 3108 5 0 1714 3110
subst 2563 0 5 3111 1738
mp 3106 3107 3112
= 2666 0
s 16
+ 9 20
= 0 3116
spec 14 0 239
spec 13 8 3118
refl 3102
law 3120
subst 3117 3102 3115 3119 3121
= 2666 147
refl 12
law 3124
subst 3123 11 16 239 3125
subst 3114 3115 3102 3122 3126
subst 2084 12 3102 3127 2718
intro 3128
gen 3129
mp 3105 3113 3130
gen 3131
mp 19 3101 3132
intro 3133
+ 9 147
s 2070
= 3135 3136
imp 13 3137
all 3138
+ 147 1
= 3140 1734
ind 13
+ 9 1
= 3143 0
subst 2037 0 2 3058 2059
add0 147
law 3146
subst 3144 147 1734 3145 3147
mp 3141 3142 3148
+ 130 9
= 3150 0
s 10
s 2085
= 3153 0
s 12
s 2666
= 3156 147
refl 3155
law 3158
subst 3157 12 2070 3078 3159
= 3153 147
refl 3152
law 3162
subst 3161 10 12 239 3163
subst 3154 3155 3136 3160 3164
addS 9 0
law 3166
subst 3151 3152 3136 3165 3167
intro 3168
gen 3169
mp 3139 3149 3170
gen 3171
mp 15 3134 3172
intro 3173
+ 1 147
= 3175 147
imp 6 3176
all 3177
ind 6
mp 337 3179 803
+ 1 9
= 3181 0
s 5
s 789
= 3184 147
refl 3183
law 3186
subst 3185 5 0 239 3187
addS 1 0
law 3189
subst 3182 3183 147 3188 3190
intro 3191
gen 3192
mp 3178 3180 3193
mp 7 3174 3194
intro 3195
gen 1738
mp 4 3196 3197"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ n1)) → False)) → False) → ((n2 + (Nat.succ 0)) = (Nat.succ n1))) → ((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = (Nat.succ n1))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ n1))) → ((n2 + (Nat.succ 0)) = (Nat.succ n1))) ∧ ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = (Nat.succ n1)))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = (Nat.succ n1))))))) :=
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
