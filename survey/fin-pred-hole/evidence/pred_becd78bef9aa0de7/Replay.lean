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
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
+ 2 11
v n1
= 12 13
imp 9 14
+ 4 2
= 16 0
imp 17 6
all 18
imp 19 6
= 2 13
imp 20 21
imp 22 6
imp 15 23
imp 24 6
s 4
+ 26 2
= 27 1
imp 28 6
all 29
imp 30 6
imp 31 21
imp 25 32
all 33
all 34
all 35"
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
= 225 20
imp 226 83
all 227
imp 228 83
+ 0 54
= 230 8
imp 229 231
= 28 96
imp 233 83
all 234
imp 235 83
= 0 8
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
spec 253 8 254
+ 224 20
s 256
+ 257 0
= 258 256
imp 259 83
all 260
imp 261 83
+ 130 8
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
+ 242 96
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
s 203
+ 294 111
s 295
+ 296 0
= 297 20
imp 298 83
all 299
imp 300 83
= 297 8
imp 302 83
all 303
imp 304 83
imp 92 305
imp 301 306
all 307
+ 9 130
s 263
spec 109 310 239
spec 308 309 311
spec 293 263 312
+ 310 1
= 314 309
spec 272 1 239
+ 257 1
= 317 0
* 54 8
* 54 20
s 54
+ 320 321
+ 319 322
+ 51 323
= 0 265
= 265 0
+ 195 54
+ 319 327
+ 51 328
* 1 8
+ 320 54
+ 330 331
+ 51 332
+ 329 333
+ 328 332
= 335 323
+ 1 1
= 337 1
* 1 96
+ 339 54
+ 320 340
* 54 96
+ 342 54
+ 195 343
+ 341 344
+ 342 321
+ 320 346
= 345 347
+ 51 341
+ 51 344
+ 349 350
+ 51 347
= 351 352
imp 348 353
imp 338 354
* 1 111
+ 356 54
+ 342 357
* 54 111
+ 359 54
+ 339 360
+ 358 361
= 362 8
+ 51 358
+ 51 361
+ 364 365
+ 51 8
= 366 367
imp 363 368
imp 338 369
all 370
= 337 20
* 1 203
+ 373 54
+ 359 374
* 54 203
+ 376 54
+ 356 377
+ 375 378
= 379 8
+ 51 375
+ 51 378
+ 381 382
= 383 213
imp 380 384
imp 372 385
all 386
all 387
* 1 202
+ 389 54
+ 376 390
+ 391 96
= 392 8
+ 51 391
+ 51 96
+ 394 395
= 396 213
imp 393 397
imp 372 398
all 399
all 400
all 401
+ 51 111
+ 403 395
= 404 213
imp 207 405
imp 372 406
all 407
all 408
all 409
all 410
+ 1 203
= 412 20
+ 403 211
= 414 213
imp 207 415
imp 413 416
all 417
all 418
all 419
all 420
all 421
spec 222 1 239
spec 422 1 423
spec 411 328 424
spec 402 332 425
spec 388 1 426
spec 371 323 427
spec 355 0 428
spec 3 1 239
mp 338 429 430
+ 327 331
= 432 322
+ 54 1
= 434 54
+ 340 343
= 436 346
+ 55 340
+ 51 343
+ 438 439
+ 55 346
= 440 441
imp 437 442
imp 435 443
+ 357 360
= 445 8
+ 55 357
+ 51 360
+ 447 448
+ 55 8
= 449 450
imp 446 451
imp 435 452
all 453
= 434 20
+ 374 377
= 456 8
+ 55 374
+ 51 377
+ 458 459
= 460 213
imp 457 461
imp 455 462
all 463
all 464
+ 390 96
= 466 8
+ 55 390
+ 468 395
= 469 213
imp 467 470
imp 455 471
all 472
all 473
all 474
+ 55 111
+ 476 395
= 477 213
imp 207 478
imp 455 479
all 480
all 481
all 482
all 483
+ 54 203
= 485 20
+ 476 211
= 487 213
imp 207 488
imp 486 489
all 490
all 491
all 492
all 493
all 494
spec 222 54 239
spec 495 1 496
spec 484 327 497
spec 475 331 498
spec 465 54 499
spec 454 322 500
spec 444 8 501
spec 3 54 239
mp 435 502 503
+ 54 54
= 505 321
+ 1 54
= 507 54
+ 51 54
+ 55 54
+ 509 510
+ 55 321
= 511 512
imp 506 513
imp 508 514
= 505 8
= 511 450
imp 516 517
imp 508 518
all 519
= 507 20
= 511 213
imp 516 522
imp 521 523
all 524
all 525
+ 54 96
= 527 8
+ 55 96
+ 509 529
= 530 213
imp 528 531
imp 521 532
all 533
all 534
all 535
+ 403 529
= 537 213
imp 207 538
imp 521 539
all 540
all 541
all 542
all 543
spec 422 54 423
spec 544 54 545
spec 536 54 546
spec 526 54 547
spec 520 321 548
spec 515 20 549
spec 6 54 239
mp 508 550 551
= 505 0
s 434
= 554 147
refl 554
law 556
subst 555 434 54 503 557
addS 54 1
law 559
subst 553 554 321 558 560
mp 506 552 561
mp 433 504 562
mp 336 431 563
= 130 333
= 9 329
+ 330 341
= 130 567
= 224 0
+ 567 0
= 265 570
imp 569 571
imp 568 572
= 224 8
= 242 0
= 278 11
imp 575 576
imp 574 577
all 578
= 242 8
+ 242 20
= 581 11
imp 183 582
imp 580 583
all 584
all 585
spec 190 9 239
spec 586 130 587
spec 579 329 588
spec 573 333 589
= 130 0
+ 54 8
+ 54 20
= 593 0
+ 330 327
+ 51 595
+ 195 1
+ 319 597
+ 51 598
+ 596 599
+ 595 598
= 601 328
+ 195 340
+ 339 1
+ 320 604
+ 603 605
= 606 341
+ 51 603
+ 51 605
+ 608 609
= 610 349
imp 607 611
imp 338 612
+ 339 357
+ 356 1
+ 342 615
+ 614 616
= 617 8
+ 51 614
+ 51 616
+ 619 620
= 621 367
imp 618 622
imp 338 623
all 624
+ 356 374
+ 373 1
+ 359 627
+ 626 628
= 629 8
+ 51 626
+ 51 628
+ 631 632
= 633 213
imp 630 634
imp 372 635
all 636
all 637
+ 373 390
+ 639 96
= 640 8
+ 51 639
+ 642 395
= 643 213
imp 641 644
imp 372 645
all 646
all 647
all 648
spec 411 595 424
spec 649 598 650
spec 638 1 651
spec 625 328 652
spec 613 0 653
mp 338 654 430
+ 327 597
= 656 327
+ 340 604
= 658 340
+ 51 340
+ 55 604
+ 660 661
= 662 438
imp 659 663
imp 508 664
+ 357 615
= 666 8
+ 51 357
+ 55 615
+ 668 669
= 670 450
imp 667 671
imp 508 672
all 673
+ 374 627
= 675 8
+ 51 374
+ 55 627
+ 677 678
= 679 213
imp 676 680
imp 521 681
all 682
all 683
+ 51 390
+ 685 529
= 686 213
imp 467 687
imp 521 688
all 689
all 690
all 691
spec 544 327 545
spec 692 597 693
spec 684 54 694
spec 674 327 695
spec 665 8 696
mp 508 697 551
+ 51 1
+ 509 699
= 700 509
imp 435 701
imp 338 702
= 434 8
= 700 367
imp 704 705
imp 338 706
all 707
= 700 213
imp 704 709
imp 372 710
all 711
all 712
+ 509 395
= 714 213
imp 528 715
imp 372 716
all 717
all 718
all 719
spec 411 54 424
spec 720 1 721
spec 713 1 722
spec 708 54 723
spec 703 20 724
mp 338 725 430
mp 435 726 503
mp 657 698 727
mp 602 655 728
= 8 599
= 54 596
+ 330 603
= 54 732
+ 732 0
= 593 734
imp 183 735
imp 733 736
= 54 8
= 96 0
= 527 11
imp 739 740
imp 738 741
all 742
= 593 11
imp 183 744
imp 738 745
all 746
all 747
spec 190 54 239
spec 748 8 749
spec 743 596 750
spec 737 599 751
= 54 595
= 54 0
+ 330 0
= 54 755
imp 754 756
spec 200 0 239
spec 199 54 758
spec 757 595 759
= 54 327
= 54 196
imp 754 762
+ 339 0
= 8 764
imp 88 765
all 766
spec 200 8 239
spec 767 54 768
spec 763 327 769
= 54 54
= 54 764
imp 754 772
+ 356 0
= 8 774
imp 88 775
all 776
spec 200 20 239
spec 777 54 778
spec 773 54 779
refl 54
law 781
mp 771 780 782
mp 761 770 783
mp 753 760 784
mp 731 752 785
+ 330 605
= 0 787
= 787 0
+ 1 8
spec 6 8 239
+ 1 598
+ 1 605
= 793 5
= 605 0
+ 8 1
add0 8
law 797
+ 8 597
+ 20 604
= 800 28
= 604 0
add0 1
law 803
= 604 2
spec 52 20 239
refl 597
law 807
subst 805 195 1 806 808
subst 802 337 1 804 809
refl 799
law 811
subst 801 597 1 810 812
+ 0 604
= 605 814
spec 56 8 239
refl 598
law 817
subst 815 319 8 816 818
subst 795 799 796 813 819
subst 795 796 8 798 820
refl 792
law 822
subst 794 598 8 821 823
+ 0 605
= 787 825
spec 52 0 239
refl 599
law 828
subst 826 51 1 827 829
subst 789 792 790 824 830
subst 789 790 8 791 831
subst 788 599 8 832 829
mp 730 786 833
subst 594 600 329 729 834
spec 193 8 239
subst 591 592 329 835 836
mp 566 590 837
= 527 0
+ 320 1
+ 330 840
+ 51 841
+ 596 842
+ 595 841
= 844 332
+ 342 1
+ 195 846
+ 603 847
= 848 344
+ 51 847
+ 608 850
= 851 350
imp 849 852
imp 338 853
+ 359 1
+ 339 855
+ 614 856
= 857 8
+ 51 856
+ 619 859
= 860 367
imp 858 861
imp 338 862
all 863
+ 376 1
+ 356 865
+ 626 866
= 867 8
+ 51 866
+ 631 869
= 870 213
imp 868 871
imp 372 872
all 873
all 874
spec 649 841 650
spec 875 1 876
spec 864 332 877
spec 854 0 878
mp 338 879 430
+ 327 840
= 881 331
+ 340 846
= 883 343
+ 51 846
+ 660 885
= 886 439
imp 884 887
imp 338 888
+ 357 855
= 890 8
+ 51 855
+ 668 892
= 893 367
imp 891 894
imp 338 895
all 896
+ 374 865
= 898 8
+ 51 865
+ 677 900
= 901 213
imp 899 902
imp 372 903
all 904
all 905
+ 685 395
= 907 213
imp 467 908
imp 372 909
all 910
all 911
all 912
spec 411 327 424
spec 913 840 914
spec 906 1 915
spec 897 331 916
spec 889 8 917
mp 338 918 430
+ 55 1
+ 509 920
= 921 510
imp 435 922
imp 508 923
= 921 450
imp 704 925
imp 508 926
all 927
= 921 213
imp 704 929
imp 521 930
all 931
all 932
spec 536 1 546
spec 933 54 934
spec 928 54 935
spec 924 20 936
mp 508 937 551
mp 435 938 503
mp 882 919 939
mp 845 880 940
= 20 842
= 527 734
imp 739 943
imp 733 944
= 111 0
+ 54 111
= 947 11
imp 946 948
imp 738 949
all 950
spec 748 20 749
spec 951 596 952
spec 945 842 953
mp 731 954 785
+ 330 847
= 0 956
= 956 0
+ 1 20
spec 6 20 239
+ 1 841
+ 1 847
= 962 5
= 847 0
+ 1 840
+ 1 846
= 966 5
= 846 0
+ 20 1
add0 20
law 970
= 846 2
spec 56 20 239
refl 840
law 974
subst 972 320 20 973 975
subst 968 969 20 971 976
refl 965
law 978
subst 967 840 20 977 979
+ 0 846
= 847 981
spec 52 8 239
refl 841
law 984
subst 982 330 1 983 985
subst 964 965 959 980 986
subst 964 959 20 960 987
refl 961
law 989
subst 963 841 20 988 990
+ 0 847
= 956 992
refl 842
law 994
subst 993 51 1 827 995
subst 958 961 959 991 996
subst 958 959 20 960 997
subst 957 842 20 998 995
mp 942 955 999
subst 839 843 333 941 1000
spec 193 20 239
subst 569 593 333 1001 1002
mp 565 838 1003
subst 326 334 324 564 1004
refl 309
law 1006
subst 325 309 324 1005 1007
+ 330 597
+ 51 1009
+ 324 1010
+ 323 1009
= 1012 323
+ 195 604
+ 347 1014
= 1015 347
+ 51 1014
+ 352 1017
= 1018 352
imp 1016 1019
imp 338 1020
+ 359 321
+ 342 1022
+ 339 615
+ 1023 1024
= 1025 8
+ 51 1023
+ 51 1024
+ 1027 1028
= 1029 367
imp 1026 1030
imp 338 1031
all 1032
+ 376 321
+ 359 1034
+ 356 627
+ 1035 1036
= 1037 8
+ 51 1035
+ 51 1036
+ 1039 1040
= 1041 213
imp 1038 1042
imp 372 1043
all 1044
all 1045
* 54 202
+ 1047 321
+ 376 1048
+ 1049 96
= 1050 8
+ 51 1049
+ 1052 395
= 1053 213
imp 1051 1054
imp 372 1055
all 1056
all 1057
all 1058
spec 411 323 424
spec 1059 1009 1060
spec 1046 1 1061
spec 1033 323 1062
spec 1021 0 1063
mp 338 1064 430
+ 322 597
= 1066 322
+ 346 604
= 1068 346
+ 51 604
+ 441 1070
= 1071 441
imp 1069 1072
imp 435 1073
+ 1022 615
= 1075 8
+ 55 1022
+ 51 615
+ 1077 1078
= 1079 450
imp 1076 1080
imp 435 1081
all 1082
+ 1034 627
= 1084 8
+ 55 1034
+ 51 627
+ 1086 1087
= 1088 213
imp 1085 1089
imp 455 1090
all 1091
all 1092
+ 1048 96
= 1094 8
+ 55 1048
+ 1096 395
= 1097 213
imp 1095 1098
imp 455 1099
all 1100
all 1101
all 1102
spec 484 322 497
spec 1103 597 1104
spec 1093 54 1105
spec 1083 322 1106
spec 1074 8 1107
mp 435 1108 503
+ 321 1
= 1110 321
+ 512 699
= 1112 512
imp 1111 1113
imp 435 1114
= 1110 8
= 1112 450
imp 1116 1117
imp 435 1118
all 1119
= 1112 213
imp 1116 1121
imp 455 1122
all 1123
all 1124
+ 321 96
= 1126 8
+ 512 395
= 1128 213
imp 1127 1129
imp 455 1130
all 1131
all 1132
all 1133
spec 484 321 497
spec 1134 1 1135
spec 1125 54 1136
spec 1120 321 1137
spec 1115 20 1138
mp 435 1139 503
spec 3 321 239
mp 1111 1140 1141
mp 1067 1109 1142
mp 1013 1065 1143
= 1 1010
= 310 324
+ 330 347
= 257 1147
= 1 0
+ 1147 0
= 317 1150
imp 1149 1151
imp 1148 1152
= 276 8
+ 276 1
= 1155 11
imp 1149 1156
imp 1154 1157
all 1158
= 296 8
+ 296 20
= 1161 11
imp 183 1162
imp 1160 1163
all 1164
all 1165
spec 190 310 239
spec 1166 1 1167
spec 1159 324 1168
spec 1153 1010 1169
= 257 0
+ 54 263
+ 54 256
= 1173 0
+ 319 331
+ 51 1175
+ 596 1176
+ 595 1175
= 1178 323
+ 320 343
+ 603 1180
= 1181 347
+ 51 1180
+ 608 1183
= 1184 352
imp 1182 1185
imp 338 1186
+ 342 360
+ 614 1188
= 1189 8
+ 51 1188
+ 619 1191
= 1192 367
imp 1190 1193
imp 338 1194
all 1195
+ 359 377
+ 626 1197
= 1198 8
+ 51 1197
+ 631 1200
= 1201 213
imp 1199 1202
imp 372 1203
all 1204
all 1205
spec 649 1175 650
spec 1206 1 1207
spec 1196 323 1208
spec 1187 0 1209
mp 338 1210 430
+ 55 343
+ 660 1212
= 1213 441
imp 437 1214
imp 508 1215
+ 55 360
+ 668 1217
= 1218 450
imp 446 1219
imp 508 1220
all 1221
+ 55 377
+ 677 1223
= 1224 213
imp 457 1225
imp 521 1226
all 1227
all 1228
spec 692 331 693
spec 1229 54 1230
spec 1222 322 1231
spec 1216 8 1232
mp 508 1233 551
mp 433 1234 562
mp 1179 1211 1235
= 263 1176
= 256 0
= 1173 734
imp 1238 1239
imp 733 1240
= 275 0
+ 54 275
= 1243 11
imp 1242 1244
imp 738 1245
all 1246
spec 748 263 749
spec 1247 596 1248
spec 1241 1176 1249
mp 731 1250 785
+ 333 599
+ 332 598
= 1253 1175
+ 344 605
= 1255 1180
+ 350 609
= 1257 1183
imp 1256 1258
imp 338 1259
+ 361 616
= 1261 8
+ 365 620
= 1263 367
imp 1262 1264
imp 338 1265
all 1266
+ 378 628
= 1268 8
+ 382 632
= 1270 213
imp 1269 1271
imp 372 1272
all 1273
all 1274
+ 1047 54
+ 373 1276
+ 1277 96
= 1278 8
+ 51 1277
+ 1280 395
= 1281 213
imp 1279 1282
imp 372 1283
all 1284
all 1285
all 1286
spec 411 332 424
spec 1287 598 1288
spec 1275 1 1289
spec 1267 1175 1290
spec 1260 0 1291
mp 338 1292 430
+ 331 597
= 1294 331
+ 343 604
= 1296 343
+ 439 661
= 1298 1212
imp 1297 1299
imp 508 1300
+ 360 615
= 1302 8
+ 448 669
= 1304 450
imp 1303 1305
imp 508 1306
all 1307
+ 377 627
= 1309 8
+ 459 678
= 1311 213
imp 1310 1312
imp 521 1313
all 1314
all 1315
+ 1276 96
= 1317 8
+ 51 1276
+ 1319 529
= 1320 213
imp 1318 1321
imp 521 1322
all 1323
all 1324
all 1325
spec 544 331 545
spec 1326 597 1327
spec 1316 54 1328
spec 1308 331 1329
spec 1301 8 1330
mp 508 1331 551
+ 510 699
= 1333 510
imp 435 1334
imp 435 1335
= 1333 450
imp 704 1337
imp 435 1338
all 1339
= 1333 213
imp 704 1341
imp 455 1342
all 1343
all 1344
+ 510 395
= 1346 213
imp 528 1347
imp 455 1348
all 1349
all 1350
all 1351
spec 484 54 497
spec 1352 1 1353
spec 1345 54 1354
spec 1340 54 1355
spec 1336 20 1356
mp 435 1357 503
mp 435 1358 503
mp 1295 1332 1359
mp 1254 1293 1360
+ 330 344
= 224 1362
+ 1362 0
= 256 1364
imp 183 1365
imp 1363 1366
= 275 11
imp 739 1368
imp 580 1369
all 1370
= 294 8
+ 294 20
= 1373 11
imp 183 1374
imp 1372 1375
all 1376
all 1377
spec 190 130 239
spec 1378 8 1379
spec 1371 333 1380
spec 1367 599 1381
mp 565 1382 1003
mp 730 1383 833
subst 1238 1252 1176 1361 1384
mp 1237 1251 1385
subst 1174 1177 324 1236 1386
spec 193 263 239
subst 1171 1172 324 1387 1388
mp 1146 1170 1389
= 1 1009
= 1 755
imp 1149 1392
spec 199 1 758
spec 1393 1009 1394
= 1 597
= 1 196
imp 1149 1397
spec 767 1 768
spec 1398 597 1399
= 1 1
= 1 764
imp 1149 1402
spec 777 1 778
spec 1403 1 1404
refl 1
law 1406
mp 1401 1405 1407
mp 1396 1400 1408
mp 1391 1395 1409
mp 1145 1390 1410
subst 318 1011 324 1144 1411
subst 318 324 309 1008 1412
mp 315 316 1413
intro 1414
mp 274 313 1415
= 131 224
imp 1417 83
all 1418
imp 1419 83
= 225 242
imp 1421 83
all 1422
imp 1423 83
+ 242 8
= 283 1425
imp 1426 83
all 1427
imp 1428 83
imp 247 1429
imp 1424 1430
= 243 294
imp 1432 83
all 1433
imp 1434 83
+ 581 0
+ 294 8
= 1436 1437
imp 1438 83
all 1439
imp 1440 83
imp 92 1441
imp 1435 1442
all 1443
+ 294 0
= 1445 96
imp 1446 83
all 1447
imp 1448 83
+ 1373 0
= 1450 119
imp 1451 83
all 1452
imp 1453 83
imp 92 1454
imp 1449 1455
all 1456
all 1457
spec 128 9 239
spec 1458 130 1459
spec 1444 130 1460
spec 1431 8 1461
mp 1420 1462 239
mp 229 1463 239
mp 270 1416 1464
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
+ 339 8
= 0 1711
= 1711 0
spec 6 0 239
= 1711 16
refl 196
law 1716
subst 1715 195 1 806 1717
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
s 796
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
imp 237 83
spec 169 0 239
spec 168 8 1786
imp 105 83
= 11 96
imp 1789 83
all 1790
imp 1791 83
imp 1788 1792
spec 160 8 239
spec 1793 0 1794
mp 154 1795 239
mp 158 1787 1796
imp 183 105
spec 94 8 239
spec 1798 0 1799
refl 0
law 1801
subst 237 0 8 239 1802
mp 88 1800 1803
mp 92 239 1804
intro 1805
mp 1785 1797 1806
intro 1807
gen 1808
gen 1809
mp 177 1784 1810
intro 1811
spec 152 0 239
mp 146 1813 239
= 243 96
imp 1815 83
all 1816
imp 1817 83
spec 1816 0 239
= 1425 0
= 0 96
= 0 117
refl 119
law 1823
subst 1822 119 20 239 1824
refl 20
law 1826
subst 1821 20 119 1825 1827
= 1425 112
= 0 20
refl 8
law 1831
subst 1830 8 147 239 1832
+ 54 1759
+ 96 147
+ 111 9
= 0 1836
= 1836 0
+ 96 192
+ 111 592
= 1840 0
+ 54 97
+ 111 8
+ 54 1843
= 1844 192
= 112 1679
spec 18 96 239
spec 1846 0 1847
refl 1842
law 1849
subst 1845 97 1759 1848 1850
+ 111 192
+ 54 112
= 1852 1853
+ 203 11
+ 8 1550
= 1855 1856
all 1857
spec 37 96 239
spec 1858 54 1859
spec 1854 0 1860
subst 1841 1842 1834 1851 1861
= 1836 112
refl 1835
law 1864
subst 1863 147 192 1748 1865
subst 1838 1839 1834 1862 1866
subst 1837 1835 1834 1867 1865
+ 527 0
+ 947 8
= 1870 0
+ 947 0
= 1872 1853
+ 592 0
+ 54 11
= 1874 1875
all 1876
spec 26 54 239
spec 1877 96 1878
spec 1873 0 1879
subst 1871 1842 1834 1851 1880
= 1425 16
+ 96 54
spec 1846 54 1847
+ 111 54
= 0 1885
= 1885 0
+ 96 1
s 1888
+ 111 1
s 1890
= 1891 147
add0 96
law 1893
refl 1889
law 1895
subst 1892 1888 96 1894 1896
addS 96 1
law 1898
subst 1887 1889 224 1897 1899
refl 1883
law 1901
subst 1886 1883 224 1900 1902
subst 575 1883 527 1884 1903
refl 225
law 1905
subst 1882 224 527 1904 1906
subst 1820 1869 1834 1881 1907
subst 1820 1834 1835 1868 1908
subst 1829 147 8 1833 1909
subst 1820 119 20 1828 1910
mp 226 1819 1911
intro 1912
mp 1818 239 1913
intro 1914
gen 1915
mp 150 1814 1916
intro 1917
dne 1918
mp 229 239 1919
intro 1920
= 96 97
subst 237 0 1 239 1802
= 0 1888
refl 969
law 1925
subst 1924 969 20 971 1926
subst 1922 1 0 1923 1927
subst 739 28 8 239 1928
mp 40 239 1929
intro 1930
dne 1931
mp 229 239 1932
intro 1933
mp 146 1921 1934
intro 1935
dne 1936
mp 229 239 1937
intro 1938
gen 1939
mp 91 239 1940
intro 1941
dne 1942
intro 1943
intro 1944
gen 1945
gen 1946
mp 170 1812 1947
intro 1948
= 11 130
imp 1950 83
all 1951
imp 1952 83
imp 178 1953
all 1954
imp 160 1955
all 1956
imp 86 83
= 11 1
imp 1959 83
all 1960
imp 1961 83
imp 1958 1962
all 1963
ind 160
spec 86 0 239
mp 86 239 1966
intro 1967
dne 1968
intro 1969
gen 1970
mp 1964 1965 1971
= 28 224
imp 1973 83
all 1974
imp 1975 83
= 11 242
imp 1977 83
all 1978
imp 1979 83
spec 137 0 239
spec 136 20 1981
= 112 8
imp 1983 83
all 1984
imp 1985 83
imp 1986 83
imp 1987 252
spec 1988 0 239
= 243 9
imp 1990 83
all 1991
imp 1992 83
imp 1986 1993
spec 137 20 239
spec 1994 0 1995
mp 105 1996 239
subst 247 147 8 1833 1997
mp 229 239 1998
intro 1999
mp 1788 1989 2000
mp 1792 1982 2001
subst 1980 147 8 1833 2002
mp 1976 239 2003
intro 2004
gen 2005
mp 150 1814 2006
intro 2007
dne 2008
mp 1953 239 2009
intro 2010
= 11 224
imp 2012 83
all 2013
imp 2014 83
spec 86 9 239
subst 2015 1 0 1923 2016
mp 1953 239 2017
intro 2018
mp 146 2011 2019
intro 2020
dne 2021
intro 2022
gen 2023
intro 2024
gen 2025
mp 1957 1972 2026
mp 161 1949 2027
intro 2028
= 147 1
imp 2030 83
= 9 147
imp 2032 83
all 2033
imp 2034 83
imp 2031 2035
imp 152 2036
all 2037
imp 1401 83
= 1 147
imp 2040 83
all 2041
imp 2042 83
imp 2039 2043
ind 152
mp 1401 239 1407
intro 2046
dne 2047
intro 2048
mp 2044 2045 2049
= 147 147
spec 2033 0 239
refl 147
law 2053
mp 2051 2052 2054
intro 2055
intro 2056
intro 2057
gen 2058
mp 2038 2050 2059
mp 153 2029 2060
intro 2061
nz 0
law 2063
+ 8 147
= 2065 796
+ 0 9
= 2067 2
= 9 1
imp 2068 2069
+ 0 130
= 2071 16
= 130 8
imp 2072 2073
all 2074
spec 49 147 239
spec 2075 1 2076
spec 2070 8 2077
+ 20 9
= 2079 0
= 263 0
= 0 969
refl 796
law 2083
subst 2082 796 8 798 2084
subst 2081 8 796 2085 239
+ 54 16
= 0 263
+ 593 8
= 2089 0
+ 54 21
= 2091 192
= 28 45
spec 18 8 239
spec 2093 0 2094
refl 1875
law 2096
subst 2092 11 16 2095 2097
+ 593 0
+ 54 28
= 2099 2100
spec 1877 8 1878
spec 2101 0 2102
subst 2090 1875 2087 2098 2103
= 263 16
spec 2093 54 2094
+ 20 54
= 0 2107
= 2107 0
s 969
= 2110 147
refl 1735
law 2112
subst 2111 796 8 798 2113
addS 8 1
law 2115
subst 2109 1735 9 2114 2116
refl 1731
law 2118
subst 2108 1731 9 2117 2119
subst 591 1731 592 2106 2120
refl 10
law 2122
subst 2105 9 592 2121 2123
subst 2081 1874 2087 2104 2124
subst 2088 10 2087 2125 2123
+ 8 192
+ 20 592
= 2128 0
+ 20 192
= 2130 2100
+ 96 11
+ 8 97
= 2132 2133
all 2134
spec 37 8 239
spec 2135 54 2136
spec 2131 0 2137
subst 2129 1875 2087 2098 2138
= 2079 28
refl 2065
law 2141
subst 2140 147 192 1748 2142
subst 2080 2127 2087 2139 2143
subst 2080 2087 10 2126 2144
subst 2080 10 796 2086 2145
mp 2066 2078 2146
mp 2030 2064 2147
mp 83 239 2148
intro 2149
gen 2150
mp 141 239 2151
intro 2152
dne 2153
intro 2154
gen 2155
mp 144 2062 2156
intro 2157
= 225 130
imp 2159 83
all 2160
imp 2161 83
spec 2160 0 239
+ 224 8
= 2164 147
= 0 119
refl 28
law 2167
subst 2166 28 8 239 2168
subst 1830 8 28 2169 1832
= 2164 0
+ 54 45
s 28
s 119
= 0 2174
= 2174 0
+ 45 54
+ 8 96
+ 2178 54
= 2179 0
+ 0 593
= 2127 1875
spec 37 0 239
spec 36 54 2183
spec 2182 20 2184
+ 0 2107
+ 8 1883
= 2187 11
= 97 1759
spec 18 20 239
spec 2189 54 2190
refl 2186
law 2192
subst 2188 2107 593 2191 2193
+ 2178 0
= 2195 2133
spec 26 0 239
spec 25 20 2197
spec 2196 54 2198
subst 2180 2186 2181 2194 2199
subst 2180 2181 2172 2185 2200
s 45
= 0 2179
+ 45 1
s 2204
+ 2178 1
s 2206
= 2207 147
add0 45
law 2209
refl 2205
law 2211
subst 2208 2204 45 2210 2212
addS 45 1
law 2214
subst 2180 2205 2202 2213 2215
refl 2177
law 2217
subst 2203 2177 2202 2216 2218
= 2174 147
spec 2189 0 2190
refl 2173
law 2222
subst 2220 28 45 2221 2223
subst 2176 2202 2177 2219 2224
subst 2176 2177 2172 2201 2225
subst 2175 2173 2172 2226 2223
+ 527 8
= 2228 0
+ 54 119
= 2230 192
refl 2100
law 2232
subst 2231 28 45 2221 2233
= 1869 1842
spec 1877 20 1878
spec 2235 0 2236
subst 2229 2100 2172 2234 2237
= 2164 16
= 0 1883
= 1883 0
= 1889 147
refl 2110
law 2243
subst 2242 969 20 971 2244
addS 20 1
law 2246
subst 2241 2110 130 2245 2247
refl 2107
law 2249
subst 2240 2107 130 2248 2250
subst 569 2107 593 2191 2251
refl 131
law 2253
subst 2239 130 593 2252 2254
subst 2171 2099 2172 2238 2255
subst 2171 2172 2173 2227 2256
subst 2165 28 8 2170 2257
mp 132 2163 2258
intro 2259
mp 2162 239 2260
intro 2261
gen 2262
mp 91 239 2263
intro 2264
dne 2265
intro 2266
gen 2267
gen 2268
mp 138 2158 2269
intro 2270
+ 203 96
+ 2272 0
= 2273 117
imp 2274 83
all 2275
imp 2276 83
+ 202 111
+ 2278 0
= 2279 2272
imp 2280 83
all 2281
imp 2282 83
+ 2272 11
= 2284 117
spec 2281 11 239
+ 2278 21
= 2287 1759
+ 203 8
= 0 203
+ 202 20
= 0 2291
refl 2289
law 2293
subst 2292 2289 111 239 2294
refl 111
law 2296
subst 2290 111 2289 2295 2297
+ 2291 0
= 2287 2299
= 0 1843
refl 97
law 2302
subst 2301 97 20 239 2303
subst 1821 20 97 2304 1827
= 2287 0
+ 96 203
+ 8 2307
+ 0 2308
+ 2289 97
+ 2291 1843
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
spec 2135 0 2136
spec 35 2307 2322
+ 203 1759
+ 8 2324
+ 202 2317
+ 20 2326
= 2327 28
= 2326 0
+ 0 2272
+ 8 2278
= 2331 11
+ 0 202
= 1653 2333
spec 18 203 239
spec 2334 96 2335
refl 2330
law 2337
subst 2332 2272 2307 2336 2338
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
= 2354 2132
all 2355
spec 26 8 239
spec 2356 203 2357
spec 2353 1759 2358
subst 2319 2325 2321 2350 2359
subst 2319 2321 2309 2323 2360
+ 2314 97
+ 2316 1843
= 2363 2351
refl 2362
law 2365
subst 2364 97 1759 1848 2366
+ 0 1843
= 2311 2368
spec 2334 8 2335
refl 2310
law 2371
subst 2369 2289 2314 2370 2372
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
spec 1858 8 1859
spec 2393 203 2394
refl 2387
law 2396
subst 2390 2386 2308 2395 2397
+ 111 11
+ 8 112
= 2399 2400
spec 1858 0 1859
spec 2401 2314 2402
subst 2385 2387 2309 2398 2403
+ 203 16
+ 96 2405
+ 202 1753
+ 111 2407
= 2408 112
= 2407 0
+ 0 2289
+ 8 2291
= 2412 11
refl 2411
law 2414
subst 2413 2289 2314 2370 2415
spec 1655 8 2345
subst 2410 2411 2381 2416 2417
refl 2406
law 2419
subst 2409 2405 2381 2418 2420
+ 2378 0
+ 111 1653
= 2422 2423
+ 2289 0
= 2425 1855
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
subst 2435 11 16 2095 2437
+ 0 21
= 2287 2439
refl 2284
law 2441
subst 2440 2272 2307 2336 2442
subst 2306 2433 2377 2438 2443
subst 2306 2377 2309 2432 2444
subst 2306 2309 2310 2376 2445
subst 2300 97 20 2305 2446
subst 2288 2289 111 2298 2447
mp 2285 2286 2448
intro 2449
mp 2283 239 2450
intro 2451
gen 2452
mp 100 239 2453
intro 2454
dne 2455
mp 2277 239 2456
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
mp 129 2271 2468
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
+ 203 20
= 0 2485
refl 1843
law 2487
subst 2486 1843 96 239 2488
refl 96
law 2490
subst 2484 96 1843 2489 2491
+ 0 2317
+ 1843 0
+ 2485 8
= 0 2495
= 2495 0
+ 2317 0
+ 20 203
+ 2499 8
= 2500 0
+ 8 1679
spec 35 111 2322
+ 20 2289
= 2504 28
spec 1552 0 1553
refl 2400
law 2507
subst 2505 112 1679 2506 2508
+ 2499 0
+ 20 1550
= 2510 2511
spec 2356 111 2357
spec 2512 0 2513
subst 2501 2400 2502 2509 2514
subst 2501 2502 2493 2503 2515
= 2495 16
spec 1552 8 1553
refl 2494
law 2519
subst 2517 1843 2317 2518 2520
subst 2497 2498 2493 2516 2521
subst 2496 2494 2493 2522 2520
+ 111 16
+ 203 1753
= 2525 0
+ 8 2485
= 2527 11
refl 2368
law 2529
subst 2528 1843 2317 2518 2530
spec 1656 0 1657
spec 1857 8 2532
subst 2526 2368 2493 2531 2533
= 2481 1550
refl 2399
law 2536
subst 2535 11 16 2095 2537
subst 2482 2524 2493 2534 2538
subst 2482 2493 2494 2523 2539
subst 2483 1843 96 2492 2540
subst 2482 97 20 2305 2541
mp 2479 2480 2542
intro 2543
mp 2478 239 2544
intro 2545
gen 2546
mp 100 239 2547
intro 2548
dne 2549
mp 2474 239 2550
intro 2551
gen 2552
mp 100 239 2553
intro 2554
dne 2555
intro 2556
intro 2557
gen 2558
gen 2559
gen 2560
mp 110 2470 2561
intro 2562
= 796 0
spec 90 1 239
= 969 0
subst 2566 8 0 239 798
mp 2564 2565 2567
intro 2568
intro 2569
gen 2570
gen 2571
mp 95 2563 2572
intro 2573
spec 84 0 239
mp 6 2575 1714
intro 2576
gen 2577
mp 87 2574 2578
intro 2579
* 184 8
= 2581 0
* 0 21
* 8 184
= 2584 0
* 0 20
+ 2586 64
* 8 96
* 8 20
+ 2588 2589
= 2590 0
+ 70 64
+ 1510 2589
= 2593 1512
spec 66 0 239
spec 65 8 2595
refl 2592
law 2597
subst 2594 64 59 2596 2598
+ 0 2589
= 2590 2600
spec 65 20 2595
refl 2587
law 2603
subst 2601 2586 70 2602 2604
subst 2591 2592 77 2599 2605
* 8 97
+ 2588 59
= 2607 2608
spec 74 0 239
spec 73 20 2610
spec 2609 8 2611
subst 2585 2587 77 2606 2612
* 184 0
* 0 184
= 2614 2615
spec 66 21 239
spec 2616 0 2617
subst 2582 2583 77 2613 2618
gen 2619
gen 2620
gen 2621
mp 81 2580 2622
intro 2623
* 20 2065
* 20 147
+ 69 2626
= 2625 2627
imp 72 2628
all 2629
* 8 2
* 8 1
+ 59 2632
= 2631 2633
ind 72
* 20 796
= 2636 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2640 2641
* 20 1
= 0 2643
mul0 8
law 2645
refl 2632
law 2647
subst 2644 2632 1 2646 2648
refl 2639
law 2650
subst 2642 1 2632 2649 2651
= 0 2640
add0 59
law 2654
subst 2653 2639 59 2655 2651
subst 2638 2639 2633 2652 2656
= 2636 70
refl 2631
law 2659
subst 2658 2 0 1738 2660
subst 2637 59 2633 2657 2661
mp 2634 2635 2662
* 96 2079
= 2664 0
* 20 12
s 21
* 96 2667
= 2668 0
+ 68 20
* 96 21
+ 2671 96
= 2672 0
+ 71 20
* 96 20
+ 2675 1510
+ 2676 96
= 2677 0
+ 70 20
+ 69 2679
+ 1510 96
+ 2675 2681
+ 2675 0
= 2682 2683
* 96 9
= 0 2685
mulS 20 0
law 2687
refl 2626
law 2689
subst 2686 2626 2679 2688 2690
refl 2680
law 2692
subst 2684 2679 2626 2691 2693
+ 2676 0
+ 2675 1512
= 2695 2696
* 111 96
+ 2698 8
+ 2699 0
+ 2698 11
= 2700 2701
all 2702
spec 26 69 239
spec 2703 70 2704
spec 2697 20 2705
subst 2678 2680 2627 2694 2706
= 2672 1759
refl 2670
law 2709
subst 2708 68 71 239 2710
subst 2673 2674 2627 2707 2711
mulS 20 11
law 2713
subst 2669 2670 2627 2712 2714
* 96 0
= 2664 2716
addS 8 0
law 2718
refl 2625
law 2720
subst 2717 2065 12 2719 2721
subst 2665 2666 2627 2715 2722
intro 2723
gen 2724
mp 2630 2663 2725
gen 2726
gen 2727
mp 75 2624 2728
intro 2729
* 8 147
* 147 8
= 2731 2732
imp 65 2733
all 2734
* 0 1
= 2736 51
ind 65
= 2632 0
= 0 330
refl 51
law 2741
subst 2740 51 1 827 2742
mul0 0
law 2744
subst 2739 1 51 2743 2745
mp 2737 2738 2746
* 20 9
= 2748 0
+ 59 8
+ 69 20
= 2751 0
+ 64 8
* 9 20
= 0 2754
spec 62 0 239
spec 61 8 2756
refl 2732
law 2758
subst 2755 2732 2753 2757 2759
= 2751 45
refl 2750
law 2762
subst 2761 59 64 239 2763
subst 2752 2753 2732 2760 2764
mulS 8 0
law 2766
subst 2749 2750 2732 2765 2767
intro 2768
gen 2769
mp 2735 2747 2770
gen 2771
mp 67 2730 2772
intro 2773
* 9 147
+ 2731 147
= 2775 2776
imp 61 2777
all 2778
* 147 1
+ 2736 1
= 2780 2781
ind 61
* 9 1
= 2784 0
+ 2632 1
= 0 2786
add0 2736
law 2788
refl 2781
law 2790
subst 2787 2781 2736 2789 2791
= 0 2632
refl 2736
law 2794
subst 2793 2736 1 2745 2795
subst 1149 2736 2781 2792 2796
mul0 147
law 2798
subst 2785 1 2781 2797 2799
mp 2782 2783 2800
* 130 9
= 2802 0
+ 58 9
* 130 8
+ 2805 130
= 2806 0
+ 60 9
+ 69 8
+ 2809 130
= 2810 0
+ 60 8
s 2812
+ 2809 20
s 2814
= 2815 0
+ 2750 0
s 2817
+ 2751 8
s 2819
= 2820 0
+ 2750 147
+ 2751 9
= 2823 2067
= 0 2748
refl 2731
law 2826
subst 2825 2731 2750 2767 2827
refl 2822
law 2829
subst 2824 2750 2731 2828 2830
= 0 2823
addS 2750 0
law 2833
subst 2832 2822 2818 2834 2830
subst 2821 2822 2776 2831 2835
= 2815 147
+ 2809 0
+ 2641 8
= 2838 2839
+ 2675 8
+ 2841 0
+ 2683 8
= 2842 2843
all 2844
spec 32 59 239
spec 2845 0 2846
spec 2840 8 2847
refl 2813
law 2849
subst 2837 2812 2817 2848 2850
subst 2816 2818 2776 2836 2851
addS 60 8
law 2853
subst 2811 2813 2776 2852 2854
= 2806 2071
refl 2804
law 2857
subst 2856 58 60 239 2858
subst 2807 2808 2776 2855 2859
mulS 9 0
law 2861
subst 2803 2804 2776 2860 2862
intro 2863
gen 2864
mp 2779 2801 2865
gen 2866
mp 63 2774 2867
intro 2868
* 54 147
= 2870 147
imp 56 2871
all 2872
* 54 1
= 2874 1
ind 56
mul0 54
law 2877
mp 2875 2876 2878
* 54 9
= 2880 0
+ 319 54
= 2882 0
s 920
+ 319 1
s 2885
= 2886 0
s 55
s 319
= 2889 147
refl 2888
law 2891
subst 2890 55 0 239 2892
= 2886 147
add0 55
law 2895
refl 2884
law 2897
subst 2894 920 55 2896 2898
subst 2887 2888 147 2893 2899
addS 55 1
law 2901
subst 2883 2884 147 2900 2902
mulS 54 0
law 2904
subst 2881 510 147 2903 2905
intro 2906
gen 2907
mp 2873 2879 2908
mp 57 2869 2909
intro 2910
* 1 147
= 2912 1
imp 52 2913
all 2914
* 1 1
= 2916 1
ind 52
mul0 1
law 2919
mp 2917 2918 2920
* 1 9
= 2922 0
+ 330 1
= 2924 0
add0 51
law 2926
subst 2925 51 1 239 2927
mulS 1 0
law 2929
subst 2923 699 1 2928 2930
intro 2931
gen 2932
mp 2915 2921 2933
mp 53 2911 2934
intro 2935
= 97 28
= 96 20
imp 2937 2938
= 112 11
= 111 8
imp 2940 2941
all 2942
spec 43 20 239
spec 2943 8 2944
spec 2939 0 2945
= 119 0
= 2178 0
spec 17 8 1729
subst 2948 16 11 2949 239
subst 2947 45 11 2950 2221
mp 39 2946 2951
intro 2952
gen 2953
gen 2954
gen 2955
mp 50 2936 2956
intro 2957
+ 20 147
= 2959 2065
imp 2960 40
imp 41 2961
all 2962
= 796 2
imp 2964 88
ind 41
subst 2566 2 0 1738 239
subst 183 796 0 2967 2085
intro 2968
mp 2965 2966 2969
= 2173 12
inj 28 11
law 2972
+ 96 9
= 2974 0
subst 2975 2065 12 2719 239
= 0 2974
addS 20 0
law 2978
refl 2959
law 2980
subst 2977 2959 2173 2979 2981
subst 2176 2959 12 2976 2982
mp 2971 2973 2983
mp 39 239 2984
intro 2985
intro 2986
gen 2987
mp 2963 2970 2988
gen 2989
gen 2990
mp 44 2958 2991
intro 2992
+ 96 21
= 2994 0
+ 184 8
= 2996 0
+ 1753 0
+ 1754 0
+ 20 97
= 2999 3000
spec 2356 20 2357
spec 3001 0 3002
= 2996 16
spec 2189 8 2190
refl 22
law 3006
subst 3004 21 1753 3005 3007
subst 2997 2998 34 3003 3008
= 0 2996
+ 184 0
+ 96 28
= 3011 3012
= 2494 2399
all 3014
spec 26 20 239
spec 3015 8 3016
spec 3013 0 3017
subst 3010 22 23 3018 3007
subst 2995 22 34 3009 3019
gen 3020
gen 3021
gen 3022
mp 38 2993 3023
intro 3024
+ 20 16
+ 119 20
= 0 3027
spec 3015 0 3016
spec 2355 8 3029
refl 29
law 3031
subst 3028 29 3026 3030 3032
= 2994 97
refl 23
law 3035
subst 3034 11 16 2095 3036
subst 2995 3026 29 3033 3037
subst 2997 23 29 3038 3018
gen 3039
gen 3040
gen 3041
mp 33 3025 3042
intro 3043
+ 21 147
+ 20 2065
= 3045 3046
imp 24 3047
all 3048
+ 11 1
+ 8 2
= 3050 3051
ind 24
+ 21 1
= 3054 0
= 21 28
= 0 796
refl 2
law 3058
subst 3057 2 0 1738 3059
refl 11
law 3061
subst 3056 0 2 3060 3062
add0 11
law 3064
subst 3055 11 3051 3063 3065
mp 3052 3053 3066
+ 184 9
= 3068 0
s 22
s 2996
= 3071 0
s 23
s 2994
= 3074 0
+ 20 12
+ 96 2667
= 3077 97
= 0 2079
subst 3079 2065 12 2719 2142
refl 3076
law 3081
subst 3078 12 2065 3080 3082
= 0 3077
addS 20 11
law 3085
subst 3084 3076 3073 3086 3082
subst 3075 3076 3046 3083 3087
= 3071 147
refl 3070
law 3090
subst 3089 22 23 239 3091
subst 3072 3073 3046 3088 3092
addS 21 0
law 3094
subst 3069 3070 3046 3093 3095
intro 3096
gen 3097
mp 3049 3067 3098
gen 3099
gen 3100
mp 27 3044 3101
intro 3102
+ 147 8
= 2065 3104
imp 17 3105
all 3106
= 2 5
ind 17
= 0 790
refl 5
law 3111
subst 3110 5 0 1714 3112
subst 2564 0 5 3113 1738
mp 3108 3109 3114
= 2667 0
s 16
+ 9 20
= 0 3118
spec 14 0 239
spec 13 8 3120
refl 3104
law 3122
subst 3119 3104 3117 3121 3123
= 2667 147
refl 12
law 3126
subst 3125 11 16 239 3127
subst 3116 3117 3104 3124 3128
subst 2080 12 3104 3129 2719
intro 3130
gen 3131
mp 3107 3115 3132
gen 3133
mp 19 3103 3134
intro 3135
+ 9 147
s 2065
= 3137 3138
imp 13 3139
all 3140
+ 147 1
= 3142 1734
ind 13
+ 9 1
= 3145 0
subst 2032 0 2 3060 2054
add0 147
law 3148
subst 3146 147 1734 3147 3149
mp 3143 3144 3150
+ 130 9
= 3152 0
s 10
= 310 0
s 12
s 2667
= 3157 147
refl 3156
law 3159
subst 3158 12 2065 3080 3160
= 310 147
refl 3154
law 3163
subst 3162 10 12 239 3164
subst 3155 3156 3138 3161 3165
addS 9 0
law 3167
subst 3153 3154 3138 3166 3168
intro 3169
gen 3170
mp 3141 3151 3171
gen 3172
mp 15 3136 3173
intro 3174
+ 1 147
= 3176 147
imp 6 3177
all 3178
ind 6
mp 338 3180 804
+ 1 9
= 3182 0
s 5
s 790
= 3185 147
refl 3184
law 3187
subst 3186 5 0 239 3188
addS 1 0
law 3190
subst 3183 3184 147 3189 3191
intro 3192
gen 3193
mp 3179 3181 3194
mp 7 3175 3195
intro 3196
gen 1738
mp 4 3197 3198"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → ((n2 + (Nat.succ 0)) = n1)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n1)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → False)) → False) → (n2 = n1)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → ((n2 + (Nat.succ 0)) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n1))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ n0))) → (n2 = n1)))))) :=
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
