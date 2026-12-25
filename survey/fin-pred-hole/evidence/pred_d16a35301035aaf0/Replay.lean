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
  peanis_table% "v n5
s 0
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
z
s 11
+ 10 12
v n3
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
= 3 14
imp 27 6
all 28
imp 29 6
+ 2 12
v n2
= 31 32
imp 30 33
+ 14 2
= 35 0
imp 36 6
all 37
imp 38 6
= 2 32
imp 39 40
imp 41 6
imp 34 42
imp 43 6
= 17 14
imp 45 6
all 46
imp 47 6
+ 32 2
= 49 10
imp 50 6
all 51
imp 52 6
imp 48 53
imp 44 54
imp 26 55
all 56
all 57
all 58
all 59
all 60"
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
s 203
+ 224 0
= 225 111
imp 226 83
all 227
imp 228 83
+ 8 54
= 230 96
imp 229 231
= 112 203
imp 233 83
all 234
imp 235 83
= 8 96
imp 236 237
= 225 96
imp 239 83
all 240
imp 241 83
+ 0 54
= 243 20
imp 242 244
= 97 203
imp 246 83
all 247
imp 248 83
= 0 20
imp 249 250
imp 229 83
hyp
imp 242 83
imp 174 83
spec 180 0 253
spec 179 8 256
+ 96 111
+ 258 8
+ 259 20
s 260
+ 261 0
= 262 260
imp 263 83
all 264
imp 265 83
+ 20 96
+ 267 0
+ 268 8
spec 143 269 253
+ 117 96
+ 271 9
+ 272 0
= 273 260
imp 274 83
all 275
imp 276 83
= 262 272
imp 278 83
all 279
imp 280 83
+ 111 203
+ 282 20
+ 283 96
s 284
+ 285 0
+ 203 96
+ 287 111
+ 288 130
= 286 289
imp 290 83
all 291
imp 292 83
+ 289 0
= 294 8
imp 295 83
all 296
imp 297 83
= 286 8
imp 299 83
all 300
imp 301 83
imp 298 302
imp 293 303
+ 203 202
+ 305 96
+ 306 111
s 307
+ 308 0
= 309 20
imp 310 83
all 311
imp 312 83
= 309 8
imp 314 83
all 315
imp 316 83
imp 92 317
imp 313 318
all 319
+ 119 20
+ 321 147
s 269
spec 109 323 253
spec 320 322 324
spec 304 269 325
+ 323 1
= 327 322
spec 279 1 253
+ 261 1
= 330 0
* 54 8
* 54 20
* 54 96
* 1 111
+ 335 54
+ 334 336
+ 333 337
+ 332 338
+ 55 339
= 0 272
= 272 0
+ 335 1
+ 334 343
+ 333 344
+ 332 345
+ 51 346
* 1 8
* 1 96
+ 349 336
+ 195 350
+ 348 351
+ 55 352
+ 347 353
+ 346 352
= 355 339
+ 1 54
= 357 54
* 54 111
* 1 203
+ 360 1
+ 359 361
+ 334 362
+ 333 363
+ 360 54
+ 335 365
+ 349 366
+ 195 367
+ 364 368
+ 359 365
+ 334 370
+ 333 371
= 369 372
+ 51 364
+ 55 368
+ 374 375
+ 55 372
= 376 377
imp 373 378
imp 358 379
* 54 203
* 1 202
+ 382 1
+ 381 383
+ 359 384
+ 334 385
+ 382 54
+ 360 387
+ 335 388
+ 349 389
+ 386 390
= 391 8
+ 51 386
+ 55 390
+ 393 394
+ 55 8
= 395 396
imp 392 397
imp 358 398
all 399
= 357 20
* 54 202
v n7
* 1 403
+ 404 1
+ 402 405
+ 381 406
+ 359 407
+ 404 54
+ 382 409
+ 360 410
+ 335 411
+ 408 412
= 413 8
+ 51 408
+ 55 412
+ 415 416
= 417 213
imp 414 418
imp 401 419
all 420
all 421
* 54 403
v n8
* 1 424
+ 425 1
+ 423 426
+ 402 427
+ 381 428
+ 429 96
= 430 8
+ 51 429
+ 55 96
+ 432 433
= 434 213
imp 431 435
imp 401 436
all 437
all 438
all 439
+ 51 111
+ 441 433
= 442 213
imp 207 443
imp 401 444
all 445
all 446
all 447
all 448
+ 1 203
= 450 20
+ 441 211
= 452 213
imp 207 453
imp 451 454
all 455
all 456
all 457
all 458
all 459
spec 222 1 253
spec 460 54 461
spec 449 346 462
spec 440 352 463
spec 422 54 464
spec 400 339 465
spec 380 0 466
spec 6 54 253
mp 358 467 468
+ 345 351
= 470 338
+ 54 1
= 472 54
+ 363 367
= 474 371
+ 55 363
+ 51 367
+ 476 477
+ 55 371
= 478 479
imp 475 480
imp 473 481
+ 385 389
= 483 8
+ 55 385
+ 51 389
+ 485 486
= 487 396
imp 484 488
imp 473 489
all 490
= 472 20
+ 407 411
= 493 8
+ 55 407
+ 51 411
+ 495 496
= 497 213
imp 494 498
imp 492 499
all 500
all 501
+ 428 96
= 503 8
+ 55 428
+ 51 96
+ 505 506
= 507 213
imp 504 508
imp 492 509
all 510
all 511
all 512
+ 55 111
+ 514 506
= 515 213
imp 207 516
imp 492 517
all 518
all 519
all 520
all 521
+ 54 203
= 523 20
+ 514 211
= 525 213
imp 207 526
imp 524 527
all 528
all 529
all 530
all 531
all 532
spec 222 54 253
spec 533 1 534
spec 522 345 535
spec 513 351 536
spec 502 54 537
spec 491 338 538
spec 482 8 539
spec 3 54 253
mp 473 540 541
+ 344 350
= 543 337
+ 362 366
= 545 370
+ 55 362
+ 51 366
+ 547 548
+ 55 370
= 549 550
imp 546 551
imp 473 552
+ 384 388
= 554 8
+ 55 384
+ 51 388
+ 556 557
= 558 396
imp 555 559
imp 473 560
all 561
+ 406 410
= 563 8
+ 55 406
+ 51 410
+ 565 566
= 567 213
imp 564 568
imp 492 569
all 570
all 571
+ 427 96
= 573 8
+ 55 427
+ 575 506
= 576 213
imp 574 577
imp 492 578
all 579
all 580
all 581
spec 522 344 535
spec 582 350 583
spec 572 54 584
spec 562 337 585
spec 553 20 586
mp 473 587 541
+ 343 336
= 589 336
+ 361 365
= 591 365
+ 55 361
+ 51 365
+ 593 594
+ 55 365
= 595 596
imp 592 597
imp 473 598
+ 383 387
= 600 8
+ 55 383
+ 51 387
+ 602 603
= 604 396
imp 601 605
imp 473 606
all 607
+ 405 409
= 609 8
+ 55 405
+ 51 409
+ 611 612
= 613 213
imp 610 614
imp 492 615
all 616
all 617
+ 426 96
= 619 8
+ 55 426
+ 621 506
= 622 213
imp 620 623
imp 492 624
all 625
all 626
all 627
spec 522 343 535
spec 628 336 629
spec 618 54 630
spec 608 336 631
spec 599 96 632
mp 473 633 541
+ 1 1
= 635 1
+ 51 1
+ 51 54
+ 637 638
= 639 638
imp 358 640
imp 636 641
= 357 8
+ 51 8
= 639 644
imp 643 645
imp 636 646
all 647
= 635 20
= 639 213
imp 643 650
imp 649 651
all 652
all 653
+ 1 96
= 655 8
+ 637 506
= 657 213
imp 656 658
imp 649 659
all 660
all 661
all 662
+ 441 506
= 664 213
imp 207 665
imp 649 666
all 667
all 668
all 669
all 670
spec 460 1 461
spec 671 1 672
spec 663 54 673
spec 654 1 674
spec 648 54 675
spec 642 111 676
spec 3 1 253
mp 636 677 678
mp 358 679 468
mp 590 634 680
mp 544 588 681
mp 471 542 682
mp 356 469 683
= 147 353
= 321 347
+ 348 364
= 271 687
= 9 0
+ 687 0
= 272 690
imp 689 691
imp 688 692
= 288 8
= 130 0
= 289 11
imp 695 696
imp 694 697
all 698
+ 202 111
+ 700 203
= 701 8
+ 701 20
= 703 11
imp 183 704
imp 702 705
all 706
all 707
spec 190 321 253
spec 708 147 709
spec 699 347 710
spec 693 353 711
= 271 0
+ 195 344
+ 332 714
+ 51 715
+ 349 343
+ 333 717
+ 348 718
+ 51 719
+ 716 720
+ 715 719
= 722 346
+ 349 362
+ 333 724
+ 335 361
+ 334 726
+ 195 727
+ 725 728
= 729 364
+ 51 725
+ 51 728
+ 731 732
= 733 374
imp 730 734
imp 636 735
+ 335 384
+ 334 737
+ 360 383
+ 359 739
+ 349 740
+ 738 741
= 742 8
+ 51 738
+ 51 741
+ 744 745
= 746 644
imp 743 747
imp 636 748
all 749
+ 360 406
+ 359 751
+ 382 405
+ 381 753
+ 335 754
+ 752 755
= 756 8
+ 51 752
+ 51 755
+ 758 759
= 760 213
imp 757 761
imp 649 762
all 763
all 764
+ 382 427
+ 381 766
+ 767 96
= 768 8
+ 51 767
+ 770 506
= 771 213
imp 769 772
imp 649 773
all 774
all 775
all 776
spec 671 715 672
spec 777 719 778
spec 765 1 779
spec 750 346 780
spec 736 0 781
mp 636 782 678
+ 714 718
= 784 345
+ 724 727
= 786 363
+ 55 724
+ 51 727
+ 788 789
= 790 476
imp 787 791
imp 473 792
+ 737 740
= 794 8
+ 55 737
+ 51 740
+ 796 797
= 798 396
imp 795 799
imp 473 800
all 801
+ 751 754
= 803 8
+ 55 751
+ 51 754
+ 805 806
= 807 213
imp 804 808
imp 492 809
all 810
all 811
+ 766 96
= 813 8
+ 55 766
+ 815 506
= 816 213
imp 814 817
imp 492 818
all 819
all 820
all 821
spec 522 714 535
spec 822 718 823
spec 812 54 824
spec 802 345 825
spec 793 8 826
mp 473 827 541
+ 344 717
= 829 344
+ 362 726
= 831 362
+ 51 362
+ 55 726
+ 833 834
= 835 547
imp 832 836
imp 358 837
+ 384 739
= 839 8
+ 51 384
+ 55 739
+ 841 842
= 843 396
imp 840 844
imp 358 845
all 846
+ 406 753
= 848 8
+ 51 406
+ 55 753
+ 850 851
= 852 213
imp 849 853
imp 401 854
all 855
all 856
+ 51 427
+ 858 433
= 859 213
imp 574 860
imp 401 861
all 862
all 863
all 864
spec 449 344 462
spec 865 717 866
spec 857 54 867
spec 847 344 868
spec 838 20 869
mp 358 870 468
+ 343 343
= 872 343
+ 361 361
= 874 361
+ 51 361
+ 593 876
= 877 593
imp 875 878
imp 473 879
+ 383 383
= 881 8
+ 51 383
+ 602 883
= 884 396
imp 882 885
imp 473 886
all 887
+ 405 405
= 889 8
+ 51 405
+ 611 891
= 892 213
imp 890 893
imp 492 894
all 895
all 896
spec 628 343 629
spec 897 54 898
spec 888 343 899
spec 880 96 900
mp 473 901 541
+ 637 637
= 903 637
imp 636 904
imp 636 905
= 635 8
= 903 644
imp 907 908
imp 636 909
all 910
= 903 213
imp 907 912
imp 649 913
all 914
all 915
spec 663 1 673
spec 916 1 917
spec 911 1 918
spec 906 111 919
mp 636 920 678
mp 636 921 678
mp 873 902 922
mp 830 871 923
mp 785 828 924
mp 723 783 925
= 20 720
= 119 716
+ 348 725
= 117 929
= 96 0
+ 929 0
= 271 932
imp 931 933
imp 930 934
= 287 8
= 111 0
= 288 11
imp 937 938
imp 936 939
all 940
= 700 8
+ 700 20
= 943 11
imp 183 944
imp 942 945
all 946
all 947
spec 190 119 253
spec 948 20 949
spec 941 716 950
spec 935 720 951
= 117 0
+ 348 714
+ 51 954
+ 195 717
+ 332 956
+ 51 957
+ 955 958
+ 954 957
= 960 715
+ 195 724
+ 349 726
+ 333 963
+ 962 964
= 965 725
+ 51 962
+ 51 964
+ 967 968
= 969 731
imp 966 970
imp 636 971
+ 349 737
+ 335 739
+ 334 974
+ 973 975
= 976 8
+ 51 973
+ 51 975
+ 978 979
= 980 644
imp 977 981
imp 636 982
all 983
+ 335 751
+ 360 753
+ 359 986
+ 985 987
= 988 8
+ 51 985
+ 51 987
+ 990 991
= 992 213
imp 989 993
imp 649 994
all 995
all 996
+ 360 766
+ 998 96
= 999 8
+ 51 998
+ 1001 506
= 1002 213
imp 1000 1003
imp 649 1004
all 1005
all 1006
all 1007
spec 671 954 672
spec 1008 957 1009
spec 997 1 1010
spec 984 715 1011
spec 972 0 1012
mp 636 1013 678
+ 714 956
= 1015 714
+ 724 963
= 1017 724
+ 51 724
+ 55 963
+ 1019 1020
= 1021 788
imp 1018 1022
imp 358 1023
+ 737 974
= 1025 8
+ 51 737
+ 55 974
+ 1027 1028
= 1029 396
imp 1026 1030
imp 358 1031
all 1032
+ 751 986
= 1034 8
+ 51 751
+ 55 986
+ 1036 1037
= 1038 213
imp 1035 1039
imp 401 1040
all 1041
all 1042
+ 51 766
+ 1044 433
= 1045 213
imp 814 1046
imp 401 1047
all 1048
all 1049
all 1050
spec 449 714 462
spec 1051 956 1052
spec 1043 54 1053
spec 1033 714 1054
spec 1024 8 1055
mp 358 1056 468
+ 51 726
+ 833 1058
= 1059 833
imp 832 1060
imp 636 1061
+ 51 739
+ 841 1063
= 1064 644
imp 840 1065
imp 636 1066
all 1067
+ 51 753
+ 850 1069
= 1070 213
imp 849 1071
imp 649 1072
all 1073
all 1074
+ 858 506
= 1076 213
imp 574 1077
imp 649 1078
all 1079
all 1080
all 1081
spec 671 344 672
spec 1082 717 1083
spec 1075 1 1084
spec 1068 344 1085
spec 1062 20 1086
mp 636 1087 678
mp 830 1088 923
mp 1016 1057 1089
mp 961 1014 1090
= 8 958
= 96 955
+ 348 962
= 111 1094
+ 1094 0
= 117 1096
imp 183 1097
imp 1095 1098
= 203 8
= 287 11
imp 931 1101
imp 1100 1102
all 1103
= 202 8
+ 202 20
= 1106 11
imp 183 1107
imp 1105 1108
all 1109
all 1110
spec 190 96 253
spec 1111 8 1112
spec 1104 955 1113
spec 1099 958 1114
= 0 1094
= 1094 0
spec 6 96 253
+ 1 954
+ 1 962
= 1120 5
= 962 0
+ 1 714
+ 1 724
= 1124 5
= 724 0
+ 1 344
+ 1 362
= 1128 5
= 362 0
+ 96 1
add0 96
law 1132
+ 96 343
+ 111 361
= 1135 112
= 361 0
add0 1
law 1138
= 361 2
spec 52 111 253
refl 343
law 1142
subst 1140 335 1 1141 1143
subst 1137 635 1 1139 1144
refl 1134
law 1146
subst 1136 343 1 1145 1147
+ 0 361
= 362 1149
spec 56 96 253
refl 344
law 1152
subst 1150 334 96 1151 1153
subst 1130 1134 1131 1148 1154
subst 1130 1131 96 1133 1155
refl 1127
law 1157
subst 1129 344 96 1156 1158
+ 0 362
= 724 1160
spec 52 20 253
refl 714
law 1163
subst 1161 195 1 1162 1164
subst 1126 1127 655 1159 1165
subst 1126 655 96 1118 1166
refl 1123
law 1168
subst 1125 714 96 1167 1169
+ 0 724
= 962 1171
spec 52 8 253
refl 954
law 1174
subst 1172 348 1 1173 1175
subst 1122 1123 655 1170 1176
subst 1122 655 96 1118 1177
refl 1119
law 1179
subst 1121 954 96 1178 1180
+ 0 962
= 1094 1182
spec 52 0 253
refl 955
law 1185
subst 1183 51 1 1184 1186
subst 1117 1119 655 1181 1187
subst 1117 655 96 1118 1188
subst 1116 955 96 1189 1186
mp 1093 1115 1190
+ 348 964
= 0 1192
= 1192 0
+ 1 8
spec 6 8 253
+ 1 957
+ 1 964
= 1198 5
= 964 0
+ 8 1
add0 8
law 1202
+ 8 956
+ 20 963
= 1205 28
= 963 0
+ 1 717
+ 1 726
= 1209 5
= 726 0
+ 1 343
+ 1 361
= 1213 5
refl 1212
law 1215
subst 1214 343 1 1145 1216
= 726 1149
spec 52 96 253
refl 717
law 1220
subst 1218 349 1 1219 1221
subst 1211 1212 635 1217 1222
subst 1211 635 1 1139 1223
refl 1208
law 1225
subst 1210 717 1 1224 1226
+ 0 726
= 963 1228
refl 956
law 1230
subst 1229 195 1 1162 1231
subst 1207 1208 635 1227 1232
subst 1207 635 1 1139 1233
refl 1204
law 1235
subst 1206 956 1 1234 1236
+ 0 963
= 964 1238
spec 56 8 253
refl 957
law 1241
subst 1239 332 8 1240 1242
subst 1200 1204 1201 1237 1243
subst 1200 1201 8 1203 1244
refl 1197
law 1246
subst 1199 957 8 1245 1247
+ 0 964
= 1192 1249
refl 958
law 1251
subst 1250 51 1 1184 1252
subst 1194 1197 1195 1248 1253
subst 1194 1195 8 1196 1254
subst 1193 958 8 1255 1252
mp 1092 1191 1256
subst 953 959 716 1091 1257
mp 928 952 1258
+ 348 728
= 0 1260
= 1260 0
+ 1 20
spec 6 20 253
+ 1 719
+ 1 728
= 1266 5
= 728 0
+ 1 718
+ 1 727
= 1270 5
= 727 0
+ 20 1
add0 20
law 1274
+ 20 717
+ 96 726
= 1277 97
refl 1276
law 1279
subst 1278 717 1 1224 1280
= 727 1228
spec 56 20 253
refl 718
law 1284
subst 1282 333 20 1283 1285
subst 1272 1276 1273 1281 1286
subst 1272 1273 20 1275 1287
refl 1269
law 1289
subst 1271 718 20 1288 1290
+ 0 727
= 728 1292
refl 719
law 1294
subst 1293 348 1 1173 1295
subst 1268 1269 1263 1291 1296
subst 1268 1263 20 1264 1297
refl 1265
law 1299
subst 1267 719 20 1298 1300
+ 0 728
= 1260 1302
refl 720
law 1304
subst 1303 51 1 1184 1305
subst 1262 1265 1263 1301 1306
subst 1262 1263 20 1264 1307
subst 1261 720 20 1308 1305
mp 927 1259 1309
subst 713 721 347 926 1310
mp 686 712 1311
+ 54 8
= 1313 0
+ 51 352
+ 348 956
+ 55 1316
+ 1315 1317
+ 352 1316
= 1319 352
+ 195 963
+ 368 1321
= 1322 368
+ 51 368
+ 55 1321
+ 1324 1325
= 1326 375
imp 1323 1327
imp 358 1328
+ 349 974
+ 390 1330
= 1331 8
+ 51 390
+ 55 1330
+ 1333 1334
= 1335 396
imp 1332 1336
imp 358 1337
all 1338
+ 335 986
+ 412 1340
= 1341 8
+ 51 412
+ 55 1340
+ 1343 1344
= 1345 213
imp 1342 1346
imp 401 1347
all 1348
all 1349
+ 425 54
+ 404 1351
+ 382 1352
+ 360 1353
+ 1354 96
= 1355 8
+ 51 1354
+ 1357 433
= 1358 213
imp 1356 1359
imp 401 1360
all 1361
all 1362
all 1363
spec 449 352 462
spec 1364 1316 1365
spec 1350 54 1366
spec 1339 352 1367
spec 1329 0 1368
mp 358 1369 468
+ 351 956
= 1371 351
+ 367 963
= 1373 367
+ 51 963
+ 477 1375
= 1376 477
imp 1374 1377
imp 636 1378
+ 389 974
= 1380 8
+ 51 974
+ 486 1382
= 1383 644
imp 1381 1384
imp 636 1385
all 1386
+ 411 986
= 1388 8
+ 51 986
+ 496 1390
= 1391 213
imp 1389 1392
imp 649 1393
all 1394
all 1395
+ 1353 96
= 1397 8
+ 51 1353
+ 1399 506
= 1400 213
imp 1398 1401
imp 649 1402
all 1403
all 1404
all 1405
spec 671 351 672
spec 1406 956 1407
spec 1396 1 1408
spec 1387 351 1409
spec 1379 8 1410
mp 636 1411 678
+ 350 717
= 1413 350
+ 366 726
= 1415 366
+ 548 1058
= 1417 548
imp 1416 1418
imp 636 1419
+ 388 739
= 1421 8
+ 557 1063
= 1423 644
imp 1422 1424
imp 636 1425
all 1426
+ 410 753
= 1428 8
+ 566 1069
= 1430 213
imp 1429 1431
imp 649 1432
all 1433
all 1434
+ 1352 96
= 1436 8
+ 51 1352
+ 1438 506
= 1439 213
imp 1437 1440
imp 649 1441
all 1442
all 1443
all 1444
spec 671 350 672
spec 1445 717 1446
spec 1435 1 1447
spec 1427 350 1448
spec 1420 20 1449
mp 636 1450 678
+ 336 343
= 1452 336
+ 365 361
= 1454 365
+ 594 876
= 1456 594
imp 1455 1457
imp 636 1458
+ 387 383
= 1460 8
+ 603 883
= 1462 644
imp 1461 1463
imp 636 1464
all 1465
+ 409 405
= 1467 8
+ 612 891
= 1469 213
imp 1468 1470
imp 649 1471
all 1472
all 1473
+ 1351 96
= 1475 8
+ 51 1351
+ 1477 506
= 1478 213
imp 1476 1479
imp 649 1480
all 1481
all 1482
all 1483
spec 671 336 672
spec 1484 343 1485
spec 1474 1 1486
spec 1466 336 1487
spec 1459 96 1488
mp 636 1489 678
+ 638 637
= 1491 638
imp 473 1492
imp 636 1493
= 472 8
= 1491 644
imp 1495 1496
imp 636 1497
all 1498
= 1491 213
imp 1495 1500
imp 649 1501
all 1502
all 1503
+ 54 96
= 1505 8
+ 638 506
= 1507 213
imp 1506 1508
imp 649 1509
all 1510
all 1511
all 1512
spec 671 54 672
spec 1513 1 1514
spec 1504 1 1515
spec 1499 54 1516
spec 1494 111 1517
mp 636 1518 678
mp 473 1519 541
mp 1453 1490 1520
mp 1414 1451 1521
mp 1372 1412 1522
mp 1320 1370 1523
= 0 1317
= 54 1315
+ 348 368
= 54 1527
+ 1527 0
= 1313 1529
imp 88 1530
imp 1528 1531
= 54 8
+ 54 20
= 1534 11
imp 183 1535
imp 1533 1536
all 1537
all 1538
spec 190 54 253
spec 1539 0 1540
spec 1538 1315 1541
spec 1532 1317 1542
= 54 352
= 54 0
+ 348 0
= 54 1546
imp 1545 1547
spec 200 0 253
spec 199 54 1549
spec 1548 352 1550
= 54 351
= 54 196
imp 1545 1553
+ 349 0
= 8 1555
imp 88 1556
all 1557
spec 200 8 253
spec 1558 54 1559
spec 1554 351 1560
= 54 350
= 54 1555
imp 1545 1563
+ 335 0
= 8 1565
imp 88 1566
all 1567
spec 200 20 253
spec 1568 54 1569
spec 1564 350 1570
= 54 336
= 54 1565
imp 1545 1573
+ 360 0
= 8 1575
imp 88 1576
all 1577
spec 200 96 253
spec 1578 54 1579
spec 1574 336 1580
= 54 54
= 54 1575
imp 1545 1583
+ 382 0
= 8 1585
imp 88 1586
all 1587
spec 200 111 253
spec 1588 54 1589
spec 1584 54 1590
refl 54
law 1592
mp 1582 1591 1593
mp 1572 1581 1594
mp 1562 1571 1595
mp 1552 1561 1596
mp 1544 1551 1597
mp 1526 1543 1598
+ 332 1321
= 0 1600
= 1600 0
add0 0
law 1603
+ 0 1316
+ 8 1321
= 1606 11
= 1321 0
+ 1 956
+ 1 963
= 1610 5
refl 1609
law 1612
subst 1611 956 1 1234 1613
= 1321 1238
refl 1316
law 1616
subst 1615 348 1 1173 1617
subst 1608 1609 635 1614 1618
subst 1608 635 1 1139 1619
refl 1605
law 1621
subst 1607 1316 1 1620 1622
+ 0 1321
= 1600 1624
spec 56 0 253
refl 1317
law 1627
subst 1625 55 0 1626 1628
subst 1602 1605 2 1623 1629
subst 1602 2 0 1604 1630
subst 1601 1317 0 1631 1628
mp 1525 1599 1632
subst 1314 1318 353 1524 1633
spec 193 0 253
subst 689 192 353 1634 1635
mp 685 1312 1636
subst 342 354 340 684 1637
refl 322
law 1639
subst 341 322 340 1638 1640
+ 51 1316
+ 340 1642
+ 339 1316
= 1644 339
+ 372 1321
= 1646 372
+ 51 1321
+ 377 1648
= 1649 377
imp 1647 1650
imp 473 1651
+ 381 387
+ 359 1653
+ 334 1654
+ 1655 1330
= 1656 8
+ 55 1655
+ 51 1330
+ 1658 1659
= 1660 396
imp 1657 1661
imp 473 1662
all 1663
+ 402 409
+ 381 1665
+ 359 1666
+ 1667 1340
= 1668 8
+ 55 1667
+ 51 1340
+ 1670 1671
= 1672 213
imp 1669 1673
imp 492 1674
all 1675
all 1676
+ 423 1351
+ 402 1678
+ 381 1679
+ 1680 96
= 1681 8
+ 55 1680
+ 1683 506
= 1684 213
imp 1682 1685
imp 492 1686
all 1687
all 1688
all 1689
spec 522 339 535
spec 1690 1316 1691
spec 1677 54 1692
spec 1664 339 1693
spec 1652 0 1694
mp 473 1695 541
+ 338 956
= 1697 338
+ 371 963
= 1699 371
+ 479 1375
= 1701 479
imp 1700 1702
imp 473 1703
+ 1654 974
= 1705 8
+ 55 1654
+ 1707 1382
= 1708 396
imp 1706 1709
imp 473 1710
all 1711
+ 1666 986
= 1713 8
+ 55 1666
+ 1715 1390
= 1716 213
imp 1714 1717
imp 492 1718
all 1719
all 1720
+ 1679 96
= 1722 8
+ 55 1679
+ 1724 506
= 1725 213
imp 1723 1726
imp 492 1727
all 1728
all 1729
all 1730
spec 522 338 535
spec 1731 956 1732
spec 1721 54 1733
spec 1712 338 1734
spec 1704 8 1735
mp 473 1736 541
+ 337 717
= 1738 337
+ 370 726
= 1740 370
+ 550 1058
= 1742 550
imp 1741 1743
imp 473 1744
+ 1653 739
= 1746 8
+ 55 1653
+ 1748 1063
= 1749 396
imp 1747 1750
imp 473 1751
all 1752
+ 1665 753
= 1754 8
+ 55 1665
+ 1756 1069
= 1757 213
imp 1755 1758
imp 492 1759
all 1760
all 1761
+ 1678 96
= 1763 8
+ 55 1678
+ 1765 506
= 1766 213
imp 1764 1767
imp 492 1768
all 1769
all 1770
all 1771
spec 522 337 535
spec 1772 717 1773
spec 1762 54 1774
spec 1753 337 1775
spec 1745 20 1776
mp 473 1777 541
+ 596 876
= 1779 596
imp 1455 1780
imp 473 1781
+ 55 387
+ 1783 883
= 1784 396
imp 1461 1785
imp 473 1786
all 1787
+ 55 409
+ 1789 891
= 1790 213
imp 1468 1791
imp 492 1792
all 1793
all 1794
+ 55 1351
+ 1796 506
= 1797 213
imp 1476 1798
imp 492 1799
all 1800
all 1801
all 1802
spec 522 336 535
spec 1803 343 1804
spec 1795 54 1805
spec 1788 336 1806
spec 1782 96 1807
mp 473 1808 541
mp 1453 1809 1520
mp 1739 1778 1810
mp 1698 1737 1811
mp 1645 1696 1812
= 1 1642
= 323 340
+ 332 372
= 261 1816
= 1 0
+ 1816 0
= 330 1819
imp 1818 1820
imp 1817 1821
= 285 8
+ 285 1
= 1824 11
imp 1818 1825
imp 1823 1826
all 1827
= 308 8
+ 308 20
= 1830 11
imp 183 1831
imp 1829 1832
all 1833
all 1834
spec 190 323 253
spec 1835 1 1836
spec 1828 340 1837
spec 1822 1642 1838
= 261 0
+ 54 269
+ 54 260
= 1842 0
+ 55 346
+ 1315 1844
+ 352 346
= 1846 339
+ 368 364
= 1848 372
+ 55 364
+ 1324 1850
= 1851 377
imp 1849 1852
imp 358 1853
+ 390 386
= 1855 8
+ 55 386
+ 1333 1857
= 1858 396
imp 1856 1859
imp 358 1860
all 1861
+ 412 408
= 1863 8
+ 55 408
+ 1343 1865
= 1866 213
imp 1864 1867
imp 401 1868
all 1869
all 1870
spec 1364 346 1365
spec 1871 54 1872
spec 1862 339 1873
spec 1854 0 1874
mp 358 1875 468
+ 351 345
= 1877 338
+ 367 363
= 1879 371
+ 477 476
= 1881 479
imp 1880 1882
imp 358 1883
+ 389 385
= 1885 8
+ 486 485
= 1887 396
imp 1886 1888
imp 358 1889
all 1890
+ 411 407
= 1892 8
+ 496 495
= 1894 213
imp 1893 1895
imp 401 1896
all 1897
all 1898
+ 1399 433
= 1900 213
imp 1398 1901
imp 401 1902
all 1903
all 1904
all 1905
spec 449 351 462
spec 1906 345 1907
spec 1899 54 1908
spec 1891 338 1909
spec 1884 8 1910
mp 358 1911 468
+ 350 344
= 1913 337
+ 366 362
= 1915 370
+ 548 547
= 1917 550
imp 1916 1918
imp 358 1919
+ 388 384
= 1921 8
+ 557 556
= 1923 396
imp 1922 1924
imp 358 1925
all 1926
+ 410 406
= 1928 8
+ 566 565
= 1930 213
imp 1929 1931
imp 401 1932
all 1933
all 1934
+ 1438 433
= 1936 213
imp 1437 1937
imp 401 1938
all 1939
all 1940
all 1941
spec 449 350 462
spec 1942 344 1943
spec 1935 54 1944
spec 1927 337 1945
spec 1920 20 1946
mp 358 1947 468
+ 594 593
= 1949 596
imp 1455 1950
imp 358 1951
+ 603 602
= 1953 396
imp 1461 1954
imp 358 1955
all 1956
+ 612 611
= 1958 213
imp 1468 1959
imp 401 1960
all 1961
all 1962
+ 1477 433
= 1964 213
imp 1476 1965
imp 401 1966
all 1967
all 1968
all 1969
spec 449 336 462
spec 1970 343 1971
spec 1963 54 1972
spec 1957 336 1973
spec 1952 96 1974
mp 358 1975 468
mp 1453 1976 1520
mp 1914 1948 1977
mp 1878 1912 1978
mp 1847 1876 1979
= 269 1844
= 260 0
= 1842 1529
imp 1982 1983
imp 1528 1984
= 284 0
+ 54 284
= 1987 11
imp 1986 1988
imp 1533 1989
all 1990
spec 1539 269 1540
spec 1991 1315 1992
spec 1985 1844 1993
mp 1526 1994 1598
+ 348 345
+ 55 1996
+ 1997 958
+ 1996 957
= 1999 346
+ 195 363
+ 2001 964
= 2002 364
+ 55 2001
+ 2004 968
= 2005 1850
imp 2003 2006
imp 473 2007
+ 349 385
+ 2009 975
= 2010 8
+ 55 2009
+ 2012 979
= 2013 396
imp 2011 2014
imp 473 2015
all 2016
+ 335 407
+ 2018 987
= 2019 8
+ 55 2018
+ 2021 991
= 2022 213
imp 2020 2023
imp 492 2024
all 2025
all 2026
+ 360 428
+ 2028 96
= 2029 8
+ 55 2028
+ 2031 506
= 2032 213
imp 2030 2033
imp 492 2034
all 2035
all 2036
all 2037
spec 522 1996 535
spec 2038 957 2039
spec 2027 54 2040
spec 2017 346 2041
spec 2008 0 2042
mp 473 2043 541
+ 345 956
= 2045 345
+ 363 963
= 2047 363
+ 51 363
+ 2049 1020
= 2050 476
imp 2048 2051
imp 358 2052
+ 385 974
= 2054 8
+ 51 385
+ 2056 1028
= 2057 396
imp 2055 2058
imp 358 2059
all 2060
+ 407 986
= 2062 8
+ 51 407
+ 2064 1037
= 2065 213
imp 2063 2066
imp 401 2067
all 2068
all 2069
+ 51 428
+ 2071 433
= 2072 213
imp 504 2073
imp 401 2074
all 2075
all 2076
all 2077
spec 449 345 462
spec 2078 956 2079
spec 2070 54 2080
spec 2061 345 2081
spec 2053 8 2082
mp 358 2083 468
+ 547 1058
= 2085 547
imp 832 2086
imp 473 2087
+ 556 1063
= 2089 396
imp 840 2090
imp 473 2091
all 2092
+ 565 1069
= 2094 213
imp 849 2095
imp 492 2096
all 2097
all 2098
spec 582 717 583
spec 2099 54 2100
spec 2093 344 2101
spec 2088 20 2102
mp 473 2103 541
mp 830 2104 923
mp 2046 2084 2105
mp 2000 2044 2106
= 268 1997
+ 332 2001
= 259 2109
+ 2109 0
= 260 2111
imp 183 2112
imp 2110 2113
= 283 8
= 284 11
imp 931 2116
imp 2115 2117
all 2118
= 306 8
+ 306 20
= 2121 11
imp 183 2122
imp 2120 2123
all 2124
all 2125
spec 190 268 253
spec 2126 8 2127
spec 2119 1997 2128
spec 2114 958 2129
= 259 0
+ 51 1996
+ 2132 1317
+ 1996 1316
= 2134 1996
+ 2001 1321
= 2136 2001
+ 51 2001
+ 2138 1325
= 2139 2004
imp 2137 2140
imp 358 2141
+ 2009 1330
= 2143 8
+ 51 2009
+ 2145 1334
= 2146 396
imp 2144 2147
imp 358 2148
all 2149
+ 2018 1340
= 2151 8
+ 51 2018
+ 2153 1344
= 2154 213
imp 2152 2155
imp 401 2156
all 2157
all 2158
+ 51 2028
+ 2160 433
= 2161 213
imp 2030 2162
imp 401 2163
all 2164
all 2165
all 2166
spec 449 1996 462
spec 2167 1316 2168
spec 2159 54 2169
spec 2150 1996 2170
spec 2142 0 2171
mp 358 2172 468
+ 2049 1375
= 2174 2049
imp 2048 2175
imp 636 2176
+ 2056 1382
= 2178 644
imp 2055 2179
imp 636 2180
all 2181
+ 2064 1390
= 2183 213
imp 2063 2184
imp 649 2185
all 2186
all 2187
+ 2071 506
= 2189 213
imp 504 2190
imp 649 2191
all 2192
all 2193
all 2194
spec 671 345 672
spec 2195 956 2196
spec 2188 1 2197
spec 2182 345 2198
spec 2177 8 2199
mp 636 2200 678
mp 2046 2201 2105
mp 2135 2173 2202
= 267 2132
+ 348 2001
= 258 2205
+ 2205 0
= 259 2207
imp 88 2208
imp 2206 2209
= 282 8
= 283 11
imp 183 2212
imp 2211 2213
all 2214
= 305 8
+ 305 20
= 2217 11
imp 183 2218
imp 2216 2219
all 2220
all 2221
spec 190 267 253
spec 2222 0 2223
spec 2215 2132 2224
spec 2210 1317 2225
= 258 0
+ 720 955
+ 719 954
= 2229 1996
+ 728 962
= 2231 2001
+ 732 967
= 2233 2138
imp 2232 2234
imp 636 2235
+ 741 973
= 2237 8
+ 745 978
= 2239 644
imp 2238 2240
imp 636 2241
all 2242
+ 755 985
= 2244 8
+ 759 990
= 2246 213
imp 2245 2247
imp 649 2248
all 2249
all 2250
+ 404 426
+ 402 2252
+ 360 2253
+ 2254 96
= 2255 8
+ 51 2254
+ 2257 506
= 2258 213
imp 2256 2259
imp 649 2260
all 2261
all 2262
all 2263
spec 671 719 672
spec 2264 954 2265
spec 2251 1 2266
spec 2243 1996 2267
spec 2236 0 2268
mp 636 2269 678
+ 718 714
= 2271 345
+ 727 724
= 2273 363
+ 789 1019
= 2275 2049
imp 2274 2276
imp 636 2277
+ 740 737
= 2279 8
+ 797 1027
= 2281 644
imp 2280 2282
imp 636 2283
all 2284
+ 754 751
= 2286 8
+ 806 1036
= 2288 213
imp 2287 2289
imp 649 2290
all 2291
all 2292
+ 2253 96
= 2294 8
+ 51 2253
+ 2296 506
= 2297 213
imp 2295 2298
imp 649 2299
all 2300
all 2301
all 2302
spec 671 718 672
spec 2303 714 2304
spec 2293 1 2305
spec 2285 345 2306
spec 2278 8 2307
mp 636 2308 678
+ 717 344
= 2310 344
+ 726 362
= 2312 362
+ 834 833
= 2314 547
imp 2313 2315
imp 473 2316
+ 739 384
= 2318 8
+ 842 841
= 2320 396
imp 2319 2321
imp 473 2322
all 2323
+ 753 406
= 2325 8
+ 851 850
= 2327 213
imp 2326 2328
imp 492 2329
all 2330
all 2331
+ 2252 96
= 2333 8
+ 55 2252
+ 2335 506
= 2336 213
imp 2334 2337
imp 492 2338
all 2339
all 2340
all 2341
spec 522 717 535
spec 2342 344 2343
spec 2332 54 2344
spec 2324 344 2345
spec 2317 20 2346
mp 473 2347 541
+ 876 593
= 2349 593
imp 875 2350
imp 358 2351
+ 883 602
= 2353 396
imp 882 2354
imp 358 2355
all 2356
+ 891 611
= 2358 213
imp 890 2359
imp 401 2360
all 2361
all 2362
+ 51 426
+ 2364 433
= 2365 213
imp 620 2366
imp 401 2367
all 2368
all 2369
all 2370
spec 449 343 462
spec 2371 343 2372
spec 2363 54 2373
spec 2357 343 2374
spec 2352 96 2375
mp 358 2376 468
mp 873 2377 922
mp 2311 2348 2378
mp 2272 2309 2379
mp 2230 2270 2380
= 96 1260
+ 1260 0
= 258 2383
imp 937 2384
imp 2382 2385
= 111 8
= 203 0
= 282 11
imp 2388 2389
imp 2387 2390
all 2391
+ 203 20
= 2393 11
imp 183 2394
imp 1100 2395
all 2396
all 2397
spec 190 20 253
spec 2398 96 2399
spec 2392 720 2400
spec 2386 955 2401
mp 927 2402 1309
mp 1093 2403 1190
subst 2227 2228 2132 2381 2404
mp 2204 2226 2405
mp 1525 2406 1632
subst 2131 2133 1997 2203 2407
mp 2108 2130 2408
mp 1092 2409 1256
subst 1982 1998 1844 2107 2410
mp 1981 1995 2411
subst 1843 1845 340 1980 2412
spec 193 269 253
subst 1840 1841 340 2413 2414
mp 1815 1839 2415
= 1 1316
= 1 1546
imp 1818 2418
spec 199 1 1549
spec 2419 1316 2420
= 1 956
= 1 196
imp 1818 2423
spec 1558 1 1559
spec 2424 956 2425
= 1 717
= 1 1555
imp 1818 2428
spec 1568 1 1569
spec 2429 717 2430
= 1 343
= 1 1565
imp 1818 2433
spec 1578 1 1579
spec 2434 343 2435
= 1 1
= 1 1575
imp 1818 2438
spec 1588 1 1589
spec 2439 1 2440
refl 1
law 2442
mp 2437 2441 2443
mp 2432 2436 2444
mp 2427 2431 2445
mp 2422 2426 2446
mp 2417 2421 2447
mp 1814 2416 2448
subst 331 1643 340 1813 2449
subst 331 340 322 1641 2450
mp 328 329 2451
intro 2452
mp 281 326 2453
+ 271 0
= 2455 259
imp 2456 83
all 2457
imp 2458 83
+ 288 0
= 2460 283
imp 2461 83
all 2462
imp 2463 83
+ 283 8
= 294 2465
imp 2466 83
all 2467
imp 2468 83
imp 166 2469
imp 2464 2470
+ 701 0
= 2472 306
imp 2473 83
all 2474
imp 2475 83
+ 703 0
+ 306 8
= 2477 2478
imp 2479 83
all 2480
imp 2481 83
imp 92 2482
imp 2476 2483
all 2484
+ 403 203
+ 2486 202
+ 2487 0
= 2488 96
imp 2489 83
all 2490
imp 2491 83
+ 2487 20
+ 2493 0
= 2494 119
imp 2495 83
all 2496
imp 2497 83
imp 92 2498
imp 2492 2499
all 2500
all 2501
spec 128 321 253
spec 2502 268 2503
spec 2485 147 2504
spec 2471 8 2505
= 118 258
imp 2507 83
all 2508
imp 2509 83
+ 287 0
= 2511 282
imp 2512 83
all 2513
imp 2514 83
= 112 8
imp 2516 83
all 2517
imp 2518 83
+ 282 8
= 2460 2520
imp 2521 83
all 2522
imp 2523 83
imp 2519 2524
imp 2515 2525
+ 700 0
= 2527 305
imp 2528 83
all 2529
imp 2530 83
+ 943 0
+ 305 8
= 2532 2533
imp 2534 83
all 2535
imp 2536 83
imp 92 2537
imp 2531 2538
all 2539
+ 2486 0
= 2541 96
imp 2542 83
all 2543
imp 2544 83
+ 2486 20
+ 2546 0
= 2547 119
imp 2548 83
all 2549
imp 2550 83
imp 92 2551
imp 2545 2552
all 2553
all 2554
spec 128 119 253
spec 2555 267 2556
spec 2540 20 2557
spec 2526 0 2558
= 28 111
imp 2560 83
all 2561
imp 2562 83
+ 203 0
= 2564 111
imp 2565 83
all 2566
imp 2567 83
+ 111 8
= 2511 2569
imp 2570 83
all 2571
imp 2572 83
imp 105 2573
imp 2568 2574
+ 202 0
= 2576 203
imp 2577 83
all 2578
imp 2579 83
+ 1106 0
+ 203 8
= 2581 2582
imp 2583 83
all 2584
imp 2585 83
imp 92 2586
imp 2580 2587
all 2588
+ 403 0
= 2590 96
imp 2591 83
all 2592
imp 2593 83
+ 403 20
+ 2595 0
= 2596 119
imp 2597 83
all 2598
imp 2599 83
imp 92 2600
imp 2594 2601
all 2602
all 2603
spec 128 96 253
spec 2604 20 2605
spec 2589 8 2606
spec 2575 96 2607
mp 116 2608 253
imp 183 105
spec 94 8 253
spec 2610 96 2611
mp 237 2612 253
mp 2563 2609 2613
mp 2510 2559 2614
imp 931 2519
spec 94 20 253
spec 2616 0 2617
= 0 8
refl 0
law 2620
subst 2619 0 20 253 2621
mp 183 2618 2622
mp 105 2615 2623
mp 2459 2506 2624
mp 174 2625 253
mp 277 2454 2626
mp 266 270 2627
intro 2628
mp 255 257 2629
intro 2630
s 202
+ 2632 0
= 2633 8
imp 2634 83
all 2635
imp 2636 83
imp 2637 83
= 11 202
imp 2639 83
all 2640
imp 2641 83
imp 2638 2642
spec 180 111 253
spec 2643 20 2644
s 287
+ 2646 0
= 2647 287
imp 2648 83
all 2649
imp 2650 83
spec 143 117 253
+ 96 224
+ 2653 0
= 2654 287
imp 2655 83
all 2656
imp 2657 83
= 2647 2653
imp 2659 83
all 2660
imp 2661 83
s 700
+ 2663 0
+ 111 2632
= 2664 2665
imp 2666 83
all 2667
imp 2668 83
+ 2665 0
= 2670 8
imp 2671 83
all 2672
imp 2673 83
= 2664 8
imp 2675 83
all 2676
imp 2677 83
imp 2674 2678
imp 2669 2679
s 2486
+ 2681 0
= 2682 20
imp 2683 83
all 2684
imp 2685 83
= 2682 8
imp 2687 83
all 2688
imp 2689 83
imp 92 2690
imp 2686 2691
all 2692
s 111
+ 20 2694
s 117
spec 109 2696 253
spec 2693 2695 2697
spec 2680 117 2698
+ 2696 1
= 2700 2695
spec 2660 1 253
+ 2646 1
= 2703 0
+ 359 54
+ 349 2705
+ 333 2706
+ 348 2707
+ 51 2708
= 0 2653
= 2653 0
+ 195 2706
+ 348 2712
+ 51 2713
+ 720 2714
+ 719 2713
= 2716 2708
+ 381 54
+ 335 2718
+ 349 2719
+ 195 2720
+ 728 2721
+ 334 2719
+ 195 2723
= 2722 2724
+ 51 2721
+ 732 2726
+ 51 2724
= 2727 2728
imp 2725 2729
imp 636 2730
+ 402 54
+ 360 2732
+ 335 2733
+ 349 2734
+ 741 2735
= 2736 8
+ 51 2735
+ 745 2738
= 2739 644
imp 2737 2740
imp 636 2741
all 2742
+ 423 54
+ 382 2744
+ 360 2745
+ 335 2746
+ 755 2747
= 2748 8
+ 51 2747
+ 759 2750
= 2751 213
imp 2749 2752
imp 649 2753
all 2754
all 2755
spec 2264 2713 2265
spec 2756 1 2757
spec 2743 2708 2758
spec 2731 0 2759
mp 636 2760 678
+ 718 2712
= 2762 2707
+ 727 2720
= 2764 2723
+ 51 2720
+ 789 2766
+ 51 2723
= 2767 2768
imp 2765 2769
imp 636 2770
+ 740 2734
= 2772 8
+ 51 2734
+ 797 2774
= 2775 644
imp 2773 2776
imp 636 2777
all 2778
+ 754 2746
= 2780 8
+ 51 2746
+ 806 2782
= 2783 213
imp 2781 2784
imp 649 2785
all 2786
all 2787
spec 2303 2712 2304
spec 2788 1 2789
spec 2779 2707 2790
spec 2771 8 2791
mp 636 2792 678
+ 717 2706
= 2794 2706
+ 726 2719
= 2796 2719
+ 51 2719
+ 834 2798
+ 55 2719
= 2799 2800
imp 2797 2801
imp 473 2802
+ 739 2733
= 2804 8
+ 51 2733
+ 842 2806
= 2807 396
imp 2805 2808
imp 473 2809
all 2810
+ 753 2745
= 2812 8
+ 51 2745
+ 851 2814
= 2815 213
imp 2813 2816
imp 492 2817
all 2818
all 2819
spec 2342 2706 2343
spec 2820 54 2821
spec 2811 2706 2822
spec 2803 20 2823
mp 473 2824 541
+ 343 2705
= 2826 2705
+ 361 2718
= 2828 2718
+ 51 2718
+ 876 2830
= 2831 2830
imp 2829 2832
imp 636 2833
+ 383 2732
= 2835 8
+ 51 2732
+ 883 2837
= 2838 644
imp 2836 2839
imp 636 2840
all 2841
+ 405 2744
= 2843 8
+ 51 2744
+ 891 2845
= 2846 213
imp 2844 2847
imp 649 2848
all 2849
all 2850
+ 2364 506
= 2852 213
imp 620 2853
imp 649 2854
all 2855
all 2856
all 2857
spec 671 343 672
spec 2858 2705 2859
spec 2851 1 2860
spec 2842 2705 2861
spec 2834 96 2862
mp 636 2863 678
+ 55 54
+ 637 2865
= 2866 2865
imp 358 2867
imp 358 2868
= 2866 396
imp 643 2870
imp 358 2871
all 2872
= 2866 213
imp 643 2874
imp 401 2875
all 2876
all 2877
+ 637 433
= 2879 213
imp 656 2880
imp 401 2881
all 2882
all 2883
all 2884
spec 449 1 462
spec 2885 54 2886
spec 2878 54 2887
spec 2873 54 2888
spec 2869 111 2889
mp 358 2890 468
mp 358 2891 468
mp 2827 2864 2892
mp 2795 2825 2893
mp 2763 2793 2894
mp 2717 2761 2895
= 2694 2714
= 224 0
= 2653 2383
imp 2898 2899
imp 2382 2900
= 2632 0
= 2665 11
imp 2902 2903
imp 2387 2904
all 2905
spec 2398 2694 2399
spec 2906 720 2907
spec 2901 2714 2908
mp 927 2909 1309
+ 54 111
= 523 0
+ 359 1
+ 349 2913
+ 195 2914
+ 348 2915
+ 51 2916
+ 1315 2917
+ 352 2916
= 2919 2713
+ 381 1
+ 335 2921
+ 349 2922
+ 195 2923
+ 368 2924
= 2925 2721
+ 51 2924
+ 1324 2927
= 2928 2726
imp 2926 2929
imp 636 2930
+ 402 1
+ 360 2932
+ 335 2933
+ 349 2934
+ 390 2935
= 2936 8
+ 51 2935
+ 1333 2938
= 2939 644
imp 2937 2940
imp 636 2941
all 2942
+ 423 1
+ 382 2944
+ 360 2945
+ 335 2946
+ 412 2947
= 2948 8
+ 51 2947
+ 1343 2950
= 2951 213
imp 2949 2952
imp 649 2953
all 2954
all 2955
+ 1357 506
= 2957 213
imp 1356 2958
imp 649 2959
all 2960
all 2961
all 2962
spec 671 352 672
spec 2963 2916 2964
spec 2956 1 2965
spec 2943 2713 2966
spec 2931 0 2967
mp 636 2968 678
+ 351 2915
= 2970 2712
+ 367 2923
= 2972 2720
+ 51 2923
+ 477 2974
= 2975 2766
imp 2973 2976
imp 636 2977
+ 389 2934
= 2979 8
+ 51 2934
+ 486 2981
= 2982 644
imp 2980 2983
imp 636 2984
all 2985
+ 411 2946
= 2987 8
+ 51 2946
+ 496 2989
= 2990 213
imp 2988 2991
imp 649 2992
all 2993
all 2994
spec 1406 2915 1407
spec 2995 1 2996
spec 2986 2712 2997
spec 2978 8 2998
mp 636 2999 678
+ 350 2914
= 3001 2706
+ 366 2922
= 3003 2719
+ 51 2922
+ 548 3005
= 3006 2798
imp 3004 3007
imp 636 3008
+ 388 2933
= 3010 8
+ 51 2933
+ 557 3012
= 3013 644
imp 3011 3014
imp 636 3015
all 3016
+ 410 2945
= 3018 8
+ 51 2945
+ 566 3020
= 3021 213
imp 3019 3022
imp 649 3023
all 3024
all 3025
spec 1445 2914 1446
spec 3026 1 3027
spec 3017 2706 3028
spec 3009 20 3029
mp 636 3030 678
+ 336 2913
= 3032 2705
+ 365 2921
= 3034 2718
+ 51 2921
+ 594 3036
= 3037 2830
imp 3035 3038
imp 636 3039
+ 387 2932
= 3041 8
+ 51 2932
+ 603 3043
= 3044 644
imp 3042 3045
imp 636 3046
all 3047
+ 409 2944
= 3049 8
+ 51 2944
+ 612 3051
= 3052 213
imp 3050 3053
imp 649 3054
all 3055
all 3056
spec 1484 2913 1485
spec 3057 1 3058
spec 3048 2705 3059
spec 3040 96 3060
mp 636 3061 678
+ 55 1
+ 638 3063
= 3064 2865
imp 473 3065
imp 358 3066
= 3064 396
imp 1495 3068
imp 358 3069
all 3070
= 3064 213
imp 1495 3072
imp 401 3073
all 3074
all 3075
+ 638 433
= 3077 213
imp 1506 3078
imp 401 3079
all 3080
all 3081
all 3082
spec 449 54 462
spec 3083 1 3084
spec 3076 54 3085
spec 3071 54 3086
spec 3067 111 3087
mp 358 3088 468
mp 473 3089 541
mp 3033 3062 3090
mp 3002 3031 3091
mp 2971 3000 3092
mp 2920 2969 3093
= 111 2917
= 523 1529
imp 2388 3096
imp 1528 3097
= 202 0
+ 54 202
= 3100 11
imp 3099 3101
imp 1533 3102
all 3103
spec 1539 111 1540
spec 3104 1315 3105
spec 3098 2917 3106
mp 1526 3107 1598
+ 348 2924
= 0 3109
= 3109 0
+ 1 111
spec 6 111 253
+ 1 2916
+ 1 2924
= 3115 5
= 2924 0
+ 1 2915
+ 1 2923
= 3119 5
= 2923 0
+ 1 2914
+ 1 2922
= 3123 5
= 2922 0
+ 1 2913
+ 1 2921
= 3127 5
= 2921 0
+ 111 1
add0 111
law 3131
= 2921 2
spec 56 111 253
refl 2913
law 3135
subst 3133 359 111 3134 3136
subst 3129 3130 111 3132 3137
refl 3126
law 3139
subst 3128 2913 111 3138 3140
+ 0 2921
= 2922 3142
refl 2914
law 3144
subst 3143 349 1 1219 3145
subst 3125 3126 3112 3141 3146
subst 3125 3112 111 3113 3147
refl 3122
law 3149
subst 3124 2914 111 3148 3150
+ 0 2922
= 2923 3152
refl 2915
law 3154
subst 3153 195 1 1162 3155
subst 3121 3122 3112 3151 3156
subst 3121 3112 111 3113 3157
refl 3118
law 3159
subst 3120 2915 111 3158 3160
+ 0 2923
= 2924 3162
refl 2916
law 3164
subst 3163 348 1 1173 3165
subst 3117 3118 3112 3161 3166
subst 3117 3112 111 3113 3167
refl 3114
law 3169
subst 3116 2916 111 3168 3170
+ 0 2924
= 3109 3172
refl 2917
law 3174
subst 3173 51 1 1184 3175
subst 3111 3114 3112 3171 3176
subst 3111 3112 111 3113 3177
subst 3110 2917 111 3178 3175
mp 3095 3108 3179
subst 2912 2918 2714 3094 3180
spec 193 111 253
subst 2898 2911 2714 3181 3182
mp 2897 2910 3183
subst 2711 2715 2709 2896 3184
refl 2695
law 3186
subst 2710 2695 2709 3185 3187
+ 2709 1642
+ 2708 1316
= 3190 2708
+ 2724 1321
= 3192 2724
+ 2728 1648
= 3194 2728
imp 3193 3195
imp 636 3196
+ 359 2733
+ 349 3198
+ 3199 1330
= 3200 8
+ 51 3199
+ 3202 1659
= 3203 644
imp 3201 3204
imp 636 3205
all 3206
+ 381 2745
+ 335 3208
+ 3209 1340
= 3210 8
+ 51 3209
+ 3212 1671
= 3213 213
imp 3211 3214
imp 649 3215
all 3216
all 3217
* 54 424
+ 3219 54
+ 404 3220
+ 402 3221
+ 360 3222
+ 3223 96
= 3224 8
+ 51 3223
+ 3226 506
= 3227 213
imp 3225 3228
imp 649 3229
all 3230
all 3231
all 3232
spec 671 2708 672
spec 3233 1316 3234
spec 3218 1 3235
spec 3207 2708 3236
spec 3197 0 3237
mp 636 3238 678
+ 2707 956
= 3240 2707
+ 2723 963
= 3242 2723
+ 2768 1375
= 3244 2768
imp 3243 3245
imp 636 3246
+ 3198 974
= 3248 8
+ 51 3198
+ 3250 1382
= 3251 644
imp 3249 3252
imp 636 3253
all 3254
+ 3208 986
= 3256 8
+ 51 3208
+ 3258 1390
= 3259 213
imp 3257 3260
imp 649 3261
all 3262
all 3263
+ 3222 96
= 3265 8
+ 51 3222
+ 3267 506
= 3268 213
imp 3266 3269
imp 649 3270
all 3271
all 3272
all 3273
spec 671 2707 672
spec 3274 956 3275
spec 3264 1 3276
spec 3255 2707 3277
spec 3247 8 3278
mp 636 3279 678
+ 2706 717
= 3281 2706
+ 2719 726
= 3283 2719
+ 2800 1058
= 3285 2800
imp 3284 3286
imp 473 3287
+ 2733 739
= 3289 8
+ 55 2733
+ 3291 1063
= 3292 396
imp 3290 3293
imp 473 3294
all 3295
+ 2745 753
= 3297 8
+ 55 2745
+ 3299 1069
= 3300 213
imp 3298 3301
imp 492 3302
all 3303
all 3304
+ 3221 96
= 3306 8
+ 55 3221
+ 3308 506
= 3309 213
imp 3307 3310
imp 492 3311
all 3312
all 3313
all 3314
spec 522 2706 535
spec 3315 717 3316
spec 3305 54 3317
spec 3296 2706 3318
spec 3288 20 3319
mp 473 3320 541
+ 2705 343
= 3322 2705
+ 2718 361
= 3324 2718
+ 2830 876
= 3326 2830
imp 3325 3327
imp 636 3328
+ 2732 383
= 3330 8
+ 2837 883
= 3332 644
imp 3331 3333
imp 636 3334
all 3335
+ 2744 405
= 3337 8
+ 2845 891
= 3339 213
imp 3338 3340
imp 649 3341
all 3342
all 3343
+ 3220 96
= 3345 8
+ 51 3220
+ 3347 506
= 3348 213
imp 3346 3349
imp 649 3350
all 3351
all 3352
all 3353
spec 671 2705 672
spec 3354 343 3355
spec 3344 1 3356
spec 3336 2705 3357
spec 3329 96 3358
mp 636 3359 678
+ 2865 637
= 3361 2865
imp 473 3362
imp 473 3363
= 3361 396
imp 1495 3365
imp 473 3366
all 3367
= 3361 213
imp 1495 3369
imp 492 3370
all 3371
all 3372
+ 2865 506
= 3374 213
imp 1506 3375
imp 492 3376
all 3377
all 3378
all 3379
spec 522 54 535
spec 3380 1 3381
spec 3373 54 3382
spec 3368 54 3383
spec 3364 111 3384
mp 473 3385 541
mp 473 3386 541
mp 3323 3360 3387
mp 3282 3321 3388
mp 3241 3280 3389
mp 3191 3239 3390
= 2696 2709
+ 348 2724
= 2646 3393
+ 3393 0
= 2703 3395
imp 1818 3396
imp 3394 3397
= 2663 8
+ 2663 1
= 3400 11
imp 1818 3401
imp 3399 3402
all 3403
= 2681 8
+ 2681 20
= 3406 11
imp 183 3407
imp 3405 3408
all 3409
all 3410
spec 190 2696 253
spec 3411 1 3412
spec 3404 2709 3413
spec 3398 1642 3414
= 2646 0
+ 54 117
+ 54 287
= 3418 0
+ 333 2914
+ 348 3420
+ 51 3421
+ 1315 3422
+ 352 3421
= 3424 2708
+ 334 2922
+ 195 3426
+ 368 3427
= 3428 2724
+ 51 3427
+ 1324 3430
= 3431 2728
imp 3429 3432
imp 636 3433
+ 359 2933
+ 349 3435
+ 390 3436
= 3437 8
+ 51 3436
+ 1333 3439
= 3440 644
imp 3438 3441
imp 636 3442
all 3443
+ 381 2945
+ 335 3445
+ 412 3446
= 3447 8
+ 51 3446
+ 1343 3449
= 3450 213
imp 3448 3451
imp 649 3452
all 3453
all 3454
spec 2963 3421 2964
spec 3455 1 3456
spec 3444 2708 3457
spec 3434 0 3458
mp 636 3459 678
+ 351 3420
= 3461 2707
+ 367 3426
= 3463 2723
+ 51 3426
+ 477 3465
= 3466 2768
imp 3464 3467
imp 636 3468
+ 389 3435
= 3470 8
+ 51 3435
+ 486 3472
= 3473 644
imp 3471 3474
imp 636 3475
all 3476
+ 411 3445
= 3478 8
+ 51 3445
+ 496 3480
= 3481 213
imp 3479 3482
imp 649 3483
all 3484
all 3485
spec 1406 3420 1407
spec 3486 1 3487
spec 3477 2707 3488
spec 3469 8 3489
mp 636 3490 678
+ 55 2922
+ 548 3492
= 3493 2800
imp 3004 3494
imp 358 3495
+ 55 2933
+ 557 3497
= 3498 396
imp 3011 3499
imp 358 3500
all 3501
+ 55 2945
+ 566 3503
= 3504 213
imp 3019 3505
imp 401 3506
all 3507
all 3508
spec 1942 2914 1943
spec 3509 54 3510
spec 3502 2706 3511
spec 3496 20 3512
mp 358 3513 468
mp 3002 3514 3091
mp 3462 3491 3515
mp 3425 3460 3516
= 117 3422
= 287 0
= 3418 1529
imp 3519 3520
imp 1528 3521
= 700 0
+ 54 700
= 3524 11
imp 3523 3525
imp 1533 3526
all 3527
spec 1539 117 1540
spec 3528 1315 3529
spec 3522 3422 3530
mp 1526 3531 1598
+ 2917 720
+ 2916 719
= 3534 3421
+ 2924 728
= 3536 3427
+ 2927 732
= 3538 3430
imp 3537 3539
imp 636 3540
+ 2935 741
= 3542 8
+ 2938 745
= 3544 644
imp 3543 3545
imp 636 3546
all 3547
+ 2947 755
= 3549 8
+ 2950 759
= 3551 213
imp 3550 3552
imp 649 3553
all 3554
all 3555
+ 3219 1
+ 404 3557
+ 382 3558
+ 360 3559
+ 3560 96
= 3561 8
+ 51 3560
+ 3563 506
= 3564 213
imp 3562 3565
imp 649 3566
all 3567
all 3568
all 3569
spec 671 2916 672
spec 3570 719 3571
spec 3556 1 3572
spec 3548 3421 3573
spec 3541 0 3574
mp 636 3575 678
+ 2915 718
= 3577 3420
+ 2923 727
= 3579 3426
+ 2974 789
= 3581 3465
imp 3580 3582
imp 636 3583
+ 2934 740
= 3585 8
+ 2981 797
= 3587 644
imp 3586 3588
imp 636 3589
all 3590
+ 2946 754
= 3592 8
+ 2989 806
= 3594 213
imp 3593 3595
imp 649 3596
all 3597
all 3598
+ 3559 96
= 3600 8
+ 51 3559
+ 3602 506
= 3603 213
imp 3601 3604
imp 649 3605
all 3606
all 3607
all 3608
spec 671 2915 672
spec 3609 718 3610
spec 3599 1 3611
spec 3591 3420 3612
spec 3584 8 3613
mp 636 3614 678
+ 2914 717
= 3616 2914
+ 2922 726
= 3618 2922
+ 3005 834
= 3620 3492
imp 3619 3621
imp 358 3622
+ 2933 739
= 3624 8
+ 3012 842
= 3626 396
imp 3625 3627
imp 358 3628
all 3629
+ 2945 753
= 3631 8
+ 3020 851
= 3633 213
imp 3632 3634
imp 401 3635
all 3636
all 3637
+ 3558 96
= 3639 8
+ 51 3558
+ 3641 433
= 3642 213
imp 3640 3643
imp 401 3644
all 3645
all 3646
all 3647
spec 449 2914 462
spec 3648 717 3649
spec 3638 54 3650
spec 3630 2914 3651
spec 3623 20 3652
mp 358 3653 468
+ 2913 343
= 3655 2913
+ 2921 361
= 3657 2921
+ 3036 876
= 3659 3036
imp 3658 3660
imp 636 3661
+ 2932 383
= 3663 8
+ 3043 883
= 3665 644
imp 3664 3666
imp 636 3667
all 3668
+ 2944 405
= 3670 8
+ 3051 891
= 3672 213
imp 3671 3673
imp 649 3674
all 3675
all 3676
+ 3557 96
= 3678 8
+ 51 3557
+ 3680 506
= 3681 213
imp 3679 3682
imp 649 3683
all 3684
all 3685
all 3686
spec 671 2913 672
spec 3687 343 3688
spec 3677 1 3689
spec 3669 2913 3690
spec 3662 96 3691
mp 636 3692 678
+ 3063 637
= 3694 3063
imp 636 3695
imp 473 3696
= 3694 396
imp 907 3698
imp 473 3699
all 3700
= 3694 213
imp 907 3702
imp 492 3703
all 3704
all 3705
+ 3063 506
= 3707 213
imp 656 3708
imp 492 3709
all 3710
all 3711
all 3712
spec 522 1 535
spec 3713 1 3714
spec 3706 54 3715
spec 3701 1 3716
spec 3697 111 3717
mp 473 3718 541
mp 636 3719 678
mp 3656 3693 3720
mp 3617 3654 3721
mp 3578 3615 3722
mp 3535 3576 3723
= 203 3109
+ 3109 0
= 287 3726
imp 931 3727
imp 3725 3728
= 700 11
imp 937 3730
imp 1105 3731
all 3732
= 403 8
= 2595 11
imp 183 3735
imp 3734 3736
all 3737
all 3738
spec 190 111 253
spec 3739 20 3740
spec 3733 2917 3741
spec 3729 720 3742
mp 3095 3743 3179
mp 927 3744 1309
subst 3519 3533 3422 3724 3745
mp 3518 3532 3746
subst 3419 3423 2709 3517 3747
spec 193 117 253
subst 3416 3417 2709 3748 3749
mp 3392 3415 3750
mp 1814 3751 2448
subst 2704 3189 2709 3391 3752
subst 2704 2709 2695 3188 3753
mp 2701 2702 3754
intro 3755
mp 2662 2699 3756
= 112 202
imp 3758 83
all 3759
imp 3760 83
+ 202 8
= 2670 3762
imp 3763 83
all 3764
imp 3765 83
imp 2637 3766
imp 3761 3767
= 2564 403
imp 3769 83
all 3770
imp 3771 83
+ 2393 0
+ 403 8
= 3773 3774
imp 3775 83
all 3776
imp 3777 83
imp 92 3778
imp 3772 3779
all 3780
= 2576 96
imp 3782 83
all 3783
imp 3784 83
= 2581 119
imp 3786 83
all 3787
imp 3788 83
imp 92 3789
imp 3785 3790
all 3791
all 3792
spec 128 20 253
spec 3793 111 3794
spec 3781 2694 3795
spec 3768 20 3796
mp 249 3797 253
mp 242 3798 253
mp 2658 3757 3799
mp 2651 2652 3800
intro 3801
mp 254 2645 3802
mp 249 253 3803
mp 250 2631 3804
intro 3805
mp 254 2645 253
mp 249 3806 3807
mp 92 253 3808
intro 3809
+ 203 111
+ 3811 96
+ 3812 230
+ 3813 20
s 3814
+ 3815 0
= 3816 3814
imp 3817 83
all 3818
imp 3819 83
+ 206 20
+ 3821 243
+ 3822 8
spec 143 3823 253
+ 117 224
+ 3825 96
+ 3826 9
+ 3827 0
= 3828 3814
imp 3829 83
all 3830
imp 3831 83
= 3816 3827
imp 3833 83
all 3834
imp 3835 83
+ 204 111
+ 20 54
+ 3837 3838
+ 3839 96
s 3840
+ 3841 0
+ 287 2632
+ 3843 111
+ 3844 130
= 3842 3845
imp 3846 83
all 3847
imp 3848 83
+ 3845 0
= 3850 8
imp 3851 83
all 3852
imp 3853 83
= 3842 8
imp 3855 83
all 3856
imp 3857 83
imp 3854 3858
imp 3849 3859
+ 403 202
+ 3861 203
+ 96 54
+ 3862 3863
+ 3864 111
s 3865
+ 3866 0
= 3867 20
imp 3868 83
all 3869
imp 3870 83
= 3867 8
imp 3872 83
all 3873
imp 3874 83
imp 92 3875
imp 3871 3876
all 3877
+ 119 2694
+ 3879 20
+ 3880 147
s 3823
spec 109 3882 253
spec 3878 3881 3883
spec 3860 3823 3884
+ 3882 1
= 3886 3881
spec 3834 1 253
+ 3815 1
= 3889 0
s 54
+ 359 3891
+ 334 3892
+ 333 3893
+ 332 3894
+ 55 3895
= 0 3827
= 3827 0
+ 334 2705
+ 333 3899
+ 332 3900
+ 51 3901
+ 3902 353
+ 3901 352
= 3904 3895
+ 359 2718
+ 334 3906
+ 333 3907
+ 3908 368
+ 381 3891
+ 359 3910
+ 334 3911
+ 333 3912
= 3909 3913
+ 51 3908
+ 3915 375
+ 55 3913
= 3916 3917
imp 3914 3918
imp 358 3919
+ 381 2732
+ 359 3921
+ 334 3922
+ 3923 390
= 3924 8
+ 51 3923
+ 3926 394
= 3927 396
imp 3925 3928
imp 358 3929
all 3930
+ 402 2744
+ 381 3932
+ 359 3933
+ 3934 412
= 3935 8
+ 51 3934
+ 3937 416
= 3938 213
imp 3936 3939
imp 401 3940
all 3941
all 3942
+ 423 3220
+ 402 3944
+ 381 3945
+ 3946 96
= 3947 8
+ 51 3946
+ 3949 433
= 3950 213
imp 3948 3951
imp 401 3952
all 3953
all 3954
all 3955
spec 449 3901 462
spec 3956 352 3957
spec 3943 54 3958
spec 3931 3895 3959
spec 3920 0 3960
mp 358 3961 468
+ 3900 351
= 3963 3894
+ 3907 367
= 3965 3912
+ 55 3907
+ 3967 477
+ 55 3912
= 3968 3969
imp 3966 3970
imp 473 3971
+ 3922 389
= 3973 8
+ 55 3922
+ 3975 486
= 3976 396
imp 3974 3977
imp 473 3978
all 3979
+ 3933 411
= 3981 8
+ 55 3933
+ 3983 496
= 3984 213
imp 3982 3985
imp 492 3986
all 3987
all 3988
+ 3945 96
= 3990 8
+ 55 3945
+ 3992 506
= 3993 213
imp 3991 3994
imp 492 3995
all 3996
all 3997
all 3998
spec 522 3900 535
spec 3999 351 4000
spec 3989 54 4001
spec 3980 3894 4002
spec 3972 8 4003
mp 473 4004 541
+ 3899 350
= 4006 3893
+ 3906 366
= 4008 3911
+ 55 3906
+ 4010 548
+ 55 3911
= 4011 4012
imp 4009 4013
imp 473 4014
+ 3921 388
= 4016 8
+ 55 3921
+ 4018 557
= 4019 396
imp 4017 4020
imp 473 4021
all 4022
+ 3932 410
= 4024 8
+ 55 3932
+ 4026 566
= 4027 213
imp 4025 4028
imp 492 4029
all 4030
all 4031
+ 3944 96
= 4033 8
+ 55 3944
+ 4035 506
= 4036 213
imp 4034 4037
imp 492 4038
all 4039
all 4040
all 4041
spec 522 3899 535
spec 4042 350 4043
spec 4032 54 4044
spec 4023 3893 4045
spec 4015 20 4046
mp 473 4047 541
+ 2705 336
= 4049 3892
+ 2718 365
= 4051 3910
+ 55 2718
+ 4053 594
+ 55 3910
= 4054 4055
imp 4052 4056
imp 473 4057
+ 2732 387
= 4059 8
+ 55 2732
+ 4061 603
= 4062 396
imp 4060 4063
imp 473 4064
all 4065
+ 2744 409
= 4067 8
+ 55 2744
+ 4069 612
= 4070 213
imp 4068 4071
imp 492 4072
all 4073
all 4074
+ 55 3220
+ 4076 506
= 4077 213
imp 3346 4078
imp 492 4079
all 4080
all 4081
all 4082
spec 522 2705 535
spec 4083 336 4084
spec 4075 54 4085
spec 4066 3892 4086
spec 4058 96 4087
mp 473 4088 541
+ 54 54
= 4090 3891
+ 2865 638
+ 55 3891
= 4092 4093
imp 4091 4094
imp 473 4095
= 4090 8
= 4092 396
imp 4097 4098
imp 473 4099
all 4100
= 4092 213
imp 4097 4102
imp 492 4103
all 4104
all 4105
spec 3380 54 3381
spec 4106 54 4107
spec 4101 3891 4108
spec 4096 111 4109
mp 473 4110 541
= 4090 0
s 472
= 4113 147
refl 4113
law 4115
subst 4114 472 54 541 4116
addS 54 1
law 4118
subst 4112 4113 3891 4117 4119
mp 4091 4111 4120
mp 4050 4089 4121
mp 4007 4048 4122
mp 3964 4005 4123
mp 3905 3962 4124
= 3880 3902
+ 348 3908
= 3826 4127
+ 4127 0
= 3827 4129
imp 689 4130
imp 4128 4131
= 3844 8
= 3845 11
imp 695 4134
imp 4133 4135
all 4136
s 403
+ 700 4138
+ 4139 203
= 4140 8
+ 4140 20
= 4142 11
imp 183 4143
imp 4141 4144
all 4145
all 4146
spec 190 3880 253
spec 4147 147 4148
spec 4137 3902 4149
spec 4132 353 4150
= 3826 0
+ 195 3899
+ 332 4153
+ 51 4154
+ 4155 720
+ 4154 719
= 4157 3901
+ 349 3906
+ 333 4159
+ 4160 728
= 4161 3908
+ 51 4160
+ 4163 732
= 4164 3915
imp 4162 4165
imp 636 4166
+ 335 3921
+ 334 4168
+ 4169 741
= 4170 8
+ 51 4169
+ 4172 745
= 4173 644
imp 4171 4174
imp 636 4175
all 4176
+ 360 3932
+ 359 4178
+ 4179 755
= 4180 8
+ 51 4179
+ 4182 759
= 4183 213
imp 4181 4184
imp 649 4185
all 4186
all 4187
+ 382 3944
+ 381 4189
+ 4190 96
= 4191 8
+ 51 4190
+ 4193 506
= 4194 213
imp 4192 4195
imp 649 4196
all 4197
all 4198
all 4199
spec 671 4154 672
spec 4200 719 4201
spec 4188 1 4202
spec 4177 3901 4203
spec 4167 0 4204
mp 636 4205 678
+ 4153 718
= 4207 3900
+ 4159 727
= 4209 3907
+ 55 4159
+ 4211 789
= 4212 3967
imp 4210 4213
imp 473 4214
+ 4168 740
= 4216 8
+ 55 4168
+ 4218 797
= 4219 396
imp 4217 4220
imp 473 4221
all 4222
+ 4178 754
= 4224 8
+ 55 4178
+ 4226 806
= 4227 213
imp 4225 4228
imp 492 4229
all 4230
all 4231
+ 4189 96
= 4233 8
+ 55 4189
+ 4235 506
= 4236 213
imp 4234 4237
imp 492 4238
all 4239
all 4240
all 4241
spec 522 4153 535
spec 4242 718 4243
spec 4232 54 4244
spec 4223 3900 4245
spec 4215 8 4246
mp 473 4247 541
+ 3899 717
= 4249 3899
+ 3906 726
= 4251 3906
+ 51 3906
+ 4253 834
= 4254 4010
imp 4252 4255
imp 358 4256
+ 3921 739
= 4258 8
+ 51 3921
+ 4260 842
= 4261 396
imp 4259 4262
imp 358 4263
all 4264
+ 3932 753
= 4266 8
+ 51 3932
+ 4268 851
= 4269 213
imp 4267 4270
imp 401 4271
all 4272
all 4273
+ 51 3944
+ 4275 433
= 4276 213
imp 4034 4277
imp 401 4278
all 4279
all 4280
all 4281
spec 449 3899 462
spec 4282 717 4283
spec 4274 54 4284
spec 4265 3899 4285
spec 4257 20 4286
mp 358 4287 468
+ 4053 876
= 4289 4053
imp 3325 4290
imp 473 4291
+ 4061 883
= 4293 396
imp 3331 4294
imp 473 4295
all 4296
+ 4069 891
= 4298 213
imp 3338 4299
imp 492 4300
all 4301
all 4302
spec 4083 343 4084
spec 4303 54 4304
spec 4297 2705 4305
spec 4292 96 4306
mp 473 4307 541
mp 3323 4308 3387
mp 4250 4288 4309
mp 4208 4248 4310
mp 4158 4206 4311
= 3879 4155
+ 348 4160
= 3825 4314
+ 4314 0
= 3826 4316
imp 931 4317
imp 4315 4318
= 3843 8
= 3844 11
imp 937 4321
imp 4320 4322
all 4323
= 4139 8
+ 4139 20
= 4326 11
imp 183 4327
imp 4325 4328
all 4329
all 4330
spec 190 3879 253
spec 4331 20 4332
spec 4324 4155 4333
spec 4319 720 4334
= 3825 0
+ 716 2714
+ 715 2713
= 4338 4154
+ 725 2721
= 4340 4160
+ 731 2726
= 4342 4163
imp 4341 4343
imp 636 4344
+ 738 2735
= 4346 8
+ 744 2738
= 4348 644
imp 4347 4349
imp 636 4350
all 4351
+ 752 2747
= 4353 8
+ 758 2750
= 4355 213
imp 4354 4356
imp 649 4357
all 4358
all 4359
spec 777 2713 778
spec 4360 1 4361
spec 4352 4154 4362
spec 4345 0 4363
mp 636 4364 678
+ 714 2712
= 4366 4153
+ 724 2720
= 4368 4159
+ 788 2766
= 4370 4211
imp 4369 4371
imp 473 4372
+ 737 2734
= 4374 8
+ 796 2774
= 4376 396
imp 4375 4377
imp 473 4378
all 4379
+ 751 2746
= 4381 8
+ 805 2782
= 4383 213
imp 4382 4384
imp 492 4385
all 4386
all 4387
spec 822 2712 823
spec 4388 54 4389
spec 4380 4153 4390
spec 4373 8 4391
mp 473 4392 541
+ 344 2706
= 4394 3899
+ 362 2719
= 4396 3906
+ 833 2798
= 4398 4253
imp 4397 4399
imp 636 4400
+ 384 2733
= 4402 8
+ 841 2806
= 4404 644
imp 4403 4405
imp 636 4406
all 4407
+ 406 2745
= 4409 8
+ 850 2814
= 4411 213
imp 4410 4412
imp 649 4413
all 4414
all 4415
spec 1082 2706 1083
spec 4416 1 4417
spec 4408 3899 4418
spec 4401 20 4419
mp 636 4420 678
+ 593 2830
= 4422 4053
imp 2829 4423
imp 473 4424
+ 602 2837
= 4426 396
imp 2836 4427
imp 473 4428
all 4429
+ 611 2845
= 4431 213
imp 2844 4432
imp 492 4433
all 4434
all 4435
spec 628 2705 629
spec 4436 54 4437
spec 4430 2705 4438
spec 4425 96 4439
mp 473 4440 541
mp 2827 4441 2892
mp 4395 4421 4442
mp 4367 4393 4443
mp 4339 4365 4444
= 3825 932
imp 2898 4446
imp 930 4447
= 3843 11
imp 2902 4449
imp 936 4450
all 4451
spec 948 2694 949
spec 4452 716 4453
spec 4448 2714 4454
mp 928 4455 1258
mp 2897 4456 3183
subst 4336 4337 4155 4445 4457
mp 4313 4335 4458
mp 927 4459 1309
subst 4152 4156 3902 4312 4460
mp 4126 4151 4461
mp 685 4462 1636
subst 3898 3903 3896 4125 4463
refl 3881
law 4465
subst 3897 3881 3896 4464 4466
+ 3896 1642
+ 3895 1316
= 4469 3895
+ 3913 1321
= 4471 3913
+ 3917 1648
= 4473 3917
imp 4472 4474
imp 473 4475
+ 402 3891
+ 381 4477
+ 359 4478
+ 334 4479
+ 4480 1330
= 4481 8
+ 55 4480
+ 4483 1659
= 4484 396
imp 4482 4485
imp 473 4486
all 4487
+ 423 3891
+ 402 4489
+ 381 4490
+ 359 4491
+ 4492 1340
= 4493 8
+ 55 4492
+ 4495 1671
= 4496 213
imp 4494 4497
imp 492 4498
all 4499
all 4500
+ 3219 3891
+ 423 4502
+ 402 4503
+ 381 4504
+ 4505 96
= 4506 8
+ 55 4505
+ 4508 506
= 4509 213
imp 4507 4510
imp 492 4511
all 4512
all 4513
all 4514
spec 522 3895 535
spec 4515 1316 4516
spec 4501 54 4517
spec 4488 3895 4518
spec 4476 0 4519
mp 473 4520 541
+ 3894 956
= 4522 3894
+ 3912 963
= 4524 3912
+ 3969 1375
= 4526 3969
imp 4525 4527
imp 473 4528
+ 4479 974
= 4530 8
+ 55 4479
+ 4532 1382
= 4533 396
imp 4531 4534
imp 473 4535
all 4536
+ 4491 986
= 4538 8
+ 55 4491
+ 4540 1390
= 4541 213
imp 4539 4542
imp 492 4543
all 4544
all 4545
+ 4504 96
= 4547 8
+ 55 4504
+ 4549 506
= 4550 213
imp 4548 4551
imp 492 4552
all 4553
all 4554
all 4555
spec 522 3894 535
spec 4556 956 4557
spec 4546 54 4558
spec 4537 3894 4559
spec 4529 8 4560
mp 473 4561 541
+ 3893 717
= 4563 3893
+ 3911 726
= 4565 3911
+ 4012 1058
= 4567 4012
imp 4566 4568
imp 473 4569
+ 4478 739
= 4571 8
+ 55 4478
+ 4573 1063
= 4574 396
imp 4572 4575
imp 473 4576
all 4577
+ 4490 753
= 4579 8
+ 55 4490
+ 4581 1069
= 4582 213
imp 4580 4583
imp 492 4584
all 4585
all 4586
+ 4503 96
= 4588 8
+ 55 4503
+ 4590 506
= 4591 213
imp 4589 4592
imp 492 4593
all 4594
all 4595
all 4596
spec 522 3893 535
spec 4597 717 4598
spec 4587 54 4599
spec 4578 3893 4600
spec 4570 20 4601
mp 473 4602 541
+ 3892 343
= 4604 3892
+ 3910 361
= 4606 3910
+ 4055 876
= 4608 4055
imp 4607 4609
imp 473 4610
+ 4477 383
= 4612 8
+ 55 4477
+ 4614 883
= 4615 396
imp 4613 4616
imp 473 4617
all 4618
+ 4489 405
= 4620 8
+ 55 4489
+ 4622 891
= 4623 213
imp 4621 4624
imp 492 4625
all 4626
all 4627
+ 4502 96
= 4629 8
+ 55 4502
+ 4631 506
= 4632 213
imp 4630 4633
imp 492 4634
all 4635
all 4636
all 4637
spec 522 3892 535
spec 4638 343 4639
spec 4628 54 4640
spec 4619 3892 4641
spec 4611 96 4642
mp 473 4643 541
+ 3891 1
= 4645 3891
+ 4093 637
= 4647 4093
imp 4646 4648
imp 473 4649
= 4645 8
= 4647 396
imp 4651 4652
imp 473 4653
all 4654
= 4647 213
imp 4651 4656
imp 492 4657
all 4658
all 4659
+ 3891 96
= 4661 8
+ 4093 506
= 4663 213
imp 4662 4664
imp 492 4665
all 4666
all 4667
all 4668
spec 522 3891 535
spec 4669 1 4670
spec 4660 54 4671
spec 4655 3891 4672
spec 4650 111 4673
mp 473 4674 541
spec 3 3891 253
mp 4646 4675 4676
mp 4605 4644 4677
mp 4564 4603 4678
mp 4523 4562 4679
mp 4470 4521 4680
= 3882 3896
+ 332 3913
= 3815 4683
+ 4683 0
= 3889 4685
imp 1818 4686
imp 4684 4687
= 3841 8
+ 3841 1
= 4690 11
imp 1818 4691
imp 4689 4692
all 4693
= 3866 8
+ 3866 20
= 4696 11
imp 183 4697
imp 4695 4698
all 4699
all 4700
spec 190 3882 253
spec 4701 1 4702
spec 4694 3896 4703
spec 4688 1642 4704
= 3815 0
+ 54 3823
+ 54 3814
= 4708 0
+ 55 3901
+ 1315 4710
+ 352 3901
= 4712 3895
+ 368 3908
= 4714 3913
+ 55 3908
+ 1324 4716
= 4717 3917
imp 4715 4718
imp 358 4719
+ 390 3923
= 4721 8
+ 55 3923
+ 1333 4723
= 4724 396
imp 4722 4725
imp 358 4726
all 4727
+ 412 3934
= 4729 8
+ 55 3934
+ 1343 4731
= 4732 213
imp 4730 4733
imp 401 4734
all 4735
all 4736
spec 1364 3901 1365
spec 4737 54 4738
spec 4728 3895 4739
spec 4720 0 4740
mp 358 4741 468
+ 351 3900
= 4743 3894
+ 367 3907
= 4745 3912
+ 477 3967
= 4747 3969
imp 4746 4748
imp 358 4749
+ 389 3922
= 4751 8
+ 486 3975
= 4753 396
imp 4752 4754
imp 358 4755
all 4756
+ 411 3933
= 4758 8
+ 496 3983
= 4760 213
imp 4759 4761
imp 401 4762
all 4763
all 4764
spec 1906 3900 1907
spec 4765 54 4766
spec 4757 3894 4767
spec 4750 8 4768
mp 358 4769 468
+ 350 3899
= 4771 3893
+ 366 3906
= 4773 3911
+ 548 4010
= 4775 4012
imp 4774 4776
imp 358 4777
+ 388 3921
= 4779 8
+ 557 4018
= 4781 396
imp 4780 4782
imp 358 4783
all 4784
+ 410 3932
= 4786 8
+ 566 4026
= 4788 213
imp 4787 4789
imp 401 4790
all 4791
all 4792
spec 1942 3899 1943
spec 4793 54 4794
spec 4785 3893 4795
spec 4778 20 4796
mp 358 4797 468
+ 336 2705
= 4799 3892
+ 365 2718
= 4801 3910
+ 594 4053
= 4803 4055
imp 4802 4804
imp 358 4805
+ 387 2732
= 4807 8
+ 603 4061
= 4809 396
imp 4808 4810
imp 358 4811
all 4812
+ 409 2744
= 4814 8
+ 612 4069
= 4816 213
imp 4815 4817
imp 401 4818
all 4819
all 4820
spec 1970 2705 1971
spec 4821 54 4822
spec 4813 3892 4823
spec 4806 96 4824
mp 358 4825 468
+ 638 2865
= 4827 4093
imp 4091 4828
imp 358 4829
= 4827 396
imp 4097 4831
imp 358 4832
all 4833
= 4827 213
imp 4097 4835
imp 401 4836
all 4837
all 4838
spec 3083 54 3084
spec 4839 54 4840
spec 4834 3891 4841
spec 4830 111 4842
mp 358 4843 468
mp 4091 4844 4120
mp 4800 4826 4845
mp 4772 4798 4846
mp 4744 4770 4847
mp 4713 4742 4848
= 3823 4710
= 3814 0
= 4708 1529
imp 4851 4852
imp 1528 4853
= 3840 0
+ 54 3840
= 4856 11
imp 4855 4857
imp 1533 4858
all 4859
spec 1539 3823 1540
spec 4860 1315 4861
spec 4854 4710 4862
mp 1526 4863 1598
+ 348 3900
+ 55 4865
+ 4866 958
+ 4865 957
= 4868 3901
+ 195 3907
+ 4870 964
= 4871 3908
+ 55 4870
+ 4873 968
= 4874 4716
imp 4872 4875
imp 473 4876
+ 349 3922
+ 4878 975
= 4879 8
+ 55 4878
+ 4881 979
= 4882 396
imp 4880 4883
imp 473 4884
all 4885
+ 335 3933
+ 4887 987
= 4888 8
+ 55 4887
+ 4890 991
= 4891 213
imp 4889 4892
imp 492 4893
all 4894
all 4895
+ 360 3945
+ 4897 96
= 4898 8
+ 55 4897
+ 4900 506
= 4901 213
imp 4899 4902
imp 492 4903
all 4904
all 4905
all 4906
spec 522 4865 535
spec 4907 957 4908
spec 4896 54 4909
spec 4886 3901 4910
spec 4877 0 4911
mp 473 4912 541
+ 3900 956
= 4914 3900
+ 3907 963
= 4916 3907
+ 51 3907
+ 4918 1020
= 4919 3967
imp 4917 4920
imp 358 4921
+ 3922 974
= 4923 8
+ 51 3922
+ 4925 1028
= 4926 396
imp 4924 4927
imp 358 4928
all 4929
+ 3933 986
= 4931 8
+ 51 3933
+ 4933 1037
= 4934 213
imp 4932 4935
imp 401 4936
all 4937
all 4938
+ 51 3945
+ 4940 433
= 4941 213
imp 3991 4942
imp 401 4943
all 4944
all 4945
all 4946
spec 449 3900 462
spec 4947 956 4948
spec 4939 54 4949
spec 4930 3900 4950
spec 4922 8 4951
mp 358 4952 468
+ 4010 1058
= 4954 4010
imp 4252 4955
imp 473 4956
+ 4018 1063
= 4958 396
imp 4259 4959
imp 473 4960
all 4961
+ 4026 1069
= 4963 213
imp 4267 4964
imp 492 4965
all 4966
all 4967
spec 4042 717 4043
spec 4968 54 4969
spec 4962 3899 4970
spec 4957 20 4971
mp 473 4972 541
mp 4250 4973 4309
mp 4915 4953 4974
mp 4869 4913 4975
= 3822 4866
+ 332 4870
= 3813 4978
+ 4978 0
= 3814 4980
imp 183 4981
imp 4979 4982
= 3839 8
= 3840 11
imp 931 4985
imp 4984 4986
all 4987
= 3864 8
+ 3864 20
= 4990 11
imp 183 4991
imp 4989 4992
all 4993
all 4994
spec 190 3822 253
spec 4995 8 4996
spec 4988 4866 4997
spec 4983 958 4998
= 3813 0
+ 334 2913
+ 333 5001
+ 348 5002
+ 51 5003
+ 5004 353
+ 5003 352
= 5006 4865
+ 359 2921
+ 334 5008
+ 195 5009
+ 5010 368
= 5011 4870
+ 51 5010
+ 5013 375
= 5014 4873
imp 5012 5015
imp 358 5016
+ 381 2932
+ 359 5018
+ 349 5019
+ 5020 390
= 5021 8
+ 51 5020
+ 5023 394
= 5024 396
imp 5022 5025
imp 358 5026
all 5027
+ 402 2944
+ 381 5029
+ 335 5030
+ 5031 412
= 5032 8
+ 51 5031
+ 5034 416
= 5035 213
imp 5033 5036
imp 401 5037
all 5038
all 5039
+ 423 3557
+ 402 5041
+ 360 5042
+ 5043 96
= 5044 8
+ 51 5043
+ 5046 433
= 5047 213
imp 5045 5048
imp 401 5049
all 5050
all 5051
all 5052
spec 449 5003 462
spec 5053 352 5054
spec 5040 54 5055
spec 5028 4865 5056
spec 5017 0 5057
mp 358 5058 468
+ 5002 351
= 5060 3900
+ 5009 367
= 5062 3907
+ 51 5009
+ 5064 477
= 5065 4918
imp 5063 5066
imp 636 5067
+ 5019 389
= 5069 8
+ 51 5019
+ 5071 486
= 5072 644
imp 5070 5073
imp 636 5074
all 5075
+ 5030 411
= 5077 8
+ 51 5030
+ 5079 496
= 5080 213
imp 5078 5081
imp 649 5082
all 5083
all 5084
+ 5042 96
= 5086 8
+ 51 5042
+ 5088 506
= 5089 213
imp 5087 5090
imp 649 5091
all 5092
all 5093
all 5094
spec 671 5002 672
spec 5095 351 5096
spec 5085 1 5097
spec 5076 3900 5098
spec 5068 8 5099
mp 636 5100 678
+ 5001 350
= 5102 3899
+ 5008 366
= 5104 3906
+ 55 5008
+ 5106 548
= 5107 4010
imp 5105 5108
imp 473 5109
+ 5018 388
= 5111 8
+ 55 5018
+ 5113 557
= 5114 396
imp 5112 5115
imp 473 5116
all 5117
+ 5029 410
= 5119 8
+ 55 5029
+ 5121 566
= 5122 213
imp 5120 5123
imp 492 5124
all 5125
all 5126
+ 5041 96
= 5128 8
+ 55 5041
+ 5130 506
= 5131 213
imp 5129 5132
imp 492 5133
all 5134
all 5135
all 5136
spec 522 5001 535
spec 5137 350 5138
spec 5127 54 5139
spec 5118 3899 5140
spec 5110 20 5141
mp 473 5142 541
+ 2913 336
= 5144 2705
+ 2921 365
= 5146 2718
+ 55 2921
+ 5148 594
= 5149 4053
imp 5147 5150
imp 473 5151
+ 2932 387
= 5153 8
+ 55 2932
+ 5155 603
= 5156 396
imp 5154 5157
imp 473 5158
all 5159
+ 2944 409
= 5161 8
+ 55 2944
+ 5163 612
= 5164 213
imp 5162 5165
imp 492 5166
all 5167
all 5168
+ 55 3557
+ 5170 506
= 5171 213
imp 3679 5172
imp 492 5173
all 5174
all 5175
all 5176
spec 522 2913 535
spec 5177 336 5178
spec 5169 54 5179
spec 5160 2705 5180
spec 5152 96 5181
mp 473 5182 541
+ 3063 638
= 5184 2865
imp 358 5185
imp 473 5186
= 5184 396
imp 643 5188
imp 473 5189
all 5190
= 5184 213
imp 643 5192
imp 492 5193
all 5194
all 5195
spec 3713 54 3714
spec 5196 54 5197
spec 5191 54 5198
spec 5187 111 5199
mp 473 5200 541
mp 358 5201 468
mp 5145 5183 5202
mp 5103 5143 5203
mp 5061 5101 5204
mp 5007 5059 5205
= 243 353
= 3821 5004
+ 348 5010
= 3812 5209
= 230 0
+ 5209 0
= 3813 5212
imp 5211 5213
imp 5210 5214
= 3837 8
= 3838 0
= 3839 11
imp 5217 5218
imp 5216 5219
all 5220
= 3862 8
+ 3862 20
= 5223 11
imp 183 5224
imp 5222 5225
all 5226
all 5227
spec 190 3821 253
spec 5228 243 5229
spec 5221 5004 5230
spec 5215 353 5231
= 3812 0
+ 195 5001
+ 348 5234
+ 51 5235
+ 5236 720
+ 5235 719
= 5238 5003
+ 349 5008
+ 195 5240
+ 5241 728
= 5242 5010
+ 51 5241
+ 5244 732
= 5245 5013
imp 5243 5246
imp 636 5247
+ 335 5018
+ 349 5249
+ 5250 741
= 5251 8
+ 51 5250
+ 5253 745
= 5254 644
imp 5252 5255
imp 636 5256
all 5257
+ 360 5029
+ 335 5259
+ 5260 755
= 5261 8
+ 51 5260
+ 5263 759
= 5264 213
imp 5262 5265
imp 649 5266
all 5267
all 5268
+ 382 5041
+ 360 5270
+ 5271 96
= 5272 8
+ 51 5271
+ 5274 506
= 5275 213
imp 5273 5276
imp 649 5277
all 5278
all 5279
all 5280
spec 671 5235 672
spec 5281 719 5282
spec 5269 1 5283
spec 5258 5003 5284
spec 5248 0 5285
mp 636 5286 678
+ 5234 718
= 5288 5002
+ 5240 727
= 5290 5009
+ 51 5240
+ 5292 789
= 5293 5064
imp 5291 5294
imp 636 5295
+ 5249 740
= 5297 8
+ 51 5249
+ 5299 797
= 5300 644
imp 5298 5301
imp 636 5302
all 5303
+ 5259 754
= 5305 8
+ 51 5259
+ 5307 806
= 5308 213
imp 5306 5309
imp 649 5310
all 5311
all 5312
+ 5270 96
= 5314 8
+ 51 5270
+ 5316 506
= 5317 213
imp 5315 5318
imp 649 5319
all 5320
all 5321
all 5322
spec 671 5234 672
spec 5323 718 5324
spec 5313 1 5325
spec 5304 5002 5326
spec 5296 8 5327
mp 636 5328 678
+ 5001 717
= 5330 5001
+ 5008 726
= 5332 5008
+ 51 5008
+ 5334 834
= 5335 5106
imp 5333 5336
imp 358 5337
+ 5018 739
= 5339 8
+ 51 5018
+ 5341 842
= 5342 396
imp 5340 5343
imp 358 5344
all 5345
+ 5029 753
= 5347 8
+ 51 5029
+ 5349 851
= 5350 213
imp 5348 5351
imp 401 5352
all 5353
all 5354
+ 51 5041
+ 5356 433
= 5357 213
imp 5129 5358
imp 401 5359
all 5360
all 5361
all 5362
spec 449 5001 462
spec 5363 717 5364
spec 5355 54 5365
spec 5346 5001 5366
spec 5338 20 5367
mp 358 5368 468
+ 5148 876
= 5370 5148
imp 3658 5371
imp 473 5372
+ 5155 883
= 5374 396
imp 3664 5375
imp 473 5376
all 5377
+ 5163 891
= 5379 213
imp 3671 5380
imp 492 5381
all 5382
all 5383
spec 5177 343 5178
spec 5384 54 5385
spec 5378 2913 5386
spec 5373 96 5387
mp 473 5388 541
mp 3656 5389 3720
mp 5331 5369 5390
mp 5289 5329 5391
mp 5239 5287 5392
= 206 5236
+ 348 5241
= 3811 5395
+ 5395 0
= 3812 5397
imp 931 5398
imp 5396 5399
= 204 8
= 3837 11
imp 937 5402
imp 5401 5403
all 5404
= 3861 8
+ 3861 20
= 5407 11
imp 183 5408
imp 5406 5409
all 5410
all 5411
spec 190 206 253
spec 5412 20 5413
spec 5405 5236 5414
spec 5400 720 5415
= 3811 0
+ 2917 955
+ 2916 954
= 5419 5235
+ 2924 962
= 5421 5241
+ 2927 967
= 5423 5244
imp 5422 5424
imp 636 5425
+ 2935 973
= 5427 8
+ 2938 978
= 5429 644
imp 5428 5430
imp 636 5431
all 5432
+ 2947 985
= 5434 8
+ 2950 990
= 5436 213
imp 5435 5437
imp 649 5438
all 5439
all 5440
spec 3570 954 3571
spec 5441 1 5442
spec 5433 5235 5443
spec 5426 0 5444
mp 636 5445 678
+ 2915 714
= 5447 5234
+ 2923 724
= 5449 5240
+ 2974 1019
= 5451 5292
imp 5450 5452
imp 636 5453
+ 2934 737
= 5455 8
+ 2981 1027
= 5457 644
imp 5456 5458
imp 636 5459
all 5460
+ 2946 751
= 5462 8
+ 2989 1036
= 5464 213
imp 5463 5465
imp 649 5466
all 5467
all 5468
spec 3609 714 3610
spec 5469 1 5470
spec 5461 5234 5471
spec 5454 8 5472
mp 636 5473 678
+ 2914 344
= 5475 5001
+ 2922 362
= 5477 5008
+ 3005 833
= 5479 5334
imp 5478 5480
imp 636 5481
+ 2933 384
= 5483 8
+ 3012 841
= 5485 644
imp 5484 5486
imp 636 5487
all 5488
+ 2945 406
= 5490 8
+ 3020 850
= 5492 213
imp 5491 5493
imp 649 5494
all 5495
all 5496
+ 3641 506
= 5498 213
imp 3640 5499
imp 649 5500
all 5501
all 5502
all 5503
spec 671 2914 672
spec 5504 344 5505
spec 5497 1 5506
spec 5489 5001 5507
spec 5482 20 5508
mp 636 5509 678
+ 3036 593
= 5511 5148
imp 3658 5512
imp 358 5513
+ 3043 602
= 5515 396
imp 3664 5516
imp 358 5517
all 5518
+ 3051 611
= 5520 213
imp 3671 5521
imp 401 5522
all 5523
all 5524
+ 3680 433
= 5526 213
imp 3679 5527
imp 401 5528
all 5529
all 5530
all 5531
spec 449 2913 462
spec 5532 343 5533
spec 5525 54 5534
spec 5519 2913 5535
spec 5514 96 5536
mp 358 5537 468
mp 3656 5538 3720
mp 5476 5510 5539
mp 5448 5474 5540
mp 5420 5446 5541
= 3811 3726
imp 937 5543
imp 3725 5544
= 204 11
imp 2388 5546
imp 1105 5547
all 5548
spec 3739 96 3740
spec 5549 2917 5550
spec 5545 955 5551
mp 3095 5552 3179
mp 1093 5553 1190
subst 5417 5418 5236 5542 5554
mp 5394 5416 5555
mp 927 5556 1309
subst 5233 5237 5004 5393 5557
mp 5208 5232 5558
+ 1317 1315
+ 1316 352
= 5561 352
+ 1321 368
= 5563 368
+ 1325 1324
= 5565 375
imp 5564 5566
imp 473 5567
+ 1330 390
= 5569 8
+ 1334 1333
= 5571 396
imp 5570 5572
imp 473 5573
all 5574
+ 1340 412
= 5576 8
+ 1344 1343
= 5578 213
imp 5577 5579
imp 492 5580
all 5581
all 5582
+ 382 2252
+ 360 5584
+ 5585 96
= 5586 8
+ 55 5585
+ 5588 506
= 5589 213
imp 5587 5590
imp 492 5591
all 5592
all 5593
all 5594
spec 522 1316 535
spec 5595 352 5596
spec 5583 54 5597
spec 5575 352 5598
spec 5568 0 5599
mp 473 5600 541
+ 956 351
= 5602 351
+ 963 367
= 5604 367
+ 1375 477
= 5606 477
imp 5605 5607
imp 636 5608
+ 974 389
= 5610 8
+ 1382 486
= 5612 644
imp 5611 5613
imp 636 5614
all 5615
+ 986 411
= 5617 8
+ 1390 496
= 5619 213
imp 5618 5620
imp 649 5621
all 5622
all 5623
+ 5584 96
= 5625 8
+ 51 5584
+ 5627 506
= 5628 213
imp 5626 5629
imp 649 5630
all 5631
all 5632
all 5633
spec 671 956 672
spec 5634 351 5635
spec 5624 1 5636
spec 5616 351 5637
spec 5609 8 5638
mp 636 5639 678
+ 717 350
= 5641 350
+ 726 366
= 5643 366
+ 1058 548
= 5645 548
imp 5644 5646
imp 636 5647
+ 739 388
= 5649 8
+ 1063 557
= 5651 644
imp 5650 5652
imp 636 5653
all 5654
+ 753 410
= 5656 8
+ 1069 566
= 5658 213
imp 5657 5659
imp 649 5660
all 5661
all 5662
+ 51 2252
+ 5664 506
= 5665 213
imp 2334 5666
imp 649 5667
all 5668
all 5669
all 5670
spec 671 717 672
spec 5671 350 5672
spec 5663 1 5673
spec 5655 350 5674
spec 5648 20 5675
mp 636 5676 678
+ 876 594
= 5678 594
imp 592 5679
imp 636 5680
+ 883 603
= 5682 644
imp 601 5683
imp 636 5684
all 5685
+ 891 612
= 5687 213
imp 610 5688
imp 649 5689
all 5690
all 5691
spec 2858 336 2859
spec 5692 1 5693
spec 5686 336 5694
spec 5681 96 5695
mp 636 5696 678
mp 590 5697 680
mp 5642 5677 5698
mp 5603 5640 5699
mp 5562 5601 5700
= 8 1600
+ 1600 0
= 230 5703
imp 1545 5704
imp 5702 5705
= 3838 11
imp 1545 5707
imp 40 5708
all 5709
spec 190 0 253
spec 189 54 5711
spec 5710 1317 5712
spec 5706 1315 5713
mp 1525 5714 1632
mp 1526 5715 1598
subst 5211 5560 353 5701 5716
mp 5207 5559 5717
subst 5000 5005 4866 5206 5718
mp 4977 4999 5719
mp 1092 5720 1256
subst 4851 4867 4710 4976 5721
mp 4850 4864 5722
subst 4709 4711 3896 4849 5723
spec 193 3823 253
subst 4706 4707 3896 5724 5725
mp 4682 4705 5726
mp 1814 5727 2448
subst 3890 4468 3896 4681 5728
subst 3890 3896 3881 4467 5729
mp 3887 3888 5730
intro 5731
mp 3836 3885 5732
+ 3826 0
= 5734 3813
imp 5735 83
all 5736
imp 5737 83
+ 3844 0
= 5739 3839
imp 5740 83
all 5741
imp 5742 83
+ 3839 8
= 3850 5744
imp 5745 83
all 5746
imp 5747 83
imp 166 5748
imp 5743 5749
+ 4140 0
= 5751 3864
imp 5752 83
all 5753
imp 5754 83
+ 4142 0
+ 3864 8
= 5756 5757
imp 5758 83
all 5759
imp 5760 83
imp 92 5761
imp 5755 5762
all 5763
s 424
+ 2486 5765
+ 5766 202
+ 5767 0
= 5768 96
imp 5769 83
all 5770
imp 5771 83
+ 5767 20
+ 5773 0
= 5774 119
imp 5775 83
all 5776
imp 5777 83
imp 92 5778
imp 5772 5779
all 5780
all 5781
spec 128 3880 253
spec 5782 3822 5783
spec 5764 147 5784
spec 5750 8 5785
= 97 230
imp 5787 83
all 5788
imp 5789 83
+ 3825 0
= 5791 3812
imp 5792 83
all 5793
imp 5794 83
+ 3843 0
= 5796 3837
imp 5797 83
all 5798
imp 5799 83
+ 3837 8
= 5739 5801
imp 5802 83
all 5803
imp 5804 83
imp 2519 5805
imp 5800 5806
+ 4139 0
= 5808 3862
imp 5809 83
all 5810
imp 5811 83
+ 4326 0
+ 3862 8
= 5813 5814
imp 5815 83
all 5816
imp 5817 83
imp 92 5818
imp 5812 5819
all 5820
+ 5766 0
= 5822 96
imp 5823 83
all 5824
imp 5825 83
+ 5766 20
+ 5827 0
= 5828 119
imp 5829 83
all 5830
imp 5831 83
imp 92 5832
imp 5826 5833
all 5834
all 5835
spec 128 3879 253
spec 5836 3821 5837
spec 5821 20 5838
spec 5807 243 5839
= 118 3811
imp 5841 83
all 5842
imp 5843 83
= 2511 204
imp 5845 83
all 5846
imp 5847 83
+ 204 8
= 5796 5849
imp 5850 83
all 5851
imp 5852 83
imp 2637 5853
imp 5848 5854
= 2527 3861
imp 5856 83
all 5857
imp 5858 83
+ 3861 8
= 2532 5860
imp 5861 83
all 5862
imp 5863 83
imp 92 5864
imp 5859 5865
all 5866
spec 2555 206 2556
spec 5867 2694 5868
spec 5855 20 5869
= 2564 202
imp 5871 83
all 5872
imp 5873 83
= 2511 3762
imp 5875 83
all 5876
imp 5877 83
imp 105 5878
imp 5874 5879
= 2576 403
imp 5881 83
all 5882
imp 5883 83
= 2581 3774
imp 5885 83
all 5886
imp 5887 83
imp 92 5888
imp 5884 5889
all 5890
spec 2604 111 2605
spec 5891 8 5892
spec 5880 96 5893
mp 236 5894 253
mp 2563 5895 2613
mp 5844 5870 5896
mp 242 5897 253
mp 5795 5840 5898
= 20 243
spec 2616 243 2617
= 0 230
refl 243
law 5903
subst 5902 243 20 253 5904
mp 5900 5901 5905
mp 5790 5899 5906
mp 5738 5786 5907
mp 174 5908 253
mp 3832 5733 5909
mp 3820 3824 5910
intro 5911
mp 255 257 5912
intro 5913
imp 249 83
imp 2519 83
= 10 111
imp 5917 83
all 5918
imp 5919 83
imp 5916 5920
spec 176 20 253
spec 5921 111 5922
+ 96 203
s 5924
+ 5925 0
= 5926 5924
imp 5927 83
all 5928
imp 5929 83
+ 20 111
spec 143 5931 253
+ 224 96
+ 5933 0
= 5934 5924
imp 5935 83
all 5936
imp 5937 83
= 5926 5933
imp 5939 83
all 5940
imp 5941 83
+ 111 202
s 5943
+ 5944 0
+ 2632 111
= 5945 5946
imp 5947 83
all 5948
imp 5949 83
+ 5946 0
= 5951 8
imp 5952 83
all 5953
imp 5954 83
= 5945 8
imp 5956 83
all 5957
imp 5958 83
imp 5955 5959
imp 5950 5960
+ 203 403
s 5962
+ 5963 0
= 5964 20
imp 5965 83
all 5966
imp 5967 83
= 5964 8
imp 5969 83
all 5970
imp 5971 83
imp 92 5972
imp 5968 5973
all 5974
+ 2694 20
s 5931
spec 109 5977 253
spec 5975 5976 5978
spec 5961 5931 5979
+ 5977 1
= 5981 5976
spec 5940 1 253
+ 5925 1
= 5984 0
= 0 5933
= 5933 0
+ 2714 720
+ 2713 719
= 5989 2708
+ 2721 728
= 5991 2724
+ 2726 732
= 5993 2728
imp 5992 5994
imp 636 5995
+ 2735 741
= 5997 8
+ 2738 745
= 5999 644
imp 5998 6000
imp 636 6001
all 6002
+ 2747 755
= 6004 8
+ 2750 759
= 6006 213
imp 6005 6007
imp 649 6008
all 6009
all 6010
+ 382 3221
+ 360 6012
+ 6013 96
= 6014 8
+ 51 6013
+ 6016 506
= 6017 213
imp 6015 6018
imp 649 6019
all 6020
all 6021
all 6022
spec 671 2713 672
spec 6023 719 6024
spec 6011 1 6025
spec 6003 2708 6026
spec 5996 0 6027
mp 636 6028 678
+ 2712 718
= 6030 2707
+ 2720 727
= 6032 2723
+ 2766 789
= 6034 2768
imp 6033 6035
imp 636 6036
+ 2734 740
= 6038 8
+ 2774 797
= 6040 644
imp 6039 6041
imp 636 6042
all 6043
+ 2746 754
= 6045 8
+ 2782 806
= 6047 213
imp 6046 6048
imp 649 6049
all 6050
all 6051
+ 6012 96
= 6053 8
+ 51 6012
+ 6055 506
= 6056 213
imp 6054 6057
imp 649 6058
all 6059
all 6060
all 6061
spec 671 2712 672
spec 6062 718 6063
spec 6052 1 6064
spec 6044 2707 6065
spec 6037 8 6066
mp 636 6067 678
+ 2798 834
= 6069 2800
imp 3284 6070
imp 358 6071
+ 2806 842
= 6073 396
imp 3290 6074
imp 358 6075
all 6076
+ 2814 851
= 6078 213
imp 3298 6079
imp 401 6080
all 6081
all 6082
+ 51 3221
+ 6084 433
= 6085 213
imp 3307 6086
imp 401 6087
all 6088
all 6089
all 6090
spec 449 2706 462
spec 6091 717 6092
spec 6083 54 6093
spec 6077 2706 6094
spec 6072 20 6095
mp 358 6096 468
mp 3282 6097 3388
mp 6031 6068 6098
mp 5990 6029 6099
+ 348 2721
= 224 6101
+ 6101 0
= 5933 6103
imp 931 6104
imp 6102 6105
= 2632 8
= 5946 11
imp 937 6108
imp 6107 6109
all 6110
= 4138 8
+ 4138 20
= 6113 11
imp 183 6114
imp 6112 6115
all 6116
all 6117
spec 190 2694 253
spec 6118 20 6119
spec 6111 2714 6120
spec 6106 720 6121
mp 2897 6122 3183
mp 927 6123 1309
subst 5987 5988 2709 6100 6124
refl 5976
law 6126
subst 5986 5976 2709 6125 6127
= 5977 2709
= 5925 3393
= 5984 3395
imp 1818 6131
imp 6130 6132
= 5944 8
+ 5944 1
= 6135 11
imp 1818 6136
imp 6134 6137
all 6138
= 5963 8
+ 5963 20
= 6141 11
imp 183 6142
imp 6140 6143
all 6144
all 6145
spec 190 5977 253
spec 6146 1 6147
spec 6139 2709 6148
spec 6133 1642 6149
= 5925 0
+ 54 5931
+ 54 5924
= 6153 0
= 5931 3422
= 5924 0
= 6153 1529
imp 6156 6157
imp 1528 6158
= 5943 0
+ 54 5943
= 6161 11
imp 6160 6162
imp 1533 6163
all 6164
spec 1539 5931 1540
spec 6165 1315 6166
spec 6159 3422 6167
mp 1526 6168 1598
+ 720 2917
+ 719 2916
= 6171 3421
+ 728 2924
= 6173 3427
+ 732 2927
= 6175 3430
imp 6174 6176
imp 636 6177
+ 741 2935
= 6179 8
+ 745 2938
= 6181 644
imp 6180 6182
imp 636 6183
all 6184
+ 755 2947
= 6186 8
+ 759 2950
= 6188 213
imp 6187 6189
imp 649 6190
all 6191
all 6192
spec 2264 2916 2265
spec 6193 1 6194
spec 6185 3421 6195
spec 6178 0 6196
mp 636 6197 678
+ 718 2915
= 6199 3420
+ 727 2923
= 6201 3426
+ 789 2974
= 6203 3465
imp 6202 6204
imp 636 6205
+ 740 2934
= 6207 8
+ 797 2981
= 6209 644
imp 6208 6210
imp 636 6211
all 6212
+ 754 2946
= 6214 8
+ 806 2989
= 6216 213
imp 6215 6217
imp 649 6218
all 6219
all 6220
spec 2303 2915 2304
spec 6221 1 6222
spec 6213 3420 6223
spec 6206 8 6224
mp 636 6225 678
+ 717 2914
= 6227 2914
+ 726 2922
= 6229 2922
+ 834 3005
= 6231 3492
imp 6230 6232
imp 473 6233
+ 739 2933
= 6235 8
+ 842 3012
= 6237 396
imp 6236 6238
imp 473 6239
all 6240
+ 753 2945
= 6242 8
+ 851 3020
= 6244 213
imp 6243 6245
imp 492 6246
all 6247
all 6248
spec 2342 2914 2343
spec 6249 54 6250
spec 6241 2914 6251
spec 6234 20 6252
mp 473 6253 541
+ 343 2913
= 6255 2913
+ 361 2921
= 6257 2921
+ 876 3036
= 6259 3036
imp 6258 6260
imp 636 6261
+ 383 2932
= 6263 8
+ 883 3043
= 6265 644
imp 6264 6266
imp 636 6267
all 6268
+ 405 2944
= 6270 8
+ 891 3051
= 6272 213
imp 6271 6273
imp 649 6274
all 6275
all 6276
spec 2858 2913 2859
spec 6277 1 6278
spec 6269 2913 6279
spec 6262 96 6280
mp 636 6281 678
+ 637 3063
= 6283 3063
imp 636 6284
imp 358 6285
= 6283 396
imp 907 6287
imp 358 6288
all 6289
= 6283 213
imp 907 6291
imp 401 6292
all 6293
all 6294
spec 2885 1 2886
spec 6295 54 6296
spec 6290 1 6297
spec 6286 111 6298
mp 358 6299 468
mp 636 6300 678
mp 6256 6282 6301
mp 6228 6254 6302
mp 6200 6226 6303
mp 6172 6198 6304
= 5924 2383
imp 2388 6306
imp 2382 6307
= 5943 11
imp 3099 6309
imp 2387 6310
all 6311
spec 2398 111 2399
spec 6312 720 6313
spec 6308 2917 6314
mp 927 6315 1309
mp 3095 6316 3179
subst 6156 6170 3422 6305 6317
mp 6155 6169 6318
subst 6154 3423 2709 3517 6319
spec 193 5931 253
subst 6151 6152 2709 6320 6321
mp 6129 6150 6322
mp 1814 6323 2448
subst 5985 3189 2709 3391 6324
subst 5985 2709 5976 6128 6325
mp 5982 5983 6326
intro 6327
mp 5942 5980 6328
= 2633 111
imp 6330 83
all 6331
imp 6332 83
= 5951 2569
imp 6334 83
all 6335
imp 6336 83
imp 2519 6337
imp 6333 6338
+ 4138 0
= 6340 203
imp 6341 83
all 6342
imp 6343 83
+ 6113 0
= 6345 2582
imp 6346 83
all 6347
imp 6348 83
imp 92 6349
imp 6344 6350
all 6351
+ 5765 0
= 6353 96
imp 6354 83
all 6355
imp 6356 83
+ 5765 20
+ 6358 0
= 6359 119
imp 6360 83
all 6361
imp 6362 83
imp 92 6363
imp 6357 6364
all 6365
all 6366
spec 128 2694 253
spec 6367 20 6368
spec 6352 20 6369
spec 6339 111 6370
mp 242 6371 253
mp 249 6372 253
mp 5938 6329 6373
mp 5930 5932 6374
intro 6375
mp 5915 5923 6376
mp 242 253 6377
mp 244 5914 6378
mp 92 253 6379
intro 6380
mp 254 3810 6381
intro 6382
dne 6383
intro 6384
spec 2643 96 2644
s 3811
+ 6387 0
= 6388 3811
imp 6389 83
all 6390
imp 6391 83
spec 143 206 253
+ 111 224
+ 6394 0
= 6395 3811
imp 6396 83
all 6397
imp 6398 83
= 6388 6394
imp 6400 83
all 6401
imp 6402 83
s 204
+ 6404 0
+ 203 2632
= 6405 6406
imp 6407 83
all 6408
imp 6409 83
+ 6406 0
= 6411 8
imp 6412 83
all 6413
imp 6414 83
= 6405 8
imp 6416 83
all 6417
imp 6418 83
imp 6415 6419
imp 6410 6420
s 3861
+ 6422 0
= 6423 20
imp 6424 83
all 6425
imp 6426 83
= 6423 8
imp 6428 83
all 6429
imp 6430 83
imp 92 6431
imp 6427 6432
all 6433
+ 96 2694
s 206
spec 109 6436 253
spec 6434 6435 6437
spec 6421 206 6438
+ 6436 1
= 6440 6435
spec 6401 1 253
+ 6387 1
= 6443 0
+ 348 4153
+ 51 6445
= 0 6394
= 6394 0
+ 955 2714
+ 954 2713
= 6450 6445
+ 962 2721
+ 195 4159
= 6452 6453
+ 967 2726
+ 51 6453
= 6455 6456
imp 6454 6457
imp 636 6458
+ 973 2735
= 6460 8
+ 978 2738
= 6462 644
imp 6461 6463
imp 636 6464
all 6465
+ 985 2747
= 6467 8
+ 990 2750
= 6469 213
imp 6468 6470
imp 649 6471
all 6472
all 6473
spec 1008 2713 1009
spec 6474 1 6475
spec 6466 6445 6476
spec 6459 0 6477
mp 636 6478 678
+ 1019 2766
+ 51 4159
= 6480 6481
imp 4369 6482
imp 636 6483
+ 1027 2774
= 6485 644
imp 4375 6486
imp 636 6487
all 6488
+ 1036 2782
= 6490 213
imp 4382 6491
imp 649 6492
all 6493
all 6494
+ 1044 506
= 6496 213
imp 814 6497
imp 649 6498
all 6499
all 6500
all 6501
spec 671 714 672
spec 6502 2712 6503
spec 6495 1 6504
spec 6489 4153 6505
spec 6484 8 6506
mp 636 6507 678
mp 4367 6508 4443
mp 6451 6479 6509
= 6394 1096
imp 2898 6511
imp 1095 6512
= 6406 11
imp 2902 6514
imp 1100 6515
all 6516
spec 1111 2694 1112
spec 6517 955 6518
spec 6513 2714 6519
mp 1093 6520 1190
mp 2897 6521 3183
subst 6448 6449 6446 6510 6522
refl 6435
law 6524
subst 6447 6435 6446 6523 6525
+ 6446 1642
+ 6445 1316
= 6528 6445
+ 6453 1321
= 6530 6453
+ 6456 1648
= 6532 6456
imp 6531 6533
imp 636 6534
+ 349 4168
+ 6536 1330
= 6537 8
+ 51 6536
+ 6539 1659
= 6540 644
imp 6538 6541
imp 636 6542
all 6543
+ 335 4178
+ 6545 1340
= 6546 8
+ 51 6545
+ 6548 1671
= 6549 213
imp 6547 6550
imp 649 6551
all 6552
all 6553
+ 360 4189
+ 6555 96
= 6556 8
+ 51 6555
+ 6558 506
= 6559 213
imp 6557 6560
imp 649 6561
all 6562
all 6563
all 6564
spec 671 6445 672
spec 6565 1316 6566
spec 6554 1 6567
spec 6544 6445 6568
spec 6535 0 6569
mp 636 6570 678
+ 4153 956
= 6572 4153
+ 4159 963
= 6574 4159
+ 6481 1375
= 6576 6481
imp 6575 6577
imp 636 6578
+ 4168 974
= 6580 8
+ 51 4168
+ 6582 1382
= 6583 644
imp 6581 6584
imp 636 6585
all 6586
+ 4178 986
= 6588 8
+ 51 4178
+ 6590 1390
= 6591 213
imp 6589 6592
imp 649 6593
all 6594
all 6595
+ 51 4189
+ 6597 506
= 6598 213
imp 4234 6599
imp 649 6600
all 6601
all 6602
all 6603
spec 671 4153 672
spec 6604 956 6605
spec 6596 1 6606
spec 6587 4153 6607
spec 6579 8 6608
mp 636 6609 678
+ 4253 1058
= 6611 4253
imp 4252 6612
imp 636 6613
+ 4260 1063
= 6615 644
imp 4259 6616
imp 636 6617
all 6618
+ 4268 1069
= 6620 213
imp 4267 6621
imp 649 6622
all 6623
all 6624
+ 4275 506
= 6626 213
imp 4034 6627
imp 649 6628
all 6629
all 6630
all 6631
spec 671 3899 672
spec 6632 717 6633
spec 6625 1 6634
spec 6619 3899 6635
spec 6614 20 6636
mp 636 6637 678
mp 4250 6638 4309
mp 6573 6610 6639
mp 6529 6571 6640
= 6436 6446
+ 348 6453
= 6387 6643
+ 6643 0
= 6443 6645
imp 1818 6646
imp 6644 6647
= 6404 8
+ 6404 1
= 6650 11
imp 1818 6651
imp 6649 6652
all 6653
= 6422 8
+ 6422 20
= 6656 11
imp 183 6657
imp 6655 6658
all 6659
all 6660
spec 190 6436 253
spec 6661 1 6662
spec 6654 6446 6663
spec 6648 1642 6664
= 6387 0
+ 54 206
+ 54 3811
= 6668 0
+ 1315 5236
+ 352 5235
= 6671 6445
+ 368 5241
= 6673 6453
+ 1324 5244
= 6675 6456
imp 6674 6676
imp 636 6677
+ 390 5250
= 6679 8
+ 1333 5253
= 6681 644
imp 6680 6682
imp 636 6683
all 6684
+ 412 5260
= 6686 8
+ 1343 5263
= 6688 213
imp 6687 6689
imp 649 6690
all 6691
all 6692
spec 2963 5235 2964
spec 6693 1 6694
spec 6685 6445 6695
spec 6678 0 6696
mp 636 6697 678
+ 351 5234
= 6699 4153
+ 367 5240
= 6701 4159
+ 477 5292
= 6703 6481
imp 6702 6704
imp 636 6705
+ 389 5249
= 6707 8
+ 486 5299
= 6709 644
imp 6708 6710
imp 636 6711
all 6712
+ 411 5259
= 6714 8
+ 496 5307
= 6716 213
imp 6715 6717
imp 649 6718
all 6719
all 6720
spec 1406 5234 1407
spec 6721 1 6722
spec 6713 4153 6723
spec 6706 8 6724
mp 636 6725 678
+ 350 5001
= 6727 3899
+ 366 5008
= 6729 3906
+ 548 5334
= 6731 4253
imp 6730 6732
imp 636 6733
+ 388 5018
= 6735 8
+ 557 5341
= 6737 644
imp 6736 6738
imp 636 6739
all 6740
+ 410 5029
= 6742 8
+ 566 5349
= 6744 213
imp 6743 6745
imp 649 6746
all 6747
all 6748
spec 1445 5001 1446
spec 6749 1 6750
spec 6741 3899 6751
spec 6734 20 6752
mp 636 6753 678
+ 594 5148
= 6755 4053
imp 3035 6756
imp 358 6757
+ 603 5155
= 6759 396
imp 3042 6760
imp 358 6761
all 6762
+ 612 5163
= 6764 213
imp 3050 6765
imp 401 6766
all 6767
all 6768
spec 1970 2913 1971
spec 6769 54 6770
spec 6763 2705 6771
spec 6758 96 6772
mp 358 6773 468
mp 3033 6774 3090
mp 6728 6754 6775
mp 6700 6726 6776
mp 6672 6698 6777
= 6668 1529
imp 5417 6779
imp 1528 6780
= 204 0
+ 54 204
= 6783 11
imp 6782 6784
imp 1533 6785
all 6786
spec 1539 206 1540
spec 6787 1315 6788
spec 6781 5236 6789
mp 1526 6790 1598
mp 5394 6791 5555
subst 6669 6670 6446 6778 6792
spec 193 206 253
subst 6666 6667 6446 6793 6794
mp 6642 6665 6795
mp 1814 6796 2448
subst 6444 6527 6446 6641 6797
subst 6444 6446 6435 6526 6798
mp 6441 6442 6799
intro 6800
mp 6403 6439 6801
= 6411 3762
imp 6803 83
all 6804
imp 6805 83
imp 2637 6806
imp 5874 6807
spec 5891 2694 5892
spec 6808 96 6809
mp 236 6810 253
mp 229 6811 253
mp 6399 6802 6812
mp 6392 6393 6813
intro 6814
mp 252 6386 6815
mp 236 253 6816
mp 237 6385 6817
intro 6818
mp 252 6386 253
mp 236 6819 6820
mp 92 253 6821
intro 6822
+ 258 230
+ 6824 20
s 6825
+ 6826 0
= 6827 6825
imp 6828 83
all 6829
imp 6830 83
+ 267 243
+ 6832 8
spec 143 6833 253
+ 111 3838
+ 6835 96
+ 6836 9
+ 6837 0
= 6838 6825
imp 6839 83
all 6840
imp 6841 83
= 6827 6837
imp 6843 83
all 6844
imp 6845 83
+ 282 3838
+ 6847 96
s 6848
+ 6849 0
+ 203 3863
+ 6851 111
+ 6852 130
= 6850 6853
imp 6854 83
all 6855
imp 6856 83
+ 6853 0
= 6858 8
imp 6859 83
all 6860
imp 6861 83
= 6850 8
imp 6863 83
all 6864
imp 6865 83
imp 6862 6866
imp 6857 6867
+ 305 3863
+ 6869 111
s 6870
+ 6871 0
= 6872 20
imp 6873 83
all 6874
imp 6875 83
= 6872 8
imp 6877 83
all 6878
imp 6879 83
imp 92 6880
imp 6876 6881
all 6882
+ 96 230
+ 6884 20
+ 6885 147
s 6833
spec 109 6887 253
spec 6883 6886 6888
spec 6868 6833 6889
+ 6887 1
= 6891 6886
spec 6844 1 253
+ 6826 1
= 6894 0
+ 335 3891
+ 334 6896
+ 333 6897
+ 332 6898
+ 55 6899
= 0 6837
= 6837 0
+ 51 339
+ 6903 353
+ 339 352
= 6905 6899
+ 372 368
+ 360 3891
+ 359 6908
+ 334 6909
+ 333 6910
= 6907 6911
+ 51 372
+ 6913 375
+ 55 6911
= 6914 6915
imp 6912 6916
imp 358 6917
+ 1655 390
= 6919 8
+ 51 1655
+ 6921 394
= 6922 396
imp 6920 6923
imp 358 6924
all 6925
+ 1667 412
= 6927 8
+ 51 1667
+ 6929 416
= 6930 213
imp 6928 6931
imp 401 6932
all 6933
all 6934
+ 51 1680
+ 6936 433
= 6937 213
imp 1682 6938
imp 401 6939
all 6940
all 6941
all 6942
spec 449 339 462
spec 6943 352 6944
spec 6935 54 6945
spec 6926 6899 6946
spec 6918 0 6947
mp 358 6948 468
+ 338 351
= 6950 6898
+ 371 367
= 6952 6910
+ 479 477
+ 55 6910
= 6954 6955
imp 6953 6956
imp 473 6957
+ 1654 389
= 6959 8
+ 1707 486
= 6961 396
imp 6960 6962
imp 473 6963
all 6964
+ 1666 411
= 6966 8
+ 1715 496
= 6968 213
imp 6967 6969
imp 492 6970
all 6971
all 6972
spec 1731 351 1732
spec 6973 54 6974
spec 6965 6898 6975
spec 6958 8 6976
mp 473 6977 541
+ 337 350
= 6979 6897
+ 370 366
= 6981 6909
+ 550 548
+ 55 6909
= 6983 6984
imp 6982 6985
imp 473 6986
+ 1653 388
= 6988 8
+ 1748 557
= 6990 396
imp 6989 6991
imp 473 6992
all 6993
+ 1665 410
= 6995 8
+ 1756 566
= 6997 213
imp 6996 6998
imp 492 6999
all 7000
all 7001
spec 1772 350 1773
spec 7002 54 7003
spec 6994 6897 7004
spec 6987 20 7005
mp 473 7006 541
+ 336 336
= 7008 6896
+ 365 365
= 7010 6908
+ 596 594
+ 55 6908
= 7012 7013
imp 7011 7014
imp 473 7015
+ 387 387
= 7017 8
+ 1783 603
= 7019 396
imp 7018 7020
imp 473 7021
all 7022
+ 409 409
= 7024 8
+ 1789 612
= 7026 213
imp 7025 7027
imp 492 7028
all 7029
all 7030
spec 1803 336 1804
spec 7031 54 7032
spec 7023 6896 7033
spec 7016 96 7034
mp 473 7035 541
+ 638 638
+ 51 3891
= 7037 7038
imp 4091 7039
imp 636 7040
= 7037 644
imp 4097 7042
imp 636 7043
all 7044
= 7037 213
imp 4097 7046
imp 649 7047
all 7048
all 7049
spec 1513 54 1514
spec 7050 1 7051
spec 7045 3891 7052
spec 7041 111 7053
mp 636 7054 678
mp 4091 7055 4120
mp 7009 7036 7056
mp 6980 7007 7057
mp 6951 6978 7058
mp 6906 6949 7059
= 6885 6903
+ 348 372
= 6836 7062
+ 7062 0
= 6837 7064
imp 689 7065
imp 7063 7066
= 6852 8
= 6853 11
imp 695 7069
imp 7068 7070
all 7071
+ 111 54
+ 202 7073
+ 7074 203
= 7075 8
+ 7075 20
= 7077 11
imp 183 7078
imp 7076 7079
all 7080
all 7081
spec 190 6885 253
spec 7082 147 7083
spec 7072 6903 7084
spec 7067 353 7085
= 6836 0
+ 195 337
+ 332 7088
+ 51 7089
+ 7090 720
+ 7089 719
= 7092 339
+ 349 370
+ 333 7094
+ 7095 728
= 7096 372
+ 51 7095
+ 7098 732
= 7099 6913
imp 7097 7100
imp 636 7101
+ 335 1653
+ 334 7103
+ 7104 741
= 7105 8
+ 51 7104
+ 7107 745
= 7108 644
imp 7106 7109
imp 636 7110
all 7111
+ 360 1665
+ 359 7113
+ 7114 755
= 7115 8
+ 51 7114
+ 7117 759
= 7118 213
imp 7116 7119
imp 649 7120
all 7121
all 7122
+ 382 1678
+ 381 7124
+ 7125 96
= 7126 8
+ 51 7125
+ 7128 506
= 7129 213
imp 7127 7130
imp 649 7131
all 7132
all 7133
all 7134
spec 671 7089 672
spec 7135 719 7136
spec 7123 1 7137
spec 7112 339 7138
spec 7102 0 7139
mp 636 7140 678
+ 7088 718
= 7142 338
+ 7094 727
= 7144 371
+ 55 7094
+ 7146 789
= 7147 479
imp 7145 7148
imp 473 7149
+ 7103 740
= 7151 8
+ 55 7103
+ 7153 797
= 7154 396
imp 7152 7155
imp 473 7156
all 7157
+ 7113 754
= 7159 8
+ 55 7113
+ 7161 806
= 7162 213
imp 7160 7163
imp 492 7164
all 7165
all 7166
+ 7124 96
= 7168 8
+ 55 7124
+ 7170 506
= 7171 213
imp 7169 7172
imp 492 7173
all 7174
all 7175
all 7176
spec 522 7088 535
spec 7177 718 7178
spec 7167 54 7179
spec 7158 338 7180
spec 7150 8 7181
mp 473 7182 541
+ 51 370
+ 7184 834
= 7185 550
imp 1741 7186
imp 358 7187
+ 51 1653
+ 7189 842
= 7190 396
imp 1747 7191
imp 358 7192
all 7193
+ 51 1665
+ 7195 851
= 7196 213
imp 1755 7197
imp 401 7198
all 7199
all 7200
+ 51 1678
+ 7202 433
= 7203 213
imp 1764 7204
imp 401 7205
all 7206
all 7207
all 7208
spec 449 337 462
spec 7209 717 7210
spec 7201 54 7211
spec 7194 337 7212
spec 7188 20 7213
mp 358 7214 468
mp 1739 7215 1810
mp 7143 7183 7216
mp 7093 7141 7217
= 6884 7090
+ 348 7095
= 6835 7220
+ 7220 0
= 6836 7222
imp 931 7223
imp 7221 7224
= 6851 8
= 6852 11
imp 937 7227
imp 7226 7228
all 7229
= 7074 8
+ 7074 20
= 7232 11
imp 183 7233
imp 7231 7234
all 7235
all 7236
spec 190 6884 253
spec 7237 20 7238
spec 7230 7090 7239
spec 7225 720 7240
= 6835 0
+ 332 351
+ 51 7243
+ 955 7244
+ 954 7243
= 7246 7089
+ 333 367
+ 962 7248
= 7249 7095
+ 51 7248
+ 967 7251
= 7252 7098
imp 7250 7253
imp 636 7254
+ 334 389
+ 973 7256
= 7257 8
+ 51 7256
+ 978 7259
= 7260 644
imp 7258 7261
imp 636 7262
all 7263
+ 359 411
+ 985 7265
= 7266 8
+ 51 7265
+ 990 7268
= 7269 213
imp 7267 7270
imp 649 7271
all 7272
all 7273
spec 1008 7243 1009
spec 7274 1 7275
spec 7264 7089 7276
spec 7255 0 7277
mp 636 7278 678
+ 714 351
= 7280 7088
+ 724 367
= 7282 7094
+ 55 367
+ 1019 7284
= 7285 7146
imp 7283 7286
imp 358 7287
+ 737 389
= 7289 8
+ 55 389
+ 1027 7291
= 7292 396
imp 7290 7293
imp 358 7294
all 7295
+ 751 411
= 7297 8
+ 55 411
+ 1036 7299
= 7300 213
imp 7298 7301
imp 401 7302
all 7303
all 7304
spec 1051 351 1052
spec 7305 54 7306
spec 7296 7088 7307
spec 7288 8 7308
mp 358 7309 468
+ 833 548
= 7311 7184
imp 546 7312
imp 636 7313
+ 841 557
= 7315 644
imp 555 7316
imp 636 7317
all 7318
+ 850 566
= 7320 213
imp 564 7321
imp 649 7322
all 7323
all 7324
spec 1082 350 1083
spec 7325 1 7326
spec 7319 337 7327
spec 7314 20 7328
mp 636 7329 678
mp 544 7330 681
mp 7281 7310 7331
mp 7247 7279 7332
= 230 7244
= 6835 1096
imp 5217 7335
imp 1095 7336
= 3863 0
= 6851 11
imp 7338 7339
imp 1100 7340
all 7341
spec 1111 230 1112
spec 7342 955 7343
spec 7337 7244 7344
mp 1093 7345 1190
+ 958 1315
+ 957 352
= 7348 7243
+ 964 368
= 7350 7248
+ 968 1324
= 7352 7251
imp 7351 7353
imp 636 7354
+ 975 390
= 7356 8
+ 979 1333
= 7358 644
imp 7357 7359
imp 636 7360
all 7361
+ 987 412
= 7363 8
+ 991 1343
= 7365 213
imp 7364 7366
imp 649 7367
all 7368
all 7369
+ 381 5584
+ 7371 96
= 7372 8
+ 51 7371
+ 7374 506
= 7375 213
imp 7373 7376
imp 649 7377
all 7378
all 7379
all 7380
spec 671 957 672
spec 7381 352 7382
spec 7370 1 7383
spec 7362 7243 7384
spec 7355 0 7385
mp 636 7386 678
+ 1020 477
= 7388 7284
imp 5605 7389
imp 473 7390
+ 1028 486
= 7392 396
imp 5611 7393
imp 473 7394
all 7395
+ 1037 496
= 7397 213
imp 5618 7398
imp 492 7399
all 7400
all 7401
+ 55 5584
+ 7403 506
= 7404 213
imp 5626 7405
imp 492 7406
all 7407
all 7408
all 7409
spec 522 956 535
spec 7410 351 7411
spec 7402 54 7412
spec 7396 351 7413
spec 7391 8 7414
mp 473 7415 541
mp 5603 7416 5699
mp 7349 7387 7417
= 20 1192
+ 1192 0
= 3838 7420
imp 1545 7421
imp 7419 7422
= 3863 11
imp 1545 7424
imp 182 7425
all 7426
= 117 11
imp 183 7428
imp 2387 7429
all 7430
all 7431
spec 190 8 253
spec 7432 54 7433
spec 7427 958 7434
spec 7423 1315 7435
mp 1092 7436 1256
mp 1526 7437 1598
subst 5217 7347 7244 7418 7438
mp 7334 7346 7439
subst 7242 7245 7090 7333 7440
mp 7219 7241 7441
mp 927 7442 1309
subst 7087 7091 6903 7218 7443
mp 7061 7086 7444
mp 685 7445 1636
subst 6902 6904 6900 7060 7446
refl 6886
law 7448
subst 6901 6886 6900 7447 7449
+ 6900 1642
+ 6899 1316
= 7452 6899
+ 6911 1321
= 7454 6911
+ 6915 1648
= 7456 6915
imp 7455 7457
imp 473 7458
+ 382 3891
+ 381 7460
+ 359 7461
+ 334 7462
+ 7463 1330
= 7464 8
+ 55 7463
+ 7466 1659
= 7467 396
imp 7465 7468
imp 473 7469
all 7470
+ 404 3891
+ 402 7472
+ 381 7473
+ 359 7474
+ 7475 1340
= 7476 8
+ 55 7475
+ 7478 1671
= 7479 213
imp 7477 7480
imp 492 7481
all 7482
all 7483
+ 425 3891
+ 423 7485
+ 402 7486
+ 381 7487
+ 7488 96
= 7489 8
+ 55 7488
+ 7491 506
= 7492 213
imp 7490 7493
imp 492 7494
all 7495
all 7496
all 7497
spec 522 6899 535
spec 7498 1316 7499
spec 7484 54 7500
spec 7471 6899 7501
spec 7459 0 7502
mp 473 7503 541
+ 6898 956
= 7505 6898
+ 6910 963
= 7507 6910
+ 6955 1375
= 7509 6955
imp 7508 7510
imp 473 7511
+ 7462 974
= 7513 8
+ 55 7462
+ 7515 1382
= 7516 396
imp 7514 7517
imp 473 7518
all 7519
+ 7474 986
= 7521 8
+ 55 7474
+ 7523 1390
= 7524 213
imp 7522 7525
imp 492 7526
all 7527
all 7528
+ 7487 96
= 7530 8
+ 55 7487
+ 7532 506
= 7533 213
imp 7531 7534
imp 492 7535
all 7536
all 7537
all 7538
spec 522 6898 535
spec 7539 956 7540
spec 7529 54 7541
spec 7520 6898 7542
spec 7512 8 7543
mp 473 7544 541
+ 6897 717
= 7546 6897
+ 6909 726
= 7548 6909
+ 6984 1058
= 7550 6984
imp 7549 7551
imp 473 7552
+ 7461 739
= 7554 8
+ 55 7461
+ 7556 1063
= 7557 396
imp 7555 7558
imp 473 7559
all 7560
+ 7473 753
= 7562 8
+ 55 7473
+ 7564 1069
= 7565 213
imp 7563 7566
imp 492 7567
all 7568
all 7569
+ 7486 96
= 7571 8
+ 55 7486
+ 7573 506
= 7574 213
imp 7572 7575
imp 492 7576
all 7577
all 7578
all 7579
spec 522 6897 535
spec 7580 717 7581
spec 7570 54 7582
spec 7561 6897 7583
spec 7553 20 7584
mp 473 7585 541
+ 6896 343
= 7587 6896
+ 6908 361
= 7589 6908
+ 7013 876
= 7591 7013
imp 7590 7592
imp 473 7593
+ 7460 383
= 7595 8
+ 55 7460
+ 7597 883
= 7598 396
imp 7596 7599
imp 473 7600
all 7601
+ 7472 405
= 7603 8
+ 55 7472
+ 7605 891
= 7606 213
imp 7604 7607
imp 492 7608
all 7609
all 7610
+ 7485 96
= 7612 8
+ 55 7485
+ 7614 506
= 7615 213
imp 7613 7616
imp 492 7617
all 7618
all 7619
all 7620
spec 522 6896 535
spec 7621 343 7622
spec 7611 54 7623
spec 7602 6896 7624
spec 7594 96 7625
mp 473 7626 541
+ 7038 637
= 7628 7038
imp 4646 7629
imp 636 7630
= 7628 644
imp 4651 7632
imp 636 7633
all 7634
= 7628 213
imp 4651 7636
imp 649 7637
all 7638
all 7639
+ 7038 506
= 7641 213
imp 4662 7642
imp 649 7643
all 7644
all 7645
all 7646
spec 671 3891 672
spec 7647 1 7648
spec 7640 1 7649
spec 7635 3891 7650
spec 7631 111 7651
mp 636 7652 678
mp 4646 7653 4676
mp 7588 7627 7654
mp 7547 7586 7655
mp 7506 7545 7656
mp 7453 7504 7657
= 6887 6900
+ 332 6911
= 6826 7660
+ 7660 0
= 6894 7662
imp 1818 7663
imp 7661 7664
= 6849 8
+ 6849 1
= 7667 11
imp 1818 7668
imp 7666 7669
all 7670
= 6871 8
+ 6871 20
= 7673 11
imp 183 7674
imp 7672 7675
all 7676
all 7677
spec 190 6887 253
spec 7678 1 7679
spec 7671 6900 7680
spec 7665 1642 7681
= 6826 0
+ 54 6833
+ 54 6825
= 7685 0
+ 1315 340
+ 352 339
= 7688 6899
+ 368 372
= 7690 6911
+ 1324 377
= 7692 6915
imp 7691 7693
imp 358 7694
+ 390 1655
= 7696 8
+ 1333 1658
= 7698 396
imp 7697 7699
imp 358 7700
all 7701
+ 412 1667
= 7703 8
+ 1343 1670
= 7705 213
imp 7704 7706
imp 401 7707
all 7708
all 7709
spec 1364 339 1365
spec 7710 54 7711
spec 7702 6899 7712
spec 7695 0 7713
mp 358 7714 468
+ 351 338
= 7716 6898
+ 367 371
= 7718 6910
+ 477 479
= 7720 6955
imp 7719 7721
imp 358 7722
+ 389 1654
= 7724 8
+ 486 1707
= 7726 396
imp 7725 7727
imp 358 7728
all 7729
+ 411 1666
= 7731 8
+ 496 1715
= 7733 213
imp 7732 7734
imp 401 7735
all 7736
all 7737
spec 1906 338 1907
spec 7738 54 7739
spec 7730 6898 7740
spec 7723 8 7741
mp 358 7742 468
+ 350 337
= 7744 6897
+ 366 370
= 7746 6909
+ 548 550
= 7748 6984
imp 7747 7749
imp 358 7750
+ 388 1653
= 7752 8
+ 557 1748
= 7754 396
imp 7753 7755
imp 358 7756
all 7757
+ 410 1665
= 7759 8
+ 566 1756
= 7761 213
imp 7760 7762
imp 401 7763
all 7764
all 7765
spec 1942 337 1943
spec 7766 54 7767
spec 7758 6897 7768
spec 7751 20 7769
mp 358 7770 468
+ 594 596
= 7772 7013
imp 7011 7773
imp 358 7774
+ 603 1783
= 7776 396
imp 7018 7777
imp 358 7778
all 7779
+ 612 1789
= 7781 213
imp 7025 7782
imp 401 7783
all 7784
all 7785
spec 1970 336 1971
spec 7786 54 7787
spec 7780 6896 7788
spec 7775 96 7789
mp 358 7790 468
mp 7009 7791 7056
mp 7745 7771 7792
mp 7717 7743 7793
mp 7689 7715 7794
= 6833 340
= 6825 0
= 7685 1529
imp 7797 7798
imp 1528 7799
= 6848 0
+ 54 6848
= 7802 11
imp 7801 7803
imp 1533 7804
all 7805
spec 1539 6833 1540
spec 7806 1315 7807
spec 7800 340 7808
mp 1526 7809 1598
+ 348 338
+ 55 7811
+ 7812 958
+ 7811 957
= 7814 339
+ 195 371
+ 7816 964
= 7817 372
+ 55 7816
+ 7819 968
= 7820 377
imp 7818 7821
imp 473 7822
+ 349 1654
+ 7824 975
= 7825 8
+ 55 7824
+ 7827 979
= 7828 396
imp 7826 7829
imp 473 7830
all 7831
+ 335 1666
+ 7833 987
= 7834 8
+ 55 7833
+ 7836 991
= 7837 213
imp 7835 7838
imp 492 7839
all 7840
all 7841
+ 360 1679
+ 7843 96
= 7844 8
+ 55 7843
+ 7846 506
= 7847 213
imp 7845 7848
imp 492 7849
all 7850
all 7851
all 7852
spec 522 7811 535
spec 7853 957 7854
spec 7842 54 7855
spec 7832 339 7856
spec 7823 0 7857
mp 473 7858 541
+ 51 371
+ 7860 1020
= 7861 479
imp 1700 7862
imp 358 7863
+ 51 1654
+ 7865 1028
= 7866 396
imp 1706 7867
imp 358 7868
all 7869
+ 51 1666
+ 7871 1037
= 7872 213
imp 1714 7873
imp 401 7874
all 7875
all 7876
+ 51 1679
+ 7878 433
= 7879 213
imp 1723 7880
imp 401 7881
all 7882
all 7883
all 7884
spec 449 338 462
spec 7885 956 7886
spec 7877 54 7887
spec 7870 338 7888
spec 7864 8 7889
mp 358 7890 468
mp 1698 7891 1811
mp 7815 7859 7892
= 6832 7812
+ 332 7816
= 6824 7895
+ 7895 0
= 6825 7897
imp 183 7898
imp 7896 7899
= 6847 8
= 6848 11
imp 931 7902
imp 7901 7903
all 7904
= 6869 8
+ 6869 20
= 7907 11
imp 183 7908
imp 7906 7909
all 7910
all 7911
spec 190 6832 253
spec 7912 8 7913
spec 7905 7812 7914
spec 7900 958 7915
= 6824 0
+ 2132 353
+ 1996 352
= 7919 7811
+ 2001 368
= 7921 7816
+ 2138 375
= 7923 7819
imp 7922 7924
imp 358 7925
+ 2009 390
= 7927 8
+ 2145 394
= 7929 396
imp 7928 7930
imp 358 7931
all 7932
+ 2018 412
= 7934 8
+ 2153 416
= 7936 213
imp 7935 7937
imp 401 7938
all 7939
all 7940
spec 2167 352 2168
spec 7941 54 7942
spec 7933 7811 7943
spec 7926 0 7944
mp 358 7945 468
+ 2049 477
= 7947 7860
imp 475 7948
imp 636 7949
+ 2056 486
= 7951 644
imp 484 7952
imp 636 7953
all 7954
+ 2064 496
= 7956 213
imp 494 7957
imp 649 7958
all 7959
all 7960
spec 2195 351 2196
spec 7961 1 7962
spec 7955 338 7963
spec 7950 8 7964
mp 636 7965 678
mp 471 7966 682
mp 7920 7946 7967
= 6824 2207
imp 5211 7969
imp 2206 7970
= 6847 11
imp 5217 7972
imp 2211 7973
all 7974
spec 2222 243 2223
spec 7975 2132 7976
spec 7971 353 7977
mp 2204 7978 2405
mp 5207 7979 5717
subst 7917 7918 7812 7968 7980
mp 7894 7916 7981
mp 1092 7982 1256
subst 7797 7813 340 7893 7983
mp 7796 7810 7984
subst 7686 7687 6900 7795 7985
spec 193 6833 253
subst 7683 7684 6900 7986 7987
mp 7659 7682 7988
mp 1814 7989 2448
subst 6895 7451 6900 7658 7990
subst 6895 6900 6886 7450 7991
mp 6892 6893 7992
intro 7993
mp 6846 6890 7994
+ 6836 0
= 7996 6824
imp 7997 83
all 7998
imp 7999 83
+ 6852 0
= 8001 6847
imp 8002 83
all 8003
imp 8004 83
+ 6847 8
= 6858 8006
imp 8007 83
all 8008
imp 8009 83
imp 166 8010
imp 8005 8011
+ 7075 0
= 8013 6869
imp 8014 83
all 8015
imp 8016 83
+ 7077 0
+ 6869 8
= 8018 8019
imp 8020 83
all 8021
imp 8022 83
imp 92 8023
imp 8017 8024
all 8025
+ 203 54
+ 403 8027
+ 8028 202
+ 8029 0
= 8030 96
imp 8031 83
all 8032
imp 8033 83
+ 8029 20
+ 8035 0
= 8036 119
imp 8037 83
all 8038
imp 8039 83
imp 92 8040
imp 8034 8041
all 8042
all 8043
spec 128 6885 253
spec 8044 6832 8045
spec 8026 147 8046
spec 8012 8 8047
+ 6835 0
= 8049 258
imp 8050 83
all 8051
imp 8052 83
+ 6851 0
= 8054 282
imp 8055 83
all 8056
imp 8057 83
= 8001 2520
imp 8059 83
all 8060
imp 8061 83
imp 2519 8062
imp 8058 8063
+ 7074 0
= 8065 305
imp 8066 83
all 8067
imp 8068 83
+ 7232 0
= 8070 2533
imp 8071 83
all 8072
imp 8073 83
imp 92 8074
imp 8069 8075
all 8076
+ 8028 0
= 8078 96
imp 8079 83
all 8080
imp 8081 83
+ 8028 20
+ 8083 0
= 8084 119
imp 8085 83
all 8086
imp 8087 83
imp 92 8088
imp 8082 8089
all 8090
all 8091
spec 128 6884 253
spec 8092 267 8093
spec 8077 20 8094
spec 8064 243 8095
+ 3838 0
= 8097 111
imp 8098 83
all 8099
imp 8100 83
+ 3863 0
= 8102 8
imp 8103 83
all 8104
imp 8105 83
= 8054 2569
imp 8107 83
all 8108
imp 8109 83
imp 8106 8110
imp 2568 8111
spec 2589 230 2606
spec 8112 96 8113
mp 116 8114 253
imp 5217 8106
spec 94 230 253
spec 8116 96 8117
mp 231 8118 253
mp 8101 8115 8119
mp 8053 8096 8120
mp 5790 8121 5906
mp 8000 8048 8122
mp 174 8123 253
mp 6842 7995 8124
mp 6831 6834 8125
intro 8126
mp 255 257 8127
intro 8128
+ 258 203
s 8130
+ 8131 0
= 8132 8130
imp 8133 83
all 8134
imp 8135 83
+ 267 111
spec 143 8137 253
+ 6394 96
+ 8139 0
= 8140 8130
imp 8141 83
all 8142
imp 8143 83
= 8132 8139
imp 8145 83
all 8146
imp 8147 83
+ 282 202
s 8149
+ 8150 0
+ 6406 111
= 8151 8152
imp 8153 83
all 8154
imp 8155 83
+ 8152 0
= 8157 8
imp 8158 83
all 8159
imp 8160 83
= 8151 8
imp 8162 83
all 8163
imp 8164 83
imp 8161 8165
imp 8156 8166
+ 305 403
s 8168
+ 8169 0
= 8170 20
imp 8171 83
all 8172
imp 8173 83
= 8170 8
imp 8175 83
all 8176
imp 8177 83
imp 92 8178
imp 8174 8179
all 8180
+ 6435 20
s 8137
spec 109 8183 253
spec 8181 8182 8184
spec 8167 8137 8185
+ 8183 1
= 8187 8182
spec 8146 1 253
+ 8131 1
= 8190 0
+ 51 4865
= 0 8139
= 8139 0
+ 6446 720
+ 6445 719
= 8196 4865
+ 6453 728
= 8198 4870
+ 6456 732
+ 51 4870
= 8200 8201
imp 8199 8202
imp 636 8203
+ 6536 741
= 8205 8
+ 6539 745
= 8207 644
imp 8206 8208
imp 636 8209
all 8210
+ 6545 755
= 8212 8
+ 6548 759
= 8214 213
imp 8213 8215
imp 649 8216
all 8217
all 8218
spec 6565 719 6566
spec 8219 1 8220
spec 8211 4865 8221
spec 8204 0 8222
mp 636 8223 678
+ 6481 789
= 8225 4918
imp 4210 8226
imp 636 8227
+ 6582 797
= 8229 644
imp 4217 8230
imp 636 8231
all 8232
+ 6590 806
= 8234 213
imp 4225 8235
imp 649 8236
all 8237
all 8238
spec 6604 718 6605
spec 8239 1 8240
spec 8233 3900 8241
spec 8228 8 8242
mp 636 8243 678
mp 4208 8244 4310
mp 8197 8224 8245
= 6435 6446
= 6394 6643
= 8139 6645
imp 931 8249
imp 8248 8250
= 6406 8
= 8152 11
imp 937 8253
imp 8252 8254
all 8255
+ 202 4138
= 8257 8
+ 8257 20
= 8259 11
imp 183 8260
imp 8258 8261
all 8262
all 8263
spec 190 6435 253
spec 8264 20 8265
spec 8256 6446 8266
spec 8251 720 8267
mp 8247 8268 6523
mp 927 8269 1309
subst 8194 8195 8192 8246 8270
refl 8182
law 8272
subst 8193 8182 8192 8271 8273
+ 8192 1642
+ 4865 1316
= 8276 4865
+ 4870 1321
= 8278 4870
+ 8201 1648
= 8280 8201
imp 8279 8281
imp 636 8282
+ 4878 1330
= 8284 8
+ 51 4878
+ 8286 1659
= 8287 644
imp 8285 8288
imp 636 8289
all 8290
+ 4887 1340
= 8292 8
+ 51 4887
+ 8294 1671
= 8295 213
imp 8293 8296
imp 649 8297
all 8298
all 8299
+ 51 4897
+ 8301 506
= 8302 213
imp 4899 8303
imp 649 8304
all 8305
all 8306
all 8307
spec 671 4865 672
spec 8308 1316 8309
spec 8300 1 8310
spec 8291 4865 8311
spec 8283 0 8312
mp 636 8313 678
+ 4918 1375
= 8315 4918
imp 4917 8316
imp 636 8317
+ 4925 1382
= 8319 644
imp 4924 8320
imp 636 8321
all 8322
+ 4933 1390
= 8324 213
imp 4932 8325
imp 649 8326
all 8327
all 8328
+ 4940 506
= 8330 213
imp 3991 8331
imp 649 8332
all 8333
all 8334
all 8335
spec 671 3900 672
spec 8336 956 8337
spec 8329 1 8338
spec 8323 3900 8339
spec 8318 8 8340
mp 636 8341 678
mp 4915 8342 4974
mp 8277 8314 8343
= 8183 8192
+ 348 4870
= 8131 8346
+ 8346 0
= 8190 8348
imp 1818 8349
imp 8347 8350
= 8150 8
+ 8150 1
= 8353 11
imp 1818 8354
imp 8352 8355
all 8356
= 8169 8
+ 8169 20
= 8359 11
imp 183 8360
imp 8358 8361
all 8362
all 8363
spec 190 8183 253
spec 8364 1 8365
spec 8357 8192 8366
spec 8351 1642 8367
= 8131 0
+ 54 8137
+ 54 8130
= 8371 0
+ 1315 5004
+ 352 5003
= 8374 4865
+ 368 5010
= 8376 4870
+ 1324 5013
= 8378 8201
imp 8377 8379
imp 636 8380
+ 390 5020
= 8382 8
+ 1333 5023
= 8384 644
imp 8383 8385
imp 636 8386
all 8387
+ 412 5031
= 8389 8
+ 1343 5034
= 8391 213
imp 8390 8392
imp 649 8393
all 8394
all 8395
spec 2963 5003 2964
spec 8396 1 8397
spec 8388 4865 8398
spec 8381 0 8399
mp 636 8400 678
+ 351 5002
= 8402 3900
+ 367 5009
= 8404 3907
+ 477 5064
= 8406 4918
imp 8405 8407
imp 636 8408
+ 389 5019
= 8410 8
+ 486 5071
= 8412 644
imp 8411 8413
imp 636 8414
all 8415
+ 411 5030
= 8417 8
+ 496 5079
= 8419 213
imp 8418 8420
imp 649 8421
all 8422
all 8423
spec 1406 5002 1407
spec 8424 1 8425
spec 8416 3900 8426
spec 8409 8 8427
mp 636 8428 678
+ 548 5106
= 8430 4010
imp 6730 8431
imp 358 8432
+ 557 5113
= 8434 396
imp 6736 8435
imp 358 8436
all 8437
+ 566 5121
= 8439 213
imp 6743 8440
imp 401 8441
all 8442
all 8443
spec 1942 5001 1943
spec 8444 54 8445
spec 8438 3899 8446
spec 8433 20 8447
mp 358 8448 468
mp 6728 8449 6775
mp 8403 8429 8450
mp 8375 8401 8451
= 8137 5004
= 8130 0
= 8371 1529
imp 8454 8455
imp 1528 8456
= 8149 0
+ 54 8149
= 8459 11
imp 8458 8460
imp 1533 8461
all 8462
spec 1539 8137 1540
spec 8463 1315 8464
spec 8457 5004 8465
mp 1526 8466 1598
+ 2132 2917
+ 1996 2916
= 8469 5003
+ 2001 2924
= 8471 5010
+ 2138 2927
= 8473 5013
imp 8472 8474
imp 636 8475
+ 2009 2935
= 8477 8
+ 2145 2938
= 8479 644
imp 8478 8480
imp 636 8481
all 8482
+ 2018 2947
= 8484 8
+ 2153 2950
= 8486 213
imp 8485 8487
imp 649 8488
all 8489
all 8490
+ 2160 506
= 8492 213
imp 2030 8493
imp 649 8494
all 8495
all 8496
all 8497
spec 671 1996 672
spec 8498 2916 8499
spec 8491 1 8500
spec 8483 5003 8501
spec 8476 0 8502
mp 636 8503 678
+ 345 2915
= 8505 5002
+ 363 2923
= 8507 5009
+ 2049 2974
= 8509 5064
imp 8508 8510
imp 636 8511
+ 385 2934
= 8513 8
+ 2056 2981
= 8515 644
imp 8514 8516
imp 636 8517
all 8518
+ 407 2946
= 8520 8
+ 2064 2989
= 8522 213
imp 8521 8523
imp 649 8524
all 8525
all 8526
spec 2195 2915 2196
spec 8527 1 8528
spec 8519 5002 8529
spec 8512 8 8530
mp 636 8531 678
+ 344 2914
= 8533 5001
+ 362 2922
= 8535 5008
+ 547 3005
= 8537 5106
imp 8536 8538
imp 473 8539
+ 384 2933
= 8541 8
+ 556 3012
= 8543 396
imp 8542 8544
imp 473 8545
all 8546
+ 406 2945
= 8548 8
+ 565 3020
= 8550 213
imp 8549 8551
imp 492 8552
all 8553
all 8554
spec 582 2914 583
spec 8555 54 8556
spec 8547 5001 8557
spec 8540 20 8558
mp 473 8559 541
+ 593 3036
= 8561 5148
imp 6258 8562
imp 473 8563
+ 602 3043
= 8565 396
imp 6264 8566
imp 473 8567
all 8568
+ 611 3051
= 8570 213
imp 6271 8571
imp 492 8572
all 8573
all 8574
spec 628 2913 629
spec 8575 54 8576
spec 8569 2913 8577
spec 8564 96 8578
mp 473 8579 541
mp 6256 8580 6301
mp 8534 8560 8581
mp 8506 8532 8582
mp 8470 8504 8583
= 8130 2207
imp 2388 8585
imp 2206 8586
= 8149 11
imp 3099 8588
imp 2211 8589
all 8590
spec 2222 111 2223
spec 8591 2132 8592
spec 8587 2917 8593
mp 2204 8594 2405
mp 3095 8595 3179
subst 8454 8468 5004 8584 8596
mp 8453 8467 8597
subst 8372 8373 8192 8452 8598
spec 193 8137 253
subst 8369 8370 8192 8599 8600
mp 8345 8368 8601
mp 1814 8602 2448
subst 8191 8275 8192 8344 8603
subst 8191 8192 8182 8274 8604
mp 8188 8189 8605
intro 8606
mp 8148 8186 8607
= 6395 258
imp 8609 83
all 8610
imp 8611 83
= 6411 282
imp 8613 83
all 8614
imp 8615 83
= 8157 2520
imp 8617 83
all 8618
imp 8619 83
imp 2519 8620
imp 8616 8621
+ 8257 0
= 8623 305
imp 8624 83
all 8625
imp 8626 83
+ 8259 0
= 8628 2533
imp 8629 83
all 8630
imp 8631 83
imp 92 8632
imp 8627 8633
all 8634
+ 403 5765
+ 8636 0
= 8637 96
imp 8638 83
all 8639
imp 8640 83
+ 8636 20
+ 8642 0
= 8643 119
imp 8644 83
all 8645
imp 8646 83
imp 92 8647
imp 8641 8648
all 8649
all 8650
spec 128 6435 253
spec 8651 267 8652
spec 8635 20 8653
spec 8622 111 8654
= 6411 2569
imp 8656 83
all 8657
imp 8658 83
imp 2637 8659
imp 2568 8660
spec 2589 2694 2606
spec 8661 96 8662
mp 116 8663 253
mp 229 8664 253
mp 8612 8655 8665
mp 249 8666 253
mp 8144 8608 8667
mp 8136 8138 8668
intro 8669
mp 5915 5923 8670
mp 242 253 8671
mp 244 8129 8672
intro 8673
imp 236 83
= 2564 8
imp 8676 83
all 8677
imp 8678 83
imp 8679 83
= 10 203
imp 8681 83
all 8682
imp 8683 83
imp 8680 8684
spec 176 96 253
spec 8685 111 8686
s 282
+ 8688 0
= 8689 282
imp 8690 83
all 8691
imp 8692 83
spec 143 258 253
+ 224 111
+ 8695 0
= 8696 282
imp 8697 83
all 8698
imp 8699 83
= 8689 8695
imp 8701 83
all 8702
imp 8703 83
s 305
+ 8705 0
+ 2632 203
= 8706 8707
imp 8708 83
all 8709
imp 8710 83
+ 8707 0
= 8712 8
imp 8713 83
all 8714
imp 8715 83
= 8706 8
imp 8717 83
all 8718
imp 8719 83
imp 8716 8720
imp 8711 8721
+ 202 403
s 8723
+ 8724 0
= 8725 20
imp 8726 83
all 8727
imp 8728 83
= 8725 8
imp 8730 83
all 8731
imp 8732 83
imp 92 8733
imp 8729 8734
all 8735
+ 2694 96
s 258
spec 109 8738 253
spec 8736 8737 8739
spec 8722 258 8740
+ 8738 1
= 8742 8737
spec 8702 1 253
+ 8688 1
= 8745 0
= 0 8695
= 8695 0
+ 2714 955
+ 2713 954
= 8750 6445
+ 2721 962
= 8752 6453
+ 2726 967
= 8754 6456
imp 8753 8755
imp 636 8756
+ 2735 973
= 8758 8
+ 2738 978
= 8760 644
imp 8759 8761
imp 636 8762
all 8763
+ 2747 985
= 8765 8
+ 2750 990
= 8767 213
imp 8766 8768
imp 649 8769
all 8770
all 8771
spec 6023 954 6024
spec 8772 1 8773
spec 8764 6445 8774
spec 8757 0 8775
mp 636 8776 678
+ 2712 714
= 8778 4153
+ 2720 724
= 8780 4159
+ 2766 1019
= 8782 6481
imp 8781 8783
imp 636 8784
+ 2734 737
= 8786 8
+ 2774 1027
= 8788 644
imp 8787 8789
imp 636 8790
all 8791
+ 2746 751
= 8793 8
+ 2782 1036
= 8795 213
imp 8794 8796
imp 649 8797
all 8798
all 8799
spec 6062 714 6063
spec 8800 1 8801
spec 8792 4153 8802
spec 8785 8 8803
mp 636 8804 678
+ 2706 344
= 8806 3899
+ 2719 362
= 8808 3906
+ 2798 833
= 8810 4253
imp 8809 8811
imp 636 8812
+ 2733 384
= 8814 8
+ 2806 841
= 8816 644
imp 8815 8817
imp 636 8818
all 8819
+ 2745 406
= 8821 8
+ 2814 850
= 8823 213
imp 8822 8824
imp 649 8825
all 8826
all 8827
+ 6084 506
= 8829 213
imp 3307 8830
imp 649 8831
all 8832
all 8833
all 8834
spec 671 2706 672
spec 8835 344 8836
spec 8828 1 8837
spec 8820 3899 8838
spec 8813 20 8839
mp 636 8840 678
+ 2830 593
= 8842 4053
imp 3325 8843
imp 358 8844
+ 2837 602
= 8846 396
imp 3331 8847
imp 358 8848
all 8849
+ 2845 611
= 8851 213
imp 3338 8852
imp 401 8853
all 8854
all 8855
+ 3347 433
= 8857 213
imp 3346 8858
imp 401 8859
all 8860
all 8861
all 8862
spec 449 2705 462
spec 8863 343 8864
spec 8856 54 8865
spec 8850 2705 8866
spec 8845 96 8867
mp 358 8868 468
mp 3323 8869 3387
mp 8807 8841 8870
mp 8779 8805 8871
mp 8751 8777 8872
= 8695 6103
imp 937 8874
imp 6102 8875
= 8707 11
imp 2388 8877
imp 6107 8878
all 8879
spec 6118 96 6119
spec 8880 2714 8881
spec 8876 955 8882
mp 2897 8883 3183
mp 1093 8884 1190
subst 8748 8749 6446 8873 8885
refl 8737
law 8887
subst 8747 8737 6446 8886 8888
= 8738 6446
= 8688 6643
= 8745 6645
imp 1818 8892
imp 8891 8893
= 8705 8
+ 8705 1
= 8896 11
imp 1818 8897
imp 8895 8898
all 8899
= 8724 8
+ 8724 20
= 8902 11
imp 183 8903
imp 8901 8904
all 8905
all 8906
spec 190 8738 253
spec 8907 1 8908
spec 8900 6446 8909
spec 8894 1642 8910
= 8688 0
+ 54 258
+ 54 282
= 8914 0
= 258 5236
= 282 0
= 8914 1529
imp 8917 8918
imp 1528 8919
= 305 0
+ 54 305
= 8922 11
imp 8921 8923
imp 1533 8924
all 8925
spec 1539 258 1540
spec 8926 1315 8927
spec 8920 5236 8928
mp 1526 8929 1598
+ 955 2917
+ 954 2916
= 8932 5235
+ 962 2924
= 8934 5241
+ 967 2927
= 8936 5244
imp 8935 8937
imp 636 8938
+ 973 2935
= 8940 8
+ 978 2938
= 8942 644
imp 8941 8943
imp 636 8944
all 8945
+ 985 2947
= 8947 8
+ 990 2950
= 8949 213
imp 8948 8950
imp 649 8951
all 8952
all 8953
spec 1008 2916 1009
spec 8954 1 8955
spec 8946 5235 8956
spec 8939 0 8957
mp 636 8958 678
+ 714 2915
= 8960 5234
+ 724 2923
= 8962 5240
+ 1019 2974
= 8964 5292
imp 8963 8965
imp 636 8966
+ 737 2934
= 8968 8
+ 1027 2981
= 8970 644
imp 8969 8971
imp 636 8972
all 8973
+ 751 2946
= 8975 8
+ 1036 2989
= 8977 213
imp 8976 8978
imp 649 8979
all 8980
all 8981
spec 6502 2915 6503
spec 8982 1 8983
spec 8974 5234 8984
spec 8967 8 8985
mp 636 8986 678
+ 833 3005
= 8988 5334
imp 8536 8989
imp 636 8990
+ 841 3012
= 8992 644
imp 8542 8993
imp 636 8994
all 8995
+ 850 3020
= 8997 213
imp 8549 8998
imp 649 8999
all 9000
all 9001
spec 1082 2914 1083
spec 9002 1 9003
spec 8996 5001 9004
spec 8991 20 9005
mp 636 9006 678
mp 8534 9007 8581
mp 8961 8987 9008
mp 8933 8959 9009
= 282 1096
imp 2388 9011
imp 1095 9012
= 305 11
imp 3099 9014
imp 1100 9015
all 9016
spec 1111 111 1112
spec 9017 955 9018
spec 9013 2917 9019
mp 1093 9020 1190
mp 3095 9021 3179
subst 8917 8931 5236 9010 9022
mp 8916 8930 9023
subst 8915 6670 6446 6778 9024
spec 193 258 253
subst 8912 8913 6446 9025 9026
mp 8890 8911 9027
mp 1814 9028 2448
subst 8746 6527 6446 6641 9029
subst 8746 6446 8737 8889 9030
mp 8743 8744 9031
intro 9032
mp 8704 8741 9033
= 2633 203
imp 9035 83
all 9036
imp 9037 83
= 8712 2582
imp 9039 83
all 9040
imp 9041 83
imp 8679 9042
imp 9038 9043
= 6340 202
imp 9045 83
all 9046
imp 9047 83
= 6345 3762
imp 9049 83
all 9050
imp 9051 83
imp 92 9052
imp 9048 9053
all 9054
spec 6367 96 6368
spec 9055 96 9056
spec 9044 111 9057
mp 229 9058 253
mp 236 9059 253
mp 8700 9034 9060
mp 8693 8694 9061
intro 9062
mp 8675 8687 9063
mp 229 253 9064
mp 231 8674 9065
mp 92 253 9066
intro 9067
mp 252 6823 9068
intro 9069
dne 9070
intro 9071
imp 251 83
imp 245 9073
mp 251 253 253
intro 9075
intro 9076
mp 9074 253 9077
intro 9078
dne 9079
mp 251 9072 9080
intro 9081
mp 245 253 253
intro 9083
intro 9084
mp 9074 253 9085
intro 9086
dne 9087
mp 245 9082 9088
intro 9089
imp 238 83
imp 232 9091
mp 238 253 253
intro 9093
intro 9094
mp 9092 253 9095
intro 9096
dne 9097
mp 238 9090 9098
intro 9099
mp 232 253 253
intro 9101
intro 9102
mp 9092 253 9103
intro 9104
dne 9105
mp 232 9100 9106
intro 9107
intro 9108
intro 9109
gen 9110
gen 9111
gen 9112
gen 9113
gen 9114
intro 9115
* 403 8
+ 9117 203
* 202 8
+ 9119 111
+ 9118 9120
= 9121 0
* 204 0
+ 9123 206
* 3861 8
+ 9125 3811
= 9126 0
+ 70 206
* 96 8
+ 9129 3811
+ 9129 0
= 9130 9131
refl 9128
law 9133
subst 9132 206 8 253 9134
+ 64 3811
= 9126 9136
refl 9124
law 9138
subst 9137 204 20 253 9139
subst 9127 9128 213 9135 9140
* 0 203
* 0 202
+ 9143 258
+ 9142 9144
= 0 9126
+ 9142 9143
+ 9147 258
* 8 202
* 8 403
+ 9149 9150
+ 9151 0
+ 9150 0
+ 9149 9153
= 9152 9154
* 20 403
+ 9156 8
+ 9157 0
+ 9156 11
= 9158 9159
all 9160
spec 26 9142 253
spec 9161 9143 9162
spec 9155 258 9163
+ 9147 206
+ 9151 3811
= 9166 9152
+ 0 203
= 2564 9168
spec 18 111 253
spec 9169 96 9170
refl 9165
law 9172
subst 9167 206 258 9171 9173
+ 0 3811
= 9126 9175
= 9125 0
* 305 0
* 8723 8
= 9179 0
+ 210 208
+ 9119 9117
= 9182 0
+ 9142 208
+ 9149 9117
+ 9149 0
= 9185 9186
* 403 0
* 0 403
= 9188 9189
spec 66 202 253
spec 9190 0 9191
refl 9184
law 9193
subst 9187 208 9143 9192 9194
+ 0 9117
= 9182 9196
= 208 9143
spec 66 203 253
spec 9198 0 9199
refl 9181
law 9201
subst 9197 210 9142 9200 9202
subst 9183 9184 9147 9195 9203
* 8723 0
+ 208 9188
= 9205 9206
* 3774 0
+ 9188 59
= 9208 9209
all 9210
spec 80 203 253
spec 9211 202 9212
spec 9207 0 9213
subst 9180 9181 9147 9204 9214
= 9125 64
+ 0 403
= 2590 9217
spec 18 202 253
spec 9218 203 9219
refl 9123
law 9221
subst 9216 204 305 9220 9222
subst 9177 9178 9147 9215 9223
subst 9176 9123 9147 9224 9139
subst 9127 9165 9148 9174 9225
subst 9127 9148 9145 9164 9226
subst 9146 9124 9145 9227 9139
+ 9143 111
+ 9142 96
+ 9229 9230
+ 9150 203
+ 9149 111
+ 9232 9233
= 9234 0
+ 9142 258
+ 9143 9236
+ 9150 9186
= 9238 9154
* 20 424
+ 9240 11
+ 9240 0
+ 8 9242
= 9241 9243
all 9244
spec 37 9143 253
spec 9245 9142 9246
spec 9239 258 9247
+ 111 9230
+ 9143 9249
+ 203 9233
+ 9150 9251
= 9252 9153
= 9251 0
+ 9142 206
+ 9149 3811
= 9256 9186
refl 9255
law 9258
subst 9257 206 258 9171 9259
+ 203 9186
+ 9149 2564
= 9261 9262
+ 202 11
+ 8 2576
= 9264 9265
all 9266
spec 37 111 253
spec 9267 9142 9268
spec 9263 96 9269
subst 9254 9255 9236 9260 9270
refl 9250
law 9272
subst 9253 9249 9236 9271 9273
+ 9232 0
+ 9150 2564
= 9275 9276
+ 9240 8
+ 9278 0
= 9279 9241
all 9280
spec 26 9143 253
spec 9281 111 9282
spec 9277 9230 9283
subst 9235 9250 9237 9274 9284
subst 9235 9237 9145 9248 9285
+ 9229 211
+ 9232 9120
= 9288 9275
+ 0 111
= 9120 9290
refl 211
law 9292
subst 9291 210 9142 9200 9293
refl 9287
law 9295
subst 9289 211 9230 9294 9296
+ 0 9120
= 9121 9298
= 9118 9168
refl 209
law 9301
subst 9300 208 9143 9192 9302
refl 212
law 9304
subst 9299 209 9229 9303 9305
subst 9122 9287 9231 9297 9306
subst 9122 9231 9145 9286 9307
subst 9122 9145 9124 9228 9308
subst 9122 9124 213 9141 9309
intro 9310
intro 9311
gen 9312
gen 9313
gen 9314
gen 9315
gen 9316
gen 9317
gen 9318
mp 223 9116 9319
intro 9320
+ 349 8
= 0 9322
= 9322 0
spec 6 0 253
= 9322 16
refl 196
law 9327
subst 9326 195 1 1162 9328
subst 9324 5 0 9325 9329
subst 9323 196 0 9330 9328
subst 183 0 196 9331 253
intro 9332
gen 9333
gen 9334
gen 9335
mp 201 9321 9336
intro 9337
spec 18 0 253
spec 17 54 9339
s 2
s 1201
= 9342 147
refl 9341
law 9344
subst 9343 2 0 1604 9345
addS 0 1
law 9347
subst 5211 9341 147 9346 9348
subst 5902 243 147 9349 5904
subst 689 243 192 9340 9350
gen 9351
mp 194 9338 9352
intro 9353
= 206 0
+ 8 20
= 267 28
refl 9356
law 9358
subst 9357 20 0 253 9359
+ 0 96
= 206 9361
refl 184
law 9363
subst 9362 96 8 253 9364
subst 9355 9356 11 9360 9365
intro 9366
intro 9367
gen 9368
gen 9369
gen 9370
gen 9371
mp 191 9354 9372
intro 9373
imp 158 83
spec 176 0 253
spec 175 8 9376
mp 9375 9377 253
mp 166 253 9378
intro 9379
dne 9380
intro 9381
gen 9382
gen 9383
mp 181 9374 9384
intro 9385
imp 2619 83
spec 169 0 253
spec 168 8 9388
imp 105 83
= 11 96
imp 9391 83
all 9392
imp 9393 83
imp 9390 9394
spec 160 8 253
spec 9395 0 9396
mp 154 9397 253
mp 158 9389 9398
spec 2610 0 2611
subst 2619 0 8 253 2621
mp 88 9400 9401
mp 92 253 9402
intro 9403
mp 9387 9399 9404
intro 9405
gen 9406
gen 9407
mp 177 9386 9408
intro 9409
s 96
+ 9411 0
= 9412 20
imp 9413 83
all 9414
imp 9415 83
spec 152 0 253
mp 146 9417 253
+ 2694 0
= 9419 96
imp 9420 83
all 9421
imp 9422 83
spec 9421 0 253
+ 2694 8
= 9425 0
= 0 96
= 0 117
refl 119
law 9429
subst 9428 119 20 253 9430
refl 20
law 9432
subst 9427 20 119 9431 9433
= 9425 112
refl 8
law 9436
subst 250 8 147 253 9437
+ 54 9361
+ 96 147
+ 111 9
= 0 9441
= 9441 0
+ 96 192
+ 111 1313
= 9445 0
+ 54 97
+ 54 2569
= 9448 192
= 112 9290
spec 18 96 253
spec 9450 0 9451
refl 9447
law 9453
subst 9449 97 9361 9452 9454
+ 111 192
+ 54 112
= 9456 9457
+ 203 11
+ 8 2564
= 9459 9460
all 9461
spec 37 96 253
spec 9462 54 9463
spec 9458 0 9464
subst 9446 9447 9439 9455 9465
= 9441 112
refl 9440
law 9468
subst 9467 147 192 9351 9469
subst 9443 9444 9439 9466 9470
subst 9442 9440 9439 9471 9469
+ 1505 0
+ 2911 8
= 9474 0
+ 2911 0
= 9476 9457
+ 1313 0
+ 54 11
= 9478 9479
all 9480
spec 26 54 253
spec 9481 96 9482
spec 9477 0 9483
subst 9475 9447 9439 9455 9484
= 9425 16
= 2694 0
spec 9450 54 9451
= 0 7073
= 7073 0
s 1131
s 3130
= 9492 147
refl 9491
law 9494
subst 9493 1131 96 1133 9495
addS 96 1
law 9497
subst 9490 9491 9411 9496 9498
refl 3863
law 9500
subst 9489 3863 9411 9499 9501
subst 9487 3863 1505 9488 9502
refl 9412
law 9504
subst 9486 9411 1505 9503 9505
subst 9426 9473 9439 9485 9506
subst 9426 9439 9440 9472 9507
subst 9435 147 8 9438 9508
subst 9426 119 20 9434 9509
mp 9413 9424 9510
intro 9511
mp 9423 253 9512
intro 9513
gen 9514
mp 150 9418 9515
intro 9516
dne 9517
mp 9416 253 9518
intro 9519
= 96 97
subst 2619 0 1 253 2621
= 0 1131
refl 1273
law 9524
subst 9523 1273 20 1275 9525
subst 9521 1 0 9522 9526
subst 931 28 8 253 9527
mp 40 253 9528
intro 9529
dne 9530
mp 9416 253 9531
intro 9532
mp 146 9520 9533
intro 9534
dne 9535
mp 9416 253 9536
intro 9537
gen 9538
mp 91 253 9539
intro 9540
dne 9541
intro 9542
intro 9543
gen 9544
gen 9545
mp 170 9410 9546
intro 9547
= 11 130
imp 9549 83
all 9550
imp 9551 83
imp 178 9552
all 9553
imp 160 9554
all 9555
imp 86 83
= 11 1
imp 9558 83
all 9559
imp 9560 83
imp 9557 9561
all 9562
ind 160
spec 86 0 253
mp 86 253 9565
intro 9566
dne 9567
intro 9568
gen 9569
mp 9563 9564 9570
= 28 9411
imp 9572 83
all 9573
imp 9574 83
= 11 2694
imp 9576 83
all 9577
imp 9578 83
spec 137 0 253
spec 136 20 9580
= 11 111
imp 9582 83
all 9583
imp 9584 83
imp 5916 9585
spec 9586 0 253
= 9419 8
imp 9588 83
all 9589
imp 9590 83
= 9419 9
imp 9592 83
all 9593
imp 9594 83
imp 2519 9595
spec 137 20 253
spec 9596 0 9597
mp 105 9598 253
subst 9591 147 8 9438 9599
mp 9416 253 9600
intro 9601
mp 9390 9587 9602
mp 9394 9581 9603
subst 9579 147 8 9438 9604
mp 9575 253 9605
intro 9606
gen 9607
mp 150 9418 9608
intro 9609
dne 9610
mp 9552 253 9611
intro 9612
= 11 9411
imp 9614 83
all 9615
imp 9616 83
spec 86 9 253
subst 9617 1 0 9522 9618
mp 9552 253 9619
intro 9620
mp 146 9613 9621
intro 9622
dne 9623
intro 9624
gen 9625
intro 9626
gen 9627
mp 9556 9571 9628
mp 161 9548 9629
intro 9630
= 147 1
imp 9632 83
= 9 147
imp 9634 83
all 9635
imp 9636 83
imp 9633 9637
imp 152 9638
all 9639
imp 2437 83
= 1 147
imp 9642 83
all 9643
imp 9644 83
imp 9641 9645
ind 152
mp 2437 253 2443
intro 9648
dne 9649
intro 9650
mp 9646 9647 9651
= 147 147
spec 9635 0 253
refl 147
law 9655
mp 9653 9654 9656
intro 9657
intro 9658
intro 9659
gen 9660
mp 9640 9652 9661
mp 153 9631 9662
intro 9663
nz 0
law 9665
+ 8 147
= 9667 1201
+ 0 9
= 9669 2
= 9 1
imp 9670 9671
+ 0 130
= 9673 16
= 130 8
imp 9674 9675
all 9676
spec 49 147 253
spec 9677 1 9678
spec 9672 8 9679
+ 20 9
= 9681 0
+ 130 8
= 9683 0
= 0 1273
refl 1201
law 9686
subst 9685 1201 8 1203 9687
subst 9684 8 1201 9688 253
+ 54 16
= 0 9683
+ 1534 8
= 9692 0
+ 54 21
= 9694 192
= 28 45
spec 18 8 253
spec 9696 0 9697
refl 9479
law 9699
subst 9695 11 16 9698 9700
+ 1534 0
+ 54 28
= 9702 9703
spec 9481 8 9482
spec 9704 0 9705
subst 9693 9479 9690 9701 9706
= 9683 16
spec 9696 54 9697
= 0 3838
s 1273
= 9711 147
refl 9342
law 9713
subst 9712 1201 8 1203 9714
addS 8 1
law 9716
subst 5217 9342 9 9715 9717
refl 230
law 9719
subst 9710 230 9 9718 9720
subst 695 230 1313 9709 9721
refl 10
law 9723
subst 9708 9 1313 9722 9724
subst 9684 9478 9690 9707 9725
subst 9691 10 9690 9726 9724
+ 8 192
+ 20 1313
= 9729 0
+ 20 192
= 9731 9703
+ 96 11
+ 8 97
= 9733 9734
all 9735
spec 37 8 253
spec 9736 54 9737
spec 9732 0 9738
subst 9730 9479 9690 9701 9739
= 9681 28
refl 9667
law 9742
subst 9741 147 192 9351 9743
subst 9682 9728 9690 9740 9744
subst 9682 9690 10 9727 9745
subst 9682 10 1201 9689 9746
mp 9668 9680 9747
mp 9632 9666 9748
mp 83 253 9749
intro 9750
gen 9751
mp 141 253 9752
intro 9753
dne 9754
intro 9755
gen 9756
mp 144 9664 9757
intro 9758
= 9412 130
imp 9760 83
all 9761
imp 9762 83
spec 9761 0 253
+ 9411 8
= 9765 147
= 0 119
refl 28
law 9768
subst 9767 28 8 253 9769
subst 250 8 28 9770 9437
= 9765 0
+ 54 45
s 28
s 119
= 0 9775
= 9775 0
+ 45 54
+ 8 96
+ 9779 54
= 9780 0
+ 0 1534
= 9728 9479
spec 37 0 253
spec 36 54 9784
spec 9783 20 9785
+ 0 3838
+ 8 3863
= 9788 11
= 97 9361
spec 18 20 253
spec 9790 54 9791
refl 9787
law 9793
subst 9789 3838 1534 9792 9794
+ 9779 0
= 9796 9734
spec 26 0 253
spec 25 20 9798
spec 9797 54 9799
subst 9781 9787 9782 9795 9800
subst 9781 9782 9773 9786 9801
s 45
= 0 9780
+ 45 1
s 9805
+ 9779 1
s 9807
= 9808 147
add0 45
law 9810
refl 9806
law 9812
subst 9809 9805 45 9811 9813
addS 45 1
law 9815
subst 9781 9806 9803 9814 9816
refl 9778
law 9818
subst 9804 9778 9803 9817 9819
= 9775 147
spec 9790 0 9791
refl 9774
law 9823
subst 9821 28 45 9822 9824
subst 9777 9803 9778 9820 9825
subst 9777 9778 9773 9802 9826
subst 9776 9774 9773 9827 9824
+ 1505 8
= 9829 0
+ 54 119
= 9831 192
refl 9703
law 9833
subst 9832 28 45 9822 9834
= 9473 9447
spec 9481 20 9482
spec 9836 0 9837
subst 9830 9703 9773 9835 9838
= 9765 16
= 9411 0
= 0 3863
= 9491 147
refl 9711
law 9844
subst 9843 1273 20 1275 9845
addS 20 1
law 9847
subst 7338 9711 130 9846 9848
refl 3838
law 9850
subst 9842 3838 130 9849 9851
subst 9841 3838 1534 9792 9852
refl 131
law 9854
subst 9840 130 1534 9853 9855
subst 9772 9702 9773 9839 9856
subst 9772 9773 9774 9828 9857
subst 9766 28 8 9771 9858
mp 132 9764 9859
intro 9860
mp 9763 253 9861
intro 9862
gen 9863
mp 91 253 9864
intro 9865
dne 9866
intro 9867
gen 9868
gen 9869
mp 138 9759 9870
intro 9871
= 2511 117
imp 9873 83
all 9874
imp 9875 83
= 2527 287
imp 9877 83
all 9878
imp 9879 83
+ 287 11
= 9881 117
spec 9878 11 253
+ 700 21
= 9884 9361
= 0 203
= 0 1106
refl 2582
law 9888
subst 9887 2582 111 253 9889
refl 111
law 9891
subst 9886 111 2582 9890 9892
= 9884 2581
= 0 2569
refl 97
law 9896
subst 9895 97 20 253 9897
subst 9427 20 97 9898 9433
= 9884 0
+ 8 5924
+ 0 9901
+ 2582 97
+ 1106 2569
= 0 9904
= 9904 0
+ 8 203
+ 9907 9361
+ 20 202
+ 8 111
+ 9909 9910
= 9911 0
+ 0 5924
+ 8 9913
spec 9736 0 9737
spec 35 5924 9915
+ 203 9361
+ 8 9917
+ 202 9910
+ 20 9919
= 9920 28
= 9919 0
+ 0 287
+ 8 700
= 9924 11
+ 0 202
= 2576 9926
spec 18 203 253
spec 9927 96 9928
refl 9923
law 9930
subst 9925 287 5924 9929 9931
+ 403 11
+ 8 2590
= 9933 9934
all 9935
spec 37 203 253
spec 9936 0 9937
spec 9266 96 9938
subst 9922 9923 9913 9932 9939
refl 9918
law 9941
subst 9921 9917 9913 9940 9942
+ 9909 0
+ 20 2576
= 9944 9945
+ 119 0
= 9947 9733
all 9948
spec 26 8 253
spec 9949 203 9950
spec 9946 9361 9951
subst 9912 9918 9914 9943 9952
subst 9912 9914 9902 9916 9953
+ 9907 97
+ 9909 2569
= 9956 9944
refl 9955
law 9958
subst 9957 97 9361 9452 9959
+ 0 2569
= 9904 9961
spec 9927 8 9928
refl 9903
law 9964
subst 9962 2582 9907 9963 9965
subst 9906 9955 9908 9960 9966
subst 9906 9908 9902 9954 9967
subst 9905 9903 9902 9968 9965
+ 5924 16
+ 5943 9356
= 9971 0
+ 0 9907
+ 96 9973
+ 8 9909
+ 111 9975
= 9976 0
+ 96 9907
+ 0 9978
+ 111 9909
+ 8 9980
= 9981 11
+ 111 28
+ 20 112
= 9983 9984
spec 9462 8 9463
spec 9985 203 9986
refl 9979
law 9988
subst 9982 9978 9901 9987 9989
+ 111 11
+ 8 112
= 9991 9992
spec 9462 0 9463
spec 9993 9907 9994
subst 9977 9979 9902 9990 9995
+ 203 16
+ 96 9997
+ 202 9356
+ 111 9999
= 10000 112
= 9999 0
+ 0 2582
+ 8 1106
= 10004 11
refl 10003
law 10006
subst 10005 2582 9907 9963 10007
spec 9266 8 9938
subst 10002 10003 9973 10008 10009
refl 9998
law 10011
subst 10001 9997 9973 10010 10012
+ 5943 0
+ 111 2576
= 10014 10015
+ 2582 0
= 10017 9459
all 10018
spec 26 96 253
spec 10019 203 10020
spec 10016 16 10021
subst 9972 9998 9974 10013 10022
subst 9972 9974 9902 9996 10023
+ 5924 11
+ 5943 21
= 10026 10014
refl 10025
law 10028
subst 10027 11 16 9698 10029
+ 0 21
= 9884 10031
refl 9881
law 10033
subst 10032 287 5924 9929 10034
subst 9900 10025 9970 10030 10035
subst 9900 9970 9902 10024 10036
subst 9900 9902 9903 9969 10037
subst 9894 97 20 9899 10038
subst 9885 2582 111 9893 10039
mp 9882 9883 10040
intro 10041
mp 9880 253 10042
intro 10043
gen 10044
mp 100 253 10045
intro 10046
dne 10047
mp 9876 253 10048
intro 10049
gen 10050
mp 115 253 10051
intro 10052
dne 10053
intro 10054
intro 10055
gen 10056
gen 10057
gen 10058
gen 10059
mp 129 9872 10060
intro 10061
= 112 20
imp 10063 83
all 10064
imp 10065 83
= 2564 96
imp 10067 83
all 10068
imp 10069 83
= 9991 20
spec 10068 11 253
+ 203 21
= 10073 0
= 10073 16
= 0 111
= 0 2393
refl 2569
law 10078
subst 10077 2569 96 253 10079
refl 96
law 10081
subst 10076 96 2569 10080 10082
+ 0 9910
+ 2569 0
+ 2393 8
= 0 10086
= 10086 0
+ 9910 0
+ 20 203
+ 10090 8
= 10091 0
+ 8 9290
spec 35 111 9915
+ 20 2582
= 10095 28
spec 9169 0 9170
refl 9992
law 10098
subst 10096 112 9290 10097 10099
+ 10090 0
+ 20 2564
= 10101 10102
spec 9949 111 9950
spec 10103 0 10104
subst 10092 9992 10093 10100 10105
subst 10092 10093 10084 10094 10106
= 10086 16
spec 9169 8 9170
refl 10085
law 10110
subst 10108 2569 9910 10109 10111
subst 10088 10089 10084 10107 10112
subst 10087 10085 10084 10113 10111
+ 111 16
+ 203 9356
= 10116 0
+ 8 2393
= 10118 11
refl 9961
law 10120
subst 10119 2569 9910 10109 10121
spec 9267 0 9268
spec 9461 8 10123
subst 10117 9961 10084 10122 10124
= 10073 2564
refl 9991
law 10127
subst 10126 11 16 9698 10128
subst 10074 10115 10084 10125 10129
subst 10074 10084 10085 10114 10130
subst 10075 2569 96 10083 10131
subst 10074 97 20 9899 10132
mp 10071 10072 10133
intro 10134
mp 10070 253 10135
intro 10136
gen 10137
mp 100 253 10138
intro 10139
dne 10140
mp 10066 253 10141
intro 10142
gen 10143
mp 100 253 10144
intro 10145
dne 10146
intro 10147
intro 10148
gen 10149
gen 10150
gen 10151
mp 110 10062 10152
intro 10153
= 1201 0
spec 90 1 253
= 1273 0
subst 10157 8 0 253 1203
mp 10155 10156 10158
intro 10159
intro 10160
gen 10161
gen 10162
mp 95 10154 10163
intro 10164
spec 84 0 253
mp 6 10166 9325
intro 10167
gen 10168
mp 87 10165 10169
intro 10170
* 184 8
= 10172 0
* 0 21
* 8 184
= 10175 0
* 0 20
+ 10177 64
* 8 96
* 8 20
+ 10179 10180
= 10181 0
+ 70 64
+ 9129 10180
= 10184 9131
spec 66 0 253
spec 65 8 10186
refl 10183
law 10188
subst 10185 64 59 10187 10189
+ 0 10180
= 10181 10191
spec 65 20 10186
refl 10178
law 10194
subst 10192 10177 70 10193 10195
subst 10182 10183 77 10190 10196
* 8 97
+ 10179 59
= 10198 10199
spec 74 0 253
spec 73 20 10201
spec 10200 8 10202
subst 10176 10178 77 10197 10203
* 184 0
* 0 184
= 10205 10206
spec 66 21 253
spec 10207 0 10208
subst 10173 10174 77 10204 10209
gen 10210
gen 10211
gen 10212
mp 81 10171 10213
intro 10214
* 20 9667
* 20 147
+ 69 10217
= 10216 10218
imp 72 10219
all 10220
* 8 2
* 8 1
+ 59 10223
= 10222 10224
ind 72
* 20 1201
= 10227 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 10231 10232
* 20 1
= 0 10234
mul0 8
law 10236
refl 10223
law 10238
subst 10235 10223 1 10237 10239
refl 10230
law 10241
subst 10233 1 10223 10240 10242
= 0 10231
add0 59
law 10245
subst 10244 10230 59 10246 10242
subst 10229 10230 10224 10243 10247
= 10227 70
refl 10222
law 10250
subst 10249 2 0 1604 10251
subst 10228 59 10224 10248 10252
mp 10225 10226 10253
* 96 9681
= 10255 0
* 20 12
s 21
* 96 10258
= 10259 0
+ 68 20
* 96 21
+ 10262 96
= 10263 0
+ 71 20
* 96 20
+ 10266 9129
+ 10267 96
= 10268 0
+ 70 20
+ 69 10270
+ 9129 96
+ 10266 10272
+ 10266 0
= 10273 10274
* 96 9
= 0 10276
mulS 20 0
law 10278
refl 10217
law 10280
subst 10277 10217 10270 10279 10281
refl 10271
law 10283
subst 10275 10270 10217 10282 10284
+ 10267 0
+ 10266 9131
= 10286 10287
* 111 96
+ 10289 8
+ 10290 0
+ 10289 11
= 10291 10292
all 10293
spec 26 69 253
spec 10294 70 10295
spec 10288 20 10296
subst 10269 10271 10218 10285 10297
= 10263 9361
refl 10261
law 10300
subst 10299 68 71 253 10301
subst 10264 10265 10218 10298 10302
mulS 20 11
law 10304
subst 10260 10261 10218 10303 10305
* 96 0
= 10255 10307
addS 8 0
law 10309
refl 10216
law 10311
subst 10308 9667 12 10310 10312
subst 10256 10257 10218 10306 10313
intro 10314
gen 10315
mp 10221 10254 10316
gen 10317
gen 10318
mp 75 10215 10319
intro 10320
* 8 147
* 147 8
= 10322 10323
imp 65 10324
all 10325
* 0 1
= 10327 51
ind 65
= 10223 0
= 0 348
refl 51
law 10332
subst 10331 51 1 1184 10333
mul0 0
law 10335
subst 10330 1 51 10334 10336
mp 10328 10329 10337
* 20 9
= 10339 0
+ 59 8
+ 69 20
= 10342 0
+ 64 8
* 9 20
= 0 10345
spec 62 0 253
spec 61 8 10347
refl 10323
law 10349
subst 10346 10323 10344 10348 10350
= 10342 45
refl 10341
law 10353
subst 10352 59 64 253 10354
subst 10343 10344 10323 10351 10355
mulS 8 0
law 10357
subst 10340 10341 10323 10356 10358
intro 10359
gen 10360
mp 10326 10338 10361
gen 10362
mp 67 10321 10363
intro 10364
* 9 147
+ 10322 147
= 10366 10367
imp 61 10368
all 10369
* 147 1
+ 10327 1
= 10371 10372
ind 61
* 9 1
= 10375 0
+ 10223 1
= 0 10377
add0 10327
law 10379
refl 10372
law 10381
subst 10378 10372 10327 10380 10382
= 0 10223
refl 10327
law 10385
subst 10384 10327 1 10336 10386
subst 1818 10327 10372 10383 10387
mul0 147
law 10389
subst 10376 1 10372 10388 10390
mp 10373 10374 10391
* 130 9
= 10393 0
+ 58 9
* 130 8
+ 10396 130
= 10397 0
+ 60 9
+ 69 8
+ 10400 130
= 10401 0
+ 60 8
s 10403
+ 10400 20
s 10405
= 10406 0
+ 10341 0
s 10408
+ 10342 8
s 10410
= 10411 0
+ 10341 147
+ 10342 9
= 10414 9669
= 0 10339
refl 10322
law 10417
subst 10416 10322 10341 10358 10418
refl 10413
law 10420
subst 10415 10341 10322 10419 10421
= 0 10414
addS 10341 0
law 10424
subst 10423 10413 10409 10425 10421
subst 10412 10413 10367 10422 10426
= 10406 147
+ 10400 0
+ 10232 8
= 10429 10430
+ 10266 8
+ 10432 0
+ 10274 8
= 10433 10434
all 10435
spec 32 59 253
spec 10436 0 10437
spec 10431 8 10438
refl 10404
law 10440
subst 10428 10403 10408 10439 10441
subst 10407 10409 10367 10427 10442
addS 60 8
law 10444
subst 10402 10404 10367 10443 10445
= 10397 9673
refl 10395
law 10448
subst 10447 58 60 253 10449
subst 10398 10399 10367 10446 10450
mulS 9 0
law 10452
subst 10394 10395 10367 10451 10453
intro 10454
gen 10455
mp 10370 10392 10456
gen 10457
mp 63 10365 10458
intro 10459
* 54 147
= 10461 147
imp 56 10462
all 10463
* 54 1
= 10465 1
ind 56
mul0 54
law 10468
mp 10466 10467 10469
* 54 9
= 10471 0
+ 332 54
= 10473 0
s 3063
+ 332 1
s 10476
= 10477 0
s 55
s 332
= 10480 147
refl 10479
law 10482
subst 10481 55 0 253 10483
= 10477 147
add0 55
law 10486
refl 10475
law 10488
subst 10485 3063 55 10487 10489
subst 10478 10479 147 10484 10490
addS 55 1
law 10492
subst 10474 10475 147 10491 10493
mulS 54 0
law 10495
subst 10472 2865 147 10494 10496
intro 10497
gen 10498
mp 10464 10470 10499
mp 57 10460 10500
intro 10501
* 1 147
= 10503 1
imp 52 10504
all 10505
* 1 1
= 10507 1
ind 52
mul0 1
law 10510
mp 10508 10509 10511
* 1 9
= 10513 0
+ 348 1
= 10515 0
add0 51
law 10517
subst 10516 51 1 253 10518
mulS 1 0
law 10520
subst 10514 637 1 10519 10521
intro 10522
gen 10523
mp 10506 10512 10524
mp 53 10502 10525
intro 10526
= 97 28
= 96 20
imp 10528 10529
= 112 11
imp 10531 2387
all 10532
spec 43 20 253
spec 10533 8 10534
spec 10530 0 10535
= 119 0
= 9779 0
spec 17 8 9339
subst 10538 16 11 10539 253
subst 10537 45 11 10540 9822
mp 39 10536 10541
intro 10542
gen 10543
gen 10544
gen 10545
mp 50 10527 10546
intro 10547
+ 20 147
= 10549 9667
imp 10550 40
imp 41 10551
all 10552
= 1201 2
imp 10554 88
ind 41
subst 10157 2 0 1604 253
subst 183 1201 0 10557 9688
intro 10558
mp 10555 10556 10559
= 9774 12
inj 28 11
law 10562
+ 96 9
= 10564 0
subst 10565 9667 12 10310 253
= 0 10564
addS 20 0
law 10568
refl 10549
law 10570
subst 10567 10549 9774 10569 10571
subst 9777 10549 12 10566 10572
mp 10561 10563 10573
mp 39 253 10574
intro 10575
intro 10576
gen 10577
mp 10553 10560 10578
gen 10579
gen 10580
mp 44 10548 10581
intro 10582
+ 96 21
= 10584 0
+ 184 8
= 10586 0
+ 9356 0
+ 20 97
= 268 10589
spec 9949 20 9950
spec 10590 0 10591
= 10586 16
spec 9790 8 9791
refl 22
law 10595
subst 10593 21 9356 10594 10596
subst 10587 10588 34 10592 10597
= 0 10586
+ 184 0
+ 96 28
= 10600 10601
= 10085 9991
all 10603
spec 26 20 253
spec 10604 8 10605
spec 10602 0 10606
subst 10599 22 23 10607 10596
subst 10585 22 34 10598 10608
gen 10609
gen 10610
gen 10611
mp 38 10583 10612
intro 10613
+ 20 16
= 0 321
spec 10604 0 10605
spec 9948 8 10617
refl 29
law 10619
subst 10616 29 10615 10618 10620
= 10584 97
refl 23
law 10623
subst 10622 11 16 9698 10624
subst 10585 10615 29 10621 10625
subst 10587 23 29 10626 10607
gen 10627
gen 10628
gen 10629
mp 33 10614 10630
intro 10631
+ 21 147
+ 20 9667
= 10633 10634
imp 24 10635
all 10636
+ 11 1
+ 8 2
= 10638 10639
ind 24
+ 21 1
= 10642 0
= 21 28
= 0 1201
refl 2
law 10646
subst 10645 2 0 1604 10647
refl 11
law 10649
subst 10644 0 2 10648 10650
add0 11
law 10652
subst 10643 11 10639 10651 10653
mp 10640 10641 10654
+ 184 9
= 10656 0
s 22
s 10586
= 10659 0
s 23
s 10584
= 10662 0
+ 20 12
+ 96 10258
= 10665 97
= 0 9681
subst 10667 9667 12 10310 9743
refl 10664
law 10669
subst 10666 12 9667 10668 10670
= 0 10665
addS 20 11
law 10673
subst 10672 10664 10661 10674 10670
subst 10663 10664 10634 10671 10675
= 10659 147
refl 10658
law 10678
subst 10677 22 23 253 10679
subst 10660 10661 10634 10676 10680
addS 21 0
law 10682
subst 10657 10658 10634 10681 10683
intro 10684
gen 10685
mp 10637 10655 10686
gen 10687
gen 10688
mp 27 10632 10689
intro 10690
+ 147 8
= 9667 10692
imp 17 10693
all 10694
= 2 5
ind 17
= 0 1195
refl 5
law 10699
subst 10698 5 0 9325 10700
subst 10155 0 5 10701 1604
mp 10696 10697 10702
= 10258 0
s 16
+ 9 20
= 0 10706
spec 14 0 253
spec 13 8 10708
refl 10692
law 10710
subst 10707 10692 10705 10709 10711
= 10258 147
refl 12
law 10714
subst 10713 11 16 253 10715
subst 10704 10705 10692 10712 10716
subst 9682 12 10692 10717 10310
intro 10718
gen 10719
mp 10695 10703 10720
gen 10721
mp 19 10691 10722
intro 10723
+ 9 147
s 9667
= 10725 10726
imp 13 10727
all 10728
+ 147 1
= 10730 9341
ind 13
+ 9 1
= 10733 0
subst 9634 0 2 10648 9656
add0 147
law 10736
subst 10734 147 9341 10735 10737
mp 10731 10732 10738
+ 130 9
= 10740 0
s 10
s 9683
= 10743 0
s 12
s 10258
= 10746 147
refl 10745
law 10748
subst 10747 12 9667 10668 10749
= 10743 147
refl 10742
law 10752
subst 10751 10 12 253 10753
subst 10744 10745 10726 10750 10754
addS 9 0
law 10756
subst 10741 10742 10726 10755 10757
intro 10758
gen 10759
mp 10729 10739 10760
gen 10761
mp 15 10724 10762
intro 10763
+ 1 147
= 10765 147
imp 6 10766
all 10767
ind 6
mp 636 10769 1139
+ 1 9
= 10771 0
s 5
s 1195
= 10774 147
refl 10773
law 10776
subst 10775 5 0 253 10777
addS 1 0
law 10779
subst 10772 10773 147 10778 10780
intro 10781
gen 10782
mp 10768 10770 10783
mp 7 10764 10784
intro 10785
gen 1604
mp 4 10786 10787"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → ((n3 + (Nat.succ 0)) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → (n3 = n1)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n2) → False)) → False) → ((n4 + (Nat.succ 0)) = n2)) → ((((∀ n5 : Nat, (((n2 + n5) = n0) → False)) → False) → (n4 = n2)) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → ((n3 + (Nat.succ 0)) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (n3 = n1))) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n2)) → ((n4 + (Nat.succ 0)) = n2)) ∧ ((∃ n5 : Nat, ((n2 + n5) = n0)) → (n4 = n2))) → ((∃ n5 : Nat, ((n1 + n5) = n2)) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))) :=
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
