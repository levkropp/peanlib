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
s 1
= 27 28
imp 29 6
all 30
imp 31 6
= 13 26
imp 33 6
imp 34 21
imp 32 35
imp 25 36
all 37
all 38
all 39"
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
s 96
+ 228 0
= 229 20
imp 230 83
all 231
imp 232 83
+ 0 54
= 234 8
imp 233 235
= 28 96
imp 237 83
all 238
imp 239 83
= 0 8
imp 240 241
imp 233 83
hyp
intro 244
s 111
+ 246 0
= 247 8
imp 248 83
all 249
imp 250 83
imp 251 83
= 11 111
imp 253 83
all 254
imp 255 83
imp 252 256
spec 184 20 244
spec 257 8 258
s 188
+ 260 0
= 261 188
imp 262 83
all 263
imp 264 83
spec 143 21 244
+ 20 228
+ 267 0
= 268 188
imp 269 83
all 270
imp 271 83
= 261 267
imp 273 83
all 274
imp 275 83
s 210
+ 277 0
+ 96 246
= 278 279
imp 280 83
all 281
imp 282 83
+ 279 0
= 284 8
imp 285 83
all 286
imp 287 83
= 278 8
imp 289 83
all 290
imp 291 83
imp 288 292
imp 283 293
+ 207 111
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
+ 8 130
s 21
spec 109 310 244
spec 308 309 311
spec 294 21 312
+ 310 1
= 314 309
spec 274 1 244
+ 260 1
= 317 0
* 54 8
* 54 20
+ 320 54
+ 319 321
+ 51 322
= 0 267
= 267 0
+ 199 1
+ 319 326
+ 51 327
* 1 8
+ 329 321
+ 51 330
+ 328 331
+ 327 330
= 333 322
+ 1 1
= 335 1
* 1 96
+ 337 1
+ 320 338
* 54 96
+ 340 54
+ 199 341
+ 339 342
+ 320 341
= 343 344
+ 51 339
+ 51 342
+ 346 347
+ 51 344
= 348 349
imp 345 350
imp 336 351
* 1 111
+ 353 1
+ 340 354
* 54 111
+ 356 54
+ 337 357
+ 355 358
= 359 8
+ 51 355
+ 51 358
+ 361 362
+ 51 8
= 363 364
imp 360 365
imp 336 366
all 367
= 335 20
* 1 207
+ 370 1
+ 356 371
* 54 207
+ 373 54
+ 353 374
+ 372 375
= 376 8
+ 51 372
+ 51 375
+ 378 379
= 380 217
imp 377 381
imp 369 382
all 383
all 384
* 1 206
+ 386 1
+ 373 387
+ 388 96
= 389 8
+ 51 388
+ 51 96
+ 391 392
= 393 217
imp 390 394
imp 369 395
all 396
all 397
all 398
+ 51 111
+ 400 392
= 401 217
imp 211 402
imp 369 403
all 404
all 405
all 406
all 407
+ 1 207
= 409 20
+ 400 215
= 411 217
imp 211 412
imp 410 413
all 414
all 415
all 416
all 417
all 418
spec 226 1 244
spec 419 1 420
spec 408 327 421
spec 399 330 422
spec 385 1 423
spec 368 322 424
spec 352 0 425
spec 3 1 244
mp 336 426 427
+ 326 321
= 429 321
+ 54 1
= 431 54
+ 338 341
= 433 341
+ 55 338
+ 51 341
+ 435 436
+ 55 341
= 437 438
imp 434 439
imp 432 440
+ 354 357
= 442 8
+ 55 354
+ 51 357
+ 444 445
+ 55 8
= 446 447
imp 443 448
imp 432 449
all 450
= 431 20
+ 371 374
= 453 8
+ 55 371
+ 51 374
+ 455 456
= 457 217
imp 454 458
imp 452 459
all 460
all 461
+ 387 96
= 463 8
+ 55 387
+ 465 392
= 466 217
imp 464 467
imp 452 468
all 469
all 470
all 471
+ 55 111
+ 473 392
= 474 217
imp 211 475
imp 452 476
all 477
all 478
all 479
all 480
+ 54 207
= 482 20
+ 473 215
= 484 217
imp 211 485
imp 483 486
all 487
all 488
all 489
all 490
all 491
spec 226 54 244
spec 492 1 493
spec 481 326 494
spec 472 321 495
spec 462 54 496
spec 451 321 497
spec 441 8 498
spec 3 54 244
mp 432 499 500
+ 1 54
= 502 54
+ 51 1
+ 55 54
+ 504 505
= 506 505
imp 503 507
imp 503 508
= 502 8
= 506 447
imp 510 511
imp 503 512
all 513
= 502 20
= 506 217
imp 510 516
imp 515 517
all 518
all 519
+ 1 96
= 521 8
+ 55 96
+ 504 523
= 524 217
imp 522 525
imp 515 526
all 527
all 528
all 529
+ 400 523
= 531 217
imp 211 532
imp 515 533
all 534
all 535
all 536
all 537
spec 419 54 420
spec 538 1 539
spec 530 54 540
spec 520 54 541
spec 514 54 542
spec 509 20 543
spec 6 54 244
mp 503 544 545
mp 503 546 545
mp 430 501 547
mp 334 428 548
= 130 331
= 8 328
+ 329 339
= 20 552
= 228 0
+ 552 0
= 267 555
imp 554 556
imp 553 557
= 246 0
= 279 11
imp 559 560
imp 186 561
all 562
= 111 8
= 117 11
imp 187 565
imp 564 566
all 567
all 568
spec 194 8 244
spec 569 130 570
spec 563 328 571
spec 558 331 572
= 0 552
= 552 0
+ 1 8
spec 6 8 244
+ 1 327
+ 1 339
= 579 5
= 339 0
+ 8 1
add0 8
law 583
+ 8 326
+ 20 338
= 586 28
= 338 0
add0 1
law 589
= 338 2
spec 52 20 244
refl 326
law 593
subst 591 199 1 592 594
subst 588 335 1 590 595
refl 585
law 597
subst 587 326 1 596 598
+ 0 338
= 339 600
spec 56 8 244
refl 327
law 603
subst 601 319 8 602 604
subst 581 585 582 599 605
subst 581 582 8 584 606
refl 578
law 608
subst 580 327 8 607 609
+ 0 339
= 552 611
spec 52 0 244
refl 328
law 614
subst 612 51 1 613 615
subst 575 578 576 610 616
subst 575 576 8 577 617
subst 574 328 8 618 615
mp 551 573 619
+ 54 20
+ 54 96
= 622 0
+ 199 54
+ 329 624
+ 51 625
+ 320 1
+ 329 627
+ 51 628
+ 626 629
+ 625 628
= 631 330
+ 337 54
+ 199 633
+ 340 1
+ 199 635
+ 634 636
= 637 342
+ 51 634
+ 51 636
+ 639 640
= 641 347
imp 638 642
imp 336 643
+ 353 54
+ 337 645
+ 356 1
+ 337 647
+ 646 648
= 649 8
+ 51 646
+ 51 648
+ 651 652
= 653 364
imp 650 654
imp 336 655
all 656
+ 370 54
+ 353 658
+ 373 1
+ 353 660
+ 659 661
= 662 8
+ 51 659
+ 51 661
+ 664 665
= 666 217
imp 663 667
imp 369 668
all 669
all 670
+ 386 54
+ 370 672
+ 673 96
= 674 8
+ 51 673
+ 676 392
= 677 217
imp 675 678
imp 369 679
all 680
all 681
all 682
spec 408 625 421
spec 683 628 684
spec 671 1 685
spec 657 330 686
spec 644 0 687
mp 336 688 427
+ 624 627
= 690 321
+ 633 635
= 692 341
+ 51 633
+ 51 635
+ 694 695
= 696 436
imp 693 697
imp 336 698
+ 645 647
= 700 8
+ 51 645
+ 51 647
+ 702 703
= 704 364
imp 701 705
imp 336 706
all 707
+ 658 660
= 709 8
+ 51 658
+ 51 660
+ 711 712
= 713 217
imp 710 714
imp 369 715
all 716
all 717
+ 672 96
= 719 8
+ 51 672
+ 721 392
= 722 217
imp 720 723
imp 369 724
all 725
all 726
all 727
spec 408 624 421
spec 728 627 729
spec 718 1 730
spec 708 321 731
spec 699 8 732
mp 336 733 427
+ 51 54
+ 55 1
+ 735 736
= 737 505
imp 432 738
imp 503 739
= 431 8
= 737 447
imp 741 742
imp 503 743
all 744
= 737 217
imp 741 746
imp 515 747
all 748
all 749
= 622 8
+ 735 523
= 752 217
imp 751 753
imp 515 754
all 755
all 756
all 757
spec 538 54 539
spec 758 1 759
spec 750 54 760
spec 745 54 761
spec 740 20 762
mp 503 763 545
mp 432 764 500
mp 691 734 765
mp 632 689 766
= 20 629
= 54 626
+ 329 634
= 54 770
= 96 0
+ 770 0
= 622 773
imp 772 774
imp 771 775
= 54 8
= 111 0
+ 54 111
= 779 11
imp 778 780
imp 777 781
all 782
= 621 11
imp 187 784
imp 777 785
all 786
all 787
spec 194 54 244
spec 788 20 789
spec 783 626 790
spec 776 629 791
= 54 625
= 54 0
+ 329 0
= 54 795
imp 794 796
spec 204 0 244
spec 203 54 798
spec 797 625 799
= 54 624
= 54 200
imp 794 802
+ 337 0
= 8 804
imp 88 805
all 806
spec 204 8 244
spec 807 54 808
spec 803 624 809
= 54 54
= 54 804
imp 794 812
+ 353 0
= 8 814
imp 88 815
all 816
spec 204 20 244
spec 817 54 818
spec 813 54 819
refl 54
law 821
mp 811 820 822
mp 801 810 823
mp 793 800 824
mp 769 792 825
+ 329 636
= 0 827
= 827 0
+ 1 20
spec 6 20 244
+ 1 628
+ 1 636
= 833 5
= 636 0
+ 1 627
+ 1 635
= 837 5
= 635 0
+ 20 1
add0 20
law 841
= 635 2
spec 56 20 244
refl 627
law 845
subst 843 320 20 844 846
subst 839 840 20 842 847
refl 836
law 849
subst 838 627 20 848 850
+ 0 635
= 636 852
spec 52 8 244
refl 628
law 855
subst 853 329 1 854 856
subst 835 836 830 851 857
subst 835 830 20 831 858
refl 832
law 860
subst 834 628 20 859 861
+ 0 636
= 827 863
refl 629
law 865
subst 864 51 1 613 866
subst 829 832 830 862 867
subst 829 830 20 831 868
subst 828 629 20 869 866
mp 768 826 870
subst 623 630 331 767 871
spec 197 20 244
subst 554 621 331 872 873
mp 550 620 874
subst 325 332 323 549 875
refl 309
law 877
subst 324 309 323 876 878
+ 329 326
+ 51 880
+ 323 881
+ 322 880
= 883 322
+ 199 338
+ 344 885
= 886 344
+ 51 885
+ 349 888
= 889 349
imp 887 890
imp 336 891
+ 340 357
+ 337 354
+ 893 894
= 895 8
+ 51 893
+ 51 894
+ 897 898
= 899 364
imp 896 900
imp 336 901
all 902
+ 356 374
+ 353 371
+ 904 905
= 906 8
+ 51 904
+ 51 905
+ 908 909
= 910 217
imp 907 911
imp 369 912
all 913
all 914
* 54 206
+ 916 54
+ 373 917
+ 918 96
= 919 8
+ 51 918
+ 921 392
= 922 217
imp 920 923
imp 369 924
all 925
all 926
all 927
spec 408 322 421
spec 928 880 929
spec 915 1 930
spec 903 322 931
spec 892 0 932
mp 336 933 427
+ 321 326
= 935 321
+ 341 338
= 937 341
+ 51 338
+ 438 939
= 940 438
imp 938 941
imp 432 942
+ 357 354
= 944 8
+ 55 357
+ 51 354
+ 946 947
= 948 447
imp 945 949
imp 432 950
all 951
+ 374 371
= 953 8
+ 55 374
+ 51 371
+ 955 956
= 957 217
imp 954 958
imp 452 959
all 960
all 961
+ 917 96
= 963 8
+ 55 917
+ 965 392
= 966 217
imp 964 967
imp 452 968
all 969
all 970
all 971
spec 481 321 494
spec 972 326 973
spec 962 54 974
spec 952 321 975
spec 943 8 976
mp 432 977 500
+ 505 504
= 979 505
imp 432 980
imp 432 981
= 979 447
imp 741 983
imp 432 984
all 985
= 979 217
imp 741 987
imp 452 988
all 989
all 990
+ 505 392
= 992 217
imp 751 993
imp 452 994
all 995
all 996
all 997
spec 481 54 494
spec 998 1 999
spec 991 54 1000
spec 986 54 1001
spec 982 20 1002
mp 432 1003 500
mp 432 1004 500
mp 936 978 1005
mp 884 934 1006
= 1 881
= 310 323
+ 329 344
= 260 1010
= 1 0
+ 1010 0
= 317 1013
imp 1012 1014
imp 1011 1015
= 277 8
+ 277 1
= 1018 11
imp 1012 1019
imp 1017 1020
all 1021
= 296 8
+ 296 20
= 1024 11
imp 187 1025
imp 1023 1026
all 1027
all 1028
spec 194 310 244
spec 1029 1 1030
spec 1022 323 1031
spec 1016 881 1032
= 260 0
+ 54 21
+ 54 188
= 1036 0
+ 319 627
+ 51 1038
+ 626 1039
+ 625 1038
= 1041 322
+ 320 635
+ 634 1043
= 1044 344
+ 51 1043
+ 639 1046
= 1047 349
imp 1045 1048
imp 336 1049
+ 340 647
+ 646 1051
= 1052 8
+ 51 1051
+ 651 1054
= 1055 364
imp 1053 1056
imp 336 1057
all 1058
+ 356 660
+ 659 1060
= 1061 8
+ 51 1060
+ 664 1063
= 1064 217
imp 1062 1065
imp 369 1066
all 1067
all 1068
spec 683 1038 684
spec 1069 1 1070
spec 1059 322 1071
spec 1050 0 1072
mp 336 1073 427
+ 55 635
+ 694 1075
= 1076 438
imp 693 1077
imp 503 1078
+ 55 647
+ 702 1080
= 1081 447
imp 701 1082
imp 503 1083
all 1084
+ 55 660
+ 711 1086
= 1087 217
imp 710 1088
imp 515 1089
all 1090
all 1091
+ 721 523
= 1093 217
imp 720 1094
imp 515 1095
all 1096
all 1097
all 1098
spec 538 624 539
spec 1099 627 1100
spec 1092 54 1101
spec 1085 321 1102
spec 1079 8 1103
mp 503 1104 545
mp 691 1105 765
mp 1042 1074 1106
= 21 1039
= 188 0
= 1036 773
imp 1109 1110
imp 771 1111
= 210 0
+ 54 210
= 1114 11
imp 1113 1115
imp 777 1116
all 1117
spec 788 21 789
spec 1118 626 1119
spec 1112 1039 1120
mp 769 1121 825
+ 629 328
+ 628 327
= 1124 1038
+ 636 339
= 1126 1043
+ 640 346
= 1128 1046
imp 1127 1129
imp 336 1130
+ 648 355
= 1132 8
+ 652 361
= 1134 364
imp 1133 1135
imp 336 1136
all 1137
+ 661 372
= 1139 8
+ 665 378
= 1141 217
imp 1140 1142
imp 369 1143
all 1144
all 1145
+ 916 1
+ 370 1147
+ 1148 96
= 1149 8
+ 51 1148
+ 1151 392
= 1152 217
imp 1150 1153
imp 369 1154
all 1155
all 1156
all 1157
spec 408 628 421
spec 1158 327 1159
spec 1146 1 1160
spec 1138 1038 1161
spec 1131 0 1162
mp 336 1163 427
+ 627 326
= 1165 627
+ 635 338
= 1167 635
+ 695 435
= 1169 1075
imp 1168 1170
imp 503 1171
+ 647 354
= 1173 8
+ 703 444
= 1175 447
imp 1174 1176
imp 503 1177
all 1178
+ 660 371
= 1180 8
+ 712 455
= 1182 217
imp 1181 1183
imp 515 1184
all 1185
all 1186
+ 1147 96
= 1188 8
+ 51 1147
+ 1190 523
= 1191 217
imp 1189 1192
imp 515 1193
all 1194
all 1195
all 1196
spec 538 627 539
spec 1197 326 1198
spec 1187 54 1199
spec 1179 627 1200
spec 1172 8 1201
mp 503 1202 545
+ 736 504
= 1204 736
imp 336 1205
imp 432 1206
= 335 8
= 1204 447
imp 1208 1209
imp 432 1210
all 1211
= 1204 217
imp 1208 1213
imp 452 1214
all 1215
all 1216
+ 736 392
= 1218 217
imp 522 1219
imp 452 1220
all 1221
all 1222
all 1223
spec 481 1 494
spec 1224 1 1225
spec 1217 54 1226
spec 1212 1 1227
spec 1207 20 1228
mp 432 1229 500
mp 336 1230 427
mp 1166 1203 1231
mp 1125 1164 1232
= 96 827
+ 827 0
= 188 1235
imp 187 1236
imp 1234 1237
= 210 11
imp 772 1239
imp 564 1240
all 1241
= 207 8
+ 207 20
= 1244 11
imp 187 1245
imp 1243 1246
all 1247
all 1248
spec 194 20 244
spec 1249 8 1250
spec 1242 629 1251
spec 1238 328 1252
mp 768 1253 870
mp 551 1254 619
subst 1109 1123 1039 1233 1255
mp 1108 1122 1256
subst 1037 1040 323 1107 1257
spec 197 21 244
subst 1034 1035 323 1258 1259
mp 1009 1033 1260
= 1 880
= 1 795
imp 1012 1263
spec 203 1 798
spec 1264 880 1265
= 1 326
= 1 200
imp 1012 1268
spec 807 1 808
spec 1269 326 1270
= 1 1
= 1 804
imp 1012 1273
spec 817 1 818
spec 1274 1 1275
refl 1
law 1277
mp 1272 1276 1278
mp 1267 1271 1279
mp 1262 1266 1280
mp 1008 1261 1281
subst 318 882 323 1007 1282
subst 318 323 309 879 1283
mp 315 316 1284
intro 1285
mp 276 313 1286
= 97 111
imp 1288 83
all 1289
imp 1290 83
+ 111 8
= 284 1292
imp 1293 83
all 1294
imp 1295 83
imp 251 1296
imp 1291 1297
= 112 207
imp 1299 83
all 1300
imp 1301 83
+ 207 8
= 118 1303
imp 1304 83
all 1305
imp 1306 83
imp 92 1307
imp 1302 1308
all 1309
+ 207 0
= 1311 96
imp 1312 83
all 1313
imp 1314 83
+ 1244 0
= 1316 119
imp 1317 83
all 1318
imp 1319 83
imp 92 1320
imp 1315 1321
all 1322
all 1323
spec 128 8 244
spec 1324 20 1325
spec 1310 130 1326
spec 1298 8 1327
mp 240 1328 244
mp 233 1329 244
mp 272 1287 1330
mp 265 266 1331
intro 1332
mp 243 259 1333
mp 240 244 1334
mp 241 245 1335
intro 1336
mp 243 259 244
mp 240 1337 1338
mp 241 244 1339
intro 1340
= 8 130
= 28 228
imp 1343 83
all 1344
imp 1345 83
= 11 96
imp 1347 83
all 1348
imp 1349 83
imp 1350 187
imp 105 1351
spec 173 8 244
spec 1352 130 1353
s 228
+ 1355 0
= 1356 20
imp 1357 83
all 1358
imp 1359 83
imp 1360 83
s 246
+ 1362 0
= 1363 8
imp 1364 83
all 1365
imp 1366 83
imp 1367 83
= 11 246
imp 1369 83
all 1370
imp 1371 83
imp 1368 1372
spec 184 130 244
spec 1373 8 1374
+ 1355 20
s 1376
+ 1377 0
= 1378 1376
imp 1379 83
all 1380
imp 1381 83
s 130
+ 1383 8
spec 143 1384 244
+ 130 1355
+ 1386 0
= 1387 1376
imp 1388 83
all 1389
imp 1390 83
= 1378 1386
imp 1392 83
all 1393
imp 1394 83
+ 1362 96
s 1396
+ 1397 0
+ 228 1362
= 1398 1399
imp 1400 83
all 1401
imp 1402 83
+ 1399 0
= 1404 8
imp 1405 83
all 1406
imp 1407 83
= 1398 8
imp 1409 83
all 1410
imp 1411 83
imp 1408 1412
imp 1403 1413
s 207
s 1415
+ 1416 111
s 1417
+ 1418 0
= 1419 20
imp 1420 83
all 1421
imp 1422 83
= 1419 8
imp 1424 83
all 1425
imp 1426 83
imp 92 1427
imp 1423 1428
all 1429
+ 9 1383
s 1384
spec 109 1432 244
spec 1430 1431 1433
spec 1414 1384 1434
+ 1432 1
= 1436 1431
spec 1393 1 244
+ 1377 1
= 1439 0
s 54
s 1441
+ 320 1442
+ 319 1443
+ 51 1444
= 0 1386
= 1386 0
+ 319 624
+ 51 1448
+ 320 1441
+ 329 1450
+ 51 1451
+ 1449 1452
+ 1448 1451
= 1454 1444
+ 320 633
+ 340 1441
+ 199 1457
+ 1456 1458
+ 340 1442
+ 320 1460
= 1459 1461
+ 51 1456
+ 51 1458
+ 1463 1464
+ 51 1461
= 1465 1466
imp 1462 1467
imp 336 1468
+ 340 645
+ 356 1441
+ 337 1471
+ 1470 1472
= 1473 8
+ 51 1470
+ 51 1472
+ 1475 1476
= 1477 364
imp 1474 1478
imp 336 1479
all 1480
+ 356 658
+ 373 1441
+ 353 1483
+ 1482 1484
= 1485 8
+ 51 1482
+ 51 1484
+ 1487 1488
= 1489 217
imp 1486 1490
imp 369 1491
all 1492
all 1493
+ 373 672
+ 1495 96
= 1496 8
+ 51 1495
+ 1498 392
= 1499 217
imp 1497 1500
imp 369 1501
all 1502
all 1503
all 1504
spec 408 1448 421
spec 1505 1451 1506
spec 1494 1 1507
spec 1481 1444 1508
spec 1469 0 1509
mp 336 1510 427
+ 624 1450
= 1512 1443
+ 633 1457
= 1514 1460
+ 55 633
+ 51 1457
+ 1516 1517
+ 55 1460
= 1518 1519
imp 1515 1520
imp 432 1521
+ 645 1471
= 1523 8
+ 55 645
+ 51 1471
+ 1525 1526
= 1527 447
imp 1524 1528
imp 432 1529
all 1530
+ 658 1483
= 1532 8
+ 55 658
+ 51 1483
+ 1534 1535
= 1536 217
imp 1533 1537
imp 452 1538
all 1539
all 1540
+ 55 672
+ 1542 392
= 1543 217
imp 720 1544
imp 452 1545
all 1546
all 1547
all 1548
spec 481 624 494
spec 1549 1450 1550
spec 1541 54 1551
spec 1531 1443 1552
spec 1522 8 1553
mp 432 1554 500
+ 54 1441
= 1556 1442
+ 55 1441
+ 735 1558
+ 55 1442
= 1559 1560
imp 1557 1561
imp 503 1562
= 1556 8
= 1559 447
imp 1564 1565
imp 503 1566
all 1567
= 1559 217
imp 1564 1569
imp 515 1570
all 1571
all 1572
spec 758 1441 759
spec 1573 54 1574
spec 1568 1442 1575
spec 1563 20 1576
mp 503 1577 545
= 1556 0
+ 1441 54
= 1580 0
+ 1441 1
s 1582
= 1583 147
spec 3 1441 244
refl 1583
law 1586
subst 1584 1582 1441 1585 1587
addS 1441 1
law 1589
subst 1581 1583 1442 1588 1590
= 196 234
spec 18 54 244
spec 1592 1441 1593
subst 1579 1580 1442 1591 1594
mp 1557 1578 1595
mp 1513 1555 1596
mp 1455 1511 1597
= 1383 1452
= 9 1449
+ 329 1456
= 130 1601
= 1355 0
+ 1601 0
= 1386 1604
imp 1603 1605
imp 1602 1606
= 228 8
= 1362 0
= 1399 11
imp 1609 1610
imp 1608 1611
all 1612
= 246 8
+ 246 20
= 1615 11
imp 187 1616
imp 1614 1617
all 1618
all 1619
spec 194 9 244
spec 1620 1383 1621
spec 1613 1449 1622
spec 1607 1452 1623
= 130 0
+ 54 8
= 621 0
+ 626 328
+ 625 327
= 1629 1448
+ 634 339
= 1631 1456
+ 639 346
= 1633 1463
imp 1632 1634
imp 336 1635
+ 646 355
= 1637 8
+ 651 361
= 1639 364
imp 1638 1640
imp 336 1641
all 1642
+ 659 372
= 1644 8
+ 664 378
= 1646 217
imp 1645 1647
imp 369 1648
all 1649
all 1650
spec 683 327 684
spec 1651 1 1652
spec 1643 1448 1653
spec 1636 0 1654
mp 336 1655 427
+ 624 326
= 1657 624
+ 633 338
= 1659 633
+ 694 435
= 1661 1516
imp 1660 1662
imp 503 1663
+ 645 354
= 1665 8
+ 702 444
= 1667 447
imp 1666 1668
imp 503 1669
all 1670
+ 658 371
= 1672 8
+ 711 455
= 1674 217
imp 1673 1675
imp 515 1676
all 1677
all 1678
spec 1099 326 1100
spec 1679 54 1680
spec 1671 624 1681
spec 1664 8 1682
mp 503 1683 545
+ 735 504
= 1685 735
imp 432 1686
imp 336 1687
= 1685 364
imp 741 1689
imp 336 1690
all 1691
= 1685 217
imp 741 1693
imp 369 1694
all 1695
all 1696
+ 735 392
= 1698 217
imp 751 1699
imp 369 1700
all 1701
all 1702
all 1703
spec 408 54 421
spec 1704 1 1705
spec 1697 1 1706
spec 1692 54 1707
spec 1688 20 1708
mp 336 1709 427
mp 432 1710 500
mp 1658 1684 1711
mp 1630 1656 1712
= 621 773
imp 187 1714
imp 771 1715
= 622 11
imp 772 1717
imp 777 1718
all 1719
spec 788 8 789
spec 1720 626 1721
spec 1716 328 1722
mp 769 1723 825
mp 551 1724 619
subst 1627 1628 1449 1713 1725
spec 197 8 244
subst 1625 1626 1449 1726 1727
mp 1600 1624 1728
+ 54 130
+ 54 228
= 1731 0
+ 626 331
+ 625 330
= 1734 1451
+ 634 342
= 1736 1458
+ 639 347
= 1738 1464
imp 1737 1739
imp 336 1740
+ 646 358
= 1742 8
+ 651 362
= 1744 364
imp 1743 1745
imp 336 1746
all 1747
+ 659 375
= 1749 8
+ 664 379
= 1751 217
imp 1750 1752
imp 369 1753
all 1754
all 1755
spec 683 330 684
spec 1756 1 1757
spec 1748 1451 1758
spec 1741 0 1759
mp 336 1760 427
+ 624 321
= 1762 1450
+ 633 341
= 1764 1457
+ 694 436
= 1766 1517
imp 1765 1767
imp 336 1768
+ 645 357
= 1770 8
+ 702 445
= 1772 364
imp 1771 1773
imp 336 1774
all 1775
+ 658 374
= 1777 8
+ 711 456
= 1779 217
imp 1778 1780
imp 369 1781
all 1782
all 1783
spec 728 321 729
spec 1784 1 1785
spec 1776 1450 1786
spec 1769 8 1787
mp 336 1788 427
+ 54 54
= 1790 1441
+ 735 505
= 1792 1558
imp 1791 1793
imp 503 1794
= 1790 8
= 1792 447
imp 1796 1797
imp 503 1798
all 1799
= 1792 217
imp 1796 1801
imp 515 1802
all 1803
all 1804
spec 758 54 759
spec 1805 54 1806
spec 1800 1441 1807
spec 1795 20 1808
mp 503 1809 545
= 1790 0
s 431
= 1812 147
refl 1812
law 1814
subst 1813 431 54 500 1815
addS 54 1
law 1817
subst 1811 1812 1441 1816 1818
mp 1791 1810 1819
mp 1763 1789 1820
mp 1735 1761 1821
= 1731 773
imp 554 1823
imp 771 1824
+ 54 246
= 1826 11
imp 559 1827
imp 777 1828
all 1829
spec 788 130 789
spec 1830 626 1831
spec 1825 331 1832
mp 769 1833 825
mp 550 1834 874
subst 1732 1733 1452 1822 1835
spec 197 130 244
subst 1603 1730 1452 1836 1837
mp 1599 1729 1838
subst 1447 1453 1445 1598 1839
refl 1431
law 1841
subst 1446 1431 1445 1840 1842
+ 1445 881
+ 1444 880
= 1845 1444
+ 1461 885
= 1847 1461
+ 1466 888
= 1849 1466
imp 1848 1850
imp 336 1851
+ 356 1442
+ 340 1853
+ 1854 894
= 1855 8
+ 51 1854
+ 1857 898
= 1858 364
imp 1856 1859
imp 336 1860
all 1861
+ 373 1442
+ 356 1863
+ 1864 905
= 1865 8
+ 51 1864
+ 1867 909
= 1868 217
imp 1866 1869
imp 369 1870
all 1871
all 1872
+ 916 1442
+ 373 1874
+ 1875 96
= 1876 8
+ 51 1875
+ 1878 392
= 1879 217
imp 1877 1880
imp 369 1881
all 1882
all 1883
all 1884
spec 408 1444 421
spec 1885 880 1886
spec 1873 1 1887
spec 1862 1444 1888
spec 1852 0 1889
mp 336 1890 427
+ 1443 326
= 1892 1443
+ 1460 338
= 1894 1460
+ 1519 939
= 1896 1519
imp 1895 1897
imp 432 1898
+ 1853 354
= 1900 8
+ 55 1853
+ 1902 947
= 1903 447
imp 1901 1904
imp 432 1905
all 1906
+ 1863 371
= 1908 8
+ 55 1863
+ 1910 956
= 1911 217
imp 1909 1912
imp 452 1913
all 1914
all 1915
+ 1874 96
= 1917 8
+ 55 1874
+ 1919 392
= 1920 217
imp 1918 1921
imp 452 1922
all 1923
all 1924
all 1925
spec 481 1443 494
spec 1926 326 1927
spec 1916 54 1928
spec 1907 1443 1929
spec 1899 8 1930
mp 432 1931 500
+ 1442 1
= 1933 1442
+ 1560 504
= 1935 1560
imp 1934 1936
imp 432 1937
= 1933 8
= 1935 447
imp 1939 1940
imp 432 1941
all 1942
= 1935 217
imp 1939 1944
imp 452 1945
all 1946
all 1947
+ 1442 96
= 1949 8
+ 1560 392
= 1951 217
imp 1950 1952
imp 452 1953
all 1954
all 1955
all 1956
spec 481 1442 494
spec 1957 1 1958
spec 1948 54 1959
spec 1943 1442 1960
spec 1938 20 1961
mp 432 1962 500
spec 3 1442 244
mp 1934 1963 1964
mp 1893 1932 1965
mp 1846 1891 1966
= 1432 1445
+ 329 1461
= 1377 1969
+ 1969 0
= 1439 1971
imp 1012 1972
imp 1970 1973
= 1397 8
+ 1397 1
= 1976 11
imp 1012 1977
imp 1975 1978
all 1979
= 1418 8
+ 1418 20
= 1982 11
imp 187 1983
imp 1981 1984
all 1985
all 1986
spec 194 1432 244
spec 1987 1 1988
spec 1980 1445 1989
spec 1974 881 1990
= 1377 0
+ 54 1384
+ 54 1376
= 1994 0
+ 319 1450
+ 51 1996
+ 626 1997
+ 625 1996
= 1999 1444
+ 320 1457
+ 634 2001
= 2002 1461
+ 51 2001
+ 639 2004
= 2005 1466
imp 2003 2006
imp 336 2007
+ 340 1471
+ 646 2009
= 2010 8
+ 51 2009
+ 651 2012
= 2013 364
imp 2011 2014
imp 336 2015
all 2016
+ 356 1483
+ 659 2018
= 2019 8
+ 51 2018
+ 664 2021
= 2022 217
imp 2020 2023
imp 369 2024
all 2025
all 2026
spec 683 1996 684
spec 2027 1 2028
spec 2017 1444 2029
spec 2008 0 2030
mp 336 2031 427
+ 55 1457
+ 694 2033
= 2034 1519
imp 1515 2035
imp 503 2036
+ 55 1471
+ 702 2038
= 2039 447
imp 1524 2040
imp 503 2041
all 2042
+ 55 1483
+ 711 2044
= 2045 217
imp 1533 2046
imp 515 2047
all 2048
all 2049
spec 1099 1450 1100
spec 2050 54 2051
spec 2043 1443 2052
spec 2037 8 2053
mp 503 2054 545
mp 1513 2055 1596
mp 2000 2032 2056
= 1384 1997
= 1376 0
= 1994 773
imp 2059 2060
imp 771 2061
= 1396 0
+ 54 1396
= 2064 11
imp 2063 2065
imp 777 2066
all 2067
spec 788 1384 789
spec 2068 626 2069
spec 2062 1997 2070
mp 769 2071 825
+ 1452 328
+ 1451 327
= 2074 1996
+ 1458 339
= 2076 2001
+ 1464 346
= 2078 2004
imp 2077 2079
imp 336 2080
+ 1472 355
= 2082 8
+ 1476 361
= 2084 364
imp 2083 2085
imp 336 2086
all 2087
+ 1484 372
= 2089 8
+ 1488 378
= 2091 217
imp 2090 2092
imp 369 2093
all 2094
all 2095
+ 916 1441
+ 370 2097
+ 2098 96
= 2099 8
+ 51 2098
+ 2101 392
= 2102 217
imp 2100 2103
imp 369 2104
all 2105
all 2106
all 2107
spec 408 1451 421
spec 2108 327 2109
spec 2096 1 2110
spec 2088 1996 2111
spec 2081 0 2112
mp 336 2113 427
+ 1450 326
= 2115 1450
+ 1457 338
= 2117 1457
+ 1517 435
= 2119 2033
imp 2118 2120
imp 503 2121
+ 1471 354
= 2123 8
+ 1526 444
= 2125 447
imp 2124 2126
imp 503 2127
all 2128
+ 1483 371
= 2130 8
+ 1535 455
= 2132 217
imp 2131 2133
imp 515 2134
all 2135
all 2136
+ 2097 96
= 2138 8
+ 51 2097
+ 2140 523
= 2141 217
imp 2139 2142
imp 515 2143
all 2144
all 2145
all 2146
spec 538 1450 539
spec 2147 326 2148
spec 2137 54 2149
spec 2129 1450 2150
spec 2122 8 2151
mp 503 2152 545
= 1582 1441
+ 1558 504
= 2155 1558
imp 2154 2156
imp 432 2157
= 1582 8
= 2155 447
imp 2159 2160
imp 432 2161
all 2162
= 2155 217
imp 2159 2164
imp 452 2165
all 2166
all 2167
+ 1441 96
= 2169 8
+ 1558 392
= 2171 217
imp 2170 2172
imp 452 2173
all 2174
all 2175
all 2176
spec 481 1441 494
spec 2177 1 2178
spec 2168 54 2179
spec 2163 1441 2180
spec 2158 20 2181
mp 432 2182 500
mp 2154 2183 1585
mp 2116 2153 2184
mp 2075 2114 2185
+ 329 1458
= 1355 2187
+ 2187 0
= 1376 2189
imp 187 2190
imp 2188 2191
= 1362 8
= 1396 11
imp 772 2194
imp 2193 2195
all 2196
= 1416 8
+ 1416 20
= 2199 11
imp 187 2200
imp 2198 2201
all 2202
all 2203
spec 194 1383 244
spec 2204 8 2205
spec 2197 1452 2206
spec 2192 328 2207
mp 1599 2208 1838
mp 551 2209 619
subst 2059 2073 1997 2186 2210
mp 2058 2072 2211
subst 1995 1998 1445 2057 2212
spec 197 1384 244
subst 1992 1993 1445 2213 2214
mp 1968 1991 2215
mp 1008 2216 1281
subst 1440 1844 1445 1967 2217
subst 1440 1445 1431 1843 2218
mp 1437 1438 2219
intro 2220
mp 1395 1435 2221
= 131 1355
imp 2223 83
all 2224
imp 2225 83
= 229 1362
imp 2227 83
all 2228
imp 2229 83
+ 1362 8
= 1404 2231
imp 2232 83
all 2233
imp 2234 83
imp 1367 2235
imp 2230 2236
= 247 1416
imp 2238 83
all 2239
imp 2240 83
+ 1615 0
+ 1416 8
= 2242 2243
imp 2244 83
all 2245
imp 2246 83
imp 92 2247
imp 2241 2248
all 2249
+ 1415 0
= 2251 96
imp 2252 83
all 2253
imp 2254 83
+ 1415 20
+ 2256 0
= 2257 119
imp 2258 83
all 2259
imp 2260 83
imp 92 2261
imp 2255 2262
all 2263
all 2264
spec 128 9 244
spec 2265 1383 2266
spec 2250 1383 2267
spec 2237 8 2268
mp 2226 2269 244
mp 1360 2270 244
mp 1391 2222 2271
mp 1382 1385 2272
intro 2273
mp 1361 1375 2274
mp 1346 1354 2275
= 131 228
imp 2277 83
all 2278
imp 2279 83
imp 2280 83
= 229 8
imp 2282 83
all 2283
imp 2284 83
imp 2285 83
imp 2286 1350
spec 184 8 244
spec 2287 130 2288
s 267
+ 2290 0
= 2291 267
imp 2292 83
all 2293
imp 2294 83
spec 143 309 244
+ 228 130
+ 2297 0
= 2298 267
imp 2299 83
all 2300
imp 2301 83
= 2291 2297
imp 2303 83
all 2304
imp 2305 83
s 279
+ 2307 0
+ 246 228
= 2308 2309
imp 2310 83
all 2311
imp 2312 83
+ 2309 0
= 2314 8
imp 2315 83
all 2316
imp 2317 83
= 2308 8
imp 2319 83
all 2320
imp 2321 83
imp 2318 2322
imp 2313 2323
+ 111 1415
s 2325
+ 2326 0
= 2327 20
imp 2328 83
all 2329
imp 2330 83
= 2327 8
imp 2332 83
all 2333
imp 2334 83
imp 92 2335
imp 2331 2336
all 2337
+ 130 9
s 309
spec 109 2340 244
spec 2338 2339 2341
spec 2324 309 2342
+ 2340 1
= 2344 2339
spec 2304 1 244
+ 2290 1
= 2347 0
= 0 2297
= 2297 0
+ 331 1449
+ 330 1448
= 2352 1996
+ 342 1456
= 2354 2001
+ 347 1463
= 2356 2004
imp 2355 2357
imp 336 2358
+ 358 1470
= 2360 8
+ 362 1475
= 2362 364
imp 2361 2363
imp 336 2364
all 2365
+ 375 1482
= 2367 8
+ 379 1487
= 2369 217
imp 2368 2370
imp 369 2371
all 2372
all 2373
+ 370 917
+ 2375 96
= 2376 8
+ 51 2375
+ 2378 392
= 2379 217
imp 2377 2380
imp 369 2381
all 2382
all 2383
all 2384
spec 408 330 421
spec 2385 1448 2386
spec 2374 1 2387
spec 2366 1996 2388
spec 2359 0 2389
mp 336 2390 427
+ 321 624
= 2392 1450
+ 341 633
= 2394 1457
+ 436 1516
= 2396 2033
imp 2395 2397
imp 503 2398
+ 357 645
= 2400 8
+ 445 1525
= 2402 447
imp 2401 2403
imp 503 2404
all 2405
+ 374 658
= 2407 8
+ 456 1534
= 2409 217
imp 2408 2410
imp 515 2411
all 2412
all 2413
+ 51 917
+ 2415 523
= 2416 217
imp 964 2417
imp 515 2418
all 2419
all 2420
all 2421
spec 538 321 539
spec 2422 624 2423
spec 2414 54 2424
spec 2406 1450 2425
spec 2399 8 2426
mp 503 2427 545
+ 505 735
= 2429 1558
imp 1791 2430
imp 432 2431
= 2429 447
imp 1796 2433
imp 432 2434
all 2435
= 2429 217
imp 1796 2437
imp 452 2438
all 2439
all 2440
spec 998 54 999
spec 2441 54 2442
spec 2436 1441 2443
spec 2432 20 2444
mp 432 2445 500
mp 1791 2446 1819
mp 2393 2428 2447
mp 2353 2391 2448
+ 329 342
= 228 2450
+ 2450 0
= 2297 2452
imp 1625 2453
imp 2451 2454
= 2309 11
imp 554 2456
imp 1614 2457
all 2458
= 1415 8
= 2256 11
imp 187 2461
imp 2460 2462
all 2463
all 2464
spec 194 130 244
spec 2465 9 2466
spec 2459 331 2467
spec 2455 1449 2468
mp 550 2469 874
mp 1600 2470 1728
subst 2350 2351 1997 2449 2471
refl 2339
law 2473
subst 2349 2339 1997 2472 2474
+ 1997 881
+ 1996 880
= 2477 1996
+ 2001 885
= 2479 2001
+ 2004 888
= 2481 2004
imp 2480 2482
imp 336 2483
+ 2009 894
= 2485 8
+ 2012 898
= 2487 364
imp 2486 2488
imp 336 2489
all 2490
+ 2018 905
= 2492 8
+ 2021 909
= 2494 217
imp 2493 2495
imp 369 2496
all 2497
all 2498
+ 373 2097
+ 2500 96
= 2501 8
+ 51 2500
+ 2503 392
= 2504 217
imp 2502 2505
imp 369 2506
all 2507
all 2508
all 2509
spec 408 1996 421
spec 2510 880 2511
spec 2499 1 2512
spec 2491 1996 2513
spec 2484 0 2514
mp 336 2515 427
+ 2033 939
= 2517 2033
imp 2118 2518
imp 432 2519
+ 2038 947
= 2521 447
imp 2124 2522
imp 432 2523
all 2524
+ 2044 956
= 2526 217
imp 2131 2527
imp 452 2528
all 2529
all 2530
+ 55 2097
+ 2532 392
= 2533 217
imp 2139 2534
imp 452 2535
all 2536
all 2537
all 2538
spec 481 1450 494
spec 2539 326 2540
spec 2531 54 2541
spec 2525 1450 2542
spec 2520 8 2543
mp 432 2544 500
mp 2116 2545 2184
mp 2478 2516 2546
= 2340 1997
+ 329 2001
= 2290 2549
+ 2549 0
= 2347 2551
imp 1012 2552
imp 2550 2553
= 2307 8
+ 2307 1
= 2556 11
imp 1012 2557
imp 2555 2558
all 2559
= 2326 8
+ 2326 20
= 2562 11
imp 187 2563
imp 2561 2564
all 2565
all 2566
spec 194 2340 244
spec 2567 1 2568
spec 2560 1997 2569
spec 2554 881 2570
= 2290 0
+ 54 309
+ 54 267
= 2574 0
+ 626 323
+ 625 322
= 2577 1996
+ 634 344
= 2579 2001
+ 639 349
= 2581 2004
imp 2580 2582
imp 336 2583
+ 646 893
= 2585 8
+ 651 897
= 2587 364
imp 2586 2588
imp 336 2589
all 2590
+ 659 904
= 2592 8
+ 664 908
= 2594 217
imp 2593 2595
imp 369 2596
all 2597
all 2598
spec 683 322 684
spec 2599 1 2600
spec 2591 1996 2601
spec 2584 0 2602
mp 336 2603 427
+ 694 438
= 2605 2033
imp 1765 2606
imp 503 2607
+ 702 946
= 2609 447
imp 1771 2610
imp 503 2611
all 2612
+ 711 955
= 2614 217
imp 1778 2615
imp 515 2616
all 2617
all 2618
spec 1099 321 1100
spec 2619 54 2620
spec 2613 1450 2621
spec 2608 8 2622
mp 503 2623 545
mp 1763 2624 1820
mp 2578 2604 2625
= 309 323
= 2574 773
imp 325 2628
imp 771 2629
= 279 0
+ 54 279
= 2632 11
imp 2631 2633
imp 777 2634
all 2635
spec 788 309 789
spec 2636 626 2637
spec 2630 323 2638
mp 769 2639 825
mp 2627 2640 876
subst 2575 2576 1997 2626 2641
spec 197 309 244
subst 2572 2573 1997 2642 2643
mp 2548 2571 2644
mp 1008 2645 1281
subst 2348 2476 1997 2547 2646
subst 2348 1997 2339 2475 2647
mp 2345 2346 2648
intro 2649
mp 2306 2343 2650
= 247 96
imp 2652 83
all 2653
imp 2654 83
= 2314 119
imp 2656 83
all 2657
imp 2658 83
imp 2285 2659
imp 2655 2660
= 2251 111
imp 2662 83
all 2663
imp 2664 83
= 2257 1292
imp 2666 83
all 2667
imp 2668 83
imp 92 2669
imp 2665 2670
all 2671
s 206
+ 2673 0
= 2674 96
imp 2675 83
all 2676
imp 2677 83
+ 2673 20
+ 2679 0
= 2680 119
imp 2681 83
all 2682
imp 2683 83
imp 92 2684
imp 2678 2685
all 2686
all 2687
spec 128 130 244
spec 2688 8 2689
spec 2672 9 2690
spec 2661 130 2691
mp 233 2692 244
mp 2280 2693 244
mp 2302 2651 2694
mp 2295 2296 2695
intro 2696
mp 2281 2289 2697
mp 233 2276 2698
mp 1342 244 2699
intro 2700
dne 2701
mp 241 244 2702
intro 2703
mp 243 1341 2704
intro 2705
dne 2706
intro 2707
imp 242 83
imp 236 2709
mp 242 244 244
intro 2711
intro 2712
mp 2710 244 2713
intro 2714
dne 2715
mp 242 2708 2716
intro 2717
mp 236 244 244
intro 2719
intro 2720
mp 2710 244 2721
intro 2722
dne 2723
mp 236 2718 2724
intro 2725
intro 2726
intro 2727
gen 2728
gen 2729
gen 2730
intro 2731
v n7
* 2733 8
+ 2734 207
* 206 8
+ 2736 111
+ 2735 2737
= 2738 0
* 208 0
+ 2740 210
+ 2733 206
* 2742 8
+ 2743 295
= 2744 0
+ 70 210
* 96 8
+ 2747 295
+ 2747 0
= 2748 2749
refl 2746
law 2751
subst 2750 210 8 244 2752
+ 64 295
= 2744 2754
refl 2741
law 2756
subst 2755 208 20 244 2757
subst 2745 2746 217 2753 2758
* 0 207
* 0 206
+ 96 111
+ 2761 2762
+ 2760 2763
= 0 2744
+ 2760 2761
+ 2766 2762
* 8 206
* 8 2733
+ 2768 2769
+ 2770 0
+ 2769 0
+ 2768 2772
= 2771 2773
* 20 2733
+ 2775 8
+ 2776 0
+ 2775 11
= 2777 2778
all 2779
spec 26 2760 244
spec 2780 2761 2781
spec 2774 2762 2782
+ 2766 210
+ 2770 295
= 2785 2771
+ 0 207
= 1311 2787
spec 18 111 244
spec 2788 96 2789
refl 2784
law 2791
subst 2786 210 2762 2790 2792
+ 0 295
= 2744 2794
= 2743 0
+ 207 206
* 2797 0
+ 206 2733
* 2799 8
= 2800 0
+ 214 212
+ 2736 2734
= 2803 0
+ 2760 212
+ 2768 2734
+ 2768 0
= 2806 2807
* 2733 0
* 0 2733
= 2809 2810
spec 66 206 244
spec 2811 0 2812
refl 2805
law 2814
subst 2808 212 2761 2813 2815
+ 0 2734
= 2803 2817
= 212 2761
spec 66 207 244
spec 2819 0 2820
refl 2802
law 2822
subst 2818 214 2760 2821 2823
subst 2804 2805 2766 2816 2824
* 2799 0
+ 212 2809
= 2826 2827
+ 2733 8
* 2829 0
+ 2809 59
= 2830 2831
all 2832
spec 80 207 244
spec 2833 206 2834
spec 2828 0 2835
subst 2801 2802 2766 2825 2836
= 2743 64
+ 2733 0
+ 0 2733
= 2839 2840
spec 18 206 244
spec 2841 207 2842
refl 2740
law 2844
subst 2838 208 2797 2843 2845
subst 2796 2798 2766 2837 2846
subst 2795 2740 2766 2847 2757
subst 2745 2784 2767 2793 2848
subst 2745 2767 2764 2783 2849
subst 2765 2741 2764 2850 2757
+ 2761 111
+ 2760 96
+ 2852 2853
+ 2769 207
+ 2768 111
+ 2855 2856
= 2857 0
+ 2760 2762
+ 2761 2859
+ 2769 2807
= 2861 2773
v n8
* 20 2863
+ 2864 11
+ 2864 0
+ 8 2866
= 2865 2867
all 2868
spec 37 2761 244
spec 2869 2760 2870
spec 2862 2762 2871
+ 111 2853
+ 2761 2873
+ 207 2856
+ 2769 2875
= 2876 2772
= 2875 0
+ 2760 210
+ 2768 295
= 2880 2807
refl 2879
law 2882
subst 2881 210 2762 2790 2883
+ 207 2807
+ 2768 1311
= 2885 2886
+ 206 11
+ 206 0
+ 8 2889
= 2888 2890
all 2891
spec 37 111 244
spec 2892 2760 2893
spec 2887 96 2894
subst 2878 2879 2859 2884 2895
refl 2874
law 2897
subst 2877 2873 2859 2896 2898
+ 2855 0
+ 2769 1311
= 2900 2901
+ 2864 8
+ 2903 0
= 2904 2865
all 2905
spec 26 2761 244
spec 2906 111 2907
spec 2902 2853 2908
subst 2858 2874 2860 2899 2909
subst 2858 2860 2764 2872 2910
+ 2852 215
+ 2855 2737
= 2913 2900
+ 0 111
= 2737 2915
refl 215
law 2917
subst 2916 214 2760 2821 2918
refl 2912
law 2920
subst 2914 215 2853 2919 2921
+ 0 2737
= 2738 2923
= 2735 2787
refl 213
law 2926
subst 2925 212 2761 2813 2927
refl 216
law 2929
subst 2924 213 2852 2928 2930
subst 2739 2912 2854 2922 2931
subst 2739 2854 2764 2911 2932
subst 2739 2764 2741 2851 2933
subst 2739 2741 217 2759 2934
intro 2935
intro 2936
gen 2937
gen 2938
gen 2939
gen 2940
gen 2941
gen 2942
gen 2943
mp 227 2732 2944
intro 2945
+ 337 8
= 0 2947
= 2947 0
spec 6 0 244
= 2947 16
refl 200
law 2952
subst 2951 199 1 592 2953
subst 2949 5 0 2950 2954
subst 2948 200 0 2955 2953
subst 187 0 200 2956 244
intro 2957
gen 2958
gen 2959
gen 2960
mp 205 2946 2961
intro 2962
= 9 0
spec 18 0 244
spec 17 54 2965
+ 8 54
= 0 2967
= 2967 0
s 2
s 582
= 2971 147
add0 0
law 2973
refl 2970
law 2975
subst 2972 2 0 2974 2976
addS 0 1
law 2978
subst 2969 2970 147 2977 2979
refl 234
law 2981
subst 2968 234 147 2980 2982
subst 2964 234 196 2966 2983
gen 2984
mp 198 2963 2985
intro 2986
+ 8 20
+ 20 96
= 2989 28
refl 2988
law 2991
subst 2990 20 0 244 2992
+ 0 96
= 210 2994
refl 188
law 2996
subst 2995 96 8 244 2997
subst 1113 2988 11 2993 2998
intro 2999
intro 3000
gen 3001
gen 3002
gen 3003
gen 3004
mp 195 2987 3005
intro 3006
imp 158 83
spec 180 0 244
spec 179 8 3009
mp 3008 3010 244
mp 166 244 3011
intro 3012
dne 3013
intro 3014
gen 3015
gen 3016
mp 185 3007 3017
intro 3018
imp 241 83
spec 169 0 244
spec 168 8 3021
imp 105 83
imp 3023 1350
spec 160 8 244
spec 3024 0 3025
mp 154 3026 244
mp 158 3022 3027
imp 187 105
spec 94 8 244
spec 3029 0 3030
refl 0
law 3032
subst 241 0 8 244 3033
mp 88 3031 3034
mp 92 244 3035
intro 3036
mp 3020 3028 3037
intro 3038
gen 3039
gen 3040
mp 181 3019 3041
intro 3042
= 131 20
imp 3044 83
all 3045
imp 3046 83
spec 143 8 244
imp 92 2285
imp 233 3049
= 247 20
imp 3051 83
all 3052
imp 3053 83
imp 92 251
imp 3054 3055
all 3056
spec 109 9 244
spec 3057 0 3058
spec 3050 8 3059
imp 187 83
imp 3061 2285
imp 105 3062
spec 169 8 244
spec 3063 0 3064
mp 92 3065 244
mp 162 3066 244
mp 166 3060 3067
mp 158 3068 244
mp 3047 3048 3069
intro 3070
dne 3071
intro 3072
intro 3073
gen 3074
gen 3075
mp 174 3043 3076
intro 3077
spec 152 0 244
mp 146 3079 244
spec 2653 0 244
+ 246 8
= 3082 0
= 0 96
= 0 117
refl 119
law 3086
subst 3085 119 20 244 3087
refl 20
law 3089
subst 3084 20 119 3088 3090
= 3082 112
= 0 20
refl 8
law 3094
subst 3093 8 147 244 3095
+ 54 2994
+ 96 147
+ 111 9
= 0 3099
= 3099 0
+ 96 196
+ 111 1626
= 3103 0
+ 54 97
+ 54 1292
= 3106 196
= 112 2915
spec 18 96 244
spec 3108 0 3109
refl 3105
law 3111
subst 3107 97 2994 3110 3112
+ 111 196
+ 54 112
= 3114 3115
+ 207 11
+ 8 1311
= 3117 3118
all 3119
spec 37 96 244
spec 3120 54 3121
spec 3116 0 3122
subst 3104 3105 3097 3113 3123
= 3099 112
refl 3098
law 3126
subst 3125 147 196 2984 3127
subst 3101 3102 3097 3124 3128
subst 3100 3098 3097 3129 3127
+ 622 0
+ 779 8
= 3132 0
+ 779 0
= 3134 3115
+ 1626 0
+ 54 11
= 3136 3137
all 3138
spec 26 54 244
spec 3139 96 3140
spec 3135 0 3141
subst 3133 3105 3097 3113 3142
= 3082 16
+ 96 54
spec 3108 54 3109
+ 111 54
= 0 3147
= 3147 0
+ 96 1
s 3150
+ 111 1
s 3152
= 3153 147
add0 96
law 3155
refl 3151
law 3157
subst 3154 3150 96 3156 3158
addS 96 1
law 3160
subst 3149 3151 228 3159 3161
refl 3145
law 3163
subst 3148 3145 228 3162 3164
subst 559 3145 622 3146 3165
refl 229
law 3167
subst 3144 228 622 3166 3168
subst 3083 3131 3097 3143 3169
subst 3083 3097 3098 3130 3170
subst 3092 147 8 3096 3171
subst 3083 119 20 3091 3172
mp 230 3081 3173
intro 3174
mp 2655 244 3175
intro 3176
gen 3177
mp 150 3080 3178
intro 3179
dne 3180
mp 233 244 3181
intro 3182
= 96 97
subst 241 0 1 244 3033
= 0 3150
refl 840
law 3187
subst 3186 840 20 842 3188
subst 3184 1 0 3185 3189
subst 772 28 8 244 3190
mp 40 244 3191
intro 3192
dne 3193
mp 233 244 3194
intro 3195
mp 146 3183 3196
intro 3197
dne 3198
mp 233 244 3199
intro 3200
gen 3201
mp 91 244 3202
intro 3203
dne 3204
intro 3205
intro 3206
gen 3207
gen 3208
mp 170 3078 3209
intro 3210
= 11 130
imp 3212 83
all 3213
imp 3214 83
imp 182 3215
all 3216
imp 160 3217
all 3218
imp 86 83
= 11 1
imp 3221 83
all 3222
imp 3223 83
imp 3220 3224
all 3225
ind 160
spec 86 0 244
mp 86 244 3228
intro 3229
dne 3230
intro 3231
gen 3232
mp 3226 3227 3233
spec 137 0 244
spec 136 20 3235
= 112 8
imp 3237 83
all 3238
imp 3239 83
imp 3240 83
imp 3241 256
spec 3242 0 244
= 247 9
imp 3244 83
all 3245
imp 3246 83
imp 3240 3247
spec 137 20 244
spec 3248 0 3249
mp 105 3250 244
subst 251 147 8 3096 3251
mp 233 244 3252
intro 3253
mp 3023 3243 3254
mp 1350 3236 3255
subst 1372 147 8 3096 3256
mp 1346 244 3257
intro 3258
gen 3259
mp 150 3080 3260
intro 3261
dne 3262
mp 3215 244 3263
intro 3264
= 11 228
imp 3266 83
all 3267
imp 3268 83
spec 86 9 244
subst 3269 1 0 3185 3270
mp 3215 244 3271
intro 3272
mp 146 3265 3273
intro 3274
dne 3275
intro 3276
gen 3277
intro 3278
gen 3279
mp 3219 3234 3280
mp 161 3211 3281
intro 3282
= 147 1
imp 3284 83
= 9 147
imp 3286 83
all 3287
imp 3288 83
imp 3285 3289
imp 152 3290
all 3291
imp 1272 83
= 1 147
imp 3294 83
all 3295
imp 3296 83
imp 3293 3297
ind 152
mp 1272 244 1278
intro 3300
dne 3301
intro 3302
mp 3298 3299 3303
= 147 147
spec 3287 0 244
refl 147
law 3307
mp 3305 3306 3308
intro 3309
intro 3310
intro 3311
gen 3312
mp 3292 3304 3313
mp 153 3283 3314
intro 3315
nz 0
law 3317
+ 8 147
= 3319 582
+ 0 9
= 3321 2
= 9 1
imp 3322 3323
+ 0 130
= 3325 16
= 130 8
imp 3326 3327
all 3328
spec 49 147 244
spec 3329 1 3330
spec 3324 8 3331
+ 20 9
= 3333 0
+ 130 8
= 3335 0
= 0 840
refl 582
law 3338
subst 3337 582 8 584 3339
subst 3336 8 582 3340 244
+ 54 16
= 0 3335
+ 621 8
= 3344 0
= 1035 196
= 28 45
spec 18 8 244
spec 3347 0 3348
refl 3137
law 3350
subst 3346 11 16 3349 3351
+ 621 0
+ 54 28
= 3353 3354
spec 3139 8 3140
spec 3355 0 3356
subst 3345 3137 3342 3352 3357
= 3335 16
spec 3347 54 3348
+ 20 54
= 0 3361
= 3361 0
s 840
= 3364 147
refl 2971
law 3366
subst 3365 582 8 584 3367
addS 8 1
law 3369
subst 3363 2971 9 3368 3370
refl 2967
law 3372
subst 3362 2967 9 3371 3373
subst 1625 2967 1626 3360 3374
refl 10
law 3376
subst 3359 9 1626 3375 3377
subst 3336 3136 3342 3358 3378
subst 3343 10 3342 3379 3377
+ 8 196
+ 20 1626
= 3382 0
+ 20 196
= 3384 3354
+ 96 11
+ 8 97
= 3386 3387
all 3388
spec 37 8 244
spec 3389 54 3390
spec 3385 0 3391
subst 3383 3137 3342 3352 3392
= 3333 28
refl 3319
law 3395
subst 3394 147 196 2984 3396
subst 3334 3381 3342 3393 3397
subst 3334 3342 10 3380 3398
subst 3334 10 582 3341 3399
mp 3320 3332 3400
mp 3284 3318 3401
mp 83 244 3402
intro 3403
gen 3404
mp 141 244 3405
intro 3406
dne 3407
intro 3408
gen 3409
mp 144 3316 3410
intro 3411
= 229 130
imp 3413 83
all 3414
imp 3415 83
spec 3414 0 244
+ 228 8
= 3418 147
= 0 119
refl 28
law 3421
subst 3420 28 8 244 3422
subst 3093 8 28 3423 3095
= 3418 0
+ 54 45
s 28
s 119
= 0 3428
= 3428 0
+ 45 54
+ 8 96
+ 3432 54
= 3433 0
+ 0 621
= 3381 3137
spec 37 0 244
spec 36 54 3437
spec 3436 20 3438
+ 0 3361
+ 8 3145
= 3441 11
= 97 2994
spec 18 20 244
spec 3443 54 3444
refl 3440
law 3446
subst 3442 3361 621 3445 3447
+ 3432 0
= 3449 3387
spec 26 0 244
spec 25 20 3451
spec 3450 54 3452
subst 3434 3440 3435 3448 3453
subst 3434 3435 3426 3439 3454
s 45
= 0 3433
+ 45 1
s 3458
+ 3432 1
s 3460
= 3461 147
add0 45
law 3463
refl 3459
law 3465
subst 3462 3458 45 3464 3466
addS 45 1
law 3468
subst 3434 3459 3456 3467 3469
refl 3431
law 3471
subst 3457 3431 3456 3470 3472
= 3428 147
spec 3443 0 3444
refl 3427
law 3476
subst 3474 28 45 3475 3477
subst 3430 3456 3431 3473 3478
subst 3430 3431 3426 3455 3479
subst 3429 3427 3426 3480 3477
+ 622 8
= 3482 0
+ 54 119
= 3484 196
refl 3354
law 3486
subst 3485 28 45 3475 3487
= 3131 3105
spec 3139 20 3140
spec 3489 0 3490
subst 3483 3354 3426 3488 3491
= 3418 16
= 0 3145
= 3145 0
= 3151 147
refl 3364
law 3497
subst 3496 840 20 842 3498
addS 20 1
law 3500
subst 3495 3364 130 3499 3501
refl 3361
law 3503
subst 3494 3361 130 3502 3504
subst 554 3361 621 3445 3505
refl 131
law 3507
subst 3493 130 621 3506 3508
subst 3425 3353 3426 3492 3509
subst 3425 3426 3427 3481 3510
subst 3419 28 8 3424 3511
mp 132 3417 3512
intro 3513
mp 3416 244 3514
intro 3515
gen 3516
mp 91 244 3517
intro 3518
dne 3519
intro 3520
gen 3521
gen 3522
mp 138 3412 3523
intro 3524
+ 207 96
+ 3526 0
= 3527 117
imp 3528 83
all 3529
imp 3530 83
+ 206 111
+ 3532 0
= 3533 3526
imp 3534 83
all 3535
imp 3536 83
+ 3526 11
= 3538 117
spec 3535 11 244
+ 3532 21
= 3541 2994
= 0 207
+ 206 20
= 0 3544
refl 1303
law 3546
subst 3545 1303 111 244 3547
refl 111
law 3549
subst 3543 111 1303 3548 3550
+ 3544 0
= 3541 3552
= 0 1292
refl 97
law 3555
subst 3554 97 20 244 3556
subst 3084 20 97 3557 3090
= 3541 0
+ 96 207
+ 8 3560
+ 0 3561
+ 1303 97
+ 3544 1292
= 0 3564
= 3564 0
+ 8 207
+ 3567 2994
+ 20 206
+ 8 111
+ 3569 3570
= 3571 0
+ 0 3560
+ 8 3573
spec 3389 0 3390
spec 35 3560 3575
+ 207 2994
+ 8 3577
+ 206 3570
+ 20 3579
= 3580 28
= 3579 0
+ 0 3526
+ 8 3532
= 3584 11
+ 0 206
= 2889 3586
spec 18 207 244
spec 3587 96 3588
refl 3583
law 3590
subst 3585 3526 3560 3589 3591
+ 2733 11
+ 8 2839
= 3593 3594
all 3595
spec 37 207 244
spec 3596 0 3597
spec 2891 96 3598
subst 3582 3583 3573 3592 3599
refl 3578
law 3601
subst 3581 3577 3573 3600 3602
+ 3569 0
+ 20 2889
= 3604 3605
+ 119 0
= 3607 3386
all 3608
spec 26 8 244
spec 3609 207 3610
spec 3606 2994 3611
subst 3572 3578 3574 3603 3612
subst 3572 3574 3562 3576 3613
+ 3567 97
+ 3569 1292
= 3616 3604
refl 3615
law 3618
subst 3617 97 2994 3110 3619
+ 0 1292
= 3564 3621
spec 3587 8 3588
refl 3563
law 3624
subst 3622 1303 3567 3623 3625
subst 3566 3615 3568 3620 3626
subst 3566 3568 3562 3614 3627
subst 3565 3563 3562 3628 3625
+ 3560 16
+ 111 206
+ 3631 2988
= 3632 0
+ 0 3567
+ 96 3634
+ 8 3569
+ 111 3636
= 3637 0
+ 96 3567
+ 0 3639
+ 111 3569
+ 8 3641
= 3642 11
+ 111 28
+ 20 112
= 3644 3645
spec 3120 8 3121
spec 3646 207 3647
refl 3640
law 3649
subst 3643 3639 3561 3648 3650
+ 111 11
+ 8 112
= 3652 3653
spec 3120 0 3121
spec 3654 3567 3655
subst 3638 3640 3562 3651 3656
+ 207 16
+ 96 3658
+ 206 2988
+ 111 3660
= 3661 112
= 3660 0
+ 0 1303
+ 8 3544
= 3665 11
refl 3664
law 3667
subst 3666 1303 3567 3623 3668
spec 2891 8 3598
subst 3663 3664 3634 3669 3670
refl 3659
law 3672
subst 3662 3658 3634 3671 3673
+ 3631 0
+ 111 2889
= 3675 3676
+ 1303 0
= 3678 3117
all 3679
spec 26 96 244
spec 3680 207 3681
spec 3677 16 3682
subst 3633 3659 3635 3674 3683
subst 3633 3635 3562 3657 3684
+ 3560 11
+ 3631 21
= 3687 3675
refl 3686
law 3689
subst 3688 11 16 3349 3690
+ 0 21
= 3541 3692
refl 3538
law 3694
subst 3693 3526 3560 3589 3695
subst 3559 3686 3630 3691 3696
subst 3559 3630 3562 3685 3697
subst 3559 3562 3563 3629 3698
subst 3553 97 20 3558 3699
subst 3542 1303 111 3551 3700
mp 3539 3540 3701
intro 3702
mp 3537 244 3703
intro 3704
gen 3705
mp 100 244 3706
intro 3707
dne 3708
mp 3531 244 3709
intro 3710
gen 3711
mp 115 244 3712
intro 3713
dne 3714
intro 3715
intro 3716
gen 3717
gen 3718
gen 3719
gen 3720
mp 129 3525 3721
intro 3722
= 112 20
imp 3724 83
all 3725
imp 3726 83
= 3652 20
spec 1313 11 244
+ 207 21
= 3730 0
= 3730 16
= 0 111
= 0 1244
refl 1292
law 3735
subst 3734 1292 96 244 3736
refl 96
law 3738
subst 3733 96 1292 3737 3739
+ 0 3570
+ 1292 0
+ 1244 8
= 0 3743
= 3743 0
+ 3570 0
+ 20 207
+ 3747 8
= 3748 0
+ 8 2915
spec 35 111 3575
+ 20 1303
= 3752 28
spec 2788 0 2789
refl 3653
law 3755
subst 3753 112 2915 3754 3756
+ 3747 0
+ 20 1311
= 3758 3759
spec 3609 111 3610
spec 3760 0 3761
subst 3749 3653 3750 3757 3762
subst 3749 3750 3741 3751 3763
= 3743 16
spec 2788 8 2789
refl 3742
law 3767
subst 3765 1292 3570 3766 3768
subst 3745 3746 3741 3764 3769
subst 3744 3742 3741 3770 3768
+ 111 16
+ 207 2988
= 3773 0
+ 8 1244
= 3775 11
refl 3621
law 3777
subst 3776 1292 3570 3766 3778
spec 2892 0 2893
spec 3119 8 3780
subst 3774 3621 3741 3779 3781
= 3730 1311
refl 3652
law 3784
subst 3783 11 16 3349 3785
subst 3731 3772 3741 3782 3786
subst 3731 3741 3742 3771 3787
subst 3732 1292 96 3740 3788
subst 3731 97 20 3558 3789
mp 3728 3729 3790
intro 3791
mp 1315 244 3792
intro 3793
gen 3794
mp 100 244 3795
intro 3796
dne 3797
mp 3727 244 3798
intro 3799
gen 3800
mp 100 244 3801
intro 3802
dne 3803
intro 3804
intro 3805
gen 3806
gen 3807
gen 3808
mp 110 3723 3809
intro 3810
= 582 0
spec 90 1 244
= 840 0
subst 3814 8 0 244 584
mp 3812 3813 3815
intro 3816
intro 3817
gen 3818
gen 3819
mp 95 3811 3820
intro 3821
spec 84 0 244
mp 6 3823 2950
intro 3824
gen 3825
mp 87 3822 3826
intro 3827
* 188 8
= 3829 0
* 0 21
* 8 188
= 3832 0
* 0 20
+ 3834 64
* 8 96
* 8 20
+ 3836 3837
= 3838 0
+ 70 64
+ 2747 3837
= 3841 2749
spec 66 0 244
spec 65 8 3843
refl 3840
law 3845
subst 3842 64 59 3844 3846
+ 0 3837
= 3838 3848
spec 65 20 3843
refl 3835
law 3851
subst 3849 3834 70 3850 3852
subst 3839 3840 77 3847 3853
* 8 97
+ 3836 59
= 3855 3856
spec 74 0 244
spec 73 20 3858
spec 3857 8 3859
subst 3833 3835 77 3854 3860
* 188 0
* 0 188
= 3862 3863
spec 66 21 244
spec 3864 0 3865
subst 3830 3831 77 3861 3866
gen 3867
gen 3868
gen 3869
mp 81 3828 3870
intro 3871
* 20 3319
* 20 147
+ 69 3874
= 3873 3875
imp 72 3876
all 3877
* 8 2
* 8 1
+ 59 3880
= 3879 3881
ind 72
* 20 582
= 3884 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3888 3889
* 20 1
= 0 3891
mul0 8
law 3893
refl 3880
law 3895
subst 3892 3880 1 3894 3896
refl 3887
law 3898
subst 3890 1 3880 3897 3899
= 0 3888
add0 59
law 3902
subst 3901 3887 59 3903 3899
subst 3886 3887 3881 3900 3904
= 3884 70
refl 3879
law 3907
subst 3906 2 0 2974 3908
subst 3885 59 3881 3905 3909
mp 3882 3883 3910
* 96 3333
= 3912 0
* 20 12
* 96 310
= 3915 0
+ 68 20
* 96 21
+ 3918 96
= 3919 0
+ 71 20
* 96 20
+ 3922 2747
+ 3923 96
= 3924 0
+ 70 20
+ 69 3926
+ 2747 96
+ 3922 3928
+ 3922 0
= 3929 3930
* 96 9
= 0 3932
mulS 20 0
law 3934
refl 3874
law 3936
subst 3933 3874 3926 3935 3937
refl 3927
law 3939
subst 3931 3926 3874 3938 3940
+ 3923 0
+ 3922 2749
= 3942 3943
* 111 96
+ 3945 8
+ 3946 0
+ 3945 11
= 3947 3948
all 3949
spec 26 69 244
spec 3950 70 3951
spec 3944 20 3952
subst 3925 3927 3875 3941 3953
= 3919 2994
refl 3917
law 3956
subst 3955 68 71 244 3957
subst 3920 3921 3875 3954 3958
mulS 20 11
law 3960
subst 3916 3917 3875 3959 3961
* 96 0
= 3912 3963
addS 8 0
law 3965
refl 3873
law 3967
subst 3964 3319 12 3966 3968
subst 3913 3914 3875 3962 3969
intro 3970
gen 3971
mp 3878 3911 3972
gen 3973
gen 3974
mp 75 3872 3975
intro 3976
* 8 147
* 147 8
= 3978 3979
imp 65 3980
all 3981
* 0 1
= 3983 51
ind 65
= 3880 0
= 0 329
refl 51
law 3988
subst 3987 51 1 613 3989
mul0 0
law 3991
subst 3986 1 51 3990 3992
mp 3984 3985 3993
* 20 9
= 3995 0
+ 59 8
+ 69 20
= 3998 0
+ 64 8
* 9 20
= 0 4001
spec 62 0 244
spec 61 8 4003
refl 3979
law 4005
subst 4002 3979 4000 4004 4006
= 3998 45
refl 3997
law 4009
subst 4008 59 64 244 4010
subst 3999 4000 3979 4007 4011
mulS 8 0
law 4013
subst 3996 3997 3979 4012 4014
intro 4015
gen 4016
mp 3982 3994 4017
gen 4018
mp 67 3977 4019
intro 4020
* 9 147
+ 3978 147
= 4022 4023
imp 61 4024
all 4025
* 147 1
+ 3983 1
= 4027 4028
ind 61
* 9 1
= 4031 0
+ 3880 1
= 0 4033
add0 3983
law 4035
refl 4028
law 4037
subst 4034 4028 3983 4036 4038
= 0 3880
refl 3983
law 4041
subst 4040 3983 1 3992 4042
subst 1012 3983 4028 4039 4043
mul0 147
law 4045
subst 4032 1 4028 4044 4046
mp 4029 4030 4047
* 130 9
= 4049 0
+ 58 9
* 130 8
+ 4052 130
= 4053 0
+ 60 9
+ 69 8
+ 4056 130
= 4057 0
+ 60 8
s 4059
+ 4056 20
s 4061
= 4062 0
+ 3997 0
s 4064
+ 3998 8
s 4066
= 4067 0
+ 3997 147
+ 3998 9
= 4070 3321
= 0 3995
refl 3978
law 4073
subst 4072 3978 3997 4014 4074
refl 4069
law 4076
subst 4071 3997 3978 4075 4077
= 0 4070
addS 3997 0
law 4080
subst 4079 4069 4065 4081 4077
subst 4068 4069 4023 4078 4082
= 4062 147
+ 4056 0
+ 3889 8
= 4085 4086
+ 3922 8
+ 4088 0
+ 3930 8
= 4089 4090
all 4091
spec 32 59 244
spec 4092 0 4093
spec 4087 8 4094
refl 4060
law 4096
subst 4084 4059 4064 4095 4097
subst 4063 4065 4023 4083 4098
addS 60 8
law 4100
subst 4058 4060 4023 4099 4101
= 4053 3325
refl 4051
law 4104
subst 4103 58 60 244 4105
subst 4054 4055 4023 4102 4106
mulS 9 0
law 4108
subst 4050 4051 4023 4107 4109
intro 4110
gen 4111
mp 4026 4048 4112
gen 4113
mp 63 4021 4114
intro 4115
* 54 147
= 4117 147
imp 56 4118
all 4119
* 54 1
= 4121 1
ind 56
mul0 54
law 4124
mp 4122 4123 4125
* 54 9
= 4127 0
+ 319 54
= 4129 0
s 736
+ 319 1
s 4132
= 4133 0
s 55
s 319
= 4136 147
refl 4135
law 4138
subst 4137 55 0 244 4139
= 4133 147
add0 55
law 4142
refl 4131
law 4144
subst 4141 736 55 4143 4145
subst 4134 4135 147 4140 4146
addS 55 1
law 4148
subst 4130 4131 147 4147 4149
mulS 54 0
law 4151
subst 4128 505 147 4150 4152
intro 4153
gen 4154
mp 4120 4126 4155
mp 57 4116 4156
intro 4157
* 1 147
= 4159 1
imp 52 4160
all 4161
* 1 1
= 4163 1
ind 52
mul0 1
law 4166
mp 4164 4165 4167
* 1 9
= 4169 0
+ 329 1
= 4171 0
add0 51
law 4173
subst 4172 51 1 244 4174
mulS 1 0
law 4176
subst 4170 504 1 4175 4177
intro 4178
gen 4179
mp 4162 4168 4180
mp 53 4158 4181
intro 4182
= 97 28
= 96 20
imp 4184 4185
= 112 11
imp 4187 564
all 4188
spec 43 20 244
spec 4189 8 4190
spec 4186 0 4191
= 119 0
= 3432 0
spec 17 8 2965
subst 4194 16 11 4195 244
subst 4193 45 11 4196 3475
mp 39 4192 4197
intro 4198
gen 4199
gen 4200
gen 4201
mp 50 4183 4202
intro 4203
+ 20 147
= 4205 3319
imp 4206 40
imp 41 4207
all 4208
= 582 2
imp 4210 88
ind 41
subst 3814 2 0 2974 244
subst 187 582 0 4213 3340
intro 4214
mp 4211 4212 4215
= 3427 12
inj 28 11
law 4218
+ 96 9
= 4220 0
subst 4221 3319 12 3966 244
= 0 4220
addS 20 0
law 4224
refl 4205
law 4226
subst 4223 4205 3427 4225 4227
subst 3430 4205 12 4222 4228
mp 4217 4219 4229
mp 39 244 4230
intro 4231
intro 4232
gen 4233
mp 4209 4216 4234
gen 4235
gen 4236
mp 44 4204 4237
intro 4238
+ 96 21
= 4240 0
+ 188 8
= 4242 0
+ 2988 0
+ 2989 0
+ 20 97
= 4245 4246
spec 3609 20 3610
spec 4247 0 4248
= 4242 16
spec 3443 8 3444
refl 22
law 4252
subst 4250 21 2988 4251 4253
subst 4243 4244 34 4249 4254
= 0 4242
+ 188 0
+ 96 28
= 4257 4258
= 3742 3652
all 4260
spec 26 20 244
spec 4261 8 4262
spec 4259 0 4263
subst 4256 22 23 4264 4253
subst 4241 22 34 4255 4265
gen 4266
gen 4267
gen 4268
mp 38 4239 4269
intro 4270
+ 20 16
+ 119 20
= 0 4273
spec 4261 0 4262
spec 3608 8 4275
refl 29
law 4277
subst 4274 29 4272 4276 4278
= 4240 97
refl 23
law 4281
subst 4280 11 16 3349 4282
subst 4241 4272 29 4279 4283
subst 4243 23 29 4284 4264
gen 4285
gen 4286
gen 4287
mp 33 4271 4288
intro 4289
+ 21 147
+ 20 3319
= 4291 4292
imp 24 4293
all 4294
+ 11 1
+ 8 2
= 4296 4297
ind 24
+ 21 1
= 4300 0
= 21 28
= 0 582
refl 2
law 4304
subst 4303 2 0 2974 4305
refl 11
law 4307
subst 4302 0 2 4306 4308
add0 11
law 4310
subst 4301 11 4297 4309 4311
mp 4298 4299 4312
+ 188 9
= 4314 0
s 22
s 4242
= 4317 0
s 23
s 4240
= 4320 0
+ 20 12
+ 96 310
= 4323 97
= 0 3333
subst 4325 3319 12 3966 3396
refl 4322
law 4327
subst 4324 12 3319 4326 4328
= 0 4323
addS 20 11
law 4331
subst 4330 4322 4319 4332 4328
subst 4321 4322 4292 4329 4333
= 4317 147
refl 4316
law 4336
subst 4335 22 23 244 4337
subst 4318 4319 4292 4334 4338
addS 21 0
law 4340
subst 4315 4316 4292 4339 4341
intro 4342
gen 4343
mp 4295 4313 4344
gen 4345
gen 4346
mp 27 4290 4347
intro 4348
+ 147 8
= 3319 4350
imp 17 4351
all 4352
= 2 5
ind 17
= 0 576
refl 5
law 4357
subst 4356 5 0 2950 4358
subst 3812 0 5 4359 2974
mp 4354 4355 4360
= 310 0
s 16
+ 9 20
= 0 4364
spec 14 0 244
spec 13 8 4366
refl 4350
law 4368
subst 4365 4350 4363 4367 4369
= 310 147
refl 12
law 4372
subst 4371 11 16 244 4373
subst 4362 4363 4350 4370 4374
subst 3334 12 4350 4375 3966
intro 4376
gen 4377
mp 4353 4361 4378
gen 4379
mp 19 4349 4380
intro 4381
+ 9 147
s 3319
= 4383 4384
imp 13 4385
all 4386
+ 147 1
= 4388 2970
ind 13
+ 9 1
= 4391 0
subst 3286 0 2 4306 3308
add0 147
law 4394
subst 4392 147 2970 4393 4395
mp 4389 4390 4396
= 2339 0
s 10
s 3335
= 4400 0
s 12
s 310
= 4403 147
refl 4402
law 4405
subst 4404 12 3319 4326 4406
= 4400 147
refl 4399
law 4409
subst 4408 10 12 244 4410
subst 4401 4402 4384 4407 4411
addS 9 0
law 4413
subst 4398 4399 4384 4412 4414
intro 4415
gen 4416
mp 4387 4397 4417
gen 4418
mp 15 4382 4419
intro 4420
+ 1 147
= 4422 147
imp 6 4423
all 4424
ind 6
mp 336 4426 590
+ 1 9
= 4428 0
s 5
s 576
= 4431 147
refl 4430
law 4433
subst 4432 5 0 244 4434
addS 1 0
law 4436
subst 4429 4430 147 4435 4437
intro 4438
gen 4439
mp 4425 4427 4440
mp 7 4421 4441
intro 4442
gen 2974
mp 4 4443 4444"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → ((n2 + (Nat.succ 0)) = n1)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n1)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((n1 = (Nat.succ n0)) → False) → (n2 = n1))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → ((n2 + (Nat.succ 0)) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n1))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ (Nat.succ n0)))) → (((n1 = (Nat.succ n0)) → False) → (n2 = n1))))))) :=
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
