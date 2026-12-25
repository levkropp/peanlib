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
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 2 10
imp 9 11
+ 4 2
= 13 0
imp 14 6
all 15
imp 16 6
s 10
= 2 18
imp 17 19
imp 20 6
imp 12 21
imp 22 6
z
s 24
+ 25 2
= 26 0
imp 27 6
all 28
imp 29 6
= 26 10
imp 31 6
all 32
imp 33 6
imp 30 34
imp 23 35
all 36
all 37
all 38"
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
= 131 96
imp 224 83
all 225
imp 226 83
= 0 8
imp 227 228
= 0 9
imp 101 230
imp 227 83
= 192 8
imp 233 83
all 234
imp 235 83
hyp
= 0 130
imp 238 236
imp 230 236
all 240
= 11 1
imp 242 83
all 243
imp 244 83
imp 245 83
spec 176 0 237
spec 175 1 247
+ 8 1
s 249
+ 250 0
= 251 249
imp 252 83
all 253
imp 254 83
spec 143 2 237
+ 130 8
+ 257 0
= 258 249
imp 259 83
all 260
imp 261 83
= 251 257
imp 263 83
all 264
imp 265 83
+ 20 1
s 267
+ 268 0
s 96
+ 270 20
= 269 271
imp 272 83
all 273
imp 274 83
+ 271 0
= 276 8
imp 277 83
all 278
imp 279 83
= 269 8
imp 281 83
all 282
imp 283 83
imp 280 284
imp 275 285
+ 96 1
s 287
+ 288 0
= 289 20
imp 290 83
all 291
imp 292 83
= 289 8
imp 294 83
all 295
imp 296 83
imp 92 297
imp 293 298
all 299
s 2
spec 109 301 237
spec 300 10 302
spec 286 2 303
+ 301 8
= 305 10
spec 264 8 237
+ 250 20
= 308 0
* 54 8
+ 310 54
+ 55 311
= 0 257
= 257 0
+ 51 311
* 1 8
+ 316 1
+ 55 317
+ 315 318
+ 311 317
= 320 311
+ 1 54
= 322 54
* 54 20
+ 324 54
+ 195 1
+ 325 326
= 327 325
+ 51 325
+ 55 326
+ 329 330
+ 55 325
= 331 332
imp 328 333
imp 323 334
* 54 96
+ 336 54
* 1 96
+ 338 1
+ 337 339
= 340 8
+ 51 337
+ 55 339
+ 342 343
+ 55 8
= 344 345
imp 341 346
imp 323 347
all 348
= 322 20
* 54 111
+ 351 54
* 1 111
+ 353 1
+ 352 354
= 355 8
+ 51 352
+ 55 354
+ 357 358
= 359 213
imp 356 360
imp 350 361
all 362
all 363
* 54 203
+ 365 54
+ 366 96
= 367 8
+ 51 366
+ 55 96
+ 369 370
= 371 213
imp 368 372
imp 350 373
all 374
all 375
all 376
+ 51 111
+ 378 370
= 379 213
imp 207 380
imp 350 381
all 382
all 383
all 384
all 385
+ 1 203
= 387 20
+ 378 211
= 389 213
imp 207 390
imp 388 391
all 392
all 393
all 394
all 395
all 396
spec 222 1 237
spec 397 54 398
spec 386 311 399
spec 377 317 400
spec 364 54 401
spec 349 311 402
spec 335 0 403
spec 6 54 237
mp 323 404 405
+ 54 1
= 407 54
+ 55 54
+ 51 1
+ 409 410
= 411 409
imp 408 412
imp 408 413
= 407 8
= 411 345
imp 415 416
imp 408 417
all 418
= 407 20
= 411 213
imp 415 421
imp 420 422
all 423
all 424
+ 54 96
= 426 8
+ 51 96
+ 409 428
= 429 213
imp 427 430
imp 420 431
all 432
all 433
all 434
+ 55 111
+ 436 428
= 437 213
imp 207 438
imp 420 439
all 440
all 441
all 442
all 443
+ 54 203
= 445 20
+ 436 211
= 447 213
imp 207 448
imp 446 449
all 450
all 451
all 452
all 453
all 454
spec 222 54 237
spec 455 1 456
spec 444 54 457
spec 435 1 458
spec 425 54 459
spec 419 54 460
spec 414 8 461
spec 3 54 237
mp 408 462 463
mp 408 464 463
mp 321 406 465
= 0 318
= 9 315
+ 316 325
= 130 469
+ 469 0
= 257 471
imp 88 472
imp 470 473
= 270 8
= 271 11
imp 183 476
imp 475 477
all 478
s 111
= 480 8
+ 480 20
= 482 11
imp 183 483
imp 481 484
all 485
all 486
spec 190 9 237
spec 487 0 488
spec 479 315 489
spec 474 318 490
= 130 0
+ 54 8
+ 54 20
= 494 0
+ 316 54
+ 51 496
+ 310 1
+ 51 498
+ 497 499
+ 496 498
= 501 311
+ 1 1
= 503 1
+ 195 54
+ 324 1
+ 505 506
= 507 325
+ 51 505
+ 51 506
+ 509 510
= 511 329
imp 508 512
imp 504 513
+ 338 54
+ 336 1
+ 515 516
= 517 8
+ 51 515
+ 51 516
+ 519 520
+ 51 8
= 521 522
imp 518 523
imp 504 524
all 525
= 503 20
+ 353 54
+ 351 1
+ 528 529
= 530 8
+ 51 528
+ 51 529
+ 532 533
= 534 213
imp 531 535
imp 527 536
all 537
all 538
* 1 203
+ 540 54
+ 541 96
= 542 8
+ 51 541
+ 544 428
= 545 213
imp 543 546
imp 527 547
all 548
all 549
all 550
+ 378 428
= 552 213
imp 207 553
imp 527 554
all 555
all 556
all 557
all 558
spec 397 1 398
spec 559 496 560
spec 551 498 561
spec 539 1 562
spec 526 311 563
spec 514 0 564
spec 3 1 237
mp 504 565 566
+ 51 54
+ 55 1
+ 568 569
= 570 409
imp 408 571
imp 323 572
= 570 345
imp 415 574
imp 323 575
all 576
= 570 213
imp 415 578
imp 350 579
all 580
all 581
+ 568 370
= 583 213
imp 427 584
imp 350 585
all 586
all 587
all 588
spec 386 54 399
spec 589 1 590
spec 582 54 591
spec 577 54 592
spec 573 8 593
mp 323 594 405
mp 408 595 463
mp 502 567 596
= 8 499
= 54 497
+ 316 505
= 54 600
+ 600 0
= 494 602
imp 183 603
imp 601 604
= 54 8
= 96 0
= 426 11
imp 607 608
imp 606 609
all 610
= 494 11
imp 183 612
imp 606 613
all 614
all 615
spec 190 54 237
spec 616 8 617
spec 611 497 618
spec 605 499 619
= 54 496
= 54 0
+ 316 0
= 54 623
imp 622 624
spec 200 0 237
spec 199 54 626
spec 625 496 627
= 54 54
= 54 196
imp 622 630
+ 338 0
= 8 632
imp 88 633
all 634
spec 200 8 237
spec 635 54 636
spec 631 54 637
refl 54
law 639
mp 629 638 640
mp 621 628 641
mp 599 620 642
+ 316 506
= 0 644
= 644 0
+ 1 8
spec 6 8 237
+ 1 498
+ 1 506
= 650 5
= 506 0
add0 8
law 653
= 506 2
spec 56 8 237
refl 498
law 657
subst 655 310 8 656 658
subst 652 249 8 654 659
refl 649
law 661
subst 651 498 8 660 662
+ 0 506
= 644 664
spec 52 0 237
refl 499
law 667
subst 665 51 1 666 668
subst 646 649 647 663 669
subst 646 647 8 648 670
subst 645 499 8 671 668
mp 598 643 672
subst 495 500 315 597 673
spec 193 8 237
subst 492 493 315 674 675
mp 468 491 676
+ 310 326
= 0 678
= 678 0
add0 0
law 681
+ 0 317
+ 8 326
= 684 11
= 326 0
add0 1
law 687
= 326 2
spec 52 8 237
refl 317
law 691
subst 689 316 1 690 692
subst 686 503 1 688 693
refl 683
law 695
subst 685 317 1 694 696
+ 0 326
= 678 698
spec 56 0 237
refl 318
law 701
subst 699 55 0 700 702
subst 680 683 2 697 703
subst 680 2 0 682 704
subst 679 318 0 705 702
mp 467 677 706
subst 314 319 312 466 707
refl 10
law 709
subst 313 10 312 708 710
+ 55 496
+ 712 499
+ 55 505
+ 714 510
= 715 332
imp 508 716
imp 408 717
+ 55 515
+ 719 520
= 720 345
imp 518 721
imp 408 722
all 723
+ 55 528
+ 725 533
= 726 213
imp 531 727
imp 420 728
all 729
all 730
+ 55 541
+ 732 428
= 733 213
imp 543 734
imp 420 735
all 736
all 737
all 738
spec 444 496 457
spec 739 498 740
spec 731 54 741
spec 724 311 742
spec 718 0 743
mp 408 744 463
mp 502 745 596
= 301 712
+ 310 505
= 250 748
+ 748 0
= 308 750
imp 183 751
imp 749 752
= 268 8
+ 268 96
= 755 11
imp 607 756
imp 754 757
all 758
= 288 8
+ 288 20
= 761 11
imp 183 762
imp 760 763
all 764
all 765
spec 190 301 237
spec 766 8 767
spec 759 712 768
spec 753 499 769
= 250 0
+ 54 2
+ 54 249
= 773 0
+ 497 318
+ 496 317
= 776 496
+ 505 326
= 778 505
+ 509 330
= 780 714
imp 779 781
imp 323 782
+ 515 339
= 784 8
+ 519 343
= 786 345
imp 785 787
imp 323 788
all 789
+ 528 354
= 791 8
+ 532 358
= 793 213
imp 792 794
imp 350 795
all 796
all 797
+ 544 370
= 799 213
imp 543 800
imp 350 801
all 802
all 803
all 804
spec 386 496 399
spec 805 317 806
spec 798 54 807
spec 790 496 808
spec 783 0 809
mp 323 810 405
+ 568 410
= 812 568
imp 408 813
imp 504 814
= 812 522
imp 415 816
imp 504 817
all 818
= 812 213
imp 415 820
imp 527 821
all 822
all 823
+ 568 428
= 825 213
imp 427 826
imp 527 827
all 828
all 829
all 830
spec 559 54 560
spec 831 1 832
spec 824 1 833
spec 819 54 834
spec 815 8 835
mp 504 836 566
mp 408 837 463
mp 777 811 838
= 2 318
= 249 0
= 773 602
imp 841 842
imp 601 843
= 267 0
+ 54 267
= 846 11
imp 845 847
imp 606 848
all 849
spec 616 2 617
spec 850 497 851
spec 844 318 852
mp 599 853 642
+ 51 317
+ 318 855
+ 317 317
= 857 317
+ 326 326
= 859 326
+ 51 326
+ 330 861
= 862 330
imp 860 863
imp 408 864
+ 339 339
= 866 8
+ 51 339
+ 343 868
= 869 345
imp 867 870
imp 408 871
all 872
+ 354 354
= 874 8
+ 51 354
+ 358 876
= 877 213
imp 875 878
imp 420 879
all 880
all 881
+ 540 1
+ 883 96
= 884 8
+ 55 883
+ 886 428
= 887 213
imp 885 888
imp 420 889
all 890
all 891
all 892
spec 444 317 457
spec 893 317 894
spec 882 54 895
spec 873 317 896
spec 865 0 897
mp 408 898 463
+ 410 410
= 900 410
imp 504 901
imp 504 902
= 503 8
= 900 522
imp 904 905
imp 504 906
all 907
= 900 213
imp 904 909
imp 527 910
all 911
all 912
+ 1 96
= 914 8
+ 410 428
= 916 213
imp 915 917
imp 527 918
all 919
all 920
all 921
spec 559 1 560
spec 922 1 923
spec 913 1 924
spec 908 1 925
spec 903 8 926
mp 504 927 566
mp 504 928 566
mp 858 899 929
= 1 855
= 8 678
= 1 0
+ 678 0
= 249 934
imp 933 935
imp 932 936
= 267 11
imp 933 938
imp 40 939
all 940
spec 190 0 237
spec 189 1 942
spec 941 318 943
spec 937 855 944
mp 467 945 706
= 1 317
= 1 623
imp 933 948
spec 199 1 626
spec 949 317 950
= 1 1
= 1 196
imp 933 953
spec 635 1 636
spec 954 1 955
refl 1
law 957
mp 952 956 958
mp 947 951 959
mp 931 946 960
subst 841 856 318 930 961
mp 840 854 962
subst 774 775 712 839 963
spec 193 2 237
subst 771 772 712 964 965
mp 747 770 966
mp 598 967 672
subst 309 713 312 746 968
subst 309 312 10 711 969
mp 306 307 970
intro 971
mp 266 304 972
+ 270 0
= 974 20
imp 975 83
all 976
imp 977 83
= 276 21
imp 979 83
all 980
imp 981 83
imp 92 982
imp 978 983
+ 480 0
= 985 96
imp 986 83
all 987
imp 988 83
+ 482 0
= 990 119
imp 991 83
all 992
imp 993 83
imp 92 994
imp 989 995
all 996
s 203
+ 998 0
= 999 96
imp 1000 83
all 1001
imp 1002 83
+ 998 20
+ 1004 0
= 1005 119
imp 1006 83
all 1007
imp 1008 83
imp 92 1009
imp 1003 1010
all 1011
all 1012
spec 128 9 237
spec 1013 0 1014
spec 997 0 1015
spec 984 1 1016
= 9 0
= 974 8
imp 1019 83
all 1020
imp 1021 83
imp 492 1022
spec 94 9 237
spec 1023 0 1024
refl 0
law 1026
subst 228 0 9 237 1027
mp 1018 1025 1028
mp 166 1017 1029
mp 245 1030 237
mp 262 973 1031
mp 255 256 1032
intro 1033
mp 246 248 1034
intro 1035
gen 1036
gen 1037
spec 241 8 1038
spec 239 0 1039
mp 230 1040 237
intro 1041
mp 101 237 237
mp 230 1042 1043
intro 1044
imp 1022 83
= 11 96
imp 1047 83
all 1048
imp 1049 83
imp 1046 1050
spec 180 8 237
spec 1051 20 1052
mp 232 1053 237
mp 101 1045 1054
mp 236 237 1055
intro 1056
= 192 20
imp 1058 83
all 1059
imp 1060 83
= 192 96
imp 1062 83
all 1063
imp 1064 83
= 0 20
imp 1066 236
imp 1065 1067
imp 228 236
imp 1061 1069
all 1070
+ 21 1
s 1072
+ 1073 0
= 1074 1072
imp 1075 83
all 1076
imp 1077 83
+ 11 1
spec 143 1079 237
+ 494 8
+ 1081 0
= 1082 1072
imp 1083 83
all 1084
imp 1085 83
= 1074 1081
imp 1087 83
all 1088
imp 1089 83
+ 184 1
s 1091
+ 1092 0
+ 426 20
= 1093 1094
imp 1095 83
all 1096
imp 1097 83
+ 1094 0
= 1099 8
imp 1100 83
all 1101
imp 1102 83
= 1093 8
imp 1104 83
all 1105
imp 1106 83
imp 1103 1107
imp 1098 1108
+ 206 1
s 1110
+ 1111 0
= 1112 20
imp 1113 83
all 1114
imp 1115 83
= 1112 8
imp 1117 83
all 1118
imp 1119 83
imp 92 1120
imp 1116 1121
all 1122
+ 493 0
s 1079
spec 109 1125 237
spec 1123 1124 1126
spec 1109 1079 1127
+ 1125 1
= 1129 1124
spec 1088 1 237
+ 1073 1
= 1132 0
= 0 1081
= 1081 0
= 493 315
= 494 469
= 1081 471
imp 88 1138
imp 1137 1139
= 1094 11
imp 183 1141
imp 427 1142
all 1143
+ 54 111
= 1145 8
+ 1145 20
= 1147 11
imp 183 1148
imp 1146 1149
all 1150
all 1151
spec 190 493 237
spec 1152 0 1153
spec 1144 315 1154
spec 1140 318 1155
= 407 0
+ 497 855
+ 509 861
= 1159 509
imp 779 1160
imp 504 1161
+ 519 868
= 1163 522
imp 785 1164
imp 504 1165
all 1166
+ 532 876
= 1168 213
imp 792 1169
imp 527 1170
all 1171
all 1172
spec 551 317 561
spec 1173 1 1174
spec 1167 496 1175
spec 1162 0 1176
mp 504 1177 566
mp 777 1178 838
= 407 602
imp 933 1180
imp 601 1181
= 407 11
imp 933 1183
imp 606 1184
all 1185
spec 616 1 617
spec 1186 497 1187
spec 1182 855 1188
mp 599 1189 642
mp 931 1190 960
subst 1157 1158 497 1179 1191
spec 193 1 237
subst 622 407 497 1192 1193
mp 599 620 1194
mp 598 1195 672
subst 495 500 315 597 1196
mp 1136 1156 1197
mp 467 1198 706
subst 1135 319 312 466 1199
refl 1124
law 1201
subst 1134 1124 312 1200 1202
+ 312 855
+ 332 861
= 1205 332
imp 328 1206
imp 408 1207
+ 55 337
+ 1209 868
= 1210 345
imp 341 1211
imp 408 1212
all 1213
+ 55 352
+ 1215 876
= 1216 213
imp 356 1217
imp 420 1218
all 1219
all 1220
+ 55 366
+ 1222 428
= 1223 213
imp 368 1224
imp 420 1225
all 1226
all 1227
all 1228
spec 444 311 457
spec 1229 317 1230
spec 1221 54 1231
spec 1214 311 1232
spec 1208 0 1233
mp 408 1234 463
mp 321 1235 465
= 1125 312
+ 310 325
= 1073 1238
+ 1238 0
= 1132 1240
imp 933 1241
imp 1239 1242
= 1092 8
+ 1092 1
= 1245 11
imp 933 1246
imp 1244 1247
all 1248
= 1111 8
+ 1111 20
= 1251 11
imp 183 1252
imp 1250 1253
all 1254
all 1255
spec 190 1125 237
spec 1256 1 1257
spec 1249 312 1258
spec 1243 855 1259
= 1073 0
+ 54 1079
+ 54 1072
= 1263 0
+ 55 498
+ 497 1265
+ 55 506
+ 509 1267
= 1268 332
imp 508 1269
imp 323 1270
+ 55 516
+ 519 1272
= 1273 345
imp 518 1274
imp 323 1275
all 1276
+ 55 529
+ 532 1278
= 1279 213
imp 531 1280
imp 350 1281
all 1282
all 1283
spec 805 498 806
spec 1284 54 1285
spec 1277 311 1286
spec 1271 0 1287
mp 323 1288 405
mp 502 1289 596
= 1079 1265
= 1072 0
= 1263 602
imp 1292 1293
imp 601 1294
= 1091 0
+ 54 1091
= 1297 11
imp 1296 1298
imp 606 1299
all 1300
spec 616 1079 617
spec 1301 497 1302
spec 1295 1265 1303
mp 599 1304 642
+ 1265 855
+ 498 317
= 1307 498
+ 506 326
= 1309 506
+ 1267 861
= 1311 1267
imp 1310 1312
imp 408 1313
+ 516 339
= 1315 8
+ 1272 868
= 1317 345
imp 1316 1318
imp 408 1319
all 1320
+ 529 354
= 1322 8
+ 1278 876
= 1324 213
imp 1323 1325
imp 420 1326
all 1327
all 1328
+ 365 1
+ 1330 96
= 1331 8
+ 55 1330
+ 1333 428
= 1334 213
imp 1332 1335
imp 420 1336
all 1337
all 1338
all 1339
spec 444 498 457
spec 1340 317 1341
spec 1329 54 1342
spec 1321 498 1343
spec 1314 0 1344
mp 408 1345 463
+ 569 410
= 1347 569
imp 504 1348
imp 408 1349
= 1347 345
imp 904 1351
imp 408 1352
all 1353
= 1347 213
imp 904 1355
imp 420 1356
all 1357
all 1358
+ 569 428
= 1360 213
imp 915 1361
imp 420 1362
all 1363
all 1364
all 1365
spec 444 1 457
spec 1366 1 1367
spec 1359 54 1368
spec 1354 1 1369
spec 1350 8 1370
mp 408 1371 463
mp 504 1372 566
mp 1308 1346 1373
= 11 1265
+ 310 506
= 21 1376
+ 1376 0
= 1072 1378
imp 933 1379
imp 1377 1380
= 184 8
= 1091 11
imp 933 1383
imp 1382 1384
all 1385
+ 206 20
= 1387 11
imp 183 1388
imp 207 1389
all 1390
all 1391
spec 190 11 237
spec 1392 1 1393
spec 1386 1265 1394
spec 1381 855 1395
= 21 0
+ 499 318
+ 510 330
= 1399 1267
imp 1310 1400
imp 323 1401
+ 520 343
= 1403 345
imp 1316 1404
imp 323 1405
all 1406
+ 533 358
= 1408 213
imp 1323 1409
imp 350 1410
all 1411
all 1412
+ 51 1330
+ 1414 370
= 1415 213
imp 1332 1416
imp 350 1417
all 1418
all 1419
all 1420
spec 386 498 399
spec 1421 317 1422
spec 1413 54 1423
spec 1407 498 1424
spec 1402 0 1425
mp 323 1426 405
mp 1308 1427 1373
= 20 644
+ 644 0
= 21 1430
imp 88 1431
imp 1429 1432
= 111 8
= 117 11
imp 183 1435
imp 1434 1436
all 1437
all 1438
spec 190 8 237
spec 1439 0 1440
spec 188 499 1441
spec 1433 318 1442
mp 598 1443 672
mp 467 1444 706
subst 1397 1398 1265 1428 1445
mp 1375 1396 1446
mp 931 1447 960
subst 1292 1306 1265 1374 1448
mp 1291 1305 1449
subst 1264 1266 312 1290 1450
spec 193 1079 237
subst 1261 1262 312 1451 1452
mp 1237 1260 1453
mp 931 1454 960
subst 1133 1204 312 1236 1455
subst 1133 312 1124 1203 1456
mp 1130 1131 1457
intro 1458
mp 1090 1128 1459
+ 494 0
= 1461 21
imp 1462 83
all 1463
imp 1464 83
+ 426 0
= 1466 184
imp 1467 83
all 1468
imp 1469 83
+ 184 8
= 1099 1471
imp 1472 83
all 1473
imp 1474 83
imp 92 1475
imp 1470 1476
+ 1145 0
= 1478 206
imp 1479 83
all 1480
imp 1481 83
+ 1147 0
+ 206 8
= 1483 1484
imp 1485 83
all 1486
imp 1487 83
imp 92 1488
imp 1482 1489
all 1490
+ 445 0
= 1492 96
imp 1493 83
all 1494
imp 1495 83
+ 445 20
+ 1497 0
= 1498 119
imp 1499 83
all 1500
imp 1501 83
imp 92 1502
imp 1496 1503
all 1504
all 1505
spec 128 493 237
spec 1506 11 1507
spec 1491 0 1508
spec 1477 1 1509
= 1466 119
imp 1511 83
all 1512
imp 1513 83
imp 105 1514
imp 1065 1515
= 192 111
imp 1517 83
all 1518
imp 1519 83
+ 111 8
= 1461 1521
imp 1522 83
all 1523
imp 1524 83
imp 92 1525
imp 1520 1526
all 1527
= 1461 119
imp 1529 83
all 1530
imp 1531 83
imp 92 1532
imp 1065 1533
all 1534
all 1535
spec 128 54 237
spec 1536 8 1537
spec 1528 8 1538
spec 1516 0 1539
mp 1061 1540 237
imp 183 105
spec 94 8 237
spec 1542 0 1543
subst 228 0 8 237 1027
mp 88 1544 1545
mp 92 1541 1546
mp 1465 1510 1547
mp 245 1548 237
mp 1086 1460 1549
mp 1078 1080 1550
intro 1551
mp 246 248 1552
intro 1553
intro 1554
gen 1555
gen 1556
spec 1071 8 1557
spec 1068 0 1558
mp 1061 1559 237
mp 228 1560 237
intro 1561
mp 227 237 237
mp 228 1562 1563
mp 236 237 1564
intro 1565
mp 232 1057 1566
intro 1567
dne 1568
intro 1569
imp 231 83
imp 229 1571
mp 231 237 237
intro 1573
intro 1574
mp 1572 237 1575
intro 1576
dne 1577
mp 231 1570 1578
intro 1579
mp 229 237 237
intro 1581
intro 1582
mp 1572 237 1583
intro 1584
dne 1585
mp 229 1580 1586
intro 1587
intro 1588
gen 1589
gen 1590
gen 1591
intro 1592
v n7
* 1594 8
+ 1595 203
* 202 8
+ 1597 111
+ 1596 1598
= 1599 0
* 204 0
+ 1601 206
+ 1594 202
* 1603 8
+ 203 111
+ 1604 1605
= 1606 0
+ 70 206
* 96 8
+ 1609 1605
+ 1609 0
= 1610 1611
refl 1608
law 1613
subst 1612 206 8 237 1614
+ 64 1605
= 1606 1616
refl 1602
law 1618
subst 1617 204 20 237 1619
subst 1607 1608 213 1615 1620
* 0 203
* 0 202
+ 96 111
+ 1623 1624
+ 1622 1625
= 0 1606
+ 1622 1623
+ 1628 1624
* 8 202
* 8 1594
+ 1630 1631
+ 1632 0
+ 1631 0
+ 1630 1634
= 1633 1635
* 20 1594
+ 1637 8
+ 1638 0
+ 1637 11
= 1639 1640
all 1641
spec 26 1622 237
spec 1642 1623 1643
spec 1636 1624 1644
+ 1628 206
+ 1632 1605
= 1647 1633
+ 203 0
+ 0 203
= 1649 1650
spec 18 111 237
spec 1651 96 1652
refl 1646
law 1654
subst 1648 206 1624 1653 1655
+ 0 1605
= 1606 1657
= 1604 0
+ 203 202
* 1660 0
+ 202 1594
* 1662 8
= 1663 0
+ 210 208
+ 1597 1595
= 1666 0
+ 1622 208
+ 1630 1595
+ 1630 0
= 1669 1670
* 1594 0
* 0 1594
= 1672 1673
spec 66 202 237
spec 1674 0 1675
refl 1668
law 1677
subst 1671 208 1623 1676 1678
+ 0 1595
= 1666 1680
= 208 1623
spec 66 203 237
spec 1682 0 1683
refl 1665
law 1685
subst 1681 210 1622 1684 1686
subst 1667 1668 1628 1679 1687
* 1662 0
+ 208 1672
= 1689 1690
+ 1594 8
* 1692 0
+ 1672 59
= 1693 1694
all 1695
spec 80 203 237
spec 1696 202 1697
spec 1691 0 1698
subst 1664 1665 1628 1688 1699
= 1604 64
+ 1594 0
+ 0 1594
= 1702 1703
spec 18 202 237
spec 1704 203 1705
refl 1601
law 1707
subst 1701 204 1660 1706 1708
subst 1659 1661 1628 1700 1709
subst 1658 1601 1628 1710 1619
subst 1607 1646 1629 1656 1711
subst 1607 1629 1626 1645 1712
subst 1627 1602 1626 1713 1619
+ 1623 111
+ 1622 96
+ 1715 1716
+ 1631 203
+ 1630 111
+ 1718 1719
= 1720 0
+ 1622 1624
+ 1623 1722
+ 1631 1670
= 1724 1635
v n8
* 20 1726
+ 1727 11
+ 1727 0
+ 8 1729
= 1728 1730
all 1731
spec 37 1623 237
spec 1732 1622 1733
spec 1725 1624 1734
+ 111 1716
+ 1623 1736
+ 203 1719
+ 1631 1738
= 1739 1634
= 1738 0
+ 1622 206
+ 1630 1605
= 1743 1670
refl 1742
law 1745
subst 1744 206 1624 1653 1746
+ 203 1670
+ 1630 1649
= 1748 1749
+ 202 11
+ 202 0
+ 8 1752
= 1751 1753
all 1754
spec 37 111 237
spec 1755 1622 1756
spec 1750 96 1757
subst 1741 1742 1722 1747 1758
refl 1737
law 1760
subst 1740 1736 1722 1759 1761
+ 1718 0
+ 1631 1649
= 1763 1764
+ 1727 8
+ 1766 0
= 1767 1728
all 1768
spec 26 1623 237
spec 1769 111 1770
spec 1765 1716 1771
subst 1721 1737 1723 1762 1772
subst 1721 1723 1626 1735 1773
+ 1715 211
+ 1718 1598
= 1776 1763
+ 0 111
= 1598 1778
refl 211
law 1780
subst 1779 210 1622 1684 1781
refl 1775
law 1783
subst 1777 211 1716 1782 1784
+ 0 1598
= 1599 1786
= 1596 1650
refl 209
law 1789
subst 1788 208 1623 1676 1790
refl 212
law 1792
subst 1787 209 1715 1791 1793
subst 1600 1775 1717 1785 1794
subst 1600 1717 1626 1774 1795
subst 1600 1626 1602 1714 1796
subst 1600 1602 213 1621 1797
intro 1798
intro 1799
gen 1800
gen 1801
gen 1802
gen 1803
gen 1804
gen 1805
gen 1806
mp 223 1593 1807
intro 1808
+ 338 8
= 0 1810
= 1810 0
spec 6 0 237
= 1810 16
spec 52 20 237
refl 196
law 1816
subst 1814 195 1 1815 1817
subst 1812 5 0 1813 1818
subst 1811 196 0 1819 1817
subst 183 0 196 1820 237
intro 1821
gen 1822
gen 1823
gen 1824
mp 201 1809 1825
intro 1826
+ 0 54
spec 18 0 237
spec 17 54 1829
+ 8 54
= 0 1831
= 1831 0
= 250 147
refl 301
law 1835
subst 1834 2 0 682 1836
addS 0 1
law 1838
subst 1833 301 147 1837 1839
refl 1828
law 1841
subst 1832 1828 147 1840 1842
subst 1018 1828 192 1830 1843
gen 1844
mp 194 1827 1845
intro 1846
= 206 0
+ 8 20
+ 20 96
= 1850 28
refl 1849
law 1852
subst 1851 20 0 237 1853
+ 0 96
= 206 1855
refl 184
law 1857
subst 1856 96 8 237 1858
subst 1848 1849 11 1854 1859
intro 1860
intro 1861
gen 1862
gen 1863
gen 1864
gen 1865
mp 191 1847 1866
intro 1867
imp 158 83
spec 175 8 247
mp 1869 1870 237
mp 166 237 1871
intro 1872
dne 1873
intro 1874
gen 1875
gen 1876
mp 181 1868 1877
intro 1878
imp 228 83
spec 169 0 237
spec 168 8 1881
imp 105 83
imp 1883 1050
spec 160 8 237
spec 1884 0 1885
mp 154 1886 237
mp 158 1882 1887
mp 92 237 1546
intro 1889
mp 1880 1888 1890
intro 1891
gen 1892
gen 1893
mp 177 1879 1894
intro 1895
spec 152 0 237
mp 146 1897 237
spec 987 0 237
+ 480 8
= 1900 0
= 0 96
= 0 117
refl 119
law 1904
subst 1903 119 20 237 1905
refl 20
law 1907
subst 1902 20 119 1906 1908
= 1900 112
refl 8
law 1911
subst 1066 8 147 237 1912
+ 54 1855
+ 96 147
+ 111 9
= 0 1916
= 1916 0
+ 96 192
+ 111 493
= 1920 0
+ 54 97
+ 54 1521
= 1923 192
= 112 1778
spec 18 96 237
spec 1925 0 1926
refl 1922
law 1928
subst 1924 97 1855 1927 1929
+ 111 192
+ 54 112
= 1931 1932
+ 203 11
+ 8 1649
= 1934 1935
all 1936
spec 37 96 237
spec 1937 54 1938
spec 1933 0 1939
subst 1921 1922 1914 1930 1940
= 1916 112
refl 1915
law 1943
subst 1942 147 192 1844 1944
subst 1918 1919 1914 1941 1945
subst 1917 1915 1914 1946 1944
+ 1145 8
= 1948 0
= 1478 1932
+ 54 11
= 1124 1951
all 1952
spec 26 54 237
spec 1953 96 1954
spec 1950 0 1955
subst 1949 1922 1914 1930 1956
= 1900 16
= 480 0
+ 96 54
spec 1925 54 1926
+ 111 54
= 0 1962
= 1962 0
+ 111 1
s 1965
= 1966 147
add0 96
law 1968
refl 288
law 1970
subst 1967 287 96 1969 1971
addS 96 1
law 1973
subst 1964 288 270 1972 1974
refl 1960
law 1976
subst 1963 1960 270 1975 1977
subst 1959 1960 426 1961 1978
refl 974
law 1980
subst 1958 270 426 1979 1981
subst 1901 1466 1914 1957 1982
subst 1901 1914 1915 1947 1983
subst 1910 147 8 1913 1984
subst 1901 119 20 1909 1985
mp 975 1899 1986
intro 1987
mp 989 237 1988
intro 1989
gen 1990
mp 150 1898 1991
intro 1992
dne 1993
mp 978 237 1994
intro 1995
= 96 97
subst 228 0 1 237 1027
= 0 287
add0 20
law 2000
refl 267
law 2002
subst 1999 267 20 2001 2003
subst 1997 1 0 1998 2004
subst 607 28 8 237 2005
mp 40 237 2006
intro 2007
dne 2008
mp 978 237 2009
intro 2010
mp 146 1996 2011
intro 2012
dne 2013
mp 978 237 2014
intro 2015
gen 2016
mp 91 237 2017
intro 2018
dne 2019
intro 2020
intro 2021
gen 2022
gen 2023
mp 170 1896 2024
intro 2025
= 11 130
imp 2027 83
all 2028
imp 2029 83
imp 178 2030
all 2031
imp 160 2032
all 2033
imp 86 83
imp 2035 245
all 2036
ind 160
spec 86 0 237
mp 86 237 2039
intro 2040
dne 2041
intro 2042
gen 2043
mp 2037 2038 2044
= 28 270
imp 2046 83
all 2047
imp 2048 83
= 11 480
imp 2050 83
all 2051
imp 2052 83
spec 137 0 237
spec 136 20 2054
= 112 8
imp 2056 83
all 2057
imp 2058 83
imp 2059 83
= 11 111
imp 2061 83
all 2062
imp 2063 83
imp 2060 2064
spec 2065 0 237
= 985 8
imp 2067 83
all 2068
imp 2069 83
= 985 9
imp 2071 83
all 2072
imp 2073 83
imp 2059 2074
spec 137 20 237
spec 2075 0 2076
mp 105 2077 237
subst 2070 147 8 1913 2078
mp 978 237 2079
intro 2080
mp 1883 2066 2081
mp 1050 2055 2082
subst 2053 147 8 1913 2083
mp 2049 237 2084
intro 2085
gen 2086
mp 150 1898 2087
intro 2088
dne 2089
mp 2030 237 2090
intro 2091
= 11 270
imp 2093 83
all 2094
imp 2095 83
spec 86 9 237
subst 2096 1 0 1998 2097
mp 2030 237 2098
intro 2099
mp 146 2092 2100
intro 2101
dne 2102
intro 2103
gen 2104
intro 2105
gen 2106
mp 2034 2045 2107
mp 161 2026 2108
intro 2109
= 147 1
imp 2111 83
= 9 147
imp 2113 83
all 2114
imp 2115 83
imp 2112 2116
imp 152 2117
all 2118
imp 952 83
= 1 147
imp 2121 83
all 2122
imp 2123 83
imp 2120 2124
ind 152
mp 952 237 958
intro 2127
dne 2128
intro 2129
mp 2125 2126 2130
= 147 147
spec 2114 0 237
refl 147
law 2134
mp 2132 2133 2135
intro 2136
intro 2137
intro 2138
gen 2139
mp 2119 2131 2140
mp 153 2110 2141
intro 2142
nz 0
law 2144
+ 8 147
= 2146 249
+ 0 9
= 2148 2
= 9 1
imp 2149 2150
+ 0 130
= 2152 16
= 130 8
imp 2153 2154
all 2155
spec 49 147 237
spec 2156 1 2157
spec 2151 8 2158
+ 20 9
= 2160 0
= 0 267
refl 249
law 2163
subst 2162 249 8 654 2164
subst 314 8 249 2165 237
+ 54 16
+ 54 21
= 2168 192
= 28 45
spec 18 8 237
spec 2170 0 2171
refl 1951
law 2173
subst 2169 11 16 2172 2174
+ 54 28
= 1461 2176
spec 1953 8 1954
spec 2177 0 2178
subst 1135 1951 2167 2175 2179
= 257 16
spec 2170 54 2171
+ 20 54
= 0 2183
= 2183 0
= 268 147
refl 250
law 2187
subst 2186 249 8 654 2188
addS 8 1
law 2190
subst 2185 250 9 2189 2191
refl 1831
law 2193
subst 2184 1831 9 2192 2194
subst 492 1831 493 2182 2195
subst 2181 9 493 2196 710
subst 314 1124 2167 2180 2197
subst 313 10 2167 2198 710
+ 8 192
+ 20 493
= 2201 0
+ 20 192
= 2203 2176
+ 96 11
+ 8 97
= 2205 2206
all 2207
spec 37 8 237
spec 2208 54 2209
spec 2204 0 2210
subst 2202 1951 2167 2175 2211
= 2160 28
refl 2146
law 2214
subst 2213 147 192 1844 2215
subst 2161 2200 2167 2212 2216
subst 2161 2167 10 2199 2217
subst 2161 10 249 2166 2218
mp 2147 2159 2219
mp 2111 2145 2220
mp 83 237 2221
intro 2222
gen 2223
mp 141 237 2224
intro 2225
dne 2226
intro 2227
gen 2228
mp 144 2143 2229
intro 2230
= 974 130
imp 2232 83
all 2233
imp 2234 83
spec 2233 0 237
+ 270 8
= 2237 147
= 0 119
refl 28
law 2240
subst 2239 28 8 237 2241
subst 1066 8 28 2242 1912
= 2237 0
+ 54 45
s 28
s 119
= 0 2247
= 2247 0
+ 45 54
+ 8 96
+ 2251 54
= 2252 0
+ 0 494
= 2200 1951
spec 37 0 237
spec 36 54 2256
spec 2255 20 2257
+ 0 2183
+ 8 1960
= 2260 11
= 97 1855
spec 18 20 237
spec 2262 54 2263
refl 2259
law 2265
subst 2261 2183 494 2264 2266
+ 2251 0
= 2268 2206
spec 26 0 237
spec 25 20 2270
spec 2269 54 2271
subst 2253 2259 2254 2267 2272
subst 2253 2254 2245 2258 2273
s 45
= 0 2252
+ 45 1
s 2277
+ 2251 1
s 2279
= 2280 147
add0 45
law 2282
refl 2278
law 2284
subst 2281 2277 45 2283 2285
addS 45 1
law 2287
subst 2253 2278 2275 2286 2288
refl 2250
law 2290
subst 2276 2250 2275 2289 2291
= 2247 147
spec 2262 0 2263
refl 2246
law 2295
subst 2293 28 45 2294 2296
subst 2249 2275 2250 2292 2297
subst 2249 2250 2245 2274 2298
subst 2248 2246 2245 2299 2296
+ 426 8
= 2301 0
+ 54 119
= 2303 192
refl 2176
law 2305
subst 2304 28 45 2294 2306
= 1466 1922
spec 1953 20 1954
spec 2308 0 2309
subst 2302 2176 2245 2307 2310
= 2237 16
= 270 0
= 0 1960
= 1960 0
= 288 147
refl 268
law 2317
subst 2316 267 20 2001 2318
addS 20 1
law 2320
subst 2315 268 130 2319 2321
refl 2183
law 2323
subst 2314 2183 130 2322 2324
subst 2313 2183 494 2264 2325
refl 131
law 2327
subst 2312 130 494 2326 2328
subst 2244 1461 2245 2311 2329
subst 2244 2245 2246 2300 2330
subst 2238 28 8 2243 2331
mp 132 2236 2332
intro 2333
mp 2235 237 2334
intro 2335
gen 2336
mp 91 237 2337
intro 2338
dne 2339
intro 2340
gen 2341
gen 2342
mp 138 2231 2343
intro 2344
+ 203 96
+ 2346 0
= 2347 117
imp 2348 83
all 2349
imp 2350 83
+ 202 111
+ 2352 0
= 2353 2346
imp 2354 83
all 2355
imp 2356 83
+ 2346 11
= 2358 117
spec 2355 11 237
+ 2352 21
= 2361 1855
+ 203 8
= 0 203
+ 202 20
= 0 2365
refl 2363
law 2367
subst 2366 2363 111 237 2368
refl 111
law 2370
subst 2364 111 2363 2369 2371
+ 2365 0
= 2361 2373
= 0 1521
refl 97
law 2376
subst 2375 97 20 237 2377
subst 1902 20 97 2378 1908
= 2361 0
+ 96 203
+ 8 2381
+ 0 2382
+ 2363 97
+ 2365 1521
= 0 2385
= 2385 0
+ 8 203
+ 2388 1855
+ 20 202
+ 8 111
+ 2390 2391
= 2392 0
+ 0 2381
+ 8 2394
spec 2208 0 2209
spec 35 2381 2396
+ 203 1855
+ 8 2398
+ 202 2391
+ 20 2400
= 2401 28
= 2400 0
+ 0 2346
+ 8 2352
= 2405 11
+ 0 202
= 1752 2407
spec 18 203 237
spec 2408 96 2409
refl 2404
law 2411
subst 2406 2346 2381 2410 2412
+ 1594 11
+ 8 1702
= 2414 2415
all 2416
spec 37 203 237
spec 2417 0 2418
spec 1754 96 2419
subst 2403 2404 2394 2413 2420
refl 2399
law 2422
subst 2402 2398 2394 2421 2423
+ 2390 0
+ 20 1752
= 2425 2426
+ 119 0
= 2428 2205
all 2429
spec 26 8 237
spec 2430 203 2431
spec 2427 1855 2432
subst 2393 2399 2395 2424 2433
subst 2393 2395 2383 2397 2434
+ 2388 97
+ 2390 1521
= 2437 2425
refl 2436
law 2439
subst 2438 97 1855 1927 2440
+ 0 1521
= 2385 2442
spec 2408 8 2409
refl 2384
law 2445
subst 2443 2363 2388 2444 2446
subst 2387 2436 2389 2441 2447
subst 2387 2389 2383 2435 2448
subst 2386 2384 2383 2449 2446
+ 2381 16
+ 111 202
+ 2452 1849
= 2453 0
+ 0 2388
+ 96 2455
+ 8 2390
+ 111 2457
= 2458 0
+ 96 2388
+ 0 2460
+ 111 2390
+ 8 2462
= 2463 11
+ 111 28
+ 20 112
= 2465 2466
spec 1937 8 1938
spec 2467 203 2468
refl 2461
law 2470
subst 2464 2460 2382 2469 2471
+ 111 11
+ 8 112
= 2473 2474
spec 1937 0 1938
spec 2475 2388 2476
subst 2459 2461 2383 2472 2477
+ 203 16
+ 96 2479
+ 202 1849
+ 111 2481
= 2482 112
= 2481 0
+ 0 2363
+ 8 2365
= 2486 11
refl 2485
law 2488
subst 2487 2363 2388 2444 2489
spec 1754 8 2419
subst 2484 2485 2455 2490 2491
refl 2480
law 2493
subst 2483 2479 2455 2492 2494
+ 2452 0
+ 111 1752
= 2496 2497
+ 2363 0
= 2499 1934
all 2500
spec 26 96 237
spec 2501 203 2502
spec 2498 16 2503
subst 2454 2480 2456 2495 2504
subst 2454 2456 2383 2478 2505
+ 2381 11
+ 2452 21
= 2508 2496
refl 2507
law 2510
subst 2509 11 16 2172 2511
+ 0 21
= 2361 2513
refl 2358
law 2515
subst 2514 2346 2381 2410 2516
subst 2380 2507 2451 2512 2517
subst 2380 2451 2383 2506 2518
subst 2380 2383 2384 2450 2519
subst 2374 97 20 2379 2520
subst 2362 2363 111 2372 2521
mp 2359 2360 2522
intro 2523
mp 2357 237 2524
intro 2525
gen 2526
mp 100 237 2527
intro 2528
dne 2529
mp 2351 237 2530
intro 2531
gen 2532
mp 115 237 2533
intro 2534
dne 2535
intro 2536
intro 2537
gen 2538
gen 2539
gen 2540
gen 2541
mp 129 2345 2542
intro 2543
= 112 20
imp 2545 83
all 2546
imp 2547 83
= 1649 96
imp 2549 83
all 2550
imp 2551 83
= 2473 20
spec 2550 11 237
+ 203 21
= 2555 0
= 2555 16
= 0 111
+ 203 20
= 0 2559
refl 1521
law 2561
subst 2560 1521 96 237 2562
refl 96
law 2564
subst 2558 96 1521 2563 2565
+ 0 2391
+ 1521 0
+ 2559 8
= 0 2569
= 2569 0
+ 2391 0
+ 20 203
+ 2573 8
= 2574 0
+ 8 1778
spec 35 111 2396
+ 20 2363
= 2578 28
spec 1651 0 1652
refl 2474
law 2581
subst 2579 112 1778 2580 2582
+ 2573 0
+ 20 1649
= 2584 2585
spec 2430 111 2431
spec 2586 0 2587
subst 2575 2474 2576 2583 2588
subst 2575 2576 2567 2577 2589
= 2569 16
spec 1651 8 1652
refl 2568
law 2593
subst 2591 1521 2391 2592 2594
subst 2571 2572 2567 2590 2595
subst 2570 2568 2567 2596 2594
+ 111 16
+ 203 1849
= 2599 0
+ 8 2559
= 2601 11
refl 2442
law 2603
subst 2602 1521 2391 2592 2604
spec 1755 0 1756
spec 1936 8 2606
subst 2600 2442 2567 2605 2607
= 2555 1649
refl 2473
law 2610
subst 2609 11 16 2172 2611
subst 2556 2598 2567 2608 2612
subst 2556 2567 2568 2597 2613
subst 2557 1521 96 2566 2614
subst 2556 97 20 2379 2615
mp 2553 2554 2616
intro 2617
mp 2552 237 2618
intro 2619
gen 2620
mp 100 237 2621
intro 2622
dne 2623
mp 2548 237 2624
intro 2625
gen 2626
mp 100 237 2627
intro 2628
dne 2629
intro 2630
intro 2631
gen 2632
gen 2633
gen 2634
mp 110 2544 2635
intro 2636
spec 90 1 237
subst 845 8 0 237 654
mp 841 2638 2639
intro 2640
intro 2641
gen 2642
gen 2643
mp 95 2637 2644
intro 2645
spec 84 0 237
mp 6 2647 1813
intro 2648
gen 2649
mp 87 2646 2650
intro 2651
* 184 8
= 2653 0
* 0 21
* 8 184
= 2656 0
* 0 20
+ 2658 64
* 8 96
* 8 20
+ 2660 2661
= 2662 0
+ 70 64
+ 1609 2661
= 2665 1611
spec 66 0 237
spec 65 8 2667
refl 2664
law 2669
subst 2666 64 59 2668 2670
+ 0 2661
= 2662 2672
spec 65 20 2667
refl 2659
law 2675
subst 2673 2658 70 2674 2676
subst 2663 2664 77 2671 2677
* 8 97
+ 2660 59
= 2679 2680
spec 74 0 237
spec 73 20 2682
spec 2681 8 2683
subst 2657 2659 77 2678 2684
* 184 0
* 0 184
= 2686 2687
spec 66 21 237
spec 2688 0 2689
subst 2654 2655 77 2685 2690
gen 2691
gen 2692
gen 2693
mp 81 2652 2694
intro 2695
* 20 2146
* 20 147
+ 69 2698
= 2697 2699
imp 72 2700
all 2701
* 8 2
* 8 1
+ 59 2704
= 2703 2705
ind 72
* 20 249
= 2708 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2712 2713
* 20 1
= 0 2715
mul0 8
law 2717
refl 2704
law 2719
subst 2716 2704 1 2718 2720
refl 2711
law 2722
subst 2714 1 2704 2721 2723
= 0 2712
add0 59
law 2726
subst 2725 2711 59 2727 2723
subst 2710 2711 2705 2724 2728
= 2708 70
refl 2703
law 2731
subst 2730 2 0 682 2732
subst 2709 59 2705 2729 2733
mp 2706 2707 2734
* 96 2160
= 2736 0
* 20 12
s 21
* 96 2739
= 2740 0
+ 68 20
* 96 21
+ 2743 96
= 2744 0
+ 71 20
* 96 20
+ 2747 1609
+ 2748 96
= 2749 0
+ 70 20
+ 69 2751
+ 1609 96
+ 2747 2753
+ 2747 0
= 2754 2755
* 96 9
= 0 2757
mulS 20 0
law 2759
refl 2698
law 2761
subst 2758 2698 2751 2760 2762
refl 2752
law 2764
subst 2756 2751 2698 2763 2765
+ 2748 0
+ 2747 1611
= 2767 2768
* 111 96
+ 2770 8
+ 2771 0
+ 2770 11
= 2772 2773
all 2774
spec 26 69 237
spec 2775 70 2776
spec 2769 20 2777
subst 2750 2752 2699 2766 2778
= 2744 1855
refl 2742
law 2781
subst 2780 68 71 237 2782
subst 2745 2746 2699 2779 2783
mulS 20 11
law 2785
subst 2741 2742 2699 2784 2786
* 96 0
= 2736 2788
addS 8 0
law 2790
refl 2697
law 2792
subst 2789 2146 12 2791 2793
subst 2737 2738 2699 2787 2794
intro 2795
gen 2796
mp 2702 2735 2797
gen 2798
gen 2799
mp 75 2696 2800
intro 2801
* 8 147
* 147 8
= 2803 2804
imp 65 2805
all 2806
* 0 1
= 2808 51
ind 65
= 2704 0
= 0 316
refl 51
law 2813
subst 2812 51 1 666 2814
mul0 0
law 2816
subst 2811 1 51 2815 2817
mp 2809 2810 2818
* 20 9
= 2820 0
+ 59 8
+ 69 20
= 2823 0
+ 64 8
* 9 20
= 0 2826
spec 62 0 237
spec 61 8 2828
refl 2804
law 2830
subst 2827 2804 2825 2829 2831
= 2823 45
refl 2822
law 2834
subst 2833 59 64 237 2835
subst 2824 2825 2804 2832 2836
mulS 8 0
law 2838
subst 2821 2822 2804 2837 2839
intro 2840
gen 2841
mp 2807 2819 2842
gen 2843
mp 67 2802 2844
intro 2845
* 9 147
+ 2803 147
= 2847 2848
imp 61 2849
all 2850
* 147 1
+ 2808 1
= 2852 2853
ind 61
* 9 1
= 2856 0
+ 2704 1
= 0 2858
add0 2808
law 2860
refl 2853
law 2862
subst 2859 2853 2808 2861 2863
= 0 2704
refl 2808
law 2866
subst 2865 2808 1 2817 2867
subst 933 2808 2853 2864 2868
mul0 147
law 2870
subst 2857 1 2853 2869 2871
mp 2854 2855 2872
* 130 9
= 2874 0
+ 58 9
* 130 8
+ 2877 130
= 2878 0
+ 60 9
+ 69 8
+ 2881 130
= 2882 0
+ 60 8
s 2884
+ 2881 20
s 2886
= 2887 0
+ 2822 0
s 2889
+ 2823 8
s 2891
= 2892 0
+ 2822 147
+ 2823 9
= 2895 2148
= 0 2820
refl 2803
law 2898
subst 2897 2803 2822 2839 2899
refl 2894
law 2901
subst 2896 2822 2803 2900 2902
= 0 2895
addS 2822 0
law 2905
subst 2904 2894 2890 2906 2902
subst 2893 2894 2848 2903 2907
= 2887 147
+ 2881 0
+ 2713 8
= 2910 2911
+ 2747 8
+ 2913 0
+ 2755 8
= 2914 2915
all 2916
spec 32 59 237
spec 2917 0 2918
spec 2912 8 2919
refl 2885
law 2921
subst 2909 2884 2889 2920 2922
subst 2888 2890 2848 2908 2923
addS 60 8
law 2925
subst 2883 2885 2848 2924 2926
= 2878 2152
refl 2876
law 2929
subst 2928 58 60 237 2930
subst 2879 2880 2848 2927 2931
mulS 9 0
law 2933
subst 2875 2876 2848 2932 2934
intro 2935
gen 2936
mp 2851 2873 2937
gen 2938
mp 63 2846 2939
intro 2940
* 54 147
= 2942 147
imp 56 2943
all 2944
* 54 1
= 2946 1
ind 56
mul0 54
law 2949
mp 2947 2948 2950
* 54 9
= 2952 0
= 311 0
s 569
s 498
= 2956 0
s 55
s 310
= 2959 147
refl 2958
law 2961
subst 2960 55 0 237 2962
= 2956 147
add0 55
law 2965
refl 2955
law 2967
subst 2964 569 55 2966 2968
subst 2957 2958 147 2963 2969
addS 55 1
law 2971
subst 2954 2955 147 2970 2972
mulS 54 0
law 2974
subst 2953 409 147 2973 2975
intro 2976
gen 2977
mp 2945 2951 2978
mp 57 2941 2979
intro 2980
* 1 147
= 2982 1
imp 52 2983
all 2984
* 1 1
= 2986 1
ind 52
mul0 1
law 2989
mp 2987 2988 2990
* 1 9
= 2992 0
= 317 0
add0 51
law 2995
subst 2994 51 1 237 2996
mulS 1 0
law 2998
subst 2993 410 1 2997 2999
intro 3000
gen 3001
mp 2985 2991 3002
mp 53 2981 3003
intro 3004
= 97 28
= 96 20
imp 3006 3007
= 112 11
imp 3009 1434
all 3010
spec 43 20 237
spec 3011 8 3012
spec 3008 0 3013
= 119 0
= 2251 0
spec 17 8 1829
subst 3016 16 11 3017 237
subst 3015 45 11 3018 2294
mp 39 3014 3019
intro 3020
gen 3021
gen 3022
gen 3023
mp 50 3005 3024
intro 3025
+ 20 147
= 3027 2146
imp 3028 40
imp 41 3029
all 3030
= 249 2
imp 3032 88
ind 41
subst 845 2 0 682 237
subst 183 249 0 3035 2165
intro 3036
mp 3033 3034 3037
= 2246 12
inj 28 11
law 3040
+ 96 9
= 3042 0
subst 3043 2146 12 2791 237
= 0 3042
addS 20 0
law 3046
refl 3027
law 3048
subst 3045 3027 2246 3047 3049
subst 2249 3027 12 3044 3050
mp 3039 3041 3051
mp 39 237 3052
intro 3053
intro 3054
gen 3055
mp 3031 3038 3056
gen 3057
gen 3058
mp 44 3026 3059
intro 3060
+ 96 21
= 3062 0
= 1471 0
+ 1849 0
+ 1850 0
+ 20 97
= 3066 3067
spec 2430 20 2431
spec 3068 0 3069
= 1471 16
spec 2262 8 2263
refl 22
law 3073
subst 3071 21 1849 3072 3074
subst 3064 3065 34 3070 3075
= 0 1471
+ 184 0
+ 96 28
= 3078 3079
= 2568 2473
all 3081
spec 26 20 237
spec 3082 8 3083
spec 3080 0 3084
subst 3077 22 23 3085 3074
subst 3063 22 34 3076 3086
gen 3087
gen 3088
gen 3089
mp 38 3061 3090
intro 3091
+ 20 16
+ 119 20
= 0 3094
spec 3082 0 3083
spec 2429 8 3096
refl 29
law 3098
subst 3095 29 3093 3097 3099
= 3062 97
refl 23
law 3102
subst 3101 11 16 2172 3103
subst 3063 3093 29 3100 3104
subst 3064 23 29 3105 3085
gen 3106
gen 3107
gen 3108
mp 33 3092 3109
intro 3110
+ 21 147
+ 20 2146
= 3112 3113
imp 24 3114
all 3115
+ 8 2
= 1079 3117
ind 24
= 21 28
= 0 249
refl 2
law 3122
subst 3121 2 0 682 3123
refl 11
law 3125
subst 3120 0 2 3124 3126
add0 11
law 3128
subst 1292 11 3117 3127 3129
mp 3118 3119 3130
+ 184 9
= 3132 0
s 22
s 1471
= 3135 0
s 23
s 3062
= 3138 0
+ 20 12
+ 96 2739
= 3141 97
= 0 2160
subst 3143 2146 12 2791 2215
refl 3140
law 3145
subst 3142 12 2146 3144 3146
= 0 3141
addS 20 11
law 3149
subst 3148 3140 3137 3150 3146
subst 3139 3140 3113 3147 3151
= 3135 147
refl 3134
law 3154
subst 3153 22 23 237 3155
subst 3136 3137 3113 3152 3156
addS 21 0
law 3158
subst 3133 3134 3113 3157 3159
intro 3160
gen 3161
mp 3116 3131 3162
gen 3163
gen 3164
mp 27 3111 3165
intro 3166
+ 147 8
= 2146 3168
imp 17 3169
all 3170
= 2 5
ind 17
= 0 647
refl 5
law 3175
subst 3174 5 0 1813 3176
subst 841 0 5 3177 682
mp 3172 3173 3178
= 2739 0
s 16
+ 9 20
= 0 3182
spec 14 0 237
spec 13 8 3184
refl 3168
law 3186
subst 3183 3168 3181 3185 3187
= 2739 147
refl 12
law 3190
subst 3189 11 16 237 3191
subst 3180 3181 3168 3188 3192
subst 2161 12 3168 3193 2791
intro 3194
gen 3195
mp 3171 3179 3196
gen 3197
mp 19 3167 3198
intro 3199
+ 9 147
s 2146
= 3201 3202
imp 13 3203
all 3204
+ 147 1
= 3206 301
ind 13
+ 9 1
= 3209 0
subst 2113 0 2 3124 2135
add0 147
law 3212
subst 3210 147 301 3211 3213
mp 3207 3208 3214
+ 130 9
= 3216 0
s 10
s 257
= 3219 0
s 12
s 2739
= 3222 147
refl 3221
law 3224
subst 3223 12 2146 3144 3225
= 3219 147
refl 3218
law 3228
subst 3227 10 12 237 3229
subst 3220 3221 3202 3226 3230
addS 9 0
law 3232
subst 3217 3218 3202 3231 3233
intro 3234
gen 3235
mp 3205 3215 3236
gen 3237
mp 15 3200 3238
intro 3239
+ 1 147
= 3241 147
imp 6 3242
all 3243
ind 6
mp 504 3245 688
+ 1 9
= 3247 0
s 5
s 647
= 3250 147
refl 3249
law 3252
subst 3251 5 0 237 3253
addS 1 0
law 3255
subst 3248 3249 147 3254 3256
intro 3257
gen 3258
mp 3244 3246 3259
mp 7 3240 3260
intro 3261
gen 682
mp 4 3262 3263"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = n1)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = (Nat.succ n1)))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2))))))) :=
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
