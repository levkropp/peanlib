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
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
= 12 0
imp 13 6
all 14
imp 15 6
s 4
+ 17 2
= 18 0
imp 19 6
all 20
imp 21 6
= 3 10
imp 23 6
all 24
imp 25 6
imp 26 6
imp 22 27
all 28
imp 29 6
imp 16 30
imp 31 6
v n4
= 3 33
imp 34 6
all 35
imp 36 6
imp 37 28
all 38
imp 39 6
imp 16 40
imp 41 6
imp 32 42
imp 42 32
imp 44 6
imp 43 45
imp 46 6
imp 9 47
all 48
all 49
all 50"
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
= 96 8
= 20 0
+ 96 20
= 180 11
imp 179 181
imp 178 182
all 183
all 184
all 185
all 186
+ 54 0
= 147 188
all 189
* 1 20
+ 191 0
= 8 192
imp 88 193
all 194
all 195
all 196
v n6
v n5
+ 198 199
= 200 20
+ 111 96
= 202 8
* 198 0
+ 204 111
* 199 0
+ 206 96
+ 205 207
+ 70 8
= 208 209
imp 203 210
imp 201 211
all 212
all 213
all 214
all 215
all 216
all 217
all 218
= 10 111
imp 220 83
all 221
imp 222 83
s 96
+ 224 0
= 225 8
imp 226 83
all 227
imp 228 83
imp 174 83
imp 229 230
imp 223 231
all 232
imp 233 83
imp 166 234
imp 235 83
all 231
imp 237 83
imp 166 238
imp 239 83
imp 236 240
imp 240 236
hyp
mp 166 243 243
intro 244
intro 245
mp 239 243 246
intro 247
dne 248
mp 166 243 249
s 111
+ 251 0
= 252 8
imp 253 83
all 254
imp 255 83
= 10 96
imp 257 83
all 258
imp 259 83
imp 260 83
imp 256 261
= 225 20
imp 263 83
all 264
imp 265 83
all 262
imp 267 83
imp 266 268
mp 267 243 243
intro 270
intro 271
mp 269 243 272
intro 273
dne 274
spec 262 0 275
mp 229 276 243
mp 174 277 243
intro 278
intro 279
intro 280
gen 281
mp 233 250 282
intro 283
intro 284
mp 242 243 285
mp 235 243 246
intro 287
dne 288
mp 166 243 289
= 10 199
imp 291 83
all 292
imp 293 83
imp 294 262
all 295
imp 296 83
imp 266 297
mp 296 243 243
intro 299
intro 300
mp 298 243 301
intro 302
dne 303
spec 295 0 304
= 112 8
imp 306 83
all 307
imp 308 83
imp 309 83
+ 199 0
= 311 8
imp 312 83
all 313
imp 314 83
imp 315 83
imp 316 294
spec 176 96 243
spec 317 0 318
+ 117 8
s 320
+ 321 0
= 322 320
imp 323 83
all 324
imp 325 83
+ 119 0
spec 143 327 243
+ 130 9
+ 329 111
+ 330 0
= 331 320
imp 332 83
all 333
imp 334 83
= 322 330
imp 336 83
all 337
imp 338 83
+ 199 96
+ 340 20
s 341
+ 342 0
+ 224 130
+ 344 199
= 343 345
imp 346 83
all 347
imp 348 83
+ 345 0
= 350 8
imp 351 83
all 352
imp 353 83
= 343 8
imp 355 83
all 356
imp 357 83
imp 354 358
imp 349 359
+ 198 111
+ 361 96
s 362
+ 363 0
= 364 20
imp 365 83
all 366
imp 367 83
= 364 8
imp 369 83
all 370
imp 371 83
imp 92 372
imp 368 373
all 374
+ 9 147
+ 376 96
s 327
spec 109 378 243
spec 375 377 379
spec 360 327 380
+ 378 54
= 382 377
spec 337 54 243
+ 321 54
= 385 0
* 54 8
* 54 96
s 54
+ 388 389
+ 191 390
+ 387 391
+ 55 392
= 0 330
= 330 0
* 1 96
+ 396 389
+ 191 397
+ 387 398
+ 55 399
* 1 8
+ 388 1
+ 191 402
+ 401 403
+ 51 404
+ 400 405
+ 399 404
= 407 392
+ 54 1
= 409 54
* 54 20
* 1 111
+ 412 389
+ 396 413
+ 411 414
* 54 111
+ 416 1
+ 396 417
+ 191 418
+ 415 419
+ 416 389
+ 396 421
+ 411 422
= 420 423
+ 55 415
+ 51 419
+ 425 426
+ 55 423
= 427 428
imp 424 429
imp 410 430
* 1 199
+ 432 389
+ 412 433
+ 388 434
* 54 199
+ 436 1
+ 412 437
+ 396 438
+ 435 439
= 440 8
+ 55 435
+ 51 439
+ 442 443
+ 55 8
= 444 445
imp 441 446
imp 410 447
all 448
= 409 20
* 1 198
+ 451 389
+ 432 452
+ 416 453
* 54 198
+ 455 1
+ 432 456
+ 412 457
+ 454 458
= 459 8
+ 55 454
+ 51 458
+ 461 462
= 463 209
imp 460 464
imp 450 465
all 466
all 467
v n7
* 1 469
+ 470 389
+ 451 471
+ 436 472
+ 473 96
= 474 8
+ 55 473
+ 51 96
+ 476 477
= 478 209
imp 475 479
imp 450 480
all 481
all 482
all 483
+ 55 111
+ 485 477
= 486 209
imp 203 487
imp 450 488
all 489
all 490
all 491
all 492
+ 54 199
= 494 20
+ 485 207
= 496 209
imp 203 497
imp 495 498
all 499
all 500
all 501
all 502
all 503
spec 218 54 243
spec 504 1 505
spec 493 399 506
spec 484 404 507
spec 468 54 508
spec 449 392 509
spec 431 0 510
spec 3 54 243
mp 410 511 512
+ 398 403
= 514 391
+ 414 418
= 516 422
+ 55 414
+ 51 418
+ 518 519
+ 55 422
= 520 521
imp 517 522
imp 410 523
+ 434 438
= 525 8
+ 55 434
+ 51 438
+ 527 528
= 529 445
imp 526 530
imp 410 531
all 532
+ 453 457
= 534 8
+ 55 453
+ 51 457
+ 536 537
= 538 209
imp 535 539
imp 450 540
all 541
all 542
+ 472 96
= 544 8
+ 55 472
+ 546 477
= 547 209
imp 545 548
imp 450 549
all 550
all 551
all 552
spec 493 398 506
spec 553 403 554
spec 543 54 555
spec 533 391 556
spec 524 8 557
mp 410 558 512
+ 397 402
= 560 390
+ 1 1
= 562 1
+ 413 417
= 564 421
+ 51 413
+ 51 417
+ 566 567
+ 51 421
= 568 569
imp 565 570
imp 563 571
+ 433 437
= 573 8
+ 51 433
+ 51 437
+ 575 576
+ 51 8
= 577 578
imp 574 579
imp 563 580
all 581
= 562 20
+ 452 456
= 584 8
+ 51 452
+ 51 456
+ 586 587
= 588 209
imp 585 589
imp 583 590
all 591
all 592
+ 471 96
= 594 8
+ 51 471
+ 596 477
= 597 209
imp 595 598
imp 583 599
all 600
all 601
all 602
+ 51 111
+ 604 477
= 605 209
imp 203 606
imp 583 607
all 608
all 609
all 610
all 611
+ 1 199
= 613 20
+ 604 207
= 615 209
imp 203 616
imp 614 617
all 618
all 619
all 620
all 621
all 622
spec 218 1 243
spec 623 1 624
spec 612 397 625
spec 603 402 626
spec 593 1 627
spec 582 390 628
spec 572 20 629
spec 3 1 243
mp 563 630 631
+ 389 1
= 633 389
+ 1 54
= 635 54
+ 51 389
+ 55 1
+ 637 638
+ 55 389
= 639 640
imp 634 641
imp 636 642
= 633 8
= 639 445
imp 644 645
imp 636 646
all 647
= 635 20
= 639 209
imp 644 650
imp 649 651
all 652
all 653
+ 389 96
= 655 8
+ 55 96
+ 637 657
= 658 209
imp 656 659
imp 649 660
all 661
all 662
all 663
+ 604 657
= 665 209
imp 203 666
imp 649 667
all 668
all 669
all 670
all 671
spec 623 54 624
spec 672 389 673
spec 664 1 674
spec 654 54 675
spec 648 389 676
spec 643 96 677
spec 6 54 243
mp 636 678 679
spec 3 389 243
mp 634 680 681
mp 561 632 682
mp 515 559 683
mp 408 513 684
= 96 405
= 376 400
+ 387 415
= 329 688
= 111 0
+ 688 0
= 330 691
imp 690 692
imp 689 693
= 344 8
= 199 0
= 345 11
imp 696 697
imp 695 698
all 699
+ 251 224
= 701 8
+ 701 20
= 703 11
imp 179 704
imp 702 705
all 706
all 707
spec 186 376 243
spec 708 96 709
spec 700 400 710
spec 694 405 711
= 329 0
+ 396 54
+ 191 714
+ 387 715
+ 51 716
+ 401 715
+ 55 718
+ 717 719
+ 716 718
= 721 399
+ 412 54
+ 396 723
+ 411 724
+ 191 724
+ 725 726
= 727 415
+ 51 725
+ 55 726
+ 729 730
= 731 425
imp 728 732
imp 636 733
+ 432 54
+ 412 735
+ 388 736
+ 396 736
+ 737 738
= 739 8
+ 51 737
+ 55 738
+ 741 742
= 743 445
imp 740 744
imp 636 745
all 746
+ 451 54
+ 432 748
+ 416 749
+ 412 749
+ 750 751
= 752 8
+ 51 750
+ 55 751
+ 754 755
= 756 209
imp 753 757
imp 649 758
all 759
all 760
+ 470 54
+ 451 762
+ 436 763
+ 764 96
= 765 8
+ 51 764
+ 767 657
= 768 209
imp 766 769
imp 649 770
all 771
all 772
all 773
spec 672 716 673
spec 774 718 775
spec 761 54 776
spec 747 399 777
spec 734 0 778
mp 636 779 679
+ 715 715
= 781 398
+ 724 724
= 783 414
+ 55 724
+ 51 724
+ 785 786
= 787 518
imp 784 788
imp 410 789
+ 736 736
= 791 8
+ 55 736
+ 51 736
+ 793 794
= 795 445
imp 792 796
imp 410 797
all 798
+ 749 749
= 800 8
+ 55 749
+ 51 749
+ 802 803
= 804 209
imp 801 805
imp 450 806
all 807
all 808
+ 763 96
= 810 8
+ 55 763
+ 812 477
= 813 209
imp 811 814
imp 450 815
all 816
all 817
all 818
spec 493 715 506
spec 819 715 820
spec 809 54 821
spec 799 398 822
spec 790 8 823
mp 410 824 512
+ 714 714
= 826 397
+ 723 723
= 828 413
+ 51 723
+ 830 830
= 831 566
imp 829 832
imp 563 833
+ 735 735
= 835 8
+ 51 735
+ 837 837
= 838 578
imp 836 839
imp 563 840
all 841
+ 748 748
= 843 8
+ 51 748
+ 845 845
= 846 209
imp 844 847
imp 583 848
all 849
all 850
+ 762 96
= 852 8
+ 51 762
+ 854 477
= 855 209
imp 853 856
imp 583 857
all 858
all 859
all 860
spec 612 714 625
spec 861 714 862
spec 851 1 863
spec 842 397 864
spec 834 20 865
mp 563 866 631
+ 54 54
= 868 389
+ 51 54
+ 870 870
= 871 637
imp 869 872
imp 563 873
= 868 8
= 871 578
imp 875 876
imp 563 877
all 878
= 871 209
imp 875 880
imp 583 881
all 882
all 883
+ 54 96
= 885 8
+ 870 477
= 887 209
imp 886 888
imp 583 889
all 890
all 891
all 892
spec 612 54 625
spec 893 54 894
spec 884 1 895
spec 879 389 896
spec 874 96 897
mp 563 898 631
= 868 0
s 409
= 901 147
refl 901
law 903
subst 902 409 54 512 904
addS 54 1
law 906
subst 900 901 389 905 907
mp 869 899 908
mp 827 867 909
mp 782 825 910
mp 722 780 911
= 147 719
= 9 717
+ 401 725
= 130 915
= 9 0
+ 915 0
= 329 918
imp 917 919
imp 916 920
= 224 8
= 130 0
= 344 11
imp 923 924
imp 922 925
all 926
= 251 8
+ 251 20
= 929 11
imp 179 930
imp 928 931
all 932
all 933
spec 186 9 243
spec 934 147 935
spec 927 717 936
spec 921 719 937
+ 54 8
+ 54 20
= 940 0
+ 51 718
+ 396 1
+ 191 943
+ 387 944
+ 51 945
+ 942 946
+ 718 945
= 948 716
+ 412 1
+ 396 950
+ 411 951
+ 726 952
= 953 725
+ 51 726
+ 51 952
+ 955 956
= 957 729
imp 954 958
imp 563 959
+ 432 1
+ 412 961
+ 388 962
+ 738 963
= 964 8
+ 51 738
+ 51 963
+ 966 967
= 968 578
imp 965 969
imp 563 970
all 971
+ 451 1
+ 432 973
+ 416 974
+ 751 975
= 976 8
+ 51 751
+ 51 975
+ 978 979
= 980 209
imp 977 981
imp 583 982
all 983
all 984
+ 432 763
+ 986 96
= 987 8
+ 51 986
+ 989 477
= 990 209
imp 988 991
imp 583 992
all 993
all 994
all 995
spec 612 718 625
spec 996 945 997
spec 985 1 998
spec 972 716 999
spec 960 0 1000
mp 563 1001 631
+ 715 944
= 1003 715
+ 724 951
= 1005 724
+ 55 951
+ 786 1007
= 1008 785
imp 1006 1009
imp 636 1010
+ 736 962
= 1012 8
+ 55 962
+ 794 1014
= 1015 445
imp 1013 1016
imp 636 1017
all 1018
+ 749 974
= 1020 8
+ 55 974
+ 803 1022
= 1023 209
imp 1021 1024
imp 649 1025
all 1026
all 1027
+ 51 763
+ 1029 657
= 1030 209
imp 811 1031
imp 649 1032
all 1033
all 1034
all 1035
spec 672 715 673
spec 1036 944 1037
spec 1028 54 1038
spec 1019 715 1039
spec 1011 8 1040
mp 636 1041 679
+ 714 943
= 1043 714
+ 723 950
= 1045 723
+ 51 950
+ 830 1047
= 1048 830
imp 1046 1049
imp 563 1050
+ 735 961
= 1052 8
+ 51 961
+ 837 1054
= 1055 578
imp 1053 1056
imp 563 1057
all 1058
+ 748 973
= 1060 8
+ 51 973
+ 845 1062
= 1063 209
imp 1061 1064
imp 583 1065
all 1066
all 1067
spec 861 943 862
spec 1068 1 1069
spec 1059 714 1070
spec 1051 20 1071
mp 563 1072 631
+ 51 1
+ 870 1074
= 1075 870
imp 410 1076
imp 563 1077
= 409 8
= 1075 578
imp 1079 1080
imp 563 1081
all 1082
= 1075 209
imp 1079 1084
imp 583 1085
all 1086
all 1087
spec 893 1 894
spec 1088 1 1089
spec 1083 54 1090
spec 1078 96 1091
mp 563 1092 631
mp 410 1093 512
mp 1044 1073 1094
mp 1004 1042 1095
mp 949 1002 1096
= 8 946
= 54 942
+ 401 726
= 54 1100
+ 1100 0
= 940 1102
imp 179 1103
imp 1101 1104
= 54 8
= 96 0
= 885 11
imp 1107 1108
imp 1106 1109
all 1110
= 940 11
imp 179 1112
imp 1106 1113
all 1114
all 1115
spec 186 54 243
spec 1116 8 1117
spec 1111 942 1118
spec 1105 946 1119
= 54 718
= 54 0
+ 401 0
= 54 1123
imp 1122 1124
spec 196 0 243
spec 195 54 1126
spec 1125 718 1127
= 54 715
= 54 192
imp 1122 1130
+ 396 0
= 8 1132
imp 88 1133
all 1134
spec 196 8 243
spec 1135 54 1136
spec 1131 715 1137
= 54 714
= 54 1132
imp 1122 1140
+ 412 0
= 8 1142
imp 88 1143
all 1144
spec 196 20 243
spec 1145 54 1146
spec 1141 714 1147
= 54 54
= 54 1142
imp 1122 1150
+ 432 0
= 8 1152
imp 88 1153
all 1154
spec 196 96 243
spec 1155 54 1156
spec 1151 54 1157
refl 54
law 1159
mp 1149 1158 1160
mp 1139 1148 1161
mp 1129 1138 1162
mp 1121 1128 1163
mp 1099 1120 1164
+ 401 952
= 0 1166
= 1166 0
+ 1 8
spec 6 8 243
+ 1 945
+ 1 952
= 1172 5
= 952 0
+ 8 1
add0 8
law 1176
+ 8 944
+ 20 951
= 1179 28
= 951 0
add0 1
law 1182
+ 1 943
+ 1 950
= 1185 5
= 950 0
= 950 2
spec 52 96 243
refl 943
law 1190
subst 1188 396 1 1189 1191
subst 1187 562 1 1183 1192
refl 1184
law 1194
subst 1186 943 1 1193 1195
+ 0 950
= 951 1197
spec 52 20 243
refl 944
law 1200
subst 1198 191 1 1199 1201
subst 1181 1184 562 1196 1202
subst 1181 562 1 1183 1203
refl 1178
law 1205
subst 1180 944 1 1204 1206
+ 0 951
= 952 1208
spec 56 8 243
refl 945
law 1211
subst 1209 387 8 1210 1212
subst 1174 1178 1175 1207 1213
subst 1174 1175 8 1177 1214
refl 1171
law 1216
subst 1173 945 8 1215 1217
+ 0 952
= 1166 1219
spec 52 0 243
refl 946
law 1222
subst 1220 51 1 1221 1223
subst 1168 1171 1169 1218 1224
subst 1168 1169 8 1170 1225
subst 1167 946 8 1226 1223
mp 1098 1165 1227
subst 941 947 717 1097 1228
spec 189 8 243
subst 923 939 717 1229 1230
mp 914 938 1231
= 939 0
+ 401 944
+ 55 1234
+ 942 1235
+ 718 1234
= 1237 718
+ 191 951
+ 726 1239
= 1240 726
+ 55 1239
+ 955 1242
= 1243 730
imp 1241 1244
imp 636 1245
+ 396 962
+ 738 1247
= 1248 8
+ 55 1247
+ 966 1250
= 1251 445
imp 1249 1252
imp 636 1253
all 1254
+ 412 974
+ 751 1256
= 1257 8
+ 55 1256
+ 978 1259
= 1260 209
imp 1258 1261
imp 649 1262
all 1263
all 1264
+ 989 657
= 1266 209
imp 988 1267
imp 649 1268
all 1269
all 1270
all 1271
spec 672 718 673
spec 1272 1234 1273
spec 1265 54 1274
spec 1255 718 1275
spec 1246 0 1276
mp 636 1277 679
+ 51 951
+ 786 1279
= 1280 786
imp 1006 1281
imp 563 1282
+ 51 962
+ 794 1284
= 1285 578
imp 1013 1286
imp 563 1287
all 1288
+ 51 974
+ 803 1290
= 1291 209
imp 1021 1292
imp 583 1293
all 1294
all 1295
+ 1029 477
= 1297 209
imp 811 1298
imp 583 1299
all 1300
all 1301
all 1302
spec 612 715 625
spec 1303 944 1304
spec 1296 1 1305
spec 1289 715 1306
spec 1283 8 1307
mp 563 1308 631
mp 1004 1309 1095
mp 1238 1278 1310
= 0 1235
= 939 1102
imp 88 1313
imp 1101 1314
spec 1116 0 1117
spec 1115 942 1316
spec 1315 1235 1317
mp 1099 1318 1164
+ 387 1239
= 0 1320
= 1320 0
add0 0
law 1323
+ 0 1234
+ 8 1239
= 1326 11
= 1239 0
+ 1 944
+ 1 951
= 1330 5
refl 1329
law 1332
subst 1331 944 1 1204 1333
= 1239 1208
spec 52 8 243
refl 1234
law 1337
subst 1335 401 1 1336 1338
subst 1328 1329 562 1334 1339
subst 1328 562 1 1183 1340
refl 1325
law 1342
subst 1327 1234 1 1341 1343
+ 0 1239
= 1320 1345
spec 56 0 243
refl 1235
law 1348
subst 1346 55 0 1347 1349
subst 1322 1325 2 1344 1350
subst 1322 2 0 1324 1351
subst 1321 1235 0 1352 1349
mp 1312 1319 1353
subst 1233 1236 719 1311 1354
spec 189 0 243
subst 917 188 719 1355 1356
mp 913 1232 1357
subst 713 720 400 912 1358
mp 687 712 1359
+ 401 419
= 0 1361
= 1361 0
+ 1 96
spec 6 96 243
+ 1 404
+ 1 419
= 1367 5
= 419 0
+ 1 403
+ 1 418
= 1371 5
= 418 0
+ 1 402
+ 1 417
= 1375 5
= 417 0
+ 96 1
add0 96
law 1379
= 417 2
spec 56 96 243
refl 402
law 1383
subst 1381 388 96 1382 1384
subst 1377 1378 96 1380 1385
refl 1374
law 1387
subst 1376 402 96 1386 1388
+ 0 417
= 418 1390
refl 403
law 1392
subst 1391 191 1 1199 1393
subst 1373 1374 1364 1389 1394
subst 1373 1364 96 1365 1395
refl 1370
law 1397
subst 1372 403 96 1396 1398
+ 0 418
= 419 1400
refl 404
law 1402
subst 1401 401 1 1336 1403
subst 1369 1370 1364 1399 1404
subst 1369 1364 96 1365 1405
refl 1366
law 1407
subst 1368 404 96 1406 1408
+ 0 419
= 1361 1410
refl 405
law 1412
subst 1411 51 1 1221 1413
subst 1363 1366 1364 1409 1414
subst 1363 1364 96 1365 1415
subst 1362 405 96 1416 1413
mp 686 1360 1417
subst 395 406 393 685 1418
refl 377
law 1420
subst 394 377 393 1419 1421
+ 388 54
+ 191 1423
+ 387 1424
+ 55 1425
+ 1426 942
+ 1425 718
= 1428 392
+ 416 54
+ 396 1430
+ 411 1431
+ 1432 726
= 1433 423
+ 55 1432
+ 1435 955
= 1436 428
imp 1434 1437
imp 410 1438
+ 436 54
+ 412 1440
+ 388 1441
+ 1442 738
= 1443 8
+ 55 1442
+ 1445 966
= 1446 445
imp 1444 1447
imp 410 1448
all 1449
+ 455 54
+ 432 1451
+ 416 1452
+ 1453 751
= 1454 8
+ 55 1453
+ 1456 978
= 1457 209
imp 1455 1458
imp 450 1459
all 1460
all 1461
* 54 469
+ 1463 54
+ 451 1464
+ 436 1465
+ 1466 96
= 1467 8
+ 55 1466
+ 1469 477
= 1470 209
imp 1468 1471
imp 450 1472
all 1473
all 1474
all 1475
spec 493 1425 506
spec 1476 718 1477
spec 1462 54 1478
spec 1450 392 1479
spec 1439 0 1480
mp 410 1481 512
+ 1424 715
= 1483 391
+ 1431 724
= 1485 422
+ 55 1431
+ 1487 786
= 1488 521
imp 1486 1489
imp 410 1490
+ 1441 736
= 1492 8
+ 55 1441
+ 1494 794
= 1495 445
imp 1493 1496
imp 410 1497
all 1498
+ 1452 749
= 1500 8
+ 55 1452
+ 1502 803
= 1503 209
imp 1501 1504
imp 450 1505
all 1506
all 1507
+ 1465 96
= 1509 8
+ 55 1465
+ 1511 477
= 1512 209
imp 1510 1513
imp 450 1514
all 1515
all 1516
all 1517
spec 493 1424 506
spec 1518 715 1519
spec 1508 54 1520
spec 1499 391 1521
spec 1491 8 1522
mp 410 1523 512
+ 1423 714
= 1525 390
+ 1430 723
= 1527 421
+ 51 1430
+ 1529 830
= 1530 569
imp 1528 1531
imp 563 1532
+ 1440 735
= 1534 8
+ 51 1440
+ 1536 837
= 1537 578
imp 1535 1538
imp 563 1539
all 1540
+ 1451 748
= 1542 8
+ 51 1451
+ 1544 845
= 1545 209
imp 1543 1546
imp 583 1547
all 1548
all 1549
+ 1464 96
= 1551 8
+ 51 1464
+ 1553 477
= 1554 209
imp 1552 1555
imp 583 1556
all 1557
all 1558
all 1559
spec 612 1423 625
spec 1560 714 1561
spec 1550 1 1562
spec 1541 390 1563
spec 1533 20 1564
mp 563 1565 631
+ 55 54
+ 1567 870
= 1568 640
imp 869 1569
imp 410 1570
= 1568 445
imp 875 1572
imp 410 1573
all 1574
= 1568 209
imp 875 1576
imp 450 1577
all 1578
all 1579
+ 1567 477
= 1581 209
imp 886 1582
imp 450 1583
all 1584
all 1585
all 1586
spec 493 54 506
spec 1587 54 1588
spec 1580 54 1589
spec 1575 389 1590
spec 1571 96 1591
mp 410 1592 512
mp 869 1593 908
mp 1526 1566 1594
mp 1484 1524 1595
mp 1429 1482 1596
= 378 1426
+ 387 1432
= 321 1599
+ 1599 0
= 385 1601
imp 1122 1602
imp 1600 1603
= 342 8
+ 342 54
= 1606 11
imp 1122 1607
imp 1605 1608
all 1609
= 363 8
+ 363 20
= 1612 11
imp 179 1613
imp 1611 1614
all 1615
all 1616
spec 186 378 243
spec 1617 54 1618
spec 1610 1426 1619
spec 1604 942 1620
= 321 0
+ 54 327
+ 54 320
= 1624 0
+ 387 403
+ 55 1626
+ 942 1627
+ 718 1626
= 1629 1425
+ 411 418
+ 726 1631
= 1632 1432
+ 55 1631
+ 955 1634
= 1635 1435
imp 1633 1636
imp 636 1637
+ 388 438
+ 738 1639
= 1640 8
+ 55 1639
+ 966 1642
= 1643 445
imp 1641 1644
imp 636 1645
all 1646
+ 416 457
+ 751 1648
= 1649 8
+ 55 1648
+ 978 1651
= 1652 209
imp 1650 1653
imp 649 1654
all 1655
all 1656
spec 1272 1626 1273
spec 1657 54 1658
spec 1647 1425 1659
spec 1638 0 1660
mp 636 1661 679
+ 715 403
= 1663 1424
+ 724 418
= 1665 1431
+ 55 418
+ 786 1667
= 1668 1487
imp 1666 1669
imp 636 1670
+ 736 438
= 1672 8
+ 55 438
+ 794 1674
= 1675 445
imp 1673 1676
imp 636 1677
all 1678
+ 749 457
= 1680 8
+ 55 457
+ 803 1682
= 1683 209
imp 1681 1684
imp 649 1685
all 1686
all 1687
spec 1036 403 1037
spec 1688 54 1689
spec 1679 1424 1690
spec 1671 8 1691
mp 636 1692 679
+ 714 402
= 1694 1423
+ 723 417
= 1696 1430
+ 830 567
= 1698 1529
imp 1697 1699
imp 563 1700
+ 735 437
= 1702 8
+ 837 576
= 1704 578
imp 1703 1705
imp 563 1706
all 1707
+ 748 456
= 1709 8
+ 845 587
= 1711 209
imp 1710 1712
imp 583 1713
all 1714
all 1715
spec 861 402 862
spec 1716 1 1717
spec 1708 1423 1718
spec 1701 20 1719
mp 563 1720 631
+ 870 638
= 1722 1567
imp 410 1723
imp 636 1724
= 1722 445
imp 1079 1726
imp 636 1727
all 1728
= 1722 209
imp 1079 1730
imp 649 1731
all 1732
all 1733
+ 870 657
= 1735 209
imp 886 1736
imp 649 1737
all 1738
all 1739
all 1740
spec 672 54 673
spec 1741 1 1742
spec 1734 54 1743
spec 1729 54 1744
spec 1725 96 1745
mp 636 1746 679
mp 410 1747 512
mp 1695 1721 1748
mp 1664 1693 1749
mp 1630 1662 1750
= 327 1627
= 320 0
= 1624 1102
imp 1753 1754
imp 1101 1755
= 341 0
+ 54 341
= 1758 11
imp 1757 1759
imp 1106 1760
all 1761
spec 1116 327 1117
spec 1762 942 1763
spec 1756 1627 1764
mp 1099 1765 1164
+ 51 1626
+ 1767 1235
+ 1626 1234
= 1769 1626
+ 1631 1239
= 1771 1631
+ 51 1631
+ 1773 1242
= 1774 1634
imp 1772 1775
imp 636 1776
+ 1639 1247
= 1778 8
+ 51 1639
+ 1780 1250
= 1781 445
imp 1779 1782
imp 636 1783
all 1784
+ 1648 1256
= 1786 8
+ 51 1648
+ 1788 1259
= 1789 209
imp 1787 1790
imp 649 1791
all 1792
all 1793
+ 1463 1
+ 451 1795
+ 436 1796
+ 1797 96
= 1798 8
+ 51 1797
+ 1800 657
= 1801 209
imp 1799 1802
imp 649 1803
all 1804
all 1805
all 1806
spec 672 1626 673
spec 1807 1234 1808
spec 1794 54 1809
spec 1785 1626 1810
spec 1777 0 1811
mp 636 1812 679
+ 403 944
= 1814 403
+ 418 951
= 1816 418
+ 1667 1279
= 1818 1667
imp 1817 1819
imp 410 1820
+ 438 962
= 1822 8
+ 1674 1284
= 1824 445
imp 1823 1825
imp 410 1826
all 1827
+ 457 974
= 1829 8
+ 1682 1290
= 1831 209
imp 1830 1832
imp 450 1833
all 1834
all 1835
+ 1796 96
= 1837 8
+ 55 1796
+ 1839 477
= 1840 209
imp 1838 1841
imp 450 1842
all 1843
all 1844
all 1845
spec 493 403 506
spec 1846 944 1847
spec 1836 54 1848
spec 1828 403 1849
spec 1821 8 1850
mp 410 1851 512
+ 402 943
= 1853 402
+ 417 950
= 1855 417
+ 567 1047
= 1857 567
imp 1856 1858
imp 563 1859
+ 437 961
= 1861 8
+ 576 1054
= 1863 578
imp 1862 1864
imp 563 1865
all 1866
+ 456 973
= 1868 8
+ 587 1062
= 1870 209
imp 1869 1871
imp 583 1872
all 1873
all 1874
+ 1795 96
= 1876 8
+ 51 1795
+ 1878 477
= 1879 209
imp 1877 1880
imp 583 1881
all 1882
all 1883
all 1884
spec 612 402 625
spec 1885 943 1886
spec 1875 1 1887
spec 1867 402 1888
spec 1860 20 1889
mp 563 1890 631
+ 638 1074
= 1892 638
imp 563 1893
imp 410 1894
= 562 8
= 1892 445
imp 1896 1897
imp 410 1898
all 1899
= 1892 209
imp 1896 1901
imp 450 1902
all 1903
all 1904
= 1364 8
+ 638 477
= 1907 209
imp 1906 1908
imp 450 1909
all 1910
all 1911
all 1912
spec 493 1 506
spec 1913 1 1914
spec 1905 54 1915
spec 1900 1 1916
spec 1895 96 1917
mp 410 1918 512
mp 563 1919 631
mp 1854 1891 1920
mp 1815 1852 1921
mp 1770 1813 1922
= 119 1767
+ 401 1631
= 117 1925
+ 1925 0
= 320 1927
imp 88 1928
imp 1926 1929
= 340 8
= 341 11
imp 179 1932
imp 1931 1933
all 1934
= 361 8
+ 361 20
= 1937 11
imp 179 1938
imp 1936 1939
all 1940
all 1941
spec 186 119 243
spec 1942 0 1943
spec 1935 1767 1944
spec 1930 1235 1945
= 117 0
+ 405 946
+ 404 945
= 1949 1626
+ 419 952
= 1951 1631
+ 426 956
= 1953 1773
imp 1952 1954
imp 563 1955
+ 439 963
= 1957 8
+ 443 967
= 1959 578
imp 1958 1960
imp 563 1961
all 1962
+ 458 975
= 1964 8
+ 462 979
= 1966 209
imp 1965 1967
imp 583 1968
all 1969
all 1970
+ 432 1796
+ 1972 96
= 1973 8
+ 51 1972
+ 1975 477
= 1976 209
imp 1974 1977
imp 583 1978
all 1979
all 1980
all 1981
spec 612 404 625
spec 1982 945 1983
spec 1971 1 1984
spec 1963 1626 1985
spec 1956 0 1986
mp 563 1987 631
+ 519 1007
= 1989 1667
imp 1817 1990
imp 636 1991
+ 528 1014
= 1993 445
imp 1823 1994
imp 636 1995
all 1996
+ 537 1022
= 1998 209
imp 1830 1999
imp 649 2000
all 2001
all 2002
+ 51 1796
+ 2004 657
= 2005 209
imp 1838 2006
imp 649 2007
all 2008
all 2009
all 2010
spec 672 403 673
spec 2011 944 2012
spec 2003 54 2013
spec 1997 403 2014
spec 1992 8 2015
mp 636 2016 679
mp 1815 2017 1921
mp 1950 1988 2018
= 111 1361
+ 1361 0
= 117 2021
imp 179 2022
imp 2020 2023
= 199 8
= 340 11
imp 1107 2026
imp 2025 2027
all 2028
= 198 8
+ 198 20
= 2031 11
imp 179 2032
imp 2030 2033
all 2034
all 2035
spec 186 96 243
spec 2036 8 2037
spec 2029 405 2038
spec 2024 946 2039
mp 686 2040 1417
mp 1098 2041 1227
subst 1947 1948 1767 2019 2042
mp 1924 1946 2043
mp 1312 2044 1353
subst 1753 1768 1627 1923 2045
mp 1752 1766 2046
subst 1625 1628 1426 1751 2047
spec 189 327 243
subst 1622 1623 1426 2048 2049
mp 1598 1621 2050
mp 1099 2051 1164
subst 386 1427 393 1597 2052
subst 386 393 377 1422 2053
mp 383 384 2054
intro 2055
mp 339 381 2056
+ 329 0
= 2058 117
imp 2059 83
all 2060
imp 2061 83
+ 344 0
= 2063 340
imp 2064 83
all 2065
imp 2066 83
+ 340 8
= 350 2068
imp 2069 83
all 2070
imp 2071 83
imp 315 2072
imp 2067 2073
+ 701 0
= 2075 361
imp 2076 83
all 2077
imp 2078 83
+ 703 0
+ 361 8
= 2080 2081
imp 2082 83
all 2083
imp 2084 83
imp 92 2085
imp 2079 2086
all 2087
s 199
+ 2089 251
+ 2090 0
= 2091 96
imp 2092 83
all 2093
imp 2094 83
+ 2090 20
+ 2096 0
= 2097 119
imp 2098 83
all 2099
imp 2100 83
imp 92 2101
imp 2095 2102
all 2103
all 2104
spec 128 376 243
spec 2105 119 2106
spec 2088 96 2107
spec 2074 0 2108
= 131 111
imp 2110 83
all 2111
imp 2112 83
= 225 199
imp 2114 83
all 2115
imp 2116 83
+ 199 8
= 2063 2118
imp 2119 83
all 2120
imp 2121 83
imp 166 2122
imp 2117 2123
= 252 198
imp 2125 83
all 2126
imp 2127 83
+ 929 0
+ 198 8
= 2129 2130
imp 2131 83
all 2132
imp 2133 83
imp 92 2134
imp 2128 2135
all 2136
+ 2089 0
= 2138 96
imp 2139 83
all 2140
imp 2141 83
+ 2089 20
+ 2143 0
= 2144 119
imp 2145 83
all 2146
imp 2147 83
imp 92 2148
imp 2142 2149
all 2150
all 2151
spec 128 9 243
spec 2152 96 2153
spec 2137 147 2154
spec 2124 8 2155
mp 2113 2156 243
mp 174 2157 243
mp 2062 2109 2158
mp 309 2159 243
mp 335 2057 2160
mp 326 328 2161
intro 2162
mp 310 319 2163
mp 223 305 2164
mp 229 2165 243
mp 174 2166 243
intro 2167
intro 2168
gen 2169
mp 237 290 2170
intro 2171
intro 2172
mp 241 286 2173
intro 2174
intro 2175
gen 2176
gen 2177
gen 2178
intro 2179
* 469 8
+ 2181 199
* 198 8
+ 2183 111
+ 2182 2184
= 2185 0
* 200 0
+ 2187 202
+ 469 198
* 2189 8
+ 199 111
+ 2190 2191
= 2192 0
+ 70 202
* 96 8
+ 2195 2191
+ 2195 0
= 2196 2197
refl 2194
law 2199
subst 2198 202 8 243 2200
+ 64 2191
= 2192 2202
refl 2188
law 2204
subst 2203 200 20 243 2205
subst 2193 2194 209 2201 2206
* 0 199
* 0 198
+ 96 111
+ 2209 2210
+ 2208 2211
= 0 2192
+ 2208 2209
+ 2214 2210
* 8 198
* 8 469
+ 2216 2217
+ 2218 0
+ 2217 0
+ 2216 2220
= 2219 2221
* 20 469
+ 2223 8
+ 2224 0
+ 2223 11
= 2225 2226
all 2227
spec 26 2208 243
spec 2228 2209 2229
spec 2222 2210 2230
+ 2214 202
+ 2218 2191
= 2233 2219
+ 0 199
= 311 2235
spec 18 111 243
spec 2236 96 2237
refl 2232
law 2239
subst 2234 202 2210 2238 2240
+ 0 2191
= 2192 2242
= 2190 0
+ 199 198
* 2245 0
+ 198 469
* 2247 8
= 2248 0
+ 206 204
+ 2183 2181
= 2251 0
+ 2208 204
+ 2216 2181
+ 2216 0
= 2254 2255
* 469 0
* 0 469
= 2257 2258
spec 66 198 243
spec 2259 0 2260
refl 2253
law 2262
subst 2256 204 2209 2261 2263
+ 0 2181
= 2251 2265
= 204 2209
spec 66 199 243
spec 2267 0 2268
refl 2250
law 2270
subst 2266 206 2208 2269 2271
subst 2252 2253 2214 2264 2272
* 2247 0
+ 204 2257
= 2274 2275
+ 469 8
* 2277 0
+ 2257 59
= 2278 2279
all 2280
spec 80 199 243
spec 2281 198 2282
spec 2276 0 2283
subst 2249 2250 2214 2273 2284
= 2190 64
+ 469 0
+ 0 469
= 2287 2288
spec 18 198 243
spec 2289 199 2290
refl 2187
law 2292
subst 2286 200 2245 2291 2293
subst 2244 2246 2214 2285 2294
subst 2243 2187 2214 2295 2205
subst 2193 2232 2215 2241 2296
subst 2193 2215 2212 2231 2297
subst 2213 2188 2212 2298 2205
+ 2209 111
+ 2208 96
+ 2300 2301
+ 2217 199
+ 2216 111
+ 2303 2304
= 2305 0
+ 2208 2210
+ 2209 2307
+ 2217 2255
= 2309 2221
v n8
* 20 2311
+ 2312 11
+ 2312 0
+ 8 2314
= 2313 2315
all 2316
spec 37 2209 243
spec 2317 2208 2318
spec 2310 2210 2319
+ 111 2301
+ 2209 2321
+ 199 2304
+ 2217 2323
= 2324 2220
= 2323 0
+ 2208 202
+ 2216 2191
= 2328 2255
refl 2327
law 2330
subst 2329 202 2210 2238 2331
+ 199 2255
+ 2216 311
= 2333 2334
+ 198 11
+ 198 0
+ 8 2337
= 2336 2338
all 2339
spec 37 111 243
spec 2340 2208 2341
spec 2335 96 2342
subst 2326 2327 2307 2332 2343
refl 2322
law 2345
subst 2325 2321 2307 2344 2346
+ 2303 0
+ 2217 311
= 2348 2349
+ 2312 8
+ 2351 0
= 2352 2313
all 2353
spec 26 2209 243
spec 2354 111 2355
spec 2350 2301 2356
subst 2306 2322 2308 2347 2357
subst 2306 2308 2212 2320 2358
+ 2300 207
+ 2303 2184
= 2361 2348
+ 0 111
= 2184 2363
refl 207
law 2365
subst 2364 206 2208 2269 2366
refl 2360
law 2368
subst 2362 207 2301 2367 2369
+ 0 2184
= 2185 2371
= 2182 2235
refl 205
law 2374
subst 2373 204 2209 2261 2375
refl 208
law 2377
subst 2372 205 2300 2376 2378
subst 2186 2360 2302 2370 2379
subst 2186 2302 2212 2359 2380
subst 2186 2212 2188 2299 2381
subst 2186 2188 209 2207 2382
intro 2383
intro 2384
gen 2385
gen 2386
gen 2387
gen 2388
gen 2389
gen 2390
gen 2391
mp 219 2180 2392
intro 2393
+ 396 8
= 0 2395
= 2395 0
spec 6 0 243
= 2395 16
refl 192
law 2400
subst 2399 191 1 1199 2401
subst 2397 5 0 2398 2402
subst 2396 192 0 2403 2401
subst 179 0 192 2404 243
intro 2405
gen 2406
gen 2407
gen 2408
mp 197 2394 2409
intro 2410
+ 0 54
spec 18 0 243
spec 17 54 2413
+ 8 54
= 0 2415
= 2415 0
s 2
s 1175
= 2419 147
refl 2418
law 2421
subst 2420 2 0 1324 2422
addS 0 1
law 2424
subst 2417 2418 147 2423 2425
refl 2412
law 2427
subst 2416 2412 147 2426 2428
subst 917 2412 188 2414 2429
gen 2430
mp 190 2411 2431
intro 2432
= 202 0
+ 8 20
+ 20 96
= 2436 28
refl 2435
law 2438
subst 2437 20 0 243 2439
+ 0 96
= 202 2441
refl 180
law 2443
subst 2442 96 8 243 2444
subst 2434 2435 11 2440 2445
intro 2446
intro 2447
gen 2448
gen 2449
gen 2450
gen 2451
mp 187 2433 2452
intro 2453
= 0 8
imp 2455 83
spec 169 0 243
spec 168 8 2457
imp 105 83
= 11 96
imp 2460 83
all 2461
imp 2462 83
imp 2459 2463
spec 160 8 243
spec 2464 0 2465
mp 154 2466 243
mp 158 2458 2467
imp 179 105
spec 94 8 243
spec 2469 0 2470
refl 0
law 2472
subst 2455 0 8 243 2473
mp 88 2471 2474
mp 92 243 2475
intro 2476
mp 2456 2468 2477
intro 2478
gen 2479
gen 2480
mp 177 2454 2481
intro 2482
spec 152 0 243
mp 146 2484 243
= 252 96
imp 2486 83
all 2487
imp 2488 83
spec 2487 0 243
+ 251 8
= 2491 0
= 0 96
= 0 117
refl 119
law 2495
subst 2494 119 20 243 2496
refl 20
law 2498
subst 2493 20 119 2497 2499
= 2491 112
= 0 20
refl 8
law 2503
subst 2502 8 147 243 2504
+ 54 2441
+ 96 147
+ 111 9
= 0 2508
= 2508 0
+ 96 188
+ 111 939
= 2512 0
+ 54 97
+ 111 8
+ 54 2515
= 2516 188
= 112 2363
spec 18 96 243
spec 2518 0 2519
refl 2514
law 2521
subst 2517 97 2441 2520 2522
+ 111 188
+ 54 112
= 2524 2525
+ 199 11
+ 8 311
= 2527 2528
all 2529
spec 37 96 243
spec 2530 54 2531
spec 2526 0 2532
subst 2513 2514 2506 2523 2533
= 2508 112
refl 2507
law 2536
subst 2535 147 188 2430 2537
subst 2510 2511 2506 2534 2538
subst 2509 2507 2506 2539 2537
+ 885 0
+ 54 111
+ 2542 8
= 2543 0
+ 2542 0
= 2545 2525
+ 939 0
+ 54 11
= 2547 2548
all 2549
spec 26 54 243
spec 2550 96 2551
spec 2546 0 2552
subst 2544 2514 2506 2523 2553
= 2491 16
= 251 0
+ 96 54
spec 2518 54 2519
+ 111 54
= 0 2559
= 2559 0
s 1378
+ 111 1
s 2563
= 2564 147
refl 2562
law 2566
subst 2565 1378 96 1380 2567
addS 96 1
law 2569
subst 2561 2562 224 2568 2570
refl 2557
law 2572
subst 2560 2557 224 2571 2573
subst 2556 2557 885 2558 2574
refl 225
law 2576
subst 2555 224 885 2575 2577
subst 2492 2541 2506 2554 2578
subst 2492 2506 2507 2540 2579
subst 2501 147 8 2505 2580
subst 2492 119 20 2500 2581
mp 263 2490 2582
intro 2583
mp 2489 243 2584
intro 2585
gen 2586
mp 150 2485 2587
intro 2588
dne 2589
mp 266 243 2590
intro 2591
= 96 97
subst 2455 0 1 243 2473
= 0 1378
+ 20 1
add0 20
law 2597
refl 2596
law 2599
subst 2595 2596 20 2598 2600
subst 2593 1 0 2594 2601
subst 1107 28 8 243 2602
mp 40 243 2603
intro 2604
dne 2605
mp 266 243 2606
intro 2607
mp 146 2592 2608
intro 2609
dne 2610
mp 266 243 2611
intro 2612
gen 2613
mp 91 243 2614
intro 2615
dne 2616
intro 2617
intro 2618
gen 2619
gen 2620
mp 170 2483 2621
intro 2622
imp 166 83
= 11 130
imp 2625 83
all 2626
imp 2627 83
imp 2624 2628
all 2629
imp 160 2630
all 2631
imp 86 83
= 11 1
imp 2634 83
all 2635
imp 2636 83
imp 2633 2637
all 2638
ind 160
spec 86 0 243
mp 86 243 2641
intro 2642
dne 2643
intro 2644
gen 2645
mp 2639 2640 2646
= 28 224
imp 2648 83
all 2649
imp 2650 83
= 11 251
imp 2652 83
all 2653
imp 2654 83
spec 137 0 243
spec 136 20 2656
= 11 111
imp 2658 83
all 2659
imp 2660 83
imp 310 2661
spec 2662 0 243
= 252 9
imp 2664 83
all 2665
imp 2666 83
imp 309 2667
spec 137 20 243
spec 2668 0 2669
mp 105 2670 243
subst 256 147 8 2505 2671
mp 266 243 2672
intro 2673
mp 2459 2663 2674
mp 2463 2657 2675
subst 2655 147 8 2505 2676
mp 2651 243 2677
intro 2678
gen 2679
mp 150 2485 2680
intro 2681
dne 2682
mp 2628 243 2683
intro 2684
= 11 224
imp 2686 83
all 2687
imp 2688 83
spec 86 9 243
subst 2689 1 0 2594 2690
mp 2628 243 2691
intro 2692
mp 146 2685 2693
intro 2694
dne 2695
intro 2696
gen 2697
intro 2698
gen 2699
mp 2632 2647 2700
mp 161 2623 2701
intro 2702
= 147 1
imp 2704 83
= 9 147
imp 2706 83
all 2707
imp 2708 83
imp 2705 2709
imp 152 2710
all 2711
= 1 1
imp 2713 83
= 1 147
imp 2715 83
all 2716
imp 2717 83
imp 2714 2718
ind 152
refl 1
law 2721
mp 2713 243 2722
intro 2723
dne 2724
intro 2725
mp 2719 2720 2726
= 147 147
spec 2707 0 243
refl 147
law 2730
mp 2728 2729 2731
intro 2732
intro 2733
intro 2734
gen 2735
mp 2712 2727 2736
mp 153 2703 2737
intro 2738
nz 0
law 2740
+ 8 147
= 2742 1175
+ 0 9
= 2744 2
= 9 1
imp 2745 2746
+ 0 130
= 2748 16
= 130 8
imp 2749 2750
all 2751
spec 49 147 243
spec 2752 1 2753
spec 2747 8 2754
+ 20 9
= 2756 0
+ 130 8
= 2758 0
= 0 2596
refl 1175
law 2761
subst 2760 1175 8 1177 2762
subst 2759 8 1175 2763 243
+ 54 16
= 0 2758
+ 940 8
= 2767 0
+ 54 21
= 2769 188
= 28 45
spec 18 8 243
spec 2771 0 2772
refl 2548
law 2774
subst 2770 11 16 2773 2775
+ 940 0
+ 54 28
= 2777 2778
spec 2550 8 2551
spec 2779 0 2780
subst 2768 2548 2765 2776 2781
= 2758 16
spec 2771 54 2772
+ 20 54
= 0 2785
= 2785 0
s 2596
= 2788 147
refl 2419
law 2790
subst 2789 1175 8 1177 2791
addS 8 1
law 2793
subst 2787 2419 9 2792 2794
refl 2415
law 2796
subst 2786 2415 9 2795 2797
subst 923 2415 939 2784 2798
refl 10
law 2800
subst 2783 9 939 2799 2801
subst 2759 2547 2765 2782 2802
subst 2766 10 2765 2803 2801
+ 8 188
+ 20 939
= 2806 0
+ 20 188
= 2808 2778
+ 96 11
+ 8 97
= 2810 2811
all 2812
spec 37 8 243
spec 2813 54 2814
spec 2809 0 2815
subst 2807 2548 2765 2776 2816
= 2756 28
refl 2742
law 2819
subst 2818 147 188 2430 2820
subst 2757 2805 2765 2817 2821
subst 2757 2765 10 2804 2822
subst 2757 10 1175 2764 2823
mp 2743 2755 2824
mp 2704 2741 2825
mp 83 243 2826
intro 2827
gen 2828
mp 141 243 2829
intro 2830
dne 2831
intro 2832
gen 2833
mp 144 2739 2834
intro 2835
= 225 130
imp 2837 83
all 2838
imp 2839 83
spec 2838 0 243
+ 224 8
= 2842 147
= 0 119
refl 28
law 2845
subst 2844 28 8 243 2846
subst 2502 8 28 2847 2504
= 2842 0
+ 54 45
s 28
s 119
= 0 2852
= 2852 0
+ 45 54
+ 8 96
+ 2856 54
= 2857 0
+ 0 940
= 2805 2548
spec 37 0 243
spec 36 54 2861
spec 2860 20 2862
+ 0 2785
+ 8 2557
= 2865 11
= 97 2441
spec 18 20 243
spec 2867 54 2868
refl 2864
law 2870
subst 2866 2785 940 2869 2871
+ 2856 0
= 2873 2811
spec 26 0 243
spec 25 20 2875
spec 2874 54 2876
subst 2858 2864 2859 2872 2877
subst 2858 2859 2850 2863 2878
s 45
= 0 2857
+ 45 1
s 2882
+ 2856 1
s 2884
= 2885 147
add0 45
law 2887
refl 2883
law 2889
subst 2886 2882 45 2888 2890
addS 45 1
law 2892
subst 2858 2883 2880 2891 2893
refl 2855
law 2895
subst 2881 2855 2880 2894 2896
= 2852 147
spec 2867 0 2868
refl 2851
law 2900
subst 2898 28 45 2899 2901
subst 2854 2880 2855 2897 2902
subst 2854 2855 2850 2879 2903
subst 2853 2851 2850 2904 2901
+ 885 8
= 2906 0
+ 54 119
= 2908 188
refl 2778
law 2910
subst 2909 28 45 2899 2911
= 2541 2514
spec 2550 20 2551
spec 2913 0 2914
subst 2907 2778 2850 2912 2915
= 2842 16
= 224 0
= 0 2557
= 2557 0
= 2562 147
refl 2788
law 2922
subst 2921 2596 20 2598 2923
addS 20 1
law 2925
subst 2920 2788 130 2924 2926
refl 2785
law 2928
subst 2919 2785 130 2927 2929
subst 2918 2785 940 2869 2930
refl 131
law 2932
subst 2917 130 940 2931 2933
subst 2849 2777 2850 2916 2934
subst 2849 2850 2851 2905 2935
subst 2843 28 8 2848 2936
mp 132 2841 2937
intro 2938
mp 2840 243 2939
intro 2940
gen 2941
mp 91 243 2942
intro 2943
dne 2944
intro 2945
gen 2946
gen 2947
mp 138 2836 2948
intro 2949
+ 340 0
= 2951 117
imp 2952 83
all 2953
imp 2954 83
+ 361 0
= 2956 340
imp 2957 83
all 2958
imp 2959 83
+ 340 11
= 2961 117
spec 2958 11 243
+ 361 21
= 2964 2441
= 0 199
= 0 2031
refl 2118
law 2968
subst 2967 2118 111 243 2969
refl 111
law 2971
subst 2966 111 2118 2970 2972
+ 2031 0
= 2964 2974
= 0 2515
refl 97
law 2977
subst 2976 97 20 243 2978
subst 2493 20 97 2979 2499
= 2964 0
+ 96 199
+ 8 2982
+ 0 2983
+ 2118 97
+ 2031 2515
= 0 2986
= 2986 0
+ 8 199
+ 2989 2441
+ 20 198
+ 8 111
+ 2991 2992
= 2993 0
+ 0 2982
+ 8 2995
spec 2813 0 2814
spec 35 2982 2997
+ 199 2441
+ 8 2999
+ 198 2992
+ 20 3001
= 3002 28
= 3001 0
+ 0 340
+ 8 361
= 3006 11
+ 0 198
= 2337 3008
spec 18 199 243
spec 3009 96 3010
refl 3005
law 3012
subst 3007 340 2982 3011 3013
+ 469 11
+ 8 2287
= 3015 3016
all 3017
spec 37 199 243
spec 3018 0 3019
spec 2339 96 3020
subst 3004 3005 2995 3014 3021
refl 3000
law 3023
subst 3003 2999 2995 3022 3024
+ 2991 0
+ 20 2337
= 3026 3027
= 327 2810
all 3029
spec 26 8 243
spec 3030 199 3031
spec 3028 2441 3032
subst 2994 3000 2996 3025 3033
subst 2994 2996 2984 2998 3034
+ 2989 97
+ 2991 2515
= 3037 3026
refl 3036
law 3039
subst 3038 97 2441 2520 3040
+ 0 2515
= 2986 3042
spec 3009 8 3010
refl 2985
law 3045
subst 3043 2118 2989 3044 3046
subst 2988 3036 2990 3041 3047
subst 2988 2990 2984 3035 3048
subst 2987 2985 2984 3049 3046
+ 2982 16
+ 111 198
+ 3052 2435
= 3053 0
+ 0 2989
+ 96 3055
+ 8 2991
+ 111 3057
= 3058 0
+ 96 2989
+ 0 3060
+ 111 2991
+ 8 3062
= 3063 11
+ 111 28
+ 20 112
= 3065 3066
spec 2530 8 2531
spec 3067 199 3068
refl 3061
law 3070
subst 3064 3060 2983 3069 3071
+ 111 11
+ 8 112
= 3073 3074
spec 2530 0 2531
spec 3075 2989 3076
subst 3059 3061 2984 3072 3077
+ 199 16
+ 96 3079
+ 198 2435
+ 111 3081
= 3082 112
= 3081 0
+ 0 2118
+ 8 2031
= 3086 11
refl 3085
law 3088
subst 3087 2118 2989 3044 3089
spec 2339 8 3020
subst 3084 3085 3055 3090 3091
refl 3080
law 3093
subst 3083 3079 3055 3092 3094
+ 3052 0
+ 111 2337
= 3096 3097
+ 2118 0
= 3099 2527
all 3100
spec 26 96 243
spec 3101 199 3102
spec 3098 16 3103
subst 3054 3080 3056 3095 3104
subst 3054 3056 2984 3078 3105
+ 2982 11
+ 3052 21
= 3108 3096
refl 3107
law 3110
subst 3109 11 16 2773 3111
+ 0 21
= 2964 3113
refl 2961
law 3115
subst 3114 340 2982 3011 3116
subst 2981 3107 3051 3112 3117
subst 2981 3051 2984 3106 3118
subst 2981 2984 2985 3050 3119
subst 2975 97 20 2980 3120
subst 2965 2118 111 2973 3121
mp 2962 2963 3122
intro 3123
mp 2960 243 3124
intro 3125
gen 3126
mp 100 243 3127
intro 3128
dne 3129
mp 2955 243 3130
intro 3131
gen 3132
mp 115 243 3133
intro 3134
dne 3135
intro 3136
intro 3137
gen 3138
gen 3139
gen 3140
gen 3141
mp 129 2950 3142
intro 3143
= 112 20
imp 3145 83
all 3146
imp 3147 83
= 311 96
imp 3149 83
all 3150
imp 3151 83
= 3073 20
spec 3150 11 243
+ 199 21
= 3155 0
= 3155 16
= 0 111
+ 199 20
= 0 3159
refl 2515
law 3161
subst 3160 2515 96 243 3162
refl 96
law 3164
subst 3158 96 2515 3163 3165
+ 0 2992
+ 2515 0
+ 3159 8
= 0 3169
= 3169 0
+ 2992 0
+ 20 199
+ 3173 8
= 3174 0
+ 8 2363
spec 35 111 2997
+ 20 2118
= 3178 28
spec 2236 0 2237
refl 3074
law 3181
subst 3179 112 2363 3180 3182
+ 3173 0
+ 20 311
= 3184 3185
spec 3030 111 3031
spec 3186 0 3187
subst 3175 3074 3176 3183 3188
subst 3175 3176 3167 3177 3189
= 3169 16
spec 2236 8 2237
refl 3168
law 3193
subst 3191 2515 2992 3192 3194
subst 3171 3172 3167 3190 3195
subst 3170 3168 3167 3196 3194
+ 111 16
+ 199 2435
= 3199 0
+ 8 3159
= 3201 11
refl 3042
law 3203
subst 3202 2515 2992 3192 3204
spec 2340 0 2341
spec 2529 8 3206
subst 3200 3042 3167 3205 3207
= 3155 311
refl 3073
law 3210
subst 3209 11 16 2773 3211
subst 3156 3198 3167 3208 3212
subst 3156 3167 3168 3197 3213
subst 3157 2515 96 3166 3214
subst 3156 97 20 2980 3215
mp 3153 3154 3216
intro 3217
mp 3152 243 3218
intro 3219
gen 3220
mp 100 243 3221
intro 3222
dne 3223
mp 3148 243 3224
intro 3225
gen 3226
mp 100 243 3227
intro 3228
dne 3229
intro 3230
intro 3231
gen 3232
gen 3233
gen 3234
mp 110 3144 3235
intro 3236
= 1175 0
spec 90 1 243
= 2596 0
subst 3240 8 0 243 1177
mp 3238 3239 3241
intro 3242
intro 3243
gen 3244
gen 3245
mp 95 3237 3246
intro 3247
spec 84 0 243
mp 6 3249 2398
intro 3250
gen 3251
mp 87 3248 3252
intro 3253
* 180 8
= 3255 0
* 0 21
* 8 180
= 3258 0
* 0 20
+ 3260 64
* 8 96
* 8 20
+ 3262 3263
= 3264 0
+ 70 64
+ 2195 3263
= 3267 2197
spec 66 0 243
spec 65 8 3269
refl 3266
law 3271
subst 3268 64 59 3270 3272
+ 0 3263
= 3264 3274
spec 65 20 3269
refl 3261
law 3277
subst 3275 3260 70 3276 3278
subst 3265 3266 77 3273 3279
* 8 97
+ 3262 59
= 3281 3282
spec 74 0 243
spec 73 20 3284
spec 3283 8 3285
subst 3259 3261 77 3280 3286
* 180 0
* 0 180
= 3288 3289
spec 66 21 243
spec 3290 0 3291
subst 3256 3257 77 3287 3292
gen 3293
gen 3294
gen 3295
mp 81 3254 3296
intro 3297
* 20 2742
* 20 147
+ 69 3300
= 3299 3301
imp 72 3302
all 3303
* 8 2
* 8 1
+ 59 3306
= 3305 3307
ind 72
* 20 1175
= 3310 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3314 3315
* 20 1
= 0 3317
mul0 8
law 3319
refl 3306
law 3321
subst 3318 3306 1 3320 3322
refl 3313
law 3324
subst 3316 1 3306 3323 3325
= 0 3314
add0 59
law 3328
subst 3327 3313 59 3329 3325
subst 3312 3313 3307 3326 3330
= 3310 70
refl 3305
law 3333
subst 3332 2 0 1324 3334
subst 3311 59 3307 3331 3335
mp 3308 3309 3336
* 96 2756
= 3338 0
* 20 12
s 21
* 96 3341
= 3342 0
+ 68 20
* 96 21
+ 3345 96
= 3346 0
+ 71 20
* 96 20
+ 3349 2195
+ 3350 96
= 3351 0
+ 70 20
+ 69 3353
+ 2195 96
+ 3349 3355
+ 3349 0
= 3356 3357
* 96 9
= 0 3359
mulS 20 0
law 3361
refl 3300
law 3363
subst 3360 3300 3353 3362 3364
refl 3354
law 3366
subst 3358 3353 3300 3365 3367
+ 3350 0
+ 3349 2197
= 3369 3370
* 111 96
+ 3372 8
+ 3373 0
+ 3372 11
= 3374 3375
all 3376
spec 26 69 243
spec 3377 70 3378
spec 3371 20 3379
subst 3352 3354 3301 3368 3380
= 3346 2441
refl 3344
law 3383
subst 3382 68 71 243 3384
subst 3347 3348 3301 3381 3385
mulS 20 11
law 3387
subst 3343 3344 3301 3386 3388
* 96 0
= 3338 3390
addS 8 0
law 3392
refl 3299
law 3394
subst 3391 2742 12 3393 3395
subst 3339 3340 3301 3389 3396
intro 3397
gen 3398
mp 3304 3337 3399
gen 3400
gen 3401
mp 75 3298 3402
intro 3403
* 8 147
* 147 8
= 3405 3406
imp 65 3407
all 3408
* 0 1
= 3410 51
ind 65
= 3306 0
= 0 401
refl 51
law 3415
subst 3414 51 1 1221 3416
mul0 0
law 3418
subst 3413 1 51 3417 3419
mp 3411 3412 3420
* 20 9
= 3422 0
+ 59 8
+ 69 20
= 3425 0
+ 64 8
* 9 20
= 0 3428
spec 62 0 243
spec 61 8 3430
refl 3406
law 3432
subst 3429 3406 3427 3431 3433
= 3425 45
refl 3424
law 3436
subst 3435 59 64 243 3437
subst 3426 3427 3406 3434 3438
mulS 8 0
law 3440
subst 3423 3424 3406 3439 3441
intro 3442
gen 3443
mp 3409 3421 3444
gen 3445
mp 67 3404 3446
intro 3447
* 9 147
+ 3405 147
= 3449 3450
imp 61 3451
all 3452
* 147 1
+ 3410 1
= 3454 3455
ind 61
* 9 1
= 3458 0
= 1 0
+ 3306 1
= 0 3461
add0 3410
law 3463
refl 3455
law 3465
subst 3462 3455 3410 3464 3466
= 0 3306
refl 3410
law 3469
subst 3468 3410 1 3419 3470
subst 3460 3410 3455 3467 3471
mul0 147
law 3473
subst 3459 1 3455 3472 3474
mp 3456 3457 3475
* 130 9
= 3477 0
+ 58 9
* 130 8
+ 3480 130
= 3481 0
+ 60 9
+ 69 8
+ 3484 130
= 3485 0
+ 60 8
s 3487
+ 3484 20
s 3489
= 3490 0
+ 3424 0
s 3492
+ 3425 8
s 3494
= 3495 0
+ 3424 147
+ 3425 9
= 3498 2744
= 0 3422
refl 3405
law 3501
subst 3500 3405 3424 3441 3502
refl 3497
law 3504
subst 3499 3424 3405 3503 3505
= 0 3498
addS 3424 0
law 3508
subst 3507 3497 3493 3509 3505
subst 3496 3497 3450 3506 3510
= 3490 147
+ 3484 0
+ 3315 8
= 3513 3514
+ 3349 8
+ 3516 0
+ 3357 8
= 3517 3518
all 3519
spec 32 59 243
spec 3520 0 3521
spec 3515 8 3522
refl 3488
law 3524
subst 3512 3487 3492 3523 3525
subst 3491 3493 3450 3511 3526
addS 60 8
law 3528
subst 3486 3488 3450 3527 3529
= 3481 2748
refl 3479
law 3532
subst 3531 58 60 243 3533
subst 3482 3483 3450 3530 3534
mulS 9 0
law 3536
subst 3478 3479 3450 3535 3537
intro 3538
gen 3539
mp 3453 3476 3540
gen 3541
mp 63 3448 3542
intro 3543
* 54 147
= 3545 147
imp 56 3546
all 3547
* 54 1
= 3549 1
ind 56
mul0 54
law 3552
mp 3550 3551 3553
* 54 9
= 3555 0
+ 387 54
= 3557 0
s 638
+ 387 1
s 3560
= 3561 0
s 55
s 387
= 3564 147
refl 3563
law 3566
subst 3565 55 0 243 3567
= 3561 147
add0 55
law 3570
refl 3559
law 3572
subst 3569 638 55 3571 3573
subst 3562 3563 147 3568 3574
addS 55 1
law 3576
subst 3558 3559 147 3575 3577
mulS 54 0
law 3579
subst 3556 1567 147 3578 3580
intro 3581
gen 3582
mp 3548 3554 3583
mp 57 3544 3584
intro 3585
* 1 147
= 3587 1
imp 52 3588
all 3589
* 1 1
= 3591 1
ind 52
mul0 1
law 3594
mp 3592 3593 3595
* 1 9
= 3597 0
+ 401 1
= 3599 0
add0 51
law 3601
subst 3600 51 1 243 3602
mulS 1 0
law 3604
subst 3598 1074 1 3603 3605
intro 3606
gen 3607
mp 3590 3596 3608
mp 53 3586 3609
intro 3610
= 97 28
= 96 20
imp 3612 3613
= 112 11
= 111 8
imp 3615 3616
all 3617
spec 43 20 243
spec 3618 8 3619
spec 3614 0 3620
= 119 0
= 2856 0
spec 17 8 2413
subst 3623 16 11 3624 243
subst 3622 45 11 3625 2899
mp 39 3621 3626
intro 3627
gen 3628
gen 3629
gen 3630
mp 50 3611 3631
intro 3632
+ 20 147
= 3634 2742
imp 3635 40
imp 41 3636
all 3637
= 1175 2
imp 3639 88
ind 41
subst 3240 2 0 1324 243
subst 179 1175 0 3642 2763
intro 3643
mp 3640 3641 3644
= 2851 12
inj 28 11
law 3647
+ 96 9
= 3649 0
subst 3650 2742 12 3393 243
= 0 3649
addS 20 0
law 3653
refl 3634
law 3655
subst 3652 3634 2851 3654 3656
subst 2854 3634 12 3651 3657
mp 3646 3648 3658
mp 39 243 3659
intro 3660
intro 3661
gen 3662
mp 3638 3645 3663
gen 3664
gen 3665
mp 44 3633 3666
intro 3667
+ 96 21
= 3669 0
+ 180 8
= 3671 0
+ 2435 0
+ 2436 0
+ 20 97
= 3674 3675
spec 3030 20 3031
spec 3676 0 3677
= 3671 16
spec 2867 8 2868
refl 22
law 3681
subst 3679 21 2435 3680 3682
subst 3672 3673 34 3678 3683
= 0 3671
+ 180 0
+ 96 28
= 3686 3687
= 3168 3073
all 3689
spec 26 20 243
spec 3690 8 3691
spec 3688 0 3692
subst 3685 22 23 3693 3682
subst 3670 22 34 3684 3694
gen 3695
gen 3696
gen 3697
mp 38 3668 3698
intro 3699
+ 20 16
+ 119 20
= 0 3702
spec 3690 0 3691
spec 3029 8 3704
refl 29
law 3706
subst 3703 29 3701 3705 3707
= 3669 97
refl 23
law 3710
subst 3709 11 16 2773 3711
subst 3670 3701 29 3708 3712
subst 3672 23 29 3713 3693
gen 3714
gen 3715
gen 3716
mp 33 3700 3717
intro 3718
+ 21 147
+ 20 2742
= 3720 3721
imp 24 3722
all 3723
+ 11 1
+ 8 2
= 3725 3726
ind 24
+ 21 1
= 3729 0
= 21 28
= 0 1175
refl 2
law 3733
subst 3732 2 0 1324 3734
refl 11
law 3736
subst 3731 0 2 3735 3737
add0 11
law 3739
subst 3730 11 3726 3738 3740
mp 3727 3728 3741
+ 180 9
= 3743 0
s 22
s 3671
= 3746 0
s 23
s 3669
= 3749 0
+ 20 12
+ 96 3341
= 3752 97
= 0 2756
subst 3754 2742 12 3393 2820
refl 3751
law 3756
subst 3753 12 2742 3755 3757
= 0 3752
addS 20 11
law 3760
subst 3759 3751 3748 3761 3757
subst 3750 3751 3721 3758 3762
= 3746 147
refl 3745
law 3765
subst 3764 22 23 243 3766
subst 3747 3748 3721 3763 3767
addS 21 0
law 3769
subst 3744 3745 3721 3768 3770
intro 3771
gen 3772
mp 3724 3742 3773
gen 3774
gen 3775
mp 27 3719 3776
intro 3777
+ 147 8
= 2742 3779
imp 17 3780
all 3781
= 2 5
ind 17
= 0 1169
refl 5
law 3786
subst 3785 5 0 2398 3787
subst 3238 0 5 3788 1324
mp 3783 3784 3789
= 3341 0
s 16
+ 9 20
= 0 3793
spec 14 0 243
spec 13 8 3795
refl 3779
law 3797
subst 3794 3779 3792 3796 3798
= 3341 147
refl 12
law 3801
subst 3800 11 16 243 3802
subst 3791 3792 3779 3799 3803
subst 2757 12 3779 3804 3393
intro 3805
gen 3806
mp 3782 3790 3807
gen 3808
mp 19 3778 3809
intro 3810
s 2742
= 376 3812
imp 13 3813
all 3814
+ 147 1
= 3816 2418
ind 13
+ 9 1
= 3819 0
subst 2706 0 2 3735 2731
add0 147
law 3822
subst 3820 147 2418 3821 3823
mp 3817 3818 3824
s 10
s 2758
= 3827 0
s 12
s 3341
= 3830 147
refl 3829
law 3832
subst 3831 12 2742 3755 3833
= 3827 147
refl 3826
law 3836
subst 3835 10 12 243 3837
subst 3828 3829 3812 3834 3838
addS 9 0
law 3840
subst 713 3826 3812 3839 3841
intro 3842
gen 3843
mp 3815 3825 3844
gen 3845
mp 15 3811 3846
intro 3847
+ 1 147
= 3849 147
imp 6 3850
all 3851
ind 6
mp 563 3853 1183
+ 1 9
= 3855 0
s 5
s 1169
= 3858 147
refl 3857
law 3860
subst 3859 5 0 243 3861
addS 1 0
law 3863
subst 3856 3857 147 3862 3864
intro 3865
gen 3866
mp 3852 3854 3867
mp 7 3848 3868
intro 3869
gen 1324
mp 4 3870 3871"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → False))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → False)))) → False)) → False)) → ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → False)))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → False))) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → False)))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → False)))))) ∧ (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → False))))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → False)))))))))) :=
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
