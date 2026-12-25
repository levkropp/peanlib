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
v n1
s 11
+ 12 2
= 13 5
imp 14 7
all 15
imp 16 7
= 11 2
imp 18 7
v n4
= 13 20
imp 21 7
all 22
imp 23 7
v n5
s 25
= 13 26
imp 27 7
all 28
imp 29 7
v n6
s 31
= 13 32
imp 33 7
all 34
imp 35 7
+ 5 2
= 37 25
imp 38 7
all 39
imp 40 7
= 11 0
imp 41 42
+ 25 2
= 44 4
imp 45 7
all 46
imp 47 7
= 11 1
imp 48 49
imp 50 7
imp 43 51
imp 52 7
= 37 20
imp 54 7
all 55
imp 56 7
= 2 0
imp 57 58
+ 20 2
= 60 4
imp 61 7
all 62
imp 63 7
= 2 1
imp 64 65
imp 66 7
imp 59 67
imp 68 7
imp 69 19
imp 53 70
imp 36 71
all 72
imp 30 73
all 74
imp 75 7
imp 24 76
imp 77 7
imp 78 7
all 79
imp 80 7
imp 19 81
imp 17 82
imp 10 83
all 84
all 85
all 86"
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
= 10 111
imp 228 83
all 229
imp 230 83
s 207
= 10 232
imp 233 83
all 234
imp 235 83
s 206
= 10 237
imp 238 83
all 239
imp 240 83
s 96
+ 242 0
= 243 207
imp 244 83
all 245
imp 246 83
= 8 20
imp 247 248
+ 207 0
= 250 96
imp 251 83
all 252
imp 253 83
= 8 130
imp 254 255
imp 256 83
imp 249 257
imp 258 83
= 243 111
imp 260 83
all 261
imp 262 83
= 0 20
imp 263 264
= 0 130
imp 116 266
imp 267 83
imp 265 268
imp 269 83
imp 270 162
imp 259 271
imp 241 272
all 273
imp 236 274
all 275
imp 276 83
imp 231 277
imp 278 83
imp 279 83
all 280
imp 281 83
hyp
= 10 96
imp 284 83
all 285
imp 286 83
s 111
= 10 288
imp 289 83
all 290
imp 291 83
imp 263 248
imp 116 255
imp 294 83
imp 293 295
imp 296 83
= 243 96
imp 298 83
all 299
imp 300 83
imp 301 264
= 97 96
imp 303 83
all 304
imp 305 83
imp 306 266
imp 307 83
imp 302 308
imp 309 83
imp 310 162
imp 297 311
imp 236 312
all 313
imp 292 314
all 315
imp 316 83
imp 287 317
imp 318 83
spec 280 0 283
imp 105 83
= 112 8
imp 322 83
all 323
imp 324 83
imp 325 83
imp 326 231
spec 180 20 283
spec 327 0 328
+ 242 20
+ 330 8
s 331
+ 332 0
= 333 331
imp 334 83
all 335
imp 336 83
+ 130 8
+ 338 0
spec 143 339 283
+ 130 9
+ 341 96
+ 342 0
= 343 331
imp 344 83
all 345
imp 346 83
= 333 342
imp 348 83
all 349
imp 350 83
+ 288 96
+ 352 20
s 353
+ 354 0
+ 242 130
+ 356 111
= 355 357
imp 358 83
all 359
imp 360 83
+ 357 0
= 362 8
imp 363 83
all 364
imp 365 83
= 355 8
imp 367 83
all 368
imp 369 83
imp 366 370
imp 361 371
+ 232 111
+ 373 96
s 374
+ 375 0
= 376 20
imp 377 83
all 378
imp 379 83
= 376 8
imp 381 83
all 382
imp 383 83
imp 92 384
imp 380 385
all 386
+ 9 147
+ 388 20
s 339
spec 109 390 283
spec 387 389 391
spec 372 339 392
+ 390 1
= 394 389
spec 349 1 283
+ 332 1
= 397 0
* 54 8
* 54 20
s 54
+ 400 401
+ 399 402
+ 55 403
= 0 342
= 342 0
+ 199 401
+ 399 407
+ 55 408
* 1 8
+ 400 1
+ 410 411
+ 51 412
+ 409 413
+ 408 412
= 415 403
+ 54 1
= 417 54
* 1 96
+ 419 401
+ 400 420
* 54 96
+ 422 1
+ 199 423
+ 421 424
+ 422 401
+ 400 426
= 425 427
+ 55 421
+ 51 424
+ 429 430
+ 55 427
= 431 432
imp 428 433
imp 418 434
* 1 111
+ 436 401
+ 422 437
* 54 111
+ 439 1
+ 419 440
+ 438 441
= 442 8
+ 55 438
+ 51 441
+ 444 445
+ 55 8
= 446 447
imp 443 448
imp 418 449
all 450
= 417 20
* 1 207
+ 453 401
+ 439 454
* 54 207
+ 456 1
+ 436 457
+ 455 458
= 459 8
+ 55 455
+ 51 458
+ 461 462
= 463 217
imp 460 464
imp 452 465
all 466
all 467
* 1 206
+ 469 401
+ 456 470
+ 471 96
= 472 8
+ 55 471
+ 51 96
+ 474 475
= 476 217
imp 473 477
imp 452 478
all 479
all 480
all 481
+ 55 111
+ 483 475
= 484 217
imp 211 485
imp 452 486
all 487
all 488
all 489
all 490
+ 54 207
= 492 20
+ 483 215
= 494 217
imp 211 495
imp 493 496
all 497
all 498
all 499
all 500
all 501
spec 226 54 283
spec 502 1 503
spec 491 408 504
spec 482 412 505
spec 468 54 506
spec 451 403 507
spec 435 0 508
spec 3 54 283
mp 418 509 510
+ 407 411
= 512 402
+ 420 423
= 514 426
+ 55 420
+ 51 423
+ 516 517
+ 55 426
= 518 519
imp 515 520
imp 418 521
+ 437 440
= 523 8
+ 55 437
+ 51 440
+ 525 526
= 527 447
imp 524 528
imp 418 529
all 530
+ 454 457
= 532 8
+ 55 454
+ 51 457
+ 534 535
= 536 217
imp 533 537
imp 452 538
all 539
all 540
+ 470 96
= 542 8
+ 55 470
+ 544 475
= 545 217
imp 543 546
imp 452 547
all 548
all 549
all 550
spec 491 407 504
spec 551 411 552
spec 541 54 553
spec 531 402 554
spec 522 8 555
mp 418 556 510
+ 401 1
= 558 401
+ 1 54
= 560 54
+ 51 401
+ 55 1
+ 562 563
+ 55 401
= 564 565
imp 559 566
imp 561 567
= 558 8
= 564 447
imp 569 570
imp 561 571
all 572
= 560 20
= 564 217
imp 569 575
imp 574 576
all 577
all 578
+ 401 96
= 580 8
+ 55 96
+ 562 582
= 583 217
imp 581 584
imp 574 585
all 586
all 587
all 588
+ 51 111
+ 590 582
= 591 217
imp 211 592
imp 574 593
all 594
all 595
all 596
all 597
+ 1 207
= 599 20
+ 590 215
= 601 217
imp 211 602
imp 600 603
all 604
all 605
all 606
all 607
all 608
spec 226 1 283
spec 609 54 610
spec 598 401 611
spec 589 1 612
spec 579 54 613
spec 573 401 614
spec 568 20 615
spec 6 54 283
mp 561 616 617
spec 3 401 283
mp 559 618 619
mp 513 557 620
mp 416 511 621
= 20 413
= 388 409
+ 399 421
= 341 625
= 96 0
+ 625 0
= 342 628
imp 627 629
imp 626 630
= 356 8
= 111 0
= 357 11
imp 633 634
imp 632 635
all 636
+ 288 242
= 638 8
+ 638 20
= 640 11
imp 187 641
imp 639 642
all 643
all 644
spec 194 388 283
spec 645 20 646
spec 637 409 647
spec 631 413 648
= 341 0
+ 199 54
+ 399 651
+ 51 652
+ 410 651
+ 55 654
+ 653 655
+ 652 654
= 657 408
+ 419 54
+ 400 659
+ 199 659
+ 660 661
= 662 421
+ 51 660
+ 55 661
+ 664 665
= 666 429
imp 663 667
imp 561 668
+ 436 54
+ 422 670
+ 419 670
+ 671 672
= 673 8
+ 51 671
+ 55 672
+ 675 676
= 677 447
imp 674 678
imp 561 679
all 680
+ 453 54
+ 439 682
+ 436 682
+ 683 684
= 685 8
+ 51 683
+ 55 684
+ 687 688
= 689 217
imp 686 690
imp 574 691
all 692
all 693
+ 469 54
+ 456 695
+ 696 96
= 697 8
+ 51 696
+ 699 582
= 700 217
imp 698 701
imp 574 702
all 703
all 704
all 705
spec 598 652 611
spec 706 654 707
spec 694 54 708
spec 681 408 709
spec 669 0 710
mp 561 711 617
+ 651 651
= 713 407
+ 659 659
= 715 420
+ 55 659
+ 51 659
+ 717 718
= 719 516
imp 716 720
imp 418 721
+ 670 670
= 723 8
+ 55 670
+ 51 670
+ 725 726
= 727 447
imp 724 728
imp 418 729
all 730
+ 682 682
= 732 8
+ 55 682
+ 51 682
+ 734 735
= 736 217
imp 733 737
imp 452 738
all 739
all 740
+ 695 96
= 742 8
+ 55 695
+ 744 475
= 745 217
imp 743 746
imp 452 747
all 748
all 749
all 750
spec 491 651 504
spec 751 651 752
spec 741 54 753
spec 731 407 754
spec 722 8 755
mp 418 756 510
+ 54 54
= 758 401
+ 1 1
= 760 1
+ 51 54
+ 762 762
= 763 562
imp 759 764
imp 761 765
= 758 8
+ 51 8
= 763 768
imp 767 769
imp 761 770
all 771
= 760 20
= 763 217
imp 767 774
imp 773 775
all 776
all 777
+ 54 96
= 779 8
+ 762 475
= 781 217
imp 780 782
imp 773 783
all 784
all 785
all 786
+ 590 475
= 788 217
imp 211 789
imp 773 790
all 791
all 792
all 793
all 794
spec 609 1 610
spec 795 54 796
spec 787 54 797
spec 778 1 798
spec 772 401 799
spec 766 20 800
spec 3 1 283
mp 761 801 802
= 758 0
s 417
= 805 147
refl 805
law 807
subst 806 417 54 510 808
addS 54 1
law 810
subst 804 805 401 809 811
mp 759 803 812
mp 714 757 813
mp 658 712 814
= 147 655
= 9 653
+ 410 660
= 130 818
= 9 0
+ 818 0
= 341 821
imp 820 822
imp 819 823
= 242 8
= 130 0
= 356 11
imp 826 827
imp 825 828
all 829
= 288 8
+ 288 20
= 832 11
imp 187 833
imp 831 834
all 835
all 836
spec 194 9 283
spec 837 147 838
spec 830 653 839
spec 824 655 840
+ 54 8
+ 54 20
= 843 0
+ 51 654
+ 199 1
+ 399 846
+ 51 847
+ 845 848
+ 654 847
= 850 652
+ 419 1
+ 400 852
+ 661 853
= 854 660
+ 51 661
+ 51 853
+ 856 857
= 858 664
imp 855 859
imp 761 860
+ 436 1
+ 422 862
+ 672 863
= 864 8
+ 51 672
+ 51 863
+ 866 867
= 868 768
imp 865 869
imp 761 870
all 871
+ 453 1
+ 439 873
+ 684 874
= 875 8
+ 51 684
+ 51 874
+ 877 878
= 879 217
imp 876 880
imp 773 881
all 882
all 883
+ 453 695
+ 885 96
= 886 8
+ 51 885
+ 888 475
= 889 217
imp 887 890
imp 773 891
all 892
all 893
all 894
spec 795 654 796
spec 895 847 896
spec 884 1 897
spec 872 652 898
spec 861 0 899
mp 761 900 802
+ 651 846
= 902 651
+ 659 852
= 904 659
+ 55 852
+ 718 906
= 907 717
imp 905 908
imp 561 909
+ 670 862
= 911 8
+ 55 862
+ 726 913
= 914 447
imp 912 915
imp 561 916
all 917
+ 682 873
= 919 8
+ 55 873
+ 735 921
= 922 217
imp 920 923
imp 574 924
all 925
all 926
+ 51 695
+ 928 582
= 929 217
imp 743 930
imp 574 931
all 932
all 933
all 934
spec 598 651 611
spec 935 846 936
spec 927 54 937
spec 918 651 938
spec 910 8 939
mp 561 940 617
+ 51 1
+ 762 942
= 943 762
imp 418 944
imp 761 945
= 417 8
= 943 768
imp 947 948
imp 761 949
all 950
= 943 217
imp 947 952
imp 773 953
all 954
all 955
spec 787 1 797
spec 956 1 957
spec 951 54 958
spec 946 20 959
mp 761 960 802
mp 418 961 510
mp 903 941 962
mp 851 901 963
= 8 848
= 54 845
+ 410 661
= 54 967
+ 967 0
= 843 969
imp 187 970
imp 968 971
= 54 8
= 779 11
imp 627 974
imp 973 975
all 976
= 843 11
imp 187 978
imp 973 979
all 980
all 981
spec 194 54 283
spec 982 8 983
spec 977 845 984
spec 972 848 985
= 54 654
= 54 0
+ 410 0
= 54 989
imp 988 990
spec 204 0 283
spec 203 54 992
spec 991 654 993
= 54 651
= 54 200
imp 988 996
+ 419 0
= 8 998
imp 88 999
all 1000
spec 204 8 283
spec 1001 54 1002
spec 997 651 1003
= 54 54
= 54 998
imp 988 1006
+ 436 0
= 8 1008
imp 88 1009
all 1010
spec 204 20 283
spec 1011 54 1012
spec 1007 54 1013
refl 54
law 1015
mp 1005 1014 1016
mp 995 1004 1017
mp 987 994 1018
mp 966 986 1019
+ 410 853
= 0 1021
= 1021 0
+ 1 8
spec 6 8 283
+ 1 847
+ 1 853
= 1027 5
= 853 0
+ 8 1
add0 8
law 1031
+ 8 846
+ 20 852
= 1034 28
= 852 0
add0 1
law 1037
= 852 2
spec 52 20 283
refl 846
law 1041
subst 1039 199 1 1040 1042
subst 1036 760 1 1038 1043
refl 1033
law 1045
subst 1035 846 1 1044 1046
+ 0 852
= 853 1048
spec 56 8 283
refl 847
law 1051
subst 1049 399 8 1050 1052
subst 1029 1033 1030 1047 1053
subst 1029 1030 8 1032 1054
refl 1026
law 1056
subst 1028 847 8 1055 1057
+ 0 853
= 1021 1059
spec 52 0 283
refl 848
law 1062
subst 1060 51 1 1061 1063
subst 1023 1026 1024 1058 1064
subst 1023 1024 8 1025 1065
subst 1022 848 8 1066 1063
mp 965 1020 1067
subst 844 849 653 964 1068
spec 197 8 283
subst 826 842 653 1069 1070
mp 817 841 1071
= 842 0
+ 410 846
+ 55 1074
+ 845 1075
+ 654 1074
= 1077 654
+ 199 852
+ 661 1079
= 1080 661
+ 55 1079
+ 856 1082
= 1083 665
imp 1081 1084
imp 561 1085
+ 419 862
+ 672 1087
= 1088 8
+ 55 1087
+ 866 1090
= 1091 447
imp 1089 1092
imp 561 1093
all 1094
+ 436 873
+ 684 1096
= 1097 8
+ 55 1096
+ 877 1099
= 1100 217
imp 1098 1101
imp 574 1102
all 1103
all 1104
+ 888 582
= 1106 217
imp 887 1107
imp 574 1108
all 1109
all 1110
all 1111
spec 598 654 611
spec 1112 1074 1113
spec 1105 54 1114
spec 1095 654 1115
spec 1086 0 1116
mp 561 1117 617
+ 51 852
+ 718 1119
= 1120 718
imp 905 1121
imp 761 1122
+ 51 862
+ 726 1124
= 1125 768
imp 912 1126
imp 761 1127
all 1128
+ 51 873
+ 735 1130
= 1131 217
imp 920 1132
imp 773 1133
all 1134
all 1135
+ 928 475
= 1137 217
imp 743 1138
imp 773 1139
all 1140
all 1141
all 1142
spec 795 651 796
spec 1143 846 1144
spec 1136 1 1145
spec 1129 651 1146
spec 1123 8 1147
mp 761 1148 802
mp 903 1149 962
mp 1078 1118 1150
= 0 1075
= 842 969
imp 88 1153
imp 968 1154
spec 982 0 983
spec 981 845 1156
spec 1155 1075 1157
mp 966 1158 1019
+ 399 1079
= 0 1160
= 1160 0
add0 0
law 1163
+ 0 1074
+ 8 1079
= 1166 11
= 1079 0
+ 1 846
+ 1 852
= 1170 5
refl 1169
law 1172
subst 1171 846 1 1044 1173
= 1079 1048
spec 52 8 283
refl 1074
law 1177
subst 1175 410 1 1176 1178
subst 1168 1169 760 1174 1179
subst 1168 760 1 1038 1180
refl 1165
law 1182
subst 1167 1074 1 1181 1183
+ 0 1079
= 1160 1185
spec 56 0 283
refl 1075
law 1188
subst 1186 55 0 1187 1189
subst 1162 1165 2 1184 1190
subst 1162 2 0 1164 1191
subst 1161 1075 0 1192 1189
mp 1152 1159 1193
subst 1073 1076 655 1151 1194
spec 197 0 283
subst 820 196 655 1195 1196
mp 816 1072 1197
subst 650 656 409 815 1198
mp 624 649 1199
+ 410 424
= 0 1201
= 1201 0
+ 1 20
spec 6 20 283
+ 1 412
+ 1 424
= 1207 5
= 424 0
+ 1 411
+ 1 423
= 1211 5
= 423 0
+ 20 1
add0 20
law 1215
= 423 2
spec 56 20 283
refl 411
law 1219
subst 1217 400 20 1218 1220
subst 1213 1214 20 1216 1221
refl 1210
law 1223
subst 1212 411 20 1222 1224
+ 0 423
= 424 1226
refl 412
law 1228
subst 1227 410 1 1176 1229
subst 1209 1210 1204 1225 1230
subst 1209 1204 20 1205 1231
refl 1206
law 1233
subst 1208 412 20 1232 1234
+ 0 424
= 1201 1236
refl 413
law 1238
subst 1237 51 1 1061 1239
subst 1203 1206 1204 1235 1240
subst 1203 1204 20 1205 1241
subst 1202 413 20 1242 1239
mp 623 1200 1243
subst 406 414 404 622 1244
refl 389
law 1246
subst 405 389 404 1245 1247
+ 51 1074
+ 404 1249
+ 403 1074
= 1251 403
+ 427 1079
= 1253 427
+ 51 1079
+ 432 1255
= 1256 432
imp 1254 1257
imp 418 1258
+ 439 401
+ 422 1260
+ 1261 1087
= 1262 8
+ 55 1261
+ 51 1087
+ 1264 1265
= 1266 447
imp 1263 1267
imp 418 1268
all 1269
+ 456 401
+ 439 1271
+ 1272 1096
= 1273 8
+ 55 1272
+ 51 1096
+ 1275 1276
= 1277 217
imp 1274 1278
imp 452 1279
all 1280
all 1281
* 54 206
+ 1283 401
+ 456 1284
+ 1285 96
= 1286 8
+ 55 1285
+ 1288 475
= 1289 217
imp 1287 1290
imp 452 1291
all 1292
all 1293
all 1294
spec 491 403 504
spec 1295 1074 1296
spec 1282 54 1297
spec 1270 403 1298
spec 1259 0 1299
mp 418 1300 510
+ 402 846
= 1302 402
+ 426 852
= 1304 426
+ 519 1119
= 1306 519
imp 1305 1307
imp 418 1308
+ 1260 862
= 1310 8
+ 55 1260
+ 1312 1124
= 1313 447
imp 1311 1314
imp 418 1315
all 1316
+ 1271 873
= 1318 8
+ 55 1271
+ 1320 1130
= 1321 217
imp 1319 1322
imp 452 1323
all 1324
all 1325
+ 1284 96
= 1327 8
+ 55 1284
+ 1329 475
= 1330 217
imp 1328 1331
imp 452 1332
all 1333
all 1334
all 1335
spec 491 402 504
spec 1336 846 1337
spec 1326 54 1338
spec 1317 402 1339
spec 1309 8 1340
mp 418 1341 510
+ 565 942
= 1343 565
imp 559 1344
imp 418 1345
= 1343 447
imp 569 1347
imp 418 1348
all 1349
= 1343 217
imp 569 1351
imp 452 1352
all 1353
all 1354
+ 565 475
= 1356 217
imp 581 1357
imp 452 1358
all 1359
all 1360
all 1361
spec 491 401 504
spec 1362 1 1363
spec 1355 54 1364
spec 1350 401 1365
spec 1346 20 1366
mp 418 1367 510
mp 559 1368 619
mp 1303 1342 1369
mp 1252 1301 1370
= 1 1249
= 390 404
+ 399 427
= 332 1374
= 1 0
+ 1374 0
= 397 1377
imp 1376 1378
imp 1375 1379
= 354 8
+ 354 1
= 1382 11
imp 1376 1383
imp 1381 1384
all 1385
= 375 8
+ 375 20
= 1388 11
imp 187 1389
imp 1387 1390
all 1391
all 1392
spec 194 390 283
spec 1393 1 1394
spec 1386 404 1395
spec 1380 1249 1396
= 332 0
+ 54 339
+ 54 331
= 1400 0
+ 400 54
+ 399 1402
+ 55 1403
+ 845 1404
+ 654 1403
= 1406 403
+ 422 54
+ 400 1408
+ 661 1409
= 1410 427
+ 55 1409
+ 856 1412
= 1413 432
imp 1411 1414
imp 561 1415
+ 439 54
+ 422 1417
+ 672 1418
= 1419 8
+ 55 1418
+ 866 1421
= 1422 447
imp 1420 1423
imp 561 1424
all 1425
+ 456 54
+ 439 1427
+ 684 1428
= 1429 8
+ 55 1428
+ 877 1431
= 1432 217
imp 1430 1433
imp 574 1434
all 1435
all 1436
spec 1112 1403 1113
spec 1437 54 1438
spec 1426 403 1439
spec 1416 0 1440
mp 561 1441 617
+ 651 1402
= 1443 402
+ 659 1408
= 1445 426
+ 55 1408
+ 718 1447
= 1448 519
imp 1446 1449
imp 561 1450
+ 670 1417
= 1452 8
+ 55 1417
+ 726 1454
= 1455 447
imp 1453 1456
imp 561 1457
all 1458
+ 682 1427
= 1460 8
+ 55 1427
+ 735 1462
= 1463 217
imp 1461 1464
imp 574 1465
all 1466
all 1467
spec 935 1402 936
spec 1468 54 1469
spec 1459 402 1470
spec 1451 8 1471
mp 561 1472 617
+ 55 54
+ 762 1474
= 1475 565
imp 759 1476
imp 561 1477
= 1475 447
imp 767 1479
imp 561 1480
all 1481
= 1475 217
imp 767 1483
imp 574 1484
all 1485
all 1486
+ 762 582
= 1488 217
imp 780 1489
imp 574 1490
all 1491
all 1492
all 1493
spec 598 54 611
spec 1494 54 1495
spec 1487 54 1496
spec 1482 401 1497
spec 1478 20 1498
mp 561 1499 617
mp 759 1500 812
mp 1444 1473 1501
mp 1407 1442 1502
= 339 1404
= 331 0
= 1400 969
imp 1505 1506
imp 968 1507
= 353 0
+ 54 353
= 1510 11
imp 1509 1511
imp 973 1512
all 1513
spec 982 339 983
spec 1514 845 1515
spec 1508 1404 1516
mp 966 1517 1019
+ 51 1403
+ 1519 1075
+ 1403 1074
= 1521 1403
+ 1409 1079
= 1523 1409
+ 51 1409
+ 1525 1082
= 1526 1412
imp 1524 1527
imp 561 1528
+ 1418 1087
= 1530 8
+ 51 1418
+ 1532 1090
= 1533 447
imp 1531 1534
imp 561 1535
all 1536
+ 1428 1096
= 1538 8
+ 51 1428
+ 1540 1099
= 1541 217
imp 1539 1542
imp 574 1543
all 1544
all 1545
+ 1283 54
+ 456 1547
+ 1548 96
= 1549 8
+ 51 1548
+ 1551 582
= 1552 217
imp 1550 1553
imp 574 1554
all 1555
all 1556
all 1557
spec 598 1403 611
spec 1558 1074 1559
spec 1546 54 1560
spec 1537 1403 1561
spec 1529 0 1562
mp 561 1563 617
+ 1402 846
= 1565 1402
+ 1408 852
= 1567 1408
+ 1447 1119
= 1569 1447
imp 1568 1570
imp 418 1571
+ 1417 862
= 1573 8
+ 1454 1124
= 1575 447
imp 1574 1576
imp 418 1577
all 1578
+ 1427 873
= 1580 8
+ 1462 1130
= 1582 217
imp 1581 1583
imp 452 1584
all 1585
all 1586
+ 1547 96
= 1588 8
+ 55 1547
+ 1590 475
= 1591 217
imp 1589 1592
imp 452 1593
all 1594
all 1595
all 1596
spec 491 1402 504
spec 1597 846 1598
spec 1587 54 1599
spec 1579 1402 1600
spec 1572 8 1601
mp 418 1602 510
+ 1474 942
= 1604 1474
imp 418 1605
imp 418 1606
= 1604 447
imp 947 1608
imp 418 1609
all 1610
= 1604 217
imp 947 1612
imp 452 1613
all 1614
all 1615
+ 1474 475
= 1617 217
imp 780 1618
imp 452 1619
all 1620
all 1621
all 1622
spec 491 54 504
spec 1623 1 1624
spec 1616 54 1625
spec 1611 54 1626
spec 1607 20 1627
mp 418 1628 510
mp 418 1629 510
mp 1566 1603 1630
mp 1522 1564 1631
= 338 1519
+ 410 1409
= 330 1634
+ 1634 0
= 331 1636
imp 88 1637
imp 1635 1638
= 352 8
= 353 11
imp 187 1641
imp 1640 1642
all 1643
= 373 8
+ 373 20
= 1646 11
imp 187 1647
imp 1645 1648
all 1649
all 1650
spec 194 338 283
spec 1651 0 1652
spec 1644 1519 1653
spec 1639 1075 1654
= 330 0
+ 410 1402
+ 51 1657
+ 1658 848
+ 1657 847
= 1660 1403
+ 199 1408
+ 1662 853
= 1663 1409
+ 51 1662
+ 1665 857
= 1666 1525
imp 1664 1667
imp 761 1668
+ 419 1417
+ 1670 863
= 1671 8
+ 51 1670
+ 1673 867
= 1674 768
imp 1672 1675
imp 761 1676
all 1677
+ 436 1427
+ 1679 874
= 1680 8
+ 51 1679
+ 1682 878
= 1683 217
imp 1681 1684
imp 773 1685
all 1686
all 1687
+ 453 1547
+ 1689 96
= 1690 8
+ 51 1689
+ 1692 475
= 1693 217
imp 1691 1694
imp 773 1695
all 1696
all 1697
all 1698
spec 795 1657 796
spec 1699 847 1700
spec 1688 1 1701
spec 1678 1403 1702
spec 1669 0 1703
mp 761 1704 802
+ 51 1408
+ 1706 906
= 1707 1447
imp 1568 1708
imp 561 1709
+ 51 1417
+ 1711 913
= 1712 447
imp 1574 1713
imp 561 1714
all 1715
+ 51 1427
+ 1717 921
= 1718 217
imp 1581 1719
imp 574 1720
all 1721
all 1722
+ 51 1547
+ 1724 582
= 1725 217
imp 1589 1726
imp 574 1727
all 1728
all 1729
all 1730
spec 598 1402 611
spec 1731 846 1732
spec 1723 54 1733
spec 1716 1402 1734
spec 1710 8 1735
mp 561 1736 617
mp 1566 1737 1630
mp 1661 1705 1738
= 130 1658
+ 410 1662
= 242 1741
+ 1741 0
= 330 1743
imp 187 1744
imp 1742 1745
= 352 11
imp 627 1747
imp 831 1748
all 1749
= 232 8
+ 232 20
= 1752 11
imp 187 1753
imp 1751 1754
all 1755
all 1756
spec 194 130 283
spec 1757 8 1758
spec 1750 1658 1759
spec 1746 848 1760
= 242 0
= 779 0
+ 845 413
+ 654 412
= 1765 1657
+ 661 424
= 1767 1662
+ 856 430
= 1769 1665
imp 1768 1770
imp 761 1771
+ 672 441
= 1773 8
+ 866 445
= 1775 768
imp 1774 1776
imp 761 1777
all 1778
+ 684 458
= 1780 8
+ 877 462
= 1782 217
imp 1781 1783
imp 773 1784
all 1785
all 1786
spec 895 412 896
spec 1787 1 1788
spec 1779 1657 1789
spec 1772 0 1790
mp 761 1791 802
+ 651 411
= 1793 1402
+ 659 423
= 1795 1408
+ 718 517
= 1797 1706
imp 1796 1798
imp 761 1799
+ 670 440
= 1801 8
+ 726 526
= 1803 768
imp 1802 1804
imp 761 1805
all 1806
+ 682 457
= 1808 8
+ 735 535
= 1810 217
imp 1809 1811
imp 773 1812
all 1813
all 1814
spec 1143 411 1144
spec 1815 1 1816
spec 1807 1402 1817
spec 1800 8 1818
mp 761 1819 802
+ 762 563
= 1821 1474
imp 418 1822
imp 561 1823
= 1821 447
imp 947 1825
imp 561 1826
all 1827
= 1821 217
imp 947 1829
imp 574 1830
all 1831
all 1832
spec 1494 1 1495
spec 1833 54 1834
spec 1828 54 1835
spec 1824 20 1836
mp 561 1837 617
mp 418 1838 510
mp 1794 1820 1839
mp 1766 1792 1840
= 779 969
imp 627 1842
imp 968 1843
+ 54 111
= 1845 11
imp 633 1846
imp 973 1847
all 1848
spec 982 20 983
spec 1849 845 1850
spec 1844 413 1851
mp 966 1852 1019
mp 623 1853 1243
subst 1763 1764 1658 1841 1854
spec 197 20 283
subst 1762 843 1658 1855 1856
mp 1740 1761 1857
mp 965 1858 1067
subst 1656 1659 1519 1739 1859
mp 1633 1655 1860
mp 1152 1861 1193
subst 1505 1520 1404 1632 1862
mp 1504 1518 1863
subst 1401 1405 404 1503 1864
spec 197 339 283
subst 1398 1399 404 1865 1866
mp 1373 1397 1867
= 1 1074
= 1 989
imp 1376 1870
spec 203 1 992
spec 1871 1074 1872
= 1 846
= 1 200
imp 1376 1875
spec 1001 1 1002
spec 1876 846 1877
= 1 1
= 1 998
imp 1376 1880
spec 1011 1 1012
spec 1881 1 1882
refl 1
law 1884
mp 1879 1883 1885
mp 1874 1878 1886
mp 1869 1873 1887
mp 1372 1868 1888
subst 398 1250 404 1371 1889
subst 398 404 389 1248 1890
mp 395 396 1891
intro 1892
mp 351 393 1893
+ 341 0
= 1895 330
imp 1896 83
all 1897
imp 1898 83
+ 356 0
= 1900 352
imp 1901 83
all 1902
imp 1903 83
+ 352 8
= 362 1905
imp 1906 83
all 1907
imp 1908 83
imp 325 1909
imp 1904 1910
+ 638 0
= 1912 373
imp 1913 83
all 1914
imp 1915 83
+ 640 0
+ 373 8
= 1917 1918
imp 1919 83
all 1920
imp 1921 83
imp 92 1922
imp 1916 1923
all 1924
+ 232 288
+ 1926 0
= 1927 96
imp 1928 83
all 1929
imp 1930 83
+ 1926 20
+ 1932 0
= 1933 119
imp 1934 83
all 1935
imp 1936 83
imp 92 1937
imp 1931 1938
all 1939
all 1940
spec 128 388 283
spec 1941 338 1942
spec 1925 20 1943
spec 1911 0 1944
= 131 242
imp 1946 83
all 1947
imp 1948 83
= 243 288
imp 1950 83
all 1951
imp 1952 83
+ 288 8
= 1900 1954
imp 1955 83
all 1956
imp 1957 83
imp 166 1958
imp 1953 1959
+ 288 0
= 1961 232
imp 1962 83
all 1963
imp 1964 83
+ 832 0
+ 232 8
= 1966 1967
imp 1968 83
all 1969
imp 1970 83
imp 92 1971
imp 1965 1972
all 1973
+ 232 0
= 1975 96
imp 1976 83
all 1977
imp 1978 83
+ 1752 0
= 1980 119
imp 1981 83
all 1982
imp 1983 83
imp 92 1984
imp 1979 1985
all 1986
all 1987
spec 128 9 283
spec 1988 130 1989
spec 1974 147 1990
spec 1960 8 1991
mp 1949 1992 283
mp 178 1993 283
mp 1899 1945 1994
mp 105 1995 283
mp 347 1894 1996
mp 337 340 1997
intro 1998
mp 321 329 1999
mp 287 283 2000
+ 119 20
s 2002
+ 2003 0
= 2004 2002
imp 2005 83
all 2006
imp 2007 83
spec 143 29 283
+ 20 242
+ 2010 8
+ 2011 0
= 2012 2002
imp 2013 83
all 2014
imp 2015 83
= 2004 2011
imp 2017 83
all 2018
imp 2019 83
+ 117 96
s 2021
+ 2022 0
+ 96 288
+ 2024 20
= 2023 2025
imp 2026 83
all 2027
imp 2028 83
+ 2025 0
= 2030 8
imp 2031 83
all 2032
imp 2033 83
= 2023 8
imp 2035 83
all 2036
imp 2037 83
imp 2034 2038
imp 2029 2039
+ 207 96
+ 2041 111
s 2042
+ 2043 0
= 2044 20
imp 2045 83
all 2046
imp 2047 83
= 2044 8
imp 2049 83
all 2050
imp 2051 83
imp 92 2052
imp 2048 2053
all 2054
+ 8 130
+ 2056 0
s 29
spec 109 2058 283
spec 2055 2057 2059
spec 2040 29 2060
+ 2058 1
= 2062 2057
spec 2018 1 283
+ 2003 1
= 2065 0
+ 400 672
+ 399 2067
+ 55 2068
= 0 2011
= 2011 0
+ 51 2068
+ 199 1087
+ 410 2073
+ 55 2074
+ 2072 2075
+ 2068 2074
= 2077 2068
+ 422 684
+ 400 2079
+ 419 1096
+ 199 2081
+ 2080 2082
= 2083 2080
+ 51 2080
+ 55 2082
+ 2085 2086
+ 55 2080
= 2087 2088
imp 2084 2089
imp 561 2090
+ 439 885
+ 422 2092
+ 469 1
+ 453 2094
+ 436 2095
+ 419 2096
+ 2093 2097
= 2098 8
+ 51 2093
+ 55 2097
+ 2100 2101
= 2102 447
imp 2099 2103
imp 561 2104
all 2105
v n7
* 1 2107
+ 2108 54
+ 469 2109
+ 456 2110
+ 439 2111
+ 2108 1
+ 469 2113
+ 453 2114
+ 436 2115
+ 2112 2116
= 2117 8
+ 51 2112
+ 55 2116
+ 2119 2120
= 2121 217
imp 2118 2122
imp 574 2123
all 2124
all 2125
v n8
* 1 2127
+ 2128 54
+ 2108 2129
+ 1283 2130
+ 456 2131
+ 2132 96
= 2133 8
+ 51 2132
+ 2135 582
= 2136 217
imp 2134 2137
imp 574 2138
all 2139
all 2140
all 2141
spec 598 2068 611
spec 2142 2074 2143
spec 2126 54 2144
spec 2106 2068 2145
spec 2091 0 2146
mp 561 2147 617
+ 2067 2073
= 2149 2067
+ 2079 2081
= 2151 2079
+ 55 2079
+ 51 2081
+ 2153 2154
= 2155 2153
imp 2152 2156
imp 418 2157
+ 2092 2096
= 2159 8
+ 55 2092
+ 51 2096
+ 2161 2162
= 2163 447
imp 2160 2164
imp 418 2165
all 2166
+ 2111 2115
= 2168 8
+ 55 2111
+ 51 2115
+ 2170 2171
= 2172 217
imp 2169 2173
imp 452 2174
all 2175
all 2176
+ 2131 96
= 2178 8
+ 55 2131
+ 2180 475
= 2181 217
imp 2179 2182
imp 452 2183
all 2184
all 2185
all 2186
spec 491 2067 504
spec 2187 2073 2188
spec 2177 54 2189
spec 2167 2067 2190
spec 2158 8 2191
mp 418 2192 510
= 1088 672
= 1097 684
+ 688 1276
= 2196 688
imp 2195 2197
imp 418 2198
+ 885 2095
= 2200 8
+ 55 885
+ 51 2095
+ 2202 2203
= 2204 447
imp 2201 2205
imp 418 2206
all 2207
+ 2110 2114
= 2209 8
+ 55 2110
+ 51 2114
+ 2211 2212
= 2213 217
imp 2210 2214
imp 452 2215
all 2216
all 2217
+ 2130 96
= 2219 8
+ 55 2130
+ 2221 475
= 2222 217
imp 2220 2223
imp 452 2224
all 2225
all 2226
all 2227
spec 491 672 504
spec 2228 1087 2229
spec 2218 54 2230
spec 2208 672 2231
spec 2199 20 2232
mp 418 2233 510
= 911 670
= 919 682
= 1131 735
imp 2236 2237
imp 761 2238
+ 695 2094
= 2240 8
+ 51 2094
+ 928 2242
= 2243 768
imp 2241 2244
imp 761 2245
all 2246
+ 2109 2113
= 2248 8
+ 51 2109
+ 51 2113
+ 2250 2251
= 2252 217
imp 2249 2253
imp 773 2254
all 2255
all 2256
+ 2129 96
= 2258 8
+ 51 2129
+ 2260 475
= 2261 217
imp 2259 2262
imp 773 2263
all 2264
all 2265
all 2266
spec 795 670 796
spec 2267 862 2268
spec 2257 1 2269
spec 2247 670 2270
spec 2239 96 2271
mp 761 2272 802
spec 946 111 959
mp 761 2274 802
mp 418 2275 510
mp 2235 2273 2276
mp 2194 2234 2277
mp 2150 2193 2278
mp 2078 2148 2279
= 0 2075
= 2056 2072
+ 410 2080
= 2010 2283
+ 2283 0
= 2011 2285
imp 88 2286
imp 2284 2287
= 2024 8
= 2025 11
imp 187 2290
imp 2289 2291
all 2292
+ 111 232
= 2294 8
+ 2294 20
= 2296 11
imp 187 2297
imp 2295 2298
all 2299
all 2300
spec 194 2056 283
spec 2301 0 2302
spec 2293 2072 2303
spec 2288 2075 2304
= 2010 0
+ 399 2073
+ 51 2307
+ 410 2067
+ 51 2309
+ 2308 2310
+ 2307 2309
= 2312 2068
+ 400 2081
+ 199 2079
+ 2314 2315
= 2316 2080
+ 51 2314
+ 51 2315
+ 2318 2319
= 2320 2085
imp 2317 2321
imp 761 2322
+ 422 2096
+ 419 2092
+ 2324 2325
= 2326 8
+ 51 2324
+ 51 2325
+ 2328 2329
= 2330 768
imp 2327 2331
imp 761 2332
all 2333
+ 439 2115
+ 436 2111
+ 2335 2336
= 2337 8
+ 51 2335
+ 51 2336
+ 2339 2340
= 2341 217
imp 2338 2342
imp 773 2343
all 2344
all 2345
+ 2128 1
+ 2108 2347
+ 469 2348
+ 456 2349
+ 2350 96
= 2351 8
+ 51 2350
+ 2353 475
= 2354 217
imp 2352 2355
imp 773 2356
all 2357
all 2358
all 2359
spec 795 2307 796
spec 2360 2309 2361
spec 2346 1 2362
spec 2334 2068 2363
spec 2323 0 2364
mp 761 2365 802
+ 2073 2067
= 2367 2067
+ 2081 2079
= 2369 2079
+ 55 2081
+ 51 2079
+ 2371 2372
= 2373 2153
imp 2370 2374
imp 418 2375
+ 2096 2092
= 2377 8
+ 55 2096
+ 51 2092
+ 2379 2380
= 2381 447
imp 2378 2382
imp 418 2383
all 2384
+ 2115 2111
= 2386 8
+ 55 2115
+ 51 2111
+ 2388 2389
= 2390 217
imp 2387 2391
imp 452 2392
all 2393
all 2394
+ 2349 96
= 2396 8
+ 55 2349
+ 2398 475
= 2399 217
imp 2397 2400
imp 452 2401
all 2402
all 2403
all 2404
spec 491 2073 504
spec 2405 2067 2406
spec 2395 54 2407
spec 2385 2067 2408
spec 2376 8 2409
mp 418 2410 510
+ 1087 672
= 2412 672
+ 1096 684
= 2414 684
+ 1276 688
= 2416 688
imp 2415 2417
imp 561 2418
+ 2095 885
= 2420 8
+ 2203 2202
= 2422 447
imp 2421 2423
imp 561 2424
all 2425
+ 2114 2110
= 2427 8
+ 2212 2211
= 2429 217
imp 2428 2430
imp 574 2431
all 2432
all 2433
+ 2348 96
= 2435 8
+ 51 2348
+ 2437 582
= 2438 217
imp 2436 2439
imp 574 2440
all 2441
all 2442
all 2443
spec 598 1087 611
spec 2444 672 2445
spec 2434 54 2446
spec 2426 672 2447
spec 2419 20 2448
mp 561 2449 617
+ 862 670
= 2451 670
+ 873 682
= 2453 682
+ 1130 735
= 2455 735
imp 2454 2456
imp 761 2457
+ 2094 695
= 2459 8
+ 2242 928
= 2461 768
imp 2460 2462
imp 761 2463
all 2464
+ 2113 2109
= 2466 8
+ 2251 2250
= 2468 217
imp 2467 2469
imp 773 2470
all 2471
all 2472
+ 2347 96
= 2474 8
+ 51 2347
+ 2476 475
= 2477 217
imp 2475 2478
imp 773 2479
all 2480
all 2481
all 2482
spec 795 862 796
spec 2483 670 2484
spec 2473 1 2485
spec 2465 670 2486
spec 2458 96 2487
mp 761 2488 802
+ 942 762
= 2490 762
imp 561 2491
imp 761 2492
= 560 8
= 2490 768
imp 2494 2495
imp 761 2496
all 2497
= 2490 217
imp 2494 2499
imp 773 2500
all 2501
all 2502
+ 1 96
= 2504 8
+ 942 475
= 2506 217
imp 2505 2507
imp 773 2508
all 2509
all 2510
all 2511
spec 795 1 796
spec 2512 54 2513
spec 2503 1 2514
spec 2498 54 2515
spec 2493 111 2516
mp 761 2517 802
mp 561 2518 617
mp 2452 2489 2519
mp 2413 2450 2520
mp 2368 2411 2521
mp 2313 2366 2522
= 130 2310
= 8 2308
+ 410 2314
= 20 2526
+ 2526 0
= 2010 2528
imp 1762 2529
imp 2527 2530
= 288 0
= 2024 11
imp 2532 2533
imp 186 2534
all 2535
= 111 8
= 117 11
imp 187 2538
imp 2537 2539
all 2540
all 2541
spec 194 8 283
spec 2542 130 2543
spec 2536 2308 2544
spec 2531 2310 2545
= 0 2526
= 2526 0
+ 1 2307
+ 1 2314
= 2550 5
= 2314 0
+ 8 2073
+ 20 2081
= 2554 28
= 2081 0
+ 1 1087
+ 1 1096
= 2558 5
= 1096 0
+ 1 862
+ 1 873
= 2562 5
= 873 0
= 873 2
spec 52 111 283
refl 862
law 2567
subst 2565 436 1 2566 2568
subst 2564 760 1 1038 2569
refl 2561
law 2571
subst 2563 862 1 2570 2572
+ 0 873
= 1096 2574
spec 52 96 283
refl 1087
law 2577
subst 2575 419 1 2576 2578
subst 2560 2561 760 2573 2579
subst 2560 760 1 1038 2580
refl 2557
law 2582
subst 2559 1087 1 2581 2583
+ 0 1096
= 2081 2585
refl 2073
law 2587
subst 2586 199 1 1040 2588
subst 2556 2557 760 2584 2589
subst 2556 760 1 1038 2590
refl 2553
law 2592
subst 2555 2073 1 2591 2593
+ 0 2081
= 2314 2595
refl 2307
law 2597
subst 2596 399 8 1050 2598
subst 2552 2553 1030 2594 2599
subst 2552 1030 8 1032 2600
refl 2549
law 2602
subst 2551 2307 8 2601 2603
+ 0 2314
= 2526 2605
refl 2308
law 2607
subst 2606 51 1 1061 2608
subst 2548 2549 1024 2604 2609
subst 2548 1024 8 1025 2610
subst 2547 2308 8 2611 2608
mp 2525 2546 2612
+ 199 672
+ 410 2614
+ 51 2615
+ 400 1087
+ 410 2617
+ 51 2618
+ 2616 2619
+ 2615 2618
= 2621 2309
+ 419 684
+ 199 2623
+ 422 1096
+ 199 2625
+ 2624 2626
= 2627 2315
+ 51 2624
+ 51 2626
+ 2629 2630
= 2631 2319
imp 2628 2632
imp 761 2633
+ 436 885
+ 419 2635
+ 439 2095
+ 419 2637
+ 2636 2638
= 2639 8
+ 51 2636
+ 51 2638
+ 2641 2642
= 2643 768
imp 2640 2644
imp 761 2645
all 2646
+ 453 2110
+ 436 2648
+ 456 2114
+ 436 2650
+ 2649 2651
= 2652 8
+ 51 2649
+ 51 2651
+ 2654 2655
= 2656 217
imp 2653 2657
imp 773 2658
all 2659
all 2660
+ 469 2130
+ 453 2662
+ 2663 96
= 2664 8
+ 51 2663
+ 2666 475
= 2667 217
imp 2665 2668
imp 773 2669
all 2670
all 2671
all 2672
spec 795 2615 796
spec 2673 2618 2674
spec 2661 1 2675
spec 2647 2309 2676
spec 2634 0 2677
mp 761 2678 802
+ 2614 2617
= 2680 2067
+ 2623 2625
= 2682 2079
+ 51 2623
+ 51 2625
+ 2684 2685
= 2686 2372
imp 2683 2687
imp 761 2688
+ 2635 2637
= 2690 8
+ 51 2635
+ 51 2637
+ 2692 2693
= 2694 768
imp 2691 2695
imp 761 2696
all 2697
+ 2648 2650
= 2699 8
+ 51 2648
+ 51 2650
+ 2701 2702
= 2703 217
imp 2700 2704
imp 773 2705
all 2706
all 2707
+ 2662 96
= 2709 8
+ 51 2662
+ 2711 475
= 2712 217
imp 2710 2713
imp 773 2714
all 2715
all 2716
all 2717
spec 795 2614 796
spec 2718 2617 2719
spec 2708 1 2720
spec 2698 2067 2721
spec 2689 8 2722
mp 761 2723 802
= 1100 688
imp 2195 2725
imp 561 2726
+ 55 2095
+ 888 2728
= 2729 447
imp 2201 2730
imp 561 2731
all 2732
+ 51 2110
+ 55 2114
+ 2734 2735
= 2736 217
imp 2210 2737
imp 574 2738
all 2739
all 2740
+ 51 2130
+ 2742 582
= 2743 217
imp 2220 2744
imp 574 2745
all 2746
all 2747
all 2748
spec 598 672 611
spec 2749 1087 2750
spec 2741 54 2751
spec 2733 672 2752
spec 2727 20 2753
mp 561 2754 617
mp 2194 2755 2277
mp 2681 2724 2756
mp 2622 2679 2757
= 20 2619
= 54 2616
+ 410 2624
= 54 2761
+ 2761 0
= 779 2763
imp 627 2764
imp 2762 2765
spec 1849 2616 1850
spec 2766 2619 2767
= 54 2615
spec 991 2615 993
= 54 2614
spec 997 2614 1003
= 54 672
spec 1007 672 1013
= 54 670
= 54 1008
imp 988 2776
+ 453 0
= 8 2778
imp 88 2779
all 2780
spec 204 96 283
spec 2781 54 2782
spec 2777 670 2783
= 54 2778
imp 988 2785
+ 469 0
= 8 2787
imp 88 2788
all 2789
spec 204 111 283
spec 2790 54 2791
spec 2786 54 2792
mp 1005 2793 1016
mp 2775 2784 2794
mp 2773 2774 2795
mp 2771 2772 2796
mp 2769 2770 2797
mp 2760 2768 2798
+ 410 2626
= 0 2800
= 2800 0
+ 1 2618
+ 1 2626
= 2804 5
= 2626 0
+ 1 2617
+ 1 2625
= 2808 5
= 2625 0
+ 20 1087
+ 96 1096
= 2812 97
refl 2811
law 2814
subst 2813 1087 1 2581 2815
= 2625 2585
refl 2617
law 2818
subst 2817 400 20 1218 2819
subst 2810 2811 1214 2816 2820
subst 2810 1214 20 1216 2821
refl 2807
law 2823
subst 2809 2617 20 2822 2824
+ 0 2625
= 2626 2826
refl 2618
law 2828
subst 2827 410 1 1176 2829
subst 2806 2807 1204 2825 2830
subst 2806 1204 20 1205 2831
refl 2803
law 2833
subst 2805 2618 20 2832 2834
+ 0 2626
= 2800 2836
refl 2619
law 2838
subst 2837 51 1 1061 2839
subst 2802 2803 1204 2835 2840
subst 2802 1204 20 1205 2841
subst 2801 2619 20 2842 2839
mp 2759 2799 2843
subst 1763 2620 2310 2758 2844
subst 1762 843 2310 2845 1856
mp 2524 2613 2846
subst 2306 2311 2072 2523 2847
mp 2282 2305 2848
+ 399 2082
= 0 2850
= 2850 0
+ 0 2074
+ 8 2082
= 2854 11
= 2082 0
+ 1 2073
+ 1 2081
= 2858 5
refl 2857
law 2860
subst 2859 2073 1 2591 2861
= 2082 2595
refl 2074
law 2864
subst 2863 410 1 1176 2865
subst 2856 2857 760 2862 2866
subst 2856 760 1 1038 2867
refl 2853
law 2869
subst 2855 2074 1 2868 2870
+ 0 2082
= 2850 2872
refl 2075
law 2874
subst 2873 55 0 1187 2875
subst 2852 2853 2 2871 2876
subst 2852 2 0 1164 2877
subst 2851 2075 0 2878 2875
mp 2281 2849 2879
subst 2071 2076 2069 2280 2880
refl 2057
law 2882
subst 2070 2057 2069 2881 2883
+ 51 2074
+ 2069 2885
+ 51 2082
+ 2088 2887
= 2888 2088
imp 2084 2889
imp 418 2890
+ 55 2093
+ 51 2097
+ 2892 2893
= 2894 447
imp 2099 2895
imp 418 2896
all 2897
+ 55 2112
+ 51 2116
+ 2899 2900
= 2901 217
imp 2118 2902
imp 452 2903
all 2904
all 2905
+ 55 2132
+ 2907 475
= 2908 217
imp 2134 2909
imp 452 2910
all 2911
all 2912
all 2913
spec 491 2068 504
spec 2914 2074 2915
spec 2906 54 2916
spec 2898 2068 2917
spec 2891 0 2918
mp 418 2919 510
mp 2078 2920 2279
= 1 2885
= 2058 2069
+ 399 2080
= 2003 2924
+ 2924 0
= 2065 2926
imp 1376 2927
imp 2925 2928
= 2022 8
+ 2022 1
= 2931 11
imp 1376 2932
imp 2930 2933
all 2934
= 2043 8
+ 2043 20
= 2937 11
imp 187 2938
imp 2936 2939
all 2940
all 2941
spec 194 2058 283
spec 2942 1 2943
spec 2935 2069 2944
spec 2929 2885 2945
= 2003 0
+ 54 29
+ 54 2002
= 2949 0
+ 399 2617
+ 55 2951
+ 2616 2952
+ 2615 2951
= 2954 2068
+ 400 2625
+ 2624 2956
= 2957 2080
+ 55 2956
+ 2629 2959
= 2960 2088
imp 2958 2961
imp 561 2962
+ 422 2637
+ 2636 2964
= 2965 8
+ 55 2964
+ 2641 2967
= 2968 447
imp 2966 2969
imp 561 2970
all 2971
+ 439 2650
+ 2649 2973
= 2974 8
+ 55 2973
+ 2654 2976
= 2977 217
imp 2975 2978
imp 574 2979
all 2980
all 2981
+ 2666 582
= 2983 217
imp 2665 2984
imp 574 2985
all 2986
all 2987
all 2988
spec 598 2615 611
spec 2989 2951 2990
spec 2982 54 2991
spec 2972 2068 2992
spec 2963 0 2993
mp 561 2994 617
+ 55 2625
+ 2684 2996
= 2997 2153
imp 2683 2998
imp 561 2999
+ 55 2637
+ 2692 3001
= 3002 447
imp 2691 3003
imp 561 3004
all 3005
+ 55 2650
+ 2701 3007
= 3008 217
imp 2700 3009
imp 574 3010
all 3011
all 3012
+ 2711 582
= 3014 217
imp 2710 3015
imp 574 3016
all 3017
all 3018
all 3019
spec 598 2614 611
spec 3020 2617 3021
spec 3013 54 3022
spec 3006 2067 3023
spec 3000 8 3024
mp 561 3025 617
mp 2681 3026 2756
mp 2955 2995 3027
= 29 2952
= 2002 0
= 2949 2763
imp 3030 3031
imp 2762 3032
= 2021 0
+ 54 2021
= 3035 11
imp 3034 3036
imp 973 3037
all 3038
spec 982 29 983
spec 3039 2616 3040
spec 3033 2952 3041
mp 2760 3042 2798
+ 55 2618
+ 3044 2308
+ 2618 2307
= 3046 2951
+ 2626 2314
= 3048 2956
+ 55 2626
+ 3050 2318
= 3051 2959
imp 3049 3052
imp 418 3053
+ 2638 2324
= 3055 8
+ 55 2638
+ 3057 2328
= 3058 447
imp 3056 3059
imp 418 3060
all 3061
+ 2651 2335
= 3063 8
+ 55 2651
+ 3065 2339
= 3066 217
imp 3064 3067
imp 452 3068
all 3069
all 3070
+ 1283 2348
+ 453 3072
+ 3073 96
= 3074 8
+ 55 3073
+ 3076 475
= 3077 217
imp 3075 3078
imp 452 3079
all 3080
all 3081
all 3082
spec 491 2618 504
spec 3083 2307 3084
spec 3071 54 3085
spec 3062 2951 3086
spec 3054 0 3087
mp 418 3088 510
+ 2617 2073
= 3090 2617
+ 2625 2081
= 3092 2625
+ 2685 2371
= 3094 2996
imp 3093 3095
imp 561 3096
+ 2637 2096
= 3098 8
+ 2693 2379
= 3100 447
imp 3099 3101
imp 561 3102
all 3103
+ 2650 2115
= 3105 8
+ 2702 2388
= 3107 217
imp 3106 3108
imp 574 3109
all 3110
all 3111
+ 3072 96
= 3113 8
+ 51 3072
+ 3115 582
= 3116 217
imp 3114 3117
imp 574 3118
all 3119
all 3120
all 3121
spec 598 2617 611
spec 3122 2073 3123
spec 3112 54 3124
spec 3104 2617 3125
spec 3097 8 3126
mp 561 3127 617
+ 1087 1087
= 3129 1087
+ 1096 1096
= 3131 1096
+ 1099 1276
= 3133 1099
imp 3132 3134
imp 418 3135
+ 2095 2095
= 3137 8
+ 2728 2203
= 3139 447
imp 3138 3140
imp 418 3141
all 3142
+ 2114 2114
= 3144 8
+ 2735 2212
= 3146 217
imp 3145 3147
imp 452 3148
all 3149
all 3150
+ 55 2348
+ 3152 475
= 3153 217
imp 2436 3154
imp 452 3155
all 3156
all 3157
all 3158
spec 491 1087 504
spec 3159 1087 3160
spec 3151 54 3161
spec 3143 1087 3162
spec 3136 20 3163
mp 418 3164 510
+ 862 862
= 3166 862
+ 873 873
= 3168 873
+ 1130 1130
= 3170 1130
imp 3169 3171
imp 761 3172
+ 2094 2094
= 3174 8
+ 2242 2242
= 3176 768
imp 3175 3177
imp 761 3178
all 3179
+ 2113 2113
= 3181 8
+ 2251 2251
= 3183 217
imp 3182 3184
imp 773 3185
all 3186
all 3187
spec 2483 862 2484
spec 3188 1 3189
spec 3180 862 3190
spec 3173 96 3191
mp 761 3192 802
+ 942 942
= 3194 942
imp 761 3195
imp 761 3196
= 760 8
= 3194 768
imp 3198 3199
imp 761 3200
all 3201
= 3194 217
imp 3198 3203
imp 773 3204
all 3205
all 3206
spec 2512 1 2513
spec 3207 1 3208
spec 3202 1 3209
spec 3197 111 3210
mp 761 3211 802
mp 761 3212 802
mp 3167 3193 3213
mp 3130 3165 3214
mp 3091 3128 3215
mp 3047 3089 3216
= 28 3044
+ 399 2626
= 119 3219
+ 3219 0
= 2002 3221
imp 187 3222
imp 3220 3223
= 117 8
= 2021 11
imp 627 3226
imp 3225 3227
all 3228
= 2041 8
+ 2041 20
= 3231 11
imp 187 3232
imp 3230 3233
all 3234
all 3235
spec 194 28 283
spec 3236 8 3237
spec 3229 3044 3238
spec 3224 2308 3239
= 119 0
+ 2619 2075
+ 2618 2074
= 3243 2618
+ 2626 2082
= 3245 2626
+ 2630 2086
= 3247 3050
imp 3246 3248
imp 561 3249
+ 2638 2097
= 3251 8
+ 2642 2101
= 3253 447
imp 3252 3254
imp 561 3255
all 3256
+ 2651 2116
= 3258 8
+ 2655 2120
= 3260 217
imp 3259 3261
imp 574 3262
all 3263
all 3264
+ 51 3073
+ 3266 582
= 3267 217
imp 3075 3268
imp 574 3269
all 3270
all 3271
all 3272
spec 598 2618 611
spec 3273 2074 3274
spec 3265 54 3275
spec 3257 2618 3276
spec 3250 0 3277
mp 561 3278 617
+ 2685 2154
= 3280 2685
imp 3093 3281
imp 761 3282
+ 2693 2162
= 3284 768
imp 3099 3285
imp 761 3286
all 3287
+ 2702 2171
= 3289 217
imp 3106 3290
imp 773 3291
all 3292
all 3293
+ 3115 475
= 3295 217
imp 3114 3296
imp 773 3297
all 3298
all 3299
all 3300
spec 795 2617 796
spec 3301 2073 3302
spec 3294 1 3303
spec 3288 2617 3304
spec 3283 8 3305
mp 761 3306 802
mp 3091 3307 3215
mp 3244 3279 3308
= 96 2800
+ 2800 0
= 119 3311
imp 88 3312
imp 3310 3313
= 207 8
+ 207 20
= 3316 11
imp 187 3317
imp 3315 3318
all 3319
all 3320
spec 194 20 283
spec 3321 0 3322
spec 2541 2619 3323
spec 3314 2075 3324
mp 2759 3325 2843
mp 2281 3326 2879
subst 3241 3242 3044 3309 3327
mp 3218 3240 3328
mp 2525 3329 2612
subst 3030 3045 2952 3217 3330
mp 3029 3043 3331
subst 2950 2953 2069 3028 3332
spec 197 29 283
subst 2947 2948 2069 3333 3334
mp 2923 2946 3335
= 1 2074
spec 1871 2074 1872
= 1 2073
spec 1876 2073 1877
= 1 1087
spec 1881 1087 1882
= 1 862
= 1 1008
imp 1376 3344
spec 2781 1 2782
spec 3345 862 3346
= 1 2778
imp 1376 3348
spec 2790 1 2791
spec 3349 1 3350
mp 1879 3351 1885
mp 3343 3347 3352
mp 3341 3342 3353
mp 3339 3340 3354
mp 3337 3338 3355
mp 2922 3336 3356
subst 2066 2886 2069 2921 3357
subst 2066 2069 2057 2884 3358
mp 2063 2064 3359
intro 3360
mp 2020 2061 3361
+ 2010 0
= 3363 119
imp 3364 83
all 3365
imp 3366 83
+ 2024 0
= 3368 117
imp 3369 83
all 3370
imp 3371 83
+ 117 8
= 2030 3373
imp 3374 83
all 3375
imp 3376 83
imp 92 3377
imp 3372 3378
+ 2294 0
= 3380 2041
imp 3381 83
all 3382
imp 3383 83
+ 2296 0
+ 2041 8
= 3385 3386
imp 3387 83
all 3388
imp 3389 83
imp 92 3390
imp 3384 3391
all 3392
+ 207 237
+ 3394 0
= 3395 96
imp 3396 83
all 3397
imp 3398 83
+ 3394 20
+ 3400 0
= 3401 119
imp 3402 83
all 3403
imp 3404 83
imp 92 3405
imp 3399 3406
all 3407
all 3408
spec 128 2056 283
spec 3409 28 3410
spec 3393 0 3411
spec 3379 8 3412
= 243 8
imp 3414 83
all 3415
imp 3416 83
= 28 96
imp 3418 83
all 3419
imp 3420 83
= 97 111
imp 3422 83
all 3423
imp 3424 83
= 1961 8
imp 3426 83
all 3427
imp 3428 83
+ 111 8
= 3368 3430
imp 3431 83
all 3432
imp 3433 83
imp 3429 3434
imp 3425 3435
= 112 207
imp 3437 83
all 3438
imp 3439 83
+ 207 8
= 118 3441
imp 3442 83
all 3443
imp 3444 83
imp 92 3445
imp 3440 3446
all 3447
+ 3316 0
= 3449 119
imp 3450 83
all 3451
imp 3452 83
imp 92 3453
imp 254 3454
all 3455
all 3456
spec 128 8 283
spec 3457 20 3458
spec 3448 130 3459
spec 3436 0 3460
imp 187 105
spec 94 8 283
spec 3462 20 3463
mp 248 3464 283
mp 3421 3461 3465
imp 1762 3429
spec 94 130 283
spec 3467 0 3468
= 0 8
refl 0
law 3471
subst 3470 0 130 283 3472
mp 826 3469 3473
mp 3417 3466 3474
mp 3367 3413 3475
spec 94 0 283
spec 93 8 3477
refl 8
law 3479
subst 264 8 0 283 3480
mp 3470 3478 3481
mp 158 3476 3482
mp 2016 3362 3483
mp 2008 2009 3484
intro 3485
intro 3486
mp 307 283 283
intro 3488
intro 3489
mp 309 283 3490
intro 3491
dne 3492
imp 301 83
imp 3429 83
= 11 111
imp 3496 83
all 3497
imp 3498 83
imp 3495 3499
spec 184 20 283
spec 3500 20 3501
spec 143 20 283
= 243 242
imp 3504 83
all 3505
imp 3506 83
= 1961 288
imp 3508 83
all 3509
imp 3510 83
imp 3429 3429
imp 3511 3512
= 1975 20
imp 3514 83
all 3515
imp 3516 83
= 1975 8
imp 3518 83
all 3519
imp 3520 83
imp 92 3521
imp 3517 3522
all 3523
spec 109 130 283
spec 3524 130 3525
spec 3513 20 3526
+ 130 1
= 3528 130
spec 3505 1 283
+ 242 1
= 3531 0
= 0 242
refl 130
law 3534
subst 3533 130 2310 2846 3535
+ 2310 2885
+ 2309 2074
= 3538 2309
+ 2315 2082
= 3540 2315
+ 2319 2887
= 3542 2319
imp 3541 3543
imp 761 3544
+ 2325 2097
= 3546 8
+ 2329 2893
= 3548 768
imp 3547 3549
imp 761 3550
all 3551
+ 2336 2116
= 3553 8
+ 2340 2900
= 3555 217
imp 3554 3556
imp 773 3557
all 3558
all 3559
+ 453 2131
+ 3561 96
= 3562 8
+ 51 3561
+ 3564 475
= 3565 217
imp 3563 3566
imp 773 3567
all 3568
all 3569
all 3570
spec 795 2309 796
spec 3571 2074 3572
spec 3560 1 3573
spec 3552 2309 3574
spec 3545 0 3575
mp 761 3576 802
+ 2372 2154
= 3578 2372
imp 2152 3579
imp 761 3580
+ 2380 2162
= 3582 768
imp 2160 3583
imp 761 3584
all 3585
+ 2389 2171
= 3587 217
imp 2169 3588
imp 773 3589
all 3590
all 3591
+ 51 2131
+ 3593 475
= 3594 217
imp 2179 3595
imp 773 3596
all 3597
all 3598
all 3599
spec 795 2067 796
spec 3600 2073 3601
spec 3592 1 3602
spec 3586 2067 3603
spec 3581 8 3604
mp 761 3605 802
mp 2150 3606 2278
mp 3539 3577 3607
+ 410 2315
= 242 3609
+ 3609 0
= 3531 3611
imp 1376 3612
imp 3610 3613
+ 288 1
= 3615 11
imp 1376 3616
imp 831 3617
all 3618
spec 1757 1 1758
spec 3619 2310 3620
spec 3614 2885 3621
mp 2524 3622 2846
mp 2922 3623 3356
subst 3532 3537 2310 3608 3624
subst 3532 2310 130 3536 3625
mp 3529 3530 3626
intro 3627
mp 3507 3527 3628
mp 301 3629 283
mp 301 3503 3630
intro 3631
mp 3494 3502 3632
mp 306 3493 3633
mp 266 3487 3634
intro 3635
mp 293 283 283
intro 3637
intro 3638
mp 296 283 3639
intro 3640
dne 3641
mp 263 3642 283
mp 248 3636 3643
intro 3644
intro 3645
intro 3646
gen 3647
intro 3648
gen 3649
mp 316 2001 3650
intro 3651
mp 319 320 3652
intro 3653
intro 3654
= 11 96
imp 3656 83
all 3657
imp 3658 83
imp 3659 187
imp 105 3660
spec 173 8 283
spec 3661 0 3662
imp 178 83
spec 184 0 283
spec 183 8 3665
+ 8 20
s 3667
+ 3668 0
= 3669 3667
imp 3670 83
all 3671
imp 3672 83
spec 143 16 283
+ 20 9
+ 3675 0
= 3676 3667
imp 3677 83
all 3678
imp 3679 83
= 3669 3675
imp 3681 83
all 3682
imp 3683 83
+ 20 96
s 3685
+ 3686 0
+ 96 130
= 3687 3688
imp 3689 83
all 3690
imp 3691 83
+ 3688 0
= 3693 8
imp 3694 83
all 3695
imp 3696 83
= 3687 8
imp 3698 83
all 3699
imp 3700 83
imp 3697 3701
imp 3692 3702
+ 96 111
s 3704
+ 3705 0
= 3706 20
imp 3707 83
all 3708
imp 3709 83
= 3706 8
imp 3711 83
all 3712
imp 3713 83
imp 92 3714
imp 3710 3715
all 3716
+ 8 147
s 16
spec 109 3719 283
spec 3717 3718 3720
spec 3703 16 3721
+ 3719 1
= 3723 3718
spec 3682 1 283
+ 3668 1
= 3726 0
+ 55 652
= 0 3675
= 3675 0
+ 848 655
+ 847 654
= 3732 652
+ 853 661
= 3734 660
+ 857 665
+ 55 660
= 3736 3737
imp 3735 3738
imp 561 3739
+ 863 672
= 3741 8
+ 867 676
= 3743 447
imp 3742 3744
imp 561 3745
all 3746
+ 874 684
= 3748 8
+ 878 688
= 3750 217
imp 3749 3751
imp 574 3752
all 3753
all 3754
+ 456 2094
+ 3756 96
= 3757 8
+ 51 3756
+ 3759 582
= 3760 217
imp 3758 3761
imp 574 3762
all 3763
all 3764
all 3765
spec 598 847 611
spec 3766 654 3767
spec 3755 54 3768
spec 3747 652 3769
spec 3740 0 3770
mp 561 3771 617
+ 846 651
= 3773 651
+ 852 659
= 3775 659
+ 906 718
= 3777 717
imp 3776 3778
imp 418 3779
= 2451 8
+ 913 726
= 3782 447
imp 3781 3783
imp 418 3784
all 3785
= 2453 8
+ 921 735
= 3788 217
imp 3787 3789
imp 452 3790
all 3791
all 3792
+ 2094 96
= 3794 8
+ 55 2094
+ 3796 475
= 3797 217
imp 3795 3798
imp 452 3799
all 3800
all 3801
all 3802
spec 491 846 504
spec 3803 651 3804
spec 3793 54 3805
spec 3786 651 3806
spec 3780 8 3807
mp 418 3808 510
spec 2493 20 2516
mp 761 3810 802
mp 561 3811 617
mp 3774 3809 3812
mp 3733 3772 3813
= 20 1021
+ 1021 0
= 3675 3816
imp 820 3817
imp 3815 3818
= 3688 11
imp 826 3820
imp 186 3821
all 3822
spec 2542 147 2543
spec 3823 848 3824
spec 3819 655 3825
mp 965 3826 1067
mp 816 3827 1197
subst 3730 3731 3728 3814 3828
refl 3718
law 3830
subst 3729 3718 3728 3829 3831
+ 3728 1249
+ 652 1074
= 3834 652
+ 660 1079
= 3836 660
+ 3737 1255
= 3838 3737
imp 3837 3839
imp 418 3840
+ 671 1087
= 3842 8
+ 55 671
+ 3844 1265
= 3845 447
imp 3843 3846
imp 418 3847
all 3848
+ 683 1096
= 3850 8
+ 55 683
+ 3852 1276
= 3853 217
imp 3851 3854
imp 452 3855
all 3856
all 3857
+ 55 696
+ 3859 475
= 3860 217
imp 698 3861
imp 452 3862
all 3863
all 3864
all 3865
spec 491 652 504
spec 3866 1074 3867
spec 3858 54 3868
spec 3849 652 3869
spec 3841 0 3870
mp 418 3871 510
+ 717 1119
= 3873 717
imp 905 3874
imp 418 3875
+ 725 1124
= 3877 447
imp 912 3878
imp 418 3879
all 3880
+ 734 1130
= 3882 217
imp 920 3883
imp 452 3884
all 3885
all 3886
spec 751 846 752
spec 3887 54 3888
spec 3881 651 3889
spec 3876 8 3890
mp 418 3891 510
mp 903 3892 962
mp 3835 3872 3893
= 3719 3728
+ 399 660
= 3668 3896
+ 3896 0
= 3726 3898
imp 1376 3899
imp 3897 3900
= 3686 8
+ 3686 1
= 3903 11
imp 1376 3904
imp 3902 3905
all 3906
= 3705 8
+ 3705 20
= 3909 11
imp 187 3910
imp 3908 3911
all 3912
all 3913
spec 194 3719 283
spec 3914 1 3915
spec 3907 3728 3916
spec 3901 1249 3917
= 3668 0
+ 54 16
+ 54 3667
= 3921 0
+ 55 847
+ 845 3923
+ 55 853
+ 856 3925
= 3926 3737
imp 855 3927
imp 561 3928
+ 55 863
+ 866 3930
= 3931 447
imp 865 3932
imp 561 3933
all 3934
+ 55 874
+ 877 3936
= 3937 217
imp 876 3938
imp 574 3939
all 3940
all 3941
spec 1112 847 1113
spec 3942 54 3943
spec 3935 652 3944
spec 3929 0 3945
mp 561 3946 617
mp 851 3947 963
= 16 3923
= 3667 0
= 3921 969
imp 3950 3951
imp 968 3952
= 3685 0
+ 54 3685
= 3955 11
imp 3954 3956
imp 973 3957
all 3958
spec 982 16 983
spec 3959 845 3960
spec 3953 3923 3961
mp 966 3962 1019
+ 1075 848
+ 1074 847
= 3965 847
+ 1079 853
= 3967 853
+ 1082 857
= 3969 3925
imp 3968 3970
imp 418 3971
+ 1087 863
= 3973 8
+ 1090 867
= 3975 447
imp 3974 3976
imp 418 3977
all 3978
+ 1096 874
= 3980 8
+ 1099 878
= 3982 217
imp 3981 3983
imp 452 3984
all 3985
all 3986
+ 2095 96
= 3988 8
+ 2728 475
= 3990 217
imp 3989 3991
imp 452 3992
all 3993
all 3994
all 3995
spec 491 1074 504
spec 3996 847 3997
spec 3987 54 3998
spec 3979 847 3999
spec 3972 0 4000
mp 418 4001 510
+ 846 846
= 4003 846
+ 852 852
= 4005 852
+ 1119 906
= 4007 906
imp 4006 4008
imp 561 4009
= 3166 8
+ 1124 913
= 4012 447
imp 4011 4013
imp 561 4014
all 4015
= 3168 8
+ 1130 921
= 4018 217
imp 4017 4019
imp 574 4020
all 4021
all 4022
+ 2242 582
= 4024 217
imp 3795 4025
imp 574 4026
all 4027
all 4028
all 4029
spec 598 846 611
spec 4030 846 4031
spec 4023 54 4032
spec 4016 846 4033
spec 4010 8 4034
mp 561 4035 617
spec 3197 20 3210
mp 761 4037 802
mp 761 4038 802
mp 4004 4036 4039
mp 3966 4002 4040
= 8 1160
+ 1160 0
= 3667 4043
imp 187 4044
imp 4042 4045
= 3685 11
imp 627 4047
imp 40 4048
all 4049
spec 194 0 283
spec 193 8 4051
spec 4050 1075 4052
spec 4046 848 4053
mp 1152 4054 1193
mp 965 4055 1067
subst 3950 3964 3923 4041 4056
mp 3949 3963 4057
subst 3922 3924 3728 3948 4058
spec 197 16 283
subst 3919 3920 3728 4059 4060
mp 3895 3918 4061
mp 1372 4062 1888
subst 3727 3833 3728 3894 4063
subst 3727 3728 3718 3832 4064
mp 3724 3725 4065
intro 4066
mp 3684 3722 4067
= 3693 21
imp 4069 83
all 4070
imp 4071 83
imp 166 4072
imp 101 4073
spec 3457 0 3458
spec 126 147 4075
spec 4074 8 4076
mp 92 4077 283
mp 178 4078 283
mp 3680 4068 4079
mp 3673 3674 4080
intro 4081
mp 3664 3666 4082
mp 92 3663 4083
imp 3417 83
imp 4085 3659
spec 184 8 283
spec 4086 0 4087
s 21
+ 4089 0
= 4090 21
imp 4091 83
all 4092
imp 4093 83
spec 143 11 283
= 2057 21
imp 4096 83
all 4097
imp 4098 83
= 4090 2056
imp 4100 83
all 4101
imp 4102 83
s 188
+ 4104 0
= 4105 2010
imp 4106 83
all 4107
imp 4108 83
= 3363 8
imp 4110 83
all 4111
imp 4112 83
= 4105 8
imp 4114 83
all 4115
imp 4116 83
imp 4113 4117
imp 4109 4118
s 210
+ 4120 0
= 4121 20
imp 4122 83
all 4123
imp 4124 83
= 4121 8
imp 4126 83
all 4127
imp 4128 83
imp 92 4129
imp 4125 4130
all 4131
+ 0 9
spec 109 12 283
spec 4132 4133 4134
spec 4119 11 4135
+ 12 1
= 4137 4133
spec 4101 1 283
+ 4089 1
= 4140 0
= 0 2056
= 2056 0
+ 1075 653
+ 1074 652
= 4145 652
+ 1079 660
= 4147 660
+ 1082 664
= 4149 3737
imp 4148 4150
imp 418 4151
+ 1087 671
= 4153 8
+ 1090 675
= 4155 447
imp 4154 4156
imp 418 4157
all 4158
+ 1096 683
= 4160 8
+ 1099 687
= 4162 217
imp 4161 4163
imp 452 4164
all 4165
all 4166
spec 3996 652 3997
spec 4167 54 4168
spec 4159 652 4169
spec 4152 0 4170
mp 418 4171 510
+ 1119 717
= 4173 717
imp 3776 4174
imp 561 4175
+ 1124 725
= 4177 447
imp 3781 4178
imp 561 4179
all 4180
+ 1130 734
= 4182 217
imp 3787 4183
imp 574 4184
all 4185
all 4186
spec 4030 651 4031
spec 4187 54 4188
spec 4181 651 4189
spec 4176 8 4190
mp 561 4191 617
mp 3774 4192 3812
mp 4146 4172 4193
= 2056 4043
imp 826 4195
imp 4042 4196
= 2010 11
imp 1762 4198
imp 40 4199
all 4200
spec 193 9 4051
spec 4201 1075 4202
spec 4197 653 4203
mp 1152 4204 1193
mp 817 4205 1071
subst 4143 4144 3728 4194 4206
refl 4133
law 4208
subst 4142 4133 3728 4207 4209
= 12 3728
= 4089 3896
= 4140 3898
imp 1376 4213
imp 4212 4214
= 4104 8
+ 4104 1
= 4217 11
imp 1376 4218
imp 4216 4219
all 4220
= 4120 8
+ 4120 20
= 4223 11
imp 187 4224
imp 4222 4225
all 4226
all 4227
spec 194 12 283
spec 4228 1 4229
spec 4221 3728 4230
spec 4215 1249 4231
= 4089 0
+ 54 11
+ 54 21
= 4235 0
= 11 3923
= 21 0
= 4235 969
imp 4238 4239
imp 968 4240
= 188 0
+ 54 188
= 4243 11
imp 4242 4244
imp 973 4245
all 4246
spec 982 11 983
spec 4247 845 4248
spec 4241 3923 4249
mp 966 4250 1019
+ 848 1075
+ 847 1074
= 4253 847
+ 853 1079
= 4255 853
+ 857 1082
= 4257 3925
imp 4256 4258
imp 561 4259
+ 863 1087
= 4261 8
+ 867 1090
= 4263 447
imp 4262 4264
imp 561 4265
all 4266
+ 874 1096
= 4268 8
+ 878 1099
= 4270 217
imp 4269 4271
imp 574 4272
all 4273
all 4274
spec 3766 1074 3767
spec 4275 54 4276
spec 4267 847 4277
spec 4260 0 4278
mp 561 4279 617
+ 906 1119
= 4281 906
imp 4006 4282
imp 418 4283
+ 913 1124
= 4285 447
imp 4011 4286
imp 418 4287
all 4288
+ 921 1130
= 4290 217
imp 4017 4291
imp 452 4292
all 4293
all 4294
spec 3803 846 3804
spec 4295 54 4296
spec 4289 846 4297
spec 4284 8 4298
mp 418 4299 510
mp 4004 4300 4039
mp 4254 4280 4301
= 21 3816
imp 88 4303
imp 3815 4304
spec 2542 0 2543
spec 192 848 4306
spec 4305 1075 4307
mp 965 4308 1067
mp 1152 4309 1193
subst 4238 4252 3923 4302 4310
mp 4237 4251 4311
subst 4236 3924 3728 3948 4312
spec 197 11 283
subst 4233 4234 3728 4313 4314
mp 4211 4232 4315
mp 1372 4316 1888
subst 4141 3833 3728 3894 4317
subst 4141 3728 4133 4210 4318
mp 4138 4139 4319
intro 4320
mp 4103 4136 4321
imp 3417 3367
imp 3421 4323
+ 188 0
= 4325 3430
imp 4326 83
all 4327
imp 4328 83
imp 92 4329
imp 3425 4330
all 4331
spec 128 0 283
spec 127 8 4333
spec 4332 9 4334
spec 4324 0 4335
mp 158 4336 283
mp 166 4337 283
mp 4099 4322 4338
mp 4094 4095 4339
intro 4340
mp 182 4088 4341
mp 158 4084 4342
mp 88 283 4343
intro 4344
mp 3664 3666 283
mp 92 4345 4346
intro 4347
dne 4348
mp 178 3655 4349
intro 4350
mp 182 4088 283
mp 158 4351 4352
mp 282 283 4353
intro 4354
= 131 96
imp 4356 83
all 4357
imp 4358 83
= 1961 111
imp 4360 83
all 4361
imp 4362 83
= 8 96
imp 4363 4364
= 112 111
imp 4366 83
all 4367
imp 4368 83
= 8 242
imp 4369 4370
imp 4371 83
imp 4365 4372
imp 4373 83
= 1961 96
imp 4375 83
all 4376
imp 4377 83
= 0 96
imp 4378 4379
imp 3425 3533
imp 4381 83
imp 4380 4382
imp 4383 83
imp 4384 162
imp 4374 4385
imp 236 4386
all 4387
imp 292 4388
all 4389
imp 4390 83
imp 4359 4391
imp 4392 83
spec 280 8 283
imp 101 83
spec 327 8 328
+ 242 8
+ 4397 20
s 4398
+ 4399 0
= 4400 4398
imp 4401 83
all 4402
imp 4403 83
+ 131 8
spec 143 4405 283
+ 9 130
+ 4407 96
+ 4408 0
= 4409 4398
imp 4410 83
all 4411
imp 4412 83
= 4400 4408
imp 4414 83
all 4415
imp 4416 83
+ 832 96
s 4418
+ 4419 0
+ 130 242
+ 4421 111
= 4420 4422
imp 4423 83
all 4424
imp 4425 83
+ 4422 0
= 4427 8
imp 4428 83
all 4429
imp 4430 83
= 4420 8
imp 4432 83
all 4433
imp 4434 83
imp 4431 4435
imp 4426 4436
+ 232 96
+ 4438 111
s 4439
+ 4440 0
= 4441 20
imp 4442 83
all 4443
imp 4444 83
= 4441 8
imp 4446 83
all 4447
imp 4448 83
imp 92 4449
imp 4445 4450
all 4451
+ 147 9
+ 4453 20
s 4405
spec 109 4455 283
spec 4452 4454 4456
spec 4437 4405 4457
+ 4455 1
= 4459 4454
spec 4415 1 283
+ 4399 1
= 4462 0
= 0 4408
= 4408 0
= 4453 409
= 4407 625
= 4408 628
imp 627 4468
imp 4467 4469
= 4421 8
= 4422 11
imp 633 4472
imp 4471 4473
all 4474
+ 242 288
= 4476 8
+ 4476 20
= 4478 11
imp 187 4479
imp 4477 4480
all 4481
all 4482
spec 194 4453 283
spec 4483 20 4484
spec 4475 409 4485
spec 4470 413 4486
= 4407 0
+ 655 653
+ 654 652
= 4490 408
+ 661 660
= 4492 421
+ 665 664
= 4494 429
imp 4493 4495
imp 418 4496
+ 672 671
= 4498 8
+ 676 675
= 4500 447
imp 4499 4501
imp 418 4502
all 4503
+ 684 683
= 4505 8
+ 688 687
= 4507 217
imp 4506 4508
imp 452 4509
all 4510
all 4511
+ 2202 475
= 4513 217
imp 887 4514
imp 452 4515
all 4516
all 4517
all 4518
spec 491 654 504
spec 4519 652 4520
spec 4512 54 4521
spec 4504 408 4522
spec 4497 0 4523
mp 418 4524 510
+ 718 717
= 4526 516
imp 716 4527
imp 561 4528
+ 726 725
= 4530 447
imp 724 4531
imp 561 4532
all 4533
+ 735 734
= 4535 217
imp 733 4536
imp 574 4537
all 4538
all 4539
spec 935 651 936
spec 4540 54 4541
spec 4534 407 4542
spec 4529 8 4543
mp 561 4544 617
mp 714 4545 813
mp 4491 4525 4546
+ 399 661
= 9 4548
+ 4548 0
= 4407 4550
imp 826 4551
imp 4549 4552
= 130 8
= 4421 11
imp 1762 4555
imp 4554 4556
all 4557
= 330 11
imp 187 4559
imp 825 4560
all 4561
all 4562
spec 194 147 283
spec 4563 9 4564
spec 4558 655 4565
spec 4553 653 4566
mp 816 4567 1197
mp 817 4568 1071
subst 4488 4489 409 4547 4569
mp 4466 4487 4570
mp 623 4571 1243
subst 4465 414 404 622 4572
refl 4454
law 4574
subst 4464 4454 404 4573 4575
= 4455 404
= 4399 1374
= 4462 1377
imp 1376 4579
imp 4578 4580
= 4419 8
+ 4419 1
= 4583 11
imp 1376 4584
imp 4582 4585
all 4586
= 4440 8
+ 4440 20
= 4589 11
imp 187 4590
imp 4588 4591
all 4592
all 4593
spec 194 4455 283
spec 4594 1 4595
spec 4587 404 4596
spec 4581 1249 4597
= 4399 0
+ 54 4405
+ 54 4398
= 4601 0
= 4405 1404
= 4398 0
= 4601 969
imp 4604 4605
imp 968 4606
= 4418 0
+ 54 4418
= 4609 11
imp 4608 4610
imp 973 4611
all 4612
spec 982 4405 983
spec 4613 845 4614
spec 4607 1404 4615
mp 966 4616 1019
+ 55 1657
+ 4618 848
+ 55 1662
+ 4620 857
= 4621 1412
imp 1664 4622
imp 418 4623
+ 55 1670
+ 4625 867
= 4626 447
imp 1672 4627
imp 418 4628
all 4629
+ 55 1679
+ 4631 878
= 4632 217
imp 1681 4633
imp 452 4634
all 4635
all 4636
+ 55 1689
+ 4638 475
= 4639 217
imp 1691 4640
imp 452 4641
all 4642
all 4643
all 4644
spec 491 1657 504
spec 4645 847 4646
spec 4637 54 4647
spec 4630 1403 4648
spec 4624 0 4649
mp 418 4650 510
mp 1661 4651 1738
= 131 4618
+ 399 1662
= 4397 4654
+ 4654 0
= 4398 4656
imp 187 4657
imp 4655 4658
= 832 8
= 4418 11
imp 627 4661
imp 4660 4662
all 4663
= 4438 8
+ 4438 20
= 4666 11
imp 187 4667
imp 4665 4668
all 4669
all 4670
spec 194 131 283
spec 4671 8 4672
spec 4664 4618 4673
spec 4659 848 4674
= 4397 0
+ 1658 1075
+ 1657 1074
= 4678 1657
+ 1662 1079
= 4680 1662
+ 1665 1082
= 4682 4620
imp 4681 4683
imp 561 4684
+ 1670 1087
= 4686 8
+ 1673 1090
= 4688 447
imp 4687 4689
imp 561 4690
all 4691
+ 1679 1096
= 4693 8
+ 1682 1099
= 4695 217
imp 4694 4696
imp 574 4697
all 4698
all 4699
+ 1692 582
= 4701 217
imp 1691 4702
imp 574 4703
all 4704
all 4705
all 4706
spec 598 1657 611
spec 4707 1074 4708
spec 4700 54 4709
spec 4692 1657 4710
spec 4685 0 4711
mp 561 4712 617
+ 1706 1119
= 4714 1706
imp 1568 4715
imp 761 4716
+ 1711 1124
= 4718 768
imp 1574 4719
imp 761 4720
all 4721
+ 1717 1130
= 4723 217
imp 1581 4724
imp 773 4725
all 4726
all 4727
+ 1724 475
= 4729 217
imp 1589 4730
imp 773 4731
all 4732
all 4733
all 4734
spec 795 1402 796
spec 4735 846 4736
spec 4728 1 4737
spec 4722 1402 4738
spec 4717 8 4739
mp 761 4740 802
mp 1566 4741 1630
mp 4679 4713 4742
= 4397 1743
imp 88 4744
imp 1742 4745
spec 1757 0 1758
spec 836 1658 4747
spec 4746 1075 4748
mp 1740 4749 1857
mp 1152 4750 1193
subst 4676 4677 4618 4743 4751
mp 4653 4675 4752
mp 965 4753 1067
subst 4604 4619 1404 4652 4754
mp 4603 4617 4755
subst 4602 1405 404 1503 4756
spec 197 4405 283
subst 4599 4600 404 4757 4758
mp 4577 4598 4759
mp 1372 4760 1888
subst 4463 1250 404 1371 4761
subst 4463 404 4454 4576 4762
mp 4460 4461 4763
intro 4764
mp 4417 4458 4765
+ 4407 0
= 4767 4397
imp 4768 83
all 4769
imp 4770 83
+ 4421 0
= 4772 832
imp 4773 83
all 4774
imp 4775 83
+ 832 8
= 4427 4777
imp 4778 83
all 4779
imp 4780 83
imp 325 4781
imp 4776 4782
+ 4476 0
= 4784 4438
imp 4785 83
all 4786
imp 4787 83
+ 4478 0
+ 4438 8
= 4789 4790
imp 4791 83
all 4792
imp 4793 83
imp 92 4794
imp 4788 4795
all 4796
+ 288 232
+ 4798 0
= 4799 96
imp 4800 83
all 4801
imp 4802 83
+ 4798 20
+ 4804 0
= 4805 119
imp 4806 83
all 4807
imp 4808 83
imp 92 4809
imp 4803 4810
all 4811
all 4812
spec 128 4453 283
spec 4813 131 4814
spec 4797 20 4815
spec 4783 8 4816
= 10 242
imp 4818 83
all 4819
imp 4820 83
= 131 288
imp 4822 83
all 4823
imp 4824 83
= 4772 1954
imp 4826 83
all 4827
imp 4828 83
imp 3417 4829
imp 4825 4830
= 243 232
imp 4832 83
all 4833
imp 4834 83
+ 330 0
= 4836 1967
imp 4837 83
all 4838
imp 4839 83
imp 92 4840
imp 4835 4841
all 4842
= 1966 119
imp 4844 83
all 4845
imp 4846 83
imp 92 4847
imp 4378 4848
all 4849
all 4850
spec 128 147 283
spec 4851 130 4852
spec 4843 9 4853
spec 4831 0 4854
mp 4821 4855 283
mp 166 4856 283
mp 4771 4817 4857
mp 101 4858 283
mp 4413 4766 4859
mp 4404 4406 4860
intro 4861
mp 4395 4396 4862
mp 4359 283 4863
+ 20 111
+ 4865 8
s 4866
+ 4867 0
= 4868 4866
imp 4869 83
all 4870
imp 4871 83
+ 8 96
+ 4873 0
spec 143 4874 283
+ 1954 20
+ 4876 0
= 4877 4866
imp 4878 83
all 4879
imp 4880 83
= 4868 4876
imp 4882 83
all 4883
imp 4884 83
+ 96 207
+ 4886 20
s 4887
+ 4888 0
+ 1752 96
= 4889 4890
imp 4891 83
all 4892
imp 4893 83
+ 4890 0
= 4895 8
imp 4896 83
all 4897
imp 4898 83
= 4889 8
imp 4900 83
all 4901
imp 4902 83
imp 4899 4903
imp 4894 4904
+ 111 206
+ 4906 96
s 4907
+ 4908 0
= 4909 20
imp 4910 83
all 4911
imp 4912 83
= 4909 8
imp 4914 83
all 4915
imp 4916 83
imp 92 4917
imp 4913 4918
all 4919
+ 243 8
s 4874
spec 109 4922 283
spec 4920 4921 4923
spec 4905 4874 4924
+ 4922 1
= 4926 4921
spec 4883 1 283
+ 4867 1
= 4929 0
+ 199 671
+ 399 4931
+ 55 4932
= 0 4876
= 4876 0
+ 410 4931
+ 55 4936
+ 4937 2308
+ 4936 2307
= 4939 4932
+ 419 683
+ 199 4941
+ 4942 2314
+ 400 4941
= 4943 4944
+ 55 4942
+ 4946 2318
+ 55 4944
= 4947 4948
imp 4945 4949
imp 418 4950
+ 436 696
+ 419 4952
+ 4953 2324
= 4954 8
+ 55 4953
+ 4956 2328
= 4957 447
imp 4955 4958
imp 418 4959
all 4960
+ 1283 2109
+ 453 4962
+ 436 4963
+ 4964 2335
= 4965 8
+ 55 4964
+ 4967 2339
= 4968 217
imp 4966 4969
imp 452 4970
all 4971
all 4972
* 54 2107
+ 4974 2129
+ 469 4975
+ 453 4976
+ 4977 96
= 4978 8
+ 55 4977
+ 4980 475
= 4981 217
imp 4979 4982
imp 452 4983
all 4984
all 4985
all 4986
spec 491 4936 504
spec 4987 2307 4988
spec 4973 54 4989
spec 4961 4932 4990
spec 4951 0 4991
mp 418 4992 510
+ 4931 2073
= 4994 4931
+ 4941 2081
= 4996 4941
+ 51 4941
+ 4998 2371
+ 55 4941
= 4999 5000
imp 4997 5001
imp 561 5002
+ 4952 2096
= 5004 8
+ 51 4952
+ 5006 2379
= 5007 447
imp 5005 5008
imp 561 5009
all 5010
+ 4963 2115
= 5012 8
+ 51 4963
+ 5014 2388
= 5015 217
imp 5013 5016
imp 574 5017
all 5018
all 5019
+ 4976 96
= 5021 8
+ 51 4976
+ 5023 582
= 5024 217
imp 5022 5025
imp 574 5026
all 5027
all 5028
all 5029
spec 598 4931 611
spec 5030 2073 5031
spec 5020 54 5032
spec 5011 4931 5033
spec 5003 8 5034
mp 561 5035 617
= 3842 671
= 3850 683
+ 687 1276
= 5039 687
imp 5038 5040
imp 761 5041
+ 696 2095
= 5043 8
+ 699 2203
= 5045 768
imp 5044 5046
imp 761 5047
all 5048
+ 4962 2114
= 5050 8
+ 51 4962
+ 5052 2212
= 5053 217
imp 5051 5054
imp 773 5055
all 5056
all 5057
+ 4975 96
= 5059 8
+ 51 4975
+ 5061 475
= 5062 217
imp 5060 5063
imp 773 5064
all 5065
all 5066
all 5067
spec 795 671 796
spec 5068 1087 5069
spec 5058 1 5070
spec 5049 671 5071
spec 5042 20 5072
mp 761 5073 802
= 3882 734
imp 2236 5075
imp 418 5076
+ 744 2242
= 5078 447
imp 2241 5079
imp 418 5080
all 5081
+ 55 2109
+ 5083 2251
= 5084 217
imp 2249 5085
imp 452 5086
all 5087
all 5088
+ 55 2129
+ 5090 475
= 5091 217
imp 2259 5092
imp 452 5093
all 5094
all 5095
all 5096
spec 491 670 504
spec 5097 862 5098
spec 5089 54 5099
spec 5082 670 5100
spec 5077 96 5101
mp 418 5102 510
mp 2235 5103 2276
mp 5037 5074 5104
mp 4995 5036 5105
mp 4940 4993 5106
= 243 4937
+ 399 4942
= 1954 5109
+ 5109 0
= 4876 5111
imp 187 5112
imp 5110 5113
= 1752 8
= 4890 11
imp 627 5116
imp 5115 5117
all 5118
+ 237 96
= 5120 8
+ 5120 20
= 5122 11
imp 187 5123
imp 5121 5124
all 5125
all 5126
spec 194 243 283
spec 5127 8 5128
spec 5119 4937 5129
spec 5114 2308 5130
= 1954 0
+ 51 4936
+ 5133 2075
+ 4936 2074
= 5135 4936
+ 4942 2082
= 5137 4942
+ 51 4942
+ 5139 2086
= 5140 4946
imp 5138 5141
imp 561 5142
+ 4953 2097
= 5144 8
+ 51 4953
+ 5146 2101
= 5147 447
imp 5145 5148
imp 561 5149
all 5150
+ 4964 2116
= 5152 8
+ 51 4964
+ 5154 2120
= 5155 217
imp 5153 5156
imp 574 5157
all 5158
all 5159
+ 51 4977
+ 5161 582
= 5162 217
imp 4979 5163
imp 574 5164
all 5165
all 5166
all 5167
spec 598 4936 611
spec 5168 2074 5169
spec 5160 54 5170
spec 5151 4936 5171
spec 5143 0 5172
mp 561 5173 617
+ 4998 2154
= 5175 4998
imp 4997 5176
imp 761 5177
+ 5006 2162
= 5179 768
imp 5005 5180
imp 761 5181
all 5182
+ 5014 2171
= 5184 217
imp 5013 5185
imp 773 5186
all 5187
all 5188
+ 5023 475
= 5190 217
imp 5022 5191
imp 773 5192
all 5193
all 5194
all 5195
spec 795 4931 796
spec 5196 2073 5197
spec 5189 1 5198
spec 5183 4931 5199
spec 5178 8 5200
mp 761 5201 802
mp 4995 5202 5105
mp 5136 5174 5203
= 242 5133
+ 410 4942
= 288 5206
+ 5206 0
= 1954 5208
imp 88 5209
imp 5207 5210
= 237 8
+ 237 20
= 5213 11
imp 187 5214
imp 5212 5215
all 5216
all 5217
spec 194 242 283
spec 5218 0 5219
spec 1756 5133 5220
spec 5211 2075 5221
= 1845 0
+ 199 863
+ 410 5224
+ 51 5225
+ 2616 5226
+ 2615 5225
= 5228 4936
+ 419 874
+ 199 5230
+ 2624 5231
= 5232 4942
+ 51 5231
+ 2629 5234
= 5235 5139
imp 5233 5236
imp 761 5237
+ 436 3756
+ 419 5239
+ 2636 5240
= 5241 8
+ 51 5240
+ 2641 5243
= 5244 768
imp 5242 5245
imp 761 5246
all 5247
+ 1283 2113
+ 453 5249
+ 436 5250
+ 2649 5251
= 5252 8
+ 51 5251
+ 2654 5254
= 5255 217
imp 5253 5256
imp 773 5257
all 5258
all 5259
spec 2673 5225 2674
spec 5260 1 5261
spec 5248 4936 5262
spec 5238 0 5263
mp 761 5264 802
+ 2614 5224
= 5266 4931
+ 2623 5230
= 5268 4941
+ 51 5230
+ 2684 5270
= 5271 4998
imp 5269 5272
imp 761 5273
+ 2635 5239
= 5275 8
+ 51 5239
+ 2692 5277
= 5278 768
imp 5276 5279
imp 761 5280
all 5281
+ 2648 5250
= 5283 8
+ 51 5250
+ 2701 5285
= 5286 217
imp 5284 5287
imp 773 5288
all 5289
all 5290
spec 2718 5224 2719
spec 5291 1 5292
spec 5282 4931 5293
spec 5274 8 5294
mp 761 5295 802
= 864 671
= 875 683
= 879 687
imp 5298 5299
imp 761 5300
+ 885 3756
= 5302 8
+ 888 3759
= 5304 768
imp 5303 5305
imp 761 5306
all 5307
+ 2110 5249
= 5309 8
+ 51 5249
+ 2734 5311
= 5312 217
imp 5310 5313
imp 773 5314
all 5315
all 5316
+ 2742 475
= 5318 217
imp 2220 5319
imp 773 5320
all 5321
all 5322
all 5323
spec 795 672 796
spec 5324 863 5325
spec 5317 1 5326
spec 5308 671 5327
spec 5301 20 5328
mp 761 5329 802
= 922 734
imp 2236 5331
imp 561 5332
+ 928 3796
= 5334 447
imp 2241 5335
imp 561 5336
all 5337
+ 55 2113
+ 2250 5339
= 5340 217
imp 2249 5341
imp 574 5342
all 5343
all 5344
+ 2260 582
= 5346 217
imp 2259 5347
imp 574 5348
all 5349
all 5350
all 5351
spec 598 670 611
spec 5352 862 5353
spec 5345 54 5354
spec 5338 670 5355
spec 5333 96 5356
mp 561 5357 617
mp 2235 5358 2276
mp 5297 5330 5359
mp 5267 5296 5360
mp 5229 5265 5361
= 96 5226
= 1845 2763
imp 633 5364
imp 2762 5365
= 207 0
= 492 11
imp 5367 5368
imp 973 5369
all 5370
spec 982 96 983
spec 5371 2616 5372
spec 5366 5226 5373
mp 2760 5374 2798
+ 410 5231
= 0 5376
= 5376 0
spec 6 96 283
+ 1 5225
+ 1 5231
= 5381 5
= 5231 0
+ 1 5224
+ 1 5230
= 5385 5
= 5230 0
+ 1 863
+ 1 874
= 5389 5
= 874 0
+ 96 1
add0 96
law 5393
+ 96 862
+ 111 873
= 5396 112
refl 5395
law 5398
subst 5397 862 1 2570 5399
= 874 2574
spec 56 96 283
refl 863
law 5403
subst 5401 422 96 5402 5404
subst 5391 5395 5392 5400 5405
subst 5391 5392 96 5394 5406
refl 5388
law 5408
subst 5390 863 96 5407 5409
+ 0 874
= 5230 5411
refl 5224
law 5413
subst 5412 199 1 1040 5414
subst 5387 5388 2504 5410 5415
subst 5387 2504 96 5379 5416
refl 5384
law 5418
subst 5386 5224 96 5417 5419
+ 0 5230
= 5231 5421
refl 5225
law 5423
subst 5422 410 1 1176 5424
subst 5383 5384 2504 5420 5425
subst 5383 2504 96 5379 5426
refl 5380
law 5428
subst 5382 5225 96 5427 5429
+ 0 5231
= 5376 5431
refl 5226
law 5433
subst 5432 51 1 1061 5434
subst 5378 5380 2504 5430 5435
subst 5378 2504 96 5379 5436
subst 5377 5226 96 5437 5434
mp 5363 5375 5438
subst 5223 5227 5133 5362 5439
spec 197 96 283
subst 2532 779 5133 5440 5441
mp 5205 5222 5442
mp 2281 5443 2879
subst 5132 5134 4937 5204 5444
mp 5108 5131 5445
mp 2525 5446 2612
subst 4935 4938 4933 5107 5447
refl 4921
law 5449
subst 4934 4921 4933 5448 5450
+ 4933 2885
+ 4932 2074
= 5453 4932
+ 4944 2082
= 5455 4944
+ 4948 2887
= 5457 4948
imp 5456 5458
imp 418 5459
+ 422 4952
+ 5461 2097
= 5462 8
+ 55 5461
+ 5464 2893
= 5465 447
imp 5463 5466
imp 418 5467
all 5468
+ 439 4963
+ 5470 2116
= 5471 8
+ 55 5470
+ 5473 2900
= 5474 217
imp 5472 5475
imp 452 5476
all 5477
all 5478
+ 456 4976
+ 5480 96
= 5481 8
+ 55 5480
+ 5483 475
= 5484 217
imp 5482 5485
imp 452 5486
all 5487
all 5488
all 5489
spec 491 4932 504
spec 5490 2074 5491
spec 5479 54 5492
spec 5469 4932 5493
spec 5460 0 5494
mp 418 5495 510
+ 5000 2154
= 5497 5000
imp 4997 5498
imp 418 5499
+ 55 4952
+ 5501 2162
= 5502 447
imp 5005 5503
imp 418 5504
all 5505
+ 55 4963
+ 5507 2171
= 5508 217
imp 5013 5509
imp 452 5510
all 5511
all 5512
+ 55 4976
+ 5514 475
= 5515 217
imp 5022 5516
imp 452 5517
all 5518
all 5519
all 5520
spec 491 4931 504
spec 5521 2073 5522
spec 5513 54 5523
spec 5506 4931 5524
spec 5500 8 5525
mp 418 5526 510
mp 4995 5527 5105
mp 5454 5496 5528
= 4922 4933
+ 399 4944
= 4867 5531
+ 5531 0
= 4929 5533
imp 1376 5534
imp 5532 5535
= 4888 8
+ 4888 1
= 5538 11
imp 1376 5539
imp 5537 5540
all 5541
= 4908 8
+ 4908 20
= 5544 11
imp 187 5545
imp 5543 5546
all 5547
all 5548
spec 194 4922 283
spec 5549 1 5550
spec 5542 4933 5551
spec 5536 2885 5552
= 4867 0
+ 54 4874
+ 54 4866
= 5556 0
+ 399 5224
+ 55 5558
+ 2616 5559
+ 2615 5558
= 5561 4932
+ 400 5230
+ 2624 5563
= 5564 4944
+ 55 5563
+ 2629 5566
= 5567 4948
imp 5565 5568
imp 561 5569
+ 422 5239
+ 2636 5571
= 5572 8
+ 55 5571
+ 2641 5574
= 5575 447
imp 5573 5576
imp 561 5577
all 5578
+ 439 5250
+ 2649 5580
= 5581 8
+ 55 5580
+ 2654 5583
= 5584 217
imp 5582 5585
imp 574 5586
all 5587
all 5588
spec 2989 5558 2990
spec 5589 54 5590
spec 5579 4932 5591
spec 5570 0 5592
mp 561 5593 617
+ 55 5230
+ 2684 5595
= 5596 5000
imp 5269 5597
imp 561 5598
+ 55 5239
+ 2692 5600
= 5601 447
imp 5276 5602
imp 561 5603
all 5604
+ 55 5250
+ 2701 5606
= 5607 217
imp 5284 5608
imp 574 5609
all 5610
all 5611
spec 3020 5224 3021
spec 5612 54 5613
spec 5605 4931 5614
spec 5599 8 5615
mp 561 5616 617
mp 5267 5617 5360
mp 5562 5594 5618
= 4874 5559
= 4866 0
= 5556 2763
imp 5621 5622
imp 2762 5623
= 4887 0
+ 54 4887
= 5626 11
imp 5625 5627
imp 973 5628
all 5629
spec 982 4874 983
spec 5630 2616 5631
spec 5624 5559 5632
mp 2760 5633 2798
+ 51 5558
+ 5635 2075
+ 5558 2074
= 5637 5558
+ 5563 2082
= 5639 5563
+ 51 5563
+ 5641 2086
= 5642 5566
imp 5640 5643
imp 561 5644
+ 5571 2097
= 5646 8
+ 51 5571
+ 5648 2101
= 5649 447
imp 5647 5650
imp 561 5651
all 5652
+ 5580 2116
= 5654 8
+ 51 5580
+ 5656 2120
= 5657 217
imp 5655 5658
imp 574 5659
all 5660
all 5661
+ 4974 2347
+ 469 5663
+ 456 5664
+ 5665 96
= 5666 8
+ 51 5665
+ 5668 582
= 5669 217
imp 5667 5670
imp 574 5671
all 5672
all 5673
all 5674
spec 598 5558 611
spec 5675 2074 5676
spec 5662 54 5677
spec 5653 5558 5678
spec 5645 0 5679
mp 561 5680 617
+ 5224 2073
= 5682 5224
+ 5230 2081
= 5684 5230
+ 5595 2154
= 5686 5595
imp 5685 5687
imp 418 5688
+ 5239 2096
= 5690 8
+ 5600 2162
= 5692 447
imp 5691 5693
imp 418 5694
all 5695
+ 5250 2115
= 5697 8
+ 5606 2171
= 5699 217
imp 5698 5700
imp 452 5701
all 5702
all 5703
+ 5664 96
= 5705 8
+ 55 5664
+ 5707 475
= 5708 217
imp 5706 5709
imp 452 5710
all 5711
all 5712
all 5713
spec 491 5224 504
spec 5714 2073 5715
spec 5704 54 5716
spec 5696 5224 5717
spec 5689 8 5718
mp 418 5719 510
= 4261 863
= 4268 874
+ 878 1276
= 5723 878
imp 5722 5724
imp 761 5725
+ 3756 2095
= 5727 8
+ 3759 2203
= 5729 768
imp 5728 5730
imp 761 5731
all 5732
+ 5249 2114
= 5734 8
+ 5311 2212
= 5736 217
imp 5735 5737
imp 773 5738
all 5739
all 5740
+ 5663 96
= 5742 8
+ 51 5663
+ 5744 475
= 5745 217
imp 5743 5746
imp 773 5747
all 5748
all 5749
all 5750
spec 795 863 796
spec 5751 1087 5752
spec 5741 1 5753
spec 5733 863 5754
spec 5726 20 5755
mp 761 5756 802
= 4290 921
imp 3169 5758
imp 418 5759
+ 3796 2242
= 5761 447
imp 3175 5762
imp 418 5763
all 5764
+ 5339 2251
= 5766 217
imp 3182 5767
imp 452 5768
all 5769
all 5770
+ 55 2347
+ 5772 475
= 5773 217
imp 2475 5774
imp 452 5775
all 5776
all 5777
all 5778
spec 491 862 504
spec 5779 862 5780
spec 5771 54 5781
spec 5765 862 5782
spec 5760 96 5783
mp 418 5784 510
mp 3167 5785 3213
mp 5721 5757 5786
mp 5683 5720 5787
mp 5638 5681 5788
= 4873 5635
+ 410 5563
= 4865 5791
+ 5791 0
= 4866 5793
imp 88 5794
imp 5792 5795
= 4886 8
= 4887 11
imp 187 5798
imp 5797 5799
all 5800
= 4906 8
+ 4906 20
= 5803 11
imp 187 5804
imp 5802 5805
all 5806
all 5807
spec 194 4873 283
spec 5808 0 5809
spec 5801 5635 5810
spec 5796 2075 5811
= 4865 0
+ 2308 5226
+ 2307 5225
= 5815 5558
+ 2314 5231
= 5817 5563
+ 2318 5234
= 5819 5641
imp 5818 5820
imp 761 5821
+ 2324 5240
= 5823 8
+ 2328 5243
= 5825 768
imp 5824 5826
imp 761 5827
all 5828
+ 2335 5251
= 5830 8
+ 2339 5254
= 5832 217
imp 5831 5833
imp 773 5834
all 5835
all 5836
spec 2360 5225 2361
spec 5837 1 5838
spec 5829 5558 5839
spec 5822 0 5840
mp 761 5841 802
+ 2073 5224
= 5843 5224
+ 2081 5230
= 5845 5230
+ 2371 5270
= 5847 5595
imp 5846 5848
imp 418 5849
+ 2096 5239
= 5851 8
+ 2379 5277
= 5853 447
imp 5852 5854
imp 418 5855
all 5856
+ 2115 5250
= 5858 8
+ 2388 5285
= 5860 217
imp 5859 5861
imp 452 5862
all 5863
all 5864
spec 2405 5224 2406
spec 5865 54 5866
spec 5857 5224 5867
spec 5850 8 5868
mp 418 5869 510
= 3973 863
= 3980 874
+ 1276 878
= 5873 878
imp 5872 5874
imp 761 5875
+ 2095 3756
= 5877 8
+ 2203 3759
= 5879 768
imp 5878 5880
imp 761 5881
all 5882
+ 2114 5249
= 5884 8
+ 2212 5311
= 5886 217
imp 5885 5887
imp 773 5888
all 5889
all 5890
+ 2437 475
= 5892 217
imp 2436 5893
imp 773 5894
all 5895
all 5896
all 5897
spec 795 1087 796
spec 5898 863 5899
spec 5891 1 5900
spec 5883 863 5901
spec 5876 20 5902
mp 761 5903 802
= 4018 921
imp 3169 5905
imp 561 5906
+ 2242 3796
= 5908 447
imp 3175 5909
imp 561 5910
all 5911
+ 2251 5339
= 5913 217
imp 3182 5914
imp 574 5915
all 5916
all 5917
+ 2476 582
= 5919 217
imp 2475 5920
imp 574 5921
all 5922
all 5923
all 5924
spec 598 862 611
spec 5925 862 5926
spec 5918 54 5927
spec 5912 862 5928
spec 5907 96 5929
mp 561 5930 617
mp 3167 5931 3213
mp 5871 5904 5932
mp 5844 5870 5933
mp 5816 5842 5934
= 4865 2528
imp 633 5936
imp 2527 5937
= 4886 11
imp 5367 5939
imp 186 5940
all 5941
spec 2542 96 2543
spec 5942 2308 5943
spec 5938 5226 5944
mp 2525 5945 2612
mp 5363 5946 5438
subst 5813 5814 5635 5935 5947
mp 5790 5812 5948
mp 2281 5949 2879
subst 5621 5636 5559 5789 5950
mp 5620 5634 5951
subst 5557 5560 4933 5619 5952
spec 197 4874 283
subst 5554 5555 4933 5953 5954
mp 5530 5553 5955
mp 2922 5956 3356
subst 4930 5452 4933 5529 5957
subst 4930 4933 4921 5451 5958
mp 4927 4928 5959
intro 5960
mp 4885 4925 5961
+ 1954 0
= 5963 4865
imp 5964 83
all 5965
imp 5966 83
= 1980 4886
imp 5968 83
all 5969
imp 5970 83
+ 4886 8
= 4895 5972
imp 5973 83
all 5974
imp 5975 83
imp 105 5976
imp 5971 5977
+ 5120 0
= 5979 4906
imp 5980 83
all 5981
imp 5982 83
+ 5122 0
+ 4906 8
= 5984 5985
imp 5986 83
all 5987
imp 5988 83
imp 92 5989
imp 5983 5990
all 5991
s 2107
+ 5993 111
+ 5994 0
= 5995 96
imp 5996 83
all 5997
imp 5998 83
+ 5994 20
+ 6000 0
= 6001 119
imp 6002 83
all 6003
imp 6004 83
imp 92 6005
imp 5999 6006
all 6007
all 6008
spec 128 243 283
spec 6009 4873 6010
spec 5992 8 6011
spec 5978 0 6012
= 1961 20
imp 6014 83
all 6015
imp 6016 83
+ 237 0
= 6018 111
imp 6019 83
all 6020
imp 6021 83
+ 5213 0
= 6023 3430
imp 6024 83
all 6025
imp 6026 83
imp 92 6027
imp 6022 6028
all 6029
+ 5993 0
= 6031 96
imp 6032 83
all 6033
imp 6034 83
+ 5993 20
+ 6036 0
= 6037 119
imp 6038 83
all 6039
imp 6040 83
imp 92 6041
imp 6035 6042
all 6043
all 6044
spec 128 242 283
spec 6045 8 6046
spec 6030 0 6047
spec 1986 96 6048
imp 2532 3521
spec 94 242 283
spec 6050 8 6051
subst 264 8 242 283 3480
mp 825 6052 6053
mp 6017 6049 6054
spec 93 96 3477
mp 4379 6056 283
mp 3499 6055 6057
mp 5967 6013 6058
spec 3462 0 3463
mp 88 6060 283
mp 92 6059 6061
mp 4881 5962 6062
mp 4872 4875 6063
intro 6064
intro 6065
mp 4380 283 283
intro 6067
intro 6068
mp 4383 283 6069
intro 6070
dne 6071
mp 4378 6072 283
mp 4379 6066 6073
intro 6074
mp 4371 283 283
intro 6076
intro 6077
mp 4373 283 6078
intro 6079
dne 6080
imp 4363 83
imp 3521 83
= 11 207
imp 6084 83
all 6085
imp 6086 83
imp 6083 6087
spec 184 96 283
spec 6088 96 6089
spec 143 96 283
= 1975 232
imp 6092 83
all 6093
imp 6094 83
imp 3521 3521
imp 6095 6096
= 6018 20
imp 6098 83
all 6099
imp 6100 83
= 6018 8
imp 6102 83
all 6103
imp 6104 83
imp 92 6105
imp 6101 6106
all 6107
spec 109 242 283
spec 6108 242 6109
spec 6097 96 6110
= 3531 242
spec 3509 1 283
= 3615 0
= 0 288
refl 242
law 6116
subst 6115 242 5133 5442 6117
+ 5133 2885
+ 5139 2887
= 6120 5139
imp 5138 6121
imp 761 6122
+ 5146 2893
= 6124 768
imp 5145 6125
imp 761 6126
all 6127
+ 5154 2900
= 6129 217
imp 5153 6130
imp 773 6131
all 6132
all 6133
+ 5161 475
= 6135 217
imp 4979 6136
imp 773 6137
all 6138
all 6139
all 6140
spec 795 4936 796
spec 6141 2074 6142
spec 6134 1 6143
spec 6128 4936 6144
spec 6123 0 6145
mp 761 6146 802
mp 5136 6147 5203
= 3615 5208
imp 1376 6149
imp 5207 6150
+ 232 1
= 6152 11
imp 1376 6153
imp 1751 6154
all 6155
spec 5218 1 5219
spec 6156 5133 6157
spec 6151 2885 6158
mp 5205 6159 5442
mp 2922 6160 3356
subst 6114 6119 5133 6148 6161
subst 6114 5133 242 6118 6162
mp 6112 6113 6163
intro 6164
mp 3511 6111 6165
mp 4363 6166 283
mp 4363 6091 6167
intro 6168
mp 6082 6090 6169
mp 4369 6081 6170
mp 4370 6075 6171
intro 6172
intro 6173
intro 6174
gen 6175
intro 6176
gen 6177
mp 4390 4864 6178
intro 6179
mp 4393 4394 6180
intro 6181
mp 282 283 6182
intro 6183
mp 182 4355 6184
intro 6185
dne 6186
intro 6187
intro 6188
intro 6189
gen 6190
gen 6191
gen 6192
intro 6193
* 2107 8
+ 6195 207
* 206 8
+ 6197 111
+ 6196 6198
= 6199 0
* 208 0
+ 6201 210
+ 2107 206
* 6203 8
+ 207 111
+ 6204 6205
= 6206 0
+ 70 210
* 96 8
+ 6209 6205
+ 6209 0
= 6210 6211
refl 6208
law 6213
subst 6212 210 8 283 6214
+ 64 6205
= 6206 6216
refl 6202
law 6218
subst 6217 208 20 283 6219
subst 6207 6208 217 6215 6220
* 0 207
* 0 206
+ 6223 3704
+ 6222 6224
= 0 6206
+ 6222 6223
+ 6227 3704
* 8 206
* 8 2107
+ 6229 6230
+ 6231 0
+ 6230 0
+ 6229 6233
= 6232 6234
* 20 2107
+ 6236 8
+ 6237 0
+ 6236 11
= 6238 6239
all 6240
spec 26 6222 283
spec 6241 6223 6242
spec 6235 3704 6243
+ 6227 210
+ 6231 6205
= 6246 6232
+ 0 207
= 250 6248
spec 18 111 283
spec 6249 96 6250
refl 6245
law 6252
subst 6247 210 3704 6251 6253
+ 0 6205
= 6206 6255
= 6204 0
+ 207 206
* 6258 0
+ 206 2107
* 6260 8
= 6261 0
+ 214 212
+ 6197 6195
= 6264 0
+ 6222 212
+ 6229 6195
+ 6229 0
= 6267 6268
* 2107 0
* 0 2107
= 6270 6271
spec 66 206 283
spec 6272 0 6273
refl 6266
law 6275
subst 6269 212 6223 6274 6276
+ 0 6195
= 6264 6278
= 212 6223
spec 66 207 283
spec 6280 0 6281
refl 6263
law 6283
subst 6279 214 6222 6282 6284
subst 6265 6266 6227 6277 6285
* 6260 0
+ 212 6270
= 6287 6288
+ 2107 8
* 6290 0
+ 6270 59
= 6291 6292
all 6293
spec 80 207 283
spec 6294 206 6295
spec 6289 0 6296
subst 6262 6263 6227 6286 6297
= 6204 64
+ 2107 0
+ 0 2107
= 6300 6301
spec 18 206 283
spec 6302 207 6303
refl 6201
law 6305
subst 6299 208 6258 6304 6306
subst 6257 6259 6227 6298 6307
subst 6256 6201 6227 6308 6219
subst 6207 6245 6228 6254 6309
subst 6207 6228 6225 6244 6310
subst 6226 6202 6225 6311 6219
+ 6223 111
+ 6222 96
+ 6313 6314
+ 6230 207
+ 6229 111
+ 6316 6317
= 6318 0
+ 6222 3704
+ 6223 6320
+ 6230 6268
= 6322 6234
* 20 2127
+ 6324 11
+ 6324 0
+ 8 6326
= 6325 6327
all 6328
spec 37 6223 283
spec 6329 6222 6330
spec 6323 3704 6331
+ 111 6314
+ 6223 6333
+ 207 6317
+ 6230 6335
= 6336 6233
= 6335 0
+ 6222 210
+ 6229 6205
= 6340 6268
refl 6339
law 6342
subst 6341 210 3704 6251 6343
+ 207 6268
+ 6229 250
= 6345 6346
+ 206 11
+ 206 0
+ 8 6349
= 6348 6350
all 6351
spec 37 111 283
spec 6352 6222 6353
spec 6347 96 6354
subst 6338 6339 6320 6344 6355
refl 6334
law 6357
subst 6337 6333 6320 6356 6358
+ 6316 0
+ 6230 250
= 6360 6361
+ 6324 8
+ 6363 0
= 6364 6325
all 6365
spec 26 6223 283
spec 6366 111 6367
spec 6362 6314 6368
subst 6319 6334 6321 6359 6369
subst 6319 6321 6225 6332 6370
+ 6313 215
+ 6316 6198
= 6373 6360
+ 0 111
= 6198 6375
refl 215
law 6377
subst 6376 214 6222 6282 6378
refl 6372
law 6380
subst 6374 215 6314 6379 6381
+ 0 6198
= 6199 6383
= 6196 6248
refl 213
law 6386
subst 6385 212 6223 6274 6387
refl 216
law 6389
subst 6384 213 6313 6388 6390
subst 6200 6372 6315 6382 6391
subst 6200 6315 6225 6371 6392
subst 6200 6225 6202 6312 6393
subst 6200 6202 217 6221 6394
intro 6395
intro 6396
gen 6397
gen 6398
gen 6399
gen 6400
gen 6401
gen 6402
gen 6403
mp 227 6194 6404
intro 6405
+ 419 8
= 0 6407
= 6407 0
spec 6 0 283
= 6407 16
refl 200
law 6412
subst 6411 199 1 1040 6413
subst 6409 5 0 6410 6414
subst 6408 200 0 6415 6413
subst 187 0 200 6416 283
intro 6417
gen 6418
gen 6419
gen 6420
mp 205 6406 6421
intro 6422
+ 0 54
spec 18 0 283
spec 17 54 6425
+ 8 54
= 0 6427
= 6427 0
s 2
s 1030
= 6431 147
refl 6430
law 6433
subst 6432 2 0 1164 6434
addS 0 1
law 6436
subst 6429 6430 147 6435 6437
refl 6424
law 6439
subst 6428 6424 147 6438 6440
subst 820 6424 196 6426 6441
gen 6442
mp 198 6423 6443
intro 6444
= 210 0
= 3685 28
refl 3667
law 6448
subst 6447 20 0 283 6449
+ 0 96
= 210 6451
refl 188
law 6453
subst 6452 96 8 283 6454
subst 6446 3667 11 6450 6455
intro 6456
intro 6457
gen 6458
gen 6459
gen 6460
gen 6461
mp 195 6445 6462
intro 6463
imp 158 83
spec 180 0 283
spec 179 8 6466
mp 6465 6467 283
mp 166 283 6468
intro 6469
dne 6470
intro 6471
gen 6472
gen 6473
mp 185 6464 6474
intro 6475
imp 3470 83
spec 169 0 283
spec 168 8 6478
imp 321 3659
spec 160 8 283
spec 6480 0 6481
mp 154 6482 283
mp 158 6479 6483
subst 3470 0 8 283 3472
mp 88 6060 6485
mp 92 283 6486
intro 6487
mp 6477 6484 6488
intro 6489
gen 6490
gen 6491
mp 181 6476 6492
intro 6493
= 131 20
imp 6495 83
all 6496
imp 6497 83
spec 143 8 283
= 243 20
imp 6500 83
all 6501
imp 6502 83
imp 92 3417
imp 6503 6504
imp 92 3429
imp 6017 6506
all 6507
spec 109 9 283
spec 6508 0 6509
spec 6505 8 6510
imp 187 83
imp 6512 3417
imp 105 6513
spec 169 8 283
spec 6514 0 6515
mp 92 6516 283
mp 162 6517 283
mp 166 6511 6518
mp 158 6519 283
mp 6498 6499 6520
intro 6521
dne 6522
intro 6523
intro 6524
gen 6525
gen 6526
mp 174 6494 6527
intro 6528
spec 152 0 283
mp 146 6530 283
spec 4376 0 283
= 0 117
refl 119
law 6534
subst 6533 119 20 283 6535
refl 20
law 6537
subst 4379 20 119 6536 6538
= 1954 112
subst 264 8 147 283 3480
+ 54 6451
+ 96 147
+ 111 9
= 0 6544
= 6544 0
+ 96 196
+ 111 842
= 6548 0
+ 54 97
+ 54 3430
= 6551 196
= 112 6375
spec 18 96 283
spec 6553 0 6554
refl 6550
law 6556
subst 6552 97 6451 6555 6557
+ 111 196
+ 54 112
= 6559 6560
+ 207 11
+ 8 250
= 6562 6563
all 6564
spec 37 96 283
spec 6565 54 6566
spec 6561 0 6567
subst 6549 6550 6542 6558 6568
= 6544 112
refl 6543
law 6571
subst 6570 147 196 6442 6572
subst 6546 6547 6542 6569 6573
subst 6545 6543 6542 6574 6572
+ 779 0
+ 1845 8
= 6577 0
+ 1845 0
= 6579 6560
+ 842 0
= 6581 4234
all 6582
spec 26 54 283
spec 6583 96 6584
spec 6580 0 6585
subst 6578 6550 6542 6558 6586
= 1954 16
+ 96 54
spec 6553 54 6554
+ 111 54
= 0 6591
= 6591 0
s 5392
+ 111 1
s 6595
= 6596 147
refl 6594
law 6598
subst 6597 5392 96 5394 6599
addS 96 1
law 6601
subst 6593 6594 242 6600 6602
refl 6589
law 6604
subst 6592 6589 242 6603 6605
subst 2532 6589 779 6590 6606
refl 243
law 6608
subst 6588 242 779 6607 6609
subst 5132 6576 6542 6587 6610
subst 5132 6542 6543 6575 6611
subst 6540 147 8 6541 6612
subst 5132 119 20 6539 6613
mp 6500 6532 6614
intro 6615
mp 4378 283 6616
intro 6617
gen 6618
mp 150 6531 6619
intro 6620
dne 6621
mp 6503 283 6622
intro 6623
= 96 97
subst 3470 0 1 283 3472
= 0 5392
refl 1214
law 6628
subst 6627 1214 20 1216 6629
subst 6625 1 0 6626 6630
subst 627 28 8 283 6631
mp 40 283 6632
intro 6633
dne 6634
mp 6503 283 6635
intro 6636
mp 146 6624 6637
intro 6638
dne 6639
mp 6503 283 6640
intro 6641
gen 6642
mp 91 283 6643
intro 6644
dne 6645
intro 6646
intro 6647
gen 6648
gen 6649
mp 170 6529 6650
intro 6651
= 11 130
imp 6653 83
all 6654
imp 6655 83
imp 182 6656
all 6657
imp 160 6658
all 6659
imp 86 83
= 11 1
imp 6662 83
all 6663
imp 6664 83
imp 6661 6665
all 6666
ind 160
spec 86 0 283
mp 86 283 6669
intro 6670
dne 6671
intro 6672
gen 6673
mp 6667 6668 6674
= 28 242
imp 6676 83
all 6677
imp 6678 83
= 11 288
imp 6680 83
all 6681
imp 6682 83
spec 137 0 283
spec 136 20 6684
imp 326 3499
spec 6686 0 283
= 1961 9
imp 6688 83
all 6689
imp 6690 83
imp 325 6691
spec 137 20 283
spec 6692 0 6693
mp 105 6694 283
subst 3429 147 8 6541 6695
mp 6503 283 6696
intro 6697
mp 321 6687 6698
mp 3659 6685 6699
subst 6683 147 8 6541 6700
mp 6679 283 6701
intro 6702
gen 6703
mp 150 6531 6704
intro 6705
dne 6706
mp 6656 283 6707
intro 6708
= 11 242
imp 6710 83
all 6711
imp 6712 83
spec 86 9 283
subst 6713 1 0 6626 6714
mp 6656 283 6715
intro 6716
mp 146 6709 6717
intro 6718
dne 6719
intro 6720
gen 6721
intro 6722
gen 6723
mp 6660 6675 6724
mp 161 6652 6725
intro 6726
= 147 1
imp 6728 83
= 9 147
imp 6730 83
all 6731
imp 6732 83
imp 6729 6733
imp 152 6734
all 6735
imp 1879 83
= 1 147
imp 6738 83
all 6739
imp 6740 83
imp 6737 6741
ind 152
mp 1879 283 1885
intro 6744
dne 6745
intro 6746
mp 6742 6743 6747
= 147 147
spec 6731 0 283
refl 147
law 6751
mp 6749 6750 6752
intro 6753
intro 6754
intro 6755
gen 6756
mp 6736 6748 6757
mp 153 6727 6758
intro 6759
nz 0
law 6761
= 3718 1030
= 4133 2
= 9 1
imp 6764 6765
+ 0 130
= 6767 16
imp 6768 4554
all 6769
spec 49 147 283
spec 6770 1 6771
spec 6766 8 6772
= 338 0
= 0 1214
refl 1030
law 6776
subst 6775 1030 8 1032 6777
subst 6774 8 1030 6778 283
= 0 338
+ 843 8
= 6781 0
= 4235 196
= 28 45
spec 18 8 283
spec 6784 0 6785
refl 4234
law 6787
subst 6783 11 16 6786 6788
+ 843 0
+ 54 28
= 6790 6791
spec 6583 8 6584
spec 6792 0 6793
subst 6782 4234 3920 6789 6794
= 338 16
spec 6784 54 6785
+ 20 54
= 0 6798
= 6798 0
s 1214
= 6801 147
refl 6431
law 6803
subst 6802 1030 8 1032 6804
addS 8 1
law 6806
subst 6800 6431 9 6805 6807
refl 6427
law 6809
subst 6799 6427 9 6808 6810
subst 826 6427 842 6797 6811
refl 10
law 6813
subst 6796 9 842 6812 6814
subst 6774 6581 3920 6795 6815
subst 6780 10 3920 6816 6814
+ 8 196
+ 20 842
= 6819 0
+ 20 196
= 6821 6791
+ 96 11
+ 8 97
= 6823 6824
all 6825
spec 37 8 283
spec 6826 54 6827
spec 6822 0 6828
subst 6820 4234 3920 6789 6829
= 3675 28
subst 6831 147 196 6442 3831
subst 3730 6818 3920 6830 6832
subst 3730 3920 10 6817 6833
subst 3730 10 1030 6779 6834
mp 6763 6773 6835
mp 6728 6762 6836
mp 83 283 6837
intro 6838
gen 6839
mp 141 283 6840
intro 6841
dne 6842
intro 6843
gen 6844
mp 144 6760 6845
intro 6846
= 243 130
imp 6848 83
all 6849
imp 6850 83
spec 6849 0 283
= 4397 147
= 0 119
refl 28
law 6855
subst 6854 28 8 283 6856
subst 264 8 28 6857 3480
+ 54 45
s 28
s 119
= 0 6861
= 6861 0
+ 45 54
+ 4873 54
= 6865 0
+ 0 843
= 6818 4234
spec 37 0 283
spec 36 54 6869
spec 6868 20 6870
+ 0 6798
+ 8 6589
= 6873 11
= 97 6451
spec 18 20 283
spec 6875 54 6876
refl 6872
law 6878
subst 6874 6798 843 6877 6879
= 4874 6824
spec 26 0 283
spec 25 20 6882
spec 6881 54 6883
subst 6866 6872 6867 6880 6884
subst 6866 6867 6859 6871 6885
s 45
= 0 6865
+ 45 1
s 6889
+ 4873 1
s 6891
= 6892 147
add0 45
law 6894
refl 6890
law 6896
subst 6893 6889 45 6895 6897
addS 45 1
law 6899
subst 6866 6890 6887 6898 6900
refl 6864
law 6902
subst 6888 6864 6887 6901 6903
= 6861 147
spec 6875 0 6876
refl 6860
law 6907
subst 6905 28 45 6906 6908
subst 6863 6887 6864 6904 6909
subst 6863 6864 6859 6886 6910
subst 6862 6860 6859 6911 6908
+ 779 8
= 6913 0
+ 54 119
= 6915 196
refl 6791
law 6917
subst 6916 28 45 6906 6918
= 6576 6550
spec 6583 20 6584
spec 6920 0 6921
subst 6914 6791 6859 6919 6922
= 4397 16
= 0 6589
= 6589 0
= 6594 147
refl 6801
law 6928
subst 6927 1214 20 1216 6929
addS 20 1
law 6931
subst 6926 6801 130 6930 6932
refl 6798
law 6934
subst 6925 6798 130 6933 6935
subst 1762 6798 843 6877 6936
refl 131
law 6938
subst 6924 130 843 6937 6939
subst 4676 6790 6859 6923 6940
subst 4676 6859 6860 6912 6941
subst 6853 28 8 6858 6942
mp 132 6852 6943
intro 6944
mp 6851 283 6945
intro 6946
gen 6947
mp 91 283 6948
intro 6949
dne 6950
intro 6951
gen 6952
gen 6953
mp 138 6847 6954
intro 6955
+ 2041 0
= 6957 117
imp 6958 83
all 6959
imp 6960 83
+ 206 111
+ 6962 0
= 6963 2041
imp 6964 83
all 6965
imp 6966 83
+ 2041 11
= 6968 117
spec 6965 11 283
+ 6962 21
= 6971 6451
= 0 207
+ 206 20
= 0 6974
refl 3441
law 6976
subst 6975 3441 111 283 6977
refl 111
law 6979
subst 6973 111 3441 6978 6980
+ 6974 0
= 6971 6982
= 0 3430
refl 97
law 6985
subst 6984 97 20 283 6986
subst 4379 20 97 6987 6538
= 6971 0
+ 8 4886
+ 0 6990
+ 3441 97
+ 6974 3430
= 0 6993
= 6993 0
+ 8 207
+ 6996 6451
+ 20 206
+ 8 111
+ 6998 6999
= 7000 0
+ 0 4886
+ 8 7002
spec 6826 0 6827
spec 35 4886 7004
+ 207 6451
+ 8 7006
+ 206 6999
+ 20 7008
= 7009 28
= 7008 0
+ 0 2041
+ 8 6962
= 7013 11
+ 0 206
= 6349 7015
spec 18 207 283
spec 7016 96 7017
refl 7012
law 7019
subst 7014 2041 4886 7018 7020
+ 2107 11
+ 8 6300
= 7022 7023
all 7024
spec 37 207 283
spec 7025 0 7026
spec 6351 96 7027
subst 7011 7012 7002 7021 7028
refl 7007
law 7030
subst 7010 7006 7002 7029 7031
+ 6998 0
+ 20 6349
= 7033 7034
+ 119 0
= 7036 6823
all 7037
spec 26 8 283
spec 7038 207 7039
spec 7035 6451 7040
subst 7001 7007 7003 7032 7041
subst 7001 7003 6991 7005 7042
+ 6996 97
+ 6998 3430
= 7045 7033
refl 7044
law 7047
subst 7046 97 6451 6555 7048
+ 0 3430
= 6993 7050
spec 7016 8 7017
refl 6992
law 7053
subst 7051 3441 6996 7052 7054
subst 6995 7044 6997 7049 7055
subst 6995 6997 6991 7043 7056
subst 6994 6992 6991 7057 7054
+ 4886 16
+ 4906 3667
= 7060 0
+ 0 6996
+ 96 7062
+ 8 6998
+ 111 7064
= 7065 0
+ 96 6996
+ 0 7067
+ 111 6998
+ 8 7069
= 7070 11
+ 111 28
+ 20 112
= 7072 7073
spec 6565 8 6566
spec 7074 207 7075
refl 7068
law 7077
subst 7071 7067 6990 7076 7078
+ 111 11
+ 8 112
= 7080 7081
spec 6565 0 6566
spec 7082 6996 7083
subst 7066 7068 6991 7079 7084
+ 207 16
+ 96 7086
+ 206 3667
+ 111 7088
= 7089 112
= 7088 0
+ 0 3441
+ 8 6974
= 7093 11
refl 7092
law 7095
subst 7094 3441 6996 7052 7096
spec 6351 8 7027
subst 7091 7092 7062 7097 7098
refl 7087
law 7100
subst 7090 7086 7062 7099 7101
+ 4906 0
+ 111 6349
= 7103 7104
+ 3441 0
= 7106 6562
all 7107
spec 26 96 283
spec 7108 207 7109
spec 7105 16 7110
subst 7061 7087 7063 7102 7111
subst 7061 7063 6991 7085 7112
+ 4886 11
+ 4906 21
= 7115 7103
refl 7114
law 7117
subst 7116 11 16 6786 7118
+ 0 21
= 6971 7120
refl 6968
law 7122
subst 7121 2041 4886 7018 7123
subst 6989 7114 7059 7119 7124
subst 6989 7059 6991 7113 7125
subst 6989 6991 6992 7058 7126
subst 6983 97 20 6988 7127
subst 6972 3441 111 6981 7128
mp 6969 6970 7129
intro 7130
mp 6967 283 7131
intro 7132
gen 7133
mp 100 283 7134
intro 7135
dne 7136
mp 6961 283 7137
intro 7138
gen 7139
mp 115 283 7140
intro 7141
dne 7142
intro 7143
intro 7144
gen 7145
gen 7146
gen 7147
gen 7148
mp 129 6956 7149
intro 7150
= 112 20
imp 7152 83
all 7153
imp 7154 83
= 7080 20
spec 252 11 283
+ 207 21
= 7158 0
= 7158 16
= 0 111
= 0 3316
refl 3430
law 7163
subst 7162 3430 96 283 7164
refl 96
law 7166
subst 7161 96 3430 7165 7167
+ 0 6999
+ 3430 0
+ 3316 8
= 0 7171
= 7171 0
+ 6999 0
+ 20 207
+ 7175 8
= 7176 0
+ 8 6375
spec 35 111 7004
+ 20 3441
= 7180 28
spec 6249 0 6250
refl 7081
law 7183
subst 7181 112 6375 7182 7184
+ 7175 0
+ 20 250
= 7186 7187
spec 7038 111 7039
spec 7188 0 7189
subst 7177 7081 7178 7185 7190
subst 7177 7178 7169 7179 7191
= 7171 16
spec 6249 8 6250
refl 7170
law 7195
subst 7193 3430 6999 7194 7196
subst 7173 7174 7169 7192 7197
subst 7172 7170 7169 7198 7196
+ 111 16
+ 207 3667
= 7201 0
+ 8 3316
= 7203 11
refl 7050
law 7205
subst 7204 3430 6999 7194 7206
spec 6352 0 6353
spec 6564 8 7208
subst 7202 7050 7169 7207 7209
= 7158 250
refl 7080
law 7212
subst 7211 11 16 6786 7213
subst 7159 7200 7169 7210 7214
subst 7159 7169 7170 7199 7215
subst 7160 3430 96 7168 7216
subst 7159 97 20 6988 7217
mp 7156 7157 7218
intro 7219
mp 254 283 7220
intro 7221
gen 7222
mp 100 283 7223
intro 7224
dne 7225
mp 7155 283 7226
intro 7227
gen 7228
mp 100 283 7229
intro 7230
dne 7231
intro 7232
intro 7233
gen 7234
gen 7235
gen 7236
mp 110 7151 7237
intro 7238
= 1030 0
spec 90 1 283
= 1214 0
subst 7242 8 0 283 1032
mp 7240 7241 7243
intro 7244
intro 7245
gen 7246
gen 7247
mp 95 7239 7248
intro 7249
spec 84 0 283
mp 6 7251 6410
intro 7252
gen 7253
mp 87 7250 7254
intro 7255
* 188 8
= 7257 0
* 0 21
* 8 188
= 7260 0
* 0 20
+ 7262 64
* 8 96
* 8 20
+ 7264 7265
= 7266 0
+ 70 64
+ 6209 7265
= 7269 6211
spec 66 0 283
spec 65 8 7271
refl 7268
law 7273
subst 7270 64 59 7272 7274
+ 0 7265
= 7266 7276
spec 65 20 7271
refl 7263
law 7279
subst 7277 7262 70 7278 7280
subst 7267 7268 77 7275 7281
* 8 97
+ 7264 59
= 7283 7284
spec 74 0 283
spec 73 20 7286
spec 7285 8 7287
subst 7261 7263 77 7282 7288
* 188 0
* 0 188
= 7290 7291
spec 66 21 283
spec 7292 0 7293
subst 7258 7259 77 7289 7294
gen 7295
gen 7296
gen 7297
mp 81 7256 7298
intro 7299
* 20 3718
* 20 147
+ 69 7302
= 7301 7303
imp 72 7304
all 7305
* 8 2
* 8 1
+ 59 7308
= 7307 7309
ind 72
* 20 1030
= 7312 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 7316 7317
* 20 1
= 0 7319
mul0 8
law 7321
refl 7308
law 7323
subst 7320 7308 1 7322 7324
refl 7315
law 7326
subst 7318 1 7308 7325 7327
= 0 7316
add0 59
law 7330
subst 7329 7315 59 7331 7327
subst 7314 7315 7309 7328 7332
= 7312 70
refl 7307
law 7335
subst 7334 2 0 1164 7336
subst 7313 59 7309 7333 7337
mp 7310 7311 7338
* 96 3675
= 7340 0
* 20 12
* 96 4089
= 7343 0
+ 68 20
* 96 21
+ 7346 96
= 7347 0
+ 71 20
* 96 20
+ 7350 6209
+ 7351 96
= 7352 0
+ 70 20
+ 69 7354
+ 6209 96
+ 7350 7356
+ 7350 0
= 7357 7358
* 96 9
= 0 7360
mulS 20 0
law 7362
refl 7302
law 7364
subst 7361 7302 7354 7363 7365
refl 7355
law 7367
subst 7359 7354 7302 7366 7368
+ 7351 0
+ 7350 6211
= 7370 7371
* 111 96
+ 7373 8
+ 7374 0
+ 7373 11
= 7375 7376
all 7377
spec 26 69 283
spec 7378 70 7379
spec 7372 20 7380
subst 7353 7355 7303 7369 7381
= 7347 6451
refl 7345
law 7384
subst 7383 68 71 283 7385
subst 7348 7349 7303 7382 7386
mulS 20 11
law 7388
subst 7344 7345 7303 7387 7389
* 96 0
= 7340 7391
addS 8 0
law 7393
refl 7301
law 7395
subst 7392 3718 12 7394 7396
subst 7341 7342 7303 7390 7397
intro 7398
gen 7399
mp 7306 7339 7400
gen 7401
gen 7402
mp 75 7300 7403
intro 7404
* 8 147
* 147 8
= 7406 7407
imp 65 7408
all 7409
* 0 1
= 7411 51
ind 65
= 7308 0
= 0 410
refl 51
law 7416
subst 7415 51 1 1061 7417
mul0 0
law 7419
subst 7414 1 51 7418 7420
mp 7412 7413 7421
* 20 9
= 7423 0
+ 59 8
+ 69 20
= 7426 0
+ 64 8
* 9 20
= 0 7429
spec 62 0 283
spec 61 8 7431
refl 7407
law 7433
subst 7430 7407 7428 7432 7434
= 7426 45
refl 7425
law 7437
subst 7436 59 64 283 7438
subst 7427 7428 7407 7435 7439
mulS 8 0
law 7441
subst 7424 7425 7407 7440 7442
intro 7443
gen 7444
mp 7410 7422 7445
gen 7446
mp 67 7405 7447
intro 7448
* 9 147
+ 7406 147
= 7450 7451
imp 61 7452
all 7453
* 147 1
+ 7411 1
= 7455 7456
ind 61
* 9 1
= 7459 0
+ 7308 1
= 0 7461
add0 7411
law 7463
refl 7456
law 7465
subst 7462 7456 7411 7464 7466
= 0 7308
refl 7411
law 7469
subst 7468 7411 1 7420 7470
subst 1376 7411 7456 7467 7471
mul0 147
law 7473
subst 7460 1 7456 7472 7474
mp 7457 7458 7475
* 130 9
= 7477 0
+ 58 9
* 130 8
+ 7480 130
= 7481 0
+ 60 9
+ 69 8
+ 7484 130
= 7485 0
+ 60 8
s 7487
+ 7484 20
s 7489
= 7490 0
+ 7425 0
s 7492
+ 7426 8
s 7494
= 7495 0
+ 7425 147
+ 7426 9
= 7498 4133
= 0 7423
refl 7406
law 7501
subst 7500 7406 7425 7442 7502
refl 7497
law 7504
subst 7499 7425 7406 7503 7505
= 0 7498
addS 7425 0
law 7508
subst 7507 7497 7493 7509 7505
subst 7496 7497 7451 7506 7510
= 7490 147
+ 7484 0
+ 7317 8
= 7513 7514
+ 7350 8
+ 7516 0
+ 7358 8
= 7517 7518
all 7519
spec 32 59 283
spec 7520 0 7521
spec 7515 8 7522
refl 7488
law 7524
subst 7512 7487 7492 7523 7525
subst 7491 7493 7451 7511 7526
addS 60 8
law 7528
subst 7486 7488 7451 7527 7529
= 7481 6767
refl 7479
law 7532
subst 7531 58 60 283 7533
subst 7482 7483 7451 7530 7534
mulS 9 0
law 7536
subst 7478 7479 7451 7535 7537
intro 7538
gen 7539
mp 7454 7476 7540
gen 7541
mp 63 7449 7542
intro 7543
* 54 147
= 7545 147
imp 56 7546
all 7547
* 54 1
= 7549 1
ind 56
mul0 54
law 7552
mp 7550 7551 7553
* 54 9
= 7555 0
+ 399 54
= 7557 0
s 563
+ 399 1
s 7560
= 7561 0
s 55
s 399
= 7564 147
refl 7563
law 7566
subst 7565 55 0 283 7567
= 7561 147
add0 55
law 7570
refl 7559
law 7572
subst 7569 563 55 7571 7573
subst 7562 7563 147 7568 7574
addS 55 1
law 7576
subst 7558 7559 147 7575 7577
mulS 54 0
law 7579
subst 7556 1474 147 7578 7580
intro 7581
gen 7582
mp 7548 7554 7583
mp 57 7544 7584
intro 7585
* 1 147
= 7587 1
imp 52 7588
all 7589
* 1 1
= 7591 1
ind 52
mul0 1
law 7594
mp 7592 7593 7595
* 1 9
= 7597 0
+ 410 1
= 7599 0
add0 51
law 7601
subst 7600 51 1 283 7602
mulS 1 0
law 7604
subst 7598 942 1 7603 7605
intro 7606
gen 7607
mp 7590 7596 7608
mp 53 7586 7609
intro 7610
= 97 28
= 96 20
imp 7612 7613
= 112 11
imp 7615 2537
all 7616
spec 43 20 283
spec 7617 8 7618
spec 7614 0 7619
= 4873 0
spec 17 8 6425
subst 7621 16 11 7622 283
subst 3241 45 11 7623 6906
mp 39 7620 7624
intro 7625
gen 7626
gen 7627
gen 7628
mp 50 7611 7629
intro 7630
+ 20 147
= 7632 3718
imp 7633 40
imp 41 7634
all 7635
= 1030 2
imp 7637 88
ind 41
subst 7242 2 0 1164 283
subst 187 1030 0 7640 6778
intro 7641
mp 7638 7639 7642
= 6860 12
inj 28 11
law 7645
+ 96 9
= 7647 0
subst 7648 3718 12 7394 283
= 0 7647
addS 20 0
law 7651
refl 7632
law 7653
subst 7650 7632 6860 7652 7654
subst 6863 7632 12 7649 7655
mp 7644 7646 7656
mp 39 283 7657
intro 7658
intro 7659
gen 7660
mp 7636 7643 7661
gen 7662
gen 7663
mp 44 7631 7664
intro 7665
+ 96 21
= 7667 0
+ 188 8
= 7669 0
+ 3667 0
+ 3685 0
+ 20 97
= 7672 7673
spec 7038 20 7039
spec 7674 0 7675
= 7669 16
spec 6875 8 6876
refl 22
law 7679
subst 7677 21 3667 7678 7680
subst 7670 7671 34 7676 7681
= 0 7669
+ 96 28
= 4325 7684
= 7170 7080
all 7686
spec 26 20 283
spec 7687 8 7688
spec 7685 0 7689
subst 7683 22 23 7690 7680
subst 7668 22 34 7682 7691
gen 7692
gen 7693
gen 7694
mp 38 7666 7695
intro 7696
+ 20 16
= 0 2002
spec 7687 0 7688
spec 7037 8 7700
refl 29
law 7702
subst 7699 29 7698 7701 7703
= 7667 97
refl 23
law 7706
subst 7705 11 16 6786 7707
subst 7668 7698 29 7704 7708
subst 7670 23 29 7709 7690
gen 7710
gen 7711
gen 7712
mp 33 7697 7713
intro 7714
+ 21 147
+ 20 3718
= 7716 7717
imp 24 7718
all 7719
+ 11 1
+ 8 2
= 7721 7722
ind 24
+ 21 1
= 7725 0
= 21 28
= 0 1030
refl 2
law 7729
subst 7728 2 0 1164 7730
refl 11
law 7732
subst 7727 0 2 7731 7733
add0 11
law 7735
subst 7726 11 7722 7734 7736
mp 7723 7724 7737
+ 188 9
= 7739 0
s 22
s 7669
= 7742 0
s 23
s 7667
= 7745 0
+ 20 12
+ 96 4089
= 7748 97
subst 3729 3718 12 7394 3831
refl 7747
law 7751
subst 7749 12 3718 7750 7752
= 0 7748
addS 20 11
law 7755
subst 7754 7747 7744 7756 7752
subst 7746 7747 7717 7753 7757
= 7742 147
refl 7741
law 7760
subst 7759 22 23 283 7761
subst 7743 7744 7717 7758 7762
addS 21 0
law 7764
subst 7740 7741 7717 7763 7765
intro 7766
gen 7767
mp 7720 7738 7768
gen 7769
gen 7770
mp 27 7715 7771
intro 7772
+ 147 8
= 3718 7774
imp 17 7775
all 7776
= 2 5
ind 17
= 0 1024
refl 5
law 7781
subst 7780 5 0 6410 7782
subst 7240 0 5 7783 1164
mp 7778 7779 7784
+ 9 20
= 0 7786
spec 14 0 283
spec 13 8 7788
refl 7774
law 7790
subst 7787 7774 3719 7789 7791
= 4089 147
refl 12
law 7794
subst 7793 11 16 283 7795
subst 4233 3719 7774 7792 7796
subst 3730 12 7774 7797 7394
intro 7798
gen 7799
mp 7777 7785 7800
gen 7801
mp 19 7773 7802
intro 7803
s 3718
= 388 7805
imp 13 7806
all 7807
+ 147 1
= 7809 6430
ind 13
+ 9 1
= 7812 0
subst 6730 0 2 7731 6752
add0 147
law 7815
subst 7813 147 6430 7814 7816
mp 7810 7811 7817
s 10
s 338
= 7820 0
s 12
s 4089
= 7823 147
refl 7822
law 7825
subst 7824 12 3718 7750 7826
= 7820 147
refl 7819
law 7829
subst 7828 10 12 283 7830
subst 7821 7822 7805 7827 7831
addS 9 0
law 7833
subst 650 7819 7805 7832 7834
intro 7835
gen 7836
mp 7808 7818 7837
gen 7838
mp 15 7804 7839
intro 7840
+ 1 147
= 7842 147
imp 6 7843
all 7844
ind 6
mp 761 7846 1038
+ 1 9
= 7848 0
s 5
s 1024
= 7851 147
refl 7850
law 7853
subst 7852 5 0 283 7854
addS 1 0
law 7856
subst 7849 7850 147 7855 7857
intro 7858
gen 7859
mp 7845 7847 7860
mp 7 7841 7861
intro 7862
gen 1164
mp 4 7863 7864"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ n0)) → False)) → False) → (((n1 = n2) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ n0)) → False)) → False) → (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ n0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n1) → False)) → False) → (n4 = n3)) → ((((∀ n6 : Nat, (((n1 + n6) = n3) → False)) → False) → (n4 = (Nat.succ n3))) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False) → (n5 = n3)) → ((((∀ n6 : Nat, (((n2 + n6) = n3) → False)) → False) → (n5 = (Nat.succ n3))) → False)) → False) → ((n4 = n5) → False))))))) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ n0))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ n0))) → (((n1 = n2) → False) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ n0))) → (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ n0))) → ((((∃ n6 : Nat, (((Nat.succ n3) + n6) = n1)) → (n4 = n3)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n3)) → (n4 = (Nat.succ n3)))) → ((((∃ n6 : Nat, (((Nat.succ n3) + n6) = n2)) → (n5 = n3)) ∧ ((∃ n6 : Nat, ((n2 + n6) = n3)) → (n5 = (Nat.succ n3)))) → ((n4 = n5) → False))))))))))))))) :=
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
