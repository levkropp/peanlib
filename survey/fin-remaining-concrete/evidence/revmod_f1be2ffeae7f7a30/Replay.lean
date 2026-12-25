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
  peanis_table% "v n7
v n4
+ 0 1
z
s 3
+ 2 4
v n8
= 5 6
v n6
v n5
+ 8 9
= 10 6
v n2
v n1
+ 12 13
+ 14 4
= 15 6
s 12
v n0
+ 17 18
v n9
= 19 20
bot
imp 21 22
all 23
imp 24 22
v n3
* 6 26
+ 27 12
+ 9 0
= 28 29
= 6 3
+ 1 8
= 18 32
imp 31 33
+ 4 18
= 35 20
imp 36 22
all 37
imp 38 22
s 13
+ 40 18
= 41 20
imp 42 22
all 43
imp 44 22
* 20 18
+ 46 13
= 47 29
imp 48 22
all 49
imp 50 22
imp 51 22
imp 45 52
imp 53 22
imp 39 54
imp 55 22
imp 34 56
imp 57 22
= 18 13
imp 58 59
imp 30 60
imp 25 61
imp 16 62
imp 11 63
imp 7 64
all 65
all 66
all 67
all 68
all 69
all 70
all 71
all 72
all 73"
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
* 0 54
= 55 0
all 56
* 54 0
= 58 0
all 59
* 9 0
* 8 0
+ 62 0
= 61 63
all 64
all 65
* 0 8
= 62 67
all 68
all 69
* 20 11
* 20 8
* 20 0
+ 72 73
= 71 74
all 75
all 76
all 77
* 21 0
+ 73 62
= 79 80
all 81
all 82
all 83
= 62 1
bot
imp 85 86
all 87
imp 88 86
all 89
= 11 8
imp 91 86
all 92
imp 93 86
all 94
= 5 8
imp 96 86
all 97
imp 98 86
all 99
= 11 9
imp 101 86
all 102
imp 103 86
all 104
= 8 0
= 28 8
imp 107 86
all 108
imp 109 86
imp 106 110
all 111
all 112
v n3
+ 114 0
= 115 20
imp 116 86
all 117
imp 118 86
= 115 8
imp 120 86
all 121
imp 122 86
imp 110 123
imp 119 124
all 125
all 126
all 127
v n4
+ 129 0
= 130 114
imp 131 86
all 132
imp 133 86
+ 129 20
+ 135 0
+ 114 8
= 136 137
imp 138 86
all 139
imp 140 86
imp 110 141
imp 134 142
all 143
all 144
all 145
all 146
* 129 20
+ 148 0
* 114 8
= 149 150
imp 151 86
all 152
imp 153 86
imp 110 154
imp 134 155
all 156
all 157
all 158
all 159
+ 137 0
= 161 21
imp 162 86
all 163
imp 164 86
imp 165 119
all 166
all 167
all 168
s 20
+ 170 0
= 171 9
imp 172 86
all 173
imp 174 86
imp 110 175
all 176
all 177
= 10 8
imp 179 86
all 180
imp 181 86
imp 182 86
all 183
= 171 8
imp 185 86
all 186
imp 187 86
imp 106 86
imp 188 189
all 190
all 191
= 0 1
imp 193 86
s 0
= 8 195
imp 196 86
all 197
imp 198 86
imp 194 199
all 200
imp 110 86
= 11 20
imp 203 86
all 204
imp 205 86
imp 202 206
all 207
all 208
imp 189 188
imp 110 210
all 211
all 212
imp 206 106
imp 110 214
all 215
all 216
+ 54 0
= 218 8
imp 219 86
all 220
imp 221 86
= 28 72
imp 223 86
all 224
imp 225 86
imp 222 226
all 227
all 228
= 73 8
imp 230 86
all 231
imp 232 86
imp 194 110
imp 233 234
all 235
all 236
= 11 1
imp 238 86
all 239
imp 240 86
imp 241 193
all 242
* 114 0
= 244 20
imp 245 86
all 246
imp 247 86
= 244 21
imp 249 86
all 250
imp 251 86
= 244 8
imp 253 86
all 254
imp 255 86
imp 252 256
imp 248 257
all 258
all 259
all 260
imp 252 248
imp 256 262
all 263
all 264
all 265
+ 20 150
+ 1 244
= 267 268
imp 269 86
all 270
imp 271 86
imp 272 86
all 273
imp 274 86
imp 275 233
all 276
all 277
+ 20 129
v n5
* 280 8
+ 279 281
+ 20 114
* 280 0
+ 283 284
= 282 285
imp 286 86
all 287
imp 288 86
imp 289 86
all 290
imp 291 86
+ 129 281
+ 114 284
= 293 294
imp 295 86
all 296
imp 297 86
imp 298 86
all 299
imp 300 86
imp 292 301
all 302
all 303
all 304
all 305
* 129 8
+ 114 307
* 129 0
+ 20 309
= 308 310
imp 311 86
all 312
imp 313 86
imp 314 86
all 315
imp 316 86
+ 20 307
+ 114 309
= 318 319
imp 320 86
all 321
imp 322 86
imp 323 86
all 324
imp 325 86
imp 317 326
all 327
all 328
all 329
imp 301 292
all 331
all 332
all 333
all 334
imp 233 275
all 336
all 337
+ 114 20
+ 339 309
= 308 340
imp 341 86
all 342
imp 343 86
imp 344 86
all 345
imp 346 86
imp 347 256
imp 256 347
imp 349 86
imp 348 350
imp 351 86
all 352
all 353
all 354
+ 283 0
= 356 8
imp 357 86
all 358
imp 359 86
imp 188 360
imp 317 361
all 362
all 363
all 364
= 10 20
imp 366 86
all 367
imp 368 86
imp 202 369
all 370
all 371
+ 8 114
= 171 373
imp 374 86
all 375
imp 376 86
imp 377 110
imp 317 378
all 379
all 380
all 381
= 171 114
imp 383 86
all 384
imp 385 86
= 10 114
imp 387 86
all 388
imp 389 86
imp 390 106
imp 386 391
imp 317 392
all 393
all 394
all 395
+ 114 281
+ 20 284
= 397 398
imp 399 86
all 400
imp 401 86
imp 402 86
all 403
imp 404 86
= 293 398
imp 406 86
all 407
imp 408 86
imp 409 86
all 410
imp 411 86
imp 405 412
imp 301 413
all 414
all 415
all 416
all 417
imp 222 199
all 419
= 218 9
imp 421 86
all 422
imp 423 86
all 424
s 114
= 10 426
imp 427 86
all 428
imp 429 86
* 426 0
+ 431 8
= 432 20
imp 433 86
all 434
imp 435 86
imp 436 86
imp 430 437
imp 438 86
imp 439 86
all 440
imp 441 86
all 442
all 443
+ 72 0
= 445 114
imp 446 86
imp 390 447
imp 448 86
imp 449 86
all 450
imp 451 86
imp 452 86
all 453
imp 454 86
imp 222 455
all 456
all 457
= 20 1
= 8 1
imp 459 460
= 218 114
imp 462 86
all 463
imp 464 86
= 10 129
imp 466 86
all 467
imp 468 86
* 114 20
+ 470 0
= 471 129
imp 472 86
imp 469 473
imp 474 86
imp 475 86
all 476
imp 477 86
imp 465 478
imp 479 86
imp 461 480
imp 481 86
imp 449 482
all 483
all 484
all 485
all 486
imp 460 193
= 218 20
imp 489 86
all 490
imp 491 86
imp 492 452
imp 493 86
imp 488 494
imp 495 86
imp 496 86
all 497
imp 498 86
all 499
all 500
s 129
+ 502 0
s 280
= 503 504
imp 505 86
all 506
imp 507 86
* 502 8
+ 509 114
= 510 280
* 502 0
+ 512 20
= 513 280
imp 514 206
imp 511 515
imp 508 516
all 517
all 518
all 519
all 520
all 521
all 522
+ 426 0
= 524 280
imp 525 86
all 526
imp 527 86
* 129 114
+ 529 20
= 530 280
imp 531 86
imp 528 532
imp 533 86
= 10 280
imp 535 86
all 536
imp 537 86
+ 307 0
= 539 280
imp 540 86
imp 538 541
imp 542 86
= 114 8
= 20 0
imp 545 86
imp 544 546
imp 547 86
imp 543 548
imp 534 549
all 550
all 551
all 552
all 553
all 554
all 555
= 0 114
imp 459 557
+ 244 8
= 559 129
imp 560 86
all 561
imp 562 86
imp 563 86
imp 390 564
imp 565 86
imp 465 566
imp 567 86
imp 558 568
imp 569 86
imp 570 449
imp 482 571
imp 465 572
all 573
all 574
all 575
all 576
imp 570 446
imp 482 578
all 579
all 580
all 581
all 582
= 0 20
imp 460 584
+ 73 8
= 586 114
imp 587 86
all 588
imp 589 86
imp 590 86
imp 369 591
imp 592 86
imp 492 593
imp 594 86
imp 585 595
imp 596 86
+ 129 244
= 267 598
imp 599 86
all 600
imp 601 86
imp 602 86
all 603
imp 604 86
imp 597 605
all 606
all 607
all 608
+ 20 244
= 267 610
imp 611 86
all 612
imp 613 86
imp 614 86
all 615
imp 616 86
all 617
all 618
* 1 8
+ 114 620
+ 20 51
= 621 622
imp 623 86
all 624
imp 625 86
imp 626 86
all 627
imp 628 86
imp 629 106
imp 106 629
imp 631 86
imp 630 632
imp 633 86
all 634
all 635
= 129 1
= 8 114
imp 637 638
= 218 280
imp 640 86
all 641
imp 642 86
= 171 280
imp 644 86
all 645
imp 646 86
+ 284 20
= 648 129
imp 649 86
all 650
imp 651 86
imp 652 86
imp 647 653
imp 654 86
imp 643 655
imp 656 86
imp 639 657
imp 658 86
imp 637 584
+ 284 8
= 661 114
imp 662 86
all 663
imp 664 86
imp 665 86
imp 538 666
imp 667 86
imp 643 668
imp 669 86
imp 660 670
imp 671 86
v n6
* 673 8
+ 280 674
* 673 0
+ 129 676
= 675 677
imp 678 86
all 679
imp 680 86
imp 681 86
all 682
imp 683 86
imp 684 106
imp 106 684
imp 686 86
imp 685 687
imp 688 86
imp 672 689
imp 659 690
all 691
all 692
all 693
all 694
all 695
imp 188 86
imp 697 206
all 698
all 699
= 339 11
imp 545 701
imp 544 702
all 703
all 704
all 705
all 706
= 195 218
all 708
* 1 20
+ 710 0
= 8 711
imp 106 712
all 713
all 714
all 715
+ 673 280
= 717 20
+ 129 114
= 719 8
+ 676 129
+ 284 114
+ 721 722
= 723 586
imp 720 724
imp 718 725
all 726
all 727
all 728
all 729
all 730
all 731
all 732
v n8
= 734 1
= 8 8
imp 735 736
v n9
= 218 738
imp 739 86
all 740
imp 741 86
= 171 738
imp 743 86
all 744
imp 745 86
* 738 0
+ 747 20
= 748 20
imp 749 86
all 750
imp 751 86
imp 752 86
imp 746 753
imp 754 86
imp 742 755
imp 756 86
imp 737 757
imp 758 86
+ 673 734
v n10
* 761 8
+ 760 762
* 761 0
+ 114 764
= 763 765
imp 766 86
all 767
imp 768 86
imp 769 86
all 770
imp 771 86
= 0 8
imp 772 773
imp 773 772
imp 775 86
imp 774 776
+ 129 673
= 0 778
imp 735 779
= 10 738
imp 781 86
all 782
imp 783 86
+ 747 8
v n7
+ 280 786
= 785 787
imp 788 86
all 789
imp 790 86
imp 791 86
imp 784 792
imp 793 86
imp 742 794
imp 795 86
imp 780 796
imp 797 86
= 738 1
= 8 787
imp 799 800
= 218 761
imp 802 86
all 803
imp 804 86
= 171 761
imp 806 86
all 807
imp 808 86
+ 764 20
= 810 760
imp 811 86
all 812
imp 813 86
imp 814 86
imp 809 815
imp 816 86
imp 805 817
imp 818 86
imp 801 819
imp 820 86
imp 799 584
= 10 761
imp 823 86
all 824
imp 825 86
+ 764 8
= 827 114
imp 828 86
all 829
imp 830 86
imp 831 86
imp 826 832
imp 833 86
imp 805 834
imp 835 86
imp 822 836
imp 837 86
+ 786 738
v n11
* 840 8
+ 839 841
* 840 0
+ 129 843
= 842 844
imp 845 86
all 846
imp 847 86
imp 848 86
all 849
imp 850 86
imp 851 106
imp 106 851
imp 853 86
imp 852 854
imp 855 86
imp 838 856
imp 821 857
= 761 1
= 8 760
imp 859 860
= 218 840
imp 862 86
all 863
imp 864 86
= 171 840
imp 866 86
all 867
imp 868 86
+ 843 20
= 870 839
imp 871 86
all 872
imp 873 86
imp 874 86
imp 869 875
imp 876 86
imp 865 877
imp 878 86
imp 861 879
imp 880 86
imp 859 557
= 10 840
imp 883 86
all 884
imp 885 86
+ 843 8
= 887 129
imp 888 86
all 889
imp 890 86
imp 891 86
imp 886 892
imp 893 86
imp 865 894
imp 895 86
imp 882 896
imp 897 86
+ 734 761
v n12
* 900 8
+ 899 901
* 900 0
+ 280 903
= 902 904
imp 905 86
all 906
imp 907 86
imp 908 86
all 909
imp 910 86
imp 911 106
imp 106 911
imp 913 86
imp 912 914
imp 915 86
imp 898 916
imp 881 917
all 918
= 840 1
= 8 839
imp 920 921
= 218 900
imp 923 86
all 924
imp 925 86
= 171 900
imp 927 86
all 928
imp 929 86
+ 903 20
= 931 899
imp 932 86
all 933
imp 934 86
imp 935 86
imp 930 936
imp 937 86
imp 926 938
imp 939 86
imp 922 940
imp 941 86
imp 920 584
= 10 900
imp 944 86
all 945
imp 946 86
+ 903 8
= 948 114
imp 949 86
all 950
imp 951 86
imp 952 86
imp 947 953
imp 954 86
imp 926 955
imp 956 86
imp 943 957
imp 958 86
+ 738 840
v n13
* 961 8
+ 960 962
* 961 0
+ 129 964
= 963 965
imp 966 86
all 967
imp 968 86
imp 969 86
all 970
imp 971 86
imp 972 106
imp 106 972
imp 974 86
imp 973 975
imp 976 86
imp 959 977
imp 942 978
all 979
all 980
= 900 1
imp 982 638
= 218 961
imp 984 86
all 985
imp 986 86
= 171 961
imp 988 86
all 989
imp 990 86
+ 964 20
= 992 129
imp 993 86
all 994
imp 995 86
imp 996 86
imp 991 997
imp 998 86
imp 987 999
imp 1000 86
imp 983 1001
imp 1002 86
imp 982 584
= 10 961
imp 1005 86
all 1006
imp 1007 86
+ 964 8
= 1009 114
imp 1010 86
all 1011
imp 1012 86
imp 1013 86
imp 1008 1014
imp 1015 86
imp 987 1016
imp 1017 86
imp 1004 1018
imp 1019 86
v n14
* 1021 8
+ 280 1022
* 1021 0
+ 129 1024
= 1023 1025
imp 1026 86
all 1027
imp 1028 86
imp 1029 86
all 1030
imp 1031 86
imp 1032 106
imp 106 1032
imp 1034 86
imp 1033 1035
imp 1036 86
imp 1020 1037
imp 1003 1038
all 1039
all 1040
all 1041
hyp
spec 695 734 1043
spec 1042 778 1044
spec 981 8 1045
spec 919 0 1046
spec 858 8 1047
mp 798 1048 1043
mp 759 1049 1043
mp 774 1043 1043
intro 1051
intro 1052
mp 777 1050 1053
intro 1054
dne 1055
* 734 114
+ 778 1057
+ 8 734
= 1058 1059
* 738 129
+ 787 1061
+ 20 747
= 1062 1063
imp 1064 86
all 1065
imp 1066 86
spec 770 114 1043
* 734 54
+ 8 1069
= 1058 1070
spec 1065 54 1043
= 1062 0
* 738 54
+ 20 1074
= 0 1075
= 1075 28
spec 56 734 1043
refl 1070
law 1079
subst 1077 1069 734 1078 1080
subst 1076 1070 1059 1081 1080
subst 1073 1059 1070 1082 1043
mp 1071 1072 1083
intro 1084
mp 1067 1068 1085
intro 1086
intro 1087
+ 1057 20
= 1089 787
+ 21 54
= 1091 734
= 717 734
+ 786 129
+ 1094 54
= 1095 734
+ 0 280
+ 1097 54
= 1098 738
+ 786 673
= 1100 738
+ 339 54
= 1102 738
+ 1061 114
+ 673 0
= 1104 1105
+ 20 738
= 1062 1107
imp 1106 1108
imp 1103 1109
imp 1101 1110
imp 1099 1111
+ 16 54
= 1113 761
+ 734 786
= 1115 761
+ 719 54
= 1117 761
* 761 280
+ 1119 129
+ 786 0
= 1120 1121
+ 1059 1119
+ 114 761
= 1123 1124
imp 1122 1125
imp 1118 1126
imp 1116 1127
imp 1114 1128
all 1129
= 1113 20
+ 738 734
= 1132 20
+ 280 129
+ 1134 54
= 1135 20
* 840 673
+ 1137 280
+ 734 0
= 1138 1139
+ 8 738
+ 1141 1137
= 1142 135
imp 1140 1143
imp 1136 1144
imp 1133 1145
imp 1131 1146
all 1147
all 1148
+ 114 738
= 1150 20
+ 717 54
= 1152 20
* 900 786
+ 1154 673
+ 738 0
= 1155 1156
+ 373 1154
+ 280 20
= 1158 1159
imp 1157 1160
imp 1153 1161
imp 1151 1162
imp 1131 1163
all 1164
all 1165
all 1166
+ 114 129
= 1168 20
+ 1100 54
= 1170 20
* 961 734
+ 1172 786
= 1173 130
+ 373 1172
+ 673 20
= 1175 1176
imp 1174 1177
imp 1171 1178
imp 1169 1179
imp 1131 1180
all 1181
all 1182
all 1183
all 1184
+ 787 54
= 1186 20
* 1021 738
+ 1188 280
= 1189 130
+ 373 1188
+ 786 20
= 1191 1192
imp 1190 1193
imp 1187 1194
imp 1169 1195
imp 1131 1196
all 1197
all 1198
all 1199
all 1200
all 1201
+ 280 673
+ 1203 54
= 1204 20
v n15
* 1206 761
+ 1207 280
= 1208 130
+ 373 1207
= 1210 1176
imp 1209 1211
imp 1205 1212
imp 1169 1213
imp 1131 1214
all 1215
all 1216
all 1217
all 1218
all 1219
all 1220
+ 786 280
= 1222 130
+ 373 786
= 1224 1176
imp 1223 1225
imp 1205 1226
imp 1169 1227
imp 1131 1228
all 1229
all 1230
all 1231
all 1232
all 1233
all 1234
all 1235
+ 786 114
+ 1237 0
+ 279 734
= 1238 1239
imp 1240 86
all 1241
imp 1242 86
+ 1239 0
= 1244 1237
imp 1245 86
all 1246
imp 1247 86
+ 114 280
+ 1249 738
+ 1250 0
= 1251 8
imp 1252 86
all 1253
imp 1254 86
= 11 1250
imp 1256 86
all 1257
imp 1258 86
= 1239 0
imp 1259 1260
imp 1255 1261
spec 216 1224 1043
spec 1262 1176 1263
s 1237
+ 1265 0
= 1266 1239
imp 1267 86
all 1268
imp 1269 86
imp 1270 86
+ 734 129
s 1272
+ 1273 0
= 1274 8
imp 1275 86
all 1276
imp 1277 86
imp 1278 86
= 11 1272
imp 1280 86
all 1281
imp 1282 86
imp 1279 1283
spec 699 1176 1043
spec 1284 1224 1285
+ 114 114
+ 673 786
+ 1288 54
+ 1287 1289
+ 280 8
+ 1290 1291
+ 1292 1239
s 1293
+ 1294 0
= 1295 1293
imp 1296 86
all 1297
imp 1298 86
+ 20 20
+ 1300 1204
+ 1301 130
+ 1302 1224
spec 183 1303 1043
+ 8 20
+ 1305 54
+ 129 280
+ 1306 1307
+ 1308 114
+ 734 673
+ 1309 1310
+ 1311 1265
+ 1312 0
= 1313 1293
imp 1314 86
all 1315
imp 1316 86
= 1295 1312
imp 1318 86
all 1319
imp 1320 86
+ 129 129
+ 786 734
+ 1323 54
+ 1322 1324
+ 1325 1176
+ 1326 1250
s 1327
+ 1328 0
+ 283 54
+ 1330 1203
+ 1331 129
+ 738 786
+ 1332 1333
+ 1334 1273
= 1329 1335
imp 1336 86
all 1337
imp 1338 86
+ 1335 0
= 1340 8
imp 1341 86
all 1342
imp 1343 86
= 1329 8
imp 1345 86
all 1346
imp 1347 86
imp 1344 1348
imp 1339 1349
+ 280 280
+ 734 738
+ 1352 54
+ 1351 1353
+ 1354 1237
+ 778 761
+ 1355 1356
s 1357
+ 1358 0
= 1359 20
imp 1360 86
all 1361
imp 1362 86
= 1359 8
imp 1364 86
all 1365
imp 1366 86
imp 110 1367
imp 1363 1368
all 1369
+ 1113 1168
+ 1371 20
+ 1372 1222
s 1176
+ 1373 1374
s 1303
spec 127 1376 1043
spec 1370 1375 1377
spec 1350 1303 1378
+ 1376 1
= 1380 1375
spec 1319 1 1043
+ 1294 1
= 1383 0
* 54 8
s 54
* 1386 20
* 54 114
* 54 129
* 54 280
* 54 673
* 54 786
+ 1392 1386
+ 1391 1393
+ 1390 1394
+ 1389 1395
+ 1388 1396
+ 1387 1397
+ 1385 1398
+ 58 1399
= 0 1312
= 1312 0
* 54 20
* 1 673
+ 1392 54
+ 1404 1405
+ 1390 1406
+ 1389 1407
+ 1388 1408
+ 1403 1409
+ 1385 1410
+ 58 1411
* 1 114
* 1 129
* 1 280
* 1 786
+ 1416 54
+ 1391 1417
+ 1415 1418
+ 1414 1419
+ 1413 1420
+ 1403 1421
+ 620 1422
+ 51 1423
+ 1412 1424
+ 1411 1423
= 1426 1399
+ 54 1
= 1428 54
* 54 734
+ 1430 54
+ 1416 1431
+ 1391 1432
+ 1390 1433
+ 1389 1434
+ 1388 1435
+ 1403 1436
* 1 734
+ 1438 54
+ 1392 1439
+ 1404 1440
+ 1415 1441
+ 1414 1442
+ 1388 1443
+ 710 1444
+ 1437 1445
* 1386 114
+ 1430 1386
+ 1392 1448
+ 1391 1449
+ 1390 1450
+ 1389 1451
+ 1447 1452
+ 1403 1453
= 1446 1454
+ 58 1437
+ 51 1445
+ 1456 1457
+ 58 1454
= 1458 1459
imp 1455 1460
imp 1429 1461
* 54 738
+ 1463 54
+ 1438 1464
+ 1392 1465
+ 1391 1466
+ 1390 1467
+ 1389 1468
+ 1388 1469
* 1 738
+ 1471 54
+ 1430 1472
+ 1416 1473
+ 1404 1474
+ 1415 1475
+ 1389 1476
+ 1413 1477
+ 1470 1478
= 1479 8
+ 58 1470
+ 51 1478
+ 1481 1482
+ 58 8
= 1483 1484
imp 1480 1485
imp 1429 1486
all 1487
= 1428 20
* 54 761
+ 1490 54
+ 1471 1491
+ 1430 1492
+ 1392 1493
+ 1391 1494
+ 1390 1495
+ 1389 1496
* 1 761
+ 1498 54
+ 1463 1499
+ 1438 1500
+ 1416 1501
+ 1404 1502
+ 1390 1503
+ 1414 1504
+ 1497 1505
= 1506 8
+ 58 1497
+ 51 1505
+ 1508 1509
= 1510 586
imp 1507 1511
imp 1489 1512
all 1513
all 1514
* 54 840
+ 1516 54
+ 1498 1517
+ 1463 1518
+ 1430 1519
+ 1392 1520
+ 1391 1521
+ 1390 1522
+ 1523 114
= 1524 8
+ 58 1523
+ 51 114
+ 1526 1527
= 1528 586
imp 1525 1529
imp 1489 1530
all 1531
all 1532
all 1533
+ 58 129
+ 1535 1527
= 1536 586
imp 720 1537
imp 1489 1538
all 1539
all 1540
all 1541
all 1542
+ 54 280
= 1544 20
+ 1535 722
= 1546 586
imp 720 1547
imp 1545 1548
all 1549
all 1550
all 1551
all 1552
all 1553
spec 732 54 1043
spec 1554 1 1555
spec 1543 1411 1556
spec 1534 1423 1557
spec 1515 54 1558
spec 1488 1399 1559
spec 1462 0 1560
spec 3 54 1043
mp 1429 1561 1562
+ 1410 1422
= 1564 1398
+ 1436 1444
= 1566 1453
+ 58 1436
+ 51 1444
+ 1568 1569
+ 58 1453
= 1570 1571
imp 1567 1572
imp 1429 1573
+ 1469 1477
= 1575 8
+ 58 1469
+ 51 1477
+ 1577 1578
= 1579 1484
imp 1576 1580
imp 1429 1581
all 1582
+ 1496 1504
= 1584 8
+ 58 1496
+ 51 1504
+ 1586 1587
= 1588 586
imp 1585 1589
imp 1489 1590
all 1591
all 1592
+ 1522 114
= 1594 8
+ 58 1522
+ 1596 1527
= 1597 586
imp 1595 1598
imp 1489 1599
all 1600
all 1601
all 1602
spec 1543 1410 1556
spec 1603 1422 1604
spec 1593 54 1605
spec 1583 1398 1606
spec 1574 8 1607
mp 1429 1608 1562
+ 1409 1421
= 1610 1397
+ 54 54
= 1612 1386
+ 1435 1443
= 1614 1452
+ 58 1435
+ 58 1443
+ 1616 1617
* 1386 0
+ 1619 1452
= 1618 1620
imp 1615 1621
imp 1613 1622
+ 1468 1476
= 1624 8
+ 58 1468
+ 58 1476
+ 1626 1627
+ 1619 8
= 1628 1629
imp 1625 1630
imp 1613 1631
all 1632
= 1612 20
+ 1495 1503
= 1635 8
+ 58 1495
+ 58 1503
+ 1637 1638
= 1639 586
imp 1636 1640
imp 1634 1641
all 1642
all 1643
+ 1521 114
= 1645 8
+ 58 1521
+ 58 114
+ 1647 1648
= 1649 586
imp 1646 1650
imp 1634 1651
all 1652
all 1653
all 1654
+ 1535 1648
= 1656 586
imp 720 1657
imp 1634 1658
all 1659
all 1660
all 1661
all 1662
spec 1554 54 1555
spec 1663 1409 1664
spec 1655 1421 1665
spec 1644 1386 1666
spec 1633 1397 1667
spec 1623 20 1668
= 1612 0
s 1428
= 1671 195
refl 1671
law 1673
subst 1672 1428 54 1562 1674
addS 54 1
law 1676
subst 1670 1671 1386 1675 1677
mp 1613 1669 1678
+ 1408 1420
= 1680 1396
+ 1434 1442
= 1682 1451
+ 58 1434
+ 51 1442
+ 1684 1685
+ 58 1451
= 1686 1687
imp 1683 1688
imp 1429 1689
+ 1467 1475
= 1691 8
+ 58 1467
+ 51 1475
+ 1693 1694
= 1695 1484
imp 1692 1696
imp 1429 1697
all 1698
+ 1494 1502
= 1700 8
+ 58 1494
+ 51 1502
+ 1702 1703
= 1704 586
imp 1701 1705
imp 1489 1706
all 1707
all 1708
+ 1520 114
= 1710 8
+ 58 1520
+ 1712 1527
= 1713 586
imp 1711 1714
imp 1489 1715
all 1716
all 1717
all 1718
spec 1543 1408 1556
spec 1719 1420 1720
spec 1709 54 1721
spec 1699 1396 1722
spec 1690 114 1723
mp 1429 1724 1562
+ 1407 1419
= 1726 1395
+ 1433 1441
= 1728 1450
+ 58 1433
+ 51 1441
+ 1730 1731
+ 58 1450
= 1732 1733
imp 1729 1734
imp 1429 1735
+ 1466 1474
= 1737 8
+ 58 1466
+ 51 1474
+ 1739 1740
= 1741 1484
imp 1738 1742
imp 1429 1743
all 1744
+ 1493 1501
= 1746 8
+ 58 1493
+ 51 1501
+ 1748 1749
= 1750 586
imp 1747 1751
imp 1489 1752
all 1753
all 1754
+ 1519 114
= 1756 8
+ 58 1519
+ 1758 1527
= 1759 586
imp 1757 1760
imp 1489 1761
all 1762
all 1763
all 1764
spec 1543 1407 1556
spec 1765 1419 1766
spec 1755 54 1767
spec 1745 1395 1768
spec 1736 129 1769
mp 1429 1770 1562
+ 1406 1418
= 1772 1394
+ 1432 1440
= 1774 1449
+ 58 1432
+ 51 1440
+ 1776 1777
+ 58 1449
= 1778 1779
imp 1775 1780
imp 1429 1781
+ 1465 1473
= 1783 8
+ 58 1465
+ 51 1473
+ 1785 1786
= 1787 1484
imp 1784 1788
imp 1429 1789
all 1790
+ 1492 1500
= 1792 8
+ 58 1492
+ 51 1500
+ 1794 1795
= 1796 586
imp 1793 1797
imp 1489 1798
all 1799
all 1800
+ 1518 114
= 1802 8
+ 58 1518
+ 1804 1527
= 1805 586
imp 1803 1806
imp 1489 1807
all 1808
all 1809
all 1810
spec 1543 1406 1556
spec 1811 1418 1812
spec 1801 54 1813
spec 1791 1394 1814
spec 1782 280 1815
mp 1429 1816 1562
+ 1405 1417
= 1818 1393
+ 1 54
= 1820 54
+ 1431 1439
= 1822 1448
+ 51 1431
+ 58 1439
+ 1824 1825
+ 58 1448
= 1826 1827
imp 1823 1828
imp 1821 1829
+ 1464 1472
= 1831 8
+ 51 1464
+ 58 1472
+ 1833 1834
= 1835 1484
imp 1832 1836
imp 1821 1837
all 1838
= 1820 20
+ 1491 1499
= 1841 8
+ 51 1491
+ 58 1499
+ 1843 1844
= 1845 586
imp 1842 1846
imp 1840 1847
all 1848
all 1849
+ 1517 114
= 1851 8
+ 51 1517
+ 1853 1648
= 1854 586
imp 1852 1855
imp 1840 1856
all 1857
all 1858
all 1859
+ 51 129
+ 1861 1648
= 1862 586
imp 720 1863
imp 1840 1864
all 1865
all 1866
all 1867
all 1868
+ 1 280
= 1870 20
+ 1861 722
= 1872 586
imp 720 1873
imp 1871 1874
all 1875
all 1876
all 1877
all 1878
all 1879
spec 732 1 1043
spec 1880 54 1881
spec 1869 1405 1882
spec 1860 1417 1883
spec 1850 54 1884
spec 1839 1393 1885
spec 1830 673 1886
spec 6 54 1043
mp 1821 1887 1888
+ 58 54
+ 51 54
+ 1890 1891
+ 58 1386
= 1892 1893
imp 1613 1894
imp 1429 1895
= 1612 8
= 1892 1484
imp 1897 1898
imp 1429 1899
all 1900
= 1892 586
imp 1897 1902
imp 1489 1903
all 1904
all 1905
+ 54 114
= 1907 8
+ 1890 1527
= 1909 586
imp 1908 1910
imp 1489 1911
all 1912
all 1913
all 1914
spec 1543 54 1556
spec 1915 54 1916
spec 1906 54 1917
spec 1901 1386 1918
spec 1896 786 1919
mp 1429 1920 1562
mp 1613 1921 1678
mp 1819 1889 1922
mp 1773 1817 1923
mp 1727 1771 1924
mp 1681 1725 1925
mp 1611 1679 1926
mp 1565 1609 1927
mp 1427 1563 1928
= 1374 1424
= 1373 1412
+ 1385 1437
= 1311 1932
= 1265 0
+ 1932 0
= 1312 1935
imp 1934 1936
imp 1933 1937
= 1334 8
= 1273 0
= 1335 11
imp 1940 1941
imp 1939 1942
all 1943
+ 1168 54
+ 1945 1288
+ 1946 280
+ 761 734
+ 1947 1948
= 1949 8
+ 1949 20
= 1951 11
imp 545 1952
imp 1950 1953
all 1954
all 1955
spec 706 1373 1043
spec 1956 1374 1957
spec 1944 1412 1958
spec 1938 1424 1959
= 1311 0
+ 1404 1417
+ 1415 1962
+ 1389 1963
+ 1388 1964
+ 1403 1965
+ 1385 1966
+ 58 1967
+ 1392 1
+ 1404 1969
+ 1390 1970
+ 1414 1971
+ 1413 1972
+ 710 1973
+ 620 1974
+ 51 1975
+ 1968 1976
+ 1967 1975
= 1978 1411
+ 1416 1439
+ 1404 1980
+ 1390 1981
+ 1389 1982
+ 1388 1983
+ 1403 1984
+ 1430 1
+ 1416 1986
+ 1391 1987
+ 1415 1988
+ 1414 1989
+ 1413 1990
+ 710 1991
+ 1985 1992
= 1993 1437
+ 58 1985
+ 51 1992
+ 1995 1996
= 1997 1456
imp 1994 1998
imp 1429 1999
+ 1438 1472
+ 1416 2001
+ 1391 2002
+ 1390 2003
+ 1389 2004
+ 1388 2005
+ 1463 1
+ 1438 2007
+ 1392 2008
+ 1404 2009
+ 1415 2010
+ 1414 2011
+ 1413 2012
+ 2006 2013
= 2014 8
+ 58 2006
+ 51 2013
+ 2016 2017
= 2018 1484
imp 2015 2019
imp 1429 2020
all 2021
+ 1471 1499
+ 1438 2023
+ 1392 2024
+ 1391 2025
+ 1390 2026
+ 1389 2027
+ 1490 1
+ 1471 2029
+ 1430 2030
+ 1416 2031
+ 1404 2032
+ 1415 2033
+ 1414 2034
+ 2028 2035
= 2036 8
+ 58 2028
+ 51 2035
+ 2038 2039
= 2040 586
imp 2037 2041
imp 1489 2042
all 2043
all 2044
* 1 840
+ 2046 54
+ 1498 2047
+ 1471 2048
+ 1430 2049
+ 1392 2050
+ 1391 2051
+ 1390 2052
+ 2053 114
= 2054 8
+ 58 2053
+ 2056 1527
= 2057 586
imp 2055 2058
imp 1489 2059
all 2060
all 2061
all 2062
spec 1543 1967 1556
spec 2063 1975 2064
spec 2045 54 2065
spec 2022 1411 2066
spec 2000 0 2067
mp 1429 2068 1562
+ 1966 1974
= 2070 1410
+ 1984 1991
= 2072 1436
+ 58 1984
+ 51 1991
+ 2074 2075
= 2076 1568
imp 2073 2077
imp 1429 2078
+ 2005 2012
= 2080 8
+ 58 2005
+ 51 2012
+ 2082 2083
= 2084 1484
imp 2081 2085
imp 1429 2086
all 2087
+ 2027 2034
= 2089 8
+ 58 2027
+ 51 2034
+ 2091 2092
= 2093 586
imp 2090 2094
imp 1489 2095
all 2096
all 2097
+ 2052 114
= 2099 8
+ 58 2052
+ 2101 1527
= 2102 586
imp 2100 2103
imp 1489 2104
all 2105
all 2106
all 2107
spec 1543 1966 1556
spec 2108 1974 2109
spec 2098 54 2110
spec 2088 1410 2111
spec 2079 8 2112
mp 1429 2113 1562
+ 1965 1973
= 2115 1409
+ 1983 1990
= 2117 1435
+ 58 1983
+ 51 1990
+ 2119 2120
= 2121 1616
imp 2118 2122
imp 1429 2123
+ 2004 2011
= 2125 8
+ 58 2004
+ 51 2011
+ 2127 2128
= 2129 1484
imp 2126 2130
imp 1429 2131
all 2132
+ 2026 2033
= 2134 8
+ 58 2026
+ 51 2033
+ 2136 2137
= 2138 586
imp 2135 2139
imp 1489 2140
all 2141
all 2142
+ 2051 114
= 2144 8
+ 58 2051
+ 2146 1527
= 2147 586
imp 2145 2148
imp 1489 2149
all 2150
all 2151
all 2152
spec 1543 1965 1556
spec 2153 1973 2154
spec 2143 54 2155
spec 2133 1409 2156
spec 2124 20 2157
mp 1429 2158 1562
+ 1964 1972
= 2160 1408
+ 1982 1989
= 2162 1434
+ 58 1982
+ 51 1989
+ 2164 2165
= 2166 1684
imp 2163 2167
imp 1429 2168
+ 2003 2010
= 2170 8
+ 58 2003
+ 51 2010
+ 2172 2173
= 2174 1484
imp 2171 2175
imp 1429 2176
all 2177
+ 2025 2032
= 2179 8
+ 58 2025
+ 51 2032
+ 2181 2182
= 2183 586
imp 2180 2184
imp 1489 2185
all 2186
all 2187
+ 2050 114
= 2189 8
+ 58 2050
+ 2191 1527
= 2192 586
imp 2190 2193
imp 1489 2194
all 2195
all 2196
all 2197
spec 1543 1964 1556
spec 2198 1972 2199
spec 2188 54 2200
spec 2178 1408 2201
spec 2169 114 2202
mp 1429 2203 1562
+ 1963 1971
= 2205 1407
+ 1981 1988
= 2207 1433
+ 58 1981
+ 51 1988
+ 2209 2210
= 2211 1730
imp 2208 2212
imp 1429 2213
+ 2002 2009
= 2215 8
+ 58 2002
+ 51 2009
+ 2217 2218
= 2219 1484
imp 2216 2220
imp 1429 2221
all 2222
+ 2024 2031
= 2224 8
+ 58 2024
+ 51 2031
+ 2226 2227
= 2228 586
imp 2225 2229
imp 1489 2230
all 2231
all 2232
+ 2049 114
= 2234 8
+ 58 2049
+ 2236 1527
= 2237 586
imp 2235 2238
imp 1489 2239
all 2240
all 2241
all 2242
spec 1543 1963 1556
spec 2243 1971 2244
spec 2233 54 2245
spec 2223 1407 2246
spec 2214 129 2247
mp 1429 2248 1562
+ 1962 1970
= 2250 1406
+ 1980 1987
= 2252 1432
+ 51 1980
+ 58 1987
+ 2254 2255
= 2256 1776
imp 2253 2257
imp 1821 2258
+ 2001 2008
= 2260 8
+ 51 2001
+ 58 2008
+ 2262 2263
= 2264 1484
imp 2261 2265
imp 1821 2266
all 2267
+ 2023 2030
= 2269 8
+ 51 2023
+ 58 2030
+ 2271 2272
= 2273 586
imp 2270 2274
imp 1840 2275
all 2276
all 2277
+ 2048 114
= 2279 8
+ 51 2048
+ 2281 1648
= 2282 586
imp 2280 2283
imp 1840 2284
all 2285
all 2286
all 2287
spec 1869 1962 1882
spec 2288 1970 2289
spec 2278 54 2290
spec 2268 1406 2291
spec 2259 280 2292
mp 1821 2293 1888
+ 1417 1969
= 2295 1405
+ 1 1
= 2297 1
+ 1439 1986
= 2299 1431
+ 51 1439
+ 51 1986
+ 2301 2302
= 2303 1824
imp 2300 2304
imp 2298 2305
+ 1472 2007
= 2307 8
+ 51 1472
+ 51 2007
+ 2309 2310
+ 51 8
= 2311 2312
imp 2308 2313
imp 2298 2314
all 2315
= 2297 20
+ 1499 2029
= 2318 8
+ 51 1499
+ 51 2029
+ 2320 2321
= 2322 586
imp 2319 2323
imp 2317 2324
all 2325
all 2326
+ 2047 114
= 2328 8
+ 51 2047
+ 2330 1527
= 2331 586
imp 2329 2332
imp 2317 2333
all 2334
all 2335
all 2336
+ 1861 1527
= 2338 586
imp 720 2339
imp 2317 2340
all 2341
all 2342
all 2343
all 2344
spec 1880 1 1881
spec 2345 1417 2346
spec 2337 1969 2347
spec 2327 1 2348
spec 2316 1405 2349
spec 2306 673 2350
spec 3 1 1043
mp 2298 2351 2352
+ 58 1
+ 1891 2354
= 2355 1890
imp 1429 2356
imp 1821 2357
= 1428 8
= 2355 1484
imp 2359 2360
imp 1821 2361
all 2362
= 2355 586
imp 2359 2364
imp 1840 2365
all 2366
all 2367
+ 1891 1648
= 2369 586
imp 1908 2370
imp 1840 2371
all 2372
all 2373
all 2374
spec 1869 54 1882
spec 2375 1 2376
spec 2368 54 2377
spec 2363 54 2378
spec 2358 786 2379
mp 1821 2380 1888
mp 1429 2381 1562
mp 2296 2353 2382
mp 2251 2294 2383
mp 2206 2249 2384
mp 2161 2204 2385
mp 2116 2159 2386
mp 2071 2114 2387
mp 1979 2069 2388
= 1222 1976
= 1372 1968
+ 1385 1985
= 1309 2392
= 1310 0
+ 2392 0
= 1311 2395
imp 2394 2396
imp 2393 2397
= 1332 8
= 1333 0
= 1334 11
imp 2400 2401
imp 2399 2402
all 2403
= 1947 8
+ 1947 20
= 2406 11
imp 545 2407
imp 2405 2408
all 2409
all 2410
spec 706 1372 1043
spec 2411 1222 2412
spec 2404 1968 2413
spec 2398 1976 2414
= 1309 0
+ 710 1965
+ 1385 2417
+ 58 2418
+ 1416 1
+ 1404 2420
+ 1415 2421
+ 1414 2422
+ 1413 2423
+ 1403 2424
+ 620 2425
+ 51 2426
+ 2419 2427
+ 2418 2426
= 2429 1967
+ 1413 1983
+ 1403 2431
+ 1438 1
+ 1416 2433
+ 1404 2434
+ 1415 2435
+ 1414 2436
+ 1388 2437
+ 710 2438
+ 2432 2439
= 2440 1985
+ 58 2432
+ 51 2439
+ 2442 2443
= 2444 1995
imp 2441 2445
imp 1429 2446
+ 1414 2004
+ 1388 2448
+ 1471 1
+ 1438 2450
+ 1416 2451
+ 1404 2452
+ 1415 2453
+ 1389 2454
+ 1413 2455
+ 2449 2456
= 2457 8
+ 58 2449
+ 51 2456
+ 2459 2460
= 2461 1484
imp 2458 2462
imp 1429 2463
all 2464
+ 1415 2026
+ 1389 2466
+ 1498 1
+ 1471 2468
+ 1438 2469
+ 1416 2470
+ 1404 2471
+ 1390 2472
+ 1414 2473
+ 2467 2474
= 2475 8
+ 58 2467
+ 51 2474
+ 2477 2478
= 2479 586
imp 2476 2480
imp 1489 2481
all 2482
all 2483
+ 1404 2051
+ 1390 2485
+ 2486 114
= 2487 8
+ 58 2486
+ 2489 1527
= 2490 586
imp 2488 2491
imp 1489 2492
all 2493
all 2494
all 2495
spec 1543 2418 1556
spec 2496 2426 2497
spec 2484 54 2498
spec 2465 1967 2499
spec 2447 0 2500
mp 1429 2501 1562
+ 2417 2425
= 2503 1966
+ 2431 2438
= 2505 1984
+ 58 2431
+ 51 2438
+ 2507 2508
= 2509 2074
imp 2506 2510
imp 1429 2511
+ 2448 2455
= 2513 8
+ 58 2448
+ 51 2455
+ 2515 2516
= 2517 1484
imp 2514 2518
imp 1429 2519
all 2520
+ 2466 2473
= 2522 8
+ 58 2466
+ 51 2473
+ 2524 2525
= 2526 586
imp 2523 2527
imp 1489 2528
all 2529
all 2530
+ 2485 114
= 2532 8
+ 58 2485
+ 2534 1527
= 2535 586
imp 2533 2536
imp 1489 2537
all 2538
all 2539
all 2540
spec 1543 2417 1556
spec 2541 2425 2542
spec 2531 54 2543
spec 2521 1966 2544
spec 2512 8 2545
mp 1429 2546 1562
+ 1965 2424
= 2548 1965
+ 1983 2437
= 2550 1983
+ 51 1983
+ 58 2437
+ 2552 2553
= 2554 2119
imp 2551 2555
imp 1821 2556
+ 2004 2454
= 2558 8
+ 51 2004
+ 58 2454
+ 2560 2561
= 2562 1484
imp 2559 2563
imp 1821 2564
all 2565
+ 2026 2472
= 2567 8
+ 51 2026
+ 58 2472
+ 2569 2570
= 2571 586
imp 2568 2572
imp 1840 2573
all 2574
all 2575
+ 51 2051
+ 2577 1648
= 2578 586
imp 2145 2579
imp 1840 2580
all 2581
all 2582
all 2583
spec 1869 1965 1882
spec 2584 2424 2585
spec 2576 54 2586
spec 2566 1965 2587
spec 2557 20 2588
mp 1821 2589 1888
+ 1964 2423
= 2591 1964
+ 1982 2436
= 2593 1982
+ 51 2436
+ 2164 2595
= 2596 2164
imp 2594 2597
imp 1429 2598
+ 2003 2453
= 2600 8
+ 51 2453
+ 2172 2602
= 2603 1484
imp 2601 2604
imp 1429 2605
all 2606
+ 2025 2471
= 2608 8
+ 51 2471
+ 2181 2610
= 2611 586
imp 2609 2612
imp 1489 2613
all 2614
all 2615
spec 2198 2423 2199
spec 2616 54 2617
spec 2607 1964 2618
spec 2599 114 2619
mp 1429 2620 1562
+ 1963 2422
= 2622 1963
+ 1981 2435
= 2624 1981
+ 51 2435
+ 2209 2626
= 2627 2209
imp 2625 2628
imp 1429 2629
+ 2002 2452
= 2631 8
+ 51 2452
+ 2217 2633
= 2634 1484
imp 2632 2635
imp 1429 2636
all 2637
+ 2024 2470
= 2639 8
+ 51 2470
+ 2226 2641
= 2642 586
imp 2640 2643
imp 1489 2644
all 2645
all 2646
spec 2243 2422 2244
spec 2647 54 2648
spec 2638 1963 2649
spec 2630 129 2650
mp 1429 2651 1562
+ 1962 2421
= 2653 1962
+ 1980 2434
= 2655 1980
+ 51 2434
+ 2254 2657
= 2658 2254
imp 2656 2659
imp 2298 2660
+ 2001 2451
= 2662 8
+ 51 2451
+ 2262 2664
= 2665 2312
imp 2663 2666
imp 2298 2667
all 2668
+ 2023 2469
= 2670 8
+ 51 2469
+ 2271 2672
= 2673 586
imp 2671 2674
imp 2317 2675
all 2676
all 2677
+ 2281 1527
= 2679 586
imp 2280 2680
imp 2317 2681
all 2682
all 2683
all 2684
spec 2345 1962 2346
spec 2685 2421 2686
spec 2678 1 2687
spec 2669 1962 2688
spec 2661 280 2689
mp 2298 2690 2352
+ 1417 2420
= 2692 1417
+ 1439 2433
= 2694 1439
+ 51 2433
+ 2301 2696
= 2697 2301
imp 2695 2698
imp 2298 2699
+ 1472 2450
= 2701 8
+ 51 2450
+ 2309 2703
= 2704 2312
imp 2702 2705
imp 2298 2706
all 2707
+ 1499 2468
= 2709 8
+ 51 2468
+ 2320 2711
= 2712 586
imp 2710 2713
imp 2317 2714
all 2715
all 2716
spec 2337 2420 2347
spec 2717 1 2718
spec 2708 1417 2719
spec 2700 673 2720
mp 2298 2721 2352
+ 51 1
+ 1891 2723
= 2724 1891
imp 1429 2725
imp 2298 2726
= 2724 2312
imp 2359 2728
imp 2298 2729
all 2730
= 2724 586
imp 2359 2732
imp 2317 2733
all 2734
all 2735
+ 1891 1527
= 2737 586
imp 1908 2738
imp 2317 2739
all 2740
all 2741
all 2742
spec 2345 54 2346
spec 2743 1 2744
spec 2736 1 2745
spec 2731 54 2746
spec 2727 786 2747
mp 2298 2748 2352
mp 1429 2749 1562
mp 2693 2722 2750
mp 2654 2691 2751
mp 2623 2652 2752
mp 2592 2621 2753
mp 2549 2590 2754
mp 2504 2547 2755
mp 2430 2502 2756
= 20 2427
= 1371 2419
+ 1385 2432
= 1308 2760
= 114 0
+ 2760 0
= 1309 2763
imp 2762 2764
imp 2761 2765
= 1331 8
= 129 0
= 1332 11
imp 2768 2769
imp 2767 2770
all 2771
= 1946 8
+ 1946 20
= 2774 11
imp 545 2775
imp 2773 2776
all 2777
all 2778
spec 706 1371 1043
spec 2779 20 2780
spec 2772 2419 2781
spec 2766 2427 2782
= 1308 0
+ 1414 1963
+ 1413 2785
+ 710 2786
+ 1385 2787
+ 58 2788
+ 1389 2422
+ 1388 2790
+ 710 2791
+ 620 2792
+ 51 2793
+ 2789 2794
+ 2788 2793
= 2796 2418
+ 1415 1981
+ 1414 2798
+ 1413 2799
+ 1403 2800
+ 1390 2435
+ 1389 2802
+ 1413 2803
+ 710 2804
+ 2801 2805
= 2806 2432
+ 58 2801
+ 51 2805
+ 2808 2809
= 2810 2442
imp 2807 2811
imp 1429 2812
+ 1404 2002
+ 1415 2814
+ 1414 2815
+ 1388 2816
+ 1391 2452
+ 1390 2818
+ 1414 2819
+ 1413 2820
+ 2817 2821
= 2822 8
+ 58 2817
+ 51 2821
+ 2824 2825
= 2826 1484
imp 2823 2827
imp 1429 2828
all 2829
+ 1416 2024
+ 1404 2831
+ 1415 2832
+ 1389 2833
+ 1392 2470
+ 1391 2835
+ 1415 2836
+ 1414 2837
+ 2834 2838
= 2839 8
+ 58 2834
+ 51 2838
+ 2841 2842
= 2843 586
imp 2840 2844
imp 1489 2845
all 2846
all 2847
+ 1438 2049
+ 1416 2849
+ 1404 2850
+ 1390 2851
+ 2852 114
= 2853 8
+ 58 2852
+ 2855 1527
= 2856 586
imp 2854 2857
imp 1489 2858
all 2859
all 2860
all 2861
spec 1543 2788 1556
spec 2862 2793 2863
spec 2848 54 2864
spec 2830 2418 2865
spec 2813 0 2866
mp 1429 2867 1562
+ 2787 2792
= 2869 2417
+ 2800 2804
= 2871 2431
+ 58 2800
+ 51 2804
+ 2873 2874
= 2875 2507
imp 2872 2876
imp 1429 2877
+ 2816 2820
= 2879 8
+ 58 2816
+ 51 2820
+ 2881 2882
= 2883 1484
imp 2880 2884
imp 1429 2885
all 2886
+ 2833 2837
= 2888 8
+ 58 2833
+ 51 2837
+ 2890 2891
= 2892 586
imp 2889 2893
imp 1489 2894
all 2895
all 2896
+ 2851 114
= 2898 8
+ 58 2851
+ 2900 1527
= 2901 586
imp 2899 2902
imp 1489 2903
all 2904
all 2905
all 2906
spec 1543 2787 1556
spec 2907 2792 2908
spec 2897 54 2909
spec 2887 2417 2910
spec 2878 8 2911
mp 1429 2912 1562
+ 2786 2791
= 2914 1965
+ 2799 2803
= 2916 1983
+ 51 2799
+ 51 2803
+ 2918 2919
= 2920 2552
imp 2917 2921
imp 2298 2922
+ 2815 2819
= 2924 8
+ 51 2815
+ 51 2819
+ 2926 2927
= 2928 2312
imp 2925 2929
imp 2298 2930
all 2931
+ 2832 2836
= 2933 8
+ 51 2832
+ 51 2836
+ 2935 2936
= 2937 586
imp 2934 2938
imp 2317 2939
all 2940
all 2941
+ 2850 114
= 2943 8
+ 51 2850
+ 2945 1527
= 2946 586
imp 2944 2947
imp 2317 2948
all 2949
all 2950
all 2951
spec 2345 2786 2346
spec 2952 2791 2953
spec 2942 1 2954
spec 2932 1965 2955
spec 2923 20 2956
mp 2298 2957 2352
+ 2785 2790
= 2959 1964
+ 2798 2802
= 2961 1982
+ 51 2798
+ 58 2802
+ 2963 2964
= 2965 2164
imp 2962 2966
imp 1821 2967
+ 2814 2818
= 2969 8
+ 51 2814
+ 58 2818
+ 2971 2972
= 2973 1484
imp 2970 2974
imp 1821 2975
all 2976
+ 2831 2835
= 2978 8
+ 51 2831
+ 58 2835
+ 2980 2981
= 2982 586
imp 2979 2983
imp 1840 2984
all 2985
all 2986
+ 2849 114
= 2988 8
+ 51 2849
+ 2990 1648
= 2991 586
imp 2989 2992
imp 1840 2993
all 2994
all 2995
all 2996
spec 1869 2785 1882
spec 2997 2790 2998
spec 2987 54 2999
spec 2977 1964 3000
spec 2968 114 3001
mp 1821 3002 1888
+ 51 1981
+ 58 2435
+ 3004 3005
= 3006 2209
imp 2625 3007
imp 1821 3008
+ 51 2002
+ 58 2452
+ 3010 3011
= 3012 1484
imp 2632 3013
imp 1821 3014
all 3015
+ 51 2024
+ 58 2470
+ 3017 3018
= 3019 586
imp 2640 3020
imp 1840 3021
all 3022
all 3023
+ 51 2049
+ 3025 1648
= 3026 586
imp 2235 3027
imp 1840 3028
all 3029
all 3030
all 3031
spec 1869 1963 1882
spec 3032 2422 3033
spec 3024 54 3034
spec 3016 1963 3035
spec 3009 129 3036
mp 1821 3037 1888
mp 2623 3038 2752
mp 2960 3003 3039
mp 2915 2958 3040
mp 2870 2913 3041
mp 2797 2868 3042
= 1168 2794
= 1113 2789
+ 1385 2801
= 1306 3046
= 1307 0
+ 3046 0
= 1308 3049
imp 3048 3050
imp 3047 3051
= 1330 8
= 1203 0
= 1331 11
imp 3054 3055
imp 3053 3056
all 3057
= 1945 8
+ 1945 20
= 3060 11
imp 545 3061
imp 3059 3062
all 3063
all 3064
spec 706 1113 1043
spec 3065 1168 3066
spec 3058 2789 3067
spec 3052 2794 3068
= 1306 0
+ 710 2424
+ 1385 3071
+ 58 3072
+ 620 2787
+ 51 3074
+ 3073 3075
+ 3072 3074
= 3077 2788
+ 1413 2437
+ 1403 3079
+ 710 2800
+ 3080 3081
= 3082 2801
+ 58 3080
+ 51 3081
+ 3084 3085
= 3086 2808
imp 3083 3087
imp 1429 3088
+ 1414 2454
+ 1388 3090
+ 1413 2816
+ 3091 3092
= 3093 8
+ 58 3091
+ 51 3092
+ 3095 3096
= 3097 1484
imp 3094 3098
imp 1429 3099
all 3100
+ 1415 2472
+ 1389 3102
+ 1414 2833
+ 3103 3104
= 3105 8
+ 58 3103
+ 51 3104
+ 3107 3108
= 3109 586
imp 3106 3110
imp 1489 3111
all 3112
all 3113
+ 2046 1
+ 1498 3115
+ 1471 3116
+ 1438 3117
+ 1416 3118
+ 1404 3119
+ 1390 3120
+ 3121 114
= 3122 8
+ 58 3121
+ 3124 1527
= 3125 586
imp 3123 3126
imp 1489 3127
all 3128
all 3129
all 3130
spec 1543 3072 1556
spec 3131 3074 3132
spec 3114 54 3133
spec 3101 2788 3134
spec 3089 0 3135
mp 1429 3136 1562
+ 3071 2787
= 3138 2787
+ 3079 2800
= 3140 2800
+ 58 3079
+ 51 2800
+ 3142 3143
= 3144 2873
imp 3141 3145
imp 1429 3146
+ 3090 2816
= 3148 8
+ 58 3090
+ 51 2816
+ 3150 3151
= 3152 1484
imp 3149 3153
imp 1429 3154
all 3155
+ 3102 2833
= 3157 8
+ 58 3102
+ 51 2833
+ 3159 3160
= 3161 586
imp 3158 3162
imp 1489 3163
all 3164
all 3165
+ 3120 114
= 3167 8
+ 58 3120
+ 3169 1527
= 3170 586
imp 3168 3171
imp 1489 3172
all 3173
all 3174
all 3175
spec 1543 3071 1556
spec 3176 2787 3177
spec 3166 54 3178
spec 3156 2787 3179
spec 3147 8 3180
mp 1429 3181 1562
+ 2424 2786
= 3183 2786
+ 2437 2799
= 3185 2799
+ 51 2437
+ 3187 2918
= 3188 2918
imp 3186 3189
imp 2298 3190
+ 2454 2815
= 3192 8
+ 51 2454
+ 3194 2926
= 3195 2312
imp 3193 3196
imp 2298 3197
all 3198
+ 2472 2832
= 3200 8
+ 51 2472
+ 3202 2935
= 3203 586
imp 3201 3204
imp 2317 3205
all 3206
all 3207
+ 3119 114
= 3209 8
+ 51 3119
+ 3211 1527
= 3212 586
imp 3210 3213
imp 2317 3214
all 3215
all 3216
all 3217
spec 2345 2424 2346
spec 3218 2786 3219
spec 3208 1 3220
spec 3199 2786 3221
spec 3191 20 3222
mp 2298 3223 2352
+ 2423 2785
= 3225 2785
+ 2436 2798
= 3227 2798
+ 2595 2963
= 3229 2963
imp 3228 3230
imp 2298 3231
+ 2453 2814
= 3233 8
+ 2602 2971
= 3235 2312
imp 3234 3236
imp 2298 3237
all 3238
+ 2471 2831
= 3240 8
+ 2610 2980
= 3242 586
imp 3241 3243
imp 2317 3244
all 3245
all 3246
+ 3118 114
= 3248 8
+ 51 3118
+ 3250 1527
= 3251 586
imp 3249 3252
imp 2317 3253
all 3254
all 3255
all 3256
spec 2345 2423 2346
spec 3257 2785 3258
spec 3247 1 3259
spec 3239 2785 3260
spec 3232 114 3261
mp 2298 3262 2352
+ 2422 1963
= 3264 1963
+ 2435 1981
= 3266 1981
+ 2626 3004
= 3268 3004
imp 3267 3269
imp 2298 3270
+ 2452 2002
= 3272 8
+ 2633 3010
= 3274 2312
imp 3273 3275
imp 2298 3276
all 3277
+ 2470 2024
= 3279 8
+ 2641 3017
= 3281 586
imp 3280 3282
imp 2317 3283
all 3284
all 3285
+ 3117 114
= 3287 8
+ 51 3117
+ 3289 1527
= 3290 586
imp 3288 3291
imp 2317 3292
all 3293
all 3294
all 3295
spec 2345 2422 2346
spec 3296 1963 3297
spec 3286 1 3298
spec 3278 1963 3299
spec 3271 129 3300
mp 2298 3301 2352
+ 2421 1962
= 3303 1962
+ 2434 1980
= 3305 1980
+ 2657 2254
= 3307 2254
imp 3306 3308
imp 2298 3309
+ 2451 2001
= 3311 8
+ 2664 2262
= 3313 2312
imp 3312 3314
imp 2298 3315
all 3316
+ 2469 2023
= 3318 8
+ 2672 2271
= 3320 586
imp 3319 3321
imp 2317 3322
all 3323
all 3324
+ 3116 114
= 3326 8
+ 51 3116
+ 3328 1527
= 3329 586
imp 3327 3330
imp 2317 3331
all 3332
all 3333
all 3334
spec 2345 2421 2346
spec 3335 1962 3336
spec 3325 1 3337
spec 3317 1962 3338
spec 3310 280 3339
mp 2298 3340 2352
+ 2420 1417
= 3342 1417
+ 2433 1439
= 3344 1439
+ 2696 2301
= 3346 2301
imp 3345 3347
imp 2298 3348
+ 2450 1472
= 3350 8
+ 2703 2309
= 3352 2312
imp 3351 3353
imp 2298 3354
all 3355
+ 2468 1499
= 3357 8
+ 2711 2320
= 3359 586
imp 3358 3360
imp 2317 3361
all 3362
all 3363
+ 3115 114
= 3365 8
+ 51 3115
+ 3367 1527
= 3368 586
imp 3366 3369
imp 2317 3370
all 3371
all 3372
all 3373
spec 2345 2420 2346
spec 3374 1417 3375
spec 3364 1 3376
spec 3356 1417 3377
spec 3349 673 3378
mp 2298 3379 2352
+ 2723 1891
= 3381 1891
imp 1821 3382
imp 2298 3383
= 1820 8
= 3381 2312
imp 3385 3386
imp 2298 3387
all 3388
= 3381 586
imp 3385 3390
imp 2317 3391
all 3392
all 3393
+ 1 114
= 3395 8
+ 2723 1527
= 3397 586
imp 3396 3398
imp 2317 3399
all 3400
all 3401
all 3402
spec 2345 1 2346
spec 3403 54 3404
spec 3394 1 3405
spec 3389 54 3406
spec 3384 786 3407
mp 2298 3408 2352
mp 1821 3409 1888
mp 3343 3380 3410
mp 3304 3341 3411
mp 3265 3302 3412
mp 3226 3263 3413
mp 3184 3224 3414
mp 3139 3182 3415
mp 3078 3137 3416
= 54 3075
= 16 3073
+ 1385 3080
= 1305 3420
= 54 0
+ 3420 0
= 1306 3423
imp 3422 3424
imp 3421 3425
= 283 8
= 1330 11
imp 3422 3428
imp 3427 3429
all 3430
= 1168 8
+ 1168 20
= 3433 11
imp 545 3434
imp 3432 3435
all 3436
all 3437
spec 706 16 1043
spec 3438 54 3439
spec 3431 3073 3440
spec 3426 3075 3441
= 1305 0
+ 620 3071
+ 58 3444
+ 51 3072
+ 3445 3446
+ 3444 3072
= 3448 3072
+ 710 3079
+ 3450 3080
= 3451 3080
+ 58 3450
+ 51 3080
+ 3453 3454
= 3455 3084
imp 3452 3456
imp 1429 3457
+ 1413 3090
+ 3459 3091
= 3460 8
+ 58 3459
+ 51 3091
+ 3462 3463
= 3464 1484
imp 3461 3465
imp 1429 3466
all 3467
+ 1414 3102
+ 3469 3103
= 3470 8
+ 58 3469
+ 51 3103
+ 3472 3473
= 3474 586
imp 3471 3475
imp 1489 3476
all 3477
all 3478
+ 1415 3120
+ 3480 114
= 3481 8
+ 58 3480
+ 3483 1527
= 3484 586
imp 3482 3485
imp 1489 3486
all 3487
all 3488
all 3489
spec 1543 3444 1556
spec 3490 3072 3491
spec 3479 54 3492
spec 3468 3072 3493
spec 3458 0 3494
mp 1429 3495 1562
+ 3071 3071
= 3497 3071
+ 3079 3079
= 3499 3079
+ 51 3079
+ 3501 3142
= 3502 3142
imp 3500 3503
imp 1821 3504
+ 3090 3090
= 3506 8
+ 51 3090
+ 3508 3150
= 3509 1484
imp 3507 3510
imp 1821 3511
all 3512
+ 3102 3102
= 3514 8
+ 51 3102
+ 3516 3159
= 3517 586
imp 3515 3518
imp 1840 3519
all 3520
all 3521
+ 51 3120
+ 3523 1648
= 3524 586
imp 3168 3525
imp 1840 3526
all 3527
all 3528
all 3529
spec 1869 3071 1882
spec 3530 3071 3531
spec 3522 54 3532
spec 3513 3071 3533
spec 3505 8 3534
mp 1821 3535 1888
+ 2424 2424
= 3537 2424
+ 2437 2437
= 3539 2437
+ 3187 3187
= 3541 3187
imp 3540 3542
imp 2298 3543
+ 2454 2454
= 3545 8
+ 3194 3194
= 3547 2312
imp 3546 3548
imp 2298 3549
all 3550
+ 2472 2472
= 3552 8
+ 3202 3202
= 3554 586
imp 3553 3555
imp 2317 3556
all 3557
all 3558
spec 3218 2424 3219
spec 3559 1 3560
spec 3551 2424 3561
spec 3544 20 3562
mp 2298 3563 2352
+ 2423 2423
= 3565 2423
+ 2436 2436
= 3567 2436
+ 2595 2595
= 3569 2595
imp 3568 3570
imp 2298 3571
+ 2453 2453
= 3573 8
+ 2602 2602
= 3575 2312
imp 3574 3576
imp 2298 3577
all 3578
+ 2471 2471
= 3580 8
+ 2610 2610
= 3582 586
imp 3581 3583
imp 2317 3584
all 3585
all 3586
spec 3257 2423 3258
spec 3587 1 3588
spec 3579 2423 3589
spec 3572 114 3590
mp 2298 3591 2352
+ 2422 2422
= 3593 2422
+ 2435 2435
= 3595 2435
+ 2626 2626
= 3597 2626
imp 3596 3598
imp 2298 3599
+ 2452 2452
= 3601 8
+ 2633 2633
= 3603 2312
imp 3602 3604
imp 2298 3605
all 3606
+ 2470 2470
= 3608 8
+ 2641 2641
= 3610 586
imp 3609 3611
imp 2317 3612
all 3613
all 3614
spec 3296 2422 3297
spec 3615 1 3616
spec 3607 2422 3617
spec 3600 129 3618
mp 2298 3619 2352
+ 2421 2421
= 3621 2421
+ 2434 2434
= 3623 2434
+ 2657 2657
= 3625 2657
imp 3624 3626
imp 2298 3627
+ 2451 2451
= 3629 8
+ 2664 2664
= 3631 2312
imp 3630 3632
imp 2298 3633
all 3634
+ 2469 2469
= 3636 8
+ 2672 2672
= 3638 586
imp 3637 3639
imp 2317 3640
all 3641
all 3642
spec 3335 2421 3336
spec 3643 1 3644
spec 3635 2421 3645
spec 3628 280 3646
mp 2298 3647 2352
+ 2420 2420
= 3649 2420
+ 2433 2433
= 3651 2433
+ 2696 2696
= 3653 2696
imp 3652 3654
imp 2298 3655
+ 2450 2450
= 3657 8
+ 2703 2703
= 3659 2312
imp 3658 3660
imp 2298 3661
all 3662
+ 2468 2468
= 3664 8
+ 2711 2711
= 3666 586
imp 3665 3667
imp 2317 3668
all 3669
all 3670
spec 3374 2420 3375
spec 3671 1 3672
spec 3663 2420 3673
spec 3656 673 3674
mp 2298 3675 2352
+ 2723 2723
= 3677 2723
imp 2298 3678
imp 2298 3679
= 2297 8
= 3677 2312
imp 3681 3682
imp 2298 3683
all 3684
= 3677 586
imp 3681 3686
imp 2317 3687
all 3688
all 3689
spec 3403 1 3404
spec 3690 1 3691
spec 3685 1 3692
spec 3680 786 3693
mp 2298 3694 2352
mp 2298 3695 2352
mp 3650 3676 3696
mp 3622 3648 3697
mp 3594 3620 3698
mp 3566 3592 3699
mp 3538 3564 3700
mp 3498 3536 3701
mp 3449 3496 3702
= 8 3446
= 0 3445
+ 1385 3450
= 8 3706
+ 3706 0
= 1305 3708
imp 545 3709
imp 3707 3710
= 283 11
imp 2762 3712
imp 40 3713
all 3714
spec 706 0 1043
spec 705 8 3716
spec 3715 3445 3717
spec 3711 3446 3718
= 0 3706
= 3706 0
add0 0
law 3722
+ 0 3444
+ 8 3450
= 3725 11
= 3450 0
add0 1
law 3728
+ 1 3071
+ 1 3079
= 3731 5
= 3079 0
+ 1 2424
+ 1 2437
= 3735 5
= 2437 0
+ 1 2423
+ 1 2436
= 3739 5
= 2436 0
+ 1 2422
+ 1 2435
= 3743 5
= 2435 0
+ 1 2421
+ 1 2434
= 3747 5
= 2434 0
+ 1 2420
+ 1 2433
= 3751 5
= 2433 0
= 2433 2
spec 52 786 1043
refl 2420
law 3756
subst 3754 1416 1 3755 3757
subst 3753 2297 1 3729 3758
refl 3750
law 3760
subst 3752 2420 1 3759 3761
+ 0 2433
= 2434 3763
spec 52 673 1043
refl 2421
law 3766
subst 3764 1404 1 3765 3767
subst 3749 3750 2297 3762 3768
subst 3749 2297 1 3729 3769
refl 3746
law 3771
subst 3748 2421 1 3770 3772
+ 0 2434
= 2435 3774
spec 52 280 1043
refl 2422
law 3777
subst 3775 1415 1 3776 3778
subst 3745 3746 2297 3773 3779
subst 3745 2297 1 3729 3780
refl 3742
law 3782
subst 3744 2422 1 3781 3783
+ 0 2435
= 2436 3785
spec 52 129 1043
refl 2423
law 3788
subst 3786 1414 1 3787 3789
subst 3741 3742 2297 3784 3790
subst 3741 2297 1 3729 3791
refl 3738
law 3793
subst 3740 2423 1 3792 3794
+ 0 2436
= 2437 3796
spec 52 114 1043
refl 2424
law 3799
subst 3797 1413 1 3798 3800
subst 3737 3738 2297 3795 3801
subst 3737 2297 1 3729 3802
refl 3734
law 3804
subst 3736 2424 1 3803 3805
+ 0 2437
= 3079 3807
spec 52 20 1043
refl 3071
law 3810
subst 3808 710 1 3809 3811
subst 3733 3734 2297 3806 3812
subst 3733 2297 1 3729 3813
refl 3730
law 3815
subst 3732 3071 1 3814 3816
+ 0 3079
= 3450 3818
spec 52 8 1043
refl 3444
law 3821
subst 3819 620 1 3820 3822
subst 3727 3730 2297 3817 3823
subst 3727 2297 1 3729 3824
refl 3724
law 3826
subst 3726 3444 1 3825 3827
+ 0 3450
= 3706 3829
spec 59 0 1043
refl 3445
law 3832
subst 3830 58 0 3831 3833
subst 3721 3724 2 3828 3834
subst 3721 2 0 3723 3835
subst 3720 3445 0 3836 3833
mp 3705 3719 3837
+ 620 3080
= 0 3839
= 3839 0
+ 1 8
spec 6 8 1043
+ 1 3072
+ 1 3080
= 3845 5
= 3080 0
+ 8 1
add0 8
law 3849
+ 8 3071
+ 20 3079
= 3852 28
refl 3851
law 3854
subst 3853 3071 1 3814 3855
= 3080 3818
spec 59 8 1043
refl 3072
law 3859
subst 3857 1385 8 3858 3860
subst 3847 3851 3848 3856 3861
subst 3847 3848 8 3850 3862
refl 3844
law 3864
subst 3846 3072 8 3863 3865
+ 0 3080
= 3839 3867
spec 52 0 1043
refl 3446
law 3870
subst 3868 51 1 3869 3871
subst 3841 3844 3842 3866 3872
subst 3841 3842 8 3843 3873
subst 3840 3446 8 3874 3871
mp 3704 3838 3875
subst 3443 3447 3073 3703 3876
mp 3419 3442 3877
= 54 3074
+ 620 0
= 54 3880
imp 3422 3881
spec 715 0 1043
spec 714 54 3883
spec 3882 3074 3884
= 54 2787
= 54 711
imp 3422 3887
+ 1413 0
= 8 3889
imp 106 3890
all 3891
spec 715 8 1043
spec 3892 54 3893
spec 3888 2787 3894
= 54 2786
= 54 3889
imp 3422 3897
+ 1414 0
= 8 3899
imp 106 3900
all 3901
spec 715 20 1043
spec 3902 54 3903
spec 3898 2786 3904
= 54 2785
= 54 3899
imp 3422 3907
+ 1415 0
= 8 3909
imp 106 3910
all 3911
spec 715 114 1043
spec 3912 54 3913
spec 3908 2785 3914
= 54 1963
= 54 3909
imp 3422 3917
+ 1404 0
= 8 3919
imp 106 3920
all 3921
spec 715 129 1043
spec 3922 54 3923
spec 3918 1963 3924
= 54 1962
= 54 3919
imp 3422 3927
+ 1416 0
= 8 3929
imp 106 3930
all 3931
spec 715 280 1043
spec 3932 54 3933
spec 3928 1962 3934
= 54 1417
= 54 3929
imp 3422 3937
+ 1438 0
= 8 3939
imp 106 3940
all 3941
spec 715 673 1043
spec 3942 54 3943
spec 3938 1417 3944
= 54 54
= 54 3939
imp 3422 3947
+ 1471 0
= 8 3949
imp 106 3950
all 3951
spec 715 786 1043
spec 3952 54 3953
spec 3948 54 3954
refl 54
law 3956
mp 3946 3955 3957
mp 3936 3945 3958
mp 3926 3935 3959
mp 3916 3925 3960
mp 3906 3915 3961
mp 3896 3905 3962
mp 3886 3895 3963
mp 3879 3885 3964
mp 3418 3878 3965
subst 3070 3076 2789 3417 3966
mp 3045 3069 3967
+ 1388 2423
+ 710 3969
+ 620 3970
+ 51 3971
+ 1413 2790
+ 710 3973
+ 620 3974
+ 51 3975
+ 3972 3976
+ 3971 3975
= 3978 2793
+ 1389 2436
+ 1413 3980
+ 710 3981
+ 1414 2802
+ 1413 3983
+ 710 3984
+ 3982 3985
= 3986 2805
+ 51 3982
+ 51 3985
+ 3988 3989
= 3990 2809
imp 3987 3991
imp 2298 3992
+ 1390 2453
+ 1414 3994
+ 1413 3995
+ 1415 2818
+ 1414 3997
+ 1413 3998
+ 3996 3999
= 4000 8
+ 51 3996
+ 51 3999
+ 4002 4003
= 4004 2312
imp 4001 4005
imp 2298 4006
all 4007
+ 1391 2471
+ 1415 4009
+ 1414 4010
+ 1404 2835
+ 1415 4012
+ 1414 4013
+ 4011 4014
= 4015 8
+ 51 4011
+ 51 4014
+ 4017 4018
= 4019 586
imp 4016 4020
imp 2317 4021
all 4022
all 4023
+ 1392 3118
+ 1404 4025
+ 1415 4026
+ 4027 114
= 4028 8
+ 51 4027
+ 4030 1527
= 4031 586
imp 4029 4032
imp 2317 4033
all 4034
all 4035
all 4036
spec 2345 3971 2346
spec 4037 3975 4038
spec 4024 1 4039
spec 4008 2793 4040
spec 3993 0 4041
mp 2298 4042 2352
+ 3970 3974
= 4044 2792
+ 3981 3984
= 4046 2804
+ 51 3981
+ 51 3984
+ 4048 4049
= 4050 2874
imp 4047 4051
imp 2298 4052
+ 3995 3998
= 4054 8
+ 51 3995
+ 51 3998
+ 4056 4057
= 4058 2312
imp 4055 4059
imp 2298 4060
all 4061
+ 4010 4013
= 4063 8
+ 51 4010
+ 51 4013
+ 4065 4066
= 4067 586
imp 4064 4068
imp 2317 4069
all 4070
all 4071
+ 4026 114
= 4073 8
+ 51 4026
+ 4075 1527
= 4076 586
imp 4074 4077
imp 2317 4078
all 4079
all 4080
all 4081
spec 2345 3970 2346
spec 4082 3974 4083
spec 4072 1 4084
spec 4062 2792 4085
spec 4053 8 4086
mp 2298 4087 2352
+ 3969 3973
= 4089 2791
+ 3980 3983
= 4091 2803
+ 51 3980
+ 51 3983
+ 4093 4094
= 4095 2919
imp 4092 4096
imp 2298 4097
+ 3994 3997
= 4099 8
+ 51 3994
+ 51 3997
+ 4101 4102
= 4103 2312
imp 4100 4104
imp 2298 4105
all 4106
+ 4009 4012
= 4108 8
+ 51 4009
+ 51 4012
+ 4110 4111
= 4112 586
imp 4109 4113
imp 2317 4114
all 4115
all 4116
+ 4025 114
= 4118 8
+ 51 4025
+ 4120 1527
= 4121 586
imp 4119 4122
imp 2317 4123
all 4124
all 4125
all 4126
spec 2345 3969 2346
spec 4127 3973 4128
spec 4117 1 4129
spec 4107 2791 4130
spec 4098 20 4131
mp 2298 4132 2352
+ 2423 2790
= 4134 2790
+ 2436 2802
= 4136 2802
+ 58 2436
+ 51 2802
+ 4138 4139
= 4140 2964
imp 4137 4141
imp 1429 4142
+ 2453 2818
= 4144 8
+ 58 2453
+ 51 2818
+ 4146 4147
= 4148 1484
imp 4145 4149
imp 1429 4150
all 4151
+ 2471 2835
= 4153 8
+ 58 2471
+ 51 2835
+ 4155 4156
= 4157 586
imp 4154 4158
imp 1489 4159
all 4160
all 4161
+ 58 3118
+ 4163 1527
= 4164 586
imp 3249 4165
imp 1489 4166
all 4167
all 4168
all 4169
spec 1543 2423 1556
spec 4170 2790 4171
spec 4162 54 4172
spec 4152 2790 4173
spec 4143 114 4174
mp 1429 4175 1562
+ 2626 3005
= 4177 3005
imp 3596 4178
imp 1821 4179
+ 2633 3011
= 4181 1484
imp 3602 4182
imp 1821 4183
all 4184
+ 2641 3018
= 4186 586
imp 3609 4187
imp 1840 4188
all 4189
all 4190
+ 3289 1648
= 4192 586
imp 3288 4193
imp 1840 4194
all 4195
all 4196
all 4197
spec 1869 2422 1882
spec 4198 2422 4199
spec 4191 54 4200
spec 4185 2422 4201
spec 4180 129 4202
mp 1821 4203 1888
mp 3594 4204 3698
mp 4135 4176 4205
mp 4090 4133 4206
mp 4045 4088 4207
mp 3979 4043 4208
= 129 3976
= 114 3972
+ 620 3982
= 129 4212
= 280 0
+ 4212 0
= 1307 4215
imp 4214 4216
imp 4213 4217
= 280 8
= 673 0
= 1203 11
imp 4220 4221
imp 4219 4222
all 4223
= 673 8
= 1176 11
imp 545 4226
imp 4225 4227
all 4228
all 4229
spec 706 114 1043
spec 4230 129 4231
spec 4224 3972 4232
spec 4218 3976 4233
= 0 4212
= 4212 0
spec 6 114 1043
+ 1 3971
+ 1 3982
= 4239 5
= 3982 0
+ 1 3970
+ 1 3981
= 4243 5
= 3981 0
+ 1 3969
+ 1 3980
= 4247 5
= 3980 0
+ 114 1
add0 114
law 4251
+ 114 2423
+ 129 2436
= 4254 130
refl 4253
law 4256
subst 4255 2423 1 3792 4257
= 3980 3796
spec 59 114 1043
refl 3969
law 4261
subst 4259 1388 114 4260 4262
subst 4249 4253 4250 4258 4263
subst 4249 4250 114 4252 4264
refl 4246
law 4266
subst 4248 3969 114 4265 4267
+ 0 3980
= 3981 4269
refl 3970
law 4271
subst 4270 710 1 3809 4272
subst 4245 4246 3395 4268 4273
subst 4245 3395 114 4237 4274
refl 4242
law 4276
subst 4244 3970 114 4275 4277
+ 0 3981
= 3982 4279
refl 3971
law 4281
subst 4280 620 1 3820 4282
subst 4241 4242 3395 4278 4283
subst 4241 3395 114 4237 4284
refl 4238
law 4286
subst 4240 3971 114 4285 4287
+ 0 3982
= 4212 4289
refl 3972
law 4291
subst 4290 51 1 3869 4292
subst 4236 4238 3395 4288 4293
subst 4236 3395 114 4237 4294
subst 4235 3972 114 4295 4292
mp 4211 4234 4296
+ 620 3985
= 0 4298
= 4298 0
+ 1 129
spec 6 129 1043
+ 1 3975
+ 1 3985
= 4304 5
= 3985 0
+ 1 3974
+ 1 3984
= 4308 5
= 3984 0
+ 1 3973
+ 1 3983
= 4312 5
= 3983 0
+ 1 2790
+ 1 2802
= 4316 5
= 2802 0
+ 129 1
add0 129
law 4320
+ 129 2422
+ 280 2435
+ 280 0
= 4323 4324
refl 4322
law 4326
subst 4325 2422 1 3781 4327
= 2802 3785
spec 59 129 1043
refl 2790
law 4331
subst 4329 1389 129 4330 4332
subst 4318 4322 4319 4328 4333
subst 4318 4319 129 4321 4334
refl 4315
law 4336
subst 4317 2790 129 4335 4337
+ 0 2802
= 3983 4339
refl 3973
law 4341
subst 4340 1413 1 3798 4342
subst 4314 4315 4301 4338 4343
subst 4314 4301 129 4302 4344
refl 4311
law 4346
subst 4313 3973 129 4345 4347
+ 0 3983
= 3984 4349
refl 3974
law 4351
subst 4350 710 1 3809 4352
subst 4310 4311 4301 4348 4353
subst 4310 4301 129 4302 4354
refl 4307
law 4356
subst 4309 3974 129 4355 4357
+ 0 3984
= 3985 4359
refl 3975
law 4361
subst 4360 620 1 3820 4362
subst 4306 4307 4301 4358 4363
subst 4306 4301 129 4302 4364
refl 4303
law 4366
subst 4305 3975 129 4365 4367
+ 0 3985
= 4298 4369
refl 3976
law 4371
subst 4370 51 1 3869 4372
subst 4300 4303 4301 4368 4373
subst 4300 4301 129 4302 4374
subst 4299 3976 129 4375 4372
mp 4210 4297 4376
subst 3048 3977 2794 4209 4377
mp 3044 3968 4378
subst 2784 2795 2419 3043 4379
mp 2759 2783 4380
+ 620 2439
= 0 4382
= 4382 0
+ 1 20
spec 6 20 1043
+ 1 2426
+ 1 2439
= 4388 5
= 2439 0
+ 1 2425
+ 1 2438
= 4392 5
= 2438 0
+ 20 1
add0 20
law 4396
+ 20 2424
+ 114 2437
= 4399 115
refl 4398
law 4401
subst 4400 2424 1 3803 4402
= 2438 3807
spec 59 20 1043
refl 2425
law 4406
subst 4404 1403 20 4405 4407
subst 4394 4398 4395 4403 4408
subst 4394 4395 20 4397 4409
refl 4391
law 4411
subst 4393 2425 20 4410 4412
+ 0 2438
= 2439 4414
refl 2426
law 4416
subst 4415 620 1 3820 4417
subst 4390 4391 4385 4413 4418
subst 4390 4385 20 4386 4419
refl 4387
law 4421
subst 4389 2426 20 4420 4422
+ 0 2439
= 4382 4424
refl 2427
law 4426
subst 4425 51 1 3869 4427
subst 4384 4387 4385 4423 4428
subst 4384 4385 20 4386 4429
subst 4383 2427 20 4430 4427
mp 2758 4381 4431
subst 2416 2428 1968 2757 4432
mp 2391 2415 4433
+ 1415 1970
+ 1414 4435
+ 1413 4436
+ 710 4437
+ 620 4438
+ 51 4439
+ 1390 2421
+ 1414 4441
+ 1413 4442
+ 710 4443
+ 620 4444
+ 51 4445
+ 4440 4446
+ 4439 4445
= 4448 1975
+ 1404 1987
+ 1415 4450
+ 1414 4451
+ 1413 4452
+ 710 4453
+ 1391 2434
+ 1415 4455
+ 1414 4456
+ 1413 4457
+ 710 4458
+ 4454 4459
= 4460 1992
+ 51 4454
+ 51 4459
+ 4462 4463
= 4464 1996
imp 4461 4465
imp 2298 4466
+ 1416 2008
+ 1404 4468
+ 1415 4469
+ 1414 4470
+ 1413 4471
+ 1392 2451
+ 1404 4473
+ 1415 4474
+ 1414 4475
+ 1413 4476
+ 4472 4477
= 4478 8
+ 51 4472
+ 51 4477
+ 4480 4481
= 4482 2312
imp 4479 4483
imp 2298 4484
all 4485
+ 1438 2030
+ 1416 4487
+ 1404 4488
+ 1415 4489
+ 1414 4490
+ 1430 2469
+ 1416 4492
+ 1404 4493
+ 1415 4494
+ 1414 4495
+ 4491 4496
= 4497 8
+ 51 4491
+ 51 4496
+ 4499 4500
= 4501 586
imp 4498 4502
imp 2317 4503
all 4504
all 4505
+ 1516 1
+ 1498 4507
+ 1471 4508
+ 1438 4509
+ 1416 4510
+ 1404 4511
+ 1415 4512
+ 4513 114
= 4514 8
+ 51 4513
+ 4516 1527
= 4517 586
imp 4515 4518
imp 2317 4519
all 4520
all 4521
all 4522
spec 2345 4439 2346
spec 4523 4445 4524
spec 4506 1 4525
spec 4486 1975 4526
spec 4467 0 4527
mp 2298 4528 2352
+ 4438 4444
= 4530 1974
+ 4453 4458
= 4532 1991
+ 51 4453
+ 51 4458
+ 4534 4535
= 4536 2075
imp 4533 4537
imp 2298 4538
+ 4471 4476
= 4540 8
+ 51 4471
+ 51 4476
+ 4542 4543
= 4544 2312
imp 4541 4545
imp 2298 4546
all 4547
+ 4490 4495
= 4549 8
+ 51 4490
+ 51 4495
+ 4551 4552
= 4553 586
imp 4550 4554
imp 2317 4555
all 4556
all 4557
+ 4512 114
= 4559 8
+ 51 4512
+ 4561 1527
= 4562 586
imp 4560 4563
imp 2317 4564
all 4565
all 4566
all 4567
spec 2345 4438 2346
spec 4568 4444 4569
spec 4558 1 4570
spec 4548 1974 4571
spec 4539 8 4572
mp 2298 4573 2352
+ 4437 4443
= 4575 1973
+ 4452 4457
= 4577 1990
+ 51 4452
+ 51 4457
+ 4579 4580
= 4581 2120
imp 4578 4582
imp 2298 4583
+ 4470 4475
= 4585 8
+ 51 4470
+ 51 4475
+ 4587 4588
= 4589 2312
imp 4586 4590
imp 2298 4591
all 4592
+ 4489 4494
= 4594 8
+ 51 4489
+ 51 4494
+ 4596 4597
= 4598 586
imp 4595 4599
imp 2317 4600
all 4601
all 4602
+ 4511 114
= 4604 8
+ 51 4511
+ 4606 1527
= 4607 586
imp 4605 4608
imp 2317 4609
all 4610
all 4611
all 4612
spec 2345 4437 2346
spec 4613 4443 4614
spec 4603 1 4615
spec 4593 1973 4616
spec 4584 20 4617
mp 2298 4618 2352
+ 4436 4442
= 4620 1972
+ 4451 4456
= 4622 1989
+ 51 4451
+ 51 4456
+ 4624 4625
= 4626 2165
imp 4623 4627
imp 2298 4628
+ 4469 4474
= 4630 8
+ 51 4469
+ 51 4474
+ 4632 4633
= 4634 2312
imp 4631 4635
imp 2298 4636
all 4637
+ 4488 4493
= 4639 8
+ 51 4488
+ 51 4493
+ 4641 4642
= 4643 586
imp 4640 4644
imp 2317 4645
all 4646
all 4647
+ 4510 114
= 4649 8
+ 51 4510
+ 4651 1527
= 4652 586
imp 4650 4653
imp 2317 4654
all 4655
all 4656
all 4657
spec 2345 4436 2346
spec 4658 4442 4659
spec 4648 1 4660
spec 4638 1972 4661
spec 4629 114 4662
mp 2298 4663 2352
+ 4435 4441
= 4665 1971
+ 4450 4455
= 4667 1988
+ 51 4450
+ 51 4455
+ 4669 4670
= 4671 2210
imp 4668 4672
imp 2298 4673
+ 4468 4473
= 4675 8
+ 51 4468
+ 51 4473
+ 4677 4678
= 4679 2312
imp 4676 4680
imp 2298 4681
all 4682
+ 4487 4492
= 4684 8
+ 51 4487
+ 51 4492
+ 4686 4687
= 4688 586
imp 4685 4689
imp 2317 4690
all 4691
all 4692
+ 4509 114
= 4694 8
+ 51 4509
+ 4696 1527
= 4697 586
imp 4695 4698
imp 2317 4699
all 4700
all 4701
all 4702
spec 2345 4435 2346
spec 4703 4441 4704
spec 4693 1 4705
spec 4683 1971 4706
spec 4674 129 4707
mp 2298 4708 2352
+ 1970 2421
= 4710 1970
+ 1987 2434
= 4712 1987
+ 51 1987
+ 58 2434
+ 4714 4715
= 4716 2255
imp 4713 4717
imp 1821 4718
+ 2008 2451
= 4720 8
+ 51 2008
+ 58 2451
+ 4722 4723
= 4724 1484
imp 4721 4725
imp 1821 4726
all 4727
+ 2030 2469
= 4729 8
+ 51 2030
+ 58 2469
+ 4731 4732
= 4733 586
imp 4730 4734
imp 1840 4735
all 4736
all 4737
+ 4508 114
= 4739 8
+ 51 4508
+ 4741 1648
= 4742 586
imp 4740 4743
imp 1840 4744
all 4745
all 4746
all 4747
spec 1869 1970 1882
spec 4748 2421 4749
spec 4738 54 4750
spec 4728 1970 4751
spec 4719 280 4752
mp 1821 4753 1888
+ 1969 2420
= 4755 1969
+ 1986 2433
= 4757 1986
+ 2302 2696
= 4759 2302
imp 4758 4760
imp 2298 4761
+ 2007 2450
= 4763 8
+ 2310 2703
= 4765 2312
imp 4764 4766
imp 2298 4767
all 4768
+ 2029 2468
= 4770 8
+ 2321 2711
= 4772 586
imp 4771 4773
imp 2317 4774
all 4775
all 4776
+ 4507 114
= 4778 8
+ 51 4507
+ 4780 1527
= 4781 586
imp 4779 4782
imp 2317 4783
all 4784
all 4785
all 4786
spec 2345 1969 2346
spec 4787 2420 4788
spec 4777 1 4789
spec 4769 1969 4790
spec 4762 673 4791
mp 2298 4792 2352
+ 2354 2723
= 4794 2354
imp 2298 4795
imp 1429 4796
= 4794 1484
imp 3681 4798
imp 1429 4799
all 4800
= 4794 586
imp 3681 4802
imp 1489 4803
all 4804
all 4805
+ 2354 1527
= 4807 586
imp 3396 4808
imp 1489 4809
all 4810
all 4811
all 4812
spec 1543 1 1556
spec 4813 1 4814
spec 4806 54 4815
spec 4801 1 4816
spec 4797 786 4817
mp 1429 4818 1562
mp 2298 4819 2352
mp 4756 4793 4820
mp 4711 4754 4821
mp 4666 4709 4822
mp 4621 4664 4823
mp 4576 4619 4824
mp 4531 4574 4825
mp 4449 4529 4826
= 280 4446
= 786 4440
+ 620 4454
= 734 4830
+ 4830 0
= 1310 4832
imp 4220 4833
imp 4831 4834
= 738 8
= 786 0
= 1333 11
imp 4837 4838
imp 4836 4839
all 4840
= 761 8
+ 761 20
= 4843 11
imp 545 4844
imp 4842 4845
all 4846
all 4847
spec 706 786 1043
spec 4848 280 4849
spec 4841 4440 4850
spec 4835 4446 4851
= 0 4830
= 4830 0
+ 1 786
spec 6 786 1043
+ 1 4439
+ 1 4454
= 4858 5
= 4454 0
+ 1 4438
+ 1 4453
= 4862 5
= 4453 0
+ 1 4437
+ 1 4452
= 4866 5
= 4452 0
+ 1 4436
+ 1 4451
= 4870 5
= 4451 0
+ 1 4435
+ 1 4450
= 4874 5
= 4450 0
+ 1 1970
+ 1 1987
= 4878 5
= 1987 0
+ 1 1969
+ 1 1986
= 4882 5
= 1986 0
+ 786 1
add0 786
law 4886
= 1986 2
spec 59 786 1043
refl 1969
law 4890
subst 4888 1392 786 4889 4891
subst 4884 4885 786 4887 4892
refl 4881
law 4894
subst 4883 1969 786 4893 4895
+ 0 1986
= 1987 4897
refl 1970
law 4899
subst 4898 1404 1 3765 4900
subst 4880 4881 4855 4896 4901
subst 4880 4855 786 4856 4902
refl 4877
law 4904
subst 4879 1970 786 4903 4905
+ 0 1987
= 4450 4907
refl 4435
law 4909
subst 4908 1415 1 3776 4910
subst 4876 4877 4855 4906 4911
subst 4876 4855 786 4856 4912
refl 4873
law 4914
subst 4875 4435 786 4913 4915
+ 0 4450
= 4451 4917
refl 4436
law 4919
subst 4918 1414 1 3787 4920
subst 4872 4873 4855 4916 4921
subst 4872 4855 786 4856 4922
refl 4869
law 4924
subst 4871 4436 786 4923 4925
+ 0 4451
= 4452 4927
refl 4437
law 4929
subst 4928 1413 1 3798 4930
subst 4868 4869 4855 4926 4931
subst 4868 4855 786 4856 4932
refl 4865
law 4934
subst 4867 4437 786 4933 4935
+ 0 4452
= 4453 4937
refl 4438
law 4939
subst 4938 710 1 3809 4940
subst 4864 4865 4855 4936 4941
subst 4864 4855 786 4856 4942
refl 4861
law 4944
subst 4863 4438 786 4943 4945
+ 0 4453
= 4454 4947
refl 4439
law 4949
subst 4948 620 1 3820 4950
subst 4860 4861 4855 4946 4951
subst 4860 4855 786 4856 4952
refl 4857
law 4954
subst 4859 4439 786 4953 4955
+ 0 4454
= 4830 4957
refl 4440
law 4959
subst 4958 51 1 3869 4960
subst 4854 4857 4855 4956 4961
subst 4854 4855 786 4856 4962
subst 4853 4440 786 4963 4960
mp 4829 4852 4964
+ 620 4459
= 0 4966
= 4966 0
spec 6 280 1043
+ 1 4445
+ 1 4459
= 4971 5
= 4459 0
+ 1 4444
+ 1 4458
= 4975 5
= 4458 0
+ 1 4443
+ 1 4457
= 4979 5
= 4457 0
+ 1 4442
+ 1 4456
= 4983 5
= 4456 0
+ 1 4441
+ 1 4455
= 4987 5
= 4455 0
+ 280 1
add0 280
law 4991
+ 280 2421
+ 673 2434
= 4994 1105
refl 4993
law 4996
subst 4995 2421 1 3770 4997
= 4455 3774
spec 59 280 1043
refl 4441
law 5001
subst 4999 1390 280 5000 5002
subst 4989 4993 4990 4998 5003
subst 4989 4990 280 4992 5004
refl 4986
law 5006
subst 4988 4441 280 5005 5007
+ 0 4455
= 4456 5009
refl 4442
law 5011
subst 5010 1414 1 3787 5012
subst 4985 4986 1870 5008 5013
subst 4985 1870 280 4969 5014
refl 4982
law 5016
subst 4984 4442 280 5015 5017
+ 0 4456
= 4457 5019
refl 4443
law 5021
subst 5020 1413 1 3798 5022
subst 4981 4982 1870 5018 5023
subst 4981 1870 280 4969 5024
refl 4978
law 5026
subst 4980 4443 280 5025 5027
+ 0 4457
= 4458 5029
refl 4444
law 5031
subst 5030 710 1 3809 5032
subst 4977 4978 1870 5028 5033
subst 4977 1870 280 4969 5034
refl 4974
law 5036
subst 4976 4444 280 5035 5037
+ 0 4458
= 4459 5039
refl 4445
law 5041
subst 5040 620 1 3820 5042
subst 4973 4974 1870 5038 5043
subst 4973 1870 280 4969 5044
refl 4970
law 5046
subst 4972 4445 280 5045 5047
+ 0 4459
= 4966 5049
refl 4446
law 5051
subst 5050 51 1 3869 5052
subst 4968 4970 1870 5048 5053
subst 4968 1870 280 4969 5054
subst 4967 4446 280 5055 5052
mp 4828 4965 5056
subst 2394 4447 1976 4827 5057
mp 2390 4434 5058
subst 1961 1977 1412 2389 5059
mp 1931 1960 5060
+ 54 1176
+ 54 1237
= 5063 0
+ 1391 2420
+ 1415 5065
+ 1414 5066
+ 1413 5067
+ 1403 5068
+ 620 5069
+ 51 5070
+ 3075 5071
+ 3074 5070
= 5073 1423
+ 1392 2433
+ 1404 5075
+ 1415 5076
+ 1414 5077
+ 1388 5078
+ 710 5079
+ 3081 5080
= 5081 1445
+ 51 5080
+ 3085 5083
= 5084 1457
imp 5082 5085
imp 2298 5086
+ 1430 2450
+ 1416 5088
+ 1404 5089
+ 1415 5090
+ 1389 5091
+ 1413 5092
+ 3092 5093
= 5094 8
+ 51 5093
+ 3096 5096
= 5097 2312
imp 5095 5098
imp 2298 5099
all 5100
+ 1463 2468
+ 1438 5102
+ 1416 5103
+ 1404 5104
+ 1390 5105
+ 1414 5106
+ 3104 5107
= 5108 8
+ 51 5107
+ 3108 5110
= 5111 586
imp 5109 5112
imp 2317 5113
all 5114
all 5115
+ 1415 2851
+ 5117 114
= 5118 8
+ 51 5117
+ 5120 1527
= 5121 586
imp 5119 5122
imp 2317 5123
all 5124
all 5125
all 5126
spec 2345 3074 2346
spec 5127 5070 5128
spec 5116 1 5129
spec 5101 1423 5130
spec 5087 0 5131
mp 2298 5132 2352
+ 2787 5069
= 5134 1422
+ 2800 5079
= 5136 1444
+ 51 5079
+ 3143 5138
= 5139 1569
imp 5137 5140
imp 2298 5141
+ 2816 5092
= 5143 8
+ 51 5092
+ 3151 5145
= 5146 2312
imp 5144 5147
imp 2298 5148
all 5149
+ 2833 5106
= 5151 8
+ 51 5106
+ 3160 5153
= 5154 586
imp 5152 5155
imp 2317 5156
all 5157
all 5158
+ 51 2851
+ 5160 1527
= 5161 586
imp 2899 5162
imp 2317 5163
all 5164
all 5165
all 5166
spec 2345 2787 2346
spec 5167 5069 5168
spec 5159 1 5169
spec 5150 1422 5170
spec 5142 8 5171
mp 2298 5172 2352
+ 2786 5068
= 5174 1421
+ 2799 5078
= 5176 1443
+ 58 5078
+ 2918 5178
= 5179 1617
imp 5177 5180
imp 1821 5181
+ 2815 5091
= 5183 8
+ 58 5091
+ 2926 5185
= 5186 1484
imp 5184 5187
imp 1821 5188
all 5189
+ 2832 5105
= 5191 8
+ 58 5105
+ 2935 5193
= 5194 586
imp 5192 5195
imp 1840 5196
all 5197
all 5198
+ 2945 1648
= 5200 586
imp 2944 5201
imp 1840 5202
all 5203
all 5204
all 5205
spec 1869 2786 1882
spec 5206 5068 5207
spec 5199 54 5208
spec 5190 1421 5209
spec 5182 20 5210
mp 1821 5211 1888
+ 2785 5067
= 5213 1420
+ 2798 5077
= 5215 1442
+ 51 5077
+ 2963 5217
= 5218 1685
imp 5216 5219
imp 2298 5220
+ 2814 5090
= 5222 8
+ 51 5090
+ 2971 5224
= 5225 2312
imp 5223 5226
imp 2298 5227
all 5228
+ 2831 5104
= 5230 8
+ 51 5104
+ 2980 5232
= 5233 586
imp 5231 5234
imp 2317 5235
all 5236
all 5237
+ 2990 1527
= 5239 586
imp 2989 5240
imp 2317 5241
all 5242
all 5243
all 5244
spec 2345 2785 2346
spec 5245 5067 5246
spec 5238 1 5247
spec 5229 1420 5248
spec 5221 114 5249
mp 2298 5250 2352
+ 1963 5066
= 5252 1419
+ 1981 5076
= 5254 1441
+ 51 5076
+ 3004 5256
= 5257 1731
imp 5255 5258
imp 2298 5259
+ 2002 5089
= 5261 8
+ 51 5089
+ 3010 5263
= 5264 2312
imp 5262 5265
imp 2298 5266
all 5267
+ 2024 5103
= 5269 8
+ 51 5103
+ 3017 5271
= 5272 586
imp 5270 5273
imp 2317 5274
all 5275
all 5276
+ 3025 1527
= 5278 586
imp 2235 5279
imp 2317 5280
all 5281
all 5282
all 5283
spec 2345 1963 2346
spec 5284 5066 5285
spec 5277 1 5286
spec 5268 1419 5287
spec 5260 129 5288
mp 2298 5289 2352
+ 1962 5065
= 5291 1418
+ 1980 5075
= 5293 1440
+ 51 5075
+ 2254 5295
= 5296 1777
imp 5294 5297
imp 2298 5298
+ 2001 5088
= 5300 8
+ 51 5088
+ 2262 5302
= 5303 2312
imp 5301 5304
imp 2298 5305
all 5306
+ 2023 5102
= 5308 8
+ 51 5102
+ 2271 5310
= 5311 586
imp 5309 5312
imp 2317 5313
all 5314
all 5315
spec 2685 5065 2686
spec 5316 1 5317
spec 5307 1418 5318
spec 5299 280 5319
mp 2298 5320 2352
+ 58 2433
+ 2301 5322
= 5323 1825
imp 2695 5324
imp 1821 5325
+ 58 2450
+ 2309 5327
= 5328 1484
imp 2702 5329
imp 1821 5330
all 5331
+ 58 2468
+ 2320 5333
= 5334 586
imp 2710 5335
imp 1840 5336
all 5337
all 5338
+ 2330 1648
= 5340 586
imp 2329 5341
imp 1840 5342
all 5343
all 5344
all 5345
spec 1869 1417 1882
spec 5346 2420 5347
spec 5339 54 5348
spec 5332 1417 5349
spec 5326 673 5350
mp 1821 5351 1888
mp 2693 5352 2750
mp 5292 5321 5353
mp 5253 5290 5354
mp 5214 5251 5355
mp 5175 5212 5356
mp 5135 5173 5357
mp 5074 5133 5358
= 1176 5071
+ 620 3081
= 54 5361
= 1237 0
+ 5361 0
= 5063 5364
imp 5363 5365
imp 5362 5366
= 54 8
= 1272 0
+ 54 1272
= 5370 11
imp 5369 5371
imp 5368 5372
all 5373
+ 54 20
= 5375 11
imp 545 5376
imp 5368 5377
all 5378
all 5379
spec 706 54 1043
spec 5380 1176 5381
spec 5374 3075 5382
spec 5367 5071 5383
mp 3418 5384 3965
+ 710 5068
+ 620 5386
+ 51 5387
+ 5388 2427
+ 5387 2426
= 5390 5070
+ 1413 5078
+ 710 5392
+ 5393 2439
= 5394 5080
+ 51 5393
+ 5396 2443
= 5397 5083
imp 5395 5398
imp 2298 5399
+ 1414 5091
+ 1413 5401
+ 5402 2456
= 5403 8
+ 51 5402
+ 5405 2460
= 5406 2312
imp 5404 5407
imp 2298 5408
all 5409
+ 1415 5105
+ 1414 5411
+ 5412 2474
= 5413 8
+ 51 5412
+ 5415 2478
= 5416 586
imp 5414 5417
imp 2317 5418
all 5419
all 5420
+ 1490 3115
+ 1471 5422
+ 1438 5423
+ 1416 5424
+ 1404 5425
+ 1415 5426
+ 5427 114
= 5428 8
+ 51 5427
+ 5430 1527
= 5431 586
imp 5429 5432
imp 2317 5433
all 5434
all 5435
all 5436
spec 2345 5387 2346
spec 5437 2426 5438
spec 5421 1 5439
spec 5410 5070 5440
spec 5400 0 5441
mp 2298 5442 2352
+ 5386 2425
= 5444 5069
+ 5392 2438
= 5446 5079
+ 51 5392
+ 5448 2508
= 5449 5138
imp 5447 5450
imp 2298 5451
+ 5401 2455
= 5453 8
+ 51 5401
+ 5455 2516
= 5456 2312
imp 5454 5457
imp 2298 5458
all 5459
+ 5411 2473
= 5461 8
+ 51 5411
+ 5463 2525
= 5464 586
imp 5462 5465
imp 2317 5466
all 5467
all 5468
+ 5426 114
= 5470 8
+ 51 5426
+ 5472 1527
= 5473 586
imp 5471 5474
imp 2317 5475
all 5476
all 5477
all 5478
spec 2345 5386 2346
spec 5479 2425 5480
spec 5469 1 5481
spec 5460 5069 5482
spec 5452 8 5483
mp 2298 5484 2352
+ 5068 2424
= 5486 5068
+ 5078 2437
= 5488 5078
+ 51 5078
+ 5490 2553
= 5491 5178
imp 5489 5492
imp 1821 5493
+ 5091 2454
= 5495 8
+ 51 5091
+ 5497 2561
= 5498 1484
imp 5496 5499
imp 1821 5500
all 5501
+ 5105 2472
= 5503 8
+ 51 5105
+ 5505 2570
= 5506 586
imp 5504 5507
imp 1840 5508
all 5509
all 5510
+ 5425 114
= 5512 8
+ 51 5425
+ 5514 1648
= 5515 586
imp 5513 5516
imp 1840 5517
all 5518
all 5519
all 5520
spec 1869 5068 1882
spec 5521 2424 5522
spec 5511 54 5523
spec 5502 5068 5524
spec 5494 20 5525
mp 1821 5526 1888
+ 5067 2423
= 5528 5067
+ 5077 2436
= 5530 5077
+ 5217 2595
= 5532 5217
imp 5531 5533
imp 2298 5534
+ 5090 2453
= 5536 8
+ 5224 2602
= 5538 2312
imp 5537 5539
imp 2298 5540
all 5541
+ 5104 2471
= 5543 8
+ 5232 2610
= 5545 586
imp 5544 5546
imp 2317 5547
all 5548
all 5549
+ 5424 114
= 5551 8
+ 51 5424
+ 5553 1527
= 5554 586
imp 5552 5555
imp 2317 5556
all 5557
all 5558
all 5559
spec 2345 5067 2346
spec 5560 2423 5561
spec 5550 1 5562
spec 5542 5067 5563
spec 5535 114 5564
mp 2298 5565 2352
+ 5066 2422
= 5567 5066
+ 5076 2435
= 5569 5076
+ 5256 2626
= 5571 5256
imp 5570 5572
imp 2298 5573
+ 5089 2452
= 5575 8
+ 5263 2633
= 5577 2312
imp 5576 5578
imp 2298 5579
all 5580
+ 5103 2470
= 5582 8
+ 5271 2641
= 5584 586
imp 5583 5585
imp 2317 5586
all 5587
all 5588
+ 5423 114
= 5590 8
+ 51 5423
+ 5592 1527
= 5593 586
imp 5591 5594
imp 2317 5595
all 5596
all 5597
all 5598
spec 2345 5066 2346
spec 5599 2422 5600
spec 5589 1 5601
spec 5581 5066 5602
spec 5574 129 5603
mp 2298 5604 2352
+ 5065 2421
= 5606 5065
+ 5075 2434
= 5608 5075
+ 5295 2657
= 5610 5295
imp 5609 5611
imp 2298 5612
+ 5088 2451
= 5614 8
+ 5302 2664
= 5616 2312
imp 5615 5617
imp 2298 5618
all 5619
+ 5102 2469
= 5621 8
+ 5310 2672
= 5623 586
imp 5622 5624
imp 2317 5625
all 5626
all 5627
+ 5422 114
= 5629 8
+ 51 5422
+ 5631 1527
= 5632 586
imp 5630 5633
imp 2317 5634
all 5635
all 5636
all 5637
spec 2345 5065 2346
spec 5638 2421 5639
spec 5628 1 5640
spec 5620 5065 5641
spec 5613 280 5642
mp 2298 5643 2352
+ 5322 2696
= 5645 5322
imp 3652 5646
imp 1429 5647
+ 5327 2703
= 5649 1484
imp 3658 5650
imp 1429 5651
all 5652
+ 5333 2711
= 5654 586
imp 3665 5655
imp 1489 5656
all 5657
all 5658
+ 58 3115
+ 5660 1527
= 5661 586
imp 3366 5662
imp 1489 5663
all 5664
all 5665
all 5666
spec 1543 2420 1556
spec 5667 2420 5668
spec 5659 54 5669
spec 5653 2420 5670
spec 5648 673 5671
mp 1429 5672 1562
mp 3650 5673 3696
mp 5607 5644 5674
mp 5568 5605 5675
mp 5529 5566 5676
mp 5487 5527 5677
mp 5445 5485 5678
mp 5391 5443 5679
= 673 5388
+ 620 5393
= 786 5682
+ 5682 0
= 1237 5684
imp 2762 5685
imp 5683 5686
= 734 8
= 1272 11
imp 2768 5689
imp 5688 5690
all 5691
+ 738 20
= 5693 11
imp 545 5694
imp 4836 5695
all 5696
all 5697
spec 706 673 1043
spec 5698 20 5699
spec 5692 5388 5700
spec 5687 2427 5701
= 0 5682
= 5682 0
+ 1 673
spec 6 673 1043
+ 1 5387
+ 1 5393
= 5708 5
= 5393 0
+ 1 5386
+ 1 5392
= 5712 5
= 5392 0
+ 1 5068
+ 1 5078
= 5716 5
= 5078 0
+ 1 5067
+ 1 5077
= 5720 5
= 5077 0
+ 1 5066
+ 1 5076
= 5724 5
= 5076 0
+ 1 5065
+ 1 5075
= 5728 5
= 5075 0
+ 673 1
add0 673
law 5732
+ 673 2420
+ 786 2433
= 5735 1121
refl 5734
law 5737
subst 5736 2420 1 3759 5738
= 5075 3763
spec 59 673 1043
refl 5065
law 5742
subst 5740 1391 673 5741 5743
subst 5730 5734 5731 5739 5744
subst 5730 5731 673 5733 5745
refl 5727
law 5747
subst 5729 5065 673 5746 5748
+ 0 5075
= 5076 5750
refl 5066
law 5752
subst 5751 1415 1 3776 5753
subst 5726 5727 5705 5749 5754
subst 5726 5705 673 5706 5755
refl 5723
law 5757
subst 5725 5066 673 5756 5758
+ 0 5076
= 5077 5760
refl 5067
law 5762
subst 5761 1414 1 3787 5763
subst 5722 5723 5705 5759 5764
subst 5722 5705 673 5706 5765
refl 5719
law 5767
subst 5721 5067 673 5766 5768
+ 0 5077
= 5078 5770
refl 5068
law 5772
subst 5771 1413 1 3798 5773
subst 5718 5719 5705 5769 5774
subst 5718 5705 673 5706 5775
refl 5715
law 5777
subst 5717 5068 673 5776 5778
+ 0 5078
= 5392 5780
refl 5386
law 5782
subst 5781 710 1 3809 5783
subst 5714 5715 5705 5779 5784
subst 5714 5705 673 5706 5785
refl 5711
law 5787
subst 5713 5386 673 5786 5788
+ 0 5392
= 5393 5790
refl 5387
law 5792
subst 5791 620 1 3820 5793
subst 5710 5711 5705 5789 5794
subst 5710 5705 673 5706 5795
refl 5707
law 5797
subst 5709 5387 673 5796 5798
+ 0 5393
= 5682 5800
refl 5388
law 5802
subst 5801 51 1 3869 5803
subst 5704 5707 5705 5799 5804
subst 5704 5705 673 5706 5805
subst 5703 5388 673 5806 5803
mp 5681 5702 5807
mp 2758 5808 4431
subst 5363 5389 5071 5680 5809
mp 5360 5385 5810
subst 5064 5072 1424 5359 5811
spec 708 1176 1043
subst 1934 5062 1424 5812 5813
mp 1930 5061 5814
subst 1402 1425 1400 1929 5815
refl 1375
law 5817
subst 1401 1375 1400 5816 5818
+ 51 3444
+ 1400 5820
+ 1399 3444
= 5822 1399
+ 1454 3450
= 5824 1454
+ 51 3450
+ 1459 5826
= 5827 1459
imp 5825 5828
imp 1429 5829
* 1386 129
+ 1463 1386
+ 1430 5832
+ 1392 5833
+ 1391 5834
+ 1390 5835
+ 5831 5836
+ 1388 5837
+ 5838 3459
= 5839 8
+ 58 5838
+ 51 3459
+ 5841 5842
= 5843 1484
imp 5840 5844
imp 1429 5845
all 5846
* 1386 280
+ 1490 1386
+ 1463 5849
+ 1430 5850
+ 1392 5851
+ 1391 5852
+ 5848 5853
+ 1389 5854
+ 5855 3469
= 5856 8
+ 58 5855
+ 51 3469
+ 5858 5859
= 5860 586
imp 5857 5861
imp 1489 5862
all 5863
all 5864
* 1386 673
+ 1516 1386
+ 1490 5867
+ 1463 5868
+ 1430 5869
+ 1392 5870
+ 5866 5871
+ 1390 5872
+ 5873 114
= 5874 8
+ 58 5873
+ 5876 1527
= 5877 586
imp 5875 5878
imp 1489 5879
all 5880
all 5881
all 5882
spec 1543 1399 1556
spec 5883 3444 5884
spec 5865 54 5885
spec 5847 1399 5886
spec 5830 0 5887
mp 1429 5888 1562
+ 1398 3071
= 5890 1398
+ 1453 3079
= 5892 1453
+ 1571 3501
= 5894 1571
imp 5893 5895
imp 1429 5896
+ 5837 3090
= 5898 8
+ 58 5837
+ 5900 3508
= 5901 1484
imp 5899 5902
imp 1429 5903
all 5904
+ 5854 3102
= 5906 8
+ 58 5854
+ 5908 3516
= 5909 586
imp 5907 5910
imp 1489 5911
all 5912
all 5913
+ 5872 114
= 5915 8
+ 58 5872
+ 5917 1527
= 5918 586
imp 5916 5919
imp 1489 5920
all 5921
all 5922
all 5923
spec 1543 1398 1556
spec 5924 3071 5925
spec 5914 54 5926
spec 5905 1398 5927
spec 5897 8 5928
mp 1429 5929 1562
+ 1397 2424
= 5931 1397
+ 1386 1
= 5933 1386
+ 1452 2437
= 5935 1452
+ 1620 3187
= 5937 1620
imp 5936 5938
imp 5934 5939
+ 5836 2454
= 5941 8
+ 1619 5836
+ 5943 3194
= 5944 1629
imp 5942 5945
imp 5934 5946
all 5947
= 5933 20
+ 5853 2472
= 5950 8
+ 1619 5853
+ 5952 3202
= 5953 586
imp 5951 5954
imp 5949 5955
all 5956
all 5957
+ 5871 114
= 5959 8
+ 1619 5871
+ 5961 1527
= 5962 586
imp 5960 5963
imp 5949 5964
all 5965
all 5966
all 5967
+ 1619 129
+ 5969 1527
= 5970 586
imp 720 5971
imp 5949 5972
all 5973
all 5974
all 5975
all 5976
+ 1386 280
= 5978 20
+ 5969 722
= 5980 586
imp 720 5981
imp 5979 5982
all 5983
all 5984
all 5985
all 5986
all 5987
spec 732 1386 1043
spec 5988 1 5989
spec 5977 1397 5990
spec 5968 2424 5991
spec 5958 1386 5992
spec 5948 1397 5993
spec 5940 20 5994
spec 3 1386 1043
mp 5934 5995 5996
+ 1396 2423
= 5998 1396
+ 1451 2436
= 6000 1451
+ 1687 2595
= 6002 1687
imp 6001 6003
imp 1429 6004
+ 5835 2453
= 6006 8
+ 58 5835
+ 6008 2602
= 6009 1484
imp 6007 6010
imp 1429 6011
all 6012
+ 5852 2471
= 6014 8
+ 58 5852
+ 6016 2610
= 6017 586
imp 6015 6018
imp 1489 6019
all 6020
all 6021
+ 5870 114
= 6023 8
+ 58 5870
+ 6025 1527
= 6026 586
imp 6024 6027
imp 1489 6028
all 6029
all 6030
all 6031
spec 1543 1396 1556
spec 6032 2423 6033
spec 6022 54 6034
spec 6013 1396 6035
spec 6005 114 6036
mp 1429 6037 1562
+ 1395 2422
= 6039 1395
+ 1450 2435
= 6041 1450
+ 1733 2626
= 6043 1733
imp 6042 6044
imp 1429 6045
+ 5834 2452
= 6047 8
+ 58 5834
+ 6049 2633
= 6050 1484
imp 6048 6051
imp 1429 6052
all 6053
+ 5851 2470
= 6055 8
+ 58 5851
+ 6057 2641
= 6058 586
imp 6056 6059
imp 1489 6060
all 6061
all 6062
+ 5869 114
= 6064 8
+ 58 5869
+ 6066 1527
= 6067 586
imp 6065 6068
imp 1489 6069
all 6070
all 6071
all 6072
spec 1543 1395 1556
spec 6073 2422 6074
spec 6063 54 6075
spec 6054 1395 6076
spec 6046 129 6077
mp 1429 6078 1562
+ 1394 2421
= 6080 1394
+ 1449 2434
= 6082 1449
+ 1779 2657
= 6084 1779
imp 6083 6085
imp 1429 6086
+ 5833 2451
= 6088 8
+ 58 5833
+ 6090 2664
= 6091 1484
imp 6089 6092
imp 1429 6093
all 6094
+ 5850 2469
= 6096 8
+ 58 5850
+ 6098 2672
= 6099 586
imp 6097 6100
imp 1489 6101
all 6102
all 6103
+ 5868 114
= 6105 8
+ 58 5868
+ 6107 1527
= 6108 586
imp 6106 6109
imp 1489 6110
all 6111
all 6112
all 6113
spec 1543 1394 1556
spec 6114 2421 6115
spec 6104 54 6116
spec 6095 1394 6117
spec 6087 280 6118
mp 1429 6119 1562
+ 1393 2420
= 6121 1393
+ 1448 2433
= 6123 1448
+ 1827 2696
= 6125 1827
imp 6124 6126
imp 1429 6127
+ 5832 2450
= 6129 8
+ 58 5832
+ 6131 2703
= 6132 1484
imp 6130 6133
imp 1429 6134
all 6135
+ 5849 2468
= 6137 8
+ 58 5849
+ 6139 2711
= 6140 586
imp 6138 6141
imp 1489 6142
all 6143
all 6144
+ 5867 114
= 6146 8
+ 58 5867
+ 6148 1527
= 6149 586
imp 6147 6150
imp 1489 6151
all 6152
all 6153
all 6154
spec 1543 1393 1556
spec 6155 2420 6156
spec 6145 54 6157
spec 6136 1393 6158
spec 6128 673 6159
mp 1429 6160 1562
+ 1893 2723
= 6162 1893
imp 5934 6163
imp 1429 6164
= 5933 8
= 6162 1484
imp 6166 6167
imp 1429 6168
all 6169
= 6162 586
imp 6166 6171
imp 1489 6172
all 6173
all 6174
+ 1386 114
= 6176 8
+ 1893 1527
= 6178 586
imp 6177 6179
imp 1489 6180
all 6181
all 6182
all 6183
spec 1543 1386 1556
spec 6184 1 6185
spec 6175 54 6186
spec 6170 1386 6187
spec 6165 786 6188
mp 1429 6189 1562
mp 5934 6190 5996
mp 6122 6161 6191
mp 6081 6120 6192
mp 6040 6079 6193
mp 5999 6038 6194
mp 5932 5997 6195
mp 5891 5930 6196
mp 5823 5889 6197
= 1 5820
= 1376 1400
+ 1385 1454
= 1294 6201
= 1 0
+ 6201 0
= 1383 6204
imp 6203 6205
imp 6202 6206
= 1328 8
+ 1328 1
= 6209 11
imp 6203 6210
imp 6208 6211
all 6212
= 1358 8
+ 1358 20
= 6215 11
imp 545 6216
imp 6214 6217
all 6218
all 6219
spec 706 1376 1043
spec 6220 1 6221
spec 6213 1400 6222
spec 6207 5820 6223
= 1294 0
+ 54 1303
+ 54 1293
= 6227 0
+ 1391 1405
+ 1390 6229
+ 1389 6230
+ 1388 6231
+ 1387 6232
+ 1385 6233
+ 58 6234
+ 3075 6235
+ 3074 6234
= 6237 1399
+ 1392 1431
+ 1391 6239
+ 1390 6240
+ 1389 6241
+ 1447 6242
+ 1403 6243
+ 3081 6244
= 6245 1454
+ 58 6244
+ 3085 6247
= 6248 1459
imp 6246 6249
imp 1821 6250
+ 1430 1464
+ 1392 6252
+ 1391 6253
+ 1390 6254
+ 5831 6255
+ 1388 6256
+ 3092 6257
= 6258 8
+ 58 6257
+ 3096 6260
= 6261 1484
imp 6259 6262
imp 1821 6263
all 6264
+ 1463 1491
+ 1430 6266
+ 1392 6267
+ 1391 6268
+ 5848 6269
+ 1389 6270
+ 3104 6271
= 6272 8
+ 58 6271
+ 3108 6274
= 6275 586
imp 6273 6276
imp 1840 6277
all 6278
all 6279
+ 5120 1648
= 6281 586
imp 5119 6282
imp 1840 6283
all 6284
all 6285
all 6286
spec 1869 3074 1882
spec 6287 6234 6288
spec 6280 54 6289
spec 6265 1399 6290
spec 6251 0 6291
mp 1821 6292 1888
+ 2787 6233
= 6294 1398
+ 2800 6243
= 6296 1453
+ 58 6243
+ 3143 6298
= 6299 1571
imp 6297 6300
imp 1821 6301
+ 2816 6256
= 6303 8
+ 58 6256
+ 3151 6305
= 6306 1484
imp 6304 6307
imp 1821 6308
all 6309
+ 2833 6270
= 6311 8
+ 58 6270
+ 3160 6313
= 6314 586
imp 6312 6315
imp 1840 6316
all 6317
all 6318
+ 5160 1648
= 6320 586
imp 2899 6321
imp 1840 6322
all 6323
all 6324
all 6325
spec 1869 2787 1882
spec 6326 6233 6327
spec 6319 54 6328
spec 6310 1398 6329
spec 6302 8 6330
mp 1821 6331 1888
+ 2786 6232
= 6333 1397
+ 1 1386
= 6335 1386
+ 2799 6242
= 6337 1452
+ 1619 6242
+ 2918 6339
= 6340 1620
imp 6338 6341
imp 6336 6342
+ 2815 6255
= 6344 8
+ 1619 6255
+ 2926 6346
= 6347 1629
imp 6345 6348
imp 6336 6349
all 6350
= 6335 20
+ 2832 6269
= 6353 8
+ 1619 6269
+ 2935 6355
= 6356 586
imp 6354 6357
imp 6352 6358
all 6359
all 6360
+ 1619 114
+ 2945 6362
= 6363 586
imp 2944 6364
imp 6352 6365
all 6366
all 6367
all 6368
+ 1861 6362
= 6370 586
imp 720 6371
imp 6352 6372
all 6373
all 6374
all 6375
all 6376
spec 1880 1386 1881
spec 6377 2786 6378
spec 6369 6232 6379
spec 6361 1386 6380
spec 6351 1397 6381
spec 6343 20 6382
spec 6 1386 1043
mp 6336 6383 6384
+ 2785 6231
= 6386 1396
+ 2798 6241
= 6388 1451
+ 58 6241
+ 2963 6390
= 6391 1687
imp 6389 6392
imp 1821 6393
+ 2814 6254
= 6395 8
+ 58 6254
+ 2971 6397
= 6398 1484
imp 6396 6399
imp 1821 6400
all 6401
+ 2831 6268
= 6403 8
+ 58 6268
+ 2980 6405
= 6406 586
imp 6404 6407
imp 1840 6408
all 6409
all 6410
spec 2997 6231 2998
spec 6411 54 6412
spec 6402 1396 6413
spec 6394 114 6414
mp 1821 6415 1888
+ 1963 6230
= 6417 1395
+ 1981 6240
= 6419 1450
+ 58 6240
+ 3004 6421
= 6422 1733
imp 6420 6423
imp 1821 6424
+ 2002 6253
= 6426 8
+ 58 6253
+ 3010 6428
= 6429 1484
imp 6427 6430
imp 1821 6431
all 6432
+ 2024 6267
= 6434 8
+ 58 6267
+ 3017 6436
= 6437 586
imp 6435 6438
imp 1840 6439
all 6440
all 6441
spec 3032 6230 3033
spec 6442 54 6443
spec 6433 1395 6444
spec 6425 129 6445
mp 1821 6446 1888
+ 1962 6229
= 6448 1394
+ 1980 6239
= 6450 1449
+ 58 6239
+ 2254 6452
= 6453 1779
imp 6451 6454
imp 1821 6455
+ 2001 6252
= 6457 8
+ 58 6252
+ 2262 6459
= 6460 1484
imp 6458 6461
imp 1821 6462
all 6463
+ 2023 6266
= 6465 8
+ 58 6266
+ 2271 6467
= 6468 586
imp 6466 6469
imp 1840 6470
all 6471
all 6472
spec 2288 6229 2289
spec 6473 54 6474
spec 6464 1394 6475
spec 6456 280 6476
mp 1821 6477 1888
+ 1417 1405
= 6479 1393
+ 1439 1431
= 6481 1448
+ 58 1431
+ 2301 6483
= 6484 1827
imp 6482 6485
imp 1821 6486
+ 1472 1464
= 6488 8
+ 58 1464
+ 2309 6490
= 6491 1484
imp 6489 6492
imp 1821 6493
all 6494
+ 1499 1491
= 6496 8
+ 58 1491
+ 2320 6498
= 6499 586
imp 6497 6500
imp 1840 6501
all 6502
all 6503
spec 5346 1405 5347
spec 6504 54 6505
spec 6495 1393 6506
spec 6487 673 6507
mp 1821 6508 1888
+ 1891 1890
= 6510 1893
imp 1613 6511
imp 1821 6512
= 6510 1484
imp 1897 6514
imp 1821 6515
all 6516
= 6510 586
imp 1897 6518
imp 1840 6519
all 6520
all 6521
spec 2375 54 2376
spec 6522 54 6523
spec 6517 1386 6524
spec 6513 786 6525
mp 1821 6526 1888
mp 1613 6527 1678
mp 6480 6509 6528
mp 6449 6478 6529
mp 6418 6447 6530
mp 6387 6416 6531
mp 6334 6385 6532
mp 6295 6332 6533
mp 6238 6293 6534
= 1303 6235
= 1293 0
= 6227 5364
imp 6537 6538
imp 5362 6539
= 1327 0
+ 54 1327
= 6542 11
imp 6541 6543
imp 5368 6544
all 6545
spec 5380 1303 5381
spec 6546 3075 6547
spec 6540 6235 6548
mp 3418 6549 3965
+ 1390 1418
+ 1389 6551
+ 1413 6552
+ 1387 6553
+ 620 6554
+ 58 6555
+ 1388 4436
+ 710 6557
+ 1385 6558
+ 51 6559
+ 6556 6560
+ 6555 6559
= 6562 6234
+ 1391 1440
+ 1390 6564
+ 1414 6565
+ 1447 6566
+ 710 6567
+ 1389 4451
+ 1413 6569
+ 1403 6570
+ 6568 6571
= 6572 6244
+ 58 6568
+ 51 6571
+ 6574 6575
= 6576 6247
imp 6573 6577
imp 1429 6578
+ 1392 1473
+ 1391 6580
+ 1415 6581
+ 5831 6582
+ 1413 6583
+ 1390 4469
+ 1414 6585
+ 1388 6586
+ 6584 6587
= 6588 8
+ 58 6584
+ 51 6587
+ 6590 6591
= 6592 1484
imp 6589 6593
imp 1429 6594
all 6595
+ 1430 1500
+ 1392 6597
+ 1404 6598
+ 5848 6599
+ 1414 6600
+ 1391 4488
+ 1415 6602
+ 1389 6603
+ 6601 6604
= 6605 8
+ 58 6601
+ 51 6604
+ 6607 6608
= 6609 586
imp 6606 6610
imp 1489 6611
all 6612
all 6613
+ 1490 2047
+ 1463 6615
+ 1430 6616
+ 1416 6617
+ 5866 6618
+ 1415 6619
+ 6620 114
= 6621 8
+ 58 6620
+ 6623 1527
= 6624 586
imp 6622 6625
imp 1489 6626
all 6627
all 6628
all 6629
spec 1543 6555 1556
spec 6630 6559 6631
spec 6614 54 6632
spec 6596 6234 6633
spec 6579 0 6634
mp 1429 6635 1562
+ 6554 6558
= 6637 6233
+ 6567 6570
= 6639 6243
+ 51 6567
+ 58 6570
+ 6641 6642
= 6643 6298
imp 6640 6644
imp 1821 6645
+ 6583 6586
= 6647 8
+ 51 6583
+ 58 6586
+ 6649 6650
= 6651 1484
imp 6648 6652
imp 1821 6653
all 6654
+ 6600 6603
= 6656 8
+ 51 6600
+ 58 6603
+ 6658 6659
= 6660 586
imp 6657 6661
imp 1840 6662
all 6663
all 6664
+ 6619 114
= 6666 8
+ 51 6619
+ 6668 1648
= 6669 586
imp 6667 6670
imp 1840 6671
all 6672
all 6673
all 6674
spec 1869 6554 1882
spec 6675 6558 6676
spec 6665 54 6677
spec 6655 6233 6678
spec 6646 8 6679
mp 1821 6680 1888
+ 6553 6557
= 6682 6232
+ 6566 6569
= 6684 6242
+ 1619 6566
+ 51 6569
+ 6686 6687
= 6688 6339
imp 6685 6689
imp 5934 6690
+ 6582 6585
= 6692 8
+ 1619 6582
+ 51 6585
+ 6694 6695
= 6696 1629
imp 6693 6697
imp 5934 6698
all 6699
+ 6599 6602
= 6701 8
+ 1619 6599
+ 51 6602
+ 6703 6704
= 6705 586
imp 6702 6706
imp 5949 6707
all 6708
all 6709
+ 6618 114
= 6711 8
+ 1619 6618
+ 6713 1527
= 6714 586
imp 6712 6715
imp 5949 6716
all 6717
all 6718
all 6719
spec 5977 6553 5990
spec 6720 6557 6721
spec 6710 1386 6722
spec 6700 6232 6723
spec 6691 20 6724
mp 5934 6725 5996
+ 6552 4436
= 6727 6231
+ 6565 4451
= 6729 6241
+ 51 6565
+ 58 4451
+ 6731 6732
= 6733 6390
imp 6730 6734
imp 1821 6735
+ 6581 4469
= 6737 8
+ 51 6581
+ 58 4469
+ 6739 6740
= 6741 1484
imp 6738 6742
imp 1821 6743
all 6744
+ 6598 4488
= 6746 8
+ 51 6598
+ 58 4488
+ 6748 6749
= 6750 586
imp 6747 6751
imp 1840 6752
all 6753
all 6754
+ 6617 114
= 6756 8
+ 51 6617
+ 6758 1648
= 6759 586
imp 6757 6760
imp 1840 6761
all 6762
all 6763
all 6764
spec 1869 6552 1882
spec 6765 4436 6766
spec 6755 54 6767
spec 6745 6231 6768
spec 6736 114 6769
mp 1821 6770 1888
+ 6551 4435
= 6772 6230
+ 6564 4450
= 6774 6240
+ 58 6564
+ 6776 4669
= 6777 6421
imp 6775 6778
imp 1429 6779
+ 6580 4468
= 6781 8
+ 58 6580
+ 6783 4677
= 6784 1484
imp 6782 6785
imp 1429 6786
all 6787
+ 6597 4487
= 6789 8
+ 58 6597
+ 6791 4686
= 6792 586
imp 6790 6793
imp 1489 6794
all 6795
all 6796
+ 6616 114
= 6798 8
+ 58 6616
+ 6800 1527
= 6801 586
imp 6799 6802
imp 1489 6803
all 6804
all 6805
all 6806
spec 1543 6551 1556
spec 6807 4435 6808
spec 6797 54 6809
spec 6788 6230 6810
spec 6780 129 6811
mp 1429 6812 1562
+ 1418 1970
= 6814 6229
+ 1440 1987
= 6816 6239
+ 58 1440
+ 6818 4714
= 6819 6452
imp 6817 6820
imp 1429 6821
+ 1473 2008
= 6823 8
+ 58 1473
+ 6825 4722
= 6826 1484
imp 6824 6827
imp 1429 6828
all 6829
+ 1500 2030
= 6831 8
+ 58 1500
+ 6833 4731
= 6834 586
imp 6832 6835
imp 1489 6836
all 6837
all 6838
+ 6615 114
= 6840 8
+ 58 6615
+ 6842 1527
= 6843 586
imp 6841 6844
imp 1489 6845
all 6846
all 6847
all 6848
spec 1543 1418 1556
spec 6849 1970 6850
spec 6839 54 6851
spec 6830 6229 6852
spec 6822 280 6853
mp 1429 6854 1562
+ 1825 2302
= 6856 6483
imp 2300 6857
imp 1429 6858
+ 1834 2310
= 6860 1484
imp 2308 6861
imp 1429 6862
all 6863
+ 1844 2321
= 6865 586
imp 2319 6866
imp 1489 6867
all 6868
all 6869
+ 58 2047
+ 6871 1527
= 6872 586
imp 2329 6873
imp 1489 6874
all 6875
all 6876
all 6877
spec 1543 1417 1556
spec 6878 1969 6879
spec 6870 54 6880
spec 6864 1405 6881
spec 6859 673 6882
mp 1429 6883 1562
mp 2296 6884 2382
mp 6815 6855 6885
mp 6773 6813 6886
mp 6728 6771 6887
mp 6683 6726 6888
mp 6638 6681 6889
mp 6563 6636 6890
= 1224 6560
= 1302 6556
+ 1385 6568
= 1292 6894
+ 6894 0
= 1293 6896
imp 1260 6897
imp 6895 6898
= 1326 8
= 1250 0
= 1327 11
imp 6901 6902
imp 6900 6903
all 6904
= 1355 8
+ 1355 20
= 6907 11
imp 545 6908
imp 6906 6909
all 6910
all 6911
spec 706 1302 1043
spec 6912 1224 6913
spec 6905 6556 6914
spec 6899 6560 6915
= 1292 0
+ 1414 6551
+ 1413 6918
+ 1387 6919
+ 620 6920
+ 51 6921
+ 58 3975
+ 6922 6923
+ 6921 3975
= 6925 6555
+ 1415 6564
+ 1414 6927
+ 1447 6928
+ 710 6929
+ 6930 3985
= 6931 6568
+ 51 6930
+ 58 3985
+ 6933 6934
= 6935 6574
imp 6932 6936
imp 1821 6937
+ 1404 6580
+ 1415 6939
+ 5831 6940
+ 1413 6941
+ 6942 3999
= 6943 8
+ 51 6942
+ 58 3999
+ 6945 6946
= 6947 1484
imp 6944 6948
imp 1821 6949
all 6950
+ 1416 6597
+ 1404 6952
+ 5848 6953
+ 1414 6954
+ 6955 4014
= 6956 8
+ 51 6955
+ 58 4014
+ 6958 6959
= 6960 586
imp 6957 6961
imp 1840 6962
all 6963
all 6964
+ 1438 6616
+ 1416 6966
+ 5866 6967
+ 1415 6968
+ 6969 114
= 6970 8
+ 51 6969
+ 6972 1648
= 6973 586
imp 6971 6974
imp 1840 6975
all 6976
all 6977
all 6978
spec 1869 6921 1882
spec 6979 3975 6980
spec 6965 54 6981
spec 6951 6555 6982
spec 6938 0 6983
mp 1821 6984 1888
+ 6920 3974
= 6986 6554
+ 6929 3984
= 6988 6567
+ 51 6929
+ 6990 4049
= 6991 6641
imp 6989 6992
imp 2298 6993
+ 6941 3998
= 6995 8
+ 51 6941
+ 6997 4057
= 6998 2312
imp 6996 6999
imp 2298 7000
all 7001
+ 6954 4013
= 7003 8
+ 51 6954
+ 7005 4066
= 7006 586
imp 7004 7007
imp 2317 7008
all 7009
all 7010
+ 6968 114
= 7012 8
+ 51 6968
+ 7014 1527
= 7015 586
imp 7013 7016
imp 2317 7017
all 7018
all 7019
all 7020
spec 2345 6920 2346
spec 7021 3974 7022
spec 7011 1 7023
spec 7002 6554 7024
spec 6994 8 7025
mp 2298 7026 2352
+ 6919 3973
= 7028 6553
+ 6928 3983
= 7030 6566
+ 1619 6928
+ 7032 4094
= 7033 6686
imp 7031 7034
imp 5934 7035
+ 6940 3997
= 7037 8
+ 1619 6940
+ 7039 4102
= 7040 1629
imp 7038 7041
imp 5934 7042
all 7043
+ 6953 4012
= 7045 8
+ 1619 6953
+ 7047 4111
= 7048 586
imp 7046 7049
imp 5949 7050
all 7051
all 7052
+ 6967 114
= 7054 8
+ 1619 6967
+ 7056 1527
= 7057 586
imp 7055 7058
imp 5949 7059
all 7060
all 7061
all 7062
spec 5977 6919 5990
spec 7063 3973 7064
spec 7053 1386 7065
spec 7044 6553 7066
spec 7036 20 7067
mp 5934 7068 5996
+ 6918 2790
= 7070 6552
+ 6927 2802
= 7072 6565
+ 51 6927
+ 7074 4139
= 7075 6731
imp 7073 7076
imp 2298 7077
+ 6939 2818
= 7079 8
+ 51 6939
+ 7081 4147
= 7082 2312
imp 7080 7083
imp 2298 7084
all 7085
+ 6952 2835
= 7087 8
+ 51 6952
+ 7089 4156
= 7090 586
imp 7088 7091
imp 2317 7092
all 7093
all 7094
+ 6966 114
= 7096 8
+ 51 6966
+ 7098 1527
= 7099 586
imp 7097 7100
imp 2317 7101
all 7102
all 7103
all 7104
spec 2345 6918 2346
spec 7105 2790 7106
spec 7095 1 7107
spec 7086 6552 7108
spec 7078 114 7109
mp 2298 7110 2352
+ 6551 2422
= 7112 6551
+ 6564 2435
= 7114 6564
+ 51 6564
+ 7116 3005
= 7117 6776
imp 7115 7118
imp 1821 7119
+ 6580 2452
= 7121 8
+ 51 6580
+ 7123 3011
= 7124 1484
imp 7122 7125
imp 1821 7126
all 7127
+ 6597 2470
= 7129 8
+ 51 6597
+ 7131 3018
= 7132 586
imp 7130 7133
imp 1840 7134
all 7135
all 7136
+ 51 6616
+ 7138 1648
= 7139 586
imp 6799 7140
imp 1840 7141
all 7142
all 7143
all 7144
spec 1869 6551 1882
spec 7145 2422 7146
spec 7137 54 7147
spec 7128 6551 7148
spec 7120 129 7149
mp 1821 7150 1888
+ 1418 2421
= 7152 1418
+ 1440 2434
= 7154 1440
+ 6818 2657
= 7156 6818
imp 7155 7157
imp 1429 7158
+ 1473 2451
= 7160 8
+ 6825 2664
= 7162 1484
imp 7161 7163
imp 1429 7164
all 7165
+ 1500 2469
= 7167 8
+ 6833 2672
= 7169 586
imp 7168 7170
imp 1489 7171
all 7172
all 7173
spec 6849 2421 6850
spec 7174 54 7175
spec 7166 1418 7176
spec 7159 280 7177
mp 1429 7178 1562
+ 1825 2696
= 7180 1825
imp 2695 7181
imp 1429 7182
+ 1834 2703
= 7184 1484
imp 2702 7185
imp 1429 7186
all 7187
+ 1844 2711
= 7189 586
imp 2710 7190
imp 1489 7191
all 7192
all 7193
spec 6878 2420 6879
spec 7194 54 7195
spec 7188 1417 7196
spec 7183 673 7197
mp 1429 7198 1562
mp 2693 7199 2750
mp 7153 7179 7200
mp 7113 7151 7201
mp 7071 7111 7202
mp 7029 7069 7203
mp 6987 7027 7204
mp 6926 6985 7205
= 130 6923
= 1301 6922
+ 620 6930
= 1290 7209
= 1291 0
+ 7209 0
= 1292 7212
imp 7211 7213
imp 7210 7214
= 1325 8
= 1176 0
= 1326 11
imp 7217 7218
imp 7216 7219
all 7220
= 1354 8
+ 1354 20
= 7223 11
imp 545 7224
imp 7222 7225
all 7226
all 7227
spec 706 1301 1043
spec 7228 130 7229
spec 7221 6922 7230
spec 7215 6923 7231
= 1290 0
+ 1387 2424
+ 620 7234
+ 51 7235
+ 710 6919
+ 620 7237
+ 51 7238
+ 7236 7239
+ 7235 7238
= 7241 6921
+ 1447 2437
+ 710 7243
+ 1413 6928
+ 710 7245
+ 7244 7246
= 7247 6930
+ 51 7244
+ 51 7246
+ 7249 7250
= 7251 6933
imp 7248 7252
imp 2298 7253
+ 5831 2454
+ 1413 7255
+ 1414 6940
+ 1413 7257
+ 7256 7258
= 7259 8
+ 51 7256
+ 51 7258
+ 7261 7262
= 7263 2312
imp 7260 7264
imp 2298 7265
all 7266
+ 5848 2472
+ 1414 7268
+ 1415 6953
+ 1414 7270
+ 7269 7271
= 7272 8
+ 51 7269
+ 51 7271
+ 7274 7275
= 7276 586
imp 7273 7277
imp 2317 7278
all 7279
all 7280
+ 5866 3119
+ 1415 7282
+ 7283 114
= 7284 8
+ 51 7283
+ 7286 1527
= 7287 586
imp 7285 7288
imp 2317 7289
all 7290
all 7291
all 7292
spec 2345 7235 2346
spec 7293 7238 7294
spec 7281 1 7295
spec 7267 6921 7296
spec 7254 0 7297
mp 2298 7298 2352
+ 7234 7237
= 7300 6920
+ 7243 7245
= 7302 6929
+ 51 7243
+ 51 7245
+ 7304 7305
= 7306 6990
imp 7303 7307
imp 2298 7308
+ 7255 7257
= 7310 8
+ 51 7255
+ 51 7257
+ 7312 7313
= 7314 2312
imp 7311 7315
imp 2298 7316
all 7317
+ 7268 7270
= 7319 8
+ 51 7268
+ 51 7270
+ 7321 7322
= 7323 586
imp 7320 7324
imp 2317 7325
all 7326
all 7327
+ 7282 114
= 7329 8
+ 51 7282
+ 7331 1527
= 7332 586
imp 7330 7333
imp 2317 7334
all 7335
all 7336
all 7337
spec 2345 7234 2346
spec 7338 7237 7339
spec 7328 1 7340
spec 7318 6920 7341
spec 7309 8 7342
mp 2298 7343 2352
+ 2424 6919
= 7345 6919
+ 2437 6928
= 7347 6928
+ 1619 2437
+ 51 6928
+ 7349 7350
= 7351 7032
imp 7348 7352
imp 5934 7353
+ 2454 6940
= 7355 8
+ 1619 2454
+ 51 6940
+ 7357 7358
= 7359 1629
imp 7356 7360
imp 5934 7361
all 7362
+ 2472 6953
= 7364 8
+ 1619 2472
+ 51 6953
+ 7366 7367
= 7368 586
imp 7365 7369
imp 5949 7370
all 7371
all 7372
+ 1619 3119
+ 7374 1527
= 7375 586
imp 3210 7376
imp 5949 7377
all 7378
all 7379
all 7380
spec 5977 2424 5990
spec 7381 6919 7382
spec 7373 1386 7383
spec 7363 6919 7384
spec 7354 20 7385
mp 5934 7386 5996
+ 2423 6918
= 7388 6918
+ 2436 6927
= 7390 6927
+ 2595 7074
= 7392 7074
imp 7391 7393
imp 2298 7394
+ 2453 6939
= 7396 8
+ 2602 7081
= 7398 2312
imp 7397 7399
imp 2298 7400
all 7401
+ 2471 6952
= 7403 8
+ 2610 7089
= 7405 586
imp 7404 7406
imp 2317 7407
all 7408
all 7409
spec 3257 6918 3258
spec 7410 1 7411
spec 7402 6918 7412
spec 7395 114 7413
mp 2298 7414 2352
+ 2422 6551
= 7416 6551
+ 2435 6564
= 7418 6564
+ 2626 7116
= 7420 7116
imp 7419 7421
imp 2298 7422
+ 2452 6580
= 7424 8
+ 2633 7123
= 7426 2312
imp 7425 7427
imp 2298 7428
all 7429
+ 2470 6597
= 7431 8
+ 2641 7131
= 7433 586
imp 7432 7434
imp 2317 7435
all 7436
all 7437
spec 3296 6551 3297
spec 7438 1 7439
spec 7430 6551 7440
spec 7423 129 7441
mp 2298 7442 2352
+ 2421 1418
= 7444 1418
+ 2434 1440
= 7446 1440
+ 2657 6818
= 7448 6818
imp 7447 7449
imp 1821 7450
+ 2451 1473
= 7452 8
+ 2664 6825
= 7454 1484
imp 7453 7455
imp 1821 7456
all 7457
+ 2469 1500
= 7459 8
+ 2672 6833
= 7461 586
imp 7460 7462
imp 1840 7463
all 7464
all 7465
+ 3328 1648
= 7467 586
imp 3327 7468
imp 1840 7469
all 7470
all 7471
all 7472
spec 1869 2421 1882
spec 7473 1418 7474
spec 7466 54 7475
spec 7458 1418 7476
spec 7451 280 7477
mp 1821 7478 1888
+ 2696 1825
= 7480 1825
imp 3345 7481
imp 1821 7482
+ 2703 1834
= 7484 1484
imp 3351 7485
imp 1821 7486
all 7487
+ 2711 1844
= 7489 586
imp 3358 7490
imp 1840 7491
all 7492
all 7493
+ 3367 1648
= 7495 586
imp 3366 7496
imp 1840 7497
all 7498
all 7499
all 7500
spec 1869 2420 1882
spec 7501 1417 7502
spec 7494 54 7503
spec 7488 1417 7504
spec 7483 673 7505
mp 1821 7506 1888
mp 3343 7507 3410
mp 7445 7479 7508
mp 7417 7443 7509
mp 7389 7415 7510
mp 7346 7387 7511
mp 7301 7344 7512
mp 7242 7299 7513
= 1204 7239
= 1300 7236
+ 620 7244
= 1287 7517
= 1289 0
+ 7517 0
= 1290 7520
imp 7519 7521
imp 7518 7522
= 1322 8
= 1324 0
= 1325 11
imp 7525 7526
imp 7524 7527
all 7528
= 1351 8
+ 1351 20
= 7531 11
imp 545 7532
imp 7530 7533
all 7534
all 7535
spec 706 1300 1043
spec 7536 1204 7537
spec 7529 7236 7538
spec 7523 7239 7539
= 1287 0
+ 2427 2427
+ 2426 2426
= 7543 7235
+ 2439 2439
= 7545 7244
+ 2443 2443
= 7547 7249
imp 7546 7548
imp 2298 7549
+ 2456 2456
= 7551 8
+ 2460 2460
= 7553 2312
imp 7552 7554
imp 2298 7555
all 7556
+ 2474 2474
= 7558 8
+ 2478 2478
= 7560 586
imp 7559 7561
imp 2317 7562
all 7563
all 7564
+ 1391 3119
+ 1415 7566
+ 7567 114
= 7568 8
+ 51 7567
+ 7570 1527
= 7571 586
imp 7569 7572
imp 2317 7573
all 7574
all 7575
all 7576
spec 2345 2426 2346
spec 7577 2426 7578
spec 7565 1 7579
spec 7557 7235 7580
spec 7550 0 7581
mp 2298 7582 2352
+ 2425 2425
= 7584 7234
+ 2438 2438
= 7586 7243
+ 2508 2508
= 7588 7304
imp 7587 7589
imp 2298 7590
+ 2455 2455
= 7592 8
+ 2516 2516
= 7594 2312
imp 7593 7595
imp 2298 7596
all 7597
+ 2473 2473
= 7599 8
+ 2525 2525
= 7601 586
imp 7600 7602
imp 2317 7603
all 7604
all 7605
+ 7566 114
= 7607 8
+ 51 7566
+ 7609 1527
= 7610 586
imp 7608 7611
imp 2317 7612
all 7613
all 7614
all 7615
spec 2345 2425 2346
spec 7616 2425 7617
spec 7606 1 7618
spec 7598 7234 7619
spec 7591 8 7620
mp 2298 7621 2352
+ 2553 2553
= 7623 7349
imp 3540 7624
imp 1613 7625
+ 2561 2561
= 7627 1629
imp 3546 7628
imp 1613 7629
all 7630
+ 2570 2570
= 7632 586
imp 3553 7633
imp 1634 7634
all 7635
all 7636
+ 58 3119
+ 7638 1648
= 7639 586
imp 3210 7640
imp 1634 7641
all 7642
all 7643
all 7644
spec 1663 2424 1664
spec 7645 2424 7646
spec 7637 1386 7647
spec 7631 2424 7648
spec 7626 20 7649
mp 1613 7650 1678
mp 3538 7651 3700
mp 7585 7622 7652
mp 7544 7583 7653
= 114 4382
+ 4382 0
= 1287 7656
imp 2762 7657
imp 7655 7658
= 129 8
= 1322 11
imp 2768 7661
imp 7660 7662
all 7663
= 1159 11
imp 545 7665
imp 4219 7666
all 7667
all 7668
spec 706 20 1043
spec 7669 20 7670
spec 7664 2427 7671
spec 7659 2427 7672
mp 2758 7673 4431
mp 2758 7674 4431
subst 7541 7542 7236 7654 7675
mp 7516 7540 7676
+ 1390 5065
+ 1414 7678
+ 1413 7679
+ 710 7680
+ 620 7681
+ 51 7682
+ 7683 3075
+ 7682 3074
= 7685 7238
+ 1391 5075
+ 1415 7687
+ 1414 7688
+ 1413 7689
+ 710 7690
+ 7691 3081
= 7692 7246
+ 51 7691
+ 7694 3085
= 7695 7250
imp 7693 7696
imp 2298 7697
+ 1392 5088
+ 1404 7699
+ 1415 7700
+ 1414 7701
+ 1413 7702
+ 7703 3092
= 7704 8
+ 51 7703
+ 7706 3096
= 7707 2312
imp 7705 7708
imp 2298 7709
all 7710
+ 1430 5102
+ 1416 7712
+ 1404 7713
+ 1415 7714
+ 1414 7715
+ 7716 3104
= 7717 8
+ 51 7716
+ 7719 3108
= 7720 586
imp 7718 7721
imp 2317 7722
all 7723
all 7724
+ 1463 5422
+ 1438 7726
+ 1416 7727
+ 1404 7728
+ 1415 7729
+ 7730 114
= 7731 8
+ 51 7730
+ 7733 1527
= 7734 586
imp 7732 7735
imp 2317 7736
all 7737
all 7738
all 7739
spec 2345 7682 2346
spec 7740 3074 7741
spec 7725 1 7742
spec 7711 7238 7743
spec 7698 0 7744
mp 2298 7745 2352
+ 7681 2787
= 7747 7237
+ 7690 2800
= 7749 7245
+ 51 7690
+ 7751 3143
= 7752 7305
imp 7750 7753
imp 2298 7754
+ 7702 2816
= 7756 8
+ 51 7702
+ 7758 3151
= 7759 2312
imp 7757 7760
imp 2298 7761
all 7762
+ 7715 2833
= 7764 8
+ 51 7715
+ 7766 3160
= 7767 586
imp 7765 7768
imp 2317 7769
all 7770
all 7771
+ 7729 114
= 7773 8
+ 51 7729
+ 7775 1527
= 7776 586
imp 7774 7777
imp 2317 7778
all 7779
all 7780
all 7781
spec 2345 7681 2346
spec 7782 2787 7783
spec 7772 1 7784
spec 7763 7237 7785
spec 7755 8 7786
mp 2298 7787 2352
+ 7680 2786
= 7789 6919
+ 7689 2799
= 7791 6928
+ 51 7689
+ 7793 2918
= 7794 7350
imp 7792 7795
imp 2298 7796
+ 7701 2815
= 7798 8
+ 51 7701
+ 7800 2926
= 7801 2312
imp 7799 7802
imp 2298 7803
all 7804
+ 7714 2832
= 7806 8
+ 51 7714
+ 7808 2935
= 7809 586
imp 7807 7810
imp 2317 7811
all 7812
all 7813
+ 7728 114
= 7815 8
+ 51 7728
+ 7817 1527
= 7818 586
imp 7816 7819
imp 2317 7820
all 7821
all 7822
all 7823
spec 2345 7680 2346
spec 7824 2786 7825
spec 7814 1 7826
spec 7805 6919 7827
spec 7797 20 7828
mp 2298 7829 2352
+ 7679 2785
= 7831 6918
+ 7688 2798
= 7833 6927
+ 51 7688
+ 7835 2963
= 7836 7074
imp 7834 7837
imp 2298 7838
+ 7700 2814
= 7840 8
+ 51 7700
+ 7842 2971
= 7843 2312
imp 7841 7844
imp 2298 7845
all 7846
+ 7713 2831
= 7848 8
+ 51 7713
+ 7850 2980
= 7851 586
imp 7849 7852
imp 2317 7853
all 7854
all 7855
+ 7727 114
= 7857 8
+ 51 7727
+ 7859 1527
= 7860 586
imp 7858 7861
imp 2317 7862
all 7863
all 7864
all 7865
spec 2345 7679 2346
spec 7866 2785 7867
spec 7856 1 7868
spec 7847 6918 7869
spec 7839 114 7870
mp 2298 7871 2352
+ 7678 1963
= 7873 6551
+ 7687 1981
= 7875 6564
+ 51 7687
+ 7877 3004
= 7878 7116
imp 7876 7879
imp 2298 7880
+ 7699 2002
= 7882 8
+ 51 7699
+ 7884 3010
= 7885 2312
imp 7883 7886
imp 2298 7887
all 7888
+ 7712 2024
= 7890 8
+ 51 7712
+ 7892 3017
= 7893 586
imp 7891 7894
imp 2317 7895
all 7896
all 7897
+ 7726 114
= 7899 8
+ 51 7726
+ 7901 1527
= 7902 586
imp 7900 7903
imp 2317 7904
all 7905
all 7906
all 7907
spec 2345 7678 2346
spec 7908 1963 7909
spec 7898 1 7910
spec 7889 6551 7911
spec 7881 129 7912
mp 2298 7913 2352
+ 5065 1962
= 7915 1418
+ 5075 1980
= 7917 1440
+ 58 5075
+ 7919 2254
= 7920 6818
imp 7918 7921
imp 1429 7922
+ 5088 2001
= 7924 8
+ 58 5088
+ 7926 2262
= 7927 1484
imp 7925 7928
imp 1429 7929
all 7930
+ 5102 2023
= 7932 8
+ 58 5102
+ 7934 2271
= 7935 586
imp 7933 7936
imp 1489 7937
all 7938
all 7939
+ 58 5422
+ 7941 1527
= 7942 586
imp 5630 7943
imp 1489 7944
all 7945
all 7946
all 7947
spec 1543 5065 1556
spec 7948 1962 7949
spec 7940 54 7950
spec 7931 1418 7951
spec 7923 280 7952
mp 1429 7953 1562
+ 5322 2301
= 7955 1825
imp 3345 7956
imp 1429 7957
+ 5327 2309
= 7959 1484
imp 3351 7960
imp 1429 7961
all 7962
+ 5333 2320
= 7964 586
imp 3358 7965
imp 1489 7966
all 7967
all 7968
spec 5667 1417 5668
spec 7969 54 7970
spec 7963 1417 7971
spec 7958 673 7972
mp 1429 7973 1562
mp 3343 7974 3410
mp 7916 7954 7975
mp 7874 7914 7976
mp 7832 7872 7977
mp 7790 7830 7978
mp 7748 7788 7979
mp 7686 7746 7980
= 1203 7683
+ 620 7691
= 1288 7983
+ 7983 0
= 1289 7985
imp 3422 7986
imp 7984 7987
= 1323 8
= 1324 11
imp 3422 7990
imp 7989 7991
all 7992
= 1352 8
+ 1352 20
= 7995 11
imp 545 7996
imp 7994 7997
all 7998
all 7999
spec 706 1203 1043
spec 8000 54 8001
spec 7993 7683 8002
spec 7988 3075 8003
= 1288 0
+ 4446 5388
+ 4445 5387
= 8007 7682
+ 4459 5393
= 8009 7691
+ 4463 5396
= 8011 7694
imp 8010 8012
imp 2298 8013
+ 4477 5402
= 8015 8
+ 4481 5405
= 8017 2312
imp 8016 8018
imp 2298 8019
all 8020
+ 4496 5412
= 8022 8
+ 4500 5415
= 8024 586
imp 8023 8025
imp 2317 8026
all 8027
all 8028
+ 1463 3116
+ 1438 8030
+ 1416 8031
+ 1404 8032
+ 1415 8033
+ 8034 114
= 8035 8
+ 51 8034
+ 8037 1527
= 8038 586
imp 8036 8039
imp 2317 8040
all 8041
all 8042
all 8043
spec 2345 4445 2346
spec 8044 5387 8045
spec 8029 1 8046
spec 8021 7682 8047
spec 8014 0 8048
mp 2298 8049 2352
+ 4444 5386
= 8051 7681
+ 4458 5392
= 8053 7690
+ 4535 5448
= 8055 7751
imp 8054 8056
imp 2298 8057
+ 4476 5401
= 8059 8
+ 4543 5455
= 8061 2312
imp 8060 8062
imp 2298 8063
all 8064
+ 4495 5411
= 8066 8
+ 4552 5463
= 8068 586
imp 8067 8069
imp 2317 8070
all 8071
all 8072
+ 8033 114
= 8074 8
+ 51 8033
+ 8076 1527
= 8077 586
imp 8075 8078
imp 2317 8079
all 8080
all 8081
all 8082
spec 2345 4444 2346
spec 8083 5386 8084
spec 8073 1 8085
spec 8065 7681 8086
spec 8058 8 8087
mp 2298 8088 2352
+ 4443 5068
= 8090 7680
+ 4457 5078
= 8092 7689
+ 4580 5490
= 8094 7793
imp 8093 8095
imp 2298 8096
+ 4475 5091
= 8098 8
+ 4588 5497
= 8100 2312
imp 8099 8101
imp 2298 8102
all 8103
+ 4494 5105
= 8105 8
+ 4597 5505
= 8107 586
imp 8106 8108
imp 2317 8109
all 8110
all 8111
+ 8032 114
= 8113 8
+ 51 8032
+ 8115 1527
= 8116 586
imp 8114 8117
imp 2317 8118
all 8119
all 8120
all 8121
spec 2345 4443 2346
spec 8122 5068 8123
spec 8112 1 8124
spec 8104 7680 8125
spec 8097 20 8126
mp 2298 8127 2352
+ 4442 5067
= 8129 7679
+ 4456 5077
= 8131 7688
+ 4625 5217
= 8133 7835
imp 8132 8134
imp 2298 8135
+ 4474 5090
= 8137 8
+ 4633 5224
= 8139 2312
imp 8138 8140
imp 2298 8141
all 8142
+ 4493 5104
= 8144 8
+ 4642 5232
= 8146 586
imp 8145 8147
imp 2317 8148
all 8149
all 8150
+ 8031 114
= 8152 8
+ 51 8031
+ 8154 1527
= 8155 586
imp 8153 8156
imp 2317 8157
all 8158
all 8159
all 8160
spec 2345 4442 2346
spec 8161 5067 8162
spec 8151 1 8163
spec 8143 7679 8164
spec 8136 114 8165
mp 2298 8166 2352
+ 4441 5066
= 8168 7678
+ 4455 5076
= 8170 7687
+ 4670 5256
= 8172 7877
imp 8171 8173
imp 2298 8174
+ 4473 5089
= 8176 8
+ 4678 5263
= 8178 2312
imp 8177 8179
imp 2298 8180
all 8181
+ 4492 5103
= 8183 8
+ 4687 5271
= 8185 586
imp 8184 8186
imp 2317 8187
all 8188
all 8189
+ 8030 114
= 8191 8
+ 51 8030
+ 8193 1527
= 8194 586
imp 8192 8195
imp 2317 8196
all 8197
all 8198
all 8199
spec 2345 4441 2346
spec 8200 5066 8201
spec 8190 1 8202
spec 8182 7678 8203
spec 8175 129 8204
mp 2298 8205 2352
+ 2421 5065
= 8207 5065
+ 2434 5075
= 8209 5075
+ 4715 5295
= 8211 7919
imp 8210 8212
imp 1429 8213
+ 2451 5088
= 8215 8
+ 4723 5302
= 8217 1484
imp 8216 8218
imp 1429 8219
all 8220
+ 2469 5102
= 8222 8
+ 4732 5310
= 8224 586
imp 8223 8225
imp 1489 8226
all 8227
all 8228
+ 58 3116
+ 8230 1527
= 8231 586
imp 3327 8232
imp 1489 8233
all 8234
all 8235
all 8236
spec 1543 2421 1556
spec 8237 5065 8238
spec 8229 54 8239
spec 8221 5065 8240
spec 8214 280 8241
mp 1429 8242 1562
+ 2696 5322
= 8244 5322
imp 3652 8245
imp 1821 8246
+ 2703 5327
= 8248 1484
imp 3658 8249
imp 1821 8250
all 8251
+ 2711 5333
= 8253 586
imp 3665 8254
imp 1840 8255
all 8256
all 8257
spec 7501 2420 7502
spec 8258 54 8259
spec 8252 2420 8260
spec 8247 673 8261
mp 1821 8262 1888
mp 3650 8263 3696
mp 8208 8243 8264
mp 8169 8206 8265
mp 8130 8167 8266
mp 8091 8128 8267
mp 8052 8089 8268
mp 8008 8050 8269
= 673 4966
+ 4966 0
= 1288 8272
imp 4837 8273
imp 8271 8274
= 786 8
= 734 0
= 1323 11
imp 8277 8278
imp 8276 8279
all 8280
+ 734 20
= 8282 11
imp 545 8283
imp 5688 8284
all 8285
all 8286
spec 706 280 1043
spec 8287 673 8288
spec 8281 4446 8289
spec 8275 5388 8290
mp 4828 8291 5056
mp 5681 8292 5807
subst 8005 8006 7683 8270 8293
mp 7982 8004 8294
mp 3418 8295 3965
subst 7519 7684 7239 7981 8296
mp 7515 7677 8297
subst 7233 7240 6922 7514 8298
mp 7208 7232 8299
+ 3976 3445
+ 3975 3444
= 8302 3975
+ 3985 3450
= 8304 3985
+ 3989 3453
= 8306 6934
imp 8305 8307
imp 1821 8308
+ 3999 3459
= 8310 8
+ 4003 3462
= 8312 1484
imp 8311 8313
imp 1821 8314
all 8315
+ 4014 3469
= 8317 8
+ 4018 3472
= 8319 586
imp 8318 8320
imp 1840 8321
all 8322
all 8323
+ 1430 3117
+ 1416 8325
+ 1404 8326
+ 1415 8327
+ 8328 114
= 8329 8
+ 51 8328
+ 8331 1648
= 8332 586
imp 8330 8333
imp 1840 8334
all 8335
all 8336
all 8337
spec 1869 3975 1882
spec 8338 3444 8339
spec 8324 54 8340
spec 8316 3975 8341
spec 8309 0 8342
mp 1821 8343 1888
+ 3974 3071
= 8345 3974
+ 3984 3079
= 8347 3984
+ 4049 3501
= 8349 4049
imp 8348 8350
imp 2298 8351
+ 3998 3090
= 8353 8
+ 4057 3508
= 8355 2312
imp 8354 8356
imp 2298 8357
all 8358
+ 4013 3102
= 8360 8
+ 4066 3516
= 8362 586
imp 8361 8363
imp 2317 8364
all 8365
all 8366
+ 8327 114
= 8368 8
+ 51 8327
+ 8370 1527
= 8371 586
imp 8369 8372
imp 2317 8373
all 8374
all 8375
all 8376
spec 2345 3974 2346
spec 8377 3071 8378
spec 8367 1 8379
spec 8359 3974 8380
spec 8352 8 8381
mp 2298 8382 2352
+ 3973 2424
= 8384 3973
+ 3983 2437
= 8386 3983
+ 4094 3187
= 8388 4094
imp 8387 8389
imp 2298 8390
+ 3997 2454
= 8392 8
+ 4102 3194
= 8394 2312
imp 8393 8395
imp 2298 8396
all 8397
+ 4012 2472
= 8399 8
+ 4111 3202
= 8401 586
imp 8400 8402
imp 2317 8403
all 8404
all 8405
+ 8326 114
= 8407 8
+ 51 8326
+ 8409 1527
= 8410 586
imp 8408 8411
imp 2317 8412
all 8413
all 8414
all 8415
spec 2345 3973 2346
spec 8416 2424 8417
spec 8406 1 8418
spec 8398 3973 8419
spec 8391 20 8420
mp 2298 8421 2352
+ 2790 2423
= 8423 2790
+ 2802 2436
= 8425 2802
+ 4139 2595
= 8427 4139
imp 8426 8428
imp 2298 8429
+ 2818 2453
= 8431 8
+ 4147 2602
= 8433 2312
imp 8432 8434
imp 2298 8435
all 8436
+ 2835 2471
= 8438 8
+ 4156 2610
= 8440 586
imp 8439 8441
imp 2317 8442
all 8443
all 8444
+ 8325 114
= 8446 8
+ 51 8325
+ 8448 1527
= 8449 586
imp 8447 8450
imp 2317 8451
all 8452
all 8453
all 8454
spec 2345 2790 2346
spec 8455 2423 8456
spec 8445 1 8457
spec 8437 2790 8458
spec 8430 114 8459
mp 2298 8460 2352
+ 3005 2626
= 8462 3005
imp 3596 8463
imp 1429 8464
+ 3011 2633
= 8466 1484
imp 3602 8467
imp 1429 8468
all 8469
+ 3018 2641
= 8471 586
imp 3609 8472
imp 1489 8473
all 8474
all 8475
+ 58 3117
+ 8477 1527
= 8478 586
imp 3288 8479
imp 1489 8480
all 8481
all 8482
all 8483
spec 1543 2422 1556
spec 8484 2422 8485
spec 8476 54 8486
spec 8470 2422 8487
spec 8465 129 8488
mp 1429 8489 1562
mp 3594 8490 3698
mp 8424 8461 8491
mp 8385 8422 8492
mp 8346 8383 8493
mp 8303 8344 8494
= 280 4298
+ 4298 0
= 1291 8497
imp 106 8498
imp 8496 8499
= 1192 11
imp 545 8501
imp 8276 8502
all 8503
all 8504
spec 706 129 1043
spec 8505 0 8506
spec 4229 3976 8507
spec 8500 3445 8508
mp 4210 8509 4376
mp 3705 8510 3837
subst 7211 8301 6923 8495 8511
mp 7207 8300 8512
subst 6917 6924 6556 7206 8513
mp 6893 6916 8514
+ 1385 3970
+ 51 8516
+ 8517 4440
+ 8516 4439
= 8519 6559
+ 1403 3981
+ 8521 4454
= 8522 6571
+ 51 8521
+ 8524 4462
= 8525 6575
imp 8523 8526
imp 2298 8527
+ 1388 3995
+ 8529 4472
= 8530 8
+ 51 8529
+ 8532 4480
= 8533 2312
imp 8531 8534
imp 2298 8535
all 8536
+ 1389 4010
+ 8538 4491
= 8539 8
+ 51 8538
+ 8541 4499
= 8542 586
imp 8540 8543
imp 2317 8544
all 8545
all 8546
+ 1390 4026
+ 8548 114
= 8549 8
+ 51 8548
+ 8551 1527
= 8552 586
imp 8550 8553
imp 2317 8554
all 8555
all 8556
all 8557
spec 2345 8516 2346
spec 8558 4439 8559
spec 8547 1 8560
spec 8537 6559 8561
spec 8528 0 8562
mp 2298 8563 2352
+ 3970 4438
= 8565 6558
+ 3981 4453
= 8567 6570
+ 58 3981
+ 8569 4534
= 8570 6642
imp 8568 8571
imp 1429 8572
+ 3995 4471
= 8574 8
+ 58 3995
+ 8576 4542
= 8577 1484
imp 8575 8578
imp 1429 8579
all 8580
+ 4010 4490
= 8582 8
+ 58 4010
+ 8584 4551
= 8585 586
imp 8583 8586
imp 1489 8587
all 8588
all 8589
+ 58 4026
+ 8591 1527
= 8592 586
imp 4074 8593
imp 1489 8594
all 8595
all 8596
all 8597
spec 1543 3970 1556
spec 8598 4438 8599
spec 8590 54 8600
spec 8581 6558 8601
spec 8573 8 8602
mp 1429 8603 1562
+ 3969 4437
= 8605 6557
+ 3980 4452
= 8607 6569
+ 4093 4579
= 8609 6687
imp 8608 8610
imp 2298 8611
+ 3994 4470
= 8613 8
+ 4101 4587
= 8615 2312
imp 8614 8616
imp 2298 8617
all 8618
+ 4009 4489
= 8620 8
+ 4110 4596
= 8622 586
imp 8621 8623
imp 2317 8624
all 8625
all 8626
spec 4127 4437 4128
spec 8627 1 8628
spec 8619 6557 8629
spec 8612 20 8630
mp 2298 8631 2352
+ 2423 4436
= 8633 4436
+ 2436 4451
= 8635 4451
+ 4138 4624
= 8637 6732
imp 8636 8638
imp 1429 8639
+ 2453 4469
= 8641 8
+ 4146 4632
= 8643 1484
imp 8642 8644
imp 1429 8645
all 8646
+ 2471 4488
= 8648 8
+ 4155 4641
= 8650 586
imp 8649 8651
imp 1489 8652
all 8653
all 8654
spec 4170 4436 4171
spec 8655 54 8656
spec 8647 4436 8657
spec 8640 114 8658
mp 1429 8659 1562
+ 2422 4435
= 8661 4435
+ 2435 4450
= 8663 4450
+ 2626 4669
= 8665 4669
imp 8664 8666
imp 2298 8667
+ 2452 4468
= 8669 8
+ 2633 4677
= 8671 2312
imp 8670 8672
imp 2298 8673
all 8674
+ 2470 4487
= 8676 8
+ 2641 4686
= 8678 586
imp 8677 8679
imp 2317 8680
all 8681
all 8682
spec 3296 4435 3297
spec 8683 1 8684
spec 8675 4435 8685
spec 8668 129 8686
mp 2298 8687 2352
+ 2421 1970
= 8689 1970
+ 2434 1987
= 8691 1987
+ 2657 4714
= 8693 4714
imp 8692 8694
imp 2298 8695
+ 2451 2008
= 8697 8
+ 2664 4722
= 8699 2312
imp 8698 8700
imp 2298 8701
all 8702
+ 2469 2030
= 8704 8
+ 2672 4731
= 8706 586
imp 8705 8707
imp 2317 8708
all 8709
all 8710
spec 3335 1970 3336
spec 8711 1 8712
spec 8703 1970 8713
spec 8696 280 8714
mp 2298 8715 2352
+ 2420 1969
= 8717 1969
+ 2433 1986
= 8719 1986
+ 2696 2302
= 8721 2302
imp 8720 8722
imp 2298 8723
+ 2450 2007
= 8725 8
+ 2703 2310
= 8727 2312
imp 8726 8728
imp 2298 8729
all 8730
+ 2468 2029
= 8732 8
+ 2711 2321
= 8734 586
imp 8733 8735
imp 2317 8736
all 8737
all 8738
spec 3374 1969 3375
spec 8739 1 8740
spec 8731 1969 8741
spec 8724 673 8742
mp 2298 8743 2352
+ 2723 2354
= 8745 2354
imp 2298 8746
imp 1821 8747
= 8745 1484
imp 3681 8749
imp 1821 8750
all 8751
= 8745 586
imp 3681 8753
imp 1840 8754
all 8755
all 8756
+ 2723 1648
= 8758 586
imp 3396 8759
imp 1840 8760
all 8761
all 8762
all 8763
spec 1869 1 1882
spec 8764 1 8765
spec 8757 54 8766
spec 8752 1 8767
spec 8748 786 8768
mp 1821 8769 1888
mp 2298 8770 2352
mp 8718 8744 8771
mp 8690 8716 8772
mp 8662 8688 8773
mp 8634 8660 8774
mp 8606 8632 8775
mp 8566 8604 8776
mp 8520 8564 8777
= 373 8517
+ 620 8521
= 279 8780
+ 8780 0
= 1239 8782
imp 8277 8783
imp 8781 8784
= 1249 8
= 738 0
= 1250 11
imp 8787 8788
imp 8786 8789
all 8790
= 778 8
+ 778 20
= 8793 11
imp 545 8794
imp 8792 8795
all 8796
all 8797
spec 706 373 1043
spec 8798 786 8799
spec 8791 8517 8800
spec 8785 4440 8801
= 279 0
+ 3446 3972
+ 3072 3971
= 8805 8516
+ 3080 3982
= 8807 8521
+ 3454 3988
= 8809 8524
imp 8808 8810
imp 2298 8811
+ 3091 3996
= 8813 8
+ 3463 4002
= 8815 2312
imp 8814 8816
imp 2298 8817
all 8818
+ 3103 4011
= 8820 8
+ 3473 4017
= 8822 586
imp 8821 8823
imp 2317 8824
all 8825
all 8826
+ 51 3121
+ 8828 1527
= 8829 586
imp 3123 8830
imp 2317 8831
all 8832
all 8833
all 8834
spec 2345 3072 2346
spec 8835 3971 8836
spec 8827 1 8837
spec 8819 8516 8838
spec 8812 0 8839
mp 2298 8840 2352
+ 3071 3970
= 8842 3970
+ 3079 3981
= 8844 3981
+ 3142 4048
= 8846 8569
imp 8845 8847
imp 1429 8848
+ 3090 3995
= 8850 8
+ 3150 4056
= 8852 1484
imp 8851 8853
imp 1429 8854
all 8855
+ 3102 4010
= 8857 8
+ 3159 4065
= 8859 586
imp 8858 8860
imp 1489 8861
all 8862
all 8863
spec 3176 3970 3177
spec 8864 54 8865
spec 8856 3970 8866
spec 8849 8 8867
mp 1429 8868 1562
+ 2424 3969
= 8870 3969
+ 2437 3980
= 8872 3980
+ 3187 4093
= 8874 4093
imp 8873 8875
imp 2298 8876
+ 2454 3994
= 8878 8
+ 3194 4101
= 8880 2312
imp 8879 8881
imp 2298 8882
all 8883
+ 2472 4009
= 8885 8
+ 3202 4110
= 8887 586
imp 8886 8888
imp 2317 8889
all 8890
all 8891
spec 3218 3969 3219
spec 8892 1 8893
spec 8884 3969 8894
spec 8877 20 8895
mp 2298 8896 2352
+ 2595 4138
= 8898 4138
imp 3568 8899
imp 1821 8900
+ 2602 4146
= 8902 1484
imp 3574 8903
imp 1821 8904
all 8905
+ 2610 4155
= 8907 586
imp 3581 8908
imp 1840 8909
all 8910
all 8911
+ 3250 1648
= 8913 586
imp 3249 8914
imp 1840 8915
all 8916
all 8917
all 8918
spec 1869 2423 1882
spec 8919 2423 8920
spec 8912 54 8921
spec 8906 2423 8922
spec 8901 114 8923
mp 1821 8924 1888
mp 3566 8925 3699
mp 8871 8897 8926
mp 8843 8869 8927
mp 8806 8841 8928
= 20 3839
+ 3839 0
= 279 8931
imp 2768 8932
imp 8930 8933
= 1249 11
imp 4214 8935
imp 544 8936
all 8937
= 135 11
imp 545 8939
imp 7660 8940
all 8941
all 8942
spec 706 8 1043
spec 8943 114 8944
spec 8938 3446 8945
spec 8934 3972 8946
mp 3704 8947 3875
mp 4211 8948 4296
subst 8803 8804 8517 8929 8949
mp 8779 8802 8950
mp 4829 8951 4964
subst 1260 8518 6560 8778 8952
mp 6892 8515 8953
subst 6537 6561 6235 6891 8954
mp 6536 6550 8955
subst 6228 6236 1400 6535 8956
spec 708 1303 1043
subst 6225 6226 1400 8957 8958
mp 6200 6224 8959
= 1 3444
= 1 3880
imp 6203 8962
spec 714 1 3883
spec 8963 3444 8964
= 1 3071
= 1 711
imp 6203 8967
spec 3892 1 3893
spec 8968 3071 8969
= 1 2424
= 1 3889
imp 6203 8972
spec 3902 1 3903
spec 8973 2424 8974
= 1 2423
= 1 3899
imp 6203 8977
spec 3912 1 3913
spec 8978 2423 8979
= 1 2422
= 1 3909
imp 6203 8982
spec 3922 1 3923
spec 8983 2422 8984
= 1 2421
= 1 3919
imp 6203 8987
spec 3932 1 3933
spec 8988 2421 8989
= 1 2420
= 1 3929
imp 6203 8992
spec 3942 1 3943
spec 8993 2420 8994
= 1 1
= 1 3939
imp 6203 8997
spec 3952 1 3953
spec 8998 1 8999
refl 1
law 9001
mp 8996 9000 9002
mp 8991 8995 9003
mp 8986 8990 9004
mp 8981 8985 9005
mp 8976 8980 9006
mp 8971 8975 9007
mp 8966 8970 9008
mp 8961 8965 9009
mp 6199 8960 9010
subst 1384 5821 1400 6198 9011
subst 1384 1400 1375 5819 9012
mp 1381 1382 9013
intro 9014
mp 1321 1379 9015
+ 1311 0
= 9017 1292
imp 9018 86
all 9019
imp 9020 86
+ 1334 0
= 9022 1326
imp 9023 86
all 9024
imp 9025 86
+ 1326 8
= 1340 9027
imp 9028 86
all 9029
imp 9030 86
imp 1278 9031
imp 9026 9032
+ 1949 0
= 9034 1355
imp 9035 86
all 9036
imp 9037 86
+ 1951 0
+ 1355 8
= 9039 9040
imp 9041 86
all 9042
imp 9043 86
imp 110 9044
imp 9038 9045
all 9046
+ 1307 54
+ 9048 1323
+ 9049 673
+ 840 738
+ 9050 9051
+ 9052 0
= 9053 114
imp 9054 86
all 9055
imp 9056 86
+ 9052 20
+ 9058 0
= 9059 137
imp 9060 86
all 9061
imp 9062 86
imp 110 9063
imp 9057 9064
all 9065
all 9066
spec 146 1373 1043
spec 9067 1302 9068
spec 9047 1374 9069
spec 9033 1224 9070
+ 1310 0
= 9072 1291
imp 9073 86
all 9074
imp 9075 86
+ 1309 0
= 9077 1290
imp 9078 86
all 9079
imp 9080 86
+ 1332 0
= 9082 1325
imp 9083 86
all 9084
imp 9085 86
+ 1333 0
= 9087 8
imp 9088 86
all 9089
imp 9090 86
+ 1325 8
= 9022 9092
imp 9093 86
all 9094
imp 9095 86
imp 9091 9096
imp 9086 9097
+ 1947 0
= 9099 1354
imp 9100 86
all 9101
imp 9102 86
+ 2406 0
+ 1354 8
= 9104 9105
imp 9106 86
all 9107
imp 9108 86
imp 110 9109
imp 9103 9110
all 9111
+ 9050 0
= 9113 114
imp 9114 86
all 9115
imp 9116 86
+ 9050 20
+ 9118 0
= 9119 137
imp 9120 86
all 9121
imp 9122 86
imp 110 9123
imp 9117 9124
all 9125
all 9126
spec 146 1372 1043
spec 9127 1301 9128
spec 9112 1222 9129
spec 9098 130 9130
= 115 1289
imp 9132 86
all 9133
imp 9134 86
+ 1308 0
= 9136 1287
imp 9137 86
all 9138
imp 9139 86
+ 1331 0
= 9141 1322
imp 9142 86
all 9143
imp 9144 86
= 130 8
imp 9146 86
all 9147
imp 9148 86
+ 1322 8
= 9082 9150
imp 9151 86
all 9152
imp 9153 86
imp 9149 9154
imp 9145 9155
+ 1946 0
= 9157 1351
imp 9158 86
all 9159
imp 9160 86
+ 2774 0
+ 1351 8
= 9162 9163
imp 9164 86
all 9165
imp 9166 86
imp 110 9167
imp 9161 9168
all 9169
+ 9049 0
= 9171 114
imp 9172 86
all 9173
imp 9174 86
+ 9049 20
+ 9176 0
= 9177 137
imp 9178 86
all 9179
imp 9180 86
imp 110 9181
imp 9175 9182
all 9183
all 9184
spec 146 1371 1043
spec 9185 1300 9186
spec 9170 20 9187
spec 9156 1204 9188
+ 1307 0
= 9190 114
imp 9191 86
all 9192
imp 9193 86
+ 1306 0
= 9195 114
imp 9196 86
all 9197
imp 9198 86
+ 1330 0
= 9200 129
imp 9201 86
all 9202
imp 9203 86
+ 1203 0
= 9205 8
imp 9206 86
all 9207
imp 9208 86
+ 129 8
= 9141 9210
imp 9211 86
all 9212
imp 9213 86
imp 9209 9214
imp 9204 9215
+ 1945 0
= 9217 280
imp 9218 86
all 9219
imp 9220 86
+ 3060 0
= 9222 1291
imp 9223 86
all 9224
imp 9225 86
imp 110 9226
imp 9221 9227
all 9228
+ 9048 0
= 9230 114
imp 9231 86
all 9232
imp 9233 86
+ 9048 20
+ 9235 0
= 9236 137
imp 9237 86
all 9238
imp 9239 86
imp 110 9240
imp 9234 9241
all 9242
all 9243
spec 146 1113 1043
spec 9244 20 9245
spec 9229 1168 9246
spec 9216 20 9247
= 9200 8
imp 9249 86
all 9250
imp 9251 86
imp 3070 9252
spec 112 1113 1043
spec 9253 20 9254
mp 1131 9255 1043
mp 9199 9248 9256
imp 3048 9209
spec 112 1168 1043
spec 9258 20 9259
mp 1169 9260 1043
mp 9194 9257 9261
mp 9140 9189 9262
= 20 1204
imp 2762 9149
spec 112 20 1043
spec 9265 1204 9266
= 0 1289
refl 1204
law 9269
subst 9268 1204 20 1043 9270
mp 9264 9267 9271
mp 9135 9263 9272
mp 9081 9131 9273
imp 2394 9091
spec 112 1222 1043
spec 9275 130 9276
mp 1223 9277 1043
mp 9076 9274 9278
mp 9021 9071 9279
mp 1270 9280 1043
mp 1317 9016 9281
mp 1299 1304 9282
intro 9283
mp 1271 1286 9284
mp 1248 1264 9285
s 1239
+ 9287 0
= 9288 1237
imp 9289 86
all 9290
imp 9291 86
imp 9292 86
s 1250
+ 9294 0
= 9295 8
imp 9296 86
all 9297
imp 9298 86
imp 9299 86
imp 9300 1259
spec 699 1224 1043
spec 9301 1176 9302
+ 1311 1237
s 9304
+ 9305 0
= 9306 9304
imp 9307 86
all 9308
imp 9309 86
+ 1373 1176
spec 183 9311 1043
+ 1292 9287
+ 9313 0
= 9314 9304
imp 9315 86
all 9316
imp 9317 86
= 9306 9313
imp 9319 86
all 9320
imp 9321 86
+ 1334 1272
s 9323
+ 9324 0
+ 1326 9294
= 9325 9326
imp 9327 86
all 9328
imp 9329 86
+ 9326 0
= 9331 8
imp 9332 86
all 9333
imp 9334 86
= 9325 8
imp 9336 86
all 9337
imp 9338 86
imp 9335 9339
imp 9330 9340
+ 738 280
+ 1949 9342
s 9343
+ 9344 0
= 9345 20
imp 9346 86
all 9347
imp 9348 86
= 9345 8
imp 9350 86
all 9351
imp 9352 86
imp 110 9353
imp 9349 9354
all 9355
s 1224
+ 1302 9357
s 9311
spec 127 9359 1043
spec 9356 9358 9360
spec 9341 9311 9361
+ 9359 1
= 9363 9358
spec 9320 1 1043
+ 9305 1
= 9366 0
= 0 9313
= 9313 0
+ 1415 1406
+ 1414 9370
+ 1388 9371
+ 710 9372
+ 1385 9373
+ 51 9374
+ 6556 9375
+ 6555 9374
= 9377 1399
+ 1404 1432
+ 1415 9379
+ 1389 9380
+ 1413 9381
+ 1403 9382
+ 6568 9383
= 9384 1454
+ 51 9383
+ 6574 9386
= 9387 1459
imp 9385 9388
imp 1429 9389
+ 1416 1465
+ 1404 9391
+ 1390 9392
+ 1414 9393
+ 1388 9394
+ 6584 9395
= 9396 8
+ 51 9395
+ 6590 9398
= 9399 1484
imp 9397 9400
imp 1429 9401
all 9402
+ 1438 1492
+ 1416 9404
+ 1391 9405
+ 1415 9406
+ 1389 9407
+ 6601 9408
= 9409 8
+ 51 9408
+ 6607 9411
= 9412 586
imp 9410 9413
imp 1489 9414
all 9415
all 9416
spec 6630 9374 6631
spec 9417 54 9418
spec 9403 1399 9419
spec 9390 0 9420
mp 1429 9421 1562
+ 6554 9373
= 9423 1398
+ 6567 9382
= 9425 1453
+ 58 9382
+ 6641 9427
= 9428 1571
imp 9426 9429
imp 1821 9430
+ 6583 9394
= 9432 8
+ 58 9394
+ 6649 9434
= 9435 1484
imp 9433 9436
imp 1821 9437
all 9438
+ 6600 9407
= 9440 8
+ 58 9407
+ 6658 9442
= 9443 586
imp 9441 9444
imp 1840 9445
all 9446
all 9447
spec 6675 9373 6676
spec 9448 54 9449
spec 9439 1398 9450
spec 9431 8 9451
mp 1821 9452 1888
+ 6553 9372
= 9454 1397
+ 6566 9381
= 9456 1452
+ 51 9381
+ 6686 9458
= 9459 1620
imp 9457 9460
imp 5934 9461
+ 6582 9393
= 9463 8
+ 51 9393
+ 6694 9465
= 9466 1629
imp 9464 9467
imp 5934 9468
all 9469
+ 6599 9406
= 9471 8
+ 51 9406
+ 6703 9473
= 9474 586
imp 9472 9475
imp 5949 9476
all 9477
all 9478
spec 6720 9372 6721
spec 9479 1386 9480
spec 9470 1397 9481
spec 9462 20 9482
mp 5934 9483 5996
+ 6552 9371
= 9485 1396
+ 6565 9380
= 9487 1451
+ 58 9380
+ 6731 9489
= 9490 1687
imp 9488 9491
imp 1821 9492
+ 6581 9392
= 9494 8
+ 58 9392
+ 6739 9496
= 9497 1484
imp 9495 9498
imp 1821 9499
all 9500
+ 6598 9405
= 9502 8
+ 58 9405
+ 6748 9504
= 9505 586
imp 9503 9506
imp 1840 9507
all 9508
all 9509
spec 6765 9371 6766
spec 9510 54 9511
spec 9501 1396 9512
spec 9493 114 9513
mp 1821 9514 1888
+ 6551 9370
= 9516 1395
+ 6564 9379
= 9518 1450
+ 51 9379
+ 6776 9520
= 9521 1733
imp 9519 9522
imp 1429 9523
+ 6580 9391
= 9525 8
+ 51 9391
+ 6783 9527
= 9528 1484
imp 9526 9529
imp 1429 9530
all 9531
+ 6597 9404
= 9533 8
+ 51 9404
+ 6791 9535
= 9536 586
imp 9534 9537
imp 1489 9538
all 9539
all 9540
spec 6807 9370 6808
spec 9541 54 9542
spec 9532 1395 9543
spec 9524 129 9544
mp 1429 9545 1562
+ 1418 1406
= 9547 1394
+ 1440 1432
= 9549 1449
+ 51 1432
+ 6818 9551
= 9552 1779
imp 9550 9553
imp 1429 9554
+ 1473 1465
= 9556 8
+ 51 1465
+ 6825 9558
= 9559 1484
imp 9557 9560
imp 1429 9561
all 9562
+ 1500 1492
= 9564 8
+ 51 1492
+ 6833 9566
= 9567 586
imp 9565 9568
imp 1489 9569
all 9570
all 9571
spec 6849 1406 6850
spec 9572 54 9573
spec 9563 1394 9574
spec 9555 280 9575
mp 1429 9576 1562
+ 1825 1824
= 9578 1827
imp 6482 9579
imp 1429 9580
+ 1834 1833
= 9582 1484
imp 6489 9583
imp 1429 9584
all 9585
+ 1844 1843
= 9587 586
imp 6497 9588
imp 1489 9589
all 9590
all 9591
spec 6878 1405 6879
spec 9592 54 9593
spec 9586 1393 9594
spec 9581 673 9595
mp 1429 9596 1562
mp 6480 9597 6528
mp 9548 9577 9598
mp 9517 9546 9599
mp 9486 9515 9600
mp 9455 9484 9601
mp 9424 9453 9602
mp 9378 9422 9603
= 9357 9375
= 9287 0
= 9313 6896
imp 9606 9607
imp 6895 9608
= 9294 0
= 9326 11
imp 9610 9611
imp 6900 9612
all 9613
spec 6912 9357 6913
spec 9614 6556 9615
spec 9609 9375 9616
mp 6893 9617 8514
+ 54 1224
+ 54 1239
= 9620 0
+ 3075 6560
+ 3074 6559
= 9623 9374
+ 3081 6571
= 9625 9383
+ 3085 6575
= 9627 9386
imp 9626 9628
imp 2298 9629
+ 3092 6587
= 9631 8
+ 3096 6591
= 9633 2312
imp 9632 9634
imp 2298 9635
all 9636
+ 3104 6604
= 9638 8
+ 3108 6608
= 9640 586
imp 9639 9641
imp 2317 9642
all 9643
all 9644
spec 5127 6559 5128
spec 9645 1 9646
spec 9637 9374 9647
spec 9630 0 9648
mp 2298 9649 2352
+ 2787 6558
= 9651 9373
+ 2800 6570
= 9653 9382
+ 3143 6642
= 9655 9427
imp 9654 9656
imp 1821 9657
+ 2816 6586
= 9659 8
+ 3151 6650
= 9661 1484
imp 9660 9662
imp 1821 9663
all 9664
+ 2833 6603
= 9666 8
+ 3160 6659
= 9668 586
imp 9667 9669
imp 1840 9670
all 9671
all 9672
spec 6326 6558 6327
spec 9673 54 9674
spec 9665 9373 9675
spec 9658 8 9676
mp 1821 9677 1888
+ 2786 6557
= 9679 9372
+ 2799 6569
= 9681 9381
+ 2918 6687
= 9683 9458
imp 9682 9684
imp 2298 9685
+ 2815 6585
= 9687 8
+ 2926 6695
= 9689 2312
imp 9688 9690
imp 2298 9691
all 9692
+ 2832 6602
= 9694 8
+ 2935 6704
= 9696 586
imp 9695 9697
imp 2317 9698
all 9699
all 9700
spec 2952 6557 2953
spec 9701 1 9702
spec 9693 9372 9703
spec 9686 20 9704
mp 2298 9705 2352
+ 2785 4436
= 9707 9371
+ 2798 4451
= 9709 9380
+ 2963 6732
= 9711 9489
imp 9710 9712
imp 1821 9713
+ 2814 4469
= 9715 8
+ 2971 6740
= 9717 1484
imp 9716 9718
imp 1821 9719
all 9720
+ 2831 4488
= 9722 8
+ 2980 6749
= 9724 586
imp 9723 9725
imp 1840 9726
all 9727
all 9728
spec 2997 4436 2998
spec 9729 54 9730
spec 9721 9371 9731
spec 9714 114 9732
mp 1821 9733 1888
+ 1963 4435
= 9735 9370
+ 1981 4450
= 9737 9379
+ 3004 4669
= 9739 9520
imp 9738 9740
imp 2298 9741
+ 2002 4468
= 9743 8
+ 3010 4677
= 9745 2312
imp 9744 9746
imp 2298 9747
all 9748
+ 2024 4487
= 9750 8
+ 3017 4686
= 9752 586
imp 9751 9753
imp 2317 9754
all 9755
all 9756
spec 5284 4435 5285
spec 9757 1 9758
spec 9749 9370 9759
spec 9742 129 9760
mp 2298 9761 2352
+ 2254 4714
= 9763 9551
imp 2253 9764
imp 2298 9765
+ 2262 4722
= 9767 2312
imp 2261 9768
imp 2298 9769
all 9770
+ 2271 4731
= 9772 586
imp 2270 9773
imp 2317 9774
all 9775
all 9776
spec 2685 1970 2686
spec 9777 1 9778
spec 9771 1406 9779
spec 9766 280 9780
mp 2298 9781 2352
mp 2251 9782 2383
mp 9736 9762 9783
mp 9708 9734 9784
mp 9680 9706 9785
mp 9652 9678 9786
mp 9624 9650 9787
= 9620 5364
imp 1260 9789
imp 5362 9790
+ 54 1250
= 9792 11
imp 6901 9793
imp 5368 9794
all 9795
spec 5380 1224 5381
spec 9796 3075 9797
spec 9791 6560 9798
mp 3418 9799 3965
mp 6892 9800 8953
subst 9621 9622 9375 9788 9801
spec 708 1224 1043
subst 9606 9619 9375 9802 9803
mp 9605 9618 9804
subst 9369 9376 1400 9604 9805
refl 9358
law 9807
subst 9368 9358 1400 9806 9808
= 9359 1400
= 9305 6201
= 9366 6204
imp 6203 9812
imp 9811 9813
= 9324 8
+ 9324 1
= 9816 11
imp 6203 9817
imp 9815 9818
all 9819
= 9344 8
+ 9344 20
= 9822 11
imp 545 9823
imp 9821 9824
all 9825
all 9826
spec 706 9359 1043
spec 9827 1 9828
spec 9820 1400 9829
spec 9814 5820 9830
= 9305 0
+ 54 9311
+ 54 9304
= 9834 0
= 9311 6235
= 9304 0
= 9834 5364
imp 9837 9838
imp 5362 9839
= 9323 0
+ 54 9323
= 9842 11
imp 9841 9843
imp 5368 9844
all 9845
spec 5380 9311 5381
spec 9846 3075 9847
spec 9840 6235 9848
mp 3418 9849 3965
+ 1412 5071
+ 1411 5070
= 9852 6234
+ 1437 5080
= 9854 6244
+ 1456 5083
= 9856 6247
imp 9855 9857
imp 1429 9858
+ 1470 5093
= 9860 8
+ 1481 5096
= 9862 1484
imp 9861 9863
imp 1429 9864
all 9865
+ 1497 5107
= 9867 8
+ 1508 5110
= 9869 586
imp 9868 9870
imp 1489 9871
all 9872
all 9873
spec 1534 5070 1557
spec 9874 54 9875
spec 9866 6234 9876
spec 9859 0 9877
mp 1429 9878 1562
+ 1410 5069
= 9880 6233
+ 1436 5079
= 9882 6243
+ 1568 5138
= 9884 6298
imp 9883 9885
imp 1429 9886
+ 1469 5092
= 9888 8
+ 1577 5145
= 9890 1484
imp 9889 9891
imp 1429 9892
all 9893
+ 1496 5106
= 9895 8
+ 1586 5153
= 9897 586
imp 9896 9898
imp 1489 9899
all 9900
all 9901
spec 1603 5069 1604
spec 9902 54 9903
spec 9894 6233 9904
spec 9887 8 9905
mp 1429 9906 1562
+ 1409 5068
= 9908 6232
+ 1435 5078
= 9910 6242
+ 1616 5178
= 9912 6339
imp 9911 9913
imp 1613 9914
+ 1468 5091
= 9916 8
+ 1626 5185
= 9918 1629
imp 9917 9919
imp 1613 9920
all 9921
+ 1495 5105
= 9923 8
+ 1637 5193
= 9925 586
imp 9924 9926
imp 1634 9927
all 9928
all 9929
spec 1655 5068 1665
spec 9930 1386 9931
spec 9922 6232 9932
spec 9915 20 9933
mp 1613 9934 1678
+ 1408 5067
= 9936 6231
+ 1434 5077
= 9938 6241
+ 1684 5217
= 9940 6390
imp 9939 9941
imp 1429 9942
+ 1467 5090
= 9944 8
+ 1693 5224
= 9946 1484
imp 9945 9947
imp 1429 9948
all 9949
+ 1494 5104
= 9951 8
+ 1702 5232
= 9953 586
imp 9952 9954
imp 1489 9955
all 9956
all 9957
spec 1719 5067 1720
spec 9958 54 9959
spec 9950 6231 9960
spec 9943 114 9961
mp 1429 9962 1562
+ 1407 5066
= 9964 6230
+ 1433 5076
= 9966 6240
+ 1730 5256
= 9968 6421
imp 9967 9969
imp 1429 9970
+ 1466 5089
= 9972 8
+ 1739 5263
= 9974 1484
imp 9973 9975
imp 1429 9976
all 9977
+ 1493 5103
= 9979 8
+ 1748 5271
= 9981 586
imp 9980 9982
imp 1489 9983
all 9984
all 9985
spec 1765 5066 1766
spec 9986 54 9987
spec 9978 6230 9988
spec 9971 129 9989
mp 1429 9990 1562
+ 1406 5065
= 9992 6229
+ 1432 5075
= 9994 6239
+ 1776 5295
= 9996 6452
imp 9995 9997
imp 1429 9998
+ 1465 5088
= 10000 8
+ 1785 5302
= 10002 1484
imp 10001 10003
imp 1429 10004
all 10005
+ 1492 5102
= 10007 8
+ 1794 5310
= 10009 586
imp 10008 10010
imp 1489 10011
all 10012
all 10013
spec 1811 5065 1812
spec 10014 54 10015
spec 10006 6229 10016
spec 9999 280 10017
mp 1429 10018 1562
+ 1405 2420
= 10020 1405
+ 1431 2433
= 10022 1431
+ 1824 5322
= 10024 6483
imp 10023 10025
imp 1821 10026
+ 1464 2450
= 10028 8
+ 1833 5327
= 10030 1484
imp 10029 10031
imp 1821 10032
all 10033
+ 1491 2468
= 10035 8
+ 1843 5333
= 10037 586
imp 10036 10038
imp 1840 10039
all 10040
all 10041
spec 1860 2420 1883
spec 10042 54 10043
spec 10034 1405 10044
spec 10027 673 10045
mp 1821 10046 1888
+ 1890 2723
= 10048 1890
imp 1429 10049
imp 1429 10050
= 10048 1484
imp 2359 10052
imp 1429 10053
all 10054
= 10048 586
imp 2359 10056
imp 1489 10057
all 10058
all 10059
spec 1915 1 1916
spec 10060 54 10061
spec 10055 54 10062
spec 10051 786 10063
mp 1429 10064 1562
mp 1429 10065 1562
mp 10021 10047 10066
mp 9993 10019 10067
mp 9965 9991 10068
mp 9937 9963 10069
mp 9909 9935 10070
mp 9881 9907 10071
mp 9853 9879 10072
= 9304 1935
imp 5363 10074
imp 1933 10075
= 9323 11
imp 5369 10077
imp 1939 10078
all 10079
spec 1956 1176 1957
spec 10080 1412 10081
spec 10076 5071 10082
mp 1931 10083 5060
mp 5360 10084 5810
subst 9837 9851 6235 10073 10085
mp 9836 9850 10086
subst 9835 6236 1400 6535 10087
spec 708 9311 1043
subst 9832 9833 1400 10088 10089
mp 9810 9831 10090
mp 6199 10091 9010
subst 9367 5821 1400 6198 10092
subst 9367 1400 9358 9809 10093
mp 9364 9365 10094
intro 10095
mp 9322 9362 10096
+ 1292 0
= 10098 1311
imp 10099 86
all 10100
imp 10101 86
+ 1326 0
= 10103 1334
imp 10104 86
all 10105
imp 10106 86
+ 1334 8
= 9331 10108
imp 10109 86
all 10110
imp 10111 86
imp 9299 10112
imp 10107 10113
+ 1355 0
= 10115 1949
imp 10116 86
all 10117
imp 10118 86
+ 6907 0
+ 1949 8
= 10120 10121
imp 10122 86
all 10123
imp 10124 86
imp 110 10125
imp 10119 10126
all 10127
+ 673 673
+ 738 761
+ 10130 54
+ 10129 10131
+ 10132 1272
+ 10133 0
= 10134 114
imp 10135 86
all 10136
imp 10137 86
+ 10133 20
+ 10139 0
= 10140 137
imp 10141 86
all 10142
imp 10143 86
imp 110 10144
imp 10138 10145
all 10146
all 10147
spec 146 1302 1043
spec 10148 1373 10149
spec 10128 9357 10150
spec 10114 1176 10151
+ 1291 0
= 10153 1310
imp 10154 86
all 10155
imp 10156 86
+ 1290 0
= 10158 1309
imp 10159 86
all 10160
imp 10161 86
+ 1325 0
= 10163 1332
imp 10164 86
all 10165
imp 10166 86
+ 1176 0
= 10168 8
imp 10169 86
all 10170
imp 10171 86
+ 1332 8
= 10103 10173
imp 10174 86
all 10175
imp 10176 86
imp 10172 10177
imp 10167 10178
+ 1354 0
= 10180 1947
imp 10181 86
all 10182
imp 10183 86
+ 7223 0
+ 1947 8
= 10185 10186
imp 10187 86
all 10188
imp 10189 86
imp 110 10190
imp 10184 10191
all 10192
+ 10132 0
= 10194 114
imp 10195 86
all 10196
imp 10197 86
+ 10132 20
+ 10199 0
= 10200 137
imp 10201 86
all 10202
imp 10203 86
imp 110 10204
imp 10198 10205
all 10206
all 10207
spec 146 1301 1043
spec 10208 1372 10209
spec 10193 130 10210
spec 10179 1222 10211
+ 1289 0
= 10213 114
imp 10214 86
all 10215
imp 10216 86
+ 1287 0
= 10218 1308
imp 10219 86
all 10220
imp 10221 86
+ 1322 0
= 10223 1331
imp 10224 86
all 10225
imp 10226 86
+ 1324 0
= 10228 8
imp 10229 86
all 10230
imp 10231 86
+ 1331 8
= 10163 10233
imp 10234 86
all 10235
imp 10236 86
imp 10232 10237
imp 10227 10238
+ 1351 0
= 10240 1946
imp 10241 86
all 10242
imp 10243 86
+ 7531 0
+ 1946 8
= 10245 10246
imp 10247 86
all 10248
imp 10249 86
imp 110 10250
imp 10244 10251
all 10252
+ 10129 0
= 10254 114
imp 10255 86
all 10256
imp 10257 86
+ 10129 20
+ 10259 0
= 10260 137
imp 10261 86
all 10262
imp 10263 86
imp 110 10264
imp 10258 10265
all 10266
all 10267
spec 146 1300 1043
spec 10268 1371 10269
spec 10253 1204 10270
spec 10239 20 10271
= 115 1307
imp 10273 86
all 10274
imp 10275 86
= 115 1306
imp 10277 86
all 10278
imp 10279 86
= 130 1330
imp 10281 86
all 10282
imp 10283 86
+ 1330 8
= 10223 10285
imp 10286 86
all 10287
imp 10288 86
imp 9149 10289
imp 10284 10290
= 4324 1945
imp 10292 86
all 10293
imp 10294 86
+ 1159 0
+ 1945 8
= 10296 10297
imp 10298 86
all 10299
imp 10300 86
imp 110 10301
imp 10295 10302
all 10303
= 1105 114
imp 10305 86
all 10306
imp 10307 86
= 10168 137
imp 10309 86
all 10310
imp 10311 86
imp 110 10312
imp 10308 10313
all 10314
all 10315
spec 146 20 1043
spec 10316 1113 10317
spec 10304 20 10318
spec 10291 1168 10319
= 20 1113
spec 9265 1113 9266
= 0 1306
refl 1113
law 10324
subst 10323 1113 20 1043 10325
mp 10321 10322 10326
mp 10280 10320 10327
= 20 1168
spec 9265 1168 9266
= 0 1307
refl 1168
law 10332
subst 10331 1168 20 1043 10333
mp 10329 10330 10334
mp 10276 10328 10335
mp 10222 10272 10336
imp 7519 10232
spec 112 1204 1043
spec 10338 20 10339
mp 1205 10340 1043
mp 10217 10337 10341
mp 10162 10212 10342
= 130 1222
imp 7211 10172
spec 112 130 1043
spec 10345 1222 10346
= 0 1310
refl 1222
law 10349
subst 10348 1222 130 1043 10350
mp 10344 10347 10351
mp 10157 10343 10352
mp 10102 10152 10353
mp 9292 10354 1043
mp 9318 10097 10355
mp 9310 9312 10356
intro 10357
mp 9293 9303 10358
mp 1243 9286 10359
intro 10360
intro 10361
intro 10362
intro 10363
gen 10364
gen 10365
gen 10366
gen 10367
gen 10368
gen 10369
gen 10370
gen 10371
spec 1236 1057 10372
spec 1221 8 10373
spec 1202 20 10374
spec 1185 280 10375
spec 1167 673 10376
spec 1149 734 10377
spec 1130 129 10378
spec 1112 786 10379
mp 1096 10380 1043
mp 1093 10381 1043
mp 1092 10382 1043
mp 1090 10383 1043
mp 1060 1088 10384
mp 772 1056 10385
intro 10386
refl 8
law 10388
intro 10389
mp 737 1043 10390
mp 746 1043 1043
* 734 1
+ 10393 8
= 10394 8
spec 750 1 1043
* 738 1
+ 10397 20
= 10398 0
= 10398 45
mul0 734
law 10401
refl 10394
law 10403
subst 10400 10393 1 10402 10404
subst 10399 3842 8 3843 10405
mp 10395 10396 10406
intro 10407
mp 752 10392 10408
intro 10409
intro 10410
mp 756 10391 10411
intro 10412
mp 759 10387 10413
intro 10414
intro 10415
intro 10416
intro 10417
intro 10418
intro 10419
gen 10420
gen 10421
gen 10422
gen 10423
gen 10424
gen 10425
gen 10426
gen 10427
gen 10428
intro 10429
* 786 8
+ 10431 280
+ 674 129
+ 10432 10433
= 10434 0
* 717 0
+ 10436 719
* 1100 8
+ 10438 1134
= 10439 0
+ 73 719
+ 150 1134
+ 150 0
= 10442 10443
refl 10441
law 10445
subst 10444 719 8 1043 10446
+ 67 1134
= 10439 10448
refl 10437
law 10450
subst 10449 717 20 1043 10451
subst 10440 10441 586 10447 10452
* 0 280
* 0 673
+ 10455 1168
+ 10454 10456
= 0 10439
+ 10454 10455
+ 10459 1168
* 8 673
* 8 786
+ 10461 10462
+ 10463 0
+ 10462 0
+ 10461 10465
= 10464 10466
* 20 786
+ 10468 8
+ 10469 0
+ 10468 11
= 10470 10471
all 10472
spec 26 10454 1043
spec 10473 10455 10474
spec 10467 1168 10475
+ 10459 719
+ 10463 1134
= 10478 10464
= 4324 1097
spec 18 129 1043
spec 10480 114 10481
refl 10477
law 10483
subst 10479 719 1168 10482 10484
+ 0 1134
= 10439 10486
= 10438 0
* 1203 0
* 1288 8
= 10490 0
+ 284 676
+ 674 10431
= 10493 0
+ 10454 676
+ 10461 10431
+ 10461 0
= 10496 10497
* 786 0
* 0 786
= 10499 10500
spec 69 673 1043
spec 10501 0 10502
refl 10495
law 10504
subst 10498 676 10455 10503 10505
+ 0 10431
= 10493 10507
= 676 10455
spec 69 280 1043
spec 10509 0 10510
refl 10492
law 10512
subst 10508 284 10454 10511 10513
subst 10494 10495 10459 10506 10514
* 1288 0
+ 676 10499
= 10516 10517
+ 786 8
* 10519 0
+ 10499 62
= 10520 10521
all 10522
spec 83 280 1043
spec 10523 673 10524
spec 10518 0 10525
subst 10491 10492 10459 10515 10526
= 10438 67
+ 0 786
= 1121 10529
spec 18 673 1043
spec 10530 280 10531
refl 10436
law 10533
subst 10528 717 1203 10532 10534
subst 10488 10489 10459 10527 10535
subst 10487 10436 10459 10536 10451
subst 10440 10477 10460 10485 10537
subst 10440 10460 10457 10476 10538
subst 10458 10437 10457 10539 10451
+ 10455 129
+ 10454 114
+ 10541 10542
+ 10462 280
+ 10461 129
+ 10544 10545
= 10546 0
+ 10454 1168
+ 10455 10548
+ 10462 10497
= 10550 10466
* 20 734
+ 10552 11
+ 10552 0
+ 8 10554
= 10553 10555
all 10556
spec 37 10455 1043
spec 10557 10454 10558
spec 10551 1168 10559
+ 129 10542
+ 10455 10561
+ 280 10545
+ 10462 10563
= 10564 10465
= 10563 0
+ 10454 719
+ 10461 1134
= 10568 10497
refl 10567
law 10570
subst 10569 719 1168 10482 10571
+ 280 10497
+ 10461 4324
= 10573 10574
+ 673 11
+ 8 1105
= 10576 10577
all 10578
spec 37 129 1043
spec 10579 10454 10580
spec 10575 114 10581
subst 10566 10567 10548 10572 10582
refl 10562
law 10584
subst 10565 10561 10548 10583 10585
+ 10544 0
+ 10462 4324
= 10587 10588
+ 10552 8
+ 10590 0
= 10591 10553
all 10592
spec 26 10455 1043
spec 10593 129 10594
spec 10589 10542 10595
subst 10547 10562 10549 10586 10596
subst 10547 10549 10457 10560 10597
+ 10541 722
+ 10544 10433
= 10600 10587
+ 0 129
= 10433 10602
refl 722
law 10604
subst 10603 284 10454 10511 10605
refl 10599
law 10607
subst 10601 722 10542 10606 10608
+ 0 10433
= 10434 10610
= 10432 1097
refl 721
law 10613
subst 10612 676 10455 10503 10614
refl 723
law 10616
subst 10611 721 10541 10615 10617
subst 10435 10599 10543 10609 10618
subst 10435 10543 10457 10598 10619
subst 10435 10457 10437 10540 10620
subst 10435 10437 586 10453 10621
intro 10622
intro 10623
gen 10624
gen 10625
gen 10626
gen 10627
gen 10628
gen 10629
gen 10630
mp 733 10430 10631
intro 10632
+ 1413 8
= 0 10634
= 10634 0
spec 6 0 1043
= 10634 16
refl 711
law 10639
subst 10638 710 1 3809 10640
subst 10636 5 0 10637 10641
subst 10635 711 0 10642 10640
subst 545 0 711 10643 1043
intro 10644
gen 10645
gen 10646
gen 10647
mp 716 10633 10648
intro 10649
= 9 0
+ 0 54
spec 18 0 1043
spec 17 54 10653
+ 8 54
= 0 10655
= 10655 0
s 2
s 3848
= 10659 195
refl 10658
law 10661
subst 10660 2 0 3723 10662
addS 0 1
law 10664
subst 10657 10658 195 10663 10665
refl 10652
law 10667
subst 10656 10652 195 10666 10668
subst 10651 10652 218 10654 10669
gen 10670
mp 709 10650 10671
intro 10672
= 719 0
= 283 28
refl 1305
law 10676
subst 10675 20 0 1043 10677
+ 0 114
= 719 10679
refl 339
law 10681
subst 10680 114 8 1043 10682
subst 10674 1305 11 10678 10683
intro 10684
intro 10685
gen 10686
gen 10687
gen 10688
gen 10689
mp 707 10673 10690
intro 10691
imp 206 86
spec 371 0 1043
spec 370 8 10694
mp 10693 10695 1043
mp 188 1043 10696
intro 10697
dne 10698
intro 10699
gen 10700
gen 10701
mp 700 10692 10702
intro 10703
imp 637 86
+ 114 674
+ 20 676
= 10706 10707
imp 10708 86
all 10709
imp 10710 86
imp 10711 86
all 10712
imp 10713 86
+ 129 10431
+ 20 10499
= 10715 10716
imp 10717 86
all 10718
imp 10719 86
imp 10720 86
all 10721
imp 10722 86
= 524 673
imp 10724 86
all 10725
imp 10726 86
= 10 673
imp 10728 86
all 10729
imp 10730 86
imp 10731 545
imp 10727 10732
imp 10723 10733
* 734 8
+ 114 10735
* 734 0
+ 20 10737
= 10736 10738
imp 10739 86
all 10740
imp 10741 86
imp 10742 86
all 10743
imp 10744 86
= 171 786
imp 10746 86
all 10747
imp 10748 86
= 10 786
imp 10750 86
all 10751
imp 10752 86
imp 10753 106
imp 10749 10754
imp 10745 10755
all 10756
spec 395 129 1043
spec 10757 8 10758
spec 10734 0 10759
= 675 10707
imp 10761 86
all 10762
imp 10763 86
imp 10764 86
all 10765
imp 10766 86
+ 280 676
= 10706 10768
imp 10769 86
all 10770
imp 10771 86
imp 10772 86
all 10773
imp 10774 86
+ 673 10499
= 10715 10776
imp 10777 86
all 10778
imp 10779 86
imp 10780 86
all 10781
imp 10782 86
+ 673 10431
= 10784 10716
imp 10785 86
all 10786
imp 10787 86
imp 10788 86
all 10789
imp 10790 86
imp 10791 10723
imp 10783 10792
+ 280 10735
+ 114 10737
= 10794 10795
imp 10796 86
all 10797
imp 10798 86
imp 10799 86
all 10800
imp 10801 86
= 10794 10738
imp 10803 86
all 10804
imp 10805 86
imp 10806 86
all 10807
imp 10808 86
imp 10745 10809
imp 10802 10810
all 10811
* 738 8
+ 129 10813
+ 114 747
= 10814 10815
imp 10816 86
all 10817
imp 10818 86
imp 10819 86
all 10820
imp 10821 86
+ 114 10813
= 10823 1063
imp 10824 86
all 10825
imp 10826 86
imp 10827 86
all 10828
imp 10829 86
= 10814 1063
imp 10831 86
all 10832
imp 10833 86
imp 10834 86
all 10835
imp 10836 86
imp 10830 10837
imp 10822 10838
all 10839
all 10840
spec 417 129 1043
spec 10841 8 10842
spec 10812 114 10843
spec 10793 0 10844
= 280 1
= 0 129
imp 10846 10847
= 218 673
imp 10849 86
all 10850
imp 10851 86
+ 676 8
= 10853 280
imp 10854 86
all 10855
imp 10856 86
imp 10857 86
imp 10731 10858
imp 10859 86
imp 10852 10860
imp 10861 86
imp 10848 10862
imp 10863 86
+ 20 10431
= 10865 10776
imp 10866 86
all 10867
imp 10868 86
imp 10869 86
all 10870
imp 10871 86
imp 10864 10872
= 0 280
imp 460 10874
= 586 673
imp 10876 86
all 10877
imp 10878 86
imp 10879 86
imp 369 10880
imp 10881 86
imp 492 10882
imp 10883 86
imp 10875 10884
imp 10885 86
+ 786 244
= 267 10887
imp 10888 86
all 10889
imp 10890 86
imp 10891 86
all 10892
imp 10893 86
imp 10886 10894
all 10895
spec 608 114 1043
spec 10896 129 10897
spec 10873 8 10898
mp 659 10899 1043
mp 10775 10845 10900
+ 129 674
= 10902 10707
imp 10903 86
all 10904
imp 10905 86
imp 10906 86
all 10907
imp 10908 86
+ 280 10499
= 10784 10910
imp 10911 86
all 10912
imp 10913 86
imp 10914 86
all 10915
imp 10916 86
+ 280 10431
= 10918 10716
imp 10919 86
all 10920
imp 10921 86
imp 10922 86
all 10923
imp 10924 86
imp 10925 10791
imp 10917 10926
+ 786 10735
= 10928 10795
imp 10929 86
all 10930
imp 10931 86
imp 10932 86
all 10933
imp 10934 86
= 10928 10738
imp 10936 86
all 10937
imp 10938 86
imp 10939 86
all 10940
imp 10941 86
imp 10745 10942
imp 10935 10943
all 10944
spec 10841 114 10842
spec 10945 20 10946
spec 10927 0 10947
mp 684 10948 1043
+ 20 674
= 10950 677
imp 10951 86
all 10952
imp 10953 86
imp 10954 86
all 10955
imp 10956 86
+ 114 10431
= 10958 10716
imp 10959 86
all 10960
imp 10961 86
imp 10962 86
all 10963
imp 10964 86
+ 114 10499
= 10865 10966
imp 10967 86
all 10968
imp 10969 86
imp 10970 86
all 10971
imp 10972 86
imp 10965 10973
+ 20 10735
= 10975 10795
imp 10976 86
all 10977
imp 10978 86
imp 10979 86
all 10980
imp 10981 86
imp 10745 10982
all 10983
spec 329 129 1043
spec 10984 0 10985
spec 10974 20 10986
imp 10846 557
= 10853 129
imp 10989 86
all 10990
imp 10991 86
imp 10992 86
imp 10731 10993
imp 10994 86
imp 10852 10995
imp 10996 86
imp 10988 10997
imp 10998 86
= 10865 10910
imp 11000 86
all 11001
imp 11002 86
imp 11003 86
all 11004
imp 11005 86
imp 10999 11006
imp 460 10847
= 586 280
imp 11009 86
all 11010
imp 11011 86
imp 11012 86
imp 369 11013
imp 11014 86
imp 492 11015
imp 11016 86
imp 11008 11017
imp 11018 86
+ 673 244
= 267 11020
imp 11021 86
all 11022
imp 11023 86
imp 11024 86
all 11025
imp 11026 86
imp 11019 11027
all 11028
spec 608 20 1043
spec 11029 129 11030
spec 11007 0 11031
mp 672 11032 1043
mp 10957 10987 11033
mp 10909 10949 11034
mp 10767 10901 11035
mp 10714 10760 11036
mp 656 1043 1043
intro 11038
intro 11039
mp 658 1043 11040
intro 11041
dne 11042
= 1 129
imp 11044 86
= 5 280
imp 11046 86
all 11047
imp 11048 86
imp 6203 86
imp 11050 222
imp 99 11051
spec 212 1 1043
spec 11052 129 11053
spec 99 129 1043
mp 11049 11054 11055
subst 193 1 129 1043 9002
mp 637 1043 11057
intro 11058
mp 11045 11056 11059
mp 643 11043 11060
mp 647 1043 1043
intro 11062
intro 11063
mp 654 11061 11064
intro 11065
dne 11066
mp 647 11037 11067
mp 669 1043 1043
intro 11069
intro 11070
mp 671 1043 11071
intro 11072
dne 11073
mp 643 11074 11060
mp 538 1043 1043
intro 11076
intro 11077
mp 667 11075 11078
intro 11079
dne 11080
mp 538 11068 11081
mp 106 1043 11082
intro 11083
mp 660 1043 1043
intro 11085
intro 11086
mp 671 1043 11087
intro 11088
dne 11089
mp 637 11090 1043
refl 0
law 11092
subst 773 0 20 11091 11093
+ 280 620
+ 129 51
= 11095 11096
imp 11097 86
all 11098
imp 11099 86
imp 11100 86
all 11101
imp 11102 86
= 114 20
imp 11103 11104
imp 11104 11103
imp 11106 86
imp 11105 11107
+ 673 620
= 11109 622
imp 11110 86
all 11111
imp 11112 86
imp 11113 86
all 11114
imp 11115 86
imp 11116 2768
imp 2768 11116
imp 11118 86
imp 11117 11119
imp 11120 86
spec 635 114 1043
spec 11121 20 11122
mp 11105 1043 1043
intro 11124
intro 11125
mp 11108 11123 11126
intro 11127
dne 11128
+ 673 72
+ 280 73
= 11130 11131
imp 11132 86
all 11133
imp 11134 86
imp 11135 86
all 11136
imp 11137 86
subst 11138 129 1 1043 1043
mp 11103 11129 11139
subst 2768 20 0 11094 11140
mp 639 1043 1043
intro 11142
intro 11143
mp 658 1043 11144
intro 11145
dne 11146
mp 637 11147 1043
subst 545 114 0 11141 11148
mp 106 1043 11149
intro 11150
mp 10705 11084 11151
intro 11152
dne 11153
intro 11154
mp 685 1043 11155
= 10706 677
imp 11157 86
all 11158
imp 11159 86
imp 11160 86
all 11161
imp 11162 86
+ 114 676
= 675 11164
imp 11165 86
all 11166
imp 11167 86
imp 11168 86
all 11169
imp 11170 86
+ 129 10499
= 10784 11172
imp 11173 86
all 11174
imp 11175 86
imp 11176 86
all 11177
imp 11178 86
imp 10723 10791
imp 11179 11180
spec 10945 8 10946
spec 11181 20 11182
= 10865 11172
imp 11184 86
all 11185
imp 11186 86
imp 11187 86
all 11188
imp 11189 86
imp 10723 11190
spec 10984 8 10985
spec 11191 114 11192
mp 10775 11193 10900
mp 11171 11183 11194
subst 584 8 0 1043 10389
subst 11006 0 8 11196 11033
mp 11163 11195 11197
intro 11198
mp 686 11156 11199
intro 11200
intro 11201
intro 11202
gen 11203
gen 11204
gen 11205
gen 11206
gen 11207
mp 696 10704 11208
intro 11209
+ 129 710
= 11211 0
= 621 0
= 621 115
refl 622
law 11215
subst 11214 51 1 3869 11216
subst 11213 4395 20 4397 11217
subst 11212 622 20 11218 1043
= 0 11211
= 11211 130
refl 621
law 11222
subst 11221 620 1 3820 11223
subst 11212 4250 114 4252 11224
subst 11220 621 114 11225 11223
subst 2768 621 20 11219 11226
mp 11104 1043 11227
intro 11228
gen 11229
mp 625 1043 11230
intro 11231
dne 11232
mp 40 1043 11233
intro 11234
gen 11235
mp 628 1043 11236
intro 11237
dne 11238
intro 11239
mp 630 1043 11240
+ 129 620
= 11242 622
imp 11243 86
all 11244
imp 11245 86
imp 11246 86
all 11247
imp 11248 86
+ 20 620
= 11250 622
imp 11251 86
all 11252
imp 11253 86
imp 11254 86
all 11255
imp 11256 86
spec 618 1 1043
spec 11257 8 11258
subst 11249 8 0 1043 11259
intro 11260
mp 631 11241 11261
intro 11262
gen 11263
gen 11264
mp 636 11210 11265
intro 11266
* 20 1
+ 8 11268
+ 8 73
= 11269 11270
imp 11271 86
all 11272
imp 11273 86
spec 615 1 1043
* 8 1
+ 0 11276
= 11277 11277
spec 11272 1 1043
refl 11277
law 11280
mp 11278 11279 11281
intro 11282
mp 11274 11275 11283
intro 11284
gen 11285
gen 11286
mp 619 11267 11287
intro 11288
imp 459 193
= 10443 129
imp 11291 86
imp 469 11292
imp 11293 86
imp 11294 86
all 11295
imp 11296 86
imp 465 11297
imp 11298 86
imp 11290 11299
imp 11300 86
imp 11301 86
all 11302
= 445 280
imp 11304 86
imp 390 11305
imp 11306 86
imp 11307 86
all 11308
imp 11309 86
imp 492 11310
imp 11311 86
imp 488 11312
imp 11313 86
imp 11314 86
all 11315
imp 11316 86
spec 500 20 1043
spec 11317 8 11318
+ 280 309
= 308 11320
imp 11321 86
all 11322
imp 11323 86
imp 11324 86
all 11325
imp 11326 86
spec 11325 0 1043
+ 114 11268
= 11270 11329
spec 600 1 1043
= 267 0
+ 150 20
= 11333 0
* 114 1
+ 129 11335
= 0 11336
= 11336 0
= 11336 130
mul0 20
law 11340
refl 11329
law 11342
subst 11339 11268 1 11341 11343
subst 11338 4250 114 4252 11344
subst 11337 11329 114 11345 11343
imp 459 638
+ 244 20
= 11348 129
imp 11349 86
all 11350
imp 11351 86
imp 11352 86
imp 386 11353
imp 11354 86
imp 465 11355
imp 11356 86
imp 11347 11357
imp 11358 86
= 114 1
imp 11360 460
= 218 129
imp 11362 86
all 11363
imp 11364 86
= 149 280
imp 11366 86
imp 538 11367
imp 11368 86
imp 11369 86
all 11370
imp 11371 86
imp 11365 11372
imp 11373 86
imp 11361 11374
imp 11375 86
imp 11360 10847
+ 309 8
= 11378 280
imp 11379 86
all 11380
imp 11381 86
imp 11382 86
imp 469 11383
imp 11384 86
imp 11365 11385
imp 11386 86
imp 11377 11387
imp 11388 86
imp 11389 11291
imp 11376 11390
imp 637 460
* 280 20
+ 11393 0
= 11394 673
imp 11395 86
imp 10731 11396
imp 11397 86
imp 11398 86
all 11399
imp 11400 86
imp 643 11401
imp 11402 86
imp 11392 11403
imp 11404 86
imp 637 10874
= 661 673
imp 11407 86
all 11408
imp 11409 86
imp 11410 86
imp 538 11411
imp 11412 86
imp 643 11413
imp 11414 86
imp 11406 11415
imp 11416 86
imp 11417 540
imp 11405 11418
all 11419
= 471 786
imp 11421 86
imp 469 11422
imp 11423 86
imp 11424 86
all 11425
imp 11426 86
imp 465 11427
imp 11428 86
imp 461 11429
imp 11430 86
= 0 673
imp 459 11432
= 559 786
imp 11434 86
all 11435
imp 11436 86
imp 11437 86
imp 390 11438
imp 11439 86
imp 465 11440
imp 11441 86
imp 11433 11442
imp 11443 86
= 445 673
imp 11444 11445
imp 11431 11446
all 11447
all 11448
spec 582 114 1043
spec 11449 20 11450
spec 11420 0 11451
spec 11391 8 11452
mp 11301 11453 1043
mp 11359 11454 1043
subst 11334 114 11329 11346 11455
* 0 20
+ 11457 8
= 0 11333
= 11333 45
* 0 114
= 244 11461
spec 69 20 1043
spec 11462 0 11463
refl 586
law 11465
subst 11460 73 11457 11464 11466
subst 11459 586 11458 11467 11466
+ 8 11457
= 28 45
spec 18 8 1043
spec 11470 11457 11471
= 267 28
refl 11270
law 11474
subst 11473 73 11457 11464 11475
subst 11332 11469 11458 11472 11476
subst 11332 11458 586 11468 11477
subst 11332 586 11329 11456 11478
mp 11330 11331 11479
intro 11480
mp 602 11328 11481
intro 11482
mp 11327 1043 11483
intro 11484
gen 11485
mp 11303 11319 11486
intro 11487
dne 11488
intro 11489
gen 11490
gen 11491
gen 11492
mp 609 11289 11493
intro 11494
imp 459 86
imp 11360 459
+ 529 0
= 11498 280
imp 11499 86
imp 538 11500
imp 11501 86
imp 11502 86
all 11503
imp 11504 86
imp 11365 11505
imp 11506 86
imp 11497 11507
imp 11508 86
imp 11389 475
imp 11509 11510
imp 11365 11511
imp 11417 543
imp 11405 11513
imp 643 11514
all 11515
imp 11445 86
imp 390 11517
imp 11518 86
imp 11444 11519
imp 11431 11520
imp 465 11521
all 11522
all 11523
spec 576 114 1043
spec 11524 20 11525
spec 11516 8 11526
spec 11512 0 11527
= 1 20
imp 11529 86
= 5 114
imp 11531 86
all 11532
imp 11533 86
spec 11052 20 11053
spec 99 20 1043
mp 11534 11535 11536
subst 193 1 20 1043 9002
mp 459 1043 11538
intro 11539
mp 11530 11537 11540
mp 465 11528 11541
mp 482 11542 1043
mp 570 11543 1043
mp 446 1043 1043
intro 11545
intro 11546
mp 448 11544 11547
intro 11548
dne 11549
mp 446 1043 11550
intro 11551
+ 470 8
= 11553 0
mp 558 1043 1043
intro 11555
intro 11556
mp 569 1043 11557
intro 11558
dne 11559
mp 459 11560 1043
= 11553 16
= 470 0
= 470 11457
refl 72
law 11565
subst 11564 20 1 1043 11566
subst 11563 620 1 3820 11567
refl 445
law 11569
subst 11562 72 1 11568 11570
subst 11554 5 0 10637 11571
subst 11554 0 114 11561 11572
mp 446 1043 11573
intro 11574
mp 11496 11552 11575
intro 11576
dne 11577
intro 11578
intro 11579
gen 11580
gen 11581
gen 11582
gen 11583
mp 583 11495 11584
intro 11585
mp 479 1043 1043
intro 11587
intro 11588
mp 481 1043 11589
intro 11590
dne 11591
mp 465 11592 1043
= 171 129
imp 11594 86
all 11595
imp 11596 86
= 11553 129
imp 11598 86
imp 11597 11599
imp 11600 86
+ 309 20
= 11602 280
imp 11603 86
all 11604
imp 11605 86
imp 11606 86
imp 11597 11607
imp 11608 86
imp 528 11604
imp 11610 86
* 280 129
+ 11612 0
= 11613 673
imp 11614 86
imp 10731 11615
imp 11616 86
= 8 20
imp 11618 86
imp 2762 11619
+ 529 8
= 11621 280
imp 11622 86
imp 647 11623
imp 11624 86
+ 11612 20
= 11626 673
imp 11627 86
imp 10727 11628
imp 11629 86
+ 281 0
= 11631 673
imp 11632 86
imp 10731 11633
imp 11634 86
imp 7660 546
imp 11636 86
imp 11635 11637
imp 11630 11638
= 503 786
imp 11640 86
all 11641
imp 11642 86
* 673 280
+ 11644 114
= 11645 786
imp 11646 86
imp 11643 11647
imp 11648 86
+ 674 0
= 11650 786
imp 11651 86
imp 10753 11652
imp 11653 86
imp 2762 86
imp 4219 11655
imp 11656 86
imp 11654 11657
imp 11649 11658
all 11659
= 524 734
imp 11661 86
all 11662
imp 11663 86
* 786 673
+ 11665 20
= 11666 734
imp 11667 86
imp 11664 11668
imp 11669 86
= 10 734
imp 11671 86
all 11672
imp 11673 86
+ 10431 0
= 11675 734
imp 11676 86
imp 11674 11677
imp 11678 86
imp 4225 546
imp 11680 86
imp 11679 11681
imp 11670 11682
all 11683
all 11684
= 524 738
imp 11686 86
all 11687
imp 11688 86
= 1089 738
imp 11690 86
imp 11689 11691
imp 11692 86
+ 10735 0
= 11694 738
imp 11695 86
imp 784 11696
imp 11697 86
imp 11698 548
imp 11693 11699
all 11700
all 11701
all 11702
= 530 761
imp 11704 86
imp 528 11705
imp 11706 86
= 539 761
imp 11708 86
imp 538 11709
imp 11710 86
imp 11711 548
imp 11707 11712
all 11713
all 11714
all 11715
all 11716
spec 555 280 1043
spec 11717 129 11718
spec 11703 114 11719
spec 11685 8 11720
spec 11660 0 11721
spec 11639 20 11722
mp 11625 11723 1043
mp 11611 11724 1043
mp 11618 1043 1043
intro 11726
intro 11727
mp 11620 11725 11728
intro 11729
dne 11730
subst 11617 8 20 11731 1043
intro 11732
mp 528 1043 1043
mp 11603 11734 1043
intro 11735
mp 11611 11733 11736
mp 534 1043 11737
intro 11738
gen 11739
mp 11605 1043 11740
intro 11741
dne 11742
intro 11743
mp 11606 1043 1043
intro 11745
intro 11746
mp 11608 1043 11747
intro 11748
dne 11749
mp 11606 11744 11750
intro 11751
mp 11597 1043 1043
intro 11753
intro 11754
mp 11608 1043 11755
intro 11756
dne 11757
mp 11597 11752 11758
intro 11759
= 8 129
imp 11360 11761
imp 11365 11609
imp 11763 86
imp 11762 11764
mp 11763 1043 1043
intro 11766
intro 11767
mp 11765 1043 11768
intro 11769
dne 11770
mp 11365 11771 1043
mp 11609 11760 11772
intro 11773
mp 472 1043 1043
intro 11775
intro 11776
mp 474 1043 11777
intro 11778
dne 11779
mp 472 11774 11780
intro 11781
mp 469 1043 1043
intro 11783
intro 11784
mp 474 1043 11785
intro 11786
dne 11787
mp 469 11782 11788
intro 11789
mp 475 11790 1043
mp 11601 1043 11791
intro 11792
gen 11793
mp 477 11593 11794
intro 11795
dne 11796
intro 11797
intro 11798
intro 11799
gen 11800
gen 11801
gen 11802
gen 11803
mp 577 11586 11804
intro 11805
= 280 195
imp 11807 86
all 11808
spec 419 129 1043
= 218 426
imp 11811 86
all 11812
imp 11813 86
= 218 502
imp 11815 86
all 11816
imp 11817 86
= 503 8
imp 11819 86
all 11820
imp 11821 86
imp 11822 222
imp 11818 11823
imp 110 222
imp 492 11825
all 11826
spec 127 54 1043
spec 11827 170 11828
spec 11824 129 11829
imp 99 424
spec 177 1 1043
spec 11831 20 11832
mp 11534 11833 11536
mp 11814 11830 11834
intro 11734
intro 11836
mp 533 1043 11837
intro 11838
dne 11839
mp 528 11835 11840
mp 643 11810 11841
= 129 20
imp 544 86
imp 11843 11844
imp 11845 86
= 503 9
imp 11847 86
all 11848
imp 11849 86
* 195 129
+ 11851 114
= 11852 673
imp 11853 86
imp 11850 11854
imp 11855 86
* 195 20
+ 11857 8
= 11858 673
imp 11859 86
imp 175 11860
imp 11861 86
= 115 280
imp 11863 86
all 11864
imp 11865 86
= 4324 114
imp 11867 86
all 11868
imp 11869 86
= 1105 8
imp 11871 86
all 11872
imp 11873 86
= 11 673
imp 11875 86
all 11876
imp 11877 86
imp 11878 4214
imp 11874 11879
spec 216 129 1043
spec 11880 20 11881
= 524 170
imp 11883 86
all 11884
imp 11885 86
* 9 114
+ 11887 20
= 11888 786
+ 61 129
= 11890 786
= 11 129
imp 11892 86
all 11893
imp 11894 86
imp 11891 11895
imp 11889 11896
imp 11886 11897
= 503 426
imp 11899 86
all 11900
imp 11901 86
* 170 8
+ 11903 114
= 11904 734
* 170 0
+ 11906 280
= 11907 734
imp 11908 206
imp 11905 11909
imp 11902 11910
all 11911
+ 504 0
= 11913 502
imp 11914 86
all 11915
imp 11916 86
* 426 8
+ 11918 129
= 11919 738
+ 431 20
= 11921 738
imp 11922 206
imp 11920 11923
imp 11917 11924
all 11925
all 11926
= 510 761
= 513 761
imp 11929 206
imp 11928 11930
imp 508 11931
all 11932
all 11933
all 11934
= 510 840
= 513 840
imp 11937 206
imp 11936 11938
imp 508 11939
all 11940
all 11941
all 11942
all 11943
spec 522 673 1043
spec 11944 0 11945
spec 11935 8 11946
spec 11927 114 11947
spec 11912 20 11948
spec 11898 129 11949
mp 175 11950 1043
mp 11859 11951 1043
mp 11853 11952 1043
mp 11870 11882 11953
= 11913 170
imp 11955 86
all 11956
imp 11957 86
* 9 280
+ 11959 129
= 11960 786
+ 61 20
= 11962 786
imp 11963 11878
imp 11961 11964
imp 11958 11965
s 673
+ 11967 0
= 11968 426
imp 11969 86
all 11970
imp 11971 86
+ 11903 280
= 11973 734
+ 11906 114
= 11975 734
imp 11976 206
imp 11974 11977
imp 11972 11978
all 11979
s 786
+ 11981 0
= 11982 502
imp 11983 86
all 11984
imp 11985 86
+ 11918 673
= 11987 738
imp 11988 11923
imp 11986 11989
all 11990
all 11991
spec 11935 114 11946
spec 11992 8 11993
spec 11980 129 11994
spec 11966 20 11995
mp 11850 11996 1043
mp 11853 11997 1043
mp 11859 11998 1043
mp 11866 11954 11999
mp 11843 1043 12000
+ 11851 8
= 11852 12002
= 10602 45
imp 12004 11843
= 1097 16
imp 12006 4219
all 12007
spec 49 114 1043
spec 12008 8 12009
spec 12005 11851 12010
= 11960 0
= 11888 11962
refl 129
law 12014
subst 10874 129 20 12000 12015
refl 11858
law 12017
subst 12013 20 129 12016 12018
= 0 11888
subst 12020 11858 673 1043 12018
subst 4837 11858 12002 12019 12021
subst 12012 673 12002 12022 1043
mp 12003 12011 12023
mp 544 12001 12024
intro 12025
intro 12026
mp 11859 1043 1043
intro 12028
intro 12029
mp 11861 1043 12030
intro 12031
dne 12032
mp 11859 12027 12033
intro 12034
mp 175 1043 1043
intro 12036
intro 12037
mp 11861 1043 12038
intro 12039
dne 12040
mp 175 12035 12041
intro 12042
= 524 8
imp 12044 86
all 12045
imp 12046 86
+ 11461 20
= 12048 786
imp 12049 86
imp 12047 12050
imp 12051 86
subst 12052 280 195 1043 1043
mp 11862 12043 12053
intro 12054
mp 11853 1043 1043
intro 12056
intro 12057
mp 11855 1043 12058
intro 12059
dne 12060
mp 11853 12055 12061
intro 12062
mp 11850 1043 1043
intro 12064
intro 12065
mp 11855 1043 12066
intro 12067
dne 12068
mp 11850 12063 12069
intro 12070
= 11913 8
imp 12072 86
all 12073
imp 12074 86
+ 10454 129
= 12076 786
imp 12077 86
imp 12075 12078
imp 12079 86
subst 12080 280 195 1043 1043
mp 11856 12071 12081
mp 11846 1043 12082
intro 12083
gen 12084
mp 11809 11842 12085
intro 12086
dne 12087
intro 12088
intro 12089
gen 12090
gen 12091
gen 12092
gen 12093
gen 12094
gen 12095
mp 556 11806 12096
intro 12097
* 504 20
+ 12099 129
s 12100
+ 12101 0
= 12102 12100
imp 12103 86
all 12104
imp 12105 86
spec 183 510 1043
* 504 8
+ 12108 114
+ 12109 0
= 12110 12100
imp 12111 86
all 12112
imp 12113 86
= 12102 12109
imp 12115 86
all 12116
imp 12117 86
* 11967 114
+ 12119 280
s 12120
+ 12121 0
* 11967 20
+ 12123 129
= 12122 12124
imp 12125 86
all 12126
imp 12127 86
+ 12124 0
= 12129 8
imp 12130 86
all 12131
imp 12132 86
= 12122 8
imp 12134 86
all 12135
imp 12136 86
imp 12133 12137
imp 12128 12138
* 11981 129
+ 12140 673
s 12141
+ 12142 0
= 12143 20
imp 12144 86
all 12145
imp 12146 86
= 12143 8
imp 12148 86
all 12149
imp 12150 86
imp 110 12151
imp 12147 12152
all 12153
s 510
spec 127 12155 1043
spec 12154 513 12156
spec 12139 510 12157
+ 12099 504
+ 12159 0
= 12160 12109
imp 12161 86
all 12162
imp 12163 86
= 12102 12159
imp 12165 86
all 12166
imp 12167 86
+ 12119 11967
= 12122 12169
imp 12170 86
all 12171
imp 12172 86
+ 12169 0
= 12174 8
imp 12175 86
all 12176
imp 12177 86
imp 12178 12137
imp 12173 12179
+ 509 502
spec 12154 12181 12156
spec 12180 513 12182
+ 12099 502
+ 12184 0
= 12185 12159
imp 12186 86
all 12187
imp 12188 86
= 12102 12184
imp 12190 86
all 12191
imp 12192 86
+ 12119 504
= 12122 12194
imp 12195 86
all 12196
imp 12197 86
+ 12194 0
= 12199 8
imp 12200 86
all 12201
imp 12202 86
imp 12203 12137
imp 12198 12204
+ 509 426
spec 12154 12206 12156
spec 12205 12181 12207
= 12155 12206
= 12101 0
imp 12210 12137
spec 112 12155 1043
spec 12211 12206 12212
= 0 12184
addS 509 114
law 12215
refl 12206
law 12217
subst 12214 12206 12155 12216 12218
mp 12209 12213 12219
mp 12193 12208 12220
+ 12099 0
= 12222 12099
imp 12223 86
all 12224
imp 12225 86
+ 12119 0
= 12227 12119
imp 12228 86
all 12229
imp 12230 86
+ 12119 8
= 12199 12232
imp 12233 86
all 12234
imp 12235 86
imp 12075 12236
imp 12231 12237
+ 12140 0
= 12239 12140
imp 12240 86
all 12241
imp 12242 86
+ 12140 20
+ 12244 0
+ 12140 8
= 12245 12246
imp 12247 86
all 12248
imp 12249 86
imp 110 12250
imp 12243 12251
all 12252
s 734
* 12254 280
+ 12255 0
= 12256 114
imp 12257 86
all 12258
imp 12259 86
+ 12255 20
+ 12261 0
= 12262 137
imp 12263 86
all 12264
imp 12265 86
imp 110 12266
imp 12260 12267
all 12268
all 12269
spec 146 509 1043
spec 12270 509 12271
spec 12253 426 12272
spec 12238 502 12273
spec 94 509 1043
mp 12226 12274 12275
mp 508 12276 1043
mp 12189 12221 12277
mp 12168 12183 12278
+ 12108 0
= 12280 12109
imp 12281 86
all 12282
imp 12283 86
= 12160 12108
imp 12285 86
all 12286
imp 12287 86
= 12174 12123
imp 12289 86
all 12290
imp 12291 86
+ 12123 0
= 12293 8
imp 12294 86
all 12295
imp 12296 86
imp 12297 12178
imp 12292 12298
+ 12140 11981
+ 12300 0
= 12301 20
imp 12302 86
all 12303
imp 12304 86
= 12301 8
imp 12306 86
all 12307
imp 12308 86
imp 110 12309
imp 12305 12310
all 12311
spec 127 12181 1043
spec 12312 512 12313
spec 12299 513 12314
* 504 170
+ 12316 0
= 12317 12108
imp 12318 86
all 12319
imp 12320 86
= 12160 12316
imp 12322 86
all 12323
imp 12324 86
* 11967 426
= 12174 12326
imp 12327 86
all 12328
imp 12329 86
+ 12326 0
= 12331 8
imp 12332 86
all 12333
imp 12334 86
imp 12335 12178
imp 12330 12336
* 502 9
spec 12312 12338 12313
spec 12337 512 12339
= 12181 12338
= 12159 0
imp 12342 12178
spec 112 12181 1043
spec 12343 12338 12344
= 0 12316
mulS 502 8
law 12347
refl 12338
law 12349
subst 12346 12338 12181 12348 12350
mp 12341 12345 12351
mp 12325 12340 12352
= 11913 504
imp 12354 86
all 12355
imp 12356 86
= 11968 11967
imp 12358 86
all 12359
imp 12360 86
* 11967 8
= 12331 12362
imp 12363 86
all 12364
imp 12365 86
imp 12047 12366
imp 12361 12367
= 11982 11981
imp 12369 86
all 12370
imp 12371 86
* 11981 20
+ 12373 0
* 11981 8
= 12374 12375
imp 12376 86
all 12377
imp 12378 86
imp 110 12379
imp 12372 12380
all 12381
+ 12254 0
= 12383 114
imp 12384 86
all 12385
imp 12386 86
* 12254 20
+ 12388 0
= 12389 150
imp 12390 86
all 12391
imp 12392 86
imp 110 12393
imp 12387 12394
all 12395
all 12396
spec 159 502 1043
spec 12397 502 12398
spec 12382 9 12399
spec 12368 0 12400
spec 94 502 1043
mp 12357 12401 12402
mp 188 12403 1043
mp 12321 12353 12404
mp 12288 12315 12405
= 513 513
spec 12282 20 1043
refl 513
law 12409
mp 12407 12408 12410
intro 12411
mp 12284 12406 12412
mp 12164 12279 12413
mp 12118 12158 12414
= 513 510
= 12109 0
imp 12417 12133
spec 112 513 1043
spec 12418 510 12419
= 0 12100
refl 510
law 12422
subst 12421 510 280 1043 12423
subst 12417 280 510 12424 1043
mp 12416 12420 12425
mp 12114 12415 12426
mp 12106 12107 12427
intro 12428
mp 188 12429 10696
intro 12430
dne 12431
intro 12432
intro 12433
intro 12434
gen 12435
gen 12436
gen 12437
gen 12438
gen 12439
gen 12440
mp 523 12098 12441
intro 12442
= 445 129
imp 12444 86
imp 390 12445
imp 12446 86
imp 12447 86
all 12448
imp 12449 86
imp 12450 86
all 12451
imp 12452 86
imp 222 12453
spec 457 8 1043
spec 12454 0 12455
spec 11052 0 11053
spec 99 0 1043
mp 99 12457 12458
subst 193 1 0 1043 9002
mp 193 1043 12460
intro 12461
mp 11050 12459 12462
mp 222 12456 12463
imp 11303 86
imp 11360 193
imp 543 86
all 12467
imp 12468 86
imp 11365 12469
imp 12470 86
imp 12466 12471
imp 12472 86
imp 12473 86
all 12474
imp 12475 86
spec 12474 8 1043
imp 475 11509
imp 543 11405
all 12479
imp 11519 11431
all 12481
all 12482
spec 486 114 1043
spec 12483 20 12484
spec 12480 8 12485
spec 12478 0 12486
mp 449 12487 1043
mp 482 12477 12488
intro 12489
mp 12476 1043 12490
intro 12491
gen 12492
mp 451 1043 12493
intro 12494
dne 12495
mp 12465 1043 12496
intro 12497
gen 12498
mp 454 12464 12499
intro 12500
dne 12501
mp 499 1043 12502
intro 12503
imp 193 8996
+ 11276 0
= 12506 20
imp 12507 86
imp 369 12508
imp 12509 86
imp 12510 86
all 12511
imp 12512 86
imp 222 12513
imp 12514 86
imp 12505 12515
imp 12516 86
spec 497 1 1043
intro 9002
mp 12505 1043 12519
imp 222 11050
spec 191 1 1043
spec 12521 0 12522
mp 222 12523 1043
subst 773 0 1 1043 11093
mp 6203 12524 12525
intro 12526
dne 12527
intro 12528
mp 12514 12520 12529
intro 12530
mp 12517 12518 12531
intro 12532
mp 499 1043 12533
intro 12534
mp 194 12504 12535
intro 12536
dne 12537
gen 12538
gen 12539
mp 501 12443 12540
intro 12541
spec 12521 20 12522
= 218 170
imp 12544 86
all 12545
imp 12546 86
imp 188 222
imp 12547 12548
spec 11827 195 11828
spec 12549 20 12550
spec 11831 0 11832
mp 99 12552 12458
mp 424 12551 12553
mp 390 1043 1043
intro 12555
intro 12556
mp 448 1043 12557
intro 12558
dne 12559
mp 390 12554 12560
mp 465 12543 12561
refl 20
law 12563
subst 557 20 1 1043 12564
mp 11529 12562 12565
intro 12566
dne 12567
intro 12568
mp 461 1043 12569
spec 476 0 1043
mp 449 12571 1043
intro 12572
intro 12573
mp 479 12570 12574
intro 12575
intro 12576
gen 12577
gen 12578
gen 12579
gen 12580
mp 487 12542 12581
intro 12582
spec 419 0 1043
mp 222 12584 1043
imp 11297 86
all 12586
imp 12587 86
imp 11310 86
all 12589
imp 12590 86
subst 584 8 195 1043 10389
= 10 170
imp 12593 86
all 12594
imp 12595 86
+ 11906 8
= 12597 129
imp 12598 86
all 12599
imp 12600 86
imp 12601 86
imp 12596 12602
imp 12603 86
imp 12604 86
all 12605
spec 443 0 1043
spec 442 20 12607
= 10 502
imp 12609 86
all 12610
imp 12611 86
+ 11918 0
= 12613 280
imp 12614 86
imp 12612 12615
imp 12616 86
imp 12617 86
all 12618
imp 12619 86
imp 12620 86
all 12621
imp 12622 86
= 10 504
imp 12624 86
all 12625
imp 12626 86
+ 509 0
= 12628 673
imp 12629 86
imp 12627 12630
imp 12631 86
imp 12632 86
all 12633
imp 12634 86
imp 12635 86
all 12636
imp 12637 86
spec 12636 0 1043
= 171 426
imp 12640 86
all 12641
imp 12642 86
imp 12643 12599
imp 12644 86
spec 12618 8 1043
mp 12643 1043 1043
mp 12598 12647 1043
intro 12648
mp 12645 12646 12649
intro 12650
mp 12620 12639 12651
intro 12652
mp 12638 1043 12653
intro 12654
gen 12655
mp 12600 1043 12656
intro 12657
dne 12658
intro 12659
mp 12601 1043 1043
intro 12661
intro 12662
mp 12603 1043 12663
intro 12664
dne 12665
mp 12601 12660 12666
intro 12667
mp 12596 1043 1043
intro 12669
intro 12670
mp 12603 1043 12671
intro 12672
dne 12673
mp 12596 12668 12674
intro 12675
mp 12604 12676 1043
mp 12623 1043 12677
intro 12678
gen 12679
mp 12606 12608 12680
intro 12681
dne 12682
subst 12591 195 8 12592 12683
mp 12588 1043 12684
intro 12685
gen 12686
mp 198 12585 12687
intro 12688
dne 12689
intro 12690
gen 12691
gen 12692
mp 458 12583 12693
intro 12694
= 432 170
imp 12696 86
all 12697
imp 12698 86
imp 12699 86
imp 430 12700
imp 12701 86
imp 12702 86
all 12703
imp 12704 86
imp 442 12705
all 12706
= 12597 1
imp 12708 86
all 12709
imp 12710 86
imp 12711 86
imp 12596 12712
imp 12713 86
imp 12714 86
all 12715
imp 12716 86
ind 442
+ 61 1
= 12719 1
imp 12720 86
all 12721
imp 12722 86
imp 12723 86
imp 424 12724
imp 12725 86
spec 12715 1 1043
spec 424 0 1043
mp 424 1043 12728
* 195 1
+ 12730 1
= 12731 1
spec 12721 1 1043
* 9 1
+ 12734 1
= 12735 0
mul0 195
law 12737
add0 12730
law 12739
subst 12736 12730 1 12738 12740
mp 12732 12733 12741
intro 12742
mp 12723 12729 12743
intro 12744
mp 12726 12727 12745
intro 12746
mp 12717 12718 12747
+ 512 8
= 12749 426
imp 12750 86
all 12751
imp 12752 86
imp 12753 86
imp 12612 12754
imp 12755 86
imp 12756 86
all 12757
imp 12758 86
mp 436 1043 1043
intro 12760
intro 12761
mp 438 1043 12762
intro 12763
dne 12764
* 504 0
+ 12766 8
= 12767 502
imp 12768 86
all 12769
imp 12770 86
imp 12771 86
imp 12627 12772
imp 12773 86
imp 12774 86
all 12775
imp 12776 86
= 9 426
imp 12778 86
s 170
+ 12780 0
= 12781 502
imp 12782 86
all 12783
imp 12784 86
+ 512 170
= 12786 426
imp 12787 86
all 12788
imp 12789 86
imp 12790 86
imp 12785 12791
imp 12792 86
spec 12775 9 1043
= 171 502
imp 12795 86
all 12796
imp 12797 86
= 170 0
imp 12799 86
s 426
+ 12801 0
= 12802 8
imp 12803 86
all 12804
imp 12805 86
imp 12800 12806
imp 12047 12807
spec 212 9 1043
spec 12808 426 12809
mp 12798 12810 1043
mp 12779 12811 1043
mp 12785 1043 12812
+ 431 9
= 12814 170
spec 12788 0 1043
+ 509 170
= 12817 0
s 432
+ 509 20
s 12820
= 12821 195
refl 12819
law 12823
subst 12822 432 20 1043 12824
addS 431 8
law 12826
subst 12818 12819 170 12825 12827
mp 12815 12816 12828
intro 12829
mp 12790 12813 12830
intro 12831
mp 12793 12794 12832
intro 12833
mp 12777 1043 12834
intro 12835
+ 512 1
= 12837 426
imp 12838 86
all 12839
imp 12840 86
imp 12841 86
imp 11818 12842
imp 12843 86
spec 12775 1 1043
spec 424 114 1043
mp 11818 1043 12846
* 426 195
+ 12848 1
= 12849 170
spec 12839 195 1043
+ 12338 1
= 12852 0
+ 431 426
= 12181 0
+ 67 0
+ 67 170
= 12856 12857
= 0 502
= 0 170
refl 9
law 12861
subst 12860 9 426 1043 12862
refl 426
law 12864
subst 12859 426 9 12863 12865
+ 61 9
refl 12867
law 12868
subst 12858 9 426 12866 12869
subst 12855 12814 170 12828 12870
mulS 426 0
law 12872
add0 12848
law 12874
subst 12853 12848 12854 12873 12875
subst 12853 12854 170 12871 12876
mp 12850 12851 12877
intro 12878
mp 12841 12847 12879
intro 12880
mp 12844 12845 12881
intro 12882
mp 12777 1043 12883
intro 12884
mp 12779 12836 12885
intro 12886
dne 12887
mp 12777 1043 12888
intro 12889
gen 12890
mp 435 12765 12891
intro 12892
dne 12893
intro 12894
mp 430 1043 1043
intro 12896
intro 12897
mp 438 1043 12898
intro 12899
dne 12900
mp 430 12895 12901
mp 12759 1043 12902
intro 12903
gen 12904
mp 441 1043 12905
intro 12906
dne 12907
intro 12908
gen 12909
mp 12707 12748 12910
gen 12911
mp 444 12695 12912
intro 12913
gen 12553
mp 425 12914 12915
intro 12916
spec 200 0 1043
mp 194 12918 12527
intro 12919
gen 12920
mp 420 12917 12921
intro 12922
= 10918 11172
imp 12924 86
all 12925
imp 12926 86
imp 12927 86
all 12928
+ 280 10737
= 10928 12930
imp 12931 86
all 12932
imp 12933 86
imp 12934 86
all 12935
imp 12936 86
+ 734 10813
+ 673 747
= 12938 12939
imp 12940 86
all 12941
imp 12942 86
imp 12943 86
all 12944
imp 12945 86
* 734 135
+ 786 12947
= 12948 12930
imp 12949 86
all 12950
imp 12951 86
spec 12944 137 1043
* 786 137
+ 673 12954
* 786 28
+ 129 12956
= 12955 12957
spec 12950 28 1043
= 12948 0
* 786 114
+ 673 12961
+ 12962 10431
* 734 129
+ 786 12964
* 734 20
+ 12965 12966
= 12967 0
* 786 20
+ 280 12969
+ 12970 10431
+ 673 1057
+ 12972 12966
= 12973 0
+ 10918 12969
+ 673 12966
+ 12976 1057
= 12977 0
+ 11172 12969
+ 10794 1057
= 12980 0
+ 10468 129
+ 10500 12982
* 734 137
+ 280 12984
= 0 12985
= 12985 0
+ 10500 10468
+ 129 12988
* 8 734
* 114 734
+ 12990 12991
+ 280 12992
= 12993 0
+ 129 10468
+ 10500 12995
+ 280 12991
+ 12990 12997
+ 12990 0
= 12998 12999
spec 10480 10468 10481
refl 12996
law 13002
subst 13000 12995 12982 13001 13003
+ 280 12999
+ 12990 4324
= 13005 13006
spec 10579 10500 10580
spec 13007 10468 13008
subst 12994 12996 12983 13004 13009
= 12985 4324
= 12984 0
* 786 45
* 734 373
= 13014 0
+ 10499 12969
+ 10735 1057
= 13017 0
+ 10500 12969
+ 12990 1057
= 13020 12999
* 0 734
= 10737 13022
spec 69 786 1043
spec 13023 20 13024
refl 13019
law 13026
subst 13021 12969 10468 13025 13027
+ 0 1057
= 13017 13029
spec 13023 0 13024
refl 13016
law 13032
subst 13030 10499 10500 13031 13033
subst 13018 13019 12988 13028 13034
* 734 11
+ 10735 10737
= 13036 13037
* 738 11
+ 10813 747
= 13039 13040
all 13041
spec 77 786 1043
spec 13042 0 13043
spec 13038 20 13044
subst 13015 13016 12988 13035 13045
= 12984 10737
= 115 10679
spec 18 20 1043
spec 13048 0 13049
refl 12956
law 13051
subst 13047 28 45 13050 13052
subst 13012 13013 12988 13046 13053
refl 12957
law 13055
subst 13011 12956 12988 13054 13056
subst 12987 12989 12983 13010 13057
subst 12986 12957 12983 13058 13056
+ 10500 129
+ 13060 10468
+ 12990 280
+ 13062 12991
= 13063 0
+ 13062 0
= 13065 13006
* 20 738
+ 13067 8
+ 13068 0
+ 13067 11
= 13069 13070
all 13071
spec 26 10500 1043
spec 13072 129 13073
spec 13066 10468 13074
subst 13064 12996 12983 13004 13075
+ 13060 12969
+ 13062 1057
= 13078 13065
refl 13077
law 13080
subst 13079 12969 10468 13025 13081
= 12980 13029
= 10794 0
+ 129 10500
spec 10480 10500 10481
= 10794 4324
refl 11172
law 13088
subst 13087 10499 10500 13031 13089
subst 13084 13085 13060 13086 13090
refl 12979
law 13092
subst 13083 11172 13060 13091 13093
subst 12981 13077 13061 13082 13094
subst 12981 13061 12983 13076 13095
subst 12981 12983 12957 13059 13096
= 12977 13029
refl 12975
law 13099
subst 13098 10918 11172 1043 13100
subst 12978 12979 12957 13097 13101
+ 10468 280
+ 10462 13103
= 0 12977
+ 10544 10468
+ 10552 673
+ 13107 12991
= 13108 0
+ 280 10468
+ 10462 13110
+ 673 12991
+ 10552 13112
= 13113 10554
+ 0 673
= 1105 13115
spec 18 280 1043
spec 13116 10468 13117
refl 13111
law 13119
subst 13114 13110 13103 13118 13120
+ 13107 0
+ 10552 1105
= 13122 13123
* 114 738
+ 13125 8
+ 13126 0
+ 13125 11
= 13127 13128
all 13129
spec 26 10462 1043
spec 13130 280 13131
spec 13124 10468 13132
subst 13109 13111 13104 13121 13133
+ 10544 12969
+ 13107 1057
= 13136 13122
refl 13135
law 13138
subst 13137 12969 10468 13025 13139
= 12976 0
+ 280 10462
spec 13116 10462 13117
= 12976 1105
spec 13023 8 13024
refl 10918
law 13146
subst 13144 10431 10462 13145 13147
subst 13141 13142 10544 13143 13148
subst 13098 10918 10544 13149 13100
subst 12978 13135 13106 13140 13150
subst 12978 13106 13104 13134 13151
subst 13105 12975 13104 13152 13100
+ 13103 10462
+ 12991 673
+ 13155 10552
= 13156 0
+ 10468 10544
+ 12991 10554
+ 12991 0
+ 10552 13160
= 13159 13161
* 129 738
+ 13163 11
+ 13163 0
+ 8 13165
= 13164 13166
all 13167
spec 37 10468 1043
spec 13168 10462 13169
spec 13162 280 13170
+ 10468 13142
+ 673 10552
+ 12991 13173
= 13174 13160
refl 13172
law 13176
subst 13175 13142 10544 13143 13177
+ 13155 0
+ 12991 1105
= 13179 13180
+ 13163 8
+ 13182 0
= 13183 13164
all 13184
spec 26 10468 1043
spec 13185 280 13186
spec 13181 10462 13187
subst 13157 13172 13158 13178 13188
subst 13157 13158 13104 13171 13189
+ 13103 10431
+ 13155 12966
= 13192 13179
refl 13191
law 13194
subst 13193 10431 10462 13145 13195
+ 0 12966
= 12973 13197
= 12972 0
= 12972 1105
refl 12970
law 13201
subst 13200 12969 10468 13025 13202
subst 13199 13110 13103 13118 13203
refl 12971
law 13205
subst 13198 12970 13103 13204 13206
subst 12974 13191 13154 13196 13207
subst 12974 13154 13104 13190 13208
subst 12974 13104 12975 13153 13209
subst 12974 12975 12957 13102 13210
= 12967 13197
refl 12963
law 13213
subst 13212 12962 12970 1043 13214
subst 12968 12971 12957 13211 13215
* 114 786
+ 13217 673
+ 10462 13218
= 0 12967
+ 13218 10462
* 129 734
+ 13222 786
+ 13223 10552
= 13224 0
+ 10462 673
+ 13217 13226
+ 13222 10554
+ 13222 0
+ 10552 13229
= 13228 13230
* 280 738
+ 13232 11
+ 13232 0
+ 8 13234
= 13233 13235
all 13236
spec 37 13217 1043
spec 13237 10462 13238
spec 13231 673 13239
+ 673 10462
+ 13217 13241
+ 786 10552
+ 13222 13243
= 13244 13229
spec 10530 10462 10531
refl 13242
law 13247
subst 13245 13241 13226 13246 13248
+ 13223 0
+ 13222 1121
= 13250 13251
+ 13232 8
+ 13253 0
= 13254 13233
all 13255
spec 26 13217 1043
spec 13256 673 13257
spec 13252 10462 13258
subst 13225 13242 13227 13249 13259
subst 13225 13227 13219 13240 13260
+ 13218 10431
+ 13223 12966
= 13263 13250
refl 13262
law 13265
subst 13264 10431 10462 13145 13266
= 12965 0
+ 673 13217
spec 10530 13217 10531
= 12965 1121
spec 13023 114 13024
refl 12962
law 13273
subst 13271 12961 13217 13272 13274
subst 13268 13269 13218 13270 13275
subst 13212 12962 13218 13276 13214
subst 12968 13262 13221 13267 13277
subst 12968 13221 13219 13261 13278
subst 13220 12963 13219 13279 13214
+ 10462 13217
+ 673 13281
+ 10552 13222
+ 786 13283
= 13284 0
+ 10462 13269
+ 786 13222
+ 10552 13287
= 13288 10554
refl 13286
law 13290
subst 13289 13269 13218 13270 13291
+ 786 10554
+ 10552 1121
= 13293 13294
+ 734 11
+ 8 1139
= 13296 13297
all 13298
spec 37 673 1043
spec 13299 10462 13300
spec 13295 13217 13301
subst 13285 13286 13219 13292 13302
= 12948 1121
= 12947 0
* 786 373
* 734 279
= 13307 0
+ 10431 12961
+ 12966 12964
= 13310 0
+ 10462 12961
+ 10552 12964
= 13313 10554
refl 13312
law 13315
subst 13314 12961 13217 13272 13316
+ 0 12964
= 13310 13318
refl 13309
law 13320
subst 13319 10431 10462 13145 13321
subst 13311 13312 13281 13317 13322
* 734 28
+ 12966 10737
= 13324 13325
spec 13042 8 13043
spec 13326 114 13327
subst 13308 13309 13281 13323 13328
= 12947 10737
= 130 10602
spec 18 114 1043
spec 13331 8 13332
refl 12954
law 13334
subst 13330 137 373 13333 13335
subst 13305 13306 13281 13329 13336
refl 12955
law 13338
subst 13304 12954 13281 13337 13339
subst 12960 13282 13219 13303 13340
subst 12960 13219 12963 13280 13341
subst 12960 12963 12957 13216 13342
mp 12958 12959 13343
intro 13344
mp 12952 12953 13345
intro 13346
mp 12946 1043 13347
intro 13348
gen 13349
mp 12926 1043 13350
intro 13351
dne 13352
mp 12937 1043 13353
intro 13354
gen 13355
mp 12929 1043 13356
intro 13357
dne 13358
mp 11179 1043 13359
intro 13360
gen 13361
mp 297 1043 13362
intro 13363
dne 13364
mp 11171 1043 13365
intro 13366
gen 13367
mp 300 1043 13368
intro 13369
dne 13370
intro 13371
intro 13372
gen 13373
gen 13374
gen 13375
gen 13376
mp 418 12923 13377
intro 13378
= 11 114
imp 13380 86
all 13381
imp 13382 86
imp 13383 545
imp 123 13384
spec 216 8 1043
spec 13385 0 13386
+ 8 129
= 524 13388
imp 13389 86
all 13390
imp 13391 86
imp 13392 123
imp 412 13393
+ 8 280
= 171 13395
imp 13396 86
all 13397
imp 13398 86
imp 13399 110
imp 10714 13400
all 13401
spec 381 20 1043
spec 13402 8 13403
spec 13394 0 13404
mp 317 13405 1043
= 115 373
imp 13407 86
all 13408
imp 13409 86
= 524 129
imp 13411 86
all 13412
imp 13413 86
imp 9149 12047
imp 13414 13415
= 503 20
imp 13417 86
all 13418
imp 13419 86
imp 110 11822
imp 13420 13421
all 13422
spec 127 9 1043
spec 13423 20 13424
spec 13416 45 13425
mp 386 13426 1043
spec 13408 0 1043
mp 11470 13428 13050
intro 13429
mp 13410 13427 13430
mp 377 13406 13431
mp 110 13387 13432
= 10 283
imp 13434 86
all 13435
imp 13436 86
= 171 13388
imp 13438 86
all 13439
imp 13440 86
imp 13441 110
imp 405 13442
spec 13402 0 13403
spec 13443 8 13444
+ 20 281
+ 129 284
= 13446 13447
imp 13448 86
all 13449
imp 13450 86
imp 13451 86
all 13452
imp 13453 86
imp 412 13454
= 10950 11164
imp 13456 86
all 13457
imp 13458 86
imp 13459 86
all 13460
imp 13461 86
imp 10714 13462
all 13463
spec 329 20 1043
spec 13464 8 13465
spec 13455 0 13466
mp 317 13467 1043
mp 326 13445 13468
= 115 283
imp 13470 86
all 13471
imp 13472 86
imp 9149 188
imp 11597 13474
= 524 20
imp 13476 86
all 13477
imp 13478 86
imp 110 12047
imp 13479 13480
all 13481
spec 127 195 1043
spec 13482 20 13483
spec 13475 1305 13484
mp 390 13485 1043
= 21 1305
spec 13471 8 1043
spec 13048 8 13049
mp 13487 13488 13489
intro 13490
mp 13473 13486 13491
mp 13437 13469 13492
mp 206 13433 13493
intro 13494
intro 13495
intro 13496
gen 13497
gen 13498
gen 13499
mp 396 13379 13500
intro 13501
= 171 20
imp 13503 86
all 13504
imp 13505 86
spec 183 8 1043
+ 373 0
= 13508 20
imp 13509 86
all 13510
imp 13511 86
= 524 279
imp 13513 86
all 13514
imp 13515 86
+ 279 0
= 13517 8
imp 13518 86
all 13519
imp 13520 86
imp 13521 12047
imp 13516 13522
spec 13423 45 13424
spec 13523 8 13524
mp 377 13525 1043
imp 188 13521
imp 405 13527
+ 20 280
+ 13529 0
= 13530 8
imp 13531 86
all 13532
imp 13533 86
imp 188 13534
imp 10714 13535
all 13536
spec 364 20 1043
spec 13537 0 13538
spec 13528 8 13539
mp 326 13540 13468
imp 123 86
imp 13542 390
spec 371 8 1043
spec 13543 0 13544
mp 202 13545 1043
mp 369 13541 13546
mp 13512 13526 13547
mp 13506 13507 13548
intro 13549
dne 13550
intro 13551
intro 13552
gen 13553
gen 13554
gen 13555
mp 382 13502 13556
intro 13557
imp 773 86
spec 212 0 1043
spec 211 8 13560
imp 13542 13383
spec 208 8 1043
spec 13562 0 13563
mp 202 13564 1043
mp 206 13561 13565
imp 545 123
spec 112 8 1043
spec 13567 0 13568
subst 773 0 8 1043 11093
mp 106 13569 13570
mp 110 1043 13571
intro 13572
mp 13559 13566 13573
intro 13574
gen 13575
gen 13576
mp 372 13558 13577
intro 13578
= 28 170
imp 13580 86
all 13581
imp 13582 86
= 115 426
imp 13584 86
all 13585
imp 13586 86
imp 12047 123
imp 13587 13588
= 130 20
imp 13590 86
all 13591
imp 13592 86
imp 110 9149
imp 13593 13594
all 13595
spec 127 8 1043
spec 13596 9 13597
spec 13589 0 13598
spec 104 8 1043
mp 13583 13599 13600
mp 188 13601 1043
+ 1168 0
= 13603 20
imp 13604 86
all 13605
imp 13606 86
= 161 20
imp 13608 86
all 13609
imp 13610 86
= 13603 137
imp 13612 86
all 13613
imp 13614 86
= 9190 135
imp 13616 86
all 13617
imp 13618 86
= 136 8
imp 13620 86
all 13621
imp 13622 86
= 9190 8
imp 13624 86
all 13625
imp 13626 86
imp 13623 13627
imp 13619 13628
= 9205 20
imp 13630 86
all 13631
imp 13632 86
imp 110 9209
imp 13633 13634
all 13635
spec 127 283 1043
spec 13636 28 13637
spec 13629 8 13638
= 115 114
imp 13640 86
all 13641
imp 13642 86
= 130 129
imp 13644 86
all 13645
imp 13646 86
= 4324 8
imp 13648 86
all 13649
imp 13650 86
= 9190 9210
imp 13652 86
all 13653
imp 13654 86
imp 13651 13655
imp 13647 13656
= 4324 280
imp 13658 86
all 13659
imp 13660 86
= 10296 1291
imp 13662 86
all 13663
imp 13664 86
imp 110 13665
imp 13661 13666
all 13667
spec 10316 20 10317
spec 13668 114 13669
spec 13657 0 13670
spec 94 20 1043
mp 13643 13671 13672
= 309 8
imp 13674 86
all 13675
imp 13676 86
= 284 8
imp 13678 86
all 13679
imp 13680 86
imp 194 13651
imp 13681 13682
spec 236 114 1043
spec 13683 0 13684
+ 135 284
= 293 13686
imp 13687 86
all 13688
imp 13689 86
imp 13690 86
all 13691
imp 13692 86
imp 13693 13677
imp 13677 13693
imp 13695 86
imp 13694 13696
+ 1159 676
= 675 13698
imp 13699 86
all 13700
imp 13701 86
imp 13702 86
all 13703
imp 13704 86
imp 13705 13681
imp 13681 13705
imp 13707 86
imp 13706 13708
imp 13709 86
+ 339 10499
= 10958 13711
imp 13712 86
all 13713
imp 13714 86
imp 13715 86
all 13716
imp 13717 86
= 676 8
imp 13719 86
all 13720
imp 13721 86
imp 13718 13722
imp 13722 13718
imp 13724 86
imp 13723 13725
imp 13726 86
all 13727
spec 354 114 1043
spec 13728 20 13729
spec 13710 0 13730
mp 13694 1043 1043
intro 13732
intro 13733
mp 13697 13731 13734
intro 13735
dne 13736
= 0 137
refl 28
law 13739
subst 13738 28 8 1043 13740
subst 10767 8 28 13741 1043
mp 13693 13737 13742
mp 13677 13685 13743
mp 194 13744 1043
mp 9149 13673 13745
mp 13615 13639 13746
= 137 0
imp 13748 13623
spec 112 28 1043
spec 13749 8 13750
mp 107 13751 1043
mp 13611 13747 13752
intro 13753
imp 11822 11655
spec 191 20 1043
spec 13755 8 13756
mp 13479 13757 1043
= 4250 0
= 4250 115
refl 4395
law 13761
subst 13760 1 0 12525 13762
subst 13759 28 8 1043 13763
= 0 4250
subst 13765 4395 20 4397 13762
subst 2762 4395 8 13764 13766
mp 40 13758 13767
intro 13768
mp 194 13754 13769
mp 13607 1043 13770
intro 13771
gen 13772
mp 109 13602 13773
intro 13774
dne 13775
intro 13776
intro 13777
gen 13778
gen 13779
gen 13780
mp 365 13579 13781
intro 13782
+ 1 309
= 318 13784
imp 13785 86
all 13786
imp 13787 86
imp 13788 86
all 13789
imp 13790 86
+ 1 284
= 13446 13792
imp 13793 86
all 13794
imp 13795 86
imp 13796 86
all 13797
imp 13798 86
imp 13799 13677
spec 277 20 1043
spec 13800 0 13801
+ 339 307
+ 4250 309
= 13803 13804
imp 13805 86
all 13806
imp 13807 86
imp 13808 86
all 13809
imp 13810 86
+ 283 281
+ 4395 284
= 13812 13813
imp 13814 86
all 13815
imp 13816 86
imp 13817 86
all 13818
imp 13819 86
= 397 13792
imp 13821 86
all 13822
imp 13823 86
imp 13824 86
all 13825
imp 13826 86
imp 13820 13827
+ 279 674
+ 283 676
= 13829 13830
imp 13831 86
all 13832
imp 13833 86
imp 13834 86
all 13835
imp 13836 86
= 10902 11164
imp 13838 86
all 13839
imp 13840 86
imp 13841 86
all 13842
imp 13843 86
imp 13837 13844
all 13845
+ 279 10431
+ 283 10499
= 13847 13848
imp 13849 86
all 13850
imp 13851 86
imp 13852 86
all 13853
imp 13854 86
= 10715 10966
imp 13856 86
all 13857
imp 13858 86
imp 13859 86
all 13860
imp 13861 86
imp 13855 13862
all 13863
all 13864
spec 305 20 1043
spec 13865 0 13866
spec 13846 1 13867
spec 13828 8 13868
+ 719 281
= 13870 398
imp 13871 86
all 13872
imp 13873 86
imp 13874 86
all 13875
imp 13876 86
= 0 4395
refl 3848
law 13879
subst 13878 3848 8 3850 13880
refl 11
law 13882
spec 13455 11 13466
mp 347 13884 1043
subst 13454 11 11 13883 13885
subst 13877 8 3848 13881 13886
mp 13811 13869 13887
mp 13791 13802 13888
intro 13889
mp 348 1043 13890
= 13803 319
imp 13892 86
all 13893
imp 13894 86
imp 13895 86
all 13896
imp 13897 86
+ 719 284
= 13446 13899
imp 13900 86
all 13901
imp 13902 86
imp 13903 86
all 13904
imp 13905 86
imp 13877 13906
spec 13464 11 13465
spec 13907 8 13908
+ 4319 284
= 13446 13910
imp 13911 86
all 13912
imp 13913 86
imp 13914 86
all 13915
imp 13916 86
imp 13827 13820
imp 13844 13837
all 13919
imp 13862 13855
all 13921
all 13922
spec 334 20 1043
spec 13923 0 13924
spec 13920 1 13925
spec 13918 8 13926
imp 13677 13799
spec 337 20 1043
spec 13928 0 13929
mp 256 13930 1043
mp 13791 13927 13931
subst 13917 11 11 13883 13932
subst 13877 3848 8 3850 13933
mp 13898 13909 13934
intro 13935
mp 349 13891 13936
intro 13937
gen 13938
gen 13939
gen 13940
mp 355 13783 13941
intro 13942
= 308 13784
imp 13944 86
all 13945
imp 13946 86
imp 13947 86
all 13948
imp 13949 86
+ 20 11335
= 13951 268
imp 13952 86
all 13953
imp 13954 86
spec 13948 1 1043
+ 1 73
= 11269 13957
spec 13953 0 1043
= 13951 0
= 150 0
+ 1 150
= 0 13962
= 13962 0
+ 1 11457
spec 6 11457 1043
= 13962 5
refl 13957
law 13968
subst 13967 73 11457 11464 13969
subst 13964 13965 11457 13966 13970
subst 13963 13957 11457 13971 13969
subst 13961 11457 13957 13972 11464
= 0 150
refl 73
law 13975
subst 13974 73 8 1043 13976
subst 545 73 13957 13973 13977
= 13951 28
refl 11269
law 13980
subst 13979 11268 1 11341 13981
subst 13960 3848 8 3850 13982
subst 13960 8 13957 13978 13983
mp 13958 13959 13984
intro 13985
mp 13955 13956 13986
intro 13987
mp 13950 1043 13988
intro 13989
gen 13990
mp 232 1043 13991
intro 13992
dne 13993
intro 13994
gen 13995
gen 13996
mp 338 13943 13997
intro 13998
+ 1249 674
+ 1168 676
= 14000 14001
imp 14002 86
all 14003
imp 14004 86
imp 14005 86
all 14006
imp 14007 86
+ 778 10431
+ 1307 10499
= 14009 14010
imp 14011 86
all 14012
imp 14013 86
imp 14014 86
all 14015
imp 14016 86
* 673 20
+ 1249 14018
= 14019 14001
imp 14020 86
all 14021
imp 14022 86
spec 14015 8 1043
spec 14021 0 1043
= 14019 0
+ 20 293
+ 280 14018
+ 114 14028
= 14029 0
+ 20 294
+ 114 10902
= 14032 0
+ 10454 283
+ 1168 674
= 0 14035
= 14035 0
+ 283 10454
+ 1168 10461
= 14039 0
+ 20 10542
+ 114 10497
+ 10461 115
= 14042 14043
+ 129 11
+ 8 130
= 14045 14046
all 14047
spec 37 20 1043
spec 14048 10454 14049
spec 14044 114 14050
+ 114 10454
+ 20 14052
+ 129 10461
+ 114 14054
= 14055 115
spec 13331 10454 13332
refl 14053
law 14058
subst 14056 14052 10542 14057 14059
+ 114 130
= 13603 14061
+ 9210 0
= 14063 14045
all 14064
spec 26 20 1043
spec 14065 114 14066
spec 14062 10454 14067
subst 14040 14053 14041 14060 14068
subst 14040 14041 14034 14051 14069
= 14035 13603
refl 285
law 14072
subst 14071 284 10454 10511 14073
subst 14037 14038 14034 14070 14074
subst 14036 285 14034 14075 14073
= 14032 115
= 10902 0
= 10902 130
refl 294
law 14080
subst 14079 284 10454 10511 14081
subst 14078 14052 10542 14057 14082
refl 14031
law 14084
subst 14077 294 10542 14083 14085
subst 14033 14041 14034 14051 14086
subst 14033 14034 285 14076 14087
= 14029 115
refl 14027
law 14090
subst 14089 293 294 1043 14091
subst 14030 14031 285 14088 14092
* 8 280
+ 14094 279
= 0 14029
+ 14094 129
+ 20 14097
* 20 673
+ 14099 0
+ 114 14100
+ 14099 115
= 14101 14102
spec 14048 14094 14049
spec 14103 129 14104
= 14028 0
+ 129 14094
spec 10480 14094 10481
= 14028 4324
spec 10509 8 10510
refl 293
law 14111
subst 14109 281 14094 14110 14112
subst 14106 14107 14097 14108 14113
subst 14089 293 14097 14114 14091
subst 14030 14098 14095 14105 14115
subst 14096 14027 14095 14116 14091
+ 279 14094
+ 1249 14099
= 14119 0
+ 20 14107
+ 280 14099
+ 114 14122
= 14123 115
refl 14121
law 14125
subst 14124 14107 14097 14108 14126
+ 1249 0
+ 114 4324
= 14128 14129
spec 14065 129 14066
spec 14130 14094 14131
subst 14120 14121 14098 14127 14132
subst 14120 14098 14095 14105 14133
= 14019 14128
refl 282
law 14136
subst 14135 281 14094 14110 14137
subst 14026 14118 14095 14134 14138
subst 14026 14095 14027 14117 14139
subst 14026 14027 285 14093 14140
mp 286 14025 14141
intro 14142
mp 14023 14024 14143
intro 14144
mp 14017 1043 14145
intro 14146
gen 14147
mp 297 1043 14148
intro 14149
dne 14150
mp 14008 1043 14151
intro 14152
gen 14153
mp 300 1043 14154
intro 14155
dne 14156
intro 14157
gen 14158
gen 14159
gen 14160
gen 14161
mp 335 13999 14162
intro 14163
= 397 13447
imp 14165 86
all 14166
imp 14167 86
imp 14168 86
all 14169
imp 14170 86
= 10902 10768
imp 14172 86
all 14173
imp 14174 86
imp 14175 86
all 14176
imp 14177 86
spec 14176 0 1043
= 310 308
spec 14166 8 1043
+ 129 11393
= 0 14182
refl 308
law 14184
subst 14183 308 310 1043 14185
mp 14180 14181 14186
intro 14187
mp 14168 14179 14188
intro 14189
mp 14178 1043 14190
intro 14191
gen 14192
mp 313 1043 14193
intro 14194
dne 14195
mp 14171 1043 14196
intro 14197
gen 14198
mp 316 1043 14199
intro 14200
dne 14201
intro 14202
gen 14203
gen 14204
gen 14205
mp 330 14164 14206
intro 14207
= 14028 677
imp 14209 86
all 14210
imp 14211 86
spec 10915 8 1043
spec 14210 0 1043
= 14027 14031
+ 0 14028
+ 0 10902
= 14216 14217
= 14028 10902
imp 14218 14219
+ 0 12962
= 14221 16
= 12962 8
imp 14222 14223
all 14224
spec 49 293 1043
spec 14225 294 14226
spec 14220 20 14227
= 0 14032
subst 14229 14031 14034 14087 14085
subst 14037 14034 14031 14230 14075
subst 14026 285 14031 14231 1043
= 0 14019
subst 14233 282 14095 14139 14137
subst 14030 14095 282 14234 14116
subst 14030 282 14031 14232 14235
mp 14215 14228 14236
mp 295 14214 14237
intro 14238
mp 14212 14213 14239
intro 14240
mp 10917 1043 14241
intro 14242
gen 14243
mp 288 1043 14244
intro 14245
dne 14246
mp 684 1043 14247
intro 14248
gen 14249
mp 291 1043 14250
intro 14251
dne 14252
intro 14253
gen 14254
gen 14255
gen 14256
gen 14257
mp 306 14208 14258
intro 14259
= 309 114
imp 14261 86
all 14262
imp 14263 86
+ 114 148
= 309 14265
imp 14266 86
all 14267
imp 14268 86
= 309 148
imp 14270 86
all 14271
imp 14272 86
= 284 9210
imp 14274 86
all 14275
imp 14276 86
= 284 129
imp 14278 86
all 14279
imp 14280 86
imp 14277 14281
imp 13681 14282
= 676 21
imp 14284 86
all 14285
imp 14286 86
= 676 20
imp 14288 86
all 14289
imp 14290 86
imp 14287 14291
imp 13722 14292
all 14293
spec 265 114 1043
spec 14294 20 14295
spec 14283 150 14296
= 150 150
spec 14271 8 1043
refl 150
law 14300
mp 14298 14299 14301
intro 14302
mp 14273 14297 14303
= 244 267
spec 14267 0 1043
= 307 0
= 0 14265
refl 267
law 14309
subst 14308 267 268 1043 14310
+ 1 307
= 0 14312
= 14312 0
+ 1 11461
spec 6 11461 1043
= 14312 5
* 0 129
= 309 14318
spec 69 114 1043
spec 14319 0 14320
refl 268
law 14322
subst 14317 244 11461 14321 14323
subst 14314 14315 11461 14316 14324
subst 14313 268 11461 14325 14323
subst 14307 11461 268 14326 14321
subst 14307 268 267 14311 14327
mp 14305 14306 14328
intro 14329
mp 14269 14304 14330
mp 14264 1043 14331
intro 14332
gen 14333
mp 271 1043 14334
intro 14335
dne 14336
mp 248 1043 14337
intro 14338
gen 14339
mp 274 1043 14340
intro 14341
dne 14342
intro 14343
gen 14344
gen 14345
mp 278 14260 14346
intro 14347
= 244 1305
imp 14349 86
all 14350
imp 14351 86
= 309 20
imp 14353 86
all 14354
imp 14355 86
= 309 21
imp 14357 86
all 14358
imp 14359 86
imp 14360 13677
imp 14356 14361
= 284 20
imp 14363 86
all 14364
imp 14365 86
= 284 21
imp 14367 86
all 14368
imp 14369 86
imp 14370 13681
imp 14366 14371
all 14372
spec 260 20 1043
spec 14373 0 14374
spec 14362 8 14375
mp 256 14376 1043
spec 11470 0 11471
subst 13677 11 16 14378 1043
mp 14352 14377 14379
intro 14380
intro 14381
gen 14382
gen 14383
gen 14384
mp 266 14348 14385
intro 14386
= 309 339
imp 14388 86
all 14389
= 284 114
imp 14391 86
all 14392
imp 14393 86
+ 719 0
= 14395 129
imp 14396 86
all 14397
imp 14398 86
spec 89 129 1043
subst 13722 1 20 12565 14400
intro 14401
= 115 1
imp 14403 86
all 14404
imp 14405 86
spec 242 20 1043
= 13603 4301
imp 14408 86
all 14409
imp 14410 86
= 14063 3842
imp 14412 86
all 14413
imp 14414 86
= 130 1
imp 14416 86
all 14417
imp 14418 86
imp 14415 14419
= 10153 21
imp 14421 86
all 14422
imp 14423 86
= 4324 20
imp 14425 86
all 14426
imp 14427 86
imp 14424 14428
all 14429
spec 168 20 1043
spec 14430 1 14431
spec 14420 114 14432
= 14395 4301
imp 14434 86
all 14435
imp 14436 86
= 13603 719
imp 14438 86
all 14439
imp 14440 86
= 9190 1134
imp 14442 86
all 14443
imp 14444 86
+ 1134 0
= 14446 8
imp 14447 86
all 14448
imp 14449 86
imp 14450 13627
imp 14445 14451
spec 13636 339 13637
spec 14452 3395 14453
= 283 339
= 1168 0
imp 14456 13627
spec 112 283 1043
spec 14457 339 14458
= 0 719
spec 13331 20 13332
subst 14460 339 283 14461 10682
mp 14455 14459 14462
mp 14441 14454 14463
= 130 4301
imp 14465 86
all 14466
imp 14467 86
= 14446 280
imp 14469 86
all 14470
imp 14471 86
imp 13651 14450
imp 14472 14473
+ 717 0
= 14475 20
imp 14476 86
all 14477
imp 14478 86
= 14475 8
imp 14480 86
all 14481
imp 14482 86
imp 110 14483
imp 14479 14484
all 14485
spec 127 339 1043
spec 14486 114 14487
spec 14474 3395 14488
mp 14399 14489 1043
= 114 3395
imp 2768 13651
spec 112 114 1043
spec 14492 3395 14493
= 0 4301
refl 3395
law 14496
subst 14495 3395 114 4237 14497
mp 14491 14494 14498
mp 14468 14490 14499
mp 14437 14464 14500
mp 14411 14433 14501
mp 14406 14407 14502
mp 459 14402 14503
intro 14504
= 11631 129
imp 14506 86
all 14507
imp 14508 86
= 14395 281
imp 14510 86
all 14511
imp 14512 86
= 14446 14018
imp 14514 86
all 14515
imp 14516 86
+ 14018 0
= 14518 8
imp 14519 86
all 14520
imp 14521 86
imp 14522 14450
imp 14517 14523
spec 14486 309 14487
spec 14524 114 14525
= 339 309
imp 10674 14450
spec 112 339 1043
spec 14528 309 14529
= 0 281
refl 309
law 14532
subst 14531 309 339 1043 14533
mp 14527 14530 14534
mp 14513 14526 14535
= 11394 129
imp 14537 86
all 14538
imp 14539 86
= 11631 11393
imp 14541 86
all 14542
imp 14543 86
* 673 114
= 14518 14545
imp 14546 86
all 14547
imp 14548 86
+ 14545 0
= 14550 8
imp 14551 86
all 14552
imp 14553 86
imp 14554 14522
imp 14549 14555
+ 12961 0
= 14557 20
imp 14558 86
all 14559
imp 14560 86
= 14557 8
imp 14562 86
all 14563
imp 14564 86
imp 110 14565
imp 14561 14566
all 14567
spec 127 309 1043
spec 14568 307 14569
spec 14556 114 14570
= 1105 673
imp 14572 86
all 14573
imp 14574 86
= 14518 674
imp 14576 86
all 14577
imp 14578 86
imp 110 14579
imp 14575 14580
= 1121 786
imp 14582 86
all 14583
imp 14584 86
+ 12969 0
= 14586 10431
imp 14587 86
all 14588
imp 14589 86
imp 110 14590
imp 14585 14591
all 14592
= 1139 114
imp 14594 86
all 14595
imp 14596 86
+ 12966 0
= 14598 150
imp 14599 86
all 14600
imp 14601 86
imp 110 14602
imp 14597 14603
all 14604
all 14605
spec 159 129 1043
spec 14606 129 14607
spec 14593 0 14608
spec 14581 8 14609
spec 94 129 1043
mp 13661 14610 14611
mp 206 14612 13565
mp 14544 14571 14613
= 307 114
= 11393 0
imp 14616 14554
spec 112 307 1043
spec 14617 114 14618
mp 14615 14619 1043
mp 14540 14614 14620
mp 14509 14536 14621
mp 14399 14505 14622
mp 14394 1043 14623
intro 14624
= 676 129
imp 14626 86
all 14627
imp 14628 86
spec 14627 0 1043
= 13447 719
+ 0 674
= 14632 10602
= 674 129
imp 14633 14634
+ 0 12969
= 14636 16
= 12969 8
imp 14637 14638
all 14639
spec 49 284 1043
spec 14640 114 14641
spec 14635 129 14642
= 675 0
+ 11393 284
+ 14545 674
= 14646 0
* 280 28
* 673 137
= 14649 0
= 14649 676
refl 14648
law 14652
subst 14651 28 8 1043 14653
subst 14650 281 719 1043 14654
= 0 14649
* 673 115
+ 14545 676
= 14657 14658
* 786 11
+ 10431 10499
= 14660 14661
all 14662
spec 77 280 1043
spec 14663 20 14664
spec 14659 0 14665
subst 14656 14648 14645 14666 14653
subst 14647 14648 719 14655 14667
= 675 14632
= 0 14545
refl 11393
law 14671
subst 14670 11393 129 1043 14672
refl 13447
law 14674
subst 14669 129 11393 14673 14675
subst 14644 14645 719 14668 14676
mp 14631 14643 14677
mp 14391 14630 14678
intro 14679
mp 14629 1043 14680
intro 14681
gen 14682
mp 109 1043 14683
intro 14684
dne 14685
mp 14394 1043 14686
intro 14687
mp 202 14625 14688
intro 14689
dne 14690
mp 14394 1043 14691
intro 14692
gen 14693
mp 14390 1043 14694
intro 14695
dne 14696
mp 14356 1043 14697
intro 14698
gen 14699
mp 247 1043 14700
intro 14701
dne 14702
intro 14703
intro 14704
gen 14705
gen 14706
gen 14707
mp 261 14387 14708
intro 14709
spec 216 0 1043
spec 215 1 14711
mp 241 14712 1043
mp 99 14713 12458
intro 14714
gen 14715
mp 243 14710 14716
intro 14717
= 10443 20
imp 14719 86
all 14720
imp 14721 86
= 115 150
imp 14723 86
all 14724
imp 14725 86
= 130 148
imp 14727 86
all 14728
imp 14729 86
= 149 8
imp 14731 86
all 14732
imp 14733 86
imp 14734 9149
imp 14730 14735
imp 110 13651
imp 14428 14737
all 14738
spec 127 20 1043
spec 14739 73 14740
spec 14736 8 14741
= 130 307
imp 14743 86
all 14744
imp 14745 86
imp 222 14746
spec 228 20 1043
spec 14747 0 14748
mp 222 14749 12463
mp 14726 14742 14750
imp 13961 14734
spec 112 73 1043
spec 14752 8 14753
mp 230 14754 1043
mp 14722 14751 14755
intro 14756
= 150 244
subst 14758 0 1 1043 13976
subst 13961 11268 1 11341 14759
subst 545 73 1 14760 13977
mp 460 1043 14761
intro 14762
mp 194 14757 14763
mp 119 1043 14764
intro 14765
gen 14766
mp 232 1043 14767
intro 14768
dne 14769
intro 14770
intro 14771
gen 14772
gen 14773
mp 237 14718 14774
intro 14775
* 20 54
+ 14777 0
= 14778 72
imp 14779 86
all 14780
imp 14781 86
= 28 14777
imp 14783 86
all 14784
imp 14785 86
* 114 54
= 115 14787
imp 14788 86
all 14789
imp 14790 86
+ 14787 0
= 14792 8
imp 14793 86
all 14794
imp 14795 86
imp 14796 123
imp 14791 14797
* 8 54
spec 13596 14799 13597
spec 14798 62 14800
= 8 14799
spec 13567 14799 13568
= 0 14777
spec 56 8 1043
refl 14799
law 14806
subst 14804 14799 8 14805 14807
mp 14802 14803 14808
mp 14786 14801 14809
= 28 20
imp 14811 86
all 14812
imp 14813 86
= 14792 150
imp 14815 86
all 14816
imp 14817 86
imp 222 14818
imp 13643 14819
= 149 307
imp 14821 86
all 14822
imp 14823 86
imp 110 14824
imp 13647 14825
all 14826
= 11394 150
imp 14828 86
all 14829
imp 14830 86
imp 110 14831
imp 11870 14832
all 14833
all 14834
spec 159 8 1043
spec 14835 8 14836
spec 14827 54 14837
spec 14820 0 14838
spec 94 8 1043
mp 14814 14839 14840
mp 222 14841 1043
mp 14782 14810 14842
intro 14843
gen 14844
gen 14845
mp 229 14776 14846
intro 14847
spec 13423 0 13424
spec 13481 8 14849
imp 546 12047
imp 123 14851
spec 212 8 1043
spec 14852 0 14853
mp 110 14854 1043
mp 189 14855 1043
mp 188 14850 14856
mp 206 14857 1043
mp 13506 13507 14858
intro 14859
dne 14860
intro 14861
intro 14862
gen 14863
gen 14864
mp 217 14848 14865
intro 14866
mp 194 12918 1043
= 503 114
imp 14869 86
all 14870
imp 14871 86
spec 14870 0 1043
+ 502 8
= 14874 0
= 0 135
refl 137
law 14877
subst 14876 137 20 1043 14878
subst 557 20 137 14879 12564
= 14874 130
+ 54 10679
+ 114 195
+ 129 9
= 0 14884
= 14884 0
+ 114 218
+ 54 8
+ 129 14888
= 14889 0
+ 54 115
+ 54 9210
= 14892 218
spec 13331 0 13332
refl 14891
law 14895
subst 14893 115 10679 14894 14896
+ 129 218
+ 54 130
= 14898 14899
+ 280 11
+ 8 4324
= 14901 14902
all 14903
spec 37 114 1043
spec 14904 54 14905
spec 14900 0 14906
subst 14890 14891 14882 14897 14907
= 14884 130
refl 14883
law 14910
subst 14909 195 218 10670 14911
subst 14886 14887 14882 14908 14912
subst 14885 14883 14882 14913 14911
+ 1907 0
+ 54 129
+ 14916 8
= 14917 0
+ 14916 0
= 14919 14899
+ 14888 0
+ 54 11
= 14921 14922
all 14923
spec 26 54 1043
spec 14924 114 14925
spec 14920 0 14926
subst 14918 14891 14882 14897 14927
= 14874 16
= 502 0
+ 114 54
spec 13331 54 13332
+ 129 54
= 0 14933
= 14933 0
s 4250
s 4319
= 14937 195
refl 14936
law 14939
subst 14938 4250 114 4252 14940
addS 114 1
law 14942
subst 14935 14936 426 14941 14943
refl 14931
law 14945
subst 14934 14931 426 14944 14946
subst 14930 14931 1907 14932 14947
refl 524
law 14949
subst 14929 426 1907 14948 14950
subst 14875 14915 14882 14928 14951
subst 14875 14882 14883 14914 14952
subst 14881 195 8 12592 14953
subst 14875 137 20 14880 14954
mp 13476 14873 14955
intro 14956
mp 14872 1043 14957
intro 14958
gen 14959
mp 198 14868 14960
intro 14961
dne 14962
mp 13479 1043 14963
intro 14964
= 114 115
subst 14966 1 0 12525 13766
subst 2762 28 8 1043 14967
mp 40 1043 14968
intro 14969
dne 14970
mp 13479 1043 14971
intro 14972
mp 194 14965 14973
intro 14974
dne 14975
mp 13479 1043 14976
intro 14977
gen 14978
mp 109 1043 14979
intro 14980
dne 14981
intro 14982
intro 14983
gen 14984
gen 14985
mp 213 14867 14986
intro 14987
= 11 170
imp 14989 86
all 14990
imp 14991 86
imp 697 14992
all 14993
imp 208 14994
all 14995
imp 99 86
imp 14997 241
all 14998
ind 208
mp 99 1043 12458
intro 15001
dne 15002
intro 15003
gen 15004
mp 14999 15000 15005
= 28 426
imp 15007 86
all 15008
imp 15009 86
= 11 502
imp 15011 86
all 15012
imp 15013 86
spec 177 0 1043
spec 176 20 15015
imp 9149 86
imp 15017 11895
spec 15018 0 1043
imp 9149 11850
spec 177 20 1043
spec 15020 0 15021
mp 123 15022 1043
subst 11822 195 8 12592 15023
mp 13479 1043 15024
intro 15025
mp 13542 15019 15026
mp 13383 15016 15027
subst 15014 195 8 12592 15028
mp 15010 1043 15029
intro 15030
gen 15031
mp 198 14868 15032
intro 15033
dne 15034
mp 14992 1043 15035
intro 15036
= 11 426
imp 15038 86
all 15039
imp 15040 86
spec 99 9 1043
subst 15041 1 0 12525 15042
mp 14992 1043 15043
intro 15044
mp 194 15037 15045
intro 15046
dne 15047
intro 15048
gen 15049
intro 15050
gen 15051
mp 14996 15006 15052
mp 209 14988 15053
intro 15054
= 195 1
imp 15056 86
= 9 195
imp 15058 86
all 15059
imp 15060 86
imp 15057 15061
imp 200 15062
all 15063
imp 8996 86
= 1 195
imp 15066 86
all 15067
imp 15068 86
imp 15065 15069
ind 200
mp 8996 1043 9002
intro 15072
dne 15073
intro 15074
mp 15070 15071 15075
= 195 195
spec 15059 0 1043
refl 195
law 15079
mp 15077 15078 15080
intro 15081
intro 15082
intro 15083
gen 15084
mp 15064 15076 15085
mp 201 15055 15086
intro 15087
mp 188 14850 1043
spec 112 0 1043
spec 111 8 15090
mp 773 15091 11196
mp 206 15089 15092
mp 13506 13507 15093
intro 15094
intro 15095
gen 15096
gen 15097
mp 192 15088 15098
intro 15099
nz 0
law 15101
+ 8 195
= 15103 3848
+ 0 9
= 15105 2
= 9 1
imp 15106 15107
+ 0 170
= 15109 16
= 170 8
imp 15110 15111
all 15112
spec 49 195 1043
spec 15113 1 15114
spec 15108 8 15115
+ 20 9
= 15117 0
+ 170 8
= 15119 0
subst 15120 8 3848 13881 1043
+ 54 16
= 0 15119
+ 5375 8
= 15124 0
+ 54 21
= 15126 218
refl 14922
law 15128
subst 15127 11 16 14378 15129
+ 5375 0
+ 54 28
= 15131 15132
spec 14924 8 14925
spec 15133 0 15134
subst 15125 14922 15122 15130 15135
= 15119 16
spec 11470 54 11471
+ 20 54
= 0 15139
= 15139 0
s 4395
= 15142 195
refl 10659
law 15144
subst 15143 3848 8 3850 15145
addS 8 1
law 15147
subst 15141 10659 9 15146 15148
refl 10655
law 15150
subst 15140 10655 9 15149 15151
subst 12799 10655 14888 15138 15152
refl 10
law 15154
subst 15137 9 14888 15153 15155
subst 15120 14921 15122 15136 15156
subst 15123 10 15122 15157 15155
+ 8 218
+ 20 14888
= 15160 0
+ 20 218
= 15162 15132
+ 114 11
+ 8 115
= 15164 15165
all 15166
spec 37 8 1043
spec 15167 54 15168
spec 15163 0 15169
subst 15161 14922 15122 15130 15170
= 15117 28
refl 15103
law 15173
subst 15172 195 218 10670 15174
subst 15118 15159 15122 15171 15175
subst 15118 15122 10 15158 15176
subst 15118 10 3848 15121 15177
mp 15104 15116 15178
mp 15056 15102 15179
mp 86 1043 15180
intro 15181
gen 15182
mp 181 1043 15183
intro 15184
dne 15185
intro 15186
gen 15187
mp 184 15100 15188
intro 15189
spec 11884 0 1043
+ 426 8
= 15192 195
subst 584 8 28 13741 10389
= 15192 0
+ 54 45
s 28
s 137
= 0 15198
= 15198 0
+ 45 54
+ 373 54
= 15202 0
+ 0 5375
= 15159 14922
spec 37 0 1043
spec 36 54 15206
spec 15205 20 15207
+ 0 15139
+ 8 14931
= 15210 11
spec 13048 54 13049
refl 15209
law 15213
subst 15211 15139 5375 15212 15214
= 13508 15165
spec 26 0 1043
spec 25 20 15217
spec 15216 54 15218
subst 15203 15209 15204 15215 15219
subst 15203 15204 15196 15208 15220
s 45
= 0 15202
+ 45 1
s 15224
+ 373 1
s 15226
= 15227 195
add0 45
law 15229
refl 15225
law 15231
subst 15228 15224 45 15230 15232
addS 45 1
law 15234
subst 15203 15225 15222 15233 15235
refl 15201
law 15237
subst 15223 15201 15222 15236 15238
= 15198 195
refl 15197
law 15241
subst 15240 28 45 13050 15242
subst 15200 15222 15201 15239 15243
subst 15200 15201 15196 15221 15244
subst 15199 15197 15196 15245 15242
+ 1907 8
= 15247 0
+ 54 137
= 15249 218
refl 15132
law 15251
subst 15250 28 45 13050 15252
= 14915 14891
spec 14924 20 14925
spec 15254 0 15255
subst 15248 15132 15196 15253 15256
= 15192 16
= 426 0
= 0 14931
= 14931 0
= 14936 195
refl 15142
law 15263
subst 15262 4395 20 4397 15264
addS 20 1
law 15266
subst 15261 15142 170 15265 15267
refl 15139
law 15269
subst 15260 15139 170 15268 15270
subst 15259 15139 5375 15212 15271
refl 171
law 15273
subst 15258 170 5375 15272 15274
subst 15195 15131 15196 15257 15275
subst 15195 15196 15197 15246 15276
subst 15193 28 8 15194 15277
mp 172 15191 15278
intro 15279
mp 11886 1043 15280
intro 15281
gen 15282
mp 109 1043 15283
intro 15284
dne 15285
intro 15286
gen 15287
gen 15288
mp 178 15190 15289
intro 15290
spec 132 0 1043
+ 115 8
= 15293 21
= 14063 115
= 9210 114
imp 15295 15296
= 10296 11
= 1159 8
imp 15298 15299
all 15300
spec 43 115 1043
spec 15301 20 15302
spec 15297 8 15303
+ 9210 20
= 15305 0
+ 0 373
+ 135 8
= 0 15308
= 15308 0
+ 279 8
= 15311 0
+ 8 10679
spec 15167 0 15168
spec 35 114 15314
+ 20 9210
= 15316 28
refl 15165
law 15318
subst 15317 115 10679 14894 15319
+ 20 130
= 13517 15321
= 161 15164
all 15323
spec 26 8 1043
spec 15324 114 15325
spec 15322 0 15326
subst 15312 15165 15313 15320 15327
subst 15312 15313 15307 15315 15328
= 15308 16
refl 161
law 15331
subst 15330 137 373 13333 15332
subst 15310 13508 15307 15329 15333
subst 15309 161 15307 15334 15332
+ 10679 8
+ 13388 20
= 15337 0
+ 0 137
+ 8 135
= 15340 11
refl 15339
law 15342
subst 15341 137 373 13333 15343
+ 13388 0
= 15345 14046
spec 25 114 15217
spec 15346 8 15347
subst 15338 15339 15307 15344 15348
= 15305 45
refl 15293
law 15351
subst 15350 115 10679 14894 15352
subst 15306 15336 15307 15349 15353
subst 15306 15307 161 15335 15354
subst 15306 161 21 1043 15355
mp 15294 15304 15356
mp 116 15292 15357
intro 15358
mp 134 1043 15359
intro 15360
gen 15361
mp 164 1043 15362
intro 15363
dne 15364
intro 15365
gen 15366
gen 15367
gen 15368
mp 169 15291 15369
intro 15370
* 280 114
+ 15372 0
= 15373 148
imp 15374 86
all 15375
imp 15376 86
* 673 129
+ 15378 0
= 15379 15372
imp 15380 86
all 15381
imp 15382 86
* 8 114
+ 15384 309
+ 15372 15385
= 15386 148
spec 15381 15385 1043
* 20 129
+ 15389 67
+ 15378 15390
= 15391 11461
= 0 1176
refl 1291
law 15394
subst 15393 1291 129 1043 15395
subst 10874 129 1291 15396 12015
* 1176 8
+ 15389 15398
+ 15378 15399
* 1176 0
= 15400 15401
= 0 9210
refl 115
law 15404
subst 15403 115 20 1043 15405
subst 557 20 115 15406 12564
= 15400 0
* 114 280
+ 15384 15409
+ 10454 15410
+ 67 15411
* 1291 115
* 1176 9210
= 0 15414
= 15414 0
* 13395 10679
+ 20 673
* 15418 13388
= 15419 0
+ 67 15384
+ 10454 15409
+ 15421 15422
* 8 20
+ 15424 15389
* 129 673
+ 10461 15426
+ 15425 15427
= 15428 0
+ 15384 15422
+ 67 15430
+ 15389 15427
+ 15424 15432
+ 15424 0
= 15433 15434
+ 15389 10497
+ 15389 0
+ 10461 15437
= 15436 15438
+ 15409 11
+ 15409 0
+ 8 15441
= 15440 15442
all 15443
spec 37 15384 1043
spec 15444 10454 15445
spec 15439 15409 15446
refl 15431
law 15448
subst 15435 15430 15411 15447 15449
+ 15425 0
+ 15424 15437
= 15451 15452
* 20 114
+ 15454 8
+ 15455 0
+ 15454 11
= 15456 15457
all 15458
spec 26 67 1043
spec 15459 15384 15460
spec 15453 15422 15461
subst 15429 15431 15412 15450 15462
* 8 10679
* 280 10679
+ 15464 15465
* 20 13388
* 673 13388
+ 15467 15468
= 15469 0
+ 15421 15465
+ 15425 15468
= 15472 15451
= 15468 0
+ 284 15372
+ 674 15378
= 15476 0
+ 10454 15372
+ 10461 15378
= 15479 10497
spec 10509 114 10510
refl 15478
law 15482
subst 15480 15372 15409 15481 15483
+ 0 15378
= 15476 15485
refl 15475
law 15487
subst 15486 284 10454 10511 15488
subst 15477 15478 15422 15484 15489
* 673 11
+ 674 676
= 15491 15492
spec 14663 0 14664
spec 15493 114 15494
subst 15474 15475 15422 15490 15495
refl 15471
law 15497
subst 15473 15465 15422 15496 15498
+ 0 15468
= 15469 15500
= 15467 0
+ 62 15384
+ 72 15389
+ 0 15389
= 15504 15505
= 73 11457
spec 69 8 1043
spec 15507 0 15508
refl 15503
law 15510
subst 15506 62 67 15509 15511
* 114 11
+ 150 244
= 15513 15514
all 15515
spec 77 8 1043
spec 15516 0 15517
spec 75 114 15518
subst 15502 15503 15421 15512 15519
refl 15466
law 15521
subst 15501 15464 15421 15520 15522
subst 15470 15471 15423 15499 15523
* 15418 0
+ 73 676
= 15525 15526
* 137 0
+ 244 62
= 15528 15529
all 15530
spec 83 8 1043
spec 15531 280 15532
spec 15527 10679 15533
subst 15420 15466 15423 15524 15534
subst 15420 15423 15412 15463 15535
* 13395 115
* 15418 9210
= 15538 15525
refl 15537
law 15540
subst 15539 115 10679 14894 15541
* 0 9210
= 15414 15543
spec 13116 8 13117
refl 15413
law 15546
subst 15544 1291 13395 15545 15547
subst 15416 15537 15417 15542 15548
subst 15416 15417 15412 15536 15549
subst 15415 15413 15412 15550 15547
+ 10454 15384
+ 67 15552
+ 15409 15553
+ 10461 15389
+ 15424 15555
+ 15426 15556
= 15557 0
+ 15409 15552
+ 67 15559
+ 15426 15555
+ 15424 15561
= 15562 15434
= 15561 0
+ 15409 15384
+ 10454 15565
+ 15426 15389
+ 10461 15567
= 15568 10497
+ 15426 0
+ 0 15426
= 15570 15571
spec 18 15409 1043
spec 15572 15384 15573
refl 15566
law 15575
subst 15569 15565 15410 15574 15576
+ 15426 10497
+ 10461 15570
= 15578 15579
* 280 786
+ 15581 11
+ 15581 0
+ 8 15583
= 15582 15584
all 15585
spec 37 15409 1043
spec 15586 10454 15587
spec 15580 15384 15588
subst 15564 15566 15411 15577 15589
refl 15560
law 15591
subst 15563 15559 15411 15590 15592
+ 15426 15434
+ 15424 15570
= 15594 15595
spec 15586 67 15587
spec 15596 15552 15597
subst 15558 15560 15412 15593 15598
* 1291 0
+ 15384 15600
+ 15409 15601
+ 15426 15399
= 15603 15570
= 15399 0
+ 67 10454
+ 15384 15606
+ 15424 10461
+ 15389 15608
= 15609 0
+ 15384 10454
+ 67 15611
+ 15389 10461
+ 15424 15613
= 15614 15434
= 15437 15505
spec 18 15384 1043
spec 15616 10454 15617
refl 15612
law 15619
subst 15615 15611 15552 15618 15620
+ 15389 15434
= 15622 15452
spec 15444 67 15445
spec 15623 10454 15624
subst 15610 15612 15553 15621 15625
= 15399 15437
= 15398 0
* 13395 0
* 15418 8
= 15630 0
+ 62 284
+ 72 674
= 15633 0
+ 67 284
+ 15424 674
= 15636 15434
refl 15635
law 15638
subst 15637 284 10454 10511 15639
= 15633 14632
refl 15632
law 15642
subst 15641 62 67 15509 15643
subst 15634 15635 15606 15640 15644
spec 15527 0 15533
subst 15631 15632 15606 15645 15646
= 15398 67
refl 15600
law 15649
subst 15648 1291 13395 15545 15650
subst 15628 15629 15606 15647 15651
refl 15601
law 15653
subst 15627 15600 15606 15652 15654
subst 15605 15607 15553 15626 15655
refl 15602
law 15657
subst 15604 15601 15553 15656 15658
+ 0 15399
= 15400 15660
+ 15372 15601
refl 15662
law 15663
subst 15661 15372 15409 15481 15664
subst 15408 15602 15554 15659 15665
subst 15408 15554 15412 15599 15666
subst 15408 15412 15413 15551 15667
subst 15402 115 20 15407 15668
subst 15392 1291 129 15397 15669
mp 15387 15388 15670
intro 15671
mp 15383 1043 15672
intro 15673
gen 15674
mp 118 1043 15675
intro 15676
dne 15677
mp 15377 1043 15678
intro 15679
gen 15680
mp 133 1043 15681
intro 15682
dne 15683
intro 15684
intro 15685
gen 15686
gen 15687
gen 15688
gen 15689
mp 160 15371 15690
intro 15691
+ 280 114
+ 15693 0
= 15694 135
imp 15695 86
all 15696
imp 15697 86
+ 673 129
+ 15699 0
= 15700 15693
imp 15701 86
all 15702
imp 15703 86
+ 15693 11
= 15705 135
spec 15702 11 1043
+ 15699 21
= 15708 10679
= 15708 10168
= 15708 0
+ 8 1249
+ 0 15712
+ 1291 115
+ 1176 9210
= 0 15715
= 15715 0
+ 13395 10679
+ 15418 13388
= 15719 0
+ 0 1249
+ 8 15721
spec 35 1249 15314
+ 280 10679
+ 8 15724
+ 673 13388
+ 20 15726
= 15727 28
= 15726 0
+ 0 15693
+ 8 15699
= 15731 11
spec 13116 114 13117
refl 15730
law 15734
subst 15732 15693 1249 15733 15735
+ 786 11
+ 8 1121
= 15737 15738
all 15739
spec 37 280 1043
spec 15740 0 15741
spec 10578 114 15742
subst 15729 15730 15721 15736 15743
refl 15725
law 15745
subst 15728 15724 15721 15744 15746
+ 15418 0
+ 20 1105
= 15748 15749
spec 15324 280 15325
spec 15750 10679 15751
subst 15720 15725 15722 15747 15752
subst 15720 15722 15713 15723 15753
+ 13395 115
+ 15418 9210
= 15756 15748
refl 15755
law 15758
subst 15757 115 10679 14894 15759
+ 0 9210
= 15715 15761
refl 15714
law 15763
subst 15762 1291 13395 15545 15764
subst 15717 15755 15718 15760 15765
subst 15717 15718 15713 15754 15766
subst 15716 15714 15713 15767 15764
+ 1249 16
+ 778 1305
= 15770 0
+ 0 13395
+ 114 15772
+ 8 15418
+ 129 15774
= 15775 0
+ 114 13395
+ 0 15777
+ 129 15418
+ 8 15779
= 15780 11
+ 129 28
= 15782 15321
spec 14904 8 14905
spec 15783 280 15784
refl 15778
law 15786
subst 15781 15777 15712 15785 15787
spec 14904 0 14905
spec 14047 13395 15789
subst 15776 15778 15713 15788 15790
+ 280 16
+ 114 15792
+ 673 1305
+ 129 15794
= 15795 130
= 15794 0
+ 0 1291
+ 8 1176
= 15799 11
refl 15798
law 15801
subst 15800 1291 13395 15545 15802
spec 10578 8 15742
subst 15797 15798 15772 15803 15804
refl 15793
law 15806
subst 15796 15792 15772 15805 15807
+ 778 0
+ 129 1105
= 15809 15810
= 10153 14901
all 15812
spec 26 114 1043
spec 15813 280 15814
spec 15811 16 15815
subst 15771 15793 15773 15808 15816
subst 15771 15773 15713 15791 15817
+ 1249 11
+ 778 21
= 15820 15809
refl 15819
law 15822
subst 15821 11 16 14378 15823
+ 0 21
= 15708 15825
refl 15705
law 15827
subst 15826 15693 1249 15733 15828
subst 15711 15819 15769 15824 15829
subst 15711 15769 15713 15818 15830
subst 15711 15713 15714 15768 15831
subst 15710 115 20 15407 15832
subst 15709 1291 129 15397 15833
mp 15706 15707 15834
intro 15835
mp 15704 1043 15836
intro 15837
gen 15838
mp 118 1043 15839
intro 15840
dne 15841
mp 15698 1043 15842
intro 15843
gen 15844
mp 133 1043 15845
intro 15846
dne 15847
intro 15848
intro 15849
gen 15850
gen 15851
gen 15852
gen 15853
mp 147 15692 15854
intro 15855
= 14045 20
spec 11868 11 1043
+ 280 21
= 15859 0
= 15859 16
= 0 1159
refl 9210
law 15863
subst 15862 9210 114 1043 15864
refl 114
law 15866
subst 10847 114 9210 15865 15867
+ 0 13388
+ 1159 8
= 0 15870
= 15870 0
+ 13529 8
= 15873 0
+ 8 10602
spec 35 129 15314
+ 20 1291
= 15877 28
spec 10480 0 10481
refl 14046
law 15880
subst 15878 130 10602 15879 15881
+ 20 4324
= 13530 15883
spec 15324 129 15325
spec 15884 0 15885
subst 15874 14046 15875 15882 15886
subst 15874 15875 15869 15876 15887
= 15870 16
spec 10480 8 10481
refl 14063
law 15891
subst 15889 9210 13388 15890 15892
subst 15872 15345 15869 15888 15893
subst 15871 14063 15869 15894 15892
+ 129 16
+ 280 1305
= 15897 0
+ 8 1159
= 15899 11
refl 15761
law 15901
subst 15900 9210 13388 15890 15902
spec 10579 0 10580
spec 14903 8 15904
subst 15898 15761 15869 15903 15905
= 15859 4324
refl 14045
law 15908
subst 15907 11 16 14378 15909
subst 15860 15896 15869 15906 15910
subst 15860 15869 14063 15895 15911
subst 15861 9210 114 15868 15912
subst 15860 115 20 15407 15913
mp 15857 15858 15914
intro 15915
mp 11870 1043 15916
intro 15917
gen 15918
mp 118 1043 15919
intro 15920
dne 15921
mp 13593 1043 15922
intro 15923
gen 15924
mp 118 1043 15925
intro 15926
dne 15927
intro 15928
intro 15929
gen 15930
gen 15931
gen 15932
mp 128 15856 15933
intro 15934
= 3848 0
spec 108 1 1043
= 4395 0
subst 15938 8 0 1043 3850
mp 15936 15937 15939
intro 15940
intro 15941
gen 15942
gen 15943
mp 113 15935 15944
intro 15945
= 10652 195
spec 102 54 1043
= 0 9
subst 15949 195 218 10670 15080
subst 10657 218 195 15950 10654
mp 15947 15948 15951
intro 15952
gen 15953
mp 105 15946 15954
intro 15955
spec 97 0 1043
mp 6 15957 10637
intro 15958
gen 15959
mp 100 15956 15960
intro 15961
spec 92 1 1043
mp 3 15963 3723
intro 15964
gen 15965
mp 95 15962 15966
intro 15967
* 0 1
= 15969 1
spec 87 1 1043
mul0 0
law 15972
mp 15970 15971 15973
intro 15974
gen 15975
mp 90 15968 15976
intro 15977
* 339 8
= 15979 0
* 0 21
* 8 339
= 15982 0
+ 11457 67
+ 15384 15424
= 15985 0
+ 73 67
+ 150 15424
= 15988 10443
spec 69 0 1043
spec 68 8 15990
refl 15987
law 15992
subst 15989 67 62 15991 15993
+ 0 15424
= 15985 15995
spec 68 20 15990
refl 15984
law 15998
subst 15996 11457 73 15997 15999
subst 15986 15987 80 15994 16000
* 8 115
+ 15384 62
= 16002 16003
spec 77 0 1043
spec 76 20 16005
spec 16004 8 16006
subst 15983 15984 80 16001 16007
* 339 0
* 0 339
= 16009 16010
spec 69 21 1043
spec 16011 0 16012
subst 15980 15981 80 16008 16013
gen 16014
gen 16015
gen 16016
mp 84 15978 16017
intro 16018
* 20 15103
* 20 195
+ 72 16021
= 16020 16022
imp 75 16023
all 16024
* 8 2
+ 62 11276
= 16026 16027
ind 75
* 20 3848
= 16030 0
= 72 0
+ 62 1
+ 72 1
= 16034 445
= 0 11268
mul0 8
law 16037
refl 11276
law 16039
subst 16036 11276 1 16038 16040
refl 16033
law 16042
subst 16035 1 11276 16041 16043
= 0 16034
add0 62
law 16046
subst 16045 16033 62 16047 16043
subst 16032 16033 16027 16044 16048
= 16030 73
refl 16026
law 16051
subst 16050 2 0 3723 16052
subst 16031 62 16027 16049 16053
mp 16028 16029 16054
* 114 15117
= 16056 0
* 20 12
s 21
* 114 16059
= 16060 0
+ 71 20
* 114 21
+ 16063 114
= 16064 0
+ 74 20
+ 470 150
+ 16067 114
= 16068 0
+ 73 20
+ 72 16070
+ 150 114
+ 470 16072
= 16073 471
* 114 9
= 0 16075
mulS 20 0
law 16077
refl 16021
law 16079
subst 16076 16021 16070 16078 16080
refl 16071
law 16082
subst 16074 16070 16021 16081 16083
+ 16067 0
+ 470 10443
= 16085 16086
+ 11621 0
+ 529 11
= 16088 16089
all 16090
spec 26 72 1043
spec 16091 73 16092
spec 16087 20 16093
subst 16069 16071 16022 16084 16094
= 16064 10679
refl 16062
law 16097
subst 16096 71 74 1043 16098
subst 16065 16066 16022 16095 16099
mulS 20 11
law 16101
subst 16061 16062 16022 16100 16102
= 16056 244
addS 8 0
law 16105
refl 16020
law 16107
subst 16104 15103 12 16106 16108
subst 16057 16058 16022 16103 16109
intro 16110
gen 16111
mp 16025 16055 16112
gen 16113
gen 16114
mp 78 16019 16115
intro 16116
* 8 195
* 195 8
= 16118 16119
imp 68 16120
all 16121
= 15969 51
ind 68
= 11276 0
= 0 620
refl 51
law 16127
subst 16126 51 1 3869 16128
subst 16125 1 51 16129 15973
mp 16123 16124 16130
* 20 9
= 16132 0
+ 62 8
+ 72 20
= 16135 0
+ 67 8
* 9 20
= 0 16138
spec 65 0 1043
spec 64 8 16140
refl 16119
law 16142
subst 16139 16119 16137 16141 16143
= 16135 45
refl 16134
law 16146
subst 16145 62 67 1043 16147
subst 16136 16137 16119 16144 16148
mulS 8 0
law 16150
subst 16133 16134 16119 16149 16151
intro 16152
gen 16153
mp 16122 16131 16154
gen 16155
mp 70 16117 16156
intro 16157
* 9 195
+ 16118 195
= 16159 16160
imp 64 16161
all 16162
+ 15969 1
= 12730 16164
ind 64
= 12734 0
+ 11276 1
= 0 16168
add0 15969
law 16170
refl 16164
law 16172
subst 16169 16164 15969 16171 16173
= 0 11276
refl 15969
law 16176
subst 16175 15969 1 15973 16177
subst 6203 15969 16164 16174 16178
subst 16167 1 16164 16179 12738
mp 16165 16166 16180
* 170 9
= 16182 0
+ 11903 170
= 16184 0
+ 63 9
+ 72 8
+ 16187 170
= 16188 0
+ 63 8
s 16190
+ 16187 20
s 16192
= 16193 0
+ 16134 0
s 16195
+ 16135 8
s 16197
= 16198 0
+ 16134 195
+ 16135 9
= 16201 15105
= 0 16132
refl 16118
law 16204
subst 16203 16118 16134 16151 16205
refl 16200
law 16207
subst 16202 16134 16118 16206 16208
= 0 16201
addS 16134 0
law 16211
subst 16210 16200 16196 16212 16208
subst 16199 16200 16160 16209 16213
= 16193 195
+ 16187 0
+ 445 8
= 16216 16217
+ 11553 0
+ 471 8
= 16219 16220
all 16221
spec 32 62 1043
spec 16222 0 16223
spec 16218 8 16224
refl 16191
law 16226
subst 16215 16190 16195 16225 16227
subst 16194 16196 16160 16214 16228
addS 63 8
law 16230
subst 16189 16191 16160 16229 16231
= 16184 15109
subst 16233 61 63 1043 12869
subst 16185 16186 16160 16232 16234
mulS 9 0
law 16236
subst 16183 12867 16160 16235 16237
intro 16238
gen 16239
mp 16163 16181 16240
gen 16241
mp 66 16158 16242
intro 16243
* 54 195
= 16245 195
imp 59 16246
all 16247
* 54 1
= 16249 1
ind 59
mul0 54
law 16252
mp 16250 16251 16253
* 54 9
= 16255 0
+ 1385 54
= 16257 0
s 2354
+ 1385 1
s 16260
= 16261 0
s 58
s 1385
= 16264 195
refl 16263
law 16266
subst 16265 58 0 1043 16267
= 16261 195
add0 58
law 16270
refl 16259
law 16272
subst 16269 2354 58 16271 16273
subst 16262 16263 195 16268 16274
addS 58 1
law 16276
subst 16258 16259 195 16275 16277
mulS 54 0
law 16279
subst 16256 1890 195 16278 16280
intro 16281
gen 16282
mp 16248 16254 16283
mp 60 16244 16284
intro 16285
= 14799 0
+ 15969 0
+ 11276 8
= 16289 0
= 16289 16
refl 16288
law 16292
subst 16291 15969 1 15973 16293
subst 16290 5 0 10637 16294
mulS 0 1
law 16296
subst 16287 16288 0 16295 16297
gen 16298
mp 57 16286 16299
intro 16300
* 1 195
= 16302 1
imp 52 16303
all 16304
* 1 1
= 16306 1
ind 52
mul0 1
law 16309
mp 16307 16308 16310
* 1 9
= 16312 0
+ 620 1
= 16314 0
add0 51
law 16316
subst 16315 51 1 1043 16317
mulS 1 0
law 16319
subst 16313 2723 1 16318 16320
intro 16321
gen 16322
mp 16305 16311 16323
mp 53 16301 16324
intro 16325
= 115 28
imp 16327 11104
= 130 11
imp 16329 7660
all 16330
spec 43 20 1043
spec 16331 8 16332
spec 16328 0 16333
= 373 0
spec 17 8 10653
subst 16335 16 11 16336 1043
subst 13748 45 11 16337 13050
mp 39 16334 16338
intro 16339
gen 16340
gen 16341
gen 16342
mp 50 16326 16343
intro 16344
+ 20 195
= 16346 15103
imp 16347 40
imp 41 16348
all 16349
= 3848 2
imp 16351 106
ind 41
subst 15938 2 0 3723 1043
subst 545 3848 0 16354 13881
intro 16355
mp 16352 16353 16356
= 15197 12
inj 28 11
law 16359
+ 114 9
= 16361 0
subst 16362 15103 12 16106 1043
= 0 16361
addS 20 0
law 16365
refl 16346
law 16367
subst 16364 16346 15197 16366 16368
subst 15200 16346 12 16363 16369
mp 16358 16360 16370
mp 39 1043 16371
intro 16372
intro 16373
gen 16374
mp 16350 16357 16375
gen 16376
gen 16377
mp 44 16345 16378
intro 16379
+ 114 21
= 16381 0
+ 339 8
= 16383 0
+ 1305 0
+ 20 115
= 356 16386
spec 15324 20 15325
spec 16387 0 16388
= 16383 16
refl 22
law 16391
subst 16390 21 1305 13489 16392
subst 16384 16385 34 16389 16393
= 0 16383
+ 339 0
+ 114 28
= 16396 16397
spec 14065 8 14066
spec 16398 0 16399
subst 16395 22 23 16400 16392
subst 16382 22 34 16394 16401
gen 16402
gen 16403
gen 16404
mp 38 16380 16405
intro 16406
+ 20 16
+ 137 20
= 0 16409
spec 14065 0 14066
spec 15323 8 16411
refl 29
law 16413
subst 16410 29 16408 16412 16414
= 16381 115
refl 23
law 16417
subst 16416 11 16 14378 16418
subst 16382 16408 29 16415 16419
subst 16384 23 29 16420 16400
gen 16421
gen 16422
gen 16423
mp 33 16407 16424
intro 16425
+ 21 195
+ 20 15103
= 16427 16428
imp 24 16429
all 16430
+ 11 1
+ 8 2
= 16432 16433
ind 24
+ 21 1
= 16436 0
= 21 28
= 0 3848
refl 2
law 16440
subst 16439 2 0 3723 16441
subst 16438 0 2 16442 13883
add0 11
law 16444
subst 16437 11 16433 16443 16445
mp 16434 16435 16446
+ 339 9
= 16448 0
s 22
s 16383
= 16451 0
s 23
s 16381
= 16454 0
+ 20 12
+ 114 16059
= 16457 115
= 0 15117
subst 16459 15103 12 16106 15174
refl 16456
law 16461
subst 16458 12 15103 16460 16462
= 0 16457
addS 20 11
law 16465
subst 16464 16456 16453 16466 16462
subst 16455 16456 16428 16463 16467
= 16451 195
refl 16450
law 16470
subst 16469 22 23 1043 16471
subst 16452 16453 16428 16468 16472
addS 21 0
law 16474
subst 16449 16450 16428 16473 16475
intro 16476
gen 16477
mp 16431 16447 16478
gen 16479
gen 16480
mp 27 16426 16481
intro 16482
+ 195 8
= 15103 16484
imp 17 16485
all 16486
= 2 5
ind 17
= 0 3842
refl 5
law 16491
subst 16490 5 0 10637 16492
subst 15936 0 5 16493 3723
mp 16488 16489 16494
= 16059 0
s 16
+ 9 20
= 0 16498
spec 14 0 1043
spec 13 8 16500
refl 16484
law 16502
subst 16499 16484 16497 16501 16503
= 16059 195
refl 12
law 16506
subst 16505 11 16 1043 16507
subst 16496 16497 16484 16504 16508
subst 15118 12 16484 16509 16106
intro 16510
gen 16511
mp 16487 16495 16512
gen 16513
mp 19 16483 16514
intro 16515
+ 9 195
s 15103
= 16517 16518
imp 13 16519
all 16520
+ 195 1
= 16522 10658
ind 13
+ 9 1
= 16525 0
subst 15058 0 2 16442 15080
add0 195
law 16528
subst 16526 195 10658 16527 16529
mp 16523 16524 16530
+ 170 9
= 16532 0
s 10
s 15119
= 16535 0
s 12
s 16059
= 16538 195
refl 16537
law 16540
subst 16539 12 15103 16460 16541
= 16535 195
refl 16534
law 16544
subst 16543 10 12 1043 16545
subst 16536 16537 16518 16542 16546
addS 9 0
law 16548
subst 16533 16534 16518 16547 16549
intro 16550
gen 16551
mp 16521 16531 16552
gen 16553
mp 15 16516 16554
intro 16555
+ 1 195
= 16557 195
imp 6 16558
all 16559
ind 6
mp 2298 16561 3729
+ 1 9
= 16563 0
s 5
s 3842
= 16566 195
refl 16565
law 16568
subst 16567 5 0 1043 16569
addS 1 0
law 16571
subst 16564 16565 195 16570 16572
intro 16573
gen 16574
mp 16560 16562 16575
mp 7 16556 16576
intro 16577
gen 3723
mp 4 16578 16579"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 11
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 11 result4
    (link Peanis.Theory.pa target part4.rest 1 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((n1 + n4) + (Nat.succ 0)) = n0) → (((n2 + n3) = n0) → ((((n6 + n7) + (Nat.succ 0)) = n0) → (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → ((((n0 * n5) + n6) = (n3 + n1)) → (((((n0 = 0) → (n8 = (n4 + n2))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n0) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n0) → False)) → False) → (((∀ n9 : Nat, ((((n0 * n9) + n8) = (n4 + n2)) → False)) → False) → False)) → False)) → False)) → False) → (n8 = n7)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((n1 + n4) + (Nat.succ 0)) = n0) → (((n2 + n3) = n0) → ((((n6 + n7) + (Nat.succ 0)) = n0) → ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → ((((n0 * n5) + n6) = (n3 + n1)) → ((((n0 = 0) → (n8 = (n4 + n2))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n0)) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n0)) ∧ (∃ n9 : Nat, (((n0 * n9) + n8) = (n4 + n2)))))) → (n8 = n7)))))))))))))))) :=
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
