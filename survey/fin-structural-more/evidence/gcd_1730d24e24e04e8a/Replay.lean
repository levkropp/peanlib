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
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
= 12 4
imp 13 6
all 14
imp 15 6
+ 0 10
+ 0 2
= 17 18
= 10 2
imp 19 20
imp 16 21
imp 9 22
all 23
all 24
all 25
all 26"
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
= 5 20
imp 175 83
all 176
imp 177 83
imp 178 82
= 28 1
imp 180 83
all 181
imp 182 83
imp 183 145
imp 184 83
imp 179 185
imp 186 83
= 0 8
imp 187 188
all 189
all 190
= 10 20
imp 192 83
all 193
imp 194 83
imp 154 195
all 196
all 197
imp 166 83
imp 199 158
all 200
all 201
= 96 8
= 20 0
+ 96 20
= 205 11
imp 204 206
imp 203 207
all 208
all 209
all 210
all 211
+ 54 0
= 147 213
all 214
* 1 20
+ 216 0
= 8 217
imp 88 218
all 219
all 220
all 221
v n6
v n5
+ 223 224
= 225 20
+ 111 96
= 227 8
* 223 0
+ 229 111
* 224 0
+ 231 96
+ 230 232
+ 70 8
= 233 234
imp 228 235
imp 226 236
all 237
all 238
all 239
all 240
all 241
all 242
all 243
+ 1 8
= 245 0
imp 86 246
= 11 1
imp 248 83
all 249
imp 250 83
= 8 1
imp 251 252
imp 253 83
imp 247 254
imp 255 83
hyp
spec 190 0 257
spec 189 8 258
+ 1 20
= 11 260
imp 261 83
all 262
imp 263 83
+ 260 0
= 265 8
imp 266 83
all 267
imp 268 83
+ 1 96
+ 270 0
= 271 8
imp 272 83
all 273
imp 274 83
= 11 270
imp 276 83
all 277
imp 278 83
= 260 0
imp 279 280
imp 275 281
spec 173 245 257
spec 282 0 283
= 10 260
imp 285 83
all 286
imp 287 83
imp 288 83
spec 201 0 257
spec 200 245 290
+ 119 260
s 292
+ 293 0
= 294 292
imp 295 83
all 296
imp 297 83
+ 28 245
spec 143 299 257
+ 205 9
+ 301 0
= 302 292
imp 303 83
all 304
imp 305 83
= 294 301
imp 307 83
all 308
imp 309 83
+ 117 270
s 311
+ 312 0
+ 227 130
= 313 314
imp 315 83
all 316
imp 317 83
+ 314 0
= 319 8
imp 320 83
all 321
imp 322 83
= 313 8
imp 324 83
all 325
imp 326 83
imp 323 327
imp 318 328
+ 224 96
+ 1 111
+ 330 331
s 332
+ 333 0
= 334 20
imp 335 83
all 336
imp 337 83
= 334 8
imp 339 83
all 340
imp 341 83
imp 92 342
imp 338 343
all 344
+ 21 147
s 299
spec 109 347 257
spec 345 346 348
spec 329 299 349
+ 347 1
= 351 346
spec 308 1 257
+ 293 1
= 354 0
* 54 8
* 54 20
* 1 96
+ 358 54
+ 357 359
+ 356 360
+ 55 361
= 0 301
= 301 0
+ 358 1
+ 357 365
+ 356 366
+ 51 367
* 1 8
+ 216 359
+ 369 370
+ 55 371
+ 368 372
+ 367 371
= 374 361
+ 1 54
= 376 54
* 54 96
* 1 111
+ 379 1
+ 378 380
+ 357 381
+ 379 54
+ 358 383
+ 216 384
+ 382 385
+ 378 383
+ 357 387
= 386 388
+ 51 382
+ 55 385
+ 390 391
+ 55 388
= 392 393
imp 389 394
imp 377 395
* 54 111
* 1 224
+ 398 1
+ 397 399
+ 378 400
+ 398 54
+ 379 402
+ 358 403
+ 401 404
= 405 8
+ 51 401
+ 55 404
+ 407 408
+ 55 8
= 409 410
imp 406 411
imp 377 412
all 413
= 376 20
* 54 224
* 1 223
+ 417 1
+ 416 418
+ 397 419
+ 417 54
+ 398 421
+ 379 422
+ 420 423
= 424 8
+ 51 420
+ 55 423
+ 426 427
= 428 234
imp 425 429
imp 415 430
all 431
all 432
* 54 223
v n7
* 1 435
+ 436 1
+ 434 437
+ 416 438
+ 439 96
= 440 8
+ 51 439
+ 55 96
+ 442 443
= 444 234
imp 441 445
imp 415 446
all 447
all 448
all 449
+ 51 111
+ 451 443
= 452 234
imp 228 453
imp 415 454
all 455
all 456
all 457
all 458
+ 1 224
= 460 20
+ 451 232
= 462 234
imp 228 463
imp 461 464
all 465
all 466
all 467
all 468
all 469
spec 243 1 257
spec 470 54 471
spec 459 367 472
spec 450 371 473
spec 433 54 474
spec 414 361 475
spec 396 0 476
spec 6 54 257
mp 377 477 478
+ 366 370
= 480 360
+ 54 1
= 482 54
+ 381 384
= 484 387
+ 55 381
+ 51 384
+ 486 487
+ 55 387
= 488 489
imp 485 490
imp 483 491
+ 400 403
= 493 8
+ 55 400
+ 51 403
+ 495 496
= 497 410
imp 494 498
imp 483 499
all 500
= 482 20
+ 419 422
= 503 8
+ 55 419
+ 51 422
+ 505 506
= 507 234
imp 504 508
imp 502 509
all 510
all 511
+ 438 96
= 513 8
+ 55 438
+ 51 96
+ 515 516
= 517 234
imp 514 518
imp 502 519
all 520
all 521
all 522
+ 55 111
+ 524 516
= 525 234
imp 228 526
imp 502 527
all 528
all 529
all 530
all 531
+ 54 224
= 533 20
+ 524 232
= 535 234
imp 228 536
imp 534 537
all 538
all 539
all 540
all 541
all 542
spec 243 54 257
spec 543 1 544
spec 532 366 545
spec 523 370 546
spec 512 54 547
spec 501 360 548
spec 492 8 549
spec 3 54 257
mp 483 550 551
+ 365 359
= 553 359
+ 380 383
= 555 383
+ 55 380
+ 51 383
+ 557 558
+ 55 383
= 559 560
imp 556 561
imp 483 562
+ 399 402
= 564 8
+ 55 399
+ 51 402
+ 566 567
= 568 410
imp 565 569
imp 483 570
all 571
+ 418 421
= 573 8
+ 55 418
+ 51 421
+ 575 576
= 577 234
imp 574 578
imp 502 579
all 580
all 581
+ 437 96
= 583 8
+ 55 437
+ 585 516
= 586 234
imp 584 587
imp 502 588
all 589
all 590
all 591
spec 532 365 545
spec 592 359 593
spec 582 54 594
spec 572 359 595
spec 563 20 596
mp 483 597 551
+ 1 1
= 599 1
+ 51 1
+ 51 54
+ 601 602
= 603 602
imp 377 604
imp 600 605
= 376 8
+ 51 8
= 603 608
imp 607 609
imp 600 610
all 611
= 599 20
= 603 234
imp 607 614
imp 613 615
all 616
all 617
= 270 8
+ 601 516
= 620 234
imp 619 621
imp 613 622
all 623
all 624
all 625
+ 451 516
= 627 234
imp 228 628
imp 613 629
all 630
all 631
all 632
all 633
spec 470 1 471
spec 634 1 635
spec 626 54 636
spec 618 1 637
spec 612 54 638
spec 606 96 639
spec 3 1 257
mp 600 640 641
mp 377 642 478
mp 554 598 643
mp 481 552 644
mp 375 479 645
= 147 372
= 21 368
+ 369 382
= 205 649
= 9 0
+ 649 0
= 301 652
imp 651 653
imp 650 654
= 130 0
= 314 11
imp 656 657
imp 228 658
all 659
+ 224 111
= 661 8
+ 661 20
= 663 11
imp 204 664
imp 662 665
all 666
all 667
spec 211 21 257
spec 668 147 669
spec 660 368 670
spec 655 372 671
= 205 0
+ 369 366
+ 51 674
+ 216 365
+ 356 676
+ 51 677
+ 675 678
+ 674 677
= 680 367
+ 216 381
+ 358 380
+ 357 683
+ 682 684
= 685 382
+ 51 682
+ 51 684
+ 687 688
= 689 390
imp 686 690
imp 600 691
+ 358 400
+ 379 399
+ 378 694
+ 693 695
= 696 8
+ 51 693
+ 51 695
+ 698 699
= 700 608
imp 697 701
imp 600 702
all 703
+ 379 419
+ 398 418
+ 397 706
+ 705 707
= 708 8
+ 51 705
+ 51 707
+ 710 711
= 712 234
imp 709 713
imp 613 714
all 715
all 716
+ 398 438
+ 718 96
= 719 8
+ 51 718
+ 721 516
= 722 234
imp 720 723
imp 613 724
all 725
all 726
all 727
spec 634 674 635
spec 728 677 729
spec 717 1 730
spec 704 367 731
spec 692 0 732
mp 600 733 641
+ 366 676
= 735 366
+ 381 683
= 737 381
+ 51 381
+ 55 683
+ 739 740
= 741 486
imp 738 742
imp 377 743
+ 400 694
= 745 8
+ 51 400
+ 55 694
+ 747 748
= 749 410
imp 746 750
imp 377 751
all 752
+ 419 706
= 754 8
+ 51 419
+ 55 706
+ 756 757
= 758 234
imp 755 759
imp 415 760
all 761
all 762
+ 51 438
+ 764 443
= 765 234
imp 514 766
imp 415 767
all 768
all 769
all 770
spec 459 366 472
spec 771 676 772
spec 763 54 773
spec 753 366 774
spec 744 8 775
mp 377 776 478
+ 365 365
= 778 365
+ 380 380
= 780 380
+ 51 380
+ 557 782
= 783 557
imp 781 784
imp 483 785
+ 399 399
= 787 8
+ 51 399
+ 566 789
= 790 410
imp 788 791
imp 483 792
all 793
+ 418 418
= 795 8
+ 51 418
+ 575 797
= 798 234
imp 796 799
imp 502 800
all 801
all 802
spec 592 365 593
spec 803 54 804
spec 794 365 805
spec 786 20 806
mp 483 807 551
+ 601 601
= 809 601
imp 600 810
imp 600 811
= 599 8
= 809 608
imp 813 814
imp 600 815
all 816
= 809 234
imp 813 818
imp 613 819
all 820
all 821
spec 626 1 636
spec 822 1 823
spec 817 1 824
spec 812 96 825
mp 600 826 641
mp 600 827 641
mp 779 808 828
mp 736 777 829
mp 681 734 830
= 8 678
= 20 675
+ 369 682
= 96 834
+ 834 0
= 205 836
imp 204 837
imp 835 838
= 111 8
= 96 0
= 227 11
imp 841 842
imp 840 843
all 844
= 224 8
+ 224 20
= 847 11
imp 204 848
imp 846 849
all 850
all 851
spec 211 20 257
spec 852 8 853
spec 845 675 854
spec 839 678 855
= 0 834
= 834 0
spec 6 20 257
+ 1 674
+ 1 682
= 861 5
= 682 0
+ 1 366
+ 1 381
= 865 5
= 381 0
+ 20 1
add0 20
law 869
+ 20 365
+ 96 380
= 872 97
= 380 0
add0 1
law 875
= 380 2
spec 52 96 257
refl 365
law 879
subst 877 358 1 878 880
subst 874 599 1 876 881
refl 871
law 883
subst 873 365 1 882 884
+ 0 380
= 381 886
spec 56 20 257
refl 366
law 889
subst 887 357 20 888 890
subst 867 871 868 885 891
subst 867 868 20 870 892
refl 864
law 894
subst 866 366 20 893 895
+ 0 381
= 682 897
spec 52 8 257
refl 674
law 900
subst 898 369 1 899 901
subst 863 864 260 896 902
subst 863 260 20 859 903
refl 860
law 905
subst 862 674 20 904 906
+ 0 682
= 834 908
spec 52 0 257
refl 675
law 911
subst 909 51 1 910 912
subst 858 860 260 907 913
subst 858 260 20 859 914
subst 857 675 20 915 912
mp 833 856 916
+ 369 684
= 0 918
= 918 0
spec 6 8 257
+ 1 677
+ 1 684
= 923 5
= 684 0
+ 8 1
add0 8
law 927
+ 8 676
+ 20 683
= 930 28
= 683 0
+ 1 365
+ 1 380
= 934 5
refl 933
law 936
subst 935 365 1 882 937
= 683 886
spec 52 20 257
refl 676
law 941
subst 939 216 1 940 942
subst 932 933 599 938 943
subst 932 599 1 876 944
refl 929
law 946
subst 931 676 1 945 947
+ 0 683
= 684 949
spec 56 8 257
refl 677
law 952
subst 950 356 8 951 953
subst 925 929 926 948 954
subst 925 926 8 928 955
refl 922
law 957
subst 924 677 8 956 958
+ 0 684
= 918 960
refl 678
law 962
subst 961 51 1 910 963
subst 920 922 245 959 964
subst 920 245 8 921 965
subst 919 678 8 966 963
mp 832 917 967
subst 673 679 368 831 968
mp 648 672 969
+ 54 8
= 971 0
+ 51 371
+ 369 676
+ 55 974
+ 973 975
+ 371 974
= 977 371
+ 216 683
+ 385 979
= 980 385
+ 51 385
+ 55 979
+ 982 983
= 984 391
imp 981 985
imp 377 986
+ 358 694
+ 404 988
= 989 8
+ 51 404
+ 55 988
+ 991 992
= 993 410
imp 990 994
imp 377 995
all 996
+ 379 706
+ 423 998
= 999 8
+ 51 423
+ 55 998
+ 1001 1002
= 1003 234
imp 1000 1004
imp 415 1005
all 1006
all 1007
+ 436 54
+ 417 1009
+ 398 1010
+ 1011 96
= 1012 8
+ 51 1011
+ 1014 443
= 1015 234
imp 1013 1016
imp 415 1017
all 1018
all 1019
all 1020
spec 459 371 472
spec 1021 974 1022
spec 1008 54 1023
spec 997 371 1024
spec 987 0 1025
mp 377 1026 478
+ 370 676
= 1028 370
+ 384 683
= 1030 384
+ 51 683
+ 487 1032
= 1033 487
imp 1031 1034
imp 600 1035
+ 403 694
= 1037 8
+ 51 694
+ 496 1039
= 1040 608
imp 1038 1041
imp 600 1042
all 1043
+ 422 706
= 1045 8
+ 51 706
+ 506 1047
= 1048 234
imp 1046 1049
imp 613 1050
all 1051
all 1052
+ 1010 96
= 1054 8
+ 51 1010
+ 1056 516
= 1057 234
imp 1055 1058
imp 613 1059
all 1060
all 1061
all 1062
spec 634 370 635
spec 1063 676 1064
spec 1053 1 1065
spec 1044 370 1066
spec 1036 8 1067
mp 600 1068 641
+ 359 365
= 1070 359
+ 383 380
= 1072 383
+ 558 782
= 1074 558
imp 1073 1075
imp 600 1076
+ 402 399
= 1078 8
+ 567 789
= 1080 608
imp 1079 1081
imp 600 1082
all 1083
+ 421 418
= 1085 8
+ 576 797
= 1087 234
imp 1086 1088
imp 613 1089
all 1090
all 1091
+ 1009 96
= 1093 8
+ 51 1009
+ 1095 516
= 1096 234
imp 1094 1097
imp 613 1098
all 1099
all 1100
all 1101
spec 634 359 635
spec 1102 365 1103
spec 1092 1 1104
spec 1084 359 1105
spec 1077 20 1106
mp 600 1107 641
+ 602 601
= 1109 602
imp 483 1110
imp 600 1111
= 482 8
= 1109 608
imp 1113 1114
imp 600 1115
all 1116
= 1109 234
imp 1113 1118
imp 613 1119
all 1120
all 1121
+ 54 96
= 1123 8
+ 602 516
= 1125 234
imp 1124 1126
imp 613 1127
all 1128
all 1129
all 1130
spec 634 54 635
spec 1131 1 1132
spec 1122 1 1133
spec 1117 54 1134
spec 1112 96 1135
mp 600 1136 641
mp 483 1137 551
mp 1071 1108 1138
mp 1029 1069 1139
mp 978 1027 1140
= 0 975
= 54 973
+ 369 385
= 54 1144
+ 1144 0
= 971 1146
imp 88 1147
imp 1145 1148
= 54 8
+ 54 20
= 1151 11
imp 204 1152
imp 1150 1153
all 1154
all 1155
spec 211 54 257
spec 1156 0 1157
spec 1155 973 1158
spec 1149 975 1159
= 54 371
= 54 0
+ 369 0
= 54 1163
imp 1162 1164
spec 221 0 257
spec 220 54 1166
spec 1165 371 1167
= 54 370
= 54 217
imp 1162 1170
+ 358 0
= 8 1172
imp 88 1173
all 1174
spec 221 8 257
spec 1175 54 1176
spec 1171 370 1177
= 54 359
= 54 1172
imp 1162 1180
+ 379 0
= 8 1182
imp 88 1183
all 1184
spec 221 20 257
spec 1185 54 1186
spec 1181 359 1187
= 54 54
= 54 1182
imp 1162 1190
+ 398 0
= 8 1192
imp 88 1193
all 1194
spec 221 96 257
spec 1195 54 1196
spec 1191 54 1197
refl 54
law 1199
mp 1189 1198 1200
mp 1179 1188 1201
mp 1169 1178 1202
mp 1161 1168 1203
mp 1143 1160 1204
+ 356 979
= 0 1206
= 1206 0
add0 0
law 1209
+ 0 974
+ 8 979
= 1212 11
= 979 0
+ 1 676
+ 1 683
= 1216 5
refl 1215
law 1218
subst 1217 676 1 945 1219
= 979 949
refl 974
law 1222
subst 1221 369 1 899 1223
subst 1214 1215 599 1220 1224
subst 1214 599 1 876 1225
refl 1211
law 1227
subst 1213 974 1 1226 1228
+ 0 979
= 1206 1230
spec 56 0 257
refl 975
law 1233
subst 1231 55 0 1232 1234
subst 1208 1211 2 1229 1235
subst 1208 2 0 1210 1236
subst 1207 975 0 1237 1234
mp 1142 1205 1238
subst 972 976 372 1141 1239
spec 214 0 257
subst 651 213 372 1240 1241
mp 647 970 1242
subst 364 373 362 646 1243
refl 346
law 1245
subst 363 346 362 1244 1246
+ 51 974
+ 362 1248
+ 361 974
= 1250 361
+ 388 979
= 1252 388
+ 51 979
+ 393 1254
= 1255 393
imp 1253 1256
imp 483 1257
+ 397 402
+ 378 1259
+ 1260 988
= 1261 8
+ 55 1260
+ 51 988
+ 1263 1264
= 1265 410
imp 1262 1266
imp 483 1267
all 1268
+ 416 421
+ 397 1270
+ 1271 998
= 1272 8
+ 55 1271
+ 51 998
+ 1274 1275
= 1276 234
imp 1273 1277
imp 502 1278
all 1279
all 1280
+ 434 1009
+ 416 1282
+ 1283 96
= 1284 8
+ 55 1283
+ 1286 516
= 1287 234
imp 1285 1288
imp 502 1289
all 1290
all 1291
all 1292
spec 532 361 545
spec 1293 974 1294
spec 1281 54 1295
spec 1269 361 1296
spec 1258 0 1297
mp 483 1298 551
+ 360 676
= 1300 360
+ 387 683
= 1302 387
+ 489 1032
= 1304 489
imp 1303 1305
imp 483 1306
+ 1259 694
= 1308 8
+ 55 1259
+ 1310 1039
= 1311 410
imp 1309 1312
imp 483 1313
all 1314
+ 1270 706
= 1316 8
+ 55 1270
+ 1318 1047
= 1319 234
imp 1317 1320
imp 502 1321
all 1322
all 1323
+ 1282 96
= 1325 8
+ 55 1282
+ 1327 516
= 1328 234
imp 1326 1329
imp 502 1330
all 1331
all 1332
all 1333
spec 532 360 545
spec 1334 676 1335
spec 1324 54 1336
spec 1315 360 1337
spec 1307 8 1338
mp 483 1339 551
+ 560 782
= 1341 560
imp 1073 1342
imp 483 1343
+ 55 402
+ 1345 789
= 1346 410
imp 1079 1347
imp 483 1348
all 1349
+ 55 421
+ 1351 797
= 1352 234
imp 1086 1353
imp 502 1354
all 1355
all 1356
+ 55 1009
+ 1358 516
= 1359 234
imp 1094 1360
imp 502 1361
all 1362
all 1363
all 1364
spec 532 359 545
spec 1365 365 1366
spec 1357 54 1367
spec 1350 359 1368
spec 1344 20 1369
mp 483 1370 551
mp 1071 1371 1138
mp 1301 1340 1372
mp 1251 1299 1373
= 1 1248
= 347 362
+ 356 388
= 293 1377
= 1 0
+ 1377 0
= 354 1380
imp 1379 1381
imp 1378 1382
= 312 8
+ 312 1
= 1385 11
imp 1379 1386
imp 1384 1387
all 1388
= 333 8
+ 333 20
= 1391 11
imp 204 1392
imp 1390 1393
all 1394
all 1395
spec 211 347 257
spec 1396 1 1397
spec 1389 362 1398
spec 1383 1248 1399
= 293 0
+ 54 299
+ 54 292
= 1403 0
+ 55 367
+ 973 1405
+ 371 367
= 1407 361
+ 385 382
= 1409 388
+ 55 382
+ 982 1411
= 1412 393
imp 1410 1413
imp 377 1414
+ 404 401
= 1416 8
+ 55 401
+ 991 1418
= 1419 410
imp 1417 1420
imp 377 1421
all 1422
+ 423 420
= 1424 8
+ 55 420
+ 1001 1426
= 1427 234
imp 1425 1428
imp 415 1429
all 1430
all 1431
spec 1021 367 1022
spec 1432 54 1433
spec 1423 361 1434
spec 1415 0 1435
mp 377 1436 478
+ 370 366
= 1438 360
+ 384 381
= 1440 387
+ 487 486
= 1442 489
imp 1441 1443
imp 377 1444
+ 403 400
= 1446 8
+ 496 495
= 1448 410
imp 1447 1449
imp 377 1450
all 1451
+ 422 419
= 1453 8
+ 506 505
= 1455 234
imp 1454 1456
imp 415 1457
all 1458
all 1459
+ 1056 443
= 1461 234
imp 1055 1462
imp 415 1463
all 1464
all 1465
all 1466
spec 459 370 472
spec 1467 366 1468
spec 1460 54 1469
spec 1452 360 1470
spec 1445 8 1471
mp 377 1472 478
+ 558 557
= 1474 560
imp 1073 1475
imp 377 1476
+ 567 566
= 1478 410
imp 1079 1479
imp 377 1480
all 1481
+ 576 575
= 1483 234
imp 1086 1484
imp 415 1485
all 1486
all 1487
+ 1095 443
= 1489 234
imp 1094 1490
imp 415 1491
all 1492
all 1493
all 1494
spec 459 359 472
spec 1495 365 1496
spec 1488 54 1497
spec 1482 359 1498
spec 1477 20 1499
mp 377 1500 478
mp 1071 1501 1138
mp 1439 1473 1502
mp 1408 1437 1503
= 299 1405
= 292 0
= 1403 1146
imp 1506 1507
imp 1145 1508
= 311 0
+ 54 311
= 1511 11
imp 1510 1512
imp 1150 1513
all 1514
spec 1156 299 1157
spec 1515 973 1516
spec 1509 1405 1517
mp 1143 1518 1204
+ 55 674
+ 1520 678
+ 55 682
+ 1522 688
= 1523 1411
imp 686 1524
imp 483 1525
+ 55 693
+ 1527 699
= 1528 410
imp 697 1529
imp 483 1530
all 1531
+ 55 705
+ 1533 711
= 1534 234
imp 709 1535
imp 502 1536
all 1537
all 1538
+ 55 718
+ 1540 516
= 1541 234
imp 720 1542
imp 502 1543
all 1544
all 1545
all 1546
spec 532 674 545
spec 1547 677 1548
spec 1539 54 1549
spec 1532 367 1550
spec 1526 0 1551
mp 483 1552 551
mp 681 1553 830
= 245 678
= 28 1520
+ 356 682
= 119 1557
+ 1557 0
= 292 1559
imp 280 1560
imp 1558 1561
= 117 8
= 270 0
= 311 11
imp 1564 1565
imp 1563 1566
all 1567
= 330 8
+ 330 20
= 1570 11
imp 204 1571
imp 1569 1572
all 1573
all 1574
spec 211 28 257
spec 1575 245 1576
spec 1568 1520 1577
spec 1562 678 1578
= 119 0
+ 675 975
+ 674 974
= 1582 674
+ 682 979
= 1584 682
+ 687 983
= 1586 1522
imp 1585 1587
imp 377 1588
+ 693 988
= 1590 8
+ 698 992
= 1592 410
imp 1591 1593
imp 377 1594
all 1595
+ 705 998
= 1597 8
+ 710 1002
= 1599 234
imp 1598 1600
imp 415 1601
all 1602
all 1603
+ 721 443
= 1605 234
imp 720 1606
imp 415 1607
all 1608
all 1609
all 1610
spec 459 674 472
spec 1611 974 1612
spec 1604 54 1613
spec 1596 674 1614
spec 1589 0 1615
mp 377 1616 478
+ 739 1032
= 1618 739
imp 738 1619
imp 600 1620
+ 747 1039
= 1622 608
imp 746 1623
imp 600 1624
all 1625
+ 756 1047
= 1627 234
imp 755 1628
imp 613 1629
all 1630
all 1631
+ 764 516
= 1633 234
imp 514 1634
imp 613 1635
all 1636
all 1637
all 1638
spec 634 366 635
spec 1639 676 1640
spec 1632 1 1641
spec 1626 366 1642
spec 1621 8 1643
mp 600 1644 641
mp 736 1645 829
mp 1583 1617 1646
= 119 836
imp 88 1648
imp 835 1649
= 117 11
imp 204 1651
imp 840 1652
all 1653
spec 852 0 853
spec 1654 675 1655
spec 1650 975 1656
mp 833 1657 916
mp 1142 1658 1238
subst 1580 1581 1520 1647 1659
mp 1556 1579 1660
+ 1248 678
+ 974 677
= 1663 677
+ 979 684
= 1665 684
+ 1254 688
= 1667 688
imp 1666 1668
imp 600 1669
+ 988 695
= 1671 8
+ 1264 699
= 1673 608
imp 1672 1674
imp 600 1675
all 1676
+ 998 707
= 1678 8
+ 1275 711
= 1680 234
imp 1679 1681
imp 613 1682
all 1683
all 1684
+ 417 437
+ 398 1686
+ 1687 96
= 1688 8
+ 51 1687
+ 1690 516
= 1691 234
imp 1689 1692
imp 613 1693
all 1694
all 1695
all 1696
spec 634 974 635
spec 1697 677 1698
spec 1685 1 1699
spec 1677 677 1700
spec 1670 0 1701
mp 600 1702 641
+ 676 676
= 1704 676
+ 683 683
= 1706 683
+ 1032 740
= 1708 740
imp 1707 1709
imp 377 1710
+ 694 694
= 1712 8
+ 1039 748
= 1714 410
imp 1713 1715
imp 377 1716
all 1717
+ 706 706
= 1719 8
+ 1047 757
= 1721 234
imp 1720 1722
imp 415 1723
all 1724
all 1725
+ 1686 96
= 1727 8
+ 51 1686
+ 1729 443
= 1730 234
imp 1728 1731
imp 415 1732
all 1733
all 1734
all 1735
spec 459 676 472
spec 1736 676 1737
spec 1726 54 1738
spec 1718 676 1739
spec 1711 8 1740
mp 377 1741 478
+ 782 782
= 1743 782
imp 781 1744
imp 600 1745
+ 789 789
= 1747 608
imp 788 1748
imp 600 1749
all 1750
+ 797 797
= 1752 234
imp 796 1753
imp 613 1754
all 1755
all 1756
+ 51 437
+ 1758 516
= 1759 234
imp 584 1760
imp 613 1761
all 1762
all 1763
all 1764
spec 634 365 635
spec 1765 365 1766
spec 1757 1 1767
spec 1751 365 1768
spec 1746 20 1769
mp 600 1770 641
mp 779 1771 828
mp 1705 1742 1772
mp 1664 1703 1773
+ 369 979
= 1 1775
+ 1775 0
= 260 1777
imp 204 1778
imp 1776 1779
= 1 8
= 270 11
imp 841 1782
imp 1781 1783
all 1784
= 260 11
imp 204 1786
imp 1781 1787
all 1788
all 1789
spec 211 1 257
spec 1790 8 1791
spec 1785 1248 1792
spec 1780 678 1793
= 1 974
= 1 1163
imp 1379 1796
spec 220 1 1166
spec 1797 974 1798
= 1 676
= 1 217
imp 1379 1801
spec 1175 1 1176
spec 1802 676 1803
= 1 365
= 1 1172
imp 1379 1806
spec 1185 1 1186
spec 1807 365 1808
= 1 1
= 1 1182
imp 1379 1811
spec 1195 1 1196
spec 1812 1 1813
refl 1
law 1815
mp 1810 1814 1816
mp 1805 1809 1817
mp 1800 1804 1818
mp 1795 1799 1819
mp 1375 1794 1820
mp 832 1821 967
subst 280 1662 678 1774 1822
mp 1555 1661 1823
subst 1506 1521 1405 1554 1824
mp 1505 1519 1825
subst 1404 1406 362 1504 1826
spec 214 299 257
subst 1401 1402 362 1827 1828
mp 1376 1400 1829
mp 1375 1830 1820
subst 355 1249 362 1374 1831
subst 355 362 346 1247 1832
mp 352 353 1833
intro 1834
mp 310 350 1835
+ 205 0
= 1837 119
imp 1838 83
all 1839
imp 1840 83
+ 227 0
= 1842 117
imp 1843 83
all 1844
imp 1845 83
+ 117 8
= 319 1847
imp 1848 83
all 1849
imp 1850 83
imp 166 1851
imp 1846 1852
+ 661 0
= 1854 330
imp 1855 83
all 1856
imp 1857 83
+ 663 0
+ 330 8
= 1859 1860
imp 1861 83
all 1862
imp 1863 83
imp 92 1864
imp 1858 1865
all 1866
+ 225 0
= 1868 96
imp 1869 83
all 1870
imp 1871 83
+ 225 20
+ 1873 0
= 1874 119
imp 1875 83
all 1876
imp 1877 83
imp 92 1878
imp 1872 1879
all 1880
all 1881
spec 128 21 257
spec 1882 28 1883
spec 1867 147 1884
spec 1853 245 1885
= 21 28
= 1842 8
imp 1888 83
all 1889
imp 1890 83
imp 673 1891
spec 94 21 257
spec 1892 28 1893
mp 1887 1894 257
mp 1841 1886 1895
mp 288 1896 257
mp 306 1836 1897
mp 298 300 1898
intro 1899
mp 289 291 1900
mp 269 284 1901
s 260
+ 1903 0
= 1904 8
imp 1905 83
all 1906
imp 1907 83
imp 1908 83
s 270
+ 1910 0
= 1911 8
imp 1912 83
all 1913
imp 1914 83
imp 1915 83
imp 1916 279
spec 201 245 257
spec 1917 0 1918
+ 205 8
s 1920
+ 1921 0
= 1922 1920
imp 1923 83
all 1924
imp 1925 83
spec 143 22 257
+ 119 1903
+ 1928 0
= 1929 1920
imp 1930 83
all 1931
imp 1932 83
= 1922 1928
imp 1934 83
all 1935
imp 1936 83
+ 227 20
s 1938
+ 1939 0
+ 117 1910
= 1940 1941
imp 1942 83
all 1943
imp 1944 83
+ 1941 0
= 1946 8
imp 1947 83
all 1948
imp 1949 83
= 1940 8
imp 1951 83
all 1952
imp 1953 83
imp 1950 1954
imp 1945 1955
+ 661 96
s 1957
+ 1958 0
= 1959 20
imp 1960 83
all 1961
imp 1962 83
= 1959 8
imp 1964 83
all 1965
imp 1966 83
imp 92 1967
imp 1963 1968
all 1969
s 245
+ 28 1971
s 22
spec 109 1973 257
spec 1970 1972 1974
spec 1956 22 1975
+ 1973 1
= 1977 1972
spec 1935 1 257
+ 1921 1
= 1980 0
= 0 1928
= 1928 0
+ 356 370
+ 51 1984
+ 1520 1985
+ 674 1984
= 1987 361
+ 357 384
+ 682 1989
= 1990 388
+ 51 1989
+ 1522 1992
= 1993 393
imp 1991 1994
imp 483 1995
+ 378 403
+ 693 1997
= 1998 8
+ 51 1997
+ 1527 2000
= 2001 410
imp 1999 2002
imp 483 2003
all 2004
+ 397 422
+ 705 2006
= 2007 8
+ 51 2006
+ 1533 2009
= 2010 234
imp 2008 2011
imp 502 2012
all 2013
all 2014
spec 1547 1984 1548
spec 2015 54 2016
spec 2005 361 2017
spec 1996 0 2018
mp 483 2019 551
+ 55 384
+ 739 2021
= 2022 489
imp 485 2023
imp 377 2024
+ 55 403
+ 747 2026
= 2027 410
imp 494 2028
imp 377 2029
all 2030
+ 55 422
+ 756 2032
= 2033 234
imp 504 2034
imp 415 2035
all 2036
all 2037
spec 771 370 772
spec 2038 54 2039
spec 2031 360 2040
spec 2025 8 2041
mp 377 2042 478
mp 481 2043 644
mp 1988 2020 2044
= 1971 1985
= 1903 0
= 1928 1559
imp 2047 2048
imp 1558 2049
= 1910 0
= 1941 11
imp 2051 2052
imp 1563 2053
all 2054
spec 1575 1971 1576
spec 2055 1520 2056
spec 2050 1985 2057
mp 1556 2058 1660
+ 54 245
+ 54 260
= 2061 0
+ 973 678
+ 371 677
= 2064 1984
+ 385 684
= 2066 1989
+ 982 688
= 2068 1992
imp 2067 2069
imp 600 2070
+ 404 695
= 2072 8
+ 991 699
= 2074 608
imp 2073 2075
imp 600 2076
all 2077
+ 423 707
= 2079 8
+ 1001 711
= 2081 234
imp 2080 2082
imp 613 2083
all 2084
all 2085
+ 1014 516
= 2087 234
imp 1013 2088
imp 613 2089
all 2090
all 2091
all 2092
spec 634 371 635
spec 2093 677 2094
spec 2086 1 2095
spec 2078 1984 2096
spec 2071 0 2097
mp 600 2098 641
+ 487 740
= 2100 2021
imp 1031 2101
imp 377 2102
+ 496 748
= 2104 410
imp 1038 2105
imp 377 2106
all 2107
+ 506 757
= 2109 234
imp 1046 2110
imp 415 2111
all 2112
all 2113
spec 1467 676 1468
spec 2114 54 2115
spec 2108 370 2116
spec 2103 8 2117
mp 377 2118 478
mp 1029 2119 1139
mp 2065 2099 2120
= 2061 1146
imp 280 2122
imp 1145 2123
+ 54 270
= 2125 11
imp 1564 2126
imp 1150 2127
all 2128
spec 1156 245 1157
spec 2129 973 2130
spec 2124 678 2131
mp 1143 2132 1204
mp 1555 2133 1823
subst 2062 2063 1985 2121 2134
spec 214 245 257
subst 2047 2060 1985 2135 2136
mp 2046 2059 2137
subst 1983 1986 362 2045 2138
refl 1972
law 2140
subst 1982 1972 362 2139 2141
= 1973 362
= 1921 1377
= 1980 1380
imp 1379 2145
imp 2144 2146
= 1939 8
+ 1939 1
= 2149 11
imp 1379 2150
imp 2148 2151
all 2152
= 1958 8
+ 1958 20
= 2155 11
imp 204 2156
imp 2154 2157
all 2158
all 2159
spec 211 1973 257
spec 2160 1 2161
spec 2153 362 2162
spec 2147 1248 2163
= 1921 0
+ 54 22
+ 54 1920
= 2167 0
= 22 1405
= 1920 0
= 2167 1146
imp 2170 2171
imp 1145 2172
= 1938 0
+ 54 1938
= 2175 11
imp 2174 2176
imp 1150 2177
all 2178
spec 1156 22 1157
spec 2179 973 2180
spec 2173 1405 2181
mp 1143 2182 1204
+ 368 975
+ 367 974
= 2185 367
+ 382 979
= 2187 382
+ 390 983
= 2189 1411
imp 2188 2190
imp 377 2191
+ 401 988
= 2193 8
+ 407 992
= 2195 410
imp 2194 2196
imp 377 2197
all 2198
+ 420 998
= 2200 8
+ 426 1002
= 2202 234
imp 2201 2203
imp 415 2204
all 2205
all 2206
spec 450 974 473
spec 2207 54 2208
spec 2199 367 2209
spec 2192 0 2210
mp 377 2211 478
+ 486 1032
= 2213 486
imp 738 2214
imp 483 2215
+ 495 1039
= 2217 410
imp 746 2218
imp 483 2219
all 2220
+ 505 1047
= 2222 234
imp 755 2223
imp 502 2224
all 2225
all 2226
spec 523 676 546
spec 2227 54 2228
spec 2221 366 2229
spec 2216 8 2230
mp 483 2231 551
mp 736 2232 829
mp 2186 2212 2233
= 1920 652
imp 88 2235
imp 650 2236
= 1938 11
imp 204 2238
imp 228 2239
all 2240
spec 668 0 669
spec 2241 368 2242
spec 2237 975 2243
mp 648 2244 969
mp 1142 2245 1238
subst 2170 2184 1405 2234 2246
mp 2169 2183 2247
subst 2168 1406 362 1504 2248
spec 214 22 257
subst 2165 2166 362 2249 2250
mp 2143 2164 2251
mp 1375 2252 1820
subst 1981 1249 362 1374 2253
subst 1981 362 1972 2142 2254
mp 1978 1979 2255
intro 2256
mp 1937 1976 2257
+ 119 0
= 2259 205
imp 2260 83
all 2261
imp 2262 83
= 118 227
imp 2264 83
all 2265
imp 2266 83
+ 227 8
= 1946 2268
imp 2269 83
all 2270
imp 2271 83
imp 1915 2272
imp 2267 2273
+ 330 0
= 2275 661
imp 2276 83
all 2277
imp 2278 83
+ 1570 0
+ 661 8
= 2280 2281
imp 2282 83
all 2283
imp 2284 83
imp 92 2285
imp 2279 2286
all 2287
+ 223 111
+ 2289 0
= 2290 96
imp 2291 83
all 2292
imp 2293 83
+ 2289 20
+ 2295 0
= 2296 119
imp 2297 83
all 2298
imp 2299 83
imp 92 2300
imp 2294 2301
all 2302
all 2303
spec 128 28 257
spec 2304 21 2305
spec 2288 1971 2306
spec 2274 0 2307
= 28 21
= 118 8
imp 2310 83
all 2311
imp 2312 83
imp 1580 2313
spec 94 28 257
spec 2314 21 2315
= 0 205
refl 21
law 2318
subst 2317 21 28 257 2319
mp 2309 2316 2320
mp 2263 2308 2321
mp 1908 2322 257
mp 1933 2258 2323
mp 1926 1927 2324
intro 2325
mp 1909 1919 2326
mp 264 1902 2327
intro 2328
mp 247 257 2329
= 11 96
imp 2331 83
all 2332
imp 2333 83
imp 2334 204
imp 105 2335
spec 173 8 257
spec 2336 1 2337
= 213 20
imp 2339 83
all 2340
imp 2341 83
imp 2342 83
= 213 8
imp 2344 83
all 2345
imp 2346 83
imp 2347 83
imp 2348 251
spec 201 1 257
spec 2349 8 2350
+ 119 1
+ 2352 20
s 2353
+ 2354 0
= 2355 2353
imp 2356 83
all 2357
imp 2358 83
+ 28 1
+ 2360 8
spec 143 2361 257
+ 1920 54
+ 2363 0
= 2364 2353
imp 2365 83
all 2366
imp 2367 83
= 2355 2363
imp 2369 83
all 2370
imp 2371 83
+ 117 1
+ 2373 96
s 2374
+ 2375 0
+ 1938 54
= 2376 2377
imp 2378 83
all 2379
imp 2380 83
+ 2377 0
= 2382 8
imp 2383 83
all 2384
imp 2385 83
= 2376 8
imp 2387 83
all 2388
imp 2389 83
imp 2386 2390
imp 2381 2391
+ 330 1
+ 2393 111
s 2394
+ 2395 0
= 2396 20
imp 2397 83
all 2398
imp 2399 83
= 2396 8
imp 2401 83
all 2402
imp 2403 83
imp 92 2404
imp 2400 2405
all 2406
+ 22 54
s 2361
spec 109 2409 257
spec 2407 2408 2410
spec 2392 2361 2411
+ 2409 1
= 2413 2408
spec 2370 1 257
+ 2354 1
= 2416 0
= 0 2363
= 2363 0
+ 1405 973
+ 1411 982
= 2421 393
imp 389 2422
imp 483 2423
+ 1418 991
= 2425 410
imp 406 2426
imp 483 2427
all 2428
+ 1426 1001
= 2430 234
imp 425 2431
imp 502 2432
all 2433
all 2434
+ 55 439
+ 2436 516
= 2437 234
imp 441 2438
imp 502 2439
all 2440
all 2441
all 2442
spec 532 367 545
spec 2443 371 2444
spec 2435 54 2445
spec 2429 361 2446
spec 2424 0 2447
mp 483 2448 551
mp 375 2449 645
+ 356 382
= 1920 2451
+ 2451 0
= 2363 2453
imp 1162 2454
imp 2452 2455
= 1938 8
= 2377 11
imp 1162 2458
imp 2457 2459
all 2460
= 1957 8
+ 1957 20
= 2463 11
imp 204 2464
imp 2462 2465
all 2466
all 2467
spec 211 22 257
spec 2468 54 2469
spec 2461 1405 2470
spec 2456 973 2471
mp 2169 2472 2247
= 482 0
+ 973 1248
+ 982 1254
= 2476 982
imp 981 2477
imp 600 2478
+ 991 1264
= 2480 608
imp 990 2481
imp 600 2482
all 2483
+ 1001 1275
= 2485 234
imp 1000 2486
imp 613 2487
all 2488
all 2489
spec 2093 974 2094
spec 2490 1 2491
spec 2484 371 2492
spec 2479 0 2493
mp 600 2494 641
mp 978 2495 1140
= 482 1146
imp 1379 2497
imp 1145 2498
= 482 11
imp 1379 2500
imp 1150 2501
all 2502
spec 1156 1 1157
spec 2503 973 2504
spec 2499 1248 2505
mp 1143 2506 1204
mp 1375 2507 1820
subst 2474 2475 973 2496 2508
spec 214 1 257
subst 1162 482 973 2509 2510
mp 1143 2473 2511
subst 2419 2420 362 2450 2512
refl 2408
law 2514
subst 2418 2408 362 2513 2515
= 2409 362
= 2354 1377
= 2416 1380
imp 1379 2519
imp 2518 2520
= 2375 8
+ 2375 1
= 2523 11
imp 1379 2524
imp 2522 2525
all 2526
= 2395 8
+ 2395 20
= 2529 11
imp 204 2530
imp 2528 2531
all 2532
all 2533
spec 211 2409 257
spec 2534 1 2535
spec 2527 362 2536
spec 2521 1248 2537
= 2354 0
+ 54 2361
+ 54 2353
= 2541 0
= 2361 1405
= 2353 0
= 2541 1146
imp 2544 2545
imp 1145 2546
= 2374 0
+ 54 2374
= 2549 11
imp 2548 2550
imp 1150 2551
all 2552
spec 1156 2361 1157
spec 2553 973 2554
spec 2547 1405 2555
mp 1143 2556 1204
= 2360 1520
= 2352 1557
= 2353 1559
imp 204 2560
imp 2559 2561
= 2373 8
= 2374 11
imp 841 2564
imp 2563 2565
all 2566
= 2393 8
+ 2393 20
= 2569 11
imp 204 2570
imp 2568 2571
all 2572
all 2573
spec 211 2360 257
spec 2574 8 2575
spec 2567 1520 2576
spec 2562 678 2577
= 2352 0
+ 1520 1248
+ 1522 1254
= 2581 1522
imp 1585 2582
imp 483 2583
+ 1527 1264
= 2585 410
imp 1591 2586
imp 483 2587
all 2588
+ 1533 1275
= 2590 234
imp 1598 2591
imp 502 2592
all 2593
all 2594
spec 1547 974 1548
spec 2595 54 2596
spec 2589 674 2597
spec 2584 0 2598
mp 483 2599 551
mp 1583 2600 1646
= 2352 1559
imp 1379 2602
imp 1558 2603
= 2373 11
imp 1379 2605
imp 1563 2606
all 2607
spec 1575 1 1576
spec 2608 1520 2609
spec 2604 1248 2610
mp 1556 2611 1660
mp 1375 2612 1820
subst 2579 2580 1520 2601 2613
mp 2558 2578 2614
mp 832 2615 967
subst 2544 1521 1405 1554 2616
mp 2543 2557 2617
subst 2542 1406 362 1504 2618
spec 214 2361 257
subst 2539 2540 362 2619 2620
mp 2517 2538 2621
mp 1375 2622 1820
subst 2417 1249 362 1374 2623
subst 2417 362 2408 2516 2624
mp 2414 2415 2625
intro 2626
mp 2372 2412 2627
+ 1920 0
= 2629 2352
imp 2630 83
all 2631
imp 2632 83
+ 1938 0
= 2634 2373
imp 2635 83
all 2636
imp 2637 83
+ 2373 8
= 2382 2639
imp 2640 83
all 2641
imp 2642 83
imp 2347 2643
imp 2638 2644
+ 1957 0
= 2646 2393
imp 2647 83
all 2648
imp 2649 83
+ 2463 0
+ 2393 8
= 2651 2652
imp 2653 83
all 2654
imp 2655 83
imp 92 2656
imp 2650 2657
all 2658
+ 225 111
+ 2660 0
= 2661 96
imp 2662 83
all 2663
imp 2664 83
+ 2660 20
+ 2666 0
= 2667 119
imp 2668 83
all 2669
imp 2670 83
imp 92 2671
imp 2665 2672
all 2673
all 2674
spec 128 22 257
spec 2675 2360 2676
spec 2659 54 2677
spec 2645 8 2678
= 2634 1847
imp 2680 83
all 2681
imp 2682 83
imp 92 2683
imp 1846 2684
spec 1867 0 1884
spec 2685 1 2686
mp 1841 2687 1895
mp 251 2688 257
mp 2633 2679 2689
mp 2342 2690 257
mp 2368 2628 2691
mp 2359 2362 2692
intro 2693
mp 2343 2351 2694
mp 183 2338 2695
= 131 1
imp 2697 83
all 2698
imp 2699 83
imp 2700 83
s 96
+ 2702 0
= 2703 8
imp 2704 83
all 2705
imp 2706 83
imp 2707 83
imp 2708 2334
spec 201 8 257
spec 2709 1 2710
= 213 1
imp 2712 83
all 2713
imp 2714 83
spec 143 1 257
= 213 130
imp 2717 83
all 2718
imp 2719 83
= 213 2702
imp 2721 83
all 2722
imp 2723 83
imp 2707 2347
imp 2724 2725
imp 92 2347
imp 2342 2727
all 2728
spec 109 54 257
spec 2729 9 2730
spec 2726 1 2731
= 971 9
spec 2718 8 257
= 1151 0
= 0 130
= 1151 1146
imp 204 2737
imp 1145 2738
= 1123 11
imp 841 2740
imp 1150 2741
all 2742
spec 1156 8 1157
spec 2743 973 2744
spec 2739 678 2745
mp 1143 2746 1204
mp 832 2747 967
subst 2735 2063 1985 2121 2748
spec 214 8 257
subst 656 971 1985 2749 2750
refl 9
law 2752
subst 2736 9 1985 2751 2753
mp 1143 2746 2511
mp 832 2755 967
subst 2735 2063 1985 2121 2756
subst 2735 1985 9 2754 2757
mp 2733 2734 2758
intro 2759
mp 2720 2732 2760
mp 2700 2761 257
mp 2715 2716 2762
intro 2763
mp 2701 2711 2764
mp 178 2696 2765
intro 2766
mp 253 2330 2767
intro 2768
mp 256 259 2769
intro 2770
intro 2771
intro 2772
gen 2773
gen 2774
gen 2775
gen 2776
intro 2777
* 435 8
+ 2779 224
* 223 8
+ 2781 111
+ 2780 2782
= 2783 0
* 225 0
+ 2785 227
+ 435 223
* 2787 8
+ 2788 661
= 2789 0
+ 70 227
* 96 8
+ 2792 661
+ 2792 0
= 2793 2794
refl 2791
law 2796
subst 2795 227 8 257 2797
+ 64 661
= 2789 2799
refl 2786
law 2801
subst 2800 225 20 257 2802
subst 2790 2791 234 2798 2803
* 0 224
* 0 223
+ 96 111
+ 2806 2807
+ 2805 2808
= 0 2789
+ 2805 2806
+ 2811 2807
* 8 223
* 8 435
+ 2813 2814
+ 2815 0
+ 2814 0
+ 2813 2817
= 2816 2818
* 20 435
+ 2820 8
+ 2821 0
+ 2820 11
= 2822 2823
all 2824
spec 26 2805 257
spec 2825 2806 2826
spec 2819 2807 2827
+ 2811 227
+ 2815 661
= 2830 2816
+ 224 0
+ 0 224
= 2832 2833
spec 18 111 257
spec 2834 96 2835
refl 2829
law 2837
subst 2831 227 2807 2836 2838
+ 0 661
= 2789 2840
= 2788 0
+ 224 223
* 2843 0
+ 223 435
* 2845 8
= 2846 0
+ 231 229
+ 2781 2779
= 2849 0
+ 2805 229
+ 2813 2779
+ 2813 0
= 2852 2853
* 435 0
* 0 435
= 2855 2856
spec 66 223 257
spec 2857 0 2858
refl 2851
law 2860
subst 2854 229 2806 2859 2861
+ 0 2779
= 2849 2863
= 229 2806
spec 66 224 257
spec 2865 0 2866
refl 2848
law 2868
subst 2864 231 2805 2867 2869
subst 2850 2851 2811 2862 2870
* 2845 0
+ 229 2855
= 2872 2873
+ 435 8
* 2875 0
+ 2855 59
= 2876 2877
all 2878
spec 80 224 257
spec 2879 223 2880
spec 2874 0 2881
subst 2847 2848 2811 2871 2882
= 2788 64
+ 435 0
+ 0 435
= 2885 2886
spec 18 223 257
spec 2887 224 2888
refl 2785
law 2890
subst 2884 225 2843 2889 2891
subst 2842 2844 2811 2883 2892
subst 2841 2785 2811 2893 2802
subst 2790 2829 2812 2839 2894
subst 2790 2812 2809 2828 2895
subst 2810 2786 2809 2896 2802
+ 2806 111
+ 2805 96
+ 2898 2899
+ 2814 224
+ 2813 111
+ 2901 2902
= 2903 0
+ 2805 2807
+ 2806 2905
+ 2814 2853
= 2907 2818
v n8
* 20 2909
+ 2910 11
+ 2910 0
+ 8 2912
= 2911 2913
all 2914
spec 37 2806 257
spec 2915 2805 2916
spec 2908 2807 2917
+ 111 2899
+ 2806 2919
+ 224 2902
+ 2814 2921
= 2922 2817
= 2921 0
+ 2805 227
+ 2813 661
= 2926 2853
refl 2925
law 2928
subst 2927 227 2807 2836 2929
+ 224 2853
+ 2813 2832
= 2931 2932
+ 223 11
+ 223 0
+ 8 2935
= 2934 2936
all 2937
spec 37 111 257
spec 2938 2805 2939
spec 2933 96 2940
subst 2924 2925 2905 2930 2941
refl 2920
law 2943
subst 2923 2919 2905 2942 2944
+ 2901 0
+ 2814 2832
= 2946 2947
+ 2910 8
+ 2949 0
= 2950 2911
all 2951
spec 26 2806 257
spec 2952 111 2953
spec 2948 2899 2954
subst 2904 2920 2906 2945 2955
subst 2904 2906 2809 2918 2956
+ 2898 232
+ 2901 2782
= 2959 2946
+ 0 111
= 2782 2961
refl 232
law 2963
subst 2962 231 2805 2867 2964
refl 2958
law 2966
subst 2960 232 2899 2965 2967
+ 0 2782
= 2783 2969
= 2780 2833
refl 230
law 2972
subst 2971 229 2806 2859 2973
refl 233
law 2975
subst 2970 230 2898 2974 2976
subst 2784 2958 2900 2968 2977
subst 2784 2900 2809 2957 2978
subst 2784 2809 2786 2897 2979
subst 2784 2786 234 2804 2980
intro 2981
intro 2982
gen 2983
gen 2984
gen 2985
gen 2986
gen 2987
gen 2988
gen 2989
mp 244 2778 2990
intro 2991
+ 358 8
= 0 2993
= 2993 0
spec 6 0 257
= 2993 16
refl 217
law 2998
subst 2997 216 1 940 2999
subst 2995 5 0 2996 3000
subst 2994 217 0 3001 2999
subst 204 0 217 3002 257
intro 3003
gen 3004
gen 3005
gen 3006
mp 222 2992 3007
intro 3008
+ 0 54
spec 18 0 257
spec 17 54 3011
+ 8 54
= 0 3013
= 3013 0
s 2
s 926
= 3017 147
refl 3016
law 3019
subst 3018 2 0 1210 3020
addS 0 1
law 3022
subst 3015 3016 147 3021 3023
refl 3010
law 3025
subst 3014 3010 147 3024 3026
subst 651 3010 213 3012 3027
gen 3028
mp 215 3009 3029
intro 3030
= 227 0
+ 8 20
+ 20 96
= 3034 28
refl 3033
law 3036
subst 3035 20 0 257 3037
+ 0 96
= 227 3039
refl 205
law 3041
subst 3040 96 8 257 3042
subst 3032 3033 11 3038 3043
intro 3044
intro 3045
gen 3046
gen 3047
gen 3048
gen 3049
mp 212 3031 3050
intro 3051
imp 158 83
spec 197 0 257
spec 196 8 3054
mp 3053 3055 257
mp 166 257 3056
intro 3057
dne 3058
intro 3059
gen 3060
gen 3061
mp 202 3052 3062
intro 3063
imp 188 83
spec 169 0 257
spec 168 8 3066
imp 105 83
imp 3068 2334
spec 160 8 257
spec 3069 0 3070
mp 154 3071 257
mp 158 3067 3072
imp 204 105
spec 94 8 257
spec 3074 0 3075
refl 0
law 3077
subst 188 0 8 257 3078
mp 88 3076 3079
mp 92 257 3080
intro 3081
mp 3065 3073 3082
intro 3083
gen 3084
gen 3085
mp 198 3064 3086
intro 3087
mp 179 257 257
intro 3089
intro 3090
mp 186 257 3091
intro 3092
dne 3093
spec 86 8 257
mp 178 3094 3095
= 0 245
refl 5
law 3098
subst 3097 5 0 2996 3099
subst 88 5 8 3096 3100
intro 3101
gen 3102
gen 3103
mp 191 3088 3104
intro 3105
= 131 20
imp 3107 83
all 3108
imp 3109 83
spec 143 8 257
= 2703 20
imp 3112 83
all 3113
imp 3114 83
imp 92 2707
imp 3115 3116
s 111
+ 3118 0
= 3119 20
imp 3120 83
all 3121
imp 3122 83
= 3119 8
imp 3124 83
all 3125
imp 3126 83
imp 92 3127
imp 3123 3128
all 3129
spec 109 9 257
spec 3130 0 3131
spec 3117 8 3132
imp 204 83
imp 3134 2707
imp 105 3135
spec 169 8 257
spec 3136 0 3137
mp 92 3138 257
mp 162 3139 257
mp 166 3133 3140
mp 158 3141 257
mp 3110 3111 3142
intro 3143
dne 3144
intro 3145
intro 3146
gen 3147
gen 3148
mp 174 3106 3149
intro 3150
spec 152 0 257
mp 146 3152 257
= 3119 96
imp 3154 83
all 3155
imp 3156 83
spec 3155 0 257
+ 3118 8
= 3159 0
= 0 96
= 0 117
refl 119
law 3163
subst 3162 119 20 257 3164
refl 20
law 3166
subst 3161 20 119 3165 3167
= 3159 112
= 0 20
refl 8
law 3171
subst 3170 8 147 257 3172
+ 54 3039
+ 96 147
+ 111 9
= 0 3176
= 3176 0
+ 96 213
+ 111 971
= 3180 0
+ 54 97
+ 111 8
+ 54 3183
= 3184 213
= 112 2961
spec 18 96 257
spec 3186 0 3187
refl 3182
law 3189
subst 3185 97 3039 3188 3190
+ 111 213
+ 54 112
= 3192 3193
+ 224 11
+ 8 2832
= 3195 3196
all 3197
spec 37 96 257
spec 3198 54 3199
spec 3194 0 3200
subst 3181 3182 3174 3191 3201
= 3176 112
refl 3175
law 3204
subst 3203 147 213 3028 3205
subst 3178 3179 3174 3202 3206
subst 3177 3175 3174 3207 3205
+ 1123 0
+ 54 111
+ 3210 8
= 3211 0
+ 3210 0
= 3213 3193
+ 971 0
+ 54 11
= 3215 3216
all 3217
spec 26 54 257
spec 3218 96 3219
spec 3214 0 3220
subst 3212 3182 3174 3191 3221
= 3159 16
= 3118 0
+ 96 54
spec 3186 54 3187
+ 111 54
= 0 3227
= 3227 0
+ 96 1
s 3230
+ 111 1
s 3232
= 3233 147
add0 96
law 3235
refl 3231
law 3237
subst 3234 3230 96 3236 3238
addS 96 1
law 3240
subst 3229 3231 2702 3239 3241
refl 3225
law 3243
subst 3228 3225 2702 3242 3244
subst 3224 3225 1123 3226 3245
refl 2703
law 3247
subst 3223 2702 1123 3246 3248
subst 3160 3209 3174 3222 3249
subst 3160 3174 3175 3208 3250
subst 3169 147 8 3173 3251
subst 3160 119 20 3168 3252
mp 3112 3158 3253
intro 3254
mp 3157 257 3255
intro 3256
gen 3257
mp 150 3153 3258
intro 3259
dne 3260
mp 3115 257 3261
intro 3262
= 96 97
subst 188 0 1 257 3078
= 0 3230
refl 868
law 3267
subst 3266 868 20 870 3268
subst 3264 1 0 3265 3269
subst 841 28 8 257 3270
mp 40 257 3271
intro 3272
dne 3273
mp 3115 257 3274
intro 3275
mp 146 3263 3276
intro 3277
dne 3278
mp 3115 257 3279
intro 3280
gen 3281
mp 91 257 3282
intro 3283
dne 3284
intro 3285
intro 3286
gen 3287
gen 3288
mp 170 3151 3289
intro 3290
= 11 130
imp 3292 83
all 3293
imp 3294 83
imp 199 3295
all 3296
imp 160 3297
all 3298
imp 86 83
imp 3300 251
all 3301
ind 160
spec 86 0 257
mp 86 257 3304
intro 3305
dne 3306
intro 3307
gen 3308
mp 3302 3303 3309
= 28 2702
imp 3311 83
all 3312
imp 3313 83
= 11 3118
imp 3315 83
all 3316
imp 3317 83
spec 137 0 257
spec 136 20 3319
= 112 8
imp 3321 83
all 3322
imp 3323 83
imp 3324 83
= 11 111
imp 3326 83
all 3327
imp 3328 83
imp 3325 3329
spec 3330 0 257
= 3119 9
imp 3332 83
all 3333
imp 3334 83
imp 3324 3335
spec 137 20 257
spec 3336 0 3337
mp 105 3338 257
subst 3127 147 8 3173 3339
mp 3115 257 3340
intro 3341
mp 3068 3331 3342
mp 2334 3320 3343
subst 3318 147 8 3173 3344
mp 3314 257 3345
intro 3346
gen 3347
mp 150 3153 3348
intro 3349
dne 3350
mp 3295 257 3351
intro 3352
= 11 2702
imp 3354 83
all 3355
imp 3356 83
spec 86 9 257
subst 3357 1 0 3265 3358
mp 3295 257 3359
intro 3360
mp 146 3353 3361
intro 3362
dne 3363
intro 3364
gen 3365
intro 3366
gen 3367
mp 3299 3310 3368
mp 161 3291 3369
intro 3370
= 147 1
imp 3372 83
= 9 147
imp 3374 83
all 3375
imp 3376 83
imp 3373 3377
imp 152 3378
all 3379
imp 1810 83
= 1 147
imp 3382 83
all 3383
imp 3384 83
imp 3381 3385
ind 152
mp 1810 257 1816
intro 3388
dne 3389
intro 3390
mp 3386 3387 3391
= 147 147
spec 3375 0 257
refl 147
law 3395
mp 3393 3394 3396
intro 3397
intro 3398
intro 3399
gen 3400
mp 3380 3392 3401
mp 153 3371 3402
intro 3403
nz 0
law 3405
+ 8 147
= 3407 926
+ 0 9
= 3409 2
= 9 1
imp 3410 3411
+ 0 130
= 3413 16
= 130 8
imp 3414 3415
all 3416
spec 49 147 257
spec 3417 1 3418
spec 3412 8 3419
+ 20 9
= 3421 0
+ 130 8
= 3423 0
= 0 868
refl 926
law 3426
subst 3425 926 8 928 3427
subst 3424 8 926 3428 257
+ 54 16
= 0 3423
+ 1151 8
= 3432 0
+ 54 21
= 3434 213
= 28 45
spec 18 8 257
spec 3436 0 3437
refl 3216
law 3439
subst 3435 11 16 3438 3440
+ 1151 0
+ 54 28
= 3442 3443
spec 3218 8 3219
spec 3444 0 3445
subst 3433 3216 3430 3441 3446
= 3423 16
spec 3436 54 3437
+ 20 54
= 0 3450
= 3450 0
s 868
= 3453 147
refl 3017
law 3455
subst 3454 926 8 928 3456
addS 8 1
law 3458
subst 3452 3017 9 3457 3459
refl 3013
law 3461
subst 3451 3013 9 3460 3462
subst 656 3013 971 3449 3463
refl 10
law 3465
subst 3448 9 971 3464 3466
subst 3424 3215 3430 3447 3467
subst 3431 10 3430 3468 3466
+ 8 213
+ 20 971
= 3471 0
+ 20 213
= 3473 3443
+ 96 11
+ 8 97
= 3475 3476
all 3477
spec 37 8 257
spec 3478 54 3479
spec 3474 0 3480
subst 3472 3216 3430 3441 3481
= 3421 28
refl 3407
law 3484
subst 3483 147 213 3028 3485
subst 3422 3470 3430 3482 3486
subst 3422 3430 10 3469 3487
subst 3422 10 926 3429 3488
mp 3408 3420 3489
mp 3372 3406 3490
mp 83 257 3491
intro 3492
gen 3493
mp 141 257 3494
intro 3495
dne 3496
intro 3497
gen 3498
mp 144 3404 3499
intro 3500
= 2703 130
imp 3502 83
all 3503
imp 3504 83
spec 3503 0 257
+ 2702 8
= 3507 147
= 0 119
refl 28
law 3510
subst 3509 28 8 257 3511
subst 3170 8 28 3512 3172
= 3507 0
+ 54 45
s 28
s 119
= 0 3517
= 3517 0
+ 45 54
+ 8 96
+ 3521 54
= 3522 0
+ 0 1151
= 3470 3216
spec 37 0 257
spec 36 54 3526
spec 3525 20 3527
+ 0 3450
+ 8 3225
= 3530 11
= 97 3039
spec 18 20 257
spec 3532 54 3533
refl 3529
law 3535
subst 3531 3450 1151 3534 3536
+ 3521 0
= 3538 3476
spec 26 0 257
spec 25 20 3540
spec 3539 54 3541
subst 3523 3529 3524 3537 3542
subst 3523 3524 3515 3528 3543
s 45
= 0 3522
+ 45 1
s 3547
+ 3521 1
s 3549
= 3550 147
add0 45
law 3552
refl 3548
law 3554
subst 3551 3547 45 3553 3555
addS 45 1
law 3557
subst 3523 3548 3545 3556 3558
refl 3520
law 3560
subst 3546 3520 3545 3559 3561
= 3517 147
spec 3532 0 3533
refl 3516
law 3565
subst 3563 28 45 3564 3566
subst 3519 3545 3520 3562 3567
subst 3519 3520 3515 3544 3568
subst 3518 3516 3515 3569 3566
+ 1123 8
= 3571 0
+ 54 119
= 3573 213
refl 3443
law 3575
subst 3574 28 45 3564 3576
= 3209 3182
spec 3218 20 3219
spec 3578 0 3579
subst 3572 3443 3515 3577 3580
= 3507 16
= 2702 0
= 0 3225
= 3225 0
= 3231 147
refl 3453
law 3587
subst 3586 868 20 870 3588
addS 20 1
law 3590
subst 3585 3453 130 3589 3591
refl 3450
law 3593
subst 3584 3450 130 3592 3594
subst 3583 3450 1151 3534 3595
refl 131
law 3597
subst 3582 130 1151 3596 3598
subst 3514 3442 3515 3581 3599
subst 3514 3515 3516 3570 3600
subst 3508 28 8 3513 3601
mp 132 3506 3602
intro 3603
mp 3505 257 3604
intro 3605
gen 3606
mp 91 257 3607
intro 3608
dne 3609
intro 3610
gen 3611
gen 3612
mp 138 3501 3613
intro 3614
= 2275 117
imp 3616 83
all 3617
imp 3618 83
= 2290 330
imp 3620 83
all 3621
imp 3622 83
+ 330 11
= 3624 117
spec 3621 11 257
+ 2289 21
= 3627 3039
+ 224 8
= 0 224
+ 223 20
= 0 3631
refl 3629
law 3633
subst 3632 3629 111 257 3634
refl 111
law 3636
subst 3630 111 3629 3635 3637
+ 3631 0
= 3627 3639
= 0 3183
refl 97
law 3642
subst 3641 97 20 257 3643
subst 3161 20 97 3644 3167
= 3627 0
+ 96 224
+ 8 3647
+ 0 3648
+ 3629 97
+ 3631 3183
= 0 3651
= 3651 0
+ 8 224
+ 3654 3039
+ 20 223
+ 8 111
+ 3656 3657
= 3658 0
+ 0 3647
+ 8 3660
spec 3478 0 3479
spec 35 3647 3662
+ 224 3039
+ 8 3664
+ 223 3657
+ 20 3666
= 3667 28
= 3666 0
+ 0 330
+ 8 2289
= 3671 11
+ 0 223
= 2935 3673
spec 18 224 257
spec 3674 96 3675
refl 3670
law 3677
subst 3672 330 3647 3676 3678
+ 435 11
+ 8 2885
= 3680 3681
all 3682
spec 37 224 257
spec 3683 0 3684
spec 2937 96 3685
subst 3669 3670 3660 3679 3686
refl 3665
law 3688
subst 3668 3664 3660 3687 3689
+ 3656 0
+ 20 2935
= 3691 3692
= 2259 3475
all 3694
spec 26 8 257
spec 3695 224 3696
spec 3693 3039 3697
subst 3659 3665 3661 3690 3698
subst 3659 3661 3649 3663 3699
+ 3654 97
+ 3656 3183
= 3702 3691
refl 3701
law 3704
subst 3703 97 3039 3188 3705
+ 0 3183
= 3651 3707
spec 3674 8 3675
refl 3650
law 3710
subst 3708 3629 3654 3709 3711
subst 3653 3701 3655 3706 3712
subst 3653 3655 3649 3700 3713
subst 3652 3650 3649 3714 3711
+ 3647 16
+ 111 223
+ 3717 3033
= 3718 0
+ 0 3654
+ 96 3720
+ 8 3656
+ 111 3722
= 3723 0
+ 96 3654
+ 0 3725
+ 111 3656
+ 8 3727
= 3728 11
+ 111 28
+ 20 112
= 3730 3731
spec 3198 8 3199
spec 3732 224 3733
refl 3726
law 3735
subst 3729 3725 3648 3734 3736
+ 111 11
+ 8 112
= 3738 3739
spec 3198 0 3199
spec 3740 3654 3741
subst 3724 3726 3649 3737 3742
+ 224 16
+ 96 3744
+ 223 3033
+ 111 3746
= 3747 112
= 3746 0
+ 0 3629
+ 8 3631
= 3751 11
refl 3750
law 3753
subst 3752 3629 3654 3709 3754
spec 2937 8 3685
subst 3749 3750 3720 3755 3756
refl 3745
law 3758
subst 3748 3744 3720 3757 3759
+ 3717 0
+ 111 2935
= 3761 3762
+ 3629 0
= 3764 3195
all 3765
spec 26 96 257
spec 3766 224 3767
spec 3763 16 3768
subst 3719 3745 3721 3760 3769
subst 3719 3721 3649 3743 3770
+ 3647 11
+ 3717 21
= 3773 3761
refl 3772
law 3775
subst 3774 11 16 3438 3776
+ 0 21
= 3627 3778
refl 3624
law 3780
subst 3779 330 3647 3676 3781
subst 3646 3772 3716 3777 3782
subst 3646 3716 3649 3771 3783
subst 3646 3649 3650 3715 3784
subst 3640 97 20 3645 3785
subst 3628 3629 111 3638 3786
mp 3625 3626 3787
intro 3788
mp 3623 257 3789
intro 3790
gen 3791
mp 100 257 3792
intro 3793
dne 3794
mp 3619 257 3795
intro 3796
gen 3797
mp 115 257 3798
intro 3799
dne 3800
intro 3801
intro 3802
gen 3803
gen 3804
gen 3805
gen 3806
mp 129 3615 3807
intro 3808
= 112 20
imp 3810 83
all 3811
imp 3812 83
= 2832 96
imp 3814 83
all 3815
imp 3816 83
= 3738 20
spec 3815 11 257
+ 224 21
= 3820 0
= 3820 16
= 0 111
= 0 847
refl 3183
law 3825
subst 3824 3183 96 257 3826
refl 96
law 3828
subst 3823 96 3183 3827 3829
+ 0 3657
+ 3183 0
+ 847 8
= 0 3833
= 3833 0
+ 3657 0
+ 20 224
+ 3837 8
= 3838 0
+ 8 2961
spec 35 111 3662
+ 20 3629
= 3842 28
spec 2834 0 2835
refl 3739
law 3845
subst 3843 112 2961 3844 3846
+ 3837 0
+ 20 2832
= 3848 3849
spec 3695 111 3696
spec 3850 0 3851
subst 3839 3739 3840 3847 3852
subst 3839 3840 3831 3841 3853
= 3833 16
spec 2834 8 2835
refl 3832
law 3857
subst 3855 3183 3657 3856 3858
subst 3835 3836 3831 3854 3859
subst 3834 3832 3831 3860 3858
+ 111 16
+ 224 3033
= 3863 0
+ 8 847
= 3865 11
refl 3707
law 3867
subst 3866 3183 3657 3856 3868
spec 2938 0 2939
spec 3197 8 3870
subst 3864 3707 3831 3869 3871
= 3820 2832
refl 3738
law 3874
subst 3873 11 16 3438 3875
subst 3821 3862 3831 3872 3876
subst 3821 3831 3832 3861 3877
subst 3822 3183 96 3830 3878
subst 3821 97 20 3645 3879
mp 3818 3819 3880
intro 3881
mp 3817 257 3882
intro 3883
gen 3884
mp 100 257 3885
intro 3886
dne 3887
mp 3813 257 3888
intro 3889
gen 3890
mp 100 257 3891
intro 3892
dne 3893
intro 3894
intro 3895
gen 3896
gen 3897
gen 3898
mp 110 3809 3899
intro 3900
= 926 0
spec 90 1 257
= 868 0
subst 3904 8 0 257 928
mp 3902 3903 3905
intro 3906
intro 3907
gen 3908
gen 3909
mp 95 3901 3910
intro 3911
spec 84 0 257
mp 6 3913 2996
intro 3914
gen 3915
mp 87 3912 3916
intro 3917
* 205 8
= 3919 0
* 0 21
* 8 205
= 3922 0
* 0 20
+ 3924 64
* 8 96
* 8 20
+ 3926 3927
= 3928 0
+ 70 64
+ 2792 3927
= 3931 2794
spec 66 0 257
spec 65 8 3933
refl 3930
law 3935
subst 3932 64 59 3934 3936
+ 0 3927
= 3928 3938
spec 65 20 3933
refl 3925
law 3941
subst 3939 3924 70 3940 3942
subst 3929 3930 77 3937 3943
* 8 97
+ 3926 59
= 3945 3946
spec 74 0 257
spec 73 20 3948
spec 3947 8 3949
subst 3923 3925 77 3944 3950
* 205 0
* 0 205
= 3952 3953
spec 66 21 257
spec 3954 0 3955
subst 3920 3921 77 3951 3956
gen 3957
gen 3958
gen 3959
mp 81 3918 3960
intro 3961
* 20 3407
* 20 147
+ 69 3964
= 3963 3965
imp 72 3966
all 3967
* 8 2
* 8 1
+ 59 3970
= 3969 3971
ind 72
* 20 926
= 3974 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3978 3979
* 20 1
= 0 3981
mul0 8
law 3983
refl 3970
law 3985
subst 3982 3970 1 3984 3986
refl 3977
law 3988
subst 3980 1 3970 3987 3989
= 0 3978
add0 59
law 3992
subst 3991 3977 59 3993 3989
subst 3976 3977 3971 3990 3994
= 3974 70
refl 3969
law 3997
subst 3996 2 0 1210 3998
subst 3975 59 3971 3995 3999
mp 3972 3973 4000
* 96 3421
= 4002 0
* 20 12
s 21
* 96 4005
= 4006 0
+ 68 20
* 96 21
+ 4009 96
= 4010 0
+ 71 20
* 96 20
+ 4013 2792
+ 4014 96
= 4015 0
+ 70 20
+ 69 4017
+ 2792 96
+ 4013 4019
+ 4013 0
= 4020 4021
* 96 9
= 0 4023
mulS 20 0
law 4025
refl 3964
law 4027
subst 4024 3964 4017 4026 4028
refl 4018
law 4030
subst 4022 4017 3964 4029 4031
+ 4014 0
+ 4013 2794
= 4033 4034
* 111 96
+ 4036 8
+ 4037 0
+ 4036 11
= 4038 4039
all 4040
spec 26 69 257
spec 4041 70 4042
spec 4035 20 4043
subst 4016 4018 3965 4032 4044
= 4010 3039
refl 4008
law 4047
subst 4046 68 71 257 4048
subst 4011 4012 3965 4045 4049
mulS 20 11
law 4051
subst 4007 4008 3965 4050 4052
* 96 0
= 4002 4054
addS 8 0
law 4056
refl 3963
law 4058
subst 4055 3407 12 4057 4059
subst 4003 4004 3965 4053 4060
intro 4061
gen 4062
mp 3968 4001 4063
gen 4064
gen 4065
mp 75 3962 4066
intro 4067
* 8 147
* 147 8
= 4069 4070
imp 65 4071
all 4072
* 0 1
= 4074 51
ind 65
= 3970 0
= 0 369
refl 51
law 4079
subst 4078 51 1 910 4080
mul0 0
law 4082
subst 4077 1 51 4081 4083
mp 4075 4076 4084
* 20 9
= 4086 0
+ 59 8
+ 69 20
= 4089 0
+ 64 8
* 9 20
= 0 4092
spec 62 0 257
spec 61 8 4094
refl 4070
law 4096
subst 4093 4070 4091 4095 4097
= 4089 45
refl 4088
law 4100
subst 4099 59 64 257 4101
subst 4090 4091 4070 4098 4102
mulS 8 0
law 4104
subst 4087 4088 4070 4103 4105
intro 4106
gen 4107
mp 4073 4085 4108
gen 4109
mp 67 4068 4110
intro 4111
* 9 147
+ 4069 147
= 4113 4114
imp 61 4115
all 4116
* 147 1
+ 4074 1
= 4118 4119
ind 61
* 9 1
= 4122 0
+ 3970 1
= 0 4124
add0 4074
law 4126
refl 4119
law 4128
subst 4125 4119 4074 4127 4129
= 0 3970
refl 4074
law 4132
subst 4131 4074 1 4083 4133
subst 1379 4074 4119 4130 4134
mul0 147
law 4136
subst 4123 1 4119 4135 4137
mp 4120 4121 4138
* 130 9
= 4140 0
+ 58 9
* 130 8
+ 4143 130
= 4144 0
+ 60 9
+ 69 8
+ 4147 130
= 4148 0
+ 60 8
s 4150
+ 4147 20
s 4152
= 4153 0
+ 4088 0
s 4155
+ 4089 8
s 4157
= 4158 0
+ 4088 147
+ 4089 9
= 4161 3409
= 0 4086
refl 4069
law 4164
subst 4163 4069 4088 4105 4165
refl 4160
law 4167
subst 4162 4088 4069 4166 4168
= 0 4161
addS 4088 0
law 4171
subst 4170 4160 4156 4172 4168
subst 4159 4160 4114 4169 4173
= 4153 147
+ 4147 0
+ 3979 8
= 4176 4177
+ 4013 8
+ 4179 0
+ 4021 8
= 4180 4181
all 4182
spec 32 59 257
spec 4183 0 4184
spec 4178 8 4185
refl 4151
law 4187
subst 4175 4150 4155 4186 4188
subst 4154 4156 4114 4174 4189
addS 60 8
law 4191
subst 4149 4151 4114 4190 4192
= 4144 3413
refl 4142
law 4195
subst 4194 58 60 257 4196
subst 4145 4146 4114 4193 4197
mulS 9 0
law 4199
subst 4141 4142 4114 4198 4200
intro 4201
gen 4202
mp 4117 4139 4203
gen 4204
mp 63 4112 4205
intro 4206
* 54 147
= 4208 147
imp 56 4209
all 4210
* 54 1
= 4212 1
ind 56
mul0 54
law 4215
mp 4213 4214 4216
* 54 9
= 4218 0
+ 55 54
+ 356 54
= 4221 0
+ 55 1
s 4223
+ 356 1
s 4225
= 4226 0
s 55
s 356
= 4229 147
refl 4228
law 4231
subst 4230 55 0 257 4232
= 4226 147
add0 55
law 4235
refl 4224
law 4237
subst 4234 4223 55 4236 4238
subst 4227 4228 147 4233 4239
addS 55 1
law 4241
subst 4222 4224 147 4240 4242
mulS 54 0
law 4244
subst 4219 4220 147 4243 4245
intro 4246
gen 4247
mp 4211 4217 4248
mp 57 4207 4249
intro 4250
* 1 147
= 4252 1
imp 52 4253
all 4254
* 1 1
= 4256 1
ind 52
mul0 1
law 4259
mp 4257 4258 4260
* 1 9
= 4262 0
+ 369 1
= 4264 0
add0 51
law 4266
subst 4265 51 1 257 4267
mulS 1 0
law 4269
subst 4263 601 1 4268 4270
intro 4271
gen 4272
mp 4255 4261 4273
mp 53 4251 4274
intro 4275
= 97 28
= 96 20
imp 4277 4278
= 112 11
imp 4280 840
all 4281
spec 43 20 257
spec 4282 8 4283
spec 4279 0 4284
= 3521 0
spec 17 8 3011
subst 4286 16 11 4287 257
subst 1580 45 11 4288 3564
mp 39 4285 4289
intro 4290
gen 4291
gen 4292
gen 4293
mp 50 4276 4294
intro 4295
+ 20 147
= 4297 3407
imp 4298 40
imp 41 4299
all 4300
= 926 2
imp 4302 88
ind 41
subst 3904 2 0 1210 257
subst 204 926 0 4305 3428
intro 4306
mp 4303 4304 4307
= 3516 12
inj 28 11
law 4310
+ 96 9
= 4312 0
subst 4313 3407 12 4057 257
= 0 4312
addS 20 0
law 4316
refl 4297
law 4318
subst 4315 4297 3516 4317 4319
subst 3519 4297 12 4314 4320
mp 4309 4311 4321
mp 39 257 4322
intro 4323
intro 4324
gen 4325
mp 4301 4308 4326
gen 4327
gen 4328
mp 44 4296 4329
intro 4330
+ 96 21
= 4332 0
+ 3033 0
+ 3034 0
+ 20 97
= 4335 4336
spec 3695 20 3696
spec 4337 0 4338
= 1920 16
spec 3532 8 3533
refl 22
law 4342
subst 4340 21 3033 4341 4343
subst 2170 4334 34 4339 4344
= 0 1920
+ 96 28
= 1837 4347
= 3832 3738
all 4349
spec 26 20 257
spec 4350 8 4351
spec 4348 0 4352
subst 4346 22 23 4353 4343
subst 4333 22 34 4345 4354
gen 4355
gen 4356
gen 4357
mp 38 4331 4358
intro 4359
+ 20 16
+ 119 20
= 0 4362
spec 4350 0 4351
spec 3694 8 4364
refl 29
law 4366
subst 4363 29 4361 4365 4367
= 4332 97
refl 23
law 4370
subst 4369 11 16 3438 4371
subst 4333 4361 29 4368 4372
subst 2170 23 29 4373 4353
gen 4374
gen 4375
gen 4376
mp 33 4360 4377
intro 4378
+ 20 3407
= 346 4380
imp 24 4381
all 4382
+ 11 1
+ 8 2
= 4384 4385
ind 24
+ 21 1
= 4388 0
= 0 926
refl 2
law 4391
subst 4390 2 0 1210 4392
refl 11
law 4394
subst 1887 0 2 4393 4395
add0 11
law 4397
subst 4389 11 4385 4396 4398
mp 4386 4387 4399
s 23
s 4332
= 4402 0
+ 20 12
+ 96 4005
= 4405 97
= 0 3421
subst 4407 3407 12 4057 3485
refl 4404
law 4409
subst 4406 12 3407 4408 4410
= 0 4405
addS 20 11
law 4413
subst 4412 4404 4401 4414 4410
subst 4403 4404 4380 4411 4415
= 1921 147
refl 1973
law 4418
subst 4417 22 23 257 4419
subst 2165 4401 4380 4416 4420
addS 21 0
law 4422
subst 364 1973 4380 4421 4423
intro 4424
gen 4425
mp 4383 4400 4426
gen 4427
gen 4428
mp 27 4379 4429
intro 4430
+ 147 8
= 3407 4432
imp 17 4433
all 4434
= 2 5
ind 17
subst 3902 0 5 3100 1210
mp 4436 4437 4438
= 4005 0
s 16
+ 9 20
= 0 4442
spec 14 0 257
spec 13 8 4444
refl 4432
law 4446
subst 4443 4432 4441 4445 4447
= 4005 147
refl 12
law 4450
subst 4449 11 16 257 4451
subst 4440 4441 4432 4448 4452
subst 3422 12 4432 4453 4057
intro 4454
gen 4455
mp 4435 4439 4456
gen 4457
mp 19 4431 4458
intro 4459
+ 9 147
s 3407
= 4461 4462
imp 13 4463
all 4464
+ 147 1
= 4466 3016
ind 13
+ 9 1
= 4469 0
subst 3374 0 2 4393 3396
add0 147
law 4472
subst 4470 147 3016 4471 4473
mp 4467 4468 4474
+ 130 9
= 4476 0
s 10
s 3423
= 4479 0
s 12
s 4005
= 4482 147
refl 4481
law 4484
subst 4483 12 3407 4408 4485
= 4479 147
refl 4478
law 4488
subst 4487 10 12 257 4489
subst 4480 4481 4462 4486 4490
addS 9 0
law 4492
subst 4477 4478 4462 4491 4493
intro 4494
gen 4495
mp 4465 4475 4496
gen 4497
mp 15 4460 4498
intro 4499
+ 1 147
= 4501 147
imp 6 4502
all 4503
ind 6
mp 600 4505 876
+ 1 9
= 4507 0
s 5
= 1971 147
refl 4509
law 4511
subst 4510 5 0 257 4512
addS 1 0
law 4514
subst 4508 4509 147 4513 4515
intro 4516
gen 4517
mp 4504 4506 4518
mp 7 4500 4519
intro 4520
gen 1210
mp 4 4521 4522"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 9 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((n1 + n2) = (n1 + n3)) → (n2 = n3)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → (((n1 + n2) = (n1 + n3)) → (n2 = n3)))))))) :=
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
