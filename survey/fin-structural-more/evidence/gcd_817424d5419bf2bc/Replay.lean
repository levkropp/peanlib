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
s 10
+ 11 2
= 12 4
imp 13 6
all 14
imp 15 6
z
s 17
+ 10 18
+ 2 18
= 19 20
= 10 2
imp 21 22
imp 16 23
imp 9 24
all 25
all 26
all 27"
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
+ 8 54
+ 292 260
s 293
+ 294 0
= 295 293
imp 296 83
all 297
imp 298 83
+ 0 54
+ 300 245
spec 143 301 257
+ 20 54
+ 303 9
+ 304 0
= 305 293
imp 306 83
all 307
imp 308 83
= 295 304
imp 310 83
all 311
imp 312 83
+ 303 270
s 314
+ 315 0
+ 96 54
+ 317 130
= 316 318
imp 319 83
all 320
imp 321 83
+ 318 0
= 323 8
imp 324 83
all 325
imp 326 83
= 316 8
imp 328 83
all 329
imp 330 83
imp 327 331
imp 322 332
+ 1 111
+ 317 334
s 335
+ 336 0
= 337 20
imp 338 83
all 339
imp 340 83
= 337 8
imp 342 83
all 343
imp 344 83
imp 92 345
imp 341 346
all 347
+ 292 147
s 301
spec 109 350 257
spec 348 349 351
spec 333 301 352
+ 350 1
= 354 349
spec 311 1 257
+ 294 1
= 357 0
* 54 8
s 54
+ 216 360
+ 359 361
+ 55 362
= 0 304
= 304 0
+ 216 54
+ 359 366
+ 51 367
* 1 8
+ 369 366
+ 55 370
+ 368 371
+ 367 370
= 373 362
+ 1 54
= 375 54
* 54 20
* 1 96
+ 378 54
+ 377 379
+ 216 379
+ 380 381
+ 378 360
+ 377 383
= 382 384
+ 51 380
+ 55 381
+ 386 387
+ 55 384
= 388 389
imp 385 390
imp 376 391
* 54 96
* 1 111
+ 394 54
+ 393 395
+ 378 395
+ 396 397
= 398 8
+ 51 396
+ 55 397
+ 400 401
+ 55 8
= 402 403
imp 399 404
imp 376 405
all 406
= 375 20
* 54 111
* 1 224
+ 410 54
+ 409 411
+ 394 411
+ 412 413
= 414 8
+ 51 412
+ 55 413
+ 416 417
= 418 234
imp 415 419
imp 408 420
all 421
all 422
* 54 224
* 1 223
+ 425 54
+ 424 426
+ 427 96
= 428 8
+ 51 427
+ 55 96
+ 430 431
= 432 234
imp 429 433
imp 408 434
all 435
all 436
all 437
+ 51 111
+ 439 431
= 440 234
imp 228 441
imp 408 442
all 443
all 444
all 445
all 446
+ 1 224
= 448 20
+ 439 232
= 450 234
imp 228 451
imp 449 452
all 453
all 454
all 455
all 456
all 457
spec 243 1 257
spec 458 54 459
spec 447 367 460
spec 438 370 461
spec 423 54 462
spec 407 362 463
spec 392 0 464
spec 6 54 257
mp 376 465 466
+ 366 366
= 468 361
+ 54 1
= 470 54
+ 379 379
= 472 383
+ 55 379
+ 51 379
+ 474 475
+ 55 383
= 476 477
imp 473 478
imp 471 479
+ 395 395
= 481 8
+ 55 395
+ 51 395
+ 483 484
= 485 403
imp 482 486
imp 471 487
all 488
= 470 20
+ 411 411
= 491 8
+ 55 411
+ 51 411
+ 493 494
= 495 234
imp 492 496
imp 490 497
all 498
all 499
+ 426 96
= 501 8
+ 55 426
+ 51 96
+ 503 504
= 505 234
imp 502 506
imp 490 507
all 508
all 509
all 510
+ 55 111
+ 512 504
= 513 234
imp 228 514
imp 490 515
all 516
all 517
all 518
all 519
+ 54 224
= 521 20
+ 512 232
= 523 234
imp 228 524
imp 522 525
all 526
all 527
all 528
all 529
all 530
spec 243 54 257
spec 531 1 532
spec 520 366 533
spec 511 366 534
spec 500 54 535
spec 489 361 536
spec 480 8 537
spec 3 54 257
mp 471 538 539
+ 54 54
= 541 360
+ 1 1
= 543 1
+ 51 54
+ 545 545
+ 51 360
= 546 547
imp 542 548
imp 544 549
= 541 8
+ 51 8
= 546 552
imp 551 553
imp 544 554
all 555
= 543 20
= 546 234
imp 551 558
imp 557 559
all 560
all 561
+ 54 96
= 563 8
+ 545 504
= 565 234
imp 564 566
imp 557 567
all 568
all 569
all 570
+ 439 504
= 572 234
imp 228 573
imp 557 574
all 575
all 576
all 577
all 578
spec 458 1 459
spec 579 54 580
spec 571 54 581
spec 562 1 582
spec 556 360 583
spec 550 20 584
spec 3 1 257
mp 544 585 586
= 541 0
s 470
= 589 147
refl 589
law 591
subst 590 470 54 539 592
addS 54 1
law 594
subst 588 589 360 593 595
mp 542 587 596
mp 469 540 597
mp 374 467 598
= 147 371
= 292 368
+ 369 380
= 303 602
= 9 0
+ 602 0
= 304 605
imp 604 606
imp 603 607
= 317 8
= 130 0
= 318 11
imp 610 611
imp 609 612
all 613
+ 111 54
= 615 8
+ 615 20
= 617 11
imp 204 618
imp 616 619
all 620
all 621
spec 211 292 257
spec 622 147 623
spec 614 368 624
spec 608 371 625
= 303 0
+ 216 1
+ 359 628
+ 51 629
+ 51 370
+ 630 631
+ 629 370
= 633 367
+ 378 1
+ 377 635
+ 636 381
= 637 380
+ 51 636
+ 51 381
+ 639 640
= 641 386
imp 638 642
imp 544 643
+ 394 1
+ 393 645
+ 646 397
= 647 8
+ 51 646
+ 51 397
+ 649 650
= 651 552
imp 648 652
imp 544 653
all 654
+ 410 1
+ 409 656
+ 657 413
= 658 8
+ 51 657
+ 51 413
+ 660 661
= 662 234
imp 659 663
imp 557 664
all 665
all 666
+ 425 1
+ 424 668
+ 669 96
= 670 8
+ 51 669
+ 672 504
= 673 234
imp 671 674
imp 557 675
all 676
all 677
all 678
spec 579 629 580
spec 679 370 680
spec 667 1 681
spec 655 367 682
spec 644 0 683
mp 544 684 586
+ 628 366
= 686 366
+ 635 379
= 688 379
+ 55 635
+ 690 475
= 691 474
imp 689 692
imp 471 693
+ 645 395
= 695 8
+ 55 645
+ 697 484
= 698 403
imp 696 699
imp 471 700
all 701
+ 656 411
= 703 8
+ 55 656
+ 705 494
= 706 234
imp 704 707
imp 490 708
all 709
all 710
+ 668 96
= 712 8
+ 55 668
+ 714 504
= 715 234
imp 713 716
imp 490 717
all 718
all 719
all 720
spec 520 628 533
spec 721 366 722
spec 711 54 723
spec 702 366 724
spec 694 8 725
mp 471 726 539
+ 51 1
+ 728 545
= 729 545
imp 376 730
imp 544 731
= 375 8
= 729 552
imp 733 734
imp 544 735
all 736
= 729 234
imp 733 738
imp 557 739
all 740
all 741
= 270 8
+ 728 504
= 744 234
imp 743 745
imp 557 746
all 747
all 748
all 749
spec 579 1 580
spec 750 54 751
spec 742 1 752
spec 737 54 753
spec 732 20 754
mp 544 755 586
mp 376 756 466
mp 687 727 757
mp 634 685 758
= 54 631
= 8 630
+ 369 636
= 20 762
= 54 0
+ 762 0
= 303 765
imp 764 766
imp 763 767
= 317 11
imp 764 769
imp 203 770
all 771
= 111 8
= 117 11
imp 204 774
imp 773 775
all 776
all 777
spec 211 8 257
spec 778 54 779
spec 772 630 780
spec 768 631 781
= 0 762
= 762 0
spec 6 8 257
+ 1 629
+ 1 636
= 787 5
= 636 0
+ 8 1
add0 8
law 791
+ 8 628
+ 20 635
= 794 28
= 635 0
add0 1
law 797
= 635 2
spec 52 20 257
refl 628
law 801
subst 799 216 1 800 802
subst 796 543 1 798 803
refl 793
law 805
subst 795 628 1 804 806
+ 0 635
= 636 808
spec 56 8 257
refl 629
law 811
subst 809 359 8 810 812
subst 789 793 790 807 813
subst 789 790 8 792 814
refl 786
law 816
subst 788 629 8 815 817
+ 0 636
= 762 819
spec 52 0 257
refl 630
law 822
subst 820 51 1 821 823
subst 784 786 245 818 824
subst 784 245 8 785 825
subst 783 630 8 826 823
mp 761 782 827
= 54 370
+ 369 0
= 54 830
imp 764 831
spec 221 0 257
spec 220 54 833
spec 832 370 834
= 54 366
= 54 217
imp 764 837
+ 378 0
= 8 839
imp 88 840
all 841
spec 221 8 257
spec 842 54 843
spec 838 366 844
= 54 54
= 54 839
imp 764 847
+ 394 0
= 8 849
imp 88 850
all 851
spec 221 20 257
spec 852 54 853
spec 848 54 854
refl 54
law 856
mp 846 855 857
mp 836 845 858
mp 829 835 859
mp 760 828 860
subst 627 632 368 759 861
mp 601 626 862
+ 54 8
= 864 0
+ 369 628
+ 55 866
+ 631 867
+ 370 866
= 869 370
+ 216 635
+ 381 871
= 872 381
+ 55 871
+ 640 874
= 875 387
imp 873 876
imp 376 877
+ 378 645
+ 397 879
= 880 8
+ 55 879
+ 650 882
= 883 403
imp 881 884
imp 376 885
all 886
+ 394 656
+ 413 888
= 889 8
+ 55 888
+ 661 891
= 892 234
imp 890 893
imp 408 894
all 895
all 896
+ 410 426
+ 898 96
= 899 8
+ 51 898
+ 901 431
= 902 234
imp 900 903
imp 408 904
all 905
all 906
all 907
spec 447 370 460
spec 908 866 909
spec 897 54 910
spec 887 370 911
spec 878 0 912
mp 376 913 466
+ 366 628
= 915 366
+ 379 635
= 917 379
+ 51 635
+ 475 919
= 920 475
imp 918 921
imp 544 922
+ 395 645
= 924 8
+ 51 645
+ 484 926
= 927 552
imp 925 928
imp 544 929
all 930
+ 411 656
= 932 8
+ 51 656
+ 494 934
= 935 234
imp 933 936
imp 557 937
all 938
all 939
+ 51 426
+ 941 504
= 942 234
imp 502 943
imp 557 944
all 945
all 946
all 947
spec 579 366 580
spec 948 628 949
spec 940 1 950
spec 931 366 951
spec 923 8 952
mp 544 953 586
+ 545 728
= 955 545
imp 471 956
imp 544 957
= 470 8
= 955 552
imp 959 960
imp 544 961
all 962
= 955 234
imp 959 964
imp 557 965
all 966
all 967
spec 571 1 581
spec 968 1 969
spec 963 54 970
spec 958 20 971
mp 544 972 586
mp 471 973 539
mp 916 954 974
mp 870 914 975
= 0 867
+ 369 381
= 54 978
+ 978 0
= 864 980
imp 88 981
imp 979 982
= 54 8
+ 54 20
= 985 11
imp 204 986
imp 984 987
all 988
all 989
spec 211 54 257
spec 990 0 991
spec 989 631 992
spec 983 867 993
mp 760 994 860
+ 359 871
= 0 996
= 996 0
add0 0
law 999
+ 0 866
+ 8 871
= 1002 11
= 871 0
+ 1 628
+ 1 635
= 1006 5
refl 1005
law 1008
subst 1007 628 1 804 1009
= 871 808
spec 52 8 257
refl 866
law 1013
subst 1011 369 1 1012 1014
subst 1004 1005 543 1010 1015
subst 1004 543 1 798 1016
refl 1001
law 1018
subst 1003 866 1 1017 1019
+ 0 871
= 996 1021
spec 56 0 257
refl 867
law 1024
subst 1022 55 0 1023 1025
subst 998 1001 2 1020 1026
subst 998 2 0 1000 1027
subst 997 867 0 1028 1025
mp 977 995 1029
subst 865 868 371 976 1030
spec 214 0 257
subst 604 213 371 1031 1032
mp 600 863 1033
subst 365 372 363 599 1034
refl 349
law 1036
subst 364 349 363 1035 1037
+ 51 866
+ 363 1039
+ 362 866
= 1041 362
+ 384 871
= 1043 384
+ 51 871
+ 389 1045
= 1046 389
imp 1044 1047
imp 471 1048
+ 394 360
+ 393 1050
+ 1051 879
= 1052 8
+ 55 1051
+ 51 879
+ 1054 1055
= 1056 403
imp 1053 1057
imp 471 1058
all 1059
+ 410 360
+ 409 1061
+ 1062 888
= 1063 8
+ 55 1062
+ 51 888
+ 1065 1066
= 1067 234
imp 1064 1068
imp 490 1069
all 1070
all 1071
+ 425 360
+ 424 1073
+ 1074 96
= 1075 8
+ 55 1074
+ 1077 504
= 1078 234
imp 1076 1079
imp 490 1080
all 1081
all 1082
all 1083
spec 520 362 533
spec 1084 866 1085
spec 1072 54 1086
spec 1060 362 1087
spec 1049 0 1088
mp 471 1089 539
+ 361 628
= 1091 361
+ 383 635
= 1093 383
+ 477 919
= 1095 477
imp 1094 1096
imp 471 1097
+ 1050 645
= 1099 8
+ 55 1050
+ 1101 926
= 1102 403
imp 1100 1103
imp 471 1104
all 1105
+ 1061 656
= 1107 8
+ 55 1061
+ 1109 934
= 1110 234
imp 1108 1111
imp 490 1112
all 1113
all 1114
+ 1073 96
= 1116 8
+ 55 1073
+ 1118 504
= 1119 234
imp 1117 1120
imp 490 1121
all 1122
all 1123
all 1124
spec 520 361 533
spec 1125 628 1126
spec 1115 54 1127
spec 1106 361 1128
spec 1098 8 1129
mp 471 1130 539
+ 360 1
= 1132 360
+ 547 728
= 1134 547
imp 1133 1135
imp 544 1136
= 1132 8
= 1134 552
imp 1138 1139
imp 544 1140
all 1141
= 1134 234
imp 1138 1143
imp 557 1144
all 1145
all 1146
+ 360 96
= 1148 8
+ 547 504
= 1150 234
imp 1149 1151
imp 557 1152
all 1153
all 1154
all 1155
spec 579 360 580
spec 1156 1 1157
spec 1147 1 1158
spec 1142 360 1159
spec 1137 20 1160
mp 544 1161 586
spec 3 360 257
mp 1133 1162 1163
mp 1092 1131 1164
mp 1042 1090 1165
= 1 1039
= 350 363
+ 359 384
= 294 1169
= 1 0
+ 1169 0
= 357 1172
imp 1171 1173
imp 1170 1174
= 315 8
+ 315 1
= 1177 11
imp 1171 1178
imp 1176 1179
all 1180
= 336 8
+ 336 20
= 1183 11
imp 204 1184
imp 1182 1185
all 1186
all 1187
spec 211 350 257
spec 1188 1 1189
spec 1181 363 1190
spec 1175 1039 1191
= 294 0
+ 54 301
+ 54 293
= 1195 0
+ 55 367
+ 631 1197
+ 370 367
= 1199 362
+ 381 380
= 1201 384
+ 55 380
+ 640 1203
= 1204 389
imp 1202 1205
imp 376 1206
+ 397 396
= 1208 8
+ 55 396
+ 650 1210
= 1211 403
imp 1209 1212
imp 376 1213
all 1214
+ 413 412
= 1216 8
+ 55 412
+ 661 1218
= 1219 234
imp 1217 1220
imp 408 1221
all 1222
all 1223
spec 908 367 909
spec 1224 54 1225
spec 1215 362 1226
spec 1207 0 1227
mp 376 1228 466
+ 475 474
= 1230 477
imp 473 1231
imp 376 1232
+ 484 483
= 1234 403
imp 482 1235
imp 376 1236
all 1237
+ 494 493
= 1239 234
imp 492 1240
imp 408 1241
all 1242
all 1243
+ 941 431
= 1245 234
imp 502 1246
imp 408 1247
all 1248
all 1249
all 1250
spec 447 366 460
spec 1251 366 1252
spec 1244 54 1253
spec 1238 361 1254
spec 1233 8 1255
mp 376 1256 466
mp 469 1257 597
mp 1200 1229 1258
= 301 1197
= 293 0
= 1195 980
imp 1261 1262
imp 979 1263
= 314 0
+ 54 314
= 1266 11
imp 1265 1267
imp 984 1268
all 1269
spec 990 301 991
spec 1270 631 1271
spec 1264 1197 1272
mp 760 1273 860
+ 371 630
+ 370 629
= 1276 367
+ 381 636
= 1278 380
+ 387 639
= 1280 1203
imp 1279 1281
imp 471 1282
+ 397 646
= 1284 8
+ 401 649
= 1286 403
imp 1285 1287
imp 471 1288
all 1289
+ 413 657
= 1291 8
+ 417 660
= 1293 234
imp 1292 1294
imp 490 1295
all 1296
all 1297
+ 55 898
+ 1299 504
= 1300 234
imp 900 1301
imp 490 1302
all 1303
all 1304
all 1305
spec 520 370 533
spec 1306 629 1307
spec 1298 54 1308
spec 1290 367 1309
spec 1283 0 1310
mp 471 1311 539
+ 475 690
= 1313 474
imp 918 1314
imp 376 1315
+ 484 697
= 1317 403
imp 925 1318
imp 376 1319
all 1320
+ 494 705
= 1322 234
imp 933 1323
imp 408 1324
all 1325
all 1326
spec 1251 628 1252
spec 1327 54 1328
spec 1321 366 1329
spec 1316 8 1330
mp 376 1331 466
mp 916 1332 974
mp 1277 1312 1333
= 245 630
= 300 371
+ 359 381
= 292 1337
+ 1337 0
= 293 1339
imp 280 1340
imp 1338 1341
= 303 8
= 270 0
= 314 11
imp 1344 1345
imp 1343 1346
all 1347
+ 317 20
= 1349 11
imp 204 1350
imp 609 1351
all 1352
all 1353
spec 211 300 257
spec 1354 245 1355
spec 1348 371 1356
spec 1342 630 1357
= 292 0
+ 867 631
+ 866 370
= 1361 370
+ 871 381
= 1363 381
+ 874 640
= 1365 387
imp 1364 1366
imp 471 1367
+ 879 397
= 1369 8
+ 882 650
= 1371 403
imp 1370 1372
imp 471 1373
all 1374
+ 888 413
= 1376 8
+ 891 661
= 1378 234
imp 1377 1379
imp 490 1380
all 1381
all 1382
+ 410 668
+ 1384 96
= 1385 8
+ 55 1384
+ 1387 504
= 1388 234
imp 1386 1389
imp 490 1390
all 1391
all 1392
all 1393
spec 520 866 533
spec 1394 370 1395
spec 1383 54 1396
spec 1375 370 1397
spec 1368 0 1398
mp 471 1399 539
+ 919 475
= 1401 475
imp 689 1402
imp 544 1403
+ 926 484
= 1405 552
imp 696 1406
imp 544 1407
all 1408
+ 934 494
= 1410 234
imp 704 1411
imp 557 1412
all 1413
all 1414
+ 51 668
+ 1416 504
= 1417 234
imp 713 1418
imp 557 1419
all 1420
all 1421
all 1422
spec 579 628 580
spec 1423 366 1424
spec 1415 1 1425
spec 1409 366 1426
spec 1404 8 1427
mp 544 1428 586
mp 687 1429 757
mp 1362 1400 1430
= 8 996
+ 996 0
= 292 1433
imp 764 1434
imp 1432 1435
= 303 11
imp 764 1437
imp 40 1438
all 1439
spec 211 0 257
spec 210 54 1441
spec 1440 867 1442
spec 1436 631 1443
mp 977 1444 1029
mp 760 1445 860
subst 1359 1360 371 1431 1446
mp 1336 1358 1447
+ 1039 630
+ 866 629
= 1450 629
+ 871 636
= 1452 636
+ 1045 639
= 1454 639
imp 1453 1455
imp 544 1456
+ 879 646
= 1458 8
+ 1055 649
= 1460 552
imp 1459 1461
imp 544 1462
all 1463
+ 888 657
= 1465 8
+ 1066 660
= 1467 234
imp 1466 1468
imp 557 1469
all 1470
all 1471
+ 51 1384
+ 1473 504
= 1474 234
imp 1386 1475
imp 557 1476
all 1477
all 1478
all 1479
spec 579 866 580
spec 1480 629 1481
spec 1472 1 1482
spec 1464 629 1483
spec 1457 0 1484
mp 544 1485 586
+ 628 628
= 1487 628
+ 635 635
= 1489 635
+ 919 690
= 1491 690
imp 1490 1492
imp 376 1493
+ 645 645
= 1495 8
+ 926 697
= 1497 403
imp 1496 1498
imp 376 1499
all 1500
+ 656 656
= 1502 8
+ 934 705
= 1504 234
imp 1503 1505
imp 408 1506
all 1507
all 1508
+ 1416 431
= 1510 234
imp 713 1511
imp 408 1512
all 1513
all 1514
all 1515
spec 447 628 460
spec 1516 628 1517
spec 1509 54 1518
spec 1501 628 1519
spec 1494 8 1520
mp 376 1521 466
+ 728 728
= 1523 728
imp 544 1524
imp 544 1525
= 543 8
= 1523 552
imp 1527 1528
imp 544 1529
all 1530
= 1523 234
imp 1527 1532
imp 557 1533
all 1534
all 1535
spec 750 1 751
spec 1536 1 1537
spec 1531 1 1538
spec 1526 20 1539
mp 544 1540 586
mp 544 1541 586
mp 1488 1522 1542
mp 1451 1486 1543
+ 369 871
= 1 1545
+ 1545 0
= 260 1547
imp 204 1548
imp 1546 1549
= 1 8
= 96 0
= 270 11
imp 1552 1553
imp 1551 1554
all 1555
= 260 11
imp 204 1557
imp 1551 1558
all 1559
all 1560
spec 211 1 257
spec 1561 8 1562
spec 1556 1039 1563
spec 1550 630 1564
= 1 866
= 1 830
imp 1171 1567
spec 220 1 833
spec 1568 866 1569
= 1 628
= 1 217
imp 1171 1572
spec 842 1 843
spec 1573 628 1574
= 1 1
= 1 839
imp 1171 1577
spec 852 1 853
spec 1578 1 1579
refl 1
law 1581
mp 1576 1580 1582
mp 1571 1575 1583
mp 1566 1570 1584
mp 1167 1565 1585
mp 761 1586 827
subst 280 1449 630 1544 1587
mp 1335 1448 1588
subst 1261 1275 1197 1334 1589
mp 1260 1274 1590
subst 1196 1198 363 1259 1591
spec 214 301 257
subst 1193 1194 363 1592 1593
mp 1168 1192 1594
mp 1167 1595 1585
subst 358 1040 363 1166 1596
subst 358 363 349 1038 1597
mp 355 356 1598
intro 1599
mp 313 353 1600
+ 303 0
= 1602 292
imp 1603 83
all 1604
imp 1605 83
+ 317 0
= 1607 303
imp 1608 83
all 1609
imp 1610 83
+ 303 8
= 323 1612
imp 1613 83
all 1614
imp 1615 83
imp 166 1616
imp 1611 1617
+ 615 0
= 1619 317
imp 1620 83
all 1621
imp 1622 83
+ 617 0
+ 317 8
= 1624 1625
imp 1626 83
all 1627
imp 1628 83
imp 92 1629
imp 1623 1630
all 1631
+ 224 54
+ 1633 0
= 1634 96
imp 1635 83
all 1636
imp 1637 83
+ 1633 20
+ 1639 0
= 1640 119
imp 1641 83
all 1642
imp 1643 83
imp 92 1644
imp 1638 1645
all 1646
all 1647
spec 128 292 257
spec 1648 300 1649
spec 1632 147 1650
spec 1618 245 1651
= 292 300
= 1607 8
imp 1654 83
all 1655
imp 1656 83
imp 627 1657
spec 94 292 257
spec 1658 300 1659
mp 1653 1660 257
mp 1606 1652 1661
mp 288 1662 257
mp 309 1601 1663
mp 299 302 1664
intro 1665
mp 289 291 1666
mp 269 284 1667
s 260
+ 1669 0
= 1670 8
imp 1671 83
all 1672
imp 1673 83
imp 1674 83
s 270
+ 1676 0
= 1677 8
imp 1678 83
all 1679
imp 1680 83
imp 1681 83
imp 1682 279
spec 201 245 257
spec 1683 0 1684
s 1612
+ 1686 0
= 1687 1612
imp 1688 83
all 1689
imp 1690 83
+ 292 0
spec 143 1692 257
+ 292 1669
+ 1694 0
= 1695 1612
imp 1696 83
all 1697
imp 1698 83
= 1687 1694
imp 1700 83
all 1701
imp 1702 83
s 1349
+ 1704 0
+ 303 1676
= 1705 1706
imp 1707 83
all 1708
imp 1709 83
+ 1706 0
= 1711 8
imp 1712 83
all 1713
imp 1714 83
= 1705 8
imp 1716 83
all 1717
imp 1718 83
imp 1715 1719
imp 1710 1720
+ 615 96
s 1722
+ 1723 0
= 1724 20
imp 1725 83
all 1726
imp 1727 83
= 1724 8
imp 1729 83
all 1730
imp 1731 83
imp 92 1732
imp 1728 1733
all 1734
s 245
+ 300 1736
s 1692
spec 109 1738 257
spec 1735 1737 1739
spec 1721 1692 1740
+ 1738 1
= 1742 1737
spec 1701 1 257
+ 1686 1
= 1745 0
= 0 1694
= 1694 0
+ 371 368
+ 387 386
= 1750 389
imp 1202 1751
imp 471 1752
+ 401 400
= 1754 403
imp 1209 1755
imp 471 1756
all 1757
+ 417 416
= 1759 234
imp 1217 1760
imp 490 1761
all 1762
all 1763
spec 1306 367 1307
spec 1764 54 1765
spec 1758 362 1766
spec 1753 0 1767
mp 471 1768 539
mp 1200 1769 1258
= 1736 368
= 1669 0
= 1694 1339
imp 1772 1773
imp 1338 1774
= 1676 0
= 1706 11
imp 1776 1777
imp 1343 1778
all 1779
spec 1354 1736 1355
spec 1780 371 1781
spec 1775 368 1782
mp 1336 1783 1447
+ 54 245
+ 54 260
= 1786 0
+ 631 630
+ 640 639
= 1789 386
imp 1279 1790
imp 544 1791
+ 650 649
= 1793 552
imp 1285 1794
imp 544 1795
all 1796
+ 661 660
= 1798 234
imp 1292 1799
imp 557 1800
all 1801
all 1802
+ 901 504
= 1804 234
imp 900 1805
imp 557 1806
all 1807
all 1808
all 1809
spec 579 370 580
spec 1810 629 1811
spec 1803 1 1812
spec 1797 367 1813
spec 1792 0 1814
mp 544 1815 586
mp 1277 1816 1333
= 1786 980
imp 280 1818
imp 979 1819
+ 54 270
= 1821 11
imp 1344 1822
imp 984 1823
all 1824
spec 990 245 991
spec 1825 631 1826
spec 1820 630 1827
mp 760 1828 860
mp 1335 1829 1588
subst 1787 1788 368 1817 1830
spec 214 245 257
subst 1772 1785 368 1831 1832
mp 1771 1784 1833
subst 1748 1749 363 1770 1834
refl 1737
law 1836
subst 1747 1737 363 1835 1837
= 1738 363
= 1686 1169
= 1745 1172
imp 1171 1841
imp 1840 1842
= 1704 8
+ 1704 1
= 1845 11
imp 1171 1846
imp 1844 1847
all 1848
= 1723 8
+ 1723 20
= 1851 11
imp 204 1852
imp 1850 1853
all 1854
all 1855
spec 211 1738 257
spec 1856 1 1857
spec 1849 363 1858
spec 1843 1039 1859
= 1686 0
+ 54 1692
+ 54 1612
= 1863 0
= 1692 1197
= 1612 0
= 1863 980
imp 1866 1867
imp 979 1868
= 1349 0
+ 54 1349
= 1871 11
imp 1870 1872
imp 984 1873
all 1874
spec 990 1692 991
spec 1875 631 1876
spec 1869 1197 1877
mp 760 1878 860
+ 368 867
+ 367 866
= 1881 367
+ 380 871
= 1883 380
+ 386 874
= 1885 1203
imp 1884 1886
imp 376 1887
+ 396 879
= 1889 8
+ 400 882
= 1891 403
imp 1890 1892
imp 376 1893
all 1894
+ 412 888
= 1896 8
+ 416 891
= 1898 234
imp 1897 1899
imp 408 1900
all 1901
all 1902
spec 438 866 461
spec 1903 54 1904
spec 1895 367 1905
spec 1888 0 1906
mp 376 1907 466
+ 474 919
= 1909 474
imp 918 1910
imp 471 1911
+ 483 926
= 1913 403
imp 925 1914
imp 471 1915
all 1916
+ 493 934
= 1918 234
imp 933 1919
imp 490 1920
all 1921
all 1922
spec 511 628 534
spec 1923 54 1924
spec 1917 366 1925
spec 1912 8 1926
mp 471 1927 539
mp 916 1928 974
mp 1882 1908 1929
= 1612 605
imp 88 1931
imp 603 1932
spec 622 0 623
spec 1353 368 1934
spec 1933 867 1935
mp 601 1936 862
mp 977 1937 1029
subst 1866 1880 1197 1930 1938
mp 1865 1879 1939
subst 1864 1198 363 1259 1940
spec 214 1692 257
subst 1861 1862 363 1941 1942
mp 1839 1860 1943
mp 1167 1944 1585
subst 1746 1040 363 1166 1945
subst 1746 363 1737 1838 1946
mp 1743 1744 1947
intro 1948
mp 1703 1741 1949
= 1692 303
imp 1951 83
all 1952
imp 1953 83
= 1602 317
imp 1955 83
all 1956
imp 1957 83
= 1711 1625
imp 1959 83
all 1960
imp 1961 83
imp 1681 1962
imp 1958 1963
= 1607 615
imp 1965 83
all 1966
imp 1967 83
+ 1349 0
+ 615 8
= 1969 1970
imp 1971 83
all 1972
imp 1973 83
imp 92 1974
imp 1968 1975
all 1976
= 1619 96
imp 1978 83
all 1979
imp 1980 83
= 1624 119
imp 1982 83
all 1983
imp 1984 83
imp 92 1985
imp 1981 1986
all 1987
all 1988
spec 128 300 257
spec 1989 292 1990
spec 1977 1736 1991
spec 1964 0 1992
= 300 292
= 1602 8
imp 1995 83
all 1996
imp 1997 83
imp 1359 1998
spec 94 300 257
spec 1999 292 2000
= 0 303
refl 292
law 2003
subst 2002 292 300 257 2004
mp 1994 2001 2005
mp 1954 1993 2006
mp 1674 2007 257
mp 1699 1950 2008
mp 1691 1693 2009
intro 2010
mp 1675 1685 2011
mp 264 1668 2012
intro 2013
mp 247 257 2014
= 11 96
imp 2016 83
all 2017
imp 2018 83
imp 2019 204
imp 105 2020
spec 173 8 257
spec 2021 1 2022
= 213 20
imp 2024 83
all 2025
imp 2026 83
imp 2027 83
= 213 8
imp 2029 83
all 2030
imp 2031 83
imp 2032 83
imp 2033 251
spec 201 1 257
spec 2034 8 2035
+ 292 1
+ 2037 20
s 2038
+ 2039 0
= 2040 2038
imp 2041 83
all 2042
imp 2043 83
+ 300 1
+ 2045 8
spec 143 2046 257
+ 1612 54
+ 2048 0
= 2049 2038
imp 2050 83
all 2051
imp 2052 83
= 2040 2048
imp 2054 83
all 2055
imp 2056 83
+ 303 1
+ 2058 96
s 2059
+ 2060 0
+ 1349 54
= 2061 2062
imp 2063 83
all 2064
imp 2065 83
+ 2062 0
= 2067 8
imp 2068 83
all 2069
imp 2070 83
= 2061 8
imp 2072 83
all 2073
imp 2074 83
imp 2071 2075
imp 2066 2076
+ 317 1
+ 2078 111
s 2079
+ 2080 0
= 2081 20
imp 2082 83
all 2083
imp 2084 83
= 2081 8
imp 2086 83
all 2087
imp 2088 83
imp 92 2089
imp 2085 2090
all 2091
+ 1692 54
s 2046
spec 109 2094 257
spec 2092 2093 2095
spec 2077 2046 2096
+ 2094 1
= 2098 2093
spec 2055 1 257
+ 2039 1
= 2101 0
= 0 2048
= 2048 0
+ 1197 631
+ 1203 640
= 2106 389
imp 385 2107
imp 471 2108
+ 1210 650
= 2110 403
imp 399 2111
imp 471 2112
all 2113
+ 1218 661
= 2115 234
imp 415 2116
imp 490 2117
all 2118
all 2119
+ 55 427
+ 2121 504
= 2122 234
imp 429 2123
imp 490 2124
all 2125
all 2126
all 2127
spec 520 367 533
spec 2128 370 2129
spec 2120 54 2130
spec 2114 362 2131
spec 2109 0 2132
mp 471 2133 539
mp 374 2134 598
+ 359 380
= 1612 2136
+ 2136 0
= 2048 2138
imp 764 2139
imp 2137 2140
= 1349 8
= 2062 11
imp 764 2143
imp 2142 2144
all 2145
= 1722 8
+ 1722 20
= 2148 11
imp 204 2149
imp 2147 2150
all 2151
all 2152
spec 211 1692 257
spec 2153 54 2154
spec 2146 1197 2155
spec 2141 631 2156
mp 1865 2157 1939
= 470 0
+ 631 1039
+ 640 1045
= 2161 640
imp 873 2162
imp 544 2163
+ 650 1055
= 2165 552
imp 881 2166
imp 544 2167
all 2168
+ 661 1066
= 2170 234
imp 890 2171
imp 557 2172
all 2173
all 2174
spec 1810 866 1811
spec 2175 1 2176
spec 2169 370 2177
spec 2164 0 2178
mp 544 2179 586
mp 870 2180 975
= 470 980
imp 1171 2182
imp 979 2183
= 470 11
imp 1171 2185
imp 984 2186
all 2187
spec 990 1 991
spec 2188 631 2189
spec 2184 1039 2190
mp 760 2191 860
mp 1167 2192 1585
subst 2159 2160 631 2181 2193
spec 214 1 257
subst 764 470 631 2194 2195
mp 760 2158 2196
subst 2104 2105 363 2135 2197
refl 2093
law 2199
subst 2103 2093 363 2198 2200
= 2094 363
= 2039 1169
= 2101 1172
imp 1171 2204
imp 2203 2205
= 2060 8
+ 2060 1
= 2208 11
imp 1171 2209
imp 2207 2210
all 2211
= 2080 8
+ 2080 20
= 2214 11
imp 204 2215
imp 2213 2216
all 2217
all 2218
spec 211 2094 257
spec 2219 1 2220
spec 2212 363 2221
spec 2206 1039 2222
= 2039 0
+ 54 2046
+ 54 2038
= 2226 0
= 2046 1197
= 2038 0
= 2226 980
imp 2229 2230
imp 979 2231
= 2059 0
+ 54 2059
= 2234 11
imp 2233 2235
imp 984 2236
all 2237
spec 990 2046 991
spec 2238 631 2239
spec 2232 1197 2240
mp 760 2241 860
= 2045 371
= 2037 1337
= 2038 1339
imp 204 2245
imp 2244 2246
= 2058 8
= 2059 11
imp 1552 2249
imp 2248 2250
all 2251
= 2078 8
+ 2078 20
= 2254 11
imp 204 2255
imp 2253 2256
all 2257
all 2258
spec 211 2045 257
spec 2259 8 2260
spec 2252 371 2261
spec 2247 630 2262
= 2037 0
+ 371 1039
+ 387 1045
= 2266 387
imp 873 2267
imp 471 2268
+ 401 1055
= 2270 403
imp 881 2271
imp 471 2272
all 2273
+ 417 1066
= 2275 234
imp 890 2276
imp 490 2277
all 2278
all 2279
spec 1306 866 1307
spec 2280 54 2281
spec 2274 370 2282
spec 2269 0 2283
mp 471 2284 539
mp 870 2285 975
= 2037 1339
imp 1171 2287
imp 1338 2288
= 2058 11
imp 1171 2290
imp 1343 2291
all 2292
spec 1354 1 1355
spec 2293 371 2294
spec 2289 1039 2295
mp 1336 2296 1447
mp 1167 2297 1585
subst 2264 2265 371 2286 2298
mp 2243 2263 2299
mp 761 2300 827
subst 2229 1275 1197 1334 2301
mp 2228 2242 2302
subst 2227 1198 363 1259 2303
spec 214 2046 257
subst 2224 2225 363 2304 2305
mp 2202 2223 2306
mp 1167 2307 1585
subst 2102 1040 363 1166 2308
subst 2102 363 2093 2201 2309
mp 2099 2100 2310
intro 2311
mp 2057 2097 2312
+ 1612 0
= 2314 2037
imp 2315 83
all 2316
imp 2317 83
= 1969 2058
imp 2319 83
all 2320
imp 2321 83
+ 2058 8
= 2067 2323
imp 2324 83
all 2325
imp 2326 83
imp 2032 2327
imp 2322 2328
+ 1722 0
= 2330 2078
imp 2331 83
all 2332
imp 2333 83
+ 2148 0
+ 2078 8
= 2335 2336
imp 2337 83
all 2338
imp 2339 83
imp 92 2340
imp 2334 2341
all 2342
+ 1633 111
+ 2344 0
= 2345 96
imp 2346 83
all 2347
imp 2348 83
+ 2344 20
+ 2350 0
= 2351 119
imp 2352 83
all 2353
imp 2354 83
imp 92 2355
imp 2349 2356
all 2357
all 2358
spec 128 1692 257
spec 2359 2045 2360
spec 2343 54 2361
spec 2329 8 2362
= 1969 1612
imp 2364 83
all 2365
imp 2366 83
imp 92 2367
imp 1611 2368
spec 1632 0 1650
spec 2369 1 2370
mp 1606 2371 1661
mp 251 2372 257
mp 2318 2363 2373
mp 2027 2374 257
mp 2053 2313 2375
mp 2044 2047 2376
intro 2377
mp 2028 2036 2378
mp 183 2023 2379
= 131 1
imp 2381 83
all 2382
imp 2383 83
imp 2384 83
s 96
+ 2386 0
= 2387 8
imp 2388 83
all 2389
imp 2390 83
imp 2391 83
imp 2392 2019
spec 201 8 257
spec 2393 1 2394
= 213 1
imp 2396 83
all 2397
imp 2398 83
spec 143 1 257
= 213 130
imp 2401 83
all 2402
imp 2403 83
= 213 2386
imp 2405 83
all 2406
imp 2407 83
imp 2391 2032
imp 2408 2409
imp 92 2032
imp 2027 2411
all 2412
spec 109 54 257
spec 2413 9 2414
spec 2410 1 2415
= 864 9
spec 2402 8 257
= 985 0
= 0 130
= 985 980
imp 204 2421
imp 979 2422
= 563 11
imp 1552 2424
imp 984 2425
all 2426
spec 990 8 991
spec 2427 631 2428
spec 2423 630 2429
mp 760 2430 860
mp 761 2431 827
subst 2419 1788 368 1817 2432
spec 214 8 257
subst 610 864 368 2433 2434
refl 9
law 2436
subst 2420 9 368 2435 2437
mp 760 2430 2196
mp 761 2439 827
subst 2419 1788 368 1817 2440
subst 2419 368 9 2438 2441
mp 2417 2418 2442
intro 2443
mp 2404 2416 2444
mp 2384 2445 257
mp 2399 2400 2446
intro 2447
mp 2385 2395 2448
mp 178 2380 2449
intro 2450
mp 253 2015 2451
intro 2452
mp 256 259 2453
intro 2454
intro 2455
intro 2456
gen 2457
gen 2458
gen 2459
intro 2460
v n7
* 2462 8
+ 2463 224
* 223 8
+ 2465 111
+ 2464 2466
= 2467 0
* 225 0
+ 2469 227
+ 2462 223
* 2471 8
+ 224 111
+ 2472 2473
= 2474 0
+ 70 227
* 96 8
+ 2477 2473
+ 2477 0
= 2478 2479
refl 2476
law 2481
subst 2480 227 8 257 2482
+ 64 2473
= 2474 2484
refl 2470
law 2486
subst 2485 225 20 257 2487
subst 2475 2476 234 2483 2488
* 0 224
* 0 223
+ 96 111
+ 2491 2492
+ 2490 2493
= 0 2474
+ 2490 2491
+ 2496 2492
* 8 223
* 8 2462
+ 2498 2499
+ 2500 0
+ 2499 0
+ 2498 2502
= 2501 2503
* 20 2462
+ 2505 8
+ 2506 0
+ 2505 11
= 2507 2508
all 2509
spec 26 2490 257
spec 2510 2491 2511
spec 2504 2492 2512
+ 2496 227
+ 2500 2473
= 2515 2501
+ 224 0
+ 0 224
= 2517 2518
spec 18 111 257
spec 2519 96 2520
refl 2514
law 2522
subst 2516 227 2492 2521 2523
+ 0 2473
= 2474 2525
= 2472 0
+ 224 223
* 2528 0
+ 223 2462
* 2530 8
= 2531 0
+ 231 229
+ 2465 2463
= 2534 0
+ 2490 229
+ 2498 2463
+ 2498 0
= 2537 2538
* 2462 0
* 0 2462
= 2540 2541
spec 66 223 257
spec 2542 0 2543
refl 2536
law 2545
subst 2539 229 2491 2544 2546
+ 0 2463
= 2534 2548
= 229 2491
spec 66 224 257
spec 2550 0 2551
refl 2533
law 2553
subst 2549 231 2490 2552 2554
subst 2535 2536 2496 2547 2555
* 2530 0
+ 229 2540
= 2557 2558
+ 2462 8
* 2560 0
+ 2540 59
= 2561 2562
all 2563
spec 80 224 257
spec 2564 223 2565
spec 2559 0 2566
subst 2532 2533 2496 2556 2567
= 2472 64
+ 2462 0
+ 0 2462
= 2570 2571
spec 18 223 257
spec 2572 224 2573
refl 2469
law 2575
subst 2569 225 2528 2574 2576
subst 2527 2529 2496 2568 2577
subst 2526 2469 2496 2578 2487
subst 2475 2514 2497 2524 2579
subst 2475 2497 2494 2513 2580
subst 2495 2470 2494 2581 2487
+ 2491 111
+ 2490 96
+ 2583 2584
+ 2499 224
+ 2498 111
+ 2586 2587
= 2588 0
+ 2490 2492
+ 2491 2590
+ 2499 2538
= 2592 2503
v n8
* 20 2594
+ 2595 11
+ 2595 0
+ 8 2597
= 2596 2598
all 2599
spec 37 2491 257
spec 2600 2490 2601
spec 2593 2492 2602
+ 111 2584
+ 2491 2604
+ 224 2587
+ 2499 2606
= 2607 2502
= 2606 0
+ 2490 227
+ 2498 2473
= 2611 2538
refl 2610
law 2613
subst 2612 227 2492 2521 2614
+ 224 2538
+ 2498 2517
= 2616 2617
+ 223 11
+ 223 0
+ 8 2620
= 2619 2621
all 2622
spec 37 111 257
spec 2623 2490 2624
spec 2618 96 2625
subst 2609 2610 2590 2615 2626
refl 2605
law 2628
subst 2608 2604 2590 2627 2629
+ 2586 0
+ 2499 2517
= 2631 2632
+ 2595 8
+ 2634 0
= 2635 2596
all 2636
spec 26 2491 257
spec 2637 111 2638
spec 2633 2584 2639
subst 2589 2605 2591 2630 2640
subst 2589 2591 2494 2603 2641
+ 2583 232
+ 2586 2466
= 2644 2631
+ 0 111
= 2466 2646
refl 232
law 2648
subst 2647 231 2490 2552 2649
refl 2643
law 2651
subst 2645 232 2584 2650 2652
+ 0 2466
= 2467 2654
= 2464 2518
refl 230
law 2657
subst 2656 229 2491 2544 2658
refl 233
law 2660
subst 2655 230 2583 2659 2661
subst 2468 2643 2585 2653 2662
subst 2468 2585 2494 2642 2663
subst 2468 2494 2470 2582 2664
subst 2468 2470 234 2489 2665
intro 2666
intro 2667
gen 2668
gen 2669
gen 2670
gen 2671
gen 2672
gen 2673
gen 2674
mp 244 2461 2675
intro 2676
+ 378 8
= 0 2678
= 2678 0
spec 6 0 257
= 2678 16
refl 217
law 2683
subst 2682 216 1 800 2684
subst 2680 5 0 2681 2685
subst 2679 217 0 2686 2684
subst 204 0 217 2687 257
intro 2688
gen 2689
gen 2690
gen 2691
mp 222 2677 2692
intro 2693
spec 18 0 257
spec 17 54 2695
= 0 292
s 2
s 790
= 2699 147
refl 2698
law 2701
subst 2700 2 0 1000 2702
addS 0 1
law 2704
subst 1359 2698 147 2703 2705
refl 300
law 2707
subst 2697 300 147 2706 2708
subst 604 300 213 2696 2709
gen 2710
mp 215 2694 2711
intro 2712
= 227 0
+ 8 20
+ 20 96
= 2716 28
refl 2715
law 2718
subst 2717 20 0 257 2719
+ 0 96
= 227 2721
refl 205
law 2723
subst 2722 96 8 257 2724
subst 2714 2715 11 2720 2725
intro 2726
intro 2727
gen 2728
gen 2729
gen 2730
gen 2731
mp 212 2713 2732
intro 2733
imp 158 83
spec 197 0 257
spec 196 8 2736
mp 2735 2737 257
mp 166 257 2738
intro 2739
dne 2740
intro 2741
gen 2742
gen 2743
mp 202 2734 2744
intro 2745
imp 188 83
spec 169 0 257
spec 168 8 2748
imp 105 83
imp 2750 2019
spec 160 8 257
spec 2751 0 2752
mp 154 2753 257
mp 158 2749 2754
imp 204 105
spec 94 8 257
spec 2756 0 2757
refl 0
law 2759
subst 188 0 8 257 2760
mp 88 2758 2761
mp 92 257 2762
intro 2763
mp 2747 2755 2764
intro 2765
gen 2766
gen 2767
mp 198 2746 2768
intro 2769
mp 179 257 257
intro 2771
intro 2772
mp 186 257 2773
intro 2774
dne 2775
spec 86 8 257
mp 178 2776 2777
= 0 245
refl 5
law 2780
subst 2779 5 0 2681 2781
subst 88 5 8 2778 2782
intro 2783
gen 2784
gen 2785
mp 191 2770 2786
intro 2787
= 131 20
imp 2789 83
all 2790
imp 2791 83
spec 143 8 257
= 2387 20
imp 2794 83
all 2795
imp 2796 83
imp 92 2391
imp 2797 2798
s 111
+ 2800 0
= 2801 20
imp 2802 83
all 2803
imp 2804 83
= 2801 8
imp 2806 83
all 2807
imp 2808 83
imp 92 2809
imp 2805 2810
all 2811
spec 109 9 257
spec 2812 0 2813
spec 2799 8 2814
imp 204 83
imp 2816 2391
imp 105 2817
spec 169 8 257
spec 2818 0 2819
mp 92 2820 257
mp 162 2821 257
mp 166 2815 2822
mp 158 2823 257
mp 2792 2793 2824
intro 2825
dne 2826
intro 2827
intro 2828
gen 2829
gen 2830
mp 174 2788 2831
intro 2832
spec 152 0 257
mp 146 2834 257
= 2801 96
imp 2836 83
all 2837
imp 2838 83
spec 2837 0 257
+ 2800 8
= 2841 0
= 0 96
= 0 117
refl 119
law 2845
subst 2844 119 20 257 2846
refl 20
law 2848
subst 2843 20 119 2847 2849
= 2841 112
= 0 20
refl 8
law 2853
subst 2852 8 147 257 2854
+ 54 2721
+ 96 147
+ 111 9
= 0 2858
= 2858 0
+ 96 213
+ 111 864
= 2862 0
+ 54 97
+ 111 8
+ 54 2865
= 2866 213
= 112 2646
spec 18 96 257
spec 2868 0 2869
refl 2864
law 2871
subst 2867 97 2721 2870 2872
+ 111 213
+ 54 112
= 2874 2875
+ 224 11
+ 8 2517
= 2877 2878
all 2879
spec 37 96 257
spec 2880 54 2881
spec 2876 0 2882
subst 2863 2864 2856 2873 2883
= 2858 112
refl 2857
law 2886
subst 2885 147 213 2710 2887
subst 2860 2861 2856 2884 2888
subst 2859 2857 2856 2889 2887
+ 563 0
+ 54 111
+ 2892 8
= 2893 0
+ 2892 0
= 2895 2875
+ 864 0
+ 54 11
= 2897 2898
all 2899
spec 26 54 257
spec 2900 96 2901
spec 2896 0 2902
subst 2894 2864 2856 2873 2903
= 2841 16
= 2800 0
spec 2868 54 2869
= 0 615
= 615 0
+ 96 1
s 2910
+ 111 1
s 2912
= 2913 147
add0 96
law 2915
refl 2911
law 2917
subst 2914 2910 96 2916 2918
addS 96 1
law 2920
subst 2909 2911 2386 2919 2921
refl 317
law 2923
subst 2908 317 2386 2922 2924
subst 2906 317 563 2907 2925
refl 2387
law 2927
subst 2905 2386 563 2926 2928
subst 2842 2891 2856 2904 2929
subst 2842 2856 2857 2890 2930
subst 2851 147 8 2855 2931
subst 2842 119 20 2850 2932
mp 2794 2840 2933
intro 2934
mp 2839 257 2935
intro 2936
gen 2937
mp 150 2835 2938
intro 2939
dne 2940
mp 2797 257 2941
intro 2942
= 96 97
subst 188 0 1 257 2760
= 0 2910
+ 20 1
add0 20
law 2948
refl 2947
law 2950
subst 2946 2947 20 2949 2951
subst 2944 1 0 2945 2952
subst 1552 28 8 257 2953
mp 40 257 2954
intro 2955
dne 2956
mp 2797 257 2957
intro 2958
mp 146 2943 2959
intro 2960
dne 2961
mp 2797 257 2962
intro 2963
gen 2964
mp 91 257 2965
intro 2966
dne 2967
intro 2968
intro 2969
gen 2970
gen 2971
mp 170 2833 2972
intro 2973
= 11 130
imp 2975 83
all 2976
imp 2977 83
imp 199 2978
all 2979
imp 160 2980
all 2981
imp 86 83
imp 2983 251
all 2984
ind 160
spec 86 0 257
mp 86 257 2987
intro 2988
dne 2989
intro 2990
gen 2991
mp 2985 2986 2992
= 28 2386
imp 2994 83
all 2995
imp 2996 83
= 11 2800
imp 2998 83
all 2999
imp 3000 83
spec 137 0 257
spec 136 20 3002
= 112 8
imp 3004 83
all 3005
imp 3006 83
imp 3007 83
= 11 111
imp 3009 83
all 3010
imp 3011 83
imp 3008 3012
spec 3013 0 257
= 2801 9
imp 3015 83
all 3016
imp 3017 83
imp 3007 3018
spec 137 20 257
spec 3019 0 3020
mp 105 3021 257
subst 2809 147 8 2855 3022
mp 2797 257 3023
intro 3024
mp 2750 3014 3025
mp 2019 3003 3026
subst 3001 147 8 2855 3027
mp 2997 257 3028
intro 3029
gen 3030
mp 150 2835 3031
intro 3032
dne 3033
mp 2978 257 3034
intro 3035
= 11 2386
imp 3037 83
all 3038
imp 3039 83
spec 86 9 257
subst 3040 1 0 2945 3041
mp 2978 257 3042
intro 3043
mp 146 3036 3044
intro 3045
dne 3046
intro 3047
gen 3048
intro 3049
gen 3050
mp 2982 2993 3051
mp 161 2974 3052
intro 3053
= 147 1
imp 3055 83
= 9 147
imp 3057 83
all 3058
imp 3059 83
imp 3056 3060
imp 152 3061
all 3062
imp 1576 83
= 1 147
imp 3065 83
all 3066
imp 3067 83
imp 3064 3068
ind 152
mp 1576 257 1582
intro 3071
dne 3072
intro 3073
mp 3069 3070 3074
= 147 147
spec 3058 0 257
refl 147
law 3078
mp 3076 3077 3079
intro 3080
intro 3081
intro 3082
gen 3083
mp 3063 3075 3084
mp 153 3054 3085
intro 3086
nz 0
law 3088
+ 8 147
= 3090 790
+ 0 9
= 3092 2
= 9 1
imp 3093 3094
+ 0 130
= 3096 16
= 130 8
imp 3097 3098
all 3099
spec 49 147 257
spec 3100 1 3101
spec 3095 8 3102
+ 20 9
= 3104 0
+ 130 8
= 3106 0
= 0 2947
refl 790
law 3109
subst 3108 790 8 792 3110
subst 3107 8 790 3111 257
+ 54 16
= 0 3106
+ 985 8
= 3115 0
+ 54 21
= 3117 213
= 28 45
spec 18 8 257
spec 3119 0 3120
refl 2898
law 3122
subst 3118 11 16 3121 3123
+ 985 0
+ 54 28
= 3125 3126
spec 2900 8 2901
spec 3127 0 3128
subst 3116 2898 3113 3124 3129
= 3106 16
spec 3119 54 3120
s 2947
= 3133 147
refl 2699
law 3135
subst 3134 790 8 792 3136
addS 8 1
law 3138
subst 627 2699 9 3137 3139
subst 2002 292 9 3140 2004
subst 610 292 864 3132 3141
refl 10
law 3143
subst 3131 9 864 3142 3144
subst 3107 2897 3113 3130 3145
subst 3114 10 3113 3146 3144
+ 8 213
+ 20 864
= 3149 0
+ 20 213
= 3151 3126
+ 96 11
+ 8 97
= 3153 3154
all 3155
spec 37 8 257
spec 3156 54 3157
spec 3152 0 3158
subst 3150 2898 3113 3124 3159
= 3104 28
refl 3090
law 3162
subst 3161 147 213 2710 3163
subst 3105 3148 3113 3160 3164
subst 3105 3113 10 3147 3165
subst 3105 10 790 3112 3166
mp 3091 3103 3167
mp 3055 3089 3168
mp 83 257 3169
intro 3170
gen 3171
mp 141 257 3172
intro 3173
dne 3174
intro 3175
gen 3176
mp 144 3087 3177
intro 3178
= 2387 130
imp 3180 83
all 3181
imp 3182 83
spec 3181 0 257
+ 2386 8
= 3185 147
= 0 119
refl 28
law 3188
subst 3187 28 8 257 3189
subst 2852 8 28 3190 2854
= 3185 0
+ 54 45
s 28
s 119
= 0 3195
= 3195 0
+ 45 54
+ 8 96
+ 3199 54
= 3200 0
+ 0 985
= 3148 2898
spec 37 0 257
spec 36 54 3204
spec 3203 20 3205
+ 0 303
+ 8 317
= 3208 11
= 97 2721
spec 18 20 257
spec 3210 54 3211
refl 3207
law 3213
subst 3209 303 985 3212 3214
+ 3199 0
= 3216 3154
spec 26 0 257
spec 25 20 3218
spec 3217 54 3219
subst 3201 3207 3202 3215 3220
subst 3201 3202 3193 3206 3221
s 45
= 0 3200
+ 45 1
s 3225
+ 3199 1
s 3227
= 3228 147
add0 45
law 3230
refl 3226
law 3232
subst 3229 3225 45 3231 3233
addS 45 1
law 3235
subst 3201 3226 3223 3234 3236
refl 3198
law 3238
subst 3224 3198 3223 3237 3239
= 3195 147
spec 3210 0 3211
refl 3194
law 3243
subst 3241 28 45 3242 3244
subst 3197 3223 3198 3240 3245
subst 3197 3198 3193 3222 3246
subst 3196 3194 3193 3247 3244
+ 563 8
= 3249 0
+ 54 119
= 3251 213
refl 3126
law 3253
subst 3252 28 45 3242 3254
= 2891 2864
spec 2900 20 2901
spec 3256 0 3257
subst 3250 3126 3193 3255 3258
= 3185 16
= 2386 0
= 0 317
= 317 0
= 2911 147
refl 3133
law 3265
subst 3264 2947 20 2949 3266
addS 20 1
law 3268
subst 3263 3133 130 3267 3269
refl 303
law 3271
subst 3262 303 130 3270 3272
subst 3261 303 985 3212 3273
refl 131
law 3275
subst 3260 130 985 3274 3276
subst 3192 3125 3193 3259 3277
subst 3192 3193 3194 3248 3278
subst 3186 28 8 3191 3279
mp 132 3184 3280
intro 3281
mp 3183 257 3282
intro 3283
gen 3284
mp 91 257 3285
intro 3286
dne 3287
intro 3288
gen 3289
gen 3290
mp 138 3179 3291
intro 3292
+ 224 96
+ 3294 0
= 3295 117
imp 3296 83
all 3297
imp 3298 83
+ 223 111
+ 3300 0
= 3301 3294
imp 3302 83
all 3303
imp 3304 83
+ 3294 11
= 3306 117
spec 3303 11 257
+ 3300 21
= 3309 2721
+ 224 8
= 0 224
+ 223 20
= 0 3313
refl 3311
law 3315
subst 3314 3311 111 257 3316
refl 111
law 3318
subst 3312 111 3311 3317 3319
+ 3313 0
= 3309 3321
= 0 2865
refl 97
law 3324
subst 3323 97 20 257 3325
subst 2843 20 97 3326 2849
= 3309 0
+ 96 224
+ 8 3329
+ 0 3330
+ 3311 97
+ 3313 2865
= 0 3333
= 3333 0
+ 8 224
+ 3336 2721
+ 20 223
+ 8 111
+ 3338 3339
= 3340 0
+ 0 3329
+ 8 3342
spec 3156 0 3157
spec 35 3329 3344
+ 224 2721
+ 8 3346
+ 223 3339
+ 20 3348
= 3349 28
= 3348 0
+ 0 3294
+ 8 3300
= 3353 11
+ 0 223
= 2620 3355
spec 18 224 257
spec 3356 96 3357
refl 3352
law 3359
subst 3354 3294 3329 3358 3360
+ 2462 11
+ 8 2570
= 3362 3363
all 3364
spec 37 224 257
spec 3365 0 3366
spec 2622 96 3367
subst 3351 3352 3342 3361 3368
refl 3347
law 3370
subst 3350 3346 3342 3369 3371
+ 3338 0
+ 20 2620
= 3373 3374
+ 119 0
= 3376 3153
all 3377
spec 26 8 257
spec 3378 224 3379
spec 3375 2721 3380
subst 3341 3347 3343 3372 3381
subst 3341 3343 3331 3345 3382
+ 3336 97
+ 3338 2865
= 3385 3373
refl 3384
law 3387
subst 3386 97 2721 2870 3388
+ 0 2865
= 3333 3390
spec 3356 8 3357
refl 3332
law 3393
subst 3391 3311 3336 3392 3394
subst 3335 3384 3337 3389 3395
subst 3335 3337 3331 3383 3396
subst 3334 3332 3331 3397 3394
+ 3329 16
+ 111 223
+ 3400 2715
= 3401 0
+ 0 3336
+ 96 3403
+ 8 3338
+ 111 3405
= 3406 0
+ 96 3336
+ 0 3408
+ 111 3338
+ 8 3410
= 3411 11
+ 111 28
+ 20 112
= 3413 3414
spec 2880 8 2881
spec 3415 224 3416
refl 3409
law 3418
subst 3412 3408 3330 3417 3419
+ 111 11
+ 8 112
= 3421 3422
spec 2880 0 2881
spec 3423 3336 3424
subst 3407 3409 3331 3420 3425
+ 224 16
+ 96 3427
+ 223 2715
+ 111 3429
= 3430 112
= 3429 0
+ 0 3311
+ 8 3313
= 3434 11
refl 3433
law 3436
subst 3435 3311 3336 3392 3437
spec 2622 8 3367
subst 3432 3433 3403 3438 3439
refl 3428
law 3441
subst 3431 3427 3403 3440 3442
+ 3400 0
+ 111 2620
= 3444 3445
+ 3311 0
= 3447 2877
all 3448
spec 26 96 257
spec 3449 224 3450
spec 3446 16 3451
subst 3402 3428 3404 3443 3452
subst 3402 3404 3331 3426 3453
+ 3329 11
+ 3400 21
= 3456 3444
refl 3455
law 3458
subst 3457 11 16 3121 3459
+ 0 21
= 3309 3461
refl 3306
law 3463
subst 3462 3294 3329 3358 3464
subst 3328 3455 3399 3460 3465
subst 3328 3399 3331 3454 3466
subst 3328 3331 3332 3398 3467
subst 3322 97 20 3327 3468
subst 3310 3311 111 3320 3469
mp 3307 3308 3470
intro 3471
mp 3305 257 3472
intro 3473
gen 3474
mp 100 257 3475
intro 3476
dne 3477
mp 3299 257 3478
intro 3479
gen 3480
mp 115 257 3481
intro 3482
dne 3483
intro 3484
intro 3485
gen 3486
gen 3487
gen 3488
gen 3489
mp 129 3293 3490
intro 3491
= 112 20
imp 3493 83
all 3494
imp 3495 83
= 2517 96
imp 3497 83
all 3498
imp 3499 83
= 3421 20
spec 3498 11 257
+ 224 21
= 3503 0
= 3503 16
= 0 111
+ 224 20
= 0 3507
refl 2865
law 3509
subst 3508 2865 96 257 3510
refl 96
law 3512
subst 3506 96 2865 3511 3513
+ 0 3339
+ 2865 0
+ 3507 8
= 0 3517
= 3517 0
+ 3339 0
+ 20 224
+ 3521 8
= 3522 0
+ 8 2646
spec 35 111 3344
+ 20 3311
= 3526 28
spec 2519 0 2520
refl 3422
law 3529
subst 3527 112 2646 3528 3530
+ 3521 0
+ 20 2517
= 3532 3533
spec 3378 111 3379
spec 3534 0 3535
subst 3523 3422 3524 3531 3536
subst 3523 3524 3515 3525 3537
= 3517 16
spec 2519 8 2520
refl 3516
law 3541
subst 3539 2865 3339 3540 3542
subst 3519 3520 3515 3538 3543
subst 3518 3516 3515 3544 3542
+ 111 16
+ 224 2715
= 3547 0
+ 8 3507
= 3549 11
refl 3390
law 3551
subst 3550 2865 3339 3540 3552
spec 2623 0 2624
spec 2879 8 3554
subst 3548 3390 3515 3553 3555
= 3503 2517
refl 3421
law 3558
subst 3557 11 16 3121 3559
subst 3504 3546 3515 3556 3560
subst 3504 3515 3516 3545 3561
subst 3505 2865 96 3514 3562
subst 3504 97 20 3327 3563
mp 3501 3502 3564
intro 3565
mp 3500 257 3566
intro 3567
gen 3568
mp 100 257 3569
intro 3570
dne 3571
mp 3496 257 3572
intro 3573
gen 3574
mp 100 257 3575
intro 3576
dne 3577
intro 3578
intro 3579
gen 3580
gen 3581
gen 3582
mp 110 3492 3583
intro 3584
= 790 0
spec 90 1 257
= 2947 0
subst 3588 8 0 257 792
mp 3586 3587 3589
intro 3590
intro 3591
gen 3592
gen 3593
mp 95 3585 3594
intro 3595
spec 84 0 257
mp 6 3597 2681
intro 3598
gen 3599
mp 87 3596 3600
intro 3601
* 205 8
= 3603 0
* 0 21
* 8 205
= 3606 0
* 0 20
+ 3608 64
* 8 96
* 8 20
+ 3610 3611
= 3612 0
+ 70 64
+ 2477 3611
= 3615 2479
spec 66 0 257
spec 65 8 3617
refl 3614
law 3619
subst 3616 64 59 3618 3620
+ 0 3611
= 3612 3622
spec 65 20 3617
refl 3609
law 3625
subst 3623 3608 70 3624 3626
subst 3613 3614 77 3621 3627
* 8 97
+ 3610 59
= 3629 3630
spec 74 0 257
spec 73 20 3632
spec 3631 8 3633
subst 3607 3609 77 3628 3634
* 205 0
* 0 205
= 3636 3637
spec 66 21 257
spec 3638 0 3639
subst 3604 3605 77 3635 3640
gen 3641
gen 3642
gen 3643
mp 81 3602 3644
intro 3645
* 20 3090
* 20 147
+ 69 3648
= 3647 3649
imp 72 3650
all 3651
* 8 2
* 8 1
+ 59 3654
= 3653 3655
ind 72
* 20 790
= 3658 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3662 3663
* 20 1
= 0 3665
mul0 8
law 3667
refl 3654
law 3669
subst 3666 3654 1 3668 3670
refl 3661
law 3672
subst 3664 1 3654 3671 3673
= 0 3662
add0 59
law 3676
subst 3675 3661 59 3677 3673
subst 3660 3661 3655 3674 3678
= 3658 70
refl 3653
law 3681
subst 3680 2 0 1000 3682
subst 3659 59 3655 3679 3683
mp 3656 3657 3684
* 96 3104
= 3686 0
* 20 12
s 21
* 96 3689
= 3690 0
+ 68 20
* 96 21
+ 3693 96
= 3694 0
+ 71 20
* 96 20
+ 3697 2477
+ 3698 96
= 3699 0
+ 70 20
+ 69 3701
+ 2477 96
+ 3697 3703
+ 3697 0
= 3704 3705
* 96 9
= 0 3707
mulS 20 0
law 3709
refl 3648
law 3711
subst 3708 3648 3701 3710 3712
refl 3702
law 3714
subst 3706 3701 3648 3713 3715
+ 3698 0
+ 3697 2479
= 3717 3718
* 111 96
+ 3720 8
+ 3721 0
+ 3720 11
= 3722 3723
all 3724
spec 26 69 257
spec 3725 70 3726
spec 3719 20 3727
subst 3700 3702 3649 3716 3728
= 3694 2721
refl 3692
law 3731
subst 3730 68 71 257 3732
subst 3695 3696 3649 3729 3733
mulS 20 11
law 3735
subst 3691 3692 3649 3734 3736
* 96 0
= 3686 3738
addS 8 0
law 3740
refl 3647
law 3742
subst 3739 3090 12 3741 3743
subst 3687 3688 3649 3737 3744
intro 3745
gen 3746
mp 3652 3685 3747
gen 3748
gen 3749
mp 75 3646 3750
intro 3751
* 8 147
* 147 8
= 3753 3754
imp 65 3755
all 3756
* 0 1
= 3758 51
ind 65
= 3654 0
= 0 369
refl 51
law 3763
subst 3762 51 1 821 3764
mul0 0
law 3766
subst 3761 1 51 3765 3767
mp 3759 3760 3768
* 20 9
= 3770 0
+ 59 8
+ 69 20
= 3773 0
+ 64 8
* 9 20
= 0 3776
spec 62 0 257
spec 61 8 3778
refl 3754
law 3780
subst 3777 3754 3775 3779 3781
= 3773 45
refl 3772
law 3784
subst 3783 59 64 257 3785
subst 3774 3775 3754 3782 3786
mulS 8 0
law 3788
subst 3771 3772 3754 3787 3789
intro 3790
gen 3791
mp 3757 3769 3792
gen 3793
mp 67 3752 3794
intro 3795
* 9 147
+ 3753 147
= 3797 3798
imp 61 3799
all 3800
* 147 1
+ 3758 1
= 3802 3803
ind 61
* 9 1
= 3806 0
+ 3654 1
= 0 3808
add0 3758
law 3810
refl 3803
law 3812
subst 3809 3803 3758 3811 3813
= 0 3654
refl 3758
law 3816
subst 3815 3758 1 3767 3817
subst 1171 3758 3803 3814 3818
mul0 147
law 3820
subst 3807 1 3803 3819 3821
mp 3804 3805 3822
* 130 9
= 3824 0
+ 58 9
* 130 8
+ 3827 130
= 3828 0
+ 60 9
+ 69 8
+ 3831 130
= 3832 0
+ 60 8
s 3834
+ 3831 20
s 3836
= 3837 0
+ 3772 0
s 3839
+ 3773 8
s 3841
= 3842 0
+ 3772 147
+ 3773 9
= 3845 3092
= 0 3770
refl 3753
law 3848
subst 3847 3753 3772 3789 3849
refl 3844
law 3851
subst 3846 3772 3753 3850 3852
= 0 3845
addS 3772 0
law 3855
subst 3854 3844 3840 3856 3852
subst 3843 3844 3798 3853 3857
= 3837 147
+ 3831 0
+ 3663 8
= 3860 3861
+ 3697 8
+ 3863 0
+ 3705 8
= 3864 3865
all 3866
spec 32 59 257
spec 3867 0 3868
spec 3862 8 3869
refl 3835
law 3871
subst 3859 3834 3839 3870 3872
subst 3838 3840 3798 3858 3873
addS 60 8
law 3875
subst 3833 3835 3798 3874 3876
= 3828 3096
refl 3826
law 3879
subst 3878 58 60 257 3880
subst 3829 3830 3798 3877 3881
mulS 9 0
law 3883
subst 3825 3826 3798 3882 3884
intro 3885
gen 3886
mp 3801 3823 3887
gen 3888
mp 63 3796 3889
intro 3890
* 54 147
= 3892 147
imp 56 3893
all 3894
* 54 1
= 3896 1
ind 56
mul0 54
law 3899
mp 3897 3898 3900
* 54 9
= 3902 0
+ 55 54
+ 359 54
= 3905 0
+ 55 1
s 3907
+ 359 1
s 3909
= 3910 0
s 55
s 359
= 3913 147
refl 3912
law 3915
subst 3914 55 0 257 3916
= 3910 147
add0 55
law 3919
refl 3908
law 3921
subst 3918 3907 55 3920 3922
subst 3911 3912 147 3917 3923
addS 55 1
law 3925
subst 3906 3908 147 3924 3926
mulS 54 0
law 3928
subst 3903 3904 147 3927 3929
intro 3930
gen 3931
mp 3895 3901 3932
mp 57 3891 3933
intro 3934
* 1 147
= 3936 1
imp 52 3937
all 3938
* 1 1
= 3940 1
ind 52
mul0 1
law 3943
mp 3941 3942 3944
* 1 9
= 3946 0
+ 369 1
= 3948 0
add0 51
law 3950
subst 3949 51 1 257 3951
mulS 1 0
law 3953
subst 3947 728 1 3952 3954
intro 3955
gen 3956
mp 3939 3945 3957
mp 53 3935 3958
intro 3959
= 97 28
= 96 20
imp 3961 3962
= 112 11
imp 3964 773
all 3965
spec 43 20 257
spec 3966 8 3967
spec 3963 0 3968
= 119 0
= 3199 0
spec 17 8 2695
subst 3971 16 11 3972 257
subst 3970 45 11 3973 3242
mp 39 3969 3974
intro 3975
gen 3976
gen 3977
gen 3978
mp 50 3960 3979
intro 3980
+ 20 147
= 3982 3090
imp 3983 40
imp 41 3984
all 3985
= 790 2
imp 3987 88
ind 41
subst 3588 2 0 1000 257
subst 204 790 0 3990 3111
intro 3991
mp 3988 3989 3992
= 3194 12
inj 28 11
law 3995
+ 96 9
= 3997 0
subst 3998 3090 12 3741 257
= 0 3997
addS 20 0
law 4001
refl 3982
law 4003
subst 4000 3982 3194 4002 4004
subst 3197 3982 12 3999 4005
mp 3994 3996 4006
mp 39 257 4007
intro 4008
intro 4009
gen 4010
mp 3986 3993 4011
gen 4012
gen 4013
mp 44 3981 4014
intro 4015
+ 96 21
= 4017 0
+ 205 8
= 4019 0
+ 2715 0
+ 2716 0
+ 20 97
= 4022 4023
spec 3378 20 3379
spec 4024 0 4025
= 4019 16
spec 3210 8 3211
refl 22
law 4029
subst 4027 21 2715 4028 4030
subst 4020 4021 34 4026 4031
= 0 4019
+ 205 0
+ 96 28
= 4034 4035
= 3516 3421
all 4037
spec 26 20 257
spec 4038 8 4039
spec 4036 0 4040
subst 4033 22 23 4041 4030
subst 4018 22 34 4032 4042
gen 4043
gen 4044
gen 4045
mp 38 4016 4046
intro 4047
+ 20 16
+ 119 20
= 0 4050
spec 4038 0 4039
spec 3377 8 4052
refl 29
law 4054
subst 4051 29 4049 4053 4055
= 4017 97
refl 23
law 4058
subst 4057 11 16 3121 4059
subst 4018 4049 29 4056 4060
subst 4020 23 29 4061 4041
gen 4062
gen 4063
gen 4064
mp 33 4048 4065
intro 4066
+ 21 147
+ 20 3090
= 4068 4069
imp 24 4070
all 4071
+ 11 1
+ 8 2
= 4073 4074
ind 24
+ 21 1
= 4077 0
= 21 28
= 0 790
refl 2
law 4081
subst 4080 2 0 1000 4082
refl 11
law 4084
subst 4079 0 2 4083 4085
add0 11
law 4087
subst 4078 11 4074 4086 4088
mp 4075 4076 4089
+ 205 9
= 4091 0
s 22
s 4019
= 4094 0
s 23
s 4017
= 4097 0
+ 20 12
+ 96 3689
= 4100 97
= 0 3104
subst 4102 3090 12 3741 3163
refl 4099
law 4104
subst 4101 12 3090 4103 4105
= 0 4100
addS 20 11
law 4108
subst 4107 4099 4096 4109 4105
subst 4098 4099 4069 4106 4110
= 4094 147
refl 4093
law 4113
subst 4112 22 23 257 4114
subst 4095 4096 4069 4111 4115
addS 21 0
law 4117
subst 4092 4093 4069 4116 4118
intro 4119
gen 4120
mp 4072 4090 4121
gen 4122
gen 4123
mp 27 4067 4124
intro 4125
+ 147 8
= 3090 4127
imp 17 4128
all 4129
= 2 5
ind 17
subst 3586 0 5 2782 1000
mp 4131 4132 4133
= 3689 0
s 16
+ 9 20
= 0 4137
spec 14 0 257
spec 13 8 4139
refl 4127
law 4141
subst 4138 4127 4136 4140 4142
= 3689 147
refl 12
law 4145
subst 4144 11 16 257 4146
subst 4135 4136 4127 4143 4147
subst 3105 12 4127 4148 3741
intro 4149
gen 4150
mp 4130 4134 4151
gen 4152
mp 19 4126 4153
intro 4154
+ 9 147
s 3090
= 4156 4157
imp 13 4158
all 4159
+ 147 1
= 4161 2698
ind 13
+ 9 1
= 4164 0
subst 3057 0 2 4083 3079
add0 147
law 4167
subst 4165 147 2698 4166 4168
mp 4162 4163 4169
+ 130 9
= 4171 0
s 10
s 3106
= 4174 0
s 12
s 3689
= 4177 147
refl 4176
law 4179
subst 4178 12 3090 4103 4180
= 4174 147
refl 4173
law 4183
subst 4182 10 12 257 4184
subst 4175 4176 4157 4181 4185
addS 9 0
law 4187
subst 4172 4173 4157 4186 4188
intro 4189
gen 4190
mp 4160 4170 4191
gen 4192
mp 15 4155 4193
intro 4194
+ 1 147
= 4196 147
imp 6 4197
all 4198
ind 6
mp 544 4200 798
+ 1 9
= 4202 0
s 5
= 1736 147
refl 4204
law 4206
subst 4205 5 0 257 4207
addS 1 0
law 4209
subst 4203 4204 147 4208 4210
intro 4211
gen 4212
mp 4199 4201 4213
mp 7 4195 4214
intro 4215
gen 1000
mp 4 4216 4217"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((n1 + (Nat.succ 0)) = (n2 + (Nat.succ 0))) → (n1 = n2))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → (((n1 + (Nat.succ 0)) = (n2 + (Nat.succ 0))) → (n1 = n2))))))) :=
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
