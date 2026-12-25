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
= 3 10
imp 17 6
all 18
imp 19 6
v n3
+ 21 0
s 22
+ 23 2
+ 21 10
= 24 25
imp 26 6
all 27
imp 28 6
imp 20 29
imp 16 30
imp 9 31
all 32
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
+ 119 0
= 220 180
imp 221 83
all 222
imp 223 83
imp 224 83
= 118 8
imp 226 83
all 227
imp 228 83
imp 229 83
= 10 117
imp 231 83
all 232
imp 233 83
imp 230 234
hyp
spec 176 28 236
spec 235 21 237
+ 8 180
s 239
+ 240 0
= 241 239
imp 242 83
all 243
imp 244 83
+ 0 21
spec 143 246 236
+ 130 119
+ 248 0
= 249 239
imp 250 83
all 251
imp 252 83
= 241 248
imp 254 83
all 255
imp 256 83
+ 20 202
s 258
+ 259 0
s 96
+ 261 117
= 260 262
imp 263 83
all 264
imp 265 83
+ 262 0
= 267 8
imp 268 83
all 269
imp 270 83
= 260 8
imp 272 83
all 273
imp 274 83
imp 271 275
imp 266 276
+ 199 111
+ 96 278
s 279
+ 280 0
= 281 20
imp 282 83
all 283
imp 284 83
= 281 8
imp 286 83
all 287
imp 288 83
imp 92 289
imp 285 290
all 291
+ 9 28
s 246
spec 109 294 236
spec 292 293 295
spec 277 246 296
+ 294 1
= 298 293
spec 255 1 236
+ 240 1
= 301 0
* 54 8
* 54 20
* 1 96
+ 305 54
+ 304 306
+ 303 307
+ 55 308
= 0 248
= 248 0
+ 191 306
+ 303 312
+ 51 313
* 1 8
+ 305 1
+ 304 316
+ 315 317
+ 55 318
+ 314 319
+ 313 318
= 321 308
+ 1 54
= 323 54
* 1 111
+ 325 54
+ 305 326
+ 304 327
* 54 96
+ 325 1
+ 329 330
+ 191 331
+ 328 332
+ 329 326
+ 304 334
= 333 335
+ 51 328
+ 55 332
+ 337 338
+ 55 335
= 339 340
imp 336 341
imp 324 342
* 1 199
+ 344 54
+ 325 345
+ 329 346
* 54 111
+ 344 1
+ 348 349
+ 305 350
+ 347 351
= 352 8
+ 51 347
+ 55 351
+ 354 355
+ 55 8
= 356 357
imp 353 358
imp 324 359
all 360
= 323 20
* 1 198
+ 363 54
+ 344 364
+ 348 365
* 54 199
+ 363 1
+ 367 368
+ 325 369
+ 366 370
= 371 8
+ 51 366
+ 55 370
+ 373 374
= 375 209
imp 372 376
imp 362 377
all 378
all 379
v n7
* 1 381
+ 382 54
+ 363 383
+ 367 384
+ 385 96
= 386 8
+ 51 385
+ 55 96
+ 388 389
= 390 209
imp 387 391
imp 362 392
all 393
all 394
all 395
+ 51 111
+ 397 389
= 398 209
imp 203 399
imp 362 400
all 401
all 402
all 403
all 404
+ 1 199
= 406 20
+ 397 207
= 408 209
imp 203 409
imp 407 410
all 411
all 412
all 413
all 414
all 415
spec 218 1 236
spec 416 54 417
spec 405 313 418
spec 396 318 419
spec 380 54 420
spec 361 308 421
spec 343 0 422
spec 6 54 236
mp 324 423 424
+ 312 317
= 426 307
+ 54 1
= 428 54
+ 327 331
= 430 334
+ 55 327
+ 51 331
+ 432 433
+ 55 334
= 434 435
imp 431 436
imp 429 437
+ 346 350
= 439 8
+ 55 346
+ 51 350
+ 441 442
= 443 357
imp 440 444
imp 429 445
all 446
= 428 20
+ 365 369
= 449 8
+ 55 365
+ 51 369
+ 451 452
= 453 209
imp 450 454
imp 448 455
all 456
all 457
+ 384 96
= 459 8
+ 55 384
+ 51 96
+ 461 462
= 463 209
imp 460 464
imp 448 465
all 466
all 467
all 468
+ 55 111
+ 470 462
= 471 209
imp 203 472
imp 448 473
all 474
all 475
all 476
all 477
+ 54 199
= 479 20
+ 470 207
= 481 209
imp 203 482
imp 480 483
all 484
all 485
all 486
all 487
all 488
spec 218 54 236
spec 489 1 490
spec 478 312 491
spec 469 317 492
spec 458 54 493
spec 447 307 494
spec 438 8 495
spec 3 54 236
mp 429 496 497
+ 306 316
= 499 306
+ 326 330
= 501 326
+ 51 326
+ 55 330
+ 503 504
+ 55 326
= 505 506
imp 502 507
imp 324 508
+ 345 349
= 510 8
+ 51 345
+ 55 349
+ 512 513
= 514 357
imp 511 515
imp 324 516
all 517
+ 364 368
= 519 8
+ 51 364
+ 55 368
+ 521 522
= 523 209
imp 520 524
imp 362 525
all 526
all 527
+ 383 96
= 529 8
+ 51 383
+ 531 389
= 532 209
imp 530 533
imp 362 534
all 535
all 536
all 537
spec 405 306 418
spec 538 316 539
spec 528 54 540
spec 518 306 541
spec 509 20 542
mp 324 543 424
+ 1 1
= 545 1
+ 51 54
+ 51 1
+ 547 548
= 549 547
imp 429 550
imp 546 551
= 428 8
+ 51 8
= 549 554
imp 553 555
imp 546 556
all 557
= 545 20
= 549 209
imp 553 560
imp 559 561
all 562
all 563
+ 54 96
= 565 8
+ 547 462
= 567 209
imp 566 568
imp 559 569
all 570
all 571
all 572
+ 397 462
= 574 209
imp 203 575
imp 559 576
all 577
all 578
all 579
all 580
spec 416 1 417
spec 581 54 582
spec 573 1 583
spec 564 1 584
spec 558 54 585
spec 552 96 586
spec 3 1 236
mp 546 587 588
mp 429 589 497
mp 500 544 590
mp 427 498 591
mp 322 425 592
= 28 319
= 9 314
+ 315 328
= 130 596
= 119 0
+ 596 0
= 248 599
imp 598 600
imp 597 601
= 261 8
= 117 0
= 262 11
imp 604 605
imp 603 606
all 607
s 111
= 609 8
+ 609 20
= 611 11
imp 179 612
imp 610 613
all 614
all 615
spec 186 9 236
spec 616 28 617
spec 608 314 618
spec 602 319 619
= 130 0
+ 54 8
+ 54 20
= 623 0
+ 315 312
+ 51 625
+ 191 316
+ 303 627
+ 51 628
+ 626 629
+ 625 628
= 631 313
+ 191 327
+ 305 330
+ 304 634
+ 633 635
= 636 328
+ 51 633
+ 51 635
+ 638 639
= 640 337
imp 637 641
imp 546 642
+ 305 346
+ 325 349
+ 329 645
+ 644 646
= 647 8
+ 51 644
+ 51 646
+ 649 650
= 651 554
imp 648 652
imp 546 653
all 654
+ 325 365
+ 344 368
+ 348 657
+ 656 658
= 659 8
+ 51 656
+ 51 658
+ 661 662
= 663 209
imp 660 664
imp 559 665
all 666
all 667
+ 344 384
+ 669 96
= 670 8
+ 51 669
+ 672 462
= 673 209
imp 671 674
imp 559 675
all 676
all 677
all 678
spec 581 625 582
spec 679 628 680
spec 668 1 681
spec 655 313 682
spec 643 0 683
mp 546 684 588
+ 312 627
= 686 312
+ 327 634
= 688 327
+ 51 327
+ 55 634
+ 690 691
= 692 432
imp 689 693
imp 324 694
+ 346 645
= 696 8
+ 51 346
+ 55 645
+ 698 699
= 700 357
imp 697 701
imp 324 702
all 703
+ 365 657
= 705 8
+ 51 365
+ 55 657
+ 707 708
= 709 209
imp 706 710
imp 362 711
all 712
all 713
+ 51 384
+ 715 389
= 716 209
imp 460 717
imp 362 718
all 719
all 720
all 721
spec 405 312 418
spec 722 627 723
spec 714 54 724
spec 704 312 725
spec 695 8 726
mp 324 727 424
+ 51 330
+ 503 729
= 730 503
imp 502 731
imp 546 732
+ 51 349
+ 512 734
= 735 554
imp 511 736
imp 546 737
all 738
+ 51 368
+ 521 740
= 741 209
imp 520 742
imp 559 743
all 744
all 745
+ 531 462
= 747 209
imp 530 748
imp 559 749
all 750
all 751
all 752
spec 581 306 582
spec 753 316 754
spec 746 1 755
spec 739 306 756
spec 733 20 757
mp 546 758 588
mp 500 759 590
mp 687 728 760
mp 632 685 761
= 8 629
= 54 626
+ 315 633
= 54 765
+ 765 0
= 623 767
imp 179 768
imp 766 769
= 54 8
= 96 0
= 565 11
imp 772 773
imp 771 774
all 775
= 623 11
imp 179 777
imp 771 778
all 779
all 780
spec 186 54 236
spec 781 8 782
spec 776 626 783
spec 770 629 784
= 54 625
= 54 0
+ 315 0
= 54 788
imp 787 789
spec 196 0 236
spec 195 54 791
spec 790 625 792
= 54 312
= 54 192
imp 787 795
+ 305 0
= 8 797
imp 88 798
all 799
spec 196 8 236
spec 800 54 801
spec 796 312 802
= 54 306
= 54 797
imp 787 805
+ 325 0
= 8 807
imp 88 808
all 809
spec 196 20 236
spec 810 54 811
spec 806 306 812
= 54 54
= 54 807
imp 787 815
+ 344 0
= 8 817
imp 88 818
all 819
spec 196 96 236
spec 820 54 821
spec 816 54 822
refl 54
law 824
mp 814 823 825
mp 804 813 826
mp 794 803 827
mp 786 793 828
mp 764 785 829
+ 315 635
= 0 831
= 831 0
+ 1 8
spec 6 8 236
+ 1 628
+ 1 635
= 837 5
= 635 0
+ 8 1
add0 8
law 841
+ 8 627
+ 20 634
= 844 28
= 634 0
add0 1
law 847
+ 1 316
+ 1 330
= 850 5
= 330 0
= 330 2
spec 52 96 236
refl 316
law 855
subst 853 305 1 854 856
subst 852 545 1 848 857
refl 849
law 859
subst 851 316 1 858 860
+ 0 330
= 634 862
spec 52 20 236
refl 627
law 865
subst 863 191 1 864 866
subst 846 849 545 861 867
subst 846 545 1 848 868
refl 843
law 870
subst 845 627 1 869 871
+ 0 634
= 635 873
spec 56 8 236
refl 628
law 876
subst 874 303 8 875 877
subst 839 843 840 872 878
subst 839 840 8 842 879
refl 836
law 881
subst 838 628 8 880 882
+ 0 635
= 831 884
spec 52 0 236
refl 629
law 887
subst 885 51 1 886 888
subst 833 836 834 883 889
subst 833 834 8 835 890
subst 832 629 8 891 888
mp 763 830 892
subst 624 630 314 762 893
spec 189 8 236
subst 621 622 314 894 895
mp 595 620 896
+ 51 318
+ 315 627
+ 55 899
+ 898 900
+ 318 899
= 902 318
+ 191 634
+ 332 904
= 905 332
+ 51 332
+ 55 904
+ 907 908
= 909 338
imp 906 910
imp 324 911
+ 305 645
+ 351 913
= 914 8
+ 51 351
+ 55 913
+ 916 917
= 918 357
imp 915 919
imp 324 920
all 921
+ 325 657
+ 370 923
= 924 8
+ 51 370
+ 55 923
+ 926 927
= 928 209
imp 925 929
imp 362 930
all 931
all 932
* 54 198
+ 382 1
+ 934 935
+ 344 936
+ 937 96
= 938 8
+ 51 937
+ 940 389
= 941 209
imp 939 942
imp 362 943
all 944
all 945
all 946
spec 405 318 418
spec 947 899 948
spec 933 54 949
spec 922 318 950
spec 912 0 951
mp 324 952 424
+ 317 627
= 954 317
+ 331 634
= 956 331
+ 51 634
+ 433 958
= 959 433
imp 957 960
imp 546 961
+ 350 645
= 963 8
+ 51 645
+ 442 965
= 966 554
imp 964 967
imp 546 968
all 969
+ 369 657
= 971 8
+ 51 657
+ 452 973
= 974 209
imp 972 975
imp 559 976
all 977
all 978
+ 936 96
= 980 8
+ 51 936
+ 982 462
= 983 209
imp 981 984
imp 559 985
all 986
all 987
all 988
spec 581 317 582
spec 989 627 990
spec 979 1 991
spec 970 317 992
spec 962 8 993
mp 546 994 588
+ 316 316
= 996 316
+ 330 330
= 998 330
+ 504 729
= 1000 504
imp 999 1001
imp 429 1002
+ 349 349
= 1004 8
+ 513 734
= 1006 357
imp 1005 1007
imp 429 1008
all 1009
+ 368 368
= 1011 8
+ 522 740
= 1013 209
imp 1012 1014
imp 448 1015
all 1016
all 1017
+ 935 96
= 1019 8
+ 55 935
+ 1021 462
= 1022 209
imp 1020 1023
imp 448 1024
all 1025
all 1026
all 1027
spec 478 316 491
spec 1028 316 1029
spec 1018 54 1030
spec 1010 316 1031
spec 1003 20 1032
mp 429 1033 497
+ 548 548
= 1035 548
imp 546 1036
imp 546 1037
= 545 8
= 1035 554
imp 1039 1040
imp 546 1041
all 1042
= 1035 209
imp 1039 1044
imp 559 1045
all 1046
all 1047
+ 1 96
= 1049 8
+ 548 462
= 1051 209
imp 1050 1052
imp 559 1053
all 1054
all 1055
all 1056
spec 581 1 582
spec 1057 1 1058
spec 1048 1 1059
spec 1043 1 1060
spec 1038 96 1061
mp 546 1062 588
mp 546 1063 588
mp 997 1034 1064
mp 955 995 1065
mp 903 953 1066
= 0 900
= 20 898
+ 315 332
= 96 1070
+ 1070 0
= 119 1072
imp 88 1073
imp 1071 1074
= 111 8
= 117 11
imp 179 1077
imp 1076 1078
all 1079
= 199 8
+ 199 20
= 1082 11
imp 179 1083
imp 1081 1084
all 1085
all 1086
spec 186 20 236
spec 1087 0 1088
spec 1080 898 1089
spec 1075 900 1090
= 0 1070
= 1070 0
+ 1 20
spec 6 20 236
+ 1 318
+ 1 332
= 1097 5
= 332 0
+ 1 317
+ 1 331
= 1101 5
= 331 0
+ 20 1
add0 20
law 1105
+ 20 316
+ 96 330
= 1108 97
refl 1107
law 1110
subst 1109 316 1 858 1111
= 331 862
spec 56 20 236
refl 317
law 1115
subst 1113 304 20 1114 1116
subst 1103 1107 1104 1112 1117
subst 1103 1104 20 1106 1118
refl 1100
law 1120
subst 1102 317 20 1119 1121
+ 0 331
= 332 1123
spec 52 8 236
refl 318
law 1126
subst 1124 315 1 1125 1127
subst 1099 1100 1094 1122 1128
subst 1099 1094 20 1095 1129
refl 1096
law 1131
subst 1098 318 20 1130 1132
+ 0 332
= 1070 1134
refl 898
law 1136
subst 1135 51 1 886 1137
subst 1093 1096 1094 1133 1138
subst 1093 1094 20 1095 1139
subst 1092 898 20 1140 1137
mp 1069 1091 1141
+ 303 904
= 0 1143
= 1143 0
add0 0
law 1146
+ 0 899
+ 8 904
= 1149 11
= 904 0
+ 1 627
+ 1 634
= 1153 5
refl 1152
law 1155
subst 1154 627 1 869 1156
= 904 873
refl 899
law 1159
subst 1158 315 1 1125 1160
subst 1151 1152 545 1157 1161
subst 1151 545 1 848 1162
refl 1148
law 1164
subst 1150 899 1 1163 1165
+ 0 904
= 1143 1167
spec 56 0 236
refl 900
law 1170
subst 1168 55 0 1169 1171
subst 1145 1148 2 1166 1172
subst 1145 2 0 1147 1173
subst 1144 900 0 1174 1171
mp 1068 1142 1175
subst 598 901 319 1067 1176
mp 594 897 1177
subst 311 320 309 593 1178
refl 293
law 1180
subst 310 293 309 1179 1181
+ 51 899
+ 309 1183
+ 308 899
= 1185 308
+ 335 904
= 1187 335
+ 51 904
+ 340 1189
= 1190 340
imp 1188 1191
imp 429 1192
+ 348 345
+ 329 1194
+ 1195 913
= 1196 8
+ 55 1195
+ 51 913
+ 1198 1199
= 1200 357
imp 1197 1201
imp 429 1202
all 1203
+ 367 364
+ 348 1205
+ 1206 923
= 1207 8
+ 55 1206
+ 51 923
+ 1209 1210
= 1211 209
imp 1208 1212
imp 448 1213
all 1214
all 1215
+ 934 383
+ 367 1217
+ 1218 96
= 1219 8
+ 55 1218
+ 1221 462
= 1222 209
imp 1220 1223
imp 448 1224
all 1225
all 1226
all 1227
spec 478 308 491
spec 1228 899 1229
spec 1216 54 1230
spec 1204 308 1231
spec 1193 0 1232
mp 429 1233 497
+ 307 627
= 1235 307
+ 334 634
= 1237 334
+ 435 958
= 1239 435
imp 1238 1240
imp 429 1241
+ 1194 645
= 1243 8
+ 55 1194
+ 1245 965
= 1246 357
imp 1244 1247
imp 429 1248
all 1249
+ 1205 657
= 1251 8
+ 55 1205
+ 1253 973
= 1254 209
imp 1252 1255
imp 448 1256
all 1257
all 1258
+ 1217 96
= 1260 8
+ 55 1217
+ 1262 462
= 1263 209
imp 1261 1264
imp 448 1265
all 1266
all 1267
all 1268
spec 478 307 491
spec 1269 627 1270
spec 1259 54 1271
spec 1250 307 1272
spec 1242 8 1273
mp 429 1274 497
+ 506 729
= 1276 506
imp 502 1277
imp 429 1278
+ 55 345
+ 1280 734
= 1281 357
imp 511 1282
imp 429 1283
all 1284
+ 55 364
+ 1286 740
= 1287 209
imp 520 1288
imp 448 1289
all 1290
all 1291
+ 55 383
+ 1293 462
= 1294 209
imp 530 1295
imp 448 1296
all 1297
all 1298
all 1299
spec 478 306 491
spec 1300 316 1301
spec 1292 54 1302
spec 1285 306 1303
spec 1279 20 1304
mp 429 1305 497
mp 500 1306 590
mp 1236 1275 1307
mp 1186 1234 1308
= 1 1183
= 294 309
+ 303 335
= 240 1312
= 1 0
+ 1312 0
= 301 1315
imp 1314 1316
imp 1313 1317
= 259 8
+ 259 1
= 1320 11
imp 1314 1321
imp 1319 1322
all 1323
= 280 8
+ 280 20
= 1326 11
imp 179 1327
imp 1325 1328
all 1329
all 1330
spec 186 294 236
spec 1331 1 1332
spec 1324 309 1333
spec 1318 1183 1334
= 240 0
+ 54 246
+ 54 239
= 1338 0
+ 303 317
+ 55 1340
+ 626 1341
+ 625 1340
= 1343 308
+ 304 331
+ 633 1345
= 1346 335
+ 55 1345
+ 638 1348
= 1349 340
imp 1347 1350
imp 324 1351
+ 329 350
+ 644 1353
= 1354 8
+ 55 1353
+ 649 1356
= 1357 357
imp 1355 1358
imp 324 1359
all 1360
+ 348 369
+ 656 1362
= 1363 8
+ 55 1362
+ 661 1365
= 1366 209
imp 1364 1367
imp 362 1368
all 1369
all 1370
+ 672 389
= 1372 209
imp 671 1373
imp 362 1374
all 1375
all 1376
all 1377
spec 405 625 418
spec 1378 1340 1379
spec 1371 54 1380
spec 1361 308 1381
spec 1352 0 1382
mp 324 1383 424
+ 55 331
+ 690 1385
= 1386 435
imp 431 1387
imp 324 1388
+ 55 350
+ 698 1390
= 1391 357
imp 440 1392
imp 324 1393
all 1394
+ 55 369
+ 707 1396
= 1397 209
imp 450 1398
imp 362 1399
all 1400
all 1401
spec 722 317 723
spec 1402 54 1403
spec 1395 307 1404
spec 1389 8 1405
mp 324 1406 424
mp 427 1407 591
mp 1344 1384 1408
= 246 1341
= 239 0
= 1338 767
imp 1411 1412
imp 766 1413
= 258 0
+ 54 258
= 1416 11
imp 1415 1417
imp 771 1418
all 1419
spec 781 246 782
spec 1420 626 1421
spec 1414 1341 1422
mp 764 1423 829
+ 51 1340
+ 900 1425
+ 899 1340
= 1427 1340
+ 904 1345
= 1429 1345
+ 51 1345
+ 908 1431
= 1432 1348
imp 1430 1433
imp 429 1434
+ 913 1353
= 1436 8
+ 51 1353
+ 917 1438
= 1439 357
imp 1437 1440
imp 429 1441
all 1442
+ 923 1362
= 1444 8
+ 51 1362
+ 927 1446
= 1447 209
imp 1445 1448
imp 448 1449
all 1450
all 1451
+ 363 935
+ 344 1453
+ 1454 96
= 1455 8
+ 55 1454
+ 1457 462
= 1458 209
imp 1456 1459
imp 448 1460
all 1461
all 1462
all 1463
spec 478 899 491
spec 1464 1340 1465
spec 1452 54 1466
spec 1443 1340 1467
spec 1435 0 1468
mp 429 1469 497
+ 627 317
= 1471 317
+ 634 331
= 1473 331
+ 958 1385
= 1475 1385
imp 1474 1476
imp 324 1477
+ 645 350
= 1479 8
+ 965 1390
= 1481 357
imp 1480 1482
imp 324 1483
all 1484
+ 657 369
= 1486 8
+ 973 1396
= 1488 209
imp 1487 1489
imp 362 1490
all 1491
all 1492
+ 1453 96
= 1494 8
+ 51 1453
+ 1496 389
= 1497 209
imp 1495 1498
imp 362 1499
all 1500
all 1501
all 1502
spec 405 627 418
spec 1503 317 1504
spec 1493 54 1505
spec 1485 317 1506
spec 1478 8 1507
mp 324 1508 424
+ 729 504
= 1510 504
imp 999 1511
imp 324 1512
+ 734 513
= 1514 357
imp 1005 1515
imp 324 1516
all 1517
+ 740 522
= 1519 209
imp 1012 1520
imp 362 1521
all 1522
all 1523
+ 51 935
+ 1525 389
= 1526 209
imp 1020 1527
imp 362 1528
all 1529
all 1530
all 1531
spec 405 316 418
spec 1532 316 1533
spec 1524 54 1534
spec 1518 316 1535
spec 1513 20 1536
mp 324 1537 424
mp 997 1538 1064
mp 1472 1509 1539
mp 1428 1470 1540
= 21 1425
= 8 1143
= 180 0
+ 1143 0
= 239 1545
imp 1544 1546
imp 1543 1547
= 202 0
= 258 11
imp 1549 1550
imp 40 1551
all 1552
spec 186 0 236
spec 185 21 1554
spec 1553 900 1555
spec 1548 1425 1556
mp 1068 1557 1175
+ 898 629
+ 318 628
= 1560 1340
+ 332 635
= 1562 1345
+ 907 639
= 1564 1431
imp 1563 1565
imp 546 1566
+ 351 646
= 1568 8
+ 916 650
= 1570 554
imp 1569 1571
imp 546 1572
all 1573
+ 370 658
= 1575 8
+ 926 662
= 1577 209
imp 1576 1578
imp 559 1579
all 1580
all 1581
+ 940 462
= 1583 209
imp 939 1584
imp 559 1585
all 1586
all 1587
all 1588
spec 581 318 582
spec 1589 628 1590
spec 1582 1 1591
spec 1574 1340 1592
spec 1567 0 1593
mp 546 1594 588
+ 433 691
= 1596 1385
imp 957 1597
imp 324 1598
+ 442 699
= 1600 357
imp 964 1601
imp 324 1602
all 1603
+ 452 708
= 1605 209
imp 972 1606
imp 362 1607
all 1608
all 1609
+ 982 389
= 1611 209
imp 981 1612
imp 362 1613
all 1614
all 1615
all 1616
spec 405 317 418
spec 1617 627 1618
spec 1610 54 1619
spec 1604 317 1620
spec 1599 8 1621
mp 324 1622 424
mp 955 1623 1065
mp 1561 1595 1624
= 180 1072
imp 179 1626
imp 1071 1627
= 202 11
imp 772 1629
imp 1076 1630
all 1631
spec 1087 8 1088
spec 1632 898 1633
spec 1628 629 1634
mp 1069 1635 1141
mp 763 1636 892
subst 1544 1559 1425 1625 1637
mp 1542 1558 1638
subst 1411 1426 1341 1541 1639
mp 1410 1424 1640
subst 1339 1342 309 1409 1641
spec 189 246 236
subst 1336 1337 309 1642 1643
mp 1311 1335 1644
= 1 899
= 1 788
imp 1314 1647
spec 195 1 791
spec 1648 899 1649
= 1 627
= 1 192
imp 1314 1652
spec 800 1 801
spec 1653 627 1654
= 1 316
= 1 797
imp 1314 1657
spec 810 1 811
spec 1658 316 1659
= 1 1
= 1 807
imp 1314 1662
spec 820 1 821
spec 1663 1 1664
refl 1
law 1666
mp 1661 1665 1667
mp 1656 1660 1668
mp 1651 1655 1669
mp 1646 1650 1670
mp 1310 1645 1671
subst 302 1184 309 1309 1672
subst 302 309 293 1182 1673
mp 299 300 1674
intro 1675
mp 257 297 1676
+ 261 0
= 1678 20
imp 1679 83
all 1680
imp 1681 83
= 267 21
imp 1683 83
all 1684
imp 1685 83
imp 229 1686
imp 1682 1687
+ 609 0
= 1689 96
imp 1690 83
all 1691
imp 1692 83
+ 611 0
= 1694 119
imp 1695 83
all 1696
imp 1697 83
imp 92 1698
imp 1693 1699
all 1700
s 199
+ 1702 0
= 1703 96
imp 1704 83
all 1705
imp 1706 83
+ 1702 20
+ 1708 0
= 1709 119
imp 1710 83
all 1711
imp 1712 83
imp 92 1713
imp 1707 1714
all 1715
all 1716
spec 128 9 236
spec 1717 0 1718
spec 1701 28 1719
spec 1688 21 1720
mp 166 1721 236
mp 224 1722 236
mp 253 1677 1723
mp 245 247 1724
intro 1725
mp 225 238 1726
intro 1727
intro 1728
intro 1729
gen 1730
gen 1731
gen 1732
gen 1733
intro 1734
* 381 8
+ 1736 199
* 198 8
+ 1738 111
+ 1737 1739
= 1740 0
* 200 0
+ 1742 202
+ 381 198
* 1744 8
+ 1745 278
= 1746 0
+ 70 202
* 96 8
+ 1749 278
+ 1749 0
= 1750 1751
refl 1748
law 1753
subst 1752 202 8 236 1754
+ 64 278
= 1746 1756
refl 1743
law 1758
subst 1757 200 20 236 1759
subst 1747 1748 209 1755 1760
* 0 199
* 0 198
+ 96 111
+ 1763 1764
+ 1762 1765
= 0 1746
+ 1762 1763
+ 1768 1764
* 8 198
* 8 381
+ 1770 1771
+ 1772 0
+ 1771 0
+ 1770 1774
= 1773 1775
* 20 381
+ 1777 8
+ 1778 0
+ 1777 11
= 1779 1780
all 1781
spec 26 1762 236
spec 1782 1763 1783
spec 1776 1764 1784
+ 1768 202
+ 1772 278
= 1787 1773
+ 199 0
+ 0 199
= 1789 1790
spec 18 111 236
spec 1791 96 1792
refl 1786
law 1794
subst 1788 202 1764 1793 1795
+ 0 278
= 1746 1797
= 1745 0
+ 199 198
* 1800 0
+ 198 381
* 1802 8
= 1803 0
+ 206 204
+ 1738 1736
= 1806 0
+ 1762 204
+ 1770 1736
+ 1770 0
= 1809 1810
* 381 0
* 0 381
= 1812 1813
spec 66 198 236
spec 1814 0 1815
refl 1808
law 1817
subst 1811 204 1763 1816 1818
+ 0 1736
= 1806 1820
= 204 1763
spec 66 199 236
spec 1822 0 1823
refl 1805
law 1825
subst 1821 206 1762 1824 1826
subst 1807 1808 1768 1819 1827
* 1802 0
+ 204 1812
= 1829 1830
+ 381 8
* 1832 0
+ 1812 59
= 1833 1834
all 1835
spec 80 199 236
spec 1836 198 1837
spec 1831 0 1838
subst 1804 1805 1768 1828 1839
= 1745 64
+ 381 0
+ 0 381
= 1842 1843
spec 18 198 236
spec 1844 199 1845
refl 1742
law 1847
subst 1841 200 1800 1846 1848
subst 1799 1801 1768 1840 1849
subst 1798 1742 1768 1850 1759
subst 1747 1786 1769 1796 1851
subst 1747 1769 1766 1785 1852
subst 1767 1743 1766 1853 1759
+ 1763 111
+ 1762 96
+ 1855 1856
+ 1771 199
+ 1770 111
+ 1858 1859
= 1860 0
+ 1762 1764
+ 1763 1862
+ 1771 1810
= 1864 1775
v n8
* 20 1866
+ 1867 11
+ 1867 0
+ 8 1869
= 1868 1870
all 1871
spec 37 1763 236
spec 1872 1762 1873
spec 1865 1764 1874
+ 111 1856
+ 1763 1876
+ 199 1859
+ 1771 1878
= 1879 1774
= 1878 0
+ 1762 202
+ 1770 278
= 1883 1810
refl 1882
law 1885
subst 1884 202 1764 1793 1886
+ 199 1810
+ 1770 1789
= 1888 1889
+ 198 11
+ 198 0
+ 8 1892
= 1891 1893
all 1894
spec 37 111 236
spec 1895 1762 1896
spec 1890 96 1897
subst 1881 1882 1862 1887 1898
refl 1877
law 1900
subst 1880 1876 1862 1899 1901
+ 1858 0
+ 1771 1789
= 1903 1904
+ 1867 8
+ 1906 0
= 1907 1868
all 1908
spec 26 1763 236
spec 1909 111 1910
spec 1905 1856 1911
subst 1861 1877 1863 1902 1912
subst 1861 1863 1766 1875 1913
+ 1855 207
+ 1858 1739
= 1916 1903
+ 0 111
= 1739 1918
refl 207
law 1920
subst 1919 206 1762 1824 1921
refl 1915
law 1923
subst 1917 207 1856 1922 1924
+ 0 1739
= 1740 1926
= 1737 1790
refl 205
law 1929
subst 1928 204 1763 1816 1930
refl 208
law 1932
subst 1927 205 1855 1931 1933
subst 1741 1915 1857 1925 1934
subst 1741 1857 1766 1914 1935
subst 1741 1766 1743 1854 1936
subst 1741 1743 209 1761 1937
intro 1938
intro 1939
gen 1940
gen 1941
gen 1942
gen 1943
gen 1944
gen 1945
gen 1946
mp 219 1735 1947
intro 1948
+ 305 8
= 0 1950
= 1950 0
spec 6 0 236
= 1950 16
refl 192
law 1955
subst 1954 191 1 864 1956
subst 1952 5 0 1953 1957
subst 1951 192 0 1958 1956
subst 179 0 192 1959 236
intro 1960
gen 1961
gen 1962
gen 1963
mp 197 1949 1964
intro 1965
= 9 0
+ 0 54
spec 18 0 236
spec 17 54 1969
+ 8 54
= 0 1971
= 1971 0
s 2
s 840
= 1975 147
refl 1974
law 1977
subst 1976 2 0 1147 1978
addS 0 1
law 1980
subst 1973 1974 147 1979 1981
refl 1968
law 1983
subst 1972 1968 147 1982 1984
subst 1967 1968 188 1970 1985
gen 1986
mp 190 1966 1987
intro 1988
+ 8 20
+ 20 96
= 1991 28
refl 1990
law 1993
subst 1992 20 0 236 1994
+ 0 96
= 202 1996
refl 180
law 1998
subst 1997 96 8 236 1999
subst 1549 1990 11 1995 2000
intro 2001
intro 2002
gen 2003
gen 2004
gen 2005
gen 2006
mp 187 1989 2007
intro 2008
= 0 8
imp 2010 83
spec 169 0 236
spec 168 8 2012
imp 105 83
= 11 96
imp 2015 83
all 2016
imp 2017 83
imp 2014 2018
spec 160 8 236
spec 2019 0 2020
mp 154 2021 236
mp 158 2013 2022
imp 179 105
spec 94 8 236
spec 2024 0 2025
refl 0
law 2027
subst 2010 0 8 236 2028
mp 88 2026 2029
mp 92 236 2030
intro 2031
mp 2011 2023 2032
intro 2033
gen 2034
gen 2035
mp 177 2009 2036
intro 2037
spec 152 0 236
mp 146 2039 236
spec 1691 0 236
+ 609 8
= 2042 0
= 0 96
= 0 117
refl 119
law 2046
subst 2045 119 20 236 2047
refl 20
law 2049
subst 2044 20 119 2048 2050
= 2042 112
= 0 20
refl 8
law 2054
subst 2053 8 147 236 2055
+ 54 1996
+ 96 147
+ 111 9
= 0 2059
= 2059 0
+ 96 188
+ 111 622
= 2063 0
+ 54 97
+ 111 8
+ 54 2066
= 2067 188
= 112 1918
spec 18 96 236
spec 2069 0 2070
refl 2065
law 2072
subst 2068 97 1996 2071 2073
+ 111 188
+ 54 112
= 2075 2076
+ 199 11
+ 8 1789
= 2078 2079
all 2080
spec 37 96 236
spec 2081 54 2082
spec 2077 0 2083
subst 2064 2065 2057 2074 2084
= 2059 112
refl 2058
law 2087
subst 2086 147 188 1986 2088
subst 2061 2062 2057 2085 2089
subst 2060 2058 2057 2090 2088
+ 565 0
+ 54 111
+ 2093 8
= 2094 0
+ 2093 0
= 2096 2076
+ 622 0
+ 54 11
= 2098 2099
all 2100
spec 26 54 236
spec 2101 96 2102
spec 2097 0 2103
subst 2095 2065 2057 2074 2104
= 2042 16
= 609 0
+ 96 54
spec 2069 54 2070
+ 111 54
= 0 2110
= 2110 0
+ 96 1
s 2113
+ 111 1
s 2115
= 2116 147
add0 96
law 2118
refl 2114
law 2120
subst 2117 2113 96 2119 2121
addS 96 1
law 2123
subst 2112 2114 261 2122 2124
refl 2108
law 2126
subst 2111 2108 261 2125 2127
subst 2107 2108 565 2109 2128
refl 1678
law 2130
subst 2106 261 565 2129 2131
subst 2043 2092 2057 2105 2132
subst 2043 2057 2058 2091 2133
subst 2052 147 8 2056 2134
subst 2043 119 20 2051 2135
mp 1679 2041 2136
intro 2137
mp 1693 236 2138
intro 2139
gen 2140
mp 150 2040 2141
intro 2142
dne 2143
mp 1682 236 2144
intro 2145
= 96 97
subst 2010 0 1 236 2028
= 0 2113
refl 1104
law 2150
subst 2149 1104 20 1106 2151
subst 2147 1 0 2148 2152
subst 772 28 8 236 2153
mp 40 236 2154
intro 2155
dne 2156
mp 1682 236 2157
intro 2158
mp 146 2146 2159
intro 2160
dne 2161
mp 1682 236 2162
intro 2163
gen 2164
mp 91 236 2165
intro 2166
dne 2167
intro 2168
intro 2169
gen 2170
gen 2171
mp 170 2038 2172
intro 2173
imp 166 83
= 11 130
imp 2176 83
all 2177
imp 2178 83
imp 2175 2179
all 2180
imp 160 2181
all 2182
imp 86 83
= 11 1
imp 2185 83
all 2186
imp 2187 83
imp 2184 2188
all 2189
ind 160
spec 86 0 236
mp 86 236 2192
intro 2193
dne 2194
intro 2195
gen 2196
mp 2190 2191 2197
= 28 261
imp 2199 83
all 2200
imp 2201 83
= 11 609
imp 2203 83
all 2204
imp 2205 83
spec 137 0 236
spec 136 20 2207
= 112 8
imp 2209 83
all 2210
imp 2211 83
imp 2212 83
= 11 111
imp 2214 83
all 2215
imp 2216 83
imp 2213 2217
spec 2218 0 236
= 1689 8
imp 2220 83
all 2221
imp 2222 83
= 1689 9
imp 2224 83
all 2225
imp 2226 83
imp 2212 2227
spec 137 20 236
spec 2228 0 2229
mp 105 2230 236
subst 2223 147 8 2056 2231
mp 1682 236 2232
intro 2233
mp 2014 2219 2234
mp 2018 2208 2235
subst 2206 147 8 2056 2236
mp 2202 236 2237
intro 2238
gen 2239
mp 150 2040 2240
intro 2241
dne 2242
mp 2179 236 2243
intro 2244
= 11 261
imp 2246 83
all 2247
imp 2248 83
spec 86 9 236
subst 2249 1 0 2148 2250
mp 2179 236 2251
intro 2252
mp 146 2245 2253
intro 2254
dne 2255
intro 2256
gen 2257
intro 2258
gen 2259
mp 2183 2198 2260
mp 161 2174 2261
intro 2262
= 147 1
imp 2264 83
= 9 147
imp 2266 83
all 2267
imp 2268 83
imp 2265 2269
imp 152 2270
all 2271
imp 1661 83
= 1 147
imp 2274 83
all 2275
imp 2276 83
imp 2273 2277
ind 152
mp 1661 236 1667
intro 2280
dne 2281
intro 2282
mp 2278 2279 2283
= 147 147
spec 2267 0 236
refl 147
law 2287
mp 2285 2286 2288
intro 2289
intro 2290
intro 2291
gen 2292
mp 2272 2284 2293
mp 153 2263 2294
intro 2295
nz 0
law 2297
+ 8 147
= 2299 840
+ 0 9
= 2301 2
= 9 1
imp 2302 2303
+ 0 130
= 2305 16
= 130 8
imp 2306 2307
all 2308
spec 49 147 236
spec 2309 1 2310
spec 2304 8 2311
+ 20 9
= 2313 0
+ 130 8
= 2315 0
= 0 1104
refl 840
law 2318
subst 2317 840 8 842 2319
subst 2316 8 840 2320 236
+ 54 16
= 0 2315
+ 623 8
= 2324 0
+ 54 21
= 2326 188
= 28 45
spec 18 8 236
spec 2328 0 2329
refl 2099
law 2331
subst 2327 11 16 2330 2332
+ 623 0
+ 54 28
= 2334 2335
spec 2101 8 2102
spec 2336 0 2337
subst 2325 2099 2322 2333 2338
= 2315 16
spec 2328 54 2329
+ 20 54
= 0 2342
= 2342 0
s 1104
= 2345 147
refl 1975
law 2347
subst 2346 840 8 842 2348
addS 8 1
law 2350
subst 2344 1975 9 2349 2351
refl 1971
law 2353
subst 2343 1971 9 2352 2354
subst 621 1971 622 2341 2355
refl 10
law 2357
subst 2340 9 622 2356 2358
subst 2316 2098 2322 2339 2359
subst 2323 10 2322 2360 2358
+ 8 188
+ 20 622
= 2363 0
+ 20 188
= 2365 2335
+ 96 11
+ 8 97
= 2367 2368
all 2369
spec 37 8 236
spec 2370 54 2371
spec 2366 0 2372
subst 2364 2099 2322 2333 2373
= 2313 28
refl 2299
law 2376
subst 2375 147 188 1986 2377
subst 2314 2362 2322 2374 2378
subst 2314 2322 10 2361 2379
subst 2314 10 840 2321 2380
mp 2300 2312 2381
mp 2264 2298 2382
mp 83 236 2383
intro 2384
gen 2385
mp 141 236 2386
intro 2387
dne 2388
intro 2389
gen 2390
mp 144 2296 2391
intro 2392
= 1678 130
imp 2394 83
all 2395
imp 2396 83
spec 2395 0 236
+ 261 8
= 2399 147
= 0 119
refl 28
law 2402
subst 2401 28 8 236 2403
subst 2053 8 28 2404 2055
= 2399 0
+ 54 45
s 28
s 119
= 0 2409
= 2409 0
+ 45 54
+ 8 96
+ 2413 54
= 2414 0
+ 0 623
= 2362 2099
spec 37 0 236
spec 36 54 2418
spec 2417 20 2419
+ 0 2342
+ 8 2108
= 2422 11
= 97 1996
spec 18 20 236
spec 2424 54 2425
refl 2421
law 2427
subst 2423 2342 623 2426 2428
+ 2413 0
= 2430 2368
spec 26 0 236
spec 25 20 2432
spec 2431 54 2433
subst 2415 2421 2416 2429 2434
subst 2415 2416 2407 2420 2435
s 45
= 0 2414
+ 45 1
s 2439
+ 2413 1
s 2441
= 2442 147
add0 45
law 2444
refl 2440
law 2446
subst 2443 2439 45 2445 2447
addS 45 1
law 2449
subst 2415 2440 2437 2448 2450
refl 2412
law 2452
subst 2438 2412 2437 2451 2453
= 2409 147
spec 2424 0 2425
refl 2408
law 2457
subst 2455 28 45 2456 2458
subst 2411 2437 2412 2454 2459
subst 2411 2412 2407 2436 2460
subst 2410 2408 2407 2461 2458
+ 565 8
= 2463 0
+ 54 119
= 2465 188
refl 2335
law 2467
subst 2466 28 45 2456 2468
= 2092 2065
spec 2101 20 2102
spec 2470 0 2471
subst 2464 2335 2407 2469 2472
= 2399 16
= 261 0
= 0 2108
= 2108 0
= 2114 147
refl 2345
law 2479
subst 2478 1104 20 1106 2480
addS 20 1
law 2482
subst 2477 2345 130 2481 2483
refl 2342
law 2485
subst 2476 2342 130 2484 2486
subst 2475 2342 623 2426 2487
refl 131
law 2489
subst 2474 130 623 2488 2490
subst 2406 2334 2407 2473 2491
subst 2406 2407 2408 2462 2492
subst 2400 28 8 2405 2493
mp 132 2398 2494
intro 2495
mp 2397 236 2496
intro 2497
gen 2498
mp 91 236 2499
intro 2500
dne 2501
intro 2502
gen 2503
gen 2504
mp 138 2393 2505
intro 2506
+ 199 96
+ 2508 0
= 2509 117
imp 2510 83
all 2511
imp 2512 83
+ 198 111
+ 2514 0
= 2515 2508
imp 2516 83
all 2517
imp 2518 83
+ 2508 11
= 2520 117
spec 2517 11 236
+ 2514 21
= 2523 1996
+ 199 8
= 0 199
+ 198 20
= 0 2527
refl 2525
law 2529
subst 2528 2525 111 236 2530
refl 111
law 2532
subst 2526 111 2525 2531 2533
+ 2527 0
= 2523 2535
= 0 2066
refl 97
law 2538
subst 2537 97 20 236 2539
subst 2044 20 97 2540 2050
= 2523 0
+ 96 199
+ 8 2543
+ 0 2544
+ 2525 97
+ 2527 2066
= 0 2547
= 2547 0
+ 8 199
+ 2550 1996
+ 20 198
+ 8 111
+ 2552 2553
= 2554 0
+ 0 2543
+ 8 2556
spec 2370 0 2371
spec 35 2543 2558
+ 199 1996
+ 8 2560
+ 198 2553
+ 20 2562
= 2563 28
= 2562 0
+ 0 2508
+ 8 2514
= 2567 11
+ 0 198
= 1892 2569
spec 18 199 236
spec 2570 96 2571
refl 2566
law 2573
subst 2568 2508 2543 2572 2574
+ 381 11
+ 8 1842
= 2576 2577
all 2578
spec 37 199 236
spec 2579 0 2580
spec 1894 96 2581
subst 2565 2566 2556 2575 2582
refl 2561
law 2584
subst 2564 2560 2556 2583 2585
+ 2552 0
+ 20 1892
= 2587 2588
= 220 2367
all 2590
spec 26 8 236
spec 2591 199 2592
spec 2589 1996 2593
subst 2555 2561 2557 2586 2594
subst 2555 2557 2545 2559 2595
+ 2550 97
+ 2552 2066
= 2598 2587
refl 2597
law 2600
subst 2599 97 1996 2071 2601
+ 0 2066
= 2547 2603
spec 2570 8 2571
refl 2546
law 2606
subst 2604 2525 2550 2605 2607
subst 2549 2597 2551 2602 2608
subst 2549 2551 2545 2596 2609
subst 2548 2546 2545 2610 2607
+ 2543 16
+ 111 198
+ 2613 1990
= 2614 0
+ 0 2550
+ 96 2616
+ 8 2552
+ 111 2618
= 2619 0
+ 96 2550
+ 0 2621
+ 111 2552
+ 8 2623
= 2624 11
+ 111 28
+ 20 112
= 2626 2627
spec 2081 8 2082
spec 2628 199 2629
refl 2622
law 2631
subst 2625 2621 2544 2630 2632
+ 111 11
+ 8 112
= 2634 2635
spec 2081 0 2082
spec 2636 2550 2637
subst 2620 2622 2545 2633 2638
+ 199 16
+ 96 2640
+ 198 1990
+ 111 2642
= 2643 112
= 2642 0
+ 0 2525
+ 8 2527
= 2647 11
refl 2646
law 2649
subst 2648 2525 2550 2605 2650
spec 1894 8 2581
subst 2645 2646 2616 2651 2652
refl 2641
law 2654
subst 2644 2640 2616 2653 2655
+ 2613 0
+ 111 1892
= 2657 2658
+ 2525 0
= 2660 2078
all 2661
spec 26 96 236
spec 2662 199 2663
spec 2659 16 2664
subst 2615 2641 2617 2656 2665
subst 2615 2617 2545 2639 2666
+ 2543 11
+ 2613 21
= 2669 2657
refl 2668
law 2671
subst 2670 11 16 2330 2672
= 2523 246
refl 2520
law 2675
subst 2674 2508 2543 2572 2676
subst 2542 2668 2612 2673 2677
subst 2542 2612 2545 2667 2678
subst 2542 2545 2546 2611 2679
subst 2536 97 20 2541 2680
subst 2524 2525 111 2534 2681
mp 2521 2522 2682
intro 2683
mp 2519 236 2684
intro 2685
gen 2686
mp 100 236 2687
intro 2688
dne 2689
mp 2513 236 2690
intro 2691
gen 2692
mp 115 236 2693
intro 2694
dne 2695
intro 2696
intro 2697
gen 2698
gen 2699
gen 2700
gen 2701
mp 129 2507 2702
intro 2703
= 112 20
imp 2705 83
all 2706
imp 2707 83
= 1789 96
imp 2709 83
all 2710
imp 2711 83
= 2634 20
spec 2710 11 236
+ 199 21
= 2715 0
= 2715 16
= 0 111
= 0 1082
refl 2066
law 2720
subst 2719 2066 96 236 2721
refl 96
law 2723
subst 2718 96 2066 2722 2724
+ 0 2553
+ 2066 0
+ 1082 8
= 0 2728
= 2728 0
+ 2553 0
+ 20 199
+ 2732 8
= 2733 0
+ 8 1918
spec 35 111 2558
+ 20 2525
= 2737 28
spec 1791 0 1792
refl 2635
law 2740
subst 2738 112 1918 2739 2741
+ 2732 0
+ 20 1789
= 2743 2744
spec 2591 111 2592
spec 2745 0 2746
subst 2734 2635 2735 2742 2747
subst 2734 2735 2726 2736 2748
= 2728 16
spec 1791 8 1792
refl 2727
law 2752
subst 2750 2066 2553 2751 2753
subst 2730 2731 2726 2749 2754
subst 2729 2727 2726 2755 2753
+ 111 16
+ 199 1990
= 2758 0
+ 8 1082
= 2760 11
refl 2603
law 2762
subst 2761 2066 2553 2751 2763
spec 1895 0 1896
spec 2080 8 2765
subst 2759 2603 2726 2764 2766
= 2715 1789
refl 2634
law 2769
subst 2768 11 16 2330 2770
subst 2716 2757 2726 2767 2771
subst 2716 2726 2727 2756 2772
subst 2717 2066 96 2725 2773
subst 2716 97 20 2541 2774
mp 2713 2714 2775
intro 2776
mp 2712 236 2777
intro 2778
gen 2779
mp 100 236 2780
intro 2781
dne 2782
mp 2708 236 2783
intro 2784
gen 2785
mp 100 236 2786
intro 2787
dne 2788
intro 2789
intro 2790
gen 2791
gen 2792
gen 2793
mp 110 2704 2794
intro 2795
= 840 0
spec 90 1 236
= 1104 0
subst 2799 8 0 236 842
mp 2797 2798 2800
intro 2801
intro 2802
gen 2803
gen 2804
mp 95 2796 2805
intro 2806
spec 84 0 236
mp 6 2808 1953
intro 2809
gen 2810
mp 87 2807 2811
intro 2812
* 180 8
= 2814 0
* 0 21
* 8 180
= 2817 0
* 0 20
+ 2819 64
* 8 96
* 8 20
+ 2821 2822
= 2823 0
+ 70 64
+ 1749 2822
= 2826 1751
spec 66 0 236
spec 65 8 2828
refl 2825
law 2830
subst 2827 64 59 2829 2831
+ 0 2822
= 2823 2833
spec 65 20 2828
refl 2820
law 2836
subst 2834 2819 70 2835 2837
subst 2824 2825 77 2832 2838
* 8 97
+ 2821 59
= 2840 2841
spec 74 0 236
spec 73 20 2843
spec 2842 8 2844
subst 2818 2820 77 2839 2845
* 180 0
* 0 180
= 2847 2848
spec 66 21 236
spec 2849 0 2850
subst 2815 2816 77 2846 2851
gen 2852
gen 2853
gen 2854
mp 81 2813 2855
intro 2856
* 20 2299
* 20 147
+ 69 2859
= 2858 2860
imp 72 2861
all 2862
* 8 2
* 8 1
+ 59 2865
= 2864 2866
ind 72
* 20 840
= 2869 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2873 2874
* 20 1
= 0 2876
mul0 8
law 2878
refl 2865
law 2880
subst 2877 2865 1 2879 2881
refl 2872
law 2883
subst 2875 1 2865 2882 2884
= 0 2873
add0 59
law 2887
subst 2886 2872 59 2888 2884
subst 2871 2872 2866 2885 2889
= 2869 70
refl 2864
law 2892
subst 2891 2 0 1147 2893
subst 2870 59 2866 2890 2894
mp 2867 2868 2895
* 96 2313
= 2897 0
* 20 12
s 21
* 96 2900
= 2901 0
+ 68 20
* 96 21
+ 2904 96
= 2905 0
+ 71 20
* 96 20
+ 2908 1749
+ 2909 96
= 2910 0
+ 70 20
+ 69 2912
+ 1749 96
+ 2908 2914
+ 2908 0
= 2915 2916
* 96 9
= 0 2918
mulS 20 0
law 2920
refl 2859
law 2922
subst 2919 2859 2912 2921 2923
refl 2913
law 2925
subst 2917 2912 2859 2924 2926
+ 2909 0
+ 2908 1751
= 2928 2929
* 111 96
+ 2931 8
+ 2932 0
+ 2931 11
= 2933 2934
all 2935
spec 26 69 236
spec 2936 70 2937
spec 2930 20 2938
subst 2911 2913 2860 2927 2939
= 2905 1996
refl 2903
law 2942
subst 2941 68 71 236 2943
subst 2906 2907 2860 2940 2944
mulS 20 11
law 2946
subst 2902 2903 2860 2945 2947
* 96 0
= 2897 2949
addS 8 0
law 2951
refl 2858
law 2953
subst 2950 2299 12 2952 2954
subst 2898 2899 2860 2948 2955
intro 2956
gen 2957
mp 2863 2896 2958
gen 2959
gen 2960
mp 75 2857 2961
intro 2962
* 8 147
* 147 8
= 2964 2965
imp 65 2966
all 2967
* 0 1
= 2969 51
ind 65
= 2865 0
= 0 315
refl 51
law 2974
subst 2973 51 1 886 2975
mul0 0
law 2977
subst 2972 1 51 2976 2978
mp 2970 2971 2979
* 20 9
= 2981 0
+ 59 8
+ 69 20
= 2984 0
+ 64 8
* 9 20
= 0 2987
spec 62 0 236
spec 61 8 2989
refl 2965
law 2991
subst 2988 2965 2986 2990 2992
= 2984 45
refl 2983
law 2995
subst 2994 59 64 236 2996
subst 2985 2986 2965 2993 2997
mulS 8 0
law 2999
subst 2982 2983 2965 2998 3000
intro 3001
gen 3002
mp 2968 2980 3003
gen 3004
mp 67 2963 3005
intro 3006
* 9 147
+ 2964 147
= 3008 3009
imp 61 3010
all 3011
* 147 1
+ 2969 1
= 3013 3014
ind 61
* 9 1
= 3017 0
+ 2865 1
= 0 3019
add0 2969
law 3021
refl 3014
law 3023
subst 3020 3014 2969 3022 3024
= 0 2865
refl 2969
law 3027
subst 3026 2969 1 2978 3028
subst 1314 2969 3014 3025 3029
mul0 147
law 3031
subst 3018 1 3014 3030 3032
mp 3015 3016 3033
* 130 9
= 3035 0
+ 58 9
* 130 8
+ 3038 130
= 3039 0
+ 60 9
+ 69 8
+ 3042 130
= 3043 0
+ 60 8
s 3045
+ 3042 20
s 3047
= 3048 0
+ 2983 0
s 3050
+ 2984 8
s 3052
= 3053 0
+ 2983 147
+ 2984 9
= 3056 2301
= 0 2981
refl 2964
law 3059
subst 3058 2964 2983 3000 3060
refl 3055
law 3062
subst 3057 2983 2964 3061 3063
= 0 3056
addS 2983 0
law 3066
subst 3065 3055 3051 3067 3063
subst 3054 3055 3009 3064 3068
= 3048 147
+ 3042 0
+ 2874 8
= 3071 3072
+ 2908 8
+ 3074 0
+ 2916 8
= 3075 3076
all 3077
spec 32 59 236
spec 3078 0 3079
spec 3073 8 3080
refl 3046
law 3082
subst 3070 3045 3050 3081 3083
subst 3049 3051 3009 3069 3084
addS 60 8
law 3086
subst 3044 3046 3009 3085 3087
= 3039 2305
refl 3037
law 3090
subst 3089 58 60 236 3091
subst 3040 3041 3009 3088 3092
mulS 9 0
law 3094
subst 3036 3037 3009 3093 3095
intro 3096
gen 3097
mp 3012 3034 3098
gen 3099
mp 63 3007 3100
intro 3101
* 54 147
= 3103 147
imp 56 3104
all 3105
* 54 1
= 3107 1
ind 56
mul0 54
law 3110
mp 3108 3109 3111
* 54 9
= 3113 0
+ 55 54
+ 303 54
= 3116 0
+ 55 1
s 3118
+ 303 1
s 3120
= 3121 0
s 55
s 303
= 3124 147
refl 3123
law 3126
subst 3125 55 0 236 3127
= 3121 147
add0 55
law 3130
refl 3119
law 3132
subst 3129 3118 55 3131 3133
subst 3122 3123 147 3128 3134
addS 55 1
law 3136
subst 3117 3119 147 3135 3137
mulS 54 0
law 3139
subst 3114 3115 147 3138 3140
intro 3141
gen 3142
mp 3106 3112 3143
mp 57 3102 3144
intro 3145
* 1 147
= 3147 1
imp 52 3148
all 3149
* 1 1
= 3151 1
ind 52
mul0 1
law 3154
mp 3152 3153 3155
* 1 9
= 3157 0
+ 315 1
= 3159 0
add0 51
law 3161
subst 3160 51 1 236 3162
mulS 1 0
law 3164
subst 3158 548 1 3163 3165
intro 3166
gen 3167
mp 3150 3156 3168
mp 53 3146 3169
intro 3170
= 97 28
= 96 20
imp 3172 3173
= 112 11
imp 3175 1076
all 3176
spec 43 20 236
spec 3177 8 3178
spec 3174 0 3179
= 2413 0
spec 17 8 1969
subst 3181 16 11 3182 236
subst 598 45 11 3183 2456
mp 39 3180 3184
intro 3185
gen 3186
gen 3187
gen 3188
mp 50 3171 3189
intro 3190
+ 20 147
= 3192 2299
imp 3193 40
imp 41 3194
all 3195
= 840 2
imp 3197 88
ind 41
subst 2799 2 0 1147 236
subst 179 840 0 3200 2320
intro 3201
mp 3198 3199 3202
= 2408 12
inj 28 11
law 3205
+ 96 9
= 3207 0
subst 3208 2299 12 2952 236
= 0 3207
addS 20 0
law 3211
refl 3192
law 3213
subst 3210 3192 2408 3212 3214
subst 2411 3192 12 3209 3215
mp 3204 3206 3216
mp 39 236 3217
intro 3218
intro 3219
gen 3220
mp 3196 3203 3221
gen 3222
gen 3223
mp 44 3191 3224
intro 3225
+ 96 21
= 3227 0
+ 180 8
= 3229 0
+ 1990 0
+ 1991 0
+ 20 97
= 3232 3233
spec 2591 20 2592
spec 3234 0 3235
= 3229 16
spec 2424 8 2425
refl 22
law 3239
subst 3237 21 1990 3238 3240
subst 3230 3231 34 3236 3241
= 0 3229
+ 180 0
+ 96 28
= 3244 3245
= 2727 2634
all 3247
spec 26 20 236
spec 3248 8 3249
spec 3246 0 3250
subst 3243 22 23 3251 3240
subst 3228 22 34 3242 3252
gen 3253
gen 3254
gen 3255
mp 38 3226 3256
intro 3257
+ 20 16
+ 119 20
= 0 3260
spec 3248 0 3249
spec 2590 8 3262
refl 29
law 3264
subst 3261 29 3259 3263 3265
= 3227 97
refl 23
law 3268
subst 3267 11 16 2330 3269
subst 3228 3259 29 3266 3270
subst 3230 23 29 3271 3251
gen 3272
gen 3273
gen 3274
mp 33 3258 3275
intro 3276
+ 21 147
+ 20 2299
= 3278 3279
imp 24 3280
all 3281
+ 11 1
+ 8 2
= 3283 3284
ind 24
+ 21 1
= 3287 0
= 21 28
= 0 840
refl 2
law 3291
subst 3290 2 0 1147 3292
refl 11
law 3294
subst 3289 0 2 3293 3295
add0 11
law 3297
subst 3288 11 3284 3296 3298
mp 3285 3286 3299
+ 180 9
= 3301 0
s 22
s 3229
= 3304 0
s 23
s 3227
= 3307 0
+ 20 12
+ 96 2900
= 3310 97
= 0 2313
subst 3312 2299 12 2952 2377
refl 3309
law 3314
subst 3311 12 2299 3313 3315
= 0 3310
addS 20 11
law 3318
subst 3317 3309 3306 3319 3315
subst 3308 3309 3279 3316 3320
= 3304 147
refl 3303
law 3323
subst 3322 22 23 236 3324
subst 3305 3306 3279 3321 3325
addS 21 0
law 3327
subst 3302 3303 3279 3326 3328
intro 3329
gen 3330
mp 3282 3300 3331
gen 3332
gen 3333
mp 27 3277 3334
intro 3335
+ 147 8
= 2299 3337
imp 17 3338
all 3339
= 2 5
ind 17
= 0 834
refl 5
law 3344
subst 3343 5 0 1953 3345
subst 2797 0 5 3346 1147
mp 3341 3342 3347
= 2900 0
s 16
+ 9 20
= 0 3351
spec 14 0 236
spec 13 8 3353
refl 3337
law 3355
subst 3352 3337 3350 3354 3356
= 2900 147
refl 12
law 3359
subst 3358 11 16 236 3360
subst 3349 3350 3337 3357 3361
subst 2314 12 3337 3362 2952
intro 3363
gen 3364
mp 3340 3348 3365
gen 3366
mp 19 3336 3367
intro 3368
+ 9 147
s 2299
= 3370 3371
imp 13 3372
all 3373
+ 147 1
= 3375 1974
ind 13
+ 9 1
= 3378 0
subst 2266 0 2 3293 2288
add0 147
law 3381
subst 3379 147 1974 3380 3382
mp 3376 3377 3383
+ 130 9
= 3385 0
s 10
s 2315
= 3388 0
s 12
s 2900
= 3391 147
refl 3390
law 3393
subst 3392 12 2299 3313 3394
= 3388 147
refl 3387
law 3397
subst 3396 10 12 236 3398
subst 3389 3390 3371 3395 3399
addS 9 0
law 3401
subst 3386 3387 3371 3400 3402
intro 3403
gen 3404
mp 3374 3384 3405
gen 3406
mp 15 3369 3407
intro 3408
+ 1 147
= 3410 147
imp 6 3411
all 3412
ind 6
mp 546 3414 848
+ 1 9
= 3416 0
s 5
s 834
= 3419 147
refl 3418
law 3421
subst 3420 5 0 236 3422
addS 1 0
law 3424
subst 3417 3418 147 3423 3425
intro 3426
gen 3427
mp 3413 3415 3428
mp 7 3409 3429
intro 3430
gen 1147
mp 4 3431 3432"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ (n1 + n2)) + n4) = (n1 + n3)) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)) → (∃ n4 : Nat, (((Nat.succ (n1 + n2)) + n4) = (n1 + n3)))))))))) :=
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
