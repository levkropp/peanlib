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
  peanis_table% "z
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 3 10
imp 9 11
+ 4 2
= 13 1
imp 14 6
all 15
imp 16 6
= 2 0
imp 17 18
imp 19 6
imp 12 20
imp 21 6
v n3
s 23
+ 24 2
v n4
= 25 26
imp 27 6
all 28
imp 29 6
s 4
+ 31 2
+ 26 1
= 32 33
imp 34 6
all 35
imp 36 6
= 10 0
imp 38 6
+ 10 2
= 40 23
imp 41 6
all 42
imp 43 6
+ 23 1
= 13 45
imp 46 6
all 47
imp 48 6
imp 44 49
imp 49 44
imp 51 6
imp 50 52
imp 53 6
imp 39 54
imp 37 55
imp 30 56
imp 22 57
all 58
all 59
all 60
all 61"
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
= 28 96
imp 171 83
all 172
imp 173 83
imp 174 155
imp 101 145
imp 176 83
imp 175 177
imp 178 83
= 11 96
imp 180 83
all 181
imp 182 83
imp 179 183
all 184
all 185
all 186
= 10 20
imp 188 83
all 189
imp 190 83
imp 154 191
all 192
all 193
imp 166 83
imp 195 158
all 196
all 197
= 96 8
= 20 0
+ 96 20
= 201 11
imp 200 202
imp 199 203
all 204
all 205
all 206
all 207
+ 54 0
= 147 209
all 210
* 1 20
+ 212 0
= 8 213
imp 88 214
all 215
all 216
all 217
v n6
v n5
+ 219 220
= 221 20
+ 111 96
= 223 8
* 219 0
+ 225 111
* 220 0
+ 227 96
+ 226 228
+ 70 8
= 229 230
imp 224 231
imp 222 232
all 233
all 234
all 235
all 236
all 237
all 238
all 239
+ 96 54
= 28 241
imp 242 83
all 243
imp 244 83
imp 245 183
imp 183 245
hyp
= 209 20
imp 249 83
all 250
imp 251 83
= 209 8
imp 252 253
= 28 54
imp 255 83
all 256
imp 257 83
imp 258 145
imp 252 83
= 131 54
imp 261 83
all 262
imp 263 83
s 241
+ 265 0
= 266 20
imp 267 83
all 268
imp 269 83
imp 270 83
+ 111 54
s 272
+ 273 0
= 274 8
imp 275 83
all 276
imp 277 83
imp 278 83
= 11 272
imp 280 83
all 281
imp 282 83
imp 279 283
+ 20 54
spec 197 285 248
spec 284 8 286
+ 54 20
s 288
+ 289 0
= 290 288
imp 291 83
all 292
imp 293 83
+ 54 8
spec 143 295 248
+ 130 265
+ 297 0
= 298 288
imp 299 83
all 300
imp 301 83
= 290 297
imp 303 83
all 304
imp 305 83
+ 54 96
s 307
+ 308 0
s 96
+ 310 273
= 309 311
imp 312 83
all 313
imp 314 83
+ 311 0
= 316 8
imp 317 83
all 318
imp 319 83
= 309 8
imp 321 83
all 322
imp 323 83
imp 320 324
imp 315 325
+ 54 111
s 327
+ 328 0
= 329 20
imp 330 83
all 331
imp 332 83
= 329 8
imp 334 83
all 335
imp 336 83
imp 92 337
imp 333 338
all 339
s 285
+ 9 341
s 295
spec 109 343 248
spec 340 342 344
spec 326 295 345
+ 343 288
= 347 342
spec 304 288 248
+ 289 307
= 350 0
* 54 8
* 54 20
* 1 96
s 54
s 355
+ 354 356
+ 353 357
+ 352 358
+ 51 359
= 0 297
= 297 0
+ 354 54
+ 212 363
+ 352 364
+ 51 365
* 1 8
+ 354 355
+ 353 368
+ 367 369
+ 51 370
+ 366 371
+ 365 370
= 373 359
+ 1 1
= 375 1
* 1 111
+ 377 54
+ 354 378
+ 353 379
* 54 96
+ 377 355
+ 381 382
+ 212 383
+ 380 384
+ 377 356
+ 381 386
+ 353 387
= 385 388
+ 51 380
+ 51 384
+ 390 391
+ 51 388
= 392 393
imp 389 394
imp 376 395
* 1 220
+ 397 54
+ 377 398
+ 381 399
* 54 111
+ 397 355
+ 401 402
+ 354 403
+ 400 404
= 405 8
+ 51 400
+ 51 404
+ 407 408
+ 51 8
= 409 410
imp 406 411
imp 376 412
all 413
= 375 20
* 1 219
+ 416 54
+ 397 417
+ 401 418
* 54 220
+ 416 355
+ 420 421
+ 377 422
+ 419 423
= 424 8
+ 51 419
+ 51 423
+ 426 427
= 428 230
imp 425 429
imp 415 430
all 431
all 432
v n7
* 1 434
+ 435 54
+ 416 436
+ 420 437
+ 438 96
= 439 8
+ 51 438
+ 51 96
+ 441 442
= 443 230
imp 440 444
imp 415 445
all 446
all 447
all 448
+ 51 111
+ 450 442
= 451 230
imp 224 452
imp 415 453
all 454
all 455
all 456
all 457
+ 1 220
= 459 20
+ 450 228
= 461 230
imp 224 462
imp 460 463
all 464
all 465
all 466
all 467
all 468
spec 239 1 248
spec 469 1 470
spec 458 365 471
spec 449 370 472
spec 433 1 473
spec 414 359 474
spec 396 0 475
spec 3 1 248
mp 376 476 477
+ 364 369
= 479 358
+ 54 1
= 481 54
+ 379 383
= 483 387
+ 55 379
+ 51 383
+ 485 486
+ 55 387
= 487 488
imp 484 489
imp 482 490
+ 399 403
= 492 8
+ 55 399
+ 51 403
+ 494 495
+ 55 8
= 496 497
imp 493 498
imp 482 499
all 500
= 481 20
+ 418 422
= 503 8
+ 55 418
+ 51 422
+ 505 506
= 507 230
imp 504 508
imp 502 509
all 510
all 511
+ 437 96
= 513 8
+ 55 437
+ 515 442
= 516 230
imp 514 517
imp 502 518
all 519
all 520
all 521
+ 55 111
+ 523 442
= 524 230
imp 224 525
imp 502 526
all 527
all 528
all 529
all 530
+ 54 220
= 532 20
+ 523 228
= 534 230
imp 224 535
imp 533 536
all 537
all 538
all 539
all 540
all 541
spec 239 54 248
spec 542 1 543
spec 531 364 544
spec 522 369 545
spec 512 54 546
spec 501 358 547
spec 491 8 548
spec 3 54 248
mp 482 549 550
+ 363 368
= 552 357
+ 1 54
= 554 54
+ 378 382
= 556 386
+ 51 378
+ 55 382
+ 558 559
+ 55 386
= 560 561
imp 557 562
imp 555 563
+ 398 402
= 565 8
+ 51 398
+ 55 402
+ 567 568
= 569 497
imp 566 570
imp 555 571
all 572
= 554 20
+ 417 421
= 575 8
+ 51 417
+ 55 421
+ 577 578
= 579 230
imp 576 580
imp 574 581
all 582
all 583
+ 436 96
= 585 8
+ 51 436
+ 55 96
+ 587 588
= 589 230
imp 586 590
imp 574 591
all 592
all 593
all 594
+ 450 588
= 596 230
imp 224 597
imp 574 598
all 599
all 600
all 601
all 602
spec 469 54 470
spec 603 363 604
spec 595 368 605
spec 584 54 606
spec 573 357 607
spec 564 20 608
spec 6 54 248
mp 555 609 610
+ 54 355
= 612 356
+ 51 54
+ 51 355
+ 614 615
+ 51 356
= 616 617
imp 613 618
imp 376 619
= 612 8
= 616 410
imp 621 622
imp 376 623
all 624
= 616 230
imp 621 626
imp 415 627
all 628
all 629
= 307 8
+ 614 442
= 632 230
imp 631 633
imp 415 634
all 635
all 636
all 637
spec 458 54 471
spec 638 355 639
spec 630 1 640
spec 625 356 641
spec 620 96 642
mp 376 643 477
= 612 0
+ 355 54
= 646 0
+ 355 1
s 648
= 649 147
spec 3 355 248
refl 649
law 652
subst 650 648 355 651 653
addS 355 1
law 655
subst 647 649 356 654 656
+ 0 54
= 209 658
spec 18 54 248
spec 659 355 660
subst 645 646 356 657 661
mp 613 644 662
mp 553 611 663
mp 480 551 664
mp 374 478 665
= 341 371
= 9 366
+ 367 380
= 130 669
= 265 0
+ 669 0
= 297 672
imp 671 673
imp 670 674
= 310 8
= 273 0
= 311 11
imp 677 678
imp 676 679
all 680
s 111
= 682 8
+ 682 20
= 684 11
imp 200 685
imp 683 686
all 687
all 688
spec 207 9 248
spec 689 341 690
spec 681 366 691
spec 675 371 692
= 130 0
= 288 0
+ 367 364
+ 51 696
+ 354 1
+ 212 698
+ 352 699
+ 51 700
+ 697 701
+ 696 700
= 703 365
+ 212 379
+ 377 1
+ 354 706
+ 353 707
+ 705 708
= 709 380
+ 51 705
+ 51 708
+ 711 712
= 713 390
imp 710 714
imp 376 715
+ 354 399
+ 397 1
+ 377 718
+ 381 719
+ 717 720
= 721 8
+ 51 717
+ 51 720
+ 723 724
= 725 410
imp 722 726
imp 376 727
all 728
+ 377 418
+ 416 1
+ 397 731
+ 401 732
+ 730 733
= 734 8
+ 51 730
+ 51 733
+ 736 737
= 738 230
imp 735 739
imp 415 740
all 741
all 742
+ 397 437
+ 744 96
= 745 8
+ 51 744
+ 747 442
= 748 230
imp 746 749
imp 415 750
all 751
all 752
all 753
spec 458 696 471
spec 754 700 755
spec 743 1 756
spec 729 365 757
spec 716 0 758
mp 376 759 477
+ 364 699
= 761 364
+ 379 707
= 763 379
+ 51 379
+ 55 707
+ 765 766
= 767 485
imp 764 768
imp 555 769
+ 399 719
= 771 8
+ 51 399
+ 55 719
+ 773 774
= 775 497
imp 772 776
imp 555 777
all 778
+ 418 732
= 780 8
+ 51 418
+ 55 732
+ 782 783
= 784 230
imp 781 785
imp 574 786
all 787
all 788
+ 51 437
+ 790 588
= 791 230
imp 514 792
imp 574 793
all 794
all 795
all 796
spec 603 364 604
spec 797 699 798
spec 789 54 799
spec 779 364 800
spec 770 8 801
mp 555 802 610
+ 363 698
= 804 363
+ 378 706
= 806 378
+ 51 706
+ 558 808
= 809 558
imp 807 810
imp 376 811
+ 398 718
= 813 8
+ 51 718
+ 567 815
= 816 410
imp 814 817
imp 376 818
all 819
+ 417 731
= 821 8
+ 51 731
+ 577 823
= 824 230
imp 822 825
imp 415 826
all 827
all 828
+ 587 442
= 830 230
imp 586 831
imp 415 832
all 833
all 834
all 835
spec 458 363 471
spec 836 698 837
spec 829 1 838
spec 820 363 839
spec 812 20 840
mp 376 841 477
+ 51 1
+ 614 843
= 844 614
imp 482 845
imp 376 846
= 481 8
= 844 410
imp 848 849
imp 376 850
all 851
= 844 230
imp 848 853
imp 415 854
all 855
all 856
spec 638 1 639
spec 857 1 858
spec 852 54 859
spec 847 96 860
mp 376 861 477
mp 482 862 550
mp 805 842 863
mp 762 803 864
mp 704 760 865
= 8 701
= 54 697
+ 367 705
= 54 869
+ 869 0
= 288 871
imp 200 872
imp 870 873
= 54 8
= 96 0
= 307 11
imp 876 877
imp 875 878
all 879
= 288 11
imp 200 881
imp 875 882
all 883
all 884
spec 207 54 248
spec 885 8 886
spec 880 697 887
spec 874 701 888
= 54 696
= 54 0
+ 367 0
= 54 892
imp 891 893
spec 217 0 248
spec 216 54 895
spec 894 696 896
= 54 364
= 54 213
imp 891 899
+ 354 0
= 8 901
imp 88 902
all 903
spec 217 8 248
spec 904 54 905
spec 900 364 906
= 54 363
= 54 901
imp 891 909
+ 377 0
= 8 911
imp 88 912
all 913
spec 217 20 248
spec 914 54 915
spec 910 363 916
= 54 54
= 54 911
imp 891 919
+ 397 0
= 8 921
imp 88 922
all 923
spec 217 96 248
spec 924 54 925
spec 920 54 926
refl 54
law 928
mp 918 927 929
mp 908 917 930
mp 898 907 931
mp 890 897 932
mp 868 889 933
+ 367 708
= 0 935
= 935 0
+ 1 8
spec 6 8 248
+ 1 700
+ 1 708
= 941 5
= 708 0
+ 8 1
add0 8
law 945
+ 8 699
+ 20 707
= 948 28
= 707 0
add0 1
law 951
+ 1 698
+ 1 706
= 954 5
= 706 0
= 706 2
spec 52 96 248
refl 698
law 959
subst 957 354 1 958 960
subst 956 375 1 952 961
refl 953
law 963
subst 955 698 1 962 964
+ 0 706
= 707 966
spec 52 20 248
refl 699
law 969
subst 967 212 1 968 970
subst 950 953 375 965 971
subst 950 375 1 952 972
refl 947
law 974
subst 949 699 1 973 975
+ 0 707
= 708 977
spec 56 8 248
refl 700
law 980
subst 978 352 8 979 981
subst 943 947 944 976 982
subst 943 944 8 946 983
refl 940
law 985
subst 942 700 8 984 986
+ 0 708
= 935 988
spec 52 0 248
refl 701
law 991
subst 989 51 1 990 992
subst 937 940 938 987 993
subst 937 938 8 939 994
subst 936 701 8 995 992
mp 867 934 996
subst 695 702 366 866 997
spec 210 8 248
subst 694 295 366 998 999
mp 668 693 1000
+ 54 285
+ 54 241
= 1003 0
+ 353 363
+ 367 1005
+ 51 1006
+ 697 1007
+ 696 1006
= 1009 370
+ 381 378
+ 212 1011
+ 705 1012
= 1013 384
+ 51 1012
+ 711 1015
= 1016 391
imp 1014 1017
imp 376 1018
+ 401 398
+ 354 1020
+ 717 1021
= 1022 8
+ 51 1021
+ 723 1024
= 1025 410
imp 1023 1026
imp 376 1027
all 1028
+ 420 417
+ 377 1030
+ 730 1031
= 1032 8
+ 51 1031
+ 736 1034
= 1035 230
imp 1033 1036
imp 415 1037
all 1038
all 1039
spec 754 1006 755
spec 1040 1 1041
spec 1029 370 1042
spec 1019 0 1043
mp 376 1044 477
+ 364 1005
= 1046 369
+ 379 1011
= 1048 383
+ 51 1011
+ 765 1050
= 1051 486
imp 1049 1052
imp 376 1053
+ 399 1020
= 1055 8
+ 51 1020
+ 773 1057
= 1058 410
imp 1056 1059
imp 376 1060
all 1061
+ 418 1030
= 1063 8
+ 51 1030
+ 782 1065
= 1066 230
imp 1064 1067
imp 415 1068
all 1069
all 1070
+ 790 442
= 1072 230
imp 514 1073
imp 415 1074
all 1075
all 1076
all 1077
spec 458 364 471
spec 1078 1005 1079
spec 1071 1 1080
spec 1062 369 1081
spec 1054 8 1082
mp 376 1083 477
+ 363 363
= 1085 368
+ 378 378
= 1087 382
+ 55 378
+ 558 1089
= 1090 559
imp 1088 1091
imp 555 1092
+ 398 398
= 1094 8
+ 55 398
+ 567 1096
= 1097 497
imp 1095 1098
imp 555 1099
all 1100
+ 417 417
= 1102 8
+ 55 417
+ 577 1104
= 1105 230
imp 1103 1106
imp 574 1107
all 1108
all 1109
spec 595 363 605
spec 1110 54 1111
spec 1101 368 1112
spec 1093 20 1113
mp 555 1114 610
+ 54 54
= 1116 355
+ 614 614
= 1118 615
imp 1117 1119
imp 376 1120
= 1116 8
= 1118 410
imp 1122 1123
imp 376 1124
all 1125
= 1118 230
imp 1122 1127
imp 415 1128
all 1129
all 1130
spec 638 54 639
spec 1131 1 1132
spec 1126 355 1133
spec 1121 96 1134
mp 376 1135 477
= 1116 0
s 481
= 1138 147
refl 1138
law 1140
subst 1139 481 54 550 1141
addS 54 1
law 1143
subst 1137 1138 355 1142 1144
mp 1117 1136 1145
mp 1086 1115 1146
mp 1047 1084 1147
mp 1010 1045 1148
= 285 1007
= 241 0
= 1003 871
imp 1151 1152
imp 870 1153
= 272 0
+ 54 272
= 1156 11
imp 1155 1157
imp 875 1158
all 1159
spec 885 285 886
spec 1160 697 1161
spec 1154 1007 1162
mp 868 1163 933
+ 353 698
+ 367 1165
+ 51 1166
+ 1167 697
+ 1166 696
= 1169 1006
+ 381 706
+ 212 1171
+ 1172 705
= 1173 1012
+ 51 1172
+ 1175 711
= 1176 1015
imp 1174 1177
imp 376 1178
+ 401 718
+ 354 1180
+ 1181 717
= 1182 8
+ 51 1181
+ 1184 723
= 1185 410
imp 1183 1186
imp 376 1187
all 1188
+ 420 731
+ 377 1190
+ 1191 730
= 1192 8
+ 51 1191
+ 1194 736
= 1195 230
imp 1193 1196
imp 415 1197
all 1198
all 1199
* 54 219
+ 435 1
+ 1201 1202
+ 397 1203
+ 1204 96
= 1205 8
+ 51 1204
+ 1207 442
= 1208 230
imp 1206 1209
imp 415 1210
all 1211
all 1212
all 1213
spec 458 1166 471
spec 1214 696 1215
spec 1200 1 1216
spec 1189 1006 1217
spec 1179 0 1218
mp 376 1219 477
+ 1165 364
= 1221 1005
+ 1171 379
= 1223 1011
+ 51 1171
+ 1225 765
= 1226 1050
imp 1224 1227
imp 376 1228
+ 1180 399
= 1230 8
+ 51 1180
+ 1232 773
= 1233 410
imp 1231 1234
imp 376 1235
all 1236
+ 1190 418
= 1238 8
+ 51 1190
+ 1240 782
= 1241 230
imp 1239 1242
imp 415 1243
all 1244
all 1245
+ 1203 96
= 1247 8
+ 51 1203
+ 1249 442
= 1250 230
imp 1248 1251
imp 415 1252
all 1253
all 1254
all 1255
spec 458 1165 471
spec 1256 364 1257
spec 1246 1 1258
spec 1237 1005 1259
spec 1229 8 1260
mp 376 1261 477
+ 698 363
= 1263 363
+ 706 378
= 1265 378
+ 55 706
+ 1267 558
= 1268 1089
imp 1266 1269
imp 482 1270
+ 718 398
= 1272 8
+ 55 718
+ 1274 567
= 1275 497
imp 1273 1276
imp 482 1277
all 1278
+ 731 417
= 1280 8
+ 55 731
+ 1282 577
= 1283 230
imp 1281 1284
imp 502 1285
all 1286
all 1287
+ 1202 96
= 1289 8
+ 55 1202
+ 1291 442
= 1292 230
imp 1290 1293
imp 502 1294
all 1295
all 1296
all 1297
spec 531 698 544
spec 1298 363 1299
spec 1288 54 1300
spec 1279 363 1301
spec 1271 20 1302
mp 482 1303 550
+ 843 614
= 1305 614
imp 555 1306
imp 376 1307
= 554 8
= 1305 410
imp 1309 1310
imp 376 1311
all 1312
= 1305 230
imp 1309 1314
imp 415 1315
all 1316
all 1317
+ 1 96
= 1319 8
+ 843 442
= 1321 230
imp 1320 1322
imp 415 1323
all 1324
all 1325
all 1326
spec 458 1 471
spec 1327 54 1328
spec 1318 1 1329
spec 1313 54 1330
spec 1308 96 1331
mp 376 1332 477
mp 555 1333 610
mp 1264 1304 1334
mp 1222 1262 1335
mp 1170 1220 1336
= 20 1167
+ 367 1172
= 96 1339
+ 1339 0
= 241 1341
imp 891 1342
imp 1340 1343
= 111 8
= 272 11
imp 891 1346
imp 1345 1347
all 1348
= 220 8
+ 220 20
= 1351 11
imp 200 1352
imp 1350 1353
all 1354
all 1355
spec 207 20 248
spec 1356 54 1357
spec 1349 1167 1358
spec 1344 697 1359
= 0 1339
= 1339 0
+ 1 20
spec 6 20 248
+ 1 1166
+ 1 1172
= 1366 5
= 1172 0
+ 1 1165
+ 1 1171
= 1370 5
= 1171 0
+ 20 1
add0 20
law 1374
+ 20 698
+ 96 706
= 1377 97
refl 1376
law 1379
subst 1378 698 1 962 1380
= 1171 966
spec 56 20 248
refl 1165
law 1384
subst 1382 353 20 1383 1385
subst 1372 1376 1373 1381 1386
subst 1372 1373 20 1375 1387
refl 1369
law 1389
subst 1371 1165 20 1388 1390
+ 0 1171
= 1172 1392
spec 52 8 248
refl 1166
law 1395
subst 1393 367 1 1394 1396
subst 1368 1369 1363 1391 1397
subst 1368 1363 20 1364 1398
refl 1365
law 1400
subst 1367 1166 20 1399 1401
+ 0 1172
= 1339 1403
refl 1167
law 1405
subst 1404 51 1 990 1406
subst 1362 1365 1363 1402 1407
subst 1362 1363 20 1364 1408
subst 1361 1167 20 1409 1406
mp 1338 1360 1410
mp 868 1411 933
subst 1151 1168 1007 1337 1412
mp 1150 1164 1413
subst 1004 1008 371 1149 1414
spec 210 285 248
subst 671 1002 371 1415 1416
mp 667 1001 1417
subst 362 372 360 666 1418
refl 342
law 1420
subst 361 342 360 1419 1421
+ 212 368
+ 352 1423
+ 51 1424
+ 1425 1007
+ 1424 1006
= 1427 359
+ 354 382
+ 353 1429
+ 1430 1012
= 1431 388
+ 51 1430
+ 1433 1015
= 1434 393
imp 1432 1435
imp 376 1436
+ 377 402
+ 381 1438
+ 1439 1021
= 1440 8
+ 51 1439
+ 1442 1024
= 1443 410
imp 1441 1444
imp 376 1445
all 1446
+ 397 421
+ 401 1448
+ 1449 1031
= 1450 8
+ 51 1449
+ 1452 1034
= 1453 230
imp 1451 1454
imp 415 1455
all 1456
all 1457
+ 435 355
+ 416 1459
+ 420 1460
+ 1461 96
= 1462 8
+ 51 1461
+ 1464 442
= 1465 230
imp 1463 1466
imp 415 1467
all 1468
all 1469
all 1470
spec 458 1424 471
spec 1471 1006 1472
spec 1458 1 1473
spec 1447 359 1474
spec 1437 0 1475
mp 376 1476 477
+ 1423 1005
= 1478 358
+ 1429 1011
= 1480 387
+ 55 1429
+ 1482 1050
= 1483 488
imp 1481 1484
imp 482 1485
+ 1438 1020
= 1487 8
+ 55 1438
+ 1489 1057
= 1490 497
imp 1488 1491
imp 482 1492
all 1493
+ 1448 1030
= 1495 8
+ 55 1448
+ 1497 1065
= 1498 230
imp 1496 1499
imp 502 1500
all 1501
all 1502
+ 1460 96
= 1504 8
+ 55 1460
+ 1506 442
= 1507 230
imp 1505 1508
imp 502 1509
all 1510
all 1511
all 1512
spec 531 1423 544
spec 1513 1005 1514
spec 1503 54 1515
spec 1494 358 1516
spec 1486 8 1517
mp 482 1518 550
+ 368 363
= 1520 357
+ 382 378
= 1522 386
+ 51 382
+ 1524 1089
= 1525 561
imp 1523 1526
imp 555 1527
+ 402 398
= 1529 8
+ 51 402
+ 1531 1096
= 1532 497
imp 1530 1533
imp 555 1534
all 1535
+ 421 417
= 1537 8
+ 51 421
+ 1539 1104
= 1540 230
imp 1538 1541
imp 574 1542
all 1543
all 1544
+ 1459 96
= 1546 8
+ 51 1459
+ 1548 588
= 1549 230
imp 1547 1550
imp 574 1551
all 1552
all 1553
all 1554
spec 603 368 604
spec 1555 363 1556
spec 1545 54 1557
spec 1536 357 1558
spec 1528 20 1559
mp 555 1560 610
= 646 356
+ 615 614
= 1563 617
imp 1562 1564
imp 376 1565
= 646 8
= 1563 410
imp 1567 1568
imp 376 1569
all 1570
= 1563 230
imp 1567 1572
imp 415 1573
all 1574
all 1575
+ 355 96
= 1577 8
+ 615 442
= 1579 230
imp 1578 1580
imp 415 1581
all 1582
all 1583
all 1584
spec 458 355 471
spec 1585 54 1586
spec 1576 1 1587
spec 1571 356 1588
spec 1566 96 1589
mp 376 1590 477
mp 1562 1591 657
mp 1521 1561 1592
mp 1479 1519 1593
mp 1428 1477 1594
= 288 1007
= 343 1425
+ 367 1430
= 289 1598
= 307 0
+ 1598 0
= 350 1601
imp 1600 1602
imp 1599 1603
= 308 8
= 327 0
+ 308 327
= 1607 11
imp 1606 1608
imp 1605 1609
all 1610
= 328 8
+ 328 20
= 1613 11
imp 200 1614
imp 1612 1615
all 1616
all 1617
spec 207 343 248
spec 1618 288 1619
spec 1611 1425 1620
spec 1604 1007 1621
= 289 0
+ 54 295
+ 54 288
= 1625 0
+ 697 366
+ 696 365
= 1628 1424
+ 705 380
= 1630 1430
+ 711 390
= 1632 1433
imp 1631 1633
imp 376 1634
+ 717 400
= 1636 8
+ 723 407
= 1638 410
imp 1637 1639
imp 376 1640
all 1641
+ 730 419
= 1643 8
+ 736 426
= 1645 230
imp 1644 1646
imp 415 1647
all 1648
all 1649
spec 754 365 755
spec 1650 1 1651
spec 1642 1424 1652
spec 1635 0 1653
mp 376 1654 477
+ 364 364
= 1656 1423
+ 379 379
= 1658 1429
+ 765 485
= 1660 1482
imp 1659 1661
imp 555 1662
+ 399 399
= 1664 8
+ 773 494
= 1666 497
imp 1665 1667
imp 555 1668
all 1669
+ 418 418
= 1671 8
+ 782 505
= 1673 230
imp 1672 1674
imp 574 1675
all 1676
all 1677
spec 797 364 798
spec 1678 54 1679
spec 1670 1423 1680
spec 1663 8 1681
mp 555 1682 610
+ 558 558
= 1684 1524
imp 1088 1685
imp 376 1686
+ 567 567
= 1688 410
imp 1095 1689
imp 376 1690
all 1691
+ 577 577
= 1693 230
imp 1103 1694
imp 415 1695
all 1696
all 1697
spec 836 363 837
spec 1698 1 1699
spec 1692 368 1700
spec 1687 20 1701
mp 376 1702 477
mp 1086 1703 1146
mp 1657 1683 1704
mp 1629 1655 1705
= 295 366
= 1625 871
imp 695 1708
imp 870 1709
+ 54 307
= 1711 11
imp 1600 1712
imp 875 1713
all 1714
spec 885 295 886
spec 1715 697 1716
spec 1710 366 1717
mp 868 1718 933
mp 1707 1719 998
subst 1626 1627 1425 1706 1720
spec 210 295 248
subst 1623 1624 1425 1721 1722
mp 1597 1622 1723
+ 697 1167
+ 696 1166
= 1726 1006
+ 705 1172
= 1728 1012
+ 711 1175
= 1730 1015
imp 1729 1731
imp 376 1732
+ 717 1181
= 1734 8
+ 723 1184
= 1736 410
imp 1735 1737
imp 376 1738
all 1739
+ 730 1191
= 1741 8
+ 736 1194
= 1743 230
imp 1742 1744
imp 415 1745
all 1746
all 1747
spec 754 1166 755
spec 1748 1 1749
spec 1740 1006 1750
spec 1733 0 1751
mp 376 1752 477
+ 364 1165
= 1754 1005
+ 379 1171
= 1756 1011
+ 765 1225
= 1758 1050
imp 1757 1759
imp 376 1760
+ 399 1180
= 1762 8
+ 773 1232
= 1764 410
imp 1763 1765
imp 376 1766
all 1767
+ 418 1190
= 1769 8
+ 782 1240
= 1771 230
imp 1770 1772
imp 415 1773
all 1774
all 1775
spec 1078 1165 1079
spec 1776 1 1777
spec 1768 1005 1778
spec 1761 8 1779
mp 376 1780 477
+ 558 1267
= 1782 1089
imp 807 1783
imp 555 1784
+ 567 1274
= 1786 497
imp 814 1787
imp 555 1788
all 1789
+ 577 1282
= 1791 230
imp 822 1792
imp 574 1793
all 1794
all 1795
spec 595 698 605
spec 1796 54 1797
spec 1790 363 1798
spec 1785 20 1799
mp 555 1800 610
mp 805 1801 863
mp 1755 1781 1802
mp 1727 1753 1803
= 307 871
imp 876 1805
imp 870 1806
= 111 0
= 327 11
imp 1808 1809
imp 875 1810
all 1811
spec 885 20 886
spec 1812 697 1813
spec 1807 1167 1814
mp 868 1815 933
mp 1338 1816 1410
subst 1600 1725 1007 1804 1817
mp 1596 1724 1818
subst 351 1426 360 1595 1819
subst 351 360 342 1422 1820
mp 348 349 1821
intro 1822
mp 306 346 1823
+ 310 0
= 1825 54
imp 1826 83
all 1827
imp 1828 83
= 316 295
imp 1830 83
all 1831
imp 1832 83
imp 278 1833
imp 1829 1834
+ 682 0
= 1836 54
imp 1837 83
all 1838
imp 1839 83
+ 684 0
= 1841 295
imp 1842 83
all 1843
imp 1844 83
imp 92 1845
imp 1840 1846
all 1847
s 220
+ 1849 0
= 1850 96
imp 1851 83
all 1852
imp 1853 83
+ 1849 20
+ 1855 0
= 1856 119
imp 1857 83
all 1858
imp 1859 83
imp 92 1860
imp 1854 1861
all 1862
all 1863
spec 128 9 248
spec 1864 54 1865
spec 1848 341 1866
spec 1835 8 1867
mp 264 1868 248
mp 270 1869 248
mp 302 1824 1870
mp 294 296 1871
intro 1872
mp 271 287 1873
intro 1874
imp 253 83
all 1876
imp 1877 83
imp 1878 83
= 10 54
imp 1880 83
all 1881
imp 1882 83
imp 1879 1883
spec 193 54 248
spec 1884 8 1885
mp 260 1886 248
mp 264 1875 1887
mp 245 248 1888
intro 1889
+ 96 295
+ 1891 20
s 1892
+ 1893 0
= 1894 1892
imp 1895 83
all 1896
imp 1897 83
+ 20 209
+ 1899 8
spec 143 1900 248
+ 8 20
+ 1902 265
+ 1903 0
= 1904 1892
imp 1905 83
all 1906
imp 1907 83
= 1894 1903
imp 1909 83
all 1910
imp 1911 83
+ 111 288
+ 1913 96
s 1914
+ 1915 0
+ 20 96
+ 1917 273
= 1916 1918
imp 1919 83
all 1920
imp 1921 83
+ 1918 0
= 1923 8
imp 1924 83
all 1925
imp 1926 83
= 1916 8
imp 1928 83
all 1929
imp 1930 83
imp 1927 1931
imp 1922 1932
+ 220 307
+ 1934 111
s 1935
+ 1936 0
= 1937 20
imp 1938 83
all 1939
imp 1940 83
= 1937 8
imp 1942 83
all 1943
imp 1944 83
imp 92 1945
imp 1941 1946
all 1947
+ 16 341
s 1900
spec 109 1950 248
spec 1948 1949 1951
spec 1933 1900 1952
+ 1950 1
= 1954 1949
spec 1910 1 248
+ 1893 1
= 1957 0
+ 352 369
+ 55 1959
= 0 1903
= 1903 0
+ 55 700
+ 1963 371
+ 700 370
= 1965 1959
+ 708 384
+ 353 383
= 1967 1968
+ 55 708
+ 1970 391
+ 55 1968
= 1971 1972
imp 1969 1973
imp 482 1974
+ 720 404
= 1976 8
+ 55 720
+ 1978 408
= 1979 497
imp 1977 1980
imp 482 1981
all 1982
+ 733 423
= 1984 8
+ 55 733
+ 1986 427
= 1987 230
imp 1985 1988
imp 502 1989
all 1990
all 1991
+ 416 1202
+ 420 1993
+ 1994 96
= 1995 8
+ 55 1994
+ 1997 442
= 1998 230
imp 1996 1999
imp 502 2000
all 2001
all 2002
all 2003
spec 531 700 544
spec 2004 370 2005
spec 1992 54 2006
spec 1983 1959 2007
spec 1975 0 2008
mp 482 2009 550
+ 699 369
= 2011 369
+ 707 383
= 2013 383
+ 766 486
+ 55 383
= 2015 2016
imp 2014 2017
imp 482 2018
+ 719 403
= 2020 8
+ 774 495
= 2022 497
imp 2021 2023
imp 482 2024
all 2025
+ 732 422
= 2027 8
+ 783 506
= 2029 230
imp 2028 2030
imp 502 2031
all 2032
all 2033
+ 1993 96
= 2035 8
+ 55 1993
+ 2037 442
= 2038 230
imp 2036 2039
imp 502 2040
all 2041
all 2042
all 2043
spec 531 699 544
spec 2044 369 2045
spec 2034 54 2046
spec 2026 369 2047
spec 2019 8 2048
mp 482 2049 550
+ 698 368
= 2051 368
+ 706 382
= 2053 382
+ 808 559
= 2055 559
imp 2054 2056
imp 555 2057
+ 718 402
= 2059 8
+ 815 568
= 2061 497
imp 2060 2062
imp 555 2063
all 2064
+ 731 421
= 2066 8
+ 823 578
= 2068 230
imp 2067 2069
imp 574 2070
all 2071
all 2072
+ 51 1202
+ 2074 588
= 2075 230
imp 1290 2076
imp 574 2077
all 2078
all 2079
all 2080
spec 603 698 604
spec 2081 368 2082
spec 2073 54 2083
spec 2065 368 2084
spec 2058 20 2085
mp 555 2086 610
+ 1 355
= 2088 355
+ 843 615
= 2090 615
imp 2089 2091
imp 376 2092
= 2088 8
= 2090 410
imp 2094 2095
imp 376 2096
all 2097
= 2090 230
imp 2094 2099
imp 415 2100
all 2101
all 2102
spec 1327 355 1328
spec 2103 1 2104
spec 2098 355 2105
spec 2093 96 2106
mp 376 2107 477
spec 6 355 248
mp 2089 2108 2109
mp 2052 2087 2110
mp 2012 2050 2111
mp 1966 2010 2112
= 16 1963
+ 352 708
= 1902 2115
+ 2115 0
= 1903 2117
imp 671 2118
imp 2116 2119
= 1917 8
= 1918 11
imp 677 2122
imp 2121 2123
all 2124
+ 96 111
= 2126 8
+ 2126 20
= 2128 11
imp 200 2129
imp 2127 2130
all 2131
all 2132
spec 207 16 248
spec 2133 341 2134
spec 2125 1963 2135
spec 2120 371 2136
= 1902 0
+ 367 699
+ 55 2139
+ 2140 701
+ 2139 700
= 2142 700
+ 212 707
+ 2144 708
= 2145 708
+ 55 2144
+ 2147 712
= 2148 1970
imp 2146 2149
imp 482 2150
+ 354 719
+ 2152 720
= 2153 8
+ 55 2152
+ 2155 724
= 2156 497
imp 2154 2157
imp 482 2158
all 2159
+ 377 732
+ 2161 733
= 2162 8
+ 55 2161
+ 2164 737
= 2165 230
imp 2163 2166
imp 502 2167
all 2168
all 2169
+ 397 1993
+ 2171 96
= 2172 8
+ 55 2171
+ 2174 442
= 2175 230
imp 2173 2176
imp 502 2177
all 2178
all 2179
all 2180
spec 531 2139 544
spec 2181 700 2182
spec 2170 54 2183
spec 2160 700 2184
spec 2151 0 2185
mp 482 2186 550
+ 699 699
= 2188 699
+ 707 707
= 2190 707
+ 51 707
+ 2192 766
= 2193 766
imp 2191 2194
imp 555 2195
+ 719 719
= 2197 8
+ 51 719
+ 2199 774
= 2200 497
imp 2198 2201
imp 555 2202
all 2203
+ 732 732
= 2205 8
+ 51 732
+ 2207 783
= 2208 230
imp 2206 2209
imp 574 2210
all 2211
all 2212
+ 51 1993
+ 2214 588
= 2215 230
imp 2036 2216
imp 574 2217
all 2218
all 2219
all 2220
spec 603 699 604
spec 2221 699 2222
spec 2213 54 2223
spec 2204 699 2224
spec 2196 8 2225
mp 555 2226 610
+ 698 698
= 2228 698
+ 706 706
= 2230 706
+ 808 808
= 2232 808
imp 2231 2233
imp 376 2234
+ 718 718
= 2236 8
+ 815 815
= 2238 410
imp 2237 2239
imp 376 2240
all 2241
+ 731 731
= 2243 8
+ 823 823
= 2245 230
imp 2244 2246
imp 415 2247
all 2248
all 2249
+ 2074 442
= 2251 230
imp 1290 2252
imp 415 2253
all 2254
all 2255
all 2256
spec 458 698 471
spec 2257 698 2258
spec 2250 1 2259
spec 2242 698 2260
spec 2235 20 2261
mp 376 2262 477
+ 843 843
= 2264 843
imp 376 2265
imp 376 2266
= 375 8
= 2264 410
imp 2268 2269
imp 376 2270
all 2271
= 2264 230
imp 2268 2273
imp 415 2274
all 2275
all 2276
spec 1327 1 1328
spec 2277 1 2278
spec 2272 1 2279
spec 2267 96 2280
mp 376 2281 477
mp 376 2282 477
mp 2229 2263 2283
mp 2189 2227 2284
mp 2143 2187 2285
= 0 2140
+ 352 2144
= 8 2288
+ 2288 0
= 1902 2290
imp 200 2291
imp 2289 2292
= 1917 11
imp 876 2294
imp 40 2295
all 2296
spec 207 0 248
spec 206 8 2298
spec 2297 2140 2299
spec 2293 701 2300
= 0 2288
= 2288 0
add0 0
law 2304
+ 0 2139
+ 8 2144
= 2307 11
= 2144 0
+ 1 699
+ 1 707
= 2311 5
refl 2310
law 2313
subst 2312 699 1 973 2314
= 2144 977
refl 2139
law 2317
subst 2316 367 1 1394 2318
subst 2309 2310 375 2315 2319
subst 2309 375 1 952 2320
refl 2306
law 2322
subst 2308 2139 1 2321 2323
+ 0 2144
= 2288 2325
spec 56 0 248
refl 2140
law 2328
subst 2326 55 0 2327 2329
subst 2303 2306 2 2324 2330
subst 2303 2 0 2305 2331
subst 2302 2140 0 2332 2329
mp 2287 2301 2333
mp 867 2334 996
subst 2138 2141 1963 2286 2335
mp 2114 2137 2336
mp 667 2337 1417
subst 1962 1964 1960 2113 2338
refl 1949
law 2340
subst 1961 1949 1960 2339 2341
+ 51 2139
+ 1960 2343
+ 1959 2139
= 2345 1959
+ 1968 2144
= 2347 1968
+ 51 2144
+ 1972 2349
= 2350 1972
imp 2348 2351
imp 482 2352
+ 381 403
+ 2354 2152
= 2355 8
+ 55 2354
+ 51 2152
+ 2357 2358
= 2359 497
imp 2356 2360
imp 482 2361
all 2362
+ 401 422
+ 2364 2161
= 2365 8
+ 55 2364
+ 51 2161
+ 2367 2368
= 2369 230
imp 2366 2370
imp 502 2371
all 2372
all 2373
+ 1201 1459
+ 420 2375
+ 2376 96
= 2377 8
+ 55 2376
+ 2379 442
= 2380 230
imp 2378 2381
imp 502 2382
all 2383
all 2384
all 2385
spec 531 1959 544
spec 2386 2139 2387
spec 2374 54 2388
spec 2363 1959 2389
spec 2353 0 2390
mp 482 2391 550
+ 369 699
= 2393 369
+ 383 707
= 2395 383
+ 2016 2192
= 2397 2016
imp 2396 2398
imp 482 2399
+ 403 719
= 2401 8
+ 55 403
+ 2403 2199
= 2404 497
imp 2402 2405
imp 482 2406
all 2407
+ 422 732
= 2409 8
+ 55 422
+ 2411 2207
= 2412 230
imp 2410 2413
imp 502 2414
all 2415
all 2416
+ 2375 96
= 2418 8
+ 55 2375
+ 2420 442
= 2421 230
imp 2419 2422
imp 502 2423
all 2424
all 2425
all 2426
spec 531 369 544
spec 2427 699 2428
spec 2417 54 2429
spec 2408 369 2430
spec 2400 8 2431
mp 482 2432 550
+ 368 698
= 2434 368
+ 382 706
= 2436 382
+ 559 808
= 2438 559
imp 2437 2439
imp 482 2440
+ 402 718
= 2442 8
+ 568 815
= 2444 497
imp 2443 2445
imp 482 2446
all 2447
+ 421 731
= 2449 8
+ 578 823
= 2451 230
imp 2450 2452
imp 502 2453
all 2454
all 2455
+ 55 1459
+ 2457 442
= 2458 230
imp 1547 2459
imp 502 2460
all 2461
all 2462
all 2463
spec 531 368 544
spec 2464 698 2465
spec 2456 54 2466
spec 2448 368 2467
spec 2441 20 2468
mp 482 2469 550
= 648 355
+ 615 843
= 2472 615
imp 2471 2473
imp 376 2474
= 648 8
= 2472 410
imp 2476 2477
imp 376 2478
all 2479
= 2472 230
imp 2476 2481
imp 415 2482
all 2483
all 2484
spec 1585 1 1586
spec 2485 1 2486
spec 2480 355 2487
spec 2475 96 2488
mp 376 2489 477
mp 2471 2490 651
mp 2435 2470 2491
mp 2394 2433 2492
mp 2346 2392 2493
= 1 2343
= 1950 1960
+ 352 1968
= 1893 2497
= 1 0
+ 2497 0
= 1957 2500
imp 2499 2501
imp 2498 2502
= 1915 8
+ 1915 1
= 2505 11
imp 2499 2506
imp 2504 2507
all 2508
= 1936 8
+ 1936 20
= 2511 11
imp 200 2512
imp 2510 2513
all 2514
all 2515
spec 207 1950 248
spec 2516 1 2517
spec 2509 1960 2518
spec 2503 2343 2519
= 1893 0
+ 54 1900
+ 54 1892
= 2523 0
+ 352 1005
+ 55 2525
+ 697 2526
+ 696 2525
= 2528 1959
+ 353 1011
+ 705 2530
= 2531 1968
+ 55 2530
+ 711 2533
= 2534 1972
imp 2532 2535
imp 555 2536
+ 381 1020
+ 717 2538
= 2539 8
+ 55 2538
+ 723 2541
= 2542 497
imp 2540 2543
imp 555 2544
all 2545
+ 401 1030
+ 730 2547
= 2548 8
+ 55 2547
+ 736 2550
= 2551 230
imp 2549 2552
imp 574 2553
all 2554
all 2555
+ 747 588
= 2557 230
imp 746 2558
imp 574 2559
all 2560
all 2561
all 2562
spec 603 696 604
spec 2563 2525 2564
spec 2556 54 2565
spec 2546 1959 2566
spec 2537 0 2567
mp 555 2568 610
+ 55 1011
+ 765 2570
= 2571 2016
imp 1049 2572
imp 555 2573
+ 55 1020
+ 773 2575
= 2576 497
imp 1056 2577
imp 555 2578
all 2579
+ 55 1030
+ 782 2581
= 2582 230
imp 1064 2583
imp 574 2584
all 2585
all 2586
spec 797 1005 798
spec 2587 54 2588
spec 2580 369 2589
spec 2574 8 2590
mp 555 2591 610
mp 1047 2592 1147
mp 2529 2569 2593
= 1900 2526
= 1892 0
= 2523 871
imp 2596 2597
imp 870 2598
= 1914 0
+ 54 1914
= 2601 11
imp 2600 2602
imp 875 2603
all 2604
spec 885 1900 886
spec 2605 697 2606
spec 2599 2526 2607
mp 868 2608 933
+ 55 1006
+ 2610 701
+ 1006 700
= 2612 2525
+ 1012 708
= 2614 2530
+ 55 1012
+ 2616 712
= 2617 2533
imp 2615 2618
imp 482 2619
+ 1021 720
= 2621 8
+ 55 1021
+ 2623 724
= 2624 497
imp 2622 2625
imp 482 2626
all 2627
+ 1031 733
= 2629 8
+ 55 1031
+ 2631 737
= 2632 230
imp 2630 2633
imp 502 2634
all 2635
all 2636
+ 1201 436
+ 397 2638
+ 2639 96
= 2640 8
+ 55 2639
+ 2642 442
= 2643 230
imp 2641 2644
imp 502 2645
all 2646
all 2647
all 2648
spec 531 1006 544
spec 2649 700 2650
spec 2637 54 2651
spec 2628 2525 2652
spec 2620 0 2653
mp 482 2654 550
+ 1005 699
= 2656 1005
+ 1011 707
= 2658 1011
+ 1050 766
= 2660 2570
imp 2659 2661
imp 555 2662
+ 1020 719
= 2664 8
+ 1057 774
= 2666 497
imp 2665 2667
imp 555 2668
all 2669
+ 1030 732
= 2671 8
+ 1065 783
= 2673 230
imp 2672 2674
imp 574 2675
all 2676
all 2677
+ 2638 96
= 2679 8
+ 51 2638
+ 2681 588
= 2682 230
imp 2680 2683
imp 574 2684
all 2685
all 2686
all 2687
spec 603 1005 604
spec 2688 699 2689
spec 2678 54 2690
spec 2670 1005 2691
spec 2663 8 2692
mp 555 2693 610
+ 1089 808
= 2695 1089
imp 807 2696
imp 482 2697
+ 1096 815
= 2699 497
imp 814 2700
imp 482 2701
all 2702
+ 1104 823
= 2704 230
imp 822 2705
imp 502 2706
all 2707
all 2708
+ 55 436
+ 2710 442
= 2711 230
imp 586 2712
imp 502 2713
all 2714
all 2715
all 2716
spec 531 363 544
spec 2717 698 2718
spec 2709 54 2719
spec 2703 363 2720
spec 2698 20 2721
mp 482 2722 550
mp 805 2723 863
mp 2657 2694 2724
mp 2613 2655 2725
= 1899 2610
+ 352 1012
= 1891 2728
+ 2728 0
= 1892 2730
imp 200 2731
imp 2729 2732
= 1913 8
= 1914 11
imp 876 2735
imp 2734 2736
all 2737
= 1934 8
+ 1934 20
= 2740 11
imp 200 2741
imp 2739 2742
all 2743
all 2744
spec 207 1899 248
spec 2745 8 2746
spec 2738 2610 2747
spec 2733 701 2748
= 1891 0
+ 55 696
+ 1167 2751
+ 55 705
+ 1175 2753
= 2754 2616
imp 1174 2755
imp 555 2756
+ 55 717
+ 1184 2758
= 2759 497
imp 1183 2760
imp 555 2761
all 2762
+ 55 730
+ 1194 2764
= 2765 230
imp 1193 2766
imp 574 2767
all 2768
all 2769
+ 1207 588
= 2771 230
imp 1206 2772
imp 574 2773
all 2774
all 2775
all 2776
spec 603 1166 604
spec 2777 696 2778
spec 2770 54 2779
spec 2763 1006 2780
spec 2757 0 2781
mp 555 2782 610
mp 1170 2783 1336
= 209 2751
= 295 0
= 1891 1341
imp 2786 2787
imp 1340 2788
= 1913 11
imp 695 2790
imp 1345 2791
all 2792
spec 1356 209 1357
spec 2793 1167 2794
spec 2789 2751 2795
mp 1338 2796 1410
+ 697 2140
+ 696 2139
= 2799 696
+ 705 2144
= 2801 705
+ 711 2147
= 2803 2753
imp 2802 2804
imp 555 2805
+ 717 2152
= 2807 8
+ 723 2155
= 2809 497
imp 2808 2810
imp 555 2811
all 2812
+ 730 2161
= 2814 8
+ 736 2164
= 2816 230
imp 2815 2817
imp 574 2818
all 2819
all 2820
spec 2563 2139 2564
spec 2821 54 2822
spec 2813 696 2823
spec 2806 0 2824
mp 555 2825 610
+ 765 2192
= 2827 765
imp 764 2828
imp 376 2829
+ 773 2199
= 2831 410
imp 772 2832
imp 376 2833
all 2834
+ 782 2207
= 2836 230
imp 781 2837
imp 415 2838
all 2839
all 2840
spec 1078 699 1079
spec 2841 1 2842
spec 2835 364 2843
spec 2830 8 2844
mp 376 2845 477
mp 762 2846 864
mp 2800 2826 2847
= 295 871
imp 88 2849
imp 870 2850
spec 885 0 886
spec 884 697 2852
spec 2851 2140 2853
mp 868 2854 933
mp 2287 2855 2333
subst 2786 2798 2751 2848 2856
mp 2785 2797 2857
subst 2750 2752 2610 2784 2858
mp 2727 2749 2859
mp 867 2860 996
subst 2596 2611 2526 2726 2861
mp 2595 2609 2862
subst 2524 2527 1960 2594 2863
spec 210 1900 248
subst 2521 2522 1960 2864 2865
mp 2496 2520 2866
= 1 2139
= 1 892
imp 2499 2869
spec 216 1 895
spec 2870 2139 2871
= 1 699
= 1 213
imp 2499 2874
spec 904 1 905
spec 2875 699 2876
= 1 698
= 1 901
imp 2499 2879
spec 914 1 915
spec 2880 698 2881
= 1 1
= 1 911
imp 2499 2884
spec 924 1 925
spec 2885 1 2886
refl 1
law 2888
mp 2883 2887 2889
mp 2878 2882 2890
mp 2873 2877 2891
mp 2868 2872 2892
mp 2495 2867 2893
subst 1958 2344 1960 2494 2894
subst 1958 1960 1949 2342 2895
mp 1955 1956 2896
intro 2897
mp 1912 1953 2898
+ 1902 0
= 2900 1891
imp 2901 83
all 2902
imp 2903 83
+ 1917 0
= 2905 1913
imp 2906 83
all 2907
imp 2908 83
+ 1913 8
= 1923 2910
imp 2911 83
all 2912
imp 2913 83
imp 278 2914
imp 2909 2915
+ 2126 0
= 2917 1934
imp 2918 83
all 2919
imp 2920 83
+ 2128 0
+ 1934 8
= 2922 2923
imp 2924 83
all 2925
imp 2926 83
imp 92 2927
imp 2921 2928
all 2929
+ 111 220
+ 2931 0
= 2932 96
imp 2933 83
all 2934
imp 2935 83
+ 2931 20
+ 2937 0
= 2938 119
imp 2939 83
all 2940
imp 2941 83
imp 92 2942
imp 2936 2943
all 2944
all 2945
spec 128 16 248
spec 2946 1899 2947
spec 2930 341 2948
spec 2916 8 2949
= 28 295
imp 2951 83
all 2952
imp 2953 83
= 28 111
imp 2955 83
all 2956
imp 2957 83
+ 111 8
= 2905 2959
imp 2960 83
all 2961
imp 2962 83
imp 105 2963
imp 2958 2964
= 97 220
imp 2966 83
all 2967
imp 2968 83
+ 201 0
+ 220 8
= 2970 2971
imp 2972 83
all 2973
imp 2974 83
imp 92 2975
imp 2969 2976
all 2977
spec 128 0 248
spec 127 20 2979
spec 2978 8 2980
spec 2965 209 2981
mp 183 2982 248
= 8 209
imp 200 105
spec 94 8 248
spec 2985 209 2986
= 0 295
refl 209
law 2989
subst 2988 209 8 248 2990
mp 2984 2987 2991
mp 2954 2983 2992
mp 2904 2950 2993
mp 270 2994 248
mp 1908 2899 2995
mp 1898 1901 2996
intro 2997
mp 271 287 2998
intro 2999
imp 264 83
= 1825 8
imp 3002 83
all 3003
imp 3004 83
imp 3005 83
imp 3006 183
spec 197 8 248
spec 3007 54 3008
+ 341 0
= 3010 285
imp 3011 83
all 3012
imp 3013 83
+ 8 54
spec 143 3015 248
+ 54 130
+ 3017 0
= 3018 285
imp 3019 83
all 3020
imp 3021 83
= 3010 3017
imp 3023 83
all 3024
imp 3025 83
+ 54 310
= 266 3027
imp 3028 83
all 3029
imp 3030 83
+ 3027 0
= 3032 8
imp 3033 83
all 3034
imp 3035 83
= 266 8
imp 3037 83
all 3038
imp 3039 83
imp 3036 3040
imp 3031 3041
= 274 20
imp 3043 83
all 3044
imp 3045 83
imp 92 278
imp 3046 3047
all 3048
+ 54 9
s 3015
spec 109 3051 248
spec 3049 3050 3052
spec 3042 3015 3053
+ 3051 1
= 3055 3050
spec 3024 1 248
+ 341 1
= 3058 0
= 0 3017
= 3017 0
= 3017 871
imp 694 3062
imp 870 3063
= 310 0
= 3027 11
imp 3065 3066
imp 875 3067
all 3068
spec 885 9 886
spec 3069 697 3070
spec 3064 366 3071
mp 868 3072 933
mp 668 3073 1000
subst 3061 1627 1425 1706 3074
refl 3050
law 3076
subst 3060 3050 1425 3075 3077
+ 1425 2343
+ 1424 2139
= 3080 1424
+ 1430 2144
= 3082 1430
+ 1433 2349
= 3084 1433
imp 3083 3085
imp 376 3086
+ 1439 2152
= 3088 8
+ 1442 2358
= 3090 410
imp 3089 3091
imp 376 3092
all 3093
+ 1449 2161
= 3095 8
+ 1452 2368
= 3097 230
imp 3096 3098
imp 415 3099
all 3100
all 3101
spec 1471 2139 1472
spec 3102 1 3103
spec 3094 1424 3104
spec 3087 0 3105
mp 376 3106 477
+ 1423 699
= 3108 1423
+ 1429 707
= 3110 1429
+ 1482 2192
= 3112 1482
imp 3111 3113
imp 482 3114
+ 1438 719
= 3116 8
+ 1489 2199
= 3118 497
imp 3117 3119
imp 482 3120
all 3121
+ 1448 732
= 3123 8
+ 1497 2207
= 3125 230
imp 3124 3126
imp 502 3127
all 3128
all 3129
spec 1513 699 1514
spec 3130 54 3131
spec 3122 1423 3132
spec 3115 8 3133
mp 482 3134 550
+ 1524 808
= 3136 1524
imp 2437 3137
imp 376 3138
+ 1531 815
= 3140 410
imp 2443 3141
imp 376 3142
all 3143
+ 1539 823
= 3145 230
imp 2450 3146
imp 415 3147
all 3148
all 3149
+ 1548 442
= 3151 230
imp 1547 3152
imp 415 3153
all 3154
all 3155
all 3156
spec 458 368 471
spec 3157 698 3158
spec 3150 1 3159
spec 3144 368 3160
spec 3139 20 3161
mp 376 3162 477
mp 2435 3163 2491
mp 3109 3135 3164
mp 3081 3107 3165
= 3051 1425
= 341 1598
= 3058 1601
imp 2499 3169
imp 3168 3170
= 265 8
+ 265 1
= 3173 11
imp 2499 3174
imp 3172 3175
all 3176
= 273 8
+ 273 20
= 3179 11
imp 200 3180
imp 3178 3181
all 3182
all 3183
spec 207 3051 248
spec 3184 1 3185
spec 3177 1425 3186
spec 3171 2343 3187
= 341 0
+ 54 3015
= 1002 0
= 3015 366
= 285 0
= 1002 871
imp 3193 3194
imp 870 3195
= 1003 11
imp 1151 3197
imp 875 3198
all 3199
spec 885 3015 886
spec 3200 697 3201
spec 3196 366 3202
mp 868 3203 933
+ 701 697
+ 700 696
= 3206 365
+ 708 705
= 3208 380
+ 712 711
= 3210 390
imp 3209 3211
imp 376 3212
+ 720 717
= 3214 8
+ 724 723
= 3216 410
imp 3215 3217
imp 376 3218
all 3219
+ 733 730
= 3221 8
+ 737 736
= 3223 230
imp 3222 3224
imp 415 3225
all 3226
all 3227
+ 51 1994
+ 3229 442
= 3230 230
imp 1996 3231
imp 415 3232
all 3233
all 3234
all 3235
spec 458 700 471
spec 3236 696 3237
spec 3228 1 3238
spec 3220 365 3239
spec 3213 0 3240
mp 376 3241 477
+ 699 364
= 3243 364
+ 707 379
= 3245 379
+ 766 765
= 3247 485
imp 3246 3248
imp 482 3249
+ 719 399
= 3251 8
+ 774 773
= 3253 497
imp 3252 3254
imp 482 3255
all 3256
+ 732 418
= 3258 8
+ 783 782
= 3260 230
imp 3259 3261
imp 502 3262
all 3263
all 3264
spec 2044 364 2045
spec 3265 54 3266
spec 3257 364 3267
spec 3250 8 3268
mp 482 3269 550
+ 808 558
= 3271 558
imp 1266 3272
imp 376 3273
+ 815 567
= 3275 410
imp 1273 3276
imp 376 3277
all 3278
+ 823 577
= 3280 230
imp 1281 3281
imp 415 3282
all 3283
all 3284
spec 2257 363 2258
spec 3285 1 3286
spec 3279 363 3287
spec 3274 20 3288
mp 376 3289 477
mp 1264 3290 1334
mp 3244 3270 3291
mp 3207 3242 3292
= 20 935
+ 935 0
= 285 3295
imp 891 3296
imp 3294 3297
= 241 11
imp 891 3299
imp 199 3300
all 3301
= 117 11
imp 200 3303
imp 1345 3304
all 3305
all 3306
spec 207 8 248
spec 3307 54 3308
spec 3302 701 3309
spec 3298 697 3310
mp 867 3311 996
mp 868 3312 933
subst 3193 3205 366 3293 3313
mp 3192 3204 3314
subst 3191 1627 1425 1706 3315
spec 210 3015 248
subst 3189 3190 1425 3316 3317
mp 3167 3188 3318
mp 2495 3319 2893
subst 3059 3079 1425 3166 3320
subst 3059 1425 3050 3078 3321
mp 3056 3057 3322
intro 3323
mp 3026 3054 3324
= 209 96
imp 3326 83
all 3327
imp 3328 83
= 3032 119
imp 3330 83
all 3331
imp 3332 83
imp 3005 3333
imp 3329 3334
= 209 111
imp 3336 83
all 3337
imp 3338 83
+ 288 0
= 3340 2959
imp 3341 83
all 3342
imp 3343 83
imp 92 3344
imp 3339 3345
all 3346
= 3340 119
imp 3348 83
all 3349
imp 3350 83
imp 92 3351
imp 3329 3352
all 3353
all 3354
spec 128 54 248
spec 3355 8 3356
spec 3347 9 3357
spec 3335 54 3358
mp 252 3359 248
mp 264 3360 248
mp 3022 3325 3361
mp 3014 3016 3362
intro 3363
mp 3001 3009 3364
mp 252 248 3365
mp 253 3000 3366
mp 245 248 3367
intro 3368
mp 260 1890 3369
intro 3370
dne 3371
intro 3372
imp 259 83
imp 254 3374
mp 259 248 248
intro 3376
intro 3377
mp 3375 248 3378
intro 3379
dne 3380
mp 259 3373 3381
intro 3382
mp 254 248 248
intro 3384
intro 3385
mp 3375 248 3386
intro 3387
dne 3388
mp 254 3383 3389
intro 3390
mp 247 248 3391
= 1836 8
imp 3393 83
all 3394
imp 3395 83
imp 3396 83
= 11 111
imp 3398 83
all 3399
imp 3400 83
imp 3397 3401
spec 197 20 248
spec 3402 0 3403
+ 285 8
s 3405
+ 3406 0
= 3407 3405
imp 3408 83
all 3409
imp 3410 83
+ 3015 0
spec 143 3412 248
+ 8 130
+ 3414 310
+ 3415 0
= 3416 3405
imp 3417 83
all 3418
imp 3419 83
= 3407 3415
imp 3421 83
all 3422
imp 3423 83
+ 241 20
s 3425
+ 3426 0
+ 20 310
+ 3428 682
= 3427 3429
imp 3430 83
all 3431
imp 3432 83
+ 3429 0
= 3434 8
imp 3435 83
all 3436
imp 3437 83
= 3427 8
imp 3439 83
all 3440
imp 3441 83
imp 3438 3442
imp 3433 3443
+ 272 96
s 3445
+ 3446 0
= 3447 20
imp 3448 83
all 3449
imp 3450 83
= 3447 8
imp 3452 83
all 3453
imp 3454 83
imp 92 3455
imp 3451 3456
all 3457
+ 0 9
+ 3459 130
s 3412
spec 109 3461 248
spec 3458 3460 3462
spec 3444 3412 3463
+ 3461 20
= 3465 3460
spec 3422 20 248
+ 3406 96
= 3468 0
= 0 3415
= 3415 0
+ 55 365
+ 3472 1007
+ 365 1006
= 3474 1959
+ 380 1012
= 3476 1968
+ 55 380
+ 3478 1015
= 3479 1972
imp 3477 3480
imp 482 3481
+ 400 1021
= 3483 8
+ 55 400
+ 3485 1024
= 3486 497
imp 3484 3487
imp 482 3488
all 3489
+ 419 1031
= 3491 8
+ 55 419
+ 3493 1034
= 3494 230
imp 3492 3495
imp 502 3496
all 3497
all 3498
+ 55 438
+ 3500 442
= 3501 230
imp 440 3502
imp 502 3503
all 3504
all 3505
all 3506
spec 531 365 544
spec 3507 1006 3508
spec 3499 54 3509
spec 3490 1959 3510
spec 3482 0 3511
mp 482 3512 550
+ 485 1050
= 3514 2016
imp 1049 3515
imp 482 3516
+ 494 1057
= 3518 497
imp 1056 3519
imp 482 3520
all 3521
+ 505 1065
= 3523 230
imp 1064 3524
imp 502 3525
all 3526
all 3527
spec 522 1005 545
spec 3528 54 3529
spec 3522 369 3530
spec 3517 8 3531
mp 482 3532 550
mp 1047 3533 1147
mp 3475 3513 3534
= 130 1007
= 3459 3472
+ 352 380
= 3414 3538
+ 3538 0
= 3415 3540
imp 3065 3541
imp 3539 3542
= 3428 8
= 682 0
= 3429 11
imp 3545 3546
imp 3544 3547
all 3548
+ 96 682
= 3550 8
+ 3550 20
= 3552 11
imp 200 3553
imp 3551 3554
all 3555
all 3556
spec 207 3459 248
spec 3557 130 3558
spec 3549 3472 3559
spec 3543 1007 3560
= 3414 0
+ 2140 366
+ 2139 365
= 3564 365
+ 2144 380
= 3566 380
+ 2147 390
= 3568 3478
imp 3567 3569
imp 482 3570
+ 2152 400
= 3572 8
+ 2155 407
= 3574 497
imp 3573 3575
imp 482 3576
all 3577
+ 2161 419
= 3579 8
+ 2164 426
= 3581 230
imp 3580 3582
imp 502 3583
all 3584
all 3585
spec 2181 365 2182
spec 3586 54 3587
spec 3578 365 3588
spec 3571 0 3589
mp 482 3590 550
+ 2192 485
= 3592 485
imp 3246 3593
imp 555 3594
+ 2199 494
= 3596 497
imp 3252 3597
imp 555 3598
all 3599
+ 2207 505
= 3601 230
imp 3259 3602
imp 574 3603
all 3604
all 3605
spec 2221 364 2222
spec 3606 54 3607
spec 3600 364 3608
spec 3595 8 3609
mp 555 3610 610
mp 3244 3611 3291
mp 3565 3591 3612
= 3414 2290
imp 694 3614
imp 2289 3615
= 3428 11
imp 3065 3617
imp 40 3618
all 3619
spec 206 9 2298
spec 3620 2140 3621
spec 3616 366 3622
mp 2287 3623 2333
mp 668 3624 1000
subst 3562 3563 3472 3613 3625
mp 3537 3561 3626
spec 210 20 248
subst 3065 288 1007 1818 3628
mp 3536 3627 3629
subst 3471 3473 1960 3535 3630
refl 3460
law 3632
subst 3470 3460 1960 3631 3633
+ 55 1424
+ 3635 1167
+ 1424 1166
= 3637 1959
+ 1430 1172
= 3639 1968
+ 55 1430
+ 3641 1175
= 3642 1972
imp 3640 3643
imp 482 3644
+ 1439 1181
= 3646 8
+ 55 1439
+ 3648 1184
= 3649 497
imp 3647 3650
imp 482 3651
all 3652
+ 1449 1191
= 3654 8
+ 55 1449
+ 3656 1194
= 3657 230
imp 3655 3658
imp 502 3659
all 3660
all 3661
+ 55 1461
+ 3663 442
= 3664 230
imp 1463 3665
imp 502 3666
all 3667
all 3668
all 3669
spec 531 1424 544
spec 3670 1166 3671
spec 3662 54 3672
spec 3653 1959 3673
spec 3645 0 3674
mp 482 3675 550
+ 1423 1165
= 3677 369
+ 1429 1171
= 3679 383
+ 1482 1225
= 3681 2016
imp 3680 3682
imp 482 3683
+ 1438 1180
= 3685 8
+ 1489 1232
= 3687 497
imp 3686 3688
imp 482 3689
all 3690
+ 1448 1190
= 3692 8
+ 1497 1240
= 3694 230
imp 3693 3695
imp 502 3696
all 3697
all 3698
spec 1513 1165 1514
spec 3699 54 3700
spec 3691 369 3701
spec 3684 8 3702
mp 482 3703 550
+ 1524 1267
= 3705 559
imp 2437 3706
imp 555 3707
+ 1531 1274
= 3709 497
imp 2443 3710
imp 555 3711
all 3712
+ 1539 1282
= 3714 230
imp 2450 3715
imp 574 3716
all 3717
all 3718
spec 1555 698 1556
spec 3719 54 3720
spec 3713 368 3721
spec 3708 20 3722
mp 555 3723 610
mp 2435 3724 2491
mp 3678 3704 3725
mp 3638 3676 3726
= 3461 3635
+ 352 1430
= 3406 3729
+ 3729 0
= 3468 3731
imp 876 3732
imp 3730 3733
= 3426 8
+ 3426 111
= 3736 11
imp 1808 3737
imp 3735 3738
all 3739
= 3446 8
+ 3446 20
= 3742 11
imp 200 3743
imp 3741 3744
all 3745
all 3746
spec 207 3461 248
spec 3747 20 3748
spec 3740 3635 3749
spec 3734 1167 3750
= 3406 0
+ 54 3412
+ 54 3405
= 3754 0
+ 697 3472
+ 711 3478
= 3757 3641
imp 1631 3758
imp 555 3759
+ 723 3485
= 3761 497
imp 1637 3762
imp 555 3763
all 3764
+ 736 3493
= 3766 230
imp 1644 3767
imp 574 3768
all 3769
all 3770
spec 2563 365 2564
spec 3771 54 3772
spec 3765 1424 3773
spec 3760 0 3774
mp 555 3775 610
mp 1629 3776 1705
= 3412 3472
= 3405 0
= 3754 871
imp 3779 3780
imp 870 3781
= 3425 0
+ 54 3425
= 3784 11
imp 3783 3785
imp 875 3786
all 3787
spec 885 3412 886
spec 3788 697 3789
spec 3782 3472 3790
mp 868 3791 933
+ 366 2140
+ 365 2139
= 3794 365
+ 380 2144
= 3796 380
+ 390 2147
= 3798 3478
imp 3797 3799
imp 555 3800
+ 400 2152
= 3802 8
+ 407 2155
= 3804 497
imp 3803 3805
imp 555 3806
all 3807
+ 419 2161
= 3809 8
+ 426 2164
= 3811 230
imp 3810 3812
imp 574 3813
all 3814
all 3815
+ 441 588
= 3817 230
imp 440 3818
imp 574 3819
all 3820
all 3821
all 3822
spec 603 365 604
spec 3823 2139 3824
spec 3816 54 3825
spec 3808 365 3826
spec 3801 0 3827
mp 555 3828 610
+ 485 2192
= 3830 485
imp 764 3831
imp 482 3832
+ 494 2199
= 3834 497
imp 772 3835
imp 482 3836
all 3837
+ 505 2207
= 3839 230
imp 781 3840
imp 502 3841
all 3842
all 3843
spec 522 699 545
spec 3844 54 3845
spec 3838 364 3846
spec 3833 8 3847
mp 482 3848 550
mp 762 3849 864
mp 3795 3829 3850
= 285 669
= 3405 672
imp 88 3853
imp 3852 3854
= 241 8
= 3425 11
imp 200 3857
imp 3856 3858
all 3859
= 272 8
+ 272 20
= 3862 11
imp 200 3863
imp 3861 3864
all 3865
all 3866
spec 207 3015 248
spec 3867 0 3868
spec 3860 366 3869
spec 3855 2140 3870
mp 3192 3871 3314
mp 2287 3872 2333
subst 3779 3793 3472 3851 3873
mp 3778 3792 3874
subst 3755 3756 3635 3777 3875
spec 210 3412 248
subst 3752 3753 3635 3876 3877
mp 3728 3751 3878
mp 1338 3879 1410
subst 3469 3636 1960 3727 3880
subst 3469 1960 3460 3634 3881
mp 3466 3467 3882
intro 3883
mp 3424 3464 3884
+ 3414 0
= 3886 285
imp 3887 83
all 3888
imp 3889 83
+ 3428 0
= 3891 241
imp 3892 83
all 3893
imp 3894 83
+ 241 8
= 3434 3896
imp 3897 83
all 3898
imp 3899 83
imp 3396 3900
imp 3895 3901
+ 3550 0
= 3903 272
imp 3904 83
all 3905
imp 3906 83
+ 3552 0
+ 272 8
= 3908 3909
imp 3910 83
all 3911
imp 3912 83
imp 92 3913
imp 3907 3914
all 3915
+ 111 1849
+ 3917 0
= 3918 96
imp 3919 83
all 3920
imp 3921 83
+ 3917 20
+ 3923 0
= 3924 119
imp 3925 83
all 3926
imp 3927 83
imp 92 3928
imp 3922 3929
all 3930
all 3931
spec 128 3459 248
spec 3932 3015 3933
spec 3916 130 3934
spec 3902 0 3935
= 3891 119
imp 3937 83
all 3938
imp 3939 83
imp 3005 3940
imp 174 3941
= 97 111
imp 3943 83
all 3944
imp 3945 83
= 2970 2959
imp 3947 83
all 3948
imp 3949 83
imp 92 3950
imp 3946 3951
all 3952
spec 127 8 2979
spec 3953 9 3954
spec 3942 54 3955
mp 158 3956 248
mp 264 3957 248
mp 3890 3936 3958
mp 3005 3959 248
mp 3420 3885 3960
mp 3411 3413 3961
intro 3962
mp 3006 3404 3963
intro 3964
mp 264 3965 1887
mp 183 248 3966
intro 3967
+ 3425 8
s 3969
+ 3970 0
= 3971 3969
imp 3972 83
all 3973
imp 3974 83
+ 3405 0
spec 143 3976 248
+ 20 295
+ 3978 310
+ 3979 0
= 3980 3969
imp 3981 83
all 3982
imp 3983 83
= 3971 3979
imp 3985 83
all 3986
imp 3987 83
+ 3445 20
s 3989
+ 3990 0
+ 96 288
+ 3992 682
= 3991 3993
imp 3994 83
all 3995
imp 3996 83
+ 3993 0
= 3998 8
imp 3999 83
all 4000
imp 4001 83
= 3991 8
imp 4003 83
all 4004
imp 4005 83
imp 4002 4006
imp 3997 4007
+ 220 54
+ 4009 111
+ 4010 96
s 4011
+ 4012 0
= 4013 20
imp 4014 83
all 4015
imp 4016 83
= 4013 8
imp 4018 83
all 4019
imp 4020 83
imp 92 4021
imp 4017 4022
all 4023
+ 8 209
+ 4025 130
s 3976
spec 109 4027 248
spec 4024 4026 4028
spec 4008 3976 4029
+ 4027 1
= 4031 4026
spec 3986 1 248
+ 3970 1
= 4034 0
= 0 3979
= 3979 0
= 4025 3472
= 3978 3538
= 3979 3540
imp 3065 4040
imp 4039 4041
= 3992 8
= 3993 11
imp 3545 4044
imp 4043 4045
all 4046
+ 111 307
= 4048 8
+ 4048 20
= 4050 11
imp 200 4051
imp 4049 4052
all 4053
all 4054
spec 207 4025 248
spec 4055 130 4056
spec 4047 3472 4057
spec 4042 1007 4058
= 3978 0
+ 701 2751
+ 712 2753
= 4062 3478
imp 3209 4063
imp 555 4064
+ 724 2758
= 4066 497
imp 3215 4067
imp 555 4068
all 4069
+ 737 2764
= 4071 230
imp 3222 4072
imp 574 4073
all 4074
all 4075
+ 3229 588
= 4077 230
imp 1996 4078
imp 574 4079
all 4080
all 4081
all 4082
spec 603 700 604
spec 4083 696 4084
spec 4076 54 4085
spec 4070 365 4086
spec 4065 0 4087
mp 555 4088 610
mp 3207 4089 3292
= 3978 3295
imp 2786 4091
imp 3294 4092
= 3992 11
imp 695 4094
imp 199 4095
all 4096
spec 3307 209 3308
spec 4097 701 4098
spec 4093 2751 4099
mp 867 4100 996
mp 2785 4101 2857
subst 4060 4061 3472 4090 4102
mp 4038 4059 4103
mp 3536 4104 3629
subst 4037 3473 1960 3535 4105
refl 4026
law 4107
subst 4036 4026 1960 4106 4108
= 4027 1960
= 3970 2497
= 4034 2500
imp 2499 4112
imp 4111 4113
= 3990 8
+ 3990 1
= 4116 11
imp 2499 4117
imp 4115 4118
all 4119
= 4012 8
+ 4012 20
= 4122 11
imp 200 4123
imp 4121 4124
all 4125
all 4126
spec 207 4027 248
spec 4127 1 4128
spec 4120 1960 4129
spec 4114 2343 4130
= 3970 0
+ 54 3976
+ 54 3969
= 4134 0
= 3976 2526
= 3969 0
= 4134 871
imp 4137 4138
imp 870 4139
= 3989 0
+ 54 3989
= 4142 11
imp 4141 4143
imp 875 4144
all 4145
spec 885 3976 886
spec 4146 697 4147
spec 4140 2526 4148
mp 868 4149 933
+ 51 2525
+ 4151 2140
+ 2525 2139
= 4153 2525
+ 2530 2144
= 4155 2530
+ 51 2530
+ 4157 2147
= 4158 2533
imp 4156 4159
imp 555 4160
+ 2538 2152
= 4162 8
+ 51 2538
+ 4164 2155
= 4165 497
imp 4163 4166
imp 555 4167
all 4168
+ 2547 2161
= 4170 8
+ 51 2547
+ 4172 2164
= 4173 230
imp 4171 4174
imp 574 4175
all 4176
all 4177
+ 420 2638
+ 4179 96
= 4180 8
+ 51 4179
+ 4182 588
= 4183 230
imp 4181 4184
imp 574 4185
all 4186
all 4187
all 4188
spec 603 2525 604
spec 4189 2139 4190
spec 4178 54 4191
spec 4169 2525 4192
spec 4161 0 4193
mp 555 4194 610
+ 2570 2192
= 4196 2570
imp 2659 4197
imp 482 4198
+ 2575 2199
= 4200 497
imp 2665 4201
imp 482 4202
all 4203
+ 2581 2207
= 4205 230
imp 2672 4206
imp 502 4207
all 4208
all 4209
+ 55 2638
+ 4211 442
= 4212 230
imp 2680 4213
imp 502 4214
all 4215
all 4216
all 4217
spec 531 1005 544
spec 4218 699 4219
spec 4210 54 4220
spec 4204 1005 4221
spec 4199 8 4222
mp 482 4223 550
mp 2657 4224 2724
mp 4154 4195 4225
= 3405 4151
+ 367 2530
= 3425 4228
+ 4228 0
= 3969 4230
imp 88 4231
imp 4229 4232
= 3445 8
= 3989 11
imp 200 4235
imp 4234 4236
all 4237
= 4010 8
+ 4010 20
= 4240 11
imp 200 4241
imp 4239 4242
all 4243
all 4244
spec 207 3405 248
spec 4245 0 4246
spec 4238 4151 4247
spec 4233 2140 4248
+ 1007 701
+ 1015 712
= 4251 4157
imp 2615 4252
imp 376 4253
+ 1024 724
= 4255 410
imp 2622 4256
imp 376 4257
all 4258
+ 1034 737
= 4260 230
imp 2630 4261
imp 415 4262
all 4263
all 4264
+ 51 2639
+ 4266 442
= 4267 230
imp 2641 4268
imp 415 4269
all 4270
all 4271
all 4272
spec 458 1006 471
spec 4273 700 4274
spec 4265 1 4275
spec 4259 2525 4276
spec 4254 0 4277
mp 376 4278 477
mp 2613 4279 2725
+ 367 1012
= 241 4281
+ 4281 0
= 3425 4283
imp 200 4284
imp 4282 4285
= 3445 11
imp 876 4287
imp 3861 4288
all 4289
= 4009 8
+ 4009 20
= 4292 11
imp 200 4293
imp 4291 4294
all 4295
all 4296
spec 207 285 248
spec 4297 8 4298
spec 4290 1007 4299
spec 4286 701 4300
mp 1150 4301 1413
mp 867 4302 996
subst 3783 4250 4151 4280 4303
mp 4227 4249 4304
mp 2287 4305 2333
subst 4137 4152 2526 4226 4306
mp 4136 4150 4307
subst 4135 2527 1960 2594 4308
spec 210 3976 248
subst 4132 4133 1960 4309 4310
mp 4110 4131 4311
mp 2495 4312 2893
subst 4035 2344 1960 2494 4313
subst 4035 1960 4026 4109 4314
mp 4032 4033 4315
intro 4316
mp 3988 4030 4317
+ 3978 0
= 4319 3425
imp 4320 83
all 4321
imp 4322 83
+ 3992 0
= 4324 3445
imp 4325 83
all 4326
imp 4327 83
+ 3445 8
= 3998 4329
imp 4330 83
all 4331
imp 4332 83
imp 3396 4333
imp 4328 4334
+ 4048 0
= 4336 4010
imp 4337 83
all 4338
imp 4339 83
+ 4050 0
+ 4010 8
= 4341 4342
imp 4343 83
all 4344
imp 4345 83
imp 92 4346
imp 4340 4347
all 4348
+ 220 327
+ 4350 0
= 4351 96
imp 4352 83
all 4353
imp 4354 83
+ 4350 20
+ 4356 0
= 4357 119
imp 4358 83
all 4359
imp 4360 83
imp 92 4361
imp 4355 4362
all 4363
all 4364
spec 128 4025 248
spec 4365 3405 4366
spec 4349 130 4367
spec 4335 0 4368
+ 295 0
= 4370 20
imp 4371 83
all 4372
imp 4373 83
= 97 272
imp 4375 83
all 4376
imp 4377 83
= 3340 8
imp 4379 83
all 4380
imp 4381 83
= 4324 3909
imp 4383 83
all 4384
imp 4385 83
imp 4382 4386
imp 4378 4387
= 112 4009
imp 4389 83
all 4390
imp 4391 83
+ 4009 8
= 118 4393
imp 4394 83
all 4395
imp 4396 83
imp 92 4397
imp 4392 4398
all 4399
+ 220 0
= 4401 96
imp 4402 83
all 4403
imp 4404 83
+ 1351 0
= 4406 119
imp 4407 83
all 4408
imp 4409 83
imp 92 4410
imp 4405 4411
all 4412
all 4413
spec 128 8 248
spec 4414 285 4415
spec 4400 209 4416
spec 4388 8 4417
mp 245 4418 248
imp 2786 4382
spec 94 209 248
spec 4420 8 4421
mp 253 4422 248
mp 4374 4419 4423
mp 4323 4369 4424
mp 3005 4425 248
mp 3984 4318 4426
mp 3975 3977 4427
intro 4428
mp 3006 3404 4429
intro 4430
mp 253 4431 3366
mp 183 248 4432
intro 4433
mp 260 3968 4434
intro 4435
dne 4436
intro 4437
mp 259 4438 3381
intro 4439
mp 254 4440 3389
intro 4441
mp 246 3392 4442
intro 4443
intro 4444
imp 3375 83
imp 3329 249
= 97 54
imp 4448 83
all 4449
imp 4450 83
imp 4451 145
imp 4452 83
imp 4447 4453
imp 4454 83
imp 4455 183
imp 2958 180
= 112 20
imp 4458 83
all 4459
imp 4460 83
imp 4461 145
imp 4462 83
imp 4457 4463
imp 4464 83
imp 4465 3401
all 4466
spec 186 8 248
spec 4467 54 4468
spec 4456 0 4469
mp 4446 4470 248
mp 158 4445 4471
intro 4472
intro 4473
intro 4474
intro 4475
gen 4476
gen 4477
gen 4478
gen 4479
intro 4480
* 434 8
+ 4482 220
* 219 8
+ 4484 111
+ 4483 4485
= 4486 0
* 221 0
+ 4488 223
+ 434 219
* 4490 8
+ 220 111
+ 4491 4492
= 4493 0
+ 70 223
* 96 8
+ 4496 4492
+ 4496 0
= 4497 4498
refl 4495
law 4500
subst 4499 223 8 248 4501
+ 64 4492
= 4493 4503
refl 4489
law 4505
subst 4504 221 20 248 4506
subst 4494 4495 230 4502 4507
* 0 220
* 0 219
+ 4510 2126
+ 4509 4511
= 0 4493
+ 4509 4510
+ 4514 2126
* 8 219
* 8 434
+ 4516 4517
+ 4518 0
+ 4517 0
+ 4516 4520
= 4519 4521
* 20 434
+ 4523 8
+ 4524 0
+ 4523 11
= 4525 4526
all 4527
spec 26 4509 248
spec 4528 4510 4529
spec 4522 2126 4530
+ 4514 223
+ 4518 4492
= 4533 4519
+ 0 220
= 4401 4535
spec 18 111 248
spec 4536 96 4537
refl 4532
law 4539
subst 4534 223 2126 4538 4540
+ 0 4492
= 4493 4542
= 4491 0
+ 220 219
* 4545 0
+ 219 434
* 4547 8
= 4548 0
+ 227 225
+ 4484 4482
= 4551 0
+ 4509 225
+ 4516 4482
+ 4516 0
= 4554 4555
* 434 0
* 0 434
= 4557 4558
spec 66 219 248
spec 4559 0 4560
refl 4553
law 4562
subst 4556 225 4510 4561 4563
+ 0 4482
= 4551 4565
= 225 4510
spec 66 220 248
spec 4567 0 4568
refl 4550
law 4570
subst 4566 227 4509 4569 4571
subst 4552 4553 4514 4564 4572
* 4547 0
+ 225 4557
= 4574 4575
+ 434 8
* 4577 0
+ 4557 59
= 4578 4579
all 4580
spec 80 220 248
spec 4581 219 4582
spec 4576 0 4583
subst 4549 4550 4514 4573 4584
= 4491 64
+ 434 0
+ 0 434
= 4587 4588
spec 18 219 248
spec 4589 220 4590
refl 4488
law 4592
subst 4586 221 4545 4591 4593
subst 4544 4546 4514 4585 4594
subst 4543 4488 4514 4595 4506
subst 4494 4532 4515 4541 4596
subst 4494 4515 4512 4531 4597
subst 4513 4489 4512 4598 4506
+ 4510 111
+ 4509 96
+ 4600 4601
+ 4517 220
+ 4516 111
+ 4603 4604
= 4605 0
+ 4509 2126
+ 4510 4607
+ 4517 4555
= 4609 4521
v n8
* 20 4611
+ 4612 11
+ 4612 0
+ 8 4614
= 4613 4615
all 4616
spec 37 4510 248
spec 4617 4509 4618
spec 4610 2126 4619
+ 111 4601
+ 4510 4621
+ 220 4604
+ 4517 4623
= 4624 4520
= 4623 0
+ 4509 223
+ 4516 4492
= 4628 4555
refl 4627
law 4630
subst 4629 223 2126 4538 4631
+ 220 4555
+ 4516 4401
= 4633 4634
+ 219 11
+ 219 0
+ 8 4637
= 4636 4638
all 4639
spec 37 111 248
spec 4640 4509 4641
spec 4635 96 4642
subst 4626 4627 4607 4632 4643
refl 4622
law 4645
subst 4625 4621 4607 4644 4646
+ 4603 0
+ 4517 4401
= 4648 4649
+ 4612 8
+ 4651 0
= 4652 4613
all 4653
spec 26 4510 248
spec 4654 111 4655
spec 4650 4601 4656
subst 4606 4622 4608 4647 4657
subst 4606 4608 4512 4620 4658
+ 4600 228
+ 4603 4485
= 4661 4648
+ 0 111
= 4485 4663
refl 228
law 4665
subst 4664 227 4509 4569 4666
refl 4660
law 4668
subst 4662 228 4601 4667 4669
+ 0 4485
= 4486 4671
= 4483 4535
refl 226
law 4674
subst 4673 225 4510 4561 4675
refl 229
law 4677
subst 4672 226 4600 4676 4678
subst 4487 4660 4602 4670 4679
subst 4487 4602 4512 4659 4680
subst 4487 4512 4489 4599 4681
subst 4487 4489 230 4508 4682
intro 4683
intro 4684
gen 4685
gen 4686
gen 4687
gen 4688
gen 4689
gen 4690
gen 4691
mp 240 4481 4692
intro 4693
+ 354 8
= 0 4695
= 4695 0
spec 6 0 248
= 4695 16
refl 213
law 4700
subst 4699 212 1 968 4701
subst 4697 5 0 4698 4702
subst 4696 213 0 4703 4701
subst 200 0 213 4704 248
intro 4705
gen 4706
gen 4707
gen 4708
mp 218 4694 4709
intro 4710
= 9 0
spec 18 0 248
spec 17 54 4713
= 0 3015
= 3015 0
s 2
s 944
= 4718 147
refl 4717
law 4720
subst 4719 2 0 2305 4721
addS 0 1
law 4723
subst 4716 4717 147 4722 4724
refl 658
law 4726
subst 4715 658 147 4725 4727
subst 4712 658 209 4714 4728
gen 4729
mp 211 4711 4730
intro 4731
= 223 0
= 1917 28
refl 1902
law 4735
subst 4734 20 0 248 4736
+ 0 96
= 223 4738
refl 201
law 4740
subst 4739 96 8 248 4741
subst 4733 1902 11 4737 4742
intro 4743
intro 4744
gen 4745
gen 4746
gen 4747
gen 4748
mp 208 4732 4749
intro 4750
imp 158 83
spec 193 0 248
spec 192 8 4753
mp 4752 4754 248
mp 166 248 4755
intro 4756
dne 4757
intro 4758
gen 4759
gen 4760
mp 198 4751 4761
intro 4762
= 0 8
imp 4764 83
spec 169 0 248
spec 168 8 4766
imp 105 83
imp 4768 183
spec 160 8 248
spec 4769 0 4770
mp 154 4771 248
mp 158 4767 4772
spec 2985 0 2986
refl 0
law 4775
subst 4764 0 8 248 4776
mp 88 4774 4777
mp 92 248 4778
intro 4779
mp 4765 4773 4780
intro 4781
gen 4782
gen 4783
mp 194 4763 4784
intro 4785
imp 101 83
= 16 20
spec 181 8 248
mp 175 248 248
intro 4790
intro 4791
mp 178 248 4792
intro 4793
dne 4794
= 112 8
imp 4796 83
all 4797
imp 4798 83
imp 4799 83
imp 4800 3401
spec 160 20 248
spec 4801 8 4802
mp 4787 4803 248
mp 174 4795 4804
spec 17 8 4713
subst 2138 11 20 4805 4806
mp 4788 4789 4807
intro 4808
mp 183 248 4809
intro 4810
mp 176 248 248
intro 4812
intro 4813
mp 178 248 4814
intro 4815
dne 4816
mp 101 4817 248
subst 4764 0 1 4818 4776
spec 86 20 248
subst 3401 1 0 4819 4820
mp 183 248 4821
intro 4822
mp 4787 4811 4823
intro 4824
dne 4825
intro 4826
gen 4827
gen 4828
gen 4829
mp 187 4786 4830
intro 4831
= 1825 20
imp 4833 83
all 4834
imp 4835 83
spec 152 0 248
mp 146 4837 248
= 1836 96
imp 4839 83
all 4840
imp 4841 83
spec 4840 0 248
+ 682 8
= 4844 0
= 0 96
= 0 117
refl 119
law 4848
subst 4847 119 20 248 4849
refl 20
law 4851
subst 4846 20 119 4850 4852
= 4844 112
= 0 20
refl 8
law 4856
subst 4855 8 147 248 4857
+ 54 4738
+ 96 147
+ 111 9
= 0 4861
= 4861 0
+ 96 209
+ 111 295
= 4865 0
+ 54 97
+ 54 2959
= 4868 209
= 112 4663
spec 18 96 248
spec 4870 0 4871
refl 4867
law 4873
subst 4869 97 4738 4872 4874
+ 111 209
+ 54 112
= 4876 4877
+ 220 11
+ 8 4401
= 4879 4880
all 4881
spec 37 96 248
spec 4882 54 4883
spec 4878 0 4884
subst 4866 4867 4859 4875 4885
= 4861 112
refl 4860
law 4888
subst 4887 147 209 4729 4889
subst 4863 4864 4859 4886 4890
subst 4862 4860 4859 4891 4889
+ 307 0
+ 327 8
= 4894 0
+ 327 0
= 4896 4877
+ 54 11
= 4370 4898
all 4899
spec 26 54 248
spec 4900 96 4901
spec 4897 0 4902
subst 4895 4867 4859 4875 4903
= 4844 16
spec 4870 54 4871
= 0 272
+ 96 1
s 4908
+ 111 1
s 4910
= 4911 147
add0 96
law 4913
refl 4909
law 4915
subst 4912 4908 96 4914 4916
addS 96 1
law 4918
subst 1155 4909 310 4917 4919
refl 241
law 4921
subst 4907 241 310 4920 4922
subst 3545 241 307 4906 4923
refl 1825
law 4925
subst 4905 310 307 4924 4926
subst 4845 4893 4859 4904 4927
subst 4845 4859 4860 4892 4928
subst 4854 147 8 4858 4929
subst 4845 119 20 4853 4930
mp 4833 4843 4931
intro 4932
mp 4842 248 4933
intro 4934
gen 4935
mp 150 4838 4936
intro 4937
dne 4938
mp 4836 248 4939
intro 4940
= 96 97
subst 4764 0 1 248 4776
= 0 4908
refl 1373
law 4945
subst 4944 1373 20 1375 4946
subst 4942 1 0 4943 4947
subst 876 28 8 248 4948
mp 40 248 4949
intro 4950
dne 4951
mp 4836 248 4952
intro 4953
mp 146 4941 4954
intro 4955
dne 4956
mp 4836 248 4957
intro 4958
gen 4959
mp 91 248 4960
intro 4961
dne 4962
intro 4963
intro 4964
gen 4965
gen 4966
mp 170 4832 4967
intro 4968
= 11 130
imp 4970 83
all 4971
imp 4972 83
imp 195 4973
all 4974
imp 160 4975
all 4976
imp 86 83
= 11 1
imp 4979 83
all 4980
imp 4981 83
imp 4978 4982
all 4983
ind 160
spec 86 0 248
mp 86 248 4986
intro 4987
dne 4988
intro 4989
gen 4990
mp 4984 4985 4991
= 28 310
imp 4993 83
all 4994
imp 4995 83
= 11 682
imp 4997 83
all 4998
imp 4999 83
spec 137 0 248
spec 136 20 5001
spec 4801 0 248
= 1836 9
imp 5004 83
all 5005
imp 5006 83
imp 4799 5007
spec 137 20 248
spec 5008 0 5009
mp 105 5010 248
subst 3396 147 8 4858 5011
mp 4836 248 5012
intro 5013
mp 4768 5003 5014
mp 183 5002 5015
subst 5000 147 8 4858 5016
mp 4996 248 5017
intro 5018
gen 5019
mp 150 4838 5020
intro 5021
dne 5022
mp 4973 248 5023
intro 5024
= 11 310
imp 5026 83
all 5027
imp 5028 83
spec 86 9 248
subst 5029 1 0 4943 5030
mp 4973 248 5031
intro 5032
mp 146 5025 5033
intro 5034
dne 5035
intro 5036
gen 5037
intro 5038
gen 5039
mp 4977 4992 5040
mp 161 4969 5041
intro 5042
= 147 1
imp 5044 83
= 9 147
imp 5046 83
all 5047
imp 5048 83
imp 5045 5049
imp 152 5050
all 5051
imp 2883 83
= 1 147
imp 5054 83
all 5055
imp 5056 83
imp 5053 5057
ind 152
mp 2883 248 2889
intro 5060
dne 5061
intro 5062
mp 5058 5059 5063
= 147 147
spec 5047 0 248
refl 147
law 5067
mp 5065 5066 5068
intro 5069
intro 5070
intro 5071
gen 5072
mp 5052 5064 5073
mp 153 5043 5074
intro 5075
nz 0
law 5077
+ 8 147
= 5079 944
= 3459 2
= 9 1
imp 5081 5082
+ 0 130
= 5084 16
= 130 8
imp 5085 5086
all 5087
spec 49 147 248
spec 5088 1 5089
spec 5083 8 5090
+ 20 9
= 5092 0
+ 130 8
= 5094 0
= 0 1373
refl 944
law 5097
subst 5096 944 8 946 5098
subst 5095 8 944 5099 248
+ 54 16
= 0 5094
+ 288 8
= 5103 0
+ 54 21
= 5105 209
= 28 45
spec 18 8 248
spec 5107 0 5108
refl 4898
law 5110
subst 5106 11 16 5109 5111
+ 54 28
= 3340 5113
spec 4900 8 4901
spec 5114 0 5115
subst 5104 4898 5101 5112 5116
= 5094 16
spec 5107 54 5108
= 0 285
s 1373
= 5121 147
refl 4718
law 5123
subst 5122 944 8 946 5124
addS 8 1
law 5126
subst 3193 4718 9 5125 5127
refl 3015
law 5129
subst 5120 3015 9 5128 5130
subst 694 3015 295 5119 5131
refl 10
law 5133
subst 5118 9 295 5132 5134
subst 5095 4370 5101 5117 5135
subst 5102 10 5101 5136 5134
= 1899 5113
+ 96 11
+ 8 97
= 5139 5140
all 5141
spec 37 8 248
spec 5142 54 5143
spec 5138 0 5144
subst 4060 4898 5101 5112 5145
= 5092 28
refl 5079
law 5148
subst 5147 147 209 4729 5149
subst 5093 4025 5101 5146 5150
subst 5093 5101 10 5137 5151
subst 5093 10 944 5100 5152
mp 5080 5091 5153
mp 5044 5078 5154
mp 83 248 5155
intro 5156
gen 5157
mp 141 248 5158
intro 5159
dne 5160
intro 5161
gen 5162
mp 144 5076 5163
intro 5164
= 1825 130
imp 5166 83
all 5167
imp 5168 83
spec 5167 0 248
+ 310 8
= 5171 147
= 0 119
refl 28
law 5174
subst 5173 28 8 248 5175
subst 4855 8 28 5176 4857
= 5171 0
+ 54 45
s 28
s 119
= 0 5181
= 5181 0
+ 45 54
+ 8 96
+ 5185 54
= 5186 0
+ 0 288
= 4025 4898
spec 37 0 248
spec 36 54 5190
spec 5189 20 5191
+ 0 285
+ 8 241
= 5194 11
= 97 4738
spec 18 20 248
spec 5196 54 5197
refl 5193
law 5199
subst 5195 285 288 5198 5200
+ 5185 0
= 5202 5140
spec 26 0 248
spec 25 20 5204
spec 5203 54 5205
subst 5187 5193 5188 5201 5206
subst 5187 5188 5179 5192 5207
s 45
= 0 5186
+ 45 1
s 5211
+ 5185 1
s 5213
= 5214 147
add0 45
law 5216
refl 5212
law 5218
subst 5215 5211 45 5217 5219
addS 45 1
law 5221
subst 5187 5212 5209 5220 5222
refl 5184
law 5224
subst 5210 5184 5209 5223 5225
= 5181 147
spec 5196 0 5197
refl 5180
law 5229
subst 5227 28 45 5228 5230
subst 5183 5209 5184 5226 5231
subst 5183 5184 5179 5208 5232
subst 5182 5180 5179 5233 5230
+ 307 8
= 5235 0
+ 54 119
= 5237 209
refl 5113
law 5239
subst 5238 28 45 5228 5240
= 4893 4867
spec 4900 20 4901
spec 5242 0 5243
subst 5236 5113 5179 5241 5244
= 5171 16
= 0 241
= 4909 147
refl 5121
law 5249
subst 5248 1373 20 1375 5250
addS 20 1
law 5252
subst 1151 5121 130 5251 5253
refl 285
law 5255
subst 5247 285 130 5254 5256
subst 3065 285 288 5198 5257
refl 131
law 5259
subst 5246 130 288 5258 5260
subst 5178 3340 5179 5245 5261
subst 5178 5179 5180 5234 5262
subst 5172 28 8 5177 5263
mp 132 5170 5264
intro 5265
mp 5169 248 5266
intro 5267
gen 5268
mp 91 248 5269
intro 5270
dne 5271
intro 5272
gen 5273
gen 5274
mp 138 5165 5275
intro 5276
+ 220 96
+ 5278 0
= 5279 117
imp 5280 83
all 5281
imp 5282 83
+ 219 111
+ 5284 0
= 5285 5278
imp 5286 83
all 5287
imp 5288 83
+ 5278 11
= 5290 117
spec 5287 11 248
+ 5284 21
= 5293 4738
= 0 220
+ 219 20
= 0 5296
refl 2971
law 5298
subst 5297 2971 111 248 5299
refl 111
law 5301
subst 5295 111 2971 5300 5302
+ 5296 0
= 5293 5304
= 0 2959
refl 97
law 5307
subst 5306 97 20 248 5308
subst 4846 20 97 5309 4852
= 5293 0
+ 96 220
+ 8 5312
+ 0 5313
+ 2971 97
+ 5296 2959
= 0 5316
= 5316 0
+ 8 220
+ 5319 4738
+ 20 219
+ 8 111
+ 5321 5322
= 5323 0
+ 0 5312
+ 8 5325
spec 5142 0 5143
spec 35 5312 5327
+ 220 4738
+ 8 5329
+ 219 5322
+ 20 5331
= 5332 28
= 5331 0
+ 0 5278
+ 8 5284
= 5336 11
+ 0 219
= 4637 5338
spec 18 220 248
spec 5339 96 5340
refl 5335
law 5342
subst 5337 5278 5312 5341 5343
+ 434 11
+ 8 4587
= 5345 5346
all 5347
spec 37 220 248
spec 5348 0 5349
spec 4639 96 5350
subst 5334 5335 5325 5344 5351
refl 5330
law 5353
subst 5333 5329 5325 5352 5354
+ 5321 0
+ 20 4637
= 5356 5357
+ 119 0
= 5359 5139
all 5360
spec 26 8 248
spec 5361 220 5362
spec 5358 4738 5363
subst 5324 5330 5326 5355 5364
subst 5324 5326 5314 5328 5365
+ 5319 97
+ 5321 2959
= 5368 5356
refl 5367
law 5370
subst 5369 97 4738 4872 5371
+ 0 2959
= 5316 5373
spec 5339 8 5340
refl 5315
law 5376
subst 5374 2971 5319 5375 5377
subst 5318 5367 5320 5372 5378
subst 5318 5320 5314 5366 5379
subst 5317 5315 5314 5380 5377
+ 5312 16
+ 111 219
+ 5383 1902
= 5384 0
+ 0 5319
+ 96 5386
+ 8 5321
+ 111 5388
= 5389 0
+ 96 5319
+ 0 5391
+ 111 5321
+ 8 5393
= 5394 11
+ 111 28
+ 20 112
= 5396 5397
spec 4882 8 4883
spec 5398 220 5399
refl 5392
law 5401
subst 5395 5391 5313 5400 5402
+ 111 11
+ 8 112
= 5404 5405
spec 4882 0 4883
spec 5406 5319 5407
subst 5390 5392 5314 5403 5408
+ 220 16
+ 96 5410
+ 219 1902
+ 111 5412
= 5413 112
= 5412 0
+ 0 2971
+ 8 5296
= 5417 11
refl 5416
law 5419
subst 5418 2971 5319 5375 5420
spec 4639 8 5350
subst 5415 5416 5386 5421 5422
refl 5411
law 5424
subst 5414 5410 5386 5423 5425
+ 5383 0
+ 111 4637
= 5427 5428
+ 2971 0
= 5430 4879
all 5431
spec 26 96 248
spec 5432 220 5433
spec 5429 16 5434
subst 5385 5411 5387 5426 5435
subst 5385 5387 5314 5409 5436
+ 5312 11
+ 5383 21
= 5439 5427
refl 5438
law 5441
subst 5440 11 16 5109 5442
+ 0 21
= 5293 5444
refl 5290
law 5446
subst 5445 5278 5312 5341 5447
subst 5311 5438 5382 5443 5448
subst 5311 5382 5314 5437 5449
subst 5311 5314 5315 5381 5450
subst 5305 97 20 5310 5451
subst 5294 2971 111 5303 5452
mp 5291 5292 5453
intro 5454
mp 5289 248 5455
intro 5456
gen 5457
mp 100 248 5458
intro 5459
dne 5460
mp 5283 248 5461
intro 5462
gen 5463
mp 115 248 5464
intro 5465
dne 5466
intro 5467
intro 5468
gen 5469
gen 5470
gen 5471
gen 5472
mp 129 5277 5473
intro 5474
= 5404 20
spec 4403 11 248
+ 220 21
= 5478 0
= 5478 16
= 0 111
= 0 1351
refl 2959
law 5483
subst 5482 2959 96 248 5484
refl 96
law 5486
subst 5481 96 2959 5485 5487
+ 0 5322
+ 2959 0
+ 1351 8
= 0 5491
= 5491 0
+ 5322 0
+ 20 220
+ 5495 8
= 5496 0
+ 8 4663
spec 35 111 5327
+ 20 2971
= 5500 28
spec 4536 0 4537
refl 5405
law 5503
subst 5501 112 4663 5502 5504
+ 5495 0
+ 20 4401
= 5506 5507
spec 5361 111 5362
spec 5508 0 5509
subst 5497 5405 5498 5505 5510
subst 5497 5498 5489 5499 5511
= 5491 16
spec 4536 8 4537
refl 5490
law 5515
subst 5513 2959 5322 5514 5516
subst 5493 5494 5489 5512 5517
subst 5492 5490 5489 5518 5516
+ 111 16
+ 220 1902
= 5521 0
+ 8 1351
= 5523 11
refl 5373
law 5525
subst 5524 2959 5322 5514 5526
spec 4640 0 4641
spec 4881 8 5528
subst 5522 5373 5489 5527 5529
= 5478 4401
refl 5404
law 5532
subst 5531 11 16 5109 5533
subst 5479 5520 5489 5530 5534
subst 5479 5489 5490 5519 5535
subst 5480 2959 96 5488 5536
subst 5479 97 20 5310 5537
mp 5476 5477 5538
intro 5539
mp 4405 248 5540
intro 5541
gen 5542
mp 100 248 5543
intro 5544
dne 5545
mp 4461 248 5546
intro 5547
gen 5548
mp 100 248 5549
intro 5550
dne 5551
intro 5552
intro 5553
gen 5554
gen 5555
gen 5556
mp 110 5475 5557
intro 5558
= 944 0
spec 90 1 248
= 1373 0
subst 5562 8 0 248 946
mp 5560 5561 5563
intro 5564
intro 5565
gen 5566
gen 5567
mp 95 5559 5568
intro 5569
spec 84 0 248
mp 6 5571 4698
intro 5572
gen 5573
mp 87 5570 5574
intro 5575
* 201 8
= 5577 0
* 0 21
* 8 201
= 5580 0
* 0 20
+ 5582 64
* 8 96
* 8 20
+ 5584 5585
= 5586 0
+ 70 64
+ 4496 5585
= 5589 4498
spec 66 0 248
spec 65 8 5591
refl 5588
law 5593
subst 5590 64 59 5592 5594
+ 0 5585
= 5586 5596
spec 65 20 5591
refl 5583
law 5599
subst 5597 5582 70 5598 5600
subst 5587 5588 77 5595 5601
* 8 97
+ 5584 59
= 5603 5604
spec 74 0 248
spec 73 20 5606
spec 5605 8 5607
subst 5581 5583 77 5602 5608
* 201 0
* 0 201
= 5610 5611
spec 66 21 248
spec 5612 0 5613
subst 5578 5579 77 5609 5614
gen 5615
gen 5616
gen 5617
mp 81 5576 5618
intro 5619
* 20 5079
* 20 147
+ 69 5622
= 5621 5623
imp 72 5624
all 5625
* 8 2
* 8 1
+ 59 5628
= 5627 5629
ind 72
* 20 944
= 5632 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 5636 5637
* 20 1
= 0 5639
mul0 8
law 5641
refl 5628
law 5643
subst 5640 5628 1 5642 5644
refl 5635
law 5646
subst 5638 1 5628 5645 5647
= 0 5636
add0 59
law 5650
subst 5649 5635 59 5651 5647
subst 5634 5635 5629 5648 5652
= 5632 70
refl 5627
law 5655
subst 5654 2 0 2305 5656
subst 5633 59 5629 5653 5657
mp 5630 5631 5658
* 96 5092
= 5660 0
* 20 12
s 21
* 96 5663
= 5664 0
+ 68 20
* 96 21
+ 5667 96
= 5668 0
+ 71 20
* 96 20
+ 5671 4496
+ 5672 96
= 5673 0
+ 70 20
+ 69 5675
+ 4496 96
+ 5671 5677
+ 5671 0
= 5678 5679
* 96 9
= 0 5681
mulS 20 0
law 5683
refl 5622
law 5685
subst 5682 5622 5675 5684 5686
refl 5676
law 5688
subst 5680 5675 5622 5687 5689
+ 5672 0
+ 5671 4498
= 5691 5692
* 111 96
+ 5694 8
+ 5695 0
+ 5694 11
= 5696 5697
all 5698
spec 26 69 248
spec 5699 70 5700
spec 5693 20 5701
subst 5674 5676 5623 5690 5702
= 5668 4738
refl 5666
law 5705
subst 5704 68 71 248 5706
subst 5669 5670 5623 5703 5707
mulS 20 11
law 5709
subst 5665 5666 5623 5708 5710
* 96 0
= 5660 5712
addS 8 0
law 5714
refl 5621
law 5716
subst 5713 5079 12 5715 5717
subst 5661 5662 5623 5711 5718
intro 5719
gen 5720
mp 5626 5659 5721
gen 5722
gen 5723
mp 75 5620 5724
intro 5725
* 8 147
* 147 8
= 5727 5728
imp 65 5729
all 5730
* 0 1
= 5732 51
ind 65
= 5628 0
= 0 367
refl 51
law 5737
subst 5736 51 1 990 5738
mul0 0
law 5740
subst 5735 1 51 5739 5741
mp 5733 5734 5742
* 20 9
= 5744 0
+ 59 8
+ 69 20
= 5747 0
+ 64 8
* 9 20
= 0 5750
spec 62 0 248
spec 61 8 5752
refl 5728
law 5754
subst 5751 5728 5749 5753 5755
= 5747 45
refl 5746
law 5758
subst 5757 59 64 248 5759
subst 5748 5749 5728 5756 5760
mulS 8 0
law 5762
subst 5745 5746 5728 5761 5763
intro 5764
gen 5765
mp 5731 5743 5766
gen 5767
mp 67 5726 5768
intro 5769
* 9 147
+ 5727 147
= 5771 5772
imp 61 5773
all 5774
* 147 1
+ 5732 1
= 5776 5777
ind 61
* 9 1
= 5780 0
+ 5628 1
= 0 5782
add0 5732
law 5784
refl 5777
law 5786
subst 5783 5777 5732 5785 5787
= 0 5628
refl 5732
law 5790
subst 5789 5732 1 5741 5791
subst 2499 5732 5777 5788 5792
mul0 147
law 5794
subst 5781 1 5777 5793 5795
mp 5778 5779 5796
* 130 9
= 5798 0
+ 58 9
* 130 8
+ 5801 130
= 5802 0
+ 60 9
+ 69 8
+ 5805 130
= 5806 0
+ 60 8
s 5808
+ 5805 20
s 5810
= 5811 0
+ 5746 0
s 5813
+ 5747 8
s 5815
= 5816 0
+ 5746 147
+ 5747 9
= 5819 3459
= 0 5744
refl 5727
law 5822
subst 5821 5727 5746 5763 5823
refl 5818
law 5825
subst 5820 5746 5727 5824 5826
= 0 5819
addS 5746 0
law 5829
subst 5828 5818 5814 5830 5826
subst 5817 5818 5772 5827 5831
= 5811 147
+ 5805 0
+ 5637 8
= 5834 5835
+ 5671 8
+ 5837 0
+ 5679 8
= 5838 5839
all 5840
spec 32 59 248
spec 5841 0 5842
spec 5836 8 5843
refl 5809
law 5845
subst 5833 5808 5813 5844 5846
subst 5812 5814 5772 5832 5847
addS 60 8
law 5849
subst 5807 5809 5772 5848 5850
= 5802 5084
refl 5800
law 5853
subst 5852 58 60 248 5854
subst 5803 5804 5772 5851 5855
mulS 9 0
law 5857
subst 5799 5800 5772 5856 5858
intro 5859
gen 5860
mp 5775 5797 5861
gen 5862
mp 63 5770 5863
intro 5864
* 54 147
= 5866 147
imp 56 5867
all 5868
* 54 1
= 5870 1
ind 56
mul0 54
law 5873
mp 5871 5872 5874
* 54 9
= 5876 0
+ 55 54
+ 352 54
= 5879 0
+ 55 1
s 5881
+ 352 1
s 5883
= 5884 0
s 55
s 352
= 5887 147
refl 5886
law 5889
subst 5888 55 0 248 5890
= 5884 147
add0 55
law 5893
refl 5882
law 5895
subst 5892 5881 55 5894 5896
subst 5885 5886 147 5891 5897
addS 55 1
law 5899
subst 5880 5882 147 5898 5900
mulS 54 0
law 5902
subst 5877 5878 147 5901 5903
intro 5904
gen 5905
mp 5869 5875 5906
mp 57 5865 5907
intro 5908
* 1 147
= 5910 1
imp 52 5911
all 5912
* 1 1
= 5914 1
ind 52
mul0 1
law 5917
mp 5915 5916 5918
* 1 9
= 5920 0
+ 367 1
= 5922 0
add0 51
law 5924
subst 5923 51 1 248 5925
mulS 1 0
law 5927
subst 5921 843 1 5926 5928
intro 5929
gen 5930
mp 5913 5919 5931
mp 53 5909 5932
intro 5933
= 97 28
= 96 20
imp 5935 5936
= 112 11
imp 5938 1345
all 5939
spec 43 20 248
spec 5940 8 5941
spec 5937 0 5942
= 119 0
= 5185 0
subst 5945 16 11 4806 248
subst 5944 45 11 5946 5228
mp 39 5943 5947
intro 5948
gen 5949
gen 5950
gen 5951
mp 50 5934 5952
intro 5953
+ 20 147
= 5955 5079
imp 5956 40
imp 41 5957
all 5958
= 944 2
imp 5960 88
ind 41
subst 5562 2 0 2305 248
subst 200 944 0 5963 5099
intro 5964
mp 5961 5962 5965
= 5180 12
inj 28 11
law 5968
+ 96 9
= 5970 0
subst 5971 5079 12 5715 248
= 0 5970
addS 20 0
law 5974
refl 5955
law 5976
subst 5973 5955 5180 5975 5977
subst 5183 5955 12 5972 5978
mp 5967 5969 5979
mp 39 248 5980
intro 5981
intro 5982
gen 5983
mp 5959 5966 5984
gen 5985
gen 5986
mp 44 5954 5987
intro 5988
+ 96 21
= 5990 0
+ 201 8
= 5992 0
+ 20 97
= 2905 5994
spec 5361 20 5362
spec 5995 0 5996
= 5992 16
spec 5196 8 5197
refl 22
law 6000
subst 5998 21 1902 5999 6001
subst 5993 2900 34 5997 6002
= 0 5992
+ 96 28
= 2970 6005
= 5490 5404
all 6007
spec 26 20 248
spec 6008 8 6009
spec 6006 0 6010
subst 6004 22 23 6011 6001
subst 5991 22 34 6003 6012
gen 6013
gen 6014
gen 6015
mp 38 5989 6016
intro 6017
+ 20 16
+ 119 20
= 0 6020
spec 6008 0 6009
spec 5360 8 6022
refl 29
law 6024
subst 6021 29 6019 6023 6025
= 5990 97
refl 23
law 6028
subst 6027 11 16 5109 6029
subst 5991 6019 29 6026 6030
subst 5993 23 29 6031 6011
gen 6032
gen 6033
gen 6034
mp 33 6018 6035
intro 6036
+ 21 147
+ 20 5079
= 6038 6039
imp 24 6040
all 6041
+ 11 1
+ 8 2
= 6043 6044
ind 24
+ 21 1
= 6047 0
= 21 28
= 0 944
refl 2
law 6051
subst 6050 2 0 2305 6052
refl 11
law 6054
subst 6049 0 2 6053 6055
add0 11
law 6057
subst 6048 11 6044 6056 6058
mp 6045 6046 6059
+ 201 9
= 6061 0
s 22
s 5992
= 6064 0
s 23
s 5990
= 6067 0
+ 20 12
+ 96 5663
= 6070 97
= 0 5092
subst 6072 5079 12 5715 5149
refl 6069
law 6074
subst 6071 12 5079 6073 6075
= 0 6070
addS 20 11
law 6078
subst 6077 6069 6066 6079 6075
subst 6068 6069 6039 6076 6080
= 6064 147
refl 6063
law 6083
subst 6082 22 23 248 6084
subst 6065 6066 6039 6081 6085
addS 21 0
law 6087
subst 6062 6063 6039 6086 6088
intro 6089
gen 6090
mp 6042 6060 6091
gen 6092
gen 6093
mp 27 6037 6094
intro 6095
+ 147 8
= 5079 6097
imp 17 6098
all 6099
= 2 5
ind 17
= 0 938
refl 5
law 6104
subst 6103 5 0 4698 6105
subst 5560 0 5 6106 2305
mp 6101 6102 6107
= 5663 0
s 16
+ 9 20
= 0 6111
spec 14 0 248
spec 13 8 6113
refl 6097
law 6115
subst 6112 6097 6110 6114 6116
= 5663 147
refl 12
law 6119
subst 6118 11 16 248 6120
subst 6109 6110 6097 6117 6121
subst 5093 12 6097 6122 5715
intro 6123
gen 6124
mp 6100 6108 6125
gen 6126
mp 19 6096 6127
intro 6128
+ 9 147
s 5079
= 6130 6131
imp 13 6132
all 6133
+ 147 1
= 6135 4717
ind 13
+ 9 1
= 6138 0
subst 5046 0 2 6053 5068
add0 147
law 6141
subst 6139 147 4717 6140 6142
mp 6136 6137 6143
+ 130 9
= 6145 0
s 10
s 5094
= 6148 0
s 12
s 5663
= 6151 147
refl 6150
law 6153
subst 6152 12 5079 6073 6154
= 6148 147
refl 6147
law 6157
subst 6156 10 12 248 6158
subst 6149 6150 6131 6155 6159
addS 9 0
law 6161
subst 6146 6147 6131 6160 6162
intro 6163
gen 6164
mp 6134 6144 6165
gen 6166
mp 15 6129 6167
intro 6168
+ 1 147
= 6170 147
imp 6 6171
all 6172
ind 6
mp 376 6174 952
+ 1 9
= 6176 0
s 5
s 938
= 6179 147
refl 6178
law 6181
subst 6180 5 0 248 6182
addS 1 0
law 6184
subst 6177 6178 147 6183 6185
intro 6186
gen 6187
mp 6173 6175 6188
mp 7 6169 6189
intro 6190
gen 2305
mp 4 6191 6192"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → (((Nat.succ 0) + n3) = n2)) → ((((∀ n4 : Nat, (((n2 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → (((n2 = 0) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = (n1 + (Nat.succ 0))) → False)) → False)) → ((((∀ n4 : Nat, (((n2 + n4) = (n1 + (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n4 : Nat, ((n2 + n4) = (Nat.succ 0))) → (n3 = 0))) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (n0 + (Nat.succ 0)))) → (((n2 = 0) → False) → (((∃ n4 : Nat, ((n3 + n4) = n1)) → (∃ n4 : Nat, ((n2 + n4) = (n1 + (Nat.succ 0))))) ∧ ((∃ n4 : Nat, ((n2 + n4) = (n1 + (Nat.succ 0)))) → (∃ n4 : Nat, ((n3 + n4) = n1)))))))))))) :=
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
