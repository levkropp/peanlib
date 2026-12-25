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
= 25 10
imp 40 6
all 41
imp 42 6
+ 23 1
s 44
+ 45 2
= 46 4
imp 47 6
all 48
imp 49 6
imp 43 50
imp 50 43
imp 52 6
imp 51 53
imp 54 6
imp 39 55
imp 37 56
imp 30 57
imp 22 58
all 59
all 60
all 61
all 62"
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
s 241
+ 242 0
= 243 20
imp 244 83
all 245
imp 246 83
s 96
+ 248 0
= 249 8
imp 250 83
all 251
imp 252 83
imp 247 253
imp 253 247
hyp
= 209 20
imp 257 83
all 258
imp 259 83
= 209 8
imp 260 261
= 28 54
imp 263 83
all 264
imp 265 83
imp 266 145
= 28 241
imp 268 83
all 269
imp 270 83
imp 271 83
imp 105 83
= 10 96
imp 274 83
all 275
imp 276 83
imp 273 277
+ 20 54
spec 193 8 256
spec 278 279 280
+ 8 20
+ 282 241
s 283
+ 284 0
= 285 283
imp 286 83
all 287
imp 288 83
+ 16 279
spec 143 290 256
+ 54 8
+ 248 292
+ 293 20
+ 294 0
= 295 283
imp 296 83
all 297
imp 298 83
= 285 294
imp 300 83
all 301
imp 302 83
+ 20 96
+ 111 54
+ 304 305
s 306
+ 307 0
s 111
+ 54 20
+ 309 310
+ 311 96
= 308 312
imp 313 83
all 314
imp 315 83
+ 312 0
= 317 8
imp 318 83
all 319
imp 320 83
= 308 8
imp 322 83
all 323
imp 324 83
imp 321 325
imp 316 326
+ 96 111
+ 220 54
+ 328 329
s 330
+ 331 0
= 332 20
imp 333 83
all 334
imp 335 83
= 332 8
imp 337 83
all 338
imp 339 83
imp 92 340
imp 336 341
all 342
+ 130 209
+ 344 8
s 290
spec 109 346 256
spec 343 345 347
spec 327 290 348
+ 346 1
= 350 345
spec 301 1 256
+ 284 1
= 353 0
* 54 8
* 54 20
* 1 96
s 54
+ 357 358
+ 356 359
+ 355 360
+ 55 361
= 0 294
= 294 0
* 1 8
+ 365 360
+ 55 366
+ 357 1
+ 212 368
+ 355 369
+ 51 370
+ 367 371
+ 366 370
= 373 361
+ 54 1
= 375 54
* 54 96
* 1 111
+ 378 358
+ 377 379
+ 212 380
+ 378 1
+ 357 382
+ 356 383
+ 381 384
+ 356 380
= 385 386
+ 55 381
+ 51 384
+ 388 389
+ 55 386
= 390 391
imp 387 392
imp 376 393
* 54 111
* 1 220
+ 396 358
+ 395 397
+ 357 398
+ 396 1
+ 378 400
+ 377 401
+ 399 402
= 403 8
+ 55 399
+ 51 402
+ 405 406
+ 55 8
= 407 408
imp 404 409
imp 376 410
all 411
= 375 20
* 54 220
* 1 219
+ 415 358
+ 414 416
+ 378 417
+ 415 1
+ 396 419
+ 395 420
+ 418 421
= 422 8
+ 55 418
+ 51 421
+ 424 425
= 426 230
imp 423 427
imp 413 428
all 429
all 430
* 54 219
v n7
* 1 433
+ 434 358
+ 432 435
+ 396 436
+ 437 96
= 438 8
+ 55 437
+ 51 96
+ 440 441
= 442 230
imp 439 443
imp 413 444
all 445
all 446
all 447
+ 55 111
+ 449 441
= 450 230
imp 224 451
imp 413 452
all 453
all 454
all 455
all 456
+ 54 220
= 458 20
+ 449 228
= 460 230
imp 224 461
imp 459 462
all 463
all 464
all 465
all 466
all 467
spec 239 54 256
spec 468 1 469
spec 457 366 470
spec 448 370 471
spec 431 54 472
spec 412 361 473
spec 394 0 474
spec 3 54 256
mp 376 475 476
+ 360 369
= 478 360
+ 1 54
= 480 54
+ 380 383
= 482 380
+ 51 380
+ 55 383
+ 484 485
+ 55 380
= 486 487
imp 483 488
imp 481 489
+ 398 401
= 491 8
+ 51 398
+ 55 401
+ 493 494
= 495 408
imp 492 496
imp 481 497
all 498
= 480 20
+ 417 420
= 501 8
+ 51 417
+ 55 420
+ 503 504
= 505 230
imp 502 506
imp 500 507
all 508
all 509
+ 436 96
= 511 8
+ 51 436
+ 55 96
+ 513 514
= 515 230
imp 512 516
imp 500 517
all 518
all 519
all 520
+ 51 111
+ 522 514
= 523 230
imp 224 524
imp 500 525
all 526
all 527
all 528
all 529
+ 1 220
= 531 20
+ 522 228
= 533 230
imp 224 534
imp 532 535
all 536
all 537
all 538
all 539
all 540
spec 239 1 256
spec 541 54 542
spec 530 360 543
spec 521 369 544
spec 510 54 545
spec 499 360 546
spec 490 8 547
spec 6 54 256
mp 481 548 549
+ 359 368
= 551 359
+ 379 382
= 553 379
+ 55 379
+ 51 382
+ 555 556
= 557 555
imp 554 558
imp 376 559
+ 397 400
= 561 8
+ 55 397
+ 51 400
+ 563 564
= 565 408
imp 562 566
imp 376 567
all 568
+ 416 419
= 570 8
+ 55 416
+ 51 419
+ 572 573
= 574 230
imp 571 575
imp 413 576
all 577
all 578
+ 435 96
= 580 8
+ 55 435
+ 582 441
= 583 230
imp 581 584
imp 413 585
all 586
all 587
all 588
spec 457 359 470
spec 589 368 590
spec 579 54 591
spec 569 359 592
spec 560 20 593
mp 376 594 476
+ 358 1
= 596 358
+ 1 1
= 598 1
+ 51 358
+ 51 1
+ 600 601
= 602 600
imp 597 603
imp 599 604
= 596 8
+ 51 8
= 602 607
imp 606 608
imp 599 609
all 610
= 598 20
= 602 230
imp 606 613
imp 612 614
all 615
all 616
+ 358 96
= 618 8
+ 600 441
= 620 230
imp 619 621
imp 612 622
all 623
all 624
all 625
+ 522 441
= 627 230
imp 224 628
imp 612 629
all 630
all 631
all 632
all 633
spec 541 1 542
spec 634 358 635
spec 626 1 636
spec 617 1 637
spec 611 358 638
spec 605 96 639
spec 3 1 256
mp 599 640 641
spec 3 358 256
mp 597 642 643
mp 552 595 644
mp 479 550 645
mp 374 477 646
= 8 371
= 344 367
+ 355 381
= 293 650
+ 650 0
= 294 652
imp 200 653
imp 651 654
= 311 8
= 96 0
= 312 11
imp 657 658
imp 656 659
all 660
s 220
+ 54 96
+ 662 663
= 664 8
+ 664 20
= 666 11
imp 200 667
imp 665 668
all 669
all 670
spec 207 344 256
spec 671 8 672
spec 661 367 673
spec 655 371 674
= 293 0
+ 357 54
+ 356 677
+ 365 678
+ 51 679
+ 212 677
+ 365 681
+ 55 682
+ 680 683
+ 679 682
= 685 366
+ 378 54
+ 377 687
+ 212 688
+ 357 687
+ 212 690
+ 689 691
= 692 381
+ 51 689
+ 55 691
+ 694 695
= 696 388
imp 693 697
imp 481 698
+ 396 54
+ 395 700
+ 357 701
+ 378 700
+ 357 703
+ 702 704
= 705 8
+ 51 702
+ 55 704
+ 707 708
= 709 408
imp 706 710
imp 481 711
all 712
+ 415 54
+ 414 714
+ 378 715
+ 396 714
+ 378 717
+ 716 718
= 719 8
+ 51 716
+ 55 718
+ 721 722
= 723 230
imp 720 724
imp 500 725
all 726
all 727
+ 434 54
+ 432 729
+ 396 730
+ 731 96
= 732 8
+ 51 731
+ 734 514
= 735 230
imp 733 736
imp 500 737
all 738
all 739
all 740
spec 530 679 543
spec 741 682 742
spec 728 54 743
spec 713 366 744
spec 699 0 745
mp 481 746 549
+ 678 681
= 748 360
+ 688 690
= 750 380
+ 51 688
+ 51 690
+ 752 753
= 754 484
imp 751 755
imp 599 756
+ 701 703
= 758 8
+ 51 701
+ 51 703
+ 760 761
= 762 607
imp 759 763
imp 599 764
all 765
+ 715 717
= 767 8
+ 51 715
+ 51 717
+ 769 770
= 771 230
imp 768 772
imp 612 773
all 774
all 775
+ 730 96
= 777 8
+ 51 730
+ 779 441
= 780 230
imp 778 781
imp 612 782
all 783
all 784
all 785
spec 634 678 635
spec 786 681 787
spec 776 1 788
spec 766 360 789
spec 757 8 790
mp 599 791 641
+ 677 677
= 793 359
+ 687 687
= 795 379
+ 55 687
+ 51 687
+ 797 798
= 799 555
imp 796 800
imp 376 801
+ 700 700
= 803 8
+ 55 700
+ 51 700
+ 805 806
= 807 408
imp 804 808
imp 376 809
all 810
+ 714 714
= 812 8
+ 55 714
+ 51 714
+ 814 815
= 816 230
imp 813 817
imp 413 818
all 819
all 820
+ 729 96
= 822 8
+ 55 729
+ 824 441
= 825 230
imp 823 826
imp 413 827
all 828
all 829
all 830
spec 457 677 470
spec 831 677 832
spec 821 54 833
spec 811 359 834
spec 802 20 835
mp 376 836 476
+ 54 54
= 838 358
+ 51 54
+ 840 840
= 841 600
imp 839 842
imp 599 843
= 838 8
= 841 607
imp 845 846
imp 599 847
all 848
= 841 230
imp 845 850
imp 612 851
all 852
all 853
= 663 8
+ 840 441
= 856 230
imp 855 857
imp 612 858
all 859
all 860
all 861
spec 634 54 635
spec 862 54 863
spec 854 1 864
spec 849 358 865
spec 844 96 866
mp 599 867 641
= 838 0
s 375
= 870 147
refl 870
law 872
subst 871 375 54 476 873
addS 54 1
law 875
subst 869 870 358 874 876
mp 839 868 877
mp 794 837 878
mp 749 792 879
mp 686 747 880
= 209 683
= 130 680
+ 365 689
= 248 884
= 292 0
+ 884 0
= 293 887
imp 886 888
imp 885 889
= 309 8
= 310 0
= 311 11
imp 892 893
imp 891 894
all 895
= 662 8
+ 662 20
= 898 11
imp 200 899
imp 897 900
all 901
all 902
spec 207 130 256
spec 903 209 904
spec 896 680 905
spec 890 683 906
= 248 0
= 663 0
+ 51 682
+ 356 368
+ 365 911
+ 51 912
+ 910 913
+ 682 912
= 915 679
+ 377 382
+ 212 917
+ 691 918
= 919 689
+ 51 691
+ 51 918
+ 921 922
= 923 694
imp 920 924
imp 599 925
+ 395 400
+ 357 927
+ 704 928
= 929 8
+ 51 704
+ 51 928
+ 931 932
= 933 607
imp 930 934
imp 599 935
all 936
+ 414 419
+ 378 938
+ 718 939
= 940 8
+ 51 718
+ 51 939
+ 942 943
= 944 230
imp 941 945
imp 612 946
all 947
all 948
+ 415 729
+ 396 950
+ 951 96
= 952 8
+ 51 951
+ 954 441
= 955 230
imp 953 956
imp 612 957
all 958
all 959
all 960
spec 634 682 635
spec 961 912 962
spec 949 1 963
spec 937 679 964
spec 926 0 965
mp 599 966 641
+ 681 911
= 968 678
+ 690 917
= 970 688
+ 51 917
+ 753 972
= 973 752
imp 971 974
imp 599 975
+ 703 927
= 977 8
+ 51 927
+ 761 979
= 980 607
imp 978 981
imp 599 982
all 983
+ 717 938
= 985 8
+ 51 938
+ 770 987
= 988 230
imp 986 989
imp 612 990
all 991
all 992
+ 950 96
= 994 8
+ 51 950
+ 996 441
= 997 230
imp 995 998
imp 612 999
all 1000
all 1001
all 1002
spec 634 681 635
spec 1003 911 1004
spec 993 1 1005
spec 984 678 1006
spec 976 8 1007
mp 599 1008 641
+ 677 368
= 1010 677
+ 687 382
= 1012 687
+ 55 382
+ 798 1014
= 1015 797
imp 1013 1016
imp 481 1017
+ 700 400
= 1019 8
+ 55 400
+ 806 1021
= 1022 408
imp 1020 1023
imp 481 1024
all 1025
+ 714 419
= 1027 8
+ 55 419
+ 815 1029
= 1030 230
imp 1028 1031
imp 500 1032
all 1033
all 1034
+ 51 729
+ 1036 514
= 1037 230
imp 823 1038
imp 500 1039
all 1040
all 1041
all 1042
spec 530 677 543
spec 1043 368 1044
spec 1035 54 1045
spec 1026 677 1046
spec 1018 20 1047
mp 481 1048 549
+ 840 601
= 1050 840
imp 376 1051
imp 599 1052
= 375 8
= 1050 607
imp 1054 1055
imp 599 1056
all 1057
= 1050 230
imp 1054 1059
imp 612 1060
all 1061
all 1062
spec 862 1 863
spec 1063 1 1064
spec 1058 54 1065
spec 1053 96 1066
mp 599 1067 641
mp 376 1068 476
mp 1011 1049 1069
mp 969 1009 1070
mp 916 967 1071
= 20 913
= 54 910
+ 365 691
= 54 1075
+ 1075 0
= 663 1077
imp 657 1078
imp 1076 1079
= 54 8
= 111 0
+ 54 111
= 1083 11
imp 1082 1084
imp 1081 1085
all 1086
= 310 11
imp 200 1088
imp 1081 1089
all 1090
all 1091
spec 207 54 256
spec 1092 20 1093
spec 1087 910 1094
spec 1080 913 1095
= 54 682
= 54 0
+ 365 0
= 54 1099
imp 1098 1100
spec 217 0 256
spec 216 54 1102
spec 1101 682 1103
= 54 681
= 54 213
imp 1098 1106
+ 357 0
= 8 1108
imp 88 1109
all 1110
spec 217 8 256
spec 1111 54 1112
spec 1107 681 1113
= 54 677
= 54 1108
imp 1098 1116
+ 378 0
= 8 1118
imp 88 1119
all 1120
spec 217 20 256
spec 1121 54 1122
spec 1117 677 1123
= 54 54
= 54 1118
imp 1098 1126
+ 396 0
= 8 1128
imp 88 1129
all 1130
spec 217 96 256
spec 1131 54 1132
spec 1127 54 1133
refl 54
law 1135
mp 1125 1134 1136
mp 1115 1124 1137
mp 1105 1114 1138
mp 1097 1104 1139
mp 1074 1096 1140
+ 365 918
= 0 1142
= 1142 0
+ 1 20
spec 6 20 256
+ 1 912
+ 1 918
= 1148 5
= 918 0
+ 1 911
+ 1 917
= 1152 5
= 917 0
+ 20 1
add0 20
law 1156
+ 20 368
+ 96 382
= 1159 97
= 382 0
add0 1
law 1162
= 382 2
spec 52 96 256
refl 368
law 1166
subst 1164 357 1 1165 1167
subst 1161 598 1 1163 1168
refl 1158
law 1170
subst 1160 368 1 1169 1171
+ 0 382
= 917 1173
spec 56 20 256
refl 911
law 1176
subst 1174 356 20 1175 1177
subst 1154 1158 1155 1172 1178
subst 1154 1155 20 1157 1179
refl 1151
law 1181
subst 1153 911 20 1180 1182
+ 0 917
= 918 1184
spec 52 8 256
refl 912
law 1187
subst 1185 365 1 1186 1188
subst 1150 1151 1145 1183 1189
subst 1150 1145 20 1146 1190
refl 1147
law 1192
subst 1149 912 20 1191 1193
+ 0 918
= 1142 1195
spec 52 0 256
refl 913
law 1198
subst 1196 51 1 1197 1199
subst 1144 1147 1145 1194 1200
subst 1144 1145 20 1146 1201
subst 1143 913 20 1202 1199
mp 1073 1141 1203
subst 909 914 680 1072 1204
spec 210 20 256
subst 908 310 680 1205 1206
mp 883 907 1207
+ 365 369
+ 55 1209
+ 910 1210
+ 682 1209
= 1212 682
+ 212 383
+ 691 1214
= 1215 691
+ 55 1214
+ 921 1217
= 1218 695
imp 1216 1219
imp 481 1220
+ 357 401
+ 704 1222
= 1223 8
+ 55 1222
+ 931 1225
= 1226 408
imp 1224 1227
imp 481 1228
all 1229
+ 378 420
+ 718 1231
= 1232 8
+ 55 1231
+ 942 1234
= 1235 230
imp 1233 1236
imp 500 1237
all 1238
all 1239
+ 954 514
= 1241 230
imp 953 1242
imp 500 1243
all 1244
all 1245
all 1246
spec 530 682 543
spec 1247 1209 1248
spec 1240 54 1249
spec 1230 682 1250
spec 1221 0 1251
mp 481 1252 549
+ 681 369
= 1254 681
+ 690 383
= 1256 690
+ 51 383
+ 753 1258
= 1259 753
imp 1257 1260
imp 599 1261
+ 703 401
= 1263 8
+ 51 401
+ 761 1265
= 1266 607
imp 1264 1267
imp 599 1268
all 1269
+ 717 420
= 1271 8
+ 51 420
+ 770 1273
= 1274 230
imp 1272 1275
imp 612 1276
all 1277
all 1278
spec 1003 369 1004
spec 1279 1 1280
spec 1270 681 1281
spec 1262 8 1282
mp 599 1283 641
+ 798 556
= 1285 798
imp 1013 1286
imp 599 1287
+ 806 564
= 1289 607
imp 1020 1290
imp 599 1291
all 1292
+ 815 573
= 1294 230
imp 1028 1295
imp 612 1296
all 1297
all 1298
+ 1036 441
= 1300 230
imp 823 1301
imp 612 1302
all 1303
all 1304
all 1305
spec 634 677 635
spec 1306 368 1307
spec 1299 1 1308
spec 1293 677 1309
spec 1288 20 1310
mp 599 1311 641
mp 1011 1312 1069
mp 1255 1284 1313
mp 1213 1253 1314
= 0 1210
= 292 1077
imp 88 1317
imp 1076 1318
spec 1092 0 1093
spec 1091 910 1320
spec 1319 1210 1321
mp 1074 1322 1140
+ 355 1214
= 0 1324
= 1324 0
add0 0
law 1327
+ 0 1209
+ 8 1214
= 1330 11
= 1214 0
+ 1 369
+ 1 383
= 1334 5
= 383 0
+ 1 368
+ 1 382
= 1338 5
refl 1337
law 1340
subst 1339 368 1 1169 1341
= 383 1173
spec 52 20 256
refl 369
law 1345
subst 1343 212 1 1344 1346
subst 1336 1337 598 1342 1347
subst 1336 598 1 1163 1348
refl 1333
law 1350
subst 1335 369 1 1349 1351
+ 0 383
= 1214 1353
refl 1209
law 1355
subst 1354 365 1 1186 1356
subst 1332 1333 598 1352 1357
subst 1332 598 1 1163 1358
refl 1329
law 1360
subst 1331 1209 1 1359 1361
+ 0 1214
= 1324 1363
spec 56 0 256
refl 1210
law 1366
subst 1364 55 0 1365 1367
subst 1326 1329 2 1362 1368
subst 1326 2 0 1328 1369
subst 1325 1210 0 1370 1367
mp 1316 1323 1371
subst 886 1211 683 1315 1372
mp 882 1208 1373
subst 676 684 367 881 1374
mp 649 675 1375
+ 365 384
= 0 1377
= 1377 0
+ 1 8
spec 6 8 256
+ 1 370
+ 1 384
= 1383 5
= 384 0
+ 8 1
add0 8
law 1387
+ 8 369
+ 20 383
= 1390 28
refl 1389
law 1392
subst 1391 369 1 1349 1393
= 384 1353
spec 56 8 256
refl 370
law 1397
subst 1395 355 8 1396 1398
subst 1385 1389 1386 1394 1399
subst 1385 1386 8 1388 1400
refl 1382
law 1402
subst 1384 370 8 1401 1403
+ 0 384
= 1377 1405
refl 371
law 1407
subst 1406 51 1 1197 1408
subst 1379 1382 1380 1404 1409
subst 1379 1380 8 1381 1410
subst 1378 371 8 1411 1408
mp 648 1376 1412
subst 364 372 362 647 1413
refl 345
law 1415
subst 363 345 362 1414 1416
+ 51 1209
+ 362 1418
+ 361 1209
= 1420 361
+ 386 1214
= 1422 386
+ 51 1214
+ 391 1424
= 1425 391
imp 1423 1426
imp 376 1427
+ 377 398
+ 1429 1222
= 1430 8
+ 55 1429
+ 51 1222
+ 1432 1433
= 1434 408
imp 1431 1435
imp 376 1436
all 1437
+ 395 417
+ 1439 1231
= 1440 8
+ 55 1439
+ 51 1231
+ 1442 1443
= 1444 230
imp 1441 1445
imp 413 1446
all 1447
all 1448
+ 414 436
+ 1450 96
= 1451 8
+ 55 1450
+ 1453 441
= 1454 230
imp 1452 1455
imp 413 1456
all 1457
all 1458
all 1459
spec 457 361 470
spec 1460 1209 1461
spec 1449 54 1462
spec 1438 361 1463
spec 1428 0 1464
mp 376 1465 476
+ 487 1258
= 1467 487
imp 483 1468
imp 376 1469
+ 55 398
+ 1471 1265
= 1472 408
imp 492 1473
imp 376 1474
all 1475
+ 55 417
+ 1477 1273
= 1478 230
imp 502 1479
imp 413 1480
all 1481
all 1482
+ 55 436
+ 1484 441
= 1485 230
imp 512 1486
imp 413 1487
all 1488
all 1489
all 1490
spec 457 360 470
spec 1491 369 1492
spec 1483 54 1493
spec 1476 360 1494
spec 1470 8 1495
mp 376 1496 476
mp 479 1497 645
mp 1421 1466 1498
= 1 1418
= 346 362
+ 355 386
= 284 1502
= 1 0
+ 1502 0
= 353 1505
imp 1504 1506
imp 1503 1507
= 307 8
+ 307 1
= 1510 11
imp 1504 1511
imp 1509 1512
all 1513
= 331 8
+ 331 20
= 1516 11
imp 200 1517
imp 1515 1518
all 1519
all 1520
spec 207 346 256
spec 1521 1 1522
spec 1514 362 1523
spec 1508 1418 1524
= 284 0
+ 54 290
+ 54 283
= 1528 0
+ 355 678
+ 55 1530
+ 910 1531
+ 682 1530
= 1533 361
+ 356 688
+ 691 1535
= 1536 386
+ 55 1535
+ 921 1538
= 1539 391
imp 1537 1540
imp 481 1541
+ 377 701
+ 704 1543
= 1544 8
+ 55 1543
+ 931 1546
= 1547 408
imp 1545 1548
imp 481 1549
all 1550
+ 395 715
+ 718 1552
= 1553 8
+ 55 1552
+ 942 1555
= 1556 230
imp 1554 1557
imp 500 1558
all 1559
all 1560
spec 1247 1530 1248
spec 1561 54 1562
spec 1551 361 1563
spec 1542 0 1564
mp 481 1565 549
+ 681 678
= 1567 360
+ 690 688
= 1569 380
+ 55 688
+ 753 1571
= 1572 487
imp 1570 1573
imp 481 1574
+ 703 701
= 1576 8
+ 55 701
+ 761 1578
= 1579 408
imp 1577 1580
imp 481 1581
all 1582
+ 717 715
= 1584 8
+ 55 715
+ 770 1586
= 1587 230
imp 1585 1588
imp 500 1589
all 1590
all 1591
+ 996 514
= 1593 230
imp 995 1594
imp 500 1595
all 1596
all 1597
all 1598
spec 530 681 543
spec 1599 678 1600
spec 1592 54 1601
spec 1583 360 1602
spec 1575 8 1603
mp 481 1604 549
+ 798 797
= 1606 555
imp 796 1607
imp 481 1608
+ 806 805
= 1610 408
imp 804 1611
imp 481 1612
all 1613
+ 815 814
= 1615 230
imp 813 1616
imp 500 1617
all 1618
all 1619
spec 1043 677 1044
spec 1620 54 1621
spec 1614 359 1622
spec 1609 20 1623
mp 481 1624 549
mp 794 1625 878
mp 1568 1605 1626
mp 1534 1566 1627
= 290 1531
= 283 0
= 1528 1077
imp 1630 1631
imp 1076 1632
= 306 0
+ 54 306
= 1635 11
imp 1634 1636
imp 1081 1637
all 1638
spec 1092 290 1093
spec 1639 910 1640
spec 1633 1531 1641
mp 1074 1642 1140
+ 55 370
+ 1644 680
+ 370 679
= 1646 1530
+ 384 689
= 1648 1535
+ 55 384
+ 1650 694
= 1651 1538
imp 1649 1652
imp 376 1653
+ 402 702
= 1655 8
+ 55 402
+ 1657 707
= 1658 408
imp 1656 1659
imp 376 1660
all 1661
+ 421 716
= 1663 8
+ 55 421
+ 1665 721
= 1666 230
imp 1664 1667
imp 413 1668
all 1669
all 1670
+ 434 1
+ 415 1672
+ 414 1673
+ 1674 96
= 1675 8
+ 55 1674
+ 1677 441
= 1678 230
imp 1676 1679
imp 413 1680
all 1681
all 1682
all 1683
spec 457 370 470
spec 1684 679 1685
spec 1671 54 1686
spec 1662 1530 1687
spec 1654 0 1688
mp 376 1689 476
+ 369 678
= 1691 678
+ 383 688
= 1693 688
+ 485 752
= 1695 1571
imp 1694 1696
imp 376 1697
+ 401 701
= 1699 8
+ 494 760
= 1701 408
imp 1700 1702
imp 376 1703
all 1704
+ 420 715
= 1706 8
+ 504 769
= 1708 230
imp 1707 1709
imp 413 1710
all 1711
all 1712
+ 1673 96
= 1714 8
+ 55 1673
+ 1716 441
= 1717 230
imp 1715 1718
imp 413 1719
all 1720
all 1721
all 1722
spec 457 369 470
spec 1723 678 1724
spec 1713 54 1725
spec 1705 678 1726
spec 1698 8 1727
mp 376 1728 476
+ 368 677
= 1730 677
+ 382 687
= 1732 687
+ 556 797
= 1734 797
imp 1733 1735
imp 481 1736
+ 400 700
= 1738 8
+ 564 805
= 1740 408
imp 1739 1741
imp 481 1742
all 1743
+ 419 714
= 1745 8
+ 573 814
= 1747 230
imp 1746 1748
imp 500 1749
all 1750
all 1751
+ 1672 96
= 1753 8
+ 51 1672
+ 1755 514
= 1756 230
imp 1754 1757
imp 500 1758
all 1759
all 1760
all 1761
spec 530 368 543
spec 1762 677 1763
spec 1752 54 1764
spec 1744 677 1765
spec 1737 20 1766
mp 481 1767 549
+ 601 840
= 1769 840
imp 481 1770
imp 599 1771
= 480 8
= 1769 607
imp 1773 1774
imp 599 1775
all 1776
= 1769 230
imp 1773 1778
imp 612 1779
all 1780
all 1781
+ 1 96
= 1783 8
+ 601 441
= 1785 230
imp 1784 1786
imp 612 1787
all 1788
all 1789
all 1790
spec 634 1 635
spec 1791 54 1792
spec 1782 1 1793
spec 1777 54 1794
spec 1772 96 1795
mp 599 1796 641
mp 481 1797 549
mp 1731 1768 1798
mp 1692 1729 1799
mp 1647 1690 1800
= 279 680
= 16 1644
+ 355 384
= 282 1804
= 241 0
+ 1804 0
= 283 1807
imp 1806 1808
imp 1805 1809
= 304 8
= 305 0
= 306 11
imp 1812 1813
imp 1811 1814
all 1815
= 328 8
+ 328 20
= 1818 11
imp 200 1819
imp 1817 1820
all 1821
all 1822
spec 207 16 256
spec 1823 279 1824
spec 1816 1644 1825
spec 1810 680 1826
= 282 0
+ 1210 371
+ 1209 370
= 1830 370
+ 1214 384
= 1832 384
+ 1217 389
= 1834 1650
imp 1833 1835
imp 376 1836
+ 1222 402
= 1838 8
+ 1225 406
= 1840 408
imp 1839 1841
imp 376 1842
all 1843
+ 1231 421
= 1845 8
+ 1234 425
= 1847 230
imp 1846 1848
imp 413 1849
all 1850
all 1851
+ 396 1673
+ 1853 96
= 1854 8
+ 55 1853
+ 1856 441
= 1857 230
imp 1855 1858
imp 413 1859
all 1860
all 1861
all 1862
spec 457 1209 470
spec 1863 370 1864
spec 1852 54 1865
spec 1844 370 1866
spec 1837 0 1867
mp 376 1868 476
+ 369 369
= 1870 369
+ 383 383
= 1872 383
+ 1258 485
= 1874 485
imp 1873 1875
imp 481 1876
+ 401 401
= 1878 8
+ 1265 494
= 1880 408
imp 1879 1881
imp 481 1882
all 1883
+ 420 420
= 1885 8
+ 1273 504
= 1887 230
imp 1886 1888
imp 500 1889
all 1890
all 1891
+ 51 1673
+ 1893 514
= 1894 230
imp 1715 1895
imp 500 1896
all 1897
all 1898
all 1899
spec 530 369 543
spec 1900 369 1901
spec 1892 54 1902
spec 1884 369 1903
spec 1877 8 1904
mp 481 1905 549
+ 368 368
= 1907 368
+ 382 382
= 1909 382
+ 556 556
= 1911 556
imp 1910 1912
imp 599 1913
+ 400 400
= 1915 8
+ 564 564
= 1917 607
imp 1916 1918
imp 599 1919
all 1920
+ 419 419
= 1922 8
+ 573 573
= 1924 230
imp 1923 1925
imp 612 1926
all 1927
all 1928
+ 1755 441
= 1930 230
imp 1754 1931
imp 612 1932
all 1933
all 1934
all 1935
spec 634 368 635
spec 1936 368 1937
spec 1929 1 1938
spec 1921 368 1939
spec 1914 20 1940
mp 599 1941 641
+ 601 601
= 1943 601
imp 599 1944
imp 599 1945
= 598 8
= 1943 607
imp 1947 1948
imp 599 1949
all 1950
= 1943 230
imp 1947 1952
imp 612 1953
all 1954
all 1955
spec 1791 1 1792
spec 1956 1 1957
spec 1951 1 1958
spec 1946 96 1959
mp 599 1960 641
mp 599 1961 641
mp 1908 1942 1962
mp 1871 1906 1963
mp 1831 1869 1964
= 8 1324
+ 1324 0
= 282 1967
imp 200 1968
imp 1966 1969
= 304 11
imp 657 1971
imp 40 1972
all 1973
spec 207 0 256
spec 206 8 1975
spec 1974 1210 1976
spec 1970 371 1977
mp 1316 1978 1371
mp 648 1979 1412
subst 1828 1829 1644 1965 1980
mp 1803 1827 1981
+ 913 910
+ 912 682
= 1984 679
+ 918 691
= 1986 689
+ 922 921
= 1988 694
imp 1987 1989
imp 599 1990
+ 928 704
= 1992 8
+ 932 931
= 1994 607
imp 1993 1995
imp 599 1996
all 1997
+ 939 718
= 1999 8
+ 943 942
= 2001 230
imp 2000 2002
imp 612 2003
all 2004
all 2005
+ 432 1672
+ 396 2007
+ 2008 96
= 2009 8
+ 51 2008
+ 2011 441
= 2012 230
imp 2010 2013
imp 612 2014
all 2015
all 2016
all 2017
spec 634 912 635
spec 2018 682 2019
spec 2006 1 2020
spec 1998 679 2021
spec 1991 0 2022
mp 599 2023 641
+ 911 681
= 2025 678
+ 917 690
= 2027 688
+ 972 753
= 2029 752
imp 2028 2030
imp 599 2031
+ 927 703
= 2033 8
+ 979 761
= 2035 607
imp 2034 2036
imp 599 2037
all 2038
+ 938 717
= 2040 8
+ 987 770
= 2042 230
imp 2041 2043
imp 612 2044
all 2045
all 2046
+ 2007 96
= 2048 8
+ 51 2007
+ 2050 441
= 2051 230
imp 2049 2052
imp 612 2053
all 2054
all 2055
all 2056
spec 634 911 635
spec 2057 681 2058
spec 2047 1 2059
spec 2039 678 2060
spec 2032 8 2061
mp 599 2062 641
+ 1014 798
= 2064 797
imp 1733 2065
imp 376 2066
+ 1021 806
= 2068 408
imp 1739 2069
imp 376 2070
all 2071
+ 1029 815
= 2073 230
imp 1746 2074
imp 413 2075
all 2076
all 2077
+ 55 1672
+ 2079 441
= 2080 230
imp 1754 2081
imp 413 2082
all 2083
all 2084
all 2085
spec 457 368 470
spec 2086 677 2087
spec 2078 54 2088
spec 2072 677 2089
spec 2067 20 2090
mp 376 2091 476
mp 1731 2092 1798
mp 2026 2063 2093
mp 1985 2024 2094
= 96 1142
+ 1142 0
= 241 2097
imp 1098 2098
imp 2096 2099
= 111 8
= 305 11
imp 1098 2102
imp 2101 2103
all 2104
= 220 8
+ 220 20
= 2107 11
imp 200 2108
imp 2106 2109
all 2110
all 2111
spec 207 20 256
spec 2112 54 2113
spec 2105 913 2114
spec 2100 910 2115
mp 1073 2116 1203
mp 1074 2117 1140
subst 1806 1983 680 2095 2118
mp 1802 1982 2119
subst 1630 1645 1531 1801 2120
mp 1629 1643 2121
subst 1529 1532 362 1628 2122
spec 210 290 256
subst 1526 1527 362 2123 2124
mp 1501 1525 2125
= 1 1209
= 1 1099
imp 1504 2128
spec 216 1 1102
spec 2129 1209 2130
= 1 369
= 1 213
imp 1504 2133
spec 1111 1 1112
spec 2134 369 2135
= 1 368
= 1 1108
imp 1504 2138
spec 1121 1 1122
spec 2139 368 2140
= 1 1
= 1 1118
imp 1504 2143
spec 1131 1 1132
spec 2144 1 2145
refl 1
law 2147
mp 2142 2146 2148
mp 2137 2141 2149
mp 2132 2136 2150
mp 2127 2131 2151
mp 1500 2126 2152
subst 354 1419 362 1499 2153
subst 354 362 345 1417 2154
mp 351 352 2155
intro 2156
mp 303 349 2157
+ 293 0
= 2159 282
imp 2160 83
all 2161
imp 2162 83
+ 311 0
= 2164 304
imp 2165 83
all 2166
imp 2167 83
+ 304 8
= 317 2169
imp 2170 83
all 2171
imp 2172 83
imp 105 2173
imp 2168 2174
+ 664 0
= 2176 328
imp 2177 83
all 2178
imp 2179 83
+ 666 0
+ 328 8
= 2181 2182
imp 2183 83
all 2184
imp 2185 83
imp 92 2186
imp 2180 2187
all 2188
s 219
+ 2190 1083
+ 2191 0
= 2192 96
imp 2193 83
all 2194
imp 2195 83
+ 2191 20
+ 2197 0
= 2198 119
imp 2199 83
all 2200
imp 2201 83
imp 92 2202
imp 2196 2203
all 2204
all 2205
spec 128 344 256
spec 2206 16 2207
spec 2189 8 2208
spec 2175 279 2209
+ 292 0
= 2211 20
imp 2212 83
all 2213
imp 2214 83
+ 309 0
= 2216 20
imp 2217 83
all 2218
imp 2219 83
+ 310 0
= 2221 8
imp 2222 83
all 2223
imp 2224 83
= 2164 21
imp 2226 83
all 2227
imp 2228 83
imp 2225 2229
imp 2220 2230
+ 662 0
= 2232 96
imp 2233 83
all 2234
imp 2235 83
+ 898 0
= 2237 119
imp 2238 83
all 2239
imp 2240 83
imp 92 2241
imp 2236 2242
all 2243
+ 2190 0
= 2245 96
imp 2246 83
all 2247
imp 2248 83
+ 2190 20
+ 2250 0
= 2251 119
imp 2252 83
all 2253
imp 2254 83
imp 92 2255
imp 2249 2256
all 2257
all 2258
spec 128 130 256
spec 2259 0 2260
spec 2244 209 2261
spec 2231 8 2262
mp 253 2263 256
imp 886 2225
spec 94 209 256
spec 2265 8 2266
mp 261 2267 256
mp 2215 2264 2268
mp 2163 2210 2269
mp 271 2270 256
mp 299 2158 2271
mp 289 291 2272
intro 2273
mp 272 281 2274
intro 2275
= 131 54
imp 2277 83
all 2278
imp 2279 83
imp 2280 83
imp 253 83
imp 2282 183
spec 197 8 256
spec 2283 54 2284
+ 21 54
s 2286
+ 2287 0
= 2288 2286
imp 2289 83
all 2290
imp 2291 83
+ 11 54
spec 143 2293 256
+ 8 248
+ 2295 130
+ 2296 0
= 2297 2286
imp 2298 83
all 2299
imp 2300 83
= 2288 2296
imp 2302 83
all 2303
imp 2304 83
+ 201 54
s 2306
+ 2307 0
+ 20 309
+ 2309 248
= 2308 2310
imp 2311 83
all 2312
imp 2313 83
+ 2310 0
= 2315 8
imp 2316 83
all 2317
imp 2318 83
= 2308 8
imp 2320 83
all 2321
imp 2322 83
imp 2319 2323
imp 2314 2324
+ 223 54
s 2326
+ 2327 0
= 2328 20
imp 2329 83
all 2330
imp 2331 83
= 2328 8
imp 2333 83
all 2334
imp 2335 83
imp 92 2336
imp 2332 2337
all 2338
+ 0 130
+ 2340 9
s 2293
spec 109 2342 256
spec 2339 2341 2343
spec 2325 2293 2344
+ 2342 20
= 2346 2341
spec 2303 20 256
+ 2287 96
= 2349 0
= 0 2296
= 2296 0
+ 55 679
+ 355 681
+ 51 2354
+ 2353 2355
+ 679 2354
= 2357 361
+ 356 690
+ 689 2359
= 2360 386
+ 55 689
+ 51 2359
+ 2362 2363
= 2364 391
imp 2361 2365
imp 376 2366
+ 377 703
+ 702 2368
= 2369 8
+ 55 702
+ 51 2368
+ 2371 2372
= 2373 408
imp 2370 2374
imp 376 2375
all 2376
+ 395 717
+ 716 2378
= 2379 8
+ 55 716
+ 51 2378
+ 2381 2382
= 2383 230
imp 2380 2384
imp 413 2385
all 2386
all 2387
+ 55 731
+ 2389 441
= 2390 230
imp 733 2391
imp 413 2392
all 2393
all 2394
all 2395
spec 457 679 470
spec 2396 2354 2397
spec 2388 54 2398
spec 2377 361 2399
spec 2367 0 2400
mp 376 2401 476
+ 55 690
+ 752 2403
= 2404 487
imp 751 2405
imp 481 2406
+ 55 703
+ 760 2408
= 2409 408
imp 759 2410
imp 481 2411
all 2412
+ 55 717
+ 769 2414
= 2415 230
imp 768 2416
imp 500 2417
all 2418
all 2419
+ 779 514
= 2421 230
imp 778 2422
imp 500 2423
all 2424
all 2425
all 2426
spec 530 678 543
spec 2427 681 2428
spec 2420 54 2429
spec 2413 360 2430
spec 2407 8 2431
mp 481 2432 549
mp 749 2433 879
mp 2358 2402 2434
= 9 2355
= 2340 2353
+ 355 689
= 2295 2438
= 130 0
+ 2438 0
= 2296 2441
imp 2440 2442
imp 2439 2443
= 2309 8
= 2310 11
imp 908 2446
imp 2445 2447
all 2448
+ 96 662
= 2450 8
+ 2450 20
= 2452 11
imp 200 2453
imp 2451 2454
all 2455
all 2456
spec 207 2340 256
spec 2457 9 2458
spec 2449 2353 2459
spec 2444 2355 2460
= 2295 0
+ 1210 680
+ 1209 679
= 2464 679
+ 1214 689
= 2466 689
+ 1217 694
= 2468 2362
imp 2467 2469
imp 376 2470
+ 1222 702
= 2472 8
+ 1225 707
= 2474 408
imp 2473 2475
imp 376 2476
all 2477
+ 1231 716
= 2479 8
+ 1234 721
= 2481 230
imp 2480 2482
imp 413 2483
all 2484
all 2485
spec 1863 679 1864
spec 2486 54 2487
spec 2478 679 2488
spec 2471 0 2489
mp 376 2490 476
+ 1258 752
= 2492 752
imp 1694 2493
imp 599 2494
+ 1265 760
= 2496 607
imp 1700 2497
imp 599 2498
all 2499
+ 1273 769
= 2501 230
imp 1707 2502
imp 612 2503
all 2504
all 2505
+ 1893 441
= 2507 230
imp 1715 2508
imp 612 2509
all 2510
all 2511
all 2512
spec 634 369 635
spec 2513 678 2514
spec 2506 1 2515
spec 2500 678 2516
spec 2495 8 2517
mp 599 2518 641
mp 1692 2519 1799
mp 2465 2491 2520
= 2295 1967
imp 908 2522
imp 1966 2523
= 309 0
= 2309 11
imp 2525 2526
imp 40 2527
all 2528
spec 206 130 1975
spec 2529 1210 2530
spec 2524 680 2531
mp 1316 2532 1371
mp 883 2533 1207
subst 2462 2463 2353 2521 2534
mp 2437 2461 2535
+ 910 371
+ 682 370
= 2538 2354
+ 691 384
= 2540 2359
+ 921 389
= 2542 2363
imp 2541 2543
imp 599 2544
+ 704 402
= 2546 8
+ 931 406
= 2548 607
imp 2547 2549
imp 599 2550
all 2551
+ 718 421
= 2553 8
+ 942 425
= 2555 230
imp 2554 2556
imp 612 2557
all 2558
all 2559
spec 961 370 962
spec 2560 1 2561
spec 2552 2354 2562
spec 2545 0 2563
mp 599 2564 641
+ 753 485
= 2566 2403
imp 1257 2567
imp 481 2568
+ 761 494
= 2570 408
imp 1264 2571
imp 481 2572
all 2573
+ 770 504
= 2575 230
imp 1272 2576
imp 500 2577
all 2578
all 2579
spec 1599 369 1600
spec 2580 54 2581
spec 2574 681 2582
spec 2569 8 2583
mp 481 2584 549
mp 1255 2585 1313
mp 2539 2565 2586
= 310 1077
imp 200 2588
imp 1076 2589
= 663 11
imp 657 2591
imp 1081 2592
all 2593
spec 1092 8 1093
spec 2594 910 2595
spec 2590 371 2596
mp 1074 2597 1140
mp 648 2598 1412
subst 892 2537 2355 2587 2599
spec 210 8 256
subst 2440 292 2355 2600 2601
mp 2436 2536 2602
subst 2352 2356 362 2435 2603
refl 2341
law 2605
subst 2351 2341 362 2604 2606
+ 212 359
+ 355 2608
+ 55 2609
+ 2610 913
+ 2609 912
= 2612 361
+ 357 379
+ 356 2614
+ 2615 918
= 2616 386
+ 55 2615
+ 2618 922
= 2619 391
imp 2617 2620
imp 376 2621
+ 378 397
+ 377 2623
+ 2624 928
= 2625 8
+ 55 2624
+ 2627 932
= 2628 408
imp 2626 2629
imp 376 2630
all 2631
+ 396 416
+ 395 2633
+ 2634 939
= 2635 8
+ 55 2634
+ 2637 943
= 2638 230
imp 2636 2639
imp 413 2640
all 2641
all 2642
+ 415 435
+ 414 2644
+ 2645 96
= 2646 8
+ 55 2645
+ 2648 441
= 2649 230
imp 2647 2650
imp 413 2651
all 2652
all 2653
all 2654
spec 457 2609 470
spec 2655 912 2656
spec 2643 54 2657
spec 2632 361 2658
spec 2622 0 2659
mp 376 2660 476
+ 2608 911
= 2662 360
+ 2614 917
= 2664 380
+ 55 2614
+ 2666 972
= 2667 487
imp 2665 2668
imp 376 2669
+ 2623 927
= 2671 8
+ 55 2623
+ 2673 979
= 2674 408
imp 2672 2675
imp 376 2676
all 2677
+ 2633 938
= 2679 8
+ 55 2633
+ 2681 987
= 2682 230
imp 2680 2683
imp 413 2684
all 2685
all 2686
+ 2644 96
= 2688 8
+ 55 2644
+ 2690 441
= 2691 230
imp 2689 2692
imp 413 2693
all 2694
all 2695
all 2696
spec 457 2608 470
spec 2697 911 2698
spec 2687 54 2699
spec 2678 360 2700
spec 2670 8 2701
mp 376 2702 476
+ 51 379
+ 2704 1014
= 2705 555
imp 554 2706
imp 481 2707
+ 51 397
+ 2709 1021
= 2710 408
imp 562 2711
imp 481 2712
all 2713
+ 51 416
+ 2715 1029
= 2716 230
imp 571 2717
imp 500 2718
all 2719
all 2720
+ 51 435
+ 2722 514
= 2723 230
imp 581 2724
imp 500 2725
all 2726
all 2727
all 2728
spec 530 359 543
spec 2729 368 2730
spec 2721 54 2731
spec 2714 359 2732
spec 2708 20 2733
mp 481 2734 549
mp 552 2735 644
mp 2663 2703 2736
mp 2613 2661 2737
= 2342 2610
+ 355 2615
= 2287 2740
+ 2740 0
= 2349 2742
imp 657 2743
imp 2741 2744
= 2307 8
+ 2307 111
= 2747 11
imp 1082 2748
imp 2746 2749
all 2750
= 2327 8
+ 2327 20
= 2753 11
imp 200 2754
imp 2752 2755
all 2756
all 2757
spec 207 2342 256
spec 2758 20 2759
spec 2751 2610 2760
spec 2745 913 2761
= 2287 0
+ 54 2293
+ 54 2286
= 2765 0
+ 55 2354
+ 910 2767
+ 682 2354
= 2769 2609
+ 691 2359
= 2771 2615
+ 55 2359
+ 921 2773
= 2774 2618
imp 2772 2775
imp 481 2776
+ 704 2368
= 2778 8
+ 55 2368
+ 931 2780
= 2781 408
imp 2779 2782
imp 481 2783
all 2784
+ 718 2378
= 2786 8
+ 55 2378
+ 942 2788
= 2789 230
imp 2787 2790
imp 500 2791
all 2792
all 2793
spec 1247 2354 1248
spec 2794 54 2795
spec 2785 2609 2796
spec 2777 0 2797
mp 481 2798 549
+ 681 681
= 2800 2608
+ 690 690
= 2802 2614
+ 753 2403
= 2804 2666
imp 2803 2805
imp 481 2806
+ 703 703
= 2808 8
+ 761 2408
= 2810 408
imp 2809 2811
imp 481 2812
all 2813
+ 717 717
= 2815 8
+ 770 2414
= 2817 230
imp 2816 2818
imp 500 2819
all 2820
all 2821
spec 1599 681 1600
spec 2822 54 2823
spec 2814 2608 2824
spec 2807 8 2825
mp 481 2826 549
+ 798 798
= 2828 2704
imp 796 2829
imp 599 2830
+ 806 806
= 2832 607
imp 804 2833
imp 599 2834
all 2835
+ 815 815
= 2837 230
imp 813 2838
imp 612 2839
all 2840
all 2841
spec 1306 677 1307
spec 2842 1 2843
spec 2836 359 2844
spec 2831 20 2845
mp 599 2846 641
mp 794 2847 878
mp 2801 2827 2848
mp 2770 2799 2849
= 2293 2767
= 2286 0
= 2765 1077
imp 2852 2853
imp 1076 2854
= 2306 0
+ 54 2306
= 2857 11
imp 2856 2858
imp 1081 2859
all 2860
spec 1092 2293 1093
spec 2861 910 2862
spec 2855 2767 2863
mp 1074 2864 1140
+ 1644 910
+ 370 682
= 2867 2354
+ 384 691
= 2869 2359
+ 1650 921
= 2871 2773
imp 2870 2872
imp 376 2873
+ 402 704
= 2875 8
+ 1657 931
= 2877 408
imp 2876 2878
imp 376 2879
all 2880
+ 421 718
= 2882 8
+ 1665 942
= 2884 230
imp 2883 2885
imp 413 2886
all 2887
all 2888
spec 1684 682 1685
spec 2889 54 2890
spec 2881 2354 2891
spec 2874 0 2892
mp 376 2893 476
+ 369 681
= 2895 681
+ 383 690
= 2897 690
+ 485 753
= 2899 2403
imp 2898 2900
imp 376 2901
+ 401 703
= 2903 8
+ 494 761
= 2905 408
imp 2904 2906
imp 376 2907
all 2908
+ 420 717
= 2910 8
+ 504 770
= 2912 230
imp 2911 2913
imp 413 2914
all 2915
all 2916
spec 1723 681 1724
spec 2917 54 2918
spec 2909 681 2919
spec 2902 8 2920
mp 376 2921 476
+ 556 798
= 2923 798
imp 1733 2924
imp 599 2925
+ 564 806
= 2927 607
imp 1739 2928
imp 599 2929
all 2930
+ 573 815
= 2932 230
imp 1746 2933
imp 612 2934
all 2935
all 2936
spec 1936 677 1937
spec 2937 1 2938
spec 2931 677 2939
spec 2926 20 2940
mp 599 2941 641
mp 1731 2942 1798
mp 2896 2922 2943
mp 2868 2894 2944
= 11 1644
= 21 1804
= 2286 1807
imp 1098 2948
imp 2947 2949
= 201 8
= 2306 11
imp 1098 2952
imp 2951 2953
all 2954
+ 223 20
= 2956 11
imp 200 2957
imp 224 2958
all 2959
all 2960
spec 207 11 256
spec 2961 54 2962
spec 2955 1644 2963
spec 2950 910 2964
= 21 0
+ 371 1210
+ 370 1209
= 2968 370
+ 384 1214
= 2970 384
+ 389 1217
= 2972 1650
imp 2971 2973
imp 481 2974
+ 402 1222
= 2976 8
+ 406 1225
= 2978 408
imp 2977 2979
imp 481 2980
all 2981
+ 421 1231
= 2983 8
+ 425 1234
= 2985 230
imp 2984 2986
imp 500 2987
all 2988
all 2989
+ 51 1674
+ 2991 514
= 2992 230
imp 1676 2993
imp 500 2994
all 2995
all 2996
all 2997
spec 530 370 543
spec 2998 1209 2999
spec 2990 54 3000
spec 2982 370 3001
spec 2975 0 3002
mp 481 3003 549
+ 485 1258
= 3005 485
imp 1873 3006
imp 376 3007
+ 494 1265
= 3009 408
imp 1879 3010
imp 376 3011
all 3012
+ 504 1273
= 3014 230
imp 1886 3015
imp 413 3016
all 3017
all 3018
spec 1723 369 1724
spec 3019 54 3020
spec 3013 369 3021
spec 3008 8 3022
mp 376 3023 476
mp 1871 3024 1963
mp 2969 3004 3025
= 20 1377
+ 1377 0
= 21 3028
imp 88 3029
imp 3027 3030
= 117 11
imp 200 3032
imp 2101 3033
all 3034
all 3035
spec 207 8 256
spec 3036 0 3037
spec 205 371 3038
spec 3031 1210 3039
mp 648 3040 1412
mp 1316 3041 1371
subst 2966 2967 1644 3026 3042
mp 2946 2965 3043
mp 1074 3044 1140
subst 2852 2866 2767 2945 3045
mp 2851 2865 3046
subst 2766 2768 2610 2850 3047
spec 210 2293 256
subst 2763 2764 2610 3048 3049
mp 2739 2762 3050
mp 1073 3051 1203
subst 2350 2611 362 2738 3052
subst 2350 362 2341 2607 3053
mp 2347 2348 3054
intro 3055
mp 2305 2345 3056
+ 2295 0
= 3058 21
imp 3059 83
all 3060
imp 3061 83
+ 2309 0
= 3063 201
imp 3064 83
all 3065
imp 3066 83
+ 201 8
= 2315 3068
imp 3069 83
all 3070
imp 3071 83
imp 253 3072
imp 3067 3073
+ 2450 0
= 3075 223
imp 3076 83
all 3077
imp 3078 83
+ 2452 0
+ 223 8
= 3080 3081
imp 3082 83
all 3083
imp 3084 83
imp 92 3085
imp 3079 3086
all 3087
+ 111 2190
+ 3089 0
= 3090 96
imp 3091 83
all 3092
imp 3093 83
+ 3089 20
+ 3095 0
= 3096 119
imp 3097 83
all 3098
imp 3099 83
imp 92 3100
imp 3094 3101
all 3102
all 3103
spec 128 2340 256
spec 3104 11 3105
spec 3088 9 3106
spec 3074 54 3107
= 2216 8
imp 3109 83
all 3110
imp 3111 83
= 3063 119
imp 3113 83
all 3114
imp 3115 83
imp 3112 3116
imp 174 3117
= 97 111
imp 3119 83
all 3120
imp 3121 83
+ 201 0
+ 111 8
= 3123 3124
imp 3125 83
all 3126
imp 3127 83
imp 92 3128
imp 3122 3129
all 3130
spec 128 0 256
spec 127 8 3132
spec 3131 130 3133
spec 3118 0 3134
mp 158 3135 256
mp 253 3136 256
mp 3062 3108 3137
mp 2280 3138 256
mp 2301 3057 3139
mp 2292 2294 3140
intro 3141
mp 2281 2285 3142
mp 260 256 3143
mp 261 2276 3144
intro 3145
imp 267 83
imp 262 3147
mp 267 256 256
intro 3149
intro 3150
mp 3148 256 3151
intro 3152
dne 3153
mp 267 3146 3154
intro 3155
mp 262 256 256
intro 3157
intro 3158
mp 3148 256 3159
intro 3160
dne 3161
mp 262 3156 3162
intro 3163
mp 255 256 3164
imp 183 83
spec 193 0 256
spec 192 20 3167
+ 20 292
+ 3169 96
s 3170
+ 3171 0
= 3172 3170
imp 3173 83
all 3174
imp 3175 83
+ 8 209
+ 3177 20
spec 143 3178 256
+ 242 20
+ 3180 8
+ 3181 0
= 3182 3170
imp 3183 83
all 3184
imp 3185 83
= 3172 3181
imp 3187 83
all 3188
imp 3189 83
+ 96 310
+ 3191 111
s 3192
+ 3193 0
s 305
+ 3195 96
+ 3196 20
= 3194 3197
imp 3198 83
all 3199
imp 3200 83
+ 3197 0
= 3202 8
imp 3203 83
all 3204
imp 3205 83
= 3194 8
imp 3207 83
all 3208
imp 3209 83
imp 3206 3210
imp 3201 3211
+ 111 663
+ 3213 220
s 3214
+ 3215 0
= 3216 20
imp 3217 83
all 3218
imp 3219 83
= 3216 8
imp 3221 83
all 3222
imp 3223 83
imp 92 3224
imp 3220 3225
all 3226
s 279
+ 3228 8
+ 3229 0
s 3178
spec 109 3231 256
spec 3227 3230 3232
spec 3212 3178 3233
+ 3231 1
= 3235 3230
spec 3188 1 256
+ 3171 1
= 3238 0
= 0 3181
= 3181 0
+ 51 361
+ 3242 1210
+ 51 386
+ 3244 1217
= 3245 391
imp 1423 3246
imp 481 3247
+ 51 1429
+ 3249 1225
= 3250 408
imp 1431 3251
imp 481 3252
all 3253
+ 51 1439
+ 3255 1234
= 3256 230
imp 1441 3257
imp 500 3258
all 3259
all 3260
+ 51 1450
+ 3262 514
= 3263 230
imp 1452 3264
imp 500 3265
all 3266
all 3267
all 3268
spec 530 361 543
spec 3269 1209 3270
spec 3261 54 3271
spec 3254 361 3272
spec 3248 0 3273
mp 481 3274 549
mp 1421 3275 1498
= 3229 3242
+ 365 386
= 3180 3278
+ 3278 0
= 3181 3280
imp 88 3281
imp 3279 3282
= 3196 8
= 3197 11
imp 200 3285
imp 3284 3286
all 3287
s 329
+ 3289 111
= 3290 8
+ 3290 20
= 3292 11
imp 200 3293
imp 3291 3294
all 3295
all 3296
spec 207 3229 256
spec 3297 0 3298
spec 3288 3242 3299
spec 3283 1210 3300
= 3180 0
+ 51 366
+ 3303 371
+ 51 381
+ 3305 389
= 3306 3244
imp 387 3307
imp 599 3308
+ 51 399
+ 3310 406
= 3311 607
imp 404 3312
imp 599 3313
all 3314
+ 51 418
+ 3316 425
= 3317 230
imp 423 3318
imp 612 3319
all 3320
all 3321
+ 51 437
+ 3323 441
= 3324 230
imp 439 3325
imp 612 3326
all 3327
all 3328
all 3329
spec 634 366 635
spec 3330 370 3331
spec 3322 1 3332
spec 3315 361 3333
spec 3309 0 3334
mp 599 3335 641
mp 374 3336 646
= 3228 3303
+ 365 381
= 242 3339
+ 3339 0
= 3180 3341
imp 200 3342
imp 3340 3343
= 3195 8
= 3196 11
imp 657 3346
imp 3345 3347
all 3348
= 3289 8
+ 3289 20
= 3351 11
imp 200 3352
imp 3350 3353
all 3354
all 3355
spec 207 3228 256
spec 3356 8 3357
spec 3349 3303 3358
spec 3344 371 3359
= 242 0
+ 54 279
+ 54 241
= 3363 0
+ 910 680
+ 682 679
= 3366 366
+ 691 689
= 3368 381
+ 921 694
= 3370 3305
imp 3369 3371
imp 599 3372
+ 704 702
= 3374 8
+ 931 707
= 3376 607
imp 3375 3377
imp 599 3378
all 3379
+ 718 716
= 3381 8
+ 942 721
= 3383 230
imp 3382 3384
imp 612 3385
all 3386
all 3387
spec 961 679 962
spec 3388 1 3389
spec 3380 366 3390
spec 3373 0 3391
mp 599 3392 641
+ 753 752
= 3394 484
imp 1570 3395
imp 599 3396
+ 761 760
= 3398 607
imp 1577 3399
imp 599 3400
all 3401
+ 770 769
= 3403 230
imp 1585 3404
imp 612 3405
all 3406
all 3407
spec 1003 678 1004
spec 3408 1 3409
spec 3402 360 3410
spec 3397 8 3411
mp 599 3412 641
mp 1568 3413 1626
mp 3367 3393 3414
= 3363 1077
imp 1806 3416
imp 1076 3417
+ 54 305
= 3419 11
imp 1812 3420
imp 1081 3421
all 3422
spec 1092 279 1093
spec 3423 910 3424
spec 3418 680 3425
mp 1074 3426 1140
mp 1802 3427 2119
subst 3364 3365 3303 3415 3428
spec 210 279 256
subst 3361 3362 3303 3429 3430
mp 3338 3360 3431
mp 648 3432 1412
subst 3302 3304 3242 3337 3433
mp 3277 3301 3434
mp 1316 3435 1371
subst 3241 3243 362 3276 3436
refl 3230
law 3438
subst 3240 3230 362 3437 3439
= 3231 362
= 3171 1502
= 3238 1505
imp 1504 3443
imp 3442 3444
= 3193 8
+ 3193 1
= 3447 11
imp 1504 3448
imp 3446 3449
all 3450
= 3215 8
+ 3215 20
= 3453 11
imp 200 3454
imp 3452 3455
all 3456
all 3457
spec 207 3231 256
spec 3458 1 3459
spec 3451 362 3460
spec 3445 1418 3461
= 3171 0
+ 54 3178
+ 54 3170
= 3465 0
= 3178 1531
= 3170 0
= 3465 1077
imp 3468 3469
imp 1076 3470
= 3192 0
+ 54 3192
= 3473 11
imp 3472 3474
imp 1081 3475
all 3476
spec 1092 3178 1093
spec 3477 910 3478
spec 3471 1531 3479
mp 1074 3480 1140
+ 2767 913
+ 2354 912
= 3483 1530
+ 2359 918
= 3485 1535
+ 2773 922
= 3487 1538
imp 3486 3488
imp 376 3489
+ 2368 928
= 3491 8
+ 2780 932
= 3493 408
imp 3492 3494
imp 376 3495
all 3496
+ 2378 939
= 3498 8
+ 2788 943
= 3500 230
imp 3499 3501
imp 413 3502
all 3503
all 3504
+ 414 950
+ 3506 96
= 3507 8
+ 55 3506
+ 3509 441
= 3510 230
imp 3508 3511
imp 413 3512
all 3513
all 3514
all 3515
spec 457 2354 470
spec 3516 912 3517
spec 3505 54 3518
spec 3497 1530 3519
spec 3490 0 3520
mp 376 3521 476
+ 2403 972
= 3523 1571
imp 971 3524
imp 376 3525
+ 2408 979
= 3527 408
imp 978 3528
imp 376 3529
all 3530
+ 2414 987
= 3532 230
imp 986 3533
imp 413 3534
all 3535
all 3536
+ 55 950
+ 3538 441
= 3539 230
imp 995 3540
imp 413 3541
all 3542
all 3543
all 3544
spec 457 681 470
spec 3545 911 3546
spec 3537 54 3547
spec 3531 678 3548
spec 3526 8 3549
mp 376 3550 476
mp 969 3551 1070
mp 3484 3522 3552
= 3177 2767
+ 355 2359
= 3169 3555
+ 3555 0
= 3170 3557
imp 657 3558
imp 3556 3559
= 3191 8
= 3192 11
imp 1082 3562
imp 3561 3563
all 3564
= 3213 8
+ 3213 20
= 3567 11
imp 200 3568
imp 3566 3569
all 3570
all 3571
spec 207 3177 256
spec 3572 20 3573
spec 3565 2767 3574
spec 3560 913 3575
= 3169 0
+ 371 683
+ 389 695
= 3579 2773
imp 2870 3580
imp 481 3581
+ 406 708
= 3583 408
imp 2876 3584
imp 481 3585
all 3586
+ 425 722
= 3588 230
imp 2883 3589
imp 500 3590
all 3591
all 3592
spec 2998 682 2999
spec 3593 54 3594
spec 3587 2354 3595
spec 3582 0 3596
mp 481 3597 549
mp 2868 3598 2944
= 3169 3028
imp 886 3600
imp 3027 3601
= 3191 11
imp 892 3603
imp 199 3604
all 3605
spec 3036 209 3037
spec 3606 371 3607
spec 3602 683 3608
mp 648 3609 1412
mp 882 3610 1373
subst 3577 3578 2767 3599 3611
mp 3554 3576 3612
mp 1073 3613 1203
subst 3468 3482 1531 3553 3614
mp 3467 3481 3615
subst 3466 1532 362 1628 3616
spec 210 3178 256
subst 3463 3464 362 3617 3618
mp 3441 3462 3619
mp 1500 3620 2152
subst 3239 1419 362 1499 3621
subst 3239 362 3230 3440 3622
mp 3236 3237 3623
intro 3624
mp 3190 3234 3625
+ 3180 0
= 3627 3169
imp 3628 83
all 3629
imp 3630 83
+ 3196 0
= 3632 3191
imp 3633 83
all 3634
imp 3635 83
+ 3191 8
= 3202 3637
imp 3638 83
all 3639
imp 3640 83
imp 92 3641
imp 3636 3642
+ 3290 0
= 3644 3213
imp 3645 83
all 3646
imp 3647 83
+ 3292 0
+ 3213 8
= 3649 3650
imp 3651 83
all 3652
imp 3653 83
imp 92 3654
imp 3648 3655
all 3656
+ 219 54
s 3658
+ 3659 220
+ 3660 0
= 3661 96
imp 3662 83
all 3663
imp 3664 83
+ 3660 20
+ 3666 0
= 3667 119
imp 3668 83
all 3669
imp 3670 83
imp 92 3671
imp 3665 3672
all 3673
all 3674
spec 128 3229 256
spec 3675 3177 3676
spec 3657 0 3677
spec 3643 20 3678
= 28 292
imp 3680 83
all 3681
imp 3682 83
+ 3195 0
= 3684 96
imp 3685 83
all 3686
imp 3687 83
= 3632 119
imp 3689 83
all 3690
imp 3691 83
imp 105 3692
imp 3688 3693
+ 3289 0
= 3695 111
imp 3696 83
all 3697
imp 3698 83
+ 3351 0
= 3700 3124
imp 3701 83
all 3702
imp 3703 83
imp 92 3704
imp 3699 3705
all 3706
+ 3659 0
= 3708 96
imp 3709 83
all 3710
imp 3711 83
+ 3659 20
+ 3713 0
= 3714 119
imp 3715 83
all 3716
imp 3717 83
imp 92 3718
imp 3712 3719
all 3720
all 3721
spec 128 3228 256
spec 3722 8 3723
spec 3707 8 3724
spec 3694 209 3725
mp 247 3726 256
= 8 209
imp 200 105
spec 94 8 256
spec 3729 209 3730
= 0 292
refl 209
law 3733
subst 3732 209 8 256 3734
mp 3728 3731 3735
mp 3683 3727 3736
mp 3631 3679 3737
mp 183 3738 256
mp 3186 3626 3739
mp 3176 3179 3740
intro 3741
mp 3166 3168 3742
intro 3743
+ 3228 0
= 3745 279
imp 3746 83
all 3747
imp 3748 83
+ 8 54
spec 143 3750 256
+ 242 130
+ 3752 0
= 3753 279
imp 3754 83
all 3755
imp 3756 83
= 3745 3752
imp 3758 83
all 3759
imp 3760 83
+ 3195 248
= 243 3762
imp 3763 83
all 3764
imp 3765 83
+ 3762 0
= 3767 8
imp 3768 83
all 3769
imp 3770 83
= 243 8
imp 3772 83
all 3773
imp 3774 83
imp 3771 3775
imp 3766 3776
= 3684 20
imp 3778 83
all 3779
imp 3780 83
= 3684 8
imp 3782 83
all 3783
imp 3784 83
imp 92 3785
imp 3781 3786
all 3787
+ 3228 9
s 3750
spec 109 3790 256
spec 3788 3789 3791
spec 3777 3750 3792
+ 3790 310
= 3794 3789
spec 3759 310 256
+ 3228 663
= 3797 0
s 358
+ 357 3799
+ 356 3800
+ 355 3801
+ 51 3802
= 0 3752
= 3752 0
+ 3303 2355
+ 366 2354
= 3807 3802
+ 381 2359
+ 378 3799
+ 377 3810
+ 356 3811
= 3809 3812
+ 3305 2363
+ 51 3812
= 3814 3815
imp 3813 3816
imp 599 3817
+ 399 2368
= 3819 8
+ 3310 2372
= 3821 607
imp 3820 3822
imp 599 3823
all 3824
+ 418 2378
= 3826 8
+ 3316 2382
= 3828 230
imp 3827 3829
imp 612 3830
all 3831
all 3832
spec 3330 2354 3331
spec 3833 1 3834
spec 3825 3802 3835
spec 3818 0 3836
mp 599 3837 641
+ 360 681
= 3839 3801
+ 380 690
= 3841 3811
+ 484 2403
+ 55 3811
= 3843 3844
imp 3842 3845
imp 481 3846
+ 398 703
= 3848 8
+ 493 2408
= 3850 408
imp 3849 3851
imp 481 3852
all 3853
+ 417 717
= 3855 8
+ 503 2414
= 3857 230
imp 3856 3858
imp 500 3859
all 3860
all 3861
spec 521 681 544
spec 3862 54 3863
spec 3854 3801 3864
spec 3847 8 3865
mp 481 3866 549
+ 359 677
= 3868 3800
+ 379 687
= 3870 3810
+ 555 798
+ 55 3810
= 3872 3873
imp 3871 3874
imp 376 3875
+ 397 700
= 3877 8
+ 563 806
= 3879 408
imp 3878 3880
imp 376 3881
all 3882
+ 416 714
= 3884 8
+ 572 815
= 3886 230
imp 3885 3887
imp 413 3888
all 3889
all 3890
spec 589 677 590
spec 3891 54 3892
spec 3883 3800 3893
spec 3876 20 3894
mp 376 3895 476
+ 358 54
= 3897 3799
+ 600 840
+ 51 3799
= 3899 3900
imp 3898 3901
imp 599 3902
= 3897 8
= 3899 607
imp 3904 3905
imp 599 3906
all 3907
= 3899 230
imp 3904 3909
imp 612 3910
all 3911
all 3912
spec 626 54 636
spec 3913 1 3914
spec 3908 3799 3915
spec 3903 96 3916
mp 599 3917 641
= 3897 0
s 596
= 3920 147
refl 3920
law 3922
subst 3921 596 358 643 3923
addS 358 1
law 3925
subst 3919 3920 3799 3924 3926
mp 3898 3918 3927
mp 3869 3896 3928
mp 3840 3867 3929
mp 3808 3838 3930
= 3752 3341
imp 2440 3932
imp 3340 3933
= 3762 11
imp 908 3935
imp 3345 3936
all 3937
spec 3356 9 3357
spec 3938 3303 3939
spec 3934 2355 3940
mp 3338 3941 3431
mp 2436 3942 2602
subst 3805 3806 3803 3931 3943
refl 3789
law 3945
subst 3804 3789 3803 3944 3946
+ 51 2609
+ 3948 680
+ 2609 679
= 3950 3802
+ 2615 689
= 3952 3812
+ 51 2615
+ 3954 694
= 3955 3815
imp 3953 3956
imp 599 3957
+ 2624 702
= 3959 8
+ 51 2624
+ 3961 707
= 3962 607
imp 3960 3963
imp 599 3964
all 3965
+ 2634 716
= 3967 8
+ 51 2634
+ 3969 721
= 3970 230
imp 3968 3971
imp 612 3972
all 3973
all 3974
+ 51 2645
+ 3976 441
= 3977 230
imp 2647 3978
imp 612 3979
all 3980
all 3981
all 3982
spec 634 2609 635
spec 3983 679 3984
spec 3975 1 3985
spec 3966 3802 3986
spec 3958 0 3987
mp 599 3988 641
+ 2608 678
= 3990 3801
+ 2614 688
= 3992 3811
+ 2666 752
= 3994 3844
imp 3993 3995
imp 376 3996
+ 2623 701
= 3998 8
+ 2673 760
= 4000 408
imp 3999 4001
imp 376 4002
all 4003
+ 2633 715
= 4005 8
+ 2681 769
= 4007 230
imp 4006 4008
imp 413 4009
all 4010
all 4011
spec 2697 678 2698
spec 4012 54 4013
spec 4004 3801 4014
spec 3997 8 4015
mp 376 4016 476
+ 2704 797
= 4018 3873
imp 3871 4019
imp 481 4020
+ 2709 805
= 4022 408
imp 3878 4023
imp 481 4024
all 4025
+ 2715 814
= 4027 230
imp 3885 4028
imp 500 4029
all 4030
all 4031
spec 2729 677 2730
spec 4032 54 4033
spec 4026 3800 4034
spec 4021 20 4035
mp 481 4036 549
mp 3869 4037 3928
mp 3991 4017 4038
mp 3951 3989 4039
= 310 680
= 3790 3948
+ 365 2615
= 3228 4043
+ 4043 0
= 3797 4045
imp 909 4046
imp 4044 4047
= 242 8
= 1083 0
+ 242 1083
= 4051 11
imp 4050 4052
imp 4049 4053
all 4054
+ 3195 20
= 4056 11
imp 200 4057
imp 3345 4058
all 4059
all 4060
spec 207 3790 256
spec 4061 310 4062
spec 4055 3948 4063
spec 4048 680 4064
= 3228 0
+ 54 3750
= 3362 0
+ 910 2355
+ 921 2363
= 4070 3954
imp 2772 4071
imp 599 4072
+ 931 2372
= 4074 607
imp 2779 4075
imp 599 4076
all 4077
+ 942 2382
= 4079 230
imp 2787 4080
imp 612 4081
all 4082
all 4083
spec 961 2354 962
spec 4084 1 4085
spec 4078 2609 4086
spec 4073 0 4087
mp 599 4088 641
mp 2770 4089 2849
= 3750 2355
= 279 0
= 3362 1077
imp 4092 4093
imp 1076 4094
= 3363 11
imp 1806 4096
imp 1081 4097
all 4098
spec 1092 3750 1093
spec 4099 910 4100
spec 4095 2355 4101
mp 1074 4102 1140
+ 371 910
+ 389 921
= 4105 2363
imp 2870 4106
imp 599 4107
+ 406 931
= 4109 607
imp 2876 4110
imp 599 4111
all 4112
+ 425 942
= 4114 230
imp 2883 4115
imp 612 4116
all 4117
all 4118
+ 2991 441
= 4120 230
imp 1676 4121
imp 612 4122
all 4123
all 4124
all 4125
spec 634 370 635
spec 4126 682 4127
spec 4119 1 4128
spec 4113 2354 4129
spec 4108 0 4130
mp 599 4131 641
mp 2868 4132 2944
= 279 3028
imp 1098 4134
imp 3027 4135
= 241 11
imp 1098 4137
imp 199 4138
all 4139
spec 3036 54 3037
spec 4140 371 4141
spec 4136 910 4142
mp 648 4143 1412
mp 1074 4144 1140
subst 4092 4104 2355 4133 4145
mp 4091 4103 4146
subst 4068 4069 3948 4090 4147
spec 210 3750 256
subst 4066 4067 3948 4148 4149
mp 4042 4065 4150
mp 4041 4151 1205
subst 3798 3949 3803 4040 4152
subst 3798 3803 3789 3947 4153
mp 3795 3796 4154
intro 4155
mp 3761 3793 4156
= 3767 119
imp 4158 83
all 4159
imp 4160 83
imp 253 4161
imp 3688 4162
spec 3707 9 3724
spec 4163 54 4164
mp 247 4165 256
mp 2280 4166 256
mp 3757 4157 4167
mp 3749 3751 4168
intro 4169
mp 2281 2285 4170
mp 260 256 4171
mp 261 3744 4172
intro 4173
mp 267 4174 3154
intro 4175
mp 262 4176 3162
intro 4177
mp 254 3165 4178
intro 4179
intro 4180
imp 3148 83
= 209 96
imp 4183 83
all 4184
imp 4185 83
imp 4186 257
= 97 54
imp 4188 83
all 4189
imp 4190 83
imp 4191 145
imp 4192 83
imp 4187 4193
imp 4194 83
imp 4195 183
= 28 111
imp 4197 83
all 4198
imp 4199 83
imp 4200 180
= 112 20
imp 4202 83
all 4203
imp 4204 83
imp 4205 145
imp 4206 83
imp 4201 4207
imp 4208 83
= 11 111
imp 4210 83
all 4211
imp 4212 83
imp 4209 4213
all 4214
spec 186 8 256
spec 4215 54 4216
spec 4196 0 4217
mp 4182 4218 256
mp 158 4181 4219
intro 4220
intro 4221
intro 4222
intro 4223
gen 4224
gen 4225
gen 4226
gen 4227
intro 4228
* 433 8
+ 4230 220
* 219 8
+ 4232 111
+ 4231 4233
= 4234 0
* 221 0
+ 4236 223
+ 433 219
* 4238 8
+ 220 111
+ 4239 4240
= 4241 0
+ 70 223
* 96 8
+ 4244 4240
+ 4244 0
= 4245 4246
refl 4243
law 4248
subst 4247 223 8 256 4249
+ 64 4240
= 4241 4251
refl 4237
law 4253
subst 4252 221 20 256 4254
subst 4242 4243 230 4250 4255
* 0 220
* 0 219
+ 4258 328
+ 4257 4259
= 0 4241
+ 4257 4258
+ 4262 328
* 8 219
* 8 433
+ 4264 4265
+ 4266 0
+ 4265 0
+ 4264 4268
= 4267 4269
* 20 433
+ 4271 8
+ 4272 0
+ 4271 11
= 4273 4274
all 4275
spec 26 4257 256
spec 4276 4258 4277
spec 4270 328 4278
+ 4262 223
+ 4266 4240
= 4281 4267
+ 220 0
+ 0 220
= 4283 4284
spec 18 111 256
spec 4285 96 4286
refl 4280
law 4288
subst 4282 223 328 4287 4289
+ 0 4240
= 4241 4291
= 4239 0
+ 220 219
* 4294 0
+ 219 433
* 4296 8
= 4297 0
+ 227 225
+ 4232 4230
= 4300 0
+ 4257 225
+ 4264 4230
+ 4264 0
= 4303 4304
* 433 0
* 0 433
= 4306 4307
spec 66 219 256
spec 4308 0 4309
refl 4302
law 4311
subst 4305 225 4258 4310 4312
+ 0 4230
= 4300 4314
= 225 4258
spec 66 220 256
spec 4316 0 4317
refl 4299
law 4319
subst 4315 227 4257 4318 4320
subst 4301 4302 4262 4313 4321
* 4296 0
+ 225 4306
= 4323 4324
+ 433 8
* 4326 0
+ 4306 59
= 4327 4328
all 4329
spec 80 220 256
spec 4330 219 4331
spec 4325 0 4332
subst 4298 4299 4262 4322 4333
= 4239 64
+ 433 0
+ 0 433
= 4336 4337
spec 18 219 256
spec 4338 220 4339
refl 4236
law 4341
subst 4335 221 4294 4340 4342
subst 4293 4295 4262 4334 4343
subst 4292 4236 4262 4344 4254
subst 4242 4280 4263 4290 4345
subst 4242 4263 4260 4279 4346
subst 4261 4237 4260 4347 4254
+ 4258 111
+ 4257 96
+ 4349 4350
+ 4265 220
+ 4264 111
+ 4352 4353
= 4354 0
+ 4257 328
+ 4258 4356
+ 4265 4304
= 4358 4269
v n8
* 20 4360
+ 4361 11
+ 4361 0
+ 8 4363
= 4362 4364
all 4365
spec 37 4258 256
spec 4366 4257 4367
spec 4359 328 4368
+ 111 4350
+ 4258 4370
+ 220 4353
+ 4265 4372
= 4373 4268
= 4372 0
+ 4257 223
+ 4264 4240
= 4377 4304
refl 4376
law 4379
subst 4378 223 328 4287 4380
+ 220 4304
+ 4264 4283
= 4382 4383
+ 219 11
+ 219 0
+ 8 4386
= 4385 4387
all 4388
spec 37 111 256
spec 4389 4257 4390
spec 4384 96 4391
subst 4375 4376 4356 4381 4392
refl 4371
law 4394
subst 4374 4370 4356 4393 4395
+ 4352 0
+ 4265 4283
= 4397 4398
+ 4361 8
+ 4400 0
= 4401 4362
all 4402
spec 26 4258 256
spec 4403 111 4404
spec 4399 4350 4405
subst 4355 4371 4357 4396 4406
subst 4355 4357 4260 4369 4407
+ 4349 228
+ 4352 4233
= 4410 4397
+ 0 111
= 4233 4412
refl 228
law 4414
subst 4413 227 4257 4318 4415
refl 4409
law 4417
subst 4411 228 4350 4416 4418
+ 0 4233
= 4234 4420
= 4231 4284
refl 226
law 4423
subst 4422 225 4258 4310 4424
refl 229
law 4426
subst 4421 226 4349 4425 4427
subst 4235 4409 4351 4419 4428
subst 4235 4351 4260 4408 4429
subst 4235 4260 4237 4348 4430
subst 4235 4237 230 4256 4431
intro 4432
intro 4433
gen 4434
gen 4435
gen 4436
gen 4437
gen 4438
gen 4439
gen 4440
mp 240 4229 4441
intro 4442
+ 357 8
= 0 4444
= 4444 0
spec 6 0 256
= 4444 16
refl 213
law 4449
subst 4448 212 1 1344 4450
subst 4446 5 0 4447 4451
subst 4445 213 0 4452 4450
subst 200 0 213 4453 256
intro 4454
gen 4455
gen 4456
gen 4457
mp 218 4443 4458
intro 4459
= 9 0
+ 0 54
spec 18 0 256
spec 17 54 4463
= 0 3750
= 3750 0
s 2
s 1386
= 4468 147
refl 4467
law 4470
subst 4469 2 0 1328 4471
addS 0 1
law 4473
subst 4466 4467 147 4472 4474
refl 4462
law 4476
subst 4465 4462 147 4475 4477
subst 4461 4462 209 4464 4478
gen 4479
mp 211 4460 4480
intro 4481
= 223 0
= 304 28
refl 282
law 4485
subst 4484 20 0 256 4486
+ 0 96
= 223 4488
refl 201
law 4490
subst 4489 96 8 256 4491
subst 4483 282 11 4487 4492
intro 4493
intro 4494
gen 4495
gen 4496
gen 4497
gen 4498
mp 208 4482 4499
intro 4500
imp 158 83
spec 192 8 3167
mp 4502 4503 256
mp 166 256 4504
intro 4505
dne 4506
intro 4507
gen 4508
gen 4509
mp 198 4501 4510
intro 4511
= 0 8
imp 4513 83
spec 169 0 256
spec 168 8 4515
imp 273 183
spec 160 8 256
spec 4517 0 4518
mp 154 4519 256
mp 158 4516 4520
spec 3729 0 3730
refl 0
law 4523
subst 4513 0 8 256 4524
mp 88 4522 4525
mp 92 256 4526
intro 4527
mp 4514 4521 4528
intro 4529
gen 4530
gen 4531
mp 194 4512 4532
intro 4533
imp 101 83
= 16 20
spec 181 8 256
mp 175 256 256
intro 4538
intro 4539
mp 178 256 4540
intro 4541
dne 4542
= 112 8
imp 4544 83
all 4545
imp 4546 83
imp 4547 83
imp 4548 4213
spec 160 20 256
spec 4549 8 4550
mp 4535 4551 256
mp 174 4543 4552
spec 17 8 4463
subst 1828 11 20 4553 4554
mp 4536 4537 4555
intro 4556
mp 183 256 4557
intro 4558
mp 176 256 256
intro 4560
intro 4561
mp 178 256 4562
intro 4563
dne 4564
mp 101 4565 256
subst 4513 0 1 4566 4524
spec 86 20 256
subst 4213 1 0 4567 4568
mp 183 256 4569
intro 4570
mp 4535 4559 4571
intro 4572
dne 4573
intro 4574
gen 4575
gen 4576
gen 4577
mp 187 4534 4578
intro 4579
= 249 20
imp 4581 83
all 4582
imp 4583 83
spec 152 0 256
mp 146 4585 256
= 2216 96
imp 4587 83
all 4588
imp 4589 83
spec 4588 0 256
+ 309 8
= 4592 0
= 0 96
= 0 117
refl 119
law 4596
subst 4595 119 20 256 4597
refl 20
law 4599
subst 4594 20 119 4598 4600
= 4592 112
= 0 20
refl 8
law 4604
subst 4603 8 147 256 4605
+ 54 4488
+ 96 147
+ 111 9
= 0 4609
= 4609 0
+ 96 209
+ 111 292
= 4613 0
+ 54 97
+ 54 3124
= 4616 209
= 112 4412
spec 18 96 256
spec 4618 0 4619
refl 4615
law 4621
subst 4617 97 4488 4620 4622
+ 111 209
+ 54 112
= 4624 4625
+ 220 11
+ 8 4283
= 4627 4628
all 4629
spec 37 96 256
spec 4630 54 4631
spec 4626 0 4632
subst 4614 4615 4607 4623 4633
= 4609 112
refl 4608
law 4636
subst 4635 147 209 4479 4637
subst 4611 4612 4607 4634 4638
subst 4610 4608 4607 4639 4637
+ 663 0
+ 1083 8
= 4642 0
+ 1083 0
= 4644 4625
+ 54 11
= 2211 4646
all 4647
spec 26 54 256
spec 4648 96 4649
spec 4645 0 4650
subst 4643 4615 4607 4623 4651
= 4592 16
spec 4618 54 4619
= 0 305
+ 96 1
s 4656
+ 111 1
s 4658
= 4659 147
add0 96
law 4661
refl 4657
law 4663
subst 4660 4656 96 4662 4664
addS 96 1
law 4666
subst 1812 4657 248 4665 4667
refl 241
law 4669
subst 4655 241 248 4668 4670
subst 2525 241 663 4654 4671
refl 249
law 4673
subst 4653 248 663 4672 4674
subst 4593 4641 4607 4652 4675
subst 4593 4607 4608 4640 4676
subst 4602 147 8 4606 4677
subst 4593 119 20 4601 4678
mp 4581 4591 4679
intro 4680
mp 4590 256 4681
intro 4682
gen 4683
mp 150 4586 4684
intro 4685
dne 4686
mp 4584 256 4687
intro 4688
= 96 97
subst 4513 0 1 256 4524
= 0 4656
refl 1155
law 4693
subst 4692 1155 20 1157 4694
subst 4690 1 0 4691 4695
subst 657 28 8 256 4696
mp 40 256 4697
intro 4698
dne 4699
mp 4584 256 4700
intro 4701
mp 146 4689 4702
intro 4703
dne 4704
mp 4584 256 4705
intro 4706
gen 4707
mp 91 256 4708
intro 4709
dne 4710
intro 4711
intro 4712
gen 4713
gen 4714
mp 170 4580 4715
intro 4716
= 11 130
imp 4718 83
all 4719
imp 4720 83
imp 195 4721
all 4722
imp 160 4723
all 4724
imp 86 83
= 11 1
imp 4727 83
all 4728
imp 4729 83
imp 4726 4730
all 4731
ind 160
spec 86 0 256
mp 86 256 4734
intro 4735
dne 4736
intro 4737
gen 4738
mp 4732 4733 4739
= 28 248
imp 4741 83
all 4742
imp 4743 83
= 11 309
imp 4745 83
all 4746
imp 4747 83
spec 137 0 256
spec 136 20 4749
spec 4549 0 256
= 2216 9
imp 4752 83
all 4753
imp 4754 83
imp 4547 4755
spec 137 20 256
spec 4756 0 4757
mp 105 4758 256
subst 3112 147 8 4606 4759
mp 4584 256 4760
intro 4761
mp 273 4751 4762
mp 183 4750 4763
subst 4748 147 8 4606 4764
mp 4744 256 4765
intro 4766
gen 4767
mp 150 4586 4768
intro 4769
dne 4770
mp 4721 256 4771
intro 4772
= 11 248
imp 4774 83
all 4775
imp 4776 83
spec 86 9 256
subst 4777 1 0 4691 4778
mp 4721 256 4779
intro 4780
mp 146 4773 4781
intro 4782
dne 4783
intro 4784
gen 4785
intro 4786
gen 4787
mp 4725 4740 4788
mp 161 4717 4789
intro 4790
= 147 1
imp 4792 83
= 9 147
imp 4794 83
all 4795
imp 4796 83
imp 4793 4797
imp 152 4798
all 4799
imp 2142 83
= 1 147
imp 4802 83
all 4803
imp 4804 83
imp 4801 4805
ind 152
mp 2142 256 2148
intro 4808
dne 4809
intro 4810
mp 4806 4807 4811
= 147 147
spec 4795 0 256
refl 147
law 4815
mp 4813 4814 4816
intro 4817
intro 4818
intro 4819
gen 4820
mp 4800 4812 4821
mp 153 4791 4822
intro 4823
nz 0
law 4825
+ 8 147
= 4827 1386
+ 0 9
= 4829 2
= 9 1
imp 4830 4831
= 2340 16
= 130 8
imp 4833 4834
all 4835
spec 49 147 256
spec 4836 1 4837
spec 4832 8 4838
+ 20 9
= 4840 0
+ 130 8
= 4842 0
= 0 1155
refl 1386
law 4845
subst 4844 1386 8 1388 4846
subst 4843 8 1386 4847 256
+ 54 16
= 0 4842
+ 310 8
= 4851 0
+ 54 21
= 4853 209
= 28 45
spec 18 8 256
spec 4855 0 4856
refl 4646
law 4858
subst 4854 11 16 4857 4859
+ 54 28
= 2221 4861
spec 4648 8 4649
spec 4862 0 4863
subst 4852 4646 4849 4860 4864
= 4842 16
spec 4855 54 4856
= 0 279
s 1155
= 4869 147
refl 4468
law 4871
subst 4870 1386 8 1388 4872
addS 8 1
law 4874
subst 4092 4468 9 4873 4875
refl 3750
law 4877
subst 4868 3750 9 4876 4878
subst 2440 3750 292 4867 4879
refl 10
law 4881
subst 4866 9 292 4880 4882
subst 4843 2211 4849 4865 4883
subst 4850 10 4849 4884 4882
+ 20 209
= 4886 4861
+ 96 11
+ 8 97
= 4888 4889
all 4890
spec 37 8 256
spec 4891 54 4892
spec 4887 0 4893
subst 3577 4646 4849 4860 4894
= 4840 28
refl 4827
law 4897
subst 4896 147 209 4479 4898
subst 4841 3177 4849 4895 4899
subst 4841 4849 10 4885 4900
subst 4841 10 1386 4848 4901
mp 4828 4839 4902
mp 4792 4826 4903
mp 83 256 4904
intro 4905
gen 4906
mp 141 256 4907
intro 4908
dne 4909
intro 4910
gen 4911
mp 144 4824 4912
intro 4913
= 249 130
imp 4915 83
all 4916
imp 4917 83
spec 4916 0 256
+ 248 8
= 4920 147
= 0 119
refl 28
law 4923
subst 4922 28 8 256 4924
subst 4603 8 28 4925 4605
= 4920 0
+ 54 45
s 28
s 119
= 0 4930
= 4930 0
+ 45 54
+ 8 96
+ 4934 54
= 4935 0
+ 0 310
= 3177 4646
spec 37 0 256
spec 36 54 4939
spec 4938 20 4940
+ 0 279
+ 8 241
= 4943 11
= 97 4488
spec 18 20 256
spec 4945 54 4946
refl 4942
law 4948
subst 4944 279 310 4947 4949
+ 4934 0
= 4951 4889
spec 26 0 256
spec 25 20 4953
spec 4952 54 4954
subst 4936 4942 4937 4950 4955
subst 4936 4937 4928 4941 4956
s 45
= 0 4935
+ 45 1
s 4960
+ 4934 1
s 4962
= 4963 147
add0 45
law 4965
refl 4961
law 4967
subst 4964 4960 45 4966 4968
addS 45 1
law 4970
subst 4936 4961 4958 4969 4971
refl 4933
law 4973
subst 4959 4933 4958 4972 4974
= 4930 147
spec 4945 0 4946
refl 4929
law 4978
subst 4976 28 45 4977 4979
subst 4932 4958 4933 4975 4980
subst 4932 4933 4928 4957 4981
subst 4931 4929 4928 4982 4979
+ 663 8
= 4984 0
+ 54 119
= 4986 209
refl 4861
law 4988
subst 4987 28 45 4977 4989
= 4641 4615
spec 4648 20 4649
spec 4991 0 4992
subst 4985 4861 4928 4990 4993
= 4920 16
= 0 241
= 4657 147
refl 4869
law 4998
subst 4997 1155 20 1157 4999
addS 20 1
law 5001
subst 1806 4869 130 5000 5002
refl 279
law 5004
subst 4996 279 130 5003 5005
subst 908 279 310 4947 5006
refl 131
law 5008
subst 4995 130 310 5007 5009
subst 4927 2221 4928 4994 5010
subst 4927 4928 4929 4983 5011
subst 4921 28 8 4926 5012
mp 132 4919 5013
intro 5014
mp 4918 256 5015
intro 5016
gen 5017
mp 91 256 5018
intro 5019
dne 5020
intro 5021
gen 5022
gen 5023
mp 138 4914 5024
intro 5025
+ 220 96
+ 5027 0
= 5028 117
imp 5029 83
all 5030
imp 5031 83
+ 219 111
+ 5033 0
= 5034 5027
imp 5035 83
all 5036
imp 5037 83
+ 5027 11
= 5039 117
spec 5036 11 256
+ 5033 21
= 5042 4488
+ 220 8
= 0 220
+ 219 20
= 0 5046
refl 5044
law 5048
subst 5047 5044 111 256 5049
refl 111
law 5051
subst 5045 111 5044 5050 5052
+ 5046 0
= 5042 5054
= 0 3124
refl 97
law 5057
subst 5056 97 20 256 5058
subst 4594 20 97 5059 4600
= 5042 0
+ 96 220
+ 8 5062
+ 0 5063
+ 5044 97
+ 5046 3124
= 0 5066
= 5066 0
+ 8 220
+ 5069 4488
+ 20 219
+ 8 111
+ 5071 5072
= 5073 0
+ 0 5062
+ 8 5075
spec 4891 0 4892
spec 35 5062 5077
+ 220 4488
+ 8 5079
+ 219 5072
+ 20 5081
= 5082 28
= 5081 0
+ 0 5027
+ 8 5033
= 5086 11
+ 0 219
= 4386 5088
spec 18 220 256
spec 5089 96 5090
refl 5085
law 5092
subst 5087 5027 5062 5091 5093
+ 433 11
+ 8 4336
= 5095 5096
all 5097
spec 37 220 256
spec 5098 0 5099
spec 4388 96 5100
subst 5084 5085 5075 5094 5101
refl 5080
law 5103
subst 5083 5079 5075 5102 5104
+ 5071 0
+ 20 4386
= 5106 5107
+ 119 0
= 5109 4888
all 5110
spec 26 8 256
spec 5111 220 5112
spec 5108 4488 5113
subst 5074 5080 5076 5105 5114
subst 5074 5076 5064 5078 5115
+ 5069 97
+ 5071 3124
= 5118 5106
refl 5117
law 5120
subst 5119 97 4488 4620 5121
+ 0 3124
= 5066 5123
spec 5089 8 5090
refl 5065
law 5126
subst 5124 5044 5069 5125 5127
subst 5068 5117 5070 5122 5128
subst 5068 5070 5064 5116 5129
subst 5067 5065 5064 5130 5127
+ 5062 16
+ 111 219
+ 5133 282
= 5134 0
+ 0 5069
+ 96 5136
+ 8 5071
+ 111 5138
= 5139 0
+ 96 5069
+ 0 5141
+ 111 5071
+ 8 5143
= 5144 11
+ 111 28
+ 20 112
= 5146 5147
spec 4630 8 4631
spec 5148 220 5149
refl 5142
law 5151
subst 5145 5141 5063 5150 5152
+ 111 11
+ 8 112
= 5154 5155
spec 4630 0 4631
spec 5156 5069 5157
subst 5140 5142 5064 5153 5158
+ 220 16
+ 96 5160
+ 219 282
+ 111 5162
= 5163 112
= 5162 0
+ 0 5044
+ 8 5046
= 5167 11
refl 5166
law 5169
subst 5168 5044 5069 5125 5170
spec 4388 8 5100
subst 5165 5166 5136 5171 5172
refl 5161
law 5174
subst 5164 5160 5136 5173 5175
+ 5133 0
+ 111 4386
= 5177 5178
+ 5044 0
= 5180 4627
all 5181
spec 26 96 256
spec 5182 220 5183
spec 5179 16 5184
subst 5135 5161 5137 5176 5185
subst 5135 5137 5064 5159 5186
+ 5062 11
+ 5133 21
= 5189 5177
refl 5188
law 5191
subst 5190 11 16 4857 5192
+ 0 21
= 5042 5194
refl 5039
law 5196
subst 5195 5027 5062 5091 5197
subst 5061 5188 5132 5193 5198
subst 5061 5132 5064 5187 5199
subst 5061 5064 5065 5131 5200
subst 5055 97 20 5060 5201
subst 5043 5044 111 5053 5202
mp 5040 5041 5203
intro 5204
mp 5038 256 5205
intro 5206
gen 5207
mp 100 256 5208
intro 5209
dne 5210
mp 5032 256 5211
intro 5212
gen 5213
mp 115 256 5214
intro 5215
dne 5216
intro 5217
intro 5218
gen 5219
gen 5220
gen 5221
gen 5222
mp 129 5026 5223
intro 5224
= 4283 96
imp 5226 83
all 5227
imp 5228 83
= 5154 20
spec 5227 11 256
+ 220 21
= 5232 0
= 5232 16
= 0 111
= 0 2107
refl 3124
law 5237
subst 5236 3124 96 256 5238
refl 96
law 5240
subst 5235 96 3124 5239 5241
+ 0 5072
+ 3124 0
+ 2107 8
= 0 5245
= 5245 0
+ 5072 0
+ 20 220
+ 5249 8
= 5250 0
+ 8 4412
spec 35 111 5077
+ 20 5044
= 5254 28
spec 4285 0 4286
refl 5155
law 5257
subst 5255 112 4412 5256 5258
+ 5249 0
+ 20 4283
= 5260 5261
spec 5111 111 5112
spec 5262 0 5263
subst 5251 5155 5252 5259 5264
subst 5251 5252 5243 5253 5265
= 5245 16
spec 4285 8 4286
refl 5244
law 5269
subst 5267 3124 5072 5268 5270
subst 5247 5248 5243 5266 5271
subst 5246 5244 5243 5272 5270
+ 111 16
+ 220 282
= 5275 0
+ 8 2107
= 5277 11
refl 5123
law 5279
subst 5278 3124 5072 5268 5280
spec 4389 0 4390
spec 4629 8 5282
subst 5276 5123 5243 5281 5283
= 5232 4283
refl 5154
law 5286
subst 5285 11 16 4857 5287
subst 5233 5274 5243 5284 5288
subst 5233 5243 5244 5273 5289
subst 5234 3124 96 5242 5290
subst 5233 97 20 5060 5291
mp 5230 5231 5292
intro 5293
mp 5229 256 5294
intro 5295
gen 5296
mp 100 256 5297
intro 5298
dne 5299
mp 4205 256 5300
intro 5301
gen 5302
mp 100 256 5303
intro 5304
dne 5305
intro 5306
intro 5307
gen 5308
gen 5309
gen 5310
mp 110 5225 5311
intro 5312
= 1386 0
spec 90 1 256
= 1155 0
subst 5316 8 0 256 1388
mp 5314 5315 5317
intro 5318
intro 5319
gen 5320
gen 5321
mp 95 5313 5322
intro 5323
spec 84 0 256
mp 6 5325 4447
intro 5326
gen 5327
mp 87 5324 5328
intro 5329
* 201 8
= 5331 0
* 0 21
* 8 201
= 5334 0
* 0 20
+ 5336 64
* 8 96
* 8 20
+ 5338 5339
= 5340 0
+ 70 64
+ 4244 5339
= 5343 4246
spec 66 0 256
spec 65 8 5345
refl 5342
law 5347
subst 5344 64 59 5346 5348
+ 0 5339
= 5340 5350
spec 65 20 5345
refl 5337
law 5353
subst 5351 5336 70 5352 5354
subst 5341 5342 77 5349 5355
* 8 97
+ 5338 59
= 5357 5358
spec 74 0 256
spec 73 20 5360
spec 5359 8 5361
subst 5335 5337 77 5356 5362
* 201 0
* 0 201
= 5364 5365
spec 66 21 256
spec 5366 0 5367
subst 5332 5333 77 5363 5368
gen 5369
gen 5370
gen 5371
mp 81 5330 5372
intro 5373
* 20 4827
* 20 147
+ 69 5376
= 5375 5377
imp 72 5378
all 5379
* 8 2
* 8 1
+ 59 5382
= 5381 5383
ind 72
* 20 1386
= 5386 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 5390 5391
* 20 1
= 0 5393
mul0 8
law 5395
refl 5382
law 5397
subst 5394 5382 1 5396 5398
refl 5389
law 5400
subst 5392 1 5382 5399 5401
= 0 5390
add0 59
law 5404
subst 5403 5389 59 5405 5401
subst 5388 5389 5383 5402 5406
= 5386 70
refl 5381
law 5409
subst 5408 2 0 1328 5410
subst 5387 59 5383 5407 5411
mp 5384 5385 5412
* 96 4840
= 5414 0
* 20 12
s 21
* 96 5417
= 5418 0
+ 68 20
* 96 21
+ 5421 96
= 5422 0
+ 71 20
* 96 20
+ 5425 4244
+ 5426 96
= 5427 0
+ 70 20
+ 69 5429
+ 4244 96
+ 5425 5431
+ 5425 0
= 5432 5433
* 96 9
= 0 5435
mulS 20 0
law 5437
refl 5376
law 5439
subst 5436 5376 5429 5438 5440
refl 5430
law 5442
subst 5434 5429 5376 5441 5443
+ 5426 0
+ 5425 4246
= 5445 5446
* 111 96
+ 5448 8
+ 5449 0
+ 5448 11
= 5450 5451
all 5452
spec 26 69 256
spec 5453 70 5454
spec 5447 20 5455
subst 5428 5430 5377 5444 5456
= 5422 4488
refl 5420
law 5459
subst 5458 68 71 256 5460
subst 5423 5424 5377 5457 5461
mulS 20 11
law 5463
subst 5419 5420 5377 5462 5464
* 96 0
= 5414 5466
addS 8 0
law 5468
refl 5375
law 5470
subst 5467 4827 12 5469 5471
subst 5415 5416 5377 5465 5472
intro 5473
gen 5474
mp 5380 5413 5475
gen 5476
gen 5477
mp 75 5374 5478
intro 5479
* 8 147
* 147 8
= 5481 5482
imp 65 5483
all 5484
* 0 1
= 5486 51
ind 65
= 5382 0
= 0 365
refl 51
law 5491
subst 5490 51 1 1197 5492
mul0 0
law 5494
subst 5489 1 51 5493 5495
mp 5487 5488 5496
* 20 9
= 5498 0
+ 59 8
+ 69 20
= 5501 0
+ 64 8
* 9 20
= 0 5504
spec 62 0 256
spec 61 8 5506
refl 5482
law 5508
subst 5505 5482 5503 5507 5509
= 5501 45
refl 5500
law 5512
subst 5511 59 64 256 5513
subst 5502 5503 5482 5510 5514
mulS 8 0
law 5516
subst 5499 5500 5482 5515 5517
intro 5518
gen 5519
mp 5485 5497 5520
gen 5521
mp 67 5480 5522
intro 5523
* 9 147
+ 5481 147
= 5525 5526
imp 61 5527
all 5528
* 147 1
+ 5486 1
= 5530 5531
ind 61
* 9 1
= 5534 0
+ 5382 1
= 0 5536
add0 5486
law 5538
refl 5531
law 5540
subst 5537 5531 5486 5539 5541
= 0 5382
refl 5486
law 5544
subst 5543 5486 1 5495 5545
subst 1504 5486 5531 5542 5546
mul0 147
law 5548
subst 5535 1 5531 5547 5549
mp 5532 5533 5550
* 130 9
= 5552 0
+ 58 9
* 130 8
+ 5555 130
= 5556 0
+ 60 9
+ 69 8
+ 5559 130
= 5560 0
+ 60 8
s 5562
+ 5559 20
s 5564
= 5565 0
+ 5500 0
s 5567
+ 5501 8
s 5569
= 5570 0
+ 5500 147
+ 5501 9
= 5573 4829
= 0 5498
refl 5481
law 5576
subst 5575 5481 5500 5517 5577
refl 5572
law 5579
subst 5574 5500 5481 5578 5580
= 0 5573
addS 5500 0
law 5583
subst 5582 5572 5568 5584 5580
subst 5571 5572 5526 5581 5585
= 5565 147
+ 5559 0
+ 5391 8
= 5588 5589
+ 5425 8
+ 5591 0
+ 5433 8
= 5592 5593
all 5594
spec 32 59 256
spec 5595 0 5596
spec 5590 8 5597
refl 5563
law 5599
subst 5587 5562 5567 5598 5600
subst 5566 5568 5526 5586 5601
addS 60 8
law 5603
subst 5561 5563 5526 5602 5604
= 5556 2340
refl 5554
law 5607
subst 5606 58 60 256 5608
subst 5557 5558 5526 5605 5609
mulS 9 0
law 5611
subst 5553 5554 5526 5610 5612
intro 5613
gen 5614
mp 5529 5551 5615
gen 5616
mp 63 5524 5617
intro 5618
* 54 147
= 5620 147
imp 56 5621
all 5622
* 54 1
= 5624 1
ind 56
mul0 54
law 5627
mp 5625 5626 5628
* 54 9
= 5630 0
+ 55 54
+ 355 54
= 5633 0
+ 55 1
s 5635
+ 355 1
s 5637
= 5638 0
s 55
s 355
= 5641 147
refl 5640
law 5643
subst 5642 55 0 256 5644
= 5638 147
add0 55
law 5647
refl 5636
law 5649
subst 5646 5635 55 5648 5650
subst 5639 5640 147 5645 5651
addS 55 1
law 5653
subst 5634 5636 147 5652 5654
mulS 54 0
law 5656
subst 5631 5632 147 5655 5657
intro 5658
gen 5659
mp 5623 5629 5660
mp 57 5619 5661
intro 5662
* 1 147
= 5664 1
imp 52 5665
all 5666
* 1 1
= 5668 1
ind 52
mul0 1
law 5671
mp 5669 5670 5672
* 1 9
= 5674 0
+ 365 1
= 5676 0
add0 51
law 5678
subst 5677 51 1 256 5679
mulS 1 0
law 5681
subst 5675 601 1 5680 5682
intro 5683
gen 5684
mp 5667 5673 5685
mp 53 5663 5686
intro 5687
= 97 28
= 96 20
imp 5689 5690
= 112 11
imp 5692 2101
all 5693
spec 43 20 256
spec 5694 8 5695
spec 5691 0 5696
= 119 0
= 4934 0
subst 5699 16 11 4554 256
subst 5698 45 11 5700 4977
mp 39 5697 5701
intro 5702
gen 5703
gen 5704
gen 5705
mp 50 5688 5706
intro 5707
+ 20 147
= 5709 4827
imp 5710 40
imp 41 5711
all 5712
= 1386 2
imp 5714 88
ind 41
subst 5316 2 0 1328 256
subst 200 1386 0 5717 4847
intro 5718
mp 5715 5716 5719
= 4929 12
inj 28 11
law 5722
+ 96 9
= 5724 0
subst 5725 4827 12 5469 256
= 0 5724
addS 20 0
law 5728
refl 5709
law 5730
subst 5727 5709 4929 5729 5731
subst 4932 5709 12 5726 5732
mp 5721 5723 5733
mp 39 256 5734
intro 5735
intro 5736
gen 5737
mp 5713 5720 5738
gen 5739
gen 5740
mp 44 5708 5741
intro 5742
+ 96 21
= 5744 0
= 3068 0
+ 282 0
+ 304 0
+ 20 97
= 5748 5749
spec 5111 20 5112
spec 5750 0 5751
= 3068 16
spec 4945 8 4946
refl 22
law 5755
subst 5753 21 282 5754 5756
subst 5746 5747 34 5752 5757
= 0 3068
+ 96 28
= 3123 5760
= 5244 5154
all 5762
spec 26 20 256
spec 5763 8 5764
spec 5761 0 5765
subst 5759 22 23 5766 5756
subst 5745 22 34 5758 5767
gen 5768
gen 5769
gen 5770
mp 38 5743 5771
intro 5772
+ 20 16
+ 119 20
= 0 5775
spec 5763 0 5764
spec 5110 8 5777
refl 29
law 5779
subst 5776 29 5774 5778 5780
= 5744 97
refl 23
law 5783
subst 5782 11 16 4857 5784
subst 5745 5774 29 5781 5785
subst 5746 23 29 5786 5766
gen 5787
gen 5788
gen 5789
mp 33 5773 5790
intro 5791
+ 21 147
+ 20 4827
= 5793 5794
imp 24 5795
all 5796
+ 11 1
+ 8 2
= 5798 5799
ind 24
+ 21 1
= 5802 0
= 21 28
= 0 1386
refl 2
law 5806
subst 5805 2 0 1328 5807
refl 11
law 5809
subst 5804 0 2 5808 5810
add0 11
law 5812
subst 5803 11 5799 5811 5813
mp 5800 5801 5814
+ 201 9
= 5816 0
s 22
s 3068
= 5819 0
s 23
s 5744
= 5822 0
+ 20 12
+ 96 5417
= 5825 97
= 0 4840
subst 5827 4827 12 5469 4898
refl 5824
law 5829
subst 5826 12 4827 5828 5830
= 0 5825
addS 20 11
law 5833
subst 5832 5824 5821 5834 5830
subst 5823 5824 5794 5831 5835
= 5819 147
refl 5818
law 5838
subst 5837 22 23 256 5839
subst 5820 5821 5794 5836 5840
addS 21 0
law 5842
subst 5817 5818 5794 5841 5843
intro 5844
gen 5845
mp 5797 5815 5846
gen 5847
gen 5848
mp 27 5792 5849
intro 5850
+ 147 8
= 4827 5852
imp 17 5853
all 5854
= 2 5
ind 17
= 0 1380
refl 5
law 5859
subst 5858 5 0 4447 5860
subst 5314 0 5 5861 1328
mp 5856 5857 5862
= 5417 0
s 16
+ 9 20
= 0 5866
spec 14 0 256
spec 13 8 5868
refl 5852
law 5870
subst 5867 5852 5865 5869 5871
= 5417 147
refl 12
law 5874
subst 5873 11 16 256 5875
subst 5864 5865 5852 5872 5876
subst 4841 12 5852 5877 5469
intro 5878
gen 5879
mp 5855 5863 5880
gen 5881
mp 19 5851 5882
intro 5883
+ 9 147
s 4827
= 5885 5886
imp 13 5887
all 5888
+ 147 1
= 5890 4467
ind 13
+ 9 1
= 5893 0
subst 4794 0 2 5808 4816
add0 147
law 5896
subst 5894 147 4467 5895 5897
mp 5891 5892 5898
+ 130 9
= 5900 0
s 10
s 4842
= 5903 0
s 12
s 5417
= 5906 147
refl 5905
law 5908
subst 5907 12 4827 5828 5909
= 5903 147
refl 5902
law 5912
subst 5911 10 12 256 5913
subst 5904 5905 5886 5910 5914
addS 9 0
law 5916
subst 5901 5902 5886 5915 5917
intro 5918
gen 5919
mp 5889 5899 5920
gen 5921
mp 15 5884 5922
intro 5923
+ 1 147
= 5925 147
imp 6 5926
all 5927
ind 6
mp 599 5929 1163
+ 1 9
= 5931 0
s 5
s 1380
= 5934 147
refl 5933
law 5936
subst 5935 5 0 256 5937
addS 1 0
law 5939
subst 5932 5933 147 5938 5940
intro 5941
gen 5942
mp 5928 5930 5943
mp 7 5924 5944
intro 5945
gen 1328
mp 4 5946 5947"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → (((Nat.succ 0) + n3) = n2)) → ((((∀ n4 : Nat, (((n2 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → (((n2 = 0) → False) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ (n1 + (Nat.succ 0))) + n4) = n2) → False)) → False)) → ((((∀ n4 : Nat, ((((Nat.succ (n1 + (Nat.succ 0))) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n3) → False)) → False)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n4 : Nat, ((n2 + n4) = (Nat.succ 0))) → (n3 = 0))) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (n0 + (Nat.succ 0)))) → (((n2 = 0) → False) → (((∃ n4 : Nat, (((Nat.succ n1) + n4) = n3)) → (∃ n4 : Nat, (((Nat.succ (n1 + (Nat.succ 0))) + n4) = n2))) ∧ ((∃ n4 : Nat, (((Nat.succ (n1 + (Nat.succ 0))) + n4) = n2)) → (∃ n4 : Nat, (((Nat.succ n1) + n4) = n3)))))))))))) :=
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
