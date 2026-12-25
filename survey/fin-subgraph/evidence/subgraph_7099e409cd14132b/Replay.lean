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
z
s 1
+ 0 2
v n0
+ 3 4
v n3
+ 6 2
= 5 7
bot
imp 8 9
all 10
imp 11 9
v n1
+ 13 2
+ 14 4
= 15 3
imp 12 16
+ 7 4
= 18 3
imp 19 9
all 20
imp 21 9
= 4 1
imp 22 23
imp 24 9
imp 17 25
imp 26 9
s 0
+ 28 4
= 29 7
imp 30 9
all 31
imp 32 9
+ 4 13
= 34 0
imp 33 35
imp 27 36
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
= 28 96
imp 175 83
all 176
imp 177 83
imp 178 155
imp 101 145
imp 180 83
imp 179 181
imp 182 83
= 11 96
imp 184 83
all 185
imp 186 83
imp 183 187
all 188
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
+ 96 54
= 11 245
imp 246 83
all 247
imp 248 83
+ 20 54
+ 250 0
= 251 245
imp 252 83
all 253
imp 254 83
+ 8 54
+ 256 0
= 257 250
imp 255 258
+ 245 0
= 260 250
imp 261 83
all 262
imp 263 83
imp 264 145
+ 8 20
= 97 266
imp 267 83
all 268
imp 269 83
+ 266 0
= 271 96
imp 272 83
all 273
imp 274 83
+ 20 96
+ 276 0
= 277 8
imp 278 83
all 279
imp 280 83
= 11 276
imp 282 83
all 283
imp 284 83
= 266 0
imp 285 286
imp 281 287
hyp
spec 173 16 289
spec 288 20 290
s 96
+ 292 0
= 293 266
imp 294 83
all 295
imp 296 83
imp 297 83
s 111
+ 299 0
= 300 8
imp 301 83
all 302
imp 303 83
imp 304 83
= 11 111
imp 306 83
all 307
imp 308 83
imp 305 309
spec 201 20 289
spec 310 16 311
+ 245 266
s 313
+ 314 0
= 315 313
imp 316 83
all 317
imp 318 83
+ 250 16
spec 143 320 289
+ 250 8
+ 322 292
+ 323 0
= 324 313
imp 325 83
all 326
imp 327 83
= 315 323
imp 329 83
all 330
imp 331 83
+ 111 54
+ 333 276
s 334
+ 335 0
+ 245 20
+ 337 299
= 336 338
imp 339 83
all 340
imp 341 83
+ 338 0
= 343 8
imp 344 83
all 345
imp 346 83
= 336 8
imp 348 83
all 349
imp 350 83
imp 347 351
imp 342 352
+ 224 54
+ 96 111
+ 354 355
s 356
+ 357 0
= 358 20
imp 359 83
all 360
imp 361 83
= 358 8
imp 363 83
all 364
imp 365 83
imp 92 366
imp 362 367
all 368
+ 257 130
s 320
spec 109 371 289
spec 369 370 372
spec 353 320 373
+ 371 1
= 375 370
spec 330 1 289
+ 314 1
= 378 0
* 54 8
* 54 20
s 54
+ 381 382
+ 380 383
+ 55 384
= 0 323
= 323 0
+ 216 54
+ 380 388
+ 55 389
* 1 8
+ 381 54
+ 391 392
+ 51 393
+ 390 394
+ 389 393
= 396 384
+ 54 1
= 398 54
* 1 96
+ 400 54
+ 381 401
* 54 96
+ 403 54
+ 216 404
+ 402 405
+ 403 382
+ 381 407
= 406 408
+ 55 402
+ 51 405
+ 410 411
+ 55 408
= 412 413
imp 409 414
imp 399 415
* 1 111
+ 417 54
+ 403 418
* 54 111
+ 420 54
+ 400 421
+ 419 422
= 423 8
+ 55 419
+ 51 422
+ 425 426
+ 55 8
= 427 428
imp 424 429
imp 399 430
all 431
= 398 20
* 1 224
+ 434 54
+ 420 435
* 54 224
+ 437 54
+ 417 438
+ 436 439
= 440 8
+ 55 436
+ 51 439
+ 442 443
= 444 234
imp 441 445
imp 433 446
all 447
all 448
* 1 223
+ 450 54
+ 437 451
+ 452 96
= 453 8
+ 55 452
+ 51 96
+ 455 456
= 457 234
imp 454 458
imp 433 459
all 460
all 461
all 462
+ 55 111
+ 464 456
= 465 234
imp 228 466
imp 433 467
all 468
all 469
all 470
all 471
+ 54 224
= 473 20
+ 464 232
= 475 234
imp 228 476
imp 474 477
all 478
all 479
all 480
all 481
all 482
spec 243 54 289
spec 483 1 484
spec 472 389 485
spec 463 393 486
spec 449 54 487
spec 432 384 488
spec 416 0 489
spec 3 54 289
mp 399 490 491
+ 388 392
= 493 383
+ 401 404
= 495 407
+ 55 401
+ 51 404
+ 497 498
+ 55 407
= 499 500
imp 496 501
imp 399 502
+ 418 421
= 504 8
+ 55 418
+ 51 421
+ 506 507
= 508 428
imp 505 509
imp 399 510
all 511
+ 435 438
= 513 8
+ 55 435
+ 51 438
+ 515 516
= 517 234
imp 514 518
imp 433 519
all 520
all 521
+ 451 96
= 523 8
+ 55 451
+ 525 456
= 526 234
imp 524 527
imp 433 528
all 529
all 530
all 531
spec 472 388 485
spec 532 392 533
spec 522 54 534
spec 512 383 535
spec 503 8 536
mp 399 537 491
+ 54 54
= 539 382
+ 1 54
= 541 54
+ 51 54
+ 55 54
+ 543 544
+ 55 382
= 545 546
imp 540 547
imp 542 548
= 539 8
= 545 428
imp 550 551
imp 542 552
all 553
= 541 20
= 545 234
imp 550 556
imp 555 557
all 558
all 559
+ 54 96
= 561 8
+ 55 96
+ 543 563
= 564 234
imp 562 565
imp 555 566
all 567
all 568
all 569
+ 51 111
+ 571 563
= 572 234
imp 228 573
imp 555 574
all 575
all 576
all 577
all 578
+ 1 224
= 580 20
+ 571 232
= 582 234
imp 228 583
imp 581 584
all 585
all 586
all 587
all 588
all 589
spec 243 1 289
spec 590 54 591
spec 579 54 592
spec 570 54 593
spec 560 54 594
spec 554 382 595
spec 549 20 596
spec 6 54 289
mp 542 597 598
= 539 0
s 398
= 601 147
refl 601
law 603
subst 602 398 54 491 604
addS 54 1
law 606
subst 600 601 382 605 607
mp 540 599 608
mp 494 538 609
mp 397 492 610
= 130 394
= 257 390
+ 380 402
= 322 614
= 292 0
+ 614 0
= 323 617
imp 616 618
imp 615 619
= 337 8
= 299 0
= 338 11
imp 622 623
imp 621 624
all 625
+ 333 96
= 627 8
+ 627 20
= 629 11
imp 204 630
imp 628 631
all 632
all 633
spec 211 257 289
spec 634 130 635
spec 626 390 636
spec 620 394 637
= 322 0
+ 51 389
+ 216 1
+ 391 641
+ 55 642
+ 640 643
+ 389 642
= 645 389
+ 400 1
+ 216 647
+ 402 648
= 649 402
+ 51 402
+ 55 648
+ 651 652
= 653 410
imp 650 654
imp 542 655
+ 417 1
+ 400 657
+ 419 658
= 659 8
+ 51 419
+ 55 658
+ 661 662
= 663 428
imp 660 664
imp 542 665
all 666
+ 434 1
+ 417 668
+ 436 669
= 670 8
+ 51 436
+ 55 669
+ 672 673
= 674 234
imp 671 675
imp 555 676
all 677
all 678
+ 51 452
+ 680 563
= 681 234
imp 454 682
imp 555 683
all 684
all 685
all 686
spec 579 389 592
spec 687 642 688
spec 679 54 689
spec 667 389 690
spec 656 0 691
mp 542 692 598
+ 388 641
= 694 388
+ 401 647
= 696 401
+ 51 647
+ 497 698
= 699 497
imp 697 700
imp 399 701
+ 418 657
= 703 8
+ 51 657
+ 506 705
= 706 428
imp 704 707
imp 399 708
all 709
+ 435 668
= 711 8
+ 51 668
+ 515 713
= 714 234
imp 712 715
imp 433 716
all 717
all 718
spec 532 641 533
spec 719 54 720
spec 710 388 721
spec 702 8 722
mp 399 723 491
+ 1 1
= 725 1
+ 51 1
+ 543 727
= 728 543
imp 399 729
imp 726 730
= 398 8
+ 51 8
= 728 733
imp 732 734
imp 726 735
all 736
= 725 20
= 728 234
imp 732 739
imp 738 740
all 741
all 742
+ 543 456
= 744 234
imp 562 745
imp 738 746
all 747
all 748
all 749
+ 571 456
= 751 234
imp 228 752
imp 738 753
all 754
all 755
all 756
all 757
spec 590 1 591
spec 758 54 759
spec 750 1 760
spec 743 1 761
spec 737 54 762
spec 731 20 763
spec 3 1 289
mp 726 764 765
mp 399 766 491
mp 695 724 767
mp 646 693 768
= 0 643
= 256 640
+ 391 402
= 250 772
+ 772 0
= 322 774
imp 88 775
imp 773 776
= 245 8
= 337 11
imp 204 779
imp 778 780
all 781
= 333 8
+ 333 20
= 784 11
imp 204 785
imp 783 786
all 787
all 788
spec 211 256 289
spec 789 0 790
spec 782 640 791
spec 777 643 792
= 250 0
+ 380 641
+ 51 795
+ 391 388
+ 51 797
+ 796 798
+ 795 797
= 800 389
+ 381 647
+ 216 401
+ 802 803
= 804 402
+ 51 802
+ 51 803
+ 806 807
= 808 651
imp 805 809
imp 726 810
+ 403 657
+ 400 418
+ 812 813
= 814 8
+ 51 812
+ 51 813
+ 816 817
= 818 733
imp 815 819
imp 726 820
all 821
+ 420 668
+ 417 435
+ 823 824
= 825 8
+ 51 823
+ 51 824
+ 827 828
= 829 234
imp 826 830
imp 738 831
all 832
all 833
+ 450 1
+ 437 835
+ 836 96
= 837 8
+ 51 836
+ 839 456
= 840 234
imp 838 841
imp 738 842
all 843
all 844
all 845
spec 758 795 759
spec 846 797 847
spec 834 1 848
spec 822 389 849
spec 811 0 850
mp 726 851 765
+ 641 388
= 853 388
+ 647 401
= 855 401
+ 55 647
+ 51 401
+ 857 858
= 859 497
imp 856 860
imp 399 861
+ 657 418
= 863 8
+ 55 657
+ 51 418
+ 865 866
= 867 428
imp 864 868
imp 399 869
all 870
+ 668 435
= 872 8
+ 55 668
+ 51 435
+ 874 875
= 876 234
imp 873 877
imp 433 878
all 879
all 880
+ 835 96
= 882 8
+ 55 835
+ 884 456
= 885 234
imp 883 886
imp 433 887
all 888
all 889
all 890
spec 472 641 485
spec 891 388 892
spec 881 54 893
spec 871 388 894
spec 862 8 895
mp 399 896 491
+ 727 543
= 898 543
imp 542 899
imp 726 900
= 541 8
= 898 733
imp 902 903
imp 726 904
all 905
= 898 234
imp 902 907
imp 738 908
all 909
all 910
+ 1 96
= 912 8
+ 727 456
= 914 234
imp 913 915
imp 738 916
all 917
all 918
all 919
spec 758 1 759
spec 920 54 921
spec 911 1 922
spec 906 54 923
spec 901 20 924
mp 726 925 765
mp 542 926 598
mp 854 897 927
mp 801 852 928
= 54 798
= 8 796
+ 391 802
= 20 932
= 54 0
+ 932 0
= 250 935
imp 934 936
imp 933 937
= 245 11
imp 934 939
imp 203 940
all 941
= 111 8
= 117 11
imp 204 944
imp 943 945
all 946
all 947
spec 211 8 289
spec 948 54 949
spec 942 796 950
spec 938 798 951
= 0 932
= 932 0
+ 1 8
spec 6 8 289
+ 1 795
+ 1 802
= 958 5
= 802 0
+ 8 1
add0 8
law 962
+ 8 641
+ 20 647
= 965 28
= 647 0
add0 1
law 968
= 647 2
spec 52 20 289
refl 641
law 972
subst 970 216 1 971 973
subst 967 725 1 969 974
refl 964
law 976
subst 966 641 1 975 977
+ 0 647
= 802 979
spec 56 8 289
refl 795
law 982
subst 980 380 8 981 983
subst 960 964 961 978 984
subst 960 961 8 963 985
refl 957
law 987
subst 959 795 8 986 988
+ 0 802
= 932 990
spec 52 0 289
refl 796
law 993
subst 991 51 1 992 994
subst 954 957 955 989 995
subst 954 955 8 956 996
subst 953 796 8 997 994
mp 931 952 998
= 54 797
+ 391 0
= 54 1001
imp 934 1002
spec 221 0 289
spec 220 54 1004
spec 1003 797 1005
= 54 388
= 54 217
imp 934 1008
+ 400 0
= 8 1010
imp 88 1011
all 1012
spec 221 8 289
spec 1013 54 1014
spec 1009 388 1015
= 54 54
= 54 1010
imp 934 1018
+ 417 0
= 8 1020
imp 88 1021
all 1022
spec 221 20 289
spec 1023 54 1024
spec 1019 54 1025
refl 54
law 1027
mp 1017 1026 1028
mp 1007 1016 1029
mp 1000 1006 1030
mp 930 999 1031
subst 794 799 640 929 1032
mp 771 793 1033
+ 380 648
= 0 1035
= 1035 0
add0 0
law 1038
+ 0 642
+ 8 648
= 1041 11
= 648 0
+ 1 641
+ 1 647
= 1045 5
refl 1044
law 1047
subst 1046 641 1 975 1048
= 648 979
spec 52 8 289
refl 642
law 1052
subst 1050 391 1 1051 1053
subst 1043 1044 725 1049 1054
subst 1043 725 1 969 1055
refl 1040
law 1057
subst 1042 642 1 1056 1058
+ 0 648
= 1035 1060
spec 56 0 289
refl 643
law 1063
subst 1061 55 0 1062 1064
subst 1037 1040 2 1059 1065
subst 1037 2 0 1039 1066
subst 1036 643 0 1067 1064
mp 770 1034 1068
subst 639 644 390 769 1069
mp 613 638 1070
+ 54 20
= 561 0
+ 381 1
+ 391 1074
+ 51 1075
+ 798 1076
+ 797 1075
= 1078 393
+ 403 1
+ 216 1080
+ 803 1081
= 1082 405
+ 51 1081
+ 807 1084
= 1085 411
imp 1083 1086
imp 726 1087
+ 420 1
+ 400 1089
+ 813 1090
= 1091 8
+ 51 1090
+ 817 1093
= 1094 733
imp 1092 1095
imp 726 1096
all 1097
+ 437 1
+ 417 1099
+ 824 1100
= 1101 8
+ 51 1100
+ 828 1103
= 1104 234
imp 1102 1105
imp 738 1106
all 1107
all 1108
+ 434 451
+ 1110 96
= 1111 8
+ 51 1110
+ 1113 456
= 1114 234
imp 1112 1115
imp 738 1116
all 1117
all 1118
all 1119
spec 758 797 759
spec 1120 1075 1121
spec 1109 1 1122
spec 1098 393 1123
spec 1088 0 1124
mp 726 1125 765
+ 388 1074
= 1127 392
+ 401 1080
= 1129 404
+ 51 1080
+ 858 1131
= 1132 498
imp 1130 1133
imp 726 1134
+ 418 1089
= 1136 8
+ 51 1089
+ 866 1138
= 1139 733
imp 1137 1140
imp 726 1141
all 1142
+ 435 1099
= 1144 8
+ 51 1099
+ 875 1146
= 1147 234
imp 1145 1148
imp 738 1149
all 1150
all 1151
+ 51 451
+ 1153 456
= 1154 234
imp 524 1155
imp 738 1156
all 1157
all 1158
all 1159
spec 758 388 759
spec 1160 1074 1161
spec 1152 1 1162
spec 1143 392 1163
spec 1135 8 1164
mp 726 1165 765
+ 55 1
+ 543 1167
= 1168 544
imp 399 1169
imp 542 1170
= 1168 428
imp 732 1172
imp 542 1173
all 1174
= 1168 234
imp 732 1176
imp 555 1177
all 1178
all 1179
spec 570 1 593
spec 1180 54 1181
spec 1175 54 1182
spec 1171 20 1183
mp 542 1184 598
mp 399 1185 491
mp 1128 1166 1186
mp 1079 1126 1187
= 20 1076
+ 391 803
= 54 1190
= 96 0
+ 1190 0
= 561 1193
imp 1192 1194
imp 1191 1195
= 54 8
= 111 0
+ 54 111
= 1199 11
imp 1198 1200
imp 1197 1201
all 1202
= 1072 11
imp 204 1204
imp 1197 1205
all 1206
all 1207
spec 211 54 289
spec 1208 20 1209
spec 1203 798 1210
spec 1196 1076 1211
mp 930 1212 1031
+ 391 1081
= 0 1214
= 1214 0
+ 1 20
spec 6 20 289
+ 1 1075
+ 1 1081
= 1220 5
= 1081 0
+ 1 1074
+ 1 1080
= 1224 5
= 1080 0
+ 20 1
add0 20
law 1228
= 1080 2
spec 56 20 289
refl 1074
law 1232
subst 1230 381 20 1231 1233
subst 1226 1227 20 1229 1234
refl 1223
law 1236
subst 1225 1074 20 1235 1237
+ 0 1080
= 1081 1239
refl 1075
law 1241
subst 1240 391 1 1051 1242
subst 1222 1223 1217 1238 1243
subst 1222 1217 20 1218 1244
refl 1219
law 1246
subst 1221 1075 20 1245 1247
+ 0 1081
= 1214 1249
refl 1076
law 1251
subst 1250 51 1 992 1252
subst 1216 1219 1217 1248 1253
subst 1216 1217 20 1218 1254
subst 1215 1076 20 1255 1252
mp 1189 1213 1256
subst 1073 1077 394 1188 1257
spec 214 20 289
subst 616 1072 394 1258 1259
mp 612 1071 1260
subst 387 395 385 611 1261
refl 370
law 1263
subst 386 370 385 1262 1264
+ 51 642
+ 385 1266
+ 384 642
= 1268 384
+ 408 648
= 1270 408
+ 51 648
+ 413 1272
= 1273 413
imp 1271 1274
imp 399 1275
+ 420 382
+ 403 1277
+ 1278 658
= 1279 8
+ 55 1278
+ 51 658
+ 1281 1282
= 1283 428
imp 1280 1284
imp 399 1285
all 1286
+ 437 382
+ 420 1288
+ 1289 669
= 1290 8
+ 55 1289
+ 51 669
+ 1292 1293
= 1294 234
imp 1291 1295
imp 433 1296
all 1297
all 1298
* 54 223
+ 1300 382
+ 437 1301
+ 1302 96
= 1303 8
+ 55 1302
+ 1305 456
= 1306 234
imp 1304 1307
imp 433 1308
all 1309
all 1310
all 1311
spec 472 384 485
spec 1312 642 1313
spec 1299 54 1314
spec 1287 384 1315
spec 1276 0 1316
mp 399 1317 491
+ 383 641
= 1319 383
+ 407 647
= 1321 407
+ 500 698
= 1323 500
imp 1322 1324
imp 399 1325
+ 1277 657
= 1327 8
+ 55 1277
+ 1329 705
= 1330 428
imp 1328 1331
imp 399 1332
all 1333
+ 1288 668
= 1335 8
+ 55 1288
+ 1337 713
= 1338 234
imp 1336 1339
imp 433 1340
all 1341
all 1342
+ 1301 96
= 1344 8
+ 55 1301
+ 1346 456
= 1347 234
imp 1345 1348
imp 433 1349
all 1350
all 1351
all 1352
spec 472 383 485
spec 1353 641 1354
spec 1343 54 1355
spec 1334 383 1356
spec 1326 8 1357
mp 399 1358 491
+ 382 1
= 1360 382
+ 546 727
= 1362 546
imp 1361 1363
imp 399 1364
= 1360 8
= 1362 428
imp 1366 1367
imp 399 1368
all 1369
= 1362 234
imp 1366 1371
imp 433 1372
all 1373
all 1374
+ 382 96
= 1376 8
+ 546 456
= 1378 234
imp 1377 1379
imp 433 1380
all 1381
all 1382
all 1383
spec 472 382 485
spec 1384 1 1385
spec 1375 54 1386
spec 1370 382 1387
spec 1365 20 1388
mp 399 1389 491
spec 3 382 289
mp 1361 1390 1391
mp 1320 1359 1392
mp 1269 1318 1393
= 1 1266
= 371 385
+ 380 408
= 314 1397
= 1 0
+ 1397 0
= 378 1400
imp 1399 1401
imp 1398 1402
= 335 8
+ 335 1
= 1405 11
imp 1399 1406
imp 1404 1407
all 1408
= 357 8
+ 357 20
= 1411 11
imp 204 1412
imp 1410 1413
all 1414
all 1415
spec 211 371 289
spec 1416 1 1417
spec 1409 385 1418
spec 1403 1266 1419
= 314 0
+ 54 320
+ 54 313
= 1423 0
+ 380 392
+ 55 1425
+ 798 1426
+ 797 1425
= 1428 384
+ 381 404
+ 803 1430
= 1431 408
+ 55 1430
+ 807 1433
= 1434 413
imp 1432 1435
imp 542 1436
+ 403 421
+ 813 1438
= 1439 8
+ 55 1438
+ 817 1441
= 1442 428
imp 1440 1443
imp 542 1444
all 1445
+ 420 438
+ 824 1447
= 1448 8
+ 55 1447
+ 828 1450
= 1451 234
imp 1449 1452
imp 555 1453
all 1454
all 1455
+ 1113 563
= 1457 234
imp 1112 1458
imp 555 1459
all 1460
all 1461
all 1462
spec 579 797 592
spec 1463 1425 1464
spec 1456 54 1465
spec 1446 384 1466
spec 1437 0 1467
mp 542 1468 598
+ 55 404
+ 858 1470
= 1471 500
imp 496 1472
imp 542 1473
+ 55 421
+ 866 1475
= 1476 428
imp 505 1477
imp 542 1478
all 1479
+ 55 438
+ 875 1481
= 1482 234
imp 514 1483
imp 555 1484
all 1485
all 1486
+ 1153 563
= 1488 234
imp 524 1489
imp 555 1490
all 1491
all 1492
all 1493
spec 579 388 592
spec 1494 392 1495
spec 1487 54 1496
spec 1480 383 1497
spec 1474 8 1498
mp 542 1499 598
mp 494 1500 609
mp 1429 1469 1501
= 320 1426
= 313 0
= 1423 1193
imp 1504 1505
imp 1191 1506
= 334 0
+ 54 334
= 1509 11
imp 1508 1510
imp 1197 1511
all 1512
spec 1208 320 1209
spec 1513 798 1514
spec 1507 1426 1515
mp 930 1516 1031
+ 55 795
+ 394 1518
+ 393 795
= 1520 1425
+ 405 802
= 1522 1430
+ 55 802
+ 411 1524
= 1525 1433
imp 1523 1526
imp 542 1527
+ 422 812
= 1529 8
+ 55 812
+ 426 1531
= 1532 428
imp 1530 1533
imp 542 1534
all 1535
+ 439 823
= 1537 8
+ 55 823
+ 443 1539
= 1540 234
imp 1538 1541
imp 555 1542
all 1543
all 1544
+ 1300 54
+ 434 1546
+ 1547 96
= 1548 8
+ 51 1547
+ 1550 563
= 1551 234
imp 1549 1552
imp 555 1553
all 1554
all 1555
all 1556
spec 579 393 592
spec 1557 795 1558
spec 1545 54 1559
spec 1536 1425 1560
spec 1528 0 1561
mp 542 1562 598
+ 392 641
= 1564 392
+ 404 647
= 1566 404
+ 498 857
= 1568 1470
imp 1567 1569
imp 542 1570
+ 421 657
= 1572 8
+ 507 865
= 1574 428
imp 1573 1575
imp 542 1576
all 1577
+ 438 668
= 1579 8
+ 516 874
= 1581 234
imp 1580 1582
imp 555 1583
all 1584
all 1585
+ 1546 96
= 1587 8
+ 51 1546
+ 1589 563
= 1590 234
imp 1588 1591
imp 555 1592
all 1593
all 1594
all 1595
spec 579 392 592
spec 1596 641 1597
spec 1586 54 1598
spec 1578 392 1599
spec 1571 8 1600
mp 542 1601 598
+ 544 727
= 1603 544
imp 399 1604
imp 399 1605
= 1603 428
imp 732 1607
imp 399 1608
all 1609
= 1603 234
imp 732 1611
imp 433 1612
all 1613
all 1614
+ 544 456
= 1616 234
imp 562 1617
imp 433 1618
all 1619
all 1620
all 1621
spec 472 54 485
spec 1622 1 1623
spec 1615 54 1624
spec 1610 54 1625
spec 1606 20 1626
mp 399 1627 491
mp 399 1628 491
mp 1565 1602 1629
mp 1521 1563 1630
= 16 1518
= 250 394
+ 391 405
= 245 1634
+ 1634 0
= 313 1636
imp 286 1637
imp 1635 1638
= 276 0
= 334 11
imp 1640 1641
imp 783 1642
all 1643
= 354 8
+ 354 20
= 1646 11
imp 204 1647
imp 1645 1648
all 1649
all 1650
spec 211 250 289
spec 1651 16 1652
spec 1644 394 1653
spec 1639 1518 1654
= 245 0
+ 1076 798
+ 1075 797
= 1658 393
+ 1081 803
= 1660 405
+ 1084 807
= 1662 411
imp 1661 1663
imp 726 1664
+ 1090 813
= 1666 8
+ 1093 817
= 1668 733
imp 1667 1669
imp 726 1670
all 1671
+ 1100 824
= 1673 8
+ 1103 828
= 1675 234
imp 1674 1676
imp 738 1677
all 1678
all 1679
+ 1300 1
+ 434 1681
+ 1682 96
= 1683 8
+ 51 1682
+ 1685 456
= 1686 234
imp 1684 1687
imp 738 1688
all 1689
all 1690
all 1691
spec 758 1075 759
spec 1692 797 1693
spec 1680 1 1694
spec 1672 393 1695
spec 1665 0 1696
mp 726 1697 765
+ 1074 388
= 1699 392
+ 1080 401
= 1701 404
+ 1131 858
= 1703 498
imp 1702 1704
imp 726 1705
+ 1089 418
= 1707 8
+ 1138 866
= 1709 733
imp 1708 1710
imp 726 1711
all 1712
+ 1099 435
= 1714 8
+ 1146 875
= 1716 234
imp 1715 1717
imp 738 1718
all 1719
all 1720
+ 1681 96
= 1722 8
+ 51 1681
+ 1724 456
= 1725 234
imp 1723 1726
imp 738 1727
all 1728
all 1729
all 1730
spec 758 1074 759
spec 1731 388 1732
spec 1721 1 1733
spec 1713 392 1734
spec 1706 8 1735
mp 726 1736 765
+ 1167 543
= 1738 544
imp 542 1739
imp 399 1740
= 1738 428
imp 902 1742
imp 399 1743
all 1744
= 1738 234
imp 902 1746
imp 433 1747
all 1748
all 1749
+ 1167 456
= 1751 234
imp 913 1752
imp 433 1753
all 1754
all 1755
all 1756
spec 472 1 485
spec 1757 54 1758
spec 1750 54 1759
spec 1745 54 1760
spec 1741 20 1761
mp 399 1762 491
mp 542 1763 598
mp 1700 1737 1764
mp 1659 1698 1765
= 96 1214
+ 1214 0
= 245 1768
imp 934 1769
imp 1767 1770
= 333 11
imp 934 1772
imp 943 1773
all 1774
= 224 8
+ 224 20
= 1777 11
imp 204 1778
imp 1776 1779
all 1780
all 1781
spec 211 20 289
spec 1782 54 1783
spec 1775 1076 1784
spec 1771 798 1785
mp 1189 1786 1256
mp 930 1787 1031
subst 1656 1657 394 1766 1788
mp 1633 1655 1789
+ 643 796
+ 642 795
= 1792 795
+ 648 802
= 1794 802
+ 652 806
= 1796 1524
imp 1795 1797
imp 399 1798
+ 658 812
= 1800 8
+ 662 816
= 1802 428
imp 1801 1803
imp 399 1804
all 1805
+ 669 823
= 1807 8
+ 673 827
= 1809 234
imp 1808 1810
imp 433 1811
all 1812
all 1813
+ 434 835
+ 1815 96
= 1816 8
+ 55 1815
+ 1818 456
= 1819 234
imp 1817 1820
imp 433 1821
all 1822
all 1823
all 1824
spec 472 642 485
spec 1825 795 1826
spec 1814 54 1827
spec 1806 795 1828
spec 1799 0 1829
mp 399 1830 491
+ 641 641
= 1832 641
+ 647 647
= 1834 647
+ 698 857
= 1836 857
imp 1835 1837
imp 542 1838
+ 657 657
= 1840 8
+ 705 865
= 1842 428
imp 1841 1843
imp 542 1844
all 1845
+ 668 668
= 1847 8
+ 713 874
= 1849 234
imp 1848 1850
imp 555 1851
all 1852
all 1853
+ 51 835
+ 1855 563
= 1856 234
imp 883 1857
imp 555 1858
all 1859
all 1860
all 1861
spec 579 641 592
spec 1862 641 1863
spec 1854 54 1864
spec 1846 641 1865
spec 1839 8 1866
mp 542 1867 598
+ 727 727
= 1869 727
imp 726 1870
imp 726 1871
= 725 8
= 1869 733
imp 1873 1874
imp 726 1875
all 1876
= 1869 234
imp 1873 1878
imp 738 1879
all 1880
all 1881
spec 920 1 921
spec 1882 1 1883
spec 1877 1 1884
spec 1872 20 1885
mp 726 1886 765
mp 726 1887 765
mp 1833 1868 1888
mp 1793 1831 1889
= 8 1035
+ 1035 0
= 266 1892
imp 204 1893
imp 1891 1894
= 276 11
imp 1192 1896
imp 40 1897
all 1898
spec 211 0 289
spec 210 8 1900
spec 1899 643 1901
spec 1895 796 1902
mp 770 1903 1068
mp 931 1904 998
subst 286 1791 1518 1890 1905
mp 1632 1790 1906
subst 1504 1519 1426 1631 1907
mp 1503 1517 1908
subst 1424 1427 385 1502 1909
spec 214 320 289
subst 1421 1422 385 1910 1911
mp 1396 1420 1912
= 1 642
= 1 1001
imp 1399 1915
spec 220 1 1004
spec 1916 642 1917
= 1 641
= 1 217
imp 1399 1920
spec 1013 1 1014
spec 1921 641 1922
= 1 1
= 1 1010
imp 1399 1925
spec 1023 1 1024
spec 1926 1 1927
refl 1
law 1929
mp 1924 1928 1930
mp 1919 1923 1931
mp 1914 1918 1932
mp 1395 1913 1933
subst 379 1267 385 1394 1934
subst 379 385 370 1265 1935
mp 376 377 1936
intro 1937
mp 332 374 1938
+ 322 0
= 1940 245
imp 1941 83
all 1942
imp 1943 83
+ 337 0
= 1945 333
imp 1946 83
all 1947
imp 1948 83
+ 333 8
= 343 1950
imp 1951 83
all 1952
imp 1953 83
imp 304 1954
imp 1949 1955
+ 627 0
= 1957 354
imp 1958 83
all 1959
imp 1960 83
+ 629 0
+ 354 8
= 1962 1963
imp 1964 83
all 1965
imp 1966 83
imp 92 1967
imp 1961 1968
all 1969
+ 354 111
+ 1971 0
= 1972 96
imp 1973 83
all 1974
imp 1975 83
+ 1971 20
+ 1977 0
= 1978 119
imp 1979 83
all 1980
imp 1981 83
imp 92 1982
imp 1976 1983
all 1984
all 1985
spec 128 257 289
spec 1986 250 1987
spec 1970 130 1988
spec 1956 16 1989
= 1945 8
imp 1991 83
all 1992
imp 1993 83
imp 639 1994
spec 94 257 289
spec 1995 250 1996
mp 258 1997 289
mp 1944 1990 1998
mp 297 1999 289
mp 328 1939 2000
mp 319 321 2001
intro 2002
mp 298 312 2003
mp 275 291 2004
s 266
+ 2006 0
= 2007 96
imp 2008 83
all 2009
imp 2010 83
imp 2011 83
s 276
+ 2013 0
= 2014 8
imp 2015 83
all 2016
imp 2017 83
imp 2018 83
imp 2019 285
spec 201 16 289
spec 2020 20 2021
+ 322 96
s 2023
+ 2024 0
= 2025 2023
imp 2026 83
all 2027
imp 2028 83
+ 257 20
spec 143 2030 289
+ 245 2006
+ 2032 0
= 2033 2023
imp 2034 83
all 2035
imp 2036 83
= 2025 2032
imp 2038 83
all 2039
imp 2040 83
+ 337 111
s 2042
+ 2043 0
+ 333 2013
= 2044 2045
imp 2046 83
all 2047
imp 2048 83
+ 2045 0
= 2050 8
imp 2051 83
all 2052
imp 2053 83
= 2044 8
imp 2055 83
all 2056
imp 2057 83
imp 2054 2058
imp 2049 2059
+ 627 224
s 2061
+ 2062 0
= 2063 20
imp 2064 83
all 2065
imp 2066 83
= 2063 8
imp 2068 83
all 2069
imp 2070 83
imp 92 2071
imp 2067 2072
all 2073
s 16
+ 250 2075
s 2030
spec 109 2077 289
spec 2074 2076 2078
spec 2060 2030 2079
+ 2077 1
= 2081 2076
spec 2039 1 289
+ 2024 1
= 2084 0
= 0 2032
= 2032 0
+ 394 390
+ 393 389
= 2089 384
+ 405 402
= 2091 408
+ 411 410
= 2093 413
imp 2092 2094
imp 542 2095
+ 422 419
= 2097 8
+ 426 425
= 2099 428
imp 2098 2100
imp 542 2101
all 2102
+ 439 436
= 2104 8
+ 443 442
= 2106 234
imp 2105 2107
imp 555 2108
all 2109
all 2110
spec 1557 389 1558
spec 2111 54 2112
spec 2103 384 2113
spec 2096 0 2114
mp 542 2115 598
+ 392 388
= 2117 383
+ 404 401
= 2119 407
+ 498 497
= 2121 500
imp 2120 2122
imp 542 2123
+ 421 418
= 2125 8
+ 507 506
= 2127 428
imp 2126 2128
imp 542 2129
all 2130
+ 438 435
= 2132 8
+ 516 515
= 2134 234
imp 2133 2135
imp 555 2136
all 2137
all 2138
spec 1596 388 1597
spec 2139 54 2140
spec 2131 383 2141
spec 2124 8 2142
mp 542 2143 598
+ 544 543
= 2145 546
imp 540 2146
imp 399 2147
= 2145 428
imp 550 2149
imp 399 2150
all 2151
= 2145 234
imp 550 2153
imp 433 2154
all 2155
all 2156
spec 1622 54 1623
spec 2157 54 2158
spec 2152 382 2159
spec 2148 20 2160
mp 399 2161 491
mp 540 2162 608
mp 2118 2144 2163
mp 2090 2116 2164
= 2075 390
= 2006 0
= 2032 1636
imp 2167 2168
imp 1635 2169
= 2013 0
= 2045 11
imp 2171 2172
imp 783 2173
all 2174
spec 1651 2075 1652
spec 2175 394 2176
spec 2170 390 2177
mp 1633 2178 1789
+ 54 16
+ 54 266
= 2181 0
+ 798 1518
+ 797 795
= 2184 389
+ 803 802
= 2186 402
+ 807 1524
= 2188 410
imp 2187 2189
imp 542 2190
+ 813 812
= 2192 8
+ 817 1531
= 2194 428
imp 2193 2195
imp 542 2196
all 2197
+ 824 823
= 2199 8
+ 828 1539
= 2201 234
imp 2200 2202
imp 555 2203
all 2204
all 2205
spec 1463 795 1464
spec 2206 54 2207
spec 2198 389 2208
spec 2191 0 2209
mp 542 2210 598
+ 858 857
= 2212 497
imp 697 2213
imp 542 2214
+ 866 865
= 2216 428
imp 704 2217
imp 542 2218
all 2219
+ 875 874
= 2221 234
imp 712 2222
imp 555 2223
all 2224
all 2225
spec 1494 641 1495
spec 2226 54 2227
spec 2220 388 2228
spec 2215 8 2229
mp 542 2230 598
mp 695 2231 767
mp 2185 2211 2232
= 2181 1193
imp 286 2234
imp 1191 2235
+ 54 276
= 2237 11
imp 1640 2238
imp 1197 2239
all 2240
spec 1208 16 1209
spec 2241 798 2242
spec 2236 1518 2243
mp 930 2244 1031
mp 1632 2245 1906
subst 2182 2183 390 2233 2246
spec 214 16 289
subst 2167 2180 390 2247 2248
mp 2166 2179 2249
subst 2087 2088 385 2165 2250
refl 2076
law 2252
subst 2086 2076 385 2251 2253
= 2077 385
= 2024 1397
= 2084 1400
imp 1399 2257
imp 2256 2258
= 2043 8
+ 2043 1
= 2261 11
imp 1399 2262
imp 2260 2263
all 2264
= 2062 8
+ 2062 20
= 2267 11
imp 204 2268
imp 2266 2269
all 2270
all 2271
spec 211 2077 289
spec 2272 1 2273
spec 2265 385 2274
spec 2259 1266 2275
= 2024 0
+ 54 2030
+ 54 2023
= 2279 0
= 2030 1426
= 2023 0
= 2279 1193
imp 2282 2283
imp 1191 2284
= 2042 0
+ 54 2042
= 2287 11
imp 2286 2288
imp 1197 2289
all 2290
spec 1208 2030 1209
spec 2291 798 2292
spec 2285 1426 2293
mp 930 2294 1031
+ 390 1076
+ 389 1075
= 2297 1425
+ 402 1081
= 2299 1430
+ 410 1084
= 2301 1433
imp 2300 2302
imp 399 2303
+ 419 1090
= 2305 8
+ 425 1093
= 2307 428
imp 2306 2308
imp 399 2309
all 2310
+ 436 1100
= 2312 8
+ 442 1103
= 2314 234
imp 2313 2315
imp 433 2316
all 2317
all 2318
spec 463 1075 486
spec 2319 54 2320
spec 2311 1425 2321
spec 2304 0 2322
mp 399 2323 491
+ 497 1131
= 2325 1470
imp 1130 2326
imp 399 2327
+ 506 1138
= 2329 428
imp 1137 2330
imp 399 2331
all 2332
+ 515 1146
= 2334 234
imp 1145 2335
imp 433 2336
all 2337
all 2338
spec 532 1074 533
spec 2339 54 2340
spec 2333 392 2341
spec 2328 8 2342
mp 399 2343 491
mp 1128 2344 1186
mp 2298 2324 2345
= 2023 617
imp 1192 2347
imp 615 2348
= 2042 11
imp 1198 2350
imp 621 2351
all 2352
spec 634 20 635
spec 2353 390 2354
spec 2349 1076 2355
mp 613 2356 1070
mp 1189 2357 1256
subst 2282 2296 1426 2346 2358
mp 2281 2295 2359
subst 2280 1427 385 1502 2360
spec 214 2030 289
subst 2277 2278 385 2361 2362
mp 2255 2276 2363
mp 1395 2364 1933
subst 2085 1267 385 1394 2365
subst 2085 385 2076 2254 2366
mp 2082 2083 2367
intro 2368
mp 2041 2080 2369
= 260 322
imp 2371 83
all 2372
imp 2373 83
+ 333 0
= 2375 337
imp 2376 83
all 2377
imp 2378 83
+ 337 8
= 2050 2380
imp 2381 83
all 2382
imp 2383 83
imp 2018 2384
imp 2379 2385
+ 354 0
= 2387 627
imp 2388 83
all 2389
imp 2390 83
+ 1646 0
+ 627 8
= 2392 2393
imp 2394 83
all 2395
imp 2396 83
imp 92 2397
imp 2391 2398
all 2399
+ 223 54
+ 2401 0
= 2402 96
imp 2403 83
all 2404
imp 2405 83
+ 2401 20
+ 2407 0
= 2408 119
imp 2409 83
all 2410
imp 2411 83
imp 92 2412
imp 2406 2413
all 2414
all 2415
spec 128 250 289
spec 2416 257 2417
spec 2400 2075 2418
spec 2386 20 2419
= 250 257
= 2375 8
imp 2422 83
all 2423
imp 2424 83
imp 1656 2425
spec 94 250 289
spec 2426 257 2427
= 0 322
refl 257
law 2430
subst 2429 257 250 289 2431
mp 2421 2428 2432
mp 2374 2420 2433
mp 2011 2434 289
mp 2037 2370 2435
mp 2029 2031 2436
intro 2437
mp 2012 2022 2438
mp 270 2005 2439
intro 2440
s 245
+ 2442 0
= 2443 250
imp 2444 83
all 2445
imp 2446 83
imp 2447 83
s 333
+ 2449 0
= 2450 8
imp 2451 83
all 2452
imp 2453 83
imp 2454 83
= 11 333
imp 2456 83
all 2457
imp 2458 83
imp 2455 2459
spec 201 250 289
spec 2460 256 2461
+ 245 250
s 2463
+ 2464 0
= 2465 2463
imp 2466 83
all 2467
imp 2468 83
+ 250 256
spec 143 2470 289
+ 130 2442
+ 2472 0
= 2473 2463
imp 2474 83
all 2475
imp 2476 83
= 2465 2472
imp 2478 83
all 2479
imp 2480 83
+ 333 245
s 2482
+ 2483 0
+ 292 2449
= 2484 2485
imp 2486 83
all 2487
imp 2488 83
+ 2485 0
= 2490 8
imp 2491 83
all 2492
imp 2493 83
= 2484 8
imp 2495 83
all 2496
imp 2497 83
imp 2494 2498
imp 2489 2499
+ 354 333
s 2501
+ 2502 0
= 2503 20
imp 2504 83
all 2505
imp 2506 83
= 2503 8
imp 2508 83
all 2509
imp 2510 83
imp 92 2511
imp 2507 2512
all 2513
s 250
+ 9 2515
s 2470
spec 109 2517 289
spec 2514 2516 2518
spec 2500 2470 2519
+ 2517 1
= 2521 2516
spec 2479 1 289
+ 2464 1
= 2524 0
s 382
+ 381 2526
+ 380 2527
+ 51 2528
= 0 2472
= 2472 0
+ 391 383
+ 51 2532
+ 640 2533
+ 389 2532
= 2535 2528
+ 216 407
+ 402 2537
+ 403 2526
+ 381 2539
= 2538 2540
+ 51 2537
+ 651 2542
+ 51 2540
= 2543 2544
imp 2541 2545
imp 726 2546
+ 400 1277
+ 419 2548
= 2549 8
+ 51 2548
+ 661 2551
= 2552 733
imp 2550 2553
imp 726 2554
all 2555
+ 417 1288
+ 436 2557
= 2558 8
+ 51 2557
+ 672 2560
= 2561 234
imp 2559 2562
imp 738 2563
all 2564
all 2565
+ 680 456
= 2567 234
imp 454 2568
imp 738 2569
all 2570
all 2571
all 2572
spec 758 389 759
spec 2573 2532 2574
spec 2566 1 2575
spec 2556 2528 2576
spec 2547 0 2577
mp 726 2578 765
+ 388 383
= 2580 2527
+ 401 407
= 2582 2539
+ 51 407
+ 497 2584
+ 55 2539
= 2585 2586
imp 2583 2587
imp 399 2588
+ 418 1277
= 2590 8
+ 51 1277
+ 506 2592
= 2593 428
imp 2591 2594
imp 399 2595
all 2596
+ 435 1288
= 2598 8
+ 51 1288
+ 515 2600
= 2601 234
imp 2599 2602
imp 433 2603
all 2604
all 2605
spec 532 383 533
spec 2606 54 2607
spec 2597 2527 2608
spec 2589 8 2609
mp 399 2610 491
+ 54 382
= 2612 2526
+ 543 546
+ 55 2526
= 2614 2615
imp 2613 2616
imp 542 2617
= 2612 8
= 2614 428
imp 2619 2620
imp 542 2621
all 2622
= 2614 234
imp 2619 2624
imp 555 2625
all 2626
all 2627
spec 570 382 593
spec 2628 54 2629
spec 2623 2526 2630
spec 2618 20 2631
mp 542 2632 598
= 2612 0
+ 382 54
= 2635 0
s 1360
= 2637 147
refl 2637
law 2639
subst 2638 1360 382 1391 2640
addS 382 1
law 2642
subst 2636 2637 2526 2641 2643
+ 0 54
= 213 2645
spec 18 54 289
spec 2646 382 2647
subst 2634 2635 2526 2644 2648
mp 2613 2633 2649
mp 2581 2611 2650
mp 2536 2579 2651
= 2515 2533
= 9 640
= 130 772
= 2442 0
= 2472 774
imp 2656 2657
imp 2655 2658
= 292 8
= 2449 0
= 2485 11
imp 2661 2662
imp 2660 2663
all 2664
= 299 8
+ 299 20
= 2667 11
imp 204 2668
imp 2666 2669
all 2670
all 2671
spec 211 9 289
spec 2672 2515 2673
spec 2665 640 2674
spec 2659 2533 2675
= 130 0
+ 54 8
= 1072 0
+ 798 796
+ 807 806
= 2681 651
imp 2187 2682
imp 726 2683
+ 817 816
= 2685 733
imp 2193 2686
imp 726 2687
all 2688
+ 828 827
= 2690 234
imp 2200 2691
imp 738 2692
all 2693
all 2694
spec 1120 795 1121
spec 2695 1 2696
spec 2689 389 2697
spec 2684 0 2698
mp 726 2699 765
mp 2185 2700 2232
= 1072 1193
imp 204 2702
imp 1191 2703
= 561 11
imp 1192 2705
imp 1197 2706
all 2707
spec 1208 8 1209
spec 2708 798 2709
spec 2704 796 2710
mp 930 2711 1031
mp 931 2712 998
subst 2679 2680 640 2701 2713
spec 214 8 289
subst 2677 2678 640 2714 2715
mp 2654 2676 2716
+ 54 250
+ 54 245
= 2719 0
+ 798 394
+ 797 393
= 2722 2532
+ 803 405
= 2724 2537
+ 807 411
= 2726 2542
imp 2725 2727
imp 726 2728
+ 813 422
= 2730 8
+ 817 426
= 2732 733
imp 2731 2733
imp 726 2734
all 2735
+ 824 439
= 2737 8
+ 828 443
= 2739 234
imp 2738 2740
imp 738 2741
all 2742
all 2743
spec 1120 393 1121
spec 2744 1 2745
spec 2736 2532 2746
spec 2729 0 2747
mp 726 2748 765
+ 858 498
= 2750 2584
imp 496 2751
imp 726 2752
+ 866 507
= 2754 733
imp 505 2755
imp 726 2756
all 2757
+ 875 516
= 2759 234
imp 514 2760
imp 738 2761
all 2762
all 2763
spec 1160 392 1161
spec 2764 1 2765
spec 2758 383 2766
spec 2753 8 2767
mp 726 2768 765
mp 494 2769 609
mp 2723 2749 2770
= 2719 1193
imp 1656 2772
imp 1191 2773
= 333 0
+ 54 333
= 2776 11
imp 2775 2777
imp 1197 2778
all 2779
spec 1208 250 1209
spec 2780 798 2781
spec 2774 394 2782
mp 930 2783 1031
mp 1633 2784 1789
subst 2720 2721 2533 2771 2785
spec 214 250 289
subst 2656 2718 2533 2786 2787
mp 2653 2717 2788
subst 2531 2534 2529 2652 2789
refl 2516
law 2791
subst 2530 2516 2529 2790 2792
+ 2529 1266
+ 2528 642
= 2795 2528
+ 2540 648
= 2797 2540
+ 2544 1272
= 2799 2544
imp 2798 2800
imp 726 2801
+ 420 2526
+ 403 2803
+ 2804 658
= 2805 8
+ 51 2804
+ 2807 1282
= 2808 733
imp 2806 2809
imp 726 2810
all 2811
+ 437 2526
+ 420 2813
+ 2814 669
= 2815 8
+ 51 2814
+ 2817 1293
= 2818 234
imp 2816 2819
imp 738 2820
all 2821
all 2822
+ 1300 2526
+ 437 2824
+ 2825 96
= 2826 8
+ 51 2825
+ 2828 456
= 2829 234
imp 2827 2830
imp 738 2831
all 2832
all 2833
all 2834
spec 758 2528 759
spec 2835 642 2836
spec 2823 1 2837
spec 2812 2528 2838
spec 2802 0 2839
mp 726 2840 765
+ 2527 641
= 2842 2527
+ 2539 647
= 2844 2539
+ 2586 698
= 2846 2586
imp 2845 2847
imp 399 2848
+ 2803 657
= 2850 8
+ 55 2803
+ 2852 705
= 2853 428
imp 2851 2854
imp 399 2855
all 2856
+ 2813 668
= 2858 8
+ 55 2813
+ 2860 713
= 2861 234
imp 2859 2862
imp 433 2863
all 2864
all 2865
+ 2824 96
= 2867 8
+ 55 2824
+ 2869 456
= 2870 234
imp 2868 2871
imp 433 2872
all 2873
all 2874
all 2875
spec 472 2527 485
spec 2876 641 2877
spec 2866 54 2878
spec 2857 2527 2879
spec 2849 8 2880
mp 399 2881 491
+ 2526 1
= 2883 2526
+ 2615 727
= 2885 2615
imp 2884 2886
imp 399 2887
= 2883 8
= 2885 428
imp 2889 2890
imp 399 2891
all 2892
= 2885 234
imp 2889 2894
imp 433 2895
all 2896
all 2897
+ 2526 96
= 2899 8
+ 2615 456
= 2901 234
imp 2900 2902
imp 433 2903
all 2904
all 2905
all 2906
spec 472 2526 485
spec 2907 1 2908
spec 2898 54 2909
spec 2893 2526 2910
spec 2888 20 2911
mp 399 2912 491
spec 3 2526 289
mp 2884 2913 2914
mp 2843 2882 2915
mp 2796 2841 2916
= 2517 2529
+ 391 2540
= 2464 2919
+ 2919 0
= 2524 2921
imp 1399 2922
imp 2920 2923
= 2483 8
+ 2483 1
= 2926 11
imp 1399 2927
imp 2925 2928
all 2929
= 2502 8
+ 2502 20
= 2932 11
imp 204 2933
imp 2931 2934
all 2935
all 2936
spec 211 2517 289
spec 2937 1 2938
spec 2930 2529 2939
spec 2924 1266 2940
= 2464 0
+ 54 2470
+ 54 2463
= 2944 0
+ 51 384
+ 798 2946
+ 797 384
= 2948 2528
+ 803 408
= 2950 2540
+ 51 408
+ 807 2952
= 2953 2544
imp 2951 2954
imp 726 2955
+ 813 1278
= 2957 8
+ 51 1278
+ 817 2959
= 2960 733
imp 2958 2961
imp 726 2962
all 2963
+ 824 1289
= 2965 8
+ 51 1289
+ 828 2967
= 2968 234
imp 2966 2969
imp 738 2970
all 2971
all 2972
spec 1120 384 1121
spec 2973 1 2974
spec 2964 2528 2975
spec 2956 0 2976
mp 726 2977 765
+ 858 500
= 2979 2586
imp 2583 2980
imp 542 2981
+ 866 1329
= 2983 428
imp 2591 2984
imp 542 2985
all 2986
+ 875 1337
= 2988 234
imp 2599 2989
imp 555 2990
all 2991
all 2992
spec 1494 383 1495
spec 2993 54 2994
spec 2987 2527 2995
spec 2982 8 2996
mp 542 2997 598
mp 2581 2998 2650
mp 2949 2978 2999
= 2470 2946
= 2463 0
= 2944 1193
imp 3002 3003
imp 1191 3004
= 2482 0
+ 54 2482
= 3007 11
imp 3006 3008
imp 1197 3009
all 3010
spec 1208 2470 1209
spec 3011 798 3012
spec 3005 2946 3013
mp 930 3014 1031
+ 394 640
+ 411 651
= 3017 2952
imp 2092 3018
imp 726 3019
+ 426 661
= 3021 733
imp 2098 3022
imp 726 3023
all 3024
+ 443 672
= 3026 234
imp 2105 3027
imp 738 3028
all 3029
all 3030
+ 1550 456
= 3032 234
imp 1549 3033
imp 738 3034
all 3035
all 3036
all 3037
spec 758 393 759
spec 3038 389 3039
spec 3031 1 3040
spec 3025 384 3041
spec 3020 0 3042
mp 726 3043 765
mp 2090 3044 2164
= 2463 1636
imp 794 3046
imp 1635 3047
= 2482 11
imp 1656 3049
imp 783 3050
all 3051
spec 1651 256 1652
spec 3052 394 3053
spec 3048 640 3054
mp 1633 3055 1789
mp 771 3056 1033
subst 3002 3016 2946 3045 3057
mp 3001 3015 3058
subst 2945 2947 2529 3000 3059
spec 214 2470 289
subst 2942 2943 2529 3060 3061
mp 2918 2941 3062
mp 1395 3063 1933
subst 2525 2794 2529 2917 3064
subst 2525 2529 2516 2793 3065
mp 2522 2523 3066
intro 3067
mp 2481 2520 3068
= 131 245
imp 3070 83
all 3071
imp 3072 83
= 293 333
imp 3074 83
all 3075
imp 3076 83
= 2490 1950
imp 3078 83
all 3079
imp 3080 83
imp 2454 3081
imp 3077 3082
= 300 354
imp 3084 83
all 3085
imp 3086 83
+ 2667 0
= 3088 1963
imp 3089 83
all 3090
imp 3091 83
imp 92 3092
imp 3087 3093
all 3094
s 224
+ 3096 0
= 3097 96
imp 3098 83
all 3099
imp 3100 83
+ 3096 20
+ 3102 0
= 3103 119
imp 3104 83
all 3105
imp 3106 83
imp 92 3107
imp 3101 3108
all 3109
all 3110
spec 128 9 289
spec 3111 250 3112
spec 3095 2515 3113
spec 3083 256 3114
mp 3073 3115 289
mp 2447 3116 289
mp 2477 3069 3117
mp 2469 2471 3118
intro 3119
mp 2448 2462 3120
mp 255 289 3121
mp 258 2441 3122
intro 3123
imp 265 83
imp 259 3125
mp 265 289 289
intro 3127
intro 3128
mp 3126 289 3129
intro 3130
dne 3131
mp 265 3124 3132
intro 3133
mp 259 289 289
intro 3135
intro 3136
mp 3126 289 3137
intro 3138
dne 3139
mp 259 3134 3140
intro 3141
imp 3126 83
= 260 333
imp 3144 83
all 3145
imp 3146 83
imp 3147 252
= 2375 245
imp 3149 83
all 3150
imp 3151 83
imp 3152 145
imp 3153 83
imp 3148 3154
imp 3155 83
imp 3156 2459
= 28 354
imp 3158 83
all 3159
imp 3160 83
imp 3161 2456
= 2387 20
imp 3163 83
all 3164
imp 3165 83
imp 3166 145
imp 3167 83
imp 3162 3168
imp 3169 83
= 11 354
imp 3171 83
all 3172
imp 3173 83
imp 3170 3174
all 3175
spec 190 250 289
spec 3176 256 3177
spec 3157 0 3178
mp 3143 3179 289
mp 249 3142 3180
intro 3181
intro 3182
gen 3183
gen 3184
gen 3185
intro 3186
v n7
* 3188 8
+ 3189 224
* 223 8
+ 3191 111
+ 3190 3192
= 3193 0
* 225 0
+ 3195 227
+ 3188 223
* 3197 8
+ 224 111
+ 3198 3199
= 3200 0
+ 70 227
* 96 8
+ 3203 3199
+ 3203 0
= 3204 3205
refl 3202
law 3207
subst 3206 227 8 289 3208
+ 64 3199
= 3200 3210
refl 3196
law 3212
subst 3211 225 20 289 3213
subst 3201 3202 234 3209 3214
* 0 224
* 0 223
+ 3217 355
+ 3216 3218
= 0 3200
+ 3216 3217
+ 3221 355
* 8 223
* 8 3188
+ 3223 3224
+ 3225 0
+ 3224 0
+ 3223 3227
= 3226 3228
* 20 3188
+ 3230 8
+ 3231 0
+ 3230 11
= 3232 3233
all 3234
spec 26 3216 289
spec 3235 3217 3236
spec 3229 355 3237
+ 3221 227
+ 3225 3199
= 3240 3226
+ 224 0
+ 0 224
= 3242 3243
spec 18 111 289
spec 3244 96 3245
refl 3239
law 3247
subst 3241 227 355 3246 3248
+ 0 3199
= 3200 3250
= 3198 0
+ 224 223
* 3253 0
+ 223 3188
* 3255 8
= 3256 0
+ 231 229
+ 3191 3189
= 3259 0
+ 3216 229
+ 3223 3189
+ 3223 0
= 3262 3263
* 3188 0
* 0 3188
= 3265 3266
spec 66 223 289
spec 3267 0 3268
refl 3261
law 3270
subst 3264 229 3217 3269 3271
+ 0 3189
= 3259 3273
= 229 3217
spec 66 224 289
spec 3275 0 3276
refl 3258
law 3278
subst 3274 231 3216 3277 3279
subst 3260 3261 3221 3272 3280
* 3255 0
+ 229 3265
= 3282 3283
+ 3188 8
* 3285 0
+ 3265 59
= 3286 3287
all 3288
spec 80 224 289
spec 3289 223 3290
spec 3284 0 3291
subst 3257 3258 3221 3281 3292
= 3198 64
+ 3188 0
+ 0 3188
= 3295 3296
spec 18 223 289
spec 3297 224 3298
refl 3195
law 3300
subst 3294 225 3253 3299 3301
subst 3252 3254 3221 3293 3302
subst 3251 3195 3221 3303 3213
subst 3201 3239 3222 3249 3304
subst 3201 3222 3219 3238 3305
subst 3220 3196 3219 3306 3213
+ 3217 111
+ 3216 96
+ 3308 3309
+ 3224 224
+ 3223 111
+ 3311 3312
= 3313 0
+ 3216 355
+ 3217 3315
+ 3224 3263
= 3317 3228
v n8
* 20 3319
+ 3320 11
+ 3320 0
+ 8 3322
= 3321 3323
all 3324
spec 37 3217 289
spec 3325 3216 3326
spec 3318 355 3327
+ 111 3309
+ 3217 3329
+ 224 3312
+ 3224 3331
= 3332 3227
= 3331 0
+ 3216 227
+ 3223 3199
= 3336 3263
refl 3335
law 3338
subst 3337 227 355 3246 3339
+ 224 3263
+ 3223 3242
= 3341 3342
+ 223 11
+ 223 0
+ 8 3345
= 3344 3346
all 3347
spec 37 111 289
spec 3348 3216 3349
spec 3343 96 3350
subst 3334 3335 3315 3340 3351
refl 3330
law 3353
subst 3333 3329 3315 3352 3354
+ 3311 0
+ 3224 3242
= 3356 3357
+ 3320 8
+ 3359 0
= 3360 3321
all 3361
spec 26 3217 289
spec 3362 111 3363
spec 3358 3309 3364
subst 3314 3330 3316 3355 3365
subst 3314 3316 3219 3328 3366
+ 3308 232
+ 3311 3192
= 3369 3356
+ 0 111
= 3192 3371
refl 232
law 3373
subst 3372 231 3216 3277 3374
refl 3368
law 3376
subst 3370 232 3309 3375 3377
+ 0 3192
= 3193 3379
= 3190 3243
refl 230
law 3382
subst 3381 229 3217 3269 3383
refl 233
law 3385
subst 3380 230 3308 3384 3386
subst 3194 3368 3310 3378 3387
subst 3194 3310 3219 3367 3388
subst 3194 3219 3196 3307 3389
subst 3194 3196 234 3215 3390
intro 3391
intro 3392
gen 3393
gen 3394
gen 3395
gen 3396
gen 3397
gen 3398
gen 3399
mp 244 3187 3400
intro 3401
+ 400 8
= 0 3403
= 3403 0
spec 6 0 289
= 3403 16
refl 217
law 3408
subst 3407 216 1 971 3409
subst 3405 5 0 3406 3410
subst 3404 217 0 3411 3409
subst 204 0 217 3412 289
intro 3413
gen 3414
gen 3415
gen 3416
mp 222 3402 3417
intro 3418
= 9 0
spec 18 0 289
spec 17 54 3421
= 0 256
= 256 0
s 2
s 961
= 3426 147
refl 3425
law 3428
subst 3427 2 0 1039 3429
addS 0 1
law 3431
subst 3424 3425 147 3430 3432
refl 2645
law 3434
subst 3423 2645 147 3433 3435
subst 3420 2645 213 3422 3436
gen 3437
mp 215 3419 3438
intro 3439
= 227 0
= 276 28
refl 266
law 3443
subst 3442 20 0 289 3444
+ 0 96
= 227 3446
refl 205
law 3448
subst 3447 96 8 289 3449
subst 3441 266 11 3445 3450
intro 3451
intro 3452
gen 3453
gen 3454
gen 3455
gen 3456
mp 212 3440 3457
intro 3458
imp 158 83
spec 197 0 289
spec 196 8 3461
mp 3460 3462 289
mp 166 289 3463
intro 3464
dne 3465
intro 3466
gen 3467
gen 3468
mp 202 3459 3469
intro 3470
= 0 8
imp 3472 83
spec 169 0 289
spec 168 8 3474
imp 105 83
imp 3476 187
spec 160 8 289
spec 3477 0 3478
mp 154 3479 289
mp 158 3475 3480
imp 204 105
spec 94 8 289
spec 3482 0 3483
refl 0
law 3485
subst 3472 0 8 289 3486
mp 88 3484 3487
mp 92 289 3488
intro 3489
mp 3473 3481 3490
intro 3491
gen 3492
gen 3493
mp 198 3471 3494
intro 3495
imp 101 83
= 16 20
spec 185 8 289
mp 179 289 289
intro 3500
intro 3501
mp 182 289 3502
intro 3503
dne 3504
= 112 8
imp 3506 83
all 3507
imp 3508 83
imp 3509 83
imp 3510 309
spec 160 20 289
spec 3511 8 3512
mp 3497 3513 289
mp 178 3505 3514
spec 17 8 3421
subst 286 11 20 3515 3516
mp 3498 3499 3517
intro 3518
mp 187 289 3519
intro 3520
mp 180 289 289
intro 3522
intro 3523
mp 182 289 3524
intro 3525
dne 3526
mp 101 3527 289
subst 3472 0 1 3528 3486
spec 86 20 289
subst 309 1 0 3529 3530
mp 187 289 3531
intro 3532
mp 3497 3521 3533
intro 3534
dne 3535
intro 3536
gen 3537
gen 3538
gen 3539
mp 191 3496 3540
intro 3541
= 131 20
imp 3543 83
all 3544
imp 3545 83
spec 143 8 289
= 293 20
imp 3548 83
all 3549
imp 3550 83
= 293 8
imp 3552 83
all 3553
imp 3554 83
imp 92 3555
imp 3551 3556
= 300 20
imp 3558 83
all 3559
imp 3560 83
imp 92 304
imp 3561 3562
all 3563
spec 109 9 289
spec 3564 0 3565
spec 3557 8 3566
imp 204 83
imp 3568 3555
imp 105 3569
spec 169 8 289
spec 3570 0 3571
mp 92 3572 289
mp 162 3573 289
mp 166 3567 3574
mp 158 3575 289
mp 3546 3547 3576
intro 3577
dne 3578
intro 3579
intro 3580
gen 3581
gen 3582
mp 174 3542 3583
intro 3584
spec 152 0 289
mp 146 3586 289
= 300 96
imp 3588 83
all 3589
imp 3590 83
spec 3589 0 289
+ 299 8
= 3593 0
= 0 96
= 0 117
refl 119
law 3597
subst 3596 119 20 289 3598
refl 20
law 3600
subst 3595 20 119 3599 3601
= 3593 112
= 0 20
refl 8
law 3605
subst 3604 8 147 289 3606
+ 54 3446
+ 96 147
+ 111 9
= 0 3610
= 3610 0
+ 96 213
+ 111 2678
= 3614 0
+ 54 97
+ 111 8
+ 54 3617
= 3618 213
= 112 3371
spec 18 96 289
spec 3620 0 3621
refl 3616
law 3623
subst 3619 97 3446 3622 3624
+ 111 213
+ 54 112
= 3626 3627
+ 224 11
+ 8 3242
= 3629 3630
all 3631
spec 37 96 289
spec 3632 54 3633
spec 3628 0 3634
subst 3615 3616 3608 3625 3635
= 3610 112
refl 3609
law 3638
subst 3637 147 213 3437 3639
subst 3612 3613 3608 3636 3640
subst 3611 3609 3608 3641 3639
+ 561 0
+ 1199 8
= 3644 0
+ 1199 0
= 3646 3627
+ 2678 0
+ 54 11
= 3648 3649
all 3650
spec 26 54 289
spec 3651 96 3652
spec 3647 0 3653
subst 3645 3616 3608 3625 3654
= 3593 16
spec 3620 54 3621
= 0 333
+ 96 1
s 3659
+ 111 1
s 3661
= 3662 147
add0 96
law 3664
refl 3660
law 3666
subst 3663 3659 96 3665 3667
addS 96 1
law 3669
subst 2775 3660 292 3668 3670
refl 245
law 3672
subst 3658 245 292 3671 3673
subst 622 245 561 3657 3674
refl 293
law 3676
subst 3656 292 561 3675 3677
subst 3594 3643 3608 3655 3678
subst 3594 3608 3609 3642 3679
subst 3603 147 8 3607 3680
subst 3594 119 20 3602 3681
mp 3548 3592 3682
intro 3683
mp 3591 289 3684
intro 3685
gen 3686
mp 150 3587 3687
intro 3688
dne 3689
mp 3551 289 3690
intro 3691
= 96 97
subst 3472 0 1 289 3486
= 0 3659
refl 1227
law 3696
subst 3695 1227 20 1229 3697
subst 3693 1 0 3694 3698
subst 1192 28 8 289 3699
mp 40 289 3700
intro 3701
dne 3702
mp 3551 289 3703
intro 3704
mp 146 3692 3705
intro 3706
dne 3707
mp 3551 289 3708
intro 3709
gen 3710
mp 91 289 3711
intro 3712
dne 3713
intro 3714
intro 3715
gen 3716
gen 3717
mp 170 3585 3718
intro 3719
= 11 130
imp 3721 83
all 3722
imp 3723 83
imp 199 3724
all 3725
imp 160 3726
all 3727
imp 86 83
= 11 1
imp 3730 83
all 3731
imp 3732 83
imp 3729 3733
all 3734
ind 160
spec 86 0 289
mp 86 289 3737
intro 3738
dne 3739
intro 3740
gen 3741
mp 3735 3736 3742
= 28 292
imp 3744 83
all 3745
imp 3746 83
= 11 299
imp 3748 83
all 3749
imp 3750 83
spec 137 0 289
spec 136 20 3752
spec 3511 0 289
= 300 9
imp 3755 83
all 3756
imp 3757 83
imp 3509 3758
spec 137 20 289
spec 3759 0 3760
mp 105 3761 289
subst 304 147 8 3607 3762
mp 3551 289 3763
intro 3764
mp 3476 3754 3765
mp 187 3753 3766
subst 3751 147 8 3607 3767
mp 3747 289 3768
intro 3769
gen 3770
mp 150 3587 3771
intro 3772
dne 3773
mp 3724 289 3774
intro 3775
= 11 292
imp 3777 83
all 3778
imp 3779 83
spec 86 9 289
subst 3780 1 0 3694 3781
mp 3724 289 3782
intro 3783
mp 146 3776 3784
intro 3785
dne 3786
intro 3787
gen 3788
intro 3789
gen 3790
mp 3728 3743 3791
mp 161 3720 3792
intro 3793
= 147 1
imp 3795 83
= 9 147
imp 3797 83
all 3798
imp 3799 83
imp 3796 3800
imp 152 3801
all 3802
imp 1924 83
= 1 147
imp 3805 83
all 3806
imp 3807 83
imp 3804 3808
ind 152
mp 1924 289 1930
intro 3811
dne 3812
intro 3813
mp 3809 3810 3814
= 147 147
spec 3798 0 289
refl 147
law 3818
mp 3816 3817 3819
intro 3820
intro 3821
intro 3822
gen 3823
mp 3803 3815 3824
mp 153 3794 3825
intro 3826
nz 0
law 3828
+ 8 147
= 3830 961
+ 0 9
= 3832 2
= 9 1
imp 3833 3834
+ 0 130
= 3836 16
= 130 8
imp 3837 3838
all 3839
spec 49 147 289
spec 3840 1 3841
spec 3835 8 3842
+ 20 9
= 3844 0
+ 130 8
= 3846 0
= 0 1227
refl 961
law 3849
subst 3848 961 8 963 3850
subst 3847 8 961 3851 289
= 0 3846
+ 1072 8
= 3854 0
+ 54 21
= 3856 213
= 28 45
spec 18 8 289
spec 3858 0 3859
refl 3649
law 3861
subst 3857 11 16 3860 3862
+ 1072 0
+ 54 28
= 3864 3865
spec 3651 8 3652
spec 3866 0 3867
subst 3855 3649 2180 3863 3868
= 3846 16
spec 3858 54 3859
= 0 250
s 1227
= 3873 147
refl 3426
law 3875
subst 3874 961 8 963 3876
addS 8 1
law 3878
subst 794 3426 9 3877 3879
refl 256
law 3881
subst 3872 256 9 3880 3882
subst 2677 256 2678 3871 3883
refl 10
law 3885
subst 3870 9 2678 3884 3886
subst 3847 3648 2180 3869 3887
subst 3853 10 2180 3888 3886
+ 8 213
+ 20 2678
= 3891 0
+ 20 213
= 3893 3865
+ 96 11
+ 8 97
= 3895 3896
all 3897
spec 37 8 289
spec 3898 54 3899
spec 3894 0 3900
subst 3892 3649 2180 3863 3901
= 3844 28
refl 3830
law 3904
subst 3903 147 213 3437 3905
subst 3845 3890 2180 3902 3906
subst 3845 2180 10 3889 3907
subst 3845 10 961 3852 3908
mp 3831 3843 3909
mp 3795 3829 3910
mp 83 289 3911
intro 3912
gen 3913
mp 141 289 3914
intro 3915
dne 3916
intro 3917
gen 3918
mp 144 3827 3919
intro 3920
= 293 130
imp 3922 83
all 3923
imp 3924 83
spec 3923 0 289
+ 292 8
= 3927 147
= 0 119
refl 28
law 3930
subst 3929 28 8 289 3931
subst 3604 8 28 3932 3606
= 3927 0
+ 54 45
s 28
s 119
= 0 3937
= 3937 0
+ 45 54
+ 8 96
+ 3941 54
= 3942 0
+ 0 1072
= 3890 3649
spec 37 0 289
spec 36 54 3946
spec 3945 20 3947
+ 0 250
+ 8 245
= 3950 11
= 97 3446
spec 18 20 289
spec 3952 54 3953
refl 3949
law 3955
subst 3951 250 1072 3954 3956
+ 3941 0
= 3958 3896
spec 26 0 289
spec 25 20 3960
spec 3959 54 3961
subst 3943 3949 3944 3957 3962
subst 3943 3944 3935 3948 3963
s 45
= 0 3942
+ 45 1
s 3967
+ 3941 1
s 3969
= 3970 147
add0 45
law 3972
refl 3968
law 3974
subst 3971 3967 45 3973 3975
addS 45 1
law 3977
subst 3943 3968 3965 3976 3978
refl 3940
law 3980
subst 3966 3940 3965 3979 3981
= 3937 147
spec 3952 0 3953
refl 3936
law 3985
subst 3983 28 45 3984 3986
subst 3939 3965 3940 3982 3987
subst 3939 3940 3935 3964 3988
subst 3938 3936 3935 3989 3986
+ 561 8
= 3991 0
+ 54 119
= 3993 213
refl 3865
law 3995
subst 3994 28 45 3984 3996
= 3643 3616
spec 3651 20 3652
spec 3998 0 3999
subst 3992 3865 3935 3997 4000
= 3927 16
= 0 245
= 3660 147
refl 3873
law 4005
subst 4004 1227 20 1229 4006
addS 20 1
law 4008
subst 1656 3873 130 4007 4009
refl 250
law 4011
subst 4003 250 130 4010 4012
subst 616 250 1072 3954 4013
refl 131
law 4015
subst 4002 130 1072 4014 4016
subst 3934 3864 3935 4001 4017
subst 3934 3935 3936 3990 4018
subst 3928 28 8 3933 4019
mp 132 3926 4020
intro 4021
mp 3925 289 4022
intro 4023
gen 4024
mp 91 289 4025
intro 4026
dne 4027
intro 4028
gen 4029
gen 4030
mp 138 3921 4031
intro 4032
+ 224 96
+ 4034 0
= 4035 117
imp 4036 83
all 4037
imp 4038 83
+ 223 111
+ 4040 0
= 4041 4034
imp 4042 83
all 4043
imp 4044 83
+ 4034 11
= 4046 117
spec 4043 11 289
+ 4040 21
= 4049 3446
+ 224 8
= 0 224
+ 223 20
= 0 4053
refl 4051
law 4055
subst 4054 4051 111 289 4056
refl 111
law 4058
subst 4052 111 4051 4057 4059
+ 4053 0
= 4049 4061
= 0 3617
refl 97
law 4064
subst 4063 97 20 289 4065
subst 3595 20 97 4066 3601
= 4049 0
+ 96 224
+ 8 4069
+ 0 4070
+ 4051 97
+ 4053 3617
= 0 4073
= 4073 0
+ 8 224
+ 4076 3446
+ 20 223
+ 8 111
+ 4078 4079
= 4080 0
+ 0 4069
+ 8 4082
spec 3898 0 3899
spec 35 4069 4084
+ 224 3446
+ 8 4086
+ 223 4079
+ 20 4088
= 4089 28
= 4088 0
+ 0 4034
+ 8 4040
= 4093 11
+ 0 223
= 3345 4095
spec 18 224 289
spec 4096 96 4097
refl 4092
law 4099
subst 4094 4034 4069 4098 4100
+ 3188 11
+ 8 3295
= 4102 4103
all 4104
spec 37 224 289
spec 4105 0 4106
spec 3347 96 4107
subst 4091 4092 4082 4101 4108
refl 4087
law 4110
subst 4090 4086 4082 4109 4111
+ 4078 0
+ 20 3345
= 4113 4114
+ 119 0
= 4116 3895
all 4117
spec 26 8 289
spec 4118 224 4119
spec 4115 3446 4120
subst 4081 4087 4083 4112 4121
subst 4081 4083 4071 4085 4122
+ 4076 97
+ 4078 3617
= 4125 4113
refl 4124
law 4127
subst 4126 97 3446 3622 4128
+ 0 3617
= 4073 4130
spec 4096 8 4097
refl 4072
law 4133
subst 4131 4051 4076 4132 4134
subst 4075 4124 4077 4129 4135
subst 4075 4077 4071 4123 4136
subst 4074 4072 4071 4137 4134
+ 4069 16
+ 111 223
+ 4140 266
= 4141 0
+ 0 4076
+ 96 4143
+ 8 4078
+ 111 4145
= 4146 0
+ 96 4076
+ 0 4148
+ 111 4078
+ 8 4150
= 4151 11
+ 111 28
+ 20 112
= 4153 4154
spec 3632 8 3633
spec 4155 224 4156
refl 4149
law 4158
subst 4152 4148 4070 4157 4159
+ 111 11
+ 8 112
= 4161 4162
spec 3632 0 3633
spec 4163 4076 4164
subst 4147 4149 4071 4160 4165
+ 224 16
+ 96 4167
+ 223 266
+ 111 4169
= 4170 112
= 4169 0
+ 0 4051
+ 8 4053
= 4174 11
refl 4173
law 4176
subst 4175 4051 4076 4132 4177
spec 3347 8 4107
subst 4172 4173 4143 4178 4179
refl 4168
law 4181
subst 4171 4167 4143 4180 4182
+ 4140 0
+ 111 3345
= 4184 4185
+ 4051 0
= 4187 3629
all 4188
spec 26 96 289
spec 4189 224 4190
spec 4186 16 4191
subst 4142 4168 4144 4183 4192
subst 4142 4144 4071 4166 4193
+ 4069 11
+ 4140 21
= 4196 4184
refl 4195
law 4198
subst 4197 11 16 3860 4199
+ 0 21
= 4049 4201
refl 4046
law 4203
subst 4202 4034 4069 4098 4204
subst 4068 4195 4139 4200 4205
subst 4068 4139 4071 4194 4206
subst 4068 4071 4072 4138 4207
subst 4062 97 20 4067 4208
subst 4050 4051 111 4060 4209
mp 4047 4048 4210
intro 4211
mp 4045 289 4212
intro 4213
gen 4214
mp 100 289 4215
intro 4216
dne 4217
mp 4039 289 4218
intro 4219
gen 4220
mp 115 289 4221
intro 4222
dne 4223
intro 4224
intro 4225
gen 4226
gen 4227
gen 4228
gen 4229
mp 129 4033 4230
intro 4231
= 112 20
imp 4233 83
all 4234
imp 4235 83
= 3242 96
imp 4237 83
all 4238
imp 4239 83
= 4161 20
spec 4238 11 289
+ 224 21
= 4243 0
= 4243 16
= 0 111
= 0 1777
refl 3617
law 4248
subst 4247 3617 96 289 4249
refl 96
law 4251
subst 4246 96 3617 4250 4252
+ 0 4079
+ 3617 0
+ 1777 8
= 0 4256
= 4256 0
+ 4079 0
+ 20 224
+ 4260 8
= 4261 0
+ 8 3371
spec 35 111 4084
+ 20 4051
= 4265 28
spec 3244 0 3245
refl 4162
law 4268
subst 4266 112 3371 4267 4269
+ 4260 0
+ 20 3242
= 4271 4272
spec 4118 111 4119
spec 4273 0 4274
subst 4262 4162 4263 4270 4275
subst 4262 4263 4254 4264 4276
= 4256 16
spec 3244 8 3245
refl 4255
law 4280
subst 4278 3617 4079 4279 4281
subst 4258 4259 4254 4277 4282
subst 4257 4255 4254 4283 4281
+ 111 16
+ 224 266
= 4286 0
+ 8 1777
= 4288 11
refl 4130
law 4290
subst 4289 3617 4079 4279 4291
spec 3348 0 3349
spec 3631 8 4293
subst 4287 4130 4254 4292 4294
= 4243 3242
refl 4161
law 4297
subst 4296 11 16 3860 4298
subst 4244 4285 4254 4295 4299
subst 4244 4254 4255 4284 4300
subst 4245 3617 96 4253 4301
subst 4244 97 20 4067 4302
mp 4241 4242 4303
intro 4304
mp 4240 289 4305
intro 4306
gen 4307
mp 100 289 4308
intro 4309
dne 4310
mp 4236 289 4311
intro 4312
gen 4313
mp 100 289 4314
intro 4315
dne 4316
intro 4317
intro 4318
gen 4319
gen 4320
gen 4321
mp 110 4232 4322
intro 4323
= 961 0
spec 90 1 289
= 1227 0
subst 4327 8 0 289 963
mp 4325 4326 4328
intro 4329
intro 4330
gen 4331
gen 4332
mp 95 4324 4333
intro 4334
spec 84 0 289
mp 6 4336 3406
intro 4337
gen 4338
mp 87 4335 4339
intro 4340
* 205 8
= 4342 0
* 0 21
* 8 205
= 4345 0
* 0 20
+ 4347 64
* 8 96
* 8 20
+ 4349 4350
= 4351 0
+ 70 64
+ 3203 4350
= 4354 3205
spec 66 0 289
spec 65 8 4356
refl 4353
law 4358
subst 4355 64 59 4357 4359
+ 0 4350
= 4351 4361
spec 65 20 4356
refl 4348
law 4364
subst 4362 4347 70 4363 4365
subst 4352 4353 77 4360 4366
* 8 97
+ 4349 59
= 4368 4369
spec 74 0 289
spec 73 20 4371
spec 4370 8 4372
subst 4346 4348 77 4367 4373
* 205 0
* 0 205
= 4375 4376
spec 66 21 289
spec 4377 0 4378
subst 4343 4344 77 4374 4379
gen 4380
gen 4381
gen 4382
mp 81 4341 4383
intro 4384
* 20 3830
* 20 147
+ 69 4387
= 4386 4388
imp 72 4389
all 4390
* 8 2
* 8 1
+ 59 4393
= 4392 4394
ind 72
* 20 961
= 4397 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4401 4402
* 20 1
= 0 4404
mul0 8
law 4406
refl 4393
law 4408
subst 4405 4393 1 4407 4409
refl 4400
law 4411
subst 4403 1 4393 4410 4412
= 0 4401
add0 59
law 4415
subst 4414 4400 59 4416 4412
subst 4399 4400 4394 4413 4417
= 4397 70
refl 4392
law 4420
subst 4419 2 0 1039 4421
subst 4398 59 4394 4418 4422
mp 4395 4396 4423
* 96 3844
= 4425 0
* 20 12
s 21
* 96 4428
= 4429 0
+ 68 20
* 96 21
+ 4432 96
= 4433 0
+ 71 20
* 96 20
+ 4436 3203
+ 4437 96
= 4438 0
+ 70 20
+ 69 4440
+ 3203 96
+ 4436 4442
+ 4436 0
= 4443 4444
* 96 9
= 0 4446
mulS 20 0
law 4448
refl 4387
law 4450
subst 4447 4387 4440 4449 4451
refl 4441
law 4453
subst 4445 4440 4387 4452 4454
+ 4437 0
+ 4436 3205
= 4456 4457
* 111 96
+ 4459 8
+ 4460 0
+ 4459 11
= 4461 4462
all 4463
spec 26 69 289
spec 4464 70 4465
spec 4458 20 4466
subst 4439 4441 4388 4455 4467
= 4433 3446
refl 4431
law 4470
subst 4469 68 71 289 4471
subst 4434 4435 4388 4468 4472
mulS 20 11
law 4474
subst 4430 4431 4388 4473 4475
* 96 0
= 4425 4477
addS 8 0
law 4479
refl 4386
law 4481
subst 4478 3830 12 4480 4482
subst 4426 4427 4388 4476 4483
intro 4484
gen 4485
mp 4391 4424 4486
gen 4487
gen 4488
mp 75 4385 4489
intro 4490
* 8 147
* 147 8
= 4492 4493
imp 65 4494
all 4495
* 0 1
= 4497 51
ind 65
= 4393 0
= 0 391
refl 51
law 4502
subst 4501 51 1 992 4503
mul0 0
law 4505
subst 4500 1 51 4504 4506
mp 4498 4499 4507
* 20 9
= 4509 0
+ 59 8
+ 69 20
= 4512 0
+ 64 8
* 9 20
= 0 4515
spec 62 0 289
spec 61 8 4517
refl 4493
law 4519
subst 4516 4493 4514 4518 4520
= 4512 45
refl 4511
law 4523
subst 4522 59 64 289 4524
subst 4513 4514 4493 4521 4525
mulS 8 0
law 4527
subst 4510 4511 4493 4526 4528
intro 4529
gen 4530
mp 4496 4508 4531
gen 4532
mp 67 4491 4533
intro 4534
* 9 147
+ 4492 147
= 4536 4537
imp 61 4538
all 4539
* 147 1
+ 4497 1
= 4541 4542
ind 61
* 9 1
= 4545 0
+ 4393 1
= 0 4547
add0 4497
law 4549
refl 4542
law 4551
subst 4548 4542 4497 4550 4552
= 0 4393
refl 4497
law 4555
subst 4554 4497 1 4506 4556
subst 1399 4497 4542 4553 4557
mul0 147
law 4559
subst 4546 1 4542 4558 4560
mp 4543 4544 4561
* 130 9
= 4563 0
+ 58 9
* 130 8
+ 4566 130
= 4567 0
+ 60 9
+ 69 8
+ 4570 130
= 4571 0
+ 60 8
s 4573
+ 4570 20
s 4575
= 4576 0
+ 4511 0
s 4578
+ 4512 8
s 4580
= 4581 0
+ 4511 147
+ 4512 9
= 4584 3832
= 0 4509
refl 4492
law 4587
subst 4586 4492 4511 4528 4588
refl 4583
law 4590
subst 4585 4511 4492 4589 4591
= 0 4584
addS 4511 0
law 4594
subst 4593 4583 4579 4595 4591
subst 4582 4583 4537 4592 4596
= 4576 147
+ 4570 0
+ 4402 8
= 4599 4600
+ 4436 8
+ 4602 0
+ 4444 8
= 4603 4604
all 4605
spec 32 59 289
spec 4606 0 4607
spec 4601 8 4608
refl 4574
law 4610
subst 4598 4573 4578 4609 4611
subst 4577 4579 4537 4597 4612
addS 60 8
law 4614
subst 4572 4574 4537 4613 4615
= 4567 3836
refl 4565
law 4618
subst 4617 58 60 289 4619
subst 4568 4569 4537 4616 4620
mulS 9 0
law 4622
subst 4564 4565 4537 4621 4623
intro 4624
gen 4625
mp 4540 4562 4626
gen 4627
mp 63 4535 4628
intro 4629
* 54 147
= 4631 147
imp 56 4632
all 4633
* 54 1
= 4635 1
ind 56
mul0 54
law 4638
mp 4636 4637 4639
* 54 9
= 4641 0
+ 380 54
= 4643 0
s 1167
+ 380 1
s 4646
= 4647 0
s 55
s 380
= 4650 147
refl 4649
law 4652
subst 4651 55 0 289 4653
= 4647 147
add0 55
law 4656
refl 4645
law 4658
subst 4655 1167 55 4657 4659
subst 4648 4649 147 4654 4660
addS 55 1
law 4662
subst 4644 4645 147 4661 4663
mulS 54 0
law 4665
subst 4642 544 147 4664 4666
intro 4667
gen 4668
mp 4634 4640 4669
mp 57 4630 4670
intro 4671
* 1 147
= 4673 1
imp 52 4674
all 4675
* 1 1
= 4677 1
ind 52
mul0 1
law 4680
mp 4678 4679 4681
* 1 9
= 4683 0
+ 391 1
= 4685 0
add0 51
law 4687
subst 4686 51 1 289 4688
mulS 1 0
law 4690
subst 4684 727 1 4689 4691
intro 4692
gen 4693
mp 4676 4682 4694
mp 53 4672 4695
intro 4696
= 97 28
= 96 20
imp 4698 4699
= 112 11
imp 4701 943
all 4702
spec 43 20 289
spec 4703 8 4704
spec 4700 0 4705
= 119 0
= 3941 0
subst 4708 16 11 3516 289
subst 4707 45 11 4709 3984
mp 39 4706 4710
intro 4711
gen 4712
gen 4713
gen 4714
mp 50 4697 4715
intro 4716
+ 20 147
= 4718 3830
imp 4719 40
imp 41 4720
all 4721
= 961 2
imp 4723 88
ind 41
subst 4327 2 0 1039 289
subst 204 961 0 4726 3851
intro 4727
mp 4724 4725 4728
= 3936 12
inj 28 11
law 4731
+ 96 9
= 4733 0
subst 4734 3830 12 4480 289
= 0 4733
addS 20 0
law 4737
refl 4718
law 4739
subst 4736 4718 3936 4738 4740
subst 3939 4718 12 4735 4741
mp 4730 4732 4742
mp 39 289 4743
intro 4744
intro 4745
gen 4746
mp 4722 4729 4747
gen 4748
gen 4749
mp 44 4717 4750
intro 4751
+ 96 21
= 4753 0
+ 205 8
= 4755 0
+ 20 97
= 277 4757
spec 4118 20 4119
spec 4758 0 4759
= 4755 16
spec 3952 8 3953
refl 22
law 4763
subst 4761 21 266 4762 4764
subst 4756 271 34 4760 4765
= 0 4755
+ 205 0
+ 96 28
= 4768 4769
= 4255 4161
all 4771
spec 26 20 289
spec 4772 8 4773
spec 4770 0 4774
subst 4767 22 23 4775 4764
subst 4754 22 34 4766 4776
gen 4777
gen 4778
gen 4779
mp 38 4752 4780
intro 4781
+ 20 16
+ 119 20
= 0 4784
spec 4772 0 4773
spec 4117 8 4786
refl 29
law 4788
subst 4785 29 4783 4787 4789
= 4753 97
refl 23
law 4792
subst 4791 11 16 3860 4793
subst 4754 4783 29 4790 4794
subst 4756 23 29 4795 4775
gen 4796
gen 4797
gen 4798
mp 33 4782 4799
intro 4800
+ 21 147
+ 20 3830
= 4802 4803
imp 24 4804
all 4805
+ 11 1
+ 8 2
= 4807 4808
ind 24
+ 21 1
= 4811 0
= 21 28
= 0 961
refl 2
law 4815
subst 4814 2 0 1039 4816
refl 11
law 4818
subst 4813 0 2 4817 4819
add0 11
law 4821
subst 4812 11 4808 4820 4822
mp 4809 4810 4823
+ 205 9
= 4825 0
s 22
s 4755
= 4828 0
s 23
s 4753
= 4831 0
+ 20 12
+ 96 4428
= 4834 97
= 0 3844
subst 4836 3830 12 4480 3905
refl 4833
law 4838
subst 4835 12 3830 4837 4839
= 0 4834
addS 20 11
law 4842
subst 4841 4833 4830 4843 4839
subst 4832 4833 4803 4840 4844
= 4828 147
refl 4827
law 4847
subst 4846 22 23 289 4848
subst 4829 4830 4803 4845 4849
addS 21 0
law 4851
subst 4826 4827 4803 4850 4852
intro 4853
gen 4854
mp 4806 4824 4855
gen 4856
gen 4857
mp 27 4801 4858
intro 4859
+ 147 8
= 3830 4861
imp 17 4862
all 4863
= 2 5
ind 17
= 0 955
refl 5
law 4868
subst 4867 5 0 3406 4869
subst 4325 0 5 4870 1039
mp 4865 4866 4871
= 4428 0
+ 9 20
= 0 4874
spec 14 0 289
spec 13 8 4876
refl 4861
law 4878
subst 4875 4861 2075 4877 4879
= 4428 147
refl 12
law 4882
subst 4881 11 16 289 4883
subst 4873 2075 4861 4880 4884
subst 3845 12 4861 4885 4480
intro 4886
gen 4887
mp 4864 4872 4888
gen 4889
mp 19 4860 4890
intro 4891
+ 9 147
s 3830
= 4893 4894
imp 13 4895
all 4896
+ 147 1
= 4898 3425
ind 13
+ 9 1
= 4901 0
subst 3797 0 2 4817 3819
add0 147
law 4904
subst 4902 147 3425 4903 4905
mp 4899 4900 4906
+ 130 9
= 4908 0
s 10
s 3846
= 4911 0
s 12
s 4428
= 4914 147
refl 4913
law 4916
subst 4915 12 3830 4837 4917
= 4911 147
refl 4910
law 4920
subst 4919 10 12 289 4921
subst 4912 4913 4894 4918 4922
addS 9 0
law 4924
subst 4909 4910 4894 4923 4925
intro 4926
gen 4927
mp 4897 4907 4928
gen 4929
mp 15 4892 4930
intro 4931
+ 1 147
= 4933 147
imp 6 4934
all 4935
ind 6
mp 726 4937 969
+ 1 9
= 4939 0
s 5
s 955
= 4942 147
refl 4941
law 4944
subst 4943 5 0 289 4945
addS 1 0
law 4947
subst 4940 4941 147 4946 4948
intro 4949
gen 4950
mp 4936 4938 4951
mp 7 4932 4952
intro 4953
gen 1039
mp 4 4954 4955"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((n1 + (Nat.succ 0)) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → (((n1 + (Nat.succ 0)) + n2) = (n0 + (Nat.succ 0)))) → ((((∀ n3 : Nat, ((((n0 + (Nat.succ 0)) + n3) = (n1 + (Nat.succ 0))) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → ((n2 + n1) = n0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((n1 + (Nat.succ 0)) + n3) = (n0 + (Nat.succ 0)))) → (((n1 + (Nat.succ 0)) + n2) = (n0 + (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((n0 + (Nat.succ 0)) + n3) = (n1 + (Nat.succ 0)))) → (n2 = 0))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (n0 + (Nat.succ 0)))) → ((n2 + n1) = n0)))))) :=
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
