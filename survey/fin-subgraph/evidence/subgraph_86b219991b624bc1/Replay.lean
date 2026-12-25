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
s 2
= 23 10
imp 9 24
imp 22 25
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
= 213 20
imp 245 83
all 246
imp 247 83
= 213 8
imp 248 249
= 28 54
imp 251 83
all 252
imp 253 83
imp 254 145
= 28 9
imp 256 83
all 257
imp 258 83
= 11 130
imp 260 83
all 261
imp 262 83
= 9 0
imp 263 264
imp 166 265
hyp
spec 173 147 267
spec 266 8 268
imp 135 83
s 96
+ 271 0
= 272 8
imp 273 83
all 274
imp 275 83
imp 276 83
imp 277 187
spec 201 8 267
spec 278 147 279
+ 20 9
s 281
+ 282 0
= 283 281
imp 284 83
all 285
imp 286 83
+ 8 147
spec 143 288 267
+ 54 8
+ 290 130
+ 291 0
= 292 281
imp 293 83
all 294
imp 295 83
= 283 291
imp 297 83
all 298
imp 299 83
+ 96 130
s 301
+ 302 0
+ 54 20
+ 304 271
= 303 305
imp 306 83
all 307
imp 308 83
+ 305 0
= 310 8
imp 311 83
all 312
imp 313 83
= 303 8
imp 315 83
all 316
imp 317 83
imp 314 318
imp 309 319
+ 111 271
s 321
+ 322 0
= 323 20
imp 324 83
all 325
imp 326 83
= 323 8
imp 328 83
all 329
imp 330 83
imp 92 331
imp 327 332
all 333
+ 213 9
s 288
spec 109 336 267
spec 334 335 337
spec 320 288 338
+ 336 1
= 340 335
spec 298 1 267
+ 282 1
= 343 0
* 54 8
s 54
+ 345 346
+ 55 347
= 0 291
= 291 0
* 1 8
+ 351 54
+ 55 352
+ 345 54
+ 51 354
+ 353 355
+ 352 354
= 357 347
+ 54 1
= 359 54
+ 216 54
* 54 20
+ 362 54
+ 361 363
+ 362 346
= 364 365
+ 55 361
+ 51 363
+ 367 368
+ 55 365
= 369 370
imp 366 371
imp 360 372
* 1 96
+ 374 54
* 54 96
+ 376 54
+ 375 377
= 378 8
+ 55 375
+ 51 377
+ 380 381
+ 55 8
= 382 383
imp 379 384
imp 360 385
all 386
= 359 20
* 1 111
+ 389 54
* 54 111
+ 391 54
+ 390 392
= 393 8
+ 55 390
+ 51 392
+ 395 396
= 397 234
imp 394 398
imp 388 399
all 400
all 401
* 1 224
+ 403 54
+ 404 96
= 405 8
+ 55 404
+ 51 96
+ 407 408
= 409 234
imp 406 410
imp 388 411
all 412
all 413
all 414
+ 55 111
+ 416 408
= 417 234
imp 228 418
imp 388 419
all 420
all 421
all 422
all 423
+ 54 224
= 425 20
+ 416 232
= 427 234
imp 228 428
imp 426 429
all 430
all 431
all 432
all 433
all 434
spec 243 54 267
spec 435 1 436
spec 424 352 437
spec 415 354 438
spec 402 54 439
spec 387 347 440
spec 373 0 441
spec 3 54 267
mp 360 442 443
+ 54 54
= 445 346
+ 1 54
= 447 54
+ 51 54
+ 55 54
+ 449 450
+ 55 346
= 451 452
imp 446 453
imp 448 454
= 445 8
= 451 383
imp 456 457
imp 448 458
all 459
= 447 20
= 451 234
imp 456 462
imp 461 463
all 464
all 465
+ 54 96
= 467 8
+ 55 96
+ 449 469
= 470 234
imp 468 471
imp 461 472
all 473
all 474
all 475
+ 51 111
+ 477 469
= 478 234
imp 228 479
imp 461 480
all 481
all 482
all 483
all 484
+ 1 224
= 486 20
+ 477 232
= 488 234
imp 228 489
imp 487 490
all 491
all 492
all 493
all 494
all 495
spec 243 1 267
spec 496 54 497
spec 485 54 498
spec 476 54 499
spec 466 54 500
spec 460 346 501
spec 455 8 502
spec 6 54 267
mp 448 503 504
= 445 0
s 359
= 507 147
refl 507
law 509
subst 508 359 54 443 510
addS 54 1
law 512
subst 506 507 346 511 513
mp 446 505 514
mp 358 444 515
= 9 355
= 213 353
+ 345 361
= 290 519
= 130 0
+ 519 0
= 291 522
imp 521 523
imp 520 524
= 304 8
= 271 0
= 305 11
imp 527 528
imp 526 529
all 530
+ 467 20
= 532 11
imp 204 533
imp 468 534
all 535
all 536
spec 211 213 267
spec 537 9 538
spec 531 353 539
spec 525 355 540
= 290 0
+ 51 352
+ 351 1
+ 55 544
+ 543 545
+ 352 544
= 547 352
+ 216 1
+ 361 549
= 550 361
+ 51 361
+ 55 549
+ 552 553
= 554 367
imp 551 555
imp 448 556
+ 374 1
+ 375 558
= 559 8
+ 51 375
+ 55 558
+ 561 562
= 563 383
imp 560 564
imp 448 565
all 566
+ 389 1
+ 390 568
= 569 8
+ 51 390
+ 55 568
+ 571 572
= 573 234
imp 570 574
imp 461 575
all 576
all 577
+ 51 404
+ 579 469
= 580 234
imp 406 581
imp 461 582
all 583
all 584
all 585
spec 485 352 498
spec 586 544 587
spec 578 54 588
spec 567 352 589
spec 557 0 590
mp 448 591 504
+ 1 1
= 593 1
+ 51 1
+ 449 595
= 596 449
imp 360 597
imp 594 598
= 359 8
+ 51 8
= 596 601
imp 600 602
imp 594 603
all 604
= 593 20
= 596 234
imp 600 607
imp 606 608
all 609
all 610
+ 449 408
= 612 234
imp 468 613
imp 606 614
all 615
all 616
all 617
+ 477 408
= 619 234
imp 228 620
imp 606 621
all 622
all 623
all 624
all 625
spec 496 1 497
spec 626 54 627
spec 618 1 628
spec 611 1 629
spec 605 54 630
spec 599 8 631
spec 3 1 267
mp 594 632 633
mp 360 634 443
mp 548 592 635
= 0 545
= 54 543
+ 351 361
= 54 639
+ 639 0
= 290 641
imp 88 642
imp 640 643
= 54 8
= 304 11
imp 204 646
imp 645 647
all 648
all 649
spec 211 54 267
spec 650 0 651
spec 649 543 652
spec 644 545 653
= 54 352
= 54 0
+ 351 0
= 54 657
imp 656 658
spec 221 0 267
spec 220 54 660
spec 659 352 661
= 54 54
= 54 217
imp 656 664
+ 374 0
= 8 666
imp 88 667
all 668
spec 221 8 267
spec 669 54 670
spec 665 54 671
refl 54
law 673
mp 663 672 674
mp 655 662 675
mp 638 654 676
+ 345 549
= 0 678
= 678 0
add0 0
law 681
+ 0 544
+ 8 549
= 684 11
= 549 0
add0 1
law 687
= 549 2
spec 52 8 267
refl 544
law 691
subst 689 351 1 690 692
subst 686 593 1 688 693
refl 683
law 695
subst 685 544 1 694 696
+ 0 549
= 678 698
spec 56 0 267
refl 545
law 701
subst 699 55 0 700 702
subst 680 683 2 697 703
subst 680 2 0 682 704
subst 679 545 0 705 702
mp 637 677 706
subst 542 546 353 636 707
mp 518 541 708
= 304 0
+ 345 1
+ 51 711
+ 543 712
+ 352 711
= 714 354
+ 362 1
+ 361 716
= 717 363
+ 51 716
+ 552 719
= 720 368
imp 718 721
imp 594 722
+ 376 1
+ 375 724
= 725 8
+ 51 724
+ 561 727
= 728 601
imp 726 729
imp 594 730
all 731
+ 391 1
+ 390 733
= 734 8
+ 51 733
+ 571 736
= 737 234
imp 735 738
imp 606 739
all 740
all 741
+ 579 408
= 743 234
imp 406 744
imp 606 745
all 746
all 747
all 748
spec 626 352 627
spec 749 711 750
spec 742 1 751
spec 732 354 752
spec 723 0 753
mp 594 754 633
+ 55 1
+ 449 756
= 757 450
imp 360 758
imp 448 759
= 757 383
imp 600 761
imp 448 762
all 763
= 757 234
imp 600 765
imp 461 766
all 767
all 768
spec 476 1 499
spec 769 54 770
spec 764 54 771
spec 760 8 772
mp 448 773 504
mp 360 774 443
mp 715 755 775
= 8 712
= 304 641
imp 204 778
imp 640 779
= 96 0
= 467 11
imp 781 782
imp 645 783
all 784
spec 650 8 651
spec 785 543 786
spec 780 712 787
mp 638 788 676
+ 351 716
= 0 790
= 790 0
+ 1 8
spec 6 8 267
+ 1 711
+ 1 716
= 796 5
= 716 0
+ 8 1
add0 8
law 800
= 716 2
spec 56 8 267
refl 711
law 804
subst 802 345 8 803 805
subst 798 799 8 801 806
refl 795
law 808
subst 797 711 8 807 809
+ 0 716
= 790 811
spec 52 0 267
refl 712
law 814
subst 812 51 1 813 815
subst 792 795 793 810 816
subst 792 793 8 794 817
subst 791 712 8 818 815
mp 777 789 819
subst 710 713 355 776 820
spec 214 8 267
subst 521 290 355 821 822
mp 517 709 823
subst 350 356 348 516 824
refl 335
law 826
subst 349 335 348 825 827
+ 51 544
+ 348 829
+ 347 544
= 831 347
+ 365 549
= 833 365
+ 51 549
+ 370 835
= 836 370
imp 834 837
imp 360 838
+ 376 346
+ 840 558
= 841 8
+ 55 840
+ 51 558
+ 843 844
= 845 383
imp 842 846
imp 360 847
all 848
+ 391 346
+ 850 568
= 851 8
+ 55 850
+ 51 568
+ 853 854
= 855 234
imp 852 856
imp 388 857
all 858
all 859
* 54 224
+ 861 346
+ 862 96
= 863 8
+ 55 862
+ 865 408
= 866 234
imp 864 867
imp 388 868
all 869
all 870
all 871
spec 424 347 437
spec 872 544 873
spec 860 54 874
spec 849 347 875
spec 839 0 876
mp 360 877 443
+ 346 1
= 879 346
+ 452 595
= 881 452
imp 880 882
imp 360 883
= 879 8
= 881 383
imp 885 886
imp 360 887
all 888
= 881 234
imp 885 890
imp 388 891
all 892
all 893
+ 346 96
= 895 8
+ 452 408
= 897 234
imp 896 898
imp 388 899
all 900
all 901
all 902
spec 424 346 437
spec 903 1 904
spec 894 54 905
spec 889 346 906
spec 884 8 907
mp 360 908 443
spec 3 346 267
mp 880 909 910
mp 832 878 911
= 1 829
= 336 348
+ 345 365
= 282 915
= 1 0
+ 915 0
= 343 918
imp 917 919
imp 916 920
= 302 8
+ 302 1
= 923 11
imp 917 924
imp 922 925
all 926
= 322 8
+ 322 20
= 929 11
imp 204 930
imp 928 931
all 932
all 933
spec 211 336 267
spec 934 1 935
spec 927 348 936
spec 921 829 937
= 282 0
+ 54 288
+ 54 281
= 941 0
+ 55 354
+ 543 943
+ 55 363
+ 552 945
= 946 370
imp 366 947
imp 448 948
+ 55 377
+ 561 950
= 951 383
imp 379 952
imp 448 953
all 954
+ 55 392
+ 571 956
= 957 234
imp 394 958
imp 461 959
all 960
all 961
spec 586 354 587
spec 962 54 963
spec 955 347 964
spec 949 0 965
mp 448 966 504
mp 358 967 515
= 288 943
= 281 0
= 941 641
imp 970 971
imp 640 972
= 301 0
+ 54 301
= 975 11
imp 974 976
imp 645 977
all 978
spec 650 288 651
spec 979 543 980
spec 973 943 981
mp 638 982 676
+ 712 353
+ 711 352
= 985 354
+ 716 361
= 987 363
+ 719 367
= 989 945
imp 988 990
imp 448 991
+ 724 375
= 993 8
+ 727 380
= 995 383
imp 994 996
imp 448 997
all 998
+ 733 390
= 1000 8
+ 736 395
= 1002 234
imp 1001 1003
imp 461 1004
all 1005
all 1006
+ 861 1
+ 1008 96
= 1009 8
+ 51 1008
+ 1011 469
= 1012 234
imp 1010 1013
imp 461 1014
all 1015
all 1016
all 1017
spec 485 711 498
spec 1018 352 1019
spec 1007 54 1020
spec 999 354 1021
spec 992 0 1022
mp 448 1023 504
+ 756 449
= 1025 450
imp 448 1026
imp 360 1027
= 447 8
= 1025 383
imp 1029 1030
imp 360 1031
all 1032
= 1025 234
imp 1029 1034
imp 388 1035
all 1036
all 1037
+ 1 96
= 1039 8
+ 756 408
= 1041 234
imp 1040 1042
imp 388 1043
all 1044
all 1045
all 1046
spec 424 1 437
spec 1047 54 1048
spec 1038 54 1049
spec 1033 54 1050
spec 1028 8 1051
mp 360 1052 443
mp 448 1053 504
mp 986 1024 1054
= 147 353
= 20 790
+ 790 0
= 281 1058
imp 264 1059
imp 1057 1060
= 301 11
imp 521 1062
imp 203 1063
all 1064
= 111 8
= 117 11
imp 204 1067
imp 1066 1068
all 1069
all 1070
spec 211 8 267
spec 1071 147 1072
spec 1065 712 1073
spec 1061 353 1074
mp 777 1075 819
spec 214 0 267
subst 264 213 353 708 1077
mp 1056 1076 1078
subst 970 984 943 1055 1079
mp 969 983 1080
subst 942 944 348 968 1081
spec 214 288 267
subst 939 940 348 1082 1083
mp 914 938 1084
= 1 544
= 1 657
imp 917 1087
spec 220 1 660
spec 1088 544 1089
= 1 1
= 1 217
imp 917 1092
spec 669 1 670
spec 1093 1 1094
refl 1
law 1096
mp 1091 1095 1097
mp 1086 1090 1098
mp 913 1085 1099
subst 344 830 348 912 1100
subst 344 348 335 828 1101
mp 341 342 1102
intro 1103
mp 300 339 1104
+ 290 0
= 1106 20
imp 1107 83
all 1108
imp 1109 83
+ 304 0
= 1111 96
imp 1112 83
all 1113
imp 1114 83
= 310 119
imp 1116 83
all 1117
imp 1118 83
imp 276 1119
imp 1115 1120
+ 467 0
= 1122 111
imp 1123 83
all 1124
imp 1125 83
+ 532 0
+ 111 8
= 1127 1128
imp 1129 83
all 1130
imp 1131 83
imp 92 1132
imp 1126 1133
all 1134
+ 54 111
+ 1136 0
= 1137 96
imp 1138 83
all 1139
imp 1140 83
+ 1136 20
+ 1142 0
= 1143 119
imp 1144 83
all 1145
imp 1146 83
imp 92 1147
imp 1141 1148
all 1149
all 1150
spec 128 213 267
spec 1151 8 1152
spec 1135 9 1153
spec 1121 147 1154
= 1111 8
imp 1156 83
all 1157
imp 1158 83
imp 542 1159
spec 94 213 267
spec 1160 8 1161
mp 249 1162 267
mp 1110 1155 1163
mp 135 1164 267
mp 296 1105 1165
mp 287 289 1166
intro 1167
mp 270 280 1168
mp 195 269 1169
s 9
+ 1171 0
= 1172 20
imp 1173 83
all 1174
imp 1175 83
imp 1176 83
s 130
+ 1178 0
= 1179 8
imp 1180 83
all 1181
imp 1182 83
imp 1183 83
imp 1184 263
spec 201 147 267
spec 1185 8 1186
+ 290 20
s 1188
+ 1189 0
= 1190 1188
imp 1191 83
all 1192
imp 1193 83
+ 213 8
spec 143 1195 267
+ 20 1171
+ 1197 0
= 1198 1188
imp 1199 83
all 1200
imp 1201 83
= 1190 1197
imp 1203 83
all 1204
imp 1205 83
+ 304 96
s 1207
+ 1208 0
+ 96 1178
= 1209 1210
imp 1211 83
all 1212
imp 1213 83
+ 1210 0
= 1215 8
imp 1216 83
all 1217
imp 1218 83
= 1209 8
imp 1220 83
all 1221
imp 1222 83
imp 1219 1223
imp 1214 1224
+ 467 111
s 1226
+ 1227 0
= 1228 20
imp 1229 83
all 1230
imp 1231 83
= 1228 8
imp 1233 83
all 1234
imp 1235 83
imp 92 1236
imp 1232 1237
all 1238
s 147
+ 8 1240
s 1195
spec 109 1242 267
spec 1239 1241 1243
spec 1225 1195 1244
+ 1242 1
= 1246 1241
spec 1204 1 267
+ 1189 1
= 1249 0
= 0 1197
= 1197 0
+ 351 346
+ 55 1253
+ 712 1254
+ 711 1253
= 1256 347
+ 216 346
+ 716 1258
= 1259 365
+ 55 1258
+ 719 1261
= 1262 370
imp 1260 1263
imp 448 1264
+ 374 346
+ 724 1266
= 1267 8
+ 55 1266
+ 727 1269
= 1270 383
imp 1268 1271
imp 448 1272
all 1273
+ 389 346
+ 733 1275
= 1276 8
+ 55 1275
+ 736 1278
= 1279 234
imp 1277 1280
imp 461 1281
all 1282
all 1283
spec 1018 1253 1019
spec 1284 54 1285
spec 1274 347 1286
spec 1265 0 1287
mp 448 1288 504
+ 1 346
= 1290 346
+ 51 346
+ 756 1292
= 1293 452
imp 1291 1294
imp 360 1295
= 1290 8
= 1293 383
imp 1297 1298
imp 360 1299
all 1300
= 1293 234
imp 1297 1302
imp 388 1303
all 1304
all 1305
spec 1047 346 1048
spec 1306 54 1307
spec 1301 346 1308
spec 1296 8 1309
mp 360 1310 443
spec 6 346 267
mp 1291 1311 1312
mp 1257 1289 1313
= 1240 1254
= 1171 0
= 1197 1058
imp 1316 1317
imp 1057 1318
= 1178 0
= 1210 11
imp 1320 1321
imp 203 1322
all 1323
spec 1071 1240 1072
spec 1324 712 1325
spec 1319 1254 1326
mp 777 1327 819
+ 54 147
+ 54 9
= 1330 0
+ 543 353
+ 352 352
= 1333 1253
+ 361 361
= 1335 1258
+ 552 367
= 1337 1261
imp 1336 1338
imp 448 1339
+ 375 375
= 1341 8
+ 561 380
= 1343 383
imp 1342 1344
imp 448 1345
all 1346
+ 390 390
= 1348 8
+ 571 395
= 1350 234
imp 1349 1351
imp 461 1352
all 1353
all 1354
spec 586 352 587
spec 1355 54 1356
spec 1347 1253 1357
spec 1340 0 1358
mp 448 1359 504
+ 449 449
= 1361 1292
imp 446 1362
imp 594 1363
= 1361 601
imp 456 1365
imp 594 1366
all 1367
= 1361 234
imp 456 1369
imp 606 1370
all 1371
all 1372
spec 618 54 628
spec 1373 1 1374
spec 1368 346 1375
spec 1364 8 1376
mp 594 1377 633
mp 446 1378 514
mp 1334 1360 1379
= 1330 641
imp 264 1381
imp 640 1382
+ 54 130
= 1384 11
imp 521 1385
imp 645 1386
all 1387
spec 650 147 651
spec 1388 543 1389
spec 1383 353 1390
mp 638 1391 676
mp 1056 1392 1078
subst 1331 1332 1254 1380 1393
spec 214 147 267
subst 1316 1329 1254 1394 1395
mp 1315 1328 1396
subst 1252 1255 348 1314 1397
refl 1241
law 1399
subst 1251 1241 348 1398 1400
= 1242 348
= 1189 915
= 1249 918
imp 917 1404
imp 1403 1405
= 1208 8
+ 1208 1
= 1408 11
imp 917 1409
imp 1407 1410
all 1411
= 1227 8
+ 1227 20
= 1414 11
imp 204 1415
imp 1413 1416
all 1417
all 1418
spec 211 1242 267
spec 1419 1 1420
spec 1412 348 1421
spec 1406 829 1422
= 1189 0
+ 54 1195
+ 54 1188
= 1426 0
= 1195 943
= 1188 0
= 1426 641
imp 1429 1430
imp 640 1431
= 1207 0
+ 54 1207
= 1434 11
imp 1433 1435
imp 645 1436
all 1437
spec 650 1195 651
spec 1438 543 1439
spec 1432 943 1440
mp 638 1441 676
+ 353 712
+ 367 719
= 1444 945
imp 718 1445
imp 360 1446
+ 380 727
= 1448 383
imp 726 1449
imp 360 1450
all 1451
+ 395 736
= 1453 234
imp 735 1454
imp 388 1455
all 1456
all 1457
spec 415 711 438
spec 1458 54 1459
spec 1452 354 1460
spec 1447 0 1461
mp 360 1462 443
mp 715 1463 775
= 1188 522
imp 204 1465
imp 520 1466
= 1207 11
imp 781 1468
imp 526 1469
all 1470
spec 537 8 538
spec 1471 353 1472
spec 1467 712 1473
mp 518 1474 708
mp 777 1475 819
subst 1429 1443 943 1464 1476
mp 1428 1442 1477
subst 1427 944 348 968 1478
spec 214 1195 267
subst 1424 1425 348 1479 1480
mp 1402 1423 1481
mp 913 1482 1099
subst 1250 830 348 912 1483
subst 1250 348 1241 1401 1484
mp 1247 1248 1485
intro 1486
mp 1206 1245 1487
= 28 290
imp 1489 83
all 1490
imp 1491 83
= 97 304
imp 1493 83
all 1494
imp 1495 83
+ 304 8
= 1215 1497
imp 1498 83
all 1499
imp 1500 83
imp 1183 1501
imp 1496 1502
= 112 467
imp 1504 83
all 1505
imp 1506 83
+ 467 8
= 118 1508
imp 1509 83
all 1510
imp 1511 83
imp 92 1512
imp 1507 1513
all 1514
+ 224 0
= 1516 96
imp 1517 83
all 1518
imp 1519 83
+ 224 20
+ 1521 0
= 1522 119
imp 1523 83
all 1524
imp 1525 83
imp 92 1526
imp 1520 1527
all 1528
all 1529
spec 128 8 267
spec 1530 213 1531
spec 1515 1240 1532
spec 1503 8 1533
= 8 213
imp 204 105
spec 94 8 267
spec 1536 213 1537
= 0 290
refl 213
law 1540
subst 1539 213 8 267 1541
mp 1535 1538 1542
mp 1492 1534 1543
mp 1176 1544 267
mp 1202 1488 1545
mp 1194 1196 1546
intro 1547
mp 1177 1187 1548
mp 259 1170 1549
intro 1550
= 131 54
imp 1552 83
all 1553
imp 1554 83
imp 1555 83
spec 278 54 279
+ 20 54
s 1558
+ 1559 0
= 1560 1558
imp 1561 83
all 1562
imp 1563 83
+ 8 54
spec 143 1565 267
+ 1384 0
= 1567 1558
imp 1568 83
all 1569
imp 1570 83
= 1560 1384
imp 1572 83
all 1573
imp 1574 83
+ 96 54
s 1576
+ 1577 0
+ 54 271
= 1578 1579
imp 1580 83
all 1581
imp 1582 83
+ 1579 0
= 1584 8
imp 1585 83
all 1586
imp 1587 83
= 1578 8
imp 1589 83
all 1590
imp 1591 83
imp 1588 1592
imp 1583 1593
+ 111 54
s 1595
+ 1596 0
= 1597 20
imp 1598 83
all 1599
imp 1600 83
= 1597 8
imp 1602 83
all 1603
imp 1604 83
imp 92 1605
imp 1601 1606
all 1607
s 1565
spec 109 1609 267
spec 1608 1330 1610
spec 1594 1565 1611
+ 1609 1
= 1613 1330
spec 1573 1 267
+ 1559 1
= 1616 0
+ 51 347
= 0 1384
= 1384 0
+ 543 355
+ 552 368
+ 51 365
= 1622 1623
imp 366 1624
imp 594 1625
+ 561 381
= 1627 601
imp 379 1628
imp 594 1629
all 1630
+ 571 396
= 1632 234
imp 394 1633
imp 606 1634
all 1635
all 1636
spec 749 354 750
spec 1637 1 1638
spec 1631 347 1639
spec 1626 0 1640
mp 594 1641 633
mp 358 1642 515
= 1384 641
imp 521 1644
imp 640 1645
= 1579 11
imp 527 1647
imp 645 1648
all 1649
spec 650 9 651
spec 1650 543 1651
spec 1646 355 1652
= 359 0
+ 543 829
+ 552 835
= 1656 552
imp 551 1657
imp 594 1658
+ 561 844
= 1660 601
imp 560 1661
imp 594 1662
all 1663
+ 571 854
= 1665 234
imp 570 1666
imp 606 1667
all 1668
all 1669
spec 749 544 750
spec 1670 1 1671
spec 1664 352 1672
spec 1659 0 1673
mp 594 1674 633
mp 548 1675 635
= 359 641
imp 917 1677
imp 640 1678
= 359 11
imp 917 1680
imp 645 1681
all 1682
spec 650 1 651
spec 1683 543 1684
spec 1679 829 1685
mp 638 1686 676
mp 913 1687 1099
subst 1654 1655 543 1676 1688
spec 214 1 267
subst 656 359 543 1689 1690
mp 638 1653 1691
mp 517 1692 823
subst 1620 1621 1618 1643 1693
refl 1330
law 1695
subst 1619 1330 1618 1694 1696
+ 1618 829
+ 1623 835
= 1699 1623
imp 834 1700
imp 594 1701
+ 51 840
+ 1703 844
= 1704 601
imp 842 1705
imp 594 1706
all 1707
+ 51 850
+ 1709 854
= 1710 234
imp 852 1711
imp 606 1712
all 1713
all 1714
+ 51 862
+ 1716 408
= 1717 234
imp 864 1718
imp 606 1719
all 1720
all 1721
all 1722
spec 626 347 627
spec 1723 544 1724
spec 1715 1 1725
spec 1708 347 1726
spec 1702 0 1727
mp 594 1728 633
mp 832 1729 911
= 1609 1618
+ 351 365
= 1559 1732
+ 1732 0
= 1616 1734
imp 917 1735
imp 1733 1736
= 1577 8
+ 1577 1
= 1739 11
imp 917 1740
imp 1738 1741
all 1742
= 1596 8
+ 1596 20
= 1745 11
imp 204 1746
imp 1744 1747
all 1748
all 1749
spec 211 1609 267
spec 1750 1 1751
spec 1743 1618 1752
spec 1737 829 1753
= 1559 0
+ 54 1565
+ 54 1558
= 1757 0
= 1565 355
= 1558 0
= 1757 641
imp 1760 1761
imp 640 1762
= 1576 0
+ 54 1576
= 1765 11
imp 1764 1766
imp 645 1767
all 1768
spec 650 1565 651
spec 1769 543 1770
spec 1763 355 1771
mp 638 1772 676
+ 712 543
+ 719 552
= 1775 368
imp 988 1776
imp 594 1777
+ 727 561
= 1779 601
imp 994 1780
imp 594 1781
all 1782
+ 736 571
= 1784 234
imp 1001 1785
imp 606 1786
all 1787
all 1788
+ 1011 408
= 1790 234
imp 1010 1791
imp 606 1792
all 1793
all 1794
all 1795
spec 626 711 627
spec 1796 352 1797
spec 1789 1 1798
spec 1783 354 1799
spec 1778 0 1800
mp 594 1801 633
mp 986 1802 1054
= 1558 1058
imp 656 1804
imp 1057 1805
= 1576 11
imp 656 1807
imp 203 1808
all 1809
spec 1071 54 1072
spec 1810 712 1811
spec 1806 543 1812
mp 777 1813 819
mp 638 1814 676
subst 1760 1774 355 1803 1815
mp 1759 1773 1816
subst 1758 1621 1618 1643 1817
spec 214 1565 267
subst 1755 1756 1618 1818 1819
mp 1731 1754 1820
mp 913 1821 1099
subst 1617 1698 1618 1730 1822
subst 1617 1618 1330 1697 1823
mp 1614 1615 1824
intro 1825
mp 1575 1612 1826
= 213 96
imp 1828 83
all 1829
imp 1830 83
= 1584 119
imp 1832 83
all 1833
imp 1834 83
imp 276 1835
imp 1831 1836
= 213 111
imp 1838 83
all 1839
imp 1840 83
= 1111 1128
imp 1842 83
all 1843
imp 1844 83
imp 92 1845
imp 1841 1846
all 1847
= 1111 119
imp 1849 83
all 1850
imp 1851 83
imp 92 1852
imp 1831 1853
all 1854
all 1855
spec 128 54 267
spec 1856 8 1857
spec 1848 9 1858
spec 1837 54 1859
mp 248 1860 267
mp 1555 1861 267
mp 1571 1827 1862
mp 1564 1566 1863
intro 1864
mp 1556 1557 1865
mp 248 267 1866
mp 249 1551 1867
intro 1868
imp 255 83
imp 250 1870
mp 255 267 267
intro 1872
intro 1873
mp 1871 267 1874
intro 1875
dne 1876
mp 255 1869 1877
intro 1878
mp 250 267 267
intro 1880
intro 1881
mp 1871 267 1882
intro 1883
dne 1884
mp 250 1879 1885
intro 1886
imp 1871 83
imp 1831 245
= 97 54
imp 1890 83
all 1891
imp 1892 83
imp 1893 145
imp 1894 83
imp 1889 1895
imp 1896 83
imp 1897 187
= 28 111
imp 1899 83
all 1900
imp 1901 83
imp 1902 184
= 112 20
imp 1904 83
all 1905
imp 1906 83
imp 1907 145
imp 1908 83
imp 1903 1909
imp 1910 83
= 11 111
imp 1912 83
all 1913
imp 1914 83
imp 1911 1915
all 1916
spec 190 8 267
spec 1917 54 1918
spec 1898 0 1919
mp 1888 1920 267
mp 158 1887 1921
intro 1922
intro 1923
gen 1924
gen 1925
intro 1926
v n7
* 1928 8
+ 1929 224
* 223 8
+ 1931 111
+ 1930 1932
= 1933 0
* 225 0
+ 1935 227
+ 1928 223
* 1937 8
+ 224 111
+ 1938 1939
= 1940 0
+ 70 227
* 96 8
+ 1943 1939
+ 1943 0
= 1944 1945
refl 1942
law 1947
subst 1946 227 8 267 1948
+ 64 1939
= 1940 1950
refl 1936
law 1952
subst 1951 225 20 267 1953
subst 1941 1942 234 1949 1954
* 0 224
* 0 223
+ 96 111
+ 1957 1958
+ 1956 1959
= 0 1940
+ 1956 1957
+ 1962 1958
* 8 223
* 8 1928
+ 1964 1965
+ 1966 0
+ 1965 0
+ 1964 1968
= 1967 1969
* 20 1928
+ 1971 8
+ 1972 0
+ 1971 11
= 1973 1974
all 1975
spec 26 1956 267
spec 1976 1957 1977
spec 1970 1958 1978
+ 1962 227
+ 1966 1939
= 1981 1967
+ 0 224
= 1516 1983
spec 18 111 267
spec 1984 96 1985
refl 1980
law 1987
subst 1982 227 1958 1986 1988
+ 0 1939
= 1940 1990
= 1938 0
+ 224 223
* 1993 0
+ 223 1928
* 1995 8
= 1996 0
+ 231 229
+ 1931 1929
= 1999 0
+ 1956 229
+ 1964 1929
+ 1964 0
= 2002 2003
* 1928 0
* 0 1928
= 2005 2006
spec 66 223 267
spec 2007 0 2008
refl 2001
law 2010
subst 2004 229 1957 2009 2011
+ 0 1929
= 1999 2013
= 229 1957
spec 66 224 267
spec 2015 0 2016
refl 1998
law 2018
subst 2014 231 1956 2017 2019
subst 2000 2001 1962 2012 2020
* 1995 0
+ 229 2005
= 2022 2023
+ 1928 8
* 2025 0
+ 2005 59
= 2026 2027
all 2028
spec 80 224 267
spec 2029 223 2030
spec 2024 0 2031
subst 1997 1998 1962 2021 2032
= 1938 64
+ 1928 0
+ 0 1928
= 2035 2036
spec 18 223 267
spec 2037 224 2038
refl 1935
law 2040
subst 2034 225 1993 2039 2041
subst 1992 1994 1962 2033 2042
subst 1991 1935 1962 2043 1953
subst 1941 1980 1963 1989 2044
subst 1941 1963 1960 1979 2045
subst 1961 1936 1960 2046 1953
+ 1957 111
+ 1956 96
+ 2048 2049
+ 1965 224
+ 1964 111
+ 2051 2052
= 2053 0
+ 1956 1958
+ 1957 2055
+ 1965 2003
= 2057 1969
v n8
* 20 2059
+ 2060 11
+ 2060 0
+ 8 2062
= 2061 2063
all 2064
spec 37 1957 267
spec 2065 1956 2066
spec 2058 1958 2067
+ 111 2049
+ 1957 2069
+ 224 2052
+ 1965 2071
= 2072 1968
= 2071 0
+ 1956 227
+ 1964 1939
= 2076 2003
refl 2075
law 2078
subst 2077 227 1958 1986 2079
+ 224 2003
+ 1964 1516
= 2081 2082
+ 223 11
+ 223 0
+ 8 2085
= 2084 2086
all 2087
spec 37 111 267
spec 2088 1956 2089
spec 2083 96 2090
subst 2074 2075 2055 2080 2091
refl 2070
law 2093
subst 2073 2069 2055 2092 2094
+ 2051 0
+ 1965 1516
= 2096 2097
+ 2060 8
+ 2099 0
= 2100 2061
all 2101
spec 26 1957 267
spec 2102 111 2103
spec 2098 2049 2104
subst 2054 2070 2056 2095 2105
subst 2054 2056 1960 2068 2106
+ 2048 232
+ 2051 1932
= 2109 2096
+ 0 111
= 1932 2111
refl 232
law 2113
subst 2112 231 1956 2017 2114
refl 2108
law 2116
subst 2110 232 2049 2115 2117
+ 0 1932
= 1933 2119
= 1930 1983
refl 230
law 2122
subst 2121 229 1957 2009 2123
refl 233
law 2125
subst 2120 230 2048 2124 2126
subst 1934 2108 2050 2118 2127
subst 1934 2050 1960 2107 2128
subst 1934 1960 1936 2047 2129
subst 1934 1936 234 1955 2130
intro 2131
intro 2132
gen 2133
gen 2134
gen 2135
gen 2136
gen 2137
gen 2138
gen 2139
mp 244 1927 2140
intro 2141
+ 374 8
= 0 2143
= 2143 0
spec 6 0 267
= 2143 16
spec 52 20 267
refl 217
law 2149
subst 2147 216 1 2148 2150
subst 2145 5 0 2146 2151
subst 2144 217 0 2152 2150
subst 204 0 217 2153 267
intro 2154
gen 2155
gen 2156
gen 2157
mp 222 2142 2158
intro 2159
+ 0 54
spec 18 0 267
spec 17 54 2162
= 0 1565
= 1565 0
s 2
s 799
= 2167 147
refl 2166
law 2169
subst 2168 2 0 682 2170
addS 0 1
law 2172
subst 2165 2166 147 2171 2173
refl 2161
law 2175
subst 2164 2161 147 2174 2176
subst 264 2161 213 2163 2177
gen 2178
mp 215 2160 2179
intro 2180
= 227 0
+ 8 20
+ 20 96
= 2184 28
refl 2183
law 2186
subst 2185 20 0 267 2187
+ 0 96
= 227 2189
refl 205
law 2191
subst 2190 96 8 267 2192
subst 2182 2183 11 2188 2193
intro 2194
intro 2195
gen 2196
gen 2197
gen 2198
gen 2199
mp 212 2181 2200
intro 2201
imp 158 83
spec 197 0 267
spec 196 8 2204
mp 2203 2205 267
mp 166 267 2206
intro 2207
dne 2208
intro 2209
gen 2210
gen 2211
mp 202 2202 2212
intro 2213
= 0 8
imp 2215 83
spec 169 0 267
spec 168 8 2217
imp 105 83
imp 2219 187
spec 160 8 267
spec 2220 0 2221
mp 154 2222 267
mp 158 2218 2223
spec 1536 0 1537
refl 0
law 2226
subst 2215 0 8 267 2227
mp 88 2225 2228
mp 92 267 2229
intro 2230
mp 2216 2224 2231
intro 2232
gen 2233
gen 2234
mp 198 2214 2235
intro 2236
imp 101 83
= 16 20
spec 185 8 267
= 2183 0
mp 179 267 267
intro 2242
intro 2243
mp 182 267 2244
intro 2245
dne 2246
= 112 8
imp 2248 83
all 2249
imp 2250 83
imp 2251 83
imp 2252 1915
spec 160 20 267
spec 2253 8 2254
mp 2238 2255 267
mp 178 2247 2256
spec 17 8 2162
subst 2241 11 20 2257 2258
mp 2239 2240 2259
intro 2260
mp 187 267 2261
intro 2262
mp 180 267 267
intro 2264
intro 2265
mp 182 267 2266
intro 2267
dne 2268
mp 101 2269 267
subst 2215 0 1 2270 2227
spec 86 20 267
subst 1915 1 0 2271 2272
mp 187 267 2273
intro 2274
mp 2238 2263 2275
intro 2276
dne 2277
intro 2278
gen 2279
gen 2280
gen 2281
mp 191 2237 2282
intro 2283
= 131 20
imp 2285 83
all 2286
imp 2287 83
spec 143 8 267
= 272 20
imp 2290 83
all 2291
imp 2292 83
imp 92 276
imp 2293 2294
s 111
+ 2296 0
= 2297 20
imp 2298 83
all 2299
imp 2300 83
= 2297 8
imp 2302 83
all 2303
imp 2304 83
imp 92 2305
imp 2301 2306
all 2307
spec 109 9 267
spec 2308 0 2309
spec 2295 8 2310
imp 204 83
imp 2312 276
imp 105 2313
spec 169 8 267
spec 2314 0 2315
mp 92 2316 267
mp 162 2317 267
mp 166 2311 2318
mp 158 2319 267
mp 2288 2289 2320
intro 2321
dne 2322
intro 2323
intro 2324
gen 2325
gen 2326
mp 174 2284 2327
intro 2328
spec 152 0 267
mp 146 2330 267
= 2297 96
imp 2332 83
all 2333
imp 2334 83
spec 2333 0 267
+ 2296 8
= 2337 0
= 0 96
= 0 117
refl 119
law 2341
subst 2340 119 20 267 2342
refl 20
law 2344
subst 2339 20 119 2343 2345
= 2337 112
= 0 20
refl 8
law 2349
subst 2348 8 147 267 2350
+ 54 2189
+ 96 147
+ 111 9
= 0 2354
= 2354 0
+ 96 213
+ 111 290
= 2358 0
+ 54 97
+ 54 1128
= 2361 213
= 112 2111
spec 18 96 267
spec 2363 0 2364
refl 2360
law 2366
subst 2362 97 2189 2365 2367
+ 111 213
+ 54 112
= 2369 2370
+ 224 11
+ 8 1516
= 2372 2373
all 2374
spec 37 96 267
spec 2375 54 2376
spec 2371 0 2377
subst 2359 2360 2352 2368 2378
= 2354 112
refl 2353
law 2381
subst 2380 147 213 2178 2382
subst 2356 2357 2352 2379 2383
subst 2355 2353 2352 2384 2382
+ 1136 8
= 2386 0
= 1137 2370
+ 54 11
= 1106 2389
all 2390
spec 26 54 267
spec 2391 96 2392
spec 2388 0 2393
subst 2387 2360 2352 2368 2394
= 2337 16
= 2296 0
spec 2363 54 2364
= 0 1595
= 1595 0
+ 96 1
s 2401
+ 111 1
s 2403
= 2404 147
add0 96
law 2406
refl 2402
law 2408
subst 2405 2401 96 2407 2409
addS 96 1
law 2411
subst 2400 2402 271 2410 2412
refl 1576
law 2414
subst 2399 1576 271 2413 2415
subst 2397 1576 467 2398 2416
refl 272
law 2418
subst 2396 271 467 2417 2419
subst 2338 1122 2352 2395 2420
subst 2338 2352 2353 2385 2421
subst 2347 147 8 2351 2422
subst 2338 119 20 2346 2423
mp 2290 2336 2424
intro 2425
mp 2335 267 2426
intro 2427
gen 2428
mp 150 2331 2429
intro 2430
dne 2431
mp 2293 267 2432
intro 2433
= 96 97
subst 2215 0 1 267 2227
= 0 2401
+ 20 1
add0 20
law 2439
refl 2438
law 2441
subst 2437 2438 20 2440 2442
subst 2435 1 0 2436 2443
subst 781 28 8 267 2444
mp 40 267 2445
intro 2446
dne 2447
mp 2293 267 2448
intro 2449
mp 146 2434 2450
intro 2451
dne 2452
mp 2293 267 2453
intro 2454
gen 2455
mp 91 267 2456
intro 2457
dne 2458
intro 2459
intro 2460
gen 2461
gen 2462
mp 170 2329 2463
intro 2464
imp 199 263
all 2466
imp 160 2467
all 2468
imp 86 83
= 11 1
imp 2471 83
all 2472
imp 2473 83
imp 2470 2474
all 2475
ind 160
spec 86 0 267
mp 86 267 2478
intro 2479
dne 2480
intro 2481
gen 2482
mp 2476 2477 2483
= 28 271
imp 2485 83
all 2486
imp 2487 83
= 11 2296
imp 2489 83
all 2490
imp 2491 83
spec 137 0 267
spec 136 20 2493
spec 2253 0 267
= 2297 9
imp 2496 83
all 2497
imp 2498 83
imp 2251 2499
spec 137 20 267
spec 2500 0 2501
mp 105 2502 267
subst 2305 147 8 2351 2503
mp 2293 267 2504
intro 2505
mp 2219 2495 2506
mp 187 2494 2507
subst 2492 147 8 2351 2508
mp 2488 267 2509
intro 2510
gen 2511
mp 150 2331 2512
intro 2513
dne 2514
mp 263 267 2515
intro 2516
= 11 271
imp 2518 83
all 2519
imp 2520 83
spec 86 9 267
subst 2521 1 0 2436 2522
mp 263 267 2523
intro 2524
mp 146 2517 2525
intro 2526
dne 2527
intro 2528
gen 2529
intro 2530
gen 2531
mp 2469 2484 2532
mp 161 2465 2533
intro 2534
= 147 1
imp 2536 83
= 9 147
imp 2538 83
all 2539
imp 2540 83
imp 2537 2541
imp 152 2542
all 2543
imp 1091 83
= 1 147
imp 2546 83
all 2547
imp 2548 83
imp 2545 2549
ind 152
mp 1091 267 1097
intro 2552
dne 2553
intro 2554
mp 2550 2551 2555
= 147 147
spec 2539 0 267
refl 147
law 2559
mp 2557 2558 2560
intro 2561
intro 2562
intro 2563
gen 2564
mp 2544 2556 2565
mp 153 2535 2566
intro 2567
nz 0
law 2569
= 288 799
+ 0 9
= 2572 2
= 9 1
imp 2573 2574
+ 0 130
= 2576 16
= 130 8
imp 2577 2578
all 2579
spec 49 147 267
spec 2580 1 2581
spec 2575 8 2582
+ 130 8
= 2584 0
= 0 2438
refl 799
law 2587
subst 2586 799 8 801 2588
subst 2585 8 799 2589 267
+ 54 16
= 0 2584
= 1497 0
+ 54 21
= 2594 213
= 28 45
spec 18 8 267
spec 2596 0 2597
refl 2389
law 2599
subst 2595 11 16 2598 2600
+ 54 28
= 1111 2602
spec 2391 8 2392
spec 2603 0 2604
subst 2593 2389 2591 2601 2605
= 2584 16
spec 2596 54 2597
= 0 1558
s 2438
= 2610 147
refl 2167
law 2612
subst 2611 799 8 801 2613
addS 8 1
law 2615
subst 1760 2167 9 2614 2616
refl 1565
law 2618
subst 2609 1565 9 2617 2619
subst 521 1565 290 2608 2620
refl 10
law 2622
subst 2607 9 290 2621 2623
subst 2585 1106 2591 2606 2624
subst 2592 10 2591 2625 2623
+ 8 213
+ 20 290
= 2628 0
+ 20 213
= 2630 2602
+ 96 11
+ 8 97
= 2632 2633
all 2634
spec 37 8 267
spec 2635 54 2636
spec 2631 0 2637
subst 2629 2389 2591 2601 2638
= 281 28
refl 288
law 2641
subst 2640 147 213 2178 2642
subst 970 2627 2591 2639 2643
subst 970 2591 10 2626 2644
subst 970 10 799 2590 2645
mp 2571 2583 2646
mp 2536 2570 2647
mp 83 267 2648
intro 2649
gen 2650
mp 141 267 2651
intro 2652
dne 2653
intro 2654
gen 2655
mp 144 2568 2656
intro 2657
= 272 130
imp 2659 83
all 2660
imp 2661 83
spec 2660 0 267
+ 271 8
= 2664 147
= 0 119
refl 28
law 2667
subst 2666 28 8 267 2668
subst 2348 8 28 2669 2350
= 2664 0
+ 54 45
s 28
s 119
= 0 2674
= 2674 0
+ 45 54
+ 8 96
+ 2678 54
= 2679 0
+ 0 304
= 2627 2389
spec 37 0 267
spec 36 54 2683
spec 2682 20 2684
+ 0 1558
+ 8 1576
= 2687 11
= 97 2189
spec 18 20 267
spec 2689 54 2690
refl 2686
law 2692
subst 2688 1558 304 2691 2693
+ 2678 0
= 2695 2633
spec 26 0 267
spec 25 20 2697
spec 2696 54 2698
subst 2680 2686 2681 2694 2699
subst 2680 2681 2672 2685 2700
s 45
= 0 2679
+ 45 1
s 2704
+ 2678 1
s 2706
= 2707 147
add0 45
law 2709
refl 2705
law 2711
subst 2708 2704 45 2710 2712
addS 45 1
law 2714
subst 2680 2705 2702 2713 2715
refl 2677
law 2717
subst 2703 2677 2702 2716 2718
= 2674 147
spec 2689 0 2690
refl 2673
law 2722
subst 2720 28 45 2721 2723
subst 2676 2702 2677 2719 2724
subst 2676 2677 2672 2701 2725
subst 2675 2673 2672 2726 2723
= 1508 0
+ 54 119
= 2729 213
refl 2602
law 2731
subst 2730 28 45 2721 2732
= 1122 2360
spec 2391 20 2392
spec 2734 0 2735
subst 2728 2602 2672 2733 2736
= 2664 16
= 0 1576
= 2402 147
refl 2610
law 2741
subst 2740 2438 20 2440 2742
addS 20 1
law 2744
subst 1764 2610 130 2743 2745
refl 1558
law 2747
subst 2739 1558 130 2746 2748
subst 527 1558 304 2691 2749
refl 131
law 2751
subst 2738 130 304 2750 2752
subst 2671 1111 2672 2737 2753
subst 2671 2672 2673 2727 2754
subst 2665 28 8 2670 2755
mp 132 2663 2756
intro 2757
mp 2662 267 2758
intro 2759
gen 2760
mp 91 267 2761
intro 2762
dne 2763
intro 2764
gen 2765
gen 2766
mp 138 2658 2767
intro 2768
+ 224 96
+ 2770 0
= 2771 117
imp 2772 83
all 2773
imp 2774 83
+ 223 111
+ 2776 0
= 2777 2770
imp 2778 83
all 2779
imp 2780 83
+ 2770 11
= 2782 117
spec 2779 11 267
+ 2776 21
= 2785 2189
+ 224 8
= 0 224
+ 223 20
= 0 2789
refl 2787
law 2791
subst 2790 2787 111 267 2792
refl 111
law 2794
subst 2788 111 2787 2793 2795
+ 2789 0
= 2785 2797
= 0 1128
refl 97
law 2800
subst 2799 97 20 267 2801
subst 2339 20 97 2802 2345
= 2785 0
+ 96 224
+ 8 2805
+ 0 2806
+ 2787 97
+ 2789 1128
= 0 2809
= 2809 0
+ 8 224
+ 2812 2189
+ 20 223
+ 8 111
+ 2814 2815
= 2816 0
+ 0 2805
+ 8 2818
spec 2635 0 2636
spec 35 2805 2820
+ 224 2189
+ 8 2822
+ 223 2815
+ 20 2824
= 2825 28
= 2824 0
+ 0 2770
+ 8 2776
= 2829 11
+ 0 223
= 2085 2831
spec 18 224 267
spec 2832 96 2833
refl 2828
law 2835
subst 2830 2770 2805 2834 2836
+ 1928 11
+ 8 2035
= 2838 2839
all 2840
spec 37 224 267
spec 2841 0 2842
spec 2087 96 2843
subst 2827 2828 2818 2837 2844
refl 2823
law 2846
subst 2826 2822 2818 2845 2847
+ 2814 0
+ 20 2085
= 2849 2850
+ 119 0
= 2852 2632
all 2853
spec 26 8 267
spec 2854 224 2855
spec 2851 2189 2856
subst 2817 2823 2819 2848 2857
subst 2817 2819 2807 2821 2858
+ 2812 97
+ 2814 1128
= 2861 2849
refl 2860
law 2863
subst 2862 97 2189 2365 2864
+ 0 1128
= 2809 2866
spec 2832 8 2833
refl 2808
law 2869
subst 2867 2787 2812 2868 2870
subst 2811 2860 2813 2865 2871
subst 2811 2813 2807 2859 2872
subst 2810 2808 2807 2873 2870
+ 2805 16
+ 111 223
+ 2876 2183
= 2877 0
+ 0 2812
+ 96 2879
+ 8 2814
+ 111 2881
= 2882 0
+ 96 2812
+ 0 2884
+ 111 2814
+ 8 2886
= 2887 11
+ 111 28
+ 20 112
= 2889 2890
spec 2375 8 2376
spec 2891 224 2892
refl 2885
law 2894
subst 2888 2884 2806 2893 2895
+ 111 11
+ 8 112
= 2897 2898
spec 2375 0 2376
spec 2899 2812 2900
subst 2883 2885 2807 2896 2901
+ 224 16
+ 96 2903
+ 223 2183
+ 111 2905
= 2906 112
= 2905 0
+ 0 2787
+ 8 2789
= 2910 11
refl 2909
law 2912
subst 2911 2787 2812 2868 2913
spec 2087 8 2843
subst 2908 2909 2879 2914 2915
refl 2904
law 2917
subst 2907 2903 2879 2916 2918
+ 2876 0
+ 111 2085
= 2920 2921
+ 2787 0
= 2923 2372
all 2924
spec 26 96 267
spec 2925 224 2926
spec 2922 16 2927
subst 2878 2904 2880 2919 2928
subst 2878 2880 2807 2902 2929
+ 2805 11
+ 2876 21
= 2932 2920
refl 2931
law 2934
subst 2933 11 16 2598 2935
+ 0 21
= 2785 2937
refl 2782
law 2939
subst 2938 2770 2805 2834 2940
subst 2804 2931 2875 2936 2941
subst 2804 2875 2807 2930 2942
subst 2804 2807 2808 2874 2943
subst 2798 97 20 2803 2944
subst 2786 2787 111 2796 2945
mp 2783 2784 2946
intro 2947
mp 2781 267 2948
intro 2949
gen 2950
mp 100 267 2951
intro 2952
dne 2953
mp 2775 267 2954
intro 2955
gen 2956
mp 115 267 2957
intro 2958
dne 2959
intro 2960
intro 2961
gen 2962
gen 2963
gen 2964
gen 2965
mp 129 2769 2966
intro 2967
= 2897 20
spec 1518 11 267
+ 224 21
= 2971 0
= 2971 16
= 0 111
= 0 1521
refl 1128
law 2976
subst 2975 1128 96 267 2977
refl 96
law 2979
subst 2974 96 1128 2978 2980
+ 0 2815
+ 1128 0
+ 1521 8
= 0 2984
= 2984 0
+ 2815 0
+ 20 224
+ 2988 8
= 2989 0
+ 8 2111
spec 35 111 2820
+ 20 2787
= 2993 28
spec 1984 0 1985
refl 2898
law 2996
subst 2994 112 2111 2995 2997
+ 2988 0
+ 20 1516
= 2999 3000
spec 2854 111 2855
spec 3001 0 3002
subst 2990 2898 2991 2998 3003
subst 2990 2991 2982 2992 3004
= 2984 16
spec 1984 8 1985
refl 2983
law 3008
subst 3006 1128 2815 3007 3009
subst 2986 2987 2982 3005 3010
subst 2985 2983 2982 3011 3009
+ 111 16
+ 224 2183
= 3014 0
+ 8 1521
= 3016 11
refl 2866
law 3018
subst 3017 1128 2815 3007 3019
spec 2088 0 2089
spec 2374 8 3021
subst 3015 2866 2982 3020 3022
= 2971 1516
refl 2897
law 3025
subst 3024 11 16 2598 3026
subst 2972 3013 2982 3023 3027
subst 2972 2982 2983 3012 3028
subst 2973 1128 96 2981 3029
subst 2972 97 20 2803 3030
mp 2969 2970 3031
intro 3032
mp 1520 267 3033
intro 3034
gen 3035
mp 100 267 3036
intro 3037
dne 3038
mp 1907 267 3039
intro 3040
gen 3041
mp 100 267 3042
intro 3043
dne 3044
intro 3045
intro 3046
gen 3047
gen 3048
gen 3049
mp 110 2968 3050
intro 3051
= 799 0
spec 90 1 267
= 2438 0
subst 3055 8 0 267 801
mp 3053 3054 3056
intro 3057
intro 3058
gen 3059
gen 3060
mp 95 3052 3061
intro 3062
spec 84 0 267
mp 6 3064 2146
intro 3065
gen 3066
mp 87 3063 3067
intro 3068
* 205 8
= 3070 0
* 0 21
* 8 205
= 3073 0
* 0 20
+ 3075 64
* 8 96
* 8 20
+ 3077 3078
= 3079 0
+ 70 64
+ 1943 3078
= 3082 1945
spec 66 0 267
spec 65 8 3084
refl 3081
law 3086
subst 3083 64 59 3085 3087
+ 0 3078
= 3079 3089
spec 65 20 3084
refl 3076
law 3092
subst 3090 3075 70 3091 3093
subst 3080 3081 77 3088 3094
* 8 97
+ 3077 59
= 3096 3097
spec 74 0 267
spec 73 20 3099
spec 3098 8 3100
subst 3074 3076 77 3095 3101
* 205 0
* 0 205
= 3103 3104
spec 66 21 267
spec 3105 0 3106
subst 3071 3072 77 3102 3107
gen 3108
gen 3109
gen 3110
mp 81 3069 3111
intro 3112
* 20 288
* 20 147
+ 69 3115
= 3114 3116
imp 72 3117
all 3118
* 8 2
* 8 1
+ 59 3121
= 3120 3122
ind 72
* 20 799
= 3125 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3129 3130
* 20 1
= 0 3132
mul0 8
law 3134
refl 3121
law 3136
subst 3133 3121 1 3135 3137
refl 3128
law 3139
subst 3131 1 3121 3138 3140
= 0 3129
add0 59
law 3143
subst 3142 3128 59 3144 3140
subst 3127 3128 3122 3141 3145
= 3125 70
refl 3120
law 3148
subst 3147 2 0 682 3149
subst 3126 59 3122 3146 3150
mp 3123 3124 3151
* 96 281
= 3153 0
* 20 12
s 21
* 96 3156
= 3157 0
+ 68 20
* 96 21
+ 3160 96
= 3161 0
+ 71 20
* 96 20
+ 3164 1943
+ 3165 96
= 3166 0
+ 70 20
+ 69 3168
+ 1943 96
+ 3164 3170
+ 3164 0
= 3171 3172
* 96 9
= 0 3174
mulS 20 0
law 3176
refl 3115
law 3178
subst 3175 3115 3168 3177 3179
refl 3169
law 3181
subst 3173 3168 3115 3180 3182
+ 3165 0
+ 3164 1945
= 3184 3185
* 111 96
+ 3187 8
+ 3188 0
+ 3187 11
= 3189 3190
all 3191
spec 26 69 267
spec 3192 70 3193
spec 3186 20 3194
subst 3167 3169 3116 3183 3195
= 3161 2189
refl 3159
law 3198
subst 3197 68 71 267 3199
subst 3162 3163 3116 3196 3200
mulS 20 11
law 3202
subst 3158 3159 3116 3201 3203
* 96 0
= 3153 3205
addS 8 0
law 3207
refl 3114
law 3209
subst 3206 288 12 3208 3210
subst 3154 3155 3116 3204 3211
intro 3212
gen 3213
mp 3119 3152 3214
gen 3215
gen 3216
mp 75 3113 3217
intro 3218
* 8 147
* 147 8
= 3220 3221
imp 65 3222
all 3223
* 0 1
= 3225 51
ind 65
= 3121 0
= 0 351
refl 51
law 3230
subst 3229 51 1 813 3231
mul0 0
law 3233
subst 3228 1 51 3232 3234
mp 3226 3227 3235
* 20 9
= 3237 0
+ 59 8
+ 69 20
= 3240 0
+ 64 8
* 9 20
= 0 3243
spec 62 0 267
spec 61 8 3245
refl 3221
law 3247
subst 3244 3221 3242 3246 3248
= 3240 45
refl 3239
law 3251
subst 3250 59 64 267 3252
subst 3241 3242 3221 3249 3253
mulS 8 0
law 3255
subst 3238 3239 3221 3254 3256
intro 3257
gen 3258
mp 3224 3236 3259
gen 3260
mp 67 3219 3261
intro 3262
* 9 147
+ 3220 147
= 3264 3265
imp 61 3266
all 3267
* 147 1
+ 3225 1
= 3269 3270
ind 61
* 9 1
= 3273 0
+ 3121 1
= 0 3275
add0 3225
law 3277
refl 3270
law 3279
subst 3276 3270 3225 3278 3280
= 0 3121
refl 3225
law 3283
subst 3282 3225 1 3234 3284
subst 917 3225 3270 3281 3285
mul0 147
law 3287
subst 3274 1 3270 3286 3288
mp 3271 3272 3289
* 130 9
= 3291 0
+ 58 9
* 130 8
+ 3294 130
= 3295 0
+ 60 9
+ 69 8
+ 3298 130
= 3299 0
+ 60 8
s 3301
+ 3298 20
s 3303
= 3304 0
+ 3239 0
s 3306
+ 3240 8
s 3308
= 3309 0
+ 3239 147
+ 3240 9
= 3312 2572
= 0 3237
refl 3220
law 3315
subst 3314 3220 3239 3256 3316
refl 3311
law 3318
subst 3313 3239 3220 3317 3319
= 0 3312
addS 3239 0
law 3322
subst 3321 3311 3307 3323 3319
subst 3310 3311 3265 3320 3324
= 3304 147
+ 3298 0
+ 3130 8
= 3327 3328
+ 3164 8
+ 3330 0
+ 3172 8
= 3331 3332
all 3333
spec 32 59 267
spec 3334 0 3335
spec 3329 8 3336
refl 3302
law 3338
subst 3326 3301 3306 3337 3339
subst 3305 3307 3265 3325 3340
addS 60 8
law 3342
subst 3300 3302 3265 3341 3343
= 3295 2576
refl 3293
law 3346
subst 3345 58 60 267 3347
subst 3296 3297 3265 3344 3348
mulS 9 0
law 3350
subst 3292 3293 3265 3349 3351
intro 3352
gen 3353
mp 3268 3290 3354
gen 3355
mp 63 3263 3356
intro 3357
* 54 147
= 3359 147
imp 56 3360
all 3361
* 54 1
= 3363 1
ind 56
mul0 54
law 3366
mp 3364 3365 3367
* 54 9
= 3369 0
= 354 0
s 756
s 711
= 3373 0
s 55
s 345
= 3376 147
refl 3375
law 3378
subst 3377 55 0 267 3379
= 3373 147
add0 55
law 3382
refl 3372
law 3384
subst 3381 756 55 3383 3385
subst 3374 3375 147 3380 3386
addS 55 1
law 3388
subst 3371 3372 147 3387 3389
mulS 54 0
law 3391
subst 3370 450 147 3390 3392
intro 3393
gen 3394
mp 3362 3368 3395
mp 57 3358 3396
intro 3397
* 1 147
= 3399 1
imp 52 3400
all 3401
* 1 1
= 3403 1
ind 52
mul0 1
law 3406
mp 3404 3405 3407
* 1 9
= 3409 0
= 544 0
add0 51
law 3412
subst 3411 51 1 267 3413
mulS 1 0
law 3415
subst 3410 595 1 3414 3416
intro 3417
gen 3418
mp 3402 3408 3419
mp 53 3398 3420
intro 3421
= 97 28
= 96 20
imp 3423 3424
= 112 11
imp 3426 1066
all 3427
spec 43 20 267
spec 3428 8 3429
spec 3425 0 3430
= 119 0
= 2678 0
subst 3433 16 11 2258 267
subst 3432 45 11 3434 2721
mp 39 3431 3435
intro 3436
gen 3437
gen 3438
gen 3439
mp 50 3422 3440
intro 3441
+ 20 147
= 3443 288
imp 3444 40
imp 41 3445
all 3446
= 799 2
imp 3448 88
ind 41
subst 3055 2 0 682 267
subst 204 799 0 3451 2589
intro 3452
mp 3449 3450 3453
= 2673 12
inj 28 11
law 3456
+ 96 9
= 3458 0
subst 3459 288 12 3208 267
= 0 3458
addS 20 0
law 3462
refl 3443
law 3464
subst 3461 3443 2673 3463 3465
subst 2676 3443 12 3460 3466
mp 3455 3457 3467
mp 39 267 3468
intro 3469
intro 3470
gen 3471
mp 3447 3454 3472
gen 3473
gen 3474
mp 44 3442 3475
intro 3476
+ 96 21
= 3478 0
+ 205 8
= 3480 0
+ 2183 0
+ 2184 0
+ 20 97
= 3483 3484
spec 2854 20 2855
spec 3485 0 3486
= 3480 16
spec 2689 8 2690
refl 22
law 3490
subst 3488 21 2183 3489 3491
subst 3481 3482 34 3487 3492
= 0 3480
+ 205 0
+ 96 28
= 3495 3496
= 2983 2897
all 3498
spec 26 20 267
spec 3499 8 3500
spec 3497 0 3501
subst 3494 22 23 3502 3491
subst 3479 22 34 3493 3503
gen 3504
gen 3505
gen 3506
mp 38 3477 3507
intro 3508
+ 20 16
+ 119 20
= 0 3511
spec 3499 0 3500
spec 2853 8 3513
refl 29
law 3515
subst 3512 29 3510 3514 3516
= 3478 97
refl 23
law 3519
subst 3518 11 16 2598 3520
subst 3479 3510 29 3517 3521
subst 3481 23 29 3522 3502
gen 3523
gen 3524
gen 3525
mp 33 3509 3526
intro 3527
+ 21 147
+ 20 288
= 3529 3530
imp 24 3531
all 3532
+ 11 1
+ 8 2
= 3534 3535
ind 24
+ 21 1
= 3538 0
= 21 28
= 0 799
refl 2
law 3542
subst 3541 2 0 682 3543
refl 11
law 3545
subst 3540 0 2 3544 3546
add0 11
law 3548
subst 3539 11 3535 3547 3549
mp 3536 3537 3550
+ 205 9
= 3552 0
s 22
s 3480
= 3555 0
s 23
s 3478
= 3558 0
+ 20 12
+ 96 3156
= 3561 97
= 0 281
subst 3563 288 12 3208 2642
refl 3560
law 3565
subst 3562 12 288 3564 3566
= 0 3561
addS 20 11
law 3569
subst 3568 3560 3557 3570 3566
subst 3559 3560 3530 3567 3571
= 3555 147
refl 3554
law 3574
subst 3573 22 23 267 3575
subst 3556 3557 3530 3572 3576
addS 21 0
law 3578
subst 3553 3554 3530 3577 3579
intro 3580
gen 3581
mp 3533 3551 3582
gen 3583
gen 3584
mp 27 3528 3585
intro 3586
+ 147 8
= 288 3588
imp 17 3589
all 3590
= 2 5
ind 17
= 0 793
refl 5
law 3595
subst 3594 5 0 2146 3596
subst 3053 0 5 3597 682
mp 3592 3593 3598
= 3156 0
s 16
+ 9 20
= 0 3602
spec 14 0 267
spec 13 8 3604
refl 3588
law 3606
subst 3603 3588 3601 3605 3607
= 3156 147
refl 12
law 3610
subst 3609 11 16 267 3611
subst 3600 3601 3588 3608 3612
subst 970 12 3588 3613 3208
intro 3614
gen 3615
mp 3591 3599 3616
gen 3617
mp 19 3587 3618
intro 3619
+ 9 147
= 3621 336
imp 13 3622
all 3623
+ 147 1
= 3625 2166
ind 13
+ 9 1
= 3628 0
subst 2538 0 2 3544 2560
add0 147
law 3631
subst 3629 147 2166 3630 3632
mp 3626 3627 3633
+ 130 9
= 3635 0
s 10
s 2584
= 3638 0
s 12
s 3156
= 3641 147
refl 3640
law 3643
subst 3642 12 288 3564 3644
= 3638 147
refl 3637
law 3647
subst 3646 10 12 267 3648
subst 3639 3640 336 3645 3649
addS 9 0
law 3651
subst 3636 3637 336 3650 3652
intro 3653
gen 3654
mp 3624 3634 3655
gen 3656
mp 15 3620 3657
intro 3658
+ 1 147
= 3660 147
imp 6 3661
all 3662
ind 6
mp 594 3664 688
+ 1 9
= 3666 0
s 5
s 793
= 3669 147
refl 3668
law 3671
subst 3670 5 0 267 3672
addS 1 0
law 3674
subst 3667 3668 147 3673 3675
intro 3676
gen 3677
mp 3663 3665 3678
mp 7 3659 3679
intro 3680
gen 682
mp 4 3681 3682"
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
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((Nat.succ 0) + n1) = n0)) → ((((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((Nat.succ n1) = n0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (((Nat.succ 0) + n1) = n0)) ∧ ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (n1 = 0))) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((Nat.succ n1) = n0))))) :=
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
