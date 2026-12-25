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
  peanis_table% "v n4
z
s 1
+ 0 2
v n0
+ 3 4
v n5
= 5 6
bot
imp 7 8
all 9
imp 10 8
v n3
+ 12 2
v n1
+ 13 14
= 15 0
imp 11 16
+ 6 4
= 18 3
imp 19 8
all 20
imp 21 8
= 14 1
imp 22 23
imp 24 8
imp 17 25
imp 26 8
+ 13 4
= 28 6
imp 29 8
all 30
imp 31 8
v n2
+ 33 2
+ 34 4
= 35 0
imp 32 36
= 18 13
imp 38 8
all 39
imp 40 8
= 4 1
imp 41 42
imp 43 8
imp 37 44
imp 45 8
s 0
+ 47 4
= 48 6
imp 49 8
all 50
imp 51 8
s 12
+ 53 4
= 54 6
imp 55 8
all 56
imp 57 8
s 33
+ 59 4
= 60 12
imp 61 8
all 62
imp 63 8
s 14
+ 65 4
= 66 0
imp 67 8
all 68
imp 69 8
imp 64 70
imp 70 64
imp 72 8
imp 71 73
imp 74 8
imp 58 75
imp 52 76
imp 46 77
imp 27 78
all 79
all 80
all 81
all 82
all 83"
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
= 28 220
imp 241 83
all 242
imp 243 83
= 11 220
imp 245 83
all 246
imp 247 83
= 10 111
imp 249 83
all 250
imp 251 83
= 131 96
imp 253 83
all 254
imp 255 83
imp 252 256
imp 256 252
hyp
+ 111 54
+ 260 0
= 261 220
imp 262 83
all 263
imp 264 83
+ 96 54
+ 266 8
= 267 111
imp 265 268
+ 220 0
= 270 260
imp 271 83
all 272
imp 273 83
= 8 1
imp 274 275
+ 266 0
= 277 220
imp 278 83
all 279
imp 280 83
+ 20 54
+ 282 0
= 283 111
imp 281 284
= 270 266
imp 286 83
all 287
imp 288 83
imp 289 145
= 112 8
imp 291 83
all 292
imp 293 83
imp 294 83
= 270 8
imp 296 83
all 297
imp 298 83
imp 299 83
= 10 220
imp 301 83
all 302
imp 303 83
imp 300 304
spec 193 96 259
spec 305 0 306
+ 260 20
+ 96 308
+ 309 220
+ 310 8
s 311
+ 312 0
= 313 311
imp 314 83
all 315
imp 316 83
+ 20 267
+ 318 111
+ 319 0
spec 143 320 259
+ 130 220
+ 322 267
+ 323 111
+ 324 0
= 325 311
imp 326 83
all 327
imp 328 83
= 313 324
imp 330 83
all 331
imp 332 83
+ 220 54
+ 334 96
+ 111 335
+ 336 219
+ 337 20
s 338
+ 339 0
s 96
+ 341 219
+ 342 308
+ 343 220
= 340 344
imp 345 83
all 346
imp 347 83
+ 344 0
= 349 8
imp 350 83
all 351
imp 352 83
= 340 8
imp 354 83
all 355
imp 356 83
imp 353 357
imp 348 358
+ 219 54
+ 360 111
+ 220 361
v n7
+ 362 363
+ 364 96
s 365
+ 366 0
= 367 20
imp 368 83
all 369
imp 370 83
= 367 8
imp 372 83
all 373
imp 374 83
imp 92 375
imp 371 376
all 377
+ 9 111
+ 379 283
+ 380 96
s 320
spec 109 382 259
spec 378 381 383
spec 359 320 384
+ 382 1
= 386 381
spec 331 1 259
+ 312 1
= 389 0
* 54 8
* 54 20
* 54 96
* 54 111
s 54
+ 394 395
+ 393 396
+ 392 397
+ 391 398
+ 55 399
= 0 324
= 324 0
* 1 96
+ 403 396
+ 392 404
+ 391 405
+ 55 406
* 1 8
* 1 111
+ 409 1
+ 393 410
+ 212 411
+ 408 412
+ 51 413
+ 407 414
+ 406 413
= 416 399
+ 54 1
= 418 54
* 54 220
+ 420 395
+ 409 421
+ 393 422
+ 392 423
* 1 220
+ 425 1
+ 394 426
+ 403 427
+ 212 428
+ 424 429
+ 394 421
+ 393 431
+ 392 432
= 430 433
+ 55 424
+ 51 429
+ 435 436
+ 55 433
= 437 438
imp 434 439
imp 419 440
* 54 219
+ 442 395
+ 425 443
+ 394 444
+ 393 445
* 1 219
+ 447 1
+ 420 448
+ 409 449
+ 403 450
+ 446 451
= 452 8
+ 55 446
+ 51 451
+ 454 455
+ 55 8
= 456 457
imp 453 458
imp 419 459
all 460
= 418 20
* 54 363
+ 463 395
+ 447 464
+ 420 465
+ 394 466
* 1 363
+ 468 1
+ 442 469
+ 425 470
+ 409 471
+ 467 472
= 473 8
+ 55 467
+ 51 472
+ 475 476
= 477 230
imp 474 478
imp 462 479
all 480
all 481
v n8
* 54 483
+ 484 395
+ 468 485
+ 442 486
+ 420 487
+ 488 96
= 489 8
+ 55 488
+ 51 96
+ 491 492
= 493 230
imp 490 494
imp 462 495
all 496
all 497
all 498
+ 55 111
+ 500 492
= 501 230
imp 224 502
imp 462 503
all 504
all 505
all 506
all 507
+ 54 220
= 509 20
+ 500 228
= 511 230
imp 224 512
imp 510 513
all 514
all 515
all 516
all 517
all 518
spec 239 54 259
spec 519 1 520
spec 508 406 521
spec 499 413 522
spec 482 54 523
spec 461 399 524
spec 441 0 525
spec 3 54 259
mp 419 526 527
+ 405 412
= 529 398
+ 423 428
= 531 432
+ 55 423
+ 51 428
+ 533 534
+ 55 432
= 535 536
imp 532 537
imp 419 538
+ 445 450
= 540 8
+ 55 445
+ 51 450
+ 542 543
= 544 457
imp 541 545
imp 419 546
all 547
+ 466 471
= 549 8
+ 55 466
+ 51 471
+ 551 552
= 553 230
imp 550 554
imp 462 555
all 556
all 557
+ 487 96
= 559 8
+ 55 487
+ 561 492
= 562 230
imp 560 563
imp 462 564
all 565
all 566
all 567
spec 508 405 521
spec 568 412 569
spec 558 54 570
spec 548 398 571
spec 539 8 572
mp 419 573 527
+ 404 411
= 575 397
+ 422 427
= 577 431
+ 55 422
+ 51 427
+ 579 580
+ 55 431
= 581 582
imp 578 583
imp 419 584
+ 444 449
= 586 8
+ 55 444
+ 51 449
+ 588 589
= 590 457
imp 587 591
imp 419 592
all 593
+ 465 470
= 595 8
+ 55 465
+ 51 470
+ 597 598
= 599 230
imp 596 600
imp 462 601
all 602
all 603
+ 486 96
= 605 8
+ 55 486
+ 607 492
= 608 230
imp 606 609
imp 462 610
all 611
all 612
all 613
spec 508 404 521
spec 614 411 615
spec 604 54 616
spec 594 397 617
spec 585 20 618
mp 419 619 527
+ 396 410
= 621 396
+ 1 54
= 623 54
+ 421 426
= 625 421
+ 51 421
+ 55 426
+ 627 628
+ 55 421
= 629 630
imp 626 631
imp 624 632
+ 443 448
= 634 8
+ 51 443
+ 55 448
+ 636 637
= 638 457
imp 635 639
imp 624 640
all 641
= 623 20
+ 464 469
= 644 8
+ 51 464
+ 55 469
+ 646 647
= 648 230
imp 645 649
imp 643 650
all 651
all 652
+ 485 96
= 654 8
+ 51 485
+ 55 96
+ 656 657
= 658 230
imp 655 659
imp 643 660
all 661
all 662
all 663
+ 51 111
+ 665 657
= 666 230
imp 224 667
imp 643 668
all 669
all 670
all 671
all 672
+ 1 220
= 674 20
+ 665 228
= 676 230
imp 224 677
imp 675 678
all 679
all 680
all 681
all 682
all 683
spec 239 1 259
spec 684 54 685
spec 673 396 686
spec 664 410 687
spec 653 54 688
spec 642 396 689
spec 633 96 690
spec 6 54 259
mp 624 691 692
+ 395 1
= 694 395
+ 55 395
+ 51 1
+ 696 697
= 698 696
imp 695 699
imp 419 700
= 694 8
= 698 457
imp 702 703
imp 419 704
all 705
= 698 230
imp 702 707
imp 462 708
all 709
all 710
+ 395 96
= 712 8
+ 696 492
= 714 230
imp 713 715
imp 462 716
all 717
all 718
all 719
spec 508 395 521
spec 720 1 721
spec 711 54 722
spec 706 395 723
spec 701 111 724
mp 419 725 527
spec 3 395 259
mp 695 726 727
mp 622 693 728
mp 576 620 729
mp 530 574 730
mp 417 528 731
= 96 414
= 380 407
+ 391 424
= 323 735
= 111 0
+ 735 0
= 324 738
imp 737 739
imp 736 740
= 343 8
= 220 0
= 344 11
imp 743 744
imp 742 745
all 746
s 111
+ 748 363
+ 749 335
= 750 8
+ 750 20
= 752 11
imp 200 753
imp 751 754
all 755
all 756
spec 207 380 259
spec 757 96 758
spec 747 407 759
spec 741 414 760
= 323 0
+ 394 54
+ 403 763
+ 212 764
+ 391 765
+ 51 766
+ 409 54
+ 403 768
+ 392 769
+ 408 770
+ 55 771
+ 767 772
+ 766 771
= 774 406
+ 420 54
+ 409 776
+ 403 777
+ 392 778
+ 425 54
+ 409 780
+ 393 781
+ 212 782
+ 779 783
= 784 424
+ 51 779
+ 55 783
+ 786 787
= 788 435
imp 785 789
imp 624 790
+ 442 54
+ 425 792
+ 409 793
+ 393 794
+ 447 54
+ 425 796
+ 394 797
+ 403 798
+ 795 799
= 800 8
+ 51 795
+ 55 799
+ 802 803
= 804 457
imp 801 805
imp 624 806
all 807
+ 463 54
+ 447 809
+ 425 810
+ 394 811
+ 468 54
+ 447 813
+ 420 814
+ 409 815
+ 812 816
= 817 8
+ 51 812
+ 55 816
+ 819 820
= 821 230
imp 818 822
imp 643 823
all 824
all 825
+ 484 54
+ 468 827
+ 447 828
+ 420 829
+ 830 96
= 831 8
+ 51 830
+ 833 657
= 834 230
imp 832 835
imp 643 836
all 837
all 838
all 839
spec 673 766 686
spec 840 771 841
spec 826 54 842
spec 808 406 843
spec 791 0 844
mp 624 845 692
+ 765 770
= 847 405
+ 778 782
= 849 423
+ 55 778
+ 51 782
+ 851 852
= 853 533
imp 850 854
imp 419 855
+ 794 798
= 857 8
+ 55 794
+ 51 798
+ 859 860
= 861 457
imp 858 862
imp 419 863
all 864
+ 811 815
= 866 8
+ 55 811
+ 51 815
+ 868 869
= 870 230
imp 867 871
imp 462 872
all 873
all 874
+ 829 96
= 876 8
+ 55 829
+ 878 492
= 879 230
imp 877 880
imp 462 881
all 882
all 883
all 884
spec 508 765 521
spec 885 770 886
spec 875 54 887
spec 865 405 888
spec 856 8 889
mp 419 890 527
+ 764 769
= 892 404
+ 777 781
= 894 422
+ 51 777
+ 55 781
+ 896 897
= 898 579
imp 895 899
imp 624 900
+ 793 797
= 902 8
+ 51 793
+ 55 797
+ 904 905
= 906 457
imp 903 907
imp 624 908
all 909
+ 810 814
= 911 8
+ 51 810
+ 55 814
+ 913 914
= 915 230
imp 912 916
imp 643 917
all 918
all 919
+ 828 96
= 921 8
+ 51 828
+ 923 657
= 924 230
imp 922 925
imp 643 926
all 927
all 928
all 929
spec 673 764 686
spec 930 769 931
spec 920 54 932
spec 910 404 933
spec 901 20 934
mp 624 935 692
+ 763 768
= 937 396
+ 1 1
= 939 1
+ 776 780
= 941 421
+ 51 776
+ 51 780
+ 943 944
= 945 627
imp 942 946
imp 940 947
+ 792 796
= 949 8
+ 51 792
+ 51 796
+ 951 952
+ 51 8
= 953 954
imp 950 955
imp 940 956
all 957
= 939 20
+ 809 813
= 960 8
+ 51 809
+ 51 813
+ 962 963
= 964 230
imp 961 965
imp 959 966
all 967
all 968
+ 827 96
= 970 8
+ 51 827
+ 972 492
= 973 230
imp 971 974
imp 959 975
all 976
all 977
all 978
+ 665 492
= 980 230
imp 224 981
imp 959 982
all 983
all 984
all 985
all 986
spec 684 1 685
spec 987 763 988
spec 979 768 989
spec 969 1 990
spec 958 396 991
spec 948 96 992
spec 3 1 259
mp 940 993 994
+ 54 54
= 996 395
+ 55 54
+ 51 54
+ 998 999
= 1000 696
imp 997 1001
imp 419 1002
= 996 8
= 1000 457
imp 1004 1005
imp 419 1006
all 1007
= 1000 230
imp 1004 1009
imp 462 1010
all 1011
all 1012
+ 54 96
= 1014 8
+ 998 492
= 1016 230
imp 1015 1017
imp 462 1018
all 1019
all 1020
all 1021
spec 508 54 521
spec 1022 54 1023
spec 1013 54 1024
spec 1008 395 1025
spec 1003 111 1026
mp 419 1027 527
= 996 0
s 418
= 1030 147
refl 1030
law 1032
subst 1031 418 54 527 1033
addS 54 1
law 1035
subst 1029 1030 395 1034 1036
mp 997 1028 1037
mp 938 995 1038
mp 893 936 1039
mp 848 891 1040
mp 775 846 1041
= 283 772
= 379 767
+ 408 779
= 322 1045
= 267 0
+ 1045 0
= 323 1048
imp 1047 1049
imp 1046 1050
= 342 8
= 308 0
= 343 11
imp 1053 1054
imp 1052 1055
all 1056
= 749 8
+ 749 20
= 1059 11
imp 200 1060
imp 1058 1061
all 1062
all 1063
spec 207 379 259
spec 1064 283 1065
spec 1057 767 1066
spec 1051 772 1067
= 322 0
+ 212 769
+ 391 1070
+ 51 1071
+ 394 1
+ 403 1073
+ 212 1074
+ 408 1075
+ 51 1076
+ 1072 1077
+ 1071 1076
= 1079 766
+ 403 781
+ 392 1081
+ 420 1
+ 409 1083
+ 403 1084
+ 212 1085
+ 1082 1086
= 1087 779
+ 51 1082
+ 51 1086
+ 1089 1090
= 1091 786
imp 1088 1092
imp 940 1093
+ 409 797
+ 393 1095
+ 442 1
+ 425 1097
+ 409 1098
+ 403 1099
+ 1096 1100
= 1101 8
+ 51 1096
+ 51 1100
+ 1103 1104
= 1105 954
imp 1102 1106
imp 940 1107
all 1108
+ 425 814
+ 394 1110
+ 463 1
+ 447 1112
+ 425 1113
+ 409 1114
+ 1111 1115
= 1116 8
+ 51 1111
+ 51 1115
+ 1118 1119
= 1120 230
imp 1117 1121
imp 959 1122
all 1123
all 1124
* 1 483
+ 1126 54
+ 468 1127
+ 447 1128
+ 420 1129
+ 1130 96
= 1131 8
+ 51 1130
+ 1133 492
= 1134 230
imp 1132 1135
imp 959 1136
all 1137
all 1138
all 1139
spec 987 1071 988
spec 1140 1076 1141
spec 1125 1 1142
spec 1109 766 1143
spec 1094 0 1144
mp 940 1145 994
+ 1070 1075
= 1147 765
+ 1081 1085
= 1149 778
+ 55 1081
+ 51 1085
+ 1151 1152
= 1153 851
imp 1150 1154
imp 419 1155
+ 1095 1099
= 1157 8
+ 55 1095
+ 51 1099
+ 1159 1160
= 1161 457
imp 1158 1162
imp 419 1163
all 1164
+ 1110 1114
= 1166 8
+ 55 1110
+ 51 1114
+ 1168 1169
= 1170 230
imp 1167 1171
imp 462 1172
all 1173
all 1174
+ 1129 96
= 1176 8
+ 55 1129
+ 1178 492
= 1179 230
imp 1177 1180
imp 462 1181
all 1182
all 1183
all 1184
spec 508 1070 521
spec 1185 1075 1186
spec 1175 54 1187
spec 1165 765 1188
spec 1156 8 1189
mp 419 1190 527
+ 769 1074
= 1192 764
+ 781 1084
= 1194 777
+ 51 781
+ 51 1084
+ 1196 1197
= 1198 896
imp 1195 1199
imp 940 1200
+ 797 1098
= 1202 8
+ 51 797
+ 51 1098
+ 1204 1205
= 1206 954
imp 1203 1207
imp 940 1208
all 1209
+ 814 1113
= 1211 8
+ 51 814
+ 51 1113
+ 1213 1214
= 1215 230
imp 1212 1216
imp 959 1217
all 1218
all 1219
+ 1128 96
= 1221 8
+ 51 1128
+ 1223 492
= 1224 230
imp 1222 1225
imp 959 1226
all 1227
all 1228
all 1229
spec 987 769 988
spec 1230 1074 1231
spec 1220 1 1232
spec 1210 764 1233
spec 1201 20 1234
mp 940 1235 994
+ 768 1073
= 1237 763
+ 780 1083
= 1239 776
+ 51 1083
+ 944 1241
= 1242 943
imp 1240 1243
imp 940 1244
+ 796 1097
= 1246 8
+ 51 1097
+ 952 1248
= 1249 954
imp 1247 1250
imp 940 1251
all 1252
+ 813 1112
= 1254 8
+ 51 1112
+ 963 1256
= 1257 230
imp 1255 1258
imp 959 1259
all 1260
all 1261
+ 1127 96
= 1263 8
+ 51 1127
+ 1265 492
= 1266 230
imp 1264 1267
imp 959 1268
all 1269
all 1270
all 1271
spec 987 768 988
spec 1272 1073 1273
spec 1262 1 1274
spec 1253 763 1275
spec 1245 96 1276
mp 940 1277 994
+ 55 1
+ 999 1279
= 1280 998
imp 419 1281
imp 624 1282
= 418 8
= 1280 457
imp 1284 1285
imp 624 1286
all 1287
= 1280 230
imp 1284 1289
imp 643 1290
all 1291
all 1292
+ 999 657
= 1294 230
imp 1015 1295
imp 643 1296
all 1297
all 1298
all 1299
spec 673 54 686
spec 1300 1 1301
spec 1293 54 1302
spec 1288 54 1303
spec 1283 111 1304
mp 624 1305 692
mp 419 1306 527
mp 1238 1278 1307
mp 1193 1236 1308
mp 1148 1191 1309
mp 1080 1146 1310
= 111 1077
= 9 1072
+ 408 1082
= 130 1314
+ 1314 0
= 322 1316
imp 743 1317
imp 1315 1318
= 341 8
= 219 0
= 342 11
imp 1321 1322
imp 1320 1323
all 1324
= 748 8
+ 748 20
= 1327 11
imp 200 1328
imp 1326 1329
all 1330
all 1331
spec 207 9 259
spec 1332 111 1333
spec 1325 1072 1334
spec 1319 1077 1335
= 130 0
+ 54 8
+ 54 20
= 1339 0
+ 408 1070
+ 51 1341
+ 403 410
+ 212 1343
+ 391 1344
+ 51 1345
+ 1342 1346
+ 1341 1345
= 1348 1071
+ 212 1081
+ 409 426
+ 403 1351
+ 392 1352
+ 1350 1353
= 1354 1082
+ 51 1350
+ 51 1353
+ 1356 1357
= 1358 1089
imp 1355 1359
imp 940 1360
+ 403 1095
+ 425 448
+ 409 1363
+ 393 1364
+ 1362 1365
= 1366 8
+ 51 1362
+ 51 1365
+ 1368 1369
= 1370 954
imp 1367 1371
imp 940 1372
all 1373
+ 409 1110
+ 447 469
+ 425 1376
+ 394 1377
+ 1375 1378
= 1379 8
+ 51 1375
+ 51 1378
+ 1381 1382
= 1383 230
imp 1380 1384
imp 959 1385
all 1386
all 1387
+ 425 1129
+ 1389 96
= 1390 8
+ 51 1389
+ 1392 492
= 1393 230
imp 1391 1394
imp 959 1395
all 1396
all 1397
all 1398
spec 987 1341 988
spec 1399 1345 1400
spec 1388 1 1401
spec 1374 1071 1402
spec 1361 0 1403
mp 940 1404 994
+ 1070 1344
= 1406 1070
+ 1081 1352
= 1408 1081
+ 51 1081
+ 55 1352
+ 1410 1411
= 1412 1151
imp 1409 1413
imp 624 1414
+ 1095 1364
= 1416 8
+ 51 1095
+ 55 1364
+ 1418 1419
= 1420 457
imp 1417 1421
imp 624 1422
all 1423
+ 1110 1377
= 1425 8
+ 51 1110
+ 55 1377
+ 1427 1428
= 1429 230
imp 1426 1430
imp 643 1431
all 1432
all 1433
+ 51 1129
+ 1435 657
= 1436 230
imp 1177 1437
imp 643 1438
all 1439
all 1440
all 1441
spec 673 1070 686
spec 1442 1344 1443
spec 1434 54 1444
spec 1424 1070 1445
spec 1415 8 1446
mp 624 1447 692
+ 769 1343
= 1449 769
+ 781 1351
= 1451 781
+ 51 1351
+ 1196 1453
= 1454 1196
imp 1452 1455
imp 940 1456
+ 797 1363
= 1458 8
+ 51 1363
+ 1204 1460
= 1461 954
imp 1459 1462
imp 940 1463
all 1464
+ 814 1376
= 1466 8
+ 51 1376
+ 1213 1468
= 1469 230
imp 1467 1470
imp 959 1471
all 1472
all 1473
spec 1230 1343 1231
spec 1474 1 1475
spec 1465 769 1476
spec 1457 20 1477
mp 940 1478 994
+ 768 410
= 1480 768
+ 780 426
= 1482 780
+ 51 426
+ 944 1484
= 1485 944
imp 1483 1486
imp 940 1487
+ 796 448
= 1489 8
+ 51 448
+ 952 1491
= 1492 954
imp 1490 1493
imp 940 1494
all 1495
+ 813 469
= 1497 8
+ 51 469
+ 963 1499
= 1500 230
imp 1498 1501
imp 959 1502
all 1503
all 1504
spec 1272 410 1273
spec 1505 1 1506
spec 1496 768 1507
spec 1488 96 1508
mp 940 1509 994
+ 999 697
= 1511 999
imp 419 1512
imp 940 1513
= 1511 954
imp 1284 1515
imp 940 1516
all 1517
= 1511 230
imp 1284 1519
imp 959 1520
all 1521
all 1522
+ 999 492
= 1524 230
imp 1015 1525
imp 959 1526
all 1527
all 1528
all 1529
spec 987 54 988
spec 1530 1 1531
spec 1523 1 1532
spec 1518 54 1533
spec 1514 111 1534
mp 940 1535 994
mp 419 1536 527
mp 1481 1510 1537
mp 1450 1479 1538
mp 1407 1448 1539
mp 1349 1405 1540
= 8 1346
= 54 1342
+ 408 1350
= 54 1544
+ 1544 0
= 1339 1546
imp 200 1547
imp 1545 1548
= 54 8
= 96 0
= 1014 11
imp 1551 1552
imp 1550 1553
all 1554
= 1339 11
imp 200 1556
imp 1550 1557
all 1558
all 1559
spec 207 54 259
spec 1560 8 1561
spec 1555 1342 1562
spec 1549 1346 1563
= 54 1341
= 54 0
+ 408 0
= 54 1567
imp 1566 1568
spec 217 0 259
spec 216 54 1570
spec 1569 1341 1571
= 54 1070
= 54 213
imp 1566 1574
+ 403 0
= 8 1576
imp 88 1577
all 1578
spec 217 8 259
spec 1579 54 1580
spec 1575 1070 1581
= 54 769
= 54 1576
imp 1566 1584
+ 409 0
= 8 1586
imp 88 1587
all 1588
spec 217 20 259
spec 1589 54 1590
spec 1585 769 1591
= 54 768
= 54 1586
imp 1566 1594
+ 425 0
= 8 1596
imp 88 1597
all 1598
spec 217 96 259
spec 1599 54 1600
spec 1595 768 1601
= 54 54
= 54 1596
imp 1566 1604
+ 447 0
= 8 1606
imp 88 1607
all 1608
spec 217 111 259
spec 1609 54 1610
spec 1605 54 1611
refl 54
law 1613
mp 1603 1612 1614
mp 1593 1602 1615
mp 1583 1592 1616
mp 1573 1582 1617
mp 1565 1572 1618
mp 1543 1564 1619
+ 408 1353
= 0 1621
= 1621 0
+ 1 8
spec 6 8 259
+ 1 1345
+ 1 1353
= 1627 5
= 1353 0
+ 8 1
add0 8
law 1631
+ 8 1344
+ 20 1352
= 1634 28
= 1352 0
add0 1
law 1637
+ 1 1343
+ 1 1351
= 1640 5
= 1351 0
+ 1 410
+ 1 426
= 1644 5
= 426 0
= 426 2
spec 52 111 259
refl 410
law 1649
subst 1647 409 1 1648 1650
subst 1646 939 1 1638 1651
refl 1643
law 1653
subst 1645 410 1 1652 1654
+ 0 426
= 1351 1656
spec 52 96 259
refl 1343
law 1659
subst 1657 403 1 1658 1660
subst 1642 1643 939 1655 1661
subst 1642 939 1 1638 1662
refl 1639
law 1664
subst 1641 1343 1 1663 1665
+ 0 1351
= 1352 1667
spec 52 20 259
refl 1344
law 1670
subst 1668 212 1 1669 1671
subst 1636 1639 939 1666 1672
subst 1636 939 1 1638 1673
refl 1633
law 1675
subst 1635 1344 1 1674 1676
+ 0 1352
= 1353 1678
spec 56 8 259
refl 1345
law 1681
subst 1679 391 8 1680 1682
subst 1629 1633 1630 1677 1683
subst 1629 1630 8 1632 1684
refl 1626
law 1686
subst 1628 1345 8 1685 1687
+ 0 1353
= 1621 1689
spec 52 0 259
refl 1346
law 1692
subst 1690 51 1 1691 1693
subst 1623 1626 1624 1688 1694
subst 1623 1624 8 1625 1695
subst 1622 1346 8 1696 1693
mp 1542 1620 1697
subst 1340 1347 1072 1541 1698
spec 210 8 259
subst 1337 1338 1072 1699 1700
mp 1313 1336 1701
+ 408 1086
= 0 1703
= 1703 0
+ 1 111
spec 6 111 259
+ 1 1076
+ 1 1086
= 1709 5
= 1086 0
+ 1 1075
+ 1 1085
= 1713 5
= 1085 0
+ 1 1074
+ 1 1084
= 1717 5
= 1084 0
+ 1 1073
+ 1 1083
= 1721 5
= 1083 0
+ 111 1
add0 111
law 1725
= 1083 2
spec 56 111 259
refl 1073
law 1729
subst 1727 394 111 1728 1730
subst 1723 1724 111 1726 1731
refl 1720
law 1733
subst 1722 1073 111 1732 1734
+ 0 1083
= 1084 1736
refl 1074
law 1738
subst 1737 403 1 1658 1739
subst 1719 1720 1706 1735 1740
subst 1719 1706 111 1707 1741
refl 1716
law 1743
subst 1718 1074 111 1742 1744
+ 0 1084
= 1085 1746
refl 1075
law 1748
subst 1747 212 1 1669 1749
subst 1715 1716 1706 1745 1750
subst 1715 1706 111 1707 1751
refl 1712
law 1753
subst 1714 1075 111 1752 1754
+ 0 1085
= 1086 1756
spec 52 8 259
refl 1076
law 1759
subst 1757 408 1 1758 1760
subst 1711 1712 1706 1755 1761
subst 1711 1706 111 1707 1762
refl 1708
law 1764
subst 1710 1076 111 1763 1765
+ 0 1086
= 1703 1767
refl 1077
law 1769
subst 1768 51 1 1691 1770
subst 1705 1708 1706 1766 1771
subst 1705 1706 111 1707 1772
subst 1704 1077 111 1773 1770
mp 1312 1702 1774
subst 1069 1078 767 1311 1775
mp 1044 1068 1776
+ 51 771
+ 408 1344
+ 55 1779
+ 1778 1780
+ 771 1779
= 1782 771
+ 212 1352
+ 783 1784
= 1785 783
+ 51 783
+ 55 1784
+ 1787 1788
= 1789 787
imp 1786 1790
imp 624 1791
+ 403 1364
+ 799 1793
= 1794 8
+ 51 799
+ 55 1793
+ 1796 1797
= 1798 457
imp 1795 1799
imp 624 1800
all 1801
+ 409 1377
+ 816 1803
= 1804 8
+ 51 816
+ 55 1803
+ 1806 1807
= 1808 230
imp 1805 1809
imp 643 1810
all 1811
all 1812
+ 442 1128
+ 425 1814
+ 1815 96
= 1816 8
+ 51 1815
+ 1818 657
= 1819 230
imp 1817 1820
imp 643 1821
all 1822
all 1823
all 1824
spec 673 771 686
spec 1825 1779 1826
spec 1813 54 1827
spec 1802 771 1828
spec 1792 0 1829
mp 624 1830 692
+ 770 1344
= 1832 770
+ 782 1352
= 1834 782
+ 51 1352
+ 852 1836
= 1837 852
imp 1835 1838
imp 940 1839
+ 798 1364
= 1841 8
+ 51 1364
+ 860 1843
= 1844 954
imp 1842 1845
imp 940 1846
all 1847
+ 815 1377
= 1849 8
+ 51 1377
+ 869 1851
= 1852 230
imp 1850 1853
imp 959 1854
all 1855
all 1856
+ 1814 96
= 1858 8
+ 51 1814
+ 1860 492
= 1861 230
imp 1859 1862
imp 959 1863
all 1864
all 1865
all 1866
spec 987 770 988
spec 1867 1344 1868
spec 1857 1 1869
spec 1848 770 1870
spec 1840 8 1871
mp 940 1872 994
+ 897 1453
= 1874 897
imp 1452 1875
imp 419 1876
+ 905 1460
= 1878 457
imp 1459 1879
imp 419 1880
all 1881
+ 914 1468
= 1883 230
imp 1467 1884
imp 462 1885
all 1886
all 1887
+ 55 1128
+ 1889 492
= 1890 230
imp 1222 1891
imp 462 1892
all 1893
all 1894
all 1895
spec 508 769 521
spec 1896 1343 1897
spec 1888 54 1898
spec 1882 769 1899
spec 1877 20 1900
mp 419 1901 527
mp 1450 1902 1538
mp 1833 1873 1903
mp 1783 1831 1904
= 0 1780
= 282 1778
+ 408 783
= 266 1908
+ 1908 0
= 267 1910
imp 88 1911
imp 1909 1912
= 260 8
= 308 11
imp 200 1915
imp 1914 1916
all 1917
= 334 8
+ 334 20
= 1920 11
imp 200 1921
imp 1919 1922
all 1923
all 1924
spec 207 282 259
spec 1925 0 1926
spec 1918 1778 1927
spec 1913 1780 1928
= 266 0
+ 392 1343
+ 408 1931
+ 51 1932
+ 1933 1342
+ 1932 1341
= 1935 771
+ 393 1351
+ 212 1937
+ 1938 1350
= 1939 783
+ 51 1938
+ 1941 1356
= 1942 1787
imp 1940 1943
imp 940 1944
+ 394 1363
+ 403 1946
+ 1947 1362
= 1948 8
+ 51 1947
+ 1950 1368
= 1951 954
imp 1949 1952
imp 940 1953
all 1954
+ 420 1376
+ 409 1956
+ 1957 1375
= 1958 8
+ 51 1957
+ 1960 1381
= 1961 230
imp 1959 1962
imp 959 1963
all 1964
all 1965
+ 1126 1
+ 468 1967
+ 442 1968
+ 425 1969
+ 1970 96
= 1971 8
+ 51 1970
+ 1973 492
= 1974 230
imp 1972 1975
imp 959 1976
all 1977
all 1978
all 1979
spec 987 1932 988
spec 1980 1341 1981
spec 1966 1 1982
spec 1955 771 1983
spec 1945 0 1984
mp 940 1985 994
+ 1931 1070
= 1987 770
+ 1937 1081
= 1989 782
+ 51 1937
+ 1991 1410
= 1992 852
imp 1990 1993
imp 940 1994
+ 1946 1095
= 1996 8
+ 51 1946
+ 1998 1418
= 1999 954
imp 1997 2000
imp 940 2001
all 2002
+ 1956 1110
= 2004 8
+ 51 1956
+ 2006 1427
= 2007 230
imp 2005 2008
imp 959 2009
all 2010
all 2011
+ 1969 96
= 2013 8
+ 51 1969
+ 2015 492
= 2016 230
imp 2014 2017
imp 959 2018
all 2019
all 2020
all 2021
spec 987 1931 988
spec 2022 1070 2023
spec 2012 1 2024
spec 2003 770 2025
spec 1995 8 2026
mp 940 2027 994
+ 1343 769
= 2029 769
+ 1351 781
= 2031 781
+ 55 1351
+ 2033 1196
= 2034 897
imp 2032 2035
imp 419 2036
+ 1363 797
= 2038 8
+ 55 1363
+ 2040 1204
= 2041 457
imp 2039 2042
imp 419 2043
all 2044
+ 1376 814
= 2046 8
+ 55 1376
+ 2048 1213
= 2049 230
imp 2047 2050
imp 462 2051
all 2052
all 2053
+ 1968 96
= 2055 8
+ 55 1968
+ 2057 492
= 2058 230
imp 2056 2059
imp 462 2060
all 2061
all 2062
all 2063
spec 508 1343 521
spec 2064 769 2065
spec 2054 54 2066
spec 2045 769 2067
spec 2037 20 2068
mp 419 2069 527
+ 410 768
= 2071 768
+ 426 780
= 2073 780
+ 1484 944
= 2075 944
imp 2074 2076
imp 940 2077
+ 448 796
= 2079 8
+ 1491 952
= 2081 954
imp 2080 2082
imp 940 2083
all 2084
+ 469 813
= 2086 8
+ 1499 963
= 2088 230
imp 2087 2089
imp 959 2090
all 2091
all 2092
+ 1967 96
= 2094 8
+ 51 1967
+ 2096 492
= 2097 230
imp 2095 2098
imp 959 2099
all 2100
all 2101
all 2102
spec 987 410 988
spec 2103 768 2104
spec 2093 1 2105
spec 2085 768 2106
spec 2078 96 2107
mp 940 2108 994
+ 697 999
= 2110 999
imp 624 2111
imp 940 2112
= 623 8
= 2110 954
imp 2114 2115
imp 940 2116
all 2117
= 2110 230
imp 2114 2119
imp 959 2120
all 2121
all 2122
+ 1 96
= 2124 8
+ 697 492
= 2126 230
imp 2125 2127
imp 959 2128
all 2129
all 2130
all 2131
spec 987 1 988
spec 2132 54 2133
spec 2123 1 2134
spec 2118 54 2135
spec 2113 111 2136
mp 940 2137 994
mp 624 2138 692
mp 2072 2109 2139
mp 2030 2070 2140
mp 1988 2028 2141
mp 1936 1986 2142
= 20 1933
+ 408 1938
= 96 2145
+ 2145 0
= 266 2147
imp 1566 2148
imp 2146 2149
= 111 8
= 260 11
imp 1566 2152
imp 2151 2153
all 2154
= 220 8
+ 220 20
= 2157 11
imp 200 2158
imp 2156 2159
all 2160
all 2161
spec 207 20 259
spec 2162 54 2163
spec 2155 1933 2164
spec 2150 1342 2165
= 0 2145
= 2145 0
+ 1 20
spec 6 20 259
+ 1 1932
+ 1 1938
= 2172 5
= 1938 0
+ 1 1931
+ 1 1937
= 2176 5
= 1937 0
+ 20 1
add0 20
law 2180
+ 20 1343
+ 96 1351
= 2183 97
refl 2182
law 2185
subst 2184 1343 1 1663 2186
= 1937 1667
spec 56 20 259
refl 1931
law 2190
subst 2188 392 20 2189 2191
subst 2178 2182 2179 2187 2192
subst 2178 2179 20 2181 2193
refl 2175
law 2195
subst 2177 1931 20 2194 2196
+ 0 1937
= 1938 2198
refl 1932
law 2200
subst 2199 408 1 1758 2201
subst 2174 2175 2169 2197 2202
subst 2174 2169 20 2170 2203
refl 2171
law 2205
subst 2173 1932 20 2204 2206
+ 0 1938
= 2145 2208
refl 1933
law 2210
subst 2209 51 1 1691 2211
subst 2168 2171 2169 2207 2212
subst 2168 2169 20 2170 2213
subst 2167 1933 20 2214 2211
mp 2144 2166 2215
mp 1543 2216 1619
subst 1930 1934 1778 2143 2217
mp 1907 1929 2218
+ 391 1784
= 0 2220
= 2220 0
add0 0
law 2223
+ 0 1779
+ 8 1784
= 2226 11
= 1784 0
+ 1 1344
+ 1 1352
= 2230 5
refl 2229
law 2232
subst 2231 1344 1 1674 2233
= 1784 1678
refl 1779
law 2236
subst 2235 408 1 1758 2237
subst 2228 2229 939 2234 2238
subst 2228 939 1 1638 2239
refl 2225
law 2241
subst 2227 1779 1 2240 2242
+ 0 1784
= 2220 2244
spec 56 0 259
refl 1780
law 2247
subst 2245 55 0 2246 2248
subst 2222 2225 2 2243 2249
subst 2222 2 0 2224 2250
subst 2221 1780 0 2251 2248
mp 1906 2219 2252
subst 1047 1781 772 1905 2253
mp 1043 1777 2254
subst 762 773 407 1042 2255
mp 734 761 2256
+ 408 429
= 0 2258
= 2258 0
spec 6 96 259
+ 1 413
+ 1 429
= 2263 5
= 429 0
+ 1 412
+ 1 428
= 2267 5
= 428 0
+ 1 411
+ 1 427
= 2271 5
= 427 0
+ 96 1
add0 96
law 2275
+ 96 410
+ 111 426
= 2278 112
refl 2277
law 2280
subst 2279 410 1 1652 2281
= 427 1656
spec 56 96 259
refl 411
law 2285
subst 2283 393 96 2284 2286
subst 2273 2277 2274 2282 2287
subst 2273 2274 96 2276 2288
refl 2270
law 2290
subst 2272 411 96 2289 2291
+ 0 427
= 428 2293
refl 412
law 2295
subst 2294 212 1 1669 2296
subst 2269 2270 2124 2292 2297
subst 2269 2124 96 2261 2298
refl 2266
law 2300
subst 2268 412 96 2299 2301
+ 0 428
= 429 2303
refl 413
law 2305
subst 2304 408 1 1758 2306
subst 2265 2266 2124 2302 2307
subst 2265 2124 96 2261 2308
refl 2262
law 2310
subst 2264 413 96 2309 2311
+ 0 429
= 2258 2313
refl 414
law 2315
subst 2314 51 1 1691 2316
subst 2260 2262 2124 2312 2317
subst 2260 2124 96 2261 2318
subst 2259 414 96 2319 2316
mp 733 2257 2320
subst 402 415 400 732 2321
refl 381
law 2323
subst 401 381 400 2322 2324
+ 51 1779
+ 400 2326
+ 399 1779
= 2328 399
+ 433 1784
= 2330 433
+ 51 1784
+ 438 2332
= 2333 438
imp 2331 2334
imp 419 2335
+ 420 443
+ 394 2337
+ 393 2338
+ 2339 1793
= 2340 8
+ 55 2339
+ 51 1793
+ 2342 2343
= 2344 457
imp 2341 2345
imp 419 2346
all 2347
+ 442 464
+ 420 2349
+ 394 2350
+ 2351 1803
= 2352 8
+ 55 2351
+ 51 1803
+ 2354 2355
= 2356 230
imp 2353 2357
imp 462 2358
all 2359
all 2360
+ 463 485
+ 442 2362
+ 420 2363
+ 2364 96
= 2365 8
+ 55 2364
+ 2367 492
= 2368 230
imp 2366 2369
imp 462 2370
all 2371
all 2372
all 2373
spec 508 399 521
spec 2374 1779 2375
spec 2361 54 2376
spec 2348 399 2377
spec 2336 0 2378
mp 419 2379 527
+ 398 1344
= 2381 398
+ 432 1352
= 2383 432
+ 536 1836
= 2385 536
imp 2384 2386
imp 419 2387
+ 2338 1364
= 2389 8
+ 55 2338
+ 2391 1843
= 2392 457
imp 2390 2393
imp 419 2394
all 2395
+ 2350 1377
= 2397 8
+ 55 2350
+ 2399 1851
= 2400 230
imp 2398 2401
imp 462 2402
all 2403
all 2404
+ 2363 96
= 2406 8
+ 55 2363
+ 2408 492
= 2409 230
imp 2407 2410
imp 462 2411
all 2412
all 2413
all 2414
spec 508 398 521
spec 2415 1344 2416
spec 2405 54 2417
spec 2396 398 2418
spec 2388 8 2419
mp 419 2420 527
+ 397 1343
= 2422 397
+ 431 1351
= 2424 431
+ 582 1453
= 2426 582
imp 2425 2427
imp 419 2428
+ 2337 1363
= 2430 8
+ 55 2337
+ 2432 1460
= 2433 457
imp 2431 2434
imp 419 2435
all 2436
+ 2349 1376
= 2438 8
+ 55 2349
+ 2440 1468
= 2441 230
imp 2439 2442
imp 462 2443
all 2444
all 2445
+ 2362 96
= 2447 8
+ 55 2362
+ 2449 492
= 2450 230
imp 2448 2451
imp 462 2452
all 2453
all 2454
all 2455
spec 508 397 521
spec 2456 1343 2457
spec 2446 54 2458
spec 2437 397 2459
spec 2429 20 2460
mp 419 2461 527
+ 630 1484
= 2463 630
imp 626 2464
imp 419 2465
+ 55 443
+ 2467 1491
= 2468 457
imp 635 2469
imp 419 2470
all 2471
+ 55 464
+ 2473 1499
= 2474 230
imp 645 2475
imp 462 2476
all 2477
all 2478
+ 55 485
+ 2480 492
= 2481 230
imp 655 2482
imp 462 2483
all 2484
all 2485
all 2486
spec 508 396 521
spec 2487 410 2488
spec 2479 54 2489
spec 2472 396 2490
spec 2466 96 2491
mp 419 2492 527
mp 622 2493 728
mp 2423 2462 2494
mp 2382 2421 2495
mp 2329 2380 2496
= 1 2326
= 382 400
+ 391 433
= 312 2500
= 1 0
+ 2500 0
= 389 2503
imp 2502 2504
imp 2501 2505
= 339 8
+ 339 1
= 2508 11
imp 2502 2509
imp 2507 2510
all 2511
= 366 8
+ 366 20
= 2514 11
imp 200 2515
imp 2513 2516
all 2517
all 2518
spec 207 382 259
spec 2519 1 2520
spec 2512 400 2521
spec 2506 2326 2522
= 312 0
+ 54 320
+ 54 311
= 2526 0
+ 393 763
+ 392 2528
+ 391 2529
+ 55 2530
+ 1342 2531
+ 1341 2530
= 2533 399
+ 394 776
+ 393 2535
+ 392 2536
+ 1350 2537
= 2538 433
+ 55 2537
+ 1356 2540
= 2541 438
imp 2539 2542
imp 624 2543
+ 420 792
+ 394 2545
+ 393 2546
+ 1362 2547
= 2548 8
+ 55 2547
+ 1368 2550
= 2551 457
imp 2549 2552
imp 624 2553
all 2554
+ 442 809
+ 420 2556
+ 394 2557
+ 1375 2558
= 2559 8
+ 55 2558
+ 1381 2561
= 2562 230
imp 2560 2563
imp 643 2564
all 2565
all 2566
+ 1392 657
= 2568 230
imp 1391 2569
imp 643 2570
all 2571
all 2572
all 2573
spec 673 1341 686
spec 2574 2530 2575
spec 2567 54 2576
spec 2555 399 2577
spec 2544 0 2578
mp 624 2579 692
+ 1070 2529
= 2581 398
+ 1081 2536
= 2583 432
+ 55 2536
+ 1410 2585
= 2586 536
imp 2584 2587
imp 624 2588
+ 1095 2546
= 2590 8
+ 55 2546
+ 1418 2592
= 2593 457
imp 2591 2594
imp 624 2595
all 2596
+ 1110 2557
= 2598 8
+ 55 2557
+ 1427 2600
= 2601 230
imp 2599 2602
imp 643 2603
all 2604
all 2605
spec 1442 2529 1443
spec 2606 54 2607
spec 2597 398 2608
spec 2589 8 2609
mp 624 2610 692
+ 769 2528
= 2612 397
+ 781 2535
= 2614 431
+ 55 2535
+ 1196 2616
= 2617 582
imp 2615 2618
imp 624 2619
+ 797 2545
= 2621 8
+ 55 2545
+ 1204 2623
= 2624 457
imp 2622 2625
imp 624 2626
all 2627
+ 814 2556
= 2629 8
+ 55 2556
+ 1213 2631
= 2632 230
imp 2630 2633
imp 643 2634
all 2635
all 2636
+ 1223 657
= 2638 230
imp 1222 2639
imp 643 2640
all 2641
all 2642
all 2643
spec 673 769 686
spec 2644 2528 2645
spec 2637 54 2646
spec 2628 397 2647
spec 2620 20 2648
mp 624 2649 692
+ 768 763
= 2651 396
+ 780 776
= 2653 421
+ 55 776
+ 944 2655
= 2656 630
imp 2654 2657
imp 624 2658
+ 796 792
= 2660 8
+ 55 792
+ 952 2662
= 2663 457
imp 2661 2664
imp 624 2665
all 2666
+ 813 809
= 2668 8
+ 55 809
+ 963 2670
= 2671 230
imp 2669 2672
imp 643 2673
all 2674
all 2675
+ 1265 657
= 2677 230
imp 1264 2678
imp 643 2679
all 2680
all 2681
all 2682
spec 673 768 686
spec 2683 763 2684
spec 2676 54 2685
spec 2667 396 2686
spec 2659 96 2687
mp 624 2688 692
+ 999 998
= 2690 696
imp 997 2691
imp 624 2692
= 2690 457
imp 1004 2694
imp 624 2695
all 2696
= 2690 230
imp 1004 2698
imp 643 2699
all 2700
all 2701
spec 1300 54 1301
spec 2702 54 2703
spec 2697 395 2704
spec 2693 111 2705
mp 624 2706 692
mp 997 2707 1037
mp 2652 2689 2708
mp 2613 2650 2709
mp 2582 2611 2710
mp 2534 2580 2711
= 320 2531
= 311 0
= 2526 1546
imp 2714 2715
imp 1545 2716
= 338 0
+ 54 338
= 2719 11
imp 2718 2720
imp 1550 2721
all 2722
spec 1560 320 1561
spec 2723 1342 2724
spec 2717 2531 2725
mp 1543 2726 1619
+ 51 2530
+ 2728 1780
+ 2530 1779
= 2730 2530
+ 2537 1784
= 2732 2537
+ 51 2537
+ 2734 1788
= 2735 2540
imp 2733 2736
imp 624 2737
+ 2547 1793
= 2739 8
+ 51 2547
+ 2741 1797
= 2742 457
imp 2740 2743
imp 624 2744
all 2745
+ 2558 1803
= 2747 8
+ 51 2558
+ 2749 1807
= 2750 230
imp 2748 2751
imp 643 2752
all 2753
all 2754
+ 463 827
+ 442 2756
+ 420 2757
+ 2758 96
= 2759 8
+ 51 2758
+ 2761 657
= 2762 230
imp 2760 2763
imp 643 2764
all 2765
all 2766
all 2767
spec 673 2530 686
spec 2768 1779 2769
spec 2755 54 2770
spec 2746 2530 2771
spec 2738 0 2772
mp 624 2773 692
+ 2529 1344
= 2775 2529
+ 2536 1352
= 2777 2536
+ 2585 1836
= 2779 2585
imp 2778 2780
imp 419 2781
+ 2546 1364
= 2783 8
+ 2592 1843
= 2785 457
imp 2784 2786
imp 419 2787
all 2788
+ 2557 1377
= 2790 8
+ 2600 1851
= 2792 230
imp 2791 2793
imp 462 2794
all 2795
all 2796
+ 2757 96
= 2798 8
+ 55 2757
+ 2800 492
= 2801 230
imp 2799 2802
imp 462 2803
all 2804
all 2805
all 2806
spec 508 2529 521
spec 2807 1344 2808
spec 2797 54 2809
spec 2789 2529 2810
spec 2782 8 2811
mp 419 2812 527
+ 2528 1343
= 2814 2528
+ 2535 1351
= 2816 2535
+ 2616 1453
= 2818 2616
imp 2817 2819
imp 419 2820
+ 2545 1363
= 2822 8
+ 2623 1460
= 2824 457
imp 2823 2825
imp 419 2826
all 2827
+ 2556 1376
= 2829 8
+ 2631 1468
= 2831 230
imp 2830 2832
imp 462 2833
all 2834
all 2835
+ 2756 96
= 2837 8
+ 55 2756
+ 2839 492
= 2840 230
imp 2838 2841
imp 462 2842
all 2843
all 2844
all 2845
spec 508 2528 521
spec 2846 1343 2847
spec 2836 54 2848
spec 2828 2528 2849
spec 2821 20 2850
mp 419 2851 527
+ 763 410
= 2853 763
+ 776 426
= 2855 776
+ 2655 1484
= 2857 2655
imp 2856 2858
imp 419 2859
+ 792 448
= 2861 8
+ 2662 1491
= 2863 457
imp 2862 2864
imp 419 2865
all 2866
+ 809 469
= 2868 8
+ 2670 1499
= 2870 230
imp 2869 2871
imp 462 2872
all 2873
all 2874
+ 55 827
+ 2876 492
= 2877 230
imp 971 2878
imp 462 2879
all 2880
all 2881
all 2882
spec 508 763 521
spec 2883 410 2884
spec 2875 54 2885
spec 2867 763 2886
spec 2860 96 2887
mp 419 2888 527
+ 998 697
= 2890 998
imp 419 2891
imp 419 2892
= 2890 457
imp 1284 2894
imp 419 2895
all 2896
= 2890 230
imp 1284 2898
imp 462 2899
all 2900
all 2901
spec 1022 1 1023
spec 2902 54 2903
spec 2897 54 2904
spec 2893 111 2905
mp 419 2906 527
mp 419 2907 527
mp 2854 2889 2908
mp 2815 2852 2909
mp 2776 2813 2910
mp 2731 2774 2911
= 319 2728
+ 408 2537
= 310 2914
+ 2914 0
= 311 2916
imp 88 2917
imp 2915 2918
= 337 8
= 338 11
imp 200 2921
imp 2920 2922
all 2923
= 364 8
+ 364 20
= 2926 11
imp 200 2927
imp 2925 2928
all 2929
all 2930
spec 207 319 259
spec 2931 0 2932
spec 2924 2728 2933
spec 2919 1780 2934
= 310 0
+ 393 768
+ 392 2937
+ 391 2938
+ 51 2939
+ 2940 1077
+ 2939 1076
= 2942 2530
+ 394 780
+ 393 2944
+ 392 2945
+ 2946 1086
= 2947 2537
+ 51 2946
+ 2949 1090
= 2950 2734
imp 2948 2951
imp 940 2952
+ 420 796
+ 394 2954
+ 393 2955
+ 2956 1100
= 2957 8
+ 51 2956
+ 2959 1104
= 2960 954
imp 2958 2961
imp 940 2962
all 2963
+ 442 813
+ 420 2965
+ 394 2966
+ 2967 1115
= 2968 8
+ 51 2967
+ 2970 1119
= 2971 230
imp 2969 2972
imp 959 2973
all 2974
all 2975
+ 463 1127
+ 442 2977
+ 420 2978
+ 2979 96
= 2980 8
+ 51 2979
+ 2982 492
= 2983 230
imp 2981 2984
imp 959 2985
all 2986
all 2987
all 2988
spec 987 2939 988
spec 2989 1076 2990
spec 2976 1 2991
spec 2964 2530 2992
spec 2953 0 2993
mp 940 2994 994
+ 2938 1075
= 2996 2529
+ 2945 1085
= 2998 2536
+ 55 2945
+ 3000 1152
= 3001 2585
imp 2999 3002
imp 419 3003
+ 2955 1099
= 3005 8
+ 55 2955
+ 3007 1160
= 3008 457
imp 3006 3009
imp 419 3010
all 3011
+ 2966 1114
= 3013 8
+ 55 2966
+ 3015 1169
= 3016 230
imp 3014 3017
imp 462 3018
all 3019
all 3020
+ 2978 96
= 3022 8
+ 55 2978
+ 3024 492
= 3025 230
imp 3023 3026
imp 462 3027
all 3028
all 3029
all 3030
spec 508 2938 521
spec 3031 1075 3032
spec 3021 54 3033
spec 3012 2529 3034
spec 3004 8 3035
mp 419 3036 527
+ 2937 1074
= 3038 2528
+ 2944 1084
= 3040 2535
+ 55 2944
+ 3042 1197
= 3043 2616
imp 3041 3044
imp 419 3045
+ 2954 1098
= 3047 8
+ 55 2954
+ 3049 1205
= 3050 457
imp 3048 3051
imp 419 3052
all 3053
+ 2965 1113
= 3055 8
+ 55 2965
+ 3057 1214
= 3058 230
imp 3056 3059
imp 462 3060
all 3061
all 3062
+ 2977 96
= 3064 8
+ 55 2977
+ 3066 492
= 3067 230
imp 3065 3068
imp 462 3069
all 3070
all 3071
all 3072
spec 508 2937 521
spec 3073 1074 3074
spec 3063 54 3075
spec 3054 2528 3076
spec 3046 20 3077
mp 419 3078 527
+ 55 780
+ 3080 1241
= 3081 2655
imp 1240 3082
imp 419 3083
+ 55 796
+ 3085 1248
= 3086 457
imp 1247 3087
imp 419 3088
all 3089
+ 55 813
+ 3091 1256
= 3092 230
imp 1255 3093
imp 462 3094
all 3095
all 3096
+ 55 1127
+ 3098 492
= 3099 230
imp 1264 3100
imp 462 3101
all 3102
all 3103
all 3104
spec 508 768 521
spec 3105 1073 3106
spec 3097 54 3107
spec 3090 763 3108
spec 3084 96 3109
mp 419 3110 527
mp 1238 3111 1307
mp 3039 3079 3112
mp 2997 3037 3113
mp 2943 2995 3114
= 318 2940
+ 408 2946
= 309 3117
+ 3117 0
= 310 3119
imp 743 3120
imp 3118 3121
= 336 8
= 337 11
imp 1321 3124
imp 3123 3125
all 3126
= 362 8
+ 362 20
= 3129 11
imp 200 3130
imp 3128 3131
all 3132
all 3133
spec 207 318 259
spec 3134 111 3135
spec 3127 2940 3136
spec 3122 1077 3137
= 309 0
+ 212 2937
+ 391 3140
+ 51 3141
+ 1933 3142
+ 1932 3141
= 3144 2939
+ 403 2944
+ 392 3146
+ 1938 3147
= 3148 2946
+ 51 3147
+ 1941 3150
= 3151 2949
imp 3149 3152
imp 940 3153
+ 409 2954
+ 393 3155
+ 1947 3156
= 3157 8
+ 51 3156
+ 1950 3159
= 3160 954
imp 3158 3161
imp 940 3162
all 3163
+ 425 2965
+ 394 3165
+ 1957 3166
= 3167 8
+ 51 3166
+ 1960 3169
= 3170 230
imp 3168 3171
imp 959 3172
all 3173
all 3174
spec 1980 3141 1981
spec 3175 1 3176
spec 3164 2939 3177
spec 3154 0 3178
mp 940 3179 994
+ 1931 3140
= 3181 2938
+ 1937 3146
= 3183 2945
+ 55 3146
+ 1991 3185
= 3186 3000
imp 3184 3187
imp 624 3188
+ 1946 3155
= 3190 8
+ 55 3155
+ 1998 3192
= 3193 457
imp 3191 3194
imp 624 3195
all 3196
+ 1956 3165
= 3198 8
+ 55 3165
+ 2006 3200
= 3201 230
imp 3199 3202
imp 643 3203
all 3204
all 3205
+ 2015 657
= 3207 230
imp 2014 3208
imp 643 3209
all 3210
all 3211
all 3212
spec 673 1931 686
spec 3213 3140 3214
spec 3206 54 3215
spec 3197 2938 3216
spec 3189 8 3217
mp 624 3218 692
+ 1343 2937
= 3220 2937
+ 1351 2944
= 3222 2944
+ 51 2944
+ 2033 3224
= 3225 3042
imp 3223 3226
imp 419 3227
+ 1363 2954
= 3229 8
+ 51 2954
+ 2040 3231
= 3232 457
imp 3230 3233
imp 419 3234
all 3235
+ 1376 2965
= 3237 8
+ 51 2965
+ 2048 3239
= 3240 230
imp 3238 3241
imp 462 3242
all 3243
all 3244
spec 2064 2937 2065
spec 3245 54 3246
spec 3236 2937 3247
spec 3228 20 3248
mp 419 3249 527
+ 1484 3080
= 3251 3080
imp 2074 3252
imp 624 3253
+ 1491 3085
= 3255 457
imp 2080 3256
imp 624 3257
all 3258
+ 1499 3091
= 3260 230
imp 2087 3261
imp 643 3262
all 3263
all 3264
+ 2096 657
= 3266 230
imp 2095 3267
imp 643 3268
all 3269
all 3270
all 3271
spec 673 410 686
spec 3272 768 3273
spec 3265 54 3274
spec 3259 768 3275
spec 3254 96 3276
mp 624 3277 692
mp 2072 3278 2139
mp 3221 3250 3279
mp 3182 3219 3280
mp 3145 3180 3281
= 267 3142
= 309 2147
imp 1053 3284
imp 2146 3285
= 335 0
= 336 11
imp 3287 3288
imp 2151 3289
all 3290
spec 2162 267 2163
spec 3291 1933 3292
spec 3286 3142 3293
mp 2144 3294 2215
+ 408 3140
+ 51 3296
+ 3297 1346
+ 3296 1345
= 3299 3141
+ 212 3146
+ 3301 1353
= 3302 3147
+ 51 3301
+ 3304 1357
= 3305 3150
imp 3303 3306
imp 940 3307
+ 403 3155
+ 3309 1365
= 3310 8
+ 51 3309
+ 3312 1369
= 3313 954
imp 3311 3314
imp 940 3315
all 3316
+ 409 3165
+ 3318 1378
= 3319 8
+ 51 3318
+ 3321 1382
= 3322 230
imp 3320 3323
imp 959 3324
all 3325
all 3326
+ 447 2977
+ 425 3328
+ 3329 96
= 3330 8
+ 51 3329
+ 3332 492
= 3333 230
imp 3331 3334
imp 959 3335
all 3336
all 3337
all 3338
spec 987 3296 988
spec 3339 1345 3340
spec 3327 1 3341
spec 3317 3141 3342
spec 3308 0 3343
mp 940 3344 994
+ 3140 1344
= 3346 3140
+ 3146 1352
= 3348 3146
+ 51 3146
+ 3350 1411
= 3351 3185
imp 3349 3352
imp 624 3353
+ 3155 1364
= 3355 8
+ 51 3155
+ 3357 1419
= 3358 457
imp 3356 3359
imp 624 3360
all 3361
+ 3165 1377
= 3363 8
+ 51 3165
+ 3365 1428
= 3366 230
imp 3364 3367
imp 643 3368
all 3369
all 3370
+ 3328 96
= 3372 8
+ 51 3328
+ 3374 657
= 3375 230
imp 3373 3376
imp 643 3377
all 3378
all 3379
all 3380
spec 673 3140 686
spec 3381 1344 3382
spec 3371 54 3383
spec 3362 3140 3384
spec 3354 8 3385
mp 624 3386 692
+ 2937 1343
= 3388 2937
+ 2944 1351
= 3390 2944
+ 3224 1453
= 3392 3224
imp 3391 3393
imp 940 3394
+ 2954 1363
= 3396 8
+ 3231 1460
= 3398 954
imp 3397 3399
imp 940 3400
all 3401
+ 2965 1376
= 3403 8
+ 3239 1468
= 3405 230
imp 3404 3406
imp 959 3407
all 3408
all 3409
+ 51 2977
+ 3411 492
= 3412 230
imp 3065 3413
imp 959 3414
all 3415
all 3416
all 3417
spec 987 2937 988
spec 3418 1343 3419
spec 3410 1 3420
spec 3402 2937 3421
spec 3395 20 3422
mp 940 3423 994
+ 3080 1484
= 3425 3080
imp 1483 3426
imp 419 3427
+ 3085 1491
= 3429 457
imp 1490 3430
imp 419 3431
all 3432
+ 3091 1499
= 3434 230
imp 1498 3435
imp 462 3436
all 3437
all 3438
spec 3105 410 3106
spec 3439 54 3440
spec 3433 768 3441
spec 3428 96 3442
mp 419 3443 527
mp 1481 3444 1537
mp 3389 3424 3445
mp 3347 3387 3446
mp 3300 3345 3447
= 266 3297
+ 408 3301
= 260 3450
+ 3450 0
= 308 3452
imp 200 3453
imp 3451 3454
= 335 11
imp 1551 3456
imp 1919 3457
all 3458
= 360 8
+ 360 20
= 3461 11
imp 200 3462
imp 3460 3463
all 3464
all 3465
spec 207 266 259
spec 3466 8 3467
spec 3459 3297 3468
spec 3455 1346 3469
= 260 0
+ 414 1342
+ 413 1341
= 3473 3296
+ 429 1350
= 3475 3301
+ 436 1356
= 3477 3304
imp 3476 3478
imp 940 3479
+ 451 1362
= 3481 8
+ 455 1368
= 3483 954
imp 3482 3484
imp 940 3485
all 3486
+ 472 1375
= 3488 8
+ 476 1381
= 3490 230
imp 3489 3491
imp 959 3492
all 3493
all 3494
+ 463 1967
+ 447 3496
+ 425 3497
+ 3498 96
= 3499 8
+ 51 3498
+ 3501 492
= 3502 230
imp 3500 3503
imp 959 3504
all 3505
all 3506
all 3507
spec 987 413 988
spec 3508 1341 3509
spec 3495 1 3510
spec 3487 3296 3511
spec 3480 0 3512
mp 940 3513 994
+ 412 1070
= 3515 3140
+ 428 1081
= 3517 3146
+ 534 1410
= 3519 3350
imp 3518 3520
imp 940 3521
+ 450 1095
= 3523 8
+ 543 1418
= 3525 954
imp 3524 3526
imp 940 3527
all 3528
+ 471 1110
= 3530 8
+ 552 1427
= 3532 230
imp 3531 3533
imp 959 3534
all 3535
all 3536
+ 3497 96
= 3538 8
+ 51 3497
+ 3540 492
= 3541 230
imp 3539 3542
imp 959 3543
all 3544
all 3545
all 3546
spec 987 412 988
spec 3547 1070 3548
spec 3537 1 3549
spec 3529 3140 3550
spec 3522 8 3551
mp 940 3552 994
+ 411 769
= 3554 2937
+ 427 781
= 3556 2944
+ 580 1196
= 3558 3224
imp 3557 3559
imp 940 3560
+ 449 797
= 3562 8
+ 589 1204
= 3564 954
imp 3563 3565
imp 940 3566
all 3567
+ 470 814
= 3569 8
+ 598 1213
= 3571 230
imp 3570 3572
imp 959 3573
all 3574
all 3575
+ 3496 96
= 3577 8
+ 51 3496
+ 3579 492
= 3580 230
imp 3578 3581
imp 959 3582
all 3583
all 3584
all 3585
spec 987 411 988
spec 3586 769 3587
spec 3576 1 3588
spec 3568 2937 3589
spec 3561 20 3590
mp 940 3591 994
+ 628 944
= 3593 3080
imp 2074 3594
imp 419 3595
+ 637 952
= 3597 457
imp 2080 3598
imp 419 3599
all 3600
+ 647 963
= 3602 230
imp 2087 3603
imp 462 3604
all 3605
all 3606
+ 55 1967
+ 3608 492
= 3609 230
imp 2095 3610
imp 462 3611
all 3612
all 3613
all 3614
spec 508 410 521
spec 3615 768 3616
spec 3607 54 3617
spec 3601 768 3618
spec 3596 96 3619
mp 419 3620 527
mp 2072 3621 2139
mp 3555 3592 3622
mp 3516 3553 3623
mp 3474 3514 3624
= 111 2258
+ 2258 0
= 260 3627
imp 1566 3628
imp 3626 3629
= 334 11
imp 1566 3631
imp 2156 3632
all 3633
= 219 8
+ 219 20
= 3636 11
imp 200 3637
imp 3635 3638
all 3639
all 3640
spec 207 96 259
spec 3641 54 3642
spec 3634 414 3643
spec 3630 1342 3644
mp 733 3645 2320
mp 1543 3646 1619
subst 3471 3472 3297 3625 3647
mp 3449 3470 3648
mp 1542 3649 1697
subst 1053 3298 3142 3448 3650
mp 3283 3295 3651
subst 3139 3143 2940 3282 3652
mp 3116 3138 3653
mp 1312 3654 1774
subst 2936 2941 2728 3115 3655
mp 2913 2935 3656
mp 1906 3657 2252
subst 2714 2729 2531 2912 3658
mp 2713 2727 3659
subst 2527 2532 400 2712 3660
spec 210 320 259
subst 2524 2525 400 3661 3662
mp 2499 2523 3663
= 1 1779
= 1 1567
imp 2502 3666
spec 216 1 1570
spec 3667 1779 3668
= 1 1344
= 1 213
imp 2502 3671
spec 1579 1 1580
spec 3672 1344 3673
= 1 1343
= 1 1576
imp 2502 3676
spec 1589 1 1590
spec 3677 1343 3678
= 1 410
= 1 1586
imp 2502 3681
spec 1599 1 1600
spec 3682 410 3683
= 1 1
= 1 1596
imp 2502 3686
spec 1609 1 1610
spec 3687 1 3688
refl 1
law 3690
mp 3685 3689 3691
mp 3680 3684 3692
mp 3675 3679 3693
mp 3670 3674 3694
mp 3665 3669 3695
mp 2498 3664 3696
subst 390 2327 400 2497 3697
subst 390 400 381 2325 3698
mp 387 388 3699
intro 3700
mp 333 385 3701
+ 323 0
= 3703 310
imp 3704 83
all 3705
imp 3706 83
+ 343 0
= 3708 337
imp 3709 83
all 3710
imp 3711 83
+ 337 8
= 349 3713
imp 3714 83
all 3715
imp 3716 83
imp 299 3717
imp 3712 3718
+ 750 0
= 3720 364
imp 3721 83
all 3722
imp 3723 83
+ 752 0
+ 364 8
= 3725 3726
imp 3727 83
all 3728
imp 3729 83
imp 92 3730
imp 3724 3731
all 3732
s 220
+ 3734 483
+ 3735 361
+ 3736 0
= 3737 96
imp 3738 83
all 3739
imp 3740 83
+ 3736 20
+ 3742 0
= 3743 119
imp 3744 83
all 3745
imp 3746 83
imp 92 3747
imp 3741 3748
all 3749
all 3750
spec 128 380 259
spec 3751 319 3752
spec 3733 96 3753
spec 3719 0 3754
+ 267 0
= 3756 220
imp 3757 83
all 3758
imp 3759 83
+ 322 0
= 3761 309
imp 3762 83
all 3763
imp 3764 83
+ 342 0
= 3766 336
imp 3767 83
all 3768
imp 3769 83
+ 308 0
= 3771 8
imp 3772 83
all 3773
imp 3774 83
+ 336 8
= 3708 3776
imp 3777 83
all 3778
imp 3779 83
imp 3775 3780
imp 3770 3781
+ 749 0
= 3783 362
imp 3784 83
all 3785
imp 3786 83
+ 1059 0
+ 362 8
= 3788 3789
imp 3790 83
all 3791
imp 3792 83
imp 92 3793
imp 3787 3794
all 3795
+ 3735 0
= 3797 96
imp 3798 83
all 3799
imp 3800 83
+ 3735 20
+ 3802 0
= 3803 119
imp 3804 83
all 3805
imp 3806 83
imp 92 3807
imp 3801 3808
all 3809
all 3810
spec 128 379 259
spec 3811 318 3812
spec 3796 283 3813
spec 3782 111 3814
= 270 308
imp 3816 83
all 3817
imp 3818 83
+ 341 0
= 3820 111
imp 3821 83
all 3822
imp 3823 83
+ 219 0
= 3825 8
imp 3826 83
all 3827
imp 3828 83
+ 111 8
= 3766 3830
imp 3831 83
all 3832
imp 3833 83
imp 3829 3834
imp 3824 3835
+ 748 0
= 3837 220
imp 3838 83
all 3839
imp 3840 83
+ 1327 0
+ 220 8
= 3842 3843
imp 3844 83
all 3845
imp 3846 83
imp 92 3847
imp 3841 3848
all 3849
+ 3734 0
= 3851 96
imp 3852 83
all 3853
imp 3854 83
+ 3734 20
+ 3856 0
= 3857 119
imp 3858 83
all 3859
imp 3860 83
imp 92 3861
imp 3855 3862
all 3863
all 3864
spec 128 9 259
spec 3865 20 3866
spec 3850 111 3867
spec 3836 267 3868
mp 256 3869 259
= 111 267
imp 743 3829
spec 94 111 259
spec 3872 267 3873
= 0 308
refl 267
law 3876
subst 3875 267 111 259 3877
mp 3871 3874 3878
mp 3819 3870 3879
mp 3765 3815 3880
imp 1047 3775
spec 94 283 259
spec 3882 111 3883
mp 284 3884 259
mp 3760 3881 3885
mp 3707 3755 3886
mp 294 3887 259
mp 329 3702 3888
mp 317 321 3889
intro 3890
mp 295 307 3891
intro 3892
= 3851 266
imp 3894 83
all 3895
imp 3896 83
imp 3897 83
s 219
+ 3899 0
= 3900 8
imp 3901 83
all 3902
imp 3903 83
imp 3904 83
= 11 219
imp 3906 83
all 3907
imp 3908 83
imp 3905 3909
spec 197 111 259
spec 3910 282 3911
+ 220 266
s 3913
+ 3914 0
= 3915 3913
imp 3916 83
all 3917
imp 3918 83
+ 111 282
spec 143 3920 259
+ 341 3734
+ 3922 0
= 3923 3913
imp 3924 83
all 3925
imp 3926 83
= 3915 3922
imp 3928 83
all 3929
imp 3930 83
+ 219 260
s 3932
+ 3933 0
+ 748 3899
= 3934 3935
imp 3936 83
all 3937
imp 3938 83
+ 3935 0
= 3940 8
imp 3941 83
all 3942
imp 3943 83
= 3934 8
imp 3945 83
all 3946
imp 3947 83
imp 3944 3948
imp 3939 3949
+ 363 334
s 3951
+ 3952 0
= 3953 20
imp 3954 83
all 3955
imp 3956 83
= 3953 8
imp 3958 83
all 3959
imp 3960 83
imp 92 3961
imp 3957 3962
all 3963
+ 130 748
s 3920
spec 109 3966 259
spec 3964 3965 3967
spec 3950 3920 3968
+ 3966 1
= 3970 3965
spec 3929 1 259
+ 3914 1
= 3973 0
+ 408 405
+ 51 3975
= 0 3922
= 3922 0
+ 408 765
+ 51 3979
+ 1778 3980
+ 771 3979
= 3982 3975
+ 212 778
+ 783 3984
+ 212 423
= 3985 3986
+ 51 3984
+ 1787 3988
+ 51 3986
= 3989 3990
imp 3987 3991
imp 940 3992
+ 403 794
+ 799 3994
= 3995 8
+ 51 3994
+ 1796 3997
= 3998 954
imp 3996 3999
imp 940 4000
all 4001
+ 409 811
+ 816 4003
= 4004 8
+ 51 4003
+ 1806 4006
= 4007 230
imp 4005 4008
imp 959 4009
all 4010
all 4011
+ 1818 492
= 4013 230
imp 1817 4014
imp 959 4015
all 4016
all 4017
all 4018
spec 987 771 988
spec 4019 3979 4020
spec 4012 1 4021
spec 4002 3975 4022
spec 3993 0 4023
mp 940 4024 994
+ 770 765
= 4026 405
+ 782 778
= 4028 423
+ 51 778
+ 852 4030
+ 51 423
= 4031 4032
imp 4029 4033
imp 940 4034
+ 798 794
= 4036 8
+ 51 794
+ 860 4038
= 4039 954
imp 4037 4040
imp 940 4041
all 4042
+ 815 811
= 4044 8
+ 51 811
+ 869 4046
= 4047 230
imp 4045 4048
imp 959 4049
all 4050
all 4051
spec 1867 765 1868
spec 4052 1 4053
spec 4043 405 4054
spec 4035 8 4055
mp 940 4056 994
+ 769 764
= 4058 404
+ 781 777
= 4060 422
+ 897 896
= 4062 579
imp 4061 4063
imp 419 4064
+ 797 793
= 4066 8
+ 905 904
= 4068 457
imp 4067 4069
imp 419 4070
all 4071
+ 814 810
= 4073 8
+ 914 913
= 4075 230
imp 4074 4076
imp 462 4077
all 4078
all 4079
spec 1896 764 1897
spec 4080 54 4081
spec 4072 404 4082
spec 4065 20 4083
mp 419 4084 527
+ 944 943
= 4086 627
imp 2654 4087
imp 940 4088
+ 952 951
= 4090 954
imp 2661 4091
imp 940 4092
all 4093
+ 963 962
= 4095 230
imp 2669 4096
imp 959 4097
all 4098
all 4099
spec 1272 763 1273
spec 4100 1 4101
spec 4094 396 4102
spec 4089 96 4103
mp 940 4104 994
mp 2652 4105 2708
mp 4059 4085 4106
mp 4027 4057 4107
mp 3983 4025 4108
= 748 3980
= 130 1778
= 341 1908
= 3734 0
= 3922 1910
imp 4113 4114
imp 4112 4115
= 3899 0
= 3935 11
imp 4117 4118
imp 1326 4119
all 4120
= 3734 8
= 3856 11
imp 200 4123
imp 4122 4124
all 4125
all 4126
spec 207 130 259
spec 4127 748 4128
spec 4121 1778 4129
spec 4116 3980 4130
= 341 0
= 1014 0
+ 1342 1933
+ 1341 1932
= 4135 771
+ 1350 1938
= 4137 783
+ 1356 1941
= 4139 1787
imp 4138 4140
imp 940 4141
+ 1362 1947
= 4143 8
+ 1368 1950
= 4145 954
imp 4144 4146
imp 940 4147
all 4148
+ 1375 1957
= 4150 8
+ 1381 1960
= 4152 230
imp 4151 4153
imp 959 4154
all 4155
all 4156
spec 1399 1932 1400
spec 4157 1 4158
spec 4149 771 4159
spec 4142 0 4160
mp 940 4161 994
+ 1070 1931
= 4163 770
+ 1081 1937
= 4165 782
+ 1410 1991
= 4167 852
imp 4166 4168
imp 940 4169
+ 1095 1946
= 4171 8
+ 1418 1998
= 4173 954
imp 4172 4174
imp 940 4175
all 4176
+ 1110 1956
= 4178 8
+ 1427 2006
= 4180 230
imp 4179 4181
imp 959 4182
all 4183
all 4184
+ 1435 492
= 4186 230
imp 1177 4187
imp 959 4188
all 4189
all 4190
all 4191
spec 987 1070 988
spec 4192 1931 4193
spec 4185 1 4194
spec 4177 770 4195
spec 4170 8 4196
mp 940 4197 994
+ 1196 2033
= 4199 897
imp 1452 4200
imp 624 4201
+ 1204 2040
= 4203 457
imp 1459 4204
imp 624 4205
all 4206
+ 1213 2048
= 4208 230
imp 1467 4209
imp 643 4210
all 4211
all 4212
spec 2644 1343 2645
spec 4213 54 4214
spec 4207 769 4215
spec 4202 20 4216
mp 624 4217 692
mp 1450 4218 1538
mp 4164 4198 4219
mp 4136 4162 4220
= 1014 1546
imp 1551 4222
imp 1545 4223
+ 54 111
= 4225 11
imp 737 4226
imp 1550 4227
all 4228
spec 1560 20 1561
spec 4229 1342 4230
spec 4224 1933 4231
mp 1543 4232 1619
mp 2144 4233 2215
subst 4133 4134 1778 4221 4234
spec 210 20 259
subst 4132 1339 1778 4235 4236
mp 4111 4131 4237
= 509 0
+ 1342 1077
+ 1341 1076
= 4241 3979
+ 1350 1086
= 4243 3984
+ 1356 1090
= 4245 3988
imp 4244 4246
imp 940 4247
+ 1362 1100
= 4249 8
+ 1368 1104
= 4251 954
imp 4250 4252
imp 940 4253
all 4254
+ 1375 1115
= 4256 8
+ 1381 1119
= 4258 230
imp 4257 4259
imp 959 4260
all 4261
all 4262
spec 1399 1076 1400
spec 4263 1 4264
spec 4255 3979 4265
spec 4248 0 4266
mp 940 4267 994
+ 1410 1152
= 4269 4030
imp 1150 4270
imp 940 4271
+ 1418 1160
= 4273 954
imp 1158 4274
imp 940 4275
all 4276
+ 1427 1169
= 4278 230
imp 1167 4279
imp 959 4280
all 4281
all 4282
spec 4192 1075 4193
spec 4283 1 4284
spec 4277 765 4285
spec 4272 8 4286
mp 940 4287 994
mp 1148 4288 1309
mp 4242 4268 4289
= 509 1546
imp 743 4291
imp 1545 4292
+ 54 219
= 4294 11
imp 1321 4295
imp 1550 4296
all 4297
spec 1560 111 1561
spec 4298 1342 4299
spec 4293 1077 4300
mp 1543 4301 1619
mp 1312 4302 1774
subst 4239 4240 3980 4290 4303
spec 210 111 259
subst 4113 4225 3980 4304 4305
mp 4110 4238 4306
subst 3978 3981 3976 4109 4307
refl 3965
law 4309
subst 3977 3965 3976 4308 4310
+ 3976 2326
+ 3975 1779
= 4313 3975
+ 3986 1784
= 4315 3986
+ 3990 2332
= 4317 3990
imp 4316 4318
imp 940 4319
+ 403 445
+ 4321 1793
= 4322 8
+ 51 4321
+ 4324 2343
= 4325 954
imp 4323 4326
imp 940 4327
all 4328
+ 409 466
+ 4330 1803
= 4331 8
+ 51 4330
+ 4333 2355
= 4334 230
imp 4332 4335
imp 959 4336
all 4337
all 4338
+ 425 487
+ 4340 96
= 4341 8
+ 51 4340
+ 4343 492
= 4344 230
imp 4342 4345
imp 959 4346
all 4347
all 4348
all 4349
spec 987 3975 988
spec 4350 1779 4351
spec 4339 1 4352
spec 4329 3975 4353
spec 4320 0 4354
mp 940 4355 994
+ 405 1344
= 4357 405
+ 423 1352
= 4359 423
+ 4032 1836
= 4361 4032
imp 4360 4362
imp 940 4363
+ 445 1364
= 4365 8
+ 51 445
+ 4367 1843
= 4368 954
imp 4366 4369
imp 940 4370
all 4371
+ 466 1377
= 4373 8
+ 51 466
+ 4375 1851
= 4376 230
imp 4374 4377
imp 959 4378
all 4379
all 4380
+ 51 487
+ 4382 492
= 4383 230
imp 560 4384
imp 959 4385
all 4386
all 4387
all 4388
spec 987 405 988
spec 4389 1344 4390
spec 4381 1 4391
spec 4372 405 4392
spec 4364 8 4393
mp 940 4394 994
+ 404 1343
= 4396 404
+ 422 1351
= 4398 422
+ 579 1453
= 4400 579
imp 4399 4401
imp 419 4402
+ 444 1363
= 4404 8
+ 588 1460
= 4406 457
imp 4405 4407
imp 419 4408
all 4409
+ 465 1376
= 4411 8
+ 597 1468
= 4413 230
imp 4412 4414
imp 462 4415
all 4416
all 4417
spec 614 1343 615
spec 4418 54 4419
spec 4410 404 4420
spec 4403 20 4421
mp 419 4422 527
+ 627 1484
= 4424 627
imp 626 4425
imp 940 4426
+ 636 1491
= 4428 954
imp 635 4429
imp 940 4430
all 4431
+ 646 1499
= 4433 230
imp 645 4434
imp 959 4435
all 4436
all 4437
+ 656 492
= 4439 230
imp 655 4440
imp 959 4441
all 4442
all 4443
all 4444
spec 987 396 988
spec 4445 410 4446
spec 4438 1 4447
spec 4432 396 4448
spec 4427 96 4449
mp 940 4450 994
mp 622 4451 728
mp 4397 4423 4452
mp 4358 4395 4453
mp 4314 4356 4454
= 3966 3976
+ 408 3986
= 3914 4457
+ 4457 0
= 3973 4459
imp 2502 4460
imp 4458 4461
= 3933 8
+ 3933 1
= 4464 11
imp 2502 4465
imp 4463 4466
all 4467
= 3952 8
+ 3952 20
= 4470 11
imp 200 4471
imp 4469 4472
all 4473
all 4474
spec 207 3966 259
spec 4475 1 4476
spec 4468 3976 4477
spec 4462 2326 4478
= 3914 0
+ 54 3920
+ 54 3913
= 4482 0
+ 392 764
+ 408 4484
+ 51 4485
+ 1342 4486
+ 1341 4485
= 4488 3975
+ 393 777
+ 212 4490
+ 1350 4491
= 4492 3986
+ 51 4491
+ 1356 4494
= 4495 3990
imp 4493 4496
imp 940 4497
+ 394 793
+ 403 4499
+ 1362 4500
= 4501 8
+ 51 4500
+ 1368 4503
= 4504 954
imp 4502 4505
imp 940 4506
all 4507
+ 420 810
+ 409 4509
+ 1375 4510
= 4511 8
+ 51 4510
+ 1381 4513
= 4514 230
imp 4512 4515
imp 959 4516
all 4517
all 4518
spec 1399 4485 1400
spec 4519 1 4520
spec 4508 3975 4521
spec 4498 0 4522
mp 940 4523 994
+ 1070 4484
= 4525 405
+ 1081 4490
= 4527 423
+ 51 4490
+ 1410 4529
= 4530 4032
imp 4528 4531
imp 940 4532
+ 1095 4499
= 4534 8
+ 51 4499
+ 1418 4536
= 4537 954
imp 4535 4538
imp 940 4539
all 4540
+ 1110 4509
= 4542 8
+ 51 4509
+ 1427 4544
= 4545 230
imp 4543 4546
imp 959 4547
all 4548
all 4549
spec 4192 4484 4193
spec 4550 1 4551
spec 4541 405 4552
spec 4533 8 4553
mp 940 4554 994
+ 55 777
+ 1196 4556
= 4557 579
imp 4061 4558
imp 624 4559
+ 55 793
+ 1204 4561
= 4562 457
imp 4067 4563
imp 624 4564
all 4565
+ 55 810
+ 1213 4567
= 4568 230
imp 4074 4569
imp 643 4570
all 4571
all 4572
spec 2644 764 2645
spec 4573 54 4574
spec 4566 404 4575
spec 4560 20 4576
mp 624 4577 692
mp 4059 4578 4106
mp 4526 4555 4579
mp 4489 4524 4580
= 3920 4486
= 3913 0
= 4482 1546
imp 4583 4584
imp 1545 4585
= 3932 0
+ 54 3932
= 4588 11
imp 4587 4589
imp 1550 4590
all 4591
spec 1560 3920 1561
spec 4592 1342 4593
spec 4586 4486 4594
mp 1543 4595 1619
+ 1077 1778
+ 1076 771
= 4598 4485
+ 1086 783
= 4600 4491
+ 1090 1787
= 4602 4494
imp 4601 4603
imp 940 4604
+ 1100 799
= 4606 8
+ 1104 1796
= 4608 954
imp 4607 4609
imp 940 4610
all 4611
+ 1115 816
= 4613 8
+ 1119 1806
= 4615 230
imp 4614 4616
imp 959 4617
all 4618
all 4619
+ 484 1
+ 468 4621
+ 447 4622
+ 425 4623
+ 4624 96
= 4625 8
+ 51 4624
+ 4627 492
= 4628 230
imp 4626 4629
imp 959 4630
all 4631
all 4632
all 4633
spec 987 1076 988
spec 4634 771 4635
spec 4620 1 4636
spec 4612 4485 4637
spec 4605 0 4638
mp 940 4639 994
+ 1075 770
= 4641 4484
+ 1085 782
= 4643 4490
+ 1152 852
= 4645 4529
imp 4644 4646
imp 940 4647
+ 1099 798
= 4649 8
+ 1160 860
= 4651 954
imp 4650 4652
imp 940 4653
all 4654
+ 1114 815
= 4656 8
+ 1169 869
= 4658 230
imp 4657 4659
imp 959 4660
all 4661
all 4662
+ 4623 96
= 4664 8
+ 51 4623
+ 4666 492
= 4667 230
imp 4665 4668
imp 959 4669
all 4670
all 4671
all 4672
spec 987 1075 988
spec 4673 770 4674
spec 4663 1 4675
spec 4655 4484 4676
spec 4648 8 4677
mp 940 4678 994
+ 1074 769
= 4680 764
+ 1084 781
= 4682 777
+ 1197 897
= 4684 4556
imp 4683 4685
imp 624 4686
+ 1098 797
= 4688 8
+ 1205 905
= 4690 457
imp 4689 4691
imp 624 4692
all 4693
+ 1113 814
= 4695 8
+ 1214 914
= 4697 230
imp 4696 4698
imp 643 4699
all 4700
all 4701
+ 4622 96
= 4703 8
+ 51 4622
+ 4705 657
= 4706 230
imp 4704 4707
imp 643 4708
all 4709
all 4710
all 4711
spec 673 1074 686
spec 4712 769 4713
spec 4702 54 4714
spec 4694 764 4715
spec 4687 20 4716
mp 624 4717 692
+ 1073 768
= 4719 763
+ 1083 780
= 4721 776
+ 1241 944
= 4723 943
imp 4722 4724
imp 940 4725
+ 1097 796
= 4727 8
+ 1248 952
= 4729 954
imp 4728 4730
imp 940 4731
all 4732
+ 1112 813
= 4734 8
+ 1256 963
= 4736 230
imp 4735 4737
imp 959 4738
all 4739
all 4740
+ 4621 96
= 4742 8
+ 51 4621
+ 4744 492
= 4745 230
imp 4743 4746
imp 959 4747
all 4748
all 4749
all 4750
spec 987 1073 988
spec 4751 768 4752
spec 4741 1 4753
spec 4733 763 4754
spec 4726 96 4755
mp 940 4756 994
+ 1279 999
= 4758 998
imp 624 4759
imp 419 4760
= 4758 457
imp 2114 4762
imp 419 4763
all 4764
= 4758 230
imp 2114 4766
imp 462 4767
all 4768
all 4769
+ 1279 492
= 4771 230
imp 2125 4772
imp 462 4773
all 4774
all 4775
all 4776
spec 508 1 521
spec 4777 54 4778
spec 4770 54 4779
spec 4765 54 4780
spec 4761 111 4781
mp 419 4782 527
mp 624 4783 692
mp 4720 4757 4784
mp 4681 4718 4785
mp 4642 4679 4786
mp 4599 4640 4787
= 220 1703
+ 1703 0
= 3913 4790
imp 1930 4791
imp 4789 4792
= 3932 11
imp 3471 4794
imp 3635 4795
all 4796
= 363 8
+ 363 20
= 4799 11
imp 200 4800
imp 4798 4801
all 4802
all 4803
spec 207 111 259
spec 4804 282 4805
spec 4797 1077 4806
spec 4793 1778 4807
mp 1312 4808 1774
mp 1907 4809 2218
subst 4583 4597 4486 4788 4810
mp 4582 4596 4811
subst 4483 4487 3976 4581 4812
spec 210 3920 259
subst 4480 4481 3976 4813 4814
mp 4456 4479 4815
mp 2498 4816 3696
subst 3974 4312 3976 4455 4817
subst 3974 3976 3965 4311 4818
mp 3971 3972 4819
intro 4820
mp 3931 3969 4821
= 3820 220
imp 4823 83
all 4824
imp 4825 83
= 3837 219
imp 4827 83
all 4828
imp 4829 83
+ 219 8
= 3940 4831
imp 4832 83
all 4833
imp 4834 83
imp 3904 4835
imp 4830 4836
= 3851 363
imp 4838 83
all 4839
imp 4840 83
+ 363 8
= 3857 4842
imp 4843 83
all 4844
imp 4845 83
imp 92 4846
imp 4841 4847
all 4848
= 3900 96
imp 4850 83
all 4851
imp 4852 83
+ 3899 20
+ 4854 0
= 4855 119
imp 4856 83
all 4857
imp 4858 83
imp 92 4859
imp 4853 4860
all 4861
all 4862
spec 128 130 259
spec 4863 111 4864
spec 4849 748 4865
spec 4837 282 4866
mp 4826 4867 259
mp 3897 4868 259
mp 3927 4822 4869
mp 3919 3921 4870
intro 4871
mp 3898 3912 4872
mp 281 259 4873
mp 284 3893 4874
intro 4875
= 3851 260
imp 4877 83
all 4878
imp 4879 83
imp 4880 83
spec 3910 266 3911
+ 220 260
s 4883
+ 4884 0
= 4885 4883
imp 4886 83
all 4887
imp 4888 83
+ 111 266
spec 143 4890 259
+ 748 3734
+ 4892 0
= 4893 4883
imp 4894 83
all 4895
imp 4896 83
= 4885 4892
imp 4898 83
all 4899
imp 4900 83
+ 219 334
s 4902
+ 4903 0
+ 3734 3899
= 4904 4905
imp 4906 83
all 4907
imp 4908 83
+ 4905 0
= 4910 8
imp 4911 83
all 4912
imp 4913 83
= 4904 8
imp 4915 83
all 4916
imp 4917 83
imp 4914 4918
imp 4909 4919
+ 363 360
s 4921
+ 4922 0
= 4923 20
imp 4924 83
all 4925
imp 4926 83
= 4923 8
imp 4928 83
all 4929
imp 4930 83
imp 92 4931
imp 4927 4932
all 4933
+ 341 748
s 4890
spec 109 4936 259
spec 4934 4935 4937
spec 4920 4890 4938
+ 4936 1
= 4940 4935
spec 4899 1 259
+ 4884 1
= 4943 0
+ 212 397
+ 408 4945
+ 51 4946
= 0 4892
= 4892 0
+ 3297 3980
+ 3296 3979
= 4951 4946
+ 3301 3984
+ 403 431
+ 212 4954
= 4953 4955
+ 3304 3988
+ 51 4955
= 4957 4958
imp 4956 4959
imp 940 4960
+ 3309 3994
= 4962 8
+ 3312 3997
= 4964 954
imp 4963 4965
imp 940 4966
all 4967
+ 3318 4003
= 4969 8
+ 3321 4006
= 4971 230
imp 4970 4972
imp 959 4973
all 4974
all 4975
spec 3339 3979 3340
spec 4976 1 4977
spec 4968 4946 4978
spec 4961 0 4979
mp 940 4980 994
+ 3140 765
= 4982 4945
+ 3146 778
= 4984 4954
+ 3350 4030
+ 51 4954
= 4986 4987
imp 4985 4988
imp 940 4989
+ 3155 794
= 4991 8
+ 3357 4038
= 4993 954
imp 4992 4994
imp 940 4995
all 4996
+ 3165 811
= 4998 8
+ 3365 4046
= 5000 230
imp 4999 5001
imp 959 5002
all 5003
all 5004
+ 3374 492
= 5006 230
imp 3373 5007
imp 959 5008
all 5009
all 5010
all 5011
spec 987 3140 988
spec 5012 765 5013
spec 5005 1 5014
spec 4997 4945 5015
spec 4990 8 5016
mp 940 5017 994
+ 2937 764
= 5019 397
+ 2944 777
= 5021 431
+ 3224 896
+ 51 431
= 5023 5024
imp 5022 5025
imp 940 5026
+ 2954 793
= 5028 8
+ 3231 904
= 5030 954
imp 5029 5031
imp 940 5032
all 5033
+ 2965 810
= 5035 8
+ 3239 913
= 5037 230
imp 5036 5038
imp 959 5039
all 5040
all 5041
spec 3418 764 3419
spec 5042 1 5043
spec 5034 397 5044
spec 5027 20 5045
mp 940 5046 994
+ 3080 943
= 5048 630
imp 2654 5049
imp 419 5050
+ 3085 951
= 5052 457
imp 2661 5053
imp 419 5054
all 5055
+ 3091 962
= 5057 230
imp 2669 5058
imp 462 5059
all 5060
all 5061
spec 3105 763 3106
spec 5062 54 5063
spec 5056 396 5064
spec 5051 96 5065
mp 419 5066 527
mp 2652 5067 2708
mp 5020 5047 5068
mp 4983 5018 5069
mp 4952 4981 5070
= 341 3297
= 748 3450
= 4892 3452
imp 4113 5074
imp 5073 5075
= 4905 11
imp 4117 5077
imp 4122 5078
all 5079
= 3899 8
= 4854 11
imp 200 5082
imp 5081 5083
all 5084
all 5085
spec 207 341 259
spec 5086 748 5087
spec 5080 3297 5088
spec 5076 3980 5089
= 748 0
= 4225 0
+ 1342 414
+ 1341 413
= 5094 3296
+ 1350 429
= 5096 3301
+ 1356 436
= 5098 3304
imp 5097 5099
imp 940 5100
+ 1362 451
= 5102 8
+ 1368 455
= 5104 954
imp 5103 5105
imp 940 5106
all 5107
+ 1375 472
= 5109 8
+ 1381 476
= 5111 230
imp 5110 5112
imp 959 5113
all 5114
all 5115
spec 1399 413 1400
spec 5116 1 5117
spec 5108 3296 5118
spec 5101 0 5119
mp 940 5120 994
+ 1070 412
= 5122 3140
+ 1081 428
= 5124 3146
+ 1410 534
= 5126 3350
imp 5125 5127
imp 940 5128
+ 1095 450
= 5130 8
+ 1418 543
= 5132 954
imp 5131 5133
imp 940 5134
all 5135
+ 1110 471
= 5137 8
+ 1427 552
= 5139 230
imp 5138 5140
imp 959 5141
all 5142
all 5143
spec 4192 412 4193
spec 5144 1 5145
spec 5136 3140 5146
spec 5129 8 5147
mp 940 5148 994
+ 769 411
= 5150 2937
+ 781 427
= 5152 2944
+ 1196 580
= 5154 3224
imp 5153 5155
imp 940 5156
+ 797 449
= 5158 8
+ 1204 589
= 5160 954
imp 5159 5161
imp 940 5162
all 5163
+ 814 470
= 5165 8
+ 1213 598
= 5167 230
imp 5166 5168
imp 959 5169
all 5170
all 5171
spec 1230 411 1231
spec 5172 1 5173
spec 5164 2937 5174
spec 5157 20 5175
mp 940 5176 994
+ 944 628
= 5178 3080
imp 1483 5179
imp 624 5180
+ 952 637
= 5182 457
imp 1490 5183
imp 624 5184
all 5185
+ 963 647
= 5187 230
imp 1498 5188
imp 643 5189
all 5190
all 5191
spec 2683 410 2684
spec 5192 54 5193
spec 5186 768 5194
spec 5181 96 5195
mp 624 5196 692
mp 1481 5197 1537
mp 5151 5177 5198
mp 5123 5149 5199
mp 5095 5121 5200
= 4225 1546
imp 737 5202
imp 1545 5203
= 509 11
imp 743 5205
imp 1550 5206
all 5207
spec 1560 96 1561
spec 5208 1342 5209
spec 5204 414 5210
mp 1543 5211 1619
mp 733 5212 2320
subst 5092 5093 3297 5201 5213
spec 210 96 259
subst 5091 1014 3297 5214 5215
mp 5072 5090 5216
mp 4110 5217 4306
subst 4949 4950 4947 5071 5218
refl 4935
law 5220
subst 4948 4935 4947 5219 5221
+ 4947 2326
+ 4946 1779
= 5224 4946
+ 4955 1784
= 5226 4955
+ 4958 2332
= 5228 4958
imp 5227 5229
imp 940 5230
+ 409 2337
+ 403 5232
+ 5233 1793
= 5234 8
+ 51 5233
+ 5236 2343
= 5237 954
imp 5235 5238
imp 940 5239
all 5240
+ 425 2349
+ 409 5242
+ 5243 1803
= 5244 8
+ 51 5243
+ 5246 2355
= 5247 230
imp 5245 5248
imp 959 5249
all 5250
all 5251
+ 447 2362
+ 425 5253
+ 5254 96
= 5255 8
+ 51 5254
+ 5257 492
= 5258 230
imp 5256 5259
imp 959 5260
all 5261
all 5262
all 5263
spec 987 4946 988
spec 5264 1779 5265
spec 5252 1 5266
spec 5241 4946 5267
spec 5231 0 5268
mp 940 5269 994
+ 4945 1344
= 5271 4945
+ 4954 1352
= 5273 4954
+ 4987 1836
= 5275 4987
imp 5274 5276
imp 940 5277
+ 5232 1364
= 5279 8
+ 51 5232
+ 5281 1843
= 5282 954
imp 5280 5283
imp 940 5284
all 5285
+ 5242 1377
= 5287 8
+ 51 5242
+ 5289 1851
= 5290 230
imp 5288 5291
imp 959 5292
all 5293
all 5294
+ 5253 96
= 5296 8
+ 51 5253
+ 5298 492
= 5299 230
imp 5297 5300
imp 959 5301
all 5302
all 5303
all 5304
spec 987 4945 988
spec 5305 1344 5306
spec 5295 1 5307
spec 5286 4945 5308
spec 5278 8 5309
mp 940 5310 994
+ 5024 1453
= 5312 5024
imp 2425 5313
imp 940 5314
+ 51 2337
+ 5316 1460
= 5317 954
imp 2431 5318
imp 940 5319
all 5320
+ 51 2349
+ 5322 1468
= 5323 230
imp 2439 5324
imp 959 5325
all 5326
all 5327
+ 51 2362
+ 5329 492
= 5330 230
imp 2448 5331
imp 959 5332
all 5333
all 5334
all 5335
spec 987 397 988
spec 5336 1343 5337
spec 5328 1 5338
spec 5321 397 5339
spec 5315 20 5340
mp 940 5341 994
mp 2423 5342 2494
mp 5272 5311 5343
mp 5225 5270 5344
= 4936 4947
+ 408 4955
= 4884 5347
+ 5347 0
= 4943 5349
imp 2502 5350
imp 5348 5351
= 4903 8
+ 4903 1
= 5354 11
imp 2502 5355
imp 5353 5356
all 5357
= 4922 8
+ 4922 20
= 5360 11
imp 200 5361
imp 5359 5362
all 5363
all 5364
spec 207 4936 259
spec 5365 1 5366
spec 5358 4947 5367
spec 5352 2326 5368
= 4884 0
+ 54 4890
+ 54 4883
= 5372 0
+ 212 2528
+ 408 5374
+ 51 5375
+ 1342 5376
+ 1341 5375
= 5378 4946
+ 403 2535
+ 212 5380
+ 1350 5381
= 5382 4955
+ 51 5381
+ 1356 5384
= 5385 4958
imp 5383 5386
imp 940 5387
+ 409 2545
+ 403 5389
+ 1362 5390
= 5391 8
+ 51 5390
+ 1368 5393
= 5394 954
imp 5392 5395
imp 940 5396
all 5397
+ 425 2556
+ 409 5399
+ 1375 5400
= 5401 8
+ 51 5400
+ 1381 5403
= 5404 230
imp 5402 5405
imp 959 5406
all 5407
all 5408
spec 1399 5375 1400
spec 5409 1 5410
spec 5398 4946 5411
spec 5388 0 5412
mp 940 5413 994
+ 1070 5374
= 5415 4945
+ 1081 5380
= 5417 4954
+ 51 5380
+ 1410 5419
= 5420 4987
imp 5418 5421
imp 940 5422
+ 1095 5389
= 5424 8
+ 51 5389
+ 1418 5426
= 5427 954
imp 5425 5428
imp 940 5429
all 5430
+ 1110 5399
= 5432 8
+ 51 5399
+ 1427 5434
= 5435 230
imp 5433 5436
imp 959 5437
all 5438
all 5439
spec 4192 5374 4193
spec 5440 1 5441
spec 5431 4945 5442
spec 5423 8 5443
mp 940 5444 994
+ 51 2535
+ 1196 5446
= 5447 5024
imp 2615 5448
imp 940 5449
+ 51 2545
+ 1204 5451
= 5452 954
imp 2622 5453
imp 940 5454
all 5455
+ 51 2556
+ 1213 5457
= 5458 230
imp 2630 5459
imp 959 5460
all 5461
all 5462
spec 1230 2528 1231
spec 5463 1 5464
spec 5456 397 5465
spec 5450 20 5466
mp 940 5467 994
mp 2613 5468 2709
mp 5416 5445 5469
mp 5379 5414 5470
= 4890 5376
= 4883 0
= 5372 1546
imp 5473 5474
imp 1545 5475
= 4902 0
+ 54 4902
= 5478 11
imp 5477 5479
imp 1550 5480
all 5481
spec 1560 4890 1561
spec 5482 1342 5483
spec 5476 5376 5484
mp 1543 5485 1619
+ 1077 3297
+ 1076 3296
= 5488 5375
+ 1086 3301
= 5490 5381
+ 1090 3304
= 5492 5384
imp 5491 5493
imp 940 5494
+ 1100 3309
= 5496 8
+ 1104 3312
= 5498 954
imp 5497 5499
imp 940 5500
all 5501
+ 1115 3318
= 5503 8
+ 1119 3321
= 5505 230
imp 5504 5506
imp 959 5507
all 5508
all 5509
spec 4634 3296 4635
spec 5510 1 5511
spec 5502 5375 5512
spec 5495 0 5513
mp 940 5514 994
+ 1075 3140
= 5516 5374
+ 1085 3146
= 5518 5380
+ 1152 3350
= 5520 5419
imp 5519 5521
imp 940 5522
+ 1099 3155
= 5524 8
+ 1160 3357
= 5526 954
imp 5525 5527
imp 940 5528
all 5529
+ 1114 3165
= 5531 8
+ 1169 3365
= 5533 230
imp 5532 5534
imp 959 5535
all 5536
all 5537
spec 4673 3140 4674
spec 5538 1 5539
spec 5530 5374 5540
spec 5523 8 5541
mp 940 5542 994
+ 1074 2937
= 5544 2528
+ 1084 2944
= 5546 2535
+ 1197 3224
= 5548 5446
imp 5547 5549
imp 940 5550
+ 1098 2954
= 5552 8
+ 1205 3231
= 5554 954
imp 5553 5555
imp 940 5556
all 5557
+ 1113 2965
= 5559 8
+ 1214 3239
= 5561 230
imp 5560 5562
imp 959 5563
all 5564
all 5565
+ 4705 492
= 5567 230
imp 4704 5568
imp 959 5569
all 5570
all 5571
all 5572
spec 987 1074 988
spec 5573 2937 5574
spec 5566 1 5575
spec 5558 2528 5576
spec 5551 20 5577
mp 940 5578 994
+ 1241 3080
= 5580 2655
imp 4722 5581
imp 624 5582
+ 1248 3085
= 5584 457
imp 4728 5585
imp 624 5586
all 5587
+ 1256 3091
= 5589 230
imp 4735 5590
imp 643 5591
all 5592
all 5593
+ 4744 657
= 5595 230
imp 4743 5596
imp 643 5597
all 5598
all 5599
all 5600
spec 673 1073 686
spec 5601 768 5602
spec 5594 54 5603
spec 5588 763 5604
spec 5583 96 5605
mp 624 5606 692
mp 4720 5607 4784
mp 5545 5579 5608
mp 5517 5543 5609
mp 5489 5515 5610
= 4883 4790
imp 3471 5612
imp 4789 5613
= 334 0
= 4902 11
imp 5615 5616
imp 3635 5617
all 5618
spec 4804 266 4805
spec 5619 1077 5620
spec 5614 3297 5621
mp 1312 5622 1774
mp 3449 5623 3648
subst 5473 5487 5376 5611 5624
mp 5472 5486 5625
subst 5373 5377 4947 5471 5626
spec 210 4890 259
subst 5370 5371 4947 5627 5628
mp 5346 5369 5629
mp 2498 5630 3696
subst 4944 5223 4947 5345 5631
subst 4944 4947 4935 5222 5632
mp 4941 4942 5633
intro 5634
mp 4901 4939 5635
= 3851 219
imp 5637 83
all 5638
imp 5639 83
= 4910 4831
imp 5641 83
all 5642
imp 5643 83
imp 3904 5644
imp 5640 5645
= 3900 363
imp 5647 83
all 5648
imp 5649 83
= 4855 4842
imp 5651 83
all 5652
imp 5653 83
imp 92 5654
imp 5650 5655
all 5656
s 363
+ 5658 0
= 5659 96
imp 5660 83
all 5661
imp 5662 83
+ 5658 20
+ 5664 0
= 5665 119
imp 5666 83
all 5667
imp 5668 83
imp 92 5669
imp 5663 5670
all 5671
all 5672
spec 128 341 259
spec 5673 111 5674
spec 5657 748 5675
spec 5646 266 5676
mp 3841 5677 259
mp 4880 5678 259
mp 4897 5636 5679
mp 4889 4891 5680
intro 5681
mp 4881 4882 5682
mp 265 259 5683
mp 268 4876 5684
intro 5685
imp 290 83
imp 285 5687
mp 290 259 259
intro 5689
intro 5690
mp 5688 259 5691
intro 5692
dne 5693
mp 290 5686 5694
intro 5695
mp 285 259 259
intro 5697
intro 5698
mp 5688 259 5699
intro 5700
dne 5701
mp 285 5696 5702
intro 5703
imp 276 83
imp 269 5705
mp 276 259 259
intro 5707
intro 5708
mp 5706 259 5709
intro 5710
dne 5711
mp 276 5704 5712
intro 5713
mp 269 259 259
intro 5715
intro 5716
mp 5706 259 5717
intro 5718
dne 5719
mp 269 5714 5720
intro 5721
mp 258 259 5722
imp 101 83
imp 295 252
spec 193 20 259
spec 5725 8 5726
+ 111 220
+ 5728 267
+ 5729 20
s 5730
+ 5731 0
= 5732 5730
imp 5733 83
all 5734
imp 5735 83
+ 96 111
+ 5737 283
+ 5738 8
spec 143 5739 259
+ 9 308
+ 5741 220
+ 5742 96
+ 5743 0
= 5744 5730
imp 5745 83
all 5746
imp 5747 83
= 5732 5743
imp 5749 83
all 5750
imp 5751 83
+ 220 219
+ 5753 308
+ 5754 96
s 5755
+ 5756 0
+ 130 335
+ 5758 219
+ 5759 111
= 5757 5760
imp 5761 83
all 5762
imp 5763 83
+ 5760 0
= 5765 8
imp 5766 83
all 5767
imp 5768 83
= 5757 8
imp 5770 83
all 5771
imp 5772 83
imp 5769 5773
imp 5764 5774
+ 219 363
+ 5776 335
+ 5777 111
s 5778
+ 5779 0
= 5780 20
imp 5781 83
all 5782
imp 5783 83
= 5780 8
imp 5785 83
all 5786
imp 5787 83
imp 92 5788
imp 5784 5789
all 5790
+ 147 267
+ 5792 111
+ 5793 20
s 5739
spec 109 5795 259
spec 5791 5794 5796
spec 5775 5739 5797
+ 5795 1
= 5799 5794
spec 5750 1 259
+ 5731 1
= 5802 0
= 0 5743
= 5743 0
+ 391 4945
+ 55 5806
+ 5807 1933
+ 5806 1932
= 5809 399
+ 392 4954
+ 5811 1938
= 5812 433
+ 55 5811
+ 5814 1941
= 5815 438
imp 5813 5816
imp 419 5817
+ 393 5232
+ 5819 1947
= 5820 8
+ 55 5819
+ 5822 1950
= 5823 457
imp 5821 5824
imp 419 5825
all 5826
+ 394 5242
+ 5828 1957
= 5829 8
+ 55 5828
+ 5831 1960
= 5832 230
imp 5830 5833
imp 462 5834
all 5835
all 5836
+ 420 5253
+ 5838 96
= 5839 8
+ 55 5838
+ 5841 492
= 5842 230
imp 5840 5843
imp 462 5844
all 5845
all 5846
all 5847
spec 508 5806 521
spec 5848 1932 5849
spec 5837 54 5850
spec 5827 399 5851
spec 5818 0 5852
mp 419 5853 527
+ 4945 1931
= 5855 398
+ 4954 1937
= 5857 432
+ 55 4954
+ 5859 1991
= 5860 536
imp 5858 5861
imp 419 5862
+ 5232 1946
= 5864 8
+ 55 5232
+ 5866 1998
= 5867 457
imp 5865 5868
imp 419 5869
all 5870
+ 5242 1956
= 5872 8
+ 55 5242
+ 5874 2006
= 5875 230
imp 5873 5876
imp 462 5877
all 5878
all 5879
+ 55 5253
+ 5881 492
= 5882 230
imp 5297 5883
imp 462 5884
all 5885
all 5886
all 5887
spec 508 4945 521
spec 5888 1931 5889
spec 5880 54 5890
spec 5871 398 5891
spec 5863 8 5892
mp 419 5893 527
+ 5024 2033
= 5895 582
imp 2425 5896
imp 624 5897
+ 5316 2040
= 5899 457
imp 2431 5900
imp 624 5901
all 5902
+ 5322 2048
= 5904 230
imp 2439 5905
imp 643 5906
all 5907
all 5908
+ 5329 657
= 5910 230
imp 2448 5911
imp 643 5912
all 5913
all 5914
all 5915
spec 673 397 686
spec 5916 1343 5917
spec 5909 54 5918
spec 5903 397 5919
spec 5898 20 5920
mp 624 5921 692
mp 2423 5922 2494
mp 5856 5894 5923
mp 5810 5854 5924
= 5793 5807
+ 391 5811
= 5742 5927
+ 5927 0
= 5743 5929
imp 1551 5930
imp 5928 5931
= 5759 8
= 5760 11
imp 737 5934
imp 5933 5935
all 5936
+ 341 361
+ 5938 363
= 5939 8
+ 5939 20
= 5941 11
imp 200 5942
imp 5940 5943
all 5944
all 5945
spec 207 5793 259
spec 5946 20 5947
spec 5937 5807 5948
spec 5932 1933 5949
= 5742 0
+ 409 395
+ 393 5952
+ 212 5953
+ 391 5954
+ 55 5955
+ 5956 1077
+ 5955 1076
= 5958 5806
+ 425 395
+ 394 5960
+ 403 5961
+ 392 5962
+ 5963 1086
= 5964 5811
+ 55 5963
+ 5966 1090
= 5967 5814
imp 5965 5968
imp 419 5969
+ 447 395
+ 420 5971
+ 409 5972
+ 393 5973
+ 5974 1100
= 5975 8
+ 55 5974
+ 5977 1104
= 5978 457
imp 5976 5979
imp 419 5980
all 5981
+ 468 395
+ 442 5983
+ 425 5984
+ 394 5985
+ 5986 1115
= 5987 8
+ 55 5986
+ 5989 1119
= 5990 230
imp 5988 5991
imp 462 5992
all 5993
all 5994
+ 1126 395
+ 463 5996
+ 447 5997
+ 420 5998
+ 5999 96
= 6000 8
+ 55 5999
+ 6002 492
= 6003 230
imp 6001 6004
imp 462 6005
all 6006
all 6007
all 6008
spec 508 5955 521
spec 6009 1076 6010
spec 5995 54 6011
spec 5982 5806 6012
spec 5970 0 6013
mp 419 6014 527
+ 5954 1075
= 6016 4945
+ 5962 1085
= 6018 4954
+ 55 5962
+ 6020 1152
= 6021 5859
imp 6019 6022
imp 419 6023
+ 5973 1099
= 6025 8
+ 55 5973
+ 6027 1160
= 6028 457
imp 6026 6029
imp 419 6030
all 6031
+ 5985 1114
= 6033 8
+ 55 5985
+ 6035 1169
= 6036 230
imp 6034 6037
imp 462 6038
all 6039
all 6040
+ 5998 96
= 6042 8
+ 55 5998
+ 6044 492
= 6045 230
imp 6043 6046
imp 462 6047
all 6048
all 6049
all 6050
spec 508 5954 521
spec 6051 1075 6052
spec 6041 54 6053
spec 6032 4945 6054
spec 6024 8 6055
mp 419 6056 527
+ 5953 1074
= 6058 397
+ 5961 1084
= 6060 431
+ 51 5961
+ 6062 1197
= 6063 5024
imp 6061 6064
imp 940 6065
+ 5972 1098
= 6067 8
+ 51 5972
+ 6069 1205
= 6070 954
imp 6068 6071
imp 940 6072
all 6073
+ 5984 1113
= 6075 8
+ 51 5984
+ 6077 1214
= 6078 230
imp 6076 6079
imp 959 6080
all 6081
all 6082
+ 5997 96
= 6084 8
+ 51 5997
+ 6086 492
= 6087 230
imp 6085 6088
imp 959 6089
all 6090
all 6091
all 6092
spec 987 5953 988
spec 6093 1074 6094
spec 6083 1 6095
spec 6074 397 6096
spec 6066 20 6097
mp 940 6098 994
+ 5952 1073
= 6100 396
+ 5960 1083
= 6102 421
+ 55 5960
+ 6104 1241
= 6105 630
imp 6103 6106
imp 419 6107
+ 5971 1097
= 6109 8
+ 55 5971
+ 6111 1248
= 6112 457
imp 6110 6113
imp 419 6114
all 6115
+ 5983 1112
= 6117 8
+ 55 5983
+ 6119 1256
= 6120 230
imp 6118 6121
imp 462 6122
all 6123
all 6124
+ 5996 96
= 6126 8
+ 55 5996
+ 6128 492
= 6129 230
imp 6127 6130
imp 462 6131
all 6132
all 6133
all 6134
spec 508 5952 521
spec 6135 1073 6136
spec 6125 54 6137
spec 6116 396 6138
spec 6108 96 6139
mp 419 6140 527
+ 51 395
+ 6142 1279
= 6143 696
imp 695 6144
imp 624 6145
= 6143 457
imp 702 6147
imp 624 6148
all 6149
= 6143 230
imp 702 6151
imp 643 6152
all 6153
all 6154
+ 6142 657
= 6156 230
imp 713 6157
imp 643 6158
all 6159
all 6160
all 6161
spec 673 395 686
spec 6162 1 6163
spec 6155 54 6164
spec 6150 395 6165
spec 6146 111 6166
mp 624 6167 692
mp 695 6168 727
mp 6101 6141 6169
mp 6059 6099 6170
mp 6017 6057 6171
mp 5959 6015 6172
= 5792 5956
+ 391 5963
= 5741 6175
+ 6175 0
= 5742 6177
imp 743 6178
imp 6176 6179
= 5758 8
= 5759 11
imp 1321 6182
imp 6181 6183
all 6184
= 5938 8
+ 5938 20
= 6187 11
imp 200 6188
imp 6186 6189
all 6190
all 6191
spec 207 5792 259
spec 6192 111 6193
spec 6185 5956 6194
spec 6180 1077 6195
= 5741 0
+ 55 1341
+ 6198 3142
+ 1341 3141
= 6200 5955
+ 1350 3147
= 6202 5963
+ 55 1350
+ 6204 3150
= 6205 5966
imp 6203 6206
imp 419 6207
+ 1362 3156
= 6209 8
+ 55 1362
+ 6211 3159
= 6212 457
imp 6210 6213
imp 419 6214
all 6215
+ 1375 3166
= 6217 8
+ 55 1375
+ 6219 3169
= 6220 230
imp 6218 6221
imp 462 6222
all 6223
all 6224
+ 55 1389
+ 6226 492
= 6227 230
imp 1391 6228
imp 462 6229
all 6230
all 6231
all 6232
spec 508 1341 521
spec 6233 3141 6234
spec 6225 54 6235
spec 6216 5955 6236
spec 6208 0 6237
mp 419 6238 527
+ 1070 3140
= 6240 5954
+ 1081 3146
= 6242 5962
+ 1410 3185
= 6244 6020
imp 6243 6245
imp 624 6246
+ 1095 3155
= 6248 8
+ 1418 3192
= 6250 457
imp 6249 6251
imp 624 6252
all 6253
+ 1110 3165
= 6255 8
+ 1427 3200
= 6257 230
imp 6256 6258
imp 643 6259
all 6260
all 6261
spec 1442 3140 1443
spec 6262 54 6263
spec 6254 5954 6264
spec 6247 8 6265
mp 624 6266 692
+ 769 2937
= 6268 5953
+ 781 2944
= 6270 5961
+ 1196 3224
= 6272 6062
imp 6271 6273
imp 940 6274
+ 797 2954
= 6276 8
+ 1204 3231
= 6278 954
imp 6277 6279
imp 940 6280
all 6281
+ 814 2965
= 6283 8
+ 1213 3239
= 6285 230
imp 6284 6286
imp 959 6287
all 6288
all 6289
spec 1230 2937 1231
spec 6290 1 6291
spec 6282 5953 6292
spec 6275 20 6293
mp 940 6294 994
+ 768 768
= 6296 5952
+ 780 780
= 6298 5960
+ 944 3080
= 6300 6104
imp 6299 6301
imp 624 6302
+ 796 796
= 6304 8
+ 952 3085
= 6306 457
imp 6305 6307
imp 624 6308
all 6309
+ 813 813
= 6311 8
+ 963 3091
= 6313 230
imp 6312 6314
imp 643 6315
all 6316
all 6317
spec 2683 768 2684
spec 6318 54 6319
spec 6310 5952 6320
spec 6303 96 6321
mp 624 6322 692
+ 999 999
= 6324 6142
imp 997 6325
imp 940 6326
= 6324 954
imp 1004 6328
imp 940 6329
all 6330
= 6324 230
imp 1004 6332
imp 959 6333
all 6334
all 6335
spec 1530 54 1531
spec 6336 1 6337
spec 6331 395 6338
spec 6327 111 6339
mp 940 6340 994
mp 997 6341 1037
mp 6297 6323 6342
mp 6269 6295 6343
mp 6241 6267 6344
mp 6201 6239 6345
= 147 6198
+ 391 1350
= 9 6348
+ 6348 0
= 5741 6350
imp 1053 6351
imp 6349 6352
= 130 8
= 5758 11
imp 3287 6355
imp 6354 6356
all 6357
+ 341 20
= 6359 11
imp 200 6360
imp 1320 6361
all 6362
all 6363
spec 207 147 259
spec 6364 267 6365
spec 6358 6198 6366
spec 6353 3142 6367
= 9 0
= 1338 0
+ 1342 1780
+ 1341 1779
= 6372 1341
+ 1350 1784
= 6374 1350
+ 1356 1788
= 6376 6204
imp 6375 6377
imp 624 6378
+ 1362 1793
= 6380 8
+ 1368 1797
= 6382 457
imp 6381 6383
imp 624 6384
all 6385
+ 1375 1803
= 6387 8
+ 1381 1807
= 6389 230
imp 6388 6390
imp 643 6391
all 6392
all 6393
spec 2574 1779 2575
spec 6394 54 6395
spec 6386 1341 6396
spec 6379 0 6397
mp 624 6398 692
+ 1410 1836
= 6400 1410
imp 1409 6401
imp 940 6402
+ 1418 1843
= 6404 954
imp 1417 6405
imp 940 6406
all 6407
+ 1427 1851
= 6409 230
imp 1426 6410
imp 959 6411
all 6412
all 6413
spec 4192 1344 4193
spec 6414 1 6415
spec 6408 1070 6416
spec 6403 8 6417
mp 940 6418 994
mp 1407 6419 1539
mp 6373 6399 6420
= 1338 1546
imp 88 6422
imp 1545 6423
spec 1560 0 1561
spec 1559 1342 6425
spec 6424 1780 6426
mp 1543 6427 1619
mp 1906 6428 2252
subst 6370 6371 6198 6421 6429
spec 210 0 259
subst 6369 209 6198 6430 6431
mp 6347 6368 6432
mp 3283 6433 3651
subst 6197 6199 5956 6346 6434
mp 6174 6196 6435
mp 1312 6436 1774
subst 5951 5957 5807 6173 6437
mp 5926 5950 6438
mp 2144 6439 2215
subst 5805 5808 400 5925 6440
refl 5794
law 6442
subst 5804 5794 400 6441 6443
= 5795 400
= 5731 2500
= 5802 2503
imp 2502 6447
imp 6446 6448
= 5756 8
+ 5756 1
= 6451 11
imp 2502 6452
imp 6450 6453
all 6454
= 5779 8
+ 5779 20
= 6457 11
imp 200 6458
imp 6456 6459
all 6460
all 6461
spec 207 5795 259
spec 6462 1 6463
spec 6455 400 6464
spec 6449 2326 6465
= 5731 0
+ 54 5739
+ 54 5730
= 6469 0
= 5739 2531
= 5730 0
= 6469 1546
imp 6472 6473
imp 1545 6474
= 5755 0
+ 54 5755
= 6477 11
imp 6476 6478
imp 1550 6479
all 6480
spec 1560 5739 1561
spec 6481 1342 6482
spec 6475 2531 6483
mp 1543 6484 1619
+ 408 2529
+ 55 6486
+ 6487 1346
+ 6486 1345
= 6489 2530
+ 212 2536
+ 6491 1353
= 6492 2537
+ 55 6491
+ 6494 1357
= 6495 2540
imp 6493 6496
imp 419 6497
+ 403 2546
+ 6499 1365
= 6500 8
+ 55 6499
+ 6502 1369
= 6503 457
imp 6501 6504
imp 419 6505
all 6506
+ 409 2557
+ 6508 1378
= 6509 8
+ 55 6508
+ 6511 1382
= 6512 230
imp 6510 6513
imp 462 6514
all 6515
all 6516
+ 425 2757
+ 6518 96
= 6519 8
+ 55 6518
+ 6521 492
= 6522 230
imp 6520 6523
imp 462 6524
all 6525
all 6526
all 6527
spec 508 6486 521
spec 6528 1345 6529
spec 6517 54 6530
spec 6507 2530 6531
spec 6498 0 6532
mp 419 6533 527
+ 51 2536
+ 6535 1411
= 6536 2585
imp 2778 6537
imp 624 6538
+ 51 2546
+ 6540 1419
= 6541 457
imp 2784 6542
imp 624 6543
all 6544
+ 51 2557
+ 6546 1428
= 6547 230
imp 2791 6548
imp 643 6549
all 6550
all 6551
+ 51 2757
+ 6553 657
= 6554 230
imp 2799 6555
imp 643 6556
all 6557
all 6558
all 6559
spec 673 2529 686
spec 6560 1344 6561
spec 6552 54 6562
spec 6545 2529 6563
spec 6539 8 6564
mp 624 6565 692
mp 2776 6566 2910
mp 6490 6534 6567
= 5738 6487
+ 391 6491
= 5729 6570
+ 6570 0
= 5730 6572
imp 200 6573
imp 6571 6574
= 5754 8
= 5755 11
imp 1551 6577
imp 6576 6578
all 6579
= 5777 8
+ 5777 20
= 6582 11
imp 200 6583
imp 6581 6584
all 6585
all 6586
spec 207 5738 259
spec 6587 8 6588
spec 6580 6487 6589
spec 6575 1346 6590
= 5729 0
+ 393 1073
+ 212 6593
+ 408 6594
+ 51 6595
+ 6596 772
+ 6595 771
= 6598 6486
+ 394 1083
+ 403 6600
+ 212 6601
+ 6602 783
= 6603 6491
+ 51 6602
+ 6605 787
= 6606 6494
imp 6604 6607
imp 624 6608
+ 420 1097
+ 409 6610
+ 403 6611
+ 6612 799
= 6613 8
+ 51 6612
+ 6615 803
= 6616 457
imp 6614 6617
imp 624 6618
all 6619
+ 442 1112
+ 425 6621
+ 409 6622
+ 6623 816
= 6624 8
+ 51 6623
+ 6626 820
= 6627 230
imp 6625 6628
imp 643 6629
all 6630
all 6631
+ 463 4621
+ 447 6633
+ 425 6634
+ 6635 96
= 6636 8
+ 51 6635
+ 6638 657
= 6639 230
imp 6637 6640
imp 643 6641
all 6642
all 6643
all 6644
spec 673 6595 686
spec 6645 771 6646
spec 6632 54 6647
spec 6620 6486 6648
spec 6609 0 6649
mp 624 6650 692
+ 6594 770
= 6652 2529
+ 6601 782
= 6654 2536
+ 51 6601
+ 6656 852
= 6657 6535
imp 6655 6658
imp 940 6659
+ 6611 798
= 6661 8
+ 51 6611
+ 6663 860
= 6664 954
imp 6662 6665
imp 940 6666
all 6667
+ 6622 815
= 6669 8
+ 51 6622
+ 6671 869
= 6672 230
imp 6670 6673
imp 959 6674
all 6675
all 6676
+ 6634 96
= 6678 8
+ 51 6634
+ 6680 492
= 6681 230
imp 6679 6682
imp 959 6683
all 6684
all 6685
all 6686
spec 987 6594 988
spec 6687 770 6688
spec 6677 1 6689
spec 6668 2529 6690
spec 6660 8 6691
mp 940 6692 994
+ 6593 769
= 6694 2528
+ 6600 781
= 6696 2535
+ 51 6600
+ 6698 897
= 6699 2616
imp 6697 6700
imp 624 6701
+ 6610 797
= 6703 8
+ 51 6610
+ 6705 905
= 6706 457
imp 6704 6707
imp 624 6708
all 6709
+ 6621 814
= 6711 8
+ 51 6621
+ 6713 914
= 6714 230
imp 6712 6715
imp 643 6716
all 6717
all 6718
+ 6633 96
= 6720 8
+ 51 6633
+ 6722 657
= 6723 230
imp 6721 6724
imp 643 6725
all 6726
all 6727
all 6728
spec 673 6593 686
spec 6729 769 6730
spec 6719 54 6731
spec 6710 2528 6732
spec 6702 20 6733
mp 624 6734 692
+ 55 1083
+ 6736 944
= 6737 2655
imp 4722 6738
imp 419 6739
+ 55 1097
+ 6741 952
= 6742 457
imp 4728 6743
imp 419 6744
all 6745
+ 55 1112
+ 6747 963
= 6748 230
imp 4735 6749
imp 462 6750
all 6751
all 6752
+ 55 4621
+ 6754 492
= 6755 230
imp 4743 6756
imp 462 6757
all 6758
all 6759
all 6760
spec 508 1073 521
spec 6761 768 6762
spec 6753 54 6763
spec 6746 763 6764
spec 6740 96 6765
mp 419 6766 527
mp 4720 6767 4784
mp 6695 6735 6768
mp 6653 6693 6769
mp 6599 6651 6770
= 5737 6596
+ 408 6602
= 5728 6773
+ 6773 0
= 5729 6775
imp 1047 6776
imp 6774 6777
= 5753 8
= 5754 11
imp 1053 6780
imp 6779 6781
all 6782
= 5776 8
+ 5776 20
= 6785 11
imp 200 6786
imp 6784 6787
all 6788
all 6789
spec 207 5737 259
spec 6790 283 6791
spec 6783 6596 6792
spec 6778 772 6793
= 5728 0
+ 414 1077
+ 413 1076
= 6797 6595
+ 429 1086
= 6799 6602
+ 436 1090
= 6801 6605
imp 6800 6802
imp 940 6803
+ 451 1100
= 6805 8
+ 455 1104
= 6807 954
imp 6806 6808
imp 940 6809
all 6810
+ 472 1115
= 6812 8
+ 476 1119
= 6814 230
imp 6813 6815
imp 959 6816
all 6817
all 6818
spec 3508 1076 3509
spec 6819 1 6820
spec 6811 6595 6821
spec 6804 0 6822
mp 940 6823 994
+ 412 1075
= 6825 6594
+ 428 1085
= 6827 6601
+ 534 1152
= 6829 6656
imp 6828 6830
imp 940 6831
+ 450 1099
= 6833 8
+ 543 1160
= 6835 954
imp 6834 6836
imp 940 6837
all 6838
+ 471 1114
= 6840 8
+ 552 1169
= 6842 230
imp 6841 6843
imp 959 6844
all 6845
all 6846
spec 3547 1075 3548
spec 6847 1 6848
spec 6839 6594 6849
spec 6832 8 6850
mp 940 6851 994
+ 411 1074
= 6853 6593
+ 427 1084
= 6855 6600
+ 580 1197
= 6857 6698
imp 6856 6858
imp 940 6859
+ 449 1098
= 6861 8
+ 589 1205
= 6863 954
imp 6862 6864
imp 940 6865
all 6866
+ 470 1113
= 6868 8
+ 598 1214
= 6870 230
imp 6869 6871
imp 959 6872
all 6873
all 6874
spec 3586 1074 3587
spec 6875 1 6876
spec 6867 6593 6877
spec 6860 20 6878
mp 940 6879 994
+ 410 1073
= 6881 1073
+ 426 1083
= 6883 1083
+ 628 1241
= 6885 6736
imp 6884 6886
imp 419 6887
+ 448 1097
= 6889 8
+ 637 1248
= 6891 457
imp 6890 6892
imp 419 6893
all 6894
+ 469 1112
= 6896 8
+ 647 1256
= 6898 230
imp 6897 6899
imp 462 6900
all 6901
all 6902
spec 3615 1073 3616
spec 6903 54 6904
spec 6895 1073 6905
spec 6888 96 6906
mp 419 6907 527
+ 697 1279
= 6909 1279
imp 940 6910
imp 624 6911
= 939 8
= 6909 457
imp 6913 6914
imp 624 6915
all 6916
= 6909 230
imp 6913 6918
imp 643 6919
all 6920
all 6921
+ 697 657
= 6923 230
imp 2125 6924
imp 643 6925
all 6926
all 6927
all 6928
spec 673 1 686
spec 6929 1 6930
spec 6922 54 6931
spec 6917 1 6932
spec 6912 111 6933
mp 624 6934 692
mp 940 6935 994
mp 6882 6908 6936
mp 6854 6880 6937
mp 6826 6852 6938
mp 6798 6824 6939
= 5728 3627
imp 743 6941
imp 3626 6942
= 5753 11
imp 1321 6944
imp 2156 6945
all 6946
spec 3641 111 3642
spec 6947 414 6948
spec 6943 1077 6949
mp 733 6950 2320
mp 1312 6951 1774
subst 6795 6796 6596 6940 6952
mp 6772 6794 6953
mp 1043 6954 2254
subst 6592 6597 6487 6771 6955
mp 6569 6591 6956
mp 1542 6957 1697
subst 6472 6488 2531 6568 6958
mp 6471 6485 6959
subst 6470 2532 400 2712 6960
spec 210 5739 259
subst 6467 6468 400 6961 6962
mp 6445 6466 6963
mp 2498 6964 3696
subst 5803 2327 400 2497 6965
subst 5803 400 5794 6444 6966
mp 5800 5801 6967
intro 6968
mp 5752 5798 6969
+ 5742 0
= 6971 5729
imp 6972 83
all 6973
imp 6974 83
+ 5759 0
= 6976 5754
imp 6977 83
all 6978
imp 6979 83
+ 5754 8
= 5765 6981
imp 6982 83
all 6983
imp 6984 83
imp 294 6985
imp 6980 6986
+ 5939 0
= 6988 5777
imp 6989 83
all 6990
imp 6991 83
+ 5941 0
+ 5777 8
= 6993 6994
imp 6995 83
all 6996
imp 6997 83
imp 92 6998
imp 6992 6999
all 7000
+ 363 54
+ 7002 220
+ 748 7003
+ 7004 483
+ 7005 0
= 7006 96
imp 7007 83
all 7008
imp 7009 83
+ 7005 20
+ 7011 0
= 7012 119
imp 7013 83
all 7014
imp 7015 83
imp 92 7016
imp 7010 7017
all 7018
all 7019
spec 128 5793 259
spec 7020 5738 7021
spec 7001 20 7022
spec 6987 8 7023
= 270 267
imp 7025 83
all 7026
imp 7027 83
+ 5741 0
= 7029 5728
imp 7030 83
all 7031
imp 7032 83
+ 5758 0
= 7034 5753
imp 7035 83
all 7036
imp 7037 83
+ 5753 8
= 6976 7039
imp 7040 83
all 7041
imp 7042 83
imp 3829 7043
imp 7038 7044
+ 5938 0
= 7046 5776
imp 7047 83
all 7048
imp 7049 83
+ 6187 0
+ 5776 8
= 7051 7052
imp 7053 83
all 7054
imp 7055 83
imp 92 7056
imp 7050 7057
all 7058
+ 7004 0
= 7060 96
imp 7061 83
all 7062
imp 7063 83
+ 7004 20
+ 7065 0
= 7066 119
imp 7067 83
all 7068
imp 7069 83
imp 92 7070
imp 7064 7071
all 7072
all 7073
spec 128 5792 259
spec 7074 5737 7075
spec 7059 111 7076
spec 7045 283 7077
= 3771 220
imp 7079 83
all 7080
imp 7081 83
= 131 220
imp 7083 83
all 7084
imp 7085 83
+ 335 0
= 7087 8
imp 7088 83
all 7089
imp 7090 83
= 7034 3843
imp 7092 83
all 7093
imp 7094 83
imp 7091 7095
imp 7086 7096
= 3820 219
imp 7098 83
all 7099
imp 7100 83
+ 6359 0
= 7102 4831
imp 7103 83
all 7104
imp 7105 83
imp 92 7106
imp 7101 7107
all 7108
= 3837 96
imp 7110 83
all 7111
imp 7112 83
= 3842 119
imp 7114 83
all 7115
imp 7116 83
imp 92 7117
imp 7113 7118
all 7119
all 7120
spec 128 147 259
spec 7121 96 7122
spec 7109 267 7123
spec 7097 111 7124
mp 252 7125 259
imp 1053 7091
spec 94 267 259
spec 7127 111 7128
mp 268 7129 259
mp 7082 7126 7130
mp 7033 7078 7131
= 111 283
spec 3872 283 3873
= 0 267
refl 283
law 7136
subst 7135 283 111 259 7137
mp 7133 7134 7138
mp 7028 7132 7139
mp 6975 7024 7140
mp 101 7141 259
mp 5748 6970 7142
mp 5736 5740 7143
intro 7144
mp 5724 5727 7145
intro 7146
mp 284 7147 4874
intro 7148
mp 268 7149 5684
intro 7150
mp 290 7151 5694
intro 7152
mp 285 7153 5702
intro 7154
mp 276 7155 5712
intro 7156
mp 269 7157 5720
intro 7158
mp 257 5723 7159
intro 7160
intro 7161
imp 5688 83
= 261 219
imp 7164 83
all 7165
imp 7166 83
imp 7167 278
= 3825 260
imp 7169 83
all 7170
imp 7171 83
imp 7172 145
imp 7173 83
imp 7168 7174
imp 7175 83
imp 7176 3909
= 28 363
imp 7178 83
all 7179
imp 7180 83
imp 7181 3906
+ 363 0
= 7183 20
imp 7184 83
all 7185
imp 7186 83
imp 7187 145
imp 7188 83
imp 7182 7189
imp 7190 83
= 11 363
imp 7192 83
all 7193
imp 7194 83
imp 7191 7195
all 7196
spec 186 111 259
spec 7197 282 7198
spec 7177 0 7199
mp 7163 7200 259
mp 248 7162 7201
intro 7202
imp 5706 83
+ 334 0
= 7205 219
imp 7206 83
all 7207
imp 7208 83
imp 7209 262
= 3825 334
imp 7211 83
all 7212
imp 7213 83
imp 7214 145
imp 7215 83
imp 7210 7216
imp 7217 83
imp 7218 3909
spec 7197 266 7198
spec 7219 8 7220
mp 7204 7221 259
mp 244 7203 7222
intro 7223
intro 7224
intro 7225
intro 7226
gen 7227
gen 7228
gen 7229
gen 7230
gen 7231
intro 7232
* 363 8
+ 7234 220
* 219 8
+ 7236 111
+ 7235 7237
= 7238 0
* 221 0
+ 7240 223
+ 363 219
* 7242 8
+ 220 111
+ 7243 7244
= 7245 0
+ 70 223
* 96 8
+ 7248 7244
+ 7248 0
= 7249 7250
refl 7247
law 7252
subst 7251 223 8 259 7253
+ 64 7244
= 7245 7255
refl 7241
law 7257
subst 7256 221 20 259 7258
subst 7246 7247 230 7254 7259
* 0 220
* 0 219
+ 7262 5737
+ 7261 7263
= 0 7245
+ 7261 7262
+ 7266 5737
* 8 219
* 8 363
+ 7268 7269
+ 7270 0
+ 7269 0
+ 7268 7272
= 7271 7273
* 20 363
+ 7275 8
+ 7276 0
+ 7275 11
= 7277 7278
all 7279
spec 26 7261 259
spec 7280 7262 7281
spec 7274 5737 7282
+ 7266 223
+ 7270 7244
= 7285 7271
+ 0 220
= 270 7287
spec 18 111 259
spec 7288 96 7289
refl 7284
law 7291
subst 7286 223 5737 7290 7292
+ 0 7244
= 7245 7294
= 7243 0
* 5753 0
* 5776 8
= 7298 0
+ 227 225
+ 7236 7234
= 7301 0
+ 7261 225
+ 7268 7234
+ 7268 0
= 7304 7305
* 363 0
* 0 363
= 7307 7308
spec 66 219 259
spec 7309 0 7310
refl 7303
law 7312
subst 7306 225 7262 7311 7313
+ 0 7234
= 7301 7315
= 225 7262
spec 66 220 259
spec 7317 0 7318
refl 7300
law 7320
subst 7316 227 7261 7319 7321
subst 7302 7303 7266 7314 7322
* 5776 0
+ 225 7307
= 7324 7325
* 4842 0
+ 7307 59
= 7327 7328
all 7329
spec 80 220 259
spec 7330 219 7331
spec 7326 0 7332
subst 7299 7300 7266 7323 7333
= 7243 64
+ 0 363
= 7183 7336
spec 18 219 259
spec 7337 220 7338
refl 7240
law 7340
subst 7335 221 5753 7339 7341
subst 7296 7297 7266 7334 7342
subst 7295 7240 7266 7343 7258
subst 7246 7284 7267 7293 7344
subst 7246 7267 7264 7283 7345
subst 7265 7241 7264 7346 7258
+ 7262 111
+ 7261 96
+ 7348 7349
+ 7269 220
+ 7268 111
+ 7351 7352
= 7353 0
+ 7261 5737
+ 7262 7355
+ 7269 7305
= 7357 7273
* 20 483
+ 7359 11
+ 7359 0
+ 8 7361
= 7360 7362
all 7363
spec 37 7262 259
spec 7364 7261 7365
spec 7358 5737 7366
+ 111 7349
+ 7262 7368
+ 220 7352
+ 7269 7370
= 7371 7272
= 7370 0
+ 7261 223
+ 7268 7244
= 7375 7305
refl 7374
law 7377
subst 7376 223 5737 7290 7378
+ 220 7305
+ 7268 270
= 7380 7381
+ 219 11
+ 8 3825
= 7383 7384
all 7385
spec 37 111 259
spec 7386 7261 7387
spec 7382 96 7388
subst 7373 7374 7355 7379 7389
refl 7369
law 7391
subst 7372 7368 7355 7390 7392
+ 7351 0
+ 7269 270
= 7394 7395
+ 7359 8
+ 7397 0
= 7398 7360
all 7399
spec 26 7262 259
spec 7400 111 7401
spec 7396 7349 7402
subst 7354 7369 7356 7393 7403
subst 7354 7356 7264 7367 7404
+ 7348 228
+ 7351 7237
= 7407 7394
+ 0 111
= 7237 7409
refl 228
law 7411
subst 7410 227 7261 7319 7412
refl 7406
law 7414
subst 7408 228 7349 7413 7415
+ 0 7237
= 7238 7417
= 7235 7287
refl 226
law 7420
subst 7419 225 7262 7311 7421
refl 229
law 7423
subst 7418 226 7348 7422 7424
subst 7239 7406 7350 7416 7425
subst 7239 7350 7264 7405 7426
subst 7239 7264 7241 7347 7427
subst 7239 7241 230 7260 7428
intro 7429
intro 7430
gen 7431
gen 7432
gen 7433
gen 7434
gen 7435
gen 7436
gen 7437
mp 240 7233 7438
intro 7439
+ 403 8
= 0 7441
= 7441 0
spec 6 0 259
= 7441 16
refl 213
law 7446
subst 7445 212 1 1669 7447
subst 7443 5 0 7444 7448
subst 7442 213 0 7449 7447
subst 200 0 213 7450 259
intro 7451
gen 7452
gen 7453
gen 7454
mp 218 7440 7455
intro 7456
+ 0 54
spec 18 0 259
spec 17 54 7459
+ 8 54
= 0 7461
= 7461 0
s 2
s 1630
= 7465 147
refl 7464
law 7467
subst 7466 2 0 2224 7468
addS 0 1
law 7470
subst 7463 7464 147 7469 7471
refl 7458
law 7473
subst 7462 7458 147 7472 7474
subst 6369 7458 209 7460 7475
gen 7476
mp 211 7457 7477
intro 7478
= 223 0
+ 8 20
+ 20 96
= 7482 28
refl 7481
law 7484
subst 7483 20 0 259 7485
+ 0 96
= 223 7487
refl 201
law 7489
subst 7488 96 8 259 7490
subst 7480 7481 11 7486 7491
intro 7492
intro 7493
gen 7494
gen 7495
gen 7496
gen 7497
mp 208 7479 7498
intro 7499
imp 158 83
spec 193 0 259
spec 192 8 7502
mp 7501 7503 259
mp 166 259 7504
intro 7505
dne 7506
intro 7507
gen 7508
gen 7509
mp 198 7500 7510
intro 7511
= 0 8
imp 7513 83
spec 169 0 259
spec 168 8 7515
imp 105 83
imp 7517 183
spec 160 8 259
spec 7518 0 7519
mp 154 7520 259
mp 158 7516 7521
imp 200 105
spec 94 8 259
spec 7523 0 7524
refl 0
law 7526
subst 7513 0 8 259 7527
mp 88 7525 7528
mp 92 259 7529
intro 7530
mp 7514 7522 7531
intro 7532
gen 7533
gen 7534
mp 194 7512 7535
intro 7536
= 16 20
spec 181 8 259
= 7481 0
mp 175 259 259
intro 7541
intro 7542
mp 178 259 7543
intro 7544
dne 7545
= 11 111
imp 7547 83
all 7548
imp 7549 83
imp 295 7550
spec 160 20 259
spec 7551 8 7552
mp 5724 7553 259
mp 174 7546 7554
spec 17 8 7459
subst 7540 11 20 7555 7556
mp 7538 7539 7557
intro 7558
mp 183 259 7559
intro 7560
mp 176 259 259
intro 7562
intro 7563
mp 178 259 7564
intro 7565
dne 7566
mp 101 7567 259
subst 7513 0 1 7568 7527
spec 86 20 259
subst 7550 1 0 7569 7570
mp 183 259 7571
intro 7572
mp 5724 7561 7573
intro 7574
dne 7575
intro 7576
gen 7577
gen 7578
gen 7579
mp 187 7537 7580
intro 7581
= 3820 20
imp 7583 83
all 7584
imp 7585 83
spec 152 0 259
mp 146 7587 259
spec 7111 0 259
+ 748 8
= 7590 0
= 0 96
= 0 117
refl 119
law 7594
subst 7593 119 20 259 7595
refl 20
law 7597
subst 7592 20 119 7596 7598
= 7590 112
= 0 20
refl 8
law 7602
subst 7601 8 147 259 7603
+ 54 7487
+ 96 147
+ 111 9
= 0 7607
= 7607 0
+ 96 209
+ 111 1338
= 7611 0
+ 54 97
+ 54 3830
= 7614 209
= 112 7409
spec 18 96 259
spec 7616 0 7617
refl 7613
law 7619
subst 7615 97 7487 7618 7620
+ 111 209
+ 54 112
= 7622 7623
+ 220 11
+ 8 270
= 7625 7626
all 7627
spec 37 96 259
spec 7628 54 7629
spec 7624 0 7630
subst 7612 7613 7605 7621 7631
= 7607 112
refl 7606
law 7634
subst 7633 147 209 7476 7635
subst 7609 7610 7605 7632 7636
subst 7608 7606 7605 7637 7635
+ 1014 0
+ 4225 8
= 7640 0
+ 4225 0
= 7642 7623
+ 1338 0
+ 54 11
= 7644 7645
all 7646
spec 26 54 259
spec 7647 96 7648
spec 7643 0 7649
subst 7641 7613 7605 7621 7650
= 7590 16
spec 7616 54 7617
= 0 260
s 2274
s 1724
= 7656 147
refl 7655
law 7658
subst 7657 2274 96 2276 7659
addS 96 1
law 7661
subst 3471 7655 341 7660 7662
refl 266
law 7664
subst 7654 266 341 7663 7665
subst 5091 266 1014 7653 7666
refl 3820
law 7668
subst 7652 341 1014 7667 7669
subst 7591 7639 7605 7651 7670
subst 7591 7605 7606 7638 7671
subst 7600 147 8 7604 7672
subst 7591 119 20 7599 7673
mp 7583 7589 7674
intro 7675
mp 7113 259 7676
intro 7677
gen 7678
mp 150 7588 7679
intro 7680
dne 7681
mp 7586 259 7682
intro 7683
= 96 97
subst 7513 0 1 259 7527
= 0 2274
refl 2179
law 7688
subst 7687 2179 20 2181 7689
subst 7685 1 0 7686 7690
subst 1551 28 8 259 7691
mp 40 259 7692
intro 7693
dne 7694
mp 7586 259 7695
intro 7696
mp 146 7684 7697
intro 7698
dne 7699
mp 7586 259 7700
intro 7701
gen 7702
mp 91 259 7703
intro 7704
dne 7705
intro 7706
intro 7707
gen 7708
gen 7709
mp 170 7582 7710
intro 7711
= 11 130
imp 7713 83
all 7714
imp 7715 83
imp 195 7716
all 7717
imp 160 7718
all 7719
imp 86 83
= 11 1
imp 7722 83
all 7723
imp 7724 83
imp 7721 7725
all 7726
ind 160
spec 86 0 259
mp 86 259 7729
intro 7730
dne 7731
intro 7732
gen 7733
mp 7727 7728 7734
= 28 341
imp 7736 83
all 7737
imp 7738 83
= 11 748
imp 7740 83
all 7741
imp 7742 83
spec 137 0 259
spec 136 20 7744
spec 7551 0 259
= 3837 8
imp 7747 83
all 7748
imp 7749 83
= 3837 9
imp 7751 83
all 7752
imp 7753 83
imp 294 7754
spec 137 20 259
spec 7755 0 7756
mp 105 7757 259
subst 7750 147 8 7604 7758
mp 7586 259 7759
intro 7760
mp 7517 7746 7761
mp 183 7745 7762
subst 7743 147 8 7604 7763
mp 7739 259 7764
intro 7765
gen 7766
mp 150 7588 7767
intro 7768
dne 7769
mp 7716 259 7770
intro 7771
= 11 341
imp 7773 83
all 7774
imp 7775 83
spec 86 9 259
subst 7776 1 0 7686 7777
mp 7716 259 7778
intro 7779
mp 146 7772 7780
intro 7781
dne 7782
intro 7783
gen 7784
intro 7785
gen 7786
mp 7720 7735 7787
mp 161 7712 7788
intro 7789
= 147 1
imp 7791 83
= 9 147
imp 7793 83
all 7794
imp 7795 83
imp 7792 7796
imp 152 7797
all 7798
imp 3685 83
= 1 147
imp 7801 83
all 7802
imp 7803 83
imp 7800 7804
ind 152
mp 3685 259 3691
intro 7807
dne 7808
intro 7809
mp 7805 7806 7810
= 147 147
spec 7794 0 259
refl 147
law 7814
mp 7812 7813 7815
intro 7816
intro 7817
intro 7818
gen 7819
mp 7799 7811 7820
mp 153 7790 7821
intro 7822
nz 0
law 7824
+ 8 147
= 7826 1630
+ 0 9
= 7828 2
= 9 1
imp 7829 7830
+ 0 130
= 7832 16
imp 7833 6354
all 7834
spec 49 147 259
spec 7835 1 7836
spec 7831 8 7837
+ 20 9
= 7839 0
+ 130 8
= 7841 0
= 0 2179
refl 1630
law 7844
subst 7843 1630 8 1632 7845
subst 7842 8 1630 7846 259
+ 54 16
= 0 7841
+ 1339 8
= 7850 0
+ 54 21
= 7852 209
= 28 45
spec 18 8 259
spec 7854 0 7855
refl 7645
law 7857
subst 7853 11 16 7856 7858
+ 1339 0
+ 54 28
= 7860 7861
spec 7647 8 7648
spec 7862 0 7863
subst 7851 7645 7848 7859 7864
= 7841 16
spec 7854 54 7855
= 0 282
= 282 0
s 2179
= 7870 147
refl 7465
law 7872
subst 7871 1630 8 1632 7873
addS 8 1
law 7875
subst 7869 7465 9 7874 7876
refl 7461
law 7878
subst 7868 7461 9 7877 7879
subst 1337 7461 1338 7867 7880
refl 10
law 7882
subst 7866 9 1338 7881 7883
subst 7842 7644 7848 7865 7884
subst 7849 10 7848 7885 7883
+ 8 209
+ 20 1338
= 7888 0
+ 20 209
= 7890 7861
+ 96 11
+ 8 97
= 7892 7893
all 7894
spec 37 8 259
spec 7895 54 7896
spec 7891 0 7897
subst 7889 7645 7848 7859 7898
= 7839 28
refl 7826
law 7901
subst 7900 147 209 7476 7902
subst 7840 7887 7848 7899 7903
subst 7840 7848 10 7886 7904
subst 7840 10 1630 7847 7905
mp 7827 7838 7906
mp 7791 7825 7907
mp 83 259 7908
intro 7909
gen 7910
mp 141 259 7911
intro 7912
dne 7913
intro 7914
gen 7915
mp 144 7823 7916
intro 7917
= 3820 130
imp 7919 83
all 7920
imp 7921 83
spec 7920 0 259
+ 341 8
= 7924 147
= 0 119
refl 28
law 7927
subst 7926 28 8 259 7928
subst 7601 8 28 7929 7603
= 7924 0
+ 54 45
s 28
s 119
= 0 7934
= 7934 0
+ 45 54
+ 8 96
+ 7938 54
= 7939 0
+ 0 1339
= 7887 7645
spec 37 0 259
spec 36 54 7943
spec 7942 20 7944
+ 0 282
+ 8 266
= 7947 11
= 97 7487
spec 18 20 259
spec 7949 54 7950
refl 7946
law 7952
subst 7948 282 1339 7951 7953
+ 7938 0
= 7955 7893
spec 26 0 259
spec 25 20 7957
spec 7956 54 7958
subst 7940 7946 7941 7954 7959
subst 7940 7941 7932 7945 7960
s 45
= 0 7939
+ 45 1
s 7964
+ 7938 1
s 7966
= 7967 147
add0 45
law 7969
refl 7965
law 7971
subst 7968 7964 45 7970 7972
addS 45 1
law 7974
subst 7940 7965 7962 7973 7975
refl 7937
law 7977
subst 7963 7937 7962 7976 7978
= 7934 147
spec 7949 0 7950
refl 7933
law 7982
subst 7980 28 45 7981 7983
subst 7936 7962 7937 7979 7984
subst 7936 7937 7932 7961 7985
subst 7935 7933 7932 7986 7983
+ 1014 8
= 7988 0
+ 54 119
= 7990 209
refl 7861
law 7992
subst 7991 28 45 7981 7993
= 7639 7613
spec 7647 20 7648
spec 7995 0 7996
subst 7989 7861 7932 7994 7997
= 7924 16
= 0 266
= 7655 147
refl 7870
law 8002
subst 8001 2179 20 2181 8003
addS 20 1
law 8005
subst 1930 7870 130 8004 8006
refl 282
law 8008
subst 8000 282 130 8007 8009
subst 4132 282 1339 7951 8010
refl 131
law 8012
subst 7999 130 1339 8011 8013
subst 7931 7860 7932 7998 8014
subst 7931 7932 7933 7987 8015
subst 7925 28 8 7930 8016
mp 132 7923 8017
intro 8018
mp 7922 259 8019
intro 8020
gen 8021
mp 91 259 8022
intro 8023
dne 8024
intro 8025
gen 8026
gen 8027
mp 138 7918 8028
intro 8029
+ 220 96
+ 8031 0
= 8032 117
imp 8033 83
all 8034
imp 8035 83
+ 219 111
+ 8037 0
= 8038 8031
imp 8039 83
all 8040
imp 8041 83
+ 8031 11
= 8043 117
spec 8040 11 259
+ 8037 21
= 8046 7487
= 0 220
= 0 3636
refl 3843
law 8050
subst 8049 3843 111 259 8051
refl 111
law 8053
subst 8048 111 3843 8052 8054
+ 3636 0
= 8046 8056
= 0 3830
refl 97
law 8059
subst 8058 97 20 259 8060
subst 7592 20 97 8061 7598
= 8046 0
+ 96 220
+ 8 8064
+ 0 8065
+ 3843 97
+ 3636 3830
= 0 8068
= 8068 0
+ 8 220
+ 8071 7487
+ 20 219
+ 8 111
+ 8073 8074
= 8075 0
+ 0 8064
+ 8 8077
spec 7895 0 7896
spec 35 8064 8079
+ 220 7487
+ 8 8081
+ 219 8074
+ 20 8083
= 8084 28
= 8083 0
+ 0 8031
+ 8 8037
= 8088 11
+ 0 219
= 3825 8090
spec 18 220 259
spec 8091 96 8092
refl 8087
law 8094
subst 8089 8031 8064 8093 8095
+ 363 11
+ 8 7183
= 8097 8098
all 8099
spec 37 220 259
spec 8100 0 8101
spec 7385 96 8102
subst 8086 8087 8077 8096 8103
refl 8082
law 8105
subst 8085 8081 8077 8104 8106
+ 8073 0
+ 20 3825
= 8108 8109
+ 119 0
= 8111 7892
all 8112
spec 26 8 259
spec 8113 220 8114
spec 8110 7487 8115
subst 8076 8082 8078 8107 8116
subst 8076 8078 8066 8080 8117
+ 8071 97
+ 8073 3830
= 8120 8108
refl 8119
law 8122
subst 8121 97 7487 7618 8123
+ 0 3830
= 8068 8125
spec 8091 8 8092
refl 8067
law 8128
subst 8126 3843 8071 8127 8129
subst 8070 8119 8072 8124 8130
subst 8070 8072 8066 8118 8131
subst 8069 8067 8066 8132 8129
+ 8064 16
+ 111 219
+ 8135 7481
= 8136 0
+ 0 8071
+ 96 8138
+ 8 8073
+ 111 8140
= 8141 0
+ 96 8071
+ 0 8143
+ 111 8073
+ 8 8145
= 8146 11
+ 111 28
+ 20 112
= 8148 8149
spec 7628 8 7629
spec 8150 220 8151
refl 8144
law 8153
subst 8147 8143 8065 8152 8154
+ 111 11
+ 8 112
= 8156 8157
spec 7628 0 7629
spec 8158 8071 8159
subst 8142 8144 8066 8155 8160
+ 220 16
+ 96 8162
+ 219 7481
+ 111 8164
= 8165 112
= 8164 0
+ 0 3843
+ 8 3636
= 8169 11
refl 8168
law 8171
subst 8170 3843 8071 8127 8172
spec 7385 8 8102
subst 8167 8168 8138 8173 8174
refl 8163
law 8176
subst 8166 8162 8138 8175 8177
+ 8135 0
+ 111 3825
= 8179 8180
+ 3843 0
= 8182 7625
all 8183
spec 26 96 259
spec 8184 220 8185
spec 8181 16 8186
subst 8137 8163 8139 8178 8187
subst 8137 8139 8066 8161 8188
+ 8064 11
+ 8135 21
= 8191 8179
refl 8190
law 8193
subst 8192 11 16 7856 8194
+ 0 21
= 8046 8196
refl 8043
law 8198
subst 8197 8031 8064 8093 8199
subst 8063 8190 8134 8195 8200
subst 8063 8134 8066 8189 8201
subst 8063 8066 8067 8133 8202
subst 8057 97 20 8062 8203
subst 8047 3843 111 8055 8204
mp 8044 8045 8205
intro 8206
mp 8042 259 8207
intro 8208
gen 8209
mp 100 259 8210
intro 8211
dne 8212
mp 8036 259 8213
intro 8214
gen 8215
mp 115 259 8216
intro 8217
dne 8218
intro 8219
intro 8220
gen 8221
gen 8222
gen 8223
gen 8224
mp 129 8030 8225
intro 8226
= 112 20
imp 8228 83
all 8229
imp 8230 83
= 270 96
imp 8232 83
all 8233
imp 8234 83
= 8156 20
spec 8233 11 259
+ 220 21
= 8238 0
= 8238 16
= 0 111
= 0 2157
refl 3830
law 8243
subst 8242 3830 96 259 8244
refl 96
law 8246
subst 8241 96 3830 8245 8247
+ 0 8074
+ 3830 0
+ 2157 8
= 0 8251
= 8251 0
+ 8074 0
+ 20 220
+ 8255 8
= 8256 0
+ 8 7409
spec 35 111 8079
+ 20 3843
= 8260 28
spec 7288 0 7289
refl 8157
law 8263
subst 8261 112 7409 8262 8264
+ 8255 0
+ 20 270
= 8266 8267
spec 8113 111 8114
spec 8268 0 8269
subst 8257 8157 8258 8265 8270
subst 8257 8258 8249 8259 8271
= 8251 16
spec 7288 8 7289
refl 8250
law 8275
subst 8273 3830 8074 8274 8276
subst 8253 8254 8249 8272 8277
subst 8252 8250 8249 8278 8276
+ 111 16
+ 220 7481
= 8281 0
+ 8 2157
= 8283 11
refl 8125
law 8285
subst 8284 3830 8074 8274 8286
spec 7386 0 7387
spec 7627 8 8288
subst 8282 8125 8249 8287 8289
= 8238 270
refl 8156
law 8292
subst 8291 11 16 7856 8293
subst 8239 8280 8249 8290 8294
subst 8239 8249 8250 8279 8295
subst 8240 3830 96 8248 8296
subst 8239 97 20 8062 8297
mp 8236 8237 8298
intro 8299
mp 8235 259 8300
intro 8301
gen 8302
mp 100 259 8303
intro 8304
dne 8305
mp 8231 259 8306
intro 8307
gen 8308
mp 100 259 8309
intro 8310
dne 8311
intro 8312
intro 8313
gen 8314
gen 8315
gen 8316
mp 110 8227 8317
intro 8318
= 1630 0
spec 90 1 259
= 2179 0
subst 8322 8 0 259 1632
mp 8320 8321 8323
intro 8324
intro 8325
gen 8326
gen 8327
mp 95 8319 8328
intro 8329
spec 84 0 259
mp 6 8331 7444
intro 8332
gen 8333
mp 87 8330 8334
intro 8335
* 201 8
= 8337 0
* 0 21
* 8 201
= 8340 0
* 0 20
+ 8342 64
* 8 96
* 8 20
+ 8344 8345
= 8346 0
+ 70 64
+ 7248 8345
= 8349 7250
spec 66 0 259
spec 65 8 8351
refl 8348
law 8353
subst 8350 64 59 8352 8354
+ 0 8345
= 8346 8356
spec 65 20 8351
refl 8343
law 8359
subst 8357 8342 70 8358 8360
subst 8347 8348 77 8355 8361
* 8 97
+ 8344 59
= 8363 8364
spec 74 0 259
spec 73 20 8366
spec 8365 8 8367
subst 8341 8343 77 8362 8368
* 201 0
* 0 201
= 8370 8371
spec 66 21 259
spec 8372 0 8373
subst 8338 8339 77 8369 8374
gen 8375
gen 8376
gen 8377
mp 81 8336 8378
intro 8379
* 20 7826
* 20 147
+ 69 8382
= 8381 8383
imp 72 8384
all 8385
* 8 2
* 8 1
+ 59 8388
= 8387 8389
ind 72
* 20 1630
= 8392 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 8396 8397
* 20 1
= 0 8399
mul0 8
law 8401
refl 8388
law 8403
subst 8400 8388 1 8402 8404
refl 8395
law 8406
subst 8398 1 8388 8405 8407
= 0 8396
add0 59
law 8410
subst 8409 8395 59 8411 8407
subst 8394 8395 8389 8408 8412
= 8392 70
refl 8387
law 8415
subst 8414 2 0 2224 8416
subst 8393 59 8389 8413 8417
mp 8390 8391 8418
* 96 7839
= 8420 0
* 20 12
s 21
* 96 8423
= 8424 0
+ 68 20
* 96 21
+ 8427 96
= 8428 0
+ 71 20
* 96 20
+ 8431 7248
+ 8432 96
= 8433 0
+ 70 20
+ 69 8435
+ 7248 96
+ 8431 8437
+ 8431 0
= 8438 8439
* 96 9
= 0 8441
mulS 20 0
law 8443
refl 8382
law 8445
subst 8442 8382 8435 8444 8446
refl 8436
law 8448
subst 8440 8435 8382 8447 8449
+ 8432 0
+ 8431 7250
= 8451 8452
* 111 96
+ 8454 8
+ 8455 0
+ 8454 11
= 8456 8457
all 8458
spec 26 69 259
spec 8459 70 8460
spec 8453 20 8461
subst 8434 8436 8383 8450 8462
= 8428 7487
refl 8426
law 8465
subst 8464 68 71 259 8466
subst 8429 8430 8383 8463 8467
mulS 20 11
law 8469
subst 8425 8426 8383 8468 8470
* 96 0
= 8420 8472
addS 8 0
law 8474
refl 8381
law 8476
subst 8473 7826 12 8475 8477
subst 8421 8422 8383 8471 8478
intro 8479
gen 8480
mp 8386 8419 8481
gen 8482
gen 8483
mp 75 8380 8484
intro 8485
* 8 147
* 147 8
= 8487 8488
imp 65 8489
all 8490
* 0 1
= 8492 51
ind 65
= 8388 0
= 0 408
refl 51
law 8497
subst 8496 51 1 1691 8498
mul0 0
law 8500
subst 8495 1 51 8499 8501
mp 8493 8494 8502
* 20 9
= 8504 0
+ 59 8
+ 69 20
= 8507 0
+ 64 8
* 9 20
= 0 8510
spec 62 0 259
spec 61 8 8512
refl 8488
law 8514
subst 8511 8488 8509 8513 8515
= 8507 45
refl 8506
law 8518
subst 8517 59 64 259 8519
subst 8508 8509 8488 8516 8520
mulS 8 0
law 8522
subst 8505 8506 8488 8521 8523
intro 8524
gen 8525
mp 8491 8503 8526
gen 8527
mp 67 8486 8528
intro 8529
* 9 147
+ 8487 147
= 8531 8532
imp 61 8533
all 8534
* 147 1
+ 8492 1
= 8536 8537
ind 61
* 9 1
= 8540 0
+ 8388 1
= 0 8542
add0 8492
law 8544
refl 8537
law 8546
subst 8543 8537 8492 8545 8547
= 0 8388
refl 8492
law 8550
subst 8549 8492 1 8501 8551
subst 2502 8492 8537 8548 8552
mul0 147
law 8554
subst 8541 1 8537 8553 8555
mp 8538 8539 8556
* 130 9
= 8558 0
+ 58 9
* 130 8
+ 8561 130
= 8562 0
+ 60 9
+ 69 8
+ 8565 130
= 8566 0
+ 60 8
s 8568
+ 8565 20
s 8570
= 8571 0
+ 8506 0
s 8573
+ 8507 8
s 8575
= 8576 0
+ 8506 147
+ 8507 9
= 8579 7828
= 0 8504
refl 8487
law 8582
subst 8581 8487 8506 8523 8583
refl 8578
law 8585
subst 8580 8506 8487 8584 8586
= 0 8579
addS 8506 0
law 8589
subst 8588 8578 8574 8590 8586
subst 8577 8578 8532 8587 8591
= 8571 147
+ 8565 0
+ 8397 8
= 8594 8595
+ 8431 8
+ 8597 0
+ 8439 8
= 8598 8599
all 8600
spec 32 59 259
spec 8601 0 8602
spec 8596 8 8603
refl 8569
law 8605
subst 8593 8568 8573 8604 8606
subst 8572 8574 8532 8592 8607
addS 60 8
law 8609
subst 8567 8569 8532 8608 8610
= 8562 7832
refl 8560
law 8613
subst 8612 58 60 259 8614
subst 8563 8564 8532 8611 8615
mulS 9 0
law 8617
subst 8559 8560 8532 8616 8618
intro 8619
gen 8620
mp 8535 8557 8621
gen 8622
mp 63 8530 8623
intro 8624
* 54 147
= 8626 147
imp 56 8627
all 8628
* 54 1
= 8630 1
ind 56
mul0 54
law 8633
mp 8631 8632 8634
* 54 9
= 8636 0
+ 391 54
= 8638 0
s 1279
+ 391 1
s 8641
= 8642 0
s 55
s 391
= 8645 147
refl 8644
law 8647
subst 8646 55 0 259 8648
= 8642 147
add0 55
law 8651
refl 8640
law 8653
subst 8650 1279 55 8652 8654
subst 8643 8644 147 8649 8655
addS 55 1
law 8657
subst 8639 8640 147 8656 8658
mulS 54 0
law 8660
subst 8637 998 147 8659 8661
intro 8662
gen 8663
mp 8629 8635 8664
mp 57 8625 8665
intro 8666
* 1 147
= 8668 1
imp 52 8669
all 8670
* 1 1
= 8672 1
ind 52
mul0 1
law 8675
mp 8673 8674 8676
* 1 9
= 8678 0
+ 408 1
= 8680 0
add0 51
law 8682
subst 8681 51 1 259 8683
mulS 1 0
law 8685
subst 8679 697 1 8684 8686
intro 8687
gen 8688
mp 8671 8677 8689
mp 53 8667 8690
intro 8691
= 97 28
= 96 20
imp 8693 8694
= 112 11
imp 8696 2151
all 8697
spec 43 20 259
spec 8698 8 8699
spec 8695 0 8700
= 119 0
= 7938 0
subst 8703 16 11 7556 259
subst 8702 45 11 8704 7981
mp 39 8701 8705
intro 8706
gen 8707
gen 8708
gen 8709
mp 50 8692 8710
intro 8711
+ 20 147
= 8713 7826
imp 8714 40
imp 41 8715
all 8716
= 1630 2
imp 8718 88
ind 41
subst 8322 2 0 2224 259
subst 200 1630 0 8721 7846
intro 8722
mp 8719 8720 8723
= 7933 12
inj 28 11
law 8726
+ 96 9
= 8728 0
subst 8729 7826 12 8475 259
= 0 8728
addS 20 0
law 8732
refl 8713
law 8734
subst 8731 8713 7933 8733 8735
subst 7936 8713 12 8730 8736
mp 8725 8727 8737
mp 39 259 8738
intro 8739
intro 8740
gen 8741
mp 8717 8724 8742
gen 8743
gen 8744
mp 44 8712 8745
intro 8746
+ 96 21
= 8748 0
+ 201 8
= 8750 0
+ 7481 0
+ 7482 0
+ 20 97
= 8753 8754
spec 8113 20 8114
spec 8755 0 8756
= 8750 16
spec 7949 8 7950
refl 22
law 8760
subst 8758 21 7481 8759 8761
subst 8751 8752 34 8757 8762
= 0 8750
+ 201 0
+ 96 28
= 8765 8766
= 8250 8156
all 8768
spec 26 20 259
spec 8769 8 8770
spec 8767 0 8771
subst 8764 22 23 8772 8761
subst 8749 22 34 8763 8773
gen 8774
gen 8775
gen 8776
mp 38 8747 8777
intro 8778
+ 20 16
+ 119 20
= 0 8781
spec 8769 0 8770
spec 8112 8 8783
refl 29
law 8785
subst 8782 29 8780 8784 8786
= 8748 97
refl 23
law 8789
subst 8788 11 16 7856 8790
subst 8749 8780 29 8787 8791
subst 8751 23 29 8792 8772
gen 8793
gen 8794
gen 8795
mp 33 8779 8796
intro 8797
+ 21 147
+ 20 7826
= 8799 8800
imp 24 8801
all 8802
+ 11 1
+ 8 2
= 8804 8805
ind 24
+ 21 1
= 8808 0
= 21 28
= 0 1630
refl 2
law 8812
subst 8811 2 0 2224 8813
refl 11
law 8815
subst 8810 0 2 8814 8816
add0 11
law 8818
subst 8809 11 8805 8817 8819
mp 8806 8807 8820
+ 201 9
= 8822 0
s 22
s 8750
= 8825 0
s 23
s 8748
= 8828 0
+ 20 12
+ 96 8423
= 8831 97
= 0 7839
subst 8833 7826 12 8475 7902
refl 8830
law 8835
subst 8832 12 7826 8834 8836
= 0 8831
addS 20 11
law 8839
subst 8838 8830 8827 8840 8836
subst 8829 8830 8800 8837 8841
= 8825 147
refl 8824
law 8844
subst 8843 22 23 259 8845
subst 8826 8827 8800 8842 8846
addS 21 0
law 8848
subst 8823 8824 8800 8847 8849
intro 8850
gen 8851
mp 8803 8821 8852
gen 8853
gen 8854
mp 27 8798 8855
intro 8856
+ 147 8
= 7826 8858
imp 17 8859
all 8860
= 2 5
ind 17
= 0 1624
refl 5
law 8865
subst 8864 5 0 7444 8866
subst 8320 0 5 8867 2224
mp 8862 8863 8868
= 8423 0
s 16
+ 9 20
= 0 8872
spec 14 0 259
spec 13 8 8874
refl 8858
law 8876
subst 8873 8858 8871 8875 8877
= 8423 147
refl 12
law 8880
subst 8879 11 16 259 8881
subst 8870 8871 8858 8878 8882
subst 7840 12 8858 8883 8475
intro 8884
gen 8885
mp 8861 8869 8886
gen 8887
mp 19 8857 8888
intro 8889
+ 9 147
s 7826
= 8891 8892
imp 13 8893
all 8894
+ 147 1
= 8896 7464
ind 13
+ 9 1
= 8899 0
subst 7793 0 2 8814 7815
add0 147
law 8902
subst 8900 147 7464 8901 8903
mp 8897 8898 8904
+ 130 9
= 8906 0
s 10
s 7841
= 8909 0
s 12
s 8423
= 8912 147
refl 8911
law 8914
subst 8913 12 7826 8834 8915
= 8909 147
refl 8908
law 8918
subst 8917 10 12 259 8919
subst 8910 8911 8892 8916 8920
addS 9 0
law 8922
subst 8907 8908 8892 8921 8923
intro 8924
gen 8925
mp 8895 8905 8926
gen 8927
mp 15 8890 8928
intro 8929
+ 1 147
= 8931 147
imp 6 8932
all 8933
ind 6
mp 940 8935 1638
+ 1 9
= 8937 0
s 5
s 1624
= 8940 147
refl 8939
law 8942
subst 8941 5 0 259 8943
addS 1 0
law 8945
subst 8938 8939 147 8944 8946
intro 8947
gen 8948
mp 8934 8936 8949
mp 7 8930 8950
intro 8951
gen 2224
mp 4 8952 8953"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((n1 + (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 + (Nat.succ 0)) + n3) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (n1 + (Nat.succ 0))) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n5 : Nat, ((((n2 + (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 + (Nat.succ 0)) + n4) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (n2 + (Nat.succ 0))) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False)) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False)) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((n1 + (Nat.succ 0)) + n5) = n0)) → (((n1 + (Nat.succ 0)) + n3) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (n1 + (Nat.succ 0)))) → (n3 = 0))) → ((((∃ n5 : Nat, (((n2 + (Nat.succ 0)) + n5) = n0)) → (((n2 + (Nat.succ 0)) + n4) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (n2 + (Nat.succ 0)))) → (n4 = 0))) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n2)) → (∃ n5 : Nat, (((Nat.succ n4) + n5) = n1))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n2))))))))))))) :=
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
