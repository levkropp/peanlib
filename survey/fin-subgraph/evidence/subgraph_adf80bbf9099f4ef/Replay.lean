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
  peanis_table% "v n3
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
v n2
+ 12 2
v n1
+ 13 14
v n4
= 15 16
imp 11 17
+ 6 4
= 19 3
imp 20 8
all 21
imp 22 8
= 14 1
imp 23 24
imp 25 8
imp 18 26
imp 27 8
+ 16 2
+ 29 4
= 30 6
imp 31 8
all 32
imp 33 8
= 5 16
imp 34 35
= 19 29
imp 37 8
all 38
imp 39 8
= 4 1
imp 40 41
imp 42 8
imp 36 43
imp 44 8
s 16
+ 46 4
= 47 6
imp 48 8
all 49
imp 50 8
s 0
+ 52 4
= 53 6
imp 54 8
all 55
imp 56 8
= 47 12
imp 58 8
all 59
imp 60 8
= 53 14
imp 62 8
all 63
imp 64 8
imp 61 65
imp 65 61
imp 67 8
imp 66 68
imp 69 8
imp 57 70
imp 51 71
imp 45 72
imp 28 73
all 74
all 75
all 76
all 77
all 78"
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
s 96
+ 249 0
= 250 8
imp 251 83
all 252
imp 253 83
s 111
+ 255 0
= 256 20
imp 257 83
all 258
imp 259 83
imp 254 260
imp 260 254
hyp
+ 96 54
+ 264 0
= 265 220
imp 266 83
all 267
imp 268 83
+ 20 54
+ 270 8
= 271 111
imp 269 272
+ 220 0
= 274 264
imp 275 83
all 276
imp 277 83
= 8 1
imp 278 279
+ 111 54
+ 281 0
= 282 220
imp 283 83
all 284
imp 285 83
= 265 111
imp 286 287
= 274 281
imp 289 83
all 290
imp 291 83
imp 292 145
imp 183 83
spec 193 0 263
spec 192 20 295
+ 20 220
+ 281 8
+ 297 298
+ 299 96
s 300
+ 301 0
= 302 300
imp 303 83
all 304
imp 305 83
+ 8 111
+ 307 265
+ 308 20
spec 143 309 263
+ 264 20
+ 255 311
+ 312 220
+ 313 8
+ 314 0
= 315 300
imp 316 83
all 317
imp 318 83
= 302 314
imp 320 83
all 321
imp 322 83
+ 96 219
+ 220 54
+ 325 20
+ 324 326
+ 327 111
s 328
+ 329 0
s 220
+ 281 96
+ 331 332
+ 333 219
+ 334 20
= 330 335
imp 336 83
all 337
imp 338 83
+ 335 0
= 340 8
imp 341 83
all 342
imp 343 83
= 330 8
imp 345 83
all 346
imp 347 83
imp 344 348
imp 339 349
v n7
+ 111 351
+ 219 54
+ 353 96
+ 352 354
+ 355 220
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
+ 249 271
+ 370 111
+ 371 0
s 309
spec 109 373 263
spec 369 372 374
spec 350 309 375
+ 373 1
= 377 372
spec 321 1 263
+ 301 1
= 380 0
* 54 8
* 54 20
* 54 96
* 54 111
s 54
+ 385 386
+ 384 387
+ 383 388
+ 382 389
+ 55 390
= 0 314
= 314 0
+ 51 390
* 1 8
* 1 96
* 1 111
+ 397 1
+ 396 398
+ 212 399
+ 395 400
+ 55 401
+ 394 402
+ 390 401
= 404 390
+ 1 54
= 406 54
* 54 220
+ 408 386
+ 385 409
+ 384 410
+ 383 411
* 1 220
+ 413 1
+ 397 414
+ 396 415
+ 212 416
+ 412 417
= 418 412
+ 51 412
+ 55 417
+ 420 421
+ 55 412
= 422 423
imp 419 424
imp 407 425
* 54 219
+ 427 386
+ 408 428
+ 385 429
+ 384 430
* 1 219
+ 432 1
+ 413 433
+ 397 434
+ 396 435
+ 431 436
= 437 8
+ 51 431
+ 55 436
+ 439 440
+ 55 8
= 441 442
imp 438 443
imp 407 444
all 445
= 406 20
* 54 351
+ 448 386
+ 427 449
+ 408 450
+ 385 451
* 1 351
+ 453 1
+ 432 454
+ 413 455
+ 397 456
+ 452 457
= 458 8
+ 51 452
+ 55 457
+ 460 461
= 462 230
imp 459 463
imp 447 464
all 465
all 466
v n8
* 54 468
+ 469 386
+ 448 470
+ 427 471
+ 408 472
+ 473 96
= 474 8
+ 51 473
+ 55 96
+ 476 477
= 478 230
imp 475 479
imp 447 480
all 481
all 482
all 483
+ 51 111
+ 485 477
= 486 230
imp 224 487
imp 447 488
all 489
all 490
all 491
all 492
+ 1 220
= 494 20
+ 485 228
= 496 230
imp 224 497
imp 495 498
all 499
all 500
all 501
all 502
all 503
spec 239 1 263
spec 504 54 505
spec 493 390 506
spec 484 401 507
spec 467 54 508
spec 446 390 509
spec 426 0 510
spec 6 54 263
mp 407 511 512
+ 389 400
= 514 389
+ 54 1
= 516 54
+ 411 416
= 518 411
+ 55 411
+ 51 416
+ 520 521
= 522 520
imp 519 523
imp 517 524
+ 430 435
= 526 8
+ 55 430
+ 51 435
+ 528 529
= 530 442
imp 527 531
imp 517 532
all 533
= 516 20
+ 451 456
= 536 8
+ 55 451
+ 51 456
+ 538 539
= 540 230
imp 537 541
imp 535 542
all 543
all 544
+ 472 96
= 546 8
+ 55 472
+ 51 96
+ 548 549
= 550 230
imp 547 551
imp 535 552
all 553
all 554
all 555
+ 55 111
+ 557 549
= 558 230
imp 224 559
imp 535 560
all 561
all 562
all 563
all 564
+ 54 220
= 566 20
+ 557 228
= 568 230
imp 224 569
imp 567 570
all 571
all 572
all 573
all 574
all 575
spec 239 54 263
spec 576 1 577
spec 565 389 578
spec 556 400 579
spec 545 54 580
spec 534 389 581
spec 525 8 582
spec 3 54 263
mp 517 583 584
+ 388 399
= 586 388
+ 410 415
= 588 410
+ 55 410
+ 51 415
+ 590 591
= 592 590
imp 589 593
imp 517 594
+ 429 434
= 596 8
+ 55 429
+ 51 434
+ 598 599
= 600 442
imp 597 601
imp 517 602
all 603
+ 450 455
= 605 8
+ 55 450
+ 51 455
+ 607 608
= 609 230
imp 606 610
imp 535 611
all 612
all 613
+ 471 96
= 615 8
+ 55 471
+ 617 549
= 618 230
imp 616 619
imp 535 620
all 621
all 622
all 623
spec 565 388 578
spec 624 399 625
spec 614 54 626
spec 604 388 627
spec 595 20 628
mp 517 629 584
+ 387 398
= 631 387
+ 409 414
= 633 409
+ 55 409
+ 51 414
+ 635 636
= 637 635
imp 634 638
imp 517 639
+ 428 433
= 641 8
+ 55 428
+ 51 433
+ 643 644
= 645 442
imp 642 646
imp 517 647
all 648
+ 449 454
= 650 8
+ 55 449
+ 51 454
+ 652 653
= 654 230
imp 651 655
imp 535 656
all 657
all 658
+ 470 96
= 660 8
+ 55 470
+ 662 549
= 663 230
imp 661 664
imp 535 665
all 666
all 667
all 668
spec 565 387 578
spec 669 398 670
spec 659 54 671
spec 649 387 672
spec 640 96 673
mp 517 674 584
+ 386 1
= 676 386
+ 55 386
+ 51 1
+ 678 679
= 680 678
imp 677 681
imp 517 682
= 676 8
= 680 442
imp 684 685
imp 517 686
all 687
= 680 230
imp 684 689
imp 535 690
all 691
all 692
+ 386 96
= 694 8
+ 678 549
= 696 230
imp 695 697
imp 535 698
all 699
all 700
all 701
spec 565 386 578
spec 702 1 703
spec 693 54 704
spec 688 386 705
spec 683 111 706
mp 517 707 584
spec 3 386 263
mp 677 708 709
mp 632 675 710
mp 587 630 711
mp 515 585 712
mp 405 513 713
= 0 402
= 371 394
+ 395 412
= 313 717
+ 717 0
= 314 719
imp 88 720
imp 718 721
= 334 8
= 335 11
imp 200 724
imp 723 725
all 726
s 219
+ 325 111
+ 728 729
+ 730 351
= 731 8
+ 731 20
= 733 11
imp 200 734
imp 732 735
all 736
all 737
spec 207 371 263
spec 738 0 739
spec 727 394 740
spec 722 402 741
= 313 0
+ 397 386
+ 384 744
+ 383 745
+ 382 746
+ 51 747
+ 385 1
+ 396 749
+ 212 750
+ 395 751
+ 51 752
+ 748 753
+ 747 752
= 755 390
+ 1 1
= 757 1
+ 413 386
+ 385 759
+ 384 760
+ 383 761
+ 408 1
+ 397 763
+ 396 764
+ 212 765
+ 762 766
= 767 412
+ 51 762
+ 51 766
+ 769 770
= 771 420
imp 768 772
imp 758 773
+ 432 386
+ 408 775
+ 385 776
+ 384 777
+ 427 1
+ 413 779
+ 397 780
+ 396 781
+ 778 782
= 783 8
+ 51 778
+ 51 782
+ 785 786
+ 51 8
= 787 788
imp 784 789
imp 758 790
all 791
= 757 20
+ 453 386
+ 427 794
+ 408 795
+ 385 796
+ 448 1
+ 432 798
+ 413 799
+ 397 800
+ 797 801
= 802 8
+ 51 797
+ 51 801
+ 804 805
= 806 230
imp 803 807
imp 793 808
all 809
all 810
* 1 468
+ 812 386
+ 448 813
+ 427 814
+ 408 815
+ 816 96
= 817 8
+ 51 816
+ 819 549
= 820 230
imp 818 821
imp 793 822
all 823
all 824
all 825
+ 485 549
= 827 230
imp 224 828
imp 793 829
all 830
all 831
all 832
all 833
spec 504 1 505
spec 834 747 835
spec 826 752 836
spec 811 1 837
spec 792 390 838
spec 774 0 839
spec 3 1 263
mp 758 840 841
+ 746 751
= 843 389
+ 761 765
= 845 411
+ 55 761
+ 51 765
+ 847 848
= 849 520
imp 846 850
imp 517 851
+ 777 781
= 853 8
+ 55 777
+ 51 781
+ 855 856
= 857 442
imp 854 858
imp 517 859
all 860
+ 796 800
= 862 8
+ 55 796
+ 51 800
+ 864 865
= 866 230
imp 863 867
imp 535 868
all 869
all 870
+ 815 96
= 872 8
+ 55 815
+ 874 549
= 875 230
imp 873 876
imp 535 877
all 878
all 879
all 880
spec 565 746 578
spec 881 751 882
spec 871 54 883
spec 861 389 884
spec 852 8 885
mp 517 886 584
+ 745 750
= 888 388
+ 760 764
= 890 410
+ 55 760
+ 51 764
+ 892 893
= 894 590
imp 891 895
imp 517 896
+ 776 780
= 898 8
+ 55 776
+ 51 780
+ 900 901
= 902 442
imp 899 903
imp 517 904
all 905
+ 795 799
= 907 8
+ 55 795
+ 51 799
+ 909 910
= 911 230
imp 908 912
imp 535 913
all 914
all 915
+ 814 96
= 917 8
+ 55 814
+ 919 549
= 920 230
imp 918 921
imp 535 922
all 923
all 924
all 925
spec 565 745 578
spec 926 750 927
spec 916 54 928
spec 906 388 929
spec 897 20 930
mp 517 931 584
+ 744 749
= 933 387
+ 759 763
= 935 409
+ 55 759
+ 51 763
+ 937 938
= 939 635
imp 936 940
imp 517 941
+ 775 779
= 943 8
+ 55 775
+ 51 779
+ 945 946
= 947 442
imp 944 948
imp 517 949
all 950
+ 794 798
= 952 8
+ 55 794
+ 51 798
+ 954 955
= 956 230
imp 953 957
imp 535 958
all 959
all 960
+ 813 96
= 962 8
+ 55 813
+ 964 549
= 965 230
imp 963 966
imp 535 967
all 968
all 969
all 970
spec 565 744 578
spec 971 749 972
spec 961 54 973
spec 951 387 974
spec 942 96 975
mp 517 976 584
+ 51 386
+ 55 1
+ 978 979
= 980 678
imp 677 981
imp 407 982
= 980 442
imp 684 984
imp 407 985
all 986
= 980 230
imp 684 988
imp 447 989
all 990
all 991
+ 978 477
= 993 230
imp 695 994
imp 447 995
all 996
all 997
all 998
spec 493 386 506
spec 999 1 1000
spec 992 54 1001
spec 987 386 1002
spec 983 111 1003
mp 407 1004 512
mp 677 1005 709
mp 934 977 1006
mp 889 932 1007
mp 844 887 1008
mp 756 842 1009
= 111 753
= 370 748
+ 395 762
= 312 1013
= 220 0
+ 1013 0
= 313 1016
imp 1015 1017
imp 1014 1018
= 333 8
= 219 0
= 334 11
imp 1021 1022
imp 1020 1023
all 1024
= 730 8
+ 730 20
= 1027 11
imp 200 1028
imp 1026 1029
all 1030
all 1031
spec 207 370 263
spec 1032 111 1033
spec 1025 748 1034
spec 1019 753 1035
= 312 0
+ 397 54
+ 384 1038
+ 212 1039
+ 395 1040
+ 51 1041
+ 396 1038
+ 383 1043
+ 382 1044
+ 51 1045
+ 1042 1046
+ 1041 1045
= 1048 747
+ 413 54
+ 385 1050
+ 396 1051
+ 212 1052
+ 397 1050
+ 384 1054
+ 383 1055
+ 1053 1056
= 1057 762
+ 51 1053
+ 51 1056
+ 1059 1060
= 1061 769
imp 1058 1062
imp 758 1063
+ 432 54
+ 408 1065
+ 397 1066
+ 396 1067
+ 413 1065
+ 385 1069
+ 384 1070
+ 1068 1071
= 1072 8
+ 51 1068
+ 51 1071
+ 1074 1075
= 1076 788
imp 1073 1077
imp 758 1078
all 1079
+ 453 54
+ 427 1081
+ 413 1082
+ 397 1083
+ 432 1081
+ 408 1085
+ 385 1086
+ 1084 1087
= 1088 8
+ 51 1084
+ 51 1087
+ 1090 1091
= 1092 230
imp 1089 1093
imp 793 1094
all 1095
all 1096
+ 812 54
+ 448 1098
+ 432 1099
+ 413 1100
+ 1101 96
= 1102 8
+ 51 1101
+ 1104 549
= 1105 230
imp 1103 1106
imp 793 1107
all 1108
all 1109
all 1110
spec 834 1041 835
spec 1111 1045 1112
spec 1097 1 1113
spec 1080 747 1114
spec 1064 0 1115
mp 758 1116 841
+ 1040 1044
= 1118 746
+ 1052 1055
= 1120 761
+ 51 1052
+ 55 1055
+ 1122 1123
= 1124 847
imp 1121 1125
imp 407 1126
+ 1067 1070
= 1128 8
+ 51 1067
+ 55 1070
+ 1130 1131
= 1132 442
imp 1129 1133
imp 407 1134
all 1135
+ 1083 1086
= 1137 8
+ 51 1083
+ 55 1086
+ 1139 1140
= 1141 230
imp 1138 1142
imp 447 1143
all 1144
all 1145
+ 1100 96
= 1147 8
+ 51 1100
+ 1149 477
= 1150 230
imp 1148 1151
imp 447 1152
all 1153
all 1154
all 1155
spec 493 1040 506
spec 1156 1044 1157
spec 1146 54 1158
spec 1136 746 1159
spec 1127 8 1160
mp 407 1161 512
+ 1039 1043
= 1163 745
+ 1051 1054
= 1165 760
+ 51 1051
+ 55 1054
+ 1167 1168
= 1169 892
imp 1166 1170
imp 407 1171
+ 1066 1069
= 1173 8
+ 51 1066
+ 55 1069
+ 1175 1176
= 1177 442
imp 1174 1178
imp 407 1179
all 1180
+ 1082 1085
= 1182 8
+ 51 1082
+ 55 1085
+ 1184 1185
= 1186 230
imp 1183 1187
imp 447 1188
all 1189
all 1190
+ 1099 96
= 1192 8
+ 51 1099
+ 1194 477
= 1195 230
imp 1193 1196
imp 447 1197
all 1198
all 1199
all 1200
spec 493 1039 506
spec 1201 1043 1202
spec 1191 54 1203
spec 1181 745 1204
spec 1172 20 1205
mp 407 1206 512
+ 1038 1038
= 1208 744
+ 1050 1050
= 1210 759
+ 55 1050
+ 51 1050
+ 1212 1213
= 1214 937
imp 1211 1215
imp 517 1216
+ 1065 1065
= 1218 8
+ 55 1065
+ 51 1065
+ 1220 1221
= 1222 442
imp 1219 1223
imp 517 1224
all 1225
+ 1081 1081
= 1227 8
+ 55 1081
+ 51 1081
+ 1229 1230
= 1231 230
imp 1228 1232
imp 535 1233
all 1234
all 1235
+ 1098 96
= 1237 8
+ 55 1098
+ 1239 549
= 1240 230
imp 1238 1241
imp 535 1242
all 1243
all 1244
all 1245
spec 565 1038 578
spec 1246 1038 1247
spec 1236 54 1248
spec 1226 744 1249
spec 1217 96 1250
mp 517 1251 584
+ 54 54
= 1253 386
+ 51 54
+ 1255 1255
= 1256 978
imp 1254 1257
imp 758 1258
= 1253 8
= 1256 788
imp 1260 1261
imp 758 1262
all 1263
= 1256 230
imp 1260 1265
imp 793 1266
all 1267
all 1268
+ 54 96
= 1270 8
+ 1255 549
= 1272 230
imp 1271 1273
imp 793 1274
all 1275
all 1276
all 1277
spec 834 54 835
spec 1278 54 1279
spec 1269 1 1280
spec 1264 386 1281
spec 1259 111 1282
mp 758 1283 841
= 1253 0
s 516
= 1286 147
refl 1286
law 1288
subst 1287 516 54 584 1289
addS 54 1
law 1291
subst 1285 1286 386 1290 1292
mp 1254 1284 1293
mp 1209 1252 1294
mp 1164 1207 1295
mp 1119 1162 1296
mp 1049 1117 1297
= 271 1046
= 249 1042
+ 395 1053
= 255 1301
= 311 0
+ 1301 0
= 312 1304
imp 1303 1305
imp 1302 1306
= 331 8
= 332 0
= 333 11
imp 1309 1310
imp 1308 1311
all 1312
= 728 8
+ 728 20
= 1315 11
imp 200 1316
imp 1314 1317
all 1318
all 1319
spec 207 249 263
spec 1320 271 1321
spec 1313 1042 1322
spec 1307 1046 1323
= 255 0
+ 54 111
= 1326 0
+ 212 1043
+ 395 1328
+ 51 1329
+ 384 398
+ 212 1331
+ 395 1332
+ 51 1333
+ 1330 1334
+ 1329 1333
= 1336 1041
+ 396 1054
+ 212 1338
+ 385 414
+ 396 1340
+ 212 1341
+ 1339 1342
= 1343 1053
+ 51 1339
+ 51 1342
+ 1345 1346
= 1347 1059
imp 1344 1348
imp 758 1349
+ 397 1069
+ 396 1351
+ 408 433
+ 397 1353
+ 396 1354
+ 1352 1355
= 1356 8
+ 51 1352
+ 51 1355
+ 1358 1359
= 1360 788
imp 1357 1361
imp 758 1362
all 1363
+ 413 1085
+ 397 1365
+ 427 454
+ 413 1367
+ 397 1368
+ 1366 1369
= 1370 8
+ 51 1366
+ 51 1369
+ 1372 1373
= 1374 230
imp 1371 1375
imp 793 1376
all 1377
all 1378
+ 453 1098
+ 432 1380
+ 413 1381
+ 1382 96
= 1383 8
+ 51 1382
+ 1385 549
= 1386 230
imp 1384 1387
imp 793 1388
all 1389
all 1390
all 1391
spec 834 1329 835
spec 1392 1333 1393
spec 1379 1 1394
spec 1364 1041 1395
spec 1350 0 1396
mp 758 1397 841
+ 1328 1332
= 1399 1040
+ 1338 1341
= 1401 1052
+ 51 1338
+ 51 1341
+ 1403 1404
= 1405 1122
imp 1402 1406
imp 758 1407
+ 1351 1354
= 1409 8
+ 51 1351
+ 51 1354
+ 1411 1412
= 1413 788
imp 1410 1414
imp 758 1415
all 1416
+ 1365 1368
= 1418 8
+ 51 1365
+ 51 1368
+ 1420 1421
= 1422 230
imp 1419 1423
imp 793 1424
all 1425
all 1426
+ 1381 96
= 1428 8
+ 51 1381
+ 1430 549
= 1431 230
imp 1429 1432
imp 793 1433
all 1434
all 1435
all 1436
spec 834 1328 835
spec 1437 1332 1438
spec 1427 1 1439
spec 1417 1040 1440
spec 1408 8 1441
mp 758 1442 841
+ 1043 1331
= 1444 1039
+ 1054 1340
= 1446 1051
+ 51 1054
+ 51 1340
+ 1448 1449
= 1450 1167
imp 1447 1451
imp 758 1452
+ 1069 1353
= 1454 8
+ 51 1069
+ 51 1353
+ 1456 1457
= 1458 788
imp 1455 1459
imp 758 1460
all 1461
+ 1085 1367
= 1463 8
+ 51 1085
+ 51 1367
+ 1465 1466
= 1467 230
imp 1464 1468
imp 793 1469
all 1470
all 1471
+ 1380 96
= 1473 8
+ 51 1380
+ 1475 549
= 1476 230
imp 1474 1477
imp 793 1478
all 1479
all 1480
all 1481
spec 834 1043 835
spec 1482 1331 1483
spec 1472 1 1484
spec 1462 1039 1485
spec 1453 20 1486
mp 758 1487 841
+ 1038 398
= 1489 1038
+ 1050 414
= 1491 1050
+ 55 414
+ 1213 1493
= 1494 1212
imp 1492 1495
imp 407 1496
+ 1065 433
= 1498 8
+ 55 433
+ 1221 1500
= 1501 442
imp 1499 1502
imp 407 1503
all 1504
+ 1081 454
= 1506 8
+ 55 454
+ 1230 1508
= 1509 230
imp 1507 1510
imp 447 1511
all 1512
all 1513
+ 51 1098
+ 1515 477
= 1516 230
imp 1238 1517
imp 447 1518
all 1519
all 1520
all 1521
spec 493 1038 506
spec 1522 398 1523
spec 1514 54 1524
spec 1505 1038 1525
spec 1497 96 1526
mp 407 1527 512
+ 1255 679
= 1529 1255
imp 517 1530
imp 758 1531
= 516 8
= 1529 788
imp 1533 1534
imp 758 1535
all 1536
= 1529 230
imp 1533 1538
imp 793 1539
all 1540
all 1541
spec 1278 1 1279
spec 1542 1 1543
spec 1537 54 1544
spec 1532 111 1545
mp 758 1546 841
mp 517 1547 584
mp 1490 1528 1548
mp 1445 1488 1549
mp 1400 1443 1550
mp 1337 1398 1551
= 96 1334
= 54 1330
+ 395 1339
= 54 1555
= 111 0
+ 1555 0
= 1326 1558
imp 1557 1559
imp 1556 1560
= 54 8
= 566 11
imp 1015 1563
imp 1562 1564
all 1565
+ 54 20
= 1567 11
imp 200 1568
imp 1562 1569
all 1570
all 1571
spec 207 54 263
spec 1572 96 1573
spec 1566 1330 1574
spec 1561 1334 1575
= 54 1329
= 54 0
+ 395 0
= 54 1579
imp 1578 1580
spec 217 0 263
spec 216 54 1582
spec 1581 1329 1583
= 54 1328
= 54 213
imp 1578 1586
+ 396 0
= 8 1588
imp 88 1589
all 1590
spec 217 8 263
spec 1591 54 1592
spec 1587 1328 1593
= 54 1043
= 54 1588
imp 1578 1596
+ 397 0
= 8 1598
imp 88 1599
all 1600
spec 217 20 263
spec 1601 54 1602
spec 1597 1043 1603
= 54 1038
= 54 1598
imp 1578 1606
+ 413 0
= 8 1608
imp 88 1609
all 1610
spec 217 96 263
spec 1611 54 1612
spec 1607 1038 1613
= 54 54
= 54 1608
imp 1578 1616
+ 432 0
= 8 1618
imp 88 1619
all 1620
spec 217 111 263
spec 1621 54 1622
spec 1617 54 1623
refl 54
law 1625
mp 1615 1624 1626
mp 1605 1614 1627
mp 1595 1604 1628
mp 1585 1594 1629
mp 1577 1584 1630
mp 1554 1576 1631
+ 395 1342
= 0 1633
= 1633 0
+ 1 96
spec 6 96 263
+ 1 1333
+ 1 1342
= 1639 5
= 1342 0
+ 1 1332
+ 1 1341
= 1643 5
= 1341 0
+ 1 1331
+ 1 1340
= 1647 5
= 1340 0
+ 96 1
add0 96
law 1651
+ 96 398
+ 111 414
= 1654 112
= 414 0
add0 1
law 1657
= 414 2
spec 52 111 263
refl 398
law 1661
subst 1659 397 1 1660 1662
subst 1656 757 1 1658 1663
refl 1653
law 1665
subst 1655 398 1 1664 1666
+ 0 414
= 1340 1668
spec 56 96 263
refl 1331
law 1671
subst 1669 384 96 1670 1672
subst 1649 1653 1650 1667 1673
subst 1649 1650 96 1652 1674
refl 1646
law 1676
subst 1648 1331 96 1675 1677
+ 0 1340
= 1341 1679
spec 52 20 263
refl 1332
law 1682
subst 1680 212 1 1681 1683
subst 1645 1646 1636 1678 1684
subst 1645 1636 96 1637 1685
refl 1642
law 1687
subst 1644 1332 96 1686 1688
+ 0 1341
= 1342 1690
spec 52 8 263
refl 1333
law 1693
subst 1691 395 1 1692 1694
subst 1641 1642 1636 1689 1695
subst 1641 1636 96 1637 1696
refl 1638
law 1698
subst 1640 1333 96 1697 1699
+ 0 1342
= 1633 1701
spec 52 0 263
refl 1334
law 1704
subst 1702 51 1 1703 1705
subst 1635 1638 1636 1700 1706
subst 1635 1636 96 1637 1707
subst 1634 1334 96 1708 1705
mp 1553 1632 1709
subst 1327 1335 1042 1552 1710
spec 210 96 263
subst 1325 1270 1042 1711 1712
mp 1300 1324 1713
+ 395 1044
+ 51 1715
+ 382 400
+ 51 1717
+ 1716 1718
+ 1715 1717
= 1720 1045
+ 212 1055
+ 383 416
+ 1722 1723
= 1724 1056
+ 51 1722
+ 51 1723
+ 1726 1727
= 1728 1060
imp 1725 1729
imp 758 1730
+ 396 1070
+ 384 435
+ 1732 1733
= 1734 8
+ 51 1732
+ 51 1733
+ 1736 1737
= 1738 788
imp 1735 1739
imp 758 1740
all 1741
+ 397 1086
+ 385 456
+ 1743 1744
= 1745 8
+ 51 1743
+ 51 1744
+ 1747 1748
= 1749 230
imp 1746 1750
imp 793 1751
all 1752
all 1753
+ 427 1380
+ 413 1755
+ 1756 96
= 1757 8
+ 51 1756
+ 1759 549
= 1760 230
imp 1758 1761
imp 793 1762
all 1763
all 1764
all 1765
spec 834 1715 835
spec 1766 1717 1767
spec 1754 1 1768
spec 1742 1045 1769
spec 1731 0 1770
mp 758 1771 841
+ 1044 400
= 1773 1044
+ 1055 416
= 1775 1055
+ 51 1055
+ 55 416
+ 1777 1778
= 1779 1123
imp 1776 1780
imp 407 1781
+ 1070 435
= 1783 8
+ 51 1070
+ 55 435
+ 1785 1786
= 1787 442
imp 1784 1788
imp 407 1789
all 1790
+ 1086 456
= 1792 8
+ 51 1086
+ 55 456
+ 1794 1795
= 1796 230
imp 1793 1797
imp 447 1798
all 1799
all 1800
+ 1755 96
= 1802 8
+ 51 1755
+ 1804 477
= 1805 230
imp 1803 1806
imp 447 1807
all 1808
all 1809
all 1810
spec 493 1044 506
spec 1811 400 1812
spec 1801 54 1813
spec 1791 1044 1814
spec 1782 8 1815
mp 407 1816 512
+ 1043 399
= 1818 1043
+ 1054 415
= 1820 1054
+ 1168 591
= 1822 1168
imp 1821 1823
imp 517 1824
+ 1069 434
= 1826 8
+ 1176 599
= 1828 442
imp 1827 1829
imp 517 1830
all 1831
+ 1085 455
= 1833 8
+ 1185 608
= 1835 230
imp 1834 1836
imp 535 1837
all 1838
all 1839
+ 55 1380
+ 1841 549
= 1842 230
imp 1474 1843
imp 535 1844
all 1845
all 1846
all 1847
spec 565 1043 578
spec 1848 399 1849
spec 1840 54 1850
spec 1832 1043 1851
spec 1825 20 1852
mp 517 1853 584
+ 1213 636
= 1855 1213
imp 1492 1856
imp 758 1857
+ 1221 644
= 1859 788
imp 1499 1860
imp 758 1861
all 1862
+ 1230 653
= 1864 230
imp 1507 1865
imp 793 1866
all 1867
all 1868
+ 1515 549
= 1870 230
imp 1238 1871
imp 793 1872
all 1873
all 1874
all 1875
spec 834 1038 835
spec 1876 398 1877
spec 1869 1 1878
spec 1863 1038 1879
spec 1858 96 1880
mp 758 1881 841
mp 1490 1882 1548
mp 1819 1854 1883
mp 1774 1817 1884
mp 1721 1772 1885
= 8 1718
= 270 1716
+ 395 1722
= 264 1889
+ 1889 0
= 311 1891
imp 200 1892
imp 1890 1893
= 281 8
= 96 0
= 332 11
imp 1896 1897
imp 1895 1898
all 1899
= 325 8
= 326 11
imp 200 1902
imp 1901 1903
all 1904
all 1905
spec 207 270 263
spec 1906 8 1907
spec 1900 1716 1908
spec 1894 1718 1909
= 264 0
+ 383 399
+ 395 1912
+ 51 1913
+ 1914 1330
+ 1913 1329
= 1916 1715
+ 384 415
+ 212 1918
+ 1919 1339
= 1920 1722
+ 51 1919
+ 1922 1345
= 1923 1726
imp 1921 1924
imp 758 1925
+ 385 434
+ 396 1927
+ 1928 1352
= 1929 8
+ 51 1928
+ 1931 1358
= 1932 788
imp 1930 1933
imp 758 1934
all 1935
+ 408 455
+ 397 1937
+ 1938 1366
= 1939 8
+ 51 1938
+ 1941 1372
= 1942 230
imp 1940 1943
imp 793 1944
all 1945
all 1946
+ 812 1
+ 453 1948
+ 427 1949
+ 413 1950
+ 1951 96
= 1952 8
+ 51 1951
+ 1954 549
= 1955 230
imp 1953 1956
imp 793 1957
all 1958
all 1959
all 1960
spec 834 1913 835
spec 1961 1329 1962
spec 1947 1 1963
spec 1936 1715 1964
spec 1926 0 1965
mp 758 1966 841
+ 1912 1328
= 1968 1044
+ 1918 1338
= 1970 1055
+ 51 1918
+ 1972 1403
= 1973 1777
imp 1971 1974
imp 758 1975
+ 1927 1351
= 1977 8
+ 51 1927
+ 1979 1411
= 1980 788
imp 1978 1981
imp 758 1982
all 1983
+ 1937 1365
= 1985 8
+ 51 1937
+ 1987 1420
= 1988 230
imp 1986 1989
imp 793 1990
all 1991
all 1992
+ 1950 96
= 1994 8
+ 51 1950
+ 1996 549
= 1997 230
imp 1995 1998
imp 793 1999
all 2000
all 2001
all 2002
spec 834 1912 835
spec 2003 1328 2004
spec 1993 1 2005
spec 1984 1044 2006
spec 1976 8 2007
mp 758 2008 841
+ 399 1043
= 2010 1043
+ 415 1054
= 2012 1054
+ 55 415
+ 2014 1448
= 2015 1168
imp 2013 2016
imp 517 2017
+ 434 1069
= 2019 8
+ 55 434
+ 2021 1456
= 2022 442
imp 2020 2023
imp 517 2024
all 2025
+ 455 1085
= 2027 8
+ 55 455
+ 2029 1465
= 2030 230
imp 2028 2031
imp 535 2032
all 2033
all 2034
+ 1949 96
= 2036 8
+ 55 1949
+ 2038 549
= 2039 230
imp 2037 2040
imp 535 2041
all 2042
all 2043
all 2044
spec 565 399 578
spec 2045 1043 2046
spec 2035 54 2047
spec 2026 1043 2048
spec 2018 20 2049
mp 517 2050 584
+ 398 1038
= 2052 1038
+ 414 1050
= 2054 1050
+ 636 1213
= 2056 1213
imp 2055 2057
imp 758 2058
+ 433 1065
= 2060 8
+ 644 1221
= 2062 788
imp 2061 2063
imp 758 2064
all 2065
+ 454 1081
= 2067 8
+ 653 1230
= 2069 230
imp 2068 2070
imp 793 2071
all 2072
all 2073
+ 1948 96
= 2075 8
+ 51 1948
+ 2077 549
= 2078 230
imp 2076 2079
imp 793 2080
all 2081
all 2082
all 2083
spec 834 398 835
spec 2084 1038 2085
spec 2074 1 2086
spec 2066 1038 2087
spec 2059 96 2088
mp 758 2089 841
+ 679 1255
= 2091 1255
imp 407 2092
imp 758 2093
= 406 8
= 2091 788
imp 2095 2096
imp 758 2097
all 2098
= 2091 230
imp 2095 2100
imp 793 2101
all 2102
all 2103
= 1636 8
+ 679 549
= 2106 230
imp 2105 2107
imp 793 2108
all 2109
all 2110
all 2111
spec 834 1 835
spec 2112 54 2113
spec 2104 1 2114
spec 2099 54 2115
spec 2094 111 2116
mp 758 2117 841
mp 407 2118 512
mp 2053 2090 2119
mp 2011 2051 2120
mp 1969 2009 2121
mp 1917 1967 2122
= 20 1914
+ 395 1919
= 96 2125
+ 2125 0
= 264 2127
imp 1578 2128
imp 2126 2129
= 111 8
= 281 11
imp 1578 2132
imp 2131 2133
all 2134
= 220 8
+ 220 20
= 2137 11
imp 200 2138
imp 2136 2139
all 2140
all 2141
spec 207 20 263
spec 2142 54 2143
spec 2135 1914 2144
spec 2130 1330 2145
= 0 2125
= 2125 0
+ 1 20
spec 6 20 263
+ 1 1913
+ 1 1919
= 2152 5
= 1919 0
+ 1 1912
+ 1 1918
= 2156 5
= 1918 0
+ 20 1
add0 20
law 2160
+ 20 399
+ 96 415
= 2163 97
= 415 0
+ 1 398
+ 1 414
= 2167 5
refl 2166
law 2169
subst 2168 398 1 1664 2170
= 415 1668
spec 52 96 263
refl 399
law 2174
subst 2172 396 1 2173 2175
subst 2165 2166 757 2171 2176
subst 2165 757 1 1658 2177
refl 2162
law 2179
subst 2164 399 1 2178 2180
+ 0 415
= 1918 2182
spec 56 20 263
refl 1912
law 2185
subst 2183 383 20 2184 2186
subst 2158 2162 2159 2181 2187
subst 2158 2159 20 2161 2188
refl 2155
law 2190
subst 2157 1912 20 2189 2191
+ 0 1918
= 1919 2193
refl 1913
law 2195
subst 2194 395 1 1692 2196
subst 2154 2155 2149 2192 2197
subst 2154 2149 20 2150 2198
refl 2151
law 2200
subst 2153 1913 20 2199 2201
+ 0 1919
= 2125 2203
refl 1914
law 2205
subst 2204 51 1 1703 2206
subst 2148 2151 2149 2202 2207
subst 2148 2149 20 2150 2208
subst 2147 1914 20 2209 2206
mp 2124 2146 2210
mp 1554 2211 1631
subst 1911 1915 1716 2123 2212
mp 1888 1910 2213
+ 395 1723
= 0 2215
= 2215 0
+ 1 8
spec 6 8 263
+ 1 1717
+ 1 1723
= 2221 5
= 1723 0
+ 8 1
add0 8
law 2225
+ 8 400
+ 20 416
= 2228 28
= 416 0
+ 1 399
+ 1 415
= 2232 5
refl 2231
law 2234
subst 2233 399 1 2178 2235
= 416 2182
refl 400
law 2238
subst 2237 212 1 1681 2239
subst 2230 2231 757 2236 2240
subst 2230 757 1 1658 2241
refl 2227
law 2243
subst 2229 400 1 2242 2244
+ 0 416
= 1723 2246
spec 56 8 263
refl 1717
law 2249
subst 2247 382 8 2248 2250
subst 2223 2227 2224 2245 2251
subst 2223 2224 8 2226 2252
refl 2220
law 2254
subst 2222 1717 8 2253 2255
+ 0 1723
= 2215 2257
refl 1718
law 2259
subst 2258 51 1 1703 2260
subst 2217 2220 2218 2256 2261
subst 2217 2218 8 2219 2262
subst 2216 1718 8 2263 2260
mp 1887 2214 2264
subst 1303 1719 1046 1886 2265
mp 1299 1714 2266
subst 1037 1047 748 1298 2267
mp 1012 1036 2268
+ 395 766
= 0 2270
= 2270 0
+ 1 111
spec 6 111 263
+ 1 752
+ 1 766
= 2276 5
= 766 0
+ 1 751
+ 1 765
= 2280 5
= 765 0
+ 1 750
+ 1 764
= 2284 5
= 764 0
+ 1 749
+ 1 763
= 2288 5
= 763 0
+ 111 1
add0 111
law 2292
= 763 2
spec 56 111 263
refl 749
law 2296
subst 2294 385 111 2295 2297
subst 2290 2291 111 2293 2298
refl 2287
law 2300
subst 2289 749 111 2299 2301
+ 0 763
= 764 2303
refl 750
law 2305
subst 2304 396 1 2173 2306
subst 2286 2287 2273 2302 2307
subst 2286 2273 111 2274 2308
refl 2283
law 2310
subst 2285 750 111 2309 2311
+ 0 764
= 765 2313
refl 751
law 2315
subst 2314 212 1 1681 2316
subst 2282 2283 2273 2312 2317
subst 2282 2273 111 2274 2318
refl 2279
law 2320
subst 2281 751 111 2319 2321
+ 0 765
= 766 2323
refl 752
law 2325
subst 2324 395 1 1692 2326
subst 2278 2279 2273 2322 2327
subst 2278 2273 111 2274 2328
refl 2275
law 2330
subst 2277 752 111 2329 2331
+ 0 766
= 2270 2333
refl 753
law 2335
subst 2334 51 1 1703 2336
subst 2272 2275 2273 2332 2337
subst 2272 2273 111 2274 2338
subst 2271 753 111 2339 2336
mp 1011 2269 2340
subst 743 754 394 1010 2341
mp 716 742 2342
+ 382 417
= 0 2344
= 2344 0
add0 0
law 2347
+ 0 401
+ 8 417
= 2350 11
= 417 0
+ 1 400
+ 1 416
= 2354 5
refl 2353
law 2356
subst 2355 400 1 2242 2357
= 417 2246
refl 401
law 2360
subst 2359 395 1 1692 2361
subst 2352 2353 757 2358 2362
subst 2352 757 1 1658 2363
refl 2349
law 2365
subst 2351 401 1 2364 2366
+ 0 417
= 2344 2368
spec 56 0 263
refl 402
law 2371
subst 2369 55 0 2370 2372
subst 2346 2349 2 2367 2373
subst 2346 2 0 2348 2374
subst 2345 402 0 2375 2372
mp 715 2343 2376
subst 393 403 391 714 2377
refl 372
law 2379
subst 392 372 391 2378 2380
+ 51 401
+ 391 2382
+ 51 417
+ 423 2384
= 2385 423
imp 419 2386
imp 517 2387
+ 55 431
+ 51 436
+ 2389 2390
= 2391 442
imp 438 2392
imp 517 2393
all 2394
+ 55 452
+ 51 457
+ 2396 2397
= 2398 230
imp 459 2399
imp 535 2400
all 2401
all 2402
+ 55 473
+ 2404 549
= 2405 230
imp 475 2406
imp 535 2407
all 2408
all 2409
all 2410
spec 565 390 578
spec 2411 401 2412
spec 2403 54 2413
spec 2395 390 2414
spec 2388 0 2415
mp 517 2416 584
mp 405 2417 713
= 1 2382
= 373 391
+ 382 412
= 301 2421
= 1 0
+ 2421 0
= 380 2424
imp 2423 2425
imp 2422 2426
= 329 8
+ 329 1
= 2429 11
imp 2423 2430
imp 2428 2431
all 2432
= 357 8
+ 357 20
= 2435 11
imp 200 2436
imp 2434 2437
all 2438
all 2439
spec 207 373 263
spec 2440 1 2441
spec 2433 391 2442
spec 2427 2382 2443
= 301 0
+ 54 309
+ 54 300
= 2447 0
+ 385 54
+ 384 2449
+ 383 2450
+ 382 2451
+ 55 2452
+ 1330 2453
+ 1329 2452
= 2455 390
+ 408 54
+ 385 2457
+ 384 2458
+ 383 2459
+ 1339 2460
= 2461 412
+ 55 2460
+ 1345 2463
= 2464 423
imp 2462 2465
imp 407 2466
+ 427 54
+ 408 2468
+ 385 2469
+ 384 2470
+ 1352 2471
= 2472 8
+ 55 2471
+ 1358 2474
= 2475 442
imp 2473 2476
imp 407 2477
all 2478
+ 448 54
+ 427 2480
+ 408 2481
+ 385 2482
+ 1366 2483
= 2484 8
+ 55 2483
+ 1372 2486
= 2487 230
imp 2485 2488
imp 447 2489
all 2490
all 2491
+ 1385 477
= 2493 230
imp 1384 2494
imp 447 2495
all 2496
all 2497
all 2498
spec 493 1329 506
spec 2499 2452 2500
spec 2492 54 2501
spec 2479 390 2502
spec 2467 0 2503
mp 407 2504 512
+ 1328 2451
= 2506 389
+ 1338 2459
= 2508 411
+ 55 2459
+ 1403 2510
= 2511 520
imp 2509 2512
imp 407 2513
+ 1351 2470
= 2515 8
+ 55 2470
+ 1411 2517
= 2518 442
imp 2516 2519
imp 407 2520
all 2521
+ 1365 2482
= 2523 8
+ 55 2482
+ 1420 2525
= 2526 230
imp 2524 2527
imp 447 2528
all 2529
all 2530
+ 1430 477
= 2532 230
imp 1429 2533
imp 447 2534
all 2535
all 2536
all 2537
spec 493 1328 506
spec 2538 2451 2539
spec 2531 54 2540
spec 2522 389 2541
spec 2514 8 2542
mp 407 2543 512
+ 1043 2450
= 2545 388
+ 1054 2458
= 2547 410
+ 55 2458
+ 1448 2549
= 2550 590
imp 2548 2551
imp 407 2552
+ 1069 2469
= 2554 8
+ 55 2469
+ 1456 2556
= 2557 442
imp 2555 2558
imp 407 2559
all 2560
+ 1085 2481
= 2562 8
+ 55 2481
+ 1465 2564
= 2565 230
imp 2563 2566
imp 447 2567
all 2568
all 2569
+ 1475 477
= 2571 230
imp 1474 2572
imp 447 2573
all 2574
all 2575
all 2576
spec 493 1043 506
spec 2577 2450 2578
spec 2570 54 2579
spec 2561 388 2580
spec 2553 20 2581
mp 407 2582 512
+ 1038 2449
= 2584 387
+ 1050 2457
= 2586 409
+ 55 2457
+ 1213 2588
= 2589 635
imp 2587 2590
imp 407 2591
+ 1065 2468
= 2593 8
+ 55 2468
+ 1221 2595
= 2596 442
imp 2594 2597
imp 407 2598
all 2599
+ 1081 2480
= 2601 8
+ 55 2480
+ 1230 2603
= 2604 230
imp 2602 2605
imp 447 2606
all 2607
all 2608
spec 1522 2449 1523
spec 2609 54 2610
spec 2600 387 2611
spec 2592 96 2612
mp 407 2613 512
+ 55 54
+ 1255 2615
= 2616 678
imp 1254 2617
imp 407 2618
= 2616 442
imp 1260 2620
imp 407 2621
all 2622
= 2616 230
imp 1260 2624
imp 447 2625
all 2626
all 2627
+ 1255 477
= 2629 230
imp 1271 2630
imp 447 2631
all 2632
all 2633
all 2634
spec 493 54 506
spec 2635 54 2636
spec 2628 54 2637
spec 2623 386 2638
spec 2619 111 2639
mp 407 2640 512
mp 1254 2641 1293
mp 2585 2614 2642
mp 2546 2583 2643
mp 2507 2544 2644
mp 2456 2505 2645
= 309 2453
= 300 0
= 2447 1558
imp 2648 2649
imp 1556 2650
= 328 0
+ 54 328
= 2653 11
imp 2652 2654
imp 1562 2655
all 2656
spec 1572 309 1573
spec 2657 1330 2658
spec 2651 2453 2659
mp 1554 2660 1631
+ 212 2450
+ 382 2662
+ 55 2663
+ 2664 1914
+ 2663 1913
= 2666 2452
+ 396 2458
+ 383 2668
+ 2669 1919
= 2670 2460
+ 55 2669
+ 2672 1922
= 2673 2463
imp 2671 2674
imp 517 2675
+ 397 2469
+ 384 2677
+ 2678 1928
= 2679 8
+ 55 2678
+ 2681 1931
= 2682 442
imp 2680 2683
imp 517 2684
all 2685
+ 413 2481
+ 385 2687
+ 2688 1938
= 2689 8
+ 55 2688
+ 2691 1941
= 2692 230
imp 2690 2693
imp 535 2694
all 2695
all 2696
+ 469 54
+ 448 2698
+ 432 2699
+ 408 2700
+ 2701 96
= 2702 8
+ 55 2701
+ 2704 549
= 2705 230
imp 2703 2706
imp 535 2707
all 2708
all 2709
all 2710
spec 565 2663 578
spec 2711 1913 2712
spec 2697 54 2713
spec 2686 2452 2714
spec 2676 0 2715
mp 517 2716 584
+ 2662 1912
= 2718 2451
+ 2668 1918
= 2720 2459
+ 55 2668
+ 2722 1972
= 2723 2510
imp 2721 2724
imp 517 2725
+ 2677 1927
= 2727 8
+ 55 2677
+ 2729 1979
= 2730 442
imp 2728 2731
imp 517 2732
all 2733
+ 2687 1937
= 2735 8
+ 55 2687
+ 2737 1987
= 2738 230
imp 2736 2739
imp 535 2740
all 2741
all 2742
+ 2700 96
= 2744 8
+ 55 2700
+ 2746 549
= 2747 230
imp 2745 2748
imp 535 2749
all 2750
all 2751
all 2752
spec 565 2662 578
spec 2753 1912 2754
spec 2743 54 2755
spec 2734 2451 2756
spec 2726 8 2757
mp 517 2758 584
+ 2450 399
= 2760 2450
+ 2458 415
= 2762 2458
+ 51 2458
+ 2764 2014
= 2765 2549
imp 2763 2766
imp 407 2767
+ 2469 434
= 2769 8
+ 51 2469
+ 2771 2021
= 2772 442
imp 2770 2773
imp 407 2774
all 2775
+ 2481 455
= 2777 8
+ 51 2481
+ 2779 2029
= 2780 230
imp 2778 2781
imp 447 2782
all 2783
all 2784
+ 2699 96
= 2786 8
+ 51 2699
+ 2788 477
= 2789 230
imp 2787 2790
imp 447 2791
all 2792
all 2793
all 2794
spec 493 2450 506
spec 2795 399 2796
spec 2785 54 2797
spec 2776 2450 2798
spec 2768 20 2799
mp 407 2800 512
+ 2449 398
= 2802 2449
+ 2457 414
= 2804 2457
+ 2588 636
= 2806 2588
imp 2805 2807
imp 517 2808
+ 2468 433
= 2810 8
+ 2595 644
= 2812 442
imp 2811 2813
imp 517 2814
all 2815
+ 2480 454
= 2817 8
+ 2603 653
= 2819 230
imp 2818 2820
imp 535 2821
all 2822
all 2823
+ 2698 96
= 2825 8
+ 55 2698
+ 2827 549
= 2828 230
imp 2826 2829
imp 535 2830
all 2831
all 2832
all 2833
spec 565 2449 578
spec 2834 398 2835
spec 2824 54 2836
spec 2816 2449 2837
spec 2809 96 2838
mp 517 2839 584
+ 2615 679
= 2841 2615
imp 517 2842
imp 517 2843
= 2841 442
imp 1533 2845
imp 517 2846
all 2847
= 2841 230
imp 1533 2849
imp 535 2850
all 2851
all 2852
+ 2615 549
= 2854 230
imp 1271 2855
imp 535 2856
all 2857
all 2858
all 2859
spec 565 54 578
spec 2860 1 2861
spec 2853 54 2862
spec 2848 54 2863
spec 2844 111 2864
mp 517 2865 584
mp 517 2866 584
mp 2803 2840 2867
mp 2761 2801 2868
mp 2719 2759 2869
mp 2667 2717 2870
= 308 2664
+ 382 2669
= 299 2873
+ 2873 0
= 300 2875
imp 1896 2876
imp 2874 2877
= 327 8
= 328 11
imp 1557 2880
imp 2879 2881
all 2882
= 355 8
+ 355 20
= 2885 11
imp 200 2886
imp 2884 2887
all 2888
all 2889
spec 207 308 263
spec 2890 20 2891
spec 2883 2664 2892
spec 2878 1914 2893
= 299 0
+ 382 751
+ 51 2896
+ 55 1041
+ 2897 2898
+ 2896 1041
= 2900 2663
+ 383 765
+ 2902 1053
= 2903 2669
+ 51 2902
+ 55 1053
+ 2905 2906
= 2907 2672
imp 2904 2908
imp 407 2909
+ 384 781
+ 2911 1068
= 2912 8
+ 51 2911
+ 55 1068
+ 2914 2915
= 2916 442
imp 2913 2917
imp 407 2918
all 2919
+ 385 800
+ 2921 1084
= 2922 8
+ 51 2921
+ 55 1084
+ 2924 2925
= 2926 230
imp 2923 2927
imp 447 2928
all 2929
all 2930
+ 469 1
+ 453 2932
+ 432 2933
+ 408 2934
+ 2935 96
= 2936 8
+ 51 2935
+ 2938 477
= 2939 230
imp 2937 2940
imp 447 2941
all 2942
all 2943
all 2944
spec 493 2896 506
spec 2945 1041 2946
spec 2931 54 2947
spec 2920 2663 2948
spec 2910 0 2949
mp 407 2950 512
+ 751 1040
= 2952 2662
+ 765 1052
= 2954 2668
+ 55 765
+ 2956 1122
= 2957 2722
imp 2955 2958
imp 517 2959
+ 781 1067
= 2961 8
+ 55 781
+ 2963 1130
= 2964 442
imp 2962 2965
imp 517 2966
all 2967
+ 800 1083
= 2969 8
+ 55 800
+ 2971 1139
= 2972 230
imp 2970 2973
imp 535 2974
all 2975
all 2976
+ 2934 96
= 2978 8
+ 55 2934
+ 2980 549
= 2981 230
imp 2979 2982
imp 535 2983
all 2984
all 2985
all 2986
spec 565 751 578
spec 2987 1040 2988
spec 2977 54 2989
spec 2968 2662 2990
spec 2960 8 2991
mp 517 2992 584
+ 750 1039
= 2994 2450
+ 764 1051
= 2996 2458
+ 893 1167
= 2998 2764
imp 2997 2999
imp 758 3000
+ 780 1066
= 3002 8
+ 901 1175
= 3004 788
imp 3003 3005
imp 758 3006
all 3007
+ 799 1082
= 3009 8
+ 910 1184
= 3011 230
imp 3010 3012
imp 793 3013
all 3014
all 3015
+ 2933 96
= 3017 8
+ 51 2933
+ 3019 549
= 3020 230
imp 3018 3021
imp 793 3022
all 3023
all 3024
all 3025
spec 834 750 835
spec 3026 1039 3027
spec 3016 1 3028
spec 3008 2450 3029
spec 3001 20 3030
mp 758 3031 841
+ 749 1038
= 3033 2449
+ 763 1050
= 3035 2457
+ 938 1212
= 3037 2588
imp 3036 3038
imp 407 3039
+ 779 1065
= 3041 8
+ 946 1220
= 3043 442
imp 3042 3044
imp 407 3045
all 3046
+ 798 1081
= 3048 8
+ 955 1229
= 3050 230
imp 3049 3051
imp 447 3052
all 3053
all 3054
+ 2932 96
= 3056 8
+ 51 2932
+ 3058 477
= 3059 230
imp 3057 3060
imp 447 3061
all 3062
all 3063
all 3064
spec 493 749 506
spec 3065 1038 3066
spec 3055 54 3067
spec 3047 2449 3068
spec 3040 96 3069
mp 407 3070 512
+ 979 1255
= 3072 2615
imp 407 3073
imp 517 3074
= 3072 442
imp 2095 3076
imp 517 3077
all 3078
= 3072 230
imp 2095 3080
imp 535 3081
all 3082
all 3083
+ 979 549
= 3085 230
imp 2105 3086
imp 535 3087
all 3088
all 3089
all 3090
spec 565 1 578
spec 3091 54 3092
spec 3084 54 3093
spec 3079 54 3094
spec 3075 111 3095
mp 517 3096 584
mp 407 3097 512
mp 3034 3071 3098
mp 2995 3032 3099
mp 2953 2993 3100
mp 2901 2951 3101
= 265 2898
= 307 2897
+ 395 2902
= 297 3105
= 298 0
+ 3105 0
= 299 3108
imp 3107 3109
imp 3106 3110
= 324 8
= 326 0
= 327 11
imp 3113 3114
imp 3112 3115
all 3116
= 352 8
+ 352 20
= 3119 11
imp 200 3120
imp 3118 3121
all 3122
all 3123
spec 207 307 263
spec 3124 265 3125
spec 3117 2897 3126
spec 3111 2898 3127
= 297 0
+ 1718 753
+ 1717 752
= 3131 2896
+ 1723 766
= 3133 2902
+ 1727 770
= 3135 2905
imp 3134 3136
imp 758 3137
+ 1733 782
= 3139 8
+ 1737 786
= 3141 788
imp 3140 3142
imp 758 3143
all 3144
+ 1744 801
= 3146 8
+ 1748 805
= 3148 230
imp 3147 3149
imp 793 3150
all 3151
all 3152
+ 432 1949
+ 408 3154
+ 3155 96
= 3156 8
+ 51 3155
+ 3158 549
= 3159 230
imp 3157 3160
imp 793 3161
all 3162
all 3163
all 3164
spec 834 1717 835
spec 3165 752 3166
spec 3153 1 3167
spec 3145 2896 3168
spec 3138 0 3169
mp 758 3170 841
+ 400 751
= 3172 751
+ 416 765
= 3174 765
+ 1778 848
= 3176 2956
imp 3175 3177
imp 517 3178
+ 435 781
= 3180 8
+ 1786 856
= 3182 442
imp 3181 3183
imp 517 3184
all 3185
+ 456 800
= 3187 8
+ 1795 865
= 3189 230
imp 3188 3190
imp 535 3191
all 3192
all 3193
+ 3154 96
= 3195 8
+ 55 3154
+ 3197 549
= 3198 230
imp 3196 3199
imp 535 3200
all 3201
all 3202
all 3203
spec 565 400 578
spec 3204 751 3205
spec 3194 54 3206
spec 3186 751 3207
spec 3179 8 3208
mp 517 3209 584
+ 399 750
= 3211 750
+ 415 764
= 3213 764
+ 591 893
= 3215 893
imp 3214 3216
imp 758 3217
+ 434 780
= 3219 8
+ 599 901
= 3221 788
imp 3220 3222
imp 758 3223
all 3224
+ 455 799
= 3226 8
+ 608 910
= 3228 230
imp 3227 3229
imp 793 3230
all 3231
all 3232
+ 51 1949
+ 3234 549
= 3235 230
imp 2037 3236
imp 793 3237
all 3238
all 3239
all 3240
spec 834 399 835
spec 3241 750 3242
spec 3233 1 3243
spec 3225 750 3244
spec 3218 20 3245
mp 758 3246 841
+ 398 749
= 3248 749
+ 414 763
= 3250 763
+ 636 938
= 3252 938
imp 3251 3253
imp 758 3254
+ 433 779
= 3256 8
+ 644 946
= 3258 788
imp 3257 3259
imp 758 3260
all 3261
+ 454 798
= 3263 8
+ 653 955
= 3265 230
imp 3264 3266
imp 793 3267
all 3268
all 3269
spec 2084 749 2085
spec 3270 1 3271
spec 3262 749 3272
spec 3255 96 3273
mp 758 3274 841
+ 679 979
= 3276 979
imp 758 3277
imp 407 3278
= 757 8
= 3276 442
imp 3280 3281
imp 407 3282
all 3283
= 3276 230
imp 3280 3285
imp 447 3286
all 3287
all 3288
+ 679 477
= 3290 230
imp 2105 3291
imp 447 3292
all 3293
all 3294
all 3295
spec 493 1 506
spec 3296 1 3297
spec 3289 54 3298
spec 3284 1 3299
spec 3279 111 3300
mp 407 3301 512
mp 758 3302 841
mp 3249 3275 3303
mp 3212 3247 3304
mp 3173 3210 3305
mp 3132 3171 3306
= 20 2215
+ 2215 0
= 297 3309
imp 1015 3310
imp 3308 3311
= 324 11
imp 1021 3313
imp 199 3314
all 3315
= 117 11
imp 200 3317
imp 2131 3318
all 3319
all 3320
spec 207 8 263
spec 3321 111 3322
spec 3316 1718 3323
spec 3312 753 3324
mp 1887 3325 2264
mp 1011 3326 2340
subst 3129 3130 2897 3307 3327
mp 3104 3128 3328
+ 1042 402
+ 1041 401
= 3331 1041
+ 1053 417
= 3333 1053
+ 1059 421
= 3335 2906
imp 3334 3336
imp 407 3337
+ 1068 436
= 3339 8
+ 1074 440
= 3341 442
imp 3340 3342
imp 407 3343
all 3344
+ 1084 457
= 3346 8
+ 1090 461
= 3348 230
imp 3347 3349
imp 447 3350
all 3351
all 3352
+ 1104 477
= 3354 230
imp 1103 3355
imp 447 3356
all 3357
all 3358
all 3359
spec 493 1041 506
spec 3360 401 3361
spec 3353 54 3362
spec 3345 1041 3363
spec 3338 0 3364
mp 407 3365 512
+ 1040 400
= 3367 1040
+ 1052 416
= 3369 1052
+ 1122 521
= 3371 1122
imp 3370 3372
imp 758 3373
+ 1067 435
= 3375 8
+ 1130 529
= 3377 788
imp 3376 3378
imp 758 3379
all 3380
+ 1083 456
= 3382 8
+ 1139 539
= 3384 230
imp 3383 3385
imp 793 3386
all 3387
all 3388
+ 1149 549
= 3390 230
imp 1148 3391
imp 793 3392
all 3393
all 3394
all 3395
spec 834 1040 835
spec 3396 400 3397
spec 3389 1 3398
spec 3381 1040 3399
spec 3374 8 3400
mp 758 3401 841
+ 1039 399
= 3403 1039
+ 1051 415
= 3405 1051
+ 1167 591
= 3407 1167
imp 3406 3408
imp 758 3409
+ 1066 434
= 3411 8
+ 1175 599
= 3413 788
imp 3412 3414
imp 758 3415
all 3416
+ 1082 455
= 3418 8
+ 1184 608
= 3420 230
imp 3419 3421
imp 793 3422
all 3423
all 3424
+ 1194 549
= 3426 230
imp 1193 3427
imp 793 3428
all 3429
all 3430
all 3431
spec 834 1039 835
spec 3432 399 3433
spec 3425 1 3434
spec 3417 1039 3435
spec 3410 20 3436
mp 758 3437 841
+ 1212 636
= 3439 1212
imp 1492 3440
imp 517 3441
+ 1220 644
= 3443 442
imp 1499 3444
imp 517 3445
all 3446
+ 1229 653
= 3448 230
imp 1507 3449
imp 535 3450
all 3451
all 3452
spec 1246 398 1247
spec 3453 54 3454
spec 3447 1038 3455
spec 3442 96 3456
mp 517 3457 584
mp 1490 3458 1548
mp 3404 3438 3459
mp 3368 3402 3460
mp 3332 3366 3461
= 264 1042
= 281 1301
= 298 1304
imp 88 3465
imp 3464 3466
= 353 8
+ 353 20
= 3469 11
imp 200 3470
imp 3468 3471
all 3472
all 3473
spec 207 264 263
spec 3474 0 3475
spec 1905 1042 3476
spec 3467 402 3477
= 281 0
+ 1334 1330
+ 1333 1329
= 3481 1041
+ 1342 1339
= 3483 1053
+ 1346 1345
= 3485 1059
imp 3484 3486
imp 758 3487
+ 1355 1352
= 3489 8
+ 1359 1358
= 3491 788
imp 3490 3492
imp 758 3493
all 3494
+ 1369 1366
= 3496 8
+ 1373 1372
= 3498 230
imp 3497 3499
imp 793 3500
all 3501
all 3502
+ 448 1948
+ 432 3504
+ 413 3505
+ 3506 96
= 3507 8
+ 51 3506
+ 3509 549
= 3510 230
imp 3508 3511
imp 793 3512
all 3513
all 3514
all 3515
spec 834 1333 835
spec 3516 1329 3517
spec 3503 1 3518
spec 3495 1041 3519
spec 3488 0 3520
mp 758 3521 841
+ 1332 1328
= 3523 1040
+ 1341 1338
= 3525 1052
+ 1404 1403
= 3527 1122
imp 3526 3528
imp 758 3529
+ 1354 1351
= 3531 8
+ 1412 1411
= 3533 788
imp 3532 3534
imp 758 3535
all 3536
+ 1368 1365
= 3538 8
+ 1421 1420
= 3540 230
imp 3539 3541
imp 793 3542
all 3543
all 3544
+ 3505 96
= 3546 8
+ 51 3505
+ 3548 549
= 3549 230
imp 3547 3550
imp 793 3551
all 3552
all 3553
all 3554
spec 834 1332 835
spec 3555 1328 3556
spec 3545 1 3557
spec 3537 1040 3558
spec 3530 8 3559
mp 758 3560 841
+ 1331 1043
= 3562 1039
+ 1340 1054
= 3564 1051
+ 1449 1448
= 3566 1167
imp 3565 3567
imp 758 3568
+ 1353 1069
= 3570 8
+ 1457 1456
= 3572 788
imp 3571 3573
imp 758 3574
all 3575
+ 1367 1085
= 3577 8
+ 1466 1465
= 3579 230
imp 3578 3580
imp 793 3581
all 3582
all 3583
+ 3504 96
= 3585 8
+ 51 3504
+ 3587 549
= 3588 230
imp 3586 3589
imp 793 3590
all 3591
all 3592
all 3593
spec 834 1331 835
spec 3594 1043 3595
spec 3584 1 3596
spec 3576 1039 3597
spec 3569 20 3598
mp 758 3599 841
+ 1493 1213
= 3601 1212
imp 2055 3602
imp 517 3603
+ 1500 1221
= 3605 442
imp 2061 3606
imp 517 3607
all 3608
+ 1508 1230
= 3610 230
imp 2068 3611
imp 535 3612
all 3613
all 3614
+ 55 1948
+ 3616 549
= 3617 230
imp 2076 3618
imp 535 3619
all 3620
all 3621
all 3622
spec 565 398 578
spec 3623 1038 3624
spec 3615 54 3625
spec 3609 1038 3626
spec 3604 96 3627
mp 517 3628 584
mp 2053 3629 2119
mp 3563 3600 3630
mp 3524 3561 3631
mp 3482 3522 3632
= 111 1633
+ 1633 0
= 281 3635
imp 1578 3636
imp 3634 3637
= 325 11
imp 1578 3639
imp 2136 3640
all 3641
= 219 8
+ 219 20
= 3644 11
imp 200 3645
imp 3643 3646
all 3647
all 3648
spec 207 96 263
spec 3649 54 3650
spec 3642 1334 3651
spec 3638 1330 3652
mp 1553 3653 1709
mp 1554 3654 1631
subst 3479 3480 1042 3633 3655
mp 3463 3478 3656
mp 715 3657 2376
subst 3107 3330 2898 3462 3658
mp 3103 3329 3659
subst 2895 2899 2664 3102 3660
mp 2872 2894 3661
mp 2124 3662 2210
subst 2648 2665 2453 2871 3663
mp 2647 2661 3664
subst 2448 2454 391 2646 3665
spec 210 309 263
subst 2445 2446 391 3666 3667
mp 2420 2444 3668
= 1 401
= 1 1579
imp 2423 3671
spec 216 1 1582
spec 3672 401 3673
= 1 400
= 1 213
imp 2423 3676
spec 1591 1 1592
spec 3677 400 3678
= 1 399
= 1 1588
imp 2423 3681
spec 1601 1 1602
spec 3682 399 3683
= 1 398
= 1 1598
imp 2423 3686
spec 1611 1 1612
spec 3687 398 3688
= 1 1
= 1 1608
imp 2423 3691
spec 1621 1 1622
spec 3692 1 3693
refl 1
law 3695
mp 3690 3694 3696
mp 3685 3689 3697
mp 3680 3684 3698
mp 3675 3679 3699
mp 3670 3674 3700
mp 2419 3669 3701
subst 381 2383 391 2418 3702
subst 381 391 372 2381 3703
mp 378 379 3704
intro 3705
mp 323 376 3706
+ 313 0
= 3708 299
imp 3709 83
all 3710
imp 3711 83
+ 334 0
= 3713 327
imp 3714 83
all 3715
imp 3716 83
+ 327 8
= 340 3718
imp 3719 83
all 3720
imp 3721 83
imp 92 3722
imp 3717 3723
+ 731 0
= 3725 355
imp 3726 83
all 3727
imp 3728 83
+ 733 0
+ 355 8
= 3730 3731
imp 3732 83
all 3733
imp 3734 83
imp 92 3735
imp 3729 3736
all 3737
s 351
+ 353 220
+ 3739 3740
+ 3741 468
+ 3742 0
= 3743 96
imp 3744 83
all 3745
imp 3746 83
+ 3742 20
+ 3748 0
= 3749 119
imp 3750 83
all 3751
imp 3752 83
imp 92 3753
imp 3747 3754
all 3755
all 3756
spec 128 371 263
spec 3757 308 3758
spec 3738 0 3759
spec 3724 20 3760
= 274 298
imp 3762 83
all 3763
imp 3764 83
+ 312 0
= 3766 297
imp 3767 83
all 3768
imp 3769 83
+ 333 0
= 3771 324
imp 3772 83
all 3773
imp 3774 83
+ 219 0
= 3776 8
imp 3777 83
all 3778
imp 3779 83
+ 324 8
= 3713 3781
imp 3782 83
all 3783
imp 3784 83
imp 3780 3785
imp 3775 3786
+ 730 0
= 3788 352
imp 3789 83
all 3790
imp 3791 83
+ 1027 0
+ 352 8
= 3793 3794
imp 3795 83
all 3796
imp 3797 83
imp 92 3798
imp 3792 3799
all 3800
+ 3741 0
= 3802 96
imp 3803 83
all 3804
imp 3805 83
+ 3741 20
+ 3807 0
= 3808 119
imp 3809 83
all 3810
imp 3811 83
imp 92 3812
imp 3806 3813
all 3814
all 3815
spec 128 370 263
spec 3816 307 3817
spec 3801 111 3818
spec 3787 265 3819
+ 311 0
= 3821 220
imp 3822 83
all 3823
imp 3824 83
+ 331 0
= 3826 96
imp 3827 83
all 3828
imp 3829 83
+ 332 0
= 3831 8
imp 3832 83
all 3833
imp 3834 83
= 3771 119
imp 3836 83
all 3837
imp 3838 83
imp 3835 3839
imp 3830 3840
+ 728 0
= 3842 111
imp 3843 83
all 3844
imp 3845 83
+ 1315 0
+ 111 8
= 3847 3848
imp 3849 83
all 3850
imp 3851 83
imp 92 3852
imp 3846 3853
all 3854
+ 3739 0
= 3856 96
imp 3857 83
all 3858
imp 3859 83
+ 3739 20
+ 3861 0
= 3862 119
imp 3863 83
all 3864
imp 3865 83
imp 92 3866
imp 3860 3867
all 3868
all 3869
spec 128 249 263
spec 3870 8 3871
spec 3855 271 3872
spec 3841 111 3873
mp 260 3874 263
imp 1303 3835
spec 94 271 263
spec 3876 111 3877
mp 272 3878 263
mp 3825 3875 3879
mp 3770 3820 3880
= 111 265
imp 1015 3780
spec 94 111 263
spec 3883 265 3884
= 0 298
refl 265
law 3887
subst 3886 265 111 263 3888
mp 3882 3885 3889
mp 3765 3881 3890
mp 3712 3761 3891
mp 183 3892 263
mp 319 3707 3893
mp 306 310 3894
intro 3895
mp 294 296 3896
intro 3897
= 3826 281
imp 3899 83
all 3900
imp 3901 83
imp 3902 83
= 3842 8
imp 3904 83
all 3905
imp 3906 83
imp 3907 83
= 11 219
imp 3909 83
all 3910
imp 3911 83
imp 3908 3912
spec 197 111 263
spec 3913 264 3914
+ 220 281
s 3916
+ 3917 0
= 3918 3916
imp 3919 83
all 3920
imp 3921 83
+ 111 264
spec 143 3923 263
+ 255 331
+ 3925 0
= 3926 3916
imp 3927 83
all 3928
imp 3929 83
= 3918 3925
imp 3931 83
all 3932
imp 3933 83
+ 219 325
s 3935
+ 3936 0
+ 331 728
= 3937 3938
imp 3939 83
all 3940
imp 3941 83
+ 3938 0
= 3943 8
imp 3944 83
all 3945
imp 3946 83
= 3937 8
imp 3948 83
all 3949
imp 3950 83
imp 3947 3951
imp 3942 3952
+ 351 353
s 3954
+ 3955 0
= 3956 20
imp 3957 83
all 3958
imp 3959 83
= 3956 8
imp 3961 83
all 3962
imp 3963 83
imp 92 3964
imp 3960 3965
all 3966
+ 249 255
s 3923
spec 109 3969 263
spec 3967 3968 3970
spec 3953 3923 3971
+ 3969 1
= 3973 3968
spec 3932 1 263
+ 3917 1
= 3976 0
+ 212 388
+ 395 3978
+ 51 3979
= 0 3925
= 3925 0
+ 396 2449
+ 212 3983
+ 395 3984
+ 51 3985
+ 1042 3986
+ 1041 3985
= 3988 3979
+ 397 2457
+ 396 3990
+ 212 3991
+ 1053 3992
+ 396 410
+ 212 3994
= 3993 3995
+ 51 3992
+ 1059 3997
+ 51 3995
= 3998 3999
imp 3996 4000
imp 758 4001
+ 413 2468
+ 397 4003
+ 396 4004
+ 1068 4005
= 4006 8
+ 51 4005
+ 1074 4008
= 4009 788
imp 4007 4010
imp 758 4011
all 4012
+ 432 2480
+ 413 4014
+ 397 4015
+ 1084 4016
= 4017 8
+ 51 4016
+ 1090 4019
= 4020 230
imp 4018 4021
imp 793 4022
all 4023
all 4024
spec 1111 3985 1112
spec 4025 1 4026
spec 4013 3979 4027
spec 4002 0 4028
mp 758 4029 841
+ 1040 3984
= 4031 3978
+ 1052 3991
= 4033 3994
+ 51 3991
+ 1122 4035
+ 51 3994
= 4036 4037
imp 4034 4038
imp 758 4039
+ 1067 4004
= 4041 8
+ 51 4004
+ 1130 4043
= 4044 788
imp 4042 4045
imp 758 4046
all 4047
+ 1083 4015
= 4049 8
+ 51 4015
+ 1139 4051
= 4052 230
imp 4050 4053
imp 793 4054
all 4055
all 4056
spec 3396 3984 3397
spec 4057 1 4058
spec 4048 3978 4059
spec 4040 8 4060
mp 758 4061 841
+ 1039 3983
= 4063 388
+ 1051 3990
= 4065 410
+ 51 3990
+ 1167 4067
+ 51 410
= 4068 4069
imp 4066 4070
imp 758 4071
+ 1066 4003
= 4073 8
+ 51 4003
+ 1175 4075
= 4076 788
imp 4074 4077
imp 758 4078
all 4079
+ 1082 4014
= 4081 8
+ 51 4014
+ 1184 4083
= 4084 230
imp 4082 4085
imp 793 4086
all 4087
all 4088
spec 3432 3983 3433
spec 4089 1 4090
spec 4080 388 4091
spec 4072 20 4092
mp 758 4093 841
+ 51 2457
+ 1212 4095
= 4096 635
imp 2587 4097
imp 517 4098
+ 51 2468
+ 1220 4100
= 4101 442
imp 2594 4102
imp 517 4103
all 4104
+ 51 2480
+ 1229 4106
= 4107 230
imp 2602 4108
imp 535 4109
all 4110
all 4111
spec 1246 2449 1247
spec 4112 54 4113
spec 4105 387 4114
spec 4099 96 4115
mp 517 4116 584
mp 2585 4117 2642
mp 4064 4094 4118
mp 4032 4062 4119
mp 3989 4030 4120
= 255 3986
= 331 0
= 3925 1304
imp 4123 4124
imp 1302 4125
= 728 0
= 3938 11
imp 4127 4128
imp 1308 4129
all 4130
spec 1320 255 1321
spec 4131 1042 4132
spec 4126 3986 4133
mp 1300 4134 1713
= 566 0
+ 1330 753
+ 1329 752
= 4138 3985
+ 1339 766
= 4140 3992
+ 1345 770
= 4142 3997
imp 4141 4143
imp 758 4144
+ 1352 782
= 4146 8
+ 1358 786
= 4148 788
imp 4147 4149
imp 758 4150
all 4151
+ 1366 801
= 4153 8
+ 1372 805
= 4155 230
imp 4154 4156
imp 793 4157
all 4158
all 4159
spec 1392 752 1393
spec 4160 1 4161
spec 4152 3985 4162
spec 4145 0 4163
mp 758 4164 841
+ 1328 751
= 4166 3984
+ 1338 765
= 4168 3991
+ 1403 848
= 4170 4035
imp 4169 4171
imp 758 4172
+ 1351 781
= 4174 8
+ 1411 856
= 4176 788
imp 4175 4177
imp 758 4178
all 4179
+ 1365 800
= 4181 8
+ 1420 865
= 4183 230
imp 4182 4184
imp 793 4185
all 4186
all 4187
spec 1437 751 1438
spec 4188 1 4189
spec 4180 3984 4190
spec 4173 8 4191
mp 758 4192 841
+ 1043 750
= 4194 3983
+ 1054 764
= 4196 3990
+ 1448 893
= 4198 4067
imp 4197 4199
imp 758 4200
+ 1069 780
= 4202 8
+ 1456 901
= 4204 788
imp 4203 4205
imp 758 4206
all 4207
+ 1085 799
= 4209 8
+ 1465 910
= 4211 230
imp 4210 4212
imp 793 4213
all 4214
all 4215
spec 1482 750 1483
spec 4216 1 4217
spec 4208 3983 4218
spec 4201 20 4219
mp 758 4220 841
+ 1038 749
= 4222 2449
+ 1050 763
= 4224 2457
+ 1213 938
= 4226 4095
imp 4225 4227
imp 758 4228
+ 1065 779
= 4230 8
+ 1221 946
= 4232 788
imp 4231 4233
imp 758 4234
all 4235
+ 1081 798
= 4237 8
+ 1230 955
= 4239 230
imp 4238 4240
imp 793 4241
all 4242
all 4243
spec 1876 749 1877
spec 4244 1 4245
spec 4236 2449 4246
spec 4229 96 4247
mp 758 4248 841
+ 1255 979
= 4250 2615
imp 517 4251
imp 407 4252
= 4250 442
imp 1533 4254
imp 407 4255
all 4256
= 4250 230
imp 1533 4258
imp 447 4259
all 4260
all 4261
spec 2635 1 2636
spec 4262 54 4263
spec 4257 54 4264
spec 4253 111 4265
mp 407 4266 512
mp 517 4267 584
mp 4223 4249 4268
mp 4195 4221 4269
mp 4167 4193 4270
mp 4139 4165 4271
= 566 1558
imp 1015 4273
imp 1556 4274
+ 54 219
= 4276 11
imp 1021 4277
imp 1562 4278
all 4279
spec 1572 111 1573
spec 4280 1330 4281
spec 4275 753 4282
mp 1554 4283 1631
mp 1011 4284 2340
subst 4136 4137 3986 4272 4285
spec 210 111 263
subst 4123 1326 3986 4286 4287
mp 4122 4135 4288
subst 3982 3987 3980 4121 4289
refl 3968
law 4291
subst 3981 3968 3980 4290 4292
+ 3980 2382
+ 3979 401
= 4295 3979
+ 3995 417
= 4297 3995
+ 3999 2384
= 4299 3999
imp 4298 4300
imp 758 4301
+ 397 429
+ 396 4303
+ 4304 436
= 4305 8
+ 51 4304
+ 4307 2390
= 4308 788
imp 4306 4309
imp 758 4310
all 4311
+ 413 450
+ 397 4313
+ 4314 457
= 4315 8
+ 51 4314
+ 4317 2397
= 4318 230
imp 4316 4319
imp 793 4320
all 4321
all 4322
+ 432 471
+ 413 4324
+ 4325 96
= 4326 8
+ 51 4325
+ 4328 549
= 4329 230
imp 4327 4330
imp 793 4331
all 4332
all 4333
all 4334
spec 834 3979 835
spec 4335 401 4336
spec 4323 1 4337
spec 4312 3979 4338
spec 4302 0 4339
mp 758 4340 841
+ 3978 400
= 4342 3978
+ 3994 416
= 4344 3994
+ 4037 521
= 4346 4037
imp 4345 4347
imp 758 4348
+ 4303 435
= 4350 8
+ 51 4303
+ 4352 529
= 4353 788
imp 4351 4354
imp 758 4355
all 4356
+ 4313 456
= 4358 8
+ 51 4313
+ 4360 539
= 4361 230
imp 4359 4362
imp 793 4363
all 4364
all 4365
+ 4324 96
= 4367 8
+ 51 4324
+ 4369 549
= 4370 230
imp 4368 4371
imp 793 4372
all 4373
all 4374
all 4375
spec 834 3978 835
spec 4376 400 4377
spec 4366 1 4378
spec 4357 3978 4379
spec 4349 8 4380
mp 758 4381 841
+ 4069 591
= 4383 4069
imp 589 4384
imp 758 4385
+ 51 429
+ 4387 599
= 4388 788
imp 597 4389
imp 758 4390
all 4391
+ 51 450
+ 4393 608
= 4394 230
imp 606 4395
imp 793 4396
all 4397
all 4398
+ 51 471
+ 4400 549
= 4401 230
imp 616 4402
imp 793 4403
all 4404
all 4405
all 4406
spec 834 388 835
spec 4407 399 4408
spec 4399 1 4409
spec 4392 388 4410
spec 4386 20 4411
mp 758 4412 841
mp 587 4413 711
mp 4343 4382 4414
mp 4296 4341 4415
= 3969 3980
+ 395 3995
= 3917 4418
+ 4418 0
= 3976 4420
imp 2423 4421
imp 4419 4422
= 3936 8
+ 3936 1
= 4425 11
imp 2423 4426
imp 4424 4427
all 4428
= 3955 8
+ 3955 20
= 4431 11
imp 200 4432
imp 4430 4433
all 4434
all 4435
spec 207 3969 263
spec 4436 1 4437
spec 4429 3980 4438
spec 4423 2382 4439
= 3917 0
+ 54 3923
+ 54 3916
= 4443 0
+ 395 2662
+ 51 4445
+ 1330 4446
+ 1329 4445
= 4448 3979
+ 212 2668
+ 1339 4450
= 4451 3995
+ 51 4450
+ 1345 4453
= 4454 3999
imp 4452 4455
imp 758 4456
+ 396 2677
+ 1352 4458
= 4459 8
+ 51 4458
+ 1358 4461
= 4462 788
imp 4460 4463
imp 758 4464
all 4465
+ 397 2687
+ 1366 4467
= 4468 8
+ 51 4467
+ 1372 4470
= 4471 230
imp 4469 4472
imp 793 4473
all 4474
all 4475
spec 1392 4445 1393
spec 4476 1 4477
spec 4466 3979 4478
spec 4457 0 4479
mp 758 4480 841
+ 1328 2662
= 4482 3978
+ 1338 2668
= 4484 3994
+ 51 2668
+ 1403 4486
= 4487 4037
imp 4485 4488
imp 758 4489
+ 1351 2677
= 4491 8
+ 51 2677
+ 1411 4493
= 4494 788
imp 4492 4495
imp 758 4496
all 4497
+ 1365 2687
= 4499 8
+ 51 2687
+ 1420 4501
= 4502 230
imp 4500 4503
imp 793 4504
all 4505
all 4506
spec 1437 2662 1438
spec 4507 1 4508
spec 4498 3978 4509
spec 4490 8 4510
mp 758 4511 841
+ 1448 2764
= 4513 4069
imp 2548 4514
imp 758 4515
+ 1456 2771
= 4517 788
imp 2555 4518
imp 758 4519
all 4520
+ 1465 2779
= 4522 230
imp 2563 4523
imp 793 4524
all 4525
all 4526
spec 1482 2450 1483
spec 4527 1 4528
spec 4521 388 4529
spec 4516 20 4530
mp 758 4531 841
mp 2546 4532 2643
mp 4483 4512 4533
mp 4449 4481 4534
= 3923 4446
= 3916 0
= 4443 1558
imp 4537 4538
imp 1556 4539
= 3935 0
+ 54 3935
= 4542 11
imp 4541 4543
imp 1562 4544
all 4545
spec 1572 3923 1573
spec 4546 1330 4547
spec 4540 4446 4548
mp 1554 4549 1631
+ 753 1042
+ 752 1041
= 4552 4445
+ 766 1053
= 4554 4450
+ 770 1059
= 4556 4453
imp 4555 4557
imp 758 4558
+ 782 1068
= 4560 8
+ 786 1074
= 4562 788
imp 4561 4563
imp 758 4564
all 4565
+ 801 1084
= 4567 8
+ 805 1090
= 4569 230
imp 4568 4570
imp 793 4571
all 4572
all 4573
+ 413 2934
+ 4575 96
= 4576 8
+ 51 4575
+ 4578 549
= 4579 230
imp 4577 4580
imp 793 4581
all 4582
all 4583
all 4584
spec 834 752 835
spec 4585 1041 4586
spec 4574 1 4587
spec 4566 4445 4588
spec 4559 0 4589
mp 758 4590 841
+ 848 1122
= 4592 4486
imp 2955 4593
imp 758 4594
+ 856 1130
= 4596 788
imp 2962 4597
imp 758 4598
all 4599
+ 865 1139
= 4601 230
imp 2970 4602
imp 793 4603
all 4604
all 4605
+ 51 2934
+ 4607 549
= 4608 230
imp 2979 4609
imp 793 4610
all 4611
all 4612
all 4613
spec 834 751 835
spec 4614 1040 4615
spec 4606 1 4616
spec 4600 2662 4617
spec 4595 8 4618
mp 758 4619 841
mp 2953 4620 3100
mp 4553 4591 4621
= 220 2270
+ 2270 0
= 3916 4624
imp 3479 4625
imp 4623 4626
= 325 0
= 3935 11
imp 4628 4629
imp 3643 4630
all 4631
= 351 8
+ 351 20
= 4634 11
imp 200 4635
imp 4633 4636
all 4637
all 4638
spec 207 111 263
spec 4639 264 4640
spec 4632 753 4641
spec 4627 1042 4642
mp 1011 4643 2340
mp 3463 4644 3656
subst 4537 4551 4446 4622 4645
mp 4536 4550 4646
subst 4444 4447 3980 4535 4647
spec 210 3923 263
subst 4441 4442 3980 4648 4649
mp 4417 4440 4650
mp 2419 4651 3701
subst 3977 4294 3980 4416 4652
subst 3977 3980 3968 4293 4653
mp 3974 3975 4654
intro 4655
mp 3934 3972 4656
= 256 220
imp 4658 83
all 4659
imp 4660 83
= 3826 219
imp 4662 83
all 4663
imp 4664 83
+ 219 8
= 3943 4666
imp 4667 83
all 4668
imp 4669 83
imp 3907 4670
imp 4665 4671
= 3842 351
imp 4673 83
all 4674
imp 4675 83
+ 351 8
= 3847 4677
imp 4678 83
all 4679
imp 4680 83
imp 92 4681
imp 4676 4682
all 4683
spec 3870 111 3871
spec 4684 255 4685
spec 4672 264 4686
mp 4661 4687 263
mp 3902 4688 263
mp 3930 4657 4689
mp 3922 3924 4690
intro 4691
mp 3903 3915 4692
mp 286 263 4693
mp 287 3898 4694
intro 4695
= 3826 264
imp 4697 83
all 4698
imp 4699 83
imp 4700 83
spec 3913 270 3914
+ 220 264
s 4703
+ 4704 0
= 4705 4703
imp 4706 83
all 4707
imp 4708 83
+ 111 270
spec 143 4710 263
+ 249 331
+ 4712 0
= 4713 4703
imp 4714 83
all 4715
imp 4716 83
= 4705 4712
imp 4718 83
all 4719
imp 4720 83
+ 219 281
s 4722
+ 4723 0
+ 255 728
= 4724 4725
imp 4726 83
all 4727
imp 4728 83
+ 4725 0
= 4730 8
imp 4731 83
all 4732
imp 4733 83
= 4724 8
imp 4735 83
all 4736
imp 4737 83
imp 4734 4738
imp 4729 4739
+ 351 325
s 4741
+ 4742 0
= 4743 20
imp 4744 83
all 4745
imp 4746 83
= 4743 8
imp 4748 83
all 4749
imp 4750 83
imp 92 4751
imp 4747 4752
all 4753
+ 130 255
s 4710
spec 109 4756 263
spec 4754 4755 4757
spec 4740 4710 4758
+ 4756 1
= 4760 4755
spec 4719 1 263
+ 4704 1
= 4763 0
+ 396 387
+ 383 4765
+ 395 4766
+ 51 4767
= 0 4712
= 4712 0
+ 1716 3986
+ 1715 3985
= 4772 4767
+ 1722 3992
+ 397 409
+ 384 4775
+ 212 4776
= 4774 4777
+ 1726 3997
+ 51 4777
= 4779 4780
imp 4778 4781
imp 758 4782
+ 1732 4005
= 4784 8
+ 1736 4008
= 4786 788
imp 4785 4787
imp 758 4788
all 4789
+ 1743 4016
= 4791 8
+ 1747 4019
= 4793 230
imp 4792 4794
imp 793 4795
all 4796
all 4797
spec 1766 3985 1767
spec 4798 1 4799
spec 4790 4767 4800
spec 4783 0 4801
mp 758 4802 841
+ 1044 3984
= 4804 4766
+ 1055 3991
= 4806 4776
+ 1777 4035
+ 51 4776
= 4808 4809
imp 4807 4810
imp 758 4811
+ 1070 4004
= 4813 8
+ 1785 4043
= 4815 788
imp 4814 4816
imp 758 4817
all 4818
+ 1086 4015
= 4820 8
+ 1794 4051
= 4822 230
imp 4821 4823
imp 793 4824
all 4825
all 4826
+ 1804 549
= 4828 230
imp 1803 4829
imp 793 4830
all 4831
all 4832
all 4833
spec 834 1044 835
spec 4834 3984 4835
spec 4827 1 4836
spec 4819 4766 4837
spec 4812 8 4838
mp 758 4839 841
+ 1043 3983
= 4841 4765
+ 1054 3990
= 4843 4775
+ 1168 4067
+ 55 4775
= 4845 4846
imp 4844 4847
imp 517 4848
+ 1069 4003
= 4850 8
+ 1176 4075
= 4852 442
imp 4851 4853
imp 517 4854
all 4855
+ 1085 4014
= 4857 8
+ 1185 4083
= 4859 230
imp 4858 4860
imp 535 4861
all 4862
all 4863
spec 1848 3983 1849
spec 4864 54 4865
spec 4856 4765 4866
spec 4849 20 4867
mp 517 4868 584
+ 1213 4095
+ 51 409
= 4870 4871
imp 2587 4872
imp 758 4873
+ 1221 4100
= 4875 788
imp 2594 4876
imp 758 4877
all 4878
+ 1230 4106
= 4880 230
imp 2602 4881
imp 793 4882
all 4883
all 4884
spec 1876 2449 1877
spec 4885 1 4886
spec 4879 387 4887
spec 4874 96 4888
mp 758 4889 841
mp 2585 4890 2642
mp 4842 4869 4891
mp 4805 4840 4892
mp 4773 4803 4893
= 130 1716
= 249 1889
= 4712 1891
imp 4123 4897
imp 4896 4898
= 255 8
= 4725 11
imp 4127 4901
imp 4900 4902
all 4903
+ 331 20
= 4905 11
imp 200 4906
imp 1308 4907
all 4908
all 4909
spec 207 130 263
spec 4910 255 4911
spec 4904 1716 4912
spec 4899 3986 4913
= 249 0
= 1270 0
+ 1330 1914
+ 1329 1913
= 4918 1715
+ 1339 1919
= 4920 1722
+ 1345 1922
= 4922 1726
imp 4921 4923
imp 758 4924
+ 1352 1928
= 4926 8
+ 1358 1931
= 4928 788
imp 4927 4929
imp 758 4930
all 4931
+ 1366 1938
= 4933 8
+ 1372 1941
= 4935 230
imp 4934 4936
imp 793 4937
all 4938
all 4939
spec 1392 1913 1393
spec 4940 1 4941
spec 4932 1715 4942
spec 4925 0 4943
mp 758 4944 841
+ 1328 1912
= 4946 1044
+ 1338 1918
= 4948 1055
+ 1403 1972
= 4950 1777
imp 4949 4951
imp 758 4952
+ 1351 1927
= 4954 8
+ 1411 1979
= 4956 788
imp 4955 4957
imp 758 4958
all 4959
+ 1365 1937
= 4961 8
+ 1420 1987
= 4963 230
imp 4962 4964
imp 793 4965
all 4966
all 4967
spec 1437 1912 1438
spec 4968 1 4969
spec 4960 1044 4970
spec 4953 8 4971
mp 758 4972 841
+ 1448 2014
= 4974 1168
imp 1821 4975
imp 407 4976
+ 1456 2021
= 4978 442
imp 1827 4979
imp 407 4980
all 4981
+ 1465 2029
= 4983 230
imp 1834 4984
imp 447 4985
all 4986
all 4987
spec 2577 399 2578
spec 4988 54 4989
spec 4982 1043 4990
spec 4977 20 4991
mp 407 4992 512
mp 1819 4993 1883
mp 4947 4973 4994
mp 4919 4945 4995
= 1270 1558
imp 1896 4997
imp 1556 4998
= 1326 11
imp 1557 5000
imp 1562 5001
all 5002
spec 1572 20 1573
spec 5003 1330 5004
spec 4999 1914 5005
mp 1554 5006 1631
mp 2124 5007 2210
subst 4916 4917 1716 4996 5008
spec 210 20 263
subst 4915 1567 1716 5009 5010
mp 4895 4914 5011
mp 4122 5012 4288
subst 4770 4771 4768 4894 5013
refl 4755
law 5015
subst 4769 4755 4768 5014 5016
+ 4768 2382
+ 4767 401
= 5019 4767
+ 4777 417
= 5021 4777
+ 4780 2384
= 5023 4780
imp 5022 5024
imp 758 5025
+ 413 428
+ 385 5027
+ 396 5028
+ 5029 436
= 5030 8
+ 51 5029
+ 5032 2390
= 5033 788
imp 5031 5034
imp 758 5035
all 5036
+ 432 449
+ 408 5038
+ 397 5039
+ 5040 457
= 5041 8
+ 51 5040
+ 5043 2397
= 5044 230
imp 5042 5045
imp 793 5046
all 5047
all 5048
+ 453 470
+ 427 5050
+ 413 5051
+ 5052 96
= 5053 8
+ 51 5052
+ 5055 549
= 5056 230
imp 5054 5057
imp 793 5058
all 5059
all 5060
all 5061
spec 834 4767 835
spec 5062 401 5063
spec 5049 1 5064
spec 5037 4767 5065
spec 5026 0 5066
mp 758 5067 841
+ 4766 400
= 5069 4766
+ 4776 416
= 5071 4776
+ 4809 521
= 5073 4809
imp 5072 5074
imp 758 5075
+ 5028 435
= 5077 8
+ 51 5028
+ 5079 529
= 5080 788
imp 5078 5081
imp 758 5082
all 5083
+ 5039 456
= 5085 8
+ 51 5039
+ 5087 539
= 5088 230
imp 5086 5089
imp 793 5090
all 5091
all 5092
+ 5051 96
= 5094 8
+ 51 5051
+ 5096 549
= 5097 230
imp 5095 5098
imp 793 5099
all 5100
all 5101
all 5102
spec 834 4766 835
spec 5103 400 5104
spec 5093 1 5105
spec 5084 4766 5106
spec 5076 8 5107
mp 758 5108 841
+ 4765 399
= 5110 4765
+ 4775 415
= 5112 4775
+ 4846 591
= 5114 4846
imp 5113 5115
imp 517 5116
+ 5027 434
= 5118 8
+ 55 5027
+ 5120 599
= 5121 442
imp 5119 5122
imp 517 5123
all 5124
+ 5038 455
= 5126 8
+ 55 5038
+ 5128 608
= 5129 230
imp 5127 5130
imp 535 5131
all 5132
all 5133
+ 5050 96
= 5135 8
+ 55 5050
+ 5137 549
= 5138 230
imp 5136 5139
imp 535 5140
all 5141
all 5142
all 5143
spec 565 4765 578
spec 5144 399 5145
spec 5134 54 5146
spec 5125 4765 5147
spec 5117 20 5148
mp 517 5149 584
+ 4871 636
= 5151 4871
imp 634 5152
imp 758 5153
+ 51 428
+ 5155 644
= 5156 788
imp 642 5157
imp 758 5158
all 5159
+ 51 449
+ 5161 653
= 5162 230
imp 651 5163
imp 793 5164
all 5165
all 5166
+ 51 470
+ 5168 549
= 5169 230
imp 661 5170
imp 793 5171
all 5172
all 5173
all 5174
spec 834 387 835
spec 5175 398 5176
spec 5167 1 5177
spec 5160 387 5178
spec 5154 96 5179
mp 758 5180 841
mp 632 5181 710
mp 5111 5150 5182
mp 5070 5109 5183
mp 5020 5068 5184
= 4756 4768
+ 395 4777
= 4704 5187
+ 5187 0
= 4763 5189
imp 2423 5190
imp 5188 5191
= 4723 8
+ 4723 1
= 5194 11
imp 2423 5195
imp 5193 5196
all 5197
= 4742 8
+ 4742 20
= 5200 11
imp 200 5201
imp 5199 5202
all 5203
all 5204
spec 207 4756 263
spec 5205 1 5206
spec 5198 4768 5207
spec 5192 2382 5208
= 4704 0
+ 54 4710
+ 54 4703
= 5212 0
+ 383 3983
+ 395 5214
+ 51 5215
+ 1330 5216
+ 1329 5215
= 5218 4767
+ 384 3990
+ 212 5220
+ 1339 5221
= 5222 4777
+ 51 5221
+ 1345 5224
= 5225 4780
imp 5223 5226
imp 758 5227
+ 385 4003
+ 396 5229
+ 1352 5230
= 5231 8
+ 51 5230
+ 1358 5233
= 5234 788
imp 5232 5235
imp 758 5236
all 5237
+ 408 4014
+ 397 5239
+ 1366 5240
= 5241 8
+ 51 5240
+ 1372 5243
= 5244 230
imp 5242 5245
imp 793 5246
all 5247
all 5248
spec 1392 5215 1393
spec 5249 1 5250
spec 5238 4767 5251
spec 5228 0 5252
mp 758 5253 841
+ 1328 5214
= 5255 4766
+ 1338 5220
= 5257 4776
+ 51 5220
+ 1403 5259
= 5260 4809
imp 5258 5261
imp 758 5262
+ 1351 5229
= 5264 8
+ 51 5229
+ 1411 5266
= 5267 788
imp 5265 5268
imp 758 5269
all 5270
+ 1365 5239
= 5272 8
+ 51 5239
+ 1420 5274
= 5275 230
imp 5273 5276
imp 793 5277
all 5278
all 5279
spec 1437 5214 1438
spec 5280 1 5281
spec 5271 4766 5282
spec 5263 8 5283
mp 758 5284 841
+ 55 3990
+ 1448 5286
= 5287 4846
imp 4844 5288
imp 407 5289
+ 55 4003
+ 1456 5291
= 5292 442
imp 4851 5293
imp 407 5294
all 5295
+ 55 4014
+ 1465 5297
= 5298 230
imp 4858 5299
imp 447 5300
all 5301
all 5302
spec 2577 3983 2578
spec 5303 54 5304
spec 5296 4765 5305
spec 5290 20 5306
mp 407 5307 512
mp 4842 5308 4891
mp 5256 5285 5309
mp 5219 5254 5310
= 4710 5216
= 4703 0
= 5212 1558
imp 5313 5314
imp 1556 5315
= 4722 0
+ 54 4722
= 5318 11
imp 5317 5319
imp 1562 5320
all 5321
spec 1572 4710 1573
spec 5322 1330 5323
spec 5316 5216 5324
mp 1554 5325 1631
+ 753 1716
+ 752 1715
= 5328 5215
+ 766 1722
= 5330 5221
+ 770 1726
= 5332 5224
imp 5331 5333
imp 758 5334
+ 782 1732
= 5336 8
+ 786 1736
= 5338 788
imp 5337 5339
imp 758 5340
all 5341
+ 801 1743
= 5343 8
+ 805 1747
= 5345 230
imp 5344 5346
imp 793 5347
all 5348
all 5349
spec 4585 1715 4586
spec 5350 1 5351
spec 5342 5215 5352
spec 5335 0 5353
mp 758 5354 841
+ 751 1044
= 5356 5214
+ 765 1055
= 5358 5220
+ 848 1777
= 5360 5259
imp 5359 5361
imp 758 5362
+ 781 1070
= 5364 8
+ 856 1785
= 5366 788
imp 5365 5367
imp 758 5368
all 5369
+ 800 1086
= 5371 8
+ 865 1794
= 5373 230
imp 5372 5374
imp 793 5375
all 5376
all 5377
spec 4614 1044 4615
spec 5378 1 5379
spec 5370 5214 5380
spec 5363 8 5381
mp 758 5382 841
+ 750 1043
= 5384 3983
+ 764 1054
= 5386 3990
+ 893 1168
= 5388 5286
imp 5387 5389
imp 407 5390
+ 780 1069
= 5392 8
+ 901 1176
= 5394 442
imp 5393 5395
imp 407 5396
all 5397
+ 799 1085
= 5399 8
+ 910 1185
= 5401 230
imp 5400 5402
imp 447 5403
all 5404
all 5405
+ 3019 477
= 5407 230
imp 3018 5408
imp 447 5409
all 5410
all 5411
all 5412
spec 493 750 506
spec 5413 1043 5414
spec 5406 54 5415
spec 5398 3983 5416
spec 5391 20 5417
mp 407 5418 512
+ 938 1213
= 5420 4095
imp 3036 5421
imp 758 5422
+ 946 1221
= 5424 788
imp 3042 5425
imp 758 5426
all 5427
+ 955 1230
= 5429 230
imp 3049 5430
imp 793 5431
all 5432
all 5433
+ 3058 549
= 5435 230
imp 3057 5436
imp 793 5437
all 5438
all 5439
all 5440
spec 834 749 835
spec 5441 1038 5442
spec 5434 1 5443
spec 5428 2449 5444
spec 5423 96 5445
mp 758 5446 841
mp 3034 5447 3098
mp 5385 5419 5448
mp 5357 5383 5449
mp 5329 5355 5450
= 4703 4624
imp 1911 5452
imp 4623 5453
= 4722 11
imp 3479 5455
imp 3643 5456
all 5457
spec 4639 270 4640
spec 5458 753 5459
spec 5454 1716 5460
mp 1011 5461 2340
mp 1888 5462 2213
subst 5313 5327 5216 5451 5463
mp 5312 5326 5464
subst 5213 5217 4768 5311 5465
spec 210 4710 263
subst 5210 5211 4768 5466 5467
mp 5186 5209 5468
mp 2419 5469 3701
subst 4764 5018 4768 5185 5470
subst 4764 4768 4755 5017 5471
mp 4761 4762 5472
intro 5473
mp 4721 4759 5474
= 250 220
imp 5476 83
all 5477
imp 5478 83
= 256 219
imp 5480 83
all 5481
imp 5482 83
= 4730 4666
imp 5484 83
all 5485
imp 5486 83
imp 3907 5487
imp 5483 5488
= 3826 351
imp 5490 83
all 5491
imp 5492 83
+ 4905 0
= 5494 4677
imp 5495 83
all 5496
imp 5497 83
imp 92 5498
imp 5493 5499
all 5500
= 3842 96
imp 5502 83
all 5503
imp 5504 83
= 3847 119
imp 5506 83
all 5507
imp 5508 83
imp 92 5509
imp 5505 5510
all 5511
all 5512
spec 128 130 263
spec 5513 111 5514
spec 5501 255 5515
spec 5489 270 5516
mp 5479 5517 263
mp 4700 5518 263
mp 4717 5475 5519
mp 4709 4711 5520
intro 5521
mp 4701 4702 5522
mp 269 263 5523
mp 272 4696 5524
intro 5525
imp 293 83
imp 288 5527
mp 293 263 263
intro 5529
intro 5530
mp 5528 263 5531
intro 5532
dne 5533
mp 293 5526 5534
intro 5535
mp 288 263 263
intro 5537
intro 5538
mp 5528 263 5539
intro 5540
dne 5541
mp 288 5536 5542
intro 5543
imp 280 83
imp 273 5545
mp 280 263 263
intro 5547
intro 5548
mp 5546 263 5549
intro 5550
dne 5551
mp 280 5544 5552
intro 5553
mp 273 263 263
intro 5555
intro 5556
mp 5546 263 5557
intro 5558
dne 5559
mp 273 5554 5560
intro 5561
mp 262 263 5562
= 28 111
imp 5564 83
all 5565
imp 5566 83
imp 5567 83
imp 105 83
= 10 96
imp 5570 83
all 5571
imp 5572 83
imp 5569 5573
spec 193 8 263
spec 5574 96 5575
+ 8 311
+ 5577 220
+ 5578 111
s 5579
+ 5580 0
= 5581 5579
imp 5582 83
all 5583
imp 5584 83
+ 0 271
+ 5586 111
+ 5587 96
spec 143 5588 263
+ 249 220
+ 5590 298
+ 5591 20
+ 5592 0
= 5593 5579
imp 5594 83
all 5595
imp 5596 83
= 5581 5592
imp 5598 83
all 5599
imp 5600 83
+ 20 332
+ 5602 219
+ 5603 220
s 5604
+ 5605 0
+ 255 219
+ 5607 326
+ 5608 96
= 5606 5609
imp 5610 83
all 5611
imp 5612 83
+ 5609 0
= 5614 8
imp 5615 83
all 5616
imp 5617 83
= 5606 8
imp 5619 83
all 5620
imp 5621 83
imp 5618 5622
imp 5613 5623
+ 96 729
+ 5625 351
+ 5626 219
s 5627
+ 5628 0
= 5629 20
imp 5630 83
all 5631
imp 5632 83
= 5629 8
imp 5634 83
all 5635
imp 5636 83
imp 92 5637
imp 5633 5638
all 5639
+ 130 111
+ 5641 265
+ 5642 8
s 5588
spec 109 5644 263
spec 5640 5643 5645
spec 5624 5588 5646
+ 5644 1
= 5648 5643
spec 5599 1 263
+ 5580 1
= 5651 0
= 0 5592
= 5592 0
+ 395 389
+ 55 5655
+ 5656 1718
+ 5655 1717
= 5658 390
+ 212 411
+ 5660 1723
= 5661 412
+ 55 5660
+ 5663 1727
= 5664 423
imp 5662 5665
imp 517 5666
+ 396 430
+ 5668 1733
= 5669 8
+ 55 5668
+ 5671 1737
= 5672 442
imp 5670 5673
imp 517 5674
all 5675
+ 397 451
+ 5677 1744
= 5678 8
+ 55 5677
+ 5680 1748
= 5681 230
imp 5679 5682
imp 535 5683
all 5684
all 5685
+ 413 472
+ 5687 96
= 5688 8
+ 55 5687
+ 5690 549
= 5691 230
imp 5689 5692
imp 535 5693
all 5694
all 5695
all 5696
spec 565 5655 578
spec 5697 1717 5698
spec 5686 54 5699
spec 5676 390 5700
spec 5667 0 5701
mp 517 5702 584
+ 51 411
+ 5704 1778
= 5705 520
imp 519 5706
imp 407 5707
+ 51 430
+ 5709 1786
= 5710 442
imp 527 5711
imp 407 5712
all 5713
+ 51 451
+ 5715 1795
= 5716 230
imp 537 5717
imp 447 5718
all 5719
all 5720
+ 51 472
+ 5722 477
= 5723 230
imp 547 5724
imp 447 5725
all 5726
all 5727
all 5728
spec 493 389 506
spec 5729 400 5730
spec 5721 54 5731
spec 5714 389 5732
spec 5708 8 5733
mp 407 5734 512
mp 515 5735 712
mp 5659 5703 5736
= 5642 5656
+ 382 5660
= 5591 5739
+ 5739 0
= 5592 5741
imp 200 5742
imp 5740 5743
= 5608 8
= 5609 11
imp 1896 5746
imp 5745 5747
all 5748
+ 331 351
+ 5750 354
= 5751 8
+ 5751 20
= 5753 11
imp 200 5754
imp 5752 5755
all 5756
all 5757
spec 207 5642 263
spec 5758 8 5759
spec 5749 5656 5760
spec 5744 1718 5761
= 5591 0
+ 5216 2898
+ 5215 1041
= 5765 5655
+ 5221 1053
= 5767 5660
+ 5224 2906
= 5769 5663
imp 5768 5770
imp 407 5771
+ 5230 1068
= 5773 8
+ 5233 2915
= 5775 442
imp 5774 5776
imp 407 5777
all 5778
+ 5240 1084
= 5780 8
+ 5243 2925
= 5782 230
imp 5781 5783
imp 447 5784
all 5785
all 5786
+ 453 2698
+ 427 5788
+ 413 5789
+ 5790 96
= 5791 8
+ 51 5790
+ 5793 477
= 5794 230
imp 5792 5795
imp 447 5796
all 5797
all 5798
all 5799
spec 493 5215 506
spec 5800 1041 5801
spec 5787 54 5802
spec 5779 5655 5803
spec 5772 0 5804
mp 407 5805 512
+ 5214 1040
= 5807 389
+ 5220 1052
= 5809 411
+ 5259 1122
= 5811 5704
imp 5810 5812
imp 758 5813
+ 5229 1067
= 5815 8
+ 5266 1130
= 5817 788
imp 5816 5818
imp 758 5819
all 5820
+ 5239 1083
= 5822 8
+ 5274 1139
= 5824 230
imp 5823 5825
imp 793 5826
all 5827
all 5828
+ 5789 96
= 5830 8
+ 51 5789
+ 5832 549
= 5833 230
imp 5831 5834
imp 793 5835
all 5836
all 5837
all 5838
spec 834 5214 835
spec 5839 1040 5840
spec 5829 1 5841
spec 5821 389 5842
spec 5814 8 5843
mp 758 5844 841
+ 3983 1039
= 5846 388
+ 3990 1051
= 5848 410
+ 5286 1167
= 5850 590
imp 5849 5851
imp 517 5852
+ 4003 1066
= 5854 8
+ 5291 1175
= 5856 442
imp 5855 5857
imp 517 5858
all 5859
+ 4014 1082
= 5861 8
+ 5297 1184
= 5863 230
imp 5862 5864
imp 535 5865
all 5866
all 5867
+ 5788 96
= 5869 8
+ 55 5788
+ 5871 549
= 5872 230
imp 5870 5873
imp 535 5874
all 5875
all 5876
all 5877
spec 565 3983 578
spec 5878 1039 5879
spec 5868 54 5880
spec 5860 388 5881
spec 5853 20 5882
mp 517 5883 584
+ 2449 1038
= 5885 387
+ 2457 1050
= 5887 409
+ 4095 1212
= 5889 635
imp 5888 5890
imp 407 5891
+ 2468 1065
= 5893 8
+ 4100 1220
= 5895 442
imp 5894 5896
imp 407 5897
all 5898
+ 2480 1081
= 5900 8
+ 4106 1229
= 5902 230
imp 5901 5903
imp 447 5904
all 5905
all 5906
+ 51 2698
+ 5908 477
= 5909 230
imp 2826 5910
imp 447 5911
all 5912
all 5913
all 5914
spec 493 2449 506
spec 5915 1038 5916
spec 5907 54 5917
spec 5899 387 5918
spec 5892 96 5919
mp 407 5920 512
+ 2615 1255
= 5922 678
imp 1254 5923
imp 517 5924
= 5922 442
imp 1260 5926
imp 517 5927
all 5928
= 5922 230
imp 1260 5930
imp 535 5931
all 5932
all 5933
spec 2860 54 2861
spec 5934 54 5935
spec 5929 386 5936
spec 5925 111 5937
mp 517 5938 584
mp 1254 5939 1293
mp 5886 5921 5940
mp 5847 5884 5941
mp 5808 5845 5942
mp 5766 5806 5943
= 5641 5216
+ 395 5221
= 5590 5946
+ 5946 0
= 5591 5948
imp 3107 5949
imp 5947 5950
= 5607 8
= 5608 11
imp 3113 5953
imp 5952 5954
all 5955
= 5750 8
+ 5750 20
= 5958 11
imp 200 5959
imp 5957 5960
all 5961
all 5962
spec 207 5641 263
spec 5963 265 5964
spec 5956 5216 5965
spec 5951 2898 5966
= 5590 0
+ 1716 753
+ 1715 752
= 5970 5215
+ 1722 766
= 5972 5221
+ 1726 770
= 5974 5224
imp 5973 5975
imp 758 5976
+ 1732 782
= 5978 8
+ 1736 786
= 5980 788
imp 5979 5981
imp 758 5982
all 5983
+ 1743 801
= 5985 8
+ 1747 805
= 5987 230
imp 5986 5988
imp 793 5989
all 5990
all 5991
spec 1766 752 1767
spec 5992 1 5993
spec 5984 5215 5994
spec 5977 0 5995
mp 758 5996 841
+ 1044 751
= 5998 5214
+ 1055 765
= 6000 5220
+ 1777 848
= 6002 5259
imp 6001 6003
imp 758 6004
+ 1070 781
= 6006 8
+ 1785 856
= 6008 788
imp 6007 6009
imp 758 6010
all 6011
+ 1086 800
= 6013 8
+ 1794 865
= 6015 230
imp 6014 6016
imp 793 6017
all 6018
all 6019
spec 4834 751 4835
spec 6020 1 6021
spec 6012 5214 6022
spec 6005 8 6023
mp 758 6024 841
+ 1168 893
= 6026 5286
imp 4197 6027
imp 517 6028
+ 1176 901
= 6030 442
imp 4203 6031
imp 517 6032
all 6033
+ 1185 910
= 6035 230
imp 4210 6036
imp 535 6037
all 6038
all 6039
spec 1848 750 1849
spec 6040 54 6041
spec 6034 3983 6042
spec 6029 20 6043
mp 517 6044 584
mp 4195 6045 4269
mp 5999 6025 6046
mp 5971 5997 6047
= 5590 1891
imp 1015 6049
imp 4896 6050
= 5607 11
imp 1021 6052
imp 4900 6053
all 6054
spec 4910 111 4911
spec 6055 1716 6056
spec 6051 753 6057
mp 4895 6058 5011
mp 1011 6059 2340
subst 5968 5969 5216 6048 6060
mp 5945 5967 6061
mp 3103 6062 3659
subst 5763 5764 5656 5944 6063
mp 5738 5762 6064
mp 1887 6065 2264
subst 5654 5657 391 5737 6066
refl 5643
law 6068
subst 5653 5643 391 6067 6069
= 5644 391
= 5580 2421
= 5651 2424
imp 2423 6073
imp 6072 6074
= 5605 8
+ 5605 1
= 6077 11
imp 2423 6078
imp 6076 6079
all 6080
= 5628 8
+ 5628 20
= 6083 11
imp 200 6084
imp 6082 6085
all 6086
all 6087
spec 207 5644 263
spec 6088 1 6089
spec 6081 391 6090
spec 6075 2382 6091
= 5580 0
+ 54 5588
+ 54 5579
= 6095 0
= 5588 2453
= 5579 0
= 6095 1558
imp 6098 6099
imp 1556 6100
= 5604 0
+ 54 5604
= 6103 11
imp 6102 6104
imp 1562 6105
all 6106
spec 1572 5588 1573
spec 6107 1330 6108
spec 6101 2453 6109
mp 1554 6110 1631
+ 382 5214
+ 55 6112
+ 6113 1334
+ 6112 1333
= 6115 2452
+ 383 5220
+ 6117 1342
= 6118 2460
+ 55 6117
+ 6120 1346
= 6121 2463
imp 6119 6122
imp 517 6123
+ 384 5229
+ 6125 1355
= 6126 8
+ 55 6125
+ 6128 1359
= 6129 442
imp 6127 6130
imp 517 6131
all 6132
+ 385 5239
+ 6134 1369
= 6135 8
+ 55 6134
+ 6137 1373
= 6138 230
imp 6136 6139
imp 535 6140
all 6141
all 6142
+ 408 5789
+ 6144 96
= 6145 8
+ 55 6144
+ 6147 549
= 6148 230
imp 6146 6149
imp 535 6150
all 6151
all 6152
all 6153
spec 565 6112 578
spec 6154 1333 6155
spec 6143 54 6156
spec 6133 2452 6157
spec 6124 0 6158
mp 517 6159 584
+ 5214 1332
= 6161 2451
+ 5220 1341
= 6163 2459
+ 55 5220
+ 6165 1404
= 6166 2510
imp 6164 6167
imp 517 6168
+ 5229 1354
= 6170 8
+ 55 5229
+ 6172 1412
= 6173 442
imp 6171 6174
imp 517 6175
all 6176
+ 5239 1368
= 6178 8
+ 55 5239
+ 6180 1421
= 6181 230
imp 6179 6182
imp 535 6183
all 6184
all 6185
+ 55 5789
+ 6187 549
= 6188 230
imp 5831 6189
imp 535 6190
all 6191
all 6192
all 6193
spec 565 5214 578
spec 6194 1332 6195
spec 6186 54 6196
spec 6177 2451 6197
spec 6169 8 6198
mp 517 6199 584
+ 3983 1331
= 6201 2450
+ 3990 1340
= 6203 2458
+ 5286 1449
= 6205 2549
imp 6204 6206
imp 517 6207
+ 4003 1353
= 6209 8
+ 5291 1457
= 6211 442
imp 6210 6212
imp 517 6213
all 6214
+ 4014 1367
= 6216 8
+ 5297 1466
= 6218 230
imp 6217 6219
imp 535 6220
all 6221
all 6222
spec 5878 1331 5879
spec 6223 54 6224
spec 6215 2450 6225
spec 6208 20 6226
mp 517 6227 584
+ 4095 1493
= 6229 2588
imp 2805 6230
imp 407 6231
+ 4100 1500
= 6233 442
imp 2811 6234
imp 407 6235
all 6236
+ 4106 1508
= 6238 230
imp 2818 6239
imp 447 6240
all 6241
all 6242
spec 5915 398 5916
spec 6243 54 6244
spec 6237 2449 6245
spec 6232 96 6246
mp 407 6247 512
mp 2803 6248 2867
mp 6202 6228 6249
mp 6162 6200 6250
mp 6116 6160 6251
= 5587 6113
+ 382 6117
= 5578 6254
+ 6254 0
= 5579 6256
imp 1557 6257
imp 6255 6258
= 5603 8
= 5604 11
imp 1015 6261
imp 6260 6262
all 6263
= 5626 8
+ 5626 20
= 6266 11
imp 200 6267
imp 6265 6268
all 6269
all 6270
spec 207 5587 263
spec 6271 96 6272
spec 6264 6113 6273
spec 6259 1334 6274
= 5578 0
+ 55 1045
+ 6277 753
+ 1045 752
= 6279 6112
+ 1056 766
= 6281 6117
+ 55 1056
+ 6283 770
= 6284 6120
imp 6282 6285
imp 517 6286
+ 1071 782
= 6288 8
+ 55 1071
+ 6290 786
= 6291 442
imp 6289 6292
imp 517 6293
all 6294
+ 1087 801
= 6296 8
+ 55 1087
+ 6298 805
= 6299 230
imp 6297 6300
imp 535 6301
all 6302
all 6303
+ 408 1755
+ 6305 96
= 6306 8
+ 55 6305
+ 6308 549
= 6309 230
imp 6307 6310
imp 535 6311
all 6312
all 6313
all 6314
spec 565 1045 578
spec 6315 752 6316
spec 6304 54 6317
spec 6295 6112 6318
spec 6287 0 6319
mp 517 6320 584
+ 1123 848
= 6322 6165
imp 6001 6323
imp 517 6324
+ 1131 856
= 6326 442
imp 6007 6327
imp 517 6328
all 6329
+ 1140 865
= 6331 230
imp 6014 6332
imp 535 6333
all 6334
all 6335
+ 55 1755
+ 6337 549
= 6338 230
imp 1803 6339
imp 535 6340
all 6341
all 6342
all 6343
spec 565 1044 578
spec 6344 751 6345
spec 6336 54 6346
spec 6330 5214 6347
spec 6325 8 6348
mp 517 6349 584
mp 5999 6350 6046
mp 6280 6321 6351
= 5586 6277
+ 382 1056
= 5577 6354
+ 6354 0
= 5578 6356
imp 1015 6357
imp 6355 6358
= 5602 8
= 5603 11
imp 1021 6361
imp 6360 6362
all 6363
= 5625 8
+ 5625 20
= 6366 11
imp 200 6367
imp 6365 6368
all 6369
all 6370
spec 207 5586 263
spec 6371 111 6372
spec 6364 6277 6373
spec 6359 753 6374
= 5577 0
+ 402 1046
+ 401 1045
= 6378 1045
+ 417 1056
= 6380 1056
+ 421 1060
= 6382 6283
imp 6381 6383
imp 517 6384
+ 436 1071
= 6386 8
+ 440 1075
= 6388 442
imp 6387 6389
imp 517 6390
all 6391
+ 457 1087
= 6393 8
+ 461 1091
= 6395 230
imp 6394 6396
imp 535 6397
all 6398
all 6399
+ 413 3154
+ 6401 96
= 6402 8
+ 55 6401
+ 6404 549
= 6405 230
imp 6403 6406
imp 535 6407
all 6408
all 6409
all 6410
spec 565 401 578
spec 6411 1045 6412
spec 6400 54 6413
spec 6392 1045 6414
spec 6385 0 6415
mp 517 6416 584
+ 400 1044
= 6418 1044
+ 416 1055
= 6420 1055
+ 521 1123
= 6422 1123
imp 6421 6423
imp 407 6424
+ 435 1070
= 6426 8
+ 529 1131
= 6428 442
imp 6427 6429
imp 407 6430
all 6431
+ 456 1086
= 6433 8
+ 539 1140
= 6435 230
imp 6434 6436
imp 447 6437
all 6438
all 6439
+ 51 3154
+ 6441 477
= 6442 230
imp 3196 6443
imp 447 6444
all 6445
all 6446
all 6447
spec 493 400 506
spec 6448 1044 6449
spec 6440 54 6450
spec 6432 1044 6451
spec 6425 8 6452
mp 407 6453 512
+ 591 1168
= 6455 1168
imp 2013 6456
imp 407 6457
+ 599 1176
= 6459 442
imp 2020 6460
imp 407 6461
all 6462
+ 608 1185
= 6464 230
imp 2028 6465
imp 447 6466
all 6467
all 6468
+ 3234 477
= 6470 230
imp 2037 6471
imp 447 6472
all 6473
all 6474
all 6475
spec 493 399 506
spec 6476 1043 6477
spec 6469 54 6478
spec 6463 1043 6479
spec 6458 20 6480
mp 407 6481 512
mp 2011 6482 2120
mp 6419 6454 6483
mp 6379 6417 6484
= 8 2344
+ 2344 0
= 5577 6487
imp 1303 6488
imp 6486 6489
= 5602 11
imp 1309 6491
imp 40 6492
all 6493
spec 207 0 263
spec 206 271 6495
spec 6494 402 6496
spec 6490 1046 6497
mp 715 6498 2376
mp 1299 6499 2266
subst 6376 6377 6277 6485 6500
mp 6353 6375 6501
mp 1011 6502 2340
subst 6276 6278 6113 6352 6503
mp 6253 6275 6504
mp 1553 6505 1709
subst 6098 6114 2453 6252 6506
mp 6097 6111 6507
subst 6096 2454 391 2646 6508
spec 210 5588 263
subst 6093 6094 391 6509 6510
mp 6071 6092 6511
mp 2419 6512 3701
subst 5652 2383 391 2418 6513
subst 5652 391 5643 6070 6514
mp 5649 5650 6515
intro 6516
mp 5601 5647 6517
+ 5591 0
= 6519 5578
imp 6520 83
all 6521
imp 6522 83
+ 5608 0
= 6524 5603
imp 6525 83
all 6526
imp 6527 83
+ 5603 8
= 5614 6529
imp 6530 83
all 6531
imp 6532 83
imp 105 6533
imp 6528 6534
+ 5751 0
= 6536 5626
imp 6537 83
all 6538
imp 6539 83
+ 5753 0
+ 5626 8
= 6541 6542
imp 6543 83
all 6544
imp 6545 83
imp 92 6546
imp 6540 6547
all 6548
+ 728 468
+ 351 54
+ 6551 111
+ 6550 6552
+ 6553 0
= 6554 96
imp 6555 83
all 6556
imp 6557 83
+ 6553 20
+ 6559 0
= 6560 119
imp 6561 83
all 6562
imp 6563 83
imp 92 6564
imp 6558 6565
all 6566
all 6567
spec 128 5642 263
spec 6568 5587 6569
spec 6549 8 6570
spec 6535 96 6571
+ 298 0
= 6573 220
imp 6574 83
all 6575
imp 6576 83
+ 5590 0
= 6578 5577
imp 6579 83
all 6580
imp 6581 83
+ 5607 0
= 6583 5602
imp 6584 83
all 6585
imp 6586 83
+ 326 0
= 6588 8
imp 6589 83
all 6590
imp 6591 83
+ 5602 8
= 6524 6593
imp 6594 83
all 6595
imp 6596 83
imp 6592 6597
imp 6587 6598
+ 5750 0
= 6600 5625
imp 6601 83
all 6602
imp 6603 83
+ 5958 0
+ 5625 8
= 6605 6606
imp 6607 83
all 6608
imp 6609 83
imp 92 6610
imp 6604 6611
all 6612
+ 6550 0
= 6614 96
imp 6615 83
all 6616
imp 6617 83
+ 6550 20
+ 6619 0
= 6620 119
imp 6621 83
all 6622
imp 6623 83
imp 92 6624
imp 6618 6625
all 6626
all 6627
spec 128 5641 263
spec 6628 5586 6629
spec 6613 265 6630
spec 6599 111 6631
= 274 311
imp 6633 83
all 6634
imp 6635 83
= 6583 21
imp 6637 83
all 6638
imp 6639 83
imp 3780 6640
imp 260 6641
= 5494 119
imp 6643 83
all 6644
imp 6645 83
imp 92 6646
imp 3830 6647
all 6648
spec 5513 0 5514
spec 6649 111 6650
spec 6642 271 6651
mp 254 6652 263
= 111 271
spec 3883 271 3884
= 0 311
refl 271
law 6657
subst 6656 271 111 263 6658
mp 6654 6655 6659
mp 6636 6653 6660
mp 6582 6632 6661
imp 3107 6592
spec 94 265 263
spec 6663 111 6664
mp 287 6665 263
mp 6577 6662 6666
mp 6523 6572 6667
mp 5567 6668 263
mp 5597 6518 6669
mp 5585 5589 6670
intro 6671
mp 5568 5576 6672
intro 6673
mp 287 6674 4694
intro 6675
mp 272 6676 5524
intro 6677
mp 293 6678 5534
intro 6679
mp 288 6680 5542
intro 6681
mp 280 6682 5552
intro 6683
mp 273 6684 5560
intro 6685
mp 261 5563 6686
intro 6687
intro 6688
imp 5528 83
+ 325 0
= 6691 219
imp 6692 83
all 6693
imp 6694 83
imp 6695 283
= 3776 325
imp 6697 83
all 6698
imp 6699 83
imp 6700 145
imp 6701 83
imp 6696 6702
imp 6703 83
imp 6704 3912
= 28 351
imp 6706 83
all 6707
imp 6708 83
imp 6709 3909
+ 351 0
= 6711 20
imp 6712 83
all 6713
imp 6714 83
imp 6715 145
imp 6716 83
imp 6710 6717
imp 6718 83
= 11 351
imp 6720 83
all 6721
imp 6722 83
imp 6719 6723
all 6724
spec 186 111 263
spec 6725 264 6726
spec 6705 0 6727
mp 6690 6728 263
mp 248 6689 6729
intro 6730
imp 5546 83
= 282 219
imp 6733 83
all 6734
imp 6735 83
imp 6736 266
= 3776 281
imp 6738 83
all 6739
imp 6740 83
imp 6741 145
imp 6742 83
imp 6737 6743
imp 6744 83
imp 6745 3912
spec 6725 270 6726
spec 6746 8 6747
mp 6732 6748 263
mp 244 6731 6749
intro 6750
intro 6751
intro 6752
intro 6753
gen 6754
gen 6755
gen 6756
gen 6757
gen 6758
intro 6759
* 351 8
+ 6761 220
* 219 8
+ 6763 111
+ 6762 6764
= 6765 0
* 221 0
+ 6767 223
+ 351 219
* 6769 8
+ 220 111
+ 6770 6771
= 6772 0
+ 70 223
* 96 8
+ 6775 6771
+ 6775 0
= 6776 6777
refl 6774
law 6779
subst 6778 223 8 263 6780
+ 64 6771
= 6772 6782
refl 6768
law 6784
subst 6783 221 20 263 6785
subst 6773 6774 230 6781 6786
* 0 220
* 0 219
+ 96 111
+ 6789 6790
+ 6788 6791
= 0 6772
+ 6788 6789
+ 6794 6790
* 8 219
* 8 351
+ 6796 6797
+ 6798 0
+ 6797 0
+ 6796 6800
= 6799 6801
* 20 351
+ 6803 8
+ 6804 0
+ 6803 11
= 6805 6806
all 6807
spec 26 6788 263
spec 6808 6789 6809
spec 6802 6790 6810
+ 6794 223
+ 6798 6771
= 6813 6799
+ 0 220
= 274 6815
spec 18 111 263
spec 6816 96 6817
refl 6812
law 6819
subst 6814 223 6790 6818 6820
+ 0 6771
= 6772 6822
= 6770 0
+ 220 219
* 6825 0
+ 219 351
* 6827 8
= 6828 0
+ 227 225
+ 6763 6761
= 6831 0
+ 6788 225
+ 6796 6761
+ 6796 0
= 6834 6835
* 351 0
* 0 351
= 6837 6838
spec 66 219 263
spec 6839 0 6840
refl 6833
law 6842
subst 6836 225 6789 6841 6843
+ 0 6761
= 6831 6845
= 225 6789
spec 66 220 263
spec 6847 0 6848
refl 6830
law 6850
subst 6846 227 6788 6849 6851
subst 6832 6833 6794 6844 6852
* 6827 0
+ 225 6837
= 6854 6855
* 4677 0
+ 6837 59
= 6857 6858
all 6859
spec 80 220 263
spec 6860 219 6861
spec 6856 0 6862
subst 6829 6830 6794 6853 6863
= 6770 64
+ 0 351
= 6711 6866
spec 18 219 263
spec 6867 220 6868
refl 6767
law 6870
subst 6865 221 6825 6869 6871
subst 6824 6826 6794 6864 6872
subst 6823 6767 6794 6873 6785
subst 6773 6812 6795 6821 6874
subst 6773 6795 6792 6811 6875
subst 6793 6768 6792 6876 6785
+ 6789 111
+ 6788 96
+ 6878 6879
+ 6797 220
+ 6796 111
+ 6881 6882
= 6883 0
+ 6788 6790
+ 6789 6885
+ 6797 6835
= 6887 6801
* 20 468
+ 6889 11
+ 6889 0
+ 8 6891
= 6890 6892
all 6893
spec 37 6789 263
spec 6894 6788 6895
spec 6888 6790 6896
+ 111 6879
+ 6789 6898
+ 220 6882
+ 6797 6900
= 6901 6800
= 6900 0
+ 6788 223
+ 6796 6771
= 6905 6835
refl 6904
law 6907
subst 6906 223 6790 6818 6908
+ 220 6835
+ 6796 274
= 6910 6911
+ 219 11
+ 8 3776
= 6913 6914
all 6915
spec 37 111 263
spec 6916 6788 6917
spec 6912 96 6918
subst 6903 6904 6885 6909 6919
refl 6899
law 6921
subst 6902 6898 6885 6920 6922
+ 6881 0
+ 6797 274
= 6924 6925
+ 6889 8
+ 6927 0
= 6928 6890
all 6929
spec 26 6789 263
spec 6930 111 6931
spec 6926 6879 6932
subst 6884 6899 6886 6923 6933
subst 6884 6886 6792 6897 6934
+ 6878 228
+ 6881 6764
= 6937 6924
+ 0 111
= 6764 6939
refl 228
law 6941
subst 6940 227 6788 6849 6942
refl 6936
law 6944
subst 6938 228 6879 6943 6945
+ 0 6764
= 6765 6947
= 6762 6815
refl 226
law 6950
subst 6949 225 6789 6841 6951
refl 229
law 6953
subst 6948 226 6878 6952 6954
subst 6766 6936 6880 6946 6955
subst 6766 6880 6792 6935 6956
subst 6766 6792 6768 6877 6957
subst 6766 6768 230 6787 6958
intro 6959
intro 6960
gen 6961
gen 6962
gen 6963
gen 6964
gen 6965
gen 6966
gen 6967
mp 240 6760 6968
intro 6969
+ 396 8
= 0 6971
= 6971 0
spec 6 0 263
= 6971 16
refl 213
law 6976
subst 6975 212 1 1681 6977
subst 6973 5 0 6974 6978
subst 6972 213 0 6979 6977
subst 200 0 213 6980 263
intro 6981
gen 6982
gen 6983
gen 6984
mp 218 6970 6985
intro 6986
= 9 0
+ 0 54
spec 18 0 263
spec 17 54 6990
+ 8 54
= 0 6992
= 6992 0
s 2
s 2224
= 6996 147
refl 6995
law 6998
subst 6997 2 0 2348 6999
addS 0 1
law 7001
subst 6994 6995 147 7000 7002
refl 6989
law 7004
subst 6993 6989 147 7003 7005
subst 6988 6989 209 6991 7006
gen 7007
mp 211 6987 7008
intro 7009
= 223 0
+ 8 20
+ 20 96
= 7013 28
refl 7012
law 7015
subst 7014 20 0 263 7016
+ 0 96
= 223 7018
refl 201
law 7020
subst 7019 96 8 263 7021
subst 7011 7012 11 7017 7022
intro 7023
intro 7024
gen 7025
gen 7026
gen 7027
gen 7028
mp 208 7010 7029
intro 7030
imp 158 83
spec 192 8 295
mp 7032 7033 263
mp 166 263 7034
intro 7035
dne 7036
intro 7037
gen 7038
gen 7039
mp 198 7031 7040
intro 7041
= 0 8
imp 7043 83
spec 169 0 263
spec 168 8 7045
imp 5569 183
spec 160 8 263
spec 7047 0 7048
mp 154 7049 263
mp 158 7046 7050
imp 200 105
spec 94 8 263
spec 7052 0 7053
refl 0
law 7055
subst 7043 0 8 263 7056
mp 88 7054 7057
mp 92 263 7058
intro 7059
mp 7044 7051 7060
intro 7061
gen 7062
gen 7063
mp 194 7042 7064
intro 7065
imp 101 83
= 16 20
spec 181 8 263
= 7012 0
mp 175 263 263
intro 7071
intro 7072
mp 178 263 7073
intro 7074
dne 7075
= 112 8
imp 7077 83
all 7078
imp 7079 83
imp 7080 83
= 11 111
imp 7082 83
all 7083
imp 7084 83
imp 7081 7085
spec 160 20 263
spec 7086 8 7087
mp 7067 7088 263
mp 174 7076 7089
spec 17 8 6990
subst 7070 11 20 7090 7091
mp 7068 7069 7092
intro 7093
mp 183 263 7094
intro 7095
mp 176 263 263
intro 7097
intro 7098
mp 178 263 7099
intro 7100
dne 7101
mp 101 7102 263
subst 7043 0 1 7103 7056
spec 86 20 263
subst 7085 1 0 7104 7105
mp 183 263 7106
intro 7107
mp 7067 7096 7108
intro 7109
dne 7110
intro 7111
gen 7112
gen 7113
gen 7114
mp 187 7066 7115
intro 7116
= 250 20
imp 7118 83
all 7119
imp 7120 83
spec 152 0 263
mp 146 7122 263
= 256 96
imp 7124 83
all 7125
imp 7126 83
spec 7125 0 263
+ 255 8
= 7129 0
= 0 96
= 0 117
refl 119
law 7133
subst 7132 119 20 263 7134
refl 20
law 7136
subst 7131 20 119 7135 7137
= 7129 112
= 0 20
refl 8
law 7141
subst 7140 8 147 263 7142
+ 54 7018
+ 96 147
+ 111 9
= 0 7146
= 7146 0
+ 96 209
+ 54 8
+ 111 7150
= 7151 0
+ 54 97
+ 54 3848
= 7154 209
= 112 6939
spec 18 96 263
spec 7156 0 7157
refl 7153
law 7159
subst 7155 97 7018 7158 7160
+ 111 209
+ 54 112
= 7162 7163
+ 220 11
+ 8 274
= 7165 7166
all 7167
spec 37 96 263
spec 7168 54 7169
spec 7164 0 7170
subst 7152 7153 7144 7161 7171
= 7146 112
refl 7145
law 7174
subst 7173 147 209 7007 7175
subst 7148 7149 7144 7172 7176
subst 7147 7145 7144 7177 7175
+ 1270 0
+ 1326 8
= 7180 0
+ 1326 0
= 7182 7163
+ 7150 0
+ 54 11
= 7184 7185
all 7186
spec 26 54 263
spec 7187 96 7188
spec 7183 0 7189
subst 7181 7153 7144 7161 7190
= 7129 16
spec 7156 54 7157
= 0 281
s 1650
s 2291
= 7196 147
refl 7195
law 7198
subst 7197 1650 96 1652 7199
addS 96 1
law 7201
subst 3479 7195 249 7200 7202
refl 264
law 7204
subst 7194 264 249 7203 7205
subst 1325 264 1270 7193 7206
refl 250
law 7208
subst 7192 249 1270 7207 7209
subst 7130 7179 7144 7191 7210
subst 7130 7144 7145 7178 7211
subst 7139 147 8 7143 7212
subst 7130 119 20 7138 7213
mp 7118 7128 7214
intro 7215
mp 7127 263 7216
intro 7217
gen 7218
mp 150 7123 7219
intro 7220
dne 7221
mp 7121 263 7222
intro 7223
= 96 97
subst 7043 0 1 263 7056
= 0 1650
refl 2159
law 7228
subst 7227 2159 20 2161 7229
subst 7225 1 0 7226 7230
subst 1896 28 8 263 7231
mp 40 263 7232
intro 7233
dne 7234
mp 7121 263 7235
intro 7236
mp 146 7224 7237
intro 7238
dne 7239
mp 7121 263 7240
intro 7241
gen 7242
mp 91 263 7243
intro 7244
dne 7245
intro 7246
intro 7247
gen 7248
gen 7249
mp 170 7117 7250
intro 7251
= 11 130
imp 7253 83
all 7254
imp 7255 83
imp 195 7256
all 7257
imp 160 7258
all 7259
imp 86 83
= 11 1
imp 7262 83
all 7263
imp 7264 83
imp 7261 7265
all 7266
ind 160
spec 86 0 263
mp 86 263 7269
intro 7270
dne 7271
intro 7272
gen 7273
mp 7267 7268 7274
= 28 249
imp 7276 83
all 7277
imp 7278 83
= 11 255
imp 7280 83
all 7281
imp 7282 83
spec 137 0 263
spec 136 20 7284
spec 7086 0 263
= 256 8
imp 7287 83
all 7288
imp 7289 83
= 256 9
imp 7291 83
all 7292
imp 7293 83
imp 7080 7294
spec 137 20 263
spec 7295 0 7296
mp 105 7297 263
subst 7290 147 8 7143 7298
mp 7121 263 7299
intro 7300
mp 5569 7286 7301
mp 183 7285 7302
subst 7283 147 8 7143 7303
mp 7279 263 7304
intro 7305
gen 7306
mp 150 7123 7307
intro 7308
dne 7309
mp 7256 263 7310
intro 7311
= 11 249
imp 7313 83
all 7314
imp 7315 83
spec 86 9 263
subst 7316 1 0 7226 7317
mp 7256 263 7318
intro 7319
mp 146 7312 7320
intro 7321
dne 7322
intro 7323
gen 7324
intro 7325
gen 7326
mp 7260 7275 7327
mp 161 7252 7328
intro 7329
= 147 1
imp 7331 83
= 9 147
imp 7333 83
all 7334
imp 7335 83
imp 7332 7336
imp 152 7337
all 7338
imp 3690 83
= 1 147
imp 7341 83
all 7342
imp 7343 83
imp 7340 7344
ind 152
mp 3690 263 3696
intro 7347
dne 7348
intro 7349
mp 7345 7346 7350
= 147 147
spec 7334 0 263
refl 147
law 7354
mp 7352 7353 7355
intro 7356
intro 7357
intro 7358
gen 7359
mp 7339 7351 7360
mp 153 7330 7361
intro 7362
nz 0
law 7364
+ 8 147
= 7366 2224
+ 0 9
= 7368 2
= 9 1
imp 7369 7370
+ 0 130
= 7372 16
= 130 8
imp 7373 7374
all 7375
spec 49 147 263
spec 7376 1 7377
spec 7371 8 7378
+ 20 9
= 7380 0
+ 130 8
= 7382 0
= 0 2159
refl 2224
law 7385
subst 7384 2224 8 2226 7386
subst 7383 8 2224 7387 263
+ 54 16
= 0 7382
+ 1567 8
= 7391 0
+ 54 21
= 7393 209
= 28 45
spec 18 8 263
spec 7395 0 7396
refl 7185
law 7398
subst 7394 11 16 7397 7399
+ 1567 0
+ 54 28
= 7401 7402
spec 7187 8 7188
spec 7403 0 7404
subst 7392 7185 7389 7400 7405
= 7382 16
= 130 0
spec 7395 54 7396
= 0 270
= 270 0
s 2159
= 7412 147
refl 6996
law 7414
subst 7413 2224 8 2226 7415
addS 8 1
law 7417
subst 7411 6996 9 7416 7418
refl 6992
law 7420
subst 7410 6992 9 7419 7421
subst 7408 6992 7150 7409 7422
refl 10
law 7424
subst 7407 9 7150 7423 7425
subst 7383 7184 7389 7406 7426
subst 7390 10 7389 7427 7425
+ 8 209
+ 20 7150
= 7430 0
+ 20 209
= 7432 7402
+ 96 11
+ 8 97
= 7434 7435
all 7436
spec 37 8 263
spec 7437 54 7438
spec 7433 0 7439
subst 7431 7185 7389 7400 7440
= 7380 28
refl 7366
law 7443
subst 7442 147 209 7007 7444
subst 7381 7429 7389 7441 7445
subst 7381 7389 10 7428 7446
subst 7381 10 2224 7388 7447
mp 7367 7379 7448
mp 7331 7365 7449
mp 83 263 7450
intro 7451
gen 7452
mp 141 263 7453
intro 7454
dne 7455
intro 7456
gen 7457
mp 144 7363 7458
intro 7459
= 250 130
imp 7461 83
all 7462
imp 7463 83
spec 7462 0 263
+ 249 8
= 7466 147
= 0 119
refl 28
law 7469
subst 7468 28 8 263 7470
subst 7140 8 28 7471 7142
= 7466 0
+ 54 45
s 28
s 119
= 0 7476
= 7476 0
+ 45 54
+ 8 96
+ 7480 54
= 7481 0
+ 0 1567
= 7429 7185
spec 37 0 263
spec 36 54 7485
spec 7484 20 7486
+ 0 270
+ 8 264
= 7489 11
= 97 7018
spec 18 20 263
spec 7491 54 7492
refl 7488
law 7494
subst 7490 270 1567 7493 7495
+ 7480 0
= 7497 7435
spec 26 0 263
spec 25 20 7499
spec 7498 54 7500
subst 7482 7488 7483 7496 7501
subst 7482 7483 7474 7487 7502
s 45
= 0 7481
+ 45 1
s 7506
+ 7480 1
s 7508
= 7509 147
add0 45
law 7511
refl 7507
law 7513
subst 7510 7506 45 7512 7514
addS 45 1
law 7516
subst 7482 7507 7504 7515 7517
refl 7479
law 7519
subst 7505 7479 7504 7518 7520
= 7476 147
spec 7491 0 7492
refl 7475
law 7524
subst 7522 28 45 7523 7525
subst 7478 7504 7479 7521 7526
subst 7478 7479 7474 7503 7527
subst 7477 7475 7474 7528 7525
+ 1270 8
= 7530 0
+ 54 119
= 7532 209
refl 7402
law 7534
subst 7533 28 45 7523 7535
= 7179 7153
spec 7187 20 7188
spec 7537 0 7538
subst 7531 7402 7474 7536 7539
= 7466 16
= 0 264
= 7195 147
refl 7412
law 7544
subst 7543 2159 20 2161 7545
addS 20 1
law 7547
subst 1911 7412 130 7546 7548
refl 270
law 7550
subst 7542 270 130 7549 7551
subst 4915 270 1567 7493 7552
refl 131
law 7554
subst 7541 130 1567 7553 7555
subst 7473 7401 7474 7540 7556
subst 7473 7474 7475 7529 7557
subst 7467 28 8 7472 7558
mp 132 7465 7559
intro 7560
mp 7464 263 7561
intro 7562
gen 7563
mp 91 263 7564
intro 7565
dne 7566
intro 7567
gen 7568
gen 7569
mp 138 7460 7570
intro 7571
+ 220 96
+ 7573 0
= 7574 117
imp 7575 83
all 7576
imp 7577 83
+ 219 111
+ 7579 0
= 7580 7573
imp 7581 83
all 7582
imp 7583 83
+ 7573 11
= 7585 117
spec 7582 11 263
+ 7579 21
= 7588 7018
+ 220 8
= 0 220
= 0 3644
refl 7590
law 7593
subst 7592 7590 111 263 7594
refl 111
law 7596
subst 7591 111 7590 7595 7597
+ 3644 0
= 7588 7599
= 0 3848
refl 97
law 7602
subst 7601 97 20 263 7603
subst 7131 20 97 7604 7137
= 7588 0
+ 96 220
+ 8 7607
+ 0 7608
+ 7590 97
+ 3644 3848
= 0 7611
= 7611 0
+ 8 220
+ 7614 7018
+ 20 219
+ 7616 307
= 7617 0
+ 0 7607
+ 8 7619
spec 7437 0 7438
spec 35 7607 7621
+ 220 7018
+ 8 7623
+ 219 307
+ 20 7625
= 7626 28
= 7625 0
+ 0 7573
+ 8 7579
= 7630 11
+ 0 219
= 3776 7632
spec 18 220 263
spec 7633 96 7634
refl 7629
law 7636
subst 7631 7573 7607 7635 7637
+ 351 11
+ 8 6711
= 7639 7640
all 7641
spec 37 220 263
spec 7642 0 7643
spec 6915 96 7644
subst 7628 7629 7619 7638 7645
refl 7624
law 7647
subst 7627 7623 7619 7646 7648
+ 7616 0
+ 20 3776
= 7650 7651
+ 119 0
= 7653 7434
all 7654
spec 26 8 263
spec 7655 220 7656
spec 7652 7018 7657
subst 7618 7624 7620 7649 7658
subst 7618 7620 7609 7622 7659
+ 7614 97
+ 7616 3848
= 7662 7650
refl 7661
law 7664
subst 7663 97 7018 7158 7665
+ 0 3848
= 7611 7667
spec 7633 8 7634
refl 7610
law 7670
subst 7668 7590 7614 7669 7671
subst 7613 7661 7615 7666 7672
subst 7613 7615 7609 7660 7673
subst 7612 7610 7609 7674 7671
+ 7607 16
+ 111 219
+ 7677 7012
= 7678 0
+ 0 7614
+ 96 7680
+ 8 7616
+ 111 7682
= 7683 0
+ 96 7614
+ 0 7685
+ 111 7616
+ 8 7687
= 7688 11
+ 111 28
+ 20 112
= 7690 7691
spec 7168 8 7169
spec 7692 220 7693
refl 7686
law 7695
subst 7689 7685 7608 7694 7696
+ 111 11
+ 8 112
= 7698 7699
spec 7168 0 7169
spec 7700 7614 7701
subst 7684 7686 7609 7697 7702
+ 220 16
+ 96 7704
+ 219 7012
+ 111 7706
= 7707 112
= 7706 0
+ 0 7590
+ 8 3644
= 7711 11
refl 7710
law 7713
subst 7712 7590 7614 7669 7714
spec 6915 8 7644
subst 7709 7710 7680 7715 7716
refl 7705
law 7718
subst 7708 7704 7680 7717 7719
+ 7677 0
+ 111 3776
= 7721 7722
+ 7590 0
= 7724 7165
all 7725
spec 26 96 263
spec 7726 220 7727
spec 7723 16 7728
subst 7679 7705 7681 7720 7729
subst 7679 7681 7609 7703 7730
+ 7607 11
+ 7677 21
= 7733 7721
refl 7732
law 7735
subst 7734 11 16 7397 7736
+ 0 21
= 7588 7738
refl 7585
law 7740
subst 7739 7573 7607 7635 7741
subst 7606 7732 7676 7737 7742
subst 7606 7676 7609 7731 7743
subst 7606 7609 7610 7675 7744
subst 7600 97 20 7605 7745
subst 7589 7590 111 7598 7746
mp 7586 7587 7747
intro 7748
mp 7584 263 7749
intro 7750
gen 7751
mp 100 263 7752
intro 7753
dne 7754
mp 7578 263 7755
intro 7756
gen 7757
mp 115 263 7758
intro 7759
dne 7760
intro 7761
intro 7762
gen 7763
gen 7764
gen 7765
gen 7766
mp 129 7572 7767
intro 7768
= 112 20
imp 7770 83
all 7771
imp 7772 83
= 274 96
imp 7774 83
all 7775
imp 7776 83
= 7698 20
spec 7775 11 263
+ 220 21
= 7780 0
= 7780 16
= 0 111
= 0 2137
refl 3848
law 7785
subst 7784 3848 96 263 7786
refl 96
law 7788
subst 7783 96 3848 7787 7789
+ 0 307
+ 3848 0
+ 2137 8
= 0 7793
= 7793 0
+ 307 0
+ 297 8
= 7797 0
+ 8 6939
spec 35 111 7621
+ 20 7590
= 7801 28
spec 6816 0 6817
refl 7699
law 7804
subst 7802 112 6939 7803 7805
+ 297 0
+ 20 274
= 7807 7808
spec 7655 111 7656
spec 7809 0 7810
subst 7798 7699 7799 7806 7811
subst 7798 7799 7791 7800 7812
= 7793 16
spec 6816 8 6817
refl 7792
law 7816
subst 7814 3848 307 7815 7817
subst 7795 7796 7791 7813 7818
subst 7794 7792 7791 7819 7817
+ 111 16
+ 220 7012
= 7822 0
+ 8 2137
= 7824 11
refl 7667
law 7826
subst 7825 3848 307 7815 7827
spec 6916 0 6917
spec 7167 8 7829
subst 7823 7667 7791 7828 7830
= 7780 274
refl 7698
law 7833
subst 7832 11 16 7397 7834
subst 7781 7821 7791 7831 7835
subst 7781 7791 7792 7820 7836
subst 7782 3848 96 7790 7837
subst 7781 97 20 7605 7838
mp 7778 7779 7839
intro 7840
mp 7777 263 7841
intro 7842
gen 7843
mp 100 263 7844
intro 7845
dne 7846
mp 7773 263 7847
intro 7848
gen 7849
mp 100 263 7850
intro 7851
dne 7852
intro 7853
intro 7854
gen 7855
gen 7856
gen 7857
mp 110 7769 7858
intro 7859
= 2224 0
spec 90 1 263
= 2159 0
subst 7863 8 0 263 2226
mp 7861 7862 7864
intro 7865
intro 7866
gen 7867
gen 7868
mp 95 7860 7869
intro 7870
spec 84 0 263
mp 6 7872 6974
intro 7873
gen 7874
mp 87 7871 7875
intro 7876
* 201 8
= 7878 0
* 0 21
* 8 201
= 7881 0
* 0 20
+ 7883 64
* 8 96
* 8 20
+ 7885 7886
= 7887 0
+ 70 64
+ 6775 7886
= 7890 6777
spec 66 0 263
spec 65 8 7892
refl 7889
law 7894
subst 7891 64 59 7893 7895
+ 0 7886
= 7887 7897
spec 65 20 7892
refl 7884
law 7900
subst 7898 7883 70 7899 7901
subst 7888 7889 77 7896 7902
* 8 97
+ 7885 59
= 7904 7905
spec 74 0 263
spec 73 20 7907
spec 7906 8 7908
subst 7882 7884 77 7903 7909
* 201 0
* 0 201
= 7911 7912
spec 66 21 263
spec 7913 0 7914
subst 7879 7880 77 7910 7915
gen 7916
gen 7917
gen 7918
mp 81 7877 7919
intro 7920
* 20 7366
* 20 147
+ 69 7923
= 7922 7924
imp 72 7925
all 7926
* 8 2
* 8 1
+ 59 7929
= 7928 7930
ind 72
* 20 2224
= 7933 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 7937 7938
* 20 1
= 0 7940
mul0 8
law 7942
refl 7929
law 7944
subst 7941 7929 1 7943 7945
refl 7936
law 7947
subst 7939 1 7929 7946 7948
= 0 7937
add0 59
law 7951
subst 7950 7936 59 7952 7948
subst 7935 7936 7930 7949 7953
= 7933 70
refl 7928
law 7956
subst 7955 2 0 2348 7957
subst 7934 59 7930 7954 7958
mp 7931 7932 7959
* 96 7380
= 7961 0
* 20 12
s 21
* 96 7964
= 7965 0
+ 68 20
* 96 21
+ 7968 96
= 7969 0
+ 71 20
* 96 20
+ 7972 6775
+ 7973 96
= 7974 0
+ 70 20
+ 69 7976
+ 6775 96
+ 7972 7978
+ 7972 0
= 7979 7980
* 96 9
= 0 7982
mulS 20 0
law 7984
refl 7923
law 7986
subst 7983 7923 7976 7985 7987
refl 7977
law 7989
subst 7981 7976 7923 7988 7990
+ 7973 0
+ 7972 6777
= 7992 7993
* 111 96
+ 7995 8
+ 7996 0
+ 7995 11
= 7997 7998
all 7999
spec 26 69 263
spec 8000 70 8001
spec 7994 20 8002
subst 7975 7977 7924 7991 8003
= 7969 7018
refl 7967
law 8006
subst 8005 68 71 263 8007
subst 7970 7971 7924 8004 8008
mulS 20 11
law 8010
subst 7966 7967 7924 8009 8011
* 96 0
= 7961 8013
addS 8 0
law 8015
refl 7922
law 8017
subst 8014 7366 12 8016 8018
subst 7962 7963 7924 8012 8019
intro 8020
gen 8021
mp 7927 7960 8022
gen 8023
gen 8024
mp 75 7921 8025
intro 8026
* 8 147
* 147 8
= 8028 8029
imp 65 8030
all 8031
* 0 1
= 8033 51
ind 65
= 7929 0
= 0 395
refl 51
law 8038
subst 8037 51 1 1703 8039
mul0 0
law 8041
subst 8036 1 51 8040 8042
mp 8034 8035 8043
* 20 9
= 8045 0
+ 59 8
+ 69 20
= 8048 0
+ 64 8
* 9 20
= 0 8051
spec 62 0 263
spec 61 8 8053
refl 8029
law 8055
subst 8052 8029 8050 8054 8056
= 8048 45
refl 8047
law 8059
subst 8058 59 64 263 8060
subst 8049 8050 8029 8057 8061
mulS 8 0
law 8063
subst 8046 8047 8029 8062 8064
intro 8065
gen 8066
mp 8032 8044 8067
gen 8068
mp 67 8027 8069
intro 8070
* 9 147
+ 8028 147
= 8072 8073
imp 61 8074
all 8075
* 147 1
+ 8033 1
= 8077 8078
ind 61
* 9 1
= 8081 0
+ 7929 1
= 0 8083
add0 8033
law 8085
refl 8078
law 8087
subst 8084 8078 8033 8086 8088
= 0 7929
refl 8033
law 8091
subst 8090 8033 1 8042 8092
subst 2423 8033 8078 8089 8093
mul0 147
law 8095
subst 8082 1 8078 8094 8096
mp 8079 8080 8097
* 130 9
= 8099 0
+ 58 9
* 130 8
+ 8102 130
= 8103 0
+ 60 9
+ 69 8
+ 8106 130
= 8107 0
+ 60 8
s 8109
+ 8106 20
s 8111
= 8112 0
+ 8047 0
s 8114
+ 8048 8
s 8116
= 8117 0
+ 8047 147
+ 8048 9
= 8120 7368
= 0 8045
refl 8028
law 8123
subst 8122 8028 8047 8064 8124
refl 8119
law 8126
subst 8121 8047 8028 8125 8127
= 0 8120
addS 8047 0
law 8130
subst 8129 8119 8115 8131 8127
subst 8118 8119 8073 8128 8132
= 8112 147
+ 8106 0
+ 7938 8
= 8135 8136
+ 7972 8
+ 8138 0
+ 7980 8
= 8139 8140
all 8141
spec 32 59 263
spec 8142 0 8143
spec 8137 8 8144
refl 8110
law 8146
subst 8134 8109 8114 8145 8147
subst 8113 8115 8073 8133 8148
addS 60 8
law 8150
subst 8108 8110 8073 8149 8151
= 8103 7372
refl 8101
law 8154
subst 8153 58 60 263 8155
subst 8104 8105 8073 8152 8156
mulS 9 0
law 8158
subst 8100 8101 8073 8157 8159
intro 8160
gen 8161
mp 8076 8098 8162
gen 8163
mp 63 8071 8164
intro 8165
* 54 147
= 8167 147
imp 56 8168
all 8169
* 54 1
= 8171 1
ind 56
mul0 54
law 8174
mp 8172 8173 8175
* 54 9
= 8177 0
+ 382 54
= 8179 0
s 979
+ 382 1
s 8182
= 8183 0
s 55
s 382
= 8186 147
refl 8185
law 8188
subst 8187 55 0 263 8189
= 8183 147
add0 55
law 8192
refl 8181
law 8194
subst 8191 979 55 8193 8195
subst 8184 8185 147 8190 8196
addS 55 1
law 8198
subst 8180 8181 147 8197 8199
mulS 54 0
law 8201
subst 8178 2615 147 8200 8202
intro 8203
gen 8204
mp 8170 8176 8205
mp 57 8166 8206
intro 8207
* 1 147
= 8209 1
imp 52 8210
all 8211
* 1 1
= 8213 1
ind 52
mul0 1
law 8216
mp 8214 8215 8217
* 1 9
= 8219 0
+ 395 1
= 8221 0
add0 51
law 8223
subst 8222 51 1 263 8224
mulS 1 0
law 8226
subst 8220 679 1 8225 8227
intro 8228
gen 8229
mp 8212 8218 8230
mp 53 8208 8231
intro 8232
= 97 28
= 96 20
imp 8234 8235
= 112 11
imp 8237 2131
all 8238
spec 43 20 263
spec 8239 8 8240
spec 8236 0 8241
= 119 0
= 7480 0
subst 8244 16 11 7091 263
subst 8243 45 11 8245 7523
mp 39 8242 8246
intro 8247
gen 8248
gen 8249
gen 8250
mp 50 8233 8251
intro 8252
+ 20 147
= 8254 7366
imp 8255 40
imp 41 8256
all 8257
= 2224 2
imp 8259 88
ind 41
subst 7863 2 0 2348 263
subst 200 2224 0 8262 7387
intro 8263
mp 8260 8261 8264
= 7475 12
inj 28 11
law 8267
+ 96 9
= 8269 0
subst 8270 7366 12 8016 263
= 0 8269
addS 20 0
law 8273
refl 8254
law 8275
subst 8272 8254 7475 8274 8276
subst 7478 8254 12 8271 8277
mp 8266 8268 8278
mp 39 263 8279
intro 8280
intro 8281
gen 8282
mp 8258 8265 8283
gen 8284
gen 8285
mp 44 8253 8286
intro 8287
+ 96 21
= 8289 0
+ 201 8
= 8291 0
+ 7012 0
+ 7013 0
+ 20 97
= 8294 8295
spec 7655 20 7656
spec 8296 0 8297
= 8291 16
spec 7491 8 7492
refl 22
law 8301
subst 8299 21 7012 8300 8302
subst 8292 8293 34 8298 8303
= 0 8291
+ 201 0
+ 96 28
= 8306 8307
= 7792 7698
all 8309
spec 26 20 263
spec 8310 8 8311
spec 8308 0 8312
subst 8305 22 23 8313 8302
subst 8290 22 34 8304 8314
gen 8315
gen 8316
gen 8317
mp 38 8288 8318
intro 8319
+ 20 16
+ 119 20
= 0 8322
spec 8310 0 8311
spec 7654 8 8324
refl 29
law 8326
subst 8323 29 8321 8325 8327
= 8289 97
refl 23
law 8330
subst 8329 11 16 7397 8331
subst 8290 8321 29 8328 8332
subst 8292 23 29 8333 8313
gen 8334
gen 8335
gen 8336
mp 33 8320 8337
intro 8338
+ 21 147
+ 20 7366
= 8340 8341
imp 24 8342
all 8343
+ 11 1
+ 8 2
= 8345 8346
ind 24
+ 21 1
= 8349 0
= 21 28
= 0 2224
refl 2
law 8353
subst 8352 2 0 2348 8354
refl 11
law 8356
subst 8351 0 2 8355 8357
add0 11
law 8359
subst 8350 11 8346 8358 8360
mp 8347 8348 8361
+ 201 9
= 8363 0
s 22
s 8291
= 8366 0
s 23
s 8289
= 8369 0
+ 20 12
+ 96 7964
= 8372 97
= 0 7380
subst 8374 7366 12 8016 7444
refl 8371
law 8376
subst 8373 12 7366 8375 8377
= 0 8372
addS 20 11
law 8380
subst 8379 8371 8368 8381 8377
subst 8370 8371 8341 8378 8382
= 8366 147
refl 8365
law 8385
subst 8384 22 23 263 8386
subst 8367 8368 8341 8383 8387
addS 21 0
law 8389
subst 8364 8365 8341 8388 8390
intro 8391
gen 8392
mp 8344 8362 8393
gen 8394
gen 8395
mp 27 8339 8396
intro 8397
+ 147 8
= 7366 8399
imp 17 8400
all 8401
= 2 5
ind 17
= 0 2218
refl 5
law 8406
subst 8405 5 0 6974 8407
subst 7861 0 5 8408 2348
mp 8403 8404 8409
= 7964 0
s 16
+ 9 20
= 0 8413
spec 14 0 263
spec 13 8 8415
refl 8399
law 8417
subst 8414 8399 8412 8416 8418
= 7964 147
refl 12
law 8421
subst 8420 11 16 263 8422
subst 8411 8412 8399 8419 8423
subst 7381 12 8399 8424 8016
intro 8425
gen 8426
mp 8402 8410 8427
gen 8428
mp 19 8398 8429
intro 8430
+ 9 147
s 7366
= 8432 8433
imp 13 8434
all 8435
+ 147 1
= 8437 6995
ind 13
+ 9 1
= 8440 0
subst 7333 0 2 8355 7355
add0 147
law 8443
subst 8441 147 6995 8442 8444
mp 8438 8439 8445
+ 130 9
= 8447 0
s 10
s 7382
= 8450 0
s 12
s 7964
= 8453 147
refl 8452
law 8455
subst 8454 12 7366 8375 8456
= 8450 147
refl 8449
law 8459
subst 8458 10 12 263 8460
subst 8451 8452 8433 8457 8461
addS 9 0
law 8463
subst 8448 8449 8433 8462 8464
intro 8465
gen 8466
mp 8436 8446 8467
gen 8468
mp 15 8431 8469
intro 8470
+ 1 147
= 8472 147
imp 6 8473
all 8474
ind 6
mp 758 8476 1658
+ 1 9
= 8478 0
s 5
s 2218
= 8481 147
refl 8480
law 8483
subst 8482 5 0 263 8484
addS 1 0
law 8486
subst 8479 8480 147 8485 8487
intro 8488
gen 8489
mp 8475 8477 8490
mp 7 8471 8491
intro 8492
gen 2348
mp 4 8493 8494"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((n2 + (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 + (Nat.succ 0)) + n3) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (n2 + (Nat.succ 0))) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n5 : Nat, ((((n1 + (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 + (Nat.succ 0)) + n4) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (n1 + (Nat.succ 0))) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n4) → False)) → False)) → ((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n3) → False)) → False)) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((n2 + (Nat.succ 0)) + n5) = n0)) → (((n2 + (Nat.succ 0)) + n3) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (n2 + (Nat.succ 0)))) → (n3 = 0))) → ((((∃ n5 : Nat, (((n1 + (Nat.succ 0)) + n5) = n0)) → (((n1 + (Nat.succ 0)) + n4) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (n1 + (Nat.succ 0)))) → (n4 = 0))) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) → (((∃ n5 : Nat, (((Nat.succ n1) + n5) = n3)) → (∃ n5 : Nat, (((Nat.succ n2) + n5) = n4))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n4)) → (∃ n5 : Nat, (((Nat.succ n1) + n5) = n3))))))))))))) :=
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
