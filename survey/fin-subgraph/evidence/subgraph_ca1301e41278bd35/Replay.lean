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
+ 16 4
= 58 12
imp 59 8
all 60
imp 61 8
+ 0 4
= 63 14
imp 64 8
all 65
imp 66 8
imp 62 67
imp 67 62
imp 69 8
imp 68 70
imp 71 8
imp 57 72
imp 51 73
imp 45 74
imp 28 75
all 76
all 77
all 78
all 79
all 80"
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
= 112 20
imp 249 83
all 250
imp 251 83
imp 105 252
imp 252 105
hyp
+ 96 54
+ 256 0
= 257 220
imp 258 83
all 259
imp 260 83
+ 20 54
+ 262 8
= 263 111
imp 261 264
+ 220 0
= 266 256
imp 267 83
all 268
imp 269 83
= 8 1
imp 270 271
+ 111 54
+ 273 0
= 274 220
imp 275 83
all 276
imp 277 83
= 257 111
imp 278 279
= 266 273
imp 281 83
all 282
imp 283 83
imp 284 145
= 10 96
imp 286 83
all 287
imp 288 83
imp 289 83
spec 197 0 255
spec 196 20 291
+ 20 220
+ 273 8
+ 293 294
+ 295 96
s 296
+ 297 0
= 298 296
imp 299 83
all 300
imp 301 83
+ 8 111
+ 303 257
+ 304 20
spec 143 305 255
+ 256 20
+ 111 307
+ 308 220
+ 309 9
+ 310 0
= 311 296
imp 312 83
all 313
imp 314 83
= 298 310
imp 316 83
all 317
imp 318 83
+ 96 219
+ 220 54
+ 321 20
+ 320 322
+ 323 111
s 324
+ 325 0
+ 273 96
+ 220 327
+ 328 219
+ 329 130
= 326 330
imp 331 83
all 332
imp 333 83
+ 330 0
= 335 8
imp 336 83
all 337
imp 338 83
= 326 8
imp 340 83
all 341
imp 342 83
imp 339 343
imp 334 344
v n7
+ 111 346
+ 219 54
+ 348 96
+ 347 349
+ 350 220
s 351
+ 352 0
= 353 20
imp 354 83
all 355
imp 356 83
= 353 8
imp 358 83
all 359
imp 360 83
imp 92 361
imp 357 362
all 363
+ 96 263
+ 365 111
+ 366 147
s 305
spec 109 368 255
spec 364 367 369
spec 345 305 370
+ 368 1
= 372 367
spec 317 1 255
+ 297 1
= 375 0
* 54 8
* 54 20
* 54 96
* 54 111
s 54
+ 380 381
+ 379 382
+ 378 383
+ 377 384
+ 55 385
= 0 310
= 310 0
+ 380 54
+ 379 389
+ 378 390
+ 377 391
+ 51 392
* 1 8
* 1 96
* 1 111
+ 396 54
+ 395 397
+ 212 398
+ 394 399
+ 55 400
+ 393 401
+ 392 400
= 403 385
+ 1 54
= 405 54
* 54 220
+ 407 54
+ 380 408
+ 379 409
+ 378 410
* 1 220
+ 412 54
+ 396 413
+ 395 414
+ 212 415
+ 411 416
+ 407 381
+ 380 418
+ 379 419
+ 378 420
= 417 421
+ 51 411
+ 55 416
+ 423 424
+ 55 421
= 425 426
imp 422 427
imp 406 428
* 54 219
+ 430 54
+ 407 431
+ 380 432
+ 379 433
* 1 219
+ 435 54
+ 412 436
+ 396 437
+ 395 438
+ 434 439
= 440 8
+ 51 434
+ 55 439
+ 442 443
+ 55 8
= 444 445
imp 441 446
imp 406 447
all 448
= 405 20
* 54 346
+ 451 54
+ 430 452
+ 407 453
+ 380 454
* 1 346
+ 456 54
+ 435 457
+ 412 458
+ 396 459
+ 455 460
= 461 8
+ 51 455
+ 55 460
+ 463 464
= 465 230
imp 462 466
imp 450 467
all 468
all 469
v n8
* 54 471
+ 472 54
+ 451 473
+ 430 474
+ 407 475
+ 476 96
= 477 8
+ 51 476
+ 55 96
+ 479 480
= 481 230
imp 478 482
imp 450 483
all 484
all 485
all 486
+ 51 111
+ 488 480
= 489 230
imp 224 490
imp 450 491
all 492
all 493
all 494
all 495
+ 1 220
= 497 20
+ 488 228
= 499 230
imp 224 500
imp 498 501
all 502
all 503
all 504
all 505
all 506
spec 239 1 255
spec 507 54 508
spec 496 392 509
spec 487 400 510
spec 470 54 511
spec 449 385 512
spec 429 0 513
spec 6 54 255
mp 406 514 515
+ 391 399
= 517 384
+ 54 1
= 519 54
+ 410 415
= 521 420
+ 55 410
+ 51 415
+ 523 524
+ 55 420
= 525 526
imp 522 527
imp 520 528
+ 433 438
= 530 8
+ 55 433
+ 51 438
+ 532 533
= 534 445
imp 531 535
imp 520 536
all 537
= 519 20
+ 454 459
= 540 8
+ 55 454
+ 51 459
+ 542 543
= 544 230
imp 541 545
imp 539 546
all 547
all 548
+ 475 96
= 550 8
+ 55 475
+ 51 96
+ 552 553
= 554 230
imp 551 555
imp 539 556
all 557
all 558
all 559
+ 55 111
+ 561 553
= 562 230
imp 224 563
imp 539 564
all 565
all 566
all 567
all 568
+ 54 220
= 570 20
+ 561 228
= 572 230
imp 224 573
imp 571 574
all 575
all 576
all 577
all 578
all 579
spec 239 54 255
spec 580 1 581
spec 569 391 582
spec 560 399 583
spec 549 54 584
spec 538 384 585
spec 529 8 586
spec 3 54 255
mp 520 587 588
+ 390 398
= 590 383
+ 409 414
= 592 419
+ 55 409
+ 51 414
+ 594 595
+ 55 419
= 596 597
imp 593 598
imp 520 599
+ 432 437
= 601 8
+ 55 432
+ 51 437
+ 603 604
= 605 445
imp 602 606
imp 520 607
all 608
+ 453 458
= 610 8
+ 55 453
+ 51 458
+ 612 613
= 614 230
imp 611 615
imp 539 616
all 617
all 618
+ 474 96
= 620 8
+ 55 474
+ 622 553
= 623 230
imp 621 624
imp 539 625
all 626
all 627
all 628
spec 569 390 582
spec 629 398 630
spec 619 54 631
spec 609 383 632
spec 600 20 633
mp 520 634 588
+ 389 397
= 636 382
+ 408 413
= 638 418
+ 55 408
+ 51 413
+ 640 641
+ 55 418
= 642 643
imp 639 644
imp 520 645
+ 431 436
= 647 8
+ 55 431
+ 51 436
+ 649 650
= 651 445
imp 648 652
imp 520 653
all 654
+ 452 457
= 656 8
+ 55 452
+ 51 457
+ 658 659
= 660 230
imp 657 661
imp 539 662
all 663
all 664
+ 473 96
= 666 8
+ 55 473
+ 668 553
= 669 230
imp 667 670
imp 539 671
all 672
all 673
all 674
spec 569 389 582
spec 675 397 676
spec 665 54 677
spec 655 382 678
spec 646 96 679
mp 520 680 588
+ 54 54
= 682 381
+ 55 54
+ 51 54
+ 684 685
+ 55 381
= 686 687
imp 683 688
imp 520 689
= 682 8
= 686 445
imp 691 692
imp 520 693
all 694
= 686 230
imp 691 696
imp 539 697
all 698
all 699
+ 54 96
= 701 8
+ 684 553
= 703 230
imp 702 704
imp 539 705
all 706
all 707
all 708
spec 569 54 582
spec 709 54 710
spec 700 54 711
spec 695 381 712
spec 690 111 713
mp 520 714 588
= 682 0
s 519
= 717 147
refl 717
law 719
subst 718 519 54 588 720
addS 54 1
law 722
subst 716 717 381 721 723
mp 683 715 724
mp 637 681 725
mp 591 635 726
mp 518 589 727
mp 404 516 728
= 147 401
= 366 393
+ 394 411
= 309 732
= 9 0
+ 732 0
= 310 735
imp 734 736
imp 733 737
= 329 8
= 130 0
= 330 11
imp 740 741
imp 739 742
all 743
+ 321 111
+ 219 745
+ 746 346
= 747 8
+ 747 20
= 749 11
imp 200 750
imp 748 751
all 752
all 753
spec 207 366 255
spec 754 147 755
spec 744 393 756
spec 738 401 757
= 309 0
+ 379 397
+ 378 760
+ 377 761
+ 51 762
+ 380 1
+ 395 764
+ 212 765
+ 394 766
+ 51 767
+ 763 768
+ 762 767
= 770 392
+ 1 1
= 772 1
+ 380 413
+ 379 774
+ 378 775
+ 407 1
+ 396 777
+ 395 778
+ 212 779
+ 776 780
= 781 411
+ 51 776
+ 51 780
+ 783 784
= 785 423
imp 782 786
imp 773 787
+ 407 436
+ 380 789
+ 379 790
+ 430 1
+ 412 792
+ 396 793
+ 395 794
+ 791 795
= 796 8
+ 51 791
+ 51 795
+ 798 799
+ 51 8
= 800 801
imp 797 802
imp 773 803
all 804
= 772 20
+ 430 457
+ 407 807
+ 380 808
+ 451 1
+ 435 810
+ 412 811
+ 396 812
+ 809 813
= 814 8
+ 51 809
+ 51 813
+ 816 817
= 818 230
imp 815 819
imp 806 820
all 821
all 822
* 1 471
+ 824 54
+ 451 825
+ 430 826
+ 407 827
+ 828 96
= 829 8
+ 51 828
+ 831 553
= 832 230
imp 830 833
imp 806 834
all 835
all 836
all 837
+ 488 553
= 839 230
imp 224 840
imp 806 841
all 842
all 843
all 844
all 845
spec 507 1 508
spec 846 762 847
spec 838 767 848
spec 823 1 849
spec 805 392 850
spec 788 0 851
spec 3 1 255
mp 773 852 853
+ 761 766
= 855 391
+ 775 779
= 857 410
+ 55 775
+ 51 779
+ 859 860
= 861 523
imp 858 862
imp 520 863
+ 790 794
= 865 8
+ 55 790
+ 51 794
+ 867 868
= 869 445
imp 866 870
imp 520 871
all 872
+ 808 812
= 874 8
+ 55 808
+ 51 812
+ 876 877
= 878 230
imp 875 879
imp 539 880
all 881
all 882
+ 827 96
= 884 8
+ 55 827
+ 886 553
= 887 230
imp 885 888
imp 539 889
all 890
all 891
all 892
spec 569 761 582
spec 893 766 894
spec 883 54 895
spec 873 391 896
spec 864 8 897
mp 520 898 588
+ 760 765
= 900 390
+ 774 778
= 902 409
+ 55 774
+ 51 778
+ 904 905
= 906 594
imp 903 907
imp 520 908
+ 789 793
= 910 8
+ 55 789
+ 51 793
+ 912 913
= 914 445
imp 911 915
imp 520 916
all 917
+ 807 811
= 919 8
+ 55 807
+ 51 811
+ 921 922
= 923 230
imp 920 924
imp 539 925
all 926
all 927
+ 826 96
= 929 8
+ 55 826
+ 931 553
= 932 230
imp 930 933
imp 539 934
all 935
all 936
all 937
spec 569 760 582
spec 938 765 939
spec 928 54 940
spec 918 390 941
spec 909 20 942
mp 520 943 588
+ 397 764
= 945 389
+ 413 777
= 947 408
+ 55 413
+ 51 777
+ 949 950
= 951 640
imp 948 952
imp 520 953
+ 436 792
= 955 8
+ 55 436
+ 51 792
+ 957 958
= 959 445
imp 956 960
imp 520 961
all 962
+ 457 810
= 964 8
+ 55 457
+ 51 810
+ 966 967
= 968 230
imp 965 969
imp 539 970
all 971
all 972
+ 825 96
= 974 8
+ 55 825
+ 976 553
= 977 230
imp 975 978
imp 539 979
all 980
all 981
all 982
spec 569 397 582
spec 983 764 984
spec 973 54 985
spec 963 389 986
spec 954 96 987
mp 520 988 588
+ 55 1
+ 685 990
= 991 684
imp 520 992
imp 406 993
= 519 8
= 991 445
imp 995 996
imp 406 997
all 998
= 991 230
imp 995 1000
imp 450 1001
all 1002
all 1003
+ 685 480
= 1005 230
imp 702 1006
imp 450 1007
all 1008
all 1009
all 1010
spec 496 54 509
spec 1011 1 1012
spec 1004 54 1013
spec 999 54 1014
spec 994 111 1015
mp 406 1016 515
mp 520 1017 588
mp 946 989 1018
mp 901 944 1019
mp 856 899 1020
mp 771 854 1021
= 111 768
= 365 763
+ 394 776
= 308 1025
= 220 0
+ 1025 0
= 309 1028
imp 1027 1029
imp 1026 1030
= 328 8
= 219 0
= 329 11
imp 1033 1034
imp 1032 1035
all 1036
= 746 8
+ 746 20
= 1039 11
imp 200 1040
imp 1038 1041
all 1042
all 1043
spec 207 365 255
spec 1044 111 1045
spec 1037 763 1046
spec 1031 768 1047
= 308 0
+ 396 1
+ 379 1050
+ 212 1051
+ 394 1052
+ 51 1053
+ 378 398
+ 377 1055
+ 51 1056
+ 1054 1057
+ 1053 1056
= 1059 762
+ 412 1
+ 380 1061
+ 395 1062
+ 212 1063
+ 379 414
+ 378 1065
+ 1064 1066
= 1067 776
+ 51 1064
+ 51 1066
+ 1069 1070
= 1071 783
imp 1068 1072
imp 773 1073
+ 435 1
+ 407 1075
+ 396 1076
+ 395 1077
+ 380 437
+ 379 1079
+ 1078 1080
= 1081 8
+ 51 1078
+ 51 1080
+ 1083 1084
= 1085 801
imp 1082 1086
imp 773 1087
all 1088
+ 456 1
+ 430 1090
+ 412 1091
+ 396 1092
+ 407 458
+ 380 1094
+ 1093 1095
= 1096 8
+ 51 1093
+ 51 1095
+ 1098 1099
= 1100 230
imp 1097 1101
imp 806 1102
all 1103
all 1104
+ 824 1
+ 451 1106
+ 435 1107
+ 412 1108
+ 1109 96
= 1110 8
+ 51 1109
+ 1112 553
= 1113 230
imp 1111 1114
imp 806 1115
all 1116
all 1117
all 1118
spec 846 1053 847
spec 1119 1056 1120
spec 1105 1 1121
spec 1089 762 1122
spec 1074 0 1123
mp 773 1124 853
+ 1052 1055
= 1126 761
+ 1063 1065
= 1128 775
+ 51 1063
+ 55 1065
+ 1130 1131
= 1132 859
imp 1129 1133
imp 406 1134
+ 1077 1079
= 1136 8
+ 51 1077
+ 55 1079
+ 1138 1139
= 1140 445
imp 1137 1141
imp 406 1142
all 1143
+ 1092 1094
= 1145 8
+ 51 1092
+ 55 1094
+ 1147 1148
= 1149 230
imp 1146 1150
imp 450 1151
all 1152
all 1153
+ 1108 96
= 1155 8
+ 51 1108
+ 1157 480
= 1158 230
imp 1156 1159
imp 450 1160
all 1161
all 1162
all 1163
spec 496 1052 509
spec 1164 1055 1165
spec 1154 54 1166
spec 1144 761 1167
spec 1135 8 1168
mp 406 1169 515
+ 1051 398
= 1171 760
+ 1062 414
= 1173 774
+ 51 1062
+ 55 414
+ 1175 1176
= 1177 904
imp 1174 1178
imp 406 1179
+ 1076 437
= 1181 8
+ 51 1076
+ 55 437
+ 1183 1184
= 1185 445
imp 1182 1186
imp 406 1187
all 1188
+ 1091 458
= 1190 8
+ 51 1091
+ 55 458
+ 1192 1193
= 1194 230
imp 1191 1195
imp 450 1196
all 1197
all 1198
+ 1107 96
= 1200 8
+ 51 1107
+ 1202 480
= 1203 230
imp 1201 1204
imp 450 1205
all 1206
all 1207
all 1208
spec 496 1051 509
spec 1209 398 1210
spec 1199 54 1211
spec 1189 760 1212
spec 1180 20 1213
mp 406 1214 515
+ 1050 397
= 1216 397
+ 1061 413
= 1218 413
+ 55 1061
+ 1220 641
= 1221 949
imp 1219 1222
imp 520 1223
+ 1075 436
= 1225 8
+ 55 1075
+ 1227 650
= 1228 445
imp 1226 1229
imp 520 1230
all 1231
+ 1090 457
= 1233 8
+ 55 1090
+ 1235 659
= 1236 230
imp 1234 1237
imp 539 1238
all 1239
all 1240
+ 1106 96
= 1242 8
+ 55 1106
+ 1244 553
= 1245 230
imp 1243 1246
imp 539 1247
all 1248
all 1249
all 1250
spec 569 1050 582
spec 1251 397 1252
spec 1241 54 1253
spec 1232 397 1254
spec 1224 96 1255
mp 520 1256 588
+ 51 1
+ 1258 685
= 1259 685
imp 406 1260
imp 773 1261
= 405 8
= 1259 801
imp 1263 1264
imp 773 1265
all 1266
= 1259 230
imp 1263 1268
imp 806 1269
all 1270
all 1271
+ 1 96
= 1273 8
+ 1258 553
= 1275 230
imp 1274 1276
imp 806 1277
all 1278
all 1279
all 1280
spec 846 1 847
spec 1281 54 1282
spec 1272 1 1283
spec 1267 54 1284
spec 1262 111 1285
mp 773 1286 853
mp 406 1287 515
mp 1217 1257 1288
mp 1172 1215 1289
mp 1127 1170 1290
mp 1060 1125 1291
= 263 1057
= 96 1054
+ 394 1064
= 111 1295
= 307 0
+ 1295 0
= 308 1298
imp 1297 1299
imp 1296 1300
= 220 8
= 327 0
= 328 11
imp 1303 1304
imp 1302 1305
all 1306
= 219 8
+ 219 20
= 1309 11
imp 200 1310
imp 1308 1311
all 1312
all 1313
spec 207 96 255
spec 1314 263 1315
spec 1307 1054 1316
spec 1301 1057 1317
= 0 1295
= 1295 0
spec 6 96 255
+ 1 1053
+ 1 1064
= 1323 5
= 1064 0
+ 1 1052
+ 1 1063
= 1327 5
= 1063 0
+ 1 1051
+ 1 1062
= 1331 5
= 1062 0
+ 96 1
add0 96
law 1335
+ 96 1050
+ 111 1061
= 1338 112
= 1061 0
add0 1
law 1341
= 1061 2
spec 52 111 255
refl 1050
law 1345
subst 1343 396 1 1344 1346
subst 1340 772 1 1342 1347
refl 1337
law 1349
subst 1339 1050 1 1348 1350
+ 0 1061
= 1062 1352
spec 56 96 255
refl 1051
law 1355
subst 1353 379 96 1354 1356
subst 1333 1337 1334 1351 1357
subst 1333 1334 96 1336 1358
refl 1330
law 1360
subst 1332 1051 96 1359 1361
+ 0 1062
= 1063 1363
spec 52 20 255
refl 1052
law 1366
subst 1364 212 1 1365 1367
subst 1329 1330 1273 1362 1368
subst 1329 1273 96 1321 1369
refl 1326
law 1371
subst 1328 1052 96 1370 1372
+ 0 1063
= 1064 1374
spec 52 8 255
refl 1053
law 1377
subst 1375 394 1 1376 1378
subst 1325 1326 1273 1373 1379
subst 1325 1273 96 1321 1380
refl 1322
law 1382
subst 1324 1053 96 1381 1383
+ 0 1064
= 1295 1385
spec 52 0 255
refl 1054
law 1388
subst 1386 51 1 1387 1389
subst 1320 1322 1273 1384 1390
subst 1320 1273 96 1321 1391
subst 1319 1054 96 1392 1389
mp 1294 1318 1393
+ 394 1055
+ 51 1395
+ 395 1050
+ 212 1397
+ 377 1398
+ 51 1399
+ 1396 1400
+ 1395 1399
= 1402 1056
+ 212 1065
+ 396 1061
+ 395 1405
+ 378 1406
+ 1404 1407
= 1408 1066
+ 51 1404
+ 51 1407
+ 1410 1411
= 1412 1070
imp 1409 1413
imp 773 1414
+ 395 1079
+ 412 1075
+ 396 1417
+ 379 1418
+ 1416 1419
= 1420 8
+ 51 1416
+ 51 1419
+ 1422 1423
= 1424 801
imp 1421 1425
imp 773 1426
all 1427
+ 396 1094
+ 435 1090
+ 412 1430
+ 380 1431
+ 1429 1432
= 1433 8
+ 51 1429
+ 51 1432
+ 1435 1436
= 1437 230
imp 1434 1438
imp 806 1439
all 1440
all 1441
+ 456 825
+ 430 1443
+ 412 1444
+ 1445 96
= 1446 8
+ 51 1445
+ 1448 553
= 1449 230
imp 1447 1450
imp 806 1451
all 1452
all 1453
all 1454
spec 846 1395 847
spec 1455 1399 1456
spec 1442 1 1457
spec 1428 1056 1458
spec 1415 0 1459
mp 773 1460 853
+ 1055 1398
= 1462 1055
+ 1065 1406
= 1464 1065
+ 51 1065
+ 55 1406
+ 1466 1467
= 1468 1131
imp 1465 1469
imp 406 1470
+ 1079 1418
= 1472 8
+ 51 1079
+ 55 1418
+ 1474 1475
= 1476 445
imp 1473 1477
imp 406 1478
all 1479
+ 1094 1431
= 1481 8
+ 51 1094
+ 55 1431
+ 1483 1484
= 1485 230
imp 1482 1486
imp 450 1487
all 1488
all 1489
+ 1444 96
= 1491 8
+ 51 1444
+ 1493 480
= 1494 230
imp 1492 1495
imp 450 1496
all 1497
all 1498
all 1499
spec 496 1055 509
spec 1500 1398 1501
spec 1490 54 1502
spec 1480 1055 1503
spec 1471 8 1504
mp 406 1505 515
+ 398 1397
= 1507 398
+ 414 1405
= 1509 414
+ 51 1405
+ 1176 1511
= 1512 1176
imp 1510 1513
imp 520 1514
+ 437 1417
= 1516 8
+ 51 1417
+ 1184 1518
= 1519 445
imp 1517 1520
imp 520 1521
all 1522
+ 458 1430
= 1524 8
+ 51 1430
+ 1193 1526
= 1527 230
imp 1525 1528
imp 539 1529
all 1530
all 1531
+ 1443 96
= 1533 8
+ 55 1443
+ 1535 553
= 1536 230
imp 1534 1537
imp 539 1538
all 1539
all 1540
all 1541
spec 569 398 582
spec 1542 1397 1543
spec 1532 54 1544
spec 1523 398 1545
spec 1515 20 1546
mp 520 1547 588
+ 397 1050
= 1549 397
+ 413 1061
= 1551 413
+ 51 1061
+ 641 1553
= 1554 641
imp 1552 1555
imp 773 1556
+ 436 1075
= 1558 8
+ 51 1075
+ 650 1560
= 1561 801
imp 1559 1562
imp 773 1563
all 1564
+ 457 1090
= 1566 8
+ 51 1090
+ 659 1568
= 1569 230
imp 1567 1570
imp 806 1571
all 1572
all 1573
+ 51 825
+ 1575 553
= 1576 230
imp 975 1577
imp 806 1578
all 1579
all 1580
all 1581
spec 846 397 847
spec 1582 1050 1583
spec 1574 1 1584
spec 1565 397 1585
spec 1557 96 1586
mp 773 1587 853
+ 685 1258
= 1589 685
imp 520 1590
imp 773 1591
= 1589 801
imp 995 1593
imp 773 1594
all 1595
= 1589 230
imp 995 1597
imp 806 1598
all 1599
all 1600
+ 685 553
= 1602 230
imp 702 1603
imp 806 1604
all 1605
all 1606
all 1607
spec 846 54 847
spec 1608 1 1609
spec 1601 1 1610
spec 1596 54 1611
spec 1592 111 1612
mp 773 1613 853
mp 520 1614 588
mp 1550 1588 1615
mp 1508 1548 1616
mp 1463 1506 1617
mp 1403 1461 1618
= 8 1400
= 262 1396
+ 394 1404
= 256 1622
+ 1622 0
= 307 1624
imp 200 1625
imp 1623 1626
= 273 8
= 96 0
= 327 11
imp 1629 1630
imp 1628 1631
all 1632
= 321 8
= 322 11
imp 200 1635
imp 1634 1636
all 1637
all 1638
spec 207 262 255
spec 1639 8 1640
spec 1633 1396 1641
spec 1627 1400 1642
= 256 0
+ 378 1397
+ 394 1645
+ 51 1646
+ 51 400
+ 1647 1648
+ 1646 400
= 1650 1395
+ 379 1405
+ 212 1652
+ 1653 416
= 1654 1404
+ 51 1653
+ 51 416
+ 1656 1657
= 1658 1410
imp 1655 1659
imp 773 1660
+ 380 1417
+ 395 1662
+ 1663 439
= 1664 8
+ 51 1663
+ 51 439
+ 1666 1667
= 1668 801
imp 1665 1669
imp 773 1670
all 1671
+ 407 1430
+ 396 1673
+ 1674 460
= 1675 8
+ 51 1674
+ 51 460
+ 1677 1678
= 1679 230
imp 1676 1680
imp 806 1681
all 1682
all 1683
+ 456 1106
+ 430 1685
+ 412 1686
+ 1687 96
= 1688 8
+ 51 1687
+ 1690 553
= 1691 230
imp 1689 1692
imp 806 1693
all 1694
all 1695
all 1696
spec 846 1646 847
spec 1697 400 1698
spec 1684 1 1699
spec 1672 1395 1700
spec 1661 0 1701
mp 773 1702 853
+ 1645 399
= 1704 1055
+ 1652 415
= 1706 1065
+ 51 1652
+ 1708 524
= 1709 1466
imp 1707 1710
imp 773 1711
+ 1662 438
= 1713 8
+ 51 1662
+ 1715 533
= 1716 801
imp 1714 1717
imp 773 1718
all 1719
+ 1673 459
= 1721 8
+ 51 1673
+ 1723 543
= 1724 230
imp 1722 1725
imp 806 1726
all 1727
all 1728
+ 1686 96
= 1730 8
+ 51 1686
+ 1732 553
= 1733 230
imp 1731 1734
imp 806 1735
all 1736
all 1737
all 1738
spec 846 1645 847
spec 1739 399 1740
spec 1729 1 1741
spec 1720 1055 1742
spec 1712 8 1743
mp 773 1744 853
+ 1397 398
= 1746 398
+ 1405 414
= 1748 414
+ 55 1405
+ 1750 595
= 1751 1176
imp 1749 1752
imp 520 1753
+ 1417 437
= 1755 8
+ 55 1417
+ 1757 604
= 1758 445
imp 1756 1759
imp 520 1760
all 1761
+ 1430 458
= 1763 8
+ 55 1430
+ 1765 613
= 1766 230
imp 1764 1767
imp 539 1768
all 1769
all 1770
+ 1685 96
= 1772 8
+ 55 1685
+ 1774 553
= 1775 230
imp 1773 1776
imp 539 1777
all 1778
all 1779
all 1780
spec 569 1397 582
spec 1781 398 1782
spec 1771 54 1783
spec 1762 398 1784
spec 1754 20 1785
mp 520 1786 588
+ 1553 641
= 1788 641
imp 1219 1789
imp 773 1790
+ 1560 650
= 1792 801
imp 1226 1793
imp 773 1794
all 1795
+ 1568 659
= 1797 230
imp 1234 1798
imp 806 1799
all 1800
all 1801
+ 51 1106
+ 1803 553
= 1804 230
imp 1243 1805
imp 806 1806
all 1807
all 1808
all 1809
spec 846 1050 847
spec 1810 397 1811
spec 1802 1 1812
spec 1796 397 1813
spec 1791 96 1814
mp 773 1815 853
mp 1217 1816 1288
mp 1747 1787 1817
mp 1705 1745 1818
mp 1651 1703 1819
= 54 1648
= 20 1647
+ 394 1653
= 96 1823
= 54 0
+ 1823 0
= 256 1826
imp 1825 1827
imp 1824 1828
= 111 8
= 273 11
imp 1825 1831
imp 1830 1832
all 1833
+ 220 20
= 1835 11
imp 200 1836
imp 1302 1837
all 1838
all 1839
spec 207 20 255
spec 1840 54 1841
spec 1834 1647 1842
spec 1829 1648 1843
= 0 1823
= 1823 0
+ 1 20
spec 6 20 255
+ 1 1646
+ 1 1653
= 1850 5
= 1653 0
+ 1 1645
+ 1 1652
= 1854 5
= 1652 0
+ 20 1
add0 20
law 1858
+ 20 1397
+ 96 1405
= 1861 97
= 1405 0
+ 1 1050
+ 1 1061
= 1865 5
refl 1864
law 1867
subst 1866 1050 1 1348 1868
= 1405 1352
spec 52 96 255
refl 1397
law 1872
subst 1870 395 1 1871 1873
subst 1863 1864 772 1869 1874
subst 1863 772 1 1342 1875
refl 1860
law 1877
subst 1862 1397 1 1876 1878
+ 0 1405
= 1652 1880
spec 56 20 255
refl 1645
law 1883
subst 1881 378 20 1882 1884
subst 1856 1860 1857 1879 1885
subst 1856 1857 20 1859 1886
refl 1853
law 1888
subst 1855 1645 20 1887 1889
+ 0 1652
= 1653 1891
refl 1646
law 1893
subst 1892 394 1 1376 1894
subst 1852 1853 1847 1890 1895
subst 1852 1847 20 1848 1896
refl 1849
law 1898
subst 1851 1646 20 1897 1899
+ 0 1653
= 1823 1901
refl 1647
law 1903
subst 1902 51 1 1387 1904
subst 1846 1849 1847 1900 1905
subst 1846 1847 20 1848 1906
subst 1845 1647 20 1907 1904
mp 1822 1844 1908
= 54 400
+ 394 0
= 54 1911
imp 1825 1912
spec 217 0 255
spec 216 54 1914
spec 1913 400 1915
= 54 399
= 54 213
imp 1825 1918
+ 395 0
= 8 1920
imp 88 1921
all 1922
spec 217 8 255
spec 1923 54 1924
spec 1919 399 1925
= 54 398
= 54 1920
imp 1825 1928
+ 396 0
= 8 1930
imp 88 1931
all 1932
spec 217 20 255
spec 1933 54 1934
spec 1929 398 1935
= 54 397
= 54 1930
imp 1825 1938
+ 412 0
= 8 1940
imp 88 1941
all 1942
spec 217 96 255
spec 1943 54 1944
spec 1939 397 1945
= 54 54
= 54 1940
imp 1825 1948
+ 435 0
= 8 1950
imp 88 1951
all 1952
spec 217 111 255
spec 1953 54 1954
spec 1949 54 1955
refl 54
law 1957
mp 1947 1956 1958
mp 1937 1946 1959
mp 1927 1936 1960
mp 1917 1926 1961
mp 1910 1916 1962
mp 1821 1909 1963
subst 1644 1649 1396 1820 1964
mp 1621 1643 1965
+ 394 1407
= 0 1967
= 1967 0
+ 1 8
spec 6 8 255
+ 1 1399
+ 1 1407
= 1973 5
= 1407 0
+ 8 1
add0 8
law 1977
+ 8 1398
+ 20 1406
= 1980 28
= 1406 0
+ 1 1397
+ 1 1405
= 1984 5
refl 1983
law 1986
subst 1985 1397 1 1876 1987
= 1406 1880
refl 1398
law 1990
subst 1989 212 1 1365 1991
subst 1982 1983 772 1988 1992
subst 1982 772 1 1342 1993
refl 1979
law 1995
subst 1981 1398 1 1994 1996
+ 0 1406
= 1407 1998
spec 56 8 255
refl 1399
law 2001
subst 1999 377 8 2000 2002
subst 1975 1979 1976 1997 2003
subst 1975 1976 8 1978 2004
refl 1972
law 2006
subst 1974 1399 8 2005 2007
+ 0 1407
= 1967 2009
refl 1400
law 2011
subst 2010 51 1 1387 2012
subst 1969 1972 1970 2008 2013
subst 1969 1970 8 1971 2014
subst 1968 1400 8 2015 2012
mp 1620 1966 2016
subst 1297 1401 1057 1619 2017
mp 1293 1394 2018
subst 1049 1058 763 1292 2019
mp 1024 1048 2020
+ 394 780
= 0 2022
= 2022 0
+ 1 111
spec 6 111 255
+ 1 767
+ 1 780
= 2028 5
= 780 0
+ 1 766
+ 1 779
= 2032 5
= 779 0
+ 1 765
+ 1 778
= 2036 5
= 778 0
+ 1 764
+ 1 777
= 2040 5
= 777 0
+ 111 1
add0 111
law 2044
= 777 2
spec 56 111 255
refl 764
law 2048
subst 2046 380 111 2047 2049
subst 2042 2043 111 2045 2050
refl 2039
law 2052
subst 2041 764 111 2051 2053
+ 0 777
= 778 2055
refl 765
law 2057
subst 2056 395 1 1871 2058
subst 2038 2039 2025 2054 2059
subst 2038 2025 111 2026 2060
refl 2035
law 2062
subst 2037 765 111 2061 2063
+ 0 778
= 779 2065
refl 766
law 2067
subst 2066 212 1 1365 2068
subst 2034 2035 2025 2064 2069
subst 2034 2025 111 2026 2070
refl 2031
law 2072
subst 2033 766 111 2071 2073
+ 0 779
= 780 2075
refl 767
law 2077
subst 2076 394 1 1376 2078
subst 2030 2031 2025 2074 2079
subst 2030 2025 111 2026 2080
refl 2027
law 2082
subst 2029 767 111 2081 2083
+ 0 780
= 2022 2085
refl 768
law 2087
subst 2086 51 1 1387 2088
subst 2024 2027 2025 2084 2089
subst 2024 2025 111 2026 2090
subst 2023 768 111 2091 2088
mp 1023 2021 2092
subst 759 769 393 1022 2093
mp 731 758 2094
+ 54 8
= 2096 0
+ 394 1398
+ 55 2098
+ 1648 2099
+ 400 2098
= 2101 400
+ 212 1406
+ 416 2103
= 2104 416
+ 55 2103
+ 1657 2106
= 2107 424
imp 2105 2108
imp 406 2109
+ 395 1418
+ 439 2111
= 2112 8
+ 55 2111
+ 1667 2114
= 2115 445
imp 2113 2116
imp 406 2117
all 2118
+ 396 1431
+ 460 2120
= 2121 8
+ 55 2120
+ 1678 2123
= 2124 230
imp 2122 2125
imp 450 2126
all 2127
all 2128
+ 435 1443
+ 412 2130
+ 2131 96
= 2132 8
+ 51 2131
+ 2134 480
= 2135 230
imp 2133 2136
imp 450 2137
all 2138
all 2139
all 2140
spec 496 400 509
spec 2141 2098 2142
spec 2129 54 2143
spec 2119 400 2144
spec 2110 0 2145
mp 406 2146 515
+ 399 1398
= 2148 399
+ 415 1406
= 2150 415
+ 51 1406
+ 524 2152
= 2153 524
imp 2151 2154
imp 773 2155
+ 438 1418
= 2157 8
+ 51 1418
+ 533 2159
= 2160 801
imp 2158 2161
imp 773 2162
all 2163
+ 459 1431
= 2165 8
+ 51 1431
+ 543 2167
= 2168 230
imp 2166 2169
imp 806 2170
all 2171
all 2172
+ 2130 96
= 2174 8
+ 51 2130
+ 2176 553
= 2177 230
imp 2175 2178
imp 806 2179
all 2180
all 2181
all 2182
spec 846 399 847
spec 2183 1398 2184
spec 2173 1 2185
spec 2164 399 2186
spec 2156 8 2187
mp 773 2188 853
+ 595 1511
= 2190 595
imp 1510 2191
imp 773 2192
+ 604 1518
= 2194 801
imp 1517 2195
imp 773 2196
all 2197
+ 613 1526
= 2199 230
imp 1525 2200
imp 806 2201
all 2202
all 2203
+ 51 1443
+ 2205 553
= 2206 230
imp 1534 2207
imp 806 2208
all 2209
all 2210
all 2211
spec 846 398 847
spec 2212 1397 2213
spec 2204 1 2214
spec 2198 398 2215
spec 2193 20 2216
mp 773 2217 853
mp 1508 2218 1616
mp 2149 2189 2219
mp 2102 2147 2220
= 0 2099
+ 394 416
= 54 2223
+ 2223 0
= 2096 2225
imp 88 2226
imp 2224 2227
= 54 8
+ 54 20
= 2230 11
imp 200 2231
imp 2229 2232
all 2233
all 2234
spec 207 54 255
spec 2235 0 2236
spec 2234 1648 2237
spec 2228 2099 2238
mp 1821 2239 1963
+ 377 2103
= 0 2241
= 2241 0
add0 0
law 2244
+ 0 2098
+ 8 2103
= 2247 11
= 2103 0
+ 1 1398
+ 1 1406
= 2251 5
refl 2250
law 2253
subst 2252 1398 1 1994 2254
= 2103 1998
refl 2098
law 2257
subst 2256 394 1 1376 2258
subst 2249 2250 772 2255 2259
subst 2249 772 1 1342 2260
refl 2246
law 2262
subst 2248 2098 1 2261 2263
+ 0 2103
= 2241 2265
spec 56 0 255
refl 2099
law 2268
subst 2266 55 0 2267 2269
subst 2243 2246 2 2264 2270
subst 2243 2 0 2245 2271
subst 2242 2099 0 2272 2269
mp 2222 2240 2273
subst 2097 2100 401 2221 2274
spec 210 0 255
subst 734 209 401 2275 2276
mp 730 2095 2277
subst 388 402 386 729 2278
refl 367
law 2280
subst 387 367 386 2279 2281
+ 51 2098
+ 386 2283
+ 385 2098
= 2285 385
+ 421 2103
= 2287 421
+ 51 2103
+ 426 2289
= 2290 426
imp 2288 2291
imp 520 2292
+ 430 381
+ 407 2294
+ 380 2295
+ 379 2296
+ 2297 2111
= 2298 8
+ 55 2297
+ 51 2111
+ 2300 2301
= 2302 445
imp 2299 2303
imp 520 2304
all 2305
+ 451 381
+ 430 2307
+ 407 2308
+ 380 2309
+ 2310 2120
= 2311 8
+ 55 2310
+ 51 2120
+ 2313 2314
= 2315 230
imp 2312 2316
imp 539 2317
all 2318
all 2319
+ 472 381
+ 451 2321
+ 430 2322
+ 407 2323
+ 2324 96
= 2325 8
+ 55 2324
+ 2327 553
= 2328 230
imp 2326 2329
imp 539 2330
all 2331
all 2332
all 2333
spec 569 385 582
spec 2334 2098 2335
spec 2320 54 2336
spec 2306 385 2337
spec 2293 0 2338
mp 520 2339 588
+ 384 1398
= 2341 384
+ 420 1406
= 2343 420
+ 526 2152
= 2345 526
imp 2344 2346
imp 520 2347
+ 2296 1418
= 2349 8
+ 55 2296
+ 2351 2159
= 2352 445
imp 2350 2353
imp 520 2354
all 2355
+ 2309 1431
= 2357 8
+ 55 2309
+ 2359 2167
= 2360 230
imp 2358 2361
imp 539 2362
all 2363
all 2364
+ 2323 96
= 2366 8
+ 55 2323
+ 2368 553
= 2369 230
imp 2367 2370
imp 539 2371
all 2372
all 2373
all 2374
spec 569 384 582
spec 2375 1398 2376
spec 2365 54 2377
spec 2356 384 2378
spec 2348 8 2379
mp 520 2380 588
+ 383 1397
= 2382 383
+ 419 1405
= 2384 419
+ 597 1511
= 2386 597
imp 2385 2387
imp 520 2388
+ 2295 1417
= 2390 8
+ 55 2295
+ 2392 1518
= 2393 445
imp 2391 2394
imp 520 2395
all 2396
+ 2308 1430
= 2398 8
+ 55 2308
+ 2400 1526
= 2401 230
imp 2399 2402
imp 539 2403
all 2404
all 2405
+ 2322 96
= 2407 8
+ 55 2322
+ 2409 553
= 2410 230
imp 2408 2411
imp 539 2412
all 2413
all 2414
all 2415
spec 569 383 582
spec 2416 1397 2417
spec 2406 54 2418
spec 2397 383 2419
spec 2389 20 2420
mp 520 2421 588
+ 382 1050
= 2423 382
+ 418 1061
= 2425 418
+ 643 1553
= 2427 643
imp 2426 2428
imp 520 2429
+ 2294 1075
= 2431 8
+ 55 2294
+ 2433 1560
= 2434 445
imp 2432 2435
imp 520 2436
all 2437
+ 2307 1090
= 2439 8
+ 55 2307
+ 2441 1568
= 2442 230
imp 2440 2443
imp 539 2444
all 2445
all 2446
+ 2321 96
= 2448 8
+ 55 2321
+ 2450 553
= 2451 230
imp 2449 2452
imp 539 2453
all 2454
all 2455
all 2456
spec 569 382 582
spec 2457 1050 2458
spec 2447 54 2459
spec 2438 382 2460
spec 2430 96 2461
mp 520 2462 588
+ 381 1
= 2464 381
+ 687 1258
= 2466 687
imp 2465 2467
imp 520 2468
= 2464 8
= 2466 445
imp 2470 2471
imp 520 2472
all 2473
= 2466 230
imp 2470 2475
imp 539 2476
all 2477
all 2478
+ 381 96
= 2480 8
+ 687 553
= 2482 230
imp 2481 2483
imp 539 2484
all 2485
all 2486
all 2487
spec 569 381 582
spec 2488 1 2489
spec 2479 54 2490
spec 2474 381 2491
spec 2469 111 2492
mp 520 2493 588
spec 3 381 255
mp 2465 2494 2495
mp 2424 2463 2496
mp 2383 2422 2497
mp 2342 2381 2498
mp 2286 2340 2499
= 1 2283
= 368 386
+ 377 421
= 297 2503
= 1 0
+ 2503 0
= 375 2506
imp 2505 2507
imp 2504 2508
= 325 8
+ 325 1
= 2511 11
imp 2505 2512
imp 2510 2513
all 2514
= 352 8
+ 352 20
= 2517 11
imp 200 2518
imp 2516 2519
all 2520
all 2521
spec 207 368 255
spec 2522 1 2523
spec 2515 386 2524
spec 2509 2283 2525
= 297 0
+ 54 305
+ 54 296
= 2529 0
+ 55 392
+ 1648 2531
+ 400 392
= 2533 385
+ 416 411
= 2535 421
+ 55 411
+ 1657 2537
= 2538 426
imp 2536 2539
imp 406 2540
+ 439 434
= 2542 8
+ 55 434
+ 1667 2544
= 2545 445
imp 2543 2546
imp 406 2547
all 2548
+ 460 455
= 2550 8
+ 55 455
+ 1678 2552
= 2553 230
imp 2551 2554
imp 450 2555
all 2556
all 2557
spec 2141 392 2142
spec 2558 54 2559
spec 2549 385 2560
spec 2541 0 2561
mp 406 2562 515
+ 399 391
= 2564 384
+ 415 410
= 2566 420
+ 524 523
= 2568 526
imp 2567 2569
imp 406 2570
+ 438 433
= 2572 8
+ 533 532
= 2574 445
imp 2573 2575
imp 406 2576
all 2577
+ 459 454
= 2579 8
+ 543 542
= 2581 230
imp 2580 2582
imp 450 2583
all 2584
all 2585
+ 2176 480
= 2587 230
imp 2175 2588
imp 450 2589
all 2590
all 2591
all 2592
spec 496 399 509
spec 2593 391 2594
spec 2586 54 2595
spec 2578 384 2596
spec 2571 8 2597
mp 406 2598 515
+ 398 390
= 2600 383
+ 414 409
= 2602 419
+ 595 594
= 2604 597
imp 2603 2605
imp 406 2606
+ 437 432
= 2608 8
+ 604 603
= 2610 445
imp 2609 2611
imp 406 2612
all 2613
+ 458 453
= 2615 8
+ 613 612
= 2617 230
imp 2616 2618
imp 450 2619
all 2620
all 2621
+ 2205 480
= 2623 230
imp 1534 2624
imp 450 2625
all 2626
all 2627
all 2628
spec 496 398 509
spec 2629 390 2630
spec 2622 54 2631
spec 2614 383 2632
spec 2607 20 2633
mp 406 2634 515
+ 397 389
= 2636 382
+ 413 408
= 2638 418
+ 641 640
= 2640 643
imp 2639 2641
imp 406 2642
+ 436 431
= 2644 8
+ 650 649
= 2646 445
imp 2645 2647
imp 406 2648
all 2649
+ 457 452
= 2651 8
+ 659 658
= 2653 230
imp 2652 2654
imp 450 2655
all 2656
all 2657
+ 1575 480
= 2659 230
imp 975 2660
imp 450 2661
all 2662
all 2663
all 2664
spec 496 397 509
spec 2665 389 2666
spec 2658 54 2667
spec 2650 382 2668
spec 2643 96 2669
mp 406 2670 515
+ 685 684
= 2672 687
imp 683 2673
imp 406 2674
= 2672 445
imp 691 2676
imp 406 2677
all 2678
= 2672 230
imp 691 2680
imp 450 2681
all 2682
all 2683
spec 1011 54 1012
spec 2684 54 2685
spec 2679 381 2686
spec 2675 111 2687
mp 406 2688 515
mp 683 2689 724
mp 2637 2671 2690
mp 2601 2635 2691
mp 2565 2599 2692
mp 2534 2563 2693
= 305 2531
= 296 0
= 2529 2225
imp 2696 2697
imp 2224 2698
= 324 0
+ 54 324
= 2701 11
imp 2700 2702
imp 2229 2703
all 2704
spec 2235 305 2236
spec 2705 1648 2706
spec 2699 2531 2707
mp 1821 2708 1963
+ 212 390
+ 377 2710
+ 55 2711
+ 2712 1647
+ 2711 1646
= 2714 392
+ 395 409
+ 378 2716
+ 2717 1653
= 2718 411
+ 55 2717
+ 2720 1656
= 2721 2537
imp 2719 2722
imp 520 2723
+ 396 432
+ 379 2725
+ 2726 1663
= 2727 8
+ 55 2726
+ 2729 1666
= 2730 445
imp 2728 2731
imp 520 2732
all 2733
+ 412 453
+ 380 2735
+ 2736 1674
= 2737 8
+ 55 2736
+ 2739 1677
= 2740 230
imp 2738 2741
imp 539 2742
all 2743
all 2744
+ 435 474
+ 407 2746
+ 2747 96
= 2748 8
+ 55 2747
+ 2750 553
= 2751 230
imp 2749 2752
imp 539 2753
all 2754
all 2755
all 2756
spec 569 2711 582
spec 2757 1646 2758
spec 2745 54 2759
spec 2734 392 2760
spec 2724 0 2761
mp 520 2762 588
+ 2710 1645
= 2764 391
+ 2716 1652
= 2766 410
+ 55 2716
+ 2768 1708
= 2769 523
imp 2767 2770
imp 520 2771
+ 2725 1662
= 2773 8
+ 55 2725
+ 2775 1715
= 2776 445
imp 2774 2777
imp 520 2778
all 2779
+ 2735 1673
= 2781 8
+ 55 2735
+ 2783 1723
= 2784 230
imp 2782 2785
imp 539 2786
all 2787
all 2788
+ 2746 96
= 2790 8
+ 55 2746
+ 2792 553
= 2793 230
imp 2791 2794
imp 539 2795
all 2796
all 2797
all 2798
spec 569 2710 582
spec 2799 1645 2800
spec 2789 54 2801
spec 2780 391 2802
spec 2772 8 2803
mp 520 2804 588
+ 390 1397
= 2806 390
+ 409 1405
= 2808 409
+ 51 409
+ 2810 1750
= 2811 594
imp 2809 2812
imp 406 2813
+ 432 1417
= 2815 8
+ 51 432
+ 2817 1757
= 2818 445
imp 2816 2819
imp 406 2820
all 2821
+ 453 1430
= 2823 8
+ 51 453
+ 2825 1765
= 2826 230
imp 2824 2827
imp 450 2828
all 2829
all 2830
+ 51 474
+ 2832 480
= 2833 230
imp 621 2834
imp 450 2835
all 2836
all 2837
all 2838
spec 496 390 509
spec 2839 1397 2840
spec 2831 54 2841
spec 2822 390 2842
spec 2814 20 2843
mp 406 2844 515
+ 389 1050
= 2846 389
+ 408 1061
= 2848 408
+ 640 1553
= 2850 640
imp 2849 2851
imp 520 2852
+ 431 1075
= 2854 8
+ 649 1560
= 2856 445
imp 2855 2857
imp 520 2858
all 2859
+ 452 1090
= 2861 8
+ 658 1568
= 2863 230
imp 2862 2864
imp 539 2865
all 2866
all 2867
spec 675 1050 676
spec 2868 54 2869
spec 2860 389 2870
spec 2853 96 2871
mp 520 2872 588
+ 684 1258
= 2874 684
imp 520 2875
imp 520 2876
= 2874 445
imp 995 2878
imp 520 2879
all 2880
= 2874 230
imp 995 2882
imp 539 2883
all 2884
all 2885
spec 709 1 710
spec 2886 54 2887
spec 2881 54 2888
spec 2877 111 2889
mp 520 2890 588
mp 520 2891 588
mp 2847 2873 2892
mp 2807 2845 2893
mp 2765 2805 2894
mp 2715 2763 2895
= 304 2712
+ 377 2717
= 295 2898
+ 2898 0
= 296 2900
imp 1629 2901
imp 2899 2902
= 323 8
= 111 0
= 324 11
imp 2905 2906
imp 2904 2907
all 2908
= 350 8
+ 350 20
= 2911 11
imp 200 2912
imp 2910 2913
all 2914
all 2915
spec 207 304 255
spec 2916 20 2917
spec 2909 2712 2918
spec 2903 1647 2919
= 295 0
+ 377 766
+ 51 2922
+ 212 760
+ 394 2924
+ 55 2925
+ 2923 2926
+ 2922 2925
= 2928 2711
+ 378 779
+ 395 774
+ 212 2931
+ 2930 2932
= 2933 2717
+ 51 2930
+ 55 2932
+ 2935 2936
= 2937 2720
imp 2934 2938
imp 406 2939
+ 379 794
+ 396 789
+ 395 2942
+ 2941 2943
= 2944 8
+ 51 2941
+ 55 2943
+ 2946 2947
= 2948 445
imp 2945 2949
imp 406 2950
all 2951
+ 380 812
+ 412 807
+ 396 2954
+ 2953 2955
= 2956 8
+ 51 2953
+ 55 2955
+ 2958 2959
= 2960 230
imp 2957 2961
imp 450 2962
all 2963
all 2964
+ 472 1
+ 456 2966
+ 435 2967
+ 407 2968
+ 2969 96
= 2970 8
+ 51 2969
+ 2972 480
= 2973 230
imp 2971 2974
imp 450 2975
all 2976
all 2977
all 2978
spec 496 2922 509
spec 2979 2925 2980
spec 2965 54 2981
spec 2952 2711 2982
spec 2940 0 2983
mp 406 2984 515
+ 766 2924
= 2986 2710
+ 779 2931
= 2988 2716
+ 55 779
+ 51 2931
+ 2990 2991
= 2992 2768
imp 2989 2993
imp 520 2994
+ 794 2942
= 2996 8
+ 55 794
+ 51 2942
+ 2998 2999
= 3000 445
imp 2997 3001
imp 520 3002
all 3003
+ 812 2954
= 3005 8
+ 55 812
+ 51 2954
+ 3007 3008
= 3009 230
imp 3006 3010
imp 539 3011
all 3012
all 3013
+ 2968 96
= 3015 8
+ 55 2968
+ 3017 553
= 3018 230
imp 3016 3019
imp 539 3020
all 3021
all 3022
all 3023
spec 569 766 582
spec 3024 2924 3025
spec 3014 54 3026
spec 3004 2710 3027
spec 2995 8 3028
mp 520 3029 588
+ 765 760
= 3031 390
+ 778 774
= 3033 409
+ 51 774
+ 905 3035
= 3036 2810
imp 3034 3037
imp 773 3038
+ 793 789
= 3040 8
+ 51 789
+ 913 3042
= 3043 801
imp 3041 3044
imp 773 3045
all 3046
+ 811 807
= 3048 8
+ 51 807
+ 922 3050
= 3051 230
imp 3049 3052
imp 806 3053
all 3054
all 3055
+ 2967 96
= 3057 8
+ 51 2967
+ 3059 553
= 3060 230
imp 3058 3061
imp 806 3062
all 3063
all 3064
all 3065
spec 846 765 847
spec 3066 760 3067
spec 3056 1 3068
spec 3047 390 3069
spec 3039 20 3070
mp 773 3071 853
+ 764 397
= 3073 389
+ 777 413
= 3075 408
+ 950 949
= 3077 640
imp 3076 3078
imp 406 3079
+ 792 436
= 3081 8
+ 958 957
= 3083 445
imp 3082 3084
imp 406 3085
all 3086
+ 810 457
= 3088 8
+ 967 966
= 3090 230
imp 3089 3091
imp 450 3092
all 3093
all 3094
+ 2966 96
= 3096 8
+ 51 2966
+ 3098 480
= 3099 230
imp 3097 3100
imp 450 3101
all 3102
all 3103
all 3104
spec 496 764 509
spec 3105 397 3106
spec 3095 54 3107
spec 3087 389 3108
spec 3080 96 3109
mp 406 3110 515
+ 990 685
= 3112 684
imp 406 3113
imp 520 3114
= 3112 445
imp 1263 3116
imp 520 3117
all 3118
= 3112 230
imp 1263 3120
imp 539 3121
all 3122
all 3123
+ 990 553
= 3125 230
imp 1274 3126
imp 539 3127
all 3128
all 3129
all 3130
spec 569 1 582
spec 3131 54 3132
spec 3124 54 3133
spec 3119 54 3134
spec 3115 111 3135
mp 520 3136 588
mp 406 3137 515
mp 3074 3111 3138
mp 3032 3072 3139
mp 2987 3030 3140
mp 2929 2985 3141
= 257 2926
= 303 2923
+ 394 2930
= 293 3145
= 294 0
+ 3145 0
= 295 3148
imp 3147 3149
imp 3146 3150
= 320 8
= 322 0
= 323 11
imp 3153 3154
imp 3152 3155
all 3156
= 347 8
+ 347 20
= 3159 11
imp 200 3160
imp 3158 3161
all 3162
all 3163
spec 207 303 255
spec 3164 257 3165
spec 3157 2923 3166
spec 3151 2926 3167
= 293 0
+ 1400 768
+ 1399 767
= 3171 2922
+ 1407 780
= 3173 2930
+ 1411 784
= 3175 2935
imp 3174 3176
imp 773 3177
+ 1419 795
= 3179 8
+ 1423 799
= 3181 801
imp 3180 3182
imp 773 3183
all 3184
+ 1432 813
= 3186 8
+ 1436 817
= 3188 230
imp 3187 3189
imp 806 3190
all 3191
all 3192
+ 435 1685
+ 407 3194
+ 3195 96
= 3196 8
+ 51 3195
+ 3198 553
= 3199 230
imp 3197 3200
imp 806 3201
all 3202
all 3203
all 3204
spec 846 1399 847
spec 3205 767 3206
spec 3193 1 3207
spec 3185 2922 3208
spec 3178 0 3209
mp 773 3210 853
+ 1398 766
= 3212 766
+ 1406 779
= 3214 779
+ 1467 860
= 3216 2990
imp 3215 3217
imp 520 3218
+ 1418 794
= 3220 8
+ 1475 868
= 3222 445
imp 3221 3223
imp 520 3224
all 3225
+ 1431 812
= 3227 8
+ 1484 877
= 3229 230
imp 3228 3230
imp 539 3231
all 3232
all 3233
+ 3194 96
= 3235 8
+ 55 3194
+ 3237 553
= 3238 230
imp 3236 3239
imp 539 3240
all 3241
all 3242
all 3243
spec 569 1398 582
spec 3244 766 3245
spec 3234 54 3246
spec 3226 766 3247
spec 3219 8 3248
mp 520 3249 588
+ 1397 765
= 3251 765
+ 1405 778
= 3253 778
+ 1511 905
= 3255 905
imp 3254 3256
imp 773 3257
+ 1417 793
= 3259 8
+ 1518 913
= 3261 801
imp 3260 3262
imp 773 3263
all 3264
+ 1430 811
= 3266 8
+ 1526 922
= 3268 230
imp 3267 3269
imp 806 3270
all 3271
all 3272
+ 51 1685
+ 3274 553
= 3275 230
imp 1773 3276
imp 806 3277
all 3278
all 3279
all 3280
spec 846 1397 847
spec 3281 765 3282
spec 3273 1 3283
spec 3265 765 3284
spec 3258 20 3285
mp 773 3286 853
+ 1050 764
= 3288 764
+ 1061 777
= 3290 777
+ 1553 950
= 3292 950
imp 3291 3293
imp 773 3294
+ 1075 792
= 3296 8
+ 1560 958
= 3298 801
imp 3297 3299
imp 773 3300
all 3301
+ 1090 810
= 3303 8
+ 1568 967
= 3305 230
imp 3304 3306
imp 806 3307
all 3308
all 3309
spec 1810 764 1811
spec 3310 1 3311
spec 3302 764 3312
spec 3295 96 3313
mp 773 3314 853
+ 1258 990
= 3316 990
imp 773 3317
imp 406 3318
= 772 8
= 3316 445
imp 3320 3321
imp 406 3322
all 3323
= 3316 230
imp 3320 3325
imp 450 3326
all 3327
all 3328
+ 1258 480
= 3330 230
imp 1274 3331
imp 450 3332
all 3333
all 3334
all 3335
spec 496 1 509
spec 3336 1 3337
spec 3329 54 3338
spec 3324 1 3339
spec 3319 111 3340
mp 406 3341 515
mp 773 3342 853
mp 3289 3315 3343
mp 3252 3287 3344
mp 3213 3250 3345
mp 3172 3211 3346
= 20 1967
+ 1967 0
= 293 3349
imp 1027 3350
imp 3348 3351
= 320 11
imp 1033 3353
imp 199 3354
all 3355
= 117 11
imp 200 3357
imp 1830 3358
all 3359
all 3360
spec 207 8 255
spec 3361 111 3362
spec 3356 1400 3363
spec 3352 768 3364
mp 1620 3365 2016
mp 1023 3366 2092
subst 3169 3170 2923 3347 3367
mp 3144 3168 3368
+ 51 2925
+ 3370 2099
+ 2925 2098
= 3372 2925
+ 2932 2103
= 3374 2932
+ 51 2932
+ 3376 2106
= 3377 2936
imp 3375 3378
imp 406 3379
+ 2943 2111
= 3381 8
+ 51 2943
+ 3383 2114
= 3384 445
imp 3382 3385
imp 406 3386
all 3387
+ 2955 2120
= 3389 8
+ 51 2955
+ 3391 2123
= 3392 230
imp 3390 3393
imp 450 3394
all 3395
all 3396
+ 435 826
+ 412 3398
+ 3399 96
= 3400 8
+ 51 3399
+ 3402 480
= 3403 230
imp 3401 3404
imp 450 3405
all 3406
all 3407
all 3408
spec 496 2925 509
spec 3409 2098 3410
spec 3397 54 3411
spec 3388 2925 3412
spec 3380 0 3413
mp 406 3414 515
+ 2924 1398
= 3416 2924
+ 2931 1406
= 3418 2931
+ 2991 2152
= 3420 2991
imp 3419 3421
imp 773 3422
+ 2942 1418
= 3424 8
+ 2999 2159
= 3426 801
imp 3425 3427
imp 773 3428
all 3429
+ 2954 1431
= 3431 8
+ 3008 2167
= 3433 230
imp 3432 3434
imp 806 3435
all 3436
all 3437
+ 3398 96
= 3439 8
+ 51 3398
+ 3441 553
= 3442 230
imp 3440 3443
imp 806 3444
all 3445
all 3446
all 3447
spec 846 2924 847
spec 3448 1398 3449
spec 3438 1 3450
spec 3430 2924 3451
spec 3423 8 3452
mp 773 3453 853
+ 760 1397
= 3455 760
+ 774 1405
= 3457 774
+ 3035 1511
= 3459 3035
imp 3458 3460
imp 773 3461
+ 789 1417
= 3463 8
+ 3042 1518
= 3465 801
imp 3464 3466
imp 773 3467
all 3468
+ 807 1430
= 3470 8
+ 3050 1526
= 3472 230
imp 3471 3473
imp 806 3474
all 3475
all 3476
+ 51 826
+ 3478 553
= 3479 230
imp 930 3480
imp 806 3481
all 3482
all 3483
all 3484
spec 846 760 847
spec 3485 1397 3486
spec 3477 1 3487
spec 3469 760 3488
spec 3462 20 3489
mp 773 3490 853
+ 949 1553
= 3492 949
imp 1552 3493
imp 520 3494
+ 957 1560
= 3496 445
imp 1559 3497
imp 520 3498
all 3499
+ 966 1568
= 3501 230
imp 1567 3502
imp 539 3503
all 3504
all 3505
spec 983 1050 984
spec 3506 54 3507
spec 3500 397 3508
spec 3495 96 3509
mp 520 3510 588
mp 1550 3511 1615
mp 3456 3491 3512
mp 3417 3454 3513
mp 3373 3415 3514
= 256 3370
+ 394 2932
= 273 3517
+ 3517 0
= 294 3519
imp 88 3520
imp 3518 3521
= 348 8
+ 348 20
= 3524 11
imp 200 3525
imp 3523 3526
all 3527
all 3528
spec 207 256 255
spec 3529 0 3530
spec 1638 3370 3531
spec 3522 2099 3532
= 273 0
+ 1054 1648
+ 1053 400
= 3536 2925
+ 1064 416
= 3538 2932
+ 1069 1657
= 3540 3376
imp 3539 3541
imp 773 3542
+ 1078 439
= 3544 8
+ 1083 1667
= 3546 801
imp 3545 3547
imp 773 3548
all 3549
+ 1093 460
= 3551 8
+ 1098 1678
= 3553 230
imp 3552 3554
imp 806 3555
all 3556
all 3557
spec 1119 400 1120
spec 3558 1 3559
spec 3550 2925 3560
spec 3543 0 3561
mp 773 3562 853
+ 1052 399
= 3564 2924
+ 1063 415
= 3566 2931
+ 1130 524
= 3568 2991
imp 3567 3569
imp 773 3570
+ 1077 438
= 3572 8
+ 1138 533
= 3574 801
imp 3573 3575
imp 773 3576
all 3577
+ 1092 459
= 3579 8
+ 1147 543
= 3581 230
imp 3580 3582
imp 806 3583
all 3584
all 3585
+ 1157 553
= 3587 230
imp 1156 3588
imp 806 3589
all 3590
all 3591
all 3592
spec 846 1052 847
spec 3593 399 3594
spec 3586 1 3595
spec 3578 2924 3596
spec 3571 8 3597
mp 773 3598 853
+ 1175 595
= 3600 3035
imp 1174 3601
imp 773 3602
+ 1183 604
= 3604 801
imp 1182 3605
imp 773 3606
all 3607
+ 1192 613
= 3609 230
imp 1191 3610
imp 806 3611
all 3612
all 3613
+ 1202 553
= 3615 230
imp 1201 3616
imp 806 3617
all 3618
all 3619
all 3620
spec 846 1051 847
spec 3621 398 3622
spec 3614 1 3623
spec 3608 760 3624
spec 3603 20 3625
mp 773 3626 853
mp 1172 3627 1289
mp 3565 3599 3628
mp 3537 3563 3629
= 273 1298
imp 1825 3631
imp 1296 3632
= 321 11
imp 1825 3634
imp 1302 3635
all 3636
spec 1314 54 1315
spec 3637 1054 3638
spec 3633 1648 3639
mp 1294 3640 1393
mp 1821 3641 1963
subst 3534 3535 3370 3630 3642
mp 3516 3533 3643
mp 2222 3644 2273
subst 3147 3371 2926 3515 3645
mp 3143 3369 3646
subst 2921 2927 2712 3142 3647
mp 2897 2920 3648
mp 1822 3649 1908
subst 2696 2713 2531 2896 3650
mp 2695 2709 3651
subst 2530 2532 386 2694 3652
spec 210 305 255
subst 2527 2528 386 3653 3654
mp 2502 2526 3655
= 1 2098
= 1 1911
imp 2505 3658
spec 216 1 1914
spec 3659 2098 3660
= 1 1398
= 1 213
imp 2505 3663
spec 1923 1 1924
spec 3664 1398 3665
= 1 1397
= 1 1920
imp 2505 3668
spec 1933 1 1934
spec 3669 1397 3670
= 1 1050
= 1 1930
imp 2505 3673
spec 1943 1 1944
spec 3674 1050 3675
= 1 1
= 1 1940
imp 2505 3678
spec 1953 1 1954
spec 3679 1 3680
refl 1
law 3682
mp 3677 3681 3683
mp 3672 3676 3684
mp 3667 3671 3685
mp 3662 3666 3686
mp 3657 3661 3687
mp 2501 3656 3688
subst 376 2284 386 2500 3689
subst 376 386 367 2282 3690
mp 373 374 3691
intro 3692
mp 319 371 3693
+ 309 0
= 3695 295
imp 3696 83
all 3697
imp 3698 83
+ 329 0
= 3700 323
imp 3701 83
all 3702
imp 3703 83
+ 323 8
= 335 3705
imp 3706 83
all 3707
imp 3708 83
imp 166 3709
imp 3704 3710
+ 747 0
= 3712 350
imp 3713 83
all 3714
imp 3715 83
+ 749 0
+ 350 8
= 3717 3718
imp 3719 83
all 3720
imp 3721 83
imp 92 3722
imp 3716 3723
all 3724
+ 348 220
+ 346 3726
+ 3727 471
+ 3728 0
= 3729 96
imp 3730 83
all 3731
imp 3732 83
+ 3728 20
+ 3734 0
= 3735 119
imp 3736 83
all 3737
imp 3738 83
imp 92 3739
imp 3733 3740
all 3741
all 3742
spec 128 366 255
spec 3743 304 3744
spec 3725 147 3745
spec 3711 20 3746
= 266 294
imp 3748 83
all 3749
imp 3750 83
+ 308 0
= 3752 293
imp 3753 83
all 3754
imp 3755 83
+ 328 0
= 3757 320
imp 3758 83
all 3759
imp 3760 83
+ 219 0
= 3762 8
imp 3763 83
all 3764
imp 3765 83
+ 320 8
= 3700 3767
imp 3768 83
all 3769
imp 3770 83
imp 3766 3771
imp 3761 3772
+ 746 0
= 3774 347
imp 3775 83
all 3776
imp 3777 83
+ 1039 0
+ 347 8
= 3779 3780
imp 3781 83
all 3782
imp 3783 83
imp 92 3784
imp 3778 3785
all 3786
+ 3727 0
= 3788 96
imp 3789 83
all 3790
imp 3791 83
+ 3727 20
+ 3793 0
= 3794 119
imp 3795 83
all 3796
imp 3797 83
imp 92 3798
imp 3792 3799
all 3800
all 3801
spec 128 365 255
spec 3802 303 3803
spec 3787 111 3804
spec 3773 257 3805
+ 307 0
= 3807 220
imp 3808 83
all 3809
imp 3810 83
= 266 96
imp 3812 83
all 3813
imp 3814 83
+ 327 0
= 3816 8
imp 3817 83
all 3818
imp 3819 83
= 3757 119
imp 3821 83
all 3822
imp 3823 83
imp 3820 3824
imp 3815 3825
= 3762 111
imp 3827 83
all 3828
imp 3829 83
+ 1309 0
+ 111 8
= 3831 3832
imp 3833 83
all 3834
imp 3835 83
imp 92 3836
imp 3830 3837
all 3838
+ 346 0
= 3840 96
imp 3841 83
all 3842
imp 3843 83
+ 346 20
+ 3845 0
= 3846 119
imp 3847 83
all 3848
imp 3849 83
imp 92 3850
imp 3844 3851
all 3852
all 3853
spec 128 96 255
spec 3854 8 3855
spec 3839 263 3856
spec 3826 111 3857
mp 252 3858 255
imp 1297 3820
spec 94 263 255
spec 3860 111 3861
mp 264 3862 255
mp 3811 3859 3863
mp 3756 3806 3864
= 111 257
imp 1027 3766
spec 94 111 255
spec 3867 257 3868
= 0 294
refl 257
law 3871
subst 3870 257 111 255 3872
mp 3866 3869 3873
mp 3751 3865 3874
mp 3699 3747 3875
mp 289 3876 255
mp 315 3694 3877
mp 302 306 3878
intro 3879
mp 290 292 3880
intro 3881
s 220
+ 3883 0
= 3884 273
imp 3885 83
all 3886
imp 3887 83
imp 3888 83
s 219
+ 3890 0
= 3891 8
imp 3892 83
all 3893
imp 3894 83
imp 3895 83
= 11 219
imp 3897 83
all 3898
imp 3899 83
imp 3896 3900
spec 197 111 255
spec 3901 256 3902
+ 220 273
s 3904
+ 3905 0
= 3906 3904
imp 3907 83
all 3908
imp 3909 83
+ 111 256
spec 143 3911 255
s 111
+ 3913 3883
+ 3914 0
= 3915 3904
imp 3916 83
all 3917
imp 3918 83
= 3906 3914
imp 3920 83
all 3921
imp 3922 83
+ 219 321
s 3924
+ 3925 0
+ 3883 3890
= 3926 3927
imp 3928 83
all 3929
imp 3930 83
+ 3927 0
= 3932 8
imp 3933 83
all 3934
imp 3935 83
= 3926 8
imp 3937 83
all 3938
imp 3939 83
imp 3936 3940
imp 3931 3941
+ 346 348
s 3943
+ 3944 0
= 3945 20
imp 3946 83
all 3947
imp 3948 83
= 3945 8
imp 3950 83
all 3951
imp 3952 83
imp 92 3953
imp 3949 3954
all 3955
s 96
+ 3957 3913
s 3911
spec 109 3959 255
spec 3956 3958 3960
spec 3942 3911 3961
+ 3959 1
= 3963 3958
spec 3921 1 255
+ 3905 1
= 3966 0
+ 212 383
+ 394 3968
+ 51 3969
= 0 3914
= 3914 0
+ 395 389
+ 212 3973
+ 394 3974
+ 51 3975
+ 3370 3976
+ 2925 3975
= 3978 3969
+ 396 408
+ 395 3980
+ 212 3981
+ 2932 3982
+ 395 419
+ 212 3984
= 3983 3985
+ 51 3982
+ 3376 3987
+ 51 3985
= 3988 3989
imp 3986 3990
imp 773 3991
+ 412 431
+ 396 3993
+ 395 3994
+ 2943 3995
= 3996 8
+ 51 3995
+ 3383 3998
= 3999 801
imp 3997 4000
imp 773 4001
all 4002
+ 435 452
+ 412 4004
+ 396 4005
+ 2955 4006
= 4007 8
+ 51 4006
+ 3391 4009
= 4010 230
imp 4008 4011
imp 806 4012
all 4013
all 4014
+ 3402 553
= 4016 230
imp 3401 4017
imp 806 4018
all 4019
all 4020
all 4021
spec 846 2925 847
spec 4022 3975 4023
spec 4015 1 4024
spec 4003 3969 4025
spec 3992 0 4026
mp 773 4027 853
+ 2924 3974
= 4029 3968
+ 2931 3981
= 4031 3984
+ 51 3981
+ 2991 4033
+ 51 3984
= 4034 4035
imp 4032 4036
imp 773 4037
+ 2942 3994
= 4039 8
+ 51 3994
+ 2999 4041
= 4042 801
imp 4040 4043
imp 773 4044
all 4045
+ 2954 4005
= 4047 8
+ 51 4005
+ 3008 4049
= 4050 230
imp 4048 4051
imp 806 4052
all 4053
all 4054
spec 3448 3974 3449
spec 4055 1 4056
spec 4046 3968 4057
spec 4038 8 4058
mp 773 4059 853
+ 760 3973
= 4061 383
+ 774 3980
= 4063 419
+ 51 3980
+ 3035 4065
+ 51 419
= 4066 4067
imp 4064 4068
imp 773 4069
+ 789 3993
= 4071 8
+ 51 3993
+ 3042 4073
= 4074 801
imp 4072 4075
imp 773 4076
all 4077
+ 807 4004
= 4079 8
+ 51 4004
+ 3050 4081
= 4082 230
imp 4080 4083
imp 806 4084
all 4085
all 4086
spec 3485 3973 3486
spec 4087 1 4088
spec 4078 383 4089
spec 4070 20 4090
mp 773 4091 853
+ 51 408
+ 949 4093
= 4094 643
imp 2639 4095
imp 520 4096
+ 51 431
+ 957 4098
= 4099 445
imp 2645 4100
imp 520 4101
all 4102
+ 51 452
+ 966 4104
= 4105 230
imp 2652 4106
imp 539 4107
all 4108
all 4109
spec 983 389 984
spec 4110 54 4111
spec 4103 382 4112
spec 4097 96 4113
mp 520 4114 588
mp 2637 4115 2690
mp 4062 4092 4116
mp 4030 4060 4117
mp 3979 4028 4118
= 3913 3976
= 3957 3370
= 3913 3517
= 3883 0
= 3914 3519
imp 4123 4124
imp 4122 4125
= 3883 8
= 3890 0
= 3927 11
imp 4128 4129
imp 4127 4130
all 4131
= 3890 8
+ 3890 20
= 4134 11
imp 200 4135
imp 4133 4136
all 4137
all 4138
spec 207 3957 255
spec 4139 3913 4140
spec 4132 3370 4141
spec 4126 3976 4142
= 3913 0
+ 54 111
= 4145 0
+ 1648 1054
+ 400 1053
= 4148 2925
+ 416 1064
= 4150 2932
+ 1657 1069
= 4152 3376
imp 4151 4153
imp 773 4154
+ 439 1078
= 4156 8
+ 1667 1083
= 4158 801
imp 4157 4159
imp 773 4160
all 4161
+ 460 1093
= 4163 8
+ 1678 1098
= 4165 230
imp 4164 4166
imp 806 4167
all 4168
all 4169
+ 2134 553
= 4171 230
imp 2133 4172
imp 806 4173
all 4174
all 4175
all 4176
spec 846 400 847
spec 4177 1053 4178
spec 4170 1 4179
spec 4162 2925 4180
spec 4155 0 4181
mp 773 4182 853
+ 399 1052
= 4184 2924
+ 415 1063
= 4186 2931
+ 524 1130
= 4188 2991
imp 4187 4189
imp 773 4190
+ 438 1077
= 4192 8
+ 533 1138
= 4194 801
imp 4193 4195
imp 773 4196
all 4197
+ 459 1092
= 4199 8
+ 543 1147
= 4201 230
imp 4200 4202
imp 806 4203
all 4204
all 4205
spec 2183 1052 2184
spec 4206 1 4207
spec 4198 2924 4208
spec 4191 8 4209
mp 773 4210 853
+ 398 1051
= 4212 760
+ 414 1062
= 4214 774
+ 595 1175
= 4216 3035
imp 4215 4217
imp 773 4218
+ 437 1076
= 4220 8
+ 604 1183
= 4222 801
imp 4221 4223
imp 773 4224
all 4225
+ 458 1091
= 4227 8
+ 613 1192
= 4229 230
imp 4228 4230
imp 806 4231
all 4232
all 4233
spec 2212 1051 2213
spec 4234 1 4235
spec 4226 760 4236
spec 4219 20 4237
mp 773 4238 853
+ 641 1220
= 4240 949
imp 1552 4241
imp 406 4242
+ 650 1227
= 4244 445
imp 1559 4245
imp 406 4246
all 4247
+ 659 1235
= 4249 230
imp 1567 4250
imp 450 4251
all 4252
all 4253
spec 2665 1050 2666
spec 4254 54 4255
spec 4248 397 4256
spec 4243 96 4257
mp 406 4258 515
mp 1550 4259 1615
mp 4213 4239 4260
mp 4185 4211 4261
mp 4149 4183 4262
= 4145 2225
imp 2905 4264
imp 2224 4265
= 570 11
imp 1027 4267
imp 2229 4268
all 4269
spec 2235 96 2236
spec 4270 1648 4271
spec 4266 1054 4272
mp 1821 4273 1963
mp 1294 4274 1393
subst 4146 4147 3370 4263 4275
spec 210 96 255
subst 4144 701 3370 4276 4277
mp 4121 4143 4278
= 570 0
+ 1648 768
+ 400 767
= 4282 3975
+ 416 780
= 4284 3982
+ 1657 784
= 4286 3987
imp 4285 4287
imp 773 4288
+ 439 795
= 4290 8
+ 1667 799
= 4292 801
imp 4291 4293
imp 773 4294
all 4295
+ 460 813
= 4297 8
+ 1678 817
= 4299 230
imp 4298 4300
imp 806 4301
all 4302
all 4303
spec 4177 767 4178
spec 4304 1 4305
spec 4296 3975 4306
spec 4289 0 4307
mp 773 4308 853
+ 399 766
= 4310 3974
+ 415 779
= 4312 3981
+ 524 860
= 4314 4033
imp 4313 4315
imp 773 4316
+ 438 794
= 4318 8
+ 533 868
= 4320 801
imp 4319 4321
imp 773 4322
all 4323
+ 459 812
= 4325 8
+ 543 877
= 4327 230
imp 4326 4328
imp 806 4329
all 4330
all 4331
spec 2183 766 2184
spec 4332 1 4333
spec 4324 3974 4334
spec 4317 8 4335
mp 773 4336 853
+ 398 765
= 4338 3973
+ 414 778
= 4340 3980
+ 595 905
= 4342 4065
imp 4341 4343
imp 773 4344
+ 437 793
= 4346 8
+ 604 913
= 4348 801
imp 4347 4349
imp 773 4350
all 4351
+ 458 811
= 4353 8
+ 613 922
= 4355 230
imp 4354 4356
imp 806 4357
all 4358
all 4359
spec 2212 765 2213
spec 4360 1 4361
spec 4352 3973 4362
spec 4345 20 4363
mp 773 4364 853
+ 641 950
= 4366 4093
imp 948 4367
imp 773 4368
+ 650 958
= 4370 801
imp 956 4371
imp 773 4372
all 4373
+ 659 967
= 4375 230
imp 965 4376
imp 806 4377
all 4378
all 4379
spec 1582 764 1583
spec 4380 1 4381
spec 4374 389 4382
spec 4369 96 4383
mp 773 4384 853
mp 946 4385 1018
mp 4339 4365 4386
mp 4311 4337 4387
mp 4283 4309 4388
= 570 2225
imp 1027 4390
imp 2224 4391
+ 54 219
= 4393 11
imp 1033 4394
imp 2229 4395
all 4396
spec 2235 111 2236
spec 4397 1648 4398
spec 4392 768 4399
mp 1821 4400 1963
mp 1023 4401 2092
subst 4280 4281 3976 4389 4402
spec 210 111 255
subst 4123 4145 3976 4403 4404
mp 4120 4279 4405
subst 3972 3977 3970 4119 4406
refl 3958
law 4408
subst 3971 3958 3970 4407 4409
+ 3970 2283
+ 3969 2098
= 4412 3969
+ 3985 2103
= 4414 3985
+ 3989 2289
= 4416 3989
imp 4415 4417
imp 773 4418
+ 396 2295
+ 395 4420
+ 4421 2111
= 4422 8
+ 51 4421
+ 4424 2301
= 4425 801
imp 4423 4426
imp 773 4427
all 4428
+ 412 2308
+ 396 4430
+ 4431 2120
= 4432 8
+ 51 4431
+ 4434 2314
= 4435 230
imp 4433 4436
imp 806 4437
all 4438
all 4439
+ 435 2322
+ 412 4441
+ 4442 96
= 4443 8
+ 51 4442
+ 4445 553
= 4446 230
imp 4444 4447
imp 806 4448
all 4449
all 4450
all 4451
spec 846 3969 847
spec 4452 2098 4453
spec 4440 1 4454
spec 4429 3969 4455
spec 4419 0 4456
mp 773 4457 853
+ 3968 1398
= 4459 3968
+ 3984 1406
= 4461 3984
+ 4035 2152
= 4463 4035
imp 4462 4464
imp 773 4465
+ 4420 1418
= 4467 8
+ 51 4420
+ 4469 2159
= 4470 801
imp 4468 4471
imp 773 4472
all 4473
+ 4430 1431
= 4475 8
+ 51 4430
+ 4477 2167
= 4478 230
imp 4476 4479
imp 806 4480
all 4481
all 4482
+ 4441 96
= 4484 8
+ 51 4441
+ 4486 553
= 4487 230
imp 4485 4488
imp 806 4489
all 4490
all 4491
all 4492
spec 846 3968 847
spec 4493 1398 4494
spec 4483 1 4495
spec 4474 3968 4496
spec 4466 8 4497
mp 773 4498 853
+ 4067 1511
= 4500 4067
imp 2385 4501
imp 773 4502
+ 51 2295
+ 4504 1518
= 4505 801
imp 2391 4506
imp 773 4507
all 4508
+ 51 2308
+ 4510 1526
= 4511 230
imp 2399 4512
imp 806 4513
all 4514
all 4515
+ 51 2322
+ 4517 553
= 4518 230
imp 2408 4519
imp 806 4520
all 4521
all 4522
all 4523
spec 846 383 847
spec 4524 1397 4525
spec 4516 1 4526
spec 4509 383 4527
spec 4503 20 4528
mp 773 4529 853
mp 2383 4530 2497
mp 4460 4499 4531
mp 4413 4458 4532
= 3959 3970
+ 394 3985
= 3905 4535
+ 4535 0
= 3966 4537
imp 2505 4538
imp 4536 4539
= 3925 8
+ 3925 1
= 4542 11
imp 2505 4543
imp 4541 4544
all 4545
= 3944 8
+ 3944 20
= 4548 11
imp 200 4549
imp 4547 4550
all 4551
all 4552
spec 207 3959 255
spec 4553 1 4554
spec 4546 3970 4555
spec 4540 2283 4556
= 3905 0
+ 54 3911
+ 54 3904
= 4560 0
+ 394 2710
+ 51 4562
+ 1648 4563
+ 400 4562
= 4565 3969
+ 212 2716
+ 416 4567
= 4568 3985
+ 51 4567
+ 1657 4570
= 4571 3989
imp 4569 4572
imp 773 4573
+ 395 2725
+ 439 4575
= 4576 8
+ 51 4575
+ 1667 4578
= 4579 801
imp 4577 4580
imp 773 4581
all 4582
+ 396 2735
+ 460 4584
= 4585 8
+ 51 4584
+ 1678 4587
= 4588 230
imp 4586 4589
imp 806 4590
all 4591
all 4592
spec 4177 4562 4178
spec 4593 1 4594
spec 4583 3969 4595
spec 4574 0 4596
mp 773 4597 853
+ 399 2710
= 4599 3968
+ 415 2716
= 4601 3984
+ 51 2716
+ 524 4603
= 4604 4035
imp 4602 4605
imp 773 4606
+ 438 2725
= 4608 8
+ 51 2725
+ 533 4610
= 4611 801
imp 4609 4612
imp 773 4613
all 4614
+ 459 2735
= 4616 8
+ 51 2735
+ 543 4618
= 4619 230
imp 4617 4620
imp 806 4621
all 4622
all 4623
spec 2183 2710 2184
spec 4624 1 4625
spec 4615 3968 4626
spec 4607 8 4627
mp 773 4628 853
+ 595 2810
= 4630 4067
imp 2603 4631
imp 773 4632
+ 604 2817
= 4634 801
imp 2609 4635
imp 773 4636
all 4637
+ 613 2825
= 4639 230
imp 2616 4640
imp 806 4641
all 4642
all 4643
spec 2212 390 2213
spec 4644 1 4645
spec 4638 383 4646
spec 4633 20 4647
mp 773 4648 853
mp 2601 4649 2691
mp 4600 4629 4650
mp 4566 4598 4651
= 3911 4563
= 3904 0
= 4560 2225
imp 4654 4655
imp 2224 4656
= 3924 0
+ 54 3924
= 4659 11
imp 4658 4660
imp 2229 4661
all 4662
spec 2235 3911 2236
spec 4663 1648 4664
spec 4657 4563 4665
mp 1821 4666 1963
+ 768 3370
+ 767 2925
= 4669 4562
+ 780 2932
= 4671 4567
+ 784 3376
= 4673 4570
imp 4672 4674
imp 773 4675
+ 795 2943
= 4677 8
+ 799 3383
= 4679 801
imp 4678 4680
imp 773 4681
all 4682
+ 813 2955
= 4684 8
+ 817 3391
= 4686 230
imp 4685 4687
imp 806 4688
all 4689
all 4690
+ 412 2968
+ 4692 96
= 4693 8
+ 51 4692
+ 4695 553
= 4696 230
imp 4694 4697
imp 806 4698
all 4699
all 4700
all 4701
spec 846 767 847
spec 4702 2925 4703
spec 4691 1 4704
spec 4683 4562 4705
spec 4676 0 4706
mp 773 4707 853
+ 860 2991
= 4709 4603
imp 2989 4710
imp 773 4711
+ 868 2999
= 4713 801
imp 2997 4714
imp 773 4715
all 4716
+ 877 3008
= 4718 230
imp 3006 4719
imp 806 4720
all 4721
all 4722
+ 51 2968
+ 4724 553
= 4725 230
imp 3016 4726
imp 806 4727
all 4728
all 4729
all 4730
spec 846 766 847
spec 4731 2924 4732
spec 4723 1 4733
spec 4717 2710 4734
spec 4712 8 4735
mp 773 4736 853
mp 2987 4737 3140
mp 4670 4708 4738
= 220 2022
+ 2022 0
= 3904 4741
imp 3534 4742
imp 4740 4743
= 321 0
= 3924 11
imp 4745 4746
imp 1308 4747
all 4748
= 346 8
= 3845 11
imp 200 4751
imp 4750 4752
all 4753
all 4754
spec 207 111 255
spec 4755 256 4756
spec 4749 768 4757
spec 4744 3370 4758
mp 1023 4759 2092
mp 3516 4760 3643
subst 4654 4668 4563 4739 4761
mp 4653 4667 4762
subst 4561 4564 3970 4652 4763
spec 210 3911 255
subst 4558 4559 3970 4764 4765
mp 4534 4557 4766
mp 2501 4767 3688
subst 3967 4411 3970 4533 4768
subst 3967 3970 3958 4410 4769
mp 3964 3965 4770
intro 4771
mp 3923 3962 4772
+ 3913 0
= 4774 220
imp 4775 83
all 4776
imp 4777 83
= 3884 219
imp 4779 83
all 4780
imp 4781 83
+ 219 8
= 3932 4783
imp 4784 83
all 4785
imp 4786 83
imp 3895 4787
imp 4782 4788
= 3891 346
imp 4790 83
all 4791
imp 4792 83
+ 4134 0
+ 346 8
= 4794 4795
imp 4796 83
all 4797
imp 4798 83
imp 92 4799
imp 4793 4800
all 4801
s 346
+ 4803 0
= 4804 96
imp 4805 83
all 4806
imp 4807 83
+ 4803 20
+ 4809 0
= 4810 119
imp 4811 83
all 4812
imp 4813 83
imp 92 4814
imp 4808 4815
all 4816
all 4817
spec 128 3957 255
spec 4818 111 4819
spec 4802 3913 4820
spec 4789 256 4821
mp 4778 4822 255
mp 3888 4823 255
mp 3919 4773 4824
mp 3910 3912 4825
intro 4826
mp 3889 3903 4827
mp 278 255 4828
mp 279 3882 4829
intro 4830
= 3884 256
imp 4832 83
all 4833
imp 4834 83
imp 4835 83
spec 3901 262 3902
+ 220 256
s 4838
+ 4839 0
= 4840 4838
imp 4841 83
all 4842
imp 4843 83
+ 111 262
spec 143 4845 255
+ 3957 3883
+ 4847 0
= 4848 4838
imp 4849 83
all 4850
imp 4851 83
= 4840 4847
imp 4853 83
all 4854
imp 4855 83
+ 219 273
s 4857
+ 4858 0
+ 3913 3890
= 4859 4860
imp 4861 83
all 4862
imp 4863 83
+ 4860 0
= 4865 8
imp 4866 83
all 4867
imp 4868 83
= 4859 8
imp 4870 83
all 4871
imp 4872 83
imp 4869 4873
imp 4864 4874
+ 346 321
s 4876
+ 4877 0
= 4878 20
imp 4879 83
all 4880
imp 4881 83
= 4878 8
imp 4883 83
all 4884
imp 4885 83
imp 92 4886
imp 4882 4887
all 4888
+ 130 3913
s 4845
spec 109 4891 255
spec 4889 4890 4892
spec 4875 4845 4893
+ 4891 1
= 4895 4890
spec 4854 1 255
+ 4839 1
= 4898 0
+ 395 382
+ 378 4900
+ 394 4901
+ 51 4902
= 0 4847
= 4847 0
+ 1396 3976
+ 1395 3975
= 4907 4902
+ 1404 3982
+ 396 418
+ 379 4910
+ 212 4911
= 4909 4912
+ 1410 3987
+ 51 4912
= 4914 4915
imp 4913 4916
imp 773 4917
+ 1416 3995
= 4919 8
+ 1422 3998
= 4921 801
imp 4920 4922
imp 773 4923
all 4924
+ 1429 4006
= 4926 8
+ 1435 4009
= 4928 230
imp 4927 4929
imp 806 4930
all 4931
all 4932
spec 1455 3975 1456
spec 4933 1 4934
spec 4925 4902 4935
spec 4918 0 4936
mp 773 4937 853
+ 1055 3974
= 4939 4901
+ 1065 3981
= 4941 4911
+ 1466 4033
+ 51 4911
= 4943 4944
imp 4942 4945
imp 773 4946
+ 1079 3994
= 4948 8
+ 1474 4041
= 4950 801
imp 4949 4951
imp 773 4952
all 4953
+ 1094 4005
= 4955 8
+ 1483 4049
= 4957 230
imp 4956 4958
imp 806 4959
all 4960
all 4961
+ 1493 553
= 4963 230
imp 1492 4964
imp 806 4965
all 4966
all 4967
all 4968
spec 846 1055 847
spec 4969 3974 4970
spec 4962 1 4971
spec 4954 4901 4972
spec 4947 8 4973
mp 773 4974 853
+ 398 3973
= 4976 4900
+ 414 3980
= 4978 4910
+ 1176 4065
+ 55 4910
= 4980 4981
imp 4979 4982
imp 520 4983
+ 437 3993
= 4985 8
+ 1184 4073
= 4987 445
imp 4986 4988
imp 520 4989
all 4990
+ 458 4004
= 4992 8
+ 1193 4081
= 4994 230
imp 4993 4995
imp 539 4996
all 4997
all 4998
spec 1542 3973 1543
spec 4999 54 5000
spec 4991 4900 5001
spec 4984 20 5002
mp 520 5003 588
+ 641 4093
+ 51 418
= 5005 5006
imp 2639 5007
imp 773 5008
+ 650 4098
= 5010 801
imp 2645 5011
imp 773 5012
all 5013
+ 659 4104
= 5015 230
imp 2652 5016
imp 806 5017
all 5018
all 5019
spec 1582 389 1583
spec 5020 1 5021
spec 5014 382 5022
spec 5009 96 5023
mp 773 5024 853
mp 2637 5025 2690
mp 4977 5004 5026
mp 4940 4975 5027
mp 4908 4938 5028
= 130 1396
= 3957 1622
= 4847 1624
imp 4123 5032
imp 5031 5033
= 3913 8
= 4860 11
imp 4128 5036
imp 5035 5037
all 5038
+ 3883 20
= 5040 11
imp 200 5041
imp 4127 5042
all 5043
all 5044
spec 207 130 255
spec 5045 3913 5046
spec 5039 1396 5047
spec 5034 3976 5048
= 3957 0
= 701 0
+ 1648 1647
+ 400 1646
= 5053 1395
+ 416 1653
= 5055 1404
+ 1657 1656
= 5057 1410
imp 5056 5058
imp 773 5059
+ 439 1663
= 5061 8
+ 1667 1666
= 5063 801
imp 5062 5064
imp 773 5065
all 5066
+ 460 1674
= 5068 8
+ 1678 1677
= 5070 230
imp 5069 5071
imp 806 5072
all 5073
all 5074
spec 4177 1646 4178
spec 5075 1 5076
spec 5067 1395 5077
spec 5060 0 5078
mp 773 5079 853
+ 399 1645
= 5081 1055
+ 415 1652
= 5083 1065
+ 524 1708
= 5085 1466
imp 5084 5086
imp 773 5087
+ 438 1662
= 5089 8
+ 533 1715
= 5091 801
imp 5090 5092
imp 773 5093
all 5094
+ 459 1673
= 5096 8
+ 543 1723
= 5098 230
imp 5097 5099
imp 806 5100
all 5101
all 5102
spec 2183 1645 2184
spec 5103 1 5104
spec 5095 1055 5105
spec 5088 8 5106
mp 773 5107 853
+ 595 1750
= 5109 1176
imp 1510 5110
imp 406 5111
+ 604 1757
= 5113 445
imp 1517 5114
imp 406 5115
all 5116
+ 613 1765
= 5118 230
imp 1525 5119
imp 450 5120
all 5121
all 5122
spec 2629 1397 2630
spec 5123 54 5124
spec 5117 398 5125
spec 5112 20 5126
mp 406 5127 515
mp 1508 5128 1616
mp 5082 5108 5129
mp 5054 5080 5130
= 701 2225
imp 1629 5132
imp 2224 5133
= 4145 11
imp 2905 5135
imp 2229 5136
all 5137
spec 2235 20 2236
spec 5138 1648 5139
spec 5134 1647 5140
mp 1821 5141 1963
mp 1822 5142 1908
subst 5051 5052 1396 5131 5143
spec 210 20 255
subst 5050 2230 1396 5144 5145
mp 5030 5049 5146
mp 4120 5147 4405
subst 4905 4906 4903 5029 5148
refl 4890
law 5150
subst 4904 4890 4903 5149 5151
+ 4903 2283
+ 4902 2098
= 5154 4902
+ 4912 2103
= 5156 4912
+ 4915 2289
= 5158 4915
imp 5157 5159
imp 773 5160
+ 412 2294
+ 380 5162
+ 395 5163
+ 5164 2111
= 5165 8
+ 51 5164
+ 5167 2301
= 5168 801
imp 5166 5169
imp 773 5170
all 5171
+ 435 2307
+ 407 5173
+ 396 5174
+ 5175 2120
= 5176 8
+ 51 5175
+ 5178 2314
= 5179 230
imp 5177 5180
imp 806 5181
all 5182
all 5183
+ 456 2321
+ 430 5185
+ 412 5186
+ 5187 96
= 5188 8
+ 51 5187
+ 5190 553
= 5191 230
imp 5189 5192
imp 806 5193
all 5194
all 5195
all 5196
spec 846 4902 847
spec 5197 2098 5198
spec 5184 1 5199
spec 5172 4902 5200
spec 5161 0 5201
mp 773 5202 853
+ 4901 1398
= 5204 4901
+ 4911 1406
= 5206 4911
+ 4944 2152
= 5208 4944
imp 5207 5209
imp 773 5210
+ 5163 1418
= 5212 8
+ 51 5163
+ 5214 2159
= 5215 801
imp 5213 5216
imp 773 5217
all 5218
+ 5174 1431
= 5220 8
+ 51 5174
+ 5222 2167
= 5223 230
imp 5221 5224
imp 806 5225
all 5226
all 5227
+ 5186 96
= 5229 8
+ 51 5186
+ 5231 553
= 5232 230
imp 5230 5233
imp 806 5234
all 5235
all 5236
all 5237
spec 846 4901 847
spec 5238 1398 5239
spec 5228 1 5240
spec 5219 4901 5241
spec 5211 8 5242
mp 773 5243 853
+ 4900 1397
= 5245 4900
+ 4910 1405
= 5247 4910
+ 4981 1511
= 5249 4981
imp 5248 5250
imp 520 5251
+ 5162 1417
= 5253 8
+ 55 5162
+ 5255 1518
= 5256 445
imp 5254 5257
imp 520 5258
all 5259
+ 5173 1430
= 5261 8
+ 55 5173
+ 5263 1526
= 5264 230
imp 5262 5265
imp 539 5266
all 5267
all 5268
+ 5185 96
= 5270 8
+ 55 5185
+ 5272 553
= 5273 230
imp 5271 5274
imp 539 5275
all 5276
all 5277
all 5278
spec 569 4900 582
spec 5279 1397 5280
spec 5269 54 5281
spec 5260 4900 5282
spec 5252 20 5283
mp 520 5284 588
+ 5006 1553
= 5286 5006
imp 2426 5287
imp 773 5288
+ 51 2294
+ 5290 1560
= 5291 801
imp 2432 5292
imp 773 5293
all 5294
+ 51 2307
+ 5296 1568
= 5297 230
imp 2440 5298
imp 806 5299
all 5300
all 5301
+ 51 2321
+ 5303 553
= 5304 230
imp 2449 5305
imp 806 5306
all 5307
all 5308
all 5309
spec 846 382 847
spec 5310 1050 5311
spec 5302 1 5312
spec 5295 382 5313
spec 5289 96 5314
mp 773 5315 853
mp 2424 5316 2496
mp 5246 5285 5317
mp 5205 5244 5318
mp 5155 5203 5319
= 4891 4903
+ 394 4912
= 4839 5322
+ 5322 0
= 4898 5324
imp 2505 5325
imp 5323 5326
= 4858 8
+ 4858 1
= 5329 11
imp 2505 5330
imp 5328 5331
all 5332
= 4877 8
+ 4877 20
= 5335 11
imp 200 5336
imp 5334 5337
all 5338
all 5339
spec 207 4891 255
spec 5340 1 5341
spec 5333 4903 5342
spec 5327 2283 5343
= 4839 0
+ 54 4845
+ 54 4838
= 5347 0
+ 378 3973
+ 394 5349
+ 51 5350
+ 1648 5351
+ 400 5350
= 5353 4902
+ 379 3980
+ 212 5355
+ 416 5356
= 5357 4912
+ 51 5356
+ 1657 5359
= 5360 4915
imp 5358 5361
imp 773 5362
+ 380 3993
+ 395 5364
+ 439 5365
= 5366 8
+ 51 5365
+ 1667 5368
= 5369 801
imp 5367 5370
imp 773 5371
all 5372
+ 407 4004
+ 396 5374
+ 460 5375
= 5376 8
+ 51 5375
+ 1678 5378
= 5379 230
imp 5377 5380
imp 806 5381
all 5382
all 5383
spec 4177 5350 4178
spec 5384 1 5385
spec 5373 4902 5386
spec 5363 0 5387
mp 773 5388 853
+ 399 5349
= 5390 4901
+ 415 5355
= 5392 4911
+ 51 5355
+ 524 5394
= 5395 4944
imp 5393 5396
imp 773 5397
+ 438 5364
= 5399 8
+ 51 5364
+ 533 5401
= 5402 801
imp 5400 5403
imp 773 5404
all 5405
+ 459 5374
= 5407 8
+ 51 5374
+ 543 5409
= 5410 230
imp 5408 5411
imp 806 5412
all 5413
all 5414
spec 2183 5349 2184
spec 5415 1 5416
spec 5406 4901 5417
spec 5398 8 5418
mp 773 5419 853
+ 55 3980
+ 595 5421
= 5422 4981
imp 4979 5423
imp 406 5424
+ 55 3993
+ 604 5426
= 5427 445
imp 4986 5428
imp 406 5429
all 5430
+ 55 4004
+ 613 5432
= 5433 230
imp 4993 5434
imp 450 5435
all 5436
all 5437
spec 2629 3973 2630
spec 5438 54 5439
spec 5431 4900 5440
spec 5425 20 5441
mp 406 5442 515
mp 4977 5443 5026
mp 5391 5420 5444
mp 5354 5389 5445
= 4845 5351
= 4838 0
= 5347 2225
imp 5448 5449
imp 2224 5450
= 4857 0
+ 54 4857
= 5453 11
imp 5452 5454
imp 2229 5455
all 5456
spec 2235 4845 2236
spec 5457 1648 5458
spec 5451 5351 5459
mp 1821 5460 1963
+ 768 1396
+ 767 1395
= 5463 5350
+ 780 1404
= 5465 5356
+ 784 1410
= 5467 5359
imp 5466 5468
imp 773 5469
+ 795 1416
= 5471 8
+ 799 1422
= 5473 801
imp 5472 5474
imp 773 5475
all 5476
+ 813 1429
= 5478 8
+ 817 1435
= 5480 230
imp 5479 5481
imp 806 5482
all 5483
all 5484
spec 4702 1395 4703
spec 5485 1 5486
spec 5477 5350 5487
spec 5470 0 5488
mp 773 5489 853
+ 766 1055
= 5491 5349
+ 779 1065
= 5493 5355
+ 860 1466
= 5495 5394
imp 5494 5496
imp 773 5497
+ 794 1079
= 5499 8
+ 868 1474
= 5501 801
imp 5500 5502
imp 773 5503
all 5504
+ 812 1094
= 5506 8
+ 877 1483
= 5508 230
imp 5507 5509
imp 806 5510
all 5511
all 5512
spec 4731 1055 4732
spec 5513 1 5514
spec 5505 5349 5515
spec 5498 8 5516
mp 773 5517 853
+ 765 398
= 5519 3973
+ 778 414
= 5521 3980
+ 905 1176
= 5523 5421
imp 5522 5524
imp 406 5525
+ 793 437
= 5527 8
+ 913 1184
= 5529 445
imp 5528 5530
imp 406 5531
all 5532
+ 811 458
= 5534 8
+ 922 1193
= 5536 230
imp 5535 5537
imp 450 5538
all 5539
all 5540
+ 3059 480
= 5542 230
imp 3058 5543
imp 450 5544
all 5545
all 5546
all 5547
spec 496 765 509
spec 5548 398 5549
spec 5541 54 5550
spec 5533 3973 5551
spec 5526 20 5552
mp 406 5553 515
+ 950 641
= 5555 4093
imp 3076 5556
imp 773 5557
+ 958 650
= 5559 801
imp 3082 5560
imp 773 5561
all 5562
+ 967 659
= 5564 230
imp 3089 5565
imp 806 5566
all 5567
all 5568
+ 3098 553
= 5570 230
imp 3097 5571
imp 806 5572
all 5573
all 5574
all 5575
spec 846 764 847
spec 5576 397 5577
spec 5569 1 5578
spec 5563 389 5579
spec 5558 96 5580
mp 773 5581 853
mp 3074 5582 3138
mp 5520 5554 5583
mp 5492 5518 5584
mp 5464 5490 5585
= 4838 4741
imp 1644 5587
imp 4740 5588
= 4857 11
imp 3534 5590
imp 1308 5591
all 5592
spec 4755 262 4756
spec 5593 768 5594
spec 5589 1396 5595
mp 1023 5596 2092
mp 1621 5597 1965
subst 5448 5462 5351 5586 5598
mp 5447 5461 5599
subst 5348 5352 4903 5446 5600
spec 210 4845 255
subst 5345 5346 4903 5601 5602
mp 5321 5344 5603
mp 2501 5604 3688
subst 4899 5153 4903 5320 5605
subst 4899 4903 4890 5152 5606
mp 4896 4897 5607
intro 5608
mp 4856 4894 5609
+ 3957 0
= 5611 220
imp 5612 83
all 5613
imp 5614 83
= 4774 219
imp 5616 83
all 5617
imp 5618 83
= 4865 4783
imp 5620 83
all 5621
imp 5622 83
imp 3895 5623
imp 5619 5624
= 3884 346
imp 5626 83
all 5627
imp 5628 83
+ 5040 0
= 5630 4795
imp 5631 83
all 5632
imp 5633 83
imp 92 5634
imp 5629 5635
all 5636
= 3891 96
imp 5638 83
all 5639
imp 5640 83
= 4794 119
imp 5642 83
all 5643
imp 5644 83
imp 92 5645
imp 5641 5646
all 5647
all 5648
spec 128 130 255
spec 5649 111 5650
spec 5637 3913 5651
spec 5625 262 5652
mp 5615 5653 255
mp 4835 5654 255
mp 4852 5610 5655
mp 4844 4846 5656
intro 5657
mp 4836 4837 5658
mp 261 255 5659
mp 264 4831 5660
intro 5661
imp 285 83
imp 280 5663
mp 285 255 255
intro 5665
intro 5666
mp 5664 255 5667
intro 5668
dne 5669
mp 285 5662 5670
intro 5671
mp 280 255 255
intro 5673
intro 5674
mp 5664 255 5675
intro 5676
dne 5677
mp 280 5672 5678
intro 5679
imp 272 83
imp 265 5681
mp 272 255 255
intro 5683
intro 5684
mp 5682 255 5685
intro 5686
dne 5687
mp 272 5680 5688
intro 5689
mp 265 255 255
intro 5691
intro 5692
mp 5682 255 5693
intro 5694
dne 5695
mp 265 5690 5696
intro 5697
mp 254 255 5698
= 131 111
imp 5700 83
all 5701
imp 5702 83
imp 5703 83
= 5611 8
imp 5705 83
all 5706
imp 5707 83
imp 5708 83
imp 5709 183
spec 197 8 255
spec 5710 96 5711
+ 8 307
+ 5713 220
+ 5714 111
s 5715
+ 5716 0
= 5717 5715
imp 5718 83
all 5719
imp 5720 83
+ 0 263
+ 5722 111
+ 5723 96
spec 143 5724 255
+ 96 220
+ 5726 294
+ 5727 130
+ 5728 0
= 5729 5715
imp 5730 83
all 5731
imp 5732 83
= 5717 5728
imp 5734 83
all 5735
imp 5736 83
+ 20 327
+ 5738 219
+ 5739 220
s 5740
+ 5741 0
+ 111 219
+ 5743 322
+ 5744 3957
= 5742 5745
imp 5746 83
all 5747
imp 5748 83
+ 5745 0
= 5750 8
imp 5751 83
all 5752
imp 5753 83
= 5742 8
imp 5755 83
all 5756
imp 5757 83
imp 5754 5758
imp 5749 5759
+ 96 745
+ 5761 346
+ 5762 219
s 5763
+ 5764 0
= 5765 20
imp 5766 83
all 5767
imp 5768 83
= 5765 8
imp 5770 83
all 5771
imp 5772 83
imp 92 5773
imp 5769 5774
all 5775
+ 20 111
+ 5777 257
+ 5778 9
s 5724
spec 109 5780 255
spec 5776 5779 5781
spec 5760 5724 5782
+ 5780 1
= 5784 5779
spec 5735 1 255
+ 5716 1
= 5787 0
= 0 5728
= 5728 0
+ 394 391
+ 55 5791
+ 377 399
+ 51 5793
+ 5792 5794
+ 5791 5793
= 5796 385
+ 212 410
+ 378 415
+ 5798 5799
= 5800 421
+ 55 5798
+ 51 5799
+ 5802 5803
= 5804 426
imp 5801 5805
imp 520 5806
+ 395 433
+ 379 438
+ 5808 5809
= 5810 8
+ 55 5808
+ 51 5809
+ 5812 5813
= 5814 445
imp 5811 5815
imp 520 5816
all 5817
+ 396 454
+ 380 459
+ 5819 5820
= 5821 8
+ 55 5819
+ 51 5820
+ 5823 5824
= 5825 230
imp 5822 5826
imp 539 5827
all 5828
all 5829
+ 412 475
+ 5831 96
= 5832 8
+ 55 5831
+ 5834 553
= 5835 230
imp 5833 5836
imp 539 5837
all 5838
all 5839
all 5840
spec 569 5791 582
spec 5841 5793 5842
spec 5830 54 5843
spec 5818 385 5844
spec 5807 0 5845
mp 520 5846 588
+ 51 410
+ 55 415
+ 5848 5849
= 5850 526
imp 522 5851
imp 406 5852
+ 51 433
+ 55 438
+ 5854 5855
= 5856 445
imp 531 5857
imp 406 5858
all 5859
+ 51 454
+ 55 459
+ 5861 5862
= 5863 230
imp 541 5864
imp 450 5865
all 5866
all 5867
+ 51 475
+ 5869 480
= 5870 230
imp 551 5871
imp 450 5872
all 5873
all 5874
all 5875
spec 496 391 509
spec 5876 399 5877
spec 5868 54 5878
spec 5860 384 5879
spec 5853 8 5880
mp 406 5881 515
mp 518 5882 727
mp 5797 5847 5883
= 9 5794
= 5778 5792
+ 377 5798
= 5727 5887
+ 5887 0
= 5728 5889
imp 740 5890
imp 5888 5891
= 5744 8
= 5745 11
imp 5050 5894
imp 5893 5895
all 5896
+ 220 346
+ 5898 349
= 5899 8
+ 5899 20
= 5901 11
imp 200 5902
imp 5900 5903
all 5904
all 5905
spec 207 5778 255
spec 5906 9 5907
spec 5897 5792 5908
spec 5892 5794 5909
= 5727 0
+ 378 765
+ 394 5912
+ 51 5913
+ 5914 2926
+ 5913 2925
= 5916 5791
+ 379 778
+ 212 5918
+ 5919 2932
= 5920 5798
+ 51 5919
+ 5922 2936
= 5923 5802
imp 5921 5924
imp 406 5925
+ 380 793
+ 395 5927
+ 5928 2943
= 5929 8
+ 51 5928
+ 5931 2947
= 5932 445
imp 5930 5933
imp 406 5934
all 5935
+ 407 811
+ 396 5937
+ 5938 2955
= 5939 8
+ 51 5938
+ 5941 2959
= 5942 230
imp 5940 5943
imp 450 5944
all 5945
all 5946
+ 430 2967
+ 412 5948
+ 5949 96
= 5950 8
+ 51 5949
+ 5952 480
= 5953 230
imp 5951 5954
imp 450 5955
all 5956
all 5957
all 5958
spec 496 5913 509
spec 5959 2925 5960
spec 5947 54 5961
spec 5936 5791 5962
spec 5926 0 5963
mp 406 5964 515
+ 5912 2924
= 5966 391
+ 5918 2931
= 5968 410
+ 51 5918
+ 5970 2991
= 5971 5848
imp 5969 5972
imp 773 5973
+ 5927 2942
= 5975 8
+ 51 5927
+ 5977 2999
= 5978 801
imp 5976 5979
imp 773 5980
all 5981
+ 5937 2954
= 5983 8
+ 51 5937
+ 5985 3008
= 5986 230
imp 5984 5987
imp 806 5988
all 5989
all 5990
+ 5948 96
= 5992 8
+ 51 5948
+ 5994 553
= 5995 230
imp 5993 5996
imp 806 5997
all 5998
all 5999
all 6000
spec 846 5912 847
spec 6001 2924 6002
spec 5991 1 6003
spec 5982 391 6004
spec 5974 8 6005
mp 773 6006 853
+ 55 778
+ 6008 3035
= 6009 594
imp 3034 6010
imp 520 6011
+ 55 793
+ 6013 3042
= 6014 445
imp 3041 6015
imp 520 6016
all 6017
+ 55 811
+ 6019 3050
= 6020 230
imp 3049 6021
imp 539 6022
all 6023
all 6024
+ 55 2967
+ 6026 553
= 6027 230
imp 3058 6028
imp 539 6029
all 6030
all 6031
all 6032
spec 569 765 582
spec 6033 760 6034
spec 6025 54 6035
spec 6018 390 6036
spec 6012 20 6037
mp 520 6038 588
mp 3032 6039 3139
mp 5967 6007 6040
mp 5917 5965 6041
= 5777 5914
+ 394 5919
= 5726 6044
+ 6044 0
= 5727 6046
imp 3147 6047
imp 6045 6048
= 5743 8
= 5744 11
imp 3153 6051
imp 6050 6052
all 6053
= 5898 8
+ 5898 20
= 6056 11
imp 200 6057
imp 6055 6058
all 6059
all 6060
spec 207 5777 255
spec 6061 257 6062
spec 6054 5914 6063
spec 6049 2926 6064
= 5726 0
+ 1647 768
+ 1646 767
= 6068 5913
+ 1653 780
= 6070 5919
+ 1656 784
= 6072 5922
imp 6071 6073
imp 773 6074
+ 1663 795
= 6076 8
+ 1666 799
= 6078 801
imp 6077 6079
imp 773 6080
all 6081
+ 1674 813
= 6083 8
+ 1677 817
= 6085 230
imp 6084 6086
imp 806 6087
all 6088
all 6089
spec 1697 767 1698
spec 6090 1 6091
spec 6082 5913 6092
spec 6075 0 6093
mp 773 6094 853
+ 1645 766
= 6096 5912
+ 1652 779
= 6098 5918
+ 1708 860
= 6100 5970
imp 6099 6101
imp 773 6102
+ 1662 794
= 6104 8
+ 1715 868
= 6106 801
imp 6105 6107
imp 773 6108
all 6109
+ 1673 812
= 6111 8
+ 1723 877
= 6113 230
imp 6112 6114
imp 806 6115
all 6116
all 6117
spec 1739 766 1740
spec 6118 1 6119
spec 6110 5912 6120
spec 6103 8 6121
mp 773 6122 853
+ 1750 905
= 6124 6008
imp 3254 6125
imp 520 6126
+ 1757 913
= 6128 445
imp 3260 6129
imp 520 6130
all 6131
+ 1765 922
= 6133 230
imp 3267 6134
imp 539 6135
all 6136
all 6137
spec 1781 765 1782
spec 6138 54 6139
spec 6132 765 6140
spec 6127 20 6141
mp 520 6142 588
mp 3252 6143 3344
mp 6097 6123 6144
mp 6069 6095 6145
= 5726 1826
imp 1027 6147
imp 1824 6148
= 5743 11
imp 1033 6150
imp 1830 6151
all 6152
spec 1840 111 1841
spec 6153 1647 6154
spec 6149 768 6155
mp 1822 6156 1908
mp 1023 6157 2092
subst 6066 6067 5914 6146 6158
mp 6043 6065 6159
mp 3143 6160 3646
subst 5911 5915 5792 6042 6161
mp 5886 5910 6162
= 2230 0
+ 1648 1400
+ 400 1399
= 6166 5793
+ 416 1407
= 6168 5799
+ 1657 1411
= 6170 5803
imp 6169 6171
imp 773 6172
+ 439 1419
= 6174 8
+ 1667 1423
= 6176 801
imp 6175 6177
imp 773 6178
all 6179
+ 460 1432
= 6181 8
+ 1678 1436
= 6183 230
imp 6182 6184
imp 806 6185
all 6186
all 6187
spec 4177 1399 4178
spec 6188 1 6189
spec 6180 5793 6190
spec 6173 0 6191
mp 773 6192 853
+ 524 1467
= 6194 5849
imp 2151 6195
imp 406 6196
+ 533 1475
= 6198 445
imp 2158 6199
imp 406 6200
all 6201
+ 543 1484
= 6203 230
imp 2166 6204
imp 450 6205
all 6206
all 6207
spec 2593 1398 2594
spec 6208 54 6209
spec 6202 399 6210
spec 6197 8 6211
mp 406 6212 515
mp 2149 6213 2219
mp 6167 6193 6214
= 2230 2225
imp 200 6216
imp 2224 6217
= 701 11
imp 1629 6219
imp 2229 6220
all 6221
spec 2235 8 2236
spec 6222 1648 6223
spec 6218 1400 6224
mp 1821 6225 1963
mp 1620 6226 2016
subst 6164 6165 5794 6215 6227
spec 210 8 255
subst 740 2096 5794 6228 6229
mp 5885 6163 6230
subst 5790 5795 386 5884 6231
refl 5779
law 6233
subst 5789 5779 386 6232 6234
= 5780 386
= 5716 2503
= 5787 2506
imp 2505 6238
imp 6237 6239
= 5741 8
+ 5741 1
= 6242 11
imp 2505 6243
imp 6241 6244
all 6245
= 5764 8
+ 5764 20
= 6248 11
imp 200 6249
imp 6247 6250
all 6251
all 6252
spec 207 5780 255
spec 6253 1 6254
spec 6246 386 6255
spec 6240 2283 6256
= 5716 0
+ 54 5724
+ 54 5715
= 6260 0
= 5724 2531
= 5715 0
= 6260 2225
imp 6263 6264
imp 2224 6265
= 5740 0
+ 54 5740
= 6268 11
imp 6267 6269
imp 2229 6270
all 6271
spec 2235 5724 2236
spec 6272 1648 6273
spec 6266 2531 6274
mp 1821 6275 1963
+ 377 5349
+ 55 6277
+ 6278 1054
+ 6277 1053
= 6280 392
+ 378 5355
+ 6282 1064
= 6283 411
+ 55 6282
+ 6285 1069
= 6286 2537
imp 6284 6287
imp 520 6288
+ 379 5364
+ 6290 1078
= 6291 8
+ 55 6290
+ 6293 1083
= 6294 445
imp 6292 6295
imp 520 6296
all 6297
+ 380 5374
+ 6299 1093
= 6300 8
+ 55 6299
+ 6302 1098
= 6303 230
imp 6301 6304
imp 539 6305
all 6306
all 6307
+ 456 473
+ 430 6309
+ 407 6310
+ 6311 96
= 6312 8
+ 55 6311
+ 6314 553
= 6315 230
imp 6313 6316
imp 539 6317
all 6318
all 6319
all 6320
spec 569 6277 582
spec 6321 1053 6322
spec 6308 54 6323
spec 6298 392 6324
spec 6289 0 6325
mp 520 6326 588
+ 5349 1052
= 6328 391
+ 5355 1063
= 6330 410
+ 55 5355
+ 6332 1130
= 6333 523
imp 6331 6334
imp 520 6335
+ 5364 1077
= 6337 8
+ 55 5364
+ 6339 1138
= 6340 445
imp 6338 6341
imp 520 6342
all 6343
+ 5374 1092
= 6345 8
+ 55 5374
+ 6347 1147
= 6348 230
imp 6346 6349
imp 539 6350
all 6351
all 6352
+ 6310 96
= 6354 8
+ 55 6310
+ 6356 553
= 6357 230
imp 6355 6358
imp 539 6359
all 6360
all 6361
all 6362
spec 569 5349 582
spec 6363 1052 6364
spec 6353 54 6365
spec 6344 391 6366
spec 6336 8 6367
mp 520 6368 588
+ 3973 1051
= 6370 390
+ 3980 1062
= 6372 409
+ 5421 1175
= 6374 594
imp 6373 6375
imp 520 6376
+ 3993 1076
= 6378 8
+ 5426 1183
= 6380 445
imp 6379 6381
imp 520 6382
all 6383
+ 4004 1091
= 6385 8
+ 5432 1192
= 6387 230
imp 6386 6388
imp 539 6389
all 6390
all 6391
+ 6309 96
= 6393 8
+ 55 6309
+ 6395 553
= 6396 230
imp 6394 6397
imp 539 6398
all 6399
all 6400
all 6401
spec 569 3973 582
spec 6402 1051 6403
spec 6392 54 6404
spec 6384 390 6405
spec 6377 20 6406
mp 520 6407 588
+ 4093 1220
= 6409 640
imp 2849 6410
imp 406 6411
+ 4098 1227
= 6413 445
imp 2855 6414
imp 406 6415
all 6416
+ 4104 1235
= 6418 230
imp 2862 6419
imp 450 6420
all 6421
all 6422
+ 51 473
+ 6424 480
= 6425 230
imp 667 6426
imp 450 6427
all 6428
all 6429
all 6430
spec 496 389 509
spec 6431 1050 6432
spec 6423 54 6433
spec 6417 389 6434
spec 6412 96 6435
mp 406 6436 515
mp 2847 6437 2892
mp 6371 6408 6438
mp 6329 6369 6439
mp 6281 6327 6440
= 5723 6278
+ 377 6282
= 5714 6443
+ 6443 0
= 5715 6445
imp 2905 6446
imp 6444 6447
= 5739 8
= 5740 11
imp 1027 6450
imp 6449 6451
all 6452
= 5762 8
+ 5762 20
= 6455 11
imp 200 6456
imp 6454 6457
all 6458
all 6459
spec 207 5723 255
spec 6460 96 6461
spec 6453 6278 6462
spec 6448 1054 6463
= 5714 0
+ 55 1056
+ 6466 768
+ 1056 767
= 6468 6277
+ 1066 780
= 6470 6282
+ 55 1066
+ 6472 784
= 6473 6285
imp 6471 6474
imp 520 6475
+ 1080 795
= 6477 8
+ 55 1080
+ 6479 799
= 6480 445
imp 6478 6481
imp 520 6482
all 6483
+ 1095 813
= 6485 8
+ 55 1095
+ 6487 817
= 6488 230
imp 6486 6489
imp 539 6490
all 6491
all 6492
+ 407 1444
+ 6494 96
= 6495 8
+ 55 6494
+ 6497 553
= 6498 230
imp 6496 6499
imp 539 6500
all 6501
all 6502
all 6503
spec 569 1056 582
spec 6504 767 6505
spec 6493 54 6506
spec 6484 6277 6507
spec 6476 0 6508
mp 520 6509 588
+ 1055 766
= 6511 5349
+ 1065 779
= 6513 5355
+ 1131 860
= 6515 6332
imp 6514 6516
imp 520 6517
+ 1079 794
= 6519 8
+ 1139 868
= 6521 445
imp 6520 6522
imp 520 6523
all 6524
+ 1094 812
= 6526 8
+ 1148 877
= 6528 230
imp 6527 6529
imp 539 6530
all 6531
all 6532
+ 55 1444
+ 6534 553
= 6535 230
imp 1492 6536
imp 539 6537
all 6538
all 6539
all 6540
spec 569 1055 582
spec 6541 766 6542
spec 6533 54 6543
spec 6525 5349 6544
spec 6518 8 6545
mp 520 6546 588
+ 1176 905
= 6548 5421
imp 4341 6549
imp 520 6550
+ 1184 913
= 6552 445
imp 4347 6553
imp 520 6554
all 6555
+ 1193 922
= 6557 230
imp 4354 6558
imp 539 6559
all 6560
all 6561
spec 1542 765 1543
spec 6562 54 6563
spec 6556 3973 6564
spec 6551 20 6565
mp 520 6566 588
mp 4339 6567 4386
mp 6512 6547 6568
mp 6469 6510 6569
= 5722 6466
+ 377 1066
= 5713 6572
+ 6572 0
= 5714 6574
imp 1027 6575
imp 6573 6576
= 5738 8
= 5739 11
imp 1033 6579
imp 6578 6580
all 6581
= 5761 8
+ 5761 20
= 6584 11
imp 200 6585
imp 6583 6586
all 6587
all 6588
spec 207 5722 255
spec 6589 111 6590
spec 6582 6466 6591
spec 6577 768 6592
= 5713 0
+ 2099 1057
+ 2098 1056
= 6596 1056
+ 2103 1066
= 6598 1066
+ 2106 1070
= 6600 6472
imp 6599 6601
imp 520 6602
+ 2111 1080
= 6604 8
+ 2114 1084
= 6606 445
imp 6605 6607
imp 520 6608
all 6609
+ 2120 1095
= 6611 8
+ 2123 1099
= 6613 230
imp 6612 6614
imp 539 6615
all 6616
all 6617
+ 412 3194
+ 6619 96
= 6620 8
+ 55 6619
+ 6622 553
= 6623 230
imp 6621 6624
imp 539 6625
all 6626
all 6627
all 6628
spec 569 2098 582
spec 6629 1056 6630
spec 6618 54 6631
spec 6610 1056 6632
spec 6603 0 6633
mp 520 6634 588
+ 1398 1055
= 6636 1055
+ 1406 1065
= 6638 1065
+ 2152 1131
= 6640 1131
imp 6639 6641
imp 406 6642
+ 1418 1079
= 6644 8
+ 2159 1139
= 6646 445
imp 6645 6647
imp 406 6648
all 6649
+ 1431 1094
= 6651 8
+ 2167 1148
= 6653 230
imp 6652 6654
imp 450 6655
all 6656
all 6657
+ 51 3194
+ 6659 480
= 6660 230
imp 3236 6661
imp 450 6662
all 6663
all 6664
all 6665
spec 496 1398 509
spec 6666 1055 6667
spec 6658 54 6668
spec 6650 1055 6669
spec 6643 8 6670
mp 406 6671 515
+ 1511 1176
= 6673 1176
imp 1749 6674
imp 406 6675
+ 1518 1184
= 6677 445
imp 1756 6678
imp 406 6679
all 6680
+ 1526 1193
= 6682 230
imp 1764 6683
imp 450 6684
all 6685
all 6686
+ 3274 480
= 6688 230
imp 1773 6689
imp 450 6690
all 6691
all 6692
all 6693
spec 496 1397 509
spec 6694 398 6695
spec 6687 54 6696
spec 6681 398 6697
spec 6676 20 6698
mp 406 6699 515
mp 1747 6700 1817
mp 6637 6672 6701
mp 6597 6635 6702
= 8 2241
+ 2241 0
= 5713 6705
imp 1297 6706
imp 6704 6707
= 5738 11
imp 1303 6709
imp 40 6710
all 6711
spec 207 0 255
spec 206 263 6713
spec 6712 2099 6714
spec 6708 1057 6715
mp 2222 6716 2273
mp 1293 6717 2018
subst 6594 6595 6466 6703 6718
mp 6571 6593 6719
mp 1023 6720 2092
subst 6465 6467 6278 6570 6721
mp 6442 6464 6722
mp 1294 6723 1393
subst 6263 6279 2531 6441 6724
mp 6262 6276 6725
subst 6261 2532 386 2694 6726
spec 210 5724 255
subst 6258 6259 386 6727 6728
mp 6236 6257 6729
mp 2501 6730 3688
subst 5788 2284 386 2500 6731
subst 5788 386 5779 6235 6732
mp 5785 5786 6733
intro 6734
mp 5737 5783 6735
+ 5727 0
= 6737 5714
imp 6738 83
all 6739
imp 6740 83
+ 5744 0
= 6742 5739
imp 6743 83
all 6744
imp 6745 83
+ 5739 8
= 5750 6747
imp 6748 83
all 6749
imp 6750 83
imp 5708 6751
imp 6746 6752
+ 5899 0
= 6754 5762
imp 6755 83
all 6756
imp 6757 83
+ 5901 0
+ 5762 8
= 6759 6760
imp 6761 83
all 6762
imp 6763 83
imp 92 6764
imp 6758 6765
all 6766
+ 219 471
+ 346 54
+ 6769 111
+ 6768 6770
+ 6771 0
= 6772 96
imp 6773 83
all 6774
imp 6775 83
+ 6771 20
+ 6777 0
= 6778 119
imp 6779 83
all 6780
imp 6781 83
imp 92 6782
imp 6776 6783
all 6784
all 6785
spec 128 5778 255
spec 6786 5723 6787
spec 6767 9 6788
spec 6753 96 6789
+ 294 0
= 6791 220
imp 6792 83
all 6793
imp 6794 83
+ 5726 0
= 6796 5713
imp 6797 83
all 6798
imp 6799 83
+ 5743 0
= 6801 5738
imp 6802 83
all 6803
imp 6804 83
+ 322 0
= 6806 8
imp 6807 83
all 6808
imp 6809 83
+ 5738 8
= 6742 6811
imp 6812 83
all 6813
imp 6814 83
imp 6810 6815
imp 6805 6816
+ 5898 0
= 6818 5761
imp 6819 83
all 6820
imp 6821 83
+ 6056 0
+ 5761 8
= 6823 6824
imp 6825 83
all 6826
imp 6827 83
imp 92 6828
imp 6822 6829
all 6830
+ 6768 0
= 6832 96
imp 6833 83
all 6834
imp 6835 83
+ 6768 20
+ 6837 0
= 6838 119
imp 6839 83
all 6840
imp 6841 83
imp 92 6842
imp 6836 6843
all 6844
all 6845
spec 128 5777 255
spec 6846 5722 6847
spec 6831 257 6848
spec 6817 111 6849
= 266 307
imp 6851 83
all 6852
imp 6853 83
= 6801 21
imp 6855 83
all 6856
imp 6857 83
imp 3766 6858
imp 252 6859
+ 1835 0
= 6861 119
imp 6862 83
all 6863
imp 6864 83
imp 92 6865
imp 3815 6866
all 6867
= 3762 96
imp 6869 83
all 6870
imp 6871 83
= 3831 119
imp 6873 83
all 6874
imp 6875 83
imp 92 6876
imp 6872 6877
all 6878
all 6879
spec 128 20 255
spec 6880 0 6881
spec 6868 111 6882
spec 6860 263 6883
mp 105 6884 255
= 111 263
spec 3867 263 3868
= 0 307
refl 263
law 6889
subst 6888 263 111 255 6890
mp 6886 6887 6891
mp 6854 6885 6892
mp 6800 6850 6893
imp 3147 6810
spec 94 257 255
spec 6895 111 6896
mp 279 6897 255
mp 6795 6894 6898
mp 6741 6790 6899
mp 5703 6900 255
mp 5733 6736 6901
mp 5721 5725 6902
intro 6903
mp 5704 5712 6904
intro 6905
mp 279 6906 4829
intro 6907
mp 264 6908 5660
intro 6909
mp 285 6910 5670
intro 6911
mp 280 6912 5678
intro 6913
mp 272 6914 5688
intro 6915
mp 265 6916 5696
intro 6917
mp 253 5699 6918
intro 6919
intro 6920
imp 5664 83
+ 321 0
= 6923 219
imp 6924 83
all 6925
imp 6926 83
imp 6927 275
= 3762 321
imp 6929 83
all 6930
imp 6931 83
imp 6932 145
imp 6933 83
imp 6928 6934
imp 6935 83
imp 6936 3900
= 28 346
imp 6938 83
all 6939
imp 6940 83
imp 6941 3897
= 3840 20
imp 6943 83
all 6944
imp 6945 83
imp 6946 145
imp 6947 83
imp 6942 6948
imp 6949 83
= 11 346
imp 6951 83
all 6952
imp 6953 83
imp 6950 6954
all 6955
spec 186 111 255
spec 6956 256 6957
spec 6937 0 6958
mp 6922 6959 255
mp 248 6921 6960
intro 6961
imp 5682 83
= 274 219
imp 6964 83
all 6965
imp 6966 83
imp 6967 258
= 3762 273
imp 6969 83
all 6970
imp 6971 83
imp 6972 145
imp 6973 83
imp 6968 6974
imp 6975 83
imp 6976 3900
spec 6956 262 6957
spec 6977 8 6978
mp 6963 6979 255
mp 244 6962 6980
intro 6981
intro 6982
intro 6983
intro 6984
gen 6985
gen 6986
gen 6987
gen 6988
gen 6989
intro 6990
* 346 8
+ 6992 220
* 219 8
+ 6994 111
+ 6993 6995
= 6996 0
* 221 0
+ 6998 223
+ 346 219
* 7000 8
+ 220 111
+ 7001 7002
= 7003 0
+ 70 223
* 96 8
+ 7006 7002
+ 7006 0
= 7007 7008
refl 7005
law 7010
subst 7009 223 8 255 7011
+ 64 7002
= 7003 7013
refl 6999
law 7015
subst 7014 221 20 255 7016
subst 7004 7005 230 7012 7017
* 0 220
* 0 219
+ 96 111
+ 7020 7021
+ 7019 7022
= 0 7003
+ 7019 7020
+ 7025 7021
* 8 219
* 8 346
+ 7027 7028
+ 7029 0
+ 7028 0
+ 7027 7031
= 7030 7032
* 20 346
+ 7034 8
+ 7035 0
+ 7034 11
= 7036 7037
all 7038
spec 26 7019 255
spec 7039 7020 7040
spec 7033 7021 7041
+ 7025 223
+ 7029 7002
= 7044 7030
+ 0 220
= 266 7046
spec 18 111 255
spec 7047 96 7048
refl 7043
law 7050
subst 7045 223 7021 7049 7051
+ 0 7002
= 7003 7053
= 7001 0
+ 220 219
* 7056 0
+ 219 346
* 7058 8
= 7059 0
+ 227 225
+ 6994 6992
= 7062 0
+ 7019 225
+ 7027 6992
+ 7027 0
= 7065 7066
* 346 0
* 0 346
= 7068 7069
spec 66 219 255
spec 7070 0 7071
refl 7064
law 7073
subst 7067 225 7020 7072 7074
+ 0 6992
= 7062 7076
= 225 7020
spec 66 220 255
spec 7078 0 7079
refl 7061
law 7081
subst 7077 227 7019 7080 7082
subst 7063 7064 7025 7075 7083
* 7058 0
+ 225 7068
= 7085 7086
* 4795 0
+ 7068 59
= 7088 7089
all 7090
spec 80 220 255
spec 7091 219 7092
spec 7087 0 7093
subst 7060 7061 7025 7084 7094
= 7001 64
+ 0 346
= 3840 7097
spec 18 219 255
spec 7098 220 7099
refl 6998
law 7101
subst 7096 221 7056 7100 7102
subst 7055 7057 7025 7095 7103
subst 7054 6998 7025 7104 7016
subst 7004 7043 7026 7052 7105
subst 7004 7026 7023 7042 7106
subst 7024 6999 7023 7107 7016
+ 7020 111
+ 7019 96
+ 7109 7110
+ 7028 220
+ 7027 111
+ 7112 7113
= 7114 0
+ 7019 7021
+ 7020 7116
+ 7028 7066
= 7118 7032
* 20 471
+ 7120 11
+ 7120 0
+ 8 7122
= 7121 7123
all 7124
spec 37 7020 255
spec 7125 7019 7126
spec 7119 7021 7127
+ 111 7110
+ 7020 7129
+ 220 7113
+ 7028 7131
= 7132 7031
= 7131 0
+ 7019 223
+ 7027 7002
= 7136 7066
refl 7135
law 7138
subst 7137 223 7021 7049 7139
+ 220 7066
+ 7027 266
= 7141 7142
+ 219 11
+ 8 3762
= 7144 7145
all 7146
spec 37 111 255
spec 7147 7019 7148
spec 7143 96 7149
subst 7134 7135 7116 7140 7150
refl 7130
law 7152
subst 7133 7129 7116 7151 7153
+ 7112 0
+ 7028 266
= 7155 7156
+ 7120 8
+ 7158 0
= 7159 7121
all 7160
spec 26 7020 255
spec 7161 111 7162
spec 7157 7110 7163
subst 7115 7130 7117 7154 7164
subst 7115 7117 7023 7128 7165
+ 7109 228
+ 7112 6995
= 7168 7155
+ 0 111
= 6995 7170
refl 228
law 7172
subst 7171 227 7019 7080 7173
refl 7167
law 7175
subst 7169 228 7110 7174 7176
+ 0 6995
= 6996 7178
= 6993 7046
refl 226
law 7181
subst 7180 225 7020 7072 7182
refl 229
law 7184
subst 7179 226 7109 7183 7185
subst 6997 7167 7111 7177 7186
subst 6997 7111 7023 7166 7187
subst 6997 7023 6999 7108 7188
subst 6997 6999 230 7018 7189
intro 7190
intro 7191
gen 7192
gen 7193
gen 7194
gen 7195
gen 7196
gen 7197
gen 7198
mp 240 6991 7199
intro 7200
+ 395 8
= 0 7202
= 7202 0
spec 6 0 255
= 7202 16
refl 213
law 7207
subst 7206 212 1 1365 7208
subst 7204 5 0 7205 7209
subst 7203 213 0 7210 7208
subst 200 0 213 7211 255
intro 7212
gen 7213
gen 7214
gen 7215
mp 218 7201 7216
intro 7217
+ 0 54
spec 18 0 255
spec 17 54 7220
+ 8 54
= 0 7222
= 7222 0
s 2
s 1976
= 7226 147
refl 7225
law 7228
subst 7227 2 0 2245 7229
addS 0 1
law 7231
subst 7224 7225 147 7230 7232
refl 7219
law 7234
subst 7223 7219 147 7233 7235
subst 734 7219 209 7221 7236
gen 7237
mp 211 7218 7238
intro 7239
= 223 0
+ 8 20
+ 20 96
= 7243 28
refl 7242
law 7245
subst 7244 20 0 255 7246
+ 0 96
= 223 7248
refl 201
law 7250
subst 7249 96 8 255 7251
subst 7241 7242 11 7247 7252
intro 7253
intro 7254
gen 7255
gen 7256
gen 7257
gen 7258
mp 208 7240 7259
intro 7260
imp 158 83
spec 193 0 255
spec 192 8 7263
mp 7262 7264 255
mp 166 255 7265
intro 7266
dne 7267
intro 7268
gen 7269
gen 7270
mp 198 7261 7271
intro 7272
= 0 8
imp 7274 83
spec 169 0 255
spec 168 8 7276
imp 105 83
imp 7278 183
spec 160 8 255
spec 7279 0 7280
mp 154 7281 255
mp 158 7277 7282
imp 200 105
spec 94 8 255
spec 7284 0 7285
refl 0
law 7287
subst 7274 0 8 255 7288
mp 88 7286 7289
mp 92 255 7290
intro 7291
mp 7275 7283 7292
intro 7293
gen 7294
gen 7295
mp 194 7273 7296
intro 7297
imp 101 83
= 16 20
spec 181 8 255
= 7242 0
mp 175 255 255
intro 7303
intro 7304
mp 178 255 7305
intro 7306
dne 7307
= 112 8
imp 7309 83
all 7310
imp 7311 83
imp 7312 83
= 11 111
imp 7314 83
all 7315
imp 7316 83
imp 7313 7317
spec 160 20 255
spec 7318 8 7319
mp 7299 7320 255
mp 174 7308 7321
spec 17 8 7220
subst 7302 11 20 7322 7323
mp 7300 7301 7324
intro 7325
mp 183 255 7326
intro 7327
mp 176 255 255
intro 7329
intro 7330
mp 178 255 7331
intro 7332
dne 7333
mp 101 7334 255
subst 7274 0 1 7335 7288
spec 86 20 255
subst 7317 1 0 7336 7337
mp 183 255 7338
intro 7339
mp 7299 7328 7340
intro 7341
dne 7342
intro 7343
gen 7344
gen 7345
gen 7346
mp 187 7298 7347
intro 7348
= 5611 20
imp 7350 83
all 7351
imp 7352 83
spec 152 0 255
mp 146 7354 255
= 4774 96
imp 7356 83
all 7357
imp 7358 83
spec 7357 0 255
+ 3913 8
= 7361 0
= 0 96
= 0 117
refl 119
law 7365
subst 7364 119 20 255 7366
refl 20
law 7368
subst 7363 20 119 7367 7369
= 7361 112
= 0 20
refl 8
law 7373
subst 7372 8 147 255 7374
+ 54 7248
+ 96 147
+ 111 9
= 0 7378
= 7378 0
+ 96 209
+ 111 2096
= 7382 0
+ 54 97
+ 54 3832
= 7385 209
= 112 7170
spec 18 96 255
spec 7387 0 7388
refl 7384
law 7390
subst 7386 97 7248 7389 7391
+ 111 209
+ 54 112
= 7393 7394
+ 220 11
+ 8 266
= 7396 7397
all 7398
spec 37 96 255
spec 7399 54 7400
spec 7395 0 7401
subst 7383 7384 7376 7392 7402
= 7378 112
refl 7377
law 7405
subst 7404 147 209 7237 7406
subst 7380 7381 7376 7403 7407
subst 7379 7377 7376 7408 7406
+ 701 0
+ 4145 8
= 7411 0
+ 4145 0
= 7413 7394
+ 2096 0
+ 54 11
= 7415 7416
all 7417
spec 26 54 255
spec 7418 96 7419
spec 7414 0 7420
subst 7412 7384 7376 7392 7421
= 7361 16
spec 7387 54 7388
= 0 273
s 1334
s 2043
= 7427 147
refl 7426
law 7429
subst 7428 1334 96 1336 7430
addS 96 1
law 7432
subst 3534 7426 3957 7431 7433
refl 256
law 7435
subst 7425 256 3957 7434 7436
subst 4144 256 701 7424 7437
refl 5611
law 7439
subst 7423 3957 701 7438 7440
subst 7362 7410 7376 7422 7441
subst 7362 7376 7377 7409 7442
subst 7371 147 8 7375 7443
subst 7362 119 20 7370 7444
mp 7350 7360 7445
intro 7446
mp 7359 255 7447
intro 7448
gen 7449
mp 150 7355 7450
intro 7451
dne 7452
mp 7353 255 7453
intro 7454
= 96 97
subst 7274 0 1 255 7288
= 0 1334
refl 1857
law 7459
subst 7458 1857 20 1859 7460
subst 7456 1 0 7457 7461
subst 1629 28 8 255 7462
mp 40 255 7463
intro 7464
dne 7465
mp 7353 255 7466
intro 7467
mp 146 7455 7468
intro 7469
dne 7470
mp 7353 255 7471
intro 7472
gen 7473
mp 91 255 7474
intro 7475
dne 7476
intro 7477
intro 7478
gen 7479
gen 7480
mp 170 7349 7481
intro 7482
= 11 130
imp 7484 83
all 7485
imp 7486 83
imp 195 7487
all 7488
imp 160 7489
all 7490
imp 86 83
= 11 1
imp 7493 83
all 7494
imp 7495 83
imp 7492 7496
all 7497
ind 160
spec 86 0 255
mp 86 255 7500
intro 7501
dne 7502
intro 7503
gen 7504
mp 7498 7499 7505
= 28 3957
imp 7507 83
all 7508
imp 7509 83
= 11 3913
imp 7511 83
all 7512
imp 7513 83
spec 137 0 255
spec 136 20 7515
spec 7318 0 255
= 4774 8
imp 7518 83
all 7519
imp 7520 83
= 4774 9
imp 7522 83
all 7523
imp 7524 83
imp 7312 7525
spec 137 20 255
spec 7526 0 7527
mp 105 7528 255
subst 7521 147 8 7375 7529
mp 7353 255 7530
intro 7531
mp 7278 7517 7532
mp 183 7516 7533
subst 7514 147 8 7375 7534
mp 7510 255 7535
intro 7536
gen 7537
mp 150 7355 7538
intro 7539
dne 7540
mp 7487 255 7541
intro 7542
= 11 3957
imp 7544 83
all 7545
imp 7546 83
spec 86 9 255
subst 7547 1 0 7457 7548
mp 7487 255 7549
intro 7550
mp 146 7543 7551
intro 7552
dne 7553
intro 7554
gen 7555
intro 7556
gen 7557
mp 7491 7506 7558
mp 161 7483 7559
intro 7560
= 147 1
imp 7562 83
= 9 147
imp 7564 83
all 7565
imp 7566 83
imp 7563 7567
imp 152 7568
all 7569
imp 3677 83
= 1 147
imp 7572 83
all 7573
imp 7574 83
imp 7571 7575
ind 152
mp 3677 255 3683
intro 7578
dne 7579
intro 7580
mp 7576 7577 7581
= 147 147
spec 7565 0 255
refl 147
law 7585
mp 7583 7584 7586
intro 7587
intro 7588
intro 7589
gen 7590
mp 7570 7582 7591
mp 153 7561 7592
intro 7593
nz 0
law 7595
+ 8 147
= 7597 1976
+ 0 9
= 7599 2
= 9 1
imp 7600 7601
+ 0 130
= 7603 16
= 130 8
imp 7604 7605
all 7606
spec 49 147 255
spec 7607 1 7608
spec 7602 8 7609
+ 20 9
= 7611 0
+ 130 8
= 7613 0
= 0 1857
refl 1976
law 7616
subst 7615 1976 8 1978 7617
subst 7614 8 1976 7618 255
+ 54 16
= 0 7613
+ 2230 8
= 7622 0
+ 54 21
= 7624 209
= 28 45
spec 18 8 255
spec 7626 0 7627
refl 7416
law 7629
subst 7625 11 16 7628 7630
+ 2230 0
+ 54 28
= 7632 7633
spec 7418 8 7419
spec 7634 0 7635
subst 7623 7416 7620 7631 7636
= 7613 16
spec 7626 54 7627
= 0 262
= 262 0
s 1857
= 7642 147
refl 7226
law 7644
subst 7643 1976 8 1978 7645
addS 8 1
law 7647
subst 7641 7226 9 7646 7648
refl 7222
law 7650
subst 7640 7222 9 7649 7651
subst 740 7222 2096 7639 7652
refl 10
law 7654
subst 7638 9 2096 7653 7655
subst 7614 7415 7620 7637 7656
subst 7621 10 7620 7657 7655
+ 8 209
+ 20 2096
= 7660 0
+ 20 209
= 7662 7633
+ 96 11
+ 8 97
= 7664 7665
all 7666
spec 37 8 255
spec 7667 54 7668
spec 7663 0 7669
subst 7661 7416 7620 7631 7670
= 7611 28
refl 7597
law 7673
subst 7672 147 209 7237 7674
subst 7612 7659 7620 7671 7675
subst 7612 7620 10 7658 7676
subst 7612 10 1976 7619 7677
mp 7598 7610 7678
mp 7562 7596 7679
mp 83 255 7680
intro 7681
gen 7682
mp 141 255 7683
intro 7684
dne 7685
intro 7686
gen 7687
mp 144 7594 7688
intro 7689
= 5611 130
imp 7691 83
all 7692
imp 7693 83
spec 7692 0 255
+ 3957 8
= 7696 147
= 0 119
refl 28
law 7699
subst 7698 28 8 255 7700
subst 7372 8 28 7701 7374
= 7696 0
+ 54 45
s 28
s 119
= 0 7706
= 7706 0
+ 45 54
+ 8 96
+ 7710 54
= 7711 0
+ 0 2230
= 7659 7416
spec 37 0 255
spec 36 54 7715
spec 7714 20 7716
+ 0 262
+ 8 256
= 7719 11
= 97 7248
spec 18 20 255
spec 7721 54 7722
refl 7718
law 7724
subst 7720 262 2230 7723 7725
+ 7710 0
= 7727 7665
spec 26 0 255
spec 25 20 7729
spec 7728 54 7730
subst 7712 7718 7713 7726 7731
subst 7712 7713 7704 7717 7732
s 45
= 0 7711
+ 45 1
s 7736
+ 7710 1
s 7738
= 7739 147
add0 45
law 7741
refl 7737
law 7743
subst 7740 7736 45 7742 7744
addS 45 1
law 7746
subst 7712 7737 7734 7745 7747
refl 7709
law 7749
subst 7735 7709 7734 7748 7750
= 7706 147
spec 7721 0 7722
refl 7705
law 7754
subst 7752 28 45 7753 7755
subst 7708 7734 7709 7751 7756
subst 7708 7709 7704 7733 7757
subst 7707 7705 7704 7758 7755
+ 701 8
= 7760 0
+ 54 119
= 7762 209
refl 7633
law 7764
subst 7763 28 45 7753 7765
= 7410 7384
spec 7418 20 7419
spec 7767 0 7768
subst 7761 7633 7704 7766 7769
= 7696 16
= 0 256
= 7426 147
refl 7642
law 7774
subst 7773 1857 20 1859 7775
addS 20 1
law 7777
subst 1644 7642 130 7776 7778
refl 262
law 7780
subst 7772 262 130 7779 7781
subst 5050 262 2230 7723 7782
refl 131
law 7784
subst 7771 130 2230 7783 7785
subst 7703 7632 7704 7770 7786
subst 7703 7704 7705 7759 7787
subst 7697 28 8 7702 7788
mp 132 7695 7789
intro 7790
mp 7694 255 7791
intro 7792
gen 7793
mp 91 255 7794
intro 7795
dne 7796
intro 7797
gen 7798
gen 7799
mp 138 7690 7800
intro 7801
+ 220 96
+ 7803 0
= 7804 117
imp 7805 83
all 7806
imp 7807 83
+ 219 111
+ 7809 0
= 7810 7803
imp 7811 83
all 7812
imp 7813 83
+ 7803 11
= 7815 117
spec 7812 11 255
+ 7809 21
= 7818 7248
+ 220 8
= 0 220
= 0 1309
refl 7820
law 7823
subst 7822 7820 111 255 7824
refl 111
law 7826
subst 7821 111 7820 7825 7827
= 7818 3831
= 0 3832
refl 97
law 7831
subst 7830 97 20 255 7832
subst 7363 20 97 7833 7369
= 7818 0
+ 8 5726
+ 0 7836
+ 7820 97
+ 1309 3832
= 0 7839
= 7839 0
+ 8 220
+ 7842 7248
+ 20 219
+ 7844 303
= 7845 0
+ 0 5726
+ 8 7847
spec 7667 0 7668
spec 35 5726 7849
+ 220 7248
+ 8 7851
+ 219 303
+ 20 7853
= 7854 28
= 7853 0
+ 0 7803
+ 8 7809
= 7858 11
+ 0 219
= 3762 7860
spec 18 220 255
spec 7861 96 7862
refl 7857
law 7864
subst 7859 7803 5726 7863 7865
+ 346 11
+ 8 3840
= 7867 7868
all 7869
spec 37 220 255
spec 7870 0 7871
spec 7146 96 7872
subst 7856 7857 7847 7866 7873
refl 7852
law 7875
subst 7855 7851 7847 7874 7876
+ 7844 0
+ 20 3762
= 7878 7879
+ 119 0
= 7881 7664
all 7882
spec 26 8 255
spec 7883 220 7884
spec 7880 7248 7885
subst 7846 7852 7848 7877 7886
subst 7846 7848 7837 7850 7887
+ 7842 97
+ 7844 3832
= 7890 7878
refl 7889
law 7892
subst 7891 97 7248 7389 7893
+ 0 3832
= 7839 7895
spec 7861 8 7862
refl 7838
law 7898
subst 7896 7820 7842 7897 7899
subst 7841 7889 7843 7894 7900
subst 7841 7843 7837 7888 7901
subst 7840 7838 7837 7902 7899
+ 5726 16
+ 5743 7242
= 7905 0
+ 0 7842
+ 96 7907
+ 8 7844
+ 111 7909
= 7910 0
+ 96 7842
+ 0 7912
+ 111 7844
+ 8 7914
= 7915 11
+ 111 28
+ 20 112
= 7917 7918
spec 7399 8 7400
spec 7919 220 7920
refl 7913
law 7922
subst 7916 7912 7836 7921 7923
+ 111 11
+ 8 112
= 7925 7926
spec 7399 0 7400
spec 7927 7842 7928
subst 7911 7913 7837 7924 7929
+ 220 16
+ 96 7931
+ 219 7242
+ 111 7933
= 7934 112
= 7933 0
+ 0 7820
+ 8 1309
= 7938 11
refl 7937
law 7940
subst 7939 7820 7842 7897 7941
spec 7146 8 7872
subst 7936 7937 7907 7942 7943
refl 7932
law 7945
subst 7935 7931 7907 7944 7946
+ 111 3762
= 6801 7948
+ 7820 0
= 7950 7396
all 7951
spec 26 96 255
spec 7952 220 7953
spec 7949 16 7954
subst 7906 7932 7908 7947 7955
subst 7906 7908 7837 7930 7956
+ 5726 11
+ 5743 21
= 7959 6801
refl 7958
law 7961
subst 7960 11 16 7628 7962
+ 0 21
= 7818 7964
refl 7815
law 7966
subst 7965 7803 5726 7863 7967
subst 7835 7958 7904 7963 7968
subst 7835 7904 7837 7957 7969
subst 7835 7837 7838 7903 7970
subst 7829 97 20 7834 7971
subst 7819 7820 111 7828 7972
mp 7816 7817 7973
intro 7974
mp 7814 255 7975
intro 7976
gen 7977
mp 100 255 7978
intro 7979
dne 7980
mp 7808 255 7981
intro 7982
gen 7983
mp 115 255 7984
intro 7985
dne 7986
intro 7987
intro 7988
gen 7989
gen 7990
gen 7991
gen 7992
mp 129 7802 7993
intro 7994
= 7925 20
spec 3813 11 255
+ 220 21
= 7998 0
= 7998 16
= 0 111
= 0 1835
refl 3832
law 8003
subst 8002 3832 96 255 8004
refl 96
law 8006
subst 8001 96 3832 8005 8007
+ 0 303
+ 3832 0
+ 1835 8
= 0 8011
= 8011 0
+ 303 0
+ 293 8
= 8015 0
+ 8 7170
spec 35 111 7849
+ 20 7820
= 8019 28
spec 7047 0 7048
refl 7926
law 8022
subst 8020 112 7170 8021 8023
+ 293 0
+ 20 266
= 8025 8026
spec 7883 111 7884
spec 8027 0 8028
subst 8016 7926 8017 8024 8029
subst 8016 8017 8009 8018 8030
= 8011 16
spec 7047 8 7048
refl 8010
law 8034
subst 8032 3832 303 8033 8035
subst 8013 8014 8009 8031 8036
subst 8012 8010 8009 8037 8035
+ 111 16
+ 220 7242
= 8040 0
+ 8 1835
= 8042 11
refl 7895
law 8044
subst 8043 3832 303 8033 8045
spec 7147 0 7148
spec 7398 8 8047
subst 8041 7895 8009 8046 8048
= 7998 266
refl 7925
law 8051
subst 8050 11 16 7628 8052
subst 7999 8039 8009 8049 8053
subst 7999 8009 8010 8038 8054
subst 8000 3832 96 8008 8055
subst 7999 97 20 7834 8056
mp 7996 7997 8057
intro 8058
mp 3815 255 8059
intro 8060
gen 8061
mp 100 255 8062
intro 8063
dne 8064
mp 252 255 8065
intro 8066
gen 8067
mp 100 255 8068
intro 8069
dne 8070
intro 8071
intro 8072
gen 8073
gen 8074
gen 8075
mp 110 7995 8076
intro 8077
= 1976 0
spec 90 1 255
= 1857 0
subst 8081 8 0 255 1978
mp 8079 8080 8082
intro 8083
intro 8084
gen 8085
gen 8086
mp 95 8078 8087
intro 8088
spec 84 0 255
mp 6 8090 7205
intro 8091
gen 8092
mp 87 8089 8093
intro 8094
* 201 8
= 8096 0
* 0 21
* 8 201
= 8099 0
* 0 20
+ 8101 64
* 8 96
* 8 20
+ 8103 8104
= 8105 0
+ 70 64
+ 7006 8104
= 8108 7008
spec 66 0 255
spec 65 8 8110
refl 8107
law 8112
subst 8109 64 59 8111 8113
+ 0 8104
= 8105 8115
spec 65 20 8110
refl 8102
law 8118
subst 8116 8101 70 8117 8119
subst 8106 8107 77 8114 8120
* 8 97
+ 8103 59
= 8122 8123
spec 74 0 255
spec 73 20 8125
spec 8124 8 8126
subst 8100 8102 77 8121 8127
* 201 0
* 0 201
= 8129 8130
spec 66 21 255
spec 8131 0 8132
subst 8097 8098 77 8128 8133
gen 8134
gen 8135
gen 8136
mp 81 8095 8137
intro 8138
* 20 7597
* 20 147
+ 69 8141
= 8140 8142
imp 72 8143
all 8144
* 8 2
* 8 1
+ 59 8147
= 8146 8148
ind 72
* 20 1976
= 8151 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 8155 8156
* 20 1
= 0 8158
mul0 8
law 8160
refl 8147
law 8162
subst 8159 8147 1 8161 8163
refl 8154
law 8165
subst 8157 1 8147 8164 8166
= 0 8155
add0 59
law 8169
subst 8168 8154 59 8170 8166
subst 8153 8154 8148 8167 8171
= 8151 70
refl 8146
law 8174
subst 8173 2 0 2245 8175
subst 8152 59 8148 8172 8176
mp 8149 8150 8177
* 96 7611
= 8179 0
* 20 12
s 21
* 96 8182
= 8183 0
+ 68 20
* 96 21
+ 8186 96
= 8187 0
+ 71 20
* 96 20
+ 8190 7006
+ 8191 96
= 8192 0
+ 70 20
+ 69 8194
+ 7006 96
+ 8190 8196
+ 8190 0
= 8197 8198
* 96 9
= 0 8200
mulS 20 0
law 8202
refl 8141
law 8204
subst 8201 8141 8194 8203 8205
refl 8195
law 8207
subst 8199 8194 8141 8206 8208
+ 8191 0
+ 8190 7008
= 8210 8211
* 111 96
+ 8213 8
+ 8214 0
+ 8213 11
= 8215 8216
all 8217
spec 26 69 255
spec 8218 70 8219
spec 8212 20 8220
subst 8193 8195 8142 8209 8221
= 8187 7248
refl 8185
law 8224
subst 8223 68 71 255 8225
subst 8188 8189 8142 8222 8226
mulS 20 11
law 8228
subst 8184 8185 8142 8227 8229
* 96 0
= 8179 8231
addS 8 0
law 8233
refl 8140
law 8235
subst 8232 7597 12 8234 8236
subst 8180 8181 8142 8230 8237
intro 8238
gen 8239
mp 8145 8178 8240
gen 8241
gen 8242
mp 75 8139 8243
intro 8244
* 8 147
* 147 8
= 8246 8247
imp 65 8248
all 8249
* 0 1
= 8251 51
ind 65
= 8147 0
= 0 394
refl 51
law 8256
subst 8255 51 1 1387 8257
mul0 0
law 8259
subst 8254 1 51 8258 8260
mp 8252 8253 8261
* 20 9
= 8263 0
+ 59 8
+ 69 20
= 8266 0
+ 64 8
* 9 20
= 0 8269
spec 62 0 255
spec 61 8 8271
refl 8247
law 8273
subst 8270 8247 8268 8272 8274
= 8266 45
refl 8265
law 8277
subst 8276 59 64 255 8278
subst 8267 8268 8247 8275 8279
mulS 8 0
law 8281
subst 8264 8265 8247 8280 8282
intro 8283
gen 8284
mp 8250 8262 8285
gen 8286
mp 67 8245 8287
intro 8288
* 9 147
+ 8246 147
= 8290 8291
imp 61 8292
all 8293
* 147 1
+ 8251 1
= 8295 8296
ind 61
* 9 1
= 8299 0
+ 8147 1
= 0 8301
add0 8251
law 8303
refl 8296
law 8305
subst 8302 8296 8251 8304 8306
= 0 8147
refl 8251
law 8309
subst 8308 8251 1 8260 8310
subst 2505 8251 8296 8307 8311
mul0 147
law 8313
subst 8300 1 8296 8312 8314
mp 8297 8298 8315
* 130 9
= 8317 0
+ 58 9
* 130 8
+ 8320 130
= 8321 0
+ 60 9
+ 69 8
+ 8324 130
= 8325 0
+ 60 8
s 8327
+ 8324 20
s 8329
= 8330 0
+ 8265 0
s 8332
+ 8266 8
s 8334
= 8335 0
+ 8265 147
+ 8266 9
= 8338 7599
= 0 8263
refl 8246
law 8341
subst 8340 8246 8265 8282 8342
refl 8337
law 8344
subst 8339 8265 8246 8343 8345
= 0 8338
addS 8265 0
law 8348
subst 8347 8337 8333 8349 8345
subst 8336 8337 8291 8346 8350
= 8330 147
+ 8324 0
+ 8156 8
= 8353 8354
+ 8190 8
+ 8356 0
+ 8198 8
= 8357 8358
all 8359
spec 32 59 255
spec 8360 0 8361
spec 8355 8 8362
refl 8328
law 8364
subst 8352 8327 8332 8363 8365
subst 8331 8333 8291 8351 8366
addS 60 8
law 8368
subst 8326 8328 8291 8367 8369
= 8321 7603
refl 8319
law 8372
subst 8371 58 60 255 8373
subst 8322 8323 8291 8370 8374
mulS 9 0
law 8376
subst 8318 8319 8291 8375 8377
intro 8378
gen 8379
mp 8294 8316 8380
gen 8381
mp 63 8289 8382
intro 8383
* 54 147
= 8385 147
imp 56 8386
all 8387
* 54 1
= 8389 1
ind 56
mul0 54
law 8392
mp 8390 8391 8393
* 54 9
= 8395 0
+ 377 54
= 8397 0
s 990
+ 377 1
s 8400
= 8401 0
s 55
s 377
= 8404 147
refl 8403
law 8406
subst 8405 55 0 255 8407
= 8401 147
add0 55
law 8410
refl 8399
law 8412
subst 8409 990 55 8411 8413
subst 8402 8403 147 8408 8414
addS 55 1
law 8416
subst 8398 8399 147 8415 8417
mulS 54 0
law 8419
subst 8396 684 147 8418 8420
intro 8421
gen 8422
mp 8388 8394 8423
mp 57 8384 8424
intro 8425
* 1 147
= 8427 1
imp 52 8428
all 8429
* 1 1
= 8431 1
ind 52
mul0 1
law 8434
mp 8432 8433 8435
* 1 9
= 8437 0
+ 394 1
= 8439 0
add0 51
law 8441
subst 8440 51 1 255 8442
mulS 1 0
law 8444
subst 8438 1258 1 8443 8445
intro 8446
gen 8447
mp 8430 8436 8448
mp 53 8426 8449
intro 8450
= 97 28
= 96 20
imp 8452 8453
= 112 11
imp 8455 1830
all 8456
spec 43 20 255
spec 8457 8 8458
spec 8454 0 8459
= 119 0
= 7710 0
subst 8462 16 11 7323 255
subst 8461 45 11 8463 7753
mp 39 8460 8464
intro 8465
gen 8466
gen 8467
gen 8468
mp 50 8451 8469
intro 8470
+ 20 147
= 8472 7597
imp 8473 40
imp 41 8474
all 8475
= 1976 2
imp 8477 88
ind 41
subst 8081 2 0 2245 255
subst 200 1976 0 8480 7618
intro 8481
mp 8478 8479 8482
= 7705 12
inj 28 11
law 8485
+ 96 9
= 8487 0
subst 8488 7597 12 8234 255
= 0 8487
addS 20 0
law 8491
refl 8472
law 8493
subst 8490 8472 7705 8492 8494
subst 7708 8472 12 8489 8495
mp 8484 8486 8496
mp 39 255 8497
intro 8498
intro 8499
gen 8500
mp 8476 8483 8501
gen 8502
gen 8503
mp 44 8471 8504
intro 8505
+ 96 21
= 8507 0
+ 201 8
= 8509 0
+ 7242 0
+ 7243 0
+ 20 97
= 8512 8513
spec 7883 20 7884
spec 8514 0 8515
= 8509 16
spec 7721 8 7722
refl 22
law 8519
subst 8517 21 7242 8518 8520
subst 8510 8511 34 8516 8521
= 0 8509
+ 201 0
+ 96 28
= 8524 8525
= 8010 7925
all 8527
spec 26 20 255
spec 8528 8 8529
spec 8526 0 8530
subst 8523 22 23 8531 8520
subst 8508 22 34 8522 8532
gen 8533
gen 8534
gen 8535
mp 38 8506 8536
intro 8537
+ 20 16
+ 119 20
= 0 8540
spec 8528 0 8529
spec 7882 8 8542
refl 29
law 8544
subst 8541 29 8539 8543 8545
= 8507 97
refl 23
law 8548
subst 8547 11 16 7628 8549
subst 8508 8539 29 8546 8550
subst 8510 23 29 8551 8531
gen 8552
gen 8553
gen 8554
mp 33 8538 8555
intro 8556
+ 21 147
+ 20 7597
= 8558 8559
imp 24 8560
all 8561
+ 11 1
+ 8 2
= 8563 8564
ind 24
+ 21 1
= 8567 0
= 21 28
= 0 1976
refl 2
law 8571
subst 8570 2 0 2245 8572
refl 11
law 8574
subst 8569 0 2 8573 8575
add0 11
law 8577
subst 8568 11 8564 8576 8578
mp 8565 8566 8579
+ 201 9
= 8581 0
s 22
s 8509
= 8584 0
s 23
s 8507
= 8587 0
+ 20 12
+ 96 8182
= 8590 97
= 0 7611
subst 8592 7597 12 8234 7674
refl 8589
law 8594
subst 8591 12 7597 8593 8595
= 0 8590
addS 20 11
law 8598
subst 8597 8589 8586 8599 8595
subst 8588 8589 8559 8596 8600
= 8584 147
refl 8583
law 8603
subst 8602 22 23 255 8604
subst 8585 8586 8559 8601 8605
addS 21 0
law 8607
subst 8582 8583 8559 8606 8608
intro 8609
gen 8610
mp 8562 8580 8611
gen 8612
gen 8613
mp 27 8557 8614
intro 8615
+ 147 8
= 7597 8617
imp 17 8618
all 8619
= 2 5
ind 17
= 0 1970
refl 5
law 8624
subst 8623 5 0 7205 8625
subst 8079 0 5 8626 2245
mp 8621 8622 8627
= 8182 0
s 16
+ 9 20
= 0 8631
spec 14 0 255
spec 13 8 8633
refl 8617
law 8635
subst 8632 8617 8630 8634 8636
= 8182 147
refl 12
law 8639
subst 8638 11 16 255 8640
subst 8629 8630 8617 8637 8641
subst 7612 12 8617 8642 8234
intro 8643
gen 8644
mp 8620 8628 8645
gen 8646
mp 19 8616 8647
intro 8648
+ 9 147
s 7597
= 8650 8651
imp 13 8652
all 8653
+ 147 1
= 8655 7225
ind 13
+ 9 1
= 8658 0
subst 7564 0 2 8573 7586
add0 147
law 8661
subst 8659 147 7225 8660 8662
mp 8656 8657 8663
+ 130 9
= 8665 0
s 10
s 7613
= 8668 0
s 12
s 8182
= 8671 147
refl 8670
law 8673
subst 8672 12 7597 8593 8674
= 8668 147
refl 8667
law 8677
subst 8676 10 12 255 8678
subst 8669 8670 8651 8675 8679
addS 9 0
law 8681
subst 8666 8667 8651 8680 8682
intro 8683
gen 8684
mp 8654 8664 8685
gen 8686
mp 15 8649 8687
intro 8688
+ 1 147
= 8690 147
imp 6 8691
all 8692
ind 6
mp 773 8694 1342
+ 1 9
= 8696 0
s 5
s 1970
= 8699 147
refl 8698
law 8701
subst 8700 5 0 255 8702
addS 1 0
law 8704
subst 8697 8698 147 8703 8705
intro 8706
gen 8707
mp 8693 8695 8708
mp 7 8689 8709
intro 8710
gen 2245
mp 4 8711 8712"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((n2 + (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 + (Nat.succ 0)) + n3) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (n2 + (Nat.succ 0))) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n5 : Nat, ((((n1 + (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 + (Nat.succ 0)) + n4) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (n1 + (Nat.succ 0))) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n1 + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((n2 + n5) = n4) → False)) → False)) → ((((∀ n5 : Nat, (((n2 + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((n1 + n5) = n3) → False)) → False)) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((n2 + (Nat.succ 0)) + n5) = n0)) → (((n2 + (Nat.succ 0)) + n3) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (n2 + (Nat.succ 0)))) → (n3 = 0))) → ((((∃ n5 : Nat, (((n1 + (Nat.succ 0)) + n5) = n0)) → (((n1 + (Nat.succ 0)) + n4) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (n1 + (Nat.succ 0)))) → (n4 = 0))) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) → (((∃ n5 : Nat, ((n1 + n5) = n3)) → (∃ n5 : Nat, ((n2 + n5) = n4))) ∧ ((∃ n5 : Nat, ((n2 + n5) = n4)) → (∃ n5 : Nat, ((n1 + n5) = n3))))))))))))) :=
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
