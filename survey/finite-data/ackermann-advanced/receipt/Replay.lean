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
s 0
v n0
+ 1 2
v n5
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n3
s 11
+ 12 2
z
s 14
s 15
s 16
* 17 0
s 18
v n6
* 19 20
s 21
= 13 22
imp 23 7
all 24
imp 25 7
v n7
* 2 22
+ 28 11
= 27 29
imp 30 7
all 31
imp 32 7
imp 33 7
imp 26 34
imp 35 7
v n2
s 37
+ 38 2
+ 18 15
s 40
* 41 20
s 42
= 39 43
imp 44 7
all 45
imp 46 7
* 2 43
+ 48 37
= 27 49
imp 50 7
all 51
imp 52 7
imp 53 7
imp 47 54
imp 55 7
v n1
s 57
+ 58 2
+ 18 16
s 60
* 61 20
s 62
= 59 63
imp 64 7
all 65
imp 66 7
* 2 63
+ 68 57
= 27 69
imp 70 7
all 71
imp 72 7
imp 73 7
imp 67 74
imp 75 7
imp 76 7
imp 56 77
imp 78 7
imp 79 7
imp 36 80
imp 81 7
= 37 14
= 2 58
imp 83 84
s 2
= 11 86
= 59 20
imp 88 7
all 89
imp 90 7
* 17 57
s 92
v n8
* 93 94
s 95
= 39 96
imp 97 7
all 98
imp 99 7
v n9
* 2 96
+ 102 37
= 101 103
imp 104 7
all 105
imp 106 7
imp 107 7
imp 100 108
imp 109 7
+ 16 2
+ 92 15
s 112
* 113 94
s 114
= 111 115
imp 116 7
all 117
imp 118 7
* 2 115
+ 120 15
= 101 121
imp 122 7
all 123
imp 124 7
imp 125 7
imp 119 126
imp 127 7
+ 92 16
s 129
* 130 94
s 131
= 13 132
imp 133 7
all 134
imp 135 7
* 2 132
+ 137 11
= 101 138
imp 139 7
all 140
imp 141 7
imp 142 7
imp 136 143
imp 144 7
imp 145 7
imp 128 146
imp 147 7
imp 148 7
imp 110 149
imp 150 7
imp 151 7
imp 91 152
imp 153 7
imp 154 7
all 155
imp 156 7
imp 83 157
imp 87 158
all 159
= 0 58
= 59 94
imp 162 7
all 163
imp 164 7
s 27
+ 166 2
v n10
* 93 168
s 169
= 167 170
imp 171 7
all 172
imp 173 7
v n11
* 2 170
+ 176 27
= 175 177
imp 178 7
all 179
imp 180 7
imp 181 7
imp 174 182
imp 183 7
* 113 168
s 185
= 13 186
imp 187 7
all 188
imp 189 7
* 2 186
+ 191 11
= 175 192
imp 193 7
all 194
imp 195 7
imp 196 7
imp 190 197
imp 198 7
* 130 168
s 200
= 39 201
imp 202 7
all 203
imp 204 7
* 2 201
+ 206 37
= 175 207
imp 208 7
all 209
imp 210 7
imp 211 7
imp 205 212
imp 213 7
imp 214 7
imp 199 215
imp 216 7
imp 217 7
imp 184 218
imp 219 7
imp 220 7
imp 165 221
imp 222 7
imp 223 7
all 224
imp 225 7
= 3 170
imp 227 7
all 228
imp 229 7
+ 176 0
= 175 231
imp 232 7
all 233
imp 234 7
imp 235 7
imp 230 236
imp 237 7
= 39 186
imp 239 7
all 240
imp 241 7
+ 191 37
= 175 243
imp 244 7
all 245
imp 246 7
imp 247 7
imp 242 248
imp 249 7
+ 5 2
= 251 201
imp 252 7
all 253
imp 254 7
+ 206 4
= 175 256
imp 257 7
all 258
imp 259 7
imp 260 7
imp 255 261
imp 262 7
imp 263 7
imp 250 264
imp 265 7
imp 266 7
imp 238 267
imp 268 7
imp 269 7
imp 165 270
imp 271 7
imp 272 7
all 273
imp 274 7
imp 275 7
imp 226 276
imp 277 7
imp 278 7
all 279
imp 280 7
imp 87 281
imp 161 282
all 283
all 284
imp 285 7
imp 160 286
imp 287 7
imp 288 7
imp 85 289
imp 290 7
imp 82 291
imp 10 292
all 293
all 294
all 295
all 296
+ 15 2
* 93 37
s 299
= 298 300
imp 301 7
all 302
imp 303 7
* 2 300
+ 305 14
= 11 306
imp 307 7
all 308
imp 309 7
imp 310 7
imp 304 311
imp 312 7
* 113 37
s 314
= 3 315
imp 316 7
all 317
imp 318 7
* 2 315
+ 320 0
= 11 321
imp 322 7
all 323
imp 324 7
imp 325 7
imp 319 326
imp 327 7
s 1
+ 329 2
* 130 37
s 331
= 330 332
imp 333 7
all 334
imp 335 7
* 2 332
+ 337 1
= 11 338
imp 339 7
all 340
imp 341 7
imp 342 7
imp 336 343
imp 344 7
imp 345 7
imp 328 346
imp 347 7
imp 348 7
imp 313 349
imp 350 7
imp 351 7
imp 297 352
imp 353 7
imp 354 7
all 355
imp 356 7
imp 357 7
all 358
imp 359 7
imp 360 7
all 361
imp 362 7
all 363
= 251 300
imp 365 7
all 366
imp 367 7
+ 305 4
= 11 369
imp 370 7
all 371
imp 372 7
imp 373 7
imp 368 374
imp 375 7
= 111 315
imp 377 7
all 378
imp 379 7
+ 320 15
= 11 381
imp 382 7
all 383
imp 384 7
imp 385 7
imp 380 386
imp 387 7
= 3 332
imp 389 7
all 390
imp 391 7
+ 337 0
= 11 393
imp 394 7
all 395
imp 396 7
imp 397 7
imp 392 398
imp 399 7
imp 400 7
imp 388 401
imp 402 7
imp 403 7
imp 376 404
imp 405 7
imp 406 7
imp 297 407
imp 408 7
imp 409 7
all 410
imp 411 7
imp 412 7
all 413
imp 414 7
imp 415 7
all 416
imp 417 7
s 5
+ 419 2
= 420 300
imp 421 7
all 422
imp 423 7
+ 305 5
= 11 425
imp 426 7
all 427
imp 428 7
imp 429 7
imp 424 430
imp 431 7
= 298 315
imp 433 7
all 434
imp 435 7
+ 320 14
= 11 437
imp 438 7
all 439
imp 440 7
imp 441 7
imp 436 442
imp 443 7
imp 444 401
imp 445 7
imp 446 7
imp 432 447
imp 448 7
imp 449 7
imp 297 450
imp 451 7
imp 452 7
all 453
imp 454 7
imp 455 7
all 456
imp 457 7
imp 458 7
all 459
imp 460 7
imp 418 461
all 462
all 463
s 166
+ 465 2
= 466 300
imp 467 7
all 468
imp 469 7
+ 305 166
= 11 471
imp 472 7
all 473
imp 474 7
imp 475 7
imp 470 476
imp 477 7
s 20
+ 479 2
= 480 315
imp 481 7
all 482
imp 483 7
+ 320 20
= 11 485
imp 486 7
all 487
imp 488 7
imp 489 7
imp 484 490
imp 491 7
= 251 332
imp 493 7
all 494
imp 495 7
+ 337 4
= 11 497
imp 498 7
all 499
imp 500 7
imp 501 7
imp 496 502
imp 503 7
imp 504 7
imp 492 505
imp 506 7
imp 507 7
imp 478 508
imp 509 7
imp 510 7
imp 297 511
imp 512 7
imp 513 7
all 514
imp 515 7
imp 516 7
all 517
imp 518 7
imp 519 7
all 520
imp 521 7
= 167 300
imp 523 7
all 524
imp 525 7
+ 305 27
= 11 527
imp 528 7
all 529
imp 530 7
imp 531 7
imp 526 532
imp 533 7
= 251 315
imp 535 7
all 536
imp 537 7
+ 320 4
= 11 539
imp 540 7
all 541
imp 542 7
imp 543 7
imp 538 544
imp 545 7
imp 546 401
imp 547 7
imp 548 7
imp 534 549
imp 550 7
imp 551 7
imp 297 552
imp 553 7
imp 554 7
all 555
imp 556 7
imp 557 7
all 558
imp 559 7
imp 560 7
all 561
imp 562 7
s 479
+ 564 2
= 565 315
imp 566 7
all 567
imp 568 7
+ 320 479
= 11 570
imp 571 7
all 572
imp 573 7
imp 574 7
imp 569 575
imp 576 7
imp 577 401
imp 578 7
imp 579 7
imp 478 580
imp 581 7
imp 582 7
imp 297 583
imp 584 7
imp 585 7
all 586
imp 587 7
imp 588 7
all 589
imp 590 7
imp 591 7
all 592
imp 593 7
imp 563 594
imp 522 595
all 596
all 597
all 598
all 599
imp 313 549
imp 601 7
imp 602 7
imp 297 603
imp 604 7
imp 605 7
all 606
imp 607 7
imp 608 7
all 609
imp 610 7
imp 611 7
all 612
imp 613 7
imp 614 84
all 615
all 616
imp 461 418
all 618
all 619
= 565 300
imp 621 7
all 622
imp 623 7
+ 305 479
= 11 625
imp 626 7
all 627
imp 628 7
imp 629 7
imp 624 630
imp 631 7
= 420 315
imp 633 7
all 634
imp 635 7
+ 320 5
= 11 637
imp 638 7
all 639
imp 640 7
imp 641 7
imp 636 642
imp 643 7
imp 644 401
imp 645 7
imp 646 7
imp 632 647
imp 648 7
imp 649 7
imp 297 650
imp 651 7
imp 652 7
all 653
imp 654 7
imp 655 7
all 656
imp 657 7
imp 658 7
all 659
imp 660 7
imp 492 401
imp 662 7
imp 663 7
imp 478 664
imp 665 7
imp 666 7
imp 297 667
imp 668 7
imp 669 7
all 670
imp 671 7
imp 672 7
all 673
imp 674 7
imp 675 7
all 676
imp 677 7
imp 328 505
imp 679 7
imp 680 7
imp 534 681
imp 682 7
imp 683 7
imp 297 684
imp 685 7
imp 686 7
all 687
imp 688 7
imp 689 7
all 690
imp 691 7
imp 692 7
all 693
imp 694 7
imp 695 7
imp 678 696
imp 697 7
imp 698 7
all 699
imp 700 7
imp 661 701
all 702
all 703
all 704
= 480 300
imp 706 7
all 707
imp 708 7
+ 305 20
= 11 710
imp 711 7
all 712
imp 713 7
imp 714 7
imp 709 715
imp 716 7
imp 717 549
imp 718 7
imp 719 7
imp 297 720
imp 721 7
imp 722 7
all 723
imp 724 7
imp 725 7
all 726
imp 727 7
imp 728 7
all 729
imp 730 7
imp 731 7
all 732
imp 733 7
all 734
all 735
imp 534 508
imp 737 7
imp 738 7
imp 297 739
imp 740 7
imp 741 7
all 742
imp 743 7
imp 744 7
all 745
imp 746 7
imp 747 7
all 748
imp 749 7
imp 534 664
imp 751 7
imp 752 7
imp 297 753
imp 754 7
imp 755 7
all 756
imp 757 7
imp 758 7
all 759
imp 760 7
imp 761 7
all 762
imp 763 7
= 57 2
imp 764 765
imp 750 766
all 767
all 768
all 769
all 770
imp 771 7
imp 736 772
imp 773 7
imp 774 7
imp 705 775
imp 776 7
imp 777 7
imp 620 778
imp 779 7
imp 780 7
imp 617 781
imp 782 7
imp 783 7
imp 600 784
imp 785 7
imp 786 7
imp 464 787
imp 788 7
imp 789 7
imp 364 790
imp 791 7
+ 27 2
= 793 4
imp 794 7
all 795
imp 796 7
+ 20 2
= 798 4
imp 799 7
all 800
imp 801 7
s 101
+ 803 2
= 804 300
imp 805 7
all 806
imp 807 7
+ 305 101
= 11 809
imp 810 7
all 811
imp 812 7
imp 813 7
imp 808 814
imp 815 7
= 167 315
imp 817 7
all 818
imp 819 7
+ 320 27
= 11 821
imp 822 7
all 823
imp 824 7
imp 825 7
imp 820 826
imp 827 7
= 480 332
imp 829 7
all 830
imp 831 7
+ 337 20
= 11 833
imp 834 7
all 835
imp 836 7
imp 837 7
imp 832 838
imp 839 7
imp 840 7
imp 828 841
imp 842 7
imp 843 7
imp 816 844
imp 845 7
imp 846 7
imp 297 847
imp 848 7
imp 849 7
all 850
imp 851 7
imp 852 7
all 853
imp 854 7
imp 855 7
all 856
imp 857 7
s 168
+ 859 2
= 860 300
imp 861 7
all 862
imp 863 7
+ 305 168
= 11 865
imp 866 7
all 867
imp 868 7
imp 869 7
imp 864 870
imp 871 7
imp 872 508
imp 873 7
imp 874 7
imp 297 875
imp 876 7
imp 877 7
all 878
imp 879 7
imp 880 7
all 881
imp 882 7
imp 883 7
all 884
imp 885 7
+ 94 16
s 887
+ 888 2
= 889 300
imp 890 7
all 891
imp 892 7
+ 305 887
= 11 894
imp 895 7
all 896
imp 897 7
imp 898 7
imp 893 899
imp 900 7
imp 828 401
imp 902 7
imp 903 7
imp 901 904
imp 905 7
imp 906 7
imp 297 907
imp 908 7
imp 909 7
all 910
imp 911 7
imp 912 7
all 913
imp 914 7
imp 915 7
all 916
imp 917 7
= 39 57
imp 919 7
all 920
imp 921 7
imp 918 922
imp 886 923
imp 858 924
imp 802 925
imp 797 926
all 927
all 928
all 929
all 930
all 931
all 932
all 933
+ 27 17
s 935
+ 936 2
= 937 300
imp 938 7
all 939
imp 940 7
+ 305 935
= 11 942
imp 943 7
all 944
imp 945 7
imp 946 7
imp 941 947
imp 948 7
imp 949 664
imp 950 7
imp 951 7
imp 297 952
imp 953 7
imp 954 7
all 955
imp 956 7
imp 957 7
all 958
imp 959 7
imp 960 7
all 961
imp 962 7
* 38 38
+ 964 2
= 965 57
imp 966 7
all 967
imp 968 7
imp 963 969
imp 750 970
all 971
all 972
all 973
all 974
* 479 479
s 976
+ 977 2
= 978 315
imp 979 7
all 980
imp 981 7
+ 320 976
= 11 983
imp 984 7
all 985
imp 986 7
imp 987 7
imp 982 988
imp 989 7
imp 990 505
imp 991 7
imp 992 7
imp 534 993
imp 994 7
imp 995 7
imp 297 996
imp 997 7
imp 998 7
all 999
imp 1000 7
imp 1001 7
all 1002
imp 1003 7
imp 1004 7
all 1005
imp 1006 7
s 17
+ 27 1008
s 1009
+ 1010 2
= 1011 300
imp 1012 7
all 1013
imp 1014 7
+ 305 1009
= 11 1016
imp 1017 7
all 1018
imp 1019 7
imp 1020 7
imp 1015 1021
imp 1022 7
imp 1023 664
imp 1024 7
imp 1025 7
imp 297 1026
imp 1027 7
imp 1028 7
all 1029
imp 1030 7
imp 1031 7
all 1032
imp 1033 7
imp 1034 7
all 1035
imp 1036 7
imp 1037 922
imp 1007 1038
all 1039
all 1040
all 1041
all 1042
imp 1043 7
imp 975 1044
imp 1045 7
imp 1046 7
imp 934 1047
imp 1048 7
imp 1049 7
imp 792 1050
imp 1051 7"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
s 5
+ 6 1
+ 5 1
s 8
= 7 9
all 10
all 11
+ 1 5
= 8 13
all 14
all 15
v n2
+ 17 5
+ 18 1
+ 17 8
= 19 20
all 21
all 22
all 23
+ 17 1
+ 25 5
= 19 26
all 27
all 28
all 29
+ 5 25
= 20 31
all 32
all 33
all 34
= 25 8
= 17 5
imp 36 37
all 38
all 39
all 40
+ 1 17
= 42 13
imp 43 37
all 44
all 45
all 46
* 0 1
= 48 0
all 49
s 0
* 1 51
= 52 1
all 53
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
s 112
= 7 222
imp 223 89
all 224
imp 225 89
* 222 1
+ 227 5
= 228 17
imp 229 89
all 230
imp 231 89
imp 232 89
imp 226 233
imp 234 89
imp 235 89
all 236
imp 237 89
all 238
all 239
* 168 112
s 241
= 7 242
imp 243 89
all 244
imp 245 89
* 242 1
+ 247 5
= 248 127
imp 249 89
all 250
imp 251 89
imp 252 89
imp 246 253
imp 254 89
* 1 242
+ 256 5
= 127 257
imp 258 89
all 259
imp 260 89
imp 261 89
imp 246 262
imp 263 89
imp 255 264
all 265
all 266
all 267
all 268
imp 264 89
all 270
imp 271 89
all 272
all 273
all 274
= 216 17
imp 276 89
all 277
imp 278 89
= 216 5
imp 280 89
all 281
imp 282 89
= 216 69
imp 284 89
all 285
imp 286 89
imp 283 287
imp 279 288
all 289
all 290
* 112 1
= 292 17
imp 293 89
all 294
imp 295 89
= 292 69
imp 297 89
all 298
imp 299 89
imp 296 300
all 301
all 302
all 303
imp 173 108
all 305
all 306
= 25 69
imp 308 89
all 309
imp 310 89
imp 283 311
all 312
all 313
= 8 112
imp 315 89
all 316
imp 317 89
= 59 17
imp 319 89
all 320
imp 321 89
imp 318 322
imp 283 323
all 324
imp 121 89
imp 325 326
imp 327 89
imp 328 89
imp 283 329
imp 330 89
imp 331 89
all 332
imp 333 89
all 334
all 335
imp 283 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 283 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 283 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 222 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 283 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 222 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 279 440
all 441
all 442
s 227
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 222
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 318 497
imp 283 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 318 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 264 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 222
imp 583 89
all 584
imp 585 89
+ 227 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 228 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 226 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 264 255
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 325 658
imp 283 659
all 660
all 661
all 662
all 663
+ 222 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 264
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
= 562 112
imp 717 89
all 718
imp 719 89
s 133
+ 721 1
= 722 135
imp 723 89
all 724
imp 725 89
imp 108 726
imp 720 727
all 728
all 729
all 730
all 731
* 168 690
s 733
= 7 734
imp 735 89
all 736
imp 737 89
v n9
* 1 734
+ 740 5
= 739 741
imp 742 89
all 743
imp 744 89
imp 745 89
imp 738 746
imp 747 89
imp 748 528
imp 511 749
all 750
all 751
= 169 112
imp 753 89
all 754
imp 755 89
= 364 643
imp 757 89
all 758
imp 759 89
imp 760 89
imp 641 761
imp 762 89
imp 763 528
imp 756 764
imp 752 765
all 766
all 767
all 768
all 769
all 770
all 771
all 772
imp 186 89
imp 774 204
all 775
all 776
s 135
+ 778 1
= 779 18
imp 780 89
all 781
imp 782 89
= 665 17
imp 784 89
all 785
imp 786 89
imp 783 787
all 788
all 789
all 790
s 51
+ 792 1
* 51 5
s 794
= 793 795
imp 796 89
all 797
imp 798 89
* 1 795
+ 800 51
= 17 801
imp 802 89
all 803
imp 804 89
imp 805 89
imp 799 806
imp 807 89
= 169 0
imp 809 89
all 810
imp 811 89
* 5 512
s 813
+ 814 1
s 168
* 816 112
s 817
= 815 818
imp 819 89
all 820
imp 821 89
* 1 818
+ 823 813
= 127 824
imp 825 89
all 826
imp 827 89
imp 828 89
imp 822 829
imp 830 89
imp 264 831
imp 812 832
all 833
all 834
= 665 795
imp 836 89
all 837
imp 838 89
+ 800 112
= 17 840
imp 841 89
all 842
imp 843 89
imp 844 89
imp 839 845
imp 846 89
imp 847 89
imp 835 848
imp 849 89
imp 850 89
imp 808 851
imp 852 89
imp 853 89
all 854
imp 855 89
imp 856 89
all 857
imp 858 89
= 1 51
imp 859 860
all 861
all 862
s 512
= 169 864
imp 865 89
all 866
imp 867 89
* 5 519
s 869
+ 870 1
= 871 818
imp 872 89
all 873
imp 874 89
+ 823 869
= 127 876
imp 877 89
all 878
imp 879 89
imp 880 89
imp 875 881
imp 882 89
imp 264 883
imp 868 884
all 885
all 886
s 561
* 888 5
s 889
= 665 890
imp 891 89
all 892
imp 893 89
* 1 890
+ 895 112
= 17 896
imp 897 89
all 898
imp 899 89
imp 900 89
imp 894 901
imp 902 89
imp 903 89
imp 887 904
imp 905 89
imp 906 89
imp 808 907
imp 908 89
imp 909 89
all 910
imp 911 89
imp 912 89
all 913
imp 914 89
= 169 519
imp 916 89
all 917
imp 918 89
* 5 690
s 920
+ 921 1
= 922 818
imp 923 89
all 924
imp 925 89
+ 823 920
= 127 927
imp 928 89
all 929
imp 930 89
imp 931 89
imp 926 932
imp 933 89
imp 264 934
imp 919 935
all 936
all 937
* 563 5
s 939
= 665 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 112
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
imp 953 89
imp 938 954
imp 955 89
imp 956 89
imp 808 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
* 1 112
= 5 966
imp 967 89
imp 965 968
imp 969 89
imp 970 89
all 971
imp 972 89
imp 915 973
all 974
all 975
all 976
= 562 940
imp 978 89
all 979
imp 980 89
+ 945 127
= 17 982
imp 983 89
all 984
imp 985 89
imp 986 89
imp 981 987
imp 988 89
imp 989 89
imp 938 990
imp 991 89
imp 992 89
imp 808 993
imp 994 89
imp 995 89
all 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 965 104
imp 1001 1002
all 1003
all 1004
all 1005
all 1006
imp 683 884
all 1008
all 1009
imp 679 89
imp 1010 1011
imp 1012 89
imp 1013 89
imp 808 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
* 112 364
s 1023
+ 1024 1
= 1025 890
imp 1026 89
all 1027
imp 1028 89
+ 895 1023
= 17 1030
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
imp 1029 1035
imp 1036 89
imp 1037 89
imp 887 1038
imp 1039 89
imp 1040 89
imp 808 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 1022 1049
all 1050
all 1051
all 1052
* 5 364
s 1054
+ 1055 1
= 1056 818
imp 1057 89
all 1058
imp 1059 89
+ 823 1054
= 127 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
imp 264 1068
imp 812 1069
all 1070
all 1071
imp 808 89
imp 1072 1073
imp 1074 89
imp 1075 89
imp 808 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
all 1084
imp 1022 89
all 1086
imp 1087 89
all 1088
all 1089
s 519
= 169 1091
imp 1092 89
all 1093
imp 1094 89
imp 1095 935
all 1096
all 1097
s 563
* 1099 5
s 1100
= 665 1101
imp 1102 89
all 1103
imp 1104 89
* 1 1101
+ 1106 112
= 17 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1105 1112
imp 1113 89
imp 1114 89
imp 1098 1115
imp 1116 89
imp 1117 89
imp 808 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
* 5 112
= 1 1127
imp 1126 1128
imp 1001 1129
all 1130
all 1131
all 1132
all 1133
s 146
+ 1135 1
= 1136 148
imp 1137 89
all 1138
imp 1139 89
imp 108 1140
imp 279 1141
imp 720 1142
all 1143
all 1144
all 1145
all 1146
* 168 739
s 1148
= 7 1149
imp 1150 89
all 1151
imp 1152 89
v n10
* 1 1149
+ 1155 5
= 1154 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1153 1161
imp 1162 89
imp 1163 264
imp 683 1164
all 1165
all 1166
+ 512 17
s 1168
* 1169 112
s 1170
= 7 1171
imp 1172 89
all 1173
imp 1174 89
* 1 1171
+ 1176 5
= 127 1177
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
imp 1175 1182
imp 1183 89
imp 699 1184
imp 511 1185
all 1186
all 1187
imp 1188 89
imp 1167 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
all 1197
all 1198
all 1199
all 1200
all 1201
all 1202
s 792
* 1204 519
= 169 1205
imp 1206 89
all 1207
imp 1208 89
* 168 1154
s 1210
= 7 1211
imp 1212 89
all 1213
imp 1214 89
v n11
* 1 1211
+ 1217 5
= 1216 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
imp 1215 1223
imp 1224 89
imp 1225 748
imp 1209 1226
all 1227
all 1228
= 562 364
imp 1230 89
all 1231
imp 1232 89
* 1204 127
s 1234
* 1235 690
s 1236
= 665 1237
imp 1238 89
all 1239
imp 1240 89
* 1 1237
+ 1242 112
= 739 1243
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
imp 1241 1248
imp 1249 89
+ 1234 51
s 1251
* 1252 690
s 1253
= 169 1254
imp 1255 89
all 1256
imp 1257 89
* 1 1254
+ 1259 17
= 739 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 1258 1265
imp 1266 89
+ 1234 792
s 1268
* 1269 690
s 1270
= 7 1271
imp 1272 89
all 1273
imp 1274 89
* 1 1271
+ 1276 5
= 739 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
imp 1275 1282
imp 1283 89
imp 1284 89
imp 1267 1285
imp 1286 89
imp 1287 89
imp 1250 1288
imp 1289 89
* 1235 512
s 1291
= 665 1292
imp 1293 89
all 1294
imp 1295 89
* 1 1292
+ 1297 112
= 519 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 1296 1303
imp 1304 89
* 1252 512
s 1306
= 169 1307
imp 1308 89
all 1309
imp 1310 89
* 1 1307
+ 1312 17
= 519 1313
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
imp 1311 1318
imp 1319 89
* 1269 512
s 1321
= 7 1322
imp 1323 89
all 1324
imp 1325 89
* 1 1322
+ 1327 5
= 519 1328
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 1326 1333
imp 1334 89
imp 1335 89
imp 1320 1336
imp 1337 89
imp 1338 89
imp 1305 1339
imp 1340 89
imp 1290 1341
imp 1233 1342
imp 1229 1343
all 1344
all 1345
all 1346
all 1347
all 1348
all 1349
all 1350
all 1351
all 1352
imp 1341 1290
imp 1233 1354
imp 1229 1355
all 1356
all 1357
all 1358
all 1359
all 1360
all 1361
all 1362
all 1363
all 1364
* 1204 690
= 169 1366
imp 1367 89
all 1368
imp 1369 89
imp 1370 1164
all 1371
all 1372
+ 563 1
* 1204 512
s 1375
* 1376 5
s 1377
= 1374 1378
imp 1379 89
all 1380
imp 1381 89
* 1 1378
+ 1383 364
= 17 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1382 1389
imp 1390 89
+ 1375 51
s 1392
* 1393 5
s 1394
= 562 1395
imp 1396 89
all 1397
imp 1398 89
* 1 1395
+ 1400 127
= 17 1401
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
imp 1399 1406
imp 1407 89
+ 1375 792
s 1409
* 1410 5
s 1411
= 665 1412
imp 1413 89
all 1414
imp 1415 89
* 1 1412
+ 1417 112
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1416 1423
imp 1424 89
imp 1425 89
imp 1408 1426
imp 1427 89
imp 1428 89
imp 1391 1429
imp 1430 89
imp 1431 89
imp 1373 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
all 1440
all 1441
all 1442
all 1443
all 1444
all 1445
* 168 1216
s 1447
= 7 1448
imp 1449 89
all 1450
imp 1451 89
v n12
* 1 1448
+ 1454 5
= 1453 1455
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
imp 1452 1460
imp 1461 89
+ 1366 17
s 1463
* 1464 739
s 1465
= 7 1466
imp 1467 89
all 1468
imp 1469 89
* 1 1466
+ 1471 5
= 1154 1472
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
imp 1470 1477
imp 1478 89
imp 1462 1479
imp 1209 1480
all 1481
all 1482
* 1235 739
s 1484
= 665 1485
imp 1486 89
all 1487
imp 1488 89
* 1 1485
+ 1490 112
= 1154 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 1489 1496
imp 1497 89
* 1252 739
s 1499
= 169 1500
imp 1501 89
all 1502
imp 1503 89
* 1 1500
+ 1505 17
= 1154 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1504 1511
imp 1512 89
* 1269 739
s 1514
= 7 1515
imp 1516 89
all 1517
imp 1518 89
* 1 1515
+ 1520 5
= 1154 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1519 1526
imp 1527 89
imp 1528 89
imp 1513 1529
imp 1530 89
imp 1531 89
imp 1498 1532
imp 1533 89
+ 512 127
* 1204 1535
s 1536
* 1537 519
s 1538
= 665 1539
imp 1540 89
all 1541
imp 1542 89
* 1 1539
+ 1544 112
= 690 1545
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
imp 1543 1550
imp 1551 89
+ 1536 51
s 1553
* 1554 519
s 1555
= 169 1556
imp 1557 89
all 1558
imp 1559 89
* 1 1556
+ 1561 17
= 690 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1560 1567
imp 1568 89
+ 1536 792
s 1570
* 1571 519
s 1572
= 7 1573
imp 1574 89
all 1575
imp 1576 89
* 1 1573
+ 1578 5
= 690 1579
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 1577 1584
imp 1585 89
imp 1586 89
imp 1569 1587
imp 1588 89
imp 1589 89
imp 1552 1590
imp 1591 89
imp 1534 1592
imp 1233 1593
imp 1483 1594
all 1595
all 1596
all 1597
all 1598
all 1599
all 1600
all 1601
all 1602
all 1603
all 1604
imp 1592 1534
imp 1233 1606
imp 1483 1607
all 1608
all 1609
all 1610
all 1611
all 1612
all 1613
all 1614
all 1615
all 1616
all 1617
+ 864 1
s 1205
* 1620 690
s 1621
= 1619 1622
imp 1623 89
all 1624
imp 1625 89
* 1 1622
+ 1627 512
= 739 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1626 1633
imp 1634 89
+ 1205 51
s 1636
* 1637 690
s 1638
= 1374 1639
imp 1640 89
all 1641
imp 1642 89
* 1 1639
+ 1644 364
= 739 1645
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1643 1650
imp 1651 89
+ 1205 792
s 1653
* 1654 690
s 1655
= 562 1656
imp 1657 89
all 1658
imp 1659 89
* 1 1656
+ 1661 127
= 739 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
imp 1660 1667
imp 1668 89
imp 1669 89
imp 1652 1670
imp 1671 89
imp 1672 89
imp 1635 1673
imp 1674 89
= 665 1622
imp 1676 89
all 1677
imp 1678 89
+ 1627 112
= 739 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 1679 1685
imp 1686 89
= 169 1639
imp 1688 89
all 1689
imp 1690 89
+ 1644 17
= 739 1692
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
imp 1691 1697
imp 1698 89
= 7 1656
imp 1700 89
all 1701
imp 1702 89
+ 1661 5
= 739 1704
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
imp 1703 1709
imp 1710 89
imp 1711 89
imp 1699 1712
imp 1713 89
imp 1714 89
imp 1687 1715
imp 1716 89
= 364 17
= 127 5
= 112 1
imp 1720 89
imp 1719 1721
imp 1722 89
imp 1723 89
imp 1718 1724
imp 1725 89
imp 1717 1726
imp 1675 1727
all 1728
all 1729
all 1730
all 1731
all 1732
all 1733
all 1734
all 1735
all 1736
= 6 193
imp 1738 104
all 1739
all 1740
= 128 364
imp 1742 89
all 1743
imp 1744 89
= 7 364
imp 1746 89
all 1747
imp 1748 89
* 1204 5
s 1750
* 1751 739
s 1752
= 562 1753
imp 1754 89
all 1755
imp 1756 89
* 1 1753
+ 1758 127
= 1154 1759
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
imp 1757 1764
imp 1765 89
+ 1750 51
s 1767
* 1768 739
s 1769
= 665 1770
imp 1771 89
all 1772
imp 1773 89
* 1 1770
+ 1775 112
= 1154 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1774 1781
imp 1782 89
+ 1750 792
s 1784
* 1785 739
s 1786
= 169 1787
imp 1788 89
all 1789
imp 1790 89
* 1 1787
+ 1792 17
= 1154 1793
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 1791 1798
imp 1799 89
imp 1800 89
imp 1783 1801
imp 1802 89
imp 1803 89
imp 1766 1804
imp 1805 89
imp 1806 89
imp 1749 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
* 1751 519
s 1813
= 562 1814
imp 1815 89
all 1816
imp 1817 89
* 1 1814
+ 1819 127
= 690 1820
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
imp 1818 1825
imp 1826 89
* 1768 519
s 1828
= 665 1829
imp 1830 89
all 1831
imp 1832 89
* 1 1829
+ 1834 112
= 690 1835
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 1833 1840
imp 1841 89
* 1785 519
s 1843
= 169 1844
imp 1845 89
all 1846
imp 1847 89
* 1 1844
+ 1849 17
= 690 1850
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
imp 1848 1855
imp 1856 89
imp 1857 89
imp 1842 1858
imp 1859 89
imp 1860 89
imp 1827 1861
imp 1862 89
imp 1863 89
imp 1749 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1812 1869
imp 1745 1870
imp 1229 1871
all 1872
all 1873
all 1874
all 1875
all 1876
all 1877
all 1878
all 1879
all 1880
* 1751 1154
s 1882
= 562 1883
imp 1884 89
all 1885
imp 1886 89
* 1 1883
+ 1888 127
= 1216 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1887 1894
imp 1895 89
* 1768 1154
s 1897
= 665 1898
imp 1899 89
all 1900
imp 1901 89
* 1 1898
+ 1903 112
= 1216 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 1902 1909
imp 1910 89
* 1785 1154
s 1912
= 169 1913
imp 1914 89
all 1915
imp 1916 89
* 1 1913
+ 1918 17
= 1216 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1917 1924
imp 1925 89
imp 1926 89
imp 1911 1927
imp 1928 89
imp 1929 89
imp 1896 1930
imp 1931 89
imp 1932 89
imp 1749 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
+ 519 364
= 7 1939
imp 1940 89
all 1941
imp 1942 89
* 1751 690
s 1944
= 562 1945
imp 1946 89
all 1947
imp 1948 89
* 1 1945
+ 1950 127
= 739 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1949 1956
imp 1957 89
* 1768 690
s 1959
= 665 1960
imp 1961 89
all 1962
imp 1963 89
* 1 1960
+ 1965 112
= 739 1966
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 1964 1971
imp 1972 89
* 1785 690
s 1974
= 169 1975
imp 1976 89
all 1977
imp 1978 89
* 1 1975
+ 1980 17
= 739 1981
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 1979 1986
imp 1987 89
imp 1988 89
imp 1973 1989
imp 1990 89
imp 1991 89
imp 1958 1992
imp 1993 89
imp 1994 89
imp 1943 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 1938 2000
imp 1745 2001
imp 1483 2002
all 2003
all 2004
all 2005
all 2006
all 2007
all 2008
all 2009
all 2010
all 2011
all 2012
= 17 0
= 1 6
imp 2014 2015
= 112 193
= 7 512
imp 2018 89
all 2019
imp 2020 89
= 169 1883
imp 2022 89
all 2023
imp 2024 89
+ 1888 17
= 1216 2026
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
imp 2025 2031
imp 2032 89
= 793 1898
imp 2034 89
all 2035
imp 2036 89
+ 1903 51
= 1216 2038
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 2037 2043
imp 2044 89
= 665 1913
imp 2046 89
all 2047
imp 2048 89
+ 1918 112
= 1216 2050
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
imp 2049 2055
imp 2056 89
imp 2057 89
imp 2045 2058
imp 2059 89
imp 2060 89
imp 2033 2061
imp 2062 89
imp 2063 89
imp 2021 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2014 2069
imp 2017 2070
all 2071
= 127 6
= 7 690
imp 2074 89
all 2075
imp 2076 89
+ 1091 1
* 1751 1453
s 2079
= 2078 2080
imp 2081 89
all 2082
imp 2083 89
v n13
* 1 2080
+ 2086 519
= 2085 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2084 2092
imp 2093 89
* 1768 1453
s 2095
= 665 2096
imp 2097 89
all 2098
imp 2099 89
* 1 2096
+ 2101 112
= 2085 2102
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
imp 2100 2107
imp 2108 89
* 1785 1453
s 2110
= 169 2111
imp 2112 89
all 2113
imp 2114 89
* 1 2111
+ 2116 17
= 2085 2117
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 2115 2122
imp 2123 89
imp 2124 89
imp 2109 2125
imp 2126 89
imp 2127 89
imp 2094 2128
imp 2129 89
imp 2130 89
imp 2077 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
= 562 2080
imp 2137 89
all 2138
imp 2139 89
+ 2086 127
= 2085 2141
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
imp 2140 2146
imp 2147 89
= 169 2096
imp 2149 89
all 2150
imp 2151 89
+ 2101 17
= 2085 2153
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
imp 2152 2158
imp 2159 89
= 1374 2111
imp 2161 89
all 2162
imp 2163 89
+ 2116 364
= 2085 2165
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
imp 2164 2170
imp 2171 89
imp 2172 89
imp 2160 2173
imp 2174 89
imp 2175 89
imp 2148 2176
imp 2177 89
imp 2178 89
imp 2077 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 2136 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2017 2190
imp 2073 2191
all 2192
all 2193
imp 2194 89
imp 2072 2195
imp 2196 89
imp 2197 89
imp 2016 2198
imp 2199 89
= 169 1945
imp 2201 89
all 2202
imp 2203 89
+ 1950 17
= 739 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2204 2210
imp 2211 89
= 793 1960
imp 2213 89
all 2214
imp 2215 89
+ 1965 51
= 739 2217
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
imp 2216 2222
imp 2223 89
= 665 1975
imp 2225 89
all 2226
imp 2227 89
+ 1980 112
= 739 2229
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 2228 2234
imp 2235 89
imp 2236 89
imp 2224 2237
imp 2238 89
imp 2239 89
imp 2212 2240
imp 2241 89
imp 2242 89
imp 2021 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2014 2248
imp 2017 2249
all 2250
= 2078 1883
imp 2252 89
all 2253
imp 2254 89
+ 1888 519
= 1216 2256
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 2255 2261
imp 2262 89
imp 2263 1930
imp 2264 89
imp 2265 89
imp 2077 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
= 169 1898
imp 2272 89
all 2273
imp 2274 89
+ 1903 17
= 1216 2276
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
imp 2275 2281
imp 2282 89
= 1374 1913
imp 2284 89
all 2285
imp 2286 89
+ 1918 364
= 1216 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 2287 2293
imp 2294 89
imp 2295 89
imp 2283 2296
imp 2297 89
imp 2298 89
imp 1896 2299
imp 2300 89
imp 2301 89
imp 2077 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
imp 2271 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2017 2313
imp 2073 2314
all 2315
all 2316
imp 2317 89
imp 2251 2318
imp 2319 89
imp 2320 89
imp 2016 2321
imp 2322 89
imp 2200 2323
imp 1745 2324
imp 1229 2325
all 2326
all 2327
all 2328
all 2329
all 2330
all 2331
all 2332
all 2333
all 2334
* 1751 1216
s 2336
= 169 2337
imp 2338 89
all 2339
imp 2340 89
* 1 2337
+ 2342 17
= 1453 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2341 2348
imp 2349 89
* 1768 1216
s 2351
= 793 2352
imp 2353 89
all 2354
imp 2355 89
* 1 2352
+ 2357 51
= 1453 2358
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 2356 2363
imp 2364 89
* 1785 1216
s 2366
= 665 2367
imp 2368 89
all 2369
imp 2370 89
* 1 2367
+ 2372 112
= 1453 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
imp 2371 2378
imp 2379 89
imp 2380 89
imp 2365 2381
imp 2382 89
imp 2383 89
imp 2350 2384
imp 2385 89
imp 2386 89
imp 2021 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2014 2392
imp 2017 2393
all 2394
* 1751 2085
s 2396
= 2078 2397
imp 2398 89
all 2399
imp 2400 89
v n14
* 1 2397
+ 2403 519
= 2402 2404
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 2401 2409
imp 2410 89
* 1768 2085
s 2412
= 665 2413
imp 2414 89
all 2415
imp 2416 89
* 1 2413
+ 2418 112
= 2402 2419
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
imp 2417 2424
imp 2425 89
* 1785 2085
s 2427
= 169 2428
imp 2429 89
all 2430
imp 2431 89
* 1 2428
+ 2433 17
= 2402 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2432 2439
imp 2440 89
imp 2441 89
imp 2426 2442
imp 2443 89
imp 2444 89
imp 2411 2445
imp 2446 89
imp 2447 89
imp 2077 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
= 562 2397
imp 2454 89
all 2455
imp 2456 89
+ 2403 127
= 2402 2458
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
imp 2457 2463
imp 2464 89
= 169 2413
imp 2466 89
all 2467
imp 2468 89
+ 2418 17
= 2402 2470
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
imp 2469 2475
imp 2476 89
= 1374 2428
imp 2478 89
all 2479
imp 2480 89
+ 2433 364
= 2402 2482
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 2481 2487
imp 2488 89
imp 2489 89
imp 2477 2490
imp 2491 89
imp 2492 89
imp 2465 2493
imp 2494 89
imp 2495 89
imp 2077 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 2453 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2017 2507
imp 2073 2508
all 2509
all 2510
imp 2511 89
imp 2395 2512
imp 2513 89
imp 2514 89
imp 2016 2515
imp 2516 89
+ 690 512
= 7 2518
imp 2519 89
all 2520
imp 2521 89
= 169 1753
imp 2523 89
all 2524
imp 2525 89
+ 1758 17
= 1154 2527
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
imp 2526 2532
imp 2533 89
= 793 1770
imp 2535 89
all 2536
imp 2537 89
+ 1775 51
= 1154 2539
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
imp 2538 2544
imp 2545 89
= 665 1787
imp 2547 89
all 2548
imp 2549 89
+ 1792 112
= 1154 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2550 2556
imp 2557 89
imp 2558 89
imp 2546 2559
imp 2560 89
imp 2561 89
imp 2534 2562
imp 2563 89
imp 2564 89
imp 2522 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2014 2570
imp 2017 2571
all 2572
+ 1154 690
= 7 2574
imp 2575 89
all 2576
imp 2577 89
= 2078 2337
imp 2579 89
all 2580
imp 2581 89
+ 2342 519
= 1453 2583
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 2582 2588
imp 2589 89
= 665 2352
imp 2591 89
all 2592
imp 2593 89
+ 2357 112
= 1453 2595
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
imp 2594 2600
imp 2601 89
= 169 2367
imp 2603 89
all 2604
imp 2605 89
+ 2372 17
= 1453 2607
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
imp 2606 2612
imp 2613 89
imp 2614 89
imp 2602 2615
imp 2616 89
imp 2617 89
imp 2590 2618
imp 2619 89
imp 2620 89
imp 2578 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
= 562 2337
imp 2627 89
all 2628
imp 2629 89
+ 2342 127
= 1453 2631
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
imp 2630 2636
imp 2637 89
= 169 2352
imp 2639 89
all 2640
imp 2641 89
+ 2357 17
= 1453 2643
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
imp 2642 2648
imp 2649 89
= 1374 2367
imp 2651 89
all 2652
imp 2653 89
+ 2372 364
= 1453 2655
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 2654 2660
imp 2661 89
imp 2662 89
imp 2650 2663
imp 2664 89
imp 2665 89
imp 2638 2666
imp 2667 89
imp 2668 89
imp 2578 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2626 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2017 2680
imp 2073 2681
all 2682
all 2683
imp 2684 89
imp 2573 2685
imp 2686 89
imp 2687 89
imp 2016 2688
imp 2689 89
imp 2517 2690
imp 1745 2691
imp 1483 2692
all 2693
all 2694
all 2695
all 2696
all 2697
all 2698
all 2699
all 2700
all 2701
all 2702
* 1204 112
= 169 2704
imp 2705 89
all 2706
imp 2707 89
imp 528 763
imp 2708 2709
all 2710
all 2711
imp 1290 2200
imp 1233 2713
all 2714
all 2715
all 2716
all 2717
imp 1341 2323
imp 1233 2719
all 2720
all 2721
all 2722
all 2723
imp 2718 2724
imp 2712 2725
all 2726
all 2727
all 2728
all 2729
all 2730
= 169 1234
imp 2732 89
all 2733
imp 2734 89
= 7 381
imp 2736 89
all 2737
imp 2738 89
* 1 381
+ 2740 5
= 512 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
imp 2739 2746
imp 2747 89
imp 1163 2748
imp 2735 2749
all 2750
all 2751
+ 1234 17
s 2753
* 2754 364
s 2755
= 7 2756
imp 2757 89
all 2758
imp 2759 89
* 1 2756
+ 2761 5
= 512 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2760 2767
imp 2768 89
imp 699 2769
imp 2708 2770
all 2771
all 2772
= 562 512
imp 2774 89
all 2775
imp 2776 89
* 1235 1216
s 2778
= 665 2779
imp 2780 89
all 2781
imp 2782 89
* 1 2779
+ 2784 112
= 1453 2785
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
imp 2783 2790
imp 2791 89
* 1252 1216
s 2793
= 169 2794
imp 2795 89
all 2796
imp 2797 89
* 1 2794
+ 2799 17
= 1453 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 2798 2805
imp 2806 89
* 1269 1216
s 2808
= 7 2809
imp 2810 89
all 2811
imp 2812 89
* 1 2809
+ 2814 5
= 1453 2815
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 2813 2820
imp 2821 89
imp 2822 89
imp 2807 2823
imp 2824 89
imp 2825 89
imp 2792 2826
imp 2827 89
= 169 2397
imp 2829 89
all 2830
imp 2831 89
+ 2403 17
= 2402 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2832 2838
imp 2839 89
= 793 2413
imp 2841 89
all 2842
imp 2843 89
+ 2418 51
= 2402 2845
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
imp 2844 2850
imp 2851 89
= 665 2428
imp 2853 89
all 2854
imp 2855 89
+ 2433 112
= 2402 2857
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
imp 2856 2862
imp 2863 89
imp 2864 89
imp 2852 2865
imp 2866 89
imp 2867 89
imp 2840 2868
imp 2869 89
imp 2870 89
imp 2021 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2014 2876
imp 2017 2877
all 2878
v n15
* 1751 2880
s 2881
= 2078 2882
imp 2883 89
all 2884
imp 2885 89
v n16
* 1 2882
+ 2888 519
= 2887 2889
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 2886 2894
imp 2895 89
* 1768 2880
s 2897
= 665 2898
imp 2899 89
all 2900
imp 2901 89
* 1 2898
+ 2903 112
= 2887 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2902 2909
imp 2910 89
* 1785 2880
s 2912
= 169 2913
imp 2914 89
all 2915
imp 2916 89
* 1 2913
+ 2918 17
= 2887 2919
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
imp 2917 2924
imp 2925 89
imp 2926 89
imp 2911 2927
imp 2928 89
imp 2929 89
imp 2896 2930
imp 2931 89
imp 2932 89
imp 2077 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
= 562 2882
imp 2939 89
all 2940
imp 2941 89
+ 2888 127
= 2887 2943
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 2942 2948
imp 2949 89
= 169 2898
imp 2951 89
all 2952
imp 2953 89
+ 2903 17
= 2887 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2954 2960
imp 2961 89
= 1374 2913
imp 2963 89
all 2964
imp 2965 89
+ 2918 364
= 2887 2967
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
imp 2966 2972
imp 2973 89
imp 2974 89
imp 2962 2975
imp 2976 89
imp 2977 89
imp 2950 2978
imp 2979 89
imp 2980 89
imp 2077 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 2938 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2017 2992
imp 2073 2993
all 2994
all 2995
imp 2996 89
imp 2879 2997
imp 2998 89
imp 2999 89
imp 2016 3000
imp 3001 89
imp 2828 3002
imp 2777 3003
all 3004
all 3005
all 3006
all 3007
imp 1534 2517
imp 1233 3009
all 3010
all 3011
all 3012
all 3013
+ 512 364
= 562 3015
imp 3016 89
all 3017
imp 3018 89
* 1235 519
s 3020
= 665 3021
imp 3022 89
all 3023
imp 3024 89
* 1 3021
+ 3026 112
= 690 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
imp 3025 3032
imp 3033 89
* 1252 519
s 3035
= 169 3036
imp 3037 89
all 3038
imp 3039 89
* 1 3036
+ 3041 17
= 690 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 3040 3047
imp 3048 89
* 1269 519
s 3050
= 7 3051
imp 3052 89
all 3053
imp 3054 89
* 1 3051
+ 3056 5
= 690 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 3055 3062
imp 3063 89
imp 3064 89
imp 3049 3065
imp 3066 89
imp 3067 89
imp 3034 3068
imp 3069 89
imp 2021 2565
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 2014 3075
imp 2017 3076
all 3077
imp 2077 2621
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 2077 2669
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 3083 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 2017 3094
imp 2073 3095
all 3096
all 3097
imp 3098 89
imp 3078 3099
imp 3100 89
imp 3101 89
imp 2016 3102
imp 3103 89
imp 3070 3104
imp 3019 3105
all 3106
all 3107
all 3108
all 3109
imp 3014 3110
imp 3008 3111
imp 2773 3112
imp 2752 3113
all 3114
all 3115
all 3116
all 3117
all 3118
all 3119
all 3120
all 3121
= 169 1375
imp 3123 89
all 3124
imp 3125 89
imp 1163 699
imp 3126 3127
all 3128
all 3129
= 562 690
imp 3131 89
all 3132
imp 3133 89
imp 3134 3003
all 3135
all 3136
all 3137
all 3138
* 1235 364
s 3140
= 665 3141
imp 3142 89
all 3143
imp 3144 89
* 1 3141
+ 3146 112
= 512 3147
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
imp 3145 3152
imp 3153 89
* 1252 364
s 3155
= 169 3156
imp 3157 89
all 3158
imp 3159 89
* 1 3156
+ 3161 17
= 512 3162
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 3160 3167
imp 3168 89
* 1269 364
s 3170
= 7 3171
imp 3172 89
all 3173
imp 3174 89
* 1 3171
+ 3176 5
= 512 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3175 3182
imp 3183 89
imp 3184 89
imp 3169 3185
imp 3186 89
imp 3187 89
imp 3154 3188
imp 3189 89
= 169 1814
imp 3191 89
all 3192
imp 3193 89
+ 1819 17
= 690 3195
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
imp 3194 3200
imp 3201 89
= 793 1829
imp 3203 89
all 3204
imp 3205 89
+ 1834 51
= 690 3207
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
imp 3206 3212
imp 3213 89
= 665 1844
imp 3215 89
all 3216
imp 3217 89
+ 1849 112
= 690 3219
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
imp 3218 3224
imp 3225 89
imp 3226 89
imp 3214 3227
imp 3228 89
imp 3229 89
imp 3202 3230
imp 3231 89
imp 3232 89
imp 2021 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 2014 3238
imp 2017 3239
all 3240
= 2078 1753
imp 3242 89
all 3243
imp 3244 89
+ 1758 519
= 1154 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 3245 3251
imp 3252 89
imp 3253 1804
imp 3254 89
imp 3255 89
imp 2077 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
= 169 1770
imp 3262 89
all 3263
imp 3264 89
+ 1775 17
= 1154 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3265 3271
imp 3272 89
= 1374 1787
imp 3274 89
all 3275
imp 3276 89
+ 1792 364
= 1154 3278
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 3277 3283
imp 3284 89
imp 3285 89
imp 3273 3286
imp 3287 89
imp 3288 89
imp 1766 3289
imp 3290 89
imp 3291 89
imp 2077 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
imp 3261 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 2017 3303
imp 2073 3304
all 3305
all 3306
imp 3307 89
imp 3241 3308
imp 3309 89
imp 3310 89
imp 2016 3311
imp 3312 89
s 690
= 562 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 3009
all 3319
all 3320
all 3321
all 3322
imp 3313 3323
imp 3190 3324
imp 3139 3325
imp 3130 3326
all 3327
all 3328
all 3329
all 3330
all 3331
all 3332
all 3333
all 3334
= 562 739
imp 3336 89
all 3337
imp 3338 89
* 1235 1154
s 3340
= 665 3341
imp 3342 89
all 3343
imp 3344 89
* 1 3341
+ 3346 112
= 1216 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 3345 3352
imp 3353 89
* 1252 1154
s 3355
= 169 3356
imp 3357 89
all 3358
imp 3359 89
* 1 3356
+ 3361 17
= 1216 3362
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
imp 3360 3367
imp 3368 89
* 1269 1154
s 3370
= 7 3371
imp 3372 89
all 3373
imp 3374 89
* 1 3371
+ 3376 5
= 1216 3377
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
imp 3375 3382
imp 3383 89
imp 3384 89
imp 3369 3385
imp 3386 89
imp 3387 89
imp 3354 3388
imp 3389 89
= 169 2080
imp 3391 89
all 3392
imp 3393 89
+ 2086 17
= 2085 3395
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
imp 3394 3400
imp 3401 89
= 793 2096
imp 3403 89
all 3404
imp 3405 89
+ 2101 51
= 2085 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 3406 3412
imp 3413 89
= 665 2111
imp 3415 89
all 3416
imp 3417 89
+ 2116 112
= 2085 3419
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
imp 3418 3424
imp 3425 89
imp 3426 89
imp 3414 3427
imp 3428 89
imp 3429 89
imp 3402 3430
imp 3431 89
imp 3432 89
imp 2021 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 2014 3438
imp 2017 3439
all 3440
* 1751 2402
s 3442
= 2078 3443
imp 3444 89
all 3445
imp 3446 89
* 1 3443
+ 3448 519
= 2880 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
imp 3447 3454
imp 3455 89
* 1768 2402
s 3457
= 665 3458
imp 3459 89
all 3460
imp 3461 89
* 1 3458
+ 3463 112
= 2880 3464
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 3462 3469
imp 3470 89
* 1785 2402
s 3472
= 169 3473
imp 3474 89
all 3475
imp 3476 89
* 1 3473
+ 3478 17
= 2880 3479
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
imp 3477 3484
imp 3485 89
imp 3486 89
imp 3471 3487
imp 3488 89
imp 3489 89
imp 3456 3490
imp 3491 89
imp 3492 89
imp 2077 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
= 562 3443
imp 3499 89
all 3500
imp 3501 89
+ 3448 127
= 2880 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
imp 3502 3508
imp 3509 89
= 169 3458
imp 3511 89
all 3512
imp 3513 89
+ 3463 17
= 2880 3515
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
imp 3514 3520
imp 3521 89
= 1374 3473
imp 3523 89
all 3524
imp 3525 89
+ 3478 364
= 2880 3527
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
imp 3526 3532
imp 3533 89
imp 3534 89
imp 3522 3535
imp 3536 89
imp 3537 89
imp 3510 3538
imp 3539 89
imp 3540 89
imp 2077 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 3498 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 2017 3552
imp 2073 3553
all 3554
all 3555
imp 3556 89
imp 3441 3557
imp 3558 89
imp 3559 89
imp 2016 3560
imp 3561 89
imp 3390 3562
imp 3339 3563
all 3564
all 3565
all 3566
all 3567
imp 567 2719
all 3569
all 3570
all 3571
all 3572
* 1751 17
s 3574
= 1619 3575
imp 3576 89
all 3577
imp 3578 89
* 1 3575
+ 3580 512
= 112 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 3579 3586
imp 3587 89
* 1768 17
s 3589
= 1374 3590
imp 3591 89
all 3592
imp 3593 89
* 1 3590
+ 3595 364
= 112 3596
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
imp 3594 3601
imp 3602 89
* 1785 17
s 3604
= 562 3605
imp 3606 89
all 3607
imp 3608 89
* 1 3605
+ 3610 127
= 112 3611
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
imp 3609 3616
imp 3617 89
imp 3618 89
imp 3603 3619
imp 3620 89
imp 3621 89
imp 3588 3622
imp 3623 89
imp 3624 89
imp 3573 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 1341 3636
imp 1233 3637
imp 3568 3638
all 3639
all 3640
all 3641
all 3642
all 3643
all 3644
all 3645
= 216 3575
imp 3647 89
all 3648
imp 3649 89
+ 3580 0
= 112 3651
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
imp 3650 3656
imp 3657 89
imp 3658 3622
imp 3659 89
imp 3660 89
imp 3573 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 2015
all 3673
all 3674
+ 1099 1
= 3676 3575
imp 3677 89
all 3678
imp 3679 89
+ 3580 563
= 112 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3680 3686
imp 3687 89
= 216 3590
imp 3689 89
all 3690
imp 3691 89
+ 3595 0
= 112 3693
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
imp 3692 3698
imp 3699 89
imp 3700 3619
imp 3701 89
imp 3702 89
imp 3688 3703
imp 3704 89
imp 3705 89
imp 3573 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
= 1374 3575
imp 3718 89
all 3719
imp 3720 89
+ 3580 364
= 112 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3721 3727
imp 3728 89
= 793 3590
imp 3730 89
all 3731
imp 3732 89
+ 3595 51
= 112 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 3733 3739
imp 3740 89
imp 3741 3619
imp 3742 89
imp 3743 89
imp 3729 3744
imp 3745 89
imp 3746 89
imp 3573 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3717 3758
all 3759
all 3760
s 864
+ 3762 1
= 3763 3575
imp 3764 89
all 3765
imp 3766 89
+ 3580 864
= 112 3768
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
imp 3767 3773
imp 3774 89
= 3676 3590
imp 3776 89
all 3777
imp 3778 89
+ 3595 563
= 112 3780
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
imp 3779 3785
imp 3786 89
imp 3787 3619
imp 3788 89
imp 3789 89
imp 3775 3790
imp 3791 89
imp 3792 89
imp 3573 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
s 1091
+ 3805 1
= 3806 3575
imp 3807 89
all 3808
imp 3809 89
+ 3580 1091
= 112 3811
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
imp 3810 3816
imp 3817 89
= 1619 3590
imp 3819 89
all 3820
imp 3821 89
+ 3595 512
= 112 3823
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 3822 3828
imp 3829 89
imp 3830 3619
imp 3831 89
imp 3832 89
imp 3818 3833
imp 3834 89
imp 3835 89
imp 3573 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
= 2078 3575
imp 3848 89
all 3849
imp 3850 89
+ 3580 519
= 112 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
imp 3851 3857
imp 3858 89
= 562 3590
imp 3860 89
all 3861
imp 3862 89
+ 3595 127
= 112 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 3863 3869
imp 3870 89
= 1374 3605
imp 3872 89
all 3873
imp 3874 89
+ 3610 364
= 112 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 3875 3881
imp 3882 89
imp 3883 89
imp 3871 3884
imp 3885 89
imp 3886 89
imp 3859 3887
imp 3888 89
imp 3889 89
imp 3573 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
imp 3847 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3804 3907
all 3908
all 3909
all 3910
= 562 0
imp 3912 89
all 3913
imp 3914 89
imp 3190 3313
imp 3915 3916
all 3917
all 3918
all 3919
all 3920
all 3921
all 3922
+ 888 1
= 3924 3605
imp 3925 89
all 3926
imp 3927 89
+ 3610 561
= 112 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 3928 3934
imp 3935 89
imp 3936 89
imp 3871 3937
imp 3938 89
imp 3939 89
imp 3658 3940
imp 3941 89
imp 3942 89
imp 3573 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
all 3954
imp 3758 3717
all 3956
all 3957
imp 3830 3884
imp 3959 89
imp 3960 89
imp 3818 3961
imp 3962 89
imp 3963 89
imp 3573 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3859 3622
imp 3976 89
imp 3977 89
imp 3573 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
= 3763 3590
imp 3990 89
all 3991
imp 3992 89
+ 3595 864
= 112 3994
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 3993 3999
imp 4000 89
imp 4001 3619
imp 4002 89
imp 4003 89
imp 3818 4004
imp 4005 89
imp 4006 89
imp 3573 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 3989 4018
imp 3975 4019
all 4020
all 4021
all 4022
all 4023
imp 3636 89
all 4025
imp 4026 89
all 4027
all 4028
imp 3859 3961
imp 4030 89
imp 4031 89
imp 3573 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 3859 3833
imp 4044 89
imp 4045 89
imp 3573 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 104
imp 4043 4058
all 4059
all 4060
all 4061
all 4062
+ 112 17
s 4064
+ 4065 1
= 4066 5
imp 4067 89
all 4068
imp 4069 89
imp 3636 4070
all 4071
all 4072
all 4073
imp 3859 4004
imp 4075 89
imp 4076 89
imp 3573 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 186
imp 4043 4089
all 4090
all 4091
all 4092
all 4093
= 665 127
imp 4095 89
all 4096
imp 4097 89
+ 3314 1
= 4099 3575
imp 4100 89
all 4101
imp 4102 89
+ 3580 690
= 112 4104
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
imp 4103 4109
imp 4110 89
imp 4111 3961
imp 4112 89
imp 4113 89
imp 3573 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
= 2078 3590
imp 4126 89
all 4127
imp 4128 89
+ 3595 519
= 112 4130
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
imp 4129 4135
imp 4136 89
imp 4137 3619
imp 4138 89
imp 4139 89
imp 4111 4140
imp 4141 89
imp 4142 89
imp 3573 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 186
imp 4125 4155
imp 4098 4156
all 4157
all 4158
all 4159
all 4160
all 4161
imp 3847 186
imp 4043 4163
all 4164
all 4165
all 4166
all 4167
= 4099 3590
imp 4169 89
all 4170
imp 4171 89
+ 3595 690
= 112 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 4172 4178
imp 4179 89
imp 4180 3884
imp 4181 89
imp 4182 89
imp 3588 4183
imp 4184 89
imp 4185 89
imp 3573 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4180 3619
imp 4198 89
imp 4199 89
imp 3859 4200
imp 4201 89
imp 4202 89
imp 3573 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 186
imp 4197 4215
imp 4098 4216
all 4217
all 4218
all 4219
all 4220
all 4221
= 793 3575
imp 4223 89
all 4224
imp 4225 89
+ 3580 51
= 112 4227
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
imp 4226 4232
imp 4233 89
imp 4234 3622
imp 4235 89
imp 4236 89
imp 3573 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
+ 5 792
= 1 4249
imp 4248 4250
all 4251
all 4252
+ 1204 1
= 4254 3575
imp 4255 89
all 4256
imp 4257 89
+ 3580 792
= 112 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
imp 4258 4264
imp 4265 89
imp 4266 3622
imp 4267 89
imp 4268 89
imp 3573 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
* 792 5
+ 4281 1204
= 1 4282
imp 4280 4283
all 4284
all 4285
s 1204
+ 4287 1
= 4288 3575
imp 4289 89
all 4290
imp 4291 89
+ 3580 1204
= 112 4293
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
imp 4292 4298
imp 4299 89
imp 4300 3961
imp 4301 89
imp 4302 89
imp 3573 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
+ 519 1204
= 169 4315
imp 4316 89
all 4317
imp 4318 89
* 5 792
s 4320
+ 4321 1
= 4322 818
imp 4323 89
all 4324
imp 4325 89
+ 823 4320
= 127 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4326 4332
imp 4333 89
imp 264 4334
imp 4319 4335
all 4336
all 4337
+ 364 1204
s 4339
* 4340 5
s 4341
= 665 4342
imp 4343 89
all 4344
imp 4345 89
* 1 4342
+ 4347 112
= 17 4348
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 4346 4353
imp 4354 89
imp 4355 89
imp 4338 4356
imp 4357 89
imp 4358 89
imp 808 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
+ 5 1204
= 4368 1
imp 4367 4369
imp 4314 4370
all 4371
all 4372
all 4373
imp 4137 3884
imp 4375 89
imp 4376 89
imp 4111 4377
imp 4378 89
imp 4379 89
imp 3573 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4111 3833
imp 4392 89
imp 4393 89
imp 3573 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4405 108
imp 4391 4406
imp 132 4407
all 4408
all 4409
all 4410
all 4411
all 4412
imp 3859 4183
imp 4414 89
imp 4415 89
imp 3573 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 3588 4200
imp 4428 89
imp 4429 89
imp 3573 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 108
imp 4427 4442
imp 132 4443
all 4444
all 4445
all 4446
all 4447
all 4448
imp 4001 3884
imp 4450 89
imp 4451 89
imp 3859 4452
imp 4453 89
imp 4454 89
imp 3573 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 3847 108
imp 4466 4467
all 4468
all 4469
all 4470
all 4471
+ 519 1
= 4473 364
imp 4474 89
all 4475
imp 4476 89
+ 512 1
= 4478 364
imp 4479 89
all 4480
imp 4481 89
s 739
+ 4483 1
= 4484 3575
imp 4485 89
all 4486
imp 4487 89
+ 3580 739
= 112 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 4488 4494
imp 4495 89
= 1619 3605
imp 4497 89
all 4498
imp 4499 89
+ 3610 512
= 112 4501
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 4500 4506
imp 4507 89
imp 4508 89
imp 4137 4509
imp 4510 89
imp 4511 89
imp 4496 4512
imp 4513 89
imp 4514 89
imp 3573 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
s 1154
+ 4527 1
= 4528 3575
imp 4529 89
all 4530
imp 4531 89
+ 3580 1154
= 112 4533
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
imp 4532 4538
imp 4539 89
imp 4540 3961
imp 4541 89
imp 4542 89
imp 3573 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
+ 690 792
s 4555
+ 4556 1
= 4557 3575
imp 4558 89
all 4559
imp 4560 89
+ 3580 4555
= 112 4562
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 4561 4567
imp 4568 89
imp 4569 4140
imp 4570 89
imp 4571 89
imp 3573 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4583 186
imp 4554 4584
imp 4526 4585
imp 4482 4586
imp 4477 4587
all 4588
all 4589
all 4590
all 4591
all 4592
all 4593
all 4594
+ 512 1204
= 169 4596
imp 4597 89
all 4598
imp 4599 89
imp 4600 4335
all 4601
all 4602
+ 127 1204
s 4604
* 4605 5
s 4606
= 665 4607
imp 4608 89
all 4609
imp 4610 89
* 1 4607
+ 4612 112
= 17 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 4611 4618
imp 4619 89
imp 4620 89
imp 4603 4621
imp 4622 89
imp 4623 89
imp 808 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
+ 17 792
* 4633 4633
+ 4634 1204
+ 4635 1
= 4636 5
imp 4637 89
all 4638
imp 4639 89
imp 4632 4640
all 4641
all 4642
s 4315
+ 4644 1
= 4645 3575
imp 4646 89
all 4647
imp 4648 89
+ 3580 4315
= 112 4650
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
imp 4649 4655
imp 4656 89
imp 4657 3833
imp 4658 89
imp 4659 89
imp 3573 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
* 168 168
+ 4672 1
= 4673 5
imp 4674 89
all 4675
imp 4676 89
imp 4671 4677
imp 4043 4678
all 4679
all 4680
all 4681
all 4682
* 864 864
s 4684
+ 4685 1
= 4686 3590
imp 4687 89
all 4688
imp 4689 89
+ 3595 4684
= 112 4691
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
imp 4690 4696
imp 4697 89
imp 4698 3884
imp 4699 89
imp 4700 89
imp 3859 4701
imp 4702 89
imp 4703 89
imp 3573 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
+ 519 4287
s 4716
+ 4717 1
= 4718 3575
imp 4719 89
all 4720
imp 4721 89
+ 3580 4716
= 112 4723
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
imp 4722 4728
imp 4729 89
imp 4730 3833
imp 4731 89
imp 4732 89
imp 3573 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 186
imp 4715 4745
all 4746
all 4747
all 4748
all 4749
imp 4750 89
imp 4683 4751
imp 4752 89
imp 4753 89
imp 4595 4754
imp 4755 89
imp 4063 89
imp 4029 4757
imp 4758 89
imp 4759 89
imp 3911 4760
imp 4761 89
imp 4762 89
imp 3761 4763
imp 4764 89
imp 4765 89
imp 3675 4766
imp 4767 89
imp 4768 89
imp 4024 4769
imp 4770 89
imp 4771 89
imp 3958 4772
imp 4773 89
imp 4774 89
imp 3955 4775
imp 4776 89
hyp
* 1204 0
= 169 4779
imp 4780 89
all 4781
imp 4782 89
* 168 0
s 4784
= 7 4785
imp 4786 89
all 4787
imp 4788 89
* 1 4785
+ 4790 5
= 0 4791
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
imp 4789 4796
imp 4797 89
imp 4798 264
imp 4783 4799
all 4800
all 4801
s 4779
* 4803 5
s 4804
= 216 4805
imp 4806 89
all 4807
imp 4808 89
* 1 4805
+ 4810 0
= 17 4811
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
imp 4809 4816
imp 4817 89
+ 4779 51
s 4819
* 4820 5
s 4821
= 665 4822
imp 4823 89
all 4824
imp 4825 89
* 1 4822
+ 4827 112
= 17 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 4826 4833
imp 4834 89
s 222
+ 4836 1
+ 4779 792
s 4838
* 4839 5
s 4840
= 4837 4841
imp 4842 89
all 4843
imp 4844 89
* 1 4841
+ 4846 222
= 17 4847
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
imp 4845 4852
imp 4853 89
imp 4854 89
imp 4835 4855
imp 4856 89
imp 4857 89
imp 4818 4858
imp 4859 89
imp 4860 89
imp 4802 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
= 562 4822
imp 4869 89
all 4870
imp 4871 89
+ 4827 127
= 17 4873
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 4872 4878
imp 4879 89
= 665 4841
imp 4881 89
all 4882
imp 4883 89
+ 4846 112
= 17 4885
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 4884 4890
imp 4891 89
imp 4892 89
imp 4880 4893
imp 4894 89
imp 4895 89
imp 4818 4896
imp 4897 89
imp 4898 89
imp 4802 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
all 4907
= 1374 4805
imp 4909 89
all 4910
imp 4911 89
+ 4810 364
= 17 4913
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
imp 4912 4918
imp 4919 89
imp 4920 4896
imp 4921 89
imp 4922 89
imp 4802 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
all 4931
all 4932
imp 1370 4799
all 4934
all 4935
imp 4936 1432
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
all 4944
all 4945
all 4946
= 0 1156
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
imp 1153 4952
imp 4953 89
imp 4954 264
imp 1370 4955
all 4956
all 4957
imp 4958 1432
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
all 4966
all 4967
all 4968
all 4969
spec 1445 0 4778
spec 4970 0 4971
spec 4947 0 4972
spec 4933 0 4973
spec 4908 1 4974
spec 4907 193 4975
= 3676 3605
imp 4977 89
all 4978
imp 4979 89
+ 3610 563
= 112 4981
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
imp 4980 4986
imp 4987 89
imp 4988 89
imp 3603 4989
imp 4990 89
imp 4991 89
imp 3658 4992
imp 4993 89
imp 4994 89
imp 3573 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
= 3763 3605
imp 5007 89
all 5008
imp 5009 89
+ 3610 864
= 112 5011
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
imp 5010 5016
imp 5017 89
imp 5018 89
imp 3830 5019
imp 5020 89
imp 5021 89
imp 3658 5022
imp 5023 89
imp 5024 89
imp 3573 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
* 1235 0
s 5037
= 665 5038
imp 5039 89
all 5040
imp 5041 89
* 1 5038
+ 5043 112
= 0 5044
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
imp 5042 5049
imp 5050 89
* 1252 0
s 5052
= 169 5053
imp 5054 89
all 5055
imp 5056 89
* 1 5053
+ 5058 17
= 0 5059
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
imp 5057 5064
imp 5065 89
* 1269 0
s 5067
= 7 5068
imp 5069 89
all 5070
imp 5071 89
* 1 5068
+ 5073 5
= 0 5074
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 5072 5079
imp 5080 89
imp 5081 89
imp 5066 5082
imp 5083 89
imp 5084 89
imp 5051 5085
imp 5086 89
* 1751 0
s 5088
= 169 5089
imp 5090 89
all 5091
imp 5092 89
* 1 5089
+ 5094 17
= 0 5095
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
imp 5093 5100
imp 5101 89
* 1768 0
s 5103
= 793 5104
imp 5105 89
all 5106
imp 5107 89
* 1 5104
+ 5109 51
= 0 5110
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
imp 5108 5115
imp 5116 89
* 1785 0
s 5118
= 665 5119
imp 5120 89
all 5121
imp 5122 89
* 1 5119
+ 5124 112
= 0 5125
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
imp 5123 5130
imp 5131 89
imp 5132 89
imp 5117 5133
imp 5134 89
imp 5135 89
imp 5102 5136
imp 5137 89
imp 5138 89
imp 2021 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 2014 5144
imp 2017 5145
all 5146
= 2078 5089
imp 5148 89
all 5149
imp 5150 89
+ 5094 519
= 0 5152
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
imp 5151 5157
imp 5158 89
= 665 5104
imp 5160 89
all 5161
imp 5162 89
+ 5109 112
= 0 5164
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 5163 5169
imp 5170 89
= 169 5119
imp 5172 89
all 5173
imp 5174 89
+ 5124 17
= 0 5176
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 5175 5181
imp 5182 89
imp 5183 89
imp 5171 5184
imp 5185 89
imp 5186 89
imp 5159 5187
imp 5188 89
imp 5189 89
imp 2077 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
= 562 5089
imp 5196 89
all 5197
imp 5198 89
+ 5094 127
= 0 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5199 5205
imp 5206 89
= 169 5104
imp 5208 89
all 5209
imp 5210 89
+ 5109 17
= 0 5212
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
imp 5211 5217
imp 5218 89
= 1374 5119
imp 5220 89
all 5221
imp 5222 89
+ 5124 364
= 0 5224
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
imp 5223 5229
imp 5230 89
imp 5231 89
imp 5219 5232
imp 5233 89
imp 5234 89
imp 5207 5235
imp 5236 89
imp 5237 89
imp 2077 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
imp 5195 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 2017 5249
imp 2073 5250
all 5251
all 5252
imp 5253 89
imp 5147 5254
imp 5255 89
imp 5256 89
imp 2016 5257
imp 5258 89
imp 5087 5259
imp 3915 5260
all 5261
all 5262
all 5263
all 5264
= 0 0
= 168 168
imp 5266 5267
= 0 193
= 112 0
= 7 0
imp 5271 89
all 5272
imp 5273 89
* 1751 112
s 5275
= 169 5276
imp 5277 89
all 5278
imp 5279 89
* 1 5276
+ 5281 17
= 127 5282
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
imp 5280 5287
imp 5288 89
* 1768 112
s 5290
= 793 5291
imp 5292 89
all 5293
imp 5294 89
* 1 5291
+ 5296 51
= 127 5297
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
imp 5295 5302
imp 5303 89
* 1785 112
s 5305
= 3676 5306
imp 5307 89
all 5308
imp 5309 89
* 1 5306
+ 5311 563
= 127 5312
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 5310 5317
imp 5318 89
imp 5319 89
imp 5304 5320
imp 5321 89
imp 5322 89
imp 5289 5323
imp 5324 89
imp 5325 89
imp 5274 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5270 5331
imp 5269 5332
all 5333
= 0 6
= 127 193
* 1751 364
s 5337
= 216 5338
imp 5339 89
all 5340
imp 5341 89
* 1 5338
+ 5343 0
= 512 5344
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
imp 5342 5349
imp 5350 89
* 1768 364
s 5352
= 665 5353
imp 5354 89
all 5355
imp 5356 89
* 1 5353
+ 5358 112
= 512 5359
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
imp 5357 5364
imp 5365 89
* 1785 364
s 5367
= 169 5368
imp 5369 89
all 5370
imp 5371 89
* 1 5368
+ 5373 17
= 512 5374
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
imp 5372 5379
imp 5380 89
imp 5381 89
imp 5366 5382
imp 5383 89
imp 5384 89
imp 5351 5385
imp 5386 89
imp 5387 89
imp 5274 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
= 562 5338
imp 5394 89
all 5395
imp 5396 89
+ 5343 127
= 512 5398
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 5397 5403
imp 5404 89
= 169 5353
imp 5406 89
all 5407
imp 5408 89
+ 5358 17
= 512 5410
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
imp 5409 5415
imp 5416 89
= 3806 5368
imp 5418 89
all 5419
imp 5420 89
+ 5373 1091
= 512 5422
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
imp 5421 5427
imp 5428 89
imp 5429 89
imp 5417 5430
imp 5431 89
imp 5432 89
imp 5405 5433
imp 5434 89
imp 5435 89
imp 5274 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
imp 5393 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5336 5447
imp 5335 5448
all 5449
all 5450
imp 5451 89
imp 5334 5452
imp 5453 89
imp 5454 89
imp 5268 5455
imp 5456 89
= 690 1298
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 1296 5462
imp 5463 89
= 690 1313
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
imp 1311 5469
imp 5470 89
= 690 1328
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 1326 5476
imp 5477 89
imp 5478 89
imp 5471 5479
imp 5480 89
imp 5481 89
imp 5464 5482
imp 5483 89
= 1154 2205
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
imp 2204 5489
imp 5490 89
= 1154 2217
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
imp 2216 5496
imp 5497 89
= 1154 2229
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 2228 5503
imp 5504 89
imp 5505 89
imp 5498 5506
imp 5507 89
imp 5508 89
imp 5491 5509
imp 5510 89
imp 5511 89
imp 2021 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 2014 5517
imp 2017 5518
all 5519
= 1453 2256
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
imp 2255 5525
imp 5526 89
= 1453 1904
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 1902 5532
imp 5533 89
= 1453 1919
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
imp 1917 5539
imp 5540 89
imp 5541 89
imp 5534 5542
imp 5543 89
imp 5544 89
imp 5527 5545
imp 5546 89
imp 5547 89
imp 2077 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
= 1453 1889
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 1887 5558
imp 5559 89
= 1453 2276
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
imp 2275 5565
imp 5566 89
= 1453 2288
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
imp 2287 5572
imp 5573 89
imp 5574 89
imp 5567 5575
imp 5576 89
imp 5577 89
imp 5560 5578
imp 5579 89
imp 5580 89
imp 2077 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
imp 5553 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 2017 5592
imp 2073 5593
all 5594
all 5595
imp 5596 89
imp 5520 5597
imp 5598 89
imp 5599 89
imp 2016 5600
imp 5601 89
imp 5484 5602
imp 567 5603
all 5604
all 5605
all 5606
all 5607
= 127 3651
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
imp 3650 5613
imp 5614 89
= 127 3596
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
imp 3594 5620
imp 5621 89
= 127 4981
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 4980 5627
imp 5628 89
imp 5629 89
imp 5622 5630
imp 5631 89
imp 5632 89
imp 5615 5633
imp 5634 89
imp 5635 89
imp 5608 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
spec 5034 5 4778
spec 5642 1 4778
= 562 51
imp 5647 89
all 5648
imp 5649 89
imp 5650 3916
all 5651
all 5652
all 5653
all 5654
imp 5655 4861
imp 5656 89
spec 3946 0 4778
imp 4798 763
imp 4783 5659
all 5660
all 5661
* 4803 17
s 5663
= 216 5664
imp 5665 89
all 5666
imp 5667 89
* 1 5664
+ 5669 0
= 112 5670
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
imp 5668 5675
imp 5676 89
* 4820 17
s 5678
= 562 5679
imp 5680 89
all 5681
imp 5682 89
* 1 5679
+ 5684 127
= 112 5685
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 5683 5690
imp 5691 89
* 4839 17
s 5693
= 7 5694
imp 5695 89
all 5696
imp 5697 89
* 1 5694
+ 5699 5
= 112 5700
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
imp 5698 5705
imp 5706 89
imp 5707 89
imp 5692 5708
imp 5709 89
imp 5710 89
imp 5677 5711
imp 5712 89
= 1 222
imp 5266 5714
= 127 0
* 1751 127
s 5717
= 169 5718
imp 5719 89
all 5720
imp 5721 89
* 1 5718
+ 5723 17
= 364 5724
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
imp 5722 5729
imp 5730 89
* 1768 127
s 5732
= 793 5733
imp 5734 89
all 5735
imp 5736 89
* 1 5733
+ 5738 51
= 364 5739
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
imp 5737 5744
imp 5745 89
* 1785 127
s 5747
= 665 5748
imp 5749 89
all 5750
imp 5751 89
* 1 5748
+ 5753 112
= 364 5754
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
imp 5752 5759
imp 5760 89
imp 5761 89
imp 5746 5762
imp 5763 89
imp 5764 89
imp 5731 5765
imp 5766 89
imp 5767 89
imp 5274 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5716 5773
imp 5269 5774
all 5775
= 364 193
* 1751 512
s 5778
= 216 5779
imp 5780 89
all 5781
imp 5782 89
* 1 5779
+ 5784 0
= 519 5785
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
imp 5783 5790
imp 5791 89
* 1768 512
s 5793
= 665 5794
imp 5795 89
all 5796
imp 5797 89
* 1 5794
+ 5799 112
= 519 5800
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
imp 5798 5805
imp 5806 89
* 1785 512
s 5808
= 169 5809
imp 5810 89
all 5811
imp 5812 89
* 1 5809
+ 5814 17
= 519 5815
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
imp 5813 5820
imp 5821 89
imp 5822 89
imp 5807 5823
imp 5824 89
imp 5825 89
imp 5792 5826
imp 5827 89
imp 5828 89
imp 5274 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
= 562 5779
imp 5835 89
all 5836
imp 5837 89
+ 5784 127
= 519 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
imp 5838 5844
imp 5845 89
= 169 5794
imp 5847 89
all 5848
imp 5849 89
+ 5799 17
= 519 5851
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
imp 5850 5856
imp 5857 89
= 1374 5809
imp 5859 89
all 5860
imp 5861 89
+ 5814 364
= 519 5863
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
imp 5862 5868
imp 5869 89
imp 5870 89
imp 5858 5871
imp 5872 89
imp 5873 89
imp 5846 5874
imp 5875 89
imp 5876 89
imp 5274 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
imp 5834 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5777 5888
imp 5335 5889
all 5890
all 5891
imp 5892 89
imp 5776 5893
imp 5894 89
imp 5895 89
imp 5715 5896
imp 5897 89
imp 5650 2719
all 5899
all 5900
all 5901
all 5902
imp 5898 5903
imp 5713 5904
imp 5265 5905
imp 5662 5906
imp 4798 2748
imp 4783 5908
all 5909
all 5910
* 4803 112
s 5912
= 216 5913
imp 5914 89
all 5915
imp 5916 89
* 1 5913
+ 5918 0
= 127 5919
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
imp 5917 5924
imp 5925 89
* 4820 112
s 5927
= 169 5928
imp 5929 89
all 5930
imp 5931 89
* 1 5928
+ 5933 17
= 127 5934
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
imp 5932 5939
imp 5940 89
* 4839 112
s 5942
= 7 5943
imp 5944 89
all 5945
imp 5946 89
* 1 5943
+ 5948 5
= 127 5949
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
imp 5947 5954
imp 5955 89
imp 5956 89
imp 5941 5957
imp 5958 89
imp 5959 89
imp 5926 5960
imp 5961 89
imp 5266 2015
= 169 5338
imp 5964 89
all 5965
imp 5966 89
+ 5343 17
= 512 5968
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
imp 5967 5973
imp 5974 89
= 793 5353
imp 5976 89
all 5977
imp 5978 89
+ 5358 51
= 512 5980
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
imp 5979 5985
imp 5986 89
= 665 5368
imp 5988 89
all 5989
imp 5990 89
+ 5373 112
= 512 5992
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
imp 5991 5997
imp 5998 89
imp 5999 89
imp 5987 6000
imp 6001 89
imp 6002 89
imp 5975 6003
imp 6004 89
imp 6005 89
imp 5274 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 2014 6011
imp 5269 6012
all 6013
= 216 1814
imp 6015 89
all 6016
imp 6017 89
+ 1819 0
= 690 6019
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
imp 6018 6024
imp 6025 89
imp 6026 1861
imp 6027 89
imp 6028 89
imp 5274 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
= 169 1829
imp 6035 89
all 6036
imp 6037 89
+ 1834 17
= 690 6039
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 6038 6044
imp 6045 89
= 1374 1844
imp 6047 89
all 6048
imp 6049 89
+ 1849 364
= 690 6051
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
imp 6050 6056
imp 6057 89
imp 6058 89
imp 6046 6059
imp 6060 89
imp 6061 89
imp 1827 6062
imp 6063 89
imp 6064 89
imp 5274 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 6034 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 2017 6076
imp 5335 6077
all 6078
all 6079
imp 6080 89
imp 6014 6081
imp 6082 89
imp 6083 89
imp 5963 6084
imp 6085 89
imp 5650 3105
all 6087
all 6088
all 6089
all 6090
imp 6086 6091
imp 5962 6092
imp 5265 6093
imp 5911 6094
all 6095
imp 4798 528
imp 4783 6097
all 6098
all 6099
* 4803 127
s 6101
= 665 6102
imp 6103 89
all 6104
imp 6105 89
* 1 6102
+ 6107 112
= 364 6108
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
imp 6106 6113
imp 6114 89
* 4820 127
s 6116
= 169 6117
imp 6118 89
all 6119
imp 6120 89
* 1 6117
+ 6122 17
= 364 6123
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
imp 6121 6128
imp 6129 89
* 4839 127
s 6131
= 7 6132
imp 6133 89
all 6134
imp 6135 89
* 1 6132
+ 6137 5
= 364 6138
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
imp 6136 6143
imp 6144 89
imp 6145 89
imp 6130 6146
imp 6147 89
imp 6148 89
imp 6115 6149
imp 6150 89
= 169 5779
imp 6152 89
all 6153
imp 6154 89
+ 5784 17
= 519 6156
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
imp 6155 6161
imp 6162 89
= 793 5794
imp 6164 89
all 6165
imp 6166 89
+ 5799 51
= 519 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6167 6173
imp 6174 89
= 665 5809
imp 6176 89
all 6177
imp 6178 89
+ 5814 112
= 519 6180
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 6179 6185
imp 6186 89
imp 6187 89
imp 6175 6188
imp 6189 89
imp 6190 89
imp 6163 6191
imp 6192 89
imp 6193 89
imp 5274 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 2014 6199
imp 2017 6200
all 6201
= 2078 1945
imp 6203 89
all 6204
imp 6205 89
+ 1950 519
= 739 6207
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
imp 6206 6212
imp 6213 89
imp 6214 1992
imp 6215 89
imp 6216 89
imp 5274 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
= 169 1960
imp 6223 89
all 6224
imp 6225 89
+ 1965 17
= 739 6227
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
imp 6226 6232
imp 6233 89
= 1374 1975
imp 6235 89
all 6236
imp 6237 89
+ 1980 364
= 739 6239
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 6238 6244
imp 6245 89
imp 6246 89
imp 6234 6247
imp 6248 89
imp 6249 89
imp 1958 6250
imp 6251 89
imp 6252 89
imp 5274 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
imp 6222 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 2017 6264
imp 2073 6265
all 6266
all 6267
imp 6268 89
imp 6202 6269
imp 6270 89
imp 6271 89
imp 2016 6272
imp 6273 89
imp 5650 2713
all 6275
all 6276
all 6277
all 6278
imp 6274 6279
imp 6151 6280
imp 5265 6281
imp 6100 6282
all 6283
all 6284
imp 4798 699
imp 3126 6286
all 6287
all 6288
imp 3134 5260
all 6290
all 6291
all 6292
all 6293
imp 6294 3325
imp 6289 6295
all 6296
all 6297
all 6298
= 739 692
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
imp 689 6304
imp 6305 89
imp 4798 6306
imp 3126 6307
all 6308
all 6309
= 519 3147
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
imp 3145 6315
imp 6316 89
= 519 3162
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
imp 3160 6322
imp 6323 89
= 519 3177
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
imp 3175 6329
imp 6330 89
imp 6331 89
imp 6324 6332
imp 6333 89
imp 6334 89
imp 6317 6335
imp 6336 89
= 739 3195
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
imp 3194 6342
imp 6343 89
= 739 3207
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 3206 6349
imp 6350 89
= 739 3219
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
imp 3218 6356
imp 6357 89
imp 6358 89
imp 6351 6359
imp 6360 89
imp 6361 89
imp 6344 6362
imp 6363 89
imp 6364 89
imp 2021 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 2014 6370
imp 2017 6371
all 6372
= 1216 3246
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
imp 3245 6378
imp 6379 89
= 1216 1776
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
imp 1774 6385
imp 6386 89
= 1216 1793
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
imp 1791 6392
imp 6393 89
imp 6394 89
imp 6387 6395
imp 6396 89
imp 6397 89
imp 6380 6398
imp 6399 89
imp 6400 89
imp 2077 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
= 1216 1759
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
imp 1757 6411
imp 6412 89
= 1216 3266
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
imp 3265 6418
imp 6419 89
= 1216 3278
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
imp 3277 6425
imp 6426 89
imp 6427 89
imp 6420 6428
imp 6429 89
imp 6430 89
imp 6413 6431
imp 6432 89
imp 6433 89
imp 2077 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
imp 6406 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 2017 6445
imp 2073 6446
all 6447
all 6448
imp 6449 89
imp 6373 6450
imp 6451 89
imp 6452 89
imp 2016 6453
imp 6454 89
= 1216 1491
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 1489 6460
imp 6461 89
= 1216 1506
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
imp 1504 6467
imp 6468 89
= 1216 1521
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 1519 6474
imp 6475 89
imp 6476 89
imp 6469 6477
imp 6478 89
imp 6479 89
imp 6462 6480
imp 6481 89
= 2085 2343
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 2341 6487
imp 6488 89
= 2085 2358
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
imp 2356 6494
imp 6495 89
= 2085 2373
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
imp 2371 6501
imp 6502 89
imp 6503 89
imp 6496 6504
imp 6505 89
imp 6506 89
imp 6489 6507
imp 6508 89
imp 6509 89
imp 2021 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 2014 6515
imp 2017 6516
all 6517
= 2880 2404
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
imp 2401 6523
imp 6524 89
= 2880 2419
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
imp 2417 6530
imp 6531 89
= 2880 2434
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
imp 2432 6537
imp 6538 89
imp 6539 89
imp 6532 6540
imp 6541 89
imp 6542 89
imp 6525 6543
imp 6544 89
imp 6545 89
imp 2077 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
= 2880 2458
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
imp 2457 6556
imp 6557 89
= 2880 2470
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
imp 2469 6563
imp 6564 89
= 2880 2482
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
imp 2481 6570
imp 6571 89
imp 6572 89
imp 6565 6573
imp 6574 89
imp 6575 89
imp 6558 6576
imp 6577 89
imp 6578 89
imp 2077 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
imp 6551 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 2017 6590
imp 2073 6591
all 6592
all 6593
imp 6594 89
imp 6518 6595
imp 6596 89
imp 6597 89
imp 2016 6598
imp 6599 89
imp 6482 6600
imp 3318 6601
all 6602
all 6603
all 6604
all 6605
imp 6455 6606
imp 6337 6607
imp 6294 6608
imp 6310 6609
all 6610
all 6611
all 6612
all 6613
all 6299
all 6615
imp 4954 699
imp 3126 6617
all 6618
all 6619
= 0 2785
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
imp 2783 6625
imp 6626 89
= 0 2800
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
imp 2798 6632
imp 6633 89
= 0 2815
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
imp 2813 6639
imp 6640 89
imp 6641 89
imp 6634 6642
imp 6643 89
imp 6644 89
imp 6627 6645
imp 6646 89
= 0 2833
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
imp 2832 6652
imp 6653 89
= 0 2845
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
imp 2844 6659
imp 6660 89
= 0 2857
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
imp 2856 6666
imp 6667 89
imp 6668 89
imp 6661 6669
imp 6670 89
imp 6671 89
imp 6654 6672
imp 6673 89
imp 6674 89
imp 2021 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 2014 6680
imp 2017 6681
all 6682
= 0 2889
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
imp 2886 6688
imp 6689 89
= 0 2904
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
imp 2902 6695
imp 6696 89
= 0 2919
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
imp 2917 6702
imp 6703 89
imp 6704 89
imp 6697 6705
imp 6706 89
imp 6707 89
imp 6690 6708
imp 6709 89
imp 6710 89
imp 2077 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
= 0 2943
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
imp 2942 6721
imp 6722 89
= 0 2955
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
imp 2954 6728
imp 6729 89
= 0 2967
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
imp 2966 6735
imp 6736 89
imp 6737 89
imp 6730 6738
imp 6739 89
imp 6740 89
imp 6723 6741
imp 6742 89
imp 6743 89
imp 2077 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
imp 6716 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 2017 6755
imp 2073 6756
all 6757
all 6758
imp 6759 89
imp 6683 6760
imp 6761 89
imp 6762 89
imp 2016 6763
imp 6764 89
imp 6647 6765
imp 3134 6766
all 6767
all 6768
all 6769
all 6770
imp 6771 3325
imp 6620 6772
all 6773
all 6774
all 6775
all 6776
all 6777
all 6778
spec 3334 0 4778
spec 6779 0 6780
spec 6616 5 6781
spec 6614 1 6782
spec 6299 0 6783
spec 6285 0 6784
spec 6096 17 6785
spec 5907 168 6786
mp 4802 6787 4778
mp 5265 6788 4778
mp 4860 6789 4778
mp 5457 6790 4778
mp 5655 4778 6791
mp 4860 6792 4778
intro 6793
mp 5657 5658 6794
intro 6795
mp 3948 5646 6796
intro 6797
mp 5644 5645 6798
intro 6799
intro 6800
refl 168
law 6802
intro 6803
mp 5268 4778 6804
= 0 1
imp 6806 89
imp 283 6807
spec 189 0 4778
spec 6808 193 6809
spec 220 1 4778
mp 220 6810 6811
mp 5269 6812 4778
intro 6813
dne 6814
intro 6815
intro 6816
gen 6817
mp 5334 4778 6818
= 216 168
imp 6820 89
all 6821
imp 6822 89
spec 6808 6 6809
spec 220 5 4778
mp 6823 6824 6825
mp 5335 6826 4778
intro 6827
dne 6828
intro 6829
intro 6830
gen 6831
gen 6832
mp 5451 6819 6833
intro 6834
mp 5454 6805 6835
intro 6836
mp 5457 6801 6837
intro 6838
= 0 3147
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 3145 6844
imp 6845 89
= 0 3162
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
imp 3160 6851
imp 6852 89
= 0 3177
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
imp 3175 6858
imp 6859 89
imp 6860 89
imp 6853 6861
imp 6862 89
imp 6863 89
imp 6846 6864
imp 6865 89
= 0 3195
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 3194 6871
imp 6872 89
= 0 3207
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 3206 6878
imp 6879 89
= 0 3219
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
imp 3218 6885
imp 6886 89
imp 6887 89
imp 6880 6888
imp 6889 89
imp 6890 89
imp 6873 6891
imp 6892 89
imp 6893 89
imp 2021 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 2014 6899
imp 2017 6900
all 6901
= 0 3246
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 3245 6907
imp 6908 89
= 0 1776
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
imp 1774 6914
imp 6915 89
= 0 1793
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 1791 6921
imp 6922 89
imp 6923 89
imp 6916 6924
imp 6925 89
imp 6926 89
imp 6909 6927
imp 6928 89
imp 6929 89
imp 2077 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
= 0 1759
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
imp 1757 6940
imp 6941 89
= 0 3266
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
imp 3265 6947
imp 6948 89
= 0 3278
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
imp 3277 6954
imp 6955 89
imp 6956 89
imp 6949 6957
imp 6958 89
imp 6959 89
imp 6942 6960
imp 6961 89
imp 6962 89
imp 2077 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 6935 6969
imp 6970 89
imp 6971 89
all 6972
imp 6973 89
imp 2017 6974
imp 2073 6975
all 6976
all 6977
imp 6978 89
imp 6902 6979
imp 6980 89
imp 6981 89
imp 2016 6982
imp 6983 89
imp 6866 6984
imp 3915 6985
all 6986
all 6987
all 6988
all 6989
spec 3922 0 4778
spec 6990 0 6991
mp 5265 6839 6992
intro 6993
mp 4860 4778 4778
intro 6995
intro 6996
mp 4862 4778 6997
intro 6998
dne 6999
mp 4860 6994 7000
intro 7001
mp 4802 4778 4778
intro 7003
intro 7004
mp 4862 4778 7005
intro 7006
dne 7007
mp 4802 7002 7008
intro 7009
mp 4863 7010 4778
mp 5036 4778 7011
intro 7012
gen 7013
mp 4865 4778 7014
intro 7015
dne 7016
mp 5006 4778 7017
intro 7018
gen 7019
mp 4868 4976 7020
intro 7021
dne 7022
gen 7023
mp 3955 4778 7024
imp 3700 3884
imp 7026 89
imp 7027 89
imp 3775 7028
imp 7029 89
imp 7030 89
imp 3573 7031
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 3700 4509
imp 7043 89
imp 7044 89
imp 3818 7045
imp 7046 89
imp 7047 89
imp 3573 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
s 3314
+ 7060 1
= 7061 3575
imp 7062 89
all 7063
imp 7064 89
+ 3580 3314
= 112 7066
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
imp 7065 7071
imp 7072 89
= 2078 3605
imp 7074 89
all 7075
imp 7076 89
+ 3610 519
= 112 7078
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
imp 7077 7083
imp 7084 89
imp 7085 89
imp 3700 7086
imp 7087 89
imp 7088 89
imp 7073 7089
imp 7090 89
imp 7091 89
imp 3573 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
* 1204 563
= 169 7104
imp 7105 89
all 7106
imp 7107 89
imp 528 264
imp 7108 7109
all 7110
all 7111
* 1204 222
s 7113
* 7114 5
s 7115
= 3806 7116
imp 7117 89
all 7118
imp 7119 89
* 1 7116
+ 7121 1091
= 17 7122
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
imp 7120 7127
imp 7128 89
+ 7113 51
s 7130
* 7131 5
s 7132
= 216 7133
imp 7134 89
all 7135
imp 7136 89
* 1 7133
+ 7138 0
= 17 7139
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 7137 7144
imp 7145 89
+ 7113 792
s 7147
* 7148 5
s 7149
= 1619 7150
imp 7151 89
all 7152
imp 7153 89
* 1 7150
+ 7155 512
= 17 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7154 7161
imp 7162 89
imp 7163 89
imp 7146 7164
imp 7165 89
imp 7166 89
imp 7129 7167
imp 7168 89
imp 7169 89
imp 7112 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
all 7176
* 1204 864
= 169 7178
imp 7179 89
all 7180
imp 7181 89
imp 7182 700
all 7183
all 7184
* 1204 561
s 7186
* 7187 5
s 7188
= 7061 7189
imp 7190 89
all 7191
imp 7192 89
* 1 7189
+ 7194 3314
= 17 7195
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
imp 7193 7200
imp 7201 89
+ 7186 51
s 7203
* 7204 5
s 7205
= 216 7206
imp 7207 89
all 7208
imp 7209 89
* 1 7206
+ 7211 0
= 17 7212
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
imp 7210 7217
imp 7218 89
+ 7186 792
s 7220
* 7221 5
s 7222
= 665 7223
imp 7224 89
all 7225
imp 7226 89
* 1 7223
+ 7228 112
= 17 7229
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 7227 7234
imp 7235 89
imp 7236 89
imp 7219 7237
imp 7238 89
imp 7239 89
imp 7202 7240
imp 7241 89
imp 7242 89
imp 7185 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
* 1204 1091
= 169 7252
imp 7253 89
all 7254
imp 7255 89
imp 748 264
imp 7256 7257
all 7258
all 7259
s 4483
+ 7261 1
s 7104
* 7263 5
s 7264
= 7262 7265
imp 7266 89
all 7267
imp 7268 89
* 1 7265
+ 7270 4483
= 17 7271
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 7269 7276
imp 7277 89
+ 7104 51
s 7279
* 7280 5
s 7281
= 562 7282
imp 7283 89
all 7284
imp 7285 89
* 1 7282
+ 7287 127
= 17 7288
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
imp 7286 7293
imp 7294 89
+ 7104 792
s 7296
* 7297 5
s 7298
= 665 7299
imp 7300 89
all 7301
imp 7302 89
* 1 7299
+ 7304 112
= 17 7305
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
imp 7303 7310
imp 7311 89
imp 7312 89
imp 7295 7313
imp 7314 89
imp 7315 89
imp 7278 7316
imp 7317 89
imp 7318 89
imp 7260 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
all 7327
* 1204 3314
= 169 7329
imp 7330 89
all 7331
imp 7332 89
imp 7333 1164
all 7334
all 7335
s 7178
* 7337 5
s 7338
= 1374 7339
imp 7340 89
all 7341
imp 7342 89
* 1 7339
+ 7344 364
= 17 7345
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
imp 7343 7350
imp 7351 89
+ 7178 51
s 7353
* 7354 5
s 7355
= 562 7356
imp 7357 89
all 7358
imp 7359 89
* 1 7356
+ 7361 127
= 17 7362
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
imp 7360 7367
imp 7368 89
+ 7178 792
s 7370
* 7371 5
s 7372
= 665 7373
imp 7374 89
all 7375
imp 7376 89
* 1 7373
+ 7378 112
= 17 7379
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
imp 7377 7384
imp 7385 89
imp 7386 89
imp 7369 7387
imp 7388 89
imp 7389 89
imp 7352 7390
imp 7391 89
imp 7392 89
imp 7336 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
all 7401
all 7402
imp 1225 264
imp 1370 7404
all 7405
all 7406
imp 7407 1432
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
all 7415
all 7416
all 7417
= 1453 1156
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
imp 1153 7423
imp 7424 89
imp 7425 264
imp 1370 7426
all 7427
all 7428
imp 7429 1432
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
all 7437
all 7438
all 7439
all 7440
spec 1445 17 4778
spec 7441 5 7442
spec 7418 193 7443
spec 7403 561 7444
spec 7328 0 7445
spec 7251 112 7446
= 7262 3575
imp 7448 89
all 7449
imp 7450 89
+ 3580 4483
= 112 7452
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
imp 7451 7457
imp 7458 89
= 4099 3605
imp 7460 89
all 7461
imp 7462 89
+ 3610 690
= 112 7464
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
imp 7463 7469
imp 7470 89
imp 7471 89
imp 3700 7472
imp 7473 89
imp 7474 89
imp 7459 7475
imp 7476 89
imp 7477 89
imp 3573 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
s 4527
+ 7490 1
= 7491 3575
imp 7492 89
all 7493
imp 7494 89
+ 3580 4527
= 112 7496
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
imp 7495 7501
imp 7502 89
= 4484 3605
imp 7504 89
all 7505
imp 7506 89
+ 3610 739
= 112 7508
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
imp 7507 7513
imp 7514 89
imp 7515 89
imp 3700 7516
imp 7517 89
imp 7518 89
imp 7503 7519
imp 7520 89
imp 7521 89
imp 3573 7522
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
= 7 561
imp 7534 89
all 7535
imp 7536 89
imp 3741 7086
imp 7538 89
imp 7539 89
imp 4111 7540
imp 7541 89
imp 7542 89
imp 7537 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
= 864 0
= 364 51
imp 7549 7550
= 1091 193
= 7 563
imp 7553 89
all 7554
imp 7555 89
= 4099 5306
imp 7557 89
all 7558
imp 7559 89
+ 5311 690
= 127 7561
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
imp 7560 7566
imp 7567 89
imp 7568 89
imp 5304 7569
imp 7570 89
imp 7571 89
imp 5289 7572
imp 7573 89
imp 7574 89
imp 7556 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
imp 5266 7580
imp 7552 7581
all 7582
= 3314 6
= 7 1091
imp 7585 89
all 7586
imp 7587 89
s 1216
s 7589
+ 7590 1
= 7591 5338
imp 7592 89
all 7593
imp 7594 89
+ 5343 7589
= 512 7596
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
imp 7595 7601
imp 7602 89
imp 7603 5385
imp 7604 89
imp 7605 89
imp 7588 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
= 4528 5368
imp 7612 89
all 7613
imp 7614 89
+ 5373 1154
= 512 7616
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
imp 7615 7621
imp 7622 89
imp 7623 89
imp 5417 7624
imp 7625 89
imp 7626 89
imp 5405 7627
imp 7628 89
imp 7629 89
imp 7588 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
imp 7611 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 5269 7641
imp 7584 7642
all 7643
all 7644
imp 7645 89
imp 7583 7646
imp 7647 89
imp 7648 89
imp 7551 7649
imp 7650 89
= 127 7452
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
imp 7451 7656
imp 7657 89
= 127 3693
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
imp 3692 7663
imp 7664 89
= 127 7464
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
imp 7463 7670
imp 7671 89
imp 7672 89
imp 7665 7673
imp 7674 89
imp 7675 89
imp 7658 7676
imp 7677 89
imp 7678 89
imp 5608 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
spec 7531 5 4778
spec 7685 1 4778
= 562 3805
imp 7690 89
all 7691
imp 7692 89
imp 7693 3916
all 7694
all 7695
all 7696
all 7697
imp 7698 7170
imp 7699 89
spec 7095 168 4778
= 562 1091
imp 7702 89
all 7703
imp 7704 89
imp 7705 2713
all 7706
all 7707
all 7708
all 7709
imp 699 763
imp 7182 7711
all 7712
all 7713
* 7187 17
s 7715
= 7061 7716
imp 7717 89
all 7718
imp 7719 89
* 1 7716
+ 7721 3314
= 112 7722
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
imp 7720 7727
imp 7728 89
* 7204 17
s 7730
= 216 7731
imp 7732 89
all 7733
imp 7734 89
* 1 7731
+ 7736 0
= 112 7737
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
imp 7735 7742
imp 7743 89
* 7221 17
s 7745
= 7 7746
imp 7747 89
all 7748
imp 7749 89
* 1 7746
+ 7751 5
= 112 7752
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
imp 7750 7757
imp 7758 89
imp 7759 89
imp 7744 7760
imp 7761 89
imp 7762 89
imp 7729 7763
imp 7764 89
= 1091 0
imp 7766 860
= 3314 193
= 7 864
imp 7769 89
all 7770
imp 7771 89
imp 7772 5768
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
imp 5266 7777
imp 7768 7778
all 7779
= 4483 6
= 7 3314
imp 7782 89
all 7783
imp 7784 89
s 1453
s 7786
+ 7787 1
= 7788 5779
imp 7789 89
all 7790
imp 7791 89
+ 5784 7786
= 519 7793
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
imp 7792 7798
imp 7799 89
imp 7800 5826
imp 7801 89
imp 7802 89
imp 7785 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 7785 5877
imp 7809 89
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
imp 7808 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
imp 5269 7819
imp 7781 7820
all 7821
all 7822
imp 7823 89
imp 7780 7824
imp 7825 89
imp 7826 89
imp 7767 7827
imp 7828 89
= 562 7060
imp 7830 89
all 7831
imp 7832 89
imp 7833 2719
all 7834
all 7835
all 7836
all 7837
imp 7829 7838
imp 7765 7839
imp 3323 7840
imp 7714 7841
imp 748 2748
imp 7256 7843
all 7844
all 7845
= 562 4483
imp 7847 89
all 7848
imp 7849 89
imp 7850 3563
all 7851
all 7852
all 7853
all 7854
* 7263 112
s 7856
= 7262 7857
imp 7858 89
all 7859
imp 7860 89
* 1 7857
+ 7862 4483
= 127 7863
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
imp 7861 7868
imp 7869 89
* 7280 112
s 7871
= 169 7872
imp 7873 89
all 7874
imp 7875 89
* 1 7872
+ 7877 17
= 127 7878
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
imp 7876 7883
imp 7884 89
* 7297 112
s 7886
= 7 7887
imp 7888 89
all 7889
imp 7890 89
* 1 7887
+ 7892 5
= 127 7893
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
imp 7891 7898
imp 7899 89
imp 7900 89
imp 7885 7901
imp 7902 89
imp 7903 89
imp 7870 7904
imp 7905 89
= 3314 0
imp 7907 2015
= 4483 193
imp 7588 6006
imp 7910 89
imp 7911 89
all 7912
imp 7913 89
imp 2014 7914
imp 7909 7915
all 7916
= 4527 6
= 7 4483
imp 7919 89
all 7920
imp 7921 89
s 2085
s 7923
+ 7924 1
= 7925 1814
imp 7926 89
all 7927
imp 7928 89
+ 1819 7923
= 690 7930
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
imp 7929 7935
imp 7936 89
imp 7937 1861
imp 7938 89
imp 7939 89
imp 7922 7940
imp 7941 89
imp 7942 89
all 7943
imp 7944 89
imp 7922 6065
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
imp 7945 7951
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
imp 2017 7956
imp 7918 7957
all 7958
all 7959
imp 7960 89
imp 7917 7961
imp 7962 89
imp 7963 89
imp 7908 7964
imp 7965 89
= 562 7261
imp 7967 89
all 7968
imp 7969 89
imp 7970 3105
all 7971
all 7972
all 7973
all 7974
imp 7966 7975
imp 7906 7976
imp 7855 7977
imp 7846 7978
all 7979
imp 1163 528
imp 7333 7981
all 7982
all 7983
= 562 4527
imp 7985 89
all 7986
imp 7987 89
imp 7988 3003
all 7989
all 7990
all 7991
all 7992
* 7337 127
s 7994
= 665 7995
imp 7996 89
all 7997
imp 7998 89
* 1 7995
+ 8000 112
= 364 8001
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
imp 7999 8006
imp 8007 89
* 7354 127
s 8009
= 169 8010
imp 8011 89
all 8012
imp 8013 89
* 1 8010
+ 8015 17
= 364 8016
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 8014 8021
imp 8022 89
* 7371 127
s 8024
= 7 8025
imp 8026 89
all 8027
imp 8028 89
* 1 8025
+ 8030 5
= 364 8031
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
imp 8029 8036
imp 8037 89
imp 8038 89
imp 8023 8039
imp 8040 89
imp 8041 89
imp 8008 8042
imp 8043 89
imp 7785 6194
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
imp 2014 8049
imp 2017 8050
all 8051
= 7 4527
imp 8053 89
all 8054
imp 8055 89
imp 8056 6217
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 8056 6253
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
imp 8061 8067
imp 8068 89
imp 8069 89
all 8070
imp 8071 89
imp 2017 8072
imp 2073 8073
all 8074
all 8075
imp 8076 89
imp 8052 8077
imp 8078 89
imp 8079 89
imp 2016 8080
imp 8081 89
= 562 7490
imp 8083 89
all 8084
imp 8085 89
imp 8086 2713
all 8087
all 8088
all 8089
all 8090
imp 8082 8091
imp 8044 8092
imp 7993 8093
imp 7984 8094
all 8095
all 8096
imp 1225 699
imp 3126 8098
all 8099
all 8100
* 1235 1453
s 8102
= 665 8103
imp 8104 89
all 8105
imp 8106 89
* 1 8103
+ 8108 112
= 2085 8109
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
imp 8107 8114
imp 8115 89
* 1252 1453
s 8117
= 169 8118
imp 8119 89
all 8120
imp 8121 89
* 1 8118
+ 8123 17
= 2085 8124
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
imp 8122 8129
imp 8130 89
* 1269 1453
s 8132
= 7 8133
imp 8134 89
all 8135
imp 8136 89
* 1 8133
+ 8138 5
= 2085 8139
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
imp 8137 8144
imp 8145 89
imp 8146 89
imp 8131 8147
imp 8148 89
imp 8149 89
imp 8116 8150
imp 8151 89
= 169 3443
imp 8153 89
all 8154
imp 8155 89
+ 3448 17
= 2880 8157
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
imp 8156 8162
imp 8163 89
= 793 3458
imp 8165 89
all 8166
imp 8167 89
+ 3463 51
= 2880 8169
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
imp 8168 8174
imp 8175 89
= 665 3473
imp 8177 89
all 8178
imp 8179 89
+ 3478 112
= 2880 8181
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
imp 8180 8186
imp 8187 89
imp 8188 89
imp 8176 8189
imp 8190 89
imp 8191 89
imp 8164 8192
imp 8193 89
imp 8194 89
imp 2021 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 2014 8200
imp 2017 8201
all 8202
* 1751 2887
s 8204
= 2078 8205
imp 8206 89
all 8207
imp 8208 89
v n17
* 1 8205
+ 8211 519
= 8210 8212
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
imp 8209 8217
imp 8218 89
* 1768 2887
s 8220
= 665 8221
imp 8222 89
all 8223
imp 8224 89
* 1 8221
+ 8226 112
= 8210 8227
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
imp 8225 8232
imp 8233 89
* 1785 2887
s 8235
= 169 8236
imp 8237 89
all 8238
imp 8239 89
* 1 8236
+ 8241 17
= 8210 8242
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 8240 8247
imp 8248 89
imp 8249 89
imp 8234 8250
imp 8251 89
imp 8252 89
imp 8219 8253
imp 8254 89
imp 8255 89
imp 2077 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
= 562 8205
imp 8262 89
all 8263
imp 8264 89
+ 8211 127
= 8210 8266
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
imp 8265 8271
imp 8272 89
= 169 8221
imp 8274 89
all 8275
imp 8276 89
+ 8226 17
= 8210 8278
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
imp 8277 8283
imp 8284 89
= 1374 8236
imp 8286 89
all 8287
imp 8288 89
+ 8241 364
= 8210 8290
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 8289 8295
imp 8296 89
imp 8297 89
imp 8285 8298
imp 8299 89
imp 8300 89
imp 8273 8301
imp 8302 89
imp 8303 89
imp 2077 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
imp 8261 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
imp 2017 8315
imp 2073 8316
all 8317
all 8318
imp 8319 89
imp 8203 8320
imp 8321 89
imp 8322 89
imp 2016 8323
imp 8324 89
imp 8152 8325
imp 3134 8326
all 8327
all 8328
all 8329
all 8330
imp 8331 3325
imp 8101 8332
all 8333
all 8334
all 8335
imp 1462 6306
imp 3126 8337
all 8338
all 8339
* 1235 2085
s 8341
= 665 8342
imp 8343 89
all 8344
imp 8345 89
* 1 8342
+ 8347 112
= 2402 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 8346 8353
imp 8354 89
* 1252 2085
s 8356
= 169 8357
imp 8358 89
all 8359
imp 8360 89
* 1 8357
+ 8362 17
= 2402 8363
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
imp 8361 8368
imp 8369 89
* 1269 2085
s 8371
= 7 8372
imp 8373 89
all 8374
imp 8375 89
* 1 8372
+ 8377 5
= 2402 8378
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
imp 8376 8383
imp 8384 89
imp 8385 89
imp 8370 8386
imp 8387 89
imp 8388 89
imp 8355 8389
imp 8390 89
= 169 2882
imp 8392 89
all 8393
imp 8394 89
+ 2888 17
= 2887 8396
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
imp 8395 8401
imp 8402 89
= 793 2898
imp 8404 89
all 8405
imp 8406 89
+ 2903 51
= 2887 8408
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
imp 8407 8413
imp 8414 89
= 665 2913
imp 8416 89
all 8417
imp 8418 89
+ 2918 112
= 2887 8420
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
imp 8419 8425
imp 8426 89
imp 8427 89
imp 8415 8428
imp 8429 89
imp 8430 89
imp 8403 8431
imp 8432 89
imp 8433 89
imp 2021 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
imp 2014 8439
imp 2017 8440
all 8441
* 1751 8210
s 8443
= 2078 8444
imp 8445 89
all 8446
imp 8447 89
v n18
* 1 8444
+ 8450 519
= 8449 8451
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
imp 8448 8456
imp 8457 89
* 1768 8210
s 8459
= 665 8460
imp 8461 89
all 8462
imp 8463 89
* 1 8460
+ 8465 112
= 8449 8466
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
imp 8464 8471
imp 8472 89
* 1785 8210
s 8474
= 169 8475
imp 8476 89
all 8477
imp 8478 89
* 1 8475
+ 8480 17
= 8449 8481
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
imp 8479 8486
imp 8487 89
imp 8488 89
imp 8473 8489
imp 8490 89
imp 8491 89
imp 8458 8492
imp 8493 89
imp 8494 89
imp 2077 8495
imp 8496 89
imp 8497 89
all 8498
imp 8499 89
= 562 8444
imp 8501 89
all 8502
imp 8503 89
+ 8450 127
= 8449 8505
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
imp 8504 8510
imp 8511 89
= 169 8460
imp 8513 89
all 8514
imp 8515 89
+ 8465 17
= 8449 8517
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
imp 8516 8522
imp 8523 89
= 1374 8475
imp 8525 89
all 8526
imp 8527 89
+ 8480 364
= 8449 8529
imp 8530 89
all 8531
imp 8532 89
imp 8533 89
imp 8528 8534
imp 8535 89
imp 8536 89
imp 8524 8537
imp 8538 89
imp 8539 89
imp 8512 8540
imp 8541 89
imp 8542 89
imp 2077 8543
imp 8544 89
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
imp 8500 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
imp 2017 8554
imp 2073 8555
all 8556
all 8557
imp 8558 89
imp 8442 8559
imp 8560 89
imp 8561 89
imp 2016 8562
imp 8563 89
imp 8391 8564
imp 3134 8565
all 8566
all 8567
all 8568
all 8569
imp 8570 6608
imp 8340 8571
all 8572
all 8573
all 8574
all 8575
* 168 1453
s 8577
= 7 8578
imp 8579 89
all 8580
imp 8581 89
* 1 8578
+ 8583 5
= 2085 8584
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
imp 8582 8589
imp 8590 89
imp 8591 699
imp 3126 8592
all 8593
all 8594
* 1235 2402
s 8596
= 665 8597
imp 8598 89
all 8599
imp 8600 89
* 1 8597
+ 8602 112
= 2880 8603
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
imp 8601 8608
imp 8609 89
* 1252 2402
s 8611
= 169 8612
imp 8613 89
all 8614
imp 8615 89
* 1 8612
+ 8617 17
= 2880 8618
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
imp 8616 8623
imp 8624 89
* 1269 2402
s 8626
= 7 8627
imp 8628 89
all 8629
imp 8630 89
* 1 8627
+ 8632 5
= 2880 8633
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
imp 8631 8638
imp 8639 89
imp 8640 89
imp 8625 8641
imp 8642 89
imp 8643 89
imp 8610 8644
imp 8645 89
= 169 8205
imp 8647 89
all 8648
imp 8649 89
+ 8211 17
= 8210 8651
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
imp 8650 8656
imp 8657 89
= 793 8221
imp 8659 89
all 8660
imp 8661 89
+ 8226 51
= 8210 8663
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
imp 8662 8668
imp 8669 89
= 665 8236
imp 8671 89
all 8672
imp 8673 89
+ 8241 112
= 8210 8675
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
imp 8674 8680
imp 8681 89
imp 8682 89
imp 8670 8683
imp 8684 89
imp 8685 89
imp 8658 8686
imp 8687 89
imp 8688 89
imp 2021 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
imp 2014 8694
imp 2017 8695
all 8696
* 1751 8449
s 8698
= 2078 8699
imp 8700 89
all 8701
imp 8702 89
v n19
* 1 8699
+ 8705 519
= 8704 8706
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
imp 8703 8711
imp 8712 89
* 1768 8449
s 8714
= 665 8715
imp 8716 89
all 8717
imp 8718 89
* 1 8715
+ 8720 112
= 8704 8721
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
imp 8719 8726
imp 8727 89
* 1785 8449
s 8729
= 169 8730
imp 8731 89
all 8732
imp 8733 89
* 1 8730
+ 8735 17
= 8704 8736
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
imp 8734 8741
imp 8742 89
imp 8743 89
imp 8728 8744
imp 8745 89
imp 8746 89
imp 8713 8747
imp 8748 89
imp 8749 89
imp 2077 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
= 562 8699
imp 8756 89
all 8757
imp 8758 89
+ 8705 127
= 8704 8760
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
imp 8759 8765
imp 8766 89
= 169 8715
imp 8768 89
all 8769
imp 8770 89
+ 8720 17
= 8704 8772
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
imp 8771 8777
imp 8778 89
= 1374 8730
imp 8780 89
all 8781
imp 8782 89
+ 8735 364
= 8704 8784
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
imp 8783 8789
imp 8790 89
imp 8791 89
imp 8779 8792
imp 8793 89
imp 8794 89
imp 8767 8795
imp 8796 89
imp 8797 89
imp 2077 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
imp 8755 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 2017 8809
imp 2073 8810
all 8811
all 8812
imp 8813 89
imp 8697 8814
imp 8815 89
imp 8816 89
imp 2016 8817
imp 8818 89
imp 8646 8819
imp 3134 8820
all 8821
all 8822
all 8823
all 8824
imp 8825 3325
imp 8595 8826
all 8827
all 8828
all 8829
all 8830
all 8831
= 2402 1156
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
imp 1153 8837
imp 8838 89
imp 8839 699
imp 3126 8840
all 8841
all 8842
= 2887 2785
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
imp 2783 8848
imp 8849 89
= 2887 2800
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
imp 2798 8855
imp 8856 89
= 2887 2815
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
imp 2813 8862
imp 8863 89
imp 8864 89
imp 8857 8865
imp 8866 89
imp 8867 89
imp 8850 8868
imp 8869 89
= 8449 2833
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
imp 2832 8875
imp 8876 89
= 8449 2845
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
imp 2844 8882
imp 8883 89
= 8449 2857
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
imp 2856 8889
imp 8890 89
imp 8891 89
imp 8884 8892
imp 8893 89
imp 8894 89
imp 8877 8895
imp 8896 89
imp 8897 89
imp 2021 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
imp 2014 8903
imp 2017 8904
all 8905
v n20
= 8907 2889
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
imp 2886 8912
imp 8913 89
= 8907 2904
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
imp 2902 8919
imp 8920 89
= 8907 2919
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
imp 2917 8926
imp 8927 89
imp 8928 89
imp 8921 8929
imp 8930 89
imp 8931 89
imp 8914 8932
imp 8933 89
imp 8934 89
imp 2077 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
= 8907 2943
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
imp 2942 8945
imp 8946 89
= 8907 2955
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
imp 2954 8952
imp 8953 89
= 8907 2967
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
imp 2966 8959
imp 8960 89
imp 8961 89
imp 8954 8962
imp 8963 89
imp 8964 89
imp 8947 8965
imp 8966 89
imp 8967 89
imp 2077 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
imp 8940 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 2017 8979
imp 2073 8980
all 8981
all 8982
imp 8983 89
imp 8906 8984
imp 8985 89
imp 8986 89
imp 2016 8987
imp 8988 89
imp 8870 8989
imp 3134 8990
all 8991
all 8992
all 8993
all 8994
imp 8995 3325
imp 8843 8996
all 8997
all 8998
all 8999
all 9000
all 9001
all 9002
spec 3334 127 4778
spec 9003 112 9004
spec 8832 5 9005
spec 8576 1 9006
spec 8336 168 9007
spec 8097 864 9008
spec 7980 0 9009
spec 7842 364 9010
mp 7112 9011 4778
mp 7710 9012 4778
mp 7169 9013 4778
mp 7651 9014 4778
mp 7698 4778 9015
mp 7169 9016 4778
intro 9017
mp 7700 7701 9018
intro 9019
mp 7097 7689 9020
intro 9021
mp 7687 7688 9022
intro 9023
intro 9024
= 0 864
= 216 1091
imp 9027 89
all 9028
imp 9029 89
spec 6808 864 6809
spec 220 512 4778
mp 9030 9031 9032
= 1 1091
refl 864
law 9035
subst 9034 864 0 4778 9036
mp 9026 9033 9037
intro 9038
dne 9039
intro 9040
mp 7551 4778 9041
= 4484 5748
imp 9043 89
all 9044
imp 9045 89
+ 5753 739
= 364 9047
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
imp 9046 9052
imp 9053 89
imp 9054 89
imp 5746 9055
imp 9056 89
imp 9057 89
imp 5731 9058
imp 9059 89
imp 9060 89
imp 7772 9061
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
= 690 1
imp 7768 9067
spec 1740 519 4778
spec 9068 1 9069
mp 7552 9070 4778
subst 9066 519 1 9071 4778
intro 9072
intro 9073
gen 9074
mp 7583 4778 9075
gen 6818
mp 7645 9076 9077
intro 9078
mp 7648 9042 9079
intro 9080
mp 7651 9025 9081
intro 9082
= 665 222
imp 9084 89
all 9085
imp 9086 89
s 2704
* 9088 5
s 9089
= 2078 9090
imp 9091 89
all 9092
imp 9093 89
* 1 9090
+ 9095 519
= 17 9096
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
imp 9094 9101
imp 9102 89
+ 2704 51
s 9104
* 9105 5
s 9106
= 793 9107
imp 9108 89
all 9109
imp 9110 89
* 1 9107
+ 9112 51
= 17 9113
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
imp 9111 9118
imp 9119 89
+ 2704 792
s 9121
* 9122 5
s 9123
= 1619 9124
imp 9125 89
all 9126
imp 9127 89
* 1 9124
+ 9129 512
= 17 9130
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
imp 9128 9135
imp 9136 89
imp 9137 89
imp 9120 9138
imp 9139 89
imp 9140 89
imp 9103 9141
imp 9142 89
imp 9143 89
imp 9087 9144
imp 9145 89
spec 7546 17 4778
spec 92 168 4778
mp 9087 4778 9148
* 9088 127
s 9150
= 2078 9151
imp 9152 89
all 9153
imp 9154 89
* 1 9151
+ 9156 519
= 364 9157
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
imp 9155 9162
imp 9163 89
* 9105 127
s 9165
= 793 9166
imp 9167 89
all 9168
imp 9169 89
* 1 9166
+ 9171 51
= 364 9172
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
imp 9170 9177
imp 9178 89
* 9122 127
s 9180
= 1619 9181
imp 9182 89
all 9183
imp 9184 89
* 1 9181
+ 9186 512
= 364 9187
imp 9188 89
all 9189
imp 9190 89
imp 9191 89
imp 9185 9192
imp 9193 89
imp 9194 89
imp 9179 9195
imp 9196 89
imp 9197 89
imp 9164 9198
imp 9199 89
= 562 561
imp 9201 89
all 9202
imp 9203 89
= 4099 3141
imp 9205 89
all 9206
imp 9207 89
+ 3146 690
= 512 9209
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
imp 9208 9214
imp 9215 89
= 793 3156
imp 9217 89
all 9218
imp 9219 89
+ 3161 51
= 512 9221
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
imp 9220 9226
imp 9227 89
imp 9228 3185
imp 9229 89
imp 9230 89
imp 9216 9231
imp 9232 89
* 1235 17
s 9234
= 4099 9235
imp 9236 89
all 9237
imp 9238 89
* 1 9235
+ 9240 690
= 112 9241
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
imp 9239 9246
imp 9247 89
* 1252 17
s 9249
= 793 9250
imp 9251 89
all 9252
imp 9253 89
* 1 9250
+ 9255 51
= 112 9256
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
imp 9254 9261
imp 9262 89
* 1269 17
s 9264
= 7 9265
imp 9266 89
all 9267
imp 9268 89
* 1 9265
+ 9270 5
= 112 9271
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
imp 9269 9276
imp 9277 89
imp 9278 89
imp 9263 9279
imp 9280 89
imp 9281 89
imp 9248 9282
imp 9283 89
imp 9233 9284
imp 9204 9285
imp 7714 9286
= 1374 563
imp 9288 89
all 9289
imp 9290 89
* 1204 364
s 9292
* 9293 512
s 9294
= 4484 9295
imp 9296 89
all 9297
imp 9298 89
* 1 9295
+ 9300 739
= 519 9301
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
imp 9299 9306
imp 9307 89
+ 9292 51
s 9309
* 9310 512
s 9311
= 169 9312
imp 9313 89
all 9314
imp 9315 89
* 1 9312
+ 9317 17
= 519 9318
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
imp 9316 9323
imp 9324 89
+ 9292 792
s 9326
* 9327 512
s 9328
= 7 9329
imp 9330 89
all 9331
imp 9332 89
* 1 9329
+ 9334 5
= 519 9335
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
imp 9333 9340
imp 9341 89
imp 9342 89
imp 9325 9343
imp 9344 89
imp 9345 89
imp 9308 9346
imp 9347 89
* 9293 112
s 9349
= 4484 9350
imp 9351 89
all 9352
imp 9353 89
* 1 9350
+ 9355 739
= 127 9356
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
imp 9354 9361
imp 9362 89
* 9310 112
s 9364
= 169 9365
imp 9366 89
all 9367
imp 9368 89
* 1 9365
+ 9370 17
= 127 9371
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
imp 9369 9376
imp 9377 89
* 9327 112
s 9379
= 7 9380
imp 9381 89
all 9382
imp 9383 89
* 1 9380
+ 9385 5
= 127 9386
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
imp 9384 9391
imp 9392 89
imp 9393 89
imp 9378 9394
imp 9395 89
imp 9396 89
imp 9363 9397
imp 9398 89
imp 9348 9399
imp 9291 9400
imp 7846 9401
all 9402
= 1619 864
imp 9404 89
all 9405
imp 9406 89
* 1376 519
s 9408
= 665 9409
imp 9410 89
all 9411
imp 9412 89
* 1 9409
+ 9414 112
= 690 9415
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
imp 9413 9420
imp 9421 89
* 1393 519
s 9423
= 169 9424
imp 9425 89
all 9426
imp 9427 89
* 1 9424
+ 9429 17
= 690 9430
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
imp 9428 9435
imp 9436 89
* 1410 519
s 9438
= 7 9439
imp 9440 89
all 9441
imp 9442 89
* 1 9439
+ 9444 5
= 690 9445
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
imp 9443 9450
imp 9451 89
imp 9452 89
imp 9437 9453
imp 9454 89
imp 9455 89
imp 9422 9456
imp 9457 89
* 1376 127
s 9459
= 665 9460
imp 9461 89
all 9462
imp 9463 89
* 1 9460
+ 9465 112
= 364 9466
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
imp 9464 9471
imp 9472 89
* 1393 127
s 9474
= 169 9475
imp 9476 89
all 9477
imp 9478 89
* 1 9475
+ 9480 17
= 364 9481
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
imp 9479 9486
imp 9487 89
* 1410 127
s 9489
= 7 9490
imp 9491 89
all 9492
imp 9493 89
* 1 9490
+ 9495 5
= 364 9496
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
imp 9494 9501
imp 9502 89
imp 9503 89
imp 9488 9504
imp 9505 89
imp 9506 89
imp 9473 9507
imp 9508 89
imp 9458 9509
imp 9407 9510
imp 7984 9511
all 9512
all 9513
* 1204 4483
= 169 9515
imp 9516 89
all 9517
imp 9518 89
imp 9519 8098
all 9520
all 9521
imp 1290 3190
imp 7705 9523
imp 9522 9524
all 9525
all 9526
all 9527
imp 1462 748
imp 1209 9529
all 9530
all 9531
imp 1534 1341
imp 1233 9533
imp 9532 9534
all 9535
all 9536
all 9537
all 9538
= 1154 741
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
imp 738 9544
imp 9545 89
imp 8591 9546
imp 1209 9547
all 9548
all 9549
imp 3390 5484
imp 1233 9551
imp 9550 9552
all 9553
all 9554
all 9555
all 9556
all 9557
* 168 2085
s 9559
= 7 9560
imp 9561 89
all 9562
imp 9563 89
* 1 9560
+ 9565 5
= 2402 9566
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
imp 9564 9571
imp 9572 89
imp 9573 748
imp 1209 9574
all 9575
all 9576
imp 2828 1341
imp 1233 9578
imp 9577 9579
all 9580
all 9581
all 9582
all 9583
all 9584
all 9585
= 2880 1218
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
imp 1215 9591
imp 9592 89
imp 9593 748
imp 1209 9594
all 9595
all 9596
= 2085 1243
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
imp 1241 9602
imp 9603 89
= 2085 1260
imp 9605 89
all 9606
imp 9607 89
imp 9608 89
imp 1258 9609
imp 9610 89
= 2085 1277
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
imp 1275 9616
imp 9617 89
imp 9618 89
imp 9611 9619
imp 9620 89
imp 9621 89
imp 9604 9622
imp 9623 89
imp 9624 1341
imp 1233 9625
imp 9597 9626
all 9627
all 9628
all 9629
all 9630
all 9631
all 9632
all 9633
spec 1352 127 4778
spec 9634 112 9635
spec 9586 5 9636
spec 9558 1 9637
spec 9539 168 9638
spec 9528 17 9639
spec 9514 512 9640
spec 9403 51 9641
spec 9287 364 9642
mp 7112 9643 4778
mp 9087 9644 9148
mp 9200 9645 4778
mp 9143 9149 9646
intro 9647
mp 9146 9147 9648
intro 9649
mp 7548 9083 9650
intro 9651
mp 7169 4778 4778
intro 9653
intro 9654
mp 7171 4778 9655
intro 9656
dne 9657
mp 7169 9652 9658
intro 9659
mp 7112 4778 4778
intro 9661
intro 9662
mp 7171 4778 9663
intro 9664
dne 9665
mp 7112 9660 9666
intro 9667
mp 7172 9668 4778
mp 7533 4778 9669
intro 9670
gen 9671
mp 7174 4778 9672
intro 9673
dne 9674
mp 7489 4778 9675
intro 9676
gen 9677
mp 7177 7447 9678
intro 9679
dne 9680
intro 9681
mp 3746 4778 4778
intro 9683
intro 9684
mp 3748 4778 9685
intro 9686
dne 9687
mp 3746 9682 9688
intro 9689
mp 3573 4778 4778
intro 9691
intro 9692
mp 3748 4778 9693
intro 9694
dne 9695
mp 3573 9690 9696
intro 9697
mp 3749 9698 4778
mp 7103 4778 9699
intro 9700
gen 9701
mp 3751 4778 9702
intro 9703
dne 9704
mp 7059 4778 9705
intro 9706
gen 9707
mp 3754 4778 9708
intro 9709
dne 9710
mp 7042 4778 9711
intro 9712
gen 9713
mp 3757 4778 9714
intro 9715
dne 9716
intro 9717
gen 9718
gen 9719
mp 3958 4778 9720
= 3806 3590
imp 9722 89
all 9723
imp 9724 89
+ 3595 1091
= 112 9726
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
imp 9725 9731
imp 9732 89
imp 9733 3884
imp 9734 89
imp 9735 89
imp 7073 9736
imp 9737 89
imp 9738 89
imp 3573 9739
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
= 7061 3590
imp 9751 89
all 9752
imp 9753 89
+ 3595 3314
= 112 9755
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
imp 9754 9760
imp 9761 89
imp 9762 4509
imp 9763 89
imp 9764 89
imp 7459 9765
imp 9766 89
imp 9767 89
imp 3573 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
all 9777
imp 9778 89
= 7262 3590
imp 9780 89
all 9781
imp 9782 89
+ 3595 4483
= 112 9784
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
imp 9783 9789
imp 9790 89
imp 9791 7086
imp 9792 89
imp 9793 89
imp 7503 9794
imp 9795 89
imp 9796 89
imp 3573 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 4180 7086
imp 9809 89
imp 9810 89
imp 4540 9811
imp 9812 89
imp 9813 89
imp 3573 9814
imp 9815 89
imp 9816 89
all 9817
imp 9818 89
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
all 9823
= 7591 3575
imp 9825 89
all 9826
imp 9827 89
+ 3580 7589
= 112 9829
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
imp 9828 9834
imp 9835 89
= 7491 3590
imp 9837 89
all 9838
imp 9839 89
+ 3595 4527
= 112 9841
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
imp 9840 9846
imp 9847 89
imp 9848 7472
imp 9849 89
imp 9850 89
imp 9836 9851
imp 9852 89
imp 9853 89
imp 3573 9854
imp 9855 89
imp 9856 89
all 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
= 7788 3575
imp 9866 89
all 9867
imp 9868 89
+ 3580 7786
= 112 9870
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
imp 9869 9875
imp 9876 89
= 7591 3590
imp 9878 89
all 9879
imp 9880 89
+ 3595 7589
= 112 9882
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
imp 9881 9887
imp 9888 89
imp 9889 7516
imp 9890 89
imp 9891 89
imp 9877 9892
imp 9893 89
imp 9894 89
imp 3573 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
= 7925 3575
imp 9907 89
all 9908
imp 9909 89
+ 3580 7923
= 112 9911
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
imp 9910 9916
imp 9917 89
= 7788 3590
imp 9919 89
all 9920
imp 9921 89
+ 3595 7786
= 112 9923
imp 9924 89
all 9925
imp 9926 89
imp 9927 89
imp 9922 9928
imp 9929 89
= 4528 3605
imp 9931 89
all 9932
imp 9933 89
+ 3610 1154
= 112 9935
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
imp 9934 9940
imp 9941 89
imp 9942 89
imp 9930 9943
imp 9944 89
imp 9945 89
imp 9918 9946
imp 9947 89
imp 9948 89
imp 3573 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
imp 9957 89
all 9958
imp 9959 89
+ 7329 17
s 9961
* 9962 112
s 9963
= 7 9964
imp 9965 89
all 9966
imp 9967 89
* 1 9964
+ 9969 5
= 127 9970
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
imp 9968 9975
imp 9976 89
imp 528 9977
imp 7108 9978
all 9979
all 9980
imp 9981 89
imp 7336 9982
imp 9983 89
imp 9984 89
all 9985
imp 9986 89
imp 9987 89
all 9988
imp 9519 7404
all 9990
all 9991
+ 9515 17
s 9993
* 9994 112
s 9995
= 7 9996
imp 9997 89
all 9998
imp 9999 89
* 1 9996
+ 10001 5
= 127 10002
imp 10003 89
all 10004
imp 10005 89
imp 10006 89
imp 10000 10007
imp 10008 89
imp 699 10009
imp 511 10010
all 10011
all 10012
imp 10013 89
imp 9992 10014
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
all 10020
imp 10021 89
* 1204 193
imp 1462 264
imp 683 10024
all 10025
all 10026
imp 748 1184
imp 511 10028
all 10029
all 10030
imp 10031 89
imp 10027 10032
imp 10033 89
imp 10034 89
all 10035
imp 10036 89
imp 10037 89
all 10038
imp 10039 89
all 10040
imp 8591 264
imp 683 10042
all 10043
all 10044
= 1154 692
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
imp 689 10050
imp 10051 89
imp 10052 1184
imp 511 10053
all 10054
all 10055
imp 10056 89
imp 10045 10057
imp 10058 89
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
all 10063
imp 10064 89
all 10065
all 10066
imp 9573 264
imp 683 10068
all 10069
all 10070
imp 10071 1189
imp 10072 89
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
all 10077
imp 10078 89
all 10079
all 10080
all 10081
= 2880 1156
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
imp 1153 10087
imp 10088 89
imp 10089 264
imp 683 10090
all 10091
all 10092
imp 10093 1189
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
all 10101
all 10102
all 10103
all 10104
spec 1202 364 4778
spec 10105 127 10106
spec 10082 17 10107
spec 10067 5 10108
spec 10041 7113 10109
spec 10022 10023 10110
s 2402
s 10112
+ 10113 1
= 10114 3575
imp 10115 89
all 10116
imp 10117 89
+ 3580 10112
= 112 10119
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
imp 10118 10124
imp 10125 89
= 7925 3590
imp 10127 89
all 10128
imp 10129 89
+ 3595 7923
= 112 10131
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
imp 10130 10136
imp 10137 89
+ 7589 1
= 10139 3605
imp 10140 89
all 10141
imp 10142 89
+ 3610 1216
= 112 10144
imp 10145 89
all 10146
imp 10147 89
imp 10148 89
imp 10143 10149
imp 10150 89
imp 10151 89
imp 10138 10152
imp 10153 89
imp 10154 89
imp 10126 10155
imp 10156 89
imp 10157 89
imp 3573 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
s 2880
s 10170
+ 10171 1
= 10172 3575
imp 10173 89
all 10174
imp 10175 89
+ 3580 10170
= 112 10177
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
imp 10176 10182
imp 10183 89
= 10114 3590
imp 10185 89
all 10186
imp 10187 89
+ 3595 10112
= 112 10189
imp 10190 89
all 10191
imp 10192 89
imp 10193 89
imp 10188 10194
imp 10195 89
+ 7786 1
= 10197 3605
imp 10198 89
all 10199
imp 10200 89
+ 3610 1453
= 112 10202
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
imp 10201 10207
imp 10208 89
imp 10209 89
imp 10196 10210
imp 10211 89
imp 10212 89
imp 10184 10213
imp 10214 89
imp 10215 89
imp 3573 10216
imp 10217 89
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
+ 4527 1091
= 562 10228
imp 10229 89
all 10230
imp 10231 89
imp 10232 3916
all 10233
all 10234
all 10235
all 10236
= 7788 1378
imp 10238 89
all 10239
imp 10240 89
+ 1383 7786
= 17 10242
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
imp 10241 10247
imp 10248 89
= 10139 1395
imp 10250 89
all 10251
imp 10252 89
+ 1400 1216
= 17 10254
imp 10255 89
all 10256
imp 10257 89
imp 10258 89
imp 10253 10259
imp 10260 89
= 4528 1412
imp 10262 89
all 10263
imp 10264 89
+ 1417 1154
= 17 10266
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
imp 10265 10271
imp 10272 89
imp 10273 89
imp 10261 10274
imp 10275 89
imp 10276 89
imp 10249 10277
imp 10278 89
+ 864 112
* 1204 10280
s 10281
* 10282 5
s 10283
= 10197 10284
imp 10285 89
all 10286
imp 10287 89
* 1 10284
+ 10289 1453
= 17 10290
imp 10291 89
all 10292
imp 10293 89
imp 10294 89
imp 10288 10295
imp 10296 89
+ 10281 51
s 10298
* 10299 5
s 10300
= 4528 10301
imp 10302 89
all 10303
imp 10304 89
* 1 10301
+ 10306 1154
= 17 10307
imp 10308 89
all 10309
imp 10310 89
imp 10311 89
imp 10305 10312
imp 10313 89
+ 10281 792
s 10315
* 10316 5
s 10317
= 4484 10318
imp 10319 89
all 10320
imp 10321 89
* 1 10318
+ 10323 739
= 17 10324
imp 10325 89
all 10326
imp 10327 89
imp 10328 89
imp 10322 10329
imp 10330 89
imp 10331 89
imp 10314 10332
imp 10333 89
imp 10334 89
imp 10297 10335
imp 10336 89
* 1204 10228
= 169 10338
imp 10339 89
all 10340
imp 10341 89
imp 2748 264
imp 10342 10343
all 10344
all 10345
+ 3314 563
* 1204 10347
s 10348
* 10349 5
s 10350
= 10114 10351
imp 10352 89
all 10353
imp 10354 89
* 1 10351
+ 10356 10112
= 17 10357
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
imp 10355 10362
imp 10363 89
+ 10348 51
s 10365
* 10366 5
s 10367
= 7925 10368
imp 10369 89
all 10370
imp 10371 89
* 1 10368
+ 10373 7923
= 17 10374
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
imp 10372 10379
imp 10380 89
+ 10348 792
s 10382
* 10383 5
s 10384
= 10139 10385
imp 10386 89
all 10387
imp 10388 89
* 1 10385
+ 10390 1216
= 17 10391
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
imp 10389 10396
imp 10397 89
imp 10398 89
imp 10381 10399
imp 10400 89
imp 10401 89
imp 10364 10402
imp 10403 89
imp 10404 89
imp 10346 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
all 10411
+ 7589 3314
* 1204 10413
= 169 10414
imp 10415 89
all 10416
imp 10417 89
imp 10418 7109
all 10419
all 10420
+ 4483 864
* 1204 10422
s 10423
* 10424 5
s 10425
= 10172 10426
imp 10427 89
all 10428
imp 10429 89
* 1 10426
+ 10431 10170
= 17 10432
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
imp 10430 10437
imp 10438 89
+ 10423 51
s 10440
* 10441 5
s 10442
= 10114 10443
imp 10444 89
all 10445
imp 10446 89
* 1 10443
+ 10448 10112
= 17 10449
imp 10450 89
all 10451
imp 10452 89
imp 10453 89
imp 10447 10454
imp 10455 89
+ 10423 792
s 10457
* 10458 5
s 10459
= 665 10460
imp 10461 89
all 10462
imp 10463 89
* 1 10460
+ 10465 112
= 17 10466
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
imp 10464 10471
imp 10472 89
imp 10473 89
imp 10456 10474
imp 10475 89
imp 10476 89
imp 10439 10477
imp 10478 89
imp 10479 89
imp 10421 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
+ 7786 4483
* 1204 10489
= 169 10490
imp 10491 89
all 10492
imp 10493 89
imp 10494 700
all 10495
all 10496
s 2887
s 10498
+ 10499 1
s 10338
* 10501 5
s 10502
= 10500 10503
imp 10504 89
all 10505
imp 10506 89
* 1 10503
+ 10508 10498
= 17 10509
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
imp 10507 10514
imp 10515 89
+ 10338 51
s 10517
* 10518 5
s 10519
= 562 10520
imp 10521 89
all 10522
imp 10523 89
* 1 10520
+ 10525 127
= 17 10526
imp 10527 89
all 10528
imp 10529 89
imp 10530 89
imp 10524 10531
imp 10532 89
+ 10338 792
s 10534
* 10535 5
s 10536
= 665 10537
imp 10538 89
all 10539
imp 10540 89
* 1 10537
+ 10542 112
= 17 10543
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
imp 10541 10548
imp 10549 89
imp 10550 89
imp 10533 10551
imp 10552 89
imp 10553 89
imp 10516 10554
imp 10555 89
imp 10556 89
imp 10497 10557
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
all 10565
+ 7923 4527
* 1204 10567
= 169 10568
imp 10569 89
all 10570
imp 10571 89
imp 10572 7257
all 10573
all 10574
s 10414
* 10576 5
s 10577
= 1374 10578
imp 10579 89
all 10580
imp 10581 89
* 1 10578
+ 10583 364
= 17 10584
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
imp 10582 10589
imp 10590 89
+ 10414 51
s 10592
* 10593 5
s 10594
= 562 10595
imp 10596 89
all 10597
imp 10598 89
* 1 10595
+ 10600 127
= 17 10601
imp 10602 89
all 10603
imp 10604 89
imp 10605 89
imp 10599 10606
imp 10607 89
+ 10414 792
s 10609
* 10610 5
s 10611
= 665 10612
imp 10613 89
all 10614
imp 10615 89
* 1 10612
+ 10617 112
= 17 10618
imp 10619 89
all 10620
imp 10621 89
imp 10622 89
imp 10616 10623
imp 10624 89
imp 10625 89
imp 10608 10626
imp 10627 89
imp 10628 89
imp 10591 10629
imp 10630 89
imp 10631 89
imp 10575 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
all 10640
all 10641
+ 563 168
= 1216 1156
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
imp 1153 10648
imp 10649 89
imp 10650 264
imp 1370 10651
all 10652
all 10653
imp 10654 1432
imp 10655 89
imp 10656 89
all 10657
imp 10658 89
imp 10659 89
all 10660
imp 10661 89
all 10662
all 10663
all 10664
all 10665
spec 1445 5 4778
spec 10666 1 10667
spec 1443 10643 10668
spec 10642 7589 10669
spec 10566 4527 10670
spec 10488 690 10671
= 10500 3575
imp 10673 89
all 10674
imp 10675 89
+ 3580 10498
= 112 10677
imp 10678 89
all 10679
imp 10680 89
imp 10681 89
imp 10676 10682
imp 10683 89
= 10172 3590
imp 10685 89
all 10686
imp 10687 89
+ 3595 10170
= 112 10689
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
imp 10688 10694
imp 10695 89
+ 7923 1
= 10697 3605
imp 10698 89
all 10699
imp 10700 89
+ 3610 2085
= 112 10702
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
imp 10701 10707
imp 10708 89
imp 10709 89
imp 10696 10710
imp 10711 89
imp 10712 89
imp 10684 10713
imp 10714 89
imp 10715 89
imp 3573 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
all 10725
imp 10726 89
s 8210
s 10728
+ 10729 1
= 10730 3575
imp 10731 89
all 10732
imp 10733 89
+ 3580 10728
= 112 10735
imp 10736 89
all 10737
imp 10738 89
imp 10739 89
imp 10734 10740
imp 10741 89
= 10500 3590
imp 10743 89
all 10744
imp 10745 89
+ 3595 10498
= 112 10747
imp 10748 89
all 10749
imp 10750 89
imp 10751 89
imp 10746 10752
imp 10753 89
+ 10112 1
= 10755 3605
imp 10756 89
all 10757
imp 10758 89
+ 3610 2402
= 112 10760
imp 10761 89
all 10762
imp 10763 89
imp 10764 89
imp 10759 10765
imp 10766 89
imp 10767 89
imp 10754 10768
imp 10769 89
imp 10770 89
imp 10742 10771
imp 10772 89
imp 10773 89
imp 3573 10774
imp 10775 89
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 10782 89
all 10783
imp 10784 89
= 7 10422
imp 10786 89
all 10787
imp 10788 89
= 10755 3590
imp 10790 89
all 10791
imp 10792 89
+ 3595 2402
= 112 10794
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
imp 10793 10799
imp 10800 89
imp 10801 10710
imp 10802 89
imp 10803 89
imp 10184 10804
imp 10805 89
imp 10806 89
imp 10789 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
+ 10170 1
= 10813 3575
imp 10814 89
all 10815
imp 10816 89
+ 3580 2880
= 112 10818
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
imp 10817 10823
imp 10824 89
= 10697 3590
imp 10826 89
all 10827
imp 10828 89
+ 3595 2085
= 112 10830
imp 10831 89
all 10832
imp 10833 89
imp 10834 89
imp 10829 10835
imp 10836 89
imp 10837 10210
imp 10838 89
imp 10839 89
imp 10825 10840
imp 10841 89
imp 10842 89
imp 10789 10843
imp 10844 89
imp 10845 89
all 10846
imp 10847 89
imp 10848 89
imp 10812 10849
imp 10850 89
= 7 10228
imp 10852 89
all 10853
imp 10854 89
= 10500 5276
imp 10856 89
all 10857
imp 10858 89
+ 5281 10498
= 127 10860
imp 10861 89
all 10862
imp 10863 89
imp 10864 89
imp 10859 10865
imp 10866 89
= 10813 5291
imp 10868 89
all 10869
imp 10870 89
+ 5296 2880
= 127 10872
imp 10873 89
all 10874
imp 10875 89
imp 10876 89
imp 10871 10877
imp 10878 89
= 169 5306
imp 10880 89
all 10881
imp 10882 89
+ 5311 17
= 127 10884
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
imp 10883 10889
imp 10890 89
imp 10891 89
imp 10879 10892
imp 10893 89
imp 10894 89
imp 10867 10895
imp 10896 89
imp 10897 89
imp 10855 10898
imp 10899 89
imp 10900 89
all 10901
imp 10902 89
+ 10498 1
= 10904 5276
imp 10905 89
all 10906
imp 10907 89
+ 5281 2887
= 127 10909
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
imp 10908 10914
imp 10915 89
= 169 5291
imp 10917 89
all 10918
imp 10919 89
+ 5296 17
= 127 10921
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
imp 10920 10926
imp 10927 89
= 10697 5306
imp 10929 89
all 10930
imp 10931 89
+ 5311 2085
= 127 10933
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
imp 10932 10938
imp 10939 89
imp 10940 89
imp 10928 10941
imp 10942 89
imp 10943 89
imp 10916 10944
imp 10945 89
imp 10946 89
imp 10855 10947
imp 10948 89
imp 10949 89
all 10950
imp 10951 89
imp 10952 89
imp 10903 10953
imp 10954 89
imp 10955 89
all 10956
imp 10957 89
= 7923 0
= 1154 7787
imp 10959 10960
= 10112 193
imp 5304 10941
imp 10963 89
imp 10964 89
imp 5289 10965
imp 10966 89
imp 10967 89
imp 10855 10968
imp 10969 89
imp 10970 89
all 10971
imp 10972 89
imp 10959 10973
imp 10962 10974
all 10975
= 10170 6
= 7 10489
imp 10978 89
all 10979
imp 10980 89
s 8449
s 10982
+ 10983 1
= 10984 5338
imp 10985 89
all 10986
imp 10987 89
+ 5343 10982
= 512 10989
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
imp 10988 10994
imp 10995 89
imp 10996 5385
imp 10997 89
imp 10998 89
imp 10981 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
= 10813 5368
imp 11005 89
all 11006
imp 11007 89
+ 5373 2880
= 512 11009
imp 11010 89
all 11011
imp 11012 89
imp 11013 89
imp 11008 11014
imp 11015 89
imp 11016 89
imp 5417 11017
imp 11018 89
imp 11019 89
imp 5405 11020
imp 11021 89
imp 11022 89
imp 10981 11023
imp 11024 89
imp 11025 89
all 11026
imp 11027 89
imp 11028 89
imp 11004 11029
imp 11030 89
imp 11031 89
all 11032
imp 11033 89
imp 10962 11034
imp 10977 11035
all 11036
all 11037
imp 11038 89
imp 10976 11039
imp 11040 89
imp 11041 89
imp 10961 11042
imp 11043 89
= 127 10677
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
imp 10676 11049
imp 11050 89
= 127 10689
imp 11052 89
all 11053
imp 11054 89
imp 11055 89
imp 10688 11056
imp 11057 89
= 127 10702
imp 11059 89
all 11060
imp 11061 89
imp 11062 89
imp 10701 11063
imp 11064 89
imp 11065 89
imp 11058 11066
imp 11067 89
imp 11068 89
imp 11051 11069
imp 11070 89
imp 11071 89
imp 5608 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
spec 10783 5 4778
spec 11078 1 4778
s 10489
= 562 11083
imp 11084 89
all 11085
imp 11086 89
imp 11087 3916
all 11088
all 11089
all 11090
all 11091
imp 11092 10405
imp 11093 89
+ 1091 561
spec 10219 11095 4778
= 562 10489
imp 11097 89
all 11098
imp 11099 89
imp 11100 3105
all 11101
all 11102
all 11103
all 11104
imp 10418 2709
all 11106
all 11107
= 562 10567
imp 11109 89
all 11110
imp 11111 89
imp 11112 2713
all 11113
all 11114
all 11115
all 11116
* 10424 17
s 11118
= 10172 11119
imp 11120 89
all 11121
imp 11122 89
* 1 11119
+ 11124 10170
= 112 11125
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
imp 11123 11130
imp 11131 89
* 10441 17
s 11133
= 10114 11134
imp 11135 89
all 11136
imp 11137 89
* 1 11134
+ 11139 10112
= 112 11140
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
imp 11138 11145
imp 11146 89
* 10458 17
s 11148
= 7 11149
imp 11150 89
all 11151
imp 11152 89
* 1 11149
+ 11154 5
= 112 11155
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
imp 11153 11160
imp 11161 89
imp 11162 89
imp 11147 11163
imp 11164 89
imp 11165 89
imp 11132 11166
imp 11167 89
= 10112 0
= 1 7924
imp 11169 11170
= 10170 193
= 7 10413
imp 11173 89
all 11174
imp 11175 89
imp 11176 5768
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
imp 11169 11181
imp 11172 11182
all 11183
= 10498 6
= 7 10567
imp 11186 89
all 11187
imp 11188 89
s 8704
s 11190
+ 11191 1
= 11192 5779
imp 11193 89
all 11194
imp 11195 89
+ 5784 11190
= 519 11197
imp 11198 89
all 11199
imp 11200 89
imp 11201 89
imp 11196 11202
imp 11203 89
imp 11204 5826
imp 11205 89
imp 11206 89
imp 11189 11207
imp 11208 89
imp 11209 89
all 11210
imp 11211 89
imp 11189 5877
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
imp 11212 11218
imp 11219 89
imp 11220 89
all 11221
imp 11222 89
imp 11172 11223
imp 11185 11224
all 11225
all 11226
imp 11227 89
imp 11184 11228
imp 11229 89
imp 11230 89
imp 11171 11231
imp 11232 89
s 10567
= 562 11234
imp 11235 89
all 11236
imp 11237 89
imp 11238 2719
all 11239
all 11240
all 11241
all 11242
imp 11233 11243
imp 11168 11244
imp 11117 11245
imp 11108 11246
imp 699 2748
imp 10494 11248
all 11249
all 11250
+ 10112 7589
= 562 11252
imp 11253 89
all 11254
imp 11255 89
imp 11256 3009
all 11257
all 11258
all 11259
all 11260
* 10501 112
s 11262
= 10500 11263
imp 11264 89
all 11265
imp 11266 89
* 1 11263
+ 11268 10498
= 127 11269
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
imp 11267 11274
imp 11275 89
* 10518 112
s 11277
= 169 11278
imp 11279 89
all 11280
imp 11281 89
* 1 11278
+ 11283 17
= 127 11284
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
imp 11282 11289
imp 11290 89
* 10535 112
s 11292
= 7 11293
imp 11294 89
all 11295
imp 11296 89
* 1 11293
+ 11298 5
= 127 11299
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
imp 11297 11304
imp 11305 89
imp 11306 89
imp 11291 11307
imp 11308 89
imp 11309 89
imp 11276 11310
imp 11311 89
= 10170 0
imp 11313 2015
= 10498 193
imp 10981 6006
imp 11316 89
imp 11317 89
all 11318
imp 11319 89
imp 2014 11320
imp 11315 11321
all 11322
= 10728 6
= 7 11252
imp 11325 89
all 11326
imp 11327 89
s 8907
s 11329
+ 11330 1
= 11331 1814
imp 11332 89
all 11333
imp 11334 89
+ 1819 11329
= 690 11336
imp 11337 89
all 11338
imp 11339 89
imp 11340 89
imp 11335 11341
imp 11342 89
imp 11343 1861
imp 11344 89
imp 11345 89
imp 11328 11346
imp 11347 89
imp 11348 89
all 11349
imp 11350 89
imp 11328 6065
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
imp 11356 89
imp 11351 11357
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
imp 2017 11362
imp 11324 11363
all 11364
all 11365
imp 11366 89
imp 11323 11367
imp 11368 89
imp 11369 89
imp 11314 11370
imp 11371 89
s 11252
= 562 11373
imp 11374 89
all 11375
imp 11376 89
imp 11377 3105
all 11378
all 11379
all 11380
all 11381
imp 11372 11382
imp 11312 11383
imp 11261 11384
imp 11251 11385
all 11386
imp 10572 749
all 11388
all 11389
+ 10170 7786
= 562 11391
imp 11392 89
all 11393
imp 11394 89
imp 11395 3563
all 11396
all 11397
all 11398
all 11399
* 10576 127
s 11401
= 665 11402
imp 11403 89
all 11404
imp 11405 89
* 1 11402
+ 11407 112
= 364 11408
imp 11409 89
all 11410
imp 11411 89
imp 11412 89
imp 11406 11413
imp 11414 89
* 10593 127
s 11416
= 169 11417
imp 11418 89
all 11419
imp 11420 89
* 1 11417
+ 11422 17
= 364 11423
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
imp 11421 11428
imp 11429 89
* 10610 127
s 11431
= 7 11432
imp 11433 89
all 11434
imp 11435 89
* 1 11432
+ 11437 5
= 364 11438
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
imp 11436 11443
imp 11444 89
imp 11445 89
imp 11430 11446
imp 11447 89
imp 11448 89
imp 11415 11449
imp 11450 89
imp 11189 6194
imp 11452 89
imp 11453 89
all 11454
imp 11455 89
imp 2014 11456
imp 2017 11457
all 11458
= 7 11391
imp 11460 89
all 11461
imp 11462 89
imp 11463 6217
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
imp 11463 6253
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
imp 11468 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
imp 2017 11479
imp 2073 11480
all 11481
all 11482
imp 11483 89
imp 11459 11484
imp 11485 89
imp 11486 89
imp 2016 11487
imp 11488 89
s 11391
= 562 11490
imp 11491 89
all 11492
imp 11493 89
imp 11494 2713
all 11495
all 11496
all 11497
all 11498
imp 11489 11499
imp 11451 11500
imp 11400 11501
imp 11390 11502
all 11503
all 11504
imp 1225 6306
imp 3126 11506
all 11507
all 11508
imp 8331 6608
imp 11509 11510
all 11511
all 11512
all 11513
all 11514
imp 1462 699
imp 3126 11516
all 11517
all 11518
imp 8570 3325
imp 11519 11520
all 11521
all 11522
all 11523
all 11524
all 11525
= 2085 1156
imp 11527 89
all 11528
imp 11529 89
imp 11530 89
imp 1153 11531
imp 11532 89
imp 11533 699
imp 3126 11534
all 11535
all 11536
= 2880 2785
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
imp 2783 11542
imp 11543 89
= 2880 2800
imp 11545 89
all 11546
imp 11547 89
imp 11548 89
imp 2798 11549
imp 11550 89
= 2880 2815
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
imp 2813 11556
imp 11557 89
imp 11558 89
imp 11551 11559
imp 11560 89
imp 11561 89
imp 11544 11562
imp 11563 89
= 8210 2833
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
imp 2832 11569
imp 11570 89
= 8210 2845
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
imp 2844 11576
imp 11577 89
= 8210 2857
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
imp 2856 11583
imp 11584 89
imp 11585 89
imp 11578 11586
imp 11587 89
imp 11588 89
imp 11571 11589
imp 11590 89
imp 11591 89
imp 2021 11592
imp 11593 89
imp 11594 89
all 11595
imp 11596 89
imp 2014 11597
imp 2017 11598
all 11599
= 8704 2889
imp 11601 89
all 11602
imp 11603 89
imp 11604 89
imp 2886 11605
imp 11606 89
= 8704 2904
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
imp 2902 11612
imp 11613 89
= 8704 2919
imp 11615 89
all 11616
imp 11617 89
imp 11618 89
imp 2917 11619
imp 11620 89
imp 11621 89
imp 11614 11622
imp 11623 89
imp 11624 89
imp 11607 11625
imp 11626 89
imp 11627 89
imp 2077 11628
imp 11629 89
imp 11630 89
all 11631
imp 11632 89
= 8704 2943
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
imp 2942 11638
imp 11639 89
= 8704 2955
imp 11641 89
all 11642
imp 11643 89
imp 11644 89
imp 2954 11645
imp 11646 89
= 8704 2967
imp 11648 89
all 11649
imp 11650 89
imp 11651 89
imp 2966 11652
imp 11653 89
imp 11654 89
imp 11647 11655
imp 11656 89
imp 11657 89
imp 11640 11658
imp 11659 89
imp 11660 89
imp 2077 11661
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
imp 11666 89
imp 11633 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
imp 2017 11672
imp 2073 11673
all 11674
all 11675
imp 11676 89
imp 11600 11677
imp 11678 89
imp 11679 89
imp 2016 11680
imp 11681 89
imp 11564 11682
imp 3134 11683
all 11684
all 11685
all 11686
all 11687
imp 11688 3325
imp 11537 11689
all 11690
all 11691
all 11692
all 11693
all 11694
all 11695
spec 3334 112 4778
spec 11696 17 11697
spec 11526 5 11698
spec 11515 1 11699
spec 3330 11095 11700
spec 11505 7923 11701
spec 11387 7786 11702
spec 11247 1154 11703
mp 10346 11704 4778
mp 11105 11705 4778
mp 10404 11706 4778
mp 11044 11707 4778
mp 11092 4778 11708
mp 10404 11709 4778
intro 11710
mp 11094 11096 11711
intro 11712
mp 10221 11082 11713
intro 11714
mp 11080 11081 11715
intro 11716
intro 11717
= 0 7923
= 216 10112
imp 11720 89
all 11721
imp 11722 89
spec 6808 7923 6809
spec 220 2085 4778
mp 11723 11724 11725
= 1 10112
refl 7923
law 11728
subst 11727 7923 0 4778 11729
mp 11719 11726 11730
intro 11731
dne 11732
intro 11733
mp 10961 4778 11734
intro 11734
gen 11736
mp 10976 4778 11737
= 1374 5779
imp 11739 89
all 11740
imp 11741 89
+ 5784 364
= 519 11743
imp 11744 89
all 11745
imp 11746 89
imp 11747 89
imp 11742 11748
imp 11749 89
= 10904 5809
imp 11751 89
all 11752
imp 11753 89
+ 5814 2887
= 519 11755
imp 11756 89
all 11757
imp 11758 89
imp 11759 89
imp 11754 11760
imp 11761 89
imp 11762 89
imp 5858 11763
imp 11764 89
imp 11765 89
imp 11750 11766
imp 11767 89
imp 11768 89
imp 11189 11769
imp 11770 89
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
imp 11212 11775
imp 11776 89
imp 11777 89
all 11778
imp 11779 89
= 2880 1
imp 11172 11781
spec 1740 2402 4778
spec 11782 1 11783
mp 10962 11784 4778
+ 10982 1
= 11786 5794
imp 11787 89
all 11788
imp 11789 89
+ 5799 8449
= 519 11791
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
imp 11790 11796
imp 11797 89
imp 11798 5823
imp 11799 89
imp 11800 89
imp 11204 11801
imp 11802 89
imp 11803 89
imp 11189 11804
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
= 665 5779
imp 11810 89
all 11811
imp 11812 89
+ 5784 112
= 519 11814
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
imp 11813 11819
imp 11820 89
imp 11821 11766
imp 11822 89
imp 11823 89
imp 11189 11824
imp 11825 89
imp 11826 89
all 11827
imp 11828 89
imp 11829 89
imp 11809 11830
imp 11831 89
imp 11832 89
all 11833
imp 11834 89
= 2887 1
imp 11315 11836
spec 1740 2880 4778
spec 11837 5 11838
mp 10977 11839 4778
subst 11835 2880 5 11840 4778
subst 11780 2402 1 11785 11841
intro 11842
intro 11843
gen 11844
gen 11845
mp 11038 11738 11846
intro 11847
mp 11041 11735 11848
intro 11849
mp 11044 11718 11850
intro 11851
spec 10956 1216 4778
mp 10851 11853 4778
intro 11854
mp 10958 11852 11855
intro 11856
= 4099 10347
imp 11858 89
all 11859
imp 11860 89
s 1366
* 11862 5
s 11863
= 10114 11864
imp 11865 89
all 11866
imp 11867 89
* 1 11864
+ 11869 10112
= 17 11870
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
imp 11868 11875
imp 11876 89
+ 1366 51
s 11878
* 11879 5
s 11880
= 10697 11881
imp 11882 89
all 11883
imp 11884 89
* 1 11881
+ 11886 2085
= 17 11887
imp 11888 89
all 11889
imp 11890 89
imp 11891 89
imp 11885 11892
imp 11893 89
+ 1366 792
s 11895
* 11896 5
s 11897
= 10197 11898
imp 11899 89
all 11900
imp 11901 89
* 1 11898
+ 11903 1453
= 17 11904
imp 11905 89
all 11906
imp 11907 89
imp 11908 89
imp 11902 11909
imp 11910 89
imp 11911 89
imp 11894 11912
imp 11913 89
imp 11914 89
imp 11877 11915
imp 11916 89
imp 11917 89
imp 11861 11918
imp 11919 89
spec 10810 519 4778
= 4099 3314
imp 11922 89
all 11923
imp 11924 89
= 4484 4483
imp 11926 89
all 11927
imp 11928 89
= 4484 5
imp 11930 89
all 11931
imp 11932 89
imp 11933 11933
imp 11929 11934
= 4528 17
imp 11936 89
all 11937
imp 11938 89
= 4528 5
imp 11940 89
all 11941
imp 11942 89
imp 108 11943
imp 11939 11944
all 11945
spec 125 1091 4778
spec 11946 1091 11947
spec 11935 11095 11948
spec 92 1091 4778
mp 11925 11949 11950
= 11095 11095
spec 11859 561 4778
refl 11095
law 11954
mp 11952 11953 11955
intro 11956
mp 11861 11951 11957
mp 11861 4778 11958
* 11862 112
s 11960
= 10114 11961
imp 11962 89
all 11963
imp 11964 89
* 1 11961
+ 11966 10112
= 127 11967
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
imp 11965 11972
imp 11973 89
* 11879 112
s 11975
= 10697 11976
imp 11977 89
all 11978
imp 11979 89
* 1 11976
+ 11981 2085
= 127 11982
imp 11983 89
all 11984
imp 11985 89
imp 11986 89
imp 11980 11987
imp 11988 89
* 11896 112
s 11990
= 10197 11991
imp 11992 89
all 11993
imp 11994 89
* 1 11991
+ 11996 1453
= 127 11997
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
imp 11995 12002
imp 12003 89
imp 12004 89
imp 11989 12005
imp 12006 89
imp 12007 89
imp 11974 12008
imp 12009 89
= 4484 10422
imp 12011 89
all 12012
imp 12013 89
* 1204 739
s 12015
* 12016 127
s 12017
= 10172 12018
imp 12019 89
all 12020
imp 12021 89
* 1 12018
+ 12023 10170
= 364 12024
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
imp 12022 12029
imp 12030 89
+ 12015 51
s 12032
* 12033 127
s 12034
= 10755 12035
imp 12036 89
all 12037
imp 12038 89
* 1 12035
+ 12040 2402
= 364 12041
imp 12042 89
all 12043
imp 12044 89
imp 12045 89
imp 12039 12046
imp 12047 89
+ 12015 792
s 12049
* 12050 127
s 12051
= 7 12052
imp 12053 89
all 12054
imp 12055 89
* 1 12052
+ 12057 5
= 364 12058
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
imp 12056 12063
imp 12064 89
imp 12065 89
imp 12048 12066
imp 12067 89
imp 12068 89
imp 12031 12069
imp 12070 89
* 12016 17
s 12072
= 10172 12073
imp 12074 89
all 12075
imp 12076 89
* 1 12073
+ 12078 10170
= 112 12079
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
imp 12077 12084
imp 12085 89
* 12033 17
s 12087
= 10755 12088
imp 12089 89
all 12090
imp 12091 89
* 1 12088
+ 12093 2402
= 112 12094
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
imp 12092 12099
imp 12100 89
* 12050 17
s 12102
= 7 12103
imp 12104 89
all 12105
imp 12106 89
* 1 12103
+ 12108 5
= 112 12109
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
imp 12107 12114
imp 12115 89
imp 12116 89
imp 12101 12117
imp 12118 89
imp 12119 89
imp 12086 12120
imp 12121 89
imp 12071 12122
imp 12014 12123
imp 11108 12124
= 4528 10228
imp 12126 89
all 12127
imp 12128 89
* 1204 1154
s 12130
* 12131 364
s 12132
= 10500 12133
imp 12134 89
all 12135
imp 12136 89
* 1 12133
+ 12138 10498
= 512 12139
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
imp 12137 12144
imp 12145 89
+ 12130 51
s 12147
* 12148 364
s 12149
= 169 12150
imp 12151 89
all 12152
imp 12153 89
* 1 12150
+ 12155 17
= 512 12156
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
imp 12154 12161
imp 12162 89
+ 12130 792
s 12164
* 12165 364
s 12166
= 7 12167
imp 12168 89
all 12169
imp 12170 89
* 1 12167
+ 12172 5
= 512 12173
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
imp 12171 12178
imp 12179 89
imp 12180 89
imp 12163 12181
imp 12182 89
imp 12183 89
imp 12146 12184
imp 12185 89
* 12131 112
s 12187
= 10500 12188
imp 12189 89
all 12190
imp 12191 89
* 1 12188
+ 12193 10498
= 127 12194
imp 12195 89
all 12196
imp 12197 89
imp 12198 89
imp 12192 12199
imp 12200 89
* 12148 112
s 12202
= 169 12203
imp 12204 89
all 12205
imp 12206 89
* 1 12203
+ 12208 17
= 127 12209
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
imp 12207 12214
imp 12215 89
* 12165 112
s 12217
= 7 12218
imp 12219 89
all 12220
imp 12221 89
* 1 12218
+ 12223 5
= 127 12224
imp 12225 89
all 12226
imp 12227 89
imp 12228 89
imp 12222 12229
imp 12230 89
imp 12231 89
imp 12216 12232
imp 12233 89
imp 12234 89
imp 12201 12235
imp 12236 89
imp 12186 12237
imp 12129 12238
imp 11251 12239
all 12240
= 10139 10413
imp 12242 89
all 12243
imp 12244 89
* 1204 1216
s 12246
* 12247 512
s 12248
= 665 12249
imp 12250 89
all 12251
imp 12252 89
* 1 12249
+ 12254 112
= 519 12255
imp 12256 89
all 12257
imp 12258 89
imp 12259 89
imp 12253 12260
imp 12261 89
+ 12246 51
s 12263
* 12264 512
s 12265
= 169 12266
imp 12267 89
all 12268
imp 12269 89
* 1 12266
+ 12271 17
= 519 12272
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
imp 12270 12277
imp 12278 89
+ 12246 792
s 12280
* 12281 512
s 12282
= 7 12283
imp 12284 89
all 12285
imp 12286 89
* 1 12283
+ 12288 5
= 519 12289
imp 12290 89
all 12291
imp 12292 89
imp 12293 89
imp 12287 12294
imp 12295 89
imp 12296 89
imp 12279 12297
imp 12298 89
imp 12299 89
imp 12262 12300
imp 12301 89
* 12247 127
s 12303
= 665 12304
imp 12305 89
all 12306
imp 12307 89
* 1 12304
+ 12309 112
= 364 12310
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
imp 12308 12315
imp 12316 89
* 12264 127
s 12318
= 169 12319
imp 12320 89
all 12321
imp 12322 89
* 1 12319
+ 12324 17
= 364 12325
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
imp 12323 12330
imp 12331 89
* 12281 127
s 12333
= 7 12334
imp 12335 89
all 12336
imp 12337 89
* 1 12334
+ 12339 5
= 364 12340
imp 12341 89
all 12342
imp 12343 89
imp 12344 89
imp 12338 12345
imp 12346 89
imp 12347 89
imp 12332 12348
imp 12349 89
imp 12350 89
imp 12317 12351
imp 12352 89
imp 12302 12353
imp 12245 12354
imp 11390 12355
all 12356
all 12357
* 1204 11252
= 169 12359
imp 12360 89
all 12361
imp 12362 89
imp 12363 3127
all 12364
all 12365
imp 3070 3190
imp 11100 12367
imp 12366 12368
all 12369
all 12370
all 12371
imp 1462 9546
imp 1209 12373
all 12374
all 12375
imp 1534 5484
imp 1233 12377
imp 12376 12378
all 12379
all 12380
all 12381
all 12382
all 12383
imp 8591 748
imp 1209 12385
all 12386
all 12387
imp 3390 1341
imp 1233 12389
imp 12388 12390
all 12391
all 12392
all 12393
all 12394
all 12395
all 12396
= 2402 1218
imp 12398 89
all 12399
imp 12400 89
imp 12401 89
imp 1215 12402
imp 12403 89
imp 12404 748
imp 1209 12405
all 12406
all 12407
= 1453 1243
imp 12409 89
all 12410
imp 12411 89
imp 12412 89
imp 1241 12413
imp 12414 89
= 1453 1260
imp 12416 89
all 12417
imp 12418 89
imp 12419 89
imp 1258 12420
imp 12421 89
= 1453 1277
imp 12423 89
all 12424
imp 12425 89
imp 12426 89
imp 1275 12427
imp 12428 89
imp 12429 89
imp 12422 12430
imp 12431 89
imp 12432 89
imp 12415 12433
imp 12434 89
imp 12435 1341
imp 1233 12436
imp 12408 12437
all 12438
all 12439
all 12440
all 12441
all 12442
all 12443
all 12444
spec 1352 112 4778
spec 12445 17 12446
spec 12397 5 12447
spec 12384 1 12448
spec 1348 11095 12449
spec 12372 519 12450
spec 12358 7923 12451
spec 12241 1453 12452
spec 12125 1216 12453
mp 10346 12454 4778
mp 11861 12455 11958
mp 12010 12456 4778
mp 11917 11959 12457
intro 12458
mp 11920 11921 12459
intro 12460
mp 10812 4778 12461
+ 3314 364
s 12463
+ 12464 1
= 12465 10347
imp 12466 89
all 12467
imp 12468 89
* 1204 12463
s 12470
* 12471 5
s 12472
= 10755 12473
imp 12474 89
all 12475
imp 12476 89
* 1 12473
+ 12478 2402
= 17 12479
imp 12480 89
all 12481
imp 12482 89
imp 12483 89
imp 12477 12484
imp 12485 89
+ 12470 51
s 12487
* 12488 5
s 12489
= 10197 12490
imp 12491 89
all 12492
imp 12493 89
* 1 12490
+ 12495 1453
= 17 12496
imp 12497 89
all 12498
imp 12499 89
imp 12500 89
imp 12494 12501
imp 12502 89
+ 12470 792
s 12504
* 12505 5
s 12506
= 10139 12507
imp 12508 89
all 12509
imp 12510 89
* 1 12507
+ 12512 1216
= 17 12513
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
imp 12511 12518
imp 12519 89
imp 12520 89
imp 12503 12521
imp 12522 89
imp 12523 89
imp 12486 12524
imp 12525 89
imp 12526 89
imp 12469 12527
imp 12528 89
+ 1091 127
spec 10846 12530 4778
+ 4483 512
s 12532
+ 12533 1
= 12534 5
imp 12535 89
all 12536
imp 12537 89
+ 561 1091
+ 563 3314
= 12540 1
+ 127 519
+ 51 12542
+ 51 12543
= 1 10347
= 10347 1
+ 51 519
+ 51 127
+ 12547 12548
+ 51 690
+ 51 364
+ 12550 12551
= 12552 1
+ 519 12548
+ 51 12554
+ 690 12551
+ 51 12556
= 12557 216
= 12556 1
+ 519 127
+ 51 12560
+ 690 364
+ 51 12562
= 12563 216
+ 690 1
+ 1 690
= 12565 12566
spec 15 519 4778
spec 12567 127 12568
refl 12561
law 12570
subst 12564 12560 12542 12569 12571
+ 690 216
+ 51 12565
= 12573 12574
+ 739 8
+ 739 1
+ 5 12577
= 12576 12578
all 12579
spec 34 519 4778
spec 12580 51 12581
spec 12575 127 12582
subst 12559 12561 12543 12572 12583
refl 12555
law 12585
subst 12558 12554 12543 12584 12586
+ 12550 1
= 12588 12574
+ 51 5
+ 12590 1
+ 51 8
= 12591 12592
all 12593
spec 23 51 4778
spec 12594 519 12595
spec 12589 12548 12596
subst 12553 12555 12544 12587 12597
+ 12547 561
+ 12550 563
= 12600 12588
= 563 1
+ 127 51
+ 364 1
+ 1 364
= 12604 12605
spec 15 127 4778
spec 12606 51 12607
+ 364 51
= 1 12609
= 12609 1
+ 127 0
s 12612
+ 364 0
s 12614
= 12615 193
add0 127
law 12617
refl 12613
law 12619
subst 12616 12612 127 12618 12620
addS 127 0
law 12622
subst 12611 12613 561 12621 12623
refl 12603
law 12625
subst 12610 12603 561 12624 12626
subst 12602 12603 12548 12608 12627
refl 12599
law 12629
subst 12601 561 12548 12628 12630
+ 1 563
= 10347 12632
= 3314 1
+ 519 51
spec 12567 51 12568
+ 690 51
= 1 12637
= 12637 1
+ 519 0
s 12640
+ 690 0
s 12642
= 12643 193
add0 519
law 12645
refl 12641
law 12647
subst 12644 12640 519 12646 12648
addS 519 0
law 12650
subst 12639 12641 1091 12649 12651
refl 12635
law 12653
subst 12638 12635 1091 12652 12654
subst 12634 12635 12547 12636 12655
subst 12633 1091 12547 12656 11955
subst 12546 12599 12549 12631 12657
subst 12546 12549 12544 12598 12658
subst 12545 11095 12544 12659 11955
+ 12548 12547
+ 12551 12550
= 12662 1
+ 127 12547
+ 51 12664
+ 364 12550
+ 51 12666
= 12667 216
+ 364 216
+ 51 12604
= 12669 12670
+ 512 8
+ 5 4478
= 12672 12673
all 12674
spec 34 127 4778
spec 12675 51 12676
spec 12671 519 12677
refl 12665
law 12679
subst 12668 12664 12543 12678 12680
+ 12551 1
= 12682 12670
spec 12594 127 12595
spec 12683 12547 12684
subst 12663 12665 12544 12681 12685
+ 12548 1091
+ 12551 3314
= 12688 12682
refl 12687
law 12690
subst 12689 1091 12547 12656 12691
+ 1 3314
= 12540 12693
refl 12539
law 12695
subst 12694 561 12548 12628 12696
subst 12541 12687 12661 12692 12697
subst 12541 12661 12544 12686 12698
subst 12541 12544 11095 12660 12699
+ 864 4483
= 7 12701
imp 12702 89
all 12703
imp 12704 89
+ 127 1091
+ 364 3314
= 12707 1
= 1 12463
= 12463 1
+ 12547 127
+ 12550 364
= 12712 1
spec 12589 127 12596
subst 12713 12561 12543 12572 12714
= 12463 12605
refl 12530
law 12717
subst 12716 1091 12547 12656 12718
subst 12710 12711 12543 12715 12719
subst 12709 12530 12543 12720 12718
= 12707 12604
refl 12706
law 12723
subst 12722 1091 12547 12656 12724
subst 12708 12664 12543 12678 12725
subst 12708 12543 12530 12721 12726
+ 512 4483
s 12728
+ 12729 1
+ 864 5
= 12730 12731
imp 12732 89
all 12733
imp 12734 89
imp 11933 12735
imp 9407 12736
= 2078 1091
imp 12738 89
all 12739
imp 12740 89
+ 519 17
s 12742
+ 12743 1
+ 1091 5
= 12744 12745
imp 12746 89
all 12747
imp 12748 89
imp 108 12749
imp 12741 12750
all 12751
= 4099 112
imp 12753 89
all 12754
imp 12755 89
+ 690 17
s 12757
+ 12758 1
= 12759 135
imp 12760 89
all 12761
imp 12762 89
imp 108 12763
imp 12756 12764
all 12765
all 12766
spec 731 127 4778
spec 12767 561 12768
spec 12752 1091 12769
spec 12737 1091 12770
spec 92 561 4778
mp 9291 12771 12772
mp 11925 12773 11950
subst 12705 12706 12530 12727 12774
subst 12538 12539 11095 12700 12775
mp 12469 4778 12776
* 12471 112
s 12778
= 10755 12779
imp 12780 89
all 12781
imp 12782 89
* 1 12779
+ 12784 2402
= 127 12785
imp 12786 89
all 12787
imp 12788 89
imp 12789 89
imp 12783 12790
imp 12791 89
* 12488 112
s 12793
= 10197 12794
imp 12795 89
all 12796
imp 12797 89
* 1 12794
+ 12799 1453
= 127 12800
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
imp 12798 12805
imp 12806 89
* 12505 112
s 12808
= 10139 12809
imp 12810 89
all 12811
imp 12812 89
* 1 12809
+ 12814 1216
= 127 12815
imp 12816 89
all 12817
imp 12818 89
imp 12819 89
imp 12813 12820
imp 12821 89
imp 12822 89
imp 12807 12823
imp 12824 89
imp 12825 89
imp 12792 12826
imp 12827 89
= 12534 10422
imp 12829 89
all 12830
imp 12831 89
* 1204 12532
s 12833
* 12834 127
s 12835
= 10813 12836
imp 12837 89
all 12838
imp 12839 89
* 1 12836
+ 12841 2880
= 364 12842
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
imp 12840 12847
imp 12848 89
+ 12833 51
s 12850
* 12851 127
s 12852
= 10697 12853
imp 12854 89
all 12855
imp 12856 89
* 1 12853
+ 12858 2085
= 364 12859
imp 12860 89
all 12861
imp 12862 89
imp 12863 89
imp 12857 12864
imp 12865 89
+ 12833 792
s 12867
* 12868 127
s 12869
= 7 12870
imp 12871 89
all 12872
imp 12873 89
* 1 12870
+ 12875 5
= 364 12876
imp 12877 89
all 12878
imp 12879 89
imp 12880 89
imp 12874 12881
imp 12882 89
imp 12883 89
imp 12866 12884
imp 12885 89
imp 12886 89
imp 12849 12887
imp 12888 89
* 12834 17
s 12890
= 10813 12891
imp 12892 89
all 12893
imp 12894 89
* 1 12891
+ 12896 2880
= 112 12897
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
imp 12895 12902
imp 12903 89
* 12851 17
s 12905
= 10697 12906
imp 12907 89
all 12908
imp 12909 89
* 1 12906
+ 12911 2085
= 112 12912
imp 12913 89
all 12914
imp 12915 89
imp 12916 89
imp 12910 12917
imp 12918 89
* 12868 17
s 12920
= 7 12921
imp 12922 89
all 12923
imp 12924 89
* 1 12921
+ 12926 5
= 112 12927
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
imp 12925 12932
imp 12933 89
imp 12934 89
imp 12919 12935
imp 12936 89
imp 12937 89
imp 12904 12938
imp 12939 89
imp 12889 12940
imp 12832 12941
imp 11108 12942
+ 4527 519
s 12944
+ 12945 1
= 12946 10228
imp 12947 89
all 12948
imp 12949 89
* 1204 12944
s 12951
* 12952 364
s 12953
= 10904 12954
imp 12955 89
all 12956
imp 12957 89
* 1 12954
+ 12959 2887
= 512 12960
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
imp 12958 12965
imp 12966 89
+ 12951 51
s 12968
* 12969 364
s 12970
= 169 12971
imp 12972 89
all 12973
imp 12974 89
* 1 12971
+ 12976 17
= 512 12977
imp 12978 89
all 12979
imp 12980 89
imp 12981 89
imp 12975 12982
imp 12983 89
+ 12951 792
s 12985
* 12986 364
s 12987
= 7 12988
imp 12989 89
all 12990
imp 12991 89
* 1 12988
+ 12993 5
= 512 12994
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
imp 12992 12999
imp 13000 89
imp 13001 89
imp 12984 13002
imp 13003 89
imp 13004 89
imp 12967 13005
imp 13006 89
* 12952 112
s 13008
= 10904 13009
imp 13010 89
all 13011
imp 13012 89
* 1 13009
+ 13014 2887
= 127 13015
imp 13016 89
all 13017
imp 13018 89
imp 13019 89
imp 13013 13020
imp 13021 89
* 12969 112
s 13023
= 169 13024
imp 13025 89
all 13026
imp 13027 89
* 1 13024
+ 13029 17
= 127 13030
imp 13031 89
all 13032
imp 13033 89
imp 13034 89
imp 13028 13035
imp 13036 89
* 12986 112
s 13038
= 7 13039
imp 13040 89
all 13041
imp 13042 89
* 1 13039
+ 13044 5
= 127 13045
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
imp 13043 13050
imp 13051 89
imp 13052 89
imp 13037 13053
imp 13054 89
imp 13055 89
imp 13022 13056
imp 13057 89
imp 13007 13058
imp 12950 13059
imp 11251 13060
all 13061
+ 7589 690
s 13063
+ 13064 1
= 13065 10413
imp 13066 89
all 13067
imp 13068 89
* 1204 13063
s 13070
* 13071 512
s 13072
= 665 13073
imp 13074 89
all 13075
imp 13076 89
* 1 13073
+ 13078 112
= 519 13079
imp 13080 89
all 13081
imp 13082 89
imp 13083 89
imp 13077 13084
imp 13085 89
+ 13070 51
s 13087
* 13088 512
s 13089
= 169 13090
imp 13091 89
all 13092
imp 13093 89
* 1 13090
+ 13095 17
= 519 13096
imp 13097 89
all 13098
imp 13099 89
imp 13100 89
imp 13094 13101
imp 13102 89
+ 13070 792
s 13104
* 13105 512
s 13106
= 7 13107
imp 13108 89
all 13109
imp 13110 89
* 1 13107
+ 13112 5
= 519 13113
imp 13114 89
all 13115
imp 13116 89
imp 13117 89
imp 13111 13118
imp 13119 89
imp 13120 89
imp 13103 13121
imp 13122 89
imp 13123 89
imp 13086 13124
imp 13125 89
* 13071 127
s 13127
= 665 13128
imp 13129 89
all 13130
imp 13131 89
* 1 13128
+ 13133 112
= 364 13134
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
imp 13132 13139
imp 13140 89
* 13088 127
s 13142
= 169 13143
imp 13144 89
all 13145
imp 13146 89
* 1 13143
+ 13148 17
= 364 13149
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
imp 13147 13154
imp 13155 89
* 13105 127
s 13157
= 7 13158
imp 13159 89
all 13160
imp 13161 89
* 1 13158
+ 13163 5
= 364 13164
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
imp 13162 13169
imp 13170 89
imp 13171 89
imp 13156 13172
imp 13173 89
imp 13174 89
imp 13141 13175
imp 13176 89
imp 13126 13177
imp 13069 13178
imp 11390 13179
all 13180
all 13181
spec 12372 12530 12450
spec 13182 2085 13183
spec 13062 1216 13184
spec 12943 1154 13185
mp 10346 13186 4778
mp 12469 13187 12776
mp 12828 13188 4778
mp 12526 12777 13189
intro 13190
mp 12529 12531 13191
intro 13192
mp 10848 12462 13193
intro 13194
mp 10851 11857 13195
intro 13196
mp 10404 4778 4778
intro 13198
intro 13199
mp 10406 4778 13200
intro 13201
dne 13202
mp 10404 13197 13203
intro 13204
mp 10346 4778 4778
intro 13206
intro 13207
mp 10406 4778 13208
intro 13209
dne 13210
mp 10346 13205 13211
intro 13212
mp 10407 13213 4778
mp 10785 4778 13214
intro 13215
gen 13216
mp 10409 4778 13217
intro 13218
dne 13219
mp 10727 4778 13220
intro 13221
gen 13222
mp 10412 10672 13223
intro 13224
dne 13225
intro 13226
= 10197 9151
imp 13228 89
all 13229
imp 13230 89
+ 9156 1453
= 364 13232
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
imp 13231 13237
imp 13238 89
= 4528 9166
imp 13240 89
all 13241
imp 13242 89
+ 9171 1154
= 364 13244
imp 13245 89
all 13246
imp 13247 89
imp 13248 89
imp 13243 13249
imp 13250 89
= 4484 9181
imp 13252 89
all 13253
imp 13254 89
+ 9186 739
= 364 13256
imp 13257 89
all 13258
imp 13259 89
imp 13260 89
imp 13255 13261
imp 13262 89
imp 13263 89
imp 13251 13264
imp 13265 89
imp 13266 89
imp 13239 13267
imp 13268 89
* 9994 127
s 13270
= 7 13271
imp 13272 89
all 13273
imp 13274 89
* 1 13271
+ 13276 5
= 364 13277
imp 13278 89
all 13279
imp 13280 89
imp 13281 89
imp 13275 13282
imp 13283 89
imp 699 13284
imp 7182 13285
all 13286
all 13287
= 10697 3141
imp 13289 89
all 13290
imp 13291 89
+ 3146 2085
= 512 13293
imp 13294 89
all 13295
imp 13296 89
imp 13297 89
imp 13292 13298
imp 13299 89
= 10139 3156
imp 13301 89
all 13302
imp 13303 89
+ 3161 1216
= 512 13305
imp 13306 89
all 13307
imp 13308 89
imp 13309 89
imp 13304 13310
imp 13311 89
imp 13312 3185
imp 13313 89
imp 13314 89
imp 13300 13315
imp 13316 89
* 1204 12530
s 13318
* 13319 17
s 13320
= 10697 13321
imp 13322 89
all 13323
imp 13324 89
* 1 13321
+ 13326 2085
= 112 13327
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
imp 13325 13332
imp 13333 89
+ 13318 51
s 13335
* 13336 17
s 13337
= 10139 13338
imp 13339 89
all 13340
imp 13341 89
* 1 13338
+ 13343 1216
= 112 13344
imp 13345 89
all 13346
imp 13347 89
imp 13348 89
imp 13342 13349
imp 13350 89
+ 13318 792
s 13352
* 13353 17
s 13354
= 7 13355
imp 13356 89
all 13357
imp 13358 89
* 1 13355
+ 13360 5
= 112 13361
imp 13362 89
all 13363
imp 13364 89
imp 13365 89
imp 13359 13366
imp 13367 89
imp 13368 89
imp 13351 13369
imp 13370 89
imp 13371 89
imp 13334 13372
imp 13373 89
imp 13317 13374
imp 9204 13375
imp 13288 13376
* 1204 4527
+ 13378 17
s 13379
* 13380 364
s 13381
= 7 13382
imp 13383 89
all 13384
imp 13385 89
* 1 13382
+ 13387 5
= 512 13388
imp 13389 89
all 13390
imp 13391 89
imp 13392 89
imp 13386 13393
imp 13394 89
imp 748 13395
imp 7256 13396
all 13397
all 13398
= 10755 9295
imp 13400 89
all 13401
imp 13402 89
+ 9300 2402
= 519 13404
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
imp 13403 13409
imp 13410 89
imp 13411 9346
imp 13412 89
= 169 12794
imp 13414 89
all 13415
imp 13416 89
+ 12799 17
= 127 13418
imp 13419 89
all 13420
imp 13421 89
imp 13422 89
imp 13417 13423
imp 13424 89
= 7 12809
imp 13426 89
all 13427
imp 13428 89
+ 12814 5
= 127 13430
imp 13431 89
all 13432
imp 13433 89
imp 13434 89
imp 13429 13435
imp 13436 89
imp 13437 89
imp 13425 13438
imp 13439 89
imp 13440 89
imp 12792 13441
imp 13442 89
imp 13413 13443
imp 9291 13444
imp 13399 13445
all 13446
* 1204 7589
+ 13448 17
s 13449
* 13450 512
s 13451
= 7 13452
imp 13453 89
all 13454
imp 13455 89
* 1 13452
+ 13457 5
= 519 13458
imp 13459 89
all 13460
imp 13461 89
imp 13462 89
imp 13456 13463
imp 13464 89
imp 1163 13465
imp 7333 13466
all 13467
all 13468
= 665 12836
imp 13470 89
all 13471
imp 13472 89
+ 12841 112
= 364 13474
imp 13475 89
all 13476
imp 13477 89
imp 13478 89
imp 13473 13479
imp 13480 89
= 169 12853
imp 13482 89
all 13483
imp 13484 89
+ 12858 17
= 364 13486
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
imp 13485 13491
imp 13492 89
imp 13493 12884
imp 13494 89
imp 13495 89
imp 13481 13496
imp 13497 89
imp 9458 13498
imp 9407 13499
imp 13469 13500
all 13501
all 13502
* 1204 7786
+ 13504 17
s 13505
* 13506 519
s 13507
= 7 13508
imp 13509 89
all 13510
imp 13511 89
* 1 13508
+ 13513 5
= 690 13514
imp 13515 89
all 13516
imp 13517 89
imp 13518 89
imp 13512 13519
imp 13520 89
imp 1225 13521
imp 9519 13522
all 13523
all 13524
+ 4527 127
* 1204 13526
s 13527
* 13528 364
s 13529
= 665 13530
imp 13531 89
all 13532
imp 13533 89
* 1 13530
+ 13535 112
= 512 13536
imp 13537 89
all 13538
imp 13539 89
imp 13540 89
imp 13534 13541
imp 13542 89
+ 13527 51
s 13544
* 13545 364
s 13546
= 169 13547
imp 13548 89
all 13549
imp 13550 89
* 1 13547
+ 13552 17
= 512 13553
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
imp 13551 13558
imp 13559 89
+ 13527 792
s 13561
* 13562 364
s 13563
= 7 13564
imp 13565 89
all 13566
imp 13567 89
* 1 13564
+ 13569 5
= 512 13570
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
imp 13568 13575
imp 13576 89
imp 13577 89
imp 13560 13578
imp 13579 89
imp 13580 89
imp 13543 13581
imp 13582 89
imp 1290 13583
imp 7705 13584
imp 13525 13585
all 13586
all 13587
all 13588
* 1204 7923
+ 13590 17
s 13591
* 13592 690
s 13593
= 7 13594
imp 13595 89
all 13596
imp 13597 89
* 1 13594
+ 13599 5
= 739 13600
imp 13601 89
all 13602
imp 13603 89
imp 13604 89
imp 13598 13605
imp 13606 89
imp 1462 13607
imp 1209 13608
all 13609
all 13610
+ 7589 127
* 1204 13612
s 13613
* 13614 512
s 13615
= 665 13616
imp 13617 89
all 13618
imp 13619 89
* 1 13616
+ 13621 112
= 519 13622
imp 13623 89
all 13624
imp 13625 89
imp 13626 89
imp 13620 13627
imp 13628 89
+ 13613 51
s 13630
* 13631 512
s 13632
= 169 13633
imp 13634 89
all 13635
imp 13636 89
* 1 13633
+ 13638 17
= 519 13639
imp 13640 89
all 13641
imp 13642 89
imp 13643 89
imp 13637 13644
imp 13645 89
+ 13613 792
s 13647
* 13648 512
s 13649
= 7 13650
imp 13651 89
all 13652
imp 13653 89
* 1 13650
+ 13655 5
= 519 13656
imp 13657 89
all 13658
imp 13659 89
imp 13660 89
imp 13654 13661
imp 13662 89
imp 13663 89
imp 13646 13664
imp 13665 89
imp 13666 89
imp 13629 13667
imp 13668 89
imp 1534 13669
imp 1233 13670
imp 13611 13671
all 13672
all 13673
all 13674
all 13675
imp 8591 1479
imp 1209 13677
all 13678
all 13679
imp 3390 1592
imp 1233 13681
imp 13680 13682
all 13683
all 13684
all 13685
all 13686
all 13687
= 1216 1472
imp 13689 89
all 13690
imp 13691 89
imp 13692 89
imp 1470 13693
imp 13694 89
imp 9573 13695
imp 1209 13696
all 13697
all 13698
= 739 1545
imp 13700 89
all 13701
imp 13702 89
imp 13703 89
imp 1543 13704
imp 13705 89
= 739 1562
imp 13707 89
all 13708
imp 13709 89
imp 13710 89
imp 1560 13711
imp 13712 89
= 739 1579
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
imp 1577 13718
imp 13719 89
imp 13720 89
imp 13713 13721
imp 13722 89
imp 13723 89
imp 13706 13724
imp 13725 89
imp 2828 13726
imp 1233 13727
imp 13699 13728
all 13729
all 13730
all 13731
all 13732
all 13733
all 13734
* 168 2402
s 13736
= 7 13737
imp 13738 89
all 13739
imp 13740 89
* 1 13737
+ 13742 5
= 2880 13743
imp 13744 89
all 13745
imp 13746 89
imp 13747 89
imp 13741 13748
imp 13749 89
imp 13750 1479
imp 1209 13751
all 13752
all 13753
imp 8152 1592
imp 1233 13755
imp 13754 13756
all 13757
all 13758
all 13759
all 13760
all 13761
all 13762
all 13763
= 2887 1455
imp 13765 89
all 13766
imp 13767 89
imp 13768 89
imp 1452 13769
imp 13770 89
imp 13771 1479
imp 1209 13772
all 13773
all 13774
= 2402 1491
imp 13776 89
all 13777
imp 13778 89
imp 13779 89
imp 1489 13780
imp 13781 89
= 2402 1506
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
imp 1504 13787
imp 13788 89
= 2402 1521
imp 13790 89
all 13791
imp 13792 89
imp 13793 89
imp 1519 13794
imp 13795 89
imp 13796 89
imp 13789 13797
imp 13798 89
imp 13799 89
imp 13782 13800
imp 13801 89
imp 13802 1592
imp 1233 13803
imp 13775 13804
all 13805
all 13806
all 13807
all 13808
all 13809
all 13810
all 13811
all 13812
spec 1604 127 4778
spec 13813 112 13814
spec 13764 5 13815
spec 13735 1 13816
spec 13688 563 13817
spec 13676 168 13818
spec 13589 17 13819
spec 13503 1216 13820
spec 13447 739 13821
spec 13377 690 13822
mp 9981 13823 4778
mp 9087 13824 9148
mp 13269 13825 4778
mp 10337 13227 13826
intro 13827
= 7788 9409
imp 13829 89
all 13830
imp 13831 89
+ 9414 7786
= 690 13833
imp 13834 89
all 13835
imp 13836 89
imp 13837 89
imp 13832 13838
imp 13839 89
= 10139 9424
imp 13841 89
all 13842
imp 13843 89
+ 9429 1216
= 690 13845
imp 13846 89
all 13847
imp 13848 89
imp 13849 89
imp 13844 13850
imp 13851 89
= 4528 9439
imp 13853 89
all 13854
imp 13855 89
+ 9444 1154
= 690 13857
imp 13858 89
all 13859
imp 13860 89
imp 13861 89
imp 13856 13862
imp 13863 89
imp 13864 89
imp 13852 13865
imp 13866 89
imp 13867 89
imp 13840 13868
imp 13869 89
imp 1225 763
imp 9519 13871
all 13872
all 13873
= 7925 1622
imp 13875 89
all 13876
imp 13877 89
+ 1627 7923
= 739 13879
imp 13880 89
all 13881
imp 13882 89
imp 13883 89
imp 13878 13884
imp 13885 89
= 10197 1639
imp 13887 89
all 13888
imp 13889 89
+ 1644 1453
= 739 13891
imp 13892 89
all 13893
imp 13894 89
imp 13895 89
imp 13890 13896
imp 13897 89
imp 13898 1712
imp 13899 89
imp 13900 89
imp 13886 13901
imp 13902 89
* 1620 17
s 13904
= 7925 13905
imp 13906 89
all 13907
imp 13908 89
* 1 13905
+ 13910 7923
= 112 13911
imp 13912 89
all 13913
imp 13914 89
imp 13915 89
imp 13909 13916
imp 13917 89
* 1637 17
s 13919
= 10197 13920
imp 13921 89
all 13922
imp 13923 89
* 1 13920
+ 13925 1453
= 112 13926
imp 13927 89
all 13928
imp 13929 89
imp 13930 89
imp 13924 13931
imp 13932 89
* 1654 17
s 13934
= 7 13935
imp 13936 89
all 13937
imp 13938 89
* 1 13935
+ 13940 5
= 112 13941
imp 13942 89
all 13943
imp 13944 89
imp 13945 89
imp 13939 13946
imp 13947 89
imp 13948 89
imp 13933 13949
imp 13950 89
imp 13951 89
imp 13918 13952
imp 13953 89
imp 13903 13954
imp 12741 13955
imp 13874 13956
= 169 13378
imp 13958 89
all 13959
imp 13960 89
imp 1462 2748
imp 13961 13962
all 13963
all 13964
* 11862 739
s 13966
= 10114 13967
imp 13968 89
all 13969
imp 13970 89
* 1 13967
+ 13972 10112
= 1154 13973
imp 13974 89
all 13975
imp 13976 89
imp 13977 89
imp 13971 13978
imp 13979 89
* 11879 739
s 13981
= 169 13982
imp 13983 89
all 13984
imp 13985 89
* 1 13982
+ 13987 17
= 1154 13988
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
imp 13986 13993
imp 13994 89
* 11896 739
s 13996
= 7 13997
imp 13998 89
all 13999
imp 14000 89
* 1 13997
+ 14002 5
= 1154 14003
imp 14004 89
all 14005
imp 14006 89
imp 14007 89
imp 14001 14008
imp 14009 89
imp 14010 89
imp 13995 14011
imp 14012 89
imp 14013 89
imp 13980 14014
imp 14015 89
= 169 11976
imp 14017 89
all 14018
imp 14019 89
+ 11981 17
= 127 14021
imp 14022 89
all 14023
imp 14024 89
imp 14025 89
imp 14020 14026
imp 14027 89
= 7 11991
imp 14029 89
all 14030
imp 14031 89
+ 11996 5
= 127 14033
imp 14034 89
all 14035
imp 14036 89
imp 14037 89
imp 14032 14038
imp 14039 89
imp 14040 89
imp 14028 14041
imp 14042 89
imp 14043 89
imp 11974 14044
imp 14045 89
imp 14016 14046
imp 11925 14047
imp 13965 14048
all 14049
= 169 13448
imp 14051 89
all 14052
imp 14053 89
imp 8591 528
imp 14054 14055
all 14056
all 14057
* 12016 1154
s 14059
= 665 14060
imp 14061 89
all 14062
imp 14063 89
* 1 14060
+ 14065 112
= 1216 14066
imp 14067 89
all 14068
imp 14069 89
imp 14070 89
imp 14064 14071
imp 14072 89
* 12033 1154
s 14074
= 169 14075
imp 14076 89
all 14077
imp 14078 89
* 1 14075
+ 14080 17
= 1216 14081
imp 14082 89
all 14083
imp 14084 89
imp 14085 89
imp 14079 14086
imp 14087 89
* 12050 1154
s 14089
= 7 14090
imp 14091 89
all 14092
imp 14093 89
* 1 14090
+ 14095 5
= 1216 14096
imp 14097 89
all 14098
imp 14099 89
imp 14100 89
imp 14094 14101
imp 14102 89
imp 14103 89
imp 14088 14104
imp 14105 89
imp 14106 89
imp 14073 14107
imp 14108 89
= 665 12018
imp 14110 89
all 14111
imp 14112 89
+ 12023 112
= 364 14114
imp 14115 89
all 14116
imp 14117 89
imp 14118 89
imp 14113 14119
imp 14120 89
= 169 12035
imp 14122 89
all 14123
imp 14124 89
+ 12040 17
= 364 14126
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
imp 14125 14131
imp 14132 89
imp 14133 12066
imp 14134 89
imp 14135 89
imp 14121 14136
imp 14137 89
imp 14109 14138
imp 11929 14139
imp 14058 14140
all 14141
all 14142
= 169 13504
imp 14144 89
all 14145
imp 14146 89
imp 9573 699
imp 14147 14148
all 14149
all 14150
imp 2828 3190
imp 7988 14152
imp 14151 14153
all 14154
all 14155
all 14156
imp 13750 748
imp 1209 14158
all 14159
all 14160
imp 8152 1341
imp 1233 14162
imp 14161 14163
all 14164
all 14165
all 14166
all 14167
* 168 2880
s 14169
= 7 14170
imp 14171 89
all 14172
imp 14173 89
* 1 14170
+ 14175 5
= 2887 14176
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
imp 14174 14181
imp 14182 89
imp 14183 9546
imp 1209 14184
all 14185
all 14186
imp 8391 5484
imp 1233 14188
imp 14187 14189
all 14190
all 14191
all 14192
all 14193
all 14194
* 168 2887
s 14196
= 7 14197
imp 14198 89
all 14199
imp 14200 89
* 1 14197
+ 14202 5
= 8210 14203
imp 14204 89
all 14205
imp 14206 89
imp 14207 89
imp 14201 14208
imp 14209 89
imp 14210 748
imp 1209 14211
all 14212
all 14213
imp 8646 1341
imp 1233 14215
imp 14214 14216
all 14217
all 14218
all 14219
all 14220
all 14221
all 14222
= 8449 1218
imp 14224 89
all 14225
imp 14226 89
imp 14227 89
imp 1215 14228
imp 14229 89
imp 14230 748
imp 1209 14231
all 14232
all 14233
= 2887 1243
imp 14235 89
all 14236
imp 14237 89
imp 14238 89
imp 1241 14239
imp 14240 89
= 2887 1260
imp 14242 89
all 14243
imp 14244 89
imp 14245 89
imp 1258 14246
imp 14247 89
= 2887 1277
imp 14249 89
all 14250
imp 14251 89
imp 14252 89
imp 1275 14253
imp 14254 89
imp 14255 89
imp 14248 14256
imp 14257 89
imp 14258 89
imp 14241 14259
imp 14260 89
imp 14261 1341
imp 1233 14262
imp 14234 14263
all 14264
all 14265
all 14266
all 14267
all 14268
all 14269
all 14270
spec 1352 519 4778
spec 14271 512 14272
spec 14223 5 14273
spec 14195 1 14274
spec 14168 563 14275
spec 14157 364 14276
spec 14143 7589 14277
spec 14050 1154 14278
spec 13957 739 14279
mp 7336 14280 4778
spec 92 563 4778
mp 9407 14281 14282
mp 13870 14283 4778
mp 10279 13828 14284
intro 14285
imp 2708 13285
all 14287
all 14288
= 562 7589
imp 14290 89
all 14291
imp 14292 89
imp 14293 8326
all 14294
all 14295
all 14296
all 14297
+ 7589 364
= 562 14299
imp 14300 89
all 14301
imp 14302 89
imp 14303 2719
all 14304
all 14305
all 14306
all 14307
imp 3014 14308
imp 14298 14309
imp 14289 14310
imp 13874 14311
imp 2735 13962
all 14313
all 14314
imp 748 2769
imp 2708 14316
all 14317
all 14318
imp 2777 8565
all 14320
all 14321
all 14322
all 14323
imp 1233 3563
all 14325
all 14326
all 14327
all 14328
imp 14329 3110
imp 14324 14330
imp 14319 14331
imp 14315 14332
all 14333
= 519 2741
imp 14335 89
all 14336
imp 14337 89
imp 14338 89
imp 2739 14339
imp 14340 89
imp 8591 14341
imp 2735 14342
all 14343
all 14344
= 519 2762
imp 14346 89
all 14347
imp 14348 89
imp 14349 89
imp 2760 14350
imp 14351 89
imp 1163 14352
imp 2708 14353
all 14354
all 14355
imp 2777 8820
all 14357
all 14358
all 14359
all 14360
imp 1233 3003
all 14362
all 14363
all 14364
all 14365
= 739 3027
imp 14367 89
all 14368
imp 14369 89
imp 14370 89
imp 3025 14371
imp 14372 89
= 739 3042
imp 14374 89
all 14375
imp 14376 89
imp 14377 89
imp 3040 14378
imp 14379 89
= 739 3057
imp 14381 89
all 14382
imp 14383 89
imp 14384 89
imp 3055 14385
imp 14386 89
imp 14387 89
imp 14380 14388
imp 14389 89
imp 14390 89
imp 14373 14391
imp 14392 89
= 1216 2527
imp 14394 89
all 14395
imp 14396 89
imp 14397 89
imp 2526 14398
imp 14399 89
= 1216 2539
imp 14401 89
all 14402
imp 14403 89
imp 14404 89
imp 2538 14405
imp 14406 89
= 1216 2551
imp 14408 89
all 14409
imp 14410 89
imp 14411 89
imp 2550 14412
imp 14413 89
imp 14414 89
imp 14407 14415
imp 14416 89
imp 14417 89
imp 14400 14418
imp 14419 89
imp 14420 89
imp 2021 14421
imp 14422 89
imp 14423 89
all 14424
imp 14425 89
imp 2014 14426
imp 2017 14427
all 14428
= 2085 2583
imp 14430 89
all 14431
imp 14432 89
imp 14433 89
imp 2582 14434
imp 14435 89
= 2085 2595
imp 14437 89
all 14438
imp 14439 89
imp 14440 89
imp 2594 14441
imp 14442 89
= 2085 2607
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
imp 2606 14448
imp 14449 89
imp 14450 89
imp 14443 14451
imp 14452 89
imp 14453 89
imp 14436 14454
imp 14455 89
imp 14456 89
imp 2077 14457
imp 14458 89
imp 14459 89
all 14460
imp 14461 89
= 2085 2631
imp 14463 89
all 14464
imp 14465 89
imp 14466 89
imp 2630 14467
imp 14468 89
= 2085 2643
imp 14470 89
all 14471
imp 14472 89
imp 14473 89
imp 2642 14474
imp 14475 89
= 2085 2655
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
imp 2654 14481
imp 14482 89
imp 14483 89
imp 14476 14484
imp 14485 89
imp 14486 89
imp 14469 14487
imp 14488 89
imp 14489 89
imp 2077 14490
imp 14491 89
imp 14492 89
all 14493
imp 14494 89
imp 14495 89
imp 14462 14496
imp 14497 89
imp 14498 89
all 14499
imp 14500 89
imp 2017 14501
imp 2073 14502
all 14503
all 14504
imp 14505 89
imp 14429 14506
imp 14507 89
imp 14508 89
imp 2016 14509
imp 14510 89
imp 14393 14511
imp 3019 14512
all 14513
all 14514
all 14515
all 14516
imp 14366 14517
imp 14361 14518
imp 14356 14519
imp 14345 14520
all 14521
all 14522
imp 9573 2748
imp 2735 14524
all 14525
all 14526
imp 1225 2769
imp 2708 14528
all 14529
all 14530
* 1235 2880
s 14532
= 665 14533
imp 14534 89
all 14535
imp 14536 89
* 1 14533
+ 14538 112
= 2887 14539
imp 14540 89
all 14541
imp 14542 89
imp 14543 89
imp 14537 14544
imp 14545 89
* 1252 2880
s 14547
= 169 14548
imp 14549 89
all 14550
imp 14551 89
* 1 14548
+ 14553 17
= 2887 14554
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
imp 14552 14559
imp 14560 89
* 1269 2880
s 14562
= 7 14563
imp 14564 89
all 14565
imp 14566 89
* 1 14563
+ 14568 5
= 2887 14569
imp 14570 89
all 14571
imp 14572 89
imp 14573 89
imp 14567 14574
imp 14575 89
imp 14576 89
imp 14561 14577
imp 14578 89
imp 14579 89
imp 14546 14580
imp 14581 89
= 169 8444
imp 14583 89
all 14584
imp 14585 89
+ 8450 17
= 8449 14587
imp 14588 89
all 14589
imp 14590 89
imp 14591 89
imp 14586 14592
imp 14593 89
= 793 8460
imp 14595 89
all 14596
imp 14597 89
+ 8465 51
= 8449 14599
imp 14600 89
all 14601
imp 14602 89
imp 14603 89
imp 14598 14604
imp 14605 89
= 665 8475
imp 14607 89
all 14608
imp 14609 89
+ 8480 112
= 8449 14611
imp 14612 89
all 14613
imp 14614 89
imp 14615 89
imp 14610 14616
imp 14617 89
imp 14618 89
imp 14606 14619
imp 14620 89
imp 14621 89
imp 14594 14622
imp 14623 89
imp 14624 89
imp 2021 14625
imp 14626 89
imp 14627 89
all 14628
imp 14629 89
imp 2014 14630
imp 2017 14631
all 14632
* 1751 8704
s 14634
= 2078 14635
imp 14636 89
all 14637
imp 14638 89
* 1 14635
+ 14640 519
= 8907 14641
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
imp 14639 14646
imp 14647 89
* 1768 8704
s 14649
= 665 14650
imp 14651 89
all 14652
imp 14653 89
* 1 14650
+ 14655 112
= 8907 14656
imp 14657 89
all 14658
imp 14659 89
imp 14660 89
imp 14654 14661
imp 14662 89
* 1785 8704
s 14664
= 169 14665
imp 14666 89
all 14667
imp 14668 89
* 1 14665
+ 14670 17
= 8907 14671
imp 14672 89
all 14673
imp 14674 89
imp 14675 89
imp 14669 14676
imp 14677 89
imp 14678 89
imp 14663 14679
imp 14680 89
imp 14681 89
imp 14648 14682
imp 14683 89
imp 14684 89
imp 2077 14685
imp 14686 89
imp 14687 89
all 14688
imp 14689 89
= 562 14635
imp 14691 89
all 14692
imp 14693 89
+ 14640 127
= 8907 14695
imp 14696 89
all 14697
imp 14698 89
imp 14699 89
imp 14694 14700
imp 14701 89
= 169 14650
imp 14703 89
all 14704
imp 14705 89
+ 14655 17
= 8907 14707
imp 14708 89
all 14709
imp 14710 89
imp 14711 89
imp 14706 14712
imp 14713 89
= 1374 14665
imp 14715 89
all 14716
imp 14717 89
+ 14670 364
= 8907 14719
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
imp 14718 14724
imp 14725 89
imp 14726 89
imp 14714 14727
imp 14728 89
imp 14729 89
imp 14702 14730
imp 14731 89
imp 14732 89
imp 2077 14733
imp 14734 89
imp 14735 89
all 14736
imp 14737 89
imp 14738 89
imp 14690 14739
imp 14740 89
imp 14741 89
all 14742
imp 14743 89
imp 2017 14744
imp 2073 14745
all 14746
all 14747
imp 14748 89
imp 14633 14749
imp 14750 89
imp 14751 89
imp 2016 14752
imp 14753 89
imp 14582 14754
imp 2777 14755
all 14756
all 14757
all 14758
all 14759
imp 1233 8326
all 14761
all 14762
all 14763
all 14764
imp 14765 3110
imp 14760 14766
imp 14531 14767
imp 14527 14768
all 14769
all 14770
all 14771
imp 13750 2748
imp 2735 14773
all 14774
all 14775
= 1453 692
imp 14777 89
all 14778
imp 14779 89
imp 14780 89
imp 689 14781
imp 14782 89
imp 14783 2769
imp 2708 14784
all 14785
all 14786
* 1235 2887
s 14788
= 665 14789
imp 14790 89
all 14791
imp 14792 89
* 1 14789
+ 14794 112
= 8210 14795
imp 14796 89
all 14797
imp 14798 89
imp 14799 89
imp 14793 14800
imp 14801 89
* 1252 2887
s 14803
= 169 14804
imp 14805 89
all 14806
imp 14807 89
* 1 14804
+ 14809 17
= 8210 14810
imp 14811 89
all 14812
imp 14813 89
imp 14814 89
imp 14808 14815
imp 14816 89
* 1269 2887
s 14818
= 7 14819
imp 14820 89
all 14821
imp 14822 89
* 1 14819
+ 14824 5
= 8210 14825
imp 14826 89
all 14827
imp 14828 89
imp 14829 89
imp 14823 14830
imp 14831 89
imp 14832 89
imp 14817 14833
imp 14834 89
imp 14835 89
imp 14802 14836
imp 14837 89
= 169 8699
imp 14839 89
all 14840
imp 14841 89
+ 8705 17
= 8704 14843
imp 14844 89
all 14845
imp 14846 89
imp 14847 89
imp 14842 14848
imp 14849 89
= 793 8715
imp 14851 89
all 14852
imp 14853 89
+ 8720 51
= 8704 14855
imp 14856 89
all 14857
imp 14858 89
imp 14859 89
imp 14854 14860
imp 14861 89
= 665 8730
imp 14863 89
all 14864
imp 14865 89
+ 8735 112
= 8704 14867
imp 14868 89
all 14869
imp 14870 89
imp 14871 89
imp 14866 14872
imp 14873 89
imp 14874 89
imp 14862 14875
imp 14876 89
imp 14877 89
imp 14850 14878
imp 14879 89
imp 14880 89
imp 2021 14881
imp 14882 89
imp 14883 89
all 14884
imp 14885 89
imp 2014 14886
imp 2017 14887
all 14888
* 1751 8907
s 14890
= 2078 14891
imp 14892 89
all 14893
imp 14894 89
v n21
* 1 14891
+ 14897 519
= 14896 14898
imp 14899 89
all 14900
imp 14901 89
imp 14902 89
imp 14895 14903
imp 14904 89
* 1768 8907
s 14906
= 665 14907
imp 14908 89
all 14909
imp 14910 89
* 1 14907
+ 14912 112
= 14896 14913
imp 14914 89
all 14915
imp 14916 89
imp 14917 89
imp 14911 14918
imp 14919 89
* 1785 8907
s 14921
= 169 14922
imp 14923 89
all 14924
imp 14925 89
* 1 14922
+ 14927 17
= 14896 14928
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
imp 14926 14933
imp 14934 89
imp 14935 89
imp 14920 14936
imp 14937 89
imp 14938 89
imp 14905 14939
imp 14940 89
imp 14941 89
imp 2077 14942
imp 14943 89
imp 14944 89
all 14945
imp 14946 89
= 562 14891
imp 14948 89
all 14949
imp 14950 89
+ 14897 127
= 14896 14952
imp 14953 89
all 14954
imp 14955 89
imp 14956 89
imp 14951 14957
imp 14958 89
= 169 14907
imp 14960 89
all 14961
imp 14962 89
+ 14912 17
= 14896 14964
imp 14965 89
all 14966
imp 14967 89
imp 14968 89
imp 14963 14969
imp 14970 89
= 1374 14922
imp 14972 89
all 14973
imp 14974 89
+ 14927 364
= 14896 14976
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
imp 14975 14981
imp 14982 89
imp 14983 89
imp 14971 14984
imp 14985 89
imp 14986 89
imp 14959 14987
imp 14988 89
imp 14989 89
imp 2077 14990
imp 14991 89
imp 14992 89
all 14993
imp 14994 89
imp 14995 89
imp 14947 14996
imp 14997 89
imp 14998 89
all 14999
imp 15000 89
imp 2017 15001
imp 2073 15002
all 15003
all 15004
imp 15005 89
imp 14889 15006
imp 15007 89
imp 15008 89
imp 2016 15009
imp 15010 89
imp 14838 15011
imp 2777 15012
all 15013
all 15014
all 15015
all 15016
= 2887 2343
imp 15018 89
all 15019
imp 15020 89
imp 15021 89
imp 2341 15022
imp 15023 89
= 2887 2358
imp 15025 89
all 15026
imp 15027 89
imp 15028 89
imp 2356 15029
imp 15030 89
= 2887 2373
imp 15032 89
all 15033
imp 15034 89
imp 15035 89
imp 2371 15036
imp 15037 89
imp 15038 89
imp 15031 15039
imp 15040 89
imp 15041 89
imp 15024 15042
imp 15043 89
imp 15044 89
imp 2021 15045
imp 15046 89
imp 15047 89
all 15048
imp 15049 89
imp 2014 15050
imp 2017 15051
all 15052
= 8449 2404
imp 15054 89
all 15055
imp 15056 89
imp 15057 89
imp 2401 15058
imp 15059 89
= 8449 2419
imp 15061 89
all 15062
imp 15063 89
imp 15064 89
imp 2417 15065
imp 15066 89
= 8449 2434
imp 15068 89
all 15069
imp 15070 89
imp 15071 89
imp 2432 15072
imp 15073 89
imp 15074 89
imp 15067 15075
imp 15076 89
imp 15077 89
imp 15060 15078
imp 15079 89
imp 15080 89
imp 2077 15081
imp 15082 89
imp 15083 89
all 15084
imp 15085 89
= 8449 2458
imp 15087 89
all 15088
imp 15089 89
imp 15090 89
imp 2457 15091
imp 15092 89
= 8449 2470
imp 15094 89
all 15095
imp 15096 89
imp 15097 89
imp 2469 15098
imp 15099 89
= 8449 2482
imp 15101 89
all 15102
imp 15103 89
imp 15104 89
imp 2481 15105
imp 15106 89
imp 15107 89
imp 15100 15108
imp 15109 89
imp 15110 89
imp 15093 15111
imp 15112 89
imp 15113 89
imp 2077 15114
imp 15115 89
imp 15116 89
all 15117
imp 15118 89
imp 15119 89
imp 15086 15120
imp 15121 89
imp 15122 89
all 15123
imp 15124 89
imp 2017 15125
imp 2073 15126
all 15127
all 15128
imp 15129 89
imp 15053 15130
imp 15131 89
imp 15132 89
imp 2016 15133
imp 15134 89
imp 13802 15135
imp 1233 15136
all 15137
all 15138
all 15139
all 15140
imp 15141 3110
imp 15017 15142
imp 14787 15143
imp 14776 15144
all 15145
all 15146
all 15147
all 15148
imp 14183 2748
imp 2735 15150
all 15151
all 15152
* 1235 8210
s 15154
= 665 15155
imp 15156 89
all 15157
imp 15158 89
* 1 15155
+ 15160 112
= 8449 15161
imp 15162 89
all 15163
imp 15164 89
imp 15165 89
imp 15159 15166
imp 15167 89
* 1252 8210
s 15169
= 169 15170
imp 15171 89
all 15172
imp 15173 89
* 1 15170
+ 15175 17
= 8449 15176
imp 15177 89
all 15178
imp 15179 89
imp 15180 89
imp 15174 15181
imp 15182 89
* 1269 8210
s 15184
= 7 15185
imp 15186 89
all 15187
imp 15188 89
* 1 15185
+ 15190 5
= 8449 15191
imp 15192 89
all 15193
imp 15194 89
imp 15195 89
imp 15189 15196
imp 15197 89
imp 15198 89
imp 15183 15199
imp 15200 89
imp 15201 89
imp 15168 15202
imp 15203 89
= 169 14635
imp 15205 89
all 15206
imp 15207 89
+ 14640 17
= 8907 15209
imp 15210 89
all 15211
imp 15212 89
imp 15213 89
imp 15208 15214
imp 15215 89
= 793 14650
imp 15217 89
all 15218
imp 15219 89
+ 14655 51
= 8907 15221
imp 15222 89
all 15223
imp 15224 89
imp 15225 89
imp 15220 15226
imp 15227 89
= 665 14665
imp 15229 89
all 15230
imp 15231 89
+ 14670 112
= 8907 15233
imp 15234 89
all 15235
imp 15236 89
imp 15237 89
imp 15232 15238
imp 15239 89
imp 15240 89
imp 15228 15241
imp 15242 89
imp 15243 89
imp 15216 15244
imp 15245 89
imp 15246 89
imp 2021 15247
imp 15248 89
imp 15249 89
all 15250
imp 15251 89
imp 2014 15252
imp 2017 15253
all 15254
* 1751 14896
s 15256
= 2078 15257
imp 15258 89
all 15259
imp 15260 89
v n22
* 1 15257
+ 15263 519
= 15262 15264
imp 15265 89
all 15266
imp 15267 89
imp 15268 89
imp 15261 15269
imp 15270 89
* 1768 14896
s 15272
= 665 15273
imp 15274 89
all 15275
imp 15276 89
* 1 15273
+ 15278 112
= 15262 15279
imp 15280 89
all 15281
imp 15282 89
imp 15283 89
imp 15277 15284
imp 15285 89
* 1785 14896
s 15287
= 169 15288
imp 15289 89
all 15290
imp 15291 89
* 1 15288
+ 15293 17
= 15262 15294
imp 15295 89
all 15296
imp 15297 89
imp 15298 89
imp 15292 15299
imp 15300 89
imp 15301 89
imp 15286 15302
imp 15303 89
imp 15304 89
imp 15271 15305
imp 15306 89
imp 15307 89
imp 2077 15308
imp 15309 89
imp 15310 89
all 15311
imp 15312 89
= 562 15257
imp 15314 89
all 15315
imp 15316 89
+ 15263 127
= 15262 15318
imp 15319 89
all 15320
imp 15321 89
imp 15322 89
imp 15317 15323
imp 15324 89
= 169 15273
imp 15326 89
all 15327
imp 15328 89
+ 15278 17
= 15262 15330
imp 15331 89
all 15332
imp 15333 89
imp 15334 89
imp 15329 15335
imp 15336 89
= 1374 15288
imp 15338 89
all 15339
imp 15340 89
+ 15293 364
= 15262 15342
imp 15343 89
all 15344
imp 15345 89
imp 15346 89
imp 15341 15347
imp 15348 89
imp 15349 89
imp 15337 15350
imp 15351 89
imp 15352 89
imp 15325 15353
imp 15354 89
imp 15355 89
imp 2077 15356
imp 15357 89
imp 15358 89
all 15359
imp 15360 89
imp 15361 89
imp 15313 15362
imp 15363 89
imp 15364 89
all 15365
imp 15366 89
imp 2017 15367
imp 2073 15368
all 15369
all 15370
imp 15371 89
imp 15255 15372
imp 15373 89
imp 15374 89
imp 2016 15375
imp 15376 89
imp 15204 15377
imp 2777 15378
all 15379
all 15380
all 15381
all 15382
imp 15383 3111
imp 2773 15384
imp 15153 15385
all 15386
all 15387
all 15388
all 15389
all 15390
= 8210 1156
imp 15392 89
all 15393
imp 15394 89
imp 15395 89
imp 1153 15396
imp 15397 89
imp 15398 2748
imp 2735 15399
all 15400
all 15401
= 8704 2785
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
imp 2783 15407
imp 15408 89
= 8704 2800
imp 15410 89
all 15411
imp 15412 89
imp 15413 89
imp 2798 15414
imp 15415 89
= 8704 2815
imp 15417 89
all 15418
imp 15419 89
imp 15420 89
imp 2813 15421
imp 15422 89
imp 15423 89
imp 15416 15424
imp 15425 89
imp 15426 89
imp 15409 15427
imp 15428 89
= 14896 2833
imp 15430 89
all 15431
imp 15432 89
imp 15433 89
imp 2832 15434
imp 15435 89
= 14896 2845
imp 15437 89
all 15438
imp 15439 89
imp 15440 89
imp 2844 15441
imp 15442 89
= 14896 2857
imp 15444 89
all 15445
imp 15446 89
imp 15447 89
imp 2856 15448
imp 15449 89
imp 15450 89
imp 15443 15451
imp 15452 89
imp 15453 89
imp 15436 15454
imp 15455 89
imp 15456 89
imp 2021 15457
imp 15458 89
imp 15459 89
all 15460
imp 15461 89
imp 2014 15462
imp 2017 15463
all 15464
v n23
= 15466 2889
imp 15467 89
all 15468
imp 15469 89
imp 15470 89
imp 2886 15471
imp 15472 89
= 15466 2904
imp 15474 89
all 15475
imp 15476 89
imp 15477 89
imp 2902 15478
imp 15479 89
= 15466 2919
imp 15481 89
all 15482
imp 15483 89
imp 15484 89
imp 2917 15485
imp 15486 89
imp 15487 89
imp 15480 15488
imp 15489 89
imp 15490 89
imp 15473 15491
imp 15492 89
imp 15493 89
imp 2077 15494
imp 15495 89
imp 15496 89
all 15497
imp 15498 89
= 15466 2943
imp 15500 89
all 15501
imp 15502 89
imp 15503 89
imp 2942 15504
imp 15505 89
= 15466 2955
imp 15507 89
all 15508
imp 15509 89
imp 15510 89
imp 2954 15511
imp 15512 89
= 15466 2967
imp 15514 89
all 15515
imp 15516 89
imp 15517 89
imp 2966 15518
imp 15519 89
imp 15520 89
imp 15513 15521
imp 15522 89
imp 15523 89
imp 15506 15524
imp 15525 89
imp 15526 89
imp 2077 15527
imp 15528 89
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
imp 15499 15533
imp 15534 89
imp 15535 89
all 15536
imp 15537 89
imp 2017 15538
imp 2073 15539
all 15540
all 15541
imp 15542 89
imp 15465 15543
imp 15544 89
imp 15545 89
imp 2016 15546
imp 15547 89
imp 15429 15548
imp 2777 15549
all 15550
all 15551
all 15552
all 15553
imp 15554 3111
imp 2773 15555
imp 15402 15556
all 15557
all 15558
all 15559
all 15560
all 15561
all 15562
spec 3121 519 4778
spec 15563 512 15564
spec 15391 127 15565
spec 15149 112 15566
spec 14772 5 15567
spec 14523 1 15568
spec 14334 563 15569
spec 14312 168 15570
mp 7336 15571 4778
mp 9981 15572 4778
mp 7993 15573 4778
mp 7710 15574 4778
mp 10237 14286 15575
intro 15576
mp 9981 4778 4778
intro 15578
intro 15579
mp 9983 4778 15580
intro 15581
dne 15582
mp 9981 15577 15583
intro 15584
mp 7336 4778 4778
intro 15586
intro 15587
mp 9983 4778 15588
intro 15589
dne 15590
mp 7336 15585 15591
intro 15592
mp 9984 15593 4778
mp 10227 4778 15594
intro 15595
gen 15596
mp 9986 4778 15597
intro 15598
dne 15599
mp 10169 4778 15600
intro 15601
gen 15602
mp 9989 10111 15603
intro 15604
dne 15605
intro 15606
mp 9813 4778 4778
intro 15608
intro 15609
mp 9815 4778 15610
intro 15611
dne 15612
mp 9813 15607 15613
intro 15614
mp 9815 4778 9693
intro 15616
dne 15617
mp 3573 15615 15618
intro 15619
mp 9816 15620 4778
mp 9960 4778 15621
intro 15622
gen 15623
mp 9818 4778 15624
intro 15625
dne 15626
mp 9906 4778 15627
intro 15628
gen 15629
mp 9821 4778 15630
intro 15631
dne 15632
mp 9865 4778 15633
intro 15634
gen 15635
mp 9824 4778 15636
intro 15637
dne 15638
intro 15639
mp 3963 4778 4778
intro 15641
intro 15642
mp 3965 4778 15643
intro 15644
dne 15645
mp 3963 15640 15646
intro 15647
mp 3965 4778 9693
intro 15649
dne 15650
mp 3573 15648 15651
intro 15652
mp 3966 15653 4778
mp 9808 4778 15654
intro 15655
gen 15656
mp 3968 4778 15657
intro 15658
dne 15659
mp 9779 4778 15660
intro 15661
gen 15662
mp 3971 4778 15663
intro 15664
dne 15665
mp 9750 4778 15666
intro 15667
gen 15668
mp 3974 4778 15669
intro 15670
dne 15671
intro 15672
intro 15673
gen 15674
gen 15675
gen 15676
gen 15677
mp 4024 4778 15678
= 5 168
= 17 222
= 112 561
imp 5266 15682
= 364 0
= 1619 5748
imp 15685 89
all 15686
imp 15687 89
+ 5753 512
= 364 15689
imp 15690 89
all 15691
imp 15692 89
imp 15693 89
imp 15688 15694
imp 15695 89
imp 15696 89
imp 5746 15697
imp 15698 89
imp 15699 89
imp 5731 15700
imp 15701 89
imp 15702 89
imp 423 15703
imp 15704 89
imp 15705 89
all 15706
imp 15707 89
imp 15684 15708
imp 5269 15709
all 15710
= 512 193
imp 1749 5829
imp 15713 89
imp 15714 89
all 15715
imp 15716 89
= 4099 5809
imp 15718 89
all 15719
imp 15720 89
+ 5814 690
= 519 15722
imp 15723 89
all 15724
imp 15725 89
imp 15726 89
imp 15721 15727
imp 15728 89
imp 15729 89
imp 5858 15730
imp 15731 89
imp 15732 89
imp 5846 15733
imp 15734 89
imp 15735 89
imp 1749 15736
imp 15737 89
imp 15738 89
all 15739
imp 15740 89
imp 15741 89
imp 15717 15742
imp 15743 89
imp 15744 89
all 15745
imp 15746 89
imp 15712 15747
imp 5335 15748
all 15749
all 15750
imp 15751 89
imp 15711 15752
imp 15753 89
imp 15754 89
imp 15683 15755
= 7 6
imp 15757 89
all 15758
imp 15759 89
= 169 168
imp 15761 89
all 15762
imp 15763 89
* 1204 17
s 15765
* 15766 112
s 15767
= 216 15768
imp 15769 89
all 15770
imp 15771 89
* 1 15768
+ 15773 0
= 127 15774
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
imp 15772 15779
imp 15780 89
+ 15765 51
s 15782
* 15783 112
s 15784
= 1619 15785
imp 15786 89
all 15787
imp 15788 89
* 1 15785
+ 15790 512
= 127 15791
imp 15792 89
all 15793
imp 15794 89
imp 15795 89
imp 15789 15796
imp 15797 89
+ 15765 792
s 15799
* 15800 112
s 15801
= 7 15802
imp 15803 89
all 15804
imp 15805 89
* 1 15802
+ 15807 5
= 127 15808
imp 15809 89
all 15810
imp 15811 89
imp 15812 89
imp 15806 15813
imp 15814 89
imp 15815 89
imp 15798 15816
imp 15817 89
imp 15818 89
imp 15781 15819
imp 15820 89
= 1 563
imp 5266 15822
= 512 0
= 7 127
imp 15825 89
all 15826
imp 15827 89
imp 15828 6006
imp 15829 89
imp 15830 89
all 15831
imp 15832 89
imp 15824 15833
imp 5269 15834
all 15835
= 519 193
imp 2021 6029
imp 15838 89
imp 15839 89
all 15840
imp 15841 89
imp 2021 6065
imp 15843 89
imp 15844 89
all 15845
imp 15846 89
imp 15847 89
imp 15842 15848
imp 15849 89
imp 15850 89
all 15851
imp 15852 89
imp 15837 15853
imp 5335 15854
all 15855
all 15856
imp 15857 89
imp 15836 15858
imp 15859 89
imp 15860 89
imp 15823 15861
imp 15862 89
imp 15821 15863
imp 15764 15864
= 216 9151
imp 15866 89
all 15867
imp 15868 89
+ 9156 0
= 364 15870
imp 15871 89
all 15872
imp 15873 89
imp 15874 89
imp 15869 15875
imp 15876 89
= 169 9166
imp 15878 89
all 15879
imp 15880 89
+ 9171 17
= 364 15882
imp 15883 89
all 15884
imp 15885 89
imp 15886 89
imp 15881 15887
imp 15888 89
= 7 9181
imp 15890 89
all 15891
imp 15892 89
+ 9186 5
= 364 15894
imp 15895 89
all 15896
imp 15897 89
imp 15898 89
imp 15893 15899
imp 15900 89
imp 15901 89
imp 15889 15902
imp 15903 89
imp 15904 89
imp 15877 15905
imp 15906 89
imp 1749 6194
imp 15908 89
imp 15909 89
all 15910
imp 15911 89
imp 2014 15912
imp 5269 15913
all 15914
= 7 519
imp 15916 89
all 15917
imp 15918 89
= 216 1945
imp 15920 89
all 15921
imp 15922 89
+ 1950 0
= 739 15924
imp 15925 89
all 15926
imp 15927 89
imp 15928 89
imp 15923 15929
imp 15930 89
imp 15931 1992
imp 15932 89
imp 15933 89
imp 15919 15934
imp 15935 89
imp 15936 89
all 15937
imp 15938 89
imp 15919 6253
imp 15940 89
imp 15941 89
all 15942
imp 15943 89
imp 15944 89
imp 15939 15945
imp 15946 89
imp 15947 89
all 15948
imp 15949 89
imp 2017 15950
imp 5335 15951
all 15952
all 15953
imp 15954 89
imp 15915 15955
imp 15956 89
imp 15957 89
imp 5963 15958
imp 15959 89
imp 15907 15960
imp 9087 15961
all 15962
imp 9204 3916
all 15964
all 15965
spec 3572 1 4778
spec 15966 0 15967
spec 15963 127 15968
spec 15865 112 15969
spec 92 193 4778
mp 15760 15970 15971
mp 3660 15972 4778
mp 15683 4778 4778
intro 15974
intro 15975
mp 15756 15973 15976
intro 15977
dne 15978
refl 0
law 15980
mp 5266 15979 15981
intro 15982
mp 3660 4778 4778
intro 15984
intro 15985
mp 3662 4778 15986
intro 15987
dne 15988
mp 3660 15983 15989
intro 15990
mp 3662 4778 9693
intro 15992
dne 15993
mp 3573 15991 15994
intro 15995
mp 3663 15996 4778
mp 15682 4778 15997
intro 15998
gen 15999
mp 3665 4778 16000
intro 16001
dne 16002
mp 15681 4778 16003
intro 16004
gen 16005
mp 3668 4778 16006
intro 16007
dne 16008
mp 15680 4778 16009
intro 16010
gen 16011
mp 3671 4778 16012
intro 16013
dne 16014
intro 16015
gen 16016
gen 16017
mp 3675 4778 16018
imp 3741 3884
imp 16020 89
imp 16021 89
imp 3588 16022
imp 16023 89
imp 16024 89
imp 3573 16025
imp 16026 89
imp 16027 89
all 16028
imp 16029 89
imp 16030 89
all 16031
imp 16032 89
imp 16033 89
all 16034
imp 16035 89
imp 3741 4509
imp 16037 89
imp 16038 89
imp 3859 16039
imp 16040 89
imp 16041 89
imp 3573 16042
imp 16043 89
imp 16044 89
all 16045
imp 16046 89
imp 16047 89
all 16048
imp 16049 89
imp 16050 89
all 16051
imp 16052 89
imp 3573 7543
imp 16054 89
imp 16055 89
all 16056
imp 16057 89
imp 16058 89
all 16059
imp 16060 89
imp 16061 89
all 16062
imp 16063 89
= 1619 5276
imp 16065 89
all 16066
imp 16067 89
+ 5281 512
= 127 16069
imp 16070 89
all 16071
imp 16072 89
imp 16073 89
imp 16068 16074
imp 16075 89
= 1374 5306
imp 16077 89
all 16078
imp 16079 89
+ 5311 364
= 127 16081
imp 16082 89
all 16083
imp 16084 89
imp 16085 89
imp 16080 16086
imp 16087 89
imp 16088 89
imp 5304 16089
imp 16090 89
imp 16091 89
imp 16076 16092
imp 16093 89
imp 16094 89
imp 379 16095
imp 16096 89
imp 16097 89
all 16098
= 561 561
= 563 193
imp 5266 15708
imp 16101 16102
all 16103
= 864 6
= 7262 5779
imp 16106 89
all 16107
imp 16108 89
+ 5784 4483
= 519 16110
imp 16111 89
all 16112
imp 16113 89
imp 16114 89
imp 16109 16115
imp 16116 89
imp 16117 5826
imp 16118 89
imp 16119 89
imp 1749 16120
imp 16121 89
imp 16122 89
all 16123
imp 16124 89
imp 16125 15742
imp 16126 89
imp 16127 89
all 16128
imp 16129 89
imp 5269 16130
imp 16105 16131
all 16132
all 16133
imp 16134 89
imp 16104 16135
= 561 0
= 112 51
imp 16137 16138
imp 16136 89
imp 16140 89
imp 16139 16141
= 3763 15768
imp 16143 89
all 16144
imp 16145 89
+ 15773 864
= 127 16147
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
imp 16146 16152
imp 16153 89
= 216 15785
imp 16155 89
all 16156
imp 16157 89
+ 15790 0
= 127 16159
imp 16160 89
all 16161
imp 16162 89
imp 16163 89
imp 16158 16164
imp 16165 89
imp 16166 15816
imp 16167 89
imp 16168 89
imp 16154 16169
imp 16170 89
= 563 0
imp 16172 860
= 864 193
imp 5266 15833
imp 16174 16175
all 16176
= 1091 6
= 7491 1814
imp 16179 89
all 16180
imp 16181 89
+ 1819 4527
= 690 16183
imp 16184 89
all 16185
imp 16186 89
imp 16187 89
imp 16182 16188
imp 16189 89
imp 16190 1861
imp 16191 89
imp 16192 89
imp 2021 16193
imp 16194 89
imp 16195 89
all 16196
imp 16197 89
imp 16198 15848
imp 16199 89
imp 16200 89
all 16201
imp 16202 89
imp 5269 16203
imp 16178 16204
all 16205
all 16206
imp 16207 89
imp 16177 16208
imp 16209 89
imp 16210 89
imp 16173 16211
imp 16212 89
imp 16171 16213
imp 15764 16214
= 3806 9151
imp 16216 89
all 16217
imp 16218 89
+ 9156 1091
= 364 16220
imp 16221 89
all 16222
imp 16223 89
imp 16224 89
imp 16219 16225
imp 16226 89
imp 16227 15905
imp 16228 89
imp 7549 2015
imp 7552 15913
all 16231
= 7591 1945
imp 16233 89
all 16234
imp 16235 89
+ 1950 7589
= 739 16237
imp 16238 89
all 16239
imp 16240 89
imp 16241 89
imp 16236 16242
imp 16243 89
imp 16244 1992
imp 16245 89
imp 16246 89
imp 15919 16247
imp 16248 89
imp 16249 89
all 16250
imp 16251 89
imp 16252 15945
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
imp 2017 16257
imp 7584 16258
all 16259
all 16260
imp 16261 89
imp 16232 16262
imp 16263 89
imp 16264 89
imp 16230 16265
imp 16266 89
imp 16229 16267
imp 9087 16268
all 16269
spec 15966 561 15967
spec 16270 0 16271
spec 16215 112 16272
mp 15760 16273 15971
mp 3705 16274 4778
mp 16140 4778 4778
intro 16276
intro 16277
mp 16142 16275 16278
intro 16279
dne 16280
mp 16104 4778 4778
intro 16282
intro 16283
mp 16136 16281 16284
intro 16285
dne 16286
spec 16103 127 16287
refl 561
law 16289
mp 16100 16288 16290
mp 5266 16291 15981
imp 3741 7472
imp 16293 89
imp 16294 89
imp 4496 16295
imp 16296 89
imp 16297 89
imp 3573 16298
imp 16299 89
imp 16300 89
all 16301
imp 16302 89
imp 16303 89
all 16304
imp 16305 89
imp 16306 89
all 16307
imp 16308 89
= 7 168
imp 16310 89
all 16311
imp 16312 89
= 562 864
imp 16314 89
all 16315
imp 16316 89
imp 16317 3105
all 16318
all 16319
all 16320
all 16321
* 15766 127
s 16323
= 2078 16324
imp 16325 89
all 16326
imp 16327 89
* 1 16324
+ 16329 519
= 364 16330
imp 16331 89
all 16332
imp 16333 89
imp 16334 89
imp 16328 16335
imp 16336 89
* 15783 127
s 16338
= 793 16339
imp 16340 89
all 16341
imp 16342 89
* 1 16339
+ 16344 51
= 364 16345
imp 16346 89
all 16347
imp 16348 89
imp 16349 89
imp 16343 16350
imp 16351 89
* 15800 127
s 16353
= 7 16354
imp 16355 89
all 16356
imp 16357 89
* 1 16354
+ 16359 5
= 364 16360
imp 16361 89
all 16362
imp 16363 89
imp 16364 89
imp 16358 16365
imp 16366 89
imp 16367 89
imp 16352 16368
imp 16369 89
imp 16370 89
imp 16337 16371
imp 16372 89
imp 4540 3744
imp 16374 89
imp 16375 89
imp 3573 16376
imp 16377 89
imp 16378 89
all 16379
imp 16380 89
imp 16381 89
all 16382
imp 16383 89
imp 16384 89
all 16385
imp 16386 89
imp 16373 16387
imp 586 16388
imp 7710 16389
= 665 561
imp 16391 89
all 16392
imp 16393 89
* 9088 364
s 16395
= 4099 16396
imp 16397 89
all 16398
imp 16399 89
* 1 16396
+ 16401 690
= 512 16402
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
imp 16400 16407
imp 16408 89
* 9105 364
s 16410
= 169 16411
imp 16412 89
all 16413
imp 16414 89
* 1 16411
+ 16416 17
= 512 16417
imp 16418 89
all 16419
imp 16420 89
imp 16421 89
imp 16415 16422
imp 16423 89
* 9122 364
s 16425
= 7 16426
imp 16427 89
all 16428
imp 16429 89
* 1 16426
+ 16431 5
= 512 16432
imp 16433 89
all 16434
imp 16435 89
imp 16436 89
imp 16430 16437
imp 16438 89
imp 16439 89
imp 16424 16440
imp 16441 89
imp 16442 89
imp 16409 16443
imp 16444 89
= 10139 3575
imp 16446 89
all 16447
imp 16448 89
+ 3580 1216
= 112 16450
imp 16451 89
all 16452
imp 16453 89
imp 16454 89
imp 16449 16455
imp 16456 89
imp 16457 3622
imp 16458 89
imp 16459 89
imp 3573 16460
imp 16461 89
imp 16462 89
all 16463
imp 16464 89
imp 16465 89
all 16466
imp 16467 89
imp 16468 89
all 16469
imp 16470 89
imp 16445 16471
imp 16394 16472
imp 3323 16473
all 16474
imp 567 3637
imp 7855 16476
all 16477
all 16478
imp 3070 3636
imp 16317 16480
imp 7993 16481
all 16482
all 16483
all 16484
imp 3339 8326
all 16486
all 16487
all 16488
all 16489
imp 1290 3636
imp 1233 16491
imp 16490 16492
all 16493
all 16494
all 16495
all 16496
= 2402 3347
imp 16498 89
all 16499
imp 16500 89
imp 16501 89
imp 3345 16502
imp 16503 89
= 2402 3362
imp 16505 89
all 16506
imp 16507 89
imp 16508 89
imp 3360 16509
imp 16510 89
= 2402 3377
imp 16512 89
all 16513
imp 16514 89
imp 16515 89
imp 3375 16516
imp 16517 89
imp 16518 89
imp 16511 16519
imp 16520 89
imp 16521 89
imp 16504 16522
imp 16523 89
= 2887 3395
imp 16525 89
all 16526
imp 16527 89
imp 16528 89
imp 3394 16529
imp 16530 89
= 2887 3407
imp 16532 89
all 16533
imp 16534 89
imp 16535 89
imp 3406 16536
imp 16537 89
= 2887 3419
imp 16539 89
all 16540
imp 16541 89
imp 16542 89
imp 3418 16543
imp 16544 89
imp 16545 89
imp 16538 16546
imp 16547 89
imp 16548 89
imp 16531 16549
imp 16550 89
imp 16551 89
imp 2021 16552
imp 16553 89
imp 16554 89
all 16555
imp 16556 89
imp 2014 16557
imp 2017 16558
all 16559
= 8449 3449
imp 16561 89
all 16562
imp 16563 89
imp 16564 89
imp 3447 16565
imp 16566 89
= 8449 3464
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
imp 3462 16572
imp 16573 89
= 8449 3479
imp 16575 89
all 16576
imp 16577 89
imp 16578 89
imp 3477 16579
imp 16580 89
imp 16581 89
imp 16574 16582
imp 16583 89
imp 16584 89
imp 16567 16585
imp 16586 89
imp 16587 89
imp 2077 16588
imp 16589 89
imp 16590 89
all 16591
imp 16592 89
= 8449 3503
imp 16594 89
all 16595
imp 16596 89
imp 16597 89
imp 3502 16598
imp 16599 89
= 8449 3515
imp 16601 89
all 16602
imp 16603 89
imp 16604 89
imp 3514 16605
imp 16606 89
= 8449 3527
imp 16608 89
all 16609
imp 16610 89
imp 16611 89
imp 3526 16612
imp 16613 89
imp 16614 89
imp 16607 16615
imp 16616 89
imp 16617 89
imp 16600 16618
imp 16619 89
imp 16620 89
imp 2077 16621
imp 16622 89
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
imp 16593 16627
imp 16628 89
imp 16629 89
all 16630
imp 16631 89
imp 2017 16632
imp 2073 16633
all 16634
all 16635
imp 16636 89
imp 16560 16637
imp 16638 89
imp 16639 89
imp 2016 16640
imp 16641 89
imp 16524 16642
imp 3339 16643
all 16644
all 16645
all 16646
all 16647
= 1154 1298
imp 16649 89
all 16650
imp 16651 89
imp 16652 89
imp 1296 16653
imp 16654 89
= 1154 1313
imp 16656 89
all 16657
imp 16658 89
imp 16659 89
imp 1311 16660
imp 16661 89
= 1154 1328
imp 16663 89
all 16664
imp 16665 89
imp 16666 89
imp 1326 16667
imp 16668 89
imp 16669 89
imp 16662 16670
imp 16671 89
imp 16672 89
imp 16655 16673
imp 16674 89
imp 16675 3636
imp 1233 16676
imp 16648 16677
all 16678
all 16679
all 16680
all 16681
all 16682
spec 3645 112 4778
spec 16683 17 16684
spec 16497 6 16685
spec 16485 1 16686
spec 16479 364 16687
spec 16475 51 16688
spec 16390 127 16689
mp 16322 16690 4778
= 25 168
imp 16692 89
all 16693
imp 16694 89
imp 121 186
imp 756 16696
= 665 5
imp 16698 89
all 16699
imp 16700 89
imp 108 16701
imp 787 16702
all 16703
spec 125 193 4778
spec 16704 5 16705
spec 16697 6 16706
mp 379 16707 4778
spec 102 5 4778
mp 16695 16708 16709
mp 16313 16691 16710
mp 16094 16711 4778
intro 16712
mp 16094 4778 4778
intro 16714
intro 16715
mp 16096 4778 16716
intro 16717
dne 16718
mp 16094 16713 16719
intro 16720
mp 379 4778 4778
intro 16722
intro 16723
mp 16096 4778 16724
intro 16725
dne 16726
mp 379 16721 16727
intro 16728
mp 16097 16729 4778
mp 16309 4778 16730
intro 16731
gen 16732
mp 16099 16292 16733
intro 16734
dne 16735
intro 16736
mp 3705 4778 4778
intro 16738
intro 16739
mp 3707 4778 16740
intro 16741
dne 16742
mp 3705 16737 16743
intro 16744
mp 3707 4778 9693
intro 16746
dne 16747
mp 3573 16745 16748
intro 16749
mp 3708 16750 4778
mp 16064 4778 16751
intro 16752
gen 16753
mp 3710 4778 16754
intro 16755
dne 16756
mp 16053 4778 16757
intro 16758
gen 16759
mp 3713 4778 16760
intro 16761
dne 16762
mp 16036 4778 16763
intro 16764
gen 16765
mp 3716 4778 16766
intro 16767
dne 16768
intro 16769
gen 16770
gen 16771
mp 3761 4778 16772
imp 7073 4140
imp 16774 89
imp 16775 89
imp 3573 16776
imp 16777 89
imp 16778 89
all 16779
imp 16780 89
imp 16781 89
all 16782
imp 16783 89
imp 16784 89
all 16785
imp 16786 89
imp 3871 4509
imp 16788 89
imp 16789 89
imp 4111 16790
imp 16791 89
imp 16792 89
imp 3573 16793
imp 16794 89
imp 16795 89
all 16796
imp 16797 89
imp 16798 89
all 16799
imp 16800 89
imp 16801 89
all 16802
imp 16803 89
imp 16804 89
imp 16787 16805
imp 16806 89
imp 16807 89
all 16808
imp 16809 89
imp 7459 4200
imp 16811 89
imp 16812 89
imp 3573 16813
imp 16814 89
imp 16815 89
all 16816
imp 16817 89
imp 16818 89
all 16819
imp 16820 89
imp 16821 89
all 16822
imp 16823 89
imp 3871 7086
imp 16825 89
imp 16826 89
imp 4496 16827
imp 16828 89
imp 16829 89
imp 3573 16830
imp 16831 89
imp 16832 89
all 16833
imp 16834 89
imp 16835 89
all 16836
imp 16837 89
imp 16838 89
all 16839
imp 16840 89
imp 16841 89
imp 16824 16842
imp 16843 89
imp 16844 89
all 16845
imp 16846 89
= 4484 3590
imp 16848 89
all 16849
imp 16850 89
+ 3595 739
= 112 16852
imp 16853 89
all 16854
imp 16855 89
imp 16856 89
imp 16851 16857
imp 16858 89
imp 16859 3619
imp 16860 89
imp 16861 89
imp 7503 16862
imp 16863 89
imp 16864 89
imp 3573 16865
imp 16866 89
imp 16867 89
all 16868
imp 16869 89
imp 16870 89
all 16871
imp 16872 89
imp 16873 89
all 16874
imp 16875 89
imp 3871 7472
imp 16877 89
imp 16878 89
imp 4540 16879
imp 16880 89
imp 16881 89
imp 3573 16882
imp 16883 89
imp 16884 89
all 16885
imp 16886 89
imp 16887 89
all 16888
imp 16889 89
imp 16890 89
all 16891
imp 16892 89
imp 16893 89
imp 16876 16894
imp 16895 89
imp 16896 89
all 16897
imp 16898 89
= 7061 5718
imp 16900 89
all 16901
imp 16902 89
+ 5723 3314
= 364 16904
imp 16905 89
all 16906
imp 16907 89
imp 16908 89
imp 16903 16909
imp 16910 89
= 2078 5733
imp 16912 89
all 16913
imp 16914 89
+ 5738 519
= 364 16916
imp 16917 89
all 16918
imp 16919 89
imp 16920 89
imp 16915 16921
imp 16922 89
= 169 5748
imp 16924 89
all 16925
imp 16926 89
+ 5753 17
= 364 16928
imp 16929 89
all 16930
imp 16931 89
imp 16932 89
imp 16927 16933
imp 16934 89
imp 16935 89
imp 16923 16936
imp 16937 89
imp 16938 89
imp 16911 16939
imp 16940 89
imp 16941 89
imp 423 16942
imp 16943 89
imp 16944 89
all 16945
imp 16946 89
= 4099 5718
imp 16948 89
all 16949
imp 16950 89
+ 5723 690
= 364 16952
imp 16953 89
all 16954
imp 16955 89
imp 16956 89
imp 16951 16957
imp 16958 89
= 169 5733
imp 16960 89
all 16961
imp 16962 89
+ 5738 17
= 364 16964
imp 16965 89
all 16966
imp 16967 89
imp 16968 89
imp 16963 16969
imp 16970 89
imp 16971 15697
imp 16972 89
imp 16973 89
imp 16959 16974
imp 16975 89
imp 16976 89
imp 423 16977
imp 16978 89
imp 16979 89
all 16980
imp 16981 89
imp 16982 89
imp 16947 16983
imp 16984 89
imp 16985 89
all 16986
= 563 563
= 864 864
= 7262 5338
imp 16990 89
all 16991
imp 16992 89
+ 5343 4483
= 512 16994
imp 16995 89
all 16996
imp 16997 89
imp 16998 89
imp 16993 16999
imp 17000 89
imp 17001 5385
imp 17002 89
imp 17003 89
imp 15828 17004
imp 17005 89
imp 17006 89
all 17007
imp 17008 89
= 4484 5338
imp 17010 89
all 17011
imp 17012 89
+ 5343 739
= 512 17014
imp 17015 89
all 17016
imp 17017 89
imp 17018 89
imp 17013 17019
imp 17020 89
= 2078 5368
imp 17022 89
all 17023
imp 17024 89
+ 5373 519
= 512 17026
imp 17027 89
all 17028
imp 17029 89
imp 17030 89
imp 17025 17031
imp 17032 89
imp 17033 89
imp 5417 17034
imp 17035 89
imp 17036 89
imp 17021 17037
imp 17038 89
imp 17039 89
imp 15828 17040
imp 17041 89
imp 17042 89
all 17043
imp 17044 89
imp 17045 89
imp 17009 17046
imp 17047 89
imp 17048 89
all 17049
imp 17050 89
imp 16101 17051
imp 16989 17052
= 7491 5779
imp 17054 89
all 17055
imp 17056 89
+ 5784 4527
= 519 17058
imp 17059 89
all 17060
imp 17061 89
imp 17062 89
imp 17057 17063
imp 17064 89
imp 17065 5826
imp 17066 89
imp 17067 89
imp 1749 17068
imp 17069 89
imp 17070 89
all 17071
imp 17072 89
imp 17073 15742
imp 17074 89
imp 17075 89
all 17076
imp 17077 89
imp 16174 17078
imp 16178 17079
all 17080
imp 16172 15708
imp 16174 17082
all 17083
all 17081
imp 17085 89
imp 17084 17086
= 112 888
imp 16172 17088
imp 17087 89
imp 17090 89
imp 17089 17091
= 3806 15768
imp 17093 89
all 17094
imp 17095 89
+ 15773 1091
= 127 17097
imp 17098 89
all 17099
imp 17100 89
imp 17101 89
imp 17096 17102
imp 17103 89
= 3763 15785
imp 17105 89
all 17106
imp 17107 89
+ 15790 864
= 127 17109
imp 17110 89
all 17111
imp 17112 89
imp 17113 89
imp 17108 17114
imp 17115 89
imp 17116 15816
imp 17117 89
imp 17118 89
imp 17104 17119
imp 17120 89
= 1 1099
imp 7549 17122
imp 7549 15833
imp 7552 17124
all 17125
= 7591 1814
imp 17127 89
all 17128
imp 17129 89
+ 1819 7589
= 690 17131
imp 17132 89
all 17133
imp 17134 89
imp 17135 89
imp 17130 17136
imp 17137 89
imp 17138 1861
imp 17139 89
imp 17140 89
imp 2021 17141
imp 17142 89
imp 17143 89
all 17144
imp 17145 89
imp 17146 15848
imp 17147 89
imp 17148 89
all 17149
imp 17150 89
imp 7552 17151
imp 7584 17152
all 17153
all 17154
imp 17155 89
imp 17126 17156
imp 17157 89
imp 17158 89
imp 17123 17159
imp 17160 89
imp 17121 17161
imp 15764 17162
= 7061 9151
imp 17164 89
all 17165
imp 17166 89
+ 9156 3314
= 364 17168
imp 17169 89
all 17170
imp 17171 89
imp 17172 89
imp 17167 17173
imp 17174 89
imp 17175 15905
imp 17176 89
imp 7766 2015
imp 7768 15913
all 17179
= 7788 1945
imp 17181 89
all 17182
imp 17183 89
+ 1950 7786
= 739 17185
imp 17186 89
all 17187
imp 17188 89
imp 17189 89
imp 17184 17190
imp 17191 89
imp 17192 1992
imp 17193 89
imp 17194 89
imp 15919 17195
imp 17196 89
imp 17197 89
all 17198
imp 17199 89
imp 17200 15945
imp 17201 89
imp 17202 89
all 17203
imp 17204 89
imp 2017 17205
imp 7781 17206
all 17207
all 17208
imp 17209 89
imp 17180 17210
imp 17211 89
imp 17212 89
imp 17178 17213
imp 17214 89
imp 17177 17215
imp 9087 17216
all 17217
spec 15966 563 15967
spec 17218 561 17219
spec 17163 112 17220
mp 15760 17221 15971
mp 3792 17222 4778
mp 17090 4778 4778
intro 17224
intro 17225
mp 17092 17223 17226
intro 17227
dne 17228
mp 17085 4778 4778
intro 17230
intro 17231
mp 17087 17229 17232
intro 17233
dne 17234
spec 17081 364 17235
spec 17053 127 17236
refl 563
law 17238
mp 16988 17237 17239
mp 16100 17240 16290
= 4528 3590
imp 17242 89
all 17243
imp 17244 89
+ 3595 1154
= 112 17246
imp 17247 89
all 17248
imp 17249 89
imp 17250 89
imp 17245 17251
imp 17252 89
imp 17253 3619
imp 17254 89
imp 17255 89
imp 9836 17256
imp 17257 89
imp 17258 89
imp 3573 17259
imp 17260 89
imp 17261 89
all 17262
imp 17263 89
imp 17264 89
all 17265
imp 17266 89
imp 17267 89
all 17268
imp 17269 89
imp 3871 7516
imp 17271 89
imp 17272 89
imp 16457 17273
imp 17274 89
imp 17275 89
imp 3573 17276
imp 17277 89
imp 17278 89
all 17279
imp 17280 89
imp 17281 89
all 17282
imp 17283 89
imp 17284 89
all 17285
imp 17286 89
imp 17287 89
imp 17270 17288
imp 17289 89
imp 17290 89
all 17291
imp 17292 89
spec 17291 1 4778
imp 17253 3884
imp 17295 89
imp 17296 89
imp 9836 17297
imp 17298 89
imp 17299 89
imp 3573 17300
imp 17301 89
imp 17302 89
all 17303
imp 17304 89
imp 17305 89
all 17306
imp 17307 89
imp 17308 89
all 17309
imp 17310 89
= 169 561
imp 17312 89
all 17313
imp 17314 89
* 15766 364
s 17316
= 7262 17317
imp 17318 89
all 17319
imp 17320 89
* 1 17317
+ 17322 4483
= 512 17323
imp 17324 89
all 17325
imp 17326 89
imp 17327 89
imp 17321 17328
imp 17329 89
* 15783 364
s 17331
= 4099 17332
imp 17333 89
all 17334
imp 17335 89
* 1 17332
+ 17337 690
= 512 17338
imp 17339 89
all 17340
imp 17341 89
imp 17342 89
imp 17336 17343
imp 17344 89
* 15800 364
s 17346
= 7 17347
imp 17348 89
all 17349
imp 17350 89
* 1 17347
+ 17352 5
= 512 17353
imp 17354 89
all 17355
imp 17356 89
imp 17357 89
imp 17351 17358
imp 17359 89
imp 17360 89
imp 17345 17361
imp 17362 89
imp 17363 89
imp 17330 17364
imp 17365 89
= 10139 3590
imp 17367 89
all 17368
imp 17369 89
+ 3595 1216
= 112 17371
imp 17372 89
all 17373
imp 17374 89
imp 17375 89
imp 17370 17376
imp 17377 89
imp 17378 3619
imp 17379 89
imp 17380 89
imp 9877 17381
imp 17382 89
imp 17383 89
imp 3573 17384
imp 17385 89
imp 17386 89
all 17387
imp 17388 89
imp 17389 89
all 17390
imp 17391 89
imp 17392 89
all 17393
imp 17394 89
imp 17366 17395
imp 17315 17396
imp 3323 17397
= 665 563
imp 17399 89
all 17400
imp 17401 89
* 9088 512
s 17403
= 7491 17404
imp 17405 89
all 17406
imp 17407 89
* 1 17404
+ 17409 4527
= 519 17410
imp 17411 89
all 17412
imp 17413 89
imp 17414 89
imp 17408 17415
imp 17416 89
* 9105 512
s 17418
= 169 17419
imp 17420 89
all 17421
imp 17422 89
* 1 17419
+ 17424 17
= 519 17425
imp 17426 89
all 17427
imp 17428 89
imp 17429 89
imp 17423 17430
imp 17431 89
* 9122 512
s 17433
= 7 17434
imp 17435 89
all 17436
imp 17437 89
* 1 17434
+ 17439 5
= 519 17440
imp 17441 89
all 17442
imp 17443 89
imp 17444 89
imp 17438 17445
imp 17446 89
imp 17447 89
imp 17432 17448
imp 17449 89
imp 17450 89
imp 17417 17451
imp 17452 89
imp 9918 3622
imp 17454 89
imp 17455 89
imp 3573 17456
imp 17457 89
imp 17458 89
all 17459
imp 17460 89
imp 17461 89
all 17462
imp 17463 89
imp 17464 89
all 17465
imp 17466 89
imp 17453 17467
imp 17402 17468
imp 7855 17469
all 17470
imp 7705 16491
imp 14298 17472
all 17473
all 17474
all 17475
imp 3339 8565
all 17477
all 17478
all 17479
all 17480
imp 1534 3636
imp 1233 17482
imp 17481 17483
all 17484
all 17485
all 17486
all 17487
= 2880 3347
imp 17489 89
all 17490
imp 17491 89
imp 17492 89
imp 3345 17493
imp 17494 89
= 2880 3362
imp 17496 89
all 17497
imp 17498 89
imp 17499 89
imp 3360 17500
imp 17501 89
= 2880 3377
imp 17503 89
all 17504
imp 17505 89
imp 17506 89
imp 3375 17507
imp 17508 89
imp 17509 89
imp 17502 17510
imp 17511 89
imp 17512 89
imp 17495 17513
imp 17514 89
= 8210 3395
imp 17516 89
all 17517
imp 17518 89
imp 17519 89
imp 3394 17520
imp 17521 89
= 8210 3407
imp 17523 89
all 17524
imp 17525 89
imp 17526 89
imp 3406 17527
imp 17528 89
= 8210 3419
imp 17530 89
all 17531
imp 17532 89
imp 17533 89
imp 3418 17534
imp 17535 89
imp 17536 89
imp 17529 17537
imp 17538 89
imp 17539 89
imp 17522 17540
imp 17541 89
imp 17542 89
imp 2021 17543
imp 17544 89
imp 17545 89
all 17546
imp 17547 89
imp 2014 17548
imp 2017 17549
all 17550
= 8704 3449
imp 17552 89
all 17553
imp 17554 89
imp 17555 89
imp 3447 17556
imp 17557 89
= 8704 3464
imp 17559 89
all 17560
imp 17561 89
imp 17562 89
imp 3462 17563
imp 17564 89
= 8704 3479
imp 17566 89
all 17567
imp 17568 89
imp 17569 89
imp 3477 17570
imp 17571 89
imp 17572 89
imp 17565 17573
imp 17574 89
imp 17575 89
imp 17558 17576
imp 17577 89
imp 17578 89
imp 2077 17579
imp 17580 89
imp 17581 89
all 17582
imp 17583 89
= 8704 3503
imp 17585 89
all 17586
imp 17587 89
imp 17588 89
imp 3502 17589
imp 17590 89
= 8704 3515
imp 17592 89
all 17593
imp 17594 89
imp 17595 89
imp 3514 17596
imp 17597 89
= 8704 3527
imp 17599 89
all 17600
imp 17601 89
imp 17602 89
imp 3526 17603
imp 17604 89
imp 17605 89
imp 17598 17606
imp 17607 89
imp 17608 89
imp 17591 17609
imp 17610 89
imp 17611 89
imp 2077 17612
imp 17613 89
imp 17614 89
all 17615
imp 17616 89
imp 17617 89
imp 17584 17618
imp 17619 89
imp 17620 89
all 17621
imp 17622 89
imp 2017 17623
imp 2073 17624
all 17625
all 17626
imp 17627 89
imp 17551 17628
imp 17629 89
imp 17630 89
imp 2016 17631
imp 17632 89
imp 17515 17633
imp 3339 17634
all 17635
all 17636
all 17637
all 17638
= 1216 1298
imp 17640 89
all 17641
imp 17642 89
imp 17643 89
imp 1296 17644
imp 17645 89
= 1216 1313
imp 17647 89
all 17648
imp 17649 89
imp 17650 89
imp 1311 17651
imp 17652 89
= 1216 1328
imp 17654 89
all 17655
imp 17656 89
imp 17657 89
imp 1326 17658
imp 17659 89
imp 17660 89
imp 17653 17661
imp 17662 89
imp 17663 89
imp 17646 17664
imp 17665 89
imp 17666 3636
imp 1233 17667
imp 17639 17668
all 17669
all 17670
all 17671
all 17672
all 17673
spec 3645 127 4778
spec 17674 112 17675
spec 17488 168 17676
spec 17476 1 17677
spec 16484 1091 17678
spec 17471 512 17679
spec 17398 5 17680
mp 7710 17681 4778
= 113 222
imp 17683 89
all 17684
imp 17685 89
= 169 127
imp 17687 89
all 17688
imp 17689 89
imp 635 186
imp 17690 17691
spec 16704 17 16705
spec 17692 168 17693
mp 423 17694 4778
spec 102 17 4778
mp 17686 17695 17696
mp 226 17682 17697
mp 16941 17698 4778
intro 17699
mp 16941 4778 4778
intro 17701
intro 17702
mp 16943 4778 17703
intro 17704
dne 17705
mp 16941 17700 17706
intro 17707
mp 423 4778 4778
intro 17709
intro 17710
mp 16943 4778 17711
intro 17712
dne 17713
mp 423 17708 17714
intro 17715
mp 16944 17716 4778
mp 17311 4778 17717
intro 17718
gen 17719
mp 16946 4778 17720
intro 17721
dne 17722
mp 16876 4778 17723
imp 3603 7516
imp 17725 89
imp 17726 89
imp 16457 17727
imp 17728 89
imp 17729 89
imp 3573 17730
imp 17731 89
imp 17732 89
all 17733
imp 17734 89
imp 17735 89
all 17736
imp 17737 89
imp 17738 89
all 17739
imp 17740 89
= 4484 17317
imp 17742 89
all 17743
imp 17744 89
+ 17322 739
= 512 17746
imp 17747 89
all 17748
imp 17749 89
imp 17750 89
imp 17745 17751
imp 17752 89
= 665 17332
imp 17754 89
all 17755
imp 17756 89
+ 17337 112
= 512 17758
imp 17759 89
all 17760
imp 17761 89
imp 17762 89
imp 17757 17763
imp 17764 89
imp 17765 17361
imp 17766 89
imp 17767 89
imp 17753 17768
imp 17769 89
= 10197 3575
imp 17771 89
all 17772
imp 17773 89
+ 3580 1453
= 112 17775
imp 17776 89
all 17777
imp 17778 89
imp 17779 89
imp 17774 17780
imp 17781 89
imp 17782 3833
imp 17783 89
imp 17784 89
imp 3573 17785
imp 17786 89
imp 17787 89
all 17788
imp 17789 89
imp 17790 89
all 17791
imp 17792 89
imp 17793 89
all 17794
imp 17795 89
imp 17770 17796
imp 17315 17797
imp 3323 17798
= 4528 17404
imp 17800 89
all 17801
imp 17802 89
+ 17409 1154
= 519 17804
imp 17805 89
all 17806
imp 17807 89
imp 17808 89
imp 17803 17809
imp 17810 89
imp 17811 17451
imp 17812 89
= 10697 3575
imp 17814 89
all 17815
imp 17816 89
+ 3580 2085
= 112 17818
imp 17819 89
all 17820
imp 17821 89
imp 17822 89
imp 17817 17823
imp 17824 89
imp 17825 3622
imp 17826 89
imp 17827 89
imp 3573 17828
imp 17829 89
imp 17830 89
all 17831
imp 17832 89
imp 17833 89
all 17834
imp 17835 89
imp 17836 89
all 17837
imp 17838 89
imp 17813 17839
imp 17402 17840
imp 7855 17841
all 17842
spec 16484 519 17678
spec 17843 5 17844
spec 17799 364 17845
mp 7710 17846 4778
mp 226 17847 17697
mp 16976 17848 4778
intro 17849
mp 16976 4778 4778
intro 17851
intro 17852
mp 16978 4778 17853
intro 17854
dne 17855
mp 16976 17850 17856
intro 17857
mp 16978 4778 17711
intro 17859
dne 17860
mp 423 17858 17861
intro 17862
mp 16979 17863 4778
mp 17741 4778 17864
intro 17865
gen 17866
mp 16981 4778 17867
intro 17868
dne 17869
mp 16893 17724 17870
intro 17871
mp 16896 17294 17872
intro 17873
intro 17874
mp 16982 4778 4778
intro 17876
intro 17877
mp 16984 4778 17878
intro 17879
dne 17880
mp 16982 17875 17881
intro 17882
mp 16947 4778 4778
intro 17884
intro 17885
mp 16984 4778 17886
intro 17887
dne 17888
mp 16947 17883 17889
intro 17890
mp 16985 17891 4778
mp 17293 4778 17892
intro 17893
gen 17894
mp 16987 17241 17895
intro 17896
dne 17897
intro 17898
mp 3792 4778 4778
intro 17900
intro 17901
mp 3794 4778 17902
intro 17903
dne 17904
mp 3792 17899 17905
intro 17906
mp 3794 4778 9693
intro 17908
dne 17909
mp 3573 17907 17910
intro 17911
mp 3795 17912 4778
mp 16899 4778 17913
intro 17914
gen 17915
mp 3797 4778 17916
intro 17917
dne 17918
mp 16847 4778 17919
intro 17920
gen 17921
mp 3800 4778 17922
intro 17923
dne 17924
mp 16810 4778 17925
intro 17926
gen 17927
mp 3803 4778 17928
intro 17929
dne 17930
intro 17931
gen 17932
gen 17933
gen 17934
mp 3911 4778 17935
imp 3775 3622
imp 17937 89
imp 17938 89
imp 3573 17939
imp 17940 89
imp 17941 89
all 17942
imp 17943 89
imp 17944 89
all 17945
imp 17946 89
imp 17947 89
all 17948
imp 17949 89
imp 17950 89
all 17951
imp 17952 89
all 17953
imp 4028 17954
all 17955
imp 3672 89
all 17957
imp 17958 89
all 17959
ind 4028
spec 17957 193 4778
spec 3954 1 4778
mp 3954 17962 17963
intro 17964
gen 17965
mp 17960 17961 17966
imp 3804 89
all 17968
imp 17969 89
imp 17953 17970
all 17971
imp 3717 89
all 17973
imp 17974 89
ind 17953
imp 3758 89
all 17977
spec 4027 51 4778
imp 3775 3703
imp 17980 89
imp 17981 89
imp 3573 17982
imp 17983 89
imp 17984 89
all 17985
imp 17986 89
imp 17987 89
all 17988
imp 17989 89
imp 17990 89
all 17991
imp 17992 89
imp 17993 89
all 17994
imp 17995 89
spec 17994 1 4778
imp 3588 3744
imp 17998 89
imp 17999 89
imp 3573 18000
imp 18001 89
imp 18002 89
all 18003
imp 18004 89
imp 18005 89
all 18006
imp 18007 89
imp 18008 89
all 18009
imp 18010 89
imp 18011 17993
spec 3957 5 4778
spec 18012 1 18013
mp 3758 18014 4778
mp 3717 17997 18015
intro 18016
mp 17996 4778 18017
intro 18018
gen 18019
mp 17978 17979 18020
intro 18021
dne 18022
mp 17975 17976 18023
imp 4018 89
all 18025
imp 18026 89
imp 3989 89
all 18028
imp 4111 3622
imp 18030 89
imp 18031 89
imp 3573 18032
imp 18033 89
imp 18034 89
all 18035
imp 18036 89
imp 18037 89
all 18038
imp 18039 89
imp 18040 89
all 18041
imp 18042 89
imp 18043 89
all 18044
imp 18045 89
spec 18046 1 4778
imp 9733 3619
imp 18048 89
imp 18049 89
imp 7073 18050
imp 18051 89
imp 18052 89
imp 3573 18053
imp 18054 89
imp 18055 89
all 18056
imp 18057 89
imp 18058 89
all 18059
imp 18060 89
imp 18061 89
all 18062
imp 18063 89
imp 18064 89
all 18065
imp 18066 89
spec 18065 1 4778
imp 7073 4512
imp 18069 89
imp 18070 89
imp 3573 18071
imp 18072 89
imp 18073 89
all 18074
imp 18075 89
imp 18076 89
all 18077
imp 18078 89
imp 18079 89
all 18080
imp 18081 89
imp 4405 18064
imp 18082 18083
imp 7459 4183
imp 18085 89
imp 18086 89
imp 3573 18087
imp 18088 89
imp 18089 89
all 18090
imp 18091 89
imp 18092 89
all 18093
imp 18094 89
imp 18095 89
all 18096
imp 18097 89
imp 4496 3622
imp 18099 89
imp 18100 89
imp 3573 18101
imp 18102 89
imp 18103 89
all 18104
imp 18105 89
imp 18106 89
all 18107
imp 18108 89
imp 18109 89
all 18110
imp 18111 89
imp 9762 3619
imp 18113 89
imp 18114 89
imp 7459 18115
imp 18116 89
imp 18117 89
imp 3573 18118
imp 18119 89
imp 18120 89
all 18121
imp 18122 89
imp 18123 89
all 18124
imp 18125 89
imp 18126 89
all 18127
imp 18128 89
imp 18112 18129
imp 18098 18130
all 18131
imp 7503 3961
imp 18133 89
imp 18134 89
imp 3573 18135
imp 18136 89
imp 18137 89
all 18138
imp 18139 89
imp 18140 89
all 18141
imp 18142 89
imp 18143 89
all 18144
imp 18145 89
imp 4540 3622
imp 18147 89
imp 18148 89
imp 3573 18149
imp 18150 89
imp 18151 89
all 18152
imp 18153 89
imp 18154 89
all 18155
imp 18156 89
imp 18157 89
all 18158
imp 18159 89
imp 7503 4004
imp 18161 89
imp 18162 89
imp 3573 18163
imp 18164 89
imp 18165 89
all 18166
imp 18167 89
imp 18168 89
all 18169
imp 18170 89
imp 18171 89
all 18172
imp 18173 89
imp 18160 18174
imp 18146 18175
all 18176
all 18177
spec 4023 112 4778
spec 18178 17 18179
spec 18132 5 18180
spec 18084 1 18181
mp 3975 18182 4778
mp 3989 18183 4778
mp 4018 18068 18184
intro 18185
mp 18067 4778 18186
intro 18187
gen 18188
mp 18029 18047 18189
intro 18190
dne 18191
mp 18027 4778 18192
intro 18193
gen 18194
mp 17952 4778 18195
intro 18196
dne 18197
intro 18198
gen 18199
mp 17972 18024 18200
intro 18201
gen 18202
mp 17956 17967 18203
mp 4029 4778 18204
imp 3847 104
imp 3975 18206
all 18207
all 18208
all 18209
imp 4062 18210
all 18211
imp 3658 3961
imp 18213 89
imp 18214 89
imp 3573 18215
imp 18216 89
imp 18217 89
all 18218
imp 18219 89
imp 18220 89
all 18221
imp 18222 89
imp 18223 89
all 18224
imp 18225 89
imp 3658 3833
imp 18227 89
imp 18228 89
imp 3573 18229
imp 18230 89
imp 18231 89
all 18232
imp 18233 89
imp 18234 89
all 18235
imp 18236 89
imp 18237 89
all 18238
imp 18239 89
imp 18240 104
imp 18226 18241
all 18242
all 18243
all 18244
ind 4062
= 17 1
= 1 5
imp 3658 4140
imp 18249 89
imp 18250 89
imp 3573 18251
imp 18252 89
imp 18253 89
all 18254
imp 18255 89
imp 18256 89
all 18257
imp 18258 89
imp 18259 89
all 18260
imp 18261 89
imp 18262 5714
spec 3674 17 4778
spec 18263 1 18264
mp 18240 18265 4778
refl 1
law 18267
subst 18248 1 168 18266 18268
spec 18263 5 18264
mp 18226 18270 4778
subst 18247 168 1 18269 18271
intro 18272
intro 18273
gen 18274
gen 18275
gen 18276
mp 18245 18246 18277
imp 3818 4452
imp 18279 89
imp 18280 89
imp 3573 18281
imp 18282 89
imp 18283 89
all 18284
imp 18285 89
imp 18286 89
all 18287
imp 18288 89
imp 18289 89
all 18290
imp 18291 89
imp 4018 104
imp 18292 18293
all 18294
all 18295
imp 18209 18296
all 18297
imp 17993 104
imp 7042 18299
all 18300
all 18301
ind 18209
imp 3859 3744
imp 18304 89
imp 18305 89
imp 3573 18306
imp 18307 89
imp 18308 89
all 18309
imp 18310 89
imp 18311 89
all 18312
imp 18313 89
imp 18314 89
all 18315
imp 18316 89
imp 18317 18247
imp 16053 18318
imp 4111 16022
imp 18320 89
imp 18321 89
imp 3573 18322
imp 18323 89
imp 18324 89
all 18325
imp 18326 89
imp 18327 89
all 18328
imp 18329 89
imp 18330 89
all 18331
imp 18332 89
imp 4111 3744
imp 18334 89
imp 18335 89
imp 3573 18336
imp 18337 89
imp 18338 89
all 18339
imp 18340 89
imp 18341 89
all 18342
imp 18343 89
imp 18344 89
all 18345
imp 18346 89
imp 18347 104
imp 18333 18348
all 18349
imp 4496 3961
imp 18351 89
imp 18352 89
imp 3573 18353
imp 18354 89
imp 18355 89
all 18356
imp 18357 89
imp 18358 89
all 18359
imp 18360 89
imp 18361 89
all 18362
imp 18363 89
imp 4496 3833
imp 18365 89
imp 18366 89
imp 3573 18367
imp 18368 89
imp 18369 89
all 18370
imp 18371 89
imp 18372 89
all 18373
imp 18374 89
imp 18375 89
all 18376
imp 18377 89
imp 18378 104
imp 18364 18379
all 18380
all 18381
spec 18382 51 4778
spec 18350 5 18383
spec 18319 1 18384
imp 3818 3703
imp 18386 89
imp 18387 89
imp 3573 18388
imp 18389 89
imp 18390 89
all 18391
imp 18392 89
imp 18393 89
all 18394
imp 18395 89
imp 18396 89
all 18397
imp 18398 89
imp 18399 18317
spec 3760 17 4778
spec 18400 5 18401
mp 7042 18402 4778
mp 16036 18385 18403
spec 18400 1 18401
mp 17993 18405 4778
mp 18011 18404 18406
intro 18407
intro 18408
gen 18409
gen 18410
mp 18302 18303 18411
imp 4496 3887
imp 18413 89
imp 18414 89
imp 3573 18415
imp 18416 89
imp 18417 89
all 18418
imp 18419 89
imp 18420 89
all 18421
imp 18422 89
imp 18423 89
all 18424
imp 18425 89
imp 18426 89
imp 16824 18427
imp 18428 89
imp 18429 89
all 18430
imp 18431 89
imp 18064 18432
imp 7459 3790
imp 18434 89
imp 18435 89
imp 3573 18436
imp 18437 89
imp 18438 89
all 18439
imp 18440 89
imp 18441 89
all 18442
imp 18443 89
imp 18444 89
all 18445
imp 18446 89
imp 7503 3833
imp 18448 89
imp 18449 89
imp 3573 18450
imp 18451 89
imp 18452 89
all 18453
imp 18454 89
imp 18455 89
all 18456
imp 18457 89
imp 18458 89
all 18459
imp 18460 89
imp 4540 3887
imp 18462 89
imp 18463 89
imp 3573 18464
imp 18465 89
imp 18466 89
all 18467
imp 18468 89
imp 18469 89
all 18470
imp 18471 89
imp 18472 89
all 18473
imp 18474 89
imp 18475 89
imp 18461 18476
imp 18477 89
imp 18478 89
all 18479
imp 18480 89
imp 18447 18481
all 18482
spec 3910 112 4778
spec 18483 17 18484
spec 18433 5 18485
mp 18292 18486 4778
imp 4496 16790
imp 18488 89
imp 18489 89
imp 3573 18490
imp 18491 89
imp 18492 89
all 18493
imp 18494 89
imp 18495 89
all 18496
imp 18497 89
imp 18498 89
all 18499
imp 18500 89
imp 18501 89
imp 16824 18502
imp 18503 89
imp 18504 89
all 18505
imp 16876 18476
imp 18507 89
imp 18508 89
all 18509
imp 18510 89
imp 18129 18511
imp 7503 3790
imp 18513 89
imp 18514 89
imp 3573 18515
imp 18516 89
imp 18517 89
all 18518
imp 18519 89
imp 18520 89
all 18521
imp 18522 89
imp 18523 89
all 18524
imp 18525 89
imp 9836 3833
imp 18527 89
imp 18528 89
imp 3573 18529
imp 18530 89
imp 18531 89
all 18532
imp 18533 89
imp 18534 89
all 18535
imp 18536 89
imp 18537 89
all 18538
imp 18539 89
imp 16457 3887
imp 18541 89
imp 18542 89
imp 3573 18543
imp 18544 89
imp 18545 89
all 18546
imp 18547 89
imp 18548 89
all 18549
imp 18550 89
imp 18551 89
all 18552
imp 18553 89
imp 18554 89
imp 18540 18555
imp 18556 89
imp 18557 89
all 18558
imp 18559 89
imp 18526 18560
all 18561
spec 3910 127 4778
spec 18562 112 18563
spec 18512 5 18564
mp 9750 18565 4778
= 112 17
imp 3603 4509
imp 18568 89
imp 18569 89
imp 4496 18570
imp 18571 89
imp 18572 89
imp 3573 18573
imp 18574 89
imp 18575 89
all 18576
imp 18577 89
imp 18578 89
all 18579
imp 18580 89
imp 18581 89
all 18582
imp 18583 89
imp 3603 7086
imp 18585 89
imp 18586 89
imp 4496 18587
imp 18588 89
imp 18589 89
imp 3573 18590
imp 18591 89
imp 18592 89
all 18593
imp 18594 89
imp 18595 89
all 18596
imp 18597 89
imp 18598 89
all 18599
imp 18600 89
imp 3830 7472
imp 18602 89
imp 18603 89
imp 4540 18604
imp 18605 89
imp 18606 89
imp 3573 18607
imp 18608 89
imp 18609 89
all 18610
imp 18611 89
imp 18612 89
all 18613
imp 18614 89
imp 18615 89
all 18616
imp 18617 89
imp 4540 3833
imp 18619 89
imp 18620 89
imp 3573 18621
imp 18622 89
imp 18623 89
all 18624
imp 18625 89
imp 18626 89
all 18627
imp 18628 89
imp 18629 89
all 18630
imp 18631 89
= 127 1
imp 18632 18633
imp 18618 18634
imp 16457 4377
imp 18636 89
imp 18637 89
imp 3573 18638
imp 18639 89
imp 18640 89
all 18641
imp 18642 89
imp 18643 89
all 18644
imp 18645 89
imp 18646 89
all 18647
imp 18648 89
imp 16457 4140
imp 18650 89
imp 18651 89
imp 3573 18652
imp 18653 89
imp 18654 89
all 18655
imp 18656 89
imp 18657 89
all 18658
imp 18659 89
imp 18660 89
all 18661
imp 18662 89
imp 18663 104
imp 18649 18664
all 18665
imp 17782 3961
imp 18667 89
imp 18668 89
imp 3573 18669
imp 18670 89
imp 18671 89
all 18672
imp 18673 89
imp 18674 89
all 18675
imp 18676 89
imp 18677 89
all 18678
imp 18679 89
imp 17796 104
imp 18680 18681
all 18682
all 18683
spec 18684 5 4778
spec 18666 112 18685
spec 18635 17 18686
mp 18601 18687 4778
imp 4540 16827
imp 18689 89
imp 18690 89
imp 3573 18691
imp 18692 89
imp 18693 89
all 18694
imp 18695 89
imp 18696 89
all 18697
imp 18698 89
imp 18699 89
all 18700
imp 18701 89
= 1 17
refl 5
law 18704
subst 18703 5 1 4778 18705
subst 18702 1 5 18706 4778
mp 18584 18688 18707
intro 18708
imp 16859 4509
imp 18710 89
imp 18711 89
imp 7503 18712
imp 18713 89
imp 18714 89
imp 3573 18715
imp 18716 89
imp 18717 89
all 18718
imp 18719 89
imp 18720 89
all 18721
imp 18722 89
imp 18723 89
all 18724
imp 18725 89
imp 16876 18247
imp 18726 18727
imp 17270 104
imp 17311 18729
all 18730
spec 18731 5 4778
spec 18728 1 18732
mp 18098 18733 4778
mp 16824 18734 4778
mp 104 18709 18735
intro 18736
mp 18501 4778 4778
intro 18738
intro 18739
mp 18503 4778 18740
intro 18741
dne 18742
mp 18501 18737 18743
intro 18744
mp 16824 4778 4778
intro 18746
intro 18747
mp 18503 4778 18748
intro 18749
dne 18750
mp 16824 18745 18751
intro 18752
mp 18504 18753 4778
mp 18567 4778 18754
intro 18755
gen 18756
mp 18506 18566 18757
intro 18758
dne 18759
intro 18760
mp 16804 4778 4778
intro 18762
intro 18763
mp 16806 4778 18764
intro 18765
dne 18766
mp 16804 18761 18767
intro 18768
mp 16787 4778 4778
intro 18770
intro 18771
mp 16806 4778 18772
intro 18773
dne 18774
mp 16787 18769 18775
intro 18776
mp 16807 18777 4778
mp 37 4778 18778
intro 18779
gen 18780
mp 16809 18487 18781
intro 18782
dne 18783
intro 18784
intro 18785
gen 18786
gen 18787
intro 18788
gen 18789
mp 18298 18412 18790
intro 18791
gen 18792
mp 18212 18278 18793
mp 4063 18205 18794
intro 18795
mp 4759 17936 18796
intro 18797
mp 4762 16773 18798
intro 18799
mp 4765 16019 18800
intro 18801
mp 4768 15679 18802
intro 18803
mp 4771 9721 18804
intro 18805
mp 4774 7025 18806
intro 18807
mp 4777 4778 18808
imp 4496 4140
imp 18810 89
imp 18811 89
imp 3573 18812
imp 18813 89
imp 18814 89
all 18815
imp 18816 89
imp 18817 89
all 18818
imp 18819 89
imp 18820 89
all 18821
imp 18822 89
imp 18823 89
all 18824
imp 18160 89
all 18826
imp 18827 89
spec 4028 127 4778
spec 18828 17 18829
imp 16876 89
all 18831
imp 9836 3622
imp 18833 89
imp 18834 89
imp 3573 18835
imp 18836 89
imp 18837 89
all 18838
imp 18839 89
imp 18840 89
all 18841
imp 18842 89
imp 18843 89
all 18844
imp 18845 89
imp 18846 89
all 18847
imp 18848 89
spec 4028 563 4778
spec 18849 127 18850
imp 16471 89
all 18852
imp 17782 3622
imp 18854 89
imp 18855 89
imp 3573 18856
imp 18857 89
imp 18858 89
all 18859
imp 18860 89
imp 18861 89
all 18862
imp 18863 89
imp 18864 89
all 18865
imp 18866 89
imp 18867 89
all 18868
imp 18869 89
spec 4028 512 4778
spec 18870 1 18871
= 1374 127
imp 18873 89
all 18874
imp 18875 89
= 12604 112
imp 18877 89
all 18878
imp 18879 89
= 1619 17
imp 18881 89
all 18882
imp 18883 89
imp 9848 3619
imp 18885 89
imp 18886 89
imp 9836 18887
imp 18888 89
imp 18889 89
imp 3573 18890
imp 18891 89
imp 18892 89
all 18893
imp 18894 89
imp 18895 89
all 18896
imp 18897 89
imp 18898 89
all 18899
imp 18900 89
= 1374 222
imp 18902 89
all 18903
imp 18904 89
= 1619 561
imp 18906 89
all 18907
imp 18908 89
= 562 5
imp 18910 89
all 18911
imp 18912 89
= 1619 5
imp 18914 89
all 18915
imp 18916 89
imp 18913 18917
imp 18909 18918
= 2078 17
imp 18920 89
all 18921
imp 18922 89
= 2078 5
imp 18924 89
all 18925
imp 18926 89
imp 108 18927
imp 18923 18928
all 18929
spec 125 561 4778
spec 18930 168 18931
spec 18919 112 18932
= 4478 5
imp 18934 89
all 18935
imp 18936 89
= 1619 6
imp 18938 89
all 18939
imp 18940 89
imp 18937 18941
spec 175 127 4778
spec 18942 17 18943
mp 18880 18944 4778
mp 18905 18933 18945
= 562 17
imp 18947 89
all 18948
imp 18949 89
imp 108 18913
imp 18950 18951
= 1374 17
imp 18953 89
all 18954
imp 18955 89
= 1374 5
imp 18957 89
all 18958
imp 18959 89
imp 108 18960
imp 18956 18961
all 18962
spec 125 168 4778
spec 18963 1 18964
spec 18952 112 18965
mp 16701 18966 4778
s 7590
+ 18968 1
= 18969 3575
imp 18970 89
all 18971
imp 18972 89
+ 3580 7590
= 112 18974
imp 18975 89
all 18976
imp 18977 89
imp 18978 89
imp 18973 18979
imp 18980 89
imp 17253 7086
imp 18982 89
imp 18983 89
imp 18981 18984
imp 18985 89
imp 18986 89
imp 3573 18987
imp 18988 89
imp 18989 89
all 18990
imp 18991 89
imp 18992 89
all 18993
imp 18994 89
imp 18995 89
all 18996
imp 18997 89
imp 9889 3884
imp 18999 89
imp 19000 89
imp 9877 19001
imp 19002 89
imp 19003 89
imp 3573 19004
imp 19005 89
imp 19006 89
all 19007
imp 19008 89
imp 19009 89
all 19010
imp 19011 89
imp 19012 89
all 19013
imp 19014 89
s 7787
+ 19016 1
= 19017 3575
imp 19018 89
all 19019
imp 19020 89
+ 3580 7787
= 112 19022
imp 19023 89
all 19024
imp 19025 89
imp 19026 89
imp 19021 19027
imp 19028 89
imp 19029 17381
imp 19030 89
imp 19031 89
imp 3573 19032
imp 19033 89
imp 19034 89
all 19035
imp 19036 89
imp 19037 89
all 19038
imp 19039 89
imp 19040 89
all 19041
imp 19042 89
imp 19043 108
imp 19015 19044
imp 9930 3884
imp 19046 89
imp 19047 89
imp 9918 19048
imp 19049 89
imp 19050 89
imp 3573 19051
imp 19052 89
imp 19053 89
all 19054
imp 19055 89
imp 19056 89
all 19057
imp 19058 89
imp 19059 89
all 19060
imp 19061 89
s 7924
+ 19063 1
= 19064 3575
imp 19065 89
all 19066
imp 19067 89
+ 3580 7924
= 112 19069
imp 19070 89
all 19071
imp 19072 89
imp 19073 89
imp 19068 19074
imp 19075 89
= 10197 3590
imp 19077 89
all 19078
imp 19079 89
+ 3595 1453
= 112 19081
imp 19082 89
all 19083
imp 19084 89
imp 19085 89
imp 19080 19086
imp 19087 89
imp 19088 3619
imp 19089 89
imp 19090 89
imp 19076 19091
imp 19092 89
imp 19093 89
imp 3573 19094
imp 19095 89
imp 19096 89
all 19097
imp 19098 89
imp 19099 89
all 19100
imp 19101 89
imp 19102 89
all 19103
imp 19104 89
imp 19105 108
imp 19062 19106
all 19107
imp 10126 4452
imp 19109 89
imp 19110 89
imp 3573 19111
imp 19112 89
imp 19113 89
all 19114
imp 19115 89
imp 19116 89
all 19117
imp 19118 89
imp 19119 89
all 19120
imp 19121 89
s 10113
+ 19123 1
= 19124 3575
imp 19125 89
all 19126
imp 19127 89
+ 3580 10113
= 112 19129
imp 19130 89
all 19131
imp 19132 89
imp 19133 89
imp 19128 19134
imp 19135 89
imp 19136 3833
imp 19137 89
imp 19138 89
imp 3573 19139
imp 19140 89
imp 19141 89
all 19142
imp 19143 89
imp 19144 89
all 19145
imp 19146 89
imp 19147 89
all 19148
imp 19149 89
imp 19150 108
imp 19122 19151
all 19152
all 19153
spec 4471 1091 4778
spec 19154 512 19155
spec 19108 1 19156
spec 19045 112 19157
mp 18901 19158 4778
= 562 3575
imp 19160 89
all 19161
imp 19162 89
+ 3580 127
= 112 19164
imp 19165 89
all 19166
imp 19167 89
imp 19168 89
imp 19163 19169
imp 19170 89
imp 17378 7472
imp 19172 89
imp 19173 89
imp 19171 19174
imp 19175 89
imp 19176 89
imp 3573 19177
imp 19178 89
imp 19179 89
all 19180
imp 19181 89
imp 19182 89
all 19183
imp 19184 89
imp 19185 89
all 19186
imp 19187 89
+ 519 792
= 4555 1
+ 51 12547
= 1 7060
= 7060 1
+ 12547 51
+ 12550 51
= 19195 1
+ 51 12635
+ 51 12637
= 19198 216
refl 19197
law 19200
subst 19199 12635 12547 12636 19201
spec 12589 51 12596
subst 19196 19197 19191 19202 19203
s 12547
= 1 19195
+ 12547 0
s 19207
+ 12550 0
s 19209
= 19210 193
add0 12547
law 19212
refl 19208
law 19214
subst 19211 19207 12547 19213 19215
addS 12547 0
law 19217
subst 19196 19208 19205 19216 19218
refl 19194
law 19220
subst 19206 19194 19205 19219 19221
= 7060 193
refl 3805
law 19224
subst 19223 1091 12547 12656 19225
subst 19193 19205 19194 19222 19226
subst 19193 19194 19191 19204 19227
subst 19192 3805 19191 19228 19225
+ 51 51
+ 519 19230
+ 690 19230
= 19232 1
spec 12575 51 12582
subst 19233 19197 19191 19202 19234
= 4555 12565
= 1 19230
= 19230 1
+ 51 0
s 19239
= 19240 193
add0 51
law 19242
refl 19240
law 19244
subst 19241 19239 51 19243 19245
addS 51 0
law 19247
subst 19238 19240 792 19246 19248
refl 19230
law 19250
subst 19237 19230 792 19249 19251
refl 19189
law 19253
subst 19236 792 19230 19252 19254
subst 19190 19231 19191 19235 19255
subst 19190 19191 3805 19229 19256
subst 19188 19189 3805 19257 4778
mp 18998 19159 19258
mp 363 18967 19259
mp 4098 18946 19260
intro 19261
imp 17378 4509
imp 19263 89
imp 19264 89
imp 9877 19265
imp 19266 89
imp 19267 89
imp 3573 19268
imp 19269 89
imp 19270 89
all 19271
imp 19272 89
imp 19273 89
all 19274
imp 19275 89
imp 19276 89
all 19277
imp 19278 89
imp 9889 3619
imp 19280 89
imp 19281 89
imp 9877 19282
imp 19283 89
imp 19284 89
imp 3573 19285
imp 19286 89
imp 19287 89
all 19288
imp 19289 89
imp 19290 89
all 19291
imp 19292 89
imp 19293 89
all 19294
imp 19295 89
imp 17796 19296
imp 19279 19297
imp 19088 3884
imp 19299 89
imp 19300 89
imp 9918 19301
imp 19302 89
imp 19303 89
imp 3573 19304
imp 19305 89
imp 19306 89
all 19307
imp 19308 89
imp 19309 89
all 19310
imp 19311 89
imp 19312 89
all 19313
imp 19314 89
imp 9930 3619
imp 19316 89
imp 19317 89
imp 9918 19318
imp 19319 89
imp 19320 89
imp 3573 19321
imp 19322 89
imp 19323 89
all 19324
imp 19325 89
imp 19326 89
all 19327
imp 19328 89
imp 19329 89
all 19330
imp 19331 89
imp 17839 19332
imp 19315 19333
all 19334
imp 10126 3961
imp 19336 89
imp 19337 89
imp 3573 19338
imp 19339 89
imp 19340 89
all 19341
imp 19342 89
imp 19343 89
all 19344
imp 19345 89
imp 19346 89
all 19347
imp 19348 89
= 10755 3575
imp 19350 89
all 19351
imp 19352 89
+ 3580 2402
= 112 19354
imp 19355 89
all 19356
imp 19357 89
imp 19358 89
imp 19353 19359
imp 19360 89
imp 19361 3622
imp 19362 89
imp 19363 89
imp 3573 19364
imp 19365 89
imp 19366 89
all 19367
imp 19368 89
imp 19369 89
all 19370
imp 19371 89
imp 19372 89
all 19373
imp 19374 89
imp 10126 4004
imp 19376 89
imp 19377 89
imp 3573 19378
imp 19379 89
imp 19380 89
all 19381
imp 19382 89
imp 19383 89
all 19384
imp 19385 89
imp 19386 89
all 19387
imp 19388 89
imp 19375 19389
imp 19349 19390
all 19391
all 19392
spec 4023 519 4778
spec 19393 512 19394
spec 19335 5 19395
spec 19298 1 19396
mp 17311 19397 4778
mp 16471 19398 4778
mp 18901 19262 19399
intro 19400
imp 16457 18712
imp 19402 89
imp 19403 89
imp 3573 19404
imp 19405 89
imp 19406 89
all 19407
imp 19408 89
imp 19409 89
all 19410
imp 19411 89
imp 19412 89
all 19413
imp 19414 89
= 2078 112
imp 19416 89
all 19417
imp 19418 89
imp 17782 18984
imp 19420 89
imp 19421 89
imp 3573 19422
imp 19423 89
imp 19424 89
all 19425
imp 19426 89
imp 19427 89
all 19428
imp 19429 89
imp 19430 89
all 19431
imp 19432 89
imp 17796 18913
imp 19433 19434
imp 19419 19435
= 4099 127
imp 19437 89
all 19438
imp 19439 89
imp 17378 3884
imp 19441 89
imp 19442 89
imp 17825 19443
imp 19444 89
imp 19445 89
imp 3573 19446
imp 19447 89
imp 19448 89
all 19449
imp 19450 89
imp 19451 89
all 19452
imp 19453 89
imp 19454 89
all 19455
imp 19456 89
imp 17825 4140
imp 19458 89
imp 19459 89
imp 3573 19460
imp 19461 89
imp 19462 89
all 19463
imp 19464 89
imp 19465 89
all 19466
imp 19467 89
imp 19468 89
all 19469
imp 19470 89
imp 19471 186
imp 19457 19472
imp 19440 19473
all 19474
= 665 364
imp 19476 89
all 19477
imp 19478 89
imp 19361 3961
imp 19480 89
imp 19481 89
imp 3573 19482
imp 19483 89
imp 19484 89
all 19485
imp 19486 89
imp 19487 89
all 19488
imp 19489 89
imp 19490 89
all 19491
imp 19492 89
imp 19361 4200
imp 19494 89
imp 19495 89
imp 3573 19496
imp 19497 89
imp 19498 89
all 19499
imp 19500 89
imp 19501 89
all 19502
imp 19503 89
imp 19504 89
all 19505
imp 19506 89
imp 19507 186
imp 19493 19508
imp 19479 19509
all 19510
all 19511
imp 10825 3961
imp 19513 89
imp 19514 89
imp 3573 19515
imp 19516 89
imp 19517 89
all 19518
imp 19519 89
imp 19520 89
all 19521
imp 19522 89
imp 19523 89
all 19524
imp 19525 89
imp 10825 4140
imp 19527 89
imp 19528 89
imp 3573 19529
imp 19530 89
imp 19531 89
all 19532
imp 19533 89
imp 19534 89
all 19535
imp 19536 89
imp 19537 89
all 19538
imp 19539 89
imp 19540 186
imp 19526 19541
imp 4098 19542
all 19543
all 19544
all 19545
spec 4161 519 4778
spec 19546 5 19547
spec 19512 364 19548
spec 19475 17 19549
spec 19436 1 19550
mp 18884 19551 4778
mp 19415 19552 4778
mp 16471 19553 4778
mp 16701 19401 19554
intro 19555
imp 17253 7516
imp 19557 89
imp 19558 89
imp 17782 19559
imp 19560 89
imp 19561 89
imp 3573 19562
imp 19563 89
imp 19564 89
all 19565
imp 19566 89
imp 19567 89
all 19568
imp 19569 89
imp 19570 89
all 19571
imp 19572 89
= 4484 3314
imp 19574 89
all 19575
imp 19576 89
= 4528 4483
imp 19578 89
all 19579
imp 19580 89
imp 17378 9943
imp 19582 89
imp 19583 89
imp 17825 19584
imp 19585 89
imp 19586 89
imp 3573 19587
imp 19588 89
imp 19589 89
all 19590
imp 19591 89
imp 19592 89
all 19593
imp 19594 89
imp 19595 89
all 19596
imp 19597 89
imp 17395 18927
imp 19598 19599
imp 19581 19600
= 10139 4527
imp 19602 89
all 19603
imp 19604 89
imp 19361 19301
imp 19606 89
imp 19607 89
imp 3573 19608
imp 19609 89
imp 19610 89
all 19611
imp 19612 89
imp 19613 89
all 19614
imp 19615 89
imp 19616 89
all 19617
imp 19618 89
imp 9918 19091
imp 19620 89
imp 19621 89
imp 3573 19622
imp 19623 89
imp 19624 89
all 19625
imp 19626 89
imp 19627 89
all 19628
imp 19629 89
imp 19630 89
all 19631
imp 19632 89
imp 19633 186
imp 19619 19634
imp 19605 19635
all 19636
= 665 7589
imp 19638 89
all 19639
imp 19640 89
imp 10837 3884
imp 19642 89
imp 19643 89
imp 3588 19644
imp 19645 89
imp 19646 89
imp 3573 19647
imp 19648 89
imp 19649 89
all 19650
imp 19651 89
imp 19652 89
all 19653
imp 19654 89
imp 19655 89
all 19656
imp 19657 89
imp 10837 3619
imp 19659 89
imp 19660 89
imp 10126 19661
imp 19662 89
imp 19663 89
imp 3573 19664
imp 19665 89
imp 19666 89
all 19667
imp 19668 89
imp 19669 89
all 19670
imp 19671 89
imp 19672 89
all 19673
imp 19674 89
imp 19675 186
imp 19658 19676
imp 19641 19677
all 19678
all 19679
imp 10801 3884
imp 19681 89
imp 19682 89
imp 3588 19683
imp 19684 89
imp 19685 89
imp 3573 19686
imp 19687 89
imp 19688 89
all 19689
imp 19690 89
imp 19691 89
all 19692
imp 19693 89
imp 19694 89
all 19695
imp 19696 89
imp 10801 3619
imp 19698 89
imp 19699 89
imp 3859 19700
imp 19701 89
imp 19702 89
imp 3573 19703
imp 19704 89
imp 19705 89
all 19706
imp 19707 89
imp 19708 89
all 19709
imp 19710 89
imp 19711 89
all 19712
imp 19713 89
imp 19714 186
imp 19697 19715
imp 4098 19716
all 19717
all 19718
all 19719
spec 4221 512 4778
spec 19720 1091 19721
spec 19680 690 19722
spec 19637 364 19723
spec 19601 5 19724
imp 11933 11943
imp 19581 19726
= 10139 17
imp 19728 89
all 19729
imp 19730 89
= 10139 5
imp 19732 89
all 19733
imp 19734 89
imp 108 19735
imp 19731 19736
all 19737
spec 125 3314 4778
spec 19738 1091 19739
spec 19727 1091 19740
= 12577 690
imp 19742 89
all 19743
imp 19744 89
+ 1154 1
= 19746 5
imp 19747 89
all 19748
imp 19749 89
= 4528 6
imp 19751 89
all 19752
imp 19753 89
imp 19750 19754
spec 175 690 4778
spec 19755 519 19756
mp 19745 19757 4778
mp 19577 19741 19758
mp 11925 19759 11950
mp 19577 19725 19760
mp 19573 19761 4778
mp 17311 19762 4778
mp 18884 19556 19763
intro 19764
imp 16859 7472
imp 19766 89
imp 19767 89
imp 17825 19768
imp 19769 89
imp 19770 89
imp 3573 19771
imp 19772 89
imp 19773 89
all 19774
imp 19775 89
imp 19776 89
all 19777
imp 19778 89
imp 19779 89
all 19780
imp 19781 89
= 19746 690
imp 19783 89
all 19784
imp 19785 89
+ 1216 1
= 19787 739
imp 19788 89
all 19789
imp 19790 89
imp 19361 19559
imp 19792 89
imp 19793 89
imp 3573 19794
imp 19795 89
imp 19796 89
all 19797
imp 19798 89
imp 19799 89
all 19800
imp 19801 89
imp 19802 89
all 19803
imp 19804 89
imp 17782 17256
imp 19806 89
imp 19807 89
imp 3573 19808
imp 19809 89
imp 19810 89
all 19811
imp 19812 89
imp 19813 89
all 19814
imp 19815 89
imp 19816 89
all 19817
imp 19818 89
imp 19819 18937
imp 19805 19820
imp 19791 19821
+ 1453 1
= 19823 1154
imp 19824 89
all 19825
imp 19826 89
imp 10825 19443
imp 19828 89
imp 19829 89
imp 3573 19830
imp 19831 89
imp 19832 89
all 19833
imp 19834 89
imp 19835 89
all 19836
imp 19837 89
imp 19838 89
all 19839
imp 19840 89
imp 17825 17381
imp 19842 89
imp 19843 89
imp 3573 19844
imp 19845 89
imp 19846 89
all 19847
imp 19848 89
imp 19849 89
all 19850
imp 19851 89
imp 19852 89
all 19853
imp 19854 89
imp 19855 108
imp 19841 19856
imp 19827 19857
all 19858
+ 2085 1
= 19860 112
imp 19861 89
all 19862
imp 19863 89
= 10904 3575
imp 19865 89
all 19866
imp 19867 89
+ 3580 2887
= 112 19869
imp 19870 89
all 19871
imp 19872 89
imp 19873 89
imp 19868 19874
imp 19875 89
imp 19876 19301
imp 19877 89
imp 19878 89
imp 3573 19879
imp 19880 89
imp 19881 89
all 19882
imp 19883 89
imp 19884 89
all 19885
imp 19886 89
imp 19887 89
all 19888
imp 19889 89
imp 3588 19091
imp 19891 89
imp 19892 89
imp 3573 19893
imp 19894 89
imp 19895 89
all 19896
imp 19897 89
imp 19898 89
all 19899
imp 19900 89
imp 19901 89
all 19902
imp 19903 89
imp 19904 108
imp 19890 19905
imp 19864 19906
all 19907
all 19908
imp 3859 19644
imp 19910 89
imp 19911 89
imp 3573 19912
imp 19913 89
imp 19914 89
all 19915
imp 19916 89
imp 19917 89
all 19918
imp 19919 89
imp 19920 89
all 19921
imp 19922 89
imp 3588 19661
imp 19924 89
imp 19925 89
imp 3573 19926
imp 19927 89
imp 19928 89
all 19929
imp 19930 89
imp 19931 89
all 19932
imp 19933 89
imp 19934 89
all 19935
imp 19936 89
imp 19937 108
imp 19923 19938
imp 132 19939
all 19940
all 19941
all 19942
spec 4448 364 4778
spec 19943 739 19944
spec 19909 519 19945
spec 19859 127 19946
spec 19822 17 19947
mp 19786 19948 4778
mp 19782 19949 4778
mp 19415 19950 4778
mp 18880 19765 19951
mp 18876 4778 19952
intro 19953
gen 19954
mp 18853 18872 19955
intro 19956
dne 19957
mp 720 4778 19958
intro 19959
gen 19960
mp 18832 18851 19961
intro 19962
dne 19963
mp 787 4778 19964
intro 19965
gen 19966
mp 18825 18830 19967
intro 19968
dne 19969
intro 19970
intro 19971
intro 19972
intro 19973
intro 19974
gen 19975
gen 19976
gen 19977
gen 19978
gen 19979
gen 19980
gen 19981
mp 4595 4778 19982
+ 1091 1204
s 19984
+ 19985 1
= 19986 3575
imp 19987 89
all 19988
imp 19989 89
+ 3580 19984
= 112 19991
imp 19992 89
all 19993
imp 19994 89
imp 19995 89
imp 19990 19996
imp 19997 89
imp 19998 3833
imp 19999 89
imp 20000 89
imp 3573 20001
imp 20002 89
imp 20003 89
all 20004
imp 20005 89
imp 20006 89
all 20007
imp 20008 89
imp 20009 89
all 20010
imp 20011 89
imp 20012 4677
imp 3975 20013
all 20014
all 20015
all 20016
imp 4682 20017
all 20018
+ 0 1204
s 20020
+ 20021 1
= 20022 3575
imp 20023 89
all 20024
imp 20025 89
+ 3580 20020
= 112 20027
imp 20028 89
all 20029
imp 20030 89
imp 20031 89
imp 20026 20032
imp 20033 89
imp 20034 3833
imp 20035 89
imp 20036 89
imp 3573 20037
imp 20038 89
imp 20039 89
all 20040
imp 20041 89
imp 20042 89
all 20043
imp 20044 89
imp 20045 89
all 20046
imp 20047 89
imp 20048 4677
imp 18226 20049
all 20050
all 20051
all 20052
ind 4682
+ 690 1204
= 169 20055
imp 20056 89
all 20057
imp 20058 89
imp 20059 4335
all 20060
all 20061
s 4596
* 20063 5
s 20064
= 665 20065
imp 20066 89
all 20067
imp 20068 89
* 1 20065
+ 20070 112
= 17 20071
imp 20072 89
all 20073
imp 20074 89
imp 20075 89
imp 20069 20076
imp 20077 89
imp 20078 89
imp 20062 20079
imp 20080 89
imp 20081 89
imp 808 20082
imp 20083 89
imp 20084 89
all 20085
imp 20086 89
imp 20087 89
all 20088
imp 20089 89
imp 20090 89
all 20091
imp 683 4335
all 20093
all 20094
imp 20095 1011
imp 20096 89
imp 20097 89
imp 808 20098
imp 20099 89
imp 20100 89
all 20101
imp 20102 89
imp 20103 89
all 20104
imp 20105 89
imp 20106 89
all 20107
imp 20108 89
+ 17 1204
spec 1089 792 4778
spec 20109 20110 20111
* 222 222
+ 20113 1
= 20114 17
imp 20115 89
all 20116
imp 20117 89
* 6 6
+ 20119 1
= 20120 112
imp 20121 89
all 20122
imp 20123 89
= 1 112
imp 3658 4512
imp 20126 89
imp 20127 89
imp 3573 20128
imp 20129 89
imp 20130 89
all 20131
imp 20132 89
imp 20133 89
all 20134
imp 20135 89
imp 20136 89
all 20137
imp 20138 89
imp 3658 4200
imp 20140 89
imp 20141 89
imp 3573 20142
imp 20143 89
imp 20144 89
all 20145
imp 20146 89
imp 20147 89
all 20148
imp 20149 89
imp 20150 89
all 20151
imp 20152 89
= 1 561
imp 20153 20154
spec 3674 112 4778
spec 20155 17 20156
mp 20139 20157 4778
refl 17
law 20159
subst 20125 17 222 20158 20160
+ 112 792
* 20162 20162
* 4836 4836
+ 127 792
* 20165 20165
= 20166 1
* 112 112
+ 112 20168
+ 112 20169
+ 112 20170
+ 112 20171
+ 51 20172
+ 51 20173
+ 51 20174
+ 51 20175
* 888 888
= 1 20177
= 20177 1
+ 51 112
+ 51 20180
* 20181 20181
+ 51 12548
* 20183 20183
= 20184 1
+ 51 20171
+ 51 20186
+ 20181 20187
* 127 127
+ 127 20189
+ 127 20190
+ 127 20191
+ 51 20192
+ 51 20193
+ 20183 20194
= 20195 1
+ 20180 20187
+ 51 20197
+ 12548 20194
+ 51 20199
= 20200 216
= 20199 1
+ 112 20187
+ 51 20203
+ 127 20194
+ 51 20205
= 20206 216
= 20205 1
+ 112 20186
+ 51 20209
+ 127 20193
+ 51 20211
= 20212 216
+ 127 216
+ 51 128
= 20214 20215
+ 364 8
+ 5 12604
= 20217 20218
all 20219
spec 34 112 4778
spec 20220 51 20221
spec 20216 20171 20222
refl 20210
law 20224
subst 20213 20209 20173 20223 20225
spec 20216 20186 20222
subst 20208 20210 20174 20226 20227
refl 20204
law 20229
subst 20207 20203 20174 20228 20230
+ 12548 1
= 20232 20215
spec 12594 112 12595
spec 20233 20187 20234
subst 20202 20204 20175 20231 20235
refl 20198
law 20237
subst 20201 20197 20175 20236 20238
+ 20183 1
+ 51 20232
= 20240 20241
spec 12594 20180 12595
spec 20242 20187 20243
subst 20196 20198 20176 20239 20244
* 51 20181
* 20180 20181
+ 20246 20247
* 51 20183
* 12548 20183
+ 20249 20250
= 20251 1
+ 20181 20247
+ 20183 20250
= 20254 20240
= 20250 1
+ 20181 20170
+ 20183 20191
= 20258 1
+ 20180 20170
+ 51 20260
+ 12548 20191
+ 51 20262
= 20263 216
spec 20233 20170 20234
refl 20261
law 20266
subst 20264 20260 20186 20265 20267
spec 20242 20170 20243
subst 20259 20261 20187 20268 20269
* 112 20181
+ 20246 20271
* 127 20183
+ 20249 20273
= 20274 1
+ 20181 20271
+ 20183 20273
= 20277 20240
= 20273 1
* 112 51
* 112 20180
+ 20280 20281
* 127 51
* 127 12548
+ 20283 20284
= 20285 1
+ 112 20281
+ 127 20284
= 20288 128
= 20284 1
+ 20280 20168
+ 20283 20189
+ 1 20189
= 20292 20293
spec 53 112 4778
refl 20291
law 20296
subst 20294 20280 112 20295 20297
* 127 216
* 127 1
+ 20283 20300
= 20299 20301
* 364 8
* 364 5
* 364 1
+ 20304 20305
= 20303 20306
all 20307
spec 74 112 4778
spec 20308 51 20309
spec 20302 112 20310
subst 20290 20291 20169 20298 20311
refl 20287
law 20313
subst 20289 20281 20169 20312 20314
+ 1 20284
= 20285 20316
refl 20282
law 20318
subst 20317 20280 112 20295 20319
subst 20286 20287 20170 20315 20320
spec 20302 20180 20310
subst 20279 20282 20170 20321 20322
refl 20276
law 20324
subst 20278 20271 20170 20323 20325
+ 1 20273
= 20274 20327
= 20249 1
* 51 51
* 51 20180
+ 20330 20331
* 51 12548
+ 20330 20333
= 20334 1
+ 51 20331
+ 51 20333
= 20337 216
= 20333 1
* 51 112
+ 20330 20340
* 51 127
+ 20330 20342
= 20343 1
+ 51 20340
+ 51 20342
= 20346 216
spec 56 112 4778
refl 20345
law 20349
subst 20347 20340 112 20348 20350
+ 1 20342
= 20343 20352
spec 56 51 4778
refl 20341
law 20355
subst 20353 20330 51 20354 20356
subst 20344 20345 20180 20351 20357
* 51 216
+ 20330 55
= 20359 20360
* 51 8
+ 794 55
= 20362 20363
all 20364
spec 74 51 4778
spec 20365 51 20366
spec 20361 112 20367
subst 20339 20341 20180 20358 20368
refl 20336
law 20370
subst 20338 20331 20180 20369 20371
+ 1 20333
= 20334 20373
refl 20332
law 20375
subst 20374 20330 51 20354 20376
subst 20335 20336 20181 20372 20377
spec 20361 20180 20367
subst 20329 20332 20181 20378 20379
refl 20272
law 20381
subst 20328 20246 20181 20380 20382
subst 20275 20276 20257 20326 20383
* 12548 1
+ 55 20300
= 20385 20386
* 12590 1
+ 55 59
= 20388 20389
all 20390
spec 80 51 4778
spec 20391 112 20392
spec 20387 20181 20393
subst 20256 20272 20257 20384 20394
subst 20256 20257 20187 20270 20395
refl 20253
law 20397
subst 20255 20247 20187 20396 20398
+ 1 20250
= 20251 20400
refl 20248
law 20402
subst 20401 20246 20181 20380 20403
subst 20252 20253 20188 20399 20404
* 20183 1
+ 55 20385
= 20406 20407
spec 20391 20180 20392
spec 20408 20181 20409
subst 20185 20248 20188 20405 20410
subst 20185 20188 20176 20245 20411
* 20181 4836
* 20183 888
= 20414 20406
= 888 1
+ 20180 51
+ 12548 51
= 20418 1
+ 112 51
+ 51 20420
+ 51 12603
= 20422 216
+ 1 127
= 128 20424
spec 15 112 4778
spec 20425 51 20426
refl 20421
law 20428
subst 20423 20420 20180 20427 20429
spec 20233 51 20234
subst 20419 20421 20181 20430 20431
s 20180
= 1 20418
+ 20180 0
s 20435
+ 12548 0
s 20437
= 20438 193
add0 20180
law 20440
refl 20436
law 20442
subst 20439 20435 20180 20441 20443
addS 20180 0
law 20445
subst 20419 20436 20433 20444 20446
refl 20417
law 20448
subst 20434 20417 20433 20447 20449
= 888 193
= 561 1
= 1 12603
= 12603 1
+ 112 0
s 20455
= 12613 193
add0 112
law 20458
refl 20456
law 20460
subst 20457 20455 112 20459 20461
addS 112 0
law 20463
subst 20454 20456 222 20462 20464
refl 20420
law 20466
subst 20453 20420 222 20465 20467
subst 20452 20420 20180 20427 20468
refl 4836
law 20470
subst 20451 222 20180 20469 20471
subst 20416 20433 20417 20450 20472
subst 20416 20417 20181 20432 20473
refl 20413
law 20475
subst 20415 4836 20181 20474 20476
* 1 888
= 20177 20478
refl 20164
law 20480
subst 20479 4836 20181 20474 20481
subst 20179 20413 20182 20477 20482
subst 20179 20182 20176 20412 20483
subst 20178 20164 20176 20484 20481
* 20181 20162
* 20183 20165
= 20487 20406
= 20165 1
+ 112 19230
+ 127 19230
= 20491 1
spec 20216 51 20222
subst 20492 20421 20181 20430 20493
= 20165 128
refl 20162
law 20496
subst 20495 792 19230 19252 20497
subst 20489 20490 20181 20494 20498
refl 20486
law 20500
subst 20488 20162 20181 20499 20501
* 1 20165
= 20166 20503
refl 20163
law 20505
subst 20504 20162 20181 20499 20506
subst 20167 20486 20182 20502 20507
subst 20167 20182 20176 20412 20508
subst 20167 20176 20164 20485 20509
+ 20166 1204
+ 20511 1
= 20512 20110
imp 20513 89
all 20514
imp 20515 89
+ 364 792
* 20517 20517
+ 20518 5
+ 20519 1
= 20520 135
imp 20521 89
all 20522
imp 20523 89
+ 20518 1
= 20525 112
imp 20526 89
all 20527
imp 20528 89
imp 20524 20529
+ 512 792
* 20531 20531
+ 20532 5
+ 20533 1
= 20534 18
imp 20535 89
all 20536
imp 20537 89
+ 20532 1
= 20539 17
imp 20540 89
all 20541
imp 20542 89
imp 20538 20543
all 20544
spec 166 20163 4778
spec 20545 5 20546
spec 20530 1204 20547
+ 20518 1204
+ 20549 1
= 20550 5
imp 20551 89
all 20552
imp 20553 89
= 1 20110
refl 4368
law 20556
subst 20555 4368 1 4778 20557
+ 739 1204
= 169 20559
imp 20560 89
all 20561
imp 20562 89
imp 20563 4335
all 20564
all 20565
* 4644 5
s 20567
= 665 20568
imp 20569 89
all 20570
imp 20571 89
* 1 20568
+ 20573 112
= 17 20574
imp 20575 89
all 20576
imp 20577 89
imp 20578 89
imp 20572 20579
imp 20580 89
imp 20581 89
imp 20566 20582
imp 20583 89
imp 20584 89
imp 808 20585
imp 20586 89
imp 20587 89
all 20588
imp 20589 89
imp 20590 89
all 20591
imp 20592 89
imp 20593 20554
spec 4642 112 4778
spec 20594 1 20595
mp 20090 20596 4778
subst 20554 1 4368 20558 20597
mp 20516 20548 20598
subst 318 20163 20164 20510 20599
subst 20124 222 17 20161 20600
intro 20601
imp 4300 4377
imp 20603 89
imp 20604 89
imp 3573 20605
imp 20606 89
imp 20607 89
all 20608
imp 20609 89
imp 20610 89
all 20611
imp 20612 89
imp 20613 89
all 20614
imp 20615 89
imp 4180 4509
imp 20617 89
imp 20618 89
imp 4300 20619
imp 20620 89
imp 20621 89
imp 3573 20622
imp 20623 89
imp 20624 89
all 20625
imp 20626 89
imp 20627 89
all 20628
imp 20629 89
imp 20630 89
all 20631
imp 20632 89
= 20110 1
imp 20593 20634
imp 20633 20635
imp 16859 3884
imp 20637 89
imp 20638 89
imp 4300 20639
imp 20640 89
imp 20641 89
imp 3573 20642
imp 20643 89
imp 20644 89
all 20645
imp 20646 89
imp 20647 89
all 20648
imp 20649 89
imp 20650 89
all 20651
imp 20652 89
+ 1154 1204
= 169 20654
imp 20655 89
all 20656
imp 20657 89
imp 20658 4335
all 20659
all 20660
s 20055
* 20662 5
s 20663
= 665 20664
imp 20665 89
all 20666
imp 20667 89
* 1 20664
+ 20669 112
= 17 20670
imp 20671 89
all 20672
imp 20673 89
imp 20674 89
imp 20668 20675
imp 20676 89
imp 20677 89
imp 20661 20678
imp 20679 89
imp 20680 89
imp 808 20681
imp 20682 89
imp 20683 89
all 20684
imp 20685 89
imp 20686 89
all 20687
imp 20688 89
imp 20689 4369
imp 20653 20690
all 20691
spec 4373 112 4778
spec 20692 5 20693
spec 20636 1 20694
imp 19171 20619
imp 20696 89
imp 20697 89
imp 3573 20698
imp 20699 89
imp 20700 89
all 20701
imp 20702 89
imp 20703 89
all 20704
imp 20705 89
imp 20706 89
all 20707
imp 20708 89
= 20020 1
+ 51 19230
= 1 1204
= 1204 1
+ 19230 51
+ 19230 1
+ 51 216
= 20715 20716
spec 12594 51 12595
spec 20717 51 20718
s 19230
= 1 20714
= 20714 1
+ 19230 0
s 20723
= 20724 193
add0 19230
law 20726
refl 20724
law 20728
subst 20725 20723 19230 20727 20729
addS 19230 0
law 20731
subst 20722 20724 20720 20730 20732
refl 20714
law 20734
subst 20721 20714 20720 20733 20735
= 1204 193
refl 1204
law 20738
subst 20737 792 19230 19252 20739
subst 20713 20720 20714 20736 20740
subst 20713 20714 20711 20719 20741
subst 20712 1204 20711 20742 20739
+ 0 20711
spec 3 20711 4778
= 20020 2
refl 20020
law 20747
subst 20746 1204 20711 20742 20748
subst 20710 20744 20711 20745 20749
subst 20710 20711 1204 20743 20750
subst 20709 20020 1204 20751 4778
mp 20616 20695 20752
mp 20090 20753 4778
mp 4369 20602 20754
mp 20118 4778 20755
intro 20756
gen 20757
mp 20092 20112 20758
intro 20759
dne 20760
intro 20761
intro 20762
gen 20763
gen 20764
gen 20765
mp 20053 20054 20766
imp 19998 4004
imp 20768 89
imp 20769 89
imp 3573 20770
imp 20771 89
imp 20772 89
all 20773
imp 20774 89
imp 20775 89
all 20776
imp 20777 89
imp 20778 89
all 20779
imp 20780 89
imp 20781 4677
imp 18292 20782
all 20783
all 20784
imp 20016 20785
all 20786
+ 864 1204
s 20788
+ 20789 1
= 20790 3575
imp 20791 89
all 20792
imp 20793 89
+ 3580 20788
= 112 20795
imp 20796 89
all 20797
imp 20798 89
imp 20799 89
imp 20794 20800
imp 20801 89
imp 20802 3703
imp 20803 89
imp 20804 89
imp 3573 20805
imp 20806 89
imp 20807 89
all 20808
imp 20809 89
imp 20810 89
all 20811
imp 20812 89
imp 20813 89
all 20814
imp 20815 89
imp 20816 4677
imp 7042 20817
all 20818
all 20819
ind 20016
+ 20063 1
= 20822 3575
imp 20823 89
all 20824
imp 20825 89
+ 3580 4596
= 112 20827
imp 20828 89
all 20829
imp 20830 89
imp 20831 89
imp 20826 20832
imp 20833 89
imp 20834 3744
imp 20835 89
imp 20836 89
imp 3573 20837
imp 20838 89
imp 20839 89
all 20840
imp 20841 89
imp 20842 89
all 20843
imp 20844 89
imp 20845 89
all 20846
imp 20847 89
imp 4657 3744
imp 20849 89
imp 20850 89
imp 3573 20851
imp 20852 89
imp 20853 89
all 20854
imp 20855 89
imp 20856 89
all 20857
imp 20858 89
imp 20859 89
all 20860
imp 20861 89
= 20114 5
imp 20863 89
all 20864
imp 20865 89
imp 20862 20866
imp 16053 20867
+ 20662 1
= 20869 3575
imp 20870 89
all 20871
imp 20872 89
+ 3580 20055
= 112 20874
imp 20875 89
all 20876
imp 20877 89
imp 20878 89
imp 20873 20879
imp 20880 89
imp 20881 3744
imp 20882 89
imp 20883 89
imp 3573 20884
imp 20885 89
imp 20886 89
all 20887
imp 20888 89
imp 20889 89
all 20890
imp 20891 89
imp 20892 89
all 20893
imp 20894 89
imp 20895 4677
imp 18333 20896
all 20897
s 20559
+ 20899 1
= 20900 3575
imp 20901 89
all 20902
imp 20903 89
+ 3580 20559
= 112 20905
imp 20906 89
all 20907
imp 20908 89
imp 20909 89
imp 20904 20910
imp 20911 89
imp 20912 3833
imp 20913 89
imp 20914 89
imp 3573 20915
imp 20916 89
imp 20917 89
all 20918
imp 20919 89
imp 20920 89
all 20921
imp 20922 89
imp 20923 89
all 20924
imp 20925 89
imp 20926 4677
imp 18364 20927
all 20928
all 20929
spec 20930 51 4778
spec 20898 5 20931
spec 20868 1 20932
mp 16036 20933 18403
s 20063
+ 20935 1
= 20936 3575
imp 20937 89
all 20938
imp 20939 89
+ 3580 20063
= 112 20941
imp 20942 89
all 20943
imp 20944 89
imp 20945 89
imp 20940 20946
imp 20947 89
imp 20948 3703
imp 20949 89
imp 20950 89
imp 3573 20951
imp 20952 89
imp 20953 89
all 20954
imp 20955 89
imp 20956 89
all 20957
imp 20958 89
imp 20959 89
all 20960
imp 20961 89
s 4644
+ 20963 1
= 20964 3575
imp 20965 89
all 20966
imp 20967 89
+ 3580 4644
= 112 20969
imp 20970 89
all 20971
imp 20972 89
imp 20973 89
imp 20968 20974
imp 20975 89
imp 20976 3703
imp 20977 89
imp 20978 89
imp 3573 20979
imp 20980 89
imp 20981 89
all 20982
imp 20983 89
imp 20984 89
all 20985
imp 20986 89
imp 20987 89
all 20988
imp 20989 89
imp 20990 20862
spec 3760 20110 4778
spec 20991 1 20992
imp 19171 7028
imp 20994 89
imp 20995 89
imp 3573 20996
imp 20997 89
imp 20998 89
all 20999
imp 21000 89
imp 21001 89
all 21002
imp 21003 89
imp 21004 89
all 21005
imp 21006 89
+ 168 1204
s 20110
+ 222 1204
= 21010 1
+ 51 17
+ 51 21012
+ 51 21013
+ 51 21014
+ 112 1204
s 21016
= 1 21017
= 21017 1
+ 21014 51
+ 51 20181
+ 21021 51
= 21022 1
+ 21013 51
+ 51 21024
+ 20181 51
+ 51 21026
= 21027 216
= 21026 1
+ 21012 51
+ 51 21030
+ 51 20417
= 21032 216
= 20417 1
+ 17 51
+ 51 21035
= 20421 216
+ 1 112
= 113 21038
spec 15 17 4778
spec 21039 51 21040
refl 21036
law 21042
subst 21037 21035 21012 21041 21043
+ 20180 1
+ 51 113
= 21045 21046
spec 12594 17 12595
spec 21047 51 21048
subst 21034 21036 21013 21044 21049
refl 21031
law 21051
subst 21033 21030 21013 21050 21052
+ 20181 1
+ 51 21045
= 21054 21055
spec 12594 21012 12595
spec 21056 51 21057
subst 21029 21031 21014 21053 21058
refl 21025
law 21060
subst 21028 21024 21014 21059 21061
+ 21021 1
+ 51 21054
= 21063 21064
spec 12594 21013 12595
spec 21065 51 21066
subst 21023 21025 21015 21062 21067
s 21014
= 1 21022
+ 21014 0
s 21071
+ 21021 0
s 21073
= 21074 193
add0 21014
law 21076
refl 21072
law 21078
subst 21075 21071 21014 21077 21079
addS 21014 0
law 21081
subst 21023 21072 21069 21080 21082
refl 21020
law 21084
subst 21070 21020 21069 21083 21085
= 21017 193
= 21016 1
+ 17 20711
+ 112 20711
= 21090 1
+ 17 19230
+ 51 21092
+ 51 20490
= 21094 216
= 20490 1
+ 112 216
= 21097 21046
+ 127 8
+ 5 128
= 21099 21100
all 21101
spec 34 17 4778
spec 21102 51 21103
spec 21098 51 21104
subst 21096 21036 21013 21044 21105
refl 21093
law 21107
subst 21095 21092 21013 21106 21108
spec 21098 19230 21104
subst 21091 21093 21014 21109 21110
= 21016 113
refl 20110
law 21113
subst 21112 1204 20711 20742 21114
subst 21088 21089 21014 21111 21115
refl 21009
law 21117
subst 21087 20110 21014 21116 21118
subst 21019 21069 21020 21086 21119
subst 21019 21020 21015 21068 21120
subst 21018 21009 21015 21121 21118
+ 21012 20711
+ 20180 20711
= 21124 1
+ 51 21089
+ 51 21090
= 21127 216
refl 21126
law 21129
subst 21128 21089 21014 21111 21130
spec 21047 20711 21048
subst 21125 21126 21015 21131 21132
+ 21012 1204
+ 20180 1204
= 21135 21045
refl 21134
law 21137
subst 21136 1204 20711 20742 21138
+ 1 1204
= 21010 21140
= 222 1
= 1 20420
= 20420 1
+ 17 0
s 21145
= 20456 193
add0 17
law 21148
refl 21146
law 21150
subst 21147 21145 17 21149 21151
addS 17 0
law 21153
subst 21144 21146 168 21152 21154
refl 21035
law 21156
subst 21143 21035 168 21155 21157
subst 21142 21035 21012 21041 21158
refl 21008
law 21160
subst 21141 168 21012 21159 21161
subst 21011 21134 21123 21139 21162
subst 21011 21123 21015 21133 21163
subst 21011 21015 21009 21122 21164
subst 21007 21008 21009 21165 4778
mp 20962 20993 21166
mp 20848 20934 21167
intro 21168
intro 21169
gen 21170
gen 21171
mp 20820 20821 21172
s 20899
+ 21174 1
= 21175 3575
imp 21176 89
all 21177
imp 21178 89
+ 3580 20899
= 112 21180
imp 21181 89
all 21182
imp 21183 89
imp 21184 89
imp 21179 21185
imp 21186 89
imp 21187 4200
imp 21188 89
imp 21189 89
imp 3573 21190
imp 21191 89
imp 21192 89
all 21193
imp 21194 89
imp 21195 89
all 21196
imp 21197 89
imp 21198 89
all 21199
imp 21200 89
imp 20912 16790
imp 21202 89
imp 21203 89
imp 3573 21204
imp 21205 89
imp 21206 89
all 21207
imp 21208 89
imp 21209 89
all 21210
imp 21211 89
imp 21212 89
all 21213
imp 21214 89
imp 21215 89
imp 21201 21216
imp 21217 89
imp 21218 89
all 21219
s 20662
+ 21221 1
= 21222 3575
imp 21223 89
all 21224
imp 21225 89
+ 3580 20662
= 112 21227
imp 21228 89
all 21229
imp 21230 89
imp 21231 89
imp 21226 21232
imp 21233 89
imp 21234 9736
imp 21235 89
imp 21236 89
imp 3573 21237
imp 21238 89
imp 21239 89
all 21240
imp 21241 89
imp 21242 89
all 21243
imp 21244 89
imp 21245 89
all 21246
imp 21247 89
imp 21187 18115
imp 21249 89
imp 21250 89
imp 3573 21251
imp 21252 89
imp 21253 89
all 21254
imp 21255 89
imp 21256 89
all 21257
imp 21258 89
imp 21259 89
all 21260
imp 21261 89
s 20654
s 21263
+ 21264 1
= 21265 3575
imp 21266 89
all 21267
imp 21268 89
+ 3580 21263
= 112 21270
imp 21271 89
all 21272
imp 21273 89
imp 21274 89
imp 21269 21275
imp 21276 89
imp 21277 16862
imp 21278 89
imp 21279 89
imp 3573 21280
imp 21281 89
imp 21282 89
all 21283
imp 21284 89
imp 21285 89
all 21286
imp 21287 89
imp 21288 89
all 21289
imp 21290 89
+ 21263 1
= 21292 3575
imp 21293 89
all 21294
imp 21295 89
+ 3580 20654
= 112 21297
imp 21298 89
all 21299
imp 21300 89
imp 21301 89
imp 21296 21302
imp 21303 89
imp 21304 3887
imp 21305 89
imp 21306 89
imp 3573 21307
imp 21308 89
imp 21309 89
all 21310
imp 21311 89
imp 21312 89
all 21313
imp 21314 89
imp 21315 89
all 21316
imp 21317 89
imp 21318 89
imp 21291 21319
imp 21320 89
imp 21321 89
all 21322
imp 21323 89
imp 21262 21324
imp 21277 3790
imp 21326 89
imp 21327 89
imp 3573 21328
imp 21329 89
imp 21330 89
all 21331
imp 21332 89
imp 21333 89
all 21334
imp 21335 89
imp 21336 89
all 21337
imp 21338 89
+ 1216 1204
s 21340
s 21341
+ 21342 1
= 21343 3575
imp 21344 89
all 21345
imp 21346 89
+ 3580 21341
= 112 21348
imp 21349 89
all 21350
imp 21351 89
imp 21352 89
imp 21347 21353
imp 21354 89
imp 21355 3833
imp 21356 89
imp 21357 89
imp 3573 21358
imp 21359 89
imp 21360 89
all 21361
imp 21362 89
imp 21363 89
all 21364
imp 21365 89
imp 21366 89
all 21367
imp 21368 89
+ 21341 1
= 21370 3575
imp 21371 89
all 21372
imp 21373 89
+ 3580 21340
= 112 21375
imp 21376 89
all 21377
imp 21378 89
imp 21379 89
imp 21374 21380
imp 21381 89
imp 21382 3887
imp 21383 89
imp 21384 89
imp 3573 21385
imp 21386 89
imp 21387 89
all 21388
imp 21389 89
imp 21390 89
all 21391
imp 21392 89
imp 21393 89
all 21394
imp 21395 89
imp 21396 89
imp 21369 21397
imp 21398 89
imp 21399 89
all 21400
imp 21401 89
imp 21339 21402
all 21403
spec 3910 4604 4778
spec 21404 112 21405
spec 21325 5 21406
imp 19171 9765
imp 21408 89
imp 21409 89
imp 3573 21410
imp 21411 89
imp 21412 89
all 21413
imp 21414 89
imp 21415 89
all 21416
imp 21417 89
imp 21418 89
all 21419
imp 21420 89
+ 561 1204
+ 563 1204
= 21423 1
+ 51 20183
+ 51 21425
= 1 4340
= 4340 1
+ 21425 51
+ 51 12551
+ 51 21430
+ 21431 51
= 21432 1
+ 20183 51
+ 51 21434
+ 21430 51
+ 51 21436
= 21437 216
= 21436 1
+ 51 20418
+ 12551 51
+ 51 21441
= 21442 216
= 21441 1
+ 51 12609
= 21445 216
refl 20422
law 21447
subst 21446 12603 12548 12608 21448
spec 12683 51 12684
subst 21444 20422 20183 21449 21450
refl 21440
law 21452
subst 21443 20418 20183 21451 21453
+ 21430 1
+ 51 12682
= 21455 21456
spec 12594 12548 12595
spec 21457 51 21458
subst 21439 21440 21425 21454 21459
refl 21435
law 21461
subst 21438 21434 21425 21460 21462
+ 21431 1
+ 51 21455
= 21464 21465
spec 12594 20183 12595
spec 21466 51 21467
subst 21433 21435 21426 21463 21468
s 21425
= 1 21432
+ 21425 0
s 21472
+ 21431 0
s 21474
= 21475 193
add0 21425
law 21477
refl 21473
law 21479
subst 21476 21472 21425 21478 21480
addS 21425 0
law 21482
subst 21433 21473 21470 21481 21483
refl 21429
law 21485
subst 21471 21429 21470 21484 21486
= 4340 193
= 4339 1
+ 127 20711
+ 364 20711
= 21491 1
+ 51 20491
+ 364 19230
+ 51 21494
= 21495 216
= 21494 1
spec 12671 51 12677
subst 21497 20422 20183 21449 21498
refl 21493
law 21500
subst 21496 20491 20183 21499 21501
spec 12671 19230 12677
subst 21492 21493 21425 21502 21503
= 4339 12604
refl 4604
law 21506
subst 21505 1204 20711 20742 21507
subst 21489 21490 21425 21504 21508
refl 4605
law 21510
subst 21488 4604 21425 21509 21511
subst 21428 21470 21429 21487 21512
subst 21428 21429 21426 21469 21513
subst 21427 4605 21426 21514 21511
+ 12548 20711
+ 12551 20711
= 21517 1
+ 51 21490
+ 51 21491
= 21520 216
refl 21519
law 21522
subst 21521 21490 21425 21504 21523
spec 12683 20711 12684
subst 21518 21519 21426 21524 21525
+ 12548 1204
+ 12551 1204
= 21528 12682
refl 21527
law 21530
subst 21529 1204 20711 20742 21531
= 21423 21140
refl 21422
law 21534
subst 21533 561 12548 12628 21535
subst 21424 21527 21516 21532 21536
subst 21424 21516 21426 21526 21537
subst 21424 21426 4605 21515 21538
subst 21421 21422 4605 21539 4778
mp 21248 21407 21540
* 561 561
+ 21542 1
= 21543 112
imp 21544 89
all 21545
imp 21546 89
imp 21304 3833
imp 21548 89
imp 21549 89
imp 3573 21550
imp 21551 89
imp 21552 89
all 21553
imp 21554 89
imp 21555 89
all 21556
imp 21557 89
imp 21558 89
all 21559
imp 21560 89
imp 21561 89
all 21562
imp 21382 3622
imp 21564 89
imp 21565 89
imp 3573 21566
imp 21567 89
imp 21568 89
all 21569
imp 21570 89
imp 21571 89
all 21572
imp 21573 89
imp 21574 89
all 21575
imp 21576 89
imp 21577 89
all 21578
imp 21579 89
spec 4028 4339 4778
spec 21580 5 21581
* 563 563
+ 21583 1
= 21584 127
imp 21585 89
all 21586
imp 21587 89
= 21584 5
imp 21589 89
all 21590
imp 21591 89
+ 4684 1
= 21593 17
imp 21594 89
all 21595
imp 21596 89
= 21593 5
imp 21598 89
all 21599
imp 21600 89
imp 108 21601
imp 21597 21602
* 1091 1091
+ 21604 1
= 21605 17
imp 21606 89
all 21607
imp 21608 89
= 21605 5
imp 21610 89
all 21611
imp 21612 89
imp 108 21613
imp 21609 21614
all 21615
spec 125 21542 4778
spec 21616 1 21617
spec 21603 112 21618
imp 4137 7516
imp 21620 89
imp 21621 89
imp 16457 21622
imp 21623 89
imp 21624 89
imp 3573 21625
imp 21626 89
imp 21627 89
all 21628
imp 21629 89
imp 21630 89
all 21631
imp 21632 89
imp 21633 89
all 21634
imp 21635 89
imp 21382 4140
imp 21637 89
imp 21638 89
imp 3573 21639
imp 21640 89
imp 21641 89
all 21642
imp 21643 89
imp 21644 89
all 21645
imp 21646 89
imp 21647 89
all 21648
imp 21649 89
imp 21650 21601
imp 21636 21651
imp 17782 4183
imp 21653 89
imp 21654 89
imp 3573 21655
imp 21656 89
imp 21657 89
all 21658
imp 21659 89
imp 21660 89
all 21661
imp 21662 89
imp 21663 89
all 21664
imp 21665 89
+ 1453 1204
s 21667
+ 21668 1
= 21669 3575
imp 21670 89
all 21671
imp 21672 89
+ 3580 21667
= 112 21674
imp 21675 89
all 21676
imp 21677 89
imp 21678 89
imp 21673 21679
imp 21680 89
imp 21681 4200
imp 21682 89
imp 21683 89
imp 3573 21684
imp 21685 89
imp 21686 89
all 21687
imp 21688 89
imp 21689 89
all 21690
imp 21691 89
imp 21692 89
all 21693
imp 21694 89
imp 21695 4677
imp 21666 21696
all 21697
imp 17825 3961
imp 21699 89
imp 21700 89
imp 3573 21701
imp 21702 89
imp 21703 89
all 21704
imp 21705 89
imp 21706 89
all 21707
imp 21708 89
imp 21709 89
all 21710
imp 21711 89
+ 2085 1204
s 21713
+ 21714 1
= 21715 3575
imp 21716 89
all 21717
imp 21718 89
+ 3580 21713
= 112 21720
imp 21721 89
all 21722
imp 21723 89
imp 21724 89
imp 21719 21725
imp 21726 89
imp 21727 3833
imp 21728 89
imp 21729 89
imp 3573 21730
imp 21731 89
imp 21732 89
all 21733
imp 21734 89
imp 21735 89
all 21736
imp 21737 89
imp 21738 89
all 21739
imp 21740 89
imp 21741 4677
imp 21712 21742
all 21743
all 21744
spec 21745 17 4778
spec 21698 127 21746
spec 21652 1 21747
mp 18618 21748 4778
mp 21561 21749 4778
mp 21592 21619 21750
imp 21304 18587
imp 21752 89
imp 21753 89
imp 3573 21754
imp 21755 89
imp 21756 89
all 21757
imp 21758 89
imp 21759 89
all 21760
imp 21761 89
imp 21762 89
all 21763
imp 21764 89
imp 21382 4377
imp 21766 89
imp 21767 89
imp 3573 21768
imp 21769 89
imp 21770 89
all 21771
imp 21772 89
imp 21773 89
all 21774
imp 21775 89
imp 21776 89
all 21777
imp 21778 89
imp 21382 3833
imp 21780 89
imp 21781 89
imp 3573 21782
imp 21783 89
imp 21784 89
all 21785
imp 21786 89
imp 21787 89
all 21788
imp 21789 89
imp 21790 89
all 21791
imp 21792 89
imp 21793 108
imp 21779 21794
imp 132 21795
= 12604 127
imp 21797 89
all 21798
imp 21799 89
imp 21681 4183
imp 21801 89
imp 21802 89
imp 3573 21803
imp 21804 89
imp 21805 89
all 21806
imp 21807 89
imp 21808 89
all 21809
imp 21810 89
imp 21811 89
all 21812
imp 21813 89
imp 21681 4140
imp 21815 89
imp 21816 89
imp 3573 21817
imp 21818 89
imp 21819 89
all 21820
imp 21821 89
imp 21822 89
all 21823
imp 21824 89
imp 21825 89
all 21826
imp 21827 89
imp 21828 108
imp 21814 21829
imp 21800 21830
all 21831
= 4478 112
imp 21833 89
all 21834
imp 21835 89
imp 21727 20639
imp 21837 89
imp 21838 89
imp 3573 21839
imp 21840 89
imp 21841 89
all 21842
imp 21843 89
imp 21844 89
all 21845
imp 21846 89
imp 21847 89
all 21848
imp 21849 89
imp 21741 108
imp 21850 21851
imp 21836 21852
all 21853
all 21854
+ 2402 1204
s 21856
+ 21857 1
= 21858 3575
imp 21859 89
all 21860
imp 21861 89
+ 3580 21856
= 112 21863
imp 21864 89
all 21865
imp 21866 89
imp 21867 89
imp 21862 21868
imp 21869 89
imp 21870 4377
imp 21871 89
imp 21872 89
imp 3573 21873
imp 21874 89
imp 21875 89
all 21876
imp 21877 89
imp 21878 89
all 21879
imp 21880 89
imp 21881 89
all 21882
imp 21883 89
imp 21870 3833
imp 21885 89
imp 21886 89
imp 3573 21887
imp 21888 89
imp 21889 89
all 21890
imp 21891 89
imp 21892 89
all 21893
imp 21894 89
imp 21895 89
all 21896
imp 21897 89
imp 21898 108
imp 21884 21899
imp 132 21900
all 21901
all 21902
all 21903
spec 4412 4596 4778
spec 21904 17 21905
spec 21855 5 21906
spec 21832 1 21907
spec 21796 112 21908
imp 21277 20639
imp 21910 89
imp 21911 89
imp 3573 21912
imp 21913 89
imp 21914 89
all 21915
imp 21916 89
imp 21917 89
all 21918
imp 21919 89
imp 21920 89
all 21921
imp 21922 89
= 2078 4644
imp 21924 89
all 21925
imp 21926 89
= 4099 20662
imp 21928 89
all 21929
imp 21930 89
imp 9836 18984
imp 21932 89
imp 21933 89
imp 3573 21934
imp 21935 89
imp 21936 89
all 21937
imp 21938 89
imp 21939 89
all 21940
imp 21941 89
imp 21942 89
all 21943
imp 21944 89
imp 21355 17256
imp 21946 89
imp 21947 89
imp 3573 21948
imp 21949 89
imp 21950 89
all 21951
imp 21952 89
imp 21953 89
all 21954
imp 21955 89
imp 21956 89
all 21957
imp 21958 89
imp 21959 635
imp 21945 21960
imp 21931 21961
= 4484 20899
imp 21963 89
all 21964
imp 21965 89
imp 9877 19443
imp 21967 89
imp 21968 89
imp 3573 21969
imp 21970 89
imp 21971 89
all 21972
imp 21973 89
imp 21974 89
all 21975
imp 21976 89
imp 21977 89
all 21978
imp 21979 89
s 21668
+ 21981 1
= 21982 3575
imp 21983 89
all 21984
imp 21985 89
+ 3580 21668
= 112 21987
imp 21988 89
all 21989
imp 21990 89
imp 21991 89
imp 21986 21992
imp 21993 89
imp 21994 17381
imp 21995 89
imp 21996 89
imp 3573 21997
imp 21998 89
imp 21999 89
all 22000
imp 22001 89
imp 22002 89
all 22003
imp 22004 89
imp 22005 89
all 22006
imp 22007 89
imp 22008 108
imp 21980 22009
imp 21966 22010
all 22011
= 4528 112
imp 22013 89
all 22014
imp 22015 89
imp 19315 19905
imp 22016 22017
all 22018
all 22019
spec 19943 864 19944
spec 22020 20063 22021
spec 22012 17 22022
spec 21962 5 22023
= 20788 20063
spec 21925 1204 4778
= 19984 1
+ 51 512
+ 51 22028
+ 51 22029
+ 51 22030
= 1 4644
= 4644 1
+ 22030 51
+ 51 19191
+ 22035 51
= 22036 1
+ 22029 51
+ 51 22038
+ 19191 51
+ 51 22040
= 22041 216
= 22040 1
+ 22028 51
+ 51 22044
+ 51 19194
= 22046 216
= 19194 1
+ 512 51
+ 51 22049
= 19197 216
+ 1 519
= 4473 22052
spec 15 512 4778
spec 22053 51 22054
refl 22050
law 22056
subst 22051 22049 22028 22055 22057
+ 12547 1
+ 51 4473
= 22059 22060
spec 12594 512 12595
spec 22061 51 22062
subst 22048 22050 22029 22058 22063
refl 22045
law 22065
subst 22047 22044 22029 22064 22066
+ 19191 1
+ 51 22059
= 22068 22069
spec 12594 22028 12595
spec 22070 51 22071
subst 22043 22045 22030 22067 22072
refl 22039
law 22074
subst 22042 22038 22030 22073 22075
+ 22035 1
+ 51 22068
= 22077 22078
spec 12594 22029 12595
spec 22079 51 22080
subst 22037 22039 22031 22076 22081
s 22030
= 1 22036
+ 22030 0
s 22085
+ 22035 0
s 22087
= 22088 193
add0 22030
law 22090
refl 22086
law 22092
subst 22089 22085 22030 22091 22093
addS 22030 0
law 22095
subst 22037 22086 22083 22094 22096
refl 22034
law 22098
subst 22084 22034 22083 22097 22099
= 4644 193
= 4315 1
+ 512 20711
+ 519 20711
= 22104 1
+ 512 19230
+ 51 22106
+ 51 19231
= 22108 216
= 19231 1
+ 519 216
= 22111 22060
+ 690 8
+ 5 12565
= 22113 22114
all 22115
spec 34 512 4778
spec 22116 51 22117
spec 22112 51 22118
subst 22110 22050 22029 22058 22119
refl 22107
law 22121
subst 22109 22106 22029 22120 22122
spec 22112 19230 22118
subst 22105 22107 22030 22123 22124
= 4315 4473
refl 4596
law 22127
subst 22126 1204 20711 20742 22128
subst 22102 22103 22030 22125 22129
refl 20063
law 22131
subst 22101 4596 22030 22130 22132
subst 22033 22083 22034 22100 22133
subst 22033 22034 22031 22082 22134
subst 22032 20063 22031 22135 22132
+ 22028 20711
+ 12547 20711
= 22138 1
+ 51 22103
+ 51 22104
= 22141 216
refl 22140
law 22143
subst 22142 22103 22030 22125 22144
spec 22061 20711 22062
subst 22139 22140 22031 22145 22146
+ 22028 1204
+ 12547 1204
= 22149 22059
refl 22148
law 22151
subst 22150 1204 20711 20742 22152
= 19984 21140
= 1091 1
= 1 12635
= 12635 1
+ 512 0
s 22158
= 12641 193
add0 512
law 22161
refl 22159
law 22163
subst 22160 22158 512 22162 22164
addS 512 0
law 22166
subst 22157 22159 864 22165 22167
refl 22049
law 22169
subst 22156 22049 864 22168 22170
subst 22155 22049 22028 22055 22171
refl 20788
law 22173
subst 22154 864 22028 22172 22174
subst 22027 22148 22137 22153 22175
subst 22027 22137 22031 22147 22176
subst 22027 22031 20063 22136 22177
mp 22025 22026 22178
intro 22179
mp 21927 22024 22180
mp 18726 22181 4778
mp 21923 22182 4778
mp 117 21909 22183
mp 21561 22184 4778
mp 21765 22185 4778
mp 363 21751 22186
mp 21588 4778 22187
intro 22188
gen 22189
mp 21563 21582 22190
intro 22191
dne 22192
intro 22193
mp 21215 4778 4778
intro 22195
intro 22196
mp 21217 4778 22197
intro 22198
dne 22199
mp 21215 22194 22200
intro 22201
mp 21201 4778 4778
intro 22203
intro 22204
mp 21217 4778 22205
intro 22206
dne 22207
mp 21201 22202 22208
intro 22209
mp 21218 22210 4778
mp 21547 4778 22211
intro 22212
gen 22213
mp 21220 21541 22214
intro 22215
dne 22216
intro 22217
mp 16804 22218 18767
intro 22219
mp 16787 22220 18775
intro 22221
mp 16807 22222 4778
mp 20118 4778 22223
intro 22224
gen 22225
mp 16809 18487 22226
intro 22227
dne 22228
intro 22229
intro 22230
gen 22231
gen 22232
intro 22233
gen 22234
mp 20787 21173 22235
intro 22236
gen 22237
mp 20019 20767 22238
mp 4683 4778 22239
imp 4154 89
all 22241
imp 18112 89
all 22243
imp 22244 89
spec 4028 112 4778
spec 22245 17 22246
s 21583
+ 22248 1
= 22249 3590
imp 22250 89
all 22251
imp 22252 89
+ 3595 21583
= 112 22254
imp 22255 89
all 22256
imp 22257 89
imp 22258 89
imp 22253 22259
imp 22260 89
imp 22261 3619
imp 22262 89
imp 22263 89
imp 4496 22264
imp 22265 89
imp 22266 89
imp 3573 22267
imp 22268 89
imp 22269 89
all 22270
imp 22271 89
imp 22272 89
all 22273
imp 22274 89
imp 22275 89
all 22276
imp 22277 89
imp 22278 89
all 22279
* 193 193
spec 18828 22281 18829
imp 21304 16862
imp 22283 89
imp 22284 89
imp 3573 22285
imp 22286 89
imp 22287 89
all 22288
imp 22289 89
imp 22290 89
all 22291
imp 22292 89
imp 22293 89
all 22294
imp 22295 89
imp 22296 89
all 22297
spec 21580 127 21581
= 1619 364
imp 22300 89
all 22301
imp 22302 89
+ 1453 792
s 22304
+ 22305 1
= 22306 3575
imp 22307 89
all 22308
imp 22309 89
+ 3580 22304
= 112 22311
imp 22312 89
all 22313
imp 22314 89
imp 22315 89
imp 22310 22316
imp 22317 89
imp 22318 3833
imp 22319 89
imp 22320 89
imp 3573 22321
imp 22322 89
imp 22323 89
all 22324
imp 22325 89
imp 22326 89
all 22327
imp 22328 89
imp 22329 89
all 22330
imp 22331 89
imp 22332 89
all 22333
+ 2085 792
s 22335
+ 22336 1
= 22337 3575
imp 22338 89
all 22339
imp 22340 89
+ 3580 22335
= 112 22342
imp 22343 89
all 22344
imp 22345 89
imp 22346 89
imp 22341 22347
imp 22348 89
imp 22349 3622
imp 22350 89
imp 22351 89
imp 3573 22352
imp 22353 89
imp 22354 89
all 22355
imp 22356 89
imp 22357 89
all 22358
imp 22359 89
imp 22360 89
all 22361
imp 22362 89
imp 22363 89
all 22364
imp 22365 89
spec 4028 19189 4778
spec 22366 5 22367
= 2078 512
imp 22369 89
all 22370
imp 22371 89
= 4099 364
imp 22373 89
all 22374
imp 22375 89
* 3314 3314
s 22377
+ 22378 1
= 22379 21583
imp 22380 89
all 22381
imp 22382 89
= 2078 127
imp 22384 89
all 22385
imp 22386 89
= 21584 112
imp 22388 89
all 22389
imp 22390 89
= 128 17
imp 22392 89
all 22393
imp 22394 89
imp 21681 19282
imp 22396 89
imp 22397 89
imp 3573 22398
imp 22399 89
imp 22400 89
all 22401
imp 22402 89
imp 22403 89
all 22404
imp 22405 89
imp 22406 89
all 22407
imp 22408 89
= 128 512
imp 22410 89
all 22411
imp 22412 89
= 12604 5
imp 22414 89
all 22415
imp 22416 89
= 4099 5
imp 22418 89
all 22419
imp 22420 89
imp 22417 22421
imp 22376 22422
= 4484 17
imp 22424 89
all 22425
imp 22426 89
imp 108 11933
imp 22427 22428
all 22429
spec 125 864 4778
spec 22430 112 22431
spec 22423 364 22432
mp 22387 22433 4778
= 25 512
imp 22435 89
all 22436
imp 22437 89
imp 121 22417
imp 18880 22439
= 4478 17
imp 22441 89
all 22442
imp 22443 89
imp 108 18937
imp 22444 22445
all 22446
spec 125 112 4778
spec 22447 5 22448
spec 22440 364 22449
mp 22395 22450 4778
= 8 512
imp 22452 89
all 22453
imp 22454 89
imp 108 635
imp 22395 22456
all 22457
spec 125 5 4778
spec 22458 1 22459
spec 123 364 22460
mp 108 22461 4778
imp 17378 7516
imp 22463 89
imp 22464 89
imp 21994 22465
imp 22466 89
imp 22467 89
imp 3573 22468
imp 22469 89
imp 22470 89
all 22471
imp 22472 89
imp 22473 89
all 22474
imp 22475 89
imp 22476 89
all 22477
imp 22478 89
imp 21727 19048
imp 22480 89
imp 22481 89
imp 3573 22482
imp 22483 89
imp 22484 89
all 22485
imp 22486 89
imp 22487 89
all 22488
imp 22489 89
imp 22490 89
all 22491
imp 22492 89
s 21714
+ 22494 1
= 22495 3575
imp 22496 89
all 22497
imp 22498 89
+ 3580 21714
= 112 22500
imp 22501 89
all 22502
imp 22503 89
imp 22504 89
imp 22499 22505
imp 22506 89
imp 22507 19091
imp 22508 89
imp 22509 89
imp 3573 22510
imp 22511 89
imp 22512 89
all 22513
imp 22514 89
imp 22515 89
all 22516
imp 22517 89
imp 22518 89
all 22519
imp 22520 89
imp 22521 108
imp 22493 22522
imp 10138 3884
imp 22524 89
imp 22525 89
imp 21870 22526
imp 22527 89
imp 22528 89
imp 3573 22529
imp 22530 89
imp 22531 89
all 22532
imp 22533 89
imp 22534 89
all 22535
imp 22536 89
imp 22537 89
all 22538
imp 22539 89
s 21857
+ 22541 1
= 22542 3575
imp 22543 89
all 22544
imp 22545 89
+ 3580 21857
= 112 22547
imp 22548 89
all 22549
imp 22550 89
imp 22551 89
imp 22546 22552
imp 22553 89
imp 22554 19661
imp 22555 89
imp 22556 89
imp 3573 22557
imp 22558 89
imp 22559 89
all 22560
imp 22561 89
imp 22562 89
all 22563
imp 22564 89
imp 22565 89
all 22566
imp 22567 89
imp 22568 108
imp 22540 22569
all 22570
+ 2880 1204
s 22572
+ 22573 1
= 22574 3575
imp 22575 89
all 22576
imp 22577 89
+ 3580 22572
= 112 22579
imp 22580 89
all 22581
imp 22582 89
imp 22583 89
imp 22578 22584
imp 22585 89
imp 22586 4452
imp 22587 89
imp 22588 89
imp 3573 22589
imp 22590 89
imp 22591 89
all 22592
imp 22593 89
imp 22594 89
all 22595
imp 22596 89
imp 22597 89
all 22598
imp 22599 89
s 22573
+ 22601 1
= 22602 3575
imp 22603 89
all 22604
imp 22605 89
+ 3580 22573
= 112 22607
imp 22608 89
all 22609
imp 22610 89
imp 22611 89
imp 22606 22612
imp 22613 89
imp 22614 3833
imp 22615 89
imp 22616 89
imp 3573 22617
imp 22618 89
imp 22619 89
all 22620
imp 22621 89
imp 22622 89
all 22623
imp 22624 89
imp 22625 89
all 22626
imp 22627 89
imp 22628 108
imp 22600 22629
all 22630
all 22631
spec 4471 20055 4778
spec 22632 519 22633
spec 22571 1 22634
spec 22523 364 22635
mp 22409 22636 4778
imp 19088 9943
imp 22638 89
imp 22639 89
imp 19171 22640
imp 22641 89
imp 22642 89
imp 3573 22643
imp 22644 89
imp 22645 89
all 22646
imp 22647 89
imp 22648 89
all 22649
imp 22650 89
imp 22651 89
all 22652
imp 22653 89
+ 690 4287
+ 739 4287
= 22656 1
+ 51 12550
+ 51 22658
+ 51 22659
= 1 20899
= 20899 1
+ 22659 51
+ 51 739
+ 51 22664
+ 51 22665
+ 22666 51
= 22667 1
+ 22658 51
+ 51 22669
+ 22665 51
+ 51 22671
= 22672 216
= 22671 1
+ 51 19195
+ 22664 51
+ 51 22676
= 22677 216
= 22676 1
+ 739 51
+ 51 22680
= 22681 216
+ 1 739
= 12577 22683
spec 15 690 4778
spec 22684 51 22685
refl 19198
law 22687
subst 22682 12637 12550 22686 22688
+ 22664 1
+ 51 12577
= 22690 22691
spec 12594 690 12595
spec 22692 51 22693
subst 22679 19198 22658 22689 22694
refl 22675
law 22696
subst 22678 19195 22658 22695 22697
+ 22665 1
+ 51 22690
= 22699 22700
spec 12594 12550 12595
spec 22701 51 22702
subst 22674 22675 22659 22698 22703
refl 22670
law 22705
subst 22673 22669 22659 22704 22706
+ 22666 1
+ 51 22699
= 22708 22709
spec 12594 22658 12595
spec 22710 51 22711
subst 22668 22670 22660 22707 22712
s 22659
= 1 22667
+ 22659 0
s 22716
+ 22666 0
s 22718
= 22719 193
add0 22659
law 22721
refl 22717
law 22723
subst 22720 22716 22659 22722 22724
addS 22659 0
law 22726
subst 22668 22717 22714 22725 22727
refl 22663
law 22729
subst 22715 22663 22714 22728 22730
= 20899 193
= 20559 1
+ 690 20711
+ 739 20711
= 22735 1
+ 51 19232
+ 739 19230
+ 51 22738
= 22739 216
= 22738 1
+ 739 216
= 22742 22691
+ 1154 8
+ 5 19746
= 22744 22745
all 22746
spec 34 690 4778
spec 22747 51 22748
spec 22743 51 22749
subst 22741 19198 22658 22689 22750
refl 22737
law 22752
subst 22740 19232 22658 22751 22753
spec 22743 19230 22749
subst 22736 22737 22659 22754 22755
= 20559 12577
refl 20055
law 22758
subst 22757 1204 20711 20742 22759
subst 22733 22734 22659 22756 22760
refl 20662
law 22762
subst 22732 20055 22659 22761 22763
subst 22662 22714 22663 22731 22764
subst 22662 22663 22660 22713 22765
subst 22661 20662 22660 22766 22763
+ 51 20711
+ 690 22768
+ 739 22768
= 22770 1
+ 51 22734
+ 51 22735
= 22773 216
refl 22772
law 22775
subst 22774 22734 22659 22756 22776
spec 22743 20711 22749
subst 22771 22772 22660 22777 22778
= 22656 12577
= 4287 1
+ 20711 51
= 22782 1
+ 51 20714
= 22784 216
refl 22784
law 22786
subst 22785 20714 20711 20719 22787
+ 20711 1
+ 51 20715
= 22789 22790
spec 12594 19230 12595
spec 22791 51 22792
subst 22783 22784 22768 22788 22793
s 20711
= 1 22782
+ 20711 0
s 22797
= 22798 193
add0 20711
law 22800
refl 22798
law 22802
subst 22799 22797 20711 22801 22803
addS 20711 0
law 22805
subst 22783 22798 22795 22804 22806
refl 22782
law 22808
subst 22796 22782 22795 22807 22809
= 4287 193
refl 4287
law 22812
subst 22811 1204 20711 20742 22813
subst 22781 22795 22782 22810 22814
subst 22781 22782 22768 22794 22815
refl 22655
law 22817
subst 22780 4287 22768 22816 22818
subst 22657 22769 22660 22779 22819
subst 22657 22660 20662 22767 22820
subst 22654 22655 20662 22821 4778
mp 22479 22637 22822
mp 22455 22462 22823
mp 22438 22451 22824
mp 22413 22434 22825
intro 22826
imp 19171 19048
imp 22828 89
imp 22829 89
imp 3573 22830
imp 22831 89
imp 22832 89
all 22833
imp 22834 89
imp 22835 89
all 22836
imp 22837 89
imp 22838 89
all 22839
imp 22840 89
+ 739 792
s 22842
= 22843 1
= 1 20559
subst 22845 20055 22659 22761 22759
s 22658
= 1 22671
+ 22658 0
s 22849
+ 22665 0
s 22851
= 22852 193
add0 22658
law 22854
refl 22850
law 22856
subst 22853 22849 22658 22855 22857
addS 22658 0
law 22859
subst 22674 22850 22847 22858 22860
refl 22669
law 22862
subst 22848 22669 22847 22861 22863
= 22843 193
= 22842 1
= 22842 12577
refl 4555
law 22868
subst 22867 792 19230 19252 22869
subst 22866 19232 22658 22751 22870
refl 4556
law 22872
subst 22865 4555 22658 22871 22873
subst 22844 22847 22669 22864 22874
subst 22844 22669 22659 22704 22875
subst 22844 22659 20055 22846 22876
s 22305
+ 22878 1
= 22879 3575
imp 22880 89
all 22881
imp 22882 89
+ 3580 22305
= 112 22884
imp 22885 89
all 22886
imp 22887 89
imp 22888 89
imp 22883 22889
imp 22890 89
imp 22891 19265
imp 22892 89
imp 22893 89
imp 3573 22894
imp 22895 89
imp 22896 89
all 22897
imp 22898 89
imp 22899 89
all 22900
imp 22901 89
imp 22902 89
all 22903
imp 22904 89
s 22336
+ 22906 1
= 22907 3575
imp 22908 89
all 22909
imp 22910 89
+ 3580 22336
= 112 22912
imp 22913 89
all 22914
imp 22915 89
imp 22916 89
imp 22911 22917
imp 22918 89
imp 19088 7086
imp 22920 89
imp 22921 89
imp 22919 22922
imp 22923 89
imp 22924 89
imp 3573 22925
imp 22926 89
imp 22927 89
all 22928
imp 22929 89
imp 22930 89
all 22931
imp 22932 89
imp 22933 89
all 22934
imp 22935 89
imp 22349 4140
imp 22937 89
imp 22938 89
imp 3573 22939
imp 22940 89
imp 22941 89
all 22942
imp 22943 89
imp 22944 89
all 22945
imp 22946 89
imp 22947 89
all 22948
imp 22949 89
imp 22919 19318
imp 22951 89
imp 22952 89
imp 3573 22953
imp 22954 89
imp 22955 89
all 22956
imp 22957 89
imp 22958 89
all 22959
imp 22960 89
imp 22961 89
all 22962
imp 22963 89
imp 22950 22964
imp 22936 22965
+ 2402 792
s 22967
s 22968
+ 22969 1
= 22970 3575
imp 22971 89
all 22972
imp 22973 89
+ 3580 22968
= 112 22975
imp 22976 89
all 22977
imp 22978 89
imp 22979 89
imp 22974 22980
imp 22981 89
imp 22982 19644
imp 22983 89
imp 22984 89
imp 3573 22985
imp 22986 89
imp 22987 89
all 22988
imp 22989 89
imp 22990 89
all 22991
imp 22992 89
imp 22993 89
all 22994
imp 22995 89
+ 22968 1
= 22997 3575
imp 22998 89
all 22999
imp 23000 89
+ 3580 22967
= 112 23002
imp 23003 89
all 23004
imp 23005 89
imp 23006 89
imp 23001 23007
imp 23008 89
imp 23009 3622
imp 23010 89
imp 23011 89
imp 3573 23012
imp 23013 89
imp 23014 89
all 23015
imp 23016 89
imp 23017 89
all 23018
imp 23019 89
imp 23020 89
all 23021
imp 23022 89
imp 10138 3619
imp 23024 89
imp 23025 89
imp 22982 23026
imp 23027 89
imp 23028 89
imp 3573 23029
imp 23030 89
imp 23031 89
all 23032
imp 23033 89
imp 23034 89
all 23035
imp 23036 89
imp 23037 89
all 23038
imp 23039 89
imp 23023 23040
imp 22996 23041
all 23042
+ 2880 792
s 23044
s 23045
+ 23046 1
= 23047 3575
imp 23048 89
all 23049
imp 23050 89
+ 3580 23045
= 112 23052
imp 23053 89
all 23054
imp 23055 89
imp 23056 89
imp 23051 23057
imp 23058 89
imp 23059 3961
imp 23060 89
imp 23061 89
imp 3573 23062
imp 23063 89
imp 23064 89
all 23065
imp 23066 89
imp 23067 89
all 23068
imp 23069 89
imp 23070 89
all 23071
imp 23072 89
+ 23045 1
= 23074 3575
imp 23075 89
all 23076
imp 23077 89
+ 3580 23044
= 112 23079
imp 23080 89
all 23081
imp 23082 89
imp 23083 89
imp 23078 23084
imp 23085 89
imp 23086 3622
imp 23087 89
imp 23088 89
imp 3573 23089
imp 23090 89
imp 23091 89
all 23092
imp 23093 89
imp 23094 89
all 23095
imp 23096 89
imp 23097 89
all 23098
imp 23099 89
imp 23059 4004
imp 23101 89
imp 23102 89
imp 3573 23103
imp 23104 89
imp 23105 89
all 23106
imp 23107 89
imp 23108 89
all 23109
imp 23110 89
imp 23111 89
all 23112
imp 23113 89
imp 23100 23114
imp 23073 23115
all 23116
all 23117
spec 4023 4555 4778
spec 23118 519 23119
spec 23043 17 23120
spec 22966 1 23121
imp 19171 22922
imp 23123 89
imp 23124 89
imp 3573 23125
imp 23126 89
imp 23127 89
all 23128
imp 23129 89
imp 23130 89
all 23131
imp 23132 89
imp 23133 89
all 23134
imp 23135 89
= 1 22843
subst 23137 4556 22659 22876 22873
subst 22733 22659 4556 23138 22761
subst 23136 20055 4556 23139 4778
mp 22905 23122 23140
mp 22332 23141 4778
subst 22841 4556 20055 22877 23142
mp 22409 22827 23143
intro 23144
= 12577 22842
imp 23146 89
all 23147
imp 23148 89
+ 1154 792
= 19746 23150
imp 23151 89
all 23152
imp 23153 89
imp 17825 4512
imp 23155 89
imp 23156 89
imp 3573 23157
imp 23158 89
imp 23159 89
all 23160
imp 23161 89
imp 23162 89
all 23163
imp 23164 89
imp 23165 89
all 23166
imp 23167 89
imp 22950 121
imp 23168 23169
imp 23154 23170
+ 1216 792
= 19787 23172
imp 23173 89
all 23174
imp 23175 89
imp 19361 4183
imp 23177 89
imp 23178 89
imp 3573 23179
imp 23180 89
imp 23181 89
all 23182
imp 23183 89
imp 23184 89
all 23185
imp 23186 89
imp 23187 89
all 23188
imp 23189 89
imp 23009 4200
imp 23191 89
imp 23192 89
imp 3573 23193
imp 23194 89
imp 23195 89
all 23196
imp 23197 89
imp 23198 89
all 23199
imp 23200 89
imp 23201 89
all 23202
imp 23203 89
imp 23204 108
imp 23190 23205
imp 23176 23206
all 23207
= 19823 112
imp 23209 89
all 23210
imp 23211 89
imp 10825 20639
imp 23213 89
imp 23214 89
imp 3573 23215
imp 23216 89
imp 23217 89
all 23218
imp 23219 89
imp 23220 89
all 23221
imp 23222 89
imp 23223 89
all 23224
imp 23225 89
imp 3588 16862
imp 23227 89
imp 23228 89
imp 3573 23229
imp 23230 89
imp 23231 89
all 23232
imp 23233 89
imp 23234 89
all 23235
imp 23236 89
imp 23237 89
all 23238
imp 23239 89
imp 23240 108
imp 23226 23241
imp 23212 23242
all 23243
all 23244
imp 3859 17297
imp 23246 89
imp 23247 89
imp 3573 23248
imp 23249 89
imp 23250 89
all 23251
imp 23252 89
imp 23253 89
all 23254
imp 23255 89
imp 23256 89
all 23257
imp 23258 89
imp 3588 17256
imp 23260 89
imp 23261 89
imp 3573 23262
imp 23263 89
imp 23264 89
all 23265
imp 23266 89
imp 23267 89
all 23268
imp 23269 89
imp 23270 89
all 23271
imp 23272 89
imp 23273 108
imp 23259 23274
imp 132 23275
all 23276
all 23277
all 23278
spec 4448 17 4778
spec 23279 690 23280
spec 23245 4555 23281
spec 23208 5 23282
spec 23171 1 23283
= 4555 4555
spec 23147 792 4778
mp 23285 23286 22869
intro 23287
mp 23149 23284 23288
mp 18680 23289 4778
mp 22332 23290 4778
mp 108 23145 23291
intro 23292
= 22379 3590
imp 23294 89
all 23295
imp 23296 89
+ 3595 22377
= 112 23298
imp 23299 89
all 23300
imp 23301 89
imp 23302 89
imp 23297 23303
imp 23304 89
imp 23305 7086
imp 23306 89
imp 23307 89
imp 17782 23308
imp 23309 89
imp 23310 89
imp 3573 23311
imp 23312 89
imp 23313 89
all 23314
imp 23315 89
imp 23316 89
all 23317
imp 23318 89
imp 23319 89
all 23320
imp 23321 89
= 21593 127
imp 23323 89
all 23324
imp 23325 89
* 4483 4483
s 23327
+ 23328 1
= 23329 3590
imp 23330 89
all 23331
imp 23332 89
+ 3595 23327
= 112 23334
imp 23335 89
all 23336
imp 23337 89
imp 23338 89
imp 23333 23339
imp 23340 89
imp 23341 7472
imp 23342 89
imp 23343 89
imp 17825 23344
imp 23345 89
imp 23346 89
imp 3573 23347
imp 23348 89
imp 23349 89
all 23350
imp 23351 89
imp 23352 89
all 23353
imp 23354 89
imp 23355 89
all 23356
imp 23357 89
imp 19471 22417
imp 23358 23359
imp 23326 23360
= 21605 364
imp 23362 89
all 23363
imp 23364 89
* 4527 4527
s 23366
+ 23367 1
= 23368 3590
imp 23369 89
all 23370
imp 23371 89
+ 3595 23366
= 112 23373
imp 23374 89
all 23375
imp 23376 89
imp 23377 89
imp 23372 23378
imp 23379 89
imp 23380 3884
imp 23381 89
imp 23382 89
imp 19361 23383
imp 23384 89
imp 23385 89
imp 3573 23386
imp 23387 89
imp 23388 89
all 23389
imp 23390 89
imp 23391 89
all 23392
imp 23393 89
imp 23394 89
all 23395
imp 23396 89
imp 19507 108
imp 23397 23398
imp 23365 23399
all 23400
+ 22377 1
= 23402 112
imp 23403 89
all 23404
imp 23405 89
* 7589 7589
s 23407
+ 23408 1
= 23409 3590
imp 23410 89
all 23411
imp 23412 89
+ 3595 23407
= 112 23414
imp 23415 89
all 23416
imp 23417 89
imp 23418 89
imp 23413 23419
imp 23420 89
imp 23421 3884
imp 23422 89
imp 23423 89
imp 10825 23424
imp 23425 89
imp 23426 89
imp 3573 23427
imp 23428 89
imp 23429 89
all 23430
imp 23431 89
imp 23432 89
all 23433
imp 23434 89
imp 23435 89
all 23436
imp 23437 89
imp 10825 3833
imp 23439 89
imp 23440 89
imp 3573 23441
imp 23442 89
imp 23443 89
all 23444
imp 23445 89
imp 23446 89
all 23447
imp 23448 89
imp 23449 89
all 23450
imp 23451 89
imp 23452 108
imp 23438 23453
imp 23406 23454
all 23455
all 23456
imp 19876 4377
imp 23458 89
imp 23459 89
imp 3573 23460
imp 23461 89
imp 23462 89
all 23463
imp 23464 89
imp 23465 89
all 23466
imp 23467 89
imp 23468 89
all 23469
imp 23470 89
imp 19876 3833
imp 23472 89
imp 23473 89
imp 3573 23474
imp 23475 89
imp 23476 89
all 23477
imp 23478 89
imp 23479 89
all 23480
imp 23481 89
imp 23482 89
all 23483
imp 23484 89
imp 23485 108
imp 23471 23486
imp 132 23487
all 23488
all 23489
all 23490
spec 4412 690 4778
spec 23491 21542 23492
spec 23457 17 23493
spec 23401 112 23494
spec 23361 5 23495
mp 22391 23496 4778
mp 23322 23497 4778
mp 18680 23498 4778
mp 22395 23293 23499
intro 23500
imp 21681 19265
imp 23502 89
imp 23503 89
imp 3573 23504
imp 23505 89
imp 23506 89
all 23507
imp 23508 89
imp 23509 89
all 23510
imp 23511 89
imp 23512 89
all 23513
imp 23514 89
imp 17782 19174
imp 23516 89
imp 23517 89
imp 3573 23518
imp 23519 89
imp 23520 89
all 23521
imp 23522 89
imp 23523 89
all 23524
imp 23525 89
imp 23526 89
all 23527
imp 23528 89
imp 19088 7516
imp 23530 89
imp 23531 89
imp 17825 23532
imp 23533 89
imp 23534 89
imp 3573 23535
imp 23536 89
imp 23537 89
all 23538
imp 23539 89
imp 23540 89
all 23541
imp 23542 89
imp 23543 89
all 23544
imp 23545 89
imp 21727 19091
imp 23547 89
imp 23548 89
imp 3573 23549
imp 23550 89
imp 23551 89
all 23552
imp 23553 89
imp 23554 89
all 23555
imp 23556 89
imp 23557 89
all 23558
imp 23559 89
imp 23560 21601
imp 23546 23561
imp 19361 19644
imp 23563 89
imp 23564 89
imp 3573 23565
imp 23566 89
imp 23567 89
all 23568
imp 23569 89
imp 23570 89
all 23571
imp 23572 89
imp 23573 89
all 23574
imp 23575 89
imp 21870 19661
imp 23577 89
imp 23578 89
imp 3573 23579
imp 23580 89
imp 23581 89
all 23582
imp 23583 89
imp 23584 89
all 23585
imp 23586 89
imp 23587 89
all 23588
imp 23589 89
imp 23590 4677
imp 23576 23591
all 23592
imp 22586 3833
imp 23594 89
imp 23595 89
imp 3573 23596
imp 23597 89
imp 23598 89
all 23599
imp 23600 89
imp 23601 89
all 23602
imp 23603 89
imp 23604 89
all 23605
imp 23606 89
imp 23607 4677
imp 19526 23608
all 23609
all 23610
spec 4682 690 4778
spec 23611 519 23612
spec 23593 127 23613
spec 23562 17 23614
mp 23529 23615 4778
mp 23515 23616 4778
mp 22391 23501 23617
intro 23618
imp 23421 9943
imp 23620 89
imp 23621 89
imp 17782 23622
imp 23623 89
imp 23624 89
imp 3573 23625
imp 23626 89
imp 23627 89
all 23628
imp 23629 89
imp 23630 89
all 23631
imp 23632 89
imp 23633 89
all 23634
imp 23635 89
= 23329 4684
imp 23637 89
all 23638
imp 23639 89
* 7786 7786
s 23641
+ 23642 1
= 23643 3590
imp 23644 89
all 23645
imp 23646 89
+ 3595 23641
= 112 23648
imp 23649 89
all 23650
imp 23651 89
imp 23652 89
imp 23647 23653
imp 23654 89
imp 23655 10152
imp 23656 89
imp 23657 89
imp 17825 23658
imp 23659 89
imp 23660 89
imp 3573 23661
imp 23662 89
imp 23663 89
all 23664
imp 23665 89
imp 23666 89
all 23667
imp 23668 89
imp 23669 89
all 23670
imp 23671 89
imp 23341 3619
imp 23673 89
imp 23674 89
imp 17825 23675
imp 23676 89
imp 23677 89
imp 3573 23678
imp 23679 89
imp 23680 89
all 23681
imp 23682 89
imp 23683 89
all 23684
imp 23685 89
imp 23686 89
all 23687
imp 23688 89
imp 23689 22421
imp 23672 23690
imp 23640 23691
= 23368 21604
imp 23693 89
all 23694
imp 23695 89
* 7923 7923
s 23697
+ 23698 1
= 23699 3590
imp 23700 89
all 23701
imp 23702 89
+ 3595 23697
= 112 23704
imp 23705 89
all 23706
imp 23707 89
imp 23708 89
imp 23703 23709
imp 23710 89
imp 23711 3884
imp 23712 89
imp 23713 89
imp 19361 23714
imp 23715 89
imp 23716 89
imp 3573 23717
imp 23718 89
imp 23719 89
all 23720
imp 23721 89
imp 23722 89
all 23723
imp 23724 89
imp 23725 89
all 23726
imp 23727 89
imp 23380 3619
imp 23729 89
imp 23730 89
imp 19361 23731
imp 23732 89
imp 23733 89
imp 3573 23734
imp 23735 89
imp 23736 89
all 23737
imp 23738 89
imp 23739 89
all 23740
imp 23741 89
imp 23742 89
all 23743
imp 23744 89
imp 23745 186
imp 23728 23746
imp 23696 23747
all 23748
= 665 22377
imp 23750 89
all 23751
imp 23752 89
imp 23421 3619
imp 23754 89
imp 23755 89
imp 10825 23756
imp 23757 89
imp 23758 89
imp 3573 23759
imp 23760 89
imp 23761 89
all 23762
imp 23763 89
imp 23764 89
all 23765
imp 23766 89
imp 23767 89
all 23768
imp 23769 89
imp 23770 186
imp 19526 23771
imp 23753 23772
all 23773
all 23774
imp 19876 3961
imp 23776 89
imp 23777 89
imp 3573 23778
imp 23779 89
imp 23780 89
all 23781
imp 23782 89
imp 23783 89
all 23784
imp 23785 89
imp 23786 89
all 23787
imp 23788 89
imp 19876 4140
imp 23790 89
imp 23791 89
imp 3573 23792
imp 23793 89
imp 23794 89
all 23795
imp 23796 89
imp 23797 89
all 23798
imp 23799 89
imp 23800 89
all 23801
imp 23802 89
imp 23803 186
imp 23789 23804
imp 4098 23805
all 23806
all 23807
all 23808
spec 4161 690 4778
spec 23809 21542 23810
spec 23775 21604 23811
spec 23749 512 23812
spec 23692 112 23813
mp 22383 23814 4778
mp 23636 23815 4778
mp 23322 23816 4778
mp 22387 23619 23817
intro 23818
= 4099 563
imp 23820 89
all 23821
imp 23822 89
= 216 3314
imp 23824 89
all 23825
imp 23826 89
= 7061 563
imp 23828 89
all 23829
imp 23830 89
= 7262 864
imp 23832 89
all 23833
imp 23834 89
= 216 4483
imp 23836 89
all 23837
imp 23838 89
* 864 5
= 23329 23840
imp 23841 89
all 23842
imp 23843 89
imp 11933 23844
imp 23839 23845
imp 23835 23846
= 7491 1091
imp 23848 89
all 23849
imp 23850 89
* 4527 17
s 23852
+ 23853 1
* 1091 5
= 23854 23855
imp 23856 89
all 23857
imp 23858 89
imp 108 23859
imp 279 23860
imp 23851 23861
all 23862
= 7591 112
imp 23864 89
all 23865
imp 23866 89
* 7589 17
s 23868
+ 23869 1
= 23870 148
imp 23871 89
all 23872
imp 23873 89
imp 108 23874
imp 279 23875
imp 23867 23876
all 23877
all 23878
spec 1146 1091 4778
spec 23879 561 23880
spec 23863 1091 23881
spec 23847 561 23882
= 7262 5
imp 23884 89
all 23885
imp 23886 89
subst 15822 561 12548 12628 16290
subst 12611 12548 561 23888 12608
= 7 22049
imp 23890 89
all 23891
imp 23892 89
= 1 3314
refl 1091
law 23895
subst 23894 1091 12547 12656 23896
subst 12639 12547 1091 23897 12636
= 216 51
imp 23899 89
all 23900
imp 23901 89
= 4484 512
imp 23903 89
all 23904
imp 23905 89
s 22680
+ 23907 1
+ 512 5
= 23908 23909
imp 23910 89
all 23911
imp 23912 89
imp 283 23913
imp 23906 23914
= 4528 519
imp 23916 89
all 23917
imp 23918 89
+ 1154 17
s 23920
+ 23921 1
+ 519 5
= 23922 23923
imp 23924 89
all 23925
imp 23926 89
imp 108 23927
imp 23919 23928
all 23929
= 10139 112
imp 23931 89
all 23932
imp 23933 89
+ 1216 17
s 23935
+ 23936 1
= 23937 135
imp 23938 89
all 23939
imp 23940 89
imp 108 23941
imp 23934 23942
all 23943
all 23944
spec 731 519 4778
spec 23945 127 23946
spec 23930 51 23947
spec 23915 51 23948
mp 22376 23949 4778
spec 92 51 4778
mp 23902 23950 23951
subst 23893 12635 1091 23898 23952
subst 23887 12603 561 23889 23953
mp 23831 23883 23954
spec 220 519 4778
mp 23827 23955 23956
= 4099 7060
imp 23958 89
all 23959
imp 23960 89
= 4484 7261
imp 23962 89
all 23963
imp 23964 89
imp 23887 11933
imp 23965 23966
spec 11946 3805 11947
spec 23967 561 23968
spec 102 1091 4778
mp 23961 23969 23970
mp 23831 23971 23954
mp 23823 23957 23972
mp 22383 23819 23973
intro 23974
+ 739 690
s 23976
+ 23977 1
= 23978 364
imp 23979 89
all 23980
imp 23981 89
= 4099 23977
imp 23983 89
all 23984
imp 23985 89
+ 1154 739
s 23987
= 4484 23988
imp 23989 89
all 23990
imp 23991 89
+ 23988 1
= 23993 5
imp 23994 89
all 23995
imp 23996 89
imp 23997 11933
imp 23992 23998
+ 690 519
s 24000
spec 11946 24001 11947
spec 23999 127 24002
= 12565 23976
imp 24004 89
all 24005
imp 24006 89
= 12577 5
imp 24008 89
all 24009
imp 24010 89
= 4484 6
imp 24012 89
all 24013
imp 24014 89
imp 24011 24015
spec 175 519 4778
spec 24016 24000 24017
+ 519 690
= 24019 24000
spec 24005 690 4778
= 1 23976
spec 22684 519 22685
refl 24000
law 24024
subst 24022 24000 24019 24023 24025
mp 24020 24021 24026
intro 24027
mp 24007 24018 24028
mp 23986 24003 24029
imp 17825 19091
imp 24031 89
imp 24032 89
imp 3573 24033
imp 24034 89
imp 24035 89
all 24036
imp 24037 89
imp 24038 89
all 24039
imp 24040 89
imp 24041 89
all 24042
imp 24043 89
imp 24044 23997
= 23937 5
imp 24046 89
all 24047
imp 24048 89
imp 19375 24049
all 24050
spec 4073 690 4778
spec 24051 519 24052
spec 24045 127 24053
mp 23529 24054 4778
mp 23982 24030 24055
mp 22376 23975 24056
mp 22372 4778 24057
intro 24058
gen 24059
mp 22334 22368 24060
intro 24061
dne 24062
mp 22303 4778 24063
intro 24064
gen 24065
mp 18853 18872 24066
intro 24067
dne 24068
mp 18876 4778 24069
intro 24070
gen 24071
mp 22298 22299 24072
intro 24073
dne 24074
mp 720 4778 24075
intro 24076
gen 24077
mp 22280 22282 24078
intro 24079
dne 24080
mp 787 4778 24081
intro 24082
gen 24083
mp 22242 22247 24084
intro 24085
dne 24086
intro 24087
intro 24088
gen 24089
gen 24090
gen 24091
gen 24092
mp 4750 22240 24093
intro 24094
mp 4753 19983 24095
intro 24096
mp 4756 18809 24097
intro 24098
intro 24099
mp 4750 24100 24093
intro 24101
mp 4683 24102 22239
intro 24103
= 169 20788
imp 24105 89
all 24106
imp 24107 89
imp 24108 4335
all 24109
all 24110
s 21422
* 24112 5
s 24113
= 665 24114
imp 24115 89
all 24116
imp 24117 89
* 1 24114
+ 24119 112
= 17 24120
imp 24121 89
all 24122
imp 24123 89
imp 24124 89
imp 24118 24125
imp 24126 89
imp 24127 89
imp 24111 24128
imp 24129 89
imp 24130 89
imp 808 24131
imp 24132 89
imp 24133 89
all 24134
imp 24135 89
imp 24136 89
all 24137
imp 24138 89
+ 168 792
* 24140 24140
+ 24141 1204
+ 24142 1
= 24143 5
imp 24144 89
all 24145
imp 24146 89
imp 24139 24147
all 24148
imp 4642 24149
all 24150
= 169 20020
imp 24152 89
all 24153
imp 24154 89
imp 24155 4335
all 24156
all 24157
* 20021 5
s 24159
= 665 24160
imp 24161 89
all 24162
imp 24163 89
* 1 24160
+ 24165 112
= 17 24166
imp 24167 89
all 24168
imp 24169 89
imp 24170 89
imp 24164 24171
imp 24172 89
imp 24173 89
imp 24158 24174
imp 24175 89
imp 24176 89
imp 808 24177
imp 24178 89
imp 24179 89
all 24180
imp 24181 89
imp 24182 89
all 24183
imp 24184 89
+ 0 792
* 24186 24186
+ 24187 1204
+ 24188 1
= 24189 5
imp 24190 89
all 24191
imp 24192 89
imp 24185 24193
all 24194
ind 4642
s 4287
s 24197
s 24198
s 24199
= 169 1204
imp 24201 89
all 24202
imp 24203 89
imp 24204 4335
all 24205
all 24206
s 24200
+ 24208 1
* 4287 5
s 24210
= 24209 24211
imp 24212 89
all 24213
imp 24214 89
* 1 24211
+ 24216 24200
= 17 24217
imp 24218 89
all 24219
imp 24220 89
imp 24221 89
imp 24215 24222
imp 24223 89
imp 24224 89
imp 24207 24225
imp 24226 89
imp 24227 89
imp 808 24228
imp 24229 89
imp 24230 89
all 24231
imp 24232 89
imp 24233 89
all 24234
imp 24235 89
= 665 24211
imp 24237 89
all 24238
imp 24239 89
+ 24216 112
= 17 24241
imp 24242 89
all 24243
imp 24244 89
imp 24245 89
imp 24240 24246
imp 24247 89
imp 24248 89
imp 24207 24249
imp 24250 89
imp 24251 89
imp 808 24252
imp 24253 89
imp 24254 89
all 24255
imp 24256 89
imp 24257 89
all 24258
imp 24259 89
= 562 24211
imp 24261 89
all 24262
imp 24263 89
+ 24216 127
= 17 24265
imp 24266 89
all 24267
imp 24268 89
imp 24269 89
imp 24264 24270
imp 24271 89
imp 24272 89
imp 24207 24273
imp 24274 89
imp 24275 89
imp 808 24276
imp 24277 89
imp 24278 89
all 24279
imp 24280 89
imp 24281 89
all 24282
imp 24283 89
imp 24260 104
imp 24284 24285
all 24286
imp 919 4335
all 24288
all 24289
imp 24290 990
imp 24291 89
imp 24292 89
imp 808 24293
imp 24294 89
imp 24295 89
all 24296
imp 24297 89
imp 24298 89
all 24299
imp 24300 89
imp 24290 954
imp 24302 89
imp 24303 89
imp 808 24304
imp 24305 89
imp 24306 89
all 24307
imp 24308 89
imp 24309 89
all 24310
imp 24311 89
imp 24312 104
imp 24301 24313
all 24314
all 24315
spec 1006 792 4778
spec 24316 1204 24317
spec 24287 1 24318
spec 24286 24200 24319
imp 511 4335
all 24321
all 24322
* 222 5
s 24324
= 562 24325
imp 24326 89
all 24327
imp 24328 89
* 1 24325
+ 24330 127
= 17 24331
imp 24332 89
all 24333
imp 24334 89
imp 24335 89
imp 24329 24336
imp 24337 89
imp 24338 89
imp 24323 24339
imp 24340 89
imp 24341 89
imp 808 24342
imp 24343 89
imp 24344 89
all 24345
imp 24346 89
imp 24347 89
all 24348
imp 24349 89
subst 24350 20020 1204 20751 4778
mp 24260 24320 24351
* 4287 792
= 24353 1
+ 51 22768
+ 51 24355
+ 51 24356
+ 51 24357
= 1 24200
= 24200 1
+ 24357 51
= 24361 1
+ 24356 51
+ 51 24363
= 24364 216
= 24363 1
+ 24355 51
+ 51 24367
= 24368 216
= 24367 1
+ 22768 51
+ 51 24371
= 24372 216
= 24371 1
+ 51 22782
= 24375 216
refl 24375
law 24377
subst 24376 22782 22768 22794 24378
+ 22768 1
+ 51 22789
= 24380 24381
spec 12594 20711 12595
spec 24382 51 24383
subst 24374 24375 24355 24379 24384
refl 24372
law 24386
subst 24373 24371 24355 24385 24387
+ 24355 1
+ 51 24380
= 24389 24390
spec 12594 22768 12595
spec 24391 51 24392
subst 24370 24372 24356 24388 24393
refl 24368
law 24395
subst 24369 24367 24356 24394 24396
+ 24356 1
+ 51 24389
= 24398 24399
spec 12594 24355 12595
spec 24400 51 24401
subst 24366 24368 24357 24397 24402
refl 24364
law 24404
subst 24365 24363 24357 24403 24405
+ 24357 1
+ 51 24398
= 24407 24408
spec 12594 24356 12595
spec 24409 51 24410
subst 24362 24364 24358 24406 24411
s 24357
= 1 24361
+ 24357 0
s 24415
= 24416 193
add0 24357
law 24418
refl 24416
law 24420
subst 24417 24415 24357 24419 24421
addS 24357 0
law 24423
subst 24362 24416 24413 24422 24424
refl 24361
law 24426
subst 24414 24361 24413 24425 24427
= 24200 193
= 24199 1
s 24356
= 1 24363
+ 24356 0
s 24433
= 24434 193
add0 24356
law 24436
refl 24434
law 24438
subst 24435 24433 24356 24437 24439
addS 24356 0
law 24441
subst 24366 24434 24431 24440 24442
refl 24363
law 24444
subst 24432 24363 24431 24443 24445
= 24199 193
= 24198 1
s 24355
= 1 24367
+ 24355 0
s 24451
= 24452 193
add0 24355
law 24454
refl 24452
law 24456
subst 24453 24451 24355 24455 24457
addS 24355 0
law 24459
subst 24370 24452 24449 24458 24460
refl 24367
law 24462
subst 24450 24367 24449 24461 24463
= 24198 193
= 24197 1
s 22768
= 1 24371
+ 22768 0
s 24469
= 24470 193
add0 22768
law 24472
refl 24470
law 24474
subst 24471 24469 22768 24473 24475
addS 22768 0
law 24477
subst 24374 24470 24467 24476 24478
refl 24371
law 24480
subst 24468 24371 24467 24479 24481
= 24197 193
refl 24197
law 24484
subst 24483 4287 22768 22816 24485
subst 24466 24467 24371 24482 24486
subst 24466 24371 24355 24385 24487
refl 24198
law 24489
subst 24465 24197 24355 24488 24490
subst 24448 24449 24367 24464 24491
subst 24448 24367 24356 24394 24492
refl 24199
law 24494
subst 24447 24198 24356 24493 24495
subst 24430 24431 24363 24446 24496
subst 24430 24363 24357 24403 24497
refl 24200
law 24499
subst 24429 24199 24357 24498 24500
subst 24360 24413 24361 24428 24501
subst 24360 24361 24358 24412 24502
subst 24359 24200 24358 24503 24500
* 22768 19230
= 24505 1
+ 19230 24356
spec 20717 24356 20718
* 51 19230
* 20711 19230
+ 24509 24510
= 24511 1
+ 19230 24510
= 24513 20715
= 24510 1
+ 19230 22768
spec 20717 22768 20718
* 19230 19230
+ 24509 24518
= 24519 1
+ 19230 24518
= 24521 20715
= 24518 1
+ 19230 19230
spec 20717 19230 20718
+ 24509 24509
= 24526 1
+ 19230 24509
= 24528 20715
= 24509 1
+ 20330 20330
= 24531 1
+ 51 20330
= 24533 216
refl 24533
law 24535
subst 24534 20330 51 20354 24536
+ 1 20330
= 24531 24538
refl 24531
law 24540
subst 24539 20330 51 20354 24541
subst 24532 24533 19230 24537 24542
spec 20361 51 20367
subst 24530 24531 19230 24543 24544
refl 24528
law 24546
subst 24529 24509 19230 24545 24547
+ 1 24509
= 24526 24549
refl 24526
law 24551
subst 24550 24509 19230 24545 24552
subst 24527 24528 24524 24548 24553
* 19230 1
+ 55 55
= 24555 24556
spec 20391 51 20392
spec 24557 19230 24558
subst 24523 24526 24524 24554 24559
subst 24523 24524 22768 24525 24560
refl 24521
law 24562
subst 24522 24518 22768 24561 24563
+ 1 24518
= 24519 24565
refl 24519
law 24567
subst 24566 24509 19230 24545 24568
subst 24520 24521 24516 24564 24569
* 20711 1
+ 55 24555
= 24571 24572
spec 20391 19230 20392
spec 24573 19230 24574
subst 24515 24519 24516 24570 24575
subst 24515 24516 24356 24517 24576
refl 24513
law 24578
subst 24514 24510 24356 24577 24579
+ 1 24510
= 24511 24581
refl 24511
law 24583
subst 24582 24509 19230 24545 24584
subst 24512 24513 24507 24580 24585
* 22768 1
+ 55 24571
= 24587 24588
spec 20391 20711 20392
spec 24589 19230 24590
subst 24506 24511 24507 24586 24591
subst 24506 24507 24358 24508 24592
* 22768 792
= 24594 24587
refl 24594
law 24596
subst 24595 792 19230 19252 24597
* 1 792
= 24353 24599
refl 24353
law 24601
subst 24600 4287 22768 22816 24602
subst 24354 24594 24505 24598 24603
subst 24354 24505 24358 24593 24604
subst 24354 24358 24200 24504 24605
= 169 792
imp 24607 89
all 24608
imp 24609 89
imp 24610 4335
all 24611
all 24612
+ 24197 1
= 24614 1751
imp 24615 89
all 24616
imp 24617 89
* 1 1751
+ 24619 4287
= 17 24620
imp 24621 89
all 24622
imp 24623 89
imp 24624 89
imp 24618 24625
imp 24626 89
imp 24627 89
imp 24613 24628
imp 24629 89
imp 24630 89
imp 808 24631
imp 24632 89
imp 24633 89
all 24634
imp 24635 89
imp 24636 89
all 24637
imp 24638 89
= 665 1751
imp 24640 89
all 24641
imp 24642 89
+ 24619 112
= 17 24644
imp 24645 89
all 24646
imp 24647 89
imp 24648 89
imp 24643 24649
imp 24650 89
imp 24651 89
imp 24613 24652
imp 24653 89
imp 24654 89
imp 808 24655
imp 24656 89
imp 24657 89
all 24658
imp 24659 89
imp 24660 89
all 24661
imp 24662 89
* 112 792
s 24664
+ 24665 1
= 24666 24211
imp 24667 89
all 24668
imp 24669 89
+ 24216 24664
= 17 24671
imp 24672 89
all 24673
imp 24674 89
imp 24675 89
imp 24670 24676
imp 24677 89
imp 24678 89
imp 24207 24679
imp 24680 89
imp 24681 89
imp 808 24682
imp 24683 89
imp 24684 89
all 24685
imp 24686 89
imp 24687 89
all 24688
imp 24689 89
imp 24663 24690
imp 868 4335
all 24692
all 24693
= 24666 890
imp 24695 89
all 24696
imp 24697 89
+ 895 24664
= 17 24699
imp 24700 89
all 24701
imp 24702 89
imp 24703 89
imp 24698 24704
imp 24705 89
imp 24706 89
imp 24694 24707
imp 24708 89
imp 24709 89
imp 808 24710
imp 24711 89
imp 24712 89
all 24713
imp 24714 89
imp 24715 89
all 24716
imp 24717 89
imp 20106 24718
all 24719
spec 1052 792 4778
spec 24720 792 24721
spec 24691 4287 24722
* 792 792
= 24724 1
= 1 4287
subst 24726 4287 22768 22816 22813
* 19230 792
= 24728 24555
refl 24728
law 24730
subst 24729 792 19230 19252 24731
= 24724 24599
refl 24724
law 24734
subst 24733 792 19230 19252 24735
subst 24725 24728 24518 24732 24736
subst 24725 24518 22768 24561 24737
subst 24725 22768 4287 24727 24738
= 169 51
imp 24740 89
all 24741
imp 24742 89
imp 24743 4335
all 24744
all 24745
s 4281
= 4254 24747
imp 24748 89
all 24749
imp 24750 89
* 1 24747
+ 24752 792
= 17 24753
imp 24754 89
all 24755
imp 24756 89
imp 24757 89
imp 24751 24758
imp 24759 89
imp 24760 89
imp 24746 24761
imp 24762 89
imp 24763 89
imp 808 24764
imp 24765 89
imp 24766 89
all 24767
imp 24768 89
imp 24769 89
all 24770
imp 24771 89
= 665 24747
imp 24773 89
all 24774
imp 24775 89
+ 24752 112
= 17 24777
imp 24778 89
all 24779
imp 24780 89
imp 24781 89
imp 24776 24782
imp 24783 89
imp 24784 89
imp 24746 24785
imp 24786 89
imp 24787 89
imp 808 24788
imp 24789 89
imp 24790 89
all 24791
imp 24792 89
imp 24793 89
all 24794
imp 24795 89
= 24666 1751
imp 24797 89
all 24798
imp 24799 89
+ 24619 24664
= 17 24801
imp 24802 89
all 24803
imp 24804 89
imp 24805 89
imp 24800 24806
imp 24807 89
imp 24808 89
imp 24613 24809
imp 24810 89
imp 24811 89
imp 808 24812
imp 24813 89
imp 24814 89
all 24815
imp 24816 89
imp 24817 89
all 24818
imp 24819 89
imp 24796 24820
spec 24720 51 24721
spec 24821 792 24822
* 51 792
= 24824 1
= 1 792
refl 792
law 24827
subst 24826 792 19230 19252 24828
= 24824 55
refl 24824
law 24831
subst 24830 792 19230 19252 24832
subst 24825 24509 19230 24545 24833
subst 24825 19230 792 24829 24834
imp 812 4335
all 24836
all 24837
imp 24838 1073
imp 24839 89
imp 24840 89
imp 808 24841
imp 24842 89
imp 24843 89
all 24844
imp 24845 89
imp 24846 89
all 24847
imp 24848 89
imp 24838 848
imp 24850 89
imp 24851 89
imp 808 24852
imp 24853 89
imp 24854 89
all 24855
imp 24856 89
imp 24857 89
all 24858
imp 24859 89
= 24666 24747
imp 24861 89
all 24862
imp 24863 89
+ 24752 24664
= 17 24865
imp 24866 89
all 24867
imp 24868 89
imp 24869 89
imp 24864 24870
imp 24871 89
imp 24872 89
imp 24746 24873
imp 24874 89
imp 24875 89
imp 808 24876
imp 24877 89
imp 24878 89
all 24879
imp 24880 89
imp 24881 89
all 24882
imp 24883 89
imp 24860 24884
spec 24720 0 24721
spec 24885 51 24886
spec 1084 792 4778
mp 24849 24887 24888
subst 24796 24824 792 24835 24889
mp 24772 24823 24890
subst 24663 24724 4287 24739 24891
mp 24639 24723 24892
subst 24260 24353 24200 24606 24893
mp 24236 24352 24894
subst 18248 1 24200 24895 18268
+ 24188 51
= 24897 24200
= 24189 24200
imp 24899 89
spec 24900 51 4778
= 24897 1
+ 1 51
= 24897 24903
= 24188 1
+ 22768 20711
= 24906 1
+ 20711 20711
+ 51 24908
= 24909 216
= 24908 1
+ 19230 20711
+ 51 24912
= 24913 216
spec 20717 20711 20718
refl 24913
law 24916
subst 24914 24912 24355 24915 24917
spec 22791 20711 22792
subst 24911 24913 24356 24918 24919
refl 24909
law 24921
subst 24910 24908 24356 24920 24922
spec 24382 20711 24383
subst 24907 24909 24357 24923 24924
+ 22768 1204
= 24926 24380
refl 24926
law 24928
subst 24927 1204 20711 20742 24929
= 24188 21140
= 24187 1
* 19230 24186
= 24933 24555
= 24186 1
+ 0 19230
spec 3 19230 4778
= 24186 2
refl 24186
law 24939
subst 24938 792 19230 19252 24940
subst 24935 24936 19230 24937 24941
refl 24933
law 24943
subst 24934 24186 19230 24942 24944
* 1 24186
= 24187 24946
refl 24187
law 24948
subst 24947 24186 19230 24942 24949
subst 24932 24933 24518 24945 24950
subst 24932 24518 22768 24561 24951
refl 24188
law 24953
subst 24931 24187 22768 24952 24954
subst 24905 24926 24906 24930 24955
subst 24905 24906 24357 24925 24956
refl 24897
law 24958
subst 24904 24188 24357 24957 24959
subst 24902 24361 24358 24412 24960
subst 24902 24358 24200 24504 24961
mp 24898 24901 24962
intro 24963
subst 24193 24200 1 24896 24964
intro 24965
gen 24966
mp 24195 24196 24967
imp 4367 89
all 24969
spec 20109 4368 20111
+ 222 792
* 24972 24972
+ 24973 1204
+ 24974 1
= 24975 17
imp 24976 89
all 24977
imp 24978 89
+ 561 792
* 24980 24980
+ 24981 1204
+ 24982 1
= 24983 5
imp 24984 89
all 24985
imp 24986 89
= 169 4644
imp 24988 89
all 24989
imp 24990 89
imp 24991 4335
all 24992
all 24993
s 4340
* 24995 5
s 24996
= 562 24997
imp 24998 89
all 24999
imp 25000 89
* 1 24997
+ 25002 127
= 17 25003
imp 25004 89
all 25005
imp 25006 89
imp 25007 89
imp 25001 25008
imp 25009 89
imp 25010 89
imp 24994 25011
imp 25012 89
imp 25013 89
imp 808 25014
imp 25015 89
imp 25016 89
all 25017
imp 25018 89
imp 25019 89
all 25020
imp 25021 89
= 562 20065
imp 25023 89
all 25024
imp 25025 89
+ 20070 127
= 17 25027
imp 25028 89
all 25029
imp 25030 89
imp 25031 89
imp 25026 25032
imp 25033 89
imp 25034 89
imp 20062 25035
imp 25036 89
imp 25037 89
imp 808 25038
imp 25039 89
imp 25040 89
all 25041
imp 25042 89
imp 25043 89
all 25044
imp 25045 89
= 169 20662
imp 25047 89
all 25048
imp 25049 89
imp 25050 4335
all 25051
all 25052
* 20935 5
s 25054
= 665 25055
imp 25056 89
all 25057
imp 25058 89
* 1 25055
+ 25060 112
= 17 25061
imp 25062 89
all 25063
imp 25064 89
imp 25065 89
imp 25059 25066
imp 25067 89
imp 25068 89
imp 25053 25069
imp 25070 89
imp 25071 89
imp 808 25072
imp 25073 89
imp 25074 89
all 25075
imp 25076 89
imp 25077 89
all 25078
imp 25079 89
= 1 4320
imp 25080 25081
imp 25046 25082
= 562 20568
imp 25084 89
all 25085
imp 25086 89
+ 20573 127
= 17 25088
imp 25089 89
all 25090
imp 25091 89
imp 25092 89
imp 25087 25093
imp 25094 89
imp 25095 89
imp 20566 25096
imp 25097 89
imp 25098 89
imp 808 25099
imp 25100 89
imp 25101 89
all 25102
imp 25103 89
imp 25104 89
all 25105
imp 25106 89
= 169 20899
imp 25108 89
all 25109
imp 25110 89
imp 25111 4335
all 25112
all 25113
* 20963 5
s 25115
= 665 25116
imp 25117 89
all 25118
imp 25119 89
* 1 25116
+ 25121 112
= 17 25122
imp 25123 89
all 25124
imp 25125 89
imp 25126 89
imp 25120 25127
imp 25128 89
imp 25129 89
imp 25114 25130
imp 25131 89
imp 25132 89
imp 808 25133
imp 25134 89
imp 25135 89
all 25136
imp 25137 89
imp 25138 89
all 25139
imp 25140 89
imp 25141 25081
imp 25107 25142
all 25143
imp 1095 4335
all 25145
all 25146
imp 25147 1115
imp 25148 89
imp 25149 89
imp 808 25150
imp 25151 89
imp 25152 89
all 25153
imp 25154 89
imp 25155 89
all 25156
imp 25157 89
imp 25158 25081
imp 24301 25159
all 25160
all 25161
spec 1133 792 4778
spec 25162 20110 25163
spec 25144 1 25164
spec 25083 5 25165
mp 4367 25166 4778
= 1374 24325
imp 25168 89
all 25169
imp 25170 89
+ 24330 364
= 17 25172
imp 25173 89
all 25174
imp 25175 89
imp 25176 89
imp 25171 25177
imp 25178 89
imp 25179 89
imp 24323 25180
imp 25181 89
imp 25182 89
imp 808 25183
imp 25184 89
imp 25185 89
all 25186
imp 25187 89
imp 25188 89
all 25189
imp 25190 89
subst 25191 21008 21009 21165 4778
mp 25022 25167 25192
subst 18703 5 24599 25193 18705
+ 20163 1204
* 25195 792
+ 25196 1
= 25197 4320
imp 25198 89
all 25199
imp 25200 89
= 24975 25196
imp 25202 89
all 25203
imp 25204 89
* 20511 792
= 24983 25206
imp 25207 89
all 25208
imp 25209 89
+ 25206 1
= 25211 5
imp 25212 89
all 25213
imp 25214 89
imp 25215 24987
imp 25210 25216
+ 563 792
* 25218 25218
+ 25219 1204
+ 25220 1
= 25221 17
imp 25222 89
all 25223
imp 25224 89
= 25221 5
imp 25226 89
all 25227
imp 25228 89
imp 108 25229
imp 25225 25230
all 25231
* 4635 792
spec 125 24142 4778
spec 25232 25233 25234
spec 25217 24599 25235
* 17 17
* 792 17
+ 25237 25238
+ 25239 792
+ 24142 25240
= 25241 25233
spec 25203 25240 4778
* 792 112
+ 20168 25244
+ 25245 792
+ 24974 25246
= 25247 1
+ 25237 25237
+ 17 25249
+ 17 25250
+ 17 25251
+ 17 25252
+ 17 25253
+ 17 25254
+ 17 25255
+ 17 25256
+ 51 25257
+ 51 25258
+ 51 25259
+ 51 25260
+ 51 25261
+ 51 25262
+ 51 25263
+ 51 25264
+ 51 25265
+ 51 25266
+ 51 25267
+ 51 25268
+ 51 25269
+ 51 25270
= 1 25196
= 25196 1
+ 17 25237
+ 17 25274
+ 17 25275
+ 17 25276
+ 51 25277
+ 51 25278
+ 51 25279
+ 51 25280
+ 51 25281
+ 51 25282
+ 51 25283
* 25284 19230
+ 51 20176
+ 51 25286
+ 51 25287
* 25288 19230
= 25289 1
+ 19230 25269
spec 20717 25269 20718
* 25283 19230
+ 24509 25293
* 25287 19230
+ 24509 25295
= 25296 1
+ 19230 25293
+ 19230 25295
= 25299 20715
= 25295 1
+ 19230 25267
spec 20717 25267 20718
* 25282 19230
+ 24509 25304
* 25286 19230
+ 24509 25306
= 25307 1
+ 19230 25304
+ 19230 25306
= 25310 20715
= 25306 1
+ 19230 25265
spec 20717 25265 20718
* 25281 19230
+ 24509 25315
* 20176 19230
+ 24509 25317
= 25318 1
+ 19230 25315
+ 19230 25317
= 25321 20715
= 25317 1
+ 19230 25263
spec 20717 25263 20718
* 25280 19230
+ 24509 25326
* 20175 19230
+ 24509 25328
= 25329 1
+ 19230 25326
+ 19230 25328
= 25332 20715
= 25328 1
+ 19230 25261
spec 20717 25261 20718
* 25279 19230
+ 24509 25337
* 20174 19230
+ 24509 25339
= 25340 1
+ 19230 25337
+ 19230 25339
= 25343 20715
= 25339 1
+ 19230 25259
spec 20717 25259 20718
* 25278 19230
+ 24509 25348
* 20173 19230
+ 24509 25350
= 25351 1
+ 19230 25348
+ 19230 25350
= 25354 20715
= 25350 1
+ 19230 25257
spec 20717 25257 20718
* 25277 19230
+ 24509 25359
* 20172 19230
+ 24509 25361
= 25362 1
+ 19230 25359
+ 19230 25361
= 25365 20715
= 25361 1
+ 17 17
+ 25368 25255
+ 112 112
+ 25370 1
+ 112 113
= 25371 25372
+ 127 5
+ 25374 1
= 25375 21099
all 25376
spec 23 17 4778
spec 25377 17 25378
spec 25373 25255 25379
* 17 19230
* 25276 19230
+ 25381 25382
* 112 19230
* 20171 19230
+ 25384 25385
= 25386 1
+ 25368 25382
+ 25370 25385
= 25389 25371
= 25385 1
+ 25368 25253
spec 25373 25253 25379
* 25275 19230
+ 25381 25394
* 20170 19230
+ 25384 25396
= 25397 1
+ 25368 25394
+ 25370 25396
= 25400 25371
= 25396 1
+ 25368 25251
spec 25373 25251 25379
* 25274 19230
+ 25381 25405
* 20169 19230
+ 25384 25407
= 25408 1
+ 25368 25405
+ 25370 25407
= 25411 25371
= 25407 1
+ 25368 25249
spec 25373 25249 25379
* 25237 19230
+ 25381 25416
* 20168 19230
+ 25384 25418
= 25419 1
+ 25368 25416
+ 25370 25418
= 25422 25371
= 25418 1
* 25237 51
+ 25425 25425
* 20168 51
+ 25427 25427
= 25428 1
+ 25237 25425
+ 20168 25427
+ 20168 1
= 25431 25432
spec 53 25237 4778
refl 25430
law 25435
subst 25433 25425 25237 25434 25436
+ 1 25427
= 25428 25438
refl 25426
law 25440
subst 25439 25425 25237 25434 25441
subst 25429 25430 25249 25437 25442
* 20168 216
* 20168 1
+ 25427 25445
= 25444 25446
* 20189 8
* 20189 5
* 20189 1
+ 25449 25450
= 25448 25451
all 25452
spec 74 25237 4778
spec 25453 51 25454
spec 25447 51 25455
subst 25424 25426 25249 25443 25456
refl 25421
law 25458
subst 25423 25416 25249 25457 25459
+ 1 25418
= 25419 25461
= 25384 1
* 17 51
+ 25464 25464
+ 20280 20280
= 25466 1
+ 17 25464
+ 112 20280
= 25469 113
spec 53 17 4778
refl 25468
law 25472
subst 25470 25464 17 25471 25473
+ 1 20280
= 25466 25475
refl 25465
law 25477
subst 25476 25464 17 25471 25478
subst 25467 25468 25368 25474 25479
* 112 216
+ 20280 292
= 25481 25482
* 127 8
* 127 5
+ 25485 20300
= 25484 25486
all 25487
spec 74 17 4778
spec 25488 51 25489
spec 25483 51 25490
subst 25463 25465 25368 25480 25491
refl 25417
law 25493
subst 25462 25381 25368 25492 25494
subst 25420 25421 25414 25460 25495
* 20169 1
+ 292 25445
= 25497 25498
* 25374 1
+ 20300 59
= 25500 25501
all 25502
spec 80 17 4778
spec 25503 25237 25504
spec 25499 19230 25505
subst 25413 25417 25414 25496 25506
subst 25413 25414 25251 25415 25507
refl 25410
law 25509
subst 25412 25405 25251 25508 25510
+ 1 25407
= 25408 25512
refl 25406
law 25514
subst 25513 25381 25368 25492 25515
subst 25409 25410 25403 25511 25516
* 20170 1
+ 292 25497
= 25518 25519
spec 25503 25274 25504
spec 25520 19230 25521
subst 25402 25406 25403 25517 25522
subst 25402 25403 25253 25404 25523
refl 25399
law 25525
subst 25401 25394 25253 25524 25526
+ 1 25396
= 25397 25528
refl 25395
law 25530
subst 25529 25381 25368 25492 25531
subst 25398 25399 25392 25527 25532
* 20171 1
+ 292 25518
= 25534 25535
spec 25503 25275 25504
spec 25536 19230 25537
subst 25391 25395 25392 25533 25538
subst 25391 25392 25255 25393 25539
refl 25388
law 25541
subst 25390 25382 25255 25540 25542
+ 1 25385
= 25386 25544
refl 25383
law 25546
subst 25545 25381 25368 25492 25547
subst 25387 25388 25369 25543 25548
* 20172 1
+ 292 25534
= 25550 25551
spec 25503 25276 25504
spec 25552 19230 25553
subst 25367 25383 25369 25549 25554
subst 25367 25369 25257 25380 25555
refl 25364
law 25557
subst 25366 25359 25257 25556 25558
+ 1 25361
= 25362 25560
refl 25360
law 25562
subst 25561 24509 19230 24545 25563
subst 25363 25364 25357 25559 25564
* 20173 1
+ 55 25550
= 25566 25567
spec 20391 25277 20392
spec 25568 19230 25569
subst 25356 25360 25357 25565 25570
subst 25356 25357 25259 25358 25571
refl 25353
law 25573
subst 25355 25348 25259 25572 25574
+ 1 25350
= 25351 25576
refl 25349
law 25578
subst 25577 24509 19230 24545 25579
subst 25352 25353 25346 25575 25580
* 20174 1
+ 55 25566
= 25582 25583
spec 20391 25278 20392
spec 25584 19230 25585
subst 25345 25349 25346 25581 25586
subst 25345 25346 25261 25347 25587
refl 25342
law 25589
subst 25344 25337 25261 25588 25590
+ 1 25339
= 25340 25592
refl 25338
law 25594
subst 25593 24509 19230 24545 25595
subst 25341 25342 25335 25591 25596
* 20175 1
+ 55 25582
= 25598 25599
spec 20391 25279 20392
spec 25600 19230 25601
subst 25334 25338 25335 25597 25602
subst 25334 25335 25263 25336 25603
refl 25331
law 25605
subst 25333 25326 25263 25604 25606
+ 1 25328
= 25329 25608
refl 25327
law 25610
subst 25609 24509 19230 24545 25611
subst 25330 25331 25324 25607 25612
* 20176 1
+ 55 25598
= 25614 25615
spec 20391 25280 20392
spec 25616 19230 25617
subst 25323 25327 25324 25613 25618
subst 25323 25324 25265 25325 25619
refl 25320
law 25621
subst 25322 25315 25265 25620 25622
+ 1 25317
= 25318 25624
refl 25316
law 25626
subst 25625 24509 19230 24545 25627
subst 25319 25320 25313 25623 25628
* 25286 1
+ 55 25614
= 25630 25631
spec 20391 25281 20392
spec 25632 19230 25633
subst 25312 25316 25313 25629 25634
subst 25312 25313 25267 25314 25635
refl 25309
law 25637
subst 25311 25304 25267 25636 25638
+ 1 25306
= 25307 25640
refl 25305
law 25642
subst 25641 24509 19230 24545 25643
subst 25308 25309 25302 25639 25644
* 25287 1
+ 55 25630
= 25646 25647
spec 20391 25282 20392
spec 25648 19230 25649
subst 25301 25305 25302 25645 25650
subst 25301 25302 25269 25303 25651
refl 25298
law 25653
subst 25300 25293 25269 25652 25654
+ 1 25295
= 25296 25656
refl 25294
law 25658
subst 25657 24509 19230 24545 25659
subst 25297 25298 25291 25655 25660
* 25288 1
+ 55 25646
= 25662 25663
spec 20391 25283 20392
spec 25664 19230 25665
subst 25290 25294 25291 25661 25666
subst 25290 25291 25271 25292 25667
* 25284 792
* 25288 792
= 25670 25662
refl 25669
law 25672
subst 25671 792 19230 19252 25673
= 25196 24599
= 25195 1
+ 25281 20711
+ 20176 20711
= 25678 1
+ 25280 20711
+ 51 25680
+ 20175 20711
+ 51 25682
= 25683 216
= 25682 1
+ 25279 20711
+ 51 25686
+ 20174 20711
+ 51 25688
= 25689 216
= 25688 1
+ 25278 20711
+ 51 25692
+ 20173 20711
+ 51 25694
= 25695 216
= 25694 1
+ 25277 20711
+ 51 25698
+ 20172 20711
+ 51 25700
= 25701 216
= 25700 1
+ 51 25276
+ 51 25704
+ 51 25705
+ 17 25706
+ 51 20187
+ 112 25708
= 25709 1
+ 17 25705
+ 51 25711
= 20204 216
= 20203 1
+ 17 25704
+ 51 25715
= 20210 216
spec 21098 25276 21104
refl 25716
law 25719
subst 25717 25715 25278 25718 25720
spec 21098 25704 21104
subst 25714 25716 25279 25721 25722
refl 25712
law 25724
subst 25713 25711 25279 25723 25725
spec 21098 25705 21104
subst 25710 25712 25280 25726 25727
+ 25276 20711
+ 17 25729
+ 20171 20711
+ 112 25731
= 25732 113
= 25731 1
+ 51 25275
+ 51 25735
+ 51 25736
+ 17 25737
+ 51 20170
+ 51 25739
+ 51 25740
+ 112 25741
= 25742 1
+ 17 25736
+ 51 25744
+ 112 25740
+ 51 25746
= 25747 216
= 25746 1
+ 17 25735
+ 51 25750
+ 112 25739
+ 51 25752
= 25753 216
spec 21098 25275 21104
refl 25751
law 25756
subst 25754 25750 25704 25755 25757
spec 21098 25735 21104
subst 25749 25751 25705 25758 25759
refl 25745
law 25761
subst 25748 25744 25705 25760 25762
spec 21098 25736 21104
subst 25743 25745 25706 25763 25764
+ 25275 20711
+ 17 25766
+ 20170 20711
+ 112 25768
= 25769 113
= 25768 1
+ 51 25274
+ 51 25772
+ 51 25773
+ 17 25774
+ 51 20169
+ 51 25776
+ 51 25777
+ 112 25778
= 25779 1
+ 17 25773
+ 51 25781
+ 112 25777
+ 51 25783
= 25784 216
= 25783 1
+ 17 25772
+ 51 25787
+ 112 25776
+ 51 25789
= 25790 216
spec 21098 25274 21104
refl 25788
law 25793
subst 25791 25787 25735 25792 25794
spec 21098 25772 21104
subst 25786 25788 25736 25795 25796
refl 25782
law 25798
subst 25785 25781 25736 25797 25799
spec 21098 25773 21104
subst 25780 25782 25737 25800 25801
+ 25274 20711
+ 17 25803
+ 20169 20711
+ 112 25805
= 25806 113
= 25805 1
+ 51 25237
+ 51 25809
+ 51 25810
+ 17 25811
+ 51 20168
+ 51 25813
+ 51 25814
+ 112 25815
= 25816 1
+ 17 25810
+ 51 25818
+ 112 25814
+ 51 25820
= 25821 216
= 25820 1
+ 17 25809
+ 51 25824
+ 112 25813
+ 51 25826
= 25827 216
spec 21098 25237 21104
refl 25825
law 25830
subst 25828 25824 25772 25829 25831
spec 21098 25809 21104
subst 25823 25825 25773 25832 25833
refl 25819
law 25835
subst 25822 25818 25773 25834 25836
spec 21098 25810 21104
subst 25817 25819 25774 25837 25838
+ 25237 20711
+ 17 25840
+ 20168 20711
+ 112 25842
= 25843 113
= 25842 1
+ 25237 19230
+ 51 25846
+ 20168 19230
+ 51 25848
= 25849 216
= 25848 1
+ 25237 51
+ 51 25852
+ 20168 51
+ 51 25854
= 25855 216
+ 1 20168
= 25432 25857
spec 15 25237 4778
spec 25858 51 25859
refl 25853
law 25861
subst 25856 25852 25809 25860 25862
+ 20168 216
+ 51 25432
= 25864 25865
+ 20189 8
+ 20189 1
+ 5 25868
= 25867 25869
all 25870
spec 34 25237 4778
spec 25871 51 25872
spec 25866 51 25873
subst 25851 25853 25810 25863 25874
refl 25847
law 25876
subst 25850 25846 25810 25875 25877
spec 25866 19230 25873
subst 25845 25847 25811 25878 25879
refl 25841
law 25881
subst 25844 25840 25811 25880 25882
+ 20169 1
+ 112 25432
= 25884 25885
spec 25377 25237 25378
spec 25886 20711 25887
subst 25808 25841 25812 25883 25888
subst 25808 25812 25774 25839 25889
refl 25804
law 25891
subst 25807 25803 25774 25890 25892
+ 20170 1
+ 112 25884
= 25894 25895
spec 25377 25274 25378
spec 25896 20711 25897
subst 25771 25804 25775 25893 25898
subst 25771 25775 25737 25802 25899
refl 25767
law 25901
subst 25770 25766 25737 25900 25902
+ 20171 1
+ 112 25894
= 25904 25905
spec 25377 25275 25378
spec 25906 20711 25907
subst 25734 25767 25738 25903 25908
subst 25734 25738 25706 25765 25909
refl 25730
law 25911
subst 25733 25729 25706 25910 25912
+ 20172 1
+ 112 25904
= 25914 25915
spec 25377 25276 25378
spec 25916 20711 25917
subst 25703 25730 25707 25913 25918
subst 25703 25707 25280 25728 25919
refl 25699
law 25921
subst 25702 25698 25280 25920 25922
+ 20173 1
+ 51 25914
= 25924 25925
spec 12594 25277 12595
spec 25926 20711 25927
subst 25697 25699 25281 25923 25928
refl 25693
law 25930
subst 25696 25692 25281 25929 25931
+ 20174 1
+ 51 25924
= 25933 25934
spec 12594 25278 12595
spec 25935 20711 25936
subst 25691 25693 25282 25932 25937
refl 25687
law 25939
subst 25690 25686 25282 25938 25940
+ 20175 1
+ 51 25933
= 25942 25943
spec 12594 25279 12595
spec 25944 20711 25945
subst 25685 25687 25283 25941 25946
refl 25681
law 25948
subst 25684 25680 25283 25947 25949
+ 20176 1
+ 51 25942
= 25951 25952
spec 12594 25280 12595
spec 25953 20711 25954
subst 25679 25681 25284 25950 25955
+ 25281 1204
+ 20176 1204
= 25958 25951
refl 25957
law 25960
subst 25959 1204 20711 20742 25961
= 25195 21140
= 20163 1
* 21013 21013
= 20182 1
+ 21013 25705
= 20188 1
+ 21012 25705
+ 51 25969
= 20198 216
= 20197 1
spec 21047 25705 21048
subst 25972 25712 25280 25726 25973
refl 25970
law 25975
subst 25971 25969 25280 25974 25976
spec 21056 25705 21057
subst 25968 25970 25281 25977 25978
* 51 21013
* 21012 21013
+ 25980 25981
= 20248 1
+ 21013 25981
= 20253 21054
= 20247 1
+ 21013 25275
= 20257 1
+ 21012 25275
+ 51 25989
= 20261 216
spec 21047 25275 21048
refl 25990
law 25993
subst 25991 25989 25704 25992 25994
spec 21056 25275 21057
subst 25988 25990 25705 25995 25996
* 17 21013
+ 25980 25998
= 20272 1
+ 21013 25998
= 20276 21054
= 20271 1
* 17 21012
+ 25464 26004
= 20282 1
+ 17 26004
= 20287 113
= 20281 1
+ 25464 25237
= 20291 25857
refl 26010
law 26012
subst 26011 25464 17 25471 26013
spec 25483 17 25490
subst 26009 26010 25274 26014 26015
refl 26007
law 26017
subst 26008 26004 25274 26016 26018
+ 1 20281
= 20282 26020
refl 26005
law 26022
subst 26021 25464 17 25471 26023
subst 26006 26007 25275 26019 26024
spec 25483 21012 25490
subst 26003 26005 25275 26025 26026
refl 26001
law 26028
subst 26002 25998 25275 26027 26029
+ 1 20271
= 20272 26031
= 20246 1
* 51 21012
+ 20330 26034
= 20332 1
+ 51 26034
= 20336 216
= 20331 1
* 51 17
+ 20330 26040
= 20341 1
+ 51 26040
= 20345 216
spec 56 17 4778
refl 26043
law 26046
subst 26044 26040 17 26045 26047
+ 1 20340
= 20341 26049
refl 26041
law 26051
subst 26050 20330 51 20354 26052
subst 26042 26043 21012 26048 26053
spec 20361 17 20367
subst 26039 26041 21012 26054 26055
refl 26037
law 26057
subst 26038 26034 21012 26056 26058
+ 1 20331
= 20332 26060
refl 26035
law 26062
subst 26061 20330 51 20354 26063
subst 26036 26037 21013 26059 26064
spec 20361 21012 20367
subst 26033 26035 21013 26065 26066
refl 25999
law 26068
subst 26032 25980 21013 26067 26069
subst 26000 26001 25987 26030 26070
* 20180 1
+ 55 292
= 26072 26073
spec 20391 17 20392
spec 26074 21013 26075
subst 25986 25999 25987 26071 26076
subst 25986 25987 25705 25997 26077
refl 25984
law 26079
subst 25985 25981 25705 26078 26080
+ 1 20247
= 20248 26082
refl 25982
law 26084
subst 26083 25980 21013 26067 26085
subst 25983 25984 25967 26081 26086
* 20181 1
+ 55 26072
= 26088 26089
spec 20391 21012 20392
spec 26090 21013 26091
subst 25966 25982 25967 26087 26092
subst 25966 25967 25281 25979 26093
* 21013 4633
= 20486 26088
= 20162 1
= 20162 113
refl 4633
law 26099
subst 26098 792 19230 19252 26100
subst 26097 21092 21013 21106 26101
refl 26095
law 26103
subst 26096 4633 21013 26102 26104
* 1 20162
= 20163 26106
refl 4634
law 26108
subst 26107 4633 21013 26102 26109
subst 25964 26095 25965 26105 26110
subst 25964 25965 25281 26094 26111
refl 4635
law 26113
subst 25963 4634 25281 26112 26114
subst 25676 25957 25677 25962 26115
subst 25676 25677 25284 25956 26116
refl 25233
law 26118
subst 25675 4635 25284 26117 26119
subst 25273 25669 25285 25674 26120
subst 25273 25285 25271 25668 26121
subst 25272 25233 25271 26122 26119
+ 17 25277
+ 17 26124
+ 51 26125
+ 51 26126
+ 51 26127
+ 51 26128
+ 51 26129
+ 51 26130
+ 51 26131
+ 51 26132
+ 51 26133
+ 51 26134
+ 51 26135
+ 51 26136
+ 26137 25736
+ 112 20172
+ 112 26139
+ 51 26140
+ 51 26141
+ 51 26142
+ 51 26143
+ 51 26144
+ 51 26145
+ 51 26146
+ 51 26147
+ 51 26148
+ 51 26149
+ 51 26150
+ 51 26151
+ 26152 25740
= 26153 1
+ 26136 25736
+ 51 26155
+ 26151 25740
+ 51 26157
= 26158 216
= 26157 1
+ 26135 25736
+ 51 26161
+ 26150 25740
+ 51 26163
= 26164 216
= 26163 1
+ 26134 25736
+ 51 26167
+ 26149 25740
+ 51 26169
= 26170 216
= 26169 1
+ 26133 25736
+ 51 26173
+ 26148 25740
+ 51 26175
= 26176 216
= 26175 1
+ 26132 25736
+ 51 26179
+ 26147 25740
+ 51 26181
= 26182 216
= 26181 1
+ 26131 25736
+ 51 26185
+ 26146 25740
+ 51 26187
= 26188 216
= 26187 1
+ 26130 25736
+ 51 26191
+ 26145 25740
+ 51 26193
= 26194 216
= 26193 1
+ 26129 25736
+ 51 26197
+ 26144 25740
+ 51 26199
= 26200 216
= 26199 1
+ 26128 25736
+ 51 26203
+ 26143 25740
+ 51 26205
= 26206 216
= 26205 1
+ 26127 25736
+ 51 26209
+ 26142 25740
+ 51 26211
= 26212 216
= 26211 1
+ 26126 25736
+ 51 26215
+ 26141 25740
+ 51 26217
= 26218 216
= 26217 1
+ 26125 25736
+ 51 26221
+ 26140 25740
+ 51 26223
= 26224 216
= 26223 1
+ 51 25256
+ 51 26227
+ 17 26228
+ 20168 20168
+ 112 26230
+ 112 26231
+ 112 26232
+ 112 26233
+ 112 26234
+ 112 26235
+ 112 26236
+ 51 26237
+ 51 26238
+ 112 26239
= 26240 1
+ 17 26227
+ 51 26242
+ 112 26238
+ 51 26244
= 26245 216
spec 21098 25256 21104
refl 26243
law 26248
subst 26246 26242 25258 26247 26249
spec 21098 26227 21104
subst 26241 26243 25259 26250 26251
+ 26124 25736
+ 17 26253
+ 26139 25740
+ 112 26255
= 26256 113
= 26255 1
+ 51 25255
+ 51 26259
+ 17 26260
+ 51 26236
+ 51 26262
+ 112 26263
= 26264 1
+ 17 26259
+ 51 26266
+ 112 26262
+ 51 26268
= 26269 216
spec 21098 25255 21104
refl 26267
law 26272
subst 26270 26266 26227 26271 26273
spec 21098 26259 21104
subst 26265 26267 26228 26274 26275
+ 25277 25736
+ 17 26277
+ 20172 25740
+ 112 26279
= 26280 113
= 26279 1
+ 51 25254
+ 51 26283
+ 17 26284
+ 51 26235
+ 51 26286
+ 112 26287
= 26288 1
+ 17 26283
+ 51 26290
+ 112 26286
+ 51 26292
= 26293 216
spec 21098 25254 21104
refl 26291
law 26296
subst 26294 26290 26259 26295 26297
spec 21098 26283 21104
subst 26289 26291 26260 26298 26299
+ 25276 25736
+ 17 26301
+ 20171 25740
+ 112 26303
= 26304 113
= 26303 1
+ 51 25253
+ 51 26307
+ 17 26308
+ 51 26234
+ 51 26310
+ 112 26311
= 26312 1
+ 17 26307
+ 51 26314
+ 112 26310
+ 51 26316
= 26317 216
spec 21098 25253 21104
refl 26315
law 26320
subst 26318 26314 26283 26319 26321
spec 21098 26307 21104
subst 26313 26315 26284 26322 26323
+ 25275 25736
+ 17 26325
+ 20170 25740
+ 112 26327
= 26328 113
= 26327 1
+ 51 25252
+ 51 26331
+ 17 26332
+ 51 26233
+ 51 26334
+ 112 26335
= 26336 1
+ 17 26331
+ 51 26338
+ 112 26334
+ 51 26340
= 26341 216
spec 21098 25252 21104
refl 26339
law 26344
subst 26342 26338 26307 26343 26345
spec 21098 26331 21104
subst 26337 26339 26308 26346 26347
+ 25274 25736
+ 17 26349
+ 20169 25740
+ 112 26351
= 26352 113
= 26351 1
+ 51 25251
+ 51 26355
+ 17 26356
+ 51 26232
+ 51 26358
+ 112 26359
= 26360 1
+ 17 26355
+ 51 26362
+ 112 26358
+ 51 26364
= 26365 216
spec 21098 25251 21104
refl 26363
law 26368
subst 26366 26362 26331 26367 26369
spec 21098 26355 21104
subst 26361 26363 26332 26370 26371
+ 25237 25736
+ 17 26373
+ 20168 25740
+ 112 26375
= 26376 113
= 26375 1
+ 25237 25735
+ 51 26379
+ 20168 25739
+ 51 26381
= 26382 216
= 26381 1
+ 25237 25275
+ 51 26385
+ 20168 20170
+ 51 26387
= 26388 216
= 26387 1
+ 25237 25274
+ 17 26391
+ 20168 20169
+ 112 26393
= 26394 113
+ 20168 113
= 26396 25885
spec 25871 17 25872
spec 26397 25237 26398
refl 26392
law 26400
subst 26395 26391 25250 26399 26401
spec 26397 25274 26398
subst 26390 26392 25251 26402 26403
refl 26386
law 26405
subst 26389 26385 25251 26404 26406
spec 25866 25275 25873
subst 26384 26386 26355 26407 26408
refl 26380
law 26410
subst 26383 26379 26355 26409 26411
spec 25866 25735 25873
subst 26378 26380 26356 26412 26413
refl 26374
law 26415
subst 26377 26373 26356 26414 26416
spec 25886 25736 25887
subst 26354 26374 26357 26417 26418
subst 26354 26357 26332 26372 26419
refl 26350
law 26421
subst 26353 26349 26332 26420 26422
spec 25896 25736 25897
subst 26330 26350 26333 26423 26424
subst 26330 26333 26308 26348 26425
refl 26326
law 26427
subst 26329 26325 26308 26426 26428
spec 25906 25736 25907
subst 26306 26326 26309 26429 26430
subst 26306 26309 26284 26324 26431
refl 26302
law 26433
subst 26305 26301 26284 26432 26434
spec 25916 25736 25917
subst 26282 26302 26285 26435 26436
subst 26282 26285 26260 26300 26437
refl 26278
law 26439
subst 26281 26277 26260 26438 26440
+ 26139 1
+ 112 25914
= 26442 26443
spec 25377 25277 25378
spec 26444 25736 26445
subst 26258 26278 26261 26441 26446
subst 26258 26261 26228 26276 26447
refl 26254
law 26449
subst 26257 26253 26228 26448 26450
+ 26140 1
+ 112 26442
= 26452 26453
spec 25377 26124 25378
spec 26454 25736 26455
subst 26226 26254 26229 26451 26456
subst 26226 26229 25259 26252 26457
refl 26222
law 26459
subst 26225 26221 25259 26458 26460
+ 26141 1
+ 51 26452
= 26462 26463
spec 12594 26125 12595
spec 26464 25736 26465
subst 26220 26222 25260 26461 26466
refl 26216
law 26468
subst 26219 26215 25260 26467 26469
+ 26142 1
+ 51 26462
= 26471 26472
spec 12594 26126 12595
spec 26473 25736 26474
subst 26214 26216 25261 26470 26475
refl 26210
law 26477
subst 26213 26209 25261 26476 26478
+ 26143 1
+ 51 26471
= 26480 26481
spec 12594 26127 12595
spec 26482 25736 26483
subst 26208 26210 25262 26479 26484
refl 26204
law 26486
subst 26207 26203 25262 26485 26487
+ 26144 1
+ 51 26480
= 26489 26490
spec 12594 26128 12595
spec 26491 25736 26492
subst 26202 26204 25263 26488 26493
refl 26198
law 26495
subst 26201 26197 25263 26494 26496
+ 26145 1
+ 51 26489
= 26498 26499
spec 12594 26129 12595
spec 26500 25736 26501
subst 26196 26198 25264 26497 26502
refl 26192
law 26504
subst 26195 26191 25264 26503 26505
+ 26146 1
+ 51 26498
= 26507 26508
spec 12594 26130 12595
spec 26509 25736 26510
subst 26190 26192 25265 26506 26511
refl 26186
law 26513
subst 26189 26185 25265 26512 26514
+ 26147 1
+ 51 26507
= 26516 26517
spec 12594 26131 12595
spec 26518 25736 26519
subst 26184 26186 25266 26515 26520
refl 26180
law 26522
subst 26183 26179 25266 26521 26523
+ 26148 1
+ 51 26516
= 26525 26526
spec 12594 26132 12595
spec 26527 25736 26528
subst 26178 26180 25267 26524 26529
refl 26174
law 26531
subst 26177 26173 25267 26530 26532
+ 26149 1
+ 51 26525
= 26534 26535
spec 12594 26133 12595
spec 26536 25736 26537
subst 26172 26174 25268 26533 26538
refl 26168
law 26540
subst 26171 26167 25268 26539 26541
+ 26150 1
+ 51 26534
= 26543 26544
spec 12594 26134 12595
spec 26545 25736 26546
subst 26166 26168 25269 26542 26547
refl 26162
law 26549
subst 26165 26161 25269 26548 26550
+ 26151 1
+ 51 26543
= 26552 26553
spec 12594 26135 12595
spec 26554 25736 26555
subst 26160 26162 25270 26551 26556
refl 26156
law 26558
subst 26159 26155 25270 26557 26559
+ 26152 1
+ 51 26552
= 26561 26562
spec 12594 26136 12595
spec 26563 25736 26564
subst 26154 26156 25271 26560 26565
+ 26137 25240
+ 26152 25246
= 26568 26561
= 25246 1
+ 25275 19230
+ 20170 19230
= 26572 1
+ 25274 19230
+ 17 26574
+ 20169 19230
+ 112 26576
= 26577 113
= 26576 1
+ 17 25846
+ 112 25848
= 26581 113
refl 26580
law 26583
subst 26582 25846 25810 25875 26584
spec 25886 19230 25887
subst 26579 26580 25818 26585 26586
subst 26579 25818 25773 25834 26587
refl 26575
law 26589
subst 26578 26574 25773 26588 26590
spec 25896 19230 25897
subst 26573 26575 25781 26591 26592
subst 26573 25781 25736 25797 26593
+ 25275 792
+ 20170 792
= 26596 25894
refl 26595
law 26598
subst 26597 792 19230 19252 26599
+ 1 792
= 25246 26601
= 25245 1
+ 25237 25368
+ 20168 25370
= 26605 1
+ 25237 17
+ 17 26607
+ 20168 112
+ 112 26609
= 26610 113
spec 25858 17 25859
refl 26608
law 26613
subst 26611 26607 25274 26612 26614
spec 26397 17 26398
subst 26606 26608 25275 26615 26616
= 25245 25432
= 25244 1
* 19230 17
* 19230 112
= 26621 1
+ 26040 26040
+ 20340 20340
= 26624 1
+ 17 26040
+ 112 20340
= 26627 113
refl 26626
law 26629
subst 26628 26040 17 26045 26630
= 26624 26049
refl 26623
law 26633
subst 26632 26040 17 26045 26634
subst 26625 26626 25368 26631 26635
spec 24557 17 24558
subst 26622 26623 25368 26636 26637
= 25244 966
refl 25238
law 26640
subst 26639 792 19230 19252 26641
subst 26619 26620 25368 26638 26642
refl 25239
law 26644
subst 26618 25238 25368 26643 26645
subst 26603 26604 25275 26617 26646
refl 25240
law 26648
subst 26602 25239 25275 26647 26649
subst 26570 26595 26571 26600 26650
subst 26570 26571 25736 26594 26651
refl 26567
law 26653
subst 26569 25240 25736 26652 26654
+ 1 25246
= 25247 26656
= 24974 1
+ 26134 20711
+ 26149 20711
= 26660 1
+ 26133 20711
+ 51 26662
+ 26148 20711
+ 51 26664
= 26665 216
= 26664 1
+ 26132 20711
+ 51 26668
+ 26147 20711
+ 51 26670
= 26671 216
= 26670 1
+ 26131 20711
+ 51 26674
+ 26146 20711
+ 51 26676
= 26677 216
= 26676 1
+ 26130 20711
+ 51 26680
+ 26145 20711
+ 51 26682
= 26683 216
= 26682 1
+ 26129 20711
+ 51 26686
+ 26144 20711
+ 51 26688
= 26689 216
= 26688 1
+ 26128 20711
+ 51 26692
+ 26143 20711
+ 51 26694
= 26695 216
= 26694 1
+ 26127 20711
+ 51 26698
+ 26142 20711
+ 51 26700
= 26701 216
= 26700 1
+ 26126 20711
+ 51 26704
+ 26141 20711
+ 51 26706
= 26707 216
= 26706 1
+ 26125 20711
+ 51 26710
+ 26140 20711
+ 51 26712
= 26713 216
= 26712 1
+ 51 26124
+ 51 26716
+ 51 26717
+ 17 26718
+ 51 26139
+ 51 26720
+ 51 26721
+ 112 26722
= 26723 1
+ 17 26717
+ 51 26725
+ 112 26721
+ 51 26727
= 26728 216
= 26727 1
+ 17 26716
+ 51 26731
+ 112 26720
+ 51 26733
= 26734 216
spec 21098 26124 21104
refl 26732
law 26737
subst 26735 26731 26126 26736 26738
spec 21098 26716 21104
subst 26730 26732 26127 26739 26740
refl 26726
law 26742
subst 26729 26725 26127 26741 26743
spec 21098 26717 21104
subst 26724 26726 26128 26744 26745
+ 26124 20711
+ 17 26747
+ 26139 20711
+ 112 26749
= 26750 113
= 26749 1
+ 17 25280
+ 112 20175
= 26754 1
+ 17 25279
+ 51 26756
+ 112 20174
+ 51 26758
= 26759 216
= 26758 1
+ 17 25278
+ 51 26762
+ 112 20173
+ 51 26764
= 26765 216
spec 21098 25277 21104
refl 26763
law 26768
subst 26766 26762 26716 26767 26769
spec 21098 25278 21104
subst 26761 26763 26717 26770 26771
refl 26757
law 26773
subst 26760 26756 26717 26772 26774
spec 21098 25279 21104
subst 26755 26757 26718 26775 26776
+ 17 25698
+ 112 25700
= 26779 113
refl 26778
law 26781
subst 26780 25698 25280 25920 26782
spec 26444 20711 26445
subst 26752 26778 26753 26783 26784
subst 26752 26753 26718 26777 26785
refl 26748
law 26787
subst 26751 26747 26718 26786 26788
spec 26454 20711 26455
subst 26715 26748 26719 26789 26790
subst 26715 26719 26128 26746 26791
refl 26711
law 26793
subst 26714 26710 26128 26792 26794
spec 26464 20711 26465
subst 26709 26711 26129 26795 26796
refl 26705
law 26798
subst 26708 26704 26129 26797 26799
spec 26473 20711 26474
subst 26703 26705 26130 26800 26801
refl 26699
law 26803
subst 26702 26698 26130 26802 26804
spec 26482 20711 26483
subst 26697 26699 26131 26805 26806
refl 26693
law 26808
subst 26696 26692 26131 26807 26809
spec 26491 20711 26492
subst 26691 26693 26132 26810 26811
refl 26687
law 26813
subst 26690 26686 26132 26812 26814
spec 26500 20711 26501
subst 26685 26687 26133 26815 26816
refl 26681
law 26818
subst 26684 26680 26133 26817 26819
spec 26509 20711 26510
subst 26679 26681 26134 26820 26821
refl 26675
law 26823
subst 26678 26674 26134 26822 26824
spec 26518 20711 26519
subst 26673 26675 26135 26825 26826
refl 26669
law 26828
subst 26672 26668 26135 26827 26829
spec 26527 20711 26528
subst 26667 26669 26136 26830 26831
refl 26663
law 26833
subst 26666 26662 26136 26832 26834
spec 26536 20711 26537
subst 26661 26663 26137 26835 26836
+ 26134 1204
+ 26149 1204
= 26839 26534
refl 26838
law 26841
subst 26840 1204 20711 20742 26842
= 24974 21140
= 24973 1
* 21014 21014
* 21021 21021
= 26847 1
+ 51 26718
+ 51 26849
+ 51 26850
+ 21014 26851
+ 51 26722
+ 51 26853
+ 51 26854
+ 21021 26855
= 26856 1
+ 21013 26851
+ 51 26858
+ 20181 26855
+ 51 26860
= 26861 216
= 26860 1
+ 21012 26851
+ 51 26864
+ 20180 26855
+ 51 26866
= 26867 216
= 26866 1
+ 17 26851
+ 51 26870
+ 112 26855
+ 51 26872
= 26873 216
= 26872 1
+ 17 26850
+ 51 26876
+ 112 26854
+ 51 26878
= 26879 216
= 26878 1
+ 17 26849
+ 51 26882
+ 112 26853
+ 51 26884
= 26885 216
= 26884 1
+ 51 26719
+ 51 26723
= 26889 216
refl 26888
law 26891
subst 26890 26719 26128 26746 26892
spec 21098 26718 21104
subst 26887 26888 26129 26893 26894
refl 26883
law 26896
subst 26886 26882 26129 26895 26897
spec 21098 26849 21104
subst 26881 26883 26130 26898 26899
refl 26877
law 26901
subst 26880 26876 26130 26900 26902
spec 21098 26850 21104
subst 26875 26877 26131 26903 26904
refl 26871
law 26906
subst 26874 26870 26131 26905 26907
spec 21047 26851 21048
subst 26869 26871 26132 26908 26909
refl 26865
law 26911
subst 26868 26864 26132 26910 26912
spec 21056 26851 21057
subst 26863 26865 26133 26913 26914
refl 26859
law 26916
subst 26862 26858 26133 26915 26917
spec 21065 26851 21066
subst 26857 26859 26134 26918 26919
* 51 21014
* 21013 21014
+ 26921 26922
* 51 21021
* 20181 21021
+ 26924 26925
= 26926 1
+ 21014 26922
+ 21021 26925
= 26929 21063
= 26925 1
+ 21014 25280
+ 21021 20175
= 26933 1
+ 21013 25280
+ 51 26935
+ 20181 20175
+ 51 26937
= 26938 216
= 26937 1
+ 21012 25280
+ 51 26941
+ 20180 20175
+ 51 26943
= 26944 216
= 26943 1
+ 51 26753
+ 51 26754
= 26948 216
refl 26947
law 26950
subst 26949 26753 26718 26777 26951
spec 21047 25280 21048
subst 26946 26947 26849 26952 26953
refl 26942
law 26955
subst 26945 26941 26849 26954 26956
spec 21056 25280 21057
subst 26940 26942 26850 26957 26958
refl 26936
law 26960
subst 26939 26935 26850 26959 26961
spec 21065 25280 21066
subst 26934 26936 26851 26962 26963
* 21012 21014
+ 26921 26965
* 20180 21021
+ 26924 26967
= 26968 1
+ 21014 26965
+ 21021 26967
= 26971 21063
= 26967 1
+ 21014 25276
+ 21021 20171
= 26975 1
+ 21013 25276
+ 51 26977
+ 20181 20171
+ 51 26979
= 26980 216
= 26979 1
+ 21012 25276
+ 51 26983
+ 20180 20171
+ 51 26985
= 26986 216
spec 21047 25276 21048
refl 26984
law 26989
subst 26987 26983 25278 26988 26990
spec 21056 25276 21057
subst 26982 26984 25279 26991 26992
refl 26978
law 26994
subst 26981 26977 25279 26993 26995
spec 21065 25276 21066
subst 26976 26978 25280 26996 26997
* 17 21014
+ 26921 26999
* 112 21021
+ 26924 27001
= 27002 1
+ 21014 26999
+ 21021 27001
= 27005 21063
= 27001 1
+ 25464 25998
+ 20280 20271
= 27009 1
+ 17 25998
+ 112 20271
= 27012 113
refl 27011
law 27014
subst 27013 25998 25275 26027 27015
= 27009 26031
refl 27008
law 27018
subst 27017 25464 17 25471 27019
subst 27010 27011 25276 27016 27020
spec 25483 21013 25490
subst 27007 27008 25276 27021 27022
refl 27004
law 27024
subst 27006 26999 25276 27023 27025
+ 1 27001
= 27002 27027
= 26924 1
+ 20330 25980
+ 20330 20246
= 27031 1
+ 51 25980
+ 51 20246
= 27034 216
refl 27033
law 27036
subst 27035 25980 21013 26067 27037
+ 1 20246
= 27031 27039
refl 27030
law 27041
subst 27040 20330 51 20354 27042
subst 27032 27033 21014 27038 27043
spec 20361 21013 20367
subst 27029 27030 21014 27044 27045
refl 27000
law 27047
subst 27028 26921 21014 27046 27048
subst 27003 27004 26974 27026 27049
spec 26074 21014 26075
subst 26973 27000 26974 27050 27051
subst 26973 26974 25280 26998 27052
refl 26970
law 27054
subst 26972 26965 25280 27053 27055
+ 1 26967
= 26968 27057
refl 26966
law 27059
subst 27058 26921 21014 27046 27060
subst 26969 26970 26932 27056 27061
spec 26090 21014 26091
subst 26931 26966 26932 27062 27063
subst 26931 26932 26851 26964 27064
refl 26928
law 27066
subst 26930 26922 26851 27065 27067
+ 1 26925
= 26926 27069
refl 26923
law 27071
subst 27070 26921 21014 27046 27072
subst 26927 26928 26852 27068 27073
* 21021 1
+ 55 26088
= 27075 27076
spec 20391 21013 20392
spec 27077 21014 27078
subst 26848 26923 26852 27074 27079
subst 26848 26852 26134 26920 27080
* 21014 24140
* 21021 24972
= 27083 27075
= 24972 1
+ 21012 19230
+ 20180 19230
= 27087 1
spec 21047 19230 21048
subst 27088 21093 21014 21109 27089
+ 21012 792
+ 20180 792
= 27092 21045
refl 27091
law 27094
subst 27093 792 19230 19252 27095
= 24972 26601
refl 24140
law 27098
subst 27097 168 21012 21159 27099
subst 27085 27091 27086 27096 27100
subst 27085 27086 21014 27090 27101
refl 27082
law 27103
subst 27084 24140 21014 27102 27104
* 1 24972
= 24973 27106
refl 24141
law 27108
subst 27107 24140 21014 27102 27109
subst 26845 27082 26846 27105 27110
subst 26845 26846 26134 27081 27111
refl 24142
law 27113
subst 26844 24141 26134 27112 27114
subst 26658 26838 26659 26843 27115
subst 26658 26659 26137 26837 27116
refl 25241
law 27118
subst 26657 24142 26137 27117 27119
subst 25248 26567 26138 26655 27120
subst 25248 26138 25271 26566 27121
subst 25248 25271 25233 26123 27122
mp 25242 25243 27123
intro 27124
mp 25205 25236 27125
= 793 792
imp 27127 89
all 27128
imp 27129 89
+ 25195 1
= 27131 5
imp 27132 89
all 27133
imp 27134 89
= 20512 17
imp 27136 89
all 27137
imp 27138 89
= 793 5
imp 27140 89
all 27141
imp 27142 89
= 25211 69
imp 27144 89
all 27145
imp 27146 89
imp 27143 27147
imp 27139 27148
= 20550 112
imp 27150 89
all 27151
imp 27152 89
* 20549 17
+ 27154 1
= 27155 148
imp 27156 89
all 27157
imp 27158 89
imp 108 27159
imp 27153 27160
all 27161
+ 20532 1204
+ 27163 1
= 27164 112
imp 27165 89
all 27166
imp 27167 89
* 27163 17
+ 27169 1
= 27170 148
imp 27171 89
all 27172
imp 27173 89
imp 108 27174
imp 27168 27175
all 27176
all 27177
spec 157 4635 4778
spec 27178 1 27179
spec 27162 792 27180
spec 27149 792 27181
= 20512 5
imp 27183 89
all 27184
imp 27185 89
imp 20090 27186
spec 27187 1 4778
mp 4367 27188 4778
mp 27135 27182 27189
spec 92 792 4778
mp 27130 27190 27191
mp 25201 27126 27192
subst 24987 24599 5 25194 27193
mp 24979 4778 27194
intro 27195
gen 27196
mp 24970 24971 27197
intro 27198
dne 27199
intro 27200
gen 27201
intro 27202
gen 27203
mp 24151 24968 27204
mp 4643 24104 27205
intro 27206
mp 4595 27207 19982
intro 27208
s 3762
+ 27210 1
= 27211 3590
imp 27212 89
all 27213
imp 27214 89
+ 3595 3762
= 112 27216
imp 27217 89
all 27218
imp 27219 89
imp 27220 89
imp 27215 27221
imp 27222 89
imp 27223 3884
imp 27224 89
imp 27225 89
imp 3859 27226
imp 27227 89
imp 27228 89
imp 3573 27229
imp 27230 89
imp 27231 89
all 27232
imp 27233 89
imp 27234 89
all 27235
imp 27236 89
imp 27237 89
all 27238
imp 27239 89
imp 4018 108
imp 27240 27241
all 27242
all 27243
imp 4470 27244
all 27245
imp 17993 108
imp 16036 27247
all 27248
all 27249
ind 4470
imp 18247 121
spec 110 5 4778
spec 27252 1 27253
spec 4062 17 4778
spec 18382 51 27255
spec 18350 5 27256
spec 18319 1 27257
mp 16036 27258 4778
mp 18011 27259 18406
mp 104 27254 27260
intro 27261
intro 27262
gen 27263
gen 27264
mp 27250 27251 27265
imp 4111 3887
imp 27267 89
imp 27268 89
imp 3573 27269
imp 27270 89
imp 27271 89
all 27272
imp 27273 89
imp 27274 89
all 27275
imp 27276 89
imp 27277 89
all 27278
imp 27279 89
imp 27280 89
imp 16787 27281
imp 27282 89
imp 27283 89
all 27284
spec 18433 1 18485
mp 4018 27286 4778
s 3805
+ 27288 1
= 27289 3590
imp 27290 89
all 27291
imp 27292 89
+ 3595 3805
= 112 27294
imp 27295 89
all 27296
imp 27297 89
imp 27298 89
imp 27293 27299
imp 27300 89
imp 27301 4509
imp 27302 89
imp 27303 89
imp 4111 27304
imp 27305 89
imp 27306 89
imp 3573 27307
imp 27308 89
imp 27309 89
all 27310
imp 27311 89
imp 27312 89
all 27313
imp 27314 89
imp 27315 89
all 27316
imp 27317 89
= 3924 5
imp 27319 89
all 27320
imp 27321 89
= 3676 17
imp 27323 89
all 27324
imp 27325 89
s 7060
+ 27327 1
= 27328 3590
imp 27329 89
all 27330
imp 27331 89
+ 3595 7060
= 112 27333
imp 27334 89
all 27335
imp 27336 89
imp 27337 89
imp 27332 27338
imp 27339 89
imp 27340 7086
imp 27341 89
imp 27342 89
imp 4496 27343
imp 27344 89
imp 27345 89
imp 3573 27346
imp 27347 89
imp 27348 89
all 27349
imp 27350 89
imp 27351 89
all 27352
imp 27353 89
imp 27354 89
all 27355
imp 27356 89
imp 18112 635
imp 27357 27358
imp 27326 27359
= 3763 112
imp 27361 89
all 27362
imp 27363 89
s 7261
+ 27365 1
= 27366 3590
imp 27367 89
all 27368
imp 27369 89
+ 3595 7261
= 112 27371
imp 27372 89
all 27373
imp 27374 89
imp 27375 89
imp 27370 27376
imp 27377 89
imp 27378 3884
imp 27379 89
imp 27380 89
imp 4540 27381
imp 27382 89
imp 27383 89
imp 3573 27384
imp 27385 89
imp 27386 89
all 27387
imp 27388 89
imp 27389 89
all 27390
imp 27391 89
imp 27392 89
all 27393
imp 27394 89
imp 18632 108
imp 27395 27396
imp 27364 27397
all 27398
= 3806 112
imp 27400 89
all 27401
imp 27402 89
s 7490
+ 27404 1
= 27405 3590
imp 27406 89
all 27407
imp 27408 89
+ 3595 7490
= 112 27410
imp 27411 89
all 27412
imp 27413 89
imp 27414 89
imp 27409 27415
imp 27416 89
imp 27417 3884
imp 27418 89
imp 27419 89
imp 16457 27420
imp 27421 89
imp 27422 89
imp 3573 27423
imp 27424 89
imp 27425 89
all 27426
imp 27427 89
imp 27428 89
all 27429
imp 27430 89
imp 27431 89
all 27432
imp 27433 89
imp 16457 3833
imp 27435 89
imp 27436 89
imp 3573 27437
imp 27438 89
imp 27439 89
all 27440
imp 27441 89
imp 27442 89
all 27443
imp 27444 89
imp 27445 89
all 27446
imp 27447 89
imp 27448 108
imp 27434 27449
imp 27403 27450
all 27451
all 27452
imp 17782 4377
imp 27454 89
imp 27455 89
imp 3573 27456
imp 27457 89
imp 27458 89
all 27459
imp 27460 89
imp 27461 89
all 27462
imp 27463 89
imp 27464 89
all 27465
imp 27466 89
imp 17796 108
imp 27467 27468
imp 132 27469
all 27470
all 27471
all 27472
spec 4412 127 4778
spec 27473 4836 27474
spec 27453 1 27475
spec 27399 17 27476
spec 27360 5 27477
+ 563 127
s 27479
+ 27480 1
= 27481 5
imp 27482 89
all 27483
imp 27484 89
= 3924 27480
imp 27486 89
all 27487
imp 27488 89
+ 864 364
s 27490
= 3676 27491
imp 27492 89
all 27493
imp 27494 89
+ 27491 1
= 27496 5
imp 27497 89
all 27498
imp 27499 89
= 3676 5
imp 27501 89
all 27502
imp 27503 89
imp 27500 27504
imp 27495 27505
= 3763 17
imp 27507 89
all 27508
imp 27509 89
= 3763 5
imp 27511 89
all 27512
imp 27513 89
imp 108 27514
imp 27510 27515
all 27516
+ 561 112
s 27518
spec 125 4836 4778
spec 27517 27519 27520
spec 27506 1 27521
+ 4836 127
= 27523 27519
spec 27487 127 4778
+ 888 364
= 27526 1
+ 112 127
+ 51 27528
+ 51 27529
= 1 27480
= 27480 1
+ 27529 51
+ 127 364
+ 51 27534
+ 27535 51
= 27536 1
+ 27528 51
+ 51 27538
+ 27534 51
+ 51 27540
= 27541 216
= 27540 1
+ 112 12548
spec 20216 127 20222
+ 112 12603
+ 127 12609
= 27547 128
refl 27546
law 27549
subst 27548 12603 12548 12608 27550
+ 27534 1
+ 127 12604
= 27552 27553
+ 475 1
= 27555 20217
all 27556
spec 23 112 4778
spec 27557 127 27558
spec 27554 51 27559
subst 27543 27546 27544 27551 27560
subst 27543 27544 27529 27545 27561
refl 27539
law 27563
subst 27542 27538 27529 27562 27564
+ 27535 1
+ 51 27552
= 27566 27567
spec 12594 27528 12595
spec 27568 51 27569
subst 27537 27539 27530 27565 27570
s 27529
= 1 27536
+ 27529 0
s 27574
+ 27535 0
s 27576
= 27577 193
add0 27529
law 27579
refl 27575
law 27581
subst 27578 27574 27529 27580 27582
addS 27529 0
law 27584
subst 27537 27575 27572 27583 27585
refl 27533
law 27587
subst 27573 27533 27572 27586 27588
= 27480 193
= 27479 1
+ 12548 112
+ 12551 127
= 27593 1
+ 127 112
+ 51 27595
+ 364 127
+ 51 27597
= 27598 216
spec 12606 112 12607
refl 27596
law 27601
subst 27599 27595 27528 27600 27602
spec 12683 112 12684
subst 27594 27596 27529 27603 27604
= 27479 20424
refl 27518
law 27607
subst 27606 561 12548 12628 27608
subst 27591 27592 27529 27605 27609
refl 27519
law 27611
subst 27590 27518 27529 27610 27612
subst 27532 27572 27533 27589 27613
subst 27532 27533 27530 27571 27614
subst 27531 27519 27530 27615 27612
+ 20181 127
+ 20183 364
= 27618 1
+ 20180 127
+ 51 27620
+ 12548 364
+ 51 27622
= 27623 216
spec 20233 127 20234
refl 27621
law 27626
subst 27624 27620 27529 27625 27627
spec 20242 127 20243
subst 27619 27621 27530 27628 27629
= 27526 12605
refl 27523
law 27632
subst 27631 4836 20181 20474 27633
subst 27527 27617 27530 27630 27634
subst 27527 27530 27519 27616 27635
mp 27524 27525 27636
intro 27637
mp 27489 27522 27638
imp 16824 27500
imp 7503 3622
imp 27641 89
imp 27642 89
imp 3573 27643
imp 27644 89
imp 27645 89
all 27646
imp 27647 89
imp 27648 89
all 27649
imp 27650 89
imp 27651 89
all 27652
imp 27653 89
+ 1091 17
s 27655
+ 27656 1
= 27657 5
imp 27658 89
all 27659
imp 27660 89
imp 27654 27661
all 27662
spec 4073 561 4778
spec 27663 112 27664
spec 27640 1 27665
mp 16787 27666 4778
mp 27485 27639 27667
mp 27322 27478 27668
mp 27318 27669 4778
mp 27280 27670 4778
intro 27671
mp 27280 4778 4778
intro 27673
intro 27674
mp 27282 4778 27675
intro 27676
dne 27677
mp 27280 27672 27678
intro 27679
mp 27282 4778 18772
intro 27681
dne 27682
mp 16787 27680 27683
intro 27684
mp 27283 27685 4778
mp 117 4778 27686
intro 27687
gen 27688
mp 27285 27287 27689
intro 27690
dne 27691
intro 27692
intro 27693
gen 27694
gen 27695
intro 27696
gen 27697
mp 27246 27266 27698
gen 27699
mp 4472 27209 27700
intro 27701
imp 18567 89
imp 16701 121
imp 17686 27704
spec 22458 6 22459
spec 27705 1 27706
mp 16695 27707 16709
imp 4111 18712
imp 27709 89
imp 27710 89
imp 3573 27711
imp 27712 89
imp 27713 89
all 27714
imp 27715 89
imp 27716 89
all 27717
imp 27718 89
imp 27719 89
all 27720
imp 27721 89
imp 3859 16862
imp 27723 89
imp 27724 89
imp 3573 27725
imp 27726 89
imp 27727 89
all 27728
imp 27729 89
imp 27730 89
all 27731
imp 27732 89
imp 27733 89
all 27734
imp 27735 89
imp 27736 16701
imp 27722 27737
imp 18876 27738
imp 4496 17297
imp 27740 89
imp 27741 89
imp 3573 27742
imp 27743 89
imp 27744 89
all 27745
imp 27746 89
imp 27747 89
all 27748
imp 27749 89
imp 27750 89
all 27751
imp 27752 89
imp 4111 17256
imp 27754 89
imp 27755 89
imp 3573 27756
imp 27757 89
imp 27758 89
all 27759
imp 27760 89
imp 27761 89
all 27762
imp 27763 89
imp 27764 89
all 27765
imp 27766 89
imp 27767 186
imp 27753 27768
imp 22303 27769
all 27770
= 665 512
imp 27772 89
all 27773
imp 27774 89
imp 3588 19443
imp 27776 89
imp 27777 89
imp 3573 27778
imp 27779 89
imp 27780 89
all 27781
imp 27782 89
imp 27783 89
all 27784
imp 27785 89
imp 27786 89
all 27787
imp 27788 89
imp 4496 17381
imp 27790 89
imp 27791 89
imp 3573 27792
imp 27793 89
imp 27794 89
all 27795
imp 27796 89
imp 27797 89
all 27798
imp 27799 89
imp 27800 89
all 27801
imp 27802 89
imp 27803 186
imp 27789 27804
imp 27775 27805
all 27806
all 27807
imp 3588 19301
imp 27809 89
imp 27810 89
imp 3573 27811
imp 27812 89
imp 27813 89
all 27814
imp 27815 89
imp 27816 89
all 27817
imp 27818 89
imp 27819 89
all 27820
imp 27821 89
imp 3859 19091
imp 27823 89
imp 27824 89
imp 3573 27825
imp 27826 89
imp 27827 89
all 27828
imp 27829 89
imp 27830 89
all 27831
imp 27832 89
imp 27833 89
all 27834
imp 27835 89
imp 27836 186
imp 27822 27837
imp 4098 27838
all 27839
all 27840
all 27841
spec 4221 127 4778
spec 27842 17 27843
spec 27808 112 27844
spec 27771 5 27845
spec 27739 1 27846
imp 18633 89
imp 27848 18960
imp 22417 27849
spec 210 112 4778
spec 27850 17 27851
mp 132 27852 4778
mp 27703 27853 4778
mp 720 27847 27854
mp 4427 27855 4778
mp 4441 27856 4778
mp 186 27708 27857
mp 108 4778 27858
intro 27859
imp 3859 18712
imp 27861 89
imp 27862 89
imp 3573 27863
imp 27864 89
imp 27865 89
all 27866
imp 27867 89
imp 27868 89
all 27869
imp 27870 89
imp 27871 89
all 27872
imp 27873 89
imp 27736 18247
imp 27874 27875
imp 4111 17297
imp 27877 89
imp 27878 89
imp 3573 27879
imp 27880 89
imp 27881 89
all 27882
imp 27883 89
imp 27884 89
all 27885
imp 27886 89
imp 27887 89
all 27888
imp 27889 89
imp 27767 104
imp 27890 27891
all 27892
spec 18382 127 27255
spec 27893 5 27894
spec 27876 1 27895
imp 19171 18712
imp 27897 89
imp 27898 89
imp 3573 27899
imp 27900 89
imp 27901 89
all 27902
imp 27903 89
imp 27904 89
all 27905
imp 27906 89
imp 27907 89
all 27908
imp 27909 89
subst 27910 112 17 4778 4778
mp 4197 27896 27911
mp 4441 27912 4778
mp 104 27254 27913
mp 108 4778 27914
intro 27915
mp 27703 27860 27916
intro 27917
dne 27918
intro 27919
intro 27920
intro 27921
gen 27922
gen 27923
gen 27924
gen 27925
gen 27926
mp 4449 27702 27927
intro 27928
imp 4496 20619
imp 27930 89
imp 27931 89
imp 3573 27932
imp 27933 89
imp 27934 89
all 27935
imp 27936 89
imp 27937 89
all 27938
imp 27939 89
imp 27940 89
all 27941
imp 27942 89
imp 18823 16701
imp 27943 27944
imp 18876 27945
imp 4540 20639
imp 27947 89
imp 27948 89
imp 3573 27949
imp 27950 89
imp 27951 89
all 27952
imp 27953 89
imp 27954 89
all 27955
imp 27956 89
imp 27957 89
all 27958
imp 27959 89
imp 4540 4200
imp 27961 89
imp 27962 89
imp 3573 27963
imp 27964 89
imp 27965 89
all 27966
imp 27967 89
imp 27968 89
all 27969
imp 27970 89
imp 27971 89
all 27972
imp 27973 89
imp 27974 186
imp 27960 27975
imp 22303 27976
all 27977
imp 16457 3961
imp 27979 89
imp 27980 89
imp 3573 27981
imp 27982 89
imp 27983 89
all 27984
imp 27985 89
imp 27986 89
all 27987
imp 27988 89
imp 27989 89
all 27990
imp 27991 89
imp 16457 16862
imp 27993 89
imp 27994 89
imp 3573 27995
imp 27996 89
imp 27997 89
all 27998
imp 27999 89
imp 28000 89
all 28001
imp 28002 89
imp 28003 89
all 28004
imp 28005 89
imp 28006 186
imp 27992 28007
imp 27775 28008
all 28009
all 28010
imp 17782 4140
imp 28012 89
imp 28013 89
imp 3573 28014
imp 28015 89
imp 28016 89
all 28017
imp 28018 89
imp 28019 89
all 28020
imp 28021 89
imp 28022 89
all 28023
imp 28024 89
imp 28025 186
imp 18680 28026
imp 4098 28027
all 28028
all 28029
all 28030
spec 4161 127 4778
spec 28031 17 28032
spec 28011 112 28033
spec 27978 5 28034
spec 27946 1 28035
mp 720 28036 27854
mp 4391 28037 4778
mp 4405 28038 4778
mp 186 27708 28039
mp 108 4778 28040
intro 28041
imp 18823 18247
imp 4526 28043
imp 4540 4183
imp 28045 89
imp 28046 89
imp 3573 28047
imp 28048 89
imp 28049 89
all 28050
imp 28051 89
imp 28052 89
all 28053
imp 28054 89
imp 28055 89
all 28056
imp 28057 89
imp 27974 104
imp 28058 28059
all 28060
imp 27448 104
imp 27992 28062
all 28063
all 28064
spec 4062 127 4778
spec 28065 17 28066
spec 28061 5 28067
spec 28044 1 28068
subst 18501 112 17 4778 4778
mp 4125 28069 28070
mp 4405 28071 4778
mp 104 27254 28072
mp 108 4778 28073
intro 28074
mp 27703 28042 28075
intro 28076
dne 28077
intro 28078
intro 28079
intro 28080
gen 28081
gen 28082
gen 28083
gen 28084
gen 28085
mp 4413 27929 28086
intro 28087
imp 4300 4452
imp 28089 89
imp 28090 89
imp 3573 28091
imp 28092 89
imp 28093 89
all 28094
imp 28095 89
imp 28096 89
all 28097
imp 28098 89
imp 28099 89
all 28100
imp 28101 89
= 169 19984
imp 28103 89
all 28104
imp 28105 89
imp 28106 4335
all 28107
all 28108
s 21423
* 28110 5
s 28111
= 665 28112
imp 28113 89
all 28114
imp 28115 89
* 1 28112
+ 28117 112
= 17 28118
imp 28119 89
all 28120
imp 28121 89
imp 28122 89
imp 28116 28123
imp 28124 89
imp 28125 89
imp 28109 28126
imp 28127 89
imp 28128 89
imp 808 28129
imp 28130 89
imp 28131 89
all 28132
imp 28133 89
imp 28134 89
all 28135
imp 28136 89
imp 28137 4369
imp 28102 28138
all 28139
all 28140
imp 4373 28141
all 28142
imp 4300 7028
imp 28144 89
imp 28145 89
imp 3573 28146
imp 28147 89
imp 28148 89
all 28149
imp 28150 89
imp 28151 89
all 28152
imp 28153 89
imp 28154 89
all 28155
imp 28156 89
imp 24185 4369
imp 28157 28158
all 28159
all 28160
ind 4373
* 792 51
+ 28163 1204
+ 28164 1204
= 28165 1
+ 24355 20711
= 28167 1
+ 51 24906
= 28169 216
refl 28169
law 28171
subst 28170 24906 24357 24925 28172
spec 24391 20711 24392
subst 28168 28169 24358 28173 28174
+ 24355 1204
= 28176 24389
refl 28176
law 28178
subst 28177 1204 20711 20742 28179
= 28165 21140
= 28164 1
+ 19230 1204
= 28183 20715
refl 28183
law 28185
subst 28184 1204 20711 20742 28186
= 28164 21140
= 28163 1
* 19230 51
= 28190 1
spec 24557 51 24558
subst 28191 24531 19230 24543 28192
= 28163 52
refl 28163
law 28195
subst 28194 792 19230 19252 28196
subst 28189 28190 19230 28193 28197
refl 28164
law 28199
subst 28188 28163 19230 28198 28200
subst 28182 28183 24912 28187 28201
subst 28182 24912 24355 24915 28202
refl 28165
law 28204
subst 28181 28164 24355 28203 28205
subst 28166 28176 28167 28180 28206
subst 28166 28167 24358 28175 28207
subst 28166 24358 24200 24504 28208
subst 28166 24200 1 24896 28209
= 20110 21140
imp 4266 16022
imp 28212 89
imp 28213 89
imp 3573 28214
imp 28215 89
imp 28216 89
all 28217
imp 28218 89
imp 28219 89
all 28220
imp 28221 89
imp 28222 89
all 28223
imp 28224 89
imp 4266 3744
imp 28226 89
imp 28227 89
imp 3573 28228
imp 28229 89
imp 28230 89
all 28231
imp 28232 89
imp 28233 89
all 28234
imp 28235 89
imp 28236 89
all 28237
imp 28238 89
= 1 28164
imp 28239 28240
spec 4285 51 4778
spec 28241 5 28242
imp 4300 3703
imp 28244 89
imp 28245 89
imp 3573 28246
imp 28247 89
imp 28248 89
all 28249
imp 28250 89
imp 28251 89
all 28252
imp 28253 89
imp 28254 89
all 28255
imp 28256 89
imp 28257 28239
spec 3760 792 4778
spec 28258 5 28259
mp 28157 28260 4778
mp 28225 28243 28261
subst 28211 5 28164 28262 20557
subst 20634 28165 1 28210 28263
intro 28264
intro 28265
gen 28266
gen 28267
mp 28161 28162 28268
imp 4300 4140
imp 28270 89
imp 28271 89
imp 3573 28272
imp 28273 89
imp 28274 89
all 28275
imp 28276 89
imp 28277 89
all 28278
imp 28279 89
imp 28280 89
all 28281
imp 28282 89
imp 4266 16790
imp 28284 89
imp 28285 89
imp 3573 28286
imp 28287 89
imp 28288 89
all 28289
imp 28290 89
imp 28291 89
all 28292
imp 28293 89
imp 28294 89
all 28295
imp 28296 89
imp 28297 89
imp 28283 28298
imp 28299 89
imp 28300 89
all 28301
imp 4300 18050
imp 28303 89
imp 28304 89
imp 3573 28305
imp 28306 89
imp 28307 89
all 28308
imp 28309 89
imp 28310 89
all 28311
imp 28312 89
imp 28313 89
all 28314
imp 28315 89
imp 4300 4200
imp 28317 89
imp 28318 89
imp 3573 28319
imp 28320 89
imp 28321 89
all 28322
imp 28323 89
imp 28324 89
all 28325
imp 28326 89
imp 28327 89
all 28328
imp 28329 89
imp 4266 3887
imp 28331 89
imp 28332 89
imp 3573 28333
imp 28334 89
imp 28335 89
all 28336
imp 28337 89
imp 28338 89
all 28339
imp 28340 89
imp 28341 89
all 28342
imp 28343 89
imp 28344 89
imp 28330 28345
imp 28346 89
imp 28347 89
all 28348
imp 28349 89
imp 28316 28350
imp 4300 3790
imp 28352 89
imp 28353 89
imp 3573 28354
imp 28355 89
imp 28356 89
all 28357
imp 28358 89
imp 28359 89
all 28360
imp 28361 89
imp 28362 89
all 28363
imp 28364 89
imp 4300 3833
imp 28366 89
imp 28367 89
imp 3573 28368
imp 28369 89
imp 28370 89
all 28371
imp 28372 89
imp 28373 89
all 28374
imp 28375 89
imp 28376 89
all 28377
imp 28378 89
imp 28379 28345
imp 28380 89
imp 28381 89
all 28382
imp 28383 89
imp 28365 28384
all 28385
spec 3910 792 4778
spec 28386 17 28387
spec 28351 5 28388
mp 28102 28389 4778
= 20110 5
imp 20593 89
all 28392
spec 20109 21016 20111
= 21016 17
= 112 4282
= 17 24599
= 4604 1
+ 4282 1204
+ 25238 1204
+ 28400 1204
= 28401 1
* 4368 792
* 20110 792
= 28404 1
subst 20125 17 24599 4778 20160
= 28404 24599
refl 28403
law 28408
subst 28407 4368 1 4778 28409
subst 28405 24599 17 28406 28410
+ 5 5
+ 51 28412
+ 51 28413
+ 51 28414
+ 51 28415
+ 51 28416
+ 51 28417
= 1 28404
+ 51 12590
+ 51 28420
* 28421 19230
* 21014 19230
= 28423 1
+ 19230 28416
spec 20717 28416 20718
* 28420 19230
+ 24509 28427
* 21013 19230
+ 24509 28429
= 28430 1
+ 19230 28427
+ 19230 28429
= 28433 20715
= 28429 1
+ 19230 28414
spec 20717 28414 20718
* 12590 19230
+ 24509 28438
* 21012 19230
+ 24509 28440
= 28441 1
+ 19230 28438
+ 19230 28440
= 28444 20715
= 28440 1
+ 19230 28412
spec 20717 28412 20718
* 5 19230
+ 24509 28449
+ 24509 25381
= 28451 1
+ 19230 28449
+ 19230 25381
= 28454 20715
= 25381 1
* 5 51
+ 28457 28457
= 25465 1
+ 5 28457
= 25468 25
spec 53 5 4778
refl 28460
law 28463
subst 28461 28457 5 28462 28464
+ 1 25464
= 25465 28466
refl 28458
law 28468
subst 28467 28457 5 28462 28469
subst 28459 28460 28412 28465 28470
* 17 216
+ 25464 70
= 28472 28473
* 112 8
+ 148 292
= 28475 28476
all 28477
spec 74 5 4778
spec 28478 51 28479
spec 28474 51 28480
subst 28456 28458 28412 28471 28481
refl 28453
law 28483
subst 28455 28449 28412 28482 28484
+ 1 25381
= 28451 28486
refl 28450
law 28488
subst 28487 24509 19230 24545 28489
subst 28452 28453 28447 28485 28490
* 21012 1
+ 55 70
= 28492 28493
spec 20391 5 20392
spec 28494 19230 28495
subst 28446 28450 28447 28491 28496
subst 28446 28447 28414 28448 28497
refl 28443
law 28499
subst 28445 28438 28414 28498 28500
+ 1 28440
= 28441 28502
refl 28439
law 28504
subst 28503 24509 19230 24545 28505
subst 28442 28443 28436 28501 28506
* 21013 1
+ 55 28492
= 28508 28509
spec 20391 12590 20392
spec 28510 19230 28511
subst 28435 28439 28436 28507 28512
subst 28435 28436 28416 28437 28513
refl 28432
law 28515
subst 28434 28427 28416 28514 28516
+ 1 28429
= 28430 28518
refl 28428
law 28520
subst 28519 24509 19230 24545 28521
subst 28431 28432 28425 28517 28522
* 21014 1
+ 55 28508
= 28524 28525
spec 20391 28420 20392
spec 28526 19230 28527
subst 28424 28428 28425 28523 28528
subst 28424 28425 28418 28426 28529
* 28421 792
* 21014 792
= 28532 28524
refl 28531
law 28534
subst 28533 792 19230 19252 28535
+ 5 20711
= 21089 1
+ 5 19230
+ 51 28539
= 21093 216
= 21092 1
+ 5 51
+ 51 28543
= 21036 216
= 25 42
spec 15 5 4778
spec 28546 51 28547
refl 28544
law 28549
subst 28545 28543 12590 28548 28550
+ 17 216
+ 51 25
= 28552 28553
+ 112 8
+ 5 113
= 28555 28556
all 28557
spec 34 5 4778
spec 28558 51 28559
spec 28554 51 28560
subst 28542 28544 28420 28551 28561
refl 28540
law 28563
subst 28541 28539 28420 28562 28564
spec 28554 19230 28560
subst 28538 28540 28421 28565 28566
= 20110 25
subst 28568 1204 20711 20742 20557
subst 20634 28537 28421 28567 28569
subst 28407 4368 28421 28570 28409
subst 28405 28531 28422 28536 28571
subst 28405 28422 28418 28530 28572
subst 28419 28403 28418 28573 28409
+ 28415 20711
+ 51 25368
+ 51 28576
+ 51 28577
+ 28578 20711
= 28579 1
+ 28414 20711
+ 51 28581
+ 28577 20711
+ 51 28583
= 28584 216
= 28583 1
+ 28413 20711
+ 51 28587
+ 28576 20711
+ 51 28589
= 28590 216
= 28589 1
+ 28412 20711
+ 51 28593
+ 25368 20711
+ 51 28595
= 28596 216
= 28595 1
+ 5 28421
+ 17 21014
= 28600 1
+ 5 28420
+ 51 28602
+ 17 21013
+ 51 28604
= 28605 216
= 28604 1
+ 5 12590
+ 51 28608
+ 17 21012
+ 51 28610
= 28611 216
spec 28554 5 28560
refl 28609
law 28614
subst 28612 28608 28413 28613 28615
spec 28554 12590 28560
subst 28607 28609 28414 28616 28617
refl 28603
law 28619
subst 28606 28602 28414 28618 28620
spec 28554 28420 28560
subst 28601 28603 28415 28621 28622
+ 5 28537
+ 17 21089
= 28625 25
refl 28624
law 28627
subst 28626 28537 28421 28567 28628
+ 25368 1
+ 17 25
= 28630 28631
= 159 28555
all 28633
spec 23 5 4778
spec 28634 5 28635
spec 28632 20711 28636
subst 28598 28624 28599 28629 28637
subst 28598 28599 28415 28623 28638
refl 28594
law 28640
subst 28597 28593 28415 28639 28641
+ 28576 1
+ 51 28630
= 28643 28644
spec 12594 28412 12595
spec 28645 20711 28646
subst 28592 28594 28416 28642 28647
refl 28588
law 28649
subst 28591 28587 28416 28648 28650
+ 28577 1
+ 51 28643
= 28652 28653
spec 12594 28413 12595
spec 28654 20711 28655
subst 28586 28588 28417 28651 28656
refl 28582
law 28658
subst 28585 28581 28417 28657 28659
+ 28578 1
+ 51 28652
= 28661 28662
spec 12594 28414 12595
spec 28663 20711 28664
subst 28580 28582 28418 28660 28665
+ 28415 1204
+ 28578 1204
= 28668 28661
refl 28667
law 28670
subst 28669 1204 20711 20742 28671
= 28401 21140
= 28400 1
+ 28412 1204
+ 25368 1204
= 28676 28630
refl 28675
law 28678
subst 28677 1204 20711 20742 28679
= 28400 21140
= 25238 1
* 19230 5
= 26620 1
+ 794 794
= 26623 1
+ 5 794
= 26626 25
spec 56 5 4778
refl 28687
law 28690
subst 28688 794 5 28689 28691
+ 1 26040
= 26623 28693
refl 28685
law 28695
subst 28694 794 5 28689 28696
subst 28686 28687 28412 28692 28697
spec 24557 5 24558
subst 28684 28685 28412 28698 28699
* 1 17
= 25238 28701
refl 4281
law 28703
subst 28702 792 19230 19252 28704
subst 28682 28683 28412 28700 28705
refl 4282
law 28707
subst 28681 4281 28412 28706 28708
subst 28674 28675 28593 28680 28709
subst 28674 28593 28415 28639 28710
refl 28399
law 28712
subst 28673 4282 28415 28711 28713
subst 28402 28667 28575 28672 28714
subst 28402 28575 28418 28666 28715
subst 28402 28418 28403 28574 28716
subst 28402 28403 17 28411 28717
= 4604 21140
refl 21016
law 28720
subst 28719 112 4282 4778 28721
subst 28398 28399 17 28718 28722
intro 28723
= 1374 25116
imp 28725 89
all 28726
imp 28727 89
+ 25121 364
= 17 28729
imp 28730 89
all 28731
imp 28732 89
imp 28733 89
imp 28728 28734
imp 28735 89
imp 28736 89
imp 25114 28737
imp 28738 89
imp 28739 89
imp 808 28740
imp 28741 89
imp 28742 89
all 28743
imp 28744 89
imp 28745 89
all 28746
imp 28747 89
= 562 20664
imp 28749 89
all 28750
imp 28751 89
+ 20669 127
= 17 28753
imp 28754 89
all 28755
imp 28756 89
imp 28757 89
imp 28752 28758
imp 28759 89
imp 28760 89
imp 20661 28761
imp 28762 89
imp 28763 89
imp 808 28764
imp 28765 89
imp 28766 89
all 28767
imp 28768 89
imp 28769 89
all 28770
imp 28771 89
= 169 21263
imp 28773 89
all 28774
imp 28775 89
imp 28776 4335
all 28777
all 28778
* 21221 5
s 28780
= 665 28781
imp 28782 89
all 28783
imp 28784 89
* 1 28781
+ 28786 112
= 17 28787
imp 28788 89
all 28789
imp 28790 89
imp 28791 89
imp 28785 28792
imp 28793 89
imp 28794 89
imp 28779 28795
imp 28796 89
imp 28797 89
imp 808 28798
imp 28799 89
imp 28800 89
all 28801
imp 28802 89
imp 28803 89
all 28804
imp 28805 89
imp 28806 25081
imp 28772 28807
= 169 21340
imp 28809 89
all 28810
imp 28811 89
imp 28812 4335
all 28813
all 28814
* 20899 5
s 28816
= 562 28817
imp 28818 89
all 28819
imp 28820 89
* 1 28817
+ 28822 127
= 17 28823
imp 28824 89
all 28825
imp 28826 89
imp 28827 89
imp 28821 28828
imp 28829 89
imp 28830 89
imp 28815 28831
imp 28832 89
imp 28833 89
imp 808 28834
imp 28835 89
imp 28836 89
all 28837
imp 28838 89
imp 28839 89
all 28840
imp 28841 89
= 169 21341
imp 28843 89
all 28844
imp 28845 89
imp 28846 4335
all 28847
all 28848
* 21174 5
s 28850
= 665 28851
imp 28852 89
all 28853
imp 28854 89
* 1 28851
+ 28856 112
= 17 28857
imp 28858 89
all 28859
imp 28860 89
imp 28861 89
imp 28855 28862
imp 28863 89
imp 28864 89
imp 28849 28865
imp 28866 89
imp 28867 89
imp 808 28868
imp 28869 89
imp 28870 89
all 28871
imp 28872 89
imp 28873 89
all 28874
imp 28875 89
imp 28876 25081
imp 28842 28877
all 28878
spec 25162 4604 25163
spec 28879 1 28880
spec 28808 17 28881
mp 20593 28882 4778
= 1619 24325
imp 28884 89
all 28885
imp 28886 89
+ 24330 512
= 17 28888
imp 28889 89
all 28890
imp 28891 89
imp 28892 89
imp 28887 28893
imp 28894 89
imp 28895 89
imp 24323 28896
imp 28897 89
imp 28898 89
imp 808 28899
imp 28900 89
imp 28901 89
all 28902
imp 28903 89
imp 28904 89
all 28905
imp 28906 89
subst 28907 21422 4605 21539 4778
mp 28748 28883 28908
mp 28397 28724 28909
intro 28910
imp 4266 18587
imp 28912 89
imp 28913 89
imp 3573 28914
imp 28915 89
imp 28916 89
all 28917
imp 28918 89
imp 28919 89
all 28920
imp 28921 89
imp 28922 89
all 28923
imp 28924 89
imp 4266 3833
imp 28926 89
imp 28927 89
imp 3573 28928
imp 28929 89
imp 28930 89
all 28931
imp 28932 89
imp 28933 89
all 28934
imp 28935 89
imp 28936 89
all 28937
imp 28938 89
= 1 28400
imp 28939 28940
spec 4285 5 4778
spec 28941 112 28942
mp 28925 28943 4778
mp 28396 28911 28944
intro 28945
imp 4300 4183
imp 28947 89
imp 28948 89
imp 3573 28949
imp 28950 89
imp 28951 89
all 28952
imp 28953 89
imp 28954 89
all 28955
imp 28956 89
imp 28957 89
all 28958
imp 28959 89
imp 4300 18712
imp 28961 89
imp 28962 89
imp 3573 28963
imp 28964 89
imp 28965 89
all 28966
imp 28967 89
imp 28968 89
all 28969
imp 28970 89
imp 28971 89
all 28972
imp 28973 89
imp 20689 20634
imp 28974 28975
imp 4300 17297
imp 28977 89
imp 28978 89
imp 3573 28979
imp 28980 89
imp 28981 89
all 28982
imp 28983 89
imp 28984 89
all 28985
imp 28986 89
imp 28987 89
all 28988
imp 28989 89
= 665 28817
imp 28991 89
all 28992
imp 28993 89
+ 28822 112
= 17 28995
imp 28996 89
all 28997
imp 28998 89
imp 28999 89
imp 28994 29000
imp 29001 89
imp 29002 89
imp 28815 29003
imp 29004 89
imp 29005 89
imp 808 29006
imp 29007 89
imp 29008 89
all 29009
imp 29010 89
imp 29011 89
all 29012
imp 29013 89
imp 29014 4369
imp 28990 29015
all 29016
spec 29017 5 4778
spec 28976 1 29018
mp 28960 29019 4778
mp 20593 29020 4778
mp 4369 28946 29021
mp 28395 4778 29022
intro 29023
gen 29024
mp 28393 28394 29025
intro 29026
dne 29027
intro 29028
mp 28297 4778 4778
intro 29030
intro 29031
mp 28299 4778 29032
intro 29033
dne 29034
mp 28297 29029 29035
intro 29036
mp 28283 4778 4778
intro 29038
intro 29039
mp 28299 4778 29040
intro 29041
dne 29042
mp 28283 29037 29043
intro 29044
mp 28300 29045 4778
mp 28391 4778 29046
intro 29047
gen 29048
mp 28302 28390 29049
intro 29050
dne 29051
intro 29052
intro 29053
gen 29054
gen 29055
intro 29056
gen 29057
mp 28143 28269 29058
mp 4374 28088 29059
intro 29060
imp 4266 3790
imp 29062 89
imp 29063 89
imp 3573 29064
imp 29065 89
imp 29066 89
all 29067
imp 29068 89
imp 29069 89
all 29070
imp 29071 89
imp 29072 89
all 29073
imp 29074 89
* 792 6
+ 29076 1204
= 1 29077
imp 29075 29078
all 29079
imp 4285 29080
all 29081
imp 4266 3703
imp 29083 89
imp 29084 89
imp 3573 29085
imp 29086 89
imp 29087 89
all 29088
imp 29089 89
imp 29090 89
all 29091
imp 29092 89
imp 29093 89
all 29094
imp 29095 89
* 792 0
+ 29097 1204
= 1 29098
imp 29096 29099
all 29100
ind 4285
+ 51 792
= 29103 1
= 29098 1
= 29098 21140
= 29097 1
* 19230 0
mul0 19230
law 29109
* 1 0
= 29097 29111
refl 29097
law 29113
subst 29112 792 19230 19252 29114
subst 29107 29108 0 29110 29115
refl 29098
law 29117
subst 29106 29097 0 29116 29118
subst 29105 20020 20744 20749 29119
subst 29105 20744 20711 20745 29120
subst 29099 29098 20711 29121 29118
= 29103 216
refl 29103
law 29124
subst 29123 792 19230 19252 29125
subst 29104 20711 29098 29122 29126
imp 4234 3744
imp 29128 89
imp 29129 89
imp 3573 29130
imp 29131 89
imp 29132 89
all 29133
imp 29134 89
imp 29135 89
all 29136
imp 29137 89
imp 29138 89
all 29139
imp 29140 89
= 1 29103
imp 29141 29142
spec 4252 51 4778
spec 29143 1 29144
imp 29096 29141
spec 3760 51 4778
spec 29146 1 29147
mp 29096 29148 4778
mp 29141 29145 29149
subst 104 29103 29098 29127 29150
intro 29151
gen 29152
mp 29101 29102 29153
imp 4234 3887
imp 29155 89
imp 29156 89
imp 3573 29157
imp 29158 89
imp 29159 89
all 29160
imp 29161 89
imp 29162 89
all 29163
imp 29164 89
imp 29165 89
all 29166
imp 29167 89
imp 29168 89
imp 28939 29169
imp 29170 89
imp 29171 89
all 29172
imp 4266 4004
imp 29174 89
imp 29175 89
imp 3573 29176
imp 29177 89
imp 29178 89
all 29179
imp 29180 89
imp 29181 89
all 29182
imp 29183 89
imp 29184 89
all 29185
imp 29186 89
imp 4266 4140
imp 29188 89
imp 29189 89
imp 3573 29190
imp 29191 89
imp 29192 89
all 29193
imp 29194 89
imp 29195 89
all 29196
imp 29197 89
imp 29198 89
all 29199
imp 29200 89
imp 29201 29169
imp 29202 89
imp 29203 89
all 29204
imp 29205 89
imp 29187 29206
imp 29173 89
imp 29075 29208
all 29209
spec 3910 51 4778
spec 29210 5 29211
spec 29207 1 29212
mp 29075 29213 4778
* 792 168
+ 29215 1204
= 5 29216
= 4249 1
+ 28400 792
+ 25244 1204
+ 29220 792
= 29221 1
+ 51 28578
+ 51 29223
* 792 222
+ 29225 1204
= 1 29226
= 29226 1
+ 51 25370
+ 51 29229
+ 29230 20711
= 29231 1
+ 29229 20711
+ 51 29233
= 29234 216
= 29233 1
+ 25370 20711
+ 51 29237
= 29238 216
= 29237 1
+ 112 21021
= 29241 1
+ 112 20181
+ 51 29243
= 29244 216
= 29243 1
+ 112 20180
+ 51 29247
= 29248 216
spec 21098 17 21104
refl 28611
law 29251
subst 29249 28610 28576 29250 29252
spec 21098 21012 21104
subst 29246 28611 28577 29253 29254
refl 28605
law 29256
subst 29245 28604 28577 29255 29257
spec 21098 21013 21104
subst 29242 28605 28578 29258 29259
+ 112 21090
= 29261 113
refl 28625
law 29263
subst 29262 21089 21014 21111 29264
spec 25373 20711 25379
subst 29240 28625 28600 29265 29266
subst 29240 28600 28578 29260 29267
refl 28596
law 29269
subst 29239 28595 28578 29268 29270
+ 29229 1
+ 51 25371
= 29272 29273
spec 12594 25368 12595
spec 29274 20711 29275
subst 29236 28596 29223 29271 29276
refl 28590
law 29278
subst 29235 28589 29223 29277 29279
+ 29230 1
+ 51 29272
= 29281 29282
spec 12594 28576 12595
spec 29283 20711 29284
subst 29232 28590 29224 29280 29285
+ 28577 1204
+ 29230 1204
= 29288 29281
refl 29287
law 29290
subst 29289 1204 20711 20742 29291
= 29226 21140
= 29225 1
* 19230 21012
* 19230 20180
= 29296 1
+ 21012 21012
+ 20180 20180
= 29299 1
spec 21047 21012 21048
subst 29300 28611 28577 29253 29301
+ 26034 26034
+ 20331 20331
= 29304 1
+ 21012 26034
+ 20180 20331
= 29307 21045
refl 29306
law 29309
subst 29308 26034 21012 26056 29310
= 29304 26060
refl 29303
law 29313
subst 29312 26034 21012 26056 29314
subst 29305 29306 29298 29311 29315
spec 24557 21012 24558
subst 29297 29303 29298 29316 29317
subst 29297 29298 28577 29302 29318
* 19230 168
* 19230 222
= 29321 24555
refl 29320
law 29323
subst 29322 168 21012 21159 29324
* 1 222
= 29225 29326
refl 29215
law 29328
subst 29327 792 19230 19252 29329
subst 29294 29320 29295 29325 29330
subst 29294 29295 28577 29319 29331
refl 29216
law 29333
subst 29293 29215 28577 29332 29334
subst 29228 29287 28583 29292 29335
subst 29228 28583 29224 29286 29336
subst 29227 29216 29224 29337 29334
+ 28578 19230
+ 51 29230
+ 29340 19230
= 29341 1
+ 28577 19230
+ 51 29343
+ 29230 19230
+ 51 29345
= 29346 216
= 29345 1
+ 28576 19230
+ 51 29349
+ 29229 19230
+ 51 29351
= 29352 216
= 29351 1
+ 25368 19230
+ 51 29355
+ 25370 19230
+ 51 29357
= 29358 216
= 29357 1
+ 17 21092
+ 112 20490
= 29362 113
refl 29361
law 29364
subst 29363 21092 21013 21106 29365
spec 25373 19230 25379
subst 29360 29361 28604 29366 29367
subst 29360 28604 28577 29255 29368
refl 29356
law 29370
subst 29359 29355 28577 29369 29371
spec 29274 19230 29275
subst 29354 29356 28578 29372 29373
refl 29350
law 29375
subst 29353 29349 28578 29374 29376
spec 29283 19230 29284
subst 29348 29350 29223 29377 29378
refl 29344
law 29380
subst 29347 29343 29223 29379 29381
+ 29340 1
+ 51 29281
= 29383 29384
spec 12594 28577 12595
spec 29385 19230 29386
subst 29342 29344 29224 29382 29387
+ 28578 792
+ 29340 792
= 29390 29383
refl 29389
law 29392
subst 29391 792 19230 19252 29393
= 29221 26601
= 29220 1
+ 25370 1204
= 29397 25371
refl 28676
law 29399
subst 29398 1204 20711 20742 29400
= 29220 21140
refl 28400
law 29403
subst 29402 25238 25368 26643 29404
subst 29396 28676 28595 29401 29405
subst 29396 28595 28578 29268 29406
refl 29219
law 29408
subst 29395 28400 28578 29407 29409
subst 29222 29389 29339 29394 29410
subst 29222 29339 29224 29388 29411
subst 29222 29224 29216 29338 29412
= 4249 26601
= 1 29220
imp 29201 29415
spec 29416 1 4778
mp 28939 29417 4778
refl 26601
law 29419
subst 29414 1 28400 29418 29420
subst 29218 29219 29216 29413 29421
spec 4252 1 4778
spec 4251 5 29423
mp 29168 29424 4778
subst 18247 26601 29216 29422 29425
intro 29426
mp 29168 4778 4778
intro 29428
intro 29429
mp 29170 4778 29430
intro 29431
dne 29432
mp 29168 29427 29433
intro 29434
mp 28939 4778 4778
intro 29436
intro 29437
mp 29170 4778 29438
intro 29439
dne 29440
mp 28939 29435 29441
intro 29442
mp 29171 29443 4778
mp 29217 4778 29444
intro 29445
gen 29446
mp 29173 29214 29447
intro 29448
dne 29449
intro 29450
gen 29451
intro 29452
gen 29453
mp 29082 29154 29454
mp 4286 29061 29455
intro 29456
imp 4234 3790
imp 29458 89
imp 29459 89
imp 3573 29460
imp 29461 89
imp 29462 89
all 29463
imp 29464 89
imp 29465 89
all 29466
imp 29467 89
imp 29468 89
all 29469
imp 29470 89
+ 6 792
= 1 29472
imp 29471 29473
all 29474
imp 4252 29475
all 29476
imp 4234 3703
imp 29478 89
imp 29479 89
imp 3573 29480
imp 29481 89
imp 29482 89
all 29483
imp 29484 89
imp 29485 89
all 29486
imp 29487 89
imp 29488 89
all 29489
imp 29490 89
= 1 24186
imp 29491 29492
all 29493
ind 4252
= 792 1
subst 29492 24186 19230 24942 24940
subst 29496 19230 24186 29497 19252
imp 3658 3744
imp 29499 89
imp 29500 89
imp 3573 29501
imp 29502 89
imp 29503 89
all 29504
imp 29505 89
imp 29506 89
all 29507
imp 29508 89
imp 29509 89
all 29510
imp 29511 89
imp 29512 24826
spec 3674 51 4778
spec 29513 1 29514
imp 29491 29512
spec 3760 0 4778
spec 29516 1 29517
mp 29491 29518 4778
mp 29512 29515 29519
subst 104 792 24186 29498 29520
intro 29521
gen 29522
mp 29494 29495 29523
imp 4234 3833
imp 29525 89
imp 29526 89
imp 3573 29527
imp 29528 89
imp 29529 89
all 29530
imp 29531 89
imp 29532 89
all 29533
imp 29534 89
imp 29535 89
all 29536
imp 29537 89
imp 3658 3887
imp 29539 89
imp 29540 89
imp 3573 29541
imp 29542 89
imp 29543 89
all 29544
imp 29545 89
imp 29546 89
all 29547
imp 29548 89
imp 29549 89
all 29550
imp 29551 89
imp 29552 89
imp 29538 29553
imp 29554 89
imp 29555 89
all 29556
imp 4234 4004
imp 29558 89
imp 29559 89
imp 3573 29560
imp 29561 89
imp 29562 89
all 29563
imp 29564 89
imp 29565 89
all 29566
imp 29567 89
imp 29568 89
all 29569
imp 29570 89
imp 4234 4140
imp 29572 89
imp 29573 89
imp 3573 29574
imp 29575 89
imp 29576 89
all 29577
imp 29578 89
imp 29579 89
all 29580
imp 29581 89
imp 29582 89
all 29583
imp 29584 89
imp 29585 29553
imp 29586 89
imp 29587 89
all 29588
imp 29589 89
imp 29571 29590
imp 29557 89
imp 29471 29592
all 29593
spec 3910 0 4778
spec 29594 5 29595
spec 29591 1 29596
mp 29471 29597 4778
= 5 24140
= 6 1
s 4633
s 20162
= 29602 1
= 1 24972
subst 29604 24140 21014 27102 27099
s 21013
= 1 21026
+ 21013 0
s 29608
+ 20181 0
s 29610
= 29611 193
add0 21013
law 29613
refl 29609
law 29615
subst 29612 29608 21013 29614 29616
addS 21013 0
law 29618
subst 21029 29609 29606 29617 29619
refl 21024
law 29621
subst 29607 21024 29606 29620 29622
= 29602 193
refl 29601
law 29625
subst 29624 4633 21013 26102 29626
subst 29603 29606 21024 29623 29627
subst 29603 21024 21014 21059 29628
subst 29603 21014 24140 29605 29629
= 1 20162
imp 29585 29631
spec 29632 1 4778
mp 29538 29633 4778
refl 193
law 29635
subst 1738 1 4633 29634 29636
subst 29600 29601 24140 29630 29637
spec 3674 1 4778
spec 3673 5 29639
mp 29552 29640 4778
subst 18247 193 24140 29638 29641
intro 29642
mp 29552 4778 4778
intro 29644
intro 29645
mp 29554 4778 29646
intro 29647
dne 29648
mp 29552 29643 29649
intro 29650
mp 29538 4778 4778
intro 29652
intro 29653
mp 29554 4778 29654
intro 29655
dne 29656
mp 29538 29651 29657
intro 29658
mp 29555 29659 4778
mp 29599 4778 29660
intro 29661
gen 29662
mp 29557 29598 29663
intro 29664
dne 29665
intro 29666
gen 29667
intro 29668
gen 29669
mp 29477 29524 29670
mp 4253 29457 29671
intro 29672
imp 3818 4200
imp 29674 89
imp 29675 89
imp 3573 29676
imp 29677 89
imp 29678 89
all 29679
imp 29680 89
imp 29681 89
all 29682
imp 29683 89
imp 29684 89
all 29685
imp 29686 89
imp 29687 186
imp 4197 29688
imp 16394 29689
all 29690
all 29691
all 29692
imp 4220 29693
all 29694
= 665 0
imp 29696 89
all 29697
imp 29698 89
imp 3588 4377
imp 29700 89
imp 29701 89
imp 3573 29702
imp 29703 89
imp 29704 89
all 29705
imp 29706 89
imp 29707 89
all 29708
imp 29709 89
imp 29710 89
all 29711
imp 29712 89
imp 18262 186
imp 29713 29714
imp 29699 29715
all 29716
all 29717
all 29718
ind 4220
= 665 112
imp 29721 89
all 29722
imp 29723 89
spec 181 17 4778
= 2 112
imp 29726 89
all 29727
imp 29728 89
imp 97 18913
imp 3915 29730
spec 18963 0 18964
spec 29731 17 29732
mp 29699 29733 4778
spec 97 17 4778
mp 29729 29734 29735
mp 29724 29725 29736
intro 29737
dne 29738
intro 29739
intro 29740
intro 29741
gen 29742
gen 29743
gen 29744
mp 29719 29720 29745
= 17 112
imp 29747 89
imp 4111 16862
imp 29749 89
imp 29750 89
imp 3573 29751
imp 29752 89
imp 29753 89
all 29754
imp 29755 89
imp 29756 89
all 29757
imp 29758 89
imp 29759 89
all 29760
imp 29761 89
imp 29762 89
all 29763
spec 22245 127 22246
spec 18952 5 18965
= 1374 512
imp 29767 89
all 29768
imp 29769 89
imp 4111 18984
imp 29771 89
imp 29772 89
imp 3573 29773
imp 29774 89
imp 29775 89
all 29776
imp 29777 89
imp 29778 89
all 29779
imp 29780 89
imp 29781 89
all 29782
imp 29783 89
imp 4496 17256
imp 29785 89
imp 29786 89
imp 3573 29787
imp 29788 89
imp 29789 89
all 29790
imp 29791 89
imp 29792 89
all 29793
imp 29794 89
imp 29795 89
all 29796
imp 29797 89
imp 29798 18913
imp 29784 29799
imp 29770 29800
= 1619 519
imp 29802 89
all 29803
imp 29804 89
imp 4496 19443
imp 29806 89
imp 29807 89
imp 3573 29808
imp 29809 89
imp 29810 89
all 29811
imp 29812 89
imp 29813 89
all 29814
imp 29815 89
imp 29816 89
all 29817
imp 29818 89
imp 4540 17381
imp 29820 89
imp 29821 89
imp 3573 29822
imp 29823 89
imp 29824 89
all 29825
imp 29826 89
imp 29827 89
all 29828
imp 29829 89
imp 29830 89
all 29831
imp 29832 89
imp 29833 186
imp 29819 29834
imp 29805 29835
all 29836
= 665 690
imp 29838 89
all 29839
imp 29840 89
imp 16457 19091
imp 29842 89
imp 29843 89
imp 3573 29844
imp 29845 89
imp 29846 89
all 29847
imp 29848 89
imp 29849 89
all 29850
imp 29851 89
imp 29852 89
all 29853
imp 29854 89
imp 29855 186
imp 27822 29856
imp 29841 29857
all 29858
all 29859
spec 29860 112 4778
spec 29837 17 29861
spec 29801 1 29862
mp 1233 29863 4778
mp 27874 29864 4778
mp 29762 29865 4778
mp 16701 29766 29866
imp 186 108
imp 16695 29868
spec 125 1 4778
spec 124 193 29870
spec 29869 5 29871
spec 102 1 4778
mp 102 29872 29873
imp 7073 20639
imp 29875 89
imp 29876 89
imp 3573 29877
imp 29878 89
imp 29879 89
all 29880
imp 29881 89
imp 29882 89
all 29883
imp 29884 89
imp 29885 89
all 29886
imp 29887 89
imp 7459 17256
imp 29889 89
imp 29890 89
imp 3573 29891
imp 29892 89
imp 29893 89
all 29894
imp 29895 89
imp 29896 89
all 29897
imp 29898 89
imp 29899 89
all 29900
imp 29901 89
imp 29902 186
imp 27753 29903
imp 4540 19443
imp 29905 89
imp 29906 89
imp 3573 29907
imp 29908 89
imp 29909 89
all 29910
imp 29911 89
imp 29912 89
all 29913
imp 29914 89
imp 29915 89
all 29916
imp 29917 89
imp 7503 17381
imp 29919 89
imp 29920 89
imp 3573 29921
imp 29922 89
imp 29923 89
all 29924
imp 29925 89
imp 29926 89
all 29927
imp 29928 89
imp 29929 89
all 29930
imp 29931 89
imp 29932 186
imp 29918 29933
all 29934
imp 18540 186
imp 27992 29936
all 29937
all 29938
spec 4167 127 4778
spec 29939 364 29940
spec 29935 1 29941
spec 29904 5 29942
mp 29762 29943 4778
mp 29888 29944 4778
mp 379 29874 29945
mp 204 29867 29946
mp 787 4778 29947
intro 29948
gen 29949
mp 29764 29765 29950
intro 29951
dne 29952
intro 29953
= 113 127
imp 29955 89
all 29956
imp 29957 89
imp 1721 18913
imp 635 29959
spec 210 17 4778
spec 29960 112 29961
= 562 6
imp 29963 89
all 29964
imp 29965 89
imp 29966 635
spec 306 17 4778
spec 29967 112 29968
mp 16394 29969 4778
mp 29958 29962 29970
mp 29748 29971 4778
mp 4098 29954 29972
mp 186 4778 29973
intro 29974
imp 7073 16862
imp 29976 89
imp 29977 89
imp 3573 29978
imp 29979 89
imp 29980 89
all 29981
imp 29982 89
imp 29983 89
all 29984
imp 29985 89
imp 29986 89
all 29987
imp 29988 89
imp 29989 16701
imp 27722 29990
all 29904
imp 18461 186
imp 4554 29993
all 29994
all 29995
spec 4167 112 4778
spec 29996 127 29997
spec 29992 5 29998
spec 29991 1 29999
subst 27910 17 112 4778 4778
mp 4427 30000 30001
mp 29687 30002 4778
mp 186 4778 30003
intro 30004
mp 29748 29975 30005
intro 30006
dne 30007
intro 30008
intro 30009
intro 30010
gen 30011
gen 30012
gen 30013
intro 30014
gen 30015
mp 29695 29746 30016
gen 30017
mp 4222 29673 30018
intro 30019
= 27289 3575
imp 30021 89
all 30022
imp 30023 89
+ 3580 3805
= 112 30025
imp 30026 89
all 30027
imp 30028 89
imp 30029 89
imp 30024 30030
imp 30031 89
imp 30032 3833
imp 30033 89
imp 30034 89
imp 3573 30035
imp 30036 89
imp 30037 89
all 30038
imp 30039 89
imp 30040 89
all 30041
imp 30042 89
imp 30043 89
all 30044
imp 30045 89
imp 30046 186
imp 3975 30047
all 30048
all 30049
all 30050
imp 4167 30051
all 30052
imp 29538 186
imp 18226 30054
all 30055
all 30056
all 30057
ind 4167
subst 18703 5 168 18271 18705
subst 5714 168 21012 21159 6803
s 12548
+ 30062 1
= 30063 5
imp 30064 89
all 30065
imp 30066 89
imp 29585 30067
s 21012
+ 30069 1
= 30070 5
imp 30071 89
all 30072
imp 30073 89
imp 4248 30074
all 30075
spec 4073 51 4778
spec 30076 17 30077
spec 30068 1 30078
mp 29538 30079 4778
subst 379 21012 168 30061 30080
subst 379 168 5 30060 30081
intro 30082
intro 30083
gen 30084
gen 30085
gen 30086
mp 30058 30059 30087
imp 30032 4004
imp 30089 89
imp 30090 89
imp 3573 30091
imp 30092 89
imp 30093 89
all 30094
imp 30095 89
imp 30096 89
all 30097
imp 30098 89
imp 30099 89
all 30100
imp 30101 89
imp 30102 186
imp 18292 30103
all 30104
all 30105
imp 30050 30106
all 30107
= 27211 3575
imp 30109 89
all 30110
imp 30111 89
+ 3580 3762
= 112 30113
imp 30114 89
all 30115
imp 30116 89
imp 30117 89
imp 30112 30118
imp 30119 89
imp 30120 3703
imp 30121 89
imp 30122 89
imp 3573 30123
imp 30124 89
imp 30125 89
all 30126
imp 30127 89
imp 30128 89
all 30129
imp 30130 89
imp 30131 89
all 30132
imp 30133 89
imp 30134 186
imp 7042 30135
all 30136
all 30137
ind 30050
imp 3775 3744
imp 30140 89
imp 30141 89
imp 3573 30142
imp 30143 89
imp 30144 89
all 30145
imp 30146 89
imp 30147 89
all 30148
imp 30149 89
imp 30150 89
all 30151
imp 30152 89
imp 3818 3744
imp 30154 89
imp 30155 89
imp 3573 30156
imp 30157 89
imp 30158 89
all 30159
imp 30160 89
imp 30161 89
all 30162
imp 30163 89
imp 30164 89
all 30165
imp 30166 89
imp 30167 16701
imp 16053 30168
imp 7073 3744
imp 30170 89
imp 30171 89
imp 3573 30172
imp 30173 89
imp 30174 89
all 30175
imp 30176 89
imp 30177 89
all 30178
imp 30179 89
imp 30180 89
all 30181
imp 30182 89
imp 30183 186
imp 18333 30184
all 30185
imp 7459 3833
imp 30187 89
imp 30188 89
imp 3573 30189
imp 30190 89
imp 30191 89
all 30192
imp 30193 89
imp 30194 89
all 30195
imp 30196 89
imp 30197 89
all 30198
imp 30199 89
imp 30200 186
imp 18364 30201
all 30202
all 30203
spec 30204 51 4778
spec 30186 5 30205
spec 30169 1 30206
mp 16036 30207 18403
imp 30032 3703
imp 30209 89
imp 30210 89
imp 3573 30211
imp 30212 89
imp 30213 89
all 30214
imp 30215 89
imp 30216 89
all 30217
imp 30218 89
imp 30219 89
all 30220
imp 30221 89
imp 30222 30167
spec 3760 168 4778
spec 30223 1 30224
mp 30134 30225 4778
mp 30153 30208 30226
intro 30227
intro 30228
gen 30229
gen 30230
mp 30138 30139 30231
= 27366 3575
imp 30233 89
all 30234
imp 30235 89
+ 3580 7261
= 112 30237
imp 30238 89
all 30239
imp 30240 89
imp 30241 89
imp 30236 30242
imp 30243 89
imp 30244 4200
imp 30245 89
imp 30246 89
imp 3573 30247
imp 30248 89
imp 30249 89
all 30250
imp 30251 89
imp 30252 89
all 30253
imp 30254 89
imp 30255 89
all 30256
imp 30257 89
imp 7459 16790
imp 30259 89
imp 30260 89
imp 3573 30261
imp 30262 89
imp 30263 89
all 30264
imp 30265 89
imp 30266 89
all 30267
imp 30268 89
imp 30269 89
all 30270
imp 30271 89
imp 30272 89
imp 30258 30273
imp 30274 89
imp 30275 89
all 30276
= 27328 3575
imp 30278 89
all 30279
imp 30280 89
+ 3580 7060
= 112 30282
imp 30283 89
all 30284
imp 30285 89
imp 30286 89
imp 30281 30287
imp 30288 89
imp 30289 9736
imp 30290 89
imp 30291 89
imp 3573 30292
imp 30293 89
imp 30294 89
all 30295
imp 30296 89
imp 30297 89
all 30298
imp 30299 89
imp 30300 89
all 30301
imp 30302 89
imp 30244 18115
imp 30304 89
imp 30305 89
imp 3573 30306
imp 30307 89
imp 30308 89
all 30309
imp 30310 89
imp 30311 89
all 30312
imp 30313 89
imp 30314 89
all 30315
imp 30316 89
= 27405 3575
imp 30318 89
all 30319
imp 30320 89
+ 3580 7490
= 112 30322
imp 30323 89
all 30324
imp 30325 89
imp 30326 89
imp 30321 30327
imp 30328 89
imp 30329 16862
imp 30330 89
imp 30331 89
imp 3573 30332
imp 30333 89
imp 30334 89
all 30335
imp 30336 89
imp 30337 89
all 30338
imp 30339 89
imp 30340 89
all 30341
imp 30342 89
imp 7503 3887
imp 30344 89
imp 30345 89
imp 3573 30346
imp 30347 89
imp 30348 89
all 30349
imp 30350 89
imp 30351 89
all 30352
imp 30353 89
imp 30354 89
all 30355
imp 30356 89
imp 30357 89
imp 30343 30358
imp 30359 89
imp 30360 89
all 30361
imp 30362 89
imp 30317 30363
imp 30329 3790
imp 30365 89
imp 30366 89
imp 3573 30367
imp 30368 89
imp 30369 89
all 30370
imp 30371 89
imp 30372 89
all 30373
imp 30374 89
imp 30375 89
all 30376
imp 30377 89
imp 18981 3833
imp 30379 89
imp 30380 89
imp 3573 30381
imp 30382 89
imp 30383 89
all 30384
imp 30385 89
imp 30386 89
all 30387
imp 30388 89
imp 30389 89
all 30390
imp 30391 89
imp 9836 3887
imp 30393 89
imp 30394 89
imp 3573 30395
imp 30396 89
imp 30397 89
all 30398
imp 30399 89
imp 30400 89
all 30401
imp 30402 89
imp 30403 89
all 30404
imp 30405 89
imp 30406 89
imp 30392 30407
imp 30408 89
imp 30409 89
all 30410
imp 30411 89
imp 30378 30412
all 30413
spec 3910 561 4778
spec 30414 112 30415
spec 30364 5 30416
mp 30303 30417 4778
imp 18461 89
all 30419
spec 18849 5 18850
imp 108 18917
imp 18884 30422
spec 18930 1 18931
spec 30423 112 30424
mp 18960 30425 4778
spec 29869 112 29871
mp 102 30427 29873
imp 7503 18587
imp 30429 89
imp 30430 89
imp 3573 30431
imp 30432 89
imp 30433 89
all 30434
imp 30435 89
imp 30436 89
all 30437
imp 30438 89
imp 30439 89
all 30440
imp 30441 89
imp 9836 4377
imp 30443 89
imp 30444 89
imp 3573 30445
imp 30446 89
imp 30447 89
all 30448
imp 30449 89
imp 30450 89
all 30451
imp 30452 89
imp 30453 89
all 30454
imp 30455 89
imp 30456 29936
imp 720 30457
imp 9877 4183
imp 30459 89
imp 30460 89
imp 3573 30461
imp 30462 89
imp 30463 89
all 30464
imp 30465 89
imp 30466 89
all 30467
imp 30468 89
imp 30469 89
all 30470
imp 30471 89
imp 9877 4140
imp 30473 89
imp 30474 89
imp 3573 30475
imp 30476 89
imp 30477 89
all 30478
imp 30479 89
imp 30480 89
all 30481
imp 30482 89
imp 30483 89
all 30484
imp 30485 89
imp 30486 186
imp 30472 30487
imp 18876 30488
all 30489
imp 9918 3961
imp 30491 89
imp 30492 89
imp 3573 30493
imp 30494 89
imp 30495 89
all 30496
imp 30497 89
imp 30498 89
all 30499
imp 30500 89
imp 30501 89
all 30502
imp 30503 89
imp 9918 4200
imp 30505 89
imp 30506 89
imp 3573 30507
imp 30508 89
imp 30509 89
all 30510
imp 30511 89
imp 30512 89
all 30513
imp 30514 89
imp 30515 89
all 30516
imp 30517 89
imp 30518 186
imp 30504 30519
imp 19479 30520
all 30521
all 30522
imp 10126 4140
imp 30524 89
imp 30525 89
imp 3573 30526
imp 30527 89
imp 30528 89
all 30529
imp 30530 89
imp 30531 89
all 30532
imp 30533 89
imp 30534 89
all 30535
imp 30536 89
imp 30537 186
imp 19349 30538
imp 4098 30539
all 30540
all 30541
all 30542
spec 4161 864 4778
spec 30543 5 30544
spec 30523 17 30545
spec 30490 1 30546
spec 30458 112 30547
mp 787 30548 4778
mp 18461 30549 4778
mp 30442 30550 4778
mp 15828 30428 30551
mp 363 30426 30552
intro 30553
imp 30329 20639
imp 30555 89
imp 30556 89
imp 3573 30557
imp 30558 89
imp 30559 89
all 30560
imp 30561 89
imp 30562 89
all 30563
imp 30564 89
imp 30565 89
all 30566
imp 30567 89
imp 18981 17256
imp 30569 89
imp 30570 89
imp 3573 30571
imp 30572 89
imp 30573 89
all 30574
imp 30575 89
imp 30576 89
all 30577
imp 30578 89
imp 30579 89
all 30580
imp 30581 89
imp 30582 18913
imp 21945 30583
imp 19043 186
imp 21980 30585
all 30586
spec 30587 17 4778
spec 30584 5 30588
mp 18726 30589 4778
mp 30568 30590 4778
mp 787 30554 30591
intro 30592
imp 9836 4140
imp 30594 89
imp 30595 89
imp 3573 30596
imp 30597 89
imp 30598 89
all 30599
imp 30600 89
imp 30601 89
all 30602
imp 30603 89
imp 30604 89
all 30605
imp 30606 89
imp 30607 18917
imp 21636 30608
imp 9877 4200
imp 30610 89
imp 30611 89
imp 3573 30612
imp 30613 89
imp 30614 89
all 30615
imp 30616 89
imp 30617 89
all 30618
imp 30619 89
imp 30620 89
all 30621
imp 30622 89
imp 30623 186
imp 21666 30624
all 30625
imp 9918 3833
imp 30627 89
imp 30628 89
imp 3573 30629
imp 30630 89
imp 30631 89
all 30632
imp 30633 89
imp 30634 89
all 30635
imp 30636 89
imp 30637 89
all 30638
imp 30639 89
imp 30640 186
imp 21712 30641
all 30642
all 30643
spec 30644 17 4778
spec 30626 127 30645
spec 30609 1 30646
mp 18618 30647 4778
mp 18461 30648 4778
mp 18960 30593 30649
mp 18876 4778 30650
intro 30651
gen 30652
mp 30420 30421 30653
intro 30654
dne 30655
intro 30656
mp 30272 4778 4778
intro 30658
intro 30659
mp 30274 4778 30660
intro 30661
dne 30662
mp 30272 30657 30663
intro 30664
mp 30258 4778 4778
intro 30666
intro 30667
mp 30274 4778 30668
intro 30669
dne 30670
mp 30258 30665 30671
intro 30672
mp 30275 30673 4778
mp 720 4778 30674
intro 30675
gen 30676
mp 30277 30418 30677
intro 30678
dne 30679
intro 30680
mp 16804 30681 18767
intro 30682
mp 16787 30683 18775
intro 30684
mp 16807 30685 4778
mp 787 4778 30686
intro 30687
gen 30688
mp 16809 18487 30689
intro 30690
dne 30691
intro 30692
intro 30693
gen 30694
gen 30695
intro 30696
gen 30697
mp 30108 30232 30698
intro 30699
gen 30700
mp 30053 30088 30701
mp 4168 30020 30702
intro 30703
imp 4111 18050
imp 30705 89
imp 30706 89
imp 3573 30707
imp 30708 89
imp 30709 89
all 30710
imp 30711 89
imp 30712 89
all 30713
imp 30714 89
imp 30715 89
all 30716
imp 30717 89
imp 30718 186
imp 4125 30719
imp 16394 30720
all 30721
all 30722
all 30723
imp 4160 30724
all 30725
imp 3859 3703
imp 30727 89
imp 30728 89
imp 3573 30729
imp 30730 89
imp 30731 89
all 30732
imp 30733 89
imp 30734 89
all 30735
imp 30736 89
imp 30737 89
all 30738
imp 30739 89
imp 30740 186
imp 4043 30741
imp 29699 30742
all 30743
all 30744
all 30745
ind 4160
mp 30746 30747 29745
imp 4496 4200
imp 30749 89
imp 30750 89
imp 3573 30751
imp 30752 89
imp 30753 89
all 30754
imp 30755 89
imp 30756 89
all 30757
imp 30758 89
imp 30759 89
all 30760
imp 30761 89
imp 30762 89
all 30763
spec 18828 112 18829
imp 9824 89
imp 4540 16862
imp 30767 89
imp 30768 89
imp 3573 30769
imp 30770 89
imp 30771 89
all 30772
imp 30773 89
imp 30774 89
all 30775
imp 30776 89
imp 30777 89
all 30778
imp 30779 89
imp 30780 18913
imp 30766 30781
imp 29770 30782
imp 16457 20639
imp 30784 89
imp 30785 89
imp 3573 30786
imp 30787 89
imp 30788 89
all 30789
imp 30790 89
imp 30791 89
all 30792
imp 30793 89
imp 30794 89
all 30795
imp 30796 89
imp 16457 17256
imp 30798 89
imp 30799 89
imp 3573 30800
imp 30801 89
imp 30802 89
all 30803
imp 30804 89
imp 30805 89
all 30806
imp 30807 89
imp 30808 89
all 30809
imp 30810 89
imp 30811 186
imp 30797 30812
imp 29805 30813
all 30814
imp 17782 17381
imp 30816 89
imp 30817 89
imp 3573 30818
imp 30819 89
imp 30820 89
all 30821
imp 30822 89
imp 30823 89
all 30824
imp 30825 89
imp 30826 89
all 30827
imp 30828 89
imp 30829 186
imp 18680 30830
imp 29841 30831
all 30832
all 30833
spec 30834 112 4778
spec 30815 17 30835
spec 30783 1 30836
mp 1233 30837 4778
mp 4526 30838 4778
mp 30762 30839 4778
mp 16701 29766 30840
imp 9762 3884
imp 30842 89
imp 30843 89
imp 4496 30844
imp 30845 89
imp 30846 89
imp 3573 30847
imp 30848 89
imp 30849 89
all 30850
imp 30851 89
imp 30852 89
all 30853
imp 30854 89
imp 30855 89
all 30856
imp 30857 89
imp 9791 3619
imp 30859 89
imp 30860 89
imp 4540 30861
imp 30862 89
imp 30863 89
imp 3573 30864
imp 30865 89
imp 30866 89
all 30867
imp 30868 89
imp 30869 89
all 30870
imp 30871 89
imp 30872 89
all 30873
imp 30874 89
imp 30875 186
imp 27960 30876
imp 16457 17297
imp 30878 89
imp 30879 89
imp 3573 30880
imp 30881 89
imp 30882 89
all 30883
imp 30884 89
imp 30885 89
all 30886
imp 30887 89
imp 30888 89
all 30889
imp 30890 89
imp 16457 18887
imp 30892 89
imp 30893 89
imp 3573 30894
imp 30895 89
imp 30896 89
all 30897
imp 30898 89
imp 30899 89
all 30900
imp 30901 89
imp 30902 89
all 30903
imp 30904 89
imp 30905 186
imp 30891 30906
all 30907
imp 17782 4004
imp 30909 89
imp 30910 89
imp 3573 30911
imp 30912 89
imp 30913 89
all 30914
imp 30915 89
imp 30916 89
all 30917
imp 30918 89
imp 30919 89
all 30920
imp 30921 89
imp 30922 186
imp 18680 30923
all 30924
all 30925
spec 4093 364 4778
spec 30926 127 30927
spec 30908 1 30928
spec 30877 5 30929
mp 30762 30930 4778
mp 30858 30931 4778
mp 379 29874 30932
mp 204 30841 30933
mp 787 4778 30934
intro 30935
gen 30936
mp 30764 30765 30937
intro 30938
dne 30939
intro 30940
mp 4098 30941 29972
mp 186 4778 30942
intro 30943
imp 4496 18115
imp 30945 89
imp 30946 89
imp 3573 30947
imp 30948 89
imp 30949 89
all 30950
imp 30951 89
imp 30952 89
all 30953
imp 30954 89
imp 30955 89
all 30956
imp 30957 89
imp 30958 16701
imp 27943 30959
all 30877
imp 16457 4004
imp 30962 89
imp 30963 89
imp 3573 30964
imp 30965 89
imp 30966 89
all 30967
imp 30968 89
imp 30969 89
all 30970
imp 30971 89
imp 30972 89
all 30973
imp 30974 89
imp 30975 186
imp 27992 30976
all 30977
all 30978
spec 4093 127 4778
spec 30979 112 30980
spec 30961 5 30981
spec 30960 1 30982
subst 18501 17 112 4778 4778
mp 4391 30983 30984
mp 30718 30985 4778
subst 787 17 112 4778 30986
mp 186 4778 30987
intro 30988
mp 29748 30944 30989
intro 30990
dne 30991
intro 30992
intro 30993
intro 30994
gen 30995
gen 30996
gen 30997
intro 30998
gen 30999
mp 30726 30748 31000
gen 31001
mp 4162 30704 31002
intro 31003
imp 4018 186
imp 3975 31005
all 31006
all 31007
all 31008
imp 4093 31009
all 31010
imp 3658 4004
imp 31012 89
imp 31013 89
imp 3573 31014
imp 31015 89
imp 31016 89
all 31017
imp 31018 89
imp 31019 89
all 31020
imp 31021 89
imp 31022 89
all 31023
imp 31024 89
imp 31025 186
imp 18226 31026
all 31027
all 31028
all 31029
ind 4093
imp 3658 18050
imp 31032 89
imp 31033 89
imp 3573 31034
imp 31035 89
imp 31036 89
all 31037
imp 31038 89
imp 31039 89
all 31040
imp 31041 89
imp 31042 89
all 31043
imp 31044 89
= 1 4836
imp 31045 31046
spec 3674 168 4778
spec 31047 1 31048
mp 31025 31049 4778
subst 18248 1 816 31050 18268
= 7 888
imp 31052 89
all 31053
imp 31054 89
spec 92 816 4778
subst 31055 168 5 30060 31056
subst 16701 816 1 31051 31057
intro 31058
intro 31059
gen 31060
gen 31061
gen 31062
mp 31030 31031 31063
imp 16824 104
imp 18098 31065
imp 7503 20639
imp 31067 89
imp 31068 89
imp 3573 31069
imp 31070 89
imp 31071 89
all 31072
imp 31073 89
imp 31074 89
all 31075
imp 31076 89
imp 31077 89
all 31078
imp 31079 89
imp 16876 104
imp 31080 31081
all 31082
imp 9836 3961
imp 31084 89
imp 31085 89
imp 3573 31086
imp 31087 89
imp 31088 89
all 31089
imp 31090 89
imp 31091 89
all 31092
imp 31093 89
imp 31094 89
all 31095
imp 31096 89
imp 18540 104
imp 31097 31098
all 31099
all 31100
spec 4062 561 4778
spec 31101 112 31102
spec 31083 1 31103
spec 31066 17 31104
mp 16787 31105 4778
mp 18082 31106 4778
s 475
+ 31108 1
= 31109 17
imp 31110 89
all 31111
imp 31112 89
= 7 31108
imp 31114 89
all 31115
imp 31116 89
= 169 1169
imp 31118 89
all 31119
imp 31120 89
+ 1169 1
= 31122 5
imp 31123 89
all 31124
imp 31125 89
imp 31126 186
imp 31121 31127
s 128
spec 16704 31129 16705
spec 31128 5 31130
= 8 475
imp 31132 89
all 31133
imp 31134 89
spec 175 1 4778
spec 174 128 31136
= 20424 128
spec 31133 127 4778
= 1 475
spec 12606 1 12607
refl 128
law 31142
subst 31140 128 20424 31141 31143
mp 31138 31139 31144
intro 31145
mp 31135 31137 31146
mp 31117 31131 31147
imp 18112 31126
= 12744 5
imp 31150 89
all 31151
imp 31152 89
imp 18160 31153
all 31154
spec 4073 127 4778
spec 31155 1 31156
spec 31149 5 31157
mp 27280 31158 4778
mp 31113 31148 31159
subst 423 1 17 31107 31160
intro 31161
mp 27280 31162 27678
intro 31163
mp 16787 31164 27683
intro 31165
mp 27283 31166 4778
mp 787 4778 31167
intro 31168
gen 31169
mp 27285 27287 31170
intro 31171
dne 31172
intro 31173
intro 31174
gen 31175
gen 31176
gen 31177
intro 31178
gen 31179
mp 31011 31064 31180
mp 4094 31004 31181
intro 31182
+ 222 17
s 31184
+ 31185 1
= 31186 5
imp 31187 89
all 31188
imp 31189 89
imp 17950 31190
all 31191
all 31192
imp 4073 31193
all 31194
+ 0 17
s 31196
+ 31197 1
= 31198 5
imp 31199 89
all 31200
imp 31201 89
imp 3672 31202
all 31203
all 31204
ind 4073
+ 0 112
s 31207
+ 31208 1
= 31209 5
imp 31210 89
all 31211
imp 31212 89
= 1 168
imp 18240 31214
spec 3674 5 4778
spec 31215 1 31216
mp 3672 31217 4778
subst 18248 1 6 31218 18268
+ 0 5
s 31220
= 31221 6
= 31197 1
imp 31223 31213
spec 110 31221 4778
spec 31224 6 31225
= 168 1
= 1 21035
= 21035 1
+ 5 0
s 31230
= 21146 193
add0 5
law 31233
refl 31231
law 31235
subst 31232 31230 5 31234 31236
addS 5 0
law 31238
subst 31229 31231 6 31237 31239
refl 28543
law 31241
subst 31228 28543 6 31240 31242
subst 31227 28543 12590 28548 31243
refl 6
law 31245
subst 31214 6 12590 31244 31246
= 31197 193
spec 3 5 4778
refl 31221
law 31250
subst 31248 31220 5 31249 31251
subst 31223 6 28543 31243 31252
subst 31223 28543 12590 28548 31253
subst 31223 12590 6 31247 31254
mp 31222 31226 31255
subst 31213 6 1 31219 31256
intro 31257
gen 31258
gen 31259
mp 31205 31206 31260
+ 222 168
s 31262
+ 31263 1
= 31264 5
imp 31265 89
all 31266
imp 31267 89
imp 3804 31268
all 31269
imp 31192 31270
all 31271
+ 168 0
s 31273
+ 31274 1
= 31275 5
imp 31276 89
all 31277
imp 31278 89
imp 3717 31279
all 31280
ind 31192
+ 6 0
= 1 31273
= 31273 1
+ 12590 0
add0 12590
law 31287
+ 1 0
= 31273 31289
refl 31283
law 31291
subst 31290 6 12590 31244 31292
subst 31285 31286 12590 31288 31293
subst 31284 31283 12590 31294 31292
subst 31229 12590 31283 31295 28548
s 20420
+ 31297 1
= 31298 5
imp 31299 89
all 31300
imp 31301 89
imp 18011 31302
= 722 5
imp 31304 89
all 31305
imp 31306 89
imp 3989 31307
all 31308
spec 31309 51 4778
spec 31303 1 31310
imp 17993 18011
spec 3760 5 4778
spec 31312 1 31313
mp 3717 31314 4778
mp 3758 31311 31315
subst 379 28543 31283 31296 31316
intro 31317
gen 31318
mp 31281 31282 31319
imp 27285 89
imp 4018 31321
imp 7073 3790
imp 31323 89
imp 31324 89
imp 3573 31325
imp 31326 89
imp 31327 89
all 31328
imp 31329 89
imp 31330 89
all 31331
imp 31332 89
imp 31333 89
all 31334
imp 31335 89
imp 30200 18427
imp 31337 89
imp 31338 89
all 31339
imp 31340 89
imp 31336 31341
all 31342
spec 3910 17 4778
spec 31343 5 31344
spec 31322 1 31345
mp 3804 31346 4778
+ 561 222
s 31348
+ 31349 1
= 31350 17
imp 31351 89
all 31352
imp 31353 89
s 25374
+ 31355 1
= 31356 17
imp 31357 89
all 31358
imp 31359 89
= 31350 31355
imp 31361 89
all 31362
imp 31363 89
+ 563 561
s 31365
+ 31366 1
+ 364 17
s 31368
= 31367 31369
imp 31370 89
all 31371
imp 31372 89
+ 31369 1
= 31374 5
imp 31375 89
all 31376
imp 31377 89
= 31367 5
imp 31379 89
all 31380
imp 31381 89
imp 31378 31382
imp 31373 31383
+ 864 563
s 31385
+ 31386 1
= 31387 17
imp 31388 89
all 31389
imp 31390 89
= 31387 5
imp 31392 89
all 31393
imp 31394 89
imp 108 31395
imp 31391 31396
all 31397
s 113
spec 125 31263 4778
spec 31398 31399 31400
spec 31384 5 31401
+ 31348 1
= 31403 25374
imp 31404 89
all 31405
imp 31406 89
+ 31365 1
= 31408 5
imp 31409 89
all 31410
imp 31411 89
= 31367 6
imp 31413 89
all 31414
imp 31415 89
imp 31412 31416
spec 175 31262 4778
spec 31417 113 31418
= 8 25374
imp 31420 89
all 31421
imp 31422 89
= 31403 5
imp 31424 89
all 31425
imp 31426 89
= 31408 17
imp 31428 89
all 31429
imp 31430 89
imp 108 31412
imp 31431 31432
+ 31385 1
= 31434 17
imp 31435 89
all 31436
imp 31437 89
= 31434 5
imp 31439 89
all 31440
imp 31441 89
imp 108 31442
imp 31438 31443
all 31444
spec 125 31262 4778
spec 31445 1 31446
spec 31433 113 31447
+ 27519 1
= 31449 5
imp 31450 89
all 31451
imp 31452 89
= 31403 27519
imp 31454 89
all 31455
imp 31456 89
= 31408 27480
imp 31458 89
all 31459
imp 31460 89
imp 27485 31412
imp 31461 31462
spec 31445 31185 31446
spec 31463 1 31464
= 31262 31185
= 31348 1
imp 31467 31412
spec 110 31262 4778
spec 31468 31185 31469
+ 17 112
+ 51 31471
+ 51 31472
= 1 27519
= 27519 1
+ 31472 51
= 27533 1
+ 31471 51
+ 51 31478
= 27539 216
= 27538 1
+ 17 20180
spec 21098 112 21104
+ 17 20420
= 27546 113
refl 31484
law 31486
subst 31485 20420 20180 20427 31487
+ 27528 1
+ 112 128
= 31489 31490
spec 25377 112 25378
spec 31491 51 31492
subst 31481 31484 31482 31488 31493
subst 31481 31482 31472 31483 31494
refl 31479
law 31496
subst 31480 31478 31472 31495 31497
+ 27529 1
+ 51 31489
= 31499 31500
spec 12594 31471 12595
spec 31501 51 31502
subst 31477 31479 31473 31498 31503
s 31472
= 1 27533
+ 31472 0
s 31507
= 27575 193
add0 31472
law 31510
refl 31508
law 31512
subst 31509 31507 31472 31511 31513
addS 31472 0
law 31515
subst 31477 31508 31505 31514 31516
refl 31476
law 31518
subst 31506 31476 31505 31517 31519
= 27519 193
= 27518 1
+ 20180 17
= 27592 1
+ 51 4064
= 27596 216
spec 20425 17 20426
refl 31525
law 31528
subst 31526 4064 31471 31527 31529
spec 20233 17 20234
subst 31524 31525 31472 31530 31531
= 27518 21038
refl 31184
law 31534
subst 31533 222 20180 20469 31535
subst 31522 31523 31472 31532 31536
refl 31185
law 31538
subst 31521 31184 31472 31537 31539
subst 31475 31505 31476 31520 31540
subst 31475 31476 31473 31504 31541
subst 31474 31185 31473 31542 31539
+ 20180 21012
+ 12548 20180
= 31545 1
+ 112 21012
+ 51 31547
+ 127 20180
+ 51 31549
= 31550 216
= 31549 1
spec 20216 17 20222
subst 31552 31525 31472 31530 31553
refl 31548
law 31555
subst 31551 31547 31472 31554 31556
spec 20233 21012 20234
subst 31546 31548 31473 31557 31558
+ 20180 168
+ 12548 222
= 31561 20232
refl 31560
law 31563
subst 31562 168 21012 21159 31564
+ 1 222
= 31348 31566
refl 31262
law 31568
subst 31567 222 20180 20469 31569
subst 31467 31560 31544 31565 31570
subst 31467 31544 31473 31559 31571
subst 31467 31473 31185 31543 31572
mp 31466 31470 31573
mp 31457 31465 31574
imp 16787 27485
spec 31576 1 4778
mp 3847 31577 4778
mp 31453 31575 31578
mp 31427 31448 31579
= 21038 113
spec 31421 112 4778
= 1 25374
spec 20425 1 20426
refl 113
law 31585
subst 31583 113 21038 31584 31586
mp 31581 31582 31587
intro 31588
mp 31423 31580 31589
mp 31407 31419 31590
mp 31364 31402 31591
imp 18043 31378
all 31149
spec 31594 1 4778
spec 31593 5 31595
mp 3901 31596 4778
mp 31360 31592 31597
intro 31598
mp 3901 4778 4778
intro 31600
intro 31601
mp 3903 4778 31602
intro 31603
dne 31604
mp 3901 31599 31605
intro 31606
mp 3847 4778 4778
intro 31608
intro 31609
mp 3903 4778 31610
intro 31611
dne 31612
mp 3847 31607 31613
intro 31614
mp 3904 31615 4778
mp 31354 4778 31616
intro 31617
gen 31618
mp 3906 31347 31619
intro 31620
dne 31621
intro 31622
gen 31623
intro 31624
gen 31625
mp 31272 31320 31626
intro 31627
gen 31628
mp 31195 31261 31629
mp 4074 31183 31630
intro 31631
mp 4063 31632 18794
intro 31633
mp 4029 31634 18204
intro 31635
mp 4024 31636 15678
intro 31637
mp 3958 31638 9720
intro 31639
mp 3955 31640 7024
intro 31641
= 562 127
imp 31643 89
all 31644
imp 31645 89
spec 181 112 4778
= 2 127
imp 31648 89
all 31649
imp 31650 89
= 1374 0
imp 31652 89
all 31653
imp 31654 89
imp 97 18960
imp 31655 31656
all 30423
spec 125 222 4778
spec 31658 0 31659
spec 31657 112 31660
mp 3915 31661 4778
spec 97 112 4778
mp 31651 31662 31663
mp 31646 31647 31664
intro 31665
dne 31666
intro 31667
intro 31668
gen 31669
gen 31670
gen 31671
gen 31672
gen 31673
gen 31674
mp 3923 31642 31675
intro 31676
mp 3911 31677 17935
intro 31678
mp 3761 31679 16772
intro 31680
mp 3675 31681 16018
intro 31682
= 2085 1298
imp 31684 89
all 31685
imp 31686 89
imp 31687 89
imp 1296 31688
imp 31689 89
= 2085 1313
imp 31691 89
all 31692
imp 31693 89
imp 31694 89
imp 1311 31695
imp 31696 89
= 2085 1328
imp 31698 89
all 31699
imp 31700 89
imp 31701 89
imp 1326 31702
imp 31703 89
imp 31704 89
imp 31697 31705
imp 31706 89
imp 31707 89
imp 31690 31708
imp 31709 89
= 2880 2205
imp 31711 89
all 31712
imp 31713 89
imp 31714 89
imp 2204 31715
imp 31716 89
= 2880 2217
imp 31718 89
all 31719
imp 31720 89
imp 31721 89
imp 2216 31722
imp 31723 89
= 2880 2229
imp 31725 89
all 31726
imp 31727 89
imp 31728 89
imp 2228 31729
imp 31730 89
imp 31731 89
imp 31724 31732
imp 31733 89
imp 31734 89
imp 31717 31735
imp 31736 89
imp 31737 89
imp 2021 31738
imp 31739 89
imp 31740 89
all 31741
imp 31742 89
imp 2014 31743
imp 2017 31744
all 31745
= 8210 2256
imp 31747 89
all 31748
imp 31749 89
imp 31750 89
imp 2255 31751
imp 31752 89
= 8210 1904
imp 31754 89
all 31755
imp 31756 89
imp 31757 89
imp 1902 31758
imp 31759 89
= 8210 1919
imp 31761 89
all 31762
imp 31763 89
imp 31764 89
imp 1917 31765
imp 31766 89
imp 31767 89
imp 31760 31768
imp 31769 89
imp 31770 89
imp 31753 31771
imp 31772 89
imp 31773 89
imp 2077 31774
imp 31775 89
imp 31776 89
all 31777
imp 31778 89
= 8210 1889
imp 31780 89
all 31781
imp 31782 89
imp 31783 89
imp 1887 31784
imp 31785 89
= 8210 2276
imp 31787 89
all 31788
imp 31789 89
imp 31790 89
imp 2275 31791
imp 31792 89
= 8210 2288
imp 31794 89
all 31795
imp 31796 89
imp 31797 89
imp 2287 31798
imp 31799 89
imp 31800 89
imp 31793 31801
imp 31802 89
imp 31803 89
imp 31786 31804
imp 31805 89
imp 31806 89
imp 2077 31807
imp 31808 89
imp 31809 89
all 31810
imp 31811 89
imp 31812 89
imp 31779 31813
imp 31814 89
imp 31815 89
all 31816
imp 31817 89
imp 2017 31818
imp 2073 31819
all 31820
all 31821
imp 31822 89
imp 31746 31823
imp 31824 89
imp 31825 89
imp 2016 31826
imp 31827 89
imp 31710 31828
imp 567 31829
all 31830
all 31831
all 31832
all 31833
= 739 3722
imp 31835 89
all 31836
imp 31837 89
imp 31838 89
imp 3721 31839
imp 31840 89
= 739 3864
imp 31842 89
all 31843
imp 31844 89
imp 31845 89
imp 3863 31846
imp 31847 89
= 665 3605
imp 31849 89
all 31850
imp 31851 89
+ 3610 112
= 739 31853
imp 31854 89
all 31855
imp 31856 89
imp 31857 89
imp 31852 31858
imp 31859 89
imp 31860 89
imp 31848 31861
imp 31862 89
imp 31863 89
imp 31841 31864
imp 31865 89
imp 31866 89
imp 31834 31867
imp 31868 89
imp 31869 89
all 31870
imp 31871 89
imp 31872 89
all 31873
imp 31874 89
spec 3634 512 4778
imp 567 3003
all 31877
all 31878
all 31879
all 31880
imp 31881 1864
imp 31882 89
imp 31883 89
all 31884
imp 31885 89
spec 31873 364 4778
imp 3318 3563
all 31888
all 31889
all 31890
all 31891
imp 1341 89
imp 31892 31893
imp 31894 89
spec 31884 112 4778
= 1374 1154
imp 31897 89
all 31898
imp 31899 89
* 9293 1216
s 31901
= 562 31902
imp 31903 89
all 31904
imp 31905 89
* 1 31902
+ 31907 127
= 1453 31908
imp 31909 89
all 31910
imp 31911 89
imp 31912 89
imp 31906 31913
imp 31914 89
* 9310 1216
s 31916
= 665 31917
imp 31918 89
all 31919
imp 31920 89
* 1 31917
+ 31922 112
= 1453 31923
imp 31924 89
all 31925
imp 31926 89
imp 31927 89
imp 31921 31928
imp 31929 89
* 9327 1216
s 31931
= 7 31932
imp 31933 89
all 31934
imp 31935 89
* 1 31932
+ 31937 5
= 1453 31938
imp 31939 89
all 31940
imp 31941 89
imp 31942 89
imp 31936 31943
imp 31944 89
imp 31945 89
imp 31930 31946
imp 31947 89
imp 31948 89
imp 31915 31949
imp 31950 89
imp 5270 31214
imp 15919 2871
imp 31953 89
imp 31954 89
all 31955
imp 31956 89
imp 5270 31957
imp 5336 31958
all 31959
= 364 6
= 7 739
imp 31962 89
all 31963
imp 31964 89
= 4099 2882
imp 31966 89
all 31967
imp 31968 89
+ 2888 690
= 2887 31970
imp 31971 89
all 31972
imp 31973 89
imp 31974 89
imp 31969 31975
imp 31976 89
imp 31977 2930
imp 31978 89
imp 31979 89
imp 31965 31980
imp 31981 89
imp 31982 89
all 31983
imp 31984 89
imp 31965 2981
imp 31986 89
imp 31987 89
all 31988
imp 31989 89
imp 31990 89
imp 31985 31991
imp 31992 89
imp 31993 89
all 31994
imp 31995 89
imp 5336 31996
imp 31961 31997
all 31998
all 31999
imp 32000 89
imp 31960 32001
imp 32002 89
imp 32003 89
imp 31952 32004
imp 32005 89
imp 31951 32006
imp 31900 32007
= 1619 1216
imp 32009 89
all 32010
imp 32011 89
* 1376 1453
s 32013
= 1374 32014
imp 32015 89
all 32016
imp 32017 89
* 1 32014
+ 32019 364
= 2085 32020
imp 32021 89
all 32022
imp 32023 89
imp 32024 89
imp 32018 32025
imp 32026 89
* 1393 1453
s 32028
= 169 32029
imp 32030 89
all 32031
imp 32032 89
* 1 32029
+ 32034 17
= 2085 32035
imp 32036 89
all 32037
imp 32038 89
imp 32039 89
imp 32033 32040
imp 32041 89
* 1410 1453
s 32043
= 7 32044
imp 32045 89
all 32046
imp 32047 89
* 1 32044
+ 32049 5
= 2085 32050
imp 32051 89
all 32052
imp 32053 89
imp 32054 89
imp 32048 32055
imp 32056 89
imp 32057 89
imp 32042 32058
imp 32059 89
imp 32060 89
imp 32027 32061
imp 32062 89
imp 5716 2015
imp 2077 8195
imp 32065 89
imp 32066 89
all 32067
imp 32068 89
imp 2014 32069
imp 5777 32070
all 32071
= 512 6
= 7 1154
imp 32074 89
all 32075
imp 32076 89
= 4484 8205
imp 32078 89
all 32079
imp 32080 89
+ 8211 739
= 8210 32082
imp 32083 89
all 32084
imp 32085 89
imp 32086 89
imp 32081 32087
imp 32088 89
imp 32089 8253
imp 32090 89
imp 32091 89
imp 32077 32092
imp 32093 89
imp 32094 89
all 32095
imp 32096 89
imp 32077 8304
imp 32098 89
imp 32099 89
all 32100
imp 32101 89
imp 32102 89
imp 32097 32103
imp 32104 89
imp 32105 89
all 32106
imp 32107 89
imp 2017 32108
imp 32073 32109
all 32110
all 32111
imp 32112 89
imp 32072 32113
imp 32114 89
imp 32115 89
imp 32064 32116
imp 32117 89
imp 32063 32118
imp 32012 32119
all 32120
= 2078 1453
imp 32122 89
all 32123
imp 32124 89
* 1620 2085
s 32126
= 665 32127
imp 32128 89
all 32129
imp 32130 89
* 1 32127
+ 32132 112
= 2402 32133
imp 32134 89
all 32135
imp 32136 89
imp 32137 89
imp 32131 32138
imp 32139 89
* 1637 2085
s 32141
= 169 32142
imp 32143 89
all 32144
imp 32145 89
* 1 32142
+ 32147 17
= 2402 32148
imp 32149 89
all 32150
imp 32151 89
imp 32152 89
imp 32146 32153
imp 32154 89
* 1654 2085
s 32156
= 7 32157
imp 32158 89
all 32159
imp 32160 89
* 1 32157
+ 32162 5
= 2402 32163
imp 32164 89
all 32165
imp 32166 89
imp 32167 89
imp 32161 32168
imp 32169 89
imp 32170 89
imp 32155 32171
imp 32172 89
imp 32173 89
imp 32140 32174
imp 32175 89
imp 31965 8434
imp 32177 89
imp 32178 89
all 32179
imp 32180 89
imp 2014 32181
imp 2017 32182
all 32183
= 7 1216
imp 32185 89
all 32186
imp 32187 89
imp 32188 8495
imp 32189 89
imp 32190 89
all 32191
imp 32192 89
imp 32188 8543
imp 32194 89
imp 32195 89
all 32196
imp 32197 89
imp 32198 89
imp 32193 32199
imp 32200 89
imp 32201 89
all 32202
imp 32203 89
imp 2017 32204
imp 2073 32205
all 32206
all 32207
imp 32208 89
imp 32184 32209
imp 32210 89
imp 32211 89
imp 2016 32212
imp 32213 89
imp 32176 32214
imp 32125 32215
all 32216
all 32217
= 562 2085
imp 32219 89
all 32220
imp 32221 89
imp 32222 8820
all 32223
all 32224
all 32225
spec 32226 112 4778
spec 32218 17 32227
spec 32121 5 32228
spec 32008 1 32229
= 4099 739
imp 32231 89
all 32232
imp 32233 89
= 1374 4483
imp 32235 89
all 32236
imp 32237 89
imp 11933 18960
imp 32238 32239
spec 31658 1091 31659
spec 32240 690 32241
mp 3318 32242 4778
mp 32234 32243 4778
mp 3339 32230 32244
mp 3390 32245 4778
intro 32246
intro 32247
gen 32248
gen 32249
gen 32250
gen 32251
mp 31892 4778 32252
mp 1341 32253 4778
intro 32254
mp 31895 31896 32255
intro 32256
mp 31886 31887 32257
intro 32258
mp 31875 31876 32259
intro 32260
intro 32261
intro 32262
intro 32263
gen 32264
gen 32265
gen 32266
gen 32267
gen 32268
gen 32269
gen 32270
mp 3646 31683 32271
intro 32272
= 112 519
imp 32274 89
= 128 690
imp 32276 89
all 32277
imp 32278 89
= 169 12130
imp 32280 89
all 32281
imp 32282 89
imp 9573 1462
imp 32283 32284
all 32285
all 32286
= 169 12246
imp 32288 89
all 32289
imp 32290 89
imp 13750 8591
imp 32291 32292
all 32293
all 32294
= 12604 739
imp 32296 89
all 32297
imp 32298 89
imp 15919 8195
imp 32300 89
imp 32301 89
all 32302
imp 32303 89
imp 5270 32304
imp 5336 32305
all 32306
= 4099 8205
imp 32308 89
all 32309
imp 32310 89
+ 8211 690
= 8210 32312
imp 32313 89
all 32314
imp 32315 89
imp 32316 89
imp 32311 32317
imp 32318 89
imp 32319 8253
imp 32320 89
imp 32321 89
imp 31965 32322
imp 32323 89
imp 32324 89
all 32325
imp 32326 89
imp 31965 8304
imp 32328 89
imp 32329 89
all 32330
imp 32331 89
imp 32332 89
imp 32327 32333
imp 32334 89
imp 32335 89
all 32336
imp 32337 89
imp 5336 32338
imp 31961 32339
all 32340
all 32341
imp 32342 89
imp 32307 32343
imp 32344 89
imp 32345 89
imp 31952 32346
imp 32347 89
imp 15919 3433
imp 32349 89
imp 32350 89
all 32351
imp 32352 89
imp 5270 32353
imp 5336 32354
all 32355
= 4099 3443
imp 32357 89
all 32358
imp 32359 89
+ 3448 690
= 2880 32361
imp 32362 89
all 32363
imp 32364 89
imp 32365 89
imp 32360 32366
imp 32367 89
imp 32368 3490
imp 32369 89
imp 32370 89
imp 31965 32371
imp 32372 89
imp 32373 89
all 32374
imp 32375 89
imp 31965 3541
imp 32377 89
imp 32378 89
all 32379
imp 32380 89
imp 32381 89
imp 32376 32382
imp 32383 89
imp 32384 89
all 32385
imp 32386 89
imp 5336 32387
imp 31961 32388
all 32389
all 32390
imp 32391 89
imp 32356 32392
imp 32393 89
imp 32394 89
imp 31952 32395
imp 32396 89
imp 32348 32397
imp 32299 32398
imp 32295 32399
* 1204 1453
= 169 32401
imp 32402 89
all 32403
imp 32404 89
imp 14183 9573
imp 32405 32406
all 32407
all 32408
= 4478 1154
imp 32410 89
all 32411
imp 32412 89
imp 2077 8434
imp 32414 89
imp 32415 89
all 32416
imp 32417 89
imp 2014 32418
imp 5777 32419
all 32420
= 4484 8444
imp 32422 89
all 32423
imp 32424 89
+ 8450 739
= 8449 32426
imp 32427 89
all 32428
imp 32429 89
imp 32430 89
imp 32425 32431
imp 32432 89
imp 32433 8492
imp 32434 89
imp 32435 89
imp 32077 32436
imp 32437 89
imp 32438 89
all 32439
imp 32440 89
imp 32077 8543
imp 32442 89
imp 32443 89
all 32444
imp 32445 89
imp 32446 89
imp 32441 32447
imp 32448 89
imp 32449 89
all 32450
imp 32451 89
imp 2017 32452
imp 32073 32453
all 32454
all 32455
imp 32456 89
imp 32421 32457
imp 32458 89
imp 32459 89
imp 32064 32460
imp 32461 89
imp 2077 2871
imp 32463 89
imp 32464 89
all 32465
imp 32466 89
imp 2014 32467
imp 5777 32468
all 32469
= 4484 2882
imp 32471 89
all 32472
imp 32473 89
+ 2888 739
= 2887 32475
imp 32476 89
all 32477
imp 32478 89
imp 32479 89
imp 32474 32480
imp 32481 89
imp 32482 2930
imp 32483 89
imp 32484 89
imp 32077 32485
imp 32486 89
imp 32487 89
all 32488
imp 32489 89
imp 32077 2981
imp 32491 89
imp 32492 89
all 32493
imp 32494 89
imp 32495 89
imp 32490 32496
imp 32497 89
imp 32498 89
all 32499
imp 32500 89
imp 2017 32501
imp 32073 32502
all 32503
all 32504
imp 32505 89
imp 32470 32506
imp 32507 89
imp 32508 89
imp 32064 32509
imp 32510 89
imp 32462 32511
imp 32413 32512
imp 32409 32513
all 32514
* 1204 2085
= 169 32516
imp 32517 89
all 32518
imp 32519 89
imp 14210 13750
imp 32520 32521
all 32522
all 32523
= 4473 1216
imp 32525 89
all 32526
imp 32527 89
imp 31965 8689
imp 32529 89
imp 32530 89
all 32531
imp 32532 89
imp 2014 32533
imp 2017 32534
all 32535
imp 32188 8750
imp 32537 89
imp 32538 89
all 32539
imp 32540 89
imp 32188 8798
imp 32542 89
imp 32543 89
all 32544
imp 32545 89
imp 32546 89
imp 32541 32547
imp 32548 89
imp 32549 89
all 32550
imp 32551 89
imp 2017 32552
imp 2073 32553
all 32554
all 32555
imp 32556 89
imp 32536 32557
imp 32558 89
imp 32559 89
imp 2016 32560
imp 32561 89
imp 31965 8195
imp 32563 89
imp 32564 89
all 32565
imp 32566 89
imp 2014 32567
imp 2017 32568
all 32569
imp 32188 8256
imp 32571 89
imp 32572 89
all 32573
imp 32574 89
imp 32188 8304
imp 32576 89
imp 32577 89
all 32578
imp 32579 89
imp 32580 89
imp 32575 32581
imp 32582 89
imp 32583 89
all 32584
imp 32585 89
imp 2017 32586
imp 2073 32587
all 32588
all 32589
imp 32590 89
imp 32570 32591
imp 32592 89
imp 32593 89
imp 2016 32594
imp 32595 89
imp 32562 32596
imp 32528 32597
imp 32524 32598
all 32599
all 32600
* 1204 2402
= 169 32602
imp 32603 89
all 32604
imp 32605 89
* 168 8210
s 32607
= 7 32608
imp 32609 89
all 32610
imp 32611 89
* 1 32608
+ 32613 5
= 8449 32614
imp 32615 89
all 32616
imp 32617 89
imp 32618 89
imp 32612 32619
imp 32620 89
imp 32621 14183
imp 32606 32622
all 32623
all 32624
= 128 1453
imp 32626 89
all 32627
imp 32628 89
imp 14754 8564
imp 32629 32630
imp 32625 32631
all 32632
all 32633
all 32634
* 168 8449
s 32636
= 7 32637
imp 32638 89
all 32639
imp 32640 89
* 1 32637
+ 32642 5
= 8704 32643
imp 32644 89
all 32645
imp 32646 89
imp 32647 89
imp 32641 32648
imp 32649 89
imp 32650 14210
imp 1209 32651
all 32652
all 32653
imp 15011 8819
imp 1745 32655
imp 32654 32656
all 32657
all 32658
all 32659
all 32660
* 168 8704
s 32662
= 7 32663
imp 32664 89
all 32665
imp 32666 89
* 1 32663
+ 32668 5
= 8907 32669
imp 32670 89
all 32671
imp 32672 89
imp 32673 89
imp 32667 32674
imp 32675 89
= 8449 741
imp 32677 89
all 32678
imp 32679 89
imp 32680 89
imp 738 32681
imp 32682 89
imp 32676 32683
imp 1209 32684
all 32685
all 32686
= 8449 2205
imp 32688 89
all 32689
imp 32690 89
imp 32691 89
imp 2204 32692
imp 32693 89
= 8449 2217
imp 32695 89
all 32696
imp 32697 89
imp 32698 89
imp 2216 32699
imp 32700 89
= 8449 2229
imp 32702 89
all 32703
imp 32704 89
imp 32705 89
imp 2228 32706
imp 32707 89
imp 32708 89
imp 32701 32709
imp 32710 89
imp 32711 89
imp 32694 32712
imp 32713 89
imp 32714 89
imp 2021 32715
imp 32716 89
imp 32717 89
all 32718
imp 32719 89
imp 2014 32720
imp 2017 32721
all 32722
= 8907 2256
imp 32724 89
all 32725
imp 32726 89
imp 32727 89
imp 2255 32728
imp 32729 89
= 8907 1904
imp 32731 89
all 32732
imp 32733 89
imp 32734 89
imp 1902 32735
imp 32736 89
= 8907 1919
imp 32738 89
all 32739
imp 32740 89
imp 32741 89
imp 1917 32742
imp 32743 89
imp 32744 89
imp 32737 32745
imp 32746 89
imp 32747 89
imp 32730 32748
imp 32749 89
imp 32750 89
imp 2077 32751
imp 32752 89
imp 32753 89
all 32754
imp 32755 89
= 8907 1889
imp 32757 89
all 32758
imp 32759 89
imp 32760 89
imp 1887 32761
imp 32762 89
= 8907 2276
imp 32764 89
all 32765
imp 32766 89
imp 32767 89
imp 2275 32768
imp 32769 89
= 8907 2288
imp 32771 89
all 32772
imp 32773 89
imp 32774 89
imp 2287 32775
imp 32776 89
imp 32777 89
imp 32770 32778
imp 32779 89
imp 32780 89
imp 32763 32781
imp 32782 89
imp 32783 89
imp 2077 32784
imp 32785 89
imp 32786 89
all 32787
imp 32788 89
imp 32789 89
imp 32756 32790
imp 32791 89
imp 32792 89
all 32793
imp 32794 89
imp 2017 32795
imp 2073 32796
all 32797
all 32798
imp 32799 89
imp 32723 32800
imp 32801 89
imp 32802 89
imp 2016 32803
imp 32804 89
imp 15377 32805
imp 1745 32806
imp 32687 32807
all 32808
all 32809
all 32810
all 32811
all 32812
* 168 8907
s 32814
= 7 32815
imp 32816 89
all 32817
imp 32818 89
* 1 32815
+ 32820 5
= 14896 32821
imp 32822 89
all 32823
imp 32824 89
imp 32825 89
imp 32819 32826
imp 32827 89
imp 32828 748
imp 1209 32829
all 32830
all 32831
= 169 14891
imp 32833 89
all 32834
imp 32835 89
+ 14897 17
= 14896 32837
imp 32838 89
all 32839
imp 32840 89
imp 32841 89
imp 32836 32842
imp 32843 89
= 793 14907
imp 32845 89
all 32846
imp 32847 89
+ 14912 51
= 14896 32849
imp 32850 89
all 32851
imp 32852 89
imp 32853 89
imp 32848 32854
imp 32855 89
= 665 14922
imp 32857 89
all 32858
imp 32859 89
+ 14927 112
= 14896 32861
imp 32862 89
all 32863
imp 32864 89
imp 32865 89
imp 32860 32866
imp 32867 89
imp 32868 89
imp 32856 32869
imp 32870 89
imp 32871 89
imp 32844 32872
imp 32873 89
imp 32874 89
imp 2021 32875
imp 32876 89
imp 32877 89
all 32878
imp 32879 89
imp 2014 32880
imp 2017 32881
all 32882
* 1751 15262
s 32884
= 2078 32885
imp 32886 89
all 32887
imp 32888 89
* 1 32885
+ 32890 519
= 15466 32891
imp 32892 89
all 32893
imp 32894 89
imp 32895 89
imp 32889 32896
imp 32897 89
* 1768 15262
s 32899
= 665 32900
imp 32901 89
all 32902
imp 32903 89
* 1 32900
+ 32905 112
= 15466 32906
imp 32907 89
all 32908
imp 32909 89
imp 32910 89
imp 32904 32911
imp 32912 89
* 1785 15262
s 32914
= 169 32915
imp 32916 89
all 32917
imp 32918 89
* 1 32915
+ 32920 17
= 15466 32921
imp 32922 89
all 32923
imp 32924 89
imp 32925 89
imp 32919 32926
imp 32927 89
imp 32928 89
imp 32913 32929
imp 32930 89
imp 32931 89
imp 32898 32932
imp 32933 89
imp 32934 89
imp 2077 32935
imp 32936 89
imp 32937 89
all 32938
imp 32939 89
= 562 32885
imp 32941 89
all 32942
imp 32943 89
+ 32890 127
= 15466 32945
imp 32946 89
all 32947
imp 32948 89
imp 32949 89
imp 32944 32950
imp 32951 89
= 169 32900
imp 32953 89
all 32954
imp 32955 89
+ 32905 17
= 15466 32957
imp 32958 89
all 32959
imp 32960 89
imp 32961 89
imp 32956 32962
imp 32963 89
= 1374 32915
imp 32965 89
all 32966
imp 32967 89
+ 32920 364
= 15466 32969
imp 32970 89
all 32971
imp 32972 89
imp 32973 89
imp 32968 32974
imp 32975 89
imp 32976 89
imp 32964 32977
imp 32978 89
imp 32979 89
imp 32952 32980
imp 32981 89
imp 32982 89
imp 2077 32983
imp 32984 89
imp 32985 89
all 32986
imp 32987 89
imp 32988 89
imp 32940 32989
imp 32990 89
imp 32991 89
all 32992
imp 32993 89
imp 2017 32994
imp 2073 32995
all 32996
all 32997
imp 32998 89
imp 32883 32999
imp 33000 89
imp 33001 89
imp 2016 33002
imp 33003 89
imp 33004 2323
imp 1745 33005
imp 32832 33006
all 33007
all 33008
all 33009
all 33010
all 33011
all 33012
= 15262 1218
imp 33014 89
all 33015
imp 33016 89
imp 33017 89
imp 1215 33018
imp 33019 89
imp 33020 748
imp 1209 33021
all 33022
all 33023
= 15262 2026
imp 33025 89
all 33026
imp 33027 89
imp 33028 89
imp 2025 33029
imp 33030 89
= 15262 2038
imp 33032 89
all 33033
imp 33034 89
imp 33035 89
imp 2037 33036
imp 33037 89
= 15262 2050
imp 33039 89
all 33040
imp 33041 89
imp 33042 89
imp 2049 33043
imp 33044 89
imp 33045 89
imp 33038 33046
imp 33047 89
imp 33048 89
imp 33031 33049
imp 33050 89
imp 33051 89
imp 2021 33052
imp 33053 89
imp 33054 89
all 33055
imp 33056 89
imp 2014 33057
imp 2017 33058
all 33059
v n24
= 33061 2087
imp 33062 89
all 33063
imp 33064 89
imp 33065 89
imp 2084 33066
imp 33067 89
= 33061 2102
imp 33069 89
all 33070
imp 33071 89
imp 33072 89
imp 2100 33073
imp 33074 89
= 33061 2117
imp 33076 89
all 33077
imp 33078 89
imp 33079 89
imp 2115 33080
imp 33081 89
imp 33082 89
imp 33075 33083
imp 33084 89
imp 33085 89
imp 33068 33086
imp 33087 89
imp 33088 89
imp 2077 33089
imp 33090 89
imp 33091 89
all 33092
imp 33093 89
= 33061 2141
imp 33095 89
all 33096
imp 33097 89
imp 33098 89
imp 2140 33099
imp 33100 89
= 33061 2153
imp 33102 89
all 33103
imp 33104 89
imp 33105 89
imp 2152 33106
imp 33107 89
= 33061 2165
imp 33109 89
all 33110
imp 33111 89
imp 33112 89
imp 2164 33113
imp 33114 89
imp 33115 89
imp 33108 33116
imp 33117 89
imp 33118 89
imp 33101 33119
imp 33120 89
imp 33121 89
imp 2077 33122
imp 33123 89
imp 33124 89
all 33125
imp 33126 89
imp 33127 89
imp 33094 33128
imp 33129 89
imp 33130 89
all 33131
imp 33132 89
imp 2017 33133
imp 2073 33134
all 33135
all 33136
imp 33137 89
imp 33060 33138
imp 33139 89
imp 33140 89
imp 2016 33141
imp 33142 89
imp 33143 2323
imp 1745 33144
imp 33024 33145
all 33146
all 33147
all 33148
all 33149
all 33150
all 33151
all 33152
spec 2334 1216 4778
spec 33153 1154 33154
spec 33013 739 33155
spec 32813 690 33156
spec 32661 519 33157
spec 32635 112 33158
spec 32601 17 33159
spec 32515 5 33160
spec 32400 1 33161
mp 32287 33162 4778
= 128 561
imp 33164 89
all 33165
imp 33166 89
= 12604 563
imp 33168 89
all 33169
imp 33170 89
imp 18960 22417
imp 33171 33172
spec 22447 222 22448
spec 33173 519 33174
spec 102 112 4778
mp 33167 33175 33176
mp 3134 33177 4778
mp 32279 33163 33178
= 1374 739
imp 33180 89
all 33181
imp 33182 89
* 9293 1453
s 33184
= 562 33185
imp 33186 89
all 33187
imp 33188 89
* 1 33185
+ 33190 127
= 2085 33191
imp 33192 89
all 33193
imp 33194 89
imp 33195 89
imp 33189 33196
imp 33197 89
* 9310 1453
s 33199
= 665 33200
imp 33201 89
all 33202
imp 33203 89
* 1 33200
+ 33205 112
= 2085 33206
imp 33207 89
all 33208
imp 33209 89
imp 33210 89
imp 33204 33211
imp 33212 89
* 9327 1453
s 33214
= 7 33215
imp 33216 89
all 33217
imp 33218 89
* 1 33215
+ 33220 5
= 2085 33221
imp 33222 89
all 33223
imp 33224 89
imp 33225 89
imp 33219 33226
imp 33227 89
imp 33228 89
imp 33213 33229
imp 33230 89
imp 33231 89
imp 33198 33232
imp 33233 89
imp 33234 32348
imp 33183 33235
= 1619 1154
imp 33237 89
all 33238
imp 33239 89
* 1376 2085
s 33241
= 1374 33242
imp 33243 89
all 33244
imp 33245 89
* 1 33242
+ 33247 364
= 2402 33248
imp 33249 89
all 33250
imp 33251 89
imp 33252 89
imp 33246 33253
imp 33254 89
* 1393 2085
s 33256
= 169 33257
imp 33258 89
all 33259
imp 33260 89
* 1 33257
+ 33262 17
= 2402 33263
imp 33264 89
all 33265
imp 33266 89
imp 33267 89
imp 33261 33268
imp 33269 89
* 1410 2085
s 33271
= 7 33272
imp 33273 89
all 33274
imp 33275 89
* 1 33272
+ 33277 5
= 2402 33278
imp 33279 89
all 33280
imp 33281 89
imp 33282 89
imp 33276 33283
imp 33284 89
imp 33285 89
imp 33270 33286
imp 33287 89
imp 33288 89
imp 33255 33289
imp 33290 89
imp 33291 32462
imp 33240 33292
all 33293
= 2078 1216
imp 33295 89
all 33296
imp 33297 89
* 1620 2402
s 33299
= 665 33300
imp 33301 89
all 33302
imp 33303 89
* 1 33300
+ 33305 112
= 2880 33306
imp 33307 89
all 33308
imp 33309 89
imp 33310 89
imp 33304 33311
imp 33312 89
* 1637 2402
s 33314
= 169 33315
imp 33316 89
all 33317
imp 33318 89
* 1 33315
+ 33320 17
= 2880 33321
imp 33322 89
all 33323
imp 33324 89
imp 33325 89
imp 33319 33326
imp 33327 89
* 1654 2402
s 33329
= 7 33330
imp 33331 89
all 33332
imp 33333 89
* 1 33330
+ 33335 5
= 2880 33336
imp 33337 89
all 33338
imp 33339 89
imp 33340 89
imp 33334 33341
imp 33342 89
imp 33343 89
imp 33328 33344
imp 33345 89
imp 33346 89
imp 33313 33347
imp 33348 89
imp 33349 32562
imp 33298 33350
all 33351
all 33352
= 562 1453
imp 33354 89
all 33355
imp 33356 89
imp 33357 14755
all 33358
all 33359
all 33360
spec 33361 112 4778
spec 33353 17 33362
spec 33294 5 33363
spec 33236 1 33364
mp 3134 33365 4778
* 9293 1154
s 33367
= 562 33368
imp 33369 89
all 33370
imp 33371 89
* 1 33368
+ 33373 127
= 1216 33374
imp 33375 89
all 33376
imp 33377 89
imp 33378 89
imp 33372 33379
imp 33380 89
* 9310 1154
s 33382
= 665 33383
imp 33384 89
all 33385
imp 33386 89
* 1 33383
+ 33388 112
= 1216 33389
imp 33390 89
all 33391
imp 33392 89
imp 33393 89
imp 33387 33394
imp 33395 89
* 9327 1154
s 33397
= 7 33398
imp 33399 89
all 33400
imp 33401 89
* 1 33398
+ 33403 5
= 1216 33404
imp 33405 89
all 33406
imp 33407 89
imp 33408 89
imp 33402 33409
imp 33410 89
imp 33411 89
imp 33396 33412
imp 33413 89
imp 33414 89
imp 33381 33415
imp 33416 89
imp 33417 33234
imp 33183 33418
imp 32295 33419
* 1376 1216
s 33421
= 1374 33422
imp 33423 89
all 33424
imp 33425 89
* 1 33422
+ 33427 364
= 1453 33428
imp 33429 89
all 33430
imp 33431 89
imp 33432 89
imp 33426 33433
imp 33434 89
* 1393 1216
s 33436
= 169 33437
imp 33438 89
all 33439
imp 33440 89
* 1 33437
+ 33442 17
= 1453 33443
imp 33444 89
all 33445
imp 33446 89
imp 33447 89
imp 33441 33448
imp 33449 89
* 1410 1216
s 33451
= 7 33452
imp 33453 89
all 33454
imp 33455 89
* 1 33452
+ 33457 5
= 1453 33458
imp 33459 89
all 33460
imp 33461 89
imp 33462 89
imp 33456 33463
imp 33464 89
imp 33465 89
imp 33450 33466
imp 33467 89
imp 33468 89
imp 33435 33469
imp 33470 89
imp 33471 33291
imp 33240 33472
imp 32409 33473
all 33474
* 1620 1453
s 33476
= 665 33477
imp 33478 89
all 33479
imp 33480 89
* 1 33477
+ 33482 112
= 2085 33483
imp 33484 89
all 33485
imp 33486 89
imp 33487 89
imp 33481 33488
imp 33489 89
* 1637 1453
s 33491
= 169 33492
imp 33493 89
all 33494
imp 33495 89
* 1 33492
+ 33497 17
= 2085 33498
imp 33499 89
all 33500
imp 33501 89
imp 33502 89
imp 33496 33503
imp 33504 89
* 1654 1453
s 33506
= 7 33507
imp 33508 89
all 33509
imp 33510 89
* 1 33507
+ 33512 5
= 2085 33513
imp 33514 89
all 33515
imp 33516 89
imp 33517 89
imp 33511 33518
imp 33519 89
imp 33520 89
imp 33505 33521
imp 33522 89
imp 33523 89
imp 33490 33524
imp 33525 89
imp 33526 33349
imp 33298 33527
imp 32524 33528
all 33529
all 33530
imp 8391 14582
imp 33357 33532
imp 32625 33533
all 33534
all 33535
all 33536
imp 8646 14838
imp 1233 33538
imp 32654 33539
all 33540
all 33541
all 33542
all 33543
= 2887 1298
imp 33545 89
all 33546
imp 33547 89
imp 33548 89
imp 1296 33549
imp 33550 89
= 2887 1313
imp 33552 89
all 33553
imp 33554 89
imp 33555 89
imp 1311 33556
imp 33557 89
= 2887 1328
imp 33559 89
all 33560
imp 33561 89
imp 33562 89
imp 1326 33563
imp 33564 89
imp 33565 89
imp 33558 33566
imp 33567 89
imp 33568 89
imp 33551 33569
imp 33570 89
imp 33571 15204
imp 1233 33572
imp 32687 33573
all 33574
all 33575
all 33576
all 33577
all 33578
* 1235 8449
s 33580
= 665 33581
imp 33582 89
all 33583
imp 33584 89
* 1 33581
+ 33586 112
= 8704 33587
imp 33588 89
all 33589
imp 33590 89
imp 33591 89
imp 33585 33592
imp 33593 89
* 1252 8449
s 33595
= 169 33596
imp 33597 89
all 33598
imp 33599 89
* 1 33596
+ 33601 17
= 8704 33602
imp 33603 89
all 33604
imp 33605 89
imp 33606 89
imp 33600 33607
imp 33608 89
* 1269 8449
s 33610
= 7 33611
imp 33612 89
all 33613
imp 33614 89
* 1 33611
+ 33616 5
= 8704 33617
imp 33618 89
all 33619
imp 33620 89
imp 33621 89
imp 33615 33622
imp 33623 89
imp 33624 89
imp 33609 33625
imp 33626 89
imp 33627 89
imp 33594 33628
imp 33629 89
imp 1341 33630
imp 1233 33631
imp 32832 33632
all 33633
all 33634
all 33635
all 33636
all 33637
all 33638
= 8907 1243
imp 33640 89
all 33641
imp 33642 89
imp 33643 89
imp 1241 33644
imp 33645 89
= 8907 1260
imp 33647 89
all 33648
imp 33649 89
imp 33650 89
imp 1258 33651
imp 33652 89
= 8907 1277
imp 33654 89
all 33655
imp 33656 89
imp 33657 89
imp 1275 33658
imp 33659 89
imp 33660 89
imp 33653 33661
imp 33662 89
imp 33663 89
imp 33646 33664
imp 33665 89
imp 1341 33666
imp 1233 33667
imp 33024 33668
all 33669
all 33670
all 33671
all 33672
all 33673
all 33674
all 33675
spec 1364 1216 4778
spec 33676 1154 33677
spec 33639 739 33678
spec 33579 690 33679
spec 33544 519 33680
spec 33537 112 33681
spec 33531 17 33682
spec 33475 5 33683
spec 33420 1 33684
mp 32287 33685 4778
mp 3134 33686 4778
mp 1534 33687 4778
mp 2828 33366 33688
mp 3002 33179 33689
intro 33690
spec 27850 519 27851
= 1374 6
imp 33693 89
all 33694
imp 33695 89
imp 33696 22417
spec 306 112 4778
spec 33697 519 33698
mp 3318 33699 4778
mp 32279 33692 33700
mp 32275 33701 4778
mp 3134 33691 33702
mp 2517 4778 33703
intro 33704
= 665 13967
imp 33706 89
all 33707
imp 33708 89
+ 13972 112
= 1154 33710
imp 33711 89
all 33712
imp 33713 89
imp 33714 89
imp 33709 33715
imp 33716 89
imp 33717 14014
imp 33718 89
= 17 512
= 5 364
= 1 127
imp 33722 89
imp 33721 33723
imp 33724 89
imp 33725 89
imp 33720 33726
imp 33727 89
subst 18248 1 127 4778 18268
imp 5270 5777
= 5 0
= 4099 2111
imp 33732 89
all 33733
imp 33734 89
+ 2116 690
= 2085 33736
imp 33737 89
all 33738
imp 33739 89
imp 33740 89
imp 33735 33741
imp 33742 89
imp 33743 89
imp 3414 33744
imp 33745 89
imp 33746 89
imp 3402 33747
imp 33748 89
imp 33749 89
imp 15919 33750
imp 33751 89
imp 33752 89
all 33753
imp 33754 89
imp 33731 33755
imp 5336 33756
all 33757
= 17 193
= 4528 3473
imp 33760 89
all 33761
imp 33762 89
+ 3478 1154
= 2880 33764
imp 33765 89
all 33766
imp 33767 89
imp 33768 89
imp 33763 33769
imp 33770 89
imp 33771 89
imp 3522 33772
imp 33773 89
imp 33774 89
imp 3510 33775
imp 33776 89
imp 33777 89
imp 31965 33778
imp 33779 89
imp 33780 89
all 33781
imp 33782 89
imp 33783 89
imp 32376 33784
imp 33785 89
imp 33786 89
all 33787
imp 33788 89
imp 33759 33789
imp 31961 33790
all 33791
all 33792
imp 33793 89
imp 33758 33794
imp 33795 89
imp 33796 89
imp 33730 33797
imp 33798 89
subst 18703 5 364 4778 18705
= 364 864
imp 191 33801
= 519 0
imp 33803 33755
imp 194 33804
all 33805
= 17 6
= 690 193
= 1374 3443
imp 33809 89
all 33810
imp 33811 89
+ 3448 364
= 2880 33813
imp 33814 89
all 33815
imp 33816 89
imp 33817 89
imp 33812 33818
imp 33819 89
imp 33820 3490
imp 33821 89
imp 33822 89
imp 31965 33823
imp 33824 89
imp 33825 89
all 33826
imp 33827 89
imp 33828 33784
imp 33829 89
imp 33830 89
all 33831
imp 33832 89
imp 33808 33833
imp 33807 33834
all 33835
all 33836
imp 33837 89
imp 33806 33838
imp 33839 89
imp 33840 89
imp 33802 33841
imp 33842 89
subst 20125 17 512 4778 20160
imp 33803 33801
imp 423 33750
imp 33846 89
imp 33847 89
all 33848
imp 33849 89
imp 33803 33850
imp 33808 33851
all 33852
= 739 6
= 10197 3443
imp 33855 89
all 33856
imp 33857 89
+ 3448 1453
= 2880 33859
imp 33860 89
all 33861
imp 33862 89
imp 33863 89
imp 33858 33864
imp 33865 89
imp 33866 3490
imp 33867 89
imp 33868 89
imp 1749 33869
imp 33870 89
imp 33871 89
all 33872
imp 33873 89
imp 1749 33778
imp 33875 89
imp 33876 89
all 33877
imp 33878 89
imp 33879 89
imp 33874 33880
imp 33881 89
imp 33882 89
all 33883
imp 33884 89
imp 33808 33885
imp 33854 33886
all 33887
all 33888
imp 33889 89
imp 33853 33890
imp 33891 89
imp 33892 89
imp 33845 33893
imp 33894 89
refl 112
law 33896
subst 33722 112 519 4778 33897
subst 33895 519 112 33898 4778
subst 33843 512 17 33844 33899
subst 33799 364 5 33800 33900
subst 32397 127 1 33729 33901
intro 33902
mp 33722 4778 4778
intro 33904
intro 33905
mp 33724 4778 33906
intro 33907
dne 33908
mp 33722 33903 33909
intro 33910
mp 33721 4778 4778
intro 33912
intro 33913
mp 33724 4778 33914
intro 33915
dne 33916
mp 33721 33911 33917
intro 33918
mp 33725 4778 4778
intro 33920
intro 33921
mp 33727 4778 33922
intro 33923
dne 33924
mp 33725 33919 33925
intro 33926
mp 33720 4778 4778
intro 33928
intro 33929
mp 33727 4778 33930
intro 33931
dne 33932
mp 33720 33927 33933
intro 33934
= 2078 13967
imp 33936 89
all 33937
imp 33938 89
+ 13972 519
= 1154 33940
imp 33941 89
all 33942
imp 33943 89
imp 33944 89
imp 33939 33945
imp 33946 89
= 1619 13982
imp 33948 89
all 33949
imp 33950 89
+ 13987 512
= 1154 33952
imp 33953 89
all 33954
imp 33955 89
imp 33956 89
imp 33951 33957
imp 33958 89
= 1374 13997
imp 33960 89
all 33961
imp 33962 89
+ 14002 364
= 1154 33964
imp 33965 89
all 33966
imp 33967 89
imp 33968 89
imp 33963 33969
imp 33970 89
imp 33971 89
imp 33959 33972
imp 33973 89
imp 33974 89
imp 33947 33975
imp 33976 89
= 562 14060
imp 33978 89
all 33979
imp 33980 89
+ 14065 127
= 1216 33982
imp 33983 89
all 33984
imp 33985 89
imp 33986 89
imp 33981 33987
imp 33988 89
= 665 14075
imp 33990 89
all 33991
imp 33992 89
+ 14080 112
= 1216 33994
imp 33995 89
all 33996
imp 33997 89
imp 33998 89
imp 33993 33999
imp 34000 89
= 169 14090
imp 34002 89
all 34003
imp 34004 89
+ 14095 17
= 1216 34006
imp 34007 89
all 34008
imp 34009 89
imp 34010 89
imp 34005 34011
imp 34012 89
imp 34013 89
imp 34001 34014
imp 34015 89
imp 34016 89
imp 33989 34017
imp 34018 89
= 4099 14060
imp 34020 89
all 34021
imp 34022 89
+ 14065 690
= 1216 34024
imp 34025 89
all 34026
imp 34027 89
imp 34028 89
imp 34023 34029
imp 34030 89
= 2078 14075
imp 34032 89
all 34033
imp 34034 89
+ 14080 519
= 1216 34036
imp 34037 89
all 34038
imp 34039 89
imp 34040 89
imp 34035 34041
imp 34042 89
imp 34043 14104
imp 34044 89
imp 34045 89
imp 34031 34046
imp 34047 89
imp 33720 187
imp 34049 89
imp 34050 89
imp 32274 34051
imp 34052 89
imp 34048 34053
imp 34019 34054
* 12131 1216
s 34056
= 1374 34057
imp 34058 89
all 34059
imp 34060 89
* 1 34057
+ 34062 364
= 1453 34063
imp 34064 89
all 34065
imp 34066 89
imp 34067 89
imp 34061 34068
imp 34069 89
* 12148 1216
s 34071
= 562 34072
imp 34073 89
all 34074
imp 34075 89
* 1 34072
+ 34077 127
= 1453 34078
imp 34079 89
all 34080
imp 34081 89
imp 34082 89
imp 34076 34083
imp 34084 89
* 12165 1216
s 34086
= 665 34087
imp 34088 89
all 34089
imp 34090 89
* 1 34087
+ 34092 112
= 1453 34093
imp 34094 89
all 34095
imp 34096 89
imp 34097 89
imp 34091 34098
imp 34099 89
imp 34100 89
imp 34085 34101
imp 34102 89
imp 34103 89
imp 34070 34104
imp 34105 89
= 4484 34057
imp 34107 89
all 34108
imp 34109 89
+ 34062 739
= 1453 34111
imp 34112 89
all 34113
imp 34114 89
imp 34115 89
imp 34110 34116
imp 34117 89
= 169 34072
imp 34119 89
all 34120
imp 34121 89
+ 34077 17
= 1453 34123
imp 34124 89
all 34125
imp 34126 89
imp 34127 89
imp 34122 34128
imp 34129 89
= 7 34087
imp 34131 89
all 34132
imp 34133 89
+ 34092 5
= 1453 34135
imp 34136 89
all 34137
imp 34138 89
imp 34139 89
imp 34134 34140
imp 34141 89
imp 34142 89
imp 34130 34143
imp 34144 89
imp 34145 89
imp 34118 34146
imp 34147 89
= 127 690
= 112 5
imp 18247 89
imp 34150 34151
imp 34152 89
imp 34153 89
imp 34149 34154
imp 34155 89
imp 34148 34156
imp 34106 34157
all 34158
* 12247 1453
s 34160
= 1619 34161
imp 34162 89
all 34163
imp 34164 89
* 1 34161
+ 34166 512
= 2085 34167
imp 34168 89
all 34169
imp 34170 89
imp 34171 89
imp 34165 34172
imp 34173 89
* 12264 1453
s 34175
= 1374 34176
imp 34177 89
all 34178
imp 34179 89
* 1 34176
+ 34181 364
= 2085 34182
imp 34183 89
all 34184
imp 34185 89
imp 34186 89
imp 34180 34187
imp 34188 89
* 12281 1453
s 34190
= 562 34191
imp 34192 89
all 34193
imp 34194 89
* 1 34191
+ 34196 127
= 2085 34197
imp 34198 89
all 34199
imp 34200 89
imp 34201 89
imp 34195 34202
imp 34203 89
imp 34204 89
imp 34189 34205
imp 34206 89
imp 34207 89
imp 34174 34208
imp 34209 89
= 665 34161
imp 34211 89
all 34212
imp 34213 89
+ 34166 112
= 2085 34215
imp 34216 89
all 34217
imp 34218 89
imp 34219 89
imp 34214 34220
imp 34221 89
= 169 34176
imp 34223 89
all 34224
imp 34225 89
+ 34181 17
= 2085 34227
imp 34228 89
all 34229
imp 34230 89
imp 34231 89
imp 34226 34232
imp 34233 89
= 7 34191
imp 34235 89
all 34236
imp 34237 89
+ 34196 5
= 2085 34239
imp 34240 89
all 34241
imp 34242 89
imp 34243 89
imp 34238 34244
imp 34245 89
imp 34246 89
imp 34234 34247
imp 34248 89
imp 34249 89
imp 34222 34250
imp 34251 89
imp 34252 1726
imp 34210 34253
all 34254
all 34255
s 32401
* 34257 2085
s 34258
= 2078 34259
imp 34260 89
all 34261
imp 34262 89
* 1 34259
+ 34264 519
= 2402 34265
imp 34266 89
all 34267
imp 34268 89
imp 34269 89
imp 34263 34270
imp 34271 89
+ 32401 51
s 34273
* 34274 2085
s 34275
= 1619 34276
imp 34277 89
all 34278
imp 34279 89
* 1 34276
+ 34281 512
= 2402 34282
imp 34283 89
all 34284
imp 34285 89
imp 34286 89
imp 34280 34287
imp 34288 89
+ 32401 792
s 34290
* 34291 2085
s 34292
= 562 34293
imp 34294 89
all 34295
imp 34296 89
* 1 34293
+ 34298 127
= 2402 34299
imp 34300 89
all 34301
imp 34302 89
imp 34303 89
imp 34297 34304
imp 34305 89
imp 34306 89
imp 34289 34307
imp 34308 89
imp 34309 89
imp 34272 34310
imp 34311 89
= 665 34259
imp 34313 89
all 34314
imp 34315 89
+ 34264 112
= 2402 34317
imp 34318 89
all 34319
imp 34320 89
imp 34321 89
imp 34316 34322
imp 34323 89
= 169 34276
imp 34325 89
all 34326
imp 34327 89
+ 34281 17
= 2402 34329
imp 34330 89
all 34331
imp 34332 89
imp 34333 89
imp 34328 34334
imp 34335 89
= 7 34293
imp 34337 89
all 34338
imp 34339 89
+ 34298 5
= 2402 34341
imp 34342 89
all 34343
imp 34344 89
imp 34345 89
imp 34340 34346
imp 34347 89
imp 34348 89
imp 34336 34349
imp 34350 89
imp 34351 89
imp 34324 34352
imp 34353 89
= 512 17
= 364 5
imp 34356 1721
imp 34357 89
imp 34358 89
imp 34355 34359
imp 34360 89
imp 34354 34361
imp 34312 34362
all 34363
all 34364
all 34365
s 32516
* 34367 2402
s 34368
= 4099 34369
imp 34370 89
all 34371
imp 34372 89
* 1 34369
+ 34374 690
= 2880 34375
imp 34376 89
all 34377
imp 34378 89
imp 34379 89
imp 34373 34380
imp 34381 89
+ 32516 51
s 34383
* 34384 2402
s 34385
= 1374 34386
imp 34387 89
all 34388
imp 34389 89
* 1 34386
+ 34391 364
= 2880 34392
imp 34393 89
all 34394
imp 34395 89
imp 34396 89
imp 34390 34397
imp 34398 89
+ 32516 792
s 34400
* 34401 2402
s 34402
= 562 34403
imp 34404 89
all 34405
imp 34406 89
* 1 34403
+ 34408 127
= 2880 34409
imp 34410 89
all 34411
imp 34412 89
imp 34413 89
imp 34407 34414
imp 34415 89
imp 34416 89
imp 34399 34417
imp 34418 89
imp 34419 89
imp 34382 34420
imp 34421 89
= 665 34369
imp 34423 89
all 34424
imp 34425 89
+ 34374 112
= 2880 34427
imp 34428 89
all 34429
imp 34430 89
imp 34431 89
imp 34426 34432
imp 34433 89
= 169 34386
imp 34435 89
all 34436
imp 34437 89
+ 34391 17
= 2880 34439
imp 34440 89
all 34441
imp 34442 89
imp 34443 89
imp 34438 34444
imp 34445 89
= 7 34403
imp 34447 89
all 34448
imp 34449 89
+ 34408 5
= 2880 34451
imp 34452 89
all 34453
imp 34454 89
imp 34455 89
imp 34450 34456
imp 34457 89
imp 34458 89
imp 34446 34459
imp 34460 89
imp 34461 89
imp 34434 34462
imp 34463 89
= 519 17
imp 34465 1724
imp 34466 89
imp 34464 34467
imp 34422 34468
all 34469
all 34470
all 34471
all 34472
s 32602
* 34474 2880
s 34475
= 1619 34476
imp 34477 89
all 34478
imp 34479 89
* 1 34476
+ 34481 512
= 2887 34482
imp 34483 89
all 34484
imp 34485 89
imp 34486 89
imp 34480 34487
imp 34488 89
+ 32602 51
s 34490
* 34491 2880
s 34492
= 1374 34493
imp 34494 89
all 34495
imp 34496 89
* 1 34493
+ 34498 364
= 2887 34499
imp 34500 89
all 34501
imp 34502 89
imp 34503 89
imp 34497 34504
imp 34505 89
+ 32602 792
s 34507
* 34508 2880
s 34509
= 562 34510
imp 34511 89
all 34512
imp 34513 89
* 1 34510
+ 34515 127
= 2887 34516
imp 34517 89
all 34518
imp 34519 89
imp 34520 89
imp 34514 34521
imp 34522 89
imp 34523 89
imp 34506 34524
imp 34525 89
imp 34526 89
imp 34489 34527
imp 34528 89
= 665 34476
imp 34530 89
all 34531
imp 34532 89
+ 34481 112
= 2887 34534
imp 34535 89
all 34536
imp 34537 89
imp 34538 89
imp 34533 34539
imp 34540 89
= 169 34493
imp 34542 89
all 34543
imp 34544 89
+ 34498 17
= 2887 34546
imp 34547 89
all 34548
imp 34549 89
imp 34550 89
imp 34545 34551
imp 34552 89
= 7 34510
imp 34554 89
all 34555
imp 34556 89
+ 34515 5
= 2887 34558
imp 34559 89
all 34560
imp 34561 89
imp 34562 89
imp 34557 34563
imp 34564 89
imp 34565 89
imp 34553 34566
imp 34567 89
imp 34568 89
imp 34541 34569
imp 34570 89
imp 34571 1726
imp 34529 34572
all 34573
all 34574
all 34575
all 34576
all 34577
* 1620 2887
s 34579
= 1619 34580
imp 34581 89
all 34582
imp 34583 89
* 1 34580
+ 34585 512
= 8210 34586
imp 34587 89
all 34588
imp 34589 89
imp 34590 89
imp 34584 34591
imp 34592 89
* 1637 2887
s 34594
= 1374 34595
imp 34596 89
all 34597
imp 34598 89
* 1 34595
+ 34600 364
= 8210 34601
imp 34602 89
all 34603
imp 34604 89
imp 34605 89
imp 34599 34606
imp 34607 89
* 1654 2887
s 34609
= 562 34610
imp 34611 89
all 34612
imp 34613 89
* 1 34610
+ 34615 127
= 8210 34616
imp 34617 89
all 34618
imp 34619 89
imp 34620 89
imp 34614 34621
imp 34622 89
imp 34623 89
imp 34608 34624
imp 34625 89
imp 34626 89
imp 34593 34627
imp 34628 89
= 665 34580
imp 34630 89
all 34631
imp 34632 89
+ 34585 112
= 8210 34634
imp 34635 89
all 34636
imp 34637 89
imp 34638 89
imp 34633 34639
imp 34640 89
= 169 34595
imp 34642 89
all 34643
imp 34644 89
+ 34600 17
= 8210 34646
imp 34647 89
all 34648
imp 34649 89
imp 34650 89
imp 34645 34651
imp 34652 89
= 7 34610
imp 34654 89
all 34655
imp 34656 89
+ 34615 5
= 8210 34658
imp 34659 89
all 34660
imp 34661 89
imp 34662 89
imp 34657 34663
imp 34664 89
imp 34665 89
imp 34653 34666
imp 34667 89
imp 34668 89
imp 34641 34669
imp 34670 89
imp 34671 1726
imp 34629 34672
all 34673
all 34674
all 34675
all 34676
all 34677
all 34678
= 8449 1628
imp 34680 89
all 34681
imp 34682 89
imp 34683 89
imp 1626 34684
imp 34685 89
= 8449 1645
imp 34687 89
all 34688
imp 34689 89
imp 34690 89
imp 1643 34691
imp 34692 89
= 8449 1662
imp 34694 89
all 34695
imp 34696 89
imp 34697 89
imp 1660 34698
imp 34699 89
imp 34700 89
imp 34693 34701
imp 34702 89
imp 34703 89
imp 34686 34704
imp 34705 89
= 8449 1680
imp 34707 89
all 34708
imp 34709 89
imp 34710 89
imp 1679 34711
imp 34712 89
= 8449 1692
imp 34714 89
all 34715
imp 34716 89
imp 34717 89
imp 1691 34718
imp 34719 89
= 8449 1704
imp 34721 89
all 34722
imp 34723 89
imp 34724 89
imp 1703 34725
imp 34726 89
imp 34727 89
imp 34720 34728
imp 34729 89
imp 34730 89
imp 34713 34731
imp 34732 89
imp 34733 1726
imp 34706 34734
all 34735
all 34736
all 34737
all 34738
all 34739
all 34740
all 34741
spec 1736 739 4778
spec 34742 690 34743
spec 34679 519 34744
spec 34578 17 34745
spec 34473 5 34746
spec 34366 1 34747
spec 34256 512 34748
spec 34159 364 34749
spec 34055 127 34750
mp 33719 34751 4778
mp 33977 34752 4778
mp 33728 33935 34753
intro 34754
subst 1932 112 519 4778 4778
mp 33719 34755 34756
mp 2517 4778 34757
intro 34758
mp 32275 33705 34759
intro 34760
dne 34761
intro 34762
intro 34763
gen 34764
gen 34765
gen 34766
gen 34767
intro 34768
intro 34769
intro 34770
intro 34771
gen 34772
gen 34773
gen 34774
gen 34775
gen 34776
gen 34777
gen 34778
gen 34779
mp 3335 32273 34780
intro 34781
imp 2777 89
= 4478 127
imp 34784 89
all 34785
imp 18960 89
= 8 364
imp 34788 89
all 34789
imp 34790 89
imp 34787 34791
spec 776 112 4778
spec 34792 364 34793
mp 34783 34794 4778
imp 5270 15680
= 562 1913
imp 34797 89
all 34798
imp 34799 89
+ 1918 127
= 1216 34801
imp 34802 89
all 34803
imp 34804 89
imp 34805 89
imp 34800 34806
imp 34807 89
imp 34808 89
imp 2045 34809
imp 34810 89
imp 34811 89
imp 2033 34812
imp 34813 89
imp 34814 89
imp 15919 34815
imp 34816 89
imp 34817 89
all 34818
imp 34819 89
imp 5270 34820
imp 5336 34821
all 34822
= 4099 2080
imp 34824 89
all 34825
imp 34826 89
+ 2086 690
= 2085 34828
imp 34829 89
all 34830
imp 34831 89
imp 34832 89
imp 34827 34833
imp 34834 89
imp 34835 2128
imp 34836 89
imp 34837 89
imp 31965 34838
imp 34839 89
imp 34840 89
all 34841
imp 34842 89
= 1619 2111
imp 34844 89
all 34845
imp 34846 89
+ 2116 512
= 2085 34848
imp 34849 89
all 34850
imp 34851 89
imp 34852 89
imp 34847 34853
imp 34854 89
imp 34855 89
imp 2160 34856
imp 34857 89
imp 34858 89
imp 2148 34859
imp 34860 89
imp 34861 89
imp 31965 34862
imp 34863 89
imp 34864 89
all 34865
imp 34866 89
imp 34867 89
imp 34843 34868
imp 34869 89
imp 34870 89
all 34871
imp 34872 89
imp 5336 34873
imp 31961 34874
all 34875
all 34876
imp 34877 89
imp 34823 34878
imp 34879 89
imp 34880 89
imp 34796 34881
imp 34882 89
imp 5716 15681
imp 2365 2663
imp 34885 89
imp 34886 89
imp 2350 34887
imp 34888 89
imp 34889 89
imp 423 34890
imp 34891 89
imp 34892 89
all 34893
imp 34894 89
imp 5716 34895
imp 5777 34896
all 34897
= 4484 2397
imp 34899 89
all 34900
imp 34901 89
+ 2403 739
= 2402 34903
imp 34904 89
all 34905
imp 34906 89
imp 34907 89
imp 34902 34908
imp 34909 89
imp 34910 2445
imp 34911 89
imp 34912 89
imp 1749 34913
imp 34914 89
imp 34915 89
all 34916
imp 34917 89
= 2078 2428
imp 34919 89
all 34920
imp 34921 89
+ 2433 519
= 2402 34923
imp 34924 89
all 34925
imp 34926 89
imp 34927 89
imp 34922 34928
imp 34929 89
imp 34930 89
imp 2477 34931
imp 34932 89
imp 34933 89
imp 2465 34934
imp 34935 89
imp 34936 89
imp 1749 34937
imp 34938 89
imp 34939 89
all 34940
imp 34941 89
imp 34942 89
imp 34918 34943
imp 34944 89
imp 34945 89
all 34946
imp 34947 89
imp 5777 34948
imp 32073 34949
all 34950
all 34951
imp 34952 89
imp 34898 34953
imp 34954 89
imp 34955 89
imp 34884 34956
imp 34957 89
= 562 2111
imp 34959 89
all 34960
imp 34961 89
+ 2116 127
= 2085 34963
imp 34964 89
all 34965
imp 34966 89
imp 34967 89
imp 34962 34968
imp 34969 89
imp 34970 89
imp 3414 34971
imp 34972 89
imp 34973 89
imp 3402 34974
imp 34975 89
imp 34976 89
imp 423 34977
imp 34978 89
imp 34979 89
all 34980
imp 34981 89
imp 5270 34982
imp 5336 34983
all 34984
imp 1749 32371
imp 34986 89
imp 34987 89
all 34988
imp 34989 89
= 1619 3473
imp 34991 89
all 34992
imp 34993 89
+ 3478 512
= 2880 34995
imp 34996 89
all 34997
imp 34998 89
imp 34999 89
imp 34994 35000
imp 35001 89
imp 35002 89
imp 3522 35003
imp 35004 89
imp 35005 89
imp 3510 35006
imp 35007 89
imp 35008 89
imp 1749 35009
imp 35010 89
imp 35011 89
all 35012
imp 35013 89
imp 35014 89
imp 34990 35015
imp 35016 89
imp 35017 89
all 35018
imp 35019 89
imp 5336 35020
imp 31961 35021
all 35022
all 35023
imp 35024 89
imp 34985 35025
imp 35026 89
imp 35027 89
imp 34796 35028
imp 35029 89
+ 12015 17
s 35031
* 35032 1154
s 35033
= 7 35034
imp 35035 89
all 35036
imp 35037 89
* 1 35034
+ 35039 5
= 1216 35040
imp 35041 89
all 35042
imp 35043 89
imp 35044 89
imp 35038 35045
imp 35046 89
imp 8591 35047
imp 1370 35048
all 35049
all 35050
= 169 12015
imp 35052 89
all 35053
imp 35054 89
+ 12130 17
s 35056
* 35057 1216
s 35058
= 7 35059
imp 35060 89
all 35061
imp 35062 89
* 1 35059
+ 35064 5
= 1453 35065
imp 35066 89
all 35067
imp 35068 89
imp 35069 89
imp 35063 35070
imp 35071 89
imp 9573 35072
imp 35055 35073
all 35074
all 35075
= 25 519
imp 35077 89
all 35078
imp 35079 89
imp 5716 5714
imp 15828 2871
imp 35082 89
imp 35083 89
all 35084
imp 35085 89
imp 5716 35086
imp 5777 35087
all 35088
imp 2021 32485
imp 35090 89
imp 35091 89
all 35092
imp 35093 89
imp 2021 2981
imp 35095 89
imp 35096 89
all 35097
imp 35098 89
imp 35099 89
imp 35094 35100
imp 35101 89
imp 35102 89
all 35103
imp 35104 89
imp 5777 35105
imp 32073 35106
all 35107
all 35108
imp 35109 89
imp 35089 35110
imp 35111 89
imp 35112 89
imp 35081 35113
imp 35114 89
+ 1154 127
= 7 35116
imp 35117 89
all 35118
imp 35119 89
imp 35120 2387
imp 35121 89
imp 35122 89
all 35123
imp 35124 89
imp 5716 35125
imp 5777 35126
all 35127
+ 1453 512
= 7 35129
imp 35130 89
all 35131
imp 35132 89
imp 35133 34913
imp 35134 89
imp 35135 89
all 35136
imp 35137 89
imp 35133 2496
imp 35139 89
imp 35140 89
all 35141
imp 35142 89
imp 35143 89
imp 35138 35144
imp 35145 89
imp 35146 89
all 35147
imp 35148 89
imp 5777 35149
imp 32073 35150
all 35151
all 35152
imp 35153 89
imp 35128 35154
imp 35155 89
imp 35156 89
imp 35081 35157
imp 35158 89
imp 35115 35159
imp 35080 35160
imp 35076 35161
+ 12246 17
s 35163
* 35164 1453
s 35165
= 7 35166
imp 35167 89
all 35168
imp 35169 89
* 1 35166
+ 35171 5
= 2085 35172
imp 35173 89
all 35174
imp 35175 89
imp 35176 89
imp 35170 35177
imp 35178 89
imp 13750 35179
imp 32283 35180
all 35181
all 35182
= 113 690
imp 35184 89
all 35185
imp 35186 89
imp 15684 2015
imp 1749 8195
imp 35189 89
imp 35190 89
all 35191
imp 35192 89
imp 2014 35193
imp 15712 35194
all 35195
= 519 6
= 4528 8205
imp 35198 89
all 35199
imp 35200 89
+ 8211 1154
= 8210 35202
imp 35203 89
all 35204
imp 35205 89
imp 35206 89
imp 35201 35207
imp 35208 89
imp 35209 8253
imp 35210 89
imp 35211 89
imp 15919 35212
imp 35213 89
imp 35214 89
all 35215
imp 35216 89
imp 15919 8304
imp 35218 89
imp 35219 89
all 35220
imp 35221 89
imp 35222 89
imp 35217 35223
imp 35224 89
imp 35225 89
all 35226
imp 35227 89
imp 2017 35228
imp 35197 35229
all 35230
all 35231
imp 35232 89
imp 35196 35233
imp 35234 89
imp 35235 89
imp 35188 35236
imp 35237 89
+ 1216 364
= 7 35239
imp 35240 89
all 35241
imp 35242 89
imp 35243 3433
imp 35244 89
imp 35245 89
all 35246
imp 35247 89
imp 2014 35248
imp 15712 35249
all 35250
+ 2085 519
= 7 35252
imp 35253 89
all 35254
imp 35255 89
= 4528 3443
imp 35257 89
all 35258
imp 35259 89
+ 3448 1154
= 2880 35261
imp 35262 89
all 35263
imp 35264 89
imp 35265 89
imp 35260 35266
imp 35267 89
imp 35268 3490
imp 35269 89
imp 35270 89
imp 35256 35271
imp 35272 89
imp 35273 89
all 35274
imp 35275 89
imp 35256 3541
imp 35277 89
imp 35278 89
all 35279
imp 35280 89
imp 35281 89
imp 35276 35282
imp 35283 89
imp 35284 89
all 35285
imp 35286 89
imp 2017 35287
imp 35197 35288
all 35289
all 35290
imp 35291 89
imp 35251 35292
imp 35293 89
imp 35294 89
imp 35188 35295
imp 35296 89
imp 35238 35297
imp 35187 35298
imp 35183 35299
all 35300
+ 32401 17
s 35302
* 35303 2085
s 35304
= 7 35305
imp 35306 89
all 35307
imp 35308 89
* 1 35305
+ 35310 5
= 2402 35311
imp 35312 89
all 35313
imp 35314 89
imp 35315 89
imp 35309 35316
imp 35317 89
imp 14183 35318
imp 32291 35319
all 35320
all 35321
= 128 739
imp 35323 89
all 35324
imp 35325 89
imp 35133 2871
imp 35327 89
imp 35328 89
all 35329
imp 35330 89
imp 2014 35331
imp 2017 35332
all 35333
+ 2402 690
= 7 35335
imp 35336 89
all 35337
imp 35338 89
imp 35339 2933
imp 35340 89
imp 35341 89
all 35342
imp 35343 89
imp 35339 2981
imp 35345 89
imp 35346 89
all 35347
imp 35348 89
imp 35349 89
imp 35344 35350
imp 35351 89
imp 35352 89
all 35353
imp 35354 89
imp 2017 35355
imp 2073 35356
all 35357
all 35358
imp 35359 89
imp 35334 35360
imp 35361 89
imp 35362 89
imp 2016 35363
imp 35364 89
imp 8564 35365
imp 35326 35366
imp 35322 35367
all 35368
all 35369
+ 32516 17
s 35371
* 35372 2402
s 35373
= 7 35374
imp 35375 89
all 35376
imp 35377 89
* 1 35374
+ 35379 5
= 2880 35380
imp 35381 89
all 35382
imp 35383 89
imp 35384 89
imp 35378 35385
imp 35386 89
imp 14210 35387
imp 32405 35388
all 35389
all 35390
= 128 1154
imp 35392 89
all 35393
imp 35394 89
+ 2085 512
= 7 35396
imp 35397 89
all 35398
imp 35399 89
imp 35400 8195
imp 35401 89
imp 35402 89
all 35403
imp 35404 89
imp 2014 35405
imp 2017 35406
all 35407
+ 2880 690
= 7 35409
imp 35410 89
all 35411
imp 35412 89
imp 35413 8256
imp 35414 89
imp 35415 89
all 35416
imp 35417 89
imp 35413 8304
imp 35419 89
imp 35420 89
all 35421
imp 35422 89
imp 35423 89
imp 35418 35424
imp 35425 89
imp 35426 89
all 35427
imp 35428 89
imp 2017 35429
imp 2073 35430
all 35431
all 35432
imp 35433 89
imp 35408 35434
imp 35435 89
imp 35436 89
imp 2016 35437
imp 35438 89
imp 8819 35439
imp 35395 35440
imp 35391 35441
all 35442
all 35443
all 35444
+ 32602 17
s 35446
* 35447 2880
s 35448
= 7 35449
imp 35450 89
all 35451
imp 35452 89
* 1 35449
+ 35454 5
= 2887 35455
imp 35456 89
all 35457
imp 35458 89
imp 35459 89
imp 35453 35460
imp 35461 89
imp 32621 35462
imp 1209 35463
all 35464
all 35465
+ 2402 512
= 7 35467
imp 35468 89
all 35469
imp 35470 89
imp 35471 8434
imp 35472 89
imp 35473 89
all 35474
imp 35475 89
imp 2014 35476
imp 2017 35477
all 35478
+ 2887 690
= 7 35480
imp 35481 89
all 35482
imp 35483 89
imp 35484 8495
imp 35485 89
imp 35486 89
all 35487
imp 35488 89
imp 35484 8543
imp 35490 89
imp 35491 89
all 35492
imp 35493 89
imp 35494 89
imp 35489 35495
imp 35496 89
imp 35497 89
all 35498
imp 35499 89
imp 2017 35500
imp 2073 35501
all 35502
all 35503
imp 35504 89
imp 35479 35505
imp 35506 89
imp 35507 89
imp 2016 35508
imp 35509 89
imp 14754 35510
imp 1745 35511
imp 35466 35512
all 35513
all 35514
all 35515
all 35516
* 1464 2887
s 35518
= 7 35519
imp 35520 89
all 35521
imp 35522 89
* 1 35519
+ 35524 5
= 8210 35525
imp 35526 89
all 35527
imp 35528 89
imp 35529 89
imp 35523 35530
imp 35531 89
imp 32650 35532
imp 1209 35533
all 35534
all 35535
imp 2522 8689
imp 35537 89
imp 35538 89
all 35539
imp 35540 89
imp 2014 35541
imp 2017 35542
all 35543
imp 2578 8750
imp 35545 89
imp 35546 89
all 35547
imp 35548 89
imp 2578 8798
imp 35550 89
imp 35551 89
all 35552
imp 35553 89
imp 35554 89
imp 35549 35555
imp 35556 89
imp 35557 89
all 35558
imp 35559 89
imp 2017 35560
imp 2073 35561
all 35562
all 35563
imp 35564 89
imp 35544 35565
imp 35566 89
imp 35567 89
imp 2016 35568
imp 35569 89
imp 15011 35570
imp 1745 35571
imp 35536 35572
all 35573
all 35574
all 35575
all 35576
all 35577
= 8449 1472
imp 35579 89
all 35580
imp 35581 89
imp 35582 89
imp 1470 35583
imp 35584 89
imp 32676 35585
imp 1209 35586
all 35587
all 35588
= 8449 2527
imp 35590 89
all 35591
imp 35592 89
imp 35593 89
imp 2526 35594
imp 35595 89
= 8449 2539
imp 35597 89
all 35598
imp 35599 89
imp 35600 89
imp 2538 35601
imp 35602 89
= 8449 2551
imp 35604 89
all 35605
imp 35606 89
imp 35607 89
imp 2550 35608
imp 35609 89
imp 35610 89
imp 35603 35611
imp 35612 89
imp 35613 89
imp 35596 35614
imp 35615 89
imp 35616 89
imp 2522 35617
imp 35618 89
imp 35619 89
all 35620
imp 35621 89
imp 2014 35622
imp 2017 35623
all 35624
= 8907 2583
imp 35626 89
all 35627
imp 35628 89
imp 35629 89
imp 2582 35630
imp 35631 89
= 8907 2595
imp 35633 89
all 35634
imp 35635 89
imp 35636 89
imp 2594 35637
imp 35638 89
= 8907 2607
imp 35640 89
all 35641
imp 35642 89
imp 35643 89
imp 2606 35644
imp 35645 89
imp 35646 89
imp 35639 35647
imp 35648 89
imp 35649 89
imp 35632 35650
imp 35651 89
imp 35652 89
imp 2578 35653
imp 35654 89
imp 35655 89
all 35656
imp 35657 89
= 8907 2631
imp 35659 89
all 35660
imp 35661 89
imp 35662 89
imp 2630 35663
imp 35664 89
= 8907 2643
imp 35666 89
all 35667
imp 35668 89
imp 35669 89
imp 2642 35670
imp 35671 89
= 8907 2655
imp 35673 89
all 35674
imp 35675 89
imp 35676 89
imp 2654 35677
imp 35678 89
imp 35679 89
imp 35672 35680
imp 35681 89
imp 35682 89
imp 35665 35683
imp 35684 89
imp 35685 89
imp 2578 35686
imp 35687 89
imp 35688 89
all 35689
imp 35690 89
imp 35691 89
imp 35658 35692
imp 35693 89
imp 35694 89
all 35695
imp 35696 89
imp 2017 35697
imp 2073 35698
all 35699
all 35700
imp 35701 89
imp 35625 35702
imp 35703 89
imp 35704 89
imp 2016 35705
imp 35706 89
imp 15377 35707
imp 1745 35708
imp 35589 35709
all 35710
all 35711
all 35712
all 35713
all 35714
all 35715
imp 32828 1479
imp 1209 35717
all 35718
all 35719
imp 33004 2690
imp 1745 35721
imp 35720 35722
all 35723
all 35724
all 35725
all 35726
all 35727
all 35728
all 35729
= 15262 1455
imp 35731 89
all 35732
imp 35733 89
imp 35734 89
imp 1452 35735
imp 35736 89
imp 35737 1479
imp 1209 35738
all 35739
all 35740
= 15262 2343
imp 35742 89
all 35743
imp 35744 89
imp 35745 89
imp 2341 35746
imp 35747 89
= 15262 2358
imp 35749 89
all 35750
imp 35751 89
imp 35752 89
imp 2356 35753
imp 35754 89
= 15262 2373
imp 35756 89
all 35757
imp 35758 89
imp 35759 89
imp 2371 35760
imp 35761 89
imp 35762 89
imp 35755 35763
imp 35764 89
imp 35765 89
imp 35748 35766
imp 35767 89
imp 35768 89
imp 2021 35769
imp 35770 89
imp 35771 89
all 35772
imp 35773 89
imp 2014 35774
imp 2017 35775
all 35776
= 33061 2404
imp 35778 89
all 35779
imp 35780 89
imp 35781 89
imp 2401 35782
imp 35783 89
= 33061 2419
imp 35785 89
all 35786
imp 35787 89
imp 35788 89
imp 2417 35789
imp 35790 89
= 33061 2434
imp 35792 89
all 35793
imp 35794 89
imp 35795 89
imp 2432 35796
imp 35797 89
imp 35798 89
imp 35791 35799
imp 35800 89
imp 35801 89
imp 35784 35802
imp 35803 89
imp 35804 89
imp 2077 35805
imp 35806 89
imp 35807 89
all 35808
imp 35809 89
= 33061 2458
imp 35811 89
all 35812
imp 35813 89
imp 35814 89
imp 2457 35815
imp 35816 89
= 33061 2470
imp 35818 89
all 35819
imp 35820 89
imp 35821 89
imp 2469 35822
imp 35823 89
= 33061 2482
imp 35825 89
all 35826
imp 35827 89
imp 35828 89
imp 2481 35829
imp 35830 89
imp 35831 89
imp 35824 35832
imp 35833 89
imp 35834 89
imp 35817 35835
imp 35836 89
imp 35837 89
imp 2077 35838
imp 35839 89
imp 35840 89
all 35841
imp 35842 89
imp 35843 89
imp 35810 35844
imp 35845 89
imp 35846 89
all 35847
imp 35848 89
imp 2017 35849
imp 2073 35850
all 35851
all 35852
imp 35853 89
imp 35777 35854
imp 35855 89
imp 35856 89
imp 2016 35857
imp 35858 89
imp 35859 2690
imp 1745 35860
imp 35741 35861
all 35862
all 35863
all 35864
all 35865
all 35866
all 35867
all 35868
all 35869
spec 2702 1154 4778
spec 35870 739 35871
spec 35730 690 35872
spec 35716 519 35873
spec 35578 512 35874
spec 35517 364 35875
spec 35445 1 35876
spec 35370 112 35877
spec 35301 17 35878
spec 35162 5 35879
mp 35051 35880 4778
spec 29869 364 29871
mp 102 35882 29873
mp 2021 35883 4778
mp 22455 35881 35884
* 15766 1216
s 35886
= 1374 35887
imp 35888 89
all 35889
imp 35890 89
* 1 35887
+ 35892 364
= 1453 35893
imp 35894 89
all 35895
imp 35896 89
imp 35897 89
imp 35891 35898
imp 35899 89
* 15783 1216
s 35901
= 562 35902
imp 35903 89
all 35904
imp 35905 89
* 1 35902
+ 35907 127
= 1453 35908
imp 35909 89
all 35910
imp 35911 89
imp 35912 89
imp 35906 35913
imp 35914 89
* 15800 1216
s 35916
= 7 35917
imp 35918 89
all 35919
imp 35920 89
* 1 35917
+ 35922 5
= 1453 35923
imp 35924 89
all 35925
imp 35926 89
imp 35927 89
imp 35921 35928
imp 35929 89
imp 35930 89
imp 35915 35931
imp 35932 89
imp 35933 89
imp 35900 35934
imp 35935 89
imp 35936 35115
imp 919 35937
* 9088 1453
s 35939
= 1619 35940
imp 35941 89
all 35942
imp 35943 89
* 1 35940
+ 35945 512
= 2085 35946
imp 35947 89
all 35948
imp 35949 89
imp 35950 89
imp 35944 35951
imp 35952 89
* 9105 1453
s 35954
= 169 35955
imp 35956 89
all 35957
imp 35958 89
* 1 35955
+ 35960 17
= 2085 35961
imp 35962 89
all 35963
imp 35964 89
imp 35965 89
imp 35959 35966
imp 35967 89
* 9122 1453
s 35969
= 7 35970
imp 35971 89
all 35972
imp 35973 89
* 1 35970
+ 35975 5
= 2085 35976
imp 35977 89
all 35978
imp 35979 89
imp 35980 89
imp 35974 35981
imp 35982 89
imp 35983 89
imp 35968 35984
imp 35985 89
imp 35986 89
imp 35953 35987
imp 35988 89
imp 35989 35238
imp 29841 35990
all 35991
= 562 1154
imp 35993 89
all 35994
imp 35995 89
imp 35996 8820
all 35997
all 35998
all 35999
spec 36000 1 4778
spec 17479 112 36001
spec 35992 17 36002
spec 35938 5 36003
mp 2021 36004 4778
* 1204 23923
s 36006
* 36007 690
s 36008
= 562 36009
imp 36010 89
all 36011
imp 36012 89
* 1 36009
+ 36014 127
= 739 36015
imp 36016 89
all 36017
imp 36018 89
imp 36019 89
imp 36013 36020
imp 36021 89
+ 36006 51
s 36023
* 36024 690
s 36025
= 665 36026
imp 36027 89
all 36028
imp 36029 89
* 1 36026
+ 36031 112
= 739 36032
imp 36033 89
all 36034
imp 36035 89
imp 36036 89
imp 36030 36037
imp 36038 89
+ 36006 792
s 36040
* 36041 690
s 36042
= 169 36043
imp 36044 89
all 36045
imp 36046 89
* 1 36043
+ 36048 17
= 739 36049
imp 36050 89
all 36051
imp 36052 89
imp 36053 89
imp 36047 36054
imp 36055 89
imp 36056 89
imp 36039 36057
imp 36058 89
imp 36059 89
imp 36022 36060
imp 36061 89
* 1204 12757
s 36063
* 36064 739
s 36065
= 1374 36066
imp 36067 89
all 36068
imp 36069 89
* 1 36066
+ 36071 364
= 1154 36072
imp 36073 89
all 36074
imp 36075 89
imp 36076 89
imp 36070 36077
imp 36078 89
+ 36063 51
s 36080
* 36081 739
s 36082
= 562 36083
imp 36084 89
all 36085
imp 36086 89
* 1 36083
+ 36088 127
= 1154 36089
imp 36090 89
all 36091
imp 36092 89
imp 36093 89
imp 36087 36094
imp 36095 89
+ 36063 792
s 36097
* 36098 739
s 36099
= 7 36100
imp 36101 89
all 36102
imp 36103 89
* 1 36100
+ 36105 5
= 1154 36106
imp 36107 89
all 36108
imp 36109 89
imp 36110 89
imp 36104 36111
imp 36112 89
imp 36113 89
imp 36096 36114
imp 36115 89
imp 36116 89
imp 36079 36117
imp 36118 89
imp 36119 35936
imp 919 36120
imp 35076 36121
+ 739 112
* 1204 36123
s 36124
* 36125 1154
s 36126
= 1619 36127
imp 36128 89
all 36129
imp 36130 89
* 1 36127
+ 36132 512
= 1216 36133
imp 36134 89
all 36135
imp 36136 89
imp 36137 89
imp 36131 36138
imp 36139 89
+ 36124 51
s 36141
* 36142 1154
s 36143
= 169 36144
imp 36145 89
all 36146
imp 36147 89
* 1 36144
+ 36149 17
= 1216 36150
imp 36151 89
all 36152
imp 36153 89
imp 36154 89
imp 36148 36155
imp 36156 89
+ 36124 792
s 36158
* 36159 1154
s 36160
= 7 36161
imp 36162 89
all 36163
imp 36164 89
* 1 36161
+ 36166 5
= 1216 36167
imp 36168 89
all 36169
imp 36170 89
imp 36171 89
imp 36165 36172
imp 36173 89
imp 36174 89
imp 36157 36175
imp 36176 89
imp 36177 89
imp 36140 36178
imp 36179 89
imp 36180 35989
imp 29841 36181
imp 35183 36182
all 36183
* 1204 35116
s 36185
* 36186 1216
s 36187
= 665 36188
imp 36189 89
all 36190
imp 36191 89
* 1 36188
+ 36193 112
= 1453 36194
imp 36195 89
all 36196
imp 36197 89
imp 36198 89
imp 36192 36199
imp 36200 89
+ 36185 51
s 36202
* 36203 1216
s 36204
= 169 36205
imp 36206 89
all 36207
imp 36208 89
* 1 36205
+ 36210 17
= 1453 36211
imp 36212 89
all 36213
imp 36214 89
imp 36215 89
imp 36209 36216
imp 36217 89
+ 36185 792
s 36219
* 36220 1216
s 36221
= 7 36222
imp 36223 89
all 36224
imp 36225 89
* 1 36222
+ 36227 5
= 1453 36228
imp 36229 89
all 36230
imp 36231 89
imp 36232 89
imp 36226 36233
imp 36234 89
imp 36235 89
imp 36218 36236
imp 36237 89
imp 36238 89
imp 36201 36239
imp 36240 89
imp 36241 8391
imp 3339 36242
imp 35322 36243
all 36244
all 36245
+ 1216 127
* 1204 36247
s 36248
* 36249 1453
s 36250
= 665 36251
imp 36252 89
all 36253
imp 36254 89
* 1 36251
+ 36256 112
= 2085 36257
imp 36258 89
all 36259
imp 36260 89
imp 36261 89
imp 36255 36262
imp 36263 89
+ 36248 51
s 36265
* 36266 1453
s 36267
= 169 36268
imp 36269 89
all 36270
imp 36271 89
* 1 36268
+ 36273 17
= 2085 36274
imp 36275 89
all 36276
imp 36277 89
imp 36278 89
imp 36272 36279
imp 36280 89
+ 36248 792
s 36282
* 36283 1453
s 36284
= 7 36285
imp 36286 89
all 36287
imp 36288 89
* 1 36285
+ 36290 5
= 2085 36291
imp 36292 89
all 36293
imp 36294 89
imp 36295 89
imp 36289 36296
imp 36297 89
imp 36298 89
imp 36281 36299
imp 36300 89
imp 36301 89
imp 36264 36302
imp 36303 89
imp 36304 8646
imp 35996 36305
imp 35391 36306
all 36307
all 36308
all 36309
+ 1453 127
* 1204 36311
s 36312
* 36313 2085
s 36314
= 665 36315
imp 36316 89
all 36317
imp 36318 89
* 1 36315
+ 36320 112
= 2402 36321
imp 36322 89
all 36323
imp 36324 89
imp 36325 89
imp 36319 36326
imp 36327 89
+ 36312 51
s 36329
* 36330 2085
s 36331
= 169 36332
imp 36333 89
all 36334
imp 36335 89
* 1 36332
+ 36337 17
= 2402 36338
imp 36339 89
all 36340
imp 36341 89
imp 36342 89
imp 36336 36343
imp 36344 89
+ 36312 792
s 36346
* 36347 2085
s 36348
= 7 36349
imp 36350 89
all 36351
imp 36352 89
* 1 36349
+ 36354 5
= 2402 36355
imp 36356 89
all 36357
imp 36358 89
imp 36359 89
imp 36353 36360
imp 36361 89
imp 36362 89
imp 36345 36363
imp 36364 89
imp 36365 89
imp 36328 36366
imp 36367 89
imp 36368 14582
imp 1233 36369
imp 35466 36370
all 36371
all 36372
all 36373
all 36374
* 1537 2402
s 36376
= 665 36377
imp 36378 89
all 36379
imp 36380 89
* 1 36377
+ 36382 112
= 2880 36383
imp 36384 89
all 36385
imp 36386 89
imp 36387 89
imp 36381 36388
imp 36389 89
* 1554 2402
s 36391
= 169 36392
imp 36393 89
all 36394
imp 36395 89
* 1 36392
+ 36397 17
= 2880 36398
imp 36399 89
all 36400
imp 36401 89
imp 36402 89
imp 36396 36403
imp 36404 89
* 1571 2402
s 36406
= 7 36407
imp 36408 89
all 36409
imp 36410 89
* 1 36407
+ 36412 5
= 2880 36413
imp 36414 89
all 36415
imp 36416 89
imp 36417 89
imp 36411 36418
imp 36419 89
imp 36420 89
imp 36405 36421
imp 36422 89
imp 36423 89
imp 36390 36424
imp 36425 89
imp 36426 14838
imp 1233 36427
imp 35536 36428
all 36429
all 36430
all 36431
all 36432
all 36433
= 2887 1545
imp 36435 89
all 36436
imp 36437 89
imp 36438 89
imp 1543 36439
imp 36440 89
= 2887 1562
imp 36442 89
all 36443
imp 36444 89
imp 36445 89
imp 1560 36446
imp 36447 89
= 2887 1579
imp 36449 89
all 36450
imp 36451 89
imp 36452 89
imp 1577 36453
imp 36454 89
imp 36455 89
imp 36448 36456
imp 36457 89
imp 36458 89
imp 36441 36459
imp 36460 89
imp 36461 15204
imp 1233 36462
imp 35589 36463
all 36464
all 36465
all 36466
all 36467
all 36468
all 36469
imp 1592 33630
imp 1233 36471
imp 35720 36472
all 36473
all 36474
all 36475
all 36476
all 36477
all 36478
all 36479
= 8907 1491
imp 36481 89
all 36482
imp 36483 89
imp 36484 89
imp 1489 36485
imp 36486 89
= 8907 1506
imp 36488 89
all 36489
imp 36490 89
imp 36491 89
imp 1504 36492
imp 36493 89
= 8907 1521
imp 36495 89
all 36496
imp 36497 89
imp 36498 89
imp 1519 36499
imp 36500 89
imp 36501 89
imp 36494 36502
imp 36503 89
imp 36504 89
imp 36487 36505
imp 36506 89
imp 1592 36507
imp 1233 36508
imp 35741 36509
all 36510
all 36511
all 36512
all 36513
all 36514
all 36515
all 36516
all 36517
spec 1617 1154 4778
spec 36518 739 36519
spec 36480 690 36520
spec 36470 519 36521
spec 36434 512 36522
spec 36375 364 36523
spec 36310 1 36524
spec 36246 112 36525
spec 36184 17 36526
spec 36122 5 36527
mp 35051 36528 4778
mp 2021 36529 4778
= 1374 1753
imp 36531 89
all 36532
imp 36533 89
+ 1758 364
= 1154 36535
imp 36536 89
all 36537
imp 36538 89
imp 36539 89
imp 36534 36540
imp 36541 89
= 562 1770
imp 36543 89
all 36544
imp 36545 89
+ 1775 127
= 1154 36547
imp 36548 89
all 36549
imp 36550 89
imp 36551 89
imp 36546 36552
imp 36553 89
imp 36554 2559
imp 36555 89
imp 36556 89
imp 36542 36557
imp 36558 89
= 1 23923
refl 4478
law 36561
subst 36560 4478 127 4778 36562
subst 36559 127 4478 36563 4778
mp 36062 36530 36564
mp 1932 36005 36565
mp 35030 35885 36566
subst 34958 4478 127 4778 36567
intro 36568
+ 5 519
s 36570
+ 36571 1
+ 512 519
= 36572 36573
imp 36574 89
all 36575
imp 36576 89
s 18
+ 36578 1
= 36579 23923
imp 36580 89
all 36581
imp 36582 89
imp 36583 919
spec 790 1 4778
spec 789 364 36585
spec 36584 512 36586
+ 17 690
s 36588
+ 36589 1
= 36590 5
imp 36591 89
all 36592
imp 36593 89
+ 364 512
spec 22053 364 22054
= 7 24000
imp 36597 89
all 36598
imp 36599 89
+ 1 512
= 364 1
spec 22053 1 22054
subst 36602 4478 36601 36603 36563
subst 36600 127 36601 36604 4778
subst 36594 3015 36595 36596 36605
mp 36577 36587 36606
mp 2021 36569 36607
mp 34883 4778 36608
intro 36609
gen 36610
mp 34786 34795 36611
intro 36612
dne 36613
mp 3104 4778 36614
intro 36615
imp 9573 1163
imp 1370 36617
all 36618
all 36619
imp 13750 1225
imp 35055 36621
all 36622
all 36623
= 12604 519
imp 36625 89
all 36626
imp 36627 89
imp 15919 2064
imp 36629 89
imp 36630 89
all 36631
imp 36632 89
imp 5270 36633
imp 5336 36634
all 36635
imp 31965 2179
imp 36637 89
imp 36638 89
all 36639
imp 36640 89
imp 36641 89
imp 34843 36642
imp 36643 89
imp 36644 89
all 36645
imp 36646 89
imp 5336 36647
imp 31961 36648
all 36649
all 36650
imp 36651 89
imp 36636 36652
imp 36653 89
imp 36654 89
imp 31952 36655
imp 36656 89
imp 32348 36657
imp 36628 36658
imp 36624 36659
imp 14183 1462
imp 32283 36661
all 36662
all 36663
= 4478 690
imp 36665 89
all 36666
imp 36667 89
imp 2077 2387
imp 36669 89
imp 36670 89
all 36671
imp 36672 89
imp 2014 36673
imp 5777 36674
all 36675
imp 32077 34913
imp 36677 89
imp 36678 89
all 36679
imp 36680 89
imp 32077 2496
imp 36682 89
imp 36683 89
all 36684
imp 36685 89
imp 36686 89
imp 36681 36687
imp 36688 89
imp 36689 89
all 36690
imp 36691 89
imp 2017 36692
imp 32073 36693
all 36694
all 36695
imp 36696 89
imp 36676 36697
imp 36698 89
imp 36699 89
imp 32064 36700
imp 36701 89
imp 32462 36702
imp 36668 36703
imp 36664 36704
all 36705
imp 14210 8591
imp 32291 36707
all 36708
all 36709
= 4473 739
imp 36711 89
all 36712
imp 36713 89
imp 31965 3433
imp 36715 89
imp 36716 89
all 36717
imp 36718 89
imp 2014 36719
imp 2017 36720
all 36721
imp 32188 3493
imp 36723 89
imp 36724 89
all 36725
imp 36726 89
imp 32188 3541
imp 36728 89
imp 36729 89
all 36730
imp 36731 89
imp 36732 89
imp 36727 36733
imp 36734 89
imp 36735 89
all 36736
imp 36737 89
imp 2017 36738
imp 2073 36739
all 36740
all 36741
imp 36742 89
imp 36722 36743
imp 36744 89
imp 36745 89
imp 2016 36746
imp 36747 89
imp 32562 36748
imp 36714 36749
imp 36710 36750
all 36751
all 36752
imp 32621 9573
imp 32405 36754
all 36755
all 36756
imp 14754 3002
imp 35395 36758
imp 36757 36759
all 36760
all 36761
all 36762
imp 32650 13750
imp 1209 36764
all 36765
all 36766
imp 15011 8325
imp 1745 36768
imp 36767 36769
all 36770
all 36771
all 36772
all 36773
= 2887 741
imp 36775 89
all 36776
imp 36777 89
imp 36778 89
imp 738 36779
imp 36780 89
imp 32676 36781
imp 1209 36782
all 36783
all 36784
= 2887 2205
imp 36786 89
all 36787
imp 36788 89
imp 36789 89
imp 2204 36790
imp 36791 89
= 2887 2217
imp 36793 89
all 36794
imp 36795 89
imp 36796 89
imp 2216 36797
imp 36798 89
= 2887 2229
imp 36800 89
all 36801
imp 36802 89
imp 36803 89
imp 2228 36804
imp 36805 89
imp 36806 89
imp 36799 36807
imp 36808 89
imp 36809 89
imp 36792 36810
imp 36811 89
imp 36812 89
imp 2021 36813
imp 36814 89
imp 36815 89
all 36816
imp 36817 89
imp 2014 36818
imp 2017 36819
all 36820
= 8449 2256
imp 36822 89
all 36823
imp 36824 89
imp 36825 89
imp 2255 36826
imp 36827 89
= 8449 1904
imp 36829 89
all 36830
imp 36831 89
imp 36832 89
imp 1902 36833
imp 36834 89
= 8449 1919
imp 36836 89
all 36837
imp 36838 89
imp 36839 89
imp 1917 36840
imp 36841 89
imp 36842 89
imp 36835 36843
imp 36844 89
imp 36845 89
imp 36828 36846
imp 36847 89
imp 36848 89
imp 2077 36849
imp 36850 89
imp 36851 89
all 36852
imp 36853 89
= 8449 1889
imp 36855 89
all 36856
imp 36857 89
imp 36858 89
imp 1887 36859
imp 36860 89
= 8449 2276
imp 36862 89
all 36863
imp 36864 89
imp 36865 89
imp 2275 36866
imp 36867 89
= 8449 2288
imp 36869 89
all 36870
imp 36871 89
imp 36872 89
imp 2287 36873
imp 36874 89
imp 36875 89
imp 36868 36876
imp 36877 89
imp 36878 89
imp 36861 36879
imp 36880 89
imp 36881 89
imp 2077 36882
imp 36883 89
imp 36884 89
all 36885
imp 36886 89
imp 36887 89
imp 36854 36888
imp 36889 89
imp 36890 89
all 36891
imp 36892 89
imp 2017 36893
imp 2073 36894
all 36895
all 36896
imp 36897 89
imp 36821 36898
imp 36899 89
imp 36900 89
imp 2016 36901
imp 36902 89
imp 15377 36903
imp 1745 36904
imp 36785 36905
all 36906
all 36907
all 36908
all 36909
all 36910
spec 33013 519 33155
spec 36911 512 36912
spec 36774 364 36913
spec 36763 112 36914
spec 36753 17 36915
spec 36706 5 36916
spec 36660 1 36917
mp 36620 36918 4778
spec 33173 364 33174
mp 33167 36920 33176
mp 2777 36921 4778
mp 22413 36919 36922
= 1374 519
imp 36924 89
all 36925
imp 36926 89
imp 36927 33235
= 1619 690
imp 36929 89
all 36930
imp 36931 89
imp 36932 33292
all 36933
= 2078 739
imp 36935 89
all 36936
imp 36937 89
imp 36938 33350
all 36939
all 36940
imp 35996 14755
all 36942
all 36943
all 36944
spec 36945 112 4778
spec 36941 17 36946
spec 36934 5 36947
spec 36928 1 36948
mp 2777 36949 4778
* 9293 690
s 36951
= 562 36952
imp 36953 89
all 36954
imp 36955 89
* 1 36952
+ 36957 127
= 739 36958
imp 36959 89
all 36960
imp 36961 89
imp 36962 89
imp 36956 36963
imp 36964 89
* 9310 690
s 36966
= 665 36967
imp 36968 89
all 36969
imp 36970 89
* 1 36967
+ 36972 112
= 739 36973
imp 36974 89
all 36975
imp 36976 89
imp 36977 89
imp 36971 36978
imp 36979 89
* 9327 690
s 36981
= 7 36982
imp 36983 89
all 36984
imp 36985 89
* 1 36982
+ 36987 5
= 739 36988
imp 36989 89
all 36990
imp 36991 89
imp 36992 89
imp 36986 36993
imp 36994 89
imp 36995 89
imp 36980 36996
imp 36997 89
imp 36998 89
imp 36965 36999
imp 37000 89
imp 37001 33234
imp 36927 37002
imp 36624 37003
* 1376 739
s 37005
= 1374 37006
imp 37007 89
all 37008
imp 37009 89
* 1 37006
+ 37011 364
= 1154 37012
imp 37013 89
all 37014
imp 37015 89
imp 37016 89
imp 37010 37017
imp 37018 89
* 1393 739
s 37020
= 169 37021
imp 37022 89
all 37023
imp 37024 89
* 1 37021
+ 37026 17
= 1154 37027
imp 37028 89
all 37029
imp 37030 89
imp 37031 89
imp 37025 37032
imp 37033 89
* 1410 739
s 37035
= 7 37036
imp 37037 89
all 37038
imp 37039 89
* 1 37036
+ 37041 5
= 1154 37042
imp 37043 89
all 37044
imp 37045 89
imp 37046 89
imp 37040 37047
imp 37048 89
imp 37049 89
imp 37034 37050
imp 37051 89
imp 37052 89
imp 37019 37053
imp 37054 89
imp 37055 33291
imp 36932 37056
imp 36664 37057
all 37058
* 1620 1154
s 37060
= 665 37061
imp 37062 89
all 37063
imp 37064 89
* 1 37061
+ 37066 112
= 1216 37067
imp 37068 89
all 37069
imp 37070 89
imp 37071 89
imp 37065 37072
imp 37073 89
* 1637 1154
s 37075
= 169 37076
imp 37077 89
all 37078
imp 37079 89
* 1 37076
+ 37081 17
= 1216 37082
imp 37083 89
all 37084
imp 37085 89
imp 37086 89
imp 37080 37087
imp 37088 89
* 1654 1154
s 37090
= 7 37091
imp 37092 89
all 37093
imp 37094 89
* 1 37091
+ 37096 5
= 1216 37097
imp 37098 89
all 37099
imp 37100 89
imp 37101 89
imp 37095 37102
imp 37103 89
imp 37104 89
imp 37089 37105
imp 37106 89
imp 37107 89
imp 37074 37108
imp 37109 89
imp 37110 33349
imp 36938 37111
imp 36710 37112
all 37113
all 37114
imp 2828 14582
imp 35996 37116
imp 36757 37117
all 37118
all 37119
all 37120
imp 8152 14838
imp 1233 37122
imp 36767 37123
all 37124
all 37125
all 37126
all 37127
= 2402 1298
imp 37129 89
all 37130
imp 37131 89
imp 37132 89
imp 1296 37133
imp 37134 89
= 2402 1313
imp 37136 89
all 37137
imp 37138 89
imp 37139 89
imp 1311 37140
imp 37141 89
= 2402 1328
imp 37143 89
all 37144
imp 37145 89
imp 37146 89
imp 1326 37147
imp 37148 89
imp 37149 89
imp 37142 37150
imp 37151 89
imp 37152 89
imp 37135 37153
imp 37154 89
imp 37155 15204
imp 1233 37156
imp 36785 37157
all 37158
all 37159
all 37160
all 37161
all 37162
spec 33639 519 33678
spec 37163 512 37164
spec 37128 364 37165
spec 37121 112 37166
spec 37115 17 37167
spec 37059 5 37168
spec 37004 1 37169
mp 36620 37170 4778
mp 2777 37171 4778
mp 3070 37172 4778
mp 2828 36950 37173
mp 3002 36923 37174
mp 3104 4778 37175
intro 37176
mp 34783 36616 37177
intro 37178
dne 37179
intro 37180
intro 37181
gen 37182
gen 37183
gen 37184
gen 37185
intro 37186
intro 37187
intro 37188
intro 37189
gen 37190
gen 37191
gen 37192
gen 37193
gen 37194
gen 37195
gen 37196
gen 37197
mp 3122 34782 37198
intro 37199
imp 1462 1163
imp 1370 37201
all 37202
all 37203
= 12604 512
imp 37205 89
all 37206
imp 37207 89
imp 15919 2387
imp 37209 89
imp 37210 89
all 37211
imp 37212 89
imp 5270 37213
imp 5336 37214
all 37215
= 4099 2397
imp 37217 89
all 37218
imp 37219 89
+ 2403 690
= 2402 37221
imp 37222 89
all 37223
imp 37224 89
imp 37225 89
imp 37220 37226
imp 37227 89
imp 37228 2445
imp 37229 89
imp 37230 89
imp 31965 37231
imp 37232 89
imp 37233 89
all 37234
imp 37235 89
imp 31965 2496
imp 37237 89
imp 37238 89
all 37239
imp 37240 89
imp 37241 89
imp 37236 37242
imp 37243 89
imp 37244 89
all 37245
imp 37246 89
imp 5336 37247
imp 31961 37248
all 37249
all 37250
imp 37251 89
imp 37216 37252
imp 37253 89
imp 37254 89
imp 31952 37255
imp 37256 89
imp 15919 2565
imp 37258 89
imp 37259 89
all 37260
imp 37261 89
imp 5270 37262
imp 5336 37263
all 37264
= 4099 2337
imp 37266 89
all 37267
imp 37268 89
+ 2342 690
= 1453 37270
imp 37271 89
all 37272
imp 37273 89
imp 37274 89
imp 37269 37275
imp 37276 89
imp 37277 2618
imp 37278 89
imp 37279 89
imp 31965 37280
imp 37281 89
imp 37282 89
all 37283
imp 37284 89
imp 31965 2669
imp 37286 89
imp 37287 89
all 37288
imp 37289 89
imp 37290 89
imp 37285 37291
imp 37292 89
imp 37293 89
all 37294
imp 37295 89
imp 5336 37296
imp 31961 37297
all 37298
all 37299
imp 37300 89
imp 37265 37301
imp 37302 89
imp 37303 89
imp 31952 37304
imp 37305 89
imp 37257 37306
imp 37208 37307
imp 37204 37308
imp 8591 1225
imp 35055 37310
all 37311
all 37312
= 4478 519
imp 37314 89
all 37315
imp 37316 89
imp 2077 3433
imp 37318 89
imp 37319 89
all 37320
imp 37321 89
imp 2014 37322
imp 5777 37323
all 37324
= 4484 3443
imp 37326 89
all 37327
imp 37328 89
+ 3448 739
= 2880 37330
imp 37331 89
all 37332
imp 37333 89
imp 37334 89
imp 37329 37335
imp 37336 89
imp 37337 3490
imp 37338 89
imp 37339 89
imp 32077 37340
imp 37341 89
imp 37342 89
all 37343
imp 37344 89
imp 32077 3541
imp 37346 89
imp 37347 89
all 37348
imp 37349 89
imp 37350 89
imp 37345 37351
imp 37352 89
imp 37353 89
all 37354
imp 37355 89
imp 2017 37356
imp 32073 37357
all 37358
all 37359
imp 37360 89
imp 37325 37361
imp 37362 89
imp 37363 89
imp 32064 37364
imp 37365 89
imp 2077 2064
imp 37367 89
imp 37368 89
all 37369
imp 37370 89
imp 2014 37371
imp 5777 37372
all 37373
= 4484 2080
imp 37375 89
all 37376
imp 37377 89
+ 2086 739
= 2085 37379
imp 37380 89
all 37381
imp 37382 89
imp 37383 89
imp 37378 37384
imp 37385 89
imp 37386 2128
imp 37387 89
imp 37388 89
imp 32077 37389
imp 37390 89
imp 37391 89
all 37392
imp 37393 89
imp 32077 2179
imp 37395 89
imp 37396 89
all 37397
imp 37398 89
imp 37399 89
imp 37394 37400
imp 37401 89
imp 37402 89
all 37403
imp 37404 89
imp 2017 37405
imp 32073 37406
all 37407
all 37408
imp 37409 89
imp 37374 37410
imp 37411 89
imp 37412 89
imp 32064 37413
imp 37414 89
imp 37366 37415
imp 37317 37416
imp 37313 37417
all 37418
= 4473 690
imp 37420 89
all 37421
imp 37422 89
imp 31965 2871
imp 37424 89
imp 37425 89
all 37426
imp 37427 89
imp 2014 37428
imp 2017 37429
all 37430
imp 32188 2933
imp 37432 89
imp 37433 89
all 37434
imp 37435 89
imp 32188 2981
imp 37437 89
imp 37438 89
all 37439
imp 37440 89
imp 37441 89
imp 37436 37442
imp 37443 89
imp 37444 89
all 37445
imp 37446 89
imp 2017 37447
imp 2073 37448
all 37449
all 37450
imp 37451 89
imp 37431 37452
imp 37453 89
imp 37454 89
imp 2016 37455
imp 37456 89
imp 31965 2387
imp 37458 89
imp 37459 89
all 37460
imp 37461 89
imp 2014 37462
imp 2017 37463
all 37464
imp 32188 2448
imp 37466 89
imp 37467 89
all 37468
imp 37469 89
imp 32188 2496
imp 37471 89
imp 37472 89
all 37473
imp 37474 89
imp 37475 89
imp 37470 37476
imp 37477 89
imp 37478 89
all 37479
imp 37480 89
imp 2017 37481
imp 2073 37482
all 37483
all 37484
imp 37485 89
imp 37465 37486
imp 37487 89
imp 37488 89
imp 2016 37489
imp 37490 89
imp 37457 37491
imp 37423 37492
imp 32287 37493
all 37494
all 37495
imp 8325 3562
imp 35326 37497
imp 32295 37498
all 37499
all 37500
all 37501
imp 1209 32406
all 37503
all 37504
imp 8564 3002
imp 1745 37506
imp 37505 37507
all 37508
all 37509
all 37510
all 37511
= 2880 741
imp 37513 89
all 37514
imp 37515 89
imp 37516 89
imp 738 37517
imp 37518 89
imp 14210 37519
imp 1209 37520
all 37521
all 37522
imp 8819 31828
imp 1745 37524
imp 37523 37525
all 37526
all 37527
all 37528
all 37529
all 37530
imp 32621 748
imp 1209 37532
all 37533
all 37534
imp 14754 2323
imp 1745 37536
imp 37535 37537
all 37538
all 37539
all 37540
all 37541
all 37542
all 37543
= 8704 1218
imp 37545 89
all 37546
imp 37547 89
imp 37548 89
imp 1215 37549
imp 37550 89
imp 37551 748
imp 1209 37552
all 37553
all 37554
= 8704 2026
imp 37556 89
all 37557
imp 37558 89
imp 37559 89
imp 2025 37560
imp 37561 89
= 8704 2038
imp 37563 89
all 37564
imp 37565 89
imp 37566 89
imp 2037 37567
imp 37568 89
= 8704 2050
imp 37570 89
all 37571
imp 37572 89
imp 37573 89
imp 2049 37574
imp 37575 89
imp 37576 89
imp 37569 37577
imp 37578 89
imp 37579 89
imp 37562 37580
imp 37581 89
imp 37582 89
imp 2021 37583
imp 37584 89
imp 37585 89
all 37586
imp 37587 89
imp 2014 37588
imp 2017 37589
all 37590
= 14896 2087
imp 37592 89
all 37593
imp 37594 89
imp 37595 89
imp 2084 37596
imp 37597 89
= 14896 2102
imp 37599 89
all 37600
imp 37601 89
imp 37602 89
imp 2100 37603
imp 37604 89
= 14896 2117
imp 37606 89
all 37607
imp 37608 89
imp 37609 89
imp 2115 37610
imp 37611 89
imp 37612 89
imp 37605 37613
imp 37614 89
imp 37615 89
imp 37598 37616
imp 37617 89
imp 37618 89
imp 2077 37619
imp 37620 89
imp 37621 89
all 37622
imp 37623 89
= 14896 2141
imp 37625 89
all 37626
imp 37627 89
imp 37628 89
imp 2140 37629
imp 37630 89
= 14896 2153
imp 37632 89
all 37633
imp 37634 89
imp 37635 89
imp 2152 37636
imp 37637 89
= 14896 2165
imp 37639 89
all 37640
imp 37641 89
imp 37642 89
imp 2164 37643
imp 37644 89
imp 37645 89
imp 37638 37646
imp 37647 89
imp 37648 89
imp 37631 37649
imp 37650 89
imp 37651 89
imp 2077 37652
imp 37653 89
imp 37654 89
all 37655
imp 37656 89
imp 37657 89
imp 37624 37658
imp 37659 89
imp 37660 89
all 37661
imp 37662 89
imp 2017 37663
imp 2073 37664
all 37665
all 37666
imp 37667 89
imp 37591 37668
imp 37669 89
imp 37670 89
imp 2016 37671
imp 37672 89
imp 37673 2323
imp 1745 37674
imp 37555 37675
all 37676
all 37677
all 37678
all 37679
all 37680
all 37681
all 37682
spec 2334 690 4778
spec 37683 519 37684
spec 37544 512 37685
spec 37531 364 37686
spec 37512 127 37687
spec 37502 112 37688
spec 37496 17 37689
spec 37419 5 37690
spec 37309 1 37691
mp 1229 37692 4778
spec 33173 127 33174
mp 33167 37694 33176
mp 1233 37695 4778
mp 1745 37693 37696
* 9293 739
s 37698
= 562 37699
imp 37700 89
all 37701
imp 37702 89
* 1 37699
+ 37704 127
= 1154 37705
imp 37706 89
all 37707
imp 37708 89
imp 37709 89
imp 37703 37710
imp 37711 89
* 9310 739
s 37713
= 665 37714
imp 37715 89
all 37716
imp 37717 89
* 1 37714
+ 37719 112
= 1154 37720
imp 37721 89
all 37722
imp 37723 89
imp 37724 89
imp 37718 37725
imp 37726 89
* 9327 739
s 37728
= 7 37729
imp 37730 89
all 37731
imp 37732 89
* 1 37729
+ 37734 5
= 1154 37735
imp 37736 89
all 37737
imp 37738 89
imp 37739 89
imp 37733 37740
imp 37741 89
imp 37742 89
imp 37727 37743
imp 37744 89
imp 37745 89
imp 37712 37746
imp 37747 89
imp 37748 37257
imp 29770 37749
* 1376 1154
s 37751
= 1374 37752
imp 37753 89
all 37754
imp 37755 89
* 1 37752
+ 37757 364
= 1216 37758
imp 37759 89
all 37760
imp 37761 89
imp 37762 89
imp 37756 37763
imp 37764 89
* 1393 1154
s 37766
= 169 37767
imp 37768 89
all 37769
imp 37770 89
* 1 37767
+ 37772 17
= 1216 37773
imp 37774 89
all 37775
imp 37776 89
imp 37777 89
imp 37771 37778
imp 37779 89
* 1410 1154
s 37781
= 7 37782
imp 37783 89
all 37784
imp 37785 89
* 1 37782
+ 37787 5
= 1216 37788
imp 37789 89
all 37790
imp 37791 89
imp 37792 89
imp 37786 37793
imp 37794 89
imp 37795 89
imp 37780 37796
imp 37797 89
imp 37798 89
imp 37765 37799
imp 37800 89
imp 37801 37366
imp 29805 37802
all 37803
= 2078 690
imp 37805 89
all 37806
imp 37807 89
* 1620 1216
s 37809
= 665 37810
imp 37811 89
all 37812
imp 37813 89
* 1 37810
+ 37815 112
= 1453 37816
imp 37817 89
all 37818
imp 37819 89
imp 37820 89
imp 37814 37821
imp 37822 89
* 1637 1216
s 37824
= 169 37825
imp 37826 89
all 37827
imp 37828 89
* 1 37825
+ 37830 17
= 1453 37831
imp 37832 89
all 37833
imp 37834 89
imp 37835 89
imp 37829 37836
imp 37837 89
* 1654 1216
s 37839
= 7 37840
imp 37841 89
all 37842
imp 37843 89
* 1 37840
+ 37845 5
= 1453 37846
imp 37847 89
all 37848
imp 37849 89
imp 37850 89
imp 37844 37851
imp 37852 89
imp 37853 89
imp 37838 37854
imp 37855 89
imp 37856 89
imp 37823 37857
imp 37858 89
imp 37859 37457
imp 37808 37860
all 37861
all 37862
spec 16489 112 4778
spec 37863 17 37864
spec 37804 5 37865
spec 37750 1 37866
mp 1233 37867 4778
* 9293 519
s 37869
= 562 37870
imp 37871 89
all 37872
imp 37873 89
* 1 37870
+ 37875 127
= 690 37876
imp 37877 89
all 37878
imp 37879 89
imp 37880 89
imp 37874 37881
imp 37882 89
* 9310 519
s 37884
= 665 37885
imp 37886 89
all 37887
imp 37888 89
* 1 37885
+ 37890 112
= 690 37891
imp 37892 89
all 37893
imp 37894 89
imp 37895 89
imp 37889 37896
imp 37897 89
* 9327 519
s 37899
= 7 37900
imp 37901 89
all 37902
imp 37903 89
* 1 37900
+ 37905 5
= 690 37906
imp 37907 89
all 37908
imp 37909 89
imp 37910 89
imp 37904 37911
imp 37912 89
imp 37913 89
imp 37898 37914
imp 37915 89
imp 37916 89
imp 37883 37917
imp 37918 89
imp 37919 37748
imp 29770 37920
imp 37204 37921
* 1376 690
s 37923
= 1374 37924
imp 37925 89
all 37926
imp 37927 89
* 1 37924
+ 37929 364
= 739 37930
imp 37931 89
all 37932
imp 37933 89
imp 37934 89
imp 37928 37935
imp 37936 89
* 1393 690
s 37938
= 169 37939
imp 37940 89
all 37941
imp 37942 89
* 1 37939
+ 37944 17
= 739 37945
imp 37946 89
all 37947
imp 37948 89
imp 37949 89
imp 37943 37950
imp 37951 89
* 1410 690
s 37953
= 7 37954
imp 37955 89
all 37956
imp 37957 89
* 1 37954
+ 37959 5
= 739 37960
imp 37961 89
all 37962
imp 37963 89
imp 37964 89
imp 37958 37965
imp 37966 89
imp 37967 89
imp 37952 37968
imp 37969 89
imp 37970 89
imp 37937 37971
imp 37972 89
imp 37973 37801
imp 29805 37974
imp 37313 37975
all 37976
* 1620 739
s 37978
= 665 37979
imp 37980 89
all 37981
imp 37982 89
* 1 37979
+ 37984 112
= 1154 37985
imp 37986 89
all 37987
imp 37988 89
imp 37989 89
imp 37983 37990
imp 37991 89
* 1637 739
s 37993
= 169 37994
imp 37995 89
all 37996
imp 37997 89
* 1 37994
+ 37999 17
= 1154 38000
imp 38001 89
all 38002
imp 38003 89
imp 38004 89
imp 37998 38005
imp 38006 89
* 1654 739
s 38008
= 7 38009
imp 38010 89
all 38011
imp 38012 89
* 1 38009
+ 38014 5
= 1154 38015
imp 38016 89
all 38017
imp 38018 89
imp 38019 89
imp 38013 38020
imp 38021 89
imp 38022 89
imp 38007 38023
imp 38024 89
imp 38025 89
imp 37992 38026
imp 38027 89
imp 38028 37859
imp 37808 38029
imp 32287 38030
all 38031
all 38032
imp 3390 8152
imp 3339 38034
imp 32295 38035
all 38036
all 38037
all 38038
imp 2828 8391
imp 1233 38040
imp 37505 38041
all 38042
all 38043
all 38044
all 38045
imp 31710 8646
imp 1233 38047
imp 37523 38048
all 38049
all 38050
all 38051
all 38052
all 38053
imp 1341 14582
imp 1233 38055
imp 37535 38056
all 38057
all 38058
all 38059
all 38060
all 38061
all 38062
= 8210 1243
imp 38064 89
all 38065
imp 38066 89
imp 38067 89
imp 1241 38068
imp 38069 89
= 8210 1260
imp 38071 89
all 38072
imp 38073 89
imp 38074 89
imp 1258 38075
imp 38076 89
= 8210 1277
imp 38078 89
all 38079
imp 38080 89
imp 38081 89
imp 1275 38082
imp 38083 89
imp 38084 89
imp 38077 38085
imp 38086 89
imp 38087 89
imp 38070 38088
imp 38089 89
imp 1341 38090
imp 1233 38091
imp 37555 38092
all 38093
all 38094
all 38095
all 38096
all 38097
all 38098
all 38099
spec 1364 690 4778
spec 38100 519 38101
spec 38063 512 38102
spec 38054 364 38103
spec 38046 127 38104
spec 38039 112 38105
spec 38033 17 38106
spec 37977 5 38107
spec 37922 1 38108
mp 1229 38109 4778
mp 1233 38110 4778
mp 1341 38111 4778
mp 1290 37868 38112
mp 2200 37697 38113
intro 38114
intro 38115
gen 38116
gen 38117
gen 38118
gen 38119
intro 38120
intro 38121
gen 38122
gen 38123
gen 38124
gen 38125
gen 38126
mp 2731 37200 38127
intro 38128
mp 2016 4778 4778
intro 38130
intro 38131
mp 2516 4778 38132
intro 38133
dne 38134
mp 2014 38135 4778
intro 38136
mp 2016 4778 38137
= 665 2080
imp 38139 89
all 38140
imp 38141 89
+ 2086 112
= 2085 38143
imp 38144 89
all 38145
imp 38146 89
imp 38147 89
imp 38142 38148
imp 38149 89
imp 3414 2125
imp 38151 89
imp 38152 89
imp 38150 38153
imp 38154 89
imp 38155 89
imp 15919 38156
imp 38157 89
imp 38158 89
all 38159
imp 38160 89
+ 739 519
= 7 38162
imp 38163 89
all 38164
imp 38165 89
= 665 1883
imp 38167 89
all 38168
imp 38169 89
+ 1888 112
= 1216 38171
imp 38172 89
all 38173
imp 38174 89
imp 38175 89
imp 38170 38176
imp 38177 89
imp 2045 1927
imp 38179 89
imp 38180 89
imp 38178 38181
imp 38182 89
imp 38183 89
imp 38166 38184
imp 38185 89
imp 38186 89
all 38187
imp 38188 89
imp 38161 38189
imp 37317 38190
imp 35076 38191
imp 2465 2445
imp 38193 89
imp 38194 89
imp 2077 38195
imp 38196 89
imp 38197 89
all 38198
imp 38199 89
imp 2638 2618
imp 38201 89
imp 38202 89
imp 2578 38203
imp 38204 89
imp 38205 89
all 38206
imp 38207 89
imp 38200 38208
imp 37423 38209
imp 35183 38210
all 38211
= 12565 739
imp 38213 89
all 38214
imp 38215 89
imp 3510 3490
imp 38217 89
imp 38218 89
imp 31965 38219
imp 38220 89
imp 38221 89
all 38222
imp 38223 89
+ 1216 739
= 7 38225
imp 38226 89
all 38227
imp 38228 89
imp 2148 2128
imp 38230 89
imp 38231 89
imp 38229 38232
imp 38233 89
imp 38234 89
all 38235
imp 38236 89
imp 38224 38237
imp 38216 38238
imp 35322 38239
all 38240
all 38241
imp 2950 2930
imp 38243 89
imp 38244 89
imp 1749 38245
imp 38246 89
imp 38247 89
all 38248
imp 38249 89
+ 1453 364
= 7 38251
imp 38252 89
all 38253
imp 38254 89
imp 38255 38195
imp 38256 89
imp 38257 89
all 38258
imp 38259 89
imp 38250 38260
imp 35395 38261
imp 35391 38262
all 38263
all 38264
all 38265
imp 8273 8253
imp 38267 89
imp 38268 89
imp 1749 38269
imp 38270 89
imp 38271 89
all 38272
imp 38273 89
+ 2085 364
= 7 38275
imp 38276 89
all 38277
imp 38278 89
imp 38279 38219
imp 38280 89
imp 38281 89
all 38282
imp 38283 89
imp 38274 38284
imp 1745 38285
imp 35466 38286
all 38287
all 38288
all 38289
all 38290
imp 8512 8492
imp 38292 89
imp 38293 89
imp 1749 38294
imp 38295 89
imp 38296 89
all 38297
imp 38298 89
imp 1943 38245
imp 38300 89
imp 38301 89
all 38302
imp 38303 89
imp 38299 38304
imp 1745 38305
imp 35536 38306
all 38307
all 38308
all 38309
all 38310
all 38311
imp 8767 8747
imp 38313 89
imp 38314 89
imp 1749 38315
imp 38316 89
imp 38317 89
all 38318
imp 38319 89
= 8210 1951
imp 38321 89
all 38322
imp 38323 89
imp 38324 89
imp 1949 38325
imp 38326 89
= 8210 1966
imp 38328 89
all 38329
imp 38330 89
imp 38331 89
imp 1964 38332
imp 38333 89
= 8210 1981
imp 38335 89
all 38336
imp 38337 89
imp 38338 89
imp 1979 38339
imp 38340 89
imp 38341 89
imp 38334 38342
imp 38343 89
imp 38344 89
imp 38327 38345
imp 38346 89
imp 38347 89
imp 1943 38348
imp 38349 89
imp 38350 89
all 38351
imp 38352 89
imp 38320 38353
imp 1745 38354
imp 35589 38355
all 38356
all 38357
all 38358
all 38359
all 38360
all 38361
imp 14702 14682
imp 38363 89
imp 38364 89
imp 1749 38365
imp 38366 89
imp 38367 89
all 38368
imp 38369 89
imp 38370 2000
imp 1745 38371
imp 35720 38372
all 38373
all 38374
all 38375
all 38376
all 38377
all 38378
all 38379
= 14896 1889
imp 38381 89
all 38382
imp 38383 89
imp 38384 89
imp 1887 38385
imp 38386 89
= 14896 1904
imp 38388 89
all 38389
imp 38390 89
imp 38391 89
imp 1902 38392
imp 38393 89
= 14896 1919
imp 38395 89
all 38396
imp 38397 89
imp 38398 89
imp 1917 38399
imp 38400 89
imp 38401 89
imp 38394 38402
imp 38403 89
imp 38404 89
imp 38387 38405
imp 38406 89
imp 38407 89
imp 1749 38408
imp 38409 89
imp 38410 89
all 38411
imp 38412 89
imp 38413 2000
imp 1745 38414
imp 35741 38415
all 38416
all 38417
all 38418
all 38419
all 38420
all 38421
all 38422
all 38423
spec 2012 1154 4778
spec 38424 739 38425
spec 38380 690 38426
spec 38362 519 38427
spec 38312 512 38428
spec 38291 364 38429
spec 38266 127 38430
spec 38242 1 38431
spec 38212 51 38432
spec 38192 5 38433
mp 35051 38434 4778
mp 37208 38435 4778
imp 15919 34977
imp 38437 89
imp 38438 89
all 38439
imp 38440 89
imp 5270 38441
imp 5336 38442
all 38443
imp 31965 35009
imp 38445 89
imp 38446 89
all 38447
imp 38448 89
imp 38449 89
imp 32376 38450
imp 38451 89
imp 38452 89
all 38453
imp 38454 89
imp 5336 38455
imp 31961 38456
all 38457
all 38458
imp 38459 89
imp 38444 38460
imp 38461 89
imp 38462 89
imp 34796 38463
mp 38462 4778 4778
intro 38465
intro 38466
mp 38464 4778 38467
intro 38468
dne 38469
mp 38444 4778 4778
intro 38471
intro 38472
mp 38461 38470 38473
intro 38474
dne 38475
spec 38443 1 38476
mp 2017 38477 4778
mp 2014 38478 4778
mp 2392 38436 38479
intro 38480
intro 38481
gen 38482
mp 2573 4778 38483
= 364 168
imp 33820 35006
imp 38486 89
imp 38487 89
imp 31965 38488
imp 38489 89
imp 38490 89
all 38491
imp 38492 89
imp 38493 89
imp 32376 38494
imp 38495 89
imp 38496 89
all 38497
imp 38498 89
imp 5336 38499
imp 38485 38500
= 2078 2913
imp 38502 89
all 38503
imp 38504 89
+ 2918 519
= 2887 38506
imp 38507 89
all 38508
imp 38509 89
imp 38510 89
imp 38505 38511
imp 38512 89
imp 38513 89
imp 2962 38514
imp 38515 89
imp 38516 89
imp 2950 38517
imp 38518 89
imp 38519 89
imp 32077 38520
imp 38521 89
imp 38522 89
all 38523
imp 38524 89
imp 38525 89
imp 32490 38526
imp 38527 89
imp 38528 89
all 38529
imp 38530 89
imp 5777 38531
imp 32073 38532
all 38533
imp 2852 2490
imp 38535 89
imp 38536 89
imp 2840 38537
imp 38538 89
imp 38539 89
imp 2077 38540
imp 38541 89
imp 38542 89
all 38543
imp 38544 89
imp 5716 38545
imp 5777 38546
all 38547
all 38534
imp 38549 89
imp 38548 38550
imp 38551 89
imp 38552 89
imp 34884 38553
mp 38552 4778 4778
intro 38555
intro 38556
mp 38554 4778 38557
intro 38558
dne 38559
mp 38549 4778 4778
intro 38561
intro 38562
mp 38551 38560 38563
intro 38564
dne 38565
spec 38534 5 38566
spec 38501 1 38567
mp 2073 38568 4778
mp 2017 38569 4778
= 562 2096
imp 38571 89
all 38572
imp 38573 89
+ 2101 127
= 2085 38575
imp 38576 89
all 38577
imp 38578 89
imp 38579 89
imp 38574 38580
imp 38581 89
imp 38582 2125
imp 38583 89
imp 38584 89
imp 34835 38585
imp 38586 89
imp 38587 89
imp 38229 38588
imp 38589 89
imp 38590 89
all 38591
imp 38592 89
= 1374 2080
imp 38594 89
all 38595
imp 38596 89
+ 2086 364
= 2085 38598
imp 38599 89
all 38600
imp 38601 89
imp 38602 89
imp 38597 38603
imp 38604 89
imp 38605 34859
imp 38606 89
imp 38607 89
imp 38229 38608
imp 38609 89
imp 38610 89
all 38611
imp 38612 89
imp 38613 89
imp 38593 38614
imp 38615 89
imp 38616 89
all 38617
imp 38618 89
spec 38617 1 4778
= 562 3458
imp 38621 89
all 38622
imp 38623 89
+ 3463 127
= 2880 38625
imp 38626 89
all 38627
imp 38628 89
imp 38629 89
imp 38624 38630
imp 38631 89
imp 38632 3487
imp 38633 89
imp 38634 89
imp 32368 38635
imp 38636 89
imp 38637 89
imp 31965 38638
imp 38639 89
imp 38640 89
all 38641
imp 38642 89
imp 38643 38593
imp 38216 38644
imp 35322 38645
= 12577 1154
imp 38647 89
all 38648
imp 38649 89
+ 1453 1154
= 7 38651
imp 38652 89
all 38653
imp 38654 89
imp 38655 34913
imp 38656 89
imp 38657 89
all 38658
imp 38659 89
imp 32490 38660
imp 38650 38661
imp 35391 38662
all 38663
imp 32520 35463
all 38665
all 38666
= 19746 1216
imp 38668 89
all 38669
imp 38670 89
imp 32188 38269
imp 38672 89
imp 38673 89
all 38674
imp 38675 89
+ 2085 1216
= 7 38677
imp 38678 89
all 38679
imp 38680 89
imp 38681 38219
imp 38682 89
imp 38683 89
all 38684
imp 38685 89
imp 38676 38686
imp 38671 38687
imp 38667 38688
all 38689
all 38690
* 1204 2880
+ 38692 17
s 38693
* 38694 2887
s 38695
= 7 38696
imp 38697 89
all 38698
imp 38699 89
* 1 38696
+ 38701 5
= 8210 38702
imp 38703 89
all 38704
imp 38705 89
imp 38706 89
imp 38700 38707
imp 38708 89
imp 32650 38709
imp 32606 38710
all 38711
all 38712
+ 2402 364
= 7 38714
imp 38715 89
all 38716
imp 38717 89
imp 38718 38245
imp 38719 89
imp 38720 89
all 38721
imp 38722 89
imp 38299 38723
imp 32629 38724
imp 38713 38725
all 38726
all 38727
all 38728
* 1204 2887
+ 38730 17
s 38731
* 38732 8210
s 38733
= 7 38734
imp 38735 89
all 38736
imp 38737 89
* 1 38734
+ 38739 5
= 8449 38740
imp 38741 89
all 38742
imp 38743 89
imp 38744 89
imp 38738 38745
imp 38746 89
imp 32676 38747
imp 1209 38748
all 38749
all 38750
+ 2880 364
= 7 38752
imp 38753 89
all 38754
imp 38755 89
imp 38756 38269
imp 38757 89
imp 38758 89
all 38759
imp 38760 89
imp 38320 38761
imp 1745 38762
imp 38751 38763
all 38764
all 38765
all 38766
all 38767
* 1464 8449
s 38769
= 7 38770
imp 38771 89
all 38772
imp 38773 89
* 1 38770
+ 38775 5
= 8704 38776
imp 38777 89
all 38778
imp 38779 89
imp 38780 89
imp 38774 38781
imp 38782 89
imp 32828 38783
imp 1209 38784
all 38785
all 38786
imp 1943 38294
imp 38788 89
imp 38789 89
all 38790
imp 38791 89
imp 38370 38792
imp 1745 38793
imp 38787 38794
all 38795
all 38796
all 38797
all 38798
all 38799
* 168 14896
s 38801
= 7 38802
imp 38803 89
all 38804
imp 38805 89
* 1 38802
+ 38807 5
= 15262 38808
imp 38809 89
all 38810
imp 38811 89
imp 38812 89
imp 38806 38813
imp 38814 89
= 8907 1472
imp 38816 89
all 38817
imp 38818 89
imp 38819 89
imp 1470 38820
imp 38821 89
imp 38815 38822
imp 1209 38823
all 38824
all 38825
imp 14959 14939
imp 38827 89
imp 38828 89
imp 1749 38829
imp 38830 89
imp 38831 89
all 38832
imp 38833 89
= 8704 1951
imp 38835 89
all 38836
imp 38837 89
imp 38838 89
imp 1949 38839
imp 38840 89
= 8704 1966
imp 38842 89
all 38843
imp 38844 89
imp 38845 89
imp 1964 38846
imp 38847 89
= 8704 1981
imp 38849 89
all 38850
imp 38851 89
imp 38852 89
imp 1979 38853
imp 38854 89
imp 38855 89
imp 38848 38856
imp 38857 89
imp 38858 89
imp 38841 38859
imp 38860 89
imp 38861 89
imp 1943 38862
imp 38863 89
imp 38864 89
all 38865
imp 38866 89
imp 38834 38867
imp 1745 38868
imp 38826 38869
all 38870
all 38871
all 38872
all 38873
all 38874
all 38875
* 168 15262
s 38877
= 7 38878
imp 38879 89
all 38880
imp 38881 89
* 1 38878
+ 38883 5
= 15466 38884
imp 38885 89
all 38886
imp 38887 89
imp 38888 89
imp 38882 38889
imp 38890 89
imp 38891 1479
imp 1209 38892
all 38893
all 38894
imp 15325 15305
imp 38896 89
imp 38897 89
imp 1749 38898
imp 38899 89
imp 38900 89
all 38901
imp 38902 89
imp 38903 2000
imp 1745 38904
imp 38895 38905
all 38906
all 38907
all 38908
all 38909
all 38910
all 38911
all 38912
= 33061 1455
imp 38914 89
all 38915
imp 38916 89
imp 38917 89
imp 1452 38918
imp 38919 89
imp 38920 1479
imp 1209 38921
all 38922
all 38923
= 15466 1889
imp 38925 89
all 38926
imp 38927 89
imp 38928 89
imp 1887 38929
imp 38930 89
= 15466 1904
imp 38932 89
all 38933
imp 38934 89
imp 38935 89
imp 1902 38936
imp 38937 89
= 15466 1919
imp 38939 89
all 38940
imp 38941 89
imp 38942 89
imp 1917 38943
imp 38944 89
imp 38945 89
imp 38938 38946
imp 38947 89
imp 38948 89
imp 38931 38949
imp 38950 89
imp 38951 89
imp 1749 38952
imp 38953 89
imp 38954 89
all 38955
imp 38956 89
imp 38957 2000
imp 1745 38958
imp 38924 38959
all 38960
all 38961
all 38962
all 38963
all 38964
all 38965
all 38966
all 38967
spec 2012 1453 4778
spec 38968 1216 38969
spec 38913 1154 38970
spec 38876 739 38971
spec 38800 690 38972
spec 38768 519 38973
spec 38729 512 38974
spec 38691 364 38975
spec 38664 5 38976
spec 38646 1 38977
mp 35183 38978 4778
mp 37423 38979 4778
mp 2453 38980 4778
mp 2626 4778 38981
imp 38605 2128
imp 38983 89
imp 38984 89
imp 38229 38985
imp 38986 89
imp 38987 89
all 38988
imp 38989 89
imp 33828 38990
imp 38216 38991
imp 35322 38992
= 1619 2882
imp 38994 89
all 38995
imp 38996 89
+ 2888 512
= 2887 38998
imp 38999 89
all 39000
imp 39001 89
imp 39002 89
imp 38997 39003
imp 39004 89
imp 39005 2930
imp 39006 89
imp 39007 89
imp 32077 39008
imp 39009 89
imp 39010 89
all 39011
imp 39012 89
= 1619 2397
imp 39014 89
all 39015
imp 39016 89
+ 2403 512
= 2402 39018
imp 39019 89
all 39020
imp 39021 89
imp 39022 89
imp 39017 39023
imp 39024 89
imp 39025 2445
imp 39026 89
imp 39027 89
imp 38655 39028
imp 39029 89
imp 39030 89
all 39031
imp 39032 89
imp 39013 39033
imp 38650 39034
imp 35391 39035
all 39036
spec 38691 17 38975
spec 39037 1 39038
spec 38993 112 39039
mp 35183 39040 4778
mp 37423 39041 4778
mp 2501 39042 4778
mp 2674 38982 39043
intro 39044
mp 2677 38620 39045
intro 39046
intro 39047
mp 2501 4778 4778
intro 39049
intro 39050
mp 2503 4778 39051
intro 39052
dne 39053
mp 2501 39048 39054
intro 39055
mp 2453 4778 4778
intro 39057
intro 39058
mp 2503 4778 39059
intro 39060
dne 39061
mp 2453 39056 39062
intro 39063
mp 2504 39064 4778
mp 38619 4778 39065
intro 39066
gen 39067
mp 2506 38570 39068
intro 39069
dne 39070
intro 39071
intro 39072
gen 39073
gen 39074
mp 2684 38484 39075
intro 39076
mp 2687 38138 39077
intro 39078
intro 39079
intro 39080
intro 39081
gen 39082
gen 39083
gen 39084
gen 39085
gen 39086
gen 39087
gen 39088
gen 39089
gen 39090
gen 39091
mp 2703 38129 39092
intro 39093
mp 2199 4778 38132
intro 39095
dne 39096
mp 2014 39097 4778
intro 39098
mp 2016 4778 39099
= 665 2337
imp 39101 89
all 39102
imp 39103 89
+ 2342 112
= 1453 39105
imp 39106 89
all 39107
imp 39108 89
imp 39109 89
imp 39104 39110
imp 39111 89
imp 2365 2615
imp 39113 89
imp 39114 89
imp 39112 39115
imp 39116 89
imp 39117 89
imp 15919 39118
imp 39119 89
imp 39120 89
all 39121
imp 39122 89
= 665 1753
imp 39124 89
all 39125
imp 39126 89
+ 1758 112
= 1154 39128
imp 39129 89
all 39130
imp 39131 89
imp 39132 89
imp 39127 39133
imp 39134 89
imp 2546 1801
imp 39136 89
imp 39137 89
imp 39135 39138
imp 39139 89
imp 39140 89
imp 15919 39141
imp 39142 89
imp 39143 89
all 39144
imp 39145 89
imp 39123 39146
imp 37317 39147
imp 37313 39148
imp 2077 38232
imp 39150 89
imp 39151 89
all 39152
imp 39153 89
imp 2077 1933
imp 39155 89
imp 39156 89
all 39157
imp 39158 89
imp 39154 39159
imp 37423 39160
imp 32287 39161
all 39162
imp 31965 38195
imp 39164 89
imp 39165 89
all 39166
imp 39167 89
imp 31965 38203
imp 39169 89
imp 39170 89
all 39171
imp 39172 89
imp 39168 39173
imp 38216 39174
imp 32295 39175
all 39176
all 39177
imp 1749 38219
imp 39179 89
imp 39180 89
all 39181
imp 39182 89
imp 1749 38232
imp 39184 89
imp 39185 89
all 39186
imp 39187 89
imp 39183 39188
imp 35395 39189
imp 32409 39190
all 39191
all 39192
all 39193
imp 1209 32521
all 39195
all 39196
imp 1749 38195
imp 39198 89
imp 39199 89
all 39200
imp 39201 89
imp 38250 39202
imp 1745 39203
imp 39197 39204
all 39205
all 39206
all 39207
all 39208
imp 32621 36781
imp 1209 39210
all 39211
all 39212
= 2880 1820
imp 39214 89
all 39215
imp 39216 89
imp 39217 89
imp 1818 39218
imp 39219 89
= 2880 1835
imp 39221 89
all 39222
imp 39223 89
imp 39224 89
imp 1833 39225
imp 39226 89
= 2880 1850
imp 39228 89
all 39229
imp 39230 89
imp 39231 89
imp 1848 39232
imp 39233 89
imp 39234 89
imp 39227 39235
imp 39236 89
imp 39237 89
imp 39220 39238
imp 39239 89
imp 39240 89
imp 1749 39241
imp 39242 89
imp 39243 89
all 39244
imp 39245 89
imp 38274 39246
imp 1745 39247
imp 39213 39248
all 39249
all 39250
all 39251
all 39252
all 39253
imp 32650 748
imp 1209 39255
all 39256
all 39257
imp 38299 1869
imp 1745 39259
imp 39258 39260
all 39261
all 39262
all 39263
all 39264
all 39265
all 39266
= 8907 1218
imp 39268 89
all 39269
imp 39270 89
imp 39271 89
imp 1215 39272
imp 39273 89
imp 39274 748
imp 1209 39275
all 39276
all 39277
= 8704 1759
imp 39279 89
all 39280
imp 39281 89
imp 39282 89
imp 1757 39283
imp 39284 89
= 8704 1776
imp 39286 89
all 39287
imp 39288 89
imp 39289 89
imp 1774 39290
imp 39291 89
= 8704 1793
imp 39293 89
all 39294
imp 39295 89
imp 39296 89
imp 1791 39297
imp 39298 89
imp 39299 89
imp 39292 39300
imp 39301 89
imp 39302 89
imp 39285 39303
imp 39304 89
imp 39305 89
imp 1749 39306
imp 39307 89
imp 39308 89
all 39309
imp 39310 89
imp 39311 1869
imp 1745 39312
imp 39278 39313
all 39314
all 39315
all 39316
all 39317
all 39318
all 39319
all 39320
spec 1880 739 4778
spec 39321 690 39322
spec 39267 519 39323
spec 39254 512 39324
spec 39209 364 39325
spec 39194 127 39326
spec 39178 1 39327
spec 39163 51 39328
spec 39149 5 39329
mp 37204 39330 4778
mp 37208 39331 4778
= 562 2367
imp 39333 89
all 39334
imp 39335 89
+ 2372 127
= 1453 39337
imp 39338 89
all 39339
imp 39340 89
imp 39341 89
imp 39336 39342
imp 39343 89
imp 39344 89
imp 2365 39345
imp 39346 89
imp 39347 89
imp 2350 39348
imp 39349 89
imp 39350 89
imp 15919 39351
imp 39352 89
imp 39353 89
all 39354
imp 39355 89
imp 5270 39356
imp 5336 39357
all 39358
= 1619 2428
imp 39360 89
all 39361
imp 39362 89
+ 2433 512
= 2402 39364
imp 39365 89
all 39366
imp 39367 89
imp 39368 89
imp 39363 39369
imp 39370 89
imp 39371 89
imp 2477 39372
imp 39373 89
imp 39374 89
imp 2465 39375
imp 39376 89
imp 39377 89
imp 31965 39378
imp 39379 89
imp 39380 89
all 39381
imp 39382 89
imp 39383 89
imp 37236 39384
imp 39385 89
imp 39386 89
all 39387
imp 39388 89
imp 5336 39389
imp 31961 39390
all 39391
all 39392
imp 39393 89
imp 39359 39394
imp 39395 89
imp 39396 89
imp 34796 39397
mp 39396 4778 4778
intro 39399
intro 39400
mp 39398 4778 39401
intro 39402
dne 39403
mp 39359 4778 4778
intro 39405
intro 39406
mp 39395 39404 39407
intro 39408
dne 39409
spec 39358 1 39410
mp 2017 39411 4778
mp 2014 39412 4778
mp 2069 39332 39413
intro 39414
intro 39415
gen 39416
mp 2251 4778 39417
= 1374 2397
imp 39419 89
all 39420
imp 39421 89
+ 2403 364
= 2402 39423
imp 39424 89
all 39425
imp 39426 89
imp 39427 89
imp 39422 39428
imp 39429 89
imp 39430 39375
imp 39431 89
imp 39432 89
imp 31965 39433
imp 39434 89
imp 39435 89
all 39436
imp 39437 89
imp 39438 89
imp 37236 39439
imp 39440 89
imp 39441 89
all 39442
imp 39443 89
imp 5336 39444
imp 38485 39445
= 2078 3473
imp 39447 89
all 39448
imp 39449 89
+ 3478 519
= 2880 39451
imp 39452 89
all 39453
imp 39454 89
imp 39455 89
imp 39450 39456
imp 39457 89
imp 39458 89
imp 3522 39459
imp 39460 89
imp 39461 89
imp 3510 39462
imp 39463 89
imp 39464 89
imp 32077 39465
imp 39466 89
imp 39467 89
all 39468
imp 39469 89
imp 39470 89
imp 37345 39471
imp 39472 89
imp 39473 89
all 39474
imp 39475 89
imp 5777 39476
imp 32073 39477
all 39478
imp 3414 2173
imp 39480 89
imp 39481 89
imp 3402 39482
imp 39483 89
imp 39484 89
imp 2077 39485
imp 39486 89
imp 39487 89
all 39488
imp 39489 89
imp 5716 39490
imp 5777 39491
all 39492
all 39479
imp 39494 89
imp 39493 39495
imp 39496 89
imp 39497 89
imp 34884 39498
mp 39497 4778 4778
intro 39500
intro 39501
mp 39499 4778 39502
intro 39503
dne 39504
mp 39494 4778 4778
intro 39506
intro 39507
mp 39496 39505 39508
intro 39509
dne 39510
spec 39479 5 39511
spec 39446 1 39512
mp 2073 39513 4778
mp 2017 39514 4778
= 562 2352
imp 39516 89
all 39517
imp 39518 89
+ 2357 127
= 1453 39520
imp 39521 89
all 39522
imp 39523 89
imp 39524 89
imp 39519 39525
imp 39526 89
imp 39527 2615
imp 39528 89
imp 39529 89
imp 37277 39530
imp 39531 89
imp 39532 89
imp 31965 39533
imp 39534 89
imp 39535 89
all 39536
imp 39537 89
= 1374 2337
imp 39539 89
all 39540
imp 39541 89
+ 2342 364
= 1453 39543
imp 39544 89
all 39545
imp 39546 89
imp 39547 89
imp 39542 39548
imp 39549 89
= 1619 2367
imp 39551 89
all 39552
imp 39553 89
+ 2372 512
= 1453 39555
imp 39556 89
all 39557
imp 39558 89
imp 39559 89
imp 39554 39560
imp 39561 89
imp 39562 89
imp 2650 39563
imp 39564 89
imp 39565 89
imp 39550 39566
imp 39567 89
imp 39568 89
imp 31965 39569
imp 39570 89
imp 39571 89
all 39572
imp 39573 89
imp 39574 89
imp 39538 39575
imp 39576 89
imp 39577 89
all 39578
imp 39579 89
spec 39578 1 4778
= 562 2413
imp 39582 89
all 39583
imp 39584 89
+ 2418 127
= 2402 39586
imp 39587 89
all 39588
imp 39589 89
imp 39590 89
imp 39585 39591
imp 39592 89
imp 39593 2442
imp 39594 89
imp 39595 89
imp 37228 39596
imp 39597 89
imp 39598 89
imp 31965 39599
imp 39600 89
imp 39601 89
all 39602
imp 39603 89
imp 39604 39538
imp 38216 39605
imp 32295 39606
imp 37345 37394
imp 38650 39608
imp 32409 39609
all 39610
imp 32188 38245
imp 39612 89
imp 39613 89
all 39614
imp 39615 89
imp 32188 38195
imp 39617 89
imp 39618 89
all 39619
imp 39620 89
imp 39616 39621
imp 38671 39622
imp 32524 39623
all 39624
all 39625
imp 38274 39183
imp 32629 39627
imp 32625 39628
all 39629
all 39630
all 39631
imp 38299 38250
imp 1745 39633
imp 32654 39634
all 39635
all 39636
all 39637
all 39638
= 8210 1820
imp 39640 89
all 39641
imp 39642 89
imp 39643 89
imp 1818 39644
imp 39645 89
= 8210 1835
imp 39647 89
all 39648
imp 39649 89
imp 39650 89
imp 1833 39651
imp 39652 89
= 8210 1850
imp 39654 89
all 39655
imp 39656 89
imp 39657 89
imp 1848 39658
imp 39659 89
imp 39660 89
imp 39653 39661
imp 39662 89
imp 39663 89
imp 39646 39664
imp 39665 89
imp 39666 89
imp 1749 39667
imp 39668 89
imp 39669 89
all 39670
imp 39671 89
imp 38320 39672
imp 1745 39673
imp 32687 39674
all 39675
all 39676
all 39677
all 39678
all 39679
imp 38370 1869
imp 1745 39681
imp 32832 39682
all 39683
all 39684
all 39685
all 39686
all 39687
all 39688
= 14896 1759
imp 39690 89
all 39691
imp 39692 89
imp 39693 89
imp 1757 39694
imp 39695 89
= 14896 1776
imp 39697 89
all 39698
imp 39699 89
imp 39700 89
imp 1774 39701
imp 39702 89
= 14896 1793
imp 39704 89
all 39705
imp 39706 89
imp 39707 89
imp 1791 39708
imp 39709 89
imp 39710 89
imp 39703 39711
imp 39712 89
imp 39713 89
imp 39696 39714
imp 39715 89
imp 39716 89
imp 1749 39717
imp 39718 89
imp 39719 89
all 39720
imp 39721 89
imp 39722 1869
imp 1745 39723
imp 33024 39724
all 39725
all 39726
all 39727
all 39728
all 39729
all 39730
all 39731
spec 1880 1216 4778
spec 39732 1154 39733
spec 39689 739 39734
spec 39680 690 39735
spec 39639 519 39736
spec 39632 512 39737
spec 39626 364 39738
spec 39611 5 39739
spec 39607 1 39740
mp 32287 39741 4778
mp 37423 39742 4778
mp 2136 39743 4778
mp 2271 4778 39744
imp 39430 2445
imp 39746 89
imp 39747 89
imp 31965 39748
imp 39749 89
imp 39750 89
all 39751
imp 39752 89
imp 39550 2618
imp 39754 89
imp 39755 89
imp 31965 39756
imp 39757 89
imp 39758 89
all 39759
imp 39760 89
imp 39753 39761
imp 38216 39762
imp 32295 39763
= 1619 3443
imp 39765 89
all 39766
imp 39767 89
+ 3448 512
= 2880 39769
imp 39770 89
all 39771
imp 39772 89
imp 39773 89
imp 39768 39774
imp 39775 89
imp 39776 3490
imp 39777 89
imp 39778 89
imp 32077 39779
imp 39780 89
imp 39781 89
all 39782
imp 39783 89
= 1619 2080
imp 39785 89
all 39786
imp 39787 89
+ 2086 512
= 2085 39789
imp 39790 89
all 39791
imp 39792 89
imp 39793 89
imp 39788 39794
imp 39795 89
imp 39796 2128
imp 39797 89
imp 39798 89
imp 32077 39799
imp 39800 89
imp 39801 89
all 39802
imp 39803 89
imp 39784 39804
imp 38650 39805
imp 32409 39806
all 39807
spec 39626 17 39738
spec 39808 1 39809
spec 39764 112 39810
mp 32287 39811 4778
mp 37423 39812 4778
mp 2184 39813 4778
mp 2307 39745 39814
intro 39815
mp 2310 39581 39816
intro 39817
intro 39818
mp 2184 4778 4778
intro 39820
intro 39821
mp 2186 4778 39822
intro 39823
dne 39824
mp 2184 39819 39825
intro 39826
mp 2136 4778 4778
intro 39828
intro 39829
mp 2186 4778 39830
intro 39831
dne 39832
mp 2136 39827 39833
intro 39834
mp 2187 39835 4778
mp 39580 4778 39836
intro 39837
gen 39838
mp 2189 39515 39839
intro 39840
dne 39841
intro 39842
intro 39843
gen 39844
gen 39845
mp 2317 39418 39846
intro 39847
mp 2320 39100 39848
intro 39849
intro 39850
intro 39851
intro 39852
gen 39853
gen 39854
gen 39855
gen 39856
gen 39857
gen 39858
gen 39859
gen 39860
gen 39861
mp 2335 39094 39862
intro 39863
imp 36559 89
imp 2522 39865
imp 39866 89
imp 39867 89
all 39868
imp 39869 89
s 23923
+ 39871 1
= 39872 1939
imp 39873 89
all 39874
imp 39875 89
imp 36062 89
imp 39876 39877
imp 39878 89
spec 39868 4478 4778
= 12759 5
imp 39881 89
all 39882
imp 39883 89
+ 127 512
= 1 1939
spec 22053 127 22054
refl 1535
law 39888
subst 39886 1535 39885 39887 39889
+ 512 690
= 7 39891
imp 39892 89
all 39893
imp 39894 89
subst 36560 4478 36601 36603 36562
= 4473 519
imp 39897 89
all 39898
imp 39899 89
= 12565 5
imp 39901 89
all 39902
imp 39903 89
= 36590 23909
imp 39905 89
all 39906
imp 39907 89
imp 39904 39908
imp 683 39909
= 665 519
imp 39911 89
all 39912
imp 39913 89
= 4066 23923
imp 39915 89
all 39916
imp 39917 89
imp 108 39918
imp 39914 39919
all 39920
spec 731 1 4778
spec 730 127 39922
spec 39921 512 39923
spec 39910 512 39924
mp 1749 39925 4778
spec 92 512 4778
mp 39900 39926 39927
subst 39895 36601 4478 39896 39928
subst 39884 39885 1535 39890 39929
mp 39876 4778 39930
imp 35936 36119
imp 919 39932
imp 35076 39933
imp 35989 36180
imp 29841 39935
imp 35183 39936
all 39937
imp 8391 36241
imp 3339 39939
imp 35322 39940
all 39941
all 39942
imp 8646 36304
imp 35996 39944
imp 35391 39945
all 39946
all 39947
all 39948
imp 14582 36368
imp 1233 39950
imp 35466 39951
all 39952
all 39953
all 39954
all 39955
imp 14838 36426
imp 1233 39957
imp 35536 39958
all 39959
all 39960
all 39961
all 39962
all 39963
imp 15204 36461
imp 1233 39965
imp 35589 39966
all 39967
all 39968
all 39969
all 39970
all 39971
all 39972
imp 33630 1592
imp 1233 39974
imp 35720 39975
all 39976
all 39977
all 39978
all 39979
all 39980
all 39981
all 39982
imp 36507 1592
imp 1233 39984
imp 35741 39985
all 39986
all 39987
all 39988
all 39989
all 39990
all 39991
all 39992
all 39993
spec 1604 1154 4778
spec 39994 739 39995
spec 39983 690 39996
spec 39973 519 39997
spec 39964 512 39998
spec 39956 364 39999
spec 39949 1 40000
spec 39943 112 40001
spec 39938 17 40002
spec 39934 5 40003
mp 35051 40004 4778
imp 18937 186
imp 683 40006
spec 16704 127 16705
spec 40007 364 40008
mp 1749 40009 4778
mp 37208 40010 4778
mp 2021 40005 40011
mp 1932 40012 4778
mp 36062 39931 40013
intro 40014
mp 39879 39880 40015
intro 40016
intro 40017
mp 1932 4778 4778
intro 40019
intro 40020
mp 1934 4778 40021
intro 40022
dne 40023
mp 1932 40018 40024
intro 40025
mp 1749 4778 4778
intro 40027
intro 40028
mp 1934 4778 40029
intro 40030
dne 40031
mp 1749 40026 40032
intro 40033
mp 1935 40034 4778
mp 39870 4778 40035
intro 40036
gen 40037
mp 1937 4778 40038
intro 40039
dne 40040
intro 40041
intro 40042
intro 40043
gen 40044
gen 40045
gen 40046
gen 40047
gen 40048
gen 40049
gen 40050
gen 40051
gen 40052
gen 40053
mp 2013 39864 40054
intro 40055
= 1374 1945
imp 40057 89
all 40058
imp 40059 89
+ 1950 364
= 739 40061
imp 40062 89
all 40063
imp 40064 89
imp 40065 89
imp 40060 40066
imp 40067 89
= 562 1960
imp 40069 89
all 40070
imp 40071 89
+ 1965 127
= 739 40073
imp 40074 89
all 40075
imp 40076 89
imp 40077 89
imp 40072 40078
imp 40079 89
imp 40080 2237
imp 40081 89
imp 40082 89
imp 40068 40083
imp 40084 89
imp 40085 89
imp 2021 40086
imp 40087 89
imp 40088 89
all 40089
imp 40090 89
spec 40089 1 4778
* 15766 1154
s 40093
= 1374 40094
imp 40095 89
all 40096
imp 40097 89
* 1 40094
+ 40099 364
= 1216 40100
imp 40101 89
all 40102
imp 40103 89
imp 40104 89
imp 40098 40105
imp 40106 89
* 15783 1154
s 40108
= 562 40109
imp 40110 89
all 40111
imp 40112 89
* 1 40109
+ 40114 127
= 1216 40115
imp 40116 89
all 40117
imp 40118 89
imp 40119 89
imp 40113 40120
imp 40121 89
* 15800 1154
s 40123
= 7 40124
imp 40125 89
all 40126
imp 40127 89
* 1 40124
+ 40129 5
= 1216 40130
imp 40131 89
all 40132
imp 40133 89
imp 40134 89
imp 40128 40135
imp 40136 89
imp 40137 89
imp 40122 40138
imp 40139 89
imp 40140 89
imp 40107 40141
imp 40142 89
* 15766 690
s 40144
= 1374 40145
imp 40146 89
all 40147
imp 40148 89
* 1 40145
+ 40150 364
= 739 40151
imp 40152 89
all 40153
imp 40154 89
imp 40155 89
imp 40149 40156
imp 40157 89
* 15783 690
s 40159
= 562 40160
imp 40161 89
all 40162
imp 40163 89
* 1 40160
+ 40165 127
= 739 40166
imp 40167 89
all 40168
imp 40169 89
imp 40170 89
imp 40164 40171
imp 40172 89
* 15800 690
s 40174
= 7 40175
imp 40176 89
all 40177
imp 40178 89
* 1 40175
+ 40180 5
= 739 40181
imp 40182 89
all 40183
imp 40184 89
imp 40185 89
imp 40179 40186
imp 40187 89
imp 40188 89
imp 40173 40189
imp 40190 89
imp 40191 89
imp 40158 40192
imp 40193 89
imp 40143 40194
imp 919 40195
imp 37313 40196
* 9088 1216
s 40198
= 1619 40199
imp 40200 89
all 40201
imp 40202 89
* 1 40199
+ 40204 512
= 1453 40205
imp 40206 89
all 40207
imp 40208 89
imp 40209 89
imp 40203 40210
imp 40211 89
* 9105 1216
s 40213
= 169 40214
imp 40215 89
all 40216
imp 40217 89
* 1 40214
+ 40219 17
= 1453 40220
imp 40221 89
all 40222
imp 40223 89
imp 40224 89
imp 40218 40225
imp 40226 89
* 9122 1216
s 40228
= 7 40229
imp 40230 89
all 40231
imp 40232 89
* 1 40229
+ 40234 5
= 1453 40235
imp 40236 89
all 40237
imp 40238 89
imp 40239 89
imp 40233 40240
imp 40241 89
imp 40242 89
imp 40227 40243
imp 40244 89
imp 40245 89
imp 40212 40246
imp 40247 89
* 9088 739
s 40249
= 1619 40250
imp 40251 89
all 40252
imp 40253 89
* 1 40250
+ 40255 512
= 1154 40256
imp 40257 89
all 40258
imp 40259 89
imp 40260 89
imp 40254 40261
imp 40262 89
* 9105 739
s 40264
= 169 40265
imp 40266 89
all 40267
imp 40268 89
* 1 40265
+ 40270 17
= 1154 40271
imp 40272 89
all 40273
imp 40274 89
imp 40275 89
imp 40269 40276
imp 40277 89
* 9122 739
s 40279
= 7 40280
imp 40281 89
all 40282
imp 40283 89
* 1 40280
+ 40285 5
= 1154 40286
imp 40287 89
all 40288
imp 40289 89
imp 40290 89
imp 40284 40291
imp 40292 89
imp 40293 89
imp 40278 40294
imp 40295 89
imp 40296 89
imp 40263 40297
imp 40298 89
imp 40248 40299
imp 29841 40300
imp 32287 40301
all 40302
imp 8152 3390
imp 3339 40304
imp 32295 40305
all 40306
all 40307
imp 8391 2828
imp 35996 40309
imp 32409 40310
all 40311
all 40312
all 40313
imp 8646 8152
imp 1233 40315
imp 39197 40316
all 40317
all 40318
all 40319
all 40320
imp 14582 37155
imp 1233 40322
imp 39213 40323
all 40324
all 40325
all 40326
all 40327
all 40328
imp 14838 1341
imp 1233 40330
imp 39258 40331
all 40332
all 40333
all 40334
all 40335
all 40336
all 40337
= 8449 1243
imp 40339 89
all 40340
imp 40341 89
imp 40342 89
imp 1241 40343
imp 40344 89
= 8449 1260
imp 40346 89
all 40347
imp 40348 89
imp 40349 89
imp 1258 40350
imp 40351 89
= 8449 1277
imp 40353 89
all 40354
imp 40355 89
imp 40356 89
imp 1275 40357
imp 40358 89
imp 40359 89
imp 40352 40360
imp 40361 89
imp 40362 89
imp 40345 40363
imp 40364 89
imp 40365 1341
imp 1233 40366
imp 39278 40367
all 40368
all 40369
all 40370
all 40371
all 40372
all 40373
all 40374
spec 1352 739 4778
spec 40375 690 40376
spec 40338 519 40377
spec 40329 512 40378
spec 40321 364 40379
spec 40314 1 40380
spec 40308 112 40381
spec 40303 17 40382
spec 40197 5 40383
mp 37204 40384 4778
mp 2021 40385 40011
mp 1806 40386 4778
mp 1863 40027 40387
intro 40388
mp 1866 40092 40389
intro 40390
intro 40391
mp 1806 4778 4778
intro 40393
intro 40394
mp 1808 4778 40395
intro 40396
dne 40397
mp 1806 40392 40398
intro 40399
mp 1808 4778 40029
intro 40401
dne 40402
mp 1749 40400 40403
intro 40404
mp 1809 40405 4778
mp 40091 4778 40406
intro 40407
gen 40408
mp 1811 4778 40409
intro 40410
dne 40411
intro 40412
intro 40413
intro 40414
gen 40415
gen 40416
gen 40417
gen 40418
gen 40419
gen 40420
gen 40421
gen 40422
gen 40423
mp 1881 40056 40424
intro 40425
imp 318 18247
imp 121 40427
spec 214 5 4778
spec 40428 1 40429
= 665 6
imp 40431 89
all 40432
imp 40433 89
imp 40434 121
spec 306 5 4778
spec 40435 1 40436
imp 31227 16701
spec 110 6 4778
spec 40438 193 40439
mp 1738 40440 4778
mp 173 40437 40441
mp 108 40430 40442
spec 306 1 4778
spec 305 5 40444
= 193 6
imp 29600 186
spec 110 193 4778
spec 40447 6 40448
subst 31214 6 193 4778 31246
mp 40446 40449 40450
mp 16313 40445 40451
mp 204 40443 40452
intro 40453
gen 40454
gen 40455
mp 1741 40426 40456
intro 40457
= 7 13967
imp 40459 89
all 40460
imp 40461 89
+ 13972 5
= 1154 40463
imp 40464 89
all 40465
imp 40466 89
imp 40467 89
imp 40462 40468
imp 40469 89
= 512 1
imp 40470 40471
imp 33947 40472
= 169 14060
imp 40474 89
all 40475
imp 40476 89
+ 14065 17
= 1216 40478
imp 40479 89
all 40480
imp 40481 89
imp 40482 89
imp 40477 40483
imp 40484 89
= 7 14060
imp 40486 89
all 40487
imp 40488 89
+ 14065 5
= 1216 40490
imp 40491 89
all 40492
imp 40493 89
imp 40494 89
imp 40489 40495
imp 40496 89
imp 40497 104
imp 40485 40498
all 40499
* 222 1216
s 40501
= 169 40502
imp 40503 89
all 40504
imp 40505 89
* 1 40502
+ 40507 17
= 1453 40508
imp 40509 89
all 40510
imp 40511 89
imp 40512 89
imp 40506 40513
imp 40514 89
= 7 40502
imp 40516 89
all 40517
imp 40518 89
+ 40507 5
= 1453 40520
imp 40521 89
all 40522
imp 40523 89
imp 40524 89
imp 40519 40525
imp 40526 89
imp 40527 104
imp 40515 40528
all 40529
all 40530
= 2085 462
imp 40532 89
all 40533
imp 40534 89
imp 40535 89
imp 460 40536
imp 40537 89
= 2085 617
imp 40539 89
all 40540
imp 40541 89
imp 40542 89
imp 616 40543
imp 40544 89
imp 40545 104
imp 40538 40546
all 40547
all 40548
all 40549
spec 630 690 4778
spec 40550 519 40551
spec 40531 1375 40552
spec 40500 364 40553
spec 40473 17 40554
mp 1635 40555 4778
mp 1687 40556 4778
mp 1718 4778 40557
= 7 13982
imp 40559 89
all 40560
imp 40561 89
+ 13987 5
= 1154 40563
imp 40564 89
all 40565
imp 40566 89
imp 40567 89
imp 40562 40568
imp 40569 89
imp 40570 36602
imp 33959 40571
= 7 14075
imp 40573 89
all 40574
imp 40575 89
+ 14080 5
= 1216 40577
imp 40578 89
all 40579
imp 40580 89
imp 40581 89
imp 40576 40582
imp 40583 89
imp 40584 104
imp 14088 40585
all 40586
spec 40531 1392 40552
spec 40587 127 40588
spec 40572 5 40589
mp 1652 40590 4778
mp 1699 40591 4778
mp 1719 4778 40592
imp 14010 18633
imp 33971 40594
imp 14103 104
imp 34013 40596
all 40597
spec 40531 1409 40552
spec 40598 112 40599
spec 40595 1 40600
mp 1669 40601 4778
mp 1711 40602 4778
mp 1720 40593 40603
intro 40604
mp 1723 40558 40605
intro 40606
intro 40607
mp 1711 4778 4778
intro 40609
intro 40610
mp 1713 4778 40611
intro 40612
dne 40613
mp 1711 40608 40614
intro 40615
mp 1699 4778 4778
intro 40617
intro 40618
mp 1713 4778 40619
intro 40620
dne 40621
mp 1699 40616 40622
intro 40623
mp 1714 4778 4778
intro 40625
intro 40626
mp 1716 4778 40627
intro 40628
dne 40629
mp 1714 40624 40630
intro 40631
mp 1687 4778 4778
intro 40633
intro 40634
mp 1716 4778 40635
intro 40636
dne 40637
mp 1687 40632 40638
intro 40639
mp 1717 40640 4778
intro 40641
mp 1669 4778 4778
intro 40643
intro 40644
mp 1671 4778 40645
intro 40646
dne 40647
mp 1669 40642 40648
intro 40649
mp 1652 4778 4778
intro 40651
intro 40652
mp 1671 4778 40653
intro 40654
dne 40655
mp 1652 40650 40656
intro 40657
mp 1672 4778 4778
intro 40659
intro 40660
mp 1674 4778 40661
intro 40662
dne 40663
mp 1672 40658 40664
intro 40665
mp 1635 4778 4778
intro 40667
intro 40668
mp 1674 4778 40669
intro 40670
dne 40671
mp 1635 40666 40672
intro 40673
mp 1675 40674 4778
intro 40675
intro 40676
gen 40677
gen 40678
gen 40679
gen 40680
gen 40681
gen 40682
gen 40683
gen 40684
gen 40685
mp 1737 40458 40686
intro 40687
= 7 33368
imp 40689 89
all 40690
imp 40691 89
+ 33373 5
= 1216 40693
imp 40694 89
all 40695
imp 40696 89
imp 40697 89
imp 40692 40698
imp 40699 89
imp 40700 89
all 40701
imp 1462 89
all 40703
imp 40704 89
= 2085 257
imp 40706 89
all 40707
imp 40708 89
imp 40709 89
imp 246 40710
imp 40711 89
imp 40712 89
all 40713
imp 40714 89
all 40715
spec 274 739 4778
spec 40716 690 40717
spec 40705 2704 40718
= 7 33422
imp 40720 89
all 40721
imp 40722 89
+ 33427 5
= 1453 40724
imp 40725 89
all 40726
imp 40727 89
imp 40728 89
imp 40723 40729
imp 40730 89
* 1204 1939
s 40732
* 40733 690
s 40734
= 562 40735
imp 40736 89
all 40737
imp 40738 89
* 1 40735
+ 40740 127
= 739 40741
imp 40742 89
all 40743
imp 40744 89
imp 40745 89
imp 40739 40746
imp 40747 89
= 7 40735
imp 40749 89
all 40750
imp 40751 89
+ 40740 5
= 739 40753
imp 40754 89
all 40755
imp 40756 89
imp 40757 89
imp 40752 40758
imp 40759 89
* 1204 2518
s 40761
* 40762 739
s 40763
= 169 40764
imp 40765 89
all 40766
imp 40767 89
* 1 40764
+ 40769 17
= 1154 40770
imp 40771 89
all 40772
imp 40773 89
imp 40774 89
imp 40768 40775
imp 40776 89
= 7 40764
imp 40778 89
all 40779
imp 40780 89
+ 40769 5
= 1154 40782
imp 40783 89
all 40784
imp 40785 89
imp 40786 89
imp 40781 40787
imp 40788 89
imp 40789 104
imp 40777 40790
* 1204 38162
s 40792
* 40793 1154
s 40794
= 169 40795
imp 40796 89
all 40797
imp 40798 89
* 1 40795
+ 40800 17
= 1216 40801
imp 40802 89
all 40803
imp 40804 89
imp 40805 89
imp 40799 40806
imp 40807 89
= 7 40795
imp 40809 89
all 40810
imp 40811 89
+ 40800 5
= 1216 40813
imp 40814 89
all 40815
imp 40816 89
imp 40817 89
imp 40812 40818
imp 40819 89
imp 40820 104
imp 40808 40821
all 40822
spec 40531 1536 40552
spec 40823 1 40824
spec 40791 112 40825
* 6 739
s 40827
= 169 40828
imp 40829 89
all 40830
imp 40831 89
* 1 40828
+ 40833 17
= 1154 40834
imp 40835 89
all 40836
imp 40837 89
imp 40838 89
imp 40832 40839
imp 40840 89
+ 1375 1234
+ 1205 9292
= 40843 1
+ 512 512
+ 512 40845
+ 127 40846
+ 127 40847
+ 127 40848
= 1 40732
= 40732 1
* 20711 39885
+ 364 519
* 20711 40853
= 40854 1
+ 127 40845
+ 127 40856
+ 39885 40857
+ 519 519
+ 364 40859
+ 364 40860
+ 40853 40861
= 40862 1
+ 512 40857
+ 127 40864
+ 519 40861
+ 364 40866
= 40867 12604
= 40866 1
+ 512 40856
+ 127 40870
+ 519 40860
+ 364 40872
= 40873 12604
+ 519 12604
+ 364 4473
= 40875 40876
spec 22116 127 22117
spec 40877 40845 40878
refl 40871
law 40880
subst 40874 40870 40847 40879 40881
spec 40877 40856 40878
subst 40869 40871 40848 40882 40883
refl 40865
law 40885
subst 40868 40864 40848 40884 40886
+ 40853 1
= 40888 40876
+ 23909 1
= 40890 12672
all 40891
spec 23 127 4778
spec 40892 512 40893
spec 40889 40857 40894
subst 40863 40865 40849 40887 40895
* 51 39885
* 19230 39885
+ 40897 40898
* 51 40853
* 19230 40853
+ 40900 40901
= 40902 1
+ 39885 40898
+ 40853 40901
= 40905 40888
= 40901 1
+ 39885 39885
+ 40853 40853
= 40909 1
+ 512 39885
+ 127 40911
+ 519 40853
+ 364 40913
= 40914 12604
spec 40877 512 40878
refl 40912
law 40917
subst 40915 40911 40856 40916 40918
spec 40889 39885 40894
subst 40910 40912 40857 40919 40920
+ 40897 40897
+ 40900 40900
= 40923 1
+ 39885 40897
+ 40853 40900
= 40926 40888
= 40900 1
* 51 512
+ 20342 40929
* 51 364
* 51 519
+ 40931 40932
= 40933 1
+ 127 40929
+ 364 40932
= 40936 12604
spec 56 512 4778
refl 40935
law 40939
subst 40937 40929 512 40938 40940
+ 1 40932
= 40933 40942
spec 56 127 4778
refl 40930
law 40945
subst 40943 20342 127 40944 40946
subst 40934 40935 39885 40941 40947
* 51 12604
+ 40931 55
= 40949 40950
spec 20365 127 20366
spec 40951 512 40952
subst 40928 40930 39885 40948 40953
refl 40925
law 40955
subst 40927 40897 39885 40954 40956
+ 1 40900
= 40923 40958
refl 40922
law 40960
subst 40959 40897 39885 40954 40961
subst 40924 40925 40908 40957 40962
spec 24557 39885 24558
subst 40907 40922 40908 40963 40964
subst 40907 40908 40857 40921 40965
refl 40904
law 40967
subst 40906 40898 40857 40966 40968
+ 1 40901
= 40902 40970
refl 40899
law 40972
subst 40971 40897 39885 40954 40973
subst 40903 40904 40858 40969 40974
spec 24573 39885 24574
subst 40855 40899 40858 40975 40976
subst 40855 40858 40849 40896 40977
* 20711 1535
* 20711 1939
= 40980 24571
refl 40979
law 40982
subst 40981 1535 39885 39887 40983
* 1 1939
= 40732 40985
refl 1536
law 40987
subst 40986 1204 20711 20742 40988
subst 40851 40979 40852 40984 40989
subst 40851 40852 40849 40978 40990
subst 40850 1536 40849 40991 40988
+ 127 127
+ 127 40993
+ 40846 40994
+ 519 40859
+ 364 364
+ 364 40997
+ 40996 40998
= 40999 1
+ 127 40857
+ 512 41001
+ 364 40861
+ 519 41003
= 41004 1
spec 40877 40857 40878
subst 41005 40865 40849 40887 41006
+ 40845 40994
+ 512 41008
+ 40859 40998
+ 519 41010
= 41011 4473
= 41010 1
+ 127 39885
+ 127 41014
+ 512 41015
+ 364 40853
+ 364 41017
+ 519 41018
= 41019 1
+ 512 41014
+ 127 41021
+ 519 41017
+ 364 41023
= 41024 12604
= 41023 1
spec 40877 39885 40878
subst 41026 40912 40857 40919 41027
refl 41022
law 41029
subst 41025 41021 40857 41028 41030
spec 40877 41014 40878
subst 41020 41022 41001 41031 41032
+ 512 40994
+ 512 41034
+ 519 40998
+ 519 41036
= 41037 4473
= 41036 1
+ 512 40993
+ 127 41040
+ 519 40997
+ 364 41042
= 41043 12604
= 41042 1
+ 127 1535
+ 364 1939
= 41047 12604
refl 41046
law 41049
subst 41048 1535 39885 39887 41050
spec 40877 127 40878
subst 41045 41046 41014 41051 41052
refl 41041
law 41054
subst 41044 41040 41014 41053 41055
spec 40877 40993 40878
subst 41039 41041 41015 41056 41057
refl 41035
law 41059
subst 41038 41034 41015 41058 41060
+ 40859 1
+ 519 4473
= 41062 41063
+ 690 5
+ 41065 1
= 41066 22113
all 41067
spec 23 512 4778
spec 41068 512 41069
spec 41064 40994 41070
subst 41013 41035 41016 41061 41071
subst 41013 41016 41001 41033 41072
refl 41009
law 41074
subst 41012 41008 41001 41073 41075
+ 40996 1
+ 519 41062
= 41077 41078
spec 41068 40845 41069
spec 41079 40994 41080
subst 41000 41009 41002 41076 41081
subst 41000 41002 40849 41007 41082
+ 40846 1234
+ 40996 9292
= 41085 41077
= 9292 1
* 20711 127
* 20711 364
= 41089 1
* 19230 127
+ 20342 41091
* 19230 364
+ 40931 41093
= 41094 1
+ 127 41091
+ 364 41093
= 41097 12604
= 41093 1
+ 20342 20342
+ 40931 40931
= 41101 1
+ 127 20342
+ 364 40931
= 41104 12604
refl 41103
law 41106
subst 41105 20342 127 40944 41107
+ 1 40931
= 41101 41109
refl 41100
law 41111
subst 41110 20342 127 40944 41112
subst 41102 41103 40993 41108 41113
spec 24557 127 24558
subst 41099 41100 40993 41114 41115
refl 41096
law 41117
subst 41098 41091 40993 41116 41118
+ 1 41093
= 41094 41120
refl 41092
law 41122
subst 41121 20342 127 40944 41123
subst 41095 41096 40994 41119 41124
spec 24573 127 24574
subst 41090 41092 40994 41125 41126
* 1 364
= 9292 41128
refl 1234
law 41130
subst 41129 1204 20711 20742 41131
subst 41087 41088 40994 41127 41132
refl 41084
law 41134
subst 41086 1234 40994 41133 41135
+ 1 9292
= 40843 41137
= 1205 1
* 20711 512
* 20711 519
= 41141 1
* 19230 512
+ 40929 41143
* 19230 519
+ 40932 41145
= 41146 1
+ 512 41143
+ 519 41145
= 41149 4473
= 41145 1
+ 40929 40929
+ 40932 40932
= 41153 1
+ 512 40929
+ 519 40932
= 41156 4473
refl 41155
law 41158
subst 41157 40929 512 40938 41159
= 41153 40942
refl 41152
law 41162
subst 41161 40929 512 40938 41163
subst 41154 41155 40845 41160 41164
spec 24557 512 24558
subst 41151 41152 40845 41165 41166
refl 41148
law 41168
subst 41150 41143 40845 41167 41169
+ 1 41145
= 41146 41171
refl 41144
law 41173
subst 41172 40929 512 40938 41174
subst 41147 41148 40846 41170 41175
spec 24573 512 24574
subst 41142 41144 40846 41176 41177
* 1 519
= 1205 41179
refl 1375
law 41181
subst 41180 1204 20711 20742 41182
subst 41139 41140 40846 41178 41183
refl 40842
law 41185
subst 41138 1375 40846 41184 41186
subst 40844 41084 40995 41136 41187
subst 40844 40995 40849 41083 41188
subst 40844 40849 1536 40992 41189
+ 9293 1
= 41191 1375
imp 41192 89
all 41193
imp 41194 89
+ 1376 1
= 41196 1205
imp 41197 89
all 41198
imp 41199 89
+ 1366 1375
s 41201
* 41202 739
s 41203
= 7 41204
imp 41205 89
all 41206
imp 41207 89
* 1 41204
+ 41209 5
= 1154 41210
imp 41211 89
all 41212
imp 41213 89
imp 41214 89
imp 41208 41215
imp 41216 89
imp 40731 41217
imp 41200 41218
spec 35050 1234 4778
spec 41219 1 41220
+ 7104 1
= 41222 1375
imp 41223 89
all 41224
imp 41225 89
= 41191 7104
imp 41227 89
all 41228
imp 41229 89
= 41196 7178
imp 41231 89
all 41232
imp 41233 89
+ 7178 1
= 41235 5
imp 41236 89
all 41237
imp 41238 89
= 41196 5
imp 41240 89
all 41241
imp 41242 89
imp 41239 41243
imp 41234 41244
+ 1620 1
= 41246 17
imp 41247 89
all 41248
imp 41249 89
= 41246 5
imp 41251 89
all 41252
imp 41253 89
imp 108 41254
imp 41250 41255
all 41256
spec 125 1235 4778
spec 41257 7186 41258
spec 41245 9292 41259
+ 1235 792
= 41261 7186
spec 41228 792 4778
+ 9293 792
= 41264 1
+ 51 40994
+ 51 41266
+ 51 41267
= 1 7104
= 7104 1
* 20711 12548
* 20711 12551
= 41272 1
+ 51 40993
+ 51 41274
+ 12548 41275
+ 51 40997
+ 51 41277
+ 12551 41278
= 41279 1
+ 127 41275
+ 51 41281
+ 364 41278
+ 51 41283
= 41284 216
= 41283 1
+ 127 41274
+ 51 41287
+ 364 41277
+ 51 41289
= 41290 216
spec 12671 40993 12677
refl 41288
law 41293
subst 41291 41287 41266 41292 41294
spec 12671 41274 12677
subst 41286 41288 41267 41295 41296
refl 41282
law 41298
subst 41285 41281 41267 41297 41299
spec 12683 41275 12684
subst 41280 41282 41268 41300 41301
* 19230 12548
+ 20333 41303
* 51 12551
* 19230 12551
+ 41305 41306
= 41307 1
+ 12548 41303
+ 12551 41306
= 41310 12682
= 41306 1
+ 12548 12548
+ 12551 12551
= 41314 1
+ 127 12548
+ 51 41316
+ 364 12551
+ 51 41318
= 41319 216
spec 12671 127 12677
refl 41317
law 41322
subst 41320 41316 41274 41321 41323
spec 12683 12548 12684
subst 41315 41317 41275 41324 41325
+ 20333 20333
+ 41305 41305
= 41328 1
+ 12548 20333
+ 12551 41305
= 41331 12682
= 41305 1
+ 20330 40931
= 41334 1
+ 51 40931
= 41336 216
refl 20346
law 41338
subst 41337 20342 127 40944 41339
= 41334 41109
refl 20343
law 41342
subst 41341 20330 51 20354 41343
subst 41335 20346 12548 41340 41344
spec 20361 127 20367
subst 41333 20343 12548 41345 41346
refl 41330
law 41348
subst 41332 20333 12548 41347 41349
+ 1 41305
= 41328 41351
refl 41327
law 41353
subst 41352 20333 12548 41347 41354
subst 41329 41330 41313 41350 41355
spec 24557 12548 24558
subst 41312 41327 41313 41356 41357
subst 41312 41313 41275 41326 41358
refl 41309
law 41360
subst 41311 41303 41275 41359 41361
+ 1 41306
= 41307 41363
refl 41304
law 41365
subst 41364 20333 12548 41347 41366
subst 41308 41309 41276 41362 41367
spec 24573 12548 24574
subst 41273 41304 41276 41368 41369
subst 41273 41276 41268 41302 41370
* 20711 561
* 20711 563
= 41373 24571
refl 41372
law 41375
subst 41374 561 12548 12628 41376
* 1 563
= 7104 41378
refl 7186
law 41380
subst 41379 1204 20711 20742 41381
subst 41270 41372 41271 41377 41382
subst 41270 41271 41268 41371 41383
subst 41269 7186 41268 41384 41381
+ 41266 19230
+ 51 40998
+ 41387 19230
= 41388 1
+ 40994 19230
+ 51 41390
+ 40998 19230
+ 51 41392
= 41393 216
= 41392 1
+ 40993 19230
+ 127 41396
+ 40997 19230
+ 364 41398
= 41399 12604
= 41398 1
+ 127 20183
+ 364 21430
= 41403 1
spec 12671 12548 12677
subst 41404 41317 41275 41324 41405
+ 127 20491
+ 364 21494
= 41408 12604
refl 41407
law 41410
subst 41409 20491 20183 21499 41411
+ 40997 1
+ 364 12604
= 41413 41414
spec 40892 127 40893
spec 41415 19230 41416
subst 41401 41407 41402 41412 41417
subst 41401 41402 41275 41406 41418
refl 41397
law 41420
subst 41400 41396 41275 41419 41421
+ 40998 1
+ 364 41413
= 41423 41424
spec 40892 40993 40893
spec 41425 19230 41426
subst 41395 41397 41281 41422 41427
subst 41395 41281 41267 41297 41428
refl 41391
law 41430
subst 41394 41390 41267 41429 41431
+ 41387 1
+ 51 41423
= 41433 41434
spec 12594 40994 12595
spec 41435 19230 41436
subst 41389 41391 41268 41432 41437
+ 41266 792
+ 41387 792
= 41440 41433
refl 41439
law 41442
subst 41441 792 19230 19252 41443
= 41264 26601
= 9293 1
+ 40994 51
+ 40998 51
= 41448 1
+ 40993 51
+ 127 41450
+ 40997 51
+ 364 41452
= 41453 12604
= 41452 1
+ 127 12603
+ 364 12609
= 41457 12604
refl 41456
law 41459
subst 41458 12603 12548 12608 41460
spec 41415 51 41416
subst 41455 41456 41316 41461 41462
subst 41455 41316 41274 41321 41463
refl 41451
law 41465
subst 41454 41450 41274 41464 41466
spec 41425 51 41426
subst 41449 41451 41287 41467 41468
subst 41449 41287 41266 41292 41469
s 40994
= 1 41448
+ 40994 0
s 41473
+ 40998 0
s 41475
= 41476 193
add0 40994
law 41478
refl 41474
law 41480
subst 41477 41473 40994 41479 41481
addS 40994 0
law 41483
subst 41449 41474 41471 41482 41484
refl 41447
law 41486
subst 41472 41447 41471 41485 41487
= 9293 193
refl 1235
law 41490
subst 41489 1234 40994 41133 41491
subst 41446 41471 41447 41488 41492
subst 41446 41447 41266 41470 41493
refl 41261
law 41495
subst 41445 1235 41266 41494 41496
subst 41265 41439 41386 41444 41497
subst 41265 41386 41268 41438 41498
subst 41265 41268 7186 41385 41499
mp 41262 41263 41500
intro 41501
mp 41230 41260 41502
= 4254 1204
imp 41504 89
all 41505
imp 41506 89
= 41235 1750
imp 41508 89
all 41509
imp 41510 89
imp 18917 41511
imp 41507 41512
+ 15765 1
= 41514 1750
imp 41515 89
all 41516
imp 41517 89
imp 108 41518
imp 41507 41519
all 41520
= 4254 112
imp 41522 89
all 41523
imp 41524 89
= 41514 148
imp 41526 89
all 41527
imp 41528 89
imp 108 41529
imp 41525 41530
all 41531
all 41532
spec 157 1204 4778
spec 41533 1204 41534
spec 41521 561 41535
spec 41513 364 41536
spec 92 1204 4778
mp 41507 41537 41538
mp 29770 41539 4778
mp 41226 41503 41540
mp 41195 41221 41541
mp 40700 41542 4778
subst 40841 40842 1536 41190 41543
mp 40760 40826 41544
mp 40748 41545 4778
subst 40731 1 112 41546 4778
mp 33381 4778 41547
intro 41548
gen 41549
mp 40702 40719 41550
intro 41551
dne 41552
mp 1498 4778 41553
= 7 33383
imp 41555 89
all 41556
imp 41557 89
+ 33388 5
= 1216 41559
imp 41560 89
all 41561
imp 41562 89
imp 41563 89
imp 41558 41564
imp 41565 89
imp 41566 89
all 41567
spec 40705 9104 40718
= 7 33437
imp 41570 89
all 41571
imp 41572 89
+ 33442 5
= 1453 41574
imp 41575 89
all 41576
imp 41577 89
imp 41578 89
imp 41573 41579
imp 41580 89
+ 40732 51
s 41582
* 41583 690
s 41584
= 665 41585
imp 41586 89
all 41587
imp 41588 89
* 1 41585
+ 41590 112
= 739 41591
imp 41592 89
all 41593
imp 41594 89
imp 41595 89
imp 41589 41596
imp 41597 89
= 7 41585
imp 41599 89
all 41600
imp 41601 89
+ 41590 5
= 739 41603
imp 41604 89
all 41605
imp 41606 89
imp 41607 89
imp 41602 41608
imp 41609 89
+ 40761 51
s 41611
* 41612 739
s 41613
= 169 41614
imp 41615 89
all 41616
imp 41617 89
* 1 41614
+ 41619 17
= 1154 41620
imp 41621 89
all 41622
imp 41623 89
imp 41624 89
imp 41618 41625
imp 41626 89
= 7 41614
imp 41628 89
all 41629
imp 41630 89
+ 41619 5
= 1154 41632
imp 41633 89
all 41634
imp 41635 89
imp 41636 89
imp 41631 41637
imp 41638 89
imp 41639 104
imp 41627 41640
+ 40792 51
s 41642
* 41643 1154
s 41644
= 169 41645
imp 41646 89
all 41647
imp 41648 89
* 1 41645
+ 41650 17
= 1216 41651
imp 41652 89
all 41653
imp 41654 89
imp 41655 89
imp 41649 41656
imp 41657 89
= 7 41645
imp 41659 89
all 41660
imp 41661 89
+ 41650 5
= 1216 41663
imp 41664 89
all 41665
imp 41666 89
imp 41667 89
imp 41662 41668
imp 41669 89
imp 41670 104
imp 41658 41671
all 41672
spec 40531 1553 40552
spec 41673 1 41674
spec 41641 17 41675
+ 1375 1251
+ 1205 9309
= 41678 1
+ 51 40849
= 1 41582
= 41582 1
+ 40849 51
+ 364 40996
+ 364 41684
+ 364 41685
+ 41686 51
= 41687 1
+ 51 40848
+ 127 41689
spec 12671 40848 12677
+ 40848 51
+ 127 41692
+ 41685 51
+ 364 41694
= 41695 12604
= 41694 1
+ 51 40847
+ 127 41698
spec 12671 40847 12677
+ 40847 51
+ 127 41701
+ 41684 51
+ 364 41703
= 41704 12604
= 41703 1
+ 51 40846
+ 127 41707
spec 12671 40846 12677
+ 40846 51
+ 127 41710
+ 40996 51
+ 364 41712
= 41713 12604
= 41712 1
+ 51 40845
+ 512 41716
spec 22112 40845 22118
+ 40845 51
+ 512 41719
+ 40859 51
+ 519 41721
= 41722 4473
= 41721 1
+ 512 22028
spec 22112 512 22118
+ 512 22049
+ 519 12635
= 41728 4473
refl 41727
law 41730
subst 41729 22049 22028 22055 41731
spec 41064 51 41070
subst 41724 41727 41725 41732 41733
subst 41724 41725 41716 41726 41734
refl 41720
law 41736
subst 41723 41719 41716 41735 41737
spec 41079 51 41080
subst 41715 41720 41717 41738 41739
subst 41715 41717 41707 41718 41740
refl 41711
law 41742
subst 41714 41710 41707 41741 41743
+ 41684 1
+ 364 41077
= 41745 41746
spec 40892 40846 40893
spec 41747 51 41748
subst 41706 41711 41708 41744 41749
subst 41706 41708 41698 41709 41750
refl 41702
law 41752
subst 41705 41701 41698 41751 41753
+ 41685 1
+ 364 41745
= 41755 41756
spec 40892 40847 40893
spec 41757 51 41758
subst 41697 41702 41699 41754 41759
subst 41697 41699 41689 41700 41760
refl 41693
law 41762
subst 41696 41692 41689 41761 41763
+ 41686 1
+ 364 41755
= 41765 41766
spec 40892 40848 40893
spec 41767 51 41768
subst 41688 41693 41690 41764 41769
subst 41688 41690 41680 41691 41770
= 41582 24903
refl 1553
law 41773
subst 41772 1536 40849 40991 41774
subst 41682 41683 41680 41771 41775
subst 41681 1553 41680 41776 41774
+ 40846 41266
+ 40996 41387
= 41779 1
+ 51 41001
+ 512 41781
+ 51 41003
+ 519 41783
= 41784 1
+ 51 41002
+ 51 41004
= 41787 216
refl 41786
law 41789
subst 41788 41002 40849 41007 41790
spec 22112 41001 22118
subst 41785 41786 41680 41791 41792
+ 40845 41266
+ 512 41794
+ 40859 41387
+ 519 41796
= 41797 4473
= 41796 1
+ 51 41015
+ 512 41800
+ 51 41018
+ 519 41802
= 41803 1
+ 51 41016
+ 51 41019
= 41806 216
refl 41805
law 41808
subst 41807 41016 41001 41033 41809
spec 22112 41015 22118
subst 41804 41805 41781 41810 41811
+ 512 41266
+ 512 41813
+ 519 41387
+ 519 41815
= 41816 4473
= 41815 1
+ 51 41034
+ 51 41036
= 41820 216
refl 41819
law 41822
subst 41821 41034 41015 41058 41823
spec 22112 40994 22118
subst 41818 41819 41800 41824 41825
refl 41814
law 41827
subst 41817 41813 41800 41826 41828
spec 41064 41266 41070
subst 41799 41814 41801 41829 41830
subst 41799 41801 41781 41812 41831
refl 41795
law 41833
subst 41798 41794 41781 41832 41834
spec 41079 41266 41080
subst 41780 41795 41782 41835 41836
subst 41780 41782 41680 41793 41837
+ 40846 1251
+ 40996 9309
= 41840 41077
= 9309 1
= 9309 24903
refl 1251
law 41844
subst 41843 1234 40994 41133 41845
subst 41842 41447 41266 41470 41846
refl 41839
law 41848
subst 41841 1251 41266 41847 41849
+ 1 9309
= 41678 41851
refl 41677
law 41853
subst 41852 1375 40846 41184 41854
subst 41679 41839 41778 41850 41855
subst 41679 41778 41680 41838 41856
subst 41679 41680 1553 41777 41857
+ 9310 1
= 41859 1375
imp 41860 89
all 41861
imp 41862 89
+ 1393 1
= 41864 1205
imp 41865 89
all 41866
imp 41867 89
+ 1366 1392
s 41869
* 41870 739
s 41871
= 7 41872
imp 41873 89
all 41874
imp 41875 89
* 1 41872
+ 41877 5
= 1154 41878
imp 41879 89
all 41880
imp 41881 89
imp 41882 89
imp 41876 41883
imp 41884 89
imp 41581 41885
imp 41868 41886
spec 35050 1251 4778
spec 41887 1 41888
= 41859 7104
imp 41890 89
all 41891
imp 41892 89
= 41864 7178
imp 41894 89
all 41895
imp 41896 89
= 41864 5
imp 41898 89
all 41899
imp 41900 89
imp 41239 41901
imp 41897 41902
+ 1637 1
= 41904 17
imp 41905 89
all 41906
imp 41907 89
= 41904 5
imp 41909 89
all 41910
imp 41911 89
imp 108 41912
imp 41908 41913
all 41914
spec 125 1252 4778
spec 41915 7186 41916
spec 41903 9292 41917
+ 1252 51
= 41919 7186
spec 41891 51 4778
+ 9310 51
= 41922 1
+ 41267 51
+ 51 41387
+ 41925 51
= 41926 1
+ 41266 51
+ 51 41928
+ 41387 51
+ 51 41930
= 41931 216
= 41930 1
+ 51 41447
+ 51 41448
= 41935 216
refl 41934
law 41937
subst 41936 41447 41266 41470 41938
spec 41435 51 41436
subst 41933 41934 41267 41939 41940
refl 41929
law 41942
subst 41932 41928 41267 41941 41943
+ 41925 1
+ 51 41433
= 41945 41946
spec 12594 41266 12595
spec 41947 51 41948
subst 41927 41929 41268 41944 41949
= 41922 24903
= 9310 1
s 41266
= 1 41930
+ 41266 0
s 41955
+ 41387 0
s 41957
= 41958 193
add0 41266
law 41960
refl 41956
law 41962
subst 41959 41955 41266 41961 41963
addS 41266 0
law 41965
subst 41933 41956 41953 41964 41966
refl 41928
law 41968
subst 41954 41928 41953 41967 41969
= 9310 193
refl 1252
law 41972
subst 41971 1251 41266 41847 41973
subst 41952 41953 41928 41970 41974
subst 41952 41928 41267 41941 41975
refl 41919
law 41977
subst 41951 1252 41267 41976 41978
subst 41923 41924 41268 41950 41979
subst 41923 41268 7186 41385 41980
mp 41920 41921 41981
intro 41982
mp 41893 41918 41983
mp 41226 41984 41540
mp 41863 41889 41985
mp 41566 41986 4778
subst 40841 41677 1553 41858 41987
mp 41610 41676 41988
mp 41598 41989 4778
subst 41581 1 17 41990 4778
mp 33396 4778 41991
intro 41992
gen 41993
mp 41568 41569 41994
intro 41995
dne 41996
mp 1513 4778 41997
all 33412
spec 40705 9121 40718
= 169 33398
imp 42001 89
all 42002
imp 42003 89
+ 33403 17
= 1216 42005
imp 42006 89
all 42007
imp 42008 89
imp 42009 89
imp 42004 42010
imp 42011 89
+ 40732 792
s 42013
* 42014 690
s 42015
= 169 42016
imp 42017 89
all 42018
imp 42019 89
* 1 42016
+ 42021 17
= 739 42022
imp 42023 89
all 42024
imp 42025 89
imp 42026 89
imp 42020 42027
imp 42028 89
= 7 42016
imp 42030 89
all 42031
imp 42032 89
+ 42021 5
= 739 42034
imp 42035 89
all 42036
imp 42037 89
imp 42038 89
imp 42033 42039
imp 42040 89
+ 40761 792
s 42042
* 42043 739
s 42044
= 169 42045
imp 42046 89
all 42047
imp 42048 89
* 1 42045
+ 42050 17
= 1154 42051
imp 42052 89
all 42053
imp 42054 89
imp 42055 89
imp 42049 42056
imp 42057 89
= 7 42045
imp 42059 89
all 42060
imp 42061 89
+ 42050 5
= 1154 42063
imp 42064 89
all 42065
imp 42066 89
imp 42067 89
imp 42062 42068
imp 42069 89
imp 42070 104
imp 42058 42071
+ 40792 792
s 42073
* 42074 1154
s 42075
= 169 42076
imp 42077 89
all 42078
imp 42079 89
* 1 42076
+ 42081 17
= 1216 42082
imp 42083 89
all 42084
imp 42085 89
imp 42086 89
imp 42080 42087
imp 42088 89
= 7 42076
imp 42090 89
all 42091
imp 42092 89
+ 42081 5
= 1216 42094
imp 42095 89
all 42096
imp 42097 89
imp 42098 89
imp 42093 42099
imp 42100 89
imp 42101 104
imp 42089 42102
all 42103
spec 40531 1570 40552
spec 42104 1 42105
spec 42072 5 42106
+ 1375 1268
+ 1205 9326
= 42109 1
+ 51 41680
= 1 42013
= 42013 1
+ 40849 19230
+ 41686 19230
= 42115 1
+ 51 41689
+ 127 42117
+ 51 41685
+ 51 42119
+ 364 42120
= 42121 1
+ 51 41690
+ 364 42119
+ 51 42124
= 42125 216
refl 42123
law 42127
subst 42126 41690 41680 41691 42128
spec 12671 41689 12677
subst 42122 42123 42111 42129 42130
+ 40848 19230
+ 127 42132
+ 41685 19230
+ 364 42134
= 42135 12604
= 42134 1
+ 51 41698
+ 127 42138
+ 51 41684
+ 51 42140
+ 364 42141
= 42142 1
+ 51 41699
+ 364 42140
+ 51 42145
= 42146 216
refl 42144
law 42148
subst 42147 41699 41689 41700 42149
spec 12671 41698 12677
subst 42143 42144 42117 42150 42151
+ 40847 19230
+ 127 42153
+ 41684 19230
+ 364 42155
= 42156 12604
= 42155 1
+ 51 41707
+ 127 42159
+ 51 40996
+ 51 42161
+ 364 42162
= 42163 1
+ 51 41708
+ 364 42161
+ 51 42166
= 42167 216
refl 42165
law 42169
subst 42168 41708 41698 41709 42170
spec 12671 41707 12677
subst 42164 42165 42138 42171 42172
+ 40846 19230
+ 127 42174
+ 40996 19230
+ 364 42176
= 42177 12604
= 42176 1
+ 51 41716
+ 512 42180
+ 51 40859
+ 51 42182
+ 519 42183
= 42184 1
+ 51 41717
+ 519 42182
+ 51 42187
= 42188 216
refl 42186
law 42190
subst 42189 41717 41707 41718 42191
spec 22112 41716 22118
subst 42185 42186 42159 42192 42193
+ 40845 19230
+ 512 42195
+ 40859 19230
+ 519 42197
= 42198 4473
= 42197 1
+ 512 22029
+ 519 19191
= 42202 1
+ 51 41725
+ 519 12547
+ 51 42205
= 42206 216
refl 42204
law 42208
subst 42207 41725 41716 41726 42209
spec 22112 22028 22118
subst 42203 42204 42180 42210 42211
+ 512 22106
+ 519 19231
= 42214 4473
refl 42213
law 42216
subst 42215 22106 22029 22120 42217
spec 41064 19230 41070
subst 42200 42213 42201 42218 42219
subst 42200 42201 42180 42212 42220
refl 42196
law 42222
subst 42199 42195 42180 42221 42223
spec 41079 19230 41080
subst 42179 42196 42181 42224 42225
subst 42179 42181 42159 42194 42226
refl 42175
law 42228
subst 42178 42174 42159 42227 42229
spec 41747 19230 41748
subst 42158 42175 42160 42230 42231
subst 42158 42160 42138 42173 42232
refl 42154
law 42234
subst 42157 42153 42138 42233 42235
spec 41757 19230 41758
subst 42137 42154 42139 42236 42237
subst 42137 42139 42117 42152 42238
refl 42133
law 42240
subst 42136 42132 42117 42239 42241
spec 41767 19230 41768
subst 42116 42133 42118 42242 42243
subst 42116 42118 42111 42131 42244
+ 40849 792
+ 41686 792
= 42247 41765
refl 42246
law 42249
subst 42248 792 19230 19252 42250
= 42013 26601
refl 1570
law 42253
subst 42252 1536 40849 40991 42254
subst 42113 42246 42114 42251 42255
subst 42113 42114 42111 42245 42256
subst 42112 1570 42111 42257 42254
+ 40846 41267
+ 40996 41925
= 42260 1
+ 51 41781
+ 512 42262
+ 51 41783
+ 519 42264
= 42265 1
+ 51 41782
+ 51 41784
= 42268 216
refl 42267
law 42270
subst 42269 41782 41680 41793 42271
spec 22112 41781 22118
subst 42266 42267 42111 42272 42273
+ 40845 41267
+ 512 42275
+ 40859 41925
+ 519 42277
= 42278 4473
= 42277 1
+ 51 41800
+ 512 42281
+ 51 41802
+ 519 42283
= 42284 1
+ 51 41801
+ 51 41803
= 42287 216
refl 42286
law 42289
subst 42288 41801 41781 41812 42290
spec 22112 41800 22118
subst 42285 42286 42262 42291 42292
+ 512 41267
+ 512 42294
+ 519 41925
+ 519 42296
= 42297 4473
= 42296 1
+ 51 41813
+ 51 41815
= 42301 216
refl 42300
law 42303
subst 42302 41813 41800 41826 42304
spec 22112 41266 22118
subst 42299 42300 42281 42305 42306
refl 42295
law 42308
subst 42298 42294 42281 42307 42309
spec 41064 41267 41070
subst 42280 42295 42282 42310 42311
subst 42280 42282 42262 42293 42312
refl 42276
law 42314
subst 42279 42275 42262 42313 42315
spec 41079 41267 41080
subst 42261 42276 42263 42316 42317
subst 42261 42263 42111 42274 42318
+ 40846 1268
+ 40996 9326
= 42321 41077
= 9326 1
+ 40994 792
+ 40998 792
= 42325 41423
refl 42324
law 42327
subst 42326 792 19230 19252 42328
= 9326 26601
refl 1268
law 42331
subst 42330 1234 40994 41133 42332
subst 42323 42324 41390 42329 42333
subst 42323 41390 41267 41429 42334
refl 42320
law 42336
subst 42322 1268 41267 42335 42337
+ 1 9326
= 42109 42339
refl 42108
law 42341
subst 42340 1375 40846 41184 42342
subst 42110 42320 42259 42338 42343
subst 42110 42259 42111 42319 42344
subst 42110 42111 1570 42258 42345
+ 9327 1
= 42347 1375
imp 42348 89
all 42349
imp 42350 89
+ 1410 1
= 42352 1205
imp 42353 89
all 42354
imp 42355 89
+ 1366 1409
s 42357
* 42358 739
s 42359
= 7 42360
imp 42361 89
all 42362
imp 42363 89
* 1 42360
+ 42365 5
= 1154 42366
imp 42367 89
all 42368
imp 42369 89
imp 42370 89
imp 42364 42371
imp 42372 89
imp 33465 42373
imp 42356 42374
spec 35050 1268 4778
spec 42375 1 42376
= 42347 7104
imp 42378 89
all 42379
imp 42380 89
= 42352 7178
imp 42382 89
all 42383
imp 42384 89
= 42352 5
imp 42386 89
all 42387
imp 42388 89
imp 41239 42389
imp 42385 42390
+ 1654 1
= 42392 17
imp 42393 89
all 42394
imp 42395 89
= 42392 5
imp 42397 89
all 42398
imp 42399 89
imp 108 42400
imp 42396 42401
all 42402
spec 125 1269 4778
spec 42403 7186 42404
spec 42391 9292 42405
+ 1269 0
= 42407 7186
spec 42379 0 4778
+ 9327 0
= 42410 1
+ 41268 0
add0 41268
law 42413
= 42410 31289
= 9327 1
s 41267
= 1 41926
+ 41267 0
s 42419
+ 41925 0
s 42421
= 42422 193
add0 41267
law 42424
refl 42420
law 42426
subst 42423 42419 41267 42425 42427
addS 41267 0
law 42429
subst 41927 42420 42417 42428 42430
refl 41924
law 42432
subst 42418 41924 42417 42431 42433
= 9327 193
refl 1269
law 42436
subst 42435 1268 41267 42335 42437
subst 42416 42417 41924 42434 42438
subst 42416 41924 41268 41950 42439
refl 42407
law 42441
subst 42415 1269 41268 42440 42442
subst 42411 42412 41268 42414 42443
subst 42411 41268 7186 41385 42444
mp 42408 42409 42445
intro 42446
mp 42381 42406 42447
mp 41226 42448 41540
mp 42351 42377 42449
mp 33411 42450 4778
subst 40841 42108 1570 42346 42451
mp 42041 42107 42452
mp 42029 42453 4778
subst 33465 1 5 42454 4778
mp 42012 4778 42455
intro 42456
gen 42457
mp 41999 42000 42458
intro 42459
dne 42460
mp 1528 41998 42461
intro 42462
mp 1531 41554 42463
intro 42464
intro 42465
mp 1586 4778 4778
intro 42467
intro 42468
mp 1588 4778 42469
intro 42470
dne 42471
mp 1586 42466 42472
intro 42473
mp 1569 4778 4778
intro 42475
intro 42476
mp 1588 4778 42477
intro 42478
dne 42479
mp 1569 42474 42480
intro 42481
mp 1589 4778 4778
intro 42483
intro 42484
mp 1591 4778 42485
intro 42486
dne 42487
mp 1589 42482 42488
intro 42489
mp 1552 4778 4778
intro 42491
intro 42492
mp 1591 4778 42493
intro 42494
dne 42495
mp 1552 42490 42496
intro 42497
mp 1592 42498 4778
intro 42499
intro 42500
intro 42501
gen 42502
gen 42503
gen 42504
gen 42505
gen 42506
gen 42507
gen 42508
gen 42509
gen 42510
gen 42511
mp 1618 40688 42512
intro 42513
* 6 690
s 42515
= 562 42516
imp 42517 89
all 42518
imp 42519 89
* 1 42516
+ 42521 127
= 739 42522
imp 42523 89
all 42524
imp 42525 89
imp 42526 89
imp 42520 42527
imp 42528 89
+ 9292 2704
+ 364 112
* 1204 42531
= 40842 1
+ 112 40998
+ 112 42534
+ 112 42535
= 1 1536
= 1536 1
+ 112 364
* 20711 42539
= 40852 1
+ 112 40997
+ 112 42542
+ 42539 42543
= 40858 1
+ 364 42543
+ 112 42546
= 40865 128
= 40864 1
+ 364 42542
+ 112 42550
= 40871 128
+ 512 128
+ 127 4478
= 42553 42554
+ 519 8
+ 5 4473
= 42556 42557
all 42558
spec 34 364 4778
spec 42559 112 42560
spec 42555 40997 42561
refl 42551
law 42563
subst 42552 42550 42534 42562 42564
spec 42555 42542 42561
subst 42549 42551 42535 42565 42566
refl 42547
law 42568
subst 42548 42546 42535 42567 42569
+ 39885 1
= 42571 42554
spec 27557 364 27558
spec 42572 42543 42573
subst 42545 42547 42536 42570 42574
* 51 42539
* 19230 42539
+ 42576 42577
= 40899 1
+ 42539 42577
= 40904 42571
= 40898 1
+ 42539 42539
= 40908 1
+ 364 42539
+ 112 42585
= 40912 128
spec 42555 364 42561
refl 42586
law 42589
subst 42587 42585 42542 42588 42590
spec 42572 42539 42573
subst 42584 42586 42543 42591 42592
+ 42576 42576
= 40922 1
+ 42539 42576
= 40925 42571
= 40897 1
+ 20340 40931
= 40930 1
+ 112 40931
= 40935 128
spec 56 364 4778
refl 42601
law 42604
subst 42602 40931 364 42603 42605
+ 1 40929
= 40930 42607
refl 42599
law 42609
subst 42608 20340 112 20348 42610
subst 42600 42601 42539 42606 42611
* 51 128
+ 20342 55
= 42613 42614
spec 20365 112 20366
spec 42615 364 42616
subst 42598 42599 42539 42612 42617
refl 42596
law 42619
subst 42597 42576 42539 42618 42620
+ 1 40897
= 40922 42622
refl 42594
law 42624
subst 42623 42576 42539 42618 42625
subst 42595 42596 42583 42621 42626
spec 24557 42539 24558
subst 42582 42594 42583 42627 42628
subst 42582 42583 42543 42593 42629
refl 42580
law 42631
subst 42581 42577 42543 42630 42632
+ 1 40898
= 40899 42634
refl 42578
law 42636
subst 42635 42576 42539 42618 42637
subst 42579 42580 42544 42633 42638
spec 24573 42539 24574
subst 42541 42578 42544 42639 42640
subst 42541 42544 42536 42575 42641
* 20711 42531
= 40979 24571
= 4478 36601
spec 15 364 4778
spec 42645 112 42646
refl 42643
law 42648
subst 42644 42531 42539 42647 42649
* 1 1535
= 1536 42651
refl 42532
law 42653
subst 42652 1204 20711 20742 42654
subst 42538 42643 42540 42650 42655
subst 42538 42540 42536 42642 42656
subst 42537 42532 42536 42657 42654
+ 112 25370
+ 40998 42659
= 40995 1
+ 112 42543
+ 364 42662
= 41002 1
spec 42555 42543 42561
subst 42664 42547 42536 42570 42665
+ 40997 42659
+ 364 42667
= 41009 4478
= 41008 1
+ 112 42539
+ 112 42671
+ 364 42672
= 41016 1
+ 364 42671
+ 112 42675
= 41022 128
= 41021 1
spec 42555 42539 42561
subst 42678 42586 42543 42591 42679
refl 42676
law 42681
subst 42677 42675 42543 42680 42682
spec 42555 42671 42561
subst 42674 42676 42662 42683 42684
+ 364 42659
+ 364 42686
= 41035 4478
= 41034 1
+ 364 25370
+ 112 42690
= 41041 128
= 41040 1
+ 112 42531
= 41046 128
refl 42694
law 42696
subst 42695 42531 42539 42647 42697
spec 42555 112 42561
subst 42693 42694 42671 42698 42699
refl 42691
law 42701
subst 42692 42690 42671 42700 42702
spec 42555 25370 42561
subst 42689 42691 42672 42703 42704
refl 42687
law 42706
subst 42688 42686 42672 42705 42707
+ 40845 1
+ 512 4478
= 42709 42710
+ 23923 1
= 42712 42556
all 42713
spec 23 364 4778
spec 42714 364 42715
spec 42711 42659 42716
subst 42670 42687 42673 42708 42717
subst 42670 42673 42662 42685 42718
refl 42668
law 42720
subst 42669 42667 42662 42719 42721
+ 40846 1
+ 512 42709
= 42723 42724
spec 42714 40997 42715
spec 42725 42659 42726
subst 42661 42668 42663 42722 42727
subst 42661 42663 42536 42666 42728
+ 40998 2704
= 41084 42723
= 1234 1
* 20711 112
= 41088 1
+ 20340 26621
= 41092 1
+ 112 26621
= 41096 128
= 41091 1
= 41100 1
= 41103 128
refl 26627
law 42742
subst 42741 20340 112 20348 42743
= 41100 20352
refl 26624
law 42746
subst 42745 20340 112 20348 42747
subst 42740 26627 25370 42744 42748
spec 24557 112 24558
subst 42739 26624 25370 42749 42750
refl 42737
law 42752
subst 42738 26621 25370 42751 42753
+ 1 41091
= 41092 42755
refl 42735
law 42757
subst 42756 20340 112 20348 42758
subst 42736 42737 42659 42754 42759
spec 24573 112 24574
subst 42734 42735 42659 42760 42761
* 1 127
= 1234 42763
refl 2704
law 42765
subst 42764 1204 20711 20742 42766
subst 42732 42733 42659 42762 42767
refl 42730
law 42769
subst 42731 2704 42659 42768 42770
+ 1 1234
= 40842 42772
= 1375 1
= 41140 1
= 41144 1
= 41148 4478
= 41143 1
= 41152 1
= 41155 4478
refl 41104
law 42781
subst 42780 40931 364 42603 42782
= 41152 42607
refl 41101
law 42785
subst 42784 40931 364 42603 42786
subst 42779 41104 40997 42783 42787
spec 24557 364 24558
subst 42778 41101 40997 42788 42789
refl 41097
law 42791
subst 42777 41093 40997 42790 42792
+ 1 41143
= 41144 42794
refl 41094
law 42796
subst 42795 40931 364 42603 42797
subst 42776 41097 40998 42793 42798
spec 24573 364 24574
subst 42775 41094 40998 42799 42800
* 1 512
= 1375 42802
refl 9292
law 42804
subst 42803 1204 20711 20742 42805
subst 42774 41089 40998 42801 42806
refl 42530
law 42808
subst 42773 9292 40998 42807 42809
subst 42533 42730 42660 42771 42810
subst 42533 42660 42536 42729 42811
subst 42533 42536 42532 42658 42812
+ 1235 1
= 42814 9292
imp 42815 89
all 42816
imp 42817 89
s 40843
* 42819 690
s 42820
= 7 42821
imp 42822 89
all 42823
imp 42824 89
* 1 42821
+ 42826 5
= 739 42827
imp 42828 89
all 42829
imp 42830 89
imp 42831 89
imp 42825 42832
imp 42833 89
imp 40700 42834
imp 41195 42835
spec 1482 2704 4778
spec 42836 17 42837
+ 7186 1
= 42839 9292
imp 42840 89
all 42841
imp 42842 89
= 42814 7186
imp 42844 89
all 42845
imp 42846 89
= 41222 5
imp 42848 89
all 42849
imp 42850 89
= 41191 5
imp 42852 89
all 42853
imp 42854 89
imp 42851 42855
imp 41230 42856
= 41196 17
imp 42858 89
all 42859
imp 42860 89
imp 108 41243
imp 42861 42862
all 42863
spec 125 9088 4778
spec 42864 7113 42865
spec 42857 1234 42866
+ 9088 792
= 42868 7113
spec 42845 792 4778
= 41261 1
+ 51 42659
+ 51 42872
+ 51 42873
= 1 7186
= 7186 1
* 20711 20180
= 41271 1
+ 20180 29230
= 41276 1
+ 112 29230
+ 51 42881
= 41282 216
= 41281 1
+ 112 29229
+ 51 42885
= 41288 216
spec 20216 25370 20222
refl 42886
law 42889
subst 42887 42885 42872 42888 42890
spec 20216 29229 20222
subst 42884 42886 42873 42891 42892
refl 42882
law 42894
subst 42883 42881 42873 42893 42895
spec 20233 29230 20234
subst 42880 42882 42874 42896 42897
+ 20331 29296
= 41304 1
+ 20180 29296
= 41309 20232
= 41303 1
= 41313 1
= 41317 216
spec 20216 112 20222
refl 29248
law 42907
subst 42905 29247 29229 42906 42908
spec 20233 20180 20234
subst 42904 29248 29230 42909 42910
= 41327 1
= 41330 20232
refl 29307
law 42914
subst 42913 20331 20180 20369 42915
= 41327 20373
refl 29304
law 42918
subst 42917 20331 20180 20369 42919
subst 42912 29307 29299 42916 42920
spec 24557 20180 24558
subst 42903 29304 29299 42921 42922
subst 42903 29299 29230 42911 42923
refl 42901
law 42925
subst 42902 29296 29230 42924 42926
+ 1 41303
= 41304 42928
refl 42899
law 42930
subst 42929 20331 20180 20369 42931
subst 42900 42901 42879 42927 42932
spec 24573 20180 24574
subst 42878 42899 42879 42933 42934
subst 42878 42879 42874 42898 42935
* 20711 222
= 41372 24571
refl 42937
law 42939
subst 42938 222 20180 20469 42940
* 1 561
= 7186 42942
refl 7113
law 42944
subst 42943 1204 20711 20742 42945
subst 42876 42937 42877 42941 42946
subst 42876 42877 42874 42936 42947
subst 42875 7113 42874 42948 42945
+ 42872 19230
= 41386 1
+ 42659 19230
+ 51 42952
= 41391 216
= 41390 1
+ 112 29357
= 41397 128
= 41396 1
= 41402 1
spec 20216 20180 20222
subst 42959 29248 29230 42909 42960
= 41407 128
refl 29362
law 42963
subst 42962 20490 20181 20494 42964
+ 40993 1
+ 127 128
= 42966 42967
spec 27557 112 27558
spec 42968 19230 42969
subst 42958 29362 29243 42965 42970
subst 42958 29243 29230 42961 42971
refl 42956
law 42973
subst 42957 29357 29230 42972 42974
+ 40994 1
+ 127 42966
= 42976 42977
spec 27557 25370 27558
spec 42978 19230 42979
subst 42955 42956 42881 42975 42980
subst 42955 42881 42873 42893 42981
refl 42953
law 42983
subst 42954 42952 42873 42982 42984
+ 41266 1
+ 51 42976
= 42986 42987
spec 12594 42659 12595
spec 42988 19230 42989
subst 42951 42953 42874 42985 42990
+ 42872 792
= 41439 42986
refl 42992
law 42994
subst 42993 792 19230 19252 42995
= 41261 26601
= 1235 1
+ 42659 51
= 41447 1
+ 25370 51
+ 112 43001
= 41451 128
= 41450 1
+ 112 20420
= 41456 128
refl 43005
law 43007
subst 43006 20420 20180 20427 43008
spec 42968 51 42969
subst 43004 43005 29247 43009 43010
subst 43004 29247 29229 42906 43011
refl 43002
law 43013
subst 43003 43001 29229 43012 43014
spec 42978 51 42979
subst 43000 43002 42885 43015 43016
subst 43000 42885 42872 42888 43017
s 42659
= 1 41447
+ 42659 0
s 43021
= 41474 193
add0 42659
law 43024
refl 43022
law 43026
subst 43023 43021 42659 43025 43027
addS 42659 0
law 43029
subst 43000 43022 43019 43028 43030
refl 42999
law 43032
subst 43020 42999 43019 43031 43033
= 1235 193
refl 9088
law 43036
subst 43035 2704 42659 42768 43037
subst 42998 43019 42999 43034 43038
subst 42998 42999 42872 43018 43039
refl 42868
law 43041
subst 42997 9088 42872 43040 43042
subst 42871 42992 42950 42996 43043
subst 42871 42950 42874 42991 43044
subst 42871 42874 7113 42949 43045
mp 42869 42870 43046
intro 43047
mp 42847 42867 43048
= 41222 1750
imp 43050 89
all 43051
imp 43052 89
imp 18960 43053
imp 41507 43054
spec 41521 222 41535
spec 43055 127 43056
mp 41507 43057 41538
mp 1233 43058 4778
mp 42843 43049 43059
mp 42818 42838 43060
mp 1498 43061 4778
subst 42529 42530 42532 42813 43062
mp 1552 4778 43063
= 665 42516
imp 43065 89
all 43066
imp 43067 89
+ 42521 112
= 739 43069
imp 43070 89
all 43071
imp 43072 89
imp 43073 89
imp 43068 43074
imp 43075 89
+ 9292 9104
+ 42532 51
= 41677 1
+ 51 42536
= 1 1553
= 1553 1
+ 42536 51
= 41683 1
+ 51 42535
+ 112 43085
spec 20216 42535 20222
+ 42535 51
+ 112 43088
= 41693 128
= 41692 1
+ 51 42534
+ 112 43092
spec 20216 42534 20222
+ 42534 51
+ 112 43095
= 41702 128
= 41701 1
+ 112 41387
spec 20216 40998 20222
+ 112 41448
= 41711 128
= 41710 1
+ 512 216
+ 51 4478
= 43104 43105
spec 42559 51 42560
spec 43106 40997 43107
= 41720 4478
= 41719 1
spec 43106 364 43107
= 41727 4478
spec 42645 51 42646
refl 41457
law 43114
subst 43112 12609 12551 43113 43115
spec 42711 51 42716
subst 43110 41457 41318 43116 43117
subst 43110 41318 41277 43111 43118
refl 41453
law 43120
subst 43109 41452 41277 43119 43121
spec 42725 51 42726
subst 43103 41453 41289 43122 43123
subst 43103 41289 41387 43108 43124
refl 43101
law 43126
subst 43102 41448 41387 43125 43127
+ 40847 1
+ 127 42723
= 43129 43130
spec 27557 40998 27558
spec 43131 51 43132
subst 43098 43101 43099 43128 43133
subst 43098 43099 43092 43100 43134
refl 43096
law 43136
subst 43097 43095 43092 43135 43137
+ 40848 1
+ 127 43129
= 43139 43140
spec 27557 42534 27558
spec 43141 51 43142
subst 43091 43096 43093 43138 43143
subst 43091 43093 43085 43094 43144
refl 43089
law 43146
subst 43090 43088 43085 43145 43147
+ 40849 1
+ 127 43139
= 43149 43150
spec 27557 42535 27558
spec 43151 51 43152
subst 43084 43089 43086 43148 43153
subst 43084 43086 43080 43087 43154
= 1553 24903
refl 43078
law 43157
subst 43156 42532 42536 42657 43158
subst 43082 43083 43080 43155 43159
subst 43081 43078 43080 43160 43158
+ 40998 42872
= 41778 1
+ 51 42662
+ 364 43164
= 41782 1
+ 51 42663
= 41786 216
refl 43167
law 43169
subst 43168 42663 42536 42666 43170
spec 43106 42662 43107
subst 43166 43167 43080 43171 43172
+ 40997 42872
+ 364 43174
= 41795 4478
= 41794 1
+ 51 42672
+ 364 43178
= 41801 1
+ 51 42673
= 41805 216
refl 43181
law 43183
subst 43182 42673 42662 42685 43184
spec 43106 42672 43107
subst 43180 43181 43164 43185 43186
+ 364 42872
+ 364 43188
= 41814 4478
= 41813 1
+ 51 42686
= 41819 216
refl 43192
law 43194
subst 43193 42686 42672 42705 43195
spec 43106 42659 43107
subst 43191 43192 43178 43196 43197
refl 43189
law 43199
subst 43190 43188 43178 43198 43200
spec 42711 42872 42716
subst 43177 43189 43179 43201 43202
subst 43177 43179 43164 43187 43203
refl 43175
law 43205
subst 43176 43174 43164 43204 43206
spec 42725 42872 42726
subst 43163 43175 43165 43207 43208
subst 43163 43165 43080 43173 43209
+ 40998 9104
= 41839 42723
= 1251 1
= 1251 24903
refl 9104
law 43215
subst 43214 2704 42659 42768 43216
subst 43213 42999 42872 43018 43217
refl 43211
law 43219
subst 43212 9104 42872 43218 43220
+ 1 1251
= 41677 43222
refl 43077
law 43224
subst 43223 9292 40998 42807 43225
subst 43079 43211 43162 43221 43226
subst 43079 43162 43080 43210 43227
subst 43079 43080 43078 43161 43228
+ 1252 1
= 43230 9292
imp 43231 89
all 43232
imp 43233 89
s 41678
* 43235 690
s 43236
= 7 43237
imp 43238 89
all 43239
imp 43240 89
* 1 43237
+ 43242 5
= 739 43243
imp 43244 89
all 43245
imp 43246 89
imp 43247 89
imp 43241 43248
imp 43249 89
imp 41566 43250
imp 41863 43251
spec 1482 9104 4778
spec 43252 5 43253
= 43230 7186
imp 43255 89
all 43256
imp 43257 89
= 41859 5
imp 43259 89
all 43260
imp 43261 89
imp 42851 43262
imp 41893 43263
= 41864 17
imp 43265 89
all 43266
imp 43267 89
imp 108 41901
imp 43268 43269
all 43270
spec 125 9105 4778
spec 43271 7113 43272
spec 43264 1234 43273
+ 9105 51
= 43275 7113
spec 43256 51 4778
= 41919 1
+ 42873 51
= 41924 1
+ 42872 51
+ 51 43281
= 41929 216
= 41928 1
+ 51 42999
= 41934 216
refl 43285
law 43287
subst 43286 42999 42872 43018 43288
spec 42988 51 42989
subst 43284 43285 42873 43289 43290
refl 43282
law 43292
subst 43283 43281 42873 43291 43293
+ 41267 1
+ 51 42986
= 43295 43296
spec 12594 42872 12595
spec 43297 51 43298
subst 43280 43282 42874 43294 43299
= 41919 24903
= 1252 1
s 42872
= 1 41928
+ 42872 0
s 43305
= 41956 193
add0 42872
law 43308
refl 43306
law 43310
subst 43307 43305 42872 43309 43311
addS 42872 0
law 43313
subst 43284 43306 43303 43312 43314
refl 43281
law 43316
subst 43304 43281 43303 43315 43317
= 1252 193
refl 9105
law 43320
subst 43319 9104 42872 43218 43321
subst 43302 43303 43281 43318 43322
subst 43302 43281 42873 43291 43323
refl 43275
law 43325
subst 43301 9105 42873 43324 43326
subst 43278 43279 42874 43300 43327
subst 43278 42874 7113 42949 43328
mp 43276 43277 43329
intro 43330
mp 43258 43274 43331
mp 42843 43332 43059
mp 43234 43254 43333
mp 1513 43334 4778
subst 43076 43077 43078 43229 43335
mp 1569 4778 43336
= 169 42516
imp 43338 89
all 43339
imp 43340 89
+ 42521 17
= 739 43342
imp 43343 89
all 43344
imp 43345 89
imp 43346 89
imp 43341 43347
imp 43348 89
+ 9292 9121
+ 42532 792
= 42108 1
+ 51 43080
= 1 1570
= 1570 1
+ 42536 19230
= 42114 1
+ 51 43085
+ 112 43358
= 42118 1
+ 51 43086
= 42123 216
refl 43361
law 43363
subst 43362 43086 43080 43087 43364
spec 20216 43085 20222
subst 43360 43361 43353 43365 43366
+ 42535 19230
+ 112 43368
= 42133 128
= 42132 1
+ 51 43092
+ 112 43372
= 42139 1
+ 51 43093
= 42144 216
refl 43375
law 43377
subst 43376 43093 43085 43094 43378
spec 20216 43092 20222
subst 43374 43375 43358 43379 43380
+ 42534 19230
+ 112 43382
= 42154 128
= 42153 1
+ 112 41925
= 42160 1
+ 51 43099
= 42165 216
refl 43388
law 43390
subst 43389 43099 43092 43100 43391
spec 20216 41387 20222
subst 43387 43388 43372 43392 43393
+ 112 41392
= 42175 128
= 42174 1
= 42181 1
= 42186 216
refl 41290
law 43400
subst 43399 41289 41387 43108 43401
spec 43106 41277 43107
subst 43398 41290 41925 43402 43403
= 42196 4478
= 42195 1
= 42201 1
= 42204 216
refl 41319
law 43409
subst 43408 41318 41277 43111 43410
spec 43106 12551 43107
subst 43407 41319 41278 43411 43412
= 42213 4478
= 22106 1
= 22050 216
refl 21445
law 43417
subst 43416 12609 12551 43113 43418
spec 43106 51 43107
subst 43415 21445 21430 43419 43420
refl 41408
law 43422
subst 43414 21494 21430 43421 43423
spec 42711 19230 42716
subst 43406 41408 41403 43424 43425
subst 43406 41403 41278 43413 43426
refl 41399
law 43428
subst 43405 41398 41278 43427 43429
spec 42725 19230 42726
subst 43397 41399 41283 43430 43431
subst 43397 41283 41925 43404 43432
refl 43395
law 43434
subst 43396 41392 41925 43433 43435
spec 43131 19230 43132
subst 43385 43395 43386 43436 43437
subst 43385 43386 43372 43394 43438
refl 43383
law 43440
subst 43384 43382 43372 43439 43441
spec 43141 19230 43142
subst 43371 43383 43373 43442 43443
subst 43371 43373 43358 43381 43444
refl 43369
law 43446
subst 43370 43368 43358 43445 43447
spec 43151 19230 43152
subst 43357 43369 43359 43448 43449
subst 43357 43359 43353 43367 43450
+ 42536 792
= 42246 43149
refl 43452
law 43454
subst 43453 792 19230 19252 43455
= 1570 26601
refl 43351
law 43458
subst 43457 42532 42536 42657 43459
subst 43355 43452 43356 43456 43460
subst 43355 43356 43353 43451 43461
subst 43354 43351 43353 43462 43459
+ 40998 42873
= 42259 1
+ 51 43164
+ 364 43466
= 42263 1
+ 51 43165
= 42267 216
refl 43469
law 43471
subst 43470 43165 43080 43173 43472
spec 43106 43164 43107
subst 43468 43469 43353 43473 43474
+ 40997 42873
+ 364 43476
= 42276 4478
= 42275 1
+ 51 43178
+ 364 43480
= 42282 1
+ 51 43179
= 42286 216
refl 43483
law 43485
subst 43484 43179 43164 43187 43486
spec 43106 43178 43107
subst 43482 43483 43466 43487 43488
+ 364 42873
+ 364 43490
= 42295 4478
= 42294 1
+ 51 43188
= 42300 216
refl 43494
law 43496
subst 43495 43188 43178 43198 43497
spec 43106 42872 43107
subst 43493 43494 43480 43498 43499
refl 43491
law 43501
subst 43492 43490 43480 43500 43502
spec 42711 42873 42716
subst 43479 43491 43481 43503 43504
subst 43479 43481 43466 43489 43505
refl 43477
law 43507
subst 43478 43476 43466 43506 43508
spec 42725 42873 42726
subst 43465 43477 43467 43509 43510
subst 43465 43467 43353 43475 43511
+ 40998 9121
= 42320 42723
= 1268 1
+ 42659 792
= 42324 42976
refl 43516
law 43518
subst 43517 792 19230 19252 43519
= 1268 26601
refl 9121
law 43522
subst 43521 2704 42659 42768 43523
subst 43515 43516 42952 43520 43524
subst 43515 42952 42873 42982 43525
refl 43513
law 43527
subst 43514 9121 42873 43526 43528
+ 1 1268
= 42108 43530
refl 43350
law 43532
subst 43531 9292 40998 42807 43533
subst 43352 43513 43464 43529 43534
subst 43352 43464 43353 43512 43535
subst 43352 43353 43351 43463 43536
+ 1269 1
= 43538 9292
imp 43539 89
all 43540
imp 43541 89
s 42109
* 43543 690
s 43544
= 7 43545
imp 43546 89
all 43547
imp 43548 89
* 1 43545
+ 43550 5
= 739 43551
imp 43552 89
all 43553
imp 43554 89
imp 43555 89
imp 43549 43556
imp 43557 89
imp 33411 43558
imp 42351 43559
spec 1482 9121 4778
spec 43560 1 43561
= 43538 7186
imp 43563 89
all 43564
imp 43565 89
= 42347 5
imp 43567 89
all 43568
imp 43569 89
imp 42851 43570
imp 42381 43571
= 42352 17
imp 43573 89
all 43574
imp 43575 89
imp 108 42389
imp 43576 43577
all 43578
spec 125 9122 4778
spec 43579 7113 43580
spec 43572 1234 43581
+ 9122 0
= 43583 7113
spec 43564 0 4778
= 42407 1
+ 42874 0
add0 42874
law 43588
= 42407 31289
= 1269 1
s 42873
= 1 41924
+ 42873 0
s 43594
= 42420 193
add0 42873
law 43597
refl 43595
law 43599
subst 43596 43594 42873 43598 43600
addS 42873 0
law 43602
subst 43280 43595 43592 43601 43603
refl 43279
law 43605
subst 43593 43279 43592 43604 43606
= 1269 193
refl 9122
law 43609
subst 43608 9121 42873 43526 43610
subst 43591 43592 43279 43607 43611
subst 43591 43279 42874 43300 43612
refl 43583
law 43614
subst 43590 9122 42874 43613 43615
subst 43586 43587 42874 43589 43616
subst 43586 42874 7113 42949 43617
mp 43584 43585 43618
intro 43619
mp 43566 43582 43620
mp 42843 43621 43059
mp 43542 43562 43622
mp 1528 43623 4778
subst 43349 43350 43351 43537 43624
mp 1586 43337 43625
intro 43626
mp 1589 43064 43627
intro 43628
intro 43629
mp 1528 4778 4778
intro 43631
intro 43632
mp 1530 4778 43633
intro 43634
dne 43635
mp 1528 43630 43636
intro 43637
mp 1513 4778 4778
intro 43639
intro 43640
mp 1530 4778 43641
intro 43642
dne 43643
mp 1513 43638 43644
intro 43645
mp 1531 4778 4778
intro 43647
intro 43648
mp 1533 4778 43649
intro 43650
dne 43651
mp 1531 43646 43652
intro 43653
mp 1498 4778 4778
intro 43655
intro 43656
mp 1533 4778 43657
intro 43658
dne 43659
mp 1498 43654 43660
intro 43661
mp 1534 43662 4778
intro 43663
intro 43664
intro 43665
gen 43666
gen 43667
gen 43668
gen 43669
gen 43670
gen 43671
gen 43672
gen 43673
gen 43674
gen 43675
mp 1605 42514 43676
intro 43677
imp 1373 89
imp 1391 43679
imp 43680 89
imp 43681 89
all 43682
imp 43683 89
imp 43684 89
all 43685
* 1620 5
s 43687
= 665 43688
imp 43689 89
all 43690
imp 43691 89
* 1 43688
+ 43693 112
= 17 43694
imp 43695 89
all 43696
imp 43697 89
imp 43698 89
imp 43692 43699
imp 43700 89
imp 35055 7404
all 43702
all 43703
imp 43704 89
imp 43701 43705
imp 43706 89
imp 43707 89
all 43708
imp 43709 89
imp 43710 89
all 43711
imp 43712 89
imp 10027 89
imp 679 43714
imp 43715 89
imp 43716 89
all 43717
imp 43718 89
imp 43719 89
all 43720
imp 43721 89
all 43722
= 2085 692
imp 43724 89
all 43725
imp 43726 89
imp 43727 89
imp 689 43728
imp 43729 89
imp 43730 264
imp 683 43731
all 43732
all 43733
imp 43734 89
imp 679 43735
imp 43736 89
imp 43737 89
all 43738
imp 43739 89
imp 43740 89
all 43741
imp 43742 89
all 43743
all 43744
spec 715 364 4778
spec 43745 127 43746
spec 43723 2704 43747
spec 43713 17 43748
= 1619 43688
imp 43750 89
all 43751
imp 43752 89
+ 43693 512
= 17 43754
imp 43755 89
all 43756
imp 43757 89
imp 43758 89
imp 43753 43759
imp 43760 89
* 1637 5
s 43762
= 1374 43763
imp 43764 89
all 43765
imp 43766 89
* 1 43763
+ 43768 364
= 17 43769
imp 43770 89
all 43771
imp 43772 89
imp 43773 89
imp 43767 43774
imp 43775 89
* 1654 5
s 43777
= 562 43778
imp 43779 89
all 43780
imp 43781 89
* 1 43778
+ 43783 127
= 17 43784
imp 43785 89
all 43786
imp 43787 89
imp 43788 89
imp 43782 43789
imp 43790 89
imp 43791 89
imp 43776 43792
imp 43793 89
imp 43794 89
imp 43761 43795
imp 43796 89
imp 43797 89
imp 43704 43798
imp 43799 89
imp 43800 89
all 43801
imp 43802 89
imp 43803 89
all 43804
imp 43805 89
imp 32283 10024
all 43807
all 43808
= 2078 11864
imp 43810 89
all 43811
imp 43812 89
+ 11869 519
= 17 43814
imp 43815 89
all 43816
imp 43817 89
imp 43818 89
imp 43813 43819
imp 43820 89
= 1619 11881
imp 43822 89
all 43823
imp 43824 89
+ 11886 512
= 17 43826
imp 43827 89
all 43828
imp 43829 89
imp 43830 89
imp 43825 43831
imp 43832 89
= 1374 11898
imp 43834 89
all 43835
imp 43836 89
+ 11903 364
= 17 43838
imp 43839 89
all 43840
imp 43841 89
imp 43842 89
imp 43837 43843
imp 43844 89
imp 43845 89
imp 43833 43846
imp 43847 89
imp 43848 89
imp 43821 43849
imp 43850 89
imp 43851 89
imp 43809 43852
imp 43853 89
imp 43854 89
all 43855
imp 43856 89
imp 43857 89
all 43858
imp 43859 89
= 169 12147
imp 43861 89
all 43862
imp 43863 89
imp 43864 10343
all 43865
all 43866
imp 43867 89
imp 43833 43868
imp 43869 89
imp 43870 89
all 43871
imp 43872 89
imp 43873 89
all 43874
* 12033 5
s 43876
= 665 43877
imp 43878 89
all 43879
imp 43880 89
* 1 43877
+ 43882 112
= 17 43883
imp 43884 89
all 43885
imp 43886 89
imp 43887 89
imp 43881 43888
imp 43889 89
= 169 12263
imp 43891 89
all 43892
imp 43893 89
imp 43894 7109
all 43895
all 43896
imp 43897 89
imp 43890 43898
imp 43899 89
imp 43900 89
all 43901
imp 43902 89
imp 43903 89
all 43904
imp 43905 89
imp 6306 264
imp 683 43907
all 43908
all 43909
imp 43910 89
imp 679 43911
imp 43912 89
imp 43913 89
all 43914
imp 43915 89
imp 43916 89
all 43917
imp 43918 89
all 43919
all 43920
spec 715 5 4778
spec 43921 1 43922
spec 713 9309 43923
spec 43906 112 43924
imp 32291 10042
all 43926
all 43927
* 12016 5
s 43929
= 4099 43930
imp 43931 89
all 43932
imp 43933 89
* 1 43930
+ 43935 690
= 17 43936
imp 43937 89
all 43938
imp 43939 89
imp 43940 89
imp 43934 43941
imp 43942 89
= 2078 43877
imp 43944 89
all 43945
imp 43946 89
+ 43882 519
= 17 43948
imp 43949 89
all 43950
imp 43951 89
imp 43952 89
imp 43947 43953
imp 43954 89
* 12050 5
s 43956
= 1619 43957
imp 43958 89
all 43959
imp 43960 89
* 1 43957
+ 43962 512
= 17 43963
imp 43964 89
all 43965
imp 43966 89
imp 43967 89
imp 43961 43968
imp 43969 89
imp 43970 89
imp 43955 43971
imp 43972 89
imp 43973 89
imp 43943 43974
imp 43975 89
imp 43976 89
imp 43928 43977
imp 43978 89
imp 43979 89
all 43980
imp 43981 89
imp 43982 89
all 43983
imp 43984 89
imp 32405 10068
all 43986
all 43987
* 12131 5
s 43989
= 4484 43990
imp 43991 89
all 43992
imp 43993 89
* 1 43990
+ 43995 739
= 17 43996
imp 43997 89
all 43998
imp 43999 89
imp 44000 89
imp 43994 44001
imp 44002 89
* 12148 5
s 44004
= 4099 44005
imp 44006 89
all 44007
imp 44008 89
* 1 44005
+ 44010 690
= 17 44011
imp 44012 89
all 44013
imp 44014 89
imp 44015 89
imp 44009 44016
imp 44017 89
* 12165 5
s 44019
= 2078 44020
imp 44021 89
all 44022
imp 44023 89
* 1 44020
+ 44025 519
= 17 44026
imp 44027 89
all 44028
imp 44029 89
imp 44030 89
imp 44024 44031
imp 44032 89
imp 44033 89
imp 44018 44034
imp 44035 89
imp 44036 89
imp 44003 44037
imp 44038 89
imp 44039 89
imp 43988 44040
imp 44041 89
imp 44042 89
all 44043
imp 44044 89
imp 44045 89
all 44046
imp 44047 89
= 169 34290
imp 44049 89
all 44050
imp 44051 89
imp 44052 10343
all 44053
all 44054
imp 44055 89
imp 44033 44056
imp 44057 89
imp 44058 89
all 44059
imp 44060 89
imp 44061 89
all 44062
* 12281 5
s 44064
= 665 44065
imp 44066 89
all 44067
imp 44068 89
* 1 44065
+ 44070 112
= 17 44071
imp 44072 89
all 44073
imp 44074 89
imp 44075 89
imp 44069 44076
imp 44077 89
= 169 34400
imp 44079 89
all 44080
imp 44081 89
imp 44082 7109
all 44083
all 44084
imp 44085 89
imp 44078 44086
imp 44087 89
imp 44088 89
all 44089
imp 44090 89
imp 44091 89
all 44092
imp 44093 89
spec 713 1653 43923
spec 44094 127 44095
imp 13750 264
imp 32520 44097
all 44098
all 44099
* 12247 5
s 44101
= 4528 44102
imp 44103 89
all 44104
imp 44105 89
* 1 44102
+ 44107 1154
= 17 44108
imp 44109 89
all 44110
imp 44111 89
imp 44112 89
imp 44106 44113
imp 44114 89
* 12264 5
s 44116
= 4484 44117
imp 44118 89
all 44119
imp 44120 89
* 1 44117
+ 44122 739
= 17 44123
imp 44124 89
all 44125
imp 44126 89
imp 44127 89
imp 44121 44128
imp 44129 89
= 4099 44065
imp 44131 89
all 44132
imp 44133 89
+ 44070 690
= 17 44135
imp 44136 89
all 44137
imp 44138 89
imp 44139 89
imp 44134 44140
imp 44141 89
imp 44142 89
imp 44130 44143
imp 44144 89
imp 44145 89
imp 44115 44146
imp 44147 89
imp 44148 89
imp 44100 44149
imp 44150 89
imp 44151 89
all 44152
imp 44153 89
imp 44154 89
all 44155
imp 44156 89
imp 14183 264
imp 32606 44158
all 44159
all 44160
* 34257 5
s 44162
= 10139 44163
imp 44164 89
all 44165
imp 44166 89
* 1 44163
+ 44168 1216
= 17 44169
imp 44170 89
all 44171
imp 44172 89
imp 44173 89
imp 44167 44174
imp 44175 89
* 34274 5
s 44177
= 4528 44178
imp 44179 89
all 44180
imp 44181 89
* 1 44178
+ 44183 1154
= 17 44184
imp 44185 89
all 44186
imp 44187 89
imp 44188 89
imp 44182 44189
imp 44190 89
* 34291 5
s 44192
= 4484 44193
imp 44194 89
all 44195
imp 44196 89
* 1 44193
+ 44198 739
= 17 44199
imp 44200 89
all 44201
imp 44202 89
imp 44203 89
imp 44197 44204
imp 44205 89
imp 44206 89
imp 44191 44207
imp 44208 89
imp 44209 89
imp 44176 44210
imp 44211 89
imp 44212 89
imp 44161 44213
imp 44214 89
imp 44215 89
all 44216
imp 44217 89
imp 44218 89
all 44219
imp 44220 89
= 364 257
imp 44222 89
all 44223
imp 44224 89
imp 44225 89
imp 246 44226
imp 44227 89
imp 13750 44228
imp 32520 44229
all 44230
all 44231
= 112 44108
imp 44233 89
all 44234
imp 44235 89
imp 44236 89
imp 44106 44237
imp 44238 89
= 112 44123
imp 44240 89
all 44241
imp 44242 89
imp 44243 89
imp 44121 44244
imp 44245 89
= 112 44135
imp 44247 89
all 44248
imp 44249 89
imp 44250 89
imp 44134 44251
imp 44252 89
imp 44253 89
imp 44246 44254
imp 44255 89
imp 44256 89
imp 44239 44257
imp 44258 89
imp 44259 89
imp 44232 44260
imp 44261 89
imp 44262 89
all 44263
imp 44264 89
spec 44219 5 4778
spec 44263 1 4778
= 665 34400
imp 44268 89
all 44269
imp 44270 89
* 222 512
s 44272
= 7 44273
imp 44274 89
all 44275
imp 44276 89
* 1 44273
+ 44278 5
= 519 44279
imp 44280 89
all 44281
imp 44282 89
imp 44283 89
imp 44277 44284
imp 44285 89
imp 44286 624
imp 44271 44287
= 169 34507
imp 44289 89
all 44290
imp 44291 89
imp 44292 11248
all 44293
spec 44294 5 4778
spec 44288 1 44295
+ 32401 1
= 44297 34290
imp 44298 89
all 44299
imp 44300 89
= 665 32516
imp 44302 89
all 44303
imp 44304 89
+ 32516 1
= 44306 5
imp 44307 89
all 44308
imp 44309 89
imp 44310 16701
imp 44305 44311
all 18952
spec 125 6 4778
spec 44313 12246 44314
spec 44312 12280 44315
mp 32405 44316 4778
= 12280 12280
spec 44299 792 4778
refl 12280
law 44320
mp 44318 44319 44321
intro 44322
mp 44301 44317 44323
mp 44052 44296 44324
= 169 34273
imp 44326 89
all 44327
imp 44328 89
= 665 34383
imp 44330 89
all 44331
imp 44332 89
* 222 690
s 44334
= 7 44335
imp 44336 89
all 44337
imp 44338 89
* 1 44335
+ 44340 5
= 739 44341
imp 44342 89
all 44343
imp 44344 89
imp 44345 89
imp 44339 44346
imp 44347 89
imp 44348 44286
imp 44333 44349
= 169 34490
imp 44351 89
all 44352
imp 44353 89
imp 44354 3127
all 44355
spec 44356 5 4778
spec 44350 1 44357
= 44297 34273
imp 44359 89
all 44360
imp 44361 89
spec 44312 12263 44315
mp 32405 44363 4778
= 12263 12263
spec 44360 51 4778
refl 12263
law 44367
mp 44365 44366 44368
intro 44369
mp 44362 44364 44370
mp 44329 44358 44371
* 222 2402
s 44373
= 7 44374
imp 44375 89
all 44376
imp 44377 89
* 1 44374
+ 44379 5
= 2880 44380
imp 44381 89
all 44382
imp 44383 89
imp 44384 89
imp 44378 44385
imp 44386 89
imp 44387 44348
imp 44305 44388
imp 14183 1163
imp 32606 44390
all 44391
spec 44392 5 4778
spec 44389 1 44393
mp 32405 44394 4778
mp 9573 44395 4778
mp 699 44372 44396
mp 2748 44325 44397
intro 44398
intro 44399
gen 44400
gen 44401
mp 43988 4778 44402
= 4484 12188
imp 44404 89
all 44405
imp 44406 89
+ 12193 739
= 127 44408
imp 44409 89
all 44410
imp 44411 89
imp 44412 89
imp 44407 44413
imp 44414 89
+ 12131 1
= 44416 12164
imp 44417 89
all 44418
imp 44419 89
+ 12247 1
= 44421 12280
imp 44422 89
all 44423
imp 44424 89
= 7 12304
imp 44426 89
all 44427
imp 44428 89
+ 12309 5
= 364 44430
imp 44431 89
all 44432
imp 44433 89
imp 44434 89
imp 44429 44435
imp 44436 89
* 12247 17
s 44438
= 7 44439
imp 44440 89
all 44441
imp 44442 89
* 1 44439
+ 44444 5
= 112 44445
imp 44446 89
all 44447
imp 44448 89
imp 44449 89
imp 44443 44450
imp 44451 89
imp 44437 44452
imp 44425 44453
spec 44054 12015 4778
spec 44454 690 44455
+ 12016 51
= 44457 12049
spec 44418 51 4778
+ 12131 51
= 44460 1
+ 739 739
+ 739 44462
+ 51 44463
+ 51 44464
= 1 12164
= 12164 1
+ 44463 19230
+ 1154 1154
+ 1154 44469
+ 44470 19230
= 44471 1
+ 51 44462
+ 51 44473
+ 739 44474
+ 51 44469
+ 51 44476
+ 1154 44477
= 44478 1
+ 739 44473
+ 51 44480
+ 1154 44476
+ 51 44482
= 44483 216
+ 1154 216
+ 51 19746
= 44485 44486
+ 1216 8
+ 5 19787
= 44488 44489
all 44490
spec 34 739 4778
spec 44491 51 44492
spec 44487 44462 44493
refl 44481
law 44495
subst 44484 44480 44464 44494 44496
spec 44487 44473 44493
subst 44479 44481 44465 44497 44498
+ 44462 19230
+ 739 44500
+ 44469 19230
+ 1154 44502
= 44503 19746
= 44502 1
+ 739 22665
+ 51 1154
+ 51 44507
+ 1154 44508
= 44509 1
+ 739 22664
+ 51 44511
+ 1154 44507
+ 51 44513
= 44514 216
spec 44487 739 44493
refl 44512
law 44517
subst 44515 44511 44473 44516 44518
spec 44487 22664 44493
subst 44510 44512 44474 44519 44520
+ 739 22738
+ 1154 19230
+ 1154 44523
= 44524 19746
= 44523 1
+ 1154 51
+ 51 44527
= 44528 216
+ 1 1154
= 19746 44530
spec 15 739 4778
spec 44531 51 44532
refl 22681
law 44534
subst 44529 22680 22664 44533 44535
spec 44487 51 44493
subst 44526 22681 22665 44536 44537
refl 44522
law 44539
subst 44525 22738 22665 44538 44540
+ 44469 1
+ 1154 19746
= 44542 44543
+ 1216 5
+ 44545 1
= 44546 44488
all 44547
spec 23 739 4778
spec 44548 739 44549
spec 44544 19230 44550
subst 44505 44522 44506 44541 44551
subst 44505 44506 44474 44521 44552
refl 44501
law 44554
subst 44504 44500 44474 44553 44555
+ 44470 1
+ 1154 44542
= 44557 44558
spec 44548 44462 44549
spec 44559 19230 44560
subst 44472 44501 44475 44556 44561
subst 44472 44475 44465 44499 44562
+ 44463 792
+ 44470 792
= 44565 44557
refl 44564
law 44567
subst 44566 792 19230 19252 44568
= 12164 26601
= 12130 1
* 20711 739
* 20711 1154
= 44573 1
* 51 739
* 19230 739
+ 44575 44576
* 51 1154
* 19230 1154
+ 44578 44579
= 44580 1
+ 739 44576
+ 1154 44579
= 44583 19746
= 44579 1
+ 44575 44575
+ 44578 44578
= 44587 1
+ 739 44575
+ 1154 44578
= 44590 19746
spec 56 739 4778
refl 44589
law 44593
subst 44591 44575 739 44592 44594
+ 1 44578
= 44587 44596
refl 44586
law 44598
subst 44597 44575 739 44592 44599
subst 44588 44589 44462 44595 44600
spec 24557 739 24558
subst 44585 44586 44462 44601 44602
refl 44582
law 44604
subst 44584 44576 44462 44603 44605
+ 1 44579
= 44580 44607
refl 44577
law 44609
subst 44608 44575 739 44592 44610
subst 44581 44582 44463 44606 44611
spec 24573 739 24574
subst 44574 44577 44463 44612 44613
* 1 1154
= 12130 44615
refl 12015
law 44617
subst 44616 1204 20711 20742 44618
subst 44571 44572 44463 44614 44619
refl 12049
law 44621
subst 44570 12015 44463 44620 44622
subst 44467 44564 44468 44569 44623
subst 44467 44468 44465 44563 44624
subst 44466 12049 44465 44625 44622
+ 44464 51
+ 51 44470
+ 44628 51
= 44629 1
+ 44463 51
+ 51 44631
+ 44470 51
+ 51 44633
= 44634 216
= 44633 1
+ 44462 51
+ 739 44637
+ 44469 51
+ 1154 44639
= 44640 19746
= 44639 1
+ 739 22680
+ 1154 44527
= 44644 19746
refl 44643
law 44646
subst 44645 22680 22664 44533 44647
spec 44544 51 44550
subst 44642 44643 44511 44648 44649
subst 44642 44511 44473 44516 44650
refl 44638
law 44652
subst 44641 44637 44473 44651 44653
spec 44559 51 44560
subst 44636 44638 44480 44654 44655
subst 44636 44480 44464 44494 44656
refl 44632
law 44658
subst 44635 44631 44464 44657 44659
+ 44628 1
+ 51 44557
= 44661 44662
spec 12594 44463 12595
spec 44663 51 44664
subst 44630 44632 44465 44660 44665
= 44460 24903
= 12131 1
s 44463
= 1 44633
+ 44463 0
s 44671
+ 44470 0
s 44673
= 44674 193
add0 44463
law 44676
refl 44672
law 44678
subst 44675 44671 44463 44677 44679
addS 44463 0
law 44681
subst 44636 44672 44669 44680 44682
refl 44631
law 44684
subst 44670 44631 44669 44683 44685
= 12131 193
refl 12016
law 44688
subst 44687 12015 44463 44620 44689
subst 44668 44669 44631 44686 44690
subst 44668 44631 44464 44657 44691
refl 44457
law 44693
subst 44667 12016 44464 44692 44694
subst 44461 44627 44465 44666 44695
subst 44461 44465 12049 44626 44696
mp 44458 44459 44697
intro 44698
mp 44420 44456 44699
= 4484 12133
imp 44701 89
all 44702
imp 44703 89
+ 12138 739
= 512 44705
imp 44706 89
all 44707
imp 44708 89
imp 44709 89
imp 44704 44710
imp 44711 89
= 44416 12147
imp 44713 89
all 44714
imp 44715 89
= 44421 12263
imp 44717 89
all 44718
imp 44719 89
= 7 12249
imp 44721 89
all 44722
imp 44723 89
+ 12254 5
= 519 44725
imp 44726 89
all 44727
imp 44728 89
imp 44729 89
imp 44724 44730
imp 44731 89
imp 44732 44437
imp 44720 44733
imp 44329 11248
all 44735
spec 44736 12015 4778
spec 44734 690 44737
= 12016 12032
= 44421 5
imp 44740 89
all 44741
imp 44742 89
imp 44668 44743
spec 110 12016 4778
spec 44744 12032 44745
= 1 12147
= 12147 1
= 12147 24903
refl 12032
law 44750
subst 44749 12015 44463 44620 44751
subst 44748 44631 44464 44657 44752
subst 44747 12032 44464 44753 44751
subst 44668 44464 12032 44754 44692
mp 44739 44746 44755
mp 44716 44738 44756
mp 44712 44757 4778
mp 44415 44700 44758
mp 44003 4778 44759
= 4099 12203
imp 44761 89
all 44762
imp 44763 89
+ 12208 690
= 127 44765
imp 44766 89
all 44767
imp 44768 89
imp 44769 89
imp 44764 44770
imp 44771 89
+ 12148 1
= 44773 12164
imp 44774 89
all 44775
imp 44776 89
+ 12264 1
= 44778 12280
imp 44779 89
all 44780
imp 44781 89
= 7 12319
imp 44783 89
all 44784
imp 44785 89
+ 12324 5
= 364 44787
imp 44788 89
all 44789
imp 44790 89
imp 44791 89
imp 44786 44792
imp 44793 89
* 12264 17
s 44795
= 7 44796
imp 44797 89
all 44798
imp 44799 89
* 1 44796
+ 44801 5
= 112 44802
imp 44803 89
all 44804
imp 44805 89
imp 44806 89
imp 44800 44807
imp 44808 89
imp 44794 44809
imp 44782 44810
spec 44054 12032 4778
spec 44811 519 44812
= 12033 12049
= 12148 1
= 44778 5
imp 44816 89
all 44817
imp 44818 89
imp 44815 44819
spec 110 12033 4778
spec 44820 12049 44821
s 44464
= 1 44629
+ 44464 0
s 44825
+ 44628 0
s 44827
= 44828 193
add0 44464
law 44830
refl 44826
law 44832
subst 44829 44825 44464 44831 44833
addS 44464 0
law 44835
subst 44630 44826 44823 44834 44836
refl 44627
law 44838
subst 44824 44627 44823 44837 44839
= 12148 193
refl 12033
law 44842
subst 44841 12032 44464 44753 44843
subst 44815 44823 44627 44840 44844
subst 44815 44627 44465 44666 44845
subst 44815 44465 12049 44626 44846
mp 44814 44822 44847
mp 44777 44813 44848
mp 44772 44849 4778
mp 44018 4778 44850
mp 44033 44851 4778
intro 44852
mp 44036 44760 44853
intro 44854
mp 44039 44403 44855
intro 44856
mp 44042 44267 44857
intro 44858
mp 44265 44266 44859
intro 44860
intro 44861
mp 44055 4778 4778
intro 44863
intro 44864
mp 44057 4778 44865
intro 44866
dne 44867
mp 44055 44862 44868
intro 44869
mp 44033 4778 4778
intro 44871
intro 44872
mp 44057 4778 44873
intro 44874
dne 44875
mp 44033 44870 44876
intro 44877
mp 44058 44878 4778
mp 44221 4778 44879
intro 44880
gen 44881
mp 44060 4778 44882
intro 44883
dne 44884
mp 44157 4778 44885
intro 44886
gen 44887
mp 44063 44096 44888
intro 44889
dne 44890
intro 44891
mp 43867 4778 4778
intro 44893
intro 44894
mp 43869 4778 44895
intro 44896
dne 44897
mp 43867 44892 44898
intro 44899
mp 43833 4778 4778
intro 44901
intro 44902
mp 43869 4778 44903
intro 44904
dne 44905
mp 43833 44900 44906
intro 44907
mp 43870 44908 4778
mp 44048 4778 44909
intro 44910
gen 44911
mp 43872 4778 44912
intro 44913
dne 44914
mp 43985 4778 44915
intro 44916
gen 44917
mp 43875 43925 44918
intro 44919
dne 44920
intro 44921
mp 1373 4778 4778
intro 44923
intro 44924
mp 43680 4778 44925
intro 44926
dne 44927
mp 1373 44922 44928
intro 44929
mp 1391 4778 4778
intro 44931
intro 44932
mp 43680 4778 44933
intro 44934
dne 44935
mp 1391 44930 44936
intro 44937
mp 43681 44938 4778
mp 43860 4778 44939
intro 44940
gen 44941
mp 43683 4778 44942
intro 44943
dne 44944
mp 43806 4778 44945
intro 44946
gen 44947
mp 43686 43749 44948
intro 44949
dne 44950
gen 44951
gen 44952
gen 44953
gen 44954
gen 44955
gen 44956
mp 1446 43678 44957
intro 44958
= 7 37870
imp 44960 89
all 44961
imp 44962 89
+ 37875 5
= 690 44964
imp 44965 89
all 44966
imp 44967 89
imp 44968 89
imp 44963 44969
imp 44970 89
= 7 37699
imp 44972 89
all 44973
imp 44974 89
+ 37704 5
= 1154 44976
imp 44977 89
all 44978
imp 44979 89
imp 44980 89
imp 44975 44981
imp 44982 89
imp 44971 44983
imp 41195 44984
imp 37204 44985
imp 748 1225
imp 1209 44987
imp 37313 44988
all 44989
imp 511 32284
all 44991
all 44992
imp 1163 1462
imp 756 44994
imp 44993 44995
all 44996
all 44997
= 2085 521
imp 44999 89
all 45000
imp 45001 89
imp 45002 89
imp 518 45003
imp 45004 89
imp 13750 45005
imp 511 45006
all 45007
all 45008
= 1216 643
imp 45010 89
all 45011
imp 45012 89
imp 45013 89
imp 641 45014
imp 45015 89
imp 45016 8591
imp 756 45017
imp 45009 45018
all 45019
all 45020
all 45021
imp 14183 528
imp 511 45023
all 45024
all 45025
imp 763 9573
imp 756 45027
imp 45026 45028
all 45029
all 45030
all 45031
all 45032
= 8210 741
imp 45034 89
all 45035
imp 45036 89
imp 45037 89
imp 738 45038
imp 45039 89
imp 45040 528
imp 511 45041
all 45042
all 45043
= 2880 521
imp 45045 89
all 45046
imp 45047 89
imp 45048 89
imp 518 45049
imp 45050 89
imp 763 45051
imp 756 45052
imp 45044 45053
all 45054
all 45055
all 45056
all 45057
all 45058
spec 772 690 4778
spec 45059 519 45060
spec 45033 512 45061
spec 45022 364 45062
spec 44998 1234 45063
spec 44990 2704 45064
spec 44986 17 45065
mp 1229 45066 4778
mp 42818 45067 43060
mp 1305 45068 4778
mp 1250 4778 45069
= 7 37885
imp 45071 89
all 45072
imp 45073 89
+ 37890 5
= 690 45075
imp 45076 89
all 45077
imp 45078 89
imp 45079 89
imp 45074 45080
imp 45081 89
= 7 37714
imp 45083 89
all 45084
imp 45085 89
+ 37719 5
= 1154 45087
imp 45088 89
all 45089
imp 45090 89
imp 45091 89
imp 45086 45092
imp 45093 89
imp 45082 45094
imp 41863 45095
imp 37204 45096
spec 44990 9104 45064
spec 45097 5 45098
mp 1229 45099 4778
mp 43234 45100 43333
mp 1320 45101 4778
mp 1267 4778 45102
imp 37913 37742
imp 42351 45104
imp 37204 45105
spec 44990 9121 45064
spec 45106 1 45107
mp 1229 45108 4778
mp 43542 45109 43622
mp 1335 45110 4778
mp 1284 45103 45111
intro 45112
mp 1287 45070 45113
intro 45114
intro 45115
mp 1335 4778 4778
intro 45117
intro 45118
mp 1337 4778 45119
intro 45120
dne 45121
mp 1335 45116 45122
intro 45123
mp 1320 4778 4778
intro 45125
intro 45126
mp 1337 4778 45127
intro 45128
dne 45129
mp 1320 45124 45130
intro 45131
mp 1338 4778 4778
intro 45133
intro 45134
mp 1340 4778 45135
intro 45136
dne 45137
mp 1338 45132 45138
intro 45139
mp 1305 4778 4778
intro 45141
intro 45142
mp 1340 4778 45143
intro 45144
dne 45145
mp 1305 45140 45146
intro 45147
mp 1341 45148 4778
intro 45149
intro 45150
intro 45151
gen 45152
gen 45153
gen 45154
gen 45155
gen 45156
gen 45157
gen 45158
gen 45159
gen 45160
mp 1365 44959 45161
intro 45162
imp 44983 44971
imp 41195 45164
spec 1228 2704 4778
spec 45165 17 45166
mp 42818 45167 43060
mp 1250 45168 4778
mp 1305 4778 45169
imp 45094 45082
imp 41863 45171
spec 1228 9104 4778
spec 45172 5 45173
mp 43234 45174 43333
mp 1267 45175 4778
mp 1320 4778 45176
imp 37742 37913
imp 42351 45178
spec 1228 9121 4778
spec 45179 1 45180
mp 43542 45181 43622
mp 1284 45182 4778
mp 1335 45177 45183
intro 45184
mp 1338 45170 45185
intro 45186
intro 45187
mp 1284 4778 4778
intro 45189
intro 45190
mp 1286 4778 45191
intro 45192
dne 45193
mp 1284 45188 45194
intro 45195
mp 1267 4778 4778
intro 45197
intro 45198
mp 1286 4778 45199
intro 45200
dne 45201
mp 1267 45196 45202
intro 45203
mp 1287 4778 4778
intro 45205
intro 45206
mp 1289 4778 45207
intro 45208
dne 45209
mp 1287 45204 45210
intro 45211
mp 1250 4778 4778
intro 45213
intro 45214
mp 1289 4778 45215
intro 45216
dne 45217
mp 1250 45212 45218
intro 45219
mp 1290 45220 4778
intro 45221
intro 45222
intro 45223
gen 45224
gen 45225
gen 45226
gen 45227
gen 45228
gen 45229
gen 45230
gen 45231
gen 45232
mp 1353 45163 45233
intro 45234
= 169 563
imp 45236 89
all 45237
imp 45238 89
imp 45239 1185
all 45240
all 45241
imp 45242 89
imp 1167 45243
imp 45244 89
imp 45245 89
all 45246
imp 45247 89
imp 45248 89
all 45249
imp 45250 89
imp 1197 45251
all 45252
imp 511 7257
all 45254
all 45255
* 31369 112
s 45257
= 7 45258
imp 45259 89
all 45260
imp 45261 89
* 1 45258
+ 45263 5
= 127 45264
imp 45265 89
all 45266
imp 45267 89
imp 45268 89
imp 45262 45269
imp 45270 89
imp 528 45271
imp 812 45272
all 45273
all 45274
imp 45275 89
imp 45256 45276
imp 45277 89
imp 45278 89
all 45279
imp 45280 89
imp 45281 89
all 45282
imp 45283 89
ind 1197
= 690 257
imp 45286 89
all 45287
imp 45288 89
imp 45289 89
imp 246 45290
imp 45291 89
imp 699 45292
imp 17690 45293
all 45294
all 45295
* 721 112
s 45297
= 7 45298
imp 45299 89
all 45300
imp 45301 89
* 1 45298
+ 45303 5
= 690 45304
imp 45305 89
all 45306
imp 45307 89
imp 45308 89
imp 45302 45309
imp 45310 89
imp 2748 45311
imp 812 45312
all 45313
all 45314
imp 45315 89
imp 45296 45316
imp 45317 89
imp 45318 89
all 45319
imp 45320 89
spec 45282 127 4778
imp 528 528
imp 756 45323
all 45324
all 45325
* 4065 512
s 45327
= 7 45328
imp 45329 89
all 45330
imp 45331 89
* 1 45328
+ 45333 5
= 519 45334
imp 45335 89
all 45336
imp 45337 89
imp 45338 89
imp 45332 45339
imp 45340 89
imp 763 45341
imp 812 45342
all 45343
all 45344
imp 45345 89
imp 45326 45346
imp 45347 89
spec 45319 112 4778
intro 4778
intro 45350
gen 45351
gen 45352
mp 45326 4778 45353
= 169 17
imp 45355 89
all 45356
imp 45357 89
spec 181 5 4778
= 2 17
imp 45360 89
all 45361
imp 45362 89
imp 97 16701
imp 29699 45364
spec 44313 0 44314
spec 45365 5 45366
mp 812 45367 4778
spec 97 5 4778
mp 45363 45368 45369
mp 45358 45359 45370
intro 45371
dne 45372
intro 45373
intro 45374
gen 45375
gen 45376
mp 45345 45354 45377
intro 45378
mp 45348 45349 45379
intro 45380
mp 45321 45322 45381
intro 45382
mp 45284 45285 45383
imp 919 7404
all 45385
all 45386
* 12743 112
s 45388
= 7 45389
imp 45390 89
all 45391
imp 45392 89
* 1 45389
+ 45394 5
= 127 45395
imp 45396 89
all 45397
imp 45398 89
imp 45399 89
imp 45393 45400
imp 45401 89
imp 748 45402
imp 868 45403
all 45404
all 45405
imp 45406 89
imp 45387 45407
imp 45408 89
imp 45409 89
all 45410
imp 45411 89
imp 45412 89
all 45413
imp 45414 89
= 169 690
imp 45416 89
all 45417
imp 45418 89
imp 45419 10024
all 45420
all 45421
* 12758 112
s 45423
= 7 45424
imp 45425 89
all 45426
imp 45427 89
* 1 45424
+ 45429 5
= 127 45430
imp 45431 89
all 45432
imp 45433 89
imp 45434 89
imp 45428 45435
imp 45436 89
imp 1163 45437
imp 1095 45438
all 45439
all 45440
imp 45441 89
imp 45422 45442
imp 45443 89
imp 45444 89
all 45445
imp 45446 89
imp 45447 89
all 45448
imp 45449 89
* 561 512
s 45451
= 7 45452
imp 45453 89
all 45454
imp 45455 89
* 1 45452
+ 45457 5
= 519 45458
imp 45459 89
all 45460
imp 45461 89
imp 45462 89
imp 45456 45463
imp 45464 89
imp 45465 89
all 45466
imp 699 89
all 45468
imp 45469 89
= 739 257
imp 45471 89
all 45472
imp 45473 89
imp 45474 89
imp 246 45475
imp 45476 89
imp 45477 89
all 45478
imp 45479 89
all 45480
spec 274 364 4778
spec 45481 127 45482
spec 45470 17 45483
= 169 739
imp 45485 89
all 45486
imp 45487 89
imp 45488 10042
all 45489
all 45490
= 169 3314
imp 45492 89
all 45493
imp 45494 89
+ 739 17
s 45496
* 45497 112
s 45498
= 7 45499
imp 45500 89
all 45501
imp 45502 89
* 1 45499
+ 45504 5
= 127 45505
imp 45506 89
all 45507
imp 45508 89
imp 45509 89
imp 45503 45510
imp 45511 89
imp 1225 45512
imp 45495 45513
all 45514
all 45515
imp 45516 89
imp 45491 45517
imp 45518 89
imp 45519 89
all 45520
imp 45521 89
imp 45522 89
all 45523
imp 45524 89
+ 519 512
s 45526
* 45527 5
s 45528
= 665 45529
imp 45530 89
all 45531
imp 45532 89
* 1 45529
+ 45534 112
= 17 45535
imp 45536 89
all 45537
imp 45538 89
imp 45539 89
imp 45533 45540
imp 45541 89
= 169 23976
imp 45543 89
all 45544
imp 45545 89
imp 45546 7109
all 45547
all 45548
imp 45549 89
imp 45542 45550
imp 45551 89
imp 45552 89
all 45553
imp 45554 89
imp 45555 89
all 45556
* 24001 5
s 45558
= 665 45559
imp 45560 89
all 45561
imp 45562 89
* 1 45559
+ 45564 112
= 17 45565
imp 45566 89
all 45567
imp 45568 89
imp 45569 89
imp 45563 45570
imp 45571 89
= 169 23987
imp 45573 89
all 45574
imp 45575 89
imp 45576 700
all 45577
all 45578
imp 45579 89
imp 45572 45580
imp 45581 89
imp 45582 89
all 45583
imp 45584 89
imp 45585 89
all 45586
imp 45587 89
imp 683 7257
all 45589
all 45590
imp 45591 89
imp 679 45592
imp 45593 89
imp 45594 89
all 45595
imp 45596 89
imp 45597 89
all 45598
imp 45599 89
all 45600
imp 10052 264
imp 683 45602
all 45603
all 45604
imp 45605 89
imp 679 45606
imp 45607 89
imp 45608 89
all 45609
imp 45610 89
imp 45611 89
all 45612
imp 45613 89
all 45614
all 45615
spec 715 17 4778
spec 45616 5 45617
spec 45601 27595 45618
spec 45588 1 45619
= 169 1154
imp 45621 89
all 45622
imp 45623 89
imp 45624 10068
all 45625
all 45626
= 169 4483
imp 45628 89
all 45629
imp 45630 89
* 23921 112
s 45632
= 7 45633
imp 45634 89
all 45635
imp 45636 89
* 1 45633
+ 45638 5
= 127 45639
imp 45640 89
all 45641
imp 45642 89
imp 45643 89
imp 45637 45644
imp 45645 89
imp 1462 45646
imp 45631 45647
all 45648
all 45649
imp 45650 89
imp 45627 45651
imp 45652 89
imp 45653 89
all 45654
imp 45655 89
imp 45656 89
all 45657
imp 45658 89
= 169 1216
imp 45660 89
all 45661
imp 45662 89
imp 45663 44097
all 45664
all 45665
= 169 4527
imp 45667 89
all 45668
imp 45669 89
* 23936 112
s 45671
= 7 45672
imp 45673 89
all 45674
imp 45675 89
* 1 45672
+ 45677 5
= 127 45678
imp 45679 89
all 45680
imp 45681 89
imp 45682 89
imp 45676 45683
imp 45684 89
imp 8591 45685
imp 45670 45686
all 45687
all 45688
imp 45689 89
imp 45666 45690
imp 45691 89
imp 45692 89
all 45693
imp 45694 89
imp 45695 89
all 45696
imp 45697 89
imp 9573 44228
imp 45624 45699
all 45700
all 45701
= 364 45639
imp 45703 89
all 45704
imp 45705 89
imp 45706 89
imp 45637 45707
imp 45708 89
imp 1462 45709
imp 45631 45710
all 45711
all 45712
imp 45713 89
imp 45702 45714
imp 45715 89
imp 45716 89
all 45717
imp 45718 89
spec 45696 5 4778
spec 45717 1 4778
= 665 23987
imp 45722 89
all 45723
imp 45724 89
* 222 519
s 45726
= 7 45727
imp 45728 89
all 45729
imp 45730 89
* 1 45727
+ 45732 5
= 690 45733
imp 45734 89
all 45735
imp 45736 89
imp 45737 89
imp 45731 45738
imp 45739 89
imp 45740 624
imp 45725 45741
+ 1216 1154
= 169 45743
imp 45744 89
all 45745
imp 45746 89
imp 45747 7843
all 45748
spec 45749 5 4778
spec 45742 1 45750
= 12577 23976
imp 45752 89
all 45753
imp 45754 89
= 665 1154
imp 45756 89
all 45757
imp 45758 89
imp 19750 16701
imp 45759 45760
spec 44313 690 44314
spec 45761 24000 45762
mp 45488 45763 4778
= 24000 24000
spec 45753 519 4778
mp 45765 45766 24025
intro 45767
mp 45755 45764 45768
mp 45546 45751 45769
* 222 2085
s 45771
= 7 45772
imp 45773 89
all 45774
imp 45775 89
* 1 45772
+ 45777 5
= 2402 45778
imp 45779 89
all 45780
imp 45781 89
imp 45782 89
imp 45776 45783
imp 45784 89
imp 45785 45740
imp 45759 45786
imp 45663 14158
all 45788
spec 45789 5 4778
spec 45787 1 45790
mp 45488 45791 4778
mp 8591 45792 4778
mp 528 45770 45793
intro 45794
intro 45795
gen 45796
gen 45797
mp 45491 4778 45798
= 5 519
imp 45800 89
* 45497 512
s 45802
= 7 45803
imp 45804 89
all 45805
imp 45806 89
* 1 45803
+ 45808 5
= 519 45809
imp 45810 89
all 45811
imp 45812 89
imp 45813 89
imp 45807 45814
imp 45815 89
+ 45497 1
= 45817 23976
imp 45818 89
all 45819
imp 45820 89
+ 1154 112
s 45822
+ 45823 1
= 45824 23987
imp 45825 89
all 45826
imp 45827 89
* 45823 519
s 45829
= 7 45830
imp 45831 89
all 45832
imp 45833 89
* 1 45830
+ 45835 5
= 690 45836
imp 45837 89
all 45838
imp 45839 89
imp 45840 89
imp 45834 45841
imp 45842 89
* 45823 127
s 45844
= 7 45845
imp 45846 89
all 45847
imp 45848 89
* 1 45845
+ 45850 5
= 364 45851
imp 45852 89
all 45853
imp 45854 89
imp 45855 89
imp 45849 45856
imp 45857 89
imp 45843 45858
imp 45828 45859
spec 45749 41065 4778
spec 45860 1 45861
= 45824 5
imp 45863 89
all 45864
imp 45865 89
+ 739 1154
= 7 45867
imp 45868 89
all 45869
imp 45870 89
+ 5 690
= 1 45496
spec 22684 5 22685
refl 41065
law 45875
subst 45873 41065 45872 45874 45876
= 12577 739
imp 45878 89
all 45879
imp 45880 89
= 665 739
imp 45882 89
all 45883
imp 45884 89
+ 112 1154
s 45886
+ 45887 1
+ 739 5
= 45888 45889
imp 45890 89
all 45891
imp 45892 89
imp 19750 45893
imp 45885 45894
+ 1154 5
= 722 45896
imp 45897 89
all 45898
imp 45899 89
imp 108 45900
imp 35996 45901
all 45902
= 1374 112
imp 45904 89
all 45905
imp 45906 89
= 31374 135
imp 45908 89
all 45909
imp 45910 89
imp 108 45911
imp 45907 45912
all 45913
all 45914
spec 731 5 4778
spec 45915 519 45916
spec 45903 690 45917
spec 45895 690 45918
mp 45419 45919 4778
spec 92 690 4778
mp 45881 45920 45921
subst 45871 45872 41065 45877 45922
subst 45866 24019 24000 24026 45923
mp 45821 45862 45924
imp 40527 45843
imp 45885 45926
* 23936 690
s 45928
= 7 45929
imp 45930 89
all 45931
imp 45932 89
* 1 45929
+ 45934 5
= 739 45935
imp 45936 89
all 45937
imp 45938 89
imp 45939 89
imp 45933 45940
imp 45941 89
imp 8591 45942
imp 45624 45943
all 45944
spec 45945 5 4778
spec 45927 1 45946
mp 45419 45947 4778
mp 1225 45948 4778
mp 45816 45925 45949
intro 45950
= 25 690
imp 45952 89
all 45953
imp 45954 89
imp 34151 16701
imp 121 45956
spec 210 5 4778
spec 45957 519 45958
spec 40435 519 40436
mp 45495 45960 4778
mp 45955 45959 45961
mp 45801 45962 4778
mp 45419 45951 45963
mp 45512 4778 45964
intro 45965
s 45896
* 45967 127
s 45968
= 169 45969
imp 45970 89
all 45971
imp 45972 89
* 1 45969
+ 45974 17
= 364 45975
imp 45976 89
all 45977
imp 45978 89
imp 45979 89
imp 45973 45980
imp 45981 89
subst 18703 5 519 4778 18705
* 23988 127
s 45984
= 7 45985
imp 45986 89
all 45987
imp 45988 89
* 1 45985
+ 45990 5
= 364 45991
imp 45992 89
all 45993
imp 45994 89
imp 45995 89
imp 45989 45996
imp 45997 89
* 3314 1154
s 45999
= 7 46000
imp 46001 89
all 46002
imp 46003 89
* 1 46000
+ 46005 5
= 1216 46006
imp 46007 89
all 46008
imp 46009 89
imp 46010 89
imp 46004 46011
imp 46012 89
= 1374 46000
imp 46014 89
all 46015
imp 46016 89
+ 46005 364
= 1216 46018
imp 46019 89
all 46020
imp 46021 89
imp 46022 89
imp 46017 46023
imp 46024 89
* 4483 1216
s 46026
= 1619 46027
imp 46028 89
all 46029
imp 46030 89
* 1 46027
+ 46032 512
= 1453 46033
imp 46034 89
all 46035
imp 46036 89
imp 46037 89
imp 46031 46038
imp 46039 89
= 7 46027
imp 46041 89
all 46042
imp 46043 89
+ 46032 5
= 1453 46045
imp 46046 89
all 46047
imp 46048 89
imp 46049 89
imp 46044 46050
imp 46051 89
imp 46052 36602
imp 46040 46053
* 4527 1453
s 46055
= 169 46056
imp 46057 89
all 46058
imp 46059 89
* 1 46056
+ 46061 17
= 2085 46062
imp 46063 89
all 46064
imp 46065 89
imp 46066 89
imp 46060 46067
imp 46068 89
= 7 46056
imp 46070 89
all 46071
imp 46072 89
+ 46061 5
= 2085 46074
imp 46075 89
all 46076
imp 46077 89
imp 46078 89
imp 46073 46079
imp 46080 89
imp 46081 104
imp 46069 46082
all 46083
= 169 45772
imp 46085 89
all 46086
imp 46087 89
+ 45777 17
= 2402 46089
imp 46090 89
all 46091
imp 46092 89
imp 46093 89
imp 46088 46094
imp 46095 89
imp 45785 104
imp 46096 46097
all 46098
all 46099
= 2880 462
imp 46101 89
all 46102
imp 46103 89
imp 46104 89
imp 460 46105
imp 46106 89
= 2880 617
imp 46108 89
all 46109
imp 46110 89
imp 46111 89
imp 616 46112
imp 46113 89
imp 46114 104
imp 46107 46115
all 46116
all 46117
all 46118
spec 630 1154 4778
spec 46119 739 46120
spec 46100 519 46121
spec 46084 127 46122
spec 46054 1 46123
mp 46025 46124 4778
* 6 1216
s 46126
= 169 46127
imp 46128 89
all 46129
imp 46130 89
* 1 46127
+ 46132 17
= 1453 46133
imp 46134 89
all 46135
imp 46136 89
imp 46137 89
imp 46131 46138
imp 46139 89
subst 46140 5 519 4778 4778
mp 46013 46125 46141
subst 45998 127 1 46142 4778
subst 45982 519 5 45983 46143
mp 45512 4778 46144
intro 46145
mp 45801 45966 46146
intro 46147
dne 46148
intro 46149
intro 46150
gen 46151
gen 46152
mp 45516 45799 46153
intro 46154
mp 45519 45721 46155
intro 46156
mp 45719 45720 46157
intro 46158
intro 46159
mp 45549 4778 4778
intro 46161
intro 46162
mp 45551 4778 46163
intro 46164
dne 46165
mp 45549 46160 46166
intro 46167
mp 45542 4778 4778
intro 46169
intro 46170
mp 45551 4778 46171
intro 46172
dne 46173
mp 45542 46168 46174
intro 46175
mp 45552 46176 4778
mp 45698 4778 46177
intro 46178
gen 46179
mp 45554 4778 46180
intro 46181
dne 46182
mp 45659 4778 46183
intro 46184
gen 46185
mp 45557 45620 46186
intro 46187
dne 46188
mp 45525 4778 46189
intro 46190
gen 46191
mp 45467 45484 46192
intro 46193
dne 46194
intro 46195
mp 1188 4778 4778
intro 46197
intro 46198
mp 1190 4778 46199
intro 46200
dne 46201
mp 1188 46196 46202
intro 46203
mp 1167 4778 4778
intro 46205
intro 46206
mp 1190 4778 46207
intro 46208
dne 46209
mp 1167 46204 46210
intro 46211
mp 1191 46212 4778
mp 45450 4778 46213
intro 46214
gen 46215
mp 1193 4778 46216
intro 46217
dne 46218
mp 45415 4778 46219
intro 46220
gen 46221
mp 1196 4778 46222
intro 46223
dne 46224
intro 46225
gen 46226
mp 45253 45384 46227
gen 46228
gen 46229
gen 46230
gen 46231
gen 46232
mp 1203 45235 46233
intro 46234
* 561 17
+ 46236 1
= 46237 148
imp 46238 89
all 46239
imp 46240 89
= 1136 46236
imp 46242 89
all 46243
imp 46244 89
* 364 112
s 46246
+ 46247 1
* 563 112
= 46248 46249
imp 46250 89
all 46251
imp 46252 89
+ 46249 1
= 46254 5
imp 46255 89
all 46256
imp 46257 89
= 46248 5
imp 46259 89
all 46260
imp 46261 89
imp 46258 46262
imp 46253 46263
* 512 127
s 46265
+ 46266 1
= 46267 17
imp 46268 89
all 46269
imp 46270 89
= 46267 5
imp 46272 89
all 46273
imp 46274 89
imp 108 46275
imp 46271 46276
all 46277
s 148
spec 125 46279 4778
spec 46278 24324 46280
spec 46264 70 46281
+ 146 51
+ 46283 1
= 46284 46236
imp 46285 89
all 46286
imp 46287 89
= 1136 46283
imp 46289 89
all 46290
imp 46291 89
+ 46246 51
= 46248 46293
imp 46294 89
all 46295
imp 46296 89
+ 46293 1
= 46298 5
imp 46299 89
all 46300
imp 46301 89
imp 46302 46262
imp 46297 46303
+ 148 51
spec 46278 46305 46280
spec 46304 24324 46306
= 46279 46305
= 1135 1
imp 46309 46262
spec 110 46279 4778
spec 46310 46305 46311
+ 51 1127
= 1 46283
= 46283 1
+ 1127 51
* 17 127
+ 46317 1
+ 1 46317
= 46318 46319
spec 15 1127 4778
spec 46320 51 46321
= 46283 24903
= 20300 42763
spec 66 112 4778
spec 46324 5 46325
refl 46305
law 46327
subst 46323 148 1127 46326 46328
subst 46315 46316 46313 46322 46329
subst 46314 46305 46313 46330 46328
s 1127
+ 46317 51
= 1 46333
= 46333 1
+ 1127 0
s 46336
+ 46317 0
s 46338
= 46339 193
add0 1127
law 46341
refl 46337
law 46343
subst 46340 46336 1127 46342 46344
addS 1127 0
law 46346
subst 46335 46337 46332 46345 46347
refl 46316
law 46349
subst 46334 46316 46332 46348 46350
= 1135 193
refl 46279
law 46353
subst 46352 148 1127 46326 46354
subst 46309 46332 46316 46351 46355
subst 46309 46316 46313 46322 46356
subst 46309 46313 46305 46331 46357
mp 46308 46312 46358
mp 46292 46307 46359
+ 146 17
+ 46361 1
= 46362 46236
imp 46363 89
all 46364
imp 46365 89
= 46284 46361
imp 46367 89
all 46368
imp 46369 89
+ 46246 112
= 46298 46371
imp 46372 89
all 46373
imp 46374 89
+ 46371 1
= 46376 5
imp 46377 89
all 46378
imp 46379 89
imp 46380 46302
imp 46375 46381
+ 46265 51
+ 46383 1
= 46384 17
imp 46385 89
all 46386
imp 46387 89
= 46384 5
imp 46389 89
all 46390
imp 46391 89
imp 108 46392
imp 46388 46393
all 46394
+ 148 5
spec 125 46305 4778
spec 46395 46396 46397
spec 46382 24324 46398
= 147 146
imp 46400 89
all 46401
imp 46402 89
+ 46246 1
= 46404 46246
imp 46405 89
all 46406
imp 46407 89
+ 46246 5
= 46298 46409
imp 46410 89
all 46411
imp 46412 89
imp 283 46413
imp 46408 46414
+ 46265 1
= 46416 46265
imp 46417 89
all 46418
imp 46419 89
+ 46265 17
+ 46421 1
+ 46265 5
= 46422 46423
imp 46424 89
all 46425
imp 46426 89
imp 108 46427
imp 46420 46428
all 46429
* 519 364
+ 46431 1
= 46432 112
imp 46433 89
all 46434
imp 46435 89
+ 46431 17
+ 46437 1
= 46438 135
imp 46439 89
all 46440
imp 46441 89
imp 108 46442
imp 46436 46443
all 46444
all 46445
spec 144 148 4778
spec 46446 148 46447
spec 46430 51 46448
spec 46415 5 46449
spec 92 148 4778
mp 46403 46450 46451
mp 279 46452 4778
mp 46370 46399 46453
= 46396 24324
= 46361 1
imp 46456 46380
spec 110 46396 4778
spec 46457 24324 46458
+ 5 1127
= 1 46236
= 46236 1
* 20180 5
* 12548 17
= 46464 1
+ 794 148
+ 26040 146
= 46467 1
+ 5 148
+ 17 146
= 46470 25
refl 46469
law 46472
subst 46471 148 1127 46326 46473
+ 1 146
= 46467 46475
refl 46466
law 46477
subst 46476 794 5 28689 46478
subst 46468 46469 46460 46474 46479
spec 20387 5 20393
subst 46465 46466 46460 46480 46481
= 46236 28701
refl 24324
law 46484
subst 46483 222 20180 20469 46485
subst 46462 46463 46460 46482 46486
subst 46461 24324 46460 46487 46485
+ 1127 5
spec 46320 5 46321
= 46361 42
refl 46396
law 46492
subst 46491 148 1127 46326 46493
subst 46456 46489 46460 46490 46494
subst 46456 46460 24324 46488 46495
mp 46455 46459 46496
mp 46366 46454 46497
mp 46288 46360 46498
mp 46245 46282 46499
= 46254 25485
imp 46501 89
all 46502
imp 46503 89
imp 121 46504
imp 18876 46505
* 864 17
+ 46507 1
= 46508 20304
imp 46509 89
all 46510
imp 46511 89
imp 108 46512
imp 22303 46513
all 46514
* 1091 17
+ 46516 1
= 46517 148
imp 46518 89
all 46519
imp 46520 89
imp 108 46521
imp 19419 46522
all 46523
all 46524
spec 157 222 4778
spec 46525 17 46526
spec 46515 5 46527
spec 46506 1 46528
mp 720 46529 4778
mp 108 46530 4778
mp 46241 46500 46531
intro 46532
intro 46533
intro 46534
gen 46535
gen 46536
gen 46537
gen 46538
mp 1147 46235 46539
intro 46540
* 127 512
s 46542
+ 46543 1
= 46544 1101
imp 46545 89
all 46546
imp 46547 89
+ 1106 46542
= 17 46549
imp 46550 89
all 46551
imp 46552 89
imp 46553 89
imp 46548 46554
imp 46555 89
imp 46556 89
imp 1098 46557
imp 46558 89
imp 46559 89
imp 808 46560
imp 46561 89
imp 46562 89
all 46563
imp 46564 89
imp 46565 89
all 46566
imp 46567 89
* 5 739
s 46569
+ 46570 1
= 46571 818
imp 46572 89
all 46573
imp 46574 89
+ 823 46569
= 127 46576
imp 46577 89
all 46578
imp 46579 89
imp 46580 89
imp 46575 46581
imp 46582 89
imp 264 46583
imp 45495 46584
all 46585
all 46586
* 3762 5
s 46588
= 562 46589
imp 46590 89
all 46591
imp 46592 89
* 1 46589
+ 46594 127
= 17 46595
imp 46596 89
all 46597
imp 46598 89
imp 46599 89
imp 46593 46600
imp 46601 89
imp 46602 89
imp 46587 46603
imp 46604 89
imp 46605 89
imp 808 46606
imp 46607 89
imp 46608 89
all 46609
imp 46610 89
imp 46611 89
all 46612
imp 46613 89
= 665 46589
imp 46615 89
all 46616
imp 46617 89
+ 46594 112
= 17 46619
imp 46620 89
all 46621
imp 46622 89
imp 46623 89
imp 46618 46624
imp 46625 89
imp 46626 89
imp 46587 46627
imp 46628 89
imp 46629 89
imp 808 46630
imp 46631 89
imp 46632 89
all 46633
imp 46634 89
imp 46635 89
all 46636
imp 46637 89
imp 46638 104
imp 46614 46639
* 5 1154
s 46641
+ 46642 1
= 46643 818
imp 46644 89
all 46645
imp 46646 89
+ 823 46641
= 127 46648
imp 46649 89
all 46650
imp 46651 89
imp 46652 89
imp 46647 46653
imp 46654 89
imp 264 46655
imp 45631 46656
all 46657
all 46658
* 3805 5
s 46660
= 562 46661
imp 46662 89
all 46663
imp 46664 89
* 1 46661
+ 46666 127
= 17 46667
imp 46668 89
all 46669
imp 46670 89
imp 46671 89
imp 46665 46672
imp 46673 89
imp 46674 89
imp 46659 46675
imp 46676 89
imp 46677 89
imp 808 46678
imp 46679 89
imp 46680 89
all 46681
imp 46682 89
imp 46683 89
all 46684
imp 46685 89
= 665 46661
imp 46687 89
all 46688
imp 46689 89
+ 46666 112
= 17 46691
imp 46692 89
all 46693
imp 46694 89
imp 46695 89
imp 46690 46696
imp 46697 89
imp 46698 89
imp 46659 46699
imp 46700 89
imp 46701 89
imp 808 46702
imp 46703 89
imp 46704 89
all 46705
imp 46706 89
imp 46707 89
all 46708
imp 46709 89
imp 46710 104
imp 46686 46711
all 46712
* 5 1216
s 46714
+ 46715 1
= 46716 818
imp 46717 89
all 46718
imp 46719 89
+ 823 46714
= 127 46721
imp 46722 89
all 46723
imp 46724 89
imp 46725 89
imp 46720 46726
imp 46727 89
imp 264 46728
imp 919 46729
all 46730
all 46731
imp 46732 990
imp 46733 89
imp 46734 89
imp 808 46735
imp 46736 89
imp 46737 89
all 46738
imp 46739 89
imp 46740 89
all 46741
imp 46742 89
imp 46732 954
imp 46744 89
imp 46745 89
imp 808 46746
imp 46747 89
imp 46748 89
all 46749
imp 46750 89
imp 46751 89
all 46752
imp 46753 89
imp 46754 104
imp 46743 46755
all 46756
all 46757
spec 1006 112 4778
spec 46758 168 46759
spec 46713 1 46760
spec 46640 1127 46761
mp 1126 46762 4778
imp 45419 46584
all 46764
all 46765
s 23840
= 665 46767
imp 46768 89
all 46769
imp 46770 89
* 1 46767
+ 46772 112
= 17 46773
imp 46774 89
all 46775
imp 46776 89
imp 46777 89
imp 46771 46778
imp 46779 89
imp 46780 89
imp 46766 46781
imp 46782 89
imp 46783 89
imp 808 46784
imp 46785 89
imp 46786 89
all 46787
imp 46788 89
imp 46789 89
all 46790
imp 46791 89
* 112 519
s 46793
+ 46794 1
= 46795 46589
imp 46796 89
all 46797
imp 46798 89
+ 46594 46793
= 17 46800
imp 46801 89
all 46802
imp 46803 89
imp 46804 89
imp 46799 46805
imp 46806 89
imp 46807 89
imp 46587 46808
imp 46809 89
imp 46810 89
imp 808 46811
imp 46812 89
imp 46813 89
all 46814
imp 46815 89
imp 46816 89
all 46817
imp 46818 89
imp 46792 46819
imp 683 46656
all 46821
all 46822
imp 46823 1011
imp 46824 89
imp 46825 89
imp 808 46826
imp 46827 89
imp 46828 89
all 46829
imp 46830 89
imp 46831 89
all 46832
imp 46833 89
imp 868 46656
all 46835
all 46836
* 112 690
s 46838
+ 46839 1
= 46840 890
imp 46841 89
all 46842
imp 46843 89
+ 895 46838
= 17 46845
imp 46846 89
all 46847
imp 46848 89
imp 46849 89
imp 46844 46850
imp 46851 89
imp 46852 89
imp 46837 46853
imp 46854 89
imp 46855 89
imp 808 46856
imp 46857 89
imp 46858 89
all 46859
imp 46860 89
imp 46861 89
all 46862
imp 46863 89
imp 46834 46864
all 46865
spec 1052 112 4778
spec 46866 17 46867
spec 46820 5 46868
mp 1001 46869 4778
mp 46568 46763 46870
intro 46871
intro 46872
gen 46873
gen 46874
gen 46875
gen 46876
mp 1134 46541 46877
intro 46878
imp 915 89
all 46880
imp 46881 89
imp 1088 46882
all 46883
imp 859 89
all 46885
imp 46886 89
ind 1088
spec 46885 51 4778
spec 1084 1 4778
mp 1084 46889 46890
intro 46891
mp 46887 46888 46892
imp 1126 89
all 46894
imp 46895 89
spec 46894 28701 4778
* 112 512
s 46898
+ 46899 1
= 46900 1101
imp 46901 89
all 46902
imp 46903 89
+ 1106 46898
= 17 46905
imp 46906 89
all 46907
imp 46908 89
imp 46909 89
imp 46904 46910
imp 46911 89
imp 46912 89
imp 1098 46913
imp 46914 89
imp 46915 89
imp 808 46916
imp 46917 89
imp 46918 89
all 46919
imp 46920 89
imp 46921 89
all 46922
imp 46923 89
imp 965 46924
imp 683 46584
all 46926
all 46927
imp 46928 1011
imp 46929 89
imp 46930 89
imp 808 46931
imp 46932 89
imp 46933 89
all 46934
imp 46935 89
imp 46936 89
all 46937
imp 46938 89
imp 868 46584
all 46940
all 46941
= 46795 890
imp 46943 89
all 46944
imp 46945 89
+ 895 46793
= 17 46947
imp 46948 89
all 46949
imp 46950 89
imp 46951 89
imp 46946 46952
imp 46953 89
imp 46954 89
imp 46942 46955
imp 46956 89
imp 46957 89
imp 808 46958
imp 46959 89
imp 46960 89
all 46961
imp 46962 89
imp 46963 89
all 46964
imp 46965 89
imp 46939 46966
all 46967
spec 1052 17 4778
spec 46968 5 46969
spec 46925 1 46970
mp 1022 46971 4778
mp 1049 46897 46972
intro 46973
mp 46896 4778 46974
intro 46975
gen 46976
mp 1087 4778 46977
intro 46978
dne 46979
intro 46980
gen 46981
mp 46884 46893 46982
gen 46983
mp 1090 46879 46984
intro 46985
= 51 801
imp 46987 89
all 46988
imp 46989 89
imp 46990 89
imp 799 46991
imp 46992 89
= 51 257
imp 46994 89
all 46995
imp 46996 89
imp 46997 89
imp 246 46998
imp 46999 89
* 5 127
s 47001
+ 47002 1
= 47003 818
imp 47004 89
all 47005
imp 47006 89
+ 823 47001
= 51 47008
imp 47009 89
all 47010
imp 47011 89
imp 47012 89
imp 47007 47013
imp 47014 89
imp 47000 47015
imp 812 47016
all 47017
all 47018
imp 46993 89
imp 47019 47020
imp 47021 89
imp 47022 89
imp 46993 47023
imp 47024 89
imp 47025 89
all 47026
imp 47027 89
spec 1082 51 4778
s 20330
= 793 47030
imp 47031 89
all 47032
imp 47033 89
* 1 47030
+ 47035 51
= 51 47036
imp 47037 89
all 47038
imp 47039 89
imp 47040 89
imp 47034 47041
imp 47042 89
* 168 51
s 47044
= 7 47045
imp 47046 89
all 47047
imp 47048 89
* 1 47045
+ 47050 5
= 51 47051
imp 47052 89
all 47053
imp 47054 89
imp 47055 89
imp 47049 47056
imp 47057 89
+ 46332 1
* 816 51
s 47060
= 47059 47061
imp 47062 89
all 47063
imp 47064 89
* 1 47061
+ 47066 1127
= 51 47067
imp 47068 89
all 47069
imp 47070 89
imp 47071 89
imp 47065 47072
imp 47073 89
imp 47058 47074
imp 812 47075
all 47076
all 47077
imp 47043 89
imp 47078 47079
imp 47080 89
imp 47081 89
imp 47043 47082
imp 47083 89
spec 47026 51 4778
+ 792 0
= 47086 47030
spec 47032 0 4778
= 47086 1
= 1 47030
= 47030 1
= 47030 193
refl 47030
law 47093
subst 47092 20330 51 20354 47094
subst 47091 792 19230 19252 47095
subst 47090 47030 19230 47096 47094
= 47086 31289
refl 47086
law 47099
subst 47098 792 19230 19252 47100
subst 47089 20723 19230 20727 47101
subst 47089 19230 47030 47097 47102
mp 47087 47088 47103
intro 47104
mp 47034 4778 47105
* 0 47030
+ 47107 51
= 51 47108
spec 47038 0 4778
= 1 47108
= 47108 1
+ 0 51
spec 3 51 4778
= 47108 24903
= 47107 1
* 0 19230
spec 49 19230 4778
= 47107 48
refl 47107
law 47120
subst 47119 47030 19230 47096 47121
subst 47116 47117 0 47118 47122
refl 47108
law 47124
subst 47115 47107 0 47123 47125
subst 47112 47113 51 47114 47126
subst 47111 47108 51 47127 47125
mp 47109 47110 47128
intro 47129
mp 47040 47106 47130
intro 47131
mp 47043 4778 47132
mp 47078 4778 45377
mp 47043 47134 47132
intro 47135
mp 47081 47133 47136
intro 47137
mp 47084 47085 47138
intro 47139
mp 47028 47029 47140
intro 47141
gen 47142
mp 1085 46986 47143
intro 47144
* 364 519
s 47146
+ 47147 1
= 47148 46589
imp 47149 89
all 47150
imp 47151 89
+ 46594 47146
= 17 47153
imp 47154 89
all 47155
imp 47156 89
imp 47157 89
imp 47152 47158
imp 47159 89
imp 47160 89
imp 46587 47161
imp 47162 89
imp 47163 89
imp 808 47164
imp 47165 89
imp 47166 89
all 47167
imp 47168 89
imp 47169 89
all 47170
imp 47171 89
imp 45495 10343
all 47173
all 47174
imp 47175 89
imp 47160 47176
imp 47177 89
imp 47178 89
all 47179
imp 47180 89
imp 47181 89
all 47182
imp 45631 7109
all 47184
all 47185
imp 47186 89
imp 46698 47187
imp 47188 89
imp 47189 89
all 47190
imp 47191 89
imp 47192 89
all 47193
imp 47194 89
spec 713 222 43923
spec 47195 46317 47196
* 512 690
s 47198
+ 47199 1
= 47200 46661
imp 47201 89
all 47202
imp 47203 89
+ 46666 47198
= 17 47205
imp 47206 89
all 47207
imp 47208 89
imp 47209 89
imp 47204 47210
imp 47211 89
imp 47212 89
imp 46659 47213
imp 47214 89
imp 47215 89
imp 808 47216
imp 47217 89
imp 47218 89
all 47219
imp 47220 89
imp 47221 89
all 47222
imp 47223 89
imp 45670 46729
all 47225
all 47226
* 519 739
s 47228
+ 47229 1
* 7060 5
s 47231
= 47230 47232
imp 47233 89
all 47234
imp 47235 89
* 1 47232
+ 47237 47228
= 17 47238
imp 47239 89
all 47240
imp 47241 89
imp 47242 89
imp 47236 47243
imp 47244 89
imp 47245 89
imp 47227 47246
imp 47247 89
imp 47248 89
imp 808 47249
imp 47250 89
imp 47251 89
all 47252
imp 47253 89
imp 47254 89
all 47255
imp 47256 89
= 112 801
imp 47258 89
all 47259
imp 47260 89
imp 47261 89
imp 799 47262
imp 47263 89
= 364 46648
imp 47265 89
all 47266
imp 47267 89
imp 47268 89
imp 46647 47269
imp 47270 89
imp 44228 47271
imp 45631 47272
all 47273
all 47274
= 112 47205
imp 47276 89
all 47277
imp 47278 89
imp 47279 89
imp 47204 47280
imp 47281 89
imp 47282 89
imp 47275 47283
imp 47284 89
imp 47285 89
imp 47264 47286
imp 47287 89
imp 47288 89
all 47289
imp 47290 89
spec 47255 5 4778
spec 47289 1 4778
s 20340
= 793 47294
imp 47295 89
all 47296
imp 47297 89
* 1 47294
+ 47299 51
= 127 47300
imp 47301 89
all 47302
imp 47303 89
imp 47304 89
imp 47298 47305
imp 47306 89
= 216 864
imp 47308 89
all 47309
imp 47310 89
s 20342
= 7 47312
imp 47313 89
all 47314
imp 47315 89
* 1 47312
+ 47317 5
= 364 47318
imp 47319 89
all 47320
imp 47321 89
imp 47322 89
imp 47316 47323
imp 47324 89
s 26040
= 7 47326
imp 47327 89
all 47328
imp 47329 89
* 1 47326
+ 47331 5
= 112 47332
imp 47333 89
all 47334
imp 47335 89
imp 47336 89
imp 47330 47337
imp 47338 89
imp 47325 47339
imp 9030 47340
spec 47174 0 4778
spec 47341 51 47342
spec 220 364 4778
mp 47311 47343 47344
mp 47307 47345 4778
mp 808 4778 47346
* 816 364
s 47348
= 46571 47349
imp 47350 89
all 47351
imp 47352 89
* 1 47349
+ 47354 46569
= 512 47355
imp 47356 89
all 47357
imp 47358 89
imp 47359 89
imp 47353 47360
imp 47361 89
+ 816 1
= 47363 3314
imp 47364 89
all 47365
imp 47366 89
= 4837 4483
imp 47368 89
all 47369
imp 47370 89
* 4836 512
s 47372
= 7 47373
imp 47374 89
all 47375
imp 47376 89
* 1 47373
+ 47378 5
= 519 47379
imp 47380 89
all 47381
imp 47382 89
imp 47383 89
imp 47377 47384
imp 47385 89
* 4836 127
s 47387
= 7 47388
imp 47389 89
all 47390
imp 47391 89
* 1 47388
+ 47393 5
= 364 47394
imp 47395 89
all 47396
imp 47397 89
imp 47398 89
imp 47392 47399
imp 47400 89
imp 47386 47401
imp 47371 47402
* 1 690
imp 45670 11248
all 47405
spec 47406 6 4778
spec 47403 47404 47407
= 4837 6
imp 47409 89
all 47410
imp 47411 89
imp 16701 47412
spec 175 6 4778
spec 47413 519 47414
mp 45419 47415 4778
mp 47367 47408 47416
= 46643 47373
imp 47418 89
all 47419
imp 47420 89
+ 47378 46641
= 519 47422
imp 47423 89
all 47424
imp 47425 89
imp 47426 89
imp 47421 47427
imp 47428 89
imp 44286 47429
imp 45885 47430
* 816 519
s 47432
= 46716 47433
imp 47434 89
all 47435
imp 47436 89
* 1 47433
+ 47438 46714
= 690 47439
imp 47440 89
all 47441
imp 47442 89
imp 47443 89
imp 47437 47444
imp 47445 89
imp 699 47446
imp 45624 47447
all 47448
spec 47449 5 4778
spec 47431 1 47450
mp 45419 47451 4778
all 47406
= 169 7589
imp 47454 89
all 47455
imp 47456 89
imp 47457 749
all 47458
all 47459
= 665 4483
imp 47461 89
all 47462
imp 47463 89
imp 624 44286
imp 47464 47465
imp 47460 47466
= 169 7786
imp 47468 89
all 47469
imp 47470 89
imp 47471 3127
all 47472
all 47473
imp 2748 699
imp 45670 47475
imp 47474 47476
all 47477
imp 511 1226
all 47479
all 47480
imp 528 748
imp 756 47482
imp 47481 47483
all 47484
all 47485
= 1154 521
imp 47487 89
all 47488
imp 47489 89
imp 47490 89
imp 518 47491
imp 47492 89
imp 1462 47493
imp 511 47494
all 47495
all 47496
= 690 643
imp 47498 89
all 47499
imp 47500 89
imp 47501 89
imp 641 47502
imp 47503 89
imp 47504 1163
imp 756 47505
imp 47497 47506
all 47507
all 47508
all 47509
imp 511 14055
all 47511
all 47512
imp 763 1225
imp 756 47514
imp 47513 47515
all 47516
all 47517
all 47518
all 47519
= 2402 741
imp 47521 89
all 47522
imp 47523 89
imp 47524 89
imp 738 47525
imp 47526 89
imp 47527 528
imp 511 47528
all 47529
all 47530
= 1453 521
imp 47532 89
all 47533
imp 47534 89
imp 47535 89
imp 518 47536
imp 47537 89
imp 763 47538
imp 756 47539
imp 47531 47540
all 47541
all 47542
all 47543
all 47544
all 47545
spec 772 364 4778
spec 47546 127 47547
spec 47520 112 47548
spec 47510 17 47549
spec 47486 1091 47550
spec 47478 5 47551
spec 47467 1 47552
mp 47453 47553 4778
mp 45495 47554 4778
mp 264 47555 4778
mp 2748 47452 47556
mp 47362 47417 47557
intro 47558
mp 45419 47559 45963
mp 46583 4778 47560
intro 47561
* 17 1154
s 47563
+ 47564 1
s 6
* 47566 127
s 47567
= 47565 47568
imp 47569 89
all 47570
imp 47571 89
* 1 47568
+ 47573 47563
= 364 47574
imp 47575 89
all 47576
imp 47577 89
imp 47578 89
imp 47572 47579
imp 47580 89
* 7261 127
s 47582
= 46643 47583
imp 47584 89
all 47585
imp 47586 89
* 1 47583
+ 47588 46641
= 364 47589
imp 47590 89
all 47591
imp 47592 89
imp 47593 89
imp 47587 47594
imp 47595 89
* 3314 112
s 47597
= 7 47598
imp 47599 89
all 47600
imp 47601 89
* 1 47598
+ 47603 5
= 127 47604
imp 47605 89
all 47606
imp 47607 89
imp 47608 89
imp 47602 47609
imp 47610 89
= 2078 47598
imp 47612 89
all 47613
imp 47614 89
+ 47603 519
= 127 47616
imp 47617 89
all 47618
imp 47619 89
imp 47620 89
imp 47615 47621
imp 47622 89
* 4483 127
s 47624
= 4099 47625
imp 47626 89
all 47627
imp 47628 89
* 1 47625
+ 47630 690
= 364 47631
imp 47632 89
all 47633
imp 47634 89
imp 47635 89
imp 47629 47636
imp 47637 89
= 7 47625
imp 47639 89
all 47640
imp 47641 89
+ 47630 5
= 364 47643
imp 47644 89
all 47645
imp 47646 89
imp 47647 89
imp 47642 47648
imp 47649 89
= 519 1
imp 47650 47651
imp 47638 47652
* 4527 364
s 47654
= 169 47655
imp 47656 89
all 47657
imp 47658 89
* 1 47655
+ 47660 17
= 512 47661
imp 47662 89
all 47663
imp 47664 89
imp 47665 89
imp 47659 47666
imp 47667 89
= 7 47655
imp 47669 89
all 47670
imp 47671 89
+ 47660 5
= 512 47673
imp 47674 89
all 47675
imp 47676 89
imp 47677 89
imp 47672 47678
imp 47679 89
imp 47680 104
imp 47668 47681
all 47682
= 169 44273
imp 47684 89
all 47685
imp 47686 89
+ 44278 17
= 519 47688
imp 47689 89
all 47690
imp 47691 89
imp 47692 89
imp 47687 47693
imp 47694 89
imp 44286 104
imp 47695 47696
all 47697
all 47698
= 690 462
imp 47700 89
all 47701
imp 47702 89
imp 47703 89
imp 460 47704
imp 47705 89
= 690 617
imp 47707 89
all 47708
imp 47709 89
imp 47710 89
imp 616 47711
imp 47712 89
imp 47713 104
imp 47706 47714
all 47715
all 47716
all 47717
spec 630 112 4778
spec 47718 17 47719
spec 47699 519 47720
spec 47683 512 47721
spec 47653 1 47722
* 3314 364
s 47724
= 2078 47725
imp 47726 89
all 47727
imp 47728 89
* 1 47725
+ 47730 519
= 512 47731
imp 47732 89
all 47733
imp 47734 89
imp 47735 89
imp 47729 47736
imp 47737 89
* 4483 512
s 47739
= 7 47740
imp 47741 89
all 47742
imp 47743 89
* 1 47740
+ 47745 5
= 519 47746
imp 47747 89
all 47748
imp 47749 89
imp 47750 89
imp 47744 47751
imp 47752 89
imp 47753 47650
imp 11929 47754
spec 47406 519 4778
spec 47755 512 47756
mp 11925 47757 11950
mp 47738 47758 4778
mp 47623 47723 47759
= 169 425
imp 47761 89
all 47762
imp 47763 89
* 1 425
+ 47765 17
= 364 47766
imp 47767 89
all 47768
imp 47769 89
imp 47770 89
imp 47764 47771
imp 47772 89
subst 47773 5 519 4778 4778
mp 47611 47760 47774
subst 47596 512 1 47775 4778
subst 47581 519 5 45983 47776
mp 46583 4778 47777
intro 47778
mp 45801 47562 47779
intro 47780
dne 47781
intro 47782
intro 47783
gen 47784
gen 47785
mp 46587 4778 47786
mp 47160 47787 4778
intro 47788
mp 47163 47347 47789
intro 47790
mp 47166 47293 47791
intro 47792
mp 47291 47292 47793
intro 47794
intro 47795
mp 47175 4778 4778
intro 47797
intro 47798
mp 47177 4778 47799
intro 47800
dne 47801
mp 47175 47796 47802
intro 47803
mp 47160 4778 4778
intro 47805
intro 47806
mp 47177 4778 47807
intro 47808
dne 47809
mp 47160 47804 47810
intro 47811
mp 47178 47812 4778
mp 47257 4778 47813
intro 47814
gen 47815
mp 47180 4778 47816
intro 47817
dne 47818
mp 47224 4778 47819
intro 47820
gen 47821
mp 47183 47197 47822
intro 47823
dne 47824
intro 47825
mp 679 4778 4778
intro 47827
intro 47828
mp 1012 4778 47829
intro 47830
dne 47831
mp 679 47826 47832
intro 47833
mp 1010 4778 4778
intro 47835
intro 47836
mp 1012 4778 47837
intro 47838
dne 47839
mp 1010 47834 47840
intro 47841
mp 1013 4778 4778
intro 47843
intro 47844
mp 1015 4778 47845
intro 47846
dne 47847
mp 1013 47842 47848
intro 47849
mp 808 4778 4778
intro 47851
intro 47852
mp 1015 4778 47853
intro 47854
dne 47855
mp 808 47850 47856
intro 47857
mp 1016 47858 4778
mp 47172 4778 47859
intro 47860
gen 47861
mp 1018 4778 47862
intro 47863
dne 47864
mp 46568 4778 47865
intro 47866
gen 47867
mp 1021 4778 47868
intro 47869
dne 47870
intro 47871
gen 47872
gen 47873
gen 47874
mp 1053 47145 47875
intro 47876
= 562 1101
imp 47878 89
all 47879
imp 47880 89
+ 1106 127
= 17 47882
imp 47883 89
all 47884
imp 47885 89
imp 47886 89
imp 47881 47887
imp 47888 89
imp 47889 89
imp 1098 47890
imp 47891 89
imp 47892 89
imp 808 47893
imp 47894 89
imp 47895 89
all 47896
imp 47897 89
imp 47898 89
all 47899
imp 47900 89
imp 1126 104
imp 47901 47902
all 47903
all 47904
imp 1005 47905
all 47906
imp 812 884
all 47908
all 47909
= 562 795
imp 47911 89
all 47912
imp 47913 89
+ 800 127
= 17 47915
imp 47916 89
all 47917
imp 47918 89
imp 47919 89
imp 47914 47920
imp 47921 89
imp 47922 89
imp 47910 47923
imp 47924 89
imp 47925 89
imp 808 47926
imp 47927 89
imp 47928 89
all 47929
imp 47930 89
imp 47931 89
all 47932
imp 47933 89
imp 47910 848
imp 47935 89
imp 47936 89
imp 808 47937
imp 47938 89
imp 47939 89
all 47940
imp 47941 89
imp 47942 89
all 47943
imp 47944 89
imp 47945 104
imp 47934 47946
all 47947
all 47948
ind 1005
imp 812 935
all 47951
all 47952
imp 47953 848
imp 47954 89
imp 47955 89
imp 808 47956
imp 47957 89
imp 47958 89
all 47959
imp 47960 89
imp 47961 89
all 47962
imp 47963 89
imp 47964 860
spec 862 17 4778
spec 47965 1 47966
mp 47945 47967 4778
subst 18248 1 51 47968 18268
spec 47965 5 47966
mp 47934 47970 4778
subst 18247 51 1 47969 47971
intro 47972
intro 47973
gen 47974
gen 47975
mp 47949 47950 47976
= 17 42763
imp 47978 89
imp 46792 47979
imp 47980 89
imp 47981 89
all 47982
imp 45488 46656
all 47984
all 47985
s 23855
= 665 47987
imp 47988 89
all 47989
imp 47990 89
* 1 47987
+ 47992 112
= 17 47993
imp 47994 89
all 47995
imp 47996 89
imp 47997 89
imp 47991 47998
imp 47999 89
imp 48000 89
imp 47986 48001
imp 48002 89
imp 48003 89
imp 808 48004
imp 48005 89
imp 48006 89
all 48007
imp 48008 89
imp 48009 89
all 48010
imp 48011 89
= 5 41128
imp 48013 89
imp 48012 48014
imp 48015 89
imp 48016 89
all 48017
imp 48018 89
imp 46638 48019
imp 46837 904
imp 48021 89
imp 48022 89
imp 808 48023
imp 48024 89
imp 48025 89
all 48026
imp 48027 89
imp 48028 89
all 48029
imp 48030 89
= 5 42802
imp 48032 89
imp 46754 48033
imp 48034 89
imp 48035 89
all 48036
imp 48037 89
imp 48031 48038
all 48039
spec 976 112 4778
spec 48040 17 48041
spec 48020 5 48042
mp 47901 48043 4778
= 17 41128
imp 48045 89
imp 48012 48046
imp 48047 89
imp 48048 89
all 48049
imp 45624 46729
all 48051
all 48052
* 3314 5
s 48054
= 665 48055
imp 48056 89
all 48057
imp 48058 89
* 1 48055
+ 48060 112
= 17 48061
imp 48062 89
all 48063
imp 48064 89
imp 48065 89
imp 48059 48066
imp 48067 89
imp 48068 89
imp 48053 48069
imp 48070 89
imp 48071 89
imp 808 48072
imp 48073 89
imp 48074 89
all 48075
imp 48076 89
imp 48077 89
all 48078
imp 48079 89
imp 48080 48033
imp 48081 89
imp 48082 89
all 48083
imp 48084 89
imp 46710 48085
imp 868 46729
all 48087
all 48088
imp 48089 904
imp 48090 89
imp 48091 89
imp 808 48092
imp 48093 89
imp 48094 89
all 48095
imp 48096 89
imp 48097 89
all 48098
imp 48099 89
* 5 1453
s 48101
+ 48102 1
= 48103 818
imp 48104 89
all 48105
imp 48106 89
+ 823 48101
= 127 48108
imp 48109 89
all 48110
imp 48111 89
imp 48112 89
imp 48107 48113
imp 48114 89
imp 264 48115
imp 919 48116
all 48117
all 48118
imp 48119 954
imp 48120 89
imp 48121 89
imp 808 48122
imp 48123 89
imp 48124 89
all 48125
imp 48126 89
imp 48127 89
all 48128
imp 48129 89
= 5 41179
imp 48131 89
imp 48130 48132
imp 48133 89
imp 48134 89
all 48135
imp 48136 89
imp 48100 48137
all 48138
spec 976 127 4778
spec 48139 112 48140
spec 48086 5 48141
mp 46614 48142 4778
* 17 512
= 48144 1
mp 48045 4778 4778
intro 48146
intro 48147
mp 48047 4778 48148
intro 48149
dne 48150
subst 20125 17 41128 48151 20160
= 48144 42802
= 562 47987
imp 48154 89
all 48155
imp 48156 89
+ 47992 127
= 17 48158
imp 48159 89
all 48160
imp 48161 89
imp 48162 89
imp 48157 48163
imp 48164 89
imp 48165 89
imp 47986 48166
imp 48167 89
imp 48168 89
imp 808 48169
imp 48170 89
imp 48171 89
all 48172
imp 48173 89
imp 48174 89
all 48175
imp 48176 89
= 1374 48055
imp 48178 89
all 48179
imp 48180 89
+ 48060 364
= 17 48182
imp 48183 89
all 48184
imp 48185 89
imp 48186 89
imp 48181 48187
imp 48188 89
imp 48189 89
imp 48053 48190
imp 48191 89
imp 48192 89
imp 808 48193
imp 48194 89
imp 48195 89
all 48196
imp 48197 89
imp 48198 89
all 48199
imp 48200 89
imp 48080 18247
imp 48201 48202
imp 45663 48116
all 48204
all 48205
* 4483 5
s 48207
= 562 48208
imp 48209 89
all 48210
imp 48211 89
* 1 48208
+ 48213 127
= 17 48214
imp 48215 89
all 48216
imp 48217 89
imp 48218 89
imp 48212 48219
imp 48220 89
imp 48221 89
imp 48206 48222
imp 48223 89
imp 48224 89
imp 808 48225
imp 48226 89
imp 48227 89
all 48228
imp 48229 89
imp 48230 89
all 48231
imp 48232 89
= 665 48208
imp 48234 89
all 48235
imp 48236 89
+ 48213 112
= 17 48238
imp 48239 89
all 48240
imp 48241 89
imp 48242 89
imp 48237 48243
imp 48244 89
imp 48245 89
imp 48206 48246
imp 48247 89
imp 48248 89
imp 808 48249
imp 48250 89
imp 48251 89
all 48252
imp 48253 89
imp 48254 89
all 48255
imp 48256 89
imp 48257 104
imp 48233 48258
all 48259
spec 48260 5 4778
spec 48203 1 48261
= 112 1054
imp 48263 89
imp 48177 48264
mp 48177 4778 4778
intro 48266
intro 48267
mp 48265 4778 48268
intro 48269
dne 48270
mp 48177 48262 48271
mp 48012 4778 4778
intro 48273
intro 48274
mp 48047 4778 48275
intro 48276
dne 48277
mp 48012 48272 48278
refl 1054
law 48280
subst 48153 5 1 48279 48281
subst 48145 41128 17 48152 48282
mp 48263 4778 4778
intro 48284
intro 48285
mp 48265 4778 48286
intro 48287
dne 48288
subst 18633 1054 17 48283 48289
mp 18567 4778 48290
intro 48291
gen 48292
mp 48050 48143 48293
intro 48294
dne 48295
mp 37 4778 48296
intro 48297
gen 48298
mp 47983 48044 48299
intro 48300
dne 48301
intro 48302
intro 48303
gen 48304
gen 48305
intro 48306
gen 48307
mp 47907 47977 48308
gen 48309
mp 1007 47877 48310
intro 48311
imp 47983 89
= 112 41128
imp 48314 89
imp 48012 48315
imp 48316 89
imp 48317 89
all 48318
imp 48319 89
* 563 17
s 48321
= 7 48322
imp 48323 89
all 48324
imp 48325 89
* 1 48322
+ 48327 5
= 112 48328
imp 48329 89
all 48330
imp 48331 89
imp 48332 89
imp 48326 48333
imp 48334 89
imp 48335 89
all 48336
imp 44228 89
all 48338
imp 48339 89
all 48340
spec 274 5 4778
spec 48341 1 48342
spec 272 112 48343
= 127 42802
imp 48345 89
imp 48080 48346
imp 48347 89
imp 48348 89
all 48349
imp 48350 89
spec 48349 1 4778
= 127 801
imp 48353 89
all 48354
imp 48355 89
imp 48356 89
imp 799 48357
imp 48358 89
= 512 257
imp 48360 89
all 48361
imp 48362 89
imp 48363 89
imp 246 48364
imp 48365 89
= 512 46576
imp 48367 89
all 48368
imp 48369 89
imp 48370 89
imp 46575 48371
imp 48372 89
imp 48366 48373
imp 45419 48374
all 48375
all 48376
= 169 46767
imp 48378 89
all 48379
imp 48380 89
+ 46772 17
= 127 48382
imp 48383 89
all 48384
imp 48385 89
imp 48386 89
imp 48381 48387
imp 48388 89
imp 48389 89
imp 48377 48390
imp 48391 89
imp 48392 89
imp 48359 48393
imp 48394 89
imp 48395 89
all 48396
imp 48397 89
spec 48010 17 4778
= 793 47326
imp 48400 89
all 48401
imp 48402 89
+ 47331 51
= 112 48404
imp 48405 89
all 48406
imp 48407 89
imp 48408 89
imp 48403 48409
imp 48410 89
* 816 127
s 48412
= 922 48413
imp 48414 89
all 48415
imp 48416 89
* 1 48413
+ 48418 920
= 364 48419
imp 48420 89
all 48421
imp 48422 89
imp 48423 89
imp 48417 48424
imp 48425 89
imp 763 48426
imp 919 48427
all 48428
all 48429
imp 48430 48336
imp 48431 89
imp 48432 89
imp 48411 48433
imp 48434 89
spec 48396 5 4778
mp 48411 4778 4778
= 665 3314
imp 48438 89
all 48439
imp 48440 89
= 7 384
imp 48442 89
all 48443
imp 48444 89
* 1 384
+ 48446 5
= 512 48447
imp 48448 89
all 48449
imp 48450 89
imp 48451 89
imp 48445 48452
imp 48453 89
* 4836 364
s 48455
= 46571 48456
imp 48457 89
all 48458
imp 48459 89
* 1 48456
+ 48461 46569
= 512 48462
imp 48463 89
all 48464
imp 48465 89
imp 48466 89
imp 48460 48467
imp 48468 89
imp 48454 48469
imp 48441 48470
* 816 512
s 48472
= 46643 48473
imp 48474 89
all 48475
imp 48476 89
* 1 48473
+ 48478 46641
= 519 48479
imp 48480 89
all 48481
imp 48482 89
imp 48483 89
imp 48477 48484
imp 48485 89
imp 528 48486
imp 45631 48487
all 48488
spec 48489 5 4778
spec 48471 1 48490
= 4473 1091
imp 48492 89
all 48493
imp 48494 89
imp 39904 16701
imp 29841 48496
spec 44313 512 44314
spec 48497 864 48498
mp 919 48499 4778
spec 102 512 4778
mp 48495 48500 48501
mp 1095 48491 48502
mp 763 48503 4778
intro 48504
intro 48505
gen 48506
gen 48507
mp 48430 4778 48508
mp 48335 48509 4778
intro 48510
mp 48432 48437 48511
intro 48512
mp 48435 48436 48513
intro 48514
mp 48398 48399 48515
intro 48516
mp 48012 4778 48517
* 1099 17
s 48519
= 815 48520
imp 48521 89
all 48522
imp 48523 89
* 1 48520
+ 48525 813
= 112 48526
imp 48527 89
all 48528
imp 48529 89
imp 48530 89
imp 48524 48531
imp 48532 89
= 562 48520
imp 48534 89
all 48535
imp 48536 89
+ 48525 127
= 112 48538
imp 48539 89
all 48540
imp 48541 89
imp 48542 89
imp 48537 48543
imp 48544 89
* 3762 112
s 48546
= 1374 48547
imp 48548 89
all 48549
imp 48550 89
* 1 48547
+ 48552 364
= 127 48553
imp 48554 89
all 48555
imp 48556 89
imp 48557 89
imp 48551 48558
imp 48559 89
= 7 48547
imp 48561 89
all 48562
imp 48563 89
+ 48552 5
= 127 48565
imp 48566 89
all 48567
imp 48568 89
imp 48569 89
imp 48564 48570
imp 48571 89
imp 48572 18633
imp 48560 48573
* 3805 127
s 48575
= 169 48576
imp 48577 89
all 48578
imp 48579 89
* 1 48576
+ 48581 17
= 364 48582
imp 48583 89
all 48584
imp 48585 89
imp 48586 89
imp 48580 48587
imp 48588 89
= 7 48576
imp 48590 89
all 48591
imp 48592 89
+ 48581 5
= 364 48594
imp 48595 89
all 48596
imp 48597 89
imp 48598 89
imp 48593 48599
imp 48600 89
imp 48601 104
imp 48589 48602
all 48603
= 169 384
imp 48605 89
all 48606
imp 48607 89
+ 48446 17
= 512 48609
imp 48610 89
all 48611
imp 48612 89
imp 48613 89
imp 48608 48614
imp 48615 89
imp 48454 104
imp 48616 48617
all 48618
all 48619
= 519 462
imp 48621 89
all 48622
imp 48623 89
imp 48624 89
imp 460 48625
imp 48626 89
= 519 617
imp 48628 89
all 48629
imp 48630 89
imp 48631 89
imp 616 48632
imp 48633 89
imp 48634 104
imp 48627 48635
all 48636
all 48637
all 48638
spec 630 17 4778
spec 48639 5 48640
spec 48620 561 48641
spec 48604 112 48642
spec 48574 41128 48643
mp 48545 48644 4778
* 864 112
s 48646
= 7 48647
imp 48648 89
all 48649
imp 48650 89
* 1 48647
+ 48652 5
= 127 48653
imp 48654 89
all 48655
imp 48656 89
imp 48657 89
imp 48651 48658
imp 48659 89
= 871 48547
imp 48661 89
all 48662
imp 48663 89
+ 48552 869
= 127 48665
imp 48666 89
all 48667
imp 48668 89
imp 48669 89
imp 48664 48670
imp 48671 89
imp 48660 48672
imp 9407 48673
imp 1095 48427
all 48675
spec 48676 127 4778
spec 48674 1 48677
mp 9291 48678 12772
mp 48335 48679 4778
mp 48533 48645 48680
mp 48314 48518 48681
intro 48682
mp 48317 48352 48683
intro 48684
mp 48351 4778 48685
intro 48686
gen 48687
mp 48337 48344 48688
intro 48689
dne 48690
intro 48691
mp 903 4778 4778
intro 48693
intro 48694
mp 905 4778 48695
intro 48696
dne 48697
mp 903 48692 48698
intro 48699
mp 887 4778 4778
intro 48701
intro 48702
mp 905 4778 48703
intro 48704
dne 48705
mp 887 48700 48706
intro 48707
mp 906 4778 4778
intro 48709
intro 48710
mp 908 4778 48711
intro 48712
dne 48713
mp 906 48708 48714
intro 48715
mp 908 4778 47853
intro 48717
dne 48718
mp 808 48716 48719
intro 48720
mp 909 48721 4778
mp 48320 4778 48722
intro 48723
gen 48724
mp 911 4778 48725
intro 48726
dne 48727
mp 48313 4778 48728
intro 48729
gen 48730
mp 914 4778 48731
intro 48732
dne 48733
intro 48734
gen 48735
gen 48736
gen 48737
mp 977 48312 48738
intro 48739
= 5 51
= 17 51
= 562 47326
imp 48743 89
all 48744
imp 48745 89
+ 47331 127
= 112 48747
imp 48748 89
all 48749
imp 48750 89
imp 48751 89
imp 48746 48752
imp 48753 89
imp 47339 1720
imp 48754 48755
= 169 47294
imp 48757 89
all 48758
imp 48759 89
+ 47299 17
= 127 48761
imp 48762 89
all 48763
imp 48764 89
imp 48765 89
imp 48760 48766
imp 48767 89
= 7 47294
imp 48769 89
all 48770
imp 48771 89
+ 47299 5
= 127 48773
imp 48774 89
all 48775
imp 48776 89
imp 48777 89
imp 48772 48778
imp 48779 89
imp 48780 104
imp 48768 48781
all 48782
= 512 462
imp 48784 89
all 48785
imp 48786 89
imp 48787 89
imp 460 48788
imp 48789 89
= 512 617
imp 48791 89
all 48792
imp 48793 89
imp 48794 89
imp 616 48795
imp 48796 89
imp 48797 104
imp 48790 48798
all 48799
all 48800
all 48801
spec 630 5 4778
spec 48802 1 48803
spec 628 0 48804
spec 48783 17 48805
spec 48756 51 48806
mp 847 48807 4778
mp 808 48808 4778
intro 48809
mp 847 4778 4778
intro 48811
intro 48812
mp 849 4778 48813
intro 48814
dne 48815
mp 847 48810 48816
intro 48817
mp 835 4778 4778
intro 48819
intro 48820
mp 849 4778 48821
intro 48822
dne 48823
mp 835 48818 48824
intro 48825
mp 850 4778 4778
intro 48827
intro 48828
mp 852 4778 48829
intro 48830
dne 48831
mp 850 48826 48832
intro 48833
mp 852 4778 47853
intro 48835
dne 48836
mp 808 48834 48837
intro 48838
mp 853 48839 4778
mp 48742 4778 48840
intro 48841
gen 48842
mp 855 4778 48843
intro 48844
dne 48845
mp 48741 4778 48846
intro 48847
gen 48848
mp 858 4778 48849
intro 48850
dne 48851
intro 48852
gen 48853
gen 48854
mp 863 48740 48855
intro 48856
+ 222 5
+ 48858 1
= 48859 18
imp 48860 89
all 48861
imp 48862 89
+ 561 5
+ 48864 1
= 48865 135
imp 48866 89
all 48867
imp 48868 89
imp 48869 720
+ 563 5
+ 48871 1
= 48872 18
imp 48873 89
all 48874
imp 48875 89
imp 48876 18956
all 48877
spec 166 168 4778
spec 48878 5 48879
spec 48870 1 48880
= 48859 778
imp 48882 89
all 48883
imp 48884 89
+ 561 17
+ 48886 1
= 48887 721
imp 48888 89
all 48889
imp 48890 89
= 48887 5
imp 48892 89
all 48893
imp 48894 89
imp 31307 48895
imp 48891 48896
+ 563 112
+ 48898 1
= 48899 17
imp 48900 89
all 48901
imp 48902 89
= 48899 5
imp 48904 89
all 48905
imp 48906 89
imp 108 48907
imp 48903 48908
all 48909
s 25
spec 125 169 4778
spec 48910 48911 48912
spec 48897 8 48913
= 169 48911
= 48858 1
imp 48916 48895
spec 110 169 4778
spec 48917 48911 48918
= 665 31399
spec 11 17 4778
spec 48920 1 48921
mp 48915 48919 48922
mp 48885 48914 48923
mp 783 48924 4778
mp 48863 48881 48925
intro 48926
gen 48927
gen 48928
gen 48929
mp 791 48857 48930
intro 48931
imp 204 89
spec 559 1 4778
spec 558 5 48934
mp 48933 48935 4778
mp 186 4778 48936
intro 48937
dne 48938
intro 48939
gen 48940
gen 48941
mp 777 48932 48942
intro 48943
imp 45740 89
all 48945
imp 748 89
all 48947
imp 48948 89
= 1154 257
imp 48950 89
all 48951
imp 48952 89
imp 48953 89
imp 246 48954
imp 48955 89
imp 48956 89
all 48957
imp 48958 89
all 48959
spec 274 512 4778
spec 48960 364 48961
spec 48949 5 48962
= 169 45727
imp 48964 89
all 48965
imp 48966 89
+ 45732 17
= 690 48968
imp 48969 89
all 48970
imp 48971 89
imp 48972 89
imp 48967 48973
imp 48974 89
* 561 690
s 48976
= 7 48977
imp 48978 89
all 48979
imp 48980 89
* 1 48977
+ 48982 5
= 739 48983
imp 48984 89
all 48985
imp 48986 89
imp 48987 89
imp 48981 48988
imp 48989 89
= 169 45452
imp 48991 89
all 48992
imp 48993 89
+ 45457 17
= 519 48995
imp 48996 89
all 48997
imp 48998 89
imp 48999 89
imp 48994 49000
imp 49001 89
imp 45465 104
imp 49002 49003
* 563 519
s 49005
= 169 49006
imp 49007 89
all 49008
imp 49009 89
* 1 49006
+ 49011 17
= 690 49012
imp 49013 89
all 49014
imp 49015 89
imp 49016 89
imp 49010 49017
imp 49018 89
= 7 49006
imp 49020 89
all 49021
imp 49022 89
+ 49011 5
= 690 49024
imp 49025 89
all 49026
imp 49027 89
imp 49028 89
imp 49023 49029
imp 49030 89
imp 49031 104
imp 49019 49032
all 49033
= 169 44335
imp 49035 89
all 49036
imp 49037 89
+ 44340 17
= 739 49039
imp 49040 89
all 49041
imp 49042 89
imp 49043 89
imp 49038 49044
imp 49045 89
imp 44348 104
imp 49046 49047
all 49048
all 49049
= 1154 462
imp 49051 89
all 49052
imp 49053 89
imp 49054 89
imp 460 49055
imp 49056 89
= 1154 617
imp 49058 89
all 49059
imp 49060 89
imp 49061 89
imp 616 49062
imp 49063 89
imp 49064 104
imp 49057 49065
all 49066
all 49067
all 49068
spec 630 364 4778
spec 49069 127 49070
spec 49050 17 49071
spec 49034 1 49072
spec 49004 5 49073
imp 48990 45465
imp 1233 49075
imp 683 3127
all 49077
spec 49078 17 4778
spec 49076 1 49079
mp 4098 49080 4778
mp 45740 49081 4778
mp 48454 49074 49082
mp 48616 49083 4778
subst 48990 1 5 49084 4778
mp 48975 4778 49085
intro 49086
gen 49087
mp 48946 48963 49088
intro 49089
dne 49090
intro 49091
intro 49092
intro 49093
gen 49094
gen 49095
gen 49096
gen 49097
gen 49098
gen 49099
gen 49100
mp 773 48944 49101
intro 49102
= 48887 135
imp 49104 89
all 49105
imp 49106 89
= 722 48886
imp 49108 89
all 49109
imp 49110 89
s 42531
+ 49112 1
= 49113 48898
imp 49114 89
all 49115
imp 49116 89
= 49113 5
imp 49118 89
all 49119
imp 49120 89
imp 48907 49121
imp 49117 49122
s 1535
+ 49124 1
= 49125 17
imp 49126 89
all 49127
imp 49128 89
= 49125 5
imp 49130 89
all 49131
imp 49132 89
imp 108 49133
imp 49129 49134
all 49135
spec 125 778 4778
spec 49136 48858 49137
spec 49123 25 49138
= 778 48858
= 721 1
imp 49141 49121
spec 110 778 4778
spec 49142 48858 49143
= 1 48886
= 562 31129
spec 11 112 4778
spec 49146 5 49147
refl 48858
law 49149
subst 49145 48858 778 49148 49150
mp 49140 49144 49151
mp 49111 49139 49152
= 48899 25374
imp 49154 89
all 49155
imp 49156 89
imp 121 49157
imp 18876 49158
+ 864 17
+ 49160 1
= 49161 475
imp 49162 89
all 49163
imp 49164 89
imp 108 49165
imp 22303 49166
all 49167
+ 27655 1
= 49169 135
imp 49170 89
all 49171
imp 49172 89
imp 108 49173
imp 19419 49174
all 49175
all 49176
spec 144 222 4778
spec 49177 17 49178
spec 49168 5 49179
spec 49159 1 49180
mp 720 49181 4778
mp 108 49182 4778
mp 49107 49153 49183
intro 49184
intro 49185
gen 49186
gen 49187
gen 49188
gen 49189
mp 732 49103 49190
intro 49191
imp 363 322
imp 283 49193
all 49194
+ 31368 1
= 49196 5
imp 49197 89
all 49198
imp 49199 89
imp 49200 89
imp 49195 49201
imp 49202 89
imp 49203 89
imp 283 49204
imp 49205 89
imp 49206 89
all 49207
+ 512 112
+ 49209 1
= 49210 5
imp 49211 89
all 49212
imp 49213 89
imp 49214 89
imp 325 49215
imp 49216 89
imp 49217 89
imp 283 49218
imp 49219 89
imp 49220 89
all 49221
imp 49222 89
spec 335 113 4778
spec 49223 5 49224
imp 919 7257
all 49226
all 49227
imp 49228 89
imp 989 49229
imp 49230 89
imp 49231 89
all 49232
imp 49233 89
imp 49234 89
all 49235
imp 49236 89
imp 699 650
imp 683 49238
all 49239
all 49240
imp 49241 89
all 49242
imp 34791 322
imp 283 49244
all 49245
imp 748 650
imp 919 49247
all 49248
all 49249
imp 49250 89
all 49251
imp 49252 89
imp 18937 49253
imp 49246 49254
imp 283 49255
= 4473 5
imp 49257 89
all 49258
imp 49259 89
imp 1163 650
imp 511 49261
all 49262
all 49263
imp 49264 89
all 49265
imp 49266 89
imp 49260 49267
imp 325 49268
imp 283 49269
all 49270
= 1216 521
imp 49272 89
all 49273
imp 49274 89
imp 49275 89
imp 518 49276
imp 49277 89
imp 49278 650
imp 511 49279
all 49280
all 49281
imp 49282 89
all 49283
imp 49284 89
imp 39904 49285
imp 325 49286
imp 283 49287
all 49288
all 49289
spec 663 127 4778
spec 49290 112 49291
spec 49271 17 49292
spec 49256 1 49293
mp 283 49294 4778
mp 49195 49295 4778
= 12604 31368
imp 49297 89
all 49298
imp 49299 89
= 4478 49209
imp 49301 89
all 49302
imp 49303 89
imp 49214 18937
imp 49304 49305
= 4473 17
imp 49307 89
all 49308
imp 49309 89
imp 108 49260
imp 49310 49311
all 49312
spec 125 127 4778
spec 49313 25374 49314
spec 49306 1 49315
= 25374 25374
spec 49298 5 4778
refl 25374
law 49319
mp 49317 49318 49320
intro 49321
mp 49300 49316 49322
mp 49200 49323 4778
mp 22417 49296 49324
= 1374 46767
imp 49326 89
all 49327
imp 49328 89
+ 46772 364
= 17 49330
imp 49331 89
all 49332
imp 49333 89
imp 49334 89
imp 49329 49335
imp 49336 89
imp 45419 1164
all 49338
all 49339
imp 49340 89
imp 49337 49341
imp 49342 89
imp 49343 89
all 49344
imp 49345 89
imp 49346 89
all 49347
imp 49348 89
s 46249
= 562 49350
imp 49351 89
all 49352
imp 49353 89
* 1 49350
+ 49355 127
= 5 49356
imp 49357 89
all 49358
imp 49359 89
imp 49360 89
imp 49354 49361
imp 49362 89
= 127 2741
imp 49364 89
all 49365
imp 49366 89
imp 49367 89
imp 2739 49368
imp 49369 89
= 112 2741
imp 49371 89
all 49372
imp 49373 89
imp 49374 89
imp 2739 49375
imp 49376 89
imp 49370 49377
imp 919 49378
all 49379
all 49380
imp 49381 89
imp 49363 49382
imp 49383 89
imp 49384 89
all 49385
imp 34791 416
imp 283 49387
all 49388
imp 22455 497
imp 283 49390
all 49391
* 864 127
s 49393
= 169 49394
imp 49395 89
all 49396
imp 49397 89
* 1 49394
+ 49399 17
= 5 49400
imp 49401 89
all 49402
imp 49403 89
imp 49404 89
imp 49398 49405
imp 49406 89
= 364 521
imp 49408 89
all 49409
imp 49410 89
imp 49411 89
imp 518 49412
imp 49413 89
imp 49414 535
imp 45419 49415
all 49416
all 49417
imp 49418 89
imp 49407 49419
imp 49420 89
imp 49421 89
all 49422
imp 49423 89
imp 318 49424
imp 49392 49425
imp 493 49426
imp 318 368
imp 283 49428
all 49429
= 5 48609
imp 49431 89
all 49432
imp 49433 89
imp 49434 89
imp 48608 49435
imp 49436 89
= 512 692
imp 49438 89
all 49439
imp 49440 89
imp 49441 89
imp 689 49442
imp 49443 89
= 112 692
imp 49445 89
all 49446
imp 49447 89
imp 49448 89
imp 689 49449
imp 49450 89
imp 49444 49451
imp 511 49452
all 49453
all 49454
imp 49455 89
imp 49437 49456
imp 49457 89
imp 49458 89
all 49459
imp 49460 89
imp 363 49461
imp 49430 49462
imp 359 49463
all 49464
spec 551 1 4778
spec 550 5 49466
spec 49465 112 49467
spec 49427 17 49468
mp 279 49469 4778
mp 49389 49470 4778
= 49210 17
imp 49472 89
all 49473
imp 49474 89
= 113 49209
imp 49476 89
all 49477
imp 49478 89
= 128 12560
imp 49480 89
all 49481
imp 49482 89
+ 12560 1
= 49484 5
imp 49485 89
all 49486
imp 49487 89
imp 49488 635
imp 49483 49489
= 12604 17
imp 49491 89
all 49492
imp 49493 89
imp 108 22417
imp 49494 49495
all 49496
spec 125 17 4778
spec 49497 31368 49498
spec 49490 5 49499
+ 17 364
= 49501 31368
spec 49477 364 4778
spec 21039 364 21040
mp 49502 49503 49504
intro 49505
mp 49479 49500 49506
mp 49475 49507 4778
mp 117 49471 49508
= 1619 47987
imp 49510 89
all 49511
imp 49512 89
+ 47992 512
= 17 49514
imp 49515 89
all 49516
imp 49517 89
imp 49518 89
imp 49513 49519
imp 49520 89
imp 45488 7404
all 49522
all 49523
imp 49524 89
imp 49521 49525
imp 49526 89
imp 49527 89
all 49528
imp 49529 89
imp 49530 89
all 49531
imp 49532 89
spec 49531 1 4778
imp 748 49377
imp 919 49535
all 49536
all 49537
imp 49538 89
imp 49363 49539
imp 49540 89
spec 49344 17 4778
mp 49363 4778 4778
= 364 44279
imp 49544 89
all 49545
imp 49546 89
imp 49547 89
imp 44277 49548
imp 49549 89
= 127 44279
imp 49551 89
all 49552
imp 49553 89
imp 49554 89
imp 44277 49555
imp 49556 89
imp 49550 49557
imp 29841 49558
= 364 692
imp 49560 89
all 49561
imp 49562 89
imp 49563 89
imp 689 49564
imp 49565 89
imp 49444 49566
imp 45488 49567
all 49568
spec 49569 5 4778
spec 49559 1 49570
mp 919 49571 4778
* 222 739
s 49573
= 7 49574
imp 49575 89
all 49576
imp 49577 89
* 1 49574
+ 49579 5
= 1154 49580
imp 49581 89
all 49582
imp 49583 89
imp 49584 89
imp 49578 49585
imp 49586 89
imp 49587 49550
imp 29841 49588
imp 1225 49444
imp 45488 49590
all 49591
spec 49592 5 4778
spec 49589 1 49593
mp 919 49594 4778
mp 748 49595 4778
mp 49370 49572 49596
intro 49597
intro 49598
gen 49599
gen 49600
mp 49538 49543 49601
intro 49602
mp 49541 49542 49603
intro 49604
mp 49346 49534 49605
intro 49606
intro 49607
mp 49381 4778 4778
intro 49609
intro 49610
mp 49383 4778 49611
intro 49612
dne 49613
mp 49381 49608 49614
intro 49615
intro 49543
intro 49617
mp 49383 4778 49618
intro 49619
dne 49620
mp 49363 49616 49621
intro 49622
mp 49384 49623 4778
mp 49533 4778 49624
intro 49625
gen 49626
mp 49386 49509 49627
intro 49628
dne 49629
mp 49349 4778 49630
intro 49631
gen 49632
mp 49243 49325 49633
intro 49634
dne 49635
intro 49636
mp 49200 4778 4778
intro 49638
intro 49639
mp 49202 4778 49640
intro 49641
dne 49642
mp 49200 49637 49643
intro 49644
mp 49195 4778 4778
intro 49646
intro 49647
mp 49202 4778 49648
intro 49649
dne 49650
mp 49195 49645 49651
intro 49652
mp 49203 4778 4778
intro 49654
intro 49655
mp 49205 4778 49656
intro 49657
dne 49658
mp 49203 49653 49659
intro 49660
mp 283 4778 4778
intro 49662
intro 49663
mp 49205 4778 49664
intro 49665
dne 49666
mp 283 49661 49667
intro 49668
mp 49206 49669 4778
mp 49237 4778 49670
intro 49671
gen 49672
mp 49208 49225 49673
intro 49674
dne 49675
gen 49676
gen 49677
gen 49678
gen 49679
mp 716 49192 49680
intro 49681
imp 699 49377
imp 17690 49683
all 49684
all 49685
imp 49686 89
all 49687
imp 49688 89
imp 318 49689
all 49690
= 25 17
imp 49692 89
all 49693
imp 49694 89
spec 49690 5 4778
spec 92 5 4778
mp 49695 49696 49697
intro 49698
imp 17315 49683
all 49700
all 49701
imp 49702 89
all 49703
imp 49704 89
imp 423 49705
imp 49690 49706
all 49707
imp 812 651
all 49709
all 49710
imp 49711 89
all 49712
imp 49713 89
imp 45363 49714
ind 49690
= 0 257
imp 49717 89
all 49718
imp 49719 89
imp 49720 89
imp 246 49721
imp 49722 89
imp 2748 49723
imp 812 49724
all 49725
all 49726
spec 49712 0 4778
mp 49727 49728 45377
intro 49729
intro 49730
mp 49715 49716 49731
mp 318 4778 4778
imp 748 535
imp 45239 49734
all 49735
all 49736
imp 49737 89
all 49738
imp 49739 89
imp 44286 89
all 49741
spec 45470 5 45483
imp 1163 49451
imp 868 49744
all 49745
all 49746
imp 49747 89
all 49748
imp 49749 89
* 561 364
s 49751
= 169 49752
imp 49753 89
all 49754
imp 49755 89
* 1 49752
+ 49757 17
= 5 49758
imp 49759 89
all 49760
imp 49761 89
imp 49762 89
imp 49756 49763
imp 49764 89
imp 49566 49451
imp 683 49766
all 49767
all 49768
imp 49769 89
imp 49765 49770
imp 49771 89
imp 49772 89
all 49773
= 216 364
imp 49775 89
all 49776
imp 49777 89
= 59 512
imp 49779 89
all 49780
imp 49781 89
imp 34791 49782
imp 283 49783
all 49784
* 563 512
s 49786
= 169 49787
imp 49788 89
all 49789
imp 49790 89
* 1 49787
+ 49792 17
= 5 49793
imp 49794 89
all 49795
imp 49796 89
imp 49797 89
imp 49791 49798
imp 49799 89
= 512 741
imp 49801 89
all 49802
imp 49803 89
imp 49804 89
imp 738 49805
imp 49806 89
= 112 741
imp 49808 89
all 49809
imp 49810 89
imp 49811 89
imp 738 49812
imp 49813 89
imp 49807 49814
imp 919 49815
all 49816
all 49817
imp 49818 89
imp 49800 49819
imp 49820 89
imp 49821 89
all 49822
imp 49823 89
imp 34791 49824
imp 49785 49825
imp 49778 49826
= 216 512
imp 49828 89
all 49829
imp 49830 89
= 59 519
imp 49832 89
all 49833
imp 49834 89
imp 318 49835
imp 283 49836
all 49837
= 5 48968
imp 49839 89
all 49840
imp 49841 89
imp 49842 89
imp 48967 49843
imp 49844 89
= 519 1156
imp 49846 89
all 49847
imp 49848 89
imp 49849 89
imp 1153 49850
imp 49851 89
= 112 1156
imp 49853 89
all 49854
imp 49855 89
imp 49856 89
imp 1153 49857
imp 49858 89
imp 49852 49859
imp 511 49860
all 49861
all 49862
imp 49863 89
imp 49845 49864
imp 49865 89
imp 49866 89
all 49867
imp 49868 89
imp 22455 49869
imp 49838 49870
imp 49831 49871
all 49872
= 690 521
imp 49874 89
all 49875
imp 49876 89
imp 49877 89
imp 518 49878
imp 49879 89
imp 49880 535
imp 511 49881
all 49882
all 49883
imp 49884 89
imp 507 49885
imp 49886 89
imp 49887 89
all 49888
imp 49889 89
imp 318 49890
imp 500 49891
imp 493 49892
all 49893
all 49894
spec 551 5 4778
spec 49895 112 49896
spec 49873 17 49897
spec 49827 1 49898
mp 359 49899 4778
= 8 519
imp 49901 89
all 49902
imp 49903 89
imp 49904 49782
imp 283 49905
spec 49906 1 4778
mp 283 49907 4778
= 25 364
imp 49909 89
all 49910
imp 49911 89
imp 22417 108
imp 49912 49913
spec 124 112 29870
spec 49914 364 49915
mp 363 49916 4778
mp 22413 49917 4778
mp 22455 49908 49918
intro 49919
intro 49920
gen 49921
mp 371 49900 49922
= 4473 127
imp 49924 89
all 49925
imp 49926 89
imp 39904 108
imp 45955 49928
spec 124 512 29870
spec 49929 112 49930
* 561 519
s 49932
= 7 49933
imp 49934 89
all 49935
imp 49936 89
* 1 49933
+ 49938 5
= 690 49939
imp 49940 89
all 49941
imp 49942 89
imp 49943 89
imp 49937 49944
imp 49945 89
= 8 690
imp 49947 89
all 49948
imp 49949 89
imp 49946 49950
= 8 739
imp 49952 89
all 49953
imp 49954 89
imp 748 49955
all 49956
= 8 1154
imp 49958 89
all 49959
imp 49960 89
imp 48956 49961
all 49962
all 49963
spec 556 512 4778
spec 49964 364 49965
spec 49957 17 49966
spec 49951 1 49967
mp 44286 49968 4778
mp 49904 49931 49969
mp 49927 49970 4778
mp 363 49923 49971
imp 1225 49814
imp 1095 49973
all 49974
all 49975
imp 49976 89
all 49977
imp 49978 89
spec 49977 1 4778
imp 33721 89
= 512 44341
imp 49982 89
all 49983
imp 49984 89
imp 49985 89
imp 44339 49986
imp 49987 89
= 127 44341
imp 49989 89
all 49990
imp 49991 89
imp 49992 89
imp 44339 49993
imp 49994 89
imp 49988 49995
imp 39914 49996
= 364 1156
imp 49998 89
all 49999
imp 50000 89
imp 50001 89
imp 1153 50002
imp 50003 89
imp 49852 50004
imp 45419 50005
all 50006
spec 50007 5 4778
spec 49997 1 50008
mp 683 50009 4778
* 222 1154
s 50011
= 7 50012
imp 50013 89
all 50014
imp 50015 89
* 1 50012
+ 50017 5
= 1216 50018
imp 50019 89
all 50020
imp 50021 89
imp 50022 89
imp 50016 50023
imp 50024 89
imp 50025 49988
imp 39914 50026
imp 1462 49852
imp 45419 50028
all 50029
spec 50030 5 4778
spec 50027 1 50031
mp 683 50032 4778
mp 1163 50033 4778
mp 49566 50010 50034
intro 50035
spec 45957 364 45958
spec 40435 364 40436
mp 868 50038 4778
mp 22438 50037 50039
mp 49981 50040 4778
mp 683 50036 50041
mp 49451 4778 50042
intro 50043
= 127 43342
imp 50045 89
all 50046
imp 50047 89
imp 50048 89
imp 43341 50049
imp 50050 89
* 864 739
s 50052
= 7 50053
imp 50054 89
all 50055
imp 50056 89
* 1 50053
+ 50058 5
= 1154 50059
imp 50060 89
all 50061
imp 50062 89
imp 50063 89
imp 50057 50064
imp 50065 89
* 1091 690
s 50067
= 7 50068
imp 50069 89
all 50070
imp 50071 89
* 1 50068
+ 50073 5
= 127 50074
imp 50075 89
all 50076
imp 50077 89
imp 50078 89
imp 50072 50079
imp 50080 89
= 562 50053
imp 50082 89
all 50083
imp 50084 89
+ 50058 127
= 1154 50086
imp 50087 89
all 50088
imp 50089 89
imp 50090 89
imp 50085 50091
imp 50092 89
* 1091 1154
s 50094
= 1374 50095
imp 50096 89
all 50097
imp 50098 89
* 1 50095
+ 50100 364
= 1216 50101
imp 50102 89
all 50103
imp 50104 89
imp 50105 89
imp 50099 50106
imp 50107 89
= 7 50095
imp 50109 89
all 50110
imp 50111 89
+ 50100 5
= 1216 50113
imp 50114 89
all 50115
imp 50116 89
imp 50117 89
imp 50112 50118
imp 50119 89
imp 50120 18633
imp 50108 50121
* 3314 1216
s 50123
= 169 50124
imp 50125 89
all 50126
imp 50127 89
* 1 50124
+ 50129 17
= 1453 50130
imp 50131 89
all 50132
imp 50133 89
imp 50134 89
imp 50128 50135
imp 50136 89
= 7 50124
imp 50138 89
all 50139
imp 50140 89
+ 50129 5
= 1453 50142
imp 50143 89
all 50144
imp 50145 89
imp 50146 89
imp 50141 50147
imp 50148 89
imp 50149 104
imp 50137 50150
all 50151
* 222 1453
s 50153
= 169 50154
imp 50155 89
all 50156
imp 50157 89
* 1 50154
+ 50159 17
= 2085 50160
imp 50161 89
all 50162
imp 50163 89
imp 50164 89
imp 50158 50165
imp 50166 89
= 7 50154
imp 50168 89
all 50169
imp 50170 89
+ 50159 5
= 2085 50172
imp 50173 89
all 50174
imp 50175 89
imp 50176 89
imp 50171 50177
imp 50178 89
imp 50179 104
imp 50167 50180
all 50181
all 50182
= 2402 462
imp 50184 89
all 50185
imp 50186 89
imp 50187 89
imp 460 50188
imp 50189 89
= 2402 617
imp 50191 89
all 50192
imp 50193 89
imp 50194 89
imp 616 50195
imp 50196 89
imp 50197 104
imp 50190 50198
all 50199
all 50200
all 50201
spec 630 739 4778
spec 50202 690 50203
spec 50183 364 50204
spec 50152 112 50205
spec 50122 1 50206
mp 50093 50207 4778
mp 50066 50208 4778
subst 50081 112 1 50209 4778
intro 50210
* 6 1154
s 50212
= 169 50213
imp 50214 89
all 50215
imp 50216 89
* 1 50213
+ 50218 17
= 1216 50219
imp 50220 89
all 50221
imp 50222 89
imp 50223 89
imp 50217 50224
imp 50225 89
= 1 512
refl 364
law 50228
subst 50227 364 5 33800 50229
subst 50226 5 364 50230 4778
mp 50066 50211 50231
subst 50051 364 5 33800 50232
mp 49451 4778 50233
intro 50234
mp 49981 50044 50235
intro 50236
dne 50237
intro 50238
intro 50239
gen 50240
gen 50241
mp 49747 49980 50242
intro 50243
intro 50244
mp 49769 4778 4778
intro 50246
intro 50247
mp 49771 4778 50248
intro 50249
dne 50250
mp 49769 50245 50251
intro 50252
mp 49765 4778 4778
intro 50254
intro 50255
mp 49771 4778 50256
intro 50257
dne 50258
mp 49765 50253 50259
intro 50260
mp 49772 50261 4778
mp 49979 4778 50262
intro 50263
gen 50264
mp 49774 49972 50265
intro 50266
dne 50267
mp 49750 4778 50268
intro 50269
gen 50270
mp 49742 49743 50271
intro 50272
dne 50273
mp 49740 4778 50274
intro 50275
gen 50276
mp 49688 49733 50277
intro 50278
dne 50279
intro 50280
spec 29869 17 29871
mp 102 50282 29873
mp 423 50283 4778
mp 318 50281 50284
intro 50285
intro 50286
gen 50287
mp 49708 49732 50288
mp 49691 49699 50289
intro 50290
intro 50291
intro 50292
gen 50293
gen 50294
gen 50295
gen 50296
mp 664 49682 50297
intro 50298
+ 470 5
= 50300 364
imp 50301 89
all 50302
imp 50303 89
imp 50304 89
imp 616 50305
imp 50306 89
+ 470 17
= 50308 364
imp 50309 89
all 50310
imp 50311 89
imp 50312 89
imp 460 50313
imp 50314 89
= 665 49752
imp 50316 89
all 50317
imp 50318 89
* 49752 1
+ 50320 112
= 50321 512
imp 50322 89
all 50323
imp 50324 89
imp 50325 89
imp 50319 50326
imp 50327 89
= 7 49752
imp 50329 89
all 50330
imp 50331 89
+ 50320 5
= 50333 512
imp 50334 89
all 50335
imp 50336 89
imp 50337 89
imp 50332 50338
imp 50339 89
imp 50340 18247
imp 50328 50341
* 49787 1
+ 50343 17
= 50344 519
imp 50345 89
all 50346
imp 50347 89
imp 50348 89
imp 49791 50349
imp 50350 89
= 7 49787
imp 50352 89
all 50353
imp 50354 89
+ 50343 5
= 50356 519
imp 50357 89
all 50358
imp 50359 89
imp 50360 89
imp 50355 50361
imp 50362 89
imp 50363 104
imp 50351 50364
all 50365
= 587 690
imp 50367 89
all 50368
imp 50369 89
imp 50370 89
imp 586 50371
imp 50372 89
= 228 690
imp 50374 89
all 50375
imp 50376 89
imp 50377 89
imp 226 50378
imp 50379 89
imp 50380 104
imp 50373 50381
all 50382
all 50383
spec 606 127 4778
spec 50384 241 50385
spec 50366 5 50386
spec 50342 1 50387
+ 49757 5
= 512 50389
imp 50390 89
all 50391
imp 50392 89
imp 50393 89
imp 50332 50394
imp 50395 89
imp 50396 50340
* 514 1
+ 50398 5
= 50399 519
imp 50400 89
all 50401
imp 50402 89
imp 50403 89
imp 518 50404
imp 50405 89
imp 528 50406
all 50407
= 248 690
imp 50409 89
all 50410
imp 50411 89
imp 50412 89
imp 246 50413
imp 50414 89
imp 45292 50415
all 50416
all 50417
spec 611 127 4778
spec 50418 112 50419
spec 50408 17 50420
spec 50397 5 50421
mp 469 50422 4778
mp 50315 50388 50423
spec 50397 1 50421
mp 624 50425 4778
mp 50307 50424 50426
intro 50427
intro 50428
gen 50429
gen 50430
gen 50431
gen 50432
gen 50433
mp 631 50299 50434
intro 50435
mp 246 4778 4778
intro 50437
intro 50438
mp 263 4778 50439
intro 50440
dne 50441
mp 246 4778 50442
mp 261 4778 4778
intro 50444
intro 50445
mp 263 4778 50446
intro 50447
dne 50448
spec 50310 1 4778
* 428 5
+ 50451 17
= 50452 1
= 1 364
refl 127
law 50455
subst 50454 127 257 4778 50456
= 50452 42
= 470 461
spec 66 242 4778
spec 50459 1 50460
refl 248
law 50462
subst 50458 247 256 50461 50463
subst 50453 257 127 50457 50464
mp 249 50450 50465
intro 50466
mp 50312 4778 50467
intro 50468
gen 50469
mp 260 50449 50470
intro 50471
dne 50472
mp 252 50443 50473
intro 50474
intro 50475
gen 50476
gen 50477
gen 50478
gen 50479
mp 612 50436 50480
intro 50481
imp 573 89
all 50483
+ 568 17
= 569 50485
= 20424 21038
= 127 112
imp 50487 50488
= 12605 13
imp 50490 34356
all 50491
spec 46 112 4778
spec 50492 17 50493
spec 50489 568 50494
+ 48321 127
= 50496 1
* 563 1
+ 50498 112
+ 48321 112
= 50499 50500
+ 939 112
= 50502 512
+ 50498 127
= 50504 512
imp 50505 204
imp 50503 50506
imp 16317 50507
= 1374 1091
imp 50509 89
all 50510
imp 50511 89
+ 23840 127
= 50513 519
* 864 1
+ 50515 364
= 50516 519
imp 50517 204
imp 50514 50518
imp 50512 50519
all 50520
= 1619 3314
imp 50522 89
all 50523
imp 50524 89
+ 23855 364
= 50526 690
* 1091 1
+ 50528 17
= 50529 690
imp 50530 204
imp 50527 50531
imp 50525 50532
all 50533
all 50534
+ 48054 112
= 50536 739
* 3314 1
+ 50538 17
= 50539 739
imp 50540 204
imp 50537 50541
imp 7850 50542
all 50543
all 50544
all 50545
= 569 1154
= 572 1154
imp 50548 204
imp 50547 50549
imp 567 50550
all 50551
all 50552
all 50553
all 50554
spec 581 364 4778
spec 50555 127 50556
spec 50546 17 50557
spec 50535 112 50558
spec 50521 1 50559
spec 50508 5 50560
mp 17402 50561 4778
mp 573 50562 4778
mp 570 50563 4778
mp 108 40430 50564
= 1374 864
imp 50566 89
all 50567
imp 50568 89
= 50496 512
= 50499 512
imp 50571 318
imp 50570 50572
imp 50569 50573
= 1619 1091
imp 50575 89
all 50576
imp 50577 89
+ 23840 364
= 50579 519
+ 50515 127
= 50581 519
imp 50582 204
imp 50580 50583
imp 50578 50584
all 50585
= 2078 3314
imp 50587 89
all 50588
imp 50589 89
+ 23855 512
= 50591 690
imp 50592 50531
imp 50590 50593
all 50594
all 50595
spec 50546 112 50557
spec 50596 17 50597
spec 50586 5 50598
spec 50574 1 50599
mp 567 50600 4778
mp 570 50601 4778
mp 573 50602 4778
mp 204 50565 50603
subst 18703 5 1 50604 18705
subst 18248 1 5 50605 18268
refl 50485
law 50607
subst 50501 5 1 50606 50608
= 1 50502
refl 572
law 50611
subst 50610 572 364 4778 50612
subst 40471 572 50485 50609 50613
subst 50497 364 50485 50614 4778
mp 50486 50495 50615
mp 18567 4778 50616
intro 50617
gen 50618
mp 50484 4778 50619
intro 50620
dne 50621
mp 37 4778 50622
intro 50623
gen 50624
mp 590 4778 50625
intro 50626
dne 50627
intro 50628
mp 598 4778 4778
intro 50630
intro 50631
mp 600 4778 50632
intro 50633
dne 50634
mp 598 50629 50635
intro 50636
mp 226 4778 4778
intro 50638
intro 50639
mp 600 4778 50640
intro 50641
dne 50642
mp 226 50637 50643
intro 50644
mp 601 50645 4778
intro 50646
mp 591 4778 4778
intro 50648
intro 50649
mp 593 4778 50650
intro 50651
dne 50652
mp 591 50647 50653
intro 50654
mp 586 4778 4778
intro 50656
intro 50657
mp 593 4778 50658
intro 50659
dne 50660
mp 586 50655 50661
intro 50662
mp 594 50663 4778
intro 50664
intro 50665
gen 50666
gen 50667
gen 50668
gen 50669
mp 607 50482 50670
intro 50671
s 50496
+ 50673 1
= 50674 50496
imp 50675 89
all 50676
imp 50677 89
spec 181 569 4778
+ 50502 1
= 50680 50496
imp 50681 89
all 50682
imp 50683 89
= 50674 50502
imp 50685 89
all 50686
imp 50687 89
+ 48646 364
s 50689
+ 50690 1
+ 46507 127
= 50691 50692
imp 50693 89
all 50694
imp 50695 89
+ 50692 1
= 50697 5
imp 50698 89
all 50699
imp 50700 89
= 50691 5
imp 50702 89
all 50703
imp 50704 89
imp 50701 50705
imp 50696 50706
* 1091 127
+ 50708 512
s 50709
+ 50710 1
= 50711 17
imp 50712 89
all 50713
imp 50714 89
= 50711 5
imp 50716 89
all 50717
imp 50718 89
imp 108 50719
imp 50715 50720
all 50721
s 569
spec 125 50723 4778
spec 50722 572 50724
spec 50707 569 50725
+ 48321 563
+ 50727 1
= 50728 50502
imp 50729 89
all 50730
imp 50731 89
= 50674 50727
imp 50733 89
all 50734
imp 50735 89
+ 48646 864
= 50691 50737
imp 50738 89
all 50739
imp 50740 89
+ 50737 1
= 50742 5
imp 50743 89
all 50744
imp 50745 89
imp 50746 50705
imp 50741 50747
+ 568 561
spec 50722 50749 50724
spec 50748 572 50750
+ 48321 561
+ 50752 1
= 50753 50727
imp 50754 89
all 50755
imp 50756 89
= 50674 50752
imp 50758 89
all 50759
imp 50760 89
+ 48646 563
= 50691 50762
imp 50763 89
all 50764
imp 50765 89
+ 50762 1
= 50767 5
imp 50768 89
all 50769
imp 50770 89
imp 50771 50705
imp 50766 50772
+ 568 222
spec 50722 50774 50724
spec 50773 50749 50775
= 50723 50774
= 50673 1
imp 50778 50705
spec 110 50723 4778
spec 50779 50774 50780
= 1 50752
addS 568 112
law 50783
refl 50774
law 50785
subst 50782 50774 50723 50784 50786
mp 50777 50781 50787
mp 50761 50776 50788
+ 48321 1
= 50790 48321
imp 50791 89
all 50792
imp 50793 89
+ 48646 1
= 50795 48646
imp 50796 89
all 50797
imp 50798 89
+ 48646 5
= 50767 50800
imp 50801 89
all 50802
imp 50803 89
imp 18960 50804
imp 50799 50805
+ 50708 1
= 50807 50708
imp 50808 89
all 50809
imp 50810 89
+ 50708 17
+ 50812 1
+ 50708 5
= 50813 50814
imp 50815 89
all 50816
imp 50817 89
imp 108 50818
imp 50811 50819
all 50820
+ 47724 1
= 50822 112
imp 50823 89
all 50824
imp 50825 89
+ 47724 17
+ 50827 1
= 50828 135
imp 50829 89
all 50830
imp 50831 89
imp 108 50832
imp 50826 50833
all 50834
all 50835
spec 144 568 4778
spec 50836 568 50837
spec 50821 222 50838
spec 50806 561 50839
spec 92 568 4778
mp 50794 50840 50841
mp 567 50842 4778
mp 50757 50789 50843
mp 50736 50751 50844
+ 939 1
= 50846 50502
imp 50847 89
all 50848
imp 50849 89
= 50728 939
imp 50851 89
all 50852
imp 50853 89
= 50742 46507
imp 50855 89
all 50856
imp 50857 89
= 46508 5
imp 50859 89
all 50860
imp 50861 89
imp 50862 50746
imp 50858 50863
+ 50708 1091
+ 50865 1
= 50866 17
imp 50867 89
all 50868
imp 50869 89
= 50866 5
imp 50871 89
all 50872
imp 50873 89
imp 108 50874
imp 50870 50875
all 50876
spec 125 50749 4778
spec 50877 571 50878
spec 50864 572 50879
* 563 168
+ 50881 1
= 50882 939
imp 50883 89
all 50884
imp 50885 89
= 50728 50881
imp 50887 89
all 50888
imp 50889 89
* 864 222
= 50742 50891
imp 50892 89
all 50893
imp 50894 89
+ 50891 1
= 50896 5
imp 50897 89
all 50898
imp 50899 89
imp 50900 50746
imp 50895 50901
* 561 6
spec 50877 50903 50878
spec 50902 571 50904
= 50749 50903
= 50727 1
imp 50907 50746
spec 110 50749 4778
spec 50908 50903 50909
= 1 50881
mulS 561 5
law 50912
refl 50903
law 50914
subst 50911 50903 50749 50913 50915
mp 50906 50910 50916
mp 50890 50905 50917
= 50896 23840
imp 50919 89
all 50920
imp 50921 89
imp 16701 50922
imp 9407 50923
= 46517 23855
imp 50925 89
all 50926
imp 50927 89
imp 108 50928
imp 12741 50929
all 50930
* 3314 17
+ 50932 1
= 50933 148
imp 50934 89
all 50935
imp 50936 89
imp 108 50937
imp 12756 50938
all 50939
all 50940
spec 157 561 4778
spec 50941 561 50942
spec 50931 6 50943
spec 50924 1 50944
mp 9291 50945 12772
mp 186 50946 4778
mp 50886 50918 50947
mp 50854 50880 50948
= 572 572
spec 50848 17 4778
mp 50950 50951 50612
intro 50952
mp 50850 50949 50953
mp 50732 50845 50954
mp 50688 50726 50955
= 572 569
= 50502 1
imp 50958 50701
spec 110 572 4778
spec 50959 569 50960
= 1 50496
refl 569
law 50963
subst 50962 569 364 4778 50964
subst 50958 364 569 50965 4778
mp 50957 50961 50966
mp 50684 50956 50967
mp 50678 50679 50968
intro 50969
mp 186 50970 48936
intro 50971
dne 50972
intro 50973
intro 50974
intro 50975
gen 50976
gen 50977
gen 50978
gen 50979
gen 50980
gen 50981
mp 582 50672 50982
intro 50983
imp 18248 89
spec 210 1 4778
spec 209 5 50986
imp 326 318
spec 206 5 4778
spec 50988 1 50989
mp 200 50990 4778
mp 204 50987 50991
subst 18248 1 5 4778 18268
mp 104 27254 50993
mp 108 4778 50994
intro 50995
mp 50985 50992 50996
intro 50997
gen 50998
gen 50999
mp 560 50984 51000
intro 51001
+ 5 256
= 51003 127
spec 49910 256 4778
* 5 428
+ 17 51006
= 51007 1
spec 28546 256 28547
subst 51008 257 127 50457 51009
mp 51004 51005 51010
intro 51011
mp 49912 4778 51012
intro 51013
gen 51014
mp 260 50449 51015
intro 51016
dne 51017
intro 51018
gen 51019
gen 51020
gen 51021
gen 51022
mp 557 51002 51023
intro 51024
* 6 364
s 51026
* 51027 1
* 49752 17
s 51029
= 51028 51030
imp 51031 89
all 51032
imp 51033 89
imp 15828 51034
all 51035
imp 51036 89
all 51037
imp 204 368
imp 283 51039
all 51040
* 6 512
s 51042
* 51043 1
* 44273 17
s 51045
= 51044 51046
imp 51047 89
all 51048
imp 51049 89
imp 423 51050
all 51051
imp 51052 89
all 51053
imp 51054 89
imp 51041 51055
imp 359 51056
spec 442 17 4778
spec 51057 5 51058
mp 493 51059 4778
mp 500 51060 4778
+ 49757 112
= 5 51062
imp 51063 89
all 51064
imp 51065 89
imp 51066 89
imp 50319 51067
imp 51068 89
imp 699 49451
imp 683 51070
all 51071
all 51072
imp 51073 89
imp 51069 51074
imp 51075 89
imp 51076 89
all 51077
imp 51078 89
s 50451
* 427 364
+ 51081 17
* 51080 51082
+ 364 51083
= 51084 462
imp 51085 89
all 51086
imp 51087 89
imp 51088 89
imp 460 51089
imp 51090 89
* 49787 112
s 51092
* 49786 519
+ 51094 127
* 51093 51095
+ 519 51096
= 51097 521
imp 51098 89
all 51099
imp 51100 89
imp 51101 89
imp 518 51102
imp 51103 89
imp 528 51104
imp 511 51105
all 51106
all 51107
imp 51108 89
imp 51091 51109
imp 51110 89
s 247
* 241 127
+ 51113 5
* 51112 51114
+ 127 51115
spec 51077 51116 4778
= 25 427
imp 51118 89
all 51119
imp 51120 89
imp 121 40434
spec 175 5 4778
spec 51122 241 51123
= 128 427
imp 51125 89
all 51126
imp 51127 89
= 25 127
imp 51129 89
all 51130
imp 51131 89
= 113 364
imp 51133 89
all 51134
imp 51135 89
imp 22417 121
imp 51136 51137
spec 22458 112 22459
spec 51138 241 51139
mp 51132 51140 4778
+ 20342 1
= 51142 427
imp 51143 89
all 51144
imp 51145 89
= 128 20342
imp 51147 89
all 51148
imp 51149 89
= 12604 40931
imp 51151 89
all 51152
imp 51153 89
+ 40931 1
= 51155 5
imp 51156 89
all 51157
imp 51158 89
imp 51159 22417
imp 51154 51160
spec 22447 20340 22448
spec 51161 241 51162
= 112 20340
imp 18633 22417
spec 110 112 4778
spec 51165 20340 51166
= 1 20342
refl 20340
law 51169
subst 51168 20340 112 20348 51170
mp 51164 51167 51171
mp 51150 51163 51172
= 128 127
imp 51174 89
all 51175
imp 51176 89
= 216 222
imp 51178 89
all 51179
imp 51180 89
= 216 561
imp 51182 89
all 51183
imp 51184 89
= 51155 568
imp 51186 89
all 51187
imp 51188 89
imp 22417 51189
imp 51185 51190
= 216 563
imp 51192 89
all 51193
imp 51194 89
+ 26040 1
= 51196 939
imp 51197 89
all 51198
imp 51199 89
imp 108 51200
imp 51195 51201
all 51202
= 51196 148
imp 51204 89
all 51205
imp 51206 89
imp 108 51207
imp 493 51208
all 51209
all 51210
spec 157 51 4778
spec 51211 168 51212
spec 51203 112 51213
spec 51191 112 51214
spec 220 17 4778
mp 51181 51215 51216
spec 92 112 4778
mp 51177 51217 51218
mp 51146 51173 51219
mp 51128 51141 51220
mp 51121 51124 51221
mp 460 4778 51222
* 1 51114
+ 51224 127
* 51225 242
+ 51226 5
= 51116 51227
spec 51086 51225 4778
s 470
* 51230 51082
+ 364 51231
* 1 51082
+ 51233 364
* 51234 428
+ 51235 17
= 51232 51236
s 50320
* 49751 512
+ 51239 5
* 51238 51240
+ 512 51241
* 1 51240
+ 51243 512
* 51244 49752
+ 51245 5
= 51242 51246
all 51247
s 50343
* 49786 17
+ 51250 5
* 51249 51251
+ 17 51252
* 1 51251
+ 51254 17
* 51255 49787
+ 51256 5
= 51253 51257
all 51258
all 51259
spec 455 241 4778
spec 51260 127 51261
spec 51248 5 51262
spec 51237 1 51263
mp 51228 51229 51264
intro 51265
mp 51088 51223 51266
intro 51267
mp 51091 4778 51268
= 50398 51096
imp 51270 89
all 51271
imp 51272 89
* 45727 1
= 51274 5
imp 51275 89
all 51276
imp 51277 89
= 41065 48968
imp 51279 89
all 51280
imp 51281 89
imp 51282 89
imp 48967 51283
imp 51284 89
imp 51278 51285
imp 48975 51286
+ 51239 112
* 51030 51288
= 169 48977
imp 51290 89
all 51291
imp 51292 89
+ 48982 17
= 739 51294
imp 51295 89
all 51296
imp 51297 89
imp 51298 89
imp 51293 51299
imp 51300 89
* 48977 1
= 51302 5
imp 51303 89
all 51304
imp 51305 89
= 45889 51294
imp 51307 89
all 51308
imp 51309 89
imp 51310 89
imp 51293 51311
imp 51312 89
imp 51306 51313
imp 51301 51314
all 51315
= 169 49574
imp 51317 89
all 51318
imp 51319 89
+ 49579 17
= 1154 51321
imp 51322 89
all 51323
imp 51324 89
imp 51325 89
imp 51320 51326
imp 51327 89
* 49574 1
= 51329 5
imp 51330 89
all 51331
imp 51332 89
= 45896 51321
imp 51334 89
all 51335
imp 51336 89
imp 51337 89
imp 51320 51338
imp 51339 89
imp 51333 51340
imp 51328 51341
all 51342
all 51343
= 1216 462
imp 51345 89
all 51346
imp 51347 89
imp 51348 89
imp 460 51349
imp 51350 89
= 44545 462
imp 51352 89
all 51353
imp 51354 89
imp 51355 89
imp 460 51356
imp 51357 89
imp 474 51358
imp 51351 51359
all 51360
all 51361
all 51362
spec 488 512 4778
spec 51363 364 51364
spec 51344 5 51365
spec 51316 1 51366
spec 51287 51289 51367
mp 528 51368 4778
= 50398 51093
imp 51370 89
all 51371
imp 51372 89
* 864 519
s 51374
* 51375 127
s 51376
= 51274 51377
imp 51378 89
all 51379
imp 51380 89
* 51377 5
= 51274 51382
imp 51383 89
all 51384
imp 51385 89
imp 51381 51386
= 51302 17
imp 51388 89
all 51389
imp 51390 89
= 51302 69
imp 51392 89
all 51393
imp 51394 89
imp 51391 51395
all 51396
spec 303 51027 4778
spec 51397 51030 51398
spec 51387 51288 51399
* 6 519
s 51401
* 51402 1
= 51403 51377
imp 51404 89
all 51405
imp 51406 89
imp 2021 51407
spec 51408 5 4778
mp 511 51409 4778
mp 51373 51400 51410
mp 51273 51369 51411
intro 51412
intro 51413
gen 51414
gen 51415
mp 51108 51269 51416
intro 51417
mp 51111 51117 51418
intro 51419
mp 51079 4778 51420
intro 51421
gen 51422
mp 51038 51061 51423
intro 51424
dne 51425
intro 51426
intro 51427
intro 51428
gen 51429
gen 51430
gen 51431
gen 51432
mp 552 51025 51433
intro 51434
mp 460 4778 4778
intro 51436
intro 51437
mp 468 4778 51438
intro 51439
dne 51440
mp 460 4778 51441
mp 466 4778 4778
intro 51443
intro 51444
mp 468 4778 51445
intro 51446
dne 51447
= 1168 51062
imp 51449 89
all 51450
imp 51451 89
= 50320 17
imp 51453 89
all 51454
+ 519 112
+ 49792 127
= 51456 51457
imp 51458 89
all 51459
imp 51460 89
* 8 49752
+ 51462 112
= 1168 51463
spec 51459 8 4778
* 18 49787
+ 51466 127
= 21038 51467
* 5 49752
+ 51469 112
= 1 519
refl 512
law 51472
subst 51471 512 51470 4778 51473
* 17 49787
+ 51475 127
+ 51476 1
= 51477 51467
* 49787 5
= 1 51479
refl 50320
law 51481
subst 51480 50320 17 4778 51482
subst 20125 17 50320 51483 20160
+ 51476 51479
= 51485 1
* 127 364
* 1 51487
* 5 51487
+ 1054 112
+ 51489 51490
+ 5 51491
+ 41128 51492
+ 51488 51493
+ 1 51494
= 1 51467
= 51467 1
+ 51489 1054
+ 5 51498
+ 41128 51499
+ 51488 51500
+ 1 51501
+ 51502 112
* 364 512
* 5 51504
* 17 51504
+ 51506 48144
+ 17 51507
+ 813 51508
+ 51505 51509
+ 5 51510
+ 51511 127
= 51512 1
+ 51501 112
+ 1 51514
+ 51510 127
+ 5 51516
= 51517 8
= 51516 1
+ 51500 112
+ 51488 51520
+ 51509 127
+ 51505 51522
+ 51505 1
= 51523 51524
= 51522 1
+ 51499 112
+ 41128 51527
+ 51508 127
+ 813 51529
+ 813 1
= 51530 51531
= 51529 1
+ 51498 112
+ 5 51534
+ 51507 127
+ 17 51536
= 51537 25
+ 51507 1
+ 48144 1
+ 51506 51540
= 51539 51541
* 512 519
* 112 51543
+ 51544 5
+ 51545 1
+ 51544 8
= 51546 51547
all 51548
spec 23 51489 4778
spec 51549 1054 51550
spec 51542 112 51551
refl 51535
law 51553
subst 51538 51534 51491 51552 51554
+ 51508 1
+ 17 51539
= 51556 51557
spec 28634 51498 28635
spec 51558 112 51559
subst 51533 51535 51492 51555 51560
refl 51528
law 51562
subst 51532 51527 51492 51561 51563
+ 51509 1
+ 813 51556
= 51565 51566
* 17 519
+ 51568 5
+ 51569 1
+ 51568 8
= 51570 51571
all 51572
spec 23 41128 4778
spec 51573 51499 51574
spec 51567 112 51575
subst 51526 51528 51493 51564 51576
refl 51521
law 51578
subst 51525 51520 51493 51577 51579
+ 51510 1
+ 51505 51565
= 51581 51582
* 17 51543
+ 51584 5
+ 51585 1
+ 51584 8
= 51586 51587
all 51588
spec 23 51488 4778
spec 51589 51500 51590
spec 51583 112 51591
subst 51519 51521 51494 51580 51592
refl 51515
law 51594
subst 51518 51514 51494 51593 51595
+ 51511 1
+ 5 51581
= 51597 51598
spec 23 1 4778
spec 22 51501 51600
spec 51599 112 51601
subst 51513 51515 51495 51596 51602
= 51467 20424
= 51466 1
+ 51487 364
+ 51 51606
* 13 51607
+ 5 17
+ 51504 512
+ 51 51610
* 51609 51611
= 51612 1
+ 51488 41128
+ 1 51614
+ 51615 51499
+ 51505 813
+ 5 51617
+ 51618 51508
= 51619 1
+ 51614 51499
+ 1 51621
+ 51617 51508
+ 5 51623
= 51624 8
+ 51617 1
+ 51505 51531
= 51626 51627
spec 51589 41128 51590
spec 51628 51499 51629
refl 51622
law 51631
subst 51625 51621 51501 51630 51632
+ 51618 1
+ 5 51626
= 51634 51635
spec 22 51614 51600
spec 51636 51499 51637
subst 51620 51622 51502 51633 51638
* 1 51607
* 5 51607
+ 51640 51641
* 5 51611
* 17 51611
+ 51643 51644
= 51645 1
+ 51615 51641
+ 51618 51644
= 51648 51634
= 51644 1
* 5 51606
+ 28457 51651
* 17 51610
+ 25464 51653
= 51654 1
+ 5 51651
+ 17 51653
= 51657 25
+ 51504 1
* 17 51659
+ 51506 70
= 51660 51661
spec 28478 51487 28479
spec 51662 364 51663
refl 51656
law 51665
subst 51658 51651 51498 51664 51666
+ 1 51653
= 51654 51668
refl 51652
law 51670
subst 51669 28457 5 28462 51671
subst 51655 51656 51499 51667 51672
spec 28474 51606 28480
subst 51650 51652 51499 51673 51674
refl 51647
law 51676
subst 51649 51641 51499 51675 51677
+ 1 51644
= 51645 51679
= 51643 1
* 1 51606
+ 52 51682
* 5 51610
+ 28457 51684
= 51685 1
+ 1 51682
+ 5 51684
= 51688 8
* 5 51659
+ 51505 59
= 51690 51691
spec 74 1 4778
spec 73 51487 51693
spec 51692 364 51694
refl 51687
law 51696
subst 51689 51682 51614 51695 51697
+ 1 51684
= 51685 51699
spec 53 1 4778
refl 51683
law 51702
subst 51700 52 1 51701 51703
subst 51686 51687 51615 51698 51704
* 5 216
+ 28457 59
= 51706 51707
spec 73 51 51693
spec 51708 51606 51709
subst 51681 51683 51615 51705 51710
refl 51642
law 51712
subst 51680 51640 51615 51711 51713
subst 51646 51647 51616 51678 51714
* 51609 1
+ 59 70
= 51716 51717
spec 80 1 4778
spec 79 5 51719
spec 51718 51607 51720
subst 51613 51642 51616 51715 51721
subst 51613 51616 51502 51639 51722
* 13 49752
* 51609 49787
= 51725 51716
= 49787 1
+ 51606 51
+ 51610 51
= 51729 1
+ 51487 12551
+ 51504 216
+ 51 51659
= 51732 51733
+ 51543 8
+ 51543 1
+ 5 51736
= 51735 51737
all 51738
spec 34 51487 4778
spec 51739 51 51740
spec 51734 364 51741
+ 51487 12609
+ 51504 22049
= 51744 51659
refl 51743
law 51746
subst 51745 12609 12551 43113 51747
+ 51610 1
+ 51504 4478
= 51749 51750
+ 51543 5
+ 51752 1
= 51753 51735
all 51754
spec 23 51487 4778
spec 51755 364 51756
spec 51751 51 51757
subst 51730 51743 51731 51748 51758
subst 51730 51731 51607 51742 51759
s 51606
= 1 51729
+ 51606 0
s 51763
+ 51610 0
s 51765
= 51766 193
add0 51606
law 51768
refl 51764
law 51770
subst 51767 51763 51606 51769 51771
addS 51606 0
law 51773
subst 51730 51764 51761 51772 51774
refl 51728
law 51776
subst 51762 51728 51761 51775 51777
= 49787 193
= 49786 1
* 12548 364
* 12551 512
= 51782 1
+ 364 51487
spec 42645 51487 42646
+ 40931 51487
+ 40929 51504
+ 1 51504
= 51787 51788
refl 51786
law 51790
subst 51789 40931 364 42603 51791
* 12551 1
+ 55 20305
= 51793 51794
spec 20391 127 20392
spec 51795 364 51796
subst 51783 51786 51784 51792 51797
subst 51783 51784 51606 51785 51798
= 49786 42802
refl 49751
law 51801
subst 51800 561 12548 12628 51802
subst 51780 51781 51606 51799 51803
refl 49752
law 51805
subst 51779 49751 51606 51804 51806
subst 51727 51761 51728 51778 51807
subst 51727 51728 51607 51760 51808
refl 51724
law 51810
subst 51726 49752 51607 51809 51811
= 51466 49792
spec 28546 1 28547
refl 51462
law 51815
subst 51813 8 13 51814 51816
subst 51605 51724 51608 51812 51817
subst 51605 51608 51502 51723 51818
refl 51463
law 51820
subst 51604 51462 51502 51819 51821
subst 51497 51503 51495 51603 51822
subst 51496 51463 51495 51823 51821
+ 51492 51615
+ 48144 127
+ 51506 51826
+ 17 51827
+ 51828 51618
= 51829 1
+ 41128 51491
+ 51488 51831
+ 1 51832
+ 5 51833
+ 813 51827
+ 51505 51835
+ 5 51836
+ 17 51837
= 51838 1
+ 5 51832
+ 1 51840
+ 17 51836
+ 5 51842
= 51843 8
= 51842 1
+ 5 51831
+ 51488 51846
+ 17 51835
+ 51505 51848
= 51849 51524
+ 17 51531
+ 813 25
= 51851 51852
spec 28558 41128 28559
spec 51853 51491 51854
refl 51847
law 51856
subst 51850 51846 51493 51855 51857
+ 17 51524
+ 51505 25
= 51859 51860
spec 28558 51488 28559
spec 51861 51831 51862
subst 51845 51847 51494 51858 51863
refl 51841
law 51865
subst 51844 51840 51494 51864 51866
spec 28558 1 28559
spec 32 51832 51868
subst 51839 51841 51495 51867 51869
+ 51491 51615
+ 5 51871
+ 51827 51618
+ 17 51873
= 51874 25
= 51873 1
+ 41128 51490
+ 51488 51877
+ 1 51878
+ 51489 51879
+ 813 51826
+ 51505 51881
+ 5 51882
+ 51506 51883
= 51884 1
+ 51489 51878
+ 1 51886
+ 51506 51882
+ 5 51888
= 51889 8
= 51888 1
+ 51489 51877
+ 51488 51892
+ 51506 51881
+ 51505 51894
= 51895 51524
+ 51506 51531
+ 51506 1
+ 813 51898
= 51897 51899
+ 51544 1
+ 5 51901
= 51547 51902
all 51903
spec 34 51489 4778
spec 51904 41128 51905
spec 51900 51490 51906
refl 51893
law 51908
subst 51896 51892 51831 51907 51909
+ 51506 51524
+ 51505 51898
= 51911 51912
spec 51904 51488 51905
spec 51913 51877 51914
subst 51891 51893 51832 51910 51915
refl 51887
law 51917
subst 51890 51886 51832 51916 51918
+ 51506 8
+ 5 51898
= 51920 51921
spec 51904 1 51905
spec 51922 51878 51923
subst 51885 51887 51833 51919 51924
+ 51490 51615
+ 51489 51926
+ 51826 51618
+ 51506 51928
= 51929 51898
= 51928 1
+ 41128 112
+ 51488 51932
+ 1 51933
+ 1054 51934
+ 813 127
+ 51505 51936
+ 5 51937
+ 48144 51938
= 51939 1
+ 1054 51933
+ 1 51941
+ 48144 51937
+ 5 51943
= 51944 8
= 51943 1
+ 1054 51932
+ 51488 51947
+ 48144 51936
+ 51505 51949
= 51950 51524
+ 48144 51531
+ 813 51540
= 51952 51953
+ 46793 8
+ 46793 1
+ 5 51956
= 51955 51957
all 51958
spec 34 1054 4778
spec 51959 41128 51960
spec 51954 112 51961
refl 51948
law 51963
subst 51951 51947 51877 51962 51964
+ 48144 51524
+ 51505 51540
= 51966 51967
spec 51959 51488 51960
spec 51968 51932 51969
subst 51946 51948 51878 51965 51970
refl 51942
law 51972
subst 51945 51941 51878 51971 51973
+ 48144 8
+ 5 51540
= 51975 51976
spec 51959 1 51960
spec 51977 51933 51978
subst 51940 51942 51879 51974 51979
+ 112 51615
+ 1054 51981
+ 127 51618
+ 48144 51983
= 51984 51540
= 51983 1
+ 112 51614
+ 1 51987
+ 127 51617
+ 5 51989
= 51990 8
= 51989 1
+ 112 41128
+ 51488 51993
+ 127 813
+ 51505 51995
= 51996 51524
spec 20425 41128 20426
refl 51994
law 51999
subst 51997 51993 51932 51998 52000
+ 127 51524
+ 51505 128
= 52002 52003
spec 20220 51488 20221
spec 52004 41128 52005
subst 51992 51994 51933 52001 52006
refl 51988
law 52008
subst 51991 51987 51933 52007 52009
spec 20220 1 20221
spec 21101 51614 52011
subst 51986 51988 51934 52010 52012
refl 51982
law 52014
subst 51985 51981 51934 52013 52015
+ 51826 1
+ 48144 128
= 52017 52018
+ 46793 5
+ 52020 1
= 52021 51955
all 52022
spec 23 1054 4778
spec 52023 112 52024
spec 52019 51615 52025
subst 51931 51982 51935 52016 52026
subst 51931 51935 51879 51980 52027
refl 51927
law 52029
subst 51930 51926 51879 52028 52030
+ 51827 1
+ 51506 52017
= 52032 52033
spec 51549 51490 51550
spec 52034 51615 52035
subst 51876 51927 51880 52031 52036
subst 51876 51880 51833 51925 52037
refl 51872
law 52039
subst 51875 51871 51833 52038 52040
+ 51828 1
+ 17 52032
= 52042 52043
spec 28634 51491 28635
spec 52044 51615 52045
subst 51830 51872 51834 52041 52046
subst 51830 51834 51495 51870 52047
+ 51492 50320
+ 51828 51479
= 52050 52042
= 51479 1
* 51607 1
* 51611 5
= 52054 1
* 51606 1
+ 55 52056
* 51610 5
+ 794 52058
= 52059 1
+ 1 52056
+ 5 52058
= 52062 8
= 52058 1
* 51487 1
+ 52065 20305
* 51504 5
* 512 5
+ 52067 52068
= 52069 1
+ 51488 20305
+ 51505 52068
= 52072 51524
* 512 1
= 52074 42802
spec 66 364 4778
spec 52075 1 52076
refl 52071
law 52078
subst 52073 20305 41128 52077 52079
+ 1 52068
= 52069 52081
= 52067 1
* 127 41128
* 364 813
= 52085 1
* 42763 364
* 1054 1
* 5 20305
= 52088 52089
spec 86 1 4778
spec 85 127 52091
spec 52090 364 52092
* 20300 364
* 20304 512
= 52095 42802
= 20305 41128
spec 66 127 4778
spec 52097 1 52098
refl 52094
law 52100
subst 52096 20300 42763 52099 52101
= 1 52095
* 20304 1
* 364 59
= 52104 52105
* 52068 1
* 512 59
= 52107 52108
all 52109
spec 86 127 4778
spec 52110 1 52111
spec 52106 364 52112
subst 52103 52094 52084 52113 52101
subst 52086 52094 52087 52102 52114
subst 52086 52087 51488 52093 52115
* 127 20305
* 364 52068
= 52118 20305
refl 52117
law 52120
subst 52119 20305 41128 52077 52121
* 51504 1
* 364 52074
= 52123 52124
spec 52110 364 52111
spec 52125 1 52126
subst 52083 52117 52084 52122 52127
subst 52083 52084 51488 52116 52128
refl 52066
law 52130
subst 52082 52065 51488 52129 52131
subst 52070 52071 51614 52080 52132
* 51610 1
+ 52123 52074
= 52134 52135
* 51752 1
* 51543 1
+ 52138 59
= 52137 52139
all 52140
spec 80 51487 4778
spec 52141 364 52142
spec 52136 1 52143
subst 52064 52066 51614 52133 52144
refl 52061
law 52146
subst 52063 52056 51614 52145 52147
+ 1 52058
= 52059 52149
spec 56 1 4778
refl 52057
law 52152
subst 52150 55 1 52151 52153
subst 52060 52061 51615 52148 52154
* 51611 1
+ 55 52134
= 52156 52157
spec 20391 51606 20392
spec 52158 1 52159
subst 52055 52057 51615 52155 52160
= 51479 64
subst 52162 49752 51607 51809 51482
subst 52052 52053 51615 52161 52163
refl 52049
law 52165
subst 52051 50320 51615 52164 52166
+ 1 51479
= 51485 52168
= 51476 1
= 51476 20424
= 51475 1
= 51475 70
refl 51469
law 52174
subst 52173 49752 51607 51809 52175
subst 52172 51641 51499 51675 52176
refl 51470
law 52178
subst 52171 51469 51499 52177 52179
subst 52170 51527 51492 51561 52180
+ 51470 50320
refl 52182
law 52183
subst 52169 51470 51492 52181 52184
subst 51486 52049 51825 52167 52185
subst 51486 51825 51495 52048 52186
subst 51486 51495 51463 51824 52187
subst 51478 50320 17 51484 52188
subst 51468 51470 512 51474 52189
mp 51464 51465 52190
intro 52191
mp 51461 4778 52192
intro 52193
gen 52194
mp 51455 4778 52195
intro 52196
dne 52197
mp 51452 4778 52198
intro 52199
gen 52200
mp 465 51448 52201
intro 52202
dne 52203
mp 479 51442 52204
intro 52205
intro 52206
intro 52207
gen 52208
gen 52209
gen 52210
gen 52211
gen 52212
mp 489 51435 52213
intro 52214
* 127 112
+ 52216 17
* 666 52217
+ 112 52218
= 52219 1
* 1 1127
* 17 112
* 1 52222
* 17 20168
* 1 52224
+ 17 52222
+ 5 52226
+ 52225 52227
+ 52223 52228
+ 52221 52229
+ 64 52230
* 5 52217
+ 52232 112
* 52233 561
+ 52234 17
= 1 52235
= 52235 1
+ 52225 52226
+ 52223 52238
+ 52221 52239
+ 64 52240
+ 52241 5
* 5 17
* 5 46317
* 112 127
* 5 52245
* 112 20189
* 5 52247
+ 112 52245
+ 52248 52249
+ 52246 52250
+ 52244 52251
+ 52243 52252
+ 52253 17
= 52254 1
+ 52240 5
+ 64 52256
+ 52252 17
+ 52243 52258
+ 52243 1
= 52259 52260
= 52258 1
+ 52239 5
+ 52221 52263
+ 52251 17
+ 52244 52265
+ 52244 1
= 52266 52267
= 52265 1
+ 52238 5
+ 52223 52270
+ 52250 17
+ 52246 52272
+ 52246 1
= 52273 52274
= 52272 1
+ 52226 5
+ 52225 52277
+ 52249 17
+ 52248 52279
+ 52248 1
= 52280 52281
= 52279 1
+ 5 52222
+ 17 52284
+ 112 25
+ 17 113
= 52286 52287
spec 21102 5 21103
spec 52288 52222 52289
+ 52222 5
+ 17 52291
+ 52245 17
+ 112 52293
= 52294 113
+ 52245 1
+ 1 52245
= 52296 52297
spec 15 52222 4778
spec 52298 5 52299
refl 52292
law 52301
subst 52295 52291 52284 52300 52302
+ 52249 1
+ 112 52296
= 52304 52305
spec 25377 52222 25378
spec 52306 5 52307
subst 52283 52292 52285 52303 52308
subst 52283 52285 52227 52290 52309
refl 52278
law 52311
subst 52282 52277 52227 52310 52312
+ 52250 1
+ 52248 52304
= 52314 52315
* 364 364
* 127 52317
* 17 52318
+ 52319 5
+ 52320 1
+ 52319 8
= 52321 52322
all 52323
spec 23 52225 4778
spec 52324 52226 52325
spec 52316 5 52326
subst 52276 52278 52228 52313 52327
refl 52271
law 52329
subst 52275 52270 52228 52328 52330
+ 52251 1
+ 52246 52314
= 52332 52333
* 17 51487
+ 52335 5
+ 52336 1
+ 52335 8
= 52337 52338
all 52339
spec 23 52223 4778
spec 52340 52238 52341
spec 52334 5 52342
subst 52269 52271 52229 52331 52343
refl 52264
law 52345
subst 52268 52263 52229 52344 52346
+ 52252 1
+ 52244 52332
= 52348 52349
* 17 1023
+ 52351 5
+ 52352 1
+ 52351 8
= 52353 52354
all 52355
spec 23 52221 4778
spec 52356 52239 52357
spec 52350 5 52358
subst 52262 52264 52230 52347 52359
refl 52257
law 52361
subst 52261 52256 52230 52360 52362
+ 52253 1
+ 52243 52348
= 52364 52365
+ 52291 1
+ 52222 8
= 52367 52368
all 52369
spec 23 64 4778
spec 52370 52240 52371
spec 52366 5 52372
subst 52255 52257 52231 52363 52373
= 52235 42
= 52234 1
+ 52223 17
+ 64 52377
* 52378 20180
+ 52246 112
+ 52243 52380
* 52381 12548
= 52382 1
+ 64 52221
+ 52384 52239
+ 52243 52244
+ 52386 1
+ 52243 52267
= 52387 52388
spec 52370 52221 52371
spec 52389 52239 52390
* 64 20180
* 52377 20180
+ 52392 52393
* 52243 12548
* 52380 12548
+ 52395 52396
= 52397 1
+ 52384 52393
+ 52386 52396
= 52400 52387
= 52396 1
+ 52223 52225
+ 52403 52226
+ 52246 52248
+ 52405 1
+ 52246 52281
= 52406 52407
spec 52340 52225 52341
spec 52408 52226 52409
* 52223 20180
* 17 20180
+ 52411 52412
* 52246 12548
* 112 12548
+ 52414 52415
= 52416 1
+ 52403 52412
+ 52405 52415
= 52419 52406
= 52415 1
+ 25464 52222
+ 20280 52245
= 52423 52297
refl 52422
law 52425
subst 52424 25464 17 25471 52426
spec 25483 112 25490
subst 52421 52422 52226 52427 52428
refl 52418
law 52430
subst 52420 52412 52226 52429 52431
+ 1 52415
= 52416 52433
= 52414 1
* 52223 51
* 52223 112
+ 52436 52437
* 52246 51
* 52246 127
+ 52439 52440
= 52441 1
+ 52223 52437
+ 52246 52440
= 52444 52274
= 52440 1
* 52222 112
* 1 52447
* 52245 127
* 5 52449
= 52450 59
* 52245 1
* 112 20300
= 52452 52453
* 25485 1
* 127 59
= 52455 52456
all 52457
spec 86 17 4778
spec 52458 112 52459
spec 52454 112 52460
refl 52448
law 52462
subst 52451 52447 52224 52461 52463
* 52246 1
* 5 52452
= 52465 52466
spec 85 52222 52091
spec 52467 112 52468
subst 52446 52448 52225 52464 52469
refl 52443
law 52471
subst 52445 52437 52225 52470 52472
+ 1 52440
= 52441 52474
spec 53 52223 4778
refl 52438
law 52477
subst 52475 52436 52223 52476 52478
subst 52442 52443 52403 52473 52479
* 52246 216
+ 52439 52465
= 52481 52482
* 52335 8
* 52335 5
* 52335 1
+ 52485 52486
= 52484 52487
all 52488
spec 74 52223 4778
spec 52489 51 52490
spec 52483 112 52491
subst 52435 52438 52403 52480 52492
refl 52413
law 52494
subst 52434 52411 52403 52493 52495
subst 52417 52418 52404 52432 52496
* 52380 1
+ 52465 292
= 52498 52499
* 52336 1
+ 52486 59
= 52501 52502
all 52503
spec 80 52223 4778
spec 52504 17 52505
spec 52500 20180 52506
subst 52402 52413 52404 52497 52507
subst 52402 52404 52239 52410 52508
refl 52399
law 52510
subst 52401 52393 52239 52509 52511
+ 1 52396
= 52397 52513
= 52395 1
* 64 51
* 64 112
+ 52516 52517
* 52243 51
* 52243 127
+ 52519 52520
= 52521 1
+ 64 52517
+ 52243 52520
= 52524 52260
* 52243 1
* 5 70
= 52526 52527
spec 85 5 52091
spec 52528 112 52529
refl 52523
law 52531
subst 52525 52517 52221 52530 52532
+ 1 52520
= 52521 52534
spec 53 64 4778
refl 52518
law 52537
subst 52535 52516 64 52536 52538
subst 52522 52523 52384 52533 52539
* 52243 216
+ 52519 52526
= 52541 52542
* 52222 8
* 52222 5
* 52222 1
+ 52545 52546
= 52544 52547
all 52548
spec 74 64 4778
spec 52549 51 52550
spec 52543 112 52551
subst 52515 52518 52384 52540 52552
refl 52394
law 52554
subst 52514 52392 52384 52553 52555
subst 52398 52399 52385 52512 52556
* 52381 1
+ 52526 52498
= 52558 52559
* 52291 1
+ 52546 59
= 52561 52562
all 52563
spec 80 64 4778
spec 52564 52377 52565
spec 52560 20180 52566
subst 52383 52394 52385 52557 52567
subst 52383 52385 52241 52391 52568
* 52378 222
* 52381 561
= 52571 52558
refl 52570
law 52573
subst 52572 222 20180 20469 52574
= 52234 42942
= 52233 1
+ 64 52223
+ 52578 17
+ 52243 52246
+ 52580 1
+ 52243 52274
= 52581 52582
spec 52370 52223 52371
spec 52583 17 52584
= 52233 21038
= 52232 1
* 1 52284
* 5 25
+ 52243 59
= 52589 52590
spec 73 5 51693
spec 52591 52222 52592
= 52232 59
= 52217 1
= 52217 42
spec 46324 17 46325
refl 445
law 52598
subst 52596 348 52222 52597 52599
subst 52595 52291 52284 52300 52600
refl 448
law 52602
subst 52594 445 52284 52601 52603
subst 52587 52588 52578 52593 52604
refl 449
law 52606
subst 52586 448 52578 52605 52607
subst 52577 52579 52378 52585 52608
refl 450
law 52610
subst 52576 449 52378 52609 52611
subst 52376 52570 52379 52575 52612
subst 52376 52379 52241 52569 52613
refl 451
law 52615
subst 52375 450 52241 52614 52616
subst 52237 52242 52231 52374 52617
subst 52236 451 52231 52618 52616
+ 52225 52284
+ 52223 52620
+ 52221 52621
+ 64 52622
+ 17 52623
+ 17 52245
+ 52248 52625
+ 52246 52626
+ 52244 52627
+ 52243 52628
+ 112 52629
= 52630 1
+ 17 52622
+ 64 52632
+ 112 52628
+ 52243 52634
= 52635 52260
= 52634 1
+ 17 52621
+ 52221 52638
+ 112 52627
+ 52244 52640
= 52641 52267
= 52640 1
+ 17 52620
+ 52223 52644
+ 112 52626
+ 52246 52646
= 52647 52274
= 52646 1
+ 52225 52285
+ 112 52625
+ 52248 52651
= 52652 52281
refl 52650
law 52654
subst 52653 52285 52227 52290 52655
+ 112 52281
+ 52248 113
= 52657 52658
spec 21102 52225 21103
spec 52659 52284 52660
subst 52649 52650 52228 52656 52661
refl 52645
law 52663
subst 52648 52644 52228 52662 52664
+ 112 52274
+ 52246 113
= 52666 52667
spec 21102 52223 21103
spec 52668 52620 52669
subst 52643 52645 52229 52665 52670
refl 52639
law 52672
subst 52642 52638 52229 52671 52673
+ 112 52267
+ 52244 113
= 52675 52676
spec 21102 52221 21103
spec 52677 52621 52678
subst 52637 52639 52230 52674 52679
refl 52633
law 52681
subst 52636 52632 52230 52680 52682
+ 112 52260
+ 52243 113
= 52684 52685
spec 21102 64 21103
spec 52686 52622 52687
subst 52631 52633 52231 52683 52688
= 52219 113
= 52218 1
+ 1 966
+ 51 52692
* 52693 52284
+ 5 47001
+ 51 52695
* 52696 52625
= 52697 1
+ 52221 52403
+ 64 52699
+ 52284 52700
+ 52244 52405
+ 52243 52702
+ 52625 52703
= 52704 1
+ 52225 52222
+ 52223 52706
+ 52221 52707
+ 64 52708
+ 5 52709
+ 52248 52245
+ 52246 52711
+ 52244 52712
+ 52243 52713
+ 17 52714
= 52715 1
+ 5 52708
+ 64 52717
+ 17 52713
+ 52243 52719
= 52720 52260
= 52719 1
+ 5 52707
+ 52221 52723
+ 17 52712
+ 52244 52725
= 52726 52267
= 52725 1
+ 5 52706
+ 52223 52729
+ 17 52711
+ 52246 52731
= 52732 52274
+ 17 52281
+ 52248 25
= 52734 52735
spec 28558 52225 28559
spec 52736 52222 52737
refl 52730
law 52739
subst 52733 52729 52620 52738 52740
+ 17 52274
+ 52246 25
= 52742 52743
spec 28558 52223 28559
spec 52744 52706 52745
subst 52728 52730 52621 52741 52746
refl 52724
law 52748
subst 52727 52723 52621 52747 52749
+ 17 52267
+ 52244 25
= 52751 52752
spec 28558 52221 28559
spec 52753 52707 52754
subst 52722 52724 52622 52750 52755
refl 52718
law 52757
subst 52721 52717 52622 52756 52758
+ 17 52260
+ 52243 25
= 52760 52761
spec 28558 64 28559
spec 52762 52708 52763
subst 52716 52718 52623 52759 52764
+ 52222 52700
+ 5 52766
+ 52245 52703
+ 17 52768
= 52769 25
= 52768 1
+ 52222 52699
+ 64 52772
+ 52245 52702
+ 52243 52774
= 52775 52260
= 52774 1
+ 52222 52403
+ 52221 52778
+ 52245 52405
+ 52244 52780
= 52781 52267
= 52780 1
+ 52222 52225
+ 52223 52784
+ 52245 52248
+ 52246 52786
= 52787 52274
spec 52298 52225 52299
refl 52785
law 52790
subst 52788 52784 52706 52789 52791
+ 52245 52274
+ 52246 52296
= 52793 52794
+ 51487 8
+ 51487 1
+ 5 52797
= 52796 52798
all 52799
spec 34 52222 4778
spec 52800 52223 52801
spec 52795 52225 52802
subst 52783 52785 52707 52792 52803
refl 52779
law 52805
subst 52782 52778 52707 52804 52806
+ 52245 52267
+ 52244 52296
= 52808 52809
spec 52800 52221 52801
spec 52810 52403 52811
subst 52777 52779 52708 52807 52812
refl 52773
law 52814
subst 52776 52772 52708 52813 52815
+ 52245 52260
+ 52243 52296
= 52817 52818
spec 52800 64 52801
spec 52819 52699 52820
subst 52771 52773 52709 52816 52821
refl 52767
law 52823
subst 52770 52766 52709 52822 52824
+ 52625 1
+ 17 52296
= 52826 52827
spec 28634 52222 28635
spec 52828 52700 52829
subst 52705 52767 52710 52825 52830
subst 52705 52710 52623 52765 52831
* 51 52284
* 52692 52284
+ 52833 52834
* 51 52625
* 52695 52625
+ 52836 52837
= 52838 1
+ 52284 52834
+ 52625 52837
= 52841 52826
= 52837 1
+ 52221 52225
+ 52578 52844
+ 52244 52248
+ 52580 52846
= 52847 1
+ 52223 52844
+ 64 52849
+ 52246 52846
+ 52243 52851
= 52852 52260
+ 52246 52267
+ 52244 52274
= 52854 52855
+ 52335 1
+ 5 52857
= 52338 52858
all 52859
spec 34 52223 4778
spec 52860 52221 52861
spec 52856 52225 52862
refl 52850
law 52864
subst 52853 52849 52699 52863 52865
spec 52583 52844 52584
subst 52848 52850 52700 52866 52867
* 966 52284
+ 52588 52869
* 5 52625
* 47001 52625
+ 52871 52872
= 52873 1
+ 52578 52869
+ 52580 52872
= 52876 52581
= 52872 1
* 966 5
* 966 52222
+ 52879 52880
* 47001 17
* 47001 52245
+ 52882 52883
= 52884 1
+ 52221 52880
+ 52244 52883
= 52887 52267
= 52883 1
* 112 52222
* 1 52890
* 127 52245
* 5 52892
= 52893 59
= 52892 1
* 348 112
* 52216 127
= 52897 42763
refl 52896
law 52899
subst 52898 348 52222 52597 52900
= 1 52897
* 52216 1
* 127 292
= 52903 52904
all 52106
spec 86 112 4778
spec 52906 17 52907
spec 52905 112 52908
subst 52902 52896 52890 52909 52900
subst 52895 52896 52447 52901 52910
subst 52895 52447 52224 52461 52911
refl 52891
law 52913
subst 52894 52890 52224 52912 52914
* 47001 1
* 5 20300
= 52916 52917
spec 85 112 52091
spec 52918 52222 52919
subst 52889 52891 52225 52915 52920
refl 52886
law 52922
subst 52888 52880 52225 52921 52923
+ 1 52883
= 52884 52925
= 52882 1
* 1 148
* 5 146
= 52929 59
refl 52928
law 52931
subst 52930 148 1127 46326 52932
spec 52918 5 52919
subst 52927 52928 52221 52933 52934
refl 52881
law 52936
subst 52926 52879 52221 52935 52937
subst 52885 52886 52844 52924 52938
* 47001 25
+ 52882 52916
= 52940 52941
* 17 364
* 52943 8
* 52943 5
* 52943 1
+ 52945 52946
= 52944 52947
all 52948
spec 74 966 4778
spec 52949 5 52950
spec 52942 52222 52951
subst 52878 52881 52844 52939 52952
refl 52875
law 52954
subst 52877 52869 52844 52953 52955
+ 1 52872
= 52873 52957
refl 52870
law 52959
subst 52958 52588 52578 52593 52960
subst 52874 52875 52845 52956 52961
* 52695 1
+ 59 52916
= 52963 52964
spec 79 966 51719
spec 52965 52284 52966
subst 52843 52870 52845 52962 52967
subst 52843 52845 52700 52868 52968
refl 52840
law 52970
subst 52842 52834 52700 52969 52971
+ 1 52837
= 52838 52973
= 52836 1
* 51 52222
+ 794 52976
* 51 52245
+ 26040 52978
= 52979 1
+ 5 52976
+ 17 52978
= 52982 25
spec 56 52222 4778
refl 52981
law 52985
subst 52983 52976 52222 52984 52986
+ 1 52978
= 52979 52988
refl 52977
law 52990
subst 52989 794 5 28689 52991
subst 52980 52981 52284 52987 52992
* 51 25
+ 26040 55
= 52994 52995
spec 20365 5 20366
spec 52996 52222 52997
subst 52975 52977 52284 52993 52998
refl 52835
law 53000
subst 52974 52833 52284 52999 53001
subst 52839 52840 52701 52972 53002
* 52696 1
+ 55 52963
= 53004 53005
spec 20391 52692 20392
spec 53006 52284 53007
subst 52698 52835 52701 53003 53008
subst 52698 52701 52623 52832 53009
* 52693 445
* 52696 52217
= 53012 53004
refl 53011
law 53014
subst 53013 445 52284 52601 53015
* 1 52217
= 52218 53017
= 666 1
+ 52692 51
+ 52695 51
= 53021 1
+ 51 966
+ 1 53023
+ 5 216
= 53025 12592
spec 34 1 4778
spec 33 51 53027
spec 53026 966 53028
+ 966 51
+ 1 53030
+ 47001 51
+ 5 53032
= 53033 8
+ 47001 1
+ 1 47001
= 53035 53036
spec 15 966 4778
spec 53037 51 53038
refl 53031
law 53040
subst 53034 53030 53023 53039 53041
+ 52695 1
+ 5 53035
= 53043 53044
spec 22 966 51600
spec 53045 51 53046
subst 53022 53031 53024 53042 53047
subst 53022 53024 52693 53029 53048
s 52692
= 1 53021
+ 52692 0
s 53052
+ 52695 0
s 53054
= 53055 193
add0 52692
law 53057
refl 53053
law 53059
subst 53056 53052 52692 53058 53060
addS 52692 0
law 53062
subst 53022 53053 53050 53061 53063
refl 53020
law 53065
subst 53051 53020 53050 53064 53066
= 666 193
= 568 1
* 12548 5
= 53070 1
+ 794 25485
= 53072 1
+ 1 292
+ 5 25485
= 53075 8
spec 46324 1 46325
refl 53074
law 53078
subst 53076 292 966 53077 53079
+ 1 25485
= 53072 53081
refl 26073
law 53083
subst 53082 55 1 52151 53084
subst 53073 53074 52692 53080 53085
spec 20387 1 20393
subst 53071 26073 52692 53086 53087
= 568 64
refl 227
law 53090
subst 53089 222 20180 20469 53091
subst 53069 26072 52692 53088 53092
refl 444
law 53094
subst 53068 227 52692 53093 53095
subst 53019 53050 53020 53067 53096
subst 53019 53020 52693 53049 53097
refl 446
law 53099
subst 53018 444 52693 53098 53100
subst 52691 53011 52694 53016 53101
subst 52691 52694 52623 53010 53102
refl 447
law 53104
subst 52690 446 52623 53103 53105
subst 52220 52624 52231 52689 53106
subst 52220 52231 451 52619 53107
gen 53108
gen 53109
gen 53110
gen 53111
mp 456 52215 53112
intro 53113
imp 423 51034
all 53115
imp 53116 89
all 53117
imp 53118 89
imp 204 53119
all 53120
spec 53120 1 4778
spec 92 1 4778
mp 92 53122 53123
intro 53124
imp 226 51034
all 53126
imp 53127 89
all 53128
imp 53129 89
imp 379 53130
imp 53120 53131
all 53132
imp 5274 434
all 53134
imp 53135 89
all 53136
imp 53137 89
imp 97 53138
ind 53120
* 6 112
s 53141
* 53142 1
* 242 0
s 53144
= 53143 53145
imp 53146 89
all 53147
imp 53148 89
imp 5274 53149
all 53150
spec 53136 0 4778
spec 181 1 4778
imp 97 186
imp 812 53154
spec 16704 0 16705
spec 53155 1 53156
mp 5274 53157 4778
spec 97 1 4778
mp 97 53158 53159
mp 180 53153 53160
intro 53161
dne 53162
intro 53163
gen 53164
mp 53151 53152 53165
intro 53166
intro 53167
mp 53139 53140 53168
mp 379 29874 4778
mp 204 4778 53170
* 49787 17
s 53172
= 51044 53173
imp 53174 89
all 53175
imp 53176 89
imp 7537 53177
all 53178
imp 53179 89
all 53180
imp 53181 89
* 384 5
= 53183 51238
imp 53184 89
all 53185
imp 53186 89
imp 53187 89
all 53188
= 113 112
imp 53190 89
all 53191
imp 53192 89
* 514 5
= 53194 51249
imp 53195 89
all 53196
imp 53197 89
imp 53198 89
all 53199
imp 53200 89
imp 15828 53201
imp 51177 53202
imp 49785 53203
imp 49778 53204
imp 22455 49835
imp 283 53206
all 53207
* 685 5
s 51274
= 53209 53210
imp 53211 89
all 53212
imp 53213 89
imp 53214 89
all 53215
imp 53216 89
imp 379 53217
imp 49912 53218
imp 53208 53219
imp 49831 53220
all 53221
= 216 519
imp 53223 89
all 53224
imp 53225 89
= 59 690
imp 53227 89
all 53228
imp 53229 89
imp 363 53230
imp 283 53231
all 53232
* 734 5
* 44335 1
s 53235
= 53234 53236
imp 53237 89
all 53238
imp 53239 89
imp 53240 89
all 53241
imp 53242 89
imp 379 53243
imp 375 53244
imp 53233 53245
imp 53226 53246
all 53247
all 53248
spec 400 112 4778
spec 53249 17 53250
spec 53222 17 53251
spec 53205 5 53252
mp 359 53253 4778
mp 371 53254 4778
spec 92 17 4778
mp 53193 53255 53256
mp 756 53257 4778
* 51375 17
s 53259
= 51403 53260
imp 53261 89
all 53262
imp 53263 89
imp 7556 53264
all 53265
imp 53266 89
all 53267
imp 53268 89
* 42516 1
* 50068 17
s 53271
= 53270 53272
imp 53273 89
all 53274
imp 53275 89
imp 7772 53276
all 53277
imp 53278 89
all 53279
imp 53280 89
* 127 53260
+ 53282 17
* 51375 53283
s 53284
= 51403 53285
imp 53286 89
all 53287
imp 53288 89
imp 7556 53289
all 53290
* 17 51238
+ 53292 1
spec 53279 53293 4778
* 734 1
= 53295 5
imp 53296 89
all 53297
imp 53298 89
s 51479
* 51093 53300
* 112 53300
+ 53302 5
* 49787 53303
s 53304
= 1 53285
* 51375 1
s 53307
* 127 53308
+ 53309 1
* 51375 53310
s 53311
* 51377 53308
= 53312 53313
* 50068 1
s 53315
* 5 53316
+ 53317 1
* 50068 53318
s 53319
* 50068 5
s 53321
* 53322 53316
= 53320 53323
all 53324
spec 411 49787 4778
spec 53325 112 53326
spec 53314 5 53327
refl 53305
law 53329
subst 53306 53305 53301 53328 53330
* 51377 53260
= 51403 53332
imp 53333 89
all 53334
imp 53335 89
* 50068 364
s 53337
= 53295 53338
imp 53339 89
all 53340
imp 53341 89
* 53338 5
= 53295 53343
imp 53344 89
all 53345
imp 53346 89
imp 53342 53347
= 51329 17
imp 53349 89
all 53350
imp 53351 89
= 51329 69
imp 53353 89
all 53354
imp 53355 89
imp 53352 53356
all 53357
* 193 512
s 53359
spec 303 53360 4778
spec 53358 51093 53361
spec 53348 53300 53362
= 53270 53338
imp 53364 89
all 53365
imp 53366 89
imp 2021 53367
spec 53368 1 4778
spec 209 127 50986
spec 305 127 40444
mp 7556 53371 4778
mp 34791 53370 53372
mp 33723 53373 4778
mp 1749 53369 53374
mp 51407 53363 53375
mp 53336 4778 53376
intro 53377
* 50068 112
s 53379
* 53338 53380
= 53270 53381
imp 53382 89
all 53383
imp 53384 89
* 864 690
s 53386
* 53387 1
= 53388 5
imp 53389 89
all 53390
imp 53391 89
* 53300 51093
= 1 53332
* 51377 1
* 1 51377
= 53395 53396
spec 66 51093 4778
spec 53397 53300 53398
refl 53301
law 53400
subst 53394 53301 53393 53399 53401
* 49006 1
= 53403 53260
imp 53404 89
all 53405
imp 53406 89
= 53388 53380
imp 53408 89
all 53409
imp 53410 89
* 53380 5
= 53388 53412
imp 53413 89
all 53414
imp 53415 89
imp 53411 53416
* 1091 739
s 53418
* 53419 1
= 53420 17
imp 53421 89
all 53422
imp 53423 89
= 53420 69
imp 53425 89
all 53426
imp 53427 89
imp 53424 53428
all 53429
spec 303 45452 4778
spec 53430 53300 53431
spec 53417 51093 53432
* 45452 17
= 53434 53300
spec 53405 17 4778
mp 53435 53436 4778
intro 53437
mp 53407 53433 53438
subst 53392 53393 53301 53402 53439
subst 53385 127 1 33729 53440
mp 53336 4778 53441
intro 53442
mp 33723 53378 53443
intro 53444
dne 53445
subst 53299 53301 53305 53331 53446
intro 53447
gen 53448
mp 53291 53294 53449
intro 53450
mp 53281 4778 53451
intro 53452
gen 53453
mp 53186 4778 53454
intro 53455
dne 53456
mp 53269 4778 53457
intro 53458
gen 53459
mp 53189 53258 53460
intro 53461
dne 53462
mp 53182 4778 53463
intro 53464
gen 53465
mp 53118 53171 53466
intro 53467
dne 53468
intro 53469
intro 53470
gen 53471
mp 53133 53169 53472
mp 53121 53125 53473
intro 53474
intro 53475
gen 53476
gen 53477
mp 443 53114 53478
intro 53479
* 17 46279
+ 53481 5
* 112 53482
s 53483
= 53484 1
* 5 25237
* 1 53486
+ 28701 52243
+ 53487 53488
+ 51 53489
s 348
* 53491 46279
= 1 53492
= 53492 1
+ 51 52243
+ 51 28701
* 53495 53496
+ 51 52222
* 53498 46313
= 53499 1
+ 53487 52243
+ 53496 53501
* 5 52224
+ 53503 52222
+ 46313 53504
= 53505 1
+ 28701 53501
+ 51 53507
+ 1127 53504
+ 51 53509
= 53510 216
+ 53503 1
+ 1127 53512
+ 1127 1
+ 53503 53514
= 53513 53515
+ 46317 8
+ 5 46318
= 53517 53518
all 53519
spec 34 28701 4778
spec 53520 53487 53521
spec 53516 52243 53522
refl 53508
law 53524
subst 53511 53507 53489 53523 53525
+ 46313 1
+ 51 53514
= 53527 53528
spec 12594 28701 12595
spec 53529 53501 53530
subst 53506 53508 53490 53526 53531
* 51 53496
* 52243 53496
+ 53533 53534
* 51 46313
* 52222 46313
+ 53536 53537
= 53538 1
+ 53496 53534
+ 46313 53537
= 53541 53527
= 53537 1
+ 52243 53487
+ 52222 1
+ 1 52222
= 53545 53546
spec 15 52243 4778
spec 53547 53487 53548
* 52243 28701
+ 52519 53550
* 52222 51
* 52222 1127
+ 53552 53553
= 53554 1
+ 52243 53550
+ 52222 53553
= 53557 53545
= 53553 1
* 1 25237
* 5 53560
* 5 20168
* 17 53562
= 53563 1
* 64 25237
spec 52528 25237 52529
* 59 25237
* 69 20168
* 1 20168
= 53568 53569
= 70 28701
spec 66 5 4778
spec 53571 1 53572
refl 53567
law 53574
subst 53570 59 64 53573 53575
= 1 53568
* 148 1
* 112 59
= 53578 53579
all 53580
spec 86 5 4778
spec 53581 1 53582
spec 84 25237 53583
subst 53577 53567 53561 53584 53575
subst 53564 53567 53565 53576 53585
subst 53564 53565 53487 53566 53586
* 17 28701
* 5 53588
* 112 1127
* 17 53590
= 53591 70
= 53590 1
* 28701 17
* 1127 1
* 5 292
= 53595 53596
spec 85 17 52091
spec 53597 17 53598
* 70 17
* 148 112
= 53601 966
= 292 966
spec 66 17 4778
spec 53603 1 53604
refl 53600
law 53606
subst 53602 70 28701 53605 53607
= 1 53601
spec 52458 1 52459
spec 53580 17 53610
subst 53609 53600 53588 53611 53607
subst 53593 53600 53594 53608 53612
subst 53593 53594 53560 53599 53613
refl 53589
law 53615
subst 53592 53588 53560 53614 53616
* 17 292
= 52546 53618
spec 53581 17 53582
spec 53619 28701 53620
subst 53559 53589 53561 53617 53621
subst 53559 53561 53487 53587 53622
refl 53556
law 53624
subst 53558 53550 53487 53623 53625
+ 1 53553
= 53554 53627
spec 53 52243 4778
refl 53551
law 53630
subst 53628 52519 52243 53629 53631
subst 53555 53556 53544 53626 53632
* 52222 216
+ 53552 52546
= 53634 53635
* 52245 8
* 52245 5
+ 53638 52452
= 53637 53639
all 53640
spec 74 52243 4778
spec 53641 51 53642
spec 53636 28701 53643
subst 53543 53551 53544 53633 53644
subst 53543 53544 53501 53549 53645
refl 53540
law 53647
subst 53542 53534 53501 53646 53648
+ 1 53537
= 53538 53650
= 53536 1
* 51 28701
+ 20330 53653
* 51 1127
+ 20330 53655
= 53656 1
+ 51 53653
+ 51 53655
= 53659 216
spec 56 28701 4778
refl 53658
law 53662
subst 53660 53653 28701 53661 53663
+ 1 53655
= 53656 53665
refl 53654
law 53667
subst 53666 20330 51 20354 53668
subst 53657 53658 53496 53664 53669
spec 20361 28701 20367
subst 53652 53654 53496 53670 53671
refl 53535
law 53673
subst 53651 53533 53496 53672 53674
subst 53539 53540 53502 53649 53675
* 53498 1
+ 55 52546
= 53677 53678
spec 20391 52243 20392
spec 53679 53496 53680
subst 53500 53535 53502 53676 53681
subst 53500 53502 53490 53532 53682
* 53495 402
* 53498 46279
= 53685 53677
= 46279 1
+ 28701 51
+ 1 1127
= 53514 53689
spec 15 28701 4778
spec 53690 51 53691
s 28701
= 1 46316
= 46316 1
+ 28701 0
s 53696
= 46337 193
add0 28701
law 53699
refl 53697
law 53701
subst 53698 53696 28701 53700 53702
addS 28701 0
law 53704
subst 53695 53697 53693 53703 53705
refl 53688
law 53707
subst 53694 53688 53693 53706 53708
= 46279 193
refl 402
law 53711
subst 53710 70 28701 53605 53712
subst 53687 53693 53688 53709 53713
subst 53687 53688 53496 53692 53714
refl 53684
law 53716
subst 53686 402 53496 53715 53717
* 1 46279
= 53492 53719
= 53491 1
+ 52243 51
spec 53547 51 53548
s 52243
+ 52222 51
= 1 53725
= 53725 1
+ 52243 0
s 53728
+ 52222 0
s 53730
= 53731 193
add0 52243
law 53733
refl 53729
law 53735
subst 53732 53728 52243 53734 53736
addS 52243 0
law 53738
subst 53727 53729 53724 53737 53739
refl 53722
law 53741
subst 53726 53722 53724 53740 53742
= 53491 193
spec 53603 5 53604
refl 407
law 53746
subst 53744 69 52243 53745 53747
subst 53721 53724 53722 53743 53748
subst 53721 53722 53495 53723 53749
refl 408
law 53751
subst 53720 407 53495 53750 53752
subst 53494 53684 53497 53718 53753
subst 53494 53497 53490 53683 53754
subst 53493 408 53490 53755 53752
+ 53489 51
+ 1127 52222
+ 53503 53758
+ 53759 51
= 53760 1
+ 51 53488
+ 53487 53762
+ 53503 216
+ 51 53512
= 53764 53765
* 17 52247
+ 53767 8
+ 53767 1
+ 5 53769
= 53768 53770
all 53771
spec 34 53487 4778
spec 53772 51 53773
spec 53766 53488 53774
+ 53488 51
+ 53487 53776
+ 53758 51
+ 53503 53778
= 53779 53512
= 53778 1
+ 28701 53495
+ 1127 216
= 53783 53528
spec 53520 51 53521
spec 53784 52243 53785
+ 28701 53722
+ 1127 53725
= 53788 53514
refl 53787
law 53790
subst 53789 53722 53495 53723 53791
+ 53758 1
+ 1127 53545
= 53793 53794
+ 46317 5
+ 53796 1
= 53797 53517
all 53798
spec 23 28701 4778
spec 53799 52243 53800
spec 53795 51 53801
subst 53781 53787 53782 53792 53802
subst 53781 53782 53762 53786 53803
refl 53777
law 53805
subst 53780 53776 53762 53804 53806
+ 53759 1
+ 53503 53793
= 53808 53809
+ 53767 5
+ 53811 1
= 53812 53768
all 53813
spec 23 53487 4778
spec 53814 53488 53815
spec 53810 51 53816
subst 53761 53777 53763 53807 53817
subst 53761 53763 53490 53775 53818
s 53489
= 1 53760
+ 53489 0
s 53822
+ 53759 0
s 53824
= 53825 193
add0 53489
law 53827
refl 53823
law 53829
subst 53826 53822 53489 53828 53830
addS 53489 0
law 53832
subst 53761 53823 53820 53831 53833
refl 53757
law 53835
subst 53821 53757 53820 53834 53836
= 53484 193
= 53483 1
* 1 52243
+ 53840 5
+ 1 53841
* 17 53842
* 5 52222
+ 53844 17
+ 5 53845
* 112 53846
= 53847 1
* 17 53841
+ 70 53849
* 112 53845
+ 148 53851
= 53852 1
+ 28701 53849
+ 1127 53851
= 53855 53514
= 53851 1
* 17 53840
+ 53858 69
* 112 53844
+ 53860 348
= 53861 1
+ 53487 69
+ 53503 348
= 53864 53512
refl 53863
law 53866
subst 53865 69 52243 53745 53867
+ 1 348
= 53861 53869
= 53860 1
* 17 52243
* 1 53872
* 5 52890
= 53874 59
= 52890 1
* 52243 17
spec 53619 17 53620
* 69 17
= 52896 966
refl 53879
law 53881
subst 53880 69 52243 53745 53882
= 1 52896
* 348 1
* 112 70
= 53885 53886
spec 52458 5 52459
spec 53887 17 53888
subst 53884 53879 53872 53889 53882
subst 53876 53879 53877 53883 53890
subst 53876 53877 53486 53878 53891
refl 53873
law 53893
subst 53875 53872 53486 53892 53894
* 28701 52243
spec 53597 52243 53598
* 70 52243
* 148 52222
= 53899 52223
refl 53898
law 53901
subst 53900 70 28701 53605 53902
= 1 53899
spec 53580 52243 53610
subst 53904 53898 53858 53905 53902
subst 53871 53898 53896 53903 53906
subst 53871 53896 53873 53897 53907
subst 53871 53873 53487 53895 53908
refl 53859
law 53910
subst 53870 53858 53487 53909 53911
subst 53862 53863 53501 53868 53912
+ 53844 1
* 112 53914
+ 53860 292
= 53915 53916
spec 25488 53840 25489
spec 53917 5 53918
subst 53857 53859 53501 53913 53919
refl 53854
law 53921
subst 53856 53849 53501 53920 53922
+ 1 53851
= 53852 53924
refl 53850
law 53926
subst 53925 70 28701 53605 53927
subst 53853 53854 53507 53923 53928
spec 25488 1 25489
spec 28477 53841 53930
subst 53848 53850 53507 53929 53931
subst 53848 53507 53489 53523 53932
= 53483 292
= 53482 1
+ 53841 1
+ 53845 5
= 53937 1
+ 53840 13
+ 53844 8
+ 5 53914
= 53940 53941
* 17 52245
+ 53943 8
+ 53943 1
+ 5 53945
= 53944 53946
all 53947
spec 34 53840 4778
spec 53948 1 53949
spec 53942 5 53950
+ 53840 8
+ 53844 18
= 53953 53914
refl 53952
law 53955
subst 53954 8 13 51814 53956
+ 53845 1
+ 53844 25
= 53958 53959
+ 53943 5
+ 53961 1
= 53962 53944
all 53963
spec 23 53840 4778
spec 53964 5 53965
spec 53960 1 53966
subst 53938 53952 53939 53957 53967
subst 53938 53939 53842 53951 53968
= 53482 13
= 53481 1
* 5 53496
* 17 46313
= 53973 1
+ 5 53840
spec 28546 53840 28547
* 5 28701
+ 28457 53977
* 17 1127
+ 25464 53979
= 53980 1
+ 5 53977
+ 17 53979
= 53983 25
= 53979 1
* 64 17
spec 52528 17 52529
* 59 17
* 69 112
= 53989 966
refl 53988
law 53991
subst 53990 59 64 53573 53992
= 1 53989
spec 84 17 53583
subst 53994 53988 53977 53995 53992
subst 53985 53988 53986 53993 53996
subst 53985 53986 53840 53987 53997
refl 53982
law 53999
subst 53984 53977 53840 53998 54000
+ 1 53979
= 53980 54002
refl 53978
law 54004
subst 54003 28457 5 28462 54005
subst 53981 53982 53975 54001 54006
spec 28474 28701 28480
subst 53974 53978 53975 54007 54008
subst 53974 53975 53841 53976 54009
= 53481 70
refl 403
law 54012
subst 54011 402 53496 53715 54013
subst 53971 53972 53841 54010 54014
refl 404
law 54016
subst 53970 403 53841 54015 54017
subst 53935 53936 53842 53969 54018
refl 405
law 54020
subst 53934 404 53842 54019 54021
subst 53839 53843 53489 53933 54022
refl 406
law 54024
subst 53838 405 53489 54023 54025
subst 53485 53820 53757 53837 54026
subst 53485 53757 53490 53819 54027
subst 53485 53490 408 53756 54028
gen 54029
gen 54030
gen 54031
mp 412 53480 54032
intro 54033
* 44273 5
* 45452 1
s 54036
= 54035 54037
imp 54038 89
all 54039
imp 54040 89
imp 54041 89
all 54042
imp 54043 89
= 58 364
imp 54045 89
all 54046
spec 49784 193 4778
mp 220 54048 6811
spec 17692 112 17693
+ 193 5
= 54051 17
spec 421 5 4778
+ 6 17
= 54054 1
+ 51 13
+ 168 5
= 1 54057
= 54057 1
+ 21012 5
= 54060 1
+ 51 18
= 54062 216
refl 12592
law 54064
subst 54063 8 13 51814 54065
+ 21012 1
= 54067 28553
spec 12594 5 12595
spec 54068 1 54069
subst 54061 12592 54056 54066 54070
= 54057 13
refl 7
law 54073
subst 54072 6 12590 31244 54074
subst 54059 12591 54056 54071 54075
subst 54058 7 54056 54076 54074
+ 216 5
spec 12594 1 12595
spec 12593 5 54079
= 54054 42
spec 15 1 4778
spec 14 51 54082
= 1 28543
= 28543 1
s 31289
= 31231 193
add0 1
law 54088
refl 54086
law 54090
subst 54087 31289 1 54089 54091
addS 1 0
law 54093
subst 54085 54086 193 54092 54094
refl 24903
law 54096
subst 54084 24903 193 54095 54097
subst 29600 24903 216 54083 54098
refl 54051
law 54100
subst 54081 193 216 54099 54101
subst 54055 54078 54056 54080 54102
subst 54055 54056 7 54077 54103
subst 54055 7 17 4778 54104
mp 54052 54053 54105
intro 54106
mp 423 54050 54107
mp 29958 54108 4778
mp 15828 54049 54109
* 49933 5
s 53403
= 54111 54112
imp 54113 89
all 54114
imp 54115 89
imp 54116 89
all 54117
imp 54118 89
* 44273 1
* 44272 44272
* 44272 54121
s 54122
= 54120 54123
imp 54124 89
all 54125
= 216 44272
imp 54127 89
all 54128
imp 54129 89
spec 346 380 4778
= 216 568
imp 54132 89
all 54133
imp 54134 89
imp 283 54135
imp 51185 54136
spec 290 168 4778
spec 54137 364 54138
mp 51181 54139 51216
mp 49831 54140 4778
mp 54130 54131 54141
* 563 690
s 54143
* 54144 5
s 53388
= 54145 54146
imp 54147 89
all 54148
imp 54149 89
imp 54150 89
all 54151
imp 54152 89
* 561 49932
* 46236 54154
+ 54155 5
* 49933 54156
= 54157 54112
imp 54158 89
all 54159
imp 54160 89
* 222 44272
* 24324 54162
+ 54163 1
spec 54151 54164 4778
* 44273 54164
* 45452 54163
s 54167
= 54166 54168
spec 54159 54163 4778
= 54157 1
* 44273 54163
+ 54172 54120
* 49933 54155
+ 54174 54111
= 54175 1
+ 54172 54123
* 49932 49932
* 49932 54178
s 54179
+ 54174 54180
= 54181 1
* 513 54163
s 54183
+ 54172 54184
* 45726 54155
s 54186
+ 54174 54187
= 54188 1
+ 44273 513
* 54190 54163
s 54191
+ 49933 45726
* 54193 54155
s 54194
* 1 54155
s 54196
= 54195 54197
= 1 49006
= 49006 1
* 31262 512
s 54201
* 31348 519
s 54203
= 54204 1
+ 44272 513
s 54206
= 1 54193
+ 49933 1
+ 49932 1
s 54210
= 54209 54211
spec 11 44272 4778
spec 54212 513 54213
refl 54190
law 54215
subst 54208 54190 54207 54214 54216
= 54204 193
* 31348 1
+ 571 227
= 54219 54220
* 48871 1
+ 50498 59
= 54222 54223
all 54224
spec 80 222 4778
spec 54225 168 54226
spec 54221 512 54227
refl 54202
law 54229
subst 54218 54201 54206 54228 54230
subst 54205 54207 54190 54217 54231
s 41179
= 49006 54233
= 1 31348
addS 222 17
law 54236
subst 54235 31262 31185 54237 31569
= 1 27518
subst 54239 31184 127 4778 31535
subst 16101 127 31184 54240 16290
subst 12602 31185 31262 54238 54241
refl 45452
law 54243
subst 54234 561 31262 54242 54244
subst 54200 54202 54190 54232 54245
subst 54199 45452 54190 54246 54244
refl 54192
law 54248
subst 54198 54190 45452 54247 54249
+ 54172 54183
s 54251
+ 54174 54186
s 54253
= 54254 193
= 1 54194
* 54193 1
* 49933 1
* 45726 1
+ 54258 54259
= 54257 54260
+ 54144 5
* 54262 1
* 54144 1
+ 54264 59
= 54263 54265
all 54266
spec 80 44273 4778
spec 54267 513 54268
spec 54261 54163 54269
refl 54191
law 54271
subst 54256 54191 54251 54270 54272
refl 54252
law 54274
subst 54255 54251 54191 54273 54275
addS 54172 54183
law 54277
subst 54189 54252 54192 54276 54278
subst 54189 54192 54168 54250 54279
+ 54174 193
= 54181 54281
= 1 54186
= 54186 1
* 168 24324
* 512 54162
* 54285 54286
* 519 54154
* 1 54288
= 54289 54179
* 222 46236
= 1 54291
= 54291 1
* 168 5
* 222 54294
* 222 17
* 561 54296
= 54297 571
refl 54295
law 54299
subst 54298 54294 512 4778 54300
+ 53844 1127
+ 52243 54302
+ 5 54303
= 1 54297
= 54297 1
+ 5 52243
* 20180 54307
* 12548 52226
= 54309 1
+ 54307 54302
+ 52226 1
+ 17 53545
= 54312 54313
spec 28634 52243 28635
spec 54314 54302 54315
* 51 54307
* 112 54307
+ 54317 54318
* 51 52226
* 127 52226
+ 54320 54321
= 54322 1
+ 54307 54318
+ 52226 54321
= 54325 54312
= 54321 1
+ 1127 53844
spec 46320 53844 46321
* 112 52243
+ 148 54330
* 127 52222
+ 146 54332
= 54333 1
+ 1127 54330
+ 46317 54332
= 54336 46318
= 54332 1
* 5 348
* 17 52216
= 54340 70
refl 54339
law 54342
subst 54341 348 52222 52597 54343
* 1127 17
* 46317 1
* 17 20300
= 54346 54347
spec 53581 112 53582
spec 54348 17 54349
* 148 17
* 146 112
= 54352 966
refl 54351
law 54354
subst 54353 148 1127 46326 54355
= 1 54352
* 146 1
* 127 70
= 54358 54359
spec 52906 5 52907
spec 54360 17 54361
subst 54357 54351 54330 54362 54355
subst 54338 54351 54345 54356 54363
subst 54338 54345 54339 54350 54364
subst 54338 54339 53844 54344 54365
refl 54335
law 54367
subst 54337 54330 53844 54366 54368
+ 1 54332
= 54333 54370
refl 54331
law 54372
subst 54371 148 1127 46326 54373
subst 54334 54335 54328 54369 54374
* 127 25
+ 146 20300
= 54376 54377
spec 20308 5 20309
spec 54378 52243 54379
subst 54327 54331 54328 54375 54380
subst 54327 54328 54302 54329 54381
refl 54324
law 54383
subst 54326 54318 54302 54382 54384
+ 1 54321
= 54322 54386
= 54320 1
* 51 52243
+ 794 54389
+ 26040 52976
= 54391 1
+ 5 54389
+ 17 52976
= 54394 25
spec 56 52243 4778
refl 54393
law 54397
subst 54395 54389 52243 54396 54398
+ 1 52976
= 54391 54400
refl 54390
law 54402
subst 54401 794 5 28689 54403
subst 54392 54393 54307 54399 54404
spec 52996 52243 52997
subst 54388 54390 54307 54405 54406
refl 54319
law 54408
subst 54387 54317 54307 54407 54409
subst 54323 54324 54311 54385 54410
spec 20387 54307 20393
subst 54310 54319 54311 54411 54412
subst 54310 54311 54304 54316 54413
* 20180 54294
* 12548 54296
= 54416 20385
= 54296 1
* 21012 5
* 20180 17
= 54420 1
+ 794 69
+ 26040 348
= 54423 1
+ 5 69
+ 17 348
= 54426 25
refl 54425
law 54428
subst 54427 69 52243 53745 54429
= 54423 53869
refl 54422
law 54432
subst 54431 794 5 28689 54433
subst 54424 54425 54307 54430 54434
spec 26074 5 26075
subst 54421 54422 54307 54435 54436
= 54296 28701
refl 54294
law 54439
subst 54438 168 21012 21159 54440
subst 54418 54419 54307 54437 54441
refl 54415
law 54443
subst 54417 54294 54307 54442 54444
* 1 54296
= 54297 54446
subst 54447 222 20180 20469 54300
subst 54306 54415 54308 54445 54448
subst 54306 54308 54304 54414 54449
subst 54305 54295 54304 54450 54300
* 21012 46460
+ 17 46317
* 20180 54453
= 54454 1
+ 52243 53844
+ 46460 54456
+ 52222 53943
+ 54453 54458
= 54459 1
+ 1127 54456
+ 5 54461
+ 46317 54458
+ 17 54463
= 54464 25
= 54463 1
+ 52243 54328
+ 46317 53943
+ 52222 54468
= 54469 53545
refl 54467
law 54471
subst 54470 54328 54302 54329 54472
+ 46317 53545
+ 52222 46318
= 54474 54475
+ 1023 8
+ 1023 1
+ 5 54478
= 54477 54479
all 54480
spec 34 1127 4778
spec 54481 52243 54482
spec 54476 53844 54483
subst 54466 54467 54303 54473 54484
refl 54462
law 54486
subst 54465 54461 54303 54485 54487
+ 54453 1
+ 17 46318
= 54489 54490
spec 28634 1127 28635
spec 54491 54456 54492
subst 54460 54462 54304 54488 54493
* 51 46460
* 17 46460
+ 54495 54496
* 51 54453
* 112 54453
+ 54498 54499
= 54500 1
+ 46460 54496
+ 54453 54499
= 54503 54489
= 54499 1
+ 69 53979
* 112 46317
+ 348 54507
= 54508 1
+ 52243 53979
+ 52222 54507
= 54511 53545
= 54507 1
* 52243 112
spec 53619 112 53620
* 348 127
= 54516 42763
refl 53989
law 54518
subst 54517 69 52243 53745 54519
= 1 54516
spec 53887 112 53888
subst 54521 53989 53979 54522 54519
subst 54513 53989 54514 54520 54523
subst 54513 54514 53844 54515 54524
refl 54510
law 54526
subst 54512 53979 53844 54525 54527
+ 1 54507
= 54508 54529
refl 54506
law 54531
subst 54530 69 52243 53745 54532
subst 54509 54510 54456 54528 54533
* 112 25
+ 348 292
= 54535 54536
spec 25488 5 25489
spec 54537 1127 54538
subst 54505 54506 54456 54534 54539
refl 54502
law 54541
subst 54504 54496 54456 54540 54542
+ 1 54499
= 54500 54544
= 54498 1
+ 794 53655
* 51 46317
+ 26040 54548
= 54549 1
+ 5 53655
+ 17 54548
= 54552 25
spec 56 1127 4778
refl 54551
law 54555
subst 54553 53655 1127 54554 54556
+ 1 54548
= 54549 54558
refl 54547
law 54560
subst 54559 794 5 28689 54561
subst 54550 54551 46460 54557 54562
spec 52996 1127 52997
subst 54546 54547 46460 54563 54564
refl 54497
law 54566
subst 54545 54495 46460 54565 54567
subst 54501 54502 54457 54543 54568
spec 26074 46460 26075
subst 54455 54497 54457 54569 54570
subst 54455 54457 54304 54494 54571
* 21012 24324
* 20180 46236
= 54574 26072
refl 54573
law 54576
subst 54575 24324 46460 46487 54577
* 1 46236
= 54291 54579
refl 54285
law 54581
subst 54580 168 21012 21159 54582
subst 54293 54573 54452 54578 54583
subst 54293 54452 54304 54572 54584
subst 54293 54304 54295 54451 54585
subst 54293 54295 44272 54301 54586
subst 54292 54285 44272 54587 54582
* 49932 1
= 54589 54179
= 1 54288
= 54288 1
* 512 222
* 54593 44272
* 519 561
* 54595 49932
* 1 49932
= 54596 54597
* 519 1
= 54599 41179
spec 66 512 4778
spec 54600 222 54601
refl 54594
law 54603
subst 54598 54593 44272 54602 54604
= 1 54596
* 54595 1
* 519 571
= 54607 54608
* 690 5
* 54610 1
* 690 59
= 54611 54612
all 54613
spec 86 512 4778
spec 54614 222 54615
spec 54609 44272 54616
subst 54606 54594 54286 54617 54604
subst 54592 54594 54121 54605 54618
refl 54286
law 54620
subst 54591 54286 54121 54619 54621
refl 54122
law 54623
subst 54590 54121 54286 54622 54624
subst 54290 44272 54285 54588 54625
* 46236 1
* 45726 54627
* 54291 54599
= 54628 54629
* 48976 59
* 690 1
* 568 54632
= 54631 54633
all 54634
* 48321 59
* 939 70
= 54636 54637
all 54638
all 54639
spec 354 168 4778
spec 54640 512 54641
spec 54635 24324 54642
spec 54630 54162 54643
subst 54284 54287 54122 54626 54644
refl 54183
law 54646
subst 54283 54183 54122 54645 54647
refl 54177
law 54649
subst 54282 54122 54183 54648 54650
subst 54182 54185 54168 54280 54651
+ 54174 1
= 54175 54653
refl 54173
law 54655
subst 54654 54120 54123 4778 54656
subst 54176 54177 54168 54652 54657
+ 54155 1
* 49933 54659
+ 54174 54258
= 54660 54661
* 54144 8
+ 54145 54264
= 54663 54664
all 54665
spec 74 44273 4778
spec 54666 54163 54667
spec 54662 1 54668
subst 54171 54173 54168 54658 54669
mp 54169 54170 54670
intro 54671
mp 54161 54165 54672
intro 54673
mp 54153 4778 54674
intro 54675
gen 54676
mp 54126 54142 54677
intro 54678
dne 54679
mp 54119 4778 54680
intro 54681
gen 54682
mp 54047 54110 54683
intro 54684
dne 54685
mp 54044 4778 54686
intro 54687
gen 54688
mp 378 4778 54689
intro 54690
dne 54691
intro 54692
intro 54693
intro 54694
intro 54695
gen 54696
gen 54697
gen 54698
gen 54699
mp 401 54034 54700
intro 54701
* 52216 69
= 54703 1
* 112 83
* 112 69
* 127 54706
= 54707 1
* 112 52527
* 146 148
= 1 54710
spec 54360 70 54361
refl 350
law 54713
subst 54711 350 54709 54712 54714
= 54707 20300
= 54706 1
* 17 148
= 1 54718
= 54718 1
= 54718 70
refl 52527
law 54722
subst 54721 70 28701 53605 54723
subst 54720 53977 53840 53998 54724
subst 54719 52527 53840 54725 54723
* 17 64
= 54330 1
* 1 69
= 54339 59
refl 54729
law 54731
subst 54730 69 52243 53745 54732
* 28701 5
spec 53597 5 53598
* 70 5
= 54351 28701
refl 54736
law 54738
subst 54737 70 28701 53605 54739
= 1 54351
spec 53580 5 53610
subst 54741 54736 54727 54742 54739
subst 54728 54736 54734 54740 54743
subst 54728 54734 54729 54735 54744
subst 54728 54729 53840 54733 54745
= 54706 292
refl 83
law 54748
subst 54747 59 64 53573 54749
subst 54717 54727 53840 54746 54750
subst 54717 53840 52527 54726 54751
refl 54705
law 54753
subst 54716 83 52527 54752 54754
subst 54708 54709 350 54715 54755
spec 52905 59 52908
subst 54704 54705 350 54756 54757
gen 54758
gen 54759
gen 54760
gen 54761
mp 355 54702 54762
intro 54763
spec 337 1 4778
mp 283 54765 4778
* 168 1
* 17 25237
s 54768
= 54767 54769
imp 54770 89
all 54771
imp 54772 89
s 59
* 6 54774
= 54775 341
spec 54771 54774 4778
s 64
* 193 54778
* 1 1
* 1 54780
s 54781
= 54779 54782
subst 18703 5 193 4778 18705
* 6 5
s 54785
* 47566 54786
= 54787 1
+ 54780 54781
+ 54780 54789
+ 54780 54790
+ 1 54791
+ 1 54792
+ 1 54793
+ 51 54794
+ 51 54795
* 193 22281
s 54797
* 6 20119
s 54799
= 1 54800
= 54800 1
+ 54795 51
+ 339 340
+ 339 54804
+ 339 54805
+ 5 54806
+ 5 54807
+ 5 54808
+ 51 54809
+ 54810 51
= 54811 1
+ 54794 51
+ 51 54813
+ 54809 51
+ 51 54815
= 54816 216
= 54815 1
+ 51 54793
+ 1 54819
spec 53026 54793 53028
+ 54793 51
+ 1 54822
+ 54808 51
+ 5 54824
= 54825 8
= 54824 1
+ 51 54792
+ 1 54828
spec 53026 54792 53028
+ 54792 51
+ 1 54831
+ 54807 51
+ 5 54833
= 54834 8
= 54833 1
+ 51 54791
+ 1 54837
spec 53026 54791 53028
+ 54791 51
+ 1 54840
+ 54806 51
+ 5 54842
= 54843 8
= 54842 1
+ 51 54790
+ 54780 54846
+ 339 216
+ 339 1
+ 51 54849
= 54848 54850
+ 25237 8
+ 25237 1
+ 5 54853
= 54852 54854
all 54855
spec 34 54780 4778
spec 54856 51 54857
spec 54851 54790 54858
+ 54790 51
+ 54780 54860
+ 54805 51
+ 339 54862
= 54863 54849
= 54862 1
+ 51 54789
+ 54780 54866
spec 54851 54789 54858
+ 54789 51
+ 54780 54869
+ 54804 51
+ 339 54871
= 54872 54849
= 54871 1
+ 51 54781
+ 54780 54875
spec 54851 54781 54858
+ 54781 51
+ 54780 54878
+ 340 51
+ 339 54880
= 54881 54849
+ 340 1
+ 1 340
= 54883 54884
spec 15 54781 4778
spec 54885 51 54886
refl 54879
law 54888
subst 54882 54878 54875 54887 54889
+ 54804 1
+ 339 54883
= 54891 54892
+ 25237 5
+ 54894 1
= 54895 54852
all 54896
spec 23 54780 4778
spec 54897 54781 54898
spec 54893 51 54899
subst 54874 54879 54876 54890 54900
subst 54874 54876 54866 54877 54901
refl 54870
law 54903
subst 54873 54869 54866 54902 54904
+ 54805 1
+ 339 54891
= 54906 54907
spec 54897 54789 54898
spec 54908 51 54909
subst 54865 54870 54867 54905 54910
subst 54865 54867 54846 54868 54911
refl 54861
law 54913
subst 54864 54860 54846 54912 54914
+ 54806 1
+ 339 54906
= 54916 54917
spec 54897 54790 54898
spec 54918 51 54919
subst 54845 54861 54847 54915 54920
subst 54845 54847 54837 54859 54921
refl 54841
law 54923
subst 54844 54840 54837 54922 54924
+ 54807 1
+ 5 54916
= 54926 54927
spec 22 54791 51600
spec 54928 51 54929
subst 54836 54841 54838 54925 54930
subst 54836 54838 54828 54839 54931
refl 54832
law 54933
subst 54835 54831 54828 54932 54934
+ 54808 1
+ 5 54926
= 54936 54937
spec 22 54792 51600
spec 54938 51 54939
subst 54827 54832 54829 54935 54940
subst 54827 54829 54819 54830 54941
refl 54823
law 54943
subst 54826 54822 54819 54942 54944
+ 54809 1
+ 5 54936
= 54946 54947
spec 22 54793 51600
spec 54948 51 54949
subst 54818 54823 54820 54945 54950
subst 54818 54820 54795 54821 54951
refl 54814
law 54953
subst 54817 54813 54795 54952 54954
+ 54810 1
+ 51 54946
= 54956 54957
spec 12594 54794 12595
spec 54958 51 54959
subst 54812 54814 54796 54955 54960
s 54795
= 1 54811
+ 54795 0
s 54964
+ 54810 0
s 54966
= 54967 193
add0 54795
law 54969
refl 54965
law 54971
subst 54968 54964 54795 54970 54972
addS 54795 0
law 54974
subst 54812 54965 54962 54973 54975
refl 54803
law 54977
subst 54963 54803 54962 54976 54978
= 54800 193
= 54799 1
+ 1 54780
+ 1 54982
+ 51 54983
* 216 54984
+ 5 339
+ 5 54986
+ 51 54987
* 12590 54988
= 54989 1
+ 1 54790
+ 54984 54991
+ 5 54805
+ 54988 54993
= 54994 1
+ 54983 54991
+ 51 54996
+ 54987 54993
+ 51 54998
= 54999 216
= 54998 1
+ 54982 54991
+ 1 55002
+ 54986 54993
+ 5 55004
= 55005 8
= 55004 1
+ 54780 54991
+ 1 55008
+ 339 54993
+ 5 55010
= 55011 8
+ 339 8
+ 5 54849
= 55013 55014
spec 54856 1 54857
spec 55015 54790 55016
refl 55009
law 55018
subst 55012 55008 54792 55017 55019
+ 54986 1
= 55021 55014
spec 22 54780 51600
spec 55022 54991 55023
subst 55007 55009 54793 55020 55024
refl 55003
law 55026
subst 55006 55002 54793 55025 55027
+ 54987 1
+ 5 55021
= 55029 55030
spec 22 54982 51600
spec 55031 54991 55032
subst 55001 55003 54794 55028 55033
refl 54997
law 55035
subst 55000 54996 54794 55034 55036
+ 54988 1
+ 51 55029
= 55038 55039
spec 12594 54983 12595
spec 55040 54991 55041
subst 54995 54997 54795 55037 55042
* 51 54984
* 1 54984
+ 55044 55045
* 51 54988
* 5 54988
+ 55047 55048
= 55049 1
+ 54984 55045
+ 54988 55048
= 55052 55038
= 55048 1
* 1 54983
+ 52 55055
* 5 54987
+ 28457 55057
= 55058 1
+ 1 55055
+ 5 55057
= 55061 8
= 55057 1
* 1 54982
+ 54780 55064
* 5 54986
+ 339 55066
= 55067 54849
* 5 8
+ 339 59
= 55069 55070
spec 73 1 51693
spec 55071 54780 55072
refl 55065
law 55074
subst 55068 55064 54789 55073 55075
spec 55071 54982 55072
subst 55063 55065 54790 55076 55077
refl 55060
law 55079
subst 55062 55055 54790 55078 55080
+ 1 55057
= 55058 55082
refl 55056
law 55084
subst 55083 52 1 51701 55085
subst 55059 55060 54991 55081 55086
spec 51708 54983 51709
subst 55054 55056 54991 55087 55088
refl 55051
law 55090
subst 55053 55045 54991 55089 55091
+ 1 55048
= 55049 55093
= 55047 1
* 51 54983
+ 20330 55096
* 51 54987
+ 20330 55098
= 55099 1
+ 51 55096
+ 51 55098
= 55102 216
= 55098 1
* 51 54982
+ 55 55105
* 51 54986
+ 794 55107
= 55108 1
+ 1 55105
+ 5 55107
= 55111 8
= 55107 1
* 51 54780
+ 55 55114
* 51 339
+ 794 55116
= 55117 1
+ 1 55114
+ 5 55116
= 55120 8
spec 56 54780 4778
refl 55119
law 55123
subst 55121 55114 54780 55122 55124
+ 1 55116
= 55117 55126
refl 55115
law 55128
subst 55127 55 1 52151 55129
subst 55118 55119 54982 55125 55130
spec 20365 1 20366
spec 20364 54780 55132
subst 55113 55115 54982 55131 55133
refl 55110
law 55135
subst 55112 55105 54982 55134 55136
+ 1 55107
= 55108 55138
refl 55106
law 55140
subst 55139 55 1 52151 55141
subst 55109 55110 54983 55137 55142
spec 20364 54982 55132
subst 55104 55106 54983 55143 55144
refl 55101
law 55146
subst 55103 55096 54983 55145 55147
+ 1 55098
= 55099 55149
refl 55097
law 55151
subst 55150 20330 51 20354 55152
subst 55100 55101 54984 55148 55153
spec 20361 54983 20367
subst 55095 55097 54984 55154 55155
refl 55046
law 55157
subst 55094 55044 54984 55156 55158
subst 55050 55051 54992 55092 55159
spec 20391 1 20392
spec 20390 54984 55161
subst 54990 55046 54992 55160 55162
subst 54990 54992 54795 55043 55163
* 216 22281
* 12590 20119
= 55166 20388
= 20119 1
* 216 216
* 12590 12590
= 55170 1
+ 216 54982
spec 12593 54982 54079
* 1 216
+ 20359 55174
* 51 12590
* 5 12590
+ 55176 55177
= 55178 1
+ 216 55174
+ 12590 55177
= 55181 12591
= 55177 1
+ 52 54780
+ 28457 339
+ 1 339
= 55185 55186
refl 55184
law 55188
subst 55187 52 1 51701 55189
spec 51708 1 51709
subst 55183 55184 54982 55190 55191
refl 55180
law 55193
subst 55182 55174 54982 55192 55194
+ 1 55177
= 55178 55196
= 55176 1
+ 20330 794
= 55199 1
+ 51 55
+ 51 794
= 55202 216
refl 55201
law 55204
subst 55203 55 1 52151 55205
+ 1 794
= 55199 55207
refl 20360
law 55209
subst 55208 20330 51 20354 55210
subst 55200 55201 216 55206 55211
spec 20361 1 20367
subst 55198 20360 216 55212 55213
refl 55175
law 55215
subst 55197 20359 216 55214 55216
subst 55179 55180 55172 55195 55217
spec 20390 216 55161
subst 55171 55175 55172 55218 55219
subst 55171 55172 54984 55173 55220
* 216 193
* 12590 6
= 55223 20388
refl 55222
law 55225
subst 55224 193 216 54099 55226
* 1 6
= 20119 55228
refl 22281
law 55230
subst 55229 193 216 54099 55231
subst 55168 55222 55169 55227 55232
subst 55168 55169 54984 55221 55233
refl 55165
law 55235
subst 55167 22281 54984 55234 55236
* 1 20119
= 54799 55238
refl 54797
law 55240
subst 55239 193 216 54099 55241
subst 54981 55165 54985 55237 55242
subst 54981 54985 54795 55164 55243
refl 54798
law 55245
subst 54980 54797 54795 55244 55246
subst 54802 54962 54803 54979 55247
subst 54802 54803 54796 54961 55248
subst 54801 54798 54796 55249 55246
+ 51 54982
* 20716 55251
+ 51 54986
* 28420 55253
= 55254 1
+ 1 54991
+ 51 55256
+ 55251 55257
+ 5 54993
+ 51 55259
+ 55253 55260
= 55261 1
+ 54982 55257
+ 51 55263
+ 54986 55260
+ 51 55265
= 55266 216
= 55265 1
+ 54780 55257
+ 1 55269
+ 339 55260
+ 5 55271
= 55272 8
= 55271 1
+ 54780 55256
+ 51 55275
+ 339 55259
+ 51 55277
= 55278 216
= 55277 1
spec 55015 54991 55016
subst 55280 55009 54793 55020 55281
refl 55276
law 55283
subst 55279 55275 54793 55282 55284
spec 54851 55256 54858
subst 55274 55276 54819 55285 55286
refl 55270
law 55288
subst 55273 55269 54819 55287 55289
spec 55022 55257 55023
subst 55268 55270 54820 55290 55291
subst 55268 54820 54795 54821 55292
refl 55264
law 55294
subst 55267 55263 54795 55293 55295
+ 55253 1
+ 51 55021
= 55297 55298
spec 12594 54982 12595
spec 55299 55257 55300
subst 55262 55264 54796 55296 55301
* 51 55251
* 216 55251
+ 55303 55304
* 51 55253
* 12590 55253
+ 55306 55307
= 55308 1
+ 55251 55304
+ 55253 55307
= 55311 55297
= 55307 1
+ 1 54789
+ 55251 55314
+ 5 54804
+ 55253 55316
= 55317 1
+ 54982 55314
+ 51 55319
+ 54986 55316
+ 51 55321
= 55322 216
= 55321 1
+ 54780 55314
+ 1 55325
+ 339 55316
+ 5 55327
= 55328 8
spec 55015 54789 55016
refl 55326
law 55331
subst 55329 55325 54991 55330 55332
spec 55022 55314 55023
subst 55324 55326 55256 55333 55334
refl 55320
law 55336
subst 55323 55319 55256 55335 55337
spec 55299 55314 55300
subst 55318 55320 55257 55338 55339
* 1 55251
+ 55303 55341
* 5 55253
+ 55306 55343
= 55344 1
+ 55251 55341
+ 55253 55343
= 55347 55297
= 55343 1
+ 52 55064
+ 28457 55066
= 55351 1
+ 1 55064
+ 5 55066
= 55354 8
refl 55353
law 55356
subst 55355 55064 54789 55073 55357
+ 1 55066
= 55351 55359
refl 55350
law 55361
subst 55360 52 1 51701 55362
subst 55352 55353 55314 55358 55363
spec 51708 54982 51709
subst 55349 55350 55314 55364 55365
refl 55346
law 55367
subst 55348 55341 55314 55366 55368
+ 1 55343
= 55344 55370
= 55306 1
+ 20330 55105
+ 20330 55107
= 55374 1
+ 51 55105
+ 51 55107
= 55377 216
refl 55376
law 55379
subst 55378 55105 54982 55134 55380
= 55374 55138
refl 55373
law 55383
subst 55382 20330 51 20354 55384
subst 55375 55376 55251 55381 55385
spec 20361 54982 20367
subst 55372 55373 55251 55386 55387
refl 55342
law 55389
subst 55371 55303 55251 55388 55390
subst 55345 55346 55315 55369 55391
spec 20390 55251 55161
subst 55313 55342 55315 55392 55393
subst 55313 55315 55257 55340 55394
refl 55310
law 55396
subst 55312 55304 55257 55395 55397
+ 1 55307
= 55308 55399
refl 55305
law 55401
subst 55400 55303 55251 55388 55402
subst 55309 55310 55258 55398 55403
* 28420 1
+ 55 20388
= 55405 55406
spec 20391 216 20392
spec 55407 55251 55408
subst 55255 55305 55258 55404 55409
subst 55255 55258 54796 55302 55410
* 193 1
s 55412
* 20716 55413
* 28420 54786
= 55415 55405
= 54786 1
+ 54982 51
+ 54986 51
= 55419 1
+ 51 54780
+ 1 55421
spec 53026 54780 53028
+ 54780 51
+ 1 55424
+ 339 51
+ 5 55426
= 55427 8
= 54849 55186
spec 15 54780 4778
spec 55429 51 55430
refl 55425
law 55432
subst 55428 55424 55421 55431 55433
spec 55022 51 55023
subst 55420 55425 55422 55434 55435
subst 55420 55422 55251 55423 55436
s 54982
= 1 55419
+ 54982 0
s 55440
+ 54986 0
s 55442
= 55443 193
add0 54982
law 55445
refl 55441
law 55447
subst 55444 55440 54982 55446 55448
addS 54982 0
law 55450
subst 55420 55441 55438 55449 55451
refl 55418
law 55453
subst 55439 55418 55438 55452 55454
= 54786 193
= 54785 1
* 216 1
* 12590 5
= 55459 1
+ 55 54780
+ 794 339
= 55462 55186
refl 55461
law 55464
subst 55463 55 1 52151 55465
spec 20390 1 55161
subst 55460 55461 54982 55466 55467
= 54785 64
refl 55412
law 55470
subst 55469 193 216 54099 55471
subst 55457 55458 54982 55468 55472
refl 55413
law 55474
subst 55456 55412 54982 55473 55475
subst 55417 55438 55418 55455 55476
subst 55417 55418 55251 55437 55477
refl 55414
law 55479
subst 55416 55413 55251 55478 55480
* 1 54786
= 54787 55482
s 193
= 47566 1
+ 216 51
+ 12590 51
= 55487 1
+ 51 24903
= 28544 216
refl 55489
law 55491
subst 55490 24903 216 54083 55492
spec 12593 51 54079
subst 55488 55489 20716 55493 55494
s 216
= 1 55487
+ 216 0
s 55498
s 31286
= 55500 193
add0 216
law 55502
refl 55499
law 55504
subst 55501 55498 216 55503 55505
addS 216 0
law 55507
subst 55488 55499 55496 55506 55508
refl 55486
law 55510
subst 55497 55486 55496 55509 55511
= 47566 193
refl 55484
law 55514
subst 55513 193 216 54099 55515
subst 55485 55496 55486 55512 55516
subst 55485 55486 20716 55495 55517
* 55484 55413
refl 55519
law 55520
subst 55483 55484 20716 55518 55521
subst 54788 55414 55252 55481 55522
subst 54788 55252 54796 55411 55523
subst 54788 54796 54798 55250 55524
subst 54783 193 5 54784 55525
mp 54776 54777 55526
intro 55527
mp 54773 4778 55528
intro 55529
gen 55530
mp 196 54766 55531
intro 55532
dne 55533
intro 55534
gen 55535
mp 347 54764 55536
intro 55537
spec 198 1 4778
spec 6808 1 6809
mp 283 55540 4778
subst 18248 1 0 4778 18268
mp 6806 55541 55542
intro 55543
mp 192 55539 55544
intro 55545
gen 55546
mp 338 55538 55547
intro 55548
= 8 222
imp 55550 89
all 55551
imp 55552 89
imp 55553 322
imp 283 55554
all 55555
imp 55556 326
imp 55557 89
imp 55558 89
imp 283 55559
imp 55560 89
imp 55561 89
all 55562
imp 55563 89
imp 334 55564
all 55565
= 8 0
imp 55567 89
all 55568
imp 55569 89
imp 55570 322
imp 283 55571
all 55572
imp 55573 200
imp 55574 89
imp 55575 89
imp 283 55576
imp 55577 89
imp 55578 89
all 55579
imp 55580 89
ind 334
= 59 168
imp 55583 89
all 55584
imp 55585 89
imp 55570 55586
imp 283 55587
all 55588
imp 102 89
imp 55589 55590
imp 55591 89
imp 55592 89
imp 220 55593
imp 55594 89
spec 55579 193 4778
mp 220 4778 6811
= 216 0
imp 55598 89
all 55599
imp 55600 89
spec 181 0 4778
imp 108 283
imp 279 55603
all 55604
spec 125 51 4778
spec 55605 1 55606
spec 55604 0 55607
mp 283 55608 4778
mp 55570 55609 4778
mp 55601 55602 55610
intro 55611
dne 55612
intro 55613
intro 55614
gen 55615
mp 55589 4778 55616
mp 102 55617 29873
intro 55618
mp 55592 55597 55619
intro 55620
mp 55595 55596 55621
intro 55622
mp 55581 55582 55623
= 8 561
imp 55625 89
all 55626
imp 55627 89
imp 55628 322
imp 283 55629
all 55630
imp 635 89
imp 55631 55632
imp 55633 89
imp 55634 89
imp 283 55635
imp 55636 89
imp 55637 89
all 55638
imp 55639 89
* 5 168
= 216 55641
imp 55642 89
all 55643
imp 55644 89
* 17 222
= 59 55646
imp 55647 89
all 55648
imp 55649 89
imp 55553 55650
imp 283 55651
all 55652
= 113 55641
imp 55654 89
all 55655
imp 55656 89
imp 55657 89
imp 55653 55658
imp 55659 89
imp 55660 89
imp 55645 55661
imp 55662 89
spec 55638 55228 4778
spec 290 1 4778
spec 289 6 55665
mp 283 55666 4778
mp 6823 55667 6825
mp 55645 4778 55668
imp 31214 89
= 70 112
imp 55671 89
all 55672
imp 55673 89
= 70 148
imp 55675 89
all 55676
imp 55677 89
imp 55674 55678
spec 303 1 4778
spec 302 5 55680
spec 55679 168 55681
imp 363 416
imp 283 55683
spec 55684 1 4778
mp 283 55685 4778
spec 305 17 40444
spec 209 168 50986
mp 55553 55688 4778
mp 55670 55689 4778
mp 226 55687 55690
mp 318 55686 55691
mp 322 55682 55692
mp 55650 4778 55693
intro 55694
= 64 55641
spec 55648 5 4778
= 28701 55646
subst 18248 1 168 4778 18268
= 227 29326
spec 66 168 4778
spec 55700 5 55701
subst 55698 168 1 55699 55702
mp 55696 55697 55703
intro 55704
mp 55650 4778 55705
intro 55706
mp 55670 55695 55707
intro 55708
dne 55709
intro 55710
intro 55711
gen 55712
mp 55653 4778 55713
= 8 55641
imp 55715 89
all 55716
imp 55717 89
spec 49497 1 49498
spec 22457 55228 55719
mp 121 55720 4778
spec 313 1 4778
spec 312 6 55722
mp 6823 55723 6825
mp 55718 55721 55724
mp 55657 55714 55725
intro 55726
mp 55660 55669 55727
intro 55728
mp 55663 55664 55729
intro 55730
intro 55731
mp 121 4778 4778
intro 55733
intro 55734
mp 327 4778 55735
intro 55736
dne 55737
mp 121 55732 55738
intro 55739
mp 325 4778 4778
intro 55741
intro 55742
mp 327 4778 55743
intro 55744
dne 55745
mp 325 55740 55746
intro 55747
mp 328 4778 4778
intro 55749
intro 55750
mp 330 4778 55751
intro 55752
dne 55753
mp 328 55748 55754
intro 55755
mp 330 4778 49664
intro 55757
dne 55758
mp 283 55756 55759
intro 55760
mp 331 55761 4778
mp 55640 4778 55762
intro 55763
gen 55764
mp 333 4778 55765
intro 55766
dne 55767
intro 55768
gen 55769
mp 55566 55624 55770
gen 55771
mp 336 55549 55772
intro 55773
+ 25464 1
= 55775 69
imp 55776 89
all 55777
imp 55778 89
= 25 25464
imp 55780 89
all 55781
imp 55782 89
= 113 20280
imp 55784 89
all 55785
imp 55786 89
+ 20280 1
= 55788 5
imp 55789 89
all 55790
imp 55791 89
imp 55792 121
imp 55787 55793
spec 22458 28457 22459
spec 55794 59 55795
= 5 28457
spec 27252 28457 27253
= 1 25464
refl 28457
law 55800
subst 55799 28457 5 28462 55801
mp 55797 55798 55802
mp 55783 55796 55803
= 55788 148
imp 55805 89
all 55806
imp 55807 89
imp 283 55808
imp 53193 55809
= 147 25485
imp 55811 89
all 55812
imp 55813 89
imp 108 55814
imp 51177 55815
all 55816
* 364 17
+ 55818 1
= 55819 148
imp 55820 89
all 55821
imp 55822 89
imp 108 55823
imp 18880 55824
all 55825
all 55826
spec 157 5 4778
spec 55827 5 55828
spec 55817 51 55829
spec 55810 1 55830
mp 49695 55831 49697
mp 283 55832 4778
mp 55779 55804 55833
intro 55834
gen 55835
gen 55836
mp 314 55774 55837
intro 55838
+ 21035 1
= 55840 28543
imp 55841 89
all 55842
imp 55843 89
= 25375 18
imp 55845 89
all 55846
imp 55847 89
imp 55848 22395
all 55849
spec 166 5 4778
spec 55850 1 55851
spec 164 51 55852
= 169 28543
imp 55854 89
all 55855
imp 55856 89
= 55840 168
imp 55858 89
all 55859
imp 55860 89
+ 20420 1
= 55862 222
imp 55863 89
all 55864
imp 55865 89
= 55862 5
imp 55867 89
all 55868
imp 55869 89
imp 16701 55870
imp 55866 55871
+ 12603 1
= 55873 17
imp 55874 89
all 55875
imp 55876 89
= 55873 5
imp 55878 89
all 55879
imp 55880 89
imp 108 55881
imp 55877 55882
all 55883
spec 125 28543 4778
spec 55884 6 55885
spec 55872 24903 55886
= 28543 6
imp 31229 55870
spec 110 28543 4778
spec 55889 6 55890
subst 31229 12590 6 31247 28548
mp 55888 55891 55892
mp 55861 55887 55893
= 7 28543
imp 55895 89
all 55896
imp 55897 89
= 665 168
imp 55899 89
all 55900
imp 55901 89
imp 186 16701
imp 55902 55903
spec 44313 193 44314
spec 55904 24903 55905
mp 173 55906 4778
= 193 24903
spec 40447 24903 40448
subst 54084 24903 216 54083 54097
subst 29600 216 24903 55910 54099
mp 55908 55909 55911
mp 55898 55907 55912
mp 55857 55894 55913
mp 55844 55853 55914
intro 55915
gen 55916
gen 55917
mp 307 55839 55918
intro 55919
= 20300 348
imp 55921 89
all 55922
imp 55923 89
* 112 64
= 55925 69
spec 55922 64 4778
* 127 52243
= 55928 1
* 292 5
* 25485 17
= 55931 28701
refl 55930
law 55933
subst 55932 292 17 4778 55934
= 1 55931
spec 52906 1 52907
spec 52457 5 55937
subst 55936 55930 55925 55938 55934
subst 55929 55930 69 55935 55939
mp 55926 55927 55940
intro 55941
mp 55924 4778 55942
intro 55943
gen 55944
mp 295 4778 55945
intro 55946
dne 55947
intro 55948
gen 55949
gen 55950
gen 55951
mp 304 55920 55952
intro 55953
+ 20330 1
= 55955 69
imp 55956 89
all 55957
imp 55958 89
= 216 20330
imp 55960 89
all 55961
imp 55962 89
= 55955 5
imp 55964 89
all 55965
imp 55966 89
imp 55967 283
imp 55963 55968
spec 55605 20330 55606
spec 55969 59 55970
= 51 20330
= 51 1
imp 55973 283
spec 110 51 4778
spec 55974 20330 55975
= 1 20330
refl 20330
law 55978
subst 55977 20330 51 20354 55979
mp 55972 55976 55980
mp 55963 55971 55981
= 55955 148
imp 55983 89
all 55984
imp 55985 89
imp 283 55986
imp 493 55987
= 51196 25485
imp 55989 89
all 55990
imp 55991 89
imp 108 55992
imp 359 55993
all 55994
spec 51211 5 51212
spec 55995 51 55996
spec 55988 1 55997
mp 279 55998 4778
mp 283 55999 4778
mp 55959 55982 56000
intro 56001
intro 56002
gen 56003
gen 56004
mp 291 55954 56005
intro 56006
imp 255 89
all 56008
= 50300 17
imp 56010 89
all 56011
imp 56012 89
imp 56013 89
imp 616 56014
imp 56015 89
imp 56016 89
all 56017
imp 56018 89
* 193 5
spec 239 56020 4778
spec 56019 17 56021
imp 624 89
all 56023
imp 56024 89
spec 56023 1 4778
imp 50307 624
* 381 1
+ 56028 5
= 56029 512
imp 56030 89
all 56031
imp 56032 89
imp 56033 89
imp 2739 56034
imp 56035 89
imp 56036 2748
all 56037
= 248 519
imp 56039 89
all 56040
imp 56041 89
imp 56042 89
imp 246 56043
imp 56044 89
= 519 257
imp 56046 89
all 56047
imp 56048 89
imp 56049 89
imp 246 56050
imp 56051 89
imp 56045 56052
all 56053
all 56054
spec 268 112 4778
spec 56055 17 56056
spec 56038 5 56057
spec 56027 1 56058
mp 255 56059 4778
mp 264 56026 56060
intro 56061
mp 56025 4778 56062
intro 56063
gen 56064
mp 56009 56022 56065
intro 56066
dne 56067
gen 56068
gen 56069
gen 56070
mp 275 56007 56071
intro 56072
mp 254 4778 50439
intro 56074
dne 56075
mp 246 4778 56076
mp 252 4778 4778
intro 56078
intro 56079
mp 254 4778 56080
intro 56081
dne 56082
spec 464 1 4778
= 1 50452
subst 56085 248 127 4778 50463
subst 36602 248 257 50464 56086
mp 258 56084 56087
intro 56088
mp 466 4778 56089
intro 56090
gen 56091
mp 251 56083 56092
intro 56093
dne 56094
mp 261 56077 56095
intro 56096
intro 56097
gen 56098
gen 56099
gen 56100
gen 56101
mp 269 56073 56102
intro 56103
= 228 168
imp 56105 89
all 56106
imp 56107 89
imp 56108 89
imp 226 56109
imp 56110 89
imp 56111 89
all 56112
imp 56113 89
imp 238 56114
all 56115
+ 54767 5
= 56117 0
imp 56118 89
all 56119
imp 56120 89
imp 56121 89
imp 16313 56122
imp 56123 89
imp 56124 89
all 56125
imp 56126 89
ind 238
+ 58 0
= 56129 0
imp 56130 89
all 56131
imp 56132 89
imp 56133 89
imp 220 56134
imp 56135 89
spec 56125 0 4778
* 193 0
+ 56138 0
= 56139 0
spec 56131 0 4778
* 6 0
+ 56142 0
= 56143 1
mul0 193
law 56145
add0 56138
law 56147
subst 56144 56138 0 56146 56148
mp 56140 56141 56149
intro 56150
mp 56133 55597 56151
intro 56152
mp 56136 56137 56153
intro 56154
mp 56127 56128 56155
+ 571 5
= 56157 222
imp 56158 89
all 56159
imp 56160 89
imp 56161 89
imp 7537 56162
imp 56163 89
imp 56164 89
all 56165
imp 56166 89
mp 232 4778 4778
intro 56168
intro 56169
mp 234 4778 56170
intro 56171
dne 56172
+ 50498 5
= 56174 561
imp 56175 89
all 56176
imp 56177 89
imp 56178 89
imp 7556 56179
imp 56180 89
imp 56181 89
all 56182
imp 56183 89
= 6 222
imp 56185 89
= 47363 561
imp 56187 89
all 56188
imp 56189 89
+ 571 168
= 56191 222
imp 56192 89
all 56193
imp 56194 89
imp 56195 89
imp 56190 56196
imp 56197 89
spec 56182 6 4778
imp 31227 89
= 4837 5
imp 56201 89
all 56202
imp 56203 89
imp 56200 56204
imp 16701 56205
spec 210 6 4778
spec 56206 222 56207
mp 17315 56208 4778
mp 56186 56209 4778
mp 56190 4778 56210
+ 227 6
= 56212 168
spec 56193 1 4778
+ 568 168
= 56215 1
s 228
s 50485
= 56218 193
refl 56217
law 56220
subst 56219 228 17 4778 56221
addS 227 5
law 56223
subst 56216 56217 168 56222 56224
mp 56213 56214 56225
intro 56226
mp 56195 56211 56227
intro 56228
mp 56198 56199 56229
intro 56230
mp 56184 4778 56231
intro 56232
+ 571 0
= 56234 222
imp 56235 89
all 56236
imp 56237 89
imp 56238 89
imp 51185 56239
imp 56240 89
spec 56182 0 4778
spec 220 112 4778
mp 51185 4778 56243
* 222 193
+ 56245 0
= 56246 168
spec 56236 193 4778
+ 50903 0
= 56249 1
+ 227 222
= 50749 1
+ 64 1
+ 64 168
= 56253 56254
subst 31214 6 222 4778 31246
refl 222
law 56257
subst 20154 222 6 56256 56258
+ 58 6
refl 56260
law 56261
subst 56255 6 222 56259 56262
subst 56252 56212 168 56225 56263
mulS 222 1
law 56265
add0 56245
law 56267
subst 56250 56245 56251 56266 56268
subst 56250 56251 168 56264 56269
mp 56247 56248 56270
intro 56271
mp 56238 56244 56272
intro 56273
mp 56241 56242 56274
intro 56275
mp 56184 4778 56276
intro 56277
mp 56186 56233 56278
intro 56279
dne 56280
mp 56184 4778 56281
intro 56282
gen 56283
mp 231 56173 56284
intro 56285
dne 56286
intro 56287
mp 234 4778 50640
intro 56289
dne 56290
mp 226 56288 56291
mp 56167 4778 56292
intro 56293
gen 56294
mp 237 4778 56295
intro 56296
dne 56297
intro 56298
gen 56299
mp 56116 56156 56300
gen 56301
mp 240 56104 56302
intro 56303
imp 97 220
spec 175 0 4778
spec 56305 1 56306
mp 97 56307 53159
gen 56308
mp 221 56304 56309
intro 56310
spec 44313 1 44314
spec 16703 5 56312
spec 45957 1 45958
mp 108 56314 4778
mp 187 56315 4778
mp 186 56313 56316
mp 204 56317 4778
mp 45358 45359 56318
intro 56319
dne 56320
intro 56321
intro 56322
gen 56323
gen 56324
mp 215 56311 56325
intro 56326
mp 192 55539 4778
spec 718 1 4778
= 48864 1
= 1 133
refl 135
law 56332
subst 56331 135 17 4778 56333
subst 20125 17 135 56334 20160
= 48864 128
+ 51 21038
+ 112 193
+ 127 6
= 1 56339
= 56339 1
+ 127 12590
= 56342 1
+ 51 25374
= 56344 216
refl 21046
law 56346
subst 56345 113 21038 31584 56347
spec 20216 1 20222
subst 56343 21046 56337 56348 56349
= 56339 128
refl 56338
law 56352
subst 56351 193 216 54099 56353
subst 56341 21097 56337 56350 56354
subst 56340 56338 56337 56355 56353
+ 12548 5
= 56357 1
spec 20233 1 20234
subst 56358 21046 56337 56348 56359
= 48864 13
refl 665
law 56362
subst 56361 222 20180 20469 56363
subst 56330 21045 56337 56360 56364
subst 56330 56337 56338 56356 56365
subst 56336 193 5 54784 56366
subst 56330 135 17 56335 56367
mp 784 56329 56368
intro 56369
mp 720 4778 56370
intro 56371
gen 56372
mp 196 56328 56373
intro 56374
dne 56375
mp 787 4778 56376
intro 56377
= 112 113
= 1 20455
refl 21145
law 56381
subst 56380 21145 17 21149 56382
subst 56379 0 1 55542 56383
subst 1720 25 5 4778 56384
mp 37 4778 56385
intro 56386
dne 56387
mp 787 4778 56388
intro 56389
mp 192 56378 56390
intro 56391
dne 56392
mp 787 4778 56393
intro 56394
gen 56395
mp 107 4778 56396
intro 56397
dne 56398
intro 56399
intro 56400
gen 56401
gen 56402
mp 211 56327 56403
intro 56404
= 8 168
imp 56406 89
all 56407
imp 56408 89
imp 774 56409
all 56410
imp 206 56411
all 56412
imp 97 89
imp 56414 55570
all 56415
ind 206
mp 97 4778 53159
intro 56418
dne 56419
intro 56420
gen 56421
mp 56416 56417 56422
= 25 222
imp 56424 89
all 56425
imp 56426 89
spec 174 17 31136
imp 55632 363
spec 56429 1 4778
imp 635 29966
spec 175 17 4778
spec 56431 1 56432
mp 121 56433 4778
subst 18913 193 5 54784 56434
mp 787 4778 56435
intro 56436
mp 326 56430 56437
mp 318 56428 56438
subst 55628 193 5 54784 56439
mp 56427 4778 56440
intro 56441
gen 56442
mp 196 56328 56443
intro 56444
dne 56445
mp 56409 4778 56446
intro 56447
spec 97 6 4778
subst 55553 0 1 55542 56449
mp 56409 4778 56450
intro 56451
mp 192 56448 56452
intro 56453
dne 56454
intro 56455
gen 56456
intro 56457
gen 56458
mp 56413 56423 56459
mp 207 56405 56460
intro 56461
= 193 0
imp 56463 89
imp 1738 89
all 56465
imp 56466 89
imp 56464 56467
imp 198 56468
all 56469
imp 5266 89
imp 5269 89
all 56472
imp 56473 89
imp 56471 56474
ind 198
mp 5266 4778 15981
intro 56477
dne 56478
intro 56479
mp 56475 56476 56480
= 193 193
spec 56465 1 4778
mp 56482 56483 29636
intro 56484
intro 56485
intro 56486
gen 56487
mp 56470 56481 56488
mp 199 56462 56489
intro 56490
mp 186 56313 4778
spec 110 1 4778
spec 109 5 56493
mp 18248 56494 18706
mp 204 56492 56495
mp 45358 45359 56496
intro 56497
intro 56498
gen 56499
gen 56500
mp 190 56491 56501
intro 56502
nz 1
law 56504
+ 5 193
= 56506 31230
+ 1 6
= 56508 31289
= 6 0
imp 56509 56510
+ 1 168
= 56512 13
= 168 5
imp 56513 56514
all 56515
spec 46 193 4778
spec 56516 0 56517
spec 56511 5 56518
+ 17 6
= 56520 1
= 1 21145
refl 31230
law 56523
subst 56522 31230 5 31234 56524
subst 54059 5 31230 56525 4778
+ 17 12590
= 56527 1
spec 28554 1 28560
subst 56528 12592 54056 54066 56529
= 56520 25
refl 56506
law 56532
subst 56531 193 216 54099 56533
subst 56521 53025 54056 56530 56534
subst 56521 54056 7 54077 56535
subst 56521 7 31230 56526 56536
mp 56507 56519 56537
mp 56463 56505 56538
mp 89 4778 56539
intro 56540
gen 56541
mp 179 4778 56542
intro 56543
dne 56544
intro 56545
gen 56546
mp 182 56503 56547
intro 56548
spec 55900 1 4778
= 48858 193
= 1 135
refl 25
law 56553
subst 56552 25 5 4778 56554
subst 18703 5 25 56555 18705
+ 51 42
= 1 778
= 778 1
+ 42 51
+ 5 112
+ 56561 51
= 56562 1
+ 1 21012
spec 53026 17 53028
+ 1 21035
+ 5 20420
= 56567 8
refl 56566
law 56569
subst 56568 21035 21012 21041 56570
+ 56561 1
= 56572 28556
spec 22 17 51600
spec 56573 51 56574
subst 56563 56566 56564 56571 56575
subst 56563 56564 56557 56565 56576
s 42
= 1 56562
+ 42 0
s 56580
+ 56561 0
s 56582
= 56583 193
add0 42
law 56585
refl 56581
law 56587
subst 56584 56580 42 56586 56588
addS 42 0
law 56590
subst 56563 56581 56578 56589 56591
refl 56560
law 56593
subst 56579 56560 56578 56592 56594
= 778 193
spec 21039 1 21040
refl 48911
law 56598
subst 56596 25 42 56597 56599
subst 56559 56578 56560 56595 56600
subst 56559 56560 56557 56577 56601
subst 56558 48911 56557 56602 56599
+ 20180 5
= 56604 1
+ 51 135
= 56606 216
refl 28553
law 56608
subst 56607 25 42 56597 56609
spec 21047 1 21048
subst 56605 28553 56557 56610 56611
= 48858 13
refl 169
law 56614
subst 56613 168 21012 21159 56615
subst 48916 54067 56557 56612 56616
subst 48916 56557 48911 56603 56617
subst 56551 25 5 56556 56618
mp 170 56550 56619
intro 56620
mp 55902 4778 56621
intro 56622
gen 56623
mp 107 4778 56624
intro 56625
dne 56626
intro 56627
gen 56628
gen 56629
mp 176 56549 56630
intro 56631
spec 130 1 4778
+ 113 5
= 56634 18
= 25375 113
= 25374 112
imp 56636 56637
= 49196 8
= 31368 5
imp 56639 56640
all 56641
spec 40 113 4778
spec 56642 17 56643
spec 56638 5 56644
+ 25374 17
= 56646 1
+ 1 56561
+ 133 5
= 1 56649
= 56649 1
+ 17 127
+ 56652 5
= 56653 1
+ 5 21038
spec 32 112 51868
+ 17 25374
= 56657 25
refl 28556
law 56659
subst 56658 113 21038 31584 56660
+ 56652 1
+ 17 128
= 56662 56663
spec 28634 112 28635
spec 56664 1 56665
subst 56654 28556 56655 56661 56666
subst 56654 56655 56648 56656 56667
= 56649 13
spec 20425 5 20426
refl 159
law 56671
subst 56669 135 56561 56670 56672
subst 56651 56572 56648 56668 56673
subst 56650 159 56648 56674 56672
+ 21038 5
+ 5 127
+ 56677 17
= 56678 1
+ 1 135
+ 5 133
= 56681 8
refl 56680
law 56683
subst 56682 135 56561 56670 56684
+ 56677 1
= 56686 21100
spec 22 112 51600
spec 56687 5 56688
subst 56679 56680 56648 56685 56689
= 56646 42
refl 56634
law 56692
subst 56691 113 21038 31584 56693
subst 56647 56676 56648 56690 56694
subst 56647 56648 159 56675 56695
subst 56647 159 18 4778 56696
mp 56635 56645 56697
mp 114 56633 56698
intro 56699
mp 132 4778 56700
intro 56701
gen 56702
mp 162 4778 56703
intro 56704
dne 56705
intro 56706
gen 56707
gen 56708
gen 56709
mp 167 56632 56710
intro 56711
= 46404 146
imp 56713 89
all 56714
imp 56715 89
= 46416 46246
imp 56717 89
all 56718
imp 56719 89
+ 1127 20300
+ 46246 56721
= 56722 146
spec 56718 56721 4778
+ 46317 64
+ 46265 56725
= 56726 966
= 1 1168
refl 475
law 56729
subst 56728 475 127 4778 56730
subst 50454 127 475 56731 50456
* 1168 5
+ 46317 56733
+ 46265 56734
* 1168 1
= 56735 56736
subst 31583 113 17 4778 31586
subst 20125 17 113 56738 20160
= 56735 1
+ 1127 1023
+ 41128 56741
+ 64 56742
* 475 113
* 1168 25374
= 1 56745
= 56745 1
+ 5 364
* 56748 21038
+ 17 512
* 56750 56677
= 56751 1
+ 64 1127
+ 41128 1023
+ 56753 56754
+ 52243 46317
+ 813 46542
+ 56756 56757
= 56758 1
+ 1127 56754
+ 64 56760
+ 46317 56757
+ 52243 56762
= 56763 52260
+ 46317 51531
+ 813 46318
= 56765 56766
spec 54481 41128 54482
spec 56767 1023 56768
refl 56761
law 56770
subst 56764 56760 56742 56769 56771
+ 56756 1
+ 52243 46318
= 56773 56774
spec 52370 1127 52371
spec 56775 56754 56776
subst 56759 56761 56743 56772 56777
* 5 21038
* 364 21038
+ 56779 56780
* 17 56677
* 512 56677
+ 56782 56783
= 56784 1
+ 56753 56780
+ 56756 56783
= 56787 56773
= 56783 1
+ 20305 46246
+ 52068 46265
= 56791 1
+ 41128 46246
+ 813 46265
= 56794 51531
spec 52075 112 52076
refl 56793
law 56797
subst 56795 46246 1023 56796 56798
+ 1 46265
= 56791 56800
refl 56790
law 56802
subst 56801 20305 41128 52077 56803
subst 56792 56793 56754 56799 56804
* 512 8
+ 52068 52074
= 56806 56807
* 519 8
* 519 5
+ 56810 54599
= 56809 56811
all 56812
spec 74 364 4778
spec 56813 1 56814
spec 56808 112 56815
subst 56789 56790 56754 56805 56816
refl 56786
law 56818
subst 56788 56780 56754 56817 56819
+ 1 56783
= 56784 56821
= 56782 1
+ 59 1127
+ 69 46317
= 56825 46319
refl 56824
law 56827
subst 56826 59 64 53573 56828
spec 28478 1 28479
spec 72 112 56830
subst 56823 56824 56753 56829 56831
refl 56781
law 56833
subst 56822 56779 56753 56832 56834
subst 56785 56786 56755 56820 56835
* 56750 1
+ 70 52074
= 56837 56838
* 135 1
+ 292 59
= 56840 56841
all 56842
spec 80 5 4778
spec 56843 364 56844
spec 56839 21038 56845
subst 56752 56781 56755 56836 56846
subst 56752 56755 56743 56778 56847
* 56748 113
* 56750 25374
= 56850 56837
refl 56849
law 56852
subst 56851 113 21038 31584 56853
* 1 25374
= 56745 56855
spec 42645 5 42646
refl 56744
law 56858
subst 56856 475 56748 56857 56859
subst 56747 56849 56749 56854 56860
subst 56747 56749 56743 56848 56861
subst 56746 56744 56743 56862 56859
+ 41128 1127
+ 64 56864
+ 1023 56865
+ 813 46317
+ 52243 56867
+ 46542 56868
= 56869 1
+ 1023 56864
+ 64 56871
+ 46542 56867
+ 52243 56873
= 56874 52260
= 56873 1
+ 1023 1127
+ 41128 56877
+ 46542 46317
+ 813 56879
= 56880 51531
+ 46542 1
+ 1 46542
= 56882 56883
spec 15 1023 4778
spec 56884 1127 56885
refl 56878
law 56887
subst 56881 56877 56741 56886 56888
+ 46542 51531
+ 813 56882
= 56890 56891
+ 47146 8
+ 47146 1
+ 5 56894
= 56893 56895
all 56896
spec 34 1023 4778
spec 56897 41128 56898
spec 56892 1127 56899
subst 56876 56878 56742 56889 56900
refl 56872
law 56902
subst 56875 56871 56742 56901 56903
+ 46542 52260
+ 52243 56882
= 56905 56906
spec 56897 64 56898
spec 56907 56864 56908
subst 56870 56872 56743 56904 56909
* 475 1
+ 1127 56911
+ 1023 56912
+ 46542 56734
= 56914 56882
= 56734 1
+ 64 41128
+ 1127 56917
+ 52243 813
+ 46317 56919
= 56920 1
+ 1127 41128
+ 64 56922
+ 46317 813
+ 52243 56924
= 56925 52260
spec 46320 41128 46321
refl 56923
law 56928
subst 56926 56922 56864 56927 56929
+ 46317 52260
= 56931 56774
spec 54481 64 54482
spec 56932 41128 56933
subst 56921 56923 56865 56930 56934
= 56734 46318
= 56733 1
* 56748 1
* 56750 5
= 56939 1
+ 59 20305
+ 69 52068
= 56942 1
+ 64 20305
+ 52243 52068
= 56945 52260
refl 56944
law 56947
subst 56946 20305 41128 52077 56948
= 56942 52081
refl 56941
law 56951
subst 56950 59 64 53573 56952
subst 56943 56944 56917 56949 56953
spec 56839 1 56845
subst 56940 56941 56917 56954 56955
= 56733 64
refl 56911
law 56958
subst 56957 475 56748 56857 56959
subst 56937 56938 56917 56956 56960
refl 56912
law 56962
subst 56936 56911 56917 56961 56963
subst 56916 56918 56865 56935 56964
refl 56913
law 56966
subst 56915 56912 56865 56965 56967
+ 1 56734
= 56735 56969
+ 46246 56912
refl 56971
law 56972
subst 56970 46246 1023 56796 56973
subst 56740 56913 56866 56968 56974
subst 56740 56866 56743 56910 56975
subst 56740 56743 56744 56863 56976
subst 56737 113 17 56739 56977
subst 56727 475 127 56732 56978
mp 56723 56724 56979
intro 56980
mp 56720 4778 56981
intro 56982
gen 56983
mp 116 4778 56984
intro 56985
dne 56986
mp 56716 4778 56987
intro 56988
gen 56989
mp 131 4778 56990
intro 56991
dne 56992
intro 56993
intro 56994
gen 56995
gen 56996
gen 56997
gen 56998
mp 158 56712 56999
intro 57000
+ 42531 1
= 57002 133
imp 57003 89
all 57004
imp 57005 89
+ 1535 1
= 57007 42531
imp 57008 89
all 57009
imp 57010 89
+ 42531 8
= 57012 133
spec 57009 8 4778
+ 1535 18
= 57015 21038
+ 1168 1
= 57015 57017
= 57015 1
+ 5 42539
+ 1 57020
+ 475 113
+ 1168 25374
= 1 57023
= 57023 1
+ 56748 21038
+ 56750 56677
= 57027 1
+ 1 42539
+ 5 57029
spec 32 42539 51868
+ 364 21038
+ 5 57032
+ 512 56677
+ 17 57034
= 57035 25
= 57034 1
+ 1 42531
+ 5 1535
= 57039 8
refl 57038
law 57041
subst 57040 42531 42539 42647 57042
spec 42559 1 42560
spec 12674 112 57044
subst 57037 57038 57029 57043 57045
refl 57033
law 57047
subst 57036 57032 57029 57046 57048
+ 56750 1
+ 17 4478
= 57050 57051
spec 28634 364 28635
spec 57052 21038 57053
subst 57028 57033 57030 57049 57054
subst 57028 57030 57021 57031 57055
+ 56748 113
+ 56750 25374
= 57058 57050
refl 57057
law 57060
subst 57059 113 21038 31584 57061
+ 1 25374
= 57023 57063
refl 57022
law 57065
subst 57064 475 56748 56857 57066
subst 57025 57057 57026 57062 57067
subst 57025 57026 57021 57056 57068
subst 57024 57022 57021 57069 57066
+ 42539 13
+ 39885 51609
= 57072 1
+ 1 56748
+ 112 57074
+ 5 56750
+ 127 57076
= 57077 1
+ 112 56748
+ 1 57079
+ 127 56750
+ 5 57081
= 57082 8
+ 127 25
= 57084 56663
spec 20220 5 20221
spec 57085 364 57086
refl 57080
law 57088
subst 57083 57079 57020 57087 57089
spec 21101 56748 52011
subst 57078 57080 57021 57090 57091
+ 364 13
+ 112 57093
+ 512 51609
+ 127 57095
= 57096 128
= 57095 1
+ 1 475
+ 5 1168
= 57100 8
refl 57099
law 57102
subst 57101 475 56748 56857 57103
spec 12674 5 57044
subst 57098 57099 57074 57104 57105
refl 57094
law 57107
subst 57097 57093 57074 57106 57108
spec 42572 13 42573
subst 57073 57094 57075 57109 57110
subst 57073 57075 57021 57092 57111
+ 42539 8
+ 39885 18
= 57114 42571
refl 57113
law 57116
subst 57115 8 13 51814 57117
+ 1 18
= 57015 57119
refl 57012
law 57121
subst 57120 42531 42539 42647 57122
subst 57019 57113 57071 57118 57123
subst 57019 57071 57021 57112 57124
subst 57019 57021 57022 57070 57125
subst 57018 113 17 56739 57126
subst 57016 475 127 56732 57127
mp 57013 57014 57128
intro 57129
mp 57011 4778 57130
intro 57131
gen 57132
mp 116 4778 57133
intro 57134
dne 57135
mp 57006 4778 57136
intro 57137
gen 57138
mp 131 4778 57139
intro 57140
dne 57141
intro 57142
intro 57143
gen 57144
gen 57145
gen 57146
gen 57147
mp 145 57001 57148
intro 57149
= 21099 17
spec 18878 8 4778
+ 364 18
= 57153 1
= 57153 13
= 1 31368
subst 57156 25374 112 4778 49320
subst 33722 112 25374 57157 33897
+ 1 56677
+ 31368 5
= 1 57160
= 57160 1
+ 49501 5
= 57163 1
+ 5 20424
spec 32 127 51868
+ 17 475
= 57167 25
refl 21100
law 57169
subst 57168 128 20424 31141 57170
+ 49501 1
+ 17 12604
= 57172 57173
spec 28634 127 28635
spec 57174 1 57175
subst 57164 21100 57165 57171 57176
subst 57164 57165 57159 57166 57177
= 57160 13
spec 12606 5 12607
refl 25375
law 57181
subst 57179 25374 56677 57180 57182
subst 57162 56686 57159 57178 57183
subst 57161 25375 57159 57184 57182
+ 127 13
+ 364 51609
= 57187 1
+ 5 31368
= 57189 8
refl 57063
law 57191
subst 57190 25374 56677 57180 57192
spec 12675 1 12676
spec 20219 5 57194
subst 57188 57063 57159 57193 57195
= 57153 12604
refl 21099
law 57198
subst 57197 8 13 51814 57199
subst 57154 57186 57159 57196 57200
subst 57154 57159 25375 57185 57201
subst 57155 25374 112 57158 57202
subst 57154 113 17 56739 57203
mp 57151 57152 57204
intro 57205
mp 18880 4778 57206
intro 57207
gen 57208
mp 116 4778 57209
intro 57210
dne 57211
mp 22395 4778 57212
intro 57213
gen 57214
mp 116 4778 57215
intro 57216
dne 57217
intro 57218
intro 57219
gen 57220
gen 57221
gen 57222
mp 126 57150 57223
intro 57224
= 31230 1
spec 106 0 4778
= 21145 1
subst 57228 5 1 4778 31234
mp 57226 57227 57229
intro 57230
intro 57231
gen 57232
gen 57233
mp 111 57225 57234
intro 57235
= 24903 193
spec 100 51 4778
subst 2015 193 216 54099 29636
subst 54085 216 193 57239 54083
mp 57237 57238 57240
intro 57241
gen 57242
mp 103 57236 57243
intro 57244
spec 95 1 4778
spec 3 1 4778
mp 3 57246 57247
intro 57248
gen 57249
mp 98 57245 57250
intro 57251
= 31289 1
spec 90 0 4778
mp 57253 57254 54089
intro 57255
gen 57256
mp 93 57252 57257
intro 57258
* 69 193
* 5 193
* 17 57261
= 57260 57262
imp 84 57263
all 57264
* 59 0
* 5 29111
= 57266 57267
ind 84
* 69 0
= 57270 1
* 5 0
* 17 0
= 57273 70
= 1 57272
mul0 1
law 57276
refl 29111
law 57278
subst 57275 29111 0 57277 57279
refl 57272
law 57281
subst 57274 0 29111 57280 57282
= 1 57273
mul0 5
law 57285
subst 57284 57272 0 57286 57282
subst 6806 57272 57267 57283 57287
mul0 59
law 57289
subst 57271 0 57267 57288 57290
mp 57268 57269 57291
* 348 6
= 57293 1
+ 82 69
* 348 5
+ 57296 348
= 57297 1
+ 83 69
+ 54706 348
= 57300 1
+ 59 5
* 17 57302
+ 69 17
* 112 57304
= 57305 292
* 17 6
= 1 57307
mulS 5 1
law 57309
refl 57261
law 57311
subst 57308 57261 57302 57310 57312
refl 57303
law 57314
subst 57306 57302 57261 57313 57315
= 1 57305
+ 69 1
* 112 57318
+ 54706 292
= 57319 57320
spec 25488 59 25489
spec 57321 5 57322
subst 57317 57303 57299 57323 57315
subst 57301 57303 57262 57316 57324
= 57297 53869
refl 57295
law 57327
subst 57326 82 83 4778 57328
subst 57298 57299 57262 57325 57329
mulS 69 1
law 57331
subst 57294 57295 57262 57330 57332
intro 57333
gen 57334
mp 57265 57292 57335
gen 57336
gen 57337
mp 87 57259 57338
intro 57339
* 4064 5
= 57341 1
* 1 18
* 5 4064
= 57344 1
+ 28701 64
+ 1127 52243
= 57347 1
+ 70 64
+ 148 52243
+ 148 1
= 57350 57351
spec 66 1 4778
spec 65 5 57353
refl 57349
law 57355
subst 57352 64 59 57354 57356
+ 1 52243
= 57347 57358
spec 65 17 57353
refl 57346
law 57361
subst 57359 28701 70 57360 57362
subst 57348 57349 77 57357 57363
* 5 113
+ 1127 59
= 57365 57366
spec 73 17 51693
spec 57367 5 57368
subst 57345 57346 77 57364 57369
* 4064 1
* 1 4064
= 57371 57372
spec 66 18 4778
spec 57373 1 57374
subst 57342 57343 77 57370 57375
gen 57376
gen 57377
gen 57378
mp 81 57340 57379
intro 57380
* 17 56506
* 17 193
+ 69 57383
= 57382 57384
imp 72 57385
all 57386
* 5 31289
+ 59 57272
= 57388 57389
ind 72
* 17 31230
= 57392 1
= 69 1
+ 59 0
+ 69 0
= 57396 57318
refl 57395
law 57398
subst 57397 0 57272 57287 57399
= 1 57396
add0 59
law 57402
subst 57401 57395 59 57403 57399
subst 57394 57395 57389 57400 57404
= 57392 70
refl 57388
law 57407
subst 57406 31289 1 54089 57408
subst 57393 59 57389 57405 57409
mp 57390 57391 57410
* 112 56520
= 57412 1
* 17 9
* 112 36578
= 57415 1
+ 68 17
* 112 18
+ 57418 112
= 57419 1
+ 71 17
+ 348 148
+ 57422 112
= 57423 1
+ 70 17
+ 69 57425
+ 148 112
+ 348 57427
+ 348 1
= 57428 57429
* 112 6
= 1 57431
mulS 17 1
law 57433
refl 57383
law 57435
subst 57432 57383 57425 57434 57436
refl 57426
law 57438
subst 57430 57425 57383 57437 57439
+ 57422 1
+ 348 57351
= 57441 57442
+ 52216 5
+ 57444 1
+ 52216 8
= 57445 57446
all 57447
spec 23 69 4778
spec 57448 70 57449
spec 57443 17 57450
subst 57424 57426 57384 57440 57451
= 57419 21038
refl 57417
law 57454
subst 57453 68 71 4778 57455
subst 57420 57421 57384 57452 57456
mulS 17 8
law 57458
subst 57416 57417 57384 57457 57459
= 57412 292
addS 5 1
law 57462
refl 57382
law 57464
subst 57461 56506 9 57463 57465
subst 57413 57414 57384 57460 57466
intro 57467
gen 57468
mp 57387 57411 57469
gen 57470
gen 57471
mp 75 57381 57472
intro 57473
= 57261 56020
imp 65 57475
all 57476
= 29111 48
ind 65
= 57272 1
* 0 5
= 1 57481
spec 49 1 4778
refl 48
law 57484
subst 57482 48 0 57483 57485
subst 57480 0 48 57486 57277
mp 57478 57479 57487
= 57307 1
= 57304 1
+ 64 5
* 6 17
= 1 57492
spec 62 1 4778
spec 61 5 57494
refl 56020
law 57496
subst 57493 56020 57491 57495 57497
= 57304 42
refl 57302
law 57500
subst 57499 59 64 4778 57501
subst 57490 57491 56020 57498 57502
subst 57489 57302 56020 57503 57310
intro 57504
gen 57505
mp 57477 57488 57506
gen 57507
mp 67 57474 57508
intro 57509
* 6 193
+ 57261 193
= 57511 57512
imp 61 57513
all 57514
+ 29111 0
= 56138 57516
ind 61
= 56142 1
+ 57272 0
= 1 57520
add0 29111
law 57522
refl 57516
law 57524
subst 57521 57516 29111 57523 57525
subst 6806 29111 57516 57526 57280
subst 57519 0 57516 57527 56146
mp 57517 57518 57528
* 168 6
= 57530 1
+ 54294 168
= 57532 1
+ 60 6
+ 69 5
+ 57535 168
= 57536 1
+ 60 5
s 57538
+ 57535 17
s 57540
= 57541 1
+ 57302 1
s 57543
+ 57304 5
s 57545
= 57546 1
+ 57302 193
+ 57304 6
= 57549 56508
refl 57548
law 57551
subst 57550 57302 57261 57313 57552
= 1 57549
addS 57302 1
law 57555
subst 57554 57548 57544 57556 57552
subst 57547 57548 57512 57553 57557
= 57541 193
+ 57535 1
+ 57318 5
= 57560 57561
+ 445 1
+ 57429 5
= 57563 57564
all 57565
spec 29 59 4778
spec 57566 1 57567
spec 57562 5 57568
refl 57539
law 57570
subst 57559 57538 57543 57569 57571
subst 57542 57544 57512 57558 57572
addS 60 5
law 57574
subst 57537 57539 57512 57573 57575
= 57532 56512
subst 57577 58 60 4778 56262
subst 57533 57534 57512 57576 57578
mulS 6 1
law 57580
subst 57531 56260 57512 57579 57581
intro 57582
gen 57583
mp 57515 57529 57584
gen 57585
mp 63 57510 57586
intro 57587
* 51 193
= 57589 193
imp 56 57590
all 57591
* 51 0
= 57593 0
ind 56
mul0 51
law 57596
mp 57594 57595 57597
* 51 6
= 57599 1
+ 55 51
+ 794 51
= 57602 1
+ 55 0
s 57604
+ 794 0
s 57606
= 57607 1
s 55
= 795 193
refl 57609
law 57611
subst 57610 55 1 4778 57612
= 57607 193
add0 55
law 57615
refl 57605
law 57617
subst 57614 57604 55 57616 57618
subst 57608 57609 193 57613 57619
addS 55 0
law 57621
subst 57603 57605 193 57620 57622
mulS 51 1
law 57624
subst 57600 57601 193 57623 57625
intro 57626
gen 57627
mp 57592 57598 57628
mp 57 57588 57629
intro 57630
= 28457 1
+ 29111 1
+ 57272 5
= 57634 1
= 57634 13
refl 57633
law 57637
subst 57636 29111 0 57277 57638
subst 57635 2 1 57247 57639
mulS 1 0
law 57641
subst 57632 57633 1 57640 57642
gen 57643
mp 54 57631 57644
intro 57645
* 0 193
= 57647 0
imp 49 57648
all 57649
* 0 0
= 57651 0
ind 49
mul0 0
law 57654
mp 57652 57653 57655
* 0 6
= 57657 1
+ 48 0
+ 57481 0
= 57660 1
add0 48
law 57662
subst 57661 48 0 4778 57663
mulS 0 1
law 57665
subst 57658 57659 0 57664 57666
intro 57667
gen 57668
mp 57650 57656 57669
mp 50 57646 57670
intro 57671
= 113 25
imp 57673 18567
= 128 8
imp 57675 1719
all 57676
spec 40 17 4778
spec 57677 5 57678
spec 57674 1 57679
= 135 1
= 56561 1
spec 14 5 54082
subst 57682 13 8 57683 4778
subst 57681 42 8 57684 56597
mp 36 57680 57685
intro 57686
gen 57687
gen 57688
gen 57689
mp 47 57672 57690
intro 57691
+ 17 193
= 57693 56506
imp 57694 37
imp 38 57695
all 57696
= 31230 31289
imp 57698 104
ind 38
subst 57228 31289 1 54089 4778
subst 18247 31230 1 57701 56525
intro 57702
mp 57699 57700 57703
= 48911 9
inj 25 8
law 57706
+ 112 6
= 57708 1
subst 57709 56506 9 57463 4778
= 1 57708
addS 17 1
law 57712
refl 57693
law 57714
subst 57711 57693 48911 57713 57715
subst 56559 57693 9 57710 57716
mp 57705 57707 57717
mp 36 4778 57718
intro 57719
intro 57720
gen 57721
mp 57697 57704 57722
gen 57723
gen 57724
mp 41 57692 57725
intro 57726
+ 112 18
= 57728 1
+ 4064 5
= 57730 1
+ 51609 1
+ 31471 1
= 57733 52287
spec 28634 17 28635
spec 57734 1 57735
= 57730 13
spec 21039 5 21040
refl 19
law 57739
subst 57737 18 51609 57738 57740
subst 57731 57732 31 57736 57741
= 1 57730
+ 4064 1
= 57744 52286
spec 25377 5 25378
spec 57745 1 57746
subst 57743 19 20 57747 57740
subst 57729 19 31 57742 57748
gen 57749
gen 57750
gen 57751
mp 35 57727 57752
intro 57753
+ 17 13
+ 135 17
= 1 57756
spec 25377 1 25378
spec 28633 5 57758
refl 26
law 57760
subst 57757 26 57755 57759 57761
= 57728 113
refl 20
law 57764
subst 57763 8 13 51814 57765
subst 57729 57755 26 57762 57766
subst 57731 20 26 57767 57747
gen 57768
gen 57769
gen 57770
mp 30 57754 57771
intro 57772
+ 18 193
+ 17 56506
= 57774 57775
imp 21 57776
all 57777
+ 8 0
+ 5 31289
= 57779 57780
ind 21
+ 18 0
= 57783 1
= 18 25
= 1 31230
refl 31289
law 57787
subst 57786 31289 1 54089 57788
refl 8
law 57790
subst 57785 1 31289 57789 57791
add0 8
law 57793
subst 57784 8 57780 57792 57794
mp 57781 57782 57795
+ 4064 6
= 57797 1
s 19
s 57730
= 57800 1
s 20
s 57728
= 57803 1
+ 17 9
+ 112 36578
= 57806 113
= 1 56520
subst 57808 56506 9 57463 56533
refl 57805
law 57810
subst 57807 9 56506 57809 57811
= 1 57806
addS 17 8
law 57814
subst 57813 57805 57802 57815 57811
subst 57804 57805 57775 57812 57816
= 57800 193
refl 57799
law 57819
subst 57818 19 20 4778 57820
subst 57801 57802 57775 57817 57821
addS 18 1
law 57823
subst 57798 57799 57775 57822 57824
intro 57825
gen 57826
mp 57778 57796 57827
gen 57828
gen 57829
mp 24 57773 57830
intro 57831
= 56506 54051
imp 14 57833
all 57834
= 31289 2
ind 14
= 1 31220
refl 2
law 57839
subst 57838 2 1 57247 57840
subst 57226 1 2 57841 54089
mp 57836 57837 57842
= 36578 1
s 13
= 1 54054
spec 11 1 4778
spec 10 5 57847
subst 57846 54051 57845 57848 54101
= 36578 193
refl 9
law 57851
subst 57850 8 13 4778 57852
subst 57844 57845 54051 57849 57853
subst 56521 9 54051 57854 57463
intro 57855
gen 57856
mp 57835 57843 57857
gen 57858
mp 16 57832 57859
intro 57860
+ 6 193
s 56506
= 57862 57863
imp 10 57864
all 57865
+ 193 0
= 57867 54086
ind 10
= 31283 1
subst 1738 1 31289 57789 29636
add0 193
law 57872
subst 57870 193 54086 57871 57873
mp 57868 57869 57874
+ 168 6
= 57876 1
s 7
s 54057
= 57879 1
s 9
s 36578
= 57882 193
refl 57881
law 57884
subst 57883 9 56506 57809 57885
= 57879 193
refl 57878
law 57888
subst 57887 7 9 4778 57889
subst 57880 57881 57863 57886 57890
addS 6 1
law 57892
subst 57877 57878 57863 57891 57893
intro 57894
gen 57895
mp 57866 57875 57896
gen 57897
mp 12 57861 57898
intro 57899
+ 0 193
= 57901 193
imp 3 57902
all 57903
+ 0 0
= 57905 0
ind 3
add0 0
law 57908
mp 57906 57907 57909
+ 0 6
= 57911 1
s 2
= 31221 193
refl 57913
law 57915
subst 57914 2 1 4778 57916
addS 0 1
law 57918
subst 57912 57913 193 57917 57919
intro 57920
gen 57921
mp 57904 57910 57922
mp 4 57900 57923"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 5
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 10
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 7
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 7
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 5
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 4
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 2
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 4
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 3
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 1
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 1
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 4
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 1
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 1
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 1
theorem result25 : part25.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part25.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 4 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 5 result5
    (link Peanis.Theory.pa target part5.rest 10 result6
    (link Peanis.Theory.pa target part6.rest 7 result7
    (link Peanis.Theory.pa target part7.rest 1 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 7 result14
    (link Peanis.Theory.pa target part14.rest 5 result15
    (link Peanis.Theory.pa target part15.rest 4 result16
    (link Peanis.Theory.pa target part16.rest 2 result17
    (link Peanis.Theory.pa target part17.rest 4 result18
    (link Peanis.Theory.pa target part18.rest 3 result19
    (link Peanis.Theory.pa target part19.rest 1 result20
    (link Peanis.Theory.pa target part20.rest 1 result21
    (link Peanis.Theory.pa target part21.rest 4 result22
    (link Peanis.Theory.pa target part22.rest 1 result23
    (link Peanis.Theory.pa target part23.rest 1 result24
    (link Peanis.Theory.pa target part24.rest 1 result25 bodyOk))))))))))))))))))))))))))
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
