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
+ 11 37
s 793
+ 794 2
= 795 57
imp 796 7
all 797
imp 798 7
imp 731 799
all 800
all 801
all 802
imp 534 580
imp 804 7
imp 805 7
imp 297 806
imp 807 7
imp 808 7
all 809
imp 810 7
imp 811 7
all 812
imp 813 7
imp 814 7
all 815
imp 816 7
= 39 57
imp 818 7
all 819
imp 820 7
imp 817 821
imp 750 822
all 823
all 824
all 825
all 826
= 13 0
imp 828 7
all 829
imp 830 7
s 94
+ 832 2
= 833 300
imp 834 7
all 835
imp 836 7
+ 305 94
= 11 838
imp 839 7
all 840
imp 841 7
imp 842 7
imp 837 843
imp 844 7
imp 845 508
imp 846 7
imp 847 7
imp 297 848
imp 849 7
imp 850 7
all 851
imp 852 7
imp 853 7
all 854
imp 855 7
imp 856 7
all 857
imp 858 7
= 167 315
imp 860 7
all 861
imp 862 7
+ 320 27
= 11 864
imp 865 7
all 866
imp 867 7
imp 868 7
imp 863 869
imp 870 7
imp 871 401
imp 872 7
imp 873 7
imp 845 874
imp 875 7
imp 876 7
imp 297 877
imp 878 7
imp 879 7
all 880
imp 881 7
imp 882 7
all 883
imp 884 7
imp 885 7
all 886
imp 887 7
imp 888 821
imp 859 889
imp 831 890
all 891
all 892
all 893
all 894
all 895
imp 678 821
imp 750 897
all 898
all 899
all 900
all 901
= 833 315
imp 903 7
all 904
imp 905 7
+ 320 94
= 11 907
imp 908 7
all 909
imp 910 7
imp 911 7
imp 906 912
imp 913 7
imp 914 505
imp 915 7
imp 916 7
imp 717 917
imp 918 7
imp 919 7
imp 297 920
imp 921 7
imp 922 7
all 923
imp 924 7
imp 925 7
all 926
imp 927 7
imp 928 7
all 929
imp 930 7
imp 914 401
imp 932 7
imp 933 7
imp 534 934
imp 935 7
imp 936 7
imp 297 937
imp 938 7
imp 939 7
all 940
imp 941 7
imp 942 7
all 943
imp 944 7
imp 945 7
all 946
imp 947 7
imp 948 821
imp 931 949
imp 831 950
all 951
all 952
all 953
all 954
all 955
= 111 300
imp 957 7
all 958
imp 959 7
+ 305 15
= 11 961
imp 962 7
all 963
imp 964 7
imp 965 7
imp 960 966
imp 967 7
imp 968 549
imp 969 7
imp 970 7
imp 297 971
imp 972 7
imp 973 7
all 974
imp 975 7
imp 976 7
all 977
imp 978 7
imp 979 7
all 980
imp 981 7
+ 57 16
= 2 983
imp 982 984
all 985
all 986
+ 17 2
= 988 300
imp 989 7
all 990
imp 991 7
+ 305 16
= 11 993
imp 994 7
all 995
imp 996 7
imp 997 7
imp 992 998
imp 999 7
imp 1000 549
imp 1001 7
imp 1002 7
imp 297 1003
imp 1004 7
imp 1005 7
all 1006
imp 1007 7
imp 1008 7
all 1009
imp 1010 7
imp 1011 7
all 1012
imp 1013 7
* 16 57
+ 1015 17
= 2 1016
imp 1014 1017
all 1018
all 1019
imp 1020 7
imp 987 1021
imp 1022 7
imp 1023 7
imp 956 1024
imp 1025 7
imp 1026 7
imp 902 1027
imp 1028 7
imp 1029 7
imp 896 1030
imp 1031 7
imp 1032 7
imp 827 1033
imp 1034 7
imp 1035 7
imp 803 1036
imp 1037 7
imp 1038 7
imp 792 1039
imp 1040 7"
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
* 168 739
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n10
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
imp 807 264
imp 683 808
all 809
all 810
+ 512 17
s 812
* 813 112
s 814
= 7 815
imp 816 89
all 817
imp 818 89
* 1 815
+ 820 5
= 127 821
imp 822 89
all 823
imp 824 89
imp 825 89
imp 819 826
imp 827 89
imp 699 828
imp 511 829
all 830
all 831
imp 832 89
imp 811 833
imp 834 89
imp 835 89
all 836
imp 837 89
imp 838 89
all 839
imp 840 89
all 841
all 842
all 843
all 844
all 845
all 846
s 51
s 848
* 849 519
= 169 850
imp 851 89
all 852
imp 853 89
* 168 798
s 855
= 7 856
imp 857 89
all 858
imp 859 89
v n11
* 1 856
+ 862 5
= 861 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 860 868
imp 869 89
imp 870 748
imp 854 871
all 872
all 873
= 562 364
imp 875 89
all 876
imp 877 89
* 849 127
s 879
* 880 690
s 881
= 665 882
imp 883 89
all 884
imp 885 89
* 1 882
+ 887 112
= 739 888
imp 889 89
all 890
imp 891 89
imp 892 89
imp 886 893
imp 894 89
+ 879 51
s 896
* 897 690
s 898
= 169 899
imp 900 89
all 901
imp 902 89
* 1 899
+ 904 17
= 739 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 903 910
imp 911 89
+ 879 848
s 913
* 914 690
s 915
= 7 916
imp 917 89
all 918
imp 919 89
* 1 916
+ 921 5
= 739 922
imp 923 89
all 924
imp 925 89
imp 926 89
imp 920 927
imp 928 89
imp 929 89
imp 912 930
imp 931 89
imp 932 89
imp 895 933
imp 934 89
* 880 512
s 936
= 665 937
imp 938 89
all 939
imp 940 89
* 1 937
+ 942 112
= 519 943
imp 944 89
all 945
imp 946 89
imp 947 89
imp 941 948
imp 949 89
* 897 512
s 951
= 169 952
imp 953 89
all 954
imp 955 89
* 1 952
+ 957 17
= 519 958
imp 959 89
all 960
imp 961 89
imp 962 89
imp 956 963
imp 964 89
* 914 512
s 966
= 7 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 5
= 519 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
imp 980 89
imp 965 981
imp 982 89
imp 983 89
imp 950 984
imp 985 89
imp 935 986
imp 878 987
imp 874 988
all 989
all 990
all 991
all 992
all 993
all 994
all 995
all 996
all 997
imp 986 935
imp 878 999
imp 874 1000
all 1001
all 1002
all 1003
all 1004
all 1005
all 1006
all 1007
all 1008
all 1009
* 849 690
= 169 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 808
all 1016
all 1017
+ 563 1
* 849 512
s 1020
* 1021 5
s 1022
= 1019 1023
imp 1024 89
all 1025
imp 1026 89
* 1 1023
+ 1028 364
= 17 1029
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 1027 1034
imp 1035 89
+ 1020 51
s 1037
* 1038 5
s 1039
= 562 1040
imp 1041 89
all 1042
imp 1043 89
* 1 1040
+ 1045 127
= 17 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1044 1051
imp 1052 89
+ 1020 848
s 1054
* 1055 5
s 1056
= 665 1057
imp 1058 89
all 1059
imp 1060 89
* 1 1057
+ 1062 112
= 17 1063
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
imp 1061 1068
imp 1069 89
imp 1070 89
imp 1053 1071
imp 1072 89
imp 1073 89
imp 1036 1074
imp 1075 89
imp 1076 89
imp 1018 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
all 1085
all 1086
all 1087
all 1088
all 1089
all 1090
* 168 861
s 1092
= 7 1093
imp 1094 89
all 1095
imp 1096 89
v n12
* 1 1093
+ 1099 5
= 1098 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1097 1105
imp 1106 89
+ 1011 17
s 1108
* 1109 739
s 1110
= 7 1111
imp 1112 89
all 1113
imp 1114 89
* 1 1111
+ 1116 5
= 798 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1115 1122
imp 1123 89
imp 1107 1124
imp 854 1125
all 1126
all 1127
* 880 739
s 1129
= 665 1130
imp 1131 89
all 1132
imp 1133 89
* 1 1130
+ 1135 112
= 798 1136
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
imp 1134 1141
imp 1142 89
* 897 739
s 1144
= 169 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 17
= 798 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
* 914 739
s 1159
= 7 1160
imp 1161 89
all 1162
imp 1163 89
* 1 1160
+ 1165 5
= 798 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1164 1171
imp 1172 89
imp 1173 89
imp 1158 1174
imp 1175 89
imp 1176 89
imp 1143 1177
imp 1178 89
+ 512 127
* 849 1180
s 1181
* 1182 519
s 1183
= 665 1184
imp 1185 89
all 1186
imp 1187 89
* 1 1184
+ 1189 112
= 690 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
imp 1188 1195
imp 1196 89
+ 1181 51
s 1198
* 1199 519
s 1200
= 169 1201
imp 1202 89
all 1203
imp 1204 89
* 1 1201
+ 1206 17
= 690 1207
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
imp 1205 1212
imp 1213 89
+ 1181 848
s 1215
* 1216 519
s 1217
= 7 1218
imp 1219 89
all 1220
imp 1221 89
* 1 1218
+ 1223 5
= 690 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1222 1229
imp 1230 89
imp 1231 89
imp 1214 1232
imp 1233 89
imp 1234 89
imp 1197 1235
imp 1236 89
imp 1179 1237
imp 878 1238
imp 1128 1239
all 1240
all 1241
all 1242
all 1243
all 1244
all 1245
all 1246
all 1247
all 1248
all 1249
imp 1237 1179
imp 878 1251
imp 1128 1252
all 1253
all 1254
all 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
s 512
+ 1264 1
s 850
* 1266 690
s 1267
= 1265 1268
imp 1269 89
all 1270
imp 1271 89
* 1 1268
+ 1273 512
= 739 1274
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
imp 1272 1279
imp 1280 89
+ 850 51
s 1282
* 1283 690
s 1284
= 1019 1285
imp 1286 89
all 1287
imp 1288 89
* 1 1285
+ 1290 364
= 739 1291
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
imp 1289 1296
imp 1297 89
+ 850 848
s 1299
* 1300 690
s 1301
= 562 1302
imp 1303 89
all 1304
imp 1305 89
* 1 1302
+ 1307 127
= 739 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1306 1313
imp 1314 89
imp 1315 89
imp 1298 1316
imp 1317 89
imp 1318 89
imp 1281 1319
imp 1320 89
= 665 1268
imp 1322 89
all 1323
imp 1324 89
+ 1273 112
= 739 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1325 1331
imp 1332 89
= 169 1285
imp 1334 89
all 1335
imp 1336 89
+ 1290 17
= 739 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1337 1343
imp 1344 89
= 7 1302
imp 1346 89
all 1347
imp 1348 89
+ 1307 5
= 739 1350
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
imp 1349 1355
imp 1356 89
imp 1357 89
imp 1345 1358
imp 1359 89
imp 1360 89
imp 1333 1361
imp 1362 89
= 364 17
= 127 5
= 112 1
imp 1366 89
imp 1365 1367
imp 1368 89
imp 1369 89
imp 1364 1370
imp 1371 89
imp 1363 1372
imp 1321 1373
all 1374
all 1375
all 1376
all 1377
all 1378
all 1379
all 1380
all 1381
all 1382
= 6 193
imp 1384 104
all 1385
all 1386
= 128 364
imp 1388 89
all 1389
imp 1390 89
= 7 364
imp 1392 89
all 1393
imp 1394 89
* 849 5
s 1396
* 1397 739
s 1398
= 562 1399
imp 1400 89
all 1401
imp 1402 89
* 1 1399
+ 1404 127
= 798 1405
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
imp 1403 1410
imp 1411 89
+ 1396 51
s 1413
* 1414 739
s 1415
= 665 1416
imp 1417 89
all 1418
imp 1419 89
* 1 1416
+ 1421 112
= 798 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1420 1427
imp 1428 89
+ 1396 848
s 1430
* 1431 739
s 1432
= 169 1433
imp 1434 89
all 1435
imp 1436 89
* 1 1433
+ 1438 17
= 798 1439
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
imp 1437 1444
imp 1445 89
imp 1446 89
imp 1429 1447
imp 1448 89
imp 1449 89
imp 1412 1450
imp 1451 89
imp 1452 89
imp 1395 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
* 1397 519
s 1459
= 562 1460
imp 1461 89
all 1462
imp 1463 89
* 1 1460
+ 1465 127
= 690 1466
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
imp 1464 1471
imp 1472 89
* 1414 519
s 1474
= 665 1475
imp 1476 89
all 1477
imp 1478 89
* 1 1475
+ 1480 112
= 690 1481
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
imp 1479 1486
imp 1487 89
* 1431 519
s 1489
= 169 1490
imp 1491 89
all 1492
imp 1493 89
* 1 1490
+ 1495 17
= 690 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1494 1501
imp 1502 89
imp 1503 89
imp 1488 1504
imp 1505 89
imp 1506 89
imp 1473 1507
imp 1508 89
imp 1509 89
imp 1395 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1458 1515
imp 1391 1516
imp 874 1517
all 1518
all 1519
all 1520
all 1521
all 1522
all 1523
all 1524
all 1525
all 1526
* 1397 798
s 1528
= 562 1529
imp 1530 89
all 1531
imp 1532 89
* 1 1529
+ 1534 127
= 861 1535
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
imp 1533 1540
imp 1541 89
* 1414 798
s 1543
= 665 1544
imp 1545 89
all 1546
imp 1547 89
* 1 1544
+ 1549 112
= 861 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1548 1555
imp 1556 89
* 1431 798
s 1558
= 169 1559
imp 1560 89
all 1561
imp 1562 89
* 1 1559
+ 1564 17
= 861 1565
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
imp 1563 1570
imp 1571 89
imp 1572 89
imp 1557 1573
imp 1574 89
imp 1575 89
imp 1542 1576
imp 1577 89
imp 1578 89
imp 1395 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
+ 519 364
= 7 1585
imp 1586 89
all 1587
imp 1588 89
* 1397 690
s 1590
= 562 1591
imp 1592 89
all 1593
imp 1594 89
* 1 1591
+ 1596 127
= 739 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1595 1602
imp 1603 89
* 1414 690
s 1605
= 665 1606
imp 1607 89
all 1608
imp 1609 89
* 1 1606
+ 1611 112
= 739 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1610 1617
imp 1618 89
* 1431 690
s 1620
= 169 1621
imp 1622 89
all 1623
imp 1624 89
* 1 1621
+ 1626 17
= 739 1627
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
imp 1625 1632
imp 1633 89
imp 1634 89
imp 1619 1635
imp 1636 89
imp 1637 89
imp 1604 1638
imp 1639 89
imp 1640 89
imp 1589 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1584 1646
imp 1391 1647
imp 1128 1648
all 1649
all 1650
all 1651
all 1652
all 1653
all 1654
all 1655
all 1656
all 1657
all 1658
= 17 0
= 1 6
imp 1660 1661
= 112 193
= 7 512
imp 1664 89
all 1665
imp 1666 89
= 169 1529
imp 1668 89
all 1669
imp 1670 89
+ 1534 17
= 861 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 1671 1677
imp 1678 89
+ 848 1
= 1680 1544
imp 1681 89
all 1682
imp 1683 89
+ 1549 51
= 861 1685
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
imp 1684 1690
imp 1691 89
= 665 1559
imp 1693 89
all 1694
imp 1695 89
+ 1564 112
= 861 1697
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
imp 1696 1702
imp 1703 89
imp 1704 89
imp 1692 1705
imp 1706 89
imp 1707 89
imp 1679 1708
imp 1709 89
imp 1710 89
imp 1667 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1660 1716
imp 1663 1717
all 1718
= 127 6
= 7 690
imp 1721 89
all 1722
imp 1723 89
s 519
+ 1725 1
* 1397 1098
s 1727
= 1726 1728
imp 1729 89
all 1730
imp 1731 89
v n13
* 1 1728
+ 1734 519
= 1733 1735
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 1732 1740
imp 1741 89
* 1414 1098
s 1743
= 665 1744
imp 1745 89
all 1746
imp 1747 89
* 1 1744
+ 1749 112
= 1733 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1748 1755
imp 1756 89
* 1431 1098
s 1758
= 169 1759
imp 1760 89
all 1761
imp 1762 89
* 1 1759
+ 1764 17
= 1733 1765
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
imp 1763 1770
imp 1771 89
imp 1772 89
imp 1757 1773
imp 1774 89
imp 1775 89
imp 1742 1776
imp 1777 89
imp 1778 89
imp 1724 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
= 562 1728
imp 1785 89
all 1786
imp 1787 89
+ 1734 127
= 1733 1789
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
imp 1788 1794
imp 1795 89
= 169 1744
imp 1797 89
all 1798
imp 1799 89
+ 1749 17
= 1733 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
= 1019 1759
imp 1809 89
all 1810
imp 1811 89
+ 1764 364
= 1733 1813
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
imp 1812 1818
imp 1819 89
imp 1820 89
imp 1808 1821
imp 1822 89
imp 1823 89
imp 1796 1824
imp 1825 89
imp 1826 89
imp 1724 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
imp 1784 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1663 1838
imp 1720 1839
all 1840
all 1841
imp 1842 89
imp 1719 1843
imp 1844 89
imp 1845 89
imp 1662 1846
imp 1847 89
= 169 1591
imp 1849 89
all 1850
imp 1851 89
+ 1596 17
= 739 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1852 1858
imp 1859 89
= 1680 1606
imp 1861 89
all 1862
imp 1863 89
+ 1611 51
= 739 1865
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
imp 1864 1870
imp 1871 89
= 665 1621
imp 1873 89
all 1874
imp 1875 89
+ 1626 112
= 739 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1876 1882
imp 1883 89
imp 1884 89
imp 1872 1885
imp 1886 89
imp 1887 89
imp 1860 1888
imp 1889 89
imp 1890 89
imp 1667 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1660 1896
imp 1663 1897
all 1898
= 1726 1529
imp 1900 89
all 1901
imp 1902 89
+ 1534 519
= 861 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 1903 1909
imp 1910 89
imp 1911 1576
imp 1912 89
imp 1913 89
imp 1724 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
= 169 1544
imp 1920 89
all 1921
imp 1922 89
+ 1549 17
= 861 1924
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 1923 1929
imp 1930 89
= 1019 1559
imp 1932 89
all 1933
imp 1934 89
+ 1564 364
= 861 1936
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
imp 1935 1941
imp 1942 89
imp 1943 89
imp 1931 1944
imp 1945 89
imp 1946 89
imp 1542 1947
imp 1948 89
imp 1949 89
imp 1724 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1919 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1663 1961
imp 1720 1962
all 1963
all 1964
imp 1965 89
imp 1899 1966
imp 1967 89
imp 1968 89
imp 1662 1969
imp 1970 89
imp 1848 1971
imp 1391 1972
imp 874 1973
all 1974
all 1975
all 1976
all 1977
all 1978
all 1979
all 1980
all 1981
all 1982
* 1397 861
s 1984
= 169 1985
imp 1986 89
all 1987
imp 1988 89
* 1 1985
+ 1990 17
= 1098 1991
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 1989 1996
imp 1997 89
* 1414 861
s 1999
= 1680 2000
imp 2001 89
all 2002
imp 2003 89
* 1 2000
+ 2005 51
= 1098 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 2004 2011
imp 2012 89
* 1431 861
s 2014
= 665 2015
imp 2016 89
all 2017
imp 2018 89
* 1 2015
+ 2020 112
= 1098 2021
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2019 2026
imp 2027 89
imp 2028 89
imp 2013 2029
imp 2030 89
imp 2031 89
imp 1998 2032
imp 2033 89
imp 2034 89
imp 1667 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 1660 2040
imp 1663 2041
all 2042
* 1397 1733
s 2044
= 1726 2045
imp 2046 89
all 2047
imp 2048 89
v n14
* 1 2045
+ 2051 519
= 2050 2052
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
imp 2049 2057
imp 2058 89
* 1414 1733
s 2060
= 665 2061
imp 2062 89
all 2063
imp 2064 89
* 1 2061
+ 2066 112
= 2050 2067
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
imp 2065 2072
imp 2073 89
* 1431 1733
s 2075
= 169 2076
imp 2077 89
all 2078
imp 2079 89
* 1 2076
+ 2081 17
= 2050 2082
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
imp 2080 2087
imp 2088 89
imp 2089 89
imp 2074 2090
imp 2091 89
imp 2092 89
imp 2059 2093
imp 2094 89
imp 2095 89
imp 1724 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
= 562 2045
imp 2102 89
all 2103
imp 2104 89
+ 2051 127
= 2050 2106
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 2105 2111
imp 2112 89
= 169 2061
imp 2114 89
all 2115
imp 2116 89
+ 2066 17
= 2050 2118
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
imp 2117 2123
imp 2124 89
= 1019 2076
imp 2126 89
all 2127
imp 2128 89
+ 2081 364
= 2050 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2129 2135
imp 2136 89
imp 2137 89
imp 2125 2138
imp 2139 89
imp 2140 89
imp 2113 2141
imp 2142 89
imp 2143 89
imp 1724 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2101 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 1663 2155
imp 1720 2156
all 2157
all 2158
imp 2159 89
imp 2043 2160
imp 2161 89
imp 2162 89
imp 1662 2163
imp 2164 89
+ 690 512
= 7 2166
imp 2167 89
all 2168
imp 2169 89
= 169 1399
imp 2171 89
all 2172
imp 2173 89
+ 1404 17
= 798 2175
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 2174 2180
imp 2181 89
= 1680 1416
imp 2183 89
all 2184
imp 2185 89
+ 1421 51
= 798 2187
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 2186 2192
imp 2193 89
= 665 1433
imp 2195 89
all 2196
imp 2197 89
+ 1438 112
= 798 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2198 2204
imp 2205 89
imp 2206 89
imp 2194 2207
imp 2208 89
imp 2209 89
imp 2182 2210
imp 2211 89
imp 2212 89
imp 2170 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 1660 2218
imp 1663 2219
all 2220
+ 798 690
= 7 2222
imp 2223 89
all 2224
imp 2225 89
= 1726 1985
imp 2227 89
all 2228
imp 2229 89
+ 1990 519
= 1098 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2230 2236
imp 2237 89
= 665 2000
imp 2239 89
all 2240
imp 2241 89
+ 2005 112
= 1098 2243
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 2242 2248
imp 2249 89
= 169 2015
imp 2251 89
all 2252
imp 2253 89
+ 2020 17
= 1098 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 2254 2260
imp 2261 89
imp 2262 89
imp 2250 2263
imp 2264 89
imp 2265 89
imp 2238 2266
imp 2267 89
imp 2268 89
imp 2226 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
= 562 1985
imp 2275 89
all 2276
imp 2277 89
+ 1990 127
= 1098 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 2278 2284
imp 2285 89
= 169 2000
imp 2287 89
all 2288
imp 2289 89
+ 2005 17
= 1098 2291
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
imp 2290 2296
imp 2297 89
= 1019 2015
imp 2299 89
all 2300
imp 2301 89
+ 2020 364
= 1098 2303
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
imp 2302 2308
imp 2309 89
imp 2310 89
imp 2298 2311
imp 2312 89
imp 2313 89
imp 2286 2314
imp 2315 89
imp 2316 89
imp 2226 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 2274 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 1663 2328
imp 1720 2329
all 2330
all 2331
imp 2332 89
imp 2221 2333
imp 2334 89
imp 2335 89
imp 1662 2336
imp 2337 89
imp 2165 2338
imp 1391 2339
imp 1128 2340
all 2341
all 2342
all 2343
all 2344
all 2345
all 2346
all 2347
all 2348
all 2349
all 2350
* 849 112
= 169 2352
imp 2353 89
all 2354
imp 2355 89
imp 528 763
imp 2356 2357
all 2358
all 2359
imp 935 1848
imp 878 2361
all 2362
all 2363
all 2364
all 2365
imp 986 1971
imp 878 2367
all 2368
all 2369
all 2370
all 2371
imp 2366 2372
imp 2360 2373
all 2374
all 2375
all 2376
all 2377
all 2378
= 169 879
imp 2380 89
all 2381
imp 2382 89
= 7 381
imp 2384 89
all 2385
imp 2386 89
* 1 381
+ 2388 5
= 512 2389
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2387 2394
imp 2395 89
imp 807 2396
imp 2383 2397
all 2398
all 2399
+ 879 17
s 2401
* 2402 364
s 2403
= 7 2404
imp 2405 89
all 2406
imp 2407 89
* 1 2404
+ 2409 5
= 512 2410
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 2408 2415
imp 2416 89
imp 699 2417
imp 2356 2418
all 2419
all 2420
= 562 512
imp 2422 89
all 2423
imp 2424 89
* 880 861
s 2426
= 665 2427
imp 2428 89
all 2429
imp 2430 89
* 1 2427
+ 2432 112
= 1098 2433
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
imp 2431 2438
imp 2439 89
* 897 861
s 2441
= 169 2442
imp 2443 89
all 2444
imp 2445 89
* 1 2442
+ 2447 17
= 1098 2448
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
imp 2446 2453
imp 2454 89
* 914 861
s 2456
= 7 2457
imp 2458 89
all 2459
imp 2460 89
* 1 2457
+ 2462 5
= 1098 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2461 2468
imp 2469 89
imp 2470 89
imp 2455 2471
imp 2472 89
imp 2473 89
imp 2440 2474
imp 2475 89
= 169 2045
imp 2477 89
all 2478
imp 2479 89
+ 2051 17
= 2050 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2480 2486
imp 2487 89
= 1680 2061
imp 2489 89
all 2490
imp 2491 89
+ 2066 51
= 2050 2493
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 2492 2498
imp 2499 89
= 665 2076
imp 2501 89
all 2502
imp 2503 89
+ 2081 112
= 2050 2505
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
imp 2504 2510
imp 2511 89
imp 2512 89
imp 2500 2513
imp 2514 89
imp 2515 89
imp 2488 2516
imp 2517 89
imp 2518 89
imp 1667 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 1660 2524
imp 1663 2525
all 2526
v n15
* 1397 2528
s 2529
= 1726 2530
imp 2531 89
all 2532
imp 2533 89
v n16
* 1 2530
+ 2536 519
= 2535 2537
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
imp 2534 2542
imp 2543 89
* 1414 2528
s 2545
= 665 2546
imp 2547 89
all 2548
imp 2549 89
* 1 2546
+ 2551 112
= 2535 2552
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
imp 2550 2557
imp 2558 89
* 1431 2528
s 2560
= 169 2561
imp 2562 89
all 2563
imp 2564 89
* 1 2561
+ 2566 17
= 2535 2567
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
imp 2565 2572
imp 2573 89
imp 2574 89
imp 2559 2575
imp 2576 89
imp 2577 89
imp 2544 2578
imp 2579 89
imp 2580 89
imp 1724 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
= 562 2530
imp 2587 89
all 2588
imp 2589 89
+ 2536 127
= 2535 2591
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 2590 2596
imp 2597 89
= 169 2546
imp 2599 89
all 2600
imp 2601 89
+ 2551 17
= 2535 2603
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2602 2608
imp 2609 89
= 1019 2561
imp 2611 89
all 2612
imp 2613 89
+ 2566 364
= 2535 2615
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 2614 2620
imp 2621 89
imp 2622 89
imp 2610 2623
imp 2624 89
imp 2625 89
imp 2598 2626
imp 2627 89
imp 2628 89
imp 1724 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 2586 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 1663 2640
imp 1720 2641
all 2642
all 2643
imp 2644 89
imp 2527 2645
imp 2646 89
imp 2647 89
imp 1662 2648
imp 2649 89
imp 2476 2650
imp 2425 2651
all 2652
all 2653
all 2654
all 2655
imp 1179 2165
imp 878 2657
all 2658
all 2659
all 2660
all 2661
+ 512 364
= 562 2663
imp 2664 89
all 2665
imp 2666 89
* 880 519
s 2668
= 665 2669
imp 2670 89
all 2671
imp 2672 89
* 1 2669
+ 2674 112
= 690 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 2673 2680
imp 2681 89
* 897 519
s 2683
= 169 2684
imp 2685 89
all 2686
imp 2687 89
* 1 2684
+ 2689 17
= 690 2690
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 2688 2695
imp 2696 89
* 914 519
s 2698
= 7 2699
imp 2700 89
all 2701
imp 2702 89
* 1 2699
+ 2704 5
= 690 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2703 2710
imp 2711 89
imp 2712 89
imp 2697 2713
imp 2714 89
imp 2715 89
imp 2682 2716
imp 2717 89
imp 1667 2213
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 1660 2723
imp 1663 2724
all 2725
imp 1724 2269
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 1724 2317
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
imp 2731 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 1663 2742
imp 1720 2743
all 2744
all 2745
imp 2746 89
imp 2726 2747
imp 2748 89
imp 2749 89
imp 1662 2750
imp 2751 89
imp 2718 2752
imp 2667 2753
all 2754
all 2755
all 2756
all 2757
imp 2662 2758
imp 2656 2759
imp 2421 2760
imp 2400 2761
all 2762
all 2763
all 2764
all 2765
all 2766
all 2767
all 2768
all 2769
= 169 1020
imp 2771 89
all 2772
imp 2773 89
imp 807 699
imp 2774 2775
all 2776
all 2777
= 562 690
imp 2779 89
all 2780
imp 2781 89
imp 2782 2651
all 2783
all 2784
all 2785
all 2786
* 880 364
s 2788
= 665 2789
imp 2790 89
all 2791
imp 2792 89
* 1 2789
+ 2794 112
= 512 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2793 2800
imp 2801 89
* 897 364
s 2803
= 169 2804
imp 2805 89
all 2806
imp 2807 89
* 1 2804
+ 2809 17
= 512 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
imp 2808 2815
imp 2816 89
* 914 364
s 2818
= 7 2819
imp 2820 89
all 2821
imp 2822 89
* 1 2819
+ 2824 5
= 512 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 2823 2830
imp 2831 89
imp 2832 89
imp 2817 2833
imp 2834 89
imp 2835 89
imp 2802 2836
imp 2837 89
= 169 1460
imp 2839 89
all 2840
imp 2841 89
+ 1465 17
= 690 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 2842 2848
imp 2849 89
= 1680 1475
imp 2851 89
all 2852
imp 2853 89
+ 1480 51
= 690 2855
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 2854 2860
imp 2861 89
= 665 1490
imp 2863 89
all 2864
imp 2865 89
+ 1495 112
= 690 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2866 2872
imp 2873 89
imp 2874 89
imp 2862 2875
imp 2876 89
imp 2877 89
imp 2850 2878
imp 2879 89
imp 2880 89
imp 1667 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 1660 2886
imp 1663 2887
all 2888
= 1726 1399
imp 2890 89
all 2891
imp 2892 89
+ 1404 519
= 798 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2893 2899
imp 2900 89
imp 2901 1450
imp 2902 89
imp 2903 89
imp 1724 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
= 169 1416
imp 2910 89
all 2911
imp 2912 89
+ 1421 17
= 798 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 2913 2919
imp 2920 89
= 1019 1433
imp 2922 89
all 2923
imp 2924 89
+ 1438 364
= 798 2926
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
imp 2925 2931
imp 2932 89
imp 2933 89
imp 2921 2934
imp 2935 89
imp 2936 89
imp 1412 2937
imp 2938 89
imp 2939 89
imp 1724 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 2909 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 1663 2951
imp 1720 2952
all 2953
all 2954
imp 2955 89
imp 2889 2956
imp 2957 89
imp 2958 89
imp 1662 2959
imp 2960 89
s 690
= 562 2962
imp 2963 89
all 2964
imp 2965 89
imp 2966 2657
all 2967
all 2968
all 2969
all 2970
imp 2961 2971
imp 2838 2972
imp 2787 2973
imp 2778 2974
all 2975
all 2976
all 2977
all 2978
all 2979
all 2980
all 2981
all 2982
= 562 739
imp 2984 89
all 2985
imp 2986 89
* 880 798
s 2988
= 665 2989
imp 2990 89
all 2991
imp 2992 89
* 1 2989
+ 2994 112
= 861 2995
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
imp 2993 3000
imp 3001 89
* 897 798
s 3003
= 169 3004
imp 3005 89
all 3006
imp 3007 89
* 1 3004
+ 3009 17
= 861 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 3008 3015
imp 3016 89
* 914 798
s 3018
= 7 3019
imp 3020 89
all 3021
imp 3022 89
* 1 3019
+ 3024 5
= 861 3025
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 3023 3030
imp 3031 89
imp 3032 89
imp 3017 3033
imp 3034 89
imp 3035 89
imp 3002 3036
imp 3037 89
= 169 1728
imp 3039 89
all 3040
imp 3041 89
+ 1734 17
= 1733 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3042 3048
imp 3049 89
= 1680 1744
imp 3051 89
all 3052
imp 3053 89
+ 1749 51
= 1733 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3054 3060
imp 3061 89
= 665 1759
imp 3063 89
all 3064
imp 3065 89
+ 1764 112
= 1733 3067
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
imp 3066 3072
imp 3073 89
imp 3074 89
imp 3062 3075
imp 3076 89
imp 3077 89
imp 3050 3078
imp 3079 89
imp 3080 89
imp 1667 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 1660 3086
imp 1663 3087
all 3088
* 1397 2050
s 3090
= 1726 3091
imp 3092 89
all 3093
imp 3094 89
* 1 3091
+ 3096 519
= 2528 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 3095 3102
imp 3103 89
* 1414 2050
s 3105
= 665 3106
imp 3107 89
all 3108
imp 3109 89
* 1 3106
+ 3111 112
= 2528 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3110 3117
imp 3118 89
* 1431 2050
s 3120
= 169 3121
imp 3122 89
all 3123
imp 3124 89
* 1 3121
+ 3126 17
= 2528 3127
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
imp 3125 3132
imp 3133 89
imp 3134 89
imp 3119 3135
imp 3136 89
imp 3137 89
imp 3104 3138
imp 3139 89
imp 3140 89
imp 1724 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
= 562 3091
imp 3147 89
all 3148
imp 3149 89
+ 3096 127
= 2528 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3150 3156
imp 3157 89
= 169 3106
imp 3159 89
all 3160
imp 3161 89
+ 3111 17
= 2528 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 3162 3168
imp 3169 89
= 1019 3121
imp 3171 89
all 3172
imp 3173 89
+ 3126 364
= 2528 3175
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 3174 3180
imp 3181 89
imp 3182 89
imp 3170 3183
imp 3184 89
imp 3185 89
imp 3158 3186
imp 3187 89
imp 3188 89
imp 1724 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 3146 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 1663 3200
imp 1720 3201
all 3202
all 3203
imp 3204 89
imp 3089 3205
imp 3206 89
imp 3207 89
imp 1662 3208
imp 3209 89
imp 3038 3210
imp 2987 3211
all 3212
all 3213
all 3214
all 3215
imp 567 2367
all 3217
all 3218
all 3219
all 3220
* 1397 17
s 3222
= 1265 3223
imp 3224 89
all 3225
imp 3226 89
* 1 3223
+ 3228 512
= 112 3229
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 3227 3234
imp 3235 89
* 1414 17
s 3237
= 1019 3238
imp 3239 89
all 3240
imp 3241 89
* 1 3238
+ 3243 364
= 112 3244
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 3242 3249
imp 3250 89
* 1431 17
s 3252
= 562 3253
imp 3254 89
all 3255
imp 3256 89
* 1 3253
+ 3258 127
= 112 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 3257 3264
imp 3265 89
imp 3266 89
imp 3251 3267
imp 3268 89
imp 3269 89
imp 3236 3270
imp 3271 89
imp 3272 89
imp 3221 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 986 3284
imp 878 3285
imp 3216 3286
all 3287
all 3288
all 3289
all 3290
all 3291
all 3292
all 3293
= 216 3223
imp 3295 89
all 3296
imp 3297 89
+ 3228 0
= 112 3299
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 3298 3304
imp 3305 89
imp 3306 3270
imp 3307 89
imp 3308 89
imp 3221 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3320 1661
all 3321
all 3322
s 563
+ 3324 1
= 3325 3223
imp 3326 89
all 3327
imp 3328 89
+ 3228 563
= 112 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 3329 3335
imp 3336 89
= 216 3238
imp 3338 89
all 3339
imp 3340 89
+ 3243 0
= 112 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3341 3347
imp 3348 89
imp 3349 3267
imp 3350 89
imp 3351 89
imp 3337 3352
imp 3353 89
imp 3354 89
imp 3221 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
= 1019 3223
imp 3367 89
all 3368
imp 3369 89
+ 3228 364
= 112 3371
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
imp 3370 3376
imp 3377 89
= 1680 3238
imp 3379 89
all 3380
imp 3381 89
+ 3243 51
= 112 3383
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
imp 3382 3388
imp 3389 89
imp 3390 3267
imp 3391 89
imp 3392 89
imp 3378 3393
imp 3394 89
imp 3395 89
imp 3221 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3366 3407
all 3408
all 3409
s 1264
+ 3411 1
= 3412 3223
imp 3413 89
all 3414
imp 3415 89
+ 3228 1264
= 112 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
imp 3416 3422
imp 3423 89
= 3325 3238
imp 3425 89
all 3426
imp 3427 89
+ 3243 563
= 112 3429
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
imp 3428 3434
imp 3435 89
imp 3436 3267
imp 3437 89
imp 3438 89
imp 3424 3439
imp 3440 89
imp 3441 89
imp 3221 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
s 1725
+ 3454 1
= 3455 3223
imp 3456 89
all 3457
imp 3458 89
+ 3228 1725
= 112 3460
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
imp 3459 3465
imp 3466 89
= 1265 3238
imp 3468 89
all 3469
imp 3470 89
+ 3243 512
= 112 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3471 3477
imp 3478 89
imp 3479 3267
imp 3480 89
imp 3481 89
imp 3467 3482
imp 3483 89
imp 3484 89
imp 3221 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
= 1726 3223
imp 3497 89
all 3498
imp 3499 89
+ 3228 519
= 112 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 3500 3506
imp 3507 89
= 562 3238
imp 3509 89
all 3510
imp 3511 89
+ 3243 127
= 112 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 3512 3518
imp 3519 89
= 1019 3253
imp 3521 89
all 3522
imp 3523 89
+ 3258 364
= 112 3525
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 3524 3530
imp 3531 89
imp 3532 89
imp 3520 3533
imp 3534 89
imp 3535 89
imp 3508 3536
imp 3537 89
imp 3538 89
imp 3221 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
imp 3496 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3453 3556
all 3557
all 3558
all 3559
= 562 0
imp 3561 89
all 3562
imp 3563 89
imp 2838 2961
imp 3564 3565
all 3566
all 3567
all 3568
all 3569
all 3570
all 3571
s 561
+ 3573 1
= 3574 3253
imp 3575 89
all 3576
imp 3577 89
+ 3258 561
= 112 3579
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 3578 3584
imp 3585 89
imp 3586 89
imp 3520 3587
imp 3588 89
imp 3589 89
imp 3306 3590
imp 3591 89
imp 3592 89
imp 3221 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
all 3604
imp 3407 3366
all 3606
all 3607
imp 3479 3533
imp 3609 89
imp 3610 89
imp 3467 3611
imp 3612 89
imp 3613 89
imp 3221 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3508 3270
imp 3626 89
imp 3627 89
imp 3221 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
= 3412 3238
imp 3640 89
all 3641
imp 3642 89
+ 3243 1264
= 112 3644
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
imp 3643 3649
imp 3650 89
imp 3651 3267
imp 3652 89
imp 3653 89
imp 3467 3654
imp 3655 89
imp 3656 89
imp 3221 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3639 3668
imp 3625 3669
all 3670
all 3671
all 3672
all 3673
imp 3284 89
all 3675
imp 3676 89
all 3677
all 3678
imp 3508 3611
imp 3680 89
imp 3681 89
imp 3221 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3508 3482
imp 3694 89
imp 3695 89
imp 3221 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 104
imp 3693 3708
all 3709
all 3710
all 3711
all 3712
+ 112 17
s 3714
+ 3715 1
= 3716 5
imp 3717 89
all 3718
imp 3719 89
imp 3284 3720
all 3721
all 3722
all 3723
imp 3508 3654
imp 3725 89
imp 3726 89
imp 3221 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 186
imp 3693 3739
all 3740
all 3741
all 3742
all 3743
= 665 127
imp 3745 89
all 3746
imp 3747 89
+ 2962 1
= 3749 3223
imp 3750 89
all 3751
imp 3752 89
+ 3228 690
= 112 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3753 3759
imp 3760 89
imp 3761 3611
imp 3762 89
imp 3763 89
imp 3221 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
= 1726 3238
imp 3776 89
all 3777
imp 3778 89
+ 3243 519
= 112 3780
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
imp 3779 3785
imp 3786 89
imp 3787 3267
imp 3788 89
imp 3789 89
imp 3761 3790
imp 3791 89
imp 3792 89
imp 3221 3793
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
imp 3804 186
imp 3775 3805
imp 3748 3806
all 3807
all 3808
all 3809
all 3810
all 3811
imp 3496 186
imp 3693 3813
all 3814
all 3815
all 3816
all 3817
= 3749 3238
imp 3819 89
all 3820
imp 3821 89
+ 3243 690
= 112 3823
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 3822 3828
imp 3829 89
imp 3830 3533
imp 3831 89
imp 3832 89
imp 3236 3833
imp 3834 89
imp 3835 89
imp 3221 3836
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
imp 3830 3267
imp 3848 89
imp 3849 89
imp 3508 3850
imp 3851 89
imp 3852 89
imp 3221 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 186
imp 3847 3865
imp 3748 3866
all 3867
all 3868
all 3869
all 3870
all 3871
= 1680 3223
imp 3873 89
all 3874
imp 3875 89
+ 3228 51
= 112 3877
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 3876 3882
imp 3883 89
imp 3884 3270
imp 3885 89
imp 3886 89
imp 3221 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
+ 5 848
= 1 3899
imp 3898 3900
all 3901
all 3902
+ 849 1
= 3904 3223
imp 3905 89
all 3906
imp 3907 89
+ 3228 848
= 112 3909
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
imp 3908 3914
imp 3915 89
imp 3916 3270
imp 3917 89
imp 3918 89
imp 3221 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
* 848 5
+ 3931 849
= 1 3932
imp 3930 3933
all 3934
all 3935
imp 3936 89
imp 3903 3937
imp 3938 89
imp 3939 89
imp 3872 3940
imp 3941 89
imp 3942 89
imp 3818 3943
imp 3944 89
imp 3945 89
imp 3812 3946
imp 3947 89
imp 3948 89
imp 3744 3949
imp 3950 89
imp 3951 89
imp 3724 3952
imp 3953 89
imp 3713 89
imp 3679 3955
imp 3956 89
imp 3957 89
imp 3560 3958
imp 3959 89
imp 3960 89
imp 3410 3961
imp 3962 89
imp 3963 89
imp 3323 3964
imp 3965 89
imp 3966 89
imp 3674 3967
imp 3968 89
imp 3969 89
imp 3608 3970
imp 3971 89
imp 3972 89
imp 3605 3973
imp 3974 89
hyp
* 849 0
= 169 3977
imp 3978 89
all 3979
imp 3980 89
* 168 0
s 3982
= 7 3983
imp 3984 89
all 3985
imp 3986 89
* 1 3983
+ 3988 5
= 0 3989
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 3987 3994
imp 3995 89
imp 3996 264
imp 3981 3997
all 3998
all 3999
s 3977
* 4001 5
s 4002
= 216 4003
imp 4004 89
all 4005
imp 4006 89
* 1 4003
+ 4008 0
= 17 4009
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 4007 4014
imp 4015 89
+ 3977 51
s 4017
* 4018 5
s 4019
= 665 4020
imp 4021 89
all 4022
imp 4023 89
* 1 4020
+ 4025 112
= 17 4026
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
imp 4024 4031
imp 4032 89
s 222
+ 4034 1
+ 3977 848
s 4036
* 4037 5
s 4038
= 4035 4039
imp 4040 89
all 4041
imp 4042 89
* 1 4039
+ 4044 222
= 17 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4043 4050
imp 4051 89
imp 4052 89
imp 4033 4053
imp 4054 89
imp 4055 89
imp 4016 4056
imp 4057 89
imp 4058 89
imp 4000 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
all 4065
= 562 4020
imp 4067 89
all 4068
imp 4069 89
+ 4025 127
= 17 4071
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
imp 4070 4076
imp 4077 89
= 665 4039
imp 4079 89
all 4080
imp 4081 89
+ 4044 112
= 17 4083
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
imp 4082 4088
imp 4089 89
imp 4090 89
imp 4078 4091
imp 4092 89
imp 4093 89
imp 4016 4094
imp 4095 89
imp 4096 89
imp 4000 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
all 4105
= 1019 4003
imp 4107 89
all 4108
imp 4109 89
+ 4008 364
= 17 4111
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
imp 4110 4116
imp 4117 89
imp 4118 4094
imp 4119 89
imp 4120 89
imp 4000 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
all 4129
all 4130
imp 1015 3997
all 4132
all 4133
imp 4134 1077
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
all 4142
all 4143
all 4144
= 0 800
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
imp 797 4150
imp 4151 89
imp 4152 264
imp 1015 4153
all 4154
all 4155
imp 4156 1077
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
all 4164
all 4165
all 4166
all 4167
spec 1090 0 3976
spec 4168 0 4169
spec 4145 0 4170
spec 4131 0 4171
spec 4106 1 4172
spec 4105 193 4173
= 3325 3253
imp 4175 89
all 4176
imp 4177 89
+ 3258 563
= 112 4179
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
imp 4178 4184
imp 4185 89
imp 4186 89
imp 3251 4187
imp 4188 89
imp 4189 89
imp 3306 4190
imp 4191 89
imp 4192 89
imp 3221 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
= 3412 3253
imp 4205 89
all 4206
imp 4207 89
+ 3258 1264
= 112 4209
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 4208 4214
imp 4215 89
imp 4216 89
imp 3479 4217
imp 4218 89
imp 4219 89
imp 3306 4220
imp 4221 89
imp 4222 89
imp 3221 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
* 880 0
s 4235
= 665 4236
imp 4237 89
all 4238
imp 4239 89
* 1 4236
+ 4241 112
= 0 4242
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
imp 4240 4247
imp 4248 89
* 897 0
s 4250
= 169 4251
imp 4252 89
all 4253
imp 4254 89
* 1 4251
+ 4256 17
= 0 4257
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
imp 4255 4262
imp 4263 89
* 914 0
s 4265
= 7 4266
imp 4267 89
all 4268
imp 4269 89
* 1 4266
+ 4271 5
= 0 4272
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 4270 4277
imp 4278 89
imp 4279 89
imp 4264 4280
imp 4281 89
imp 4282 89
imp 4249 4283
imp 4284 89
* 1397 0
s 4286
= 169 4287
imp 4288 89
all 4289
imp 4290 89
* 1 4287
+ 4292 17
= 0 4293
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
imp 4291 4298
imp 4299 89
* 1414 0
s 4301
= 1680 4302
imp 4303 89
all 4304
imp 4305 89
* 1 4302
+ 4307 51
= 0 4308
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 4306 4313
imp 4314 89
* 1431 0
s 4316
= 665 4317
imp 4318 89
all 4319
imp 4320 89
* 1 4317
+ 4322 112
= 0 4323
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
imp 4321 4328
imp 4329 89
imp 4330 89
imp 4315 4331
imp 4332 89
imp 4333 89
imp 4300 4334
imp 4335 89
imp 4336 89
imp 1667 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 1660 4342
imp 1663 4343
all 4344
= 1726 4287
imp 4346 89
all 4347
imp 4348 89
+ 4292 519
= 0 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 4349 4355
imp 4356 89
= 665 4302
imp 4358 89
all 4359
imp 4360 89
+ 4307 112
= 0 4362
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
imp 4361 4367
imp 4368 89
= 169 4317
imp 4370 89
all 4371
imp 4372 89
+ 4322 17
= 0 4374
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
imp 4373 4379
imp 4380 89
imp 4381 89
imp 4369 4382
imp 4383 89
imp 4384 89
imp 4357 4385
imp 4386 89
imp 4387 89
imp 1724 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
= 562 4287
imp 4394 89
all 4395
imp 4396 89
+ 4292 127
= 0 4398
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
imp 4397 4403
imp 4404 89
= 169 4302
imp 4406 89
all 4407
imp 4408 89
+ 4307 17
= 0 4410
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 4409 4415
imp 4416 89
= 1019 4317
imp 4418 89
all 4419
imp 4420 89
+ 4322 364
= 0 4422
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
imp 4421 4427
imp 4428 89
imp 4429 89
imp 4417 4430
imp 4431 89
imp 4432 89
imp 4405 4433
imp 4434 89
imp 4435 89
imp 1724 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 4393 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 1663 4447
imp 1720 4448
all 4449
all 4450
imp 4451 89
imp 4345 4452
imp 4453 89
imp 4454 89
imp 1662 4455
imp 4456 89
imp 4285 4457
imp 3564 4458
all 4459
all 4460
all 4461
all 4462
= 0 0
= 168 168
imp 4464 4465
= 0 193
= 112 0
= 7 0
imp 4469 89
all 4470
imp 4471 89
* 1397 112
s 4473
= 169 4474
imp 4475 89
all 4476
imp 4477 89
* 1 4474
+ 4479 17
= 127 4480
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
imp 4478 4485
imp 4486 89
* 1414 112
s 4488
= 1680 4489
imp 4490 89
all 4491
imp 4492 89
* 1 4489
+ 4494 51
= 127 4495
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
imp 4493 4500
imp 4501 89
* 1431 112
s 4503
= 3325 4504
imp 4505 89
all 4506
imp 4507 89
* 1 4504
+ 4509 563
= 127 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 4508 4515
imp 4516 89
imp 4517 89
imp 4502 4518
imp 4519 89
imp 4520 89
imp 4487 4521
imp 4522 89
imp 4523 89
imp 4472 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 4468 4529
imp 4467 4530
all 4531
= 0 6
= 127 193
* 1397 364
s 4535
= 216 4536
imp 4537 89
all 4538
imp 4539 89
* 1 4536
+ 4541 0
= 512 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 4540 4547
imp 4548 89
* 1414 364
s 4550
= 665 4551
imp 4552 89
all 4553
imp 4554 89
* 1 4551
+ 4556 112
= 512 4557
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 4555 4562
imp 4563 89
* 1431 364
s 4565
= 169 4566
imp 4567 89
all 4568
imp 4569 89
* 1 4566
+ 4571 17
= 512 4572
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
imp 4570 4577
imp 4578 89
imp 4579 89
imp 4564 4580
imp 4581 89
imp 4582 89
imp 4549 4583
imp 4584 89
imp 4585 89
imp 4472 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
= 562 4536
imp 4592 89
all 4593
imp 4594 89
+ 4541 127
= 512 4596
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
imp 4595 4601
imp 4602 89
= 169 4551
imp 4604 89
all 4605
imp 4606 89
+ 4556 17
= 512 4608
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
imp 4607 4613
imp 4614 89
= 3455 4566
imp 4616 89
all 4617
imp 4618 89
+ 4571 1725
= 512 4620
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
imp 4619 4625
imp 4626 89
imp 4627 89
imp 4615 4628
imp 4629 89
imp 4630 89
imp 4603 4631
imp 4632 89
imp 4633 89
imp 4472 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
imp 4591 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4534 4645
imp 4533 4646
all 4647
all 4648
imp 4649 89
imp 4532 4650
imp 4651 89
imp 4652 89
imp 4466 4653
imp 4654 89
= 690 943
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
imp 941 4660
imp 4661 89
= 690 958
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
imp 956 4667
imp 4668 89
= 690 973
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 971 4674
imp 4675 89
imp 4676 89
imp 4669 4677
imp 4678 89
imp 4679 89
imp 4662 4680
imp 4681 89
= 798 1853
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 1852 4687
imp 4688 89
= 798 1865
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
imp 1864 4694
imp 4695 89
= 798 1877
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
imp 1876 4701
imp 4702 89
imp 4703 89
imp 4696 4704
imp 4705 89
imp 4706 89
imp 4689 4707
imp 4708 89
imp 4709 89
imp 1667 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 1660 4715
imp 1663 4716
all 4717
= 1098 1904
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
imp 1903 4723
imp 4724 89
= 1098 1550
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 1548 4730
imp 4731 89
= 1098 1565
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 1563 4737
imp 4738 89
imp 4739 89
imp 4732 4740
imp 4741 89
imp 4742 89
imp 4725 4743
imp 4744 89
imp 4745 89
imp 1724 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
= 1098 1535
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
imp 1533 4756
imp 4757 89
= 1098 1924
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
imp 1923 4763
imp 4764 89
= 1098 1936
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
imp 1935 4770
imp 4771 89
imp 4772 89
imp 4765 4773
imp 4774 89
imp 4775 89
imp 4758 4776
imp 4777 89
imp 4778 89
imp 1724 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 4751 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 1663 4790
imp 1720 4791
all 4792
all 4793
imp 4794 89
imp 4718 4795
imp 4796 89
imp 4797 89
imp 1662 4798
imp 4799 89
imp 4682 4800
imp 567 4801
all 4802
all 4803
all 4804
all 4805
= 127 3299
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
imp 3298 4811
imp 4812 89
= 127 3244
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
imp 3242 4818
imp 4819 89
= 127 4179
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 4178 4825
imp 4826 89
imp 4827 89
imp 4820 4828
imp 4829 89
imp 4830 89
imp 4813 4831
imp 4832 89
imp 4833 89
imp 4806 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
spec 4232 5 3976
spec 4840 1 3976
= 562 51
imp 4845 89
all 4846
imp 4847 89
imp 4848 3565
all 4849
all 4850
all 4851
all 4852
imp 4853 4059
imp 4854 89
spec 3596 0 3976
imp 3996 763
imp 3981 4857
all 4858
all 4859
* 4001 17
s 4861
= 216 4862
imp 4863 89
all 4864
imp 4865 89
* 1 4862
+ 4867 0
= 112 4868
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
imp 4866 4873
imp 4874 89
* 4018 17
s 4876
= 562 4877
imp 4878 89
all 4879
imp 4880 89
* 1 4877
+ 4882 127
= 112 4883
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
imp 4881 4888
imp 4889 89
* 4037 17
s 4891
= 7 4892
imp 4893 89
all 4894
imp 4895 89
* 1 4892
+ 4897 5
= 112 4898
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 4896 4903
imp 4904 89
imp 4905 89
imp 4890 4906
imp 4907 89
imp 4908 89
imp 4875 4909
imp 4910 89
= 1 222
imp 4464 4912
= 127 0
* 1397 127
s 4915
= 169 4916
imp 4917 89
all 4918
imp 4919 89
* 1 4916
+ 4921 17
= 364 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4920 4927
imp 4928 89
* 1414 127
s 4930
= 1680 4931
imp 4932 89
all 4933
imp 4934 89
* 1 4931
+ 4936 51
= 364 4937
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
imp 4935 4942
imp 4943 89
* 1431 127
s 4945
= 665 4946
imp 4947 89
all 4948
imp 4949 89
* 1 4946
+ 4951 112
= 364 4952
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 4950 4957
imp 4958 89
imp 4959 89
imp 4944 4960
imp 4961 89
imp 4962 89
imp 4929 4963
imp 4964 89
imp 4965 89
imp 4472 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4914 4971
imp 4467 4972
all 4973
= 364 193
* 1397 512
s 4976
= 216 4977
imp 4978 89
all 4979
imp 4980 89
* 1 4977
+ 4982 0
= 519 4983
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
imp 4981 4988
imp 4989 89
* 1414 512
s 4991
= 665 4992
imp 4993 89
all 4994
imp 4995 89
* 1 4992
+ 4997 112
= 519 4998
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 4996 5003
imp 5004 89
* 1431 512
s 5006
= 169 5007
imp 5008 89
all 5009
imp 5010 89
* 1 5007
+ 5012 17
= 519 5013
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
imp 5011 5018
imp 5019 89
imp 5020 89
imp 5005 5021
imp 5022 89
imp 5023 89
imp 4990 5024
imp 5025 89
imp 5026 89
imp 4472 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
= 562 4977
imp 5033 89
all 5034
imp 5035 89
+ 4982 127
= 519 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 5036 5042
imp 5043 89
= 169 4992
imp 5045 89
all 5046
imp 5047 89
+ 4997 17
= 519 5049
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
imp 5048 5054
imp 5055 89
= 1019 5007
imp 5057 89
all 5058
imp 5059 89
+ 5012 364
= 519 5061
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
imp 5060 5066
imp 5067 89
imp 5068 89
imp 5056 5069
imp 5070 89
imp 5071 89
imp 5044 5072
imp 5073 89
imp 5074 89
imp 4472 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
imp 5032 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 4975 5086
imp 4533 5087
all 5088
all 5089
imp 5090 89
imp 4974 5091
imp 5092 89
imp 5093 89
imp 4913 5094
imp 5095 89
imp 4848 2367
all 5097
all 5098
all 5099
all 5100
imp 5096 5101
imp 4911 5102
imp 4463 5103
imp 4860 5104
imp 3996 2396
imp 3981 5106
all 5107
all 5108
* 4001 112
s 5110
= 216 5111
imp 5112 89
all 5113
imp 5114 89
* 1 5111
+ 5116 0
= 127 5117
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
imp 5115 5122
imp 5123 89
* 4018 112
s 5125
= 169 5126
imp 5127 89
all 5128
imp 5129 89
* 1 5126
+ 5131 17
= 127 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5130 5137
imp 5138 89
* 4037 112
s 5140
= 7 5141
imp 5142 89
all 5143
imp 5144 89
* 1 5141
+ 5146 5
= 127 5147
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 5145 5152
imp 5153 89
imp 5154 89
imp 5139 5155
imp 5156 89
imp 5157 89
imp 5124 5158
imp 5159 89
imp 4464 1661
= 169 4536
imp 5162 89
all 5163
imp 5164 89
+ 4541 17
= 512 5166
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
imp 5165 5171
imp 5172 89
= 1680 4551
imp 5174 89
all 5175
imp 5176 89
+ 4556 51
= 512 5178
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
imp 5177 5183
imp 5184 89
= 665 4566
imp 5186 89
all 5187
imp 5188 89
+ 4571 112
= 512 5190
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
imp 5189 5195
imp 5196 89
imp 5197 89
imp 5185 5198
imp 5199 89
imp 5200 89
imp 5173 5201
imp 5202 89
imp 5203 89
imp 4472 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 1660 5209
imp 4467 5210
all 5211
= 216 1460
imp 5213 89
all 5214
imp 5215 89
+ 1465 0
= 690 5217
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
imp 5216 5222
imp 5223 89
imp 5224 1507
imp 5225 89
imp 5226 89
imp 4472 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
= 169 1475
imp 5233 89
all 5234
imp 5235 89
+ 1480 17
= 690 5237
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 5236 5242
imp 5243 89
= 1019 1490
imp 5245 89
all 5246
imp 5247 89
+ 1495 364
= 690 5249
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
imp 5248 5254
imp 5255 89
imp 5256 89
imp 5244 5257
imp 5258 89
imp 5259 89
imp 1473 5260
imp 5261 89
imp 5262 89
imp 4472 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 5232 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 1663 5274
imp 4533 5275
all 5276
all 5277
imp 5278 89
imp 5212 5279
imp 5280 89
imp 5281 89
imp 5161 5282
imp 5283 89
imp 4848 2753
all 5285
all 5286
all 5287
all 5288
imp 5284 5289
imp 5160 5290
imp 4463 5291
imp 5109 5292
all 5293
imp 3996 528
imp 3981 5295
all 5296
all 5297
* 4001 127
s 5299
= 665 5300
imp 5301 89
all 5302
imp 5303 89
* 1 5300
+ 5305 112
= 364 5306
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 5304 5311
imp 5312 89
* 4018 127
s 5314
= 169 5315
imp 5316 89
all 5317
imp 5318 89
* 1 5315
+ 5320 17
= 364 5321
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
imp 5319 5326
imp 5327 89
* 4037 127
s 5329
= 7 5330
imp 5331 89
all 5332
imp 5333 89
* 1 5330
+ 5335 5
= 364 5336
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
imp 5334 5341
imp 5342 89
imp 5343 89
imp 5328 5344
imp 5345 89
imp 5346 89
imp 5313 5347
imp 5348 89
= 169 4977
imp 5350 89
all 5351
imp 5352 89
+ 4982 17
= 519 5354
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
imp 5353 5359
imp 5360 89
= 1680 4992
imp 5362 89
all 5363
imp 5364 89
+ 4997 51
= 519 5366
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
imp 5365 5371
imp 5372 89
= 665 5007
imp 5374 89
all 5375
imp 5376 89
+ 5012 112
= 519 5378
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
imp 5377 5383
imp 5384 89
imp 5385 89
imp 5373 5386
imp 5387 89
imp 5388 89
imp 5361 5389
imp 5390 89
imp 5391 89
imp 4472 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 1660 5397
imp 1663 5398
all 5399
= 1726 1591
imp 5401 89
all 5402
imp 5403 89
+ 1596 519
= 739 5405
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
imp 5404 5410
imp 5411 89
imp 5412 1638
imp 5413 89
imp 5414 89
imp 4472 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
= 169 1606
imp 5421 89
all 5422
imp 5423 89
+ 1611 17
= 739 5425
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
imp 5424 5430
imp 5431 89
= 1019 1621
imp 5433 89
all 5434
imp 5435 89
+ 1626 364
= 739 5437
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
imp 5436 5442
imp 5443 89
imp 5444 89
imp 5432 5445
imp 5446 89
imp 5447 89
imp 1604 5448
imp 5449 89
imp 5450 89
imp 4472 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
imp 5420 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 1663 5462
imp 1720 5463
all 5464
all 5465
imp 5466 89
imp 5400 5467
imp 5468 89
imp 5469 89
imp 1662 5470
imp 5471 89
imp 4848 2361
all 5473
all 5474
all 5475
all 5476
imp 5472 5477
imp 5349 5478
imp 4463 5479
imp 5298 5480
all 5481
all 5482
imp 3996 699
imp 2774 5484
all 5485
all 5486
imp 2782 4458
all 5488
all 5489
all 5490
all 5491
imp 5492 2973
imp 5487 5493
all 5494
all 5495
all 5496
= 739 692
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
imp 689 5502
imp 5503 89
imp 3996 5504
imp 2774 5505
all 5506
all 5507
= 519 2795
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
imp 2793 5513
imp 5514 89
= 519 2810
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
imp 2808 5520
imp 5521 89
= 519 2825
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
imp 2823 5527
imp 5528 89
imp 5529 89
imp 5522 5530
imp 5531 89
imp 5532 89
imp 5515 5533
imp 5534 89
= 739 2843
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
imp 2842 5540
imp 5541 89
= 739 2855
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 2854 5547
imp 5548 89
= 739 2867
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 2866 5554
imp 5555 89
imp 5556 89
imp 5549 5557
imp 5558 89
imp 5559 89
imp 5542 5560
imp 5561 89
imp 5562 89
imp 1667 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 1660 5568
imp 1663 5569
all 5570
= 861 2894
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 2893 5576
imp 5577 89
= 861 1422
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
imp 1420 5583
imp 5584 89
= 861 1439
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
imp 1437 5590
imp 5591 89
imp 5592 89
imp 5585 5593
imp 5594 89
imp 5595 89
imp 5578 5596
imp 5597 89
imp 5598 89
imp 1724 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
= 861 1405
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 1403 5609
imp 5610 89
= 861 2914
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
imp 2913 5616
imp 5617 89
= 861 2926
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
imp 2925 5623
imp 5624 89
imp 5625 89
imp 5618 5626
imp 5627 89
imp 5628 89
imp 5611 5629
imp 5630 89
imp 5631 89
imp 1724 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 5604 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 1663 5643
imp 1720 5644
all 5645
all 5646
imp 5647 89
imp 5571 5648
imp 5649 89
imp 5650 89
imp 1662 5651
imp 5652 89
= 861 1136
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
imp 1134 5658
imp 5659 89
= 861 1151
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
imp 1149 5665
imp 5666 89
= 861 1166
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 1164 5672
imp 5673 89
imp 5674 89
imp 5667 5675
imp 5676 89
imp 5677 89
imp 5660 5678
imp 5679 89
= 1733 1991
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
imp 1989 5685
imp 5686 89
= 1733 2006
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
imp 2004 5692
imp 5693 89
= 1733 2021
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
imp 2019 5699
imp 5700 89
imp 5701 89
imp 5694 5702
imp 5703 89
imp 5704 89
imp 5687 5705
imp 5706 89
imp 5707 89
imp 1667 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 1660 5713
imp 1663 5714
all 5715
= 2528 2052
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
imp 2049 5721
imp 5722 89
= 2528 2067
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
imp 2065 5728
imp 5729 89
= 2528 2082
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
imp 2080 5735
imp 5736 89
imp 5737 89
imp 5730 5738
imp 5739 89
imp 5740 89
imp 5723 5741
imp 5742 89
imp 5743 89
imp 1724 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
= 2528 2106
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
imp 2105 5754
imp 5755 89
= 2528 2118
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
imp 2117 5761
imp 5762 89
= 2528 2130
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
imp 2129 5768
imp 5769 89
imp 5770 89
imp 5763 5771
imp 5772 89
imp 5773 89
imp 5756 5774
imp 5775 89
imp 5776 89
imp 1724 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
imp 5749 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 1663 5788
imp 1720 5789
all 5790
all 5791
imp 5792 89
imp 5716 5793
imp 5794 89
imp 5795 89
imp 1662 5796
imp 5797 89
imp 5680 5798
imp 2966 5799
all 5800
all 5801
all 5802
all 5803
imp 5653 5804
imp 5535 5805
imp 5492 5806
imp 5508 5807
all 5808
all 5809
all 5810
all 5811
all 5497
all 5813
imp 4152 699
imp 2774 5815
all 5816
all 5817
= 0 2433
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
imp 2431 5823
imp 5824 89
= 0 2448
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
imp 2446 5830
imp 5831 89
= 0 2463
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
imp 2461 5837
imp 5838 89
imp 5839 89
imp 5832 5840
imp 5841 89
imp 5842 89
imp 5825 5843
imp 5844 89
= 0 2481
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
imp 2480 5850
imp 5851 89
= 0 2493
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
imp 2492 5857
imp 5858 89
= 0 2505
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
imp 2504 5864
imp 5865 89
imp 5866 89
imp 5859 5867
imp 5868 89
imp 5869 89
imp 5852 5870
imp 5871 89
imp 5872 89
imp 1667 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 1660 5878
imp 1663 5879
all 5880
= 0 2537
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 2534 5886
imp 5887 89
= 0 2552
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 2550 5893
imp 5894 89
= 0 2567
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 2565 5900
imp 5901 89
imp 5902 89
imp 5895 5903
imp 5904 89
imp 5905 89
imp 5888 5906
imp 5907 89
imp 5908 89
imp 1724 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
= 0 2591
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
imp 2590 5919
imp 5920 89
= 0 2603
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
imp 2602 5926
imp 5927 89
= 0 2615
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
imp 2614 5933
imp 5934 89
imp 5935 89
imp 5928 5936
imp 5937 89
imp 5938 89
imp 5921 5939
imp 5940 89
imp 5941 89
imp 1724 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 5914 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 1663 5953
imp 1720 5954
all 5955
all 5956
imp 5957 89
imp 5881 5958
imp 5959 89
imp 5960 89
imp 1662 5961
imp 5962 89
imp 5845 5963
imp 2782 5964
all 5965
all 5966
all 5967
all 5968
imp 5969 2973
imp 5818 5970
all 5971
all 5972
all 5973
all 5974
all 5975
all 5976
spec 2982 0 3976
spec 5977 0 5978
spec 5814 5 5979
spec 5812 1 5980
spec 5497 0 5981
spec 5483 0 5982
spec 5294 17 5983
spec 5105 168 5984
mp 4000 5985 3976
mp 4463 5986 3976
mp 4058 5987 3976
mp 4655 5988 3976
mp 4853 3976 5989
mp 4058 5990 3976
intro 5991
mp 4855 4856 5992
intro 5993
mp 3598 4844 5994
intro 5995
mp 4842 4843 5996
intro 5997
intro 5998
refl 168
law 6000
intro 6001
mp 4466 3976 6002
= 0 1
imp 6004 89
imp 283 6005
spec 189 0 3976
spec 6006 193 6007
spec 220 1 3976
mp 220 6008 6009
mp 4467 6010 3976
intro 6011
dne 6012
intro 6013
intro 6014
gen 6015
mp 4532 3976 6016
= 216 168
imp 6018 89
all 6019
imp 6020 89
spec 6006 6 6007
spec 220 5 3976
mp 6021 6022 6023
mp 4533 6024 3976
intro 6025
dne 6026
intro 6027
intro 6028
gen 6029
gen 6030
mp 4649 6017 6031
intro 6032
mp 4652 6003 6033
intro 6034
mp 4655 5999 6035
intro 6036
= 0 2795
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
imp 2793 6042
imp 6043 89
= 0 2810
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 2808 6049
imp 6050 89
= 0 2825
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
imp 2823 6056
imp 6057 89
imp 6058 89
imp 6051 6059
imp 6060 89
imp 6061 89
imp 6044 6062
imp 6063 89
= 0 2843
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
imp 2842 6069
imp 6070 89
= 0 2855
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 2854 6076
imp 6077 89
= 0 2867
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
imp 2866 6083
imp 6084 89
imp 6085 89
imp 6078 6086
imp 6087 89
imp 6088 89
imp 6071 6089
imp 6090 89
imp 6091 89
imp 1667 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 1660 6097
imp 1663 6098
all 6099
= 0 2894
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 2893 6105
imp 6106 89
= 0 1422
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
imp 1420 6112
imp 6113 89
= 0 1439
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 1437 6119
imp 6120 89
imp 6121 89
imp 6114 6122
imp 6123 89
imp 6124 89
imp 6107 6125
imp 6126 89
imp 6127 89
imp 1724 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
= 0 1405
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 1403 6138
imp 6139 89
= 0 2914
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
imp 2913 6145
imp 6146 89
= 0 2926
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
imp 2925 6152
imp 6153 89
imp 6154 89
imp 6147 6155
imp 6156 89
imp 6157 89
imp 6140 6158
imp 6159 89
imp 6160 89
imp 1724 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
imp 6133 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 1663 6172
imp 1720 6173
all 6174
all 6175
imp 6176 89
imp 6100 6177
imp 6178 89
imp 6179 89
imp 1662 6180
imp 6181 89
imp 6064 6182
imp 3564 6183
all 6184
all 6185
all 6186
all 6187
spec 3571 0 3976
spec 6188 0 6189
mp 4463 6037 6190
intro 6191
mp 4058 3976 3976
intro 6193
intro 6194
mp 4060 3976 6195
intro 6196
dne 6197
mp 4058 6192 6198
intro 6199
mp 4000 3976 3976
intro 6201
intro 6202
mp 4060 3976 6203
intro 6204
dne 6205
mp 4000 6200 6206
intro 6207
mp 4061 6208 3976
mp 4234 3976 6209
intro 6210
gen 6211
mp 4063 3976 6212
intro 6213
dne 6214
mp 4204 3976 6215
intro 6216
gen 6217
mp 4066 4174 6218
intro 6219
dne 6220
gen 6221
mp 3605 3976 6222
imp 3349 3533
imp 6224 89
imp 6225 89
imp 3424 6226
imp 6227 89
imp 6228 89
imp 3221 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
= 1265 3253
imp 6241 89
all 6242
imp 6243 89
+ 3258 512
= 112 6245
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
imp 6244 6250
imp 6251 89
imp 6252 89
imp 3349 6253
imp 6254 89
imp 6255 89
imp 3467 6256
imp 6257 89
imp 6258 89
imp 3221 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
s 2962
+ 6271 1
= 6272 3223
imp 6273 89
all 6274
imp 6275 89
+ 3228 2962
= 112 6277
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
imp 6276 6282
imp 6283 89
= 1726 3253
imp 6285 89
all 6286
imp 6287 89
+ 3258 519
= 112 6289
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 6288 6294
imp 6295 89
imp 6296 89
imp 3349 6297
imp 6298 89
imp 6299 89
imp 6284 6300
imp 6301 89
imp 6302 89
imp 3221 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
* 849 563
= 169 6315
imp 6316 89
all 6317
imp 6318 89
imp 528 264
imp 6319 6320
all 6321
all 6322
* 849 222
s 6324
* 6325 5
s 6326
= 3455 6327
imp 6328 89
all 6329
imp 6330 89
* 1 6327
+ 6332 1725
= 17 6333
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 6331 6338
imp 6339 89
+ 6324 51
s 6341
* 6342 5
s 6343
= 216 6344
imp 6345 89
all 6346
imp 6347 89
* 1 6344
+ 6349 0
= 17 6350
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 6348 6355
imp 6356 89
+ 6324 848
s 6358
* 6359 5
s 6360
= 1265 6361
imp 6362 89
all 6363
imp 6364 89
* 1 6361
+ 6366 512
= 17 6367
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
imp 6365 6372
imp 6373 89
imp 6374 89
imp 6357 6375
imp 6376 89
imp 6377 89
imp 6340 6378
imp 6379 89
imp 6380 89
imp 6323 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
all 6387
* 849 1264
= 169 6389
imp 6390 89
all 6391
imp 6392 89
imp 6393 700
all 6394
all 6395
* 849 561
s 6397
* 6398 5
s 6399
= 6272 6400
imp 6401 89
all 6402
imp 6403 89
* 1 6400
+ 6405 2962
= 17 6406
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
imp 6404 6411
imp 6412 89
+ 6397 51
s 6414
* 6415 5
s 6416
= 216 6417
imp 6418 89
all 6419
imp 6420 89
* 1 6417
+ 6422 0
= 17 6423
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
imp 6421 6428
imp 6429 89
+ 6397 848
s 6431
* 6432 5
s 6433
= 665 6434
imp 6435 89
all 6436
imp 6437 89
* 1 6434
+ 6439 112
= 17 6440
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
imp 6438 6445
imp 6446 89
imp 6447 89
imp 6430 6448
imp 6449 89
imp 6450 89
imp 6413 6451
imp 6452 89
imp 6453 89
imp 6396 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
* 849 1725
= 169 6463
imp 6464 89
all 6465
imp 6466 89
imp 748 264
imp 6467 6468
all 6469
all 6470
s 739
s 6472
+ 6473 1
s 6315
* 6475 5
s 6476
= 6474 6477
imp 6478 89
all 6479
imp 6480 89
* 1 6477
+ 6482 6472
= 17 6483
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
imp 6481 6488
imp 6489 89
+ 6315 51
s 6491
* 6492 5
s 6493
= 562 6494
imp 6495 89
all 6496
imp 6497 89
* 1 6494
+ 6499 127
= 17 6500
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
imp 6498 6505
imp 6506 89
+ 6315 848
s 6508
* 6509 5
s 6510
= 665 6511
imp 6512 89
all 6513
imp 6514 89
* 1 6511
+ 6516 112
= 17 6517
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
imp 6515 6522
imp 6523 89
imp 6524 89
imp 6507 6525
imp 6526 89
imp 6527 89
imp 6490 6528
imp 6529 89
imp 6530 89
imp 6471 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
all 6539
* 849 2962
= 169 6541
imp 6542 89
all 6543
imp 6544 89
imp 6545 808
all 6546
all 6547
s 6389
* 6549 5
s 6550
= 1019 6551
imp 6552 89
all 6553
imp 6554 89
* 1 6551
+ 6556 364
= 17 6557
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
imp 6555 6562
imp 6563 89
+ 6389 51
s 6565
* 6566 5
s 6567
= 562 6568
imp 6569 89
all 6570
imp 6571 89
* 1 6568
+ 6573 127
= 17 6574
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
imp 6572 6579
imp 6580 89
+ 6389 848
s 6582
* 6583 5
s 6584
= 665 6585
imp 6586 89
all 6587
imp 6588 89
* 1 6585
+ 6590 112
= 17 6591
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
imp 6589 6596
imp 6597 89
imp 6598 89
imp 6581 6599
imp 6600 89
imp 6601 89
imp 6564 6602
imp 6603 89
imp 6604 89
imp 6548 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
all 6613
all 6614
imp 870 264
imp 1015 6616
all 6617
all 6618
imp 6619 1077
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
all 6627
all 6628
all 6629
= 1098 800
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
imp 797 6635
imp 6636 89
imp 6637 264
imp 1015 6638
all 6639
all 6640
imp 6641 1077
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
all 6649
all 6650
all 6651
all 6652
spec 1090 17 3976
spec 6653 5 6654
spec 6630 193 6655
spec 6615 561 6656
spec 6540 0 6657
spec 6462 112 6658
= 6474 3223
imp 6660 89
all 6661
imp 6662 89
+ 3228 6472
= 112 6664
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
imp 6663 6669
imp 6670 89
= 3749 3253
imp 6672 89
all 6673
imp 6674 89
+ 3258 690
= 112 6676
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
imp 6675 6681
imp 6682 89
imp 6683 89
imp 3349 6684
imp 6685 89
imp 6686 89
imp 6671 6687
imp 6688 89
imp 6689 89
imp 3221 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
s 798
s 6702
+ 6703 1
= 6704 3223
imp 6705 89
all 6706
imp 6707 89
+ 3228 6702
= 112 6709
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
imp 6708 6714
imp 6715 89
+ 6472 1
= 6717 3253
imp 6718 89
all 6719
imp 6720 89
+ 3258 739
= 112 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
imp 6721 6727
imp 6728 89
imp 6729 89
imp 3349 6730
imp 6731 89
imp 6732 89
imp 6716 6733
imp 6734 89
imp 6735 89
imp 3221 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
= 7 561
imp 6748 89
all 6749
imp 6750 89
imp 3390 6297
imp 6752 89
imp 6753 89
imp 3761 6754
imp 6755 89
imp 6756 89
imp 6751 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
= 1264 0
= 364 51
imp 6763 6764
= 1725 193
= 7 563
imp 6767 89
all 6768
imp 6769 89
= 3749 4504
imp 6771 89
all 6772
imp 6773 89
+ 4509 690
= 127 6775
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
imp 6774 6780
imp 6781 89
imp 6782 89
imp 4502 6783
imp 6784 89
imp 6785 89
imp 4487 6786
imp 6787 89
imp 6788 89
imp 6770 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 4464 6794
imp 6766 6795
all 6796
= 2962 6
= 7 1725
imp 6799 89
all 6800
imp 6801 89
s 861
s 6803
+ 6804 1
= 6805 4536
imp 6806 89
all 6807
imp 6808 89
+ 4541 6803
= 512 6810
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
imp 6809 6815
imp 6816 89
imp 6817 4583
imp 6818 89
imp 6819 89
imp 6802 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
+ 6702 1
= 6826 4566
imp 6827 89
all 6828
imp 6829 89
+ 4571 798
= 512 6831
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
imp 6830 6836
imp 6837 89
imp 6838 89
imp 4615 6839
imp 6840 89
imp 6841 89
imp 4603 6842
imp 6843 89
imp 6844 89
imp 6802 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
imp 6825 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 4467 6856
imp 6798 6857
all 6858
all 6859
imp 6860 89
imp 6797 6861
imp 6862 89
imp 6863 89
imp 6765 6864
imp 6865 89
= 127 6664
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 6663 6871
imp 6872 89
= 127 3342
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 3341 6878
imp 6879 89
= 127 6676
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
imp 6675 6885
imp 6886 89
imp 6887 89
imp 6880 6888
imp 6889 89
imp 6890 89
imp 6873 6891
imp 6892 89
imp 6893 89
imp 4806 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
spec 6745 5 3976
spec 6900 1 3976
= 562 3454
imp 6905 89
all 6906
imp 6907 89
imp 6908 3565
all 6909
all 6910
all 6911
all 6912
imp 6913 6381
imp 6914 89
spec 6306 168 3976
= 562 1725
imp 6917 89
all 6918
imp 6919 89
imp 6920 2361
all 6921
all 6922
all 6923
all 6924
imp 699 763
imp 6393 6926
all 6927
all 6928
* 6398 17
s 6930
= 6272 6931
imp 6932 89
all 6933
imp 6934 89
* 1 6931
+ 6936 2962
= 112 6937
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
imp 6935 6942
imp 6943 89
* 6415 17
s 6945
= 216 6946
imp 6947 89
all 6948
imp 6949 89
* 1 6946
+ 6951 0
= 112 6952
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
imp 6950 6957
imp 6958 89
* 6432 17
s 6960
= 7 6961
imp 6962 89
all 6963
imp 6964 89
* 1 6961
+ 6966 5
= 112 6967
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
imp 6965 6972
imp 6973 89
imp 6974 89
imp 6959 6975
imp 6976 89
imp 6977 89
imp 6944 6978
imp 6979 89
= 1725 0
= 1 51
imp 6981 6982
= 2962 193
= 7 1264
imp 6985 89
all 6986
imp 6987 89
imp 6988 4966
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
imp 4464 6993
imp 6984 6994
all 6995
= 6472 6
= 7 2962
imp 6998 89
all 6999
imp 7000 89
s 1098
s 7002
+ 7003 1
= 7004 4977
imp 7005 89
all 7006
imp 7007 89
+ 4982 7002
= 519 7009
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
imp 7008 7014
imp 7015 89
imp 7016 5024
imp 7017 89
imp 7018 89
imp 7001 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7001 5075
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
imp 7024 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 4467 7035
imp 6997 7036
all 7037
all 7038
imp 7039 89
imp 6996 7040
imp 7041 89
imp 7042 89
imp 6983 7043
imp 7044 89
= 562 6271
imp 7046 89
all 7047
imp 7048 89
imp 7049 2367
all 7050
all 7051
all 7052
all 7053
imp 7045 7054
imp 6980 7055
imp 2971 7056
imp 6929 7057
imp 748 2396
imp 6467 7059
all 7060
all 7061
= 562 6472
imp 7063 89
all 7064
imp 7065 89
imp 7066 3211
all 7067
all 7068
all 7069
all 7070
* 6475 112
s 7072
= 6474 7073
imp 7074 89
all 7075
imp 7076 89
* 1 7073
+ 7078 6472
= 127 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 7077 7084
imp 7085 89
* 6492 112
s 7087
= 169 7088
imp 7089 89
all 7090
imp 7091 89
* 1 7088
+ 7093 17
= 127 7094
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 7092 7099
imp 7100 89
* 6509 112
s 7102
= 7 7103
imp 7104 89
all 7105
imp 7106 89
* 1 7103
+ 7108 5
= 127 7109
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 7107 7114
imp 7115 89
imp 7116 89
imp 7101 7117
imp 7118 89
imp 7119 89
imp 7086 7120
imp 7121 89
= 2962 0
imp 7123 1661
= 6472 193
imp 6802 5204
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 1660 7130
imp 7125 7131
all 7132
= 6702 6
= 7 6472
imp 7135 89
all 7136
imp 7137 89
s 1733
s 7139
+ 7140 1
= 7141 1460
imp 7142 89
all 7143
imp 7144 89
+ 1465 7139
= 690 7146
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
imp 7145 7151
imp 7152 89
imp 7153 1507
imp 7154 89
imp 7155 89
imp 7138 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 7138 5263
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
imp 7161 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 1663 7172
imp 7134 7173
all 7174
all 7175
imp 7176 89
imp 7133 7177
imp 7178 89
imp 7179 89
imp 7124 7180
imp 7181 89
= 562 6473
imp 7183 89
all 7184
imp 7185 89
imp 7186 2753
all 7187
all 7188
all 7189
all 7190
imp 7182 7191
imp 7122 7192
imp 7071 7193
imp 7062 7194
all 7195
imp 807 528
imp 6545 7197
all 7198
all 7199
= 562 6702
imp 7201 89
all 7202
imp 7203 89
imp 7204 2651
all 7205
all 7206
all 7207
all 7208
* 6549 127
s 7210
= 665 7211
imp 7212 89
all 7213
imp 7214 89
* 1 7211
+ 7216 112
= 364 7217
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
imp 7215 7222
imp 7223 89
* 6566 127
s 7225
= 169 7226
imp 7227 89
all 7228
imp 7229 89
* 1 7226
+ 7231 17
= 364 7232
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
imp 7230 7237
imp 7238 89
* 6583 127
s 7240
= 7 7241
imp 7242 89
all 7243
imp 7244 89
* 1 7241
+ 7246 5
= 364 7247
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
imp 7245 7252
imp 7253 89
imp 7254 89
imp 7239 7255
imp 7256 89
imp 7257 89
imp 7224 7258
imp 7259 89
imp 7001 5392
imp 7261 89
imp 7262 89
all 7263
imp 7264 89
imp 1660 7265
imp 1663 7266
all 7267
= 7 6702
imp 7269 89
all 7270
imp 7271 89
imp 7272 5415
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 7272 5451
imp 7278 89
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 7277 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 1663 7288
imp 1720 7289
all 7290
all 7291
imp 7292 89
imp 7268 7293
imp 7294 89
imp 7295 89
imp 1662 7296
imp 7297 89
= 562 6703
imp 7299 89
all 7300
imp 7301 89
imp 7302 2361
all 7303
all 7304
all 7305
all 7306
imp 7298 7307
imp 7260 7308
imp 7209 7309
imp 7200 7310
all 7311
all 7312
imp 870 699
imp 2774 7314
all 7315
all 7316
* 880 1098
s 7318
= 665 7319
imp 7320 89
all 7321
imp 7322 89
* 1 7319
+ 7324 112
= 1733 7325
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 7323 7330
imp 7331 89
* 897 1098
s 7333
= 169 7334
imp 7335 89
all 7336
imp 7337 89
* 1 7334
+ 7339 17
= 1733 7340
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
imp 7338 7345
imp 7346 89
* 914 1098
s 7348
= 7 7349
imp 7350 89
all 7351
imp 7352 89
* 1 7349
+ 7354 5
= 1733 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 7353 7360
imp 7361 89
imp 7362 89
imp 7347 7363
imp 7364 89
imp 7365 89
imp 7332 7366
imp 7367 89
= 169 3091
imp 7369 89
all 7370
imp 7371 89
+ 3096 17
= 2528 7373
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
imp 7372 7378
imp 7379 89
= 1680 3106
imp 7381 89
all 7382
imp 7383 89
+ 3111 51
= 2528 7385
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
imp 7384 7390
imp 7391 89
= 665 3121
imp 7393 89
all 7394
imp 7395 89
+ 3126 112
= 2528 7397
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
imp 7396 7402
imp 7403 89
imp 7404 89
imp 7392 7405
imp 7406 89
imp 7407 89
imp 7380 7408
imp 7409 89
imp 7410 89
imp 1667 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
imp 1660 7416
imp 1663 7417
all 7418
* 1397 2535
s 7420
= 1726 7421
imp 7422 89
all 7423
imp 7424 89
v n17
* 1 7421
+ 7427 519
= 7426 7428
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
imp 7425 7433
imp 7434 89
* 1414 2535
s 7436
= 665 7437
imp 7438 89
all 7439
imp 7440 89
* 1 7437
+ 7442 112
= 7426 7443
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
imp 7441 7448
imp 7449 89
* 1431 2535
s 7451
= 169 7452
imp 7453 89
all 7454
imp 7455 89
* 1 7452
+ 7457 17
= 7426 7458
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
imp 7456 7463
imp 7464 89
imp 7465 89
imp 7450 7466
imp 7467 89
imp 7468 89
imp 7435 7469
imp 7470 89
imp 7471 89
imp 1724 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
= 562 7421
imp 7478 89
all 7479
imp 7480 89
+ 7427 127
= 7426 7482
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
imp 7481 7487
imp 7488 89
= 169 7437
imp 7490 89
all 7491
imp 7492 89
+ 7442 17
= 7426 7494
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
imp 7493 7499
imp 7500 89
= 1019 7452
imp 7502 89
all 7503
imp 7504 89
+ 7457 364
= 7426 7506
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
imp 7505 7511
imp 7512 89
imp 7513 89
imp 7501 7514
imp 7515 89
imp 7516 89
imp 7489 7517
imp 7518 89
imp 7519 89
imp 1724 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
imp 7477 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
imp 1663 7531
imp 1720 7532
all 7533
all 7534
imp 7535 89
imp 7419 7536
imp 7537 89
imp 7538 89
imp 1662 7539
imp 7540 89
imp 7368 7541
imp 2782 7542
all 7543
all 7544
all 7545
all 7546
imp 7547 2973
imp 7317 7548
all 7549
all 7550
all 7551
imp 1107 5504
imp 2774 7553
all 7554
all 7555
* 880 1733
s 7557
= 665 7558
imp 7559 89
all 7560
imp 7561 89
* 1 7558
+ 7563 112
= 2050 7564
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
imp 7562 7569
imp 7570 89
* 897 1733
s 7572
= 169 7573
imp 7574 89
all 7575
imp 7576 89
* 1 7573
+ 7578 17
= 2050 7579
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
imp 7577 7584
imp 7585 89
* 914 1733
s 7587
= 7 7588
imp 7589 89
all 7590
imp 7591 89
* 1 7588
+ 7593 5
= 2050 7594
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
imp 7592 7599
imp 7600 89
imp 7601 89
imp 7586 7602
imp 7603 89
imp 7604 89
imp 7571 7605
imp 7606 89
= 169 2530
imp 7608 89
all 7609
imp 7610 89
+ 2536 17
= 2535 7612
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
imp 7611 7617
imp 7618 89
= 1680 2546
imp 7620 89
all 7621
imp 7622 89
+ 2551 51
= 2535 7624
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
imp 7623 7629
imp 7630 89
= 665 2561
imp 7632 89
all 7633
imp 7634 89
+ 2566 112
= 2535 7636
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 7635 7641
imp 7642 89
imp 7643 89
imp 7631 7644
imp 7645 89
imp 7646 89
imp 7619 7647
imp 7648 89
imp 7649 89
imp 1667 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
imp 1660 7655
imp 1663 7656
all 7657
* 1397 7426
s 7659
= 1726 7660
imp 7661 89
all 7662
imp 7663 89
v n18
* 1 7660
+ 7666 519
= 7665 7667
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
imp 7664 7672
imp 7673 89
* 1414 7426
s 7675
= 665 7676
imp 7677 89
all 7678
imp 7679 89
* 1 7676
+ 7681 112
= 7665 7682
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 7680 7687
imp 7688 89
* 1431 7426
s 7690
= 169 7691
imp 7692 89
all 7693
imp 7694 89
* 1 7691
+ 7696 17
= 7665 7697
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 7695 7702
imp 7703 89
imp 7704 89
imp 7689 7705
imp 7706 89
imp 7707 89
imp 7674 7708
imp 7709 89
imp 7710 89
imp 1724 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
= 562 7660
imp 7717 89
all 7718
imp 7719 89
+ 7666 127
= 7665 7721
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
imp 7720 7726
imp 7727 89
= 169 7676
imp 7729 89
all 7730
imp 7731 89
+ 7681 17
= 7665 7733
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
imp 7732 7738
imp 7739 89
= 1019 7691
imp 7741 89
all 7742
imp 7743 89
+ 7696 364
= 7665 7745
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
imp 7744 7750
imp 7751 89
imp 7752 89
imp 7740 7753
imp 7754 89
imp 7755 89
imp 7728 7756
imp 7757 89
imp 7758 89
imp 1724 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
imp 7716 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 1663 7770
imp 1720 7771
all 7772
all 7773
imp 7774 89
imp 7658 7775
imp 7776 89
imp 7777 89
imp 1662 7778
imp 7779 89
imp 7607 7780
imp 2782 7781
all 7782
all 7783
all 7784
all 7785
imp 7786 5806
imp 7556 7787
all 7788
all 7789
all 7790
all 7791
* 168 1098
s 7793
= 7 7794
imp 7795 89
all 7796
imp 7797 89
* 1 7794
+ 7799 5
= 1733 7800
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
imp 7798 7805
imp 7806 89
imp 7807 699
imp 2774 7808
all 7809
all 7810
* 880 2050
s 7812
= 665 7813
imp 7814 89
all 7815
imp 7816 89
* 1 7813
+ 7818 112
= 2528 7819
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
imp 7817 7824
imp 7825 89
* 897 2050
s 7827
= 169 7828
imp 7829 89
all 7830
imp 7831 89
* 1 7828
+ 7833 17
= 2528 7834
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
imp 7832 7839
imp 7840 89
* 914 2050
s 7842
= 7 7843
imp 7844 89
all 7845
imp 7846 89
* 1 7843
+ 7848 5
= 2528 7849
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
imp 7847 7854
imp 7855 89
imp 7856 89
imp 7841 7857
imp 7858 89
imp 7859 89
imp 7826 7860
imp 7861 89
= 169 7421
imp 7863 89
all 7864
imp 7865 89
+ 7427 17
= 7426 7867
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
imp 7866 7872
imp 7873 89
= 1680 7437
imp 7875 89
all 7876
imp 7877 89
+ 7442 51
= 7426 7879
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
imp 7878 7884
imp 7885 89
= 665 7452
imp 7887 89
all 7888
imp 7889 89
+ 7457 112
= 7426 7891
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
imp 7890 7896
imp 7897 89
imp 7898 89
imp 7886 7899
imp 7900 89
imp 7901 89
imp 7874 7902
imp 7903 89
imp 7904 89
imp 1667 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
imp 1660 7910
imp 1663 7911
all 7912
* 1397 7665
s 7914
= 1726 7915
imp 7916 89
all 7917
imp 7918 89
v n19
* 1 7915
+ 7921 519
= 7920 7922
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
imp 7919 7927
imp 7928 89
* 1414 7665
s 7930
= 665 7931
imp 7932 89
all 7933
imp 7934 89
* 1 7931
+ 7936 112
= 7920 7937
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
imp 7935 7942
imp 7943 89
* 1431 7665
s 7945
= 169 7946
imp 7947 89
all 7948
imp 7949 89
* 1 7946
+ 7951 17
= 7920 7952
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
imp 7950 7957
imp 7958 89
imp 7959 89
imp 7944 7960
imp 7961 89
imp 7962 89
imp 7929 7963
imp 7964 89
imp 7965 89
imp 1724 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
= 562 7915
imp 7972 89
all 7973
imp 7974 89
+ 7921 127
= 7920 7976
imp 7977 89
all 7978
imp 7979 89
imp 7980 89
imp 7975 7981
imp 7982 89
= 169 7931
imp 7984 89
all 7985
imp 7986 89
+ 7936 17
= 7920 7988
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
imp 7987 7993
imp 7994 89
= 1019 7946
imp 7996 89
all 7997
imp 7998 89
+ 7951 364
= 7920 8000
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
imp 7999 8005
imp 8006 89
imp 8007 89
imp 7995 8008
imp 8009 89
imp 8010 89
imp 7983 8011
imp 8012 89
imp 8013 89
imp 1724 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
imp 7971 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
imp 1663 8025
imp 1720 8026
all 8027
all 8028
imp 8029 89
imp 7913 8030
imp 8031 89
imp 8032 89
imp 1662 8033
imp 8034 89
imp 7862 8035
imp 2782 8036
all 8037
all 8038
all 8039
all 8040
imp 8041 2973
imp 7811 8042
all 8043
all 8044
all 8045
all 8046
all 8047
= 2050 800
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
imp 797 8053
imp 8054 89
imp 8055 699
imp 2774 8056
all 8057
all 8058
= 2535 2433
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
imp 2431 8064
imp 8065 89
= 2535 2448
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
imp 2446 8071
imp 8072 89
= 2535 2463
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
imp 2461 8078
imp 8079 89
imp 8080 89
imp 8073 8081
imp 8082 89
imp 8083 89
imp 8066 8084
imp 8085 89
= 7665 2481
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
imp 2480 8091
imp 8092 89
= 7665 2493
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
imp 2492 8098
imp 8099 89
= 7665 2505
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
imp 2504 8105
imp 8106 89
imp 8107 89
imp 8100 8108
imp 8109 89
imp 8110 89
imp 8093 8111
imp 8112 89
imp 8113 89
imp 1667 8114
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
imp 1660 8119
imp 1663 8120
all 8121
v n20
= 8123 2537
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
imp 2534 8128
imp 8129 89
= 8123 2552
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
imp 2550 8135
imp 8136 89
= 8123 2567
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
imp 2565 8142
imp 8143 89
imp 8144 89
imp 8137 8145
imp 8146 89
imp 8147 89
imp 8130 8148
imp 8149 89
imp 8150 89
imp 1724 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
= 8123 2591
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
imp 2590 8161
imp 8162 89
= 8123 2603
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
imp 2602 8168
imp 8169 89
= 8123 2615
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
imp 2614 8175
imp 8176 89
imp 8177 89
imp 8170 8178
imp 8179 89
imp 8180 89
imp 8163 8181
imp 8182 89
imp 8183 89
imp 1724 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
imp 8156 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 1663 8195
imp 1720 8196
all 8197
all 8198
imp 8199 89
imp 8122 8200
imp 8201 89
imp 8202 89
imp 1662 8203
imp 8204 89
imp 8086 8205
imp 2782 8206
all 8207
all 8208
all 8209
all 8210
imp 8211 2973
imp 8059 8212
all 8213
all 8214
all 8215
all 8216
all 8217
all 8218
spec 2982 127 3976
spec 8219 112 8220
spec 8048 5 8221
spec 7792 1 8222
spec 7552 168 8223
spec 7313 1264 8224
spec 7196 0 8225
spec 7058 364 8226
mp 6323 8227 3976
mp 6925 8228 3976
mp 6380 8229 3976
mp 6866 8230 3976
mp 6913 3976 8231
mp 6380 8232 3976
intro 8233
mp 6915 6916 8234
intro 8235
mp 6308 6904 8236
intro 8237
mp 6902 6903 8238
intro 8239
intro 8240
= 0 1264
= 216 1725
imp 8243 89
all 8244
imp 8245 89
spec 6006 1264 6007
spec 220 512 3976
mp 8246 8247 8248
= 1 1725
refl 1264
law 8251
subst 8250 1264 0 3976 8252
mp 8242 8249 8253
intro 8254
dne 8255
intro 8256
mp 6765 3976 8257
= 6717 4946
imp 8259 89
all 8260
imp 8261 89
+ 4951 739
= 364 8263
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
imp 8262 8268
imp 8269 89
imp 8270 89
imp 4944 8271
imp 8272 89
imp 8273 89
imp 4929 8274
imp 8275 89
imp 8276 89
imp 6988 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
= 690 1
imp 6984 8283
spec 1386 519 3976
spec 8284 1 8285
mp 6766 8286 3976
subst 8282 519 1 8287 3976
intro 8288
intro 8289
gen 8290
mp 6797 3976 8291
gen 6016
mp 6860 8292 8293
intro 8294
mp 6863 8258 8295
intro 8296
mp 6866 8241 8297
intro 8298
= 665 222
imp 8300 89
all 8301
imp 8302 89
s 2352
* 8304 5
s 8305
= 1726 8306
imp 8307 89
all 8308
imp 8309 89
* 1 8306
+ 8311 519
= 17 8312
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
imp 8310 8317
imp 8318 89
+ 2352 51
s 8320
* 8321 5
s 8322
= 1680 8323
imp 8324 89
all 8325
imp 8326 89
* 1 8323
+ 8328 51
= 17 8329
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
imp 8327 8334
imp 8335 89
+ 2352 848
s 8337
* 8338 5
s 8339
= 1265 8340
imp 8341 89
all 8342
imp 8343 89
* 1 8340
+ 8345 512
= 17 8346
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
imp 8344 8351
imp 8352 89
imp 8353 89
imp 8336 8354
imp 8355 89
imp 8356 89
imp 8319 8357
imp 8358 89
imp 8359 89
imp 8303 8360
imp 8361 89
spec 6760 17 3976
spec 92 168 3976
mp 8303 3976 8364
* 8304 127
s 8366
= 1726 8367
imp 8368 89
all 8369
imp 8370 89
* 1 8367
+ 8372 519
= 364 8373
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
imp 8371 8378
imp 8379 89
* 8321 127
s 8381
= 1680 8382
imp 8383 89
all 8384
imp 8385 89
* 1 8382
+ 8387 51
= 364 8388
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
imp 8386 8393
imp 8394 89
* 8338 127
s 8396
= 1265 8397
imp 8398 89
all 8399
imp 8400 89
* 1 8397
+ 8402 512
= 364 8403
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
imp 8401 8408
imp 8409 89
imp 8410 89
imp 8395 8411
imp 8412 89
imp 8413 89
imp 8380 8414
imp 8415 89
= 562 561
imp 8417 89
all 8418
imp 8419 89
= 3749 2789
imp 8421 89
all 8422
imp 8423 89
+ 2794 690
= 512 8425
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
imp 8424 8430
imp 8431 89
= 1680 2804
imp 8433 89
all 8434
imp 8435 89
+ 2809 51
= 512 8437
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
imp 8436 8442
imp 8443 89
imp 8444 2833
imp 8445 89
imp 8446 89
imp 8432 8447
imp 8448 89
* 880 17
s 8450
= 3749 8451
imp 8452 89
all 8453
imp 8454 89
* 1 8451
+ 8456 690
= 112 8457
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
imp 8455 8462
imp 8463 89
* 897 17
s 8465
= 1680 8466
imp 8467 89
all 8468
imp 8469 89
* 1 8466
+ 8471 51
= 112 8472
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
imp 8470 8477
imp 8478 89
* 914 17
s 8480
= 7 8481
imp 8482 89
all 8483
imp 8484 89
* 1 8481
+ 8486 5
= 112 8487
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
imp 8485 8492
imp 8493 89
imp 8494 89
imp 8479 8495
imp 8496 89
imp 8497 89
imp 8464 8498
imp 8499 89
imp 8449 8500
imp 8420 8501
imp 6929 8502
= 1019 563
imp 8504 89
all 8505
imp 8506 89
* 849 364
s 8508
* 8509 512
s 8510
= 6717 8511
imp 8512 89
all 8513
imp 8514 89
* 1 8511
+ 8516 739
= 519 8517
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
imp 8515 8522
imp 8523 89
+ 8508 51
s 8525
* 8526 512
s 8527
= 169 8528
imp 8529 89
all 8530
imp 8531 89
* 1 8528
+ 8533 17
= 519 8534
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
imp 8532 8539
imp 8540 89
+ 8508 848
s 8542
* 8543 512
s 8544
= 7 8545
imp 8546 89
all 8547
imp 8548 89
* 1 8545
+ 8550 5
= 519 8551
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
imp 8549 8556
imp 8557 89
imp 8558 89
imp 8541 8559
imp 8560 89
imp 8561 89
imp 8524 8562
imp 8563 89
* 8509 112
s 8565
= 6717 8566
imp 8567 89
all 8568
imp 8569 89
* 1 8566
+ 8571 739
= 127 8572
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
imp 8570 8577
imp 8578 89
* 8526 112
s 8580
= 169 8581
imp 8582 89
all 8583
imp 8584 89
* 1 8581
+ 8586 17
= 127 8587
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
imp 8585 8592
imp 8593 89
* 8543 112
s 8595
= 7 8596
imp 8597 89
all 8598
imp 8599 89
* 1 8596
+ 8601 5
= 127 8602
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
imp 8600 8607
imp 8608 89
imp 8609 89
imp 8594 8610
imp 8611 89
imp 8612 89
imp 8579 8613
imp 8614 89
imp 8564 8615
imp 8507 8616
imp 7062 8617
all 8618
= 1265 1264
imp 8620 89
all 8621
imp 8622 89
* 1021 519
s 8624
= 665 8625
imp 8626 89
all 8627
imp 8628 89
* 1 8625
+ 8630 112
= 690 8631
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
imp 8629 8636
imp 8637 89
* 1038 519
s 8639
= 169 8640
imp 8641 89
all 8642
imp 8643 89
* 1 8640
+ 8645 17
= 690 8646
imp 8647 89
all 8648
imp 8649 89
imp 8650 89
imp 8644 8651
imp 8652 89
* 1055 519
s 8654
= 7 8655
imp 8656 89
all 8657
imp 8658 89
* 1 8655
+ 8660 5
= 690 8661
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
imp 8659 8666
imp 8667 89
imp 8668 89
imp 8653 8669
imp 8670 89
imp 8671 89
imp 8638 8672
imp 8673 89
* 1021 127
s 8675
= 665 8676
imp 8677 89
all 8678
imp 8679 89
* 1 8676
+ 8681 112
= 364 8682
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
imp 8680 8687
imp 8688 89
* 1038 127
s 8690
= 169 8691
imp 8692 89
all 8693
imp 8694 89
* 1 8691
+ 8696 17
= 364 8697
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
imp 8695 8702
imp 8703 89
* 1055 127
s 8705
= 7 8706
imp 8707 89
all 8708
imp 8709 89
* 1 8706
+ 8711 5
= 364 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 8710 8717
imp 8718 89
imp 8719 89
imp 8704 8720
imp 8721 89
imp 8722 89
imp 8689 8723
imp 8724 89
imp 8674 8725
imp 8623 8726
imp 7200 8727
all 8728
all 8729
* 849 6472
= 169 8731
imp 8732 89
all 8733
imp 8734 89
imp 8735 7314
all 8736
all 8737
imp 935 2838
imp 6920 8739
imp 8738 8740
all 8741
all 8742
all 8743
imp 1107 748
imp 854 8745
all 8746
all 8747
imp 1179 986
imp 878 8749
imp 8748 8750
all 8751
all 8752
all 8753
all 8754
= 798 741
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
imp 738 8760
imp 8761 89
imp 7807 8762
imp 854 8763
all 8764
all 8765
imp 3038 4682
imp 878 8767
imp 8766 8768
all 8769
all 8770
all 8771
all 8772
all 8773
* 168 1733
s 8775
= 7 8776
imp 8777 89
all 8778
imp 8779 89
* 1 8776
+ 8781 5
= 2050 8782
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
imp 8780 8787
imp 8788 89
imp 8789 748
imp 854 8790
all 8791
all 8792
imp 2476 986
imp 878 8794
imp 8793 8795
all 8796
all 8797
all 8798
all 8799
all 8800
all 8801
= 2528 863
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
imp 860 8807
imp 8808 89
imp 8809 748
imp 854 8810
all 8811
all 8812
= 1733 888
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
imp 886 8818
imp 8819 89
= 1733 905
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
imp 903 8825
imp 8826 89
= 1733 922
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
imp 920 8832
imp 8833 89
imp 8834 89
imp 8827 8835
imp 8836 89
imp 8837 89
imp 8820 8838
imp 8839 89
imp 8840 986
imp 878 8841
imp 8813 8842
all 8843
all 8844
all 8845
all 8846
all 8847
all 8848
all 8849
spec 997 127 3976
spec 8850 112 8851
spec 8802 5 8852
spec 8774 1 8853
spec 8755 168 8854
spec 8744 17 8855
spec 8730 512 8856
spec 8619 51 8857
spec 8503 364 8858
mp 6323 8859 3976
mp 8303 8860 8364
mp 8416 8861 3976
mp 8359 8365 8862
intro 8863
mp 8362 8363 8864
intro 8865
mp 6762 8299 8866
intro 8867
mp 6380 3976 3976
intro 8869
intro 8870
mp 6382 3976 8871
intro 8872
dne 8873
mp 6380 8868 8874
intro 8875
mp 6323 3976 3976
intro 8877
intro 8878
mp 6382 3976 8879
intro 8880
dne 8881
mp 6323 8876 8882
intro 8883
mp 6383 8884 3976
mp 6747 3976 8885
intro 8886
gen 8887
mp 6385 3976 8888
intro 8889
dne 8890
mp 6701 3976 8891
intro 8892
gen 8893
mp 6388 6659 8894
intro 8895
dne 8896
intro 8897
mp 3395 3976 3976
intro 8899
intro 8900
mp 3397 3976 8901
intro 8902
dne 8903
mp 3395 8898 8904
intro 8905
mp 3221 3976 3976
intro 8907
intro 8908
mp 3397 3976 8909
intro 8910
dne 8911
mp 3221 8906 8912
intro 8913
mp 3398 8914 3976
mp 6314 3976 8915
intro 8916
gen 8917
mp 3400 3976 8918
intro 8919
dne 8920
mp 6270 3976 8921
intro 8922
gen 8923
mp 3403 3976 8924
intro 8925
dne 8926
mp 6240 3976 8927
intro 8928
gen 8929
mp 3406 3976 8930
intro 8931
dne 8932
intro 8933
gen 8934
gen 8935
mp 3608 3976 8936
= 3455 3238
imp 8938 89
all 8939
imp 8940 89
+ 3243 1725
= 112 8942
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
imp 8941 8947
imp 8948 89
imp 8949 3533
imp 8950 89
imp 8951 89
imp 6284 8952
imp 8953 89
imp 8954 89
imp 3221 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
= 6272 3238
imp 8967 89
all 8968
imp 8969 89
+ 3243 2962
= 112 8971
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
imp 8970 8976
imp 8977 89
imp 8978 6253
imp 8979 89
imp 8980 89
imp 6671 8981
imp 8982 89
imp 8983 89
imp 3221 8984
imp 8985 89
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
all 8993
imp 8994 89
= 6474 3238
imp 8996 89
all 8997
imp 8998 89
+ 3243 6472
= 112 9000
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
imp 8999 9005
imp 9006 89
imp 9007 6297
imp 9008 89
imp 9009 89
imp 6716 9010
imp 9011 89
imp 9012 89
imp 3221 9013
imp 9014 89
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
= 6826 3223
imp 9025 89
all 9026
imp 9027 89
+ 3228 798
= 112 9029
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
imp 9028 9034
imp 9035 89
imp 3830 6297
imp 9037 89
imp 9038 89
imp 9036 9039
imp 9040 89
imp 9041 89
imp 3221 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
all 9051
= 6805 3223
imp 9053 89
all 9054
imp 9055 89
+ 3228 6803
= 112 9057
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
imp 9056 9062
imp 9063 89
= 6704 3238
imp 9065 89
all 9066
imp 9067 89
+ 3243 6702
= 112 9069
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
imp 9068 9074
imp 9075 89
imp 9076 6684
imp 9077 89
imp 9078 89
imp 9064 9079
imp 9080 89
imp 9081 89
imp 3221 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
all 9091
imp 9092 89
= 7004 3223
imp 9094 89
all 9095
imp 9096 89
+ 3228 7002
= 112 9098
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
imp 9097 9103
imp 9104 89
= 6805 3238
imp 9106 89
all 9107
imp 9108 89
+ 3243 6803
= 112 9110
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
imp 9109 9115
imp 9116 89
imp 9117 6730
imp 9118 89
imp 9119 89
imp 9105 9120
imp 9121 89
imp 9122 89
imp 3221 9123
imp 9124 89
imp 9125 89
all 9126
imp 9127 89
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
= 7141 3223
imp 9135 89
all 9136
imp 9137 89
+ 3228 7139
= 112 9139
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
imp 9138 9144
imp 9145 89
= 7004 3238
imp 9147 89
all 9148
imp 9149 89
+ 3243 7002
= 112 9151
imp 9152 89
all 9153
imp 9154 89
imp 9155 89
imp 9150 9156
imp 9157 89
= 6826 3253
imp 9159 89
all 9160
imp 9161 89
+ 3258 798
= 112 9163
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
imp 9162 9168
imp 9169 89
imp 9170 89
imp 9158 9171
imp 9172 89
imp 9173 89
imp 9146 9174
imp 9175 89
imp 9176 89
imp 3221 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
+ 6541 17
s 9189
* 9190 112
s 9191
= 7 9192
imp 9193 89
all 9194
imp 9195 89
* 1 9192
+ 9197 5
= 127 9198
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
imp 9196 9203
imp 9204 89
imp 528 9205
imp 6319 9206
all 9207
all 9208
imp 9209 89
imp 6548 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
all 9216
imp 8735 6616
all 9218
all 9219
+ 8731 17
s 9221
* 9222 112
s 9223
= 7 9224
imp 9225 89
all 9226
imp 9227 89
* 1 9224
+ 9229 5
= 127 9230
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
imp 9228 9235
imp 9236 89
imp 699 9237
imp 511 9238
all 9239
all 9240
imp 9241 89
imp 9220 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
all 9248
imp 9249 89
* 849 193
imp 1107 264
imp 683 9252
all 9253
all 9254
imp 748 828
imp 511 9256
all 9257
all 9258
imp 9259 89
imp 9255 9260
imp 9261 89
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
all 9268
imp 7807 264
imp 683 9270
all 9271
all 9272
= 798 692
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
imp 689 9278
imp 9279 89
imp 9280 828
imp 511 9281
all 9282
all 9283
imp 9284 89
imp 9273 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
all 9291
imp 9292 89
all 9293
all 9294
imp 8789 264
imp 683 9296
all 9297
all 9298
imp 9299 833
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
all 9307
all 9308
all 9309
= 2528 800
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
imp 797 9315
imp 9316 89
imp 9317 264
imp 683 9318
all 9319
all 9320
imp 9321 833
imp 9322 89
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
all 9329
all 9330
all 9331
all 9332
spec 846 364 3976
spec 9333 127 9334
spec 9310 17 9335
spec 9295 5 9336
spec 9269 6324 9337
spec 9250 9251 9338
s 2050
s 9340
+ 9341 1
= 9342 3223
imp 9343 89
all 9344
imp 9345 89
+ 3228 9340
= 112 9347
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
imp 9346 9352
imp 9353 89
= 7141 3238
imp 9355 89
all 9356
imp 9357 89
+ 3243 7139
= 112 9359
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
imp 9358 9364
imp 9365 89
+ 6803 1
= 9367 3253
imp 9368 89
all 9369
imp 9370 89
+ 3258 861
= 112 9372
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
imp 9371 9377
imp 9378 89
imp 9379 89
imp 9366 9380
imp 9381 89
imp 9382 89
imp 9354 9383
imp 9384 89
imp 9385 89
imp 3221 9386
imp 9387 89
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
s 2528
s 9398
+ 9399 1
= 9400 3223
imp 9401 89
all 9402
imp 9403 89
+ 3228 9398
= 112 9405
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
imp 9404 9410
imp 9411 89
= 9342 3238
imp 9413 89
all 9414
imp 9415 89
+ 3243 9340
= 112 9417
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
imp 9416 9422
imp 9423 89
+ 7002 1
= 9425 3253
imp 9426 89
all 9427
imp 9428 89
+ 3258 1098
= 112 9430
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
imp 9429 9435
imp 9436 89
imp 9437 89
imp 9424 9438
imp 9439 89
imp 9440 89
imp 9412 9441
imp 9442 89
imp 9443 89
imp 3221 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
+ 6702 1725
= 562 9456
imp 9457 89
all 9458
imp 9459 89
imp 9460 3565
all 9461
all 9462
all 9463
all 9464
= 7004 1023
imp 9466 89
all 9467
imp 9468 89
+ 1028 7002
= 17 9470
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
imp 9469 9475
imp 9476 89
= 9367 1040
imp 9478 89
all 9479
imp 9480 89
+ 1045 861
= 17 9482
imp 9483 89
all 9484
imp 9485 89
imp 9486 89
imp 9481 9487
imp 9488 89
= 6826 1057
imp 9490 89
all 9491
imp 9492 89
+ 1062 798
= 17 9494
imp 9495 89
all 9496
imp 9497 89
imp 9498 89
imp 9493 9499
imp 9500 89
imp 9501 89
imp 9489 9502
imp 9503 89
imp 9504 89
imp 9477 9505
imp 9506 89
+ 1264 112
* 849 9508
s 9509
* 9510 5
s 9511
= 9425 9512
imp 9513 89
all 9514
imp 9515 89
* 1 9512
+ 9517 1098
= 17 9518
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
imp 9516 9523
imp 9524 89
+ 9509 51
s 9526
* 9527 5
s 9528
= 6826 9529
imp 9530 89
all 9531
imp 9532 89
* 1 9529
+ 9534 798
= 17 9535
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
imp 9533 9540
imp 9541 89
+ 9509 848
s 9543
* 9544 5
s 9545
= 6717 9546
imp 9547 89
all 9548
imp 9549 89
* 1 9546
+ 9551 739
= 17 9552
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
imp 9550 9557
imp 9558 89
imp 9559 89
imp 9542 9560
imp 9561 89
imp 9562 89
imp 9525 9563
imp 9564 89
* 849 9456
= 169 9566
imp 9567 89
all 9568
imp 9569 89
imp 2396 264
imp 9570 9571
all 9572
all 9573
+ 2962 563
* 849 9575
s 9576
* 9577 5
s 9578
= 9342 9579
imp 9580 89
all 9581
imp 9582 89
* 1 9579
+ 9584 9340
= 17 9585
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
imp 9583 9590
imp 9591 89
+ 9576 51
s 9593
* 9594 5
s 9595
= 7141 9596
imp 9597 89
all 9598
imp 9599 89
* 1 9596
+ 9601 7139
= 17 9602
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
imp 9600 9607
imp 9608 89
+ 9576 848
s 9610
* 9611 5
s 9612
= 9367 9613
imp 9614 89
all 9615
imp 9616 89
* 1 9613
+ 9618 861
= 17 9619
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
imp 9617 9624
imp 9625 89
imp 9626 89
imp 9609 9627
imp 9628 89
imp 9629 89
imp 9592 9630
imp 9631 89
imp 9632 89
imp 9574 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
all 9639
+ 6803 2962
* 849 9641
= 169 9642
imp 9643 89
all 9644
imp 9645 89
imp 9646 6320
all 9647
all 9648
+ 6472 1264
* 849 9650
s 9651
* 9652 5
s 9653
= 9400 9654
imp 9655 89
all 9656
imp 9657 89
* 1 9654
+ 9659 9398
= 17 9660
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
imp 9658 9665
imp 9666 89
+ 9651 51
s 9668
* 9669 5
s 9670
= 9342 9671
imp 9672 89
all 9673
imp 9674 89
* 1 9671
+ 9676 9340
= 17 9677
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
imp 9675 9682
imp 9683 89
+ 9651 848
s 9685
* 9686 5
s 9687
= 665 9688
imp 9689 89
all 9690
imp 9691 89
* 1 9688
+ 9693 112
= 17 9694
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
imp 9692 9699
imp 9700 89
imp 9701 89
imp 9684 9702
imp 9703 89
imp 9704 89
imp 9667 9705
imp 9706 89
imp 9707 89
imp 9649 9708
imp 9709 89
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
all 9714
imp 9715 89
+ 7002 6472
* 849 9717
= 169 9718
imp 9719 89
all 9720
imp 9721 89
imp 9722 700
all 9723
all 9724
s 2535
s 9726
+ 9727 1
s 9566
* 9729 5
s 9730
= 9728 9731
imp 9732 89
all 9733
imp 9734 89
* 1 9731
+ 9736 9726
= 17 9737
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
imp 9735 9742
imp 9743 89
+ 9566 51
s 9745
* 9746 5
s 9747
= 562 9748
imp 9749 89
all 9750
imp 9751 89
* 1 9748
+ 9753 127
= 17 9754
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
imp 9752 9759
imp 9760 89
+ 9566 848
s 9762
* 9763 5
s 9764
= 665 9765
imp 9766 89
all 9767
imp 9768 89
* 1 9765
+ 9770 112
= 17 9771
imp 9772 89
all 9773
imp 9774 89
imp 9775 89
imp 9769 9776
imp 9777 89
imp 9778 89
imp 9761 9779
imp 9780 89
imp 9781 89
imp 9744 9782
imp 9783 89
imp 9784 89
imp 9725 9785
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
all 9793
+ 7139 6702
* 849 9795
= 169 9796
imp 9797 89
all 9798
imp 9799 89
imp 9800 6468
all 9801
all 9802
s 9642
* 9804 5
s 9805
= 1019 9806
imp 9807 89
all 9808
imp 9809 89
* 1 9806
+ 9811 364
= 17 9812
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
imp 9810 9817
imp 9818 89
+ 9642 51
s 9820
* 9821 5
s 9822
= 562 9823
imp 9824 89
all 9825
imp 9826 89
* 1 9823
+ 9828 127
= 17 9829
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
imp 9827 9834
imp 9835 89
+ 9642 848
s 9837
* 9838 5
s 9839
= 665 9840
imp 9841 89
all 9842
imp 9843 89
* 1 9840
+ 9845 112
= 17 9846
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
imp 9844 9851
imp 9852 89
imp 9853 89
imp 9836 9854
imp 9855 89
imp 9856 89
imp 9819 9857
imp 9858 89
imp 9859 89
imp 9803 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
all 9868
all 9869
+ 563 168
= 861 800
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
imp 797 9876
imp 9877 89
imp 9878 264
imp 1015 9879
all 9880
all 9881
imp 9882 1077
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
all 9890
all 9891
all 9892
all 9893
spec 1090 5 3976
spec 9894 1 9895
spec 1088 9871 9896
spec 9870 6803 9897
spec 9794 6702 9898
spec 9716 690 9899
= 9728 3223
imp 9901 89
all 9902
imp 9903 89
+ 3228 9726
= 112 9905
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
imp 9904 9910
imp 9911 89
= 9400 3238
imp 9913 89
all 9914
imp 9915 89
+ 3243 9398
= 112 9917
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
imp 9916 9922
imp 9923 89
+ 7139 1
= 9925 3253
imp 9926 89
all 9927
imp 9928 89
+ 3258 1733
= 112 9930
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
imp 9929 9935
imp 9936 89
imp 9937 89
imp 9924 9938
imp 9939 89
imp 9940 89
imp 9912 9941
imp 9942 89
imp 9943 89
imp 3221 9944
imp 9945 89
imp 9946 89
all 9947
imp 9948 89
imp 9949 89
all 9950
imp 9951 89
imp 9952 89
all 9953
imp 9954 89
s 7426
s 9956
+ 9957 1
= 9958 3223
imp 9959 89
all 9960
imp 9961 89
+ 3228 9956
= 112 9963
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
imp 9962 9968
imp 9969 89
= 9728 3238
imp 9971 89
all 9972
imp 9973 89
+ 3243 9726
= 112 9975
imp 9976 89
all 9977
imp 9978 89
imp 9979 89
imp 9974 9980
imp 9981 89
+ 9340 1
= 9983 3253
imp 9984 89
all 9985
imp 9986 89
+ 3258 2050
= 112 9988
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
imp 9987 9993
imp 9994 89
imp 9995 89
imp 9982 9996
imp 9997 89
imp 9998 89
imp 9970 9999
imp 10000 89
imp 10001 89
imp 3221 10002
imp 10003 89
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
imp 10010 89
all 10011
imp 10012 89
= 7 9650
imp 10014 89
all 10015
imp 10016 89
= 9983 3238
imp 10018 89
all 10019
imp 10020 89
+ 3243 2050
= 112 10022
imp 10023 89
all 10024
imp 10025 89
imp 10026 89
imp 10021 10027
imp 10028 89
imp 10029 9938
imp 10030 89
imp 10031 89
imp 9412 10032
imp 10033 89
imp 10034 89
imp 10017 10035
imp 10036 89
imp 10037 89
all 10038
imp 10039 89
+ 9398 1
= 10041 3223
imp 10042 89
all 10043
imp 10044 89
+ 3228 2528
= 112 10046
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
imp 10045 10051
imp 10052 89
= 9925 3238
imp 10054 89
all 10055
imp 10056 89
+ 3243 1733
= 112 10058
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
imp 10057 10063
imp 10064 89
imp 10065 9438
imp 10066 89
imp 10067 89
imp 10053 10068
imp 10069 89
imp 10070 89
imp 10017 10071
imp 10072 89
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
imp 10040 10077
imp 10078 89
= 7 9456
imp 10080 89
all 10081
imp 10082 89
= 9728 4474
imp 10084 89
all 10085
imp 10086 89
+ 4479 9726
= 127 10088
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
imp 10087 10093
imp 10094 89
= 10041 4489
imp 10096 89
all 10097
imp 10098 89
+ 4494 2528
= 127 10100
imp 10101 89
all 10102
imp 10103 89
imp 10104 89
imp 10099 10105
imp 10106 89
= 169 4504
imp 10108 89
all 10109
imp 10110 89
+ 4509 17
= 127 10112
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
imp 10111 10117
imp 10118 89
imp 10119 89
imp 10107 10120
imp 10121 89
imp 10122 89
imp 10095 10123
imp 10124 89
imp 10125 89
imp 10083 10126
imp 10127 89
imp 10128 89
all 10129
imp 10130 89
+ 9726 1
= 10132 4474
imp 10133 89
all 10134
imp 10135 89
+ 4479 2535
= 127 10137
imp 10138 89
all 10139
imp 10140 89
imp 10141 89
imp 10136 10142
imp 10143 89
= 169 4489
imp 10145 89
all 10146
imp 10147 89
+ 4494 17
= 127 10149
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
imp 10148 10154
imp 10155 89
= 9925 4504
imp 10157 89
all 10158
imp 10159 89
+ 4509 1733
= 127 10161
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
imp 10160 10166
imp 10167 89
imp 10168 89
imp 10156 10169
imp 10170 89
imp 10171 89
imp 10144 10172
imp 10173 89
imp 10174 89
imp 10083 10175
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
imp 10131 10181
imp 10182 89
imp 10183 89
all 10184
imp 10185 89
= 7139 0
= 798 7003
imp 10187 10188
= 9340 193
imp 4502 10169
imp 10191 89
imp 10192 89
imp 4487 10193
imp 10194 89
imp 10195 89
imp 10083 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
imp 10187 10201
imp 10190 10202
all 10203
= 9398 6
= 7 9717
imp 10206 89
all 10207
imp 10208 89
s 7665
s 10210
+ 10211 1
= 10212 4536
imp 10213 89
all 10214
imp 10215 89
+ 4541 10210
= 512 10217
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
imp 10216 10222
imp 10223 89
imp 10224 4583
imp 10225 89
imp 10226 89
imp 10209 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
= 10041 4566
imp 10233 89
all 10234
imp 10235 89
+ 4571 2528
= 512 10237
imp 10238 89
all 10239
imp 10240 89
imp 10241 89
imp 10236 10242
imp 10243 89
imp 10244 89
imp 4615 10245
imp 10246 89
imp 10247 89
imp 4603 10248
imp 10249 89
imp 10250 89
imp 10209 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
imp 10232 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
imp 10190 10262
imp 10205 10263
all 10264
all 10265
imp 10266 89
imp 10204 10267
imp 10268 89
imp 10269 89
imp 10189 10270
imp 10271 89
= 127 9905
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
imp 9904 10277
imp 10278 89
= 127 9917
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
imp 9916 10284
imp 10285 89
= 127 9930
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
imp 9929 10291
imp 10292 89
imp 10293 89
imp 10286 10294
imp 10295 89
imp 10296 89
imp 10279 10297
imp 10298 89
imp 10299 89
imp 4806 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
spec 10011 5 3976
spec 10306 1 3976
s 9717
= 562 10311
imp 10312 89
all 10313
imp 10314 89
imp 10315 3565
all 10316
all 10317
all 10318
all 10319
imp 10320 9633
imp 10321 89
+ 1725 561
spec 9447 10323 3976
= 562 9717
imp 10325 89
all 10326
imp 10327 89
imp 10328 2753
all 10329
all 10330
all 10331
all 10332
imp 9646 2357
all 10334
all 10335
= 562 9795
imp 10337 89
all 10338
imp 10339 89
imp 10340 2361
all 10341
all 10342
all 10343
all 10344
* 9652 17
s 10346
= 9400 10347
imp 10348 89
all 10349
imp 10350 89
* 1 10347
+ 10352 9398
= 112 10353
imp 10354 89
all 10355
imp 10356 89
imp 10357 89
imp 10351 10358
imp 10359 89
* 9669 17
s 10361
= 9342 10362
imp 10363 89
all 10364
imp 10365 89
* 1 10362
+ 10367 9340
= 112 10368
imp 10369 89
all 10370
imp 10371 89
imp 10372 89
imp 10366 10373
imp 10374 89
* 9686 17
s 10376
= 7 10377
imp 10378 89
all 10379
imp 10380 89
* 1 10377
+ 10382 5
= 112 10383
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
imp 10381 10388
imp 10389 89
imp 10390 89
imp 10375 10391
imp 10392 89
imp 10393 89
imp 10360 10394
imp 10395 89
= 9340 0
= 1 7140
imp 10397 10398
= 9398 193
= 7 9641
imp 10401 89
all 10402
imp 10403 89
imp 10404 4966
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
imp 10397 10409
imp 10400 10410
all 10411
= 9726 6
= 7 9795
imp 10414 89
all 10415
imp 10416 89
s 7920
s 10418
+ 10419 1
= 10420 4977
imp 10421 89
all 10422
imp 10423 89
+ 4982 10418
= 519 10425
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
imp 10424 10430
imp 10431 89
imp 10432 5024
imp 10433 89
imp 10434 89
imp 10417 10435
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
imp 10417 5075
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
imp 10440 10446
imp 10447 89
imp 10448 89
all 10449
imp 10450 89
imp 10400 10451
imp 10413 10452
all 10453
all 10454
imp 10455 89
imp 10412 10456
imp 10457 89
imp 10458 89
imp 10399 10459
imp 10460 89
s 9795
= 562 10462
imp 10463 89
all 10464
imp 10465 89
imp 10466 2367
all 10467
all 10468
all 10469
all 10470
imp 10461 10471
imp 10396 10472
imp 10345 10473
imp 10336 10474
imp 699 2396
imp 9722 10476
all 10477
all 10478
+ 9340 6803
= 562 10480
imp 10481 89
all 10482
imp 10483 89
imp 10484 2657
all 10485
all 10486
all 10487
all 10488
* 9729 112
s 10490
= 9728 10491
imp 10492 89
all 10493
imp 10494 89
* 1 10491
+ 10496 9726
= 127 10497
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
imp 10495 10502
imp 10503 89
* 9746 112
s 10505
= 169 10506
imp 10507 89
all 10508
imp 10509 89
* 1 10506
+ 10511 17
= 127 10512
imp 10513 89
all 10514
imp 10515 89
imp 10516 89
imp 10510 10517
imp 10518 89
* 9763 112
s 10520
= 7 10521
imp 10522 89
all 10523
imp 10524 89
* 1 10521
+ 10526 5
= 127 10527
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
imp 10525 10532
imp 10533 89
imp 10534 89
imp 10519 10535
imp 10536 89
imp 10537 89
imp 10504 10538
imp 10539 89
= 9398 0
imp 10541 1661
= 9726 193
imp 10209 5204
imp 10544 89
imp 10545 89
all 10546
imp 10547 89
imp 1660 10548
imp 10543 10549
all 10550
= 9956 6
= 7 10480
imp 10553 89
all 10554
imp 10555 89
s 8123
s 10557
+ 10558 1
= 10559 1460
imp 10560 89
all 10561
imp 10562 89
+ 1465 10557
= 690 10564
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
imp 10563 10569
imp 10570 89
imp 10571 1507
imp 10572 89
imp 10573 89
imp 10556 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
imp 10556 5263
imp 10580 89
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
imp 10579 10585
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
imp 1663 10590
imp 10552 10591
all 10592
all 10593
imp 10594 89
imp 10551 10595
imp 10596 89
imp 10597 89
imp 10542 10598
imp 10599 89
s 10480
= 562 10601
imp 10602 89
all 10603
imp 10604 89
imp 10605 2753
all 10606
all 10607
all 10608
all 10609
imp 10600 10610
imp 10540 10611
imp 10489 10612
imp 10479 10613
all 10614
imp 9800 749
all 10616
all 10617
+ 9398 7002
= 562 10619
imp 10620 89
all 10621
imp 10622 89
imp 10623 3211
all 10624
all 10625
all 10626
all 10627
* 9804 127
s 10629
= 665 10630
imp 10631 89
all 10632
imp 10633 89
* 1 10630
+ 10635 112
= 364 10636
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
imp 10634 10641
imp 10642 89
* 9821 127
s 10644
= 169 10645
imp 10646 89
all 10647
imp 10648 89
* 1 10645
+ 10650 17
= 364 10651
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
imp 10649 10656
imp 10657 89
* 9838 127
s 10659
= 7 10660
imp 10661 89
all 10662
imp 10663 89
* 1 10660
+ 10665 5
= 364 10666
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
imp 10664 10671
imp 10672 89
imp 10673 89
imp 10658 10674
imp 10675 89
imp 10676 89
imp 10643 10677
imp 10678 89
imp 10417 5392
imp 10680 89
imp 10681 89
all 10682
imp 10683 89
imp 1660 10684
imp 1663 10685
all 10686
= 7 10619
imp 10688 89
all 10689
imp 10690 89
imp 10691 5415
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 10691 5451
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
imp 10696 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
imp 1663 10707
imp 1720 10708
all 10709
all 10710
imp 10711 89
imp 10687 10712
imp 10713 89
imp 10714 89
imp 1662 10715
imp 10716 89
s 10619
= 562 10718
imp 10719 89
all 10720
imp 10721 89
imp 10722 2361
all 10723
all 10724
all 10725
all 10726
imp 10717 10727
imp 10679 10728
imp 10628 10729
imp 10618 10730
all 10731
all 10732
imp 870 5504
imp 2774 10734
all 10735
all 10736
imp 7547 5806
imp 10737 10738
all 10739
all 10740
all 10741
all 10742
imp 1107 699
imp 2774 10744
all 10745
all 10746
imp 7786 2973
imp 10747 10748
all 10749
all 10750
all 10751
all 10752
all 10753
= 1733 800
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
imp 797 10759
imp 10760 89
imp 10761 699
imp 2774 10762
all 10763
all 10764
= 2528 2433
imp 10766 89
all 10767
imp 10768 89
imp 10769 89
imp 2431 10770
imp 10771 89
= 2528 2448
imp 10773 89
all 10774
imp 10775 89
imp 10776 89
imp 2446 10777
imp 10778 89
= 2528 2463
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
imp 2461 10784
imp 10785 89
imp 10786 89
imp 10779 10787
imp 10788 89
imp 10789 89
imp 10772 10790
imp 10791 89
= 7426 2481
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
imp 2480 10797
imp 10798 89
= 7426 2493
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
imp 2492 10804
imp 10805 89
= 7426 2505
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 2504 10811
imp 10812 89
imp 10813 89
imp 10806 10814
imp 10815 89
imp 10816 89
imp 10799 10817
imp 10818 89
imp 10819 89
imp 1667 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
imp 1660 10825
imp 1663 10826
all 10827
= 7920 2537
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
imp 2534 10833
imp 10834 89
= 7920 2552
imp 10836 89
all 10837
imp 10838 89
imp 10839 89
imp 2550 10840
imp 10841 89
= 7920 2567
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
imp 2565 10847
imp 10848 89
imp 10849 89
imp 10842 10850
imp 10851 89
imp 10852 89
imp 10835 10853
imp 10854 89
imp 10855 89
imp 1724 10856
imp 10857 89
imp 10858 89
all 10859
imp 10860 89
= 7920 2591
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
imp 2590 10866
imp 10867 89
= 7920 2603
imp 10869 89
all 10870
imp 10871 89
imp 10872 89
imp 2602 10873
imp 10874 89
= 7920 2615
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
imp 2614 10880
imp 10881 89
imp 10882 89
imp 10875 10883
imp 10884 89
imp 10885 89
imp 10868 10886
imp 10887 89
imp 10888 89
imp 1724 10889
imp 10890 89
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
imp 10861 10895
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
imp 1663 10900
imp 1720 10901
all 10902
all 10903
imp 10904 89
imp 10828 10905
imp 10906 89
imp 10907 89
imp 1662 10908
imp 10909 89
imp 10792 10910
imp 2782 10911
all 10912
all 10913
all 10914
all 10915
imp 10916 2973
imp 10765 10917
all 10918
all 10919
all 10920
all 10921
all 10922
all 10923
spec 2982 112 3976
spec 10924 17 10925
spec 10754 5 10926
spec 10743 1 10927
spec 2978 10323 10928
spec 10733 7139 10929
spec 10615 7002 10930
spec 10475 798 10931
mp 9574 10932 3976
mp 10333 10933 3976
mp 9632 10934 3976
mp 10272 10935 3976
mp 10320 3976 10936
mp 9632 10937 3976
intro 10938
mp 10322 10324 10939
intro 10940
mp 9449 10310 10941
intro 10942
mp 10308 10309 10943
intro 10944
intro 10945
= 0 7139
= 216 9340
imp 10948 89
all 10949
imp 10950 89
spec 6006 7139 6007
spec 220 1733 3976
mp 10951 10952 10953
= 1 9340
refl 7139
law 10956
subst 10955 7139 0 3976 10957
mp 10947 10954 10958
intro 10959
dne 10960
intro 10961
mp 10189 3976 10962
intro 10962
gen 10964
mp 10204 3976 10965
= 1019 4977
imp 10967 89
all 10968
imp 10969 89
+ 4982 364
= 519 10971
imp 10972 89
all 10973
imp 10974 89
imp 10975 89
imp 10970 10976
imp 10977 89
= 10132 5007
imp 10979 89
all 10980
imp 10981 89
+ 5012 2535
= 519 10983
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
imp 10982 10988
imp 10989 89
imp 10990 89
imp 5056 10991
imp 10992 89
imp 10993 89
imp 10978 10994
imp 10995 89
imp 10996 89
imp 10417 10997
imp 10998 89
imp 10999 89
all 11000
imp 11001 89
imp 11002 89
imp 10440 11003
imp 11004 89
imp 11005 89
all 11006
imp 11007 89
= 2528 1
imp 10400 11009
spec 1386 2050 3976
spec 11010 1 11011
mp 10190 11012 3976
+ 10210 1
= 11014 4992
imp 11015 89
all 11016
imp 11017 89
+ 4997 7665
= 519 11019
imp 11020 89
all 11021
imp 11022 89
imp 11023 89
imp 11018 11024
imp 11025 89
imp 11026 5021
imp 11027 89
imp 11028 89
imp 10432 11029
imp 11030 89
imp 11031 89
imp 10417 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
= 665 4977
imp 11038 89
all 11039
imp 11040 89
+ 4982 112
= 519 11042
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
imp 11041 11047
imp 11048 89
imp 11049 10994
imp 11050 89
imp 11051 89
imp 10417 11052
imp 11053 89
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
imp 11037 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
= 2535 1
imp 10543 11064
spec 1386 2528 3976
spec 11065 5 11066
mp 10205 11067 3976
subst 11063 2528 5 11068 3976
subst 11008 2050 1 11013 11069
intro 11070
intro 11071
gen 11072
gen 11073
mp 10266 10966 11074
intro 11075
mp 10269 10963 11076
intro 11077
mp 10272 10946 11078
intro 11079
spec 10184 861 3976
mp 10079 11081 3976
intro 11082
mp 10186 11080 11083
intro 11084
= 3749 9575
imp 11086 89
all 11087
imp 11088 89
s 1011
* 11090 5
s 11091
= 9342 11092
imp 11093 89
all 11094
imp 11095 89
* 1 11092
+ 11097 9340
= 17 11098
imp 11099 89
all 11100
imp 11101 89
imp 11102 89
imp 11096 11103
imp 11104 89
+ 1011 51
s 11106
* 11107 5
s 11108
= 9925 11109
imp 11110 89
all 11111
imp 11112 89
* 1 11109
+ 11114 1733
= 17 11115
imp 11116 89
all 11117
imp 11118 89
imp 11119 89
imp 11113 11120
imp 11121 89
+ 1011 848
s 11123
* 11124 5
s 11125
= 9425 11126
imp 11127 89
all 11128
imp 11129 89
* 1 11126
+ 11131 1098
= 17 11132
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
imp 11130 11137
imp 11138 89
imp 11139 89
imp 11122 11140
imp 11141 89
imp 11142 89
imp 11105 11143
imp 11144 89
imp 11145 89
imp 11089 11146
imp 11147 89
spec 10038 519 3976
= 3749 2962
imp 11150 89
all 11151
imp 11152 89
= 6717 6472
imp 11154 89
all 11155
imp 11156 89
= 6717 5
imp 11158 89
all 11159
imp 11160 89
imp 11161 11161
imp 11157 11162
= 6826 17
imp 11164 89
all 11165
imp 11166 89
= 6826 5
imp 11168 89
all 11169
imp 11170 89
imp 108 11171
imp 11167 11172
all 11173
spec 125 1725 3976
spec 11174 1725 11175
spec 11163 10323 11176
spec 92 1725 3976
mp 11153 11177 11178
= 10323 10323
spec 11087 561 3976
refl 10323
law 11182
mp 11180 11181 11183
intro 11184
mp 11089 11179 11185
mp 11089 3976 11186
* 11090 112
s 11188
= 9342 11189
imp 11190 89
all 11191
imp 11192 89
* 1 11189
+ 11194 9340
= 127 11195
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
imp 11193 11200
imp 11201 89
* 11107 112
s 11203
= 9925 11204
imp 11205 89
all 11206
imp 11207 89
* 1 11204
+ 11209 1733
= 127 11210
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
imp 11208 11215
imp 11216 89
* 11124 112
s 11218
= 9425 11219
imp 11220 89
all 11221
imp 11222 89
* 1 11219
+ 11224 1098
= 127 11225
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
imp 11223 11230
imp 11231 89
imp 11232 89
imp 11217 11233
imp 11234 89
imp 11235 89
imp 11202 11236
imp 11237 89
= 6717 9650
imp 11239 89
all 11240
imp 11241 89
* 849 739
s 11243
* 11244 127
s 11245
= 9400 11246
imp 11247 89
all 11248
imp 11249 89
* 1 11246
+ 11251 9398
= 364 11252
imp 11253 89
all 11254
imp 11255 89
imp 11256 89
imp 11250 11257
imp 11258 89
+ 11243 51
s 11260
* 11261 127
s 11262
= 9983 11263
imp 11264 89
all 11265
imp 11266 89
* 1 11263
+ 11268 2050
= 364 11269
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
imp 11267 11274
imp 11275 89
+ 11243 848
s 11277
* 11278 127
s 11279
= 7 11280
imp 11281 89
all 11282
imp 11283 89
* 1 11280
+ 11285 5
= 364 11286
imp 11287 89
all 11288
imp 11289 89
imp 11290 89
imp 11284 11291
imp 11292 89
imp 11293 89
imp 11276 11294
imp 11295 89
imp 11296 89
imp 11259 11297
imp 11298 89
* 11244 17
s 11300
= 9400 11301
imp 11302 89
all 11303
imp 11304 89
* 1 11301
+ 11306 9398
= 112 11307
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
imp 11305 11312
imp 11313 89
* 11261 17
s 11315
= 9983 11316
imp 11317 89
all 11318
imp 11319 89
* 1 11316
+ 11321 2050
= 112 11322
imp 11323 89
all 11324
imp 11325 89
imp 11326 89
imp 11320 11327
imp 11328 89
* 11278 17
s 11330
= 7 11331
imp 11332 89
all 11333
imp 11334 89
* 1 11331
+ 11336 5
= 112 11337
imp 11338 89
all 11339
imp 11340 89
imp 11341 89
imp 11335 11342
imp 11343 89
imp 11344 89
imp 11329 11345
imp 11346 89
imp 11347 89
imp 11314 11348
imp 11349 89
imp 11299 11350
imp 11242 11351
imp 10336 11352
= 6826 9456
imp 11354 89
all 11355
imp 11356 89
* 849 798
s 11358
* 11359 364
s 11360
= 9728 11361
imp 11362 89
all 11363
imp 11364 89
* 1 11361
+ 11366 9726
= 512 11367
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
imp 11365 11372
imp 11373 89
+ 11358 51
s 11375
* 11376 364
s 11377
= 169 11378
imp 11379 89
all 11380
imp 11381 89
* 1 11378
+ 11383 17
= 512 11384
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
imp 11382 11389
imp 11390 89
+ 11358 848
s 11392
* 11393 364
s 11394
= 7 11395
imp 11396 89
all 11397
imp 11398 89
* 1 11395
+ 11400 5
= 512 11401
imp 11402 89
all 11403
imp 11404 89
imp 11405 89
imp 11399 11406
imp 11407 89
imp 11408 89
imp 11391 11409
imp 11410 89
imp 11411 89
imp 11374 11412
imp 11413 89
* 11359 112
s 11415
= 9728 11416
imp 11417 89
all 11418
imp 11419 89
* 1 11416
+ 11421 9726
= 127 11422
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
imp 11420 11427
imp 11428 89
* 11376 112
s 11430
= 169 11431
imp 11432 89
all 11433
imp 11434 89
* 1 11431
+ 11436 17
= 127 11437
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
imp 11435 11442
imp 11443 89
* 11393 112
s 11445
= 7 11446
imp 11447 89
all 11448
imp 11449 89
* 1 11446
+ 11451 5
= 127 11452
imp 11453 89
all 11454
imp 11455 89
imp 11456 89
imp 11450 11457
imp 11458 89
imp 11459 89
imp 11444 11460
imp 11461 89
imp 11462 89
imp 11429 11463
imp 11464 89
imp 11414 11465
imp 11357 11466
imp 10479 11467
all 11468
= 9367 9641
imp 11470 89
all 11471
imp 11472 89
* 849 861
s 11474
* 11475 512
s 11476
= 665 11477
imp 11478 89
all 11479
imp 11480 89
* 1 11477
+ 11482 112
= 519 11483
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
imp 11481 11488
imp 11489 89
+ 11474 51
s 11491
* 11492 512
s 11493
= 169 11494
imp 11495 89
all 11496
imp 11497 89
* 1 11494
+ 11499 17
= 519 11500
imp 11501 89
all 11502
imp 11503 89
imp 11504 89
imp 11498 11505
imp 11506 89
+ 11474 848
s 11508
* 11509 512
s 11510
= 7 11511
imp 11512 89
all 11513
imp 11514 89
* 1 11511
+ 11516 5
= 519 11517
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
imp 11515 11522
imp 11523 89
imp 11524 89
imp 11507 11525
imp 11526 89
imp 11527 89
imp 11490 11528
imp 11529 89
* 11475 127
s 11531
= 665 11532
imp 11533 89
all 11534
imp 11535 89
* 1 11532
+ 11537 112
= 364 11538
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
imp 11536 11543
imp 11544 89
* 11492 127
s 11546
= 169 11547
imp 11548 89
all 11549
imp 11550 89
* 1 11547
+ 11552 17
= 364 11553
imp 11554 89
all 11555
imp 11556 89
imp 11557 89
imp 11551 11558
imp 11559 89
* 11509 127
s 11561
= 7 11562
imp 11563 89
all 11564
imp 11565 89
* 1 11562
+ 11567 5
= 364 11568
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
imp 11566 11573
imp 11574 89
imp 11575 89
imp 11560 11576
imp 11577 89
imp 11578 89
imp 11545 11579
imp 11580 89
imp 11530 11581
imp 11473 11582
imp 10618 11583
all 11584
all 11585
* 849 10480
= 169 11587
imp 11588 89
all 11589
imp 11590 89
imp 11591 2775
all 11592
all 11593
imp 2718 2838
imp 10328 11595
imp 11594 11596
all 11597
all 11598
all 11599
imp 1107 8762
imp 854 11601
all 11602
all 11603
imp 1179 4682
imp 878 11605
imp 11604 11606
all 11607
all 11608
all 11609
all 11610
all 11611
imp 7807 748
imp 854 11613
all 11614
all 11615
imp 3038 986
imp 878 11617
imp 11616 11618
all 11619
all 11620
all 11621
all 11622
all 11623
all 11624
= 2050 863
imp 11626 89
all 11627
imp 11628 89
imp 11629 89
imp 860 11630
imp 11631 89
imp 11632 748
imp 854 11633
all 11634
all 11635
= 1098 888
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
imp 886 11641
imp 11642 89
= 1098 905
imp 11644 89
all 11645
imp 11646 89
imp 11647 89
imp 903 11648
imp 11649 89
= 1098 922
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
imp 920 11655
imp 11656 89
imp 11657 89
imp 11650 11658
imp 11659 89
imp 11660 89
imp 11643 11661
imp 11662 89
imp 11663 986
imp 878 11664
imp 11636 11665
all 11666
all 11667
all 11668
all 11669
all 11670
all 11671
all 11672
spec 997 112 3976
spec 11673 17 11674
spec 11625 5 11675
spec 11612 1 11676
spec 993 10323 11677
spec 11600 519 11678
spec 11586 7139 11679
spec 11469 1098 11680
spec 11353 861 11681
mp 9574 11682 3976
mp 11089 11683 11186
mp 11238 11684 3976
mp 11145 11187 11685
intro 11686
mp 11148 11149 11687
intro 11688
mp 10040 3976 11689
+ 2962 364
s 11691
+ 11692 1
= 11693 9575
imp 11694 89
all 11695
imp 11696 89
* 849 11691
s 11698
* 11699 5
s 11700
= 9983 11701
imp 11702 89
all 11703
imp 11704 89
* 1 11701
+ 11706 2050
= 17 11707
imp 11708 89
all 11709
imp 11710 89
imp 11711 89
imp 11705 11712
imp 11713 89
+ 11698 51
s 11715
* 11716 5
s 11717
= 9425 11718
imp 11719 89
all 11720
imp 11721 89
* 1 11718
+ 11723 1098
= 17 11724
imp 11725 89
all 11726
imp 11727 89
imp 11728 89
imp 11722 11729
imp 11730 89
+ 11698 848
s 11732
* 11733 5
s 11734
= 9367 11735
imp 11736 89
all 11737
imp 11738 89
* 1 11735
+ 11740 861
= 17 11741
imp 11742 89
all 11743
imp 11744 89
imp 11745 89
imp 11739 11746
imp 11747 89
imp 11748 89
imp 11731 11749
imp 11750 89
imp 11751 89
imp 11714 11752
imp 11753 89
imp 11754 89
imp 11697 11755
imp 11756 89
+ 1725 127
spec 10074 11758 3976
+ 6472 512
s 11760
+ 11761 1
= 11762 5
imp 11763 89
all 11764
imp 11765 89
+ 561 1725
+ 563 2962
= 11768 1
+ 127 519
+ 51 11770
+ 51 11771
= 1 9575
= 9575 1
+ 51 519
+ 51 127
+ 11775 11776
+ 51 690
+ 51 364
+ 11778 11779
= 11780 1
+ 519 11776
+ 51 11782
+ 690 11779
+ 51 11784
= 11785 216
= 11784 1
+ 519 127
+ 51 11788
+ 690 364
+ 51 11790
= 11791 216
+ 690 1
+ 1 690
= 11793 11794
spec 15 519 3976
spec 11795 127 11796
refl 11789
law 11798
subst 11792 11788 11770 11797 11799
+ 690 216
+ 51 11793
= 11801 11802
+ 739 8
+ 739 1
+ 5 11805
= 11804 11806
all 11807
spec 34 519 3976
spec 11808 51 11809
spec 11803 127 11810
subst 11787 11789 11771 11800 11811
refl 11783
law 11813
subst 11786 11782 11771 11812 11814
+ 11778 1
= 11816 11802
+ 51 5
+ 11818 1
+ 51 8
= 11819 11820
all 11821
spec 23 51 3976
spec 11822 519 11823
spec 11817 11776 11824
subst 11781 11783 11772 11815 11825
+ 11775 561
+ 11778 563
= 11828 11816
= 563 1
+ 127 51
+ 364 1
+ 1 364
= 11832 11833
spec 15 127 3976
spec 11834 51 11835
+ 364 51
= 1 11837
= 11837 1
+ 127 0
s 11840
+ 364 0
s 11842
= 11843 193
add0 127
law 11845
refl 11841
law 11847
subst 11844 11840 127 11846 11848
addS 127 0
law 11850
subst 11839 11841 561 11849 11851
refl 11831
law 11853
subst 11838 11831 561 11852 11854
subst 11830 11831 11776 11836 11855
refl 11827
law 11857
subst 11829 561 11776 11856 11858
+ 1 563
= 9575 11860
= 2962 1
+ 519 51
spec 11795 51 11796
+ 690 51
= 1 11865
= 11865 1
+ 519 0
s 11868
+ 690 0
s 11870
= 11871 193
add0 519
law 11873
refl 11869
law 11875
subst 11872 11868 519 11874 11876
addS 519 0
law 11878
subst 11867 11869 1725 11877 11879
refl 11863
law 11881
subst 11866 11863 1725 11880 11882
subst 11862 11863 11775 11864 11883
subst 11861 1725 11775 11884 11183
subst 11774 11827 11777 11859 11885
subst 11774 11777 11772 11826 11886
subst 11773 10323 11772 11887 11183
+ 11776 11775
+ 11779 11778
= 11890 1
+ 127 11775
+ 51 11892
+ 364 11778
+ 51 11894
= 11895 216
+ 364 216
+ 51 11832
= 11897 11898
+ 512 8
+ 512 1
+ 5 11901
= 11900 11902
all 11903
spec 34 127 3976
spec 11904 51 11905
spec 11899 519 11906
refl 11893
law 11908
subst 11896 11892 11771 11907 11909
+ 11779 1
= 11911 11898
spec 11822 127 11823
spec 11912 11775 11913
subst 11891 11893 11772 11910 11914
+ 11776 1725
+ 11779 2962
= 11917 11911
refl 11916
law 11919
subst 11918 1725 11775 11884 11920
+ 1 2962
= 11768 11922
refl 11767
law 11924
subst 11923 561 11776 11856 11925
subst 11769 11916 11889 11921 11926
subst 11769 11889 11772 11915 11927
subst 11769 11772 10323 11888 11928
+ 1264 6472
= 7 11930
imp 11931 89
all 11932
imp 11933 89
+ 127 1725
+ 364 2962
= 11936 1
= 1 11691
= 11691 1
+ 11775 127
+ 11778 364
= 11941 1
spec 11817 127 11824
subst 11942 11789 11771 11800 11943
= 11691 11833
refl 11758
law 11946
subst 11945 1725 11775 11884 11947
subst 11939 11940 11771 11944 11948
subst 11938 11758 11771 11949 11947
= 11936 11832
refl 11935
law 11952
subst 11951 1725 11775 11884 11953
subst 11937 11892 11771 11907 11954
subst 11937 11771 11758 11950 11955
+ 512 6472
s 11957
+ 11958 1
+ 1264 5
= 11959 11960
imp 11961 89
all 11962
imp 11963 89
imp 11161 11964
imp 8623 11965
= 1726 1725
imp 11967 89
all 11968
imp 11969 89
+ 519 17
s 11971
+ 11972 1
+ 1725 5
= 11973 11974
imp 11975 89
all 11976
imp 11977 89
imp 108 11978
imp 11970 11979
all 11980
= 3749 112
imp 11982 89
all 11983
imp 11984 89
+ 690 17
s 11986
+ 11987 1
= 11988 135
imp 11989 89
all 11990
imp 11991 89
imp 108 11992
imp 11985 11993
all 11994
all 11995
spec 731 127 3976
spec 11996 561 11997
spec 11981 1725 11998
spec 11966 1725 11999
spec 92 561 3976
mp 8507 12000 12001
mp 11153 12002 11178
subst 11934 11935 11758 11956 12003
subst 11766 11767 10323 11929 12004
mp 11697 3976 12005
* 11699 112
s 12007
= 9983 12008
imp 12009 89
all 12010
imp 12011 89
* 1 12008
+ 12013 2050
= 127 12014
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
imp 12012 12019
imp 12020 89
* 11716 112
s 12022
= 9425 12023
imp 12024 89
all 12025
imp 12026 89
* 1 12023
+ 12028 1098
= 127 12029
imp 12030 89
all 12031
imp 12032 89
imp 12033 89
imp 12027 12034
imp 12035 89
* 11733 112
s 12037
= 9367 12038
imp 12039 89
all 12040
imp 12041 89
* 1 12038
+ 12043 861
= 127 12044
imp 12045 89
all 12046
imp 12047 89
imp 12048 89
imp 12042 12049
imp 12050 89
imp 12051 89
imp 12036 12052
imp 12053 89
imp 12054 89
imp 12021 12055
imp 12056 89
= 11762 9650
imp 12058 89
all 12059
imp 12060 89
* 849 11760
s 12062
* 12063 127
s 12064
= 10041 12065
imp 12066 89
all 12067
imp 12068 89
* 1 12065
+ 12070 2528
= 364 12071
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
imp 12069 12076
imp 12077 89
+ 12062 51
s 12079
* 12080 127
s 12081
= 9925 12082
imp 12083 89
all 12084
imp 12085 89
* 1 12082
+ 12087 1733
= 364 12088
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
imp 12086 12093
imp 12094 89
+ 12062 848
s 12096
* 12097 127
s 12098
= 7 12099
imp 12100 89
all 12101
imp 12102 89
* 1 12099
+ 12104 5
= 364 12105
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
imp 12103 12110
imp 12111 89
imp 12112 89
imp 12095 12113
imp 12114 89
imp 12115 89
imp 12078 12116
imp 12117 89
* 12063 17
s 12119
= 10041 12120
imp 12121 89
all 12122
imp 12123 89
* 1 12120
+ 12125 2528
= 112 12126
imp 12127 89
all 12128
imp 12129 89
imp 12130 89
imp 12124 12131
imp 12132 89
* 12080 17
s 12134
= 9925 12135
imp 12136 89
all 12137
imp 12138 89
* 1 12135
+ 12140 1733
= 112 12141
imp 12142 89
all 12143
imp 12144 89
imp 12145 89
imp 12139 12146
imp 12147 89
* 12097 17
s 12149
= 7 12150
imp 12151 89
all 12152
imp 12153 89
* 1 12150
+ 12155 5
= 112 12156
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
imp 12154 12161
imp 12162 89
imp 12163 89
imp 12148 12164
imp 12165 89
imp 12166 89
imp 12133 12167
imp 12168 89
imp 12118 12169
imp 12061 12170
imp 10336 12171
+ 6702 519
s 12173
+ 12174 1
= 12175 9456
imp 12176 89
all 12177
imp 12178 89
* 849 12173
s 12180
* 12181 364
s 12182
= 10132 12183
imp 12184 89
all 12185
imp 12186 89
* 1 12183
+ 12188 2535
= 512 12189
imp 12190 89
all 12191
imp 12192 89
imp 12193 89
imp 12187 12194
imp 12195 89
+ 12180 51
s 12197
* 12198 364
s 12199
= 169 12200
imp 12201 89
all 12202
imp 12203 89
* 1 12200
+ 12205 17
= 512 12206
imp 12207 89
all 12208
imp 12209 89
imp 12210 89
imp 12204 12211
imp 12212 89
+ 12180 848
s 12214
* 12215 364
s 12216
= 7 12217
imp 12218 89
all 12219
imp 12220 89
* 1 12217
+ 12222 5
= 512 12223
imp 12224 89
all 12225
imp 12226 89
imp 12227 89
imp 12221 12228
imp 12229 89
imp 12230 89
imp 12213 12231
imp 12232 89
imp 12233 89
imp 12196 12234
imp 12235 89
* 12181 112
s 12237
= 10132 12238
imp 12239 89
all 12240
imp 12241 89
* 1 12238
+ 12243 2535
= 127 12244
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
imp 12242 12249
imp 12250 89
* 12198 112
s 12252
= 169 12253
imp 12254 89
all 12255
imp 12256 89
* 1 12253
+ 12258 17
= 127 12259
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
imp 12257 12264
imp 12265 89
* 12215 112
s 12267
= 7 12268
imp 12269 89
all 12270
imp 12271 89
* 1 12268
+ 12273 5
= 127 12274
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
imp 12272 12279
imp 12280 89
imp 12281 89
imp 12266 12282
imp 12283 89
imp 12284 89
imp 12251 12285
imp 12286 89
imp 12236 12287
imp 12179 12288
imp 10479 12289
all 12290
+ 6803 690
s 12292
+ 12293 1
= 12294 9641
imp 12295 89
all 12296
imp 12297 89
* 849 12292
s 12299
* 12300 512
s 12301
= 665 12302
imp 12303 89
all 12304
imp 12305 89
* 1 12302
+ 12307 112
= 519 12308
imp 12309 89
all 12310
imp 12311 89
imp 12312 89
imp 12306 12313
imp 12314 89
+ 12299 51
s 12316
* 12317 512
s 12318
= 169 12319
imp 12320 89
all 12321
imp 12322 89
* 1 12319
+ 12324 17
= 519 12325
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
imp 12323 12330
imp 12331 89
+ 12299 848
s 12333
* 12334 512
s 12335
= 7 12336
imp 12337 89
all 12338
imp 12339 89
* 1 12336
+ 12341 5
= 519 12342
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
imp 12340 12347
imp 12348 89
imp 12349 89
imp 12332 12350
imp 12351 89
imp 12352 89
imp 12315 12353
imp 12354 89
* 12300 127
s 12356
= 665 12357
imp 12358 89
all 12359
imp 12360 89
* 1 12357
+ 12362 112
= 364 12363
imp 12364 89
all 12365
imp 12366 89
imp 12367 89
imp 12361 12368
imp 12369 89
* 12317 127
s 12371
= 169 12372
imp 12373 89
all 12374
imp 12375 89
* 1 12372
+ 12377 17
= 364 12378
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
imp 12376 12383
imp 12384 89
* 12334 127
s 12386
= 7 12387
imp 12388 89
all 12389
imp 12390 89
* 1 12387
+ 12392 5
= 364 12393
imp 12394 89
all 12395
imp 12396 89
imp 12397 89
imp 12391 12398
imp 12399 89
imp 12400 89
imp 12385 12401
imp 12402 89
imp 12403 89
imp 12370 12404
imp 12405 89
imp 12355 12406
imp 12298 12407
imp 10618 12408
all 12409
all 12410
spec 11600 11758 11678
spec 12411 1733 12412
spec 12291 861 12413
spec 12172 798 12414
mp 9574 12415 3976
mp 11697 12416 12005
mp 12057 12417 3976
mp 11754 12006 12418
intro 12419
mp 11757 11759 12420
intro 12421
mp 10076 11690 12422
intro 12423
mp 10079 11085 12424
intro 12425
mp 9632 3976 3976
intro 12427
intro 12428
mp 9634 3976 12429
intro 12430
dne 12431
mp 9632 12426 12432
intro 12433
mp 9574 3976 3976
intro 12435
intro 12436
mp 9634 3976 12437
intro 12438
dne 12439
mp 9574 12434 12440
intro 12441
mp 9635 12442 3976
mp 10013 3976 12443
intro 12444
gen 12445
mp 9637 3976 12446
intro 12447
dne 12448
mp 9955 3976 12449
intro 12450
gen 12451
mp 9640 9900 12452
intro 12453
dne 12454
intro 12455
= 9425 8367
imp 12457 89
all 12458
imp 12459 89
+ 8372 1098
= 364 12461
imp 12462 89
all 12463
imp 12464 89
imp 12465 89
imp 12460 12466
imp 12467 89
= 6826 8382
imp 12469 89
all 12470
imp 12471 89
+ 8387 798
= 364 12473
imp 12474 89
all 12475
imp 12476 89
imp 12477 89
imp 12472 12478
imp 12479 89
= 6717 8397
imp 12481 89
all 12482
imp 12483 89
+ 8402 739
= 364 12485
imp 12486 89
all 12487
imp 12488 89
imp 12489 89
imp 12484 12490
imp 12491 89
imp 12492 89
imp 12480 12493
imp 12494 89
imp 12495 89
imp 12468 12496
imp 12497 89
* 9222 127
s 12499
= 7 12500
imp 12501 89
all 12502
imp 12503 89
* 1 12500
+ 12505 5
= 364 12506
imp 12507 89
all 12508
imp 12509 89
imp 12510 89
imp 12504 12511
imp 12512 89
imp 699 12513
imp 6393 12514
all 12515
all 12516
= 9925 2789
imp 12518 89
all 12519
imp 12520 89
+ 2794 1733
= 512 12522
imp 12523 89
all 12524
imp 12525 89
imp 12526 89
imp 12521 12527
imp 12528 89
= 9367 2804
imp 12530 89
all 12531
imp 12532 89
+ 2809 861
= 512 12534
imp 12535 89
all 12536
imp 12537 89
imp 12538 89
imp 12533 12539
imp 12540 89
imp 12541 2833
imp 12542 89
imp 12543 89
imp 12529 12544
imp 12545 89
* 849 11758
s 12547
* 12548 17
s 12549
= 9925 12550
imp 12551 89
all 12552
imp 12553 89
* 1 12550
+ 12555 1733
= 112 12556
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
imp 12554 12561
imp 12562 89
+ 12547 51
s 12564
* 12565 17
s 12566
= 9367 12567
imp 12568 89
all 12569
imp 12570 89
* 1 12567
+ 12572 861
= 112 12573
imp 12574 89
all 12575
imp 12576 89
imp 12577 89
imp 12571 12578
imp 12579 89
+ 12547 848
s 12581
* 12582 17
s 12583
= 7 12584
imp 12585 89
all 12586
imp 12587 89
* 1 12584
+ 12589 5
= 112 12590
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
imp 12588 12595
imp 12596 89
imp 12597 89
imp 12580 12598
imp 12599 89
imp 12600 89
imp 12563 12601
imp 12602 89
imp 12546 12603
imp 8420 12604
imp 12517 12605
* 849 6702
+ 12607 17
s 12608
* 12609 364
s 12610
= 7 12611
imp 12612 89
all 12613
imp 12614 89
* 1 12611
+ 12616 5
= 512 12617
imp 12618 89
all 12619
imp 12620 89
imp 12621 89
imp 12615 12622
imp 12623 89
imp 748 12624
imp 6467 12625
all 12626
all 12627
= 9983 8511
imp 12629 89
all 12630
imp 12631 89
+ 8516 2050
= 519 12633
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
imp 12632 12638
imp 12639 89
imp 12640 8562
imp 12641 89
= 169 12023
imp 12643 89
all 12644
imp 12645 89
+ 12028 17
= 127 12647
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
imp 12646 12652
imp 12653 89
= 7 12038
imp 12655 89
all 12656
imp 12657 89
+ 12043 5
= 127 12659
imp 12660 89
all 12661
imp 12662 89
imp 12663 89
imp 12658 12664
imp 12665 89
imp 12666 89
imp 12654 12667
imp 12668 89
imp 12669 89
imp 12021 12670
imp 12671 89
imp 12642 12672
imp 8507 12673
imp 12628 12674
all 12675
* 849 6803
+ 12677 17
s 12678
* 12679 512
s 12680
= 7 12681
imp 12682 89
all 12683
imp 12684 89
* 1 12681
+ 12686 5
= 519 12687
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
imp 12685 12692
imp 12693 89
imp 807 12694
imp 6545 12695
all 12696
all 12697
= 665 12065
imp 12699 89
all 12700
imp 12701 89
+ 12070 112
= 364 12703
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
imp 12702 12708
imp 12709 89
= 169 12082
imp 12711 89
all 12712
imp 12713 89
+ 12087 17
= 364 12715
imp 12716 89
all 12717
imp 12718 89
imp 12719 89
imp 12714 12720
imp 12721 89
imp 12722 12113
imp 12723 89
imp 12724 89
imp 12710 12725
imp 12726 89
imp 8674 12727
imp 8623 12728
imp 12698 12729
all 12730
all 12731
* 849 7002
+ 12733 17
s 12734
* 12735 519
s 12736
= 7 12737
imp 12738 89
all 12739
imp 12740 89
* 1 12737
+ 12742 5
= 690 12743
imp 12744 89
all 12745
imp 12746 89
imp 12747 89
imp 12741 12748
imp 12749 89
imp 870 12750
imp 8735 12751
all 12752
all 12753
+ 6702 127
* 849 12755
s 12756
* 12757 364
s 12758
= 665 12759
imp 12760 89
all 12761
imp 12762 89
* 1 12759
+ 12764 112
= 512 12765
imp 12766 89
all 12767
imp 12768 89
imp 12769 89
imp 12763 12770
imp 12771 89
+ 12756 51
s 12773
* 12774 364
s 12775
= 169 12776
imp 12777 89
all 12778
imp 12779 89
* 1 12776
+ 12781 17
= 512 12782
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
imp 12780 12787
imp 12788 89
+ 12756 848
s 12790
* 12791 364
s 12792
= 7 12793
imp 12794 89
all 12795
imp 12796 89
* 1 12793
+ 12798 5
= 512 12799
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
imp 12797 12804
imp 12805 89
imp 12806 89
imp 12789 12807
imp 12808 89
imp 12809 89
imp 12772 12810
imp 12811 89
imp 935 12812
imp 6920 12813
imp 12754 12814
all 12815
all 12816
all 12817
* 849 7139
+ 12819 17
s 12820
* 12821 690
s 12822
= 7 12823
imp 12824 89
all 12825
imp 12826 89
* 1 12823
+ 12828 5
= 739 12829
imp 12830 89
all 12831
imp 12832 89
imp 12833 89
imp 12827 12834
imp 12835 89
imp 1107 12836
imp 854 12837
all 12838
all 12839
+ 6803 127
* 849 12841
s 12842
* 12843 512
s 12844
= 665 12845
imp 12846 89
all 12847
imp 12848 89
* 1 12845
+ 12850 112
= 519 12851
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
imp 12849 12856
imp 12857 89
+ 12842 51
s 12859
* 12860 512
s 12861
= 169 12862
imp 12863 89
all 12864
imp 12865 89
* 1 12862
+ 12867 17
= 519 12868
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
imp 12866 12873
imp 12874 89
+ 12842 848
s 12876
* 12877 512
s 12878
= 7 12879
imp 12880 89
all 12881
imp 12882 89
* 1 12879
+ 12884 5
= 519 12885
imp 12886 89
all 12887
imp 12888 89
imp 12889 89
imp 12883 12890
imp 12891 89
imp 12892 89
imp 12875 12893
imp 12894 89
imp 12895 89
imp 12858 12896
imp 12897 89
imp 1179 12898
imp 878 12899
imp 12840 12900
all 12901
all 12902
all 12903
all 12904
imp 7807 1124
imp 854 12906
all 12907
all 12908
imp 3038 1237
imp 878 12910
imp 12909 12911
all 12912
all 12913
all 12914
all 12915
all 12916
= 861 1117
imp 12918 89
all 12919
imp 12920 89
imp 12921 89
imp 1115 12922
imp 12923 89
imp 8789 12924
imp 854 12925
all 12926
all 12927
= 739 1190
imp 12929 89
all 12930
imp 12931 89
imp 12932 89
imp 1188 12933
imp 12934 89
= 739 1207
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
imp 1205 12940
imp 12941 89
= 739 1224
imp 12943 89
all 12944
imp 12945 89
imp 12946 89
imp 1222 12947
imp 12948 89
imp 12949 89
imp 12942 12950
imp 12951 89
imp 12952 89
imp 12935 12953
imp 12954 89
imp 2476 12955
imp 878 12956
imp 12928 12957
all 12958
all 12959
all 12960
all 12961
all 12962
all 12963
* 168 2050
s 12965
= 7 12966
imp 12967 89
all 12968
imp 12969 89
* 1 12966
+ 12971 5
= 2528 12972
imp 12973 89
all 12974
imp 12975 89
imp 12976 89
imp 12970 12977
imp 12978 89
imp 12979 1124
imp 854 12980
all 12981
all 12982
imp 7368 1237
imp 878 12984
imp 12983 12985
all 12986
all 12987
all 12988
all 12989
all 12990
all 12991
all 12992
= 2535 1100
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
imp 1097 12998
imp 12999 89
imp 13000 1124
imp 854 13001
all 13002
all 13003
= 2050 1136
imp 13005 89
all 13006
imp 13007 89
imp 13008 89
imp 1134 13009
imp 13010 89
= 2050 1151
imp 13012 89
all 13013
imp 13014 89
imp 13015 89
imp 1149 13016
imp 13017 89
= 2050 1166
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
imp 1164 13023
imp 13024 89
imp 13025 89
imp 13018 13026
imp 13027 89
imp 13028 89
imp 13011 13029
imp 13030 89
imp 13031 1237
imp 878 13032
imp 13004 13033
all 13034
all 13035
all 13036
all 13037
all 13038
all 13039
all 13040
all 13041
spec 1249 127 3976
spec 13042 112 13043
spec 12993 5 13044
spec 12964 1 13045
spec 12917 563 13046
spec 12905 168 13047
spec 12818 17 13048
spec 12732 861 13049
spec 12676 739 13050
spec 12606 690 13051
mp 9209 13052 3976
mp 8303 13053 8364
mp 12498 13054 3976
mp 9565 12456 13055
intro 13056
= 7004 8625
imp 13058 89
all 13059
imp 13060 89
+ 8630 7002
= 690 13062
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
imp 13061 13067
imp 13068 89
= 9367 8640
imp 13070 89
all 13071
imp 13072 89
+ 8645 861
= 690 13074
imp 13075 89
all 13076
imp 13077 89
imp 13078 89
imp 13073 13079
imp 13080 89
= 6826 8655
imp 13082 89
all 13083
imp 13084 89
+ 8660 798
= 690 13086
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
imp 13085 13091
imp 13092 89
imp 13093 89
imp 13081 13094
imp 13095 89
imp 13096 89
imp 13069 13097
imp 13098 89
imp 870 763
imp 8735 13100
all 13101
all 13102
= 7141 1268
imp 13104 89
all 13105
imp 13106 89
+ 1273 7139
= 739 13108
imp 13109 89
all 13110
imp 13111 89
imp 13112 89
imp 13107 13113
imp 13114 89
= 9425 1285
imp 13116 89
all 13117
imp 13118 89
+ 1290 1098
= 739 13120
imp 13121 89
all 13122
imp 13123 89
imp 13124 89
imp 13119 13125
imp 13126 89
imp 13127 1358
imp 13128 89
imp 13129 89
imp 13115 13130
imp 13131 89
* 1266 17
s 13133
= 7141 13134
imp 13135 89
all 13136
imp 13137 89
* 1 13134
+ 13139 7139
= 112 13140
imp 13141 89
all 13142
imp 13143 89
imp 13144 89
imp 13138 13145
imp 13146 89
* 1283 17
s 13148
= 9425 13149
imp 13150 89
all 13151
imp 13152 89
* 1 13149
+ 13154 1098
= 112 13155
imp 13156 89
all 13157
imp 13158 89
imp 13159 89
imp 13153 13160
imp 13161 89
* 1300 17
s 13163
= 7 13164
imp 13165 89
all 13166
imp 13167 89
* 1 13164
+ 13169 5
= 112 13170
imp 13171 89
all 13172
imp 13173 89
imp 13174 89
imp 13168 13175
imp 13176 89
imp 13177 89
imp 13162 13178
imp 13179 89
imp 13180 89
imp 13147 13181
imp 13182 89
imp 13132 13183
imp 11970 13184
imp 13103 13185
= 169 12607
imp 13187 89
all 13188
imp 13189 89
imp 1107 2396
imp 13190 13191
all 13192
all 13193
* 11090 739
s 13195
= 9342 13196
imp 13197 89
all 13198
imp 13199 89
* 1 13196
+ 13201 9340
= 798 13202
imp 13203 89
all 13204
imp 13205 89
imp 13206 89
imp 13200 13207
imp 13208 89
* 11107 739
s 13210
= 169 13211
imp 13212 89
all 13213
imp 13214 89
* 1 13211
+ 13216 17
= 798 13217
imp 13218 89
all 13219
imp 13220 89
imp 13221 89
imp 13215 13222
imp 13223 89
* 11124 739
s 13225
= 7 13226
imp 13227 89
all 13228
imp 13229 89
* 1 13226
+ 13231 5
= 798 13232
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
imp 13230 13237
imp 13238 89
imp 13239 89
imp 13224 13240
imp 13241 89
imp 13242 89
imp 13209 13243
imp 13244 89
= 169 11204
imp 13246 89
all 13247
imp 13248 89
+ 11209 17
= 127 13250
imp 13251 89
all 13252
imp 13253 89
imp 13254 89
imp 13249 13255
imp 13256 89
= 7 11219
imp 13258 89
all 13259
imp 13260 89
+ 11224 5
= 127 13262
imp 13263 89
all 13264
imp 13265 89
imp 13266 89
imp 13261 13267
imp 13268 89
imp 13269 89
imp 13257 13270
imp 13271 89
imp 13272 89
imp 11202 13273
imp 13274 89
imp 13245 13275
imp 11153 13276
imp 13194 13277
all 13278
= 169 12677
imp 13280 89
all 13281
imp 13282 89
imp 7807 528
imp 13283 13284
all 13285
all 13286
* 11244 798
s 13288
= 665 13289
imp 13290 89
all 13291
imp 13292 89
* 1 13289
+ 13294 112
= 861 13295
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
imp 13293 13300
imp 13301 89
* 11261 798
s 13303
= 169 13304
imp 13305 89
all 13306
imp 13307 89
* 1 13304
+ 13309 17
= 861 13310
imp 13311 89
all 13312
imp 13313 89
imp 13314 89
imp 13308 13315
imp 13316 89
* 11278 798
s 13318
= 7 13319
imp 13320 89
all 13321
imp 13322 89
* 1 13319
+ 13324 5
= 861 13325
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
imp 13323 13330
imp 13331 89
imp 13332 89
imp 13317 13333
imp 13334 89
imp 13335 89
imp 13302 13336
imp 13337 89
= 665 11246
imp 13339 89
all 13340
imp 13341 89
+ 11251 112
= 364 13343
imp 13344 89
all 13345
imp 13346 89
imp 13347 89
imp 13342 13348
imp 13349 89
= 169 11263
imp 13351 89
all 13352
imp 13353 89
+ 11268 17
= 364 13355
imp 13356 89
all 13357
imp 13358 89
imp 13359 89
imp 13354 13360
imp 13361 89
imp 13362 11294
imp 13363 89
imp 13364 89
imp 13350 13365
imp 13366 89
imp 13338 13367
imp 11157 13368
imp 13287 13369
all 13370
all 13371
= 169 12733
imp 13373 89
all 13374
imp 13375 89
imp 8789 699
imp 13376 13377
all 13378
all 13379
imp 2476 2838
imp 7204 13381
imp 13380 13382
all 13383
all 13384
all 13385
imp 12979 748
imp 854 13387
all 13388
all 13389
imp 7368 986
imp 878 13391
imp 13390 13392
all 13393
all 13394
all 13395
all 13396
* 168 2528
s 13398
= 7 13399
imp 13400 89
all 13401
imp 13402 89
* 1 13399
+ 13404 5
= 2535 13405
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
imp 13403 13410
imp 13411 89
imp 13412 8762
imp 854 13413
all 13414
all 13415
imp 7607 4682
imp 878 13417
imp 13416 13418
all 13419
all 13420
all 13421
all 13422
all 13423
* 168 2535
s 13425
= 7 13426
imp 13427 89
all 13428
imp 13429 89
* 1 13426
+ 13431 5
= 7426 13432
imp 13433 89
all 13434
imp 13435 89
imp 13436 89
imp 13430 13437
imp 13438 89
imp 13439 748
imp 854 13440
all 13441
all 13442
imp 7862 986
imp 878 13444
imp 13443 13445
all 13446
all 13447
all 13448
all 13449
all 13450
all 13451
= 7665 863
imp 13453 89
all 13454
imp 13455 89
imp 13456 89
imp 860 13457
imp 13458 89
imp 13459 748
imp 854 13460
all 13461
all 13462
= 2535 888
imp 13464 89
all 13465
imp 13466 89
imp 13467 89
imp 886 13468
imp 13469 89
= 2535 905
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
imp 903 13475
imp 13476 89
= 2535 922
imp 13478 89
all 13479
imp 13480 89
imp 13481 89
imp 920 13482
imp 13483 89
imp 13484 89
imp 13477 13485
imp 13486 89
imp 13487 89
imp 13470 13488
imp 13489 89
imp 13490 986
imp 878 13491
imp 13463 13492
all 13493
all 13494
all 13495
all 13496
all 13497
all 13498
all 13499
spec 997 519 3976
spec 13500 512 13501
spec 13452 5 13502
spec 13424 1 13503
spec 13397 563 13504
spec 13386 364 13505
spec 13372 6803 13506
spec 13279 798 13507
spec 13186 739 13508
mp 6548 13509 3976
spec 92 563 3976
mp 8623 13510 13511
mp 13099 13512 3976
mp 9507 13057 13513
intro 13514
imp 2356 12514
all 13516
all 13517
= 562 6803
imp 13519 89
all 13520
imp 13521 89
imp 13522 7542
all 13523
all 13524
all 13525
all 13526
+ 6803 364
= 562 13528
imp 13529 89
all 13530
imp 13531 89
imp 13532 2367
all 13533
all 13534
all 13535
all 13536
imp 2662 13537
imp 13527 13538
imp 13518 13539
imp 13103 13540
imp 2383 13191
all 13542
all 13543
imp 748 2417
imp 2356 13545
all 13546
all 13547
imp 2425 7781
all 13549
all 13550
all 13551
all 13552
imp 878 3211
all 13554
all 13555
all 13556
all 13557
imp 13558 2758
imp 13553 13559
imp 13548 13560
imp 13544 13561
all 13562
= 519 2389
imp 13564 89
all 13565
imp 13566 89
imp 13567 89
imp 2387 13568
imp 13569 89
imp 7807 13570
imp 2383 13571
all 13572
all 13573
= 519 2410
imp 13575 89
all 13576
imp 13577 89
imp 13578 89
imp 2408 13579
imp 13580 89
imp 807 13581
imp 2356 13582
all 13583
all 13584
imp 2425 8036
all 13586
all 13587
all 13588
all 13589
imp 878 2651
all 13591
all 13592
all 13593
all 13594
= 739 2675
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
imp 2673 13600
imp 13601 89
= 739 2690
imp 13603 89
all 13604
imp 13605 89
imp 13606 89
imp 2688 13607
imp 13608 89
= 739 2705
imp 13610 89
all 13611
imp 13612 89
imp 13613 89
imp 2703 13614
imp 13615 89
imp 13616 89
imp 13609 13617
imp 13618 89
imp 13619 89
imp 13602 13620
imp 13621 89
= 861 2175
imp 13623 89
all 13624
imp 13625 89
imp 13626 89
imp 2174 13627
imp 13628 89
= 861 2187
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
imp 2186 13634
imp 13635 89
= 861 2199
imp 13637 89
all 13638
imp 13639 89
imp 13640 89
imp 2198 13641
imp 13642 89
imp 13643 89
imp 13636 13644
imp 13645 89
imp 13646 89
imp 13629 13647
imp 13648 89
imp 13649 89
imp 1667 13650
imp 13651 89
imp 13652 89
all 13653
imp 13654 89
imp 1660 13655
imp 1663 13656
all 13657
= 1733 2231
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
imp 2230 13663
imp 13664 89
= 1733 2243
imp 13666 89
all 13667
imp 13668 89
imp 13669 89
imp 2242 13670
imp 13671 89
= 1733 2255
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
imp 2254 13677
imp 13678 89
imp 13679 89
imp 13672 13680
imp 13681 89
imp 13682 89
imp 13665 13683
imp 13684 89
imp 13685 89
imp 1724 13686
imp 13687 89
imp 13688 89
all 13689
imp 13690 89
= 1733 2279
imp 13692 89
all 13693
imp 13694 89
imp 13695 89
imp 2278 13696
imp 13697 89
= 1733 2291
imp 13699 89
all 13700
imp 13701 89
imp 13702 89
imp 2290 13703
imp 13704 89
= 1733 2303
imp 13706 89
all 13707
imp 13708 89
imp 13709 89
imp 2302 13710
imp 13711 89
imp 13712 89
imp 13705 13713
imp 13714 89
imp 13715 89
imp 13698 13716
imp 13717 89
imp 13718 89
imp 1724 13719
imp 13720 89
imp 13721 89
all 13722
imp 13723 89
imp 13724 89
imp 13691 13725
imp 13726 89
imp 13727 89
all 13728
imp 13729 89
imp 1663 13730
imp 1720 13731
all 13732
all 13733
imp 13734 89
imp 13658 13735
imp 13736 89
imp 13737 89
imp 1662 13738
imp 13739 89
imp 13622 13740
imp 2667 13741
all 13742
all 13743
all 13744
all 13745
imp 13595 13746
imp 13590 13747
imp 13585 13748
imp 13574 13749
all 13750
all 13751
imp 8789 2396
imp 2383 13753
all 13754
all 13755
imp 870 2417
imp 2356 13757
all 13758
all 13759
* 880 2528
s 13761
= 665 13762
imp 13763 89
all 13764
imp 13765 89
* 1 13762
+ 13767 112
= 2535 13768
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
imp 13766 13773
imp 13774 89
* 897 2528
s 13776
= 169 13777
imp 13778 89
all 13779
imp 13780 89
* 1 13777
+ 13782 17
= 2535 13783
imp 13784 89
all 13785
imp 13786 89
imp 13787 89
imp 13781 13788
imp 13789 89
* 914 2528
s 13791
= 7 13792
imp 13793 89
all 13794
imp 13795 89
* 1 13792
+ 13797 5
= 2535 13798
imp 13799 89
all 13800
imp 13801 89
imp 13802 89
imp 13796 13803
imp 13804 89
imp 13805 89
imp 13790 13806
imp 13807 89
imp 13808 89
imp 13775 13809
imp 13810 89
= 169 7660
imp 13812 89
all 13813
imp 13814 89
+ 7666 17
= 7665 13816
imp 13817 89
all 13818
imp 13819 89
imp 13820 89
imp 13815 13821
imp 13822 89
= 1680 7676
imp 13824 89
all 13825
imp 13826 89
+ 7681 51
= 7665 13828
imp 13829 89
all 13830
imp 13831 89
imp 13832 89
imp 13827 13833
imp 13834 89
= 665 7691
imp 13836 89
all 13837
imp 13838 89
+ 7696 112
= 7665 13840
imp 13841 89
all 13842
imp 13843 89
imp 13844 89
imp 13839 13845
imp 13846 89
imp 13847 89
imp 13835 13848
imp 13849 89
imp 13850 89
imp 13823 13851
imp 13852 89
imp 13853 89
imp 1667 13854
imp 13855 89
imp 13856 89
all 13857
imp 13858 89
imp 1660 13859
imp 1663 13860
all 13861
* 1397 7920
s 13863
= 1726 13864
imp 13865 89
all 13866
imp 13867 89
* 1 13864
+ 13869 519
= 8123 13870
imp 13871 89
all 13872
imp 13873 89
imp 13874 89
imp 13868 13875
imp 13876 89
* 1414 7920
s 13878
= 665 13879
imp 13880 89
all 13881
imp 13882 89
* 1 13879
+ 13884 112
= 8123 13885
imp 13886 89
all 13887
imp 13888 89
imp 13889 89
imp 13883 13890
imp 13891 89
* 1431 7920
s 13893
= 169 13894
imp 13895 89
all 13896
imp 13897 89
* 1 13894
+ 13899 17
= 8123 13900
imp 13901 89
all 13902
imp 13903 89
imp 13904 89
imp 13898 13905
imp 13906 89
imp 13907 89
imp 13892 13908
imp 13909 89
imp 13910 89
imp 13877 13911
imp 13912 89
imp 13913 89
imp 1724 13914
imp 13915 89
imp 13916 89
all 13917
imp 13918 89
= 562 13864
imp 13920 89
all 13921
imp 13922 89
+ 13869 127
= 8123 13924
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
imp 13923 13929
imp 13930 89
= 169 13879
imp 13932 89
all 13933
imp 13934 89
+ 13884 17
= 8123 13936
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
imp 13935 13941
imp 13942 89
= 1019 13894
imp 13944 89
all 13945
imp 13946 89
+ 13899 364
= 8123 13948
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
imp 13947 13953
imp 13954 89
imp 13955 89
imp 13943 13956
imp 13957 89
imp 13958 89
imp 13931 13959
imp 13960 89
imp 13961 89
imp 1724 13962
imp 13963 89
imp 13964 89
all 13965
imp 13966 89
imp 13967 89
imp 13919 13968
imp 13969 89
imp 13970 89
all 13971
imp 13972 89
imp 1663 13973
imp 1720 13974
all 13975
all 13976
imp 13977 89
imp 13862 13978
imp 13979 89
imp 13980 89
imp 1662 13981
imp 13982 89
imp 13811 13983
imp 2425 13984
all 13985
all 13986
all 13987
all 13988
imp 878 7542
all 13990
all 13991
all 13992
all 13993
imp 13994 2758
imp 13989 13995
imp 13760 13996
imp 13756 13997
all 13998
all 13999
all 14000
imp 12979 2396
imp 2383 14002
all 14003
all 14004
= 1098 692
imp 14006 89
all 14007
imp 14008 89
imp 14009 89
imp 689 14010
imp 14011 89
imp 14012 2417
imp 2356 14013
all 14014
all 14015
* 880 2535
s 14017
= 665 14018
imp 14019 89
all 14020
imp 14021 89
* 1 14018
+ 14023 112
= 7426 14024
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
imp 14022 14029
imp 14030 89
* 897 2535
s 14032
= 169 14033
imp 14034 89
all 14035
imp 14036 89
* 1 14033
+ 14038 17
= 7426 14039
imp 14040 89
all 14041
imp 14042 89
imp 14043 89
imp 14037 14044
imp 14045 89
* 914 2535
s 14047
= 7 14048
imp 14049 89
all 14050
imp 14051 89
* 1 14048
+ 14053 5
= 7426 14054
imp 14055 89
all 14056
imp 14057 89
imp 14058 89
imp 14052 14059
imp 14060 89
imp 14061 89
imp 14046 14062
imp 14063 89
imp 14064 89
imp 14031 14065
imp 14066 89
= 169 7915
imp 14068 89
all 14069
imp 14070 89
+ 7921 17
= 7920 14072
imp 14073 89
all 14074
imp 14075 89
imp 14076 89
imp 14071 14077
imp 14078 89
= 1680 7931
imp 14080 89
all 14081
imp 14082 89
+ 7936 51
= 7920 14084
imp 14085 89
all 14086
imp 14087 89
imp 14088 89
imp 14083 14089
imp 14090 89
= 665 7946
imp 14092 89
all 14093
imp 14094 89
+ 7951 112
= 7920 14096
imp 14097 89
all 14098
imp 14099 89
imp 14100 89
imp 14095 14101
imp 14102 89
imp 14103 89
imp 14091 14104
imp 14105 89
imp 14106 89
imp 14079 14107
imp 14108 89
imp 14109 89
imp 1667 14110
imp 14111 89
imp 14112 89
all 14113
imp 14114 89
imp 1660 14115
imp 1663 14116
all 14117
* 1397 8123
s 14119
= 1726 14120
imp 14121 89
all 14122
imp 14123 89
v n21
* 1 14120
+ 14126 519
= 14125 14127
imp 14128 89
all 14129
imp 14130 89
imp 14131 89
imp 14124 14132
imp 14133 89
* 1414 8123
s 14135
= 665 14136
imp 14137 89
all 14138
imp 14139 89
* 1 14136
+ 14141 112
= 14125 14142
imp 14143 89
all 14144
imp 14145 89
imp 14146 89
imp 14140 14147
imp 14148 89
* 1431 8123
s 14150
= 169 14151
imp 14152 89
all 14153
imp 14154 89
* 1 14151
+ 14156 17
= 14125 14157
imp 14158 89
all 14159
imp 14160 89
imp 14161 89
imp 14155 14162
imp 14163 89
imp 14164 89
imp 14149 14165
imp 14166 89
imp 14167 89
imp 14134 14168
imp 14169 89
imp 14170 89
imp 1724 14171
imp 14172 89
imp 14173 89
all 14174
imp 14175 89
= 562 14120
imp 14177 89
all 14178
imp 14179 89
+ 14126 127
= 14125 14181
imp 14182 89
all 14183
imp 14184 89
imp 14185 89
imp 14180 14186
imp 14187 89
= 169 14136
imp 14189 89
all 14190
imp 14191 89
+ 14141 17
= 14125 14193
imp 14194 89
all 14195
imp 14196 89
imp 14197 89
imp 14192 14198
imp 14199 89
= 1019 14151
imp 14201 89
all 14202
imp 14203 89
+ 14156 364
= 14125 14205
imp 14206 89
all 14207
imp 14208 89
imp 14209 89
imp 14204 14210
imp 14211 89
imp 14212 89
imp 14200 14213
imp 14214 89
imp 14215 89
imp 14188 14216
imp 14217 89
imp 14218 89
imp 1724 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
imp 14176 14225
imp 14226 89
imp 14227 89
all 14228
imp 14229 89
imp 1663 14230
imp 1720 14231
all 14232
all 14233
imp 14234 89
imp 14118 14235
imp 14236 89
imp 14237 89
imp 1662 14238
imp 14239 89
imp 14067 14240
imp 2425 14241
all 14242
all 14243
all 14244
all 14245
= 2535 1991
imp 14247 89
all 14248
imp 14249 89
imp 14250 89
imp 1989 14251
imp 14252 89
= 2535 2006
imp 14254 89
all 14255
imp 14256 89
imp 14257 89
imp 2004 14258
imp 14259 89
= 2535 2021
imp 14261 89
all 14262
imp 14263 89
imp 14264 89
imp 2019 14265
imp 14266 89
imp 14267 89
imp 14260 14268
imp 14269 89
imp 14270 89
imp 14253 14271
imp 14272 89
imp 14273 89
imp 1667 14274
imp 14275 89
imp 14276 89
all 14277
imp 14278 89
imp 1660 14279
imp 1663 14280
all 14281
= 7665 2052
imp 14283 89
all 14284
imp 14285 89
imp 14286 89
imp 2049 14287
imp 14288 89
= 7665 2067
imp 14290 89
all 14291
imp 14292 89
imp 14293 89
imp 2065 14294
imp 14295 89
= 7665 2082
imp 14297 89
all 14298
imp 14299 89
imp 14300 89
imp 2080 14301
imp 14302 89
imp 14303 89
imp 14296 14304
imp 14305 89
imp 14306 89
imp 14289 14307
imp 14308 89
imp 14309 89
imp 1724 14310
imp 14311 89
imp 14312 89
all 14313
imp 14314 89
= 7665 2106
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
imp 2105 14320
imp 14321 89
= 7665 2118
imp 14323 89
all 14324
imp 14325 89
imp 14326 89
imp 2117 14327
imp 14328 89
= 7665 2130
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
imp 2129 14334
imp 14335 89
imp 14336 89
imp 14329 14337
imp 14338 89
imp 14339 89
imp 14322 14340
imp 14341 89
imp 14342 89
imp 1724 14343
imp 14344 89
imp 14345 89
all 14346
imp 14347 89
imp 14348 89
imp 14315 14349
imp 14350 89
imp 14351 89
all 14352
imp 14353 89
imp 1663 14354
imp 1720 14355
all 14356
all 14357
imp 14358 89
imp 14282 14359
imp 14360 89
imp 14361 89
imp 1662 14362
imp 14363 89
imp 13031 14364
imp 878 14365
all 14366
all 14367
all 14368
all 14369
imp 14370 2758
imp 14246 14371
imp 14016 14372
imp 14005 14373
all 14374
all 14375
all 14376
all 14377
imp 13412 2396
imp 2383 14379
all 14380
all 14381
* 880 7426
s 14383
= 665 14384
imp 14385 89
all 14386
imp 14387 89
* 1 14384
+ 14389 112
= 7665 14390
imp 14391 89
all 14392
imp 14393 89
imp 14394 89
imp 14388 14395
imp 14396 89
* 897 7426
s 14398
= 169 14399
imp 14400 89
all 14401
imp 14402 89
* 1 14399
+ 14404 17
= 7665 14405
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
imp 14403 14410
imp 14411 89
* 914 7426
s 14413
= 7 14414
imp 14415 89
all 14416
imp 14417 89
* 1 14414
+ 14419 5
= 7665 14420
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
imp 14418 14425
imp 14426 89
imp 14427 89
imp 14412 14428
imp 14429 89
imp 14430 89
imp 14397 14431
imp 14432 89
= 169 13864
imp 14434 89
all 14435
imp 14436 89
+ 13869 17
= 8123 14438
imp 14439 89
all 14440
imp 14441 89
imp 14442 89
imp 14437 14443
imp 14444 89
= 1680 13879
imp 14446 89
all 14447
imp 14448 89
+ 13884 51
= 8123 14450
imp 14451 89
all 14452
imp 14453 89
imp 14454 89
imp 14449 14455
imp 14456 89
= 665 13894
imp 14458 89
all 14459
imp 14460 89
+ 13899 112
= 8123 14462
imp 14463 89
all 14464
imp 14465 89
imp 14466 89
imp 14461 14467
imp 14468 89
imp 14469 89
imp 14457 14470
imp 14471 89
imp 14472 89
imp 14445 14473
imp 14474 89
imp 14475 89
imp 1667 14476
imp 14477 89
imp 14478 89
all 14479
imp 14480 89
imp 1660 14481
imp 1663 14482
all 14483
* 1397 14125
s 14485
= 1726 14486
imp 14487 89
all 14488
imp 14489 89
v n22
* 1 14486
+ 14492 519
= 14491 14493
imp 14494 89
all 14495
imp 14496 89
imp 14497 89
imp 14490 14498
imp 14499 89
* 1414 14125
s 14501
= 665 14502
imp 14503 89
all 14504
imp 14505 89
* 1 14502
+ 14507 112
= 14491 14508
imp 14509 89
all 14510
imp 14511 89
imp 14512 89
imp 14506 14513
imp 14514 89
* 1431 14125
s 14516
= 169 14517
imp 14518 89
all 14519
imp 14520 89
* 1 14517
+ 14522 17
= 14491 14523
imp 14524 89
all 14525
imp 14526 89
imp 14527 89
imp 14521 14528
imp 14529 89
imp 14530 89
imp 14515 14531
imp 14532 89
imp 14533 89
imp 14500 14534
imp 14535 89
imp 14536 89
imp 1724 14537
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
= 562 14486
imp 14543 89
all 14544
imp 14545 89
+ 14492 127
= 14491 14547
imp 14548 89
all 14549
imp 14550 89
imp 14551 89
imp 14546 14552
imp 14553 89
= 169 14502
imp 14555 89
all 14556
imp 14557 89
+ 14507 17
= 14491 14559
imp 14560 89
all 14561
imp 14562 89
imp 14563 89
imp 14558 14564
imp 14565 89
= 1019 14517
imp 14567 89
all 14568
imp 14569 89
+ 14522 364
= 14491 14571
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
imp 14570 14576
imp 14577 89
imp 14578 89
imp 14566 14579
imp 14580 89
imp 14581 89
imp 14554 14582
imp 14583 89
imp 14584 89
imp 1724 14585
imp 14586 89
imp 14587 89
all 14588
imp 14589 89
imp 14590 89
imp 14542 14591
imp 14592 89
imp 14593 89
all 14594
imp 14595 89
imp 1663 14596
imp 1720 14597
all 14598
all 14599
imp 14600 89
imp 14484 14601
imp 14602 89
imp 14603 89
imp 1662 14604
imp 14605 89
imp 14433 14606
imp 2425 14607
all 14608
all 14609
all 14610
all 14611
imp 14612 2759
imp 2421 14613
imp 14382 14614
all 14615
all 14616
all 14617
all 14618
all 14619
= 7426 800
imp 14621 89
all 14622
imp 14623 89
imp 14624 89
imp 797 14625
imp 14626 89
imp 14627 2396
imp 2383 14628
all 14629
all 14630
= 7920 2433
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
imp 2431 14636
imp 14637 89
= 7920 2448
imp 14639 89
all 14640
imp 14641 89
imp 14642 89
imp 2446 14643
imp 14644 89
= 7920 2463
imp 14646 89
all 14647
imp 14648 89
imp 14649 89
imp 2461 14650
imp 14651 89
imp 14652 89
imp 14645 14653
imp 14654 89
imp 14655 89
imp 14638 14656
imp 14657 89
= 14125 2481
imp 14659 89
all 14660
imp 14661 89
imp 14662 89
imp 2480 14663
imp 14664 89
= 14125 2493
imp 14666 89
all 14667
imp 14668 89
imp 14669 89
imp 2492 14670
imp 14671 89
= 14125 2505
imp 14673 89
all 14674
imp 14675 89
imp 14676 89
imp 2504 14677
imp 14678 89
imp 14679 89
imp 14672 14680
imp 14681 89
imp 14682 89
imp 14665 14683
imp 14684 89
imp 14685 89
imp 1667 14686
imp 14687 89
imp 14688 89
all 14689
imp 14690 89
imp 1660 14691
imp 1663 14692
all 14693
v n23
= 14695 2537
imp 14696 89
all 14697
imp 14698 89
imp 14699 89
imp 2534 14700
imp 14701 89
= 14695 2552
imp 14703 89
all 14704
imp 14705 89
imp 14706 89
imp 2550 14707
imp 14708 89
= 14695 2567
imp 14710 89
all 14711
imp 14712 89
imp 14713 89
imp 2565 14714
imp 14715 89
imp 14716 89
imp 14709 14717
imp 14718 89
imp 14719 89
imp 14702 14720
imp 14721 89
imp 14722 89
imp 1724 14723
imp 14724 89
imp 14725 89
all 14726
imp 14727 89
= 14695 2591
imp 14729 89
all 14730
imp 14731 89
imp 14732 89
imp 2590 14733
imp 14734 89
= 14695 2603
imp 14736 89
all 14737
imp 14738 89
imp 14739 89
imp 2602 14740
imp 14741 89
= 14695 2615
imp 14743 89
all 14744
imp 14745 89
imp 14746 89
imp 2614 14747
imp 14748 89
imp 14749 89
imp 14742 14750
imp 14751 89
imp 14752 89
imp 14735 14753
imp 14754 89
imp 14755 89
imp 1724 14756
imp 14757 89
imp 14758 89
all 14759
imp 14760 89
imp 14761 89
imp 14728 14762
imp 14763 89
imp 14764 89
all 14765
imp 14766 89
imp 1663 14767
imp 1720 14768
all 14769
all 14770
imp 14771 89
imp 14694 14772
imp 14773 89
imp 14774 89
imp 1662 14775
imp 14776 89
imp 14658 14777
imp 2425 14778
all 14779
all 14780
all 14781
all 14782
imp 14783 2759
imp 2421 14784
imp 14631 14785
all 14786
all 14787
all 14788
all 14789
all 14790
all 14791
spec 2769 519 3976
spec 14792 512 14793
spec 14620 127 14794
spec 14378 112 14795
spec 14001 5 14796
spec 13752 1 14797
spec 13563 563 14798
spec 13541 168 14799
mp 6548 14800 3976
mp 9209 14801 3976
mp 7209 14802 3976
mp 6925 14803 3976
mp 9465 13515 14804
intro 14805
mp 9209 3976 3976
intro 14807
intro 14808
mp 9211 3976 14809
intro 14810
dne 14811
mp 9209 14806 14812
intro 14813
mp 6548 3976 3976
intro 14815
intro 14816
mp 9211 3976 14817
intro 14818
dne 14819
mp 6548 14814 14820
intro 14821
mp 9212 14822 3976
mp 9455 3976 14823
intro 14824
gen 14825
mp 9214 3976 14826
intro 14827
dne 14828
mp 9397 3976 14829
intro 14830
gen 14831
mp 9217 9339 14832
intro 14833
dne 14834
intro 14835
mp 9041 3976 3976
intro 14837
intro 14838
mp 9043 3976 14839
intro 14840
dne 14841
mp 9041 14836 14842
intro 14843
mp 9043 3976 8909
intro 14845
dne 14846
mp 3221 14844 14847
intro 14848
mp 9044 14849 3976
mp 9188 3976 14850
intro 14851
gen 14852
mp 9046 3976 14853
intro 14854
dne 14855
mp 9134 3976 14856
intro 14857
gen 14858
mp 9049 3976 14859
intro 14860
dne 14861
mp 9093 3976 14862
intro 14863
gen 14864
mp 9052 3976 14865
intro 14866
dne 14867
intro 14868
mp 3613 3976 3976
intro 14870
intro 14871
mp 3615 3976 14872
intro 14873
dne 14874
mp 3613 14869 14875
intro 14876
mp 3615 3976 8909
intro 14878
dne 14879
mp 3221 14877 14880
intro 14881
mp 3616 14882 3976
mp 9024 3976 14883
intro 14884
gen 14885
mp 3618 3976 14886
intro 14887
dne 14888
mp 8995 3976 14889
intro 14890
gen 14891
mp 3621 3976 14892
intro 14893
dne 14894
mp 8966 3976 14895
intro 14896
gen 14897
mp 3624 3976 14898
intro 14899
dne 14900
intro 14901
intro 14902
gen 14903
gen 14904
gen 14905
gen 14906
mp 3674 3976 14907
= 5 168
= 17 222
= 112 561
imp 4464 14911
= 364 0
= 1265 4946
imp 14914 89
all 14915
imp 14916 89
+ 4951 512
= 364 14918
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
imp 14917 14923
imp 14924 89
imp 14925 89
imp 4944 14926
imp 14927 89
imp 14928 89
imp 4929 14929
imp 14930 89
imp 14931 89
imp 423 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
imp 14913 14937
imp 4467 14938
all 14939
= 512 193
imp 1395 5027
imp 14942 89
imp 14943 89
all 14944
imp 14945 89
= 3749 5007
imp 14947 89
all 14948
imp 14949 89
+ 5012 690
= 519 14951
imp 14952 89
all 14953
imp 14954 89
imp 14955 89
imp 14950 14956
imp 14957 89
imp 14958 89
imp 5056 14959
imp 14960 89
imp 14961 89
imp 5044 14962
imp 14963 89
imp 14964 89
imp 1395 14965
imp 14966 89
imp 14967 89
all 14968
imp 14969 89
imp 14970 89
imp 14946 14971
imp 14972 89
imp 14973 89
all 14974
imp 14975 89
imp 14941 14976
imp 4533 14977
all 14978
all 14979
imp 14980 89
imp 14940 14981
imp 14982 89
imp 14983 89
imp 14912 14984
= 7 6
imp 14986 89
all 14987
imp 14988 89
= 169 168
imp 14990 89
all 14991
imp 14992 89
* 849 17
s 14994
* 14995 112
s 14996
= 216 14997
imp 14998 89
all 14999
imp 15000 89
* 1 14997
+ 15002 0
= 127 15003
imp 15004 89
all 15005
imp 15006 89
imp 15007 89
imp 15001 15008
imp 15009 89
+ 14994 51
s 15011
* 15012 112
s 15013
= 1265 15014
imp 15015 89
all 15016
imp 15017 89
* 1 15014
+ 15019 512
= 127 15020
imp 15021 89
all 15022
imp 15023 89
imp 15024 89
imp 15018 15025
imp 15026 89
+ 14994 848
s 15028
* 15029 112
s 15030
= 7 15031
imp 15032 89
all 15033
imp 15034 89
* 1 15031
+ 15036 5
= 127 15037
imp 15038 89
all 15039
imp 15040 89
imp 15041 89
imp 15035 15042
imp 15043 89
imp 15044 89
imp 15027 15045
imp 15046 89
imp 15047 89
imp 15010 15048
imp 15049 89
= 1 563
imp 4464 15051
= 512 0
= 7 127
imp 15054 89
all 15055
imp 15056 89
imp 15057 5204
imp 15058 89
imp 15059 89
all 15060
imp 15061 89
imp 15053 15062
imp 4467 15063
all 15064
= 519 193
imp 1667 5227
imp 15067 89
imp 15068 89
all 15069
imp 15070 89
imp 1667 5263
imp 15072 89
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
imp 15071 15077
imp 15078 89
imp 15079 89
all 15080
imp 15081 89
imp 15066 15082
imp 4533 15083
all 15084
all 15085
imp 15086 89
imp 15065 15087
imp 15088 89
imp 15089 89
imp 15052 15090
imp 15091 89
imp 15050 15092
imp 14993 15093
= 216 8367
imp 15095 89
all 15096
imp 15097 89
+ 8372 0
= 364 15099
imp 15100 89
all 15101
imp 15102 89
imp 15103 89
imp 15098 15104
imp 15105 89
= 169 8382
imp 15107 89
all 15108
imp 15109 89
+ 8387 17
= 364 15111
imp 15112 89
all 15113
imp 15114 89
imp 15115 89
imp 15110 15116
imp 15117 89
= 7 8397
imp 15119 89
all 15120
imp 15121 89
+ 8402 5
= 364 15123
imp 15124 89
all 15125
imp 15126 89
imp 15127 89
imp 15122 15128
imp 15129 89
imp 15130 89
imp 15118 15131
imp 15132 89
imp 15133 89
imp 15106 15134
imp 15135 89
imp 1395 5392
imp 15137 89
imp 15138 89
all 15139
imp 15140 89
imp 1660 15141
imp 4467 15142
all 15143
= 7 519
imp 15145 89
all 15146
imp 15147 89
= 216 1591
imp 15149 89
all 15150
imp 15151 89
+ 1596 0
= 739 15153
imp 15154 89
all 15155
imp 15156 89
imp 15157 89
imp 15152 15158
imp 15159 89
imp 15160 1638
imp 15161 89
imp 15162 89
imp 15148 15163
imp 15164 89
imp 15165 89
all 15166
imp 15167 89
imp 15148 5451
imp 15169 89
imp 15170 89
all 15171
imp 15172 89
imp 15173 89
imp 15168 15174
imp 15175 89
imp 15176 89
all 15177
imp 15178 89
imp 1663 15179
imp 4533 15180
all 15181
all 15182
imp 15183 89
imp 15144 15184
imp 15185 89
imp 15186 89
imp 5161 15187
imp 15188 89
imp 15136 15189
imp 8303 15190
all 15191
imp 8420 3565
all 15193
all 15194
spec 3220 1 3976
spec 15195 0 15196
spec 15192 127 15197
spec 15094 112 15198
spec 92 193 3976
mp 14989 15199 15200
mp 3308 15201 3976
mp 14912 3976 3976
intro 15203
intro 15204
mp 14985 15202 15205
intro 15206
dne 15207
refl 0
law 15209
mp 4464 15208 15210
intro 15211
mp 3308 3976 3976
intro 15213
intro 15214
mp 3310 3976 15215
intro 15216
dne 15217
mp 3308 15212 15218
intro 15219
mp 3310 3976 8909
intro 15221
dne 15222
mp 3221 15220 15223
intro 15224
mp 3311 15225 3976
mp 14911 3976 15226
intro 15227
gen 15228
mp 3313 3976 15229
intro 15230
dne 15231
mp 14910 3976 15232
intro 15233
gen 15234
mp 3316 3976 15235
intro 15236
dne 15237
mp 14909 3976 15238
intro 15239
gen 15240
mp 3319 3976 15241
intro 15242
dne 15243
intro 15244
gen 15245
gen 15246
mp 3323 3976 15247
imp 3390 3533
imp 15249 89
imp 15250 89
imp 3236 15251
imp 15252 89
imp 15253 89
imp 3221 15254
imp 15255 89
imp 15256 89
all 15257
imp 15258 89
imp 15259 89
all 15260
imp 15261 89
imp 15262 89
all 15263
imp 15264 89
imp 3390 6253
imp 15266 89
imp 15267 89
imp 3508 15268
imp 15269 89
imp 15270 89
imp 3221 15271
imp 15272 89
imp 15273 89
all 15274
imp 15275 89
imp 15276 89
all 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
imp 3221 6757
imp 15283 89
imp 15284 89
all 15285
imp 15286 89
imp 15287 89
all 15288
imp 15289 89
imp 15290 89
all 15291
imp 15292 89
= 1265 4474
imp 15294 89
all 15295
imp 15296 89
+ 4479 512
= 127 15298
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
imp 15297 15303
imp 15304 89
= 1019 4504
imp 15306 89
all 15307
imp 15308 89
+ 4509 364
= 127 15310
imp 15311 89
all 15312
imp 15313 89
imp 15314 89
imp 15309 15315
imp 15316 89
imp 15317 89
imp 4502 15318
imp 15319 89
imp 15320 89
imp 15305 15321
imp 15322 89
imp 15323 89
imp 379 15324
imp 15325 89
imp 15326 89
all 15327
= 561 561
= 563 193
imp 4464 14937
imp 15330 15331
all 15332
= 1264 6
= 6474 4977
imp 15335 89
all 15336
imp 15337 89
+ 4982 6472
= 519 15339
imp 15340 89
all 15341
imp 15342 89
imp 15343 89
imp 15338 15344
imp 15345 89
imp 15346 5024
imp 15347 89
imp 15348 89
imp 1395 15349
imp 15350 89
imp 15351 89
all 15352
imp 15353 89
imp 15354 14971
imp 15355 89
imp 15356 89
all 15357
imp 15358 89
imp 4467 15359
imp 15334 15360
all 15361
all 15362
imp 15363 89
imp 15333 15364
= 561 0
= 112 51
imp 15366 15367
imp 15365 89
imp 15369 89
imp 15368 15370
= 3412 14997
imp 15372 89
all 15373
imp 15374 89
+ 15002 1264
= 127 15376
imp 15377 89
all 15378
imp 15379 89
imp 15380 89
imp 15375 15381
imp 15382 89
= 216 15014
imp 15384 89
all 15385
imp 15386 89
+ 15019 0
= 127 15388
imp 15389 89
all 15390
imp 15391 89
imp 15392 89
imp 15387 15393
imp 15394 89
imp 15395 15045
imp 15396 89
imp 15397 89
imp 15383 15398
imp 15399 89
= 563 0
imp 15401 6982
= 1264 193
imp 4464 15062
imp 15403 15404
all 15405
= 1725 6
= 6704 1460
imp 15408 89
all 15409
imp 15410 89
+ 1465 6702
= 690 15412
imp 15413 89
all 15414
imp 15415 89
imp 15416 89
imp 15411 15417
imp 15418 89
imp 15419 1507
imp 15420 89
imp 15421 89
imp 1667 15422
imp 15423 89
imp 15424 89
all 15425
imp 15426 89
imp 15427 15077
imp 15428 89
imp 15429 89
all 15430
imp 15431 89
imp 4467 15432
imp 15407 15433
all 15434
all 15435
imp 15436 89
imp 15406 15437
imp 15438 89
imp 15439 89
imp 15402 15440
imp 15441 89
imp 15400 15442
imp 14993 15443
= 3455 8367
imp 15445 89
all 15446
imp 15447 89
+ 8372 1725
= 364 15449
imp 15450 89
all 15451
imp 15452 89
imp 15453 89
imp 15448 15454
imp 15455 89
imp 15456 15134
imp 15457 89
imp 6763 1661
imp 6766 15142
all 15460
= 6805 1591
imp 15462 89
all 15463
imp 15464 89
+ 1596 6803
= 739 15466
imp 15467 89
all 15468
imp 15469 89
imp 15470 89
imp 15465 15471
imp 15472 89
imp 15473 1638
imp 15474 89
imp 15475 89
imp 15148 15476
imp 15477 89
imp 15478 89
all 15479
imp 15480 89
imp 15481 15174
imp 15482 89
imp 15483 89
all 15484
imp 15485 89
imp 1663 15486
imp 6798 15487
all 15488
all 15489
imp 15490 89
imp 15461 15491
imp 15492 89
imp 15493 89
imp 15459 15494
imp 15495 89
imp 15458 15496
imp 8303 15497
all 15498
spec 15195 561 15196
spec 15499 0 15500
spec 15444 112 15501
mp 14989 15502 15200
mp 3354 15503 3976
mp 15369 3976 3976
intro 15505
intro 15506
mp 15371 15504 15507
intro 15508
dne 15509
mp 15333 3976 3976
intro 15511
intro 15512
mp 15365 15510 15513
intro 15514
dne 15515
spec 15332 127 15516
refl 561
law 15518
mp 15329 15517 15519
mp 4464 15520 15210
= 6717 3223
imp 15522 89
all 15523
imp 15524 89
+ 3228 739
= 112 15526
imp 15527 89
all 15528
imp 15529 89
imp 15530 89
imp 15525 15531
imp 15532 89
imp 3390 6684
imp 15534 89
imp 15535 89
imp 15533 15536
imp 15537 89
imp 15538 89
imp 3221 15539
imp 15540 89
imp 15541 89
all 15542
imp 15543 89
imp 15544 89
all 15545
imp 15546 89
imp 15547 89
all 15548
imp 15549 89
= 7 168
imp 15551 89
all 15552
imp 15553 89
= 562 1264
imp 15555 89
all 15556
imp 15557 89
imp 15558 2753
all 15559
all 15560
all 15561
all 15562
* 14995 127
s 15564
= 1726 15565
imp 15566 89
all 15567
imp 15568 89
* 1 15565
+ 15570 519
= 364 15571
imp 15572 89
all 15573
imp 15574 89
imp 15575 89
imp 15569 15576
imp 15577 89
* 15012 127
s 15579
= 1680 15580
imp 15581 89
all 15582
imp 15583 89
* 1 15580
+ 15585 51
= 364 15586
imp 15587 89
all 15588
imp 15589 89
imp 15590 89
imp 15584 15591
imp 15592 89
* 15029 127
s 15594
= 7 15595
imp 15596 89
all 15597
imp 15598 89
* 1 15595
+ 15600 5
= 364 15601
imp 15602 89
all 15603
imp 15604 89
imp 15605 89
imp 15599 15606
imp 15607 89
imp 15608 89
imp 15593 15609
imp 15610 89
imp 15611 89
imp 15578 15612
imp 15613 89
imp 9036 3393
imp 15615 89
imp 15616 89
imp 3221 15617
imp 15618 89
imp 15619 89
all 15620
imp 15621 89
imp 15622 89
all 15623
imp 15624 89
imp 15625 89
all 15626
imp 15627 89
imp 15614 15628
imp 586 15629
imp 6925 15630
= 665 561
imp 15632 89
all 15633
imp 15634 89
* 8304 364
s 15636
= 3749 15637
imp 15638 89
all 15639
imp 15640 89
* 1 15637
+ 15642 690
= 512 15643
imp 15644 89
all 15645
imp 15646 89
imp 15647 89
imp 15641 15648
imp 15649 89
* 8321 364
s 15651
= 169 15652
imp 15653 89
all 15654
imp 15655 89
* 1 15652
+ 15657 17
= 512 15658
imp 15659 89
all 15660
imp 15661 89
imp 15662 89
imp 15656 15663
imp 15664 89
* 8338 364
s 15666
= 7 15667
imp 15668 89
all 15669
imp 15670 89
* 1 15667
+ 15672 5
= 512 15673
imp 15674 89
all 15675
imp 15676 89
imp 15677 89
imp 15671 15678
imp 15679 89
imp 15680 89
imp 15665 15681
imp 15682 89
imp 15683 89
imp 15650 15684
imp 15685 89
= 9367 3223
imp 15687 89
all 15688
imp 15689 89
+ 3228 861
= 112 15691
imp 15692 89
all 15693
imp 15694 89
imp 15695 89
imp 15690 15696
imp 15697 89
imp 15698 3270
imp 15699 89
imp 15700 89
imp 3221 15701
imp 15702 89
imp 15703 89
all 15704
imp 15705 89
imp 15706 89
all 15707
imp 15708 89
imp 15709 89
all 15710
imp 15711 89
imp 15686 15712
imp 15635 15713
imp 2971 15714
all 15715
imp 567 3285
imp 7071 15717
all 15718
all 15719
imp 2718 3284
imp 15558 15721
imp 7209 15722
all 15723
all 15724
all 15725
imp 2987 7542
all 15727
all 15728
all 15729
all 15730
imp 935 3284
imp 878 15732
imp 15731 15733
all 15734
all 15735
all 15736
all 15737
= 2050 2995
imp 15739 89
all 15740
imp 15741 89
imp 15742 89
imp 2993 15743
imp 15744 89
= 2050 3010
imp 15746 89
all 15747
imp 15748 89
imp 15749 89
imp 3008 15750
imp 15751 89
= 2050 3025
imp 15753 89
all 15754
imp 15755 89
imp 15756 89
imp 3023 15757
imp 15758 89
imp 15759 89
imp 15752 15760
imp 15761 89
imp 15762 89
imp 15745 15763
imp 15764 89
= 2535 3043
imp 15766 89
all 15767
imp 15768 89
imp 15769 89
imp 3042 15770
imp 15771 89
= 2535 3055
imp 15773 89
all 15774
imp 15775 89
imp 15776 89
imp 3054 15777
imp 15778 89
= 2535 3067
imp 15780 89
all 15781
imp 15782 89
imp 15783 89
imp 3066 15784
imp 15785 89
imp 15786 89
imp 15779 15787
imp 15788 89
imp 15789 89
imp 15772 15790
imp 15791 89
imp 15792 89
imp 1667 15793
imp 15794 89
imp 15795 89
all 15796
imp 15797 89
imp 1660 15798
imp 1663 15799
all 15800
= 7665 3097
imp 15802 89
all 15803
imp 15804 89
imp 15805 89
imp 3095 15806
imp 15807 89
= 7665 3112
imp 15809 89
all 15810
imp 15811 89
imp 15812 89
imp 3110 15813
imp 15814 89
= 7665 3127
imp 15816 89
all 15817
imp 15818 89
imp 15819 89
imp 3125 15820
imp 15821 89
imp 15822 89
imp 15815 15823
imp 15824 89
imp 15825 89
imp 15808 15826
imp 15827 89
imp 15828 89
imp 1724 15829
imp 15830 89
imp 15831 89
all 15832
imp 15833 89
= 7665 3151
imp 15835 89
all 15836
imp 15837 89
imp 15838 89
imp 3150 15839
imp 15840 89
= 7665 3163
imp 15842 89
all 15843
imp 15844 89
imp 15845 89
imp 3162 15846
imp 15847 89
= 7665 3175
imp 15849 89
all 15850
imp 15851 89
imp 15852 89
imp 3174 15853
imp 15854 89
imp 15855 89
imp 15848 15856
imp 15857 89
imp 15858 89
imp 15841 15859
imp 15860 89
imp 15861 89
imp 1724 15862
imp 15863 89
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
imp 15834 15868
imp 15869 89
imp 15870 89
all 15871
imp 15872 89
imp 1663 15873
imp 1720 15874
all 15875
all 15876
imp 15877 89
imp 15801 15878
imp 15879 89
imp 15880 89
imp 1662 15881
imp 15882 89
imp 15765 15883
imp 2987 15884
all 15885
all 15886
all 15887
all 15888
= 798 943
imp 15890 89
all 15891
imp 15892 89
imp 15893 89
imp 941 15894
imp 15895 89
= 798 958
imp 15897 89
all 15898
imp 15899 89
imp 15900 89
imp 956 15901
imp 15902 89
= 798 973
imp 15904 89
all 15905
imp 15906 89
imp 15907 89
imp 971 15908
imp 15909 89
imp 15910 89
imp 15903 15911
imp 15912 89
imp 15913 89
imp 15896 15914
imp 15915 89
imp 15916 3284
imp 878 15917
imp 15889 15918
all 15919
all 15920
all 15921
all 15922
all 15923
spec 3293 112 3976
spec 15924 17 15925
spec 15738 6 15926
spec 15726 1 15927
spec 15720 364 15928
spec 15716 51 15929
spec 15631 127 15930
mp 15563 15931 3976
= 25 168
imp 15933 89
all 15934
imp 15935 89
imp 121 186
imp 756 15937
= 665 5
imp 15939 89
all 15940
imp 15941 89
imp 108 15942
imp 787 15943
all 15944
spec 125 193 3976
spec 15945 5 15946
spec 15938 6 15947
mp 379 15948 3976
spec 102 5 3976
mp 15936 15949 15950
mp 15554 15932 15951
mp 15323 15952 3976
intro 15953
mp 15323 3976 3976
intro 15955
intro 15956
mp 15325 3976 15957
intro 15958
dne 15959
mp 15323 15954 15960
intro 15961
mp 379 3976 3976
intro 15963
intro 15964
mp 15325 3976 15965
intro 15966
dne 15967
mp 379 15962 15968
intro 15969
mp 15326 15970 3976
mp 15550 3976 15971
intro 15972
gen 15973
mp 15328 15521 15974
intro 15975
dne 15976
intro 15977
mp 3354 3976 3976
intro 15979
intro 15980
mp 3356 3976 15981
intro 15982
dne 15983
mp 3354 15978 15984
intro 15985
mp 3356 3976 8909
intro 15987
dne 15988
mp 3221 15986 15989
intro 15990
mp 3357 15991 3976
mp 15293 3976 15992
intro 15993
gen 15994
mp 3359 3976 15995
intro 15996
dne 15997
mp 15282 3976 15998
intro 15999
gen 16000
mp 3362 3976 16001
intro 16002
dne 16003
mp 15265 3976 16004
intro 16005
gen 16006
mp 3365 3976 16007
intro 16008
dne 16009
intro 16010
gen 16011
gen 16012
mp 3410 3976 16013
imp 6284 3790
imp 16015 89
imp 16016 89
imp 3221 16017
imp 16018 89
imp 16019 89
all 16020
imp 16021 89
imp 16022 89
all 16023
imp 16024 89
imp 16025 89
all 16026
imp 16027 89
imp 3520 6253
imp 16029 89
imp 16030 89
imp 3761 16031
imp 16032 89
imp 16033 89
imp 3221 16034
imp 16035 89
imp 16036 89
all 16037
imp 16038 89
imp 16039 89
all 16040
imp 16041 89
imp 16042 89
all 16043
imp 16044 89
imp 16045 89
imp 16028 16046
imp 16047 89
imp 16048 89
all 16049
imp 16050 89
imp 6671 3850
imp 16052 89
imp 16053 89
imp 3221 16054
imp 16055 89
imp 16056 89
all 16057
imp 16058 89
imp 16059 89
all 16060
imp 16061 89
imp 16062 89
all 16063
imp 16064 89
imp 3520 6297
imp 16066 89
imp 16067 89
imp 15533 16068
imp 16069 89
imp 16070 89
imp 3221 16071
imp 16072 89
imp 16073 89
all 16074
imp 16075 89
imp 16076 89
all 16077
imp 16078 89
imp 16079 89
all 16080
imp 16081 89
imp 16082 89
imp 16065 16083
imp 16084 89
imp 16085 89
all 16086
imp 16087 89
= 6717 3238
imp 16089 89
all 16090
imp 16091 89
+ 3243 739
= 112 16093
imp 16094 89
all 16095
imp 16096 89
imp 16097 89
imp 16092 16098
imp 16099 89
imp 16100 3267
imp 16101 89
imp 16102 89
imp 6716 16103
imp 16104 89
imp 16105 89
imp 3221 16106
imp 16107 89
imp 16108 89
all 16109
imp 16110 89
imp 16111 89
all 16112
imp 16113 89
imp 16114 89
all 16115
imp 16116 89
imp 3520 6684
imp 16118 89
imp 16119 89
imp 9036 16120
imp 16121 89
imp 16122 89
imp 3221 16123
imp 16124 89
imp 16125 89
all 16126
imp 16127 89
imp 16128 89
all 16129
imp 16130 89
imp 16131 89
all 16132
imp 16133 89
imp 16134 89
imp 16117 16135
imp 16136 89
imp 16137 89
all 16138
imp 16139 89
= 6272 4916
imp 16141 89
all 16142
imp 16143 89
+ 4921 2962
= 364 16145
imp 16146 89
all 16147
imp 16148 89
imp 16149 89
imp 16144 16150
imp 16151 89
= 1726 4931
imp 16153 89
all 16154
imp 16155 89
+ 4936 519
= 364 16157
imp 16158 89
all 16159
imp 16160 89
imp 16161 89
imp 16156 16162
imp 16163 89
= 169 4946
imp 16165 89
all 16166
imp 16167 89
+ 4951 17
= 364 16169
imp 16170 89
all 16171
imp 16172 89
imp 16173 89
imp 16168 16174
imp 16175 89
imp 16176 89
imp 16164 16177
imp 16178 89
imp 16179 89
imp 16152 16180
imp 16181 89
imp 16182 89
imp 423 16183
imp 16184 89
imp 16185 89
all 16186
imp 16187 89
= 3749 4916
imp 16189 89
all 16190
imp 16191 89
+ 4921 690
= 364 16193
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
imp 16192 16198
imp 16199 89
= 169 4931
imp 16201 89
all 16202
imp 16203 89
+ 4936 17
= 364 16205
imp 16206 89
all 16207
imp 16208 89
imp 16209 89
imp 16204 16210
imp 16211 89
imp 16212 14926
imp 16213 89
imp 16214 89
imp 16200 16215
imp 16216 89
imp 16217 89
imp 423 16218
imp 16219 89
imp 16220 89
all 16221
imp 16222 89
imp 16223 89
imp 16188 16224
imp 16225 89
imp 16226 89
all 16227
= 563 563
= 1264 1264
= 6474 4536
imp 16231 89
all 16232
imp 16233 89
+ 4541 6472
= 512 16235
imp 16236 89
all 16237
imp 16238 89
imp 16239 89
imp 16234 16240
imp 16241 89
imp 16242 4583
imp 16243 89
imp 16244 89
imp 15057 16245
imp 16246 89
imp 16247 89
all 16248
imp 16249 89
= 6717 4536
imp 16251 89
all 16252
imp 16253 89
+ 4541 739
= 512 16255
imp 16256 89
all 16257
imp 16258 89
imp 16259 89
imp 16254 16260
imp 16261 89
= 1726 4566
imp 16263 89
all 16264
imp 16265 89
+ 4571 519
= 512 16267
imp 16268 89
all 16269
imp 16270 89
imp 16271 89
imp 16266 16272
imp 16273 89
imp 16274 89
imp 4615 16275
imp 16276 89
imp 16277 89
imp 16262 16278
imp 16279 89
imp 16280 89
imp 15057 16281
imp 16282 89
imp 16283 89
all 16284
imp 16285 89
imp 16286 89
imp 16250 16287
imp 16288 89
imp 16289 89
all 16290
imp 16291 89
imp 15330 16292
imp 16230 16293
= 6704 4977
imp 16295 89
all 16296
imp 16297 89
+ 4982 6702
= 519 16299
imp 16300 89
all 16301
imp 16302 89
imp 16303 89
imp 16298 16304
imp 16305 89
imp 16306 5024
imp 16307 89
imp 16308 89
imp 1395 16309
imp 16310 89
imp 16311 89
all 16312
imp 16313 89
imp 16314 14971
imp 16315 89
imp 16316 89
all 16317
imp 16318 89
imp 15403 16319
imp 15407 16320
all 16321
imp 15401 14937
imp 15403 16323
all 16324
all 16322
imp 16326 89
imp 16325 16327
= 112 3573
imp 15401 16329
imp 16328 89
imp 16331 89
imp 16330 16332
= 3455 14997
imp 16334 89
all 16335
imp 16336 89
+ 15002 1725
= 127 16338
imp 16339 89
all 16340
imp 16341 89
imp 16342 89
imp 16337 16343
imp 16344 89
= 3412 15014
imp 16346 89
all 16347
imp 16348 89
+ 15019 1264
= 127 16350
imp 16351 89
all 16352
imp 16353 89
imp 16354 89
imp 16349 16355
imp 16356 89
imp 16357 15045
imp 16358 89
imp 16359 89
imp 16345 16360
imp 16361 89
= 1 3324
imp 6763 16363
imp 6763 15062
imp 6766 16365
all 16366
= 6805 1460
imp 16368 89
all 16369
imp 16370 89
+ 1465 6803
= 690 16372
imp 16373 89
all 16374
imp 16375 89
imp 16376 89
imp 16371 16377
imp 16378 89
imp 16379 1507
imp 16380 89
imp 16381 89
imp 1667 16382
imp 16383 89
imp 16384 89
all 16385
imp 16386 89
imp 16387 15077
imp 16388 89
imp 16389 89
all 16390
imp 16391 89
imp 6766 16392
imp 6798 16393
all 16394
all 16395
imp 16396 89
imp 16367 16397
imp 16398 89
imp 16399 89
imp 16364 16400
imp 16401 89
imp 16362 16402
imp 14993 16403
= 6272 8367
imp 16405 89
all 16406
imp 16407 89
+ 8372 2962
= 364 16409
imp 16410 89
all 16411
imp 16412 89
imp 16413 89
imp 16408 16414
imp 16415 89
imp 16416 15134
imp 16417 89
imp 6981 1661
imp 6984 15142
all 16420
= 7004 1591
imp 16422 89
all 16423
imp 16424 89
+ 1596 7002
= 739 16426
imp 16427 89
all 16428
imp 16429 89
imp 16430 89
imp 16425 16431
imp 16432 89
imp 16433 1638
imp 16434 89
imp 16435 89
imp 15148 16436
imp 16437 89
imp 16438 89
all 16439
imp 16440 89
imp 16441 15174
imp 16442 89
imp 16443 89
all 16444
imp 16445 89
imp 1663 16446
imp 6997 16447
all 16448
all 16449
imp 16450 89
imp 16421 16451
imp 16452 89
imp 16453 89
imp 16419 16454
imp 16455 89
imp 16418 16456
imp 8303 16457
all 16458
spec 15195 563 15196
spec 16459 561 16460
spec 16404 112 16461
mp 14989 16462 15200
mp 3441 16463 3976
mp 16331 3976 3976
intro 16465
intro 16466
mp 16333 16464 16467
intro 16468
dne 16469
mp 16326 3976 3976
intro 16471
intro 16472
mp 16328 16470 16473
intro 16474
dne 16475
spec 16322 364 16476
spec 16294 127 16477
refl 563
law 16479
mp 16229 16478 16480
mp 15329 16481 15519
= 6826 3238
imp 16483 89
all 16484
imp 16485 89
+ 3243 798
= 112 16487
imp 16488 89
all 16489
imp 16490 89
imp 16491 89
imp 16486 16492
imp 16493 89
imp 16494 3267
imp 16495 89
imp 16496 89
imp 9064 16497
imp 16498 89
imp 16499 89
imp 3221 16500
imp 16501 89
imp 16502 89
all 16503
imp 16504 89
imp 16505 89
all 16506
imp 16507 89
imp 16508 89
all 16509
imp 16510 89
imp 3520 6730
imp 16512 89
imp 16513 89
imp 15698 16514
imp 16515 89
imp 16516 89
imp 3221 16517
imp 16518 89
imp 16519 89
all 16520
imp 16521 89
imp 16522 89
all 16523
imp 16524 89
imp 16525 89
all 16526
imp 16527 89
imp 16528 89
imp 16511 16529
imp 16530 89
imp 16531 89
all 16532
imp 16533 89
spec 16532 1 3976
imp 16494 3533
imp 16536 89
imp 16537 89
imp 9064 16538
imp 16539 89
imp 16540 89
imp 3221 16541
imp 16542 89
imp 16543 89
all 16544
imp 16545 89
imp 16546 89
all 16547
imp 16548 89
imp 16549 89
all 16550
imp 16551 89
= 169 561
imp 16553 89
all 16554
imp 16555 89
* 14995 364
s 16557
= 6474 16558
imp 16559 89
all 16560
imp 16561 89
* 1 16558
+ 16563 6472
= 512 16564
imp 16565 89
all 16566
imp 16567 89
imp 16568 89
imp 16562 16569
imp 16570 89
* 15012 364
s 16572
= 3749 16573
imp 16574 89
all 16575
imp 16576 89
* 1 16573
+ 16578 690
= 512 16579
imp 16580 89
all 16581
imp 16582 89
imp 16583 89
imp 16577 16584
imp 16585 89
* 15029 364
s 16587
= 7 16588
imp 16589 89
all 16590
imp 16591 89
* 1 16588
+ 16593 5
= 512 16594
imp 16595 89
all 16596
imp 16597 89
imp 16598 89
imp 16592 16599
imp 16600 89
imp 16601 89
imp 16586 16602
imp 16603 89
imp 16604 89
imp 16571 16605
imp 16606 89
= 9367 3238
imp 16608 89
all 16609
imp 16610 89
+ 3243 861
= 112 16612
imp 16613 89
all 16614
imp 16615 89
imp 16616 89
imp 16611 16617
imp 16618 89
imp 16619 3267
imp 16620 89
imp 16621 89
imp 9105 16622
imp 16623 89
imp 16624 89
imp 3221 16625
imp 16626 89
imp 16627 89
all 16628
imp 16629 89
imp 16630 89
all 16631
imp 16632 89
imp 16633 89
all 16634
imp 16635 89
imp 16607 16636
imp 16556 16637
imp 2971 16638
= 665 563
imp 16640 89
all 16641
imp 16642 89
* 8304 512
s 16644
= 6704 16645
imp 16646 89
all 16647
imp 16648 89
* 1 16645
+ 16650 6702
= 519 16651
imp 16652 89
all 16653
imp 16654 89
imp 16655 89
imp 16649 16656
imp 16657 89
* 8321 512
s 16659
= 169 16660
imp 16661 89
all 16662
imp 16663 89
* 1 16660
+ 16665 17
= 519 16666
imp 16667 89
all 16668
imp 16669 89
imp 16670 89
imp 16664 16671
imp 16672 89
* 8338 512
s 16674
= 7 16675
imp 16676 89
all 16677
imp 16678 89
* 1 16675
+ 16680 5
= 519 16681
imp 16682 89
all 16683
imp 16684 89
imp 16685 89
imp 16679 16686
imp 16687 89
imp 16688 89
imp 16673 16689
imp 16690 89
imp 16691 89
imp 16658 16692
imp 16693 89
imp 9146 3270
imp 16695 89
imp 16696 89
imp 3221 16697
imp 16698 89
imp 16699 89
all 16700
imp 16701 89
imp 16702 89
all 16703
imp 16704 89
imp 16705 89
all 16706
imp 16707 89
imp 16694 16708
imp 16643 16709
imp 7071 16710
all 16711
imp 6920 15732
imp 13527 16713
all 16714
all 16715
all 16716
imp 2987 7781
all 16718
all 16719
all 16720
all 16721
imp 1179 3284
imp 878 16723
imp 16722 16724
all 16725
all 16726
all 16727
all 16728
= 2528 2995
imp 16730 89
all 16731
imp 16732 89
imp 16733 89
imp 2993 16734
imp 16735 89
= 2528 3010
imp 16737 89
all 16738
imp 16739 89
imp 16740 89
imp 3008 16741
imp 16742 89
= 2528 3025
imp 16744 89
all 16745
imp 16746 89
imp 16747 89
imp 3023 16748
imp 16749 89
imp 16750 89
imp 16743 16751
imp 16752 89
imp 16753 89
imp 16736 16754
imp 16755 89
= 7426 3043
imp 16757 89
all 16758
imp 16759 89
imp 16760 89
imp 3042 16761
imp 16762 89
= 7426 3055
imp 16764 89
all 16765
imp 16766 89
imp 16767 89
imp 3054 16768
imp 16769 89
= 7426 3067
imp 16771 89
all 16772
imp 16773 89
imp 16774 89
imp 3066 16775
imp 16776 89
imp 16777 89
imp 16770 16778
imp 16779 89
imp 16780 89
imp 16763 16781
imp 16782 89
imp 16783 89
imp 1667 16784
imp 16785 89
imp 16786 89
all 16787
imp 16788 89
imp 1660 16789
imp 1663 16790
all 16791
= 7920 3097
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
imp 3095 16797
imp 16798 89
= 7920 3112
imp 16800 89
all 16801
imp 16802 89
imp 16803 89
imp 3110 16804
imp 16805 89
= 7920 3127
imp 16807 89
all 16808
imp 16809 89
imp 16810 89
imp 3125 16811
imp 16812 89
imp 16813 89
imp 16806 16814
imp 16815 89
imp 16816 89
imp 16799 16817
imp 16818 89
imp 16819 89
imp 1724 16820
imp 16821 89
imp 16822 89
all 16823
imp 16824 89
= 7920 3151
imp 16826 89
all 16827
imp 16828 89
imp 16829 89
imp 3150 16830
imp 16831 89
= 7920 3163
imp 16833 89
all 16834
imp 16835 89
imp 16836 89
imp 3162 16837
imp 16838 89
= 7920 3175
imp 16840 89
all 16841
imp 16842 89
imp 16843 89
imp 3174 16844
imp 16845 89
imp 16846 89
imp 16839 16847
imp 16848 89
imp 16849 89
imp 16832 16850
imp 16851 89
imp 16852 89
imp 1724 16853
imp 16854 89
imp 16855 89
all 16856
imp 16857 89
imp 16858 89
imp 16825 16859
imp 16860 89
imp 16861 89
all 16862
imp 16863 89
imp 1663 16864
imp 1720 16865
all 16866
all 16867
imp 16868 89
imp 16792 16869
imp 16870 89
imp 16871 89
imp 1662 16872
imp 16873 89
imp 16756 16874
imp 2987 16875
all 16876
all 16877
all 16878
all 16879
= 861 943
imp 16881 89
all 16882
imp 16883 89
imp 16884 89
imp 941 16885
imp 16886 89
= 861 958
imp 16888 89
all 16889
imp 16890 89
imp 16891 89
imp 956 16892
imp 16893 89
= 861 973
imp 16895 89
all 16896
imp 16897 89
imp 16898 89
imp 971 16899
imp 16900 89
imp 16901 89
imp 16894 16902
imp 16903 89
imp 16904 89
imp 16887 16905
imp 16906 89
imp 16907 3284
imp 878 16908
imp 16880 16909
all 16910
all 16911
all 16912
all 16913
all 16914
spec 3293 127 3976
spec 16915 112 16916
spec 16729 168 16917
spec 16717 1 16918
spec 15725 1725 16919
spec 16712 512 16920
spec 16639 5 16921
mp 6925 16922 3976
= 113 222
imp 16924 89
all 16925
imp 16926 89
= 169 127
imp 16928 89
all 16929
imp 16930 89
imp 635 186
imp 16931 16932
spec 15945 17 15946
spec 16933 168 16934
mp 423 16935 3976
spec 102 17 3976
mp 16927 16936 16937
mp 226 16923 16938
mp 16182 16939 3976
intro 16940
mp 16182 3976 3976
intro 16942
intro 16943
mp 16184 3976 16944
intro 16945
dne 16946
mp 16182 16941 16947
intro 16948
mp 423 3976 3976
intro 16950
intro 16951
mp 16184 3976 16952
intro 16953
dne 16954
mp 423 16949 16955
intro 16956
mp 16185 16957 3976
mp 16552 3976 16958
intro 16959
gen 16960
mp 16187 3976 16961
intro 16962
dne 16963
mp 16117 3976 16964
imp 3251 6730
imp 16966 89
imp 16967 89
imp 15698 16968
imp 16969 89
imp 16970 89
imp 3221 16971
imp 16972 89
imp 16973 89
all 16974
imp 16975 89
imp 16976 89
all 16977
imp 16978 89
imp 16979 89
all 16980
imp 16981 89
= 6717 16558
imp 16983 89
all 16984
imp 16985 89
+ 16563 739
= 512 16987
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
imp 16986 16992
imp 16993 89
= 665 16573
imp 16995 89
all 16996
imp 16997 89
+ 16578 112
= 512 16999
imp 17000 89
all 17001
imp 17002 89
imp 17003 89
imp 16998 17004
imp 17005 89
imp 17006 16602
imp 17007 89
imp 17008 89
imp 16994 17009
imp 17010 89
= 9425 3223
imp 17012 89
all 17013
imp 17014 89
+ 3228 1098
= 112 17016
imp 17017 89
all 17018
imp 17019 89
imp 17020 89
imp 17015 17021
imp 17022 89
imp 17023 3482
imp 17024 89
imp 17025 89
imp 3221 17026
imp 17027 89
imp 17028 89
all 17029
imp 17030 89
imp 17031 89
all 17032
imp 17033 89
imp 17034 89
all 17035
imp 17036 89
imp 17011 17037
imp 16556 17038
imp 2971 17039
= 6826 16645
imp 17041 89
all 17042
imp 17043 89
+ 16650 798
= 519 17045
imp 17046 89
all 17047
imp 17048 89
imp 17049 89
imp 17044 17050
imp 17051 89
imp 17052 16692
imp 17053 89
= 9925 3223
imp 17055 89
all 17056
imp 17057 89
+ 3228 1733
= 112 17059
imp 17060 89
all 17061
imp 17062 89
imp 17063 89
imp 17058 17064
imp 17065 89
imp 17066 3270
imp 17067 89
imp 17068 89
imp 3221 17069
imp 17070 89
imp 17071 89
all 17072
imp 17073 89
imp 17074 89
all 17075
imp 17076 89
imp 17077 89
all 17078
imp 17079 89
imp 17054 17080
imp 16643 17081
imp 7071 17082
all 17083
spec 15725 519 16919
spec 17084 5 17085
spec 17040 364 17086
mp 6925 17087 3976
mp 226 17088 16938
mp 16217 17089 3976
intro 17090
mp 16217 3976 3976
intro 17092
intro 17093
mp 16219 3976 17094
intro 17095
dne 17096
mp 16217 17091 17097
intro 17098
mp 16219 3976 16952
intro 17100
dne 17101
mp 423 17099 17102
intro 17103
mp 16220 17104 3976
mp 16982 3976 17105
intro 17106
gen 17107
mp 16222 3976 17108
intro 17109
dne 17110
mp 16134 16965 17111
intro 17112
mp 16137 16535 17113
intro 17114
intro 17115
mp 16223 3976 3976
intro 17117
intro 17118
mp 16225 3976 17119
intro 17120
dne 17121
mp 16223 17116 17122
intro 17123
mp 16188 3976 3976
intro 17125
intro 17126
mp 16225 3976 17127
intro 17128
dne 17129
mp 16188 17124 17130
intro 17131
mp 16226 17132 3976
mp 16534 3976 17133
intro 17134
gen 17135
mp 16228 16482 17136
intro 17137
dne 17138
intro 17139
mp 3441 3976 3976
intro 17141
intro 17142
mp 3443 3976 17143
intro 17144
dne 17145
mp 3441 17140 17146
intro 17147
mp 3443 3976 8909
intro 17149
dne 17150
mp 3221 17148 17151
intro 17152
mp 3444 17153 3976
mp 16140 3976 17154
intro 17155
gen 17156
mp 3446 3976 17157
intro 17158
dne 17159
mp 16088 3976 17160
intro 17161
gen 17162
mp 3449 3976 17163
intro 17164
dne 17165
mp 16051 3976 17166
intro 17167
gen 17168
mp 3452 3976 17169
intro 17170
dne 17171
intro 17172
gen 17173
gen 17174
gen 17175
mp 3560 3976 17176
imp 3424 3270
imp 17178 89
imp 17179 89
imp 3221 17180
imp 17181 89
imp 17182 89
all 17183
imp 17184 89
imp 17185 89
all 17186
imp 17187 89
imp 17188 89
all 17189
imp 17190 89
imp 17191 89
all 17192
imp 17193 89
all 17194
imp 3678 17195
all 17196
imp 3320 89
all 17198
imp 17199 89
all 17200
ind 3678
spec 17198 193 3976
spec 3604 1 3976
mp 3604 17203 17204
intro 17205
gen 17206
mp 17201 17202 17207
imp 3453 89
all 17209
imp 17210 89
imp 17194 17211
all 17212
imp 3366 89
all 17214
imp 17215 89
ind 17194
imp 3407 89
all 17218
spec 3677 51 3976
imp 3424 3352
imp 17221 89
imp 17222 89
imp 3221 17223
imp 17224 89
imp 17225 89
all 17226
imp 17227 89
imp 17228 89
all 17229
imp 17230 89
imp 17231 89
all 17232
imp 17233 89
imp 17234 89
all 17235
imp 17236 89
spec 17235 1 3976
imp 3236 3393
imp 17239 89
imp 17240 89
imp 3221 17241
imp 17242 89
imp 17243 89
all 17244
imp 17245 89
imp 17246 89
all 17247
imp 17248 89
imp 17249 89
all 17250
imp 17251 89
imp 17252 17234
spec 3607 5 3976
spec 17253 1 17254
mp 3407 17255 3976
mp 3366 17238 17256
intro 17257
mp 17237 3976 17258
intro 17259
gen 17260
mp 17219 17220 17261
intro 17262
dne 17263
mp 17216 17217 17264
imp 3668 89
all 17266
imp 17267 89
imp 3639 89
all 17269
imp 3761 3270
imp 17271 89
imp 17272 89
imp 3221 17273
imp 17274 89
imp 17275 89
all 17276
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
spec 17287 1 3976
imp 8949 3267
imp 17289 89
imp 17290 89
imp 6284 17291
imp 17292 89
imp 17293 89
imp 3221 17294
imp 17295 89
imp 17296 89
all 17297
imp 17298 89
imp 17299 89
all 17300
imp 17301 89
imp 17302 89
all 17303
imp 17304 89
imp 17305 89
all 17306
imp 17307 89
spec 17306 1 3976
imp 3787 6253
imp 17310 89
imp 17311 89
imp 6284 17312
imp 17313 89
imp 17314 89
imp 3221 17315
imp 17316 89
imp 17317 89
all 17318
imp 17319 89
imp 17320 89
all 17321
imp 17322 89
imp 17323 89
all 17324
imp 17325 89
imp 3761 3482
imp 17327 89
imp 17328 89
imp 3221 17329
imp 17330 89
imp 17331 89
all 17332
imp 17333 89
imp 17334 89
all 17335
imp 17336 89
imp 17337 89
all 17338
imp 17339 89
imp 17340 17305
imp 17326 17341
imp 6671 3833
imp 17343 89
imp 17344 89
imp 3221 17345
imp 17346 89
imp 17347 89
all 17348
imp 17349 89
imp 17350 89
all 17351
imp 17352 89
imp 17353 89
all 17354
imp 17355 89
imp 15533 3270
imp 17357 89
imp 17358 89
imp 3221 17359
imp 17360 89
imp 17361 89
all 17362
imp 17363 89
imp 17364 89
all 17365
imp 17366 89
imp 17367 89
all 17368
imp 17369 89
imp 8978 3267
imp 17371 89
imp 17372 89
imp 6671 17373
imp 17374 89
imp 17375 89
imp 3221 17376
imp 17377 89
imp 17378 89
all 17379
imp 17380 89
imp 17381 89
all 17382
imp 17383 89
imp 17384 89
all 17385
imp 17386 89
imp 17370 17387
imp 17356 17388
all 17389
imp 6716 3611
imp 17391 89
imp 17392 89
imp 3221 17393
imp 17394 89
imp 17395 89
all 17396
imp 17397 89
imp 17398 89
all 17399
imp 17400 89
imp 17401 89
all 17402
imp 17403 89
imp 9036 3270
imp 17405 89
imp 17406 89
imp 3221 17407
imp 17408 89
imp 17409 89
all 17410
imp 17411 89
imp 17412 89
all 17413
imp 17414 89
imp 17415 89
all 17416
imp 17417 89
imp 6716 3654
imp 17419 89
imp 17420 89
imp 3221 17421
imp 17422 89
imp 17423 89
all 17424
imp 17425 89
imp 17426 89
all 17427
imp 17428 89
imp 17429 89
all 17430
imp 17431 89
imp 17418 17432
imp 17404 17433
all 17434
all 17435
spec 3673 112 3976
spec 17436 17 17437
spec 17390 5 17438
spec 17342 1 17439
mp 3625 17440 3976
mp 3639 17441 3976
mp 3668 17309 17442
intro 17443
mp 17308 3976 17444
intro 17445
gen 17446
mp 17270 17288 17447
intro 17448
dne 17449
mp 17268 3976 17450
intro 17451
gen 17452
mp 17193 3976 17453
intro 17454
dne 17455
intro 17456
gen 17457
mp 17213 17265 17458
intro 17459
gen 17460
mp 17197 17208 17461
mp 3679 3976 17462
imp 3496 104
imp 3625 17464
all 17465
all 17466
all 17467
imp 3712 17468
all 17469
imp 3306 3611
imp 17471 89
imp 17472 89
imp 3221 17473
imp 17474 89
imp 17475 89
all 17476
imp 17477 89
imp 17478 89
all 17479
imp 17480 89
imp 17481 89
all 17482
imp 17483 89
imp 3306 3482
imp 17485 89
imp 17486 89
imp 3221 17487
imp 17488 89
imp 17489 89
all 17490
imp 17491 89
imp 17492 89
all 17493
imp 17494 89
imp 17495 89
all 17496
imp 17497 89
imp 17498 104
imp 17484 17499
all 17500
all 17501
all 17502
ind 3712
= 17 1
= 1 5
imp 3306 3790
imp 17507 89
imp 17508 89
imp 3221 17509
imp 17510 89
imp 17511 89
all 17512
imp 17513 89
imp 17514 89
all 17515
imp 17516 89
imp 17517 89
all 17518
imp 17519 89
imp 17520 4912
spec 3322 17 3976
spec 17521 1 17522
mp 17498 17523 3976
refl 1
law 17525
subst 17506 1 168 17524 17526
spec 17521 5 17522
mp 17484 17528 3976
subst 17505 168 1 17527 17529
intro 17530
intro 17531
gen 17532
gen 17533
gen 17534
mp 17503 17504 17535
imp 3651 3533
imp 17537 89
imp 17538 89
imp 3467 17539
imp 17540 89
imp 17541 89
imp 3221 17542
imp 17543 89
imp 17544 89
all 17545
imp 17546 89
imp 17547 89
all 17548
imp 17549 89
imp 17550 89
all 17551
imp 17552 89
imp 3668 104
imp 17553 17554
all 17555
all 17556
imp 17467 17557
all 17558
imp 17234 104
imp 6240 17560
all 17561
all 17562
ind 17467
imp 3508 3393
imp 17565 89
imp 17566 89
imp 3221 17567
imp 17568 89
imp 17569 89
all 17570
imp 17571 89
imp 17572 89
all 17573
imp 17574 89
imp 17575 89
all 17576
imp 17577 89
imp 17578 17505
imp 15282 17579
imp 3761 15251
imp 17581 89
imp 17582 89
imp 3221 17583
imp 17584 89
imp 17585 89
all 17586
imp 17587 89
imp 17588 89
all 17589
imp 17590 89
imp 17591 89
all 17592
imp 17593 89
imp 3761 3393
imp 17595 89
imp 17596 89
imp 3221 17597
imp 17598 89
imp 17599 89
all 17600
imp 17601 89
imp 17602 89
all 17603
imp 17604 89
imp 17605 89
all 17606
imp 17607 89
imp 17608 104
imp 17594 17609
all 17610
imp 15533 3611
imp 17612 89
imp 17613 89
imp 3221 17614
imp 17615 89
imp 17616 89
all 17617
imp 17618 89
imp 17619 89
all 17620
imp 17621 89
imp 17622 89
all 17623
imp 17624 89
imp 15533 3482
imp 17626 89
imp 17627 89
imp 3221 17628
imp 17629 89
imp 17630 89
all 17631
imp 17632 89
imp 17633 89
all 17634
imp 17635 89
imp 17636 89
all 17637
imp 17638 89
imp 17639 104
imp 17625 17640
all 17641
all 17642
spec 17643 51 3976
spec 17611 5 17644
spec 17580 1 17645
imp 3467 3352
imp 17647 89
imp 17648 89
imp 3221 17649
imp 17650 89
imp 17651 89
all 17652
imp 17653 89
imp 17654 89
all 17655
imp 17656 89
imp 17657 89
all 17658
imp 17659 89
imp 17660 17578
spec 3409 17 3976
spec 17661 5 17662
mp 6240 17663 3976
mp 15265 17646 17664
spec 17661 1 17662
mp 17234 17666 3976
mp 17252 17665 17667
intro 17668
intro 17669
gen 17670
gen 17671
mp 17563 17564 17672
imp 15533 3536
imp 17674 89
imp 17675 89
imp 3221 17676
imp 17677 89
imp 17678 89
all 17679
imp 17680 89
imp 17681 89
all 17682
imp 17683 89
imp 17684 89
all 17685
imp 17686 89
imp 17687 89
imp 16065 17688
imp 17689 89
imp 17690 89
all 17691
imp 17692 89
imp 17305 17693
imp 6671 3439
imp 17695 89
imp 17696 89
imp 3221 17697
imp 17698 89
imp 17699 89
all 17700
imp 17701 89
imp 17702 89
all 17703
imp 17704 89
imp 17705 89
all 17706
imp 17707 89
imp 6716 3482
imp 17709 89
imp 17710 89
imp 3221 17711
imp 17712 89
imp 17713 89
all 17714
imp 17715 89
imp 17716 89
all 17717
imp 17718 89
imp 17719 89
all 17720
imp 17721 89
imp 9036 3536
imp 17723 89
imp 17724 89
imp 3221 17725
imp 17726 89
imp 17727 89
all 17728
imp 17729 89
imp 17730 89
all 17731
imp 17732 89
imp 17733 89
all 17734
imp 17735 89
imp 17736 89
imp 17722 17737
imp 17738 89
imp 17739 89
all 17740
imp 17741 89
imp 17708 17742
all 17743
spec 3559 112 3976
spec 17744 17 17745
spec 17694 5 17746
mp 17553 17747 3976
imp 15533 16031
imp 17749 89
imp 17750 89
imp 3221 17751
imp 17752 89
imp 17753 89
all 17754
imp 17755 89
imp 17756 89
all 17757
imp 17758 89
imp 17759 89
all 17760
imp 17761 89
imp 17762 89
imp 16065 17763
imp 17764 89
imp 17765 89
all 17766
imp 16117 17737
imp 17768 89
imp 17769 89
all 17770
imp 17771 89
imp 17387 17772
imp 6716 3439
imp 17774 89
imp 17775 89
imp 3221 17776
imp 17777 89
imp 17778 89
all 17779
imp 17780 89
imp 17781 89
all 17782
imp 17783 89
imp 17784 89
all 17785
imp 17786 89
imp 9064 3482
imp 17788 89
imp 17789 89
imp 3221 17790
imp 17791 89
imp 17792 89
all 17793
imp 17794 89
imp 17795 89
all 17796
imp 17797 89
imp 17798 89
all 17799
imp 17800 89
imp 15698 3536
imp 17802 89
imp 17803 89
imp 3221 17804
imp 17805 89
imp 17806 89
all 17807
imp 17808 89
imp 17809 89
all 17810
imp 17811 89
imp 17812 89
all 17813
imp 17814 89
imp 17815 89
imp 17801 17816
imp 17817 89
imp 17818 89
all 17819
imp 17820 89
imp 17787 17821
all 17822
spec 3559 127 3976
spec 17823 112 17824
spec 17773 5 17825
mp 8966 17826 3976
= 112 17
imp 3251 6253
imp 17829 89
imp 17830 89
imp 15533 17831
imp 17832 89
imp 17833 89
imp 3221 17834
imp 17835 89
imp 17836 89
all 17837
imp 17838 89
imp 17839 89
all 17840
imp 17841 89
imp 17842 89
all 17843
imp 17844 89
imp 3251 6297
imp 17846 89
imp 17847 89
imp 15533 17848
imp 17849 89
imp 17850 89
imp 3221 17851
imp 17852 89
imp 17853 89
all 17854
imp 17855 89
imp 17856 89
all 17857
imp 17858 89
imp 17859 89
all 17860
imp 17861 89
imp 3479 6684
imp 17863 89
imp 17864 89
imp 9036 17865
imp 17866 89
imp 17867 89
imp 3221 17868
imp 17869 89
imp 17870 89
all 17871
imp 17872 89
imp 17873 89
all 17874
imp 17875 89
imp 17876 89
all 17877
imp 17878 89
imp 9036 3482
imp 17880 89
imp 17881 89
imp 3221 17882
imp 17883 89
imp 17884 89
all 17885
imp 17886 89
imp 17887 89
all 17888
imp 17889 89
imp 17890 89
all 17891
imp 17892 89
= 127 1
imp 17893 17894
imp 17879 17895
imp 3787 3533
imp 17897 89
imp 17898 89
imp 15698 17899
imp 17900 89
imp 17901 89
imp 3221 17902
imp 17903 89
imp 17904 89
all 17905
imp 17906 89
imp 17907 89
all 17908
imp 17909 89
imp 17910 89
all 17911
imp 17912 89
imp 15698 3790
imp 17914 89
imp 17915 89
imp 3221 17916
imp 17917 89
imp 17918 89
all 17919
imp 17920 89
imp 17921 89
all 17922
imp 17923 89
imp 17924 89
all 17925
imp 17926 89
imp 17927 104
imp 17913 17928
all 17929
imp 17023 3611
imp 17931 89
imp 17932 89
imp 3221 17933
imp 17934 89
imp 17935 89
all 17936
imp 17937 89
imp 17938 89
all 17939
imp 17940 89
imp 17941 89
all 17942
imp 17943 89
imp 17037 104
imp 17944 17945
all 17946
all 17947
spec 17948 5 3976
spec 17930 112 17949
spec 17896 17 17950
mp 17862 17951 3976
imp 9036 16068
imp 17953 89
imp 17954 89
imp 3221 17955
imp 17956 89
imp 17957 89
all 17958
imp 17959 89
imp 17960 89
all 17961
imp 17962 89
imp 17963 89
all 17964
imp 17965 89
= 1 17
refl 5
law 17968
subst 17967 5 1 3976 17969
subst 17966 1 5 17970 3976
mp 17845 17952 17971
intro 17972
imp 16100 6253
imp 17974 89
imp 17975 89
imp 6716 17976
imp 17977 89
imp 17978 89
imp 3221 17979
imp 17980 89
imp 17981 89
all 17982
imp 17983 89
imp 17984 89
all 17985
imp 17986 89
imp 17987 89
all 17988
imp 17989 89
imp 16117 17505
imp 17990 17991
imp 16511 104
imp 16552 17993
all 17994
spec 17995 5 3976
spec 17992 1 17996
mp 17356 17997 3976
mp 16065 17998 3976
mp 104 17973 17999
intro 18000
mp 17762 3976 3976
intro 18002
intro 18003
mp 17764 3976 18004
intro 18005
dne 18006
mp 17762 18001 18007
intro 18008
mp 16065 3976 3976
intro 18010
intro 18011
mp 17764 3976 18012
intro 18013
dne 18014
mp 16065 18009 18015
intro 18016
mp 17765 18017 3976
mp 17828 3976 18018
intro 18019
gen 18020
mp 17767 17827 18021
intro 18022
dne 18023
intro 18024
mp 16045 3976 3976
intro 18026
intro 18027
mp 16047 3976 18028
intro 18029
dne 18030
mp 16045 18025 18031
intro 18032
mp 16028 3976 3976
intro 18034
intro 18035
mp 16047 3976 18036
intro 18037
dne 18038
mp 16028 18033 18039
intro 18040
mp 16048 18041 3976
mp 37 3976 18042
intro 18043
gen 18044
mp 16050 17748 18045
intro 18046
dne 18047
intro 18048
intro 18049
gen 18050
gen 18051
intro 18052
gen 18053
mp 17559 17673 18054
intro 18055
gen 18056
mp 17470 17536 18057
mp 3713 17463 18058
intro 18059
mp 3957 17177 18060
intro 18061
mp 3960 16014 18062
intro 18063
mp 3963 15248 18064
intro 18065
mp 3966 14908 18066
intro 18067
mp 3969 8937 18068
intro 18069
mp 3972 6223 18070
intro 18071
mp 3975 3976 18072
+ 222 17
s 18074
+ 18075 1
= 18076 5
imp 18077 89
all 18078
imp 18079 89
imp 17191 18080
all 18081
all 18082
imp 3723 18083
all 18084
+ 0 17
s 18086
+ 18087 1
= 18088 5
imp 18089 89
all 18090
imp 18091 89
imp 3320 18092
all 18093
all 18094
ind 3723
+ 0 112
s 18097
+ 18098 1
= 18099 5
imp 18100 89
all 18101
imp 18102 89
= 1 168
imp 17498 18104
spec 3322 5 3976
spec 18105 1 18106
mp 3320 18107 3976
subst 17506 1 6 18108 17526
+ 0 5
s 18110
= 18111 6
= 18087 1
imp 18113 18103
spec 110 18111 3976
spec 18114 6 18115
= 168 1
+ 5 51
= 25 42
spec 15 5 3976
spec 18119 51 18120
+ 17 51
= 1 18122
= 18122 1
+ 5 0
s 18125
+ 17 0
s 18127
= 18128 193
add0 5
law 18130
refl 18126
law 18132
subst 18129 18125 5 18131 18133
addS 5 0
law 18135
subst 18124 18126 6 18134 18136
refl 18118
law 18138
subst 18123 18118 6 18137 18139
subst 18117 18118 11818 18121 18140
refl 6
law 18142
subst 18104 6 11818 18141 18143
= 18087 193
spec 3 5 3976
refl 18111
law 18147
subst 18145 18110 5 18146 18148
subst 18113 6 18118 18140 18149
subst 18113 18118 11818 18121 18150
subst 18113 11818 6 18144 18151
mp 18112 18116 18152
subst 18103 6 1 18109 18153
intro 18154
gen 18155
gen 18156
mp 18095 18096 18157
+ 222 168
s 18159
+ 18160 1
= 18161 5
imp 18162 89
all 18163
imp 18164 89
imp 3453 18165
all 18166
imp 18082 18167
all 18168
+ 168 0
s 18170
+ 18171 1
= 18172 5
imp 18173 89
all 18174
imp 18175 89
imp 3366 18176
all 18177
ind 18082
+ 6 0
= 1 18170
= 18170 1
+ 11818 0
add0 11818
law 18184
+ 1 0
= 18170 18186
refl 18180
law 18188
subst 18187 6 11818 18141 18189
subst 18182 18183 11818 18185 18190
subst 18181 18180 11818 18191 18189
subst 18124 11818 18180 18192 18121
+ 112 51
s 18194
+ 18195 1
= 18196 5
imp 18197 89
all 18198
imp 18199 89
imp 17252 18200
= 722 5
imp 18202 89
all 18203
imp 18204 89
imp 3639 18205
all 18206
spec 18207 51 3976
spec 18201 1 18208
imp 17234 17252
spec 3409 5 3976
spec 18210 1 18211
mp 3366 18212 3976
mp 3407 18209 18213
subst 379 18118 18180 18193 18214
intro 18215
gen 18216
mp 18178 18179 18217
imp 3761 3536
imp 18219 89
imp 18220 89
imp 3221 18221
imp 18222 89
imp 18223 89
all 18224
imp 18225 89
imp 18226 89
all 18227
imp 18228 89
imp 18229 89
all 18230
imp 18231 89
imp 18232 89
imp 16028 18233
imp 18234 89
imp 18235 89
all 18236
imp 18237 89
imp 3668 18238
imp 6284 3439
imp 18240 89
imp 18241 89
imp 3221 18242
imp 18243 89
imp 18244 89
all 18245
imp 18246 89
imp 18247 89
all 18248
imp 18249 89
imp 18250 89
all 18251
imp 18252 89
imp 6671 3482
imp 18254 89
imp 18255 89
imp 3221 18256
imp 18257 89
imp 18258 89
all 18259
imp 18260 89
imp 18261 89
all 18262
imp 18263 89
imp 18264 89
all 18265
imp 18266 89
imp 18267 17688
imp 18268 89
imp 18269 89
all 18270
imp 18271 89
imp 18253 18272
all 18273
spec 3559 17 3976
spec 18274 5 18275
spec 18239 1 18276
mp 3453 18277 3976
+ 561 222
s 18279
+ 18280 1
= 18281 17
imp 18282 89
all 18283
imp 18284 89
+ 127 5
s 18286
+ 18287 1
= 18288 17
imp 18289 89
all 18290
imp 18291 89
= 18281 18287
imp 18293 89
all 18294
imp 18295 89
+ 563 561
s 18297
+ 18298 1
+ 364 17
s 18300
= 18299 18301
imp 18302 89
all 18303
imp 18304 89
+ 18301 1
= 18306 5
imp 18307 89
all 18308
imp 18309 89
= 18299 5
imp 18311 89
all 18312
imp 18313 89
imp 18310 18314
imp 18305 18315
+ 1264 563
s 18317
+ 18318 1
= 18319 17
imp 18320 89
all 18321
imp 18322 89
= 18319 5
imp 18324 89
all 18325
imp 18326 89
imp 108 18327
imp 18323 18328
all 18329
s 113
spec 125 18160 3976
spec 18330 18331 18332
spec 18316 5 18333
+ 18279 1
= 18335 18286
imp 18336 89
all 18337
imp 18338 89
+ 18297 1
= 18340 5
imp 18341 89
all 18342
imp 18343 89
= 18299 6
imp 18345 89
all 18346
imp 18347 89
imp 18344 18348
spec 175 18159 3976
spec 18349 113 18350
= 8 18286
imp 18352 89
all 18353
imp 18354 89
= 18335 5
imp 18356 89
all 18357
imp 18358 89
= 18340 17
imp 18360 89
all 18361
imp 18362 89
imp 108 18344
imp 18363 18364
+ 18317 1
= 18366 17
imp 18367 89
all 18368
imp 18369 89
= 18366 5
imp 18371 89
all 18372
imp 18373 89
imp 108 18374
imp 18370 18375
all 18376
spec 125 18159 3976
spec 18377 1 18378
spec 18365 113 18379
+ 561 112
s 18381
+ 18382 1
= 18383 5
imp 18384 89
all 18385
imp 18386 89
= 18335 18382
imp 18388 89
all 18389
imp 18390 89
+ 563 127
s 18392
= 18340 18393
imp 18394 89
all 18395
imp 18396 89
+ 18393 1
= 18398 5
imp 18399 89
all 18400
imp 18401 89
imp 18402 18344
imp 18397 18403
spec 18377 18075 18378
spec 18404 1 18405
= 18159 18075
= 18279 1
imp 18408 18344
spec 110 18159 3976
spec 18409 18075 18410
+ 17 112
+ 51 18412
+ 51 18413
= 1 18382
= 18382 1
+ 18413 51
+ 112 127
+ 51 18418
+ 18419 51
= 18420 1
+ 18412 51
+ 51 18422
+ 18418 51
+ 51 18424
= 18425 216
= 18424 1
+ 51 112
+ 17 18428
+ 112 216
+ 51 113
= 18430 18431
+ 127 8
+ 5 128
= 18433 18434
all 18435
spec 34 17 3976
spec 18436 51 18437
spec 18432 112 18438
+ 17 18194
+ 112 11831
= 18441 113
+ 1 127
= 128 18443
spec 15 112 3976
spec 18444 51 18445
refl 18440
law 18447
subst 18442 18194 18428 18446 18448
+ 18418 1
+ 112 128
= 18450 18451
+ 18286 1
= 18453 18433
all 18454
spec 23 17 3976
spec 18455 112 18456
spec 18452 51 18457
subst 18427 18440 18429 18449 18458
subst 18427 18429 18413 18439 18459
refl 18423
law 18461
subst 18426 18422 18413 18460 18462
+ 18419 1
+ 51 18450
= 18464 18465
spec 11822 18412 11823
spec 18466 51 18467
subst 18421 18423 18414 18463 18468
s 18413
= 1 18420
+ 18413 0
s 18472
+ 18419 0
s 18474
= 18475 193
add0 18413
law 18477
refl 18473
law 18479
subst 18476 18472 18413 18478 18480
addS 18413 0
law 18482
subst 18421 18473 18470 18481 18483
refl 18417
law 18485
subst 18471 18417 18470 18484 18486
= 18382 193
= 18381 1
+ 18428 17
+ 11776 112
= 18491 1
+ 51 3714
+ 127 112
+ 51 18494
= 18495 216
spec 18444 17 18445
refl 18493
law 18498
subst 18496 3714 18412 18497 18499
+ 11776 1
+ 51 128
= 18501 18502
spec 11822 112 11823
spec 18503 17 18504
subst 18492 18493 18413 18500 18505
+ 1 112
= 18381 18507
= 561 1
= 1 11831
= 11831 1
+ 112 0
s 18512
= 11841 193
add0 112
law 18515
refl 18513
law 18517
subst 18514 18512 112 18516 18518
addS 112 0
law 18520
subst 18511 18513 222 18519 18521
refl 18194
law 18523
subst 18510 18194 222 18522 18524
subst 18509 18194 18428 18446 18525
refl 18074
law 18527
subst 18508 222 18428 18526 18528
subst 18489 18490 18413 18506 18529
refl 18075
law 18531
subst 18488 18074 18413 18530 18532
subst 18416 18470 18417 18487 18533
subst 18416 18417 18414 18469 18534
subst 18415 18075 18414 18535 18532
+ 51 17
+ 18428 18537
+ 11776 18428
= 18539 1
+ 112 18537
+ 51 18541
+ 127 18428
+ 51 18543
= 18544 216
= 18543 1
+ 127 216
= 18547 18502
+ 364 8
+ 5 11832
= 18549 18550
all 18551
spec 34 112 3976
spec 18552 51 18553
spec 18548 17 18554
subst 18546 18493 18413 18500 18555
refl 18542
law 18557
subst 18545 18541 18413 18556 18558
spec 18503 18537 18504
subst 18540 18542 18414 18559 18560
+ 18428 168
+ 11776 222
= 18563 18501
= 222 1
= 113 18507
spec 15 17 3976
spec 18566 51 18567
= 1 18194
= 18194 1
= 18513 193
add0 17
law 18572
refl 18128
law 18574
subst 18571 18127 17 18573 18575
addS 17 0
law 18577
subst 18570 18128 168 18576 18578
refl 18122
law 18580
subst 18569 18122 168 18579 18581
subst 18565 18122 18537 18568 18582
refl 18562
law 18584
subst 18564 168 18537 18583 18585
+ 1 222
= 18279 18587
refl 18159
law 18589
subst 18588 222 18428 18526 18590
subst 18408 18562 18538 18586 18591
subst 18408 18538 18414 18561 18592
subst 18408 18414 18075 18536 18593
mp 18407 18411 18594
mp 18391 18406 18595
imp 16028 18402
spec 18597 1 3976
mp 3496 18598 3976
mp 18387 18596 18599
mp 18359 18380 18600
= 18507 113
spec 18353 112 3976
= 1 18286
spec 18444 1 18445
refl 113
law 18606
subst 18604 113 18507 18605 18607
mp 18602 18603 18608
intro 18609
mp 18355 18601 18610
mp 18339 18351 18611
mp 18296 18334 18612
imp 17284 18310
+ 813 1
= 18615 5
imp 18616 89
all 18617
imp 18618 89
imp 17370 18619
all 18620
spec 18621 1 3976
spec 18614 5 18622
mp 3550 18623 3976
mp 18292 18613 18624
intro 18625
mp 3550 3976 3976
intro 18627
intro 18628
mp 3552 3976 18629
intro 18630
dne 18631
mp 3550 18626 18632
intro 18633
mp 3496 3976 3976
intro 18635
intro 18636
mp 3552 3976 18637
intro 18638
dne 18639
mp 3496 18634 18640
intro 18641
mp 3553 18642 3976
mp 18285 3976 18643
intro 18644
gen 18645
mp 3555 18278 18646
intro 18647
dne 18648
intro 18649
gen 18650
intro 18651
gen 18652
mp 18169 18218 18653
intro 18654
gen 18655
mp 18085 18158 18656
mp 3724 3976 18657
imp 3668 186
imp 3625 18659
all 18660
all 18661
all 18662
imp 3743 18663
all 18664
imp 3306 3654
imp 18666 89
imp 18667 89
imp 3221 18668
imp 18669 89
imp 18670 89
all 18671
imp 18672 89
imp 18673 89
all 18674
imp 18675 89
imp 18676 89
all 18677
imp 18678 89
imp 18679 186
imp 17484 18680
all 18681
all 18682
all 18683
ind 3743
s 168
imp 3306 17291
imp 18687 89
imp 18688 89
imp 3221 18689
imp 18690 89
imp 18691 89
all 18692
imp 18693 89
imp 18694 89
all 18695
imp 18696 89
imp 18697 89
all 18698
imp 18699 89
= 1 4034
imp 18700 18701
spec 3322 168 3976
spec 18702 1 18703
mp 18679 18704 3976
subst 17506 1 18686 18705 17526
= 7 3573
imp 18707 89
all 18708
imp 18709 89
subst 17967 5 168 17529 17969
spec 92 18686 3976
subst 18710 168 5 18711 18712
subst 15942 18686 1 18706 18713
intro 18714
intro 18715
gen 18716
gen 18717
gen 18718
mp 18684 18685 18719
spec 17694 1 17746
mp 3668 18721 3976
imp 16065 104
imp 17356 18723
imp 16100 3533
imp 18725 89
imp 18726 89
imp 6716 18727
imp 18728 89
imp 18729 89
imp 3221 18730
imp 18731 89
imp 18732 89
all 18733
imp 18734 89
imp 18735 89
all 18736
imp 18737 89
imp 18738 89
all 18739
imp 18740 89
imp 16117 104
imp 18741 18742
all 18743
imp 9064 3611
imp 18745 89
imp 18746 89
imp 3221 18747
imp 18748 89
imp 18749 89
all 18750
imp 18751 89
imp 18752 89
all 18753
imp 18754 89
imp 18755 89
all 18756
imp 18757 89
imp 17801 104
imp 18758 18759
all 18760
all 18761
spec 3712 561 3976
spec 18762 112 18763
spec 18744 1 18764
spec 18724 17 18765
mp 16028 18766 3976
mp 17326 18767 3976
s 475
+ 18769 1
= 18770 17
imp 18771 89
all 18772
imp 18773 89
= 7 18769
imp 18775 89
all 18776
imp 18777 89
= 169 813
imp 18779 89
all 18780
imp 18781 89
imp 18619 186
imp 18782 18783
s 128
spec 15945 18785 15946
spec 18784 5 18786
= 8 475
imp 18788 89
all 18789
imp 18790 89
spec 175 1 3976
spec 174 128 18792
= 18443 128
spec 18789 127 3976
= 1 475
spec 11834 1 11835
refl 128
law 18798
subst 18796 128 18443 18797 18799
mp 18794 18795 18800
intro 18801
mp 18791 18793 18802
mp 18778 18787 18803
= 11973 5
imp 18805 89
all 18806
imp 18807 89
imp 17418 18808
all 18809
spec 3723 127 3976
spec 18810 1 18811
spec 18620 5 18812
mp 18232 18813 3976
mp 18774 18804 18814
subst 423 1 17 18768 18815
intro 18816
mp 18232 3976 3976
intro 18818
intro 18819
mp 18234 3976 18820
intro 18821
dne 18822
mp 18232 18817 18823
intro 18824
mp 18234 3976 18036
intro 18826
dne 18827
mp 16028 18825 18828
intro 18829
mp 18235 18830 3976
mp 787 3976 18831
intro 18832
gen 18833
mp 18237 18722 18834
intro 18835
dne 18836
intro 18837
intro 18838
gen 18839
gen 18840
gen 18841
intro 18842
gen 18843
mp 18665 18720 18844
mp 3744 3976 18845
imp 3761 17291
imp 18847 89
imp 18848 89
imp 3221 18849
imp 18850 89
imp 18851 89
all 18852
imp 18853 89
imp 18854 89
all 18855
imp 18856 89
imp 18857 89
all 18858
imp 18859 89
imp 18860 186
imp 3775 18861
imp 15635 18862
all 18863
all 18864
all 18865
imp 3810 18866
all 18867
= 665 0
imp 18869 89
all 18870
imp 18871 89
imp 3508 3352
imp 18873 89
imp 18874 89
imp 3221 18875
imp 18876 89
imp 18877 89
all 18878
imp 18879 89
imp 18880 89
all 18881
imp 18882 89
imp 18883 89
all 18884
imp 18885 89
imp 18886 186
imp 3693 18887
imp 18872 18888
all 18889
all 18890
all 18891
ind 3810
= 665 112
imp 18894 89
all 18895
imp 18896 89
spec 181 17 3976
= 2 112
imp 18899 89
all 18900
imp 18901 89
= 562 5
imp 18903 89
all 18904
imp 18905 89
imp 97 18906
imp 3564 18907
= 1019 17
imp 18909 89
all 18910
imp 18911 89
= 1019 5
imp 18913 89
all 18914
imp 18915 89
imp 108 18916
imp 18912 18917
all 18918
spec 125 168 3976
spec 18919 0 18920
spec 18908 17 18921
mp 18872 18922 3976
spec 97 17 3976
mp 18902 18923 18924
mp 18897 18898 18925
intro 18926
dne 18927
intro 18928
intro 18929
intro 18930
gen 18931
gen 18932
gen 18933
mp 18892 18893 18934
= 17 112
imp 18936 89
imp 15533 3850
imp 18938 89
imp 18939 89
imp 3221 18940
imp 18941 89
imp 18942 89
all 18943
imp 18944 89
imp 18945 89
all 18946
imp 18947 89
imp 18948 89
all 18949
imp 18950 89
imp 18951 89
all 18952
imp 17418 89
all 18954
imp 18955 89
spec 3678 127 3976
spec 18956 112 18957
= 562 17
imp 18959 89
all 18960
imp 18961 89
imp 108 18906
imp 18962 18963
spec 18919 1 18920
spec 18964 5 18965
imp 15533 17312
imp 18967 89
imp 18968 89
imp 3221 18969
imp 18970 89
imp 18971 89
all 18972
imp 18973 89
imp 18974 89
all 18975
imp 18976 89
imp 18977 89
all 18978
imp 18979 89
= 1019 512
imp 18981 89
all 18982
imp 18983 89
imp 9052 89
imp 9036 16103
imp 18986 89
imp 18987 89
imp 3221 18988
imp 18989 89
imp 18990 89
all 18991
imp 18992 89
imp 18993 89
all 18994
imp 18995 89
imp 18996 89
all 18997
imp 18998 89
imp 18999 18906
imp 18985 19000
imp 18984 19001
= 1265 519
imp 19003 89
all 19004
imp 19005 89
imp 15698 18727
imp 19007 89
imp 19008 89
imp 3221 19009
imp 19010 89
imp 19011 89
all 19012
imp 19013 89
imp 19014 89
all 19015
imp 19016 89
imp 19017 89
all 19018
imp 19019 89
imp 15698 16497
imp 19021 89
imp 19022 89
imp 3221 19023
imp 19024 89
imp 19025 89
all 19026
imp 19027 89
imp 19028 89
all 19029
imp 19030 89
imp 19031 89
all 19032
imp 19033 89
imp 19034 186
imp 19020 19035
imp 19006 19036
all 19037
= 665 690
imp 19039 89
all 19040
imp 19041 89
imp 17023 16622
imp 19043 89
imp 19044 89
imp 3221 19045
imp 19046 89
imp 19047 89
all 19048
imp 19049 89
imp 19050 89
all 19051
imp 19052 89
imp 19053 89
all 19054
imp 19055 89
imp 19056 186
imp 17944 19057
imp 19042 19058
all 19059
all 19060
spec 19061 112 3976
spec 19038 17 19062
spec 19002 1 19063
mp 878 19064 3976
mp 18980 19065 3976
mp 18951 19066 3976
mp 15942 18966 19067
imp 186 108
imp 15936 19069
spec 125 1 3976
spec 124 193 19071
spec 19070 5 19072
spec 102 1 3976
mp 102 19073 19074
imp 8978 3533
imp 19076 89
imp 19077 89
imp 15533 19078
imp 19079 89
imp 19080 89
imp 3221 19081
imp 19082 89
imp 19083 89
all 19084
imp 19085 89
imp 19086 89
all 19087
imp 19088 89
imp 19089 89
all 19090
imp 19091 89
imp 9036 18727
imp 19093 89
imp 19094 89
imp 3221 19095
imp 19096 89
imp 19097 89
all 19098
imp 19099 89
imp 19100 89
all 19101
imp 19102 89
imp 19103 89
all 19104
imp 19105 89
imp 9007 3267
imp 19107 89
imp 19108 89
imp 9036 19109
imp 19110 89
imp 19111 89
imp 3221 19112
imp 19113 89
imp 19114 89
all 19115
imp 19116 89
imp 19117 89
all 19118
imp 19119 89
imp 19120 89
all 19121
imp 19122 89
imp 19123 186
imp 19106 19124
imp 15698 16538
imp 19126 89
imp 19127 89
imp 3221 19128
imp 19129 89
imp 19130 89
all 19131
imp 19132 89
imp 19133 89
all 19134
imp 19135 89
imp 19136 89
all 19137
imp 19138 89
imp 9076 3267
imp 19140 89
imp 19141 89
imp 15698 19142
imp 19143 89
imp 19144 89
imp 3221 19145
imp 19146 89
imp 19147 89
all 19148
imp 19149 89
imp 19150 89
all 19151
imp 19152 89
imp 19153 89
all 19154
imp 19155 89
imp 19156 186
imp 19139 19157
all 19158
imp 17023 3654
imp 19160 89
imp 19161 89
imp 3221 19162
imp 19163 89
imp 19164 89
all 19165
imp 19166 89
imp 19167 89
all 19168
imp 19169 89
imp 19170 89
all 19171
imp 19172 89
imp 19173 186
imp 17944 19174
all 19175
all 19176
spec 3743 364 3976
spec 19177 127 19178
spec 19159 1 19179
spec 19125 5 19180
mp 18951 19181 3976
mp 19092 19182 3976
mp 379 19075 19183
mp 204 19068 19184
mp 787 3976 19185
intro 19186
gen 19187
mp 18953 18958 19188
intro 19189
dne 19190
intro 19191
= 113 127
imp 19193 89
all 19194
imp 19195 89
imp 1367 18906
imp 635 19197
spec 210 17 3976
spec 19198 112 19199
= 562 6
imp 19201 89
all 19202
imp 19203 89
imp 19204 635
spec 306 17 3976
spec 19205 112 19206
mp 15635 19207 3976
mp 19196 19200 19208
mp 18937 19209 3976
mp 3748 19192 19210
mp 186 3976 19211
intro 19212
imp 3761 17899
imp 19214 89
imp 19215 89
imp 3221 19216
imp 19217 89
imp 19218 89
all 19219
imp 19220 89
imp 19221 89
all 19222
imp 19223 89
imp 19224 89
all 19225
imp 19226 89
imp 3830 6253
imp 19228 89
imp 19229 89
imp 15533 19230
imp 19231 89
imp 19232 89
imp 3221 19233
imp 19234 89
imp 19235 89
all 19236
imp 19237 89
imp 19238 89
all 19239
imp 19240 89
imp 19241 89
all 19242
imp 19243 89
imp 15533 17373
imp 19245 89
imp 19246 89
imp 3221 19247
imp 19248 89
imp 19249 89
all 19250
imp 19251 89
imp 19252 89
all 19253
imp 19254 89
imp 19255 89
all 19256
imp 19257 89
imp 19258 15942
imp 19244 19259
all 19125
imp 15698 3611
imp 19262 89
imp 19263 89
imp 3221 19264
imp 19265 89
imp 19266 89
all 19267
imp 19268 89
imp 19269 89
all 19270
imp 19271 89
imp 19272 89
all 19273
imp 19274 89
imp 15698 3654
imp 19276 89
imp 19277 89
imp 3221 19278
imp 19279 89
imp 19280 89
all 19281
imp 19282 89
imp 19283 89
all 19284
imp 19285 89
imp 19286 89
all 19287
imp 19288 89
imp 19289 186
imp 19275 19290
all 19291
all 19292
spec 3743 127 3976
spec 19293 112 19294
spec 19261 5 19295
spec 19260 1 19296
subst 17762 17 112 3976 3976
mp 19227 19297 19298
mp 18860 19299 3976
subst 787 17 112 3976 19300
mp 186 3976 19301
intro 19302
mp 18937 19213 19303
intro 19304
dne 19305
intro 19306
intro 19307
intro 19308
gen 19309
gen 19310
gen 19311
intro 19312
gen 19313
mp 18868 18935 19314
gen 19315
mp 3812 3976 19316
s 3454
+ 19318 1
= 19319 3223
imp 19320 89
all 19321
imp 19322 89
+ 3228 3454
= 112 19324
imp 19325 89
all 19326
imp 19327 89
imp 19328 89
imp 19323 19329
imp 19330 89
imp 19331 3482
imp 19332 89
imp 19333 89
imp 3221 19334
imp 19335 89
imp 19336 89
all 19337
imp 19338 89
imp 19339 89
all 19340
imp 19341 89
imp 19342 89
all 19343
imp 19344 89
imp 19345 186
imp 3625 19346
all 19347
all 19348
all 19349
imp 3817 19350
all 19351
imp 3884 3482
imp 19353 89
imp 19354 89
imp 3221 19355
imp 19356 89
imp 19357 89
all 19358
imp 19359 89
imp 19360 89
all 19361
imp 19362 89
imp 19363 89
all 19364
imp 19365 89
imp 19366 186
imp 17484 19367
all 19368
all 19369
all 19370
ind 3817
subst 4912 168 18537 18583 6001
imp 3884 3790
imp 19374 89
imp 19375 89
imp 3221 19376
imp 19377 89
imp 19378 89
all 19379
imp 19380 89
imp 19381 89
all 19382
imp 19383 89
imp 19384 89
all 19385
imp 19386 89
s 11776
+ 19388 1
= 19389 5
imp 19390 89
all 19391
imp 19392 89
imp 19387 19393
s 18537
+ 19395 1
= 19396 5
imp 19397 89
all 19398
imp 19399 89
imp 3898 19400
all 19401
spec 3723 51 3976
spec 19402 17 19403
spec 19394 1 19404
mp 19366 19405 3976
subst 379 18537 168 19373 19406
subst 379 168 5 18711 19407
intro 19408
intro 19409
gen 19410
gen 19411
gen 19412
mp 19371 19372 19413
imp 19331 3654
imp 19415 89
imp 19416 89
imp 3221 19417
imp 19418 89
imp 19419 89
all 19420
imp 19421 89
imp 19422 89
all 19423
imp 19424 89
imp 19425 89
all 19426
imp 19427 89
imp 19428 186
imp 17553 19429
all 19430
all 19431
imp 19349 19432
all 19433
s 3411
+ 19435 1
= 19436 3223
imp 19437 89
all 19438
imp 19439 89
+ 3228 3411
= 112 19441
imp 19442 89
all 19443
imp 19444 89
imp 19445 89
imp 19440 19446
imp 19447 89
imp 19448 3352
imp 19449 89
imp 19450 89
imp 3221 19451
imp 19452 89
imp 19453 89
all 19454
imp 19455 89
imp 19456 89
all 19457
imp 19458 89
imp 19459 89
all 19460
imp 19461 89
imp 19462 186
imp 6240 19463
all 19464
all 19465
ind 19349
imp 3424 3393
imp 19468 89
imp 19469 89
imp 3221 19470
imp 19471 89
imp 19472 89
all 19473
imp 19474 89
imp 19475 89
all 19476
imp 19477 89
imp 19478 89
all 19479
imp 19480 89
imp 3467 3393
imp 19482 89
imp 19483 89
imp 3221 19484
imp 19485 89
imp 19486 89
all 19487
imp 19488 89
imp 19489 89
all 19490
imp 19491 89
imp 19492 89
all 19493
imp 19494 89
imp 19495 15942
imp 15282 19496
imp 6284 3393
imp 19498 89
imp 19499 89
imp 3221 19500
imp 19501 89
imp 19502 89
all 19503
imp 19504 89
imp 19505 89
all 19506
imp 19507 89
imp 19508 89
all 19509
imp 19510 89
imp 19511 186
imp 17594 19512
all 19513
imp 18267 186
imp 17625 19515
all 19516
all 19517
spec 19518 51 3976
spec 19514 5 19519
spec 19497 1 19520
mp 15265 19521 17664
imp 19331 3352
imp 19523 89
imp 19524 89
imp 3221 19525
imp 19526 89
imp 19527 89
all 19528
imp 19529 89
imp 19530 89
all 19531
imp 19532 89
imp 19533 89
all 19534
imp 19535 89
imp 19536 19495
spec 3409 168 3976
spec 19537 1 19538
mp 19462 19539 3976
mp 19481 19522 19540
intro 19541
intro 19542
gen 19543
gen 19544
mp 19466 19467 19545
s 6473
+ 19547 1
= 19548 3223
imp 19549 89
all 19550
imp 19551 89
+ 3228 6473
= 112 19553
imp 19554 89
all 19555
imp 19556 89
imp 19557 89
imp 19552 19558
imp 19559 89
imp 19560 3850
imp 19561 89
imp 19562 89
imp 3221 19563
imp 19564 89
imp 19565 89
all 19566
imp 19567 89
imp 19568 89
all 19569
imp 19570 89
imp 19571 89
all 19572
imp 19573 89
imp 6671 16031
imp 19575 89
imp 19576 89
imp 3221 19577
imp 19578 89
imp 19579 89
all 19580
imp 19581 89
imp 19582 89
all 19583
imp 19584 89
imp 19585 89
all 19586
imp 19587 89
imp 19588 89
imp 19574 19589
imp 19590 89
imp 19591 89
all 19592
s 6271
+ 19594 1
= 19595 3223
imp 19596 89
all 19597
imp 19598 89
+ 3228 6271
= 112 19600
imp 19601 89
all 19602
imp 19603 89
imp 19604 89
imp 19599 19605
imp 19606 89
imp 19607 8952
imp 19608 89
imp 19609 89
imp 3221 19610
imp 19611 89
imp 19612 89
all 19613
imp 19614 89
imp 19615 89
all 19616
imp 19617 89
imp 19618 89
all 19619
imp 19620 89
imp 19560 17373
imp 19622 89
imp 19623 89
imp 3221 19624
imp 19625 89
imp 19626 89
all 19627
imp 19628 89
imp 19629 89
all 19630
imp 19631 89
imp 19632 89
all 19633
imp 19634 89
s 6703
+ 19636 1
= 19637 3223
imp 19638 89
all 19639
imp 19640 89
+ 3228 6703
= 112 19642
imp 19643 89
all 19644
imp 19645 89
imp 19646 89
imp 19641 19647
imp 19648 89
imp 19649 16103
imp 19650 89
imp 19651 89
imp 3221 19652
imp 19653 89
imp 19654 89
all 19655
imp 19656 89
imp 19657 89
all 19658
imp 19659 89
imp 19660 89
all 19661
imp 19662 89
imp 6716 3536
imp 19664 89
imp 19665 89
imp 3221 19666
imp 19667 89
imp 19668 89
all 19669
imp 19670 89
imp 19671 89
all 19672
imp 19673 89
imp 19674 89
all 19675
imp 19676 89
imp 19677 89
imp 19663 19678
imp 19679 89
imp 19680 89
all 19681
imp 19682 89
imp 19635 19683
imp 19649 3439
imp 19685 89
imp 19686 89
imp 3221 19687
imp 19688 89
imp 19689 89
all 19690
imp 19691 89
imp 19692 89
all 19693
imp 19694 89
imp 19695 89
all 19696
imp 19697 89
s 6804
+ 19699 1
= 19700 3223
imp 19701 89
all 19702
imp 19703 89
+ 3228 6804
= 112 19705
imp 19706 89
all 19707
imp 19708 89
imp 19709 89
imp 19704 19710
imp 19711 89
imp 19712 3482
imp 19713 89
imp 19714 89
imp 3221 19715
imp 19716 89
imp 19717 89
all 19718
imp 19719 89
imp 19720 89
all 19721
imp 19722 89
imp 19723 89
all 19724
imp 19725 89
imp 9064 3536
imp 19727 89
imp 19728 89
imp 3221 19729
imp 19730 89
imp 19731 89
all 19732
imp 19733 89
imp 19734 89
all 19735
imp 19736 89
imp 19737 89
all 19738
imp 19739 89
imp 19740 89
imp 19726 19741
imp 19742 89
imp 19743 89
all 19744
imp 19745 89
imp 19698 19746
all 19747
spec 3559 561 3976
spec 19748 112 19749
spec 19684 5 19750
mp 19621 19751 3976
imp 17722 89
all 19753
imp 9064 3270
imp 19755 89
imp 19756 89
imp 3221 19757
imp 19758 89
imp 19759 89
all 19760
imp 19761 89
imp 19762 89
all 19763
imp 19764 89
imp 19765 89
all 19766
imp 19767 89
imp 19768 89
all 19769
imp 19770 89
spec 3678 563 3976
spec 19771 5 19772
= 1019 127
imp 19774 89
all 19775
imp 19776 89
= 1265 17
imp 19778 89
all 19779
imp 19780 89
= 1265 5
imp 19782 89
all 19783
imp 19784 89
imp 108 19785
imp 19781 19786
= 1726 17
imp 19788 89
all 19789
imp 19790 89
= 1726 5
imp 19792 89
all 19793
imp 19794 89
imp 108 19795
imp 19791 19796
all 19797
spec 125 561 3976
spec 19798 1 19799
spec 19787 112 19800
mp 18916 19801 3976
spec 19070 112 19072
mp 102 19803 19074
imp 6716 17848
imp 19805 89
imp 19806 89
imp 3221 19807
imp 19808 89
imp 19809 89
all 19810
imp 19811 89
imp 19812 89
all 19813
imp 19814 89
imp 19815 89
all 19816
imp 19817 89
imp 9064 17899
imp 19819 89
imp 19820 89
imp 3221 19821
imp 19822 89
imp 19823 89
all 19824
imp 19825 89
imp 19826 89
all 19827
imp 19828 89
imp 19829 89
all 19830
imp 19831 89
imp 17801 186
imp 19832 19833
imp 720 19834
imp 9105 3833
imp 19836 89
imp 19837 89
imp 3221 19838
imp 19839 89
imp 19840 89
all 19841
imp 19842 89
imp 19843 89
all 19844
imp 19845 89
imp 19846 89
all 19847
imp 19848 89
imp 9105 3790
imp 19850 89
imp 19851 89
imp 3221 19852
imp 19853 89
imp 19854 89
all 19855
imp 19856 89
imp 19857 89
all 19858
imp 19859 89
imp 19860 89
all 19861
imp 19862 89
imp 19863 186
imp 19849 19864
imp 19777 19865
all 19866
= 665 364
imp 19868 89
all 19869
imp 19870 89
imp 9146 3611
imp 19872 89
imp 19873 89
imp 3221 19874
imp 19875 89
imp 19876 89
all 19877
imp 19878 89
imp 19879 89
all 19880
imp 19881 89
imp 19882 89
all 19883
imp 19884 89
imp 9146 3850
imp 19886 89
imp 19887 89
imp 3221 19888
imp 19889 89
imp 19890 89
all 19891
imp 19892 89
imp 19893 89
all 19894
imp 19895 89
imp 19896 89
all 19897
imp 19898 89
imp 19899 186
imp 19885 19900
imp 19871 19901
all 19902
all 19903
imp 9354 3611
imp 19905 89
imp 19906 89
imp 3221 19907
imp 19908 89
imp 19909 89
all 19910
imp 19911 89
imp 19912 89
all 19913
imp 19914 89
imp 19915 89
all 19916
imp 19917 89
imp 9354 3790
imp 19919 89
imp 19920 89
imp 3221 19921
imp 19922 89
imp 19923 89
all 19924
imp 19925 89
imp 19926 89
all 19927
imp 19928 89
imp 19929 89
all 19930
imp 19931 89
imp 19932 186
imp 19918 19933
imp 3748 19934
all 19935
all 19936
all 19937
spec 3811 1264 3976
spec 19938 5 19939
spec 19904 17 19940
spec 19867 1 19941
spec 19835 112 19942
mp 787 19943 3976
mp 17722 19944 3976
mp 19818 19945 3976
mp 15057 19804 19946
mp 363 19802 19947
intro 19948
imp 19649 18727
imp 19950 89
imp 19951 89
imp 3221 19952
imp 19953 89
imp 19954 89
all 19955
imp 19956 89
imp 19957 89
all 19958
imp 19959 89
imp 19960 89
all 19961
imp 19962 89
imp 16494 6297
imp 19964 89
imp 19965 89
imp 9064 19966
imp 19967 89
imp 19968 89
imp 3221 19969
imp 19970 89
imp 19971 89
all 19972
imp 19973 89
imp 19974 89
all 19975
imp 19976 89
imp 19977 89
all 19978
imp 19979 89
imp 19712 16497
imp 19981 89
imp 19982 89
imp 3221 19983
imp 19984 89
imp 19985 89
all 19986
imp 19987 89
imp 19988 89
all 19989
imp 19990 89
imp 19991 89
all 19992
imp 19993 89
imp 19994 18906
imp 19980 19995
imp 16619 3533
imp 19997 89
imp 19998 89
imp 9105 19999
imp 20000 89
imp 20001 89
imp 3221 20002
imp 20003 89
imp 20004 89
all 20005
imp 20006 89
imp 20007 89
all 20008
imp 20009 89
imp 20010 89
all 20011
imp 20012 89
s 7003
+ 20014 1
= 20015 3223
imp 20016 89
all 20017
imp 20018 89
+ 3228 7003
= 112 20020
imp 20021 89
all 20022
imp 20023 89
imp 20024 89
imp 20019 20025
imp 20026 89
imp 20027 16622
imp 20028 89
imp 20029 89
imp 3221 20030
imp 20031 89
imp 20032 89
all 20033
imp 20034 89
imp 20035 89
all 20036
imp 20037 89
imp 20038 89
all 20039
imp 20040 89
imp 20041 186
imp 20013 20042
all 20043
spec 20044 17 3976
spec 19996 5 20045
mp 17990 20046 3976
mp 19963 20047 3976
mp 787 19949 20048
intro 20049
imp 3787 6730
imp 20051 89
imp 20052 89
imp 15698 20053
imp 20054 89
imp 20055 89
imp 3221 20056
imp 20057 89
imp 20058 89
all 20059
imp 20060 89
imp 20061 89
all 20062
imp 20063 89
imp 20064 89
all 20065
imp 20066 89
imp 9064 3790
imp 20068 89
imp 20069 89
imp 3221 20070
imp 20071 89
imp 20072 89
all 20073
imp 20074 89
imp 20075 89
all 20076
imp 20077 89
imp 20078 89
all 20079
imp 20080 89
imp 20081 19785
imp 20067 20082
imp 17023 3833
imp 20084 89
imp 20085 89
imp 3221 20086
imp 20087 89
imp 20088 89
all 20089
imp 20090 89
imp 20091 89
all 20092
imp 20093 89
imp 20094 89
all 20095
imp 20096 89
imp 9105 3850
imp 20098 89
imp 20099 89
imp 3221 20100
imp 20101 89
imp 20102 89
all 20103
imp 20104 89
imp 20105 89
all 20106
imp 20107 89
imp 20108 89
all 20109
imp 20110 89
imp 20111 186
imp 20097 20112
all 20113
imp 17066 3611
imp 20115 89
imp 20116 89
imp 3221 20117
imp 20118 89
imp 20119 89
all 20120
imp 20121 89
imp 20122 89
all 20123
imp 20124 89
imp 20125 89
all 20126
imp 20127 89
imp 9146 3482
imp 20129 89
imp 20130 89
imp 3221 20131
imp 20132 89
imp 20133 89
all 20134
imp 20135 89
imp 20136 89
all 20137
imp 20138 89
imp 20139 89
all 20140
imp 20141 89
imp 20142 186
imp 20128 20143
all 20144
all 20145
spec 20146 17 3976
spec 20114 127 20147
spec 20083 1 20148
mp 17879 20149 3976
mp 17722 20150 3976
mp 18916 20050 20151
mp 19777 3976 20152
intro 20153
gen 20154
mp 19754 19773 20155
intro 20156
dne 20157
intro 20158
mp 19588 3976 3976
intro 20160
intro 20161
mp 19590 3976 20162
intro 20163
dne 20164
mp 19588 20159 20165
intro 20166
mp 19574 3976 3976
intro 20168
intro 20169
mp 19590 3976 20170
intro 20171
dne 20172
mp 19574 20167 20173
intro 20174
mp 19591 20175 3976
mp 720 3976 20176
intro 20177
gen 20178
mp 19593 19752 20179
intro 20180
dne 20181
intro 20182
mp 16045 20183 18031
intro 20184
mp 16028 20185 18039
intro 20186
mp 16048 20187 3976
mp 787 3976 20188
intro 20189
gen 20190
mp 16050 17748 20191
intro 20192
dne 20193
intro 20194
intro 20195
gen 20196
gen 20197
intro 20198
gen 20199
mp 19434 19546 20200
intro 20201
gen 20202
mp 19352 19414 20203
mp 3818 3976 20204
imp 3467 3850
imp 20206 89
imp 20207 89
imp 3221 20208
imp 20209 89
imp 20210 89
all 20211
imp 20212 89
imp 20213 89
all 20214
imp 20215 89
imp 20216 89
all 20217
imp 20218 89
imp 20219 186
imp 3847 20220
imp 15635 20221
all 20222
all 20223
all 20224
imp 3870 20225
all 20226
imp 3236 17899
imp 20228 89
imp 20229 89
imp 3221 20230
imp 20231 89
imp 20232 89
all 20233
imp 20234 89
imp 20235 89
all 20236
imp 20237 89
imp 20238 89
all 20239
imp 20240 89
imp 17520 186
imp 20241 20242
imp 18872 20243
all 20244
all 20245
all 20246
ind 3870
mp 20247 20248 18934
imp 3761 16103
imp 20250 89
imp 20251 89
imp 3221 20252
imp 20253 89
imp 20254 89
all 20255
imp 20256 89
imp 20257 89
all 20258
imp 20259 89
imp 20260 89
all 20261
imp 20262 89
imp 20263 89
all 20264
imp 17370 89
all 20266
imp 20267 89
spec 3678 112 3976
spec 20268 127 20269
imp 3508 17976
imp 20271 89
imp 20272 89
imp 3221 20273
imp 20274 89
imp 20275 89
all 20276
imp 20277 89
imp 20278 89
all 20279
imp 20280 89
imp 20281 89
all 20282
imp 20283 89
imp 3761 19966
imp 20285 89
imp 20286 89
imp 3221 20287
imp 20288 89
imp 20289 89
all 20290
imp 20291 89
imp 20292 89
all 20293
imp 20294 89
imp 20295 89
all 20296
imp 20297 89
imp 15533 16497
imp 20299 89
imp 20300 89
imp 3221 20301
imp 20302 89
imp 20303 89
all 20304
imp 20305 89
imp 20306 89
all 20307
imp 20308 89
imp 20309 89
all 20310
imp 20311 89
imp 20312 18906
imp 20298 20313
imp 18984 20314
imp 15533 19999
imp 20316 89
imp 20317 89
imp 3221 20318
imp 20319 89
imp 20320 89
all 20321
imp 20322 89
imp 20323 89
all 20324
imp 20325 89
imp 20326 89
all 20327
imp 20328 89
imp 9036 16622
imp 20330 89
imp 20331 89
imp 3221 20332
imp 20333 89
imp 20334 89
all 20335
imp 20336 89
imp 20337 89
all 20338
imp 20339 89
imp 20340 89
all 20341
imp 20342 89
imp 20343 186
imp 20329 20344
imp 19006 20345
all 20346
= 9425 3238
imp 20348 89
all 20349
imp 20350 89
+ 3243 1098
= 112 20352
imp 20353 89
all 20354
imp 20355 89
imp 20356 89
imp 20351 20357
imp 20358 89
imp 20359 3533
imp 20360 89
imp 20361 89
imp 3236 20362
imp 20363 89
imp 20364 89
imp 3221 20365
imp 20366 89
imp 20367 89
all 20368
imp 20369 89
imp 20370 89
all 20371
imp 20372 89
imp 20373 89
all 20374
imp 20375 89
imp 20359 3267
imp 20377 89
imp 20378 89
imp 15698 20379
imp 20380 89
imp 20381 89
imp 3221 20382
imp 20383 89
imp 20384 89
all 20385
imp 20386 89
imp 20387 89
all 20388
imp 20389 89
imp 20390 89
all 20391
imp 20392 89
imp 20393 186
imp 20376 20394
imp 19042 20395
all 20396
all 20397
spec 20398 112 3976
spec 20347 17 20399
spec 20315 1 20400
mp 878 20401 3976
mp 20284 20402 3976
mp 20263 20403 3976
mp 15942 18966 20404
imp 6284 18727
imp 20406 89
imp 20407 89
imp 3221 20408
imp 20409 89
imp 20410 89
all 20411
imp 20412 89
imp 20413 89
all 20414
imp 20415 89
imp 20416 89
all 20417
imp 20418 89
imp 15533 16538
imp 20420 89
imp 20421 89
imp 3221 20422
imp 20423 89
imp 20424 89
all 20425
imp 20426 89
imp 20427 89
all 20428
imp 20429 89
imp 20430 89
all 20431
imp 20432 89
imp 6671 16497
imp 20434 89
imp 20435 89
imp 3221 20436
imp 20437 89
imp 20438 89
all 20439
imp 20440 89
imp 20441 89
all 20442
imp 20443 89
imp 20444 89
all 20445
imp 20446 89
imp 20447 186
imp 20433 20448
imp 9036 19999
imp 20450 89
imp 20451 89
imp 3221 20452
imp 20453 89
imp 20454 89
all 20455
imp 20456 89
imp 20457 89
all 20458
imp 20459 89
imp 20460 89
all 20461
imp 20462 89
imp 6716 16622
imp 20464 89
imp 20465 89
imp 3221 20466
imp 20467 89
imp 20468 89
all 20469
imp 20470 89
imp 20471 89
all 20472
imp 20473 89
imp 20474 89
all 20475
imp 20476 89
imp 20477 186
imp 20463 20478
all 20479
imp 19275 19833
all 20481
all 20482
spec 3817 127 3976
spec 20483 364 20484
spec 20480 1 20485
spec 20449 5 20486
mp 20263 20487 3976
mp 20419 20488 3976
mp 379 19075 20489
mp 204 20405 20490
mp 787 3976 20491
intro 20492
gen 20493
mp 20265 20270 20494
intro 20495
dne 20496
intro 20497
mp 3748 20498 19210
mp 186 3976 20499
intro 20500
imp 3508 3833
imp 20502 89
imp 20503 89
imp 3221 20504
imp 20505 89
imp 20506 89
all 20507
imp 20508 89
imp 20509 89
all 20510
imp 20511 89
imp 20512 89
all 20513
imp 20514 89
imp 3761 17976
imp 20516 89
imp 20517 89
imp 3221 20518
imp 20519 89
imp 20520 89
all 20521
imp 20522 89
imp 20523 89
all 20524
imp 20525 89
imp 20526 89
all 20527
imp 20528 89
imp 6284 16103
imp 20530 89
imp 20531 89
imp 3221 20532
imp 20533 89
imp 20534 89
all 20535
imp 20536 89
imp 20537 89
all 20538
imp 20539 89
imp 20540 89
all 20541
imp 20542 89
imp 20543 15942
imp 20529 20544
all 20449
imp 9036 3611
imp 20547 89
imp 20548 89
imp 3221 20549
imp 20550 89
imp 20551 89
all 20552
imp 20553 89
imp 20554 89
all 20555
imp 20556 89
imp 20557 89
all 20558
imp 20559 89
imp 17722 186
imp 20560 20561
all 20562
all 20563
spec 3817 112 3976
spec 20564 127 20565
spec 20546 5 20566
spec 20545 1 20567
= 562 3223
imp 20569 89
all 20570
imp 20571 89
+ 3228 127
= 112 20573
imp 20574 89
all 20575
imp 20576 89
imp 20577 89
imp 20572 20578
imp 20579 89
imp 20580 17976
imp 20581 89
imp 20582 89
imp 3221 20583
imp 20584 89
imp 20585 89
all 20586
imp 20587 89
imp 20588 89
all 20589
imp 20590 89
imp 20591 89
all 20592
imp 20593 89
subst 20594 17 112 3976 3976
mp 20515 20568 20595
mp 20219 20596 3976
mp 186 3976 20597
intro 20598
mp 18937 20501 20599
intro 20600
dne 20601
intro 20602
intro 20603
intro 20604
gen 20605
gen 20606
gen 20607
intro 20608
gen 20609
mp 20227 20249 20610
gen 20611
mp 3872 3976 20612
imp 3884 3439
imp 20614 89
imp 20615 89
imp 3221 20616
imp 20617 89
imp 20618 89
all 20619
imp 20620 89
imp 20621 89
all 20622
imp 20623 89
imp 20624 89
all 20625
imp 20626 89
+ 6 848
= 1 20628
imp 20627 20629
all 20630
imp 3902 20631
all 20632
imp 3884 3352
imp 20634 89
imp 20635 89
imp 3221 20636
imp 20637 89
imp 20638 89
all 20639
imp 20640 89
imp 20641 89
all 20642
imp 20643 89
imp 20644 89
all 20645
imp 20646 89
+ 0 848
= 1 20648
imp 20647 20649
all 20650
ind 3902
= 848 1
+ 51 51
= 20648 1
+ 0 20654
spec 3 20654 3976
= 20648 2
= 1 20654
= 20654 1
+ 51 0
s 20661
= 20662 193
add0 51
law 20664
refl 20662
law 20666
subst 20663 20661 51 20665 20667
addS 51 0
law 20669
subst 20660 20662 848 20668 20670
refl 20654
law 20672
subst 20659 20654 848 20671 20673
refl 20648
law 20675
subst 20658 848 20654 20674 20676
subst 20655 20656 20654 20657 20677
subst 20649 20648 20654 20678 20676
subst 20653 20654 20648 20679 20674
imp 3306 3393
imp 20681 89
imp 20682 89
imp 3221 20683
imp 20684 89
imp 20685 89
all 20686
imp 20687 89
imp 20688 89
all 20689
imp 20690 89
imp 20691 89
all 20692
imp 20693 89
= 1 848
imp 20694 20695
spec 3322 51 3976
spec 20696 1 20697
imp 20647 20694
spec 3409 0 3976
spec 20699 1 20700
mp 20647 20701 3976
mp 20694 20698 20702
subst 104 848 20648 20680 20703
intro 20704
gen 20705
mp 20651 20652 20706
imp 3306 3536
imp 20708 89
imp 20709 89
imp 3221 20710
imp 20711 89
imp 20712 89
all 20713
imp 20714 89
imp 20715 89
all 20716
imp 20717 89
imp 20718 89
all 20719
imp 20720 89
imp 20721 89
imp 19366 20722
imp 20723 89
imp 20724 89
all 20725
imp 3884 3654
imp 20727 89
imp 20728 89
imp 3221 20729
imp 20730 89
imp 20731 89
all 20732
imp 20733 89
imp 20734 89
all 20735
imp 20736 89
imp 20737 89
all 20738
imp 20739 89
imp 19387 20722
imp 20741 89
imp 20742 89
all 20743
imp 20744 89
imp 20740 20745
imp 20726 89
imp 20627 20747
all 20748
spec 3559 0 3976
spec 20749 5 20750
spec 20746 1 20751
mp 20627 20752 3976
+ 168 848
= 5 20754
= 6 1
+ 17 848
s 20757
+ 112 848
s 20759
= 20760 1
+ 51 18537
+ 51 20762
+ 222 848
= 1 20764
= 20764 1
+ 18537 20654
+ 18428 20654
= 20768 1
+ 17 20654
+ 51 20770
+ 112 20654
+ 51 20772
= 20773 216
= 20772 1
+ 51 18122
+ 51 18194
= 20777 216
refl 20776
law 20779
subst 20778 18122 18537 18568 20780
spec 18432 51 18438
subst 20775 20776 20762 20781 20782
refl 20771
law 20784
subst 20774 20770 20762 20783 20785
+ 18428 1
= 20787 18431
spec 11822 17 11823
spec 20788 20654 20789
subst 20769 20771 20763 20786 20790
+ 18537 848
+ 18428 848
= 20793 20787
refl 20792
law 20795
subst 20794 848 20654 20674 20796
+ 1 848
= 20764 20798
refl 20754
law 20800
subst 20799 168 18537 18583 20801
subst 20766 20792 20767 20797 20802
subst 20766 20767 20763 20791 20803
subst 20765 20754 20763 20804 20801
+ 20762 51
+ 51 18428
+ 20807 51
= 20808 1
+ 18537 51
+ 51 20810
+ 18428 51
+ 51 20812
= 20813 216
= 20812 1
spec 20788 51 20789
subst 20815 20776 20762 20781 20816
refl 20811
law 20818
subst 20814 20810 20762 20817 20819
+ 20807 1
+ 51 20787
= 20821 20822
spec 11822 18537 11823
spec 20823 51 20824
subst 20809 20811 20763 20820 20825
s 20762
= 1 20808
+ 20762 0
s 20829
+ 20807 0
s 20831
= 20832 193
add0 20762
law 20834
refl 20830
law 20836
subst 20833 20829 20762 20835 20837
addS 20762 0
law 20839
subst 20809 20830 20827 20838 20840
refl 20806
law 20842
subst 20828 20806 20827 20841 20843
= 20760 193
= 20759 1
= 20759 113
refl 20757
law 20848
subst 20847 848 20654 20674 20849
subst 20846 20770 20762 20783 20850
refl 20758
law 20852
subst 20845 20757 20762 20851 20853
subst 20761 20827 20806 20844 20854
subst 20761 20806 20763 20826 20855
subst 20761 20763 20754 20805 20856
= 1 20759
imp 19387 20858
spec 20859 1 3976
mp 19366 20860 3976
refl 193
law 20862
subst 1384 1 20757 20861 20863
subst 20756 20758 20754 20857 20864
spec 3322 1 3976
spec 3321 5 20866
mp 20721 20867 3976
subst 17505 193 20754 20865 20868
intro 20869
mp 20721 3976 3976
intro 20871
intro 20872
mp 20723 3976 20873
intro 20874
dne 20875
mp 20721 20870 20876
intro 20877
mp 19366 3976 3976
intro 20879
intro 20880
mp 20723 3976 20881
intro 20882
dne 20883
mp 19366 20878 20884
intro 20885
mp 20724 20886 3976
mp 20755 3976 20887
intro 20888
gen 20889
mp 20726 20753 20890
intro 20891
dne 20892
intro 20893
gen 20894
intro 20895
gen 20896
mp 20633 20707 20897
mp 3903 3976 20898
imp 3916 3439
imp 20900 89
imp 20901 89
imp 3221 20902
imp 20903 89
imp 20904 89
all 20905
imp 20906 89
imp 20907 89
all 20908
imp 20909 89
imp 20910 89
all 20911
imp 20912 89
* 848 6
+ 20914 849
= 1 20915
imp 20913 20916
all 20917
imp 3935 20918
all 20919
imp 3916 3352
imp 20921 89
imp 20922 89
imp 3221 20923
imp 20924 89
imp 20925 89
all 20926
imp 20927 89
imp 20928 89
all 20929
imp 20930 89
imp 20931 89
all 20932
imp 20933 89
* 848 0
+ 20935 849
= 1 20936
imp 20934 20937
all 20938
ind 3935
+ 51 848
= 20941 1
+ 51 20654
= 20936 1
+ 0 20943
spec 3 20943 3976
+ 0 849
= 20947 2
= 849 1
+ 20654 51
+ 20654 1
+ 51 216
= 20951 20952
spec 11822 51 11823
spec 20953 51 20954
s 20654
= 1 20950
= 20950 1
+ 20654 0
s 20959
= 20960 193
add0 20654
law 20962
refl 20960
law 20964
subst 20961 20959 20654 20963 20965
addS 20654 0
law 20967
subst 20958 20960 20956 20966 20968
refl 20950
law 20970
subst 20957 20950 20956 20969 20971
= 849 193
refl 849
law 20974
subst 20973 848 20654 20674 20975
subst 20949 20956 20950 20972 20976
subst 20949 20950 20943 20955 20977
refl 20947
law 20979
subst 20948 849 20943 20978 20980
+ 1 849
= 20936 20982
= 20935 1
* 20654 0
mul0 20654
law 20986
* 1 0
= 20935 20988
refl 20935
law 20990
subst 20989 848 20654 20674 20991
subst 20984 20985 0 20987 20992
refl 20936
law 20994
subst 20983 20935 0 20993 20995
subst 20944 20947 20945 20981 20996
subst 20944 20945 20943 20946 20997
subst 20937 20936 20943 20998 20995
= 20941 216
refl 20941
law 21001
subst 21000 848 20654 20674 21002
subst 20942 20943 20936 20999 21003
imp 3884 3393
imp 21005 89
imp 21006 89
imp 3221 21007
imp 21008 89
imp 21009 89
all 21010
imp 21011 89
imp 21012 89
all 21013
imp 21014 89
imp 21015 89
all 21016
imp 21017 89
= 1 20941
imp 21018 21019
spec 3902 51 3976
spec 21020 1 21021
imp 20934 21018
spec 3409 51 3976
spec 21023 1 21024
mp 20934 21025 3976
mp 21018 21022 21026
subst 104 20941 20936 21004 21027
intro 21028
gen 21029
mp 20939 20940 21030
imp 3916 3482
imp 21032 89
imp 21033 89
imp 3221 21034
imp 21035 89
imp 21036 89
all 21037
imp 21038 89
imp 21039 89
all 21040
imp 21041 89
imp 21042 89
all 21043
imp 21044 89
imp 3884 3536
imp 21046 89
imp 21047 89
imp 3221 21048
imp 21049 89
imp 21050 89
all 21051
imp 21052 89
imp 21053 89
all 21054
imp 21055 89
imp 21056 89
all 21057
imp 21058 89
imp 21059 89
imp 21045 21060
imp 21061 89
imp 21062 89
all 21063
imp 3916 3654
imp 21065 89
imp 21066 89
imp 3221 21067
imp 21068 89
imp 21069 89
all 21070
imp 21071 89
imp 21072 89
all 21073
imp 21074 89
imp 21075 89
all 21076
imp 21077 89
imp 3916 3790
imp 21079 89
imp 21080 89
imp 3221 21081
imp 21082 89
imp 21083 89
all 21084
imp 21085 89
imp 21086 89
all 21087
imp 21088 89
imp 21089 89
all 21090
imp 21091 89
imp 21092 21060
imp 21093 89
imp 21094 89
all 21095
imp 21096 89
imp 21078 21097
imp 21064 89
imp 20913 21099
all 21100
spec 3559 51 3976
spec 21101 5 21102
spec 21098 1 21103
mp 20913 21104 3976
* 848 168
+ 21106 849
= 5 21107
= 3899 1
* 848 17
+ 21110 849
+ 21111 848
* 848 112
+ 21113 849
+ 21114 848
= 21115 1
+ 17 17
+ 51 21117
+ 51 21118
+ 51 21119
+ 51 21120
+ 51 21121
* 848 222
+ 21123 849
= 1 21124
= 21124 1
+ 21119 20943
+ 112 112
+ 51 21128
+ 51 21129
+ 21130 20943
= 21131 1
+ 21118 20943
+ 51 21133
+ 21129 20943
+ 51 21135
= 21136 216
= 21135 1
+ 21117 20943
+ 51 21139
+ 21128 20943
+ 51 21141
= 21142 216
= 21141 1
+ 17 20763
+ 51 20807
+ 112 21146
= 21147 1
+ 17 20762
+ 51 21149
+ 112 20807
+ 51 21151
= 21152 216
= 21151 1
+ 17 18537
+ 51 21155
+ 112 18428
+ 51 21157
= 21158 216
spec 18432 17 18438
refl 21156
law 21161
subst 21159 21155 21118 21160 21162
spec 18432 18537 18438
subst 21154 21156 21119 21163 21164
refl 21150
law 21166
subst 21153 21149 21119 21165 21167
spec 18432 20762 18438
subst 21148 21150 21120 21168 21169
+ 17 20943
+ 17 21171
+ 112 20943
+ 112 21173
= 21174 113
= 21173 1
spec 18432 20654 18438
subst 21176 20771 20763 20786 21177
refl 21172
law 21179
subst 21175 21171 20763 21178 21180
+ 21128 1
+ 112 113
= 21182 21183
spec 18455 17 18456
spec 21184 20943 21185
subst 21144 21172 21145 21181 21186
subst 21144 21145 21120 21170 21187
refl 21140
law 21189
subst 21143 21139 21120 21188 21190
+ 21129 1
+ 51 21182
= 21192 21193
spec 11822 21117 11823
spec 21194 20943 21195
subst 21138 21140 21121 21191 21196
refl 21134
law 21198
subst 21137 21133 21121 21197 21199
+ 21130 1
+ 51 21192
= 21201 21202
spec 11822 21118 11823
spec 21203 20943 21204
subst 21132 21134 21122 21200 21205
+ 21119 849
+ 21130 849
= 21208 21201
refl 21207
law 21210
subst 21209 849 20943 20978 21211
= 21124 20982
= 21123 1
* 20654 18537
* 20654 18428
= 21216 1
+ 18537 18537
+ 18428 18428
= 21219 1
spec 20788 18537 20789
subst 21220 21156 21119 21163 21221
* 51 18537
+ 21223 21223
* 51 18428
+ 21225 21225
= 21226 1
+ 18537 21223
+ 18428 21225
= 21229 20787
= 21225 1
* 51 51
* 51 17
+ 21232 21233
* 51 112
+ 21232 21235
= 21236 1
+ 51 21233
+ 51 21235
= 21239 216
spec 56 17 3976
refl 21238
law 21242
subst 21240 21233 17 21241 21243
+ 1 21235
= 21236 21245
spec 56 51 3976
refl 21234
law 21248
subst 21246 21232 51 21247 21249
subst 21237 21238 18537 21244 21250
* 51 216
+ 21232 55
= 21252 21253
* 51 8
* 51 5
+ 21256 55
= 21255 21257
all 21258
spec 74 51 3976
spec 21259 51 21260
spec 21254 17 21261
subst 21231 21234 18537 21251 21262
refl 21228
law 21264
subst 21230 21223 18537 21263 21265
+ 1 21225
= 21226 21267
refl 21224
law 21269
subst 21268 21223 18537 21263 21270
subst 21227 21228 21218 21266 21271
* 20654 1
+ 55 55
= 21273 21274
* 11818 1
+ 55 59
= 21276 21277
all 21278
spec 80 51 3976
spec 21279 51 21280
spec 21275 18537 21281
subst 21217 21224 21218 21272 21282
subst 21217 21218 21119 21222 21283
* 20654 168
* 20654 222
= 21286 21273
refl 21285
law 21288
subst 21287 168 18537 18583 21289
* 1 222
= 21123 21291
refl 21106
law 21293
subst 21292 848 20654 20674 21294
subst 21214 21285 21215 21290 21295
subst 21214 21215 21119 21284 21296
refl 21107
law 21298
subst 21213 21106 21119 21297 21299
subst 21126 21207 21127 21212 21300
subst 21126 21127 21122 21206 21301
subst 21125 21107 21122 21302 21299
+ 21120 20654
+ 51 21130
+ 21305 20654
= 21306 1
+ 21119 20654
+ 51 21308
+ 21130 20654
+ 51 21310
= 21311 216
= 21310 1
+ 21118 20654
+ 51 21314
+ 21129 20654
+ 51 21316
= 21317 216
= 21316 1
+ 21117 20654
+ 51 21320
+ 21128 20654
+ 51 21322
= 21323 216
= 21322 1
+ 17 20770
+ 112 20772
= 21327 113
refl 21326
law 21329
subst 21328 20770 20762 20783 21330
spec 21184 20654 21185
subst 21325 21326 21149 21331 21332
subst 21325 21149 21119 21165 21333
refl 21321
law 21335
subst 21324 21320 21119 21334 21336
spec 21194 20654 21195
subst 21319 21321 21120 21337 21338
refl 21315
law 21340
subst 21318 21314 21120 21339 21341
spec 21203 20654 21204
subst 21313 21315 21121 21342 21343
refl 21309
law 21345
subst 21312 21308 21121 21344 21346
+ 21305 1
+ 51 21201
= 21348 21349
spec 11822 21119 11823
spec 21350 20654 21351
subst 21307 21309 21122 21347 21352
+ 21120 848
+ 21305 848
= 21355 21348
refl 21354
law 21357
subst 21356 848 20654 20674 21358
= 21115 20798
= 21114 1
+ 21117 849
+ 21128 849
= 21363 21182
refl 21362
law 21365
subst 21364 849 20943 20978 21366
= 21114 20982
= 21113 1
* 20654 17
* 20654 112
= 21371 1
+ 21233 21233
+ 21235 21235
= 21374 1
+ 17 21233
+ 112 21235
= 21377 113
refl 21376
law 21379
subst 21378 21233 17 21241 21380
= 21374 21245
refl 21373
law 21383
subst 21382 21233 17 21241 21384
subst 21375 21376 21117 21381 21385
spec 21275 17 21281
subst 21372 21373 21117 21386 21387
* 1 112
= 21113 21389
refl 21110
law 21391
subst 21390 848 20654 20674 21392
subst 21369 21370 21117 21388 21393
refl 21111
law 21395
subst 21368 21110 21117 21394 21396
subst 21361 21362 21139 21367 21397
subst 21361 21139 21120 21188 21398
refl 21112
law 21400
subst 21360 21111 21120 21399 21401
subst 21116 21354 21304 21359 21402
subst 21116 21304 21122 21353 21403
subst 21116 21122 21107 21303 21404
= 3899 20798
= 1 21114
imp 21092 21407
spec 21408 1 3976
mp 21045 21409 3976
refl 20798
law 21411
subst 21406 1 21111 21410 21412
subst 21109 21112 21107 21405 21413
spec 3902 1 3976
spec 3901 5 21415
mp 21059 21416 3976
subst 17505 20798 21107 21414 21417
intro 21418
mp 21059 3976 3976
intro 21420
intro 21421
mp 21061 3976 21422
intro 21423
dne 21424
mp 21059 21419 21425
intro 21426
mp 21045 3976 3976
intro 21428
intro 21429
mp 21061 3976 21430
intro 21431
dne 21432
mp 21045 21427 21433
intro 21434
mp 21062 21435 3976
mp 21108 3976 21436
intro 21437
gen 21438
mp 21064 21105 21439
intro 21440
dne 21441
intro 21442
gen 21443
intro 21444
gen 21445
mp 20920 21031 21446
mp 3936 20899 21447
intro 21448
mp 3939 20613 21449
intro 21450
mp 3942 20205 21451
intro 21452
mp 3945 19317 21453
intro 21454
mp 3948 18846 21455
intro 21456
mp 3951 18658 21457
intro 21458
mp 3954 18073 21459
intro 21460
intro 21461
mp 3936 21462 21447
intro 21463
mp 3903 21464 20898
intro 21465
mp 3872 21466 20612
intro 21467
mp 3818 21468 20204
intro 21469
mp 3812 21470 19316
intro 21471
mp 3744 21472 18845
intro 21473
mp 3724 21474 18657
intro 21475
mp 3713 21476 18058
intro 21477
mp 3679 21478 17462
intro 21479
mp 3674 21480 14907
intro 21481
mp 3608 21482 8936
intro 21483
mp 3605 21484 6222
intro 21485
= 562 127
imp 21487 89
all 21488
imp 21489 89
spec 181 112 3976
= 2 127
imp 21492 89
all 21493
imp 21494 89
= 1019 0
imp 21496 89
all 21497
imp 21498 89
imp 97 18916
imp 21499 21500
all 19787
spec 125 222 3976
spec 21502 0 21503
spec 21501 112 21504
mp 3564 21505 3976
spec 97 112 3976
mp 21495 21506 21507
mp 21490 21491 21508
intro 21509
dne 21510
intro 21511
intro 21512
gen 21513
gen 21514
gen 21515
gen 21516
gen 21517
gen 21518
mp 3572 21486 21519
intro 21520
mp 3560 21521 17176
intro 21522
mp 3410 21523 16013
intro 21524
mp 3323 21525 15247
intro 21526
= 1733 943
imp 21528 89
all 21529
imp 21530 89
imp 21531 89
imp 941 21532
imp 21533 89
= 1733 958
imp 21535 89
all 21536
imp 21537 89
imp 21538 89
imp 956 21539
imp 21540 89
= 1733 973
imp 21542 89
all 21543
imp 21544 89
imp 21545 89
imp 971 21546
imp 21547 89
imp 21548 89
imp 21541 21549
imp 21550 89
imp 21551 89
imp 21534 21552
imp 21553 89
= 2528 1853
imp 21555 89
all 21556
imp 21557 89
imp 21558 89
imp 1852 21559
imp 21560 89
= 2528 1865
imp 21562 89
all 21563
imp 21564 89
imp 21565 89
imp 1864 21566
imp 21567 89
= 2528 1877
imp 21569 89
all 21570
imp 21571 89
imp 21572 89
imp 1876 21573
imp 21574 89
imp 21575 89
imp 21568 21576
imp 21577 89
imp 21578 89
imp 21561 21579
imp 21580 89
imp 21581 89
imp 1667 21582
imp 21583 89
imp 21584 89
all 21585
imp 21586 89
imp 1660 21587
imp 1663 21588
all 21589
= 7426 1904
imp 21591 89
all 21592
imp 21593 89
imp 21594 89
imp 1903 21595
imp 21596 89
= 7426 1550
imp 21598 89
all 21599
imp 21600 89
imp 21601 89
imp 1548 21602
imp 21603 89
= 7426 1565
imp 21605 89
all 21606
imp 21607 89
imp 21608 89
imp 1563 21609
imp 21610 89
imp 21611 89
imp 21604 21612
imp 21613 89
imp 21614 89
imp 21597 21615
imp 21616 89
imp 21617 89
imp 1724 21618
imp 21619 89
imp 21620 89
all 21621
imp 21622 89
= 7426 1535
imp 21624 89
all 21625
imp 21626 89
imp 21627 89
imp 1533 21628
imp 21629 89
= 7426 1924
imp 21631 89
all 21632
imp 21633 89
imp 21634 89
imp 1923 21635
imp 21636 89
= 7426 1936
imp 21638 89
all 21639
imp 21640 89
imp 21641 89
imp 1935 21642
imp 21643 89
imp 21644 89
imp 21637 21645
imp 21646 89
imp 21647 89
imp 21630 21648
imp 21649 89
imp 21650 89
imp 1724 21651
imp 21652 89
imp 21653 89
all 21654
imp 21655 89
imp 21656 89
imp 21623 21657
imp 21658 89
imp 21659 89
all 21660
imp 21661 89
imp 1663 21662
imp 1720 21663
all 21664
all 21665
imp 21666 89
imp 21590 21667
imp 21668 89
imp 21669 89
imp 1662 21670
imp 21671 89
imp 21554 21672
imp 567 21673
all 21674
all 21675
all 21676
all 21677
= 739 3371
imp 21679 89
all 21680
imp 21681 89
imp 21682 89
imp 3370 21683
imp 21684 89
= 739 3513
imp 21686 89
all 21687
imp 21688 89
imp 21689 89
imp 3512 21690
imp 21691 89
= 665 3253
imp 21693 89
all 21694
imp 21695 89
+ 3258 112
= 739 21697
imp 21698 89
all 21699
imp 21700 89
imp 21701 89
imp 21696 21702
imp 21703 89
imp 21704 89
imp 21692 21705
imp 21706 89
imp 21707 89
imp 21685 21708
imp 21709 89
imp 21710 89
imp 21678 21711
imp 21712 89
imp 21713 89
all 21714
imp 21715 89
imp 21716 89
all 21717
imp 21718 89
spec 3282 512 3976
imp 567 2651
all 21721
all 21722
all 21723
all 21724
imp 21725 1510
imp 21726 89
imp 21727 89
all 21728
imp 21729 89
spec 21717 364 3976
imp 2966 3211
all 21732
all 21733
all 21734
all 21735
imp 986 89
imp 21736 21737
imp 21738 89
spec 21728 112 3976
= 1019 798
imp 21741 89
all 21742
imp 21743 89
* 8509 861
s 21745
= 562 21746
imp 21747 89
all 21748
imp 21749 89
* 1 21746
+ 21751 127
= 1098 21752
imp 21753 89
all 21754
imp 21755 89
imp 21756 89
imp 21750 21757
imp 21758 89
* 8526 861
s 21760
= 665 21761
imp 21762 89
all 21763
imp 21764 89
* 1 21761
+ 21766 112
= 1098 21767
imp 21768 89
all 21769
imp 21770 89
imp 21771 89
imp 21765 21772
imp 21773 89
* 8543 861
s 21775
= 7 21776
imp 21777 89
all 21778
imp 21779 89
* 1 21776
+ 21781 5
= 1098 21782
imp 21783 89
all 21784
imp 21785 89
imp 21786 89
imp 21780 21787
imp 21788 89
imp 21789 89
imp 21774 21790
imp 21791 89
imp 21792 89
imp 21759 21793
imp 21794 89
imp 4468 18104
imp 15148 2519
imp 21797 89
imp 21798 89
all 21799
imp 21800 89
imp 4468 21801
imp 4534 21802
all 21803
= 364 6
= 7 739
imp 21806 89
all 21807
imp 21808 89
= 3749 2530
imp 21810 89
all 21811
imp 21812 89
+ 2536 690
= 2535 21814
imp 21815 89
all 21816
imp 21817 89
imp 21818 89
imp 21813 21819
imp 21820 89
imp 21821 2578
imp 21822 89
imp 21823 89
imp 21809 21824
imp 21825 89
imp 21826 89
all 21827
imp 21828 89
imp 21809 2629
imp 21830 89
imp 21831 89
all 21832
imp 21833 89
imp 21834 89
imp 21829 21835
imp 21836 89
imp 21837 89
all 21838
imp 21839 89
imp 4534 21840
imp 21805 21841
all 21842
all 21843
imp 21844 89
imp 21804 21845
imp 21846 89
imp 21847 89
imp 21796 21848
imp 21849 89
imp 21795 21850
imp 21744 21851
= 1265 861
imp 21853 89
all 21854
imp 21855 89
* 1021 1098
s 21857
= 1019 21858
imp 21859 89
all 21860
imp 21861 89
* 1 21858
+ 21863 364
= 1733 21864
imp 21865 89
all 21866
imp 21867 89
imp 21868 89
imp 21862 21869
imp 21870 89
* 1038 1098
s 21872
= 169 21873
imp 21874 89
all 21875
imp 21876 89
* 1 21873
+ 21878 17
= 1733 21879
imp 21880 89
all 21881
imp 21882 89
imp 21883 89
imp 21877 21884
imp 21885 89
* 1055 1098
s 21887
= 7 21888
imp 21889 89
all 21890
imp 21891 89
* 1 21888
+ 21893 5
= 1733 21894
imp 21895 89
all 21896
imp 21897 89
imp 21898 89
imp 21892 21899
imp 21900 89
imp 21901 89
imp 21886 21902
imp 21903 89
imp 21904 89
imp 21871 21905
imp 21906 89
imp 4914 1661
imp 1724 7411
imp 21909 89
imp 21910 89
all 21911
imp 21912 89
imp 1660 21913
imp 4975 21914
all 21915
= 512 6
= 7 798
imp 21918 89
all 21919
imp 21920 89
= 6717 7421
imp 21922 89
all 21923
imp 21924 89
+ 7427 739
= 7426 21926
imp 21927 89
all 21928
imp 21929 89
imp 21930 89
imp 21925 21931
imp 21932 89
imp 21933 7469
imp 21934 89
imp 21935 89
imp 21921 21936
imp 21937 89
imp 21938 89
all 21939
imp 21940 89
imp 21921 7520
imp 21942 89
imp 21943 89
all 21944
imp 21945 89
imp 21946 89
imp 21941 21947
imp 21948 89
imp 21949 89
all 21950
imp 21951 89
imp 1663 21952
imp 21917 21953
all 21954
all 21955
imp 21956 89
imp 21916 21957
imp 21958 89
imp 21959 89
imp 21908 21960
imp 21961 89
imp 21907 21962
imp 21856 21963
all 21964
= 1726 1098
imp 21966 89
all 21967
imp 21968 89
* 1266 1733
s 21970
= 665 21971
imp 21972 89
all 21973
imp 21974 89
* 1 21971
+ 21976 112
= 2050 21977
imp 21978 89
all 21979
imp 21980 89
imp 21981 89
imp 21975 21982
imp 21983 89
* 1283 1733
s 21985
= 169 21986
imp 21987 89
all 21988
imp 21989 89
* 1 21986
+ 21991 17
= 2050 21992
imp 21993 89
all 21994
imp 21995 89
imp 21996 89
imp 21990 21997
imp 21998 89
* 1300 1733
s 22000
= 7 22001
imp 22002 89
all 22003
imp 22004 89
* 1 22001
+ 22006 5
= 2050 22007
imp 22008 89
all 22009
imp 22010 89
imp 22011 89
imp 22005 22012
imp 22013 89
imp 22014 89
imp 21999 22015
imp 22016 89
imp 22017 89
imp 21984 22018
imp 22019 89
imp 21809 7650
imp 22021 89
imp 22022 89
all 22023
imp 22024 89
imp 1660 22025
imp 1663 22026
all 22027
= 7 861
imp 22029 89
all 22030
imp 22031 89
imp 22032 7711
imp 22033 89
imp 22034 89
all 22035
imp 22036 89
imp 22032 7759
imp 22038 89
imp 22039 89
all 22040
imp 22041 89
imp 22042 89
imp 22037 22043
imp 22044 89
imp 22045 89
all 22046
imp 22047 89
imp 1663 22048
imp 1720 22049
all 22050
all 22051
imp 22052 89
imp 22028 22053
imp 22054 89
imp 22055 89
imp 1662 22056
imp 22057 89
imp 22020 22058
imp 21969 22059
all 22060
all 22061
= 562 1733
imp 22063 89
all 22064
imp 22065 89
imp 22066 8036
all 22067
all 22068
all 22069
spec 22070 112 3976
spec 22062 17 22071
spec 21965 5 22072
spec 21852 1 22073
= 3749 739
imp 22075 89
all 22076
imp 22077 89
= 1019 6472
imp 22079 89
all 22080
imp 22081 89
imp 11161 18916
imp 22082 22083
spec 21502 1725 21503
spec 22084 690 22085
mp 2966 22086 3976
mp 22078 22087 3976
mp 2987 22074 22088
mp 3038 22089 3976
intro 22090
intro 22091
gen 22092
gen 22093
gen 22094
gen 22095
mp 21736 3976 22096
mp 986 22097 3976
intro 22098
mp 21739 21740 22099
intro 22100
mp 21730 21731 22101
intro 22102
mp 21719 21720 22103
intro 22104
intro 22105
intro 22106
intro 22107
gen 22108
gen 22109
gen 22110
gen 22111
gen 22112
gen 22113
gen 22114
mp 3294 21527 22115
intro 22116
= 112 519
imp 22118 89
= 128 690
imp 22120 89
all 22121
imp 22122 89
= 169 11358
imp 22124 89
all 22125
imp 22126 89
imp 8789 1107
imp 22127 22128
all 22129
all 22130
= 169 11474
imp 22132 89
all 22133
imp 22134 89
imp 12979 7807
imp 22135 22136
all 22137
all 22138
= 11832 739
imp 22140 89
all 22141
imp 22142 89
imp 15148 7411
imp 22144 89
imp 22145 89
all 22146
imp 22147 89
imp 4468 22148
imp 4534 22149
all 22150
= 3749 7421
imp 22152 89
all 22153
imp 22154 89
+ 7427 690
= 7426 22156
imp 22157 89
all 22158
imp 22159 89
imp 22160 89
imp 22155 22161
imp 22162 89
imp 22163 7469
imp 22164 89
imp 22165 89
imp 21809 22166
imp 22167 89
imp 22168 89
all 22169
imp 22170 89
imp 21809 7520
imp 22172 89
imp 22173 89
all 22174
imp 22175 89
imp 22176 89
imp 22171 22177
imp 22178 89
imp 22179 89
all 22180
imp 22181 89
imp 4534 22182
imp 21805 22183
all 22184
all 22185
imp 22186 89
imp 22151 22187
imp 22188 89
imp 22189 89
imp 21796 22190
imp 22191 89
imp 15148 3081
imp 22193 89
imp 22194 89
all 22195
imp 22196 89
imp 4468 22197
imp 4534 22198
all 22199
= 3749 3091
imp 22201 89
all 22202
imp 22203 89
+ 3096 690
= 2528 22205
imp 22206 89
all 22207
imp 22208 89
imp 22209 89
imp 22204 22210
imp 22211 89
imp 22212 3138
imp 22213 89
imp 22214 89
imp 21809 22215
imp 22216 89
imp 22217 89
all 22218
imp 22219 89
imp 21809 3189
imp 22221 89
imp 22222 89
all 22223
imp 22224 89
imp 22225 89
imp 22220 22226
imp 22227 89
imp 22228 89
all 22229
imp 22230 89
imp 4534 22231
imp 21805 22232
all 22233
all 22234
imp 22235 89
imp 22200 22236
imp 22237 89
imp 22238 89
imp 21796 22239
imp 22240 89
imp 22192 22241
imp 22143 22242
imp 22139 22243
* 849 1098
= 169 22245
imp 22246 89
all 22247
imp 22248 89
imp 13412 8789
imp 22249 22250
all 22251
all 22252
= 11901 798
imp 22254 89
all 22255
imp 22256 89
imp 1724 7650
imp 22258 89
imp 22259 89
all 22260
imp 22261 89
imp 1660 22262
imp 4975 22263
all 22264
= 6717 7660
imp 22266 89
all 22267
imp 22268 89
+ 7666 739
= 7665 22270
imp 22271 89
all 22272
imp 22273 89
imp 22274 89
imp 22269 22275
imp 22276 89
imp 22277 7708
imp 22278 89
imp 22279 89
imp 21921 22280
imp 22281 89
imp 22282 89
all 22283
imp 22284 89
imp 21921 7759
imp 22286 89
imp 22287 89
all 22288
imp 22289 89
imp 22290 89
imp 22285 22291
imp 22292 89
imp 22293 89
all 22294
imp 22295 89
imp 1663 22296
imp 21917 22297
all 22298
all 22299
imp 22300 89
imp 22265 22301
imp 22302 89
imp 22303 89
imp 21908 22304
imp 22305 89
imp 1724 2519
imp 22307 89
imp 22308 89
all 22309
imp 22310 89
imp 1660 22311
imp 4975 22312
all 22313
= 6717 2530
imp 22315 89
all 22316
imp 22317 89
+ 2536 739
= 2535 22319
imp 22320 89
all 22321
imp 22322 89
imp 22323 89
imp 22318 22324
imp 22325 89
imp 22326 2578
imp 22327 89
imp 22328 89
imp 21921 22329
imp 22330 89
imp 22331 89
all 22332
imp 22333 89
imp 21921 2629
imp 22335 89
imp 22336 89
all 22337
imp 22338 89
imp 22339 89
imp 22334 22340
imp 22341 89
imp 22342 89
all 22343
imp 22344 89
imp 1663 22345
imp 21917 22346
all 22347
all 22348
imp 22349 89
imp 22314 22350
imp 22351 89
imp 22352 89
imp 21908 22353
imp 22354 89
imp 22306 22355
imp 22257 22356
imp 22253 22357
all 22358
* 849 1733
= 169 22360
imp 22361 89
all 22362
imp 22363 89
imp 13439 12979
imp 22364 22365
all 22366
all 22367
+ 519 1
= 22369 861
imp 22370 89
all 22371
imp 22372 89
imp 21809 7905
imp 22374 89
imp 22375 89
all 22376
imp 22377 89
imp 1660 22378
imp 1663 22379
all 22380
imp 22032 7966
imp 22382 89
imp 22383 89
all 22384
imp 22385 89
imp 22032 8014
imp 22387 89
imp 22388 89
all 22389
imp 22390 89
imp 22391 89
imp 22386 22392
imp 22393 89
imp 22394 89
all 22395
imp 22396 89
imp 1663 22397
imp 1720 22398
all 22399
all 22400
imp 22401 89
imp 22381 22402
imp 22403 89
imp 22404 89
imp 1662 22405
imp 22406 89
imp 21809 7411
imp 22408 89
imp 22409 89
all 22410
imp 22411 89
imp 1660 22412
imp 1663 22413
all 22414
imp 22032 7472
imp 22416 89
imp 22417 89
all 22418
imp 22419 89
imp 22032 7520
imp 22421 89
imp 22422 89
all 22423
imp 22424 89
imp 22425 89
imp 22420 22426
imp 22427 89
imp 22428 89
all 22429
imp 22430 89
imp 1663 22431
imp 1720 22432
all 22433
all 22434
imp 22435 89
imp 22415 22436
imp 22437 89
imp 22438 89
imp 1662 22439
imp 22440 89
imp 22407 22441
imp 22373 22442
imp 22368 22443
all 22444
all 22445
* 849 2050
= 169 22447
imp 22448 89
all 22449
imp 22450 89
* 168 7426
s 22452
= 7 22453
imp 22454 89
all 22455
imp 22456 89
* 1 22453
+ 22458 5
= 7665 22459
imp 22460 89
all 22461
imp 22462 89
imp 22463 89
imp 22457 22464
imp 22465 89
imp 22466 13412
imp 22451 22467
all 22468
all 22469
= 128 1098
imp 22471 89
all 22472
imp 22473 89
imp 13983 7780
imp 22474 22475
imp 22470 22476
all 22477
all 22478
all 22479
* 168 7665
s 22481
= 7 22482
imp 22483 89
all 22484
imp 22485 89
* 1 22482
+ 22487 5
= 7920 22488
imp 22489 89
all 22490
imp 22491 89
imp 22492 89
imp 22486 22493
imp 22494 89
imp 22495 13439
imp 854 22496
all 22497
all 22498
imp 14240 8035
imp 1391 22500
imp 22499 22501
all 22502
all 22503
all 22504
all 22505
* 168 7920
s 22507
= 7 22508
imp 22509 89
all 22510
imp 22511 89
* 1 22508
+ 22513 5
= 8123 22514
imp 22515 89
all 22516
imp 22517 89
imp 22518 89
imp 22512 22519
imp 22520 89
= 7665 741
imp 22522 89
all 22523
imp 22524 89
imp 22525 89
imp 738 22526
imp 22527 89
imp 22521 22528
imp 854 22529
all 22530
all 22531
= 7665 1853
imp 22533 89
all 22534
imp 22535 89
imp 22536 89
imp 1852 22537
imp 22538 89
= 7665 1865
imp 22540 89
all 22541
imp 22542 89
imp 22543 89
imp 1864 22544
imp 22545 89
= 7665 1877
imp 22547 89
all 22548
imp 22549 89
imp 22550 89
imp 1876 22551
imp 22552 89
imp 22553 89
imp 22546 22554
imp 22555 89
imp 22556 89
imp 22539 22557
imp 22558 89
imp 22559 89
imp 1667 22560
imp 22561 89
imp 22562 89
all 22563
imp 22564 89
imp 1660 22565
imp 1663 22566
all 22567
= 8123 1904
imp 22569 89
all 22570
imp 22571 89
imp 22572 89
imp 1903 22573
imp 22574 89
= 8123 1550
imp 22576 89
all 22577
imp 22578 89
imp 22579 89
imp 1548 22580
imp 22581 89
= 8123 1565
imp 22583 89
all 22584
imp 22585 89
imp 22586 89
imp 1563 22587
imp 22588 89
imp 22589 89
imp 22582 22590
imp 22591 89
imp 22592 89
imp 22575 22593
imp 22594 89
imp 22595 89
imp 1724 22596
imp 22597 89
imp 22598 89
all 22599
imp 22600 89
= 8123 1535
imp 22602 89
all 22603
imp 22604 89
imp 22605 89
imp 1533 22606
imp 22607 89
= 8123 1924
imp 22609 89
all 22610
imp 22611 89
imp 22612 89
imp 1923 22613
imp 22614 89
= 8123 1936
imp 22616 89
all 22617
imp 22618 89
imp 22619 89
imp 1935 22620
imp 22621 89
imp 22622 89
imp 22615 22623
imp 22624 89
imp 22625 89
imp 22608 22626
imp 22627 89
imp 22628 89
imp 1724 22629
imp 22630 89
imp 22631 89
all 22632
imp 22633 89
imp 22634 89
imp 22601 22635
imp 22636 89
imp 22637 89
all 22638
imp 22639 89
imp 1663 22640
imp 1720 22641
all 22642
all 22643
imp 22644 89
imp 22568 22645
imp 22646 89
imp 22647 89
imp 1662 22648
imp 22649 89
imp 14606 22650
imp 1391 22651
imp 22532 22652
all 22653
all 22654
all 22655
all 22656
all 22657
* 168 8123
s 22659
= 7 22660
imp 22661 89
all 22662
imp 22663 89
* 1 22660
+ 22665 5
= 14125 22666
imp 22667 89
all 22668
imp 22669 89
imp 22670 89
imp 22664 22671
imp 22672 89
imp 22673 748
imp 854 22674
all 22675
all 22676
= 169 14120
imp 22678 89
all 22679
imp 22680 89
+ 14126 17
= 14125 22682
imp 22683 89
all 22684
imp 22685 89
imp 22686 89
imp 22681 22687
imp 22688 89
= 1680 14136
imp 22690 89
all 22691
imp 22692 89
+ 14141 51
= 14125 22694
imp 22695 89
all 22696
imp 22697 89
imp 22698 89
imp 22693 22699
imp 22700 89
= 665 14151
imp 22702 89
all 22703
imp 22704 89
+ 14156 112
= 14125 22706
imp 22707 89
all 22708
imp 22709 89
imp 22710 89
imp 22705 22711
imp 22712 89
imp 22713 89
imp 22701 22714
imp 22715 89
imp 22716 89
imp 22689 22717
imp 22718 89
imp 22719 89
imp 1667 22720
imp 22721 89
imp 22722 89
all 22723
imp 22724 89
imp 1660 22725
imp 1663 22726
all 22727
* 1397 14491
s 22729
= 1726 22730
imp 22731 89
all 22732
imp 22733 89
* 1 22730
+ 22735 519
= 14695 22736
imp 22737 89
all 22738
imp 22739 89
imp 22740 89
imp 22734 22741
imp 22742 89
* 1414 14491
s 22744
= 665 22745
imp 22746 89
all 22747
imp 22748 89
* 1 22745
+ 22750 112
= 14695 22751
imp 22752 89
all 22753
imp 22754 89
imp 22755 89
imp 22749 22756
imp 22757 89
* 1431 14491
s 22759
= 169 22760
imp 22761 89
all 22762
imp 22763 89
* 1 22760
+ 22765 17
= 14695 22766
imp 22767 89
all 22768
imp 22769 89
imp 22770 89
imp 22764 22771
imp 22772 89
imp 22773 89
imp 22758 22774
imp 22775 89
imp 22776 89
imp 22743 22777
imp 22778 89
imp 22779 89
imp 1724 22780
imp 22781 89
imp 22782 89
all 22783
imp 22784 89
= 562 22730
imp 22786 89
all 22787
imp 22788 89
+ 22735 127
= 14695 22790
imp 22791 89
all 22792
imp 22793 89
imp 22794 89
imp 22789 22795
imp 22796 89
= 169 22745
imp 22798 89
all 22799
imp 22800 89
+ 22750 17
= 14695 22802
imp 22803 89
all 22804
imp 22805 89
imp 22806 89
imp 22801 22807
imp 22808 89
= 1019 22760
imp 22810 89
all 22811
imp 22812 89
+ 22765 364
= 14695 22814
imp 22815 89
all 22816
imp 22817 89
imp 22818 89
imp 22813 22819
imp 22820 89
imp 22821 89
imp 22809 22822
imp 22823 89
imp 22824 89
imp 22797 22825
imp 22826 89
imp 22827 89
imp 1724 22828
imp 22829 89
imp 22830 89
all 22831
imp 22832 89
imp 22833 89
imp 22785 22834
imp 22835 89
imp 22836 89
all 22837
imp 22838 89
imp 1663 22839
imp 1720 22840
all 22841
all 22842
imp 22843 89
imp 22728 22844
imp 22845 89
imp 22846 89
imp 1662 22847
imp 22848 89
imp 22849 1971
imp 1391 22850
imp 22677 22851
all 22852
all 22853
all 22854
all 22855
all 22856
all 22857
= 14491 863
imp 22859 89
all 22860
imp 22861 89
imp 22862 89
imp 860 22863
imp 22864 89
imp 22865 748
imp 854 22866
all 22867
all 22868
= 14491 1672
imp 22870 89
all 22871
imp 22872 89
imp 22873 89
imp 1671 22874
imp 22875 89
= 14491 1685
imp 22877 89
all 22878
imp 22879 89
imp 22880 89
imp 1684 22881
imp 22882 89
= 14491 1697
imp 22884 89
all 22885
imp 22886 89
imp 22887 89
imp 1696 22888
imp 22889 89
imp 22890 89
imp 22883 22891
imp 22892 89
imp 22893 89
imp 22876 22894
imp 22895 89
imp 22896 89
imp 1667 22897
imp 22898 89
imp 22899 89
all 22900
imp 22901 89
imp 1660 22902
imp 1663 22903
all 22904
v n24
= 22906 1735
imp 22907 89
all 22908
imp 22909 89
imp 22910 89
imp 1732 22911
imp 22912 89
= 22906 1750
imp 22914 89
all 22915
imp 22916 89
imp 22917 89
imp 1748 22918
imp 22919 89
= 22906 1765
imp 22921 89
all 22922
imp 22923 89
imp 22924 89
imp 1763 22925
imp 22926 89
imp 22927 89
imp 22920 22928
imp 22929 89
imp 22930 89
imp 22913 22931
imp 22932 89
imp 22933 89
imp 1724 22934
imp 22935 89
imp 22936 89
all 22937
imp 22938 89
= 22906 1789
imp 22940 89
all 22941
imp 22942 89
imp 22943 89
imp 1788 22944
imp 22945 89
= 22906 1801
imp 22947 89
all 22948
imp 22949 89
imp 22950 89
imp 1800 22951
imp 22952 89
= 22906 1813
imp 22954 89
all 22955
imp 22956 89
imp 22957 89
imp 1812 22958
imp 22959 89
imp 22960 89
imp 22953 22961
imp 22962 89
imp 22963 89
imp 22946 22964
imp 22965 89
imp 22966 89
imp 1724 22967
imp 22968 89
imp 22969 89
all 22970
imp 22971 89
imp 22972 89
imp 22939 22973
imp 22974 89
imp 22975 89
all 22976
imp 22977 89
imp 1663 22978
imp 1720 22979
all 22980
all 22981
imp 22982 89
imp 22905 22983
imp 22984 89
imp 22985 89
imp 1662 22986
imp 22987 89
imp 22988 1971
imp 1391 22989
imp 22869 22990
all 22991
all 22992
all 22993
all 22994
all 22995
all 22996
all 22997
spec 1982 861 3976
spec 22998 798 22999
spec 22858 739 23000
spec 22658 690 23001
spec 22506 519 23002
spec 22480 112 23003
spec 22446 17 23004
spec 22359 5 23005
spec 22244 1 23006
mp 22131 23007 3976
= 128 561
imp 23009 89
all 23010
imp 23011 89
= 11832 563
imp 23013 89
all 23014
imp 23015 89
= 11832 5
imp 23017 89
all 23018
imp 23019 89
imp 18916 23020
imp 23016 23021
= 11901 17
imp 23023 89
all 23024
imp 23025 89
= 11901 5
imp 23027 89
all 23028
imp 23029 89
imp 108 23030
imp 23026 23031
all 23032
spec 125 112 3976
spec 23033 222 23034
spec 23022 519 23035
spec 102 112 3976
mp 23012 23036 23037
mp 2782 23038 3976
mp 22123 23008 23039
= 1019 739
imp 23041 89
all 23042
imp 23043 89
* 8509 1098
s 23045
= 562 23046
imp 23047 89
all 23048
imp 23049 89
* 1 23046
+ 23051 127
= 1733 23052
imp 23053 89
all 23054
imp 23055 89
imp 23056 89
imp 23050 23057
imp 23058 89
* 8526 1098
s 23060
= 665 23061
imp 23062 89
all 23063
imp 23064 89
* 1 23061
+ 23066 112
= 1733 23067
imp 23068 89
all 23069
imp 23070 89
imp 23071 89
imp 23065 23072
imp 23073 89
* 8543 1098
s 23075
= 7 23076
imp 23077 89
all 23078
imp 23079 89
* 1 23076
+ 23081 5
= 1733 23082
imp 23083 89
all 23084
imp 23085 89
imp 23086 89
imp 23080 23087
imp 23088 89
imp 23089 89
imp 23074 23090
imp 23091 89
imp 23092 89
imp 23059 23093
imp 23094 89
imp 23095 22192
imp 23044 23096
= 1265 798
imp 23098 89
all 23099
imp 23100 89
* 1021 1733
s 23102
= 1019 23103
imp 23104 89
all 23105
imp 23106 89
* 1 23103
+ 23108 364
= 2050 23109
imp 23110 89
all 23111
imp 23112 89
imp 23113 89
imp 23107 23114
imp 23115 89
* 1038 1733
s 23117
= 169 23118
imp 23119 89
all 23120
imp 23121 89
* 1 23118
+ 23123 17
= 2050 23124
imp 23125 89
all 23126
imp 23127 89
imp 23128 89
imp 23122 23129
imp 23130 89
* 1055 1733
s 23132
= 7 23133
imp 23134 89
all 23135
imp 23136 89
* 1 23133
+ 23138 5
= 2050 23139
imp 23140 89
all 23141
imp 23142 89
imp 23143 89
imp 23137 23144
imp 23145 89
imp 23146 89
imp 23131 23147
imp 23148 89
imp 23149 89
imp 23116 23150
imp 23151 89
imp 23152 22306
imp 23101 23153
all 23154
= 1726 861
imp 23156 89
all 23157
imp 23158 89
* 1266 2050
s 23160
= 665 23161
imp 23162 89
all 23163
imp 23164 89
* 1 23161
+ 23166 112
= 2528 23167
imp 23168 89
all 23169
imp 23170 89
imp 23171 89
imp 23165 23172
imp 23173 89
* 1283 2050
s 23175
= 169 23176
imp 23177 89
all 23178
imp 23179 89
* 1 23176
+ 23181 17
= 2528 23182
imp 23183 89
all 23184
imp 23185 89
imp 23186 89
imp 23180 23187
imp 23188 89
* 1300 2050
s 23190
= 7 23191
imp 23192 89
all 23193
imp 23194 89
* 1 23191
+ 23196 5
= 2528 23197
imp 23198 89
all 23199
imp 23200 89
imp 23201 89
imp 23195 23202
imp 23203 89
imp 23204 89
imp 23189 23205
imp 23206 89
imp 23207 89
imp 23174 23208
imp 23209 89
imp 23210 22407
imp 23159 23211
all 23212
all 23213
= 562 1098
imp 23215 89
all 23216
imp 23217 89
imp 23218 13984
all 23219
all 23220
all 23221
spec 23222 112 3976
spec 23214 17 23223
spec 23155 5 23224
spec 23097 1 23225
mp 2782 23226 3976
* 8509 798
s 23228
= 562 23229
imp 23230 89
all 23231
imp 23232 89
* 1 23229
+ 23234 127
= 861 23235
imp 23236 89
all 23237
imp 23238 89
imp 23239 89
imp 23233 23240
imp 23241 89
* 8526 798
s 23243
= 665 23244
imp 23245 89
all 23246
imp 23247 89
* 1 23244
+ 23249 112
= 861 23250
imp 23251 89
all 23252
imp 23253 89
imp 23254 89
imp 23248 23255
imp 23256 89
* 8543 798
s 23258
= 7 23259
imp 23260 89
all 23261
imp 23262 89
* 1 23259
+ 23264 5
= 861 23265
imp 23266 89
all 23267
imp 23268 89
imp 23269 89
imp 23263 23270
imp 23271 89
imp 23272 89
imp 23257 23273
imp 23274 89
imp 23275 89
imp 23242 23276
imp 23277 89
imp 23278 23095
imp 23044 23279
imp 22139 23280
* 1021 861
s 23282
= 1019 23283
imp 23284 89
all 23285
imp 23286 89
* 1 23283
+ 23288 364
= 1098 23289
imp 23290 89
all 23291
imp 23292 89
imp 23293 89
imp 23287 23294
imp 23295 89
* 1038 861
s 23297
= 169 23298
imp 23299 89
all 23300
imp 23301 89
* 1 23298
+ 23303 17
= 1098 23304
imp 23305 89
all 23306
imp 23307 89
imp 23308 89
imp 23302 23309
imp 23310 89
* 1055 861
s 23312
= 7 23313
imp 23314 89
all 23315
imp 23316 89
* 1 23313
+ 23318 5
= 1098 23319
imp 23320 89
all 23321
imp 23322 89
imp 23323 89
imp 23317 23324
imp 23325 89
imp 23326 89
imp 23311 23327
imp 23328 89
imp 23329 89
imp 23296 23330
imp 23331 89
imp 23332 23152
imp 23101 23333
imp 22253 23334
all 23335
* 1266 1098
s 23337
= 665 23338
imp 23339 89
all 23340
imp 23341 89
* 1 23338
+ 23343 112
= 1733 23344
imp 23345 89
all 23346
imp 23347 89
imp 23348 89
imp 23342 23349
imp 23350 89
* 1283 1098
s 23352
= 169 23353
imp 23354 89
all 23355
imp 23356 89
* 1 23353
+ 23358 17
= 1733 23359
imp 23360 89
all 23361
imp 23362 89
imp 23363 89
imp 23357 23364
imp 23365 89
* 1300 1098
s 23367
= 7 23368
imp 23369 89
all 23370
imp 23371 89
* 1 23368
+ 23373 5
= 1733 23374
imp 23375 89
all 23376
imp 23377 89
imp 23378 89
imp 23372 23379
imp 23380 89
imp 23381 89
imp 23366 23382
imp 23383 89
imp 23384 89
imp 23351 23385
imp 23386 89
imp 23387 23210
imp 23159 23388
imp 22368 23389
all 23390
all 23391
imp 7607 13811
imp 23218 23393
imp 22470 23394
all 23395
all 23396
all 23397
imp 7862 14067
imp 878 23399
imp 22499 23400
all 23401
all 23402
all 23403
all 23404
= 2535 943
imp 23406 89
all 23407
imp 23408 89
imp 23409 89
imp 941 23410
imp 23411 89
= 2535 958
imp 23413 89
all 23414
imp 23415 89
imp 23416 89
imp 956 23417
imp 23418 89
= 2535 973
imp 23420 89
all 23421
imp 23422 89
imp 23423 89
imp 971 23424
imp 23425 89
imp 23426 89
imp 23419 23427
imp 23428 89
imp 23429 89
imp 23412 23430
imp 23431 89
imp 23432 14433
imp 878 23433
imp 22532 23434
all 23435
all 23436
all 23437
all 23438
all 23439
* 880 7665
s 23441
= 665 23442
imp 23443 89
all 23444
imp 23445 89
* 1 23442
+ 23447 112
= 7920 23448
imp 23449 89
all 23450
imp 23451 89
imp 23452 89
imp 23446 23453
imp 23454 89
* 897 7665
s 23456
= 169 23457
imp 23458 89
all 23459
imp 23460 89
* 1 23457
+ 23462 17
= 7920 23463
imp 23464 89
all 23465
imp 23466 89
imp 23467 89
imp 23461 23468
imp 23469 89
* 914 7665
s 23471
= 7 23472
imp 23473 89
all 23474
imp 23475 89
* 1 23472
+ 23477 5
= 7920 23478
imp 23479 89
all 23480
imp 23481 89
imp 23482 89
imp 23476 23483
imp 23484 89
imp 23485 89
imp 23470 23486
imp 23487 89
imp 23488 89
imp 23455 23489
imp 23490 89
imp 986 23491
imp 878 23492
imp 22677 23493
all 23494
all 23495
all 23496
all 23497
all 23498
all 23499
= 8123 888
imp 23501 89
all 23502
imp 23503 89
imp 23504 89
imp 886 23505
imp 23506 89
= 8123 905
imp 23508 89
all 23509
imp 23510 89
imp 23511 89
imp 903 23512
imp 23513 89
= 8123 922
imp 23515 89
all 23516
imp 23517 89
imp 23518 89
imp 920 23519
imp 23520 89
imp 23521 89
imp 23514 23522
imp 23523 89
imp 23524 89
imp 23507 23525
imp 23526 89
imp 986 23527
imp 878 23528
imp 22869 23529
all 23530
all 23531
all 23532
all 23533
all 23534
all 23535
all 23536
spec 1009 861 3976
spec 23537 798 23538
spec 23500 739 23539
spec 23440 690 23540
spec 23405 519 23541
spec 23398 112 23542
spec 23392 17 23543
spec 23336 5 23544
spec 23281 1 23545
mp 22131 23546 3976
mp 2782 23547 3976
mp 1179 23548 3976
mp 2476 23227 23549
mp 2650 23040 23550
intro 23551
imp 17894 89
imp 23553 18916
imp 23020 23554
spec 210 112 3976
spec 23555 519 23556
= 1019 6
imp 23558 89
all 23559
imp 23560 89
imp 23561 23020
spec 306 112 3976
spec 23562 519 23563
mp 2966 23564 3976
mp 22123 23557 23565
mp 22119 23566 3976
mp 2782 23552 23567
mp 2165 3976 23568
intro 23569
= 665 13196
imp 23571 89
all 23572
imp 23573 89
+ 13201 112
= 798 23575
imp 23576 89
all 23577
imp 23578 89
imp 23579 89
imp 23574 23580
imp 23581 89
imp 23582 13243
imp 23583 89
= 17 512
= 5 364
= 1 127
imp 23587 89
imp 23586 23588
imp 23589 89
imp 23590 89
imp 23585 23591
imp 23592 89
subst 17506 1 127 3976 17526
imp 4468 4975
= 5 0
= 3749 1759
imp 23597 89
all 23598
imp 23599 89
+ 1764 690
= 1733 23601
imp 23602 89
all 23603
imp 23604 89
imp 23605 89
imp 23600 23606
imp 23607 89
imp 23608 89
imp 3062 23609
imp 23610 89
imp 23611 89
imp 3050 23612
imp 23613 89
imp 23614 89
imp 15148 23615
imp 23616 89
imp 23617 89
all 23618
imp 23619 89
imp 23596 23620
imp 4534 23621
all 23622
= 17 193
= 6826 3121
imp 23625 89
all 23626
imp 23627 89
+ 3126 798
= 2528 23629
imp 23630 89
all 23631
imp 23632 89
imp 23633 89
imp 23628 23634
imp 23635 89
imp 23636 89
imp 3170 23637
imp 23638 89
imp 23639 89
imp 3158 23640
imp 23641 89
imp 23642 89
imp 21809 23643
imp 23644 89
imp 23645 89
all 23646
imp 23647 89
imp 23648 89
imp 22220 23649
imp 23650 89
imp 23651 89
all 23652
imp 23653 89
imp 23624 23654
imp 21805 23655
all 23656
all 23657
imp 23658 89
imp 23623 23659
imp 23660 89
imp 23661 89
imp 23595 23662
imp 23663 89
subst 17967 5 364 3976 17969
= 364 1264
imp 191 23666
= 519 0
imp 23668 23620
imp 194 23669
all 23670
= 17 6
= 690 193
= 1019 3091
imp 23674 89
all 23675
imp 23676 89
+ 3096 364
= 2528 23678
imp 23679 89
all 23680
imp 23681 89
imp 23682 89
imp 23677 23683
imp 23684 89
imp 23685 3138
imp 23686 89
imp 23687 89
imp 21809 23688
imp 23689 89
imp 23690 89
all 23691
imp 23692 89
imp 23693 23649
imp 23694 89
imp 23695 89
all 23696
imp 23697 89
imp 23673 23698
imp 23672 23699
all 23700
all 23701
imp 23702 89
imp 23671 23703
imp 23704 89
imp 23705 89
imp 23667 23706
imp 23707 89
= 1 112
refl 17
law 23710
subst 23709 17 512 3976 23711
imp 23668 23666
imp 423 23615
imp 23714 89
imp 23715 89
all 23716
imp 23717 89
imp 23668 23718
imp 23673 23719
all 23720
= 739 6
= 9425 3091
imp 23723 89
all 23724
imp 23725 89
+ 3096 1098
= 2528 23727
imp 23728 89
all 23729
imp 23730 89
imp 23731 89
imp 23726 23732
imp 23733 89
imp 23734 3138
imp 23735 89
imp 23736 89
imp 1395 23737
imp 23738 89
imp 23739 89
all 23740
imp 23741 89
imp 1395 23643
imp 23743 89
imp 23744 89
all 23745
imp 23746 89
imp 23747 89
imp 23742 23748
imp 23749 89
imp 23750 89
all 23751
imp 23752 89
imp 23673 23753
imp 23722 23754
all 23755
all 23756
imp 23757 89
imp 23721 23758
imp 23759 89
imp 23760 89
imp 23713 23761
imp 23762 89
refl 112
law 23764
subst 23587 112 519 3976 23765
subst 23763 519 112 23766 3976
subst 23708 512 17 23712 23767
subst 23664 364 5 23665 23768
subst 22241 127 1 23594 23769
intro 23770
mp 23587 3976 3976
intro 23772
intro 23773
mp 23589 3976 23774
intro 23775
dne 23776
mp 23587 23771 23777
intro 23778
mp 23586 3976 3976
intro 23780
intro 23781
mp 23589 3976 23782
intro 23783
dne 23784
mp 23586 23779 23785
intro 23786
mp 23590 3976 3976
intro 23788
intro 23789
mp 23592 3976 23790
intro 23791
dne 23792
mp 23590 23787 23793
intro 23794
mp 23585 3976 3976
intro 23796
intro 23797
mp 23592 3976 23798
intro 23799
dne 23800
mp 23585 23795 23801
intro 23802
= 1726 13196
imp 23804 89
all 23805
imp 23806 89
+ 13201 519
= 798 23808
imp 23809 89
all 23810
imp 23811 89
imp 23812 89
imp 23807 23813
imp 23814 89
= 1265 13211
imp 23816 89
all 23817
imp 23818 89
+ 13216 512
= 798 23820
imp 23821 89
all 23822
imp 23823 89
imp 23824 89
imp 23819 23825
imp 23826 89
= 1019 13226
imp 23828 89
all 23829
imp 23830 89
+ 13231 364
= 798 23832
imp 23833 89
all 23834
imp 23835 89
imp 23836 89
imp 23831 23837
imp 23838 89
imp 23839 89
imp 23827 23840
imp 23841 89
imp 23842 89
imp 23815 23843
imp 23844 89
= 562 13289
imp 23846 89
all 23847
imp 23848 89
+ 13294 127
= 861 23850
imp 23851 89
all 23852
imp 23853 89
imp 23854 89
imp 23849 23855
imp 23856 89
= 665 13304
imp 23858 89
all 23859
imp 23860 89
+ 13309 112
= 861 23862
imp 23863 89
all 23864
imp 23865 89
imp 23866 89
imp 23861 23867
imp 23868 89
= 169 13319
imp 23870 89
all 23871
imp 23872 89
+ 13324 17
= 861 23874
imp 23875 89
all 23876
imp 23877 89
imp 23878 89
imp 23873 23879
imp 23880 89
imp 23881 89
imp 23869 23882
imp 23883 89
imp 23884 89
imp 23857 23885
imp 23886 89
= 3749 13289
imp 23888 89
all 23889
imp 23890 89
+ 13294 690
= 861 23892
imp 23893 89
all 23894
imp 23895 89
imp 23896 89
imp 23891 23897
imp 23898 89
= 1726 13304
imp 23900 89
all 23901
imp 23902 89
+ 13309 519
= 861 23904
imp 23905 89
all 23906
imp 23907 89
imp 23908 89
imp 23903 23909
imp 23910 89
imp 23911 13333
imp 23912 89
imp 23913 89
imp 23899 23914
imp 23915 89
imp 23585 187
imp 23917 89
imp 23918 89
imp 22118 23919
imp 23920 89
imp 23916 23921
imp 23887 23922
* 11359 861
s 23924
= 1019 23925
imp 23926 89
all 23927
imp 23928 89
* 1 23925
+ 23930 364
= 1098 23931
imp 23932 89
all 23933
imp 23934 89
imp 23935 89
imp 23929 23936
imp 23937 89
* 11376 861
s 23939
= 562 23940
imp 23941 89
all 23942
imp 23943 89
* 1 23940
+ 23945 127
= 1098 23946
imp 23947 89
all 23948
imp 23949 89
imp 23950 89
imp 23944 23951
imp 23952 89
* 11393 861
s 23954
= 665 23955
imp 23956 89
all 23957
imp 23958 89
* 1 23955
+ 23960 112
= 1098 23961
imp 23962 89
all 23963
imp 23964 89
imp 23965 89
imp 23959 23966
imp 23967 89
imp 23968 89
imp 23953 23969
imp 23970 89
imp 23971 89
imp 23938 23972
imp 23973 89
= 6717 23925
imp 23975 89
all 23976
imp 23977 89
+ 23930 739
= 1098 23979
imp 23980 89
all 23981
imp 23982 89
imp 23983 89
imp 23978 23984
imp 23985 89
= 169 23940
imp 23987 89
all 23988
imp 23989 89
+ 23945 17
= 1098 23991
imp 23992 89
all 23993
imp 23994 89
imp 23995 89
imp 23990 23996
imp 23997 89
= 7 23955
imp 23999 89
all 24000
imp 24001 89
+ 23960 5
= 1098 24003
imp 24004 89
all 24005
imp 24006 89
imp 24007 89
imp 24002 24008
imp 24009 89
imp 24010 89
imp 23998 24011
imp 24012 89
imp 24013 89
imp 23986 24014
imp 24015 89
= 127 690
= 112 5
imp 17505 89
imp 24018 24019
imp 24020 89
imp 24021 89
imp 24017 24022
imp 24023 89
imp 24016 24024
imp 23974 24025
all 24026
* 11475 1098
s 24028
= 1265 24029
imp 24030 89
all 24031
imp 24032 89
* 1 24029
+ 24034 512
= 1733 24035
imp 24036 89
all 24037
imp 24038 89
imp 24039 89
imp 24033 24040
imp 24041 89
* 11492 1098
s 24043
= 1019 24044
imp 24045 89
all 24046
imp 24047 89
* 1 24044
+ 24049 364
= 1733 24050
imp 24051 89
all 24052
imp 24053 89
imp 24054 89
imp 24048 24055
imp 24056 89
* 11509 1098
s 24058
= 562 24059
imp 24060 89
all 24061
imp 24062 89
* 1 24059
+ 24064 127
= 1733 24065
imp 24066 89
all 24067
imp 24068 89
imp 24069 89
imp 24063 24070
imp 24071 89
imp 24072 89
imp 24057 24073
imp 24074 89
imp 24075 89
imp 24042 24076
imp 24077 89
= 665 24029
imp 24079 89
all 24080
imp 24081 89
+ 24034 112
= 1733 24083
imp 24084 89
all 24085
imp 24086 89
imp 24087 89
imp 24082 24088
imp 24089 89
= 169 24044
imp 24091 89
all 24092
imp 24093 89
+ 24049 17
= 1733 24095
imp 24096 89
all 24097
imp 24098 89
imp 24099 89
imp 24094 24100
imp 24101 89
= 7 24059
imp 24103 89
all 24104
imp 24105 89
+ 24064 5
= 1733 24107
imp 24108 89
all 24109
imp 24110 89
imp 24111 89
imp 24106 24112
imp 24113 89
imp 24114 89
imp 24102 24115
imp 24116 89
imp 24117 89
imp 24090 24118
imp 24119 89
imp 24120 1372
imp 24078 24121
all 24122
all 24123
s 22245
* 24125 1733
s 24126
= 1726 24127
imp 24128 89
all 24129
imp 24130 89
* 1 24127
+ 24132 519
= 2050 24133
imp 24134 89
all 24135
imp 24136 89
imp 24137 89
imp 24131 24138
imp 24139 89
+ 22245 51
s 24141
* 24142 1733
s 24143
= 1265 24144
imp 24145 89
all 24146
imp 24147 89
* 1 24144
+ 24149 512
= 2050 24150
imp 24151 89
all 24152
imp 24153 89
imp 24154 89
imp 24148 24155
imp 24156 89
+ 22245 848
s 24158
* 24159 1733
s 24160
= 562 24161
imp 24162 89
all 24163
imp 24164 89
* 1 24161
+ 24166 127
= 2050 24167
imp 24168 89
all 24169
imp 24170 89
imp 24171 89
imp 24165 24172
imp 24173 89
imp 24174 89
imp 24157 24175
imp 24176 89
imp 24177 89
imp 24140 24178
imp 24179 89
= 665 24127
imp 24181 89
all 24182
imp 24183 89
+ 24132 112
= 2050 24185
imp 24186 89
all 24187
imp 24188 89
imp 24189 89
imp 24184 24190
imp 24191 89
= 169 24144
imp 24193 89
all 24194
imp 24195 89
+ 24149 17
= 2050 24197
imp 24198 89
all 24199
imp 24200 89
imp 24201 89
imp 24196 24202
imp 24203 89
= 7 24161
imp 24205 89
all 24206
imp 24207 89
+ 24166 5
= 2050 24209
imp 24210 89
all 24211
imp 24212 89
imp 24213 89
imp 24208 24214
imp 24215 89
imp 24216 89
imp 24204 24217
imp 24218 89
imp 24219 89
imp 24192 24220
imp 24221 89
= 512 17
= 364 5
imp 24224 1367
imp 24225 89
imp 24226 89
imp 24223 24227
imp 24228 89
imp 24222 24229
imp 24180 24230
all 24231
all 24232
all 24233
s 22360
* 24235 2050
s 24236
= 3749 24237
imp 24238 89
all 24239
imp 24240 89
* 1 24237
+ 24242 690
= 2528 24243
imp 24244 89
all 24245
imp 24246 89
imp 24247 89
imp 24241 24248
imp 24249 89
+ 22360 51
s 24251
* 24252 2050
s 24253
= 1019 24254
imp 24255 89
all 24256
imp 24257 89
* 1 24254
+ 24259 364
= 2528 24260
imp 24261 89
all 24262
imp 24263 89
imp 24264 89
imp 24258 24265
imp 24266 89
+ 22360 848
s 24268
* 24269 2050
s 24270
= 562 24271
imp 24272 89
all 24273
imp 24274 89
* 1 24271
+ 24276 127
= 2528 24277
imp 24278 89
all 24279
imp 24280 89
imp 24281 89
imp 24275 24282
imp 24283 89
imp 24284 89
imp 24267 24285
imp 24286 89
imp 24287 89
imp 24250 24288
imp 24289 89
= 665 24237
imp 24291 89
all 24292
imp 24293 89
+ 24242 112
= 2528 24295
imp 24296 89
all 24297
imp 24298 89
imp 24299 89
imp 24294 24300
imp 24301 89
= 169 24254
imp 24303 89
all 24304
imp 24305 89
+ 24259 17
= 2528 24307
imp 24308 89
all 24309
imp 24310 89
imp 24311 89
imp 24306 24312
imp 24313 89
= 7 24271
imp 24315 89
all 24316
imp 24317 89
+ 24276 5
= 2528 24319
imp 24320 89
all 24321
imp 24322 89
imp 24323 89
imp 24318 24324
imp 24325 89
imp 24326 89
imp 24314 24327
imp 24328 89
imp 24329 89
imp 24302 24330
imp 24331 89
= 519 17
imp 24333 1370
imp 24334 89
imp 24332 24335
imp 24290 24336
all 24337
all 24338
all 24339
all 24340
s 22447
* 24342 2528
s 24343
= 1265 24344
imp 24345 89
all 24346
imp 24347 89
* 1 24344
+ 24349 512
= 2535 24350
imp 24351 89
all 24352
imp 24353 89
imp 24354 89
imp 24348 24355
imp 24356 89
+ 22447 51
s 24358
* 24359 2528
s 24360
= 1019 24361
imp 24362 89
all 24363
imp 24364 89
* 1 24361
+ 24366 364
= 2535 24367
imp 24368 89
all 24369
imp 24370 89
imp 24371 89
imp 24365 24372
imp 24373 89
+ 22447 848
s 24375
* 24376 2528
s 24377
= 562 24378
imp 24379 89
all 24380
imp 24381 89
* 1 24378
+ 24383 127
= 2535 24384
imp 24385 89
all 24386
imp 24387 89
imp 24388 89
imp 24382 24389
imp 24390 89
imp 24391 89
imp 24374 24392
imp 24393 89
imp 24394 89
imp 24357 24395
imp 24396 89
= 665 24344
imp 24398 89
all 24399
imp 24400 89
+ 24349 112
= 2535 24402
imp 24403 89
all 24404
imp 24405 89
imp 24406 89
imp 24401 24407
imp 24408 89
= 169 24361
imp 24410 89
all 24411
imp 24412 89
+ 24366 17
= 2535 24414
imp 24415 89
all 24416
imp 24417 89
imp 24418 89
imp 24413 24419
imp 24420 89
= 7 24378
imp 24422 89
all 24423
imp 24424 89
+ 24383 5
= 2535 24426
imp 24427 89
all 24428
imp 24429 89
imp 24430 89
imp 24425 24431
imp 24432 89
imp 24433 89
imp 24421 24434
imp 24435 89
imp 24436 89
imp 24409 24437
imp 24438 89
imp 24439 1372
imp 24397 24440
all 24441
all 24442
all 24443
all 24444
all 24445
* 1266 2535
s 24447
= 1265 24448
imp 24449 89
all 24450
imp 24451 89
* 1 24448
+ 24453 512
= 7426 24454
imp 24455 89
all 24456
imp 24457 89
imp 24458 89
imp 24452 24459
imp 24460 89
* 1283 2535
s 24462
= 1019 24463
imp 24464 89
all 24465
imp 24466 89
* 1 24463
+ 24468 364
= 7426 24469
imp 24470 89
all 24471
imp 24472 89
imp 24473 89
imp 24467 24474
imp 24475 89
* 1300 2535
s 24477
= 562 24478
imp 24479 89
all 24480
imp 24481 89
* 1 24478
+ 24483 127
= 7426 24484
imp 24485 89
all 24486
imp 24487 89
imp 24488 89
imp 24482 24489
imp 24490 89
imp 24491 89
imp 24476 24492
imp 24493 89
imp 24494 89
imp 24461 24495
imp 24496 89
= 665 24448
imp 24498 89
all 24499
imp 24500 89
+ 24453 112
= 7426 24502
imp 24503 89
all 24504
imp 24505 89
imp 24506 89
imp 24501 24507
imp 24508 89
= 169 24463
imp 24510 89
all 24511
imp 24512 89
+ 24468 17
= 7426 24514
imp 24515 89
all 24516
imp 24517 89
imp 24518 89
imp 24513 24519
imp 24520 89
= 7 24478
imp 24522 89
all 24523
imp 24524 89
+ 24483 5
= 7426 24526
imp 24527 89
all 24528
imp 24529 89
imp 24530 89
imp 24525 24531
imp 24532 89
imp 24533 89
imp 24521 24534
imp 24535 89
imp 24536 89
imp 24509 24537
imp 24538 89
imp 24539 1372
imp 24497 24540
all 24541
all 24542
all 24543
all 24544
all 24545
all 24546
= 7665 1274
imp 24548 89
all 24549
imp 24550 89
imp 24551 89
imp 1272 24552
imp 24553 89
= 7665 1291
imp 24555 89
all 24556
imp 24557 89
imp 24558 89
imp 1289 24559
imp 24560 89
= 7665 1308
imp 24562 89
all 24563
imp 24564 89
imp 24565 89
imp 1306 24566
imp 24567 89
imp 24568 89
imp 24561 24569
imp 24570 89
imp 24571 89
imp 24554 24572
imp 24573 89
= 7665 1326
imp 24575 89
all 24576
imp 24577 89
imp 24578 89
imp 1325 24579
imp 24580 89
= 7665 1338
imp 24582 89
all 24583
imp 24584 89
imp 24585 89
imp 1337 24586
imp 24587 89
= 7665 1350
imp 24589 89
all 24590
imp 24591 89
imp 24592 89
imp 1349 24593
imp 24594 89
imp 24595 89
imp 24588 24596
imp 24597 89
imp 24598 89
imp 24581 24599
imp 24600 89
imp 24601 1372
imp 24574 24602
all 24603
all 24604
all 24605
all 24606
all 24607
all 24608
all 24609
spec 1382 739 3976
spec 24610 690 24611
spec 24547 519 24612
spec 24446 17 24613
spec 24341 5 24614
spec 24234 1 24615
spec 24124 512 24616
spec 24027 364 24617
spec 23923 127 24618
mp 23584 24619 3976
mp 23845 24620 3976
mp 23593 23803 24621
intro 24622
subst 1578 112 519 3976 3976
mp 23584 24623 24624
mp 2165 3976 24625
intro 24626
mp 22119 23570 24627
intro 24628
dne 24629
intro 24630
intro 24631
gen 24632
gen 24633
gen 24634
gen 24635
intro 24636
intro 24637
intro 24638
intro 24639
gen 24640
gen 24641
gen 24642
gen 24643
gen 24644
gen 24645
gen 24646
gen 24647
mp 2983 22117 24648
intro 24649
imp 2425 89
= 11901 127
imp 24652 89
all 24653
imp 18916 89
= 8 364
imp 24656 89
all 24657
imp 24658 89
imp 24655 24659
spec 776 112 3976
spec 24660 364 24661
mp 24651 24662 3976
imp 4468 14909
= 562 1559
imp 24665 89
all 24666
imp 24667 89
+ 1564 127
= 861 24669
imp 24670 89
all 24671
imp 24672 89
imp 24673 89
imp 24668 24674
imp 24675 89
imp 24676 89
imp 1692 24677
imp 24678 89
imp 24679 89
imp 1679 24680
imp 24681 89
imp 24682 89
imp 15148 24683
imp 24684 89
imp 24685 89
all 24686
imp 24687 89
imp 4468 24688
imp 4534 24689
all 24690
= 3749 1728
imp 24692 89
all 24693
imp 24694 89
+ 1734 690
= 1733 24696
imp 24697 89
all 24698
imp 24699 89
imp 24700 89
imp 24695 24701
imp 24702 89
imp 24703 1776
imp 24704 89
imp 24705 89
imp 21809 24706
imp 24707 89
imp 24708 89
all 24709
imp 24710 89
= 1265 1759
imp 24712 89
all 24713
imp 24714 89
+ 1764 512
= 1733 24716
imp 24717 89
all 24718
imp 24719 89
imp 24720 89
imp 24715 24721
imp 24722 89
imp 24723 89
imp 1808 24724
imp 24725 89
imp 24726 89
imp 1796 24727
imp 24728 89
imp 24729 89
imp 21809 24730
imp 24731 89
imp 24732 89
all 24733
imp 24734 89
imp 24735 89
imp 24711 24736
imp 24737 89
imp 24738 89
all 24739
imp 24740 89
imp 4534 24741
imp 21805 24742
all 24743
all 24744
imp 24745 89
imp 24691 24746
imp 24747 89
imp 24748 89
imp 24664 24749
imp 24750 89
imp 4914 14910
imp 2013 2311
imp 24753 89
imp 24754 89
imp 1998 24755
imp 24756 89
imp 24757 89
imp 423 24758
imp 24759 89
imp 24760 89
all 24761
imp 24762 89
imp 4914 24763
imp 4975 24764
all 24765
= 6717 2045
imp 24767 89
all 24768
imp 24769 89
+ 2051 739
= 2050 24771
imp 24772 89
all 24773
imp 24774 89
imp 24775 89
imp 24770 24776
imp 24777 89
imp 24778 2093
imp 24779 89
imp 24780 89
imp 1395 24781
imp 24782 89
imp 24783 89
all 24784
imp 24785 89
= 1726 2076
imp 24787 89
all 24788
imp 24789 89
+ 2081 519
= 2050 24791
imp 24792 89
all 24793
imp 24794 89
imp 24795 89
imp 24790 24796
imp 24797 89
imp 24798 89
imp 2125 24799
imp 24800 89
imp 24801 89
imp 2113 24802
imp 24803 89
imp 24804 89
imp 1395 24805
imp 24806 89
imp 24807 89
all 24808
imp 24809 89
imp 24810 89
imp 24786 24811
imp 24812 89
imp 24813 89
all 24814
imp 24815 89
imp 4975 24816
imp 21917 24817
all 24818
all 24819
imp 24820 89
imp 24766 24821
imp 24822 89
imp 24823 89
imp 24752 24824
imp 24825 89
= 562 1759
imp 24827 89
all 24828
imp 24829 89
+ 1764 127
= 1733 24831
imp 24832 89
all 24833
imp 24834 89
imp 24835 89
imp 24830 24836
imp 24837 89
imp 24838 89
imp 3062 24839
imp 24840 89
imp 24841 89
imp 3050 24842
imp 24843 89
imp 24844 89
imp 423 24845
imp 24846 89
imp 24847 89
all 24848
imp 24849 89
imp 4468 24850
imp 4534 24851
all 24852
imp 1395 22215
imp 24854 89
imp 24855 89
all 24856
imp 24857 89
= 1265 3121
imp 24859 89
all 24860
imp 24861 89
+ 3126 512
= 2528 24863
imp 24864 89
all 24865
imp 24866 89
imp 24867 89
imp 24862 24868
imp 24869 89
imp 24870 89
imp 3170 24871
imp 24872 89
imp 24873 89
imp 3158 24874
imp 24875 89
imp 24876 89
imp 1395 24877
imp 24878 89
imp 24879 89
all 24880
imp 24881 89
imp 24882 89
imp 24858 24883
imp 24884 89
imp 24885 89
all 24886
imp 24887 89
imp 4534 24888
imp 21805 24889
all 24890
all 24891
imp 24892 89
imp 24853 24893
imp 24894 89
imp 24895 89
imp 24664 24896
imp 24897 89
= 8 512
imp 24899 89
all 24900
imp 24901 89
+ 11243 17
s 24903
* 24904 798
s 24905
= 7 24906
imp 24907 89
all 24908
imp 24909 89
* 1 24906
+ 24911 5
= 861 24912
imp 24913 89
all 24914
imp 24915 89
imp 24916 89
imp 24910 24917
imp 24918 89
imp 7807 24919
imp 1015 24920
all 24921
all 24922
= 169 11243
imp 24924 89
all 24925
imp 24926 89
+ 11358 17
s 24928
* 24929 861
s 24930
= 7 24931
imp 24932 89
all 24933
imp 24934 89
* 1 24931
+ 24936 5
= 1098 24937
imp 24938 89
all 24939
imp 24940 89
imp 24941 89
imp 24935 24942
imp 24943 89
imp 8789 24944
imp 24927 24945
all 24946
all 24947
= 25 519
imp 24949 89
all 24950
imp 24951 89
imp 4914 4912
imp 15057 2519
imp 24954 89
imp 24955 89
all 24956
imp 24957 89
imp 4914 24958
imp 4975 24959
all 24960
imp 1667 22329
imp 24962 89
imp 24963 89
all 24964
imp 24965 89
imp 1667 2629
imp 24967 89
imp 24968 89
all 24969
imp 24970 89
imp 24971 89
imp 24966 24972
imp 24973 89
imp 24974 89
all 24975
imp 24976 89
imp 4975 24977
imp 21917 24978
all 24979
all 24980
imp 24981 89
imp 24961 24982
imp 24983 89
imp 24984 89
imp 24953 24985
imp 24986 89
+ 798 127
= 7 24988
imp 24989 89
all 24990
imp 24991 89
imp 24992 2035
imp 24993 89
imp 24994 89
all 24995
imp 24996 89
imp 4914 24997
imp 4975 24998
all 24999
+ 1098 512
= 7 25001
imp 25002 89
all 25003
imp 25004 89
imp 25005 24781
imp 25006 89
imp 25007 89
all 25008
imp 25009 89
imp 25005 2144
imp 25011 89
imp 25012 89
all 25013
imp 25014 89
imp 25015 89
imp 25010 25016
imp 25017 89
imp 25018 89
all 25019
imp 25020 89
imp 4975 25021
imp 21917 25022
all 25023
all 25024
imp 25025 89
imp 25000 25026
imp 25027 89
imp 25028 89
imp 24953 25029
imp 25030 89
imp 24987 25031
imp 24952 25032
imp 24948 25033
+ 11474 17
s 25035
* 25036 1098
s 25037
= 7 25038
imp 25039 89
all 25040
imp 25041 89
* 1 25038
+ 25043 5
= 1733 25044
imp 25045 89
all 25046
imp 25047 89
imp 25048 89
imp 25042 25049
imp 25050 89
imp 12979 25051
imp 22127 25052
all 25053
all 25054
= 113 690
imp 25056 89
all 25057
imp 25058 89
imp 14913 1661
imp 1395 7411
imp 25061 89
imp 25062 89
all 25063
imp 25064 89
imp 1660 25065
imp 14941 25066
all 25067
= 519 6
= 6826 7421
imp 25070 89
all 25071
imp 25072 89
+ 7427 798
= 7426 25074
imp 25075 89
all 25076
imp 25077 89
imp 25078 89
imp 25073 25079
imp 25080 89
imp 25081 7469
imp 25082 89
imp 25083 89
imp 15148 25084
imp 25085 89
imp 25086 89
all 25087
imp 25088 89
imp 15148 7520
imp 25090 89
imp 25091 89
all 25092
imp 25093 89
imp 25094 89
imp 25089 25095
imp 25096 89
imp 25097 89
all 25098
imp 25099 89
imp 1663 25100
imp 25069 25101
all 25102
all 25103
imp 25104 89
imp 25068 25105
imp 25106 89
imp 25107 89
imp 25060 25108
imp 25109 89
+ 861 364
= 7 25111
imp 25112 89
all 25113
imp 25114 89
imp 25115 3081
imp 25116 89
imp 25117 89
all 25118
imp 25119 89
imp 1660 25120
imp 14941 25121
all 25122
+ 1733 519
= 7 25124
imp 25125 89
all 25126
imp 25127 89
= 6826 3091
imp 25129 89
all 25130
imp 25131 89
+ 3096 798
= 2528 25133
imp 25134 89
all 25135
imp 25136 89
imp 25137 89
imp 25132 25138
imp 25139 89
imp 25140 3138
imp 25141 89
imp 25142 89
imp 25128 25143
imp 25144 89
imp 25145 89
all 25146
imp 25147 89
imp 25128 3189
imp 25149 89
imp 25150 89
all 25151
imp 25152 89
imp 25153 89
imp 25148 25154
imp 25155 89
imp 25156 89
all 25157
imp 25158 89
imp 1663 25159
imp 25069 25160
all 25161
all 25162
imp 25163 89
imp 25123 25164
imp 25165 89
imp 25166 89
imp 25060 25167
imp 25168 89
imp 25110 25169
imp 25059 25170
imp 25055 25171
all 25172
+ 22245 17
s 25174
* 25175 1733
s 25176
= 7 25177
imp 25178 89
all 25179
imp 25180 89
* 1 25177
+ 25182 5
= 2050 25183
imp 25184 89
all 25185
imp 25186 89
imp 25187 89
imp 25181 25188
imp 25189 89
imp 13412 25190
imp 22135 25191
all 25192
all 25193
= 128 739
imp 25195 89
all 25196
imp 25197 89
imp 25005 2519
imp 25199 89
imp 25200 89
all 25201
imp 25202 89
imp 1660 25203
imp 1663 25204
all 25205
+ 2050 690
= 7 25207
imp 25208 89
all 25209
imp 25210 89
imp 25211 2581
imp 25212 89
imp 25213 89
all 25214
imp 25215 89
imp 25211 2629
imp 25217 89
imp 25218 89
all 25219
imp 25220 89
imp 25221 89
imp 25216 25222
imp 25223 89
imp 25224 89
all 25225
imp 25226 89
imp 1663 25227
imp 1720 25228
all 25229
all 25230
imp 25231 89
imp 25206 25232
imp 25233 89
imp 25234 89
imp 1662 25235
imp 25236 89
imp 7780 25237
imp 25198 25238
imp 25194 25239
all 25240
all 25241
+ 22360 17
s 25243
* 25244 2050
s 25245
= 7 25246
imp 25247 89
all 25248
imp 25249 89
* 1 25246
+ 25251 5
= 2528 25252
imp 25253 89
all 25254
imp 25255 89
imp 25256 89
imp 25250 25257
imp 25258 89
imp 13439 25259
imp 22249 25260
all 25261
all 25262
= 128 798
imp 25264 89
all 25265
imp 25266 89
+ 1733 512
= 7 25268
imp 25269 89
all 25270
imp 25271 89
imp 25272 7411
imp 25273 89
imp 25274 89
all 25275
imp 25276 89
imp 1660 25277
imp 1663 25278
all 25279
+ 2528 690
= 7 25281
imp 25282 89
all 25283
imp 25284 89
imp 25285 7472
imp 25286 89
imp 25287 89
all 25288
imp 25289 89
imp 25285 7520
imp 25291 89
imp 25292 89
all 25293
imp 25294 89
imp 25295 89
imp 25290 25296
imp 25297 89
imp 25298 89
all 25299
imp 25300 89
imp 1663 25301
imp 1720 25302
all 25303
all 25304
imp 25305 89
imp 25280 25306
imp 25307 89
imp 25308 89
imp 1662 25309
imp 25310 89
imp 8035 25311
imp 25267 25312
imp 25263 25313
all 25314
all 25315
all 25316
+ 22447 17
s 25318
* 25319 2528
s 25320
= 7 25321
imp 25322 89
all 25323
imp 25324 89
* 1 25321
+ 25326 5
= 2535 25327
imp 25328 89
all 25329
imp 25330 89
imp 25331 89
imp 25325 25332
imp 25333 89
imp 22466 25334
imp 854 25335
all 25336
all 25337
+ 2050 512
= 7 25339
imp 25340 89
all 25341
imp 25342 89
imp 25343 7650
imp 25344 89
imp 25345 89
all 25346
imp 25347 89
imp 1660 25348
imp 1663 25349
all 25350
+ 2535 690
= 7 25352
imp 25353 89
all 25354
imp 25355 89
imp 25356 7711
imp 25357 89
imp 25358 89
all 25359
imp 25360 89
imp 25356 7759
imp 25362 89
imp 25363 89
all 25364
imp 25365 89
imp 25366 89
imp 25361 25367
imp 25368 89
imp 25369 89
all 25370
imp 25371 89
imp 1663 25372
imp 1720 25373
all 25374
all 25375
imp 25376 89
imp 25351 25377
imp 25378 89
imp 25379 89
imp 1662 25380
imp 25381 89
imp 13983 25382
imp 1391 25383
imp 25338 25384
all 25385
all 25386
all 25387
all 25388
* 1109 2535
s 25390
= 7 25391
imp 25392 89
all 25393
imp 25394 89
* 1 25391
+ 25396 5
= 7426 25397
imp 25398 89
all 25399
imp 25400 89
imp 25401 89
imp 25395 25402
imp 25403 89
imp 22495 25404
imp 854 25405
all 25406
all 25407
imp 2170 7905
imp 25409 89
imp 25410 89
all 25411
imp 25412 89
imp 1660 25413
imp 1663 25414
all 25415
imp 2226 7966
imp 25417 89
imp 25418 89
all 25419
imp 25420 89
imp 2226 8014
imp 25422 89
imp 25423 89
all 25424
imp 25425 89
imp 25426 89
imp 25421 25427
imp 25428 89
imp 25429 89
all 25430
imp 25431 89
imp 1663 25432
imp 1720 25433
all 25434
all 25435
imp 25436 89
imp 25416 25437
imp 25438 89
imp 25439 89
imp 1662 25440
imp 25441 89
imp 14240 25442
imp 1391 25443
imp 25408 25444
all 25445
all 25446
all 25447
all 25448
all 25449
= 7665 1117
imp 25451 89
all 25452
imp 25453 89
imp 25454 89
imp 1115 25455
imp 25456 89
imp 22521 25457
imp 854 25458
all 25459
all 25460
= 7665 2175
imp 25462 89
all 25463
imp 25464 89
imp 25465 89
imp 2174 25466
imp 25467 89
= 7665 2187
imp 25469 89
all 25470
imp 25471 89
imp 25472 89
imp 2186 25473
imp 25474 89
= 7665 2199
imp 25476 89
all 25477
imp 25478 89
imp 25479 89
imp 2198 25480
imp 25481 89
imp 25482 89
imp 25475 25483
imp 25484 89
imp 25485 89
imp 25468 25486
imp 25487 89
imp 25488 89
imp 2170 25489
imp 25490 89
imp 25491 89
all 25492
imp 25493 89
imp 1660 25494
imp 1663 25495
all 25496
= 8123 2231
imp 25498 89
all 25499
imp 25500 89
imp 25501 89
imp 2230 25502
imp 25503 89
= 8123 2243
imp 25505 89
all 25506
imp 25507 89
imp 25508 89
imp 2242 25509
imp 25510 89
= 8123 2255
imp 25512 89
all 25513
imp 25514 89
imp 25515 89
imp 2254 25516
imp 25517 89
imp 25518 89
imp 25511 25519
imp 25520 89
imp 25521 89
imp 25504 25522
imp 25523 89
imp 25524 89
imp 2226 25525
imp 25526 89
imp 25527 89
all 25528
imp 25529 89
= 8123 2279
imp 25531 89
all 25532
imp 25533 89
imp 25534 89
imp 2278 25535
imp 25536 89
= 8123 2291
imp 25538 89
all 25539
imp 25540 89
imp 25541 89
imp 2290 25542
imp 25543 89
= 8123 2303
imp 25545 89
all 25546
imp 25547 89
imp 25548 89
imp 2302 25549
imp 25550 89
imp 25551 89
imp 25544 25552
imp 25553 89
imp 25554 89
imp 25537 25555
imp 25556 89
imp 25557 89
imp 2226 25558
imp 25559 89
imp 25560 89
all 25561
imp 25562 89
imp 25563 89
imp 25530 25564
imp 25565 89
imp 25566 89
all 25567
imp 25568 89
imp 1663 25569
imp 1720 25570
all 25571
all 25572
imp 25573 89
imp 25497 25574
imp 25575 89
imp 25576 89
imp 1662 25577
imp 25578 89
imp 14606 25579
imp 1391 25580
imp 25461 25581
all 25582
all 25583
all 25584
all 25585
all 25586
all 25587
imp 22673 1124
imp 854 25589
all 25590
all 25591
imp 22849 2338
imp 1391 25593
imp 25592 25594
all 25595
all 25596
all 25597
all 25598
all 25599
all 25600
all 25601
= 14491 1100
imp 25603 89
all 25604
imp 25605 89
imp 25606 89
imp 1097 25607
imp 25608 89
imp 25609 1124
imp 854 25610
all 25611
all 25612
= 14491 1991
imp 25614 89
all 25615
imp 25616 89
imp 25617 89
imp 1989 25618
imp 25619 89
= 14491 2006
imp 25621 89
all 25622
imp 25623 89
imp 25624 89
imp 2004 25625
imp 25626 89
= 14491 2021
imp 25628 89
all 25629
imp 25630 89
imp 25631 89
imp 2019 25632
imp 25633 89
imp 25634 89
imp 25627 25635
imp 25636 89
imp 25637 89
imp 25620 25638
imp 25639 89
imp 25640 89
imp 1667 25641
imp 25642 89
imp 25643 89
all 25644
imp 25645 89
imp 1660 25646
imp 1663 25647
all 25648
= 22906 2052
imp 25650 89
all 25651
imp 25652 89
imp 25653 89
imp 2049 25654
imp 25655 89
= 22906 2067
imp 25657 89
all 25658
imp 25659 89
imp 25660 89
imp 2065 25661
imp 25662 89
= 22906 2082
imp 25664 89
all 25665
imp 25666 89
imp 25667 89
imp 2080 25668
imp 25669 89
imp 25670 89
imp 25663 25671
imp 25672 89
imp 25673 89
imp 25656 25674
imp 25675 89
imp 25676 89
imp 1724 25677
imp 25678 89
imp 25679 89
all 25680
imp 25681 89
= 22906 2106
imp 25683 89
all 25684
imp 25685 89
imp 25686 89
imp 2105 25687
imp 25688 89
= 22906 2118
imp 25690 89
all 25691
imp 25692 89
imp 25693 89
imp 2117 25694
imp 25695 89
= 22906 2130
imp 25697 89
all 25698
imp 25699 89
imp 25700 89
imp 2129 25701
imp 25702 89
imp 25703 89
imp 25696 25704
imp 25705 89
imp 25706 89
imp 25689 25707
imp 25708 89
imp 25709 89
imp 1724 25710
imp 25711 89
imp 25712 89
all 25713
imp 25714 89
imp 25715 89
imp 25682 25716
imp 25717 89
imp 25718 89
all 25719
imp 25720 89
imp 1663 25721
imp 1720 25722
all 25723
all 25724
imp 25725 89
imp 25649 25726
imp 25727 89
imp 25728 89
imp 1662 25729
imp 25730 89
imp 25731 2338
imp 1391 25732
imp 25613 25733
all 25734
all 25735
all 25736
all 25737
all 25738
all 25739
all 25740
all 25741
spec 2350 798 3976
spec 25742 739 25743
spec 25602 690 25744
spec 25588 519 25745
spec 25450 512 25746
spec 25389 364 25747
spec 25317 1 25748
spec 25242 112 25749
spec 25173 17 25750
spec 25034 5 25751
mp 24923 25752 3976
spec 19070 364 19072
mp 102 25754 19074
mp 1667 25755 3976
mp 24902 25753 25756
= 169 519
imp 25758 89
all 25759
imp 25760 89
* 14995 861
s 25762
= 1019 25763
imp 25764 89
all 25765
imp 25766 89
* 1 25763
+ 25768 364
= 1098 25769
imp 25770 89
all 25771
imp 25772 89
imp 25773 89
imp 25767 25774
imp 25775 89
* 15012 861
s 25777
= 562 25778
imp 25779 89
all 25780
imp 25781 89
* 1 25778
+ 25783 127
= 1098 25784
imp 25785 89
all 25786
imp 25787 89
imp 25788 89
imp 25782 25789
imp 25790 89
* 15029 861
s 25792
= 7 25793
imp 25794 89
all 25795
imp 25796 89
* 1 25793
+ 25798 5
= 1098 25799
imp 25800 89
all 25801
imp 25802 89
imp 25803 89
imp 25797 25804
imp 25805 89
imp 25806 89
imp 25791 25807
imp 25808 89
imp 25809 89
imp 25776 25810
imp 25811 89
imp 25812 24987
imp 25761 25813
* 8304 1098
s 25815
= 1265 25816
imp 25817 89
all 25818
imp 25819 89
* 1 25816
+ 25821 512
= 1733 25822
imp 25823 89
all 25824
imp 25825 89
imp 25826 89
imp 25820 25827
imp 25828 89
* 8321 1098
s 25830
= 169 25831
imp 25832 89
all 25833
imp 25834 89
* 1 25831
+ 25836 17
= 1733 25837
imp 25838 89
all 25839
imp 25840 89
imp 25841 89
imp 25835 25842
imp 25843 89
* 8338 1098
s 25845
= 7 25846
imp 25847 89
all 25848
imp 25849 89
* 1 25846
+ 25851 5
= 1733 25852
imp 25853 89
all 25854
imp 25855 89
imp 25856 89
imp 25850 25857
imp 25858 89
imp 25859 89
imp 25844 25860
imp 25861 89
imp 25862 89
imp 25829 25863
imp 25864 89
imp 25865 25110
imp 19042 25866
all 25867
= 562 798
imp 25869 89
all 25870
imp 25871 89
imp 25872 8036
all 25873
all 25874
all 25875
spec 25876 1 3976
spec 16720 112 25877
spec 25868 17 25878
spec 25814 5 25879
mp 1667 25880 3976
+ 519 5
* 849 25882
s 25883
* 25884 690
s 25885
= 562 25886
imp 25887 89
all 25888
imp 25889 89
* 1 25886
+ 25891 127
= 739 25892
imp 25893 89
all 25894
imp 25895 89
imp 25896 89
imp 25890 25897
imp 25898 89
+ 25883 51
s 25900
* 25901 690
s 25902
= 665 25903
imp 25904 89
all 25905
imp 25906 89
* 1 25903
+ 25908 112
= 739 25909
imp 25910 89
all 25911
imp 25912 89
imp 25913 89
imp 25907 25914
imp 25915 89
+ 25883 848
s 25917
* 25918 690
s 25919
= 169 25920
imp 25921 89
all 25922
imp 25923 89
* 1 25920
+ 25925 17
= 739 25926
imp 25927 89
all 25928
imp 25929 89
imp 25930 89
imp 25924 25931
imp 25932 89
imp 25933 89
imp 25916 25934
imp 25935 89
imp 25936 89
imp 25899 25937
imp 25938 89
* 849 11986
s 25940
* 25941 739
s 25942
= 1019 25943
imp 25944 89
all 25945
imp 25946 89
* 1 25943
+ 25948 364
= 798 25949
imp 25950 89
all 25951
imp 25952 89
imp 25953 89
imp 25947 25954
imp 25955 89
+ 25940 51
s 25957
* 25958 739
s 25959
= 562 25960
imp 25961 89
all 25962
imp 25963 89
* 1 25960
+ 25965 127
= 798 25966
imp 25967 89
all 25968
imp 25969 89
imp 25970 89
imp 25964 25971
imp 25972 89
+ 25940 848
s 25974
* 25975 739
s 25976
= 7 25977
imp 25978 89
all 25979
imp 25980 89
* 1 25977
+ 25982 5
= 798 25983
imp 25984 89
all 25985
imp 25986 89
imp 25987 89
imp 25981 25988
imp 25989 89
imp 25990 89
imp 25973 25991
imp 25992 89
imp 25993 89
imp 25956 25994
imp 25995 89
imp 25996 25812
imp 25761 25997
imp 24948 25998
+ 739 112
* 849 26000
s 26001
* 26002 798
s 26003
= 1265 26004
imp 26005 89
all 26006
imp 26007 89
* 1 26004
+ 26009 512
= 861 26010
imp 26011 89
all 26012
imp 26013 89
imp 26014 89
imp 26008 26015
imp 26016 89
+ 26001 51
s 26018
* 26019 798
s 26020
= 169 26021
imp 26022 89
all 26023
imp 26024 89
* 1 26021
+ 26026 17
= 861 26027
imp 26028 89
all 26029
imp 26030 89
imp 26031 89
imp 26025 26032
imp 26033 89
+ 26001 848
s 26035
* 26036 798
s 26037
= 7 26038
imp 26039 89
all 26040
imp 26041 89
* 1 26038
+ 26043 5
= 861 26044
imp 26045 89
all 26046
imp 26047 89
imp 26048 89
imp 26042 26049
imp 26050 89
imp 26051 89
imp 26034 26052
imp 26053 89
imp 26054 89
imp 26017 26055
imp 26056 89
imp 26057 25865
imp 19042 26058
imp 25055 26059
all 26060
* 849 24988
s 26062
* 26063 861
s 26064
= 665 26065
imp 26066 89
all 26067
imp 26068 89
* 1 26065
+ 26070 112
= 1098 26071
imp 26072 89
all 26073
imp 26074 89
imp 26075 89
imp 26069 26076
imp 26077 89
+ 26062 51
s 26079
* 26080 861
s 26081
= 169 26082
imp 26083 89
all 26084
imp 26085 89
* 1 26082
+ 26087 17
= 1098 26088
imp 26089 89
all 26090
imp 26091 89
imp 26092 89
imp 26086 26093
imp 26094 89
+ 26062 848
s 26096
* 26097 861
s 26098
= 7 26099
imp 26100 89
all 26101
imp 26102 89
* 1 26099
+ 26104 5
= 1098 26105
imp 26106 89
all 26107
imp 26108 89
imp 26109 89
imp 26103 26110
imp 26111 89
imp 26112 89
imp 26095 26113
imp 26114 89
imp 26115 89
imp 26078 26116
imp 26117 89
imp 26118 7607
imp 2987 26119
imp 25194 26120
all 26121
all 26122
+ 861 127
* 849 26124
s 26125
* 26126 1098
s 26127
= 665 26128
imp 26129 89
all 26130
imp 26131 89
* 1 26128
+ 26133 112
= 1733 26134
imp 26135 89
all 26136
imp 26137 89
imp 26138 89
imp 26132 26139
imp 26140 89
+ 26125 51
s 26142
* 26143 1098
s 26144
= 169 26145
imp 26146 89
all 26147
imp 26148 89
* 1 26145
+ 26150 17
= 1733 26151
imp 26152 89
all 26153
imp 26154 89
imp 26155 89
imp 26149 26156
imp 26157 89
+ 26125 848
s 26159
* 26160 1098
s 26161
= 7 26162
imp 26163 89
all 26164
imp 26165 89
* 1 26162
+ 26167 5
= 1733 26168
imp 26169 89
all 26170
imp 26171 89
imp 26172 89
imp 26166 26173
imp 26174 89
imp 26175 89
imp 26158 26176
imp 26177 89
imp 26178 89
imp 26141 26179
imp 26180 89
imp 26181 7862
imp 25872 26182
imp 25263 26183
all 26184
all 26185
all 26186
+ 1098 127
* 849 26188
s 26189
* 26190 1733
s 26191
= 665 26192
imp 26193 89
all 26194
imp 26195 89
* 1 26192
+ 26197 112
= 2050 26198
imp 26199 89
all 26200
imp 26201 89
imp 26202 89
imp 26196 26203
imp 26204 89
+ 26189 51
s 26206
* 26207 1733
s 26208
= 169 26209
imp 26210 89
all 26211
imp 26212 89
* 1 26209
+ 26214 17
= 2050 26215
imp 26216 89
all 26217
imp 26218 89
imp 26219 89
imp 26213 26220
imp 26221 89
+ 26189 848
s 26223
* 26224 1733
s 26225
= 7 26226
imp 26227 89
all 26228
imp 26229 89
* 1 26226
+ 26231 5
= 2050 26232
imp 26233 89
all 26234
imp 26235 89
imp 26236 89
imp 26230 26237
imp 26238 89
imp 26239 89
imp 26222 26240
imp 26241 89
imp 26242 89
imp 26205 26243
imp 26244 89
imp 26245 13811
imp 878 26246
imp 25338 26247
all 26248
all 26249
all 26250
all 26251
* 1182 2050
s 26253
= 665 26254
imp 26255 89
all 26256
imp 26257 89
* 1 26254
+ 26259 112
= 2528 26260
imp 26261 89
all 26262
imp 26263 89
imp 26264 89
imp 26258 26265
imp 26266 89
* 1199 2050
s 26268
= 169 26269
imp 26270 89
all 26271
imp 26272 89
* 1 26269
+ 26274 17
= 2528 26275
imp 26276 89
all 26277
imp 26278 89
imp 26279 89
imp 26273 26280
imp 26281 89
* 1216 2050
s 26283
= 7 26284
imp 26285 89
all 26286
imp 26287 89
* 1 26284
+ 26289 5
= 2528 26290
imp 26291 89
all 26292
imp 26293 89
imp 26294 89
imp 26288 26295
imp 26296 89
imp 26297 89
imp 26282 26298
imp 26299 89
imp 26300 89
imp 26267 26301
imp 26302 89
imp 26303 14067
imp 878 26304
imp 25408 26305
all 26306
all 26307
all 26308
all 26309
all 26310
= 2535 1190
imp 26312 89
all 26313
imp 26314 89
imp 26315 89
imp 1188 26316
imp 26317 89
= 2535 1207
imp 26319 89
all 26320
imp 26321 89
imp 26322 89
imp 1205 26323
imp 26324 89
= 2535 1224
imp 26326 89
all 26327
imp 26328 89
imp 26329 89
imp 1222 26330
imp 26331 89
imp 26332 89
imp 26325 26333
imp 26334 89
imp 26335 89
imp 26318 26336
imp 26337 89
imp 26338 14433
imp 878 26339
imp 25461 26340
all 26341
all 26342
all 26343
all 26344
all 26345
all 26346
imp 1237 23491
imp 878 26348
imp 25592 26349
all 26350
all 26351
all 26352
all 26353
all 26354
all 26355
all 26356
= 8123 1136
imp 26358 89
all 26359
imp 26360 89
imp 26361 89
imp 1134 26362
imp 26363 89
= 8123 1151
imp 26365 89
all 26366
imp 26367 89
imp 26368 89
imp 1149 26369
imp 26370 89
= 8123 1166
imp 26372 89
all 26373
imp 26374 89
imp 26375 89
imp 1164 26376
imp 26377 89
imp 26378 89
imp 26371 26379
imp 26380 89
imp 26381 89
imp 26364 26382
imp 26383 89
imp 1237 26384
imp 878 26385
imp 25613 26386
all 26387
all 26388
all 26389
all 26390
all 26391
all 26392
all 26393
all 26394
spec 1262 798 3976
spec 26395 739 26396
spec 26357 690 26397
spec 26347 519 26398
spec 26311 512 26399
spec 26252 364 26400
spec 26187 1 26401
spec 26123 112 26402
spec 26061 17 26403
spec 25999 5 26404
mp 24923 26405 3976
mp 1667 26406 3976
= 1019 1399
imp 26408 89
all 26409
imp 26410 89
+ 1404 364
= 798 26412
imp 26413 89
all 26414
imp 26415 89
imp 26416 89
imp 26411 26417
imp 26418 89
= 562 1416
imp 26420 89
all 26421
imp 26422 89
+ 1421 127
= 798 26424
imp 26425 89
all 26426
imp 26427 89
imp 26428 89
imp 26423 26429
imp 26430 89
imp 26431 2207
imp 26432 89
imp 26433 89
imp 26419 26434
imp 26435 89
= 1 25882
refl 11901
law 26438
subst 26437 11901 127 3976 26439
subst 26436 127 11901 26440 3976
mp 25939 26407 26441
mp 1578 25881 26442
mp 24898 25757 26443
subst 24826 11901 127 3976 26444
intro 26445
+ 5 519
s 26447
+ 26448 1
+ 512 519
= 26449 26450
imp 26451 89
all 26452
imp 26453 89
s 18
+ 26455 1
= 26456 25882
imp 26457 89
all 26458
imp 26459 89
imp 26460 25761
spec 790 1 3976
spec 789 364 26462
spec 26461 512 26463
+ 17 690
s 26465
+ 26466 1
= 26467 5
imp 26468 89
all 26469
imp 26470 89
+ 364 512
+ 1 519
= 22369 26473
spec 15 512 3976
spec 26474 364 26475
+ 690 519
= 7 26477
imp 26478 89
all 26479
imp 26480 89
+ 1 512
= 364 1
spec 26474 1 26475
subst 26483 11901 26482 26484 26440
subst 26481 127 26482 26485 3976
subst 26471 2663 26472 26476 26486
mp 26454 26464 26487
mp 1667 26446 26488
mp 24751 3976 26489
intro 26490
gen 26491
mp 24654 24663 26492
intro 26493
dne 26494
mp 2752 3976 26495
intro 26496
= 128 512
imp 26498 89
all 26499
imp 26500 89
imp 8789 807
imp 1015 26502
all 26503
all 26504
imp 12979 870
imp 24927 26506
all 26507
all 26508
= 11832 519
imp 26510 89
all 26511
imp 26512 89
imp 15148 1711
imp 26514 89
imp 26515 89
all 26516
imp 26517 89
imp 4468 26518
imp 4534 26519
all 26520
imp 21809 1827
imp 26522 89
imp 26523 89
all 26524
imp 26525 89
imp 26526 89
imp 24711 26527
imp 26528 89
imp 26529 89
all 26530
imp 26531 89
imp 4534 26532
imp 21805 26533
all 26534
all 26535
imp 26536 89
imp 26521 26537
imp 26538 89
imp 26539 89
imp 21796 26540
imp 26541 89
imp 22192 26542
imp 26513 26543
imp 26509 26544
imp 13412 1107
imp 22127 26546
all 26547
all 26548
= 11901 690
imp 26550 89
all 26551
imp 26552 89
imp 1724 2035
imp 26554 89
imp 26555 89
all 26556
imp 26557 89
imp 1660 26558
imp 4975 26559
all 26560
imp 21921 24781
imp 26562 89
imp 26563 89
all 26564
imp 26565 89
imp 21921 2144
imp 26567 89
imp 26568 89
all 26569
imp 26570 89
imp 26571 89
imp 26566 26572
imp 26573 89
imp 26574 89
all 26575
imp 26576 89
imp 1663 26577
imp 21917 26578
all 26579
all 26580
imp 26581 89
imp 26561 26582
imp 26583 89
imp 26584 89
imp 21908 26585
imp 26586 89
imp 22306 26587
imp 26553 26588
imp 26549 26589
all 26590
imp 13439 7807
imp 22135 26592
all 26593
all 26594
= 22369 739
imp 26596 89
all 26597
imp 26598 89
imp 21809 3081
imp 26600 89
imp 26601 89
all 26602
imp 26603 89
imp 1660 26604
imp 1663 26605
all 26606
imp 22032 3141
imp 26608 89
imp 26609 89
all 26610
imp 26611 89
imp 22032 3189
imp 26613 89
imp 26614 89
all 26615
imp 26616 89
imp 26617 89
imp 26612 26618
imp 26619 89
imp 26620 89
all 26621
imp 26622 89
imp 1663 26623
imp 1720 26624
all 26625
all 26626
imp 26627 89
imp 26607 26628
imp 26629 89
imp 26630 89
imp 1662 26631
imp 26632 89
imp 22407 26633
imp 26599 26634
imp 26595 26635
all 26636
all 26637
imp 22466 8789
imp 22249 26639
all 26640
all 26641
imp 13983 2650
imp 25267 26643
imp 26642 26644
all 26645
all 26646
all 26647
imp 22495 12979
imp 854 26649
all 26650
all 26651
imp 14240 7541
imp 1391 26653
imp 26652 26654
all 26655
all 26656
all 26657
all 26658
= 2535 741
imp 26660 89
all 26661
imp 26662 89
imp 26663 89
imp 738 26664
imp 26665 89
imp 22521 26666
imp 854 26667
all 26668
all 26669
= 2535 1853
imp 26671 89
all 26672
imp 26673 89
imp 26674 89
imp 1852 26675
imp 26676 89
= 2535 1865
imp 26678 89
all 26679
imp 26680 89
imp 26681 89
imp 1864 26682
imp 26683 89
= 2535 1877
imp 26685 89
all 26686
imp 26687 89
imp 26688 89
imp 1876 26689
imp 26690 89
imp 26691 89
imp 26684 26692
imp 26693 89
imp 26694 89
imp 26677 26695
imp 26696 89
imp 26697 89
imp 1667 26698
imp 26699 89
imp 26700 89
all 26701
imp 26702 89
imp 1660 26703
imp 1663 26704
all 26705
= 7665 1904
imp 26707 89
all 26708
imp 26709 89
imp 26710 89
imp 1903 26711
imp 26712 89
= 7665 1550
imp 26714 89
all 26715
imp 26716 89
imp 26717 89
imp 1548 26718
imp 26719 89
= 7665 1565
imp 26721 89
all 26722
imp 26723 89
imp 26724 89
imp 1563 26725
imp 26726 89
imp 26727 89
imp 26720 26728
imp 26729 89
imp 26730 89
imp 26713 26731
imp 26732 89
imp 26733 89
imp 1724 26734
imp 26735 89
imp 26736 89
all 26737
imp 26738 89
= 7665 1535
imp 26740 89
all 26741
imp 26742 89
imp 26743 89
imp 1533 26744
imp 26745 89
= 7665 1924
imp 26747 89
all 26748
imp 26749 89
imp 26750 89
imp 1923 26751
imp 26752 89
= 7665 1936
imp 26754 89
all 26755
imp 26756 89
imp 26757 89
imp 1935 26758
imp 26759 89
imp 26760 89
imp 26753 26761
imp 26762 89
imp 26763 89
imp 26746 26764
imp 26765 89
imp 26766 89
imp 1724 26767
imp 26768 89
imp 26769 89
all 26770
imp 26771 89
imp 26772 89
imp 26739 26773
imp 26774 89
imp 26775 89
all 26776
imp 26777 89
imp 1663 26778
imp 1720 26779
all 26780
all 26781
imp 26782 89
imp 26706 26783
imp 26784 89
imp 26785 89
imp 1662 26786
imp 26787 89
imp 14606 26788
imp 1391 26789
imp 26670 26790
all 26791
all 26792
all 26793
all 26794
all 26795
spec 22858 519 23000
spec 26796 512 26797
spec 26659 364 26798
spec 26648 112 26799
spec 26638 17 26800
spec 26591 5 26801
spec 26545 1 26802
mp 26505 26803 3976
spec 23022 364 23035
mp 23012 26805 23037
mp 2425 26806 3976
mp 26501 26804 26807
= 1019 519
imp 26809 89
all 26810
imp 26811 89
imp 26812 23096
= 1265 690
imp 26814 89
all 26815
imp 26816 89
imp 26817 23153
all 26818
= 1726 739
imp 26820 89
all 26821
imp 26822 89
imp 26823 23211
all 26824
all 26825
imp 25872 13984
all 26827
all 26828
all 26829
spec 26830 112 3976
spec 26826 17 26831
spec 26819 5 26832
spec 26813 1 26833
mp 2425 26834 3976
* 8509 690
s 26836
= 562 26837
imp 26838 89
all 26839
imp 26840 89
* 1 26837
+ 26842 127
= 739 26843
imp 26844 89
all 26845
imp 26846 89
imp 26847 89
imp 26841 26848
imp 26849 89
* 8526 690
s 26851
= 665 26852
imp 26853 89
all 26854
imp 26855 89
* 1 26852
+ 26857 112
= 739 26858
imp 26859 89
all 26860
imp 26861 89
imp 26862 89
imp 26856 26863
imp 26864 89
* 8543 690
s 26866
= 7 26867
imp 26868 89
all 26869
imp 26870 89
* 1 26867
+ 26872 5
= 739 26873
imp 26874 89
all 26875
imp 26876 89
imp 26877 89
imp 26871 26878
imp 26879 89
imp 26880 89
imp 26865 26881
imp 26882 89
imp 26883 89
imp 26850 26884
imp 26885 89
imp 26886 23095
imp 26812 26887
imp 26509 26888
* 1021 739
s 26890
= 1019 26891
imp 26892 89
all 26893
imp 26894 89
* 1 26891
+ 26896 364
= 798 26897
imp 26898 89
all 26899
imp 26900 89
imp 26901 89
imp 26895 26902
imp 26903 89
* 1038 739
s 26905
= 169 26906
imp 26907 89
all 26908
imp 26909 89
* 1 26906
+ 26911 17
= 798 26912
imp 26913 89
all 26914
imp 26915 89
imp 26916 89
imp 26910 26917
imp 26918 89
* 1055 739
s 26920
= 7 26921
imp 26922 89
all 26923
imp 26924 89
* 1 26921
+ 26926 5
= 798 26927
imp 26928 89
all 26929
imp 26930 89
imp 26931 89
imp 26925 26932
imp 26933 89
imp 26934 89
imp 26919 26935
imp 26936 89
imp 26937 89
imp 26904 26938
imp 26939 89
imp 26940 23152
imp 26817 26941
imp 26549 26942
all 26943
* 1266 798
s 26945
= 665 26946
imp 26947 89
all 26948
imp 26949 89
* 1 26946
+ 26951 112
= 861 26952
imp 26953 89
all 26954
imp 26955 89
imp 26956 89
imp 26950 26957
imp 26958 89
* 1283 798
s 26960
= 169 26961
imp 26962 89
all 26963
imp 26964 89
* 1 26961
+ 26966 17
= 861 26967
imp 26968 89
all 26969
imp 26970 89
imp 26971 89
imp 26965 26972
imp 26973 89
* 1300 798
s 26975
= 7 26976
imp 26977 89
all 26978
imp 26979 89
* 1 26976
+ 26981 5
= 861 26982
imp 26983 89
all 26984
imp 26985 89
imp 26986 89
imp 26980 26987
imp 26988 89
imp 26989 89
imp 26974 26990
imp 26991 89
imp 26992 89
imp 26959 26993
imp 26994 89
imp 26995 23210
imp 26823 26996
imp 26595 26997
all 26998
all 26999
imp 2476 13811
imp 25872 27001
imp 26642 27002
all 27003
all 27004
all 27005
imp 7368 14067
imp 878 27007
imp 26652 27008
all 27009
all 27010
all 27011
all 27012
= 2050 943
imp 27014 89
all 27015
imp 27016 89
imp 27017 89
imp 941 27018
imp 27019 89
= 2050 958
imp 27021 89
all 27022
imp 27023 89
imp 27024 89
imp 956 27025
imp 27026 89
= 2050 973
imp 27028 89
all 27029
imp 27030 89
imp 27031 89
imp 971 27032
imp 27033 89
imp 27034 89
imp 27027 27035
imp 27036 89
imp 27037 89
imp 27020 27038
imp 27039 89
imp 27040 14433
imp 878 27041
imp 26670 27042
all 27043
all 27044
all 27045
all 27046
all 27047
spec 23500 519 23539
spec 27048 512 27049
spec 27013 364 27050
spec 27006 112 27051
spec 27000 17 27052
spec 26944 5 27053
spec 26889 1 27054
mp 26505 27055 3976
mp 2425 27056 3976
mp 2718 27057 3976
mp 2476 26835 27058
mp 2650 26808 27059
mp 2752 3976 27060
intro 27061
mp 24651 26497 27062
intro 27063
dne 27064
intro 27065
intro 27066
gen 27067
gen 27068
gen 27069
gen 27070
intro 27071
intro 27072
intro 27073
intro 27074
gen 27075
gen 27076
gen 27077
gen 27078
gen 27079
gen 27080
gen 27081
gen 27082
mp 2770 24650 27083
intro 27084
imp 1107 807
imp 1015 27086
all 27087
all 27088
= 11832 512
imp 27090 89
all 27091
imp 27092 89
imp 15148 2035
imp 27094 89
imp 27095 89
all 27096
imp 27097 89
imp 4468 27098
imp 4534 27099
all 27100
= 3749 2045
imp 27102 89
all 27103
imp 27104 89
+ 2051 690
= 2050 27106
imp 27107 89
all 27108
imp 27109 89
imp 27110 89
imp 27105 27111
imp 27112 89
imp 27113 2093
imp 27114 89
imp 27115 89
imp 21809 27116
imp 27117 89
imp 27118 89
all 27119
imp 27120 89
imp 21809 2144
imp 27122 89
imp 27123 89
all 27124
imp 27125 89
imp 27126 89
imp 27121 27127
imp 27128 89
imp 27129 89
all 27130
imp 27131 89
imp 4534 27132
imp 21805 27133
all 27134
all 27135
imp 27136 89
imp 27101 27137
imp 27138 89
imp 27139 89
imp 21796 27140
imp 27141 89
imp 15148 2213
imp 27143 89
imp 27144 89
all 27145
imp 27146 89
imp 4468 27147
imp 4534 27148
all 27149
= 3749 1985
imp 27151 89
all 27152
imp 27153 89
+ 1990 690
= 1098 27155
imp 27156 89
all 27157
imp 27158 89
imp 27159 89
imp 27154 27160
imp 27161 89
imp 27162 2266
imp 27163 89
imp 27164 89
imp 21809 27165
imp 27166 89
imp 27167 89
all 27168
imp 27169 89
imp 21809 2317
imp 27171 89
imp 27172 89
all 27173
imp 27174 89
imp 27175 89
imp 27170 27176
imp 27177 89
imp 27178 89
all 27179
imp 27180 89
imp 4534 27181
imp 21805 27182
all 27183
all 27184
imp 27185 89
imp 27150 27186
imp 27187 89
imp 27188 89
imp 21796 27189
imp 27190 89
imp 27142 27191
imp 27093 27192
imp 27089 27193
imp 7807 870
imp 24927 27195
all 27196
all 27197
= 11901 519
imp 27199 89
all 27200
imp 27201 89
imp 1724 3081
imp 27203 89
imp 27204 89
all 27205
imp 27206 89
imp 1660 27207
imp 4975 27208
all 27209
= 6717 3091
imp 27211 89
all 27212
imp 27213 89
+ 3096 739
= 2528 27215
imp 27216 89
all 27217
imp 27218 89
imp 27219 89
imp 27214 27220
imp 27221 89
imp 27222 3138
imp 27223 89
imp 27224 89
imp 21921 27225
imp 27226 89
imp 27227 89
all 27228
imp 27229 89
imp 21921 3189
imp 27231 89
imp 27232 89
all 27233
imp 27234 89
imp 27235 89
imp 27230 27236
imp 27237 89
imp 27238 89
all 27239
imp 27240 89
imp 1663 27241
imp 21917 27242
all 27243
all 27244
imp 27245 89
imp 27210 27246
imp 27247 89
imp 27248 89
imp 21908 27249
imp 27250 89
imp 1724 1711
imp 27252 89
imp 27253 89
all 27254
imp 27255 89
imp 1660 27256
imp 4975 27257
all 27258
= 6717 1728
imp 27260 89
all 27261
imp 27262 89
+ 1734 739
= 1733 27264
imp 27265 89
all 27266
imp 27267 89
imp 27268 89
imp 27263 27269
imp 27270 89
imp 27271 1776
imp 27272 89
imp 27273 89
imp 21921 27274
imp 27275 89
imp 27276 89
all 27277
imp 27278 89
imp 21921 1827
imp 27280 89
imp 27281 89
all 27282
imp 27283 89
imp 27284 89
imp 27279 27285
imp 27286 89
imp 27287 89
all 27288
imp 27289 89
imp 1663 27290
imp 21917 27291
all 27292
all 27293
imp 27294 89
imp 27259 27295
imp 27296 89
imp 27297 89
imp 21908 27298
imp 27299 89
imp 27251 27300
imp 27202 27301
imp 27198 27302
all 27303
= 22369 690
imp 27305 89
all 27306
imp 27307 89
imp 21809 2519
imp 27309 89
imp 27310 89
all 27311
imp 27312 89
imp 1660 27313
imp 1663 27314
all 27315
imp 22032 2581
imp 27317 89
imp 27318 89
all 27319
imp 27320 89
imp 22032 2629
imp 27322 89
imp 27323 89
all 27324
imp 27325 89
imp 27326 89
imp 27321 27327
imp 27328 89
imp 27329 89
all 27330
imp 27331 89
imp 1663 27332
imp 1720 27333
all 27334
all 27335
imp 27336 89
imp 27316 27337
imp 27338 89
imp 27339 89
imp 1662 27340
imp 27341 89
imp 21809 2035
imp 27343 89
imp 27344 89
all 27345
imp 27346 89
imp 1660 27347
imp 1663 27348
all 27349
imp 22032 2096
imp 27351 89
imp 27352 89
all 27353
imp 27354 89
imp 22032 2144
imp 27356 89
imp 27357 89
all 27358
imp 27359 89
imp 27360 89
imp 27355 27361
imp 27362 89
imp 27363 89
all 27364
imp 27365 89
imp 1663 27366
imp 1720 27367
all 27368
all 27369
imp 27370 89
imp 27350 27371
imp 27372 89
imp 27373 89
imp 1662 27374
imp 27375 89
imp 27342 27376
imp 27308 27377
imp 22131 27378
all 27379
all 27380
imp 7541 3210
imp 25198 27382
imp 22139 27383
all 27384
all 27385
all 27386
imp 854 22250
all 27388
all 27389
imp 7780 2650
imp 1391 27391
imp 27390 27392
all 27393
all 27394
all 27395
all 27396
= 2528 741
imp 27398 89
all 27399
imp 27400 89
imp 27401 89
imp 738 27402
imp 27403 89
imp 13439 27404
imp 854 27405
all 27406
all 27407
imp 8035 21672
imp 1391 27409
imp 27408 27410
all 27411
all 27412
all 27413
all 27414
all 27415
imp 22466 748
imp 854 27417
all 27418
all 27419
imp 13983 1971
imp 1391 27421
imp 27420 27422
all 27423
all 27424
all 27425
all 27426
all 27427
all 27428
= 7920 863
imp 27430 89
all 27431
imp 27432 89
imp 27433 89
imp 860 27434
imp 27435 89
imp 27436 748
imp 854 27437
all 27438
all 27439
= 7920 1672
imp 27441 89
all 27442
imp 27443 89
imp 27444 89
imp 1671 27445
imp 27446 89
= 7920 1685
imp 27448 89
all 27449
imp 27450 89
imp 27451 89
imp 1684 27452
imp 27453 89
= 7920 1697
imp 27455 89
all 27456
imp 27457 89
imp 27458 89
imp 1696 27459
imp 27460 89
imp 27461 89
imp 27454 27462
imp 27463 89
imp 27464 89
imp 27447 27465
imp 27466 89
imp 27467 89
imp 1667 27468
imp 27469 89
imp 27470 89
all 27471
imp 27472 89
imp 1660 27473
imp 1663 27474
all 27475
= 14125 1735
imp 27477 89
all 27478
imp 27479 89
imp 27480 89
imp 1732 27481
imp 27482 89
= 14125 1750
imp 27484 89
all 27485
imp 27486 89
imp 27487 89
imp 1748 27488
imp 27489 89
= 14125 1765
imp 27491 89
all 27492
imp 27493 89
imp 27494 89
imp 1763 27495
imp 27496 89
imp 27497 89
imp 27490 27498
imp 27499 89
imp 27500 89
imp 27483 27501
imp 27502 89
imp 27503 89
imp 1724 27504
imp 27505 89
imp 27506 89
all 27507
imp 27508 89
= 14125 1789
imp 27510 89
all 27511
imp 27512 89
imp 27513 89
imp 1788 27514
imp 27515 89
= 14125 1801
imp 27517 89
all 27518
imp 27519 89
imp 27520 89
imp 1800 27521
imp 27522 89
= 14125 1813
imp 27524 89
all 27525
imp 27526 89
imp 27527 89
imp 1812 27528
imp 27529 89
imp 27530 89
imp 27523 27531
imp 27532 89
imp 27533 89
imp 27516 27534
imp 27535 89
imp 27536 89
imp 1724 27537
imp 27538 89
imp 27539 89
all 27540
imp 27541 89
imp 27542 89
imp 27509 27543
imp 27544 89
imp 27545 89
all 27546
imp 27547 89
imp 1663 27548
imp 1720 27549
all 27550
all 27551
imp 27552 89
imp 27476 27553
imp 27554 89
imp 27555 89
imp 1662 27556
imp 27557 89
imp 27558 1971
imp 1391 27559
imp 27440 27560
all 27561
all 27562
all 27563
all 27564
all 27565
all 27566
all 27567
spec 1982 690 3976
spec 27568 519 27569
spec 27429 512 27570
spec 27416 364 27571
spec 27397 127 27572
spec 27387 112 27573
spec 27381 17 27574
spec 27304 5 27575
spec 27194 1 27576
mp 874 27577 3976
spec 23022 127 23035
mp 23012 27579 23037
mp 878 27580 3976
mp 1391 27578 27581
* 8509 739
s 27583
= 562 27584
imp 27585 89
all 27586
imp 27587 89
* 1 27584
+ 27589 127
= 798 27590
imp 27591 89
all 27592
imp 27593 89
imp 27594 89
imp 27588 27595
imp 27596 89
* 8526 739
s 27598
= 665 27599
imp 27600 89
all 27601
imp 27602 89
* 1 27599
+ 27604 112
= 798 27605
imp 27606 89
all 27607
imp 27608 89
imp 27609 89
imp 27603 27610
imp 27611 89
* 8543 739
s 27613
= 7 27614
imp 27615 89
all 27616
imp 27617 89
* 1 27614
+ 27619 5
= 798 27620
imp 27621 89
all 27622
imp 27623 89
imp 27624 89
imp 27618 27625
imp 27626 89
imp 27627 89
imp 27612 27628
imp 27629 89
imp 27630 89
imp 27597 27631
imp 27632 89
imp 27633 27142
imp 18984 27634
* 1021 798
s 27636
= 1019 27637
imp 27638 89
all 27639
imp 27640 89
* 1 27637
+ 27642 364
= 861 27643
imp 27644 89
all 27645
imp 27646 89
imp 27647 89
imp 27641 27648
imp 27649 89
* 1038 798
s 27651
= 169 27652
imp 27653 89
all 27654
imp 27655 89
* 1 27652
+ 27657 17
= 861 27658
imp 27659 89
all 27660
imp 27661 89
imp 27662 89
imp 27656 27663
imp 27664 89
* 1055 798
s 27666
= 7 27667
imp 27668 89
all 27669
imp 27670 89
* 1 27667
+ 27672 5
= 861 27673
imp 27674 89
all 27675
imp 27676 89
imp 27677 89
imp 27671 27678
imp 27679 89
imp 27680 89
imp 27665 27681
imp 27682 89
imp 27683 89
imp 27650 27684
imp 27685 89
imp 27686 27251
imp 19006 27687
all 27688
= 1726 690
imp 27690 89
all 27691
imp 27692 89
* 1266 861
s 27694
= 665 27695
imp 27696 89
all 27697
imp 27698 89
* 1 27695
+ 27700 112
= 1098 27701
imp 27702 89
all 27703
imp 27704 89
imp 27705 89
imp 27699 27706
imp 27707 89
* 1283 861
s 27709
= 169 27710
imp 27711 89
all 27712
imp 27713 89
* 1 27710
+ 27715 17
= 1098 27716
imp 27717 89
all 27718
imp 27719 89
imp 27720 89
imp 27714 27721
imp 27722 89
* 1300 861
s 27724
= 7 27725
imp 27726 89
all 27727
imp 27728 89
* 1 27725
+ 27730 5
= 1098 27731
imp 27732 89
all 27733
imp 27734 89
imp 27735 89
imp 27729 27736
imp 27737 89
imp 27738 89
imp 27723 27739
imp 27740 89
imp 27741 89
imp 27708 27742
imp 27743 89
imp 27744 27342
imp 27693 27745
all 27746
all 27747
spec 15730 112 3976
spec 27748 17 27749
spec 27689 5 27750
spec 27635 1 27751
mp 878 27752 3976
* 8509 519
s 27754
= 562 27755
imp 27756 89
all 27757
imp 27758 89
* 1 27755
+ 27760 127
= 690 27761
imp 27762 89
all 27763
imp 27764 89
imp 27765 89
imp 27759 27766
imp 27767 89
* 8526 519
s 27769
= 665 27770
imp 27771 89
all 27772
imp 27773 89
* 1 27770
+ 27775 112
= 690 27776
imp 27777 89
all 27778
imp 27779 89
imp 27780 89
imp 27774 27781
imp 27782 89
* 8543 519
s 27784
= 7 27785
imp 27786 89
all 27787
imp 27788 89
* 1 27785
+ 27790 5
= 690 27791
imp 27792 89
all 27793
imp 27794 89
imp 27795 89
imp 27789 27796
imp 27797 89
imp 27798 89
imp 27783 27799
imp 27800 89
imp 27801 89
imp 27768 27802
imp 27803 89
imp 27804 27633
imp 18984 27805
imp 27089 27806
* 1021 690
s 27808
= 1019 27809
imp 27810 89
all 27811
imp 27812 89
* 1 27809
+ 27814 364
= 739 27815
imp 27816 89
all 27817
imp 27818 89
imp 27819 89
imp 27813 27820
imp 27821 89
* 1038 690
s 27823
= 169 27824
imp 27825 89
all 27826
imp 27827 89
* 1 27824
+ 27829 17
= 739 27830
imp 27831 89
all 27832
imp 27833 89
imp 27834 89
imp 27828 27835
imp 27836 89
* 1055 690
s 27838
= 7 27839
imp 27840 89
all 27841
imp 27842 89
* 1 27839
+ 27844 5
= 739 27845
imp 27846 89
all 27847
imp 27848 89
imp 27849 89
imp 27843 27850
imp 27851 89
imp 27852 89
imp 27837 27853
imp 27854 89
imp 27855 89
imp 27822 27856
imp 27857 89
imp 27858 27686
imp 19006 27859
imp 27198 27860
all 27861
* 1266 739
s 27863
= 665 27864
imp 27865 89
all 27866
imp 27867 89
* 1 27864
+ 27869 112
= 798 27870
imp 27871 89
all 27872
imp 27873 89
imp 27874 89
imp 27868 27875
imp 27876 89
* 1283 739
s 27878
= 169 27879
imp 27880 89
all 27881
imp 27882 89
* 1 27879
+ 27884 17
= 798 27885
imp 27886 89
all 27887
imp 27888 89
imp 27889 89
imp 27883 27890
imp 27891 89
* 1300 739
s 27893
= 7 27894
imp 27895 89
all 27896
imp 27897 89
* 1 27894
+ 27899 5
= 798 27900
imp 27901 89
all 27902
imp 27903 89
imp 27904 89
imp 27898 27905
imp 27906 89
imp 27907 89
imp 27892 27908
imp 27909 89
imp 27910 89
imp 27877 27911
imp 27912 89
imp 27913 27744
imp 27693 27914
imp 22131 27915
all 27916
all 27917
imp 3038 7368
imp 2987 27919
imp 22139 27920
all 27921
all 27922
all 27923
imp 2476 7607
imp 878 27925
imp 27390 27926
all 27927
all 27928
all 27929
all 27930
imp 21554 7862
imp 878 27932
imp 27408 27933
all 27934
all 27935
all 27936
all 27937
all 27938
imp 986 13811
imp 878 27940
imp 27420 27941
all 27942
all 27943
all 27944
all 27945
all 27946
all 27947
= 7426 888
imp 27949 89
all 27950
imp 27951 89
imp 27952 89
imp 886 27953
imp 27954 89
= 7426 905
imp 27956 89
all 27957
imp 27958 89
imp 27959 89
imp 903 27960
imp 27961 89
= 7426 922
imp 27963 89
all 27964
imp 27965 89
imp 27966 89
imp 920 27967
imp 27968 89
imp 27969 89
imp 27962 27970
imp 27971 89
imp 27972 89
imp 27955 27973
imp 27974 89
imp 986 27975
imp 878 27976
imp 27440 27977
all 27978
all 27979
all 27980
all 27981
all 27982
all 27983
all 27984
spec 1009 690 3976
spec 27985 519 27986
spec 27948 512 27987
spec 27939 364 27988
spec 27931 127 27989
spec 27924 112 27990
spec 27918 17 27991
spec 27862 5 27992
spec 27807 1 27993
mp 874 27994 3976
mp 878 27995 3976
mp 986 27996 3976
mp 935 27753 27997
mp 1848 27582 27998
intro 27999
intro 28000
gen 28001
gen 28002
gen 28003
gen 28004
intro 28005
intro 28006
gen 28007
gen 28008
gen 28009
gen 28010
gen 28011
mp 2379 27085 28012
intro 28013
mp 1662 3976 3976
intro 28015
intro 28016
mp 2164 3976 28017
intro 28018
dne 28019
mp 1660 28020 3976
intro 28021
mp 1662 3976 28022
= 665 1728
imp 28024 89
all 28025
imp 28026 89
+ 1734 112
= 1733 28028
imp 28029 89
all 28030
imp 28031 89
imp 28032 89
imp 28027 28033
imp 28034 89
imp 3062 1773
imp 28036 89
imp 28037 89
imp 28035 28038
imp 28039 89
imp 28040 89
imp 15148 28041
imp 28042 89
imp 28043 89
all 28044
imp 28045 89
+ 739 519
= 7 28047
imp 28048 89
all 28049
imp 28050 89
= 665 1529
imp 28052 89
all 28053
imp 28054 89
+ 1534 112
= 861 28056
imp 28057 89
all 28058
imp 28059 89
imp 28060 89
imp 28055 28061
imp 28062 89
imp 1692 1573
imp 28064 89
imp 28065 89
imp 28063 28066
imp 28067 89
imp 28068 89
imp 28051 28069
imp 28070 89
imp 28071 89
all 28072
imp 28073 89
imp 28046 28074
imp 27202 28075
imp 24948 28076
imp 2113 2093
imp 28078 89
imp 28079 89
imp 1724 28080
imp 28081 89
imp 28082 89
all 28083
imp 28084 89
imp 2286 2266
imp 28086 89
imp 28087 89
imp 2226 28088
imp 28089 89
imp 28090 89
all 28091
imp 28092 89
imp 28085 28093
imp 27308 28094
imp 25055 28095
all 28096
= 11793 739
imp 28098 89
all 28099
imp 28100 89
imp 3158 3138
imp 28102 89
imp 28103 89
imp 21809 28104
imp 28105 89
imp 28106 89
all 28107
imp 28108 89
+ 861 739
= 7 28110
imp 28111 89
all 28112
imp 28113 89
imp 1796 1776
imp 28115 89
imp 28116 89
imp 28114 28117
imp 28118 89
imp 28119 89
all 28120
imp 28121 89
imp 28109 28122
imp 28101 28123
imp 25194 28124
all 28125
all 28126
imp 2598 2578
imp 28128 89
imp 28129 89
imp 1395 28130
imp 28131 89
imp 28132 89
all 28133
imp 28134 89
+ 1098 364
= 7 28136
imp 28137 89
all 28138
imp 28139 89
imp 28140 28080
imp 28141 89
imp 28142 89
all 28143
imp 28144 89
imp 28135 28145
imp 25267 28146
imp 25263 28147
all 28148
all 28149
all 28150
imp 7489 7469
imp 28152 89
imp 28153 89
imp 1395 28154
imp 28155 89
imp 28156 89
all 28157
imp 28158 89
+ 1733 364
= 7 28160
imp 28161 89
all 28162
imp 28163 89
imp 28164 28104
imp 28165 89
imp 28166 89
all 28167
imp 28168 89
imp 28159 28169
imp 1391 28170
imp 25338 28171
all 28172
all 28173
all 28174
all 28175
imp 7728 7708
imp 28177 89
imp 28178 89
imp 1395 28179
imp 28180 89
imp 28181 89
all 28182
imp 28183 89
imp 1589 28130
imp 28185 89
imp 28186 89
all 28187
imp 28188 89
imp 28184 28189
imp 1391 28190
imp 25408 28191
all 28192
all 28193
all 28194
all 28195
all 28196
imp 7983 7963
imp 28198 89
imp 28199 89
imp 1395 28200
imp 28201 89
imp 28202 89
all 28203
imp 28204 89
= 7426 1597
imp 28206 89
all 28207
imp 28208 89
imp 28209 89
imp 1595 28210
imp 28211 89
= 7426 1612
imp 28213 89
all 28214
imp 28215 89
imp 28216 89
imp 1610 28217
imp 28218 89
= 7426 1627
imp 28220 89
all 28221
imp 28222 89
imp 28223 89
imp 1625 28224
imp 28225 89
imp 28226 89
imp 28219 28227
imp 28228 89
imp 28229 89
imp 28212 28230
imp 28231 89
imp 28232 89
imp 1589 28233
imp 28234 89
imp 28235 89
all 28236
imp 28237 89
imp 28205 28238
imp 1391 28239
imp 25461 28240
all 28241
all 28242
all 28243
all 28244
all 28245
all 28246
imp 13931 13911
imp 28248 89
imp 28249 89
imp 1395 28250
imp 28251 89
imp 28252 89
all 28253
imp 28254 89
imp 28255 1646
imp 1391 28256
imp 25592 28257
all 28258
all 28259
all 28260
all 28261
all 28262
all 28263
all 28264
= 14125 1535
imp 28266 89
all 28267
imp 28268 89
imp 28269 89
imp 1533 28270
imp 28271 89
= 14125 1550
imp 28273 89
all 28274
imp 28275 89
imp 28276 89
imp 1548 28277
imp 28278 89
= 14125 1565
imp 28280 89
all 28281
imp 28282 89
imp 28283 89
imp 1563 28284
imp 28285 89
imp 28286 89
imp 28279 28287
imp 28288 89
imp 28289 89
imp 28272 28290
imp 28291 89
imp 28292 89
imp 1395 28293
imp 28294 89
imp 28295 89
all 28296
imp 28297 89
imp 28298 1646
imp 1391 28299
imp 25613 28300
all 28301
all 28302
all 28303
all 28304
all 28305
all 28306
all 28307
all 28308
spec 1658 798 3976
spec 28309 739 28310
spec 28265 690 28311
spec 28247 519 28312
spec 28197 512 28313
spec 28176 364 28314
spec 28151 127 28315
spec 28127 1 28316
spec 28097 51 28317
spec 28077 5 28318
mp 24923 28319 3976
mp 27093 28320 3976
imp 15148 24845
imp 28322 89
imp 28323 89
all 28324
imp 28325 89
imp 4468 28326
imp 4534 28327
all 28328
imp 21809 24877
imp 28330 89
imp 28331 89
all 28332
imp 28333 89
imp 28334 89
imp 22220 28335
imp 28336 89
imp 28337 89
all 28338
imp 28339 89
imp 4534 28340
imp 21805 28341
all 28342
all 28343
imp 28344 89
imp 28329 28345
imp 28346 89
imp 28347 89
imp 24664 28348
mp 28347 3976 3976
intro 28350
intro 28351
mp 28349 3976 28352
intro 28353
dne 28354
mp 28329 3976 3976
intro 28356
intro 28357
mp 28346 28355 28358
intro 28359
dne 28360
spec 28328 1 28361
mp 1663 28362 3976
mp 1660 28363 3976
mp 2040 28321 28364
intro 28365
intro 28366
gen 28367
mp 2221 3976 28368
= 364 168
imp 23685 24874
imp 28371 89
imp 28372 89
imp 21809 28373
imp 28374 89
imp 28375 89
all 28376
imp 28377 89
imp 28378 89
imp 22220 28379
imp 28380 89
imp 28381 89
all 28382
imp 28383 89
imp 4534 28384
imp 28370 28385
= 1726 2561
imp 28387 89
all 28388
imp 28389 89
+ 2566 519
= 2535 28391
imp 28392 89
all 28393
imp 28394 89
imp 28395 89
imp 28390 28396
imp 28397 89
imp 28398 89
imp 2610 28399
imp 28400 89
imp 28401 89
imp 2598 28402
imp 28403 89
imp 28404 89
imp 21921 28405
imp 28406 89
imp 28407 89
all 28408
imp 28409 89
imp 28410 89
imp 22334 28411
imp 28412 89
imp 28413 89
all 28414
imp 28415 89
imp 4975 28416
imp 21917 28417
all 28418
imp 2500 2138
imp 28420 89
imp 28421 89
imp 2488 28422
imp 28423 89
imp 28424 89
imp 1724 28425
imp 28426 89
imp 28427 89
all 28428
imp 28429 89
imp 4914 28430
imp 4975 28431
all 28432
all 28419
imp 28434 89
imp 28433 28435
imp 28436 89
imp 28437 89
imp 24752 28438
mp 28437 3976 3976
intro 28440
intro 28441
mp 28439 3976 28442
intro 28443
dne 28444
mp 28434 3976 3976
intro 28446
intro 28447
mp 28436 28445 28448
intro 28449
dne 28450
spec 28419 5 28451
spec 28386 1 28452
mp 1720 28453 3976
mp 1663 28454 3976
= 562 1744
imp 28456 89
all 28457
imp 28458 89
+ 1749 127
= 1733 28460
imp 28461 89
all 28462
imp 28463 89
imp 28464 89
imp 28459 28465
imp 28466 89
imp 28467 1773
imp 28468 89
imp 28469 89
imp 24703 28470
imp 28471 89
imp 28472 89
imp 28114 28473
imp 28474 89
imp 28475 89
all 28476
imp 28477 89
= 1019 1728
imp 28479 89
all 28480
imp 28481 89
+ 1734 364
= 1733 28483
imp 28484 89
all 28485
imp 28486 89
imp 28487 89
imp 28482 28488
imp 28489 89
imp 28490 24727
imp 28491 89
imp 28492 89
imp 28114 28493
imp 28494 89
imp 28495 89
all 28496
imp 28497 89
imp 28498 89
imp 28478 28499
imp 28500 89
imp 28501 89
all 28502
imp 28503 89
spec 28502 1 3976
= 562 3106
imp 28506 89
all 28507
imp 28508 89
+ 3111 127
= 2528 28510
imp 28511 89
all 28512
imp 28513 89
imp 28514 89
imp 28509 28515
imp 28516 89
imp 28517 3135
imp 28518 89
imp 28519 89
imp 22212 28520
imp 28521 89
imp 28522 89
imp 21809 28523
imp 28524 89
imp 28525 89
all 28526
imp 28527 89
imp 28528 28478
imp 28101 28529
imp 25194 28530
= 11805 798
imp 28532 89
all 28533
imp 28534 89
+ 1098 798
= 7 28536
imp 28537 89
all 28538
imp 28539 89
imp 28540 24781
imp 28541 89
imp 28542 89
all 28543
imp 28544 89
imp 22334 28545
imp 28535 28546
imp 25263 28547
all 28548
imp 22364 25335
all 28550
all 28551
+ 798 1
= 28553 861
imp 28554 89
all 28555
imp 28556 89
imp 22032 28154
imp 28558 89
imp 28559 89
all 28560
imp 28561 89
+ 1733 861
= 7 28563
imp 28564 89
all 28565
imp 28566 89
imp 28567 28104
imp 28568 89
imp 28569 89
all 28570
imp 28571 89
imp 28562 28572
imp 28557 28573
imp 28552 28574
all 28575
all 28576
* 849 2528
+ 28578 17
s 28579
* 28580 2535
s 28581
= 7 28582
imp 28583 89
all 28584
imp 28585 89
* 1 28582
+ 28587 5
= 7426 28588
imp 28589 89
all 28590
imp 28591 89
imp 28592 89
imp 28586 28593
imp 28594 89
imp 22495 28595
imp 22451 28596
all 28597
all 28598
+ 2050 364
= 7 28600
imp 28601 89
all 28602
imp 28603 89
imp 28604 28130
imp 28605 89
imp 28606 89
all 28607
imp 28608 89
imp 28184 28609
imp 22474 28610
imp 28599 28611
all 28612
all 28613
all 28614
* 849 2535
+ 28616 17
s 28617
* 28618 7426
s 28619
= 7 28620
imp 28621 89
all 28622
imp 28623 89
* 1 28620
+ 28625 5
= 7665 28626
imp 28627 89
all 28628
imp 28629 89
imp 28630 89
imp 28624 28631
imp 28632 89
imp 22521 28633
imp 854 28634
all 28635
all 28636
+ 2528 364
= 7 28638
imp 28639 89
all 28640
imp 28641 89
imp 28642 28154
imp 28643 89
imp 28644 89
all 28645
imp 28646 89
imp 28205 28647
imp 1391 28648
imp 28637 28649
all 28650
all 28651
all 28652
all 28653
* 1109 7665
s 28655
= 7 28656
imp 28657 89
all 28658
imp 28659 89
* 1 28656
+ 28661 5
= 7920 28662
imp 28663 89
all 28664
imp 28665 89
imp 28666 89
imp 28660 28667
imp 28668 89
imp 22673 28669
imp 854 28670
all 28671
all 28672
imp 1589 28179
imp 28674 89
imp 28675 89
all 28676
imp 28677 89
imp 28255 28678
imp 1391 28679
imp 28673 28680
all 28681
all 28682
all 28683
all 28684
all 28685
* 168 14125
s 28687
= 7 28688
imp 28689 89
all 28690
imp 28691 89
* 1 28688
+ 28693 5
= 14491 28694
imp 28695 89
all 28696
imp 28697 89
imp 28698 89
imp 28692 28699
imp 28700 89
= 8123 1117
imp 28702 89
all 28703
imp 28704 89
imp 28705 89
imp 1115 28706
imp 28707 89
imp 28701 28708
imp 854 28709
all 28710
all 28711
imp 14188 14168
imp 28713 89
imp 28714 89
imp 1395 28715
imp 28716 89
imp 28717 89
all 28718
imp 28719 89
= 7920 1597
imp 28721 89
all 28722
imp 28723 89
imp 28724 89
imp 1595 28725
imp 28726 89
= 7920 1612
imp 28728 89
all 28729
imp 28730 89
imp 28731 89
imp 1610 28732
imp 28733 89
= 7920 1627
imp 28735 89
all 28736
imp 28737 89
imp 28738 89
imp 1625 28739
imp 28740 89
imp 28741 89
imp 28734 28742
imp 28743 89
imp 28744 89
imp 28727 28745
imp 28746 89
imp 28747 89
imp 1589 28748
imp 28749 89
imp 28750 89
all 28751
imp 28752 89
imp 28720 28753
imp 1391 28754
imp 28712 28755
all 28756
all 28757
all 28758
all 28759
all 28760
all 28761
* 168 14491
s 28763
= 7 28764
imp 28765 89
all 28766
imp 28767 89
* 1 28764
+ 28769 5
= 14695 28770
imp 28771 89
all 28772
imp 28773 89
imp 28774 89
imp 28768 28775
imp 28776 89
imp 28777 1124
imp 854 28778
all 28779
all 28780
imp 14554 14534
imp 28782 89
imp 28783 89
imp 1395 28784
imp 28785 89
imp 28786 89
all 28787
imp 28788 89
imp 28789 1646
imp 1391 28790
imp 28781 28791
all 28792
all 28793
all 28794
all 28795
all 28796
all 28797
all 28798
= 22906 1100
imp 28800 89
all 28801
imp 28802 89
imp 28803 89
imp 1097 28804
imp 28805 89
imp 28806 1124
imp 854 28807
all 28808
all 28809
= 14695 1535
imp 28811 89
all 28812
imp 28813 89
imp 28814 89
imp 1533 28815
imp 28816 89
= 14695 1550
imp 28818 89
all 28819
imp 28820 89
imp 28821 89
imp 1548 28822
imp 28823 89
= 14695 1565
imp 28825 89
all 28826
imp 28827 89
imp 28828 89
imp 1563 28829
imp 28830 89
imp 28831 89
imp 28824 28832
imp 28833 89
imp 28834 89
imp 28817 28835
imp 28836 89
imp 28837 89
imp 1395 28838
imp 28839 89
imp 28840 89
all 28841
imp 28842 89
imp 28843 1646
imp 1391 28844
imp 28810 28845
all 28846
all 28847
all 28848
all 28849
all 28850
all 28851
all 28852
all 28853
spec 1658 1098 3976
spec 28854 861 28855
spec 28799 798 28856
spec 28762 739 28857
spec 28686 690 28858
spec 28654 519 28859
spec 28615 512 28860
spec 28577 364 28861
spec 28549 5 28862
spec 28531 1 28863
mp 25055 28864 3976
mp 27308 28865 3976
mp 2101 28866 3976
mp 2274 3976 28867
imp 28490 1776
imp 28869 89
imp 28870 89
imp 28114 28871
imp 28872 89
imp 28873 89
all 28874
imp 28875 89
imp 23693 28876
imp 28101 28877
imp 25194 28878
= 1265 2530
imp 28880 89
all 28881
imp 28882 89
+ 2536 512
= 2535 28884
imp 28885 89
all 28886
imp 28887 89
imp 28888 89
imp 28883 28889
imp 28890 89
imp 28891 2578
imp 28892 89
imp 28893 89
imp 21921 28894
imp 28895 89
imp 28896 89
all 28897
imp 28898 89
= 1265 2045
imp 28900 89
all 28901
imp 28902 89
+ 2051 512
= 2050 28904
imp 28905 89
all 28906
imp 28907 89
imp 28908 89
imp 28903 28909
imp 28910 89
imp 28911 2093
imp 28912 89
imp 28913 89
imp 28540 28914
imp 28915 89
imp 28916 89
all 28917
imp 28918 89
imp 28899 28919
imp 28535 28920
imp 25263 28921
all 28922
spec 28577 17 28861
spec 28923 1 28924
spec 28879 112 28925
mp 25055 28926 3976
mp 27308 28927 3976
mp 2149 28928 3976
mp 2322 28868 28929
intro 28930
mp 2325 28505 28931
intro 28932
intro 28933
mp 2149 3976 3976
intro 28935
intro 28936
mp 2151 3976 28937
intro 28938
dne 28939
mp 2149 28934 28940
intro 28941
mp 2101 3976 3976
intro 28943
intro 28944
mp 2151 3976 28945
intro 28946
dne 28947
mp 2101 28942 28948
intro 28949
mp 2152 28950 3976
mp 28504 3976 28951
intro 28952
gen 28953
mp 2154 28455 28954
intro 28955
dne 28956
intro 28957
intro 28958
gen 28959
gen 28960
mp 2332 28369 28961
intro 28962
mp 2335 28023 28963
intro 28964
intro 28965
intro 28966
intro 28967
gen 28968
gen 28969
gen 28970
gen 28971
gen 28972
gen 28973
gen 28974
gen 28975
gen 28976
gen 28977
mp 2351 28014 28978
intro 28979
mp 1847 3976 28017
intro 28981
dne 28982
mp 1660 28983 3976
intro 28984
mp 1662 3976 28985
= 665 1985
imp 28987 89
all 28988
imp 28989 89
+ 1990 112
= 1098 28991
imp 28992 89
all 28993
imp 28994 89
imp 28995 89
imp 28990 28996
imp 28997 89
imp 2013 2263
imp 28999 89
imp 29000 89
imp 28998 29001
imp 29002 89
imp 29003 89
imp 15148 29004
imp 29005 89
imp 29006 89
all 29007
imp 29008 89
= 665 1399
imp 29010 89
all 29011
imp 29012 89
+ 1404 112
= 798 29014
imp 29015 89
all 29016
imp 29017 89
imp 29018 89
imp 29013 29019
imp 29020 89
imp 2194 1447
imp 29022 89
imp 29023 89
imp 29021 29024
imp 29025 89
imp 29026 89
imp 15148 29027
imp 29028 89
imp 29029 89
all 29030
imp 29031 89
imp 29009 29032
imp 27202 29033
imp 27198 29034
imp 1724 28117
imp 29036 89
imp 29037 89
all 29038
imp 29039 89
imp 1724 1579
imp 29041 89
imp 29042 89
all 29043
imp 29044 89
imp 29040 29045
imp 27308 29046
imp 22131 29047
all 29048
imp 21809 28080
imp 29050 89
imp 29051 89
all 29052
imp 29053 89
imp 21809 28088
imp 29055 89
imp 29056 89
all 29057
imp 29058 89
imp 29054 29059
imp 28101 29060
imp 22139 29061
all 29062
all 29063
imp 1395 28104
imp 29065 89
imp 29066 89
all 29067
imp 29068 89
imp 1395 28117
imp 29070 89
imp 29071 89
all 29072
imp 29073 89
imp 29069 29074
imp 25267 29075
imp 22253 29076
all 29077
all 29078
all 29079
imp 854 22365
all 29081
all 29082
imp 1395 28080
imp 29084 89
imp 29085 89
all 29086
imp 29087 89
imp 28135 29088
imp 1391 29089
imp 29083 29090
all 29091
all 29092
all 29093
all 29094
imp 22466 26666
imp 854 29096
all 29097
all 29098
= 2528 1466
imp 29100 89
all 29101
imp 29102 89
imp 29103 89
imp 1464 29104
imp 29105 89
= 2528 1481
imp 29107 89
all 29108
imp 29109 89
imp 29110 89
imp 1479 29111
imp 29112 89
= 2528 1496
imp 29114 89
all 29115
imp 29116 89
imp 29117 89
imp 1494 29118
imp 29119 89
imp 29120 89
imp 29113 29121
imp 29122 89
imp 29123 89
imp 29106 29124
imp 29125 89
imp 29126 89
imp 1395 29127
imp 29128 89
imp 29129 89
all 29130
imp 29131 89
imp 28159 29132
imp 1391 29133
imp 29099 29134
all 29135
all 29136
all 29137
all 29138
all 29139
imp 22495 748
imp 854 29141
all 29142
all 29143
imp 28184 1515
imp 1391 29145
imp 29144 29146
all 29147
all 29148
all 29149
all 29150
all 29151
all 29152
= 8123 863
imp 29154 89
all 29155
imp 29156 89
imp 29157 89
imp 860 29158
imp 29159 89
imp 29160 748
imp 854 29161
all 29162
all 29163
= 7920 1405
imp 29165 89
all 29166
imp 29167 89
imp 29168 89
imp 1403 29169
imp 29170 89
= 7920 1422
imp 29172 89
all 29173
imp 29174 89
imp 29175 89
imp 1420 29176
imp 29177 89
= 7920 1439
imp 29179 89
all 29180
imp 29181 89
imp 29182 89
imp 1437 29183
imp 29184 89
imp 29185 89
imp 29178 29186
imp 29187 89
imp 29188 89
imp 29171 29189
imp 29190 89
imp 29191 89
imp 1395 29192
imp 29193 89
imp 29194 89
all 29195
imp 29196 89
imp 29197 1515
imp 1391 29198
imp 29164 29199
all 29200
all 29201
all 29202
all 29203
all 29204
all 29205
all 29206
spec 1526 739 3976
spec 29207 690 29208
spec 29153 519 29209
spec 29140 512 29210
spec 29095 364 29211
spec 29080 127 29212
spec 29064 1 29213
spec 29049 51 29214
spec 29035 5 29215
mp 27089 29216 3976
mp 27093 29217 3976
= 562 2015
imp 29219 89
all 29220
imp 29221 89
+ 2020 127
= 1098 29223
imp 29224 89
all 29225
imp 29226 89
imp 29227 89
imp 29222 29228
imp 29229 89
imp 29230 89
imp 2013 29231
imp 29232 89
imp 29233 89
imp 1998 29234
imp 29235 89
imp 29236 89
imp 15148 29237
imp 29238 89
imp 29239 89
all 29240
imp 29241 89
imp 4468 29242
imp 4534 29243
all 29244
= 1265 2076
imp 29246 89
all 29247
imp 29248 89
+ 2081 512
= 2050 29250
imp 29251 89
all 29252
imp 29253 89
imp 29254 89
imp 29249 29255
imp 29256 89
imp 29257 89
imp 2125 29258
imp 29259 89
imp 29260 89
imp 2113 29261
imp 29262 89
imp 29263 89
imp 21809 29264
imp 29265 89
imp 29266 89
all 29267
imp 29268 89
imp 29269 89
imp 27121 29270
imp 29271 89
imp 29272 89
all 29273
imp 29274 89
imp 4534 29275
imp 21805 29276
all 29277
all 29278
imp 29279 89
imp 29245 29280
imp 29281 89
imp 29282 89
imp 24664 29283
mp 29282 3976 3976
intro 29285
intro 29286
mp 29284 3976 29287
intro 29288
dne 29289
mp 29245 3976 3976
intro 29291
intro 29292
mp 29281 29290 29293
intro 29294
dne 29295
spec 29244 1 29296
mp 1663 29297 3976
mp 1660 29298 3976
mp 1716 29218 29299
intro 29300
intro 29301
gen 29302
mp 1899 3976 29303
= 1019 2045
imp 29305 89
all 29306
imp 29307 89
+ 2051 364
= 2050 29309
imp 29310 89
all 29311
imp 29312 89
imp 29313 89
imp 29308 29314
imp 29315 89
imp 29316 29261
imp 29317 89
imp 29318 89
imp 21809 29319
imp 29320 89
imp 29321 89
all 29322
imp 29323 89
imp 29324 89
imp 27121 29325
imp 29326 89
imp 29327 89
all 29328
imp 29329 89
imp 4534 29330
imp 28370 29331
= 1726 3121
imp 29333 89
all 29334
imp 29335 89
+ 3126 519
= 2528 29337
imp 29338 89
all 29339
imp 29340 89
imp 29341 89
imp 29336 29342
imp 29343 89
imp 29344 89
imp 3170 29345
imp 29346 89
imp 29347 89
imp 3158 29348
imp 29349 89
imp 29350 89
imp 21921 29351
imp 29352 89
imp 29353 89
all 29354
imp 29355 89
imp 29356 89
imp 27230 29357
imp 29358 89
imp 29359 89
all 29360
imp 29361 89
imp 4975 29362
imp 21917 29363
all 29364
imp 3062 1821
imp 29366 89
imp 29367 89
imp 3050 29368
imp 29369 89
imp 29370 89
imp 1724 29371
imp 29372 89
imp 29373 89
all 29374
imp 29375 89
imp 4914 29376
imp 4975 29377
all 29378
all 29365
imp 29380 89
imp 29379 29381
imp 29382 89
imp 29383 89
imp 24752 29384
mp 29383 3976 3976
intro 29386
intro 29387
mp 29385 3976 29388
intro 29389
dne 29390
mp 29380 3976 3976
intro 29392
intro 29393
mp 29382 29391 29394
intro 29395
dne 29396
spec 29365 5 29397
spec 29332 1 29398
mp 1720 29399 3976
mp 1663 29400 3976
= 562 2000
imp 29402 89
all 29403
imp 29404 89
+ 2005 127
= 1098 29406
imp 29407 89
all 29408
imp 29409 89
imp 29410 89
imp 29405 29411
imp 29412 89
imp 29413 2263
imp 29414 89
imp 29415 89
imp 27162 29416
imp 29417 89
imp 29418 89
imp 21809 29419
imp 29420 89
imp 29421 89
all 29422
imp 29423 89
= 1019 1985
imp 29425 89
all 29426
imp 29427 89
+ 1990 364
= 1098 29429
imp 29430 89
all 29431
imp 29432 89
imp 29433 89
imp 29428 29434
imp 29435 89
= 1265 2015
imp 29437 89
all 29438
imp 29439 89
+ 2020 512
= 1098 29441
imp 29442 89
all 29443
imp 29444 89
imp 29445 89
imp 29440 29446
imp 29447 89
imp 29448 89
imp 2298 29449
imp 29450 89
imp 29451 89
imp 29436 29452
imp 29453 89
imp 29454 89
imp 21809 29455
imp 29456 89
imp 29457 89
all 29458
imp 29459 89
imp 29460 89
imp 29424 29461
imp 29462 89
imp 29463 89
all 29464
imp 29465 89
spec 29464 1 3976
= 562 2061
imp 29468 89
all 29469
imp 29470 89
+ 2066 127
= 2050 29472
imp 29473 89
all 29474
imp 29475 89
imp 29476 89
imp 29471 29477
imp 29478 89
imp 29479 2090
imp 29480 89
imp 29481 89
imp 27113 29482
imp 29483 89
imp 29484 89
imp 21809 29485
imp 29486 89
imp 29487 89
all 29488
imp 29489 89
imp 29490 29424
imp 28101 29491
imp 22139 29492
imp 27230 27279
imp 28535 29494
imp 22253 29495
all 29496
imp 22032 28130
imp 29498 89
imp 29499 89
all 29500
imp 29501 89
imp 22032 28080
imp 29503 89
imp 29504 89
all 29505
imp 29506 89
imp 29502 29507
imp 28557 29508
imp 22368 29509
all 29510
all 29511
imp 28159 29069
imp 22474 29513
imp 22470 29514
all 29515
all 29516
all 29517
imp 28184 28135
imp 1391 29519
imp 22499 29520
all 29521
all 29522
all 29523
all 29524
= 7426 1466
imp 29526 89
all 29527
imp 29528 89
imp 29529 89
imp 1464 29530
imp 29531 89
= 7426 1481
imp 29533 89
all 29534
imp 29535 89
imp 29536 89
imp 1479 29537
imp 29538 89
= 7426 1496
imp 29540 89
all 29541
imp 29542 89
imp 29543 89
imp 1494 29544
imp 29545 89
imp 29546 89
imp 29539 29547
imp 29548 89
imp 29549 89
imp 29532 29550
imp 29551 89
imp 29552 89
imp 1395 29553
imp 29554 89
imp 29555 89
all 29556
imp 29557 89
imp 28205 29558
imp 1391 29559
imp 22532 29560
all 29561
all 29562
all 29563
all 29564
all 29565
imp 28255 1515
imp 1391 29567
imp 22677 29568
all 29569
all 29570
all 29571
all 29572
all 29573
all 29574
= 14125 1405
imp 29576 89
all 29577
imp 29578 89
imp 29579 89
imp 1403 29580
imp 29581 89
= 14125 1422
imp 29583 89
all 29584
imp 29585 89
imp 29586 89
imp 1420 29587
imp 29588 89
= 14125 1439
imp 29590 89
all 29591
imp 29592 89
imp 29593 89
imp 1437 29594
imp 29595 89
imp 29596 89
imp 29589 29597
imp 29598 89
imp 29599 89
imp 29582 29600
imp 29601 89
imp 29602 89
imp 1395 29603
imp 29604 89
imp 29605 89
all 29606
imp 29607 89
imp 29608 1515
imp 1391 29609
imp 22869 29610
all 29611
all 29612
all 29613
all 29614
all 29615
all 29616
all 29617
spec 1526 861 3976
spec 29618 798 29619
spec 29575 739 29620
spec 29566 690 29621
spec 29525 519 29622
spec 29518 512 29623
spec 29512 364 29624
spec 29497 5 29625
spec 29493 1 29626
mp 22131 29627 3976
mp 27308 29628 3976
mp 1784 29629 3976
mp 1919 3976 29630
imp 29316 2093
imp 29632 89
imp 29633 89
imp 21809 29634
imp 29635 89
imp 29636 89
all 29637
imp 29638 89
imp 29436 2266
imp 29640 89
imp 29641 89
imp 21809 29642
imp 29643 89
imp 29644 89
all 29645
imp 29646 89
imp 29639 29647
imp 28101 29648
imp 22139 29649
= 1265 3091
imp 29651 89
all 29652
imp 29653 89
+ 3096 512
= 2528 29655
imp 29656 89
all 29657
imp 29658 89
imp 29659 89
imp 29654 29660
imp 29661 89
imp 29662 3138
imp 29663 89
imp 29664 89
imp 21921 29665
imp 29666 89
imp 29667 89
all 29668
imp 29669 89
= 1265 1728
imp 29671 89
all 29672
imp 29673 89
+ 1734 512
= 1733 29675
imp 29676 89
all 29677
imp 29678 89
imp 29679 89
imp 29674 29680
imp 29681 89
imp 29682 1776
imp 29683 89
imp 29684 89
imp 21921 29685
imp 29686 89
imp 29687 89
all 29688
imp 29689 89
imp 29670 29690
imp 28535 29691
imp 22253 29692
all 29693
spec 29512 17 29624
spec 29694 1 29695
spec 29650 112 29696
mp 22131 29697 3976
mp 27308 29698 3976
mp 1832 29699 3976
mp 1955 29631 29700
intro 29701
mp 1958 29467 29702
intro 29703
intro 29704
mp 1832 3976 3976
intro 29706
intro 29707
mp 1834 3976 29708
intro 29709
dne 29710
mp 1832 29705 29711
intro 29712
mp 1784 3976 3976
intro 29714
intro 29715
mp 1834 3976 29716
intro 29717
dne 29718
mp 1784 29713 29719
intro 29720
mp 1835 29721 3976
mp 29466 3976 29722
intro 29723
gen 29724
mp 1837 29401 29725
intro 29726
dne 29727
intro 29728
intro 29729
gen 29730
gen 29731
mp 1965 29304 29732
intro 29733
mp 1968 28986 29734
intro 29735
intro 29736
intro 29737
intro 29738
gen 29739
gen 29740
gen 29741
gen 29742
gen 29743
gen 29744
gen 29745
gen 29746
gen 29747
mp 1983 28980 29748
intro 29749
imp 26436 89
imp 2170 29751
imp 29752 89
imp 29753 89
all 29754
imp 29755 89
s 25882
+ 29757 1
= 29758 1585
imp 29759 89
all 29760
imp 29761 89
imp 25939 89
imp 29762 29763
imp 29764 89
spec 29754 11901 3976
= 11988 5
imp 29767 89
all 29768
imp 29769 89
+ 127 512
= 1 1585
spec 26474 127 26475
refl 1180
law 29774
subst 29772 1180 29771 29773 29775
+ 512 690
= 7 29777
imp 29778 89
all 29779
imp 29780 89
subst 26437 11901 26482 26484 26439
= 22369 519
imp 29783 89
all 29784
imp 29785 89
= 11793 5
imp 29787 89
all 29788
imp 29789 89
+ 512 5
= 26467 29791
imp 29792 89
all 29793
imp 29794 89
imp 29790 29795
imp 683 29796
= 665 519
imp 29798 89
all 29799
imp 29800 89
= 3716 25882
imp 29802 89
all 29803
imp 29804 89
imp 108 29805
imp 29801 29806
all 29807
spec 731 1 3976
spec 730 127 29809
spec 29808 512 29810
spec 29797 512 29811
mp 1395 29812 3976
spec 92 512 3976
mp 29786 29813 29814
subst 29781 26482 11901 29782 29815
subst 29770 29771 1180 29776 29816
mp 29762 3976 29817
imp 25812 25996
imp 25761 29819
imp 24948 29820
imp 25865 26057
imp 19042 29822
imp 25055 29823
all 29824
imp 7607 26118
imp 2987 29826
imp 25194 29827
all 29828
all 29829
imp 7862 26181
imp 25872 29831
imp 25263 29832
all 29833
all 29834
all 29835
imp 13811 26245
imp 878 29837
imp 25338 29838
all 29839
all 29840
all 29841
all 29842
imp 14067 26303
imp 878 29844
imp 25408 29845
all 29846
all 29847
all 29848
all 29849
all 29850
imp 14433 26338
imp 878 29852
imp 25461 29853
all 29854
all 29855
all 29856
all 29857
all 29858
all 29859
imp 23491 1237
imp 878 29861
imp 25592 29862
all 29863
all 29864
all 29865
all 29866
all 29867
all 29868
all 29869
imp 26384 1237
imp 878 29871
imp 25613 29872
all 29873
all 29874
all 29875
all 29876
all 29877
all 29878
all 29879
all 29880
spec 1249 798 3976
spec 29881 739 29882
spec 29870 690 29883
spec 29860 519 29884
spec 29851 512 29885
spec 29843 364 29886
spec 29836 1 29887
spec 29830 112 29888
spec 29825 17 29889
spec 29821 5 29890
mp 24923 29891 3976
imp 23030 186
imp 683 29893
spec 15945 127 15946
spec 29894 364 29895
mp 1395 29896 3976
mp 27093 29897 3976
mp 1667 29892 29898
mp 1578 29899 3976
mp 25939 29818 29900
intro 29901
mp 29765 29766 29902
intro 29903
intro 29904
mp 1578 3976 3976
intro 29906
intro 29907
mp 1580 3976 29908
intro 29909
dne 29910
mp 1578 29905 29911
intro 29912
mp 1395 3976 3976
intro 29914
intro 29915
mp 1580 3976 29916
intro 29917
dne 29918
mp 1395 29913 29919
intro 29920
mp 1581 29921 3976
mp 29756 3976 29922
intro 29923
gen 29924
mp 1583 3976 29925
intro 29926
dne 29927
intro 29928
intro 29929
intro 29930
gen 29931
gen 29932
gen 29933
gen 29934
gen 29935
gen 29936
gen 29937
gen 29938
gen 29939
gen 29940
mp 1659 29750 29941
intro 29942
= 1019 1591
imp 29944 89
all 29945
imp 29946 89
+ 1596 364
= 739 29948
imp 29949 89
all 29950
imp 29951 89
imp 29952 89
imp 29947 29953
imp 29954 89
= 562 1606
imp 29956 89
all 29957
imp 29958 89
+ 1611 127
= 739 29960
imp 29961 89
all 29962
imp 29963 89
imp 29964 89
imp 29959 29965
imp 29966 89
imp 29967 1885
imp 29968 89
imp 29969 89
imp 29955 29970
imp 29971 89
imp 29972 89
imp 1667 29973
imp 29974 89
imp 29975 89
all 29976
imp 29977 89
spec 29976 1 3976
* 14995 798
s 29980
= 1019 29981
imp 29982 89
all 29983
imp 29984 89
* 1 29981
+ 29986 364
= 861 29987
imp 29988 89
all 29989
imp 29990 89
imp 29991 89
imp 29985 29992
imp 29993 89
* 15012 798
s 29995
= 562 29996
imp 29997 89
all 29998
imp 29999 89
* 1 29996
+ 30001 127
= 861 30002
imp 30003 89
all 30004
imp 30005 89
imp 30006 89
imp 30000 30007
imp 30008 89
* 15029 798
s 30010
= 7 30011
imp 30012 89
all 30013
imp 30014 89
* 1 30011
+ 30016 5
= 861 30017
imp 30018 89
all 30019
imp 30020 89
imp 30021 89
imp 30015 30022
imp 30023 89
imp 30024 89
imp 30009 30025
imp 30026 89
imp 30027 89
imp 29994 30028
imp 30029 89
* 14995 690
s 30031
= 1019 30032
imp 30033 89
all 30034
imp 30035 89
* 1 30032
+ 30037 364
= 739 30038
imp 30039 89
all 30040
imp 30041 89
imp 30042 89
imp 30036 30043
imp 30044 89
* 15012 690
s 30046
= 562 30047
imp 30048 89
all 30049
imp 30050 89
* 1 30047
+ 30052 127
= 739 30053
imp 30054 89
all 30055
imp 30056 89
imp 30057 89
imp 30051 30058
imp 30059 89
* 15029 690
s 30061
= 7 30062
imp 30063 89
all 30064
imp 30065 89
* 1 30062
+ 30067 5
= 739 30068
imp 30069 89
all 30070
imp 30071 89
imp 30072 89
imp 30066 30073
imp 30074 89
imp 30075 89
imp 30060 30076
imp 30077 89
imp 30078 89
imp 30045 30079
imp 30080 89
imp 30030 30081
imp 25761 30082
imp 27198 30083
* 8304 861
s 30085
= 1265 30086
imp 30087 89
all 30088
imp 30089 89
* 1 30086
+ 30091 512
= 1098 30092
imp 30093 89
all 30094
imp 30095 89
imp 30096 89
imp 30090 30097
imp 30098 89
* 8321 861
s 30100
= 169 30101
imp 30102 89
all 30103
imp 30104 89
* 1 30101
+ 30106 17
= 1098 30107
imp 30108 89
all 30109
imp 30110 89
imp 30111 89
imp 30105 30112
imp 30113 89
* 8338 861
s 30115
= 7 30116
imp 30117 89
all 30118
imp 30119 89
* 1 30116
+ 30121 5
= 1098 30122
imp 30123 89
all 30124
imp 30125 89
imp 30126 89
imp 30120 30127
imp 30128 89
imp 30129 89
imp 30114 30130
imp 30131 89
imp 30132 89
imp 30099 30133
imp 30134 89
* 8304 739
s 30136
= 1265 30137
imp 30138 89
all 30139
imp 30140 89
* 1 30137
+ 30142 512
= 798 30143
imp 30144 89
all 30145
imp 30146 89
imp 30147 89
imp 30141 30148
imp 30149 89
* 8321 739
s 30151
= 169 30152
imp 30153 89
all 30154
imp 30155 89
* 1 30152
+ 30157 17
= 798 30158
imp 30159 89
all 30160
imp 30161 89
imp 30162 89
imp 30156 30163
imp 30164 89
* 8338 739
s 30166
= 7 30167
imp 30168 89
all 30169
imp 30170 89
* 1 30167
+ 30172 5
= 798 30173
imp 30174 89
all 30175
imp 30176 89
imp 30177 89
imp 30171 30178
imp 30179 89
imp 30180 89
imp 30165 30181
imp 30182 89
imp 30183 89
imp 30150 30184
imp 30185 89
imp 30135 30186
imp 19042 30187
imp 22131 30188
all 30189
imp 7368 3038
imp 2987 30191
imp 22139 30192
all 30193
all 30194
imp 7607 2476
imp 25872 30196
imp 22253 30197
all 30198
all 30199
all 30200
imp 7862 7368
imp 878 30202
imp 29083 30203
all 30204
all 30205
all 30206
all 30207
imp 13811 27040
imp 878 30209
imp 29099 30210
all 30211
all 30212
all 30213
all 30214
all 30215
imp 14067 986
imp 878 30217
imp 29144 30218
all 30219
all 30220
all 30221
all 30222
all 30223
all 30224
= 7665 888
imp 30226 89
all 30227
imp 30228 89
imp 30229 89
imp 886 30230
imp 30231 89
= 7665 905
imp 30233 89
all 30234
imp 30235 89
imp 30236 89
imp 903 30237
imp 30238 89
= 7665 922
imp 30240 89
all 30241
imp 30242 89
imp 30243 89
imp 920 30244
imp 30245 89
imp 30246 89
imp 30239 30247
imp 30248 89
imp 30249 89
imp 30232 30250
imp 30251 89
imp 30252 986
imp 878 30253
imp 29164 30254
all 30255
all 30256
all 30257
all 30258
all 30259
all 30260
all 30261
spec 997 739 3976
spec 30262 690 30263
spec 30225 519 30264
spec 30216 512 30265
spec 30208 364 30266
spec 30201 1 30267
spec 30195 112 30268
spec 30190 17 30269
spec 30084 5 30270
mp 27089 30271 3976
mp 1667 30272 29898
mp 1452 30273 3976
mp 1509 29914 30274
intro 30275
mp 1512 29979 30276
intro 30277
intro 30278
mp 1452 3976 3976
intro 30280
intro 30281
mp 1454 3976 30282
intro 30283
dne 30284
mp 1452 30279 30285
intro 30286
mp 1454 3976 29916
intro 30288
dne 30289
mp 1395 30287 30290
intro 30291
mp 1455 30292 3976
mp 29978 3976 30293
intro 30294
gen 30295
mp 1457 3976 30296
intro 30297
dne 30298
intro 30299
intro 30300
intro 30301
gen 30302
gen 30303
gen 30304
gen 30305
gen 30306
gen 30307
gen 30308
gen 30309
gen 30310
mp 1527 29943 30311
intro 30312
imp 318 17505
imp 121 30314
spec 214 5 3976
spec 30315 1 30316
= 665 6
imp 30318 89
all 30319
imp 30320 89
imp 30321 121
spec 306 5 3976
spec 30322 1 30323
imp 18117 15942
spec 110 6 3976
spec 30325 193 30326
mp 1384 30327 3976
mp 173 30324 30328
mp 108 30317 30329
spec 306 1 3976
spec 305 5 30331
= 193 6
imp 20756 186
spec 110 193 3976
spec 30334 6 30335
subst 18104 6 193 3976 18143
mp 30333 30336 30337
mp 15554 30332 30338
mp 204 30330 30339
intro 30340
gen 30341
gen 30342
mp 1387 30313 30343
intro 30344
= 7 13196
imp 30346 89
all 30347
imp 30348 89
+ 13201 5
= 798 30350
imp 30351 89
all 30352
imp 30353 89
imp 30354 89
imp 30349 30355
imp 30356 89
= 512 1
imp 30357 30358
imp 23815 30359
= 169 13289
imp 30361 89
all 30362
imp 30363 89
+ 13294 17
= 861 30365
imp 30366 89
all 30367
imp 30368 89
imp 30369 89
imp 30364 30370
imp 30371 89
= 7 13289
imp 30373 89
all 30374
imp 30375 89
+ 13294 5
= 861 30377
imp 30378 89
all 30379
imp 30380 89
imp 30381 89
imp 30376 30382
imp 30383 89
imp 30384 104
imp 30372 30385
all 30386
* 222 861
s 30388
= 169 30389
imp 30390 89
all 30391
imp 30392 89
* 1 30389
+ 30394 17
= 1098 30395
imp 30396 89
all 30397
imp 30398 89
imp 30399 89
imp 30393 30400
imp 30401 89
= 7 30389
imp 30403 89
all 30404
imp 30405 89
+ 30394 5
= 1098 30407
imp 30408 89
all 30409
imp 30410 89
imp 30411 89
imp 30406 30412
imp 30413 89
imp 30414 104
imp 30402 30415
all 30416
all 30417
= 1733 462
imp 30419 89
all 30420
imp 30421 89
imp 30422 89
imp 460 30423
imp 30424 89
= 1733 617
imp 30426 89
all 30427
imp 30428 89
imp 30429 89
imp 616 30430
imp 30431 89
imp 30432 104
imp 30425 30433
all 30434
all 30435
all 30436
spec 630 690 3976
spec 30437 519 30438
spec 30418 1020 30439
spec 30387 364 30440
spec 30360 17 30441
mp 1281 30442 3976
mp 1333 30443 3976
mp 1364 3976 30444
= 7 13211
imp 30446 89
all 30447
imp 30448 89
+ 13216 5
= 798 30450
imp 30451 89
all 30452
imp 30453 89
imp 30454 89
imp 30449 30455
imp 30456 89
imp 30457 26483
imp 23827 30458
= 7 13304
imp 30460 89
all 30461
imp 30462 89
+ 13309 5
= 861 30464
imp 30465 89
all 30466
imp 30467 89
imp 30468 89
imp 30463 30469
imp 30470 89
imp 30471 104
imp 13317 30472
all 30473
spec 30418 1037 30439
spec 30474 127 30475
spec 30459 5 30476
mp 1298 30477 3976
mp 1345 30478 3976
mp 1365 3976 30479
imp 13239 17894
imp 23839 30481
imp 13332 104
imp 23881 30483
all 30484
spec 30418 1054 30439
spec 30485 112 30486
spec 30482 1 30487
mp 1315 30488 3976
mp 1357 30489 3976
mp 1366 30480 30490
intro 30491
mp 1369 30445 30492
intro 30493
intro 30494
mp 1357 3976 3976
intro 30496
intro 30497
mp 1359 3976 30498
intro 30499
dne 30500
mp 1357 30495 30501
intro 30502
mp 1345 3976 3976
intro 30504
intro 30505
mp 1359 3976 30506
intro 30507
dne 30508
mp 1345 30503 30509
intro 30510
mp 1360 3976 3976
intro 30512
intro 30513
mp 1362 3976 30514
intro 30515
dne 30516
mp 1360 30511 30517
intro 30518
mp 1333 3976 3976
intro 30520
intro 30521
mp 1362 3976 30522
intro 30523
dne 30524
mp 1333 30519 30525
intro 30526
mp 1363 30527 3976
intro 30528
mp 1315 3976 3976
intro 30530
intro 30531
mp 1317 3976 30532
intro 30533
dne 30534
mp 1315 30529 30535
intro 30536
mp 1298 3976 3976
intro 30538
intro 30539
mp 1317 3976 30540
intro 30541
dne 30542
mp 1298 30537 30543
intro 30544
mp 1318 3976 3976
intro 30546
intro 30547
mp 1320 3976 30548
intro 30549
dne 30550
mp 1318 30545 30551
intro 30552
mp 1281 3976 3976
intro 30554
intro 30555
mp 1320 3976 30556
intro 30557
dne 30558
mp 1281 30553 30559
intro 30560
mp 1321 30561 3976
intro 30562
intro 30563
gen 30564
gen 30565
gen 30566
gen 30567
gen 30568
gen 30569
gen 30570
gen 30571
gen 30572
mp 1383 30345 30573
intro 30574
= 7 23229
imp 30576 89
all 30577
imp 30578 89
+ 23234 5
= 861 30580
imp 30581 89
all 30582
imp 30583 89
imp 30584 89
imp 30579 30585
imp 30586 89
imp 30587 89
all 30588
imp 1107 89
all 30590
imp 30591 89
= 1733 257
imp 30593 89
all 30594
imp 30595 89
imp 30596 89
imp 246 30597
imp 30598 89
imp 30599 89
all 30600
imp 30601 89
all 30602
spec 274 739 3976
spec 30603 690 30604
spec 30592 2352 30605
= 7 23283
imp 30607 89
all 30608
imp 30609 89
+ 23288 5
= 1098 30611
imp 30612 89
all 30613
imp 30614 89
imp 30615 89
imp 30610 30616
imp 30617 89
* 849 1585
s 30619
* 30620 690
s 30621
= 562 30622
imp 30623 89
all 30624
imp 30625 89
* 1 30622
+ 30627 127
= 739 30628
imp 30629 89
all 30630
imp 30631 89
imp 30632 89
imp 30626 30633
imp 30634 89
= 7 30622
imp 30636 89
all 30637
imp 30638 89
+ 30627 5
= 739 30640
imp 30641 89
all 30642
imp 30643 89
imp 30644 89
imp 30639 30645
imp 30646 89
* 849 2166
s 30648
* 30649 739
s 30650
= 169 30651
imp 30652 89
all 30653
imp 30654 89
* 1 30651
+ 30656 17
= 798 30657
imp 30658 89
all 30659
imp 30660 89
imp 30661 89
imp 30655 30662
imp 30663 89
= 7 30651
imp 30665 89
all 30666
imp 30667 89
+ 30656 5
= 798 30669
imp 30670 89
all 30671
imp 30672 89
imp 30673 89
imp 30668 30674
imp 30675 89
imp 30676 104
imp 30664 30677
* 849 28047
s 30679
* 30680 798
s 30681
= 169 30682
imp 30683 89
all 30684
imp 30685 89
* 1 30682
+ 30687 17
= 861 30688
imp 30689 89
all 30690
imp 30691 89
imp 30692 89
imp 30686 30693
imp 30694 89
= 7 30682
imp 30696 89
all 30697
imp 30698 89
+ 30687 5
= 861 30700
imp 30701 89
all 30702
imp 30703 89
imp 30704 89
imp 30699 30705
imp 30706 89
imp 30707 104
imp 30695 30708
all 30709
spec 30418 1181 30439
spec 30710 1 30711
spec 30678 112 30712
* 6 739
s 30714
= 169 30715
imp 30716 89
all 30717
imp 30718 89
* 1 30715
+ 30720 17
= 798 30721
imp 30722 89
all 30723
imp 30724 89
imp 30725 89
imp 30719 30726
imp 30727 89
+ 1020 879
+ 850 8508
= 30730 1
+ 512 512
+ 512 30732
+ 127 30733
+ 127 30734
+ 127 30735
= 1 30619
= 30619 1
* 20943 29771
+ 364 519
* 20943 30740
= 30741 1
+ 127 30732
+ 127 30743
+ 29771 30744
+ 519 519
+ 364 30746
+ 364 30747
+ 30740 30748
= 30749 1
+ 512 30744
+ 127 30751
+ 519 30748
+ 364 30753
= 30754 11832
= 30753 1
+ 512 30743
+ 127 30757
+ 519 30747
+ 364 30759
= 30760 11832
+ 519 11832
+ 364 22369
= 30762 30763
+ 690 8
+ 5 11793
= 30765 30766
all 30767
spec 34 512 3976
spec 30768 127 30769
spec 30764 30732 30770
refl 30758
law 30772
subst 30761 30757 30734 30771 30773
spec 30764 30743 30770
subst 30756 30758 30735 30774 30775
refl 30752
law 30777
subst 30755 30751 30735 30776 30778
+ 30740 1
= 30780 30763
+ 29791 1
= 30782 11900
all 30783
spec 23 127 3976
spec 30784 512 30785
spec 30781 30744 30786
subst 30750 30752 30736 30779 30787
* 51 29771
* 20654 29771
+ 30789 30790
* 51 30740
* 20654 30740
+ 30792 30793
= 30794 1
+ 29771 30790
+ 30740 30793
= 30797 30780
= 30793 1
+ 29771 29771
+ 30740 30740
= 30801 1
+ 512 29771
+ 127 30803
+ 519 30740
+ 364 30805
= 30806 11832
spec 30764 512 30770
refl 30804
law 30809
subst 30807 30803 30743 30808 30810
spec 30781 29771 30786
subst 30802 30804 30744 30811 30812
+ 30789 30789
+ 30792 30792
= 30815 1
+ 29771 30789
+ 30740 30792
= 30818 30780
= 30792 1
* 51 127
* 51 512
+ 30821 30822
* 51 364
* 51 519
+ 30824 30825
= 30826 1
+ 127 30822
+ 364 30825
= 30829 11832
spec 56 512 3976
refl 30828
law 30832
subst 30830 30822 512 30831 30833
+ 1 30825
= 30826 30835
spec 56 127 3976
refl 30823
law 30838
subst 30836 30821 127 30837 30839
subst 30827 30828 29771 30834 30840
* 51 11832
+ 30824 55
= 30842 30843
spec 21259 127 21260
spec 30844 512 30845
subst 30820 30823 29771 30841 30846
refl 30817
law 30848
subst 30819 30789 29771 30847 30849
+ 1 30792
= 30815 30851
refl 30814
law 30853
subst 30852 30789 29771 30847 30854
subst 30816 30817 30800 30850 30855
spec 21275 29771 21281
subst 30799 30814 30800 30856 30857
subst 30799 30800 30744 30813 30858
refl 30796
law 30860
subst 30798 30790 30744 30859 30861
+ 1 30793
= 30794 30863
refl 30791
law 30865
subst 30864 30789 29771 30847 30866
subst 30795 30796 30745 30862 30867
* 20943 1
+ 55 21273
= 30869 30870
spec 21279 20654 21280
spec 30871 29771 30872
subst 30742 30791 30745 30868 30873
subst 30742 30745 30736 30788 30874
* 20943 1180
* 20943 1585
= 30877 30869
refl 30876
law 30879
subst 30878 1180 29771 29773 30880
* 1 1585
= 30619 30882
refl 1181
law 30884
subst 30883 849 20943 20978 30885
subst 30738 30876 30739 30881 30886
subst 30738 30739 30736 30875 30887
subst 30737 1181 30736 30888 30885
+ 127 127
+ 127 30890
+ 30733 30891
+ 519 30746
+ 364 364
+ 364 30894
+ 30893 30895
= 30896 1
+ 127 30744
+ 512 30898
+ 364 30748
+ 519 30900
= 30901 1
spec 30764 30744 30770
subst 30902 30752 30736 30779 30903
+ 30732 30891
+ 512 30905
+ 30746 30895
+ 519 30907
= 30908 22369
= 30907 1
+ 127 29771
+ 127 30911
+ 512 30912
+ 364 30740
+ 364 30914
+ 519 30915
= 30916 1
+ 512 30911
+ 127 30918
+ 519 30914
+ 364 30920
= 30921 11832
= 30920 1
spec 30764 29771 30770
subst 30923 30804 30744 30811 30924
refl 30919
law 30926
subst 30922 30918 30744 30925 30927
spec 30764 30911 30770
subst 30917 30919 30898 30928 30929
+ 512 30891
+ 512 30931
+ 519 30895
+ 519 30933
= 30934 22369
= 30933 1
+ 512 30890
+ 127 30937
+ 519 30894
+ 364 30939
= 30940 11832
= 30939 1
+ 127 1180
+ 364 1585
= 30944 11832
refl 30943
law 30946
subst 30945 1180 29771 29773 30947
spec 30764 127 30770
subst 30942 30943 30911 30948 30949
refl 30938
law 30951
subst 30941 30937 30911 30950 30952
spec 30764 30890 30770
subst 30936 30938 30912 30953 30954
refl 30932
law 30956
subst 30935 30931 30912 30955 30957
+ 30746 1
+ 519 22369
= 30959 30960
+ 690 5
+ 30962 1
= 30963 30765
all 30964
spec 23 512 3976
spec 30965 512 30966
spec 30961 30891 30967
subst 30910 30932 30913 30958 30968
subst 30910 30913 30898 30930 30969
refl 30906
law 30971
subst 30909 30905 30898 30970 30972
+ 30893 1
+ 519 30959
= 30974 30975
spec 30965 30732 30966
spec 30976 30891 30977
subst 30897 30906 30899 30973 30978
subst 30897 30899 30736 30904 30979
+ 30733 879
+ 30893 8508
= 30982 30974
= 8508 1
* 20943 127
* 20943 364
= 30986 1
* 20654 127
+ 30821 30988
* 20654 364
+ 30824 30990
= 30991 1
+ 127 30988
+ 364 30990
= 30994 11832
= 30990 1
+ 30821 30821
+ 30824 30824
= 30998 1
+ 127 30821
+ 364 30824
= 31001 11832
refl 31000
law 31003
subst 31002 30821 127 30837 31004
+ 1 30824
= 30998 31006
refl 30997
law 31008
subst 31007 30821 127 30837 31009
subst 30999 31000 30890 31005 31010
spec 21275 127 21281
subst 30996 30997 30890 31011 31012
refl 30993
law 31014
subst 30995 30988 30890 31013 31015
+ 1 30990
= 30991 31017
refl 30989
law 31019
subst 31018 30821 127 30837 31020
subst 30992 30993 30891 31016 31021
spec 30871 127 30872
subst 30987 30989 30891 31022 31023
* 1 364
= 8508 31025
refl 879
law 31027
subst 31026 849 20943 20978 31028
subst 30984 30985 30891 31024 31029
refl 30981
law 31031
subst 30983 879 30891 31030 31032
+ 1 8508
= 30730 31034
= 850 1
* 20943 512
* 20943 519
= 31038 1
* 20654 512
+ 30822 31040
* 20654 519
+ 30825 31042
= 31043 1
+ 512 31040
+ 519 31042
= 31046 22369
= 31042 1
+ 30822 30822
+ 30825 30825
= 31050 1
+ 512 30822
+ 519 30825
= 31053 22369
refl 31052
law 31055
subst 31054 30822 512 30831 31056
= 31050 30835
refl 31049
law 31059
subst 31058 30822 512 30831 31060
subst 31051 31052 30732 31057 31061
spec 21275 512 21281
subst 31048 31049 30732 31062 31063
refl 31045
law 31065
subst 31047 31040 30732 31064 31066
+ 1 31042
= 31043 31068
refl 31041
law 31070
subst 31069 30822 512 30831 31071
subst 31044 31045 30733 31067 31072
spec 30871 512 30872
subst 31039 31041 30733 31073 31074
* 1 519
= 850 31076
refl 1020
law 31078
subst 31077 849 20943 20978 31079
subst 31036 31037 30733 31075 31080
refl 30729
law 31082
subst 31035 1020 30733 31081 31083
subst 30731 30981 30892 31033 31084
subst 30731 30892 30736 30980 31085
subst 30731 30736 1181 30889 31086
+ 8509 1
= 31088 1020
imp 31089 89
all 31090
imp 31091 89
+ 1021 1
= 31093 850
imp 31094 89
all 31095
imp 31096 89
+ 1011 1020
s 31098
* 31099 739
s 31100
= 7 31101
imp 31102 89
all 31103
imp 31104 89
* 1 31101
+ 31106 5
= 798 31107
imp 31108 89
all 31109
imp 31110 89
imp 31111 89
imp 31105 31112
imp 31113 89
imp 30618 31114
imp 31097 31115
spec 24922 879 3976
spec 31116 1 31117
+ 6315 1
= 31119 1020
imp 31120 89
all 31121
imp 31122 89
= 31088 6315
imp 31124 89
all 31125
imp 31126 89
= 31093 6389
imp 31128 89
all 31129
imp 31130 89
+ 6389 1
= 31132 5
imp 31133 89
all 31134
imp 31135 89
= 31093 5
imp 31137 89
all 31138
imp 31139 89
imp 31136 31140
imp 31131 31141
+ 1266 1
= 31143 17
imp 31144 89
all 31145
imp 31146 89
= 31143 5
imp 31148 89
all 31149
imp 31150 89
imp 108 31151
imp 31147 31152
all 31153
spec 125 880 3976
spec 31154 6397 31155
spec 31142 8508 31156
+ 880 848
= 31158 6397
spec 31125 848 3976
+ 8509 848
= 31161 1
+ 51 30891
+ 51 31163
+ 51 31164
= 1 6315
= 6315 1
* 20943 11776
* 20943 11779
= 31169 1
+ 51 30890
+ 51 31171
+ 11776 31172
+ 51 30894
+ 51 31174
+ 11779 31175
= 31176 1
+ 127 31172
+ 51 31178
+ 364 31175
+ 51 31180
= 31181 216
= 31180 1
+ 127 31171
+ 51 31184
+ 364 31174
+ 51 31186
= 31187 216
spec 11899 30890 11906
refl 31185
law 31190
subst 31188 31184 31163 31189 31191
spec 11899 31171 11906
subst 31183 31185 31164 31192 31193
refl 31179
law 31195
subst 31182 31178 31164 31194 31196
spec 11912 31172 11913
subst 31177 31179 31165 31197 31198
* 51 11776
* 20654 11776
+ 31200 31201
* 51 11779
* 20654 11779
+ 31203 31204
= 31205 1
+ 11776 31201
+ 11779 31204
= 31208 11911
= 31204 1
+ 11776 11776
+ 11779 11779
= 31212 1
+ 127 11776
+ 51 31214
+ 364 11779
+ 51 31216
= 31217 216
spec 11899 127 11906
refl 31215
law 31220
subst 31218 31214 31171 31219 31221
spec 11912 11776 11913
subst 31213 31215 31172 31222 31223
+ 31200 31200
+ 31203 31203
= 31226 1
+ 11776 31200
+ 11779 31203
= 31229 11911
= 31203 1
+ 21232 30821
+ 21232 30824
= 31233 1
+ 51 30821
+ 51 30824
= 31236 216
refl 31235
law 31238
subst 31237 30821 127 30837 31239
= 31233 31006
refl 31232
law 31242
subst 31241 21232 51 21247 31243
subst 31234 31235 11776 31240 31244
spec 21254 127 21261
subst 31231 31232 11776 31245 31246
refl 31228
law 31248
subst 31230 31200 11776 31247 31249
+ 1 31203
= 31226 31251
refl 31225
law 31253
subst 31252 31200 11776 31247 31254
subst 31227 31228 31211 31250 31255
spec 21275 11776 21281
subst 31210 31225 31211 31256 31257
subst 31210 31211 31172 31224 31258
refl 31207
law 31260
subst 31209 31201 31172 31259 31261
+ 1 31204
= 31205 31263
refl 31202
law 31265
subst 31264 31200 11776 31247 31266
subst 31206 31207 31173 31262 31267
spec 30871 11776 30872
subst 31170 31202 31173 31268 31269
subst 31170 31173 31165 31199 31270
* 20943 561
* 20943 563
= 31273 30869
refl 31272
law 31275
subst 31274 561 11776 11856 31276
* 1 563
= 6315 31278
refl 6397
law 31280
subst 31279 849 20943 20978 31281
subst 31167 31272 31168 31277 31282
subst 31167 31168 31165 31271 31283
subst 31166 6397 31165 31284 31281
+ 31163 20654
+ 51 30895
+ 31287 20654
= 31288 1
+ 30891 20654
+ 51 31290
+ 30895 20654
+ 51 31292
= 31293 216
= 31292 1
+ 30890 20654
+ 127 31296
+ 30894 20654
+ 364 31298
= 31299 11832
= 31298 1
+ 51 11776
+ 127 31302
+ 51 11779
+ 364 31304
= 31305 1
spec 11899 11776 11906
subst 31306 31215 31172 31222 31307
+ 127 20654
+ 127 31309
+ 364 20654
+ 364 31311
= 31312 11832
= 31311 1
+ 51 11831
+ 51 11837
= 31316 216
refl 31315
law 31318
subst 31317 11831 11776 11836 31319
spec 11899 51 11906
subst 31314 31315 31302 31320 31321
refl 31310
law 31323
subst 31313 31309 31302 31322 31324
+ 30894 1
+ 364 11832
= 31326 31327
spec 30784 127 30785
spec 31328 20654 31329
subst 31301 31310 31303 31325 31330
subst 31301 31303 31172 31308 31331
refl 31297
law 31333
subst 31300 31296 31172 31332 31334
+ 30895 1
+ 364 31326
= 31336 31337
spec 30784 30890 30785
spec 31338 20654 31339
subst 31295 31297 31178 31335 31340
subst 31295 31178 31164 31194 31341
refl 31291
law 31343
subst 31294 31290 31164 31342 31344
+ 31287 1
+ 51 31336
= 31346 31347
spec 11822 30891 11823
spec 31348 20654 31349
subst 31289 31291 31165 31345 31350
+ 31163 848
+ 31287 848
= 31353 31346
refl 31352
law 31355
subst 31354 848 20654 20674 31356
= 31161 20798
= 8509 1
+ 30891 51
+ 30895 51
= 31361 1
+ 30890 51
+ 127 31363
+ 30894 51
+ 364 31365
= 31366 11832
= 31365 1
+ 127 11831
+ 364 11837
= 31370 11832
refl 31369
law 31372
subst 31371 11831 11776 11836 31373
spec 31328 51 31329
subst 31368 31369 31214 31374 31375
subst 31368 31214 31171 31219 31376
refl 31364
law 31378
subst 31367 31363 31171 31377 31379
spec 31338 51 31339
subst 31362 31364 31184 31380 31381
subst 31362 31184 31163 31189 31382
s 30891
= 1 31361
+ 30891 0
s 31386
+ 30895 0
s 31388
= 31389 193
add0 30891
law 31391
refl 31387
law 31393
subst 31390 31386 30891 31392 31394
addS 30891 0
law 31396
subst 31362 31387 31384 31395 31397
refl 31360
law 31399
subst 31385 31360 31384 31398 31400
= 8509 193
refl 880
law 31403
subst 31402 879 30891 31030 31404
subst 31359 31384 31360 31401 31405
subst 31359 31360 31163 31383 31406
refl 31158
law 31408
subst 31358 880 31163 31407 31409
subst 31162 31352 31286 31357 31410
subst 31162 31286 31165 31351 31411
subst 31162 31165 6397 31285 31412
mp 31159 31160 31413
intro 31414
mp 31127 31157 31415
= 3904 849
imp 31417 89
all 31418
imp 31419 89
= 31132 1396
imp 31421 89
all 31422
imp 31423 89
imp 19785 31424
imp 31420 31425
+ 14994 1
= 31427 1396
imp 31428 89
all 31429
imp 31430 89
imp 108 31431
imp 31420 31432
all 31433
= 3904 112
imp 31435 89
all 31436
imp 31437 89
= 31427 148
imp 31439 89
all 31440
imp 31441 89
imp 108 31442
imp 31438 31443
all 31444
all 31445
spec 157 849 3976
spec 31446 849 31447
spec 31434 561 31448
spec 31426 364 31449
spec 92 849 3976
mp 31420 31450 31451
mp 18984 31452 3976
mp 31123 31416 31453
mp 31092 31118 31454
mp 30587 31455 3976
subst 30728 30729 1181 31087 31456
mp 30647 30713 31457
mp 30635 31458 3976
subst 30618 1 112 31459 3976
mp 23242 3976 31460
intro 31461
gen 31462
mp 30589 30606 31463
intro 31464
dne 31465
mp 1143 3976 31466
= 7 23244
imp 31468 89
all 31469
imp 31470 89
+ 23249 5
= 861 31472
imp 31473 89
all 31474
imp 31475 89
imp 31476 89
imp 31471 31477
imp 31478 89
imp 31479 89
all 31480
spec 30592 8320 30605
= 7 23298
imp 31483 89
all 31484
imp 31485 89
+ 23303 5
= 1098 31487
imp 31488 89
all 31489
imp 31490 89
imp 31491 89
imp 31486 31492
imp 31493 89
+ 30619 51
s 31495
* 31496 690
s 31497
= 665 31498
imp 31499 89
all 31500
imp 31501 89
* 1 31498
+ 31503 112
= 739 31504
imp 31505 89
all 31506
imp 31507 89
imp 31508 89
imp 31502 31509
imp 31510 89
= 7 31498
imp 31512 89
all 31513
imp 31514 89
+ 31503 5
= 739 31516
imp 31517 89
all 31518
imp 31519 89
imp 31520 89
imp 31515 31521
imp 31522 89
+ 30648 51
s 31524
* 31525 739
s 31526
= 169 31527
imp 31528 89
all 31529
imp 31530 89
* 1 31527
+ 31532 17
= 798 31533
imp 31534 89
all 31535
imp 31536 89
imp 31537 89
imp 31531 31538
imp 31539 89
= 7 31527
imp 31541 89
all 31542
imp 31543 89
+ 31532 5
= 798 31545
imp 31546 89
all 31547
imp 31548 89
imp 31549 89
imp 31544 31550
imp 31551 89
imp 31552 104
imp 31540 31553
+ 30679 51
s 31555
* 31556 798
s 31557
= 169 31558
imp 31559 89
all 31560
imp 31561 89
* 1 31558
+ 31563 17
= 861 31564
imp 31565 89
all 31566
imp 31567 89
imp 31568 89
imp 31562 31569
imp 31570 89
= 7 31558
imp 31572 89
all 31573
imp 31574 89
+ 31563 5
= 861 31576
imp 31577 89
all 31578
imp 31579 89
imp 31580 89
imp 31575 31581
imp 31582 89
imp 31583 104
imp 31571 31584
all 31585
spec 30418 1198 30439
spec 31586 1 31587
spec 31554 17 31588
+ 1020 896
+ 850 8525
= 31591 1
+ 51 30736
= 1 31495
= 31495 1
+ 30736 51
+ 364 30893
+ 364 31597
+ 364 31598
+ 31599 51
= 31600 1
+ 51 30735
+ 127 31602
spec 11899 30735 11906
+ 30735 51
+ 127 31605
+ 31598 51
+ 364 31607
= 31608 11832
= 31607 1
+ 51 30734
+ 127 31611
spec 11899 30734 11906
+ 30734 51
+ 127 31614
+ 31597 51
+ 364 31616
= 31617 11832
= 31616 1
+ 51 30733
+ 127 31620
spec 11899 30733 11906
+ 30733 51
+ 127 31623
+ 30893 51
+ 364 31625
= 31626 11832
= 31625 1
+ 51 30732
+ 512 31629
+ 519 216
+ 51 22369
= 31631 31632
spec 30768 51 30769
spec 31633 30732 31634
+ 30732 51
+ 512 31636
+ 30746 51
+ 519 31638
= 31639 22369
= 31638 1
+ 51 512
+ 512 31642
spec 31633 512 31634
+ 512 51
+ 512 31645
+ 519 11863
= 31647 22369
spec 26474 51 26475
refl 31646
law 31650
subst 31648 31645 31642 31649 31651
spec 30961 51 30967
subst 31641 31646 31643 31652 31653
subst 31641 31643 31629 31644 31654
refl 31637
law 31656
subst 31640 31636 31629 31655 31657
spec 30976 51 30977
subst 31628 31637 31630 31658 31659
subst 31628 31630 31620 31635 31660
refl 31624
law 31662
subst 31627 31623 31620 31661 31663
+ 31597 1
+ 364 30974
= 31665 31666
spec 30784 30733 30785
spec 31667 51 31668
subst 31619 31624 31621 31664 31669
subst 31619 31621 31611 31622 31670
refl 31615
law 31672
subst 31618 31614 31611 31671 31673
+ 31598 1
+ 364 31665
= 31675 31676
spec 30784 30734 30785
spec 31677 51 31678
subst 31610 31615 31612 31674 31679
subst 31610 31612 31602 31613 31680
refl 31606
law 31682
subst 31609 31605 31602 31681 31683
+ 31599 1
+ 364 31675
= 31685 31686
spec 30784 30735 30785
spec 31687 51 31688
subst 31601 31606 31603 31684 31689
subst 31601 31603 31593 31604 31690
+ 1 51
= 31495 31692
refl 1198
law 31694
subst 31693 1181 30736 30888 31695
subst 31595 31596 31593 31691 31696
subst 31594 1198 31593 31697 31695
+ 30733 31163
+ 30893 31287
= 31700 1
+ 51 30898
+ 512 31702
+ 51 30900
+ 519 31704
= 31705 1
+ 51 30899
+ 51 30901
= 31708 216
refl 31707
law 31710
subst 31709 30899 30736 30904 31711
spec 31633 30898 31634
subst 31706 31707 31593 31712 31713
+ 30732 31163
+ 512 31715
+ 30746 31287
+ 519 31717
= 31718 22369
= 31717 1
+ 51 30912
+ 512 31721
+ 51 30915
+ 519 31723
= 31724 1
+ 51 30913
+ 51 30916
= 31727 216
refl 31726
law 31729
subst 31728 30913 30898 30930 31730
spec 31633 30912 31634
subst 31725 31726 31702 31731 31732
+ 512 31163
+ 512 31734
+ 519 31287
+ 519 31736
= 31737 22369
= 31736 1
+ 51 30931
+ 51 30933
= 31741 216
refl 31740
law 31743
subst 31742 30931 30912 30955 31744
spec 31633 30891 31634
subst 31739 31740 31721 31745 31746
refl 31735
law 31748
subst 31738 31734 31721 31747 31749
spec 30961 31163 30967
subst 31720 31735 31722 31750 31751
subst 31720 31722 31702 31733 31752
refl 31716
law 31754
subst 31719 31715 31702 31753 31755
spec 30976 31163 30977
subst 31701 31716 31703 31756 31757
subst 31701 31703 31593 31714 31758
+ 30733 896
+ 30893 8525
= 31761 30974
= 8525 1
= 8525 31692
refl 896
law 31765
subst 31764 879 30891 31030 31766
subst 31763 31360 31163 31383 31767
refl 31760
law 31769
subst 31762 896 31163 31768 31770
+ 1 8525
= 31591 31772
refl 31590
law 31774
subst 31773 1020 30733 31081 31775
subst 31592 31760 31699 31771 31776
subst 31592 31699 31593 31759 31777
subst 31592 31593 1198 31698 31778
+ 8526 1
= 31780 1020
imp 31781 89
all 31782
imp 31783 89
+ 1038 1
= 31785 850
imp 31786 89
all 31787
imp 31788 89
+ 1011 1037
s 31790
* 31791 739
s 31792
= 7 31793
imp 31794 89
all 31795
imp 31796 89
* 1 31793
+ 31798 5
= 798 31799
imp 31800 89
all 31801
imp 31802 89
imp 31803 89
imp 31797 31804
imp 31805 89
imp 31494 31806
imp 31789 31807
spec 24922 896 3976
spec 31808 1 31809
= 31780 6315
imp 31811 89
all 31812
imp 31813 89
= 31785 6389
imp 31815 89
all 31816
imp 31817 89
= 31785 5
imp 31819 89
all 31820
imp 31821 89
imp 31136 31822
imp 31818 31823
+ 1283 1
= 31825 17
imp 31826 89
all 31827
imp 31828 89
= 31825 5
imp 31830 89
all 31831
imp 31832 89
imp 108 31833
imp 31829 31834
all 31835
spec 125 897 3976
spec 31836 6397 31837
spec 31824 8508 31838
+ 897 51
= 31840 6397
spec 31812 51 3976
+ 8526 51
= 31843 1
+ 31164 51
+ 51 31287
+ 31846 51
= 31847 1
+ 31163 51
+ 51 31849
+ 31287 51
+ 51 31851
= 31852 216
= 31851 1
+ 51 31360
+ 51 31361
= 31856 216
refl 31855
law 31858
subst 31857 31360 31163 31383 31859
spec 31348 51 31349
subst 31854 31855 31164 31860 31861
refl 31850
law 31863
subst 31853 31849 31164 31862 31864
+ 31846 1
+ 51 31346
= 31866 31867
spec 11822 31163 11823
spec 31868 51 31869
subst 31848 31850 31165 31865 31870
= 31843 31692
= 8526 1
s 31163
= 1 31851
+ 31163 0
s 31876
+ 31287 0
s 31878
= 31879 193
add0 31163
law 31881
refl 31877
law 31883
subst 31880 31876 31163 31882 31884
addS 31163 0
law 31886
subst 31854 31877 31874 31885 31887
refl 31849
law 31889
subst 31875 31849 31874 31888 31890
= 8526 193
refl 897
law 31893
subst 31892 896 31163 31768 31894
subst 31873 31874 31849 31891 31895
subst 31873 31849 31164 31862 31896
refl 31840
law 31898
subst 31872 897 31164 31897 31899
subst 31844 31845 31165 31871 31900
subst 31844 31165 6397 31285 31901
mp 31841 31842 31902
intro 31903
mp 31814 31839 31904
mp 31123 31905 31453
mp 31784 31810 31906
mp 31479 31907 3976
subst 30728 31590 1198 31779 31908
mp 31523 31589 31909
mp 31511 31910 3976
subst 31494 1 17 31911 3976
mp 23257 3976 31912
intro 31913
gen 31914
mp 31481 31482 31915
intro 31916
dne 31917
mp 1158 3976 31918
all 23273
spec 30592 8337 30605
= 169 23259
imp 31922 89
all 31923
imp 31924 89
+ 23264 17
= 861 31926
imp 31927 89
all 31928
imp 31929 89
imp 31930 89
imp 31925 31931
imp 31932 89
+ 30619 848
s 31934
* 31935 690
s 31936
= 169 31937
imp 31938 89
all 31939
imp 31940 89
* 1 31937
+ 31942 17
= 739 31943
imp 31944 89
all 31945
imp 31946 89
imp 31947 89
imp 31941 31948
imp 31949 89
= 7 31937
imp 31951 89
all 31952
imp 31953 89
+ 31942 5
= 739 31955
imp 31956 89
all 31957
imp 31958 89
imp 31959 89
imp 31954 31960
imp 31961 89
+ 30648 848
s 31963
* 31964 739
s 31965
= 169 31966
imp 31967 89
all 31968
imp 31969 89
* 1 31966
+ 31971 17
= 798 31972
imp 31973 89
all 31974
imp 31975 89
imp 31976 89
imp 31970 31977
imp 31978 89
= 7 31966
imp 31980 89
all 31981
imp 31982 89
+ 31971 5
= 798 31984
imp 31985 89
all 31986
imp 31987 89
imp 31988 89
imp 31983 31989
imp 31990 89
imp 31991 104
imp 31979 31992
+ 30679 848
s 31994
* 31995 798
s 31996
= 169 31997
imp 31998 89
all 31999
imp 32000 89
* 1 31997
+ 32002 17
= 861 32003
imp 32004 89
all 32005
imp 32006 89
imp 32007 89
imp 32001 32008
imp 32009 89
= 7 31997
imp 32011 89
all 32012
imp 32013 89
+ 32002 5
= 861 32015
imp 32016 89
all 32017
imp 32018 89
imp 32019 89
imp 32014 32020
imp 32021 89
imp 32022 104
imp 32010 32023
all 32024
spec 30418 1215 30439
spec 32025 1 32026
spec 31993 5 32027
+ 1020 913
+ 850 8542
= 32030 1
+ 51 31593
= 1 31934
= 31934 1
+ 30736 20654
+ 31599 20654
= 32036 1
+ 51 31602
+ 127 32038
+ 51 31598
+ 51 32040
+ 364 32041
= 32042 1
+ 51 31603
+ 364 32040
+ 51 32045
= 32046 216
refl 32044
law 32048
subst 32047 31603 31593 31604 32049
spec 11899 31602 11906
subst 32043 32044 32032 32050 32051
+ 30735 20654
+ 127 32053
+ 31598 20654
+ 364 32055
= 32056 11832
= 32055 1
+ 51 31611
+ 127 32059
+ 51 31597
+ 51 32061
+ 364 32062
= 32063 1
+ 51 31612
+ 364 32061
+ 51 32066
= 32067 216
refl 32065
law 32069
subst 32068 31612 31602 31613 32070
spec 11899 31611 11906
subst 32064 32065 32038 32071 32072
+ 30734 20654
+ 127 32074
+ 31597 20654
+ 364 32076
= 32077 11832
= 32076 1
+ 51 31620
+ 127 32080
+ 51 30893
+ 51 32082
+ 364 32083
= 32084 1
+ 51 31621
+ 364 32082
+ 51 32087
= 32088 216
refl 32086
law 32090
subst 32089 31621 31611 31622 32091
spec 11899 31620 11906
subst 32085 32086 32059 32092 32093
+ 30733 20654
+ 127 32095
+ 30893 20654
+ 364 32097
= 32098 11832
= 32097 1
+ 51 31629
+ 512 32101
+ 51 30746
+ 51 32103
+ 519 32104
= 32105 1
+ 51 31630
+ 519 32103
+ 51 32108
= 32109 216
refl 32107
law 32111
subst 32110 31630 31620 31635 32112
spec 31633 31629 31634
subst 32106 32107 32080 32113 32114
+ 30732 20654
+ 512 32116
+ 30746 20654
+ 519 32118
= 32119 22369
= 32118 1
+ 51 31642
+ 512 32122
+ 51 11775
+ 519 32124
= 32125 1
+ 51 31643
+ 519 11775
+ 51 32128
= 32129 216
refl 32127
law 32131
subst 32130 31643 31629 31644 32132
spec 31633 31642 31634
subst 32126 32127 32101 32133 32134
+ 512 20654
+ 512 32136
+ 519 20654
+ 519 32138
= 32139 22369
= 32138 1
+ 51 31645
+ 51 11863
= 32143 216
refl 32142
law 32145
subst 32144 31645 31642 31649 32146
spec 31633 51 31634
subst 32141 32142 32122 32147 32148
refl 32137
law 32150
subst 32140 32136 32122 32149 32151
spec 30961 20654 30967
subst 32121 32137 32123 32152 32153
subst 32121 32123 32101 32135 32154
refl 32117
law 32156
subst 32120 32116 32101 32155 32157
spec 30976 20654 30977
subst 32100 32117 32102 32158 32159
subst 32100 32102 32080 32115 32160
refl 32096
law 32162
subst 32099 32095 32080 32161 32163
spec 31667 20654 31668
subst 32079 32096 32081 32164 32165
subst 32079 32081 32059 32094 32166
refl 32075
law 32168
subst 32078 32074 32059 32167 32169
spec 31677 20654 31678
subst 32058 32075 32060 32170 32171
subst 32058 32060 32038 32073 32172
refl 32054
law 32174
subst 32057 32053 32038 32173 32175
spec 31687 20654 31688
subst 32037 32054 32039 32176 32177
subst 32037 32039 32032 32052 32178
+ 30736 848
+ 31599 848
= 32181 31685
refl 32180
law 32183
subst 32182 848 20654 20674 32184
= 31934 20798
refl 1215
law 32187
subst 32186 1181 30736 30888 32188
subst 32034 32180 32035 32185 32189
subst 32034 32035 32032 32179 32190
subst 32033 1215 32032 32191 32188
+ 30733 31164
+ 30893 31846
= 32194 1
+ 51 31702
+ 512 32196
+ 51 31704
+ 519 32198
= 32199 1
+ 51 31703
+ 51 31705
= 32202 216
refl 32201
law 32204
subst 32203 31703 31593 31714 32205
spec 31633 31702 31634
subst 32200 32201 32032 32206 32207
+ 30732 31164
+ 512 32209
+ 30746 31846
+ 519 32211
= 32212 22369
= 32211 1
+ 51 31721
+ 512 32215
+ 51 31723
+ 519 32217
= 32218 1
+ 51 31722
+ 51 31724
= 32221 216
refl 32220
law 32223
subst 32222 31722 31702 31733 32224
spec 31633 31721 31634
subst 32219 32220 32196 32225 32226
+ 512 31164
+ 512 32228
+ 519 31846
+ 519 32230
= 32231 22369
= 32230 1
+ 51 31734
+ 51 31736
= 32235 216
refl 32234
law 32237
subst 32236 31734 31721 31747 32238
spec 31633 31163 31634
subst 32233 32234 32215 32239 32240
refl 32229
law 32242
subst 32232 32228 32215 32241 32243
spec 30961 31164 30967
subst 32214 32229 32216 32244 32245
subst 32214 32216 32196 32227 32246
refl 32210
law 32248
subst 32213 32209 32196 32247 32249
spec 30976 31164 30977
subst 32195 32210 32197 32250 32251
subst 32195 32197 32032 32208 32252
+ 30733 913
+ 30893 8542
= 32255 30974
= 8542 1
+ 30891 848
+ 30895 848
= 32259 31336
refl 32258
law 32261
subst 32260 848 20654 20674 32262
= 8542 20798
refl 913
law 32265
subst 32264 879 30891 31030 32266
subst 32257 32258 31290 32263 32267
subst 32257 31290 31164 31342 32268
refl 32254
law 32270
subst 32256 913 31164 32269 32271
+ 1 8542
= 32030 32273
refl 32029
law 32275
subst 32274 1020 30733 31081 32276
subst 32031 32254 32193 32272 32277
subst 32031 32193 32032 32253 32278
subst 32031 32032 1215 32192 32279
+ 8543 1
= 32281 1020
imp 32282 89
all 32283
imp 32284 89
+ 1055 1
= 32286 850
imp 32287 89
all 32288
imp 32289 89
+ 1011 1054
s 32291
* 32292 739
s 32293
= 7 32294
imp 32295 89
all 32296
imp 32297 89
* 1 32294
+ 32299 5
= 798 32300
imp 32301 89
all 32302
imp 32303 89
imp 32304 89
imp 32298 32305
imp 32306 89
imp 23326 32307
imp 32290 32308
spec 24922 913 3976
spec 32309 1 32310
= 32281 6315
imp 32312 89
all 32313
imp 32314 89
= 32286 6389
imp 32316 89
all 32317
imp 32318 89
= 32286 5
imp 32320 89
all 32321
imp 32322 89
imp 31136 32323
imp 32319 32324
+ 1300 1
= 32326 17
imp 32327 89
all 32328
imp 32329 89
= 32326 5
imp 32331 89
all 32332
imp 32333 89
imp 108 32334
imp 32330 32335
all 32336
spec 125 914 3976
spec 32337 6397 32338
spec 32325 8508 32339
+ 914 0
= 32341 6397
spec 32313 0 3976
+ 8543 0
= 32344 1
+ 31165 0
add0 31165
law 32347
= 32344 18186
= 8543 1
s 31164
= 1 31847
+ 31164 0
s 32353
+ 31846 0
s 32355
= 32356 193
add0 31164
law 32358
refl 32354
law 32360
subst 32357 32353 31164 32359 32361
addS 31164 0
law 32363
subst 31848 32354 32351 32362 32364
refl 31845
law 32366
subst 32352 31845 32351 32365 32367
= 8543 193
refl 914
law 32370
subst 32369 913 31164 32269 32371
subst 32350 32351 31845 32368 32372
subst 32350 31845 31165 31871 32373
refl 32341
law 32375
subst 32349 914 31165 32374 32376
subst 32345 32346 31165 32348 32377
subst 32345 31165 6397 31285 32378
mp 32342 32343 32379
intro 32380
mp 32315 32340 32381
mp 31123 32382 31453
mp 32285 32311 32383
mp 23272 32384 3976
subst 30728 32029 1215 32280 32385
mp 31962 32028 32386
mp 31950 32387 3976
subst 23326 1 5 32388 3976
mp 31933 3976 32389
intro 32390
gen 32391
mp 31920 31921 32392
intro 32393
dne 32394
mp 1173 31919 32395
intro 32396
mp 1176 31467 32397
intro 32398
intro 32399
mp 1231 3976 3976
intro 32401
intro 32402
mp 1233 3976 32403
intro 32404
dne 32405
mp 1231 32400 32406
intro 32407
mp 1214 3976 3976
intro 32409
intro 32410
mp 1233 3976 32411
intro 32412
dne 32413
mp 1214 32408 32414
intro 32415
mp 1234 3976 3976
intro 32417
intro 32418
mp 1236 3976 32419
intro 32420
dne 32421
mp 1234 32416 32422
intro 32423
mp 1197 3976 3976
intro 32425
intro 32426
mp 1236 3976 32427
intro 32428
dne 32429
mp 1197 32424 32430
intro 32431
mp 1237 32432 3976
intro 32433
intro 32434
intro 32435
gen 32436
gen 32437
gen 32438
gen 32439
gen 32440
gen 32441
gen 32442
gen 32443
gen 32444
gen 32445
mp 1263 30575 32446
intro 32447
* 6 690
s 32449
= 562 32450
imp 32451 89
all 32452
imp 32453 89
* 1 32450
+ 32455 127
= 739 32456
imp 32457 89
all 32458
imp 32459 89
imp 32460 89
imp 32454 32461
imp 32462 89
+ 8508 2352
+ 364 112
* 849 32465
= 30729 1
+ 112 30895
+ 112 32468
+ 112 32469
= 1 1181
= 1181 1
+ 112 364
* 20943 32473
= 30739 1
+ 112 30894
+ 112 32476
+ 32473 32477
= 30745 1
+ 364 32477
+ 112 32480
= 30752 128
= 30751 1
+ 364 32476
+ 112 32484
= 30758 128
+ 512 128
+ 127 11901
= 32487 32488
+ 519 8
+ 5 22369
= 32490 32491
all 32492
spec 34 364 3976
spec 32493 112 32494
spec 32489 30894 32495
refl 32485
law 32497
subst 32486 32484 32468 32496 32498
spec 32489 32476 32495
subst 32483 32485 32469 32499 32500
refl 32481
law 32502
subst 32482 32480 32469 32501 32503
+ 29771 1
= 32505 32488
+ 475 1
= 32507 18549
all 32508
spec 23 112 3976
spec 32509 364 32510
spec 32506 32477 32511
subst 32479 32481 32470 32504 32512
* 51 32473
* 20654 32473
+ 32514 32515
= 30791 1
+ 32473 32515
= 30796 32505
= 30790 1
+ 32473 32473
= 30800 1
+ 364 32473
+ 112 32523
= 30804 128
spec 32489 364 32495
refl 32524
law 32527
subst 32525 32523 32476 32526 32528
spec 32506 32473 32511
subst 32522 32524 32477 32529 32530
+ 32514 32514
= 30814 1
+ 32473 32514
= 30817 32505
= 30789 1
+ 21235 30824
= 30823 1
+ 112 30824
= 30828 128
spec 56 364 3976
refl 32539
law 32542
subst 32540 30824 364 32541 32543
+ 1 30822
= 30823 32545
spec 56 112 3976
refl 32537
law 32548
subst 32546 21235 112 32547 32549
subst 32538 32539 32473 32544 32550
* 51 128
+ 30821 55
= 32552 32553
spec 21259 112 21260
spec 32554 364 32555
subst 32536 32537 32473 32551 32556
refl 32534
law 32558
subst 32535 32514 32473 32557 32559
+ 1 30789
= 30814 32561
refl 32532
law 32563
subst 32562 32514 32473 32557 32564
subst 32533 32534 32521 32560 32565
spec 21275 32473 21281
subst 32520 32532 32521 32566 32567
subst 32520 32521 32477 32531 32568
refl 32518
law 32570
subst 32519 32515 32477 32569 32571
+ 1 30790
= 30791 32573
refl 32516
law 32575
subst 32574 32514 32473 32557 32576
subst 32517 32518 32478 32572 32577
spec 30871 32473 30872
subst 32475 32516 32478 32578 32579
subst 32475 32478 32470 32513 32580
* 20943 32465
= 30876 30869
= 11901 26482
spec 15 364 3976
spec 32584 112 32585
refl 32582
law 32587
subst 32583 32465 32473 32586 32588
* 1 1180
= 1181 32590
refl 32466
law 32592
subst 32591 849 20943 20978 32593
subst 32472 32582 32474 32589 32594
subst 32472 32474 32470 32581 32595
subst 32471 32466 32470 32596 32593
+ 112 21128
+ 30895 32598
= 30892 1
+ 112 32477
+ 364 32601
= 30899 1
spec 32489 32477 32495
subst 32603 32481 32470 32504 32604
+ 30894 32598
+ 364 32606
= 30906 11901
= 30905 1
+ 112 32473
+ 112 32610
+ 364 32611
= 30913 1
+ 364 32610
+ 112 32614
= 30919 128
= 30918 1
spec 32489 32473 32495
subst 32617 32524 32477 32529 32618
refl 32615
law 32620
subst 32616 32614 32477 32619 32621
spec 32489 32610 32495
subst 32613 32615 32601 32622 32623
+ 364 32598
+ 364 32625
= 30932 11901
= 30931 1
+ 364 21128
+ 112 32629
= 30938 128
= 30937 1
+ 112 32465
= 30943 128
refl 32633
law 32635
subst 32634 32465 32473 32586 32636
spec 32489 112 32495
subst 32632 32633 32610 32637 32638
refl 32630
law 32640
subst 32631 32629 32610 32639 32641
spec 32489 21128 32495
subst 32628 32630 32611 32642 32643
refl 32626
law 32645
subst 32627 32625 32611 32644 32646
+ 30732 1
+ 512 11901
= 32648 32649
+ 25882 1
= 32651 32490
all 32652
spec 23 364 3976
spec 32653 364 32654
spec 32650 32598 32655
subst 32609 32626 32612 32647 32656
subst 32609 32612 32601 32624 32657
refl 32607
law 32659
subst 32608 32606 32601 32658 32660
+ 30733 1
+ 512 32648
= 32662 32663
spec 32653 30894 32654
spec 32664 32598 32665
subst 32600 32607 32602 32661 32666
subst 32600 32602 32470 32605 32667
+ 30895 2352
= 30981 32662
= 879 1
* 20943 112
= 30985 1
+ 21235 21371
= 30989 1
+ 112 21371
= 30993 128
= 30988 1
= 30997 1
= 31000 128
refl 21377
law 32681
subst 32680 21235 112 32547 32682
+ 1 30821
= 30997 32684
refl 21374
law 32686
subst 32685 21235 112 32547 32687
subst 32679 21377 21128 32683 32688
spec 21275 112 21281
subst 32678 21374 21128 32689 32690
refl 32676
law 32692
subst 32677 21371 21128 32691 32693
+ 1 30988
= 30989 32695
refl 32674
law 32697
subst 32696 21235 112 32547 32698
subst 32675 32676 32598 32694 32699
spec 30871 112 30872
subst 32673 32674 32598 32700 32701
* 1 127
= 879 32703
refl 2352
law 32705
subst 32704 849 20943 20978 32706
subst 32671 32672 32598 32702 32707
refl 32669
law 32709
subst 32670 2352 32598 32708 32710
+ 1 879
= 30729 32712
= 1020 1
= 31037 1
= 31041 1
= 31045 11901
= 31040 1
= 31049 1
= 31052 11901
refl 31001
law 32721
subst 32720 30824 364 32541 32722
= 31049 32545
refl 30998
law 32725
subst 32724 30824 364 32541 32726
subst 32719 31001 30894 32723 32727
spec 21275 364 21281
subst 32718 30998 30894 32728 32729
refl 30994
law 32731
subst 32717 30990 30894 32730 32732
+ 1 31040
= 31041 32734
refl 30991
law 32736
subst 32735 30824 364 32541 32737
subst 32716 30994 30895 32733 32738
spec 30871 364 30872
subst 32715 30991 30895 32739 32740
* 1 512
= 1020 32742
refl 8508
law 32744
subst 32743 849 20943 20978 32745
subst 32714 30986 30895 32741 32746
refl 32464
law 32748
subst 32713 8508 30895 32747 32749
subst 32467 32669 32599 32711 32750
subst 32467 32599 32470 32668 32751
subst 32467 32470 32466 32597 32752
+ 880 1
= 32754 8508
imp 32755 89
all 32756
imp 32757 89
s 30730
* 32759 690
s 32760
= 7 32761
imp 32762 89
all 32763
imp 32764 89
* 1 32761
+ 32766 5
= 739 32767
imp 32768 89
all 32769
imp 32770 89
imp 32771 89
imp 32765 32772
imp 32773 89
imp 30587 32774
imp 31092 32775
spec 1127 2352 3976
spec 32776 17 32777
+ 6397 1
= 32779 8508
imp 32780 89
all 32781
imp 32782 89
= 32754 6397
imp 32784 89
all 32785
imp 32786 89
= 31119 5
imp 32788 89
all 32789
imp 32790 89
= 31088 5
imp 32792 89
all 32793
imp 32794 89
imp 32791 32795
imp 31127 32796
= 31093 17
imp 32798 89
all 32799
imp 32800 89
imp 108 31140
imp 32801 32802
all 32803
spec 125 8304 3976
spec 32804 6324 32805
spec 32797 879 32806
+ 8304 848
= 32808 6324
spec 32785 848 3976
= 31158 1
+ 51 32598
+ 51 32812
+ 51 32813
= 1 6397
= 6397 1
* 20943 18428
= 31168 1
+ 18428 21130
= 31173 1
+ 112 21130
+ 51 32821
= 31179 216
= 31178 1
+ 112 21129
+ 51 32825
= 31185 216
spec 18548 21128 18554
refl 32826
law 32829
subst 32827 32825 32812 32828 32830
spec 18548 21129 18554
subst 32824 32826 32813 32831 32832
refl 32822
law 32834
subst 32823 32821 32813 32833 32835
spec 18503 21130 18504
subst 32820 32822 32814 32836 32837
+ 21225 21216
= 31202 1
+ 18428 21216
= 31207 18501
= 31201 1
= 31211 1
= 31215 216
spec 18548 112 18554
refl 21158
law 32847
subst 32845 21157 21129 32846 32848
spec 18503 18428 18504
subst 32844 21158 21130 32849 32850
= 31225 1
= 31228 18501
= 31200 1
= 31232 1
= 31235 216
refl 21239
law 32857
subst 32856 21235 112 32547 32858
= 31232 32684
refl 21236
law 32861
subst 32860 21232 51 21247 32862
subst 32855 21239 18428 32859 32863
spec 21254 112 21261
subst 32854 21236 18428 32864 32865
refl 21229
law 32867
subst 32853 21225 18428 32866 32868
+ 1 31200
= 31225 32870
refl 21226
law 32872
subst 32871 21225 18428 32866 32873
subst 32852 21229 21219 32869 32874
spec 21275 18428 21281
subst 32843 21226 21219 32875 32876
subst 32843 21219 21130 32851 32877
refl 32841
law 32879
subst 32842 21216 21130 32878 32880
+ 1 31201
= 31202 32882
refl 32839
law 32884
subst 32883 21225 18428 32866 32885
subst 32840 32841 32819 32881 32886
spec 30871 18428 30872
subst 32818 32839 32819 32887 32888
subst 32818 32819 32814 32838 32889
* 20943 222
= 31272 30869
refl 32891
law 32893
subst 32892 222 18428 18526 32894
* 1 561
= 6397 32896
refl 6324
law 32898
subst 32897 849 20943 20978 32899
subst 32816 32891 32817 32895 32900
subst 32816 32817 32814 32890 32901
subst 32815 6324 32814 32902 32899
+ 32812 20654
= 31286 1
+ 32598 20654
+ 51 32906
= 31291 216
= 31290 1
+ 112 21322
= 31297 128
= 31296 1
= 31303 1
spec 18548 18428 18554
subst 32913 21158 21130 32849 32914
= 31310 128
= 31309 1
= 31315 216
refl 20777
law 32919
subst 32918 18194 18428 18446 32920
spec 18548 51 18554
subst 32917 20777 20807 32921 32922
refl 21327
law 32924
subst 32916 20772 20807 32923 32925
+ 30890 1
+ 127 128
= 32927 32928
spec 32509 112 32510
spec 32929 20654 32930
subst 32912 21327 21151 32926 32931
subst 32912 21151 21130 32915 32932
refl 32910
law 32934
subst 32911 21322 21130 32933 32935
+ 30891 1
+ 127 32927
= 32937 32938
spec 32509 21128 32510
spec 32939 20654 32940
subst 32909 32910 32821 32936 32941
subst 32909 32821 32813 32833 32942
refl 32907
law 32944
subst 32908 32906 32813 32943 32945
+ 31163 1
+ 51 32937
= 32947 32948
spec 11822 32598 11823
spec 32949 20654 32950
subst 32905 32907 32814 32946 32951
+ 32812 848
= 31352 32947
refl 32953
law 32955
subst 32954 848 20654 20674 32956
= 31158 20798
= 880 1
+ 32598 51
= 31360 1
+ 21128 51
+ 112 32962
= 31364 128
= 31363 1
+ 112 18194
= 31369 128
refl 32966
law 32968
subst 32967 18194 18428 18446 32969
spec 32929 51 32930
subst 32965 32966 21157 32970 32971
subst 32965 21157 21129 32846 32972
refl 32963
law 32974
subst 32964 32962 21129 32973 32975
spec 32939 51 32940
subst 32961 32963 32825 32976 32977
subst 32961 32825 32812 32828 32978
s 32598
= 1 31360
+ 32598 0
s 32982
= 31387 193
add0 32598
law 32985
refl 32983
law 32987
subst 32984 32982 32598 32986 32988
addS 32598 0
law 32990
subst 32961 32983 32980 32989 32991
refl 32960
law 32993
subst 32981 32960 32980 32992 32994
= 880 193
refl 8304
law 32997
subst 32996 2352 32598 32708 32998
subst 32959 32980 32960 32995 32999
subst 32959 32960 32812 32979 33000
refl 32808
law 33002
subst 32958 8304 32812 33001 33003
subst 32811 32953 32904 32957 33004
subst 32811 32904 32814 32952 33005
subst 32811 32814 6324 32903 33006
mp 32809 32810 33007
intro 33008
mp 32787 32807 33009
= 31119 1396
imp 33011 89
all 33012
imp 33013 89
imp 18916 33014
imp 31420 33015
spec 31434 222 31448
spec 33016 127 33017
mp 31420 33018 31451
mp 878 33019 3976
mp 32783 33010 33020
mp 32758 32778 33021
mp 1143 33022 3976
subst 32463 32464 32466 32753 33023
mp 1197 3976 33024
= 665 32450
imp 33026 89
all 33027
imp 33028 89
+ 32455 112
= 739 33030
imp 33031 89
all 33032
imp 33033 89
imp 33034 89
imp 33029 33035
imp 33036 89
+ 8508 8320
+ 32466 51
= 31590 1
+ 51 32470
= 1 1198
= 1198 1
+ 32470 51
= 31596 1
+ 51 32469
+ 112 33046
spec 18548 32469 18554
+ 32469 51
+ 112 33049
= 31606 128
= 31605 1
+ 51 32468
+ 112 33053
spec 18548 32468 18554
+ 32468 51
+ 112 33056
= 31615 128
= 31614 1
+ 112 31287
spec 18548 30895 18554
+ 112 31361
= 31624 128
= 31623 1
+ 512 216
+ 51 11901
= 33065 33066
spec 32493 51 32494
spec 33067 30894 33068
= 31637 11901
= 31636 1
spec 33067 364 33068
= 31646 11901
spec 32584 51 32585
refl 31370
law 33075
subst 33073 11837 11779 33074 33076
spec 32650 51 32655
subst 33071 31370 31216 33077 33078
subst 33071 31216 31174 33072 33079
refl 31366
law 33081
subst 33070 31365 31174 33080 33082
spec 32664 51 32665
subst 33064 31366 31186 33083 33084
subst 33064 31186 31287 33069 33085
refl 33062
law 33087
subst 33063 31361 31287 33086 33088
+ 30734 1
+ 127 32662
= 33090 33091
spec 32509 30895 32510
spec 33092 51 33093
subst 33059 33062 33060 33089 33094
subst 33059 33060 33053 33061 33095
refl 33057
law 33097
subst 33058 33056 33053 33096 33098
+ 30735 1
+ 127 33090
= 33100 33101
spec 32509 32468 32510
spec 33102 51 33103
subst 33052 33057 33054 33099 33104
subst 33052 33054 33046 33055 33105
refl 33050
law 33107
subst 33051 33049 33046 33106 33108
+ 30736 1
+ 127 33100
= 33110 33111
spec 32509 32469 32510
spec 33112 51 33113
subst 33045 33050 33047 33109 33114
subst 33045 33047 33041 33048 33115
= 1198 31692
refl 33039
law 33118
subst 33117 32466 32470 32596 33119
subst 33043 33044 33041 33116 33120
subst 33042 33039 33041 33121 33119
+ 30895 32812
= 31699 1
+ 51 32601
+ 364 33125
= 31703 1
+ 51 32602
= 31707 216
refl 33128
law 33130
subst 33129 32602 32470 32605 33131
spec 33067 32601 33068
subst 33127 33128 33041 33132 33133
+ 30894 32812
+ 364 33135
= 31716 11901
= 31715 1
+ 51 32611
+ 364 33139
= 31722 1
+ 51 32612
= 31726 216
refl 33142
law 33144
subst 33143 32612 32601 32624 33145
spec 33067 32611 33068
subst 33141 33142 33125 33146 33147
+ 364 32812
+ 364 33149
= 31735 11901
= 31734 1
+ 51 32625
= 31740 216
refl 33153
law 33155
subst 33154 32625 32611 32644 33156
spec 33067 32598 33068
subst 33152 33153 33139 33157 33158
refl 33150
law 33160
subst 33151 33149 33139 33159 33161
spec 32650 32812 32655
subst 33138 33150 33140 33162 33163
subst 33138 33140 33125 33148 33164
refl 33136
law 33166
subst 33137 33135 33125 33165 33167
spec 32664 32812 32665
subst 33124 33136 33126 33168 33169
subst 33124 33126 33041 33134 33170
+ 30895 8320
= 31760 32662
= 896 1
= 896 31692
refl 8320
law 33176
subst 33175 2352 32598 32708 33177
subst 33174 32960 32812 32979 33178
refl 33172
law 33180
subst 33173 8320 32812 33179 33181
+ 1 896
= 31590 33183
refl 33038
law 33185
subst 33184 8508 30895 32747 33186
subst 33040 33172 33123 33182 33187
subst 33040 33123 33041 33171 33188
subst 33040 33041 33039 33122 33189
+ 897 1
= 33191 8508
imp 33192 89
all 33193
imp 33194 89
s 31591
* 33196 690
s 33197
= 7 33198
imp 33199 89
all 33200
imp 33201 89
* 1 33198
+ 33203 5
= 739 33204
imp 33205 89
all 33206
imp 33207 89
imp 33208 89
imp 33202 33209
imp 33210 89
imp 31479 33211
imp 31784 33212
spec 1127 8320 3976
spec 33213 5 33214
= 33191 6397
imp 33216 89
all 33217
imp 33218 89
= 31780 5
imp 33220 89
all 33221
imp 33222 89
imp 32791 33223
imp 31814 33224
= 31785 17
imp 33226 89
all 33227
imp 33228 89
imp 108 31822
imp 33229 33230
all 33231
spec 125 8321 3976
spec 33232 6324 33233
spec 33225 879 33234
+ 8321 51
= 33236 6324
spec 33217 51 3976
= 31840 1
+ 32813 51
= 31845 1
+ 32812 51
+ 51 33242
= 31850 216
= 31849 1
+ 51 32960
= 31855 216
refl 33246
law 33248
subst 33247 32960 32812 32979 33249
spec 32949 51 32950
subst 33245 33246 32813 33250 33251
refl 33243
law 33253
subst 33244 33242 32813 33252 33254
+ 31164 1
+ 51 32947
= 33256 33257
spec 11822 32812 11823
spec 33258 51 33259
subst 33241 33243 32814 33255 33260
= 31840 31692
= 897 1
s 32812
= 1 31849
+ 32812 0
s 33266
= 31877 193
add0 32812
law 33269
refl 33267
law 33271
subst 33268 33266 32812 33270 33272
addS 32812 0
law 33274
subst 33245 33267 33264 33273 33275
refl 33242
law 33277
subst 33265 33242 33264 33276 33278
= 897 193
refl 8321
law 33281
subst 33280 8320 32812 33179 33282
subst 33263 33264 33242 33279 33283
subst 33263 33242 32813 33252 33284
refl 33236
law 33286
subst 33262 8321 32813 33285 33287
subst 33239 33240 32814 33261 33288
subst 33239 32814 6324 32903 33289
mp 33237 33238 33290
intro 33291
mp 33219 33235 33292
mp 32783 33293 33020
mp 33195 33215 33294
mp 1158 33295 3976
subst 33037 33038 33039 33190 33296
mp 1214 3976 33297
= 169 32450
imp 33299 89
all 33300
imp 33301 89
+ 32455 17
= 739 33303
imp 33304 89
all 33305
imp 33306 89
imp 33307 89
imp 33302 33308
imp 33309 89
+ 8508 8337
+ 32466 848
= 32029 1
+ 51 33041
= 1 1215
= 1215 1
+ 32470 20654
= 32035 1
+ 51 33046
+ 112 33319
= 32039 1
+ 51 33047
= 32044 216
refl 33322
law 33324
subst 33323 33047 33041 33048 33325
spec 18548 33046 18554
subst 33321 33322 33314 33326 33327
+ 32469 20654
+ 112 33329
= 32054 128
= 32053 1
+ 51 33053
+ 112 33333
= 32060 1
+ 51 33054
= 32065 216
refl 33336
law 33338
subst 33337 33054 33046 33055 33339
spec 18548 33053 18554
subst 33335 33336 33319 33340 33341
+ 32468 20654
+ 112 33343
= 32075 128
= 32074 1
+ 112 31846
= 32081 1
+ 51 33060
= 32086 216
refl 33349
law 33351
subst 33350 33060 33053 33061 33352
spec 18548 31287 18554
subst 33348 33349 33333 33353 33354
+ 112 31292
= 32096 128
= 32095 1
= 32102 1
= 32107 216
refl 31187
law 33361
subst 33360 31186 31287 33069 33362
spec 33067 31174 33068
subst 33359 31187 31846 33363 33364
= 32117 11901
= 32116 1
= 32123 1
= 32127 216
refl 31217
law 33370
subst 33369 31216 31174 33072 33371
spec 33067 11779 33068
subst 33368 31217 31175 33372 33373
= 32137 11901
= 32136 1
= 32142 216
refl 31316
law 33378
subst 33377 11837 11779 33074 33379
spec 33067 51 33068
subst 33376 31316 31304 33380 33381
refl 31312
law 33383
subst 33375 31311 31304 33382 33384
spec 32650 20654 32655
subst 33367 31312 31305 33385 33386
subst 33367 31305 31175 33374 33387
refl 31299
law 33389
subst 33366 31298 31175 33388 33390
spec 32664 20654 32665
subst 33358 31299 31180 33391 33392
subst 33358 31180 31846 33365 33393
refl 33356
law 33395
subst 33357 31292 31846 33394 33396
spec 33092 20654 33093
subst 33346 33356 33347 33397 33398
subst 33346 33347 33333 33355 33399
refl 33344
law 33401
subst 33345 33343 33333 33400 33402
spec 33102 20654 33103
subst 33332 33344 33334 33403 33404
subst 33332 33334 33319 33342 33405
refl 33330
law 33407
subst 33331 33329 33319 33406 33408
spec 33112 20654 33113
subst 33318 33330 33320 33409 33410
subst 33318 33320 33314 33328 33411
+ 32470 848
= 32180 33110
refl 33413
law 33415
subst 33414 848 20654 20674 33416
= 1215 20798
refl 33312
law 33419
subst 33418 32466 32470 32596 33420
subst 33316 33413 33317 33417 33421
subst 33316 33317 33314 33412 33422
subst 33315 33312 33314 33423 33420
+ 30895 32813
= 32193 1
+ 51 33125
+ 364 33427
= 32197 1
+ 51 33126
= 32201 216
refl 33430
law 33432
subst 33431 33126 33041 33134 33433
spec 33067 33125 33068
subst 33429 33430 33314 33434 33435
+ 30894 32813
+ 364 33437
= 32210 11901
= 32209 1
+ 51 33139
+ 364 33441
= 32216 1
+ 51 33140
= 32220 216
refl 33444
law 33446
subst 33445 33140 33125 33148 33447
spec 33067 33139 33068
subst 33443 33444 33427 33448 33449
+ 364 32813
+ 364 33451
= 32229 11901
= 32228 1
+ 51 33149
= 32234 216
refl 33455
law 33457
subst 33456 33149 33139 33159 33458
spec 33067 32812 33068
subst 33454 33455 33441 33459 33460
refl 33452
law 33462
subst 33453 33451 33441 33461 33463
spec 32650 32813 32655
subst 33440 33452 33442 33464 33465
subst 33440 33442 33427 33450 33466
refl 33438
law 33468
subst 33439 33437 33427 33467 33469
spec 32664 32813 32665
subst 33426 33438 33428 33470 33471
subst 33426 33428 33314 33436 33472
+ 30895 8337
= 32254 32662
= 913 1
+ 32598 848
= 32258 32937
refl 33477
law 33479
subst 33478 848 20654 20674 33480
= 913 20798
refl 8337
law 33483
subst 33482 2352 32598 32708 33484
subst 33476 33477 32906 33481 33485
subst 33476 32906 32813 32943 33486
refl 33474
law 33488
subst 33475 8337 32813 33487 33489
+ 1 913
= 32029 33491
refl 33311
law 33493
subst 33492 8508 30895 32747 33494
subst 33313 33474 33425 33490 33495
subst 33313 33425 33314 33473 33496
subst 33313 33314 33312 33424 33497
+ 914 1
= 33499 8508
imp 33500 89
all 33501
imp 33502 89
s 32030
* 33504 690
s 33505
= 7 33506
imp 33507 89
all 33508
imp 33509 89
* 1 33506
+ 33511 5
= 739 33512
imp 33513 89
all 33514
imp 33515 89
imp 33516 89
imp 33510 33517
imp 33518 89
imp 23272 33519
imp 32285 33520
spec 1127 8337 3976
spec 33521 1 33522
= 33499 6397
imp 33524 89
all 33525
imp 33526 89
= 32281 5
imp 33528 89
all 33529
imp 33530 89
imp 32791 33531
imp 32315 33532
= 32286 17
imp 33534 89
all 33535
imp 33536 89
imp 108 32323
imp 33537 33538
all 33539
spec 125 8338 3976
spec 33540 6324 33541
spec 33533 879 33542
+ 8338 0
= 33544 6324
spec 33525 0 3976
= 32341 1
+ 32814 0
add0 32814
law 33549
= 32341 18186
= 914 1
s 32813
= 1 31845
+ 32813 0
s 33555
= 32354 193
add0 32813
law 33558
refl 33556
law 33560
subst 33557 33555 32813 33559 33561
addS 32813 0
law 33563
subst 33241 33556 33553 33562 33564
refl 33240
law 33566
subst 33554 33240 33553 33565 33567
= 914 193
refl 8338
law 33570
subst 33569 8337 32813 33487 33571
subst 33552 33553 33240 33568 33572
subst 33552 33240 32814 33261 33573
refl 33544
law 33575
subst 33551 8338 32814 33574 33576
subst 33547 33548 32814 33550 33577
subst 33547 32814 6324 32903 33578
mp 33545 33546 33579
intro 33580
mp 33527 33543 33581
mp 32783 33582 33020
mp 33503 33523 33583
mp 1173 33584 3976
subst 33310 33311 33312 33498 33585
mp 1231 33298 33586
intro 33587
mp 1234 33025 33588
intro 33589
intro 33590
mp 1173 3976 3976
intro 33592
intro 33593
mp 1175 3976 33594
intro 33595
dne 33596
mp 1173 33591 33597
intro 33598
mp 1158 3976 3976
intro 33600
intro 33601
mp 1175 3976 33602
intro 33603
dne 33604
mp 1158 33599 33605
intro 33606
mp 1176 3976 3976
intro 33608
intro 33609
mp 1178 3976 33610
intro 33611
dne 33612
mp 1176 33607 33613
intro 33614
mp 1143 3976 3976
intro 33616
intro 33617
mp 1178 3976 33618
intro 33619
dne 33620
mp 1143 33615 33621
intro 33622
mp 1179 33623 3976
intro 33624
intro 33625
intro 33626
gen 33627
gen 33628
gen 33629
gen 33630
gen 33631
gen 33632
gen 33633
gen 33634
gen 33635
gen 33636
mp 1250 32448 33637
intro 33638
imp 1018 89
imp 1036 33640
imp 33641 89
imp 33642 89
all 33643
imp 33644 89
imp 33645 89
all 33646
* 1266 5
s 33648
= 665 33649
imp 33650 89
all 33651
imp 33652 89
* 1 33649
+ 33654 112
= 17 33655
imp 33656 89
all 33657
imp 33658 89
imp 33659 89
imp 33653 33660
imp 33661 89
imp 24927 6616
all 33663
all 33664
imp 33665 89
imp 33662 33666
imp 33667 89
imp 33668 89
all 33669
imp 33670 89
imp 33671 89
all 33672
imp 33673 89
imp 9255 89
imp 679 33675
imp 33676 89
imp 33677 89
all 33678
imp 33679 89
imp 33680 89
all 33681
imp 33682 89
all 33683
= 1733 692
imp 33685 89
all 33686
imp 33687 89
imp 33688 89
imp 689 33689
imp 33690 89
imp 33691 264
imp 683 33692
all 33693
all 33694
imp 33695 89
imp 679 33696
imp 33697 89
imp 33698 89
all 33699
imp 33700 89
imp 33701 89
all 33702
imp 33703 89
all 33704
all 33705
spec 715 364 3976
spec 33706 127 33707
spec 33684 2352 33708
spec 33674 17 33709
= 1265 33649
imp 33711 89
all 33712
imp 33713 89
+ 33654 512
= 17 33715
imp 33716 89
all 33717
imp 33718 89
imp 33719 89
imp 33714 33720
imp 33721 89
* 1283 5
s 33723
= 1019 33724
imp 33725 89
all 33726
imp 33727 89
* 1 33724
+ 33729 364
= 17 33730
imp 33731 89
all 33732
imp 33733 89
imp 33734 89
imp 33728 33735
imp 33736 89
* 1300 5
s 33738
= 562 33739
imp 33740 89
all 33741
imp 33742 89
* 1 33739
+ 33744 127
= 17 33745
imp 33746 89
all 33747
imp 33748 89
imp 33749 89
imp 33743 33750
imp 33751 89
imp 33752 89
imp 33737 33753
imp 33754 89
imp 33755 89
imp 33722 33756
imp 33757 89
imp 33758 89
imp 33665 33759
imp 33760 89
imp 33761 89
all 33762
imp 33763 89
imp 33764 89
all 33765
imp 33766 89
imp 22127 9252
all 33768
all 33769
= 1726 11092
imp 33771 89
all 33772
imp 33773 89
+ 11097 519
= 17 33775
imp 33776 89
all 33777
imp 33778 89
imp 33779 89
imp 33774 33780
imp 33781 89
= 1265 11109
imp 33783 89
all 33784
imp 33785 89
+ 11114 512
= 17 33787
imp 33788 89
all 33789
imp 33790 89
imp 33791 89
imp 33786 33792
imp 33793 89
= 1019 11126
imp 33795 89
all 33796
imp 33797 89
+ 11131 364
= 17 33799
imp 33800 89
all 33801
imp 33802 89
imp 33803 89
imp 33798 33804
imp 33805 89
imp 33806 89
imp 33794 33807
imp 33808 89
imp 33809 89
imp 33782 33810
imp 33811 89
imp 33812 89
imp 33770 33813
imp 33814 89
imp 33815 89
all 33816
imp 33817 89
imp 33818 89
all 33819
imp 33820 89
= 169 11375
imp 33822 89
all 33823
imp 33824 89
imp 33825 9571
all 33826
all 33827
imp 33828 89
imp 33794 33829
imp 33830 89
imp 33831 89
all 33832
imp 33833 89
imp 33834 89
all 33835
* 11261 5
s 33837
= 665 33838
imp 33839 89
all 33840
imp 33841 89
* 1 33838
+ 33843 112
= 17 33844
imp 33845 89
all 33846
imp 33847 89
imp 33848 89
imp 33842 33849
imp 33850 89
= 169 11491
imp 33852 89
all 33853
imp 33854 89
imp 33855 6320
all 33856
all 33857
imp 33858 89
imp 33851 33859
imp 33860 89
imp 33861 89
all 33862
imp 33863 89
imp 33864 89
all 33865
imp 33866 89
imp 5504 264
imp 683 33868
all 33869
all 33870
imp 33871 89
imp 679 33872
imp 33873 89
imp 33874 89
all 33875
imp 33876 89
imp 33877 89
all 33878
imp 33879 89
all 33880
all 33881
spec 715 5 3976
spec 33882 1 33883
spec 713 8525 33884
spec 33867 112 33885
imp 22135 9270
all 33887
all 33888
* 11244 5
s 33890
= 3749 33891
imp 33892 89
all 33893
imp 33894 89
* 1 33891
+ 33896 690
= 17 33897
imp 33898 89
all 33899
imp 33900 89
imp 33901 89
imp 33895 33902
imp 33903 89
= 1726 33838
imp 33905 89
all 33906
imp 33907 89
+ 33843 519
= 17 33909
imp 33910 89
all 33911
imp 33912 89
imp 33913 89
imp 33908 33914
imp 33915 89
* 11278 5
s 33917
= 1265 33918
imp 33919 89
all 33920
imp 33921 89
* 1 33918
+ 33923 512
= 17 33924
imp 33925 89
all 33926
imp 33927 89
imp 33928 89
imp 33922 33929
imp 33930 89
imp 33931 89
imp 33916 33932
imp 33933 89
imp 33934 89
imp 33904 33935
imp 33936 89
imp 33937 89
imp 33889 33938
imp 33939 89
imp 33940 89
all 33941
imp 33942 89
imp 33943 89
all 33944
imp 33945 89
imp 22249 9296
all 33947
all 33948
* 11359 5
s 33950
= 6717 33951
imp 33952 89
all 33953
imp 33954 89
* 1 33951
+ 33956 739
= 17 33957
imp 33958 89
all 33959
imp 33960 89
imp 33961 89
imp 33955 33962
imp 33963 89
* 11376 5
s 33965
= 3749 33966
imp 33967 89
all 33968
imp 33969 89
* 1 33966
+ 33971 690
= 17 33972
imp 33973 89
all 33974
imp 33975 89
imp 33976 89
imp 33970 33977
imp 33978 89
* 11393 5
s 33980
= 1726 33981
imp 33982 89
all 33983
imp 33984 89
* 1 33981
+ 33986 519
= 17 33987
imp 33988 89
all 33989
imp 33990 89
imp 33991 89
imp 33985 33992
imp 33993 89
imp 33994 89
imp 33979 33995
imp 33996 89
imp 33997 89
imp 33964 33998
imp 33999 89
imp 34000 89
imp 33949 34001
imp 34002 89
imp 34003 89
all 34004
imp 34005 89
imp 34006 89
all 34007
imp 34008 89
= 169 24158
imp 34010 89
all 34011
imp 34012 89
imp 34013 9571
all 34014
all 34015
imp 34016 89
imp 33994 34017
imp 34018 89
imp 34019 89
all 34020
imp 34021 89
imp 34022 89
all 34023
* 11509 5
s 34025
= 665 34026
imp 34027 89
all 34028
imp 34029 89
* 1 34026
+ 34031 112
= 17 34032
imp 34033 89
all 34034
imp 34035 89
imp 34036 89
imp 34030 34037
imp 34038 89
= 169 24268
imp 34040 89
all 34041
imp 34042 89
imp 34043 6320
all 34044
all 34045
imp 34046 89
imp 34039 34047
imp 34048 89
imp 34049 89
all 34050
imp 34051 89
imp 34052 89
all 34053
imp 34054 89
spec 713 1299 33884
spec 34055 127 34056
imp 12979 264
imp 22364 34058
all 34059
all 34060
* 11475 5
s 34062
= 6826 34063
imp 34064 89
all 34065
imp 34066 89
* 1 34063
+ 34068 798
= 17 34069
imp 34070 89
all 34071
imp 34072 89
imp 34073 89
imp 34067 34074
imp 34075 89
* 11492 5
s 34077
= 6717 34078
imp 34079 89
all 34080
imp 34081 89
* 1 34078
+ 34083 739
= 17 34084
imp 34085 89
all 34086
imp 34087 89
imp 34088 89
imp 34082 34089
imp 34090 89
= 3749 34026
imp 34092 89
all 34093
imp 34094 89
+ 34031 690
= 17 34096
imp 34097 89
all 34098
imp 34099 89
imp 34100 89
imp 34095 34101
imp 34102 89
imp 34103 89
imp 34091 34104
imp 34105 89
imp 34106 89
imp 34076 34107
imp 34108 89
imp 34109 89
imp 34061 34110
imp 34111 89
imp 34112 89
all 34113
imp 34114 89
imp 34115 89
all 34116
imp 34117 89
imp 13412 264
imp 22451 34119
all 34120
all 34121
* 24125 5
s 34123
= 9367 34124
imp 34125 89
all 34126
imp 34127 89
* 1 34124
+ 34129 861
= 17 34130
imp 34131 89
all 34132
imp 34133 89
imp 34134 89
imp 34128 34135
imp 34136 89
* 24142 5
s 34138
= 6826 34139
imp 34140 89
all 34141
imp 34142 89
* 1 34139
+ 34144 798
= 17 34145
imp 34146 89
all 34147
imp 34148 89
imp 34149 89
imp 34143 34150
imp 34151 89
* 24159 5
s 34153
= 6717 34154
imp 34155 89
all 34156
imp 34157 89
* 1 34154
+ 34159 739
= 17 34160
imp 34161 89
all 34162
imp 34163 89
imp 34164 89
imp 34158 34165
imp 34166 89
imp 34167 89
imp 34152 34168
imp 34169 89
imp 34170 89
imp 34137 34171
imp 34172 89
imp 34173 89
imp 34122 34174
imp 34175 89
imp 34176 89
all 34177
imp 34178 89
imp 34179 89
all 34180
imp 34181 89
= 364 257
imp 34183 89
all 34184
imp 34185 89
imp 34186 89
imp 246 34187
imp 34188 89
imp 12979 34189
imp 22364 34190
all 34191
all 34192
= 112 34069
imp 34194 89
all 34195
imp 34196 89
imp 34197 89
imp 34067 34198
imp 34199 89
= 112 34084
imp 34201 89
all 34202
imp 34203 89
imp 34204 89
imp 34082 34205
imp 34206 89
= 112 34096
imp 34208 89
all 34209
imp 34210 89
imp 34211 89
imp 34095 34212
imp 34213 89
imp 34214 89
imp 34207 34215
imp 34216 89
imp 34217 89
imp 34200 34218
imp 34219 89
imp 34220 89
imp 34193 34221
imp 34222 89
imp 34223 89
all 34224
imp 34225 89
spec 34180 5 3976
spec 34224 1 3976
= 665 24268
imp 34229 89
all 34230
imp 34231 89
* 222 512
s 34233
= 7 34234
imp 34235 89
all 34236
imp 34237 89
* 1 34234
+ 34239 5
= 519 34240
imp 34241 89
all 34242
imp 34243 89
imp 34244 89
imp 34238 34245
imp 34246 89
imp 34247 624
imp 34232 34248
= 169 24375
imp 34250 89
all 34251
imp 34252 89
imp 34253 10476
all 34254
spec 34255 5 3976
spec 34249 1 34256
+ 22245 1
= 34258 24158
imp 34259 89
all 34260
imp 34261 89
= 665 22360
imp 34263 89
all 34264
imp 34265 89
+ 22360 1
= 34267 5
imp 34268 89
all 34269
imp 34270 89
imp 34271 15942
imp 34266 34272
all 18964
spec 125 6 3976
spec 34274 11474 34275
spec 34273 11508 34276
mp 22249 34277 3976
= 11508 11508
spec 34260 848 3976
refl 11508
law 34281
mp 34279 34280 34282
intro 34283
mp 34262 34278 34284
mp 34013 34257 34285
= 169 24141
imp 34287 89
all 34288
imp 34289 89
= 665 24251
imp 34291 89
all 34292
imp 34293 89
* 222 690
s 34295
= 7 34296
imp 34297 89
all 34298
imp 34299 89
* 1 34296
+ 34301 5
= 739 34302
imp 34303 89
all 34304
imp 34305 89
imp 34306 89
imp 34300 34307
imp 34308 89
imp 34309 34247
imp 34294 34310
= 169 24358
imp 34312 89
all 34313
imp 34314 89
imp 34315 2775
all 34316
spec 34317 5 3976
spec 34311 1 34318
= 34258 24141
imp 34320 89
all 34321
imp 34322 89
spec 34273 11491 34276
mp 22249 34324 3976
= 11491 11491
spec 34321 51 3976
refl 11491
law 34328
mp 34326 34327 34329
intro 34330
mp 34323 34325 34331
mp 34290 34319 34332
* 222 2050
s 34334
= 7 34335
imp 34336 89
all 34337
imp 34338 89
* 1 34335
+ 34340 5
= 2528 34341
imp 34342 89
all 34343
imp 34344 89
imp 34345 89
imp 34339 34346
imp 34347 89
imp 34348 34309
imp 34266 34349
imp 13412 807
imp 22451 34351
all 34352
spec 34353 5 3976
spec 34350 1 34354
mp 22249 34355 3976
mp 8789 34356 3976
mp 699 34333 34357
mp 2396 34286 34358
intro 34359
intro 34360
gen 34361
gen 34362
mp 33949 3976 34363
= 6717 11416
imp 34365 89
all 34366
imp 34367 89
+ 11421 739
= 127 34369
imp 34370 89
all 34371
imp 34372 89
imp 34373 89
imp 34368 34374
imp 34375 89
+ 11359 1
= 34377 11392
imp 34378 89
all 34379
imp 34380 89
+ 11475 1
= 34382 11508
imp 34383 89
all 34384
imp 34385 89
= 7 11532
imp 34387 89
all 34388
imp 34389 89
+ 11537 5
= 364 34391
imp 34392 89
all 34393
imp 34394 89
imp 34395 89
imp 34390 34396
imp 34397 89
* 11475 17
s 34399
= 7 34400
imp 34401 89
all 34402
imp 34403 89
* 1 34400
+ 34405 5
= 112 34406
imp 34407 89
all 34408
imp 34409 89
imp 34410 89
imp 34404 34411
imp 34412 89
imp 34398 34413
imp 34386 34414
spec 34015 11243 3976
spec 34415 690 34416
+ 11244 51
= 34418 11277
spec 34379 51 3976
+ 11359 51
= 34421 1
+ 739 739
+ 739 34423
+ 51 34424
+ 51 34425
= 1 11392
= 11392 1
+ 34424 20654
+ 798 798
+ 798 34430
+ 34431 20654
= 34432 1
+ 51 34423
+ 51 34434
+ 739 34435
+ 51 34430
+ 51 34437
+ 798 34438
= 34439 1
+ 739 34434
+ 51 34441
+ 798 34437
+ 51 34443
= 34444 216
+ 798 216
+ 51 28553
= 34446 34447
+ 861 8
+ 861 1
+ 5 34450
= 34449 34451
all 34452
spec 34 739 3976
spec 34453 51 34454
spec 34448 34423 34455
refl 34442
law 34457
subst 34445 34441 34425 34456 34458
spec 34448 34434 34455
subst 34440 34442 34426 34459 34460
+ 34423 20654
+ 739 34462
+ 34430 20654
+ 798 34464
= 34465 28553
= 34464 1
+ 51 739
+ 51 34468
+ 739 34469
+ 51 798
+ 51 34471
+ 798 34472
= 34473 1
+ 739 34468
+ 51 34475
+ 798 34471
+ 51 34477
= 34478 216
spec 34448 739 34455
refl 34476
law 34481
subst 34479 34475 34434 34480 34482
spec 34448 34468 34455
subst 34474 34476 34435 34483 34484
+ 739 20654
+ 739 34486
+ 798 20654
+ 798 34488
= 34489 28553
= 34488 1
+ 739 51
+ 51 34492
+ 798 51
+ 51 34494
= 34495 216
+ 1 798
= 28553 34497
spec 15 739 3976
spec 34498 51 34499
refl 34493
law 34501
subst 34496 34492 34468 34500 34502
spec 34448 51 34455
subst 34491 34493 34469 34503 34504
refl 34487
law 34506
subst 34490 34486 34469 34505 34507
+ 34430 1
+ 798 28553
= 34509 34510
+ 861 5
+ 34512 1
= 34513 34449
all 34514
spec 23 739 3976
spec 34515 739 34516
spec 34511 20654 34517
subst 34467 34487 34470 34508 34518
subst 34467 34470 34435 34485 34519
refl 34463
law 34521
subst 34466 34462 34435 34520 34522
+ 34431 1
+ 798 34509
= 34524 34525
spec 34515 34423 34516
spec 34526 20654 34527
subst 34433 34463 34436 34523 34528
subst 34433 34436 34426 34461 34529
+ 34424 848
+ 34431 848
= 34532 34524
refl 34531
law 34534
subst 34533 848 20654 20674 34535
= 11392 20798
= 11358 1
* 20943 739
* 20943 798
= 34540 1
* 51 739
* 20654 739
+ 34542 34543
* 51 798
* 20654 798
+ 34545 34546
= 34547 1
+ 739 34543
+ 798 34546
= 34550 28553
= 34546 1
+ 34542 34542
+ 34545 34545
= 34554 1
+ 739 34542
+ 798 34545
= 34557 28553
spec 56 739 3976
refl 34556
law 34560
subst 34558 34542 739 34559 34561
+ 1 34545
= 34554 34563
refl 34553
law 34565
subst 34564 34542 739 34559 34566
subst 34555 34556 34423 34562 34567
spec 21275 739 21281
subst 34552 34553 34423 34568 34569
refl 34549
law 34571
subst 34551 34543 34423 34570 34572
+ 1 34546
= 34547 34574
refl 34544
law 34576
subst 34575 34542 739 34559 34577
subst 34548 34549 34424 34573 34578
spec 30871 739 30872
subst 34541 34544 34424 34579 34580
* 1 798
= 11358 34582
refl 11243
law 34584
subst 34583 849 20943 20978 34585
subst 34538 34539 34424 34581 34586
refl 11277
law 34588
subst 34537 11243 34424 34587 34589
subst 34428 34531 34429 34536 34590
subst 34428 34429 34426 34530 34591
subst 34427 11277 34426 34592 34589
+ 34425 51
+ 51 34431
+ 34595 51
= 34596 1
+ 34424 51
+ 51 34598
+ 34431 51
+ 51 34600
= 34601 216
= 34600 1
+ 34423 51
+ 739 34604
+ 34430 51
+ 798 34606
= 34607 28553
= 34606 1
+ 739 34492
+ 798 34494
= 34611 28553
refl 34610
law 34613
subst 34612 34492 34468 34500 34614
spec 34511 51 34517
subst 34609 34610 34475 34615 34616
subst 34609 34475 34434 34480 34617
refl 34605
law 34619
subst 34608 34604 34434 34618 34620
spec 34526 51 34527
subst 34603 34605 34441 34621 34622
subst 34603 34441 34425 34456 34623
refl 34599
law 34625
subst 34602 34598 34425 34624 34626
+ 34595 1
+ 51 34524
= 34628 34629
spec 11822 34424 11823
spec 34630 51 34631
subst 34597 34599 34426 34627 34632
= 34421 31692
= 11359 1
s 34424
= 1 34600
+ 34424 0
s 34638
+ 34431 0
s 34640
= 34641 193
add0 34424
law 34643
refl 34639
law 34645
subst 34642 34638 34424 34644 34646
addS 34424 0
law 34648
subst 34603 34639 34636 34647 34649
refl 34598
law 34651
subst 34637 34598 34636 34650 34652
= 11359 193
refl 11244
law 34655
subst 34654 11243 34424 34587 34656
subst 34635 34636 34598 34653 34657
subst 34635 34598 34425 34624 34658
refl 34418
law 34660
subst 34634 11244 34425 34659 34661
subst 34422 34594 34426 34633 34662
subst 34422 34426 11277 34593 34663
mp 34419 34420 34664
intro 34665
mp 34381 34417 34666
= 6717 11361
imp 34668 89
all 34669
imp 34670 89
+ 11366 739
= 512 34672
imp 34673 89
all 34674
imp 34675 89
imp 34676 89
imp 34671 34677
imp 34678 89
= 34377 11375
imp 34680 89
all 34681
imp 34682 89
= 34382 11491
imp 34684 89
all 34685
imp 34686 89
= 7 11477
imp 34688 89
all 34689
imp 34690 89
+ 11482 5
= 519 34692
imp 34693 89
all 34694
imp 34695 89
imp 34696 89
imp 34691 34697
imp 34698 89
imp 34699 34398
imp 34687 34700
imp 34290 10476
all 34702
spec 34703 11243 3976
spec 34701 690 34704
= 11244 11260
= 34382 5
imp 34707 89
all 34708
imp 34709 89
imp 34635 34710
spec 110 11244 3976
spec 34711 11260 34712
= 1 11375
= 11375 1
= 11375 31692
refl 11260
law 34717
subst 34716 11243 34424 34587 34718
subst 34715 34598 34425 34624 34719
subst 34714 11260 34425 34720 34718
subst 34635 34425 11260 34721 34659
mp 34706 34713 34722
mp 34683 34705 34723
mp 34679 34724 3976
mp 34376 34667 34725
mp 33964 3976 34726
= 3749 11431
imp 34728 89
all 34729
imp 34730 89
+ 11436 690
= 127 34732
imp 34733 89
all 34734
imp 34735 89
imp 34736 89
imp 34731 34737
imp 34738 89
+ 11376 1
= 34740 11392
imp 34741 89
all 34742
imp 34743 89
+ 11492 1
= 34745 11508
imp 34746 89
all 34747
imp 34748 89
= 7 11547
imp 34750 89
all 34751
imp 34752 89
+ 11552 5
= 364 34754
imp 34755 89
all 34756
imp 34757 89
imp 34758 89
imp 34753 34759
imp 34760 89
* 11492 17
s 34762
= 7 34763
imp 34764 89
all 34765
imp 34766 89
* 1 34763
+ 34768 5
= 112 34769
imp 34770 89
all 34771
imp 34772 89
imp 34773 89
imp 34767 34774
imp 34775 89
imp 34761 34776
imp 34749 34777
spec 34015 11260 3976
spec 34778 519 34779
= 11261 11277
= 11376 1
= 34745 5
imp 34783 89
all 34784
imp 34785 89
imp 34782 34786
spec 110 11261 3976
spec 34787 11277 34788
s 34425
= 1 34596
+ 34425 0
s 34792
+ 34595 0
s 34794
= 34795 193
add0 34425
law 34797
refl 34793
law 34799
subst 34796 34792 34425 34798 34800
addS 34425 0
law 34802
subst 34597 34793 34790 34801 34803
refl 34594
law 34805
subst 34791 34594 34790 34804 34806
= 11376 193
refl 11261
law 34809
subst 34808 11260 34425 34720 34810
subst 34782 34790 34594 34807 34811
subst 34782 34594 34426 34633 34812
subst 34782 34426 11277 34593 34813
mp 34781 34789 34814
mp 34744 34780 34815
mp 34739 34816 3976
mp 33979 3976 34817
mp 33994 34818 3976
intro 34819
mp 33997 34727 34820
intro 34821
mp 34000 34364 34822
intro 34823
mp 34003 34228 34824
intro 34825
mp 34226 34227 34826
intro 34827
intro 34828
mp 34016 3976 3976
intro 34830
intro 34831
mp 34018 3976 34832
intro 34833
dne 34834
mp 34016 34829 34835
intro 34836
mp 33994 3976 3976
intro 34838
intro 34839
mp 34018 3976 34840
intro 34841
dne 34842
mp 33994 34837 34843
intro 34844
mp 34019 34845 3976
mp 34182 3976 34846
intro 34847
gen 34848
mp 34021 3976 34849
intro 34850
dne 34851
mp 34118 3976 34852
intro 34853
gen 34854
mp 34024 34057 34855
intro 34856
dne 34857
intro 34858
mp 33828 3976 3976
intro 34860
intro 34861
mp 33830 3976 34862
intro 34863
dne 34864
mp 33828 34859 34865
intro 34866
mp 33794 3976 3976
intro 34868
intro 34869
mp 33830 3976 34870
intro 34871
dne 34872
mp 33794 34867 34873
intro 34874
mp 33831 34875 3976
mp 34009 3976 34876
intro 34877
gen 34878
mp 33833 3976 34879
intro 34880
dne 34881
mp 33946 3976 34882
intro 34883
gen 34884
mp 33836 33886 34885
intro 34886
dne 34887
intro 34888
mp 1018 3976 3976
intro 34890
intro 34891
mp 33641 3976 34892
intro 34893
dne 34894
mp 1018 34889 34895
intro 34896
mp 1036 3976 3976
intro 34898
intro 34899
mp 33641 3976 34900
intro 34901
dne 34902
mp 1036 34897 34903
intro 34904
mp 33642 34905 3976
mp 33821 3976 34906
intro 34907
gen 34908
mp 33644 3976 34909
intro 34910
dne 34911
mp 33767 3976 34912
intro 34913
gen 34914
mp 33647 33710 34915
intro 34916
dne 34917
gen 34918
gen 34919
gen 34920
gen 34921
gen 34922
gen 34923
mp 1091 33639 34924
intro 34925
= 7 27755
imp 34927 89
all 34928
imp 34929 89
+ 27760 5
= 690 34931
imp 34932 89
all 34933
imp 34934 89
imp 34935 89
imp 34930 34936
imp 34937 89
= 7 27584
imp 34939 89
all 34940
imp 34941 89
+ 27589 5
= 798 34943
imp 34944 89
all 34945
imp 34946 89
imp 34947 89
imp 34942 34948
imp 34949 89
imp 34938 34950
imp 31092 34951
imp 27089 34952
imp 748 870
imp 854 34954
imp 27198 34955
all 34956
imp 511 22128
all 34958
all 34959
imp 807 1107
imp 756 34961
imp 34960 34962
all 34963
all 34964
= 1733 521
imp 34966 89
all 34967
imp 34968 89
imp 34969 89
imp 518 34970
imp 34971 89
imp 12979 34972
imp 511 34973
all 34974
all 34975
= 861 643
imp 34977 89
all 34978
imp 34979 89
imp 34980 89
imp 641 34981
imp 34982 89
imp 34983 7807
imp 756 34984
imp 34976 34985
all 34986
all 34987
all 34988
imp 13412 528
imp 511 34990
all 34991
all 34992
imp 763 8789
imp 756 34994
imp 34993 34995
all 34996
all 34997
all 34998
all 34999
= 7426 741
imp 35001 89
all 35002
imp 35003 89
imp 35004 89
imp 738 35005
imp 35006 89
imp 35007 528
imp 511 35008
all 35009
all 35010
= 2528 521
imp 35012 89
all 35013
imp 35014 89
imp 35015 89
imp 518 35016
imp 35017 89
imp 763 35018
imp 756 35019
imp 35011 35020
all 35021
all 35022
all 35023
all 35024
all 35025
spec 772 690 3976
spec 35026 519 35027
spec 35000 512 35028
spec 34989 364 35029
spec 34965 879 35030
spec 34957 2352 35031
spec 34953 17 35032
mp 874 35033 3976
mp 32758 35034 33021
mp 950 35035 3976
mp 895 3976 35036
= 7 27770
imp 35038 89
all 35039
imp 35040 89
+ 27775 5
= 690 35042
imp 35043 89
all 35044
imp 35045 89
imp 35046 89
imp 35041 35047
imp 35048 89
= 7 27599
imp 35050 89
all 35051
imp 35052 89
+ 27604 5
= 798 35054
imp 35055 89
all 35056
imp 35057 89
imp 35058 89
imp 35053 35059
imp 35060 89
imp 35049 35061
imp 31784 35062
imp 27089 35063
spec 34957 8320 35031
spec 35064 5 35065
mp 874 35066 3976
mp 33195 35067 33294
mp 965 35068 3976
mp 912 3976 35069
imp 27798 27627
imp 32285 35071
imp 27089 35072
spec 34957 8337 35031
spec 35073 1 35074
mp 874 35075 3976
mp 33503 35076 33583
mp 980 35077 3976
mp 929 35070 35078
intro 35079
mp 932 35037 35080
intro 35081
intro 35082
mp 980 3976 3976
intro 35084
intro 35085
mp 982 3976 35086
intro 35087
dne 35088
mp 980 35083 35089
intro 35090
mp 965 3976 3976
intro 35092
intro 35093
mp 982 3976 35094
intro 35095
dne 35096
mp 965 35091 35097
intro 35098
mp 983 3976 3976
intro 35100
intro 35101
mp 985 3976 35102
intro 35103
dne 35104
mp 983 35099 35105
intro 35106
mp 950 3976 3976
intro 35108
intro 35109
mp 985 3976 35110
intro 35111
dne 35112
mp 950 35107 35113
intro 35114
mp 986 35115 3976
intro 35116
intro 35117
intro 35118
gen 35119
gen 35120
gen 35121
gen 35122
gen 35123
gen 35124
gen 35125
gen 35126
gen 35127
mp 1010 34926 35128
intro 35129
imp 34950 34938
imp 31092 35131
spec 873 2352 3976
spec 35132 17 35133
mp 32758 35134 33021
mp 895 35135 3976
mp 950 3976 35136
imp 35061 35049
imp 31784 35138
spec 873 8320 3976
spec 35139 5 35140
mp 33195 35141 33294
mp 912 35142 3976
mp 965 3976 35143
imp 27627 27798
imp 32285 35145
spec 873 8337 3976
spec 35146 1 35147
mp 33503 35148 33583
mp 929 35149 3976
mp 980 35144 35150
intro 35151
mp 983 35137 35152
intro 35153
intro 35154
mp 929 3976 3976
intro 35156
intro 35157
mp 931 3976 35158
intro 35159
dne 35160
mp 929 35155 35161
intro 35162
mp 912 3976 3976
intro 35164
intro 35165
mp 931 3976 35166
intro 35167
dne 35168
mp 912 35163 35169
intro 35170
mp 932 3976 3976
intro 35172
intro 35173
mp 934 3976 35174
intro 35175
dne 35176
mp 932 35171 35177
intro 35178
mp 895 3976 3976
intro 35180
intro 35181
mp 934 3976 35182
intro 35183
dne 35184
mp 895 35179 35185
intro 35186
mp 935 35187 3976
intro 35188
intro 35189
intro 35190
gen 35191
gen 35192
gen 35193
gen 35194
gen 35195
gen 35196
gen 35197
gen 35198
gen 35199
mp 998 35130 35200
intro 35201
= 169 563
imp 35203 89
all 35204
imp 35205 89
imp 35206 829
all 35207
all 35208
imp 35209 89
imp 811 35210
imp 35211 89
imp 35212 89
all 35213
imp 35214 89
imp 35215 89
all 35216
imp 35217 89
imp 841 35218
all 35219
imp 511 6468
all 35221
all 35222
= 169 0
imp 35224 89
all 35225
imp 35226 89
* 18301 112
s 35228
= 7 35229
imp 35230 89
all 35231
imp 35232 89
* 1 35229
+ 35234 5
= 127 35235
imp 35236 89
all 35237
imp 35238 89
imp 35239 89
imp 35233 35240
imp 35241 89
imp 528 35242
imp 35227 35243
all 35244
all 35245
imp 35246 89
imp 35223 35247
imp 35248 89
imp 35249 89
all 35250
imp 35251 89
imp 35252 89
all 35253
imp 35254 89
ind 841
= 690 257
imp 35257 89
all 35258
imp 35259 89
imp 35260 89
imp 246 35261
imp 35262 89
imp 699 35263
imp 16931 35264
all 35265
all 35266
* 721 112
s 35268
= 7 35269
imp 35270 89
all 35271
imp 35272 89
* 1 35269
+ 35274 5
= 690 35275
imp 35276 89
all 35277
imp 35278 89
imp 35279 89
imp 35273 35280
imp 35281 89
imp 2396 35282
imp 35227 35283
all 35284
all 35285
imp 35286 89
imp 35267 35287
imp 35288 89
imp 35289 89
all 35290
imp 35291 89
spec 35253 127 3976
imp 528 528
imp 756 35294
all 35295
all 35296
* 3715 512
s 35298
= 7 35299
imp 35300 89
all 35301
imp 35302 89
* 1 35299
+ 35304 5
= 519 35305
imp 35306 89
all 35307
imp 35308 89
imp 35309 89
imp 35303 35310
imp 35311 89
imp 763 35312
imp 35227 35313
all 35314
all 35315
imp 35316 89
imp 35297 35317
imp 35318 89
spec 35290 112 3976
intro 3976
intro 35321
gen 35322
gen 35323
mp 35297 3976 35324
= 169 17
imp 35326 89
all 35327
imp 35328 89
spec 181 5 3976
= 2 17
imp 35331 89
all 35332
imp 35333 89
imp 97 15942
imp 18872 35335
spec 34274 0 34275
spec 35336 5 35337
mp 35227 35338 3976
spec 97 5 3976
mp 35334 35339 35340
mp 35329 35330 35341
intro 35342
dne 35343
intro 35344
intro 35345
gen 35346
gen 35347
mp 35316 35325 35348
intro 35349
mp 35319 35320 35350
intro 35351
mp 35292 35293 35352
intro 35353
mp 35255 35256 35354
imp 25761 6616
all 35356
all 35357
= 169 1264
imp 35359 89
all 35360
imp 35361 89
* 11972 112
s 35363
= 7 35364
imp 35365 89
all 35366
imp 35367 89
* 1 35364
+ 35369 5
= 127 35370
imp 35371 89
all 35372
imp 35373 89
imp 35374 89
imp 35368 35375
imp 35376 89
imp 748 35377
imp 35362 35378
all 35379
all 35380
imp 35381 89
imp 35358 35382
imp 35383 89
imp 35384 89
all 35385
imp 35386 89
imp 35387 89
all 35388
imp 35389 89
= 169 690
imp 35391 89
all 35392
imp 35393 89
imp 35394 9252
all 35395
all 35396
= 169 1725
imp 35398 89
all 35399
imp 35400 89
* 11987 112
s 35402
= 7 35403
imp 35404 89
all 35405
imp 35406 89
* 1 35403
+ 35408 5
= 127 35409
imp 35410 89
all 35411
imp 35412 89
imp 35413 89
imp 35407 35414
imp 35415 89
imp 807 35416
imp 35401 35417
all 35418
all 35419
imp 35420 89
imp 35397 35421
imp 35422 89
imp 35423 89
all 35424
imp 35425 89
imp 35426 89
all 35427
imp 35428 89
* 561 512
s 35430
= 7 35431
imp 35432 89
all 35433
imp 35434 89
* 1 35431
+ 35436 5
= 519 35437
imp 35438 89
all 35439
imp 35440 89
imp 35441 89
imp 35435 35442
imp 35443 89
imp 35444 89
all 35445
imp 699 89
all 35447
imp 35448 89
= 739 257
imp 35450 89
all 35451
imp 35452 89
imp 35453 89
imp 246 35454
imp 35455 89
imp 35456 89
all 35457
imp 35458 89
all 35459
spec 274 364 3976
spec 35460 127 35461
spec 35449 17 35462
= 169 739
imp 35464 89
all 35465
imp 35466 89
imp 35467 9270
all 35468
all 35469
= 169 2962
imp 35471 89
all 35472
imp 35473 89
+ 739 17
s 35475
* 35476 112
s 35477
= 7 35478
imp 35479 89
all 35480
imp 35481 89
* 1 35478
+ 35483 5
= 127 35484
imp 35485 89
all 35486
imp 35487 89
imp 35488 89
imp 35482 35489
imp 35490 89
imp 870 35491
imp 35474 35492
all 35493
all 35494
imp 35495 89
imp 35470 35496
imp 35497 89
imp 35498 89
all 35499
imp 35500 89
imp 35501 89
all 35502
imp 35503 89
+ 519 512
s 35505
* 35506 5
s 35507
= 665 35508
imp 35509 89
all 35510
imp 35511 89
* 1 35508
+ 35513 112
= 17 35514
imp 35515 89
all 35516
imp 35517 89
imp 35518 89
imp 35512 35519
imp 35520 89
+ 739 690
= 169 35522
imp 35523 89
all 35524
imp 35525 89
imp 35526 6320
all 35527
all 35528
imp 35529 89
imp 35521 35530
imp 35531 89
imp 35532 89
all 35533
imp 35534 89
imp 35535 89
all 35536
s 26477
* 35538 5
s 35539
= 665 35540
imp 35541 89
all 35542
imp 35543 89
* 1 35540
+ 35545 112
= 17 35546
imp 35547 89
all 35548
imp 35549 89
imp 35550 89
imp 35544 35551
imp 35552 89
+ 798 739
= 169 35554
imp 35555 89
all 35556
imp 35557 89
imp 35558 700
all 35559
all 35560
imp 35561 89
imp 35553 35562
imp 35563 89
imp 35564 89
all 35565
imp 35566 89
imp 35567 89
all 35568
imp 35569 89
imp 683 6468
all 35571
all 35572
imp 35573 89
imp 679 35574
imp 35575 89
imp 35576 89
all 35577
imp 35578 89
imp 35579 89
all 35580
imp 35581 89
all 35582
imp 9280 264
imp 683 35584
all 35585
all 35586
imp 35587 89
imp 679 35588
imp 35589 89
imp 35590 89
all 35591
imp 35592 89
imp 35593 89
all 35594
imp 35595 89
all 35596
all 35597
spec 715 17 3976
spec 35598 5 35599
spec 35583 18494 35600
spec 35570 1 35601
= 169 798
imp 35603 89
all 35604
imp 35605 89
imp 35606 9296
all 35607
all 35608
= 169 6472
imp 35610 89
all 35611
imp 35612 89
+ 798 17
s 35614
* 35615 112
s 35616
= 7 35617
imp 35618 89
all 35619
imp 35620 89
* 1 35617
+ 35622 5
= 127 35623
imp 35624 89
all 35625
imp 35626 89
imp 35627 89
imp 35621 35628
imp 35629 89
imp 1107 35630
imp 35613 35631
all 35632
all 35633
imp 35634 89
imp 35609 35635
imp 35636 89
imp 35637 89
all 35638
imp 35639 89
imp 35640 89
all 35641
imp 35642 89
= 169 861
imp 35644 89
all 35645
imp 35646 89
imp 35647 34058
all 35648
all 35649
= 169 6702
imp 35651 89
all 35652
imp 35653 89
+ 861 17
s 35655
* 35656 112
s 35657
= 7 35658
imp 35659 89
all 35660
imp 35661 89
* 1 35658
+ 35663 5
= 127 35664
imp 35665 89
all 35666
imp 35667 89
imp 35668 89
imp 35662 35669
imp 35670 89
imp 7807 35671
imp 35654 35672
all 35673
all 35674
imp 35675 89
imp 35650 35676
imp 35677 89
imp 35678 89
all 35679
imp 35680 89
imp 35681 89
all 35682
imp 35683 89
imp 8789 34189
imp 35606 35685
all 35686
all 35687
= 364 35623
imp 35689 89
all 35690
imp 35691 89
imp 35692 89
imp 35621 35693
imp 35694 89
imp 1107 35695
imp 35613 35696
all 35697
all 35698
imp 35699 89
imp 35688 35700
imp 35701 89
imp 35702 89
all 35703
imp 35704 89
spec 35682 5 3976
spec 35703 1 3976
= 665 35554
imp 35708 89
all 35709
imp 35710 89
* 222 519
s 35712
= 7 35713
imp 35714 89
all 35715
imp 35716 89
* 1 35713
+ 35718 5
= 690 35719
imp 35720 89
all 35721
imp 35722 89
imp 35723 89
imp 35717 35724
imp 35725 89
imp 35726 624
imp 35711 35727
+ 861 798
= 169 35729
imp 35730 89
all 35731
imp 35732 89
imp 35733 7059
all 35734
spec 35735 5 3976
spec 35728 1 35736
= 11805 35522
imp 35738 89
all 35739
imp 35740 89
= 665 798
imp 35742 89
all 35743
imp 35744 89
= 28553 5
imp 35746 89
all 35747
imp 35748 89
imp 35749 15942
imp 35745 35750
spec 34274 690 34275
spec 35751 26477 35752
mp 35467 35753 3976
= 26477 26477
spec 35739 519 3976
refl 26477
law 35757
mp 35755 35756 35758
intro 35759
mp 35741 35754 35760
mp 35526 35737 35761
* 222 1733
s 35763
= 7 35764
imp 35765 89
all 35766
imp 35767 89
* 1 35764
+ 35769 5
= 2050 35770
imp 35771 89
all 35772
imp 35773 89
imp 35774 89
imp 35768 35775
imp 35776 89
imp 35777 35726
imp 35745 35778
imp 35647 13387
all 35780
spec 35781 5 3976
spec 35779 1 35782
mp 35467 35783 3976
mp 7807 35784 3976
mp 528 35762 35785
intro 35786
intro 35787
gen 35788
gen 35789
mp 35470 3976 35790
= 5 519
imp 35792 89
* 35476 512
s 35794
= 7 35795
imp 35796 89
all 35797
imp 35798 89
* 1 35795
+ 35800 5
= 519 35801
imp 35802 89
all 35803
imp 35804 89
imp 35805 89
imp 35799 35806
imp 35807 89
+ 35476 1
= 35809 35522
imp 35810 89
all 35811
imp 35812 89
+ 798 112
s 35814
+ 35815 1
= 35816 35554
imp 35817 89
all 35818
imp 35819 89
* 35815 519
s 35821
= 7 35822
imp 35823 89
all 35824
imp 35825 89
* 1 35822
+ 35827 5
= 690 35828
imp 35829 89
all 35830
imp 35831 89
imp 35832 89
imp 35826 35833
imp 35834 89
* 35815 127
s 35836
= 7 35837
imp 35838 89
all 35839
imp 35840 89
* 1 35837
+ 35842 5
= 364 35843
imp 35844 89
all 35845
imp 35846 89
imp 35847 89
imp 35841 35848
imp 35849 89
imp 35835 35850
imp 35820 35851
spec 35735 30962 3976
spec 35852 1 35853
= 35816 5
imp 35855 89
all 35856
imp 35857 89
+ 519 690
= 1 35522
+ 1 739
= 11805 35861
spec 15 690 3976
spec 35862 519 35863
subst 35860 26477 35859 35864 35758
+ 739 798
= 7 35866
imp 35867 89
all 35868
imp 35869 89
+ 5 690
= 1 35475
spec 35862 5 35863
refl 30962
law 35874
subst 35872 30962 35871 35873 35875
= 11805 739
imp 35877 89
all 35878
imp 35879 89
= 665 739
imp 35881 89
all 35882
imp 35883 89
+ 112 798
s 35885
+ 35886 1
+ 739 5
= 35887 35888
imp 35889 89
all 35890
imp 35891 89
imp 35749 35892
imp 35884 35893
+ 798 5
= 722 35895
imp 35896 89
all 35897
imp 35898 89
imp 108 35899
imp 25872 35900
all 35901
= 1019 112
imp 35903 89
all 35904
imp 35905 89
= 18306 135
imp 35907 89
all 35908
imp 35909 89
imp 108 35910
imp 35906 35911
all 35912
all 35913
spec 731 5 3976
spec 35914 519 35915
spec 35902 690 35916
spec 35894 690 35917
mp 35394 35918 3976
spec 92 690 3976
mp 35880 35919 35920
subst 35870 35871 30962 35876 35921
subst 35858 35859 26477 35865 35922
mp 35813 35854 35923
imp 30414 35835
imp 35884 35925
* 35656 690
s 35927
= 7 35928
imp 35929 89
all 35930
imp 35931 89
* 1 35928
+ 35933 5
= 739 35934
imp 35935 89
all 35936
imp 35937 89
imp 35938 89
imp 35932 35939
imp 35940 89
imp 7807 35941
imp 35606 35942
all 35943
spec 35944 5 3976
spec 35926 1 35945
mp 35394 35946 3976
mp 870 35947 3976
mp 35808 35924 35948
intro 35949
= 25 690
imp 35951 89
all 35952
imp 35953 89
imp 24019 15942
imp 121 35955
spec 210 5 3976
spec 35956 519 35957
spec 30322 519 30323
mp 35474 35959 3976
mp 35954 35958 35960
mp 35793 35961 3976
mp 35394 35950 35962
mp 35491 3976 35963
intro 35964
s 35895
* 35966 127
s 35967
= 169 35968
imp 35969 89
all 35970
imp 35971 89
* 1 35968
+ 35973 17
= 364 35974
imp 35975 89
all 35976
imp 35977 89
imp 35978 89
imp 35972 35979
imp 35980 89
subst 17967 5 519 3976 17969
s 35554
* 35983 127
s 35984
= 7 35985
imp 35986 89
all 35987
imp 35988 89
* 1 35985
+ 35990 5
= 364 35991
imp 35992 89
all 35993
imp 35994 89
imp 35995 89
imp 35989 35996
imp 35997 89
* 2962 798
s 35999
= 7 36000
imp 36001 89
all 36002
imp 36003 89
* 1 36000
+ 36005 5
= 861 36006
imp 36007 89
all 36008
imp 36009 89
imp 36010 89
imp 36004 36011
imp 36012 89
= 1019 36000
imp 36014 89
all 36015
imp 36016 89
+ 36005 364
= 861 36018
imp 36019 89
all 36020
imp 36021 89
imp 36022 89
imp 36017 36023
imp 36024 89
* 6472 861
s 36026
= 1265 36027
imp 36028 89
all 36029
imp 36030 89
* 1 36027
+ 36032 512
= 1098 36033
imp 36034 89
all 36035
imp 36036 89
imp 36037 89
imp 36031 36038
imp 36039 89
= 7 36027
imp 36041 89
all 36042
imp 36043 89
+ 36032 5
= 1098 36045
imp 36046 89
all 36047
imp 36048 89
imp 36049 89
imp 36044 36050
imp 36051 89
imp 36052 26483
imp 36040 36053
* 6702 1098
s 36055
= 169 36056
imp 36057 89
all 36058
imp 36059 89
* 1 36056
+ 36061 17
= 1733 36062
imp 36063 89
all 36064
imp 36065 89
imp 36066 89
imp 36060 36067
imp 36068 89
= 7 36056
imp 36070 89
all 36071
imp 36072 89
+ 36061 5
= 1733 36074
imp 36075 89
all 36076
imp 36077 89
imp 36078 89
imp 36073 36079
imp 36080 89
imp 36081 104
imp 36069 36082
all 36083
= 169 35764
imp 36085 89
all 36086
imp 36087 89
+ 35769 17
= 2050 36089
imp 36090 89
all 36091
imp 36092 89
imp 36093 89
imp 36088 36094
imp 36095 89
imp 35777 104
imp 36096 36097
all 36098
all 36099
= 2528 462
imp 36101 89
all 36102
imp 36103 89
imp 36104 89
imp 460 36105
imp 36106 89
= 2528 617
imp 36108 89
all 36109
imp 36110 89
imp 36111 89
imp 616 36112
imp 36113 89
imp 36114 104
imp 36107 36115
all 36116
all 36117
all 36118
spec 630 798 3976
spec 36119 739 36120
spec 36100 519 36121
spec 36084 127 36122
spec 36054 1 36123
mp 36025 36124 3976
* 6 861
s 36126
= 169 36127
imp 36128 89
all 36129
imp 36130 89
* 1 36127
+ 36132 17
= 1098 36133
imp 36134 89
all 36135
imp 36136 89
imp 36137 89
imp 36131 36138
imp 36139 89
subst 36140 5 519 3976 3976
mp 36013 36125 36141
subst 35998 127 1 36142 3976
subst 35981 519 5 35982 36143
mp 35491 3976 36144
intro 36145
mp 35793 35965 36146
intro 36147
dne 36148
intro 36149
intro 36150
gen 36151
gen 36152
mp 35495 35791 36153
intro 36154
mp 35498 35707 36155
intro 36156
mp 35705 35706 36157
intro 36158
intro 36159
mp 35529 3976 3976
intro 36161
intro 36162
mp 35531 3976 36163
intro 36164
dne 36165
mp 35529 36160 36166
intro 36167
mp 35521 3976 3976
intro 36169
intro 36170
mp 35531 3976 36171
intro 36172
dne 36173
mp 35521 36168 36174
intro 36175
mp 35532 36176 3976
mp 35684 3976 36177
intro 36178
gen 36179
mp 35534 3976 36180
intro 36181
dne 36182
mp 35643 3976 36183
intro 36184
gen 36185
mp 35537 35602 36186
intro 36187
dne 36188
mp 35504 3976 36189
intro 36190
gen 36191
mp 35446 35463 36192
intro 36193
dne 36194
intro 36195
mp 832 3976 3976
intro 36197
intro 36198
mp 834 3976 36199
intro 36200
dne 36201
mp 832 36196 36202
intro 36203
mp 811 3976 3976
intro 36205
intro 36206
mp 834 3976 36207
intro 36208
dne 36209
mp 811 36204 36210
intro 36211
mp 835 36212 3976
mp 35429 3976 36213
intro 36214
gen 36215
mp 837 3976 36216
intro 36217
dne 36218
mp 35390 3976 36219
intro 36220
gen 36221
mp 840 3976 36222
intro 36223
dne 36224
intro 36225
gen 36226
mp 35220 35355 36227
gen 36228
gen 36229
gen 36230
gen 36231
gen 36232
mp 847 35202 36233
intro 36234
+ 222 5
+ 36236 1
= 36237 18
imp 36238 89
all 36239
imp 36240 89
+ 561 5
+ 36242 1
= 36243 135
imp 36244 89
all 36245
imp 36246 89
imp 36247 720
+ 563 5
+ 36249 1
= 36250 18
imp 36251 89
all 36252
imp 36253 89
imp 36254 18912
all 36255
spec 166 168 3976
spec 36256 5 36257
spec 36248 1 36258
= 36237 778
imp 36260 89
all 36261
imp 36262 89
+ 561 17
+ 36264 1
= 36265 721
imp 36266 89
all 36267
imp 36268 89
= 36265 5
imp 36270 89
all 36271
imp 36272 89
imp 18205 36273
imp 36269 36274
+ 563 112
+ 36276 1
= 36277 17
imp 36278 89
all 36279
imp 36280 89
= 36277 5
imp 36282 89
all 36283
imp 36284 89
imp 108 36285
imp 36281 36286
all 36287
s 25
spec 125 169 3976
spec 36288 36289 36290
spec 36275 8 36291
= 169 36289
= 36236 1
imp 36294 36273
spec 110 169 3976
spec 36295 36289 36296
= 665 18331
spec 11 17 3976
spec 36298 1 36299
mp 36293 36297 36300
mp 36263 36292 36301
mp 783 36302 3976
mp 36241 36259 36303
intro 36304
gen 36305
gen 36306
gen 36307
mp 791 36235 36308
intro 36309
imp 204 89
spec 559 1 3976
spec 558 5 36312
mp 36311 36313 3976
mp 186 3976 36314
intro 36315
dne 36316
intro 36317
gen 36318
gen 36319
mp 777 36310 36320
intro 36321
imp 35726 89
all 36323
imp 748 89
all 36325
imp 36326 89
= 798 257
imp 36328 89
all 36329
imp 36330 89
imp 36331 89
imp 246 36332
imp 36333 89
imp 36334 89
all 36335
imp 36336 89
all 36337
spec 274 512 3976
spec 36338 364 36339
spec 36327 5 36340
= 169 35713
imp 36342 89
all 36343
imp 36344 89
+ 35718 17
= 690 36346
imp 36347 89
all 36348
imp 36349 89
imp 36350 89
imp 36345 36351
imp 36352 89
* 561 690
s 36354
= 7 36355
imp 36356 89
all 36357
imp 36358 89
* 1 36355
+ 36360 5
= 739 36361
imp 36362 89
all 36363
imp 36364 89
imp 36365 89
imp 36359 36366
imp 36367 89
= 169 384
imp 36369 89
all 36370
imp 36371 89
* 1 384
+ 36373 17
= 512 36374
imp 36375 89
all 36376
imp 36377 89
imp 36378 89
imp 36372 36379
imp 36380 89
= 7 384
imp 36382 89
all 36383
imp 36384 89
+ 36373 5
= 512 36386
imp 36387 89
all 36388
imp 36389 89
imp 36390 89
imp 36385 36391
imp 36392 89
= 169 35431
imp 36394 89
all 36395
imp 36396 89
+ 35436 17
= 519 36398
imp 36399 89
all 36400
imp 36401 89
imp 36402 89
imp 36397 36403
imp 36404 89
imp 35444 104
imp 36405 36406
* 563 519
s 36408
= 169 36409
imp 36410 89
all 36411
imp 36412 89
* 1 36409
+ 36414 17
= 690 36415
imp 36416 89
all 36417
imp 36418 89
imp 36419 89
imp 36413 36420
imp 36421 89
= 7 36409
imp 36423 89
all 36424
imp 36425 89
+ 36414 5
= 690 36427
imp 36428 89
all 36429
imp 36430 89
imp 36431 89
imp 36426 36432
imp 36433 89
imp 36434 104
imp 36422 36435
all 36436
= 169 34296
imp 36438 89
all 36439
imp 36440 89
+ 34301 17
= 739 36442
imp 36443 89
all 36444
imp 36445 89
imp 36446 89
imp 36441 36447
imp 36448 89
imp 34309 104
imp 36449 36450
all 36451
all 36452
= 798 462
imp 36454 89
all 36455
imp 36456 89
imp 36457 89
imp 460 36458
imp 36459 89
= 798 617
imp 36461 89
all 36462
imp 36463 89
imp 36464 89
imp 616 36465
imp 36466 89
imp 36467 104
imp 36460 36468
all 36469
all 36470
all 36471
spec 630 364 3976
spec 36472 127 36473
spec 36453 17 36474
spec 36437 1 36475
spec 36407 5 36476
imp 36368 35444
imp 878 36478
imp 683 2775
all 36480
spec 36481 17 3976
spec 36479 1 36482
mp 3748 36483 3976
mp 35726 36484 3976
mp 36393 36477 36485
mp 36381 36486 3976
subst 36368 1 5 36487 3976
mp 36353 3976 36488
intro 36489
gen 36490
mp 36324 36341 36491
intro 36492
dne 36493
intro 36494
intro 36495
intro 36496
gen 36497
gen 36498
gen 36499
gen 36500
gen 36501
gen 36502
gen 36503
mp 773 36322 36504
intro 36505
= 36265 135
imp 36507 89
all 36508
imp 36509 89
= 722 36264
imp 36511 89
all 36512
imp 36513 89
s 32465
+ 36515 1
= 36516 36276
imp 36517 89
all 36518
imp 36519 89
= 36516 5
imp 36521 89
all 36522
imp 36523 89
imp 36285 36524
imp 36520 36525
s 1180
+ 36527 1
= 36528 17
imp 36529 89
all 36530
imp 36531 89
= 36528 5
imp 36533 89
all 36534
imp 36535 89
imp 108 36536
imp 36532 36537
all 36538
spec 125 778 3976
spec 36539 36236 36540
spec 36526 25 36541
= 778 36236
= 721 1
imp 36544 36524
spec 110 778 3976
spec 36545 36236 36546
= 1 36264
= 562 18785
spec 11 112 3976
spec 36549 5 36550
refl 36236
law 36552
subst 36548 36236 778 36551 36553
mp 36543 36547 36554
mp 36514 36542 36555
= 36277 18286
imp 36557 89
all 36558
imp 36559 89
imp 121 36560
imp 19777 36561
= 1265 364
imp 36563 89
all 36564
imp 36565 89
+ 1264 17
+ 36567 1
= 36568 475
imp 36569 89
all 36570
imp 36571 89
imp 108 36572
imp 36566 36573
all 36574
= 1726 112
imp 36576 89
all 36577
imp 36578 89
+ 1725 17
+ 36580 1
= 36581 135
imp 36582 89
all 36583
imp 36584 89
imp 108 36585
imp 36579 36586
all 36587
all 36588
spec 144 222 3976
spec 36589 17 36590
spec 36575 5 36591
spec 36562 1 36592
mp 720 36593 3976
mp 108 36594 3976
mp 36510 36556 36595
intro 36596
intro 36597
gen 36598
gen 36599
gen 36600
gen 36601
mp 732 36506 36602
intro 36603
imp 363 322
imp 283 36605
all 36606
+ 18300 1
= 36608 5
imp 36609 89
all 36610
imp 36611 89
imp 36612 89
imp 36607 36613
imp 36614 89
imp 36615 89
imp 283 36616
imp 36617 89
imp 36618 89
all 36619
+ 512 112
+ 36621 1
= 36622 5
imp 36623 89
all 36624
imp 36625 89
imp 36626 89
imp 325 36627
imp 36628 89
imp 36629 89
imp 283 36630
imp 36631 89
imp 36632 89
all 36633
imp 36634 89
spec 335 113 3976
spec 36635 5 36636
* 563 5
s 36638
= 562 36639
imp 36640 89
all 36641
imp 36642 89
* 1 36639
+ 36644 127
= 17 36645
imp 36646 89
all 36647
imp 36648 89
imp 36649 89
imp 36643 36650
imp 36651 89
imp 25761 6468
all 36653
all 36654
imp 36655 89
imp 36652 36656
imp 36657 89
imp 36658 89
all 36659
imp 36660 89
imp 36661 89
all 36662
imp 36663 89
imp 699 650
imp 683 36665
all 36666
all 36667
imp 36668 89
all 36669
imp 24659 322
imp 283 36671
all 36672
imp 748 650
imp 25761 36674
all 36675
all 36676
imp 36677 89
all 36678
imp 36679 89
imp 23030 36680
imp 36673 36681
imp 283 36682
= 22369 5
imp 36684 89
all 36685
imp 36686 89
imp 807 650
imp 511 36688
all 36689
all 36690
imp 36691 89
all 36692
imp 36693 89
imp 36687 36694
imp 325 36695
imp 283 36696
all 36697
= 861 521
imp 36699 89
all 36700
imp 36701 89
imp 36702 89
imp 518 36703
imp 36704 89
imp 36705 650
imp 511 36706
all 36707
all 36708
imp 36709 89
all 36710
imp 36711 89
imp 29790 36712
imp 325 36713
imp 283 36714
all 36715
all 36716
spec 663 127 3976
spec 36717 112 36718
spec 36698 17 36719
spec 36683 1 36720
mp 283 36721 3976
mp 36607 36722 3976
= 11832 18300
imp 36724 89
all 36725
imp 36726 89
= 11901 36621
imp 36728 89
all 36729
imp 36730 89
imp 36626 23030
imp 36731 36732
= 22369 17
imp 36734 89
all 36735
imp 36736 89
imp 108 36687
imp 36737 36738
all 36739
spec 125 127 3976
spec 36740 18286 36741
spec 36733 1 36742
= 18286 18286
spec 36725 5 3976
refl 18286
law 36746
mp 36744 36745 36747
intro 36748
mp 36727 36743 36749
mp 36612 36750 3976
mp 23020 36723 36751
* 1264 5
s 36753
= 1019 36754
imp 36755 89
all 36756
imp 36757 89
* 1 36754
+ 36759 364
= 17 36760
imp 36761 89
all 36762
imp 36763 89
imp 36764 89
imp 36758 36765
imp 36766 89
imp 35394 808
all 36768
all 36769
imp 36770 89
imp 36767 36771
imp 36772 89
imp 36773 89
all 36774
imp 36775 89
imp 36776 89
all 36777
imp 36778 89
* 563 112
s 36780
= 562 36781
imp 36782 89
all 36783
imp 36784 89
* 1 36781
+ 36786 127
= 5 36787
imp 36788 89
all 36789
imp 36790 89
imp 36791 89
imp 36785 36792
imp 36793 89
= 127 2389
imp 36795 89
all 36796
imp 36797 89
imp 36798 89
imp 2387 36799
imp 36800 89
= 112 2389
imp 36802 89
all 36803
imp 36804 89
imp 36805 89
imp 2387 36806
imp 36807 89
imp 36801 36808
imp 25761 36809
all 36810
all 36811
imp 36812 89
imp 36794 36813
imp 36814 89
imp 36815 89
all 36816
imp 24659 416
imp 283 36818
all 36819
imp 24902 497
imp 283 36821
all 36822
* 1264 127
s 36824
= 169 36825
imp 36826 89
all 36827
imp 36828 89
* 1 36825
+ 36830 17
= 5 36831
imp 36832 89
all 36833
imp 36834 89
imp 36835 89
imp 36829 36836
imp 36837 89
= 364 521
imp 36839 89
all 36840
imp 36841 89
imp 36842 89
imp 518 36843
imp 36844 89
imp 36845 535
imp 35394 36846
all 36847
all 36848
imp 36849 89
imp 36838 36850
imp 36851 89
imp 36852 89
all 36853
imp 36854 89
imp 318 36855
imp 36823 36856
imp 493 36857
imp 318 368
imp 283 36859
all 36860
= 5 36374
imp 36862 89
all 36863
imp 36864 89
imp 36865 89
imp 36372 36866
imp 36867 89
= 512 692
imp 36869 89
all 36870
imp 36871 89
imp 36872 89
imp 689 36873
imp 36874 89
= 112 692
imp 36876 89
all 36877
imp 36878 89
imp 36879 89
imp 689 36880
imp 36881 89
imp 36875 36882
imp 511 36883
all 36884
all 36885
imp 36886 89
imp 36868 36887
imp 36888 89
imp 36889 89
all 36890
imp 36891 89
imp 363 36892
imp 36861 36893
imp 359 36894
all 36895
spec 551 1 3976
spec 550 5 36897
spec 36896 112 36898
spec 36858 17 36899
mp 279 36900 3976
mp 36820 36901 3976
= 36622 17
imp 36903 89
all 36904
imp 36905 89
= 113 36621
imp 36907 89
all 36908
imp 36909 89
= 128 11788
imp 36911 89
all 36912
imp 36913 89
+ 11788 1
= 36915 5
imp 36916 89
all 36917
imp 36918 89
imp 36919 635
imp 36914 36920
= 11832 17
imp 36922 89
all 36923
imp 36924 89
imp 108 23020
imp 36925 36926
all 36927
spec 125 17 3976
spec 36928 18300 36929
spec 36921 5 36930
+ 17 364
= 36932 18300
spec 36908 364 3976
spec 18566 364 18567
mp 36933 36934 36935
intro 36936
mp 36910 36931 36937
mp 36906 36938 3976
mp 117 36902 36939
* 1725 5
s 36941
= 1265 36942
imp 36943 89
all 36944
imp 36945 89
* 1 36942
+ 36947 512
= 17 36948
imp 36949 89
all 36950
imp 36951 89
imp 36952 89
imp 36946 36953
imp 36954 89
imp 35467 6616
all 36956
all 36957
imp 36958 89
imp 36955 36959
imp 36960 89
imp 36961 89
all 36962
imp 36963 89
imp 36964 89
all 36965
imp 36966 89
spec 36965 1 3976
imp 748 36808
imp 25761 36969
all 36970
all 36971
imp 36972 89
imp 36794 36973
imp 36974 89
spec 36774 17 3976
mp 36794 3976 3976
= 364 34240
imp 36978 89
all 36979
imp 36980 89
imp 36981 89
imp 34238 36982
imp 36983 89
= 127 34240
imp 36985 89
all 36986
imp 36987 89
imp 36988 89
imp 34238 36989
imp 36990 89
imp 36984 36991
imp 19042 36992
= 364 692
imp 36994 89
all 36995
imp 36996 89
imp 36997 89
imp 689 36998
imp 36999 89
imp 36875 37000
imp 35467 37001
all 37002
spec 37003 5 3976
spec 36993 1 37004
mp 25761 37005 3976
* 222 739
s 37007
= 7 37008
imp 37009 89
all 37010
imp 37011 89
* 1 37008
+ 37013 5
= 798 37014
imp 37015 89
all 37016
imp 37017 89
imp 37018 89
imp 37012 37019
imp 37020 89
imp 37021 36984
imp 19042 37022
imp 870 36875
imp 35467 37024
all 37025
spec 37026 5 3976
spec 37023 1 37027
mp 25761 37028 3976
mp 748 37029 3976
mp 36801 37006 37030
intro 37031
intro 37032
gen 37033
gen 37034
mp 36972 36977 37035
intro 37036
mp 36975 36976 37037
intro 37038
mp 36776 36968 37039
intro 37040
intro 37041
mp 36812 3976 3976
intro 37043
intro 37044
mp 36814 3976 37045
intro 37046
dne 37047
mp 36812 37042 37048
intro 37049
intro 36977
intro 37051
mp 36814 3976 37052
intro 37053
dne 37054
mp 36794 37050 37055
intro 37056
mp 36815 37057 3976
mp 36967 3976 37058
intro 37059
gen 37060
mp 36817 36940 37061
intro 37062
dne 37063
mp 36779 3976 37064
intro 37065
gen 37066
mp 36670 36752 37067
intro 37068
dne 37069
intro 37070
mp 36612 3976 3976
intro 37072
intro 37073
mp 36614 3976 37074
intro 37075
dne 37076
mp 36612 37071 37077
intro 37078
mp 36607 3976 3976
intro 37080
intro 37081
mp 36614 3976 37082
intro 37083
dne 37084
mp 36607 37079 37085
intro 37086
mp 36615 3976 3976
intro 37088
intro 37089
mp 36617 3976 37090
intro 37091
dne 37092
mp 36615 37087 37093
intro 37094
mp 283 3976 3976
intro 37096
intro 37097
mp 36617 3976 37098
intro 37099
dne 37100
mp 283 37095 37101
intro 37102
mp 36618 37103 3976
mp 36664 3976 37104
intro 37105
gen 37106
mp 36620 36637 37107
intro 37108
dne 37109
gen 37110
gen 37111
gen 37112
gen 37113
mp 716 36604 37114
intro 37115
imp 699 36808
imp 16931 37117
all 37118
all 37119
imp 37120 89
all 37121
imp 37122 89
imp 318 37123
all 37124
= 25 17
imp 37126 89
all 37127
imp 37128 89
spec 37124 5 3976
spec 92 5 3976
mp 37129 37130 37131
intro 37132
imp 16556 37117
all 37134
all 37135
imp 37136 89
all 37137
imp 37138 89
imp 423 37139
imp 37124 37140
all 37141
imp 35227 651
all 37143
all 37144
imp 37145 89
all 37146
imp 37147 89
imp 35334 37148
ind 37124
= 0 257
imp 37151 89
all 37152
imp 37153 89
imp 37154 89
imp 246 37155
imp 37156 89
imp 2396 37157
imp 35227 37158
all 37159
all 37160
spec 37146 0 3976
mp 37161 37162 35348
intro 37163
intro 37164
mp 37149 37150 37165
mp 318 3976 3976
imp 748 535
imp 35206 37168
all 37169
all 37170
imp 37171 89
all 37172
imp 37173 89
imp 34247 89
all 37175
spec 35449 5 35462
imp 807 36882
imp 35362 37178
all 37179
all 37180
imp 37181 89
all 37182
imp 37183 89
* 561 364
s 37185
= 169 37186
imp 37187 89
all 37188
imp 37189 89
* 1 37186
+ 37191 17
= 5 37192
imp 37193 89
all 37194
imp 37195 89
imp 37196 89
imp 37190 37197
imp 37198 89
imp 37000 36882
imp 683 37200
all 37201
all 37202
imp 37203 89
imp 37199 37204
imp 37205 89
imp 37206 89
all 37207
= 216 364
imp 37209 89
all 37210
imp 37211 89
= 59 512
imp 37213 89
all 37214
imp 37215 89
imp 24659 37216
imp 283 37217
all 37218
* 563 512
s 37220
= 169 37221
imp 37222 89
all 37223
imp 37224 89
* 1 37221
+ 37226 17
= 5 37227
imp 37228 89
all 37229
imp 37230 89
imp 37231 89
imp 37225 37232
imp 37233 89
= 512 741
imp 37235 89
all 37236
imp 37237 89
imp 37238 89
imp 738 37239
imp 37240 89
= 112 741
imp 37242 89
all 37243
imp 37244 89
imp 37245 89
imp 738 37246
imp 37247 89
imp 37241 37248
imp 25761 37249
all 37250
all 37251
imp 37252 89
imp 37234 37253
imp 37254 89
imp 37255 89
all 37256
imp 37257 89
imp 24659 37258
imp 37219 37259
imp 37212 37260
= 216 512
imp 37262 89
all 37263
imp 37264 89
= 59 519
imp 37266 89
all 37267
imp 37268 89
imp 318 37269
imp 283 37270
all 37271
= 5 36346
imp 37273 89
all 37274
imp 37275 89
imp 37276 89
imp 36345 37277
imp 37278 89
= 519 800
imp 37280 89
all 37281
imp 37282 89
imp 37283 89
imp 797 37284
imp 37285 89
= 112 800
imp 37287 89
all 37288
imp 37289 89
imp 37290 89
imp 797 37291
imp 37292 89
imp 37286 37293
imp 511 37294
all 37295
all 37296
imp 37297 89
imp 37279 37298
imp 37299 89
imp 37300 89
all 37301
imp 37302 89
imp 24902 37303
imp 37272 37304
imp 37265 37305
all 37306
= 690 521
imp 37308 89
all 37309
imp 37310 89
imp 37311 89
imp 518 37312
imp 37313 89
imp 37314 535
imp 511 37315
all 37316
all 37317
imp 37318 89
imp 507 37319
imp 37320 89
imp 37321 89
all 37322
imp 37323 89
imp 318 37324
imp 500 37325
imp 493 37326
all 37327
all 37328
spec 551 5 3976
spec 37329 112 37330
spec 37307 17 37331
spec 37261 1 37332
mp 359 37333 3976
= 8 519
imp 37335 89
all 37336
imp 37337 89
imp 37338 37216
imp 283 37339
spec 37340 1 3976
mp 283 37341 3976
= 25 364
imp 37343 89
all 37344
imp 37345 89
imp 23020 108
imp 37346 37347
spec 124 112 19071
spec 37348 364 37349
mp 363 37350 3976
mp 26501 37351 3976
mp 24902 37342 37352
intro 37353
intro 37354
gen 37355
mp 371 37334 37356
= 22369 127
imp 37358 89
all 37359
imp 37360 89
imp 29790 108
imp 35954 37362
spec 124 512 19071
spec 37363 112 37364
* 561 519
s 37366
= 7 37367
imp 37368 89
all 37369
imp 37370 89
* 1 37367
+ 37372 5
= 690 37373
imp 37374 89
all 37375
imp 37376 89
imp 37377 89
imp 37371 37378
imp 37379 89
= 8 690
imp 37381 89
all 37382
imp 37383 89
imp 37380 37384
= 8 739
imp 37386 89
all 37387
imp 37388 89
imp 748 37389
all 37390
= 8 798
imp 37392 89
all 37393
imp 37394 89
imp 36334 37395
all 37396
all 37397
spec 556 512 3976
spec 37398 364 37399
spec 37391 17 37400
spec 37385 1 37401
mp 34247 37402 3976
mp 37338 37365 37403
mp 37361 37404 3976
mp 363 37357 37405
imp 870 37248
imp 35401 37407
all 37408
all 37409
imp 37410 89
all 37411
imp 37412 89
spec 37411 1 3976
imp 23586 89
= 512 34302
imp 37416 89
all 37417
imp 37418 89
imp 37419 89
imp 34300 37420
imp 37421 89
= 127 34302
imp 37423 89
all 37424
imp 37425 89
imp 37426 89
imp 34300 37427
imp 37428 89
imp 37422 37429
imp 29801 37430
= 364 800
imp 37432 89
all 37433
imp 37434 89
imp 37435 89
imp 797 37436
imp 37437 89
imp 37286 37438
imp 35394 37439
all 37440
spec 37441 5 3976
spec 37431 1 37442
mp 683 37443 3976
* 222 798
s 37445
= 7 37446
imp 37447 89
all 37448
imp 37449 89
* 1 37446
+ 37451 5
= 861 37452
imp 37453 89
all 37454
imp 37455 89
imp 37456 89
imp 37450 37457
imp 37458 89
imp 37459 37422
imp 29801 37460
imp 1107 37286
imp 35394 37462
all 37463
spec 37464 5 3976
spec 37461 1 37465
mp 683 37466 3976
mp 807 37467 3976
mp 37000 37444 37468
intro 37469
= 25 512
imp 37471 89
all 37472
imp 37473 89
spec 35956 364 35957
spec 30322 364 30323
mp 35362 37476 3976
mp 37474 37475 37477
mp 37415 37478 3976
mp 683 37470 37479
mp 36882 3976 37480
intro 37481
= 127 33303
imp 37483 89
all 37484
imp 37485 89
imp 37486 89
imp 33302 37487
imp 37488 89
* 1264 739
s 37490
= 7 37491
imp 37492 89
all 37493
imp 37494 89
* 1 37491
+ 37496 5
= 798 37497
imp 37498 89
all 37499
imp 37500 89
imp 37501 89
imp 37495 37502
imp 37503 89
* 1725 690
s 37505
= 7 37506
imp 37507 89
all 37508
imp 37509 89
* 1 37506
+ 37511 5
= 127 37512
imp 37513 89
all 37514
imp 37515 89
imp 37516 89
imp 37510 37517
imp 37518 89
= 562 37491
imp 37520 89
all 37521
imp 37522 89
+ 37496 127
= 798 37524
imp 37525 89
all 37526
imp 37527 89
imp 37528 89
imp 37523 37529
imp 37530 89
* 1725 798
s 37532
= 1019 37533
imp 37534 89
all 37535
imp 37536 89
* 1 37533
+ 37538 364
= 861 37539
imp 37540 89
all 37541
imp 37542 89
imp 37543 89
imp 37537 37544
imp 37545 89
= 7 37533
imp 37547 89
all 37548
imp 37549 89
+ 37538 5
= 861 37551
imp 37552 89
all 37553
imp 37554 89
imp 37555 89
imp 37550 37556
imp 37557 89
imp 37558 17894
imp 37546 37559
* 2962 861
s 37561
= 169 37562
imp 37563 89
all 37564
imp 37565 89
* 1 37562
+ 37567 17
= 1098 37568
imp 37569 89
all 37570
imp 37571 89
imp 37572 89
imp 37566 37573
imp 37574 89
= 7 37562
imp 37576 89
all 37577
imp 37578 89
+ 37567 5
= 1098 37580
imp 37581 89
all 37582
imp 37583 89
imp 37584 89
imp 37579 37585
imp 37586 89
imp 37587 104
imp 37575 37588
all 37589
* 222 1098
s 37591
= 169 37592
imp 37593 89
all 37594
imp 37595 89
* 1 37592
+ 37597 17
= 1733 37598
imp 37599 89
all 37600
imp 37601 89
imp 37602 89
imp 37596 37603
imp 37604 89
= 7 37592
imp 37606 89
all 37607
imp 37608 89
+ 37597 5
= 1733 37610
imp 37611 89
all 37612
imp 37613 89
imp 37614 89
imp 37609 37615
imp 37616 89
imp 37617 104
imp 37605 37618
all 37619
all 37620
= 2050 462
imp 37622 89
all 37623
imp 37624 89
imp 37625 89
imp 460 37626
imp 37627 89
= 2050 617
imp 37629 89
all 37630
imp 37631 89
imp 37632 89
imp 616 37633
imp 37634 89
imp 37635 104
imp 37628 37636
all 37637
all 37638
all 37639
spec 630 739 3976
spec 37640 690 37641
spec 37621 364 37642
spec 37590 112 37643
spec 37560 1 37644
mp 37531 37645 3976
mp 37504 37646 3976
subst 37519 112 1 37647 3976
intro 37648
* 6 798
s 37650
= 169 37651
imp 37652 89
all 37653
imp 37654 89
* 1 37651
+ 37656 17
= 861 37657
imp 37658 89
all 37659
imp 37660 89
imp 37661 89
imp 37655 37662
imp 37663 89
= 1 512
refl 364
law 37666
subst 37665 364 5 23665 37667
subst 37664 5 364 37668 3976
mp 37504 37649 37669
subst 37489 364 5 23665 37670
mp 36882 3976 37671
intro 37672
mp 37415 37482 37673
intro 37674
dne 37675
intro 37676
intro 37677
gen 37678
gen 37679
mp 37181 37414 37680
intro 37681
intro 37682
mp 37203 3976 3976
intro 37684
intro 37685
mp 37205 3976 37686
intro 37687
dne 37688
mp 37203 37683 37689
intro 37690
mp 37199 3976 3976
intro 37692
intro 37693
mp 37205 3976 37694
intro 37695
dne 37696
mp 37199 37691 37697
intro 37698
mp 37206 37699 3976
mp 37413 3976 37700
intro 37701
gen 37702
mp 37208 37406 37703
intro 37704
dne 37705
mp 37184 3976 37706
intro 37707
gen 37708
mp 37176 37177 37709
intro 37710
dne 37711
mp 37174 3976 37712
intro 37713
gen 37714
mp 37122 37167 37715
intro 37716
dne 37717
intro 37718
spec 19070 17 19072
mp 102 37720 19074
mp 423 37721 3976
mp 318 37719 37722
intro 37723
intro 37724
gen 37725
mp 37142 37166 37726
mp 37125 37133 37727
intro 37728
intro 37729
intro 37730
gen 37731
gen 37732
gen 37733
gen 37734
mp 664 37116 37735
intro 37736
+ 470 5
= 37738 364
imp 37739 89
all 37740
imp 37741 89
imp 37742 89
imp 616 37743
imp 37744 89
+ 470 17
= 37746 364
imp 37747 89
all 37748
imp 37749 89
imp 37750 89
imp 460 37751
imp 37752 89
= 665 37186
imp 37754 89
all 37755
imp 37756 89
* 37186 1
+ 37758 112
= 37759 512
imp 37760 89
all 37761
imp 37762 89
imp 37763 89
imp 37757 37764
imp 37765 89
= 7 37186
imp 37767 89
all 37768
imp 37769 89
+ 37758 5
= 37771 512
imp 37772 89
all 37773
imp 37774 89
imp 37775 89
imp 37770 37776
imp 37777 89
imp 37778 17505
imp 37766 37779
* 37221 1
+ 37781 17
= 37782 519
imp 37783 89
all 37784
imp 37785 89
imp 37786 89
imp 37225 37787
imp 37788 89
= 7 37221
imp 37790 89
all 37791
imp 37792 89
+ 37781 5
= 37794 519
imp 37795 89
all 37796
imp 37797 89
imp 37798 89
imp 37793 37799
imp 37800 89
imp 37801 104
imp 37789 37802
all 37803
= 587 690
imp 37805 89
all 37806
imp 37807 89
imp 37808 89
imp 586 37809
imp 37810 89
= 228 690
imp 37812 89
all 37813
imp 37814 89
imp 37815 89
imp 226 37816
imp 37817 89
imp 37818 104
imp 37811 37819
all 37820
all 37821
spec 606 127 3976
spec 37822 241 37823
spec 37804 5 37824
spec 37780 1 37825
+ 37191 5
= 512 37827
imp 37828 89
all 37829
imp 37830 89
imp 37831 89
imp 37770 37832
imp 37833 89
imp 37834 37778
* 514 1
+ 37836 5
= 37837 519
imp 37838 89
all 37839
imp 37840 89
imp 37841 89
imp 518 37842
imp 37843 89
imp 528 37844
all 37845
= 248 690
imp 37847 89
all 37848
imp 37849 89
imp 37850 89
imp 246 37851
imp 37852 89
imp 35263 37853
all 37854
all 37855
spec 611 127 3976
spec 37856 112 37857
spec 37846 17 37858
spec 37835 5 37859
mp 469 37860 3976
mp 37753 37826 37861
spec 37835 1 37859
mp 624 37863 3976
mp 37745 37862 37864
intro 37865
intro 37866
gen 37867
gen 37868
gen 37869
gen 37870
gen 37871
mp 631 37737 37872
intro 37873
mp 246 3976 3976
intro 37875
intro 37876
mp 263 3976 37877
intro 37878
dne 37879
mp 246 3976 37880
mp 261 3976 3976
intro 37882
intro 37883
mp 263 3976 37884
intro 37885
dne 37886
spec 37748 1 3976
* 428 5
+ 37889 17
= 37890 1
= 1 364
refl 127
law 37893
subst 37892 127 257 3976 37894
= 37890 42
= 470 461
spec 66 242 3976
spec 37897 1 37898
refl 248
law 37900
subst 37896 247 256 37899 37901
subst 37891 257 127 37895 37902
mp 249 37888 37903
intro 37904
mp 37750 3976 37905
intro 37906
gen 37907
mp 260 37887 37908
intro 37909
dne 37910
mp 252 37881 37911
intro 37912
intro 37913
gen 37914
gen 37915
gen 37916
gen 37917
mp 612 37874 37918
intro 37919
imp 573 89
all 37921
+ 568 17
= 569 37923
= 18443 18507
= 127 112
imp 37925 37926
= 11833 13
imp 37928 24224
all 37929
spec 46 112 3976
spec 37930 17 37931
spec 37927 568 37932
* 563 17
+ 37934 127
= 37935 1
* 563 1
+ 37937 112
+ 37934 112
= 37938 37939
+ 36638 112
= 37941 512
+ 37937 127
= 37943 512
imp 37944 204
imp 37942 37945
imp 15558 37946
= 1019 1725
imp 37948 89
all 37949
imp 37950 89
+ 36753 127
= 37952 519
* 1264 1
+ 37954 364
= 37955 519
imp 37956 204
imp 37953 37957
imp 37951 37958
all 37959
= 1265 2962
imp 37961 89
all 37962
imp 37963 89
+ 36941 364
= 37965 690
* 1725 1
+ 37967 17
= 37968 690
imp 37969 204
imp 37966 37970
imp 37964 37971
all 37972
all 37973
* 2962 5
+ 37975 112
= 37976 739
* 2962 1
+ 37978 17
= 37979 739
imp 37980 204
imp 37977 37981
imp 7066 37982
all 37983
all 37984
all 37985
= 569 798
= 572 798
imp 37988 204
imp 37987 37989
imp 567 37990
all 37991
all 37992
all 37993
all 37994
spec 581 364 3976
spec 37995 127 37996
spec 37986 17 37997
spec 37974 112 37998
spec 37960 1 37999
spec 37947 5 38000
mp 16643 38001 3976
mp 573 38002 3976
mp 570 38003 3976
mp 108 30317 38004
= 1019 1264
imp 38006 89
all 38007
imp 38008 89
= 37935 512
= 37938 512
imp 38011 318
imp 38010 38012
imp 38009 38013
= 1265 1725
imp 38015 89
all 38016
imp 38017 89
+ 36753 364
= 38019 519
+ 37954 127
= 38021 519
imp 38022 204
imp 38020 38023
imp 38018 38024
all 38025
= 1726 2962
imp 38027 89
all 38028
imp 38029 89
+ 36941 512
= 38031 690
imp 38032 37970
imp 38030 38033
all 38034
all 38035
spec 37986 112 37997
spec 38036 17 38037
spec 38026 5 38038
spec 38014 1 38039
mp 567 38040 3976
mp 570 38041 3976
mp 573 38042 3976
mp 204 38005 38043
subst 17967 5 1 38044 17969
subst 17506 1 5 38045 17526
refl 37923
law 38047
subst 37940 5 1 38046 38048
= 1 37941
refl 572
law 38051
subst 38050 572 364 3976 38052
subst 30358 572 37923 38049 38053
subst 37936 364 37923 38054 3976
mp 37924 37933 38055
mp 17828 3976 38056
intro 38057
gen 38058
mp 37922 3976 38059
intro 38060
dne 38061
mp 37 3976 38062
intro 38063
gen 38064
mp 590 3976 38065
intro 38066
dne 38067
intro 38068
mp 598 3976 3976
intro 38070
intro 38071
mp 600 3976 38072
intro 38073
dne 38074
mp 598 38069 38075
intro 38076
mp 226 3976 3976
intro 38078
intro 38079
mp 600 3976 38080
intro 38081
dne 38082
mp 226 38077 38083
intro 38084
mp 601 38085 3976
intro 38086
mp 591 3976 3976
intro 38088
intro 38089
mp 593 3976 38090
intro 38091
dne 38092
mp 591 38087 38093
intro 38094
mp 586 3976 3976
intro 38096
intro 38097
mp 593 3976 38098
intro 38099
dne 38100
mp 586 38095 38101
intro 38102
mp 594 38103 3976
intro 38104
intro 38105
gen 38106
gen 38107
gen 38108
gen 38109
mp 607 37920 38110
intro 38111
s 37935
+ 38113 1
= 38114 37935
imp 38115 89
all 38116
imp 38117 89
spec 181 569 3976
+ 37941 1
= 38120 37935
imp 38121 89
all 38122
imp 38123 89
= 38114 37941
imp 38125 89
all 38126
imp 38127 89
* 1264 112
+ 38129 364
s 38130
+ 38131 1
* 1264 17
+ 38133 127
= 38132 38134
imp 38135 89
all 38136
imp 38137 89
+ 38134 1
= 38139 5
imp 38140 89
all 38141
imp 38142 89
= 38132 5
imp 38144 89
all 38145
imp 38146 89
imp 38143 38147
imp 38138 38148
* 1725 127
+ 38150 512
s 38151
+ 38152 1
= 38153 17
imp 38154 89
all 38155
imp 38156 89
= 38153 5
imp 38158 89
all 38159
imp 38160 89
imp 108 38161
imp 38157 38162
all 38163
s 569
spec 125 38165 3976
spec 38164 572 38166
spec 38149 569 38167
+ 37934 563
+ 38169 1
= 38170 37941
imp 38171 89
all 38172
imp 38173 89
= 38114 38169
imp 38175 89
all 38176
imp 38177 89
+ 38129 1264
= 38132 38179
imp 38180 89
all 38181
imp 38182 89
+ 38179 1
= 38184 5
imp 38185 89
all 38186
imp 38187 89
imp 38188 38147
imp 38183 38189
+ 568 561
spec 38164 38191 38166
spec 38190 572 38192
+ 37934 561
+ 38194 1
= 38195 38169
imp 38196 89
all 38197
imp 38198 89
= 38114 38194
imp 38200 89
all 38201
imp 38202 89
+ 38129 563
= 38132 38204
imp 38205 89
all 38206
imp 38207 89
+ 38204 1
= 38209 5
imp 38210 89
all 38211
imp 38212 89
imp 38213 38147
imp 38208 38214
+ 568 222
spec 38164 38216 38166
spec 38215 38191 38217
= 38165 38216
= 38113 1
imp 38220 38147
spec 110 38165 3976
spec 38221 38216 38222
= 1 38194
addS 568 112
law 38225
refl 38216
law 38227
subst 38224 38216 38165 38226 38228
mp 38219 38223 38229
mp 38203 38218 38230
+ 37934 1
= 38232 37934
imp 38233 89
all 38234
imp 38235 89
+ 38129 1
= 38237 38129
imp 38238 89
all 38239
imp 38240 89
+ 38129 5
= 38209 38242
imp 38243 89
all 38244
imp 38245 89
imp 18916 38246
imp 38241 38247
+ 38150 1
= 38249 38150
imp 38250 89
all 38251
imp 38252 89
+ 38150 17
+ 38254 1
+ 38150 5
= 38255 38256
imp 38257 89
all 38258
imp 38259 89
imp 108 38260
imp 38253 38261
all 38262
* 2962 364
+ 38264 1
= 38265 112
imp 38266 89
all 38267
imp 38268 89
+ 38264 17
+ 38270 1
= 38271 135
imp 38272 89
all 38273
imp 38274 89
imp 108 38275
imp 38269 38276
all 38277
all 38278
spec 144 568 3976
spec 38279 568 38280
spec 38263 222 38281
spec 38248 561 38282
spec 92 568 3976
mp 38236 38283 38284
mp 567 38285 3976
mp 38199 38231 38286
mp 38178 38193 38287
+ 36638 1
= 38289 37941
imp 38290 89
all 38291
imp 38292 89
= 38170 36638
imp 38294 89
all 38295
imp 38296 89
= 38184 38133
imp 38298 89
all 38299
imp 38300 89
+ 38133 1
= 38302 5
imp 38303 89
all 38304
imp 38305 89
imp 38306 38188
imp 38301 38307
+ 38150 1725
+ 38309 1
= 38310 17
imp 38311 89
all 38312
imp 38313 89
= 38310 5
imp 38315 89
all 38316
imp 38317 89
imp 108 38318
imp 38314 38319
all 38320
spec 125 38191 3976
spec 38321 571 38322
spec 38308 572 38323
* 563 168
+ 38325 1
= 38326 36638
imp 38327 89
all 38328
imp 38329 89
= 38170 38325
imp 38331 89
all 38332
imp 38333 89
* 1264 222
= 38184 38335
imp 38336 89
all 38337
imp 38338 89
+ 38335 1
= 38340 5
imp 38341 89
all 38342
imp 38343 89
imp 38344 38188
imp 38339 38345
* 561 6
spec 38321 38347 38322
spec 38346 571 38348
= 38191 38347
= 38169 1
imp 38351 38188
spec 110 38191 3976
spec 38352 38347 38353
= 1 38325
mulS 561 5
law 38356
refl 38347
law 38358
subst 38355 38347 38191 38357 38359
mp 38350 38354 38360
mp 38334 38349 38361
= 38340 36753
imp 38363 89
all 38364
imp 38365 89
imp 15942 38366
imp 8623 38367
* 1725 17
+ 38369 1
= 38370 36941
imp 38371 89
all 38372
imp 38373 89
imp 108 38374
imp 11970 38375
all 38376
* 2962 17
+ 38378 1
= 38379 148
imp 38380 89
all 38381
imp 38382 89
imp 108 38383
imp 11985 38384
all 38385
all 38386
spec 157 561 3976
spec 38387 561 38388
spec 38377 6 38389
spec 38368 1 38390
mp 8507 38391 12001
mp 186 38392 3976
mp 38330 38362 38393
mp 38297 38324 38394
= 572 572
spec 38291 17 3976
mp 38396 38397 38052
intro 38398
mp 38293 38395 38399
mp 38174 38288 38400
mp 38128 38168 38401
= 572 569
= 37941 1
imp 38404 38143
spec 110 572 3976
spec 38405 569 38406
= 1 37935
refl 569
law 38409
subst 38408 569 364 3976 38410
subst 38404 364 569 38411 3976
mp 38403 38407 38412
mp 38124 38402 38413
mp 38118 38119 38414
intro 38415
mp 186 38416 36314
intro 38417
dne 38418
intro 38419
intro 38420
intro 38421
gen 38422
gen 38423
gen 38424
gen 38425
gen 38426
gen 38427
mp 582 38112 38428
intro 38429
imp 17506 89
spec 210 1 3976
spec 209 5 38432
imp 326 318
spec 206 5 3976
spec 38434 1 38435
mp 200 38436 3976
mp 204 38433 38437
imp 17505 121
spec 110 5 3976
spec 38439 1 38440
subst 17506 1 5 3976 17526
mp 104 38441 38442
mp 108 3976 38443
intro 38444
mp 38431 38438 38445
intro 38446
gen 38447
gen 38448
mp 560 38430 38449
intro 38450
+ 5 256
= 38452 127
spec 37344 256 3976
* 5 428
+ 17 38455
= 38456 1
spec 18119 256 18120
subst 38457 257 127 37895 38458
mp 38453 38454 38459
intro 38460
mp 37346 3976 38461
intro 38462
gen 38463
mp 260 37887 38464
intro 38465
dne 38466
intro 38467
gen 38468
gen 38469
gen 38470
gen 38471
mp 557 38451 38472
intro 38473
* 6 364
s 38475
* 38476 1
* 37186 17
s 38478
= 38477 38479
imp 38480 89
all 38481
imp 38482 89
imp 15057 38483
all 38484
imp 38485 89
all 38486
imp 204 368
imp 283 38488
all 38489
* 6 512
s 38491
* 38492 1
* 34234 17
s 38494
= 38493 38495
imp 38496 89
all 38497
imp 38498 89
imp 423 38499
all 38500
imp 38501 89
all 38502
imp 38503 89
imp 38490 38504
imp 359 38505
spec 442 17 3976
spec 38506 5 38507
mp 493 38508 3976
mp 500 38509 3976
+ 37191 112
= 5 38511
imp 38512 89
all 38513
imp 38514 89
imp 38515 89
imp 37757 38516
imp 38517 89
imp 699 36882
imp 683 38519
all 38520
all 38521
imp 38522 89
imp 38518 38523
imp 38524 89
imp 38525 89
all 38526
imp 38527 89
s 37889
* 427 364
+ 38530 17
* 38529 38531
+ 364 38532
= 38533 462
imp 38534 89
all 38535
imp 38536 89
imp 38537 89
imp 460 38538
imp 38539 89
* 37221 112
s 38541
* 37220 519
+ 38543 127
* 38542 38544
+ 519 38545
= 38546 521
imp 38547 89
all 38548
imp 38549 89
imp 38550 89
imp 518 38551
imp 38552 89
imp 528 38553
imp 511 38554
all 38555
all 38556
imp 38557 89
imp 38540 38558
imp 38559 89
s 247
* 241 127
+ 38562 5
* 38561 38563
+ 127 38564
spec 38526 38565 3976
= 25 427
imp 38567 89
all 38568
imp 38569 89
imp 121 30321
spec 175 5 3976
spec 38571 241 38572
= 128 427
imp 38574 89
all 38575
imp 38576 89
= 25 127
imp 38578 89
all 38579
imp 38580 89
= 113 364
imp 38582 89
all 38583
imp 38584 89
imp 23020 121
imp 38585 38586
= 128 17
imp 38588 89
all 38589
imp 38590 89
imp 108 635
imp 38591 38592
all 38593
spec 125 5 3976
spec 38594 112 38595
spec 38587 241 38596
mp 38581 38597 3976
+ 30821 1
= 38599 427
imp 38600 89
all 38601
imp 38602 89
= 128 30821
imp 38604 89
all 38605
imp 38606 89
= 11832 30824
imp 38608 89
all 38609
imp 38610 89
+ 30824 1
= 38612 5
imp 38613 89
all 38614
imp 38615 89
imp 38616 23020
imp 38611 38617
spec 23033 21235 23034
spec 38618 241 38619
= 112 21235
imp 17894 23020
spec 110 112 3976
spec 38622 21235 38623
= 1 30821
refl 21235
law 38626
subst 38625 21235 112 32547 38627
mp 38621 38624 38628
mp 38607 38620 38629
= 128 127
imp 38631 89
all 38632
imp 38633 89
= 216 222
imp 38635 89
all 38636
imp 38637 89
= 216 561
imp 38639 89
all 38640
imp 38641 89
= 38612 568
imp 38643 89
all 38644
imp 38645 89
imp 23020 38646
imp 38642 38647
= 216 563
imp 38649 89
all 38650
imp 38651 89
+ 21233 1
= 38653 36638
imp 38654 89
all 38655
imp 38656 89
imp 108 38657
imp 38652 38658
all 38659
= 38653 148
imp 38661 89
all 38662
imp 38663 89
imp 108 38664
imp 493 38665
all 38666
all 38667
spec 157 51 3976
spec 38668 168 38669
spec 38660 112 38670
spec 38648 112 38671
spec 220 17 3976
mp 38638 38672 38673
spec 92 112 3976
mp 38634 38674 38675
mp 38603 38630 38676
mp 38577 38598 38677
mp 38570 38573 38678
mp 460 3976 38679
* 1 38563
+ 38681 127
* 38682 242
+ 38683 5
= 38565 38684
spec 38535 38682 3976
s 470
* 38687 38531
+ 364 38688
* 1 38531
+ 38690 364
* 38691 428
+ 38692 17
= 38689 38693
s 37758
* 37185 512
+ 38696 5
* 38695 38697
+ 512 38698
* 1 38697
+ 38700 512
* 38701 37186
+ 38702 5
= 38699 38703
all 38704
s 37781
* 37220 17
+ 38707 5
* 38706 38708
+ 17 38709
* 1 38708
+ 38711 17
* 38712 37221
+ 38713 5
= 38710 38714
all 38715
all 38716
spec 455 241 3976
spec 38717 127 38718
spec 38705 5 38719
spec 38694 1 38720
mp 38685 38686 38721
intro 38722
mp 38537 38680 38723
intro 38724
mp 38540 3976 38725
= 37836 38545
imp 38727 89
all 38728
imp 38729 89
* 35713 1
= 38731 5
imp 38732 89
all 38733
imp 38734 89
= 30962 36346
imp 38736 89
all 38737
imp 38738 89
imp 38739 89
imp 36345 38740
imp 38741 89
imp 38735 38742
imp 36353 38743
+ 38696 112
* 38479 38745
= 169 36355
imp 38747 89
all 38748
imp 38749 89
+ 36360 17
= 739 38751
imp 38752 89
all 38753
imp 38754 89
imp 38755 89
imp 38750 38756
imp 38757 89
* 36355 1
= 38759 5
imp 38760 89
all 38761
imp 38762 89
= 35888 38751
imp 38764 89
all 38765
imp 38766 89
imp 38767 89
imp 38750 38768
imp 38769 89
imp 38763 38770
imp 38758 38771
all 38772
= 169 37008
imp 38774 89
all 38775
imp 38776 89
+ 37013 17
= 798 38778
imp 38779 89
all 38780
imp 38781 89
imp 38782 89
imp 38777 38783
imp 38784 89
* 37008 1
= 38786 5
imp 38787 89
all 38788
imp 38789 89
= 35895 38778
imp 38791 89
all 38792
imp 38793 89
imp 38794 89
imp 38777 38795
imp 38796 89
imp 38790 38797
imp 38785 38798
all 38799
all 38800
= 861 462
imp 38802 89
all 38803
imp 38804 89
imp 38805 89
imp 460 38806
imp 38807 89
= 34512 462
imp 38809 89
all 38810
imp 38811 89
imp 38812 89
imp 460 38813
imp 38814 89
imp 474 38815
imp 38808 38816
all 38817
all 38818
all 38819
spec 488 512 3976
spec 38820 364 38821
spec 38801 5 38822
spec 38773 1 38823
spec 38744 38746 38824
mp 528 38825 3976
= 37836 38542
imp 38827 89
all 38828
imp 38829 89
* 1264 519
s 38831
* 38832 127
s 38833
= 38731 38834
imp 38835 89
all 38836
imp 38837 89
* 38834 5
= 38731 38839
imp 38840 89
all 38841
imp 38842 89
imp 38838 38843
= 38759 17
imp 38845 89
all 38846
imp 38847 89
= 38759 69
imp 38849 89
all 38850
imp 38851 89
imp 38848 38852
all 38853
spec 303 38476 3976
spec 38854 38479 38855
spec 38844 38745 38856
* 6 519
s 38858
* 38859 1
= 38860 38834
imp 38861 89
all 38862
imp 38863 89
imp 1667 38864
spec 38865 5 3976
mp 511 38866 3976
mp 38830 38857 38867
mp 38730 38826 38868
intro 38869
intro 38870
gen 38871
gen 38872
mp 38557 38726 38873
intro 38874
mp 38560 38566 38875
intro 38876
mp 38528 3976 38877
intro 38878
gen 38879
mp 38487 38510 38880
intro 38881
dne 38882
intro 38883
intro 38884
intro 38885
gen 38886
gen 38887
gen 38888
gen 38889
mp 552 38474 38890
intro 38891
mp 460 3976 3976
intro 38893
intro 38894
mp 468 3976 38895
intro 38896
dne 38897
mp 460 3976 38898
mp 466 3976 3976
intro 38900
intro 38901
mp 468 3976 38902
intro 38903
dne 38904
= 812 38511
imp 38906 89
all 38907
imp 38908 89
= 37758 17
imp 38910 89
all 38911
+ 519 112
+ 37226 127
= 38913 38914
imp 38915 89
all 38916
imp 38917 89
* 8 37186
+ 38919 112
= 812 38920
spec 38916 8 3976
* 18 37221
+ 38923 127
= 18507 38924
* 5 37186
+ 38926 112
= 1 519
refl 512
law 38929
subst 38928 512 38927 3976 38930
* 17 37221
+ 38932 127
+ 38933 1
= 38934 38924
* 37221 5
= 1 38936
refl 37758
law 38938
subst 38937 37758 17 3976 38939
subst 23709 17 37758 38940 23711
+ 38933 38936
= 38942 1
* 127 364
* 1 38944
* 5 38944
* 5 364
+ 38947 112
+ 38946 38948
+ 5 38949
+ 31025 38950
+ 38945 38951
+ 1 38952
= 1 38924
= 38924 1
+ 38946 38947
+ 5 38956
+ 31025 38957
+ 38945 38958
+ 1 38959
+ 38960 112
* 364 512
* 5 38962
* 5 512
* 17 38962
* 17 512
+ 38965 38966
+ 17 38967
+ 38964 38968
+ 38963 38969
+ 5 38970
+ 38971 127
= 38972 1
+ 38959 112
+ 1 38974
+ 38970 127
+ 5 38976
= 38977 8
= 38976 1
+ 38958 112
+ 38945 38980
+ 38969 127
+ 38963 38982
+ 38963 1
= 38983 38984
= 38982 1
+ 38957 112
+ 31025 38987
+ 38968 127
+ 38964 38989
+ 38964 1
= 38990 38991
= 38989 1
+ 38956 112
+ 5 38994
+ 38967 127
+ 17 38996
= 38997 25
+ 38967 1
+ 38966 1
+ 38965 39000
= 38999 39001
* 512 519
* 112 39003
+ 39004 5
+ 39005 1
+ 39004 8
= 39006 39007
all 39008
spec 23 38946 3976
spec 39009 38947 39010
spec 39002 112 39011
refl 38995
law 39013
subst 38998 38994 38949 39012 39014
+ 38968 1
+ 17 38999
= 39016 39017
+ 112 8
= 159 39019
all 39020
spec 23 5 3976
spec 39021 38956 39022
spec 39018 112 39023
subst 38993 38995 38950 39015 39024
refl 38988
law 39026
subst 38992 38987 38950 39025 39027
+ 38969 1
+ 38964 39016
= 39029 39030
* 17 519
+ 39032 5
+ 39033 1
+ 39032 8
= 39034 39035
all 39036
spec 23 31025 3976
spec 39037 38957 39038
spec 39031 112 39039
subst 38986 38988 38951 39028 39040
refl 38981
law 39042
subst 38985 38980 38951 39041 39043
+ 38970 1
+ 38963 39029
= 39045 39046
* 17 39003
+ 39048 5
+ 39049 1
+ 39048 8
= 39050 39051
all 39052
spec 23 38945 3976
spec 39053 38958 39054
spec 39047 112 39055
subst 38979 38981 38952 39044 39056
refl 38975
law 39058
subst 38978 38974 38952 39057 39059
+ 38971 1
+ 5 39045
= 39061 39062
spec 23 1 3976
spec 22 38959 39064
spec 39063 112 39065
subst 38973 38975 38953 39060 39066
= 38924 18443
= 38923 1
+ 38944 364
+ 51 39070
* 13 39071
+ 5 17
+ 38962 512
+ 51 39074
* 39073 39075
= 39076 1
+ 38945 31025
+ 1 39078
+ 39079 38957
+ 38963 38964
+ 5 39081
+ 39082 38968
= 39083 1
+ 39078 38957
+ 1 39085
+ 39081 38968
+ 5 39087
= 39088 8
+ 39081 1
+ 38963 38991
= 39090 39091
spec 39053 31025 39054
spec 39092 38957 39093
refl 39086
law 39095
subst 39089 39085 38959 39094 39096
+ 39082 1
+ 5 39090
= 39098 39099
spec 22 39078 39064
spec 39100 38957 39101
subst 39084 39086 38960 39097 39102
* 1 39071
* 5 39071
+ 39104 39105
* 5 39075
* 17 39075
+ 39107 39108
= 39109 1
+ 39079 39105
+ 39082 39108
= 39112 39098
= 39108 1
* 5 51
* 5 39070
+ 39115 39116
* 17 51
* 17 39074
+ 39118 39119
= 39120 1
+ 5 39116
+ 17 39119
= 39123 25
+ 38962 1
* 17 39125
+ 38965 70
= 39126 39127
* 112 8
+ 148 292
= 39129 39130
all 39131
spec 74 5 3976
spec 39132 38944 39133
spec 39128 364 39134
refl 39122
law 39136
subst 39124 39116 38956 39135 39137
+ 1 39119
= 39120 39139
spec 53 5 3976
refl 39117
law 39142
subst 39140 39115 5 39141 39143
subst 39121 39122 38957 39138 39144
* 17 216
+ 39118 70
= 39146 39147
spec 39132 51 39133
spec 39148 39070 39149
subst 39114 39117 38957 39145 39150
refl 39111
law 39152
subst 39113 39105 38957 39151 39153
+ 1 39108
= 39109 39155
= 39107 1
* 1 39070
+ 52 39158
* 5 39074
+ 39115 39160
= 39161 1
+ 1 39158
+ 5 39160
= 39164 8
* 5 39125
+ 38963 59
= 39166 39167
spec 74 1 3976
spec 73 38944 39169
spec 39168 364 39170
refl 39163
law 39172
subst 39165 39158 39078 39171 39173
+ 1 39160
= 39161 39175
spec 53 1 3976
refl 39159
law 39178
subst 39176 52 1 39177 39179
subst 39162 39163 39079 39174 39180
* 5 216
+ 39115 59
= 39182 39183
spec 73 51 39169
spec 39184 39070 39185
subst 39157 39159 39079 39181 39186
refl 39106
law 39188
subst 39156 39104 39079 39187 39189
subst 39110 39111 39080 39154 39190
* 39073 1
+ 59 70
= 39192 39193
spec 80 1 3976
spec 79 5 39195
spec 39194 39071 39196
subst 39077 39106 39080 39191 39197
subst 39077 39080 38960 39103 39198
* 13 37186
* 39073 37221
= 39201 39192
= 37221 1
+ 39070 51
+ 39074 51
= 39205 1
+ 38944 11779
+ 38962 216
+ 51 39125
= 39208 39209
+ 39003 8
+ 39003 1
+ 5 39212
= 39211 39213
all 39214
spec 34 38944 3976
spec 39215 51 39216
spec 39210 364 39217
+ 38944 11837
+ 38962 31645
= 39220 39125
refl 39219
law 39222
subst 39221 11837 11779 33074 39223
+ 39074 1
+ 38962 11901
= 39225 39226
+ 39003 5
+ 39228 1
= 39229 39211
all 39230
spec 23 38944 3976
spec 39231 364 39232
spec 39227 51 39233
subst 39206 39219 39207 39224 39234
subst 39206 39207 39071 39218 39235
s 39070
= 1 39205
+ 39070 0
s 39239
+ 39074 0
s 39241
= 39242 193
add0 39070
law 39244
refl 39240
law 39246
subst 39243 39239 39070 39245 39247
addS 39070 0
law 39249
subst 39206 39240 39237 39248 39250
refl 39204
law 39252
subst 39238 39204 39237 39251 39253
= 37221 193
= 37220 1
* 11776 364
* 11779 512
= 39258 1
+ 364 38944
spec 32584 38944 32585
+ 30824 38944
+ 30822 38962
+ 1 38962
= 39263 39264
refl 39262
law 39266
subst 39265 30824 364 32541 39267
* 11779 1
* 364 1
+ 55 39270
= 39269 39271
spec 21279 127 21280
spec 39272 364 39273
subst 39259 39262 39260 39268 39274
subst 39259 39260 39070 39261 39275
= 37220 32742
refl 37185
law 39278
subst 39277 561 11776 11856 39279
subst 39256 39257 39070 39276 39280
refl 37186
law 39282
subst 39255 37185 39070 39281 39283
subst 39203 39237 39204 39254 39284
subst 39203 39204 39071 39236 39285
refl 39200
law 39287
subst 39202 37186 39071 39286 39288
= 38923 37226
spec 18119 1 18120
refl 38919
law 39292
subst 39290 8 13 39291 39293
subst 39069 39200 39072 39289 39294
subst 39069 39072 38960 39199 39295
refl 38920
law 39297
subst 39068 38919 38960 39296 39298
subst 38955 38961 38953 39067 39299
subst 38954 38920 38953 39300 39298
+ 38950 39079
+ 38966 127
+ 38965 39303
+ 17 39304
+ 39305 39082
= 39306 1
+ 31025 38949
+ 38945 39308
+ 1 39309
+ 5 39310
+ 38964 39304
+ 38963 39312
+ 5 39313
+ 17 39314
= 39315 1
+ 5 39309
+ 1 39317
+ 17 39313
+ 5 39319
= 39320 8
= 39319 1
+ 5 39308
+ 38945 39323
+ 17 39312
+ 38963 39325
= 39326 38984
+ 17 38991
+ 38964 25
= 39328 39329
+ 5 113
= 39019 39331
all 39332
spec 34 5 3976
spec 39333 31025 39334
spec 39330 38949 39335
refl 39324
law 39337
subst 39327 39323 38951 39336 39338
+ 17 38984
+ 38963 25
= 39340 39341
spec 39333 38945 39334
spec 39342 39308 39343
subst 39322 39324 38952 39339 39344
refl 39318
law 39346
subst 39321 39317 38952 39345 39347
spec 39333 1 39334
spec 32 39309 39349
subst 39316 39318 38953 39348 39350
+ 38949 39079
+ 5 39352
+ 39304 39082
+ 17 39354
= 39355 25
= 39354 1
+ 31025 38948
+ 38945 39358
+ 1 39359
+ 38946 39360
+ 38964 39303
+ 38963 39362
+ 5 39363
+ 38965 39364
= 39365 1
+ 38946 39359
+ 1 39367
+ 38965 39363
+ 5 39369
= 39370 8
= 39369 1
+ 38946 39358
+ 38945 39373
+ 38965 39362
+ 38963 39375
= 39376 38984
+ 38965 38991
+ 38965 1
+ 38964 39379
= 39378 39380
+ 39004 1
+ 5 39382
= 39007 39383
all 39384
spec 34 38946 3976
spec 39385 31025 39386
spec 39381 38948 39387
refl 39374
law 39389
subst 39377 39373 39308 39388 39390
+ 38965 38984
+ 38963 39379
= 39392 39393
spec 39385 38945 39386
spec 39394 39358 39395
subst 39372 39374 39309 39391 39396
refl 39368
law 39398
subst 39371 39367 39309 39397 39399
+ 38965 8
+ 5 39379
= 39401 39402
spec 39385 1 39386
spec 39403 39359 39404
subst 39366 39368 39310 39400 39405
+ 38948 39079
+ 38946 39407
+ 39303 39082
+ 38965 39409
= 39410 39379
= 39409 1
+ 31025 112
+ 38945 39413
+ 1 39414
+ 38947 39415
+ 38964 127
+ 38963 39417
+ 5 39418
+ 38966 39419
= 39420 1
+ 38947 39414
+ 1 39422
+ 38966 39418
+ 5 39424
= 39425 8
= 39424 1
+ 38947 39413
+ 38945 39428
+ 38966 39417
+ 38963 39430
= 39431 38984
+ 38966 38991
+ 38964 39000
= 39433 39434
* 112 519
+ 39436 8
+ 39436 1
+ 5 39438
= 39437 39439
all 39440
spec 34 38947 3976
spec 39441 31025 39442
spec 39435 112 39443
refl 39429
law 39445
subst 39432 39428 39358 39444 39446
+ 38966 38984
+ 38963 39000
= 39448 39449
spec 39441 38945 39442
spec 39450 39413 39451
subst 39427 39429 39359 39447 39452
refl 39423
law 39454
subst 39426 39422 39359 39453 39455
+ 38966 8
+ 5 39000
= 39457 39458
spec 39441 1 39442
spec 39459 39414 39460
subst 39421 39423 39360 39456 39461
+ 112 39079
+ 38947 39463
+ 127 39082
+ 38966 39465
= 39466 39000
= 39465 1
+ 112 39078
+ 1 39469
+ 127 39081
+ 5 39471
= 39472 8
= 39471 1
+ 112 31025
+ 38945 39475
+ 127 38964
+ 38963 39477
= 39478 38984
spec 18444 31025 18445
refl 39476
law 39481
subst 39479 39475 39413 39480 39482
+ 127 38984
+ 38963 128
= 39484 39485
spec 18552 38945 18553
spec 39486 31025 39487
subst 39474 39476 39414 39483 39488
refl 39470
law 39490
subst 39473 39469 39414 39489 39491
spec 18552 1 18553
spec 18435 39078 39493
subst 39468 39470 39415 39492 39494
refl 39464
law 39496
subst 39467 39463 39415 39495 39497
+ 39303 1
+ 38966 128
= 39499 39500
+ 39436 5
+ 39502 1
= 39503 39437
all 39504
spec 23 38947 3976
spec 39505 112 39506
spec 39501 39079 39507
subst 39412 39464 39416 39498 39508
subst 39412 39416 39360 39462 39509
refl 39408
law 39511
subst 39411 39407 39360 39510 39512
+ 39304 1
+ 38965 39499
= 39514 39515
spec 39009 38948 39010
spec 39516 39079 39517
subst 39357 39408 39361 39513 39518
subst 39357 39361 39310 39406 39519
refl 39353
law 39521
subst 39356 39352 39310 39520 39522
+ 39305 1
+ 17 39514
= 39524 39525
spec 39021 38949 39022
spec 39526 39079 39527
subst 39307 39353 39311 39523 39528
subst 39307 39311 38953 39351 39529
+ 38950 37758
+ 39305 38936
= 39532 39524
= 38936 1
* 39071 1
* 39075 5
= 39536 1
* 39070 1
+ 55 39538
* 39074 5
+ 21256 39540
= 39541 1
+ 1 39538
+ 5 39540
= 39544 8
= 39540 1
* 38944 1
+ 39547 39270
* 38962 5
* 512 5
+ 39549 39550
= 39551 1
+ 38945 39270
+ 38963 39550
= 39554 38984
* 512 1
= 39556 32742
spec 66 364 3976
spec 39557 1 39558
refl 39553
law 39560
subst 39555 39270 31025 39559 39561
+ 1 39550
= 39551 39563
= 39549 1
* 127 31025
* 364 38964
= 39567 1
* 32703 364
* 38947 1
* 5 39270
= 39570 39571
spec 86 1 3976
spec 85 127 39573
spec 39572 364 39574
* 127 1
* 39576 364
* 364 5
* 39578 512
= 39579 32742
= 39270 31025
spec 66 127 3976
spec 39581 1 39582
refl 39577
law 39584
subst 39580 39576 32703 39583 39585
= 1 39579
* 39578 1
* 364 59
= 39588 39589
* 39550 1
* 512 59
= 39591 39592
all 39593
spec 86 127 3976
spec 39594 1 39595
spec 39590 364 39596
subst 39587 39577 39566 39597 39585
subst 39568 39577 39569 39586 39598
subst 39568 39569 38945 39575 39599
* 127 39270
* 364 39550
= 39602 39270
refl 39601
law 39604
subst 39603 39270 31025 39559 39605
* 38962 1
* 364 39556
= 39607 39608
spec 39594 364 39595
spec 39609 1 39610
subst 39565 39601 39566 39606 39611
subst 39565 39566 38945 39600 39612
refl 39548
law 39614
subst 39564 39547 38945 39613 39615
subst 39552 39553 39078 39562 39616
* 39074 1
+ 39607 39556
= 39618 39619
* 39228 1
* 39003 1
+ 39622 59
= 39621 39623
all 39624
spec 80 38944 3976
spec 39625 364 39626
spec 39620 1 39627
subst 39546 39548 39078 39617 39628
refl 39543
law 39630
subst 39545 39538 39078 39629 39631
+ 1 39540
= 39541 39633
spec 56 1 3976
refl 39539
law 39636
subst 39634 55 1 39635 39637
subst 39542 39543 39079 39632 39638
* 39075 1
+ 55 39618
= 39640 39641
spec 21279 39070 21280
spec 39642 1 39643
subst 39537 39539 39079 39639 39644
= 38936 64
subst 39646 37186 39071 39286 38939
subst 39534 39535 39079 39645 39647
refl 39531
law 39649
subst 39533 37758 39079 39648 39650
+ 1 38936
= 38942 39652
= 38933 1
= 38933 18443
= 38932 1
= 38932 70
refl 38926
law 39658
subst 39657 37186 39071 39286 39659
subst 39656 39105 38957 39151 39660
refl 38927
law 39662
subst 39655 38926 38957 39661 39663
subst 39654 38987 38950 39025 39664
+ 38927 37758
refl 39666
law 39667
subst 39653 38927 38950 39665 39668
subst 38943 39531 39302 39651 39669
subst 38943 39302 38953 39530 39670
subst 38943 38953 38920 39301 39671
subst 38935 37758 17 38941 39672
subst 38925 38927 512 38931 39673
mp 38921 38922 39674
intro 39675
mp 38918 3976 39676
intro 39677
gen 39678
mp 38912 3976 39679
intro 39680
dne 39681
mp 38909 3976 39682
intro 39683
gen 39684
mp 465 38905 39685
intro 39686
dne 39687
mp 479 38899 39688
intro 39689
intro 39690
intro 39691
gen 39692
gen 39693
gen 39694
gen 39695
gen 39696
mp 489 38892 39697
intro 39698
* 127 112
+ 39700 17
* 666 39701
+ 112 39702
= 39703 1
* 5 112
* 1 39705
* 17 112
* 1 39707
* 112 112
* 17 39709
* 1 39710
+ 17 39707
+ 5 39712
+ 39711 39713
+ 39708 39714
+ 39706 39715
+ 64 39716
* 5 39701
+ 39718 112
* 39719 561
+ 39720 17
= 1 39721
= 39721 1
+ 39711 39712
+ 39708 39724
+ 39706 39725
+ 64 39726
+ 39727 5
* 5 17
* 17 127
* 5 39730
* 112 127
* 5 39732
* 127 127
* 112 39734
* 5 39735
+ 112 39732
+ 39736 39737
+ 39733 39738
+ 39731 39739
+ 39729 39740
+ 39741 17
= 39742 1
+ 39726 5
+ 64 39744
+ 39740 17
+ 39729 39746
+ 39729 1
= 39747 39748
= 39746 1
+ 39725 5
+ 39706 39751
+ 39739 17
+ 39731 39753
+ 39731 1
= 39754 39755
= 39753 1
+ 39724 5
+ 39708 39758
+ 39738 17
+ 39733 39760
+ 39733 1
= 39761 39762
= 39760 1
+ 39712 5
+ 39711 39765
+ 39737 17
+ 39736 39767
+ 39736 1
= 39768 39769
= 39767 1
+ 5 39707
+ 17 39772
+ 112 25
+ 17 113
= 39774 39775
spec 18436 5 18437
spec 39776 39707 39777
+ 39707 5
+ 17 39779
+ 39732 17
+ 112 39781
= 39782 113
+ 39732 1
+ 1 39732
= 39784 39785
spec 15 39707 3976
spec 39786 5 39787
refl 39780
law 39789
subst 39783 39779 39772 39788 39790
+ 39737 1
+ 112 39784
= 39792 39793
spec 18455 39707 18456
spec 39794 5 39795
subst 39771 39780 39773 39791 39796
subst 39771 39773 39713 39778 39797
refl 39766
law 39799
subst 39770 39765 39713 39798 39800
+ 39738 1
+ 39736 39792
= 39802 39803
* 364 364
* 127 39805
* 17 39806
+ 39807 5
+ 39808 1
+ 39807 8
= 39809 39810
all 39811
spec 23 39711 3976
spec 39812 39712 39813
spec 39804 5 39814
subst 39764 39766 39714 39801 39815
refl 39759
law 39817
subst 39763 39758 39714 39816 39818
+ 39739 1
+ 39733 39802
= 39820 39821
* 17 38944
+ 39823 5
+ 39824 1
+ 39823 8
= 39825 39826
all 39827
spec 23 39708 3976
spec 39828 39724 39829
spec 39822 5 39830
subst 39757 39759 39715 39819 39831
refl 39752
law 39833
subst 39756 39751 39715 39832 39834
+ 39740 1
+ 39731 39820
= 39836 39837
* 112 364
* 17 39839
+ 39840 5
+ 39841 1
+ 39840 8
= 39842 39843
all 39844
spec 23 39706 3976
spec 39845 39725 39846
spec 39838 5 39847
subst 39750 39752 39716 39835 39848
refl 39745
law 39850
subst 39749 39744 39716 39849 39851
+ 39741 1
+ 39729 39836
= 39853 39854
+ 39779 1
+ 39707 8
= 39856 39857
all 39858
spec 23 64 3976
spec 39859 39726 39860
spec 39855 5 39861
subst 39743 39745 39717 39852 39862
= 39721 42
= 39720 1
+ 39708 17
+ 64 39866
* 39867 18428
+ 39733 112
+ 39729 39869
* 39870 11776
= 39871 1
+ 64 39706
+ 39873 39725
+ 39729 39731
+ 39875 1
+ 39729 39755
= 39876 39877
spec 39859 39706 39860
spec 39878 39725 39879
* 64 18428
* 39866 18428
+ 39881 39882
* 39729 11776
* 39869 11776
+ 39884 39885
= 39886 1
+ 39873 39882
+ 39875 39885
= 39889 39876
= 39885 1
+ 39708 39711
+ 39892 39712
+ 39733 39736
+ 39894 1
+ 39733 39769
= 39895 39896
spec 39828 39711 39829
spec 39897 39712 39898
* 39708 18428
* 17 18428
+ 39900 39901
* 39733 11776
* 112 11776
+ 39903 39904
= 39905 1
+ 39892 39901
+ 39894 39904
= 39908 39895
= 39904 1
+ 39118 39707
* 112 51
+ 39912 39732
= 39913 39785
spec 53 17 3976
refl 39911
law 39916
subst 39914 39118 17 39915 39917
* 112 216
+ 39912 292
= 39919 39920
* 127 8
* 127 5
+ 39923 39576
= 39922 39924
all 39925
spec 74 17 3976
spec 39926 51 39927
spec 39921 112 39928
subst 39910 39911 39712 39918 39929
refl 39907
law 39931
subst 39909 39901 39712 39930 39932
+ 1 39904
= 39905 39934
= 39903 1
* 39708 51
* 39708 112
+ 39937 39938
* 39733 51
* 39733 127
+ 39940 39941
= 39942 1
+ 39708 39938
+ 39733 39941
= 39945 39762
= 39941 1
* 39707 112
* 1 39948
* 39732 127
* 5 39950
= 39951 59
* 39732 1
* 112 39576
= 39953 39954
* 39923 1
* 127 59
= 39956 39957
all 39958
spec 86 17 3976
spec 39959 112 39960
spec 39955 112 39961
refl 39949
law 39963
subst 39952 39948 39710 39962 39964
* 39733 1
* 5 39953
= 39966 39967
spec 85 39707 39573
spec 39968 112 39969
subst 39947 39949 39711 39965 39970
refl 39944
law 39972
subst 39946 39938 39711 39971 39973
+ 1 39941
= 39942 39975
spec 53 39708 3976
refl 39939
law 39978
subst 39976 39937 39708 39977 39979
subst 39943 39944 39892 39974 39980
* 39733 216
+ 39940 39966
= 39982 39983
* 39823 8
* 39823 5
* 39823 1
+ 39986 39987
= 39985 39988
all 39989
spec 74 39708 3976
spec 39990 51 39991
spec 39984 112 39992
subst 39936 39939 39892 39981 39993
refl 39902
law 39995
subst 39935 39900 39892 39994 39996
subst 39906 39907 39893 39933 39997
* 39869 1
+ 39966 292
= 39999 40000
* 39824 1
+ 39987 59
= 40002 40003
all 40004
spec 80 39708 3976
spec 40005 17 40006
spec 40001 18428 40007
subst 39891 39902 39893 39998 40008
subst 39891 39893 39725 39899 40009
refl 39888
law 40011
subst 39890 39882 39725 40010 40012
+ 1 39885
= 39886 40014
= 39884 1
* 64 51
* 64 112
+ 40017 40018
* 39729 51
* 39729 127
+ 40020 40021
= 40022 1
+ 64 40018
+ 39729 40021
= 40025 39748
* 39729 1
* 5 70
= 40027 40028
spec 85 5 39573
spec 40029 112 40030
refl 40024
law 40032
subst 40026 40018 39706 40031 40033
+ 1 40021
= 40022 40035
spec 53 64 3976
refl 40019
law 40038
subst 40036 40017 64 40037 40039
subst 40023 40024 39873 40034 40040
* 39729 216
+ 40020 40027
= 40042 40043
* 39707 8
* 39707 5
* 39707 1
+ 40046 40047
= 40045 40048
all 40049
spec 74 64 3976
spec 40050 51 40051
spec 40044 112 40052
subst 40016 40019 39873 40041 40053
refl 39883
law 40055
subst 40015 39881 39873 40054 40056
subst 39887 39888 39874 40013 40057
* 39870 1
+ 40027 39999
= 40059 40060
* 39779 1
+ 40047 59
= 40062 40063
all 40064
spec 80 64 3976
spec 40065 39866 40066
spec 40061 18428 40067
subst 39872 39883 39874 40058 40068
subst 39872 39874 39727 39880 40069
* 39867 222
* 39870 561
= 40072 40059
refl 40071
law 40074
subst 40073 222 18428 18526 40075
= 39720 32896
= 39719 1
+ 64 39708
+ 40079 17
+ 39729 39733
+ 40081 1
+ 39729 39762
= 40082 40083
spec 39859 39708 39860
spec 40084 17 40085
= 39719 18507
= 39718 1
* 1 39772
* 5 25
+ 39729 59
= 40090 40091
spec 73 5 39169
spec 40092 39707 40093
= 39718 59
= 39701 1
= 39701 42
= 39576 32703
spec 66 112 3976
spec 40098 17 40099
refl 445
law 40101
subst 40097 348 39707 40100 40102
subst 40096 39779 39772 39788 40103
refl 448
law 40105
subst 40095 445 39772 40104 40106
subst 40088 40089 40079 40094 40107
refl 449
law 40109
subst 40087 448 40079 40108 40110
subst 40078 40080 39867 40086 40111
refl 450
law 40113
subst 40077 449 39867 40112 40114
subst 39865 40071 39868 40076 40115
subst 39865 39868 39727 40070 40116
refl 451
law 40118
subst 39864 450 39727 40117 40119
subst 39723 39728 39717 39863 40120
subst 39722 451 39717 40121 40119
+ 39711 39772
+ 39708 40123
+ 39706 40124
+ 64 40125
+ 17 40126
+ 17 39732
+ 39736 40128
+ 39733 40129
+ 39731 40130
+ 39729 40131
+ 112 40132
= 40133 1
+ 17 40125
+ 64 40135
+ 112 40131
+ 39729 40137
= 40138 39748
= 40137 1
+ 17 40124
+ 39706 40141
+ 112 40130
+ 39731 40143
= 40144 39755
= 40143 1
+ 17 40123
+ 39708 40147
+ 112 40129
+ 39733 40149
= 40150 39762
= 40149 1
+ 39711 39773
+ 112 40128
+ 39736 40154
= 40155 39769
refl 40153
law 40157
subst 40156 39773 39713 39778 40158
+ 112 39769
+ 39736 113
= 40160 40161
spec 18436 39711 18437
spec 40162 39772 40163
subst 40152 40153 39714 40159 40164
refl 40148
law 40166
subst 40151 40147 39714 40165 40167
+ 112 39762
+ 39733 113
= 40169 40170
spec 18436 39708 18437
spec 40171 40123 40172
subst 40146 40148 39715 40168 40173
refl 40142
law 40175
subst 40145 40141 39715 40174 40176
+ 112 39755
+ 39731 113
= 40178 40179
spec 18436 39706 18437
spec 40180 40124 40181
subst 40140 40142 39716 40177 40182
refl 40136
law 40184
subst 40139 40135 39716 40183 40185
+ 112 39748
+ 39729 113
= 40187 40188
spec 18436 64 18437
spec 40189 40125 40190
subst 40134 40136 39717 40186 40191
= 39703 113
= 39702 1
+ 1 21389
+ 51 40195
* 40196 39772
* 5 127
+ 5 40198
+ 51 40199
* 40200 40128
= 40201 1
+ 39706 39892
+ 64 40203
+ 39772 40204
+ 39731 39894
+ 39729 40206
+ 40128 40207
= 40208 1
+ 39711 39707
+ 39708 40210
+ 39706 40211
+ 64 40212
+ 5 40213
+ 39736 39732
+ 39733 40215
+ 39731 40216
+ 39729 40217
+ 17 40218
= 40219 1
+ 5 40212
+ 64 40221
+ 17 40217
+ 39729 40223
= 40224 39748
= 40223 1
+ 5 40211
+ 39706 40227
+ 17 40216
+ 39731 40229
= 40230 39755
= 40229 1
+ 5 40210
+ 39708 40233
+ 17 40215
+ 39733 40235
= 40236 39762
+ 17 39769
+ 39736 25
= 40238 40239
spec 39333 39711 39334
spec 40240 39707 40241
refl 40234
law 40243
subst 40237 40233 40123 40242 40244
+ 17 39762
+ 39733 25
= 40246 40247
spec 39333 39708 39334
spec 40248 40210 40249
subst 40232 40234 40124 40245 40250
refl 40228
law 40252
subst 40231 40227 40124 40251 40253
+ 17 39755
+ 39731 25
= 40255 40256
spec 39333 39706 39334
spec 40257 40211 40258
subst 40226 40228 40125 40254 40259
refl 40222
law 40261
subst 40225 40221 40125 40260 40262
+ 17 39748
+ 39729 25
= 40264 40265
spec 39333 64 39334
spec 40266 40212 40267
subst 40220 40222 40126 40263 40268
+ 39707 40204
+ 5 40270
+ 39732 40207
+ 17 40272
= 40273 25
= 40272 1
+ 39707 40203
+ 64 40276
+ 39732 40206
+ 39729 40278
= 40279 39748
= 40278 1
+ 39707 39892
+ 39706 40282
+ 39732 39894
+ 39731 40284
= 40285 39755
= 40284 1
+ 39707 39711
+ 39708 40288
+ 39732 39736
+ 39733 40290
= 40291 39762
spec 39786 39711 39787
refl 40289
law 40294
subst 40292 40288 40210 40293 40295
+ 39732 39762
+ 39733 39784
= 40297 40298
+ 38944 8
+ 38944 1
+ 5 40301
= 40300 40302
all 40303
spec 34 39707 3976
spec 40304 39708 40305
spec 40299 39711 40306
subst 40287 40289 40211 40296 40307
refl 40283
law 40309
subst 40286 40282 40211 40308 40310
+ 39732 39755
+ 39731 39784
= 40312 40313
spec 40304 39706 40305
spec 40314 39892 40315
subst 40281 40283 40212 40311 40316
refl 40277
law 40318
subst 40280 40276 40212 40317 40319
+ 39732 39748
+ 39729 39784
= 40321 40322
spec 40304 64 40305
spec 40323 40203 40324
subst 40275 40277 40213 40320 40325
refl 40271
law 40327
subst 40274 40270 40213 40326 40328
+ 40128 1
+ 17 39784
= 40330 40331
spec 39021 39707 39022
spec 40332 40204 40333
subst 40209 40271 40214 40329 40334
subst 40209 40214 40126 40269 40335
* 51 39772
* 40195 39772
+ 40337 40338
* 51 40128
* 40199 40128
+ 40340 40341
= 40342 1
+ 39772 40338
+ 40128 40341
= 40345 40330
= 40341 1
+ 39706 39711
+ 40079 40348
+ 39731 39736
+ 40081 40350
= 40351 1
+ 39708 40348
+ 64 40353
+ 39733 40350
+ 39729 40355
= 40356 39748
+ 39733 39755
+ 39731 39762
= 40358 40359
+ 39823 1
+ 5 40361
= 39826 40362
all 40363
spec 34 39708 3976
spec 40364 39706 40365
spec 40360 39711 40366
refl 40354
law 40368
subst 40357 40353 40203 40367 40369
spec 40084 40348 40085
subst 40352 40354 40204 40370 40371
* 21389 39772
+ 40089 40373
* 5 40128
* 40198 40128
+ 40375 40376
= 40377 1
+ 40079 40373
+ 40081 40376
= 40380 40082
= 40376 1
* 21389 5
* 21389 39707
+ 40383 40384
* 40198 17
* 40198 39732
+ 40386 40387
= 40388 1
+ 39706 40384
+ 39731 40387
= 40391 39755
= 40387 1
* 112 39707
* 1 40394
* 127 39732
* 5 40396
= 40397 59
= 40396 1
* 348 112
* 39700 127
= 40401 32703
refl 40400
law 40403
subst 40402 348 39707 40100 40404
= 1 40401
* 39700 1
* 127 292
= 40407 40408
all 39590
spec 86 112 3976
spec 40410 17 40411
spec 40409 112 40412
subst 40406 40400 40394 40413 40404
subst 40399 40400 39948 40405 40414
subst 40399 39948 39710 39962 40415
refl 40395
law 40417
subst 40398 40394 39710 40416 40418
* 40198 1
* 5 39576
= 40420 40421
spec 85 112 39573
spec 40422 39707 40423
subst 40393 40395 39711 40419 40424
refl 40390
law 40426
subst 40392 40384 39711 40425 40427
+ 1 40387
= 40388 40429
= 40386 1
* 1 148
* 5 146
= 40433 59
spec 40098 5 40099
refl 40432
law 40436
subst 40434 148 39705 40435 40437
spec 40422 5 40423
subst 40431 40432 39706 40438 40439
refl 40385
law 40441
subst 40430 40383 39706 40440 40442
subst 40389 40390 40348 40428 40443
* 40198 25
+ 40386 40420
= 40445 40446
* 17 364
* 40448 8
* 40448 5
* 40448 1
+ 40450 40451
= 40449 40452
all 40453
spec 74 21389 3976
spec 40454 5 40455
spec 40447 39707 40456
subst 40382 40385 40348 40444 40457
refl 40379
law 40459
subst 40381 40373 40348 40458 40460
+ 1 40376
= 40377 40462
refl 40374
law 40464
subst 40463 40089 40079 40094 40465
subst 40378 40379 40349 40461 40466
* 40199 1
+ 59 40420
= 40468 40469
spec 79 21389 39195
spec 40470 39772 40471
subst 40347 40374 40349 40467 40472
subst 40347 40349 40204 40372 40473
refl 40344
law 40475
subst 40346 40338 40204 40474 40476
+ 1 40341
= 40342 40478
= 40340 1
* 51 39707
+ 21256 40481
* 51 39732
+ 21233 40483
= 40484 1
+ 5 40481
+ 17 40483
= 40487 25
spec 56 39707 3976
refl 40486
law 40490
subst 40488 40481 39707 40489 40491
+ 1 40483
= 40484 40493
spec 56 5 3976
refl 40482
law 40496
subst 40494 21256 5 40495 40497
subst 40485 40486 39772 40492 40498
* 51 25
+ 21233 55
= 40500 40501
spec 21259 5 21260
spec 40502 39707 40503
subst 40480 40482 39772 40499 40504
refl 40339
law 40506
subst 40479 40337 39772 40505 40507
subst 40343 40344 40205 40477 40508
* 40200 1
+ 55 40468
= 40510 40511
spec 21279 40195 21280
spec 40512 39772 40513
subst 40202 40339 40205 40509 40514
subst 40202 40205 40126 40336 40515
* 40196 445
* 40200 39701
= 40518 40510
refl 40517
law 40520
subst 40519 445 39772 40104 40521
* 1 39701
= 39702 40523
= 666 1
+ 40195 51
+ 40199 51
= 40527 1
+ 51 21389
+ 1 40529
+ 5 216
= 40531 11820
spec 34 1 3976
spec 33 51 40533
spec 40532 21389 40534
+ 21389 51
+ 1 40536
+ 40198 51
+ 5 40538
= 40539 8
+ 40198 1
+ 1 40198
= 40541 40542
spec 15 21389 3976
spec 40543 51 40544
refl 40537
law 40546
subst 40540 40536 40529 40545 40547
+ 40199 1
+ 5 40541
= 40549 40550
spec 22 21389 39064
spec 40551 51 40552
subst 40528 40537 40530 40548 40553
subst 40528 40530 40196 40535 40554
s 40195
= 1 40527
+ 40195 0
s 40558
+ 40199 0
s 40560
= 40561 193
add0 40195
law 40563
refl 40559
law 40565
subst 40562 40558 40195 40564 40566
addS 40195 0
law 40568
subst 40528 40559 40556 40567 40569
refl 40526
law 40571
subst 40557 40526 40556 40570 40572
= 666 193
= 568 1
* 18428 1
* 11776 5
= 40577 1
+ 55 292
+ 21256 39923
= 40580 1
+ 1 292
+ 5 39923
= 40583 8
spec 40098 1 40099
refl 40582
law 40586
subst 40584 292 21389 40585 40587
+ 1 39923
= 40580 40589
refl 40579
law 40591
subst 40590 55 1 39635 40592
subst 40581 40582 40195 40588 40593
* 11776 1
+ 55 39576
= 40595 40596
spec 21279 112 21280
spec 40597 1 40598
subst 40578 40579 40195 40594 40599
= 568 64
refl 227
law 40602
subst 40601 222 18428 18526 40603
subst 40575 40576 40195 40600 40604
refl 444
law 40606
subst 40574 227 40195 40605 40607
subst 40525 40556 40526 40573 40608
subst 40525 40526 40196 40555 40609
refl 446
law 40611
subst 40524 444 40196 40610 40612
subst 40194 40517 40197 40522 40613
subst 40194 40197 40126 40516 40614
refl 447
law 40616
subst 40193 446 40126 40615 40617
subst 39704 40127 39717 40192 40618
subst 39704 39717 451 40122 40619
gen 40620
gen 40621
gen 40622
gen 40623
mp 456 39699 40624
intro 40625
imp 423 38483
all 40627
imp 40628 89
all 40629
imp 40630 89
imp 204 40631
all 40632
spec 40632 1 3976
spec 92 1 3976
mp 92 40634 40635
intro 40636
imp 226 38483
all 40638
imp 40639 89
all 40640
imp 40641 89
imp 379 40642
imp 40632 40643
all 40644
imp 4472 434
all 40646
imp 40647 89
all 40648
imp 40649 89
imp 97 40650
ind 40632
* 6 112
s 40653
* 40654 1
* 242 0
s 40656
= 40655 40657
imp 40658 89
all 40659
imp 40660 89
imp 4472 40661
all 40662
spec 40648 0 3976
spec 181 1 3976
imp 97 186
imp 35227 40666
spec 15945 0 15946
spec 40667 1 40668
mp 4472 40669 3976
spec 97 1 3976
mp 97 40670 40671
mp 180 40665 40672
intro 40673
dne 40674
intro 40675
gen 40676
mp 40663 40664 40677
intro 40678
intro 40679
mp 40651 40652 40680
mp 379 19075 3976
mp 204 3976 40682
* 37221 17
s 40684
= 38493 40685
imp 40686 89
all 40687
imp 40688 89
imp 6751 40689
all 40690
imp 40691 89
all 40692
imp 40693 89
* 384 5
= 40695 38695
imp 40696 89
all 40697
imp 40698 89
imp 40699 89
all 40700
= 113 112
imp 40702 89
all 40703
imp 40704 89
* 514 5
= 40706 38706
imp 40707 89
all 40708
imp 40709 89
imp 40710 89
all 40711
imp 40712 89
imp 15057 40713
imp 38634 40714
imp 37219 40715
imp 37212 40716
imp 24902 37269
imp 283 40718
all 40719
* 685 5
s 38731
= 40721 40722
imp 40723 89
all 40724
imp 40725 89
imp 40726 89
all 40727
imp 40728 89
imp 379 40729
imp 37346 40730
imp 40720 40731
imp 37265 40732
all 40733
= 216 519
imp 40735 89
all 40736
imp 40737 89
= 59 690
imp 40739 89
all 40740
imp 40741 89
imp 363 40742
imp 283 40743
all 40744
* 734 5
* 34296 1
s 40747
= 40746 40748
imp 40749 89
all 40750
imp 40751 89
imp 40752 89
all 40753
imp 40754 89
imp 379 40755
imp 375 40756
imp 40745 40757
imp 40738 40758
all 40759
all 40760
spec 400 112 3976
spec 40761 17 40762
spec 40734 17 40763
spec 40717 5 40764
mp 359 40765 3976
mp 371 40766 3976
spec 92 17 3976
mp 40705 40767 40768
mp 756 40769 3976
* 38832 17
s 40771
= 38860 40772
imp 40773 89
all 40774
imp 40775 89
imp 6770 40776
all 40777
imp 40778 89
all 40779
imp 40780 89
* 32450 1
* 37506 17
s 40783
= 40782 40784
imp 40785 89
all 40786
imp 40787 89
imp 6988 40788
all 40789
imp 40790 89
all 40791
imp 40792 89
* 127 40772
+ 40794 17
* 38832 40795
s 40796
= 38860 40797
imp 40798 89
all 40799
imp 40800 89
imp 6770 40801
all 40802
* 17 38695
+ 40804 1
spec 40791 40805 3976
* 734 1
= 40807 5
imp 40808 89
all 40809
imp 40810 89
s 38936
* 38542 40812
* 112 40812
+ 40814 5
* 37221 40815
s 40816
= 1 40797
* 38832 1
s 40819
* 127 40820
+ 40821 1
* 38832 40822
s 40823
* 38834 40820
= 40824 40825
* 37506 1
s 40827
* 5 40828
+ 40829 1
* 37506 40830
s 40831
* 37506 5
s 40833
* 40834 40828
= 40832 40835
all 40836
spec 411 37221 3976
spec 40837 112 40838
spec 40826 5 40839
refl 40817
law 40841
subst 40818 40817 40813 40840 40842
* 38834 40772
= 38860 40844
imp 40845 89
all 40846
imp 40847 89
* 37506 364
s 40849
= 40807 40850
imp 40851 89
all 40852
imp 40853 89
* 40850 5
= 40807 40855
imp 40856 89
all 40857
imp 40858 89
imp 40854 40859
= 38786 17
imp 40861 89
all 40862
imp 40863 89
= 38786 69
imp 40865 89
all 40866
imp 40867 89
imp 40864 40868
all 40869
* 193 512
s 40871
spec 303 40872 3976
spec 40870 38542 40873
spec 40860 40812 40874
= 40782 40850
imp 40876 89
all 40877
imp 40878 89
imp 1667 40879
spec 40880 1 3976
spec 209 127 38432
spec 305 127 30331
mp 6770 40883 3976
mp 24659 40882 40884
mp 23588 40885 3976
mp 1395 40881 40886
mp 38864 40875 40887
mp 40848 3976 40888
intro 40889
* 37506 112
s 40891
* 40850 40892
= 40782 40893
imp 40894 89
all 40895
imp 40896 89
* 1264 690
s 40898
* 40899 1
= 40900 5
imp 40901 89
all 40902
imp 40903 89
* 40812 38542
= 1 40844
* 38834 1
* 1 38834
= 40907 40908
spec 66 38542 3976
spec 40909 40812 40910
refl 40813
law 40912
subst 40906 40813 40905 40911 40913
* 36409 1
= 40915 40772
imp 40916 89
all 40917
imp 40918 89
= 40900 40892
imp 40920 89
all 40921
imp 40922 89
* 40892 5
= 40900 40924
imp 40925 89
all 40926
imp 40927 89
imp 40923 40928
* 1725 739
s 40930
* 40931 1
= 40932 17
imp 40933 89
all 40934
imp 40935 89
= 40932 69
imp 40937 89
all 40938
imp 40939 89
imp 40936 40940
all 40941
spec 303 35431 3976
spec 40942 40812 40943
spec 40929 38542 40944
* 35431 17
= 40946 40812
spec 40917 17 3976
mp 40947 40948 3976
intro 40949
mp 40919 40945 40950
subst 40904 40905 40813 40914 40951
subst 40897 127 1 23594 40952
mp 40848 3976 40953
intro 40954
mp 23588 40890 40955
intro 40956
dne 40957
subst 40811 40813 40817 40843 40958
intro 40959
gen 40960
mp 40803 40806 40961
intro 40962
mp 40793 3976 40963
intro 40964
gen 40965
mp 40698 3976 40966
intro 40967
dne 40968
mp 40781 3976 40969
intro 40970
gen 40971
mp 40701 40770 40972
intro 40973
dne 40974
mp 40694 3976 40975
intro 40976
gen 40977
mp 40630 40683 40978
intro 40979
dne 40980
intro 40981
intro 40982
gen 40983
mp 40645 40681 40984
mp 40633 40637 40985
intro 40986
intro 40987
gen 40988
gen 40989
mp 443 40626 40990
intro 40991
s 148
* 17 40993
+ 40994 5
* 112 40995
s 40996
= 40997 1
* 17 17
* 5 40999
* 1 41000
* 1 17
+ 41002 39729
+ 41001 41003
+ 51 41004
s 348
* 41006 40993
= 1 41007
= 41007 1
+ 51 39729
+ 51 41002
* 41010 41011
+ 51 39707
+ 51 39705
* 41013 41014
= 41015 1
+ 41001 39729
+ 41011 41017
* 5 39710
+ 41019 39707
+ 41014 41020
= 41021 1
+ 41002 41017
+ 51 41023
+ 39705 41020
+ 51 41025
= 41026 216
+ 41019 1
+ 39705 41028
+ 39705 1
+ 41019 41030
= 41029 41031
+ 39730 8
+ 39730 1
+ 5 41034
= 41033 41035
all 41036
spec 34 41002 3976
spec 41037 41001 41038
spec 41032 39729 41039
refl 41024
law 41041
subst 41027 41023 41004 41040 41042
+ 41014 1
+ 51 41030
= 41044 41045
spec 11822 41002 11823
spec 41046 41017 41047
subst 41022 41024 41005 41043 41048
* 51 41011
* 39729 41011
+ 41050 41051
* 51 41014
* 39707 41014
+ 41053 41054
= 41055 1
+ 41011 41051
+ 41014 41054
= 41058 41044
= 41054 1
+ 39729 41001
+ 39707 1
+ 1 39707
= 41062 41063
spec 15 39729 3976
spec 41064 41001 41065
* 39729 41002
+ 40020 41067
* 39707 51
* 39707 39705
+ 41069 41070
= 41071 1
+ 39729 41067
+ 39707 41070
= 41074 41062
= 41070 1
* 1 40999
* 5 41077
* 5 39709
* 17 41079
= 41080 1
* 64 40999
spec 40029 40999 40030
* 59 40999
* 69 39709
* 1 39709
= 41085 41086
= 70 41002
spec 66 5 3976
spec 41088 1 41089
refl 41084
law 41091
subst 41087 59 64 41090 41092
= 1 41085
* 148 1
* 112 59
= 41095 41096
all 41097
spec 86 5 3976
spec 41098 1 41099
spec 84 40999 41100
subst 41094 41084 41078 41101 41092
subst 41081 41084 41082 41093 41102
subst 41081 41082 41001 41083 41103
* 17 41002
* 5 41105
* 112 39705
* 17 41107
= 41108 70
= 41107 1
* 41002 17
* 39705 1
* 5 292
= 41112 41113
spec 85 17 39573
spec 41114 17 41115
* 70 17
* 148 112
= 41118 21389
= 292 21389
spec 66 17 3976
spec 41120 1 41121
refl 41117
law 41123
subst 41119 70 41002 41122 41124
= 1 41118
spec 39959 1 39960
spec 41097 17 41127
subst 41126 41117 41105 41128 41124
subst 41110 41117 41111 41125 41129
subst 41110 41111 41077 41116 41130
refl 41106
law 41132
subst 41109 41105 41077 41131 41133
* 17 292
= 40047 41135
spec 41098 17 41099
spec 41136 41002 41137
subst 41076 41106 41078 41134 41138
subst 41076 41078 41001 41104 41139
refl 41073
law 41141
subst 41075 41067 41001 41140 41142
+ 1 41070
= 41071 41144
spec 53 39729 3976
refl 41068
law 41147
subst 41145 40020 39729 41146 41148
subst 41072 41073 41061 41143 41149
* 39707 216
+ 41069 40047
= 41151 41152
* 39732 8
* 39732 5
+ 41155 39953
= 41154 41156
all 41157
spec 74 39729 3976
spec 41158 51 41159
spec 41153 41002 41160
subst 41060 41068 41061 41150 41161
subst 41060 41061 41017 41066 41162
refl 41057
law 41164
subst 41059 41051 41017 41163 41165
+ 1 41054
= 41055 41167
= 41053 1
* 51 41002
+ 21232 41170
* 51 39705
+ 21232 41172
= 41173 1
+ 51 41170
+ 51 41172
= 41176 216
spec 56 41002 3976
refl 41175
law 41179
subst 41177 41170 41002 41178 41180
+ 1 41172
= 41173 41182
refl 41171
law 41184
subst 41183 21232 51 21247 41185
subst 41174 41175 41011 41181 41186
spec 21254 41002 21261
subst 41169 41171 41011 41187 41188
refl 41052
law 41190
subst 41168 41050 41011 41189 41191
subst 41056 41057 41018 41166 41192
* 41013 1
+ 55 40047
= 41194 41195
spec 21279 39729 21280
spec 41196 41011 41197
subst 41016 41052 41018 41193 41198
subst 41016 41018 41005 41049 41199
* 41010 402
* 41013 40993
= 41202 41194
= 40993 1
+ 41002 51
+ 1 39705
= 41030 41206
spec 15 41002 3976
spec 41207 51 41208
s 41002
+ 39705 51
= 1 41211
= 41211 1
+ 41002 0
s 41214
+ 39705 0
s 41216
= 41217 193
add0 41002
law 41219
refl 41215
law 41221
subst 41218 41214 41002 41220 41222
addS 41002 0
law 41224
subst 41213 41215 41210 41223 41225
refl 41205
law 41227
subst 41212 41205 41210 41226 41228
= 40993 193
refl 402
law 41231
subst 41230 70 41002 41122 41232
subst 41204 41210 41205 41229 41233
subst 41204 41205 41011 41209 41234
refl 41201
law 41236
subst 41203 402 41011 41235 41237
* 1 40993
= 41007 41239
= 41006 1
+ 39729 51
spec 41064 51 41065
s 39729
+ 39707 51
= 1 41245
= 41245 1
+ 39729 0
s 41248
+ 39707 0
s 41250
= 41251 193
add0 39729
law 41253
refl 41249
law 41255
subst 41252 41248 39729 41254 41256
addS 39729 0
law 41258
subst 41247 41249 41244 41257 41259
refl 41242
law 41261
subst 41246 41242 41244 41260 41262
= 41006 193
spec 41120 5 41121
refl 407
law 41266
subst 41264 69 39729 41265 41267
subst 41241 41244 41242 41263 41268
subst 41241 41242 41010 41243 41269
refl 408
law 41271
subst 41240 407 41010 41270 41272
subst 41009 41201 41012 41238 41273
subst 41009 41012 41005 41200 41274
subst 41008 408 41005 41275 41272
+ 41004 51
+ 39705 39707
+ 41019 41278
+ 41279 51
= 41280 1
+ 51 41003
+ 41001 41282
+ 41019 216
+ 51 41028
= 41284 41285
* 17 39735
+ 41287 8
+ 41287 1
+ 5 41289
= 41288 41290
all 41291
spec 34 41001 3976
spec 41292 51 41293
spec 41286 41003 41294
+ 41003 51
+ 41001 41296
+ 41278 51
+ 41019 41298
= 41299 41028
= 41298 1
+ 41002 41010
+ 39705 216
= 41303 41045
spec 41037 51 41038
spec 41304 39729 41305
+ 41002 41242
+ 39705 41245
= 41308 41030
refl 41307
law 41310
subst 41309 41242 41010 41243 41311
+ 41278 1
+ 39705 41062
= 41313 41314
+ 39730 5
+ 41316 1
= 41317 41033
all 41318
spec 23 41002 3976
spec 41319 39729 41320
spec 41315 51 41321
subst 41301 41307 41302 41312 41322
subst 41301 41302 41282 41306 41323
refl 41297
law 41325
subst 41300 41296 41282 41324 41326
+ 41279 1
+ 41019 41313
= 41328 41329
+ 41287 5
+ 41331 1
= 41332 41288
all 41333
spec 23 41001 3976
spec 41334 41003 41335
spec 41330 51 41336
subst 41281 41297 41283 41327 41337
subst 41281 41283 41005 41295 41338
s 41004
= 1 41280
+ 41004 0
s 41342
+ 41279 0
s 41344
= 41345 193
add0 41004
law 41347
refl 41343
law 41349
subst 41346 41342 41004 41348 41350
addS 41004 0
law 41352
subst 41281 41343 41340 41351 41353
refl 41277
law 41355
subst 41341 41277 41340 41354 41356
= 40997 193
= 40996 1
* 1 39729
+ 41360 5
+ 1 41361
* 17 41362
* 5 39707
+ 41364 17
+ 5 41365
* 112 41366
= 41367 1
* 17 41361
+ 70 41369
* 112 41365
+ 148 41371
= 41372 1
+ 41002 41369
+ 39705 41371
= 41375 41030
= 41371 1
* 17 41360
+ 41378 69
* 112 41364
+ 41380 348
= 41381 1
+ 41001 69
+ 41019 348
= 41384 41028
refl 41383
law 41386
subst 41385 69 39729 41265 41387
+ 1 348
= 41381 41389
= 41380 1
* 17 39729
* 1 41392
* 5 40394
= 41394 59
= 40394 1
* 39729 17
spec 41136 17 41137
* 69 17
= 40400 21389
refl 41399
law 41401
subst 41400 69 39729 41265 41402
= 1 40400
* 348 1
* 112 70
= 41405 41406
spec 39959 5 39960
spec 41407 17 41408
subst 41404 41399 41392 41409 41402
subst 41396 41399 41397 41403 41410
subst 41396 41397 41000 41398 41411
refl 41393
law 41413
subst 41395 41392 41000 41412 41414
* 41002 39729
spec 41114 39729 41115
* 70 39729
* 148 39707
= 41419 39708
refl 41418
law 41421
subst 41420 70 41002 41122 41422
= 1 41419
spec 41097 39729 41127
subst 41424 41418 41378 41425 41422
subst 41391 41418 41416 41423 41426
subst 41391 41416 41393 41417 41427
subst 41391 41393 41001 41415 41428
refl 41379
law 41430
subst 41390 41378 41001 41429 41431
subst 41382 41383 41017 41388 41432
+ 41364 1
* 112 41434
+ 41380 292
= 41435 41436
spec 39926 41360 39927
spec 41437 5 41438
subst 41377 41379 41017 41433 41439
refl 41374
law 41441
subst 41376 41369 41017 41440 41442
+ 1 41371
= 41372 41444
refl 41370
law 41446
subst 41445 70 41002 41122 41447
subst 41373 41374 41023 41443 41448
spec 39926 1 39927
spec 39131 41361 41450
subst 41368 41370 41023 41449 41451
subst 41368 41023 41004 41040 41452
= 40996 292
= 40995 1
+ 41361 1
+ 41365 5
= 41457 1
+ 41360 13
+ 41364 8
+ 5 41434
= 41460 41461
* 17 39732
+ 41463 8
+ 41463 1
+ 5 41465
= 41464 41466
all 41467
spec 34 41360 3976
spec 41468 1 41469
spec 41462 5 41470
+ 41360 8
+ 41364 18
= 41473 41434
refl 41472
law 41475
subst 41474 8 13 39291 41476
+ 41365 1
+ 41364 25
= 41478 41479
+ 41463 5
+ 41481 1
= 41482 41464
all 41483
spec 23 41360 3976
spec 41484 5 41485
spec 41480 1 41486
subst 41458 41472 41459 41477 41487
subst 41458 41459 41362 41471 41488
= 40995 13
= 40994 1
* 5 41011
* 17 41014
= 41493 1
+ 5 41360
spec 18119 41360 18120
* 5 41002
+ 39115 41497
* 17 39705
+ 39118 41499
= 41500 1
+ 5 41497
+ 17 41499
= 41503 25
= 41499 1
* 64 17
spec 40029 17 40030
* 59 17
* 69 112
= 41509 21389
refl 41508
law 41511
subst 41510 59 64 41090 41512
= 1 41509
spec 84 17 41100
subst 41514 41508 41497 41515 41512
subst 41505 41508 41506 41513 41516
subst 41505 41506 41360 41507 41517
refl 41502
law 41519
subst 41504 41497 41360 41518 41520
+ 1 41499
= 41500 41522
refl 41498
law 41524
subst 41523 39115 5 39141 41525
subst 41501 41502 41495 41521 41526
spec 39148 41002 39149
subst 41494 41498 41495 41527 41528
subst 41494 41495 41361 41496 41529
= 40994 70
refl 403
law 41532
subst 41531 402 41011 41235 41533
subst 41491 41492 41361 41530 41534
refl 404
law 41536
subst 41490 403 41361 41535 41537
subst 41455 41456 41362 41489 41538
refl 405
law 41540
subst 41454 404 41362 41539 41541
subst 41359 41363 41004 41453 41542
refl 406
law 41544
subst 41358 405 41004 41543 41545
subst 40998 41340 41277 41357 41546
subst 40998 41277 41005 41339 41547
subst 40998 41005 408 41276 41548
gen 41549
gen 41550
gen 41551
mp 412 40992 41552
intro 41553
* 34234 5
* 35431 1
s 41556
= 41555 41557
imp 41558 89
all 41559
imp 41560 89
imp 41561 89
all 41562
imp 41563 89
= 58 364
imp 41565 89
all 41566
spec 37218 193 3976
mp 220 41568 6009
spec 16933 112 16934
+ 193 5
= 41571 17
spec 421 5 3976
+ 6 17
= 41574 1
+ 51 13
+ 168 5
= 1 41577
= 41577 1
+ 18537 5
= 41580 1
+ 51 18
= 41582 216
refl 11820
law 41584
subst 41583 8 13 39291 41585
+ 18537 1
+ 51 25
= 41587 41588
spec 11822 5 11823
spec 41589 1 41590
subst 41581 11820 41576 41586 41591
= 41577 13
refl 7
law 41594
subst 41593 6 11818 18141 41595
subst 41579 11819 41576 41592 41596
subst 41578 7 41576 41597 41595
+ 216 5
spec 11822 1 11823
spec 11821 5 41600
= 41574 42
spec 15 1 3976
spec 14 51 41603
= 1 18118
= 18118 1
s 18186
= 18126 193
add0 1
law 41609
refl 41607
law 41611
subst 41608 18186 1 41610 41612
addS 1 0
law 41614
subst 41606 41607 193 41613 41615
refl 31692
law 41617
subst 41605 31692 193 41616 41618
subst 20756 31692 216 41604 41619
refl 41571
law 41621
subst 41602 193 216 41620 41622
subst 41575 41599 41576 41601 41623
subst 41575 41576 7 41598 41624
subst 41575 7 17 3976 41625
mp 41572 41573 41626
intro 41627
mp 423 41570 41628
mp 19196 41629 3976
mp 15057 41569 41630
* 37367 5
s 40915
= 41632 41633
imp 41634 89
all 41635
imp 41636 89
imp 41637 89
all 41638
imp 41639 89
* 34234 1
* 34233 34233
* 34233 41642
s 41643
= 41641 41644
imp 41645 89
all 41646
= 216 34233
imp 41648 89
all 41649
imp 41650 89
spec 346 380 3976
= 216 568
imp 41653 89
all 41654
imp 41655 89
imp 283 41656
imp 38642 41657
spec 290 168 3976
spec 41658 364 41659
mp 38638 41660 38673
mp 37265 41661 3976
mp 41651 41652 41662
* 563 690
s 41664
* 41665 5
s 40900
= 41666 41667
imp 41668 89
all 41669
imp 41670 89
imp 41671 89
all 41672
imp 41673 89
* 561 17
* 561 37366
* 41675 41676
+ 41677 5
* 37367 41678
= 41679 41633
imp 41680 89
all 41681
imp 41682 89
* 222 5
* 222 34233
* 41684 41685
+ 41686 1
spec 41672 41687 3976
* 34234 41687
* 35431 41686
s 41690
= 41689 41691
spec 41681 41686 3976
= 41679 1
* 34234 41686
+ 41695 41641
* 37367 41677
+ 41697 41632
= 41698 1
+ 41695 41644
* 37366 37366
* 37366 41701
s 41702
+ 41697 41703
= 41704 1
* 513 41686
s 41706
+ 41695 41707
* 35712 41677
s 41709
+ 41697 41710
= 41711 1
+ 34234 513
* 41713 41686
s 41714
+ 37367 35712
* 41716 41677
s 41717
* 1 41677
s 41719
= 41718 41720
= 1 36409
= 36409 1
* 18159 512
s 41724
* 18279 519
s 41726
= 41727 1
+ 34233 513
s 41729
= 1 41716
+ 37367 1
+ 37366 1
s 41733
= 41732 41734
spec 11 34233 3976
spec 41735 513 41736
refl 41713
law 41738
subst 41731 41713 41730 41737 41739
= 41727 193
* 18279 1
+ 571 227
= 41742 41743
* 36249 1
+ 37937 59
= 41745 41746
all 41747
spec 80 222 3976
spec 41748 168 41749
spec 41744 512 41750
refl 41725
law 41752
subst 41741 41724 41729 41751 41753
subst 41728 41730 41713 41740 41754
s 31076
= 36409 41756
= 1 18279
addS 222 17
law 41759
subst 41758 18159 18075 41760 18590
= 1 18381
subst 41762 18074 127 3976 18528
subst 15330 127 18074 41763 15519
subst 11830 18075 18159 41761 41764
refl 35431
law 41766
subst 41757 561 18159 41765 41767
subst 41723 41725 41713 41755 41768
subst 41722 35431 41713 41769 41767
refl 41715
law 41771
subst 41721 41713 35431 41770 41772
+ 41695 41706
s 41774
+ 41697 41709
s 41776
= 41777 193
= 1 41717
* 41716 1
* 37367 1
* 35712 1
+ 41781 41782
= 41780 41783
+ 41665 5
* 41785 1
* 41665 1
+ 41787 59
= 41786 41788
all 41789
spec 80 34234 3976
spec 41790 513 41791
spec 41784 41686 41792
refl 41714
law 41794
subst 41779 41714 41774 41793 41795
refl 41775
law 41797
subst 41778 41774 41714 41796 41798
addS 41695 41706
law 41800
subst 41712 41775 41715 41799 41801
subst 41712 41715 41691 41773 41802
+ 41697 193
= 41704 41804
= 1 41709
= 41709 1
* 168 41684
* 512 41685
* 41808 41809
* 519 41676
* 1 41811
= 41812 41702
* 222 41675
= 1 41814
= 41814 1
* 168 5
* 222 41817
* 222 17
* 561 41819
= 41820 571
refl 41818
law 41822
subst 41821 41817 512 3976 41823
+ 41364 39705
+ 39729 41825
+ 5 41826
= 1 41820
= 41820 1
+ 5 39729
* 18428 41830
* 11776 39712
= 41832 1
+ 41830 41825
+ 39712 1
+ 17 41062
= 41835 41836
spec 39021 39729 39022
spec 41837 41825 41838
* 51 41830
* 112 41830
+ 41840 41841
* 51 39712
* 127 39712
+ 41843 41844
= 41845 1
+ 41830 41841
+ 39712 41844
= 41848 41835
= 41844 1
+ 39705 41364
+ 1 39730
= 41034 41852
spec 15 39705 3976
spec 41853 41364 41854
* 112 39729
+ 148 41856
* 127 39707
+ 146 41858
= 41859 1
+ 39705 41856
+ 39730 41858
= 41862 41034
= 41858 1
* 5 348
* 17 39700
= 41866 70
refl 41865
law 41868
subst 41867 348 39707 40100 41869
* 39705 17
* 39730 1
* 17 39576
= 41872 41873
spec 41098 112 41099
spec 41874 17 41875
* 148 17
* 146 112
= 41878 21389
refl 41877
law 41880
subst 41879 148 39705 40435 41881
= 1 41878
* 146 1
* 127 70
= 41884 41885
spec 40410 5 40411
spec 41886 17 41887
subst 41883 41877 41856 41888 41881
subst 41864 41877 41871 41882 41889
subst 41864 41871 41865 41876 41890
subst 41864 41865 41364 41870 41891
refl 41861
law 41893
subst 41863 41856 41364 41892 41894
+ 1 41858
= 41859 41896
refl 41857
law 41898
subst 41897 148 39705 40435 41899
subst 41860 41861 41851 41895 41900
* 127 25
+ 146 39576
= 41902 41903
* 364 8
+ 39578 39270
= 41905 41906
all 41907
spec 74 112 3976
spec 41908 5 41909
spec 41904 39729 41910
subst 41850 41857 41851 41901 41911
subst 41850 41851 41825 41855 41912
refl 41847
law 41914
subst 41849 41841 41825 41913 41915
+ 1 41844
= 41845 41917
= 41843 1
* 51 39729
+ 21256 41920
+ 21233 40481
= 41922 1
+ 5 41920
+ 17 40481
= 41925 25
spec 56 39729 3976
refl 41924
law 41928
subst 41926 41920 39729 41927 41929
+ 1 40481
= 41922 41931
refl 41921
law 41933
subst 41932 21256 5 40495 41934
subst 41923 41924 41830 41930 41935
spec 40502 39729 40503
subst 41919 41921 41830 41936 41937
refl 41842
law 41939
subst 41918 41840 41830 41938 41940
subst 41846 41847 41834 41916 41941
spec 40597 41830 40598
subst 41833 41842 41834 41942 41943
subst 41833 41834 41827 41839 41944
* 18428 41817
* 11776 41819
= 41947 40595
= 41819 1
* 18537 5
* 18428 17
= 41951 1
+ 21256 69
+ 21233 348
= 41954 1
+ 5 69
+ 17 348
= 41957 25
refl 41956
law 41959
subst 41958 69 39729 41265 41960
= 41954 41389
refl 41953
law 41963
subst 41962 21256 5 40495 41964
subst 41955 41956 41830 41961 41965
= 40576 40579
spec 21279 17 21280
spec 41967 5 41968
subst 41952 41953 41830 41966 41969
= 41819 41002
refl 41817
law 41972
subst 41971 168 18537 18583 41973
subst 41949 41950 41830 41970 41974
refl 41946
law 41976
subst 41948 41817 41830 41975 41977
* 1 41819
= 41820 41979
subst 41980 222 18428 18526 41823
subst 41829 41946 41831 41978 41981
subst 41829 41831 41827 41945 41982
subst 41828 41818 41827 41983 41823
+ 5 39705
* 18537 41985
+ 17 39730
* 18428 41987
= 41988 1
+ 39729 41364
+ 41985 41990
+ 39707 41463
+ 41987 41992
= 41993 1
+ 39705 41990
+ 5 41995
+ 39730 41992
+ 17 41997
= 41998 25
= 41997 1
+ 39729 41851
+ 39730 41463
+ 39707 42002
= 42003 41062
refl 42001
law 42005
subst 42004 41851 41825 41855 42006
+ 39730 41062
+ 39707 41034
= 42008 42009
+ 39839 8
+ 39839 1
+ 5 42012
= 42011 42013
all 42014
spec 34 39705 3976
spec 42015 39729 42016
spec 42010 41364 42017
subst 42000 42001 41826 42007 42018
refl 41996
law 42020
subst 41999 41995 41826 42019 42021
+ 41987 1
+ 17 41034
= 42023 42024
spec 39021 39705 39022
spec 42025 41990 42026
subst 41994 41996 41827 42022 42027
* 51 41985
* 17 41985
+ 42029 42030
* 51 41987
* 112 41987
+ 42032 42033
= 42034 1
+ 41985 42030
+ 41987 42033
= 42037 42023
= 42033 1
+ 69 41499
* 112 39730
+ 348 42041
= 42042 1
+ 39729 41499
+ 39707 42041
= 42045 41062
= 42041 1
* 39729 112
spec 41136 112 41137
* 348 127
= 42050 32703
refl 41509
law 42052
subst 42051 69 39729 41265 42053
= 1 42050
spec 41407 112 41408
subst 42055 41509 41499 42056 42053
subst 42047 41509 42048 42054 42057
subst 42047 42048 41364 42049 42058
refl 42044
law 42060
subst 42046 41499 41364 42059 42061
+ 1 42041
= 42042 42063
refl 42040
law 42065
subst 42064 69 39729 41265 42066
subst 42043 42044 41990 42062 42067
* 112 25
+ 348 292
= 42069 42070
spec 39926 5 39927
spec 42071 39705 42072
subst 42039 42040 41990 42068 42073
refl 42036
law 42075
subst 42038 42030 41990 42074 42076
+ 1 42033
= 42034 42078
= 42032 1
+ 21256 41172
* 51 39730
+ 21233 42082
= 42083 1
+ 5 41172
+ 17 42082
= 42086 25
spec 56 39705 3976
refl 42085
law 42089
subst 42087 41172 39705 42088 42090
+ 1 42082
= 42083 42092
refl 42081
law 42094
subst 42093 21256 5 40495 42095
subst 42084 42085 41985 42091 42096
spec 40502 39705 40503
subst 42080 42081 41985 42097 42098
refl 42031
law 42100
subst 42079 42029 41985 42099 42101
subst 42035 42036 41991 42077 42102
spec 41967 41985 41968
subst 41989 42031 41991 42103 42104
subst 41989 41991 41827 42028 42105
* 18537 41684
* 18428 41675
= 42108 40576
= 41675 1
* 18428 5
* 11776 17
= 42112 1
+ 21256 148
+ 21233 146
= 42115 1
+ 5 148
+ 17 146
= 42118 25
refl 42117
law 42120
subst 42119 148 39705 40435 42121
+ 1 146
= 42115 42123
refl 42114
law 42125
subst 42124 21256 5 40495 42126
subst 42116 42117 41985 42122 42127
spec 40597 5 40598
subst 42113 42114 41985 42128 42129
= 41675 41002
refl 41684
law 42132
subst 42131 222 18428 18526 42133
subst 42110 42111 41985 42130 42134
refl 42107
law 42136
subst 42109 41684 41985 42135 42137
* 1 41675
= 41814 42139
refl 41808
law 42141
subst 42140 168 18537 18583 42142
subst 41816 42107 41986 42138 42143
subst 41816 41986 41827 42106 42144
subst 41816 41827 41818 41984 42145
subst 41816 41818 34233 41824 42146
subst 41815 41808 34233 42147 42142
* 37366 1
= 42149 41702
= 1 41811
= 41811 1
* 512 222
* 42153 34233
* 519 561
* 42155 37366
* 1 37366
= 42156 42157
* 519 1
= 42159 31076
spec 66 512 3976
spec 42160 222 42161
refl 42154
law 42163
subst 42158 42153 34233 42162 42164
= 1 42156
* 42155 1
* 519 571
= 42167 42168
* 690 5
* 42170 1
* 690 59
= 42171 42172
all 42173
spec 86 512 3976
spec 42174 222 42175
spec 42169 34233 42176
subst 42166 42154 41809 42177 42164
subst 42152 42154 41642 42165 42178
refl 41809
law 42180
subst 42151 41809 41642 42179 42181
refl 41643
law 42183
subst 42150 41642 41809 42182 42184
subst 41813 34233 41808 42148 42185
* 41675 1
* 35712 42187
* 41814 42159
= 42188 42189
* 36354 59
* 690 1
* 568 42192
= 42191 42193
all 42194
* 37934 59
* 36638 70
= 42196 42197
all 42198
all 42199
spec 354 168 3976
spec 42200 512 42201
spec 42195 41684 42202
spec 42190 41685 42203
subst 41807 41810 41643 42186 42204
refl 41706
law 42206
subst 41806 41706 41643 42205 42207
refl 41700
law 42209
subst 41805 41643 41706 42208 42210
subst 41705 41708 41691 41803 42211
+ 41697 1
= 41698 42213
refl 41696
law 42215
subst 42214 41641 41644 3976 42216
subst 41699 41700 41691 42212 42217
+ 41677 1
* 37367 42219
+ 41697 41781
= 42220 42221
* 41665 8
+ 41666 41787
= 42223 42224
all 42225
spec 74 34234 3976
spec 42226 41686 42227
spec 42222 1 42228
subst 41694 41696 41691 42218 42229
mp 41692 41693 42230
intro 42231
mp 41683 41688 42232
intro 42233
mp 41674 3976 42234
intro 42235
gen 42236
mp 41647 41663 42237
intro 42238
dne 42239
mp 41640 3976 42240
intro 42241
gen 42242
mp 41567 41631 42243
intro 42244
dne 42245
mp 41564 3976 42246
intro 42247
gen 42248
mp 378 3976 42249
intro 42250
dne 42251
intro 42252
intro 42253
intro 42254
intro 42255
gen 42256
gen 42257
gen 42258
gen 42259
mp 401 41554 42260
intro 42261
* 39700 69
= 42263 1
* 112 83
* 112 69
* 127 42266
= 42267 1
* 112 40028
* 146 148
= 1 42270
spec 41886 70 41887
refl 350
law 42273
subst 42271 350 42269 42272 42274
= 42267 39576
= 42266 1
* 17 148
= 1 42278
= 42278 1
= 42278 70
refl 40028
law 42282
subst 42281 70 41002 41122 42283
subst 42280 41497 41360 41518 42284
subst 42279 40028 41360 42285 42283
* 17 64
= 41856 1
* 1 69
= 41865 59
refl 42289
law 42291
subst 42290 69 39729 41265 42292
* 41002 5
spec 41114 5 41115
* 70 5
= 41877 41002
refl 42296
law 42298
subst 42297 70 41002 41122 42299
= 1 41877
spec 41097 5 41127
subst 42301 42296 42287 42302 42299
subst 42288 42296 42294 42300 42303
subst 42288 42294 42289 42295 42304
subst 42288 42289 41360 42293 42305
= 42266 292
refl 83
law 42308
subst 42307 59 64 41090 42309
subst 42277 42287 41360 42306 42310
subst 42277 41360 40028 42286 42311
refl 42265
law 42313
subst 42276 83 40028 42312 42314
subst 42268 42269 350 42275 42315
spec 40409 59 40412
subst 42264 42265 350 42316 42317
gen 42318
gen 42319
gen 42320
gen 42321
mp 355 42262 42322
intro 42323
spec 337 1 3976
mp 283 42325 3976
* 168 1
* 17 40999
s 42328
= 42327 42329
imp 42330 89
all 42331
imp 42332 89
s 59
* 6 42334
= 42335 341
spec 42331 42334 3976
s 64
* 193 42338
* 1 1
* 1 42340
s 42341
= 42339 42342
subst 17967 5 193 3976 17969
s 6
* 6 5
s 42346
* 42345 42347
= 42348 1
+ 42340 42341
+ 42340 42350
+ 42340 42351
+ 1 42352
+ 1 42353
+ 1 42354
+ 51 42355
+ 51 42356
* 193 193
* 193 42358
s 42359
* 6 6
* 6 42361
s 42362
= 1 42363
= 42363 1
+ 42356 51
+ 339 340
+ 339 42367
+ 339 42368
+ 5 42369
+ 5 42370
+ 5 42371
+ 51 42372
+ 42373 51
= 42374 1
+ 42355 51
+ 51 42376
+ 42372 51
+ 51 42378
= 42379 216
= 42378 1
+ 51 42354
+ 1 42382
spec 40532 42354 40534
+ 42354 51
+ 1 42385
+ 42371 51
+ 5 42387
= 42388 8
= 42387 1
+ 51 42353
+ 1 42391
spec 40532 42353 40534
+ 42353 51
+ 1 42394
+ 42370 51
+ 5 42396
= 42397 8
= 42396 1
+ 51 42352
+ 1 42400
spec 40532 42352 40534
+ 42352 51
+ 1 42403
+ 42369 51
+ 5 42405
= 42406 8
= 42405 1
+ 51 42351
+ 42340 42409
+ 339 216
+ 339 1
+ 51 42412
= 42411 42413
+ 40999 8
+ 40999 1
+ 5 42416
= 42415 42417
all 42418
spec 34 42340 3976
spec 42419 51 42420
spec 42414 42351 42421
+ 42351 51
+ 42340 42423
+ 42368 51
+ 339 42425
= 42426 42412
= 42425 1
+ 51 42350
+ 42340 42429
spec 42414 42350 42421
+ 42350 51
+ 42340 42432
+ 42367 51
+ 339 42434
= 42435 42412
= 42434 1
+ 51 42341
+ 42340 42438
spec 42414 42341 42421
+ 42341 51
+ 42340 42441
+ 340 51
+ 339 42443
= 42444 42412
+ 340 1
+ 1 340
= 42446 42447
spec 15 42341 3976
spec 42448 51 42449
refl 42442
law 42451
subst 42445 42441 42438 42450 42452
+ 42367 1
+ 339 42446
= 42454 42455
+ 40999 5
+ 42457 1
= 42458 42415
all 42459
spec 23 42340 3976
spec 42460 42341 42461
spec 42456 51 42462
subst 42437 42442 42439 42453 42463
subst 42437 42439 42429 42440 42464
refl 42433
law 42466
subst 42436 42432 42429 42465 42467
+ 42368 1
+ 339 42454
= 42469 42470
spec 42460 42350 42461
spec 42471 51 42472
subst 42428 42433 42430 42468 42473
subst 42428 42430 42409 42431 42474
refl 42424
law 42476
subst 42427 42423 42409 42475 42477
+ 42369 1
+ 339 42469
= 42479 42480
spec 42460 42351 42461
spec 42481 51 42482
subst 42408 42424 42410 42478 42483
subst 42408 42410 42400 42422 42484
refl 42404
law 42486
subst 42407 42403 42400 42485 42487
+ 42370 1
+ 5 42479
= 42489 42490
spec 22 42352 39064
spec 42491 51 42492
subst 42399 42404 42401 42488 42493
subst 42399 42401 42391 42402 42494
refl 42395
law 42496
subst 42398 42394 42391 42495 42497
+ 42371 1
+ 5 42489
= 42499 42500
spec 22 42353 39064
spec 42501 51 42502
subst 42390 42395 42392 42498 42503
subst 42390 42392 42382 42393 42504
refl 42386
law 42506
subst 42389 42385 42382 42505 42507
+ 42372 1
+ 5 42499
= 42509 42510
spec 22 42354 39064
spec 42511 51 42512
subst 42381 42386 42383 42508 42513
subst 42381 42383 42356 42384 42514
refl 42377
law 42516
subst 42380 42376 42356 42515 42517
+ 42373 1
+ 51 42509
= 42519 42520
spec 11822 42355 11823
spec 42521 51 42522
subst 42375 42377 42357 42518 42523
s 42356
= 1 42374
+ 42356 0
s 42527
+ 42373 0
s 42529
= 42530 193
add0 42356
law 42532
refl 42528
law 42534
subst 42531 42527 42356 42533 42535
addS 42356 0
law 42537
subst 42375 42528 42525 42536 42538
refl 42366
law 42540
subst 42526 42366 42525 42539 42541
= 42363 193
= 42362 1
+ 1 42340
+ 1 42545
+ 51 42546
* 216 42547
+ 5 339
+ 5 42549
+ 51 42550
* 11818 42551
= 42552 1
+ 1 42351
+ 42547 42554
+ 5 42368
+ 42551 42556
= 42557 1
+ 42546 42554
+ 51 42559
+ 42550 42556
+ 51 42561
= 42562 216
= 42561 1
+ 42545 42554
+ 1 42565
+ 42549 42556
+ 5 42567
= 42568 8
= 42567 1
+ 42340 42554
+ 1 42571
+ 339 42556
+ 5 42573
= 42574 8
+ 339 8
+ 5 42412
= 42576 42577
spec 42419 1 42420
spec 42578 42351 42579
refl 42572
law 42581
subst 42575 42571 42353 42580 42582
+ 42549 1
= 42584 42577
spec 22 42340 39064
spec 42585 42554 42586
subst 42570 42572 42354 42583 42587
refl 42566
law 42589
subst 42569 42565 42354 42588 42590
+ 42550 1
+ 5 42584
= 42592 42593
spec 22 42545 39064
spec 42594 42554 42595
subst 42564 42566 42355 42591 42596
refl 42560
law 42598
subst 42563 42559 42355 42597 42599
+ 42551 1
+ 51 42592
= 42601 42602
spec 11822 42546 11823
spec 42603 42554 42604
subst 42558 42560 42356 42600 42605
* 51 42547
* 1 42547
+ 42607 42608
* 51 42551
* 5 42551
+ 42610 42611
= 42612 1
+ 42547 42608
+ 42551 42611
= 42615 42601
= 42611 1
* 1 42546
+ 52 42618
* 5 42550
+ 39115 42620
= 42621 1
+ 1 42618
+ 5 42620
= 42624 8
= 42620 1
* 1 42545
+ 42340 42627
* 5 42549
+ 339 42629
= 42630 42412
* 5 8
+ 339 59
= 42632 42633
spec 73 1 39169
spec 42634 42340 42635
refl 42628
law 42637
subst 42631 42627 42350 42636 42638
spec 42634 42545 42635
subst 42626 42628 42351 42639 42640
refl 42623
law 42642
subst 42625 42618 42351 42641 42643
+ 1 42620
= 42621 42645
refl 42619
law 42647
subst 42646 52 1 39177 42648
subst 42622 42623 42554 42644 42649
spec 39184 42546 39185
subst 42617 42619 42554 42650 42651
refl 42614
law 42653
subst 42616 42608 42554 42652 42654
+ 1 42611
= 42612 42656
= 42610 1
* 51 42546
+ 21232 42659
* 51 42550
+ 21232 42661
= 42662 1
+ 51 42659
+ 51 42661
= 42665 216
= 42661 1
* 51 42545
+ 55 42668
* 51 42549
+ 21256 42670
= 42671 1
+ 1 42668
+ 5 42670
= 42674 8
= 42670 1
* 51 42340
+ 55 42677
* 51 339
+ 21256 42679
= 42680 1
+ 1 42677
+ 5 42679
= 42683 8
spec 56 42340 3976
refl 42682
law 42686
subst 42684 42677 42340 42685 42687
+ 1 42679
= 42680 42689
refl 42678
law 42691
subst 42690 55 1 39635 42692
subst 42681 42682 42545 42688 42693
spec 21259 1 21260
spec 21258 42340 42695
subst 42676 42678 42545 42694 42696
refl 42673
law 42698
subst 42675 42668 42545 42697 42699
+ 1 42670
= 42671 42701
refl 42669
law 42703
subst 42702 55 1 39635 42704
subst 42672 42673 42546 42700 42705
spec 21258 42545 42695
subst 42667 42669 42546 42706 42707
refl 42664
law 42709
subst 42666 42659 42546 42708 42710
+ 1 42661
= 42662 42712
refl 42660
law 42714
subst 42713 21232 51 21247 42715
subst 42663 42664 42547 42711 42716
spec 21254 42546 21261
subst 42658 42660 42547 42717 42718
refl 42609
law 42720
subst 42657 42607 42547 42719 42721
subst 42613 42614 42555 42655 42722
spec 21279 1 21280
spec 21278 42547 42724
subst 42553 42609 42555 42723 42725
subst 42553 42555 42356 42606 42726
* 216 42358
* 11818 42361
= 42729 21276
= 42361 1
* 216 216
* 11818 11818
= 42733 1
+ 216 42545
spec 11821 42545 41600
* 1 216
+ 21252 42737
* 51 11818
* 5 11818
+ 42739 42740
= 42741 1
+ 216 42737
+ 11818 42740
= 42744 11819
= 42740 1
+ 52 42340
+ 39115 339
+ 1 339
= 42748 42749
refl 42747
law 42751
subst 42750 52 1 39177 42752
spec 39184 1 39185
subst 42746 42747 42545 42753 42754
refl 42743
law 42756
subst 42745 42737 42545 42755 42757
+ 1 42740
= 42741 42759
= 42739 1
+ 21232 21256
= 42762 1
+ 51 55
+ 51 21256
= 42765 216
refl 42764
law 42767
subst 42766 55 1 39635 42768
+ 1 21256
= 42762 42770
refl 21253
law 42772
subst 42771 21232 51 21247 42773
subst 42763 42764 216 42769 42774
spec 21254 1 21261
subst 42761 21253 216 42775 42776
refl 42738
law 42778
subst 42760 21252 216 42777 42779
subst 42742 42743 42735 42758 42780
spec 21278 216 42724
subst 42734 42738 42735 42781 42782
subst 42734 42735 42547 42736 42783
* 216 193
* 11818 6
= 42786 21276
refl 42785
law 42788
subst 42787 193 216 41620 42789
* 1 6
= 42361 42791
refl 42358
law 42793
subst 42792 193 216 41620 42794
subst 42731 42785 42732 42790 42795
subst 42731 42732 42547 42784 42796
refl 42728
law 42798
subst 42730 42358 42547 42797 42799
* 1 42361
= 42362 42801
refl 42359
law 42803
subst 42802 193 216 41620 42804
subst 42544 42728 42548 42800 42805
subst 42544 42548 42356 42727 42806
refl 42360
law 42808
subst 42543 42359 42356 42807 42809
subst 42365 42525 42366 42542 42810
subst 42365 42366 42357 42524 42811
subst 42364 42360 42357 42812 42809
+ 51 42545
* 20952 42814
+ 51 11818
+ 51 42549
* 42816 42817
= 42818 1
+ 1 42554
+ 51 42820
+ 42814 42821
+ 5 42556
+ 51 42823
+ 42817 42824
= 42825 1
+ 42545 42821
+ 51 42827
+ 42549 42824
+ 51 42829
= 42830 216
= 42829 1
+ 42340 42821
+ 1 42833
+ 339 42824
+ 5 42835
= 42836 8
= 42835 1
+ 42340 42820
+ 51 42839
+ 339 42823
+ 51 42841
= 42842 216
= 42841 1
spec 42578 42554 42579
subst 42844 42572 42354 42583 42845
refl 42840
law 42847
subst 42843 42839 42354 42846 42848
spec 42414 42820 42421
subst 42838 42840 42382 42849 42850
refl 42834
law 42852
subst 42837 42833 42382 42851 42853
spec 42585 42821 42586
subst 42832 42834 42383 42854 42855
subst 42832 42383 42356 42384 42856
refl 42828
law 42858
subst 42831 42827 42356 42857 42859
+ 42817 1
+ 51 42584
= 42861 42862
spec 11822 42545 11823
spec 42863 42821 42864
subst 42826 42828 42357 42860 42865
* 51 42814
* 216 42814
+ 42867 42868
* 51 42817
* 11818 42817
+ 42870 42871
= 42872 1
+ 42814 42868
+ 42817 42871
= 42875 42861
= 42871 1
+ 1 42350
+ 42814 42878
+ 5 42367
+ 42817 42880
= 42881 1
+ 42545 42878
+ 51 42883
+ 42549 42880
+ 51 42885
= 42886 216
= 42885 1
+ 42340 42878
+ 1 42889
+ 339 42880
+ 5 42891
= 42892 8
spec 42578 42350 42579
refl 42890
law 42895
subst 42893 42889 42554 42894 42896
spec 42585 42878 42586
subst 42888 42890 42820 42897 42898
refl 42884
law 42900
subst 42887 42883 42820 42899 42901
spec 42863 42878 42864
subst 42882 42884 42821 42902 42903
* 1 42814
+ 42867 42905
* 5 42817
+ 42870 42907
= 42908 1
+ 42814 42905
+ 42817 42907
= 42911 42861
= 42907 1
+ 52 42627
+ 39115 42629
= 42915 1
+ 1 42627
+ 5 42629
= 42918 8
refl 42917
law 42920
subst 42919 42627 42350 42636 42921
+ 1 42629
= 42915 42923
refl 42914
law 42925
subst 42924 52 1 39177 42926
subst 42916 42917 42878 42922 42927
spec 39184 42545 39185
subst 42913 42914 42878 42928 42929
refl 42910
law 42931
subst 42912 42905 42878 42930 42932
+ 1 42907
= 42908 42934
= 42870 1
+ 21232 42668
+ 21232 42670
= 42938 1
+ 51 42668
+ 51 42670
= 42941 216
refl 42940
law 42943
subst 42942 42668 42545 42697 42944
= 42938 42701
refl 42937
law 42947
subst 42946 21232 51 21247 42948
subst 42939 42940 42814 42945 42949
spec 21254 42545 21261
subst 42936 42937 42814 42950 42951
refl 42906
law 42953
subst 42935 42867 42814 42952 42954
subst 42909 42910 42879 42933 42955
spec 21278 42814 42724
subst 42877 42906 42879 42956 42957
subst 42877 42879 42821 42904 42958
refl 42874
law 42960
subst 42876 42868 42821 42959 42961
+ 1 42871
= 42872 42963
refl 42869
law 42965
subst 42964 42867 42814 42952 42966
subst 42873 42874 42822 42962 42967
* 42816 1
+ 55 21276
= 42969 42970
spec 21279 216 21280
spec 42971 42814 42972
subst 42819 42869 42822 42968 42973
subst 42819 42822 42357 42866 42974
* 193 1
s 42976
* 20952 42977
* 42816 42347
= 42979 42969
= 42347 1
+ 42545 51
+ 42549 51
= 42983 1
+ 51 42340
+ 1 42985
spec 40532 42340 40534
+ 42340 51
+ 1 42988
+ 339 51
+ 5 42990
= 42991 8
= 42412 42749
spec 15 42340 3976
spec 42993 51 42994
refl 42989
law 42996
subst 42992 42988 42985 42995 42997
spec 42585 51 42586
subst 42984 42989 42986 42998 42999
subst 42984 42986 42814 42987 43000
s 42545
= 1 42983
+ 42545 0
s 43004
+ 42549 0
s 43006
= 43007 193
add0 42545
law 43009
refl 43005
law 43011
subst 43008 43004 42545 43010 43012
addS 42545 0
law 43014
subst 42984 43005 43002 43013 43015
refl 42982
law 43017
subst 43003 42982 43002 43016 43018
= 42347 193
= 42346 1
* 216 1
* 11818 5
= 43023 1
+ 55 42340
+ 21256 339
= 43026 42749
refl 43025
law 43028
subst 43027 55 1 39635 43029
spec 21278 1 42724
subst 43024 43025 42545 43030 43031
= 42346 64
refl 42976
law 43034
subst 43033 193 216 41620 43035
subst 43021 43022 42545 43032 43036
refl 42977
law 43038
subst 43020 42976 42545 43037 43039
subst 42981 43002 42982 43019 43040
subst 42981 42982 42814 43001 43041
refl 42978
law 43043
subst 42980 42977 42814 43042 43044
* 1 42347
= 42348 43046
s 193
= 42345 1
+ 216 51
+ 11818 51
= 43051 1
+ 51 31692
+ 51 18118
= 43054 216
refl 43053
law 43056
subst 43055 31692 216 41604 43057
spec 11821 51 41600
subst 43052 43053 20952 43058 43059
s 216
= 1 43051
+ 216 0
s 43063
s 18183
= 43065 193
add0 216
law 43067
refl 43064
law 43069
subst 43066 43063 216 43068 43070
addS 216 0
law 43072
subst 43052 43064 43061 43071 43073
refl 43050
law 43075
subst 43062 43050 43061 43074 43076
= 42345 193
refl 43048
law 43079
subst 43078 193 216 41620 43080
subst 43049 43061 43050 43077 43081
subst 43049 43050 20952 43060 43082
* 43048 42977
refl 43084
law 43085
subst 43047 43048 20952 43083 43086
subst 42349 42978 42815 43045 43087
subst 42349 42815 42357 42975 43088
subst 42349 42357 42360 42813 43089
subst 42343 193 5 42344 43090
mp 42336 42337 43091
intro 43092
mp 42333 3976 43093
intro 43094
gen 43095
mp 196 42326 43096
intro 43097
dne 43098
intro 43099
gen 43100
mp 347 42324 43101
intro 43102
spec 198 1 3976
spec 6006 1 6007
mp 283 43105 3976
subst 17506 1 0 3976 17526
mp 6004 43106 43107
intro 43108
mp 192 43104 43109
intro 43110
gen 43111
mp 338 43103 43112
intro 43113
= 8 222
imp 43115 89
all 43116
imp 43117 89
imp 43118 322
imp 283 43119
all 43120
imp 43121 326
imp 43122 89
imp 43123 89
imp 283 43124
imp 43125 89
imp 43126 89
all 43127
imp 43128 89
imp 334 43129
all 43130
= 8 0
imp 43132 89
all 43133
imp 43134 89
imp 43135 322
imp 283 43136
all 43137
imp 43138 200
imp 43139 89
imp 43140 89
imp 283 43141
imp 43142 89
imp 43143 89
all 43144
imp 43145 89
ind 334
= 59 168
imp 43148 89
all 43149
imp 43150 89
imp 43135 43151
imp 283 43152
all 43153
imp 102 89
imp 43154 43155
imp 43156 89
imp 43157 89
imp 220 43158
imp 43159 89
spec 43144 193 3976
mp 220 3976 6009
= 216 0
imp 43163 89
all 43164
imp 43165 89
spec 181 0 3976
imp 108 283
imp 279 43168
all 43169
spec 125 51 3976
spec 43170 1 43171
spec 43169 0 43172
mp 283 43173 3976
mp 43135 43174 3976
mp 43166 43167 43175
intro 43176
dne 43177
intro 43178
intro 43179
gen 43180
mp 43154 3976 43181
mp 102 43182 19074
intro 43183
mp 43157 43162 43184
intro 43185
mp 43160 43161 43186
intro 43187
mp 43146 43147 43188
= 8 561
imp 43190 89
all 43191
imp 43192 89
imp 43193 322
imp 283 43194
all 43195
imp 635 89
imp 43196 43197
imp 43198 89
imp 43199 89
imp 283 43200
imp 43201 89
imp 43202 89
all 43203
imp 43204 89
* 5 168
= 216 43206
imp 43207 89
all 43208
imp 43209 89
* 17 222
= 59 43211
imp 43212 89
all 43213
imp 43214 89
imp 43118 43215
imp 283 43216
all 43217
= 113 43206
imp 43219 89
all 43220
imp 43221 89
imp 43222 89
imp 43218 43223
imp 43224 89
imp 43225 89
imp 43210 43226
imp 43227 89
spec 43203 42791 3976
spec 290 1 3976
spec 289 6 43230
mp 283 43231 3976
mp 6021 43232 6023
mp 43210 3976 43233
imp 18104 89
= 70 112
imp 43236 89
all 43237
imp 43238 89
= 70 148
imp 43240 89
all 43241
imp 43242 89
imp 43239 43243
spec 303 1 3976
spec 302 5 43245
spec 43244 168 43246
imp 363 416
imp 283 43248
spec 43249 1 3976
mp 283 43250 3976
spec 305 17 30331
spec 209 168 38432
mp 43118 43253 3976
mp 43235 43254 3976
mp 226 43252 43255
mp 318 43251 43256
mp 322 43247 43257
mp 43215 3976 43258
intro 43259
= 64 43206
spec 43213 5 3976
= 41002 43211
subst 17506 1 168 3976 17526
= 227 21291
spec 66 168 3976
spec 43265 5 43266
subst 43263 168 1 43264 43267
mp 43261 43262 43268
intro 43269
mp 43215 3976 43270
intro 43271
mp 43235 43260 43272
intro 43273
dne 43274
intro 43275
intro 43276
gen 43277
mp 43218 3976 43278
= 8 43206
imp 43280 89
all 43281
imp 43282 89
spec 36928 1 36929
spec 38593 42791 43284
mp 121 43285 3976
spec 313 1 3976
spec 312 6 43287
mp 6021 43288 6023
mp 43283 43286 43289
mp 43222 43279 43290
intro 43291
mp 43225 43234 43292
intro 43293
mp 43228 43229 43294
intro 43295
intro 43296
mp 121 3976 3976
intro 43298
intro 43299
mp 327 3976 43300
intro 43301
dne 43302
mp 121 43297 43303
intro 43304
mp 325 3976 3976
intro 43306
intro 43307
mp 327 3976 43308
intro 43309
dne 43310
mp 325 43305 43311
intro 43312
mp 328 3976 3976
intro 43314
intro 43315
mp 330 3976 43316
intro 43317
dne 43318
mp 328 43313 43319
intro 43320
mp 330 3976 37098
intro 43322
dne 43323
mp 283 43321 43324
intro 43325
mp 331 43326 3976
mp 43205 3976 43327
intro 43328
gen 43329
mp 333 3976 43330
intro 43331
dne 43332
intro 43333
gen 43334
mp 43131 43189 43335
gen 43336
mp 336 43114 43337
intro 43338
+ 39118 1
= 43340 69
imp 43341 89
all 43342
imp 43343 89
= 25 39118
imp 43345 89
all 43346
imp 43347 89
= 113 39912
imp 43349 89
all 43350
imp 43351 89
+ 39912 1
= 43353 5
imp 43354 89
all 43355
imp 43356 89
imp 43357 121
imp 43352 43358
spec 38594 39115 38595
spec 43359 59 43360
= 5 39115
spec 38439 39115 38440
= 1 39118
refl 39115
law 43365
subst 43364 39115 5 39141 43366
mp 43362 43363 43367
mp 43348 43361 43368
= 43353 148
imp 43370 89
all 43371
imp 43372 89
imp 283 43373
imp 40705 43374
= 147 39923
imp 43376 89
all 43377
imp 43378 89
imp 108 43379
imp 38634 43380
all 43381
= 11832 112
imp 43383 89
all 43384
imp 43385 89
* 364 17
+ 43387 1
= 43388 148
imp 43389 89
all 43390
imp 43391 89
imp 108 43392
imp 43386 43393
all 43394
all 43395
spec 157 5 3976
spec 43396 5 43397
spec 43382 51 43398
spec 43375 1 43399
mp 37129 43400 37131
mp 283 43401 3976
mp 43344 43369 43402
intro 43403
gen 43404
gen 43405
mp 314 43339 43406
intro 43407
+ 18122 1
= 43409 18118
imp 43410 89
all 43411
imp 43412 89
= 18453 18
imp 43414 89
all 43415
imp 43416 89
imp 43417 38591
all 43418
spec 166 5 3976
spec 43419 1 43420
spec 164 51 43421
= 169 18118
imp 43423 89
all 43424
imp 43425 89
= 43409 168
imp 43427 89
all 43428
imp 43429 89
+ 18194 1
= 43431 222
imp 43432 89
all 43433
imp 43434 89
= 43431 5
imp 43436 89
all 43437
imp 43438 89
imp 15942 43439
imp 43435 43440
+ 11831 1
= 43442 17
imp 43443 89
all 43444
imp 43445 89
= 43442 5
imp 43447 89
all 43448
imp 43449 89
imp 108 43450
imp 43446 43451
all 43452
spec 125 18118 3976
spec 43453 6 43454
spec 43441 31692 43455
= 18118 6
imp 18124 43439
spec 110 18118 3976
spec 43458 6 43459
subst 18124 11818 6 18144 18121
mp 43457 43460 43461
mp 43430 43456 43462
= 7 18118
imp 43464 89
all 43465
imp 43466 89
= 665 168
imp 43468 89
all 43469
imp 43470 89
imp 186 15942
imp 43471 43472
spec 34274 193 34275
spec 43473 31692 43474
mp 173 43475 3976
= 193 31692
spec 30334 31692 30335
subst 41605 31692 216 41604 41618
subst 20756 216 31692 43479 41620
mp 43477 43478 43480
mp 43467 43476 43481
mp 43426 43463 43482
mp 43413 43422 43483
intro 43484
gen 43485
gen 43486
mp 307 43408 43487
intro 43488
= 39576 348
imp 43490 89
all 43491
imp 43492 89
* 112 64
= 43494 69
spec 43491 64 3976
* 127 39729
= 43497 1
* 292 5
* 39923 17
= 43500 41002
refl 43499
law 43502
subst 43501 292 17 3976 43503
= 1 43500
spec 40410 1 40411
spec 39958 5 43506
subst 43505 43499 43494 43507 43503
subst 43498 43499 69 43504 43508
mp 43495 43496 43509
intro 43510
mp 43493 3976 43511
intro 43512
gen 43513
mp 295 3976 43514
intro 43515
dne 43516
intro 43517
gen 43518
gen 43519
gen 43520
mp 304 43489 43521
intro 43522
+ 21232 1
= 43524 69
imp 43525 89
all 43526
imp 43527 89
= 216 21232
imp 43529 89
all 43530
imp 43531 89
= 43524 5
imp 43533 89
all 43534
imp 43535 89
imp 43536 283
imp 43532 43537
spec 43170 21232 43171
spec 43538 59 43539
= 51 21232
= 51 1
imp 43542 283
spec 110 51 3976
spec 43543 21232 43544
= 1 21232
refl 21232
law 43547
subst 43546 21232 51 21247 43548
mp 43541 43545 43549
mp 43532 43540 43550
= 43524 148
imp 43552 89
all 43553
imp 43554 89
imp 283 43555
imp 493 43556
= 38653 39923
imp 43558 89
all 43559
imp 43560 89
imp 108 43561
imp 359 43562
all 43563
spec 38668 5 38669
spec 43564 51 43565
spec 43557 1 43566
mp 279 43567 3976
mp 283 43568 3976
mp 43528 43551 43569
intro 43570
intro 43571
gen 43572
gen 43573
mp 291 43523 43574
intro 43575
imp 255 89
all 43577
= 37738 17
imp 43579 89
all 43580
imp 43581 89
imp 43582 89
imp 616 43583
imp 43584 89
imp 43585 89
all 43586
imp 43587 89
* 193 5
spec 239 43589 3976
spec 43588 17 43590
imp 624 89
all 43592
imp 43593 89
spec 43592 1 3976
imp 37745 624
* 381 1
+ 43597 5
= 43598 512
imp 43599 89
all 43600
imp 43601 89
imp 43602 89
imp 2387 43603
imp 43604 89
imp 43605 2396
all 43606
= 248 519
imp 43608 89
all 43609
imp 43610 89
imp 43611 89
imp 246 43612
imp 43613 89
= 519 257
imp 43615 89
all 43616
imp 43617 89
imp 43618 89
imp 246 43619
imp 43620 89
imp 43614 43621
all 43622
all 43623
spec 268 112 3976
spec 43624 17 43625
spec 43607 5 43626
spec 43596 1 43627
mp 255 43628 3976
mp 264 43595 43629
intro 43630
mp 43594 3976 43631
intro 43632
gen 43633
mp 43578 43591 43634
intro 43635
dne 43636
gen 43637
gen 43638
gen 43639
mp 275 43576 43640
intro 43641
mp 254 3976 37877
intro 43643
dne 43644
mp 246 3976 43645
mp 252 3976 3976
intro 43647
intro 43648
mp 254 3976 43649
intro 43650
dne 43651
spec 464 1 3976
= 1 37890
subst 43654 248 127 3976 37901
subst 26483 248 257 37902 43655
mp 258 43653 43656
intro 43657
mp 466 3976 43658
intro 43659
gen 43660
mp 251 43652 43661
intro 43662
dne 43663
mp 261 43646 43664
intro 43665
intro 43666
gen 43667
gen 43668
gen 43669
gen 43670
mp 269 43642 43671
intro 43672
= 228 168
imp 43674 89
all 43675
imp 43676 89
imp 43677 89
imp 226 43678
imp 43679 89
imp 43680 89
all 43681
imp 43682 89
imp 238 43683
all 43684
+ 42327 5
= 43686 0
imp 43687 89
all 43688
imp 43689 89
imp 43690 89
imp 15554 43691
imp 43692 89
imp 43693 89
all 43694
imp 43695 89
ind 238
+ 58 0
= 43698 0
imp 43699 89
all 43700
imp 43701 89
imp 43702 89
imp 220 43703
imp 43704 89
spec 43694 0 3976
* 193 0
+ 43707 0
= 43708 0
spec 43700 0 3976
* 6 0
+ 43711 0
= 43712 1
mul0 193
law 43714
add0 43707
law 43716
subst 43713 43707 0 43715 43717
mp 43709 43710 43718
intro 43719
mp 43702 43162 43720
intro 43721
mp 43705 43706 43722
intro 43723
mp 43696 43697 43724
+ 571 5
= 43726 222
imp 43727 89
all 43728
imp 43729 89
imp 43730 89
imp 6751 43731
imp 43732 89
imp 43733 89
all 43734
imp 43735 89
mp 232 3976 3976
intro 43737
intro 43738
mp 234 3976 43739
intro 43740
dne 43741
+ 37937 5
= 43743 561
imp 43744 89
all 43745
imp 43746 89
imp 43747 89
imp 6770 43748
imp 43749 89
imp 43750 89
all 43751
imp 43752 89
= 6 222
imp 43754 89
+ 18686 1
= 43756 561
imp 43757 89
all 43758
imp 43759 89
+ 571 168
= 43761 222
imp 43762 89
all 43763
imp 43764 89
imp 43765 89
imp 43760 43766
imp 43767 89
spec 43751 6 3976
imp 18117 89
= 4035 5
imp 43771 89
all 43772
imp 43773 89
imp 43770 43774
imp 15942 43775
spec 210 6 3976
spec 43776 222 43777
mp 16556 43778 3976
mp 43755 43779 3976
mp 43760 3976 43780
+ 227 6
= 43782 168
spec 43763 1 3976
+ 568 168
= 43785 1
s 228
s 37923
= 43788 193
refl 43787
law 43790
subst 43789 228 17 3976 43791
addS 227 5
law 43793
subst 43786 43787 168 43792 43794
mp 43783 43784 43795
intro 43796
mp 43765 43781 43797
intro 43798
mp 43768 43769 43799
intro 43800
mp 43753 3976 43801
intro 43802
+ 571 0
= 43804 222
imp 43805 89
all 43806
imp 43807 89
imp 43808 89
imp 38642 43809
imp 43810 89
spec 43751 0 3976
spec 220 112 3976
mp 38642 3976 43813
* 222 193
+ 43815 0
= 43816 168
spec 43806 193 3976
+ 38347 0
= 43819 1
+ 227 222
= 38191 1
+ 64 1
+ 64 168
= 43823 43824
= 1 561
subst 18104 6 222 3976 18143
refl 222
law 43828
subst 43826 222 6 43827 43829
+ 58 6
refl 43831
law 43832
subst 43825 6 222 43830 43833
subst 43822 43782 168 43795 43834
mulS 222 1
law 43836
add0 43815
law 43838
subst 43820 43815 43821 43837 43839
subst 43820 43821 168 43835 43840
mp 43817 43818 43841
intro 43842
mp 43808 43814 43843
intro 43844
mp 43811 43812 43845
intro 43846
mp 43753 3976 43847
intro 43848
mp 43755 43803 43849
intro 43850
dne 43851
mp 43753 3976 43852
intro 43853
gen 43854
mp 231 43742 43855
intro 43856
dne 43857
intro 43858
mp 234 3976 38080
intro 43860
dne 43861
mp 226 43859 43862
mp 43736 3976 43863
intro 43864
gen 43865
mp 237 3976 43866
intro 43867
dne 43868
intro 43869
gen 43870
mp 43685 43725 43871
gen 43872
mp 240 43673 43873
intro 43874
imp 97 220
spec 175 0 3976
spec 43876 1 43877
mp 97 43878 40671
gen 43879
mp 221 43875 43880
intro 43881
spec 34274 1 34275
spec 15944 5 43883
spec 35956 1 35957
mp 108 43885 3976
mp 187 43886 3976
mp 186 43884 43887
mp 204 43888 3976
mp 35329 35330 43889
intro 43890
dne 43891
intro 43892
intro 43893
gen 43894
gen 43895
mp 215 43882 43896
intro 43897
mp 192 43104 3976
spec 718 1 3976
= 36242 1
= 1 133
refl 135
law 43903
subst 43902 135 17 3976 43904
subst 23709 17 135 43905 23711
= 36242 128
+ 51 18507
+ 112 193
+ 127 6
= 1 43910
= 43910 1
+ 127 11818
= 43913 1
+ 51 18286
= 43915 216
refl 18431
law 43917
subst 43916 113 18507 18605 43918
spec 18548 1 18554
subst 43914 18431 43908 43919 43920
= 43910 128
refl 43909
law 43923
subst 43922 193 216 41620 43924
subst 43912 18430 43908 43921 43925
subst 43911 43909 43908 43926 43924
+ 11776 5
= 43928 1
spec 18503 1 18504
subst 43929 18431 43908 43919 43930
= 36242 13
refl 665
law 43933
subst 43932 222 18428 18526 43934
subst 43901 20787 43908 43931 43935
subst 43901 43908 43909 43927 43936
subst 43907 193 5 42344 43937
subst 43901 135 17 43906 43938
mp 784 43900 43939
intro 43940
mp 720 3976 43941
intro 43942
gen 43943
mp 196 43899 43944
intro 43945
dne 43946
mp 787 3976 43947
intro 43948
= 112 113
= 1 18512
refl 18127
law 43952
subst 43951 18127 17 18573 43953
subst 43950 0 1 43107 43954
subst 1366 25 5 3976 43955
mp 37 3976 43956
intro 43957
dne 43958
mp 787 3976 43959
intro 43960
mp 192 43949 43961
intro 43962
dne 43963
mp 787 3976 43964
intro 43965
gen 43966
mp 107 3976 43967
intro 43968
dne 43969
intro 43970
intro 43971
gen 43972
gen 43973
mp 211 43898 43974
intro 43975
= 8 168
imp 43977 89
all 43978
imp 43979 89
imp 774 43980
all 43981
imp 206 43982
all 43983
imp 97 89
imp 43985 43135
all 43986
ind 206
mp 97 3976 40671
intro 43989
dne 43990
intro 43991
gen 43992
mp 43987 43988 43993
= 25 222
imp 43995 89
all 43996
imp 43997 89
spec 174 17 18792
imp 43197 363
spec 44000 1 3976
imp 635 19204
spec 175 17 3976
spec 44002 1 44003
mp 121 44004 3976
subst 18906 193 5 42344 44005
mp 787 3976 44006
intro 44007
mp 326 44001 44008
mp 318 43999 44009
subst 43193 193 5 42344 44010
mp 43998 3976 44011
intro 44012
gen 44013
mp 196 43899 44014
intro 44015
dne 44016
mp 43980 3976 44017
intro 44018
spec 97 6 3976
subst 43118 0 1 43107 44020
mp 43980 3976 44021
intro 44022
mp 192 44019 44023
intro 44024
dne 44025
intro 44026
gen 44027
intro 44028
gen 44029
mp 43984 43994 44030
mp 207 43976 44031
intro 44032
= 193 0
imp 44034 89
imp 1384 89
all 44036
imp 44037 89
imp 44035 44038
imp 198 44039
all 44040
imp 4464 89
imp 4467 89
all 44043
imp 44044 89
imp 44042 44045
ind 198
mp 4464 3976 15210
intro 44048
dne 44049
intro 44050
mp 44046 44047 44051
= 193 193
spec 44036 1 3976
mp 44053 44054 20863
intro 44055
intro 44056
intro 44057
gen 44058
mp 44041 44052 44059
mp 199 44033 44060
intro 44061
mp 186 43884 3976
spec 110 1 3976
spec 109 5 44064
mp 17506 44065 17970
mp 204 44063 44066
mp 35329 35330 44067
intro 44068
intro 44069
gen 44070
gen 44071
mp 190 44062 44072
intro 44073
nz 1
law 44075
+ 5 193
= 44077 18125
+ 1 6
= 44079 18186
= 6 0
imp 44080 44081
+ 1 168
= 44083 13
= 168 5
imp 44084 44085
all 44086
spec 46 193 3976
spec 44087 0 44088
spec 44082 5 44089
+ 17 6
= 44091 1
= 1 18127
refl 18125
law 44094
subst 44093 18125 5 18131 44095
subst 41579 5 18125 44096 3976
+ 17 11818
= 44098 1
+ 17 216
= 44100 41588
spec 39333 51 39334
spec 44101 1 44102
subst 44099 11820 41576 41586 44103
= 44091 25
refl 44077
law 44106
subst 44105 193 216 41620 44107
subst 44092 40531 41576 44104 44108
subst 44092 41576 7 41598 44109
subst 44092 7 18125 44097 44110
mp 44078 44090 44111
mp 44034 44076 44112
mp 89 3976 44113
intro 44114
gen 44115
mp 179 3976 44116
intro 44117
dne 44118
intro 44119
gen 44120
mp 182 44074 44121
intro 44122
spec 43469 1 3976
= 36236 193
= 1 135
refl 25
law 44127
subst 44126 25 5 3976 44128
subst 17967 5 25 44129 17969
+ 51 42
= 1 778
= 778 1
+ 42 51
+ 5 112
+ 44135 51
= 44136 1
+ 1 18537
spec 40532 17 40534
+ 1 18122
+ 5 18194
= 44141 8
refl 44140
law 44143
subst 44142 18122 18537 18568 44144
+ 44135 1
= 44146 39331
spec 22 17 39064
spec 44147 51 44148
subst 44137 44140 44138 44145 44149
subst 44137 44138 44131 44139 44150
s 42
= 1 44136
+ 42 0
s 44154
+ 44135 0
s 44156
= 44157 193
add0 42
law 44159
refl 44155
law 44161
subst 44158 44154 42 44160 44162
addS 42 0
law 44164
subst 44137 44155 44152 44163 44165
refl 44134
law 44167
subst 44153 44134 44152 44166 44168
= 778 193
spec 18566 1 18567
refl 36289
law 44172
subst 44170 25 42 44171 44173
subst 44133 44152 44134 44169 44174
subst 44133 44134 44131 44151 44175
subst 44132 36289 44131 44176 44173
+ 18428 5
= 44178 1
+ 51 135
= 44180 216
refl 41588
law 44182
subst 44181 25 42 44171 44183
spec 20788 1 20789
subst 44179 41588 44131 44184 44185
= 36236 13
refl 169
law 44188
subst 44187 168 18537 18583 44189
subst 36294 41587 44131 44186 44190
subst 36294 44131 36289 44177 44191
subst 44125 25 5 44130 44192
mp 170 44124 44193
intro 44194
mp 43471 3976 44195
intro 44196
gen 44197
mp 107 3976 44198
intro 44199
dne 44200
intro 44201
gen 44202
gen 44203
mp 176 44123 44204
intro 44205
spec 130 1 3976
+ 113 5
= 44208 18
= 18453 113
= 18286 112
imp 44210 44211
= 36608 8
= 18300 5
imp 44213 44214
all 44215
spec 40 113 3976
spec 44216 17 44217
spec 44212 5 44218
+ 18286 17
= 44220 1
+ 1 44135
+ 133 5
= 1 44223
= 44223 1
+ 17 127
+ 44226 5
= 44227 1
+ 5 18507
spec 32 112 39349
+ 17 18286
= 44231 25
refl 39331
law 44233
subst 44232 113 18507 18605 44234
+ 44226 1
+ 17 128
= 44236 44237
spec 39021 112 39022
spec 44238 1 44239
subst 44228 39331 44229 44235 44240
subst 44228 44229 44222 44230 44241
= 44223 13
spec 18444 5 18445
refl 159
law 44245
subst 44243 135 44135 44244 44246
subst 44225 44146 44222 44242 44247
subst 44224 159 44222 44248 44246
+ 18507 5
+ 5 127
+ 44251 17
= 44252 1
+ 1 135
+ 5 133
= 44255 8
refl 44254
law 44257
subst 44256 135 44135 44244 44258
+ 44251 1
= 44260 18434
spec 22 112 39064
spec 44261 5 44262
subst 44253 44254 44222 44259 44263
= 44220 42
refl 44208
law 44266
subst 44265 113 18507 18605 44267
subst 44221 44250 44222 44264 44268
subst 44221 44222 159 44249 44269
subst 44221 159 18 3976 44270
mp 44209 44219 44271
mp 114 44207 44272
intro 44273
mp 132 3976 44274
intro 44275
gen 44276
mp 162 3976 44277
intro 44278
dne 44279
intro 44280
gen 44281
gen 44282
gen 44283
mp 167 44206 44284
intro 44285
* 364 112
+ 44287 1
= 44288 146
imp 44289 89
all 44290
imp 44291 89
* 512 127
+ 44293 1
= 44294 44287
imp 44295 89
all 44296
imp 44297 89
+ 39705 39576
+ 44287 44299
= 44300 146
spec 44296 44299 3976
+ 39730 64
+ 44293 44303
= 44304 21389
= 1 812
refl 475
law 44307
subst 44306 475 127 3976 44308
subst 37892 127 475 44309 37894
* 812 5
+ 39730 44311
+ 44293 44312
* 812 1
= 44313 44314
subst 18604 113 17 3976 18607
subst 23709 17 113 44316 23711
= 44313 1
+ 39705 39839
+ 31025 44319
+ 64 44320
* 475 113
* 812 18286
= 1 44323
= 44323 1
+ 5 364
* 44326 18507
+ 17 512
* 44328 44251
= 44329 1
+ 64 39705
+ 31025 39839
+ 44331 44332
+ 39729 39730
* 127 512
+ 38964 44335
+ 44334 44336
= 44337 1
+ 39705 44332
+ 64 44339
+ 39730 44336
+ 39729 44341
= 44342 39748
+ 39730 38991
+ 38964 41034
= 44344 44345
spec 42015 31025 42016
spec 44346 39839 44347
refl 44340
law 44349
subst 44343 44339 44320 44348 44350
+ 44334 1
+ 39729 41034
= 44352 44353
spec 39859 39705 39860
spec 44354 44332 44355
subst 44338 44340 44321 44351 44356
* 5 18507
* 364 18507
+ 44358 44359
* 17 44251
* 512 44251
+ 44361 44362
= 44363 1
+ 44331 44359
+ 44334 44362
= 44366 44352
= 44362 1
+ 39270 44287
+ 39550 44293
= 44370 1
+ 31025 44287
+ 38964 44293
= 44373 38991
spec 39557 112 39558
refl 44372
law 44376
subst 44374 44287 39839 44375 44377
+ 1 44293
= 44370 44379
refl 44369
law 44381
subst 44380 39270 31025 39559 44382
subst 44371 44372 44332 44378 44383
* 512 8
+ 39550 39556
= 44385 44386
* 519 8
* 519 5
+ 44389 42159
= 44388 44390
all 44391
spec 74 364 3976
spec 44392 1 44393
spec 44387 112 44394
subst 44368 44369 44332 44384 44395
refl 44365
law 44397
subst 44367 44359 44332 44396 44398
+ 1 44362
= 44363 44400
= 44361 1
+ 59 39705
+ 69 39730
= 44404 41852
refl 44403
law 44406
subst 44405 59 64 41090 44407
spec 39132 1 39133
spec 72 112 44409
subst 44402 44403 44331 44408 44410
refl 44360
law 44412
subst 44401 44358 44331 44411 44413
subst 44364 44365 44333 44399 44414
* 44328 1
+ 70 39556
= 44416 44417
* 135 1
+ 292 59
= 44419 44420
all 44421
spec 80 5 3976
spec 44422 364 44423
spec 44418 18507 44424
subst 44330 44360 44333 44415 44425
subst 44330 44333 44321 44357 44426
* 44326 113
* 44328 18286
= 44429 44416
refl 44428
law 44431
subst 44430 113 18507 18605 44432
* 1 18286
= 44323 44434
spec 32584 5 32585
refl 44322
law 44437
subst 44435 475 44326 44436 44438
subst 44325 44428 44327 44433 44439
subst 44325 44327 44321 44427 44440
subst 44324 44322 44321 44441 44438
+ 31025 39705
+ 64 44443
+ 39839 44444
+ 38964 39730
+ 39729 44446
+ 44335 44447
= 44448 1
+ 39839 44443
+ 64 44450
+ 44335 44446
+ 39729 44452
= 44453 39748
= 44452 1
+ 39839 39705
+ 31025 44456
+ 44335 39730
+ 38964 44458
= 44459 38991
+ 44335 1
+ 1 44335
= 44461 44462
spec 15 39839 3976
spec 44463 39705 44464
refl 44457
law 44466
subst 44460 44456 44319 44465 44467
+ 44335 38991
+ 38964 44461
= 44469 44470
* 364 519
+ 44472 8
+ 44472 1
+ 5 44474
= 44473 44475
all 44476
spec 34 39839 3976
spec 44477 31025 44478
spec 44471 39705 44479
subst 44455 44457 44320 44468 44480
refl 44451
law 44482
subst 44454 44450 44320 44481 44483
+ 44335 39748
+ 39729 44461
= 44485 44486
spec 44477 64 44478
spec 44487 44443 44488
subst 44449 44451 44321 44484 44489
* 475 1
+ 39705 44491
+ 39839 44492
+ 44335 44312
= 44494 44461
= 44312 1
+ 64 31025
+ 39705 44497
+ 39729 38964
+ 39730 44499
= 44500 1
+ 39705 31025
+ 64 44502
+ 39730 38964
+ 39729 44504
= 44505 39748
spec 41853 31025 41854
refl 44503
law 44508
subst 44506 44502 44443 44507 44509
+ 39730 39748
= 44511 44353
spec 42015 64 42016
spec 44512 31025 44513
subst 44501 44503 44444 44510 44514
= 44312 41034
= 44311 1
* 44326 1
* 44328 5
= 44519 1
+ 59 39270
+ 69 39550
= 44522 1
+ 64 39270
+ 39729 39550
= 44525 39748
refl 44524
law 44527
subst 44526 39270 31025 39559 44528
= 44522 39563
refl 44521
law 44531
subst 44530 59 64 41090 44532
subst 44523 44524 44497 44529 44533
spec 44418 1 44424
subst 44520 44521 44497 44534 44535
= 44311 64
refl 44491
law 44538
subst 44537 475 44326 44436 44539
subst 44517 44518 44497 44536 44540
refl 44492
law 44542
subst 44516 44491 44497 44541 44543
subst 44496 44498 44444 44515 44544
refl 44493
law 44546
subst 44495 44492 44444 44545 44547
+ 1 44312
= 44313 44549
+ 44287 44492
refl 44551
law 44552
subst 44550 44287 39839 44375 44553
subst 44318 44493 44445 44548 44554
subst 44318 44445 44321 44490 44555
subst 44318 44321 44322 44442 44556
subst 44315 113 17 44317 44557
subst 44305 475 127 44310 44558
mp 44301 44302 44559
intro 44560
mp 44298 3976 44561
intro 44562
gen 44563
mp 116 3976 44564
intro 44565
dne 44566
mp 44292 3976 44567
intro 44568
gen 44569
mp 131 3976 44570
intro 44571
dne 44572
intro 44573
intro 44574
gen 44575
gen 44576
gen 44577
gen 44578
mp 158 44286 44579
intro 44580
+ 32465 1
= 44582 133
imp 44583 89
all 44584
imp 44585 89
+ 1180 1
= 44587 32465
imp 44588 89
all 44589
imp 44590 89
+ 32465 8
= 44592 133
spec 44589 8 3976
+ 1180 18
= 44595 18507
+ 812 1
= 44595 44597
= 44595 1
+ 5 32473
+ 1 44600
+ 475 113
+ 812 18286
= 1 44603
= 44603 1
+ 44326 18507
+ 44328 44251
= 44607 1
+ 1 32473
+ 5 44609
spec 32 32473 39349
+ 364 18507
+ 5 44612
+ 512 44251
+ 17 44614
= 44615 25
= 44614 1
+ 1 32465
+ 5 1180
= 44619 8
refl 44618
law 44621
subst 44620 32465 32473 32586 44622
spec 32493 1 32494
spec 11903 112 44624
subst 44617 44618 44609 44623 44625
refl 44613
law 44627
subst 44616 44612 44609 44626 44628
+ 44328 1
+ 17 11901
= 44630 44631
spec 39021 364 39022
spec 44632 18507 44633
subst 44608 44613 44610 44629 44634
subst 44608 44610 44601 44611 44635
+ 44326 113
+ 44328 18286
= 44638 44630
refl 44637
law 44640
subst 44639 113 18507 18605 44641
+ 1 18286
= 44603 44643
refl 44602
law 44645
subst 44644 475 44326 44436 44646
subst 44605 44637 44606 44642 44647
subst 44605 44606 44601 44636 44648
subst 44604 44602 44601 44649 44646
+ 32473 13
+ 29771 39073
= 44652 1
+ 1 44326
+ 112 44654
+ 5 44328
+ 127 44656
= 44657 1
+ 112 44326
+ 1 44659
+ 127 44328
+ 5 44661
= 44662 8
+ 127 25
= 44664 44237
spec 18552 5 18553
spec 44665 364 44666
refl 44660
law 44668
subst 44663 44659 44600 44667 44669
spec 18435 44326 39493
subst 44658 44660 44601 44670 44671
+ 364 13
+ 112 44673
+ 512 39073
+ 127 44675
= 44676 128
= 44675 1
+ 1 475
+ 5 812
= 44680 8
refl 44679
law 44682
subst 44681 475 44326 44436 44683
spec 11903 5 44624
subst 44678 44679 44654 44684 44685
refl 44674
law 44687
subst 44677 44673 44654 44686 44688
spec 32506 13 32511
subst 44653 44674 44655 44689 44690
subst 44653 44655 44601 44672 44691
+ 32473 8
+ 29771 18
= 44694 32505
refl 44693
law 44696
subst 44695 8 13 39291 44697
+ 1 18
= 44595 44699
refl 44592
law 44701
subst 44700 32465 32473 32586 44702
subst 44599 44693 44651 44698 44703
subst 44599 44651 44601 44692 44704
subst 44599 44601 44602 44650 44705
subst 44598 113 17 44317 44706
subst 44596 475 127 44310 44707
mp 44593 44594 44708
intro 44709
mp 44591 3976 44710
intro 44711
gen 44712
mp 116 3976 44713
intro 44714
dne 44715
mp 44586 3976 44716
intro 44717
gen 44718
mp 131 3976 44719
intro 44720
dne 44721
intro 44722
intro 44723
gen 44724
gen 44725
gen 44726
gen 44727
mp 145 44581 44728
intro 44729
= 18433 17
spec 43384 8 3976
+ 364 18
= 44733 1
= 44733 13
= 1 18300
subst 44736 18286 112 3976 36747
subst 23587 112 18286 44737 23765
+ 1 44251
+ 18300 5
= 1 44740
= 44740 1
+ 36932 5
= 44743 1
+ 5 18443
spec 32 127 39349
+ 17 475
= 44747 25
refl 18434
law 44749
subst 44748 128 18443 18797 44750
+ 36932 1
+ 17 11832
= 44752 44753
spec 39021 127 39022
spec 44754 1 44755
subst 44744 18434 44745 44751 44756
subst 44744 44745 44739 44746 44757
= 44740 13
spec 11834 5 11835
refl 18453
law 44761
subst 44759 18286 44251 44760 44762
subst 44742 44260 44739 44758 44763
subst 44741 18453 44739 44764 44762
+ 127 13
+ 364 39073
= 44767 1
+ 5 18300
= 44769 8
refl 44643
law 44771
subst 44770 18286 44251 44760 44772
spec 11904 1 11905
spec 18551 5 44774
subst 44768 44643 44739 44773 44775
= 44733 11832
refl 18433
law 44778
subst 44777 8 13 39291 44779
subst 44734 44766 44739 44776 44780
subst 44734 44739 18453 44765 44781
subst 44735 18286 112 44738 44782
subst 44734 113 17 44317 44783
mp 44731 44732 44784
intro 44785
mp 43386 3976 44786
intro 44787
gen 44788
mp 116 3976 44789
intro 44790
dne 44791
mp 38591 3976 44792
intro 44793
gen 44794
mp 116 3976 44795
intro 44796
dne 44797
intro 44798
intro 44799
gen 44800
gen 44801
gen 44802
mp 126 44730 44803
intro 44804
= 18125 1
spec 106 0 3976
= 18127 1
subst 44808 5 1 3976 18131
mp 44806 44807 44809
intro 44810
intro 44811
gen 44812
gen 44813
mp 111 44805 44814
intro 44815
= 31692 193
spec 100 51 3976
subst 1661 193 216 41620 20863
subst 41606 216 193 44819 41604
mp 44817 44818 44820
intro 44821
gen 44822
mp 103 44816 44823
intro 44824
spec 95 1 3976
spec 3 1 3976
mp 3 44826 44827
intro 44828
gen 44829
mp 98 44825 44830
intro 44831
= 18186 1
spec 90 0 3976
mp 44833 44834 41610
intro 44835
gen 44836
mp 93 44832 44837
intro 44838
* 69 193
* 5 193
* 17 44841
= 44840 44842
imp 84 44843
all 44844
* 59 0
* 5 20988
= 44846 44847
ind 84
* 69 0
= 44850 1
* 5 0
* 17 0
= 44853 70
= 1 44852
mul0 1
law 44856
refl 20988
law 44858
subst 44855 20988 0 44857 44859
refl 44852
law 44861
subst 44854 0 20988 44860 44862
= 1 44853
mul0 5
law 44865
subst 44864 44852 0 44866 44862
subst 6004 44852 44847 44863 44867
mul0 59
law 44869
subst 44851 0 44847 44868 44870
mp 44848 44849 44871
* 348 6
= 44873 1
+ 82 69
* 348 5
+ 44876 348
= 44877 1
+ 83 69
+ 42266 348
= 44880 1
+ 59 5
* 17 44882
+ 69 17
* 112 44884
= 44885 292
* 17 6
= 1 44887
mulS 5 1
law 44889
refl 44841
law 44891
subst 44888 44841 44882 44890 44892
refl 44883
law 44894
subst 44886 44882 44841 44893 44895
= 1 44885
+ 69 1
* 112 44898
+ 42266 292
= 44899 44900
spec 39926 59 39927
spec 44901 5 44902
subst 44897 44883 44879 44903 44895
subst 44881 44883 44842 44896 44904
= 44877 41389
refl 44875
law 44907
subst 44906 82 83 3976 44908
subst 44878 44879 44842 44905 44909
mulS 69 1
law 44911
subst 44874 44875 44842 44910 44912
intro 44913
gen 44914
mp 44845 44872 44915
gen 44916
gen 44917
mp 87 44839 44918
intro 44919
* 3714 5
= 44921 1
* 1 18
* 5 3714
= 44924 1
+ 41002 64
+ 39705 39729
= 44927 1
+ 70 64
+ 148 39729
+ 148 1
= 44930 44931
spec 66 1 3976
spec 65 5 44933
refl 44929
law 44935
subst 44932 64 59 44934 44936
+ 1 39729
= 44927 44938
spec 65 17 44933
refl 44926
law 44941
subst 44939 41002 70 44940 44942
subst 44928 44929 77 44937 44943
* 5 113
+ 39705 59
= 44945 44946
spec 73 17 39169
spec 44947 5 44948
subst 44925 44926 77 44944 44949
* 3714 1
* 1 3714
= 44951 44952
spec 66 18 3976
spec 44953 1 44954
subst 44922 44923 77 44950 44955
gen 44956
gen 44957
gen 44958
mp 81 44920 44959
intro 44960
* 17 44077
* 17 193
+ 69 44963
= 44962 44964
imp 72 44965
all 44966
* 5 18186
+ 59 44852
= 44968 44969
ind 72
* 17 18125
= 44972 1
= 69 1
+ 59 0
+ 69 0
= 44976 44898
refl 44975
law 44978
subst 44977 0 44852 44867 44979
= 1 44976
add0 59
law 44982
subst 44981 44975 59 44983 44979
subst 44974 44975 44969 44980 44984
= 44972 70
refl 44968
law 44987
subst 44986 18186 1 41610 44988
subst 44973 59 44969 44985 44989
mp 44970 44971 44990
* 112 44091
= 44992 1
* 17 9
* 112 26455
= 44995 1
+ 68 17
* 112 18
+ 44998 112
= 44999 1
+ 71 17
+ 348 148
+ 45002 112
= 45003 1
+ 70 17
+ 69 45005
+ 148 112
+ 348 45007
+ 348 1
= 45008 45009
* 112 6
= 1 45011
mulS 17 1
law 45013
refl 44963
law 45015
subst 45012 44963 45005 45014 45016
refl 45006
law 45018
subst 45010 45005 44963 45017 45019
+ 45002 1
+ 348 44931
= 45021 45022
+ 39700 5
+ 45024 1
+ 39700 8
= 45025 45026
all 45027
spec 23 69 3976
spec 45028 70 45029
spec 45023 17 45030
subst 45004 45006 44964 45020 45031
= 44999 18507
refl 44997
law 45034
subst 45033 68 71 3976 45035
subst 45000 45001 44964 45032 45036
mulS 17 8
law 45038
subst 44996 44997 44964 45037 45039
= 44992 292
addS 5 1
law 45042
refl 44962
law 45044
subst 45041 44077 9 45043 45045
subst 44993 44994 44964 45040 45046
intro 45047
gen 45048
mp 44967 44991 45049
gen 45050
gen 45051
mp 75 44961 45052
intro 45053
= 44841 43589
imp 65 45055
all 45056
= 20988 48
ind 65
= 44852 1
* 0 5
= 1 45061
spec 49 1 3976
refl 48
law 45064
subst 45062 48 0 45063 45065
subst 45060 0 48 45066 44857
mp 45058 45059 45067
= 44887 1
= 44884 1
+ 64 5
* 6 17
= 1 45072
spec 62 1 3976
spec 61 5 45074
refl 43589
law 45076
subst 45073 43589 45071 45075 45077
= 44884 42
refl 44882
law 45080
subst 45079 59 64 3976 45081
subst 45070 45071 43589 45078 45082
subst 45069 44882 43589 45083 44890
intro 45084
gen 45085
mp 45057 45068 45086
gen 45087
mp 67 45054 45088
intro 45089
* 6 193
+ 44841 193
= 45091 45092
imp 61 45093
all 45094
+ 20988 0
= 43707 45096
ind 61
= 43711 1
+ 44852 0
= 1 45100
add0 20988
law 45102
refl 45096
law 45104
subst 45101 45096 20988 45103 45105
subst 6004 20988 45096 45106 44860
subst 45099 0 45096 45107 43715
mp 45097 45098 45108
* 168 6
= 45110 1
+ 41817 168
= 45112 1
+ 60 6
+ 69 5
+ 45115 168
= 45116 1
+ 60 5
s 45118
+ 45115 17
s 45120
= 45121 1
+ 44882 1
s 45123
+ 44884 5
s 45125
= 45126 1
+ 44882 193
+ 44884 6
= 45129 44079
refl 45128
law 45131
subst 45130 44882 44841 44893 45132
= 1 45129
addS 44882 1
law 45135
subst 45134 45128 45124 45136 45132
subst 45127 45128 45092 45133 45137
= 45121 193
+ 45115 1
+ 44898 5
= 45140 45141
+ 445 1
+ 45009 5
= 45143 45144
all 45145
spec 29 59 3976
spec 45146 1 45147
spec 45142 5 45148
refl 45119
law 45150
subst 45139 45118 45123 45149 45151
subst 45122 45124 45092 45138 45152
addS 60 5
law 45154
subst 45117 45119 45092 45153 45155
= 45112 44083
subst 45157 58 60 3976 43833
subst 45113 45114 45092 45156 45158
mulS 6 1
law 45160
subst 45111 43831 45092 45159 45161
intro 45162
gen 45163
mp 45095 45109 45164
gen 45165
mp 63 45090 45166
intro 45167
* 51 193
= 45169 193
imp 56 45170
all 45171
* 51 0
= 45173 0
ind 56
mul0 51
law 45176
mp 45174 45175 45177
* 51 6
= 45179 1
+ 55 51
+ 21256 51
= 45182 1
+ 55 0
s 45184
+ 21256 0
s 45186
= 45187 1
s 55
s 21256
= 45190 193
refl 45189
law 45192
subst 45191 55 1 3976 45193
= 45187 193
add0 55
law 45196
refl 45185
law 45198
subst 45195 45184 55 45197 45199
subst 45188 45189 193 45194 45200
addS 55 0
law 45202
subst 45183 45185 193 45201 45203
mulS 51 1
law 45205
subst 45180 45181 193 45204 45206
intro 45207
gen 45208
mp 45172 45178 45209
mp 57 45168 45210
intro 45211
= 39115 1
+ 20988 1
+ 44852 5
= 45215 1
= 45215 13
refl 45214
law 45218
subst 45217 20988 0 44857 45219
subst 45216 2 1 44827 45220
mulS 1 0
law 45222
subst 45213 45214 1 45221 45223
gen 45224
mp 54 45212 45225
intro 45226
* 0 193
= 45228 0
imp 49 45229
all 45230
* 0 0
= 45232 0
ind 49
mul0 0
law 45235
mp 45233 45234 45236
* 0 6
= 45238 1
+ 48 0
+ 45061 0
= 45241 1
add0 48
law 45243
subst 45242 48 0 3976 45244
mulS 0 1
law 45246
subst 45239 45240 0 45245 45247
intro 45248
gen 45249
mp 45231 45237 45250
mp 50 45227 45251
intro 45252
= 113 25
imp 45254 17828
= 128 8
imp 45256 1365
all 45257
spec 40 17 3976
spec 45258 5 45259
spec 45255 1 45260
= 135 1
= 44135 1
spec 14 5 41603
subst 45263 13 8 45264 3976
subst 45262 42 8 45265 44171
mp 36 45261 45266
intro 45267
gen 45268
gen 45269
gen 45270
mp 47 45253 45271
intro 45272
+ 17 193
= 45274 44077
imp 45275 37
imp 38 45276
all 45277
= 18125 18186
imp 45279 104
ind 38
subst 44808 18186 1 41610 3976
subst 17505 18125 1 45282 44096
intro 45283
mp 45280 45281 45284
= 36289 9
inj 25 8
law 45287
+ 112 6
= 45289 1
subst 45290 44077 9 45043 3976
= 1 45289
addS 17 1
law 45293
refl 45274
law 45295
subst 45292 45274 36289 45294 45296
subst 44133 45274 9 45291 45297
mp 45286 45288 45298
mp 36 3976 45299
intro 45300
intro 45301
gen 45302
mp 45278 45285 45303
gen 45304
gen 45305
mp 41 45273 45306
intro 45307
+ 112 18
= 45309 1
+ 3714 5
= 45311 1
+ 39073 1
+ 18412 1
= 45314 39775
spec 39021 17 39022
spec 45315 1 45316
= 45311 13
spec 18566 5 18567
refl 19
law 45320
subst 45318 18 39073 45319 45321
subst 45312 45313 31 45317 45322
= 1 45311
+ 3714 1
= 45325 39774
spec 18455 5 18456
spec 45326 1 45327
subst 45324 19 20 45328 45321
subst 45310 19 31 45323 45329
gen 45330
gen 45331
gen 45332
mp 35 45308 45333
intro 45334
+ 17 13
+ 135 17
= 1 45337
spec 18455 1 18456
spec 39020 5 45339
refl 26
law 45341
subst 45338 26 45336 45340 45342
= 45309 113
refl 20
law 45345
subst 45344 8 13 39291 45346
subst 45310 45336 26 45343 45347
subst 45312 20 26 45348 45328
gen 45349
gen 45350
gen 45351
mp 30 45335 45352
intro 45353
+ 18 193
+ 17 44077
= 45355 45356
imp 21 45357
all 45358
+ 8 0
+ 5 18186
= 45360 45361
ind 21
+ 18 0
= 45364 1
= 18 25
= 1 18125
refl 18186
law 45368
subst 45367 18186 1 41610 45369
refl 8
law 45371
subst 45366 1 18186 45370 45372
add0 8
law 45374
subst 45365 8 45361 45373 45375
mp 45362 45363 45376
+ 3714 6
= 45378 1
s 19
s 45311
= 45381 1
s 20
s 45309
= 45384 1
+ 17 9
+ 112 26455
= 45387 113
= 1 44091
subst 45389 44077 9 45043 44107
refl 45386
law 45391
subst 45388 9 44077 45390 45392
= 1 45387
addS 17 8
law 45395
subst 45394 45386 45383 45396 45392
subst 45385 45386 45356 45393 45397
= 45381 193
refl 45380
law 45400
subst 45399 19 20 3976 45401
subst 45382 45383 45356 45398 45402
addS 18 1
law 45404
subst 45379 45380 45356 45403 45405
intro 45406
gen 45407
mp 45359 45377 45408
gen 45409
gen 45410
mp 24 45354 45411
intro 45412
= 44077 41571
imp 14 45414
all 45415
= 18186 2
ind 14
= 1 18110
refl 2
law 45420
subst 45419 2 1 44827 45421
subst 44806 1 2 45422 41610
mp 45417 45418 45423
= 26455 1
s 13
= 1 41574
spec 11 1 3976
spec 10 5 45428
subst 45427 41571 45426 45429 41622
= 26455 193
refl 9
law 45432
subst 45431 8 13 3976 45433
subst 45425 45426 41571 45430 45434
subst 44092 9 41571 45435 45043
intro 45436
gen 45437
mp 45416 45424 45438
gen 45439
mp 16 45413 45440
intro 45441
+ 6 193
s 44077
= 45443 45444
imp 10 45445
all 45446
+ 193 0
= 45448 41607
ind 10
= 18180 1
subst 1384 1 18186 45370 20863
add0 193
law 45453
subst 45451 193 41607 45452 45454
mp 45449 45450 45455
+ 168 6
= 45457 1
s 7
s 41577
= 45460 1
s 9
s 26455
= 45463 193
refl 45462
law 45465
subst 45464 9 44077 45390 45466
= 45460 193
refl 45459
law 45469
subst 45468 7 9 3976 45470
subst 45461 45462 45444 45467 45471
addS 6 1
law 45473
subst 45458 45459 45444 45472 45474
intro 45475
gen 45476
mp 45447 45456 45477
gen 45478
mp 12 45442 45479
intro 45480
+ 0 193
= 45482 193
imp 3 45483
all 45484
+ 0 0
= 45486 0
ind 3
add0 0
law 45489
mp 45487 45488 45490
+ 0 6
= 45492 1
s 2
= 18111 193
refl 45494
law 45496
subst 45495 2 1 3976 45497
addS 0 1
law 45499
subst 45493 45494 193 45498 45500
intro 45501
gen 45502
mp 45485 45491 45503
mp 4 45481 45504"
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 9
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 1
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
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 5
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 4
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 2
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 4
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 3
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 1
theorem result19 : part19.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part19.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 4 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 5 result5
    (link Peanis.Theory.pa target part5.rest 9 result6
    (link Peanis.Theory.pa target part6.rest 1 result7
    (link Peanis.Theory.pa target part7.rest 1 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 5 result14
    (link Peanis.Theory.pa target part14.rest 4 result15
    (link Peanis.Theory.pa target part15.rest 2 result16
    (link Peanis.Theory.pa target part16.rest 4 result17
    (link Peanis.Theory.pa target part17.rest 3 result18
    (link Peanis.Theory.pa target part18.rest 1 result19 bodyOk))))))))))))))))))))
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
