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
= 251 315
imp 316 7
all 317
imp 318 7
* 2 315
+ 320 4
= 11 321
imp 322 7
all 323
imp 324 7
imp 325 7
imp 319 326
imp 327 7
* 130 37
s 329
= 3 330
imp 331 7
all 332
imp 333 7
* 2 330
+ 335 0
= 11 336
imp 337 7
all 338
imp 339 7
imp 340 7
imp 334 341
imp 342 7
imp 343 7
imp 328 344
imp 345 7
imp 346 7
imp 313 347
imp 348 7
imp 349 7
imp 297 350
imp 351 7
imp 352 7
all 353
imp 354 7
imp 355 7
all 356
imp 357 7
imp 358 7
all 359
imp 360 7
imp 361 84
all 362
all 363
s 5
+ 365 2
= 366 300
imp 367 7
all 368
imp 369 7
+ 305 5
= 11 371
imp 372 7
all 373
imp 374 7
imp 375 7
imp 370 376
imp 377 7
= 298 315
imp 379 7
all 380
imp 381 7
+ 320 14
= 11 383
imp 384 7
all 385
imp 386 7
imp 387 7
imp 382 388
imp 389 7
imp 390 344
imp 391 7
imp 392 7
imp 378 393
imp 394 7
imp 395 7
imp 297 396
imp 397 7
imp 398 7
all 399
imp 400 7
imp 401 7
all 402
imp 403 7
imp 404 7
all 405
imp 406 7
= 251 300
imp 408 7
all 409
imp 410 7
+ 305 4
= 11 412
imp 413 7
all 414
imp 415 7
imp 416 7
imp 411 417
imp 418 7
= 111 315
imp 420 7
all 421
imp 422 7
+ 320 15
= 11 424
imp 425 7
all 426
imp 427 7
imp 428 7
imp 423 429
imp 430 7
imp 431 344
imp 432 7
imp 433 7
imp 419 434
imp 435 7
imp 436 7
imp 297 437
imp 438 7
imp 439 7
all 440
imp 441 7
imp 442 7
all 443
imp 444 7
imp 445 7
all 446
imp 447 7
imp 407 448
all 449
all 450
s 20
s 452
+ 453 2
= 454 300
imp 455 7
all 456
imp 457 7
+ 305 452
= 11 459
imp 460 7
all 461
imp 462 7
imp 463 7
imp 458 464
imp 465 7
= 366 315
imp 467 7
all 468
imp 469 7
+ 320 5
= 11 471
imp 472 7
all 473
imp 474 7
imp 475 7
imp 470 476
imp 477 7
imp 478 344
imp 479 7
imp 480 7
imp 466 481
imp 482 7
imp 483 7
imp 297 484
imp 485 7
imp 486 7
all 487
imp 488 7
imp 489 7
all 490
imp 491 7
imp 492 7
all 493
imp 494 7
s 166
+ 496 2
= 497 300
imp 498 7
all 499
imp 500 7
+ 305 166
= 11 502
imp 503 7
all 504
imp 505 7
imp 506 7
imp 501 507
imp 508 7
+ 452 2
= 510 315
imp 511 7
all 512
imp 513 7
+ 320 20
= 11 515
imp 516 7
all 517
imp 518 7
imp 519 7
imp 514 520
imp 521 7
imp 522 344
imp 523 7
imp 524 7
imp 509 525
imp 526 7
imp 527 7
imp 297 528
imp 529 7
imp 530 7
all 531
imp 532 7
imp 533 7
all 534
imp 535 7
imp 536 7
all 537
imp 538 7
= 167 300
imp 540 7
all 541
imp 542 7
+ 305 27
= 11 544
imp 545 7
all 546
imp 547 7
imp 548 7
imp 543 549
imp 550 7
= 3 315
imp 552 7
all 553
imp 554 7
+ 320 0
= 11 556
imp 557 7
all 558
imp 559 7
imp 560 7
imp 555 561
imp 562 7
= 251 330
imp 564 7
all 565
imp 566 7
+ 335 4
= 11 568
imp 569 7
all 570
imp 571 7
imp 572 7
imp 567 573
imp 574 7
imp 575 7
imp 563 576
imp 577 7
imp 578 7
imp 551 579
imp 580 7
imp 581 7
imp 297 582
imp 583 7
imp 584 7
all 585
imp 586 7
imp 587 7
all 588
imp 589 7
imp 590 7
all 591
imp 592 7
imp 593 7
imp 539 594
imp 595 7
imp 596 7
all 597
imp 598 7
imp 495 599
all 600
all 601
all 602
= 39 18
imp 604 7
all 605
imp 606 7
* 38 101
s 608
= 59 609
imp 610 7
all 611
imp 612 7
* 2 609
+ 614 57
= 168 615
imp 616 7
all 617
imp 618 7
imp 619 7
imp 613 620
imp 621 7
* 38 4
s 623
= 59 624
imp 625 7
all 626
imp 627 7
* 2 624
+ 629 57
= 20 630
imp 631 7
all 632
imp 633 7
imp 634 7
imp 628 635
imp 636 7
imp 622 637
imp 607 638
all 639
all 640
* 17 11
= 39 642
imp 643 7
all 644
imp 645 7
* 38 27
s 647
= 59 648
imp 649 7
all 650
imp 651 7
* 2 648
+ 653 57
= 94 654
imp 655 7
all 656
imp 657 7
imp 658 7
imp 652 659
imp 660 7
+ 18 37
s 662
* 663 4
s 664
= 59 665
imp 666 7
all 667
imp 668 7
* 2 665
+ 670 57
= 20 671
imp 672 7
all 673
imp 674 7
imp 675 7
imp 669 676
imp 677 7
imp 661 678
imp 646 679
all 680
all 681
= 3 20
imp 683 7
all 684
imp 685 7
* 19 175
s 687
= 13 688
imp 689 7
all 690
imp 691 7
v n12
* 2 688
+ 694 11
= 693 695
imp 696 7
all 697
imp 698 7
imp 699 7
imp 692 700
imp 701 7
* 41 175
s 703
= 39 704
imp 705 7
all 706
imp 707 7
* 2 704
+ 709 37
= 693 710
imp 711 7
all 712
imp 713 7
imp 714 7
imp 708 715
imp 716 7
* 61 175
s 718
= 59 719
imp 720 7
all 721
imp 722 7
* 2 719
+ 724 57
= 693 725
imp 726 7
all 727
imp 728 7
imp 729 7
imp 723 730
imp 731 7
imp 732 7
imp 717 733
imp 734 7
imp 735 7
imp 702 736
imp 737 7
v n13
* 93 739
s 740
= 39 741
imp 742 7
all 743
imp 744 7
v n14
* 2 741
+ 747 37
= 746 748
imp 749 7
all 750
imp 751 7
imp 752 7
imp 745 753
imp 754 7
* 113 739
s 756
= 111 757
imp 758 7
all 759
imp 760 7
* 2 757
+ 762 15
= 746 763
imp 764 7
all 765
imp 766 7
imp 767 7
imp 761 768
imp 769 7
* 130 739
s 771
= 13 772
imp 773 7
all 774
imp 775 7
* 2 772
+ 777 11
= 746 778
imp 779 7
all 780
imp 781 7
imp 782 7
imp 776 783
imp 784 7
imp 785 7
imp 770 786
imp 787 7
imp 788 7
imp 755 789
imp 790 7
imp 791 7
imp 91 792
imp 793 7
imp 794 7
all 795
imp 796 7
imp 83 797
imp 87 798
all 799
v n15
* 93 801
s 802
= 167 803
imp 804 7
all 805
imp 806 7
v n16
* 2 803
+ 809 27
= 808 810
imp 811 7
all 812
imp 813 7
imp 814 7
imp 807 815
imp 816 7
* 113 801
s 818
= 13 819
imp 820 7
all 821
imp 822 7
* 2 819
+ 824 11
= 808 825
imp 826 7
all 827
imp 828 7
imp 829 7
imp 823 830
imp 831 7
* 130 801
s 833
= 39 834
imp 835 7
all 836
imp 837 7
* 2 834
+ 839 37
= 808 840
imp 841 7
all 842
imp 843 7
imp 844 7
imp 838 845
imp 846 7
imp 847 7
imp 832 848
imp 849 7
imp 850 7
imp 817 851
imp 852 7
imp 853 7
imp 165 854
imp 855 7
imp 856 7
all 857
imp 858 7
= 3 803
imp 860 7
all 861
imp 862 7
+ 809 0
= 808 864
imp 865 7
all 866
imp 867 7
imp 868 7
imp 863 869
imp 870 7
= 39 819
imp 872 7
all 873
imp 874 7
+ 824 37
= 808 876
imp 877 7
all 878
imp 879 7
imp 880 7
imp 875 881
imp 882 7
= 251 834
imp 884 7
all 885
imp 886 7
+ 839 4
= 808 888
imp 889 7
all 890
imp 891 7
imp 892 7
imp 887 893
imp 894 7
imp 895 7
imp 883 896
imp 897 7
imp 898 7
imp 871 899
imp 900 7
imp 901 7
imp 165 902
imp 903 7
imp 904 7
all 905
imp 906 7
imp 907 7
imp 859 908
imp 909 7
imp 910 7
all 911
imp 912 7
imp 87 913
imp 161 914
all 915
all 916
imp 917 7
imp 800 918
imp 919 7
imp 920 7
imp 85 921
imp 922 7
imp 738 923
imp 686 924
all 925
all 926
all 927
all 928
= 3 4
imp 930 7
all 931
imp 932 7
* 19 101
s 934
= 13 935
imp 936 7
all 937
imp 938 7
* 2 935
+ 940 11
= 168 941
imp 942 7
all 943
imp 944 7
imp 945 7
imp 939 946
imp 947 7
* 41 101
s 949
= 39 950
imp 951 7
all 952
imp 953 7
* 2 950
+ 955 37
= 168 956
imp 957 7
all 958
imp 959 7
imp 960 7
imp 954 961
imp 962 7
* 61 101
s 964
= 59 965
imp 966 7
all 967
imp 968 7
* 2 965
+ 970 57
= 168 971
imp 972 7
all 973
imp 974 7
imp 975 7
imp 969 976
imp 977 7
imp 978 7
imp 963 979
imp 980 7
imp 981 7
imp 948 982
imp 983 7
* 93 175
s 985
= 39 986
imp 987 7
all 988
imp 989 7
* 2 986
+ 991 37
= 693 992
imp 993 7
all 994
imp 995 7
imp 996 7
imp 990 997
imp 998 7
* 113 175
s 1000
= 111 1001
imp 1002 7
all 1003
imp 1004 7
* 2 1001
+ 1006 15
= 693 1007
imp 1008 7
all 1009
imp 1010 7
imp 1011 7
imp 1005 1012
imp 1013 7
* 130 175
s 1015
= 13 1016
imp 1017 7
all 1018
imp 1019 7
* 2 1016
+ 1021 11
= 693 1022
imp 1023 7
all 1024
imp 1025 7
imp 1026 7
imp 1020 1027
imp 1028 7
imp 1029 7
imp 1014 1030
imp 1031 7
imp 1032 7
imp 999 1033
imp 1034 7
imp 1035 7
imp 91 1036
imp 1037 7
imp 1038 7
all 1039
imp 1040 7
imp 83 1041
imp 87 1042
all 1043
= 167 741
imp 1045 7
all 1046
imp 1047 7
+ 747 27
= 746 1049
imp 1050 7
all 1051
imp 1052 7
imp 1053 7
imp 1048 1054
imp 1055 7
= 13 757
imp 1057 7
all 1058
imp 1059 7
+ 762 11
= 746 1061
imp 1062 7
all 1063
imp 1064 7
imp 1065 7
imp 1060 1066
imp 1067 7
= 39 772
imp 1069 7
all 1070
imp 1071 7
+ 777 37
= 746 1073
imp 1074 7
all 1075
imp 1076 7
imp 1077 7
imp 1072 1078
imp 1079 7
imp 1080 7
imp 1068 1081
imp 1082 7
imp 1083 7
imp 1056 1084
imp 1085 7
imp 1086 7
imp 165 1087
imp 1088 7
imp 1089 7
all 1090
imp 1091 7
= 3 741
imp 1093 7
all 1094
imp 1095 7
+ 747 0
= 746 1097
imp 1098 7
all 1099
imp 1100 7
imp 1101 7
imp 1096 1102
imp 1103 7
= 39 757
imp 1105 7
all 1106
imp 1107 7
+ 762 37
= 746 1109
imp 1110 7
all 1111
imp 1112 7
imp 1113 7
imp 1108 1114
imp 1115 7
= 251 772
imp 1117 7
all 1118
imp 1119 7
+ 777 4
= 746 1121
imp 1122 7
all 1123
imp 1124 7
imp 1125 7
imp 1120 1126
imp 1127 7
imp 1128 7
imp 1116 1129
imp 1130 7
imp 1131 7
imp 1104 1132
imp 1133 7
imp 1134 7
imp 165 1135
imp 1136 7
imp 1137 7
all 1138
imp 1139 7
imp 1140 7
imp 1092 1141
imp 1142 7
imp 1143 7
all 1144
imp 1145 7
imp 87 1146
imp 161 1147
all 1148
all 1149
imp 1150 7
imp 1044 1151
imp 1152 7
imp 1153 7
imp 85 1154
imp 1155 7
imp 984 1156
imp 933 1157
all 1158
all 1159
all 1160
all 1161
+ 20 4
= 3 1163
imp 1164 7
all 1165
imp 1166 7
* 19 27
s 1168
= 13 1169
imp 1170 7
all 1171
imp 1172 7
* 2 1169
+ 1174 11
= 94 1175
imp 1176 7
all 1177
imp 1178 7
imp 1179 7
imp 1173 1180
imp 1181 7
* 41 27
s 1183
= 39 1184
imp 1185 7
all 1186
imp 1187 7
* 2 1184
+ 1189 37
= 94 1190
imp 1191 7
all 1192
imp 1193 7
imp 1194 7
imp 1188 1195
imp 1196 7
* 61 27
s 1198
= 59 1199
imp 1200 7
all 1201
imp 1202 7
* 2 1199
+ 1204 57
= 94 1205
imp 1206 7
all 1207
imp 1208 7
imp 1209 7
imp 1203 1210
imp 1211 7
imp 1212 7
imp 1197 1213
imp 1214 7
imp 1215 7
imp 1182 1216
imp 1217 7
* 93 101
s 1219
= 39 1220
imp 1221 7
all 1222
imp 1223 7
* 2 1220
+ 1225 37
= 168 1226
imp 1227 7
all 1228
imp 1229 7
imp 1230 7
imp 1224 1231
imp 1232 7
* 113 101
s 1234
= 111 1235
imp 1236 7
all 1237
imp 1238 7
* 2 1235
+ 1240 15
= 168 1241
imp 1242 7
all 1243
imp 1244 7
imp 1245 7
imp 1239 1246
imp 1247 7
* 130 101
s 1249
= 13 1250
imp 1251 7
all 1252
imp 1253 7
* 2 1250
+ 1255 11
= 168 1256
imp 1257 7
all 1258
imp 1259 7
imp 1260 7
imp 1254 1261
imp 1262 7
imp 1263 7
imp 1248 1264
imp 1265 7
imp 1266 7
imp 1233 1267
imp 1268 7
imp 1269 7
imp 91 1270
imp 1271 7
imp 1272 7
all 1273
imp 1274 7
imp 83 1275
imp 87 1276
all 1277
= 167 986
imp 1279 7
all 1280
imp 1281 7
+ 991 27
= 693 1283
imp 1284 7
all 1285
imp 1286 7
imp 1287 7
imp 1282 1288
imp 1289 7
= 13 1001
imp 1291 7
all 1292
imp 1293 7
+ 1006 11
= 693 1295
imp 1296 7
all 1297
imp 1298 7
imp 1299 7
imp 1294 1300
imp 1301 7
= 39 1016
imp 1303 7
all 1304
imp 1305 7
+ 1021 37
= 693 1307
imp 1308 7
all 1309
imp 1310 7
imp 1311 7
imp 1306 1312
imp 1313 7
imp 1314 7
imp 1302 1315
imp 1316 7
imp 1317 7
imp 1290 1318
imp 1319 7
imp 1320 7
imp 165 1321
imp 1322 7
imp 1323 7
all 1324
imp 1325 7
= 3 986
imp 1327 7
all 1328
imp 1329 7
+ 991 0
= 693 1331
imp 1332 7
all 1333
imp 1334 7
imp 1335 7
imp 1330 1336
imp 1337 7
= 39 1001
imp 1339 7
all 1340
imp 1341 7
+ 1006 37
= 693 1343
imp 1344 7
all 1345
imp 1346 7
imp 1347 7
imp 1342 1348
imp 1349 7
= 251 1016
imp 1351 7
all 1352
imp 1353 7
+ 1021 4
= 693 1355
imp 1356 7
all 1357
imp 1358 7
imp 1359 7
imp 1354 1360
imp 1361 7
imp 1362 7
imp 1350 1363
imp 1364 7
imp 1365 7
imp 1338 1366
imp 1367 7
imp 1368 7
imp 165 1369
imp 1370 7
imp 1371 7
all 1372
imp 1373 7
imp 1374 7
imp 1326 1375
imp 1376 7
imp 1377 7
all 1378
imp 1379 7
imp 87 1380
imp 161 1381
all 1382
all 1383
imp 1384 7
imp 1278 1385
imp 1386 7
imp 1387 7
imp 85 1388
imp 1389 7
imp 1218 1390
imp 1167 1391
all 1392
all 1393
all 1394
all 1395
imp 1162 1396
imp 929 1397
imp 682 1398
imp 641 1399
all 1400
all 1401
all 1402
all 1403
all 1404
all 1405
all 1406
all 1407
* 17 20
= 39 1409
imp 1410 7
all 1411
imp 1412 7
imp 622 661
imp 1413 1414
all 1415
all 1416
= 3 94
imp 1418 7
all 1419
imp 1420 7
imp 1421 924
all 1422
all 1423
all 1424
all 1425
* 19 4
s 1427
= 13 1428
imp 1429 7
all 1430
imp 1431 7
* 2 1428
+ 1433 11
= 20 1434
imp 1435 7
all 1436
imp 1437 7
imp 1438 7
imp 1432 1439
imp 1440 7
* 41 4
s 1442
= 39 1443
imp 1444 7
all 1445
imp 1446 7
* 2 1443
+ 1448 37
= 20 1449
imp 1450 7
all 1451
imp 1452 7
imp 1453 7
imp 1447 1454
imp 1455 7
* 61 4
s 1457
= 59 1458
imp 1459 7
all 1460
imp 1461 7
* 2 1458
+ 1463 57
= 20 1464
imp 1465 7
all 1466
imp 1467 7
imp 1468 7
imp 1462 1469
imp 1470 7
imp 1471 7
imp 1456 1472
imp 1473 7
imp 1474 7
imp 1441 1475
imp 1476 7
* 93 27
s 1478
= 39 1479
imp 1480 7
all 1481
imp 1482 7
* 2 1479
+ 1484 37
= 94 1485
imp 1486 7
all 1487
imp 1488 7
imp 1489 7
imp 1483 1490
imp 1491 7
* 113 27
s 1493
= 111 1494
imp 1495 7
all 1496
imp 1497 7
* 2 1494
+ 1499 15
= 94 1500
imp 1501 7
all 1502
imp 1503 7
imp 1504 7
imp 1498 1505
imp 1506 7
* 130 27
s 1508
= 13 1509
imp 1510 7
all 1511
imp 1512 7
* 2 1509
+ 1514 11
= 94 1515
imp 1516 7
all 1517
imp 1518 7
imp 1519 7
imp 1513 1520
imp 1521 7
imp 1522 7
imp 1507 1523
imp 1524 7
imp 1525 7
imp 1492 1526
imp 1527 7
imp 1528 7
imp 91 1529
imp 1530 7
imp 1531 7
all 1532
imp 1533 7
imp 83 1534
imp 87 1535
all 1536
= 167 1220
imp 1538 7
all 1539
imp 1540 7
+ 1225 27
= 168 1542
imp 1543 7
all 1544
imp 1545 7
imp 1546 7
imp 1541 1547
imp 1548 7
= 13 1235
imp 1550 7
all 1551
imp 1552 7
+ 1240 11
= 168 1554
imp 1555 7
all 1556
imp 1557 7
imp 1558 7
imp 1553 1559
imp 1560 7
= 39 1250
imp 1562 7
all 1563
imp 1564 7
+ 1255 37
= 168 1566
imp 1567 7
all 1568
imp 1569 7
imp 1570 7
imp 1565 1571
imp 1572 7
imp 1573 7
imp 1561 1574
imp 1575 7
imp 1576 7
imp 1549 1577
imp 1578 7
imp 1579 7
imp 165 1580
imp 1581 7
imp 1582 7
all 1583
imp 1584 7
= 3 1220
imp 1586 7
all 1587
imp 1588 7
+ 1225 0
= 168 1590
imp 1591 7
all 1592
imp 1593 7
imp 1594 7
imp 1589 1595
imp 1596 7
= 39 1235
imp 1598 7
all 1599
imp 1600 7
+ 1240 37
= 168 1602
imp 1603 7
all 1604
imp 1605 7
imp 1606 7
imp 1601 1607
imp 1608 7
= 251 1250
imp 1610 7
all 1611
imp 1612 7
+ 1255 4
= 168 1614
imp 1615 7
all 1616
imp 1617 7
imp 1618 7
imp 1613 1619
imp 1620 7
imp 1621 7
imp 1609 1622
imp 1623 7
imp 1624 7
imp 1597 1625
imp 1626 7
imp 1627 7
imp 165 1628
imp 1629 7
imp 1630 7
all 1631
imp 1632 7
imp 1633 7
imp 1585 1634
imp 1635 7
imp 1636 7
all 1637
imp 1638 7
imp 87 1639
imp 161 1640
all 1641
all 1642
imp 1643 7
imp 1537 1644
imp 1645 7
imp 1646 7
imp 85 1647
imp 1648 7
s 94
= 3 1650
imp 1651 7
all 1652
imp 1653 7
imp 1654 1157
all 1655
all 1656
all 1657
all 1658
imp 1649 1659
imp 1477 1660
imp 1426 1661
imp 1417 1662
all 1663
all 1664
all 1665
all 1666
all 1667
all 1668
all 1669
all 1670
imp 1671 7
imp 1408 1672
imp 1673 7
imp 1674 7
imp 603 1675
imp 1676 7
imp 1677 7
imp 451 1678
imp 1679 7
imp 1680 7
imp 364 1681
imp 1682 7"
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
= 562 739
imp 2380 89
all 2381
imp 2382 89
* 880 798
s 2384
= 665 2385
imp 2386 89
all 2387
imp 2388 89
* 1 2385
+ 2390 112
= 861 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
imp 2389 2396
imp 2397 89
* 897 798
s 2399
= 169 2400
imp 2401 89
all 2402
imp 2403 89
* 1 2400
+ 2405 17
= 861 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 2404 2411
imp 2412 89
* 914 798
s 2414
= 7 2415
imp 2416 89
all 2417
imp 2418 89
* 1 2415
+ 2420 5
= 861 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 2419 2426
imp 2427 89
imp 2428 89
imp 2413 2429
imp 2430 89
imp 2431 89
imp 2398 2432
imp 2433 89
= 169 1728
imp 2435 89
all 2436
imp 2437 89
+ 1734 17
= 1733 2439
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
imp 2438 2444
imp 2445 89
= 1680 1744
imp 2447 89
all 2448
imp 2449 89
+ 1749 51
= 1733 2451
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
imp 2450 2456
imp 2457 89
= 665 1759
imp 2459 89
all 2460
imp 2461 89
+ 1764 112
= 1733 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2462 2468
imp 2469 89
imp 2470 89
imp 2458 2471
imp 2472 89
imp 2473 89
imp 2446 2474
imp 2475 89
imp 2476 89
imp 1667 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 1660 2482
imp 1663 2483
all 2484
* 1397 2050
s 2486
= 1726 2487
imp 2488 89
all 2489
imp 2490 89
v n15
* 1 2487
+ 2493 519
= 2492 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 2491 2499
imp 2500 89
* 1414 2050
s 2502
= 665 2503
imp 2504 89
all 2505
imp 2506 89
* 1 2503
+ 2508 112
= 2492 2509
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 2507 2514
imp 2515 89
* 1431 2050
s 2517
= 169 2518
imp 2519 89
all 2520
imp 2521 89
* 1 2518
+ 2523 17
= 2492 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 2522 2529
imp 2530 89
imp 2531 89
imp 2516 2532
imp 2533 89
imp 2534 89
imp 2501 2535
imp 2536 89
imp 2537 89
imp 1724 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
= 562 2487
imp 2544 89
all 2545
imp 2546 89
+ 2493 127
= 2492 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 2547 2553
imp 2554 89
= 169 2503
imp 2556 89
all 2557
imp 2558 89
+ 2508 17
= 2492 2560
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2559 2565
imp 2566 89
= 1019 2518
imp 2568 89
all 2569
imp 2570 89
+ 2523 364
= 2492 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 2571 2577
imp 2578 89
imp 2579 89
imp 2567 2580
imp 2581 89
imp 2582 89
imp 2555 2583
imp 2584 89
imp 2585 89
imp 1724 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 2543 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 1663 2597
imp 1720 2598
all 2599
all 2600
imp 2601 89
imp 2485 2602
imp 2603 89
imp 2604 89
imp 1662 2605
imp 2606 89
imp 2434 2607
imp 2383 2608
all 2609
all 2610
all 2611
all 2612
imp 567 2367
all 2614
all 2615
all 2616
all 2617
* 1397 17
s 2619
= 1265 2620
imp 2621 89
all 2622
imp 2623 89
* 1 2620
+ 2625 512
= 112 2626
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
imp 2624 2631
imp 2632 89
* 1414 17
s 2634
= 1019 2635
imp 2636 89
all 2637
imp 2638 89
* 1 2635
+ 2640 364
= 112 2641
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 2639 2646
imp 2647 89
* 1431 17
s 2649
= 562 2650
imp 2651 89
all 2652
imp 2653 89
* 1 2650
+ 2655 127
= 112 2656
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
imp 2654 2661
imp 2662 89
imp 2663 89
imp 2648 2664
imp 2665 89
imp 2666 89
imp 2633 2667
imp 2668 89
imp 2669 89
imp 2618 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 986 2681
imp 878 2682
imp 2613 2683
all 2684
all 2685
all 2686
all 2687
all 2688
all 2689
all 2690
s 563
+ 2692 1
= 2693 2620
imp 2694 89
all 2695
imp 2696 89
+ 2625 563
= 112 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2697 2703
imp 2704 89
= 216 2635
imp 2706 89
all 2707
imp 2708 89
+ 2640 0
= 112 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2709 2715
imp 2716 89
imp 2717 2664
imp 2718 89
imp 2719 89
imp 2705 2720
imp 2721 89
imp 2722 89
imp 2618 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
= 1019 2620
imp 2735 89
all 2736
imp 2737 89
+ 2625 364
= 112 2739
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 2738 2744
imp 2745 89
= 1680 2635
imp 2747 89
all 2748
imp 2749 89
+ 2640 51
= 112 2751
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
imp 2750 2756
imp 2757 89
imp 2758 2664
imp 2759 89
imp 2760 89
imp 2746 2761
imp 2762 89
imp 2763 89
imp 2618 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2734 2775
all 2776
all 2777
s 1264
+ 2779 1
= 2780 2620
imp 2781 89
all 2782
imp 2783 89
+ 2625 1264
= 112 2785
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
imp 2784 2790
imp 2791 89
= 2693 2635
imp 2793 89
all 2794
imp 2795 89
+ 2640 563
= 112 2797
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
imp 2796 2802
imp 2803 89
imp 2804 2664
imp 2805 89
imp 2806 89
imp 2792 2807
imp 2808 89
imp 2809 89
imp 2618 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
s 1725
+ 2822 1
= 2823 2620
imp 2824 89
all 2825
imp 2826 89
+ 2625 1725
= 112 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2827 2833
imp 2834 89
= 1265 2635
imp 2836 89
all 2837
imp 2838 89
+ 2640 512
= 112 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 2839 2845
imp 2846 89
imp 2847 2664
imp 2848 89
imp 2849 89
imp 2835 2850
imp 2851 89
imp 2852 89
imp 2618 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
= 1726 2620
imp 2865 89
all 2866
imp 2867 89
+ 2625 519
= 112 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 2868 2874
imp 2875 89
= 562 2635
imp 2877 89
all 2878
imp 2879 89
+ 2640 127
= 112 2881
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
imp 2880 2886
imp 2887 89
= 1019 2650
imp 2889 89
all 2890
imp 2891 89
+ 2655 364
= 112 2893
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
imp 2892 2898
imp 2899 89
imp 2900 89
imp 2888 2901
imp 2902 89
imp 2903 89
imp 2876 2904
imp 2905 89
imp 2906 89
imp 2618 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 2864 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2821 2924
all 2925
all 2926
all 2927
= 169 879
imp 2929 89
all 2930
imp 2931 89
= 7 381
imp 2933 89
all 2934
imp 2935 89
* 1 381
+ 2937 5
= 512 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
imp 2936 2943
imp 2944 89
imp 807 2945
imp 2932 2946
all 2947
all 2948
+ 879 17
s 2950
* 2951 364
s 2952
= 7 2953
imp 2954 89
all 2955
imp 2956 89
* 1 2953
+ 2958 5
= 512 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 2957 2964
imp 2965 89
imp 699 2966
imp 2356 2967
all 2968
all 2969
= 562 512
imp 2971 89
all 2972
imp 2973 89
* 880 861
s 2975
= 665 2976
imp 2977 89
all 2978
imp 2979 89
* 1 2976
+ 2981 112
= 1098 2982
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 2980 2987
imp 2988 89
* 897 861
s 2990
= 169 2991
imp 2992 89
all 2993
imp 2994 89
* 1 2991
+ 2996 17
= 1098 2997
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
imp 2995 3002
imp 3003 89
* 914 861
s 3005
= 7 3006
imp 3007 89
all 3008
imp 3009 89
* 1 3006
+ 3011 5
= 1098 3012
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
imp 3010 3017
imp 3018 89
imp 3019 89
imp 3004 3020
imp 3021 89
imp 3022 89
imp 2989 3023
imp 3024 89
= 169 2045
imp 3026 89
all 3027
imp 3028 89
+ 2051 17
= 2050 3030
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 3029 3035
imp 3036 89
= 1680 2061
imp 3038 89
all 3039
imp 3040 89
+ 2066 51
= 2050 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 3041 3047
imp 3048 89
= 665 2076
imp 3050 89
all 3051
imp 3052 89
+ 2081 112
= 2050 3054
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
imp 3053 3059
imp 3060 89
imp 3061 89
imp 3049 3062
imp 3063 89
imp 3064 89
imp 3037 3065
imp 3066 89
imp 3067 89
imp 1667 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 1660 3073
imp 1663 3074
all 3075
* 1397 2492
s 3077
= 1726 3078
imp 3079 89
all 3080
imp 3081 89
v n16
* 1 3078
+ 3084 519
= 3083 3085
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
imp 3082 3090
imp 3091 89
* 1414 2492
s 3093
= 665 3094
imp 3095 89
all 3096
imp 3097 89
* 1 3094
+ 3099 112
= 3083 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
imp 3098 3105
imp 3106 89
* 1431 2492
s 3108
= 169 3109
imp 3110 89
all 3111
imp 3112 89
* 1 3109
+ 3114 17
= 3083 3115
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 3113 3120
imp 3121 89
imp 3122 89
imp 3107 3123
imp 3124 89
imp 3125 89
imp 3092 3126
imp 3127 89
imp 3128 89
imp 1724 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
= 562 3078
imp 3135 89
all 3136
imp 3137 89
+ 3084 127
= 3083 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
imp 3138 3144
imp 3145 89
= 169 3094
imp 3147 89
all 3148
imp 3149 89
+ 3099 17
= 3083 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3150 3156
imp 3157 89
= 1019 3109
imp 3159 89
all 3160
imp 3161 89
+ 3114 364
= 3083 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 3162 3168
imp 3169 89
imp 3170 89
imp 3158 3171
imp 3172 89
imp 3173 89
imp 3146 3174
imp 3175 89
imp 3176 89
imp 1724 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
imp 3134 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 1663 3188
imp 1720 3189
all 3190
all 3191
imp 3192 89
imp 3076 3193
imp 3194 89
imp 3195 89
imp 1662 3196
imp 3197 89
imp 3025 3198
imp 2974 3199
all 3200
all 3201
all 3202
all 3203
imp 1179 2165
imp 878 3205
all 3206
all 3207
all 3208
all 3209
+ 512 364
= 562 3211
imp 3212 89
all 3213
imp 3214 89
* 880 519
s 3216
= 665 3217
imp 3218 89
all 3219
imp 3220 89
* 1 3217
+ 3222 112
= 690 3223
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
imp 3221 3228
imp 3229 89
* 897 519
s 3231
= 169 3232
imp 3233 89
all 3234
imp 3235 89
* 1 3232
+ 3237 17
= 690 3238
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 3236 3243
imp 3244 89
* 914 519
s 3246
= 7 3247
imp 3248 89
all 3249
imp 3250 89
* 1 3247
+ 3252 5
= 690 3253
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
imp 3251 3258
imp 3259 89
imp 3260 89
imp 3245 3261
imp 3262 89
imp 3263 89
imp 3230 3264
imp 3265 89
imp 1667 2213
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 1660 3271
imp 1663 3272
all 3273
imp 1724 2269
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 1724 2317
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
imp 3279 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 1663 3290
imp 1720 3291
all 3292
all 3293
imp 3294 89
imp 3274 3295
imp 3296 89
imp 3297 89
imp 1662 3298
imp 3299 89
imp 3266 3300
imp 3215 3301
all 3302
all 3303
all 3304
all 3305
imp 3210 3306
imp 3204 3307
imp 2970 3308
imp 2949 3309
all 3310
all 3311
all 3312
all 3313
all 3314
all 3315
all 3316
all 3317
= 169 1020
imp 3319 89
all 3320
imp 3321 89
imp 807 699
imp 3322 3323
all 3324
all 3325
= 562 690
imp 3327 89
all 3328
imp 3329 89
imp 3330 3199
all 3331
all 3332
all 3333
all 3334
* 880 364
s 3336
= 665 3337
imp 3338 89
all 3339
imp 3340 89
* 1 3337
+ 3342 112
= 512 3343
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
imp 3341 3348
imp 3349 89
* 897 364
s 3351
= 169 3352
imp 3353 89
all 3354
imp 3355 89
* 1 3352
+ 3357 17
= 512 3358
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
imp 3356 3363
imp 3364 89
* 914 364
s 3366
= 7 3367
imp 3368 89
all 3369
imp 3370 89
* 1 3367
+ 3372 5
= 512 3373
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
imp 3371 3378
imp 3379 89
imp 3380 89
imp 3365 3381
imp 3382 89
imp 3383 89
imp 3350 3384
imp 3385 89
= 169 1460
imp 3387 89
all 3388
imp 3389 89
+ 1465 17
= 690 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
imp 3390 3396
imp 3397 89
= 1680 1475
imp 3399 89
all 3400
imp 3401 89
+ 1480 51
= 690 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 3402 3408
imp 3409 89
= 665 1490
imp 3411 89
all 3412
imp 3413 89
+ 1495 112
= 690 3415
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
imp 3414 3420
imp 3421 89
imp 3422 89
imp 3410 3423
imp 3424 89
imp 3425 89
imp 3398 3426
imp 3427 89
imp 3428 89
imp 1667 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 1660 3434
imp 1663 3435
all 3436
= 1726 1399
imp 3438 89
all 3439
imp 3440 89
+ 1404 519
= 798 3442
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 3441 3447
imp 3448 89
imp 3449 1450
imp 3450 89
imp 3451 89
imp 1724 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
= 169 1416
imp 3458 89
all 3459
imp 3460 89
+ 1421 17
= 798 3462
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
imp 3461 3467
imp 3468 89
= 1019 1433
imp 3470 89
all 3471
imp 3472 89
+ 1438 364
= 798 3474
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 3473 3479
imp 3480 89
imp 3481 89
imp 3469 3482
imp 3483 89
imp 3484 89
imp 1412 3485
imp 3486 89
imp 3487 89
imp 1724 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
imp 3457 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 1663 3499
imp 1720 3500
all 3501
all 3502
imp 3503 89
imp 3437 3504
imp 3505 89
imp 3506 89
imp 1662 3507
imp 3508 89
s 690
= 562 3510
imp 3511 89
all 3512
imp 3513 89
imp 3514 3205
all 3515
all 3516
all 3517
all 3518
imp 3509 3519
imp 3386 3520
imp 3335 3521
imp 3326 3522
all 3523
all 3524
all 3525
all 3526
all 3527
all 3528
all 3529
all 3530
imp 3531 89
imp 3318 3532
imp 3533 89
imp 3534 89
imp 2928 3535
imp 3536 89
imp 3537 89
imp 2778 3538
imp 3539 89
= 216 2620
imp 3541 89
all 3542
imp 3543 89
+ 2625 0
= 112 3545
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
imp 3544 3550
imp 3551 89
imp 3552 2667
imp 3553 89
imp 3554 89
imp 2618 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 1661
all 3567
all 3568
hyp
= 5 168
= 17 222
= 112 561
= 0 0
imp 3574 3573
= 0 193
= 364 0
* 1397 127
s 3578
= 169 3579
imp 3580 89
all 3581
imp 3582 89
* 1 3579
+ 3584 17
= 364 3585
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 3583 3590
imp 3591 89
* 1414 127
s 3593
= 1680 3594
imp 3595 89
all 3596
imp 3597 89
* 1 3594
+ 3599 51
= 364 3600
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 3598 3605
imp 3606 89
* 1431 127
s 3608
= 1265 3609
imp 3610 89
all 3611
imp 3612 89
* 1 3609
+ 3614 512
= 364 3615
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
imp 3613 3620
imp 3621 89
imp 3622 89
imp 3607 3623
imp 3624 89
imp 3625 89
imp 3592 3626
imp 3627 89
imp 3628 89
imp 423 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3577 3634
imp 3576 3635
all 3636
= 0 6
= 512 193
* 1397 512
s 3640
= 216 3641
imp 3642 89
all 3643
imp 3644 89
* 1 3641
+ 3646 0
= 519 3647
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
imp 3645 3652
imp 3653 89
* 1414 512
s 3655
= 665 3656
imp 3657 89
all 3658
imp 3659 89
* 1 3656
+ 3661 112
= 519 3662
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 3660 3667
imp 3668 89
* 1431 512
s 3670
= 169 3671
imp 3672 89
all 3673
imp 3674 89
* 1 3671
+ 3676 17
= 519 3677
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
imp 3675 3682
imp 3683 89
imp 3684 89
imp 3669 3685
imp 3686 89
imp 3687 89
imp 3654 3688
imp 3689 89
imp 3690 89
imp 1395 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
= 562 3641
imp 3697 89
all 3698
imp 3699 89
+ 3646 127
= 519 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 3700 3706
imp 3707 89
= 169 3656
imp 3709 89
all 3710
imp 3711 89
+ 3661 17
= 519 3713
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
imp 3712 3718
imp 3719 89
+ 3510 1
= 3721 3671
imp 3722 89
all 3723
imp 3724 89
+ 3676 690
= 519 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 3725 3731
imp 3732 89
imp 3733 89
imp 3720 3734
imp 3735 89
imp 3736 89
imp 3708 3737
imp 3738 89
imp 3739 89
imp 1395 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
imp 3696 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3639 3751
imp 3638 3752
all 3753
all 3754
imp 3755 89
imp 3637 3756
imp 3757 89
imp 3758 89
imp 3575 3759
= 7 6
imp 3761 89
all 3762
imp 3763 89
= 169 168
imp 3765 89
all 3766
imp 3767 89
* 849 17
s 3769
* 3770 112
s 3771
= 216 3772
imp 3773 89
all 3774
imp 3775 89
* 1 3772
+ 3777 0
= 127 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 3776 3783
imp 3784 89
+ 3769 51
s 3786
* 3787 112
s 3788
= 1265 3789
imp 3790 89
all 3791
imp 3792 89
* 1 3789
+ 3794 512
= 127 3795
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
imp 3793 3800
imp 3801 89
+ 3769 848
s 3803
* 3804 112
s 3805
= 7 3806
imp 3807 89
all 3808
imp 3809 89
* 1 3806
+ 3811 5
= 127 3812
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
imp 3810 3817
imp 3818 89
imp 3819 89
imp 3802 3820
imp 3821 89
imp 3822 89
imp 3785 3823
imp 3824 89
= 1 563
imp 3574 3826
= 512 0
= 7 127
imp 3829 89
all 3830
imp 3831 89
* 1397 364
s 3833
= 169 3834
imp 3835 89
all 3836
imp 3837 89
* 1 3834
+ 3839 17
= 512 3840
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
imp 3838 3845
imp 3846 89
* 1414 364
s 3848
= 1680 3849
imp 3850 89
all 3851
imp 3852 89
* 1 3849
+ 3854 51
= 512 3855
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
imp 3853 3860
imp 3861 89
* 1431 364
s 3863
= 665 3864
imp 3865 89
all 3866
imp 3867 89
* 1 3864
+ 3869 112
= 512 3870
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
imp 3868 3875
imp 3876 89
imp 3877 89
imp 3862 3878
imp 3879 89
imp 3880 89
imp 3847 3881
imp 3882 89
imp 3883 89
imp 3832 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3828 3889
imp 3576 3890
all 3891
= 519 193
= 216 1460
imp 3894 89
all 3895
imp 3896 89
+ 1465 0
= 690 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 3897 3903
imp 3904 89
imp 3905 1507
imp 3906 89
imp 3907 89
imp 1667 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
= 169 1475
imp 3914 89
all 3915
imp 3916 89
+ 1480 17
= 690 3918
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 3917 3923
imp 3924 89
= 1019 1490
imp 3926 89
all 3927
imp 3928 89
+ 1495 364
= 690 3930
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
imp 3929 3935
imp 3936 89
imp 3937 89
imp 3925 3938
imp 3939 89
imp 3940 89
imp 1473 3941
imp 3942 89
imp 3943 89
imp 1667 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
imp 3913 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3893 3955
imp 3638 3956
all 3957
all 3958
imp 3959 89
imp 3892 3960
imp 3961 89
imp 3962 89
imp 3827 3963
imp 3964 89
imp 3825 3965
imp 3768 3966
= 665 222
imp 3968 89
all 3969
imp 3970 89
s 2352
* 3972 127
s 3973
= 216 3974
imp 3975 89
all 3976
imp 3977 89
* 1 3974
+ 3979 0
= 364 3980
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
imp 3978 3985
imp 3986 89
+ 2352 51
s 3988
* 3989 127
s 3990
= 169 3991
imp 3992 89
all 3993
imp 3994 89
* 1 3991
+ 3996 17
= 364 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
imp 3995 4002
imp 4003 89
+ 2352 848
s 4005
* 4006 127
s 4007
= 7 4008
imp 4009 89
all 4010
imp 4011 89
* 1 4008
+ 4013 5
= 364 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
imp 4012 4019
imp 4020 89
imp 4021 89
imp 4004 4022
imp 4023 89
imp 4024 89
imp 3987 4025
imp 4026 89
imp 3574 1661
= 169 3641
imp 4029 89
all 4030
imp 4031 89
+ 3646 17
= 519 4033
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 4032 4038
imp 4039 89
= 1680 3656
imp 4041 89
all 4042
imp 4043 89
+ 3661 51
= 519 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4044 4050
imp 4051 89
= 665 3671
imp 4053 89
all 4054
imp 4055 89
+ 3676 112
= 519 4057
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 4056 4062
imp 4063 89
imp 4064 89
imp 4052 4065
imp 4066 89
imp 4067 89
imp 4040 4068
imp 4069 89
imp 4070 89
imp 1395 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 1660 4076
imp 3576 4077
all 4078
= 7 519
imp 4080 89
all 4081
imp 4082 89
= 216 1591
imp 4084 89
all 4085
imp 4086 89
+ 1596 0
= 739 4088
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
imp 4087 4093
imp 4094 89
imp 4095 1638
imp 4096 89
imp 4097 89
imp 4083 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
= 169 1606
imp 4104 89
all 4105
imp 4106 89
+ 1611 17
= 739 4108
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
imp 4107 4113
imp 4114 89
= 1019 1621
imp 4116 89
all 4117
imp 4118 89
+ 1626 364
= 739 4120
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 4119 4125
imp 4126 89
imp 4127 89
imp 4115 4128
imp 4129 89
imp 4130 89
imp 1604 4131
imp 4132 89
imp 4133 89
imp 4083 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
imp 4103 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 1663 4145
imp 3638 4146
all 4147
all 4148
imp 4149 89
imp 4079 4150
imp 4151 89
imp 4152 89
imp 4028 4153
imp 4154 89
imp 4027 4155
imp 3971 4156
all 4157
= 562 561
imp 4159 89
all 4160
imp 4161 89
imp 3386 3509
imp 4162 4163
all 4164
all 4165
spec 2617 1 3570
spec 4166 0 4167
spec 4158 127 4168
spec 3967 112 4169
spec 92 193 3570
mp 3764 4170 4171
mp 3554 4172 3570
mp 3575 3570 3570
intro 4174
intro 4175
mp 3760 4173 4176
intro 4177
dne 4178
refl 0
law 4180
mp 3574 4179 4181
intro 4182
mp 3554 3570 3570
intro 4184
intro 4185
mp 3556 3570 4186
intro 4187
dne 4188
mp 3554 4183 4189
intro 4190
mp 2618 3570 3570
intro 4192
intro 4193
mp 3556 3570 4194
intro 4195
dne 4196
mp 2618 4191 4197
intro 4198
mp 3557 4199 3570
mp 3573 3570 4200
intro 4201
gen 4202
mp 3559 3570 4203
intro 4204
dne 4205
mp 3572 3570 4206
intro 4207
gen 4208
mp 3562 3570 4209
intro 4210
dne 4211
mp 3571 3570 4212
intro 4213
gen 4214
mp 3565 3570 4215
intro 4216
dne 4217
intro 4218
gen 4219
gen 4220
mp 3569 3570 4221
imp 2758 2901
imp 4223 89
imp 4224 89
imp 2633 4225
imp 4226 89
imp 4227 89
imp 2618 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
= 1265 2650
imp 4240 89
all 4241
imp 4242 89
+ 2655 512
= 112 4244
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
imp 4243 4249
imp 4250 89
imp 4251 89
imp 2758 4252
imp 4253 89
imp 4254 89
imp 2876 4255
imp 4256 89
imp 4257 89
imp 2618 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
= 3721 2620
imp 4270 89
all 4271
imp 4272 89
+ 2625 690
= 112 4274
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
imp 4273 4279
imp 4280 89
= 1726 2650
imp 4282 89
all 4283
imp 4284 89
+ 2655 519
= 112 4286
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
imp 4285 4291
imp 4292 89
imp 4293 89
imp 2758 4294
imp 4295 89
imp 4296 89
imp 4281 4297
imp 4298 89
imp 4299 89
imp 2618 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
* 1397 112
s 4312
= 1265 4313
imp 4314 89
all 4315
imp 4316 89
* 1 4313
+ 4318 512
= 127 4319
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
imp 4317 4324
imp 4325 89
* 1414 112
s 4327
= 1680 4328
imp 4329 89
all 4330
imp 4331 89
* 1 4328
+ 4333 51
= 127 4334
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
imp 4332 4339
imp 4340 89
* 1431 112
s 4342
= 1019 4343
imp 4344 89
all 4345
imp 4346 89
* 1 4343
+ 4348 364
= 127 4349
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 4347 4354
imp 4355 89
imp 4356 89
imp 4341 4357
imp 4358 89
imp 4359 89
imp 4326 4360
imp 4361 89
imp 4362 89
imp 379 4363
imp 4364 89
imp 4365 89
all 4366
= 561 561
= 563 193
imp 3574 3634
imp 4369 4370
all 4371
= 1264 6
s 739
s 4374
+ 4375 1
= 4376 3641
imp 4377 89
all 4378
imp 4379 89
+ 3646 4374
= 519 4381
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 4380 4386
imp 4387 89
imp 4388 3688
imp 4389 89
imp 4390 89
imp 1395 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 3746
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 3576 4401
imp 4373 4402
all 4403
all 4404
imp 4405 89
imp 4372 4406
= 561 0
= 112 51
imp 4408 4409
imp 4407 89
imp 4411 89
imp 4410 4412
= 2780 3772
imp 4414 89
all 4415
imp 4416 89
+ 3777 1264
= 127 4418
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
imp 4417 4423
imp 4424 89
= 216 3789
imp 4426 89
all 4427
imp 4428 89
+ 3794 0
= 127 4430
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 4429 4435
imp 4436 89
imp 4437 3820
imp 4438 89
imp 4439 89
imp 4425 4440
imp 4441 89
= 563 0
= 1 51
imp 4443 4444
= 1264 193
imp 3574 3889
imp 4446 4447
all 4448
= 1725 6
s 798
s 4451
+ 4452 1
= 4453 1460
imp 4454 89
all 4455
imp 4456 89
+ 1465 4451
= 690 4458
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
imp 4457 4463
imp 4464 89
imp 4465 1507
imp 4466 89
imp 4467 89
imp 1667 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 3950
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 3576 4478
imp 4450 4479
all 4480
all 4481
imp 4482 89
imp 4449 4483
imp 4484 89
imp 4485 89
imp 4445 4486
imp 4487 89
imp 4442 4488
imp 3768 4489
= 2823 3974
imp 4491 89
all 4492
imp 4493 89
+ 3979 1725
= 364 4495
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
imp 4494 4500
imp 4501 89
imp 4502 4025
imp 4503 89
= 1264 0
imp 4505 1661
= 1725 193
imp 4507 4077
all 4508
= 3510 6
s 861
s 4511
+ 4512 1
= 4513 1591
imp 4514 89
all 4515
imp 4516 89
+ 1596 4511
= 739 4518
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 4517 4523
imp 4524 89
imp 4525 1638
imp 4526 89
imp 4527 89
imp 4083 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 4140
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 1663 4538
imp 4510 4539
all 4540
all 4541
imp 4542 89
imp 4509 4543
imp 4544 89
imp 4545 89
imp 4506 4546
imp 4547 89
imp 4504 4548
imp 3971 4549
all 4550
spec 4166 561 4167
spec 4551 0 4552
spec 4490 112 4553
mp 3764 4554 4171
mp 2722 4555 3570
mp 4411 3570 3570
intro 4557
intro 4558
mp 4413 4556 4559
intro 4560
dne 4561
mp 4372 3570 3570
intro 4563
intro 4564
mp 4407 4562 4565
intro 4566
dne 4567
spec 4371 127 4568
refl 561
law 4570
mp 4368 4569 4571
mp 3574 4572 4181
+ 4374 1
= 4574 2620
imp 4575 89
all 4576
imp 4577 89
+ 2625 739
= 112 4579
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
imp 4578 4584
imp 4585 89
= 3721 2650
imp 4587 89
all 4588
imp 4589 89
+ 2655 690
= 112 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
imp 4590 4596
imp 4597 89
imp 4598 89
imp 2758 4599
imp 4600 89
imp 4601 89
imp 4586 4602
imp 4603 89
imp 4604 89
imp 2618 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
= 7 168
imp 4617 89
all 4618
imp 4619 89
= 562 1264
imp 4621 89
all 4622
imp 4623 89
imp 4624 3301
all 4625
all 4626
all 4627
all 4628
= 562 1725
imp 4630 89
all 4631
imp 4632 89
imp 4633 2361
all 4634
all 4635
all 4636
all 4637
* 3770 127
s 4639
= 1726 4640
imp 4641 89
all 4642
imp 4643 89
* 1 4640
+ 4645 519
= 364 4646
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
imp 4644 4651
imp 4652 89
* 3787 127
s 4654
= 1680 4655
imp 4656 89
all 4657
imp 4658 89
* 1 4655
+ 4660 51
= 364 4661
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
imp 4659 4666
imp 4667 89
* 3804 127
s 4669
= 7 4670
imp 4671 89
all 4672
imp 4673 89
* 1 4670
+ 4675 5
= 364 4676
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
imp 4674 4681
imp 4682 89
imp 4683 89
imp 4668 4684
imp 4685 89
imp 4686 89
imp 4653 4687
imp 4688 89
+ 4451 1
= 4690 2620
imp 4691 89
all 4692
imp 4693 89
+ 2625 798
= 112 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
imp 4694 4700
imp 4701 89
imp 4702 2761
imp 4703 89
imp 4704 89
imp 2618 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4689 4716
imp 586 4717
imp 4638 4718
= 665 561
imp 4720 89
all 4721
imp 4722 89
* 3972 364
s 4724
= 3721 4725
imp 4726 89
all 4727
imp 4728 89
* 1 4725
+ 4730 690
= 512 4731
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
imp 4729 4736
imp 4737 89
* 3989 364
s 4739
= 169 4740
imp 4741 89
all 4742
imp 4743 89
* 1 4740
+ 4745 17
= 512 4746
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
imp 4744 4751
imp 4752 89
* 4006 364
s 4754
= 7 4755
imp 4756 89
all 4757
imp 4758 89
* 1 4755
+ 4760 5
= 512 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 4759 4766
imp 4767 89
imp 4768 89
imp 4753 4769
imp 4770 89
imp 4771 89
imp 4738 4772
imp 4773 89
+ 4511 1
= 4775 2620
imp 4776 89
all 4777
imp 4778 89
+ 2625 861
= 112 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 4779 4785
imp 4786 89
imp 4787 2667
imp 4788 89
imp 4789 89
imp 2618 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4774 4801
imp 4723 4802
imp 3519 4803
all 4804
= 562 4374
imp 4806 89
all 4807
imp 4808 89
imp 4809 2608
all 4810
all 4811
all 4812
all 4813
imp 567 2682
imp 4814 4815
all 4816
all 4817
= 562 4451
imp 4819 89
all 4820
imp 4821 89
imp 4822 3199
all 4823
all 4824
all 4825
all 4826
imp 3266 2681
imp 4624 4828
imp 4827 4829
all 4830
all 4831
all 4832
* 880 1098
s 4834
= 665 4835
imp 4836 89
all 4837
imp 4838 89
* 1 4835
+ 4840 112
= 1733 4841
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
imp 4839 4846
imp 4847 89
* 897 1098
s 4849
= 169 4850
imp 4851 89
all 4852
imp 4853 89
* 1 4850
+ 4855 17
= 1733 4856
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
imp 4854 4861
imp 4862 89
* 914 1098
s 4864
= 7 4865
imp 4866 89
all 4867
imp 4868 89
* 1 4865
+ 4870 5
= 1733 4871
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
imp 4869 4876
imp 4877 89
imp 4878 89
imp 4863 4879
imp 4880 89
imp 4881 89
imp 4848 4882
imp 4883 89
= 169 2487
imp 4885 89
all 4886
imp 4887 89
+ 2493 17
= 2492 4889
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
imp 4888 4894
imp 4895 89
= 1680 2503
imp 4897 89
all 4898
imp 4899 89
+ 2508 51
= 2492 4901
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
imp 4900 4906
imp 4907 89
= 665 2518
imp 4909 89
all 4910
imp 4911 89
+ 2523 112
= 2492 4913
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
imp 4912 4918
imp 4919 89
imp 4920 89
imp 4908 4921
imp 4922 89
imp 4923 89
imp 4896 4924
imp 4925 89
imp 4926 89
imp 1667 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 1660 4932
imp 1663 4933
all 4934
* 1397 3083
s 4936
= 1726 4937
imp 4938 89
all 4939
imp 4940 89
v n17
* 1 4937
+ 4943 519
= 4942 4944
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
imp 4941 4949
imp 4950 89
* 1414 3083
s 4952
= 665 4953
imp 4954 89
all 4955
imp 4956 89
* 1 4953
+ 4958 112
= 4942 4959
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 4957 4964
imp 4965 89
* 1431 3083
s 4967
= 169 4968
imp 4969 89
all 4970
imp 4971 89
* 1 4968
+ 4973 17
= 4942 4974
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
imp 4972 4979
imp 4980 89
imp 4981 89
imp 4966 4982
imp 4983 89
imp 4984 89
imp 4951 4985
imp 4986 89
imp 4987 89
imp 1724 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
= 562 4937
imp 4994 89
all 4995
imp 4996 89
+ 4943 127
= 4942 4998
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 4997 5003
imp 5004 89
= 169 4953
imp 5006 89
all 5007
imp 5008 89
+ 4958 17
= 4942 5010
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
imp 5009 5015
imp 5016 89
= 1019 4968
imp 5018 89
all 5019
imp 5020 89
+ 4973 364
= 4942 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5021 5027
imp 5028 89
imp 5029 89
imp 5017 5030
imp 5031 89
imp 5032 89
imp 5005 5033
imp 5034 89
imp 5035 89
imp 1724 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 4993 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 1663 5047
imp 1720 5048
all 5049
all 5050
imp 5051 89
imp 4935 5052
imp 5053 89
imp 5054 89
imp 1662 5055
imp 5056 89
imp 4884 5057
imp 2383 5058
all 5059
all 5060
all 5061
all 5062
imp 935 2681
imp 878 5064
imp 5063 5065
all 5066
all 5067
all 5068
all 5069
= 2050 2391
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
imp 2389 5075
imp 5076 89
= 2050 2406
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
imp 2404 5082
imp 5083 89
= 2050 2421
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
imp 2419 5089
imp 5090 89
imp 5091 89
imp 5084 5092
imp 5093 89
imp 5094 89
imp 5077 5095
imp 5096 89
= 3083 2439
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
imp 2438 5102
imp 5103 89
= 3083 2451
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 2450 5109
imp 5110 89
= 3083 2463
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
imp 2462 5116
imp 5117 89
imp 5118 89
imp 5111 5119
imp 5120 89
imp 5121 89
imp 5104 5122
imp 5123 89
imp 5124 89
imp 1667 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 1660 5130
imp 1663 5131
all 5132
v n18
= 5134 2494
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 2491 5139
imp 5140 89
= 5134 2509
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
imp 2507 5146
imp 5147 89
= 5134 2524
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
imp 2522 5153
imp 5154 89
imp 5155 89
imp 5148 5156
imp 5157 89
imp 5158 89
imp 5141 5159
imp 5160 89
imp 5161 89
imp 1724 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
= 5134 2548
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
imp 2547 5172
imp 5173 89
= 5134 2560
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
imp 2559 5179
imp 5180 89
= 5134 2572
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
imp 2571 5186
imp 5187 89
imp 5188 89
imp 5181 5189
imp 5190 89
imp 5191 89
imp 5174 5192
imp 5193 89
imp 5194 89
imp 1724 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 5167 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 1663 5206
imp 1720 5207
all 5208
all 5209
imp 5210 89
imp 5133 5211
imp 5212 89
imp 5213 89
imp 1662 5214
imp 5215 89
imp 5097 5216
imp 2383 5217
all 5218
all 5219
all 5220
all 5221
= 798 943
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
imp 941 5227
imp 5228 89
= 798 958
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 956 5234
imp 5235 89
= 798 973
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
imp 971 5241
imp 5242 89
imp 5243 89
imp 5236 5244
imp 5245 89
imp 5246 89
imp 5229 5247
imp 5248 89
imp 5249 2681
imp 878 5250
imp 5222 5251
all 5252
all 5253
all 5254
all 5255
all 5256
spec 2690 112 3570
spec 5257 17 5258
spec 5070 6 5259
spec 4833 1 5260
spec 4818 364 5261
spec 4805 51 5262
spec 4719 127 5263
mp 4629 5264 3570
= 25 168
imp 5266 89
all 5267
imp 5268 89
imp 121 186
imp 756 5270
= 665 5
imp 5272 89
all 5273
imp 5274 89
imp 108 5275
imp 787 5276
all 5277
spec 125 193 3570
spec 5278 5 5279
spec 5271 6 5280
mp 379 5281 3570
spec 102 5 3570
mp 5269 5282 5283
mp 4620 5265 5284
mp 4362 5285 3570
intro 5286
mp 4362 3570 3570
intro 5288
intro 5289
mp 4364 3570 5290
intro 5291
dne 5292
mp 4362 5287 5293
intro 5294
mp 379 3570 3570
intro 5296
intro 5297
mp 4364 3570 5298
intro 5299
dne 5300
mp 379 5295 5301
intro 5302
mp 4365 5303 3570
mp 4616 3570 5304
intro 5305
gen 5306
mp 4367 4573 5307
intro 5308
dne 5309
intro 5310
mp 2722 3570 3570
intro 5312
intro 5313
mp 2724 3570 5314
intro 5315
dne 5316
mp 2722 5311 5317
intro 5318
mp 2724 3570 4194
intro 5320
dne 5321
mp 2618 5319 5322
intro 5323
mp 2725 5324 3570
mp 4311 3570 5325
intro 5326
gen 5327
mp 2727 3570 5328
intro 5329
dne 5330
mp 4269 3570 5331
intro 5332
gen 5333
mp 2730 3570 5334
intro 5335
dne 5336
mp 4239 3570 5337
intro 5338
gen 5339
mp 2733 3570 5340
intro 5341
dne 5342
intro 5343
gen 5344
gen 5345
mp 2778 3570 5346
s 3510
+ 5348 1
= 5349 2620
imp 5350 89
all 5351
imp 5352 89
+ 2625 3510
= 112 5354
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
imp 5353 5359
imp 5360 89
= 1726 2635
imp 5362 89
all 5363
imp 5364 89
+ 2640 519
= 112 5366
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
imp 5365 5371
imp 5372 89
imp 5373 2664
imp 5374 89
imp 5375 89
imp 5361 5376
imp 5377 89
imp 5378 89
imp 2618 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 2888 4252
imp 5391 89
imp 5392 89
imp 4281 5393
imp 5394 89
imp 5395 89
imp 2618 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
imp 5390 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
= 4376 2620
imp 5414 89
all 5415
imp 5416 89
+ 2625 4374
= 112 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5417 5423
imp 5424 89
= 3721 2635
imp 5426 89
all 5427
imp 5428 89
+ 2640 690
= 112 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 5429 5435
imp 5436 89
imp 5437 2664
imp 5438 89
imp 5439 89
imp 5425 5440
imp 5441 89
imp 5442 89
imp 2618 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 2888 4294
imp 5455 89
imp 5456 89
imp 4586 5457
imp 5458 89
imp 5459 89
imp 2618 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 5454 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
= 4453 2620
imp 5478 89
all 5479
imp 5480 89
+ 2625 4451
= 112 5482
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 5481 5487
imp 5488 89
= 4574 2635
imp 5490 89
all 5491
imp 5492 89
+ 2640 739
= 112 5494
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
imp 5493 5499
imp 5500 89
imp 5501 2664
imp 5502 89
imp 5503 89
imp 5489 5504
imp 5505 89
imp 5506 89
imp 2618 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 2888 4599
imp 5519 89
imp 5520 89
imp 4702 5521
imp 5522 89
imp 5523 89
imp 2618 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 5518 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
= 5349 3579
imp 5542 89
all 5543
imp 5544 89
+ 3584 3510
= 364 5546
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
imp 5545 5551
imp 5552 89
= 1726 3594
imp 5554 89
all 5555
imp 5556 89
+ 3599 519
= 364 5558
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
imp 5557 5563
imp 5564 89
= 169 3609
imp 5566 89
all 5567
imp 5568 89
+ 3614 17
= 364 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
imp 5569 5575
imp 5576 89
imp 5577 89
imp 5565 5578
imp 5579 89
imp 5580 89
imp 5553 5581
imp 5582 89
imp 5583 89
imp 423 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
= 3721 3579
imp 5590 89
all 5591
imp 5592 89
+ 3584 690
= 364 5594
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
imp 5593 5599
imp 5600 89
= 169 3594
imp 5602 89
all 5603
imp 5604 89
+ 3599 17
= 364 5606
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
imp 5605 5611
imp 5612 89
imp 5613 3623
imp 5614 89
imp 5615 89
imp 5601 5616
imp 5617 89
imp 5618 89
imp 423 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 5589 5625
imp 5626 89
imp 5627 89
all 5628
= 563 563
= 1264 1264
= 4376 3834
imp 5632 89
all 5633
imp 5634 89
+ 3839 4374
= 512 5636
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 5635 5641
imp 5642 89
= 665 3849
imp 5644 89
all 5645
imp 5646 89
+ 3854 112
= 512 5648
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
imp 5647 5653
imp 5654 89
= 169 3864
imp 5656 89
all 5657
imp 5658 89
+ 3869 17
= 512 5660
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
imp 5659 5665
imp 5666 89
imp 5667 89
imp 5655 5668
imp 5669 89
imp 5670 89
imp 5643 5671
imp 5672 89
imp 5673 89
imp 3832 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
= 4574 3834
imp 5680 89
all 5681
imp 5682 89
+ 3839 739
= 512 5684
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
imp 5683 5689
imp 5690 89
= 169 3849
imp 5692 89
all 5693
imp 5694 89
+ 3854 17
= 512 5696
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
imp 5695 5701
imp 5702 89
= 1726 3864
imp 5704 89
all 5705
imp 5706 89
+ 3869 519
= 512 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 5707 5713
imp 5714 89
imp 5715 89
imp 5703 5716
imp 5717 89
imp 5718 89
imp 5691 5719
imp 5720 89
imp 5721 89
imp 3832 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
imp 5679 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 4369 5733
imp 5631 5734
= 4453 3641
imp 5736 89
all 5737
imp 5738 89
+ 3646 4451
= 519 5740
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
imp 5739 5745
imp 5746 89
imp 5747 3688
imp 5748 89
imp 5749 89
imp 1395 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5755 3746
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 4446 5760
imp 4450 5761
all 5762
imp 4443 3634
imp 4446 5764
all 5765
all 5763
imp 5767 89
imp 5766 5768
s 561
= 112 5770
imp 4443 5771
imp 5769 89
imp 5773 89
imp 5772 5774
= 2823 3772
imp 5776 89
all 5777
imp 5778 89
+ 3777 1725
= 127 5780
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
imp 5779 5785
imp 5786 89
= 2780 3789
imp 5788 89
all 5789
imp 5790 89
+ 3794 1264
= 127 5792
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
imp 5791 5797
imp 5798 89
imp 5799 3820
imp 5800 89
imp 5801 89
imp 5787 5802
imp 5803 89
= 1 2692
imp 4505 5805
imp 4505 3889
imp 4507 5807
all 5808
= 4513 1460
imp 5810 89
all 5811
imp 5812 89
+ 1465 4511
= 690 5814
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
imp 5813 5819
imp 5820 89
imp 5821 1507
imp 5822 89
imp 5823 89
imp 1667 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 3950
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 4507 5834
imp 4510 5835
all 5836
all 5837
imp 5838 89
imp 5809 5839
imp 5840 89
imp 5841 89
imp 5806 5842
imp 5843 89
imp 5804 5844
imp 3768 5845
= 5349 3974
imp 5847 89
all 5848
imp 5849 89
+ 3979 3510
= 364 5851
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
imp 5850 5856
imp 5857 89
imp 5858 4025
imp 5859 89
= 1725 0
imp 5861 1661
= 3510 193
imp 5863 4077
all 5864
= 4374 6
s 1098
s 5867
+ 5868 1
= 5869 1591
imp 5870 89
all 5871
imp 5872 89
+ 1596 5867
= 739 5874
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
imp 5873 5879
imp 5880 89
imp 5881 1638
imp 5882 89
imp 5883 89
imp 4083 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 5889 4140
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 1663 5894
imp 5866 5895
all 5896
all 5897
imp 5898 89
imp 5865 5899
imp 5900 89
imp 5901 89
imp 5862 5902
imp 5903 89
imp 5860 5904
imp 3971 5905
all 5906
spec 4166 563 4167
spec 5907 561 5908
spec 5846 112 5909
mp 3764 5910 4171
mp 2809 5911 3570
mp 5773 3570 3570
intro 5913
intro 5914
mp 5775 5912 5915
intro 5916
dne 5917
mp 5767 3570 3570
intro 5919
intro 5920
mp 5769 5918 5921
intro 5922
dne 5923
spec 5763 364 5924
spec 5735 127 5925
refl 563
law 5927
mp 5630 5926 5928
mp 4368 5929 4571
= 4513 2620
imp 5931 89
all 5932
imp 5933 89
+ 2625 4511
= 112 5935
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
imp 5934 5940
imp 5941 89
= 4690 2635
imp 5943 89
all 5944
imp 5945 89
+ 2640 798
= 112 5947
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
imp 5946 5952
imp 5953 89
imp 5954 2664
imp 5955 89
imp 5956 89
imp 5942 5957
imp 5958 89
imp 5959 89
imp 2618 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
= 4574 2650
imp 5972 89
all 5973
imp 5974 89
+ 2655 739
= 112 5976
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
imp 5975 5981
imp 5982 89
imp 5983 89
imp 2888 5984
imp 5985 89
imp 5986 89
imp 4787 5987
imp 5988 89
imp 5989 89
imp 2618 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
imp 5971 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
spec 6005 1 3570
imp 5954 2901
imp 6009 89
imp 6010 89
imp 5942 6011
imp 6012 89
imp 6013 89
imp 2618 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
= 169 561
imp 6026 89
all 6027
imp 6028 89
* 3770 364
s 6030
= 4376 6031
imp 6032 89
all 6033
imp 6034 89
* 1 6031
+ 6036 4374
= 512 6037
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
imp 6035 6042
imp 6043 89
* 3787 364
s 6045
= 3721 6046
imp 6047 89
all 6048
imp 6049 89
* 1 6046
+ 6051 690
= 512 6052
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
imp 6050 6057
imp 6058 89
* 3804 364
s 6060
= 7 6061
imp 6062 89
all 6063
imp 6064 89
* 1 6061
+ 6066 5
= 512 6067
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
imp 6065 6072
imp 6073 89
imp 6074 89
imp 6059 6075
imp 6076 89
imp 6077 89
imp 6044 6078
imp 6079 89
= 5869 2620
imp 6081 89
all 6082
imp 6083 89
+ 2625 5867
= 112 6085
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
imp 6084 6090
imp 6091 89
= 4775 2635
imp 6093 89
all 6094
imp 6095 89
+ 2640 861
= 112 6097
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
imp 6096 6102
imp 6103 89
imp 6104 2664
imp 6105 89
imp 6106 89
imp 6092 6107
imp 6108 89
imp 6109 89
imp 2618 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6080 6121
imp 6029 6122
imp 3519 6123
= 665 563
imp 6125 89
all 6126
imp 6127 89
* 3972 512
s 6129
= 4453 6130
imp 6131 89
all 6132
imp 6133 89
* 1 6130
+ 6135 4451
= 519 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 6134 6141
imp 6142 89
* 3989 512
s 6144
= 169 6145
imp 6146 89
all 6147
imp 6148 89
* 1 6145
+ 6150 17
= 519 6151
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
imp 6149 6156
imp 6157 89
* 4006 512
s 6159
= 7 6160
imp 6161 89
all 6162
imp 6163 89
* 1 6160
+ 6165 5
= 519 6166
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
imp 6164 6171
imp 6172 89
imp 6173 89
imp 6158 6174
imp 6175 89
imp 6176 89
imp 6143 6177
imp 6178 89
s 1733
s 6180
+ 6181 1
= 6182 2620
imp 6183 89
all 6184
imp 6185 89
+ 2625 6180
= 112 6187
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
imp 6186 6192
imp 6193 89
imp 6194 2667
imp 6195 89
imp 6196 89
imp 2618 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6179 6208
imp 6128 6209
imp 4814 6210
all 6211
= 562 4511
imp 6213 89
all 6214
imp 6215 89
imp 6216 5058
all 6217
all 6218
all 6219
all 6220
imp 4633 5064
imp 6221 6222
all 6223
all 6224
all 6225
* 880 1733
s 6227
= 665 6228
imp 6229 89
all 6230
imp 6231 89
* 1 6228
+ 6233 112
= 2050 6234
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
imp 6232 6239
imp 6240 89
* 897 1733
s 6242
= 169 6243
imp 6244 89
all 6245
imp 6246 89
* 1 6243
+ 6248 17
= 2050 6249
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
imp 6247 6254
imp 6255 89
* 914 1733
s 6257
= 7 6258
imp 6259 89
all 6260
imp 6261 89
* 1 6258
+ 6263 5
= 2050 6264
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
imp 6262 6269
imp 6270 89
imp 6271 89
imp 6256 6272
imp 6273 89
imp 6274 89
imp 6241 6275
imp 6276 89
= 169 3078
imp 6278 89
all 6279
imp 6280 89
+ 3084 17
= 3083 6282
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
imp 6281 6287
imp 6288 89
= 1680 3094
imp 6290 89
all 6291
imp 6292 89
+ 3099 51
= 3083 6294
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
imp 6293 6299
imp 6300 89
= 665 3109
imp 6302 89
all 6303
imp 6304 89
+ 3114 112
= 3083 6306
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
imp 6305 6311
imp 6312 89
imp 6313 89
imp 6301 6314
imp 6315 89
imp 6316 89
imp 6289 6317
imp 6318 89
imp 6319 89
imp 1667 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 1660 6325
imp 1663 6326
all 6327
* 1397 4942
s 6329
= 1726 6330
imp 6331 89
all 6332
imp 6333 89
* 1 6330
+ 6335 519
= 5134 6336
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
imp 6334 6341
imp 6342 89
* 1414 4942
s 6344
= 665 6345
imp 6346 89
all 6347
imp 6348 89
* 1 6345
+ 6350 112
= 5134 6351
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
imp 6349 6356
imp 6357 89
* 1431 4942
s 6359
= 169 6360
imp 6361 89
all 6362
imp 6363 89
* 1 6360
+ 6365 17
= 5134 6366
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
imp 6364 6371
imp 6372 89
imp 6373 89
imp 6358 6374
imp 6375 89
imp 6376 89
imp 6343 6377
imp 6378 89
imp 6379 89
imp 1724 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
= 562 6330
imp 6386 89
all 6387
imp 6388 89
+ 6335 127
= 5134 6390
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
imp 6389 6395
imp 6396 89
= 169 6345
imp 6398 89
all 6399
imp 6400 89
+ 6350 17
= 5134 6402
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
imp 6401 6407
imp 6408 89
= 1019 6360
imp 6410 89
all 6411
imp 6412 89
+ 6365 364
= 5134 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6413 6419
imp 6420 89
imp 6421 89
imp 6409 6422
imp 6423 89
imp 6424 89
imp 6397 6425
imp 6426 89
imp 6427 89
imp 1724 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 6385 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 1663 6439
imp 1720 6440
all 6441
all 6442
imp 6443 89
imp 6328 6444
imp 6445 89
imp 6446 89
imp 1662 6447
imp 6448 89
imp 6277 6449
imp 2383 6450
all 6451
all 6452
all 6453
all 6454
imp 1179 2681
imp 878 6456
imp 6455 6457
all 6458
all 6459
all 6460
all 6461
= 2492 2391
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
imp 2389 6467
imp 6468 89
= 2492 2406
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 2404 6474
imp 6475 89
= 2492 2421
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
imp 2419 6481
imp 6482 89
imp 6483 89
imp 6476 6484
imp 6485 89
imp 6486 89
imp 6469 6487
imp 6488 89
= 4942 2439
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
imp 2438 6494
imp 6495 89
= 4942 2451
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
imp 2450 6501
imp 6502 89
= 4942 2463
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
imp 2462 6508
imp 6509 89
imp 6510 89
imp 6503 6511
imp 6512 89
imp 6513 89
imp 6496 6514
imp 6515 89
imp 6516 89
imp 1667 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 1660 6522
imp 1663 6523
all 6524
v n19
= 6526 2494
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
imp 2491 6531
imp 6532 89
= 6526 2509
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 2507 6538
imp 6539 89
= 6526 2524
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
imp 2522 6545
imp 6546 89
imp 6547 89
imp 6540 6548
imp 6549 89
imp 6550 89
imp 6533 6551
imp 6552 89
imp 6553 89
imp 1724 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
= 6526 2548
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
imp 2547 6564
imp 6565 89
= 6526 2560
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
imp 2559 6571
imp 6572 89
= 6526 2572
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
imp 2571 6578
imp 6579 89
imp 6580 89
imp 6573 6581
imp 6582 89
imp 6583 89
imp 6566 6584
imp 6585 89
imp 6586 89
imp 1724 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
imp 6559 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 1663 6598
imp 1720 6599
all 6600
all 6601
imp 6602 89
imp 6525 6603
imp 6604 89
imp 6605 89
imp 1662 6606
imp 6607 89
imp 6489 6608
imp 2383 6609
all 6610
all 6611
all 6612
all 6613
= 861 943
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
imp 941 6619
imp 6620 89
= 861 958
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
imp 956 6626
imp 6627 89
= 861 973
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 971 6633
imp 6634 89
imp 6635 89
imp 6628 6636
imp 6637 89
imp 6638 89
imp 6621 6639
imp 6640 89
imp 6641 2681
imp 878 6642
imp 6614 6643
all 6644
all 6645
all 6646
all 6647
all 6648
spec 2690 127 3570
spec 6649 112 6650
spec 6462 168 6651
spec 6226 1 6652
spec 4832 1725 6653
spec 6212 512 6654
spec 6124 5 6655
mp 4638 6656 3570
= 113 222
imp 6658 89
all 6659
imp 6660 89
= 169 127
imp 6662 89
all 6663
imp 6664 89
imp 635 186
imp 6665 6666
spec 5278 17 5279
spec 6667 168 6668
mp 423 6669 3570
spec 102 17 3570
mp 6661 6670 6671
mp 226 6657 6672
mp 5583 6673 3570
intro 6674
mp 5583 3570 3570
intro 6676
intro 6677
mp 5585 3570 6678
intro 6679
dne 6680
mp 5583 6675 6681
intro 6682
mp 423 3570 3570
intro 6684
intro 6685
mp 5585 3570 6686
intro 6687
dne 6688
mp 423 6683 6689
intro 6690
mp 5586 6691 3570
mp 6025 3570 6692
intro 6693
gen 6694
mp 5588 3570 6695
intro 6696
dne 6697
mp 5518 3570 6698
imp 2648 5984
imp 6700 89
imp 6701 89
imp 4787 6702
imp 6703 89
imp 6704 89
imp 2618 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
= 4574 6031
imp 6717 89
all 6718
imp 6719 89
+ 6036 739
= 512 6721
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
imp 6720 6726
imp 6727 89
= 665 6046
imp 6729 89
all 6730
imp 6731 89
+ 6051 112
= 512 6733
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
imp 6732 6738
imp 6739 89
imp 6740 6075
imp 6741 89
imp 6742 89
imp 6728 6743
imp 6744 89
+ 5867 1
= 6746 2620
imp 6747 89
all 6748
imp 6749 89
+ 2625 1098
= 112 6751
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
imp 6750 6756
imp 6757 89
imp 6758 2850
imp 6759 89
imp 6760 89
imp 2618 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6745 6772
imp 6029 6773
imp 3519 6774
= 4690 6130
imp 6776 89
all 6777
imp 6778 89
+ 6135 798
= 519 6780
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
imp 6779 6785
imp 6786 89
imp 6787 6177
imp 6788 89
+ 6180 1
= 6790 2620
imp 6791 89
all 6792
imp 6793 89
+ 2625 1733
= 112 6795
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
imp 6794 6800
imp 6801 89
imp 6802 2667
imp 6803 89
imp 6804 89
imp 2618 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
imp 6789 6816
imp 6128 6817
imp 4814 6818
all 6819
spec 4832 519 6653
spec 6820 5 6821
spec 6775 364 6822
mp 4638 6823 3570
mp 226 6824 6672
mp 5618 6825 3570
intro 6826
mp 5618 3570 3570
intro 6828
intro 6829
mp 5620 3570 6830
intro 6831
dne 6832
mp 5618 6827 6833
intro 6834
mp 5620 3570 6686
intro 6836
dne 6837
mp 423 6835 6838
intro 6839
mp 5621 6840 3570
mp 6716 3570 6841
intro 6842
gen 6843
mp 5623 3570 6844
intro 6845
dne 6846
mp 5535 6699 6847
intro 6848
mp 5538 6008 6849
intro 6850
intro 6851
mp 5624 3570 3570
intro 6853
intro 6854
mp 5626 3570 6855
intro 6856
dne 6857
mp 5624 6852 6858
intro 6859
mp 5589 3570 3570
intro 6861
intro 6862
mp 5626 3570 6863
intro 6864
dne 6865
mp 5589 6860 6866
intro 6867
mp 5627 6868 3570
mp 6007 3570 6869
intro 6870
gen 6871
mp 5629 5930 6872
intro 6873
dne 6874
intro 6875
mp 2809 3570 3570
intro 6877
intro 6878
mp 2811 3570 6879
intro 6880
dne 6881
mp 2809 6876 6882
intro 6883
mp 2811 3570 4194
intro 6885
dne 6886
mp 2618 6884 6887
intro 6888
mp 2812 6889 3570
mp 5541 3570 6890
intro 6891
gen 6892
mp 2814 3570 6893
intro 6894
dne 6895
mp 5477 3570 6896
intro 6897
gen 6898
mp 2817 3570 6899
intro 6900
dne 6901
mp 5413 3570 6902
intro 6903
gen 6904
mp 2820 3570 6905
intro 6906
dne 6907
intro 6908
gen 6909
gen 6910
gen 6911
mp 2928 3570 6912
imp 2974 89
+ 512 1
= 6915 127
imp 6916 89
all 6917
= 1019 5
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
= 8 364
imp 6924 89
all 6925
imp 6926 89
imp 6923 6927
spec 776 112 3570
spec 6928 364 6929
mp 6914 6930 3570
= 112 0
imp 6932 3571
= 127 193
= 562 1559
imp 6935 89
all 6936
imp 6937 89
+ 1564 127
= 861 6939
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
imp 6938 6944
imp 6945 89
imp 6946 89
imp 1692 6947
imp 6948 89
imp 6949 89
imp 1679 6950
imp 6951 89
imp 6952 89
imp 4083 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
imp 6932 6958
imp 6934 6959
all 6960
= 364 6
= 7 739
imp 6963 89
all 6964
imp 6965 89
= 3721 1728
imp 6967 89
all 6968
imp 6969 89
+ 1734 690
= 1733 6971
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
imp 6970 6976
imp 6977 89
imp 6978 1776
imp 6979 89
imp 6980 89
imp 6966 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
= 1265 1759
imp 6987 89
all 6988
imp 6989 89
+ 1764 512
= 1733 6991
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 6990 6996
imp 6997 89
imp 6998 89
imp 1808 6999
imp 7000 89
imp 7001 89
imp 1796 7002
imp 7003 89
imp 7004 89
imp 6966 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
imp 6986 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 6934 7016
imp 6962 7017
all 7018
all 7019
imp 7020 89
imp 6961 7021
imp 7022 89
imp 7023 89
imp 6933 7024
imp 7025 89
= 127 0
imp 7027 3572
= 364 193
imp 2013 2311
imp 7030 89
imp 7031 89
imp 1998 7032
imp 7033 89
imp 7034 89
imp 423 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
imp 7027 7040
imp 7029 7041
all 7042
= 512 6
= 4574 2045
imp 7045 89
all 7046
imp 7047 89
+ 2051 739
= 2050 7049
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
imp 7048 7054
imp 7055 89
imp 7056 2093
imp 7057 89
imp 7058 89
imp 1395 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
= 1726 2076
imp 7065 89
all 7066
imp 7067 89
+ 2081 519
= 2050 7069
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
imp 7068 7074
imp 7075 89
imp 7076 89
imp 2125 7077
imp 7078 89
imp 7079 89
imp 2113 7080
imp 7081 89
imp 7082 89
imp 1395 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
imp 7064 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7029 7094
imp 7044 7095
all 7096
all 7097
imp 7098 89
imp 7043 7099
imp 7100 89
imp 7101 89
imp 7028 7102
imp 7103 89
= 562 1759
imp 7105 89
all 7106
imp 7107 89
+ 1764 127
= 1733 7109
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 7108 7114
imp 7115 89
imp 7116 89
imp 2458 7117
imp 7118 89
imp 7119 89
imp 2446 7120
imp 7121 89
imp 7122 89
imp 423 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 6932 7128
imp 6934 7129
all 7130
= 3721 2487
imp 7132 89
all 7133
imp 7134 89
+ 2493 690
= 2492 7136
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
imp 7135 7141
imp 7142 89
imp 7143 2535
imp 7144 89
imp 7145 89
imp 1395 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
= 1265 2518
imp 7152 89
all 7153
imp 7154 89
+ 2523 512
= 2492 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7155 7161
imp 7162 89
imp 7163 89
imp 2567 7164
imp 7165 89
imp 7166 89
imp 2555 7167
imp 7168 89
imp 7169 89
imp 1395 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
imp 7151 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 6934 7181
imp 6962 7182
all 7183
all 7184
imp 7185 89
imp 7131 7186
imp 7187 89
imp 7188 89
imp 6933 7189
imp 7190 89
= 8 512
imp 7192 89
all 7193
imp 7194 89
* 168 1098
s 7196
= 7 7197
imp 7198 89
all 7199
imp 7200 89
* 1 7197
+ 7202 5
= 1733 7203
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 7201 7208
imp 7209 89
* 849 739
+ 7211 17
s 7212
* 7213 798
s 7214
= 7 7215
imp 7216 89
all 7217
imp 7218 89
* 1 7215
+ 7220 5
= 861 7221
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
imp 7219 7226
imp 7227 89
imp 7210 7228
imp 1015 7229
all 7230
all 7231
= 169 7211
imp 7233 89
all 7234
imp 7235 89
* 168 1733
s 7237
= 7 7238
imp 7239 89
all 7240
imp 7241 89
* 1 7238
+ 7243 5
= 2050 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
imp 7242 7249
imp 7250 89
* 849 798
+ 7252 17
s 7253
* 7254 861
s 7255
= 7 7256
imp 7257 89
all 7258
imp 7259 89
* 1 7256
+ 7261 5
= 1098 7262
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
imp 7260 7267
imp 7268 89
imp 7251 7269
imp 7236 7270
all 7271
all 7272
= 25 519
imp 7274 89
all 7275
imp 7276 89
= 1 222
imp 7027 7278
imp 3832 3068
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7027 7284
imp 7029 7285
all 7286
= 4574 3078
imp 7288 89
all 7289
imp 7290 89
+ 3084 739
= 3083 7292
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
imp 7291 7297
imp 7298 89
imp 7299 3126
imp 7300 89
imp 7301 89
imp 1667 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 1667 3177
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
imp 7307 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 7029 7318
imp 7044 7319
all 7320
all 7321
imp 7322 89
imp 7287 7323
imp 7324 89
imp 7325 89
imp 7279 7326
imp 7327 89
+ 798 127
= 7 7329
imp 7330 89
all 7331
imp 7332 89
imp 7333 2035
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
imp 7027 7338
imp 7029 7339
all 7340
+ 1098 512
= 7 7342
imp 7343 89
all 7344
imp 7345 89
imp 7346 7059
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 7346 2144
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 7351 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
imp 7029 7362
imp 7044 7363
all 7364
all 7365
imp 7366 89
imp 7341 7367
imp 7368 89
imp 7369 89
imp 7279 7370
imp 7371 89
imp 7328 7372
imp 7277 7373
imp 7273 7374
= 169 7252
imp 7376 89
all 7377
imp 7378 89
* 168 2050
s 7380
= 7 7381
imp 7382 89
all 7383
imp 7384 89
* 1 7381
+ 7386 5
= 2492 7387
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
imp 7385 7392
imp 7393 89
* 849 861
+ 7395 17
s 7396
* 7397 1098
s 7398
= 7 7399
imp 7400 89
all 7401
imp 7402 89
* 1 7399
+ 7404 5
= 1733 7405
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
imp 7403 7410
imp 7411 89
imp 7394 7412
imp 7379 7413
all 7414
all 7415
= 113 690
imp 7417 89
all 7418
imp 7419 89
imp 3577 1661
imp 1395 4927
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 1660 7426
imp 3639 7427
all 7428
= 519 6
= 4690 4937
imp 7431 89
all 7432
imp 7433 89
+ 4943 798
= 4942 7435
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
imp 7434 7440
imp 7441 89
imp 7442 4985
imp 7443 89
imp 7444 89
imp 4083 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 4083 5036
imp 7451 89
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
imp 7450 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
imp 1663 7461
imp 7430 7462
all 7463
all 7464
imp 7465 89
imp 7429 7466
imp 7467 89
imp 7468 89
imp 7421 7469
imp 7470 89
+ 861 364
= 7 7472
imp 7473 89
all 7474
imp 7475 89
imp 7476 2477
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 1660 7481
imp 3639 7482
all 7483
+ 1733 519
= 7 7485
imp 7486 89
all 7487
imp 7488 89
= 4690 2487
imp 7490 89
all 7491
imp 7492 89
+ 2493 798
= 2492 7494
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
imp 7493 7499
imp 7500 89
imp 7501 2535
imp 7502 89
imp 7503 89
imp 7489 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 7489 2586
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
imp 7509 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 1663 7520
imp 7430 7521
all 7522
all 7523
imp 7524 89
imp 7484 7525
imp 7526 89
imp 7527 89
imp 7421 7528
imp 7529 89
imp 7471 7530
imp 7420 7531
imp 7416 7532
all 7533
= 169 7395
imp 7535 89
all 7536
imp 7537 89
* 168 2492
s 7539
= 7 7540
imp 7541 89
all 7542
imp 7543 89
* 1 7540
+ 7545 5
= 3083 7546
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
imp 7544 7551
imp 7552 89
* 849 1098
+ 7554 17
s 7555
* 7556 1733
s 7557
= 7 7558
imp 7559 89
all 7560
imp 7561 89
* 1 7558
+ 7563 5
= 2050 7564
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
imp 7562 7569
imp 7570 89
imp 7553 7571
imp 7538 7572
all 7573
all 7574
= 128 739
imp 7576 89
all 7577
imp 7578 89
imp 7346 3068
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
imp 1660 7584
imp 1663 7585
all 7586
+ 2050 690
= 7 7588
imp 7589 89
all 7590
imp 7591 89
imp 7592 3129
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7592 3177
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
imp 7597 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 1663 7608
imp 1720 7609
all 7610
all 7611
imp 7612 89
imp 7587 7613
imp 7614 89
imp 7615 89
imp 1662 7616
imp 7617 89
imp 6449 7618
imp 7579 7619
imp 7575 7620
all 7621
all 7622
= 169 7554
imp 7624 89
all 7625
imp 7626 89
* 168 3083
s 7628
= 7 7629
imp 7630 89
all 7631
imp 7632 89
* 1 7629
+ 7634 5
= 4942 7635
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
imp 7633 7640
imp 7641 89
* 849 1733
+ 7643 17
s 7644
* 7645 2050
s 7646
= 7 7647
imp 7648 89
all 7649
imp 7650 89
* 1 7647
+ 7652 5
= 2492 7653
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
imp 7651 7658
imp 7659 89
imp 7642 7660
imp 7627 7661
all 7662
all 7663
= 128 798
imp 7665 89
all 7666
imp 7667 89
= 169 4937
imp 7669 89
all 7670
imp 7671 89
+ 4943 17
= 4942 7673
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
imp 7672 7678
imp 7679 89
= 1680 4953
imp 7681 89
all 7682
imp 7683 89
+ 4958 51
= 4942 7685
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
imp 7684 7690
imp 7691 89
= 665 4968
imp 7693 89
all 7694
imp 7695 89
+ 4973 112
= 4942 7697
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 7696 7702
imp 7703 89
imp 7704 89
imp 7692 7705
imp 7706 89
imp 7707 89
imp 7680 7708
imp 7709 89
imp 7710 89
imp 1667 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 1660 7716
imp 1663 7717
all 7718
* 1397 5134
s 7720
= 1726 7721
imp 7722 89
all 7723
imp 7724 89
* 1 7721
+ 7726 519
= 6526 7727
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
imp 7725 7732
imp 7733 89
* 1414 5134
s 7735
= 665 7736
imp 7737 89
all 7738
imp 7739 89
* 1 7736
+ 7741 112
= 6526 7742
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
imp 7740 7747
imp 7748 89
* 1431 5134
s 7750
= 169 7751
imp 7752 89
all 7753
imp 7754 89
* 1 7751
+ 7756 17
= 6526 7757
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
imp 7755 7762
imp 7763 89
imp 7764 89
imp 7749 7765
imp 7766 89
imp 7767 89
imp 7734 7768
imp 7769 89
imp 7770 89
imp 1724 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
= 562 7721
imp 7777 89
all 7778
imp 7779 89
+ 7726 127
= 6526 7781
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 7780 7786
imp 7787 89
= 169 7736
imp 7789 89
all 7790
imp 7791 89
+ 7741 17
= 6526 7793
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
imp 7792 7798
imp 7799 89
= 1019 7751
imp 7801 89
all 7802
imp 7803 89
+ 7756 364
= 6526 7805
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
imp 7804 7810
imp 7811 89
imp 7812 89
imp 7800 7813
imp 7814 89
imp 7815 89
imp 7788 7816
imp 7817 89
imp 7818 89
imp 1724 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 7776 7825
imp 7826 89
imp 7827 89
all 7828
imp 7829 89
imp 1663 7830
imp 1720 7831
all 7832
all 7833
imp 7834 89
imp 7719 7835
imp 7836 89
imp 7837 89
imp 1662 7838
imp 7839 89
+ 1733 512
= 7 7841
imp 7842 89
all 7843
imp 7844 89
imp 7845 4927
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
imp 1660 7850
imp 1663 7851
all 7852
+ 2492 690
= 7 7854
imp 7855 89
all 7856
imp 7857 89
imp 7858 4988
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7858 5036
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
imp 7863 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
imp 1663 7874
imp 1720 7875
all 7876
all 7877
imp 7878 89
imp 7853 7879
imp 7880 89
imp 7881 89
imp 1662 7882
imp 7883 89
imp 7840 7884
imp 7668 7885
imp 7664 7886
all 7887
all 7888
all 7889
* 168 4942
s 7891
= 7 7892
imp 7893 89
all 7894
imp 7895 89
* 1 7892
+ 7897 5
= 5134 7898
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
imp 7896 7903
imp 7904 89
* 849 2050
+ 7906 17
s 7907
* 7908 2492
s 7909
= 7 7910
imp 7911 89
all 7912
imp 7913 89
* 1 7910
+ 7915 5
= 3083 7916
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 7914 7921
imp 7922 89
imp 7905 7923
imp 854 7924
all 7925
all 7926
= 169 6330
imp 7928 89
all 7929
imp 7930 89
+ 6335 17
= 5134 7932
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
imp 7931 7937
imp 7938 89
= 1680 6345
imp 7940 89
all 7941
imp 7942 89
+ 6350 51
= 5134 7944
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
imp 7943 7949
imp 7950 89
= 665 6360
imp 7952 89
all 7953
imp 7954 89
+ 6365 112
= 5134 7956
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
imp 7955 7961
imp 7962 89
imp 7963 89
imp 7951 7964
imp 7965 89
imp 7966 89
imp 7939 7967
imp 7968 89
imp 7969 89
imp 1667 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 1660 7975
imp 1663 7976
all 7977
* 1397 6526
s 7979
= 1726 7980
imp 7981 89
all 7982
imp 7983 89
v n20
* 1 7980
+ 7986 519
= 7985 7987
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
imp 7984 7992
imp 7993 89
* 1414 6526
s 7995
= 665 7996
imp 7997 89
all 7998
imp 7999 89
* 1 7996
+ 8001 112
= 7985 8002
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 8000 8007
imp 8008 89
* 1431 6526
s 8010
= 169 8011
imp 8012 89
all 8013
imp 8014 89
* 1 8011
+ 8016 17
= 7985 8017
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
imp 8015 8022
imp 8023 89
imp 8024 89
imp 8009 8025
imp 8026 89
imp 8027 89
imp 7994 8028
imp 8029 89
imp 8030 89
imp 1724 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
= 562 7980
imp 8037 89
all 8038
imp 8039 89
+ 7986 127
= 7985 8041
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
imp 8040 8046
imp 8047 89
= 169 7996
imp 8049 89
all 8050
imp 8051 89
+ 8001 17
= 7985 8053
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
imp 8052 8058
imp 8059 89
= 1019 8011
imp 8061 89
all 8062
imp 8063 89
+ 8016 364
= 7985 8065
imp 8066 89
all 8067
imp 8068 89
imp 8069 89
imp 8064 8070
imp 8071 89
imp 8072 89
imp 8060 8073
imp 8074 89
imp 8075 89
imp 8048 8076
imp 8077 89
imp 8078 89
imp 1724 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
imp 8036 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 1663 8090
imp 1720 8091
all 8092
all 8093
imp 8094 89
imp 7978 8095
imp 8096 89
imp 8097 89
imp 1662 8098
imp 8099 89
+ 2050 512
= 7 8101
imp 8102 89
all 8103
imp 8104 89
imp 8105 6320
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
imp 1660 8110
imp 1663 8111
all 8112
+ 3083 690
= 7 8114
imp 8115 89
all 8116
imp 8117 89
imp 8118 6380
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
imp 8118 6428
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
imp 8123 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 1663 8134
imp 1720 8135
all 8136
all 8137
imp 8138 89
imp 8113 8139
imp 8140 89
imp 8141 89
imp 1662 8142
imp 8143 89
imp 8100 8144
imp 1391 8145
imp 7927 8146
all 8147
all 8148
all 8149
all 8150
* 168 5134
s 8152
= 7 8153
imp 8154 89
all 8155
imp 8156 89
* 1 8153
+ 8158 5
= 6526 8159
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
imp 8157 8164
imp 8165 89
* 1109 3083
s 8167
= 7 8168
imp 8169 89
all 8170
imp 8171 89
* 1 8168
+ 8173 5
= 4942 8174
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
imp 8172 8179
imp 8180 89
imp 8166 8181
imp 854 8182
all 8183
all 8184
= 169 7721
imp 8186 89
all 8187
imp 8188 89
+ 7726 17
= 6526 8190
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
imp 8189 8195
imp 8196 89
= 1680 7736
imp 8198 89
all 8199
imp 8200 89
+ 7741 51
= 6526 8202
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
imp 8201 8207
imp 8208 89
= 665 7751
imp 8210 89
all 8211
imp 8212 89
+ 7756 112
= 6526 8214
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
imp 8213 8219
imp 8220 89
imp 8221 89
imp 8209 8222
imp 8223 89
imp 8224 89
imp 8197 8225
imp 8226 89
imp 8227 89
imp 1667 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
imp 1660 8233
imp 1663 8234
all 8235
* 1397 7985
s 8237
= 1726 8238
imp 8239 89
all 8240
imp 8241 89
v n21
* 1 8238
+ 8244 519
= 8243 8245
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
imp 8242 8250
imp 8251 89
* 1414 7985
s 8253
= 665 8254
imp 8255 89
all 8256
imp 8257 89
* 1 8254
+ 8259 112
= 8243 8260
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
imp 8258 8265
imp 8266 89
* 1431 7985
s 8268
= 169 8269
imp 8270 89
all 8271
imp 8272 89
* 1 8269
+ 8274 17
= 8243 8275
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 8273 8280
imp 8281 89
imp 8282 89
imp 8267 8283
imp 8284 89
imp 8285 89
imp 8252 8286
imp 8287 89
imp 8288 89
imp 1724 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
= 562 8238
imp 8295 89
all 8296
imp 8297 89
+ 8244 127
= 8243 8299
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
imp 8298 8304
imp 8305 89
= 169 8254
imp 8307 89
all 8308
imp 8309 89
+ 8259 17
= 8243 8311
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
imp 8310 8316
imp 8317 89
= 1019 8269
imp 8319 89
all 8320
imp 8321 89
+ 8274 364
= 8243 8323
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
imp 8322 8328
imp 8329 89
imp 8330 89
imp 8318 8331
imp 8332 89
imp 8333 89
imp 8306 8334
imp 8335 89
imp 8336 89
imp 1724 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
imp 8294 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 1663 8348
imp 1720 8349
all 8350
all 8351
imp 8352 89
imp 8236 8353
imp 8354 89
imp 8355 89
imp 1662 8356
imp 8357 89
imp 2170 7711
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
imp 1660 8363
imp 1663 8364
all 8365
imp 2226 7771
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
imp 2226 7819
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
imp 8371 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 1663 8382
imp 1720 8383
all 8384
all 8385
imp 8386 89
imp 8366 8387
imp 8388 89
imp 8389 89
imp 1662 8390
imp 8391 89
imp 8358 8392
imp 1391 8393
imp 8185 8394
all 8395
all 8396
all 8397
all 8398
all 8399
* 168 6526
s 8401
= 7 8402
imp 8403 89
all 8404
imp 8405 89
* 1 8402
+ 8407 5
= 7985 8408
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
imp 8406 8413
imp 8414 89
= 5134 1117
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
imp 1115 8420
imp 8421 89
imp 8415 8422
imp 854 8423
all 8424
all 8425
= 169 7980
imp 8427 89
all 8428
imp 8429 89
+ 7986 17
= 7985 8431
imp 8432 89
all 8433
imp 8434 89
imp 8435 89
imp 8430 8436
imp 8437 89
= 1680 7996
imp 8439 89
all 8440
imp 8441 89
+ 8001 51
= 7985 8443
imp 8444 89
all 8445
imp 8446 89
imp 8447 89
imp 8442 8448
imp 8449 89
= 665 8011
imp 8451 89
all 8452
imp 8453 89
+ 8016 112
= 7985 8455
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
imp 8454 8460
imp 8461 89
imp 8462 89
imp 8450 8463
imp 8464 89
imp 8465 89
imp 8438 8466
imp 8467 89
imp 8468 89
imp 1667 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
imp 1660 8474
imp 1663 8475
all 8476
* 1397 8243
s 8478
= 1726 8479
imp 8480 89
all 8481
imp 8482 89
v n22
* 1 8479
+ 8485 519
= 8484 8486
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
imp 8483 8491
imp 8492 89
* 1414 8243
s 8494
= 665 8495
imp 8496 89
all 8497
imp 8498 89
* 1 8495
+ 8500 112
= 8484 8501
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
imp 8499 8506
imp 8507 89
* 1431 8243
s 8509
= 169 8510
imp 8511 89
all 8512
imp 8513 89
* 1 8510
+ 8515 17
= 8484 8516
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
imp 8514 8521
imp 8522 89
imp 8523 89
imp 8508 8524
imp 8525 89
imp 8526 89
imp 8493 8527
imp 8528 89
imp 8529 89
imp 1724 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
= 562 8479
imp 8536 89
all 8537
imp 8538 89
+ 8485 127
= 8484 8540
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
imp 8539 8545
imp 8546 89
= 169 8495
imp 8548 89
all 8549
imp 8550 89
+ 8500 17
= 8484 8552
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
imp 8551 8557
imp 8558 89
= 1019 8510
imp 8560 89
all 8561
imp 8562 89
+ 8515 364
= 8484 8564
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
imp 8563 8569
imp 8570 89
imp 8571 89
imp 8559 8572
imp 8573 89
imp 8574 89
imp 8547 8575
imp 8576 89
imp 8577 89
imp 1724 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
imp 8535 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
imp 1663 8589
imp 1720 8590
all 8591
all 8592
imp 8593 89
imp 8477 8594
imp 8595 89
imp 8596 89
imp 1662 8597
imp 8598 89
= 5134 2175
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
imp 2174 8604
imp 8605 89
= 5134 2187
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
imp 2186 8611
imp 8612 89
= 5134 2199
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
imp 2198 8618
imp 8619 89
imp 8620 89
imp 8613 8621
imp 8622 89
imp 8623 89
imp 8606 8624
imp 8625 89
imp 8626 89
imp 2170 8627
imp 8628 89
imp 8629 89
all 8630
imp 8631 89
imp 1660 8632
imp 1663 8633
all 8634
= 7985 2231
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
imp 2230 8640
imp 8641 89
= 7985 2243
imp 8643 89
all 8644
imp 8645 89
imp 8646 89
imp 2242 8647
imp 8648 89
= 7985 2255
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
imp 2254 8654
imp 8655 89
imp 8656 89
imp 8649 8657
imp 8658 89
imp 8659 89
imp 8642 8660
imp 8661 89
imp 8662 89
imp 2226 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
= 7985 2279
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
imp 2278 8673
imp 8674 89
= 7985 2291
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
imp 2290 8680
imp 8681 89
= 7985 2303
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
imp 2302 8687
imp 8688 89
imp 8689 89
imp 8682 8690
imp 8691 89
imp 8692 89
imp 8675 8693
imp 8694 89
imp 8695 89
imp 2226 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
imp 8668 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
imp 1663 8707
imp 1720 8708
all 8709
all 8710
imp 8711 89
imp 8635 8712
imp 8713 89
imp 8714 89
imp 1662 8715
imp 8716 89
imp 8599 8717
imp 1391 8718
imp 8426 8719
all 8720
all 8721
all 8722
all 8723
all 8724
all 8725
* 168 7985
s 8727
= 7 8728
imp 8729 89
all 8730
imp 8731 89
* 1 8728
+ 8733 5
= 8243 8734
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
imp 8732 8739
imp 8740 89
imp 8741 1124
imp 854 8742
all 8743
all 8744
= 169 8238
imp 8746 89
all 8747
imp 8748 89
+ 8244 17
= 8243 8750
imp 8751 89
all 8752
imp 8753 89
imp 8754 89
imp 8749 8755
imp 8756 89
= 1680 8254
imp 8758 89
all 8759
imp 8760 89
+ 8259 51
= 8243 8762
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
imp 8761 8767
imp 8768 89
= 665 8269
imp 8770 89
all 8771
imp 8772 89
+ 8274 112
= 8243 8774
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
imp 8773 8779
imp 8780 89
imp 8781 89
imp 8769 8782
imp 8783 89
imp 8784 89
imp 8757 8785
imp 8786 89
imp 8787 89
imp 1667 8788
imp 8789 89
imp 8790 89
all 8791
imp 8792 89
imp 1660 8793
imp 1663 8794
all 8795
* 1397 8484
s 8797
= 1726 8798
imp 8799 89
all 8800
imp 8801 89
v n23
* 1 8798
+ 8804 519
= 8803 8805
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
imp 8802 8810
imp 8811 89
* 1414 8484
s 8813
= 665 8814
imp 8815 89
all 8816
imp 8817 89
* 1 8814
+ 8819 112
= 8803 8820
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
imp 8818 8825
imp 8826 89
* 1431 8484
s 8828
= 169 8829
imp 8830 89
all 8831
imp 8832 89
* 1 8829
+ 8834 17
= 8803 8835
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
imp 8833 8840
imp 8841 89
imp 8842 89
imp 8827 8843
imp 8844 89
imp 8845 89
imp 8812 8846
imp 8847 89
imp 8848 89
imp 1724 8849
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
= 562 8798
imp 8855 89
all 8856
imp 8857 89
+ 8804 127
= 8803 8859
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
imp 8858 8864
imp 8865 89
= 169 8814
imp 8867 89
all 8868
imp 8869 89
+ 8819 17
= 8803 8871
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
imp 8870 8876
imp 8877 89
= 1019 8829
imp 8879 89
all 8880
imp 8881 89
+ 8834 364
= 8803 8883
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
imp 8882 8888
imp 8889 89
imp 8890 89
imp 8878 8891
imp 8892 89
imp 8893 89
imp 8866 8894
imp 8895 89
imp 8896 89
imp 1724 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
imp 8854 8903
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
imp 1663 8908
imp 1720 8909
all 8910
all 8911
imp 8912 89
imp 8796 8913
imp 8914 89
imp 8915 89
imp 1662 8916
imp 8917 89
imp 8918 2338
imp 1391 8919
imp 8745 8920
all 8921
all 8922
all 8923
all 8924
all 8925
all 8926
all 8927
= 8484 1100
imp 8929 89
all 8930
imp 8931 89
imp 8932 89
imp 1097 8933
imp 8934 89
imp 8935 1124
imp 854 8936
all 8937
all 8938
= 8484 1991
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
imp 1989 8944
imp 8945 89
= 8484 2006
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
imp 2004 8951
imp 8952 89
= 8484 2021
imp 8954 89
all 8955
imp 8956 89
imp 8957 89
imp 2019 8958
imp 8959 89
imp 8960 89
imp 8953 8961
imp 8962 89
imp 8963 89
imp 8946 8964
imp 8965 89
imp 8966 89
imp 1667 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 1660 8972
imp 1663 8973
all 8974
v n24
= 8976 2052
imp 8977 89
all 8978
imp 8979 89
imp 8980 89
imp 2049 8981
imp 8982 89
= 8976 2067
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
imp 2065 8988
imp 8989 89
= 8976 2082
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
imp 2080 8995
imp 8996 89
imp 8997 89
imp 8990 8998
imp 8999 89
imp 9000 89
imp 8983 9001
imp 9002 89
imp 9003 89
imp 1724 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
= 8976 2106
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
imp 2105 9014
imp 9015 89
= 8976 2118
imp 9017 89
all 9018
imp 9019 89
imp 9020 89
imp 2117 9021
imp 9022 89
= 8976 2130
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
imp 2129 9028
imp 9029 89
imp 9030 89
imp 9023 9031
imp 9032 89
imp 9033 89
imp 9016 9034
imp 9035 89
imp 9036 89
imp 1724 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
imp 9009 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
imp 1663 9048
imp 1720 9049
all 9050
all 9051
imp 9052 89
imp 8975 9053
imp 9054 89
imp 9055 89
imp 1662 9056
imp 9057 89
imp 9058 2338
imp 1391 9059
imp 8939 9060
all 9061
all 9062
all 9063
all 9064
all 9065
all 9066
all 9067
all 9068
spec 2350 798 3570
spec 9069 739 9070
spec 8928 690 9071
spec 8726 519 9072
spec 8400 512 9073
spec 8151 364 9074
spec 7890 1 9075
spec 7623 112 9076
spec 7534 17 9077
spec 7375 5 9078
mp 7232 9079 3570
imp 186 108
imp 5269 9081
spec 125 1 3570
spec 124 193 9083
spec 9082 364 9084
spec 102 1 3570
mp 102 9085 9086
mp 1667 9087 3570
mp 7195 9080 9088
= 169 519
imp 9090 89
all 9091
imp 9092 89
* 3770 861
s 9094
= 1019 9095
imp 9096 89
all 9097
imp 9098 89
* 1 9095
+ 9100 364
= 1098 9101
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
imp 9099 9106
imp 9107 89
* 3787 861
s 9109
= 562 9110
imp 9111 89
all 9112
imp 9113 89
* 1 9110
+ 9115 127
= 1098 9116
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
imp 9114 9121
imp 9122 89
* 3804 861
s 9124
= 7 9125
imp 9126 89
all 9127
imp 9128 89
* 1 9125
+ 9130 5
= 1098 9131
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
imp 9129 9136
imp 9137 89
imp 9138 89
imp 9123 9139
imp 9140 89
imp 9141 89
imp 9108 9142
imp 9143 89
imp 9144 7328
imp 9093 9145
= 665 690
imp 9147 89
all 9148
imp 9149 89
* 3972 1098
s 9151
= 1265 9152
imp 9153 89
all 9154
imp 9155 89
* 1 9152
+ 9157 512
= 1733 9158
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
imp 9156 9163
imp 9164 89
* 3989 1098
s 9166
= 169 9167
imp 9168 89
all 9169
imp 9170 89
* 1 9167
+ 9172 17
= 1733 9173
imp 9174 89
all 9175
imp 9176 89
imp 9177 89
imp 9171 9178
imp 9179 89
* 4006 1098
s 9181
= 7 9182
imp 9183 89
all 9184
imp 9185 89
* 1 9182
+ 9187 5
= 1733 9188
imp 9189 89
all 9190
imp 9191 89
imp 9192 89
imp 9186 9193
imp 9194 89
imp 9195 89
imp 9180 9196
imp 9197 89
imp 9198 89
imp 9165 9199
imp 9200 89
imp 9201 7471
imp 9150 9202
all 9203
= 562 798
imp 9205 89
all 9206
imp 9207 89
* 880 2050
s 9209
= 665 9210
imp 9211 89
all 9212
imp 9213 89
* 1 9210
+ 9215 112
= 2492 9216
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
imp 9214 9221
imp 9222 89
* 897 2050
s 9224
= 169 9225
imp 9226 89
all 9227
imp 9228 89
* 1 9225
+ 9230 17
= 2492 9231
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
imp 9229 9236
imp 9237 89
* 914 2050
s 9239
= 7 9240
imp 9241 89
all 9242
imp 9243 89
* 1 9240
+ 9245 5
= 2492 9246
imp 9247 89
all 9248
imp 9249 89
imp 9250 89
imp 9244 9251
imp 9252 89
imp 9253 89
imp 9238 9254
imp 9255 89
imp 9256 89
imp 9223 9257
imp 9258 89
imp 9259 7840
imp 9208 9260
all 9261
all 9262
all 9263
spec 9264 1 3570
spec 6453 112 9265
spec 9204 17 9266
spec 9146 5 9267
mp 1667 9268 3570
+ 519 5
* 849 9270
s 9271
* 9272 690
s 9273
= 562 9274
imp 9275 89
all 9276
imp 9277 89
* 1 9274
+ 9279 127
= 739 9280
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
imp 9278 9285
imp 9286 89
+ 9271 51
s 9288
* 9289 690
s 9290
= 665 9291
imp 9292 89
all 9293
imp 9294 89
* 1 9291
+ 9296 112
= 739 9297
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
imp 9295 9302
imp 9303 89
+ 9271 848
s 9305
* 9306 690
s 9307
= 169 9308
imp 9309 89
all 9310
imp 9311 89
* 1 9308
+ 9313 17
= 739 9314
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
imp 9312 9319
imp 9320 89
imp 9321 89
imp 9304 9322
imp 9323 89
imp 9324 89
imp 9287 9325
imp 9326 89
+ 690 17
* 849 9328
s 9329
* 9330 739
s 9331
= 1019 9332
imp 9333 89
all 9334
imp 9335 89
* 1 9332
+ 9337 364
= 798 9338
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
imp 9336 9343
imp 9344 89
+ 9329 51
s 9346
* 9347 739
s 9348
= 562 9349
imp 9350 89
all 9351
imp 9352 89
* 1 9349
+ 9354 127
= 798 9355
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
imp 9353 9360
imp 9361 89
+ 9329 848
s 9363
* 9364 739
s 9365
= 7 9366
imp 9367 89
all 9368
imp 9369 89
* 1 9366
+ 9371 5
= 798 9372
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
imp 9370 9377
imp 9378 89
imp 9379 89
imp 9362 9380
imp 9381 89
imp 9382 89
imp 9345 9383
imp 9384 89
imp 9385 9144
imp 9093 9386
imp 7273 9387
+ 739 112
* 849 9389
s 9390
* 9391 798
s 9392
= 1265 9393
imp 9394 89
all 9395
imp 9396 89
* 1 9393
+ 9398 512
= 861 9399
imp 9400 89
all 9401
imp 9402 89
imp 9403 89
imp 9397 9404
imp 9405 89
+ 9390 51
s 9407
* 9408 798
s 9409
= 169 9410
imp 9411 89
all 9412
imp 9413 89
* 1 9410
+ 9415 17
= 861 9416
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
imp 9414 9421
imp 9422 89
+ 9390 848
s 9424
* 9425 798
s 9426
= 7 9427
imp 9428 89
all 9429
imp 9430 89
* 1 9427
+ 9432 5
= 861 9433
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
imp 9431 9438
imp 9439 89
imp 9440 89
imp 9423 9441
imp 9442 89
imp 9443 89
imp 9406 9444
imp 9445 89
imp 9446 9201
imp 9150 9447
imp 7416 9448
all 9449
* 849 7329
s 9451
* 9452 861
s 9453
= 665 9454
imp 9455 89
all 9456
imp 9457 89
* 1 9454
+ 9459 112
= 1098 9460
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
imp 9458 9465
imp 9466 89
+ 9451 51
s 9468
* 9469 861
s 9470
= 169 9471
imp 9472 89
all 9473
imp 9474 89
* 1 9471
+ 9476 17
= 1098 9477
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
imp 9475 9482
imp 9483 89
+ 9451 848
s 9485
* 9486 861
s 9487
= 7 9488
imp 9489 89
all 9490
imp 9491 89
* 1 9488
+ 9493 5
= 1098 9494
imp 9495 89
all 9496
imp 9497 89
imp 9498 89
imp 9492 9499
imp 9500 89
imp 9501 89
imp 9484 9502
imp 9503 89
imp 9504 89
imp 9467 9505
imp 9506 89
imp 9507 6277
imp 2383 9508
imp 7575 9509
all 9510
all 9511
+ 861 127
* 849 9513
s 9514
* 9515 1098
s 9516
= 665 9517
imp 9518 89
all 9519
imp 9520 89
* 1 9517
+ 9522 112
= 1733 9523
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
imp 9521 9528
imp 9529 89
+ 9514 51
s 9531
* 9532 1098
s 9533
= 169 9534
imp 9535 89
all 9536
imp 9537 89
* 1 9534
+ 9539 17
= 1733 9540
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
imp 9538 9545
imp 9546 89
+ 9514 848
s 9548
* 9549 1098
s 9550
= 7 9551
imp 9552 89
all 9553
imp 9554 89
* 1 9551
+ 9556 5
= 1733 9557
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
imp 9555 9562
imp 9563 89
imp 9564 89
imp 9547 9565
imp 9566 89
imp 9567 89
imp 9530 9568
imp 9569 89
imp 9570 9259
imp 9208 9571
imp 7664 9572
all 9573
all 9574
all 9575
+ 1098 127
* 849 9577
s 9578
* 9579 1733
s 9580
= 665 9581
imp 9582 89
all 9583
imp 9584 89
* 1 9581
+ 9586 112
= 2050 9587
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
imp 9585 9592
imp 9593 89
+ 9578 51
s 9595
* 9596 1733
s 9597
= 169 9598
imp 9599 89
all 9600
imp 9601 89
* 1 9598
+ 9603 17
= 2050 9604
imp 9605 89
all 9606
imp 9607 89
imp 9608 89
imp 9602 9609
imp 9610 89
+ 9578 848
s 9612
* 9613 1733
s 9614
= 7 9615
imp 9616 89
all 9617
imp 9618 89
* 1 9615
+ 9620 5
= 2050 9621
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
imp 9619 9626
imp 9627 89
imp 9628 89
imp 9611 9629
imp 9630 89
imp 9631 89
imp 9594 9632
imp 9633 89
* 880 2492
s 9635
= 665 9636
imp 9637 89
all 9638
imp 9639 89
* 1 9636
+ 9641 112
= 3083 9642
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
imp 9640 9647
imp 9648 89
* 897 2492
s 9650
= 169 9651
imp 9652 89
all 9653
imp 9654 89
* 1 9651
+ 9656 17
= 3083 9657
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
imp 9655 9662
imp 9663 89
* 914 2492
s 9665
= 7 9666
imp 9667 89
all 9668
imp 9669 89
* 1 9666
+ 9671 5
= 3083 9672
imp 9673 89
all 9674
imp 9675 89
imp 9676 89
imp 9670 9677
imp 9678 89
imp 9679 89
imp 9664 9680
imp 9681 89
imp 9682 89
imp 9649 9683
imp 9684 89
imp 9634 9685
imp 878 9686
imp 7927 9687
all 9688
all 9689
all 9690
all 9691
* 1182 2050
s 9693
= 665 9694
imp 9695 89
all 9696
imp 9697 89
* 1 9694
+ 9699 112
= 2492 9700
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
imp 9698 9705
imp 9706 89
* 1199 2050
s 9708
= 169 9709
imp 9710 89
all 9711
imp 9712 89
* 1 9709
+ 9714 17
= 2492 9715
imp 9716 89
all 9717
imp 9718 89
imp 9719 89
imp 9713 9720
imp 9721 89
* 1216 2050
s 9723
= 7 9724
imp 9725 89
all 9726
imp 9727 89
* 1 9724
+ 9729 5
= 2492 9730
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
imp 9728 9735
imp 9736 89
imp 9737 89
imp 9722 9738
imp 9739 89
imp 9740 89
imp 9707 9741
imp 9742 89
* 880 3083
s 9744
= 665 9745
imp 9746 89
all 9747
imp 9748 89
* 1 9745
+ 9750 112
= 4942 9751
imp 9752 89
all 9753
imp 9754 89
imp 9755 89
imp 9749 9756
imp 9757 89
* 897 3083
s 9759
= 169 9760
imp 9761 89
all 9762
imp 9763 89
* 1 9760
+ 9765 17
= 4942 9766
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
imp 9764 9771
imp 9772 89
* 914 3083
s 9774
= 7 9775
imp 9776 89
all 9777
imp 9778 89
* 1 9775
+ 9780 5
= 4942 9781
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
imp 9779 9786
imp 9787 89
imp 9788 89
imp 9773 9789
imp 9790 89
imp 9791 89
imp 9758 9792
imp 9793 89
imp 9743 9794
imp 878 9795
imp 8185 9796
all 9797
all 9798
all 9799
all 9800
all 9801
= 3083 1190
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
imp 1188 9807
imp 9808 89
= 3083 1207
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
imp 1205 9814
imp 9815 89
= 3083 1224
imp 9817 89
all 9818
imp 9819 89
imp 9820 89
imp 1222 9821
imp 9822 89
imp 9823 89
imp 9816 9824
imp 9825 89
imp 9826 89
imp 9809 9827
imp 9828 89
* 880 4942
s 9830
= 665 9831
imp 9832 89
all 9833
imp 9834 89
* 1 9831
+ 9836 112
= 5134 9837
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
imp 9835 9842
imp 9843 89
* 897 4942
s 9845
= 169 9846
imp 9847 89
all 9848
imp 9849 89
* 1 9846
+ 9851 17
= 5134 9852
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
imp 9850 9857
imp 9858 89
* 914 4942
s 9860
= 7 9861
imp 9862 89
all 9863
imp 9864 89
* 1 9861
+ 9866 5
= 5134 9867
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
imp 9865 9872
imp 9873 89
imp 9874 89
imp 9859 9875
imp 9876 89
imp 9877 89
imp 9844 9878
imp 9879 89
imp 9829 9880
imp 878 9881
imp 8426 9882
all 9883
all 9884
all 9885
all 9886
all 9887
all 9888
* 880 5134
s 9890
= 665 9891
imp 9892 89
all 9893
imp 9894 89
* 1 9891
+ 9896 112
= 6526 9897
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
imp 9895 9902
imp 9903 89
* 897 5134
s 9905
= 169 9906
imp 9907 89
all 9908
imp 9909 89
* 1 9906
+ 9911 17
= 6526 9912
imp 9913 89
all 9914
imp 9915 89
imp 9916 89
imp 9910 9917
imp 9918 89
* 914 5134
s 9920
= 7 9921
imp 9922 89
all 9923
imp 9924 89
* 1 9921
+ 9926 5
= 6526 9927
imp 9928 89
all 9929
imp 9930 89
imp 9931 89
imp 9925 9932
imp 9933 89
imp 9934 89
imp 9919 9935
imp 9936 89
imp 9937 89
imp 9904 9938
imp 9939 89
imp 1237 9940
imp 878 9941
imp 8745 9942
all 9943
all 9944
all 9945
all 9946
all 9947
all 9948
all 9949
= 7985 1136
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
imp 1134 9955
imp 9956 89
= 7985 1151
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
imp 1149 9962
imp 9963 89
= 7985 1166
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
imp 1164 9969
imp 9970 89
imp 9971 89
imp 9964 9972
imp 9973 89
imp 9974 89
imp 9957 9975
imp 9976 89
imp 1237 9977
imp 878 9978
imp 8939 9979
all 9980
all 9981
all 9982
all 9983
all 9984
all 9985
all 9986
all 9987
spec 1262 798 3570
spec 9988 739 9989
spec 9950 690 9990
spec 9889 519 9991
spec 9802 512 9992
spec 9692 364 9993
spec 9576 1 9994
spec 9512 112 9995
spec 9450 17 9996
spec 9388 5 9997
mp 7232 9998 3570
mp 1667 9999 3570
= 1019 1399
imp 10001 89
all 10002
imp 10003 89
+ 1404 364
= 798 10005
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
imp 10004 10010
imp 10011 89
= 562 1416
imp 10013 89
all 10014
imp 10015 89
+ 1421 127
= 798 10017
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
imp 10016 10022
imp 10023 89
imp 10024 2207
imp 10025 89
imp 10026 89
imp 10012 10027
imp 10028 89
= 1 9270
refl 6915
law 10031
subst 10030 6915 127 3570 10032
subst 10029 127 6915 10033 3570
mp 9327 10000 10034
mp 1578 9269 10035
mp 7191 9089 10036
subst 7104 6915 127 3570 10037
intro 10038
+ 5 519
s 10040
+ 10041 1
+ 512 519
= 10042 10043
imp 10044 89
all 10045
imp 10046 89
s 18
+ 10048 1
= 10049 9270
imp 10050 89
all 10051
imp 10052 89
imp 10053 9093
spec 790 1 3570
spec 789 364 10055
spec 10054 512 10056
+ 17 690
s 10058
+ 10059 1
= 10060 5
imp 10061 89
all 10062
imp 10063 89
+ 364 512
+ 519 1
+ 1 519
= 10066 10067
spec 15 512 3570
spec 10068 364 10069
+ 690 519
= 7 10071
imp 10072 89
all 10073
imp 10074 89
+ 1 512
= 364 1
spec 10068 1 10069
subst 10077 6915 10076 10078 10033
subst 10075 127 10076 10079 3570
subst 10064 3211 10065 10070 10080
mp 10047 10057 10081
mp 1667 10039 10082
mp 7026 3570 10083
intro 10084
gen 10085
mp 6918 6931 10086
intro 10087
dne 10088
mp 3300 3570 10089
intro 10090
= 128 512
imp 10092 89
all 10093
imp 10094 89
imp 7251 807
imp 1015 10096
all 10097
all 10098
imp 7394 870
imp 7236 10100
all 10101
all 10102
+ 364 1
= 10104 519
imp 10105 89
all 10106
imp 10107 89
= 1 168
imp 6932 10109
imp 4083 4927
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
imp 6932 10115
imp 6934 10116
all 10117
= 3721 4937
imp 10119 89
all 10120
imp 10121 89
+ 4943 690
= 4942 10123
imp 10124 89
all 10125
imp 10126 89
imp 10127 89
imp 10122 10128
imp 10129 89
imp 10130 4985
imp 10131 89
imp 10132 89
imp 6966 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
imp 6966 5036
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
imp 10138 10144
imp 10145 89
imp 10146 89
all 10147
imp 10148 89
imp 6934 10149
imp 6962 10150
all 10151
all 10152
imp 10153 89
imp 10118 10154
imp 10155 89
imp 10156 89
imp 10110 10157
imp 10158 89
imp 4083 1711
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
imp 6932 10164
imp 6934 10165
all 10166
imp 6966 1827
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
imp 10172 89
imp 6986 10173
imp 10174 89
imp 10175 89
all 10176
imp 10177 89
imp 6934 10178
imp 6962 10179
all 10180
all 10181
imp 10182 89
imp 10167 10183
imp 10184 89
imp 10185 89
imp 10110 10186
imp 10187 89
imp 10159 10188
imp 10108 10189
imp 10103 10190
imp 7553 1107
imp 7379 10192
all 10193
all 10194
= 6915 690
imp 10196 89
all 10197
imp 10198 89
imp 7027 1661
imp 1724 6320
imp 10201 89
imp 10202 89
all 10203
imp 10204 89
imp 1660 10205
imp 7029 10206
all 10207
= 7 798
imp 10209 89
all 10210
imp 10211 89
= 4574 6330
imp 10213 89
all 10214
imp 10215 89
+ 6335 739
= 5134 10217
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
imp 10216 10222
imp 10223 89
imp 10224 6377
imp 10225 89
imp 10226 89
imp 10212 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
imp 10212 6428
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
imp 10232 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
imp 1663 10243
imp 7044 10244
all 10245
all 10246
imp 10247 89
imp 10208 10248
imp 10249 89
imp 10250 89
imp 10200 10251
imp 10252 89
imp 1724 2035
imp 10254 89
imp 10255 89
all 10256
imp 10257 89
imp 1660 10258
imp 7029 10259
all 10260
imp 10212 7059
imp 10262 89
imp 10263 89
all 10264
imp 10265 89
imp 10212 2144
imp 10267 89
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
imp 10266 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
imp 1663 10277
imp 7044 10278
all 10279
all 10280
imp 10281 89
imp 10261 10282
imp 10283 89
imp 10284 89
imp 10200 10285
imp 10286 89
imp 10253 10287
imp 10199 10288
imp 10195 10289
all 10290
imp 7642 7210
imp 7538 10292
all 10293
all 10294
= 10066 739
imp 10296 89
all 10297
imp 10298 89
imp 6966 7711
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 1660 10304
imp 1663 10305
all 10306
= 7 861
imp 10308 89
all 10309
imp 10310 89
imp 10311 7771
imp 10312 89
imp 10313 89
all 10314
imp 10315 89
imp 10311 7819
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
imp 10316 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
imp 1663 10327
imp 1720 10328
all 10329
all 10330
imp 10331 89
imp 10307 10332
imp 10333 89
imp 10334 89
imp 1662 10335
imp 10336 89
imp 6966 2477
imp 10338 89
imp 10339 89
all 10340
imp 10341 89
imp 1660 10342
imp 1663 10343
all 10344
imp 10311 2538
imp 10346 89
imp 10347 89
all 10348
imp 10349 89
imp 10311 2586
imp 10351 89
imp 10352 89
all 10353
imp 10354 89
imp 10355 89
imp 10350 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 1663 10361
imp 1720 10362
all 10363
all 10364
imp 10365 89
imp 10345 10366
imp 10367 89
imp 10368 89
imp 1662 10369
imp 10370 89
imp 10337 10371
imp 10299 10372
imp 10295 10373
all 10374
all 10375
imp 7905 7251
imp 7627 10377
all 10378
all 10379
imp 8100 3198
imp 7668 10381
imp 10380 10382
all 10383
all 10384
all 10385
imp 8166 7394
imp 854 10387
all 10388
all 10389
imp 8358 5057
imp 1391 10391
imp 10390 10392
all 10393
all 10394
all 10395
all 10396
= 3083 741
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
imp 738 10402
imp 10403 89
imp 8415 10404
imp 854 10405
all 10406
all 10407
= 3083 1853
imp 10409 89
all 10410
imp 10411 89
imp 10412 89
imp 1852 10413
imp 10414 89
= 3083 1865
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
imp 1864 10420
imp 10421 89
= 3083 1877
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
imp 1876 10427
imp 10428 89
imp 10429 89
imp 10422 10430
imp 10431 89
imp 10432 89
imp 10415 10433
imp 10434 89
imp 10435 89
imp 1667 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 1660 10441
imp 1663 10442
all 10443
= 5134 1904
imp 10445 89
all 10446
imp 10447 89
imp 10448 89
imp 1903 10449
imp 10450 89
= 5134 1550
imp 10452 89
all 10453
imp 10454 89
imp 10455 89
imp 1548 10456
imp 10457 89
= 5134 1565
imp 10459 89
all 10460
imp 10461 89
imp 10462 89
imp 1563 10463
imp 10464 89
imp 10465 89
imp 10458 10466
imp 10467 89
imp 10468 89
imp 10451 10469
imp 10470 89
imp 10471 89
imp 1724 10472
imp 10473 89
imp 10474 89
all 10475
imp 10476 89
= 5134 1535
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
imp 1533 10482
imp 10483 89
= 5134 1924
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
imp 1923 10489
imp 10490 89
= 5134 1936
imp 10492 89
all 10493
imp 10494 89
imp 10495 89
imp 1935 10496
imp 10497 89
imp 10498 89
imp 10491 10499
imp 10500 89
imp 10501 89
imp 10484 10502
imp 10503 89
imp 10504 89
imp 1724 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
imp 10510 89
imp 10477 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
imp 1663 10516
imp 1720 10517
all 10518
all 10519
imp 10520 89
imp 10444 10521
imp 10522 89
imp 10523 89
imp 1662 10524
imp 10525 89
imp 8599 10526
imp 1391 10527
imp 10408 10528
all 10529
all 10530
all 10531
all 10532
all 10533
imp 8741 748
imp 854 10535
all 10536
all 10537
imp 8918 1971
imp 1391 10539
imp 10538 10540
all 10541
all 10542
all 10543
all 10544
all 10545
all 10546
= 8484 863
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
imp 860 10552
imp 10553 89
imp 10554 748
imp 854 10555
all 10556
all 10557
= 8484 1672
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
imp 1671 10563
imp 10564 89
= 8484 1685
imp 10566 89
all 10567
imp 10568 89
imp 10569 89
imp 1684 10570
imp 10571 89
= 8484 1697
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
imp 1696 10577
imp 10578 89
imp 10579 89
imp 10572 10580
imp 10581 89
imp 10582 89
imp 10565 10583
imp 10584 89
imp 10585 89
imp 1667 10586
imp 10587 89
imp 10588 89
all 10589
imp 10590 89
imp 1660 10591
imp 1663 10592
all 10593
= 8976 1735
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
imp 1732 10599
imp 10600 89
= 8976 1750
imp 10602 89
all 10603
imp 10604 89
imp 10605 89
imp 1748 10606
imp 10607 89
= 8976 1765
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
imp 1763 10613
imp 10614 89
imp 10615 89
imp 10608 10616
imp 10617 89
imp 10618 89
imp 10601 10619
imp 10620 89
imp 10621 89
imp 1724 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
= 8976 1789
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
imp 1788 10632
imp 10633 89
= 8976 1801
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
imp 1800 10639
imp 10640 89
= 8976 1813
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
imp 1812 10646
imp 10647 89
imp 10648 89
imp 10641 10649
imp 10650 89
imp 10651 89
imp 10634 10652
imp 10653 89
imp 10654 89
imp 1724 10655
imp 10656 89
imp 10657 89
all 10658
imp 10659 89
imp 10660 89
imp 10627 10661
imp 10662 89
imp 10663 89
all 10664
imp 10665 89
imp 1663 10666
imp 1720 10667
all 10668
all 10669
imp 10670 89
imp 10594 10671
imp 10672 89
imp 10673 89
imp 1662 10674
imp 10675 89
imp 10676 1971
imp 1391 10677
imp 10558 10678
all 10679
all 10680
all 10681
all 10682
all 10683
all 10684
all 10685
spec 1982 861 3570
spec 10686 798 10687
spec 10547 519 10688
spec 10534 512 10689
spec 10397 364 10690
spec 10386 112 10691
spec 10376 17 10692
spec 10291 5 10693
spec 10191 1 10694
mp 10099 10695 3570
= 128 561
imp 10697 89
all 10698
imp 10699 89
= 10104 563
imp 10701 89
all 10702
imp 10703 89
= 10104 5
imp 10705 89
all 10706
imp 10707 89
imp 6922 10708
imp 10704 10709
= 6915 17
imp 10711 89
all 10712
imp 10713 89
= 6915 5
imp 10715 89
all 10716
imp 10717 89
imp 108 10718
imp 10714 10719
all 10720
spec 125 112 3570
spec 10721 222 10722
spec 10710 364 10723
spec 102 112 3570
mp 10700 10724 10725
mp 2974 10726 3570
mp 10095 10696 10727
= 1019 519
imp 10729 89
all 10730
imp 10731 89
* 849 364
s 10733
* 10734 1098
s 10735
= 562 10736
imp 10737 89
all 10738
imp 10739 89
* 1 10736
+ 10741 127
= 1733 10742
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
imp 10740 10747
imp 10748 89
+ 10733 51
s 10750
* 10751 1098
s 10752
= 665 10753
imp 10754 89
all 10755
imp 10756 89
* 1 10753
+ 10758 112
= 1733 10759
imp 10760 89
all 10761
imp 10762 89
imp 10763 89
imp 10757 10764
imp 10765 89
+ 10733 848
s 10767
* 10768 1098
s 10769
= 7 10770
imp 10771 89
all 10772
imp 10773 89
* 1 10770
+ 10775 5
= 1733 10776
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
imp 10774 10781
imp 10782 89
imp 10783 89
imp 10766 10784
imp 10785 89
imp 10786 89
imp 10749 10787
imp 10788 89
imp 10789 10159
imp 10732 10790
= 1265 690
imp 10792 89
all 10793
imp 10794 89
* 1021 1733
s 10796
= 1019 10797
imp 10798 89
all 10799
imp 10800 89
* 1 10797
+ 10802 364
= 2050 10803
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
imp 10801 10808
imp 10809 89
* 1038 1733
s 10811
= 169 10812
imp 10813 89
all 10814
imp 10815 89
* 1 10812
+ 10817 17
= 2050 10818
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
imp 10816 10823
imp 10824 89
* 1055 1733
s 10826
= 7 10827
imp 10828 89
all 10829
imp 10830 89
* 1 10827
+ 10832 5
= 2050 10833
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
imp 10831 10838
imp 10839 89
imp 10840 89
imp 10825 10841
imp 10842 89
imp 10843 89
imp 10810 10844
imp 10845 89
imp 10846 10253
imp 10795 10847
all 10848
= 1726 739
imp 10850 89
all 10851
imp 10852 89
* 1266 2050
s 10854
= 665 10855
imp 10856 89
all 10857
imp 10858 89
* 1 10855
+ 10860 112
= 2492 10861
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
imp 10859 10866
imp 10867 89
* 1283 2050
s 10869
= 169 10870
imp 10871 89
all 10872
imp 10873 89
* 1 10870
+ 10875 17
= 2492 10876
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
imp 10874 10881
imp 10882 89
* 1300 2050
s 10884
= 7 10885
imp 10886 89
all 10887
imp 10888 89
* 1 10885
+ 10890 5
= 2492 10891
imp 10892 89
all 10893
imp 10894 89
imp 10895 89
imp 10889 10896
imp 10897 89
imp 10898 89
imp 10883 10899
imp 10900 89
imp 10901 89
imp 10868 10902
imp 10903 89
imp 10904 10337
imp 10853 10905
all 10906
all 10907
imp 9685 8100
imp 9208 10909
all 10910
all 10911
all 10912
spec 10913 112 3570
spec 10908 17 10914
spec 10849 5 10915
spec 10791 1 10916
mp 2974 10917 3570
* 10734 690
s 10919
= 562 10920
imp 10921 89
all 10922
imp 10923 89
* 1 10920
+ 10925 127
= 739 10926
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
imp 10924 10931
imp 10932 89
* 10751 690
s 10934
= 665 10935
imp 10936 89
all 10937
imp 10938 89
* 1 10935
+ 10940 112
= 739 10941
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
imp 10939 10946
imp 10947 89
* 10768 690
s 10949
= 7 10950
imp 10951 89
all 10952
imp 10953 89
* 1 10950
+ 10955 5
= 739 10956
imp 10957 89
all 10958
imp 10959 89
imp 10960 89
imp 10954 10961
imp 10962 89
imp 10963 89
imp 10948 10964
imp 10965 89
imp 10966 89
imp 10933 10967
imp 10968 89
imp 10969 10789
imp 10732 10970
imp 10103 10971
* 1021 739
s 10973
= 1019 10974
imp 10975 89
all 10976
imp 10977 89
* 1 10974
+ 10979 364
= 798 10980
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
imp 10978 10985
imp 10986 89
* 1038 739
s 10988
= 169 10989
imp 10990 89
all 10991
imp 10992 89
* 1 10989
+ 10994 17
= 798 10995
imp 10996 89
all 10997
imp 10998 89
imp 10999 89
imp 10993 11000
imp 11001 89
* 1055 739
s 11003
= 7 11004
imp 11005 89
all 11006
imp 11007 89
* 1 11004
+ 11009 5
= 798 11010
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
imp 11008 11015
imp 11016 89
imp 11017 89
imp 11002 11018
imp 11019 89
imp 11020 89
imp 10987 11021
imp 11022 89
imp 11023 10846
imp 10795 11024
imp 10195 11025
all 11026
* 1266 798
s 11028
= 665 11029
imp 11030 89
all 11031
imp 11032 89
* 1 11029
+ 11034 112
= 861 11035
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
imp 11033 11040
imp 11041 89
* 1283 798
s 11043
= 169 11044
imp 11045 89
all 11046
imp 11047 89
* 1 11044
+ 11049 17
= 861 11050
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
imp 11048 11055
imp 11056 89
* 1300 798
s 11058
= 7 11059
imp 11060 89
all 11061
imp 11062 89
* 1 11059
+ 11064 5
= 861 11065
imp 11066 89
all 11067
imp 11068 89
imp 11069 89
imp 11063 11070
imp 11071 89
imp 11072 89
imp 11057 11073
imp 11074 89
imp 11075 89
imp 11042 11076
imp 11077 89
imp 11078 10904
imp 10853 11079
imp 10295 11080
all 11081
all 11082
imp 3025 9685
imp 9208 11084
imp 10380 11085
all 11086
all 11087
all 11088
imp 4884 9794
imp 878 11090
imp 10390 11091
all 11092
all 11093
all 11094
all 11095
= 2050 943
imp 11097 89
all 11098
imp 11099 89
imp 11100 89
imp 941 11101
imp 11102 89
= 2050 958
imp 11104 89
all 11105
imp 11106 89
imp 11107 89
imp 956 11108
imp 11109 89
= 2050 973
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
imp 971 11115
imp 11116 89
imp 11117 89
imp 11110 11118
imp 11119 89
imp 11120 89
imp 11103 11121
imp 11122 89
imp 11123 9880
imp 878 11124
imp 10408 11125
all 11126
all 11127
all 11128
all 11129
all 11130
imp 986 9940
imp 878 11132
imp 10538 11133
all 11134
all 11135
all 11136
all 11137
all 11138
all 11139
= 7985 888
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
imp 886 11145
imp 11146 89
= 7985 905
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
imp 903 11152
imp 11153 89
= 7985 922
imp 11155 89
all 11156
imp 11157 89
imp 11158 89
imp 920 11159
imp 11160 89
imp 11161 89
imp 11154 11162
imp 11163 89
imp 11164 89
imp 11147 11165
imp 11166 89
imp 986 11167
imp 878 11168
imp 10558 11169
all 11170
all 11171
all 11172
all 11173
all 11174
all 11175
all 11176
spec 1009 861 3570
spec 11177 798 11178
spec 11140 519 11179
spec 11131 512 11180
spec 11096 364 11181
spec 11089 112 11182
spec 11083 17 11183
spec 11027 5 11184
spec 10972 1 11185
mp 10099 11186 3570
mp 2974 11187 3570
mp 3266 11188 3570
mp 3025 10918 11189
mp 3198 10728 11190
mp 3300 3570 11191
intro 11192
mp 6914 10091 11193
intro 11194
dne 11195
intro 11196
intro 11197
gen 11198
gen 11199
gen 11200
gen 11201
intro 11202
intro 11203
intro 11204
intro 11205
gen 11206
gen 11207
gen 11208
gen 11209
gen 11210
gen 11211
gen 11212
gen 11213
mp 3318 3570 11214
= 112 519
imp 11216 89
= 128 690
imp 11218 89
all 11219
imp 11220 89
imp 7251 1107
imp 7379 11222
all 11223
all 11224
imp 7394 7210
imp 7538 11226
all 11227
all 11228
= 10104 739
imp 11230 89
all 11231
imp 11232 89
imp 4083 2477
imp 11234 89
imp 11235 89
all 11236
imp 11237 89
imp 6932 11238
imp 6934 11239
all 11240
imp 6966 7146
imp 11242 89
imp 11243 89
all 11244
imp 11245 89
imp 6966 2586
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
imp 11246 11252
imp 11253 89
imp 11254 89
all 11255
imp 11256 89
imp 6934 11257
imp 6962 11258
all 11259
all 11260
imp 11261 89
imp 11241 11262
imp 11263 89
imp 11264 89
imp 10110 11265
imp 11266 89
imp 10159 11267
imp 11233 11268
imp 11229 11269
imp 7553 7251
imp 7627 11271
all 11272
all 11273
= 6915 798
imp 11275 89
all 11276
imp 11277 89
imp 1724 3068
imp 11279 89
imp 11280 89
all 11281
imp 11282 89
imp 1660 11283
imp 7029 11284
all 11285
imp 10212 7302
imp 11287 89
imp 11288 89
all 11289
imp 11290 89
imp 10212 3177
imp 11292 89
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
imp 11291 11297
imp 11298 89
imp 11299 89
all 11300
imp 11301 89
imp 1663 11302
imp 7044 11303
all 11304
all 11305
imp 11306 89
imp 11286 11307
imp 11308 89
imp 11309 89
imp 10200 11310
imp 11311 89
imp 10253 11312
imp 11278 11313
imp 11274 11314
all 11315
= 169 7643
imp 11317 89
all 11318
imp 11319 89
imp 7642 7394
imp 11320 11321
all 11322
all 11323
= 10066 861
imp 11325 89
all 11326
imp 11327 89
imp 6966 4927
imp 11329 89
imp 11330 89
all 11331
imp 11332 89
imp 1660 11333
imp 1663 11334
all 11335
imp 10311 4988
imp 11337 89
imp 11338 89
all 11339
imp 11340 89
imp 10311 5036
imp 11342 89
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
imp 11341 11347
imp 11348 89
imp 11349 89
all 11350
imp 11351 89
imp 1663 11352
imp 1720 11353
all 11354
all 11355
imp 11356 89
imp 11336 11357
imp 11358 89
imp 11359 89
imp 1662 11360
imp 11361 89
imp 10337 11362
imp 11328 11363
imp 11324 11364
all 11365
all 11366
= 169 7906
imp 11368 89
all 11369
imp 11370 89
imp 7905 7553
imp 11371 11372
all 11373
all 11374
= 128 1098
imp 11376 89
all 11377
imp 11378 89
imp 8100 6449
imp 11379 11380
imp 11375 11381
all 11382
all 11383
all 11384
imp 8166 7642
imp 854 11386
all 11387
all 11388
imp 8358 7840
imp 1391 11390
imp 11389 11391
all 11392
all 11393
all 11394
all 11395
= 5134 741
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
imp 738 11401
imp 11402 89
imp 8415 11403
imp 854 11404
all 11405
all 11406
= 5134 1853
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
imp 1852 11412
imp 11413 89
= 5134 1865
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
imp 1864 11419
imp 11420 89
= 5134 1877
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
imp 1876 11426
imp 11427 89
imp 11428 89
imp 11421 11429
imp 11430 89
imp 11431 89
imp 11414 11432
imp 11433 89
imp 11434 89
imp 1667 11435
imp 11436 89
imp 11437 89
all 11438
imp 11439 89
imp 1660 11440
imp 1663 11441
all 11442
= 7985 1904
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
imp 1903 11448
imp 11449 89
= 7985 1550
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
imp 1548 11455
imp 11456 89
= 7985 1565
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
imp 1563 11462
imp 11463 89
imp 11464 89
imp 11457 11465
imp 11466 89
imp 11467 89
imp 11450 11468
imp 11469 89
imp 11470 89
imp 1724 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
= 7985 1535
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
imp 1533 11481
imp 11482 89
= 7985 1924
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
imp 1923 11488
imp 11489 89
= 7985 1936
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
imp 1935 11495
imp 11496 89
imp 11497 89
imp 11490 11498
imp 11499 89
imp 11500 89
imp 11483 11501
imp 11502 89
imp 11503 89
imp 1724 11504
imp 11505 89
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
imp 11476 11510
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
imp 1663 11515
imp 1720 11516
all 11517
all 11518
imp 11519 89
imp 11443 11520
imp 11521 89
imp 11522 89
imp 1662 11523
imp 11524 89
imp 8599 11525
imp 1391 11526
imp 11407 11527
all 11528
all 11529
all 11530
all 11531
all 11532
spec 10547 739 10688
spec 11533 690 11534
spec 11396 519 11535
spec 11385 112 11536
spec 11367 17 11537
spec 11316 5 11538
spec 11270 1 11539
mp 11225 11540 3570
spec 10710 519 10723
mp 10700 11542 10725
mp 3330 11543 3570
mp 11221 11541 11544
= 1019 739
imp 11546 89
all 11547
imp 11548 89
imp 11549 10790
= 1265 798
imp 11551 89
all 11552
imp 11553 89
imp 11554 10847
all 11555
= 1726 861
imp 11557 89
all 11558
imp 11559 89
imp 11560 10905
all 11561
all 11562
= 562 1098
imp 11564 89
all 11565
imp 11566 89
imp 11567 10909
all 11568
all 11569
all 11570
spec 11571 112 3570
spec 11563 17 11572
spec 11556 5 11573
spec 11550 1 11574
mp 3330 11575 3570
* 10734 798
s 11577
= 562 11578
imp 11579 89
all 11580
imp 11581 89
* 1 11578
+ 11583 127
= 861 11584
imp 11585 89
all 11586
imp 11587 89
imp 11588 89
imp 11582 11589
imp 11590 89
* 10751 798
s 11592
= 665 11593
imp 11594 89
all 11595
imp 11596 89
* 1 11593
+ 11598 112
= 861 11599
imp 11600 89
all 11601
imp 11602 89
imp 11603 89
imp 11597 11604
imp 11605 89
* 10768 798
s 11607
= 7 11608
imp 11609 89
all 11610
imp 11611 89
* 1 11608
+ 11613 5
= 861 11614
imp 11615 89
all 11616
imp 11617 89
imp 11618 89
imp 11612 11619
imp 11620 89
imp 11621 89
imp 11606 11622
imp 11623 89
imp 11624 89
imp 11591 11625
imp 11626 89
imp 11627 10789
imp 11549 11628
imp 11229 11629
* 1021 861
s 11631
= 1019 11632
imp 11633 89
all 11634
imp 11635 89
* 1 11632
+ 11637 364
= 1098 11638
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
imp 11636 11643
imp 11644 89
* 1038 861
s 11646
= 169 11647
imp 11648 89
all 11649
imp 11650 89
* 1 11647
+ 11652 17
= 1098 11653
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
imp 11651 11658
imp 11659 89
* 1055 861
s 11661
= 7 11662
imp 11663 89
all 11664
imp 11665 89
* 1 11662
+ 11667 5
= 1098 11668
imp 11669 89
all 11670
imp 11671 89
imp 11672 89
imp 11666 11673
imp 11674 89
imp 11675 89
imp 11660 11676
imp 11677 89
imp 11678 89
imp 11645 11679
imp 11680 89
imp 11681 10846
imp 11554 11682
imp 11274 11683
all 11684
* 1266 1098
s 11686
= 665 11687
imp 11688 89
all 11689
imp 11690 89
* 1 11687
+ 11692 112
= 1733 11693
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
imp 11691 11698
imp 11699 89
* 1283 1098
s 11701
= 169 11702
imp 11703 89
all 11704
imp 11705 89
* 1 11702
+ 11707 17
= 1733 11708
imp 11709 89
all 11710
imp 11711 89
imp 11712 89
imp 11706 11713
imp 11714 89
* 1300 1098
s 11716
= 7 11717
imp 11718 89
all 11719
imp 11720 89
* 1 11717
+ 11722 5
= 1733 11723
imp 11724 89
all 11725
imp 11726 89
imp 11727 89
imp 11721 11728
imp 11729 89
imp 11730 89
imp 11715 11731
imp 11732 89
imp 11733 89
imp 11700 11734
imp 11735 89
imp 11736 10904
imp 11560 11737
imp 11324 11738
all 11739
all 11740
imp 6277 9685
imp 11567 11742
imp 11375 11743
all 11744
all 11745
all 11746
imp 9259 9794
imp 878 11748
imp 11389 11749
all 11750
all 11751
all 11752
all 11753
= 3083 943
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
imp 941 11759
imp 11760 89
= 3083 958
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
imp 956 11766
imp 11767 89
= 3083 973
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
imp 971 11773
imp 11774 89
imp 11775 89
imp 11768 11776
imp 11777 89
imp 11778 89
imp 11761 11779
imp 11780 89
imp 11781 9880
imp 878 11782
imp 11407 11783
all 11784
all 11785
all 11786
all 11787
all 11788
spec 11140 739 11179
spec 11789 690 11790
spec 11754 519 11791
spec 11747 112 11792
spec 11741 17 11793
spec 11685 5 11794
spec 11630 1 11795
mp 11225 11796 3570
mp 3330 11797 3570
mp 1179 11798 3570
mp 3025 11576 11799
mp 3198 11545 11800
intro 11801
= 127 1
imp 11803 89
imp 11804 6922
imp 10708 11805
spec 210 112 3570
spec 11806 519 11807
= 1019 6
imp 11809 89
all 11810
imp 11811 89
imp 11812 10708
spec 306 112 3570
spec 11813 519 11814
mp 3514 11815 3570
mp 11221 11808 11816
mp 11217 11817 3570
mp 3330 11802 11818
mp 2165 3570 11819
intro 11820
s 1011
* 11822 739
s 11823
= 665 11824
imp 11825 89
all 11826
imp 11827 89
* 1 11824
+ 11829 112
= 798 11830
imp 11831 89
all 11832
imp 11833 89
imp 11834 89
imp 11828 11835
imp 11836 89
+ 1011 51
s 11838
* 11839 739
s 11840
= 169 11841
imp 11842 89
all 11843
imp 11844 89
* 1 11841
+ 11846 17
= 798 11847
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
imp 11845 11852
imp 11853 89
+ 1011 848
s 11855
* 11856 739
s 11857
= 7 11858
imp 11859 89
all 11860
imp 11861 89
* 1 11858
+ 11863 5
= 798 11864
imp 11865 89
all 11866
imp 11867 89
imp 11868 89
imp 11862 11869
imp 11870 89
imp 11871 89
imp 11854 11872
imp 11873 89
imp 11874 89
imp 11837 11875
imp 11876 89
= 17 512
= 5 364
= 1 127
imp 11880 89
imp 11879 11881
imp 11882 89
imp 11883 89
imp 11878 11884
imp 11885 89
= 1 5
refl 1
law 11888
subst 11887 1 127 3570 11889
imp 6932 7029
= 5 0
= 3721 1759
imp 11893 89
all 11894
imp 11895 89
+ 1764 690
= 1733 11897
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
imp 11896 11902
imp 11903 89
imp 11904 89
imp 2458 11905
imp 11906 89
imp 11907 89
imp 2446 11908
imp 11909 89
imp 11910 89
imp 4083 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
imp 11892 11916
imp 6934 11917
all 11918
= 17 193
= 4690 2518
imp 11921 89
all 11922
imp 11923 89
+ 2523 798
= 2492 11925
imp 11926 89
all 11927
imp 11928 89
imp 11929 89
imp 11924 11930
imp 11931 89
imp 11932 89
imp 2567 11933
imp 11934 89
imp 11935 89
imp 2555 11936
imp 11937 89
imp 11938 89
imp 6966 11939
imp 11940 89
imp 11941 89
all 11942
imp 11943 89
imp 11944 89
imp 11246 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 11920 11950
imp 6962 11951
all 11952
all 11953
imp 11954 89
imp 11919 11955
imp 11956 89
imp 11957 89
imp 11891 11958
imp 11959 89
= 1 17
refl 5
law 11962
subst 11961 5 364 3570 11963
= 364 1264
imp 191 11965
= 519 0
imp 11967 11916
imp 194 11968
all 11969
= 17 6
= 690 193
= 1019 2487
imp 11973 89
all 11974
imp 11975 89
+ 2493 364
= 2492 11977
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
imp 11976 11982
imp 11983 89
imp 11984 2535
imp 11985 89
imp 11986 89
imp 6966 11987
imp 11988 89
imp 11989 89
all 11990
imp 11991 89
imp 11992 11945
imp 11993 89
imp 11994 89
all 11995
imp 11996 89
imp 11972 11997
imp 11971 11998
all 11999
all 12000
imp 12001 89
imp 11970 12002
imp 12003 89
imp 12004 89
imp 11966 12005
imp 12006 89
= 1 112
refl 17
law 12009
subst 12008 17 512 3570 12010
imp 11967 11965
imp 423 11911
imp 12013 89
imp 12014 89
all 12015
imp 12016 89
imp 11967 12017
imp 11972 12018
all 12019
= 739 6
= 6746 2487
imp 12022 89
all 12023
imp 12024 89
+ 2493 1098
= 2492 12026
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
imp 12025 12031
imp 12032 89
imp 12033 2535
imp 12034 89
imp 12035 89
imp 1395 12036
imp 12037 89
imp 12038 89
all 12039
imp 12040 89
imp 1395 11939
imp 12042 89
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
imp 12041 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
imp 11972 12052
imp 12021 12053
all 12054
all 12055
imp 12056 89
imp 12020 12057
imp 12058 89
imp 12059 89
imp 12012 12060
imp 12061 89
refl 112
law 12063
subst 11880 112 519 3570 12064
subst 12062 519 112 12065 3570
subst 12007 512 17 12011 12066
subst 11960 364 5 11964 12067
subst 11267 127 1 11890 12068
intro 12069
mp 11880 3570 3570
intro 12071
intro 12072
mp 11882 3570 12073
intro 12074
dne 12075
mp 11880 12070 12076
intro 12077
mp 11879 3570 3570
intro 12079
intro 12080
mp 11882 3570 12081
intro 12082
dne 12083
mp 11879 12078 12084
intro 12085
mp 11883 3570 3570
intro 12087
intro 12088
mp 11885 3570 12089
intro 12090
dne 12091
mp 11883 12086 12092
intro 12093
mp 11878 3570 3570
intro 12095
intro 12096
mp 11885 3570 12097
intro 12098
dne 12099
mp 11878 12094 12100
intro 12101
= 1726 11824
imp 12103 89
all 12104
imp 12105 89
+ 11829 519
= 798 12107
imp 12108 89
all 12109
imp 12110 89
imp 12111 89
imp 12106 12112
imp 12113 89
= 1265 11841
imp 12115 89
all 12116
imp 12117 89
+ 11846 512
= 798 12119
imp 12120 89
all 12121
imp 12122 89
imp 12123 89
imp 12118 12124
imp 12125 89
= 1019 11858
imp 12127 89
all 12128
imp 12129 89
+ 11863 364
= 798 12131
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
imp 12130 12136
imp 12137 89
imp 12138 89
imp 12126 12139
imp 12140 89
imp 12141 89
imp 12114 12142
imp 12143 89
s 7211
* 12145 798
s 12146
= 562 12147
imp 12148 89
all 12149
imp 12150 89
* 1 12147
+ 12152 127
= 861 12153
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
imp 12151 12158
imp 12159 89
+ 7211 51
s 12161
* 12162 798
s 12163
= 665 12164
imp 12165 89
all 12166
imp 12167 89
* 1 12164
+ 12169 112
= 861 12170
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
imp 12168 12175
imp 12176 89
+ 7211 848
s 12178
* 12179 798
s 12180
= 169 12181
imp 12182 89
all 12183
imp 12184 89
* 1 12181
+ 12186 17
= 861 12187
imp 12188 89
all 12189
imp 12190 89
imp 12191 89
imp 12185 12192
imp 12193 89
imp 12194 89
imp 12177 12195
imp 12196 89
imp 12197 89
imp 12160 12198
imp 12199 89
= 3721 12147
imp 12201 89
all 12202
imp 12203 89
+ 12152 690
= 861 12205
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
imp 12204 12210
imp 12211 89
= 1726 12164
imp 12213 89
all 12214
imp 12215 89
+ 12169 519
= 861 12217
imp 12218 89
all 12219
imp 12220 89
imp 12221 89
imp 12216 12222
imp 12223 89
= 7 12181
imp 12225 89
all 12226
imp 12227 89
+ 12186 5
= 861 12229
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
imp 12228 12234
imp 12235 89
imp 12236 89
imp 12224 12237
imp 12238 89
imp 12239 89
imp 12212 12240
imp 12241 89
imp 11878 187
imp 12243 89
imp 12244 89
imp 11216 12245
imp 12246 89
imp 12242 12247
imp 12200 12248
s 7252
* 12250 861
s 12251
= 1019 12252
imp 12253 89
all 12254
imp 12255 89
* 1 12252
+ 12257 364
= 1098 12258
imp 12259 89
all 12260
imp 12261 89
imp 12262 89
imp 12256 12263
imp 12264 89
+ 7252 51
s 12266
* 12267 861
s 12268
= 562 12269
imp 12270 89
all 12271
imp 12272 89
* 1 12269
+ 12274 127
= 1098 12275
imp 12276 89
all 12277
imp 12278 89
imp 12279 89
imp 12273 12280
imp 12281 89
+ 7252 848
s 12283
* 12284 861
s 12285
= 665 12286
imp 12287 89
all 12288
imp 12289 89
* 1 12286
+ 12291 112
= 1098 12292
imp 12293 89
all 12294
imp 12295 89
imp 12296 89
imp 12290 12297
imp 12298 89
imp 12299 89
imp 12282 12300
imp 12301 89
imp 12302 89
imp 12265 12303
imp 12304 89
= 4574 12252
imp 12306 89
all 12307
imp 12308 89
+ 12257 739
= 1098 12310
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
imp 12309 12315
imp 12316 89
= 169 12269
imp 12318 89
all 12319
imp 12320 89
+ 12274 17
= 1098 12322
imp 12323 89
all 12324
imp 12325 89
imp 12326 89
imp 12321 12327
imp 12328 89
= 7 12286
imp 12330 89
all 12331
imp 12332 89
+ 12291 5
= 1098 12334
imp 12335 89
all 12336
imp 12337 89
imp 12338 89
imp 12333 12339
imp 12340 89
imp 12341 89
imp 12329 12342
imp 12343 89
imp 12344 89
imp 12317 12345
imp 12346 89
= 127 690
= 112 5
= 17 1
imp 12350 89
imp 12349 12351
imp 12352 89
imp 12353 89
imp 12348 12354
imp 12355 89
imp 12347 12356
imp 12305 12357
all 12358
s 7395
* 12360 1098
s 12361
= 1265 12362
imp 12363 89
all 12364
imp 12365 89
* 1 12362
+ 12367 512
= 1733 12368
imp 12369 89
all 12370
imp 12371 89
imp 12372 89
imp 12366 12373
imp 12374 89
+ 7395 51
s 12376
* 12377 1098
s 12378
= 1019 12379
imp 12380 89
all 12381
imp 12382 89
* 1 12379
+ 12384 364
= 1733 12385
imp 12386 89
all 12387
imp 12388 89
imp 12389 89
imp 12383 12390
imp 12391 89
+ 7395 848
s 12393
* 12394 1098
s 12395
= 562 12396
imp 12397 89
all 12398
imp 12399 89
* 1 12396
+ 12401 127
= 1733 12402
imp 12403 89
all 12404
imp 12405 89
imp 12406 89
imp 12400 12407
imp 12408 89
imp 12409 89
imp 12392 12410
imp 12411 89
imp 12412 89
imp 12375 12413
imp 12414 89
= 665 12362
imp 12416 89
all 12417
imp 12418 89
+ 12367 112
= 1733 12420
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
imp 12419 12425
imp 12426 89
= 169 12379
imp 12428 89
all 12429
imp 12430 89
+ 12384 17
= 1733 12432
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
imp 12431 12437
imp 12438 89
= 7 12396
imp 12440 89
all 12441
imp 12442 89
+ 12401 5
= 1733 12444
imp 12445 89
all 12446
imp 12447 89
imp 12448 89
imp 12443 12449
imp 12450 89
imp 12451 89
imp 12439 12452
imp 12453 89
imp 12454 89
imp 12427 12455
imp 12456 89
imp 12457 1372
imp 12415 12458
all 12459
all 12460
s 7554
* 12462 1733
s 12463
= 1726 12464
imp 12465 89
all 12466
imp 12467 89
* 1 12464
+ 12469 519
= 2050 12470
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
imp 12468 12475
imp 12476 89
+ 7554 51
s 12478
* 12479 1733
s 12480
= 1265 12481
imp 12482 89
all 12483
imp 12484 89
* 1 12481
+ 12486 512
= 2050 12487
imp 12488 89
all 12489
imp 12490 89
imp 12491 89
imp 12485 12492
imp 12493 89
+ 7554 848
s 12495
* 12496 1733
s 12497
= 562 12498
imp 12499 89
all 12500
imp 12501 89
* 1 12498
+ 12503 127
= 2050 12504
imp 12505 89
all 12506
imp 12507 89
imp 12508 89
imp 12502 12509
imp 12510 89
imp 12511 89
imp 12494 12512
imp 12513 89
imp 12514 89
imp 12477 12515
imp 12516 89
= 665 12464
imp 12518 89
all 12519
imp 12520 89
+ 12469 112
= 2050 12522
imp 12523 89
all 12524
imp 12525 89
imp 12526 89
imp 12521 12527
imp 12528 89
= 169 12481
imp 12530 89
all 12531
imp 12532 89
+ 12486 17
= 2050 12534
imp 12535 89
all 12536
imp 12537 89
imp 12538 89
imp 12533 12539
imp 12540 89
= 7 12498
imp 12542 89
all 12543
imp 12544 89
+ 12503 5
= 2050 12546
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
imp 12545 12551
imp 12552 89
imp 12553 89
imp 12541 12554
imp 12555 89
imp 12556 89
imp 12529 12557
imp 12558 89
= 512 17
= 364 5
imp 12561 1367
imp 12562 89
imp 12563 89
imp 12560 12564
imp 12565 89
imp 12559 12566
imp 12517 12567
all 12568
all 12569
all 12570
s 7643
* 12572 2050
s 12573
= 3721 12574
imp 12575 89
all 12576
imp 12577 89
* 1 12574
+ 12579 690
= 2492 12580
imp 12581 89
all 12582
imp 12583 89
imp 12584 89
imp 12578 12585
imp 12586 89
+ 7643 51
s 12588
* 12589 2050
s 12590
= 1019 12591
imp 12592 89
all 12593
imp 12594 89
* 1 12591
+ 12596 364
= 2492 12597
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
imp 12595 12602
imp 12603 89
+ 7643 848
s 12605
* 12606 2050
s 12607
= 562 12608
imp 12609 89
all 12610
imp 12611 89
* 1 12608
+ 12613 127
= 2492 12614
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
imp 12612 12619
imp 12620 89
imp 12621 89
imp 12604 12622
imp 12623 89
imp 12624 89
imp 12587 12625
imp 12626 89
= 665 12574
imp 12628 89
all 12629
imp 12630 89
+ 12579 112
= 2492 12632
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
imp 12631 12637
imp 12638 89
= 169 12591
imp 12640 89
all 12641
imp 12642 89
+ 12596 17
= 2492 12644
imp 12645 89
all 12646
imp 12647 89
imp 12648 89
imp 12643 12649
imp 12650 89
= 7 12608
imp 12652 89
all 12653
imp 12654 89
+ 12613 5
= 2492 12656
imp 12657 89
all 12658
imp 12659 89
imp 12660 89
imp 12655 12661
imp 12662 89
imp 12663 89
imp 12651 12664
imp 12665 89
imp 12666 89
imp 12639 12667
imp 12668 89
= 519 17
imp 12670 1370
imp 12671 89
imp 12669 12672
imp 12627 12673
all 12674
all 12675
all 12676
all 12677
s 7906
* 12679 2492
s 12680
= 1265 12681
imp 12682 89
all 12683
imp 12684 89
* 1 12681
+ 12686 512
= 3083 12687
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
imp 12685 12692
imp 12693 89
+ 7906 51
s 12695
* 12696 2492
s 12697
= 1019 12698
imp 12699 89
all 12700
imp 12701 89
* 1 12698
+ 12703 364
= 3083 12704
imp 12705 89
all 12706
imp 12707 89
imp 12708 89
imp 12702 12709
imp 12710 89
+ 7906 848
s 12712
* 12713 2492
s 12714
= 562 12715
imp 12716 89
all 12717
imp 12718 89
* 1 12715
+ 12720 127
= 3083 12721
imp 12722 89
all 12723
imp 12724 89
imp 12725 89
imp 12719 12726
imp 12727 89
imp 12728 89
imp 12711 12729
imp 12730 89
imp 12731 89
imp 12694 12732
imp 12733 89
= 665 12681
imp 12735 89
all 12736
imp 12737 89
+ 12686 112
= 3083 12739
imp 12740 89
all 12741
imp 12742 89
imp 12743 89
imp 12738 12744
imp 12745 89
= 169 12698
imp 12747 89
all 12748
imp 12749 89
+ 12703 17
= 3083 12751
imp 12752 89
all 12753
imp 12754 89
imp 12755 89
imp 12750 12756
imp 12757 89
= 7 12715
imp 12759 89
all 12760
imp 12761 89
+ 12720 5
= 3083 12763
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
imp 12762 12768
imp 12769 89
imp 12770 89
imp 12758 12771
imp 12772 89
imp 12773 89
imp 12746 12774
imp 12775 89
imp 12776 1372
imp 12734 12777
all 12778
all 12779
all 12780
all 12781
all 12782
* 1266 3083
s 12784
= 1265 12785
imp 12786 89
all 12787
imp 12788 89
* 1 12785
+ 12790 512
= 4942 12791
imp 12792 89
all 12793
imp 12794 89
imp 12795 89
imp 12789 12796
imp 12797 89
* 1283 3083
s 12799
= 1019 12800
imp 12801 89
all 12802
imp 12803 89
* 1 12800
+ 12805 364
= 4942 12806
imp 12807 89
all 12808
imp 12809 89
imp 12810 89
imp 12804 12811
imp 12812 89
* 1300 3083
s 12814
= 562 12815
imp 12816 89
all 12817
imp 12818 89
* 1 12815
+ 12820 127
= 4942 12821
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
imp 12819 12826
imp 12827 89
imp 12828 89
imp 12813 12829
imp 12830 89
imp 12831 89
imp 12798 12832
imp 12833 89
= 665 12785
imp 12835 89
all 12836
imp 12837 89
+ 12790 112
= 4942 12839
imp 12840 89
all 12841
imp 12842 89
imp 12843 89
imp 12838 12844
imp 12845 89
= 169 12800
imp 12847 89
all 12848
imp 12849 89
+ 12805 17
= 4942 12851
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
imp 12850 12856
imp 12857 89
= 7 12815
imp 12859 89
all 12860
imp 12861 89
+ 12820 5
= 4942 12863
imp 12864 89
all 12865
imp 12866 89
imp 12867 89
imp 12862 12868
imp 12869 89
imp 12870 89
imp 12858 12871
imp 12872 89
imp 12873 89
imp 12846 12874
imp 12875 89
imp 12876 1372
imp 12834 12877
all 12878
all 12879
all 12880
all 12881
all 12882
all 12883
= 5134 1274
imp 12885 89
all 12886
imp 12887 89
imp 12888 89
imp 1272 12889
imp 12890 89
= 5134 1291
imp 12892 89
all 12893
imp 12894 89
imp 12895 89
imp 1289 12896
imp 12897 89
= 5134 1308
imp 12899 89
all 12900
imp 12901 89
imp 12902 89
imp 1306 12903
imp 12904 89
imp 12905 89
imp 12898 12906
imp 12907 89
imp 12908 89
imp 12891 12909
imp 12910 89
= 5134 1326
imp 12912 89
all 12913
imp 12914 89
imp 12915 89
imp 1325 12916
imp 12917 89
= 5134 1338
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
imp 1337 12923
imp 12924 89
= 5134 1350
imp 12926 89
all 12927
imp 12928 89
imp 12929 89
imp 1349 12930
imp 12931 89
imp 12932 89
imp 12925 12933
imp 12934 89
imp 12935 89
imp 12918 12936
imp 12937 89
imp 12938 1372
imp 12911 12939
all 12940
all 12941
all 12942
all 12943
all 12944
all 12945
all 12946
spec 1382 739 3570
spec 12947 690 12948
spec 12884 519 12949
spec 12783 17 12950
spec 12678 5 12951
spec 12571 1 12952
spec 12461 512 12953
spec 12359 364 12954
spec 12249 127 12955
mp 11877 12956 3570
mp 12144 12957 3570
mp 11886 12102 12958
intro 12959
subst 1578 112 519 3570 3570
mp 11877 12960 12961
mp 2165 3570 12962
intro 12963
mp 11217 11821 12964
intro 12965
dne 12966
intro 12967
intro 12968
gen 12969
gen 12970
gen 12971
gen 12972
intro 12973
intro 12974
intro 12975
intro 12976
gen 12977
gen 12978
gen 12979
gen 12980
gen 12981
gen 12982
gen 12983
gen 12984
mp 3531 11215 12985
intro 12986
mp 3534 6913 12987
intro 12988
mp 3537 5347 12989
intro 12990
mp 3540 4222 12991
intro 12992
intro 12993
= 1733 943
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
imp 941 12999
imp 13000 89
= 1733 958
imp 13002 89
all 13003
imp 13004 89
imp 13005 89
imp 956 13006
imp 13007 89
= 1733 973
imp 13009 89
all 13010
imp 13011 89
imp 13012 89
imp 971 13013
imp 13014 89
imp 13015 89
imp 13008 13016
imp 13017 89
imp 13018 89
imp 13001 13019
imp 13020 89
= 2492 1853
imp 13022 89
all 13023
imp 13024 89
imp 13025 89
imp 1852 13026
imp 13027 89
= 2492 1865
imp 13029 89
all 13030
imp 13031 89
imp 13032 89
imp 1864 13033
imp 13034 89
= 2492 1877
imp 13036 89
all 13037
imp 13038 89
imp 13039 89
imp 1876 13040
imp 13041 89
imp 13042 89
imp 13035 13043
imp 13044 89
imp 13045 89
imp 13028 13046
imp 13047 89
imp 13048 89
imp 1667 13049
imp 13050 89
imp 13051 89
all 13052
imp 13053 89
imp 1660 13054
imp 1663 13055
all 13056
= 4942 1904
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
imp 1903 13062
imp 13063 89
= 4942 1550
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
imp 1548 13069
imp 13070 89
= 4942 1565
imp 13072 89
all 13073
imp 13074 89
imp 13075 89
imp 1563 13076
imp 13077 89
imp 13078 89
imp 13071 13079
imp 13080 89
imp 13081 89
imp 13064 13082
imp 13083 89
imp 13084 89
imp 1724 13085
imp 13086 89
imp 13087 89
all 13088
imp 13089 89
= 4942 1535
imp 13091 89
all 13092
imp 13093 89
imp 13094 89
imp 1533 13095
imp 13096 89
= 4942 1924
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
imp 1923 13102
imp 13103 89
= 4942 1936
imp 13105 89
all 13106
imp 13107 89
imp 13108 89
imp 1935 13109
imp 13110 89
imp 13111 89
imp 13104 13112
imp 13113 89
imp 13114 89
imp 13097 13115
imp 13116 89
imp 13117 89
imp 1724 13118
imp 13119 89
imp 13120 89
all 13121
imp 13122 89
imp 13123 89
imp 13090 13124
imp 13125 89
imp 13126 89
all 13127
imp 13128 89
imp 1663 13129
imp 1720 13130
all 13131
all 13132
imp 13133 89
imp 13057 13134
imp 13135 89
imp 13136 89
imp 1662 13137
imp 13138 89
imp 13021 13139
imp 567 13140
all 13141
all 13142
all 13143
all 13144
= 739 2739
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
imp 2738 13150
imp 13151 89
= 739 2881
imp 13153 89
all 13154
imp 13155 89
imp 13156 89
imp 2880 13157
imp 13158 89
= 665 2650
imp 13160 89
all 13161
imp 13162 89
+ 2655 112
= 739 13164
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
imp 13163 13169
imp 13170 89
imp 13171 89
imp 13159 13172
imp 13173 89
imp 13174 89
imp 13152 13175
imp 13176 89
imp 13177 89
imp 13145 13178
imp 13179 89
imp 13180 89
all 13181
imp 13182 89
imp 13183 89
all 13184
imp 13185 89
spec 2679 512 3570
imp 567 3199
all 13188
all 13189
all 13190
all 13191
imp 13192 1510
imp 13193 89
imp 13194 89
all 13195
imp 13196 89
spec 13184 364 3570
imp 3514 2608
all 13199
all 13200
all 13201
all 13202
imp 986 89
imp 13203 13204
imp 13205 89
spec 13195 112 3570
= 1019 798
imp 13208 89
all 13209
imp 13210 89
* 10734 861
s 13212
= 562 13213
imp 13214 89
all 13215
imp 13216 89
* 1 13213
+ 13218 127
= 1098 13219
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
imp 13217 13224
imp 13225 89
* 10751 861
s 13227
= 665 13228
imp 13229 89
all 13230
imp 13231 89
* 1 13228
+ 13233 112
= 1098 13234
imp 13235 89
all 13236
imp 13237 89
imp 13238 89
imp 13232 13239
imp 13240 89
* 10768 861
s 13242
= 7 13243
imp 13244 89
all 13245
imp 13246 89
* 1 13243
+ 13248 5
= 1098 13249
imp 13250 89
all 13251
imp 13252 89
imp 13253 89
imp 13247 13254
imp 13255 89
imp 13256 89
imp 13241 13257
imp 13258 89
imp 13259 89
imp 13226 13260
imp 13261 89
imp 4083 3068
imp 13263 89
imp 13264 89
all 13265
imp 13266 89
imp 6932 13267
imp 6934 13268
all 13269
= 3721 3078
imp 13271 89
all 13272
imp 13273 89
+ 3084 690
= 3083 13275
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
imp 13274 13280
imp 13281 89
imp 13282 3126
imp 13283 89
imp 13284 89
imp 6966 13285
imp 13286 89
imp 13287 89
all 13288
imp 13289 89
imp 6966 3177
imp 13291 89
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
imp 13290 13296
imp 13297 89
imp 13298 89
all 13299
imp 13300 89
imp 6934 13301
imp 6962 13302
all 13303
all 13304
imp 13305 89
imp 13270 13306
imp 13307 89
imp 13308 89
imp 10110 13309
imp 13310 89
imp 13262 13311
imp 13211 13312
= 1265 861
imp 13314 89
all 13315
imp 13316 89
* 1021 1098
s 13318
= 1019 13319
imp 13320 89
all 13321
imp 13322 89
* 1 13319
+ 13324 364
= 1733 13325
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
imp 13323 13330
imp 13331 89
* 1038 1098
s 13333
= 169 13334
imp 13335 89
all 13336
imp 13337 89
* 1 13334
+ 13339 17
= 1733 13340
imp 13341 89
all 13342
imp 13343 89
imp 13344 89
imp 13338 13345
imp 13346 89
* 1055 1098
s 13348
= 7 13349
imp 13350 89
all 13351
imp 13352 89
* 1 13349
+ 13354 5
= 1733 13355
imp 13356 89
all 13357
imp 13358 89
imp 13359 89
imp 13353 13360
imp 13361 89
imp 13362 89
imp 13347 13363
imp 13364 89
imp 13365 89
imp 13332 13366
imp 13367 89
imp 1724 4927
imp 13369 89
imp 13370 89
all 13371
imp 13372 89
imp 1660 13373
imp 7029 13374
all 13375
= 4574 4937
imp 13377 89
all 13378
imp 13379 89
+ 4943 739
= 4942 13381
imp 13382 89
all 13383
imp 13384 89
imp 13385 89
imp 13380 13386
imp 13387 89
imp 13388 4985
imp 13389 89
imp 13390 89
imp 10212 13391
imp 13392 89
imp 13393 89
all 13394
imp 13395 89
imp 10212 5036
imp 13397 89
imp 13398 89
all 13399
imp 13400 89
imp 13401 89
imp 13396 13402
imp 13403 89
imp 13404 89
all 13405
imp 13406 89
imp 1663 13407
imp 7044 13408
all 13409
all 13410
imp 13411 89
imp 13376 13412
imp 13413 89
imp 13414 89
imp 10200 13415
imp 13416 89
imp 13368 13417
imp 13317 13418
all 13419
= 1726 1098
imp 13421 89
all 13422
imp 13423 89
* 1266 1733
s 13425
= 665 13426
imp 13427 89
all 13428
imp 13429 89
* 1 13426
+ 13431 112
= 2050 13432
imp 13433 89
all 13434
imp 13435 89
imp 13436 89
imp 13430 13437
imp 13438 89
* 1283 1733
s 13440
= 169 13441
imp 13442 89
all 13443
imp 13444 89
* 1 13441
+ 13446 17
= 2050 13447
imp 13448 89
all 13449
imp 13450 89
imp 13451 89
imp 13445 13452
imp 13453 89
* 1300 1733
s 13455
= 7 13456
imp 13457 89
all 13458
imp 13459 89
* 1 13456
+ 13461 5
= 2050 13462
imp 13463 89
all 13464
imp 13465 89
imp 13466 89
imp 13460 13467
imp 13468 89
imp 13469 89
imp 13454 13470
imp 13471 89
imp 13472 89
imp 13439 13473
imp 13474 89
imp 6966 6320
imp 13476 89
imp 13477 89
all 13478
imp 13479 89
imp 1660 13480
imp 1663 13481
all 13482
imp 10311 6380
imp 13484 89
imp 13485 89
all 13486
imp 13487 89
imp 10311 6428
imp 13489 89
imp 13490 89
all 13491
imp 13492 89
imp 13493 89
imp 13488 13494
imp 13495 89
imp 13496 89
all 13497
imp 13498 89
imp 1663 13499
imp 1720 13500
all 13501
all 13502
imp 13503 89
imp 13483 13504
imp 13505 89
imp 13506 89
imp 1662 13507
imp 13508 89
imp 13475 13509
imp 13424 13510
all 13511
all 13512
= 562 1733
imp 13514 89
all 13515
imp 13516 89
imp 13517 9260
all 13518
all 13519
all 13520
spec 13521 112 3570
spec 13513 17 13522
spec 13420 5 13523
spec 13313 1 13524
= 3721 739
imp 13526 89
all 13527
imp 13528 89
= 1019 4374
imp 13530 89
all 13531
imp 13532 89
= 4574 5
imp 13534 89
all 13535
imp 13536 89
imp 13537 6922
imp 13533 13538
= 1265 17
imp 13540 89
all 13541
imp 13542 89
= 1265 5
imp 13544 89
all 13545
imp 13546 89
imp 108 13547
imp 13543 13548
all 13549
spec 125 222 3570
spec 13550 1725 13551
spec 13539 690 13552
mp 3514 13553 3570
mp 13529 13554 3570
mp 2383 13525 13555
mp 2434 13556 3570
intro 13557
intro 13558
gen 13559
gen 13560
gen 13561
gen 13562
mp 13203 3570 13563
mp 986 13564 3570
intro 13565
mp 13206 13207 13566
intro 13567
mp 13197 13198 13568
intro 13569
mp 13186 13187 13570
intro 13571
intro 13572
intro 13573
intro 13574
gen 13575
gen 13576
gen 13577
gen 13578
gen 13579
gen 13580
gen 13581
mp 2691 12994 13582
intro 13583
imp 1107 807
imp 1015 13585
all 13586
all 13587
= 10104 512
imp 13589 89
all 13590
imp 13591 89
imp 4083 2035
imp 13593 89
imp 13594 89
all 13595
imp 13596 89
imp 6932 13597
imp 6934 13598
all 13599
= 3721 2045
imp 13601 89
all 13602
imp 13603 89
+ 2051 690
= 2050 13605
imp 13606 89
all 13607
imp 13608 89
imp 13609 89
imp 13604 13610
imp 13611 89
imp 13612 2093
imp 13613 89
imp 13614 89
imp 6966 13615
imp 13616 89
imp 13617 89
all 13618
imp 13619 89
imp 6966 2144
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
imp 13625 89
imp 13620 13626
imp 13627 89
imp 13628 89
all 13629
imp 13630 89
imp 6934 13631
imp 6962 13632
all 13633
all 13634
imp 13635 89
imp 13600 13636
imp 13637 89
imp 13638 89
imp 10110 13639
imp 13640 89
imp 4083 2213
imp 13642 89
imp 13643 89
all 13644
imp 13645 89
imp 6932 13646
imp 6934 13647
all 13648
= 3721 1985
imp 13650 89
all 13651
imp 13652 89
+ 1990 690
= 1098 13654
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
imp 13653 13659
imp 13660 89
imp 13661 2266
imp 13662 89
imp 13663 89
imp 6966 13664
imp 13665 89
imp 13666 89
all 13667
imp 13668 89
imp 6966 2317
imp 13670 89
imp 13671 89
all 13672
imp 13673 89
imp 13674 89
imp 13669 13675
imp 13676 89
imp 13677 89
all 13678
imp 13679 89
imp 6934 13680
imp 6962 13681
all 13682
all 13683
imp 13684 89
imp 13649 13685
imp 13686 89
imp 13687 89
imp 10110 13688
imp 13689 89
imp 13641 13690
imp 13592 13691
imp 13588 13692
imp 7210 870
imp 7236 13694
all 13695
all 13696
= 6915 519
imp 13698 89
all 13699
imp 13700 89
imp 1724 2477
imp 13702 89
imp 13703 89
all 13704
imp 13705 89
imp 1660 13706
imp 7029 13707
all 13708
= 4574 2487
imp 13710 89
all 13711
imp 13712 89
+ 2493 739
= 2492 13714
imp 13715 89
all 13716
imp 13717 89
imp 13718 89
imp 13713 13719
imp 13720 89
imp 13721 2535
imp 13722 89
imp 13723 89
imp 10212 13724
imp 13725 89
imp 13726 89
all 13727
imp 13728 89
imp 10212 2586
imp 13730 89
imp 13731 89
all 13732
imp 13733 89
imp 13734 89
imp 13729 13735
imp 13736 89
imp 13737 89
all 13738
imp 13739 89
imp 1663 13740
imp 7044 13741
all 13742
all 13743
imp 13744 89
imp 13709 13745
imp 13746 89
imp 13747 89
imp 10200 13748
imp 13749 89
imp 1724 1711
imp 13751 89
imp 13752 89
all 13753
imp 13754 89
imp 1660 13755
imp 7029 13756
all 13757
= 4574 1728
imp 13759 89
all 13760
imp 13761 89
+ 1734 739
= 1733 13763
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
imp 13762 13768
imp 13769 89
imp 13770 1776
imp 13771 89
imp 13772 89
imp 10212 13773
imp 13774 89
imp 13775 89
all 13776
imp 13777 89
imp 10212 1827
imp 13779 89
imp 13780 89
all 13781
imp 13782 89
imp 13783 89
imp 13778 13784
imp 13785 89
imp 13786 89
all 13787
imp 13788 89
imp 1663 13789
imp 7044 13790
all 13791
all 13792
imp 13793 89
imp 13758 13794
imp 13795 89
imp 13796 89
imp 10200 13797
imp 13798 89
imp 13750 13799
imp 13701 13800
imp 13697 13801
all 13802
= 10066 690
imp 13804 89
all 13805
imp 13806 89
imp 6966 3068
imp 13808 89
imp 13809 89
all 13810
imp 13811 89
imp 1660 13812
imp 1663 13813
all 13814
imp 10311 3129
imp 13816 89
imp 13817 89
all 13818
imp 13819 89
imp 10311 3177
imp 13821 89
imp 13822 89
all 13823
imp 13824 89
imp 13825 89
imp 13820 13826
imp 13827 89
imp 13828 89
all 13829
imp 13830 89
imp 1663 13831
imp 1720 13832
all 13833
all 13834
imp 13835 89
imp 13815 13836
imp 13837 89
imp 13838 89
imp 1662 13839
imp 13840 89
imp 6966 2035
imp 13842 89
imp 13843 89
all 13844
imp 13845 89
imp 1660 13846
imp 1663 13847
all 13848
imp 10311 2096
imp 13850 89
imp 13851 89
all 13852
imp 13853 89
imp 10311 2144
imp 13855 89
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
imp 13854 13860
imp 13861 89
imp 13862 89
all 13863
imp 13864 89
imp 1663 13865
imp 1720 13866
all 13867
all 13868
imp 13869 89
imp 13849 13870
imp 13871 89
imp 13872 89
imp 1662 13873
imp 13874 89
imp 13841 13875
imp 13807 13876
imp 11225 13877
all 13878
all 13879
imp 5057 2607
imp 7579 13881
imp 11229 13882
all 13883
all 13884
all 13885
imp 854 11271
all 13887
all 13888
imp 6449 3198
imp 1391 13890
imp 13889 13891
all 13892
all 13893
all 13894
all 13895
= 2492 741
imp 13897 89
all 13898
imp 13899 89
imp 13900 89
imp 738 13901
imp 13902 89
imp 7642 13903
imp 854 13904
all 13905
all 13906
imp 7840 13139
imp 1391 13908
imp 13907 13909
all 13910
all 13911
all 13912
all 13913
all 13914
imp 7905 748
imp 854 13916
all 13917
all 13918
imp 8100 1971
imp 1391 13920
imp 13919 13921
all 13922
all 13923
all 13924
all 13925
all 13926
all 13927
= 6526 863
imp 13929 89
all 13930
imp 13931 89
imp 13932 89
imp 860 13933
imp 13934 89
imp 13935 748
imp 854 13936
all 13937
all 13938
= 6526 1672
imp 13940 89
all 13941
imp 13942 89
imp 13943 89
imp 1671 13944
imp 13945 89
= 6526 1685
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
imp 1684 13951
imp 13952 89
= 6526 1697
imp 13954 89
all 13955
imp 13956 89
imp 13957 89
imp 1696 13958
imp 13959 89
imp 13960 89
imp 13953 13961
imp 13962 89
imp 13963 89
imp 13946 13964
imp 13965 89
imp 13966 89
imp 1667 13967
imp 13968 89
imp 13969 89
all 13970
imp 13971 89
imp 1660 13972
imp 1663 13973
all 13974
= 8243 1735
imp 13976 89
all 13977
imp 13978 89
imp 13979 89
imp 1732 13980
imp 13981 89
= 8243 1750
imp 13983 89
all 13984
imp 13985 89
imp 13986 89
imp 1748 13987
imp 13988 89
= 8243 1765
imp 13990 89
all 13991
imp 13992 89
imp 13993 89
imp 1763 13994
imp 13995 89
imp 13996 89
imp 13989 13997
imp 13998 89
imp 13999 89
imp 13982 14000
imp 14001 89
imp 14002 89
imp 1724 14003
imp 14004 89
imp 14005 89
all 14006
imp 14007 89
= 8243 1789
imp 14009 89
all 14010
imp 14011 89
imp 14012 89
imp 1788 14013
imp 14014 89
= 8243 1801
imp 14016 89
all 14017
imp 14018 89
imp 14019 89
imp 1800 14020
imp 14021 89
= 8243 1813
imp 14023 89
all 14024
imp 14025 89
imp 14026 89
imp 1812 14027
imp 14028 89
imp 14029 89
imp 14022 14030
imp 14031 89
imp 14032 89
imp 14015 14033
imp 14034 89
imp 14035 89
imp 1724 14036
imp 14037 89
imp 14038 89
all 14039
imp 14040 89
imp 14041 89
imp 14008 14042
imp 14043 89
imp 14044 89
all 14045
imp 14046 89
imp 1663 14047
imp 1720 14048
all 14049
all 14050
imp 14051 89
imp 13975 14052
imp 14053 89
imp 14054 89
imp 1662 14055
imp 14056 89
imp 14057 1971
imp 1391 14058
imp 13939 14059
all 14060
all 14061
all 14062
all 14063
all 14064
all 14065
all 14066
spec 1982 690 3570
spec 14067 519 14068
spec 13928 512 14069
spec 13915 364 14070
spec 13896 127 14071
spec 13886 112 14072
spec 13880 17 14073
spec 13803 5 14074
spec 13693 1 14075
mp 874 14076 3570
spec 10710 127 10723
mp 10700 14078 10725
mp 878 14079 3570
mp 1391 14077 14080
= 1019 512
imp 14082 89
all 14083
imp 14084 89
* 10734 739
s 14086
= 562 14087
imp 14088 89
all 14089
imp 14090 89
* 1 14087
+ 14092 127
= 798 14093
imp 14094 89
all 14095
imp 14096 89
imp 14097 89
imp 14091 14098
imp 14099 89
* 10751 739
s 14101
= 665 14102
imp 14103 89
all 14104
imp 14105 89
* 1 14102
+ 14107 112
= 798 14108
imp 14109 89
all 14110
imp 14111 89
imp 14112 89
imp 14106 14113
imp 14114 89
* 10768 739
s 14116
= 7 14117
imp 14118 89
all 14119
imp 14120 89
* 1 14117
+ 14122 5
= 798 14123
imp 14124 89
all 14125
imp 14126 89
imp 14127 89
imp 14121 14128
imp 14129 89
imp 14130 89
imp 14115 14131
imp 14132 89
imp 14133 89
imp 14100 14134
imp 14135 89
imp 14136 13641
imp 14085 14137
= 1265 519
imp 14139 89
all 14140
imp 14141 89
* 1021 798
s 14143
= 1019 14144
imp 14145 89
all 14146
imp 14147 89
* 1 14144
+ 14149 364
= 861 14150
imp 14151 89
all 14152
imp 14153 89
imp 14154 89
imp 14148 14155
imp 14156 89
* 1038 798
s 14158
= 169 14159
imp 14160 89
all 14161
imp 14162 89
* 1 14159
+ 14164 17
= 861 14165
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
imp 14163 14170
imp 14171 89
* 1055 798
s 14173
= 7 14174
imp 14175 89
all 14176
imp 14177 89
* 1 14174
+ 14179 5
= 861 14180
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
imp 14178 14185
imp 14186 89
imp 14187 89
imp 14172 14188
imp 14189 89
imp 14190 89
imp 14157 14191
imp 14192 89
imp 14193 13750
imp 14142 14194
all 14195
= 1726 690
imp 14197 89
all 14198
imp 14199 89
* 1266 861
s 14201
= 665 14202
imp 14203 89
all 14204
imp 14205 89
* 1 14202
+ 14207 112
= 1098 14208
imp 14209 89
all 14210
imp 14211 89
imp 14212 89
imp 14206 14213
imp 14214 89
* 1283 861
s 14216
= 169 14217
imp 14218 89
all 14219
imp 14220 89
* 1 14217
+ 14222 17
= 1098 14223
imp 14224 89
all 14225
imp 14226 89
imp 14227 89
imp 14221 14228
imp 14229 89
* 1300 861
s 14231
= 7 14232
imp 14233 89
all 14234
imp 14235 89
* 1 14232
+ 14237 5
= 1098 14238
imp 14239 89
all 14240
imp 14241 89
imp 14242 89
imp 14236 14243
imp 14244 89
imp 14245 89
imp 14230 14246
imp 14247 89
imp 14248 89
imp 14215 14249
imp 14250 89
imp 14251 13841
imp 14200 14252
all 14253
all 14254
spec 5062 112 3570
spec 14255 17 14256
spec 14196 5 14257
spec 14138 1 14258
mp 878 14259 3570
* 10734 519
s 14261
= 562 14262
imp 14263 89
all 14264
imp 14265 89
* 1 14262
+ 14267 127
= 690 14268
imp 14269 89
all 14270
imp 14271 89
imp 14272 89
imp 14266 14273
imp 14274 89
* 10751 519
s 14276
= 665 14277
imp 14278 89
all 14279
imp 14280 89
* 1 14277
+ 14282 112
= 690 14283
imp 14284 89
all 14285
imp 14286 89
imp 14287 89
imp 14281 14288
imp 14289 89
* 10768 519
s 14291
= 7 14292
imp 14293 89
all 14294
imp 14295 89
* 1 14292
+ 14297 5
= 690 14298
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
imp 14296 14303
imp 14304 89
imp 14305 89
imp 14290 14306
imp 14307 89
imp 14308 89
imp 14275 14309
imp 14310 89
imp 14311 14136
imp 14085 14312
imp 13588 14313
* 1021 690
s 14315
= 1019 14316
imp 14317 89
all 14318
imp 14319 89
* 1 14316
+ 14321 364
= 739 14322
imp 14323 89
all 14324
imp 14325 89
imp 14326 89
imp 14320 14327
imp 14328 89
* 1038 690
s 14330
= 169 14331
imp 14332 89
all 14333
imp 14334 89
* 1 14331
+ 14336 17
= 739 14337
imp 14338 89
all 14339
imp 14340 89
imp 14341 89
imp 14335 14342
imp 14343 89
* 1055 690
s 14345
= 7 14346
imp 14347 89
all 14348
imp 14349 89
* 1 14346
+ 14351 5
= 739 14352
imp 14353 89
all 14354
imp 14355 89
imp 14356 89
imp 14350 14357
imp 14358 89
imp 14359 89
imp 14344 14360
imp 14361 89
imp 14362 89
imp 14329 14363
imp 14364 89
imp 14365 14193
imp 14142 14366
imp 13697 14367
all 14368
* 1266 739
s 14370
= 665 14371
imp 14372 89
all 14373
imp 14374 89
* 1 14371
+ 14376 112
= 798 14377
imp 14378 89
all 14379
imp 14380 89
imp 14381 89
imp 14375 14382
imp 14383 89
* 1283 739
s 14385
= 169 14386
imp 14387 89
all 14388
imp 14389 89
* 1 14386
+ 14391 17
= 798 14392
imp 14393 89
all 14394
imp 14395 89
imp 14396 89
imp 14390 14397
imp 14398 89
* 1300 739
s 14400
= 7 14401
imp 14402 89
all 14403
imp 14404 89
* 1 14401
+ 14406 5
= 798 14407
imp 14408 89
all 14409
imp 14410 89
imp 14411 89
imp 14405 14412
imp 14413 89
imp 14414 89
imp 14399 14415
imp 14416 89
imp 14417 89
imp 14384 14418
imp 14419 89
imp 14420 14251
imp 14200 14421
imp 11225 14422
all 14423
all 14424
imp 2434 4884
imp 2383 14426
imp 11229 14427
all 14428
all 14429
all 14430
imp 3025 6277
imp 878 14432
imp 13889 14433
all 14434
all 14435
all 14436
all 14437
imp 13021 9259
imp 878 14439
imp 13907 14440
all 14441
all 14442
all 14443
all 14444
all 14445
imp 986 9685
imp 878 14447
imp 13919 14448
all 14449
all 14450
all 14451
all 14452
all 14453
all 14454
= 4942 888
imp 14456 89
all 14457
imp 14458 89
imp 14459 89
imp 886 14460
imp 14461 89
= 4942 905
imp 14463 89
all 14464
imp 14465 89
imp 14466 89
imp 903 14467
imp 14468 89
= 4942 922
imp 14470 89
all 14471
imp 14472 89
imp 14473 89
imp 920 14474
imp 14475 89
imp 14476 89
imp 14469 14477
imp 14478 89
imp 14479 89
imp 14462 14480
imp 14481 89
imp 986 14482
imp 878 14483
imp 13939 14484
all 14485
all 14486
all 14487
all 14488
all 14489
all 14490
all 14491
spec 1009 690 3570
spec 14492 519 14493
spec 14455 512 14494
spec 14446 364 14495
spec 14438 127 14496
spec 14431 112 14497
spec 14425 17 14498
spec 14369 5 14499
spec 14314 1 14500
mp 874 14501 3570
mp 878 14502 3570
mp 986 14503 3570
mp 935 14260 14504
mp 1848 14081 14505
intro 14506
intro 14507
gen 14508
gen 14509
gen 14510
gen 14511
intro 14512
intro 14513
gen 14514
gen 14515
gen 14516
gen 14517
gen 14518
mp 2379 13584 14519
intro 14520
mp 1662 3570 3570
intro 14522
intro 14523
mp 2164 3570 14524
intro 14525
dne 14526
mp 1660 14527 3570
intro 14528
mp 1662 3570 14529
= 665 1728
imp 14531 89
all 14532
imp 14533 89
+ 1734 112
= 1733 14535
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
imp 14534 14540
imp 14541 89
imp 2458 1773
imp 14543 89
imp 14544 89
imp 14542 14545
imp 14546 89
imp 14547 89
imp 4083 14548
imp 14549 89
imp 14550 89
all 14551
imp 14552 89
+ 739 519
= 7 14554
imp 14555 89
all 14556
imp 14557 89
= 665 1529
imp 14559 89
all 14560
imp 14561 89
+ 1534 112
= 861 14563
imp 14564 89
all 14565
imp 14566 89
imp 14567 89
imp 14562 14568
imp 14569 89
imp 1692 1573
imp 14571 89
imp 14572 89
imp 14570 14573
imp 14574 89
imp 14575 89
imp 14558 14576
imp 14577 89
imp 14578 89
all 14579
imp 14580 89
imp 14553 14581
imp 13701 14582
imp 7273 14583
imp 2113 2093
imp 14585 89
imp 14586 89
imp 1724 14587
imp 14588 89
imp 14589 89
all 14590
imp 14591 89
imp 2286 2266
imp 14593 89
imp 14594 89
imp 2226 14595
imp 14596 89
imp 14597 89
all 14598
imp 14599 89
imp 14592 14600
imp 13807 14601
imp 7416 14602
all 14603
+ 690 1
= 14605 739
imp 14606 89
all 14607
imp 14608 89
imp 2555 2535
imp 14610 89
imp 14611 89
imp 6966 14612
imp 14613 89
imp 14614 89
all 14615
imp 14616 89
+ 861 739
= 7 14618
imp 14619 89
all 14620
imp 14621 89
imp 1796 1776
imp 14623 89
imp 14624 89
imp 14622 14625
imp 14626 89
imp 14627 89
all 14628
imp 14629 89
imp 14617 14630
imp 14609 14631
imp 7575 14632
all 14633
all 14634
imp 3146 3126
imp 14636 89
imp 14637 89
imp 1395 14638
imp 14639 89
imp 14640 89
all 14641
imp 14642 89
+ 1098 364
= 7 14644
imp 14645 89
all 14646
imp 14647 89
imp 14648 14587
imp 14649 89
imp 14650 89
all 14651
imp 14652 89
imp 14643 14653
imp 7668 14654
imp 7664 14655
all 14656
all 14657
all 14658
imp 5005 4985
imp 14660 89
imp 14661 89
imp 1395 14662
imp 14663 89
imp 14664 89
all 14665
imp 14666 89
+ 1733 364
= 7 14668
imp 14669 89
all 14670
imp 14671 89
imp 14672 14612
imp 14673 89
imp 14674 89
all 14675
imp 14676 89
imp 14667 14677
imp 1391 14678
imp 7927 14679
all 14680
all 14681
all 14682
all 14683
imp 6397 6377
imp 14685 89
imp 14686 89
imp 1395 14687
imp 14688 89
imp 14689 89
all 14690
imp 14691 89
imp 1589 14638
imp 14693 89
imp 14694 89
all 14695
imp 14696 89
imp 14692 14697
imp 1391 14698
imp 8185 14699
all 14700
all 14701
all 14702
all 14703
all 14704
imp 7788 7768
imp 14706 89
imp 14707 89
imp 1395 14708
imp 14709 89
imp 14710 89
all 14711
imp 14712 89
= 4942 1597
imp 14714 89
all 14715
imp 14716 89
imp 14717 89
imp 1595 14718
imp 14719 89
= 4942 1612
imp 14721 89
all 14722
imp 14723 89
imp 14724 89
imp 1610 14725
imp 14726 89
= 4942 1627
imp 14728 89
all 14729
imp 14730 89
imp 14731 89
imp 1625 14732
imp 14733 89
imp 14734 89
imp 14727 14735
imp 14736 89
imp 14737 89
imp 14720 14738
imp 14739 89
imp 14740 89
imp 1589 14741
imp 14742 89
imp 14743 89
all 14744
imp 14745 89
imp 14713 14746
imp 1391 14747
imp 8426 14748
all 14749
all 14750
all 14751
all 14752
all 14753
all 14754
imp 8048 8028
imp 14756 89
imp 14757 89
imp 1395 14758
imp 14759 89
imp 14760 89
all 14761
imp 14762 89
imp 14763 1646
imp 1391 14764
imp 8745 14765
all 14766
all 14767
all 14768
all 14769
all 14770
all 14771
all 14772
= 8243 1535
imp 14774 89
all 14775
imp 14776 89
imp 14777 89
imp 1533 14778
imp 14779 89
= 8243 1550
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
imp 1548 14785
imp 14786 89
= 8243 1565
imp 14788 89
all 14789
imp 14790 89
imp 14791 89
imp 1563 14792
imp 14793 89
imp 14794 89
imp 14787 14795
imp 14796 89
imp 14797 89
imp 14780 14798
imp 14799 89
imp 14800 89
imp 1395 14801
imp 14802 89
imp 14803 89
all 14804
imp 14805 89
imp 14806 1646
imp 1391 14807
imp 8939 14808
all 14809
all 14810
all 14811
all 14812
all 14813
all 14814
all 14815
all 14816
spec 1658 798 3570
spec 14817 739 14818
spec 14773 690 14819
spec 14755 519 14820
spec 14705 512 14821
spec 14684 364 14822
spec 14659 127 14823
spec 14635 1 14824
spec 14604 51 14825
spec 14584 5 14826
mp 7232 14827 3570
mp 13592 14828 3570
imp 4083 7123
imp 14830 89
imp 14831 89
all 14832
imp 14833 89
imp 6932 14834
imp 6934 14835
all 14836
imp 6966 7170
imp 14838 89
imp 14839 89
all 14840
imp 14841 89
imp 14842 89
imp 11246 14843
imp 14844 89
imp 14845 89
all 14846
imp 14847 89
imp 6934 14848
imp 6962 14849
all 14850
all 14851
imp 14852 89
imp 14837 14853
imp 14854 89
imp 14855 89
imp 6933 14856
mp 14855 3570 3570
intro 14858
intro 14859
mp 14857 3570 14860
intro 14861
dne 14862
mp 14837 3570 3570
intro 14864
intro 14865
mp 14854 14863 14866
intro 14867
dne 14868
spec 14836 1 14869
mp 1663 14870 3570
mp 1660 14871 3570
mp 2040 14829 14872
intro 14873
intro 14874
gen 14875
mp 2221 3570 14876
= 364 168
imp 11984 7167
imp 14879 89
imp 14880 89
imp 6966 14881
imp 14882 89
imp 14883 89
all 14884
imp 14885 89
imp 14886 89
imp 11246 14887
imp 14888 89
imp 14889 89
all 14890
imp 14891 89
imp 6934 14892
imp 14878 14893
= 1726 3109
imp 14895 89
all 14896
imp 14897 89
+ 3114 519
= 3083 14899
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
imp 14898 14904
imp 14905 89
imp 14906 89
imp 3158 14907
imp 14908 89
imp 14909 89
imp 3146 14910
imp 14911 89
imp 14912 89
imp 10212 14913
imp 14914 89
imp 14915 89
all 14916
imp 14917 89
imp 14918 89
imp 11291 14919
imp 14920 89
imp 14921 89
all 14922
imp 14923 89
imp 7029 14924
imp 7044 14925
all 14926
imp 3049 2138
imp 14928 89
imp 14929 89
imp 3037 14930
imp 14931 89
imp 14932 89
imp 1724 14933
imp 14934 89
imp 14935 89
all 14936
imp 14937 89
imp 7027 14938
imp 7029 14939
all 14940
all 14927
imp 14942 89
imp 14941 14943
imp 14944 89
imp 14945 89
imp 7028 14946
mp 14945 3570 3570
intro 14948
intro 14949
mp 14947 3570 14950
intro 14951
dne 14952
mp 14942 3570 3570
intro 14954
intro 14955
mp 14944 14953 14956
intro 14957
dne 14958
spec 14927 5 14959
spec 14894 1 14960
mp 1720 14961 3570
mp 1663 14962 3570
= 562 1744
imp 14964 89
all 14965
imp 14966 89
+ 1749 127
= 1733 14968
imp 14969 89
all 14970
imp 14971 89
imp 14972 89
imp 14967 14973
imp 14974 89
imp 14975 1773
imp 14976 89
imp 14977 89
imp 6978 14978
imp 14979 89
imp 14980 89
imp 14622 14981
imp 14982 89
imp 14983 89
all 14984
imp 14985 89
= 1019 1728
imp 14987 89
all 14988
imp 14989 89
+ 1734 364
= 1733 14991
imp 14992 89
all 14993
imp 14994 89
imp 14995 89
imp 14990 14996
imp 14997 89
imp 14998 7002
imp 14999 89
imp 15000 89
imp 14622 15001
imp 15002 89
imp 15003 89
all 15004
imp 15005 89
imp 15006 89
imp 14986 15007
imp 15008 89
imp 15009 89
all 15010
imp 15011 89
spec 15010 1 3570
= 562 2503
imp 15014 89
all 15015
imp 15016 89
+ 2508 127
= 2492 15018
imp 15019 89
all 15020
imp 15021 89
imp 15022 89
imp 15017 15023
imp 15024 89
imp 15025 2532
imp 15026 89
imp 15027 89
imp 7143 15028
imp 15029 89
imp 15030 89
imp 6966 15031
imp 15032 89
imp 15033 89
all 15034
imp 15035 89
imp 15036 14986
imp 14609 15037
imp 7575 15038
+ 739 1
= 15040 798
imp 15041 89
all 15042
imp 15043 89
+ 1098 798
= 7 15045
imp 15046 89
all 15047
imp 15048 89
imp 15049 7059
imp 15050 89
imp 15051 89
all 15052
imp 15053 89
imp 11291 15054
imp 15044 15055
imp 7664 15056
all 15057
imp 11320 7924
all 15059
all 15060
+ 798 1
= 15062 861
imp 15063 89
all 15064
imp 15065 89
imp 10311 14662
imp 15067 89
imp 15068 89
all 15069
imp 15070 89
+ 1733 861
= 7 15072
imp 15073 89
all 15074
imp 15075 89
imp 15076 14612
imp 15077 89
imp 15078 89
all 15079
imp 15080 89
imp 15071 15081
imp 15066 15082
imp 15061 15083
all 15084
all 15085
* 849 2492
+ 15087 17
s 15088
* 15089 3083
s 15090
= 7 15091
imp 15092 89
all 15093
imp 15094 89
* 1 15091
+ 15096 5
= 4942 15097
imp 15098 89
all 15099
imp 15100 89
imp 15101 89
imp 15095 15102
imp 15103 89
imp 8166 15104
imp 11371 15105
all 15106
all 15107
+ 2050 364
= 7 15109
imp 15110 89
all 15111
imp 15112 89
imp 15113 14638
imp 15114 89
imp 15115 89
all 15116
imp 15117 89
imp 14692 15118
imp 11379 15119
imp 15108 15120
all 15121
all 15122
all 15123
* 849 3083
+ 15125 17
s 15126
* 15127 4942
s 15128
= 7 15129
imp 15130 89
all 15131
imp 15132 89
* 1 15129
+ 15134 5
= 5134 15135
imp 15136 89
all 15137
imp 15138 89
imp 15139 89
imp 15133 15140
imp 15141 89
imp 8415 15142
imp 854 15143
all 15144
all 15145
+ 2492 364
= 7 15147
imp 15148 89
all 15149
imp 15150 89
imp 15151 14662
imp 15152 89
imp 15153 89
all 15154
imp 15155 89
imp 14713 15156
imp 1391 15157
imp 15146 15158
all 15159
all 15160
all 15161
all 15162
* 1109 5134
s 15164
= 7 15165
imp 15166 89
all 15167
imp 15168 89
* 1 15165
+ 15170 5
= 6526 15171
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
imp 15169 15176
imp 15177 89
imp 8741 15178
imp 854 15179
all 15180
all 15181
imp 1589 14687
imp 15183 89
imp 15184 89
all 15185
imp 15186 89
imp 14763 15187
imp 1391 15188
imp 15182 15189
all 15190
all 15191
all 15192
all 15193
all 15194
* 168 8243
s 15196
= 7 15197
imp 15198 89
all 15199
imp 15200 89
* 1 15197
+ 15202 5
= 8484 15203
imp 15204 89
all 15205
imp 15206 89
imp 15207 89
imp 15201 15208
imp 15209 89
= 7985 1117
imp 15211 89
all 15212
imp 15213 89
imp 15214 89
imp 1115 15215
imp 15216 89
imp 15210 15217
imp 854 15218
all 15219
all 15220
imp 8306 8286
imp 15222 89
imp 15223 89
imp 1395 15224
imp 15225 89
imp 15226 89
all 15227
imp 15228 89
= 6526 1597
imp 15230 89
all 15231
imp 15232 89
imp 15233 89
imp 1595 15234
imp 15235 89
= 6526 1612
imp 15237 89
all 15238
imp 15239 89
imp 15240 89
imp 1610 15241
imp 15242 89
= 6526 1627
imp 15244 89
all 15245
imp 15246 89
imp 15247 89
imp 1625 15248
imp 15249 89
imp 15250 89
imp 15243 15251
imp 15252 89
imp 15253 89
imp 15236 15254
imp 15255 89
imp 15256 89
imp 1589 15257
imp 15258 89
imp 15259 89
all 15260
imp 15261 89
imp 15229 15262
imp 1391 15263
imp 15221 15264
all 15265
all 15266
all 15267
all 15268
all 15269
all 15270
* 168 8484
s 15272
= 7 15273
imp 15274 89
all 15275
imp 15276 89
* 1 15273
+ 15278 5
= 8803 15279
imp 15280 89
all 15281
imp 15282 89
imp 15283 89
imp 15277 15284
imp 15285 89
imp 15286 1124
imp 854 15287
all 15288
all 15289
imp 8547 8527
imp 15291 89
imp 15292 89
imp 1395 15293
imp 15294 89
imp 15295 89
all 15296
imp 15297 89
imp 15298 1646
imp 1391 15299
imp 15290 15300
all 15301
all 15302
all 15303
all 15304
all 15305
all 15306
all 15307
= 8976 1100
imp 15309 89
all 15310
imp 15311 89
imp 15312 89
imp 1097 15313
imp 15314 89
imp 15315 1124
imp 854 15316
all 15317
all 15318
= 8803 1535
imp 15320 89
all 15321
imp 15322 89
imp 15323 89
imp 1533 15324
imp 15325 89
= 8803 1550
imp 15327 89
all 15328
imp 15329 89
imp 15330 89
imp 1548 15331
imp 15332 89
= 8803 1565
imp 15334 89
all 15335
imp 15336 89
imp 15337 89
imp 1563 15338
imp 15339 89
imp 15340 89
imp 15333 15341
imp 15342 89
imp 15343 89
imp 15326 15344
imp 15345 89
imp 15346 89
imp 1395 15347
imp 15348 89
imp 15349 89
all 15350
imp 15351 89
imp 15352 1646
imp 1391 15353
imp 15319 15354
all 15355
all 15356
all 15357
all 15358
all 15359
all 15360
all 15361
all 15362
spec 1658 1098 3570
spec 15363 861 15364
spec 15308 798 15365
spec 15271 739 15366
spec 15195 690 15367
spec 15163 519 15368
spec 15124 512 15369
spec 15086 364 15370
spec 15058 5 15371
spec 15039 1 15372
mp 7416 15373 3570
mp 13807 15374 3570
mp 2101 15375 3570
mp 2274 3570 15376
imp 14998 1776
imp 15378 89
imp 15379 89
imp 14622 15380
imp 15381 89
imp 15382 89
all 15383
imp 15384 89
imp 11992 15385
imp 14609 15386
imp 7575 15387
= 1265 3078
imp 15389 89
all 15390
imp 15391 89
+ 3084 512
= 3083 15393
imp 15394 89
all 15395
imp 15396 89
imp 15397 89
imp 15392 15398
imp 15399 89
imp 15400 3126
imp 15401 89
imp 15402 89
imp 10212 15403
imp 15404 89
imp 15405 89
all 15406
imp 15407 89
= 1265 2045
imp 15409 89
all 15410
imp 15411 89
+ 2051 512
= 2050 15413
imp 15414 89
all 15415
imp 15416 89
imp 15417 89
imp 15412 15418
imp 15419 89
imp 15420 2093
imp 15421 89
imp 15422 89
imp 15049 15423
imp 15424 89
imp 15425 89
all 15426
imp 15427 89
imp 15408 15428
imp 15044 15429
imp 7664 15430
all 15431
spec 15086 17 15370
spec 15432 1 15433
spec 15388 112 15434
mp 7416 15435 3570
mp 13807 15436 3570
mp 2149 15437 3570
mp 2322 15377 15438
intro 15439
mp 2325 15013 15440
intro 15441
intro 15442
mp 2149 3570 3570
intro 15444
intro 15445
mp 2151 3570 15446
intro 15447
dne 15448
mp 2149 15443 15449
intro 15450
mp 2101 3570 3570
intro 15452
intro 15453
mp 2151 3570 15454
intro 15455
dne 15456
mp 2101 15451 15457
intro 15458
mp 2152 15459 3570
mp 15012 3570 15460
intro 15461
gen 15462
mp 2154 14963 15463
intro 15464
dne 15465
intro 15466
intro 15467
gen 15468
gen 15469
mp 2332 14877 15470
intro 15471
mp 2335 14530 15472
intro 15473
intro 15474
intro 15475
intro 15476
gen 15477
gen 15478
gen 15479
gen 15480
gen 15481
gen 15482
gen 15483
gen 15484
gen 15485
gen 15486
mp 2351 14521 15487
intro 15488
mp 1847 3570 14524
intro 15490
dne 15491
mp 1660 15492 3570
intro 15493
mp 1662 3570 15494
= 665 1985
imp 15496 89
all 15497
imp 15498 89
+ 1990 112
= 1098 15500
imp 15501 89
all 15502
imp 15503 89
imp 15504 89
imp 15499 15505
imp 15506 89
imp 2013 2263
imp 15508 89
imp 15509 89
imp 15507 15510
imp 15511 89
imp 15512 89
imp 4083 15513
imp 15514 89
imp 15515 89
all 15516
imp 15517 89
= 665 1399
imp 15519 89
all 15520
imp 15521 89
+ 1404 112
= 798 15523
imp 15524 89
all 15525
imp 15526 89
imp 15527 89
imp 15522 15528
imp 15529 89
imp 2194 1447
imp 15531 89
imp 15532 89
imp 15530 15533
imp 15534 89
imp 15535 89
imp 4083 15536
imp 15537 89
imp 15538 89
all 15539
imp 15540 89
imp 15518 15541
imp 13701 15542
imp 13697 15543
imp 1724 14625
imp 15545 89
imp 15546 89
all 15547
imp 15548 89
imp 1724 1579
imp 15550 89
imp 15551 89
all 15552
imp 15553 89
imp 15549 15554
imp 13807 15555
imp 11225 15556
all 15557
imp 6966 14587
imp 15559 89
imp 15560 89
all 15561
imp 15562 89
imp 6966 14595
imp 15564 89
imp 15565 89
all 15566
imp 15567 89
imp 15563 15568
imp 14609 15569
imp 11229 15570
all 15571
all 15572
imp 1395 14612
imp 15574 89
imp 15575 89
all 15576
imp 15577 89
imp 1395 14625
imp 15579 89
imp 15580 89
all 15581
imp 15582 89
imp 15578 15583
imp 7668 15584
imp 11274 15585
all 15586
all 15587
all 15588
imp 854 11321
all 15590
all 15591
imp 1395 14587
imp 15593 89
imp 15594 89
all 15595
imp 15596 89
imp 14643 15597
imp 1391 15598
imp 15592 15599
all 15600
all 15601
all 15602
all 15603
imp 7905 10404
imp 854 15605
all 15606
all 15607
= 2492 1466
imp 15609 89
all 15610
imp 15611 89
imp 15612 89
imp 1464 15613
imp 15614 89
= 2492 1481
imp 15616 89
all 15617
imp 15618 89
imp 15619 89
imp 1479 15620
imp 15621 89
= 2492 1496
imp 15623 89
all 15624
imp 15625 89
imp 15626 89
imp 1494 15627
imp 15628 89
imp 15629 89
imp 15622 15630
imp 15631 89
imp 15632 89
imp 15615 15633
imp 15634 89
imp 15635 89
imp 1395 15636
imp 15637 89
imp 15638 89
all 15639
imp 15640 89
imp 14667 15641
imp 1391 15642
imp 15608 15643
all 15644
all 15645
all 15646
all 15647
all 15648
imp 8166 748
imp 854 15650
all 15651
all 15652
imp 14692 1515
imp 1391 15654
imp 15653 15655
all 15656
all 15657
all 15658
all 15659
all 15660
all 15661
= 7985 863
imp 15663 89
all 15664
imp 15665 89
imp 15666 89
imp 860 15667
imp 15668 89
imp 15669 748
imp 854 15670
all 15671
all 15672
= 6526 1405
imp 15674 89
all 15675
imp 15676 89
imp 15677 89
imp 1403 15678
imp 15679 89
= 6526 1422
imp 15681 89
all 15682
imp 15683 89
imp 15684 89
imp 1420 15685
imp 15686 89
= 6526 1439
imp 15688 89
all 15689
imp 15690 89
imp 15691 89
imp 1437 15692
imp 15693 89
imp 15694 89
imp 15687 15695
imp 15696 89
imp 15697 89
imp 15680 15698
imp 15699 89
imp 15700 89
imp 1395 15701
imp 15702 89
imp 15703 89
all 15704
imp 15705 89
imp 15706 1515
imp 1391 15707
imp 15673 15708
all 15709
all 15710
all 15711
all 15712
all 15713
all 15714
all 15715
spec 1526 739 3570
spec 15716 690 15717
spec 15662 519 15718
spec 15649 512 15719
spec 15604 364 15720
spec 15589 127 15721
spec 15573 1 15722
spec 15558 51 15723
spec 15544 5 15724
mp 13588 15725 3570
mp 13592 15726 3570
= 562 2015
imp 15728 89
all 15729
imp 15730 89
+ 2020 127
= 1098 15732
imp 15733 89
all 15734
imp 15735 89
imp 15736 89
imp 15731 15737
imp 15738 89
imp 15739 89
imp 2013 15740
imp 15741 89
imp 15742 89
imp 1998 15743
imp 15744 89
imp 15745 89
imp 4083 15746
imp 15747 89
imp 15748 89
all 15749
imp 15750 89
imp 6932 15751
imp 6934 15752
all 15753
= 1265 2076
imp 15755 89
all 15756
imp 15757 89
+ 2081 512
= 2050 15759
imp 15760 89
all 15761
imp 15762 89
imp 15763 89
imp 15758 15764
imp 15765 89
imp 15766 89
imp 2125 15767
imp 15768 89
imp 15769 89
imp 2113 15770
imp 15771 89
imp 15772 89
imp 6966 15773
imp 15774 89
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
imp 13620 15779
imp 15780 89
imp 15781 89
all 15782
imp 15783 89
imp 6934 15784
imp 6962 15785
all 15786
all 15787
imp 15788 89
imp 15754 15789
imp 15790 89
imp 15791 89
imp 6933 15792
mp 15791 3570 3570
intro 15794
intro 15795
mp 15793 3570 15796
intro 15797
dne 15798
mp 15754 3570 3570
intro 15800
intro 15801
mp 15790 15799 15802
intro 15803
dne 15804
spec 15753 1 15805
mp 1663 15806 3570
mp 1660 15807 3570
mp 1716 15727 15808
intro 15809
intro 15810
gen 15811
mp 1899 3570 15812
= 1019 2045
imp 15814 89
all 15815
imp 15816 89
+ 2051 364
= 2050 15818
imp 15819 89
all 15820
imp 15821 89
imp 15822 89
imp 15817 15823
imp 15824 89
imp 15825 15770
imp 15826 89
imp 15827 89
imp 6966 15828
imp 15829 89
imp 15830 89
all 15831
imp 15832 89
imp 15833 89
imp 13620 15834
imp 15835 89
imp 15836 89
all 15837
imp 15838 89
imp 6934 15839
imp 14878 15840
= 1726 2518
imp 15842 89
all 15843
imp 15844 89
+ 2523 519
= 2492 15846
imp 15847 89
all 15848
imp 15849 89
imp 15850 89
imp 15845 15851
imp 15852 89
imp 15853 89
imp 2567 15854
imp 15855 89
imp 15856 89
imp 2555 15857
imp 15858 89
imp 15859 89
imp 10212 15860
imp 15861 89
imp 15862 89
all 15863
imp 15864 89
imp 15865 89
imp 13729 15866
imp 15867 89
imp 15868 89
all 15869
imp 15870 89
imp 7029 15871
imp 7044 15872
all 15873
imp 2458 1821
imp 15875 89
imp 15876 89
imp 2446 15877
imp 15878 89
imp 15879 89
imp 1724 15880
imp 15881 89
imp 15882 89
all 15883
imp 15884 89
imp 7027 15885
imp 7029 15886
all 15887
all 15874
imp 15889 89
imp 15888 15890
imp 15891 89
imp 15892 89
imp 7028 15893
mp 15892 3570 3570
intro 15895
intro 15896
mp 15894 3570 15897
intro 15898
dne 15899
mp 15889 3570 3570
intro 15901
intro 15902
mp 15891 15900 15903
intro 15904
dne 15905
spec 15874 5 15906
spec 15841 1 15907
mp 1720 15908 3570
mp 1663 15909 3570
= 562 2000
imp 15911 89
all 15912
imp 15913 89
+ 2005 127
= 1098 15915
imp 15916 89
all 15917
imp 15918 89
imp 15919 89
imp 15914 15920
imp 15921 89
imp 15922 2263
imp 15923 89
imp 15924 89
imp 13661 15925
imp 15926 89
imp 15927 89
imp 6966 15928
imp 15929 89
imp 15930 89
all 15931
imp 15932 89
= 1019 1985
imp 15934 89
all 15935
imp 15936 89
+ 1990 364
= 1098 15938
imp 15939 89
all 15940
imp 15941 89
imp 15942 89
imp 15937 15943
imp 15944 89
= 1265 2015
imp 15946 89
all 15947
imp 15948 89
+ 2020 512
= 1098 15950
imp 15951 89
all 15952
imp 15953 89
imp 15954 89
imp 15949 15955
imp 15956 89
imp 15957 89
imp 2298 15958
imp 15959 89
imp 15960 89
imp 15945 15961
imp 15962 89
imp 15963 89
imp 6966 15964
imp 15965 89
imp 15966 89
all 15967
imp 15968 89
imp 15969 89
imp 15933 15970
imp 15971 89
imp 15972 89
all 15973
imp 15974 89
spec 15973 1 3570
= 562 2061
imp 15977 89
all 15978
imp 15979 89
+ 2066 127
= 2050 15981
imp 15982 89
all 15983
imp 15984 89
imp 15985 89
imp 15980 15986
imp 15987 89
imp 15988 2090
imp 15989 89
imp 15990 89
imp 13612 15991
imp 15992 89
imp 15993 89
imp 6966 15994
imp 15995 89
imp 15996 89
all 15997
imp 15998 89
imp 15999 15933
imp 14609 16000
imp 11229 16001
imp 13729 13778
imp 15044 16003
imp 11274 16004
all 16005
imp 10311 14638
imp 16007 89
imp 16008 89
all 16009
imp 16010 89
imp 10311 14587
imp 16012 89
imp 16013 89
all 16014
imp 16015 89
imp 16011 16016
imp 15066 16017
imp 11324 16018
all 16019
all 16020
imp 14667 15578
imp 11379 16022
imp 11375 16023
all 16024
all 16025
all 16026
imp 14692 14643
imp 1391 16028
imp 11389 16029
all 16030
all 16031
all 16032
all 16033
= 4942 1466
imp 16035 89
all 16036
imp 16037 89
imp 16038 89
imp 1464 16039
imp 16040 89
= 4942 1481
imp 16042 89
all 16043
imp 16044 89
imp 16045 89
imp 1479 16046
imp 16047 89
= 4942 1496
imp 16049 89
all 16050
imp 16051 89
imp 16052 89
imp 1494 16053
imp 16054 89
imp 16055 89
imp 16048 16056
imp 16057 89
imp 16058 89
imp 16041 16059
imp 16060 89
imp 16061 89
imp 1395 16062
imp 16063 89
imp 16064 89
all 16065
imp 16066 89
imp 14713 16067
imp 1391 16068
imp 11407 16069
all 16070
all 16071
all 16072
all 16073
all 16074
imp 14763 1515
imp 1391 16076
imp 10538 16077
all 16078
all 16079
all 16080
all 16081
all 16082
all 16083
= 8243 1405
imp 16085 89
all 16086
imp 16087 89
imp 16088 89
imp 1403 16089
imp 16090 89
= 8243 1422
imp 16092 89
all 16093
imp 16094 89
imp 16095 89
imp 1420 16096
imp 16097 89
= 8243 1439
imp 16099 89
all 16100
imp 16101 89
imp 16102 89
imp 1437 16103
imp 16104 89
imp 16105 89
imp 16098 16106
imp 16107 89
imp 16108 89
imp 16091 16109
imp 16110 89
imp 16111 89
imp 1395 16112
imp 16113 89
imp 16114 89
all 16115
imp 16116 89
imp 16117 1515
imp 1391 16118
imp 10558 16119
all 16120
all 16121
all 16122
all 16123
all 16124
all 16125
all 16126
spec 1526 861 3570
spec 16127 798 16128
spec 16084 739 16129
spec 16075 690 16130
spec 16034 519 16131
spec 16027 512 16132
spec 16021 364 16133
spec 16006 5 16134
spec 16002 1 16135
mp 11225 16136 3570
mp 13807 16137 3570
mp 1784 16138 3570
mp 1919 3570 16139
imp 15825 2093
imp 16141 89
imp 16142 89
imp 6966 16143
imp 16144 89
imp 16145 89
all 16146
imp 16147 89
imp 15945 2266
imp 16149 89
imp 16150 89
imp 6966 16151
imp 16152 89
imp 16153 89
all 16154
imp 16155 89
imp 16148 16156
imp 14609 16157
imp 11229 16158
= 1265 2487
imp 16160 89
all 16161
imp 16162 89
+ 2493 512
= 2492 16164
imp 16165 89
all 16166
imp 16167 89
imp 16168 89
imp 16163 16169
imp 16170 89
imp 16171 2535
imp 16172 89
imp 16173 89
imp 10212 16174
imp 16175 89
imp 16176 89
all 16177
imp 16178 89
= 1265 1728
imp 16180 89
all 16181
imp 16182 89
+ 1734 512
= 1733 16184
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
imp 16183 16189
imp 16190 89
imp 16191 1776
imp 16192 89
imp 16193 89
imp 10212 16194
imp 16195 89
imp 16196 89
all 16197
imp 16198 89
imp 16179 16199
imp 15044 16200
imp 11274 16201
all 16202
spec 16021 17 16133
spec 16203 1 16204
spec 16159 112 16205
mp 11225 16206 3570
mp 13807 16207 3570
mp 1832 16208 3570
mp 1955 16140 16209
intro 16210
mp 1958 15976 16211
intro 16212
intro 16213
mp 1832 3570 3570
intro 16215
intro 16216
mp 1834 3570 16217
intro 16218
dne 16219
mp 1832 16214 16220
intro 16221
mp 1784 3570 3570
intro 16223
intro 16224
mp 1834 3570 16225
intro 16226
dne 16227
mp 1784 16222 16228
intro 16229
mp 1835 16230 3570
mp 15975 3570 16231
intro 16232
gen 16233
mp 1837 15910 16234
intro 16235
dne 16236
intro 16237
intro 16238
gen 16239
gen 16240
mp 1965 15813 16241
intro 16242
mp 1968 15495 16243
intro 16244
intro 16245
intro 16246
intro 16247
gen 16248
gen 16249
gen 16250
gen 16251
gen 16252
gen 16253
gen 16254
gen 16255
gen 16256
mp 1983 15489 16257
intro 16258
imp 10029 89
imp 2170 16260
imp 16261 89
imp 16262 89
all 16263
imp 16264 89
s 9270
+ 16266 1
= 16267 1585
imp 16268 89
all 16269
imp 16270 89
imp 9327 89
imp 16271 16272
imp 16273 89
spec 16263 6915 3570
s 9328
+ 16276 1
= 16277 5
imp 16278 89
all 16279
imp 16280 89
+ 127 512
= 1 1585
spec 10068 127 10069
refl 1180
law 16285
subst 16283 1180 16282 16284 16286
+ 512 690
= 7 16288
imp 16289 89
all 16290
imp 16291 89
subst 10030 6915 10076 10078 10032
= 10066 519
imp 16294 89
all 16295
imp 16296 89
= 14605 5
imp 16298 89
all 16299
imp 16300 89
+ 512 5
= 10060 16302
imp 16303 89
all 16304
imp 16305 89
imp 16301 16306
imp 683 16307
= 665 519
imp 16309 89
all 16310
imp 16311 89
+ 112 17
s 16313
+ 16314 1
= 16315 9270
imp 16316 89
all 16317
imp 16318 89
imp 108 16319
imp 16312 16320
all 16321
spec 731 1 3570
spec 730 127 16323
spec 16322 512 16324
spec 16308 512 16325
mp 1395 16326 3570
spec 92 512 3570
mp 16297 16327 16328
subst 16292 10076 6915 16293 16329
subst 16281 16282 1180 16287 16330
mp 16271 3570 16331
imp 9144 9385
imp 9093 16333
imp 7273 16334
imp 9201 9446
imp 9150 16336
imp 7416 16337
all 16338
imp 6277 9507
imp 2383 16340
imp 7575 16341
all 16342
all 16343
imp 9259 9570
imp 9208 16345
imp 7664 16346
all 16347
all 16348
all 16349
imp 9685 9634
imp 878 16351
imp 7927 16352
all 16353
all 16354
all 16355
all 16356
imp 9794 9743
imp 878 16358
imp 8185 16359
all 16360
all 16361
all 16362
all 16363
all 16364
imp 9880 9829
imp 878 16366
imp 8426 16367
all 16368
all 16369
all 16370
all 16371
all 16372
all 16373
imp 9940 1237
imp 878 16375
imp 8745 16376
all 16377
all 16378
all 16379
all 16380
all 16381
all 16382
all 16383
imp 9977 1237
imp 878 16385
imp 8939 16386
all 16387
all 16388
all 16389
all 16390
all 16391
all 16392
all 16393
all 16394
spec 1249 798 3570
spec 16395 739 16396
spec 16384 690 16397
spec 16374 519 16398
spec 16365 512 16399
spec 16357 364 16400
spec 16350 1 16401
spec 16344 112 16402
spec 16339 17 16403
spec 16335 5 16404
mp 7232 16405 3570
imp 10718 186
imp 683 16407
spec 5278 127 5279
spec 16408 364 16409
mp 1395 16410 3570
mp 13592 16411 3570
mp 1667 16406 16412
mp 1578 16413 3570
mp 9327 16332 16414
intro 16415
mp 16274 16275 16416
intro 16417
intro 16418
mp 1578 3570 3570
intro 16420
intro 16421
mp 1580 3570 16422
intro 16423
dne 16424
mp 1578 16419 16425
intro 16426
mp 1395 3570 3570
intro 16428
intro 16429
mp 1580 3570 16430
intro 16431
dne 16432
mp 1395 16427 16433
intro 16434
mp 1581 16435 3570
mp 16265 3570 16436
intro 16437
gen 16438
mp 1583 3570 16439
intro 16440
dne 16441
intro 16442
intro 16443
intro 16444
gen 16445
gen 16446
gen 16447
gen 16448
gen 16449
gen 16450
gen 16451
gen 16452
gen 16453
gen 16454
mp 1659 16259 16455
intro 16456
= 1019 1591
imp 16458 89
all 16459
imp 16460 89
+ 1596 364
= 739 16462
imp 16463 89
all 16464
imp 16465 89
imp 16466 89
imp 16461 16467
imp 16468 89
= 562 1606
imp 16470 89
all 16471
imp 16472 89
+ 1611 127
= 739 16474
imp 16475 89
all 16476
imp 16477 89
imp 16478 89
imp 16473 16479
imp 16480 89
imp 16481 1885
imp 16482 89
imp 16483 89
imp 16469 16484
imp 16485 89
imp 16486 89
imp 1667 16487
imp 16488 89
imp 16489 89
all 16490
imp 16491 89
spec 16490 1 3570
* 3770 798
s 16494
= 1019 16495
imp 16496 89
all 16497
imp 16498 89
* 1 16495
+ 16500 364
= 861 16501
imp 16502 89
all 16503
imp 16504 89
imp 16505 89
imp 16499 16506
imp 16507 89
* 3787 798
s 16509
= 562 16510
imp 16511 89
all 16512
imp 16513 89
* 1 16510
+ 16515 127
= 861 16516
imp 16517 89
all 16518
imp 16519 89
imp 16520 89
imp 16514 16521
imp 16522 89
* 3804 798
s 16524
= 7 16525
imp 16526 89
all 16527
imp 16528 89
* 1 16525
+ 16530 5
= 861 16531
imp 16532 89
all 16533
imp 16534 89
imp 16535 89
imp 16529 16536
imp 16537 89
imp 16538 89
imp 16523 16539
imp 16540 89
imp 16541 89
imp 16508 16542
imp 16543 89
* 3770 690
s 16545
= 1019 16546
imp 16547 89
all 16548
imp 16549 89
* 1 16546
+ 16551 364
= 739 16552
imp 16553 89
all 16554
imp 16555 89
imp 16556 89
imp 16550 16557
imp 16558 89
* 3787 690
s 16560
= 562 16561
imp 16562 89
all 16563
imp 16564 89
* 1 16561
+ 16566 127
= 739 16567
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
imp 16565 16572
imp 16573 89
* 3804 690
s 16575
= 7 16576
imp 16577 89
all 16578
imp 16579 89
* 1 16576
+ 16581 5
= 739 16582
imp 16583 89
all 16584
imp 16585 89
imp 16586 89
imp 16580 16587
imp 16588 89
imp 16589 89
imp 16574 16590
imp 16591 89
imp 16592 89
imp 16559 16593
imp 16594 89
imp 16544 16595
imp 9093 16596
imp 13697 16597
* 3972 861
s 16599
= 1265 16600
imp 16601 89
all 16602
imp 16603 89
* 1 16600
+ 16605 512
= 1098 16606
imp 16607 89
all 16608
imp 16609 89
imp 16610 89
imp 16604 16611
imp 16612 89
* 3989 861
s 16614
= 169 16615
imp 16616 89
all 16617
imp 16618 89
* 1 16615
+ 16620 17
= 1098 16621
imp 16622 89
all 16623
imp 16624 89
imp 16625 89
imp 16619 16626
imp 16627 89
* 4006 861
s 16629
= 7 16630
imp 16631 89
all 16632
imp 16633 89
* 1 16630
+ 16635 5
= 1098 16636
imp 16637 89
all 16638
imp 16639 89
imp 16640 89
imp 16634 16641
imp 16642 89
imp 16643 89
imp 16628 16644
imp 16645 89
imp 16646 89
imp 16613 16647
imp 16648 89
* 3972 739
s 16650
= 1265 16651
imp 16652 89
all 16653
imp 16654 89
* 1 16651
+ 16656 512
= 798 16657
imp 16658 89
all 16659
imp 16660 89
imp 16661 89
imp 16655 16662
imp 16663 89
* 3989 739
s 16665
= 169 16666
imp 16667 89
all 16668
imp 16669 89
* 1 16666
+ 16671 17
= 798 16672
imp 16673 89
all 16674
imp 16675 89
imp 16676 89
imp 16670 16677
imp 16678 89
* 4006 739
s 16680
= 7 16681
imp 16682 89
all 16683
imp 16684 89
* 1 16681
+ 16686 5
= 798 16687
imp 16688 89
all 16689
imp 16690 89
imp 16691 89
imp 16685 16692
imp 16693 89
imp 16694 89
imp 16679 16695
imp 16696 89
imp 16697 89
imp 16664 16698
imp 16699 89
imp 16649 16700
imp 9150 16701
imp 11225 16702
all 16703
imp 4884 2434
imp 2383 16705
imp 11229 16706
all 16707
all 16708
imp 6277 3025
imp 9208 16710
imp 11274 16711
all 16712
all 16713
all 16714
imp 9259 4884
imp 878 16716
imp 15592 16717
all 16718
all 16719
all 16720
all 16721
imp 9685 11123
imp 878 16723
imp 15608 16724
all 16725
all 16726
all 16727
all 16728
all 16729
imp 9794 986
imp 878 16731
imp 15653 16732
all 16733
all 16734
all 16735
all 16736
all 16737
all 16738
= 5134 888
imp 16740 89
all 16741
imp 16742 89
imp 16743 89
imp 886 16744
imp 16745 89
= 5134 905
imp 16747 89
all 16748
imp 16749 89
imp 16750 89
imp 903 16751
imp 16752 89
= 5134 922
imp 16754 89
all 16755
imp 16756 89
imp 16757 89
imp 920 16758
imp 16759 89
imp 16760 89
imp 16753 16761
imp 16762 89
imp 16763 89
imp 16746 16764
imp 16765 89
imp 16766 986
imp 878 16767
imp 15673 16768
all 16769
all 16770
all 16771
all 16772
all 16773
all 16774
all 16775
spec 997 739 3570
spec 16776 690 16777
spec 16739 519 16778
spec 16730 512 16779
spec 16722 364 16780
spec 16715 1 16781
spec 16709 112 16782
spec 16704 17 16783
spec 16598 5 16784
mp 13588 16785 3570
mp 1667 16786 16412
mp 1452 16787 3570
mp 1509 16428 16788
intro 16789
mp 1512 16493 16790
intro 16791
intro 16792
mp 1452 3570 3570
intro 16794
intro 16795
mp 1454 3570 16796
intro 16797
dne 16798
mp 1452 16793 16799
intro 16800
mp 1454 3570 16430
intro 16802
dne 16803
mp 1395 16801 16804
intro 16805
mp 1455 16806 3570
mp 16492 3570 16807
intro 16808
gen 16809
mp 1457 3570 16810
intro 16811
dne 16812
intro 16813
intro 16814
intro 16815
gen 16816
gen 16817
gen 16818
gen 16819
gen 16820
gen 16821
gen 16822
gen 16823
gen 16824
mp 1527 16457 16825
intro 16826
imp 318 12350
imp 121 16828
spec 214 5 3570
spec 16829 1 16830
= 665 6
imp 16832 89
all 16833
imp 16834 89
imp 16835 121
spec 306 5 3570
spec 16836 1 16837
= 168 1
imp 16839 5275
spec 110 6 3570
spec 16840 193 16841
mp 1384 16842 3570
mp 173 16838 16843
mp 108 16831 16844
spec 306 1 3570
spec 305 5 16846
= 193 6
= 6 1
imp 16849 186
spec 110 193 3570
spec 16850 6 16851
refl 6
law 16853
subst 10109 6 193 3570 16854
mp 16848 16852 16855
mp 4620 16847 16856
mp 204 16845 16857
intro 16858
gen 16859
gen 16860
mp 1387 16827 16861
intro 16862
= 7 11824
imp 16864 89
all 16865
imp 16866 89
+ 11829 5
= 798 16868
imp 16869 89
all 16870
imp 16871 89
imp 16872 89
imp 16867 16873
imp 16874 89
= 512 1
imp 16875 16876
imp 12114 16877
= 169 12147
imp 16879 89
all 16880
imp 16881 89
+ 12152 17
= 861 16883
imp 16884 89
all 16885
imp 16886 89
imp 16887 89
imp 16882 16888
imp 16889 89
= 7 12147
imp 16891 89
all 16892
imp 16893 89
+ 12152 5
= 861 16895
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
imp 16894 16900
imp 16901 89
imp 16902 104
imp 16890 16903
all 16904
* 222 861
s 16906
= 169 16907
imp 16908 89
all 16909
imp 16910 89
* 1 16907
+ 16912 17
= 1098 16913
imp 16914 89
all 16915
imp 16916 89
imp 16917 89
imp 16911 16918
imp 16919 89
= 7 16907
imp 16921 89
all 16922
imp 16923 89
+ 16912 5
= 1098 16925
imp 16926 89
all 16927
imp 16928 89
imp 16929 89
imp 16924 16930
imp 16931 89
imp 16932 104
imp 16920 16933
all 16934
all 16935
= 1733 462
imp 16937 89
all 16938
imp 16939 89
imp 16940 89
imp 460 16941
imp 16942 89
= 1733 617
imp 16944 89
all 16945
imp 16946 89
imp 16947 89
imp 616 16948
imp 16949 89
imp 16950 104
imp 16943 16951
all 16952
all 16953
all 16954
spec 630 690 3570
spec 16955 519 16956
spec 16936 1020 16957
spec 16905 364 16958
spec 16878 17 16959
mp 1281 16960 3570
mp 1333 16961 3570
mp 1364 3570 16962
= 7 11841
imp 16964 89
all 16965
imp 16966 89
+ 11846 5
= 798 16968
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
imp 16967 16973
imp 16974 89
imp 16975 10077
imp 12126 16976
= 169 12164
imp 16978 89
all 16979
imp 16980 89
+ 12169 17
= 861 16982
imp 16983 89
all 16984
imp 16985 89
imp 16986 89
imp 16981 16987
imp 16988 89
= 7 12164
imp 16990 89
all 16991
imp 16992 89
+ 12169 5
= 861 16994
imp 16995 89
all 16996
imp 16997 89
imp 16998 89
imp 16993 16999
imp 17000 89
imp 17001 104
imp 16989 17002
all 17003
spec 16936 1037 16957
spec 17004 127 17005
spec 16977 5 17006
mp 1298 17007 3570
mp 1345 17008 3570
mp 1365 3570 17009
imp 11871 11803
imp 12138 17011
imp 12236 104
imp 12194 17013
all 17014
spec 16936 1054 16957
spec 17015 112 17016
spec 17012 1 17017
mp 1315 17018 3570
mp 1357 17019 3570
mp 1366 17010 17020
intro 17021
mp 1369 16963 17022
intro 17023
intro 17024
mp 1357 3570 3570
intro 17026
intro 17027
mp 1359 3570 17028
intro 17029
dne 17030
mp 1357 17025 17031
intro 17032
mp 1345 3570 3570
intro 17034
intro 17035
mp 1359 3570 17036
intro 17037
dne 17038
mp 1345 17033 17039
intro 17040
mp 1360 3570 3570
intro 17042
intro 17043
mp 1362 3570 17044
intro 17045
dne 17046
mp 1360 17041 17047
intro 17048
mp 1333 3570 3570
intro 17050
intro 17051
mp 1362 3570 17052
intro 17053
dne 17054
mp 1333 17049 17055
intro 17056
mp 1363 17057 3570
intro 17058
mp 1315 3570 3570
intro 17060
intro 17061
mp 1317 3570 17062
intro 17063
dne 17064
mp 1315 17059 17065
intro 17066
mp 1298 3570 3570
intro 17068
intro 17069
mp 1317 3570 17070
intro 17071
dne 17072
mp 1298 17067 17073
intro 17074
mp 1318 3570 3570
intro 17076
intro 17077
mp 1320 3570 17078
intro 17079
dne 17080
mp 1318 17075 17081
intro 17082
mp 1281 3570 3570
intro 17084
intro 17085
mp 1320 3570 17086
intro 17087
dne 17088
mp 1281 17083 17089
intro 17090
mp 1321 17091 3570
intro 17092
intro 17093
gen 17094
gen 17095
gen 17096
gen 17097
gen 17098
gen 17099
gen 17100
gen 17101
gen 17102
mp 1383 16863 17103
intro 17104
= 7 11578
imp 17106 89
all 17107
imp 17108 89
+ 11583 5
= 861 17110
imp 17111 89
all 17112
imp 17113 89
imp 17114 89
imp 17109 17115
imp 17116 89
imp 17117 89
all 17118
imp 1107 89
all 17120
imp 17121 89
= 1733 257
imp 17123 89
all 17124
imp 17125 89
imp 17126 89
imp 246 17127
imp 17128 89
imp 17129 89
all 17130
imp 17131 89
all 17132
spec 274 739 3570
spec 17133 690 17134
spec 17122 2352 17135
= 7 11632
imp 17137 89
all 17138
imp 17139 89
+ 11637 5
= 1098 17141
imp 17142 89
all 17143
imp 17144 89
imp 17145 89
imp 17140 17146
imp 17147 89
* 849 1585
s 17149
* 17150 690
s 17151
= 562 17152
imp 17153 89
all 17154
imp 17155 89
* 1 17152
+ 17157 127
= 739 17158
imp 17159 89
all 17160
imp 17161 89
imp 17162 89
imp 17156 17163
imp 17164 89
= 7 17152
imp 17166 89
all 17167
imp 17168 89
+ 17157 5
= 739 17170
imp 17171 89
all 17172
imp 17173 89
imp 17174 89
imp 17169 17175
imp 17176 89
* 849 2166
s 17178
* 17179 739
s 17180
= 169 17181
imp 17182 89
all 17183
imp 17184 89
* 1 17181
+ 17186 17
= 798 17187
imp 17188 89
all 17189
imp 17190 89
imp 17191 89
imp 17185 17192
imp 17193 89
= 7 17181
imp 17195 89
all 17196
imp 17197 89
+ 17186 5
= 798 17199
imp 17200 89
all 17201
imp 17202 89
imp 17203 89
imp 17198 17204
imp 17205 89
imp 17206 104
imp 17194 17207
* 849 14554
s 17209
* 17210 798
s 17211
= 169 17212
imp 17213 89
all 17214
imp 17215 89
* 1 17212
+ 17217 17
= 861 17218
imp 17219 89
all 17220
imp 17221 89
imp 17222 89
imp 17216 17223
imp 17224 89
= 7 17212
imp 17226 89
all 17227
imp 17228 89
+ 17217 5
= 861 17230
imp 17231 89
all 17232
imp 17233 89
imp 17234 89
imp 17229 17235
imp 17236 89
imp 17237 104
imp 17225 17238
all 17239
spec 16936 1181 16957
spec 17240 1 17241
spec 17208 112 17242
* 6 739
s 17244
= 169 17245
imp 17246 89
all 17247
imp 17248 89
* 1 17245
+ 17250 17
= 798 17251
imp 17252 89
all 17253
imp 17254 89
imp 17255 89
imp 17249 17256
imp 17257 89
+ 1020 879
+ 850 10733
= 17260 1
+ 512 512
+ 512 17262
+ 127 17263
+ 127 17264
+ 127 17265
= 1 17149
= 17149 1
+ 51 51
+ 51 17269
* 17270 16282
+ 364 519
* 17270 17272
= 17273 1
+ 127 17262
+ 127 17275
+ 16282 17276
+ 519 519
+ 364 17278
+ 364 17279
+ 17272 17280
= 17281 1
+ 512 17276
+ 127 17283
+ 519 17280
+ 364 17285
= 17286 10104
= 17285 1
+ 512 17275
+ 127 17289
+ 519 17279
+ 364 17291
= 17292 10104
+ 519 10104
+ 364 10066
= 17294 17295
+ 690 8
+ 5 14605
= 17297 17298
all 17299
spec 34 512 3570
spec 17300 127 17301
spec 17296 17262 17302
refl 17290
law 17304
subst 17293 17289 17264 17303 17305
spec 17296 17275 17302
subst 17288 17290 17265 17306 17307
refl 17284
law 17309
subst 17287 17283 17265 17308 17310
+ 17272 1
= 17312 17295
+ 16302 1
+ 512 8
= 17314 17315
all 17316
spec 23 127 3570
spec 17317 512 17318
spec 17313 17276 17319
subst 17282 17284 17266 17311 17320
* 51 16282
* 17269 16282
+ 17322 17323
* 51 17272
* 17269 17272
+ 17325 17326
= 17327 1
+ 16282 17323
+ 17272 17326
= 17330 17312
= 17326 1
+ 16282 16282
+ 17272 17272
= 17334 1
+ 512 16282
+ 127 17336
+ 519 17272
+ 364 17338
= 17339 10104
spec 17296 512 17302
refl 17337
law 17342
subst 17340 17336 17275 17341 17343
spec 17313 16282 17319
subst 17335 17337 17276 17344 17345
+ 17322 17322
+ 17325 17325
= 17348 1
+ 16282 17322
+ 17272 17325
= 17351 17312
= 17325 1
* 51 127
* 51 512
+ 17354 17355
* 51 364
* 51 519
+ 17357 17358
= 17359 1
+ 127 17355
+ 364 17358
= 17362 10104
spec 56 512 3570
refl 17361
law 17365
subst 17363 17355 512 17364 17366
+ 1 17358
= 17359 17368
spec 56 127 3570
refl 17356
law 17371
subst 17369 17354 127 17370 17372
subst 17360 17361 16282 17367 17373
* 51 10104
+ 17357 55
= 17375 17376
* 51 8
* 51 5
+ 17379 55
= 17378 17380
all 17381
spec 74 51 3570
spec 17382 127 17383
spec 17377 512 17384
subst 17353 17356 16282 17374 17385
refl 17350
law 17387
subst 17352 17322 16282 17386 17388
+ 1 17325
= 17348 17390
refl 17347
law 17392
subst 17391 17322 16282 17386 17393
subst 17349 17350 17333 17389 17394
* 17269 1
+ 55 55
= 17396 17397
+ 51 5
* 17399 1
+ 55 59
= 17400 17401
all 17402
spec 80 51 3570
spec 17403 51 17404
spec 17398 16282 17405
subst 17332 17347 17333 17395 17406
subst 17332 17333 17276 17346 17407
refl 17329
law 17409
subst 17331 17323 17276 17408 17410
+ 1 17326
= 17327 17412
refl 17324
law 17414
subst 17413 17322 16282 17386 17415
subst 17328 17329 17277 17411 17416
* 17270 1
+ 55 17396
= 17418 17419
spec 17403 17269 17404
spec 17420 16282 17421
subst 17274 17324 17277 17417 17422
subst 17274 17277 17266 17321 17423
* 17270 1180
* 17270 1585
= 17426 17418
refl 17425
law 17428
subst 17427 1180 16282 16284 17429
* 1 1585
= 17149 17431
= 849 1
+ 17269 51
+ 17269 1
+ 51 216
= 17435 17436
+ 17399 1
+ 51 8
= 17438 17439
all 17440
spec 23 51 3570
spec 17441 51 17442
spec 17437 51 17443
s 17269
= 1 17434
= 17434 1
+ 17269 0
s 17448
= 17449 193
add0 17269
law 17451
refl 17449
law 17453
subst 17450 17448 17269 17452 17454
addS 17269 0
law 17456
subst 17447 17449 17445 17455 17457
refl 17434
law 17459
subst 17446 17434 17445 17458 17460
= 849 193
= 1 17269
= 17269 1
+ 51 0
s 17465
= 17466 193
add0 51
law 17468
refl 17466
law 17470
subst 17467 17465 51 17469 17471
addS 51 0
law 17473
subst 17464 17466 848 17472 17474
refl 17269
law 17476
subst 17463 17269 848 17475 17477
refl 849
law 17479
subst 17462 848 17269 17478 17480
subst 17433 17445 17434 17461 17481
subst 17433 17434 17270 17444 17482
refl 1181
law 17484
subst 17432 849 17270 17483 17485
subst 17268 17425 17271 17430 17486
subst 17268 17271 17266 17424 17487
subst 17267 1181 17266 17488 17485
+ 127 127
+ 127 17490
+ 17263 17491
+ 519 17278
+ 364 364
+ 364 17494
+ 17493 17495
= 17496 1
+ 127 17276
+ 512 17498
+ 364 17280
+ 519 17500
= 17501 1
spec 17296 17276 17302
subst 17502 17284 17266 17311 17503
+ 17262 17491
+ 512 17505
+ 17278 17495
+ 519 17507
= 17508 10066
= 17507 1
+ 127 16282
+ 127 17511
+ 512 17512
+ 364 17272
+ 364 17514
+ 519 17515
= 17516 1
+ 512 17511
+ 127 17518
+ 519 17514
+ 364 17520
= 17521 10104
= 17520 1
spec 17296 16282 17302
subst 17523 17337 17276 17344 17524
refl 17519
law 17526
subst 17522 17518 17276 17525 17527
spec 17296 17511 17302
subst 17517 17519 17498 17528 17529
+ 512 17491
+ 512 17531
+ 519 17495
+ 519 17533
= 17534 10066
= 17533 1
+ 512 17490
+ 127 17537
+ 519 17494
+ 364 17539
= 17540 10104
= 17539 1
+ 127 1180
+ 364 1585
= 17544 10104
refl 17543
law 17546
subst 17545 1180 16282 16284 17547
spec 17296 127 17302
subst 17542 17543 17511 17548 17549
refl 17538
law 17551
subst 17541 17537 17511 17550 17552
spec 17296 17490 17302
subst 17536 17538 17512 17553 17554
refl 17532
law 17556
subst 17535 17531 17512 17555 17557
+ 17278 1
+ 519 10066
= 17559 17560
+ 690 5
+ 17562 1
= 17563 17297
all 17564
spec 23 512 3570
spec 17565 512 17566
spec 17561 17491 17567
subst 17510 17532 17513 17558 17568
subst 17510 17513 17498 17530 17569
refl 17506
law 17571
subst 17509 17505 17498 17570 17572
+ 17493 1
+ 519 17559
= 17574 17575
spec 17565 17262 17566
spec 17576 17491 17577
subst 17497 17506 17499 17573 17578
subst 17497 17499 17266 17504 17579
+ 17263 879
+ 17493 10733
= 17582 17574
= 10733 1
* 17270 127
* 17270 364
= 17586 1
* 17269 127
+ 17354 17588
* 17269 364
+ 17357 17590
= 17591 1
+ 127 17588
+ 364 17590
= 17594 10104
= 17590 1
+ 17354 17354
+ 17357 17357
= 17598 1
+ 127 17354
+ 364 17357
= 17601 10104
refl 17600
law 17603
subst 17602 17354 127 17370 17604
+ 1 17357
= 17598 17606
refl 17597
law 17608
subst 17607 17354 127 17370 17609
subst 17599 17600 17490 17605 17610
spec 17398 127 17405
subst 17596 17597 17490 17611 17612
refl 17593
law 17614
subst 17595 17588 17490 17613 17615
+ 1 17590
= 17591 17617
refl 17589
law 17619
subst 17618 17354 127 17370 17620
subst 17592 17593 17491 17616 17621
spec 17420 127 17421
subst 17587 17589 17491 17622 17623
* 1 364
= 10733 17625
refl 879
law 17627
subst 17626 849 17270 17483 17628
subst 17584 17585 17491 17624 17629
refl 17581
law 17631
subst 17583 879 17491 17630 17632
+ 1 10733
= 17260 17634
= 850 1
* 17270 512
* 17270 519
= 17638 1
* 17269 512
+ 17355 17640
* 17269 519
+ 17358 17642
= 17643 1
+ 512 17640
+ 519 17642
= 17646 10066
= 17642 1
+ 17355 17355
+ 17358 17358
= 17650 1
+ 512 17355
+ 519 17358
= 17653 10066
refl 17652
law 17655
subst 17654 17355 512 17364 17656
= 17650 17368
refl 17649
law 17659
subst 17658 17355 512 17364 17660
subst 17651 17652 17262 17657 17661
spec 17398 512 17405
subst 17648 17649 17262 17662 17663
refl 17645
law 17665
subst 17647 17640 17262 17664 17666
+ 1 17642
= 17643 17668
refl 17641
law 17670
subst 17669 17355 512 17364 17671
subst 17644 17645 17263 17667 17672
spec 17420 512 17421
subst 17639 17641 17263 17673 17674
* 1 519
= 850 17676
refl 1020
law 17678
subst 17677 849 17270 17483 17679
subst 17636 17637 17263 17675 17680
refl 17259
law 17682
subst 17635 1020 17263 17681 17683
subst 17261 17581 17492 17633 17684
subst 17261 17492 17266 17580 17685
subst 17261 17266 1181 17489 17686
+ 10734 1
= 17688 1020
imp 17689 89
all 17690
imp 17691 89
+ 1021 1
= 17693 850
imp 17694 89
all 17695
imp 17696 89
+ 1011 1020
s 17698
* 17699 739
s 17700
= 7 17701
imp 17702 89
all 17703
imp 17704 89
* 1 17701
+ 17706 5
= 798 17707
imp 17708 89
all 17709
imp 17710 89
imp 17711 89
imp 17705 17712
imp 17713 89
imp 17148 17714
imp 17697 17715
spec 7231 879 3570
spec 17716 1 17717
* 849 563
+ 17719 1
= 17720 1020
imp 17721 89
all 17722
imp 17723 89
= 17688 17719
imp 17725 89
all 17726
imp 17727 89
* 849 1264
= 17693 17729
imp 17730 89
all 17731
imp 17732 89
+ 17729 1
= 17734 5
imp 17735 89
all 17736
imp 17737 89
= 17693 5
imp 17739 89
all 17740
imp 17741 89
imp 17738 17742
imp 17733 17743
+ 1266 1
= 17745 17
imp 17746 89
all 17747
imp 17748 89
= 17745 5
imp 17750 89
all 17751
imp 17752 89
imp 108 17753
imp 17749 17754
all 17755
* 849 561
spec 125 880 3570
spec 17756 17757 17758
spec 17744 10733 17759
+ 880 848
= 17761 17757
spec 17726 848 3570
+ 10734 848
= 17764 1
+ 51 17491
+ 51 17766
+ 51 17767
= 1 17719
= 17719 1
+ 51 127
* 17270 17771
+ 51 364
* 17270 17773
= 17774 1
+ 51 17490
+ 51 17776
+ 17771 17777
+ 51 17494
+ 51 17779
+ 17773 17780
= 17781 1
+ 127 17777
+ 51 17783
+ 364 17780
+ 51 17785
= 17786 216
= 17785 1
+ 127 17776
+ 51 17789
+ 364 17779
+ 51 17791
= 17792 216
+ 364 216
+ 51 10104
= 17794 17795
+ 5 6915
= 17315 17797
all 17798
spec 34 127 3570
spec 17799 51 17800
spec 17796 17490 17801
refl 17790
law 17803
subst 17793 17789 17766 17802 17804
spec 17796 17776 17801
subst 17788 17790 17767 17805 17806
refl 17784
law 17808
subst 17787 17783 17767 17807 17809
+ 17773 1
= 17811 17795
spec 17441 127 17442
spec 17812 17777 17813
subst 17782 17784 17768 17810 17814
* 51 17771
* 17269 17771
+ 17816 17817
* 51 17773
* 17269 17773
+ 17819 17820
= 17821 1
+ 17771 17817
+ 17773 17820
= 17824 17811
= 17820 1
+ 17771 17771
+ 17773 17773
= 17828 1
+ 127 17771
+ 51 17830
+ 364 17773
+ 51 17832
= 17833 216
spec 17796 127 17801
refl 17831
law 17836
subst 17834 17830 17776 17835 17837
spec 17812 17771 17813
subst 17829 17831 17777 17838 17839
+ 17816 17816
+ 17819 17819
= 17842 1
+ 17771 17816
+ 17773 17819
= 17845 17811
= 17819 1
* 51 51
+ 17848 17354
+ 17848 17357
= 17850 1
+ 51 17354
+ 51 17357
= 17853 216
refl 17852
law 17855
subst 17854 17354 127 17370 17856
= 17850 17606
spec 56 51 3570
refl 17849
law 17860
subst 17858 17848 51 17859 17861
subst 17851 17852 17771 17857 17862
* 51 216
+ 17848 55
= 17864 17865
spec 17382 51 17383
spec 17866 127 17867
subst 17847 17849 17771 17863 17868
refl 17844
law 17870
subst 17846 17816 17771 17869 17871
+ 1 17819
= 17842 17873
refl 17841
law 17875
subst 17874 17816 17771 17869 17876
subst 17843 17844 17827 17872 17877
spec 17398 17771 17405
subst 17826 17841 17827 17878 17879
subst 17826 17827 17777 17840 17880
refl 17823
law 17882
subst 17825 17817 17777 17881 17883
+ 1 17820
= 17821 17885
refl 17818
law 17887
subst 17886 17816 17771 17869 17888
subst 17822 17823 17778 17884 17889
spec 17420 17771 17421
subst 17775 17818 17778 17890 17891
subst 17775 17778 17768 17815 17892
* 17270 561
* 17270 563
= 17895 17418
= 563 1
+ 127 51
+ 1 364
= 10104 17899
spec 15 127 3570
spec 17900 51 17901
+ 364 51
= 1 17903
= 17903 1
+ 127 0
s 17906
+ 364 0
s 17908
= 17909 193
add0 127
law 17911
refl 17907
law 17913
subst 17910 17906 127 17912 17914
addS 127 0
law 17916
subst 17905 17907 561 17915 17917
refl 17898
law 17919
subst 17904 17898 561 17918 17920
subst 17897 17898 17771 17902 17921
refl 17894
law 17923
subst 17896 561 17771 17922 17924
* 1 563
= 17719 17926
refl 17757
law 17928
subst 17927 849 17270 17483 17929
subst 17770 17894 17772 17925 17930
subst 17770 17772 17768 17893 17931
subst 17769 17757 17768 17932 17929
+ 17766 17269
+ 51 17495
+ 17935 17269
= 17936 1
+ 17491 17269
+ 51 17938
+ 17495 17269
+ 51 17940
= 17941 216
= 17940 1
+ 17490 17269
+ 127 17944
+ 17494 17269
+ 364 17946
= 17947 10104
= 17946 1
+ 51 17771
+ 127 17950
+ 51 17773
+ 364 17952
= 17953 1
spec 17796 17771 17801
subst 17954 17831 17777 17838 17955
+ 127 17269
+ 127 17957
+ 364 17269
+ 364 17959
= 17960 10104
= 17959 1
+ 51 17898
+ 51 17903
= 17964 216
refl 17963
law 17966
subst 17965 17898 17771 17902 17967
spec 17796 51 17801
subst 17962 17963 17950 17968 17969
refl 17958
law 17971
subst 17961 17957 17950 17970 17972
+ 17494 1
+ 364 10104
= 17974 17975
spec 17317 127 17318
spec 17976 17269 17977
subst 17949 17958 17951 17973 17978
subst 17949 17951 17777 17956 17979
refl 17945
law 17981
subst 17948 17944 17777 17980 17982
+ 17495 1
+ 364 17974
= 17984 17985
spec 17317 17490 17318
spec 17986 17269 17987
subst 17943 17945 17783 17983 17988
subst 17943 17783 17767 17807 17989
refl 17939
law 17991
subst 17942 17938 17767 17990 17992
+ 17935 1
+ 51 17984
= 17994 17995
spec 17441 17491 17442
spec 17996 17269 17997
subst 17937 17939 17768 17993 17998
+ 17766 848
+ 17935 848
= 18001 17994
refl 18000
law 18003
subst 18002 848 17269 17478 18004
+ 1 848
= 17764 18006
= 10734 1
+ 17491 51
+ 17495 51
= 18010 1
+ 17490 51
+ 127 18012
+ 17494 51
+ 364 18014
= 18015 10104
= 18014 1
+ 127 17898
+ 364 17903
= 18019 10104
refl 18018
law 18021
subst 18020 17898 17771 17902 18022
spec 17976 51 17977
subst 18017 18018 17830 18023 18024
subst 18017 17830 17776 17835 18025
refl 18013
law 18027
subst 18016 18012 17776 18026 18028
spec 17986 51 17987
subst 18011 18013 17789 18029 18030
subst 18011 17789 17766 17802 18031
s 17491
= 1 18010
+ 17491 0
s 18035
+ 17495 0
s 18037
= 18038 193
add0 17491
law 18040
refl 18036
law 18042
subst 18039 18035 17491 18041 18043
addS 17491 0
law 18045
subst 18011 18036 18033 18044 18046
refl 18009
law 18048
subst 18034 18009 18033 18047 18049
= 10734 193
refl 880
law 18052
subst 18051 879 17491 17630 18053
subst 18008 18033 18009 18050 18054
subst 18008 18009 17766 18032 18055
refl 17761
law 18057
subst 18007 880 17766 18056 18058
subst 17765 18000 17934 18005 18059
subst 17765 17934 17768 17999 18060
subst 17765 17768 17757 17933 18061
mp 17762 17763 18062
intro 18063
mp 17728 17760 18064
+ 849 1
= 18066 849
imp 18067 89
all 18068
imp 18069 89
= 17734 1396
imp 18071 89
all 18072
imp 18073 89
imp 13547 18074
imp 18070 18075
+ 3769 1
= 18077 1396
imp 18078 89
all 18079
imp 18080 89
imp 108 18081
imp 18070 18082
all 18083
= 18066 112
imp 18085 89
all 18086
imp 18087 89
= 18077 148
imp 18089 89
all 18090
imp 18091 89
imp 108 18092
imp 18088 18093
all 18094
all 18095
spec 157 849 3570
spec 18096 849 18097
spec 18084 561 18098
spec 18076 364 18099
spec 92 849 3570
mp 18070 18100 18101
mp 14085 18102 3570
mp 17724 18065 18103
mp 17692 17718 18104
mp 17117 18105 3570
subst 17258 17259 1181 17687 18106
mp 17177 17243 18107
mp 17165 18108 3570
subst 17148 1 112 18109 3570
mp 11591 3570 18110
intro 18111
gen 18112
mp 17119 17136 18113
intro 18114
dne 18115
mp 1143 3570 18116
= 7 11593
imp 18118 89
all 18119
imp 18120 89
+ 11598 5
= 861 18122
imp 18123 89
all 18124
imp 18125 89
imp 18126 89
imp 18121 18127
imp 18128 89
imp 18129 89
all 18130
spec 17122 3988 17135
= 7 11647
imp 18133 89
all 18134
imp 18135 89
+ 11652 5
= 1098 18137
imp 18138 89
all 18139
imp 18140 89
imp 18141 89
imp 18136 18142
imp 18143 89
+ 17149 51
s 18145
* 18146 690
s 18147
= 665 18148
imp 18149 89
all 18150
imp 18151 89
* 1 18148
+ 18153 112
= 739 18154
imp 18155 89
all 18156
imp 18157 89
imp 18158 89
imp 18152 18159
imp 18160 89
= 7 18148
imp 18162 89
all 18163
imp 18164 89
+ 18153 5
= 739 18166
imp 18167 89
all 18168
imp 18169 89
imp 18170 89
imp 18165 18171
imp 18172 89
+ 17178 51
s 18174
* 18175 739
s 18176
= 169 18177
imp 18178 89
all 18179
imp 18180 89
* 1 18177
+ 18182 17
= 798 18183
imp 18184 89
all 18185
imp 18186 89
imp 18187 89
imp 18181 18188
imp 18189 89
= 7 18177
imp 18191 89
all 18192
imp 18193 89
+ 18182 5
= 798 18195
imp 18196 89
all 18197
imp 18198 89
imp 18199 89
imp 18194 18200
imp 18201 89
imp 18202 104
imp 18190 18203
+ 17209 51
s 18205
* 18206 798
s 18207
= 169 18208
imp 18209 89
all 18210
imp 18211 89
* 1 18208
+ 18213 17
= 861 18214
imp 18215 89
all 18216
imp 18217 89
imp 18218 89
imp 18212 18219
imp 18220 89
= 7 18208
imp 18222 89
all 18223
imp 18224 89
+ 18213 5
= 861 18226
imp 18227 89
all 18228
imp 18229 89
imp 18230 89
imp 18225 18231
imp 18232 89
imp 18233 104
imp 18221 18234
all 18235
spec 16936 1198 16957
spec 18236 1 18237
spec 18204 17 18238
+ 1020 896
+ 850 10750
= 18241 1
+ 51 17266
= 1 18145
= 18145 1
+ 17266 51
+ 364 17493
+ 364 18247
+ 364 18248
+ 18249 51
= 18250 1
+ 51 17265
+ 127 18252
spec 17796 17265 17801
+ 17265 51
+ 127 18255
+ 18248 51
+ 364 18257
= 18258 10104
= 18257 1
+ 51 17264
+ 127 18261
spec 17796 17264 17801
+ 17264 51
+ 127 18264
+ 18247 51
+ 364 18266
= 18267 10104
= 18266 1
+ 51 17263
+ 127 18270
spec 17796 17263 17801
+ 17263 51
+ 127 18273
+ 17493 51
+ 364 18275
= 18276 10104
= 18275 1
+ 51 17262
+ 512 18279
+ 519 216
+ 51 10066
= 18281 18282
spec 17300 51 17301
spec 18283 17262 18284
+ 17262 51
+ 512 18286
+ 17278 51
+ 519 18288
= 18289 10066
= 18288 1
+ 51 512
+ 512 18292
spec 18283 512 18284
+ 512 51
+ 512 18295
+ 519 51
+ 519 18297
= 18298 10066
spec 10068 51 10069
refl 18296
law 18301
subst 18299 18295 18292 18300 18302
spec 17561 51 17567
subst 18291 18296 18293 18303 18304
subst 18291 18293 18279 18294 18305
refl 18287
law 18307
subst 18290 18286 18279 18306 18308
spec 17576 51 17577
subst 18278 18287 18280 18309 18310
subst 18278 18280 18270 18285 18311
refl 18274
law 18313
subst 18277 18273 18270 18312 18314
+ 18247 1
+ 364 17574
= 18316 18317
spec 17317 17263 17318
spec 18318 51 18319
subst 18269 18274 18271 18315 18320
subst 18269 18271 18261 18272 18321
refl 18265
law 18323
subst 18268 18264 18261 18322 18324
+ 18248 1
+ 364 18316
= 18326 18327
spec 17317 17264 17318
spec 18328 51 18329
subst 18260 18265 18262 18325 18330
subst 18260 18262 18252 18263 18331
refl 18256
law 18333
subst 18259 18255 18252 18332 18334
+ 18249 1
+ 364 18326
= 18336 18337
spec 17317 17265 17318
spec 18338 51 18339
subst 18251 18256 18253 18335 18340
subst 18251 18253 18243 18254 18341
+ 1 51
= 18145 18343
refl 1198
law 18345
subst 18344 1181 17266 17488 18346
subst 18245 18246 18243 18342 18347
subst 18244 1198 18243 18348 18346
+ 17263 17766
+ 17493 17935
= 18351 1
+ 51 17498
+ 512 18353
+ 51 17500
+ 519 18355
= 18356 1
+ 51 17499
+ 51 17501
= 18359 216
refl 18358
law 18361
subst 18360 17499 17266 17504 18362
spec 18283 17498 18284
subst 18357 18358 18243 18363 18364
+ 17262 17766
+ 512 18366
+ 17278 17935
+ 519 18368
= 18369 10066
= 18368 1
+ 51 17512
+ 512 18372
+ 51 17515
+ 519 18374
= 18375 1
+ 51 17513
+ 51 17516
= 18378 216
refl 18377
law 18380
subst 18379 17513 17498 17530 18381
spec 18283 17512 18284
subst 18376 18377 18353 18382 18383
+ 512 17766
+ 512 18385
+ 519 17935
+ 519 18387
= 18388 10066
= 18387 1
+ 51 17531
+ 51 17533
= 18392 216
refl 18391
law 18394
subst 18393 17531 17512 17555 18395
spec 18283 17491 18284
subst 18390 18391 18372 18396 18397
refl 18386
law 18399
subst 18389 18385 18372 18398 18400
spec 17561 17766 17567
subst 18371 18386 18373 18401 18402
subst 18371 18373 18353 18384 18403
refl 18367
law 18405
subst 18370 18366 18353 18404 18406
spec 17576 17766 17577
subst 18352 18367 18354 18407 18408
subst 18352 18354 18243 18365 18409
+ 17263 896
+ 17493 10750
= 18412 17574
= 10750 1
= 10750 18343
refl 896
law 18416
subst 18415 879 17491 17630 18417
subst 18414 18009 17766 18032 18418
refl 18411
law 18420
subst 18413 896 17766 18419 18421
+ 1 10750
= 18241 18423
refl 18240
law 18425
subst 18424 1020 17263 17681 18426
subst 18242 18411 18350 18422 18427
subst 18242 18350 18243 18410 18428
subst 18242 18243 1198 18349 18429
+ 10751 1
= 18431 1020
imp 18432 89
all 18433
imp 18434 89
+ 1038 1
= 18436 850
imp 18437 89
all 18438
imp 18439 89
+ 1011 1037
s 18441
* 18442 739
s 18443
= 7 18444
imp 18445 89
all 18446
imp 18447 89
* 1 18444
+ 18449 5
= 798 18450
imp 18451 89
all 18452
imp 18453 89
imp 18454 89
imp 18448 18455
imp 18456 89
imp 18144 18457
imp 18440 18458
spec 7231 896 3570
spec 18459 1 18460
= 18431 17719
imp 18462 89
all 18463
imp 18464 89
= 18436 17729
imp 18466 89
all 18467
imp 18468 89
= 18436 5
imp 18470 89
all 18471
imp 18472 89
imp 17738 18473
imp 18469 18474
+ 1283 1
= 18476 17
imp 18477 89
all 18478
imp 18479 89
= 18476 5
imp 18481 89
all 18482
imp 18483 89
imp 108 18484
imp 18480 18485
all 18486
spec 125 897 3570
spec 18487 17757 18488
spec 18475 10733 18489
+ 897 51
= 18491 17757
spec 18463 51 3570
+ 10751 51
= 18494 1
+ 17767 51
+ 51 17935
+ 18497 51
= 18498 1
+ 17766 51
+ 51 18500
+ 17935 51
+ 51 18502
= 18503 216
= 18502 1
+ 51 18009
+ 51 18010
= 18507 216
refl 18506
law 18509
subst 18508 18009 17766 18032 18510
spec 17996 51 17997
subst 18505 18506 17767 18511 18512
refl 18501
law 18514
subst 18504 18500 17767 18513 18515
+ 18497 1
+ 51 17994
= 18517 18518
spec 17441 17766 17442
spec 18519 51 18520
subst 18499 18501 17768 18516 18521
= 18494 18343
= 10751 1
s 17766
= 1 18502
+ 17766 0
s 18527
+ 17935 0
s 18529
= 18530 193
add0 17766
law 18532
refl 18528
law 18534
subst 18531 18527 17766 18533 18535
addS 17766 0
law 18537
subst 18505 18528 18525 18536 18538
refl 18500
law 18540
subst 18526 18500 18525 18539 18541
= 10751 193
refl 897
law 18544
subst 18543 896 17766 18419 18545
subst 18524 18525 18500 18542 18546
subst 18524 18500 17767 18513 18547
refl 18491
law 18549
subst 18523 897 17767 18548 18550
subst 18495 18496 17768 18522 18551
subst 18495 17768 17757 17933 18552
mp 18492 18493 18553
intro 18554
mp 18465 18490 18555
mp 17724 18556 18103
mp 18435 18461 18557
mp 18129 18558 3570
subst 17258 18240 1198 18430 18559
mp 18173 18239 18560
mp 18161 18561 3570
subst 18144 1 17 18562 3570
mp 11606 3570 18563
intro 18564
gen 18565
mp 18131 18132 18566
intro 18567
dne 18568
mp 1158 3570 18569
all 11622
spec 17122 4005 17135
= 169 11608
imp 18573 89
all 18574
imp 18575 89
+ 11613 17
= 861 18577
imp 18578 89
all 18579
imp 18580 89
imp 18581 89
imp 18576 18582
imp 18583 89
+ 17149 848
s 18585
* 18586 690
s 18587
= 169 18588
imp 18589 89
all 18590
imp 18591 89
* 1 18588
+ 18593 17
= 739 18594
imp 18595 89
all 18596
imp 18597 89
imp 18598 89
imp 18592 18599
imp 18600 89
= 7 18588
imp 18602 89
all 18603
imp 18604 89
+ 18593 5
= 739 18606
imp 18607 89
all 18608
imp 18609 89
imp 18610 89
imp 18605 18611
imp 18612 89
+ 17178 848
s 18614
* 18615 739
s 18616
= 169 18617
imp 18618 89
all 18619
imp 18620 89
* 1 18617
+ 18622 17
= 798 18623
imp 18624 89
all 18625
imp 18626 89
imp 18627 89
imp 18621 18628
imp 18629 89
= 7 18617
imp 18631 89
all 18632
imp 18633 89
+ 18622 5
= 798 18635
imp 18636 89
all 18637
imp 18638 89
imp 18639 89
imp 18634 18640
imp 18641 89
imp 18642 104
imp 18630 18643
+ 17209 848
s 18645
* 18646 798
s 18647
= 169 18648
imp 18649 89
all 18650
imp 18651 89
* 1 18648
+ 18653 17
= 861 18654
imp 18655 89
all 18656
imp 18657 89
imp 18658 89
imp 18652 18659
imp 18660 89
= 7 18648
imp 18662 89
all 18663
imp 18664 89
+ 18653 5
= 861 18666
imp 18667 89
all 18668
imp 18669 89
imp 18670 89
imp 18665 18671
imp 18672 89
imp 18673 104
imp 18661 18674
all 18675
spec 16936 1215 16957
spec 18676 1 18677
spec 18644 5 18678
+ 1020 913
+ 850 10767
= 18681 1
+ 51 18243
= 1 18585
= 18585 1
+ 17266 17269
+ 18249 17269
= 18687 1
+ 51 18252
+ 127 18689
+ 51 18248
+ 51 18691
+ 364 18692
= 18693 1
+ 51 18253
+ 364 18691
+ 51 18696
= 18697 216
refl 18695
law 18699
subst 18698 18253 18243 18254 18700
spec 17796 18252 17801
subst 18694 18695 18683 18701 18702
+ 17265 17269
+ 127 18704
+ 18248 17269
+ 364 18706
= 18707 10104
= 18706 1
+ 51 18261
+ 127 18710
+ 51 18247
+ 51 18712
+ 364 18713
= 18714 1
+ 51 18262
+ 364 18712
+ 51 18717
= 18718 216
refl 18716
law 18720
subst 18719 18262 18252 18263 18721
spec 17796 18261 17801
subst 18715 18716 18689 18722 18723
+ 17264 17269
+ 127 18725
+ 18247 17269
+ 364 18727
= 18728 10104
= 18727 1
+ 51 18270
+ 127 18731
+ 51 17493
+ 51 18733
+ 364 18734
= 18735 1
+ 51 18271
+ 364 18733
+ 51 18738
= 18739 216
refl 18737
law 18741
subst 18740 18271 18261 18272 18742
spec 17796 18270 17801
subst 18736 18737 18710 18743 18744
+ 17263 17269
+ 127 18746
+ 17493 17269
+ 364 18748
= 18749 10104
= 18748 1
+ 51 18279
+ 512 18752
+ 51 17278
+ 51 18754
+ 519 18755
= 18756 1
+ 51 18280
+ 519 18754
+ 51 18759
= 18760 216
refl 18758
law 18762
subst 18761 18280 18270 18285 18763
spec 18283 18279 18284
subst 18757 18758 18731 18764 18765
+ 17262 17269
+ 512 18767
+ 17278 17269
+ 519 18769
= 18770 10066
= 18769 1
+ 51 18292
+ 512 18773
+ 51 519
+ 51 18775
+ 519 18776
= 18777 1
+ 51 18293
+ 519 18775
+ 51 18780
= 18781 216
refl 18779
law 18783
subst 18782 18293 18279 18294 18784
spec 18283 18292 18284
subst 18778 18779 18752 18785 18786
+ 512 17269
+ 512 18788
+ 519 17269
+ 519 18790
= 18791 10066
= 18790 1
+ 51 18295
+ 51 18297
= 18795 216
refl 18794
law 18797
subst 18796 18295 18292 18300 18798
spec 18283 51 18284
subst 18793 18794 18773 18799 18800
refl 18789
law 18802
subst 18792 18788 18773 18801 18803
spec 17561 17269 17567
subst 18772 18789 18774 18804 18805
subst 18772 18774 18752 18787 18806
refl 18768
law 18808
subst 18771 18767 18752 18807 18809
spec 17576 17269 17577
subst 18751 18768 18753 18810 18811
subst 18751 18753 18731 18766 18812
refl 18747
law 18814
subst 18750 18746 18731 18813 18815
spec 18318 17269 18319
subst 18730 18747 18732 18816 18817
subst 18730 18732 18710 18745 18818
refl 18726
law 18820
subst 18729 18725 18710 18819 18821
spec 18328 17269 18329
subst 18709 18726 18711 18822 18823
subst 18709 18711 18689 18724 18824
refl 18705
law 18826
subst 18708 18704 18689 18825 18827
spec 18338 17269 18339
subst 18688 18705 18690 18828 18829
subst 18688 18690 18683 18703 18830
+ 17266 848
+ 18249 848
= 18833 18336
refl 18832
law 18835
subst 18834 848 17269 17478 18836
= 18585 18006
refl 1215
law 18839
subst 18838 1181 17266 17488 18840
subst 18685 18832 18686 18837 18841
subst 18685 18686 18683 18831 18842
subst 18684 1215 18683 18843 18840
+ 17263 17767
+ 17493 18497
= 18846 1
+ 51 18353
+ 512 18848
+ 51 18355
+ 519 18850
= 18851 1
+ 51 18354
+ 51 18356
= 18854 216
refl 18853
law 18856
subst 18855 18354 18243 18365 18857
spec 18283 18353 18284
subst 18852 18853 18683 18858 18859
+ 17262 17767
+ 512 18861
+ 17278 18497
+ 519 18863
= 18864 10066
= 18863 1
+ 51 18372
+ 512 18867
+ 51 18374
+ 519 18869
= 18870 1
+ 51 18373
+ 51 18375
= 18873 216
refl 18872
law 18875
subst 18874 18373 18353 18384 18876
spec 18283 18372 18284
subst 18871 18872 18848 18877 18878
+ 512 17767
+ 512 18880
+ 519 18497
+ 519 18882
= 18883 10066
= 18882 1
+ 51 18385
+ 51 18387
= 18887 216
refl 18886
law 18889
subst 18888 18385 18372 18398 18890
spec 18283 17766 18284
subst 18885 18886 18867 18891 18892
refl 18881
law 18894
subst 18884 18880 18867 18893 18895
spec 17561 17767 17567
subst 18866 18881 18868 18896 18897
subst 18866 18868 18848 18879 18898
refl 18862
law 18900
subst 18865 18861 18848 18899 18901
spec 17576 17767 17577
subst 18847 18862 18849 18902 18903
subst 18847 18849 18683 18860 18904
+ 17263 913
+ 17493 10767
= 18907 17574
= 10767 1
+ 17491 848
+ 17495 848
= 18911 17984
refl 18910
law 18913
subst 18912 848 17269 17478 18914
= 10767 18006
refl 913
law 18917
subst 18916 879 17491 17630 18918
subst 18909 18910 17938 18915 18919
subst 18909 17938 17767 17990 18920
refl 18906
law 18922
subst 18908 913 17767 18921 18923
+ 1 10767
= 18681 18925
refl 18680
law 18927
subst 18926 1020 17263 17681 18928
subst 18682 18906 18845 18924 18929
subst 18682 18845 18683 18905 18930
subst 18682 18683 1215 18844 18931
+ 10768 1
= 18933 1020
imp 18934 89
all 18935
imp 18936 89
+ 1055 1
= 18938 850
imp 18939 89
all 18940
imp 18941 89
+ 1011 1054
s 18943
* 18944 739
s 18945
= 7 18946
imp 18947 89
all 18948
imp 18949 89
* 1 18946
+ 18951 5
= 798 18952
imp 18953 89
all 18954
imp 18955 89
imp 18956 89
imp 18950 18957
imp 18958 89
imp 11675 18959
imp 18942 18960
spec 7231 913 3570
spec 18961 1 18962
= 18933 17719
imp 18964 89
all 18965
imp 18966 89
= 18938 17729
imp 18968 89
all 18969
imp 18970 89
= 18938 5
imp 18972 89
all 18973
imp 18974 89
imp 17738 18975
imp 18971 18976
+ 1300 1
= 18978 17
imp 18979 89
all 18980
imp 18981 89
= 18978 5
imp 18983 89
all 18984
imp 18985 89
imp 108 18986
imp 18982 18987
all 18988
spec 125 914 3570
spec 18989 17757 18990
spec 18977 10733 18991
+ 914 0
= 18993 17757
spec 18965 0 3570
+ 10768 0
= 18996 1
+ 17768 0
add0 17768
law 18999
+ 1 0
= 18996 19001
= 10768 1
s 17767
= 1 18498
+ 17767 0
s 19006
+ 18497 0
s 19008
= 19009 193
add0 17767
law 19011
refl 19007
law 19013
subst 19010 19006 17767 19012 19014
addS 17767 0
law 19016
subst 18499 19007 19004 19015 19017
refl 18496
law 19019
subst 19005 18496 19004 19018 19020
= 10768 193
refl 914
law 19023
subst 19022 913 17767 18921 19024
subst 19003 19004 18496 19021 19025
subst 19003 18496 17768 18522 19026
refl 18993
law 19028
subst 19002 914 17768 19027 19029
subst 18997 18998 17768 19000 19030
subst 18997 17768 17757 17933 19031
mp 18994 18995 19032
intro 19033
mp 18967 18992 19034
mp 17724 19035 18103
mp 18937 18963 19036
mp 11621 19037 3570
subst 17258 18680 1215 18932 19038
mp 18613 18679 19039
mp 18601 19040 3570
subst 11675 1 5 19041 3570
mp 18584 3570 19042
intro 19043
gen 19044
mp 18571 18572 19045
intro 19046
dne 19047
mp 1173 18570 19048
intro 19049
mp 1176 18117 19050
intro 19051
intro 19052
mp 1231 3570 3570
intro 19054
intro 19055
mp 1233 3570 19056
intro 19057
dne 19058
mp 1231 19053 19059
intro 19060
mp 1214 3570 3570
intro 19062
intro 19063
mp 1233 3570 19064
intro 19065
dne 19066
mp 1214 19061 19067
intro 19068
mp 1234 3570 3570
intro 19070
intro 19071
mp 1236 3570 19072
intro 19073
dne 19074
mp 1234 19069 19075
intro 19076
mp 1197 3570 3570
intro 19078
intro 19079
mp 1236 3570 19080
intro 19081
dne 19082
mp 1197 19077 19083
intro 19084
mp 1237 19085 3570
intro 19086
intro 19087
intro 19088
gen 19089
gen 19090
gen 19091
gen 19092
gen 19093
gen 19094
gen 19095
gen 19096
gen 19097
gen 19098
mp 1263 17105 19099
intro 19100
* 6 690
s 19102
= 562 19103
imp 19104 89
all 19105
imp 19106 89
* 1 19103
+ 19108 127
= 739 19109
imp 19110 89
all 19111
imp 19112 89
imp 19113 89
imp 19107 19114
imp 19115 89
+ 10733 2352
+ 364 112
* 849 19118
= 17259 1
+ 112 17495
+ 112 19121
+ 112 19122
= 1 1181
= 1181 1
+ 112 364
* 17270 19126
= 17271 1
+ 112 17494
+ 112 19129
+ 19126 19130
= 17277 1
+ 364 19130
+ 112 19133
= 17284 128
= 17283 1
+ 364 19129
+ 112 19137
= 17290 128
+ 512 128
+ 127 6915
= 19140 19141
+ 519 8
+ 5 10066
= 19143 19144
all 19145
spec 34 364 3570
spec 19146 112 19147
spec 19142 17494 19148
refl 19138
law 19150
subst 19139 19137 19121 19149 19151
spec 19142 19129 19148
subst 19136 19138 19122 19152 19153
refl 19134
law 19155
subst 19135 19133 19122 19154 19156
+ 16282 1
= 19158 19141
+ 475 1
+ 364 8
= 19160 19161
all 19162
spec 23 112 3570
spec 19163 364 19164
spec 19159 19130 19165
subst 19132 19134 19123 19157 19166
* 51 19126
* 17269 19126
+ 19168 19169
= 17324 1
+ 19126 19169
= 17329 19158
= 17323 1
+ 19126 19126
= 17333 1
+ 364 19126
+ 112 19177
= 17337 128
spec 19142 364 19148
refl 19178
law 19181
subst 19179 19177 19129 19180 19182
spec 19159 19126 19165
subst 19176 19178 19130 19183 19184
+ 19168 19168
= 17347 1
+ 19126 19168
= 17350 19158
= 17322 1
* 51 112
+ 19191 17357
= 17356 1
+ 112 17357
= 17361 128
spec 56 364 3570
refl 19194
law 19197
subst 19195 17357 364 19196 19198
+ 1 17355
= 17356 19200
spec 56 112 3570
refl 19192
law 19203
subst 19201 19191 112 19202 19204
subst 19193 19194 19126 19199 19205
* 51 128
+ 17354 55
= 19207 19208
spec 17382 112 17383
spec 19209 364 19210
subst 19190 19192 19126 19206 19211
refl 19188
law 19213
subst 19189 19168 19126 19212 19214
+ 1 17322
= 17347 19216
refl 19186
law 19218
subst 19217 19168 19126 19212 19219
subst 19187 19188 19175 19215 19220
spec 17398 19126 17405
subst 19174 19186 19175 19221 19222
subst 19174 19175 19130 19185 19223
refl 19172
law 19225
subst 19173 19169 19130 19224 19226
+ 1 17323
= 17324 19228
refl 19170
law 19230
subst 19229 19168 19126 19212 19231
subst 19171 19172 19131 19227 19232
spec 17420 19126 17421
subst 19128 19170 19131 19233 19234
subst 19128 19131 19123 19167 19235
* 17270 19118
= 17425 17418
= 6915 10076
spec 15 364 3570
spec 19239 112 19240
refl 19237
law 19242
subst 19238 19118 19126 19241 19243
* 1 1180
= 1181 19245
refl 19119
law 19247
subst 19246 849 17270 17483 19248
subst 19125 19237 19127 19244 19249
subst 19125 19127 19123 19236 19250
subst 19124 19119 19123 19251 19248
+ 112 112
+ 112 19253
+ 17495 19254
= 17492 1
+ 112 19130
+ 364 19257
= 17499 1
spec 19142 19130 19148
subst 19259 19134 19123 19157 19260
+ 17494 19254
+ 364 19262
= 17506 6915
= 17505 1
+ 112 19126
+ 112 19266
+ 364 19267
= 17513 1
+ 364 19266
+ 112 19270
= 17519 128
= 17518 1
spec 19142 19126 19148
subst 19273 19178 19130 19183 19274
refl 19271
law 19276
subst 19272 19270 19130 19275 19277
spec 19142 19266 19148
subst 19269 19271 19257 19278 19279
+ 364 19254
+ 364 19281
= 17532 6915
= 17531 1
+ 364 19253
+ 112 19285
= 17538 128
= 17537 1
+ 112 19118
= 17543 128
refl 19289
law 19291
subst 19290 19118 19126 19241 19292
spec 19142 112 19148
subst 19288 19289 19266 19293 19294
refl 19286
law 19296
subst 19287 19285 19266 19295 19297
spec 19142 19253 19148
subst 19284 19286 19267 19298 19299
refl 19282
law 19301
subst 19283 19281 19267 19300 19302
+ 17262 1
+ 512 6915
= 19304 19305
+ 9270 1
= 19307 19143
all 19308
spec 23 364 3570
spec 19309 364 19310
spec 19306 19254 19311
subst 19265 19282 19268 19303 19312
subst 19265 19268 19257 19280 19313
refl 19263
law 19315
subst 19264 19262 19257 19314 19316
+ 17263 1
+ 512 19304
= 19318 19319
spec 19309 17494 19310
spec 19320 19254 19321
subst 19256 19263 19258 19317 19322
subst 19256 19258 19123 19261 19323
+ 17495 2352
= 17581 19318
= 879 1
* 17270 112
= 17585 1
* 17269 112
+ 19191 19330
= 17589 1
+ 112 19330
= 17593 128
= 17588 1
+ 19191 19191
= 17597 1
+ 112 19191
= 17600 128
refl 19338
law 19340
subst 19339 19191 112 19202 19341
+ 1 17354
= 17597 19343
refl 19336
law 19345
subst 19344 19191 112 19202 19346
subst 19337 19338 19253 19342 19347
spec 17398 112 17405
subst 19335 19336 19253 19348 19349
refl 19333
law 19351
subst 19334 19330 19253 19350 19352
+ 1 17588
= 17589 19354
refl 19331
law 19356
subst 19355 19191 112 19202 19357
subst 19332 19333 19254 19353 19358
spec 17420 112 17421
subst 19329 19331 19254 19359 19360
* 1 127
= 879 19362
refl 2352
law 19364
subst 19363 849 17270 17483 19365
subst 19327 19328 19254 19361 19366
refl 19325
law 19368
subst 19326 2352 19254 19367 19369
+ 1 879
= 17259 19371
= 1020 1
= 17637 1
= 17641 1
= 17645 6915
= 17640 1
= 17649 1
= 17652 6915
refl 17601
law 19380
subst 19379 17357 364 19196 19381
= 17649 19200
refl 17598
law 19384
subst 19383 17357 364 19196 19385
subst 19378 17601 17494 19382 19386
spec 17398 364 17405
subst 19377 17598 17494 19387 19388
refl 17594
law 19390
subst 19376 17590 17494 19389 19391
+ 1 17640
= 17641 19393
refl 17591
law 19395
subst 19394 17357 364 19196 19396
subst 19375 17594 17495 19392 19397
spec 17420 364 17421
subst 19374 17591 17495 19398 19399
* 1 512
= 1020 19401
refl 10733
law 19403
subst 19402 849 17270 17483 19404
subst 19373 17586 17495 19400 19405
refl 19117
law 19407
subst 19372 10733 17495 19406 19408
subst 19120 19325 19255 19370 19409
subst 19120 19255 19123 19324 19410
subst 19120 19123 19119 19252 19411
+ 880 1
= 19413 10733
imp 19414 89
all 19415
imp 19416 89
s 17260
* 19418 690
s 19419
= 7 19420
imp 19421 89
all 19422
imp 19423 89
* 1 19420
+ 19425 5
= 739 19426
imp 19427 89
all 19428
imp 19429 89
imp 19430 89
imp 19424 19431
imp 19432 89
imp 17117 19433
imp 17692 19434
spec 1127 2352 3570
spec 19435 17 19436
+ 17757 1
= 19438 10733
imp 19439 89
all 19440
imp 19441 89
= 19413 17757
imp 19443 89
all 19444
imp 19445 89
= 17720 5
imp 19447 89
all 19448
imp 19449 89
= 17688 5
imp 19451 89
all 19452
imp 19453 89
imp 19450 19454
imp 17728 19455
= 17693 17
imp 19457 89
all 19458
imp 19459 89
imp 108 17742
imp 19460 19461
all 19462
* 849 222
spec 125 3972 3570
spec 19463 19464 19465
spec 19456 879 19466
+ 3972 848
= 19468 19464
spec 19444 848 3570
= 17761 1
+ 51 19254
+ 51 19472
+ 51 19473
= 1 17757
= 17757 1
+ 51 112
* 17270 19477
= 17772 1
+ 51 19253
+ 51 19480
+ 19477 19481
= 17778 1
+ 112 19481
+ 51 19484
= 17784 216
= 17783 1
+ 112 19480
+ 51 19488
= 17790 216
+ 127 216
+ 51 128
= 19491 19492
+ 5 10104
= 19161 19494
all 19495
spec 34 112 3570
spec 19496 51 19497
spec 19493 19253 19498
refl 19489
law 19500
subst 19490 19488 19472 19499 19501
spec 19493 19480 19498
subst 19487 19489 19473 19502 19503
refl 19485
law 19505
subst 19486 19484 19473 19504 19506
+ 17771 1
= 19508 19492
spec 17441 112 17442
spec 19509 19481 19510
subst 19483 19485 19474 19507 19511
* 51 19477
* 17269 19477
+ 19513 19514
= 17818 1
+ 19477 19514
= 17823 19508
= 17817 1
+ 19477 19477
= 17827 1
+ 112 19477
+ 51 19522
= 17831 216
spec 19493 112 19498
refl 19523
law 19526
subst 19524 19522 19480 19525 19527
spec 19509 19477 19510
subst 19521 19523 19481 19528 19529
+ 19513 19513
= 17841 1
+ 19477 19513
= 17844 19508
= 17816 1
+ 17848 19191
= 17849 1
+ 51 19191
= 17852 216
refl 19538
law 19540
subst 19539 19191 112 19202 19541
= 17849 19343
refl 19536
law 19544
subst 19543 17848 51 17859 19545
subst 19537 19538 19477 19542 19546
spec 17866 112 17867
subst 19535 19536 19477 19547 19548
refl 19533
law 19550
subst 19534 19513 19477 19549 19551
+ 1 17816
= 17841 19553
refl 19531
law 19555
subst 19554 19513 19477 19549 19556
subst 19532 19533 19520 19552 19557
spec 17398 19477 17405
subst 19519 19531 19520 19558 19559
subst 19519 19520 19481 19530 19560
refl 19517
law 19562
subst 19518 19514 19481 19561 19563
+ 1 17817
= 17818 19565
refl 19515
law 19567
subst 19566 19513 19477 19549 19568
subst 19516 19517 19482 19564 19569
spec 17420 19477 17421
subst 19479 19515 19482 19570 19571
subst 19479 19482 19474 19512 19572
* 17270 222
= 17894 17418
= 561 1
+ 112 51
+ 1 127
= 128 19578
spec 15 112 3570
spec 19579 51 19580
= 1 17898
= 17898 1
+ 112 0
s 19584
= 17907 193
add0 112
law 19587
refl 19585
law 19589
subst 19586 19584 112 19588 19590
addS 112 0
law 19592
subst 19583 19585 222 19591 19593
refl 19577
law 19595
subst 19582 19577 222 19594 19596
subst 19576 19577 19477 19581 19597
refl 19574
law 19599
subst 19575 222 19477 19598 19600
* 1 561
= 17757 19602
refl 19464
law 19604
subst 19603 849 17270 17483 19605
subst 19476 19574 19478 19601 19606
subst 19476 19478 19474 19573 19607
subst 19475 19464 19474 19608 19605
+ 19472 17269
= 17934 1
+ 19254 17269
+ 51 19612
= 17939 216
= 17938 1
+ 19253 17269
+ 112 19616
= 17945 128
= 17944 1
+ 51 19477
+ 112 19620
= 17951 1
spec 19493 19477 19498
subst 19622 19523 19481 19528 19623
+ 112 17269
+ 112 19625
= 17958 128
= 17957 1
+ 51 19577
= 17963 216
refl 19629
law 19631
subst 19630 19577 19477 19581 19632
spec 19493 51 19498
subst 19628 19629 19620 19633 19634
refl 19626
law 19636
subst 19627 19625 19620 19635 19637
+ 17490 1
+ 127 128
= 19639 19640
spec 19163 112 19164
spec 19641 17269 19642
subst 19619 19626 19621 19638 19643
subst 19619 19621 19481 19624 19644
refl 19617
law 19646
subst 19618 19616 19481 19645 19647
+ 17491 1
+ 127 19639
= 19649 19650
spec 19163 19253 19164
spec 19651 17269 19652
subst 19615 19617 19484 19648 19653
subst 19615 19484 19473 19504 19654
refl 19613
law 19656
subst 19614 19612 19473 19655 19657
+ 17766 1
+ 51 19649
= 19659 19660
spec 17441 19254 17442
spec 19661 17269 19662
subst 19611 19613 19474 19658 19663
+ 19472 848
= 18000 19659
refl 19665
law 19667
subst 19666 848 17269 17478 19668
= 17761 18006
= 880 1
+ 19254 51
= 18009 1
+ 19253 51
+ 112 19674
= 18013 128
= 18012 1
+ 112 19577
= 18018 128
refl 19678
law 19680
subst 19679 19577 19477 19581 19681
spec 19641 51 19642
subst 19677 19678 19522 19682 19683
subst 19677 19522 19480 19525 19684
refl 19675
law 19686
subst 19676 19674 19480 19685 19687
spec 19651 51 19652
subst 19673 19675 19488 19688 19689
subst 19673 19488 19472 19499 19690
s 19254
= 1 18009
+ 19254 0
s 19694
= 18036 193
add0 19254
law 19697
refl 19695
law 19699
subst 19696 19694 19254 19698 19700
addS 19254 0
law 19702
subst 19673 19695 19692 19701 19703
refl 19672
law 19705
subst 19693 19672 19692 19704 19706
= 880 193
refl 3972
law 19709
subst 19708 2352 19254 19367 19710
subst 19671 19692 19672 19707 19711
subst 19671 19672 19472 19691 19712
refl 19468
law 19714
subst 19670 3972 19472 19713 19715
subst 19471 19665 19610 19669 19716
subst 19471 19610 19474 19664 19717
subst 19471 19474 19464 19609 19718
mp 19469 19470 19719
intro 19720
mp 19446 19467 19721
= 17720 1396
imp 19723 89
all 19724
imp 19725 89
imp 6922 19726
imp 18070 19727
spec 18084 222 18098
spec 19728 127 19729
mp 18070 19730 18101
mp 878 19731 3570
mp 19442 19722 19732
mp 19417 19437 19733
mp 1143 19734 3570
subst 19116 19117 19119 19412 19735
mp 1197 3570 19736
= 665 19103
imp 19738 89
all 19739
imp 19740 89
+ 19108 112
= 739 19742
imp 19743 89
all 19744
imp 19745 89
imp 19746 89
imp 19741 19747
imp 19748 89
+ 10733 3988
+ 19119 51
= 18240 1
+ 51 19123
= 1 1198
= 1198 1
+ 19123 51
= 18246 1
+ 51 19122
+ 112 19758
spec 19493 19122 19498
+ 19122 51
+ 112 19761
= 18256 128
= 18255 1
+ 51 19121
+ 112 19765
spec 19493 19121 19498
+ 19121 51
+ 112 19768
= 18265 128
= 18264 1
+ 112 17935
spec 19493 17495 19498
+ 112 18010
= 18274 128
= 18273 1
+ 512 216
+ 51 6915
= 19777 19778
spec 19146 51 19147
spec 19779 17494 19780
= 18287 6915
= 18286 1
spec 19779 364 19780
= 18296 6915
spec 19239 51 19240
refl 18019
law 19787
subst 19785 17903 17773 19786 19788
spec 19306 51 19311
subst 19783 18019 17832 19789 19790
subst 19783 17832 17779 19784 19791
refl 18015
law 19793
subst 19782 18014 17779 19792 19794
spec 19320 51 19321
subst 19776 18015 17791 19795 19796
subst 19776 17791 17935 19781 19797
refl 19774
law 19799
subst 19775 18010 17935 19798 19800
+ 17264 1
+ 127 19318
= 19802 19803
spec 19163 17495 19164
spec 19804 51 19805
subst 19771 19774 19772 19801 19806
subst 19771 19772 19765 19773 19807
refl 19769
law 19809
subst 19770 19768 19765 19808 19810
+ 17265 1
+ 127 19802
= 19812 19813
spec 19163 19121 19164
spec 19814 51 19815
subst 19764 19769 19766 19811 19816
subst 19764 19766 19758 19767 19817
refl 19762
law 19819
subst 19763 19761 19758 19818 19820
+ 17266 1
+ 127 19812
= 19822 19823
spec 19163 19122 19164
spec 19824 51 19825
subst 19757 19762 19759 19821 19826
subst 19757 19759 19753 19760 19827
= 1198 18343
refl 19751
law 19830
subst 19829 19119 19123 19251 19831
subst 19755 19756 19753 19828 19832
subst 19754 19751 19753 19833 19831
+ 17495 19472
= 18350 1
+ 51 19257
+ 364 19837
= 18354 1
+ 51 19258
= 18358 216
refl 19840
law 19842
subst 19841 19258 19123 19261 19843
spec 19779 19257 19780
subst 19839 19840 19753 19844 19845
+ 17494 19472
+ 364 19847
= 18367 6915
= 18366 1
+ 51 19267
+ 364 19851
= 18373 1
+ 51 19268
= 18377 216
refl 19854
law 19856
subst 19855 19268 19257 19280 19857
spec 19779 19267 19780
subst 19853 19854 19837 19858 19859
+ 364 19472
+ 364 19861
= 18386 6915
= 18385 1
+ 51 19281
= 18391 216
refl 19865
law 19867
subst 19866 19281 19267 19300 19868
spec 19779 19254 19780
subst 19864 19865 19851 19869 19870
refl 19862
law 19872
subst 19863 19861 19851 19871 19873
spec 19306 19472 19311
subst 19850 19862 19852 19874 19875
subst 19850 19852 19837 19860 19876
refl 19848
law 19878
subst 19849 19847 19837 19877 19879
spec 19320 19472 19321
subst 19836 19848 19838 19880 19881
subst 19836 19838 19753 19846 19882
+ 17495 3988
= 18411 19318
= 896 1
= 896 18343
refl 3988
law 19888
subst 19887 2352 19254 19367 19889
subst 19886 19672 19472 19691 19890
refl 19884
law 19892
subst 19885 3988 19472 19891 19893
+ 1 896
= 18240 19895
refl 19750
law 19897
subst 19896 10733 17495 19406 19898
subst 19752 19884 19835 19894 19899
subst 19752 19835 19753 19883 19900
subst 19752 19753 19751 19834 19901
+ 897 1
= 19903 10733
imp 19904 89
all 19905
imp 19906 89
s 18241
* 19908 690
s 19909
= 7 19910
imp 19911 89
all 19912
imp 19913 89
* 1 19910
+ 19915 5
= 739 19916
imp 19917 89
all 19918
imp 19919 89
imp 19920 89
imp 19914 19921
imp 19922 89
imp 18129 19923
imp 18435 19924
spec 1127 3988 3570
spec 19925 5 19926
= 19903 17757
imp 19928 89
all 19929
imp 19930 89
= 18431 5
imp 19932 89
all 19933
imp 19934 89
imp 19450 19935
imp 18465 19936
= 18436 17
imp 19938 89
all 19939
imp 19940 89
imp 108 18473
imp 19941 19942
all 19943
spec 125 3989 3570
spec 19944 19464 19945
spec 19937 879 19946
+ 3989 51
= 19948 19464
spec 19929 51 3570
= 18491 1
+ 19473 51
= 18496 1
+ 19472 51
+ 51 19954
= 18501 216
= 18500 1
+ 51 19672
= 18506 216
refl 19958
law 19960
subst 19959 19672 19472 19691 19961
spec 19661 51 19662
subst 19957 19958 19473 19962 19963
refl 19955
law 19965
subst 19956 19954 19473 19964 19966
+ 17767 1
+ 51 19659
= 19968 19969
spec 17441 19472 17442
spec 19970 51 19971
subst 19953 19955 19474 19967 19972
= 18491 18343
= 897 1
s 19472
= 1 18500
+ 19472 0
s 19978
= 18528 193
add0 19472
law 19981
refl 19979
law 19983
subst 19980 19978 19472 19982 19984
addS 19472 0
law 19986
subst 19957 19979 19976 19985 19987
refl 19954
law 19989
subst 19977 19954 19976 19988 19990
= 897 193
refl 3989
law 19993
subst 19992 3988 19472 19891 19994
subst 19975 19976 19954 19991 19995
subst 19975 19954 19473 19964 19996
refl 19948
law 19998
subst 19974 3989 19473 19997 19999
subst 19951 19952 19474 19973 20000
subst 19951 19474 19464 19609 20001
mp 19949 19950 20002
intro 20003
mp 19931 19947 20004
mp 19442 20005 19732
mp 19907 19927 20006
mp 1158 20007 3570
subst 19749 19750 19751 19902 20008
mp 1214 3570 20009
= 169 19103
imp 20011 89
all 20012
imp 20013 89
+ 19108 17
= 739 20015
imp 20016 89
all 20017
imp 20018 89
imp 20019 89
imp 20014 20020
imp 20021 89
+ 10733 4005
+ 19119 848
= 18680 1
+ 51 19753
= 1 1215
= 1215 1
+ 19123 17269
= 18686 1
+ 51 19758
+ 112 20031
= 18690 1
+ 51 19759
= 18695 216
refl 20034
law 20036
subst 20035 19759 19753 19760 20037
spec 19493 19758 19498
subst 20033 20034 20026 20038 20039
+ 19122 17269
+ 112 20041
= 18705 128
= 18704 1
+ 51 19765
+ 112 20045
= 18711 1
+ 51 19766
= 18716 216
refl 20048
law 20050
subst 20049 19766 19758 19767 20051
spec 19493 19765 19498
subst 20047 20048 20031 20052 20053
+ 19121 17269
+ 112 20055
= 18726 128
= 18725 1
+ 112 18497
= 18732 1
+ 51 19772
= 18737 216
refl 20061
law 20063
subst 20062 19772 19765 19773 20064
spec 19493 17935 19498
subst 20060 20061 20045 20065 20066
+ 112 17940
= 18747 128
= 18746 1
= 18753 1
= 18758 216
refl 17792
law 20073
subst 20072 17791 17935 19781 20074
spec 19779 17779 19780
subst 20071 17792 18497 20075 20076
= 18768 6915
= 18767 1
= 18774 1
= 18779 216
refl 17833
law 20082
subst 20081 17832 17779 19784 20083
spec 19779 17773 19780
subst 20080 17833 17780 20084 20085
= 18789 6915
= 18788 1
= 18794 216
refl 17964
law 20090
subst 20089 17903 17773 19786 20091
spec 19779 51 19780
subst 20088 17964 17952 20092 20093
refl 17960
law 20095
subst 20087 17959 17952 20094 20096
spec 19306 17269 19311
subst 20079 17960 17953 20097 20098
subst 20079 17953 17780 20086 20099
refl 17947
law 20101
subst 20078 17946 17780 20100 20102
spec 19320 17269 19321
subst 20070 17947 17785 20103 20104
subst 20070 17785 18497 20077 20105
refl 20068
law 20107
subst 20069 17940 18497 20106 20108
spec 19804 17269 19805
subst 20058 20068 20059 20109 20110
subst 20058 20059 20045 20067 20111
refl 20056
law 20113
subst 20057 20055 20045 20112 20114
spec 19814 17269 19815
subst 20044 20056 20046 20115 20116
subst 20044 20046 20031 20054 20117
refl 20042
law 20119
subst 20043 20041 20031 20118 20120
spec 19824 17269 19825
subst 20030 20042 20032 20121 20122
subst 20030 20032 20026 20040 20123
+ 19123 848
= 18832 19822
refl 20125
law 20127
subst 20126 848 17269 17478 20128
= 1215 18006
refl 20024
law 20131
subst 20130 19119 19123 19251 20132
subst 20028 20125 20029 20129 20133
subst 20028 20029 20026 20124 20134
subst 20027 20024 20026 20135 20132
+ 17495 19473
= 18845 1
+ 51 19837
+ 364 20139
= 18849 1
+ 51 19838
= 18853 216
refl 20142
law 20144
subst 20143 19838 19753 19846 20145
spec 19779 19837 19780
subst 20141 20142 20026 20146 20147
+ 17494 19473
+ 364 20149
= 18862 6915
= 18861 1
+ 51 19851
+ 364 20153
= 18868 1
+ 51 19852
= 18872 216
refl 20156
law 20158
subst 20157 19852 19837 19860 20159
spec 19779 19851 19780
subst 20155 20156 20139 20160 20161
+ 364 19473
+ 364 20163
= 18881 6915
= 18880 1
+ 51 19861
= 18886 216
refl 20167
law 20169
subst 20168 19861 19851 19871 20170
spec 19779 19472 19780
subst 20166 20167 20153 20171 20172
refl 20164
law 20174
subst 20165 20163 20153 20173 20175
spec 19306 19473 19311
subst 20152 20164 20154 20176 20177
subst 20152 20154 20139 20162 20178
refl 20150
law 20180
subst 20151 20149 20139 20179 20181
spec 19320 19473 19321
subst 20138 20150 20140 20182 20183
subst 20138 20140 20026 20148 20184
+ 17495 4005
= 18906 19318
= 913 1
+ 19254 848
= 18910 19649
refl 20189
law 20191
subst 20190 848 17269 17478 20192
= 913 18006
refl 4005
law 20195
subst 20194 2352 19254 19367 20196
subst 20188 20189 19612 20193 20197
subst 20188 19612 19473 19655 20198
refl 20186
law 20200
subst 20187 4005 19473 20199 20201
+ 1 913
= 18680 20203
refl 20023
law 20205
subst 20204 10733 17495 19406 20206
subst 20025 20186 20137 20202 20207
subst 20025 20137 20026 20185 20208
subst 20025 20026 20024 20136 20209
+ 914 1
= 20211 10733
imp 20212 89
all 20213
imp 20214 89
s 18681
* 20216 690
s 20217
= 7 20218
imp 20219 89
all 20220
imp 20221 89
* 1 20218
+ 20223 5
= 739 20224
imp 20225 89
all 20226
imp 20227 89
imp 20228 89
imp 20222 20229
imp 20230 89
imp 11621 20231
imp 18937 20232
spec 1127 4005 3570
spec 20233 1 20234
= 20211 17757
imp 20236 89
all 20237
imp 20238 89
= 18933 5
imp 20240 89
all 20241
imp 20242 89
imp 19450 20243
imp 18967 20244
= 18938 17
imp 20246 89
all 20247
imp 20248 89
imp 108 18975
imp 20249 20250
all 20251
spec 125 4006 3570
spec 20252 19464 20253
spec 20245 879 20254
+ 4006 0
= 20256 19464
spec 20237 0 3570
= 18993 1
+ 19474 0
add0 19474
law 20261
= 18993 19001
= 914 1
s 19473
= 1 18496
+ 19473 0
s 20267
= 19007 193
add0 19473
law 20270
refl 20268
law 20272
subst 20269 20267 19473 20271 20273
addS 19473 0
law 20275
subst 19953 20268 20265 20274 20276
refl 19952
law 20278
subst 20266 19952 20265 20277 20279
= 914 193
refl 4006
law 20282
subst 20281 4005 19473 20199 20283
subst 20264 20265 19952 20280 20284
subst 20264 19952 19474 19973 20285
refl 20256
law 20287
subst 20263 4006 19474 20286 20288
subst 20259 20260 19474 20262 20289
subst 20259 19474 19464 19609 20290
mp 20257 20258 20291
intro 20292
mp 20239 20255 20293
mp 19442 20294 19732
mp 20215 20235 20295
mp 1173 20296 3570
subst 20022 20023 20024 20210 20297
mp 1231 20010 20298
intro 20299
mp 1234 19737 20300
intro 20301
intro 20302
mp 1173 3570 3570
intro 20304
intro 20305
mp 1175 3570 20306
intro 20307
dne 20308
mp 1173 20303 20309
intro 20310
mp 1158 3570 3570
intro 20312
intro 20313
mp 1175 3570 20314
intro 20315
dne 20316
mp 1158 20311 20317
intro 20318
mp 1176 3570 3570
intro 20320
intro 20321
mp 1178 3570 20322
intro 20323
dne 20324
mp 1176 20319 20325
intro 20326
mp 1143 3570 3570
intro 20328
intro 20329
mp 1178 3570 20330
intro 20331
dne 20332
mp 1143 20327 20333
intro 20334
mp 1179 20335 3570
intro 20336
intro 20337
intro 20338
gen 20339
gen 20340
gen 20341
gen 20342
gen 20343
gen 20344
gen 20345
gen 20346
gen 20347
gen 20348
mp 1250 19101 20349
intro 20350
imp 1018 89
imp 1036 20352
imp 20353 89
imp 20354 89
all 20355
imp 20356 89
imp 20357 89
all 20358
* 1266 5
s 20360
= 665 20361
imp 20362 89
all 20363
imp 20364 89
* 1 20361
+ 20366 112
= 17 20367
imp 20368 89
all 20369
imp 20370 89
imp 20371 89
imp 20365 20372
imp 20373 89
imp 870 264
imp 7236 20375
all 20376
all 20377
imp 20378 89
imp 20374 20379
imp 20380 89
imp 20381 89
all 20382
imp 20383 89
imp 20384 89
all 20385
imp 20386 89
imp 1107 264
imp 683 20388
all 20389
all 20390
imp 20391 89
imp 679 20392
imp 20393 89
imp 20394 89
all 20395
imp 20396 89
imp 20397 89
all 20398
imp 20399 89
all 20400
= 1733 692
imp 20402 89
all 20403
imp 20404 89
imp 20405 89
imp 689 20406
imp 20407 89
imp 20408 264
imp 683 20409
all 20410
all 20411
imp 20412 89
imp 679 20413
imp 20414 89
imp 20415 89
all 20416
imp 20417 89
imp 20418 89
all 20419
imp 20420 89
all 20421
all 20422
spec 715 364 3570
spec 20423 127 20424
spec 20401 2352 20425
spec 20387 17 20426
= 1265 20361
imp 20428 89
all 20429
imp 20430 89
+ 20366 512
= 17 20432
imp 20433 89
all 20434
imp 20435 89
imp 20436 89
imp 20431 20437
imp 20438 89
* 1283 5
s 20440
= 1019 20441
imp 20442 89
all 20443
imp 20444 89
* 1 20441
+ 20446 364
= 17 20447
imp 20448 89
all 20449
imp 20450 89
imp 20451 89
imp 20445 20452
imp 20453 89
* 1300 5
s 20455
= 562 20456
imp 20457 89
all 20458
imp 20459 89
* 1 20456
+ 20461 127
= 17 20462
imp 20463 89
all 20464
imp 20465 89
imp 20466 89
imp 20460 20467
imp 20468 89
imp 20469 89
imp 20454 20470
imp 20471 89
imp 20472 89
imp 20439 20473
imp 20474 89
imp 20475 89
imp 20378 20476
imp 20477 89
imp 20478 89
all 20479
imp 20480 89
imp 20481 89
all 20482
imp 20483 89
imp 7379 20388
all 20485
all 20486
* 11822 5
s 20488
= 1726 20489
imp 20490 89
all 20491
imp 20492 89
* 1 20489
+ 20494 519
= 17 20495
imp 20496 89
all 20497
imp 20498 89
imp 20499 89
imp 20493 20500
imp 20501 89
* 11839 5
s 20503
= 1265 20504
imp 20505 89
all 20506
imp 20507 89
* 1 20504
+ 20509 512
= 17 20510
imp 20511 89
all 20512
imp 20513 89
imp 20514 89
imp 20508 20515
imp 20516 89
* 11856 5
s 20518
= 1019 20519
imp 20520 89
all 20521
imp 20522 89
* 1 20519
+ 20524 364
= 17 20525
imp 20526 89
all 20527
imp 20528 89
imp 20529 89
imp 20523 20530
imp 20531 89
imp 20532 89
imp 20517 20533
imp 20534 89
imp 20535 89
imp 20502 20536
imp 20537 89
imp 20538 89
imp 20487 20539
imp 20540 89
imp 20541 89
all 20542
imp 20543 89
imp 20544 89
all 20545
imp 20546 89
= 169 12266
imp 20548 89
all 20549
imp 20550 89
imp 2945 264
imp 20551 20552
all 20553
all 20554
imp 20555 89
imp 20517 20556
imp 20557 89
imp 20558 89
all 20559
imp 20560 89
imp 20561 89
all 20562
* 12162 5
s 20564
= 665 20565
imp 20566 89
all 20567
imp 20568 89
* 1 20565
+ 20570 112
= 17 20571
imp 20572 89
all 20573
imp 20574 89
imp 20575 89
imp 20569 20576
imp 20577 89
= 169 12376
imp 20579 89
all 20580
imp 20581 89
imp 528 264
imp 20582 20583
all 20584
all 20585
imp 20586 89
imp 20578 20587
imp 20588 89
imp 20589 89
all 20590
imp 20591 89
imp 20592 89
all 20593
imp 20594 89
= 739 692
imp 20596 89
all 20597
imp 20598 89
imp 20599 89
imp 689 20600
imp 20601 89
imp 20602 264
imp 683 20603
all 20604
all 20605
imp 20606 89
imp 679 20607
imp 20608 89
imp 20609 89
all 20610
imp 20611 89
imp 20612 89
all 20613
imp 20614 89
all 20615
all 20616
spec 715 5 3570
spec 20617 1 20618
spec 713 10750 20619
spec 20595 112 20620
imp 7210 264
imp 7538 20622
all 20623
all 20624
* 12145 5
s 20626
= 3721 20627
imp 20628 89
all 20629
imp 20630 89
* 1 20627
+ 20632 690
= 17 20633
imp 20634 89
all 20635
imp 20636 89
imp 20637 89
imp 20631 20638
imp 20639 89
= 1726 20565
imp 20641 89
all 20642
imp 20643 89
+ 20570 519
= 17 20645
imp 20646 89
all 20647
imp 20648 89
imp 20649 89
imp 20644 20650
imp 20651 89
* 12179 5
s 20653
= 1265 20654
imp 20655 89
all 20656
imp 20657 89
* 1 20654
+ 20659 512
= 17 20660
imp 20661 89
all 20662
imp 20663 89
imp 20664 89
imp 20658 20665
imp 20666 89
imp 20667 89
imp 20652 20668
imp 20669 89
imp 20670 89
imp 20640 20671
imp 20672 89
imp 20673 89
imp 20625 20674
imp 20675 89
imp 20676 89
all 20677
imp 20678 89
imp 20679 89
all 20680
imp 20681 89
imp 7251 264
imp 7627 20683
all 20684
all 20685
* 12250 5
s 20687
= 4574 20688
imp 20689 89
all 20690
imp 20691 89
* 1 20688
+ 20693 739
= 17 20694
imp 20695 89
all 20696
imp 20697 89
imp 20698 89
imp 20692 20699
imp 20700 89
* 12267 5
s 20702
= 3721 20703
imp 20704 89
all 20705
imp 20706 89
* 1 20703
+ 20708 690
= 17 20709
imp 20710 89
all 20711
imp 20712 89
imp 20713 89
imp 20707 20714
imp 20715 89
* 12284 5
s 20717
= 1726 20718
imp 20719 89
all 20720
imp 20721 89
* 1 20718
+ 20723 519
= 17 20724
imp 20725 89
all 20726
imp 20727 89
imp 20728 89
imp 20722 20729
imp 20730 89
imp 20731 89
imp 20716 20732
imp 20733 89
imp 20734 89
imp 20701 20735
imp 20736 89
imp 20737 89
imp 20686 20738
imp 20739 89
imp 20740 89
all 20741
imp 20742 89
imp 20743 89
all 20744
imp 20745 89
= 169 12495
imp 20747 89
all 20748
imp 20749 89
imp 20750 20552
all 20751
all 20752
imp 20753 89
imp 20731 20754
imp 20755 89
imp 20756 89
all 20757
imp 20758 89
imp 20759 89
all 20760
* 12394 5
s 20762
= 665 20763
imp 20764 89
all 20765
imp 20766 89
* 1 20763
+ 20768 112
= 17 20769
imp 20770 89
all 20771
imp 20772 89
imp 20773 89
imp 20767 20774
imp 20775 89
= 169 12605
imp 20777 89
all 20778
imp 20779 89
imp 20780 20583
all 20781
all 20782
imp 20783 89
imp 20776 20784
imp 20785 89
imp 20786 89
all 20787
imp 20788 89
imp 20789 89
all 20790
imp 20791 89
spec 713 1299 20619
spec 20792 127 20793
imp 7394 264
imp 11320 20795
all 20796
all 20797
* 12360 5
s 20799
= 4690 20800
imp 20801 89
all 20802
imp 20803 89
* 1 20800
+ 20805 798
= 17 20806
imp 20807 89
all 20808
imp 20809 89
imp 20810 89
imp 20804 20811
imp 20812 89
* 12377 5
s 20814
= 4574 20815
imp 20816 89
all 20817
imp 20818 89
* 1 20815
+ 20820 739
= 17 20821
imp 20822 89
all 20823
imp 20824 89
imp 20825 89
imp 20819 20826
imp 20827 89
= 3721 20763
imp 20829 89
all 20830
imp 20831 89
+ 20768 690
= 17 20833
imp 20834 89
all 20835
imp 20836 89
imp 20837 89
imp 20832 20838
imp 20839 89
imp 20840 89
imp 20828 20841
imp 20842 89
imp 20843 89
imp 20813 20844
imp 20845 89
imp 20846 89
imp 20798 20847
imp 20848 89
imp 20849 89
all 20850
imp 20851 89
imp 20852 89
all 20853
imp 20854 89
imp 7553 264
imp 11371 20856
all 20857
all 20858
* 12462 5
s 20860
= 4775 20861
imp 20862 89
all 20863
imp 20864 89
* 1 20861
+ 20866 861
= 17 20867
imp 20868 89
all 20869
imp 20870 89
imp 20871 89
imp 20865 20872
imp 20873 89
* 12479 5
s 20875
= 4690 20876
imp 20877 89
all 20878
imp 20879 89
* 1 20876
+ 20881 798
= 17 20882
imp 20883 89
all 20884
imp 20885 89
imp 20886 89
imp 20880 20887
imp 20888 89
* 12496 5
s 20890
= 4574 20891
imp 20892 89
all 20893
imp 20894 89
* 1 20891
+ 20896 739
= 17 20897
imp 20898 89
all 20899
imp 20900 89
imp 20901 89
imp 20895 20902
imp 20903 89
imp 20904 89
imp 20889 20905
imp 20906 89
imp 20907 89
imp 20874 20908
imp 20909 89
imp 20910 89
imp 20859 20911
imp 20912 89
imp 20913 89
all 20914
imp 20915 89
imp 20916 89
all 20917
imp 20918 89
= 364 257
imp 20920 89
all 20921
imp 20922 89
imp 20923 89
imp 246 20924
imp 20925 89
imp 7394 20926
imp 11320 20927
all 20928
all 20929
= 112 20806
imp 20931 89
all 20932
imp 20933 89
imp 20934 89
imp 20804 20935
imp 20936 89
= 112 20821
imp 20938 89
all 20939
imp 20940 89
imp 20941 89
imp 20819 20942
imp 20943 89
= 112 20833
imp 20945 89
all 20946
imp 20947 89
imp 20948 89
imp 20832 20949
imp 20950 89
imp 20951 89
imp 20944 20952
imp 20953 89
imp 20954 89
imp 20937 20955
imp 20956 89
imp 20957 89
imp 20930 20958
imp 20959 89
imp 20960 89
all 20961
imp 20962 89
spec 20917 5 3570
spec 20961 1 3570
= 665 12605
imp 20966 89
all 20967
imp 20968 89
* 222 512
s 20970
= 7 20971
imp 20972 89
all 20973
imp 20974 89
* 1 20971
+ 20976 5
= 519 20977
imp 20978 89
all 20979
imp 20980 89
imp 20981 89
imp 20975 20982
imp 20983 89
imp 20984 624
imp 20969 20985
= 169 12712
imp 20987 89
all 20988
imp 20989 89
imp 699 2945
imp 20990 20991
all 20992
spec 20993 5 3570
spec 20986 1 20994
+ 7554 1
= 20996 12495
imp 20997 89
all 20998
imp 20999 89
= 665 7643
imp 21001 89
all 21002
imp 21003 89
+ 7643 1
= 21005 5
imp 21006 89
all 21007
imp 21008 89
imp 21009 5275
imp 21004 21010
= 562 17
imp 21012 89
all 21013
imp 21014 89
= 562 5
imp 21016 89
all 21017
imp 21018 89
imp 108 21019
imp 21015 21020
all 21021
spec 125 6 3570
spec 21022 7395 21023
spec 21011 12393 21024
mp 7627 21025 3570
= 12393 12393
spec 20998 848 3570
refl 12393
law 21029
mp 21027 21028 21030
intro 21031
mp 21000 21026 21032
mp 20750 20995 21033
= 169 12478
imp 21035 89
all 21036
imp 21037 89
= 665 12588
imp 21039 89
all 21040
imp 21041 89
* 222 690
s 21043
= 7 21044
imp 21045 89
all 21046
imp 21047 89
* 1 21044
+ 21049 5
= 739 21050
imp 21051 89
all 21052
imp 21053 89
imp 21054 89
imp 21048 21055
imp 21056 89
imp 21057 20984
imp 21042 21058
= 169 12695
imp 21060 89
all 21061
imp 21062 89
imp 21063 3323
all 21064
spec 21065 5 3570
spec 21059 1 21066
= 20996 12478
imp 21068 89
all 21069
imp 21070 89
spec 21011 12376 21024
mp 7627 21072 3570
= 12376 12376
spec 21069 51 3570
refl 12376
law 21076
mp 21074 21075 21077
intro 21078
mp 21071 21073 21079
mp 21038 21067 21080
* 222 2050
s 21082
= 7 21083
imp 21084 89
all 21085
imp 21086 89
* 1 21083
+ 21088 5
= 2492 21089
imp 21090 89
all 21091
imp 21092 89
imp 21093 89
imp 21087 21094
imp 21095 89
imp 21096 21057
imp 21004 21097
imp 7553 807
imp 11371 21099
all 21100
spec 21101 5 3570
spec 21098 1 21102
mp 7627 21103 3570
mp 7251 21104 3570
mp 699 21081 21105
mp 2945 21034 21106
intro 21107
intro 21108
gen 21109
gen 21110
mp 20686 3570 21111
* 12250 112
s 21113
= 4574 21114
imp 21115 89
all 21116
imp 21117 89
* 1 21114
+ 21119 739
= 127 21120
imp 21121 89
all 21122
imp 21123 89
imp 21124 89
imp 21118 21125
imp 21126 89
+ 12250 1
= 21128 12283
imp 21129 89
all 21130
imp 21131 89
+ 12360 1
= 21133 12393
imp 21134 89
all 21135
imp 21136 89
* 12360 127
s 21138
= 7 21139
imp 21140 89
all 21141
imp 21142 89
* 1 21139
+ 21144 5
= 364 21145
imp 21146 89
all 21147
imp 21148 89
imp 21149 89
imp 21143 21150
imp 21151 89
* 12360 17
s 21153
= 7 21154
imp 21155 89
all 21156
imp 21157 89
* 1 21154
+ 21159 5
= 112 21160
imp 21161 89
all 21162
imp 21163 89
imp 21164 89
imp 21158 21165
imp 21166 89
imp 21152 21167
imp 21137 21168
spec 20752 7211 3570
spec 21169 690 21170
+ 12145 51
= 21172 12178
spec 21130 51 3570
+ 12250 51
= 21175 1
+ 739 739
+ 739 21177
+ 51 21178
+ 51 21179
= 1 12283
= 12283 1
+ 21178 17269
+ 798 798
+ 798 21184
+ 21185 17269
= 21186 1
+ 51 21177
+ 51 21188
+ 739 21189
+ 51 21184
+ 51 21191
+ 798 21192
= 21193 1
+ 739 21188
+ 51 21195
+ 798 21191
+ 51 21197
= 21198 216
+ 798 216
+ 51 15062
= 21200 21201
+ 861 8
+ 861 1
+ 5 21204
= 21203 21205
all 21206
spec 34 739 3570
spec 21207 51 21208
spec 21202 21177 21209
refl 21196
law 21211
subst 21199 21195 21179 21210 21212
spec 21202 21188 21209
subst 21194 21196 21180 21213 21214
+ 21177 17269
+ 739 21216
+ 21184 17269
+ 798 21218
= 21219 15062
= 21218 1
+ 51 739
+ 51 21222
+ 739 21223
+ 51 798
+ 51 21225
+ 798 21226
= 21227 1
+ 739 21222
+ 51 21229
+ 798 21225
+ 51 21231
= 21232 216
spec 21202 739 21209
refl 21230
law 21235
subst 21233 21229 21188 21234 21236
spec 21202 21222 21209
subst 21228 21230 21189 21237 21238
+ 739 17269
+ 739 21240
+ 798 17269
+ 798 21242
= 21243 15062
= 21242 1
+ 739 51
+ 51 21246
+ 798 51
+ 51 21248
= 21249 216
+ 1 798
= 15062 21251
spec 15 739 3570
spec 21252 51 21253
refl 21247
law 21255
subst 21250 21246 21222 21254 21256
spec 21202 51 21209
subst 21245 21247 21223 21257 21258
refl 21241
law 21260
subst 21244 21240 21223 21259 21261
+ 21184 1
+ 798 15062
= 21263 21264
+ 861 5
+ 21266 1
= 21267 21203
all 21268
spec 23 739 3570
spec 21269 739 21270
spec 21265 17269 21271
subst 21221 21241 21224 21262 21272
subst 21221 21224 21189 21239 21273
refl 21217
law 21275
subst 21220 21216 21189 21274 21276
+ 21185 1
+ 798 21263
= 21278 21279
spec 21269 21177 21270
spec 21280 17269 21281
subst 21187 21217 21190 21277 21282
subst 21187 21190 21180 21215 21283
+ 21178 848
+ 21185 848
= 21286 21278
refl 21285
law 21288
subst 21287 848 17269 17478 21289
= 12283 18006
= 7252 1
* 17270 739
* 17270 798
= 21294 1
* 51 739
* 17269 739
+ 21296 21297
* 51 798
* 17269 798
+ 21299 21300
= 21301 1
+ 739 21297
+ 798 21300
= 21304 15062
= 21300 1
+ 21296 21296
+ 21299 21299
= 21308 1
+ 739 21296
+ 798 21299
= 21311 15062
spec 56 739 3570
refl 21310
law 21314
subst 21312 21296 739 21313 21315
+ 1 21299
= 21308 21317
refl 21307
law 21319
subst 21318 21296 739 21313 21320
subst 21309 21310 21177 21316 21321
spec 17398 739 17405
subst 21306 21307 21177 21322 21323
refl 21303
law 21325
subst 21305 21297 21177 21324 21326
+ 1 21300
= 21301 21328
refl 21298
law 21330
subst 21329 21296 739 21313 21331
subst 21302 21303 21178 21327 21332
spec 17420 739 17421
subst 21295 21298 21178 21333 21334
* 1 798
= 7252 21336
refl 7211
law 21338
subst 21337 849 17270 17483 21339
subst 21292 21293 21178 21335 21340
refl 12178
law 21342
subst 21291 7211 21178 21341 21343
subst 21182 21285 21183 21290 21344
subst 21182 21183 21180 21284 21345
subst 21181 12178 21180 21346 21343
+ 21179 51
+ 51 21185
+ 21349 51
= 21350 1
+ 21178 51
+ 51 21352
+ 21185 51
+ 51 21354
= 21355 216
= 21354 1
+ 21177 51
+ 739 21358
+ 21184 51
+ 798 21360
= 21361 15062
= 21360 1
+ 739 21246
+ 798 21248
= 21365 15062
refl 21364
law 21367
subst 21366 21246 21222 21254 21368
spec 21265 51 21271
subst 21363 21364 21229 21369 21370
subst 21363 21229 21188 21234 21371
refl 21359
law 21373
subst 21362 21358 21188 21372 21374
spec 21280 51 21281
subst 21357 21359 21195 21375 21376
subst 21357 21195 21179 21210 21377
refl 21353
law 21379
subst 21356 21352 21179 21378 21380
+ 21349 1
+ 51 21278
= 21382 21383
spec 17441 21178 17442
spec 21384 51 21385
subst 21351 21353 21180 21381 21386
= 21175 18343
= 12250 1
s 21178
= 1 21354
+ 21178 0
s 21392
+ 21185 0
s 21394
= 21395 193
add0 21178
law 21397
refl 21393
law 21399
subst 21396 21392 21178 21398 21400
addS 21178 0
law 21402
subst 21357 21393 21390 21401 21403
refl 21352
law 21405
subst 21391 21352 21390 21404 21406
= 12250 193
refl 12145
law 21409
subst 21408 7211 21178 21341 21410
subst 21389 21390 21352 21407 21411
subst 21389 21352 21179 21378 21412
refl 21172
law 21414
subst 21388 12145 21179 21413 21415
subst 21176 21348 21180 21387 21416
subst 21176 21180 12178 21347 21417
mp 21173 21174 21418
intro 21419
mp 21132 21171 21420
* 12250 364
s 21422
= 4574 21423
imp 21424 89
all 21425
imp 21426 89
* 1 21423
+ 21428 739
= 512 21429
imp 21430 89
all 21431
imp 21432 89
imp 21433 89
imp 21427 21434
imp 21435 89
= 21128 12266
imp 21437 89
all 21438
imp 21439 89
= 21133 12376
imp 21441 89
all 21442
imp 21443 89
* 12360 512
s 21445
= 7 21446
imp 21447 89
all 21448
imp 21449 89
* 1 21446
+ 21451 5
= 519 21452
imp 21453 89
all 21454
imp 21455 89
imp 21456 89
imp 21450 21457
imp 21458 89
imp 21459 21152
imp 21444 21460
imp 21038 20991
all 21462
spec 21463 7211 3570
spec 21461 690 21464
= 12145 12161
= 21133 5
imp 21467 89
all 21468
imp 21469 89
imp 21389 21470
spec 110 12145 3570
spec 21471 12161 21472
= 1 12266
= 12266 1
= 12266 18343
refl 12161
law 21477
subst 21476 7211 21178 21341 21478
subst 21475 21352 21179 21378 21479
subst 21474 12161 21179 21480 21478
subst 21389 21179 12161 21481 21413
mp 21466 21473 21482
mp 21440 21465 21483
mp 21436 21484 3570
mp 21127 21421 21485
mp 20701 3570 21486
* 12267 112
s 21488
= 3721 21489
imp 21490 89
all 21491
imp 21492 89
* 1 21489
+ 21494 690
= 127 21495
imp 21496 89
all 21497
imp 21498 89
imp 21499 89
imp 21493 21500
imp 21501 89
+ 12267 1
= 21503 12283
imp 21504 89
all 21505
imp 21506 89
+ 12377 1
= 21508 12393
imp 21509 89
all 21510
imp 21511 89
* 12377 127
s 21513
= 7 21514
imp 21515 89
all 21516
imp 21517 89
* 1 21514
+ 21519 5
= 364 21520
imp 21521 89
all 21522
imp 21523 89
imp 21524 89
imp 21518 21525
imp 21526 89
* 12377 17
s 21528
= 7 21529
imp 21530 89
all 21531
imp 21532 89
* 1 21529
+ 21534 5
= 112 21535
imp 21536 89
all 21537
imp 21538 89
imp 21539 89
imp 21533 21540
imp 21541 89
imp 21527 21542
imp 21512 21543
spec 20752 12161 3570
spec 21544 519 21545
= 12162 12178
= 12267 1
= 21508 5
imp 21549 89
all 21550
imp 21551 89
imp 21548 21552
spec 110 12162 3570
spec 21553 12178 21554
s 21179
= 1 21350
+ 21179 0
s 21558
+ 21349 0
s 21560
= 21561 193
add0 21179
law 21563
refl 21559
law 21565
subst 21562 21558 21179 21564 21566
addS 21179 0
law 21568
subst 21351 21559 21556 21567 21569
refl 21348
law 21571
subst 21557 21348 21556 21570 21572
= 12267 193
refl 12162
law 21575
subst 21574 12161 21179 21480 21576
subst 21548 21556 21348 21573 21577
subst 21548 21348 21180 21387 21578
subst 21548 21180 12178 21347 21579
mp 21547 21555 21580
mp 21507 21546 21581
mp 21502 21582 3570
mp 20716 3570 21583
mp 20731 21584 3570
intro 21585
mp 20734 21487 21586
intro 21587
mp 20737 21112 21588
intro 21589
mp 20740 20965 21590
intro 21591
mp 20963 20964 21592
intro 21593
intro 21594
mp 20753 3570 3570
intro 21596
intro 21597
mp 20755 3570 21598
intro 21599
dne 21600
mp 20753 21595 21601
intro 21602
mp 20731 3570 3570
intro 21604
intro 21605
mp 20755 3570 21606
intro 21607
dne 21608
mp 20731 21603 21609
intro 21610
mp 20756 21611 3570
mp 20919 3570 21612
intro 21613
gen 21614
mp 20758 3570 21615
intro 21616
dne 21617
mp 20855 3570 21618
intro 21619
gen 21620
mp 20761 20794 21621
intro 21622
dne 21623
intro 21624
mp 20555 3570 3570
intro 21626
intro 21627
mp 20557 3570 21628
intro 21629
dne 21630
mp 20555 21625 21631
intro 21632
mp 20517 3570 3570
intro 21634
intro 21635
mp 20557 3570 21636
intro 21637
dne 21638
mp 20517 21633 21639
intro 21640
mp 20558 21641 3570
mp 20746 3570 21642
intro 21643
gen 21644
mp 20560 3570 21645
intro 21646
dne 21647
mp 20682 3570 21648
intro 21649
gen 21650
mp 20563 20621 21651
intro 21652
dne 21653
intro 21654
mp 1018 3570 3570
intro 21656
intro 21657
mp 20353 3570 21658
intro 21659
dne 21660
mp 1018 21655 21661
intro 21662
mp 1036 3570 3570
intro 21664
intro 21665
mp 20353 3570 21666
intro 21667
dne 21668
mp 1036 21663 21669
intro 21670
mp 20354 21671 3570
mp 20547 3570 21672
intro 21673
gen 21674
mp 20356 3570 21675
intro 21676
dne 21677
mp 20484 3570 21678
intro 21679
gen 21680
mp 20359 20427 21681
intro 21682
dne 21683
gen 21684
gen 21685
gen 21686
gen 21687
gen 21688
gen 21689
mp 1091 20351 21690
intro 21691
= 7 14262
imp 21693 89
all 21694
imp 21695 89
+ 14267 5
= 690 21697
imp 21698 89
all 21699
imp 21700 89
imp 21701 89
imp 21696 21702
imp 21703 89
= 7 14087
imp 21705 89
all 21706
imp 21707 89
+ 14092 5
= 798 21709
imp 21710 89
all 21711
imp 21712 89
imp 21713 89
imp 21708 21714
imp 21715 89
imp 21704 21716
imp 17692 21717
imp 13588 21718
imp 748 870
imp 854 21720
imp 13697 21721
all 21722
imp 511 11222
all 21724
all 21725
imp 807 1107
imp 756 21727
imp 21726 21728
all 21729
all 21730
= 1733 521
imp 21732 89
all 21733
imp 21734 89
imp 21735 89
imp 518 21736
imp 21737 89
imp 7394 21738
imp 511 21739
all 21740
all 21741
= 861 643
imp 21743 89
all 21744
imp 21745 89
imp 21746 89
imp 641 21747
imp 21748 89
imp 21749 7210
imp 756 21750
imp 21742 21751
all 21752
all 21753
all 21754
imp 7553 528
imp 511 21756
all 21757
all 21758
imp 763 7251
imp 756 21760
imp 21759 21761
all 21762
all 21763
all 21764
all 21765
= 4942 741
imp 21767 89
all 21768
imp 21769 89
imp 21770 89
imp 738 21771
imp 21772 89
imp 21773 528
imp 511 21774
all 21775
all 21776
= 2492 521
imp 21778 89
all 21779
imp 21780 89
imp 21781 89
imp 518 21782
imp 21783 89
imp 763 21784
imp 756 21785
imp 21777 21786
all 21787
all 21788
all 21789
all 21790
all 21791
spec 772 690 3570
spec 21792 519 21793
spec 21766 512 21794
spec 21755 364 21795
spec 21731 879 21796
spec 21723 2352 21797
spec 21719 17 21798
mp 874 21799 3570
mp 19417 21800 19733
mp 950 21801 3570
mp 895 3570 21802
= 7 14277
imp 21804 89
all 21805
imp 21806 89
+ 14282 5
= 690 21808
imp 21809 89
all 21810
imp 21811 89
imp 21812 89
imp 21807 21813
imp 21814 89
= 7 14102
imp 21816 89
all 21817
imp 21818 89
+ 14107 5
= 798 21820
imp 21821 89
all 21822
imp 21823 89
imp 21824 89
imp 21819 21825
imp 21826 89
imp 21815 21827
imp 18435 21828
imp 13588 21829
spec 21723 3988 21797
spec 21830 5 21831
mp 874 21832 3570
mp 19907 21833 20006
mp 965 21834 3570
mp 912 3570 21835
imp 14305 14130
imp 18937 21837
imp 13588 21838
spec 21723 4005 21797
spec 21839 1 21840
mp 874 21841 3570
mp 20215 21842 20295
mp 980 21843 3570
mp 929 21836 21844
intro 21845
mp 932 21803 21846
intro 21847
intro 21848
mp 980 3570 3570
intro 21850
intro 21851
mp 982 3570 21852
intro 21853
dne 21854
mp 980 21849 21855
intro 21856
mp 965 3570 3570
intro 21858
intro 21859
mp 982 3570 21860
intro 21861
dne 21862
mp 965 21857 21863
intro 21864
mp 983 3570 3570
intro 21866
intro 21867
mp 985 3570 21868
intro 21869
dne 21870
mp 983 21865 21871
intro 21872
mp 950 3570 3570
intro 21874
intro 21875
mp 985 3570 21876
intro 21877
dne 21878
mp 950 21873 21879
intro 21880
mp 986 21881 3570
intro 21882
intro 21883
intro 21884
gen 21885
gen 21886
gen 21887
gen 21888
gen 21889
gen 21890
gen 21891
gen 21892
gen 21893
mp 1010 21692 21894
intro 21895
imp 21716 21704
imp 17692 21897
spec 873 2352 3570
spec 21898 17 21899
mp 19417 21900 19733
mp 895 21901 3570
mp 950 3570 21902
imp 21827 21815
imp 18435 21904
spec 873 3988 3570
spec 21905 5 21906
mp 19907 21907 20006
mp 912 21908 3570
mp 965 3570 21909
imp 14130 14305
imp 18937 21911
spec 873 4005 3570
spec 21912 1 21913
mp 20215 21914 20295
mp 929 21915 3570
mp 980 21910 21916
intro 21917
mp 983 21903 21918
intro 21919
intro 21920
mp 929 3570 3570
intro 21922
intro 21923
mp 931 3570 21924
intro 21925
dne 21926
mp 929 21921 21927
intro 21928
mp 912 3570 3570
intro 21930
intro 21931
mp 931 3570 21932
intro 21933
dne 21934
mp 912 21929 21935
intro 21936
mp 932 3570 3570
intro 21938
intro 21939
mp 934 3570 21940
intro 21941
dne 21942
mp 932 21937 21943
intro 21944
mp 895 3570 3570
intro 21946
intro 21947
mp 934 3570 21948
intro 21949
dne 21950
mp 895 21945 21951
intro 21952
mp 935 21953 3570
intro 21954
intro 21955
intro 21956
gen 21957
gen 21958
gen 21959
gen 21960
gen 21961
gen 21962
gen 21963
gen 21964
gen 21965
mp 998 21896 21966
intro 21967
= 169 563
imp 21969 89
all 21970
imp 21971 89
imp 21972 829
all 21973
all 21974
imp 21975 89
imp 811 21976
imp 21977 89
imp 21978 89
all 21979
imp 21980 89
imp 21981 89
all 21982
imp 21983 89
imp 841 21984
all 21985
imp 748 264
imp 511 21987
all 21988
all 21989
= 169 0
imp 21991 89
all 21992
imp 21993 89
+ 364 17
s 21995
* 21996 112
s 21997
= 7 21998
imp 21999 89
all 22000
imp 22001 89
* 1 21998
+ 22003 5
= 127 22004
imp 22005 89
all 22006
imp 22007 89
imp 22008 89
imp 22002 22009
imp 22010 89
imp 528 22011
imp 21994 22012
all 22013
all 22014
imp 22015 89
imp 21990 22016
imp 22017 89
imp 22018 89
all 22019
imp 22020 89
imp 22021 89
all 22022
imp 22023 89
ind 841
= 690 257
imp 22026 89
all 22027
imp 22028 89
imp 22029 89
imp 246 22030
imp 22031 89
imp 699 22032
imp 6665 22033
all 22034
all 22035
* 721 112
s 22037
= 7 22038
imp 22039 89
all 22040
imp 22041 89
* 1 22038
+ 22043 5
= 690 22044
imp 22045 89
all 22046
imp 22047 89
imp 22048 89
imp 22042 22049
imp 22050 89
imp 2945 22051
imp 21994 22052
all 22053
all 22054
imp 22055 89
imp 22036 22056
imp 22057 89
imp 22058 89
all 22059
imp 22060 89
spec 22022 127 3570
imp 528 528
imp 756 22063
all 22064
all 22065
* 16314 512
s 22067
= 7 22068
imp 22069 89
all 22070
imp 22071 89
* 1 22068
+ 22073 5
= 519 22074
imp 22075 89
all 22076
imp 22077 89
imp 22078 89
imp 22072 22079
imp 22080 89
imp 763 22081
imp 21994 22082
all 22083
all 22084
imp 22085 89
imp 22066 22086
imp 22087 89
spec 22059 112 3570
intro 3570
intro 22090
gen 22091
gen 22092
mp 22066 3570 22093
= 169 17
imp 22095 89
all 22096
imp 22097 89
spec 181 5 3570
= 2 17
imp 22100 89
all 22101
imp 22102 89
= 665 0
imp 22104 89
all 22105
imp 22106 89
imp 97 5275
imp 22107 22108
spec 21022 0 21023
spec 22109 5 22110
mp 21994 22111 3570
spec 97 5 3570
mp 22103 22112 22113
mp 22098 22099 22114
intro 22115
dne 22116
intro 22117
intro 22118
gen 22119
gen 22120
mp 22085 22094 22121
intro 22122
mp 22088 22089 22123
intro 22124
mp 22061 22062 22125
intro 22126
mp 22024 22025 22127
imp 9093 20375
all 22129
all 22130
= 169 1264
imp 22132 89
all 22133
imp 22134 89
+ 519 17
s 22136
* 22137 112
s 22138
= 7 22139
imp 22140 89
all 22141
imp 22142 89
* 1 22139
+ 22144 5
= 127 22145
imp 22146 89
all 22147
imp 22148 89
imp 22149 89
imp 22143 22150
imp 22151 89
imp 748 22152
imp 22135 22153
all 22154
all 22155
imp 22156 89
imp 22131 22157
imp 22158 89
imp 22159 89
all 22160
imp 22161 89
imp 22162 89
all 22163
imp 22164 89
= 169 690
imp 22166 89
all 22167
imp 22168 89
imp 22169 20388
all 22170
all 22171
= 169 1725
imp 22173 89
all 22174
imp 22175 89
* 16276 112
s 22177
= 7 22178
imp 22179 89
all 22180
imp 22181 89
* 1 22178
+ 22183 5
= 127 22184
imp 22185 89
all 22186
imp 22187 89
imp 22188 89
imp 22182 22189
imp 22190 89
imp 807 22191
imp 22176 22192
all 22193
all 22194
imp 22195 89
imp 22172 22196
imp 22197 89
imp 22198 89
all 22199
imp 22200 89
imp 22201 89
all 22202
imp 22203 89
* 561 512
s 22205
= 7 22206
imp 22207 89
all 22208
imp 22209 89
* 1 22206
+ 22211 5
= 519 22212
imp 22213 89
all 22214
imp 22215 89
imp 22216 89
imp 22210 22217
imp 22218 89
imp 22219 89
all 22220
imp 699 89
all 22222
imp 22223 89
= 739 257
imp 22225 89
all 22226
imp 22227 89
imp 22228 89
imp 246 22229
imp 22230 89
imp 22231 89
all 22232
imp 22233 89
all 22234
spec 274 364 3570
spec 22235 127 22236
spec 22224 17 22237
= 169 739
imp 22239 89
all 22240
imp 22241 89
imp 22242 20622
all 22243
all 22244
= 169 3510
imp 22246 89
all 22247
imp 22248 89
+ 739 17
s 22250
* 22251 112
s 22252
= 7 22253
imp 22254 89
all 22255
imp 22256 89
* 1 22253
+ 22258 5
= 127 22259
imp 22260 89
all 22261
imp 22262 89
imp 22263 89
imp 22257 22264
imp 22265 89
imp 870 22266
imp 22249 22267
all 22268
all 22269
imp 22270 89
imp 22245 22271
imp 22272 89
imp 22273 89
all 22274
imp 22275 89
imp 22276 89
all 22277
imp 22278 89
+ 519 512
s 22280
* 22281 5
s 22282
= 665 22283
imp 22284 89
all 22285
imp 22286 89
* 1 22283
+ 22288 112
= 17 22289
imp 22290 89
all 22291
imp 22292 89
imp 22293 89
imp 22287 22294
imp 22295 89
+ 739 690
= 169 22297
imp 22298 89
all 22299
imp 22300 89
imp 22301 20583
all 22302
all 22303
imp 22304 89
imp 22296 22305
imp 22306 89
imp 22307 89
all 22308
imp 22309 89
imp 22310 89
all 22311
s 10071
* 22313 5
s 22314
= 665 22315
imp 22316 89
all 22317
imp 22318 89
* 1 22315
+ 22320 112
= 17 22321
imp 22322 89
all 22323
imp 22324 89
imp 22325 89
imp 22319 22326
imp 22327 89
+ 798 739
= 169 22329
imp 22330 89
all 22331
imp 22332 89
imp 22333 700
all 22334
all 22335
imp 22336 89
imp 22328 22337
imp 22338 89
imp 22339 89
all 22340
imp 22341 89
imp 22342 89
all 22343
imp 22344 89
imp 683 21987
all 22346
all 22347
imp 22348 89
imp 679 22349
imp 22350 89
imp 22351 89
all 22352
imp 22353 89
imp 22354 89
all 22355
imp 22356 89
all 22357
+ 127 112
= 798 692
imp 22360 89
all 22361
imp 22362 89
imp 22363 89
imp 689 22364
imp 22365 89
imp 22366 264
imp 683 22367
all 22368
all 22369
imp 22370 89
imp 679 22371
imp 22372 89
imp 22373 89
all 22374
imp 22375 89
imp 22376 89
all 22377
imp 22378 89
all 22379
all 22380
spec 715 17 3570
spec 22381 5 22382
spec 22358 22359 22383
spec 22345 1 22384
= 169 798
imp 22386 89
all 22387
imp 22388 89
imp 22389 20683
all 22390
all 22391
= 169 4374
imp 22393 89
all 22394
imp 22395 89
+ 798 17
s 22397
* 22398 112
s 22399
= 7 22400
imp 22401 89
all 22402
imp 22403 89
* 1 22400
+ 22405 5
= 127 22406
imp 22407 89
all 22408
imp 22409 89
imp 22410 89
imp 22404 22411
imp 22412 89
imp 1107 22413
imp 22396 22414
all 22415
all 22416
imp 22417 89
imp 22392 22418
imp 22419 89
imp 22420 89
all 22421
imp 22422 89
imp 22423 89
all 22424
imp 22425 89
= 169 861
imp 22427 89
all 22428
imp 22429 89
imp 22430 20795
all 22431
all 22432
= 169 4451
imp 22434 89
all 22435
imp 22436 89
+ 861 17
s 22438
* 22439 112
s 22440
= 7 22441
imp 22442 89
all 22443
imp 22444 89
* 1 22441
+ 22446 5
= 127 22447
imp 22448 89
all 22449
imp 22450 89
imp 22451 89
imp 22445 22452
imp 22453 89
imp 7210 22454
imp 22437 22455
all 22456
all 22457
imp 22458 89
imp 22433 22459
imp 22460 89
imp 22461 89
all 22462
imp 22463 89
imp 22464 89
all 22465
imp 22466 89
imp 7251 20926
imp 22389 22468
all 22469
all 22470
= 364 22406
imp 22472 89
all 22473
imp 22474 89
imp 22475 89
imp 22404 22476
imp 22477 89
imp 1107 22478
imp 22396 22479
all 22480
all 22481
imp 22482 89
imp 22471 22483
imp 22484 89
imp 22485 89
all 22486
imp 22487 89
spec 22465 5 3570
spec 22486 1 3570
= 665 22329
imp 22491 89
all 22492
imp 22493 89
* 222 519
s 22495
= 7 22496
imp 22497 89
all 22498
imp 22499 89
* 1 22496
+ 22501 5
= 690 22502
imp 22503 89
all 22504
imp 22505 89
imp 22506 89
imp 22500 22507
imp 22508 89
imp 22509 624
imp 22494 22510
+ 861 798
= 169 22512
imp 22513 89
all 22514
imp 22515 89
imp 748 2945
imp 22516 22517
all 22518
spec 22519 5 3570
spec 22511 1 22520
= 15040 22297
imp 22522 89
all 22523
imp 22524 89
= 665 798
imp 22526 89
all 22527
imp 22528 89
= 15062 5
imp 22530 89
all 22531
imp 22532 89
imp 22533 5275
imp 22529 22534
spec 21022 690 21023
spec 22535 10071 22536
mp 22242 22537 3570
= 10071 10071
spec 22523 519 3570
refl 10071
law 22541
mp 22539 22540 22542
intro 22543
mp 22525 22538 22544
mp 22301 22521 22545
* 222 1733
s 22547
= 7 22548
imp 22549 89
all 22550
imp 22551 89
* 1 22548
+ 22553 5
= 2050 22554
imp 22555 89
all 22556
imp 22557 89
imp 22558 89
imp 22552 22559
imp 22560 89
imp 22561 22509
imp 22529 22562
imp 7394 748
imp 22430 22564
all 22565
spec 22566 5 3570
spec 22563 1 22567
mp 22242 22568 3570
mp 7210 22569 3570
mp 528 22546 22570
intro 22571
intro 22572
gen 22573
gen 22574
mp 22245 3570 22575
= 5 519
imp 22577 89
* 22251 512
s 22579
= 7 22580
imp 22581 89
all 22582
imp 22583 89
* 1 22580
+ 22585 5
= 519 22586
imp 22587 89
all 22588
imp 22589 89
imp 22590 89
imp 22584 22591
imp 22592 89
+ 22251 1
= 22594 22297
imp 22595 89
all 22596
imp 22597 89
+ 798 112
s 22599
+ 22600 1
= 22601 22329
imp 22602 89
all 22603
imp 22604 89
* 22600 519
s 22606
= 7 22607
imp 22608 89
all 22609
imp 22610 89
* 1 22607
+ 22612 5
= 690 22613
imp 22614 89
all 22615
imp 22616 89
imp 22617 89
imp 22611 22618
imp 22619 89
* 22600 127
s 22621
= 7 22622
imp 22623 89
all 22624
imp 22625 89
* 1 22622
+ 22627 5
= 364 22628
imp 22629 89
all 22630
imp 22631 89
imp 22632 89
imp 22626 22633
imp 22634 89
imp 22620 22635
imp 22605 22636
spec 22519 17562 3570
spec 22637 1 22638
= 22601 5
imp 22640 89
all 22641
imp 22642 89
+ 519 690
= 1 22297
+ 1 739
= 15040 22646
spec 15 690 3570
spec 22647 519 22648
subst 22645 10071 22644 22649 22542
+ 739 798
= 7 22651
imp 22652 89
all 22653
imp 22654 89
+ 5 690
= 1 22250
spec 22647 5 22648
refl 17562
law 22659
subst 22657 17562 22656 22658 22660
= 15040 739
imp 22662 89
all 22663
imp 22664 89
= 665 739
imp 22666 89
all 22667
imp 22668 89
+ 112 798
s 22670
+ 22671 1
+ 739 5
= 22672 22673
imp 22674 89
all 22675
imp 22676 89
imp 22533 22677
imp 22669 22678
+ 798 5
= 722 22680
imp 22681 89
all 22682
imp 22683 89
imp 108 22684
imp 9208 22685
all 22686
= 1019 112
imp 22688 89
all 22689
imp 22690 89
+ 21996 1
= 22692 135
imp 22693 89
all 22694
imp 22695 89
imp 108 22696
imp 22691 22697
all 22698
all 22699
spec 731 5 3570
spec 22700 519 22701
spec 22687 690 22702
spec 22679 690 22703
mp 22169 22704 3570
spec 92 690 3570
mp 22665 22705 22706
subst 22655 22656 17562 22661 22707
subst 22643 22644 10071 22650 22708
mp 22598 22639 22709
imp 16932 22620
imp 22669 22711
* 22439 690
s 22713
= 7 22714
imp 22715 89
all 22716
imp 22717 89
* 1 22714
+ 22719 5
= 739 22720
imp 22721 89
all 22722
imp 22723 89
imp 22724 89
imp 22718 22725
imp 22726 89
imp 7210 22727
imp 22389 22728
all 22729
spec 22730 5 3570
spec 22712 1 22731
mp 22169 22732 3570
mp 870 22733 3570
mp 22593 22710 22734
intro 22735
= 25 690
imp 22737 89
all 22738
imp 22739 89
imp 12351 5275
imp 121 22741
spec 210 5 3570
spec 22742 519 22743
spec 16836 519 16837
mp 22249 22745 3570
mp 22740 22744 22746
mp 22578 22747 3570
mp 22169 22736 22748
mp 22266 3570 22749
intro 22750
s 22680
* 22752 127
s 22753
= 169 22754
imp 22755 89
all 22756
imp 22757 89
* 1 22754
+ 22759 17
= 364 22760
imp 22761 89
all 22762
imp 22763 89
imp 22764 89
imp 22758 22765
imp 22766 89
subst 11961 5 519 3570 11963
s 22329
* 22769 127
s 22770
= 7 22771
imp 22772 89
all 22773
imp 22774 89
* 1 22771
+ 22776 5
= 364 22777
imp 22778 89
all 22779
imp 22780 89
imp 22781 89
imp 22775 22782
imp 22783 89
* 3510 798
s 22785
= 7 22786
imp 22787 89
all 22788
imp 22789 89
* 1 22786
+ 22791 5
= 861 22792
imp 22793 89
all 22794
imp 22795 89
imp 22796 89
imp 22790 22797
imp 22798 89
= 1019 22786
imp 22800 89
all 22801
imp 22802 89
+ 22791 364
= 861 22804
imp 22805 89
all 22806
imp 22807 89
imp 22808 89
imp 22803 22809
imp 22810 89
* 4374 861
s 22812
= 1265 22813
imp 22814 89
all 22815
imp 22816 89
* 1 22813
+ 22818 512
= 1098 22819
imp 22820 89
all 22821
imp 22822 89
imp 22823 89
imp 22817 22824
imp 22825 89
= 7 22813
imp 22827 89
all 22828
imp 22829 89
+ 22818 5
= 1098 22831
imp 22832 89
all 22833
imp 22834 89
imp 22835 89
imp 22830 22836
imp 22837 89
imp 22838 10077
imp 22826 22839
* 4451 1098
s 22841
= 169 22842
imp 22843 89
all 22844
imp 22845 89
* 1 22842
+ 22847 17
= 1733 22848
imp 22849 89
all 22850
imp 22851 89
imp 22852 89
imp 22846 22853
imp 22854 89
= 7 22842
imp 22856 89
all 22857
imp 22858 89
+ 22847 5
= 1733 22860
imp 22861 89
all 22862
imp 22863 89
imp 22864 89
imp 22859 22865
imp 22866 89
imp 22867 104
imp 22855 22868
all 22869
= 169 22548
imp 22871 89
all 22872
imp 22873 89
+ 22553 17
= 2050 22875
imp 22876 89
all 22877
imp 22878 89
imp 22879 89
imp 22874 22880
imp 22881 89
imp 22561 104
imp 22882 22883
all 22884
all 22885
= 2492 462
imp 22887 89
all 22888
imp 22889 89
imp 22890 89
imp 460 22891
imp 22892 89
= 2492 617
imp 22894 89
all 22895
imp 22896 89
imp 22897 89
imp 616 22898
imp 22899 89
imp 22900 104
imp 22893 22901
all 22902
all 22903
all 22904
spec 630 798 3570
spec 22905 739 22906
spec 22886 519 22907
spec 22870 127 22908
spec 22840 1 22909
mp 22811 22910 3570
* 6 861
s 22912
= 169 22913
imp 22914 89
all 22915
imp 22916 89
* 1 22913
+ 22918 17
= 1098 22919
imp 22920 89
all 22921
imp 22922 89
imp 22923 89
imp 22917 22924
imp 22925 89
subst 22926 5 519 3570 3570
mp 22799 22911 22927
subst 22784 127 1 22928 3570
subst 22767 519 5 22768 22929
mp 22266 3570 22930
intro 22931
mp 22578 22751 22932
intro 22933
dne 22934
intro 22935
intro 22936
gen 22937
gen 22938
mp 22270 22576 22939
intro 22940
mp 22273 22490 22941
intro 22942
mp 22488 22489 22943
intro 22944
intro 22945
mp 22304 3570 3570
intro 22947
intro 22948
mp 22306 3570 22949
intro 22950
dne 22951
mp 22304 22946 22952
intro 22953
mp 22296 3570 3570
intro 22955
intro 22956
mp 22306 3570 22957
intro 22958
dne 22959
mp 22296 22954 22960
intro 22961
mp 22307 22962 3570
mp 22467 3570 22963
intro 22964
gen 22965
mp 22309 3570 22966
intro 22967
dne 22968
mp 22426 3570 22969
intro 22970
gen 22971
mp 22312 22385 22972
intro 22973
dne 22974
mp 22279 3570 22975
intro 22976
gen 22977
mp 22221 22238 22978
intro 22979
dne 22980
intro 22981
mp 832 3570 3570
intro 22983
intro 22984
mp 834 3570 22985
intro 22986
dne 22987
mp 832 22982 22988
intro 22989
mp 811 3570 3570
intro 22991
intro 22992
mp 834 3570 22993
intro 22994
dne 22995
mp 811 22990 22996
intro 22997
mp 835 22998 3570
mp 22204 3570 22999
intro 23000
gen 23001
mp 837 3570 23002
intro 23003
dne 23004
mp 22165 3570 23005
intro 23006
gen 23007
mp 840 3570 23008
intro 23009
dne 23010
intro 23011
gen 23012
mp 21986 22128 23013
gen 23014
gen 23015
gen 23016
gen 23017
gen 23018
mp 847 21968 23019
intro 23020
+ 222 5
+ 23022 1
= 23023 18
imp 23024 89
all 23025
imp 23026 89
+ 561 5
+ 23028 1
= 23029 135
imp 23030 89
all 23031
imp 23032 89
imp 23033 720
+ 563 5
+ 23035 1
= 23036 18
imp 23037 89
all 23038
imp 23039 89
= 1019 17
imp 23041 89
all 23042
imp 23043 89
imp 23040 23044
all 23045
spec 166 168 3570
spec 23046 5 23047
spec 23034 1 23048
= 23023 778
imp 23050 89
all 23051
imp 23052 89
+ 561 17
+ 23054 1
= 23055 721
imp 23056 89
all 23057
imp 23058 89
= 722 5
imp 23060 89
all 23061
imp 23062 89
= 23055 5
imp 23064 89
all 23065
imp 23066 89
imp 23063 23067
imp 23059 23068
+ 563 112
+ 23070 1
= 23071 17
imp 23072 89
all 23073
imp 23074 89
= 23071 5
imp 23076 89
all 23077
imp 23078 89
imp 108 23079
imp 23075 23080
all 23081
s 25
spec 125 169 3570
spec 23082 23083 23084
spec 23069 8 23085
= 169 23083
= 23022 1
imp 23088 23067
spec 110 169 3570
spec 23089 23083 23090
s 113
= 665 23092
spec 11 17 3570
spec 23093 1 23094
mp 23087 23091 23095
mp 23053 23086 23096
mp 783 23097 3570
mp 23027 23049 23098
intro 23099
gen 23100
gen 23101
gen 23102
mp 791 23021 23103
intro 23104
imp 204 89
spec 559 1 3570
spec 558 5 23107
mp 23106 23108 3570
mp 186 3570 23109
intro 23110
dne 23111
intro 23112
gen 23113
gen 23114
mp 777 23105 23115
intro 23116
imp 22509 89
all 23118
imp 748 89
all 23120
imp 23121 89
= 798 257
imp 23123 89
all 23124
imp 23125 89
imp 23126 89
imp 246 23127
imp 23128 89
imp 23129 89
all 23130
imp 23131 89
all 23132
spec 274 512 3570
spec 23133 364 23134
spec 23122 5 23135
= 169 22496
imp 23137 89
all 23138
imp 23139 89
+ 22501 17
= 690 23141
imp 23142 89
all 23143
imp 23144 89
imp 23145 89
imp 23140 23146
imp 23147 89
* 561 690
s 23149
= 7 23150
imp 23151 89
all 23152
imp 23153 89
* 1 23150
+ 23155 5
= 739 23156
imp 23157 89
all 23158
imp 23159 89
imp 23160 89
imp 23154 23161
imp 23162 89
= 169 384
imp 23164 89
all 23165
imp 23166 89
* 1 384
+ 23168 17
= 512 23169
imp 23170 89
all 23171
imp 23172 89
imp 23173 89
imp 23167 23174
imp 23175 89
= 7 384
imp 23177 89
all 23178
imp 23179 89
+ 23168 5
= 512 23181
imp 23182 89
all 23183
imp 23184 89
imp 23185 89
imp 23180 23186
imp 23187 89
= 169 22206
imp 23189 89
all 23190
imp 23191 89
+ 22211 17
= 519 23193
imp 23194 89
all 23195
imp 23196 89
imp 23197 89
imp 23192 23198
imp 23199 89
imp 22219 104
imp 23200 23201
* 563 519
s 23203
= 169 23204
imp 23205 89
all 23206
imp 23207 89
* 1 23204
+ 23209 17
= 690 23210
imp 23211 89
all 23212
imp 23213 89
imp 23214 89
imp 23208 23215
imp 23216 89
= 7 23204
imp 23218 89
all 23219
imp 23220 89
+ 23209 5
= 690 23222
imp 23223 89
all 23224
imp 23225 89
imp 23226 89
imp 23221 23227
imp 23228 89
imp 23229 104
imp 23217 23230
all 23231
= 169 21044
imp 23233 89
all 23234
imp 23235 89
+ 21049 17
= 739 23237
imp 23238 89
all 23239
imp 23240 89
imp 23241 89
imp 23236 23242
imp 23243 89
imp 21057 104
imp 23244 23245
all 23246
all 23247
= 798 462
imp 23249 89
all 23250
imp 23251 89
imp 23252 89
imp 460 23253
imp 23254 89
= 798 617
imp 23256 89
all 23257
imp 23258 89
imp 23259 89
imp 616 23260
imp 23261 89
imp 23262 104
imp 23255 23263
all 23264
all 23265
all 23266
spec 630 364 3570
spec 23267 127 23268
spec 23248 17 23269
spec 23232 1 23270
spec 23202 5 23271
= 665 127
imp 23273 89
all 23274
imp 23275 89
imp 23163 22219
imp 878 23277
imp 683 3323
all 23279
spec 23280 17 3570
spec 23278 1 23281
mp 23276 23282 3570
mp 22509 23283 3570
mp 23188 23272 23284
mp 23176 23285 3570
subst 23163 1 5 23286 3570
mp 23148 3570 23287
intro 23288
gen 23289
mp 23119 23136 23290
intro 23291
dne 23292
intro 23293
intro 23294
intro 23295
gen 23296
gen 23297
gen 23298
gen 23299
gen 23300
gen 23301
gen 23302
mp 773 23117 23303
intro 23304
= 23055 135
imp 23306 89
all 23307
imp 23308 89
= 722 23054
imp 23310 89
all 23311
imp 23312 89
s 19118
+ 23314 1
= 23315 23070
imp 23316 89
all 23317
imp 23318 89
= 23315 5
imp 23320 89
all 23321
imp 23322 89
imp 23079 23323
imp 23319 23324
s 1180
+ 23326 1
= 23327 17
imp 23328 89
all 23329
imp 23330 89
= 23327 5
imp 23332 89
all 23333
imp 23334 89
imp 108 23335
imp 23331 23336
all 23337
spec 125 778 3570
spec 23338 23022 23339
spec 23325 25 23340
= 778 23022
= 721 1
imp 23343 23323
spec 110 778 3570
spec 23344 23022 23345
= 1 23054
s 128
= 562 23348
spec 11 112 3570
spec 23349 5 23350
refl 23022
law 23352
subst 23347 23022 778 23351 23353
mp 23342 23346 23354
mp 23313 23341 23355
= 1019 127
imp 23357 89
all 23358
imp 23359 89
+ 127 5
= 23071 23361
imp 23362 89
all 23363
imp 23364 89
imp 121 23365
imp 23360 23366
= 1265 364
imp 23368 89
all 23369
imp 23370 89
+ 1264 17
+ 23372 1
= 23373 475
imp 23374 89
all 23375
imp 23376 89
imp 108 23377
imp 23371 23378
all 23379
= 1726 112
imp 23381 89
all 23382
imp 23383 89
+ 1725 17
+ 23385 1
= 23386 135
imp 23387 89
all 23388
imp 23389 89
imp 108 23390
imp 23384 23391
all 23392
all 23393
spec 144 222 3570
spec 23394 17 23395
spec 23380 5 23396
spec 23367 1 23397
mp 720 23398 3570
mp 108 23399 3570
mp 23309 23356 23400
intro 23401
intro 23402
gen 23403
gen 23404
gen 23405
gen 23406
mp 732 23305 23407
intro 23408
imp 363 322
imp 283 23410
all 23411
+ 21995 1
= 23413 5
imp 23414 89
all 23415
imp 23416 89
imp 23417 89
imp 23412 23418
imp 23419 89
imp 23420 89
imp 283 23421
imp 23422 89
imp 23423 89
all 23424
+ 512 112
+ 23426 1
= 23427 5
imp 23428 89
all 23429
imp 23430 89
imp 23431 89
imp 325 23432
imp 23433 89
imp 23434 89
imp 283 23435
imp 23436 89
imp 23437 89
all 23438
imp 23439 89
spec 335 113 3570
spec 23440 5 23441
* 563 5
s 23443
= 562 23444
imp 23445 89
all 23446
imp 23447 89
* 1 23444
+ 23449 127
= 17 23450
imp 23451 89
all 23452
imp 23453 89
imp 23454 89
imp 23448 23455
imp 23456 89
imp 9093 21987
all 23458
all 23459
imp 23460 89
imp 23457 23461
imp 23462 89
imp 23463 89
all 23464
imp 23465 89
imp 23466 89
all 23467
imp 23468 89
imp 699 650
imp 683 23470
all 23471
all 23472
imp 23473 89
all 23474
imp 6927 322
imp 283 23476
all 23477
imp 748 650
imp 9093 23479
all 23480
all 23481
imp 23482 89
all 23483
imp 23484 89
imp 10718 23485
imp 23478 23486
imp 283 23487
= 10066 5
imp 23489 89
all 23490
imp 23491 89
imp 807 650
imp 511 23493
all 23494
all 23495
imp 23496 89
all 23497
imp 23498 89
imp 23492 23499
imp 325 23500
imp 283 23501
all 23502
= 861 521
imp 23504 89
all 23505
imp 23506 89
imp 23507 89
imp 518 23508
imp 23509 89
imp 23510 650
imp 511 23511
all 23512
all 23513
imp 23514 89
all 23515
imp 23516 89
imp 16301 23517
imp 325 23518
imp 283 23519
all 23520
all 23521
spec 663 127 3570
spec 23522 112 23523
spec 23503 17 23524
spec 23488 1 23525
mp 283 23526 3570
mp 23412 23527 3570
= 10104 21995
imp 23529 89
all 23530
imp 23531 89
= 6915 23426
imp 23533 89
all 23534
imp 23535 89
imp 23431 10718
imp 23536 23537
= 10066 17
imp 23539 89
all 23540
imp 23541 89
imp 108 23492
imp 23542 23543
all 23544
spec 125 127 3570
spec 23545 23361 23546
spec 23538 1 23547
= 23361 23361
spec 23530 5 3570
refl 23361
law 23551
mp 23549 23550 23552
intro 23553
mp 23532 23548 23554
mp 23417 23555 3570
mp 10708 23528 23556
* 1264 5
s 23558
= 1019 23559
imp 23560 89
all 23561
imp 23562 89
* 1 23559
+ 23564 364
= 17 23565
imp 23566 89
all 23567
imp 23568 89
imp 23569 89
imp 23563 23570
imp 23571 89
imp 22169 808
all 23573
all 23574
imp 23575 89
imp 23572 23576
imp 23577 89
imp 23578 89
all 23579
imp 23580 89
imp 23581 89
all 23582
imp 23583 89
* 563 112
s 23585
= 562 23586
imp 23587 89
all 23588
imp 23589 89
* 1 23586
+ 23591 127
= 5 23592
imp 23593 89
all 23594
imp 23595 89
imp 23596 89
imp 23590 23597
imp 23598 89
= 127 2938
imp 23600 89
all 23601
imp 23602 89
imp 23603 89
imp 2936 23604
imp 23605 89
= 112 2938
imp 23607 89
all 23608
imp 23609 89
imp 23610 89
imp 2936 23611
imp 23612 89
imp 23606 23613
imp 9093 23614
all 23615
all 23616
imp 23617 89
imp 23599 23618
imp 23619 89
imp 23620 89
all 23621
imp 6927 416
imp 283 23623
all 23624
imp 7195 497
imp 283 23626
all 23627
* 1264 127
s 23629
= 169 23630
imp 23631 89
all 23632
imp 23633 89
* 1 23630
+ 23635 17
= 5 23636
imp 23637 89
all 23638
imp 23639 89
imp 23640 89
imp 23634 23641
imp 23642 89
= 364 521
imp 23644 89
all 23645
imp 23646 89
imp 23647 89
imp 518 23648
imp 23649 89
imp 23650 535
imp 22169 23651
all 23652
all 23653
imp 23654 89
imp 23643 23655
imp 23656 89
imp 23657 89
all 23658
imp 23659 89
imp 318 23660
imp 23628 23661
imp 493 23662
imp 318 368
imp 283 23664
all 23665
= 5 23169
imp 23667 89
all 23668
imp 23669 89
imp 23670 89
imp 23167 23671
imp 23672 89
= 512 692
imp 23674 89
all 23675
imp 23676 89
imp 23677 89
imp 689 23678
imp 23679 89
= 112 692
imp 23681 89
all 23682
imp 23683 89
imp 23684 89
imp 689 23685
imp 23686 89
imp 23680 23687
imp 511 23688
all 23689
all 23690
imp 23691 89
imp 23673 23692
imp 23693 89
imp 23694 89
all 23695
imp 23696 89
imp 363 23697
imp 23666 23698
imp 359 23699
all 23700
spec 551 1 3570
spec 550 5 23702
spec 23701 112 23703
spec 23663 17 23704
mp 279 23705 3570
mp 23625 23706 3570
= 23427 17
imp 23708 89
all 23709
imp 23710 89
= 113 23426
imp 23712 89
all 23713
imp 23714 89
+ 519 127
= 128 23716
imp 23717 89
all 23718
imp 23719 89
+ 23716 1
= 23721 5
imp 23722 89
all 23723
imp 23724 89
imp 23725 635
imp 23720 23726
= 10104 17
imp 23728 89
all 23729
imp 23730 89
imp 108 10708
imp 23731 23732
all 23733
spec 125 17 3570
spec 23734 21995 23735
spec 23727 5 23736
+ 17 364
= 23738 21995
spec 23713 364 3570
+ 1 112
= 113 23741
spec 15 17 3570
spec 23742 364 23743
mp 23739 23740 23744
intro 23745
mp 23715 23737 23746
mp 23711 23747 3570
mp 117 23707 23748
* 1725 5
s 23750
= 1265 23751
imp 23752 89
all 23753
imp 23754 89
* 1 23751
+ 23756 512
= 17 23757
imp 23758 89
all 23759
imp 23760 89
imp 23761 89
imp 23755 23762
imp 23763 89
imp 22242 20375
all 23765
all 23766
imp 23767 89
imp 23764 23768
imp 23769 89
imp 23770 89
all 23771
imp 23772 89
imp 23773 89
all 23774
imp 23775 89
spec 23774 1 3570
imp 748 23613
imp 9093 23778
all 23779
all 23780
imp 23781 89
imp 23599 23782
imp 23783 89
spec 23579 17 3570
mp 23599 3570 3570
= 364 20977
imp 23787 89
all 23788
imp 23789 89
imp 23790 89
imp 20975 23791
imp 23792 89
= 127 20977
imp 23794 89
all 23795
imp 23796 89
imp 23797 89
imp 20975 23798
imp 23799 89
imp 23793 23800
imp 9150 23801
= 364 692
imp 23803 89
all 23804
imp 23805 89
imp 23806 89
imp 689 23807
imp 23808 89
imp 23680 23809
imp 22242 23810
all 23811
spec 23812 5 3570
spec 23802 1 23813
mp 9093 23814 3570
* 222 739
s 23816
= 7 23817
imp 23818 89
all 23819
imp 23820 89
* 1 23817
+ 23822 5
= 798 23823
imp 23824 89
all 23825
imp 23826 89
imp 23827 89
imp 23821 23828
imp 23829 89
imp 23830 23793
imp 9150 23831
imp 870 23680
imp 22242 23833
all 23834
spec 23835 5 3570
spec 23832 1 23836
mp 9093 23837 3570
mp 748 23838 3570
mp 23606 23815 23839
intro 23840
intro 23841
gen 23842
gen 23843
mp 23781 23786 23844
intro 23845
mp 23784 23785 23846
intro 23847
mp 23581 23777 23848
intro 23849
intro 23850
mp 23617 3570 3570
intro 23852
intro 23853
mp 23619 3570 23854
intro 23855
dne 23856
mp 23617 23851 23857
intro 23858
intro 23786
intro 23860
mp 23619 3570 23861
intro 23862
dne 23863
mp 23599 23859 23864
intro 23865
mp 23620 23866 3570
mp 23776 3570 23867
intro 23868
gen 23869
mp 23622 23749 23870
intro 23871
dne 23872
mp 23584 3570 23873
intro 23874
gen 23875
mp 23475 23557 23876
intro 23877
dne 23878
intro 23879
mp 23417 3570 3570
intro 23881
intro 23882
mp 23419 3570 23883
intro 23884
dne 23885
mp 23417 23880 23886
intro 23887
mp 23412 3570 3570
intro 23889
intro 23890
mp 23419 3570 23891
intro 23892
dne 23893
mp 23412 23888 23894
intro 23895
mp 23420 3570 3570
intro 23897
intro 23898
mp 23422 3570 23899
intro 23900
dne 23901
mp 23420 23896 23902
intro 23903
mp 283 3570 3570
intro 23905
intro 23906
mp 23422 3570 23907
intro 23908
dne 23909
mp 283 23904 23910
intro 23911
mp 23423 23912 3570
mp 23469 3570 23913
intro 23914
gen 23915
mp 23425 23442 23916
intro 23917
dne 23918
gen 23919
gen 23920
gen 23921
gen 23922
mp 716 23409 23923
intro 23924
imp 699 23613
imp 6665 23926
all 23927
all 23928
imp 23929 89
all 23930
imp 23931 89
imp 318 23932
all 23933
= 25 17
imp 23935 89
all 23936
imp 23937 89
spec 23933 5 3570
spec 92 5 3570
mp 23938 23939 23940
intro 23941
imp 6029 23926
all 23943
all 23944
imp 23945 89
all 23946
imp 23947 89
imp 423 23948
imp 23933 23949
all 23950
imp 21994 651
all 23952
all 23953
imp 23954 89
all 23955
imp 23956 89
imp 22103 23957
ind 23933
= 0 257
imp 23960 89
all 23961
imp 23962 89
imp 23963 89
imp 246 23964
imp 23965 89
imp 2945 23966
imp 21994 23967
all 23968
all 23969
spec 23955 0 3570
mp 23970 23971 22121
intro 23972
intro 23973
mp 23958 23959 23974
mp 318 3570 3570
imp 748 535
imp 21972 23977
all 23978
all 23979
imp 23980 89
all 23981
imp 23982 89
imp 20984 89
all 23984
spec 22224 5 22237
imp 807 23687
imp 22135 23987
all 23988
all 23989
imp 23990 89
all 23991
imp 23992 89
* 561 364
s 23994
= 169 23995
imp 23996 89
all 23997
imp 23998 89
* 1 23995
+ 24000 17
= 5 24001
imp 24002 89
all 24003
imp 24004 89
imp 24005 89
imp 23999 24006
imp 24007 89
imp 23809 23687
imp 683 24009
all 24010
all 24011
imp 24012 89
imp 24008 24013
imp 24014 89
imp 24015 89
all 24016
= 216 364
imp 24018 89
all 24019
imp 24020 89
= 59 512
imp 24022 89
all 24023
imp 24024 89
imp 6927 24025
imp 283 24026
all 24027
* 563 512
s 24029
= 169 24030
imp 24031 89
all 24032
imp 24033 89
* 1 24030
+ 24035 17
= 5 24036
imp 24037 89
all 24038
imp 24039 89
imp 24040 89
imp 24034 24041
imp 24042 89
= 512 741
imp 24044 89
all 24045
imp 24046 89
imp 24047 89
imp 738 24048
imp 24049 89
= 112 741
imp 24051 89
all 24052
imp 24053 89
imp 24054 89
imp 738 24055
imp 24056 89
imp 24050 24057
imp 9093 24058
all 24059
all 24060
imp 24061 89
imp 24043 24062
imp 24063 89
imp 24064 89
all 24065
imp 24066 89
imp 6927 24067
imp 24028 24068
imp 24021 24069
= 216 512
imp 24071 89
all 24072
imp 24073 89
= 59 519
imp 24075 89
all 24076
imp 24077 89
imp 318 24078
imp 283 24079
all 24080
= 5 23141
imp 24082 89
all 24083
imp 24084 89
imp 24085 89
imp 23140 24086
imp 24087 89
= 519 800
imp 24089 89
all 24090
imp 24091 89
imp 24092 89
imp 797 24093
imp 24094 89
= 112 800
imp 24096 89
all 24097
imp 24098 89
imp 24099 89
imp 797 24100
imp 24101 89
imp 24095 24102
imp 511 24103
all 24104
all 24105
imp 24106 89
imp 24088 24107
imp 24108 89
imp 24109 89
all 24110
imp 24111 89
imp 7195 24112
imp 24081 24113
imp 24074 24114
all 24115
= 690 521
imp 24117 89
all 24118
imp 24119 89
imp 24120 89
imp 518 24121
imp 24122 89
imp 24123 535
imp 511 24124
all 24125
all 24126
imp 24127 89
imp 507 24128
imp 24129 89
imp 24130 89
all 24131
imp 24132 89
imp 318 24133
imp 500 24134
imp 493 24135
all 24136
all 24137
spec 551 5 3570
spec 24138 112 24139
spec 24116 17 24140
spec 24070 1 24141
mp 359 24142 3570
= 8 519
imp 24144 89
all 24145
imp 24146 89
imp 24147 24025
imp 283 24148
spec 24149 1 3570
mp 283 24150 3570
= 25 364
imp 24152 89
all 24153
imp 24154 89
imp 10708 108
imp 24155 24156
spec 124 112 9083
spec 24157 364 24158
mp 363 24159 3570
mp 10095 24160 3570
mp 7195 24151 24161
intro 24162
intro 24163
gen 24164
mp 371 24143 24165
= 10066 127
imp 24167 89
all 24168
imp 24169 89
imp 16301 108
imp 22740 24171
spec 124 512 9083
spec 24172 112 24173
* 561 519
s 24175
= 7 24176
imp 24177 89
all 24178
imp 24179 89
* 1 24176
+ 24181 5
= 690 24182
imp 24183 89
all 24184
imp 24185 89
imp 24186 89
imp 24180 24187
imp 24188 89
= 8 690
imp 24190 89
all 24191
imp 24192 89
imp 24189 24193
= 8 739
imp 24195 89
all 24196
imp 24197 89
imp 748 24198
all 24199
= 8 798
imp 24201 89
all 24202
imp 24203 89
imp 23129 24204
all 24205
all 24206
spec 556 512 3570
spec 24207 364 24208
spec 24200 17 24209
spec 24194 1 24210
mp 20984 24211 3570
mp 24147 24174 24212
mp 24170 24213 3570
mp 363 24166 24214
imp 870 24057
imp 22176 24216
all 24217
all 24218
imp 24219 89
all 24220
imp 24221 89
spec 24220 1 3570
imp 11879 89
= 512 21050
imp 24225 89
all 24226
imp 24227 89
imp 24228 89
imp 21048 24229
imp 24230 89
= 127 21050
imp 24232 89
all 24233
imp 24234 89
imp 24235 89
imp 21048 24236
imp 24237 89
imp 24231 24238
imp 16312 24239
= 364 800
imp 24241 89
all 24242
imp 24243 89
imp 24244 89
imp 797 24245
imp 24246 89
imp 24095 24247
imp 22169 24248
all 24249
spec 24250 5 3570
spec 24240 1 24251
mp 683 24252 3570
* 222 798
s 24254
= 7 24255
imp 24256 89
all 24257
imp 24258 89
* 1 24255
+ 24260 5
= 861 24261
imp 24262 89
all 24263
imp 24264 89
imp 24265 89
imp 24259 24266
imp 24267 89
imp 24268 24231
imp 16312 24269
imp 1107 24095
imp 22169 24271
all 24272
spec 24273 5 3570
spec 24270 1 24274
mp 683 24275 3570
mp 807 24276 3570
mp 23809 24253 24277
intro 24278
= 25 512
imp 24280 89
all 24281
imp 24282 89
spec 22742 364 22743
spec 16836 364 16837
mp 22135 24285 3570
mp 24283 24284 24286
mp 24224 24287 3570
mp 683 24279 24288
mp 23687 3570 24289
intro 24290
= 127 20015
imp 24292 89
all 24293
imp 24294 89
imp 24295 89
imp 20014 24296
imp 24297 89
* 1264 739
s 24299
= 7 24300
imp 24301 89
all 24302
imp 24303 89
* 1 24300
+ 24305 5
= 798 24306
imp 24307 89
all 24308
imp 24309 89
imp 24310 89
imp 24304 24311
imp 24312 89
* 1725 690
s 24314
= 7 24315
imp 24316 89
all 24317
imp 24318 89
* 1 24315
+ 24320 5
= 127 24321
imp 24322 89
all 24323
imp 24324 89
imp 24325 89
imp 24319 24326
imp 24327 89
= 562 24300
imp 24329 89
all 24330
imp 24331 89
+ 24305 127
= 798 24333
imp 24334 89
all 24335
imp 24336 89
imp 24337 89
imp 24332 24338
imp 24339 89
* 1725 798
s 24341
= 1019 24342
imp 24343 89
all 24344
imp 24345 89
* 1 24342
+ 24347 364
= 861 24348
imp 24349 89
all 24350
imp 24351 89
imp 24352 89
imp 24346 24353
imp 24354 89
= 7 24342
imp 24356 89
all 24357
imp 24358 89
+ 24347 5
= 861 24360
imp 24361 89
all 24362
imp 24363 89
imp 24364 89
imp 24359 24365
imp 24366 89
imp 24367 11803
imp 24355 24368
* 3510 861
s 24370
= 169 24371
imp 24372 89
all 24373
imp 24374 89
* 1 24371
+ 24376 17
= 1098 24377
imp 24378 89
all 24379
imp 24380 89
imp 24381 89
imp 24375 24382
imp 24383 89
= 7 24371
imp 24385 89
all 24386
imp 24387 89
+ 24376 5
= 1098 24389
imp 24390 89
all 24391
imp 24392 89
imp 24393 89
imp 24388 24394
imp 24395 89
imp 24396 104
imp 24384 24397
all 24398
* 222 1098
s 24400
= 169 24401
imp 24402 89
all 24403
imp 24404 89
* 1 24401
+ 24406 17
= 1733 24407
imp 24408 89
all 24409
imp 24410 89
imp 24411 89
imp 24405 24412
imp 24413 89
= 7 24401
imp 24415 89
all 24416
imp 24417 89
+ 24406 5
= 1733 24419
imp 24420 89
all 24421
imp 24422 89
imp 24423 89
imp 24418 24424
imp 24425 89
imp 24426 104
imp 24414 24427
all 24428
all 24429
= 2050 462
imp 24431 89
all 24432
imp 24433 89
imp 24434 89
imp 460 24435
imp 24436 89
= 2050 617
imp 24438 89
all 24439
imp 24440 89
imp 24441 89
imp 616 24442
imp 24443 89
imp 24444 104
imp 24437 24445
all 24446
all 24447
all 24448
spec 630 739 3570
spec 24449 690 24450
spec 24430 364 24451
spec 24399 112 24452
spec 24369 1 24453
mp 24340 24454 3570
mp 24313 24455 3570
subst 24328 112 1 24456 3570
intro 24457
* 6 798
s 24459
= 169 24460
imp 24461 89
all 24462
imp 24463 89
* 1 24460
+ 24465 17
= 861 24466
imp 24467 89
all 24468
imp 24469 89
imp 24470 89
imp 24464 24471
imp 24472 89
= 1 512
refl 364
law 24475
subst 24474 364 5 11964 24476
subst 24473 5 364 24477 3570
mp 24313 24458 24478
subst 24298 364 5 11964 24479
mp 23687 3570 24480
intro 24481
mp 24224 24291 24482
intro 24483
dne 24484
intro 24485
intro 24486
gen 24487
gen 24488
mp 23990 24223 24489
intro 24490
intro 24491
mp 24012 3570 3570
intro 24493
intro 24494
mp 24014 3570 24495
intro 24496
dne 24497
mp 24012 24492 24498
intro 24499
mp 24008 3570 3570
intro 24501
intro 24502
mp 24014 3570 24503
intro 24504
dne 24505
mp 24008 24500 24506
intro 24507
mp 24015 24508 3570
mp 24222 3570 24509
intro 24510
gen 24511
mp 24017 24215 24512
intro 24513
dne 24514
mp 23993 3570 24515
intro 24516
gen 24517
mp 23985 23986 24518
intro 24519
dne 24520
mp 23983 3570 24521
intro 24522
gen 24523
mp 23931 23976 24524
intro 24525
dne 24526
intro 24527
spec 9082 17 9084
mp 102 24529 9086
mp 423 24530 3570
mp 318 24528 24531
intro 24532
intro 24533
gen 24534
mp 23951 23975 24535
mp 23934 23942 24536
intro 24537
intro 24538
intro 24539
gen 24540
gen 24541
gen 24542
gen 24543
mp 664 23925 24544
intro 24545
+ 470 5
= 24547 364
imp 24548 89
all 24549
imp 24550 89
imp 24551 89
imp 616 24552
imp 24553 89
+ 470 17
= 24555 364
imp 24556 89
all 24557
imp 24558 89
imp 24559 89
imp 460 24560
imp 24561 89
= 665 23995
imp 24563 89
all 24564
imp 24565 89
* 23995 1
+ 24567 112
= 24568 512
imp 24569 89
all 24570
imp 24571 89
imp 24572 89
imp 24566 24573
imp 24574 89
= 7 23995
imp 24576 89
all 24577
imp 24578 89
+ 24567 5
= 24580 512
imp 24581 89
all 24582
imp 24583 89
imp 24584 89
imp 24579 24585
imp 24586 89
imp 24587 12350
imp 24575 24588
* 24030 1
+ 24590 17
= 24591 519
imp 24592 89
all 24593
imp 24594 89
imp 24595 89
imp 24034 24596
imp 24597 89
= 7 24030
imp 24599 89
all 24600
imp 24601 89
+ 24590 5
= 24603 519
imp 24604 89
all 24605
imp 24606 89
imp 24607 89
imp 24602 24608
imp 24609 89
imp 24610 104
imp 24598 24611
all 24612
= 587 690
imp 24614 89
all 24615
imp 24616 89
imp 24617 89
imp 586 24618
imp 24619 89
= 228 690
imp 24621 89
all 24622
imp 24623 89
imp 24624 89
imp 226 24625
imp 24626 89
imp 24627 104
imp 24620 24628
all 24629
all 24630
spec 606 127 3570
spec 24631 241 24632
spec 24613 5 24633
spec 24589 1 24634
+ 24000 5
= 512 24636
imp 24637 89
all 24638
imp 24639 89
imp 24640 89
imp 24579 24641
imp 24642 89
imp 24643 24587
* 514 1
+ 24645 5
= 24646 519
imp 24647 89
all 24648
imp 24649 89
imp 24650 89
imp 518 24651
imp 24652 89
imp 528 24653
all 24654
= 248 690
imp 24656 89
all 24657
imp 24658 89
imp 24659 89
imp 246 24660
imp 24661 89
imp 22032 24662
all 24663
all 24664
spec 611 127 3570
spec 24665 112 24666
spec 24655 17 24667
spec 24644 5 24668
mp 469 24669 3570
mp 24562 24635 24670
spec 24644 1 24668
mp 624 24672 3570
mp 24554 24671 24673
intro 24674
intro 24675
gen 24676
gen 24677
gen 24678
gen 24679
gen 24680
mp 631 24546 24681
intro 24682
mp 246 3570 3570
intro 24684
intro 24685
mp 263 3570 24686
intro 24687
dne 24688
mp 246 3570 24689
mp 261 3570 3570
intro 24691
intro 24692
mp 263 3570 24693
intro 24694
dne 24695
spec 24557 1 3570
* 428 5
+ 24698 17
= 24699 1
= 1 364
refl 127
law 24702
subst 24701 127 257 3570 24703
= 24699 42
= 470 461
spec 66 242 3570
spec 24706 1 24707
refl 248
law 24709
subst 24705 247 256 24708 24710
subst 24700 257 127 24704 24711
mp 249 24697 24712
intro 24713
mp 24559 3570 24714
intro 24715
gen 24716
mp 260 24696 24717
intro 24718
dne 24719
mp 252 24690 24720
intro 24721
intro 24722
gen 24723
gen 24724
gen 24725
gen 24726
mp 612 24683 24727
intro 24728
imp 573 89
all 24730
= 112 17
+ 568 17
= 569 24733
= 19578 23741
= 127 112
imp 24735 24736
= 17899 13
imp 24738 12561
all 24739
spec 46 112 3570
spec 24740 17 24741
spec 24737 568 24742
* 563 17
+ 24744 127
= 24745 1
* 563 1
+ 24747 112
+ 24744 112
= 24748 24749
+ 23443 112
= 24751 512
+ 24747 127
= 24753 512
imp 24754 204
imp 24752 24755
imp 4624 24756
= 1019 1725
imp 24758 89
all 24759
imp 24760 89
+ 23558 127
= 24762 519
* 1264 1
+ 24764 364
= 24765 519
imp 24766 204
imp 24763 24767
imp 24761 24768
all 24769
= 1265 3510
imp 24771 89
all 24772
imp 24773 89
+ 23750 364
= 24775 690
* 1725 1
+ 24777 17
= 24778 690
imp 24779 204
imp 24776 24780
imp 24774 24781
all 24782
all 24783
* 3510 5
+ 24785 112
= 24786 739
* 3510 1
+ 24788 17
= 24789 739
imp 24790 204
imp 24787 24791
imp 4809 24792
all 24793
all 24794
all 24795
= 569 798
= 572 798
imp 24798 204
imp 24797 24799
imp 567 24800
all 24801
all 24802
all 24803
all 24804
spec 581 364 3570
spec 24805 127 24806
spec 24796 17 24807
spec 24784 112 24808
spec 24770 1 24809
spec 24757 5 24810
mp 6128 24811 3570
mp 573 24812 3570
mp 570 24813 3570
mp 108 16831 24814
= 1019 1264
imp 24816 89
all 24817
imp 24818 89
= 24745 512
= 24748 512
imp 24821 318
imp 24820 24822
imp 24819 24823
= 1265 1725
imp 24825 89
all 24826
imp 24827 89
+ 23558 364
= 24829 519
+ 24764 127
= 24831 519
imp 24832 204
imp 24830 24833
imp 24828 24834
all 24835
= 1726 3510
imp 24837 89
all 24838
imp 24839 89
+ 23750 512
= 24841 690
imp 24842 24780
imp 24840 24843
all 24844
all 24845
spec 24796 112 24807
spec 24846 17 24847
spec 24836 5 24848
spec 24824 1 24849
mp 567 24850 3570
mp 570 24851 3570
mp 573 24852 3570
mp 204 24815 24853
subst 11961 5 1 24854 11963
subst 11887 1 5 24855 11889
refl 24733
law 24857
subst 24750 5 1 24856 24858
= 1 24751
refl 572
law 24861
subst 24860 572 364 3570 24862
subst 16876 572 24733 24859 24863
subst 24746 364 24733 24864 3570
mp 24734 24743 24865
mp 24732 3570 24866
intro 24867
gen 24868
mp 24731 3570 24869
intro 24870
dne 24871
mp 37 3570 24872
intro 24873
gen 24874
mp 590 3570 24875
intro 24876
dne 24877
intro 24878
mp 598 3570 3570
intro 24880
intro 24881
mp 600 3570 24882
intro 24883
dne 24884
mp 598 24879 24885
intro 24886
mp 226 3570 3570
intro 24888
intro 24889
mp 600 3570 24890
intro 24891
dne 24892
mp 226 24887 24893
intro 24894
mp 601 24895 3570
intro 24896
mp 591 3570 3570
intro 24898
intro 24899
mp 593 3570 24900
intro 24901
dne 24902
mp 591 24897 24903
intro 24904
mp 586 3570 3570
intro 24906
intro 24907
mp 593 3570 24908
intro 24909
dne 24910
mp 586 24905 24911
intro 24912
mp 594 24913 3570
intro 24914
intro 24915
gen 24916
gen 24917
gen 24918
gen 24919
mp 607 24729 24920
intro 24921
s 24745
+ 24923 1
= 24924 24745
imp 24925 89
all 24926
imp 24927 89
spec 181 569 3570
+ 24751 1
= 24930 24745
imp 24931 89
all 24932
imp 24933 89
= 24924 24751
imp 24935 89
all 24936
imp 24937 89
* 1264 112
+ 24939 364
s 24940
+ 24941 1
* 1264 17
+ 24943 127
= 24942 24944
imp 24945 89
all 24946
imp 24947 89
+ 24944 1
= 24949 5
imp 24950 89
all 24951
imp 24952 89
= 24942 5
imp 24954 89
all 24955
imp 24956 89
imp 24953 24957
imp 24948 24958
* 1725 127
+ 24960 512
s 24961
+ 24962 1
= 24963 17
imp 24964 89
all 24965
imp 24966 89
= 24963 5
imp 24968 89
all 24969
imp 24970 89
imp 108 24971
imp 24967 24972
all 24973
s 569
spec 125 24975 3570
spec 24974 572 24976
spec 24959 569 24977
+ 24744 563
+ 24979 1
= 24980 24751
imp 24981 89
all 24982
imp 24983 89
= 24924 24979
imp 24985 89
all 24986
imp 24987 89
+ 24939 1264
= 24942 24989
imp 24990 89
all 24991
imp 24992 89
+ 24989 1
= 24994 5
imp 24995 89
all 24996
imp 24997 89
imp 24998 24957
imp 24993 24999
+ 568 561
spec 24974 25001 24976
spec 25000 572 25002
+ 24744 561
+ 25004 1
= 25005 24979
imp 25006 89
all 25007
imp 25008 89
= 24924 25004
imp 25010 89
all 25011
imp 25012 89
+ 24939 563
= 24942 25014
imp 25015 89
all 25016
imp 25017 89
+ 25014 1
= 25019 5
imp 25020 89
all 25021
imp 25022 89
imp 25023 24957
imp 25018 25024
+ 568 222
spec 24974 25026 24976
spec 25025 25001 25027
= 24975 25026
= 24923 1
imp 25030 24957
spec 110 24975 3570
spec 25031 25026 25032
= 1 25004
addS 568 112
law 25035
refl 25026
law 25037
subst 25034 25026 24975 25036 25038
mp 25029 25033 25039
mp 25013 25028 25040
+ 24744 1
= 25042 24744
imp 25043 89
all 25044
imp 25045 89
+ 24939 1
= 25047 24939
imp 25048 89
all 25049
imp 25050 89
+ 24939 5
= 25019 25052
imp 25053 89
all 25054
imp 25055 89
imp 6922 25056
imp 25051 25057
+ 24960 1
= 25059 24960
imp 25060 89
all 25061
imp 25062 89
+ 24960 17
+ 25064 1
+ 24960 5
= 25065 25066
imp 25067 89
all 25068
imp 25069 89
imp 108 25070
imp 25063 25071
all 25072
* 3510 364
+ 25074 1
= 25075 112
imp 25076 89
all 25077
imp 25078 89
+ 25074 17
+ 25080 1
= 25081 135
imp 25082 89
all 25083
imp 25084 89
imp 108 25085
imp 25079 25086
all 25087
all 25088
spec 144 568 3570
spec 25089 568 25090
spec 25073 222 25091
spec 25058 561 25092
spec 92 568 3570
mp 25046 25093 25094
mp 567 25095 3570
mp 25009 25041 25096
mp 24988 25003 25097
+ 23443 1
= 25099 24751
imp 25100 89
all 25101
imp 25102 89
= 24980 23443
imp 25104 89
all 25105
imp 25106 89
= 24994 24943
imp 25108 89
all 25109
imp 25110 89
+ 24943 1
= 25112 5
imp 25113 89
all 25114
imp 25115 89
imp 25116 24998
imp 25111 25117
+ 24960 1725
+ 25119 1
= 25120 17
imp 25121 89
all 25122
imp 25123 89
= 25120 5
imp 25125 89
all 25126
imp 25127 89
imp 108 25128
imp 25124 25129
all 25130
spec 125 25001 3570
spec 25131 571 25132
spec 25118 572 25133
* 563 168
+ 25135 1
= 25136 23443
imp 25137 89
all 25138
imp 25139 89
= 24980 25135
imp 25141 89
all 25142
imp 25143 89
* 1264 222
= 24994 25145
imp 25146 89
all 25147
imp 25148 89
+ 25145 1
= 25150 5
imp 25151 89
all 25152
imp 25153 89
imp 25154 24998
imp 25149 25155
* 561 6
spec 25131 25157 25132
spec 25156 571 25158
= 25001 25157
= 24979 1
imp 25161 24998
spec 110 25001 3570
spec 25162 25157 25163
= 1 25135
mulS 561 5
law 25166
refl 25157
law 25168
subst 25165 25157 25001 25167 25169
mp 25160 25164 25170
mp 25144 25159 25171
= 1019 563
imp 25173 89
all 25174
imp 25175 89
= 1265 1264
imp 25177 89
all 25178
imp 25179 89
= 25150 23558
imp 25181 89
all 25182
imp 25183 89
imp 5275 25184
imp 25180 25185
= 1726 1725
imp 25187 89
all 25188
imp 25189 89
* 1725 17
+ 25191 1
= 25192 23750
imp 25193 89
all 25194
imp 25195 89
imp 108 25196
imp 25190 25197
all 25198
= 3721 112
imp 25200 89
all 25201
imp 25202 89
* 3510 17
+ 25204 1
= 25205 148
imp 25206 89
all 25207
imp 25208 89
imp 108 25209
imp 25203 25210
all 25211
all 25212
spec 157 561 3570
spec 25213 561 25214
spec 25199 6 25215
spec 25186 1 25216
spec 92 561 3570
mp 25176 25217 25218
mp 186 25219 3570
mp 25140 25172 25220
mp 25107 25134 25221
= 572 572
spec 25101 17 3570
mp 25223 25224 24862
intro 25225
mp 25103 25222 25226
mp 24984 25098 25227
mp 24938 24978 25228
= 572 569
= 24751 1
imp 25231 24953
spec 110 572 3570
spec 25232 569 25233
= 1 24745
refl 569
law 25236
subst 25235 569 364 3570 25237
subst 25231 364 569 25238 3570
mp 25230 25234 25239
mp 24934 25229 25240
mp 24928 24929 25241
intro 25242
mp 186 25243 23109
intro 25244
dne 25245
intro 25246
intro 25247
intro 25248
gen 25249
gen 25250
gen 25251
gen 25252
gen 25253
gen 25254
mp 582 24922 25255
intro 25256
imp 11887 89
spec 210 1 3570
spec 209 5 25259
imp 326 318
spec 206 5 3570
spec 25261 1 25262
mp 200 25263 3570
mp 204 25260 25264
imp 12350 121
spec 110 5 3570
spec 25266 1 25267
subst 11887 1 5 3570 11889
mp 104 25268 25269
mp 108 3570 25270
intro 25271
mp 25258 25265 25272
intro 25273
gen 25274
gen 25275
mp 560 25257 25276
intro 25277
+ 5 256
= 25279 127
spec 24153 256 3570
* 5 428
+ 17 25282
= 25283 1
= 25 42
spec 15 5 3570
spec 25285 256 25286
subst 25284 257 127 24704 25287
mp 25280 25281 25288
intro 25289
mp 24155 3570 25290
intro 25291
gen 25292
mp 260 24696 25293
intro 25294
dne 25295
intro 25296
gen 25297
gen 25298
gen 25299
gen 25300
mp 557 25278 25301
intro 25302
* 6 364
s 25304
* 25305 1
* 23995 17
s 25307
= 25306 25308
imp 25309 89
all 25310
imp 25311 89
imp 3832 25312
all 25313
imp 25314 89
all 25315
imp 204 368
imp 283 25317
all 25318
* 6 512
s 25320
* 25321 1
* 20971 17
s 25323
= 25322 25324
imp 25325 89
all 25326
imp 25327 89
imp 423 25328
all 25329
imp 25330 89
all 25331
imp 25332 89
imp 25319 25333
imp 359 25334
spec 442 17 3570
spec 25335 5 25336
mp 493 25337 3570
mp 500 25338 3570
+ 24000 112
= 5 25340
imp 25341 89
all 25342
imp 25343 89
imp 25344 89
imp 24566 25345
imp 25346 89
imp 699 23687
imp 683 25348
all 25349
all 25350
imp 25351 89
imp 25347 25352
imp 25353 89
imp 25354 89
all 25355
imp 25356 89
s 24698
* 427 364
+ 25359 17
* 25358 25360
+ 364 25361
= 25362 462
imp 25363 89
all 25364
imp 25365 89
imp 25366 89
imp 460 25367
imp 25368 89
* 24030 112
s 25370
* 24029 519
+ 25372 127
* 25371 25373
+ 519 25374
= 25375 521
imp 25376 89
all 25377
imp 25378 89
imp 25379 89
imp 518 25380
imp 25381 89
imp 528 25382
imp 511 25383
all 25384
all 25385
imp 25386 89
imp 25369 25387
imp 25388 89
s 247
* 241 127
+ 25391 5
* 25390 25392
+ 127 25393
spec 25355 25394 3570
= 25 427
imp 25396 89
all 25397
imp 25398 89
imp 121 16835
spec 175 5 3570
spec 25400 241 25401
= 128 427
imp 25403 89
all 25404
imp 25405 89
= 25 127
imp 25407 89
all 25408
imp 25409 89
= 113 364
imp 25411 89
all 25412
imp 25413 89
imp 10708 121
imp 25414 25415
= 128 17
imp 25417 89
all 25418
imp 25419 89
imp 108 635
imp 25420 25421
all 25422
spec 125 5 3570
spec 25423 112 25424
spec 25416 241 25425
mp 25410 25426 3570
+ 17354 1
= 25428 427
imp 25429 89
all 25430
imp 25431 89
= 128 17354
imp 25433 89
all 25434
imp 25435 89
= 10104 17357
imp 25437 89
all 25438
imp 25439 89
+ 17357 1
= 25441 5
imp 25442 89
all 25443
imp 25444 89
imp 25445 10708
imp 25440 25446
spec 10721 19191 10722
spec 25447 241 25448
= 112 19191
imp 11803 10708
spec 110 112 3570
spec 25451 19191 25452
= 1 17354
refl 19191
law 25455
subst 25454 19191 112 19202 25456
mp 25450 25453 25457
mp 25436 25449 25458
= 128 127
imp 25460 89
all 25461
imp 25462 89
= 216 222
imp 25464 89
all 25465
imp 25466 89
= 216 561
imp 25468 89
all 25469
imp 25470 89
= 25441 568
imp 25472 89
all 25473
imp 25474 89
imp 10708 25475
imp 25471 25476
= 216 563
imp 25478 89
all 25479
imp 25480 89
* 51 17
+ 25482 1
= 25483 23443
imp 25484 89
all 25485
imp 25486 89
imp 108 25487
imp 25481 25488
all 25489
= 25483 148
imp 25491 89
all 25492
imp 25493 89
imp 108 25494
imp 493 25495
all 25496
all 25497
spec 157 51 3570
spec 25498 168 25499
spec 25490 112 25500
spec 25477 112 25501
spec 220 17 3570
mp 25467 25502 25503
spec 92 112 3570
mp 25463 25504 25505
mp 25432 25459 25506
mp 25406 25427 25507
mp 25399 25402 25508
mp 460 3570 25509
* 1 25392
+ 25511 127
* 25512 242
+ 25513 5
= 25394 25514
spec 25364 25512 3570
s 470
* 25517 25360
+ 364 25518
* 1 25360
+ 25520 364
* 25521 428
+ 25522 17
= 25519 25523
s 24567
* 23994 512
+ 25526 5
* 25525 25527
+ 512 25528
* 1 25527
+ 25530 512
* 25531 23995
+ 25532 5
= 25529 25533
all 25534
s 24590
* 24029 17
+ 25537 5
* 25536 25538
+ 17 25539
* 1 25538
+ 25541 17
* 25542 24030
+ 25543 5
= 25540 25544
all 25545
all 25546
spec 455 241 3570
spec 25547 127 25548
spec 25535 5 25549
spec 25524 1 25550
mp 25515 25516 25551
intro 25552
mp 25366 25510 25553
intro 25554
mp 25369 3570 25555
= 24645 25374
imp 25557 89
all 25558
imp 25559 89
* 22496 1
= 25561 5
imp 25562 89
all 25563
imp 25564 89
= 17562 23141
imp 25566 89
all 25567
imp 25568 89
imp 25569 89
imp 23140 25570
imp 25571 89
imp 25565 25572
imp 23148 25573
+ 25526 112
* 25308 25575
= 169 23150
imp 25577 89
all 25578
imp 25579 89
+ 23155 17
= 739 25581
imp 25582 89
all 25583
imp 25584 89
imp 25585 89
imp 25580 25586
imp 25587 89
* 23150 1
= 25589 5
imp 25590 89
all 25591
imp 25592 89
= 22673 25581
imp 25594 89
all 25595
imp 25596 89
imp 25597 89
imp 25580 25598
imp 25599 89
imp 25593 25600
imp 25588 25601
all 25602
= 169 23817
imp 25604 89
all 25605
imp 25606 89
+ 23822 17
= 798 25608
imp 25609 89
all 25610
imp 25611 89
imp 25612 89
imp 25607 25613
imp 25614 89
* 23817 1
= 25616 5
imp 25617 89
all 25618
imp 25619 89
= 22680 25608
imp 25621 89
all 25622
imp 25623 89
imp 25624 89
imp 25607 25625
imp 25626 89
imp 25620 25627
imp 25615 25628
all 25629
all 25630
= 861 462
imp 25632 89
all 25633
imp 25634 89
imp 25635 89
imp 460 25636
imp 25637 89
= 21266 462
imp 25639 89
all 25640
imp 25641 89
imp 25642 89
imp 460 25643
imp 25644 89
imp 474 25645
imp 25638 25646
all 25647
all 25648
all 25649
spec 488 512 3570
spec 25650 364 25651
spec 25631 5 25652
spec 25603 1 25653
spec 25574 25576 25654
mp 528 25655 3570
= 24645 25371
imp 25657 89
all 25658
imp 25659 89
* 1264 519
s 25661
* 25662 127
s 25663
= 25561 25664
imp 25665 89
all 25666
imp 25667 89
* 25664 5
= 25561 25669
imp 25670 89
all 25671
imp 25672 89
imp 25668 25673
= 25589 17
imp 25675 89
all 25676
imp 25677 89
= 25589 69
imp 25679 89
all 25680
imp 25681 89
imp 25678 25682
all 25683
spec 303 25305 3570
spec 25684 25308 25685
spec 25674 25575 25686
* 6 519
s 25688
* 25689 1
= 25690 25664
imp 25691 89
all 25692
imp 25693 89
imp 1667 25694
spec 25695 5 3570
mp 511 25696 3570
mp 25660 25687 25697
mp 25560 25656 25698
intro 25699
intro 25700
gen 25701
gen 25702
mp 25386 25556 25703
intro 25704
mp 25389 25395 25705
intro 25706
mp 25357 3570 25707
intro 25708
gen 25709
mp 25316 25339 25710
intro 25711
dne 25712
intro 25713
intro 25714
intro 25715
gen 25716
gen 25717
gen 25718
gen 25719
mp 552 25303 25720
intro 25721
mp 460 3570 3570
intro 25723
intro 25724
mp 468 3570 25725
intro 25726
dne 25727
mp 460 3570 25728
mp 466 3570 3570
intro 25730
intro 25731
mp 468 3570 25732
intro 25733
dne 25734
= 812 25340
imp 25736 89
all 25737
imp 25738 89
= 24567 17
imp 25740 89
all 25741
+ 519 112
+ 24035 127
= 25743 25744
imp 25745 89
all 25746
imp 25747 89
* 8 23995
+ 25749 112
= 812 25750
spec 25746 8 3570
* 18 24030
+ 25753 127
= 23741 25754
* 5 23995
+ 25756 112
= 1 519
refl 512
law 25759
subst 25758 512 25757 3570 25760
* 17 24030
+ 25762 127
+ 25763 1
= 25764 25754
* 24030 5
= 1 25766
refl 24567
law 25768
subst 25767 24567 17 3570 25769
subst 12008 17 24567 25770 12010
+ 25763 25766
= 25772 1
* 127 364
* 1 25774
* 5 25774
* 5 364
+ 25777 112
+ 25776 25778
+ 5 25779
+ 17625 25780
+ 25775 25781
+ 1 25782
= 1 25754
= 25754 1
+ 25776 25777
+ 5 25786
+ 17625 25787
+ 25775 25788
+ 1 25789
+ 25790 112
* 364 512
* 5 25792
* 5 512
* 17 25792
* 17 512
+ 25795 25796
+ 17 25797
+ 25794 25798
+ 25793 25799
+ 5 25800
+ 25801 127
= 25802 1
+ 25789 112
+ 1 25804
+ 25800 127
+ 5 25806
= 25807 8
= 25806 1
+ 25788 112
+ 25775 25810
+ 25799 127
+ 25793 25812
+ 25793 1
= 25813 25814
= 25812 1
+ 25787 112
+ 17625 25817
+ 25798 127
+ 25794 25819
+ 25794 1
= 25820 25821
= 25819 1
+ 25786 112
+ 5 25824
+ 25797 127
+ 17 25826
= 25827 25
+ 25797 1
+ 25796 1
+ 25795 25830
= 25829 25831
* 512 519
* 112 25833
+ 25834 5
+ 25835 1
+ 25834 8
= 25836 25837
all 25838
spec 23 25776 3570
spec 25839 25777 25840
spec 25832 112 25841
refl 25825
law 25843
subst 25828 25824 25779 25842 25844
+ 25798 1
+ 17 25829
= 25846 25847
+ 112 8
= 159 25849
all 25850
spec 23 5 3570
spec 25851 25786 25852
spec 25848 112 25853
subst 25823 25825 25780 25845 25854
refl 25818
law 25856
subst 25822 25817 25780 25855 25857
+ 25799 1
+ 25794 25846
= 25859 25860
* 17 519
+ 25862 5
+ 25863 1
+ 25862 8
= 25864 25865
all 25866
spec 23 17625 3570
spec 25867 25787 25868
spec 25861 112 25869
subst 25816 25818 25781 25858 25870
refl 25811
law 25872
subst 25815 25810 25781 25871 25873
+ 25800 1
+ 25793 25859
= 25875 25876
* 17 25833
+ 25878 5
+ 25879 1
+ 25878 8
= 25880 25881
all 25882
spec 23 25775 3570
spec 25883 25788 25884
spec 25877 112 25885
subst 25809 25811 25782 25874 25886
refl 25805
law 25888
subst 25808 25804 25782 25887 25889
+ 25801 1
+ 5 25875
= 25891 25892
spec 23 1 3570
spec 22 25789 25894
spec 25893 112 25895
subst 25803 25805 25783 25890 25896
= 25754 19578
= 25753 1
+ 25774 364
+ 51 25900
* 13 25901
+ 5 17
+ 25792 512
+ 51 25904
* 25903 25905
= 25906 1
+ 25775 17625
+ 1 25908
+ 25909 25787
+ 25793 25794
+ 5 25911
+ 25912 25798
= 25913 1
+ 25908 25787
+ 1 25915
+ 25911 25798
+ 5 25917
= 25918 8
+ 25911 1
+ 25793 25821
= 25920 25921
spec 25883 17625 25884
spec 25922 25787 25923
refl 25916
law 25925
subst 25919 25915 25789 25924 25926
+ 25912 1
+ 5 25920
= 25928 25929
spec 22 25908 25894
spec 25930 25787 25931
subst 25914 25916 25790 25927 25932
* 1 25901
* 5 25901
+ 25934 25935
* 5 25905
* 17 25905
+ 25937 25938
= 25939 1
+ 25909 25935
+ 25912 25938
= 25942 25928
= 25938 1
* 5 51
* 5 25900
+ 25945 25946
* 17 51
* 17 25904
+ 25948 25949
= 25950 1
+ 5 25946
+ 17 25949
= 25953 25
+ 25792 1
* 17 25955
+ 25795 70
= 25956 25957
* 112 8
+ 148 292
= 25959 25960
all 25961
spec 74 5 3570
spec 25962 25774 25963
spec 25958 364 25964
refl 25952
law 25966
subst 25954 25946 25786 25965 25967
+ 1 25949
= 25950 25969
spec 53 5 3570
refl 25947
law 25972
subst 25970 25945 5 25971 25973
subst 25951 25952 25787 25968 25974
* 17 216
+ 25948 70
= 25976 25977
spec 25962 51 25963
spec 25978 25900 25979
subst 25944 25947 25787 25975 25980
refl 25941
law 25982
subst 25943 25935 25787 25981 25983
+ 1 25938
= 25939 25985
= 25937 1
* 1 25900
+ 52 25988
* 5 25904
+ 25945 25990
= 25991 1
+ 1 25988
+ 5 25990
= 25994 8
* 5 25955
+ 25793 59
= 25996 25997
spec 74 1 3570
spec 73 25774 25999
spec 25998 364 26000
refl 25993
law 26002
subst 25995 25988 25908 26001 26003
+ 1 25990
= 25991 26005
spec 53 1 3570
refl 25989
law 26008
subst 26006 52 1 26007 26009
subst 25992 25993 25909 26004 26010
* 5 216
+ 25945 59
= 26012 26013
spec 73 51 25999
spec 26014 25900 26015
subst 25987 25989 25909 26011 26016
refl 25936
law 26018
subst 25986 25934 25909 26017 26019
subst 25940 25941 25910 25984 26020
* 25903 1
+ 59 70
= 26022 26023
spec 80 1 3570
spec 79 5 26025
spec 26024 25901 26026
subst 25907 25936 25910 26021 26027
subst 25907 25910 25790 25933 26028
* 13 23995
* 25903 24030
= 26031 26022
= 24030 1
+ 25900 51
+ 25904 51
= 26035 1
+ 25774 17773
+ 25792 216
+ 51 25955
= 26038 26039
+ 25833 8
+ 25833 1
+ 5 26042
= 26041 26043
all 26044
spec 34 25774 3570
spec 26045 51 26046
spec 26040 364 26047
+ 25774 17903
+ 25792 18295
= 26050 25955
refl 26049
law 26052
subst 26051 17903 17773 19786 26053
+ 25904 1
+ 25792 6915
= 26055 26056
+ 25833 5
+ 26058 1
= 26059 26041
all 26060
spec 23 25774 3570
spec 26061 364 26062
spec 26057 51 26063
subst 26036 26049 26037 26054 26064
subst 26036 26037 25901 26048 26065
s 25900
= 1 26035
+ 25900 0
s 26069
+ 25904 0
s 26071
= 26072 193
add0 25900
law 26074
refl 26070
law 26076
subst 26073 26069 25900 26075 26077
addS 25900 0
law 26079
subst 26036 26070 26067 26078 26080
refl 26034
law 26082
subst 26068 26034 26067 26081 26083
= 24030 193
= 24029 1
* 17771 364
* 17773 512
= 26088 1
+ 364 25774
spec 19239 25774 19240
+ 17357 25774
+ 17355 25792
+ 1 25792
= 26093 26094
refl 26092
law 26096
subst 26095 17357 364 19196 26097
* 17773 1
* 364 1
+ 55 26100
= 26099 26101
spec 17403 127 17404
spec 26102 364 26103
subst 26089 26092 26090 26098 26104
subst 26089 26090 25900 26091 26105
= 24029 19401
refl 23994
law 26108
subst 26107 561 17771 17922 26109
subst 26086 26087 25900 26106 26110
refl 23995
law 26112
subst 26085 23994 25900 26111 26113
subst 26033 26067 26034 26084 26114
subst 26033 26034 25901 26066 26115
refl 26030
law 26117
subst 26032 23995 25901 26116 26118
= 25753 24035
spec 25285 1 25286
refl 25749
law 26122
subst 26120 8 13 26121 26123
subst 25899 26030 25902 26119 26124
subst 25899 25902 25790 26029 26125
refl 25750
law 26127
subst 25898 25749 25790 26126 26128
subst 25785 25791 25783 25897 26129
subst 25784 25750 25783 26130 26128
+ 25780 25909
+ 25796 127
+ 25795 26133
+ 17 26134
+ 26135 25912
= 26136 1
+ 17625 25779
+ 25775 26138
+ 1 26139
+ 5 26140
+ 25794 26134
+ 25793 26142
+ 5 26143
+ 17 26144
= 26145 1
+ 5 26139
+ 1 26147
+ 17 26143
+ 5 26149
= 26150 8
= 26149 1
+ 5 26138
+ 25775 26153
+ 17 26142
+ 25793 26155
= 26156 25814
+ 17 25821
+ 25794 25
= 26158 26159
+ 5 113
= 25849 26161
all 26162
spec 34 5 3570
spec 26163 17625 26164
spec 26160 25779 26165
refl 26154
law 26167
subst 26157 26153 25781 26166 26168
+ 17 25814
+ 25793 25
= 26170 26171
spec 26163 25775 26164
spec 26172 26138 26173
subst 26152 26154 25782 26169 26174
refl 26148
law 26176
subst 26151 26147 25782 26175 26177
spec 26163 1 26164
spec 32 26139 26179
subst 26146 26148 25783 26178 26180
+ 25779 25909
+ 5 26182
+ 26134 25912
+ 17 26184
= 26185 25
= 26184 1
+ 17625 25778
+ 25775 26188
+ 1 26189
+ 25776 26190
+ 25794 26133
+ 25793 26192
+ 5 26193
+ 25795 26194
= 26195 1
+ 25776 26189
+ 1 26197
+ 25795 26193
+ 5 26199
= 26200 8
= 26199 1
+ 25776 26188
+ 25775 26203
+ 25795 26192
+ 25793 26205
= 26206 25814
+ 25795 25821
+ 25795 1
+ 25794 26209
= 26208 26210
+ 25834 1
+ 5 26212
= 25837 26213
all 26214
spec 34 25776 3570
spec 26215 17625 26216
spec 26211 25778 26217
refl 26204
law 26219
subst 26207 26203 26138 26218 26220
+ 25795 25814
+ 25793 26209
= 26222 26223
spec 26215 25775 26216
spec 26224 26188 26225
subst 26202 26204 26139 26221 26226
refl 26198
law 26228
subst 26201 26197 26139 26227 26229
+ 25795 8
+ 5 26209
= 26231 26232
spec 26215 1 26216
spec 26233 26189 26234
subst 26196 26198 26140 26230 26235
+ 25778 25909
+ 25776 26237
+ 26133 25912
+ 25795 26239
= 26240 26209
= 26239 1
+ 17625 112
+ 25775 26243
+ 1 26244
+ 25777 26245
+ 25794 127
+ 25793 26247
+ 5 26248
+ 25796 26249
= 26250 1
+ 25777 26244
+ 1 26252
+ 25796 26248
+ 5 26254
= 26255 8
= 26254 1
+ 25777 26243
+ 25775 26258
+ 25796 26247
+ 25793 26260
= 26261 25814
+ 25796 25821
+ 25794 25830
= 26263 26264
* 112 519
+ 26266 8
+ 26266 1
+ 5 26268
= 26267 26269
all 26270
spec 34 25777 3570
spec 26271 17625 26272
spec 26265 112 26273
refl 26259
law 26275
subst 26262 26258 26188 26274 26276
+ 25796 25814
+ 25793 25830
= 26278 26279
spec 26271 25775 26272
spec 26280 26243 26281
subst 26257 26259 26189 26277 26282
refl 26253
law 26284
subst 26256 26252 26189 26283 26285
+ 25796 8
+ 5 25830
= 26287 26288
spec 26271 1 26272
spec 26289 26244 26290
subst 26251 26253 26190 26286 26291
+ 112 25909
+ 25777 26293
+ 127 25912
+ 25796 26295
= 26296 25830
= 26295 1
+ 112 25908
+ 1 26299
+ 127 25911
+ 5 26301
= 26302 8
= 26301 1
+ 112 17625
+ 25775 26305
+ 127 25794
+ 25793 26307
= 26308 25814
spec 19579 17625 19580
refl 26306
law 26311
subst 26309 26305 26243 26310 26312
+ 127 25814
+ 25793 128
= 26314 26315
spec 19496 25775 19497
spec 26316 17625 26317
subst 26304 26306 26244 26313 26318
refl 26300
law 26320
subst 26303 26299 26244 26319 26321
+ 127 8
+ 5 128
= 26323 26324
spec 19496 1 19497
spec 26325 25908 26326
subst 26298 26300 26245 26322 26327
refl 26294
law 26329
subst 26297 26293 26245 26328 26330
+ 26133 1
+ 25796 128
= 26332 26333
+ 26266 5
+ 26335 1
= 26336 26267
all 26337
spec 23 25777 3570
spec 26338 112 26339
spec 26334 25909 26340
subst 26242 26294 26246 26331 26341
subst 26242 26246 26190 26292 26342
refl 26238
law 26344
subst 26241 26237 26190 26343 26345
+ 26134 1
+ 25795 26332
= 26347 26348
spec 25839 25778 25840
spec 26349 25909 26350
subst 26187 26238 26191 26346 26351
subst 26187 26191 26140 26236 26352
refl 26183
law 26354
subst 26186 26182 26140 26353 26355
+ 26135 1
+ 17 26347
= 26357 26358
spec 25851 25779 25852
spec 26359 25909 26360
subst 26137 26183 26141 26356 26361
subst 26137 26141 25783 26181 26362
+ 25780 24567
+ 26135 25766
= 26365 26357
= 25766 1
* 25901 1
* 25905 5
= 26369 1
* 25900 1
+ 55 26371
* 25904 5
+ 17379 26373
= 26374 1
+ 1 26371
+ 5 26373
= 26377 8
= 26373 1
* 25774 1
+ 26380 26100
* 25792 5
* 512 5
+ 26382 26383
= 26384 1
+ 25775 26100
+ 25793 26383
= 26387 25814
* 512 1
= 26389 19401
spec 66 364 3570
spec 26390 1 26391
refl 26386
law 26393
subst 26388 26100 17625 26392 26394
+ 1 26383
= 26384 26396
= 26382 1
* 127 17625
* 364 25794
= 26400 1
* 19362 364
* 25777 1
* 5 26100
= 26403 26404
spec 86 1 3570
spec 85 127 26406
spec 26405 364 26407
* 127 1
* 26409 364
* 364 5
* 26411 512
= 26412 19401
= 26100 17625
spec 66 127 3570
spec 26414 1 26415
refl 26410
law 26417
subst 26413 26409 19362 26416 26418
= 1 26412
* 26411 1
* 364 59
= 26421 26422
* 26383 1
* 512 59
= 26424 26425
all 26426
spec 86 127 3570
spec 26427 1 26428
spec 26423 364 26429
subst 26420 26410 26399 26430 26418
subst 26401 26410 26402 26419 26431
subst 26401 26402 25775 26408 26432
* 127 26100
* 364 26383
= 26435 26100
refl 26434
law 26437
subst 26436 26100 17625 26392 26438
* 25792 1
* 364 26389
= 26440 26441
spec 26427 364 26428
spec 26442 1 26443
subst 26398 26434 26399 26439 26444
subst 26398 26399 25775 26433 26445
refl 26381
law 26447
subst 26397 26380 25775 26446 26448
subst 26385 26386 25908 26395 26449
* 25904 1
+ 26440 26389
= 26451 26452
* 26058 1
* 25833 1
+ 26455 59
= 26454 26456
all 26457
spec 80 25774 3570
spec 26458 364 26459
spec 26453 1 26460
subst 26379 26381 25908 26450 26461
refl 26376
law 26463
subst 26378 26371 25908 26462 26464
+ 1 26373
= 26374 26466
spec 56 1 3570
refl 26372
law 26469
subst 26467 55 1 26468 26470
subst 26375 26376 25909 26465 26471
* 25905 1
+ 55 26451
= 26473 26474
spec 17403 25900 17404
spec 26475 1 26476
subst 26370 26372 25909 26472 26477
= 25766 64
subst 26479 23995 25901 26116 25769
subst 26367 26368 25909 26478 26480
refl 26364
law 26482
subst 26366 24567 25909 26481 26483
+ 1 25766
= 25772 26485
= 25763 1
= 25763 19578
= 25762 1
= 25762 70
refl 25756
law 26491
subst 26490 23995 25901 26116 26492
subst 26489 25935 25787 25981 26493
refl 25757
law 26495
subst 26488 25756 25787 26494 26496
subst 26487 25817 25780 25855 26497
+ 25757 24567
refl 26499
law 26500
subst 26486 25757 25780 26498 26501
subst 25773 26364 26132 26484 26502
subst 25773 26132 25783 26363 26503
subst 25773 25783 25750 26131 26504
subst 25765 24567 17 25771 26505
subst 25755 25757 512 25761 26506
mp 25751 25752 26507
intro 26508
mp 25748 3570 26509
intro 26510
gen 26511
mp 25742 3570 26512
intro 26513
dne 26514
mp 25739 3570 26515
intro 26516
gen 26517
mp 465 25735 26518
intro 26519
dne 26520
mp 479 25729 26521
intro 26522
intro 26523
intro 26524
gen 26525
gen 26526
gen 26527
gen 26528
gen 26529
mp 489 25722 26530
intro 26531
* 127 112
+ 26533 17
* 666 26534
+ 112 26535
= 26536 1
* 5 112
* 1 26538
* 17 112
* 1 26540
* 112 112
* 17 26542
* 1 26543
+ 17 26540
+ 5 26545
+ 26544 26546
+ 26541 26547
+ 26539 26548
+ 64 26549
* 5 26534
+ 26551 112
* 26552 561
+ 26553 17
= 1 26554
= 26554 1
+ 26544 26545
+ 26541 26557
+ 26539 26558
+ 64 26559
+ 26560 5
* 5 17
* 17 127
* 5 26563
* 112 127
* 5 26565
* 127 127
* 112 26567
* 5 26568
+ 112 26565
+ 26569 26570
+ 26566 26571
+ 26564 26572
+ 26562 26573
+ 26574 17
= 26575 1
+ 26559 5
+ 64 26577
+ 26573 17
+ 26562 26579
+ 26562 1
= 26580 26581
= 26579 1
+ 26558 5
+ 26539 26584
+ 26572 17
+ 26564 26586
+ 26564 1
= 26587 26588
= 26586 1
+ 26557 5
+ 26541 26591
+ 26571 17
+ 26566 26593
+ 26566 1
= 26594 26595
= 26593 1
+ 26545 5
+ 26544 26598
+ 26570 17
+ 26569 26600
+ 26569 1
= 26601 26602
= 26600 1
+ 5 26540
+ 17 26605
+ 112 25
+ 17 113
= 26607 26608
all 26325
spec 34 17 3570
spec 26610 5 26611
spec 26609 26540 26612
+ 26540 5
+ 17 26614
+ 26565 17
+ 112 26616
= 26617 113
+ 26565 1
+ 1 26565
= 26619 26620
spec 15 26540 3570
spec 26621 5 26622
refl 26615
law 26624
subst 26618 26614 26605 26623 26625
+ 26570 1
+ 112 26619
= 26627 26628
+ 23361 1
= 26630 26323
all 26631
spec 23 17 3570
spec 26632 26540 26633
spec 26629 5 26634
subst 26604 26615 26606 26626 26635
subst 26604 26606 26546 26613 26636
refl 26599
law 26638
subst 26603 26598 26546 26637 26639
+ 26571 1
+ 26569 26627
= 26641 26642
* 364 364
* 127 26644
* 17 26645
+ 26646 5
+ 26647 1
+ 26646 8
= 26648 26649
all 26650
spec 23 26544 3570
spec 26651 26545 26652
spec 26643 5 26653
subst 26597 26599 26547 26640 26654
refl 26592
law 26656
subst 26596 26591 26547 26655 26657
+ 26572 1
+ 26566 26641
= 26659 26660
* 17 25774
+ 26662 5
+ 26663 1
+ 26662 8
= 26664 26665
all 26666
spec 23 26541 3570
spec 26667 26557 26668
spec 26661 5 26669
subst 26590 26592 26548 26658 26670
refl 26585
law 26672
subst 26589 26584 26548 26671 26673
+ 26573 1
+ 26564 26659
= 26675 26676
* 112 364
* 17 26678
+ 26679 5
+ 26680 1
+ 26679 8
= 26681 26682
all 26683
spec 23 26539 3570
spec 26684 26558 26685
spec 26677 5 26686
subst 26583 26585 26549 26674 26687
refl 26578
law 26689
subst 26582 26577 26549 26688 26690
+ 26574 1
+ 26562 26675
= 26692 26693
+ 26614 1
+ 26540 8
= 26695 26696
all 26697
spec 23 64 3570
spec 26698 26559 26699
spec 26694 5 26700
subst 26576 26578 26550 26691 26701
= 26554 42
= 26553 1
+ 26541 17
+ 64 26705
* 26706 19477
+ 26566 112
+ 26562 26708
* 26709 17771
= 26710 1
+ 64 26539
+ 26712 26558
+ 26562 26564
+ 26714 1
+ 26562 26588
= 26715 26716
spec 26698 26539 26699
spec 26717 26558 26718
* 64 19477
* 26705 19477
+ 26720 26721
* 26562 17771
* 26708 17771
+ 26723 26724
= 26725 1
+ 26712 26721
+ 26714 26724
= 26728 26715
= 26724 1
+ 26541 26544
+ 26731 26545
+ 26566 26569
+ 26733 1
+ 26566 26602
= 26734 26735
spec 26667 26544 26668
spec 26736 26545 26737
* 26541 19477
* 17 19477
+ 26739 26740
* 26566 17771
* 112 17771
+ 26742 26743
= 26744 1
+ 26731 26740
+ 26733 26743
= 26747 26734
= 26743 1
+ 25948 26540
* 112 51
+ 26751 26565
= 26752 26620
spec 53 17 3570
refl 26750
law 26755
subst 26753 25948 17 26754 26756
* 112 216
+ 26751 292
= 26758 26759
* 127 8
* 127 5
+ 26762 26409
= 26761 26763
all 26764
spec 74 17 3570
spec 26765 51 26766
spec 26760 112 26767
subst 26749 26750 26545 26757 26768
refl 26746
law 26770
subst 26748 26740 26545 26769 26771
+ 1 26743
= 26744 26773
= 26742 1
* 26541 51
* 26541 112
+ 26776 26777
* 26566 51
* 26566 127
+ 26779 26780
= 26781 1
+ 26541 26777
+ 26566 26780
= 26784 26595
= 26780 1
* 26540 112
* 1 26787
* 26565 127
* 5 26789
= 26790 59
* 26565 1
* 112 26409
= 26792 26793
* 26762 1
* 127 59
= 26795 26796
all 26797
spec 86 17 3570
spec 26798 112 26799
spec 26794 112 26800
refl 26788
law 26802
subst 26791 26787 26543 26801 26803
* 26566 1
* 5 26792
= 26805 26806
spec 85 26540 26406
spec 26807 112 26808
subst 26786 26788 26544 26804 26809
refl 26783
law 26811
subst 26785 26777 26544 26810 26812
+ 1 26780
= 26781 26814
spec 53 26541 3570
refl 26778
law 26817
subst 26815 26776 26541 26816 26818
subst 26782 26783 26731 26813 26819
* 26566 216
+ 26779 26805
= 26821 26822
* 26662 8
* 26662 5
* 26662 1
+ 26825 26826
= 26824 26827
all 26828
spec 74 26541 3570
spec 26829 51 26830
spec 26823 112 26831
subst 26775 26778 26731 26820 26832
refl 26741
law 26834
subst 26774 26739 26731 26833 26835
subst 26745 26746 26732 26772 26836
* 26708 1
+ 26805 292
= 26838 26839
* 26663 1
+ 26826 59
= 26841 26842
all 26843
spec 80 26541 3570
spec 26844 17 26845
spec 26840 19477 26846
subst 26730 26741 26732 26837 26847
subst 26730 26732 26558 26738 26848
refl 26727
law 26850
subst 26729 26721 26558 26849 26851
+ 1 26724
= 26725 26853
= 26723 1
* 64 51
* 64 112
+ 26856 26857
* 26562 51
* 26562 127
+ 26859 26860
= 26861 1
+ 64 26857
+ 26562 26860
= 26864 26581
* 26562 1
* 5 70
= 26866 26867
spec 85 5 26406
spec 26868 112 26869
refl 26863
law 26871
subst 26865 26857 26539 26870 26872
+ 1 26860
= 26861 26874
spec 53 64 3570
refl 26858
law 26877
subst 26875 26856 64 26876 26878
subst 26862 26863 26712 26873 26879
* 26562 216
+ 26859 26866
= 26881 26882
* 26540 8
* 26540 5
* 26540 1
+ 26885 26886
= 26884 26887
all 26888
spec 74 64 3570
spec 26889 51 26890
spec 26883 112 26891
subst 26855 26858 26712 26880 26892
refl 26722
law 26894
subst 26854 26720 26712 26893 26895
subst 26726 26727 26713 26852 26896
* 26709 1
+ 26866 26838
= 26898 26899
* 26614 1
+ 26886 59
= 26901 26902
all 26903
spec 80 64 3570
spec 26904 26705 26905
spec 26900 19477 26906
subst 26711 26722 26713 26897 26907
subst 26711 26713 26560 26719 26908
* 26706 222
* 26709 561
= 26911 26898
refl 26910
law 26913
subst 26912 222 19477 19598 26914
= 26553 19602
= 26552 1
+ 64 26541
+ 26918 17
+ 26562 26566
+ 26920 1
+ 26562 26595
= 26921 26922
spec 26698 26541 26699
spec 26923 17 26924
= 26552 23741
= 26551 1
* 1 26605
* 5 25
+ 26562 59
= 26929 26930
spec 73 5 25999
spec 26931 26540 26932
= 26551 59
= 26534 1
= 26534 42
= 26409 19362
spec 66 112 3570
spec 26937 17 26938
refl 445
law 26940
subst 26936 348 26540 26939 26941
subst 26935 26614 26605 26623 26942
refl 448
law 26944
subst 26934 445 26605 26943 26945
subst 26927 26928 26918 26933 26946
refl 449
law 26948
subst 26926 448 26918 26947 26949
subst 26917 26919 26706 26925 26950
refl 450
law 26952
subst 26916 449 26706 26951 26953
subst 26704 26910 26707 26915 26954
subst 26704 26707 26560 26909 26955
refl 451
law 26957
subst 26703 450 26560 26956 26958
subst 26556 26561 26550 26702 26959
subst 26555 451 26550 26960 26958
+ 26544 26605
+ 26541 26962
+ 26539 26963
+ 64 26964
+ 17 26965
+ 17 26565
+ 26569 26967
+ 26566 26968
+ 26564 26969
+ 26562 26970
+ 112 26971
= 26972 1
+ 17 26964
+ 64 26974
+ 112 26970
+ 26562 26976
= 26977 26581
= 26976 1
+ 17 26963
+ 26539 26980
+ 112 26969
+ 26564 26982
= 26983 26588
= 26982 1
+ 17 26962
+ 26541 26986
+ 112 26968
+ 26566 26988
= 26989 26595
= 26988 1
+ 26544 26606
+ 112 26967
+ 26569 26993
= 26994 26602
refl 26992
law 26996
subst 26995 26606 26546 26613 26997
+ 112 26602
+ 26569 113
= 26999 27000
spec 26610 26544 26611
spec 27001 26605 27002
subst 26991 26992 26547 26998 27003
refl 26987
law 27005
subst 26990 26986 26547 27004 27006
+ 112 26595
+ 26566 113
= 27008 27009
spec 26610 26541 26611
spec 27010 26962 27011
subst 26985 26987 26548 27007 27012
refl 26981
law 27014
subst 26984 26980 26548 27013 27015
+ 112 26588
+ 26564 113
= 27017 27018
spec 26610 26539 26611
spec 27019 26963 27020
subst 26979 26981 26549 27016 27021
refl 26975
law 27023
subst 26978 26974 26549 27022 27024
+ 112 26581
+ 26562 113
= 27026 27027
spec 26610 64 26611
spec 27028 26964 27029
subst 26973 26975 26550 27025 27030
= 26536 113
= 26535 1
* 1 112
+ 1 27034
+ 51 27035
* 27036 26605
* 5 127
+ 5 27038
+ 51 27039
* 27040 26967
= 27041 1
+ 26539 26731
+ 64 27043
+ 26605 27044
+ 26564 26733
+ 26562 27046
+ 26967 27047
= 27048 1
+ 26544 26540
+ 26541 27050
+ 26539 27051
+ 64 27052
+ 5 27053
+ 26569 26565
+ 26566 27055
+ 26564 27056
+ 26562 27057
+ 17 27058
= 27059 1
+ 5 27052
+ 64 27061
+ 17 27057
+ 26562 27063
= 27064 26581
= 27063 1
+ 5 27051
+ 26539 27067
+ 17 27056
+ 26564 27069
= 27070 26588
= 27069 1
+ 5 27050
+ 26541 27073
+ 17 27055
+ 26566 27075
= 27076 26595
+ 17 26602
+ 26569 25
= 27078 27079
spec 26163 26544 26164
spec 27080 26540 27081
refl 27074
law 27083
subst 27077 27073 26962 27082 27084
+ 17 26595
+ 26566 25
= 27086 27087
spec 26163 26541 26164
spec 27088 27050 27089
subst 27072 27074 26963 27085 27090
refl 27068
law 27092
subst 27071 27067 26963 27091 27093
+ 17 26588
+ 26564 25
= 27095 27096
spec 26163 26539 26164
spec 27097 27051 27098
subst 27066 27068 26964 27094 27099
refl 27062
law 27101
subst 27065 27061 26964 27100 27102
+ 17 26581
+ 26562 25
= 27104 27105
spec 26163 64 26164
spec 27106 27052 27107
subst 27060 27062 26965 27103 27108
+ 26540 27044
+ 5 27110
+ 26565 27047
+ 17 27112
= 27113 25
= 27112 1
+ 26540 27043
+ 64 27116
+ 26565 27046
+ 26562 27118
= 27119 26581
= 27118 1
+ 26540 26731
+ 26539 27122
+ 26565 26733
+ 26564 27124
= 27125 26588
= 27124 1
+ 26540 26544
+ 26541 27128
+ 26565 26569
+ 26566 27130
= 27131 26595
spec 26621 26544 26622
refl 27129
law 27134
subst 27132 27128 27050 27133 27135
+ 26565 26595
+ 26566 26619
= 27137 27138
+ 25774 8
+ 25774 1
+ 5 27141
= 27140 27142
all 27143
spec 34 26540 3570
spec 27144 26541 27145
spec 27139 26544 27146
subst 27127 27129 27051 27136 27147
refl 27123
law 27149
subst 27126 27122 27051 27148 27150
+ 26565 26588
+ 26564 26619
= 27152 27153
spec 27144 26539 27145
spec 27154 26731 27155
subst 27121 27123 27052 27151 27156
refl 27117
law 27158
subst 27120 27116 27052 27157 27159
+ 26565 26581
+ 26562 26619
= 27161 27162
spec 27144 64 27145
spec 27163 27043 27164
subst 27115 27117 27053 27160 27165
refl 27111
law 27167
subst 27114 27110 27053 27166 27168
+ 26967 1
+ 17 26619
= 27170 27171
spec 25851 26540 25852
spec 27172 27044 27173
subst 27049 27111 27054 27169 27174
subst 27049 27054 26965 27109 27175
* 51 26605
* 27035 26605
+ 27177 27178
* 51 26967
* 27039 26967
+ 27180 27181
= 27182 1
+ 26605 27178
+ 26967 27181
= 27185 27170
= 27181 1
+ 26539 26544
+ 26918 27188
+ 26564 26569
+ 26920 27190
= 27191 1
+ 26541 27188
+ 64 27193
+ 26566 27190
+ 26562 27195
= 27196 26581
+ 26566 26588
+ 26564 26595
= 27198 27199
+ 26662 1
+ 5 27201
= 26665 27202
all 27203
spec 34 26541 3570
spec 27204 26539 27205
spec 27200 26544 27206
refl 27194
law 27208
subst 27197 27193 27043 27207 27209
spec 26923 27188 26924
subst 27192 27194 27044 27210 27211
* 27034 26605
+ 26928 27213
* 5 26967
* 27038 26967
+ 27215 27216
= 27217 1
+ 26918 27213
+ 26920 27216
= 27220 26921
= 27216 1
* 27034 5
* 27034 26540
+ 27223 27224
* 27038 17
* 27038 26565
+ 27226 27227
= 27228 1
+ 26539 27224
+ 26564 27227
= 27231 26588
= 27227 1
* 112 26540
* 1 27234
* 127 26565
* 5 27236
= 27237 59
= 27236 1
* 348 112
* 26533 127
= 27241 19362
refl 27240
law 27243
subst 27242 348 26540 26939 27244
= 1 27241
* 26533 1
* 127 292
= 27247 27248
all 26423
spec 86 112 3570
spec 27250 17 27251
spec 27249 112 27252
subst 27246 27240 27234 27253 27244
subst 27239 27240 26787 27245 27254
subst 27239 26787 26543 26801 27255
refl 27235
law 27257
subst 27238 27234 26543 27256 27258
* 27038 1
* 5 26409
= 27260 27261
spec 85 112 26406
spec 27262 26540 27263
subst 27233 27235 26544 27259 27264
refl 27230
law 27266
subst 27232 27224 26544 27265 27267
+ 1 27227
= 27228 27269
= 27226 1
* 1 148
* 5 146
= 27273 59
spec 26937 5 26938
refl 27272
law 27276
subst 27274 148 26538 27275 27277
spec 27262 5 27263
subst 27271 27272 26539 27278 27279
refl 27225
law 27281
subst 27270 27223 26539 27280 27282
subst 27229 27230 27188 27268 27283
* 27038 25
+ 27226 27260
= 27285 27286
* 17 364
* 27288 8
* 27288 5
* 27288 1
+ 27290 27291
= 27289 27292
all 27293
spec 74 27034 3570
spec 27294 5 27295
spec 27287 26540 27296
subst 27222 27225 27188 27284 27297
refl 27219
law 27299
subst 27221 27213 27188 27298 27300
+ 1 27216
= 27217 27302
refl 27214
law 27304
subst 27303 26928 26918 26933 27305
subst 27218 27219 27189 27301 27306
* 27039 1
+ 59 27260
= 27308 27309
spec 79 27034 26025
spec 27310 26605 27311
subst 27187 27214 27189 27307 27312
subst 27187 27189 27044 27212 27313
refl 27184
law 27315
subst 27186 27178 27044 27314 27316
+ 1 27181
= 27182 27318
= 27180 1
* 51 26540
+ 17379 27321
* 51 26565
+ 25482 27323
= 27324 1
+ 5 27321
+ 17 27323
= 27327 25
spec 56 26540 3570
refl 27326
law 27330
subst 27328 27321 26540 27329 27331
+ 1 27323
= 27324 27333
spec 56 5 3570
refl 27322
law 27336
subst 27334 17379 5 27335 27337
subst 27325 27326 26605 27332 27338
* 51 25
+ 25482 55
= 27340 27341
spec 17382 5 17383
spec 27342 26540 27343
subst 27320 27322 26605 27339 27344
refl 27179
law 27346
subst 27319 27177 26605 27345 27347
subst 27183 27184 27045 27317 27348
* 27040 1
+ 55 27308
= 27350 27351
spec 17403 27035 17404
spec 27352 26605 27353
subst 27042 27179 27045 27349 27354
subst 27042 27045 26965 27176 27355
* 27036 445
* 27040 26534
= 27358 27350
refl 27357
law 27360
subst 27359 445 26605 26943 27361
* 1 26534
= 26535 27363
= 666 1
+ 27035 51
+ 27039 51
= 27367 1
+ 51 27034
+ 1 27369
+ 5 216
= 27371 17439
spec 34 1 3570
spec 33 51 27373
spec 27372 27034 27374
+ 27034 51
+ 1 27376
+ 27038 51
+ 5 27378
= 27379 8
+ 27038 1
+ 1 27038
= 27381 27382
spec 15 27034 3570
spec 27383 51 27384
refl 27377
law 27386
subst 27380 27376 27369 27385 27387
+ 27039 1
+ 5 27381
= 27389 27390
spec 22 27034 25894
spec 27391 51 27392
subst 27368 27377 27370 27388 27393
subst 27368 27370 27036 27375 27394
s 27035
= 1 27367
+ 27035 0
s 27398
+ 27039 0
s 27400
= 27401 193
add0 27035
law 27403
refl 27399
law 27405
subst 27402 27398 27035 27404 27406
addS 27035 0
law 27408
subst 27368 27399 27396 27407 27409
refl 27366
law 27411
subst 27397 27366 27396 27410 27412
= 666 193
= 568 1
* 19477 1
* 17771 5
= 27417 1
+ 55 292
+ 17379 26762
= 27420 1
+ 1 292
+ 5 26762
= 27423 8
spec 26937 1 26938
refl 27422
law 27426
subst 27424 292 27034 27425 27427
+ 1 26762
= 27420 27429
refl 27419
law 27431
subst 27430 55 1 26468 27432
subst 27421 27422 27035 27428 27433
* 17771 1
+ 55 26409
= 27435 27436
spec 17403 112 17404
spec 27437 1 27438
subst 27418 27419 27035 27434 27439
= 568 64
refl 227
law 27442
subst 27441 222 19477 19598 27443
subst 27415 27416 27035 27440 27444
refl 444
law 27446
subst 27414 227 27035 27445 27447
subst 27365 27396 27366 27413 27448
subst 27365 27366 27036 27395 27449
refl 446
law 27451
subst 27364 444 27036 27450 27452
subst 27033 27357 27037 27362 27453
subst 27033 27037 26965 27356 27454
refl 447
law 27456
subst 27032 446 26965 27455 27457
subst 26537 26966 26550 27031 27458
subst 26537 26550 451 26961 27459
gen 27460
gen 27461
gen 27462
gen 27463
mp 456 26532 27464
intro 27465
imp 423 25312
all 27467
imp 27468 89
all 27469
imp 27470 89
imp 204 27471
all 27472
spec 27472 1 3570
spec 92 1 3570
mp 92 27474 27475
intro 27476
imp 226 25312
all 27478
imp 27479 89
all 27480
imp 27481 89
imp 379 27482
imp 27472 27483
all 27484
= 7 0
imp 27486 89
all 27487
imp 27488 89
imp 27489 434
all 27490
imp 27491 89
all 27492
imp 27493 89
imp 97 27494
ind 27472
* 6 112
s 27497
* 27498 1
* 242 0
s 27500
= 27499 27501
imp 27502 89
all 27503
imp 27504 89
imp 27489 27505
all 27506
spec 27492 0 3570
spec 181 1 3570
imp 97 186
imp 21994 27510
spec 5278 0 5279
spec 27511 1 27512
mp 27489 27513 3570
spec 97 1 3570
mp 97 27514 27515
mp 180 27509 27516
intro 27517
dne 27518
intro 27519
gen 27520
mp 27507 27508 27521
intro 27522
intro 27523
mp 27495 27496 27524
spec 9082 5 9084
mp 102 27526 9086
mp 379 27527 3570
mp 204 3570 27528
= 7 561
imp 27530 89
all 27531
imp 27532 89
* 24030 17
s 27534
= 25322 27535
imp 27536 89
all 27537
imp 27538 89
imp 27533 27539
all 27540
imp 27541 89
all 27542
imp 27543 89
* 384 5
= 27545 25525
imp 27546 89
all 27547
imp 27548 89
imp 27549 89
all 27550
= 113 112
imp 27552 89
all 27553
imp 27554 89
* 514 5
= 27556 25536
imp 27557 89
all 27558
imp 27559 89
imp 27560 89
all 27561
imp 27562 89
imp 3832 27563
imp 25463 27564
imp 24028 27565
imp 24021 27566
imp 7195 24078
imp 283 27568
all 27569
* 685 5
s 25561
= 27571 27572
imp 27573 89
all 27574
imp 27575 89
imp 27576 89
all 27577
imp 27578 89
imp 379 27579
imp 24155 27580
imp 27570 27581
imp 24074 27582
all 27583
= 216 519
imp 27585 89
all 27586
imp 27587 89
= 59 690
imp 27589 89
all 27590
imp 27591 89
imp 363 27592
imp 283 27593
all 27594
* 734 5
* 21044 1
s 27597
= 27596 27598
imp 27599 89
all 27600
imp 27601 89
imp 27602 89
all 27603
imp 27604 89
imp 379 27605
imp 375 27606
imp 27595 27607
imp 27588 27608
all 27609
all 27610
spec 400 112 3570
spec 27611 17 27612
spec 27584 17 27613
spec 27567 5 27614
mp 359 27615 3570
mp 371 27616 3570
spec 92 17 3570
mp 27555 27617 27618
mp 756 27619 3570
= 7 563
imp 27621 89
all 27622
imp 27623 89
* 25662 17
s 27625
= 25690 27626
imp 27627 89
all 27628
imp 27629 89
imp 27624 27630
all 27631
imp 27632 89
all 27633
imp 27634 89
= 7 1264
imp 27636 89
all 27637
imp 27638 89
* 19103 1
* 24315 17
s 27641
= 27640 27642
imp 27643 89
all 27644
imp 27645 89
imp 27639 27646
all 27647
imp 27648 89
all 27649
imp 27650 89
* 127 27626
+ 27652 17
* 25662 27653
s 27654
= 25690 27655
imp 27656 89
all 27657
imp 27658 89
imp 27624 27659
all 27660
* 17 25525
+ 27662 1
spec 27649 27663 3570
* 734 1
= 27665 5
imp 27666 89
all 27667
imp 27668 89
s 25766
* 25371 27670
* 112 27670
+ 27672 5
* 24030 27673
s 27674
= 1 27655
* 25662 1
s 27677
* 127 27678
+ 27679 1
* 25662 27680
s 27681
* 25664 27678
= 27682 27683
* 24315 1
s 27685
* 5 27686
+ 27687 1
* 24315 27688
s 27689
* 24315 5
s 27691
* 27692 27686
= 27690 27693
all 27694
spec 411 24030 3570
spec 27695 112 27696
spec 27684 5 27697
refl 27675
law 27699
subst 27676 27675 27671 27698 27700
* 25664 27626
= 25690 27702
imp 27703 89
all 27704
imp 27705 89
* 24315 364
s 27707
= 27665 27708
imp 27709 89
all 27710
imp 27711 89
* 27708 5
= 27665 27713
imp 27714 89
all 27715
imp 27716 89
imp 27712 27717
= 25616 17
imp 27719 89
all 27720
imp 27721 89
= 25616 69
imp 27723 89
all 27724
imp 27725 89
imp 27722 27726
all 27727
* 193 512
s 27729
spec 303 27730 3570
spec 27728 25371 27731
spec 27718 27670 27732
= 27640 27708
imp 27734 89
all 27735
imp 27736 89
imp 1667 27737
spec 27738 1 3570
spec 209 127 25259
spec 305 127 16846
mp 27624 27741 3570
mp 6927 27740 27742
mp 11881 27743 3570
mp 1395 27739 27744
mp 25694 27733 27745
mp 27706 3570 27746
intro 27747
* 24315 112
s 27749
* 27708 27750
= 27640 27751
imp 27752 89
all 27753
imp 27754 89
* 1264 690
s 27756
* 27757 1
= 27758 5
imp 27759 89
all 27760
imp 27761 89
* 27670 25371
= 1 27702
* 25664 1
* 1 25664
= 27765 27766
spec 66 25371 3570
spec 27767 27670 27768
refl 27671
law 27770
subst 27764 27671 27763 27769 27771
* 23204 1
= 27773 27626
imp 27774 89
all 27775
imp 27776 89
= 27758 27750
imp 27778 89
all 27779
imp 27780 89
* 27750 5
= 27758 27782
imp 27783 89
all 27784
imp 27785 89
imp 27781 27786
* 1725 739
s 27788
* 27789 1
= 27790 17
imp 27791 89
all 27792
imp 27793 89
= 27790 69
imp 27795 89
all 27796
imp 27797 89
imp 27794 27798
all 27799
spec 303 22206 3570
spec 27800 27670 27801
spec 27787 25371 27802
* 22206 17
= 27804 27670
spec 27775 17 3570
mp 27805 27806 3570
intro 27807
mp 27777 27803 27808
subst 27762 27763 27671 27772 27809
subst 27755 127 1 11890 27810
mp 27706 3570 27811
intro 27812
mp 11881 27748 27813
intro 27814
dne 27815
subst 27669 27671 27675 27701 27816
intro 27817
gen 27818
mp 27661 27664 27819
intro 27820
mp 27651 3570 27821
intro 27822
gen 27823
mp 27548 3570 27824
intro 27825
dne 27826
mp 27635 3570 27827
intro 27828
gen 27829
mp 27551 27620 27830
intro 27831
dne 27832
mp 27544 3570 27833
intro 27834
gen 27835
mp 27470 27529 27836
intro 27837
dne 27838
intro 27839
intro 27840
gen 27841
mp 27485 27525 27842
mp 27473 27477 27843
intro 27844
intro 27845
gen 27846
gen 27847
mp 443 27466 27848
intro 27849
s 148
* 17 27851
+ 27852 5
* 112 27853
s 27854
= 27855 1
* 17 17
* 5 27857
* 1 27858
* 1 17
+ 27860 26562
+ 27859 27861
+ 51 27862
s 348
* 27864 27851
= 1 27865
= 27865 1
+ 51 26562
+ 51 27860
* 27868 27869
+ 51 26540
+ 51 26538
* 27871 27872
= 27873 1
+ 27859 26562
+ 27869 27875
* 5 26543
+ 27877 26540
+ 27872 27878
= 27879 1
+ 27860 27875
+ 51 27881
+ 26538 27878
+ 51 27883
= 27884 216
+ 27877 1
+ 26538 27886
+ 26538 1
+ 27877 27888
= 27887 27889
+ 26563 8
+ 26563 1
+ 5 27892
= 27891 27893
all 27894
spec 34 27860 3570
spec 27895 27859 27896
spec 27890 26562 27897
refl 27882
law 27899
subst 27885 27881 27862 27898 27900
+ 27872 1
+ 51 27888
= 27902 27903
spec 17441 27860 17442
spec 27904 27875 27905
subst 27880 27882 27863 27901 27906
* 51 27869
* 26562 27869
+ 27908 27909
* 51 27872
* 26540 27872
+ 27911 27912
= 27913 1
+ 27869 27909
+ 27872 27912
= 27916 27902
= 27912 1
+ 26562 27859
+ 26540 1
+ 1 26540
= 27920 27921
spec 15 26562 3570
spec 27922 27859 27923
* 26562 27860
+ 26859 27925
* 26540 51
* 26540 26538
+ 27927 27928
= 27929 1
+ 26562 27925
+ 26540 27928
= 27932 27920
= 27928 1
* 1 27857
* 5 27935
* 5 26542
* 17 27937
= 27938 1
* 64 27857
spec 26868 27857 26869
* 59 27857
* 69 26542
* 1 26542
= 27943 27944
= 70 27860
spec 66 5 3570
spec 27946 1 27947
refl 27942
law 27949
subst 27945 59 64 27948 27950
= 1 27943
* 148 1
* 112 59
= 27953 27954
all 27955
spec 86 5 3570
spec 27956 1 27957
spec 84 27857 27958
subst 27952 27942 27936 27959 27950
subst 27939 27942 27940 27951 27960
subst 27939 27940 27859 27941 27961
* 17 27860
* 5 27963
* 112 26538
* 17 27965
= 27966 70
= 27965 1
* 27860 17
* 26538 1
* 5 292
= 27970 27971
spec 85 17 26406
spec 27972 17 27973
* 70 17
* 148 112
= 27976 27034
= 292 27034
spec 66 17 3570
spec 27978 1 27979
refl 27975
law 27981
subst 27977 70 27860 27980 27982
= 1 27976
spec 26798 1 26799
spec 27955 17 27985
subst 27984 27975 27963 27986 27982
subst 27968 27975 27969 27983 27987
subst 27968 27969 27935 27974 27988
refl 27964
law 27990
subst 27967 27963 27935 27989 27991
* 17 292
= 26886 27993
spec 27956 17 27957
spec 27994 27860 27995
subst 27934 27964 27936 27992 27996
subst 27934 27936 27859 27962 27997
refl 27931
law 27999
subst 27933 27925 27859 27998 28000
+ 1 27928
= 27929 28002
spec 53 26562 3570
refl 27926
law 28005
subst 28003 26859 26562 28004 28006
subst 27930 27931 27919 28001 28007
* 26540 216
+ 27927 26886
= 28009 28010
* 26565 8
* 26565 5
+ 28013 26792
= 28012 28014
all 28015
spec 74 26562 3570
spec 28016 51 28017
spec 28011 27860 28018
subst 27918 27926 27919 28008 28019
subst 27918 27919 27875 27924 28020
refl 27915
law 28022
subst 27917 27909 27875 28021 28023
+ 1 27912
= 27913 28025
= 27911 1
* 51 27860
+ 17848 28028
* 51 26538
+ 17848 28030
= 28031 1
+ 51 28028
+ 51 28030
= 28034 216
spec 56 27860 3570
refl 28033
law 28037
subst 28035 28028 27860 28036 28038
+ 1 28030
= 28031 28040
refl 28029
law 28042
subst 28041 17848 51 17859 28043
subst 28032 28033 27869 28039 28044
spec 17866 27860 17867
subst 28027 28029 27869 28045 28046
refl 27910
law 28048
subst 28026 27908 27869 28047 28049
subst 27914 27915 27876 28024 28050
* 27871 1
+ 55 26886
= 28052 28053
spec 17403 26562 17404
spec 28054 27869 28055
subst 27874 27910 27876 28051 28056
subst 27874 27876 27863 27907 28057
* 27868 402
* 27871 27851
= 28060 28052
= 27851 1
+ 27860 51
+ 1 26538
= 27888 28064
spec 15 27860 3570
spec 28065 51 28066
s 27860
+ 26538 51
= 1 28069
= 28069 1
+ 27860 0
s 28072
+ 26538 0
s 28074
= 28075 193
add0 27860
law 28077
refl 28073
law 28079
subst 28076 28072 27860 28078 28080
addS 27860 0
law 28082
subst 28071 28073 28068 28081 28083
refl 28063
law 28085
subst 28070 28063 28068 28084 28086
= 27851 193
refl 402
law 28089
subst 28088 70 27860 27980 28090
subst 28062 28068 28063 28087 28091
subst 28062 28063 27869 28067 28092
refl 28059
law 28094
subst 28061 402 27869 28093 28095
* 1 27851
= 27865 28097
= 27864 1
+ 26562 51
spec 27922 51 27923
s 26562
+ 26540 51
= 1 28103
= 28103 1
+ 26562 0
s 28106
+ 26540 0
s 28108
= 28109 193
add0 26562
law 28111
refl 28107
law 28113
subst 28110 28106 26562 28112 28114
addS 26562 0
law 28116
subst 28105 28107 28102 28115 28117
refl 28100
law 28119
subst 28104 28100 28102 28118 28120
= 27864 193
spec 27978 5 27979
refl 407
law 28124
subst 28122 69 26562 28123 28125
subst 28099 28102 28100 28121 28126
subst 28099 28100 27868 28101 28127
refl 408
law 28129
subst 28098 407 27868 28128 28130
subst 27867 28059 27870 28096 28131
subst 27867 27870 27863 28058 28132
subst 27866 408 27863 28133 28130
+ 27862 51
+ 26538 26540
+ 27877 28136
+ 28137 51
= 28138 1
+ 51 27861
+ 27859 28140
+ 27877 216
+ 51 27886
= 28142 28143
* 17 26568
+ 28145 8
+ 28145 1
+ 5 28147
= 28146 28148
all 28149
spec 34 27859 3570
spec 28150 51 28151
spec 28144 27861 28152
+ 27861 51
+ 27859 28154
+ 28136 51
+ 27877 28156
= 28157 27886
= 28156 1
+ 27860 27868
+ 26538 216
= 28161 27903
spec 27895 51 27896
spec 28162 26562 28163
+ 27860 28100
+ 26538 28103
= 28166 27888
refl 28165
law 28168
subst 28167 28100 27868 28101 28169
+ 28136 1
+ 26538 27920
= 28171 28172
+ 26563 5
+ 28174 1
= 28175 27891
all 28176
spec 23 27860 3570
spec 28177 26562 28178
spec 28173 51 28179
subst 28159 28165 28160 28170 28180
subst 28159 28160 28140 28164 28181
refl 28155
law 28183
subst 28158 28154 28140 28182 28184
+ 28137 1
+ 27877 28171
= 28186 28187
+ 28145 5
+ 28189 1
= 28190 28146
all 28191
spec 23 27859 3570
spec 28192 27861 28193
spec 28188 51 28194
subst 28139 28155 28141 28185 28195
subst 28139 28141 27863 28153 28196
s 27862
= 1 28138
+ 27862 0
s 28200
+ 28137 0
s 28202
= 28203 193
add0 27862
law 28205
refl 28201
law 28207
subst 28204 28200 27862 28206 28208
addS 27862 0
law 28210
subst 28139 28201 28198 28209 28211
refl 28135
law 28213
subst 28199 28135 28198 28212 28214
= 27855 193
= 27854 1
* 1 26562
+ 28218 5
+ 1 28219
* 17 28220
* 5 26540
+ 28222 17
+ 5 28223
* 112 28224
= 28225 1
* 17 28219
+ 70 28227
* 112 28223
+ 148 28229
= 28230 1
+ 27860 28227
+ 26538 28229
= 28233 27888
= 28229 1
* 17 28218
+ 28236 69
* 112 28222
+ 28238 348
= 28239 1
+ 27859 69
+ 27877 348
= 28242 27886
refl 28241
law 28244
subst 28243 69 26562 28123 28245
+ 1 348
= 28239 28247
= 28238 1
* 17 26562
* 1 28250
* 5 27234
= 28252 59
= 27234 1
* 26562 17
spec 27994 17 27995
* 69 17
= 27240 27034
refl 28257
law 28259
subst 28258 69 26562 28123 28260
= 1 27240
* 348 1
* 112 70
= 28263 28264
spec 26798 5 26799
spec 28265 17 28266
subst 28262 28257 28250 28267 28260
subst 28254 28257 28255 28261 28268
subst 28254 28255 27858 28256 28269
refl 28251
law 28271
subst 28253 28250 27858 28270 28272
* 27860 26562
spec 27972 26562 27973
* 70 26562
* 148 26540
= 28277 26541
refl 28276
law 28279
subst 28278 70 27860 27980 28280
= 1 28277
spec 27955 26562 27985
subst 28282 28276 28236 28283 28280
subst 28249 28276 28274 28281 28284
subst 28249 28274 28251 28275 28285
subst 28249 28251 27859 28273 28286
refl 28237
law 28288
subst 28248 28236 27859 28287 28289
subst 28240 28241 27875 28246 28290
+ 28222 1
* 112 28292
+ 28238 292
= 28293 28294
spec 26765 28218 26766
spec 28295 5 28296
subst 28235 28237 27875 28291 28297
refl 28232
law 28299
subst 28234 28227 27875 28298 28300
+ 1 28229
= 28230 28302
refl 28228
law 28304
subst 28303 70 27860 27980 28305
subst 28231 28232 27881 28301 28306
spec 26765 1 26766
spec 25961 28219 28308
subst 28226 28228 27881 28307 28309
subst 28226 27881 27862 27898 28310
= 27854 292
= 27853 1
+ 28219 1
+ 28223 5
= 28315 1
+ 28218 13
+ 28222 8
+ 5 28292
= 28318 28319
* 17 26565
+ 28321 8
+ 28321 1
+ 5 28323
= 28322 28324
all 28325
spec 34 28218 3570
spec 28326 1 28327
spec 28320 5 28328
+ 28218 8
+ 28222 18
= 28331 28292
refl 28330
law 28333
subst 28332 8 13 26121 28334
+ 28223 1
+ 28222 25
= 28336 28337
+ 28321 5
+ 28339 1
= 28340 28322
all 28341
spec 23 28218 3570
spec 28342 5 28343
spec 28338 1 28344
subst 28316 28330 28317 28335 28345
subst 28316 28317 28220 28329 28346
= 27853 13
= 27852 1
* 5 27869
* 17 27872
= 28351 1
+ 5 28218
spec 25285 28218 25286
* 5 27860
+ 25945 28355
* 17 26538
+ 25948 28357
= 28358 1
+ 5 28355
+ 17 28357
= 28361 25
= 28357 1
* 64 17
spec 26868 17 26869
* 59 17
* 69 112
= 28367 27034
refl 28366
law 28369
subst 28368 59 64 27948 28370
= 1 28367
spec 84 17 27958
subst 28372 28366 28355 28373 28370
subst 28363 28366 28364 28371 28374
subst 28363 28364 28218 28365 28375
refl 28360
law 28377
subst 28362 28355 28218 28376 28378
+ 1 28357
= 28358 28380
refl 28356
law 28382
subst 28381 25945 5 25971 28383
subst 28359 28360 28353 28379 28384
spec 25978 27860 25979
subst 28352 28356 28353 28385 28386
subst 28352 28353 28219 28354 28387
= 27852 70
refl 403
law 28390
subst 28389 402 27869 28093 28391
subst 28349 28350 28219 28388 28392
refl 404
law 28394
subst 28348 403 28219 28393 28395
subst 28313 28314 28220 28347 28396
refl 405
law 28398
subst 28312 404 28220 28397 28399
subst 28217 28221 27862 28311 28400
refl 406
law 28402
subst 28216 405 27862 28401 28403
subst 27856 28198 28135 28215 28404
subst 27856 28135 27863 28197 28405
subst 27856 27863 408 28134 28406
gen 28407
gen 28408
gen 28409
mp 412 27850 28410
intro 28411
* 20971 5
* 22206 1
s 28414
= 28413 28415
imp 28416 89
all 28417
imp 28418 89
imp 28419 89
all 28420
imp 28421 89
= 58 364
imp 28423 89
all 28424
spec 24027 193 3570
spec 220 1 3570
mp 220 28426 28427
= 113 127
imp 28429 89
all 28430
imp 28431 89
spec 6667 112 6668
+ 193 5
= 28434 17
spec 421 5 3570
+ 6 17
= 28437 1
+ 51 13
+ 168 5
= 1 28440
= 28440 1
+ 51 17
+ 28443 5
= 28444 1
+ 51 18
= 28446 216
refl 17439
law 28448
subst 28447 8 13 26121 28449
+ 28443 1
+ 51 25
= 28451 28452
spec 17441 5 17442
spec 28453 1 28454
subst 28445 17439 28439 28450 28455
= 28440 13
+ 5 51
spec 25285 51 25286
+ 17 51
= 1 28460
= 28460 1
+ 5 0
s 28463
+ 17 0
s 28465
= 28466 193
add0 5
law 28468
refl 28464
law 28470
subst 28467 28463 5 28469 28471
addS 5 0
law 28473
subst 28462 28464 6 28472 28474
refl 28458
law 28476
subst 28461 28458 6 28475 28477
subst 16839 28458 17399 28459 28478
refl 7
law 28480
subst 28457 6 17399 28479 28481
subst 28442 17438 28439 28456 28482
subst 28441 7 28439 28483 28481
+ 216 5
spec 17441 1 17442
spec 17440 5 28486
= 28437 42
spec 15 1 3570
spec 14 51 28489
= 1 28458
= 28458 1
s 19001
= 28464 193
add0 1
law 28495
refl 28493
law 28497
subst 28494 19001 1 28496 28498
addS 1 0
law 28500
subst 28492 28493 193 28499 28501
refl 18343
law 28503
subst 28491 18343 193 28502 28504
subst 16849 18343 216 28490 28505
refl 28434
law 28507
subst 28488 193 216 28506 28508
subst 28438 28485 28439 28487 28509
subst 28438 28439 7 28484 28510
subst 28438 7 17 3570 28511
mp 28435 28436 28512
intro 28513
mp 423 28433 28514
mp 28432 28515 3570
mp 3832 28428 28516
* 24176 5
s 27773
= 28518 28519
imp 28520 89
all 28521
imp 28522 89
imp 28523 89
all 28524
imp 28525 89
* 20971 1
* 20970 20970
* 20970 28528
s 28529
= 28527 28530
imp 28531 89
all 28532
= 216 20970
imp 28534 89
all 28535
imp 28536 89
spec 346 380 3570
= 216 568
imp 28539 89
all 28540
imp 28541 89
imp 283 28542
imp 25471 28543
spec 290 168 3570
spec 28544 364 28545
mp 25467 28546 25503
mp 24074 28547 3570
mp 28537 28538 28548
* 563 690
s 28550
* 28551 5
s 27758
= 28552 28553
imp 28554 89
all 28555
imp 28556 89
imp 28557 89
all 28558
imp 28559 89
* 561 17
* 561 24175
* 28561 28562
+ 28563 5
* 24176 28564
= 28565 28519
imp 28566 89
all 28567
imp 28568 89
* 222 5
* 222 20970
* 28570 28571
+ 28572 1
spec 28558 28573 3570
* 20971 28573
* 22206 28572
s 28576
= 28575 28577
spec 28567 28572 3570
= 28565 1
* 20971 28572
+ 28581 28527
* 24176 28563
+ 28583 28518
= 28584 1
+ 28581 28530
* 24175 24175
* 24175 28587
s 28588
+ 28583 28589
= 28590 1
* 513 28572
s 28592
+ 28581 28593
* 22495 28563
s 28595
+ 28583 28596
= 28597 1
+ 20971 513
* 28599 28572
s 28600
+ 24176 22495
* 28602 28563
s 28603
* 1 28563
s 28605
= 28604 28606
= 1 23204
= 23204 1
+ 222 168
* 28610 512
s 28611
+ 561 222
* 28613 519
s 28614
= 28615 1
+ 20970 513
s 28617
= 1 28602
+ 24176 1
+ 24175 1
s 28621
= 28620 28622
spec 11 20970 3570
spec 28623 513 28624
refl 28599
law 28626
subst 28619 28599 28618 28625 28627
= 28615 193
* 28613 1
+ 571 227
= 28630 28631
* 23035 1
+ 24747 59
= 28633 28634
all 28635
spec 80 222 3570
spec 28636 168 28637
spec 28632 512 28638
refl 28612
law 28640
subst 28629 28611 28617 28639 28641
subst 28616 28618 28599 28628 28642
s 17676
= 23204 28644
+ 222 17
s 28646
= 1 28613
addS 222 17
law 28649
refl 28610
law 28651
subst 28648 28610 28647 28650 28652
+ 561 112
= 1 28654
refl 28646
law 28656
subst 28655 28646 127 3570 28657
subst 4369 127 28646 28658 4571
subst 17897 28647 28610 28653 28659
refl 22206
law 28661
subst 28645 561 28610 28660 28662
subst 28609 28612 28599 28643 28663
subst 28608 22206 28599 28664 28662
refl 28601
law 28666
subst 28607 28599 22206 28665 28667
+ 28581 28592
s 28669
+ 28583 28595
s 28671
= 28672 193
= 1 28603
* 28602 1
* 24176 1
* 22495 1
+ 28676 28677
= 28675 28678
+ 28551 5
* 28680 1
* 28551 1
+ 28682 59
= 28681 28683
all 28684
spec 80 20971 3570
spec 28685 513 28686
spec 28679 28572 28687
refl 28600
law 28689
subst 28674 28600 28669 28688 28690
refl 28670
law 28692
subst 28673 28669 28600 28691 28693
addS 28581 28592
law 28695
subst 28598 28670 28601 28694 28696
subst 28598 28601 28577 28668 28697
+ 28583 193
= 28590 28699
= 1 28595
= 28595 1
* 168 28570
* 512 28571
* 28703 28704
* 519 28562
* 1 28706
= 28707 28588
* 222 28561
= 1 28709
= 28709 1
* 168 5
* 222 28712
* 222 17
* 561 28714
= 28715 571
refl 28713
law 28717
subst 28716 28712 512 3570 28718
+ 28222 26538
+ 26562 28720
+ 5 28721
= 1 28715
= 28715 1
+ 5 26562
* 19477 28725
* 17771 26545
= 28727 1
+ 28725 28720
+ 26545 1
+ 17 27920
= 28730 28731
spec 25851 26562 25852
spec 28732 28720 28733
* 51 28725
* 112 28725
+ 28735 28736
* 51 26545
* 127 26545
+ 28738 28739
= 28740 1
+ 28725 28736
+ 26545 28739
= 28743 28730
= 28739 1
+ 26538 28222
+ 1 26563
= 27892 28747
spec 15 26538 3570
spec 28748 28222 28749
* 112 26562
+ 148 28751
* 127 26540
+ 146 28753
= 28754 1
+ 26538 28751
+ 26563 28753
= 28757 27892
= 28753 1
* 5 348
* 17 26533
= 28761 70
refl 28760
law 28763
subst 28762 348 26540 26939 28764
* 26538 17
* 26563 1
* 17 26409
= 28767 28768
spec 27956 112 27957
spec 28769 17 28770
* 148 17
* 146 112
= 28773 27034
refl 28772
law 28775
subst 28774 148 26538 27275 28776
= 1 28773
* 146 1
* 127 70
= 28779 28780
spec 27250 5 27251
spec 28781 17 28782
subst 28778 28772 28751 28783 28776
subst 28759 28772 28766 28777 28784
subst 28759 28766 28760 28771 28785
subst 28759 28760 28222 28765 28786
refl 28756
law 28788
subst 28758 28751 28222 28787 28789
+ 1 28753
= 28754 28791
refl 28752
law 28793
subst 28792 148 26538 27275 28794
subst 28755 28756 28746 28790 28795
* 127 25
+ 146 26409
= 28797 28798
* 364 8
+ 26411 26100
= 28800 28801
all 28802
spec 74 112 3570
spec 28803 5 28804
spec 28799 26562 28805
subst 28745 28752 28746 28796 28806
subst 28745 28746 28720 28750 28807
refl 28742
law 28809
subst 28744 28736 28720 28808 28810
+ 1 28739
= 28740 28812
= 28738 1
* 51 26562
+ 17379 28815
+ 25482 27321
= 28817 1
+ 5 28815
+ 17 27321
= 28820 25
spec 56 26562 3570
refl 28819
law 28823
subst 28821 28815 26562 28822 28824
+ 1 27321
= 28817 28826
refl 28816
law 28828
subst 28827 17379 5 27335 28829
subst 28818 28819 28725 28825 28830
spec 27342 26562 27343
subst 28814 28816 28725 28831 28832
refl 28737
law 28834
subst 28813 28735 28725 28833 28835
subst 28741 28742 28729 28811 28836
spec 27437 28725 27438
subst 28728 28737 28729 28837 28838
subst 28728 28729 28722 28734 28839
* 19477 28712
* 17771 28714
= 28842 27435
= 28714 1
* 28443 5
* 19477 17
= 28846 1
+ 17379 69
+ 25482 348
= 28849 1
+ 5 69
+ 17 348
= 28852 25
refl 28851
law 28854
subst 28853 69 26562 28123 28855
= 28849 28247
refl 28848
law 28858
subst 28857 17379 5 27335 28859
subst 28850 28851 28725 28856 28860
= 27416 27419
spec 17403 17 17404
spec 28862 5 28863
subst 28847 28848 28725 28861 28864
= 28714 27860
= 222 1
spec 23742 51 23743
= 1 19577
= 19577 1
= 19585 193
add0 17
law 28872
refl 28466
law 28874
subst 28871 28465 17 28873 28875
addS 17 0
law 28877
subst 28870 28466 168 28876 28878
refl 28460
law 28880
subst 28869 28460 168 28879 28881
subst 28867 28460 28443 28868 28882
refl 28712
law 28884
subst 28866 168 28443 28883 28885
subst 28844 28845 28725 28865 28886
refl 28841
law 28888
subst 28843 28712 28725 28887 28889
* 1 28714
= 28715 28891
subst 28892 222 19477 19598 28718
subst 28724 28841 28726 28890 28893
subst 28724 28726 28722 28840 28894
subst 28723 28713 28722 28895 28718
+ 5 26538
* 28443 28897
+ 17 26563
* 19477 28899
= 28900 1
+ 26562 28222
+ 28897 28902
+ 26540 28321
+ 28899 28904
= 28905 1
+ 26538 28902
+ 5 28907
+ 26563 28904
+ 17 28909
= 28910 25
= 28909 1
+ 26562 28746
+ 26563 28321
+ 26540 28914
= 28915 27920
refl 28913
law 28917
subst 28916 28746 28720 28750 28918
+ 26563 27920
+ 26540 27892
= 28920 28921
+ 26678 8
+ 26678 1
+ 5 28924
= 28923 28925
all 28926
spec 34 26538 3570
spec 28927 26562 28928
spec 28922 28222 28929
subst 28912 28913 28721 28919 28930
refl 28908
law 28932
subst 28911 28907 28721 28931 28933
+ 28899 1
+ 17 27892
= 28935 28936
spec 25851 26538 25852
spec 28937 28902 28938
subst 28906 28908 28722 28934 28939
* 51 28897
* 17 28897
+ 28941 28942
* 51 28899
* 112 28899
+ 28944 28945
= 28946 1
+ 28897 28942
+ 28899 28945
= 28949 28935
= 28945 1
+ 69 28357
* 112 26563
+ 348 28953
= 28954 1
+ 26562 28357
+ 26540 28953
= 28957 27920
= 28953 1
* 26562 112
spec 27994 112 27995
* 348 127
= 28962 19362
refl 28367
law 28964
subst 28963 69 26562 28123 28965
= 1 28962
spec 28265 112 28266
subst 28967 28367 28357 28968 28965
subst 28959 28367 28960 28966 28969
subst 28959 28960 28222 28961 28970
refl 28956
law 28972
subst 28958 28357 28222 28971 28973
+ 1 28953
= 28954 28975
refl 28952
law 28977
subst 28976 69 26562 28123 28978
subst 28955 28956 28902 28974 28979
* 112 25
+ 348 292
= 28981 28982
spec 26765 5 26766
spec 28983 26538 28984
subst 28951 28952 28902 28980 28985
refl 28948
law 28987
subst 28950 28942 28902 28986 28988
+ 1 28945
= 28946 28990
= 28944 1
+ 17379 28030
* 51 26563
+ 25482 28994
= 28995 1
+ 5 28030
+ 17 28994
= 28998 25
spec 56 26538 3570
refl 28997
law 29001
subst 28999 28030 26538 29000 29002
+ 1 28994
= 28995 29004
refl 28993
law 29006
subst 29005 17379 5 27335 29007
subst 28996 28997 28897 29003 29008
spec 27342 26538 27343
subst 28992 28993 28897 29009 29010
refl 28943
law 29012
subst 28991 28941 28897 29011 29013
subst 28947 28948 28903 28989 29014
spec 28862 28897 28863
subst 28901 28943 28903 29015 29016
subst 28901 28903 28722 28940 29017
* 28443 28570
* 19477 28561
= 29020 27416
= 28561 1
* 19477 5
* 17771 17
= 29024 1
+ 17379 148
+ 25482 146
= 29027 1
+ 5 148
+ 17 146
= 29030 25
refl 29029
law 29032
subst 29031 148 26538 27275 29033
+ 1 146
= 29027 29035
refl 29026
law 29037
subst 29036 17379 5 27335 29038
subst 29028 29029 28897 29034 29039
spec 27437 5 27438
subst 29025 29026 28897 29040 29041
= 28561 27860
refl 28570
law 29044
subst 29043 222 19477 19598 29045
subst 29022 29023 28897 29042 29046
refl 29019
law 29048
subst 29021 28570 28897 29047 29049
* 1 28561
= 28709 29051
refl 28703
law 29053
subst 29052 168 28443 28883 29054
subst 28711 29019 28898 29050 29055
subst 28711 28898 28722 29018 29056
subst 28711 28722 28713 28896 29057
subst 28711 28713 20970 28719 29058
subst 28710 28703 20970 29059 29054
* 24175 1
= 29061 28588
= 1 28706
= 28706 1
* 512 222
* 29065 20970
* 519 561
* 29067 24175
* 1 24175
= 29068 29069
* 519 1
= 29071 17676
spec 66 512 3570
spec 29072 222 29073
refl 29066
law 29075
subst 29070 29065 20970 29074 29076
= 1 29068
* 29067 1
* 519 571
= 29079 29080
* 690 5
* 29082 1
* 690 59
= 29083 29084
all 29085
spec 86 512 3570
spec 29086 222 29087
spec 29081 20970 29088
subst 29078 29066 28704 29089 29076
subst 29064 29066 28528 29077 29090
refl 28704
law 29092
subst 29063 28704 28528 29091 29093
refl 28529
law 29095
subst 29062 28528 28704 29094 29096
subst 28708 20970 28703 29060 29097
* 28561 1
* 22495 29099
* 28709 29071
= 29100 29101
* 23149 59
* 690 1
* 568 29104
= 29103 29105
all 29106
* 24744 59
* 23443 70
= 29108 29109
all 29110
all 29111
spec 354 168 3570
spec 29112 512 29113
spec 29107 28570 29114
spec 29102 28571 29115
subst 28702 28705 28529 29098 29116
refl 28592
law 29118
subst 28701 28592 28529 29117 29119
refl 28586
law 29121
subst 28700 28529 28592 29120 29122
subst 28591 28594 28577 28698 29123
+ 28583 1
= 28584 29125
refl 28582
law 29127
subst 29126 28527 28530 3570 29128
subst 28585 28586 28577 29124 29129
+ 28563 1
* 24176 29131
+ 28583 28676
= 29132 29133
* 28551 8
+ 28552 28682
= 29135 29136
all 29137
spec 74 20971 3570
spec 29138 28572 29139
spec 29134 1 29140
subst 28580 28582 28577 29130 29141
mp 28578 28579 29142
intro 29143
mp 28569 28574 29144
intro 29145
mp 28560 3570 29146
intro 29147
gen 29148
mp 28533 28549 29149
intro 29150
dne 29151
mp 28526 3570 29152
intro 29153
gen 29154
mp 28425 28517 29155
intro 29156
dne 29157
mp 28422 3570 29158
intro 29159
gen 29160
mp 378 3570 29161
intro 29162
dne 29163
intro 29164
intro 29165
intro 29166
intro 29167
gen 29168
gen 29169
gen 29170
gen 29171
mp 401 28412 29172
intro 29173
* 26533 69
= 29175 1
* 112 83
* 112 69
* 127 29178
= 29179 1
* 112 26867
* 146 148
= 1 29182
spec 28781 70 28782
refl 350
law 29185
subst 29183 350 29181 29184 29186
= 29179 26409
= 29178 1
* 17 148
= 1 29190
= 29190 1
= 29190 70
refl 26867
law 29194
subst 29193 70 27860 27980 29195
subst 29192 28355 28218 28376 29196
subst 29191 26867 28218 29197 29195
* 17 64
= 28751 1
* 1 69
= 28760 59
refl 29201
law 29203
subst 29202 69 26562 28123 29204
* 27860 5
spec 27972 5 27973
* 70 5
= 28772 27860
refl 29208
law 29210
subst 29209 70 27860 27980 29211
= 1 28772
spec 27955 5 27985
subst 29213 29208 29199 29214 29211
subst 29200 29208 29206 29212 29215
subst 29200 29206 29201 29207 29216
subst 29200 29201 28218 29205 29217
= 29178 292
refl 83
law 29220
subst 29219 59 64 27948 29221
subst 29189 29199 28218 29218 29222
subst 29189 28218 26867 29198 29223
refl 29177
law 29225
subst 29188 83 26867 29224 29226
subst 29180 29181 350 29187 29227
spec 27249 59 27252
subst 29176 29177 350 29228 29229
gen 29230
gen 29231
gen 29232
gen 29233
mp 355 29174 29234
intro 29235
spec 337 1 3570
mp 283 29237 3570
* 168 1
* 17 27857
s 29240
= 29239 29241
imp 29242 89
all 29243
imp 29244 89
s 59
* 6 29246
= 29247 341
spec 29243 29246 3570
s 64
* 193 29250
* 1 1
* 1 29252
s 29253
= 29251 29254
subst 11961 5 193 3570 11963
s 6
* 6 5
s 29258
* 29257 29259
= 29260 1
+ 29252 29253
+ 29252 29262
+ 29252 29263
+ 1 29264
+ 1 29265
+ 1 29266
+ 51 29267
+ 51 29268
* 193 193
* 193 29270
s 29271
* 6 6
* 6 29273
s 29274
= 1 29275
= 29275 1
+ 29268 51
+ 339 340
+ 339 29279
+ 339 29280
+ 5 29281
+ 5 29282
+ 5 29283
+ 51 29284
+ 29285 51
= 29286 1
+ 29267 51
+ 51 29288
+ 29284 51
+ 51 29290
= 29291 216
= 29290 1
+ 51 29266
+ 1 29294
spec 27372 29266 27374
+ 29266 51
+ 1 29297
+ 29283 51
+ 5 29299
= 29300 8
= 29299 1
+ 51 29265
+ 1 29303
spec 27372 29265 27374
+ 29265 51
+ 1 29306
+ 29282 51
+ 5 29308
= 29309 8
= 29308 1
+ 51 29264
+ 1 29312
spec 27372 29264 27374
+ 29264 51
+ 1 29315
+ 29281 51
+ 5 29317
= 29318 8
= 29317 1
+ 51 29263
+ 29252 29321
+ 339 216
+ 339 1
+ 51 29324
= 29323 29325
+ 27857 8
+ 27857 1
+ 5 29328
= 29327 29329
all 29330
spec 34 29252 3570
spec 29331 51 29332
spec 29326 29263 29333
+ 29263 51
+ 29252 29335
+ 29280 51
+ 339 29337
= 29338 29324
= 29337 1
+ 51 29262
+ 29252 29341
spec 29326 29262 29333
+ 29262 51
+ 29252 29344
+ 29279 51
+ 339 29346
= 29347 29324
= 29346 1
+ 51 29253
+ 29252 29350
spec 29326 29253 29333
+ 29253 51
+ 29252 29353
+ 340 51
+ 339 29355
= 29356 29324
+ 340 1
+ 1 340
= 29358 29359
spec 15 29253 3570
spec 29360 51 29361
refl 29354
law 29363
subst 29357 29353 29350 29362 29364
+ 29279 1
+ 339 29358
= 29366 29367
+ 27857 5
+ 29369 1
= 29370 29327
all 29371
spec 23 29252 3570
spec 29372 29253 29373
spec 29368 51 29374
subst 29349 29354 29351 29365 29375
subst 29349 29351 29341 29352 29376
refl 29345
law 29378
subst 29348 29344 29341 29377 29379
+ 29280 1
+ 339 29366
= 29381 29382
spec 29372 29262 29373
spec 29383 51 29384
subst 29340 29345 29342 29380 29385
subst 29340 29342 29321 29343 29386
refl 29336
law 29388
subst 29339 29335 29321 29387 29389
+ 29281 1
+ 339 29381
= 29391 29392
spec 29372 29263 29373
spec 29393 51 29394
subst 29320 29336 29322 29390 29395
subst 29320 29322 29312 29334 29396
refl 29316
law 29398
subst 29319 29315 29312 29397 29399
+ 29282 1
+ 5 29391
= 29401 29402
spec 22 29264 25894
spec 29403 51 29404
subst 29311 29316 29313 29400 29405
subst 29311 29313 29303 29314 29406
refl 29307
law 29408
subst 29310 29306 29303 29407 29409
+ 29283 1
+ 5 29401
= 29411 29412
spec 22 29265 25894
spec 29413 51 29414
subst 29302 29307 29304 29410 29415
subst 29302 29304 29294 29305 29416
refl 29298
law 29418
subst 29301 29297 29294 29417 29419
+ 29284 1
+ 5 29411
= 29421 29422
spec 22 29266 25894
spec 29423 51 29424
subst 29293 29298 29295 29420 29425
subst 29293 29295 29268 29296 29426
refl 29289
law 29428
subst 29292 29288 29268 29427 29429
+ 29285 1
+ 51 29421
= 29431 29432
spec 17441 29267 17442
spec 29433 51 29434
subst 29287 29289 29269 29430 29435
s 29268
= 1 29286
+ 29268 0
s 29439
+ 29285 0
s 29441
= 29442 193
add0 29268
law 29444
refl 29440
law 29446
subst 29443 29439 29268 29445 29447
addS 29268 0
law 29449
subst 29287 29440 29437 29448 29450
refl 29278
law 29452
subst 29438 29278 29437 29451 29453
= 29275 193
= 29274 1
+ 1 29252
+ 1 29457
+ 51 29458
* 216 29459
+ 5 339
+ 5 29461
+ 51 29462
* 17399 29463
= 29464 1
+ 1 29263
+ 29459 29466
+ 5 29280
+ 29463 29468
= 29469 1
+ 29458 29466
+ 51 29471
+ 29462 29468
+ 51 29473
= 29474 216
= 29473 1
+ 29457 29466
+ 1 29477
+ 29461 29468
+ 5 29479
= 29480 8
= 29479 1
+ 29252 29466
+ 1 29483
+ 339 29468
+ 5 29485
= 29486 8
+ 339 8
+ 5 29324
= 29488 29489
spec 29331 1 29332
spec 29490 29263 29491
refl 29484
law 29493
subst 29487 29483 29265 29492 29494
+ 29461 1
= 29496 29489
spec 22 29252 25894
spec 29497 29466 29498
subst 29482 29484 29266 29495 29499
refl 29478
law 29501
subst 29481 29477 29266 29500 29502
+ 29462 1
+ 5 29496
= 29504 29505
spec 22 29457 25894
spec 29506 29466 29507
subst 29476 29478 29267 29503 29508
refl 29472
law 29510
subst 29475 29471 29267 29509 29511
+ 29463 1
+ 51 29504
= 29513 29514
spec 17441 29458 17442
spec 29515 29466 29516
subst 29470 29472 29268 29512 29517
* 51 29459
* 1 29459
+ 29519 29520
* 51 29463
* 5 29463
+ 29522 29523
= 29524 1
+ 29459 29520
+ 29463 29523
= 29527 29513
= 29523 1
* 1 29458
+ 52 29530
* 5 29462
+ 25945 29532
= 29533 1
+ 1 29530
+ 5 29532
= 29536 8
= 29532 1
* 1 29457
+ 29252 29539
* 5 29461
+ 339 29541
= 29542 29324
* 5 8
+ 339 59
= 29544 29545
spec 73 1 25999
spec 29546 29252 29547
refl 29540
law 29549
subst 29543 29539 29262 29548 29550
spec 29546 29457 29547
subst 29538 29540 29263 29551 29552
refl 29535
law 29554
subst 29537 29530 29263 29553 29555
+ 1 29532
= 29533 29557
refl 29531
law 29559
subst 29558 52 1 26007 29560
subst 29534 29535 29466 29556 29561
spec 26014 29458 26015
subst 29529 29531 29466 29562 29563
refl 29526
law 29565
subst 29528 29520 29466 29564 29566
+ 1 29523
= 29524 29568
= 29522 1
* 51 29458
+ 17848 29571
* 51 29462
+ 17848 29573
= 29574 1
+ 51 29571
+ 51 29573
= 29577 216
= 29573 1
* 51 29457
+ 55 29580
* 51 29461
+ 17379 29582
= 29583 1
+ 1 29580
+ 5 29582
= 29586 8
= 29582 1
* 51 29252
+ 55 29589
* 51 339
+ 17379 29591
= 29592 1
+ 1 29589
+ 5 29591
= 29595 8
spec 56 29252 3570
refl 29594
law 29598
subst 29596 29589 29252 29597 29599
+ 1 29591
= 29592 29601
refl 29590
law 29603
subst 29602 55 1 26468 29604
subst 29593 29594 29457 29600 29605
spec 17382 1 17383
spec 17381 29252 29607
subst 29588 29590 29457 29606 29608
refl 29585
law 29610
subst 29587 29580 29457 29609 29611
+ 1 29582
= 29583 29613
refl 29581
law 29615
subst 29614 55 1 26468 29616
subst 29584 29585 29458 29612 29617
spec 17381 29457 29607
subst 29579 29581 29458 29618 29619
refl 29576
law 29621
subst 29578 29571 29458 29620 29622
+ 1 29573
= 29574 29624
refl 29572
law 29626
subst 29625 17848 51 17859 29627
subst 29575 29576 29459 29623 29628
spec 17866 29458 17867
subst 29570 29572 29459 29629 29630
refl 29521
law 29632
subst 29569 29519 29459 29631 29633
subst 29525 29526 29467 29567 29634
spec 17403 1 17404
spec 17402 29459 29636
subst 29465 29521 29467 29635 29637
subst 29465 29467 29268 29518 29638
* 216 29270
* 17399 29273
= 29641 17400
= 29273 1
* 216 216
* 17399 17399
= 29645 1
+ 216 29457
spec 17440 29457 28486
* 1 216
+ 17864 29649
* 51 17399
* 5 17399
+ 29651 29652
= 29653 1
+ 216 29649
+ 17399 29652
= 29656 17438
= 29652 1
+ 52 29252
+ 25945 339
+ 1 339
= 29660 29661
refl 29659
law 29663
subst 29662 52 1 26007 29664
spec 26014 1 26015
subst 29658 29659 29457 29665 29666
refl 29655
law 29668
subst 29657 29649 29457 29667 29669
+ 1 29652
= 29653 29671
= 29651 1
+ 17848 17379
= 29674 1
+ 51 55
+ 51 17379
= 29677 216
refl 29676
law 29679
subst 29678 55 1 26468 29680
+ 1 17379
= 29674 29682
refl 17865
law 29684
subst 29683 17848 51 17859 29685
subst 29675 29676 216 29681 29686
spec 17866 1 17867
subst 29673 17865 216 29687 29688
refl 29650
law 29690
subst 29672 17864 216 29689 29691
subst 29654 29655 29647 29670 29692
spec 17402 216 29636
subst 29646 29650 29647 29693 29694
subst 29646 29647 29459 29648 29695
* 216 193
* 17399 6
= 29698 17400
refl 29697
law 29700
subst 29699 193 216 28506 29701
* 1 6
= 29273 29703
refl 29270
law 29705
subst 29704 193 216 28506 29706
subst 29643 29697 29644 29702 29707
subst 29643 29644 29459 29696 29708
refl 29640
law 29710
subst 29642 29270 29459 29709 29711
* 1 29273
= 29274 29713
refl 29271
law 29715
subst 29714 193 216 28506 29716
subst 29456 29640 29460 29712 29717
subst 29456 29460 29268 29639 29718
refl 29272
law 29720
subst 29455 29271 29268 29719 29721
subst 29277 29437 29278 29454 29722
subst 29277 29278 29269 29436 29723
subst 29276 29272 29269 29724 29721
+ 51 29457
* 17436 29726
+ 51 17399
+ 51 29461
* 29728 29729
= 29730 1
+ 1 29466
+ 51 29732
+ 29726 29733
+ 5 29468
+ 51 29735
+ 29729 29736
= 29737 1
+ 29457 29733
+ 51 29739
+ 29461 29736
+ 51 29741
= 29742 216
= 29741 1
+ 29252 29733
+ 1 29745
+ 339 29736
+ 5 29747
= 29748 8
= 29747 1
+ 29252 29732
+ 51 29751
+ 339 29735
+ 51 29753
= 29754 216
= 29753 1
spec 29490 29466 29491
subst 29756 29484 29266 29495 29757
refl 29752
law 29759
subst 29755 29751 29266 29758 29760
spec 29326 29732 29333
subst 29750 29752 29294 29761 29762
refl 29746
law 29764
subst 29749 29745 29294 29763 29765
spec 29497 29733 29498
subst 29744 29746 29295 29766 29767
subst 29744 29295 29268 29296 29768
refl 29740
law 29770
subst 29743 29739 29268 29769 29771
+ 29729 1
+ 51 29496
= 29773 29774
spec 17441 29457 17442
spec 29775 29733 29776
subst 29738 29740 29269 29772 29777
* 51 29726
* 216 29726
+ 29779 29780
* 51 29729
* 17399 29729
+ 29782 29783
= 29784 1
+ 29726 29780
+ 29729 29783
= 29787 29773
= 29783 1
+ 1 29262
+ 29726 29790
+ 5 29279
+ 29729 29792
= 29793 1
+ 29457 29790
+ 51 29795
+ 29461 29792
+ 51 29797
= 29798 216
= 29797 1
+ 29252 29790
+ 1 29801
+ 339 29792
+ 5 29803
= 29804 8
spec 29490 29262 29491
refl 29802
law 29807
subst 29805 29801 29466 29806 29808
spec 29497 29790 29498
subst 29800 29802 29732 29809 29810
refl 29796
law 29812
subst 29799 29795 29732 29811 29813
spec 29775 29790 29776
subst 29794 29796 29733 29814 29815
* 1 29726
+ 29779 29817
* 5 29729
+ 29782 29819
= 29820 1
+ 29726 29817
+ 29729 29819
= 29823 29773
= 29819 1
+ 52 29539
+ 25945 29541
= 29827 1
+ 1 29539
+ 5 29541
= 29830 8
refl 29829
law 29832
subst 29831 29539 29262 29548 29833
+ 1 29541
= 29827 29835
refl 29826
law 29837
subst 29836 52 1 26007 29838
subst 29828 29829 29790 29834 29839
spec 26014 29457 26015
subst 29825 29826 29790 29840 29841
refl 29822
law 29843
subst 29824 29817 29790 29842 29844
+ 1 29819
= 29820 29846
= 29782 1
+ 17848 29580
+ 17848 29582
= 29850 1
+ 51 29580
+ 51 29582
= 29853 216
refl 29852
law 29855
subst 29854 29580 29457 29609 29856
= 29850 29613
refl 29849
law 29859
subst 29858 17848 51 17859 29860
subst 29851 29852 29726 29857 29861
spec 17866 29457 17867
subst 29848 29849 29726 29862 29863
refl 29818
law 29865
subst 29847 29779 29726 29864 29866
subst 29821 29822 29791 29845 29867
spec 17402 29726 29636
subst 29789 29818 29791 29868 29869
subst 29789 29791 29733 29816 29870
refl 29786
law 29872
subst 29788 29780 29733 29871 29873
+ 1 29783
= 29784 29875
refl 29781
law 29877
subst 29876 29779 29726 29864 29878
subst 29785 29786 29734 29874 29879
* 29728 1
+ 55 17400
= 29881 29882
spec 17403 216 17404
spec 29883 29726 29884
subst 29731 29781 29734 29880 29885
subst 29731 29734 29269 29778 29886
* 193 1
s 29888
* 17436 29889
* 29728 29259
= 29891 29881
= 29259 1
+ 29457 51
+ 29461 51
= 29895 1
+ 51 29252
+ 1 29897
spec 27372 29252 27374
+ 29252 51
+ 1 29900
+ 339 51
+ 5 29902
= 29903 8
= 29324 29661
spec 15 29252 3570
spec 29905 51 29906
refl 29901
law 29908
subst 29904 29900 29897 29907 29909
spec 29497 51 29498
subst 29896 29901 29898 29910 29911
subst 29896 29898 29726 29899 29912
s 29457
= 1 29895
+ 29457 0
s 29916
+ 29461 0
s 29918
= 29919 193
add0 29457
law 29921
refl 29917
law 29923
subst 29920 29916 29457 29922 29924
addS 29457 0
law 29926
subst 29896 29917 29914 29925 29927
refl 29894
law 29929
subst 29915 29894 29914 29928 29930
= 29259 193
= 29258 1
* 216 1
* 17399 5
= 29935 1
+ 55 29252
+ 17379 339
= 29938 29661
refl 29937
law 29940
subst 29939 55 1 26468 29941
spec 17402 1 29636
subst 29936 29937 29457 29942 29943
= 29258 64
refl 29888
law 29946
subst 29945 193 216 28506 29947
subst 29933 29934 29457 29944 29948
refl 29889
law 29950
subst 29932 29888 29457 29949 29951
subst 29893 29914 29894 29931 29952
subst 29893 29894 29726 29913 29953
refl 29890
law 29955
subst 29892 29889 29726 29954 29956
* 1 29259
= 29260 29958
s 193
= 29257 1
+ 216 51
+ 17399 51
= 29963 1
+ 51 18343
+ 51 28458
= 29966 216
refl 29965
law 29968
subst 29967 18343 216 28490 29969
spec 17440 51 28486
subst 29964 29965 17436 29970 29971
s 216
= 1 29963
+ 216 0
s 29975
+ 17399 0
s 29977
= 29978 193
add0 216
law 29980
refl 29976
law 29982
subst 29979 29975 216 29981 29983
addS 216 0
law 29985
subst 29964 29976 29973 29984 29986
refl 29962
law 29988
subst 29974 29962 29973 29987 29989
= 29257 193
refl 29960
law 29992
subst 29991 193 216 28506 29993
subst 29961 29973 29962 29990 29994
subst 29961 29962 17436 29972 29995
* 29960 29889
refl 29997
law 29998
subst 29959 29960 17436 29996 29999
subst 29261 29890 29727 29957 30000
subst 29261 29727 29269 29887 30001
subst 29261 29269 29272 29725 30002
subst 29255 193 5 29256 30003
mp 29248 29249 30004
intro 30005
mp 29245 3570 30006
intro 30007
gen 30008
mp 196 29238 30009
intro 30010
dne 30011
intro 30012
gen 30013
mp 347 29236 30014
intro 30015
spec 198 1 3570
= 0 1
imp 30018 89
imp 283 30019
spec 189 0 3570
spec 30020 1 30021
mp 283 30022 3570
subst 11887 1 0 3570 11889
mp 30018 30023 30024
intro 30025
mp 192 30017 30026
intro 30027
gen 30028
mp 338 30016 30029
intro 30030
= 8 222
imp 30032 89
all 30033
imp 30034 89
imp 30035 322
imp 283 30036
all 30037
imp 30038 326
imp 30039 89
imp 30040 89
imp 283 30041
imp 30042 89
imp 30043 89
all 30044
imp 30045 89
imp 334 30046
all 30047
= 8 0
imp 30049 89
all 30050
imp 30051 89
imp 30052 322
imp 283 30053
all 30054
imp 30055 200
imp 30056 89
imp 30057 89
imp 283 30058
imp 30059 89
imp 30060 89
all 30061
imp 30062 89
ind 334
= 59 168
imp 30065 89
all 30066
imp 30067 89
imp 30052 30068
imp 283 30069
all 30070
imp 102 89
imp 30071 30072
imp 30073 89
imp 30074 89
imp 220 30075
imp 30076 89
spec 30061 193 3570
mp 220 3570 28427
= 216 0
imp 30080 89
all 30081
imp 30082 89
spec 181 0 3570
imp 108 283
imp 279 30085
all 30086
spec 125 51 3570
spec 30087 1 30088
spec 30086 0 30089
mp 283 30090 3570
mp 30052 30091 3570
mp 30083 30084 30092
intro 30093
dne 30094
intro 30095
intro 30096
gen 30097
mp 30071 3570 30098
mp 102 30099 9086
intro 30100
mp 30074 30079 30101
intro 30102
mp 30077 30078 30103
intro 30104
mp 30063 30064 30105
= 8 561
imp 30107 89
all 30108
imp 30109 89
imp 30110 322
imp 283 30111
all 30112
imp 635 89
imp 30113 30114
imp 30115 89
imp 30116 89
imp 283 30117
imp 30118 89
imp 30119 89
all 30120
imp 30121 89
* 5 168
= 216 30123
imp 30124 89
all 30125
imp 30126 89
* 17 222
= 59 30128
imp 30129 89
all 30130
imp 30131 89
imp 30035 30132
imp 283 30133
all 30134
= 113 30123
imp 30136 89
all 30137
imp 30138 89
imp 30139 89
imp 30135 30140
imp 30141 89
imp 30142 89
imp 30127 30143
imp 30144 89
spec 30120 29703 3570
= 216 168
imp 30147 89
all 30148
imp 30149 89
spec 290 1 3570
spec 289 6 30151
mp 283 30152 3570
spec 220 5 3570
mp 30150 30153 30154
mp 30127 3570 30155
imp 10109 89
= 70 112
imp 30158 89
all 30159
imp 30160 89
= 70 148
imp 30162 89
all 30163
imp 30164 89
imp 30161 30165
spec 303 1 3570
spec 302 5 30167
spec 30166 168 30168
imp 363 416
imp 283 30170
spec 30171 1 3570
mp 283 30172 3570
spec 305 17 16846
spec 209 168 25259
mp 30035 30175 3570
mp 30157 30176 3570
mp 226 30174 30177
mp 318 30173 30178
mp 322 30169 30179
mp 30132 3570 30180
intro 30181
= 64 30123
spec 30130 5 3570
= 27860 30128
subst 11887 1 168 3570 11889
* 1 222
= 227 30187
spec 66 168 3570
spec 30188 5 30189
subst 30185 168 1 30186 30190
mp 30183 30184 30191
intro 30192
mp 30132 3570 30193
intro 30194
mp 30157 30182 30195
intro 30196
dne 30197
intro 30198
intro 30199
gen 30200
mp 30135 3570 30201
= 8 30123
imp 30203 89
all 30204
imp 30205 89
spec 23734 1 23735
spec 25422 29703 30207
mp 121 30208 3570
spec 313 1 3570
spec 312 6 30210
mp 30150 30211 30154
mp 30206 30209 30212
mp 30139 30202 30213
intro 30214
mp 30142 30156 30215
intro 30216
mp 30145 30146 30217
intro 30218
intro 30219
mp 121 3570 3570
intro 30221
intro 30222
mp 327 3570 30223
intro 30224
dne 30225
mp 121 30220 30226
intro 30227
mp 325 3570 3570
intro 30229
intro 30230
mp 327 3570 30231
intro 30232
dne 30233
mp 325 30228 30234
intro 30235
mp 328 3570 3570
intro 30237
intro 30238
mp 330 3570 30239
intro 30240
dne 30241
mp 328 30236 30242
intro 30243
mp 330 3570 23907
intro 30245
dne 30246
mp 283 30244 30247
intro 30248
mp 331 30249 3570
mp 30122 3570 30250
intro 30251
gen 30252
mp 333 3570 30253
intro 30254
dne 30255
intro 30256
gen 30257
mp 30048 30106 30258
gen 30259
mp 336 30031 30260
intro 30261
+ 25948 1
= 30263 69
imp 30264 89
all 30265
imp 30266 89
= 25 25948
imp 30268 89
all 30269
imp 30270 89
= 113 26751
imp 30272 89
all 30273
imp 30274 89
+ 26751 1
= 30276 5
imp 30277 89
all 30278
imp 30279 89
imp 30280 121
imp 30275 30281
spec 25423 25945 25424
spec 30282 59 30283
= 5 25945
spec 25266 25945 25267
= 1 25948
refl 25945
law 30288
subst 30287 25945 5 25971 30289
mp 30285 30286 30290
mp 30271 30284 30291
= 30276 148
imp 30293 89
all 30294
imp 30295 89
imp 283 30296
imp 27555 30297
= 147 26762
imp 30299 89
all 30300
imp 30301 89
imp 108 30302
imp 25463 30303
all 30304
= 10104 112
imp 30306 89
all 30307
imp 30308 89
* 364 17
+ 30310 1
= 30311 148
imp 30312 89
all 30313
imp 30314 89
imp 108 30315
imp 30309 30316
all 30317
all 30318
spec 157 5 3570
spec 30319 5 30320
spec 30305 51 30321
spec 30298 1 30322
mp 23938 30323 23940
mp 283 30324 3570
mp 30267 30292 30325
intro 30326
gen 30327
gen 30328
mp 314 30262 30329
intro 30330
+ 28460 1
= 30332 28458
imp 30333 89
all 30334
imp 30335 89
= 26630 18
imp 30337 89
all 30338
imp 30339 89
imp 30340 25420
all 30341
spec 166 5 3570
spec 30342 1 30343
spec 164 51 30344
= 169 28458
imp 30346 89
all 30347
imp 30348 89
= 30332 168
imp 30350 89
all 30351
imp 30352 89
+ 19577 1
= 30354 222
imp 30355 89
all 30356
imp 30357 89
= 30354 5
imp 30359 89
all 30360
imp 30361 89
imp 5275 30362
imp 30358 30363
+ 17898 1
= 30365 17
imp 30366 89
all 30367
imp 30368 89
= 30365 5
imp 30370 89
all 30371
imp 30372 89
imp 108 30373
imp 30369 30374
all 30375
spec 125 28458 3570
spec 30376 6 30377
spec 30364 18343 30378
= 28458 6
imp 28462 30362
spec 110 28458 3570
spec 30381 6 30382
subst 10109 6 17399 28479 16854
subst 28462 17399 6 30384 28459
mp 30380 30383 30385
mp 30353 30379 30386
= 7 28458
imp 30388 89
all 30389
imp 30390 89
= 665 168
imp 30392 89
all 30393
imp 30394 89
imp 186 5275
imp 30395 30396
spec 21022 193 21023
spec 30397 18343 30398
mp 173 30399 3570
= 193 18343
spec 16850 18343 16851
subst 28491 18343 216 28490 28504
subst 16849 216 18343 30403 28506
mp 30401 30402 30404
mp 30391 30400 30405
mp 30349 30387 30406
mp 30336 30345 30407
intro 30408
gen 30409
gen 30410
mp 307 30331 30411
intro 30412
= 26409 348
imp 30414 89
all 30415
imp 30416 89
* 112 64
= 30418 69
spec 30415 64 3570
* 127 26562
= 30421 1
* 292 5
* 26762 17
= 30424 27860
refl 30423
law 30426
subst 30425 292 17 3570 30427
= 1 30424
spec 27250 1 27251
spec 26797 5 30430
subst 30429 30423 30418 30431 30427
subst 30422 30423 69 30428 30432
mp 30419 30420 30433
intro 30434
mp 30417 3570 30435
intro 30436
gen 30437
mp 295 3570 30438
intro 30439
dne 30440
intro 30441
gen 30442
gen 30443
gen 30444
mp 304 30413 30445
intro 30446
+ 17848 1
= 30448 69
imp 30449 89
all 30450
imp 30451 89
= 216 17848
imp 30453 89
all 30454
imp 30455 89
= 30448 5
imp 30457 89
all 30458
imp 30459 89
imp 30460 283
imp 30456 30461
spec 30087 17848 30088
spec 30462 59 30463
= 51 17848
= 51 1
imp 30466 283
spec 110 51 3570
spec 30467 17848 30468
= 1 17848
refl 17848
law 30471
subst 30470 17848 51 17859 30472
mp 30465 30469 30473
mp 30456 30464 30474
= 30448 148
imp 30476 89
all 30477
imp 30478 89
imp 283 30479
imp 493 30480
= 25483 26762
imp 30482 89
all 30483
imp 30484 89
imp 108 30485
imp 359 30486
all 30487
spec 25498 5 25499
spec 30488 51 30489
spec 30481 1 30490
mp 279 30491 3570
mp 283 30492 3570
mp 30452 30475 30493
intro 30494
intro 30495
gen 30496
gen 30497
mp 291 30447 30498
intro 30499
imp 255 89
all 30501
= 24547 17
imp 30503 89
all 30504
imp 30505 89
imp 30506 89
imp 616 30507
imp 30508 89
imp 30509 89
all 30510
imp 30511 89
* 193 5
spec 239 30513 3570
spec 30512 17 30514
imp 624 89
all 30516
imp 30517 89
spec 30516 1 3570
imp 24554 624
* 381 1
+ 30521 5
= 30522 512
imp 30523 89
all 30524
imp 30525 89
imp 30526 89
imp 2936 30527
imp 30528 89
imp 30529 2945
all 30530
= 248 519
imp 30532 89
all 30533
imp 30534 89
imp 30535 89
imp 246 30536
imp 30537 89
= 519 257
imp 30539 89
all 30540
imp 30541 89
imp 30542 89
imp 246 30543
imp 30544 89
imp 30538 30545
all 30546
all 30547
spec 268 112 3570
spec 30548 17 30549
spec 30531 5 30550
spec 30520 1 30551
mp 255 30552 3570
mp 264 30519 30553
intro 30554
mp 30518 3570 30555
intro 30556
gen 30557
mp 30502 30515 30558
intro 30559
dne 30560
gen 30561
gen 30562
gen 30563
mp 275 30500 30564
intro 30565
mp 254 3570 24686
intro 30567
dne 30568
mp 246 3570 30569
mp 252 3570 3570
intro 30571
intro 30572
mp 254 3570 30573
intro 30574
dne 30575
spec 464 1 3570
= 1 24699
subst 30578 248 127 3570 24710
subst 10077 248 257 24711 30579
mp 258 30577 30580
intro 30581
mp 466 3570 30582
intro 30583
gen 30584
mp 251 30576 30585
intro 30586
dne 30587
mp 261 30570 30588
intro 30589
intro 30590
gen 30591
gen 30592
gen 30593
gen 30594
mp 269 30566 30595
intro 30596
= 228 168
imp 30598 89
all 30599
imp 30600 89
imp 30601 89
imp 226 30602
imp 30603 89
imp 30604 89
all 30605
imp 30606 89
imp 238 30607
all 30608
+ 29239 5
= 30610 0
imp 30611 89
all 30612
imp 30613 89
imp 30614 89
imp 4620 30615
imp 30616 89
imp 30617 89
all 30618
imp 30619 89
ind 238
+ 58 0
= 30622 0
imp 30623 89
all 30624
imp 30625 89
imp 30626 89
imp 220 30627
imp 30628 89
spec 30618 0 3570
* 193 0
+ 30631 0
= 30632 0
spec 30624 0 3570
* 6 0
+ 30635 0
= 30636 1
mul0 193
law 30638
add0 30631
law 30640
subst 30637 30631 0 30639 30641
mp 30633 30634 30642
intro 30643
mp 30626 30079 30644
intro 30645
mp 30629 30630 30646
intro 30647
mp 30620 30621 30648
+ 571 5
= 30650 222
imp 30651 89
all 30652
imp 30653 89
imp 30654 89
imp 27533 30655
imp 30656 89
imp 30657 89
all 30658
imp 30659 89
mp 232 3570 3570
intro 30661
intro 30662
mp 234 3570 30663
intro 30664
dne 30665
+ 24747 5
= 30667 561
imp 30668 89
all 30669
imp 30670 89
imp 30671 89
imp 27624 30672
imp 30673 89
imp 30674 89
all 30675
imp 30676 89
= 6 222
imp 30678 89
s 168
+ 30680 1
= 30681 561
imp 30682 89
all 30683
imp 30684 89
+ 571 168
= 30686 222
imp 30687 89
all 30688
imp 30689 89
imp 30690 89
imp 30685 30691
imp 30692 89
spec 30675 6 3570
imp 16839 89
s 222
+ 30696 1
= 30697 5
imp 30698 89
all 30699
imp 30700 89
imp 30695 30701
imp 5275 30702
spec 210 6 3570
spec 30703 222 30704
mp 6029 30705 3570
mp 30679 30706 3570
mp 30685 3570 30707
+ 227 6
= 30709 168
spec 30688 1 3570
+ 568 168
= 30712 1
s 228
s 24733
= 30715 193
refl 30714
law 30717
subst 30716 228 17 3570 30718
addS 227 5
law 30720
subst 30713 30714 168 30719 30721
mp 30710 30711 30722
intro 30723
mp 30690 30708 30724
intro 30725
mp 30693 30694 30726
intro 30727
mp 30677 3570 30728
intro 30729
+ 571 0
= 30731 222
imp 30732 89
all 30733
imp 30734 89
imp 30735 89
imp 25471 30736
imp 30737 89
spec 30675 0 3570
spec 220 112 3570
mp 25471 3570 30740
* 222 193
+ 30742 0
= 30743 168
spec 30733 193 3570
+ 25157 0
= 30746 1
+ 227 222
= 25001 1
+ 64 1
+ 64 168
= 30750 30751
= 1 561
subst 10109 6 222 3570 16854
refl 222
law 30755
subst 30753 222 6 30754 30756
+ 58 6
refl 30758
law 30759
subst 30752 6 222 30757 30760
subst 30749 30709 168 30722 30761
mulS 222 1
law 30763
add0 30742
law 30765
subst 30747 30742 30748 30764 30766
subst 30747 30748 168 30762 30767
mp 30744 30745 30768
intro 30769
mp 30735 30741 30770
intro 30771
mp 30738 30739 30772
intro 30773
mp 30677 3570 30774
intro 30775
mp 30679 30730 30776
intro 30777
dne 30778
mp 30677 3570 30779
intro 30780
gen 30781
mp 231 30666 30782
intro 30783
dne 30784
intro 30785
mp 234 3570 24890
intro 30787
dne 30788
mp 226 30786 30789
mp 30660 3570 30790
intro 30791
gen 30792
mp 237 3570 30793
intro 30794
dne 30795
intro 30796
gen 30797
mp 30609 30649 30798
gen 30799
mp 240 30597 30800
intro 30801
imp 97 220
spec 175 0 3570
spec 30803 1 30804
mp 97 30805 27515
gen 30806
mp 221 30802 30807
intro 30808
spec 21022 1 21023
spec 5277 5 30810
spec 22742 1 22743
mp 108 30812 3570
mp 187 30813 3570
mp 186 30811 30814
mp 204 30815 3570
mp 22098 22099 30816
intro 30817
dne 30818
intro 30819
intro 30820
gen 30821
gen 30822
mp 215 30809 30823
intro 30824
mp 192 30017 3570
spec 718 1 3570
= 23028 1
= 1 133
refl 135
law 30830
subst 30829 135 17 3570 30831
subst 12008 17 135 30832 12010
= 23028 128
+ 51 23741
+ 112 193
+ 127 6
= 1 30837
= 30837 1
+ 112 216
+ 127 17399
= 30841 1
+ 51 113
+ 51 23361
= 30844 216
spec 19579 1 19580
refl 30843
law 30847
subst 30845 113 23741 30846 30848
spec 19493 1 19498
subst 30842 30843 30835 30849 30850
= 30837 128
refl 30836
law 30853
subst 30852 193 216 28506 30854
subst 30839 30840 30835 30851 30855
subst 30838 30836 30835 30856 30854
+ 19477 1
+ 17771 5
= 30859 1
spec 19509 1 19510
subst 30860 30843 30835 30849 30861
= 23028 13
refl 665
law 30864
subst 30863 222 19477 19598 30865
subst 30828 30858 30835 30862 30866
subst 30828 30835 30836 30857 30867
subst 30834 193 5 29256 30868
subst 30828 135 17 30833 30869
mp 784 30827 30870
intro 30871
mp 720 3570 30872
intro 30873
gen 30874
mp 196 30826 30875
intro 30876
dne 30877
mp 787 3570 30878
intro 30879
= 112 113
= 1 19584
refl 28465
law 30883
subst 30882 28465 17 28873 30884
subst 30881 0 1 30024 30885
subst 1366 25 5 3570 30886
mp 37 3570 30887
intro 30888
dne 30889
mp 787 3570 30890
intro 30891
mp 192 30880 30892
intro 30893
dne 30894
mp 787 3570 30895
intro 30896
gen 30897
mp 107 3570 30898
intro 30899
dne 30900
intro 30901
intro 30902
gen 30903
gen 30904
mp 211 30825 30905
intro 30906
= 8 168
imp 30908 89
all 30909
imp 30910 89
imp 774 30911
all 30912
imp 206 30913
all 30914
imp 97 89
imp 30916 30052
all 30917
ind 206
mp 97 3570 27515
intro 30920
dne 30921
intro 30922
gen 30923
mp 30918 30919 30924
= 25 222
imp 30926 89
all 30927
imp 30928 89
spec 175 1 3570
spec 174 17 30930
imp 30114 363
spec 30932 1 3570
= 562 6
imp 30934 89
all 30935
imp 30936 89
imp 635 30937
spec 175 17 3570
spec 30938 1 30939
mp 121 30940 3570
subst 21019 193 5 29256 30941
mp 787 3570 30942
intro 30943
mp 326 30933 30944
mp 318 30931 30945
subst 30110 193 5 29256 30946
mp 30929 3570 30947
intro 30948
gen 30949
mp 196 30826 30950
intro 30951
dne 30952
mp 30911 3570 30953
intro 30954
spec 97 6 3570
subst 30035 0 1 30024 30956
mp 30911 3570 30957
intro 30958
mp 192 30955 30959
intro 30960
dne 30961
intro 30962
gen 30963
intro 30964
gen 30965
mp 30915 30925 30966
mp 207 30907 30967
intro 30968
= 193 0
imp 30970 89
imp 1384 89
all 30972
imp 30973 89
imp 30971 30974
imp 198 30975
all 30976
imp 3574 89
imp 3576 89
all 30979
imp 30980 89
imp 30978 30981
ind 198
mp 3574 3570 4181
intro 30984
dne 30985
intro 30986
mp 30982 30983 30987
= 193 193
spec 30972 1 3570
refl 193
law 30991
mp 30989 30990 30992
intro 30993
intro 30994
intro 30995
gen 30996
mp 30977 30988 30997
mp 199 30969 30998
intro 30999
mp 186 30811 3570
spec 110 1 3570
spec 109 5 31002
subst 11961 5 1 3570 11963
mp 11887 31003 31004
mp 204 31001 31005
mp 22098 22099 31006
intro 31007
intro 31008
gen 31009
gen 31010
mp 190 31000 31011
intro 31012
nz 1
law 31014
+ 5 193
= 31016 28463
+ 1 6
= 31018 19001
= 6 0
imp 31019 31020
+ 1 168
= 31022 13
= 168 5
imp 31023 31024
all 31025
spec 46 193 3570
spec 31026 0 31027
spec 31021 5 31028
+ 17 6
= 31030 1
= 1 28465
refl 28463
law 31033
subst 31032 28463 5 28469 31034
subst 28442 5 28463 31035 3570
+ 17 17399
= 31037 1
+ 17 216
= 31039 28452
spec 26163 51 26164
spec 31040 1 31041
subst 31038 17439 28439 28450 31042
= 31030 25
refl 31016
law 31045
subst 31044 193 216 28506 31046
subst 31031 27371 28439 31043 31047
subst 31031 28439 7 28484 31048
subst 31031 7 28463 31036 31049
mp 31017 31029 31050
mp 30970 31015 31051
mp 89 3570 31052
intro 31053
gen 31054
mp 179 3570 31055
intro 31056
dne 31057
intro 31058
gen 31059
mp 182 31013 31060
intro 31061
spec 30393 1 3570
= 23022 193
= 1 135
refl 25
law 31066
subst 31065 25 5 3570 31067
subst 11961 5 25 31068 11963
+ 51 42
= 1 778
= 778 1
+ 42 51
+ 5 112
+ 31074 51
= 31075 1
+ 1 28443
spec 27372 17 27374
+ 1 28460
+ 5 19577
= 31080 8
refl 31079
law 31082
subst 31081 28460 28443 28868 31083
+ 31074 1
= 31085 26161
spec 22 17 25894
spec 31086 51 31087
subst 31076 31079 31077 31084 31088
subst 31076 31077 31070 31078 31089
s 42
= 1 31075
+ 42 0
s 31093
+ 31074 0
s 31095
= 31096 193
add0 42
law 31098
refl 31094
law 31100
subst 31097 31093 42 31099 31101
addS 42 0
law 31103
subst 31076 31094 31091 31102 31104
refl 31073
law 31106
subst 31092 31073 31091 31105 31107
= 778 193
spec 23742 1 23743
refl 23083
law 31111
subst 31109 25 42 31110 31112
subst 31072 31091 31073 31108 31113
subst 31072 31073 31070 31090 31114
subst 31071 23083 31070 31115 31112
+ 19477 5
= 31117 1
+ 51 135
= 31119 216
refl 28452
law 31121
subst 31120 25 42 31110 31122
= 30858 30843
spec 17441 17 17442
spec 31124 1 31125
subst 31118 28452 31070 31123 31126
= 23022 13
refl 169
law 31129
subst 31128 168 28443 28883 31130
subst 23088 28451 31070 31127 31131
subst 23088 31070 23083 31116 31132
subst 31064 25 5 31069 31133
mp 170 31063 31134
intro 31135
mp 30395 3570 31136
intro 31137
gen 31138
mp 107 3570 31139
intro 31140
dne 31141
intro 31142
gen 31143
gen 31144
mp 176 31062 31145
intro 31146
spec 130 1 3570
+ 113 5
= 31149 18
= 26630 113
= 23361 112
imp 31151 31152
= 23413 8
= 21995 5
imp 31154 31155
all 31156
spec 40 113 3570
spec 31157 17 31158
spec 31153 5 31159
+ 23361 17
= 31161 1
+ 1 31074
+ 133 5
= 1 31164
= 31164 1
+ 17 127
+ 31167 5
= 31168 1
+ 5 23741
spec 32 112 26179
+ 17 23361
= 31172 25
refl 26161
law 31174
subst 31173 113 23741 30846 31175
+ 31167 1
+ 17 128
= 31177 31178
spec 25851 112 25852
spec 31179 1 31180
subst 31169 26161 31170 31176 31181
subst 31169 31170 31163 31171 31182
= 31164 13
spec 19579 5 19580
refl 159
law 31186
subst 31184 135 31074 31185 31187
subst 31166 31085 31163 31183 31188
subst 31165 159 31163 31189 31187
+ 23741 5
+ 5 127
+ 31192 17
= 31193 1
+ 1 135
+ 5 133
= 31196 8
refl 31195
law 31198
subst 31197 135 31074 31185 31199
+ 31192 1
= 31201 26324
spec 22 112 25894
spec 31202 5 31203
subst 31194 31195 31163 31200 31204
= 31161 42
refl 31149
law 31207
subst 31206 113 23741 30846 31208
subst 31162 31191 31163 31205 31209
subst 31162 31163 159 31190 31210
subst 31162 159 18 3570 31211
mp 31150 31160 31212
mp 114 31148 31213
intro 31214
mp 132 3570 31215
intro 31216
gen 31217
mp 162 3570 31218
intro 31219
dne 31220
intro 31221
gen 31222
gen 31223
gen 31224
mp 167 31147 31225
intro 31226
* 364 112
+ 31228 1
= 31229 146
imp 31230 89
all 31231
imp 31232 89
* 512 127
+ 31234 1
= 31235 31228
imp 31236 89
all 31237
imp 31238 89
+ 26538 26409
+ 31228 31240
= 31241 146
spec 31237 31240 3570
+ 26563 64
+ 31234 31244
= 31245 27034
= 1 812
refl 475
law 31248
subst 31247 475 127 3570 31249
subst 24701 127 475 31250 24703
* 812 5
+ 26563 31252
+ 31234 31253
* 812 1
= 31254 31255
= 1 23361
refl 113
law 31258
subst 31257 113 17 3570 31259
subst 12008 17 113 31260 12010
= 31254 1
+ 26538 26678
+ 17625 31263
+ 64 31264
* 475 113
* 812 23361
= 1 31267
= 31267 1
+ 5 364
* 31270 23741
+ 17 512
* 31272 31192
= 31273 1
+ 64 26538
+ 17625 26678
+ 31275 31276
+ 26562 26563
* 127 512
+ 25794 31279
+ 31278 31280
= 31281 1
+ 26538 31276
+ 64 31283
+ 26563 31280
+ 26562 31285
= 31286 26581
+ 26563 25821
+ 25794 27892
= 31288 31289
spec 28927 17625 28928
spec 31290 26678 31291
refl 31284
law 31293
subst 31287 31283 31264 31292 31294
+ 31278 1
+ 26562 27892
= 31296 31297
spec 26698 26538 26699
spec 31298 31276 31299
subst 31282 31284 31265 31295 31300
* 5 23741
* 364 23741
+ 31302 31303
* 17 31192
* 512 31192
+ 31305 31306
= 31307 1
+ 31275 31303
+ 31278 31306
= 31310 31296
= 31306 1
+ 26100 31228
+ 26383 31234
= 31314 1
+ 17625 31228
+ 25794 31234
= 31317 25821
spec 26390 112 26391
refl 31316
law 31320
subst 31318 31228 26678 31319 31321
+ 1 31234
= 31314 31323
refl 31313
law 31325
subst 31324 26100 17625 26392 31326
subst 31315 31316 31276 31322 31327
* 512 8
+ 26383 26389
= 31329 31330
* 519 8
* 519 5
+ 31333 29071
= 31332 31334
all 31335
spec 74 364 3570
spec 31336 1 31337
spec 31331 112 31338
subst 31312 31313 31276 31328 31339
refl 31309
law 31341
subst 31311 31303 31276 31340 31342
+ 1 31306
= 31307 31344
= 31305 1
+ 59 26538
+ 69 26563
= 31348 28747
refl 31347
law 31350
subst 31349 59 64 27948 31351
spec 25962 1 25963
spec 72 112 31353
subst 31346 31347 31275 31352 31354
refl 31304
law 31356
subst 31345 31302 31275 31355 31357
subst 31308 31309 31277 31343 31358
* 31272 1
+ 70 26389
= 31360 31361
* 135 1
+ 292 59
= 31363 31364
all 31365
spec 80 5 3570
spec 31366 364 31367
spec 31362 23741 31368
subst 31274 31304 31277 31359 31369
subst 31274 31277 31265 31301 31370
* 31270 113
* 31272 23361
= 31373 31360
refl 31372
law 31375
subst 31374 113 23741 30846 31376
* 1 23361
= 31267 31378
spec 19239 5 19240
refl 31266
law 31381
subst 31379 475 31270 31380 31382
subst 31269 31372 31271 31377 31383
subst 31269 31271 31265 31371 31384
subst 31268 31266 31265 31385 31382
+ 17625 26538
+ 64 31387
+ 26678 31388
+ 25794 26563
+ 26562 31390
+ 31279 31391
= 31392 1
+ 26678 31387
+ 64 31394
+ 31279 31390
+ 26562 31396
= 31397 26581
= 31396 1
+ 26678 26538
+ 17625 31400
+ 31279 26563
+ 25794 31402
= 31403 25821
+ 31279 1
+ 1 31279
= 31405 31406
spec 15 26678 3570
spec 31407 26538 31408
refl 31401
law 31410
subst 31404 31400 31263 31409 31411
+ 31279 25821
+ 25794 31405
= 31413 31414
* 364 519
+ 31416 8
+ 31416 1
+ 5 31418
= 31417 31419
all 31420
spec 34 26678 3570
spec 31421 17625 31422
spec 31415 26538 31423
subst 31399 31401 31264 31412 31424
refl 31395
law 31426
subst 31398 31394 31264 31425 31427
+ 31279 26581
+ 26562 31405
= 31429 31430
spec 31421 64 31422
spec 31431 31387 31432
subst 31393 31395 31265 31428 31433
* 475 1
+ 26538 31435
+ 26678 31436
+ 31279 31253
= 31438 31405
= 31253 1
+ 64 17625
+ 26538 31441
+ 26562 25794
+ 26563 31443
= 31444 1
+ 26538 17625
+ 64 31446
+ 26563 25794
+ 26562 31448
= 31449 26581
spec 28748 17625 28749
refl 31447
law 31452
subst 31450 31446 31387 31451 31453
+ 26563 26581
= 31455 31297
spec 28927 64 28928
spec 31456 17625 31457
subst 31445 31447 31388 31454 31458
= 31253 27892
= 31252 1
* 31270 1
* 31272 5
= 31463 1
+ 59 26100
+ 69 26383
= 31466 1
+ 64 26100
+ 26562 26383
= 31469 26581
refl 31468
law 31471
subst 31470 26100 17625 26392 31472
= 31466 26396
refl 31465
law 31475
subst 31474 59 64 27948 31476
subst 31467 31468 31441 31473 31477
spec 31362 1 31368
subst 31464 31465 31441 31478 31479
= 31252 64
refl 31435
law 31482
subst 31481 475 31270 31380 31483
subst 31461 31462 31441 31480 31484
refl 31436
law 31486
subst 31460 31435 31441 31485 31487
subst 31440 31442 31388 31459 31488
refl 31437
law 31490
subst 31439 31436 31388 31489 31491
+ 1 31253
= 31254 31493
+ 31228 31436
refl 31495
law 31496
subst 31494 31228 26678 31319 31497
subst 31262 31437 31389 31492 31498
subst 31262 31389 31265 31434 31499
subst 31262 31265 31266 31386 31500
subst 31256 113 17 31261 31501
subst 31246 475 127 31251 31502
mp 31242 31243 31503
intro 31504
mp 31239 3570 31505
intro 31506
gen 31507
mp 116 3570 31508
intro 31509
dne 31510
mp 31233 3570 31511
intro 31512
gen 31513
mp 131 3570 31514
intro 31515
dne 31516
intro 31517
intro 31518
gen 31519
gen 31520
gen 31521
gen 31522
mp 158 31227 31523
intro 31524
+ 19118 1
= 31526 133
imp 31527 89
all 31528
imp 31529 89
+ 1180 1
= 31531 19118
imp 31532 89
all 31533
imp 31534 89
+ 19118 8
= 31536 133
spec 31533 8 3570
+ 1180 18
= 31539 23741
+ 812 1
= 31539 31541
= 31539 1
+ 5 19126
+ 1 31544
+ 475 113
+ 812 23361
= 1 31547
= 31547 1
+ 31270 23741
+ 31272 31192
= 31551 1
+ 1 19126
+ 5 31553
spec 32 19126 26179
+ 364 23741
+ 5 31556
+ 512 31192
+ 17 31558
= 31559 25
= 31558 1
+ 1 19118
+ 5 1180
= 31563 8
refl 31562
law 31565
subst 31564 19118 19126 19241 31566
spec 19146 1 19147
spec 17798 112 31568
subst 31561 31562 31553 31567 31569
refl 31557
law 31571
subst 31560 31556 31553 31570 31572
+ 31272 1
+ 17 6915
= 31574 31575
spec 25851 364 25852
spec 31576 23741 31577
subst 31552 31557 31554 31573 31578
subst 31552 31554 31545 31555 31579
+ 31270 113
+ 31272 23361
= 31582 31574
refl 31581
law 31584
subst 31583 113 23741 30846 31585
+ 1 23361
= 31547 31587
refl 31546
law 31589
subst 31588 475 31270 31380 31590
subst 31549 31581 31550 31586 31591
subst 31549 31550 31545 31580 31592
subst 31548 31546 31545 31593 31590
+ 19126 13
+ 16282 25903
= 31596 1
+ 1 31270
+ 112 31598
+ 5 31272
+ 127 31600
= 31601 1
+ 112 31270
+ 1 31603
+ 127 31272
+ 5 31605
= 31606 8
+ 127 25
= 31608 31178
spec 19496 5 19497
spec 31609 364 31610
refl 31604
law 31612
subst 31607 31603 31544 31611 31613
spec 26325 31270 26326
subst 31602 31604 31545 31614 31615
+ 364 13
+ 112 31617
+ 512 25903
+ 127 31619
= 31620 128
= 31619 1
+ 1 475
+ 5 812
= 31624 8
refl 31623
law 31626
subst 31625 475 31270 31380 31627
spec 17798 5 31568
subst 31622 31623 31598 31628 31629
refl 31618
law 31631
subst 31621 31617 31598 31630 31632
spec 19159 13 19165
subst 31597 31618 31599 31633 31634
subst 31597 31599 31545 31616 31635
+ 19126 8
+ 16282 18
= 31638 19158
refl 31637
law 31640
subst 31639 8 13 26121 31641
+ 1 18
= 31539 31643
refl 31536
law 31645
subst 31644 19118 19126 19241 31646
subst 31543 31637 31595 31642 31647
subst 31543 31595 31545 31636 31648
subst 31543 31545 31546 31594 31649
subst 31542 113 17 31261 31650
subst 31540 475 127 31251 31651
mp 31537 31538 31652
intro 31653
mp 31535 3570 31654
intro 31655
gen 31656
mp 116 3570 31657
intro 31658
dne 31659
mp 31530 3570 31660
intro 31661
gen 31662
mp 131 3570 31663
intro 31664
dne 31665
intro 31666
intro 31667
gen 31668
gen 31669
gen 31670
gen 31671
mp 145 31525 31672
intro 31673
= 26323 17
spec 30307 8 3570
+ 364 18
= 31677 1
= 31677 13
= 1 21995
subst 31680 23361 112 3570 23552
subst 11880 112 23361 31681 12064
+ 1 31192
+ 21995 5
= 1 31684
= 31684 1
+ 23738 5
= 31687 1
+ 5 19578
spec 32 127 26179
+ 17 475
= 31691 25
spec 17900 1 17901
refl 26324
law 31694
subst 31692 128 19578 31693 31695
+ 23738 1
+ 17 10104
= 31697 31698
spec 25851 127 25852
spec 31699 1 31700
subst 31688 26324 31689 31696 31701
subst 31688 31689 31683 31690 31702
= 31684 13
spec 17900 5 17901
refl 26630
law 31706
subst 31704 23361 31192 31705 31707
subst 31686 31201 31683 31703 31708
subst 31685 26630 31683 31709 31707
+ 127 13
+ 364 25903
= 31712 1
+ 5 21995
= 31714 8
refl 31587
law 31716
subst 31715 23361 31192 31705 31717
spec 17799 1 17800
spec 19495 5 31719
subst 31713 31587 31683 31718 31720
= 31677 10104
refl 26323
law 31723
subst 31722 8 13 26121 31724
subst 31678 31711 31683 31721 31725
subst 31678 31683 26630 31710 31726
subst 31679 23361 112 31682 31727
subst 31678 113 17 31261 31728
mp 31675 31676 31729
intro 31730
mp 30309 3570 31731
intro 31732
gen 31733
mp 116 3570 31734
intro 31735
dne 31736
mp 25420 3570 31737
intro 31738
gen 31739
mp 116 3570 31740
intro 31741
dne 31742
intro 31743
intro 31744
gen 31745
gen 31746
gen 31747
mp 126 31674 31748
intro 31749
= 28463 1
spec 106 0 3570
= 28465 1
subst 31753 5 1 3570 28469
mp 31751 31752 31754
intro 31755
intro 31756
gen 31757
gen 31758
mp 111 31750 31759
intro 31760
= 18343 193
spec 100 51 3570
subst 1661 193 216 28506 30992
subst 28492 216 193 31764 28490
mp 31762 31763 31765
intro 31766
gen 31767
mp 103 31761 31768
intro 31769
spec 95 1 3570
spec 3 1 3570
mp 3 31771 31772
intro 31773
gen 31774
mp 98 31770 31775
intro 31776
= 19001 1
spec 90 0 3570
mp 31778 31779 28496
intro 31780
gen 31781
mp 93 31777 31782
intro 31783
* 69 193
* 5 193
* 17 31786
= 31785 31787
imp 84 31788
all 31789
* 59 0
* 1 0
* 5 31792
= 31791 31793
ind 84
* 69 0
= 31796 1
* 5 0
* 17 0
= 31799 70
= 1 31798
mul0 1
law 31802
refl 31792
law 31804
subst 31801 31792 0 31803 31805
refl 31798
law 31807
subst 31800 0 31792 31806 31808
= 1 31799
mul0 5
law 31811
subst 31810 31798 0 31812 31808
subst 30018 31798 31793 31809 31813
mul0 59
law 31815
subst 31797 0 31793 31814 31816
mp 31794 31795 31817
* 348 6
= 31819 1
+ 82 69
* 348 5
+ 31822 348
= 31823 1
+ 83 69
+ 29178 348
= 31826 1
+ 59 5
* 17 31828
+ 69 17
* 112 31830
= 31831 292
* 17 6
= 1 31833
mulS 5 1
law 31835
refl 31786
law 31837
subst 31834 31786 31828 31836 31838
refl 31829
law 31840
subst 31832 31828 31786 31839 31841
= 1 31831
+ 69 1
* 112 31844
+ 29178 292
= 31845 31846
spec 26765 59 26766
spec 31847 5 31848
subst 31843 31829 31825 31849 31841
subst 31827 31829 31787 31842 31850
= 31823 28247
refl 31821
law 31853
subst 31852 82 83 3570 31854
subst 31824 31825 31787 31851 31855
mulS 69 1
law 31857
subst 31820 31821 31787 31856 31858
intro 31859
gen 31860
mp 31790 31818 31861
gen 31862
gen 31863
mp 87 31784 31864
intro 31865
* 16313 5
= 31867 1
* 1 18
* 5 16313
= 31870 1
+ 27860 64
+ 26538 26562
= 31873 1
+ 70 64
+ 148 26562
+ 148 1
= 31876 31877
spec 66 1 3570
spec 65 5 31879
refl 31875
law 31881
subst 31878 64 59 31880 31882
+ 1 26562
= 31873 31884
spec 65 17 31879
refl 31872
law 31887
subst 31885 27860 70 31886 31888
subst 31874 31875 77 31883 31889
* 5 113
+ 26538 59
= 31891 31892
spec 73 17 25999
spec 31893 5 31894
subst 31871 31872 77 31890 31895
* 16313 1
* 1 16313
= 31897 31898
spec 66 18 3570
spec 31899 1 31900
subst 31868 31869 77 31896 31901
gen 31902
gen 31903
gen 31904
mp 81 31866 31905
intro 31906
* 17 31016
* 17 193
+ 69 31909
= 31908 31910
imp 72 31911
all 31912
* 5 19001
+ 59 31798
= 31914 31915
ind 72
* 17 28463
= 31918 1
= 69 1
+ 59 0
+ 69 0
= 31922 31844
refl 31921
law 31924
subst 31923 0 31798 31813 31925
= 1 31922
add0 59
law 31928
subst 31927 31921 59 31929 31925
subst 31920 31921 31915 31926 31930
= 31918 70
refl 31914
law 31933
subst 31932 19001 1 28496 31934
subst 31919 59 31915 31931 31935
mp 31916 31917 31936
* 112 31030
= 31938 1
* 17 9
* 112 10048
= 31941 1
+ 68 17
* 112 18
+ 31944 112
= 31945 1
+ 71 17
+ 348 148
+ 31948 112
= 31949 1
+ 70 17
+ 69 31951
+ 148 112
+ 348 31953
+ 348 1
= 31954 31955
* 112 6
= 1 31957
mulS 17 1
law 31959
refl 31909
law 31961
subst 31958 31909 31951 31960 31962
refl 31952
law 31964
subst 31956 31951 31909 31963 31965
+ 31948 1
+ 348 31877
= 31967 31968
+ 26533 5
+ 31970 1
+ 26533 8
= 31971 31972
all 31973
spec 23 69 3570
spec 31974 70 31975
spec 31969 17 31976
subst 31950 31952 31910 31966 31977
= 31945 23741
refl 31943
law 31980
subst 31979 68 71 3570 31981
subst 31946 31947 31910 31978 31982
mulS 17 8
law 31984
subst 31942 31943 31910 31983 31985
= 31938 292
addS 5 1
law 31988
refl 31908
law 31990
subst 31987 31016 9 31989 31991
subst 31939 31940 31910 31986 31992
intro 31993
gen 31994
mp 31913 31937 31995
gen 31996
gen 31997
mp 75 31907 31998
intro 31999
= 31786 30513
imp 65 32001
all 32002
= 31792 48
ind 65
= 31798 1
* 0 5
= 1 32007
spec 49 1 3570
refl 48
law 32010
subst 32008 48 0 32009 32011
subst 32006 0 48 32012 31803
mp 32004 32005 32013
= 31833 1
= 31830 1
+ 64 5
* 6 17
= 1 32018
spec 62 1 3570
spec 61 5 32020
refl 30513
law 32022
subst 32019 30513 32017 32021 32023
= 31830 42
refl 31828
law 32026
subst 32025 59 64 3570 32027
subst 32016 32017 30513 32024 32028
subst 32015 31828 30513 32029 31836
intro 32030
gen 32031
mp 32003 32014 32032
gen 32033
mp 67 32000 32034
intro 32035
* 6 193
+ 31786 193
= 32037 32038
imp 61 32039
all 32040
+ 31792 0
= 30631 32042
ind 61
= 30635 1
+ 31798 0
= 1 32046
add0 31792
law 32048
refl 32042
law 32050
subst 32047 32042 31792 32049 32051
subst 30018 31792 32042 32052 31806
subst 32045 0 32042 32053 30639
mp 32043 32044 32054
* 168 6
= 32056 1
+ 28712 168
= 32058 1
+ 60 6
+ 69 5
+ 32061 168
= 32062 1
+ 60 5
s 32064
+ 32061 17
s 32066
= 32067 1
+ 31828 1
s 32069
+ 31830 5
s 32071
= 32072 1
+ 31828 193
+ 31830 6
= 32075 31018
refl 32074
law 32077
subst 32076 31828 31786 31839 32078
= 1 32075
addS 31828 1
law 32081
subst 32080 32074 32070 32082 32078
subst 32073 32074 32038 32079 32083
= 32067 193
+ 32061 1
+ 31844 5
= 32086 32087
+ 445 1
+ 31955 5
= 32089 32090
all 32091
spec 29 59 3570
spec 32092 1 32093
spec 32088 5 32094
refl 32065
law 32096
subst 32085 32064 32069 32095 32097
subst 32068 32070 32038 32084 32098
addS 60 5
law 32100
subst 32063 32065 32038 32099 32101
= 32058 31022
subst 32103 58 60 3570 30760
subst 32059 32060 32038 32102 32104
mulS 6 1
law 32106
subst 32057 30758 32038 32105 32107
intro 32108
gen 32109
mp 32041 32055 32110
gen 32111
mp 63 32036 32112
intro 32113
* 51 193
= 32115 193
imp 56 32116
all 32117
* 51 0
= 32119 0
ind 56
mul0 51
law 32122
mp 32120 32121 32123
* 51 6
= 32125 1
+ 55 51
+ 17379 51
= 32128 1
+ 55 0
s 32130
+ 17379 0
s 32132
= 32133 1
s 55
s 17379
= 32136 193
refl 32135
law 32138
subst 32137 55 1 3570 32139
= 32133 193
add0 55
law 32142
refl 32131
law 32144
subst 32141 32130 55 32143 32145
subst 32134 32135 193 32140 32146
addS 55 0
law 32148
subst 32129 32131 193 32147 32149
mulS 51 1
law 32151
subst 32126 32127 193 32150 32152
intro 32153
gen 32154
mp 32118 32124 32155
mp 57 32114 32156
intro 32157
= 25945 1
+ 31792 1
+ 31798 5
= 32161 1
= 32161 13
refl 32160
law 32164
subst 32163 31792 0 31803 32165
subst 32162 2 1 31772 32166
mulS 1 0
law 32168
subst 32159 32160 1 32167 32169
gen 32170
mp 54 32158 32171
intro 32172
* 0 193
= 32174 0
imp 49 32175
all 32176
* 0 0
= 32178 0
ind 49
mul0 0
law 32181
mp 32179 32180 32182
* 0 6
= 32184 1
+ 48 0
+ 32007 0
= 32187 1
add0 48
law 32189
subst 32188 48 0 3570 32190
mulS 0 1
law 32192
subst 32185 32186 0 32191 32193
intro 32194
gen 32195
mp 32177 32183 32196
mp 50 32173 32197
intro 32198
= 113 25
imp 32200 24732
= 128 8
imp 32202 1365
all 32203
spec 40 17 3570
spec 32204 5 32205
spec 32201 1 32206
= 135 1
= 31074 1
spec 14 5 28489
subst 32209 13 8 32210 3570
subst 32208 42 8 32211 31110
mp 36 32207 32212
intro 32213
gen 32214
gen 32215
gen 32216
mp 47 32199 32217
intro 32218
+ 17 193
= 32220 31016
imp 32221 37
imp 38 32222
all 32223
= 28463 19001
imp 32225 104
ind 38
subst 31753 19001 1 28496 3570
subst 12350 28463 1 32228 31035
intro 32229
mp 32226 32227 32230
= 23083 9
inj 25 8
law 32233
+ 112 6
= 32235 1
subst 32236 31016 9 31989 3570
= 1 32235
addS 17 1
law 32239
refl 32220
law 32241
subst 32238 32220 23083 32240 32242
subst 31072 32220 9 32237 32243
mp 32232 32234 32244
mp 36 3570 32245
intro 32246
intro 32247
gen 32248
mp 32224 32231 32249
gen 32250
gen 32251
mp 41 32219 32252
intro 32253
+ 112 18
= 32255 1
+ 16313 5
= 32257 1
+ 25903 1
+ 17 112
+ 32260 1
= 32261 26608
spec 25851 17 25852
spec 32262 1 32263
= 32257 13
spec 23742 5 23743
refl 19
law 32267
subst 32265 18 25903 32266 32268
subst 32258 32259 31 32264 32269
= 1 32257
+ 16313 1
= 32272 26607
spec 26632 5 26633
spec 32273 1 32274
subst 32271 19 20 32275 32268
subst 32256 19 31 32270 32276
gen 32277
gen 32278
gen 32279
mp 35 32254 32280
intro 32281
+ 17 13
+ 135 17
= 1 32284
spec 26632 1 26633
spec 25850 5 32286
refl 26
law 32288
subst 32285 26 32283 32287 32289
= 32255 113
refl 20
law 32292
subst 32291 8 13 26121 32293
subst 32256 32283 26 32290 32294
subst 32258 20 26 32295 32275
gen 32296
gen 32297
gen 32298
mp 30 32282 32299
intro 32300
+ 18 193
+ 17 31016
= 32302 32303
imp 21 32304
all 32305
+ 8 0
+ 5 19001
= 32307 32308
ind 21
+ 18 0
= 32311 1
= 18 25
= 1 28463
refl 19001
law 32315
subst 32314 19001 1 28496 32316
refl 8
law 32318
subst 32313 1 19001 32317 32319
add0 8
law 32321
subst 32312 8 32308 32320 32322
mp 32309 32310 32323
+ 16313 6
= 32325 1
s 19
s 32257
= 32328 1
s 20
s 32255
= 32331 1
+ 17 9
+ 112 10048
= 32334 113
= 1 31030
subst 32336 31016 9 31989 31046
refl 32333
law 32338
subst 32335 9 31016 32337 32339
= 1 32334
addS 17 8
law 32342
subst 32341 32333 32330 32343 32339
subst 32332 32333 32303 32340 32344
= 32328 193
refl 32327
law 32347
subst 32346 19 20 3570 32348
subst 32329 32330 32303 32345 32349
addS 18 1
law 32351
subst 32326 32327 32303 32350 32352
intro 32353
gen 32354
mp 32306 32324 32355
gen 32356
gen 32357
mp 24 32301 32358
intro 32359
= 31016 28434
imp 14 32361
all 32362
= 19001 2
ind 14
+ 0 5
= 1 32366
refl 2
law 32368
subst 32367 2 1 31772 32369
subst 31751 1 2 32370 28496
mp 32364 32365 32371
= 10048 1
s 13
= 1 28437
spec 11 1 3570
spec 10 5 32376
subst 32375 28434 32374 32377 28508
= 10048 193
refl 9
law 32380
subst 32379 8 13 3570 32381
subst 32373 32374 28434 32378 32382
subst 31031 9 28434 32383 31989
intro 32384
gen 32385
mp 32363 32372 32386
gen 32387
mp 16 32360 32388
intro 32389
+ 6 193
s 31016
= 32391 32392
imp 10 32393
all 32394
+ 193 0
= 32396 28493
ind 10
+ 6 0
= 32399 1
subst 1384 1 19001 32317 30992
add0 193
law 32402
subst 32400 193 28493 32401 32403
mp 32397 32398 32404
+ 168 6
= 32406 1
s 7
s 28440
= 32409 1
s 9
s 10048
= 32412 193
refl 32411
law 32414
subst 32413 9 31016 32337 32415
= 32409 193
refl 32408
law 32418
subst 32417 7 9 3570 32419
subst 32410 32411 32392 32416 32420
addS 6 1
law 32422
subst 32407 32408 32392 32421 32423
intro 32424
gen 32425
mp 32395 32405 32426
gen 32427
mp 12 32390 32428
intro 32429
+ 0 193
= 32431 193
imp 3 32432
all 32433
+ 0 0
= 32435 0
ind 3
add0 0
law 32438
mp 32436 32437 32439
+ 0 6
= 32441 1
s 2
s 32366
= 32444 193
refl 32443
law 32446
subst 32445 2 1 3570 32447
addS 0 1
law 32449
subst 32442 32443 193 32448 32450
intro 32451
gen 32452
mp 32434 32440 32453
mp 4 32430 32454"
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
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part13.rest 1 result14 bodyOk)))))))))))))))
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
