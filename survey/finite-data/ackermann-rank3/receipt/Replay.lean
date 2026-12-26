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
* 15 57
s 793
= 111 794
imp 795 7
all 796
imp 797 7
* 2 794
+ 799 15
= 37 800
imp 801 7
all 802
imp 803 7
imp 804 7
imp 798 805
imp 806 7
= 39 20
imp 808 7
all 809
imp 810 7
* 38 11
s 812
= 59 813
imp 814 7
all 815
imp 816 7
* 2 813
+ 818 57
= 0 819
imp 820 7
all 821
imp 822 7
imp 823 7
imp 817 824
imp 825 7
* 57 27
s 827
+ 828 2
s 38
* 830 11
s 831
= 829 832
imp 833 7
all 834
imp 835 7
* 2 832
+ 837 827
= 0 838
imp 839 7
all 840
imp 841 7
imp 842 7
imp 836 843
imp 844 7
imp 826 845
imp 811 846
all 847
all 848
* 1 57
s 850
= 13 851
imp 852 7
all 853
imp 854 7
* 2 851
+ 856 11
= 37 857
imp 858 7
all 859
imp 860 7
imp 861 7
imp 855 862
imp 863 7
imp 864 7
imp 849 865
imp 866 7
imp 867 7
imp 807 868
imp 869 7
imp 870 7
all 871
imp 872 7
imp 873 7
all 874
imp 875 7
imp 876 7
all 877
imp 878 7
all 879
all 880
s 17
+ 882 2
= 883 300
imp 884 7
all 885
imp 886 7
+ 305 17
= 11 888
imp 889 7
all 890
imp 891 7
imp 892 7
imp 887 893
imp 894 7
imp 895 508
imp 896 7
imp 897 7
imp 297 898
imp 899 7
imp 900 7
all 901
imp 902 7
imp 903 7
all 904
imp 905 7
imp 906 7
all 907
imp 908 7
+ 27 17
= 39 910
imp 911 7
all 912
imp 913 7
* 57 16
s 915
+ 916 2
= 917 832
imp 918 7
all 919
imp 920 7
+ 837 915
= 0 922
imp 923 7
all 924
imp 925 7
imp 926 7
imp 921 927
imp 928 7
imp 826 929
imp 914 930
all 931
all 932
+ 4 17
s 934
* 935 57
s 936
= 13 937
imp 938 7
all 939
imp 940 7
* 2 937
+ 942 11
= 37 943
imp 944 7
all 945
imp 946 7
imp 947 7
imp 941 948
imp 949 7
imp 950 7
imp 933 951
imp 952 7
imp 953 7
imp 807 954
imp 955 7
imp 956 7
all 957
imp 958 7
imp 959 7
all 960
imp 961 7
+ 57 17
= 963 2
imp 962 964
imp 909 965
all 966
all 967
all 968
imp 969 7
imp 881 970
imp 971 7
imp 972 7
imp 792 973
imp 974 7"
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
* 168 739
s 1135
= 7 1136
imp 1137 89
all 1138
imp 1139 89
v n10
* 1 1136
+ 1142 5
= 1141 1143
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
imp 1140 1148
imp 1149 89
imp 1150 264
imp 683 1151
all 1152
all 1153
+ 512 17
s 1155
* 1156 112
s 1157
= 7 1158
imp 1159 89
all 1160
imp 1161 89
* 1 1158
+ 1163 5
= 127 1164
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
imp 1162 1169
imp 1170 89
imp 699 1171
imp 511 1172
all 1173
all 1174
imp 1175 89
imp 1154 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
all 1184
all 1185
all 1186
all 1187
all 1188
all 1189
s 792
* 1191 519
= 169 1192
imp 1193 89
all 1194
imp 1195 89
* 168 1141
s 1197
= 7 1198
imp 1199 89
all 1200
imp 1201 89
v n11
* 1 1198
+ 1204 5
= 1203 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
imp 1202 1210
imp 1211 89
imp 1212 748
imp 1196 1213
all 1214
all 1215
= 562 364
imp 1217 89
all 1218
imp 1219 89
* 1191 127
s 1221
* 1222 690
s 1223
= 665 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 112
= 739 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
+ 1221 51
s 1238
* 1239 690
s 1240
= 169 1241
imp 1242 89
all 1243
imp 1244 89
* 1 1241
+ 1246 17
= 739 1247
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
imp 1245 1252
imp 1253 89
+ 1221 792
s 1255
* 1256 690
s 1257
= 7 1258
imp 1259 89
all 1260
imp 1261 89
* 1 1258
+ 1263 5
= 739 1264
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
imp 1262 1269
imp 1270 89
imp 1271 89
imp 1254 1272
imp 1273 89
imp 1274 89
imp 1237 1275
imp 1276 89
* 1222 512
s 1278
= 665 1279
imp 1280 89
all 1281
imp 1282 89
* 1 1279
+ 1284 112
= 519 1285
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
imp 1283 1290
imp 1291 89
* 1239 512
s 1293
= 169 1294
imp 1295 89
all 1296
imp 1297 89
* 1 1294
+ 1299 17
= 519 1300
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
imp 1298 1305
imp 1306 89
* 1256 512
s 1308
= 7 1309
imp 1310 89
all 1311
imp 1312 89
* 1 1309
+ 1314 5
= 519 1315
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
imp 1313 1320
imp 1321 89
imp 1322 89
imp 1307 1323
imp 1324 89
imp 1325 89
imp 1292 1326
imp 1327 89
imp 1277 1328
imp 1220 1329
imp 1216 1330
all 1331
all 1332
all 1333
all 1334
all 1335
all 1336
all 1337
all 1338
all 1339
imp 1328 1277
imp 1220 1341
imp 1216 1342
all 1343
all 1344
all 1345
all 1346
all 1347
all 1348
all 1349
all 1350
all 1351
* 1191 690
= 169 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 1151
all 1358
all 1359
+ 563 1
* 1191 512
s 1362
* 1363 5
s 1364
= 1361 1365
imp 1366 89
all 1367
imp 1368 89
* 1 1365
+ 1370 364
= 17 1371
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
imp 1369 1376
imp 1377 89
+ 1362 51
s 1379
* 1380 5
s 1381
= 562 1382
imp 1383 89
all 1384
imp 1385 89
* 1 1382
+ 1387 127
= 17 1388
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
imp 1386 1393
imp 1394 89
+ 1362 792
s 1396
* 1397 5
s 1398
= 665 1399
imp 1400 89
all 1401
imp 1402 89
* 1 1399
+ 1404 112
= 17 1405
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
imp 1403 1410
imp 1411 89
imp 1412 89
imp 1395 1413
imp 1414 89
imp 1415 89
imp 1378 1416
imp 1417 89
imp 1418 89
imp 1360 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
all 1427
all 1428
all 1429
all 1430
all 1431
all 1432
* 168 1203
s 1434
= 7 1435
imp 1436 89
all 1437
imp 1438 89
v n12
* 1 1435
+ 1441 5
= 1440 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1439 1447
imp 1448 89
+ 1353 17
s 1450
* 1451 739
s 1452
= 7 1453
imp 1454 89
all 1455
imp 1456 89
* 1 1453
+ 1458 5
= 1141 1459
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1457 1464
imp 1465 89
imp 1449 1466
imp 1196 1467
all 1468
all 1469
* 1222 739
s 1471
= 665 1472
imp 1473 89
all 1474
imp 1475 89
* 1 1472
+ 1477 112
= 1141 1478
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
imp 1476 1483
imp 1484 89
* 1239 739
s 1486
= 169 1487
imp 1488 89
all 1489
imp 1490 89
* 1 1487
+ 1492 17
= 1141 1493
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1491 1498
imp 1499 89
* 1256 739
s 1501
= 7 1502
imp 1503 89
all 1504
imp 1505 89
* 1 1502
+ 1507 5
= 1141 1508
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
imp 1506 1513
imp 1514 89
imp 1515 89
imp 1500 1516
imp 1517 89
imp 1518 89
imp 1485 1519
imp 1520 89
+ 512 127
* 1191 1522
s 1523
* 1524 519
s 1525
= 665 1526
imp 1527 89
all 1528
imp 1529 89
* 1 1526
+ 1531 112
= 690 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 1530 1537
imp 1538 89
+ 1523 51
s 1540
* 1541 519
s 1542
= 169 1543
imp 1544 89
all 1545
imp 1546 89
* 1 1543
+ 1548 17
= 690 1549
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
imp 1547 1554
imp 1555 89
+ 1523 792
s 1557
* 1558 519
s 1559
= 7 1560
imp 1561 89
all 1562
imp 1563 89
* 1 1560
+ 1565 5
= 690 1566
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
imp 1564 1571
imp 1572 89
imp 1573 89
imp 1556 1574
imp 1575 89
imp 1576 89
imp 1539 1577
imp 1578 89
imp 1521 1579
imp 1220 1580
imp 1470 1581
all 1582
all 1583
all 1584
all 1585
all 1586
all 1587
all 1588
all 1589
all 1590
all 1591
imp 1579 1521
imp 1220 1593
imp 1470 1594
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
+ 864 1
s 1192
* 1607 690
s 1608
= 1606 1609
imp 1610 89
all 1611
imp 1612 89
* 1 1609
+ 1614 512
= 739 1615
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
imp 1613 1620
imp 1621 89
+ 1192 51
s 1623
* 1624 690
s 1625
= 1361 1626
imp 1627 89
all 1628
imp 1629 89
* 1 1626
+ 1631 364
= 739 1632
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
imp 1630 1637
imp 1638 89
+ 1192 792
s 1640
* 1641 690
s 1642
= 562 1643
imp 1644 89
all 1645
imp 1646 89
* 1 1643
+ 1648 127
= 739 1649
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
imp 1647 1654
imp 1655 89
imp 1656 89
imp 1639 1657
imp 1658 89
imp 1659 89
imp 1622 1660
imp 1661 89
= 665 1609
imp 1663 89
all 1664
imp 1665 89
+ 1614 112
= 739 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1666 1672
imp 1673 89
= 169 1626
imp 1675 89
all 1676
imp 1677 89
+ 1631 17
= 739 1679
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
imp 1678 1684
imp 1685 89
= 7 1643
imp 1687 89
all 1688
imp 1689 89
+ 1648 5
= 739 1691
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
imp 1690 1696
imp 1697 89
imp 1698 89
imp 1686 1699
imp 1700 89
imp 1701 89
imp 1674 1702
imp 1703 89
= 364 17
= 127 5
= 112 1
imp 1707 89
imp 1706 1708
imp 1709 89
imp 1710 89
imp 1705 1711
imp 1712 89
imp 1704 1713
imp 1662 1714
all 1715
all 1716
all 1717
all 1718
all 1719
all 1720
all 1721
all 1722
all 1723
= 6 193
imp 1725 104
all 1726
all 1727
= 128 364
imp 1729 89
all 1730
imp 1731 89
= 7 364
imp 1733 89
all 1734
imp 1735 89
* 1191 5
s 1737
* 1738 739
s 1739
= 562 1740
imp 1741 89
all 1742
imp 1743 89
* 1 1740
+ 1745 127
= 1141 1746
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 1744 1751
imp 1752 89
+ 1737 51
s 1754
* 1755 739
s 1756
= 665 1757
imp 1758 89
all 1759
imp 1760 89
* 1 1757
+ 1762 112
= 1141 1763
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
imp 1761 1768
imp 1769 89
+ 1737 792
s 1771
* 1772 739
s 1773
= 169 1774
imp 1775 89
all 1776
imp 1777 89
* 1 1774
+ 1779 17
= 1141 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 1778 1785
imp 1786 89
imp 1787 89
imp 1770 1788
imp 1789 89
imp 1790 89
imp 1753 1791
imp 1792 89
imp 1793 89
imp 1736 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
* 1738 519
s 1800
= 562 1801
imp 1802 89
all 1803
imp 1804 89
* 1 1801
+ 1806 127
= 690 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1805 1812
imp 1813 89
* 1755 519
s 1815
= 665 1816
imp 1817 89
all 1818
imp 1819 89
* 1 1816
+ 1821 112
= 690 1822
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
imp 1820 1827
imp 1828 89
* 1772 519
s 1830
= 169 1831
imp 1832 89
all 1833
imp 1834 89
* 1 1831
+ 1836 17
= 690 1837
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
imp 1835 1842
imp 1843 89
imp 1844 89
imp 1829 1845
imp 1846 89
imp 1847 89
imp 1814 1848
imp 1849 89
imp 1850 89
imp 1736 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1799 1856
imp 1732 1857
imp 1216 1858
all 1859
all 1860
all 1861
all 1862
all 1863
all 1864
all 1865
all 1866
all 1867
* 1738 1141
s 1869
= 562 1870
imp 1871 89
all 1872
imp 1873 89
* 1 1870
+ 1875 127
= 1203 1876
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
imp 1874 1881
imp 1882 89
* 1755 1141
s 1884
= 665 1885
imp 1886 89
all 1887
imp 1888 89
* 1 1885
+ 1890 112
= 1203 1891
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
imp 1889 1896
imp 1897 89
* 1772 1141
s 1899
= 169 1900
imp 1901 89
all 1902
imp 1903 89
* 1 1900
+ 1905 17
= 1203 1906
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1904 1911
imp 1912 89
imp 1913 89
imp 1898 1914
imp 1915 89
imp 1916 89
imp 1883 1917
imp 1918 89
imp 1919 89
imp 1736 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
+ 519 364
= 7 1926
imp 1927 89
all 1928
imp 1929 89
* 1738 690
s 1931
= 562 1932
imp 1933 89
all 1934
imp 1935 89
* 1 1932
+ 1937 127
= 739 1938
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
imp 1936 1943
imp 1944 89
* 1755 690
s 1946
= 665 1947
imp 1948 89
all 1949
imp 1950 89
* 1 1947
+ 1952 112
= 739 1953
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
imp 1951 1958
imp 1959 89
* 1772 690
s 1961
= 169 1962
imp 1963 89
all 1964
imp 1965 89
* 1 1962
+ 1967 17
= 739 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 1966 1973
imp 1974 89
imp 1975 89
imp 1960 1976
imp 1977 89
imp 1978 89
imp 1945 1979
imp 1980 89
imp 1981 89
imp 1930 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1925 1987
imp 1732 1988
imp 1470 1989
all 1990
all 1991
all 1992
all 1993
all 1994
all 1995
all 1996
all 1997
all 1998
all 1999
= 17 0
= 1 6
imp 2001 2002
= 112 193
= 7 512
imp 2005 89
all 2006
imp 2007 89
= 169 1870
imp 2009 89
all 2010
imp 2011 89
+ 1875 17
= 1203 2013
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 2012 2018
imp 2019 89
= 793 1885
imp 2021 89
all 2022
imp 2023 89
+ 1890 51
= 1203 2025
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
imp 2024 2030
imp 2031 89
= 665 1900
imp 2033 89
all 2034
imp 2035 89
+ 1905 112
= 1203 2037
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
imp 2036 2042
imp 2043 89
imp 2044 89
imp 2032 2045
imp 2046 89
imp 2047 89
imp 2020 2048
imp 2049 89
imp 2050 89
imp 2008 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2001 2056
imp 2004 2057
all 2058
= 127 6
= 7 690
imp 2061 89
all 2062
imp 2063 89
+ 1091 1
* 1738 1440
s 2066
= 2065 2067
imp 2068 89
all 2069
imp 2070 89
v n13
* 1 2067
+ 2073 519
= 2072 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2071 2079
imp 2080 89
* 1755 1440
s 2082
= 665 2083
imp 2084 89
all 2085
imp 2086 89
* 1 2083
+ 2088 112
= 2072 2089
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
imp 2087 2094
imp 2095 89
* 1772 1440
s 2097
= 169 2098
imp 2099 89
all 2100
imp 2101 89
* 1 2098
+ 2103 17
= 2072 2104
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 2102 2109
imp 2110 89
imp 2111 89
imp 2096 2112
imp 2113 89
imp 2114 89
imp 2081 2115
imp 2116 89
imp 2117 89
imp 2064 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
= 562 2067
imp 2124 89
all 2125
imp 2126 89
+ 2073 127
= 2072 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
imp 2127 2133
imp 2134 89
= 169 2083
imp 2136 89
all 2137
imp 2138 89
+ 2088 17
= 2072 2140
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
imp 2139 2145
imp 2146 89
= 1361 2098
imp 2148 89
all 2149
imp 2150 89
+ 2103 364
= 2072 2152
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2151 2157
imp 2158 89
imp 2159 89
imp 2147 2160
imp 2161 89
imp 2162 89
imp 2135 2163
imp 2164 89
imp 2165 89
imp 2064 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 2123 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2004 2177
imp 2060 2178
all 2179
all 2180
imp 2181 89
imp 2059 2182
imp 2183 89
imp 2184 89
imp 2003 2185
imp 2186 89
= 169 1932
imp 2188 89
all 2189
imp 2190 89
+ 1937 17
= 739 2192
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
imp 2191 2197
imp 2198 89
= 793 1947
imp 2200 89
all 2201
imp 2202 89
+ 1952 51
= 739 2204
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 2203 2209
imp 2210 89
= 665 1962
imp 2212 89
all 2213
imp 2214 89
+ 1967 112
= 739 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
imp 2215 2221
imp 2222 89
imp 2223 89
imp 2211 2224
imp 2225 89
imp 2226 89
imp 2199 2227
imp 2228 89
imp 2229 89
imp 2008 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2001 2235
imp 2004 2236
all 2237
= 2065 1870
imp 2239 89
all 2240
imp 2241 89
+ 1875 519
= 1203 2243
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 2242 2248
imp 2249 89
imp 2250 1917
imp 2251 89
imp 2252 89
imp 2064 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
= 169 1885
imp 2259 89
all 2260
imp 2261 89
+ 1890 17
= 1203 2263
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 2262 2268
imp 2269 89
= 1361 1900
imp 2271 89
all 2272
imp 2273 89
+ 1905 364
= 1203 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 2274 2280
imp 2281 89
imp 2282 89
imp 2270 2283
imp 2284 89
imp 2285 89
imp 1883 2286
imp 2287 89
imp 2288 89
imp 2064 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
imp 2258 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2004 2300
imp 2060 2301
all 2302
all 2303
imp 2304 89
imp 2238 2305
imp 2306 89
imp 2307 89
imp 2003 2308
imp 2309 89
imp 2187 2310
imp 1732 2311
imp 1216 2312
all 2313
all 2314
all 2315
all 2316
all 2317
all 2318
all 2319
all 2320
all 2321
* 1738 1203
s 2323
= 169 2324
imp 2325 89
all 2326
imp 2327 89
* 1 2324
+ 2329 17
= 1440 2330
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
imp 2328 2335
imp 2336 89
* 1755 1203
s 2338
= 793 2339
imp 2340 89
all 2341
imp 2342 89
* 1 2339
+ 2344 51
= 1440 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
imp 2343 2350
imp 2351 89
* 1772 1203
s 2353
= 665 2354
imp 2355 89
all 2356
imp 2357 89
* 1 2354
+ 2359 112
= 1440 2360
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 2358 2365
imp 2366 89
imp 2367 89
imp 2352 2368
imp 2369 89
imp 2370 89
imp 2337 2371
imp 2372 89
imp 2373 89
imp 2008 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2001 2379
imp 2004 2380
all 2381
* 1738 2072
s 2383
= 2065 2384
imp 2385 89
all 2386
imp 2387 89
v n14
* 1 2384
+ 2390 519
= 2389 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
imp 2388 2396
imp 2397 89
* 1755 2072
s 2399
= 665 2400
imp 2401 89
all 2402
imp 2403 89
* 1 2400
+ 2405 112
= 2389 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 2404 2411
imp 2412 89
* 1772 2072
s 2414
= 169 2415
imp 2416 89
all 2417
imp 2418 89
* 1 2415
+ 2420 17
= 2389 2421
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
imp 2434 89
imp 2064 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
= 562 2384
imp 2441 89
all 2442
imp 2443 89
+ 2390 127
= 2389 2445
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
imp 2444 2450
imp 2451 89
= 169 2400
imp 2453 89
all 2454
imp 2455 89
+ 2405 17
= 2389 2457
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 2456 2462
imp 2463 89
= 1361 2415
imp 2465 89
all 2466
imp 2467 89
+ 2420 364
= 2389 2469
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
imp 2468 2474
imp 2475 89
imp 2476 89
imp 2464 2477
imp 2478 89
imp 2479 89
imp 2452 2480
imp 2481 89
imp 2482 89
imp 2064 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 2440 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2004 2494
imp 2060 2495
all 2496
all 2497
imp 2498 89
imp 2382 2499
imp 2500 89
imp 2501 89
imp 2003 2502
imp 2503 89
+ 690 512
= 7 2505
imp 2506 89
all 2507
imp 2508 89
= 169 1740
imp 2510 89
all 2511
imp 2512 89
+ 1745 17
= 1141 2514
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
imp 2513 2519
imp 2520 89
= 793 1757
imp 2522 89
all 2523
imp 2524 89
+ 1762 51
= 1141 2526
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
imp 2525 2531
imp 2532 89
= 665 1774
imp 2534 89
all 2535
imp 2536 89
+ 1779 112
= 1141 2538
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
imp 2537 2543
imp 2544 89
imp 2545 89
imp 2533 2546
imp 2547 89
imp 2548 89
imp 2521 2549
imp 2550 89
imp 2551 89
imp 2509 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2001 2557
imp 2004 2558
all 2559
+ 1141 690
= 7 2561
imp 2562 89
all 2563
imp 2564 89
= 2065 2324
imp 2566 89
all 2567
imp 2568 89
+ 2329 519
= 1440 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
imp 2569 2575
imp 2576 89
= 665 2339
imp 2578 89
all 2579
imp 2580 89
+ 2344 112
= 1440 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2581 2587
imp 2588 89
= 169 2354
imp 2590 89
all 2591
imp 2592 89
+ 2359 17
= 1440 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 2593 2599
imp 2600 89
imp 2601 89
imp 2589 2602
imp 2603 89
imp 2604 89
imp 2577 2605
imp 2606 89
imp 2607 89
imp 2565 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
= 562 2324
imp 2614 89
all 2615
imp 2616 89
+ 2329 127
= 1440 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2617 2623
imp 2624 89
= 169 2339
imp 2626 89
all 2627
imp 2628 89
+ 2344 17
= 1440 2630
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 2629 2635
imp 2636 89
= 1361 2354
imp 2638 89
all 2639
imp 2640 89
+ 2359 364
= 1440 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2641 2647
imp 2648 89
imp 2649 89
imp 2637 2650
imp 2651 89
imp 2652 89
imp 2625 2653
imp 2654 89
imp 2655 89
imp 2565 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
imp 2613 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2004 2667
imp 2060 2668
all 2669
all 2670
imp 2671 89
imp 2560 2672
imp 2673 89
imp 2674 89
imp 2003 2675
imp 2676 89
imp 2504 2677
imp 1732 2678
imp 1470 2679
all 2680
all 2681
all 2682
all 2683
all 2684
all 2685
all 2686
all 2687
all 2688
all 2689
* 1191 112
= 169 2691
imp 2692 89
all 2693
imp 2694 89
imp 528 763
imp 2695 2696
all 2697
all 2698
imp 1277 2187
imp 1220 2700
all 2701
all 2702
all 2703
all 2704
imp 1328 2310
imp 1220 2706
all 2707
all 2708
all 2709
all 2710
imp 2705 2711
imp 2699 2712
all 2713
all 2714
all 2715
all 2716
all 2717
= 169 1221
imp 2719 89
all 2720
imp 2721 89
= 7 381
imp 2723 89
all 2724
imp 2725 89
* 1 381
+ 2727 5
= 512 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2726 2733
imp 2734 89
imp 1150 2735
imp 2722 2736
all 2737
all 2738
+ 1221 17
s 2740
* 2741 364
s 2742
= 7 2743
imp 2744 89
all 2745
imp 2746 89
* 1 2743
+ 2748 5
= 512 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
imp 2747 2754
imp 2755 89
imp 699 2756
imp 2695 2757
all 2758
all 2759
= 562 512
imp 2761 89
all 2762
imp 2763 89
* 1222 1203
s 2765
= 665 2766
imp 2767 89
all 2768
imp 2769 89
* 1 2766
+ 2771 112
= 1440 2772
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
imp 2770 2777
imp 2778 89
* 1239 1203
s 2780
= 169 2781
imp 2782 89
all 2783
imp 2784 89
* 1 2781
+ 2786 17
= 1440 2787
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
imp 2785 2792
imp 2793 89
* 1256 1203
s 2795
= 7 2796
imp 2797 89
all 2798
imp 2799 89
* 1 2796
+ 2801 5
= 1440 2802
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 2800 2807
imp 2808 89
imp 2809 89
imp 2794 2810
imp 2811 89
imp 2812 89
imp 2779 2813
imp 2814 89
= 169 2384
imp 2816 89
all 2817
imp 2818 89
+ 2390 17
= 2389 2820
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
imp 2819 2825
imp 2826 89
= 793 2400
imp 2828 89
all 2829
imp 2830 89
+ 2405 51
= 2389 2832
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
imp 2831 2837
imp 2838 89
= 665 2415
imp 2840 89
all 2841
imp 2842 89
+ 2420 112
= 2389 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
imp 2843 2849
imp 2850 89
imp 2851 89
imp 2839 2852
imp 2853 89
imp 2854 89
imp 2827 2855
imp 2856 89
imp 2857 89
imp 2008 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2001 2863
imp 2004 2864
all 2865
v n15
* 1738 2867
s 2868
= 2065 2869
imp 2870 89
all 2871
imp 2872 89
v n16
* 1 2869
+ 2875 519
= 2874 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
imp 2873 2881
imp 2882 89
* 1755 2867
s 2884
= 665 2885
imp 2886 89
all 2887
imp 2888 89
* 1 2885
+ 2890 112
= 2874 2891
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
imp 2889 2896
imp 2897 89
* 1772 2867
s 2899
= 169 2900
imp 2901 89
all 2902
imp 2903 89
* 1 2900
+ 2905 17
= 2874 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 2904 2911
imp 2912 89
imp 2913 89
imp 2898 2914
imp 2915 89
imp 2916 89
imp 2883 2917
imp 2918 89
imp 2919 89
imp 2064 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
= 562 2869
imp 2926 89
all 2927
imp 2928 89
+ 2875 127
= 2874 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2929 2935
imp 2936 89
= 169 2885
imp 2938 89
all 2939
imp 2940 89
+ 2890 17
= 2874 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 2941 2947
imp 2948 89
= 1361 2900
imp 2950 89
all 2951
imp 2952 89
+ 2905 364
= 2874 2954
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 2953 2959
imp 2960 89
imp 2961 89
imp 2949 2962
imp 2963 89
imp 2964 89
imp 2937 2965
imp 2966 89
imp 2967 89
imp 2064 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2925 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2004 2979
imp 2060 2980
all 2981
all 2982
imp 2983 89
imp 2866 2984
imp 2985 89
imp 2986 89
imp 2003 2987
imp 2988 89
imp 2815 2989
imp 2764 2990
all 2991
all 2992
all 2993
all 2994
imp 1521 2504
imp 1220 2996
all 2997
all 2998
all 2999
all 3000
+ 512 364
= 562 3002
imp 3003 89
all 3004
imp 3005 89
* 1222 519
s 3007
= 665 3008
imp 3009 89
all 3010
imp 3011 89
* 1 3008
+ 3013 112
= 690 3014
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
imp 3012 3019
imp 3020 89
* 1239 519
s 3022
= 169 3023
imp 3024 89
all 3025
imp 3026 89
* 1 3023
+ 3028 17
= 690 3029
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 3027 3034
imp 3035 89
* 1256 519
s 3037
= 7 3038
imp 3039 89
all 3040
imp 3041 89
* 1 3038
+ 3043 5
= 690 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 3042 3049
imp 3050 89
imp 3051 89
imp 3036 3052
imp 3053 89
imp 3054 89
imp 3021 3055
imp 3056 89
imp 2008 2552
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 2001 3062
imp 2004 3063
all 3064
imp 2064 2608
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 2064 2656
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 3070 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 2004 3081
imp 2060 3082
all 3083
all 3084
imp 3085 89
imp 3065 3086
imp 3087 89
imp 3088 89
imp 2003 3089
imp 3090 89
imp 3057 3091
imp 3006 3092
all 3093
all 3094
all 3095
all 3096
imp 3001 3097
imp 2995 3098
imp 2760 3099
imp 2739 3100
all 3101
all 3102
all 3103
all 3104
all 3105
all 3106
all 3107
all 3108
= 169 1362
imp 3110 89
all 3111
imp 3112 89
imp 1150 699
imp 3113 3114
all 3115
all 3116
= 562 690
imp 3118 89
all 3119
imp 3120 89
imp 3121 2990
all 3122
all 3123
all 3124
all 3125
* 1222 364
s 3127
= 665 3128
imp 3129 89
all 3130
imp 3131 89
* 1 3128
+ 3133 112
= 512 3134
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 3132 3139
imp 3140 89
* 1239 364
s 3142
= 169 3143
imp 3144 89
all 3145
imp 3146 89
* 1 3143
+ 3148 17
= 512 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
imp 3147 3154
imp 3155 89
* 1256 364
s 3157
= 7 3158
imp 3159 89
all 3160
imp 3161 89
* 1 3158
+ 3163 5
= 512 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3162 3169
imp 3170 89
imp 3171 89
imp 3156 3172
imp 3173 89
imp 3174 89
imp 3141 3175
imp 3176 89
= 169 1801
imp 3178 89
all 3179
imp 3180 89
+ 1806 17
= 690 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3181 3187
imp 3188 89
= 793 1816
imp 3190 89
all 3191
imp 3192 89
+ 1821 51
= 690 3194
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
imp 3193 3199
imp 3200 89
= 665 1831
imp 3202 89
all 3203
imp 3204 89
+ 1836 112
= 690 3206
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 3205 3211
imp 3212 89
imp 3213 89
imp 3201 3214
imp 3215 89
imp 3216 89
imp 3189 3217
imp 3218 89
imp 3219 89
imp 2008 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 2001 3225
imp 2004 3226
all 3227
= 2065 1740
imp 3229 89
all 3230
imp 3231 89
+ 1745 519
= 1141 3233
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
imp 3232 3238
imp 3239 89
imp 3240 1791
imp 3241 89
imp 3242 89
imp 2064 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
= 169 1757
imp 3249 89
all 3250
imp 3251 89
+ 1762 17
= 1141 3253
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
imp 3252 3258
imp 3259 89
= 1361 1774
imp 3261 89
all 3262
imp 3263 89
+ 1779 364
= 1141 3265
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
imp 3264 3270
imp 3271 89
imp 3272 89
imp 3260 3273
imp 3274 89
imp 3275 89
imp 1753 3276
imp 3277 89
imp 3278 89
imp 2064 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
imp 3248 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 2004 3290
imp 2060 3291
all 3292
all 3293
imp 3294 89
imp 3228 3295
imp 3296 89
imp 3297 89
imp 2003 3298
imp 3299 89
s 690
= 562 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 2996
all 3306
all 3307
all 3308
all 3309
imp 3300 3310
imp 3177 3311
imp 3126 3312
imp 3117 3313
all 3314
all 3315
all 3316
all 3317
all 3318
all 3319
all 3320
all 3321
= 562 739
imp 3323 89
all 3324
imp 3325 89
* 1222 1141
s 3327
= 665 3328
imp 3329 89
all 3330
imp 3331 89
* 1 3328
+ 3333 112
= 1203 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
imp 3332 3339
imp 3340 89
* 1239 1141
s 3342
= 169 3343
imp 3344 89
all 3345
imp 3346 89
* 1 3343
+ 3348 17
= 1203 3349
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
imp 3347 3354
imp 3355 89
* 1256 1141
s 3357
= 7 3358
imp 3359 89
all 3360
imp 3361 89
* 1 3358
+ 3363 5
= 1203 3364
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
imp 3362 3369
imp 3370 89
imp 3371 89
imp 3356 3372
imp 3373 89
imp 3374 89
imp 3341 3375
imp 3376 89
= 169 2067
imp 3378 89
all 3379
imp 3380 89
+ 2073 17
= 2072 3382
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
imp 3381 3387
imp 3388 89
= 793 2083
imp 3390 89
all 3391
imp 3392 89
+ 2088 51
= 2072 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 3393 3399
imp 3400 89
= 665 2098
imp 3402 89
all 3403
imp 3404 89
+ 2103 112
= 2072 3406
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
imp 3405 3411
imp 3412 89
imp 3413 89
imp 3401 3414
imp 3415 89
imp 3416 89
imp 3389 3417
imp 3418 89
imp 3419 89
imp 2008 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 2001 3425
imp 2004 3426
all 3427
* 1738 2389
s 3429
= 2065 3430
imp 3431 89
all 3432
imp 3433 89
* 1 3430
+ 3435 519
= 2867 3436
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
imp 3434 3441
imp 3442 89
* 1755 2389
s 3444
= 665 3445
imp 3446 89
all 3447
imp 3448 89
* 1 3445
+ 3450 112
= 2867 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 3449 3456
imp 3457 89
* 1772 2389
s 3459
= 169 3460
imp 3461 89
all 3462
imp 3463 89
* 1 3460
+ 3465 17
= 2867 3466
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
imp 3464 3471
imp 3472 89
imp 3473 89
imp 3458 3474
imp 3475 89
imp 3476 89
imp 3443 3477
imp 3478 89
imp 3479 89
imp 2064 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
= 562 3430
imp 3486 89
all 3487
imp 3488 89
+ 3435 127
= 2867 3490
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
imp 3489 3495
imp 3496 89
= 169 3445
imp 3498 89
all 3499
imp 3500 89
+ 3450 17
= 2867 3502
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
imp 3501 3507
imp 3508 89
= 1361 3460
imp 3510 89
all 3511
imp 3512 89
+ 3465 364
= 2867 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3513 3519
imp 3520 89
imp 3521 89
imp 3509 3522
imp 3523 89
imp 3524 89
imp 3497 3525
imp 3526 89
imp 3527 89
imp 2064 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 3485 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 2004 3539
imp 2060 3540
all 3541
all 3542
imp 3543 89
imp 3428 3544
imp 3545 89
imp 3546 89
imp 2003 3547
imp 3548 89
imp 3377 3549
imp 3326 3550
all 3551
all 3552
all 3553
all 3554
imp 567 2706
all 3556
all 3557
all 3558
all 3559
* 1738 17
s 3561
= 1606 3562
imp 3563 89
all 3564
imp 3565 89
* 1 3562
+ 3567 512
= 112 3568
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 3566 3573
imp 3574 89
* 1755 17
s 3576
= 1361 3577
imp 3578 89
all 3579
imp 3580 89
* 1 3577
+ 3582 364
= 112 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3581 3588
imp 3589 89
* 1772 17
s 3591
= 562 3592
imp 3593 89
all 3594
imp 3595 89
* 1 3592
+ 3597 127
= 112 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3596 3603
imp 3604 89
imp 3605 89
imp 3590 3606
imp 3607 89
imp 3608 89
imp 3575 3609
imp 3610 89
imp 3611 89
imp 3560 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 1328 3623
imp 1220 3624
imp 3555 3625
all 3626
all 3627
all 3628
all 3629
all 3630
all 3631
all 3632
= 216 3562
imp 3634 89
all 3635
imp 3636 89
+ 3567 0
= 112 3638
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 3637 3643
imp 3644 89
imp 3645 3609
imp 3646 89
imp 3647 89
imp 3560 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 2002
all 3660
all 3661
+ 1099 1
= 3663 3562
imp 3664 89
all 3665
imp 3666 89
+ 3567 563
= 112 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 3667 3673
imp 3674 89
= 216 3577
imp 3676 89
all 3677
imp 3678 89
+ 3582 0
= 112 3680
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 3679 3685
imp 3686 89
imp 3687 3606
imp 3688 89
imp 3689 89
imp 3675 3690
imp 3691 89
imp 3692 89
imp 3560 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
= 1361 3562
imp 3705 89
all 3706
imp 3707 89
+ 3567 364
= 112 3709
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 3708 3714
imp 3715 89
= 793 3577
imp 3717 89
all 3718
imp 3719 89
+ 3582 51
= 112 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3720 3726
imp 3727 89
imp 3728 3606
imp 3729 89
imp 3730 89
imp 3716 3731
imp 3732 89
imp 3733 89
imp 3560 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3704 3745
all 3746
all 3747
s 864
+ 3749 1
= 3750 3562
imp 3751 89
all 3752
imp 3753 89
+ 3567 864
= 112 3755
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 3754 3760
imp 3761 89
= 3663 3577
imp 3763 89
all 3764
imp 3765 89
+ 3582 563
= 112 3767
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
imp 3766 3772
imp 3773 89
imp 3774 3606
imp 3775 89
imp 3776 89
imp 3762 3777
imp 3778 89
imp 3779 89
imp 3560 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
s 1091
+ 3792 1
= 3793 3562
imp 3794 89
all 3795
imp 3796 89
+ 3567 1091
= 112 3798
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
imp 3797 3803
imp 3804 89
= 1606 3577
imp 3806 89
all 3807
imp 3808 89
+ 3582 512
= 112 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
imp 3809 3815
imp 3816 89
imp 3817 3606
imp 3818 89
imp 3819 89
imp 3805 3820
imp 3821 89
imp 3822 89
imp 3560 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
= 2065 3562
imp 3835 89
all 3836
imp 3837 89
+ 3567 519
= 112 3839
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
imp 3838 3844
imp 3845 89
= 562 3577
imp 3847 89
all 3848
imp 3849 89
+ 3582 127
= 112 3851
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
imp 3850 3856
imp 3857 89
= 1361 3592
imp 3859 89
all 3860
imp 3861 89
+ 3597 364
= 112 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
imp 3862 3868
imp 3869 89
imp 3870 89
imp 3858 3871
imp 3872 89
imp 3873 89
imp 3846 3874
imp 3875 89
imp 3876 89
imp 3560 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
imp 3834 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3791 3894
all 3895
all 3896
all 3897
= 562 0
imp 3899 89
all 3900
imp 3901 89
imp 3177 3300
imp 3902 3903
all 3904
all 3905
all 3906
all 3907
all 3908
all 3909
+ 888 1
= 3911 3592
imp 3912 89
all 3913
imp 3914 89
+ 3597 561
= 112 3916
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
imp 3915 3921
imp 3922 89
imp 3923 89
imp 3858 3924
imp 3925 89
imp 3926 89
imp 3645 3927
imp 3928 89
imp 3929 89
imp 3560 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
all 3941
imp 3745 3704
all 3943
all 3944
imp 3817 3871
imp 3946 89
imp 3947 89
imp 3805 3948
imp 3949 89
imp 3950 89
imp 3560 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3846 3609
imp 3963 89
imp 3964 89
imp 3560 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
= 3750 3577
imp 3977 89
all 3978
imp 3979 89
+ 3582 864
= 112 3981
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 3980 3986
imp 3987 89
imp 3988 3606
imp 3989 89
imp 3990 89
imp 3805 3991
imp 3992 89
imp 3993 89
imp 3560 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 3976 4005
imp 3962 4006
all 4007
all 4008
all 4009
all 4010
imp 3623 89
all 4012
imp 4013 89
all 4014
all 4015
imp 3846 3948
imp 4017 89
imp 4018 89
imp 3560 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 3846 3820
imp 4031 89
imp 4032 89
imp 3560 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 104
imp 4030 4045
all 4046
all 4047
all 4048
all 4049
+ 112 17
s 4051
+ 4052 1
= 4053 5
imp 4054 89
all 4055
imp 4056 89
imp 3623 4057
all 4058
all 4059
all 4060
imp 3846 3991
imp 4062 89
imp 4063 89
imp 3560 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4075 186
imp 4030 4076
all 4077
all 4078
all 4079
all 4080
= 665 127
imp 4082 89
all 4083
imp 4084 89
+ 3301 1
= 4086 3562
imp 4087 89
all 4088
imp 4089 89
+ 3567 690
= 112 4091
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
imp 4090 4096
imp 4097 89
imp 4098 3948
imp 4099 89
imp 4100 89
imp 3560 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
= 2065 3577
imp 4113 89
all 4114
imp 4115 89
+ 3582 519
= 112 4117
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
imp 4116 4122
imp 4123 89
imp 4124 3606
imp 4125 89
imp 4126 89
imp 4098 4127
imp 4128 89
imp 4129 89
imp 3560 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 186
imp 4112 4142
imp 4085 4143
all 4144
all 4145
all 4146
all 4147
all 4148
imp 3834 186
imp 4030 4150
all 4151
all 4152
all 4153
all 4154
= 4086 3577
imp 4156 89
all 4157
imp 4158 89
+ 3582 690
= 112 4160
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
imp 4159 4165
imp 4166 89
imp 4167 3871
imp 4168 89
imp 4169 89
imp 3575 4170
imp 4171 89
imp 4172 89
imp 3560 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4167 3606
imp 4185 89
imp 4186 89
imp 3846 4187
imp 4188 89
imp 4189 89
imp 3560 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 186
imp 4184 4202
imp 4085 4203
all 4204
all 4205
all 4206
all 4207
all 4208
= 793 3562
imp 4210 89
all 4211
imp 4212 89
+ 3567 51
= 112 4214
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
imp 4213 4219
imp 4220 89
imp 4221 3609
imp 4222 89
imp 4223 89
imp 3560 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
+ 5 792
= 1 4236
imp 4235 4237
all 4238
all 4239
+ 1191 1
= 4241 3562
imp 4242 89
all 4243
imp 4244 89
+ 3567 792
= 112 4246
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
imp 4245 4251
imp 4252 89
imp 4253 3609
imp 4254 89
imp 4255 89
imp 3560 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
* 792 5
+ 4268 1191
= 1 4269
imp 4267 4270
all 4271
all 4272
s 1191
+ 4274 1
= 4275 3562
imp 4276 89
all 4277
imp 4278 89
+ 3567 1191
= 112 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 4279 4285
imp 4286 89
imp 4287 3948
imp 4288 89
imp 4289 89
imp 3560 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
+ 519 1191
= 169 4302
imp 4303 89
all 4304
imp 4305 89
* 5 792
s 4307
+ 4308 1
= 4309 818
imp 4310 89
all 4311
imp 4312 89
+ 823 4307
= 127 4314
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
imp 4313 4319
imp 4320 89
imp 264 4321
imp 4306 4322
all 4323
all 4324
+ 364 1191
s 4326
* 4327 5
s 4328
= 665 4329
imp 4330 89
all 4331
imp 4332 89
* 1 4329
+ 4334 112
= 17 4335
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
imp 4333 4340
imp 4341 89
imp 4342 89
imp 4325 4343
imp 4344 89
imp 4345 89
imp 808 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
+ 5 1191
= 4355 1
imp 4354 4356
imp 4301 4357
all 4358
all 4359
all 4360
imp 4361 89
imp 1090 4362
imp 4363 89
imp 4050 89
imp 4016 4365
imp 4366 89
imp 4367 89
imp 3898 4368
imp 4369 89
imp 4370 89
imp 3748 4371
imp 4372 89
imp 4373 89
imp 3662 4374
imp 4375 89
imp 4376 89
imp 4011 4377
imp 4378 89
imp 4379 89
imp 3945 4380
imp 4381 89
imp 4382 89
imp 3942 4383
imp 4384 89
hyp
* 1191 0
= 169 4387
imp 4388 89
all 4389
imp 4390 89
* 168 0
s 4392
= 7 4393
imp 4394 89
all 4395
imp 4396 89
* 1 4393
+ 4398 5
= 0 4399
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 4397 4404
imp 4405 89
imp 4406 264
imp 4391 4407
all 4408
all 4409
s 4387
* 4411 5
s 4412
= 216 4413
imp 4414 89
all 4415
imp 4416 89
* 1 4413
+ 4418 0
= 17 4419
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 4417 4424
imp 4425 89
+ 4387 51
s 4427
* 4428 5
s 4429
= 665 4430
imp 4431 89
all 4432
imp 4433 89
* 1 4430
+ 4435 112
= 17 4436
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
imp 4434 4441
imp 4442 89
s 222
+ 4444 1
+ 4387 792
s 4446
* 4447 5
s 4448
= 4445 4449
imp 4450 89
all 4451
imp 4452 89
* 1 4449
+ 4454 222
= 17 4455
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
imp 4453 4460
imp 4461 89
imp 4462 89
imp 4443 4463
imp 4464 89
imp 4465 89
imp 4426 4466
imp 4467 89
imp 4468 89
imp 4410 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
= 562 4430
imp 4477 89
all 4478
imp 4479 89
+ 4435 127
= 17 4481
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 4480 4486
imp 4487 89
= 665 4449
imp 4489 89
all 4490
imp 4491 89
+ 4454 112
= 17 4493
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 4492 4498
imp 4499 89
imp 4500 89
imp 4488 4501
imp 4502 89
imp 4503 89
imp 4426 4504
imp 4505 89
imp 4506 89
imp 4410 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
all 4515
= 1361 4413
imp 4517 89
all 4518
imp 4519 89
+ 4418 364
= 17 4521
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
imp 4520 4526
imp 4527 89
imp 4528 4504
imp 4529 89
imp 4530 89
imp 4410 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
all 4539
all 4540
imp 1357 4407
all 4542
all 4543
imp 4544 1419
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
all 4552
all 4553
all 4554
= 0 1143
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
imp 1140 4560
imp 4561 89
imp 4562 264
imp 1357 4563
all 4564
all 4565
imp 4566 1419
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
all 4574
all 4575
all 4576
all 4577
spec 1432 0 4386
spec 4578 0 4579
spec 4555 0 4580
spec 4541 0 4581
spec 4516 1 4582
spec 4515 193 4583
= 3663 3592
imp 4585 89
all 4586
imp 4587 89
+ 3597 563
= 112 4589
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 4588 4594
imp 4595 89
imp 4596 89
imp 3590 4597
imp 4598 89
imp 4599 89
imp 3645 4600
imp 4601 89
imp 4602 89
imp 3560 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
= 3750 3592
imp 4615 89
all 4616
imp 4617 89
+ 3597 864
= 112 4619
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
imp 4618 4624
imp 4625 89
imp 4626 89
imp 3817 4627
imp 4628 89
imp 4629 89
imp 3645 4630
imp 4631 89
imp 4632 89
imp 3560 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
* 1222 0
s 4645
= 665 4646
imp 4647 89
all 4648
imp 4649 89
* 1 4646
+ 4651 112
= 0 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 4650 4657
imp 4658 89
* 1239 0
s 4660
= 169 4661
imp 4662 89
all 4663
imp 4664 89
* 1 4661
+ 4666 17
= 0 4667
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
imp 4665 4672
imp 4673 89
* 1256 0
s 4675
= 7 4676
imp 4677 89
all 4678
imp 4679 89
* 1 4676
+ 4681 5
= 0 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 4680 4687
imp 4688 89
imp 4689 89
imp 4674 4690
imp 4691 89
imp 4692 89
imp 4659 4693
imp 4694 89
* 1738 0
s 4696
= 169 4697
imp 4698 89
all 4699
imp 4700 89
* 1 4697
+ 4702 17
= 0 4703
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
imp 4701 4708
imp 4709 89
* 1755 0
s 4711
= 793 4712
imp 4713 89
all 4714
imp 4715 89
* 1 4712
+ 4717 51
= 0 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
imp 4716 4723
imp 4724 89
* 1772 0
s 4726
= 665 4727
imp 4728 89
all 4729
imp 4730 89
* 1 4727
+ 4732 112
= 0 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 4731 4738
imp 4739 89
imp 4740 89
imp 4725 4741
imp 4742 89
imp 4743 89
imp 4710 4744
imp 4745 89
imp 4746 89
imp 2008 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 2001 4752
imp 2004 4753
all 4754
= 2065 4697
imp 4756 89
all 4757
imp 4758 89
+ 4702 519
= 0 4760
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
imp 4759 4765
imp 4766 89
= 665 4712
imp 4768 89
all 4769
imp 4770 89
+ 4717 112
= 0 4772
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 4771 4777
imp 4778 89
= 169 4727
imp 4780 89
all 4781
imp 4782 89
+ 4732 17
= 0 4784
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
imp 4783 4789
imp 4790 89
imp 4791 89
imp 4779 4792
imp 4793 89
imp 4794 89
imp 4767 4795
imp 4796 89
imp 4797 89
imp 2064 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
= 562 4697
imp 4804 89
all 4805
imp 4806 89
+ 4702 127
= 0 4808
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 4807 4813
imp 4814 89
= 169 4712
imp 4816 89
all 4817
imp 4818 89
+ 4717 17
= 0 4820
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 4819 4825
imp 4826 89
= 1361 4727
imp 4828 89
all 4829
imp 4830 89
+ 4732 364
= 0 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4831 4837
imp 4838 89
imp 4839 89
imp 4827 4840
imp 4841 89
imp 4842 89
imp 4815 4843
imp 4844 89
imp 4845 89
imp 2064 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
imp 4803 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 2004 4857
imp 2060 4858
all 4859
all 4860
imp 4861 89
imp 4755 4862
imp 4863 89
imp 4864 89
imp 2003 4865
imp 4866 89
imp 4695 4867
imp 3902 4868
all 4869
all 4870
all 4871
all 4872
= 0 0
= 168 168
imp 4874 4875
= 0 193
= 112 0
= 7 0
imp 4879 89
all 4880
imp 4881 89
* 1738 112
s 4883
= 169 4884
imp 4885 89
all 4886
imp 4887 89
* 1 4884
+ 4889 17
= 127 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
imp 4888 4895
imp 4896 89
* 1755 112
s 4898
= 793 4899
imp 4900 89
all 4901
imp 4902 89
* 1 4899
+ 4904 51
= 127 4905
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
imp 4903 4910
imp 4911 89
* 1772 112
s 4913
= 3663 4914
imp 4915 89
all 4916
imp 4917 89
* 1 4914
+ 4919 563
= 127 4920
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
imp 4918 4925
imp 4926 89
imp 4927 89
imp 4912 4928
imp 4929 89
imp 4930 89
imp 4897 4931
imp 4932 89
imp 4933 89
imp 4882 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4878 4939
imp 4877 4940
all 4941
= 0 6
= 127 193
* 1738 364
s 4945
= 216 4946
imp 4947 89
all 4948
imp 4949 89
* 1 4946
+ 4951 0
= 512 4952
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 4950 4957
imp 4958 89
* 1755 364
s 4960
= 665 4961
imp 4962 89
all 4963
imp 4964 89
* 1 4961
+ 4966 112
= 512 4967
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
imp 4965 4972
imp 4973 89
* 1772 364
s 4975
= 169 4976
imp 4977 89
all 4978
imp 4979 89
* 1 4976
+ 4981 17
= 512 4982
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
imp 4980 4987
imp 4988 89
imp 4989 89
imp 4974 4990
imp 4991 89
imp 4992 89
imp 4959 4993
imp 4994 89
imp 4995 89
imp 4882 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
= 562 4946
imp 5002 89
all 5003
imp 5004 89
+ 4951 127
= 512 5006
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
imp 5005 5011
imp 5012 89
= 169 4961
imp 5014 89
all 5015
imp 5016 89
+ 4966 17
= 512 5018
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 5017 5023
imp 5024 89
= 3793 4976
imp 5026 89
all 5027
imp 5028 89
+ 4981 1091
= 512 5030
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
imp 5029 5035
imp 5036 89
imp 5037 89
imp 5025 5038
imp 5039 89
imp 5040 89
imp 5013 5041
imp 5042 89
imp 5043 89
imp 4882 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 5001 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 4944 5055
imp 4943 5056
all 5057
all 5058
imp 5059 89
imp 4942 5060
imp 5061 89
imp 5062 89
imp 4876 5063
imp 5064 89
= 690 1285
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
imp 1283 5070
imp 5071 89
= 690 1300
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
imp 1298 5077
imp 5078 89
= 690 1315
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
imp 1313 5084
imp 5085 89
imp 5086 89
imp 5079 5087
imp 5088 89
imp 5089 89
imp 5072 5090
imp 5091 89
= 1141 2192
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
imp 2191 5097
imp 5098 89
= 1141 2204
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 2203 5104
imp 5105 89
= 1141 2216
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
imp 2215 5111
imp 5112 89
imp 5113 89
imp 5106 5114
imp 5115 89
imp 5116 89
imp 5099 5117
imp 5118 89
imp 5119 89
imp 2008 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 2001 5125
imp 2004 5126
all 5127
= 1440 2243
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
imp 2242 5133
imp 5134 89
= 1440 1891
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
imp 1889 5140
imp 5141 89
= 1440 1906
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
imp 1904 5147
imp 5148 89
imp 5149 89
imp 5142 5150
imp 5151 89
imp 5152 89
imp 5135 5153
imp 5154 89
imp 5155 89
imp 2064 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
= 1440 1876
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
imp 1874 5166
imp 5167 89
= 1440 2263
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
imp 2262 5173
imp 5174 89
= 1440 2275
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
imp 2274 5180
imp 5181 89
imp 5182 89
imp 5175 5183
imp 5184 89
imp 5185 89
imp 5168 5186
imp 5187 89
imp 5188 89
imp 2064 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
imp 5161 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 2004 5200
imp 2060 5201
all 5202
all 5203
imp 5204 89
imp 5128 5205
imp 5206 89
imp 5207 89
imp 2003 5208
imp 5209 89
imp 5092 5210
imp 567 5211
all 5212
all 5213
all 5214
all 5215
= 127 3638
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 3637 5221
imp 5222 89
= 127 3583
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
imp 3581 5228
imp 5229 89
= 127 4589
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
imp 4588 5235
imp 5236 89
imp 5237 89
imp 5230 5238
imp 5239 89
imp 5240 89
imp 5223 5241
imp 5242 89
imp 5243 89
imp 5216 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
spec 4642 5 4386
spec 5250 1 4386
= 562 51
imp 5255 89
all 5256
imp 5257 89
imp 5258 3903
all 5259
all 5260
all 5261
all 5262
imp 5263 4469
imp 5264 89
spec 3933 0 4386
imp 4406 763
imp 4391 5267
all 5268
all 5269
* 4411 17
s 5271
= 216 5272
imp 5273 89
all 5274
imp 5275 89
* 1 5272
+ 5277 0
= 112 5278
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
imp 5276 5283
imp 5284 89
* 4428 17
s 5286
= 562 5287
imp 5288 89
all 5289
imp 5290 89
* 1 5287
+ 5292 127
= 112 5293
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
imp 5291 5298
imp 5299 89
* 4447 17
s 5301
= 7 5302
imp 5303 89
all 5304
imp 5305 89
* 1 5302
+ 5307 5
= 112 5308
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
imp 5306 5313
imp 5314 89
imp 5315 89
imp 5300 5316
imp 5317 89
imp 5318 89
imp 5285 5319
imp 5320 89
= 1 222
imp 4874 5322
= 127 0
* 1738 127
s 5325
= 169 5326
imp 5327 89
all 5328
imp 5329 89
* 1 5326
+ 5331 17
= 364 5332
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
imp 5330 5337
imp 5338 89
* 1755 127
s 5340
= 793 5341
imp 5342 89
all 5343
imp 5344 89
* 1 5341
+ 5346 51
= 364 5347
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 5345 5352
imp 5353 89
* 1772 127
s 5355
= 665 5356
imp 5357 89
all 5358
imp 5359 89
* 1 5356
+ 5361 112
= 364 5362
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
imp 5360 5367
imp 5368 89
imp 5369 89
imp 5354 5370
imp 5371 89
imp 5372 89
imp 5339 5373
imp 5374 89
imp 5375 89
imp 4882 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5324 5381
imp 4877 5382
all 5383
= 364 193
* 1738 512
s 5386
= 216 5387
imp 5388 89
all 5389
imp 5390 89
* 1 5387
+ 5392 0
= 519 5393
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 5391 5398
imp 5399 89
* 1755 512
s 5401
= 665 5402
imp 5403 89
all 5404
imp 5405 89
* 1 5402
+ 5407 112
= 519 5408
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
imp 5406 5413
imp 5414 89
* 1772 512
s 5416
= 169 5417
imp 5418 89
all 5419
imp 5420 89
* 1 5417
+ 5422 17
= 519 5423
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
imp 5421 5428
imp 5429 89
imp 5430 89
imp 5415 5431
imp 5432 89
imp 5433 89
imp 5400 5434
imp 5435 89
imp 5436 89
imp 4882 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
= 562 5387
imp 5443 89
all 5444
imp 5445 89
+ 5392 127
= 519 5447
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
imp 5446 5452
imp 5453 89
= 169 5402
imp 5455 89
all 5456
imp 5457 89
+ 5407 17
= 519 5459
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
imp 5458 5464
imp 5465 89
= 1361 5417
imp 5467 89
all 5468
imp 5469 89
+ 5422 364
= 519 5471
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 5470 5476
imp 5477 89
imp 5478 89
imp 5466 5479
imp 5480 89
imp 5481 89
imp 5454 5482
imp 5483 89
imp 5484 89
imp 4882 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
imp 5442 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5385 5496
imp 4943 5497
all 5498
all 5499
imp 5500 89
imp 5384 5501
imp 5502 89
imp 5503 89
imp 5323 5504
imp 5505 89
imp 5258 2706
all 5507
all 5508
all 5509
all 5510
imp 5506 5511
imp 5321 5512
imp 4873 5513
imp 5270 5514
imp 4406 2735
imp 4391 5516
all 5517
all 5518
* 4411 112
s 5520
= 216 5521
imp 5522 89
all 5523
imp 5524 89
* 1 5521
+ 5526 0
= 127 5527
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 5525 5532
imp 5533 89
* 4428 112
s 5535
= 169 5536
imp 5537 89
all 5538
imp 5539 89
* 1 5536
+ 5541 17
= 127 5542
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 5540 5547
imp 5548 89
* 4447 112
s 5550
= 7 5551
imp 5552 89
all 5553
imp 5554 89
* 1 5551
+ 5556 5
= 127 5557
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
imp 5555 5562
imp 5563 89
imp 5564 89
imp 5549 5565
imp 5566 89
imp 5567 89
imp 5534 5568
imp 5569 89
imp 4874 2002
= 169 4946
imp 5572 89
all 5573
imp 5574 89
+ 4951 17
= 512 5576
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
imp 5575 5581
imp 5582 89
= 793 4961
imp 5584 89
all 5585
imp 5586 89
+ 4966 51
= 512 5588
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
imp 5587 5593
imp 5594 89
= 665 4976
imp 5596 89
all 5597
imp 5598 89
+ 4981 112
= 512 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
imp 5599 5605
imp 5606 89
imp 5607 89
imp 5595 5608
imp 5609 89
imp 5610 89
imp 5583 5611
imp 5612 89
imp 5613 89
imp 4882 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 2001 5619
imp 4877 5620
all 5621
= 216 1801
imp 5623 89
all 5624
imp 5625 89
+ 1806 0
= 690 5627
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
imp 5626 5632
imp 5633 89
imp 5634 1848
imp 5635 89
imp 5636 89
imp 4882 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
= 169 1816
imp 5643 89
all 5644
imp 5645 89
+ 1821 17
= 690 5647
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
imp 5646 5652
imp 5653 89
= 1361 1831
imp 5655 89
all 5656
imp 5657 89
+ 1836 364
= 690 5659
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
imp 5658 5664
imp 5665 89
imp 5666 89
imp 5654 5667
imp 5668 89
imp 5669 89
imp 1814 5670
imp 5671 89
imp 5672 89
imp 4882 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 5642 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 2004 5684
imp 4943 5685
all 5686
all 5687
imp 5688 89
imp 5622 5689
imp 5690 89
imp 5691 89
imp 5571 5692
imp 5693 89
imp 5258 3092
all 5695
all 5696
all 5697
all 5698
imp 5694 5699
imp 5570 5700
imp 4873 5701
imp 5519 5702
all 5703
imp 4406 528
imp 4391 5705
all 5706
all 5707
* 4411 127
s 5709
= 665 5710
imp 5711 89
all 5712
imp 5713 89
* 1 5710
+ 5715 112
= 364 5716
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
imp 5714 5721
imp 5722 89
* 4428 127
s 5724
= 169 5725
imp 5726 89
all 5727
imp 5728 89
* 1 5725
+ 5730 17
= 364 5731
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
imp 5729 5736
imp 5737 89
* 4447 127
s 5739
= 7 5740
imp 5741 89
all 5742
imp 5743 89
* 1 5740
+ 5745 5
= 364 5746
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
imp 5744 5751
imp 5752 89
imp 5753 89
imp 5738 5754
imp 5755 89
imp 5756 89
imp 5723 5757
imp 5758 89
= 169 5387
imp 5760 89
all 5761
imp 5762 89
+ 5392 17
= 519 5764
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
imp 5763 5769
imp 5770 89
= 793 5402
imp 5772 89
all 5773
imp 5774 89
+ 5407 51
= 519 5776
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
imp 5775 5781
imp 5782 89
= 665 5417
imp 5784 89
all 5785
imp 5786 89
+ 5422 112
= 519 5788
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
imp 5787 5793
imp 5794 89
imp 5795 89
imp 5783 5796
imp 5797 89
imp 5798 89
imp 5771 5799
imp 5800 89
imp 5801 89
imp 4882 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 2001 5807
imp 2004 5808
all 5809
= 2065 1932
imp 5811 89
all 5812
imp 5813 89
+ 1937 519
= 739 5815
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
imp 5814 5820
imp 5821 89
imp 5822 1979
imp 5823 89
imp 5824 89
imp 4882 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
= 169 1947
imp 5831 89
all 5832
imp 5833 89
+ 1952 17
= 739 5835
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
imp 5834 5840
imp 5841 89
= 1361 1962
imp 5843 89
all 5844
imp 5845 89
+ 1967 364
= 739 5847
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
imp 5846 5852
imp 5853 89
imp 5854 89
imp 5842 5855
imp 5856 89
imp 5857 89
imp 1945 5858
imp 5859 89
imp 5860 89
imp 4882 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
imp 5830 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 2004 5872
imp 2060 5873
all 5874
all 5875
imp 5876 89
imp 5810 5877
imp 5878 89
imp 5879 89
imp 2003 5880
imp 5881 89
imp 5258 2700
all 5883
all 5884
all 5885
all 5886
imp 5882 5887
imp 5759 5888
imp 4873 5889
imp 5708 5890
all 5891
all 5892
imp 4406 699
imp 3113 5894
all 5895
all 5896
imp 3121 4868
all 5898
all 5899
all 5900
all 5901
imp 5902 3312
imp 5897 5903
all 5904
all 5905
all 5906
= 739 692
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
imp 689 5912
imp 5913 89
imp 4406 5914
imp 3113 5915
all 5916
all 5917
= 519 3134
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 3132 5923
imp 5924 89
= 519 3149
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 3147 5930
imp 5931 89
= 519 3164
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
imp 3162 5937
imp 5938 89
imp 5939 89
imp 5932 5940
imp 5941 89
imp 5942 89
imp 5925 5943
imp 5944 89
= 739 3182
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
imp 3181 5950
imp 5951 89
= 739 3194
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
imp 3193 5957
imp 5958 89
= 739 3206
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
imp 3205 5964
imp 5965 89
imp 5966 89
imp 5959 5967
imp 5968 89
imp 5969 89
imp 5952 5970
imp 5971 89
imp 5972 89
imp 2008 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
imp 2001 5978
imp 2004 5979
all 5980
= 1203 3233
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
imp 3232 5986
imp 5987 89
= 1203 1763
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
imp 1761 5993
imp 5994 89
= 1203 1780
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
imp 1778 6000
imp 6001 89
imp 6002 89
imp 5995 6003
imp 6004 89
imp 6005 89
imp 5988 6006
imp 6007 89
imp 6008 89
imp 2064 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
= 1203 1746
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 1744 6019
imp 6020 89
= 1203 3253
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
imp 3252 6026
imp 6027 89
= 1203 3265
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 3264 6033
imp 6034 89
imp 6035 89
imp 6028 6036
imp 6037 89
imp 6038 89
imp 6021 6039
imp 6040 89
imp 6041 89
imp 2064 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 6014 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
imp 2004 6053
imp 2060 6054
all 6055
all 6056
imp 6057 89
imp 5981 6058
imp 6059 89
imp 6060 89
imp 2003 6061
imp 6062 89
= 1203 1478
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
imp 1476 6068
imp 6069 89
= 1203 1493
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
imp 1491 6075
imp 6076 89
= 1203 1508
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
imp 1506 6082
imp 6083 89
imp 6084 89
imp 6077 6085
imp 6086 89
imp 6087 89
imp 6070 6088
imp 6089 89
= 2072 2330
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
imp 2328 6095
imp 6096 89
= 2072 2345
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
imp 2343 6102
imp 6103 89
= 2072 2360
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
imp 2358 6109
imp 6110 89
imp 6111 89
imp 6104 6112
imp 6113 89
imp 6114 89
imp 6097 6115
imp 6116 89
imp 6117 89
imp 2008 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 2001 6123
imp 2004 6124
all 6125
= 2867 2391
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
imp 2388 6131
imp 6132 89
= 2867 2406
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 2404 6138
imp 6139 89
= 2867 2421
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
imp 2419 6145
imp 6146 89
imp 6147 89
imp 6140 6148
imp 6149 89
imp 6150 89
imp 6133 6151
imp 6152 89
imp 6153 89
imp 2064 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
= 2867 2445
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
imp 2444 6164
imp 6165 89
= 2867 2457
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
imp 2456 6171
imp 6172 89
= 2867 2469
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
imp 2468 6178
imp 6179 89
imp 6180 89
imp 6173 6181
imp 6182 89
imp 6183 89
imp 6166 6184
imp 6185 89
imp 6186 89
imp 2064 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
imp 6159 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 2004 6198
imp 2060 6199
all 6200
all 6201
imp 6202 89
imp 6126 6203
imp 6204 89
imp 6205 89
imp 2003 6206
imp 6207 89
imp 6090 6208
imp 3305 6209
all 6210
all 6211
all 6212
all 6213
imp 6063 6214
imp 5945 6215
imp 5902 6216
imp 5918 6217
all 6218
all 6219
all 6220
all 6221
all 5907
all 6223
imp 4562 699
imp 3113 6225
all 6226
all 6227
= 0 2772
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
imp 2770 6233
imp 6234 89
= 0 2787
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 2785 6240
imp 6241 89
= 0 2802
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 2800 6247
imp 6248 89
imp 6249 89
imp 6242 6250
imp 6251 89
imp 6252 89
imp 6235 6253
imp 6254 89
= 0 2820
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
imp 2819 6260
imp 6261 89
= 0 2832
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 2831 6267
imp 6268 89
= 0 2844
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 2843 6274
imp 6275 89
imp 6276 89
imp 6269 6277
imp 6278 89
imp 6279 89
imp 6262 6280
imp 6281 89
imp 6282 89
imp 2008 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 2001 6288
imp 2004 6289
all 6290
= 0 2876
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 2873 6296
imp 6297 89
= 0 2891
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
imp 2889 6303
imp 6304 89
= 0 2906
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
imp 2904 6310
imp 6311 89
imp 6312 89
imp 6305 6313
imp 6314 89
imp 6315 89
imp 6298 6316
imp 6317 89
imp 6318 89
imp 2064 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
= 0 2930
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
imp 2929 6329
imp 6330 89
= 0 2942
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
imp 2941 6336
imp 6337 89
= 0 2954
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
imp 2953 6343
imp 6344 89
imp 6345 89
imp 6338 6346
imp 6347 89
imp 6348 89
imp 6331 6349
imp 6350 89
imp 6351 89
imp 2064 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
imp 6324 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 2004 6363
imp 2060 6364
all 6365
all 6366
imp 6367 89
imp 6291 6368
imp 6369 89
imp 6370 89
imp 2003 6371
imp 6372 89
imp 6255 6373
imp 3121 6374
all 6375
all 6376
all 6377
all 6378
imp 6379 3312
imp 6228 6380
all 6381
all 6382
all 6383
all 6384
all 6385
all 6386
spec 3321 0 4386
spec 6387 0 6388
spec 6224 5 6389
spec 6222 1 6390
spec 5907 0 6391
spec 5893 0 6392
spec 5704 17 6393
spec 5515 168 6394
mp 4410 6395 4386
mp 4873 6396 4386
mp 4468 6397 4386
mp 5065 6398 4386
mp 5263 4386 6399
mp 4468 6400 4386
intro 6401
mp 5265 5266 6402
intro 6403
mp 3935 5254 6404
intro 6405
mp 5252 5253 6406
intro 6407
intro 6408
refl 168
law 6410
intro 6411
mp 4876 4386 6412
= 0 1
imp 6414 89
imp 283 6415
spec 189 0 4386
spec 6416 193 6417
spec 220 1 4386
mp 220 6418 6419
mp 4877 6420 4386
intro 6421
dne 6422
intro 6423
intro 6424
gen 6425
mp 4942 4386 6426
= 216 168
imp 6428 89
all 6429
imp 6430 89
spec 6416 6 6417
spec 220 5 4386
mp 6431 6432 6433
mp 4943 6434 4386
intro 6435
dne 6436
intro 6437
intro 6438
gen 6439
gen 6440
mp 5059 6427 6441
intro 6442
mp 5062 6413 6443
intro 6444
mp 5065 6409 6445
intro 6446
= 0 3134
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
imp 3132 6452
imp 6453 89
= 0 3149
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
imp 3147 6459
imp 6460 89
= 0 3164
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
imp 3162 6466
imp 6467 89
imp 6468 89
imp 6461 6469
imp 6470 89
imp 6471 89
imp 6454 6472
imp 6473 89
= 0 3182
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
imp 3181 6479
imp 6480 89
= 0 3194
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
imp 3193 6486
imp 6487 89
= 0 3206
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
imp 3205 6493
imp 6494 89
imp 6495 89
imp 6488 6496
imp 6497 89
imp 6498 89
imp 6481 6499
imp 6500 89
imp 6501 89
imp 2008 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 2001 6507
imp 2004 6508
all 6509
= 0 3233
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
imp 3232 6515
imp 6516 89
= 0 1763
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
imp 1761 6522
imp 6523 89
= 0 1780
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
imp 1778 6529
imp 6530 89
imp 6531 89
imp 6524 6532
imp 6533 89
imp 6534 89
imp 6517 6535
imp 6536 89
imp 6537 89
imp 2064 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
= 0 1746
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
imp 1744 6548
imp 6549 89
= 0 3253
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
imp 3252 6555
imp 6556 89
= 0 3265
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
imp 3264 6562
imp 6563 89
imp 6564 89
imp 6557 6565
imp 6566 89
imp 6567 89
imp 6550 6568
imp 6569 89
imp 6570 89
imp 2064 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
imp 6543 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 2004 6582
imp 2060 6583
all 6584
all 6585
imp 6586 89
imp 6510 6587
imp 6588 89
imp 6589 89
imp 2003 6590
imp 6591 89
imp 6474 6592
imp 3902 6593
all 6594
all 6595
all 6596
all 6597
spec 3909 0 4386
spec 6598 0 6599
mp 4873 6447 6600
intro 6601
mp 4468 4386 4386
intro 6603
intro 6604
mp 4470 4386 6605
intro 6606
dne 6607
mp 4468 6602 6608
intro 6609
mp 4410 4386 4386
intro 6611
intro 6612
mp 4470 4386 6613
intro 6614
dne 6615
mp 4410 6610 6616
intro 6617
mp 4471 6618 4386
mp 4644 4386 6619
intro 6620
gen 6621
mp 4473 4386 6622
intro 6623
dne 6624
mp 4614 4386 6625
intro 6626
gen 6627
mp 4476 4584 6628
intro 6629
dne 6630
gen 6631
mp 3942 4386 6632
imp 3687 3871
imp 6634 89
imp 6635 89
imp 3762 6636
imp 6637 89
imp 6638 89
imp 3560 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
= 1606 3592
imp 6651 89
all 6652
imp 6653 89
+ 3597 512
= 112 6655
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
imp 6654 6660
imp 6661 89
imp 6662 89
imp 3687 6663
imp 6664 89
imp 6665 89
imp 3805 6666
imp 6667 89
imp 6668 89
imp 3560 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
s 3301
+ 6681 1
= 6682 3562
imp 6683 89
all 6684
imp 6685 89
+ 3567 3301
= 112 6687
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
imp 6686 6692
imp 6693 89
= 2065 3592
imp 6695 89
all 6696
imp 6697 89
+ 3597 519
= 112 6699
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
imp 6698 6704
imp 6705 89
imp 6706 89
imp 3687 6707
imp 6708 89
imp 6709 89
imp 6694 6710
imp 6711 89
imp 6712 89
imp 3560 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
* 1191 563
= 169 6725
imp 6726 89
all 6727
imp 6728 89
imp 528 264
imp 6729 6730
all 6731
all 6732
* 1191 222
s 6734
* 6735 5
s 6736
= 3793 6737
imp 6738 89
all 6739
imp 6740 89
* 1 6737
+ 6742 1091
= 17 6743
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
imp 6741 6748
imp 6749 89
+ 6734 51
s 6751
* 6752 5
s 6753
= 216 6754
imp 6755 89
all 6756
imp 6757 89
* 1 6754
+ 6759 0
= 17 6760
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
imp 6758 6765
imp 6766 89
+ 6734 792
s 6768
* 6769 5
s 6770
= 1606 6771
imp 6772 89
all 6773
imp 6774 89
* 1 6771
+ 6776 512
= 17 6777
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
imp 6775 6782
imp 6783 89
imp 6784 89
imp 6767 6785
imp 6786 89
imp 6787 89
imp 6750 6788
imp 6789 89
imp 6790 89
imp 6733 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
all 6797
* 1191 864
= 169 6799
imp 6800 89
all 6801
imp 6802 89
imp 6803 700
all 6804
all 6805
* 1191 561
s 6807
* 6808 5
s 6809
= 6682 6810
imp 6811 89
all 6812
imp 6813 89
* 1 6810
+ 6815 3301
= 17 6816
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
imp 6814 6821
imp 6822 89
+ 6807 51
s 6824
* 6825 5
s 6826
= 216 6827
imp 6828 89
all 6829
imp 6830 89
* 1 6827
+ 6832 0
= 17 6833
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
imp 6831 6838
imp 6839 89
+ 6807 792
s 6841
* 6842 5
s 6843
= 665 6844
imp 6845 89
all 6846
imp 6847 89
* 1 6844
+ 6849 112
= 17 6850
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 6848 6855
imp 6856 89
imp 6857 89
imp 6840 6858
imp 6859 89
imp 6860 89
imp 6823 6861
imp 6862 89
imp 6863 89
imp 6806 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
* 1191 1091
= 169 6873
imp 6874 89
all 6875
imp 6876 89
imp 748 264
imp 6877 6878
all 6879
all 6880
s 739
s 6882
+ 6883 1
s 6725
* 6885 5
s 6886
= 6884 6887
imp 6888 89
all 6889
imp 6890 89
* 1 6887
+ 6892 6882
= 17 6893
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 6891 6898
imp 6899 89
+ 6725 51
s 6901
* 6902 5
s 6903
= 562 6904
imp 6905 89
all 6906
imp 6907 89
* 1 6904
+ 6909 127
= 17 6910
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 6908 6915
imp 6916 89
+ 6725 792
s 6918
* 6919 5
s 6920
= 665 6921
imp 6922 89
all 6923
imp 6924 89
* 1 6921
+ 6926 112
= 17 6927
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 6925 6932
imp 6933 89
imp 6934 89
imp 6917 6935
imp 6936 89
imp 6937 89
imp 6900 6938
imp 6939 89
imp 6940 89
imp 6881 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
all 6949
* 1191 3301
= 169 6951
imp 6952 89
all 6953
imp 6954 89
imp 6955 1151
all 6956
all 6957
s 6799
* 6959 5
s 6960
= 1361 6961
imp 6962 89
all 6963
imp 6964 89
* 1 6961
+ 6966 364
= 17 6967
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
imp 6965 6972
imp 6973 89
+ 6799 51
s 6975
* 6976 5
s 6977
= 562 6978
imp 6979 89
all 6980
imp 6981 89
* 1 6978
+ 6983 127
= 17 6984
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
imp 6982 6989
imp 6990 89
+ 6799 792
s 6992
* 6993 5
s 6994
= 665 6995
imp 6996 89
all 6997
imp 6998 89
* 1 6995
+ 7000 112
= 17 7001
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 6999 7006
imp 7007 89
imp 7008 89
imp 6991 7009
imp 7010 89
imp 7011 89
imp 6974 7012
imp 7013 89
imp 7014 89
imp 6958 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
all 7023
all 7024
imp 1212 264
imp 1357 7026
all 7027
all 7028
imp 7029 1419
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
all 7037
all 7038
all 7039
= 1440 1143
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
imp 1140 7045
imp 7046 89
imp 7047 264
imp 1357 7048
all 7049
all 7050
imp 7051 1419
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
all 7059
all 7060
all 7061
all 7062
spec 1432 17 4386
spec 7063 5 7064
spec 7040 193 7065
spec 7025 561 7066
spec 6950 0 7067
spec 6872 112 7068
= 6884 3562
imp 7070 89
all 7071
imp 7072 89
+ 3567 6882
= 112 7074
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
imp 7073 7079
imp 7080 89
= 4086 3592
imp 7082 89
all 7083
imp 7084 89
+ 3597 690
= 112 7086
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
imp 7085 7091
imp 7092 89
imp 7093 89
imp 3687 7094
imp 7095 89
imp 7096 89
imp 7081 7097
imp 7098 89
imp 7099 89
imp 3560 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
s 1141
s 7112
+ 7113 1
= 7114 3562
imp 7115 89
all 7116
imp 7117 89
+ 3567 7112
= 112 7119
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
imp 7118 7124
imp 7125 89
+ 6882 1
= 7127 3592
imp 7128 89
all 7129
imp 7130 89
+ 3597 739
= 112 7132
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 7131 7137
imp 7138 89
imp 7139 89
imp 3687 7140
imp 7141 89
imp 7142 89
imp 7126 7143
imp 7144 89
imp 7145 89
imp 3560 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
= 7 561
imp 7158 89
all 7159
imp 7160 89
imp 3728 6707
imp 7162 89
imp 7163 89
imp 4098 7164
imp 7165 89
imp 7166 89
imp 7161 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
= 864 0
= 364 51
imp 7173 7174
= 1091 193
= 7 563
imp 7177 89
all 7178
imp 7179 89
= 4086 4914
imp 7181 89
all 7182
imp 7183 89
+ 4919 690
= 127 7185
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
imp 7184 7190
imp 7191 89
imp 7192 89
imp 4912 7193
imp 7194 89
imp 7195 89
imp 4897 7196
imp 7197 89
imp 7198 89
imp 7180 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
imp 4874 7204
imp 7176 7205
all 7206
= 3301 6
= 7 1091
imp 7209 89
all 7210
imp 7211 89
s 1203
s 7213
+ 7214 1
= 7215 4946
imp 7216 89
all 7217
imp 7218 89
+ 4951 7213
= 512 7220
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 7219 7225
imp 7226 89
imp 7227 4993
imp 7228 89
imp 7229 89
imp 7212 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
+ 7112 1
= 7236 4976
imp 7237 89
all 7238
imp 7239 89
+ 4981 1141
= 512 7241
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
imp 7240 7246
imp 7247 89
imp 7248 89
imp 5025 7249
imp 7250 89
imp 7251 89
imp 5013 7252
imp 7253 89
imp 7254 89
imp 7212 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 7235 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 4877 7266
imp 7208 7267
all 7268
all 7269
imp 7270 89
imp 7207 7271
imp 7272 89
imp 7273 89
imp 7175 7274
imp 7275 89
= 127 7074
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
imp 7073 7281
imp 7282 89
= 127 3680
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
imp 3679 7288
imp 7289 89
= 127 7086
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
imp 7085 7295
imp 7296 89
imp 7297 89
imp 7290 7298
imp 7299 89
imp 7300 89
imp 7283 7301
imp 7302 89
imp 7303 89
imp 5216 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
spec 7155 5 4386
spec 7310 1 4386
= 562 3792
imp 7315 89
all 7316
imp 7317 89
imp 7318 3903
all 7319
all 7320
all 7321
all 7322
imp 7323 6791
imp 7324 89
spec 6716 168 4386
= 562 1091
imp 7327 89
all 7328
imp 7329 89
imp 7330 2700
all 7331
all 7332
all 7333
all 7334
imp 699 763
imp 6803 7336
all 7337
all 7338
* 6808 17
s 7340
= 6682 7341
imp 7342 89
all 7343
imp 7344 89
* 1 7341
+ 7346 3301
= 112 7347
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
imp 7345 7352
imp 7353 89
* 6825 17
s 7355
= 216 7356
imp 7357 89
all 7358
imp 7359 89
* 1 7356
+ 7361 0
= 112 7362
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
imp 7360 7367
imp 7368 89
* 6842 17
s 7370
= 7 7371
imp 7372 89
all 7373
imp 7374 89
* 1 7371
+ 7376 5
= 112 7377
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
imp 7375 7382
imp 7383 89
imp 7384 89
imp 7369 7385
imp 7386 89
imp 7387 89
imp 7354 7388
imp 7389 89
= 1091 0
imp 7391 860
= 3301 193
= 7 864
imp 7394 89
all 7395
imp 7396 89
imp 7397 5376
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 4874 7402
imp 7393 7403
all 7404
= 6882 6
= 7 3301
imp 7407 89
all 7408
imp 7409 89
s 1440
s 7411
+ 7412 1
= 7413 5387
imp 7414 89
all 7415
imp 7416 89
+ 5392 7411
= 519 7418
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
imp 7417 7423
imp 7424 89
imp 7425 5434
imp 7426 89
imp 7427 89
imp 7410 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
imp 7410 5485
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 7433 7439
imp 7440 89
imp 7441 89
all 7442
imp 7443 89
imp 4877 7444
imp 7406 7445
all 7446
all 7447
imp 7448 89
imp 7405 7449
imp 7450 89
imp 7451 89
imp 7392 7452
imp 7453 89
= 562 6681
imp 7455 89
all 7456
imp 7457 89
imp 7458 2706
all 7459
all 7460
all 7461
all 7462
imp 7454 7463
imp 7390 7464
imp 3310 7465
imp 7339 7466
imp 748 2735
imp 6877 7468
all 7469
all 7470
= 562 6882
imp 7472 89
all 7473
imp 7474 89
imp 7475 3550
all 7476
all 7477
all 7478
all 7479
* 6885 112
s 7481
= 6884 7482
imp 7483 89
all 7484
imp 7485 89
* 1 7482
+ 7487 6882
= 127 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 7486 7493
imp 7494 89
* 6902 112
s 7496
= 169 7497
imp 7498 89
all 7499
imp 7500 89
* 1 7497
+ 7502 17
= 127 7503
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 7501 7508
imp 7509 89
* 6919 112
s 7511
= 7 7512
imp 7513 89
all 7514
imp 7515 89
* 1 7512
+ 7517 5
= 127 7518
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 7516 7523
imp 7524 89
imp 7525 89
imp 7510 7526
imp 7527 89
imp 7528 89
imp 7495 7529
imp 7530 89
= 3301 0
imp 7532 2002
= 6882 193
imp 7212 5614
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 2001 7539
imp 7534 7540
all 7541
= 7112 6
= 7 6882
imp 7544 89
all 7545
imp 7546 89
s 2072
s 7548
+ 7549 1
= 7550 1801
imp 7551 89
all 7552
imp 7553 89
+ 1806 7548
= 690 7555
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
imp 7554 7560
imp 7561 89
imp 7562 1848
imp 7563 89
imp 7564 89
imp 7547 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
imp 7547 5673
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
imp 7570 7576
imp 7577 89
imp 7578 89
all 7579
imp 7580 89
imp 2004 7581
imp 7543 7582
all 7583
all 7584
imp 7585 89
imp 7542 7586
imp 7587 89
imp 7588 89
imp 7533 7589
imp 7590 89
= 562 6883
imp 7592 89
all 7593
imp 7594 89
imp 7595 3092
all 7596
all 7597
all 7598
all 7599
imp 7591 7600
imp 7531 7601
imp 7480 7602
imp 7471 7603
all 7604
imp 1150 528
imp 6955 7606
all 7607
all 7608
= 562 7112
imp 7610 89
all 7611
imp 7612 89
imp 7613 2990
all 7614
all 7615
all 7616
all 7617
* 6959 127
s 7619
= 665 7620
imp 7621 89
all 7622
imp 7623 89
* 1 7620
+ 7625 112
= 364 7626
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
imp 7624 7631
imp 7632 89
* 6976 127
s 7634
= 169 7635
imp 7636 89
all 7637
imp 7638 89
* 1 7635
+ 7640 17
= 364 7641
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
imp 7639 7646
imp 7647 89
* 6993 127
s 7649
= 7 7650
imp 7651 89
all 7652
imp 7653 89
* 1 7650
+ 7655 5
= 364 7656
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
imp 7654 7661
imp 7662 89
imp 7663 89
imp 7648 7664
imp 7665 89
imp 7666 89
imp 7633 7667
imp 7668 89
imp 7410 5802
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 2001 7674
imp 2004 7675
all 7676
= 7 7112
imp 7678 89
all 7679
imp 7680 89
imp 7681 5825
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7681 5861
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
imp 7686 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
imp 2004 7697
imp 2060 7698
all 7699
all 7700
imp 7701 89
imp 7677 7702
imp 7703 89
imp 7704 89
imp 2003 7705
imp 7706 89
= 562 7113
imp 7708 89
all 7709
imp 7710 89
imp 7711 2700
all 7712
all 7713
all 7714
all 7715
imp 7707 7716
imp 7669 7717
imp 7618 7718
imp 7609 7719
all 7720
all 7721
imp 1212 699
imp 3113 7723
all 7724
all 7725
* 1222 1440
s 7727
= 665 7728
imp 7729 89
all 7730
imp 7731 89
* 1 7728
+ 7733 112
= 2072 7734
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
imp 7732 7739
imp 7740 89
* 1239 1440
s 7742
= 169 7743
imp 7744 89
all 7745
imp 7746 89
* 1 7743
+ 7748 17
= 2072 7749
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
imp 7747 7754
imp 7755 89
* 1256 1440
s 7757
= 7 7758
imp 7759 89
all 7760
imp 7761 89
* 1 7758
+ 7763 5
= 2072 7764
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 7762 7769
imp 7770 89
imp 7771 89
imp 7756 7772
imp 7773 89
imp 7774 89
imp 7741 7775
imp 7776 89
= 169 3430
imp 7778 89
all 7779
imp 7780 89
+ 3435 17
= 2867 7782
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
imp 7781 7787
imp 7788 89
= 793 3445
imp 7790 89
all 7791
imp 7792 89
+ 3450 51
= 2867 7794
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
imp 7793 7799
imp 7800 89
= 665 3460
imp 7802 89
all 7803
imp 7804 89
+ 3465 112
= 2867 7806
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 7805 7811
imp 7812 89
imp 7813 89
imp 7801 7814
imp 7815 89
imp 7816 89
imp 7789 7817
imp 7818 89
imp 7819 89
imp 2008 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 2001 7825
imp 2004 7826
all 7827
* 1738 2874
s 7829
= 2065 7830
imp 7831 89
all 7832
imp 7833 89
v n17
* 1 7830
+ 7836 519
= 7835 7837
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
imp 7834 7842
imp 7843 89
* 1755 2874
s 7845
= 665 7846
imp 7847 89
all 7848
imp 7849 89
* 1 7846
+ 7851 112
= 7835 7852
imp 7853 89
all 7854
imp 7855 89
imp 7856 89
imp 7850 7857
imp 7858 89
* 1772 2874
s 7860
= 169 7861
imp 7862 89
all 7863
imp 7864 89
* 1 7861
+ 7866 17
= 7835 7867
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
imp 7865 7872
imp 7873 89
imp 7874 89
imp 7859 7875
imp 7876 89
imp 7877 89
imp 7844 7878
imp 7879 89
imp 7880 89
imp 2064 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
= 562 7830
imp 7887 89
all 7888
imp 7889 89
+ 7836 127
= 7835 7891
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
imp 7890 7896
imp 7897 89
= 169 7846
imp 7899 89
all 7900
imp 7901 89
+ 7851 17
= 7835 7903
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
imp 7902 7908
imp 7909 89
= 1361 7861
imp 7911 89
all 7912
imp 7913 89
+ 7866 364
= 7835 7915
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
imp 7914 7920
imp 7921 89
imp 7922 89
imp 7910 7923
imp 7924 89
imp 7925 89
imp 7898 7926
imp 7927 89
imp 7928 89
imp 2064 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
imp 7886 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
imp 2004 7940
imp 2060 7941
all 7942
all 7943
imp 7944 89
imp 7828 7945
imp 7946 89
imp 7947 89
imp 2003 7948
imp 7949 89
imp 7777 7950
imp 3121 7951
all 7952
all 7953
all 7954
all 7955
imp 7956 3312
imp 7726 7957
all 7958
all 7959
all 7960
imp 1449 5914
imp 3113 7962
all 7963
all 7964
* 1222 2072
s 7966
= 665 7967
imp 7968 89
all 7969
imp 7970 89
* 1 7967
+ 7972 112
= 2389 7973
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
imp 7971 7978
imp 7979 89
* 1239 2072
s 7981
= 169 7982
imp 7983 89
all 7984
imp 7985 89
* 1 7982
+ 7987 17
= 2389 7988
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
imp 7986 7993
imp 7994 89
* 1256 2072
s 7996
= 7 7997
imp 7998 89
all 7999
imp 8000 89
* 1 7997
+ 8002 5
= 2389 8003
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
imp 8001 8008
imp 8009 89
imp 8010 89
imp 7995 8011
imp 8012 89
imp 8013 89
imp 7980 8014
imp 8015 89
= 169 2869
imp 8017 89
all 8018
imp 8019 89
+ 2875 17
= 2874 8021
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
imp 8020 8026
imp 8027 89
= 793 2885
imp 8029 89
all 8030
imp 8031 89
+ 2890 51
= 2874 8033
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
imp 8032 8038
imp 8039 89
= 665 2900
imp 8041 89
all 8042
imp 8043 89
+ 2905 112
= 2874 8045
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
imp 8044 8050
imp 8051 89
imp 8052 89
imp 8040 8053
imp 8054 89
imp 8055 89
imp 8028 8056
imp 8057 89
imp 8058 89
imp 2008 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 2001 8064
imp 2004 8065
all 8066
* 1738 7835
s 8068
= 2065 8069
imp 8070 89
all 8071
imp 8072 89
v n18
* 1 8069
+ 8075 519
= 8074 8076
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
imp 8073 8081
imp 8082 89
* 1755 7835
s 8084
= 665 8085
imp 8086 89
all 8087
imp 8088 89
* 1 8085
+ 8090 112
= 8074 8091
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
imp 8089 8096
imp 8097 89
* 1772 7835
s 8099
= 169 8100
imp 8101 89
all 8102
imp 8103 89
* 1 8100
+ 8105 17
= 8074 8106
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
imp 8104 8111
imp 8112 89
imp 8113 89
imp 8098 8114
imp 8115 89
imp 8116 89
imp 8083 8117
imp 8118 89
imp 8119 89
imp 2064 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
= 562 8069
imp 8126 89
all 8127
imp 8128 89
+ 8075 127
= 8074 8130
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
imp 8129 8135
imp 8136 89
= 169 8085
imp 8138 89
all 8139
imp 8140 89
+ 8090 17
= 8074 8142
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
imp 8141 8147
imp 8148 89
= 1361 8100
imp 8150 89
all 8151
imp 8152 89
+ 8105 364
= 8074 8154
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
imp 8153 8159
imp 8160 89
imp 8161 89
imp 8149 8162
imp 8163 89
imp 8164 89
imp 8137 8165
imp 8166 89
imp 8167 89
imp 2064 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
imp 8125 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 2004 8179
imp 2060 8180
all 8181
all 8182
imp 8183 89
imp 8067 8184
imp 8185 89
imp 8186 89
imp 2003 8187
imp 8188 89
imp 8016 8189
imp 3121 8190
all 8191
all 8192
all 8193
all 8194
imp 8195 6216
imp 7965 8196
all 8197
all 8198
all 8199
all 8200
* 168 1440
s 8202
= 7 8203
imp 8204 89
all 8205
imp 8206 89
* 1 8203
+ 8208 5
= 2072 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 8207 8214
imp 8215 89
imp 8216 699
imp 3113 8217
all 8218
all 8219
* 1222 2389
s 8221
= 665 8222
imp 8223 89
all 8224
imp 8225 89
* 1 8222
+ 8227 112
= 2867 8228
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
imp 8226 8233
imp 8234 89
* 1239 2389
s 8236
= 169 8237
imp 8238 89
all 8239
imp 8240 89
* 1 8237
+ 8242 17
= 2867 8243
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
imp 8241 8248
imp 8249 89
* 1256 2389
s 8251
= 7 8252
imp 8253 89
all 8254
imp 8255 89
* 1 8252
+ 8257 5
= 2867 8258
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
imp 8256 8263
imp 8264 89
imp 8265 89
imp 8250 8266
imp 8267 89
imp 8268 89
imp 8235 8269
imp 8270 89
= 169 7830
imp 8272 89
all 8273
imp 8274 89
+ 7836 17
= 7835 8276
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
imp 8275 8281
imp 8282 89
= 793 7846
imp 8284 89
all 8285
imp 8286 89
+ 7851 51
= 7835 8288
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
imp 8287 8293
imp 8294 89
= 665 7861
imp 8296 89
all 8297
imp 8298 89
+ 7866 112
= 7835 8300
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
imp 8299 8305
imp 8306 89
imp 8307 89
imp 8295 8308
imp 8309 89
imp 8310 89
imp 8283 8311
imp 8312 89
imp 8313 89
imp 2008 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
imp 2001 8319
imp 2004 8320
all 8321
* 1738 8074
s 8323
= 2065 8324
imp 8325 89
all 8326
imp 8327 89
v n19
* 1 8324
+ 8330 519
= 8329 8331
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 8328 8336
imp 8337 89
* 1755 8074
s 8339
= 665 8340
imp 8341 89
all 8342
imp 8343 89
* 1 8340
+ 8345 112
= 8329 8346
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
imp 8344 8351
imp 8352 89
* 1772 8074
s 8354
= 169 8355
imp 8356 89
all 8357
imp 8358 89
* 1 8355
+ 8360 17
= 8329 8361
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
imp 8359 8366
imp 8367 89
imp 8368 89
imp 8353 8369
imp 8370 89
imp 8371 89
imp 8338 8372
imp 8373 89
imp 8374 89
imp 2064 8375
imp 8376 89
imp 8377 89
all 8378
imp 8379 89
= 562 8324
imp 8381 89
all 8382
imp 8383 89
+ 8330 127
= 8329 8385
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
imp 8384 8390
imp 8391 89
= 169 8340
imp 8393 89
all 8394
imp 8395 89
+ 8345 17
= 8329 8397
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
imp 8396 8402
imp 8403 89
= 1361 8355
imp 8405 89
all 8406
imp 8407 89
+ 8360 364
= 8329 8409
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
imp 8408 8414
imp 8415 89
imp 8416 89
imp 8404 8417
imp 8418 89
imp 8419 89
imp 8392 8420
imp 8421 89
imp 8422 89
imp 2064 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
imp 8380 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
imp 2004 8434
imp 2060 8435
all 8436
all 8437
imp 8438 89
imp 8322 8439
imp 8440 89
imp 8441 89
imp 2003 8442
imp 8443 89
imp 8271 8444
imp 3121 8445
all 8446
all 8447
all 8448
all 8449
imp 8450 3312
imp 8220 8451
all 8452
all 8453
all 8454
all 8455
all 8456
= 2389 1143
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
imp 1140 8462
imp 8463 89
imp 8464 699
imp 3113 8465
all 8466
all 8467
= 2874 2772
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
imp 2770 8473
imp 8474 89
= 2874 2787
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
imp 2785 8480
imp 8481 89
= 2874 2802
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
imp 2800 8487
imp 8488 89
imp 8489 89
imp 8482 8490
imp 8491 89
imp 8492 89
imp 8475 8493
imp 8494 89
= 8074 2820
imp 8496 89
all 8497
imp 8498 89
imp 8499 89
imp 2819 8500
imp 8501 89
= 8074 2832
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
imp 2831 8507
imp 8508 89
= 8074 2844
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
imp 2843 8514
imp 8515 89
imp 8516 89
imp 8509 8517
imp 8518 89
imp 8519 89
imp 8502 8520
imp 8521 89
imp 8522 89
imp 2008 8523
imp 8524 89
imp 8525 89
all 8526
imp 8527 89
imp 2001 8528
imp 2004 8529
all 8530
v n20
= 8532 2876
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
imp 2873 8537
imp 8538 89
= 8532 2891
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
imp 2889 8544
imp 8545 89
= 8532 2906
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
imp 2904 8551
imp 8552 89
imp 8553 89
imp 8546 8554
imp 8555 89
imp 8556 89
imp 8539 8557
imp 8558 89
imp 8559 89
imp 2064 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
= 8532 2930
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
imp 2929 8570
imp 8571 89
= 8532 2942
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
imp 2941 8577
imp 8578 89
= 8532 2954
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
imp 2953 8584
imp 8585 89
imp 8586 89
imp 8579 8587
imp 8588 89
imp 8589 89
imp 8572 8590
imp 8591 89
imp 8592 89
imp 2064 8593
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
imp 8565 8599
imp 8600 89
imp 8601 89
all 8602
imp 8603 89
imp 2004 8604
imp 2060 8605
all 8606
all 8607
imp 8608 89
imp 8531 8609
imp 8610 89
imp 8611 89
imp 2003 8612
imp 8613 89
imp 8495 8614
imp 3121 8615
all 8616
all 8617
all 8618
all 8619
imp 8620 3312
imp 8468 8621
all 8622
all 8623
all 8624
all 8625
all 8626
all 8627
spec 3321 127 4386
spec 8628 112 8629
spec 8457 5 8630
spec 8201 1 8631
spec 7961 168 8632
spec 7722 864 8633
spec 7605 0 8634
spec 7467 364 8635
mp 6733 8636 4386
mp 7335 8637 4386
mp 6790 8638 4386
mp 7276 8639 4386
mp 7323 4386 8640
mp 6790 8641 4386
intro 8642
mp 7325 7326 8643
intro 8644
mp 6718 7314 8645
intro 8646
mp 7312 7313 8647
intro 8648
intro 8649
= 0 864
= 216 1091
imp 8652 89
all 8653
imp 8654 89
spec 6416 864 6417
spec 220 512 4386
mp 8655 8656 8657
= 1 1091
refl 864
law 8660
subst 8659 864 0 4386 8661
mp 8651 8658 8662
intro 8663
dne 8664
intro 8665
mp 7175 4386 8666
= 7127 5356
imp 8668 89
all 8669
imp 8670 89
+ 5361 739
= 364 8672
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
imp 8671 8677
imp 8678 89
imp 8679 89
imp 5354 8680
imp 8681 89
imp 8682 89
imp 5339 8683
imp 8684 89
imp 8685 89
imp 7397 8686
imp 8687 89
imp 8688 89
all 8689
imp 8690 89
= 690 1
imp 7393 8692
spec 1727 519 4386
spec 8693 1 8694
mp 7176 8695 4386
subst 8691 519 1 8696 4386
intro 8697
intro 8698
gen 8699
mp 7207 4386 8700
gen 6426
mp 7270 8701 8702
intro 8703
mp 7273 8667 8704
intro 8705
mp 7276 8650 8706
intro 8707
= 665 222
imp 8709 89
all 8710
imp 8711 89
s 2691
* 8713 5
s 8714
= 2065 8715
imp 8716 89
all 8717
imp 8718 89
* 1 8715
+ 8720 519
= 17 8721
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
imp 8719 8726
imp 8727 89
+ 2691 51
s 8729
* 8730 5
s 8731
= 793 8732
imp 8733 89
all 8734
imp 8735 89
* 1 8732
+ 8737 51
= 17 8738
imp 8739 89
all 8740
imp 8741 89
imp 8742 89
imp 8736 8743
imp 8744 89
+ 2691 792
s 8746
* 8747 5
s 8748
= 1606 8749
imp 8750 89
all 8751
imp 8752 89
* 1 8749
+ 8754 512
= 17 8755
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
imp 8753 8760
imp 8761 89
imp 8762 89
imp 8745 8763
imp 8764 89
imp 8765 89
imp 8728 8766
imp 8767 89
imp 8768 89
imp 8712 8769
imp 8770 89
spec 7170 17 4386
spec 92 168 4386
mp 8712 4386 8773
* 8713 127
s 8775
= 2065 8776
imp 8777 89
all 8778
imp 8779 89
* 1 8776
+ 8781 519
= 364 8782
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
imp 8780 8787
imp 8788 89
* 8730 127
s 8790
= 793 8791
imp 8792 89
all 8793
imp 8794 89
* 1 8791
+ 8796 51
= 364 8797
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
imp 8795 8802
imp 8803 89
* 8747 127
s 8805
= 1606 8806
imp 8807 89
all 8808
imp 8809 89
* 1 8806
+ 8811 512
= 364 8812
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
imp 8810 8817
imp 8818 89
imp 8819 89
imp 8804 8820
imp 8821 89
imp 8822 89
imp 8789 8823
imp 8824 89
= 562 561
imp 8826 89
all 8827
imp 8828 89
= 4086 3128
imp 8830 89
all 8831
imp 8832 89
+ 3133 690
= 512 8834
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
imp 8833 8839
imp 8840 89
= 793 3143
imp 8842 89
all 8843
imp 8844 89
+ 3148 51
= 512 8846
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
imp 8845 8851
imp 8852 89
imp 8853 3172
imp 8854 89
imp 8855 89
imp 8841 8856
imp 8857 89
* 1222 17
s 8859
= 4086 8860
imp 8861 89
all 8862
imp 8863 89
* 1 8860
+ 8865 690
= 112 8866
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
imp 8864 8871
imp 8872 89
* 1239 17
s 8874
= 793 8875
imp 8876 89
all 8877
imp 8878 89
* 1 8875
+ 8880 51
= 112 8881
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
imp 8879 8886
imp 8887 89
* 1256 17
s 8889
= 7 8890
imp 8891 89
all 8892
imp 8893 89
* 1 8890
+ 8895 5
= 112 8896
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
imp 8894 8901
imp 8902 89
imp 8903 89
imp 8888 8904
imp 8905 89
imp 8906 89
imp 8873 8907
imp 8908 89
imp 8858 8909
imp 8829 8910
imp 7339 8911
= 1361 563
imp 8913 89
all 8914
imp 8915 89
* 1191 364
s 8917
* 8918 512
s 8919
= 7127 8920
imp 8921 89
all 8922
imp 8923 89
* 1 8920
+ 8925 739
= 519 8926
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
imp 8924 8931
imp 8932 89
+ 8917 51
s 8934
* 8935 512
s 8936
= 169 8937
imp 8938 89
all 8939
imp 8940 89
* 1 8937
+ 8942 17
= 519 8943
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
imp 8941 8948
imp 8949 89
+ 8917 792
s 8951
* 8952 512
s 8953
= 7 8954
imp 8955 89
all 8956
imp 8957 89
* 1 8954
+ 8959 5
= 519 8960
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
imp 8958 8965
imp 8966 89
imp 8967 89
imp 8950 8968
imp 8969 89
imp 8970 89
imp 8933 8971
imp 8972 89
* 8918 112
s 8974
= 7127 8975
imp 8976 89
all 8977
imp 8978 89
* 1 8975
+ 8980 739
= 127 8981
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
imp 8979 8986
imp 8987 89
* 8935 112
s 8989
= 169 8990
imp 8991 89
all 8992
imp 8993 89
* 1 8990
+ 8995 17
= 127 8996
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
imp 8994 9001
imp 9002 89
* 8952 112
s 9004
= 7 9005
imp 9006 89
all 9007
imp 9008 89
* 1 9005
+ 9010 5
= 127 9011
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
imp 9009 9016
imp 9017 89
imp 9018 89
imp 9003 9019
imp 9020 89
imp 9021 89
imp 8988 9022
imp 9023 89
imp 8973 9024
imp 8916 9025
imp 7471 9026
all 9027
= 1606 864
imp 9029 89
all 9030
imp 9031 89
* 1363 519
s 9033
= 665 9034
imp 9035 89
all 9036
imp 9037 89
* 1 9034
+ 9039 112
= 690 9040
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
imp 9038 9045
imp 9046 89
* 1380 519
s 9048
= 169 9049
imp 9050 89
all 9051
imp 9052 89
* 1 9049
+ 9054 17
= 690 9055
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
imp 9053 9060
imp 9061 89
* 1397 519
s 9063
= 7 9064
imp 9065 89
all 9066
imp 9067 89
* 1 9064
+ 9069 5
= 690 9070
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
imp 9068 9075
imp 9076 89
imp 9077 89
imp 9062 9078
imp 9079 89
imp 9080 89
imp 9047 9081
imp 9082 89
* 1363 127
s 9084
= 665 9085
imp 9086 89
all 9087
imp 9088 89
* 1 9085
+ 9090 112
= 364 9091
imp 9092 89
all 9093
imp 9094 89
imp 9095 89
imp 9089 9096
imp 9097 89
* 1380 127
s 9099
= 169 9100
imp 9101 89
all 9102
imp 9103 89
* 1 9100
+ 9105 17
= 364 9106
imp 9107 89
all 9108
imp 9109 89
imp 9110 89
imp 9104 9111
imp 9112 89
* 1397 127
s 9114
= 7 9115
imp 9116 89
all 9117
imp 9118 89
* 1 9115
+ 9120 5
= 364 9121
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
imp 9119 9126
imp 9127 89
imp 9128 89
imp 9113 9129
imp 9130 89
imp 9131 89
imp 9098 9132
imp 9133 89
imp 9083 9134
imp 9032 9135
imp 7609 9136
all 9137
all 9138
* 1191 6882
= 169 9140
imp 9141 89
all 9142
imp 9143 89
imp 9144 7723
all 9145
all 9146
imp 1277 3177
imp 7330 9148
imp 9147 9149
all 9150
all 9151
all 9152
imp 1449 748
imp 1196 9154
all 9155
all 9156
imp 1521 1328
imp 1220 9158
imp 9157 9159
all 9160
all 9161
all 9162
all 9163
= 1141 741
imp 9165 89
all 9166
imp 9167 89
imp 9168 89
imp 738 9169
imp 9170 89
imp 8216 9171
imp 1196 9172
all 9173
all 9174
imp 3377 5092
imp 1220 9176
imp 9175 9177
all 9178
all 9179
all 9180
all 9181
all 9182
* 168 2072
s 9184
= 7 9185
imp 9186 89
all 9187
imp 9188 89
* 1 9185
+ 9190 5
= 2389 9191
imp 9192 89
all 9193
imp 9194 89
imp 9195 89
imp 9189 9196
imp 9197 89
imp 9198 748
imp 1196 9199
all 9200
all 9201
imp 2815 1328
imp 1220 9203
imp 9202 9204
all 9205
all 9206
all 9207
all 9208
all 9209
all 9210
= 2867 1205
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
imp 1202 9216
imp 9217 89
imp 9218 748
imp 1196 9219
all 9220
all 9221
= 2072 1230
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
imp 1228 9227
imp 9228 89
= 2072 1247
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
imp 1245 9234
imp 9235 89
= 2072 1264
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
imp 1262 9241
imp 9242 89
imp 9243 89
imp 9236 9244
imp 9245 89
imp 9246 89
imp 9229 9247
imp 9248 89
imp 9249 1328
imp 1220 9250
imp 9222 9251
all 9252
all 9253
all 9254
all 9255
all 9256
all 9257
all 9258
spec 1339 127 4386
spec 9259 112 9260
spec 9211 5 9261
spec 9183 1 9262
spec 9164 168 9263
spec 9153 17 9264
spec 9139 512 9265
spec 9028 51 9266
spec 8912 364 9267
mp 6733 9268 4386
mp 8712 9269 8773
mp 8825 9270 4386
mp 8768 8774 9271
intro 9272
mp 8771 8772 9273
intro 9274
mp 7172 8708 9275
intro 9276
mp 6790 4386 4386
intro 9278
intro 9279
mp 6792 4386 9280
intro 9281
dne 9282
mp 6790 9277 9283
intro 9284
mp 6733 4386 4386
intro 9286
intro 9287
mp 6792 4386 9288
intro 9289
dne 9290
mp 6733 9285 9291
intro 9292
mp 6793 9293 4386
mp 7157 4386 9294
intro 9295
gen 9296
mp 6795 4386 9297
intro 9298
dne 9299
mp 7111 4386 9300
intro 9301
gen 9302
mp 6798 7069 9303
intro 9304
dne 9305
intro 9306
mp 3733 4386 4386
intro 9308
intro 9309
mp 3735 4386 9310
intro 9311
dne 9312
mp 3733 9307 9313
intro 9314
mp 3560 4386 4386
intro 9316
intro 9317
mp 3735 4386 9318
intro 9319
dne 9320
mp 3560 9315 9321
intro 9322
mp 3736 9323 4386
mp 6724 4386 9324
intro 9325
gen 9326
mp 3738 4386 9327
intro 9328
dne 9329
mp 6680 4386 9330
intro 9331
gen 9332
mp 3741 4386 9333
intro 9334
dne 9335
mp 6650 4386 9336
intro 9337
gen 9338
mp 3744 4386 9339
intro 9340
dne 9341
intro 9342
gen 9343
gen 9344
mp 3945 4386 9345
= 3793 3577
imp 9347 89
all 9348
imp 9349 89
+ 3582 1091
= 112 9351
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
imp 9350 9356
imp 9357 89
imp 9358 3871
imp 9359 89
imp 9360 89
imp 6694 9361
imp 9362 89
imp 9363 89
imp 3560 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
all 9373
imp 9374 89
= 6682 3577
imp 9376 89
all 9377
imp 9378 89
+ 3582 3301
= 112 9380
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
imp 9379 9385
imp 9386 89
imp 9387 6663
imp 9388 89
imp 9389 89
imp 7081 9390
imp 9391 89
imp 9392 89
imp 3560 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
= 6884 3577
imp 9405 89
all 9406
imp 9407 89
+ 3582 6882
= 112 9409
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
imp 9408 9414
imp 9415 89
imp 9416 6707
imp 9417 89
imp 9418 89
imp 7126 9419
imp 9420 89
imp 9421 89
imp 3560 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
all 9428
imp 9429 89
imp 9430 89
all 9431
imp 9432 89
= 7236 3562
imp 9434 89
all 9435
imp 9436 89
+ 3567 1141
= 112 9438
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
imp 9437 9443
imp 9444 89
imp 4167 6707
imp 9446 89
imp 9447 89
imp 9445 9448
imp 9449 89
imp 9450 89
imp 3560 9451
imp 9452 89
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
all 9460
= 7215 3562
imp 9462 89
all 9463
imp 9464 89
+ 3567 7213
= 112 9466
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
imp 9465 9471
imp 9472 89
= 7114 3577
imp 9474 89
all 9475
imp 9476 89
+ 3582 7112
= 112 9478
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
imp 9477 9483
imp 9484 89
imp 9485 7094
imp 9486 89
imp 9487 89
imp 9473 9488
imp 9489 89
imp 9490 89
imp 3560 9491
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
= 7413 3562
imp 9503 89
all 9504
imp 9505 89
+ 3567 7411
= 112 9507
imp 9508 89
all 9509
imp 9510 89
imp 9511 89
imp 9506 9512
imp 9513 89
= 7215 3577
imp 9515 89
all 9516
imp 9517 89
+ 3582 7213
= 112 9519
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
imp 9518 9524
imp 9525 89
imp 9526 7140
imp 9527 89
imp 9528 89
imp 9514 9529
imp 9530 89
imp 9531 89
imp 3560 9532
imp 9533 89
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
all 9541
imp 9542 89
= 7550 3562
imp 9544 89
all 9545
imp 9546 89
+ 3567 7548
= 112 9548
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
imp 9547 9553
imp 9554 89
= 7413 3577
imp 9556 89
all 9557
imp 9558 89
+ 3582 7411
= 112 9560
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
imp 9559 9565
imp 9566 89
= 7236 3592
imp 9568 89
all 9569
imp 9570 89
+ 3597 1141
= 112 9572
imp 9573 89
all 9574
imp 9575 89
imp 9576 89
imp 9571 9577
imp 9578 89
imp 9579 89
imp 9567 9580
imp 9581 89
imp 9582 89
imp 9555 9583
imp 9584 89
imp 9585 89
imp 3560 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
+ 6951 17
s 9598
* 9599 112
s 9600
= 7 9601
imp 9602 89
all 9603
imp 9604 89
* 1 9601
+ 9606 5
= 127 9607
imp 9608 89
all 9609
imp 9610 89
imp 9611 89
imp 9605 9612
imp 9613 89
imp 528 9614
imp 6729 9615
all 9616
all 9617
imp 9618 89
imp 6958 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
all 9625
imp 9144 7026
all 9627
all 9628
+ 9140 17
s 9630
* 9631 112
s 9632
= 7 9633
imp 9634 89
all 9635
imp 9636 89
* 1 9633
+ 9638 5
= 127 9639
imp 9640 89
all 9641
imp 9642 89
imp 9643 89
imp 9637 9644
imp 9645 89
imp 699 9646
imp 511 9647
all 9648
all 9649
imp 9650 89
imp 9629 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
* 1191 193
imp 1449 264
imp 683 9661
all 9662
all 9663
imp 748 1171
imp 511 9665
all 9666
all 9667
imp 9668 89
imp 9664 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
all 9675
imp 9676 89
all 9677
imp 8216 264
imp 683 9679
all 9680
all 9681
= 1141 692
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
imp 689 9687
imp 9688 89
imp 9689 1171
imp 511 9690
all 9691
all 9692
imp 9693 89
imp 9682 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
all 9702
all 9703
imp 9198 264
imp 683 9705
all 9706
all 9707
imp 9708 1176
imp 9709 89
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
all 9714
imp 9715 89
all 9716
all 9717
all 9718
= 2867 1143
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
imp 1140 9724
imp 9725 89
imp 9726 264
imp 683 9727
all 9728
all 9729
imp 9730 1176
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
all 9736
imp 9737 89
all 9738
all 9739
all 9740
all 9741
spec 1189 364 4386
spec 9742 127 9743
spec 9719 17 9744
spec 9704 5 9745
spec 9678 6734 9746
spec 9659 9660 9747
s 2389
s 9749
+ 9750 1
= 9751 3562
imp 9752 89
all 9753
imp 9754 89
+ 3567 9749
= 112 9756
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
imp 9755 9761
imp 9762 89
= 7550 3577
imp 9764 89
all 9765
imp 9766 89
+ 3582 7548
= 112 9768
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
imp 9767 9773
imp 9774 89
+ 7213 1
= 9776 3592
imp 9777 89
all 9778
imp 9779 89
+ 3597 1203
= 112 9781
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
imp 9780 9786
imp 9787 89
imp 9788 89
imp 9775 9789
imp 9790 89
imp 9791 89
imp 9763 9792
imp 9793 89
imp 9794 89
imp 3560 9795
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
s 2867
s 9807
+ 9808 1
= 9809 3562
imp 9810 89
all 9811
imp 9812 89
+ 3567 9807
= 112 9814
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
imp 9813 9819
imp 9820 89
= 9751 3577
imp 9822 89
all 9823
imp 9824 89
+ 3582 9749
= 112 9826
imp 9827 89
all 9828
imp 9829 89
imp 9830 89
imp 9825 9831
imp 9832 89
+ 7411 1
= 9834 3592
imp 9835 89
all 9836
imp 9837 89
+ 3597 1440
= 112 9839
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
imp 9838 9844
imp 9845 89
imp 9846 89
imp 9833 9847
imp 9848 89
imp 9849 89
imp 9821 9850
imp 9851 89
imp 9852 89
imp 3560 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
+ 7112 1091
= 562 9865
imp 9866 89
all 9867
imp 9868 89
imp 9869 3903
all 9870
all 9871
all 9872
all 9873
= 7413 1365
imp 9875 89
all 9876
imp 9877 89
+ 1370 7411
= 17 9879
imp 9880 89
all 9881
imp 9882 89
imp 9883 89
imp 9878 9884
imp 9885 89
= 9776 1382
imp 9887 89
all 9888
imp 9889 89
+ 1387 1203
= 17 9891
imp 9892 89
all 9893
imp 9894 89
imp 9895 89
imp 9890 9896
imp 9897 89
= 7236 1399
imp 9899 89
all 9900
imp 9901 89
+ 1404 1141
= 17 9903
imp 9904 89
all 9905
imp 9906 89
imp 9907 89
imp 9902 9908
imp 9909 89
imp 9910 89
imp 9898 9911
imp 9912 89
imp 9913 89
imp 9886 9914
imp 9915 89
+ 864 112
* 1191 9917
s 9918
* 9919 5
s 9920
= 9834 9921
imp 9922 89
all 9923
imp 9924 89
* 1 9921
+ 9926 1440
= 17 9927
imp 9928 89
all 9929
imp 9930 89
imp 9931 89
imp 9925 9932
imp 9933 89
+ 9918 51
s 9935
* 9936 5
s 9937
= 7236 9938
imp 9939 89
all 9940
imp 9941 89
* 1 9938
+ 9943 1141
= 17 9944
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
imp 9942 9949
imp 9950 89
+ 9918 792
s 9952
* 9953 5
s 9954
= 7127 9955
imp 9956 89
all 9957
imp 9958 89
* 1 9955
+ 9960 739
= 17 9961
imp 9962 89
all 9963
imp 9964 89
imp 9965 89
imp 9959 9966
imp 9967 89
imp 9968 89
imp 9951 9969
imp 9970 89
imp 9971 89
imp 9934 9972
imp 9973 89
* 1191 9865
= 169 9975
imp 9976 89
all 9977
imp 9978 89
imp 2735 264
imp 9979 9980
all 9981
all 9982
+ 3301 563
* 1191 9984
s 9985
* 9986 5
s 9987
= 9751 9988
imp 9989 89
all 9990
imp 9991 89
* 1 9988
+ 9993 9749
= 17 9994
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
imp 9992 9999
imp 10000 89
+ 9985 51
s 10002
* 10003 5
s 10004
= 7550 10005
imp 10006 89
all 10007
imp 10008 89
* 1 10005
+ 10010 7548
= 17 10011
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
imp 10009 10016
imp 10017 89
+ 9985 792
s 10019
* 10020 5
s 10021
= 9776 10022
imp 10023 89
all 10024
imp 10025 89
* 1 10022
+ 10027 1203
= 17 10028
imp 10029 89
all 10030
imp 10031 89
imp 10032 89
imp 10026 10033
imp 10034 89
imp 10035 89
imp 10018 10036
imp 10037 89
imp 10038 89
imp 10001 10039
imp 10040 89
imp 10041 89
imp 9983 10042
imp 10043 89
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
all 10048
+ 7213 3301
* 1191 10050
= 169 10051
imp 10052 89
all 10053
imp 10054 89
imp 10055 6730
all 10056
all 10057
+ 6882 864
* 1191 10059
s 10060
* 10061 5
s 10062
= 9809 10063
imp 10064 89
all 10065
imp 10066 89
* 1 10063
+ 10068 9807
= 17 10069
imp 10070 89
all 10071
imp 10072 89
imp 10073 89
imp 10067 10074
imp 10075 89
+ 10060 51
s 10077
* 10078 5
s 10079
= 9751 10080
imp 10081 89
all 10082
imp 10083 89
* 1 10080
+ 10085 9749
= 17 10086
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
imp 10084 10091
imp 10092 89
+ 10060 792
s 10094
* 10095 5
s 10096
= 665 10097
imp 10098 89
all 10099
imp 10100 89
* 1 10097
+ 10102 112
= 17 10103
imp 10104 89
all 10105
imp 10106 89
imp 10107 89
imp 10101 10108
imp 10109 89
imp 10110 89
imp 10093 10111
imp 10112 89
imp 10113 89
imp 10076 10114
imp 10115 89
imp 10116 89
imp 10058 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
+ 7411 6882
* 1191 10126
= 169 10127
imp 10128 89
all 10129
imp 10130 89
imp 10131 700
all 10132
all 10133
s 2874
s 10135
+ 10136 1
s 9975
* 10138 5
s 10139
= 10137 10140
imp 10141 89
all 10142
imp 10143 89
* 1 10140
+ 10145 10135
= 17 10146
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
imp 10144 10151
imp 10152 89
+ 9975 51
s 10154
* 10155 5
s 10156
= 562 10157
imp 10158 89
all 10159
imp 10160 89
* 1 10157
+ 10162 127
= 17 10163
imp 10164 89
all 10165
imp 10166 89
imp 10167 89
imp 10161 10168
imp 10169 89
+ 9975 792
s 10171
* 10172 5
s 10173
= 665 10174
imp 10175 89
all 10176
imp 10177 89
* 1 10174
+ 10179 112
= 17 10180
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
imp 10178 10185
imp 10186 89
imp 10187 89
imp 10170 10188
imp 10189 89
imp 10190 89
imp 10153 10191
imp 10192 89
imp 10193 89
imp 10134 10194
imp 10195 89
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
all 10202
+ 7548 7112
* 1191 10204
= 169 10205
imp 10206 89
all 10207
imp 10208 89
imp 10209 6878
all 10210
all 10211
s 10051
* 10213 5
s 10214
= 1361 10215
imp 10216 89
all 10217
imp 10218 89
* 1 10215
+ 10220 364
= 17 10221
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
imp 10219 10226
imp 10227 89
+ 10051 51
s 10229
* 10230 5
s 10231
= 562 10232
imp 10233 89
all 10234
imp 10235 89
* 1 10232
+ 10237 127
= 17 10238
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
imp 10236 10243
imp 10244 89
+ 10051 792
s 10246
* 10247 5
s 10248
= 665 10249
imp 10250 89
all 10251
imp 10252 89
* 1 10249
+ 10254 112
= 17 10255
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
imp 10253 10260
imp 10261 89
imp 10262 89
imp 10245 10263
imp 10264 89
imp 10265 89
imp 10228 10266
imp 10267 89
imp 10268 89
imp 10212 10269
imp 10270 89
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
all 10277
all 10278
+ 563 168
= 1203 1143
imp 10281 89
all 10282
imp 10283 89
imp 10284 89
imp 1140 10285
imp 10286 89
imp 10287 264
imp 1357 10288
all 10289
all 10290
imp 10291 1419
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
all 10299
all 10300
all 10301
all 10302
spec 1432 5 4386
spec 10303 1 10304
spec 1430 10280 10305
spec 10279 7213 10306
spec 10203 7112 10307
spec 10125 690 10308
= 10137 3562
imp 10310 89
all 10311
imp 10312 89
+ 3567 10135
= 112 10314
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
imp 10313 10319
imp 10320 89
= 9809 3577
imp 10322 89
all 10323
imp 10324 89
+ 3582 9807
= 112 10326
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
imp 10325 10331
imp 10332 89
+ 7548 1
= 10334 3592
imp 10335 89
all 10336
imp 10337 89
+ 3597 2072
= 112 10339
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
imp 10338 10344
imp 10345 89
imp 10346 89
imp 10333 10347
imp 10348 89
imp 10349 89
imp 10321 10350
imp 10351 89
imp 10352 89
imp 3560 10353
imp 10354 89
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
all 10362
imp 10363 89
s 7835
s 10365
+ 10366 1
= 10367 3562
imp 10368 89
all 10369
imp 10370 89
+ 3567 10365
= 112 10372
imp 10373 89
all 10374
imp 10375 89
imp 10376 89
imp 10371 10377
imp 10378 89
= 10137 3577
imp 10380 89
all 10381
imp 10382 89
+ 3582 10135
= 112 10384
imp 10385 89
all 10386
imp 10387 89
imp 10388 89
imp 10383 10389
imp 10390 89
+ 9749 1
= 10392 3592
imp 10393 89
all 10394
imp 10395 89
+ 3597 2389
= 112 10397
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
imp 10396 10402
imp 10403 89
imp 10404 89
imp 10391 10405
imp 10406 89
imp 10407 89
imp 10379 10408
imp 10409 89
imp 10410 89
imp 3560 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
all 10420
imp 10421 89
= 7 10059
imp 10423 89
all 10424
imp 10425 89
= 10392 3577
imp 10427 89
all 10428
imp 10429 89
+ 3582 2389
= 112 10431
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
imp 10430 10436
imp 10437 89
imp 10438 10347
imp 10439 89
imp 10440 89
imp 9821 10441
imp 10442 89
imp 10443 89
imp 10426 10444
imp 10445 89
imp 10446 89
all 10447
imp 10448 89
+ 9807 1
= 10450 3562
imp 10451 89
all 10452
imp 10453 89
+ 3567 2867
= 112 10455
imp 10456 89
all 10457
imp 10458 89
imp 10459 89
imp 10454 10460
imp 10461 89
= 10334 3577
imp 10463 89
all 10464
imp 10465 89
+ 3582 2072
= 112 10467
imp 10468 89
all 10469
imp 10470 89
imp 10471 89
imp 10466 10472
imp 10473 89
imp 10474 9847
imp 10475 89
imp 10476 89
imp 10462 10477
imp 10478 89
imp 10479 89
imp 10426 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
imp 10449 10486
imp 10487 89
= 7 9865
imp 10489 89
all 10490
imp 10491 89
= 10137 4884
imp 10493 89
all 10494
imp 10495 89
+ 4889 10135
= 127 10497
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
imp 10496 10502
imp 10503 89
= 10450 4899
imp 10505 89
all 10506
imp 10507 89
+ 4904 2867
= 127 10509
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
imp 10508 10514
imp 10515 89
= 169 4914
imp 10517 89
all 10518
imp 10519 89
+ 4919 17
= 127 10521
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
imp 10520 10526
imp 10527 89
imp 10528 89
imp 10516 10529
imp 10530 89
imp 10531 89
imp 10504 10532
imp 10533 89
imp 10534 89
imp 10492 10535
imp 10536 89
imp 10537 89
all 10538
imp 10539 89
+ 10135 1
= 10541 4884
imp 10542 89
all 10543
imp 10544 89
+ 4889 2874
= 127 10546
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
imp 10545 10551
imp 10552 89
= 169 4899
imp 10554 89
all 10555
imp 10556 89
+ 4904 17
= 127 10558
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
imp 10557 10563
imp 10564 89
= 10334 4914
imp 10566 89
all 10567
imp 10568 89
+ 4919 2072
= 127 10570
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
imp 10569 10575
imp 10576 89
imp 10577 89
imp 10565 10578
imp 10579 89
imp 10580 89
imp 10553 10581
imp 10582 89
imp 10583 89
imp 10492 10584
imp 10585 89
imp 10586 89
all 10587
imp 10588 89
imp 10589 89
imp 10540 10590
imp 10591 89
imp 10592 89
all 10593
imp 10594 89
= 7548 0
= 1141 7412
imp 10596 10597
= 9749 193
imp 4912 10578
imp 10600 89
imp 10601 89
imp 4897 10602
imp 10603 89
imp 10604 89
imp 10492 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
imp 10596 10610
imp 10599 10611
all 10612
= 9807 6
= 7 10126
imp 10615 89
all 10616
imp 10617 89
s 8074
s 10619
+ 10620 1
= 10621 4946
imp 10622 89
all 10623
imp 10624 89
+ 4951 10619
= 512 10626
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
imp 10625 10631
imp 10632 89
imp 10633 4993
imp 10634 89
imp 10635 89
imp 10618 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
= 10450 4976
imp 10642 89
all 10643
imp 10644 89
+ 4981 2867
= 512 10646
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
imp 10645 10651
imp 10652 89
imp 10653 89
imp 5025 10654
imp 10655 89
imp 10656 89
imp 5013 10657
imp 10658 89
imp 10659 89
imp 10618 10660
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
imp 10665 89
imp 10641 10666
imp 10667 89
imp 10668 89
all 10669
imp 10670 89
imp 10599 10671
imp 10614 10672
all 10673
all 10674
imp 10675 89
imp 10613 10676
imp 10677 89
imp 10678 89
imp 10598 10679
imp 10680 89
= 127 10314
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
imp 10313 10686
imp 10687 89
= 127 10326
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
imp 10325 10693
imp 10694 89
= 127 10339
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
imp 10338 10700
imp 10701 89
imp 10702 89
imp 10695 10703
imp 10704 89
imp 10705 89
imp 10688 10706
imp 10707 89
imp 10708 89
imp 5216 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
all 10715
imp 10716 89
spec 10420 5 4386
spec 10715 1 4386
s 10126
= 562 10720
imp 10721 89
all 10722
imp 10723 89
imp 10724 3903
all 10725
all 10726
all 10727
all 10728
imp 10729 10042
imp 10730 89
+ 1091 561
spec 9856 10732 4386
= 562 10126
imp 10734 89
all 10735
imp 10736 89
imp 10737 3092
all 10738
all 10739
all 10740
all 10741
imp 10055 2696
all 10743
all 10744
= 562 10204
imp 10746 89
all 10747
imp 10748 89
imp 10749 2700
all 10750
all 10751
all 10752
all 10753
* 10061 17
s 10755
= 9809 10756
imp 10757 89
all 10758
imp 10759 89
* 1 10756
+ 10761 9807
= 112 10762
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
imp 10760 10767
imp 10768 89
* 10078 17
s 10770
= 9751 10771
imp 10772 89
all 10773
imp 10774 89
* 1 10771
+ 10776 9749
= 112 10777
imp 10778 89
all 10779
imp 10780 89
imp 10781 89
imp 10775 10782
imp 10783 89
* 10095 17
s 10785
= 7 10786
imp 10787 89
all 10788
imp 10789 89
* 1 10786
+ 10791 5
= 112 10792
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
imp 10790 10797
imp 10798 89
imp 10799 89
imp 10784 10800
imp 10801 89
imp 10802 89
imp 10769 10803
imp 10804 89
= 9749 0
= 1 7549
imp 10806 10807
= 9807 193
= 7 10050
imp 10810 89
all 10811
imp 10812 89
imp 10813 5376
imp 10814 89
imp 10815 89
all 10816
imp 10817 89
imp 10806 10818
imp 10809 10819
all 10820
= 10135 6
= 7 10204
imp 10823 89
all 10824
imp 10825 89
s 8329
s 10827
+ 10828 1
= 10829 5387
imp 10830 89
all 10831
imp 10832 89
+ 5392 10827
= 519 10834
imp 10835 89
all 10836
imp 10837 89
imp 10838 89
imp 10833 10839
imp 10840 89
imp 10841 5434
imp 10842 89
imp 10843 89
imp 10826 10844
imp 10845 89
imp 10846 89
all 10847
imp 10848 89
imp 10826 5485
imp 10850 89
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
imp 10849 10855
imp 10856 89
imp 10857 89
all 10858
imp 10859 89
imp 10809 10860
imp 10822 10861
all 10862
all 10863
imp 10864 89
imp 10821 10865
imp 10866 89
imp 10867 89
imp 10808 10868
imp 10869 89
s 10204
= 562 10871
imp 10872 89
all 10873
imp 10874 89
imp 10875 2706
all 10876
all 10877
all 10878
all 10879
imp 10870 10880
imp 10805 10881
imp 10754 10882
imp 10745 10883
imp 699 2735
imp 10131 10885
all 10886
all 10887
+ 9749 7213
= 562 10889
imp 10890 89
all 10891
imp 10892 89
imp 10893 2996
all 10894
all 10895
all 10896
all 10897
* 10138 112
s 10899
= 10137 10900
imp 10901 89
all 10902
imp 10903 89
* 1 10900
+ 10905 10135
= 127 10906
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
imp 10904 10911
imp 10912 89
* 10155 112
s 10914
= 169 10915
imp 10916 89
all 10917
imp 10918 89
* 1 10915
+ 10920 17
= 127 10921
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
imp 10919 10926
imp 10927 89
* 10172 112
s 10929
= 7 10930
imp 10931 89
all 10932
imp 10933 89
* 1 10930
+ 10935 5
= 127 10936
imp 10937 89
all 10938
imp 10939 89
imp 10940 89
imp 10934 10941
imp 10942 89
imp 10943 89
imp 10928 10944
imp 10945 89
imp 10946 89
imp 10913 10947
imp 10948 89
= 9807 0
imp 10950 2002
= 10135 193
imp 10618 5614
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
imp 2001 10957
imp 10952 10958
all 10959
= 10365 6
= 7 10889
imp 10962 89
all 10963
imp 10964 89
s 8532
s 10966
+ 10967 1
= 10968 1801
imp 10969 89
all 10970
imp 10971 89
+ 1806 10966
= 690 10973
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
imp 10972 10978
imp 10979 89
imp 10980 1848
imp 10981 89
imp 10982 89
imp 10965 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
imp 10965 5673
imp 10989 89
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
imp 10988 10994
imp 10995 89
imp 10996 89
all 10997
imp 10998 89
imp 2004 10999
imp 10961 11000
all 11001
all 11002
imp 11003 89
imp 10960 11004
imp 11005 89
imp 11006 89
imp 10951 11007
imp 11008 89
s 10889
= 562 11010
imp 11011 89
all 11012
imp 11013 89
imp 11014 3092
all 11015
all 11016
all 11017
all 11018
imp 11009 11019
imp 10949 11020
imp 10898 11021
imp 10888 11022
all 11023
imp 10209 749
all 11025
all 11026
+ 9807 7411
= 562 11028
imp 11029 89
all 11030
imp 11031 89
imp 11032 3550
all 11033
all 11034
all 11035
all 11036
* 10213 127
s 11038
= 665 11039
imp 11040 89
all 11041
imp 11042 89
* 1 11039
+ 11044 112
= 364 11045
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
imp 11043 11050
imp 11051 89
* 10230 127
s 11053
= 169 11054
imp 11055 89
all 11056
imp 11057 89
* 1 11054
+ 11059 17
= 364 11060
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
imp 11058 11065
imp 11066 89
* 10247 127
s 11068
= 7 11069
imp 11070 89
all 11071
imp 11072 89
* 1 11069
+ 11074 5
= 364 11075
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
imp 11073 11080
imp 11081 89
imp 11082 89
imp 11067 11083
imp 11084 89
imp 11085 89
imp 11052 11086
imp 11087 89
imp 10826 5802
imp 11089 89
imp 11090 89
all 11091
imp 11092 89
imp 2001 11093
imp 2004 11094
all 11095
= 7 11028
imp 11097 89
all 11098
imp 11099 89
imp 11100 5825
imp 11101 89
imp 11102 89
all 11103
imp 11104 89
imp 11100 5861
imp 11106 89
imp 11107 89
all 11108
imp 11109 89
imp 11110 89
imp 11105 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
imp 2004 11116
imp 2060 11117
all 11118
all 11119
imp 11120 89
imp 11096 11121
imp 11122 89
imp 11123 89
imp 2003 11124
imp 11125 89
s 11028
= 562 11127
imp 11128 89
all 11129
imp 11130 89
imp 11131 2700
all 11132
all 11133
all 11134
all 11135
imp 11126 11136
imp 11088 11137
imp 11037 11138
imp 11027 11139
all 11140
all 11141
imp 1212 5914
imp 3113 11143
all 11144
all 11145
imp 7956 6216
imp 11146 11147
all 11148
all 11149
all 11150
all 11151
imp 1449 699
imp 3113 11153
all 11154
all 11155
imp 8195 3312
imp 11156 11157
all 11158
all 11159
all 11160
all 11161
all 11162
= 2072 1143
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
imp 1140 11168
imp 11169 89
imp 11170 699
imp 3113 11171
all 11172
all 11173
= 2867 2772
imp 11175 89
all 11176
imp 11177 89
imp 11178 89
imp 2770 11179
imp 11180 89
= 2867 2787
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
imp 2785 11186
imp 11187 89
= 2867 2802
imp 11189 89
all 11190
imp 11191 89
imp 11192 89
imp 2800 11193
imp 11194 89
imp 11195 89
imp 11188 11196
imp 11197 89
imp 11198 89
imp 11181 11199
imp 11200 89
= 7835 2820
imp 11202 89
all 11203
imp 11204 89
imp 11205 89
imp 2819 11206
imp 11207 89
= 7835 2832
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
imp 2831 11213
imp 11214 89
= 7835 2844
imp 11216 89
all 11217
imp 11218 89
imp 11219 89
imp 2843 11220
imp 11221 89
imp 11222 89
imp 11215 11223
imp 11224 89
imp 11225 89
imp 11208 11226
imp 11227 89
imp 11228 89
imp 2008 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 2001 11234
imp 2004 11235
all 11236
= 8329 2876
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
imp 2873 11242
imp 11243 89
= 8329 2891
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
imp 2889 11249
imp 11250 89
= 8329 2906
imp 11252 89
all 11253
imp 11254 89
imp 11255 89
imp 2904 11256
imp 11257 89
imp 11258 89
imp 11251 11259
imp 11260 89
imp 11261 89
imp 11244 11262
imp 11263 89
imp 11264 89
imp 2064 11265
imp 11266 89
imp 11267 89
all 11268
imp 11269 89
= 8329 2930
imp 11271 89
all 11272
imp 11273 89
imp 11274 89
imp 2929 11275
imp 11276 89
= 8329 2942
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
imp 2941 11282
imp 11283 89
= 8329 2954
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
imp 2953 11289
imp 11290 89
imp 11291 89
imp 11284 11292
imp 11293 89
imp 11294 89
imp 11277 11295
imp 11296 89
imp 11297 89
imp 2064 11298
imp 11299 89
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
imp 11270 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
imp 2004 11309
imp 2060 11310
all 11311
all 11312
imp 11313 89
imp 11237 11314
imp 11315 89
imp 11316 89
imp 2003 11317
imp 11318 89
imp 11201 11319
imp 3121 11320
all 11321
all 11322
all 11323
all 11324
imp 11325 3312
imp 11174 11326
all 11327
all 11328
all 11329
all 11330
all 11331
all 11332
spec 3321 112 4386
spec 11333 17 11334
spec 11163 5 11335
spec 11152 1 11336
spec 3317 10732 11337
spec 11142 7548 11338
spec 11024 7411 11339
spec 10884 1141 11340
mp 9983 11341 4386
mp 10742 11342 4386
mp 10041 11343 4386
mp 10681 11344 4386
mp 10729 4386 11345
mp 10041 11346 4386
intro 11347
mp 10731 10733 11348
intro 11349
mp 9858 10719 11350
intro 11351
mp 10717 10718 11352
intro 11353
intro 11354
= 0 7548
= 216 9749
imp 11357 89
all 11358
imp 11359 89
spec 6416 7548 6417
spec 220 2072 4386
mp 11360 11361 11362
= 1 9749
refl 7548
law 11365
subst 11364 7548 0 4386 11366
mp 11356 11363 11367
intro 11368
dne 11369
intro 11370
mp 10598 4386 11371
intro 11371
gen 11373
mp 10613 4386 11374
= 1361 5387
imp 11376 89
all 11377
imp 11378 89
+ 5392 364
= 519 11380
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
imp 11379 11385
imp 11386 89
= 10541 5417
imp 11388 89
all 11389
imp 11390 89
+ 5422 2874
= 519 11392
imp 11393 89
all 11394
imp 11395 89
imp 11396 89
imp 11391 11397
imp 11398 89
imp 11399 89
imp 5466 11400
imp 11401 89
imp 11402 89
imp 11387 11403
imp 11404 89
imp 11405 89
imp 10826 11406
imp 11407 89
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
imp 10849 11412
imp 11413 89
imp 11414 89
all 11415
imp 11416 89
= 2867 1
imp 10809 11418
spec 1727 2389 4386
spec 11419 1 11420
mp 10599 11421 4386
+ 10619 1
= 11423 5402
imp 11424 89
all 11425
imp 11426 89
+ 5407 8074
= 519 11428
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
imp 11427 11433
imp 11434 89
imp 11435 5431
imp 11436 89
imp 11437 89
imp 10841 11438
imp 11439 89
imp 11440 89
imp 10826 11441
imp 11442 89
imp 11443 89
all 11444
imp 11445 89
= 665 5387
imp 11447 89
all 11448
imp 11449 89
+ 5392 112
= 519 11451
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
imp 11450 11456
imp 11457 89
imp 11458 11403
imp 11459 89
imp 11460 89
imp 10826 11461
imp 11462 89
imp 11463 89
all 11464
imp 11465 89
imp 11466 89
imp 11446 11467
imp 11468 89
imp 11469 89
all 11470
imp 11471 89
= 2874 1
imp 10952 11473
spec 1727 2867 4386
spec 11474 5 11475
mp 10614 11476 4386
subst 11472 2867 5 11477 4386
subst 11417 2389 1 11422 11478
intro 11479
intro 11480
gen 11481
gen 11482
mp 10675 11375 11483
intro 11484
mp 10678 11372 11485
intro 11486
mp 10681 11355 11487
intro 11488
spec 10593 1203 4386
mp 10488 11490 4386
intro 11491
mp 10595 11489 11492
intro 11493
= 4086 9984
imp 11495 89
all 11496
imp 11497 89
s 1353
* 11499 5
s 11500
= 9751 11501
imp 11502 89
all 11503
imp 11504 89
* 1 11501
+ 11506 9749
= 17 11507
imp 11508 89
all 11509
imp 11510 89
imp 11511 89
imp 11505 11512
imp 11513 89
+ 1353 51
s 11515
* 11516 5
s 11517
= 10334 11518
imp 11519 89
all 11520
imp 11521 89
* 1 11518
+ 11523 2072
= 17 11524
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
imp 11522 11529
imp 11530 89
+ 1353 792
s 11532
* 11533 5
s 11534
= 9834 11535
imp 11536 89
all 11537
imp 11538 89
* 1 11535
+ 11540 1440
= 17 11541
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
imp 11539 11546
imp 11547 89
imp 11548 89
imp 11531 11549
imp 11550 89
imp 11551 89
imp 11514 11552
imp 11553 89
imp 11554 89
imp 11498 11555
imp 11556 89
spec 10447 519 4386
= 4086 3301
imp 11559 89
all 11560
imp 11561 89
= 7127 6882
imp 11563 89
all 11564
imp 11565 89
= 7127 5
imp 11567 89
all 11568
imp 11569 89
imp 11570 11570
imp 11566 11571
= 7236 17
imp 11573 89
all 11574
imp 11575 89
= 7236 5
imp 11577 89
all 11578
imp 11579 89
imp 108 11580
imp 11576 11581
all 11582
spec 125 1091 4386
spec 11583 1091 11584
spec 11572 10732 11585
spec 92 1091 4386
mp 11562 11586 11587
= 10732 10732
spec 11496 561 4386
refl 10732
law 11591
mp 11589 11590 11592
intro 11593
mp 11498 11588 11594
mp 11498 4386 11595
* 11499 112
s 11597
= 9751 11598
imp 11599 89
all 11600
imp 11601 89
* 1 11598
+ 11603 9749
= 127 11604
imp 11605 89
all 11606
imp 11607 89
imp 11608 89
imp 11602 11609
imp 11610 89
* 11516 112
s 11612
= 10334 11613
imp 11614 89
all 11615
imp 11616 89
* 1 11613
+ 11618 2072
= 127 11619
imp 11620 89
all 11621
imp 11622 89
imp 11623 89
imp 11617 11624
imp 11625 89
* 11533 112
s 11627
= 9834 11628
imp 11629 89
all 11630
imp 11631 89
* 1 11628
+ 11633 1440
= 127 11634
imp 11635 89
all 11636
imp 11637 89
imp 11638 89
imp 11632 11639
imp 11640 89
imp 11641 89
imp 11626 11642
imp 11643 89
imp 11644 89
imp 11611 11645
imp 11646 89
= 7127 10059
imp 11648 89
all 11649
imp 11650 89
* 1191 739
s 11652
* 11653 127
s 11654
= 9809 11655
imp 11656 89
all 11657
imp 11658 89
* 1 11655
+ 11660 9807
= 364 11661
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
imp 11659 11666
imp 11667 89
+ 11652 51
s 11669
* 11670 127
s 11671
= 10392 11672
imp 11673 89
all 11674
imp 11675 89
* 1 11672
+ 11677 2389
= 364 11678
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
imp 11676 11683
imp 11684 89
+ 11652 792
s 11686
* 11687 127
s 11688
= 7 11689
imp 11690 89
all 11691
imp 11692 89
* 1 11689
+ 11694 5
= 364 11695
imp 11696 89
all 11697
imp 11698 89
imp 11699 89
imp 11693 11700
imp 11701 89
imp 11702 89
imp 11685 11703
imp 11704 89
imp 11705 89
imp 11668 11706
imp 11707 89
* 11653 17
s 11709
= 9809 11710
imp 11711 89
all 11712
imp 11713 89
* 1 11710
+ 11715 9807
= 112 11716
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
imp 11714 11721
imp 11722 89
* 11670 17
s 11724
= 10392 11725
imp 11726 89
all 11727
imp 11728 89
* 1 11725
+ 11730 2389
= 112 11731
imp 11732 89
all 11733
imp 11734 89
imp 11735 89
imp 11729 11736
imp 11737 89
* 11687 17
s 11739
= 7 11740
imp 11741 89
all 11742
imp 11743 89
* 1 11740
+ 11745 5
= 112 11746
imp 11747 89
all 11748
imp 11749 89
imp 11750 89
imp 11744 11751
imp 11752 89
imp 11753 89
imp 11738 11754
imp 11755 89
imp 11756 89
imp 11723 11757
imp 11758 89
imp 11708 11759
imp 11651 11760
imp 10745 11761
= 7236 9865
imp 11763 89
all 11764
imp 11765 89
* 1191 1141
s 11767
* 11768 364
s 11769
= 10137 11770
imp 11771 89
all 11772
imp 11773 89
* 1 11770
+ 11775 10135
= 512 11776
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
imp 11774 11781
imp 11782 89
+ 11767 51
s 11784
* 11785 364
s 11786
= 169 11787
imp 11788 89
all 11789
imp 11790 89
* 1 11787
+ 11792 17
= 512 11793
imp 11794 89
all 11795
imp 11796 89
imp 11797 89
imp 11791 11798
imp 11799 89
+ 11767 792
s 11801
* 11802 364
s 11803
= 7 11804
imp 11805 89
all 11806
imp 11807 89
* 1 11804
+ 11809 5
= 512 11810
imp 11811 89
all 11812
imp 11813 89
imp 11814 89
imp 11808 11815
imp 11816 89
imp 11817 89
imp 11800 11818
imp 11819 89
imp 11820 89
imp 11783 11821
imp 11822 89
* 11768 112
s 11824
= 10137 11825
imp 11826 89
all 11827
imp 11828 89
* 1 11825
+ 11830 10135
= 127 11831
imp 11832 89
all 11833
imp 11834 89
imp 11835 89
imp 11829 11836
imp 11837 89
* 11785 112
s 11839
= 169 11840
imp 11841 89
all 11842
imp 11843 89
* 1 11840
+ 11845 17
= 127 11846
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
imp 11844 11851
imp 11852 89
* 11802 112
s 11854
= 7 11855
imp 11856 89
all 11857
imp 11858 89
* 1 11855
+ 11860 5
= 127 11861
imp 11862 89
all 11863
imp 11864 89
imp 11865 89
imp 11859 11866
imp 11867 89
imp 11868 89
imp 11853 11869
imp 11870 89
imp 11871 89
imp 11838 11872
imp 11873 89
imp 11823 11874
imp 11766 11875
imp 10888 11876
all 11877
= 9776 10050
imp 11879 89
all 11880
imp 11881 89
* 1191 1203
s 11883
* 11884 512
s 11885
= 665 11886
imp 11887 89
all 11888
imp 11889 89
* 1 11886
+ 11891 112
= 519 11892
imp 11893 89
all 11894
imp 11895 89
imp 11896 89
imp 11890 11897
imp 11898 89
+ 11883 51
s 11900
* 11901 512
s 11902
= 169 11903
imp 11904 89
all 11905
imp 11906 89
* 1 11903
+ 11908 17
= 519 11909
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
imp 11907 11914
imp 11915 89
+ 11883 792
s 11917
* 11918 512
s 11919
= 7 11920
imp 11921 89
all 11922
imp 11923 89
* 1 11920
+ 11925 5
= 519 11926
imp 11927 89
all 11928
imp 11929 89
imp 11930 89
imp 11924 11931
imp 11932 89
imp 11933 89
imp 11916 11934
imp 11935 89
imp 11936 89
imp 11899 11937
imp 11938 89
* 11884 127
s 11940
= 665 11941
imp 11942 89
all 11943
imp 11944 89
* 1 11941
+ 11946 112
= 364 11947
imp 11948 89
all 11949
imp 11950 89
imp 11951 89
imp 11945 11952
imp 11953 89
* 11901 127
s 11955
= 169 11956
imp 11957 89
all 11958
imp 11959 89
* 1 11956
+ 11961 17
= 364 11962
imp 11963 89
all 11964
imp 11965 89
imp 11966 89
imp 11960 11967
imp 11968 89
* 11918 127
s 11970
= 7 11971
imp 11972 89
all 11973
imp 11974 89
* 1 11971
+ 11976 5
= 364 11977
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
imp 11975 11982
imp 11983 89
imp 11984 89
imp 11969 11985
imp 11986 89
imp 11987 89
imp 11954 11988
imp 11989 89
imp 11939 11990
imp 11882 11991
imp 11027 11992
all 11993
all 11994
* 1191 10889
= 169 11996
imp 11997 89
all 11998
imp 11999 89
imp 12000 3114
all 12001
all 12002
imp 3057 3177
imp 10737 12004
imp 12003 12005
all 12006
all 12007
all 12008
imp 1449 9171
imp 1196 12010
all 12011
all 12012
imp 1521 5092
imp 1220 12014
imp 12013 12015
all 12016
all 12017
all 12018
all 12019
all 12020
imp 8216 748
imp 1196 12022
all 12023
all 12024
imp 3377 1328
imp 1220 12026
imp 12025 12027
all 12028
all 12029
all 12030
all 12031
all 12032
all 12033
= 2389 1205
imp 12035 89
all 12036
imp 12037 89
imp 12038 89
imp 1202 12039
imp 12040 89
imp 12041 748
imp 1196 12042
all 12043
all 12044
= 1440 1230
imp 12046 89
all 12047
imp 12048 89
imp 12049 89
imp 1228 12050
imp 12051 89
= 1440 1247
imp 12053 89
all 12054
imp 12055 89
imp 12056 89
imp 1245 12057
imp 12058 89
= 1440 1264
imp 12060 89
all 12061
imp 12062 89
imp 12063 89
imp 1262 12064
imp 12065 89
imp 12066 89
imp 12059 12067
imp 12068 89
imp 12069 89
imp 12052 12070
imp 12071 89
imp 12072 1328
imp 1220 12073
imp 12045 12074
all 12075
all 12076
all 12077
all 12078
all 12079
all 12080
all 12081
spec 1339 112 4386
spec 12082 17 12083
spec 12034 5 12084
spec 12021 1 12085
spec 1335 10732 12086
spec 12009 519 12087
spec 11995 7548 12088
spec 11878 1440 12089
spec 11762 1203 12090
mp 9983 12091 4386
mp 11498 12092 11595
mp 11647 12093 4386
mp 11554 11596 12094
intro 12095
mp 11557 11558 12096
intro 12097
mp 10449 4386 12098
+ 3301 364
s 12100
+ 12101 1
= 12102 9984
imp 12103 89
all 12104
imp 12105 89
* 1191 12100
s 12107
* 12108 5
s 12109
= 10392 12110
imp 12111 89
all 12112
imp 12113 89
* 1 12110
+ 12115 2389
= 17 12116
imp 12117 89
all 12118
imp 12119 89
imp 12120 89
imp 12114 12121
imp 12122 89
+ 12107 51
s 12124
* 12125 5
s 12126
= 9834 12127
imp 12128 89
all 12129
imp 12130 89
* 1 12127
+ 12132 1440
= 17 12133
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
imp 12131 12138
imp 12139 89
+ 12107 792
s 12141
* 12142 5
s 12143
= 9776 12144
imp 12145 89
all 12146
imp 12147 89
* 1 12144
+ 12149 1203
= 17 12150
imp 12151 89
all 12152
imp 12153 89
imp 12154 89
imp 12148 12155
imp 12156 89
imp 12157 89
imp 12140 12158
imp 12159 89
imp 12160 89
imp 12123 12161
imp 12162 89
imp 12163 89
imp 12106 12164
imp 12165 89
+ 1091 127
spec 10483 12167 4386
+ 6882 512
s 12169
+ 12170 1
= 12171 5
imp 12172 89
all 12173
imp 12174 89
+ 561 1091
+ 563 3301
= 12177 1
+ 127 519
+ 51 12179
+ 51 12180
= 1 9984
= 9984 1
+ 51 519
+ 51 127
+ 12184 12185
+ 51 690
+ 51 364
+ 12187 12188
= 12189 1
+ 519 12185
+ 51 12191
+ 690 12188
+ 51 12193
= 12194 216
= 12193 1
+ 519 127
+ 51 12197
+ 690 364
+ 51 12199
= 12200 216
+ 690 1
+ 1 690
= 12202 12203
spec 15 519 4386
spec 12204 127 12205
refl 12198
law 12207
subst 12201 12197 12179 12206 12208
+ 690 216
+ 51 12202
= 12210 12211
+ 739 8
+ 739 1
+ 5 12214
= 12213 12215
all 12216
spec 34 519 4386
spec 12217 51 12218
spec 12212 127 12219
subst 12196 12198 12180 12209 12220
refl 12192
law 12222
subst 12195 12191 12180 12221 12223
+ 12187 1
= 12225 12211
+ 51 5
+ 12227 1
+ 51 8
= 12228 12229
all 12230
spec 23 51 4386
spec 12231 519 12232
spec 12226 12185 12233
subst 12190 12192 12181 12224 12234
+ 12184 561
+ 12187 563
= 12237 12225
= 563 1
+ 127 51
+ 364 1
+ 1 364
= 12241 12242
spec 15 127 4386
spec 12243 51 12244
+ 364 51
= 1 12246
= 12246 1
+ 127 0
s 12249
+ 364 0
s 12251
= 12252 193
add0 127
law 12254
refl 12250
law 12256
subst 12253 12249 127 12255 12257
addS 127 0
law 12259
subst 12248 12250 561 12258 12260
refl 12240
law 12262
subst 12247 12240 561 12261 12263
subst 12239 12240 12185 12245 12264
refl 12236
law 12266
subst 12238 561 12185 12265 12267
+ 1 563
= 9984 12269
= 3301 1
+ 519 51
spec 12204 51 12205
+ 690 51
= 1 12274
= 12274 1
+ 519 0
s 12277
+ 690 0
s 12279
= 12280 193
add0 519
law 12282
refl 12278
law 12284
subst 12281 12277 519 12283 12285
addS 519 0
law 12287
subst 12276 12278 1091 12286 12288
refl 12272
law 12290
subst 12275 12272 1091 12289 12291
subst 12271 12272 12184 12273 12292
subst 12270 1091 12184 12293 11592
subst 12183 12236 12186 12268 12294
subst 12183 12186 12181 12235 12295
subst 12182 10732 12181 12296 11592
+ 12185 12184
+ 12188 12187
= 12299 1
+ 127 12184
+ 51 12301
+ 364 12187
+ 51 12303
= 12304 216
+ 364 216
+ 51 12241
= 12306 12307
+ 512 8
+ 512 1
+ 5 12310
= 12309 12311
all 12312
spec 34 127 4386
spec 12313 51 12314
spec 12308 519 12315
refl 12302
law 12317
subst 12305 12301 12180 12316 12318
+ 12188 1
= 12320 12307
spec 12231 127 12232
spec 12321 12184 12322
subst 12300 12302 12181 12319 12323
+ 12185 1091
+ 12188 3301
= 12326 12320
refl 12325
law 12328
subst 12327 1091 12184 12293 12329
+ 1 3301
= 12177 12331
refl 12176
law 12333
subst 12332 561 12185 12265 12334
subst 12178 12325 12298 12330 12335
subst 12178 12298 12181 12324 12336
subst 12178 12181 10732 12297 12337
+ 864 6882
= 7 12339
imp 12340 89
all 12341
imp 12342 89
+ 127 1091
+ 364 3301
= 12345 1
= 1 12100
= 12100 1
+ 12184 127
+ 12187 364
= 12350 1
spec 12226 127 12233
subst 12351 12198 12180 12209 12352
= 12100 12242
refl 12167
law 12355
subst 12354 1091 12184 12293 12356
subst 12348 12349 12180 12353 12357
subst 12347 12167 12180 12358 12356
= 12345 12241
refl 12344
law 12361
subst 12360 1091 12184 12293 12362
subst 12346 12301 12180 12316 12363
subst 12346 12180 12167 12359 12364
+ 512 6882
s 12366
+ 12367 1
+ 864 5
= 12368 12369
imp 12370 89
all 12371
imp 12372 89
imp 11570 12373
imp 9032 12374
= 2065 1091
imp 12376 89
all 12377
imp 12378 89
+ 519 17
s 12380
+ 12381 1
+ 1091 5
= 12382 12383
imp 12384 89
all 12385
imp 12386 89
imp 108 12387
imp 12379 12388
all 12389
= 4086 112
imp 12391 89
all 12392
imp 12393 89
+ 690 17
s 12395
+ 12396 1
= 12397 135
imp 12398 89
all 12399
imp 12400 89
imp 108 12401
imp 12394 12402
all 12403
all 12404
spec 731 127 4386
spec 12405 561 12406
spec 12390 1091 12407
spec 12375 1091 12408
spec 92 561 4386
mp 8916 12409 12410
mp 11562 12411 11587
subst 12343 12344 12167 12365 12412
subst 12175 12176 10732 12338 12413
mp 12106 4386 12414
* 12108 112
s 12416
= 10392 12417
imp 12418 89
all 12419
imp 12420 89
* 1 12417
+ 12422 2389
= 127 12423
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
imp 12421 12428
imp 12429 89
* 12125 112
s 12431
= 9834 12432
imp 12433 89
all 12434
imp 12435 89
* 1 12432
+ 12437 1440
= 127 12438
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
imp 12436 12443
imp 12444 89
* 12142 112
s 12446
= 9776 12447
imp 12448 89
all 12449
imp 12450 89
* 1 12447
+ 12452 1203
= 127 12453
imp 12454 89
all 12455
imp 12456 89
imp 12457 89
imp 12451 12458
imp 12459 89
imp 12460 89
imp 12445 12461
imp 12462 89
imp 12463 89
imp 12430 12464
imp 12465 89
= 12171 10059
imp 12467 89
all 12468
imp 12469 89
* 1191 12169
s 12471
* 12472 127
s 12473
= 10450 12474
imp 12475 89
all 12476
imp 12477 89
* 1 12474
+ 12479 2867
= 364 12480
imp 12481 89
all 12482
imp 12483 89
imp 12484 89
imp 12478 12485
imp 12486 89
+ 12471 51
s 12488
* 12489 127
s 12490
= 10334 12491
imp 12492 89
all 12493
imp 12494 89
* 1 12491
+ 12496 2072
= 364 12497
imp 12498 89
all 12499
imp 12500 89
imp 12501 89
imp 12495 12502
imp 12503 89
+ 12471 792
s 12505
* 12506 127
s 12507
= 7 12508
imp 12509 89
all 12510
imp 12511 89
* 1 12508
+ 12513 5
= 364 12514
imp 12515 89
all 12516
imp 12517 89
imp 12518 89
imp 12512 12519
imp 12520 89
imp 12521 89
imp 12504 12522
imp 12523 89
imp 12524 89
imp 12487 12525
imp 12526 89
* 12472 17
s 12528
= 10450 12529
imp 12530 89
all 12531
imp 12532 89
* 1 12529
+ 12534 2867
= 112 12535
imp 12536 89
all 12537
imp 12538 89
imp 12539 89
imp 12533 12540
imp 12541 89
* 12489 17
s 12543
= 10334 12544
imp 12545 89
all 12546
imp 12547 89
* 1 12544
+ 12549 2072
= 112 12550
imp 12551 89
all 12552
imp 12553 89
imp 12554 89
imp 12548 12555
imp 12556 89
* 12506 17
s 12558
= 7 12559
imp 12560 89
all 12561
imp 12562 89
* 1 12559
+ 12564 5
= 112 12565
imp 12566 89
all 12567
imp 12568 89
imp 12569 89
imp 12563 12570
imp 12571 89
imp 12572 89
imp 12557 12573
imp 12574 89
imp 12575 89
imp 12542 12576
imp 12577 89
imp 12527 12578
imp 12470 12579
imp 10745 12580
+ 7112 519
s 12582
+ 12583 1
= 12584 9865
imp 12585 89
all 12586
imp 12587 89
* 1191 12582
s 12589
* 12590 364
s 12591
= 10541 12592
imp 12593 89
all 12594
imp 12595 89
* 1 12592
+ 12597 2874
= 512 12598
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
imp 12596 12603
imp 12604 89
+ 12589 51
s 12606
* 12607 364
s 12608
= 169 12609
imp 12610 89
all 12611
imp 12612 89
* 1 12609
+ 12614 17
= 512 12615
imp 12616 89
all 12617
imp 12618 89
imp 12619 89
imp 12613 12620
imp 12621 89
+ 12589 792
s 12623
* 12624 364
s 12625
= 7 12626
imp 12627 89
all 12628
imp 12629 89
* 1 12626
+ 12631 5
= 512 12632
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
imp 12630 12637
imp 12638 89
imp 12639 89
imp 12622 12640
imp 12641 89
imp 12642 89
imp 12605 12643
imp 12644 89
* 12590 112
s 12646
= 10541 12647
imp 12648 89
all 12649
imp 12650 89
* 1 12647
+ 12652 2874
= 127 12653
imp 12654 89
all 12655
imp 12656 89
imp 12657 89
imp 12651 12658
imp 12659 89
* 12607 112
s 12661
= 169 12662
imp 12663 89
all 12664
imp 12665 89
* 1 12662
+ 12667 17
= 127 12668
imp 12669 89
all 12670
imp 12671 89
imp 12672 89
imp 12666 12673
imp 12674 89
* 12624 112
s 12676
= 7 12677
imp 12678 89
all 12679
imp 12680 89
* 1 12677
+ 12682 5
= 127 12683
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
imp 12681 12688
imp 12689 89
imp 12690 89
imp 12675 12691
imp 12692 89
imp 12693 89
imp 12660 12694
imp 12695 89
imp 12645 12696
imp 12588 12697
imp 10888 12698
all 12699
+ 7213 690
s 12701
+ 12702 1
= 12703 10050
imp 12704 89
all 12705
imp 12706 89
* 1191 12701
s 12708
* 12709 512
s 12710
= 665 12711
imp 12712 89
all 12713
imp 12714 89
* 1 12711
+ 12716 112
= 519 12717
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
imp 12715 12722
imp 12723 89
+ 12708 51
s 12725
* 12726 512
s 12727
= 169 12728
imp 12729 89
all 12730
imp 12731 89
* 1 12728
+ 12733 17
= 519 12734
imp 12735 89
all 12736
imp 12737 89
imp 12738 89
imp 12732 12739
imp 12740 89
+ 12708 792
s 12742
* 12743 512
s 12744
= 7 12745
imp 12746 89
all 12747
imp 12748 89
* 1 12745
+ 12750 5
= 519 12751
imp 12752 89
all 12753
imp 12754 89
imp 12755 89
imp 12749 12756
imp 12757 89
imp 12758 89
imp 12741 12759
imp 12760 89
imp 12761 89
imp 12724 12762
imp 12763 89
* 12709 127
s 12765
= 665 12766
imp 12767 89
all 12768
imp 12769 89
* 1 12766
+ 12771 112
= 364 12772
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
imp 12770 12777
imp 12778 89
* 12726 127
s 12780
= 169 12781
imp 12782 89
all 12783
imp 12784 89
* 1 12781
+ 12786 17
= 364 12787
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
imp 12785 12792
imp 12793 89
* 12743 127
s 12795
= 7 12796
imp 12797 89
all 12798
imp 12799 89
* 1 12796
+ 12801 5
= 364 12802
imp 12803 89
all 12804
imp 12805 89
imp 12806 89
imp 12800 12807
imp 12808 89
imp 12809 89
imp 12794 12810
imp 12811 89
imp 12812 89
imp 12779 12813
imp 12814 89
imp 12764 12815
imp 12707 12816
imp 11027 12817
all 12818
all 12819
spec 12009 12167 12087
spec 12820 2072 12821
spec 12700 1203 12822
spec 12581 1141 12823
mp 9983 12824 4386
mp 12106 12825 12414
mp 12466 12826 4386
mp 12163 12415 12827
intro 12828
mp 12166 12168 12829
intro 12830
mp 10485 12099 12831
intro 12832
mp 10488 11494 12833
intro 12834
mp 10041 4386 4386
intro 12836
intro 12837
mp 10043 4386 12838
intro 12839
dne 12840
mp 10041 12835 12841
intro 12842
mp 9983 4386 4386
intro 12844
intro 12845
mp 10043 4386 12846
intro 12847
dne 12848
mp 9983 12843 12849
intro 12850
mp 10044 12851 4386
mp 10422 4386 12852
intro 12853
gen 12854
mp 10046 4386 12855
intro 12856
dne 12857
mp 10364 4386 12858
intro 12859
gen 12860
mp 10049 10309 12861
intro 12862
dne 12863
intro 12864
= 9834 8776
imp 12866 89
all 12867
imp 12868 89
+ 8781 1440
= 364 12870
imp 12871 89
all 12872
imp 12873 89
imp 12874 89
imp 12869 12875
imp 12876 89
= 7236 8791
imp 12878 89
all 12879
imp 12880 89
+ 8796 1141
= 364 12882
imp 12883 89
all 12884
imp 12885 89
imp 12886 89
imp 12881 12887
imp 12888 89
= 7127 8806
imp 12890 89
all 12891
imp 12892 89
+ 8811 739
= 364 12894
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
imp 12893 12899
imp 12900 89
imp 12901 89
imp 12889 12902
imp 12903 89
imp 12904 89
imp 12877 12905
imp 12906 89
* 9631 127
s 12908
= 7 12909
imp 12910 89
all 12911
imp 12912 89
* 1 12909
+ 12914 5
= 364 12915
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
imp 12913 12920
imp 12921 89
imp 699 12922
imp 6803 12923
all 12924
all 12925
= 10334 3128
imp 12927 89
all 12928
imp 12929 89
+ 3133 2072
= 512 12931
imp 12932 89
all 12933
imp 12934 89
imp 12935 89
imp 12930 12936
imp 12937 89
= 9776 3143
imp 12939 89
all 12940
imp 12941 89
+ 3148 1203
= 512 12943
imp 12944 89
all 12945
imp 12946 89
imp 12947 89
imp 12942 12948
imp 12949 89
imp 12950 3172
imp 12951 89
imp 12952 89
imp 12938 12953
imp 12954 89
* 1191 12167
s 12956
* 12957 17
s 12958
= 10334 12959
imp 12960 89
all 12961
imp 12962 89
* 1 12959
+ 12964 2072
= 112 12965
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
imp 12963 12970
imp 12971 89
+ 12956 51
s 12973
* 12974 17
s 12975
= 9776 12976
imp 12977 89
all 12978
imp 12979 89
* 1 12976
+ 12981 1203
= 112 12982
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
imp 12980 12987
imp 12988 89
+ 12956 792
s 12990
* 12991 17
s 12992
= 7 12993
imp 12994 89
all 12995
imp 12996 89
* 1 12993
+ 12998 5
= 112 12999
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
imp 12997 13004
imp 13005 89
imp 13006 89
imp 12989 13007
imp 13008 89
imp 13009 89
imp 12972 13010
imp 13011 89
imp 12955 13012
imp 8829 13013
imp 12926 13014
* 1191 7112
+ 13016 17
s 13017
* 13018 364
s 13019
= 7 13020
imp 13021 89
all 13022
imp 13023 89
* 1 13020
+ 13025 5
= 512 13026
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
imp 13024 13031
imp 13032 89
imp 748 13033
imp 6877 13034
all 13035
all 13036
= 10392 8920
imp 13038 89
all 13039
imp 13040 89
+ 8925 2389
= 519 13042
imp 13043 89
all 13044
imp 13045 89
imp 13046 89
imp 13041 13047
imp 13048 89
imp 13049 8971
imp 13050 89
= 169 12432
imp 13052 89
all 13053
imp 13054 89
+ 12437 17
= 127 13056
imp 13057 89
all 13058
imp 13059 89
imp 13060 89
imp 13055 13061
imp 13062 89
= 7 12447
imp 13064 89
all 13065
imp 13066 89
+ 12452 5
= 127 13068
imp 13069 89
all 13070
imp 13071 89
imp 13072 89
imp 13067 13073
imp 13074 89
imp 13075 89
imp 13063 13076
imp 13077 89
imp 13078 89
imp 12430 13079
imp 13080 89
imp 13051 13081
imp 8916 13082
imp 13037 13083
all 13084
* 1191 7213
+ 13086 17
s 13087
* 13088 512
s 13089
= 7 13090
imp 13091 89
all 13092
imp 13093 89
* 1 13090
+ 13095 5
= 519 13096
imp 13097 89
all 13098
imp 13099 89
imp 13100 89
imp 13094 13101
imp 13102 89
imp 1150 13103
imp 6955 13104
all 13105
all 13106
= 665 12474
imp 13108 89
all 13109
imp 13110 89
+ 12479 112
= 364 13112
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
imp 13111 13117
imp 13118 89
= 169 12491
imp 13120 89
all 13121
imp 13122 89
+ 12496 17
= 364 13124
imp 13125 89
all 13126
imp 13127 89
imp 13128 89
imp 13123 13129
imp 13130 89
imp 13131 12522
imp 13132 89
imp 13133 89
imp 13119 13134
imp 13135 89
imp 9083 13136
imp 9032 13137
imp 13107 13138
all 13139
all 13140
* 1191 7411
+ 13142 17
s 13143
* 13144 519
s 13145
= 7 13146
imp 13147 89
all 13148
imp 13149 89
* 1 13146
+ 13151 5
= 690 13152
imp 13153 89
all 13154
imp 13155 89
imp 13156 89
imp 13150 13157
imp 13158 89
imp 1212 13159
imp 9144 13160
all 13161
all 13162
+ 7112 127
* 1191 13164
s 13165
* 13166 364
s 13167
= 665 13168
imp 13169 89
all 13170
imp 13171 89
* 1 13168
+ 13173 112
= 512 13174
imp 13175 89
all 13176
imp 13177 89
imp 13178 89
imp 13172 13179
imp 13180 89
+ 13165 51
s 13182
* 13183 364
s 13184
= 169 13185
imp 13186 89
all 13187
imp 13188 89
* 1 13185
+ 13190 17
= 512 13191
imp 13192 89
all 13193
imp 13194 89
imp 13195 89
imp 13189 13196
imp 13197 89
+ 13165 792
s 13199
* 13200 364
s 13201
= 7 13202
imp 13203 89
all 13204
imp 13205 89
* 1 13202
+ 13207 5
= 512 13208
imp 13209 89
all 13210
imp 13211 89
imp 13212 89
imp 13206 13213
imp 13214 89
imp 13215 89
imp 13198 13216
imp 13217 89
imp 13218 89
imp 13181 13219
imp 13220 89
imp 1277 13221
imp 7330 13222
imp 13163 13223
all 13224
all 13225
all 13226
* 1191 7548
+ 13228 17
s 13229
* 13230 690
s 13231
= 7 13232
imp 13233 89
all 13234
imp 13235 89
* 1 13232
+ 13237 5
= 739 13238
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
imp 13236 13243
imp 13244 89
imp 1449 13245
imp 1196 13246
all 13247
all 13248
+ 7213 127
* 1191 13250
s 13251
* 13252 512
s 13253
= 665 13254
imp 13255 89
all 13256
imp 13257 89
* 1 13254
+ 13259 112
= 519 13260
imp 13261 89
all 13262
imp 13263 89
imp 13264 89
imp 13258 13265
imp 13266 89
+ 13251 51
s 13268
* 13269 512
s 13270
= 169 13271
imp 13272 89
all 13273
imp 13274 89
* 1 13271
+ 13276 17
= 519 13277
imp 13278 89
all 13279
imp 13280 89
imp 13281 89
imp 13275 13282
imp 13283 89
+ 13251 792
s 13285
* 13286 512
s 13287
= 7 13288
imp 13289 89
all 13290
imp 13291 89
* 1 13288
+ 13293 5
= 519 13294
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
imp 13292 13299
imp 13300 89
imp 13301 89
imp 13284 13302
imp 13303 89
imp 13304 89
imp 13267 13305
imp 13306 89
imp 1521 13307
imp 1220 13308
imp 13249 13309
all 13310
all 13311
all 13312
all 13313
imp 8216 1466
imp 1196 13315
all 13316
all 13317
imp 3377 1579
imp 1220 13319
imp 13318 13320
all 13321
all 13322
all 13323
all 13324
all 13325
= 1203 1459
imp 13327 89
all 13328
imp 13329 89
imp 13330 89
imp 1457 13331
imp 13332 89
imp 9198 13333
imp 1196 13334
all 13335
all 13336
= 739 1532
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
imp 1530 13342
imp 13343 89
= 739 1549
imp 13345 89
all 13346
imp 13347 89
imp 13348 89
imp 1547 13349
imp 13350 89
= 739 1566
imp 13352 89
all 13353
imp 13354 89
imp 13355 89
imp 1564 13356
imp 13357 89
imp 13358 89
imp 13351 13359
imp 13360 89
imp 13361 89
imp 13344 13362
imp 13363 89
imp 2815 13364
imp 1220 13365
imp 13337 13366
all 13367
all 13368
all 13369
all 13370
all 13371
all 13372
* 168 2389
s 13374
= 7 13375
imp 13376 89
all 13377
imp 13378 89
* 1 13375
+ 13380 5
= 2867 13381
imp 13382 89
all 13383
imp 13384 89
imp 13385 89
imp 13379 13386
imp 13387 89
imp 13388 1466
imp 1196 13389
all 13390
all 13391
imp 7777 1579
imp 1220 13393
imp 13392 13394
all 13395
all 13396
all 13397
all 13398
all 13399
all 13400
all 13401
= 2874 1442
imp 13403 89
all 13404
imp 13405 89
imp 13406 89
imp 1439 13407
imp 13408 89
imp 13409 1466
imp 1196 13410
all 13411
all 13412
= 2389 1478
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
imp 1476 13418
imp 13419 89
= 2389 1493
imp 13421 89
all 13422
imp 13423 89
imp 13424 89
imp 1491 13425
imp 13426 89
= 2389 1508
imp 13428 89
all 13429
imp 13430 89
imp 13431 89
imp 1506 13432
imp 13433 89
imp 13434 89
imp 13427 13435
imp 13436 89
imp 13437 89
imp 13420 13438
imp 13439 89
imp 13440 1579
imp 1220 13441
imp 13413 13442
all 13443
all 13444
all 13445
all 13446
all 13447
all 13448
all 13449
all 13450
spec 1591 127 4386
spec 13451 112 13452
spec 13402 5 13453
spec 13373 1 13454
spec 13326 563 13455
spec 13314 168 13456
spec 13227 17 13457
spec 13141 1203 13458
spec 13085 739 13459
spec 13015 690 13460
mp 9618 13461 4386
mp 8712 13462 8773
mp 12907 13463 4386
mp 9974 12865 13464
intro 13465
= 7413 9034
imp 13467 89
all 13468
imp 13469 89
+ 9039 7411
= 690 13471
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
imp 13470 13476
imp 13477 89
= 9776 9049
imp 13479 89
all 13480
imp 13481 89
+ 9054 1203
= 690 13483
imp 13484 89
all 13485
imp 13486 89
imp 13487 89
imp 13482 13488
imp 13489 89
= 7236 9064
imp 13491 89
all 13492
imp 13493 89
+ 9069 1141
= 690 13495
imp 13496 89
all 13497
imp 13498 89
imp 13499 89
imp 13494 13500
imp 13501 89
imp 13502 89
imp 13490 13503
imp 13504 89
imp 13505 89
imp 13478 13506
imp 13507 89
imp 1212 763
imp 9144 13509
all 13510
all 13511
= 7550 1609
imp 13513 89
all 13514
imp 13515 89
+ 1614 7548
= 739 13517
imp 13518 89
all 13519
imp 13520 89
imp 13521 89
imp 13516 13522
imp 13523 89
= 9834 1626
imp 13525 89
all 13526
imp 13527 89
+ 1631 1440
= 739 13529
imp 13530 89
all 13531
imp 13532 89
imp 13533 89
imp 13528 13534
imp 13535 89
imp 13536 1699
imp 13537 89
imp 13538 89
imp 13524 13539
imp 13540 89
* 1607 17
s 13542
= 7550 13543
imp 13544 89
all 13545
imp 13546 89
* 1 13543
+ 13548 7548
= 112 13549
imp 13550 89
all 13551
imp 13552 89
imp 13553 89
imp 13547 13554
imp 13555 89
* 1624 17
s 13557
= 9834 13558
imp 13559 89
all 13560
imp 13561 89
* 1 13558
+ 13563 1440
= 112 13564
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
imp 13562 13569
imp 13570 89
* 1641 17
s 13572
= 7 13573
imp 13574 89
all 13575
imp 13576 89
* 1 13573
+ 13578 5
= 112 13579
imp 13580 89
all 13581
imp 13582 89
imp 13583 89
imp 13577 13584
imp 13585 89
imp 13586 89
imp 13571 13587
imp 13588 89
imp 13589 89
imp 13556 13590
imp 13591 89
imp 13541 13592
imp 12379 13593
imp 13512 13594
= 169 13016
imp 13596 89
all 13597
imp 13598 89
imp 1449 2735
imp 13599 13600
all 13601
all 13602
* 11499 739
s 13604
= 9751 13605
imp 13606 89
all 13607
imp 13608 89
* 1 13605
+ 13610 9749
= 1141 13611
imp 13612 89
all 13613
imp 13614 89
imp 13615 89
imp 13609 13616
imp 13617 89
* 11516 739
s 13619
= 169 13620
imp 13621 89
all 13622
imp 13623 89
* 1 13620
+ 13625 17
= 1141 13626
imp 13627 89
all 13628
imp 13629 89
imp 13630 89
imp 13624 13631
imp 13632 89
* 11533 739
s 13634
= 7 13635
imp 13636 89
all 13637
imp 13638 89
* 1 13635
+ 13640 5
= 1141 13641
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
imp 13639 13646
imp 13647 89
imp 13648 89
imp 13633 13649
imp 13650 89
imp 13651 89
imp 13618 13652
imp 13653 89
= 169 11613
imp 13655 89
all 13656
imp 13657 89
+ 11618 17
= 127 13659
imp 13660 89
all 13661
imp 13662 89
imp 13663 89
imp 13658 13664
imp 13665 89
= 7 11628
imp 13667 89
all 13668
imp 13669 89
+ 11633 5
= 127 13671
imp 13672 89
all 13673
imp 13674 89
imp 13675 89
imp 13670 13676
imp 13677 89
imp 13678 89
imp 13666 13679
imp 13680 89
imp 13681 89
imp 11611 13682
imp 13683 89
imp 13654 13684
imp 11562 13685
imp 13603 13686
all 13687
= 169 13086
imp 13689 89
all 13690
imp 13691 89
imp 8216 528
imp 13692 13693
all 13694
all 13695
* 11653 1141
s 13697
= 665 13698
imp 13699 89
all 13700
imp 13701 89
* 1 13698
+ 13703 112
= 1203 13704
imp 13705 89
all 13706
imp 13707 89
imp 13708 89
imp 13702 13709
imp 13710 89
* 11670 1141
s 13712
= 169 13713
imp 13714 89
all 13715
imp 13716 89
* 1 13713
+ 13718 17
= 1203 13719
imp 13720 89
all 13721
imp 13722 89
imp 13723 89
imp 13717 13724
imp 13725 89
* 11687 1141
s 13727
= 7 13728
imp 13729 89
all 13730
imp 13731 89
* 1 13728
+ 13733 5
= 1203 13734
imp 13735 89
all 13736
imp 13737 89
imp 13738 89
imp 13732 13739
imp 13740 89
imp 13741 89
imp 13726 13742
imp 13743 89
imp 13744 89
imp 13711 13745
imp 13746 89
= 665 11655
imp 13748 89
all 13749
imp 13750 89
+ 11660 112
= 364 13752
imp 13753 89
all 13754
imp 13755 89
imp 13756 89
imp 13751 13757
imp 13758 89
= 169 11672
imp 13760 89
all 13761
imp 13762 89
+ 11677 17
= 364 13764
imp 13765 89
all 13766
imp 13767 89
imp 13768 89
imp 13763 13769
imp 13770 89
imp 13771 11703
imp 13772 89
imp 13773 89
imp 13759 13774
imp 13775 89
imp 13747 13776
imp 11566 13777
imp 13696 13778
all 13779
all 13780
= 169 13142
imp 13782 89
all 13783
imp 13784 89
imp 9198 699
imp 13785 13786
all 13787
all 13788
imp 2815 3177
imp 7613 13790
imp 13789 13791
all 13792
all 13793
all 13794
imp 13388 748
imp 1196 13796
all 13797
all 13798
imp 7777 1328
imp 1220 13800
imp 13799 13801
all 13802
all 13803
all 13804
all 13805
* 168 2867
s 13807
= 7 13808
imp 13809 89
all 13810
imp 13811 89
* 1 13808
+ 13813 5
= 2874 13814
imp 13815 89
all 13816
imp 13817 89
imp 13818 89
imp 13812 13819
imp 13820 89
imp 13821 9171
imp 1196 13822
all 13823
all 13824
imp 8016 5092
imp 1220 13826
imp 13825 13827
all 13828
all 13829
all 13830
all 13831
all 13832
* 168 2874
s 13834
= 7 13835
imp 13836 89
all 13837
imp 13838 89
* 1 13835
+ 13840 5
= 7835 13841
imp 13842 89
all 13843
imp 13844 89
imp 13845 89
imp 13839 13846
imp 13847 89
imp 13848 748
imp 1196 13849
all 13850
all 13851
imp 8271 1328
imp 1220 13853
imp 13852 13854
all 13855
all 13856
all 13857
all 13858
all 13859
all 13860
= 8074 1205
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
imp 1202 13866
imp 13867 89
imp 13868 748
imp 1196 13869
all 13870
all 13871
= 2874 1230
imp 13873 89
all 13874
imp 13875 89
imp 13876 89
imp 1228 13877
imp 13878 89
= 2874 1247
imp 13880 89
all 13881
imp 13882 89
imp 13883 89
imp 1245 13884
imp 13885 89
= 2874 1264
imp 13887 89
all 13888
imp 13889 89
imp 13890 89
imp 1262 13891
imp 13892 89
imp 13893 89
imp 13886 13894
imp 13895 89
imp 13896 89
imp 13879 13897
imp 13898 89
imp 13899 1328
imp 1220 13900
imp 13872 13901
all 13902
all 13903
all 13904
all 13905
all 13906
all 13907
all 13908
spec 1339 519 4386
spec 13909 512 13910
spec 13861 5 13911
spec 13833 1 13912
spec 13806 563 13913
spec 13795 364 13914
spec 13781 7213 13915
spec 13688 1141 13916
spec 13595 739 13917
mp 6958 13918 4386
spec 92 563 4386
mp 9032 13919 13920
mp 13508 13921 4386
mp 9916 13466 13922
intro 13923
imp 2695 12923
all 13925
all 13926
= 562 7213
imp 13928 89
all 13929
imp 13930 89
imp 13931 7951
all 13932
all 13933
all 13934
all 13935
+ 7213 364
= 562 13937
imp 13938 89
all 13939
imp 13940 89
imp 13941 2706
all 13942
all 13943
all 13944
all 13945
imp 3001 13946
imp 13936 13947
imp 13927 13948
imp 13512 13949
imp 2722 13600
all 13951
all 13952
imp 748 2756
imp 2695 13954
all 13955
all 13956
imp 2764 8190
all 13958
all 13959
all 13960
all 13961
imp 1220 3550
all 13963
all 13964
all 13965
all 13966
imp 13967 3097
imp 13962 13968
imp 13957 13969
imp 13953 13970
all 13971
= 519 2728
imp 13973 89
all 13974
imp 13975 89
imp 13976 89
imp 2726 13977
imp 13978 89
imp 8216 13979
imp 2722 13980
all 13981
all 13982
= 519 2749
imp 13984 89
all 13985
imp 13986 89
imp 13987 89
imp 2747 13988
imp 13989 89
imp 1150 13990
imp 2695 13991
all 13992
all 13993
imp 2764 8445
all 13995
all 13996
all 13997
all 13998
imp 1220 2990
all 14000
all 14001
all 14002
all 14003
= 739 3014
imp 14005 89
all 14006
imp 14007 89
imp 14008 89
imp 3012 14009
imp 14010 89
= 739 3029
imp 14012 89
all 14013
imp 14014 89
imp 14015 89
imp 3027 14016
imp 14017 89
= 739 3044
imp 14019 89
all 14020
imp 14021 89
imp 14022 89
imp 3042 14023
imp 14024 89
imp 14025 89
imp 14018 14026
imp 14027 89
imp 14028 89
imp 14011 14029
imp 14030 89
= 1203 2514
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
imp 2513 14036
imp 14037 89
= 1203 2526
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
imp 2525 14043
imp 14044 89
= 1203 2538
imp 14046 89
all 14047
imp 14048 89
imp 14049 89
imp 2537 14050
imp 14051 89
imp 14052 89
imp 14045 14053
imp 14054 89
imp 14055 89
imp 14038 14056
imp 14057 89
imp 14058 89
imp 2008 14059
imp 14060 89
imp 14061 89
all 14062
imp 14063 89
imp 2001 14064
imp 2004 14065
all 14066
= 2072 2570
imp 14068 89
all 14069
imp 14070 89
imp 14071 89
imp 2569 14072
imp 14073 89
= 2072 2582
imp 14075 89
all 14076
imp 14077 89
imp 14078 89
imp 2581 14079
imp 14080 89
= 2072 2594
imp 14082 89
all 14083
imp 14084 89
imp 14085 89
imp 2593 14086
imp 14087 89
imp 14088 89
imp 14081 14089
imp 14090 89
imp 14091 89
imp 14074 14092
imp 14093 89
imp 14094 89
imp 2064 14095
imp 14096 89
imp 14097 89
all 14098
imp 14099 89
= 2072 2618
imp 14101 89
all 14102
imp 14103 89
imp 14104 89
imp 2617 14105
imp 14106 89
= 2072 2630
imp 14108 89
all 14109
imp 14110 89
imp 14111 89
imp 2629 14112
imp 14113 89
= 2072 2642
imp 14115 89
all 14116
imp 14117 89
imp 14118 89
imp 2641 14119
imp 14120 89
imp 14121 89
imp 14114 14122
imp 14123 89
imp 14124 89
imp 14107 14125
imp 14126 89
imp 14127 89
imp 2064 14128
imp 14129 89
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
imp 14100 14134
imp 14135 89
imp 14136 89
all 14137
imp 14138 89
imp 2004 14139
imp 2060 14140
all 14141
all 14142
imp 14143 89
imp 14067 14144
imp 14145 89
imp 14146 89
imp 2003 14147
imp 14148 89
imp 14031 14149
imp 3006 14150
all 14151
all 14152
all 14153
all 14154
imp 14004 14155
imp 13999 14156
imp 13994 14157
imp 13983 14158
all 14159
all 14160
imp 9198 2735
imp 2722 14162
all 14163
all 14164
imp 1212 2756
imp 2695 14166
all 14167
all 14168
* 1222 2867
s 14170
= 665 14171
imp 14172 89
all 14173
imp 14174 89
* 1 14171
+ 14176 112
= 2874 14177
imp 14178 89
all 14179
imp 14180 89
imp 14181 89
imp 14175 14182
imp 14183 89
* 1239 2867
s 14185
= 169 14186
imp 14187 89
all 14188
imp 14189 89
* 1 14186
+ 14191 17
= 2874 14192
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
imp 14190 14197
imp 14198 89
* 1256 2867
s 14200
= 7 14201
imp 14202 89
all 14203
imp 14204 89
* 1 14201
+ 14206 5
= 2874 14207
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
imp 14205 14212
imp 14213 89
imp 14214 89
imp 14199 14215
imp 14216 89
imp 14217 89
imp 14184 14218
imp 14219 89
= 169 8069
imp 14221 89
all 14222
imp 14223 89
+ 8075 17
= 8074 14225
imp 14226 89
all 14227
imp 14228 89
imp 14229 89
imp 14224 14230
imp 14231 89
= 793 8085
imp 14233 89
all 14234
imp 14235 89
+ 8090 51
= 8074 14237
imp 14238 89
all 14239
imp 14240 89
imp 14241 89
imp 14236 14242
imp 14243 89
= 665 8100
imp 14245 89
all 14246
imp 14247 89
+ 8105 112
= 8074 14249
imp 14250 89
all 14251
imp 14252 89
imp 14253 89
imp 14248 14254
imp 14255 89
imp 14256 89
imp 14244 14257
imp 14258 89
imp 14259 89
imp 14232 14260
imp 14261 89
imp 14262 89
imp 2008 14263
imp 14264 89
imp 14265 89
all 14266
imp 14267 89
imp 2001 14268
imp 2004 14269
all 14270
* 1738 8329
s 14272
= 2065 14273
imp 14274 89
all 14275
imp 14276 89
* 1 14273
+ 14278 519
= 8532 14279
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
imp 14277 14284
imp 14285 89
* 1755 8329
s 14287
= 665 14288
imp 14289 89
all 14290
imp 14291 89
* 1 14288
+ 14293 112
= 8532 14294
imp 14295 89
all 14296
imp 14297 89
imp 14298 89
imp 14292 14299
imp 14300 89
* 1772 8329
s 14302
= 169 14303
imp 14304 89
all 14305
imp 14306 89
* 1 14303
+ 14308 17
= 8532 14309
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
imp 14307 14314
imp 14315 89
imp 14316 89
imp 14301 14317
imp 14318 89
imp 14319 89
imp 14286 14320
imp 14321 89
imp 14322 89
imp 2064 14323
imp 14324 89
imp 14325 89
all 14326
imp 14327 89
= 562 14273
imp 14329 89
all 14330
imp 14331 89
+ 14278 127
= 8532 14333
imp 14334 89
all 14335
imp 14336 89
imp 14337 89
imp 14332 14338
imp 14339 89
= 169 14288
imp 14341 89
all 14342
imp 14343 89
+ 14293 17
= 8532 14345
imp 14346 89
all 14347
imp 14348 89
imp 14349 89
imp 14344 14350
imp 14351 89
= 1361 14303
imp 14353 89
all 14354
imp 14355 89
+ 14308 364
= 8532 14357
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
imp 14356 14362
imp 14363 89
imp 14364 89
imp 14352 14365
imp 14366 89
imp 14367 89
imp 14340 14368
imp 14369 89
imp 14370 89
imp 2064 14371
imp 14372 89
imp 14373 89
all 14374
imp 14375 89
imp 14376 89
imp 14328 14377
imp 14378 89
imp 14379 89
all 14380
imp 14381 89
imp 2004 14382
imp 2060 14383
all 14384
all 14385
imp 14386 89
imp 14271 14387
imp 14388 89
imp 14389 89
imp 2003 14390
imp 14391 89
imp 14220 14392
imp 2764 14393
all 14394
all 14395
all 14396
all 14397
imp 1220 7951
all 14399
all 14400
all 14401
all 14402
imp 14403 3097
imp 14398 14404
imp 14169 14405
imp 14165 14406
all 14407
all 14408
all 14409
imp 13388 2735
imp 2722 14411
all 14412
all 14413
= 1440 692
imp 14415 89
all 14416
imp 14417 89
imp 14418 89
imp 689 14419
imp 14420 89
imp 14421 2756
imp 2695 14422
all 14423
all 14424
* 1222 2874
s 14426
= 665 14427
imp 14428 89
all 14429
imp 14430 89
* 1 14427
+ 14432 112
= 7835 14433
imp 14434 89
all 14435
imp 14436 89
imp 14437 89
imp 14431 14438
imp 14439 89
* 1239 2874
s 14441
= 169 14442
imp 14443 89
all 14444
imp 14445 89
* 1 14442
+ 14447 17
= 7835 14448
imp 14449 89
all 14450
imp 14451 89
imp 14452 89
imp 14446 14453
imp 14454 89
* 1256 2874
s 14456
= 7 14457
imp 14458 89
all 14459
imp 14460 89
* 1 14457
+ 14462 5
= 7835 14463
imp 14464 89
all 14465
imp 14466 89
imp 14467 89
imp 14461 14468
imp 14469 89
imp 14470 89
imp 14455 14471
imp 14472 89
imp 14473 89
imp 14440 14474
imp 14475 89
= 169 8324
imp 14477 89
all 14478
imp 14479 89
+ 8330 17
= 8329 14481
imp 14482 89
all 14483
imp 14484 89
imp 14485 89
imp 14480 14486
imp 14487 89
= 793 8340
imp 14489 89
all 14490
imp 14491 89
+ 8345 51
= 8329 14493
imp 14494 89
all 14495
imp 14496 89
imp 14497 89
imp 14492 14498
imp 14499 89
= 665 8355
imp 14501 89
all 14502
imp 14503 89
+ 8360 112
= 8329 14505
imp 14506 89
all 14507
imp 14508 89
imp 14509 89
imp 14504 14510
imp 14511 89
imp 14512 89
imp 14500 14513
imp 14514 89
imp 14515 89
imp 14488 14516
imp 14517 89
imp 14518 89
imp 2008 14519
imp 14520 89
imp 14521 89
all 14522
imp 14523 89
imp 2001 14524
imp 2004 14525
all 14526
* 1738 8532
s 14528
= 2065 14529
imp 14530 89
all 14531
imp 14532 89
v n21
* 1 14529
+ 14535 519
= 14534 14536
imp 14537 89
all 14538
imp 14539 89
imp 14540 89
imp 14533 14541
imp 14542 89
* 1755 8532
s 14544
= 665 14545
imp 14546 89
all 14547
imp 14548 89
* 1 14545
+ 14550 112
= 14534 14551
imp 14552 89
all 14553
imp 14554 89
imp 14555 89
imp 14549 14556
imp 14557 89
* 1772 8532
s 14559
= 169 14560
imp 14561 89
all 14562
imp 14563 89
* 1 14560
+ 14565 17
= 14534 14566
imp 14567 89
all 14568
imp 14569 89
imp 14570 89
imp 14564 14571
imp 14572 89
imp 14573 89
imp 14558 14574
imp 14575 89
imp 14576 89
imp 14543 14577
imp 14578 89
imp 14579 89
imp 2064 14580
imp 14581 89
imp 14582 89
all 14583
imp 14584 89
= 562 14529
imp 14586 89
all 14587
imp 14588 89
+ 14535 127
= 14534 14590
imp 14591 89
all 14592
imp 14593 89
imp 14594 89
imp 14589 14595
imp 14596 89
= 169 14545
imp 14598 89
all 14599
imp 14600 89
+ 14550 17
= 14534 14602
imp 14603 89
all 14604
imp 14605 89
imp 14606 89
imp 14601 14607
imp 14608 89
= 1361 14560
imp 14610 89
all 14611
imp 14612 89
+ 14565 364
= 14534 14614
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
imp 14613 14619
imp 14620 89
imp 14621 89
imp 14609 14622
imp 14623 89
imp 14624 89
imp 14597 14625
imp 14626 89
imp 14627 89
imp 2064 14628
imp 14629 89
imp 14630 89
all 14631
imp 14632 89
imp 14633 89
imp 14585 14634
imp 14635 89
imp 14636 89
all 14637
imp 14638 89
imp 2004 14639
imp 2060 14640
all 14641
all 14642
imp 14643 89
imp 14527 14644
imp 14645 89
imp 14646 89
imp 2003 14647
imp 14648 89
imp 14476 14649
imp 2764 14650
all 14651
all 14652
all 14653
all 14654
= 2874 2330
imp 14656 89
all 14657
imp 14658 89
imp 14659 89
imp 2328 14660
imp 14661 89
= 2874 2345
imp 14663 89
all 14664
imp 14665 89
imp 14666 89
imp 2343 14667
imp 14668 89
= 2874 2360
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
imp 2358 14674
imp 14675 89
imp 14676 89
imp 14669 14677
imp 14678 89
imp 14679 89
imp 14662 14680
imp 14681 89
imp 14682 89
imp 2008 14683
imp 14684 89
imp 14685 89
all 14686
imp 14687 89
imp 2001 14688
imp 2004 14689
all 14690
= 8074 2391
imp 14692 89
all 14693
imp 14694 89
imp 14695 89
imp 2388 14696
imp 14697 89
= 8074 2406
imp 14699 89
all 14700
imp 14701 89
imp 14702 89
imp 2404 14703
imp 14704 89
= 8074 2421
imp 14706 89
all 14707
imp 14708 89
imp 14709 89
imp 2419 14710
imp 14711 89
imp 14712 89
imp 14705 14713
imp 14714 89
imp 14715 89
imp 14698 14716
imp 14717 89
imp 14718 89
imp 2064 14719
imp 14720 89
imp 14721 89
all 14722
imp 14723 89
= 8074 2445
imp 14725 89
all 14726
imp 14727 89
imp 14728 89
imp 2444 14729
imp 14730 89
= 8074 2457
imp 14732 89
all 14733
imp 14734 89
imp 14735 89
imp 2456 14736
imp 14737 89
= 8074 2469
imp 14739 89
all 14740
imp 14741 89
imp 14742 89
imp 2468 14743
imp 14744 89
imp 14745 89
imp 14738 14746
imp 14747 89
imp 14748 89
imp 14731 14749
imp 14750 89
imp 14751 89
imp 2064 14752
imp 14753 89
imp 14754 89
all 14755
imp 14756 89
imp 14757 89
imp 14724 14758
imp 14759 89
imp 14760 89
all 14761
imp 14762 89
imp 2004 14763
imp 2060 14764
all 14765
all 14766
imp 14767 89
imp 14691 14768
imp 14769 89
imp 14770 89
imp 2003 14771
imp 14772 89
imp 13440 14773
imp 1220 14774
all 14775
all 14776
all 14777
all 14778
imp 14779 3097
imp 14655 14780
imp 14425 14781
imp 14414 14782
all 14783
all 14784
all 14785
all 14786
imp 13821 2735
imp 2722 14788
all 14789
all 14790
* 1222 7835
s 14792
= 665 14793
imp 14794 89
all 14795
imp 14796 89
* 1 14793
+ 14798 112
= 8074 14799
imp 14800 89
all 14801
imp 14802 89
imp 14803 89
imp 14797 14804
imp 14805 89
* 1239 7835
s 14807
= 169 14808
imp 14809 89
all 14810
imp 14811 89
* 1 14808
+ 14813 17
= 8074 14814
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
imp 14812 14819
imp 14820 89
* 1256 7835
s 14822
= 7 14823
imp 14824 89
all 14825
imp 14826 89
* 1 14823
+ 14828 5
= 8074 14829
imp 14830 89
all 14831
imp 14832 89
imp 14833 89
imp 14827 14834
imp 14835 89
imp 14836 89
imp 14821 14837
imp 14838 89
imp 14839 89
imp 14806 14840
imp 14841 89
= 169 14273
imp 14843 89
all 14844
imp 14845 89
+ 14278 17
= 8532 14847
imp 14848 89
all 14849
imp 14850 89
imp 14851 89
imp 14846 14852
imp 14853 89
= 793 14288
imp 14855 89
all 14856
imp 14857 89
+ 14293 51
= 8532 14859
imp 14860 89
all 14861
imp 14862 89
imp 14863 89
imp 14858 14864
imp 14865 89
= 665 14303
imp 14867 89
all 14868
imp 14869 89
+ 14308 112
= 8532 14871
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
imp 14870 14876
imp 14877 89
imp 14878 89
imp 14866 14879
imp 14880 89
imp 14881 89
imp 14854 14882
imp 14883 89
imp 14884 89
imp 2008 14885
imp 14886 89
imp 14887 89
all 14888
imp 14889 89
imp 2001 14890
imp 2004 14891
all 14892
* 1738 14534
s 14894
= 2065 14895
imp 14896 89
all 14897
imp 14898 89
v n22
* 1 14895
+ 14901 519
= 14900 14902
imp 14903 89
all 14904
imp 14905 89
imp 14906 89
imp 14899 14907
imp 14908 89
* 1755 14534
s 14910
= 665 14911
imp 14912 89
all 14913
imp 14914 89
* 1 14911
+ 14916 112
= 14900 14917
imp 14918 89
all 14919
imp 14920 89
imp 14921 89
imp 14915 14922
imp 14923 89
* 1772 14534
s 14925
= 169 14926
imp 14927 89
all 14928
imp 14929 89
* 1 14926
+ 14931 17
= 14900 14932
imp 14933 89
all 14934
imp 14935 89
imp 14936 89
imp 14930 14937
imp 14938 89
imp 14939 89
imp 14924 14940
imp 14941 89
imp 14942 89
imp 14909 14943
imp 14944 89
imp 14945 89
imp 2064 14946
imp 14947 89
imp 14948 89
all 14949
imp 14950 89
= 562 14895
imp 14952 89
all 14953
imp 14954 89
+ 14901 127
= 14900 14956
imp 14957 89
all 14958
imp 14959 89
imp 14960 89
imp 14955 14961
imp 14962 89
= 169 14911
imp 14964 89
all 14965
imp 14966 89
+ 14916 17
= 14900 14968
imp 14969 89
all 14970
imp 14971 89
imp 14972 89
imp 14967 14973
imp 14974 89
= 1361 14926
imp 14976 89
all 14977
imp 14978 89
+ 14931 364
= 14900 14980
imp 14981 89
all 14982
imp 14983 89
imp 14984 89
imp 14979 14985
imp 14986 89
imp 14987 89
imp 14975 14988
imp 14989 89
imp 14990 89
imp 14963 14991
imp 14992 89
imp 14993 89
imp 2064 14994
imp 14995 89
imp 14996 89
all 14997
imp 14998 89
imp 14999 89
imp 14951 15000
imp 15001 89
imp 15002 89
all 15003
imp 15004 89
imp 2004 15005
imp 2060 15006
all 15007
all 15008
imp 15009 89
imp 14893 15010
imp 15011 89
imp 15012 89
imp 2003 15013
imp 15014 89
imp 14842 15015
imp 2764 15016
all 15017
all 15018
all 15019
all 15020
imp 15021 3098
imp 2760 15022
imp 14791 15023
all 15024
all 15025
all 15026
all 15027
all 15028
= 7835 1143
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
imp 1140 15034
imp 15035 89
imp 15036 2735
imp 2722 15037
all 15038
all 15039
= 8329 2772
imp 15041 89
all 15042
imp 15043 89
imp 15044 89
imp 2770 15045
imp 15046 89
= 8329 2787
imp 15048 89
all 15049
imp 15050 89
imp 15051 89
imp 2785 15052
imp 15053 89
= 8329 2802
imp 15055 89
all 15056
imp 15057 89
imp 15058 89
imp 2800 15059
imp 15060 89
imp 15061 89
imp 15054 15062
imp 15063 89
imp 15064 89
imp 15047 15065
imp 15066 89
= 14534 2820
imp 15068 89
all 15069
imp 15070 89
imp 15071 89
imp 2819 15072
imp 15073 89
= 14534 2832
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
imp 2831 15079
imp 15080 89
= 14534 2844
imp 15082 89
all 15083
imp 15084 89
imp 15085 89
imp 2843 15086
imp 15087 89
imp 15088 89
imp 15081 15089
imp 15090 89
imp 15091 89
imp 15074 15092
imp 15093 89
imp 15094 89
imp 2008 15095
imp 15096 89
imp 15097 89
all 15098
imp 15099 89
imp 2001 15100
imp 2004 15101
all 15102
v n23
= 15104 2876
imp 15105 89
all 15106
imp 15107 89
imp 15108 89
imp 2873 15109
imp 15110 89
= 15104 2891
imp 15112 89
all 15113
imp 15114 89
imp 15115 89
imp 2889 15116
imp 15117 89
= 15104 2906
imp 15119 89
all 15120
imp 15121 89
imp 15122 89
imp 2904 15123
imp 15124 89
imp 15125 89
imp 15118 15126
imp 15127 89
imp 15128 89
imp 15111 15129
imp 15130 89
imp 15131 89
imp 2064 15132
imp 15133 89
imp 15134 89
all 15135
imp 15136 89
= 15104 2930
imp 15138 89
all 15139
imp 15140 89
imp 15141 89
imp 2929 15142
imp 15143 89
= 15104 2942
imp 15145 89
all 15146
imp 15147 89
imp 15148 89
imp 2941 15149
imp 15150 89
= 15104 2954
imp 15152 89
all 15153
imp 15154 89
imp 15155 89
imp 2953 15156
imp 15157 89
imp 15158 89
imp 15151 15159
imp 15160 89
imp 15161 89
imp 15144 15162
imp 15163 89
imp 15164 89
imp 2064 15165
imp 15166 89
imp 15167 89
all 15168
imp 15169 89
imp 15170 89
imp 15137 15171
imp 15172 89
imp 15173 89
all 15174
imp 15175 89
imp 2004 15176
imp 2060 15177
all 15178
all 15179
imp 15180 89
imp 15103 15181
imp 15182 89
imp 15183 89
imp 2003 15184
imp 15185 89
imp 15067 15186
imp 2764 15187
all 15188
all 15189
all 15190
all 15191
imp 15192 3098
imp 2760 15193
imp 15040 15194
all 15195
all 15196
all 15197
all 15198
all 15199
all 15200
spec 3108 519 4386
spec 15201 512 15202
spec 15029 127 15203
spec 14787 112 15204
spec 14410 5 15205
spec 14161 1 15206
spec 13972 563 15207
spec 13950 168 15208
mp 6958 15209 4386
mp 9618 15210 4386
mp 7618 15211 4386
mp 7335 15212 4386
mp 9874 13924 15213
intro 15214
mp 9618 4386 4386
intro 15216
intro 15217
mp 9620 4386 15218
intro 15219
dne 15220
mp 9618 15215 15221
intro 15222
mp 6958 4386 4386
intro 15224
intro 15225
mp 9620 4386 15226
intro 15227
dne 15228
mp 6958 15223 15229
intro 15230
mp 9621 15231 4386
mp 9864 4386 15232
intro 15233
gen 15234
mp 9623 4386 15235
intro 15236
dne 15237
mp 9806 4386 15238
intro 15239
gen 15240
mp 9626 9748 15241
intro 15242
dne 15243
intro 15244
mp 9450 4386 4386
intro 15246
intro 15247
mp 9452 4386 15248
intro 15249
dne 15250
mp 9450 15245 15251
intro 15252
mp 9452 4386 9318
intro 15254
dne 15255
mp 3560 15253 15256
intro 15257
mp 9453 15258 4386
mp 9597 4386 15259
intro 15260
gen 15261
mp 9455 4386 15262
intro 15263
dne 15264
mp 9543 4386 15265
intro 15266
gen 15267
mp 9458 4386 15268
intro 15269
dne 15270
mp 9502 4386 15271
intro 15272
gen 15273
mp 9461 4386 15274
intro 15275
dne 15276
intro 15277
mp 3950 4386 4386
intro 15279
intro 15280
mp 3952 4386 15281
intro 15282
dne 15283
mp 3950 15278 15284
intro 15285
mp 3952 4386 9318
intro 15287
dne 15288
mp 3560 15286 15289
intro 15290
mp 3953 15291 4386
mp 9433 4386 15292
intro 15293
gen 15294
mp 3955 4386 15295
intro 15296
dne 15297
mp 9404 4386 15298
intro 15299
gen 15300
mp 3958 4386 15301
intro 15302
dne 15303
mp 9375 4386 15304
intro 15305
gen 15306
mp 3961 4386 15307
intro 15308
dne 15309
intro 15310
intro 15311
gen 15312
gen 15313
gen 15314
gen 15315
mp 4011 4386 15316
= 5 168
= 17 222
= 112 561
imp 4874 15320
= 364 0
= 1606 5356
imp 15323 89
all 15324
imp 15325 89
+ 5361 512
= 364 15327
imp 15328 89
all 15329
imp 15330 89
imp 15331 89
imp 15326 15332
imp 15333 89
imp 15334 89
imp 5354 15335
imp 15336 89
imp 15337 89
imp 5339 15338
imp 15339 89
imp 15340 89
imp 423 15341
imp 15342 89
imp 15343 89
all 15344
imp 15345 89
imp 15322 15346
imp 4877 15347
all 15348
= 512 193
imp 1736 5437
imp 15351 89
imp 15352 89
all 15353
imp 15354 89
= 4086 5417
imp 15356 89
all 15357
imp 15358 89
+ 5422 690
= 519 15360
imp 15361 89
all 15362
imp 15363 89
imp 15364 89
imp 15359 15365
imp 15366 89
imp 15367 89
imp 5466 15368
imp 15369 89
imp 15370 89
imp 5454 15371
imp 15372 89
imp 15373 89
imp 1736 15374
imp 15375 89
imp 15376 89
all 15377
imp 15378 89
imp 15379 89
imp 15355 15380
imp 15381 89
imp 15382 89
all 15383
imp 15384 89
imp 15350 15385
imp 4943 15386
all 15387
all 15388
imp 15389 89
imp 15349 15390
imp 15391 89
imp 15392 89
imp 15321 15393
= 7 6
imp 15395 89
all 15396
imp 15397 89
= 169 168
imp 15399 89
all 15400
imp 15401 89
* 1191 17
s 15403
* 15404 112
s 15405
= 216 15406
imp 15407 89
all 15408
imp 15409 89
* 1 15406
+ 15411 0
= 127 15412
imp 15413 89
all 15414
imp 15415 89
imp 15416 89
imp 15410 15417
imp 15418 89
+ 15403 51
s 15420
* 15421 112
s 15422
= 1606 15423
imp 15424 89
all 15425
imp 15426 89
* 1 15423
+ 15428 512
= 127 15429
imp 15430 89
all 15431
imp 15432 89
imp 15433 89
imp 15427 15434
imp 15435 89
+ 15403 792
s 15437
* 15438 112
s 15439
= 7 15440
imp 15441 89
all 15442
imp 15443 89
* 1 15440
+ 15445 5
= 127 15446
imp 15447 89
all 15448
imp 15449 89
imp 15450 89
imp 15444 15451
imp 15452 89
imp 15453 89
imp 15436 15454
imp 15455 89
imp 15456 89
imp 15419 15457
imp 15458 89
= 1 563
imp 4874 15460
= 512 0
= 7 127
imp 15463 89
all 15464
imp 15465 89
imp 15466 5614
imp 15467 89
imp 15468 89
all 15469
imp 15470 89
imp 15462 15471
imp 4877 15472
all 15473
= 519 193
imp 2008 5637
imp 15476 89
imp 15477 89
all 15478
imp 15479 89
imp 2008 5673
imp 15481 89
imp 15482 89
all 15483
imp 15484 89
imp 15485 89
imp 15480 15486
imp 15487 89
imp 15488 89
all 15489
imp 15490 89
imp 15475 15491
imp 4943 15492
all 15493
all 15494
imp 15495 89
imp 15474 15496
imp 15497 89
imp 15498 89
imp 15461 15499
imp 15500 89
imp 15459 15501
imp 15402 15502
= 216 8776
imp 15504 89
all 15505
imp 15506 89
+ 8781 0
= 364 15508
imp 15509 89
all 15510
imp 15511 89
imp 15512 89
imp 15507 15513
imp 15514 89
= 169 8791
imp 15516 89
all 15517
imp 15518 89
+ 8796 17
= 364 15520
imp 15521 89
all 15522
imp 15523 89
imp 15524 89
imp 15519 15525
imp 15526 89
= 7 8806
imp 15528 89
all 15529
imp 15530 89
+ 8811 5
= 364 15532
imp 15533 89
all 15534
imp 15535 89
imp 15536 89
imp 15531 15537
imp 15538 89
imp 15539 89
imp 15527 15540
imp 15541 89
imp 15542 89
imp 15515 15543
imp 15544 89
imp 1736 5802
imp 15546 89
imp 15547 89
all 15548
imp 15549 89
imp 2001 15550
imp 4877 15551
all 15552
= 7 519
imp 15554 89
all 15555
imp 15556 89
= 216 1932
imp 15558 89
all 15559
imp 15560 89
+ 1937 0
= 739 15562
imp 15563 89
all 15564
imp 15565 89
imp 15566 89
imp 15561 15567
imp 15568 89
imp 15569 1979
imp 15570 89
imp 15571 89
imp 15557 15572
imp 15573 89
imp 15574 89
all 15575
imp 15576 89
imp 15557 5861
imp 15578 89
imp 15579 89
all 15580
imp 15581 89
imp 15582 89
imp 15577 15583
imp 15584 89
imp 15585 89
all 15586
imp 15587 89
imp 2004 15588
imp 4943 15589
all 15590
all 15591
imp 15592 89
imp 15553 15593
imp 15594 89
imp 15595 89
imp 5571 15596
imp 15597 89
imp 15545 15598
imp 8712 15599
all 15600
imp 8829 3903
all 15602
all 15603
spec 3559 1 4386
spec 15604 0 15605
spec 15601 127 15606
spec 15503 112 15607
spec 92 193 4386
mp 15398 15608 15609
mp 3647 15610 4386
mp 15321 4386 4386
intro 15612
intro 15613
mp 15394 15611 15614
intro 15615
dne 15616
refl 0
law 15618
mp 4874 15617 15619
intro 15620
mp 3647 4386 4386
intro 15622
intro 15623
mp 3649 4386 15624
intro 15625
dne 15626
mp 3647 15621 15627
intro 15628
mp 3649 4386 9318
intro 15630
dne 15631
mp 3560 15629 15632
intro 15633
mp 3650 15634 4386
mp 15320 4386 15635
intro 15636
gen 15637
mp 3652 4386 15638
intro 15639
dne 15640
mp 15319 4386 15641
intro 15642
gen 15643
mp 3655 4386 15644
intro 15645
dne 15646
mp 15318 4386 15647
intro 15648
gen 15649
mp 3658 4386 15650
intro 15651
dne 15652
intro 15653
gen 15654
gen 15655
mp 3662 4386 15656
imp 3728 3871
imp 15658 89
imp 15659 89
imp 3575 15660
imp 15661 89
imp 15662 89
imp 3560 15663
imp 15664 89
imp 15665 89
all 15666
imp 15667 89
imp 15668 89
all 15669
imp 15670 89
imp 15671 89
all 15672
imp 15673 89
imp 3728 6663
imp 15675 89
imp 15676 89
imp 3846 15677
imp 15678 89
imp 15679 89
imp 3560 15680
imp 15681 89
imp 15682 89
all 15683
imp 15684 89
imp 15685 89
all 15686
imp 15687 89
imp 15688 89
all 15689
imp 15690 89
imp 3560 7167
imp 15692 89
imp 15693 89
all 15694
imp 15695 89
imp 15696 89
all 15697
imp 15698 89
imp 15699 89
all 15700
imp 15701 89
= 1606 4884
imp 15703 89
all 15704
imp 15705 89
+ 4889 512
= 127 15707
imp 15708 89
all 15709
imp 15710 89
imp 15711 89
imp 15706 15712
imp 15713 89
= 1361 4914
imp 15715 89
all 15716
imp 15717 89
+ 4919 364
= 127 15719
imp 15720 89
all 15721
imp 15722 89
imp 15723 89
imp 15718 15724
imp 15725 89
imp 15726 89
imp 4912 15727
imp 15728 89
imp 15729 89
imp 15714 15730
imp 15731 89
imp 15732 89
imp 379 15733
imp 15734 89
imp 15735 89
all 15736
= 561 561
= 563 193
imp 4874 15346
imp 15739 15740
all 15741
= 864 6
= 6884 5387
imp 15744 89
all 15745
imp 15746 89
+ 5392 6882
= 519 15748
imp 15749 89
all 15750
imp 15751 89
imp 15752 89
imp 15747 15753
imp 15754 89
imp 15755 5434
imp 15756 89
imp 15757 89
imp 1736 15758
imp 15759 89
imp 15760 89
all 15761
imp 15762 89
imp 15763 15380
imp 15764 89
imp 15765 89
all 15766
imp 15767 89
imp 4877 15768
imp 15743 15769
all 15770
all 15771
imp 15772 89
imp 15742 15773
= 561 0
= 112 51
imp 15775 15776
imp 15774 89
imp 15778 89
imp 15777 15779
= 3750 15406
imp 15781 89
all 15782
imp 15783 89
+ 15411 864
= 127 15785
imp 15786 89
all 15787
imp 15788 89
imp 15789 89
imp 15784 15790
imp 15791 89
= 216 15423
imp 15793 89
all 15794
imp 15795 89
+ 15428 0
= 127 15797
imp 15798 89
all 15799
imp 15800 89
imp 15801 89
imp 15796 15802
imp 15803 89
imp 15804 15454
imp 15805 89
imp 15806 89
imp 15792 15807
imp 15808 89
= 563 0
imp 15810 860
= 864 193
imp 4874 15471
imp 15812 15813
all 15814
= 1091 6
= 7114 1801
imp 15817 89
all 15818
imp 15819 89
+ 1806 7112
= 690 15821
imp 15822 89
all 15823
imp 15824 89
imp 15825 89
imp 15820 15826
imp 15827 89
imp 15828 1848
imp 15829 89
imp 15830 89
imp 2008 15831
imp 15832 89
imp 15833 89
all 15834
imp 15835 89
imp 15836 15486
imp 15837 89
imp 15838 89
all 15839
imp 15840 89
imp 4877 15841
imp 15816 15842
all 15843
all 15844
imp 15845 89
imp 15815 15846
imp 15847 89
imp 15848 89
imp 15811 15849
imp 15850 89
imp 15809 15851
imp 15402 15852
= 3793 8776
imp 15854 89
all 15855
imp 15856 89
+ 8781 1091
= 364 15858
imp 15859 89
all 15860
imp 15861 89
imp 15862 89
imp 15857 15863
imp 15864 89
imp 15865 15543
imp 15866 89
imp 7173 2002
imp 7176 15551
all 15869
= 7215 1932
imp 15871 89
all 15872
imp 15873 89
+ 1937 7213
= 739 15875
imp 15876 89
all 15877
imp 15878 89
imp 15879 89
imp 15874 15880
imp 15881 89
imp 15882 1979
imp 15883 89
imp 15884 89
imp 15557 15885
imp 15886 89
imp 15887 89
all 15888
imp 15889 89
imp 15890 15583
imp 15891 89
imp 15892 89
all 15893
imp 15894 89
imp 2004 15895
imp 7208 15896
all 15897
all 15898
imp 15899 89
imp 15870 15900
imp 15901 89
imp 15902 89
imp 15868 15903
imp 15904 89
imp 15867 15905
imp 8712 15906
all 15907
spec 15604 561 15605
spec 15908 0 15909
spec 15853 112 15910
mp 15398 15911 15609
mp 3692 15912 4386
mp 15778 4386 4386
intro 15914
intro 15915
mp 15780 15913 15916
intro 15917
dne 15918
mp 15742 4386 4386
intro 15920
intro 15921
mp 15774 15919 15922
intro 15923
dne 15924
spec 15741 127 15925
refl 561
law 15927
mp 15738 15926 15928
mp 4874 15929 15619
= 7127 3562
imp 15931 89
all 15932
imp 15933 89
+ 3567 739
= 112 15935
imp 15936 89
all 15937
imp 15938 89
imp 15939 89
imp 15934 15940
imp 15941 89
imp 3728 7094
imp 15943 89
imp 15944 89
imp 15942 15945
imp 15946 89
imp 15947 89
imp 3560 15948
imp 15949 89
imp 15950 89
all 15951
imp 15952 89
imp 15953 89
all 15954
imp 15955 89
imp 15956 89
all 15957
imp 15958 89
= 7 168
imp 15960 89
all 15961
imp 15962 89
= 562 864
imp 15964 89
all 15965
imp 15966 89
imp 15967 3092
all 15968
all 15969
all 15970
all 15971
* 15404 127
s 15973
= 2065 15974
imp 15975 89
all 15976
imp 15977 89
* 1 15974
+ 15979 519
= 364 15980
imp 15981 89
all 15982
imp 15983 89
imp 15984 89
imp 15978 15985
imp 15986 89
* 15421 127
s 15988
= 793 15989
imp 15990 89
all 15991
imp 15992 89
* 1 15989
+ 15994 51
= 364 15995
imp 15996 89
all 15997
imp 15998 89
imp 15999 89
imp 15993 16000
imp 16001 89
* 15438 127
s 16003
= 7 16004
imp 16005 89
all 16006
imp 16007 89
* 1 16004
+ 16009 5
= 364 16010
imp 16011 89
all 16012
imp 16013 89
imp 16014 89
imp 16008 16015
imp 16016 89
imp 16017 89
imp 16002 16018
imp 16019 89
imp 16020 89
imp 15987 16021
imp 16022 89
imp 9445 3731
imp 16024 89
imp 16025 89
imp 3560 16026
imp 16027 89
imp 16028 89
all 16029
imp 16030 89
imp 16031 89
all 16032
imp 16033 89
imp 16034 89
all 16035
imp 16036 89
imp 16023 16037
imp 586 16038
imp 7335 16039
= 665 561
imp 16041 89
all 16042
imp 16043 89
* 8713 364
s 16045
= 4086 16046
imp 16047 89
all 16048
imp 16049 89
* 1 16046
+ 16051 690
= 512 16052
imp 16053 89
all 16054
imp 16055 89
imp 16056 89
imp 16050 16057
imp 16058 89
* 8730 364
s 16060
= 169 16061
imp 16062 89
all 16063
imp 16064 89
* 1 16061
+ 16066 17
= 512 16067
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
imp 16065 16072
imp 16073 89
* 8747 364
s 16075
= 7 16076
imp 16077 89
all 16078
imp 16079 89
* 1 16076
+ 16081 5
= 512 16082
imp 16083 89
all 16084
imp 16085 89
imp 16086 89
imp 16080 16087
imp 16088 89
imp 16089 89
imp 16074 16090
imp 16091 89
imp 16092 89
imp 16059 16093
imp 16094 89
= 9776 3562
imp 16096 89
all 16097
imp 16098 89
+ 3567 1203
= 112 16100
imp 16101 89
all 16102
imp 16103 89
imp 16104 89
imp 16099 16105
imp 16106 89
imp 16107 3609
imp 16108 89
imp 16109 89
imp 3560 16110
imp 16111 89
imp 16112 89
all 16113
imp 16114 89
imp 16115 89
all 16116
imp 16117 89
imp 16118 89
all 16119
imp 16120 89
imp 16095 16121
imp 16044 16122
imp 3310 16123
all 16124
imp 567 3624
imp 7480 16126
all 16127
all 16128
imp 3057 3623
imp 15967 16130
imp 7618 16131
all 16132
all 16133
all 16134
imp 3326 7951
all 16136
all 16137
all 16138
all 16139
imp 1277 3623
imp 1220 16141
imp 16140 16142
all 16143
all 16144
all 16145
all 16146
= 2389 3334
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
imp 3332 16152
imp 16153 89
= 2389 3349
imp 16155 89
all 16156
imp 16157 89
imp 16158 89
imp 3347 16159
imp 16160 89
= 2389 3364
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
imp 3362 16166
imp 16167 89
imp 16168 89
imp 16161 16169
imp 16170 89
imp 16171 89
imp 16154 16172
imp 16173 89
= 2874 3382
imp 16175 89
all 16176
imp 16177 89
imp 16178 89
imp 3381 16179
imp 16180 89
= 2874 3394
imp 16182 89
all 16183
imp 16184 89
imp 16185 89
imp 3393 16186
imp 16187 89
= 2874 3406
imp 16189 89
all 16190
imp 16191 89
imp 16192 89
imp 3405 16193
imp 16194 89
imp 16195 89
imp 16188 16196
imp 16197 89
imp 16198 89
imp 16181 16199
imp 16200 89
imp 16201 89
imp 2008 16202
imp 16203 89
imp 16204 89
all 16205
imp 16206 89
imp 2001 16207
imp 2004 16208
all 16209
= 8074 3436
imp 16211 89
all 16212
imp 16213 89
imp 16214 89
imp 3434 16215
imp 16216 89
= 8074 3451
imp 16218 89
all 16219
imp 16220 89
imp 16221 89
imp 3449 16222
imp 16223 89
= 8074 3466
imp 16225 89
all 16226
imp 16227 89
imp 16228 89
imp 3464 16229
imp 16230 89
imp 16231 89
imp 16224 16232
imp 16233 89
imp 16234 89
imp 16217 16235
imp 16236 89
imp 16237 89
imp 2064 16238
imp 16239 89
imp 16240 89
all 16241
imp 16242 89
= 8074 3490
imp 16244 89
all 16245
imp 16246 89
imp 16247 89
imp 3489 16248
imp 16249 89
= 8074 3502
imp 16251 89
all 16252
imp 16253 89
imp 16254 89
imp 3501 16255
imp 16256 89
= 8074 3514
imp 16258 89
all 16259
imp 16260 89
imp 16261 89
imp 3513 16262
imp 16263 89
imp 16264 89
imp 16257 16265
imp 16266 89
imp 16267 89
imp 16250 16268
imp 16269 89
imp 16270 89
imp 2064 16271
imp 16272 89
imp 16273 89
all 16274
imp 16275 89
imp 16276 89
imp 16243 16277
imp 16278 89
imp 16279 89
all 16280
imp 16281 89
imp 2004 16282
imp 2060 16283
all 16284
all 16285
imp 16286 89
imp 16210 16287
imp 16288 89
imp 16289 89
imp 2003 16290
imp 16291 89
imp 16174 16292
imp 3326 16293
all 16294
all 16295
all 16296
all 16297
= 1141 1285
imp 16299 89
all 16300
imp 16301 89
imp 16302 89
imp 1283 16303
imp 16304 89
= 1141 1300
imp 16306 89
all 16307
imp 16308 89
imp 16309 89
imp 1298 16310
imp 16311 89
= 1141 1315
imp 16313 89
all 16314
imp 16315 89
imp 16316 89
imp 1313 16317
imp 16318 89
imp 16319 89
imp 16312 16320
imp 16321 89
imp 16322 89
imp 16305 16323
imp 16324 89
imp 16325 3623
imp 1220 16326
imp 16298 16327
all 16328
all 16329
all 16330
all 16331
all 16332
spec 3632 112 4386
spec 16333 17 16334
spec 16147 6 16335
spec 16135 1 16336
spec 16129 364 16337
spec 16125 51 16338
spec 16040 127 16339
mp 15972 16340 4386
= 25 168
imp 16342 89
all 16343
imp 16344 89
imp 121 186
imp 756 16346
= 665 5
imp 16348 89
all 16349
imp 16350 89
imp 108 16351
imp 787 16352
all 16353
spec 125 193 4386
spec 16354 5 16355
spec 16347 6 16356
mp 379 16357 4386
spec 102 5 4386
mp 16345 16358 16359
mp 15963 16341 16360
mp 15732 16361 4386
intro 16362
mp 15732 4386 4386
intro 16364
intro 16365
mp 15734 4386 16366
intro 16367
dne 16368
mp 15732 16363 16369
intro 16370
mp 379 4386 4386
intro 16372
intro 16373
mp 15734 4386 16374
intro 16375
dne 16376
mp 379 16371 16377
intro 16378
mp 15735 16379 4386
mp 15959 4386 16380
intro 16381
gen 16382
mp 15737 15930 16383
intro 16384
dne 16385
intro 16386
mp 3692 4386 4386
intro 16388
intro 16389
mp 3694 4386 16390
intro 16391
dne 16392
mp 3692 16387 16393
intro 16394
mp 3694 4386 9318
intro 16396
dne 16397
mp 3560 16395 16398
intro 16399
mp 3695 16400 4386
mp 15702 4386 16401
intro 16402
gen 16403
mp 3697 4386 16404
intro 16405
dne 16406
mp 15691 4386 16407
intro 16408
gen 16409
mp 3700 4386 16410
intro 16411
dne 16412
mp 15674 4386 16413
intro 16414
gen 16415
mp 3703 4386 16416
intro 16417
dne 16418
intro 16419
gen 16420
gen 16421
mp 3748 4386 16422
imp 6694 4127
imp 16424 89
imp 16425 89
imp 3560 16426
imp 16427 89
imp 16428 89
all 16429
imp 16430 89
imp 16431 89
all 16432
imp 16433 89
imp 16434 89
all 16435
imp 16436 89
imp 3858 6663
imp 16438 89
imp 16439 89
imp 4098 16440
imp 16441 89
imp 16442 89
imp 3560 16443
imp 16444 89
imp 16445 89
all 16446
imp 16447 89
imp 16448 89
all 16449
imp 16450 89
imp 16451 89
all 16452
imp 16453 89
imp 16454 89
imp 16437 16455
imp 16456 89
imp 16457 89
all 16458
imp 16459 89
imp 7081 4187
imp 16461 89
imp 16462 89
imp 3560 16463
imp 16464 89
imp 16465 89
all 16466
imp 16467 89
imp 16468 89
all 16469
imp 16470 89
imp 16471 89
all 16472
imp 16473 89
imp 3858 6707
imp 16475 89
imp 16476 89
imp 15942 16477
imp 16478 89
imp 16479 89
imp 3560 16480
imp 16481 89
imp 16482 89
all 16483
imp 16484 89
imp 16485 89
all 16486
imp 16487 89
imp 16488 89
all 16489
imp 16490 89
imp 16491 89
imp 16474 16492
imp 16493 89
imp 16494 89
all 16495
imp 16496 89
= 7127 3577
imp 16498 89
all 16499
imp 16500 89
+ 3582 739
= 112 16502
imp 16503 89
all 16504
imp 16505 89
imp 16506 89
imp 16501 16507
imp 16508 89
imp 16509 3606
imp 16510 89
imp 16511 89
imp 7126 16512
imp 16513 89
imp 16514 89
imp 3560 16515
imp 16516 89
imp 16517 89
all 16518
imp 16519 89
imp 16520 89
all 16521
imp 16522 89
imp 16523 89
all 16524
imp 16525 89
imp 3858 7094
imp 16527 89
imp 16528 89
imp 9445 16529
imp 16530 89
imp 16531 89
imp 3560 16532
imp 16533 89
imp 16534 89
all 16535
imp 16536 89
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
imp 16526 16544
imp 16545 89
imp 16546 89
all 16547
imp 16548 89
= 6682 5326
imp 16550 89
all 16551
imp 16552 89
+ 5331 3301
= 364 16554
imp 16555 89
all 16556
imp 16557 89
imp 16558 89
imp 16553 16559
imp 16560 89
= 2065 5341
imp 16562 89
all 16563
imp 16564 89
+ 5346 519
= 364 16566
imp 16567 89
all 16568
imp 16569 89
imp 16570 89
imp 16565 16571
imp 16572 89
= 169 5356
imp 16574 89
all 16575
imp 16576 89
+ 5361 17
= 364 16578
imp 16579 89
all 16580
imp 16581 89
imp 16582 89
imp 16577 16583
imp 16584 89
imp 16585 89
imp 16573 16586
imp 16587 89
imp 16588 89
imp 16561 16589
imp 16590 89
imp 16591 89
imp 423 16592
imp 16593 89
imp 16594 89
all 16595
imp 16596 89
= 4086 5326
imp 16598 89
all 16599
imp 16600 89
+ 5331 690
= 364 16602
imp 16603 89
all 16604
imp 16605 89
imp 16606 89
imp 16601 16607
imp 16608 89
= 169 5341
imp 16610 89
all 16611
imp 16612 89
+ 5346 17
= 364 16614
imp 16615 89
all 16616
imp 16617 89
imp 16618 89
imp 16613 16619
imp 16620 89
imp 16621 15335
imp 16622 89
imp 16623 89
imp 16609 16624
imp 16625 89
imp 16626 89
imp 423 16627
imp 16628 89
imp 16629 89
all 16630
imp 16631 89
imp 16632 89
imp 16597 16633
imp 16634 89
imp 16635 89
all 16636
= 563 563
= 864 864
= 6884 4946
imp 16640 89
all 16641
imp 16642 89
+ 4951 6882
= 512 16644
imp 16645 89
all 16646
imp 16647 89
imp 16648 89
imp 16643 16649
imp 16650 89
imp 16651 4993
imp 16652 89
imp 16653 89
imp 15466 16654
imp 16655 89
imp 16656 89
all 16657
imp 16658 89
= 7127 4946
imp 16660 89
all 16661
imp 16662 89
+ 4951 739
= 512 16664
imp 16665 89
all 16666
imp 16667 89
imp 16668 89
imp 16663 16669
imp 16670 89
= 2065 4976
imp 16672 89
all 16673
imp 16674 89
+ 4981 519
= 512 16676
imp 16677 89
all 16678
imp 16679 89
imp 16680 89
imp 16675 16681
imp 16682 89
imp 16683 89
imp 5025 16684
imp 16685 89
imp 16686 89
imp 16671 16687
imp 16688 89
imp 16689 89
imp 15466 16690
imp 16691 89
imp 16692 89
all 16693
imp 16694 89
imp 16695 89
imp 16659 16696
imp 16697 89
imp 16698 89
all 16699
imp 16700 89
imp 15739 16701
imp 16639 16702
= 7114 5387
imp 16704 89
all 16705
imp 16706 89
+ 5392 7112
= 519 16708
imp 16709 89
all 16710
imp 16711 89
imp 16712 89
imp 16707 16713
imp 16714 89
imp 16715 5434
imp 16716 89
imp 16717 89
imp 1736 16718
imp 16719 89
imp 16720 89
all 16721
imp 16722 89
imp 16723 15380
imp 16724 89
imp 16725 89
all 16726
imp 16727 89
imp 15812 16728
imp 15816 16729
all 16730
imp 15810 15346
imp 15812 16732
all 16733
all 16731
imp 16735 89
imp 16734 16736
= 112 888
imp 15810 16738
imp 16737 89
imp 16740 89
imp 16739 16741
= 3793 15406
imp 16743 89
all 16744
imp 16745 89
+ 15411 1091
= 127 16747
imp 16748 89
all 16749
imp 16750 89
imp 16751 89
imp 16746 16752
imp 16753 89
= 3750 15423
imp 16755 89
all 16756
imp 16757 89
+ 15428 864
= 127 16759
imp 16760 89
all 16761
imp 16762 89
imp 16763 89
imp 16758 16764
imp 16765 89
imp 16766 15454
imp 16767 89
imp 16768 89
imp 16754 16769
imp 16770 89
= 1 1099
imp 7173 16772
imp 7173 15471
imp 7176 16774
all 16775
= 7215 1801
imp 16777 89
all 16778
imp 16779 89
+ 1806 7213
= 690 16781
imp 16782 89
all 16783
imp 16784 89
imp 16785 89
imp 16780 16786
imp 16787 89
imp 16788 1848
imp 16789 89
imp 16790 89
imp 2008 16791
imp 16792 89
imp 16793 89
all 16794
imp 16795 89
imp 16796 15486
imp 16797 89
imp 16798 89
all 16799
imp 16800 89
imp 7176 16801
imp 7208 16802
all 16803
all 16804
imp 16805 89
imp 16776 16806
imp 16807 89
imp 16808 89
imp 16773 16809
imp 16810 89
imp 16771 16811
imp 15402 16812
= 6682 8776
imp 16814 89
all 16815
imp 16816 89
+ 8781 3301
= 364 16818
imp 16819 89
all 16820
imp 16821 89
imp 16822 89
imp 16817 16823
imp 16824 89
imp 16825 15543
imp 16826 89
imp 7391 2002
imp 7393 15551
all 16829
= 7413 1932
imp 16831 89
all 16832
imp 16833 89
+ 1937 7411
= 739 16835
imp 16836 89
all 16837
imp 16838 89
imp 16839 89
imp 16834 16840
imp 16841 89
imp 16842 1979
imp 16843 89
imp 16844 89
imp 15557 16845
imp 16846 89
imp 16847 89
all 16848
imp 16849 89
imp 16850 15583
imp 16851 89
imp 16852 89
all 16853
imp 16854 89
imp 2004 16855
imp 7406 16856
all 16857
all 16858
imp 16859 89
imp 16830 16860
imp 16861 89
imp 16862 89
imp 16828 16863
imp 16864 89
imp 16827 16865
imp 8712 16866
all 16867
spec 15604 563 15605
spec 16868 561 16869
spec 16813 112 16870
mp 15398 16871 15609
mp 3779 16872 4386
mp 16740 4386 4386
intro 16874
intro 16875
mp 16742 16873 16876
intro 16877
dne 16878
mp 16735 4386 4386
intro 16880
intro 16881
mp 16737 16879 16882
intro 16883
dne 16884
spec 16731 364 16885
spec 16703 127 16886
refl 563
law 16888
mp 16638 16887 16889
mp 15738 16890 15928
= 7236 3577
imp 16892 89
all 16893
imp 16894 89
+ 3582 1141
= 112 16896
imp 16897 89
all 16898
imp 16899 89
imp 16900 89
imp 16895 16901
imp 16902 89
imp 16903 3606
imp 16904 89
imp 16905 89
imp 9473 16906
imp 16907 89
imp 16908 89
imp 3560 16909
imp 16910 89
imp 16911 89
all 16912
imp 16913 89
imp 16914 89
all 16915
imp 16916 89
imp 16917 89
all 16918
imp 16919 89
imp 3858 7140
imp 16921 89
imp 16922 89
imp 16107 16923
imp 16924 89
imp 16925 89
imp 3560 16926
imp 16927 89
imp 16928 89
all 16929
imp 16930 89
imp 16931 89
all 16932
imp 16933 89
imp 16934 89
all 16935
imp 16936 89
imp 16937 89
imp 16920 16938
imp 16939 89
imp 16940 89
all 16941
imp 16942 89
spec 16941 1 4386
imp 16903 3871
imp 16945 89
imp 16946 89
imp 9473 16947
imp 16948 89
imp 16949 89
imp 3560 16950
imp 16951 89
imp 16952 89
all 16953
imp 16954 89
imp 16955 89
all 16956
imp 16957 89
imp 16958 89
all 16959
imp 16960 89
= 169 561
imp 16962 89
all 16963
imp 16964 89
* 15404 364
s 16966
= 6884 16967
imp 16968 89
all 16969
imp 16970 89
* 1 16967
+ 16972 6882
= 512 16973
imp 16974 89
all 16975
imp 16976 89
imp 16977 89
imp 16971 16978
imp 16979 89
* 15421 364
s 16981
= 4086 16982
imp 16983 89
all 16984
imp 16985 89
* 1 16982
+ 16987 690
= 512 16988
imp 16989 89
all 16990
imp 16991 89
imp 16992 89
imp 16986 16993
imp 16994 89
* 15438 364
s 16996
= 7 16997
imp 16998 89
all 16999
imp 17000 89
* 1 16997
+ 17002 5
= 512 17003
imp 17004 89
all 17005
imp 17006 89
imp 17007 89
imp 17001 17008
imp 17009 89
imp 17010 89
imp 16995 17011
imp 17012 89
imp 17013 89
imp 16980 17014
imp 17015 89
= 9776 3577
imp 17017 89
all 17018
imp 17019 89
+ 3582 1203
= 112 17021
imp 17022 89
all 17023
imp 17024 89
imp 17025 89
imp 17020 17026
imp 17027 89
imp 17028 3606
imp 17029 89
imp 17030 89
imp 9514 17031
imp 17032 89
imp 17033 89
imp 3560 17034
imp 17035 89
imp 17036 89
all 17037
imp 17038 89
imp 17039 89
all 17040
imp 17041 89
imp 17042 89
all 17043
imp 17044 89
imp 17016 17045
imp 16965 17046
imp 3310 17047
= 665 563
imp 17049 89
all 17050
imp 17051 89
* 8713 512
s 17053
= 7114 17054
imp 17055 89
all 17056
imp 17057 89
* 1 17054
+ 17059 7112
= 519 17060
imp 17061 89
all 17062
imp 17063 89
imp 17064 89
imp 17058 17065
imp 17066 89
* 8730 512
s 17068
= 169 17069
imp 17070 89
all 17071
imp 17072 89
* 1 17069
+ 17074 17
= 519 17075
imp 17076 89
all 17077
imp 17078 89
imp 17079 89
imp 17073 17080
imp 17081 89
* 8747 512
s 17083
= 7 17084
imp 17085 89
all 17086
imp 17087 89
* 1 17084
+ 17089 5
= 519 17090
imp 17091 89
all 17092
imp 17093 89
imp 17094 89
imp 17088 17095
imp 17096 89
imp 17097 89
imp 17082 17098
imp 17099 89
imp 17100 89
imp 17067 17101
imp 17102 89
imp 9555 3609
imp 17104 89
imp 17105 89
imp 3560 17106
imp 17107 89
imp 17108 89
all 17109
imp 17110 89
imp 17111 89
all 17112
imp 17113 89
imp 17114 89
all 17115
imp 17116 89
imp 17103 17117
imp 17052 17118
imp 7480 17119
all 17120
imp 7330 16141
imp 13936 17122
all 17123
all 17124
all 17125
imp 3326 8190
all 17127
all 17128
all 17129
all 17130
imp 1521 3623
imp 1220 17132
imp 17131 17133
all 17134
all 17135
all 17136
all 17137
= 2867 3334
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
imp 3332 17143
imp 17144 89
= 2867 3349
imp 17146 89
all 17147
imp 17148 89
imp 17149 89
imp 3347 17150
imp 17151 89
= 2867 3364
imp 17153 89
all 17154
imp 17155 89
imp 17156 89
imp 3362 17157
imp 17158 89
imp 17159 89
imp 17152 17160
imp 17161 89
imp 17162 89
imp 17145 17163
imp 17164 89
= 7835 3382
imp 17166 89
all 17167
imp 17168 89
imp 17169 89
imp 3381 17170
imp 17171 89
= 7835 3394
imp 17173 89
all 17174
imp 17175 89
imp 17176 89
imp 3393 17177
imp 17178 89
= 7835 3406
imp 17180 89
all 17181
imp 17182 89
imp 17183 89
imp 3405 17184
imp 17185 89
imp 17186 89
imp 17179 17187
imp 17188 89
imp 17189 89
imp 17172 17190
imp 17191 89
imp 17192 89
imp 2008 17193
imp 17194 89
imp 17195 89
all 17196
imp 17197 89
imp 2001 17198
imp 2004 17199
all 17200
= 8329 3436
imp 17202 89
all 17203
imp 17204 89
imp 17205 89
imp 3434 17206
imp 17207 89
= 8329 3451
imp 17209 89
all 17210
imp 17211 89
imp 17212 89
imp 3449 17213
imp 17214 89
= 8329 3466
imp 17216 89
all 17217
imp 17218 89
imp 17219 89
imp 3464 17220
imp 17221 89
imp 17222 89
imp 17215 17223
imp 17224 89
imp 17225 89
imp 17208 17226
imp 17227 89
imp 17228 89
imp 2064 17229
imp 17230 89
imp 17231 89
all 17232
imp 17233 89
= 8329 3490
imp 17235 89
all 17236
imp 17237 89
imp 17238 89
imp 3489 17239
imp 17240 89
= 8329 3502
imp 17242 89
all 17243
imp 17244 89
imp 17245 89
imp 3501 17246
imp 17247 89
= 8329 3514
imp 17249 89
all 17250
imp 17251 89
imp 17252 89
imp 3513 17253
imp 17254 89
imp 17255 89
imp 17248 17256
imp 17257 89
imp 17258 89
imp 17241 17259
imp 17260 89
imp 17261 89
imp 2064 17262
imp 17263 89
imp 17264 89
all 17265
imp 17266 89
imp 17267 89
imp 17234 17268
imp 17269 89
imp 17270 89
all 17271
imp 17272 89
imp 2004 17273
imp 2060 17274
all 17275
all 17276
imp 17277 89
imp 17201 17278
imp 17279 89
imp 17280 89
imp 2003 17281
imp 17282 89
imp 17165 17283
imp 3326 17284
all 17285
all 17286
all 17287
all 17288
= 1203 1285
imp 17290 89
all 17291
imp 17292 89
imp 17293 89
imp 1283 17294
imp 17295 89
= 1203 1300
imp 17297 89
all 17298
imp 17299 89
imp 17300 89
imp 1298 17301
imp 17302 89
= 1203 1315
imp 17304 89
all 17305
imp 17306 89
imp 17307 89
imp 1313 17308
imp 17309 89
imp 17310 89
imp 17303 17311
imp 17312 89
imp 17313 89
imp 17296 17314
imp 17315 89
imp 17316 3623
imp 1220 17317
imp 17289 17318
all 17319
all 17320
all 17321
all 17322
all 17323
spec 3632 127 4386
spec 17324 112 17325
spec 17138 168 17326
spec 17126 1 17327
spec 16134 1091 17328
spec 17121 512 17329
spec 17048 5 17330
mp 7335 17331 4386
= 113 222
imp 17333 89
all 17334
imp 17335 89
= 169 127
imp 17337 89
all 17338
imp 17339 89
imp 635 186
imp 17340 17341
spec 16354 17 16355
spec 17342 168 17343
mp 423 17344 4386
spec 102 17 4386
mp 17336 17345 17346
mp 226 17332 17347
mp 16591 17348 4386
intro 17349
mp 16591 4386 4386
intro 17351
intro 17352
mp 16593 4386 17353
intro 17354
dne 17355
mp 16591 17350 17356
intro 17357
mp 423 4386 4386
intro 17359
intro 17360
mp 16593 4386 17361
intro 17362
dne 17363
mp 423 17358 17364
intro 17365
mp 16594 17366 4386
mp 16961 4386 17367
intro 17368
gen 17369
mp 16596 4386 17370
intro 17371
dne 17372
mp 16526 4386 17373
imp 3590 7140
imp 17375 89
imp 17376 89
imp 16107 17377
imp 17378 89
imp 17379 89
imp 3560 17380
imp 17381 89
imp 17382 89
all 17383
imp 17384 89
imp 17385 89
all 17386
imp 17387 89
imp 17388 89
all 17389
imp 17390 89
= 7127 16967
imp 17392 89
all 17393
imp 17394 89
+ 16972 739
= 512 17396
imp 17397 89
all 17398
imp 17399 89
imp 17400 89
imp 17395 17401
imp 17402 89
= 665 16982
imp 17404 89
all 17405
imp 17406 89
+ 16987 112
= 512 17408
imp 17409 89
all 17410
imp 17411 89
imp 17412 89
imp 17407 17413
imp 17414 89
imp 17415 17011
imp 17416 89
imp 17417 89
imp 17403 17418
imp 17419 89
= 9834 3562
imp 17421 89
all 17422
imp 17423 89
+ 3567 1440
= 112 17425
imp 17426 89
all 17427
imp 17428 89
imp 17429 89
imp 17424 17430
imp 17431 89
imp 17432 3820
imp 17433 89
imp 17434 89
imp 3560 17435
imp 17436 89
imp 17437 89
all 17438
imp 17439 89
imp 17440 89
all 17441
imp 17442 89
imp 17443 89
all 17444
imp 17445 89
imp 17420 17446
imp 16965 17447
imp 3310 17448
= 7236 17054
imp 17450 89
all 17451
imp 17452 89
+ 17059 1141
= 519 17454
imp 17455 89
all 17456
imp 17457 89
imp 17458 89
imp 17453 17459
imp 17460 89
imp 17461 17101
imp 17462 89
= 10334 3562
imp 17464 89
all 17465
imp 17466 89
+ 3567 2072
= 112 17468
imp 17469 89
all 17470
imp 17471 89
imp 17472 89
imp 17467 17473
imp 17474 89
imp 17475 3609
imp 17476 89
imp 17477 89
imp 3560 17478
imp 17479 89
imp 17480 89
all 17481
imp 17482 89
imp 17483 89
all 17484
imp 17485 89
imp 17486 89
all 17487
imp 17488 89
imp 17463 17489
imp 17052 17490
imp 7480 17491
all 17492
spec 16134 519 17328
spec 17493 5 17494
spec 17449 364 17495
mp 7335 17496 4386
mp 226 17497 17347
mp 16626 17498 4386
intro 17499
mp 16626 4386 4386
intro 17501
intro 17502
mp 16628 4386 17503
intro 17504
dne 17505
mp 16626 17500 17506
intro 17507
mp 16628 4386 17361
intro 17509
dne 17510
mp 423 17508 17511
intro 17512
mp 16629 17513 4386
mp 17391 4386 17514
intro 17515
gen 17516
mp 16631 4386 17517
intro 17518
dne 17519
mp 16543 17374 17520
intro 17521
mp 16546 16944 17522
intro 17523
intro 17524
mp 16632 4386 4386
intro 17526
intro 17527
mp 16634 4386 17528
intro 17529
dne 17530
mp 16632 17525 17531
intro 17532
mp 16597 4386 4386
intro 17534
intro 17535
mp 16634 4386 17536
intro 17537
dne 17538
mp 16597 17533 17539
intro 17540
mp 16635 17541 4386
mp 16943 4386 17542
intro 17543
gen 17544
mp 16637 16891 17545
intro 17546
dne 17547
intro 17548
mp 3779 4386 4386
intro 17550
intro 17551
mp 3781 4386 17552
intro 17553
dne 17554
mp 3779 17549 17555
intro 17556
mp 3781 4386 9318
intro 17558
dne 17559
mp 3560 17557 17560
intro 17561
mp 3782 17562 4386
mp 16549 4386 17563
intro 17564
gen 17565
mp 3784 4386 17566
intro 17567
dne 17568
mp 16497 4386 17569
intro 17570
gen 17571
mp 3787 4386 17572
intro 17573
dne 17574
mp 16460 4386 17575
intro 17576
gen 17577
mp 3790 4386 17578
intro 17579
dne 17580
intro 17581
gen 17582
gen 17583
gen 17584
mp 3898 4386 17585
imp 3762 3609
imp 17587 89
imp 17588 89
imp 3560 17589
imp 17590 89
imp 17591 89
all 17592
imp 17593 89
imp 17594 89
all 17595
imp 17596 89
imp 17597 89
all 17598
imp 17599 89
imp 17600 89
all 17601
imp 17602 89
all 17603
imp 4015 17604
all 17605
imp 3659 89
all 17607
imp 17608 89
all 17609
ind 4015
spec 17607 193 4386
spec 3941 1 4386
mp 3941 17612 17613
intro 17614
gen 17615
mp 17610 17611 17616
imp 3791 89
all 17618
imp 17619 89
imp 17603 17620
all 17621
imp 3704 89
all 17623
imp 17624 89
ind 17603
imp 3745 89
all 17627
spec 4014 51 4386
imp 3762 3690
imp 17630 89
imp 17631 89
imp 3560 17632
imp 17633 89
imp 17634 89
all 17635
imp 17636 89
imp 17637 89
all 17638
imp 17639 89
imp 17640 89
all 17641
imp 17642 89
imp 17643 89
all 17644
imp 17645 89
spec 17644 1 4386
imp 3575 3731
imp 17648 89
imp 17649 89
imp 3560 17650
imp 17651 89
imp 17652 89
all 17653
imp 17654 89
imp 17655 89
all 17656
imp 17657 89
imp 17658 89
all 17659
imp 17660 89
imp 17661 17643
spec 3944 5 4386
spec 17662 1 17663
mp 3745 17664 4386
mp 3704 17647 17665
intro 17666
mp 17646 4386 17667
intro 17668
gen 17669
mp 17628 17629 17670
intro 17671
dne 17672
mp 17625 17626 17673
imp 4005 89
all 17675
imp 17676 89
imp 3976 89
all 17678
imp 4098 3609
imp 17680 89
imp 17681 89
imp 3560 17682
imp 17683 89
imp 17684 89
all 17685
imp 17686 89
imp 17687 89
all 17688
imp 17689 89
imp 17690 89
all 17691
imp 17692 89
imp 17693 89
all 17694
imp 17695 89
spec 17696 1 4386
imp 9358 3606
imp 17698 89
imp 17699 89
imp 6694 17700
imp 17701 89
imp 17702 89
imp 3560 17703
imp 17704 89
imp 17705 89
all 17706
imp 17707 89
imp 17708 89
all 17709
imp 17710 89
imp 17711 89
all 17712
imp 17713 89
imp 17714 89
all 17715
imp 17716 89
spec 17715 1 4386
imp 4124 6663
imp 17719 89
imp 17720 89
imp 6694 17721
imp 17722 89
imp 17723 89
imp 3560 17724
imp 17725 89
imp 17726 89
all 17727
imp 17728 89
imp 17729 89
all 17730
imp 17731 89
imp 17732 89
all 17733
imp 17734 89
imp 4098 3820
imp 17736 89
imp 17737 89
imp 3560 17738
imp 17739 89
imp 17740 89
all 17741
imp 17742 89
imp 17743 89
all 17744
imp 17745 89
imp 17746 89
all 17747
imp 17748 89
imp 17749 17714
imp 17735 17750
imp 7081 4170
imp 17752 89
imp 17753 89
imp 3560 17754
imp 17755 89
imp 17756 89
all 17757
imp 17758 89
imp 17759 89
all 17760
imp 17761 89
imp 17762 89
all 17763
imp 17764 89
imp 15942 3609
imp 17766 89
imp 17767 89
imp 3560 17768
imp 17769 89
imp 17770 89
all 17771
imp 17772 89
imp 17773 89
all 17774
imp 17775 89
imp 17776 89
all 17777
imp 17778 89
imp 9387 3606
imp 17780 89
imp 17781 89
imp 7081 17782
imp 17783 89
imp 17784 89
imp 3560 17785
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
imp 17779 17796
imp 17765 17797
all 17798
imp 7126 3948
imp 17800 89
imp 17801 89
imp 3560 17802
imp 17803 89
imp 17804 89
all 17805
imp 17806 89
imp 17807 89
all 17808
imp 17809 89
imp 17810 89
all 17811
imp 17812 89
imp 9445 3609
imp 17814 89
imp 17815 89
imp 3560 17816
imp 17817 89
imp 17818 89
all 17819
imp 17820 89
imp 17821 89
all 17822
imp 17823 89
imp 17824 89
all 17825
imp 17826 89
imp 7126 3991
imp 17828 89
imp 17829 89
imp 3560 17830
imp 17831 89
imp 17832 89
all 17833
imp 17834 89
imp 17835 89
all 17836
imp 17837 89
imp 17838 89
all 17839
imp 17840 89
imp 17827 17841
imp 17813 17842
all 17843
all 17844
spec 4010 112 4386
spec 17845 17 17846
spec 17799 5 17847
spec 17751 1 17848
mp 3962 17849 4386
mp 3976 17850 4386
mp 4005 17718 17851
intro 17852
mp 17717 4386 17853
intro 17854
gen 17855
mp 17679 17697 17856
intro 17857
dne 17858
mp 17677 4386 17859
intro 17860
gen 17861
mp 17602 4386 17862
intro 17863
dne 17864
intro 17865
gen 17866
mp 17622 17674 17867
intro 17868
gen 17869
mp 17606 17617 17870
mp 4016 4386 17871
imp 3834 104
imp 3962 17873
all 17874
all 17875
all 17876
imp 4049 17877
all 17878
imp 3645 3948
imp 17880 89
imp 17881 89
imp 3560 17882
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
imp 3645 3820
imp 17894 89
imp 17895 89
imp 3560 17896
imp 17897 89
imp 17898 89
all 17899
imp 17900 89
imp 17901 89
all 17902
imp 17903 89
imp 17904 89
all 17905
imp 17906 89
imp 17907 104
imp 17893 17908
all 17909
all 17910
all 17911
ind 4049
= 17 1
= 1 5
imp 3645 4127
imp 17916 89
imp 17917 89
imp 3560 17918
imp 17919 89
imp 17920 89
all 17921
imp 17922 89
imp 17923 89
all 17924
imp 17925 89
imp 17926 89
all 17927
imp 17928 89
imp 17929 5322
spec 3661 17 4386
spec 17930 1 17931
mp 17907 17932 4386
refl 1
law 17934
subst 17915 1 168 17933 17935
spec 17930 5 17931
mp 17893 17937 4386
subst 17914 168 1 17936 17938
intro 17939
intro 17940
gen 17941
gen 17942
gen 17943
mp 17912 17913 17944
imp 3988 3871
imp 17946 89
imp 17947 89
imp 3805 17948
imp 17949 89
imp 17950 89
imp 3560 17951
imp 17952 89
imp 17953 89
all 17954
imp 17955 89
imp 17956 89
all 17957
imp 17958 89
imp 17959 89
all 17960
imp 17961 89
imp 4005 104
imp 17962 17963
all 17964
all 17965
imp 17876 17966
all 17967
imp 17643 104
imp 6650 17969
all 17970
all 17971
ind 17876
imp 3846 3731
imp 17974 89
imp 17975 89
imp 3560 17976
imp 17977 89
imp 17978 89
all 17979
imp 17980 89
imp 17981 89
all 17982
imp 17983 89
imp 17984 89
all 17985
imp 17986 89
imp 17987 17914
imp 15691 17988
imp 4098 15660
imp 17990 89
imp 17991 89
imp 3560 17992
imp 17993 89
imp 17994 89
all 17995
imp 17996 89
imp 17997 89
all 17998
imp 17999 89
imp 18000 89
all 18001
imp 18002 89
imp 4098 3731
imp 18004 89
imp 18005 89
imp 3560 18006
imp 18007 89
imp 18008 89
all 18009
imp 18010 89
imp 18011 89
all 18012
imp 18013 89
imp 18014 89
all 18015
imp 18016 89
imp 18017 104
imp 18003 18018
all 18019
imp 15942 3948
imp 18021 89
imp 18022 89
imp 3560 18023
imp 18024 89
imp 18025 89
all 18026
imp 18027 89
imp 18028 89
all 18029
imp 18030 89
imp 18031 89
all 18032
imp 18033 89
imp 15942 3820
imp 18035 89
imp 18036 89
imp 3560 18037
imp 18038 89
imp 18039 89
all 18040
imp 18041 89
imp 18042 89
all 18043
imp 18044 89
imp 18045 89
all 18046
imp 18047 89
imp 18048 104
imp 18034 18049
all 18050
all 18051
spec 18052 51 4386
spec 18020 5 18053
spec 17989 1 18054
imp 3805 3690
imp 18056 89
imp 18057 89
imp 3560 18058
imp 18059 89
imp 18060 89
all 18061
imp 18062 89
imp 18063 89
all 18064
imp 18065 89
imp 18066 89
all 18067
imp 18068 89
imp 18069 17987
spec 3747 17 4386
spec 18070 5 18071
mp 6650 18072 4386
mp 15674 18055 18073
spec 18070 1 18071
mp 17643 18075 4386
mp 17661 18074 18076
intro 18077
intro 18078
gen 18079
gen 18080
mp 17972 17973 18081
imp 15942 3874
imp 18083 89
imp 18084 89
imp 3560 18085
imp 18086 89
imp 18087 89
all 18088
imp 18089 89
imp 18090 89
all 18091
imp 18092 89
imp 18093 89
all 18094
imp 18095 89
imp 18096 89
imp 16474 18097
imp 18098 89
imp 18099 89
all 18100
imp 18101 89
imp 17714 18102
imp 7081 3777
imp 18104 89
imp 18105 89
imp 3560 18106
imp 18107 89
imp 18108 89
all 18109
imp 18110 89
imp 18111 89
all 18112
imp 18113 89
imp 18114 89
all 18115
imp 18116 89
imp 7126 3820
imp 18118 89
imp 18119 89
imp 3560 18120
imp 18121 89
imp 18122 89
all 18123
imp 18124 89
imp 18125 89
all 18126
imp 18127 89
imp 18128 89
all 18129
imp 18130 89
imp 9445 3874
imp 18132 89
imp 18133 89
imp 3560 18134
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
imp 18139 89
all 18140
imp 18141 89
imp 18142 89
all 18143
imp 18144 89
imp 18145 89
imp 18131 18146
imp 18147 89
imp 18148 89
all 18149
imp 18150 89
imp 18117 18151
all 18152
spec 3897 112 4386
spec 18153 17 18154
spec 18103 5 18155
mp 17962 18156 4386
imp 15942 16440
imp 18158 89
imp 18159 89
imp 3560 18160
imp 18161 89
imp 18162 89
all 18163
imp 18164 89
imp 18165 89
all 18166
imp 18167 89
imp 18168 89
all 18169
imp 18170 89
imp 18171 89
imp 16474 18172
imp 18173 89
imp 18174 89
all 18175
imp 16526 18146
imp 18177 89
imp 18178 89
all 18179
imp 18180 89
imp 17796 18181
imp 7126 3777
imp 18183 89
imp 18184 89
imp 3560 18185
imp 18186 89
imp 18187 89
all 18188
imp 18189 89
imp 18190 89
all 18191
imp 18192 89
imp 18193 89
all 18194
imp 18195 89
imp 9473 3820
imp 18197 89
imp 18198 89
imp 3560 18199
imp 18200 89
imp 18201 89
all 18202
imp 18203 89
imp 18204 89
all 18205
imp 18206 89
imp 18207 89
all 18208
imp 18209 89
imp 16107 3874
imp 18211 89
imp 18212 89
imp 3560 18213
imp 18214 89
imp 18215 89
all 18216
imp 18217 89
imp 18218 89
all 18219
imp 18220 89
imp 18221 89
all 18222
imp 18223 89
imp 18224 89
imp 18210 18225
imp 18226 89
imp 18227 89
all 18228
imp 18229 89
imp 18196 18230
all 18231
spec 3897 127 4386
spec 18232 112 18233
spec 18182 5 18234
mp 9375 18235 4386
= 112 17
imp 3590 6663
imp 18238 89
imp 18239 89
imp 15942 18240
imp 18241 89
imp 18242 89
imp 3560 18243
imp 18244 89
imp 18245 89
all 18246
imp 18247 89
imp 18248 89
all 18249
imp 18250 89
imp 18251 89
all 18252
imp 18253 89
imp 3590 6707
imp 18255 89
imp 18256 89
imp 15942 18257
imp 18258 89
imp 18259 89
imp 3560 18260
imp 18261 89
imp 18262 89
all 18263
imp 18264 89
imp 18265 89
all 18266
imp 18267 89
imp 18268 89
all 18269
imp 18270 89
imp 3817 7094
imp 18272 89
imp 18273 89
imp 9445 18274
imp 18275 89
imp 18276 89
imp 3560 18277
imp 18278 89
imp 18279 89
all 18280
imp 18281 89
imp 18282 89
all 18283
imp 18284 89
imp 18285 89
all 18286
imp 18287 89
imp 9445 3820
imp 18289 89
imp 18290 89
imp 3560 18291
imp 18292 89
imp 18293 89
all 18294
imp 18295 89
imp 18296 89
all 18297
imp 18298 89
imp 18299 89
all 18300
imp 18301 89
= 127 1
imp 18302 18303
imp 18288 18304
imp 4124 3871
imp 18306 89
imp 18307 89
imp 16107 18308
imp 18309 89
imp 18310 89
imp 3560 18311
imp 18312 89
imp 18313 89
all 18314
imp 18315 89
imp 18316 89
all 18317
imp 18318 89
imp 18319 89
all 18320
imp 18321 89
imp 16107 4127
imp 18323 89
imp 18324 89
imp 3560 18325
imp 18326 89
imp 18327 89
all 18328
imp 18329 89
imp 18330 89
all 18331
imp 18332 89
imp 18333 89
all 18334
imp 18335 89
imp 18336 104
imp 18322 18337
all 18338
imp 17432 3948
imp 18340 89
imp 18341 89
imp 3560 18342
imp 18343 89
imp 18344 89
all 18345
imp 18346 89
imp 18347 89
all 18348
imp 18349 89
imp 18350 89
all 18351
imp 18352 89
imp 17446 104
imp 18353 18354
all 18355
all 18356
spec 18357 5 4386
spec 18339 112 18358
spec 18305 17 18359
mp 18271 18360 4386
imp 9445 16477
imp 18362 89
imp 18363 89
imp 3560 18364
imp 18365 89
imp 18366 89
all 18367
imp 18368 89
imp 18369 89
all 18370
imp 18371 89
imp 18372 89
all 18373
imp 18374 89
= 1 17
refl 5
law 18377
subst 18376 5 1 4386 18378
subst 18375 1 5 18379 4386
mp 18254 18361 18380
intro 18381
imp 16509 6663
imp 18383 89
imp 18384 89
imp 7126 18385
imp 18386 89
imp 18387 89
imp 3560 18388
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
imp 16526 17914
imp 18399 18400
imp 16920 104
imp 16961 18402
all 18403
spec 18404 5 4386
spec 18401 1 18405
mp 17765 18406 4386
mp 16474 18407 4386
mp 104 18382 18408
intro 18409
mp 18171 4386 4386
intro 18411
intro 18412
mp 18173 4386 18413
intro 18414
dne 18415
mp 18171 18410 18416
intro 18417
mp 16474 4386 4386
intro 18419
intro 18420
mp 18173 4386 18421
intro 18422
dne 18423
mp 16474 18418 18424
intro 18425
mp 18174 18426 4386
mp 18237 4386 18427
intro 18428
gen 18429
mp 18176 18236 18430
intro 18431
dne 18432
intro 18433
mp 16454 4386 4386
intro 18435
intro 18436
mp 16456 4386 18437
intro 18438
dne 18439
mp 16454 18434 18440
intro 18441
mp 16437 4386 4386
intro 18443
intro 18444
mp 16456 4386 18445
intro 18446
dne 18447
mp 16437 18442 18448
intro 18449
mp 16457 18450 4386
mp 37 4386 18451
intro 18452
gen 18453
mp 16459 18157 18454
intro 18455
dne 18456
intro 18457
intro 18458
gen 18459
gen 18460
intro 18461
gen 18462
mp 17968 18082 18463
intro 18464
gen 18465
mp 17879 17945 18466
mp 4050 17872 18467
intro 18468
mp 4367 17586 18469
intro 18470
mp 4370 16423 18471
intro 18472
mp 4373 15657 18473
intro 18474
mp 4376 15317 18475
intro 18476
mp 4379 9346 18477
intro 18478
mp 4382 6633 18479
intro 18480
mp 4385 4386 18481
imp 915 89
all 18483
imp 18484 89
imp 1088 18485
all 18486
imp 859 89
all 18488
imp 18489 89
ind 1088
spec 18488 51 4386
spec 1084 1 4386
mp 1084 18492 18493
intro 18494
mp 18490 18491 18495
imp 1126 89
all 18497
imp 18498 89
* 1 17
spec 18497 18500 4386
* 112 512
s 18502
+ 18503 1
= 18504 1101
imp 18505 89
all 18506
imp 18507 89
+ 1106 18502
= 17 18509
imp 18510 89
all 18511
imp 18512 89
imp 18513 89
imp 18508 18514
imp 18515 89
imp 18516 89
imp 1098 18517
imp 18518 89
imp 18519 89
imp 808 18520
imp 18521 89
imp 18522 89
all 18523
imp 18524 89
imp 18525 89
all 18526
imp 18527 89
imp 965 18528
* 5 739
s 18530
+ 18531 1
= 18532 818
imp 18533 89
all 18534
imp 18535 89
+ 823 18530
= 127 18537
imp 18538 89
all 18539
imp 18540 89
imp 18541 89
imp 18536 18542
imp 18543 89
imp 264 18544
imp 683 18545
all 18546
all 18547
imp 18548 1011
imp 18549 89
imp 18550 89
imp 808 18551
imp 18552 89
imp 18553 89
all 18554
imp 18555 89
imp 18556 89
all 18557
imp 18558 89
imp 868 18545
all 18560
all 18561
* 112 519
s 18563
+ 18564 1
= 18565 890
imp 18566 89
all 18567
imp 18568 89
+ 895 18563
= 17 18570
imp 18571 89
all 18572
imp 18573 89
imp 18574 89
imp 18569 18575
imp 18576 89
imp 18577 89
imp 18562 18578
imp 18579 89
imp 18580 89
imp 808 18581
imp 18582 89
imp 18583 89
all 18584
imp 18585 89
imp 18586 89
all 18587
imp 18588 89
imp 18559 18589
all 18590
spec 1052 17 4386
spec 18591 5 18592
spec 18529 1 18593
mp 1022 18594 4386
mp 1049 18501 18595
intro 18596
mp 18499 4386 18597
intro 18598
gen 18599
mp 1087 4386 18600
intro 18601
dne 18602
intro 18603
gen 18604
mp 18487 18496 18605
gen 18606
mp 1090 4386 18607
imp 4287 17948
imp 18609 89
imp 18610 89
imp 3560 18611
imp 18612 89
imp 18613 89
all 18614
imp 18615 89
imp 18616 89
all 18617
imp 18618 89
imp 18619 89
all 18620
imp 18621 89
+ 1091 1191
= 169 18623
imp 18624 89
all 18625
imp 18626 89
imp 18627 4322
all 18628
all 18629
+ 563 1191
s 18631
* 18632 5
s 18633
= 665 18634
imp 18635 89
all 18636
imp 18637 89
* 1 18634
+ 18639 112
= 17 18640
imp 18641 89
all 18642
imp 18643 89
imp 18644 89
imp 18638 18645
imp 18646 89
imp 18647 89
imp 18630 18648
imp 18649 89
imp 18650 89
imp 808 18651
imp 18652 89
imp 18653 89
all 18654
imp 18655 89
imp 18656 89
all 18657
imp 18658 89
imp 18659 4356
imp 18622 18660
all 18661
all 18662
imp 4360 18663
all 18664
imp 4287 6636
imp 18666 89
imp 18667 89
imp 3560 18668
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
+ 0 1191
= 169 18680
imp 18681 89
all 18682
imp 18683 89
imp 18684 4322
all 18685
all 18686
s 18680
* 18688 5
s 18689
= 665 18690
imp 18691 89
all 18692
imp 18693 89
* 1 18690
+ 18695 112
= 17 18696
imp 18697 89
all 18698
imp 18699 89
imp 18700 89
imp 18694 18701
imp 18702 89
imp 18703 89
imp 18687 18704
imp 18705 89
imp 18706 89
imp 808 18707
imp 18708 89
imp 18709 89
all 18710
imp 18711 89
imp 18712 89
all 18713
imp 18714 89
imp 18715 4356
imp 18679 18716
all 18717
all 18718
ind 4360
+ 17 1191
= 18721 1
* 792 51
+ 18723 1191
+ 18724 1191
= 18725 1
s 4274
s 18727
s 18728
s 18729
= 169 1191
imp 18731 89
all 18732
imp 18733 89
imp 18734 4322
all 18735
all 18736
s 18730
+ 18738 1
* 4274 5
s 18740
= 18739 18741
imp 18742 89
all 18743
imp 18744 89
* 1 18741
+ 18746 18730
= 17 18747
imp 18748 89
all 18749
imp 18750 89
imp 18751 89
imp 18745 18752
imp 18753 89
imp 18754 89
imp 18737 18755
imp 18756 89
imp 18757 89
imp 808 18758
imp 18759 89
imp 18760 89
all 18761
imp 18762 89
imp 18763 89
all 18764
imp 18765 89
= 665 18741
imp 18767 89
all 18768
imp 18769 89
+ 18746 112
= 17 18771
imp 18772 89
all 18773
imp 18774 89
imp 18775 89
imp 18770 18776
imp 18777 89
imp 18778 89
imp 18737 18779
imp 18780 89
imp 18781 89
imp 808 18782
imp 18783 89
imp 18784 89
all 18785
imp 18786 89
imp 18787 89
all 18788
imp 18789 89
= 562 18741
imp 18791 89
all 18792
imp 18793 89
+ 18746 127
= 17 18795
imp 18796 89
all 18797
imp 18798 89
imp 18799 89
imp 18794 18800
imp 18801 89
imp 18802 89
imp 18737 18803
imp 18804 89
imp 18805 89
imp 808 18806
imp 18807 89
imp 18808 89
all 18809
imp 18810 89
imp 18811 89
all 18812
imp 18813 89
imp 18790 104
imp 18814 18815
all 18816
imp 919 4322
all 18818
all 18819
imp 18820 990
imp 18821 89
imp 18822 89
imp 808 18823
imp 18824 89
imp 18825 89
all 18826
imp 18827 89
imp 18828 89
all 18829
imp 18830 89
imp 18820 954
imp 18832 89
imp 18833 89
imp 808 18834
imp 18835 89
imp 18836 89
all 18837
imp 18838 89
imp 18839 89
all 18840
imp 18841 89
imp 18842 104
imp 18831 18843
all 18844
all 18845
spec 1006 792 4386
spec 18846 1191 18847
spec 18817 1 18848
spec 18816 18730 18849
imp 511 4322
all 18851
all 18852
* 222 5
s 18854
= 562 18855
imp 18856 89
all 18857
imp 18858 89
* 1 18855
+ 18860 127
= 17 18861
imp 18862 89
all 18863
imp 18864 89
imp 18865 89
imp 18859 18866
imp 18867 89
imp 18868 89
imp 18853 18869
imp 18870 89
imp 18871 89
imp 808 18872
imp 18873 89
imp 18874 89
all 18875
imp 18876 89
imp 18877 89
all 18878
imp 18879 89
= 18680 1
+ 51 51
+ 51 18882
= 1 1191
= 1191 1
+ 18882 51
+ 18882 1
+ 51 216
= 18887 18888
spec 12231 51 12232
spec 18889 51 18890
s 18882
= 1 18886
= 18886 1
+ 18882 0
s 18895
= 18896 193
add0 18882
law 18898
refl 18896
law 18900
subst 18897 18895 18882 18899 18901
addS 18882 0
law 18903
subst 18894 18896 18892 18902 18904
refl 18886
law 18906
subst 18893 18886 18892 18905 18907
= 1191 193
= 1 18882
= 18882 1
+ 51 0
s 18912
= 18913 193
add0 51
law 18915
refl 18913
law 18917
subst 18914 18912 51 18916 18918
addS 51 0
law 18920
subst 18911 18913 792 18919 18921
refl 18882
law 18923
subst 18910 18882 792 18922 18924
refl 1191
law 18926
subst 18909 792 18882 18925 18927
subst 18885 18892 18886 18908 18928
subst 18885 18886 18883 18891 18929
subst 18884 1191 18883 18930 18927
+ 0 18883
spec 3 18883 4386
= 18680 2
refl 18680
law 18935
subst 18934 1191 18883 18930 18936
subst 18881 18932 18883 18933 18937
subst 18881 18883 1191 18931 18938
subst 18880 18680 1191 18939 4386
mp 18790 18850 18940
* 4274 792
= 18942 1
+ 51 18883
+ 51 18944
+ 51 18945
+ 51 18946
+ 51 18947
= 1 18730
= 18730 1
+ 18947 51
= 18951 1
+ 18946 51
+ 51 18953
= 18954 216
= 18953 1
+ 18945 51
+ 51 18957
= 18958 216
= 18957 1
+ 18944 51
+ 51 18961
= 18962 216
= 18961 1
+ 18883 51
+ 51 18965
= 18966 216
= 18965 1
+ 51 18886
= 18969 216
refl 18969
law 18971
subst 18970 18886 18883 18891 18972
+ 18883 1
+ 51 18887
= 18974 18975
spec 12231 18882 12232
spec 18976 51 18977
subst 18968 18969 18944 18973 18978
refl 18966
law 18980
subst 18967 18965 18944 18979 18981
+ 18944 1
+ 51 18974
= 18983 18984
spec 12231 18883 12232
spec 18985 51 18986
subst 18964 18966 18945 18982 18987
refl 18962
law 18989
subst 18963 18961 18945 18988 18990
+ 18945 1
+ 51 18983
= 18992 18993
spec 12231 18944 12232
spec 18994 51 18995
subst 18960 18962 18946 18991 18996
refl 18958
law 18998
subst 18959 18957 18946 18997 18999
+ 18946 1
+ 51 18992
= 19001 19002
spec 12231 18945 12232
spec 19003 51 19004
subst 18956 18958 18947 19000 19005
refl 18954
law 19007
subst 18955 18953 18947 19006 19008
+ 18947 1
+ 51 19001
= 19010 19011
spec 12231 18946 12232
spec 19012 51 19013
subst 18952 18954 18948 19009 19014
s 18947
= 1 18951
+ 18947 0
s 19018
= 19019 193
add0 18947
law 19021
refl 19019
law 19023
subst 19020 19018 18947 19022 19024
addS 18947 0
law 19026
subst 18952 19019 19016 19025 19027
refl 18951
law 19029
subst 19017 18951 19016 19028 19030
= 18730 193
= 18729 1
s 18946
= 1 18953
+ 18946 0
s 19036
= 19037 193
add0 18946
law 19039
refl 19037
law 19041
subst 19038 19036 18946 19040 19042
addS 18946 0
law 19044
subst 18956 19037 19034 19043 19045
refl 18953
law 19047
subst 19035 18953 19034 19046 19048
= 18729 193
= 18728 1
s 18945
= 1 18957
+ 18945 0
s 19054
= 19055 193
add0 18945
law 19057
refl 19055
law 19059
subst 19056 19054 18945 19058 19060
addS 18945 0
law 19062
subst 18960 19055 19052 19061 19063
refl 18957
law 19065
subst 19053 18957 19052 19064 19066
= 18728 193
= 18727 1
s 18944
= 1 18961
+ 18944 0
s 19072
= 19073 193
add0 18944
law 19075
refl 19073
law 19077
subst 19074 19072 18944 19076 19078
addS 18944 0
law 19080
subst 18964 19073 19070 19079 19081
refl 18961
law 19083
subst 19071 18961 19070 19082 19084
= 18727 193
= 4274 1
s 18883
= 1 18965
+ 18883 0
s 19090
= 19091 193
add0 18883
law 19093
refl 19091
law 19095
subst 19092 19090 18883 19094 19096
addS 18883 0
law 19098
subst 18968 19091 19088 19097 19099
refl 18965
law 19101
subst 19089 18965 19088 19100 19102
= 4274 193
refl 4274
law 19105
subst 19104 1191 18883 18930 19106
subst 19087 19088 18965 19103 19107
subst 19087 18965 18944 18979 19108
refl 18727
law 19110
subst 19086 4274 18944 19109 19111
subst 19069 19070 18961 19085 19112
subst 19069 18961 18945 18988 19113
refl 18728
law 19115
subst 19068 18727 18945 19114 19116
subst 19051 19052 18957 19067 19117
subst 19051 18957 18946 18997 19118
refl 18729
law 19120
subst 19050 18728 18946 19119 19121
subst 19033 19034 18953 19049 19122
subst 19033 18953 18947 19006 19123
refl 18730
law 19125
subst 19032 18729 18947 19124 19126
subst 18950 19016 18951 19031 19127
subst 18950 18951 18948 19015 19128
subst 18949 18730 18948 19129 19126
* 18944 18882
= 19131 1
+ 18882 18946
spec 18889 18946 18890
* 51 18882
* 18883 18882
+ 19135 19136
= 19137 1
+ 18882 19136
= 19139 18887
= 19136 1
+ 18882 18944
spec 18889 18944 18890
* 18882 18882
+ 19135 19144
= 19145 1
+ 18882 19144
= 19147 18887
= 19144 1
+ 18882 18882
spec 18889 18882 18890
+ 19135 19135
= 19152 1
+ 18882 19135
= 19154 18887
= 19135 1
* 51 51
+ 19157 19157
= 19158 1
+ 51 19157
= 19160 216
spec 56 51 4386
refl 19160
law 19163
subst 19161 19157 51 19162 19164
+ 1 19157
= 19158 19166
refl 19158
law 19168
subst 19167 19157 51 19162 19169
subst 19159 19160 18882 19165 19170
* 51 216
+ 19157 55
= 19172 19173
* 51 8
+ 794 55
= 19175 19176
all 19177
spec 74 51 4386
spec 19178 51 19179
spec 19174 51 19180
subst 19156 19158 18882 19171 19181
refl 19154
law 19183
subst 19155 19135 18882 19182 19184
+ 1 19135
= 19152 19186
refl 19152
law 19188
subst 19187 19135 18882 19182 19189
subst 19153 19154 19150 19185 19190
* 18882 1
+ 55 55
= 19192 19193
* 12227 1
+ 55 59
= 19195 19196
all 19197
spec 80 51 4386
spec 19198 51 19199
spec 19194 18882 19200
subst 19149 19152 19150 19191 19201
subst 19149 19150 18944 19151 19202
refl 19147
law 19204
subst 19148 19144 18944 19203 19205
+ 1 19144
= 19145 19207
refl 19145
law 19209
subst 19208 19135 18882 19182 19210
subst 19146 19147 19142 19206 19211
* 18883 1
+ 55 19192
= 19213 19214
spec 19198 18882 19199
spec 19215 18882 19216
subst 19141 19145 19142 19212 19217
subst 19141 19142 18946 19143 19218
refl 19139
law 19220
subst 19140 19136 18946 19219 19221
+ 1 19136
= 19137 19223
refl 19137
law 19225
subst 19224 19135 18882 19182 19226
subst 19138 19139 19133 19222 19227
* 18944 1
+ 55 19213
= 19229 19230
spec 19198 18883 19199
spec 19231 18882 19232
subst 19132 19137 19133 19228 19233
subst 19132 19133 18948 19134 19234
* 18944 792
= 19236 19229
refl 19236
law 19238
subst 19237 792 18882 18925 19239
* 1 792
= 18942 19241
refl 18942
law 19243
subst 19242 4274 18944 19109 19244
subst 18943 19236 19131 19240 19245
subst 18943 19131 18948 19235 19246
subst 18943 18948 18730 19130 19247
= 169 792
imp 19249 89
all 19250
imp 19251 89
imp 19252 4322
all 19253
all 19254
+ 18727 1
= 19256 1738
imp 19257 89
all 19258
imp 19259 89
* 1 1738
+ 19261 4274
= 17 19262
imp 19263 89
all 19264
imp 19265 89
imp 19266 89
imp 19260 19267
imp 19268 89
imp 19269 89
imp 19255 19270
imp 19271 89
imp 19272 89
imp 808 19273
imp 19274 89
imp 19275 89
all 19276
imp 19277 89
imp 19278 89
all 19279
imp 19280 89
= 665 1738
imp 19282 89
all 19283
imp 19284 89
+ 19261 112
= 17 19286
imp 19287 89
all 19288
imp 19289 89
imp 19290 89
imp 19285 19291
imp 19292 89
imp 19293 89
imp 19255 19294
imp 19295 89
imp 19296 89
imp 808 19297
imp 19298 89
imp 19299 89
all 19300
imp 19301 89
imp 19302 89
all 19303
imp 19304 89
* 112 792
s 19306
+ 19307 1
= 19308 18741
imp 19309 89
all 19310
imp 19311 89
+ 18746 19306
= 17 19313
imp 19314 89
all 19315
imp 19316 89
imp 19317 89
imp 19312 19318
imp 19319 89
imp 19320 89
imp 18737 19321
imp 19322 89
imp 19323 89
imp 808 19324
imp 19325 89
imp 19326 89
all 19327
imp 19328 89
imp 19329 89
all 19330
imp 19331 89
imp 19305 19332
imp 683 4322
all 19334
all 19335
imp 19336 1011
imp 19337 89
imp 19338 89
imp 808 19339
imp 19340 89
imp 19341 89
all 19342
imp 19343 89
imp 19344 89
all 19345
imp 19346 89
imp 868 4322
all 19348
all 19349
= 19308 890
imp 19351 89
all 19352
imp 19353 89
+ 895 19306
= 17 19355
imp 19356 89
all 19357
imp 19358 89
imp 19359 89
imp 19354 19360
imp 19361 89
imp 19362 89
imp 19350 19363
imp 19364 89
imp 19365 89
imp 808 19366
imp 19367 89
imp 19368 89
all 19369
imp 19370 89
imp 19371 89
all 19372
imp 19373 89
imp 19347 19374
all 19375
spec 1052 792 4386
spec 19376 792 19377
spec 19333 4274 19378
* 792 792
= 19380 1
= 1 4274
subst 19382 4274 18944 19109 19106
* 18882 792
= 19384 19192
refl 19384
law 19386
subst 19385 792 18882 18925 19387
= 19380 19241
refl 19380
law 19390
subst 19389 792 18882 18925 19391
subst 19381 19384 19144 19388 19392
subst 19381 19144 18944 19203 19393
subst 19381 18944 4274 19383 19394
= 169 51
imp 19396 89
all 19397
imp 19398 89
imp 19399 4322
all 19400
all 19401
s 4268
= 4241 19403
imp 19404 89
all 19405
imp 19406 89
* 1 19403
+ 19408 792
= 17 19409
imp 19410 89
all 19411
imp 19412 89
imp 19413 89
imp 19407 19414
imp 19415 89
imp 19416 89
imp 19402 19417
imp 19418 89
imp 19419 89
imp 808 19420
imp 19421 89
imp 19422 89
all 19423
imp 19424 89
imp 19425 89
all 19426
imp 19427 89
= 665 19403
imp 19429 89
all 19430
imp 19431 89
+ 19408 112
= 17 19433
imp 19434 89
all 19435
imp 19436 89
imp 19437 89
imp 19432 19438
imp 19439 89
imp 19440 89
imp 19402 19441
imp 19442 89
imp 19443 89
imp 808 19444
imp 19445 89
imp 19446 89
all 19447
imp 19448 89
imp 19449 89
all 19450
imp 19451 89
= 19308 1738
imp 19453 89
all 19454
imp 19455 89
+ 19261 19306
= 17 19457
imp 19458 89
all 19459
imp 19460 89
imp 19461 89
imp 19456 19462
imp 19463 89
imp 19464 89
imp 19255 19465
imp 19466 89
imp 19467 89
imp 808 19468
imp 19469 89
imp 19470 89
all 19471
imp 19472 89
imp 19473 89
all 19474
imp 19475 89
imp 19452 19476
spec 19376 51 19377
spec 19477 792 19478
* 51 792
= 19480 1
= 1 792
refl 792
law 19483
subst 19482 792 18882 18925 19484
= 19480 55
refl 19480
law 19487
subst 19486 792 18882 18925 19488
subst 19481 19135 18882 19182 19489
subst 19481 18882 792 19485 19490
imp 812 4322
all 19492
all 19493
imp 19494 1073
imp 19495 89
imp 19496 89
imp 808 19497
imp 19498 89
imp 19499 89
all 19500
imp 19501 89
imp 19502 89
all 19503
imp 19504 89
imp 19494 848
imp 19506 89
imp 19507 89
imp 808 19508
imp 19509 89
imp 19510 89
all 19511
imp 19512 89
imp 19513 89
all 19514
imp 19515 89
= 19308 19403
imp 19517 89
all 19518
imp 19519 89
+ 19408 19306
= 17 19521
imp 19522 89
all 19523
imp 19524 89
imp 19525 89
imp 19520 19526
imp 19527 89
imp 19528 89
imp 19402 19529
imp 19530 89
imp 19531 89
imp 808 19532
imp 19533 89
imp 19534 89
all 19535
imp 19536 89
imp 19537 89
all 19538
imp 19539 89
imp 19516 19540
spec 19376 0 19377
spec 19541 51 19542
spec 1084 792 4386
mp 19505 19543 19544
subst 19452 19480 792 19491 19545
mp 19428 19479 19546
subst 19305 19380 4274 19395 19547
mp 19281 19379 19548
subst 18790 18942 18730 19248 19549
mp 18766 18941 19550
subst 17915 1 18730 19551 17935
+ 18945 18883
= 19553 1
+ 18944 18883
+ 51 19555
= 19556 216
= 19555 1
+ 18883 18883
+ 51 19559
= 19560 216
= 19559 1
+ 18882 18883
+ 51 19563
= 19564 216
spec 18889 18883 18890
refl 19564
law 19567
subst 19565 19563 18945 19566 19568
spec 18976 18883 18977
subst 19562 19564 18946 19569 19570
refl 19560
law 19572
subst 19561 19559 18946 19571 19573
spec 18985 18883 18986
subst 19558 19560 18947 19574 19575
refl 19556
law 19577
subst 19557 19555 18947 19576 19578
spec 18994 18883 18995
subst 19554 19556 18948 19579 19580
+ 18945 1191
= 19582 18992
refl 19582
law 19584
subst 19583 1191 18883 18930 19585
+ 1 1191
= 18725 19587
= 18724 1
+ 18882 1191
= 19590 18887
refl 19590
law 19592
subst 19591 1191 18883 18930 19593
= 18724 19587
= 18723 1
* 18882 51
= 19597 1
spec 19194 51 19200
subst 19598 19158 18882 19171 19599
= 18723 52
refl 18723
law 19602
subst 19601 792 18882 18925 19603
subst 19596 19597 18882 19600 19604
refl 18724
law 19606
subst 19595 18723 18882 19605 19607
subst 19589 19590 19563 19594 19608
subst 19589 19563 18945 19566 19609
refl 18725
law 19611
subst 19588 18724 18945 19610 19612
subst 18726 19582 19553 19586 19613
subst 18726 19553 18948 19581 19614
subst 18726 18948 18730 19130 19615
subst 18726 18730 1 19552 19616
= 18721 19587
imp 4253 15660
imp 19619 89
imp 19620 89
imp 3560 19621
imp 19622 89
imp 19623 89
all 19624
imp 19625 89
imp 19626 89
all 19627
imp 19628 89
imp 19629 89
all 19630
imp 19631 89
imp 4253 3731
imp 19633 89
imp 19634 89
imp 3560 19635
imp 19636 89
imp 19637 89
all 19638
imp 19639 89
imp 19640 89
all 19641
imp 19642 89
imp 19643 89
all 19644
imp 19645 89
= 1 18724
imp 19646 19647
spec 4272 51 4386
spec 19648 5 19649
imp 4287 3690
imp 19651 89
imp 19652 89
imp 3560 19653
imp 19654 89
imp 19655 89
all 19656
imp 19657 89
imp 19658 89
all 19659
imp 19660 89
imp 19661 89
all 19662
imp 19663 89
imp 19664 19646
spec 3747 792 4386
spec 19665 5 19666
mp 18679 19667 4386
mp 19632 19650 19668
refl 4355
law 19670
subst 19618 5 18724 19669 19671
subst 18722 18725 1 19617 19672
intro 19673
intro 19674
gen 19675
gen 19676
mp 18719 18720 19677
imp 4287 4127
imp 19679 89
imp 19680 89
imp 3560 19681
imp 19682 89
imp 19683 89
all 19684
imp 19685 89
imp 19686 89
all 19687
imp 19688 89
imp 19689 89
all 19690
imp 19691 89
imp 4253 16440
imp 19693 89
imp 19694 89
imp 3560 19695
imp 19696 89
imp 19697 89
all 19698
imp 19699 89
imp 19700 89
all 19701
imp 19702 89
imp 19703 89
all 19704
imp 19705 89
imp 19706 89
imp 19692 19707
imp 19708 89
imp 19709 89
all 19710
imp 4287 17700
imp 19712 89
imp 19713 89
imp 3560 19714
imp 19715 89
imp 19716 89
all 19717
imp 19718 89
imp 19719 89
all 19720
imp 19721 89
imp 19722 89
all 19723
imp 19724 89
imp 4287 4187
imp 19726 89
imp 19727 89
imp 3560 19728
imp 19729 89
imp 19730 89
all 19731
imp 19732 89
imp 19733 89
all 19734
imp 19735 89
imp 19736 89
all 19737
imp 19738 89
imp 4253 3874
imp 19740 89
imp 19741 89
imp 3560 19742
imp 19743 89
imp 19744 89
all 19745
imp 19746 89
imp 19747 89
all 19748
imp 19749 89
imp 19750 89
all 19751
imp 19752 89
imp 19753 89
imp 19739 19754
imp 19755 89
imp 19756 89
all 19757
imp 19758 89
imp 19725 19759
imp 4287 3777
imp 19761 89
imp 19762 89
imp 3560 19763
imp 19764 89
imp 19765 89
all 19766
imp 19767 89
imp 19768 89
all 19769
imp 19770 89
imp 19771 89
all 19772
imp 19773 89
imp 4287 3820
imp 19775 89
imp 19776 89
imp 3560 19777
imp 19778 89
imp 19779 89
all 19780
imp 19781 89
imp 19782 89
all 19783
imp 19784 89
imp 19785 89
all 19786
imp 19787 89
imp 19788 19754
imp 19789 89
imp 19790 89
all 19791
imp 19792 89
imp 19774 19793
all 19794
spec 3897 792 4386
spec 19795 17 19796
spec 19760 5 19797
mp 18622 19798 4386
= 18721 5
+ 739 1191
= 169 19801
imp 19802 89
all 19803
imp 19804 89
imp 19805 4322
all 19806
all 19807
s 4302
* 19809 5
s 19810
= 665 19811
imp 19812 89
all 19813
imp 19814 89
* 1 19811
+ 19816 112
= 17 19817
imp 19818 89
all 19819
imp 19820 89
imp 19821 89
imp 19815 19822
imp 19823 89
imp 19824 89
imp 19808 19825
imp 19826 89
imp 19827 89
imp 808 19828
imp 19829 89
imp 19830 89
all 19831
imp 19832 89
imp 19833 89
all 19834
imp 19835 89
imp 19836 89
all 19837
imp 19347 89
all 19839
imp 19840 89
+ 112 1191
spec 1089 792 4386
spec 19841 19842 19843
= 19842 17
= 112 4269
= 17 19241
+ 127 1191
= 19848 1
+ 4269 1191
* 792 17
+ 19851 1191
+ 19852 1191
= 19853 1
* 4355 792
* 18721 792
= 19856 1
= 1 112
refl 17
law 19859
subst 19858 17 19241 4386 19860
= 19856 19241
refl 19855
law 19863
subst 19862 4355 1 4386 19864
subst 19857 19241 17 19861 19865
+ 5 5
+ 51 19867
+ 51 19868
+ 51 19869
+ 51 19870
+ 51 19871
+ 51 19872
= 1 19856
+ 51 12227
+ 51 19875
* 19876 18882
+ 51 17
+ 51 19878
+ 51 19879
* 19880 18882
= 19881 1
+ 18882 19871
spec 18889 19871 18890
* 19875 18882
+ 19135 19885
* 19879 18882
+ 19135 19887
= 19888 1
+ 18882 19885
+ 18882 19887
= 19891 18887
= 19887 1
+ 18882 19869
spec 18889 19869 18890
* 12227 18882
+ 19135 19896
* 19878 18882
+ 19135 19898
= 19899 1
+ 18882 19896
+ 18882 19898
= 19902 18887
= 19898 1
+ 18882 19867
spec 18889 19867 18890
* 5 18882
+ 19135 19907
* 17 18882
+ 19135 19909
= 19910 1
+ 18882 19907
+ 18882 19909
= 19913 18887
= 19909 1
* 5 51
+ 19916 19916
* 17 51
+ 19918 19918
= 19919 1
+ 5 19916
+ 17 19918
= 19922 25
spec 53 5 4386
refl 19921
law 19925
subst 19923 19916 5 19924 19926
+ 1 19918
= 19919 19928
refl 19917
law 19930
subst 19929 19916 5 19924 19931
subst 19920 19921 19867 19927 19932
* 17 216
+ 19918 70
= 19934 19935
* 112 8
+ 148 292
= 19937 19938
all 19939
spec 74 5 4386
spec 19940 51 19941
spec 19936 51 19942
subst 19915 19917 19867 19933 19943
refl 19912
law 19945
subst 19914 19907 19867 19944 19946
+ 1 19909
= 19910 19948
refl 19908
law 19950
subst 19949 19135 18882 19182 19951
subst 19911 19912 19905 19947 19952
* 19878 1
+ 55 70
= 19954 19955
spec 19198 5 19199
spec 19956 18882 19957
subst 19904 19908 19905 19953 19958
subst 19904 19905 19869 19906 19959
refl 19901
law 19961
subst 19903 19896 19869 19960 19962
+ 1 19898
= 19899 19964
refl 19897
law 19966
subst 19965 19135 18882 19182 19967
subst 19900 19901 19894 19963 19968
* 19879 1
+ 55 19954
= 19970 19971
spec 19198 12227 19199
spec 19972 18882 19973
subst 19893 19897 19894 19969 19974
subst 19893 19894 19871 19895 19975
refl 19890
law 19977
subst 19892 19885 19871 19976 19978
+ 1 19887
= 19888 19980
refl 19886
law 19982
subst 19981 19135 18882 19182 19983
subst 19889 19890 19883 19979 19984
* 19880 1
+ 55 19970
= 19986 19987
spec 19198 19875 19199
spec 19988 18882 19989
subst 19882 19886 19883 19985 19990
subst 19882 19883 19873 19884 19991
* 19876 792
* 19880 792
= 19994 19986
refl 19993
law 19996
subst 19995 792 18882 18925 19997
+ 5 18883
+ 17 18883
= 20000 1
+ 5 18882
+ 51 20002
+ 17 18882
+ 51 20004
= 20005 216
= 20004 1
+ 5 51
+ 51 20008
+ 17 51
+ 51 20010
= 20011 216
= 25 42
spec 15 5 4386
spec 20013 51 20014
refl 20009
law 20016
subst 20012 20008 12227 20015 20017
+ 17 216
+ 51 25
= 20019 20020
+ 112 8
+ 5 113
= 20022 20023
all 20024
spec 34 5 4386
spec 20025 51 20026
spec 20021 51 20027
subst 20007 20009 19875 20018 20028
refl 20003
law 20030
subst 20006 20002 19875 20029 20031
spec 20021 18882 20027
subst 20001 20003 19876 20032 20033
= 18721 25
subst 20035 1191 18883 18930 19671
subst 18722 19999 19876 20034 20036
subst 19862 4355 19876 20037 19864
subst 19857 19993 19877 19998 20038
subst 19857 19877 19873 19992 20039
subst 19874 19855 19873 20040 19864
+ 19870 18883
+ 17 17
+ 51 20043
+ 51 20044
+ 51 20045
+ 20046 18883
= 20047 1
+ 19869 18883
+ 51 20049
+ 20045 18883
+ 51 20051
= 20052 216
= 20051 1
+ 19868 18883
+ 51 20055
+ 20044 18883
+ 51 20057
= 20058 216
= 20057 1
+ 19867 18883
+ 51 20061
+ 20043 18883
+ 51 20063
= 20064 216
= 20063 1
+ 5 19876
+ 17 19880
= 20068 1
+ 5 19875
+ 51 20070
+ 17 19879
+ 51 20072
= 20073 216
= 20072 1
+ 5 12227
+ 51 20076
+ 17 19878
+ 51 20078
= 20079 216
spec 20021 5 20027
refl 20077
law 20082
subst 20080 20076 19868 20081 20083
spec 20021 12227 20027
subst 20075 20077 19869 20084 20085
refl 20071
law 20087
subst 20074 20070 19869 20086 20088
spec 20021 19875 20027
subst 20069 20071 19870 20089 20090
+ 5 19999
+ 17 20000
= 20093 25
refl 20092
law 20095
subst 20094 19999 19876 20034 20096
+ 20043 1
+ 17 25
= 20098 20099
= 159 20022
all 20101
spec 23 5 4386
spec 20102 5 20103
spec 20100 18883 20104
subst 20066 20092 20067 20097 20105
subst 20066 20067 19870 20091 20106
refl 20062
law 20108
subst 20065 20061 19870 20107 20109
+ 20044 1
+ 51 20098
= 20111 20112
spec 12231 19867 12232
spec 20113 18883 20114
subst 20060 20062 19871 20110 20115
refl 20056
law 20117
subst 20059 20055 19871 20116 20118
+ 20045 1
+ 51 20111
= 20120 20121
spec 12231 19868 12232
spec 20122 18883 20123
subst 20054 20056 19872 20119 20124
refl 20050
law 20126
subst 20053 20049 19872 20125 20127
+ 20046 1
+ 51 20120
= 20129 20130
spec 12231 19869 12232
spec 20131 18883 20132
subst 20048 20050 19873 20128 20133
+ 19870 1191
+ 20046 1191
= 20136 20129
refl 20135
law 20138
subst 20137 1191 18883 18930 20139
= 19853 19587
= 19852 1
+ 19867 1191
+ 20043 1191
= 20144 20098
refl 20143
law 20146
subst 20145 1191 18883 18930 20147
= 19852 19587
= 19851 1
* 18882 5
* 18882 17
= 20152 1
+ 794 794
* 51 17
+ 20155 20155
= 20156 1
+ 5 794
+ 17 20155
= 20159 25
spec 56 5 4386
refl 20158
law 20162
subst 20160 794 5 20161 20163
+ 1 20155
= 20156 20165
refl 20154
law 20167
subst 20166 794 5 20161 20168
subst 20157 20158 19867 20164 20169
spec 19194 5 19200
subst 20153 20154 19867 20170 20171
= 19851 18500
refl 4268
law 20174
subst 20173 792 18882 18925 20175
subst 20150 20151 19867 20172 20176
refl 4269
law 20178
subst 20149 4268 19867 20177 20179
subst 20142 20143 20061 20148 20180
subst 20142 20061 19870 20107 20181
refl 19850
law 20183
subst 20141 4269 19870 20182 20184
subst 19854 20135 20042 20140 20185
subst 19854 20042 19873 20134 20186
subst 19854 19873 19855 20041 20187
subst 19854 19855 17 19866 20188
= 19848 19587
refl 19842
law 20191
subst 20190 112 4269 4386 20192
subst 19849 19850 17 20189 20193
intro 20194
s 19801
= 169 20196
imp 20197 89
all 20198
imp 20199 89
imp 20200 4322
all 20201
all 20202
s 19809
* 20204 5
s 20205
= 1361 20206
imp 20207 89
all 20208
imp 20209 89
* 1 20206
+ 20211 364
= 17 20212
imp 20213 89
all 20214
imp 20215 89
imp 20216 89
imp 20210 20217
imp 20218 89
imp 20219 89
imp 20203 20220
imp 20221 89
imp 20222 89
imp 808 20223
imp 20224 89
imp 20225 89
all 20226
imp 20227 89
imp 20228 89
all 20229
imp 20230 89
+ 1141 1191
= 169 20232
imp 20233 89
all 20234
imp 20235 89
imp 20236 4322
all 20237
all 20238
+ 690 1191
s 20240
* 20241 5
s 20242
= 562 20243
imp 20244 89
all 20245
imp 20246 89
* 1 20243
+ 20248 127
= 17 20249
imp 20250 89
all 20251
imp 20252 89
imp 20253 89
imp 20247 20254
imp 20255 89
imp 20256 89
imp 20239 20257
imp 20258 89
imp 20259 89
imp 808 20260
imp 20261 89
imp 20262 89
all 20263
imp 20264 89
imp 20265 89
all 20266
imp 20267 89
s 20232
= 169 20269
imp 20270 89
all 20271
imp 20272 89
imp 20273 4322
all 20274
all 20275
s 20241
* 20277 5
s 20278
= 665 20279
imp 20280 89
all 20281
imp 20282 89
* 1 20279
+ 20284 112
= 17 20285
imp 20286 89
all 20287
imp 20288 89
imp 20289 89
imp 20283 20290
imp 20291 89
imp 20292 89
imp 20276 20293
imp 20294 89
imp 20295 89
imp 808 20296
imp 20297 89
imp 20298 89
all 20299
imp 20300 89
imp 20301 89
all 20302
imp 20303 89
= 1 4307
imp 20304 20305
imp 20268 20306
+ 1203 1191
= 169 20308
imp 20309 89
all 20310
imp 20311 89
imp 20312 4322
all 20313
all 20314
* 20196 5
s 20316
= 562 20317
imp 20318 89
all 20319
imp 20320 89
* 1 20317
+ 20322 127
= 17 20323
imp 20324 89
all 20325
imp 20326 89
imp 20327 89
imp 20321 20328
imp 20329 89
imp 20330 89
imp 20315 20331
imp 20332 89
imp 20333 89
imp 808 20334
imp 20335 89
imp 20336 89
all 20337
imp 20338 89
imp 20339 89
all 20340
imp 20341 89
s 20308
= 169 20343
imp 20344 89
all 20345
imp 20346 89
imp 20347 4322
all 20348
all 20349
s 20196
* 20351 5
s 20352
= 665 20353
imp 20354 89
all 20355
imp 20356 89
* 1 20353
+ 20358 112
= 17 20359
imp 20360 89
all 20361
imp 20362 89
imp 20363 89
imp 20357 20364
imp 20365 89
imp 20366 89
imp 20350 20367
imp 20368 89
imp 20369 89
imp 808 20370
imp 20371 89
imp 20372 89
all 20373
imp 20374 89
imp 20375 89
all 20376
imp 20377 89
imp 20378 20305
imp 20342 20379
all 20380
imp 1095 4322
all 20382
all 20383
imp 20384 1115
imp 20385 89
imp 20386 89
imp 808 20387
imp 20388 89
imp 20389 89
all 20390
imp 20391 89
imp 20392 89
all 20393
imp 20394 89
imp 20395 20305
imp 18831 20396
all 20397
all 20398
spec 1133 792 4386
spec 20399 19848 20400
spec 20381 1 20401
spec 20307 17 20402
mp 19836 20403 4386
= 1606 18855
imp 20405 89
all 20406
imp 20407 89
+ 18860 512
= 17 20409
imp 20410 89
all 20411
imp 20412 89
imp 20413 89
imp 20408 20414
imp 20415 89
imp 20416 89
imp 18853 20417
imp 20418 89
imp 20419 89
imp 808 20420
imp 20421 89
imp 20422 89
all 20423
imp 20424 89
imp 20425 89
all 20426
imp 20427 89
+ 561 1191
s 19848
= 18631 1
+ 51 12185
+ 51 20432
+ 51 20433
= 1 4327
= 4327 1
+ 20433 51
+ 51 12188
+ 51 20438
+ 20439 51
= 20440 1
+ 20432 51
+ 51 20442
+ 20438 51
+ 51 20444
= 20445 216
= 20444 1
+ 12185 51
+ 51 20448
+ 12188 51
+ 51 20450
= 20451 216
= 20450 1
+ 51 12240
+ 51 12246
= 20455 216
refl 20454
law 20457
subst 20456 12240 12185 12245 20458
spec 12321 51 12322
subst 20453 20454 20432 20459 20460
refl 20449
law 20462
subst 20452 20448 20432 20461 20463
+ 20438 1
+ 51 12320
= 20465 20466
spec 12231 12185 12232
spec 20467 51 20468
subst 20447 20449 20433 20464 20469
refl 20443
law 20471
subst 20446 20442 20433 20470 20472
+ 20439 1
+ 51 20465
= 20474 20475
spec 12231 20432 12232
spec 20476 51 20477
subst 20441 20443 20434 20473 20478
s 20433
= 1 20440
+ 20433 0
s 20482
+ 20439 0
s 20484
= 20485 193
add0 20433
law 20487
refl 20483
law 20489
subst 20486 20482 20433 20488 20490
addS 20433 0
law 20492
subst 20441 20483 20480 20491 20493
refl 20437
law 20495
subst 20481 20437 20480 20494 20496
= 4327 193
= 4326 1
+ 127 18883
+ 364 18883
= 20501 1
+ 127 18882
+ 51 20503
+ 364 18882
+ 51 20505
= 20506 216
= 20505 1
spec 12308 51 12315
subst 20508 20454 20432 20459 20509
refl 20504
law 20511
subst 20507 20503 20432 20510 20512
spec 12308 18882 12315
subst 20502 20504 20433 20513 20514
= 4326 12241
refl 19848
law 20517
subst 20516 1191 18883 18930 20518
subst 20499 20500 20433 20515 20519
refl 20430
law 20521
subst 20498 19848 20433 20520 20522
subst 20436 20480 20437 20497 20523
subst 20436 20437 20434 20479 20524
subst 20435 20430 20434 20525 20522
+ 12185 18883
+ 12188 18883
= 20528 1
+ 51 20500
+ 51 20501
= 20531 216
refl 20530
law 20533
subst 20532 20500 20433 20515 20534
spec 12321 18883 12322
subst 20529 20530 20434 20535 20536
+ 12185 1191
+ 12188 1191
= 20539 12320
refl 20538
law 20541
subst 20540 1191 18883 18930 20542
= 18631 19587
refl 20429
law 20545
subst 20544 561 12185 12265 20546
subst 20431 20538 20527 20543 20547
subst 20431 20527 20434 20537 20548
subst 20431 20434 20430 20526 20549
subst 20428 20429 20430 20550 4386
mp 20231 20404 20551
mp 19847 20195 20552
intro 20553
imp 4253 18257
imp 20555 89
imp 20556 89
imp 3560 20557
imp 20558 89
imp 20559 89
all 20560
imp 20561 89
imp 20562 89
all 20563
imp 20564 89
imp 20565 89
all 20566
imp 20567 89
imp 4253 3820
imp 20569 89
imp 20570 89
imp 3560 20571
imp 20572 89
imp 20573 89
all 20574
imp 20575 89
imp 20576 89
all 20577
imp 20578 89
imp 20579 89
all 20580
imp 20581 89
= 1 19852
imp 20582 20583
spec 4272 5 4386
spec 20584 112 20585
mp 20568 20586 4386
mp 19846 20554 20587
intro 20588
imp 4287 4170
imp 20590 89
imp 20591 89
imp 3560 20592
imp 20593 89
imp 20594 89
all 20595
imp 20596 89
imp 20597 89
all 20598
imp 20599 89
imp 20600 89
all 20601
imp 20602 89
imp 4287 18385
imp 20604 89
imp 20605 89
imp 3560 20606
imp 20607 89
imp 20608 89
all 20609
imp 20610 89
imp 20611 89
all 20612
imp 20613 89
imp 20614 89
all 20615
imp 20616 89
= 665 20243
imp 20618 89
all 20619
imp 20620 89
+ 20248 112
= 17 20622
imp 20623 89
all 20624
imp 20625 89
imp 20626 89
imp 20621 20627
imp 20628 89
imp 20629 89
imp 20239 20630
imp 20631 89
imp 20632 89
imp 808 20633
imp 20634 89
imp 20635 89
all 20636
imp 20637 89
imp 20638 89
all 20639
imp 20640 89
imp 20641 18722
imp 20617 20642
imp 4287 16947
imp 20644 89
imp 20645 89
imp 3560 20646
imp 20647 89
imp 20648 89
all 20649
imp 20650 89
imp 20651 89
all 20652
imp 20653 89
imp 20654 89
all 20655
imp 20656 89
= 665 20317
imp 20658 89
all 20659
imp 20660 89
+ 20322 112
= 17 20662
imp 20663 89
all 20664
imp 20665 89
imp 20666 89
imp 20661 20667
imp 20668 89
imp 20669 89
imp 20315 20670
imp 20671 89
imp 20672 89
imp 808 20673
imp 20674 89
imp 20675 89
all 20676
imp 20677 89
imp 20678 89
all 20679
imp 20680 89
imp 20681 4356
imp 20657 20682
all 20683
spec 20684 5 4386
spec 20643 1 20685
mp 20603 20686 4386
mp 19836 20687 4386
mp 4356 20589 20688
mp 19845 4386 20689
intro 20690
gen 20691
mp 19838 19844 20692
intro 20693
dne 20694
intro 20695
mp 19706 4386 4386
intro 20697
intro 20698
mp 19708 4386 20699
intro 20700
dne 20701
mp 19706 20696 20702
intro 20703
mp 19692 4386 4386
intro 20705
intro 20706
mp 19708 4386 20707
intro 20708
dne 20709
mp 19692 20704 20710
intro 20711
mp 19709 20712 4386
mp 19800 4386 20713
intro 20714
gen 20715
mp 19711 19799 20716
intro 20717
dne 20718
intro 20719
intro 20720
gen 20721
gen 20722
intro 20723
gen 20724
mp 18665 19678 20725
mp 4361 18608 20726
intro 20727
mp 4364 18482 20728
intro 20729
intro 20730
mp 4361 20731 20726
intro 20732
imp 4253 3777
imp 20734 89
imp 20735 89
imp 3560 20736
imp 20737 89
imp 20738 89
all 20739
imp 20740 89
imp 20741 89
all 20742
imp 20743 89
imp 20744 89
all 20745
imp 20746 89
* 792 6
+ 20748 1191
= 1 20749
imp 20747 20750
all 20751
imp 4272 20752
all 20753
imp 4253 3690
imp 20755 89
imp 20756 89
imp 3560 20757
imp 20758 89
imp 20759 89
all 20760
imp 20761 89
imp 20762 89
all 20763
imp 20764 89
imp 20765 89
all 20766
imp 20767 89
* 792 0
+ 20769 1191
= 1 20770
imp 20768 20771
all 20772
ind 4272
+ 51 792
= 20775 1
= 20770 1
= 20770 19587
= 20769 1
* 18882 0
mul0 18882
law 20781
* 1 0
= 20769 20783
refl 20769
law 20785
subst 20784 792 18882 18925 20786
subst 20779 20780 0 20782 20787
refl 20770
law 20789
subst 20778 20769 0 20788 20790
subst 20777 18680 18932 18937 20791
subst 20777 18932 18883 18933 20792
subst 20771 20770 18883 20793 20790
= 20775 216
refl 20775
law 20796
subst 20795 792 18882 18925 20797
subst 20776 18883 20770 20794 20798
imp 4221 3731
imp 20800 89
imp 20801 89
imp 3560 20802
imp 20803 89
imp 20804 89
all 20805
imp 20806 89
imp 20807 89
all 20808
imp 20809 89
imp 20810 89
all 20811
imp 20812 89
= 1 20775
imp 20813 20814
spec 4239 51 4386
spec 20815 1 20816
imp 20768 20813
spec 3747 51 4386
spec 20818 1 20819
mp 20768 20820 4386
mp 20813 20817 20821
subst 104 20775 20770 20799 20822
intro 20823
gen 20824
mp 20773 20774 20825
imp 4221 3874
imp 20827 89
imp 20828 89
imp 3560 20829
imp 20830 89
imp 20831 89
all 20832
imp 20833 89
imp 20834 89
all 20835
imp 20836 89
imp 20837 89
all 20838
imp 20839 89
imp 20840 89
imp 20582 20841
imp 20842 89
imp 20843 89
all 20844
imp 4253 3991
imp 20846 89
imp 20847 89
imp 3560 20848
imp 20849 89
imp 20850 89
all 20851
imp 20852 89
imp 20853 89
all 20854
imp 20855 89
imp 20856 89
all 20857
imp 20858 89
imp 4253 4127
imp 20860 89
imp 20861 89
imp 3560 20862
imp 20863 89
imp 20864 89
all 20865
imp 20866 89
imp 20867 89
all 20868
imp 20869 89
imp 20870 89
all 20871
imp 20872 89
imp 20873 20841
imp 20874 89
imp 20875 89
all 20876
imp 20877 89
imp 20859 20878
imp 20845 89
imp 20747 20880
all 20881
spec 3897 51 4386
spec 20882 5 20883
spec 20879 1 20884
mp 20747 20885 4386
* 792 168
+ 20887 1191
= 5 20888
+ 1 792
= 4236 1
+ 19852 792
* 792 112
+ 20893 1191
+ 20894 792
= 20895 1
+ 51 20046
+ 51 20897
* 792 222
+ 20899 1191
= 1 20900
= 20900 1
+ 112 112
+ 51 20903
+ 51 20904
+ 20905 18883
= 20906 1
+ 20904 18883
+ 51 20908
= 20909 216
= 20908 1
+ 20903 18883
+ 51 20912
= 20913 216
= 20912 1
+ 51 112
+ 51 20916
+ 51 20917
+ 112 20918
= 20919 1
+ 112 20917
+ 51 20921
= 20922 216
= 20921 1
+ 112 20916
+ 51 20925
= 20926 216
+ 112 216
+ 51 113
= 20928 20929
+ 127 8
+ 5 128
= 20931 20932
all 20933
spec 34 17 4386
spec 20934 51 20935
spec 20930 17 20936
refl 20079
law 20938
subst 20927 20078 20044 20937 20939
spec 20930 19878 20936
subst 20924 20079 20045 20940 20941
refl 20073
law 20943
subst 20923 20072 20045 20942 20944
spec 20930 19879 20936
subst 20920 20073 20046 20945 20946
+ 112 18883
+ 112 20948
= 20949 113
= 20948 1
+ 112 18882
+ 51 20952
= 20953 216
= 20952 1
+ 112 51
+ 51 20956
= 20957 216
+ 1 112
= 113 20959
spec 15 17 4386
spec 20960 51 20961
refl 20011
law 20963
subst 20958 20010 19878 20962 20964
spec 20930 51 20936
subst 20955 20011 19879 20965 20966
refl 20005
law 20968
subst 20954 20004 19879 20967 20969
spec 20930 18882 20936
subst 20951 20005 19880 20970 20971
refl 20093
law 20973
subst 20950 20000 19880 20972 20974
+ 20903 1
+ 112 113
= 20976 20977
+ 127 5
+ 20979 1
= 20980 20931
all 20981
spec 23 17 4386
spec 20982 17 20983
spec 20978 18883 20984
subst 20915 20093 20068 20975 20985
subst 20915 20068 20046 20947 20986
refl 20064
law 20988
subst 20914 20063 20046 20987 20989
+ 20904 1
+ 51 20976
= 20991 20992
spec 12231 20043 12232
spec 20993 18883 20994
subst 20911 20064 20897 20990 20995
refl 20058
law 20997
subst 20910 20057 20897 20996 20998
+ 20905 1
+ 51 20991
= 21000 21001
spec 12231 20044 12232
spec 21002 18883 21003
subst 20907 20058 20898 20999 21004
+ 20045 1191
+ 20905 1191
= 21007 21000
refl 21006
law 21009
subst 21008 1191 18883 18930 21010
= 20900 19587
= 20899 1
* 18882 19878
* 18882 20916
= 21015 1
+ 19878 19878
+ 20916 20916
= 21018 1
+ 20916 1
= 21020 20929
spec 12231 17 12232
spec 21021 19878 21022
subst 21019 20079 20045 20940 21023
* 51 19878
+ 21025 21025
* 51 20916
+ 21027 21027
= 21028 1
+ 19878 21025
+ 20916 21027
= 21031 21020
= 21027 1
+ 19157 20155
* 51 112
+ 19157 21035
= 21036 1
+ 51 20155
+ 51 21035
= 21039 216
spec 56 17 4386
refl 21038
law 21042
subst 21040 20155 17 21041 21043
+ 1 21035
= 21036 21045
refl 21034
law 21047
subst 21046 19157 51 19162 21048
subst 21037 21038 19878 21044 21049
spec 19174 17 19180
subst 21033 21034 19878 21050 21051
refl 21030
law 21053
subst 21032 21025 19878 21052 21054
+ 1 21027
= 21028 21056
refl 21026
law 21058
subst 21057 21025 19878 21052 21059
subst 21029 21030 21017 21055 21060
spec 19194 19878 19200
subst 21016 21026 21017 21061 21062
subst 21016 21017 20045 21024 21063
* 18882 168
* 18882 222
= 21066 19192
= 222 1
= 1 20956
= 20956 1
+ 17 0
s 21071
+ 112 0
s 21073
= 21074 193
add0 17
law 21076
refl 21072
law 21078
subst 21075 21071 17 21077 21079
addS 17 0
law 21081
subst 21070 21072 168 21080 21082
refl 20010
law 21084
subst 21069 20010 168 21083 21085
subst 21068 20010 19878 20962 21086
refl 21065
law 21088
subst 21067 168 19878 21087 21089
* 1 222
= 20899 21091
refl 20887
law 21093
subst 21092 792 18882 18925 21094
subst 21013 21065 21014 21090 21095
subst 21013 21014 20045 21064 21096
refl 20888
law 21098
subst 21012 20887 20045 21097 21099
subst 20902 21006 20051 21011 21100
subst 20902 20051 20898 21005 21101
subst 20901 20888 20898 21102 21099
+ 20046 18882
+ 51 20905
+ 21105 18882
= 21106 1
+ 20045 18882
+ 51 21108
+ 20905 18882
+ 51 21110
= 21111 216
= 21110 1
+ 20044 18882
+ 51 21114
+ 20904 18882
+ 51 21116
= 21117 216
= 21116 1
+ 20043 18882
+ 51 21120
+ 20903 18882
+ 51 21122
= 21123 216
= 21122 1
+ 17 20004
+ 112 20952
= 21127 113
refl 21126
law 21129
subst 21128 20004 19879 20967 21130
spec 20978 18882 20984
subst 21125 21126 20072 21131 21132
subst 21125 20072 20045 20942 21133
refl 21121
law 21135
subst 21124 21120 20045 21134 21136
spec 20993 18882 20994
subst 21119 21121 20046 21137 21138
refl 21115
law 21140
subst 21118 21114 20046 21139 21141
spec 21002 18882 21003
subst 21113 21115 20897 21142 21143
refl 21109
law 21145
subst 21112 21108 20897 21144 21146
+ 21105 1
+ 51 21000
= 21148 21149
spec 12231 20045 12232
spec 21150 18882 21151
subst 21107 21109 20898 21147 21152
+ 20046 792
+ 21105 792
= 21155 21148
refl 21154
law 21157
subst 21156 792 18882 18925 21158
= 20895 20890
= 20894 1
+ 20903 1191
= 21162 20976
refl 20144
law 21164
subst 21163 1191 18883 18930 21165
= 20894 19587
= 20893 1
* 18882 112
= 21169 1
+ 21035 21035
= 21171 1
+ 112 21035
= 21173 113
refl 20159
law 21175
subst 21174 20155 17 21041 21176
= 21171 21045
refl 20156
law 21179
subst 21178 20155 17 21041 21180
subst 21172 20159 20043 21177 21181
spec 19194 17 19200
subst 21170 20156 20043 21182 21183
= 20893 966
refl 19851
law 21186
subst 21185 792 18882 18925 21187
subst 21168 20152 20043 21184 21188
refl 19852
law 21190
subst 21167 19851 20043 21189 21191
subst 21161 20144 20063 21166 21192
subst 21161 20063 20046 20987 21193
refl 20892
law 21195
subst 21160 19852 20046 21194 21196
subst 20896 21154 21104 21159 21197
subst 20896 21104 20898 21153 21198
subst 20896 20898 20888 21103 21199
= 4236 20890
= 1 20894
imp 20873 21202
spec 21203 1 4386
mp 20582 21204 4386
refl 20890
law 21206
subst 21201 1 19852 21205 21207
subst 20891 20892 20888 21200 21208
spec 4239 1 4386
spec 4238 5 21210
mp 20840 21211 4386
subst 17914 20890 20888 21209 21212
intro 21213
mp 20840 4386 4386
intro 21215
intro 21216
mp 20842 4386 21217
intro 21218
dne 21219
mp 20840 21214 21220
intro 21221
mp 20582 4386 4386
intro 21223
intro 21224
mp 20842 4386 21225
intro 21226
dne 21227
mp 20582 21222 21228
intro 21229
mp 20843 21230 4386
mp 20889 4386 21231
intro 21232
gen 21233
mp 20845 20886 21234
intro 21235
dne 21236
intro 21237
gen 21238
intro 21239
gen 21240
mp 20754 20826 21241
mp 4273 20733 21242
intro 21243
imp 4221 3777
imp 21245 89
imp 21246 89
imp 3560 21247
imp 21248 89
imp 21249 89
all 21250
imp 21251 89
imp 21252 89
all 21253
imp 21254 89
imp 21255 89
all 21256
imp 21257 89
+ 6 792
= 1 21259
imp 21258 21260
all 21261
imp 4239 21262
all 21263
imp 4221 3690
imp 21265 89
imp 21266 89
imp 3560 21267
imp 21268 89
imp 21269 89
all 21270
imp 21271 89
imp 21272 89
all 21273
imp 21274 89
imp 21275 89
all 21276
imp 21277 89
+ 0 792
= 1 21279
imp 21278 21280
all 21281
ind 4239
= 792 1
= 21279 1
+ 0 18882
spec 3 18882 4386
= 21279 2
refl 21279
law 21289
subst 21288 792 18882 18925 21290
subst 21285 21286 18882 21287 21291
subst 21280 21279 18882 21292 21290
subst 21284 18882 21279 21293 18925
imp 3645 3731
imp 21295 89
imp 21296 89
imp 3560 21297
imp 21298 89
imp 21299 89
all 21300
imp 21301 89
imp 21302 89
all 21303
imp 21304 89
imp 21305 89
all 21306
imp 21307 89
imp 21308 19482
spec 3661 51 4386
spec 21309 1 21310
imp 21278 21308
spec 3747 0 4386
spec 21312 1 21313
mp 21278 21314 4386
mp 21308 21311 21315
subst 104 792 21279 21294 21316
intro 21317
gen 21318
mp 21282 21283 21319
imp 4221 3820
imp 21321 89
imp 21322 89
imp 3560 21323
imp 21324 89
imp 21325 89
all 21326
imp 21327 89
imp 21328 89
all 21329
imp 21330 89
imp 21331 89
all 21332
imp 21333 89
imp 3645 3874
imp 21335 89
imp 21336 89
imp 3560 21337
imp 21338 89
imp 21339 89
all 21340
imp 21341 89
imp 21342 89
all 21343
imp 21344 89
imp 21345 89
all 21346
imp 21347 89
imp 21348 89
imp 21334 21349
imp 21350 89
imp 21351 89
all 21352
imp 4221 3991
imp 21354 89
imp 21355 89
imp 3560 21356
imp 21357 89
imp 21358 89
all 21359
imp 21360 89
imp 21361 89
all 21362
imp 21363 89
imp 21364 89
all 21365
imp 21366 89
imp 4221 4127
imp 21368 89
imp 21369 89
imp 3560 21370
imp 21371 89
imp 21372 89
all 21373
imp 21374 89
imp 21375 89
all 21376
imp 21377 89
imp 21378 89
all 21379
imp 21380 89
imp 21381 21349
imp 21382 89
imp 21383 89
all 21384
imp 21385 89
imp 21367 21386
imp 21353 89
imp 21258 21388
all 21389
spec 3897 0 4386
spec 21390 5 21391
spec 21387 1 21392
mp 21258 21393 4386
+ 168 792
= 5 21395
= 6 1
+ 17 792
s 21398
+ 112 792
s 21400
= 21401 1
+ 222 792
= 1 21403
= 21403 1
+ 19878 18882
+ 20916 18882
= 21407 1
spec 21021 18882 21022
subst 21408 20005 19880 20970 21409
+ 19878 792
+ 20916 792
= 21412 21020
refl 21411
law 21414
subst 21413 792 18882 18925 21415
= 21403 20890
refl 21395
law 21418
subst 21417 168 19878 21087 21419
subst 21405 21411 21406 21416 21420
subst 21405 21406 19880 21410 21421
subst 21404 21395 19880 21422 21419
+ 19879 51
+ 20917 51
= 21425 1
+ 19878 51
+ 51 21427
+ 20916 51
+ 51 21429
= 21430 216
= 21429 1
spec 21021 51 21022
subst 21432 20011 19879 20965 21433
refl 21428
law 21435
subst 21431 21427 19879 21434 21436
+ 20917 1
+ 51 21020
= 21438 21439
spec 12231 19878 12232
spec 21440 51 21441
subst 21426 21428 19880 21437 21442
s 19879
= 1 21425
+ 19879 0
s 21446
+ 20917 0
s 21448
= 21449 193
add0 19879
law 21451
refl 21447
law 21453
subst 21450 21446 19879 21452 21454
addS 19879 0
law 21456
subst 21426 21447 21444 21455 21457
refl 21424
law 21459
subst 21445 21424 21444 21458 21460
= 21401 193
= 21400 1
= 21400 113
refl 21398
law 21465
subst 21464 792 18882 18925 21466
subst 21463 20004 19879 20967 21467
refl 21399
law 21469
subst 21462 21398 19879 21468 21470
subst 21402 21444 21424 21461 21471
subst 21402 21424 19880 21443 21472
subst 21402 19880 21395 21423 21473
= 1 21400
imp 21381 21475
spec 21476 1 4386
mp 21334 21477 4386
refl 193
law 21479
subst 1725 1 21398 21478 21480
subst 21397 21399 21395 21474 21481
spec 3661 1 4386
spec 3660 5 21483
mp 21348 21484 4386
subst 17914 193 21395 21482 21485
intro 21486
mp 21348 4386 4386
intro 21488
intro 21489
mp 21350 4386 21490
intro 21491
dne 21492
mp 21348 21487 21493
intro 21494
mp 21334 4386 4386
intro 21496
intro 21497
mp 21350 4386 21498
intro 21499
dne 21500
mp 21334 21495 21501
intro 21502
mp 21351 21503 4386
mp 21396 4386 21504
intro 21505
gen 21506
mp 21353 21394 21507
intro 21508
dne 21509
intro 21510
gen 21511
intro 21512
gen 21513
mp 21264 21320 21514
mp 4240 21244 21515
intro 21516
imp 3805 4187
imp 21518 89
imp 21519 89
imp 3560 21520
imp 21521 89
imp 21522 89
all 21523
imp 21524 89
imp 21525 89
all 21526
imp 21527 89
imp 21528 89
all 21529
imp 21530 89
imp 21531 186
imp 4184 21532
imp 16044 21533
all 21534
all 21535
all 21536
imp 4207 21537
all 21538
= 665 0
imp 21540 89
all 21541
imp 21542 89
imp 3575 18308
imp 21544 89
imp 21545 89
imp 3560 21546
imp 21547 89
imp 21548 89
all 21549
imp 21550 89
imp 21551 89
all 21552
imp 21553 89
imp 21554 89
all 21555
imp 21556 89
imp 17929 186
imp 21557 21558
imp 21543 21559
all 21560
all 21561
all 21562
ind 4207
= 665 112
imp 21565 89
all 21566
imp 21567 89
spec 181 17 4386
= 2 112
imp 21570 89
all 21571
imp 21572 89
= 562 5
imp 21574 89
all 21575
imp 21576 89
imp 97 21577
imp 3902 21578
= 1361 17
imp 21580 89
all 21581
imp 21582 89
= 1361 5
imp 21584 89
all 21585
imp 21586 89
imp 108 21587
imp 21583 21588
all 21589
spec 125 168 4386
spec 21590 0 21591
spec 21579 17 21592
mp 21543 21593 4386
spec 97 17 4386
mp 21573 21594 21595
mp 21568 21569 21596
intro 21597
dne 21598
intro 21599
intro 21600
intro 21601
gen 21602
gen 21603
gen 21604
mp 21563 21564 21605
= 17 112
imp 21607 89
imp 4098 16512
imp 21609 89
imp 21610 89
imp 3560 21611
imp 21612 89
imp 21613 89
all 21614
imp 21615 89
imp 21616 89
all 21617
imp 21618 89
imp 21619 89
all 21620
imp 21621 89
imp 21622 89
all 21623
imp 17779 89
all 21625
imp 21626 89
spec 4015 112 4386
spec 21627 127 21628
= 562 17
imp 21630 89
all 21631
imp 21632 89
imp 108 21577
imp 21633 21634
spec 21590 1 21591
spec 21635 5 21636
imp 3846 18385
imp 21638 89
imp 21639 89
imp 3560 21640
imp 21641 89
imp 21642 89
all 21643
imp 21644 89
imp 21645 89
all 21646
imp 21647 89
imp 21648 89
all 21649
imp 21650 89
= 1361 512
imp 21652 89
all 21653
imp 21654 89
imp 16903 6707
imp 21656 89
imp 21657 89
imp 4098 21658
imp 21659 89
imp 21660 89
imp 3560 21661
imp 21662 89
imp 21663 89
all 21664
imp 21665 89
imp 21666 89
all 21667
imp 21668 89
imp 21669 89
all 21670
imp 21671 89
imp 15942 16906
imp 21673 89
imp 21674 89
imp 3560 21675
imp 21676 89
imp 21677 89
all 21678
imp 21679 89
imp 21680 89
all 21681
imp 21682 89
imp 21683 89
all 21684
imp 21685 89
imp 21686 21577
imp 21672 21687
imp 21655 21688
= 1606 519
imp 21690 89
all 21691
imp 21692 89
imp 17028 3871
imp 21694 89
imp 21695 89
imp 15942 21696
imp 21697 89
imp 21698 89
imp 3560 21699
imp 21700 89
imp 21701 89
all 21702
imp 21703 89
imp 21704 89
all 21705
imp 21706 89
imp 21707 89
all 21708
imp 21709 89
imp 9445 17031
imp 21711 89
imp 21712 89
imp 3560 21713
imp 21714 89
imp 21715 89
all 21716
imp 21717 89
imp 21718 89
all 21719
imp 21720 89
imp 21721 89
all 21722
imp 21723 89
imp 21724 186
imp 21710 21725
imp 21693 21726
all 21727
= 665 690
imp 21729 89
all 21730
imp 21731 89
= 9834 3577
imp 21733 89
all 21734
imp 21735 89
+ 3582 1440
= 112 21737
imp 21738 89
all 21739
imp 21740 89
imp 21741 89
imp 21736 21742
imp 21743 89
imp 21744 3871
imp 21745 89
imp 21746 89
imp 3575 21747
imp 21748 89
imp 21749 89
imp 3560 21750
imp 21751 89
imp 21752 89
all 21753
imp 21754 89
imp 21755 89
all 21756
imp 21757 89
imp 21758 89
all 21759
imp 21760 89
imp 21744 3606
imp 21762 89
imp 21763 89
imp 16107 21764
imp 21765 89
imp 21766 89
imp 3560 21767
imp 21768 89
imp 21769 89
all 21770
imp 21771 89
imp 21772 89
all 21773
imp 21774 89
imp 21775 89
all 21776
imp 21777 89
imp 21778 186
imp 21761 21779
imp 21732 21780
all 21781
all 21782
spec 21783 112 4386
spec 21728 17 21784
spec 21689 1 21785
mp 1220 21786 4386
mp 21651 21787 4386
mp 21622 21788 4386
mp 16351 21637 21789
imp 186 108
imp 16345 21791
spec 125 1 4386
spec 124 193 21793
spec 21792 5 21794
spec 102 1 4386
mp 102 21795 21796
imp 16509 3871
imp 21798 89
imp 21799 89
imp 6694 21800
imp 21801 89
imp 21802 89
imp 3560 21803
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
imp 15942 16947
imp 21815 89
imp 21816 89
imp 3560 21817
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
imp 7081 16906
imp 21829 89
imp 21830 89
imp 3560 21831
imp 21832 89
imp 21833 89
all 21834
imp 21835 89
imp 21836 89
all 21837
imp 21838 89
imp 21839 89
all 21840
imp 21841 89
imp 21842 186
imp 21828 21843
imp 9445 21696
imp 21845 89
imp 21846 89
imp 3560 21847
imp 21848 89
imp 21849 89
all 21850
imp 21851 89
imp 21852 89
all 21853
imp 21854 89
imp 21855 89
all 21856
imp 21857 89
imp 7126 17031
imp 21859 89
imp 21860 89
imp 3560 21861
imp 21862 89
imp 21863 89
all 21864
imp 21865 89
imp 21866 89
all 21867
imp 21868 89
imp 21869 89
all 21870
imp 21871 89
imp 21872 186
imp 21858 21873
all 21874
imp 16107 3948
imp 21876 89
imp 21877 89
imp 3560 21878
imp 21879 89
imp 21880 89
all 21881
imp 21882 89
imp 21883 89
all 21884
imp 21885 89
imp 21886 89
all 21887
imp 21888 89
imp 18210 186
imp 21889 21890
all 21891
all 21892
spec 4154 127 4386
spec 21893 364 21894
spec 21875 1 21895
spec 21844 5 21896
mp 21622 21897 4386
mp 21814 21898 4386
mp 379 21797 21899
mp 204 21790 21900
mp 787 4386 21901
intro 21902
gen 21903
mp 21624 21629 21904
intro 21905
dne 21906
intro 21907
= 113 127
imp 21909 89
all 21910
imp 21911 89
imp 1708 21577
imp 635 21913
spec 210 17 4386
spec 21914 112 21915
= 562 6
imp 21917 89
all 21918
imp 21919 89
imp 21920 635
spec 306 17 4386
spec 21921 112 21922
mp 16044 21923 4386
mp 21912 21916 21924
mp 21608 21925 4386
mp 4085 21908 21926
mp 186 4386 21927
intro 21928
imp 3846 4170
imp 21930 89
imp 21931 89
imp 3560 21932
imp 21933 89
imp 21934 89
all 21935
imp 21936 89
imp 21937 89
all 21938
imp 21939 89
imp 21940 89
all 21941
imp 21942 89
imp 4098 18385
imp 21944 89
imp 21945 89
imp 3560 21946
imp 21947 89
imp 21948 89
all 21949
imp 21950 89
imp 21951 89
all 21952
imp 21953 89
imp 21954 89
all 21955
imp 21956 89
imp 6694 16512
imp 21958 89
imp 21959 89
imp 3560 21960
imp 21961 89
imp 21962 89
all 21963
imp 21964 89
imp 21965 89
all 21966
imp 21967 89
imp 21968 89
all 21969
imp 21970 89
imp 21971 16351
imp 21957 21972
all 21844
imp 9445 3948
imp 21975 89
imp 21976 89
imp 3560 21977
imp 21978 89
imp 21979 89
all 21980
imp 21981 89
imp 21982 89
all 21983
imp 21984 89
imp 21985 89
all 21986
imp 21987 89
imp 18131 186
imp 21988 21989
all 21990
all 21991
spec 4154 112 4386
spec 21992 127 21993
spec 21974 5 21994
spec 21973 1 21995
= 562 3562
imp 21997 89
all 21998
imp 21999 89
+ 3567 127
= 112 22001
imp 22002 89
all 22003
imp 22004 89
imp 22005 89
imp 22000 22006
imp 22007 89
imp 22008 18385
imp 22009 89
imp 22010 89
imp 3560 22011
imp 22012 89
imp 22013 89
all 22014
imp 22015 89
imp 22016 89
all 22017
imp 22018 89
imp 22019 89
all 22020
imp 22021 89
subst 22022 17 112 4386 4386
mp 21943 21996 22023
mp 21531 22024 4386
mp 186 4386 22025
intro 22026
mp 21608 21929 22027
intro 22028
dne 22029
intro 22030
intro 22031
intro 22032
gen 22033
gen 22034
gen 22035
intro 22036
gen 22037
mp 21539 21606 22038
gen 22039
mp 4209 21517 22040
intro 22041
s 3792
+ 22043 1
= 22044 3562
imp 22045 89
all 22046
imp 22047 89
+ 3567 3792
= 112 22049
imp 22050 89
all 22051
imp 22052 89
imp 22053 89
imp 22048 22054
imp 22055 89
imp 22056 3820
imp 22057 89
imp 22058 89
imp 3560 22059
imp 22060 89
imp 22061 89
all 22062
imp 22063 89
imp 22064 89
all 22065
imp 22066 89
imp 22067 89
all 22068
imp 22069 89
imp 22070 186
imp 3962 22071
all 22072
all 22073
all 22074
imp 4154 22075
all 22076
imp 21334 186
imp 17893 22078
all 22079
all 22080
all 22081
ind 4154
subst 18376 5 168 17938 18378
subst 5322 168 19878 21087 6411
s 12185
+ 22086 1
= 22087 5
imp 22088 89
all 22089
imp 22090 89
imp 21381 22091
s 19878
+ 22093 1
= 22094 5
imp 22095 89
all 22096
imp 22097 89
imp 4235 22098
all 22099
spec 4060 51 4386
spec 22100 17 22101
spec 22092 1 22102
mp 21334 22103 4386
subst 379 19878 168 22085 22104
subst 379 168 5 22084 22105
intro 22106
intro 22107
gen 22108
gen 22109
gen 22110
mp 22082 22083 22111
imp 22056 3991
imp 22113 89
imp 22114 89
imp 3560 22115
imp 22116 89
imp 22117 89
all 22118
imp 22119 89
imp 22120 89
all 22121
imp 22122 89
imp 22123 89
all 22124
imp 22125 89
imp 22126 186
imp 17962 22127
all 22128
all 22129
imp 22074 22130
all 22131
s 3749
+ 22133 1
= 22134 3562
imp 22135 89
all 22136
imp 22137 89
+ 3567 3749
= 112 22139
imp 22140 89
all 22141
imp 22142 89
imp 22143 89
imp 22138 22144
imp 22145 89
imp 22146 3690
imp 22147 89
imp 22148 89
imp 3560 22149
imp 22150 89
imp 22151 89
all 22152
imp 22153 89
imp 22154 89
all 22155
imp 22156 89
imp 22157 89
all 22158
imp 22159 89
imp 22160 186
imp 6650 22161
all 22162
all 22163
ind 22074
imp 3762 3731
imp 22166 89
imp 22167 89
imp 3560 22168
imp 22169 89
imp 22170 89
all 22171
imp 22172 89
imp 22173 89
all 22174
imp 22175 89
imp 22176 89
all 22177
imp 22178 89
imp 3805 3731
imp 22180 89
imp 22181 89
imp 3560 22182
imp 22183 89
imp 22184 89
all 22185
imp 22186 89
imp 22187 89
all 22188
imp 22189 89
imp 22190 89
all 22191
imp 22192 89
imp 22193 16351
imp 15691 22194
imp 6694 3731
imp 22196 89
imp 22197 89
imp 3560 22198
imp 22199 89
imp 22200 89
all 22201
imp 22202 89
imp 22203 89
all 22204
imp 22205 89
imp 22206 89
all 22207
imp 22208 89
imp 22209 186
imp 18003 22210
all 22211
imp 7081 3820
imp 22213 89
imp 22214 89
imp 3560 22215
imp 22216 89
imp 22217 89
all 22218
imp 22219 89
imp 22220 89
all 22221
imp 22222 89
imp 22223 89
all 22224
imp 22225 89
imp 22226 186
imp 18034 22227
all 22228
all 22229
spec 22230 51 4386
spec 22212 5 22231
spec 22195 1 22232
mp 15674 22233 18073
imp 22056 3690
imp 22235 89
imp 22236 89
imp 3560 22237
imp 22238 89
imp 22239 89
all 22240
imp 22241 89
imp 22242 89
all 22243
imp 22244 89
imp 22245 89
all 22246
imp 22247 89
imp 22248 22193
spec 3747 168 4386
spec 22249 1 22250
mp 22160 22251 4386
mp 22179 22234 22252
intro 22253
intro 22254
gen 22255
gen 22256
mp 22164 22165 22257
s 6883
+ 22259 1
= 22260 3562
imp 22261 89
all 22262
imp 22263 89
+ 3567 6883
= 112 22265
imp 22266 89
all 22267
imp 22268 89
imp 22269 89
imp 22264 22270
imp 22271 89
imp 22272 4187
imp 22273 89
imp 22274 89
imp 3560 22275
imp 22276 89
imp 22277 89
all 22278
imp 22279 89
imp 22280 89
all 22281
imp 22282 89
imp 22283 89
all 22284
imp 22285 89
imp 7081 16440
imp 22287 89
imp 22288 89
imp 3560 22289
imp 22290 89
imp 22291 89
all 22292
imp 22293 89
imp 22294 89
all 22295
imp 22296 89
imp 22297 89
all 22298
imp 22299 89
imp 22300 89
imp 22286 22301
imp 22302 89
imp 22303 89
all 22304
s 6681
+ 22306 1
= 22307 3562
imp 22308 89
all 22309
imp 22310 89
+ 3567 6681
= 112 22312
imp 22313 89
all 22314
imp 22315 89
imp 22316 89
imp 22311 22317
imp 22318 89
imp 22319 9361
imp 22320 89
imp 22321 89
imp 3560 22322
imp 22323 89
imp 22324 89
all 22325
imp 22326 89
imp 22327 89
all 22328
imp 22329 89
imp 22330 89
all 22331
imp 22332 89
imp 22272 17782
imp 22334 89
imp 22335 89
imp 3560 22336
imp 22337 89
imp 22338 89
all 22339
imp 22340 89
imp 22341 89
all 22342
imp 22343 89
imp 22344 89
all 22345
imp 22346 89
s 7113
+ 22348 1
= 22349 3562
imp 22350 89
all 22351
imp 22352 89
+ 3567 7113
= 112 22354
imp 22355 89
all 22356
imp 22357 89
imp 22358 89
imp 22353 22359
imp 22360 89
imp 22361 16512
imp 22362 89
imp 22363 89
imp 3560 22364
imp 22365 89
imp 22366 89
all 22367
imp 22368 89
imp 22369 89
all 22370
imp 22371 89
imp 22372 89
all 22373
imp 22374 89
imp 7126 3874
imp 22376 89
imp 22377 89
imp 3560 22378
imp 22379 89
imp 22380 89
all 22381
imp 22382 89
imp 22383 89
all 22384
imp 22385 89
imp 22386 89
all 22387
imp 22388 89
imp 22389 89
imp 22375 22390
imp 22391 89
imp 22392 89
all 22393
imp 22394 89
imp 22347 22395
imp 22361 3777
imp 22397 89
imp 22398 89
imp 3560 22399
imp 22400 89
imp 22401 89
all 22402
imp 22403 89
imp 22404 89
all 22405
imp 22406 89
imp 22407 89
all 22408
imp 22409 89
s 7214
+ 22411 1
= 22412 3562
imp 22413 89
all 22414
imp 22415 89
+ 3567 7214
= 112 22417
imp 22418 89
all 22419
imp 22420 89
imp 22421 89
imp 22416 22422
imp 22423 89
imp 22424 3820
imp 22425 89
imp 22426 89
imp 3560 22427
imp 22428 89
imp 22429 89
all 22430
imp 22431 89
imp 22432 89
all 22433
imp 22434 89
imp 22435 89
all 22436
imp 22437 89
imp 9473 3874
imp 22439 89
imp 22440 89
imp 3560 22441
imp 22442 89
imp 22443 89
all 22444
imp 22445 89
imp 22446 89
all 22447
imp 22448 89
imp 22449 89
all 22450
imp 22451 89
imp 22452 89
imp 22438 22453
imp 22454 89
imp 22455 89
all 22456
imp 22457 89
imp 22410 22458
all 22459
spec 3897 561 4386
spec 22460 112 22461
spec 22396 5 22462
mp 22333 22463 4386
imp 18131 89
all 22465
imp 9473 3609
imp 22467 89
imp 22468 89
imp 3560 22469
imp 22470 89
imp 22471 89
all 22472
imp 22473 89
imp 22474 89
all 22475
imp 22476 89
imp 22477 89
all 22478
imp 22479 89
imp 22480 89
all 22481
imp 22482 89
spec 4015 563 4386
spec 22483 5 22484
= 1361 127
imp 22486 89
all 22487
imp 22488 89
= 1606 17
imp 22490 89
all 22491
imp 22492 89
= 1606 5
imp 22494 89
all 22495
imp 22496 89
imp 108 22497
imp 22493 22498
= 2065 17
imp 22500 89
all 22501
imp 22502 89
= 2065 5
imp 22504 89
all 22505
imp 22506 89
imp 108 22507
imp 22503 22508
all 22509
spec 125 561 4386
spec 22510 1 22511
spec 22499 112 22512
mp 21587 22513 4386
spec 21792 112 21794
mp 102 22515 21796
imp 7126 18257
imp 22517 89
imp 22518 89
imp 3560 22519
imp 22520 89
imp 22521 89
all 22522
imp 22523 89
imp 22524 89
all 22525
imp 22526 89
imp 22527 89
all 22528
imp 22529 89
imp 9473 18308
imp 22531 89
imp 22532 89
imp 3560 22533
imp 22534 89
imp 22535 89
all 22536
imp 22537 89
imp 22538 89
all 22539
imp 22540 89
imp 22541 89
all 22542
imp 22543 89
imp 22544 21890
imp 720 22545
imp 9514 4170
imp 22547 89
imp 22548 89
imp 3560 22549
imp 22550 89
imp 22551 89
all 22552
imp 22553 89
imp 22554 89
all 22555
imp 22556 89
imp 22557 89
all 22558
imp 22559 89
imp 9514 4127
imp 22561 89
imp 22562 89
imp 3560 22563
imp 22564 89
imp 22565 89
all 22566
imp 22567 89
imp 22568 89
all 22569
imp 22570 89
imp 22571 89
all 22572
imp 22573 89
imp 22574 186
imp 22560 22575
imp 22489 22576
all 22577
= 665 364
imp 22579 89
all 22580
imp 22581 89
imp 9555 3948
imp 22583 89
imp 22584 89
imp 3560 22585
imp 22586 89
imp 22587 89
all 22588
imp 22589 89
imp 22590 89
all 22591
imp 22592 89
imp 22593 89
all 22594
imp 22595 89
imp 9555 4187
imp 22597 89
imp 22598 89
imp 3560 22599
imp 22600 89
imp 22601 89
all 22602
imp 22603 89
imp 22604 89
all 22605
imp 22606 89
imp 22607 89
all 22608
imp 22609 89
imp 22610 186
imp 22596 22611
imp 22582 22612
all 22613
all 22614
imp 9763 3948
imp 22616 89
imp 22617 89
imp 3560 22618
imp 22619 89
imp 22620 89
all 22621
imp 22622 89
imp 22623 89
all 22624
imp 22625 89
imp 22626 89
all 22627
imp 22628 89
imp 9763 4127
imp 22630 89
imp 22631 89
imp 3560 22632
imp 22633 89
imp 22634 89
all 22635
imp 22636 89
imp 22637 89
all 22638
imp 22639 89
imp 22640 89
all 22641
imp 22642 89
imp 22643 186
imp 22629 22644
imp 4085 22645
all 22646
all 22647
all 22648
spec 4148 864 4386
spec 22649 5 22650
spec 22615 17 22651
spec 22578 1 22652
spec 22546 112 22653
mp 787 22654 4386
mp 18131 22655 4386
mp 22530 22656 4386
mp 15466 22516 22657
mp 363 22514 22658
intro 22659
imp 22361 21800
imp 22661 89
imp 22662 89
imp 3560 22663
imp 22664 89
imp 22665 89
all 22666
imp 22667 89
imp 22668 89
all 22669
imp 22670 89
imp 22671 89
all 22672
imp 22673 89
imp 9473 21658
imp 22675 89
imp 22676 89
imp 3560 22677
imp 22678 89
imp 22679 89
all 22680
imp 22681 89
imp 22682 89
all 22683
imp 22684 89
imp 22685 89
all 22686
imp 22687 89
imp 22424 16906
imp 22689 89
imp 22690 89
imp 3560 22691
imp 22692 89
imp 22693 89
all 22694
imp 22695 89
imp 22696 89
all 22697
imp 22698 89
imp 22699 89
all 22700
imp 22701 89
imp 22702 21577
imp 22688 22703
imp 9514 21696
imp 22705 89
imp 22706 89
imp 3560 22707
imp 22708 89
imp 22709 89
all 22710
imp 22711 89
imp 22712 89
all 22713
imp 22714 89
imp 22715 89
all 22716
imp 22717 89
s 7412
+ 22719 1
= 22720 3562
imp 22721 89
all 22722
imp 22723 89
+ 3567 7412
= 112 22725
imp 22726 89
all 22727
imp 22728 89
imp 22729 89
imp 22724 22730
imp 22731 89
imp 22732 17031
imp 22733 89
imp 22734 89
imp 3560 22735
imp 22736 89
imp 22737 89
all 22738
imp 22739 89
imp 22740 89
all 22741
imp 22742 89
imp 22743 89
all 22744
imp 22745 89
imp 22746 186
imp 22718 22747
all 22748
spec 22749 17 4386
spec 22704 5 22750
mp 18399 22751 4386
mp 22674 22752 4386
mp 787 22660 22753
intro 22754
imp 4124 7140
imp 22756 89
imp 22757 89
imp 16107 22758
imp 22759 89
imp 22760 89
imp 3560 22761
imp 22762 89
imp 22763 89
all 22764
imp 22765 89
imp 22766 89
all 22767
imp 22768 89
imp 22769 89
all 22770
imp 22771 89
imp 9473 4127
imp 22773 89
imp 22774 89
imp 3560 22775
imp 22776 89
imp 22777 89
all 22778
imp 22779 89
imp 22780 89
all 22781
imp 22782 89
imp 22783 89
all 22784
imp 22785 89
imp 22786 22497
imp 22772 22787
imp 17432 4170
imp 22789 89
imp 22790 89
imp 3560 22791
imp 22792 89
imp 22793 89
all 22794
imp 22795 89
imp 22796 89
all 22797
imp 22798 89
imp 22799 89
all 22800
imp 22801 89
imp 9514 4187
imp 22803 89
imp 22804 89
imp 3560 22805
imp 22806 89
imp 22807 89
all 22808
imp 22809 89
imp 22810 89
all 22811
imp 22812 89
imp 22813 89
all 22814
imp 22815 89
imp 22816 186
imp 22802 22817
all 22818
imp 17475 3948
imp 22820 89
imp 22821 89
imp 3560 22822
imp 22823 89
imp 22824 89
all 22825
imp 22826 89
imp 22827 89
all 22828
imp 22829 89
imp 22830 89
all 22831
imp 22832 89
imp 9555 3820
imp 22834 89
imp 22835 89
imp 3560 22836
imp 22837 89
imp 22838 89
all 22839
imp 22840 89
imp 22841 89
all 22842
imp 22843 89
imp 22844 89
all 22845
imp 22846 89
imp 22847 186
imp 22833 22848
all 22849
all 22850
spec 22851 17 4386
spec 22819 127 22852
spec 22788 1 22853
mp 18288 22854 4386
mp 18131 22855 4386
mp 21587 22755 22856
mp 22489 4386 22857
intro 22858
gen 22859
mp 22466 22485 22860
intro 22861
dne 22862
intro 22863
mp 22300 4386 4386
intro 22865
intro 22866
mp 22302 4386 22867
intro 22868
dne 22869
mp 22300 22864 22870
intro 22871
mp 22286 4386 4386
intro 22873
intro 22874
mp 22302 4386 22875
intro 22876
dne 22877
mp 22286 22872 22878
intro 22879
mp 22303 22880 4386
mp 720 4386 22881
intro 22882
gen 22883
mp 22305 22464 22884
intro 22885
dne 22886
intro 22887
mp 16454 22888 18440
intro 22889
mp 16437 22890 18448
intro 22891
mp 16457 22892 4386
mp 787 4386 22893
intro 22894
gen 22895
mp 16459 18157 22896
intro 22897
dne 22898
intro 22899
intro 22900
gen 22901
gen 22902
intro 22903
gen 22904
mp 22132 22258 22905
intro 22906
gen 22907
mp 22077 22112 22908
mp 4155 22042 22909
intro 22910
imp 4098 17700
imp 22912 89
imp 22913 89
imp 3560 22914
imp 22915 89
imp 22916 89
all 22917
imp 22918 89
imp 22919 89
all 22920
imp 22921 89
imp 22922 89
all 22923
imp 22924 89
imp 22925 186
imp 4112 22926
imp 16044 22927
all 22928
all 22929
all 22930
imp 4147 22931
all 22932
imp 3846 3690
imp 22934 89
imp 22935 89
imp 3560 22936
imp 22937 89
imp 22938 89
all 22939
imp 22940 89
imp 22941 89
all 22942
imp 22943 89
imp 22944 89
all 22945
imp 22946 89
imp 22947 186
imp 4030 22948
imp 21543 22949
all 22950
all 22951
all 22952
ind 4147
mp 22953 22954 21605
imp 15942 4187
imp 22956 89
imp 22957 89
imp 3560 22958
imp 22959 89
imp 22960 89
all 22961
imp 22962 89
imp 22963 89
all 22964
imp 22965 89
imp 22966 89
all 22967
imp 22968 89
imp 22969 89
all 22970
imp 17827 89
all 22972
imp 22973 89
spec 4015 127 4386
spec 22974 112 22975
imp 15942 17721
imp 22977 89
imp 22978 89
imp 3560 22979
imp 22980 89
imp 22981 89
all 22982
imp 22983 89
imp 22984 89
all 22985
imp 22986 89
imp 22987 89
all 22988
imp 22989 89
imp 9461 89
imp 9445 16512
imp 22992 89
imp 22993 89
imp 3560 22994
imp 22995 89
imp 22996 89
all 22997
imp 22998 89
imp 22999 89
all 23000
imp 23001 89
imp 23002 89
all 23003
imp 23004 89
imp 23005 21577
imp 22991 23006
imp 21655 23007
imp 16107 21800
imp 23009 89
imp 23010 89
imp 3560 23011
imp 23012 89
imp 23013 89
all 23014
imp 23015 89
imp 23016 89
all 23017
imp 23018 89
imp 23019 89
all 23020
imp 23021 89
imp 16107 16906
imp 23023 89
imp 23024 89
imp 3560 23025
imp 23026 89
imp 23027 89
all 23028
imp 23029 89
imp 23030 89
all 23031
imp 23032 89
imp 23033 89
all 23034
imp 23035 89
imp 23036 186
imp 23022 23037
imp 21693 23038
all 23039
imp 17432 17031
imp 23041 89
imp 23042 89
imp 3560 23043
imp 23044 89
imp 23045 89
all 23046
imp 23047 89
imp 23048 89
all 23049
imp 23050 89
imp 23051 89
all 23052
imp 23053 89
imp 23054 186
imp 18353 23055
imp 21732 23056
all 23057
all 23058
spec 23059 112 4386
spec 23040 17 23060
spec 23008 1 23061
mp 1220 23062 4386
mp 22990 23063 4386
mp 22969 23064 4386
mp 16351 21637 23065
imp 9387 3871
imp 23067 89
imp 23068 89
imp 15942 23069
imp 23070 89
imp 23071 89
imp 3560 23072
imp 23073 89
imp 23074 89
all 23075
imp 23076 89
imp 23077 89
all 23078
imp 23079 89
imp 23080 89
all 23081
imp 23082 89
imp 9445 21800
imp 23084 89
imp 23085 89
imp 3560 23086
imp 23087 89
imp 23088 89
all 23089
imp 23090 89
imp 23091 89
all 23092
imp 23093 89
imp 23094 89
all 23095
imp 23096 89
imp 9416 3606
imp 23098 89
imp 23099 89
imp 9445 23100
imp 23101 89
imp 23102 89
imp 3560 23103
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
imp 23114 186
imp 23097 23115
imp 16107 16947
imp 23117 89
imp 23118 89
imp 3560 23119
imp 23120 89
imp 23121 89
all 23122
imp 23123 89
imp 23124 89
all 23125
imp 23126 89
imp 23127 89
all 23128
imp 23129 89
imp 9485 3606
imp 23131 89
imp 23132 89
imp 16107 23133
imp 23134 89
imp 23135 89
imp 3560 23136
imp 23137 89
imp 23138 89
all 23139
imp 23140 89
imp 23141 89
all 23142
imp 23143 89
imp 23144 89
all 23145
imp 23146 89
imp 23147 186
imp 23130 23148
all 23149
imp 17432 3991
imp 23151 89
imp 23152 89
imp 3560 23153
imp 23154 89
imp 23155 89
all 23156
imp 23157 89
imp 23158 89
all 23159
imp 23160 89
imp 23161 89
all 23162
imp 23163 89
imp 23164 186
imp 18353 23165
all 23166
all 23167
spec 4080 364 4386
spec 23168 127 23169
spec 23150 1 23170
spec 23116 5 23171
mp 22969 23172 4386
mp 23083 23173 4386
mp 379 21797 23174
mp 204 23066 23175
mp 787 4386 23176
intro 23177
gen 23178
mp 22971 22976 23179
intro 23180
dne 23181
intro 23182
mp 4085 23183 21926
mp 186 4386 23184
intro 23185
imp 4098 18308
imp 23187 89
imp 23188 89
imp 3560 23189
imp 23190 89
imp 23191 89
all 23192
imp 23193 89
imp 23194 89
all 23195
imp 23196 89
imp 23197 89
all 23198
imp 23199 89
imp 4167 6663
imp 23201 89
imp 23202 89
imp 15942 23203
imp 23204 89
imp 23205 89
imp 3560 23206
imp 23207 89
imp 23208 89
all 23209
imp 23210 89
imp 23211 89
all 23212
imp 23213 89
imp 23214 89
all 23215
imp 23216 89
imp 15942 17782
imp 23218 89
imp 23219 89
imp 3560 23220
imp 23221 89
imp 23222 89
all 23223
imp 23224 89
imp 23225 89
all 23226
imp 23227 89
imp 23228 89
all 23229
imp 23230 89
imp 23231 16351
imp 23217 23232
all 23116
imp 16107 3991
imp 23235 89
imp 23236 89
imp 3560 23237
imp 23238 89
imp 23239 89
all 23240
imp 23241 89
imp 23242 89
all 23243
imp 23244 89
imp 23245 89
all 23246
imp 23247 89
imp 23248 186
imp 21889 23249
all 23250
all 23251
spec 4080 127 4386
spec 23252 112 23253
spec 23234 5 23254
spec 23233 1 23255
subst 18171 17 112 4386 4386
mp 23200 23256 23257
mp 22925 23258 4386
subst 787 17 112 4386 23259
mp 186 4386 23260
intro 23261
mp 21608 23186 23262
intro 23263
dne 23264
intro 23265
intro 23266
intro 23267
gen 23268
gen 23269
gen 23270
intro 23271
gen 23272
mp 22933 22955 23273
gen 23274
mp 4149 22911 23275
intro 23276
imp 4005 186
imp 3962 23278
all 23279
all 23280
all 23281
imp 4080 23282
all 23283
imp 3645 3991
imp 23285 89
imp 23286 89
imp 3560 23287
imp 23288 89
imp 23289 89
all 23290
imp 23291 89
imp 23292 89
all 23293
imp 23294 89
imp 23295 89
all 23296
imp 23297 89
imp 23298 186
imp 17893 23299
all 23300
all 23301
all 23302
ind 4080
imp 3645 17700
imp 23305 89
imp 23306 89
imp 3560 23307
imp 23308 89
imp 23309 89
all 23310
imp 23311 89
imp 23312 89
all 23313
imp 23314 89
imp 23315 89
all 23316
imp 23317 89
= 1 4444
imp 23318 23319
spec 3661 168 4386
spec 23320 1 23321
mp 23298 23322 4386
subst 17915 1 816 23323 17935
= 7 888
imp 23325 89
all 23326
imp 23327 89
spec 92 816 4386
subst 23328 168 5 22084 23329
subst 16351 816 1 23324 23330
intro 23331
intro 23332
gen 23333
gen 23334
gen 23335
mp 23303 23304 23336
imp 4098 3874
imp 23338 89
imp 23339 89
imp 3560 23340
imp 23341 89
imp 23342 89
all 23343
imp 23344 89
imp 23345 89
all 23346
imp 23347 89
imp 23348 89
all 23349
imp 23350 89
imp 23351 89
imp 16437 23352
imp 23353 89
imp 23354 89
all 23355
spec 18103 1 18155
mp 4005 23357 4386
imp 16474 104
imp 17765 23359
imp 7126 21800
imp 23361 89
imp 23362 89
imp 3560 23363
imp 23364 89
imp 23365 89
all 23366
imp 23367 89
imp 23368 89
all 23369
imp 23370 89
imp 23371 89
all 23372
imp 23373 89
imp 16526 104
imp 23374 23375
all 23376
imp 9473 3948
imp 23378 89
imp 23379 89
imp 3560 23380
imp 23381 89
imp 23382 89
all 23383
imp 23384 89
imp 23385 89
all 23386
imp 23387 89
imp 23388 89
all 23389
imp 23390 89
imp 18210 104
imp 23391 23392
all 23393
all 23394
spec 4049 561 4386
spec 23395 112 23396
spec 23377 1 23397
spec 23360 17 23398
mp 16437 23399 4386
mp 17735 23400 4386
s 475
+ 23402 1
= 23403 17
imp 23404 89
all 23405
imp 23406 89
= 7 23402
imp 23408 89
all 23409
imp 23410 89
= 169 1156
imp 23412 89
all 23413
imp 23414 89
+ 1156 1
= 23416 5
imp 23417 89
all 23418
imp 23419 89
imp 23420 186
imp 23415 23421
s 128
spec 16354 23423 16355
spec 23422 5 23424
= 8 475
imp 23426 89
all 23427
imp 23428 89
spec 175 1 4386
spec 174 128 23430
+ 1 127
= 23432 128
spec 23427 127 4386
= 1 475
spec 12243 1 12244
refl 128
law 23437
subst 23435 128 23432 23436 23438
mp 23433 23434 23439
intro 23440
mp 23429 23431 23441
mp 23411 23425 23442
imp 17779 23420
= 12382 5
imp 23445 89
all 23446
imp 23447 89
imp 17827 23448
all 23449
spec 4060 127 4386
spec 23450 1 23451
spec 23444 5 23452
mp 23351 23453 4386
mp 23407 23443 23454
subst 423 1 17 23401 23455
intro 23456
mp 23351 4386 4386
intro 23458
intro 23459
mp 23353 4386 23460
intro 23461
dne 23462
mp 23351 23457 23463
intro 23464
mp 23353 4386 18445
intro 23466
dne 23467
mp 16437 23465 23468
intro 23469
mp 23354 23470 4386
mp 787 4386 23471
intro 23472
gen 23473
mp 23356 23358 23474
intro 23475
dne 23476
intro 23477
intro 23478
gen 23479
gen 23480
gen 23481
intro 23482
gen 23483
mp 23284 23337 23484
mp 4081 23277 23485
intro 23486
+ 222 17
s 23488
+ 23489 1
= 23490 5
imp 23491 89
all 23492
imp 23493 89
imp 17600 23494
all 23495
all 23496
imp 4060 23497
all 23498
+ 0 17
s 23500
+ 23501 1
= 23502 5
imp 23503 89
all 23504
imp 23505 89
imp 3659 23506
all 23507
all 23508
ind 4060
+ 0 112
s 23511
+ 23512 1
= 23513 5
imp 23514 89
all 23515
imp 23516 89
= 1 168
imp 17907 23518
spec 3661 5 4386
spec 23519 1 23520
mp 3659 23521 4386
subst 17915 1 6 23522 17935
+ 0 5
s 23524
= 23525 6
= 23501 1
imp 23527 23517
spec 110 23525 4386
spec 23528 6 23529
= 168 1
= 1 20010
= 20010 1
+ 5 0
s 23534
= 21072 193
add0 5
law 23537
refl 23535
law 23539
subst 23536 23534 5 23538 23540
addS 5 0
law 23542
subst 23533 23535 6 23541 23543
refl 20008
law 23545
subst 23532 20008 6 23544 23546
subst 23531 20008 12227 20015 23547
refl 6
law 23549
subst 23518 6 12227 23548 23550
= 23501 193
spec 3 5 4386
refl 23525
law 23554
subst 23552 23524 5 23553 23555
subst 23527 6 20008 23547 23556
subst 23527 20008 12227 20015 23557
subst 23527 12227 6 23551 23558
mp 23526 23530 23559
subst 23517 6 1 23523 23560
intro 23561
gen 23562
gen 23563
mp 23509 23510 23564
+ 222 168
s 23566
+ 23567 1
= 23568 5
imp 23569 89
all 23570
imp 23571 89
imp 3791 23572
all 23573
imp 23496 23574
all 23575
+ 168 0
s 23577
+ 23578 1
= 23579 5
imp 23580 89
all 23581
imp 23582 89
imp 3704 23583
all 23584
ind 23496
+ 6 0
= 1 23577
= 23577 1
+ 12227 0
add0 12227
law 23591
+ 1 0
= 23577 23593
refl 23587
law 23595
subst 23594 6 12227 23548 23596
subst 23589 23590 12227 23592 23597
subst 23588 23587 12227 23598 23596
subst 23533 12227 23587 23599 20015
s 20956
+ 23601 1
= 23602 5
imp 23603 89
all 23604
imp 23605 89
imp 17661 23606
= 722 5
imp 23608 89
all 23609
imp 23610 89
imp 3976 23611
all 23612
spec 23613 51 4386
spec 23607 1 23614
imp 17643 17661
spec 3747 5 4386
spec 23616 1 23617
mp 3704 23618 4386
mp 3745 23615 23619
subst 379 20008 23587 23600 23620
intro 23621
gen 23622
mp 23585 23586 23623
imp 23356 89
imp 4005 23625
imp 6694 3777
imp 23627 89
imp 23628 89
imp 3560 23629
imp 23630 89
imp 23631 89
all 23632
imp 23633 89
imp 23634 89
all 23635
imp 23636 89
imp 23637 89
all 23638
imp 23639 89
imp 22226 18097
imp 23641 89
imp 23642 89
all 23643
imp 23644 89
imp 23640 23645
all 23646
spec 3897 17 4386
spec 23647 5 23648
spec 23626 1 23649
mp 3791 23650 4386
+ 561 222
s 23652
+ 23653 1
= 23654 17
imp 23655 89
all 23656
imp 23657 89
s 20979
+ 23659 1
= 23660 17
imp 23661 89
all 23662
imp 23663 89
= 23654 23659
imp 23665 89
all 23666
imp 23667 89
+ 563 561
s 23669
+ 23670 1
+ 364 17
s 23672
= 23671 23673
imp 23674 89
all 23675
imp 23676 89
+ 23673 1
= 23678 5
imp 23679 89
all 23680
imp 23681 89
= 23671 5
imp 23683 89
all 23684
imp 23685 89
imp 23682 23686
imp 23677 23687
+ 864 563
s 23689
+ 23690 1
= 23691 17
imp 23692 89
all 23693
imp 23694 89
= 23691 5
imp 23696 89
all 23697
imp 23698 89
imp 108 23699
imp 23695 23700
all 23701
s 113
spec 125 23567 4386
spec 23702 23703 23704
spec 23688 5 23705
+ 23652 1
= 23707 20979
imp 23708 89
all 23709
imp 23710 89
+ 23669 1
= 23712 5
imp 23713 89
all 23714
imp 23715 89
= 23671 6
imp 23717 89
all 23718
imp 23719 89
imp 23716 23720
spec 175 23566 4386
spec 23721 113 23722
= 8 20979
imp 23724 89
all 23725
imp 23726 89
= 23707 5
imp 23728 89
all 23729
imp 23730 89
= 23712 17
imp 23732 89
all 23733
imp 23734 89
imp 108 23716
imp 23735 23736
+ 23689 1
= 23738 17
imp 23739 89
all 23740
imp 23741 89
= 23738 5
imp 23743 89
all 23744
imp 23745 89
imp 108 23746
imp 23742 23747
all 23748
spec 125 23566 4386
spec 23749 1 23750
spec 23737 113 23751
+ 561 112
s 23753
+ 23754 1
= 23755 5
imp 23756 89
all 23757
imp 23758 89
= 23707 23754
imp 23760 89
all 23761
imp 23762 89
+ 563 127
s 23764
= 23712 23765
imp 23766 89
all 23767
imp 23768 89
+ 23765 1
= 23770 5
imp 23771 89
all 23772
imp 23773 89
imp 23774 23716
imp 23769 23775
spec 23749 23489 23750
spec 23776 1 23777
= 23566 23489
= 23652 1
imp 23780 23716
spec 110 23566 4386
spec 23781 23489 23782
+ 17 112
+ 51 23784
+ 51 23785
= 1 23754
= 23754 1
+ 23785 51
+ 112 127
+ 51 23790
+ 23791 51
= 23792 1
+ 23784 51
+ 51 23794
+ 23790 51
+ 51 23796
= 23797 216
= 23796 1
+ 17 20916
spec 20930 112 20936
+ 17 20956
+ 112 12240
= 23803 113
= 128 23432
spec 15 112 4386
spec 23805 51 23806
refl 23802
law 23808
subst 23804 20956 20916 23807 23809
+ 23790 1
+ 112 128
= 23811 23812
spec 20982 112 20983
spec 23813 51 23814
subst 23799 23802 23800 23810 23815
subst 23799 23800 23785 23801 23816
refl 23795
law 23818
subst 23798 23794 23785 23817 23819
+ 23791 1
+ 51 23811
= 23821 23822
spec 12231 23784 12232
spec 23823 51 23824
subst 23793 23795 23786 23820 23825
s 23785
= 1 23792
+ 23785 0
s 23829
+ 23791 0
s 23831
= 23832 193
add0 23785
law 23834
refl 23830
law 23836
subst 23833 23829 23785 23835 23837
addS 23785 0
law 23839
subst 23793 23830 23827 23838 23840
refl 23789
law 23842
subst 23828 23789 23827 23841 23843
= 23754 193
= 23753 1
+ 20916 17
+ 12185 112
= 23848 1
+ 51 4051
+ 127 112
+ 51 23851
= 23852 216
spec 23805 17 23806
refl 23850
law 23855
subst 23853 4051 23784 23854 23856
+ 12185 1
+ 51 128
= 23858 23859
spec 12231 112 12232
spec 23860 17 23861
subst 23849 23850 23785 23857 23862
= 23753 20959
= 561 1
= 1 12240
= 12240 1
= 12250 193
add0 112
law 23869
refl 21074
law 23871
subst 23868 21073 112 23870 23872
addS 112 0
law 23874
subst 23867 21074 222 23873 23875
refl 20956
law 23877
subst 23866 20956 222 23876 23878
subst 23865 20956 20916 23807 23879
refl 23488
law 23881
subst 23864 222 20916 23880 23882
subst 23846 23847 23785 23863 23883
refl 23489
law 23885
subst 23845 23488 23785 23884 23886
subst 23788 23827 23789 23844 23887
subst 23788 23789 23786 23826 23888
subst 23787 23489 23786 23889 23886
+ 20916 19878
+ 12185 20916
= 23892 1
+ 112 19878
+ 51 23894
+ 127 20916
+ 51 23896
= 23897 216
= 23896 1
+ 127 216
= 23900 23859
+ 364 8
+ 5 12241
= 23902 23903
all 23904
spec 34 112 4386
spec 23905 51 23906
spec 23901 17 23907
subst 23899 23850 23785 23857 23908
refl 23895
law 23910
subst 23898 23894 23785 23909 23911
spec 23860 19878 23861
subst 23893 23895 23786 23912 23913
+ 20916 168
+ 12185 222
= 23916 23858
refl 23915
law 23918
subst 23917 168 19878 21087 23919
+ 1 222
= 23652 23921
refl 23566
law 23923
subst 23922 222 20916 23880 23924
subst 23780 23915 23891 23920 23925
subst 23780 23891 23786 23914 23926
subst 23780 23786 23489 23890 23927
mp 23779 23783 23928
mp 23763 23778 23929
imp 16437 23774
spec 23931 1 4386
mp 3834 23932 4386
mp 23759 23930 23933
mp 23731 23752 23934
= 20959 113
spec 23725 112 4386
= 1 20979
spec 23805 1 23806
refl 113
law 23940
subst 23938 113 20959 23939 23941
mp 23936 23937 23942
intro 23943
mp 23727 23935 23944
mp 23711 23723 23945
mp 23668 23706 23946
imp 17693 23682
all 23444
spec 23949 1 4386
spec 23948 5 23950
mp 3888 23951 4386
mp 23664 23947 23952
intro 23953
mp 3888 4386 4386
intro 23955
intro 23956
mp 3890 4386 23957
intro 23958
dne 23959
mp 3888 23954 23960
intro 23961
mp 3834 4386 4386
intro 23963
intro 23964
mp 3890 4386 23965
intro 23966
dne 23967
mp 3834 23962 23968
intro 23969
mp 3891 23970 4386
mp 23658 4386 23971
intro 23972
gen 23973
mp 3893 23651 23974
intro 23975
dne 23976
intro 23977
gen 23978
intro 23979
gen 23980
mp 23576 23624 23981
intro 23982
gen 23983
mp 23499 23565 23984
mp 4061 23487 23985
intro 23986
mp 4050 23987 18467
intro 23988
mp 4016 23989 17871
intro 23990
mp 4011 23991 15316
intro 23992
mp 3945 23993 9345
intro 23994
mp 3942 23995 6632
intro 23996
= 562 127
imp 23998 89
all 23999
imp 24000 89
spec 181 112 4386
= 2 127
imp 24003 89
all 24004
imp 24005 89
= 1361 0
imp 24007 89
all 24008
imp 24009 89
imp 97 21587
imp 24010 24011
all 22499
spec 125 222 4386
spec 24013 0 24014
spec 24012 112 24015
mp 3902 24016 4386
spec 97 112 4386
mp 24006 24017 24018
mp 24001 24002 24019
intro 24020
dne 24021
intro 24022
intro 24023
gen 24024
gen 24025
gen 24026
gen 24027
gen 24028
gen 24029
mp 3910 23997 24030
intro 24031
mp 3898 24032 17585
intro 24033
mp 3748 24034 16422
intro 24035
mp 3662 24036 15656
intro 24037
= 2072 1285
imp 24039 89
all 24040
imp 24041 89
imp 24042 89
imp 1283 24043
imp 24044 89
= 2072 1300
imp 24046 89
all 24047
imp 24048 89
imp 24049 89
imp 1298 24050
imp 24051 89
= 2072 1315
imp 24053 89
all 24054
imp 24055 89
imp 24056 89
imp 1313 24057
imp 24058 89
imp 24059 89
imp 24052 24060
imp 24061 89
imp 24062 89
imp 24045 24063
imp 24064 89
= 2867 2192
imp 24066 89
all 24067
imp 24068 89
imp 24069 89
imp 2191 24070
imp 24071 89
= 2867 2204
imp 24073 89
all 24074
imp 24075 89
imp 24076 89
imp 2203 24077
imp 24078 89
= 2867 2216
imp 24080 89
all 24081
imp 24082 89
imp 24083 89
imp 2215 24084
imp 24085 89
imp 24086 89
imp 24079 24087
imp 24088 89
imp 24089 89
imp 24072 24090
imp 24091 89
imp 24092 89
imp 2008 24093
imp 24094 89
imp 24095 89
all 24096
imp 24097 89
imp 2001 24098
imp 2004 24099
all 24100
= 7835 2243
imp 24102 89
all 24103
imp 24104 89
imp 24105 89
imp 2242 24106
imp 24107 89
= 7835 1891
imp 24109 89
all 24110
imp 24111 89
imp 24112 89
imp 1889 24113
imp 24114 89
= 7835 1906
imp 24116 89
all 24117
imp 24118 89
imp 24119 89
imp 1904 24120
imp 24121 89
imp 24122 89
imp 24115 24123
imp 24124 89
imp 24125 89
imp 24108 24126
imp 24127 89
imp 24128 89
imp 2064 24129
imp 24130 89
imp 24131 89
all 24132
imp 24133 89
= 7835 1876
imp 24135 89
all 24136
imp 24137 89
imp 24138 89
imp 1874 24139
imp 24140 89
= 7835 2263
imp 24142 89
all 24143
imp 24144 89
imp 24145 89
imp 2262 24146
imp 24147 89
= 7835 2275
imp 24149 89
all 24150
imp 24151 89
imp 24152 89
imp 2274 24153
imp 24154 89
imp 24155 89
imp 24148 24156
imp 24157 89
imp 24158 89
imp 24141 24159
imp 24160 89
imp 24161 89
imp 2064 24162
imp 24163 89
imp 24164 89
all 24165
imp 24166 89
imp 24167 89
imp 24134 24168
imp 24169 89
imp 24170 89
all 24171
imp 24172 89
imp 2004 24173
imp 2060 24174
all 24175
all 24176
imp 24177 89
imp 24101 24178
imp 24179 89
imp 24180 89
imp 2003 24181
imp 24182 89
imp 24065 24183
imp 567 24184
all 24185
all 24186
all 24187
all 24188
= 739 3709
imp 24190 89
all 24191
imp 24192 89
imp 24193 89
imp 3708 24194
imp 24195 89
= 739 3851
imp 24197 89
all 24198
imp 24199 89
imp 24200 89
imp 3850 24201
imp 24202 89
= 665 3592
imp 24204 89
all 24205
imp 24206 89
+ 3597 112
= 739 24208
imp 24209 89
all 24210
imp 24211 89
imp 24212 89
imp 24207 24213
imp 24214 89
imp 24215 89
imp 24203 24216
imp 24217 89
imp 24218 89
imp 24196 24219
imp 24220 89
imp 24221 89
imp 24189 24222
imp 24223 89
imp 24224 89
all 24225
imp 24226 89
imp 24227 89
all 24228
imp 24229 89
spec 3621 512 4386
imp 567 2990
all 24232
all 24233
all 24234
all 24235
imp 24236 1851
imp 24237 89
imp 24238 89
all 24239
imp 24240 89
spec 24228 364 4386
imp 3305 3550
all 24243
all 24244
all 24245
all 24246
imp 1328 89
imp 24247 24248
imp 24249 89
spec 24239 112 4386
= 1361 1141
imp 24252 89
all 24253
imp 24254 89
* 8918 1203
s 24256
= 562 24257
imp 24258 89
all 24259
imp 24260 89
* 1 24257
+ 24262 127
= 1440 24263
imp 24264 89
all 24265
imp 24266 89
imp 24267 89
imp 24261 24268
imp 24269 89
* 8935 1203
s 24271
= 665 24272
imp 24273 89
all 24274
imp 24275 89
* 1 24272
+ 24277 112
= 1440 24278
imp 24279 89
all 24280
imp 24281 89
imp 24282 89
imp 24276 24283
imp 24284 89
* 8952 1203
s 24286
= 7 24287
imp 24288 89
all 24289
imp 24290 89
* 1 24287
+ 24292 5
= 1440 24293
imp 24294 89
all 24295
imp 24296 89
imp 24297 89
imp 24291 24298
imp 24299 89
imp 24300 89
imp 24285 24301
imp 24302 89
imp 24303 89
imp 24270 24304
imp 24305 89
imp 4878 23518
imp 15557 2858
imp 24308 89
imp 24309 89
all 24310
imp 24311 89
imp 4878 24312
imp 4944 24313
all 24314
= 364 6
= 7 739
imp 24317 89
all 24318
imp 24319 89
= 4086 2869
imp 24321 89
all 24322
imp 24323 89
+ 2875 690
= 2874 24325
imp 24326 89
all 24327
imp 24328 89
imp 24329 89
imp 24324 24330
imp 24331 89
imp 24332 2917
imp 24333 89
imp 24334 89
imp 24320 24335
imp 24336 89
imp 24337 89
all 24338
imp 24339 89
imp 24320 2968
imp 24341 89
imp 24342 89
all 24343
imp 24344 89
imp 24345 89
imp 24340 24346
imp 24347 89
imp 24348 89
all 24349
imp 24350 89
imp 4944 24351
imp 24316 24352
all 24353
all 24354
imp 24355 89
imp 24315 24356
imp 24357 89
imp 24358 89
imp 24307 24359
imp 24360 89
imp 24306 24361
imp 24255 24362
= 1606 1203
imp 24364 89
all 24365
imp 24366 89
* 1363 1440
s 24368
= 1361 24369
imp 24370 89
all 24371
imp 24372 89
* 1 24369
+ 24374 364
= 2072 24375
imp 24376 89
all 24377
imp 24378 89
imp 24379 89
imp 24373 24380
imp 24381 89
* 1380 1440
s 24383
= 169 24384
imp 24385 89
all 24386
imp 24387 89
* 1 24384
+ 24389 17
= 2072 24390
imp 24391 89
all 24392
imp 24393 89
imp 24394 89
imp 24388 24395
imp 24396 89
* 1397 1440
s 24398
= 7 24399
imp 24400 89
all 24401
imp 24402 89
* 1 24399
+ 24404 5
= 2072 24405
imp 24406 89
all 24407
imp 24408 89
imp 24409 89
imp 24403 24410
imp 24411 89
imp 24412 89
imp 24397 24413
imp 24414 89
imp 24415 89
imp 24382 24416
imp 24417 89
imp 5324 2002
imp 2064 7820
imp 24420 89
imp 24421 89
all 24422
imp 24423 89
imp 2001 24424
imp 5385 24425
all 24426
= 512 6
= 7 1141
imp 24429 89
all 24430
imp 24431 89
= 7127 7830
imp 24433 89
all 24434
imp 24435 89
+ 7836 739
= 7835 24437
imp 24438 89
all 24439
imp 24440 89
imp 24441 89
imp 24436 24442
imp 24443 89
imp 24444 7878
imp 24445 89
imp 24446 89
imp 24432 24447
imp 24448 89
imp 24449 89
all 24450
imp 24451 89
imp 24432 7929
imp 24453 89
imp 24454 89
all 24455
imp 24456 89
imp 24457 89
imp 24452 24458
imp 24459 89
imp 24460 89
all 24461
imp 24462 89
imp 2004 24463
imp 24428 24464
all 24465
all 24466
imp 24467 89
imp 24427 24468
imp 24469 89
imp 24470 89
imp 24419 24471
imp 24472 89
imp 24418 24473
imp 24367 24474
all 24475
= 2065 1440
imp 24477 89
all 24478
imp 24479 89
* 1607 2072
s 24481
= 665 24482
imp 24483 89
all 24484
imp 24485 89
* 1 24482
+ 24487 112
= 2389 24488
imp 24489 89
all 24490
imp 24491 89
imp 24492 89
imp 24486 24493
imp 24494 89
* 1624 2072
s 24496
= 169 24497
imp 24498 89
all 24499
imp 24500 89
* 1 24497
+ 24502 17
= 2389 24503
imp 24504 89
all 24505
imp 24506 89
imp 24507 89
imp 24501 24508
imp 24509 89
* 1641 2072
s 24511
= 7 24512
imp 24513 89
all 24514
imp 24515 89
* 1 24512
+ 24517 5
= 2389 24518
imp 24519 89
all 24520
imp 24521 89
imp 24522 89
imp 24516 24523
imp 24524 89
imp 24525 89
imp 24510 24526
imp 24527 89
imp 24528 89
imp 24495 24529
imp 24530 89
imp 24320 8059
imp 24532 89
imp 24533 89
all 24534
imp 24535 89
imp 2001 24536
imp 2004 24537
all 24538
= 7 1203
imp 24540 89
all 24541
imp 24542 89
imp 24543 8120
imp 24544 89
imp 24545 89
all 24546
imp 24547 89
imp 24543 8168
imp 24549 89
imp 24550 89
all 24551
imp 24552 89
imp 24553 89
imp 24548 24554
imp 24555 89
imp 24556 89
all 24557
imp 24558 89
imp 2004 24559
imp 2060 24560
all 24561
all 24562
imp 24563 89
imp 24539 24564
imp 24565 89
imp 24566 89
imp 2003 24567
imp 24568 89
imp 24531 24569
imp 24480 24570
all 24571
all 24572
= 562 2072
imp 24574 89
all 24575
imp 24576 89
imp 24577 8445
all 24578
all 24579
all 24580
spec 24581 112 4386
spec 24573 17 24582
spec 24476 5 24583
spec 24363 1 24584
= 4086 739
imp 24586 89
all 24587
imp 24588 89
= 1361 6882
imp 24590 89
all 24591
imp 24592 89
imp 11570 21587
imp 24593 24594
spec 24013 1091 24014
spec 24595 690 24596
mp 3305 24597 4386
mp 24589 24598 4386
mp 3326 24585 24599
mp 3377 24600 4386
intro 24601
intro 24602
gen 24603
gen 24604
gen 24605
gen 24606
mp 24247 4386 24607
mp 1328 24608 4386
intro 24609
mp 24250 24251 24610
intro 24611
mp 24241 24242 24612
intro 24613
mp 24230 24231 24614
intro 24615
intro 24616
intro 24617
intro 24618
gen 24619
gen 24620
gen 24621
gen 24622
gen 24623
gen 24624
gen 24625
mp 3633 24038 24626
intro 24627
= 112 519
imp 24629 89
= 128 690
imp 24631 89
all 24632
imp 24633 89
= 169 11767
imp 24635 89
all 24636
imp 24637 89
imp 9198 1449
imp 24638 24639
all 24640
all 24641
= 169 11883
imp 24643 89
all 24644
imp 24645 89
imp 13388 8216
imp 24646 24647
all 24648
all 24649
= 12241 739
imp 24651 89
all 24652
imp 24653 89
imp 15557 7820
imp 24655 89
imp 24656 89
all 24657
imp 24658 89
imp 4878 24659
imp 4944 24660
all 24661
= 4086 7830
imp 24663 89
all 24664
imp 24665 89
+ 7836 690
= 7835 24667
imp 24668 89
all 24669
imp 24670 89
imp 24671 89
imp 24666 24672
imp 24673 89
imp 24674 7878
imp 24675 89
imp 24676 89
imp 24320 24677
imp 24678 89
imp 24679 89
all 24680
imp 24681 89
imp 24320 7929
imp 24683 89
imp 24684 89
all 24685
imp 24686 89
imp 24687 89
imp 24682 24688
imp 24689 89
imp 24690 89
all 24691
imp 24692 89
imp 4944 24693
imp 24316 24694
all 24695
all 24696
imp 24697 89
imp 24662 24698
imp 24699 89
imp 24700 89
imp 24307 24701
imp 24702 89
imp 15557 3420
imp 24704 89
imp 24705 89
all 24706
imp 24707 89
imp 4878 24708
imp 4944 24709
all 24710
= 4086 3430
imp 24712 89
all 24713
imp 24714 89
+ 3435 690
= 2867 24716
imp 24717 89
all 24718
imp 24719 89
imp 24720 89
imp 24715 24721
imp 24722 89
imp 24723 3477
imp 24724 89
imp 24725 89
imp 24320 24726
imp 24727 89
imp 24728 89
all 24729
imp 24730 89
imp 24320 3528
imp 24732 89
imp 24733 89
all 24734
imp 24735 89
imp 24736 89
imp 24731 24737
imp 24738 89
imp 24739 89
all 24740
imp 24741 89
imp 4944 24742
imp 24316 24743
all 24744
all 24745
imp 24746 89
imp 24711 24747
imp 24748 89
imp 24749 89
imp 24307 24750
imp 24751 89
imp 24703 24752
imp 24654 24753
imp 24650 24754
* 1191 1440
= 169 24756
imp 24757 89
all 24758
imp 24759 89
imp 13821 9198
imp 24760 24761
all 24762
all 24763
= 12310 1141
imp 24765 89
all 24766
imp 24767 89
imp 2064 8059
imp 24769 89
imp 24770 89
all 24771
imp 24772 89
imp 2001 24773
imp 5385 24774
all 24775
= 7127 8069
imp 24777 89
all 24778
imp 24779 89
+ 8075 739
= 8074 24781
imp 24782 89
all 24783
imp 24784 89
imp 24785 89
imp 24780 24786
imp 24787 89
imp 24788 8117
imp 24789 89
imp 24790 89
imp 24432 24791
imp 24792 89
imp 24793 89
all 24794
imp 24795 89
imp 24432 8168
imp 24797 89
imp 24798 89
all 24799
imp 24800 89
imp 24801 89
imp 24796 24802
imp 24803 89
imp 24804 89
all 24805
imp 24806 89
imp 2004 24807
imp 24428 24808
all 24809
all 24810
imp 24811 89
imp 24776 24812
imp 24813 89
imp 24814 89
imp 24419 24815
imp 24816 89
imp 2064 2858
imp 24818 89
imp 24819 89
all 24820
imp 24821 89
imp 2001 24822
imp 5385 24823
all 24824
= 7127 2869
imp 24826 89
all 24827
imp 24828 89
+ 2875 739
= 2874 24830
imp 24831 89
all 24832
imp 24833 89
imp 24834 89
imp 24829 24835
imp 24836 89
imp 24837 2917
imp 24838 89
imp 24839 89
imp 24432 24840
imp 24841 89
imp 24842 89
all 24843
imp 24844 89
imp 24432 2968
imp 24846 89
imp 24847 89
all 24848
imp 24849 89
imp 24850 89
imp 24845 24851
imp 24852 89
imp 24853 89
all 24854
imp 24855 89
imp 2004 24856
imp 24428 24857
all 24858
all 24859
imp 24860 89
imp 24825 24861
imp 24862 89
imp 24863 89
imp 24419 24864
imp 24865 89
imp 24817 24866
imp 24768 24867
imp 24764 24868
all 24869
* 1191 2072
= 169 24871
imp 24872 89
all 24873
imp 24874 89
imp 13848 13388
imp 24875 24876
all 24877
all 24878
+ 519 1
= 24880 1203
imp 24881 89
all 24882
imp 24883 89
imp 24320 8314
imp 24885 89
imp 24886 89
all 24887
imp 24888 89
imp 2001 24889
imp 2004 24890
all 24891
imp 24543 8375
imp 24893 89
imp 24894 89
all 24895
imp 24896 89
imp 24543 8423
imp 24898 89
imp 24899 89
all 24900
imp 24901 89
imp 24902 89
imp 24897 24903
imp 24904 89
imp 24905 89
all 24906
imp 24907 89
imp 2004 24908
imp 2060 24909
all 24910
all 24911
imp 24912 89
imp 24892 24913
imp 24914 89
imp 24915 89
imp 2003 24916
imp 24917 89
imp 24320 7820
imp 24919 89
imp 24920 89
all 24921
imp 24922 89
imp 2001 24923
imp 2004 24924
all 24925
imp 24543 7881
imp 24927 89
imp 24928 89
all 24929
imp 24930 89
imp 24543 7929
imp 24932 89
imp 24933 89
all 24934
imp 24935 89
imp 24936 89
imp 24931 24937
imp 24938 89
imp 24939 89
all 24940
imp 24941 89
imp 2004 24942
imp 2060 24943
all 24944
all 24945
imp 24946 89
imp 24926 24947
imp 24948 89
imp 24949 89
imp 2003 24950
imp 24951 89
imp 24918 24952
imp 24884 24953
imp 24879 24954
all 24955
all 24956
* 1191 2389
= 169 24958
imp 24959 89
all 24960
imp 24961 89
* 168 7835
s 24963
= 7 24964
imp 24965 89
all 24966
imp 24967 89
* 1 24964
+ 24969 5
= 8074 24970
imp 24971 89
all 24972
imp 24973 89
imp 24974 89
imp 24968 24975
imp 24976 89
imp 24977 13821
imp 24962 24978
all 24979
all 24980
= 128 1440
imp 24982 89
all 24983
imp 24984 89
imp 14392 8189
imp 24985 24986
imp 24981 24987
all 24988
all 24989
all 24990
* 168 8074
s 24992
= 7 24993
imp 24994 89
all 24995
imp 24996 89
* 1 24993
+ 24998 5
= 8329 24999
imp 25000 89
all 25001
imp 25002 89
imp 25003 89
imp 24997 25004
imp 25005 89
imp 25006 13848
imp 1196 25007
all 25008
all 25009
imp 14649 8444
imp 1732 25011
imp 25010 25012
all 25013
all 25014
all 25015
all 25016
* 168 8329
s 25018
= 7 25019
imp 25020 89
all 25021
imp 25022 89
* 1 25019
+ 25024 5
= 8532 25025
imp 25026 89
all 25027
imp 25028 89
imp 25029 89
imp 25023 25030
imp 25031 89
= 8074 741
imp 25033 89
all 25034
imp 25035 89
imp 25036 89
imp 738 25037
imp 25038 89
imp 25032 25039
imp 1196 25040
all 25041
all 25042
= 8074 2192
imp 25044 89
all 25045
imp 25046 89
imp 25047 89
imp 2191 25048
imp 25049 89
= 8074 2204
imp 25051 89
all 25052
imp 25053 89
imp 25054 89
imp 2203 25055
imp 25056 89
= 8074 2216
imp 25058 89
all 25059
imp 25060 89
imp 25061 89
imp 2215 25062
imp 25063 89
imp 25064 89
imp 25057 25065
imp 25066 89
imp 25067 89
imp 25050 25068
imp 25069 89
imp 25070 89
imp 2008 25071
imp 25072 89
imp 25073 89
all 25074
imp 25075 89
imp 2001 25076
imp 2004 25077
all 25078
= 8532 2243
imp 25080 89
all 25081
imp 25082 89
imp 25083 89
imp 2242 25084
imp 25085 89
= 8532 1891
imp 25087 89
all 25088
imp 25089 89
imp 25090 89
imp 1889 25091
imp 25092 89
= 8532 1906
imp 25094 89
all 25095
imp 25096 89
imp 25097 89
imp 1904 25098
imp 25099 89
imp 25100 89
imp 25093 25101
imp 25102 89
imp 25103 89
imp 25086 25104
imp 25105 89
imp 25106 89
imp 2064 25107
imp 25108 89
imp 25109 89
all 25110
imp 25111 89
= 8532 1876
imp 25113 89
all 25114
imp 25115 89
imp 25116 89
imp 1874 25117
imp 25118 89
= 8532 2263
imp 25120 89
all 25121
imp 25122 89
imp 25123 89
imp 2262 25124
imp 25125 89
= 8532 2275
imp 25127 89
all 25128
imp 25129 89
imp 25130 89
imp 2274 25131
imp 25132 89
imp 25133 89
imp 25126 25134
imp 25135 89
imp 25136 89
imp 25119 25137
imp 25138 89
imp 25139 89
imp 2064 25140
imp 25141 89
imp 25142 89
all 25143
imp 25144 89
imp 25145 89
imp 25112 25146
imp 25147 89
imp 25148 89
all 25149
imp 25150 89
imp 2004 25151
imp 2060 25152
all 25153
all 25154
imp 25155 89
imp 25079 25156
imp 25157 89
imp 25158 89
imp 2003 25159
imp 25160 89
imp 15015 25161
imp 1732 25162
imp 25043 25163
all 25164
all 25165
all 25166
all 25167
all 25168
* 168 8532
s 25170
= 7 25171
imp 25172 89
all 25173
imp 25174 89
* 1 25171
+ 25176 5
= 14534 25177
imp 25178 89
all 25179
imp 25180 89
imp 25181 89
imp 25175 25182
imp 25183 89
imp 25184 748
imp 1196 25185
all 25186
all 25187
= 169 14529
imp 25189 89
all 25190
imp 25191 89
+ 14535 17
= 14534 25193
imp 25194 89
all 25195
imp 25196 89
imp 25197 89
imp 25192 25198
imp 25199 89
= 793 14545
imp 25201 89
all 25202
imp 25203 89
+ 14550 51
= 14534 25205
imp 25206 89
all 25207
imp 25208 89
imp 25209 89
imp 25204 25210
imp 25211 89
= 665 14560
imp 25213 89
all 25214
imp 25215 89
+ 14565 112
= 14534 25217
imp 25218 89
all 25219
imp 25220 89
imp 25221 89
imp 25216 25222
imp 25223 89
imp 25224 89
imp 25212 25225
imp 25226 89
imp 25227 89
imp 25200 25228
imp 25229 89
imp 25230 89
imp 2008 25231
imp 25232 89
imp 25233 89
all 25234
imp 25235 89
imp 2001 25236
imp 2004 25237
all 25238
* 1738 14900
s 25240
= 2065 25241
imp 25242 89
all 25243
imp 25244 89
* 1 25241
+ 25246 519
= 15104 25247
imp 25248 89
all 25249
imp 25250 89
imp 25251 89
imp 25245 25252
imp 25253 89
* 1755 14900
s 25255
= 665 25256
imp 25257 89
all 25258
imp 25259 89
* 1 25256
+ 25261 112
= 15104 25262
imp 25263 89
all 25264
imp 25265 89
imp 25266 89
imp 25260 25267
imp 25268 89
* 1772 14900
s 25270
= 169 25271
imp 25272 89
all 25273
imp 25274 89
* 1 25271
+ 25276 17
= 15104 25277
imp 25278 89
all 25279
imp 25280 89
imp 25281 89
imp 25275 25282
imp 25283 89
imp 25284 89
imp 25269 25285
imp 25286 89
imp 25287 89
imp 25254 25288
imp 25289 89
imp 25290 89
imp 2064 25291
imp 25292 89
imp 25293 89
all 25294
imp 25295 89
= 562 25241
imp 25297 89
all 25298
imp 25299 89
+ 25246 127
= 15104 25301
imp 25302 89
all 25303
imp 25304 89
imp 25305 89
imp 25300 25306
imp 25307 89
= 169 25256
imp 25309 89
all 25310
imp 25311 89
+ 25261 17
= 15104 25313
imp 25314 89
all 25315
imp 25316 89
imp 25317 89
imp 25312 25318
imp 25319 89
= 1361 25271
imp 25321 89
all 25322
imp 25323 89
+ 25276 364
= 15104 25325
imp 25326 89
all 25327
imp 25328 89
imp 25329 89
imp 25324 25330
imp 25331 89
imp 25332 89
imp 25320 25333
imp 25334 89
imp 25335 89
imp 25308 25336
imp 25337 89
imp 25338 89
imp 2064 25339
imp 25340 89
imp 25341 89
all 25342
imp 25343 89
imp 25344 89
imp 25296 25345
imp 25346 89
imp 25347 89
all 25348
imp 25349 89
imp 2004 25350
imp 2060 25351
all 25352
all 25353
imp 25354 89
imp 25239 25355
imp 25356 89
imp 25357 89
imp 2003 25358
imp 25359 89
imp 25360 2310
imp 1732 25361
imp 25188 25362
all 25363
all 25364
all 25365
all 25366
all 25367
all 25368
= 14900 1205
imp 25370 89
all 25371
imp 25372 89
imp 25373 89
imp 1202 25374
imp 25375 89
imp 25376 748
imp 1196 25377
all 25378
all 25379
= 14900 2013
imp 25381 89
all 25382
imp 25383 89
imp 25384 89
imp 2012 25385
imp 25386 89
= 14900 2025
imp 25388 89
all 25389
imp 25390 89
imp 25391 89
imp 2024 25392
imp 25393 89
= 14900 2037
imp 25395 89
all 25396
imp 25397 89
imp 25398 89
imp 2036 25399
imp 25400 89
imp 25401 89
imp 25394 25402
imp 25403 89
imp 25404 89
imp 25387 25405
imp 25406 89
imp 25407 89
imp 2008 25408
imp 25409 89
imp 25410 89
all 25411
imp 25412 89
imp 2001 25413
imp 2004 25414
all 25415
v n24
= 25417 2074
imp 25418 89
all 25419
imp 25420 89
imp 25421 89
imp 2071 25422
imp 25423 89
= 25417 2089
imp 25425 89
all 25426
imp 25427 89
imp 25428 89
imp 2087 25429
imp 25430 89
= 25417 2104
imp 25432 89
all 25433
imp 25434 89
imp 25435 89
imp 2102 25436
imp 25437 89
imp 25438 89
imp 25431 25439
imp 25440 89
imp 25441 89
imp 25424 25442
imp 25443 89
imp 25444 89
imp 2064 25445
imp 25446 89
imp 25447 89
all 25448
imp 25449 89
= 25417 2128
imp 25451 89
all 25452
imp 25453 89
imp 25454 89
imp 2127 25455
imp 25456 89
= 25417 2140
imp 25458 89
all 25459
imp 25460 89
imp 25461 89
imp 2139 25462
imp 25463 89
= 25417 2152
imp 25465 89
all 25466
imp 25467 89
imp 25468 89
imp 2151 25469
imp 25470 89
imp 25471 89
imp 25464 25472
imp 25473 89
imp 25474 89
imp 25457 25475
imp 25476 89
imp 25477 89
imp 2064 25478
imp 25479 89
imp 25480 89
all 25481
imp 25482 89
imp 25483 89
imp 25450 25484
imp 25485 89
imp 25486 89
all 25487
imp 25488 89
imp 2004 25489
imp 2060 25490
all 25491
all 25492
imp 25493 89
imp 25416 25494
imp 25495 89
imp 25496 89
imp 2003 25497
imp 25498 89
imp 25499 2310
imp 1732 25500
imp 25380 25501
all 25502
all 25503
all 25504
all 25505
all 25506
all 25507
all 25508
spec 2321 1203 4386
spec 25509 1141 25510
spec 25369 739 25511
spec 25169 690 25512
spec 25017 519 25513
spec 24991 112 25514
spec 24957 17 25515
spec 24870 5 25516
spec 24755 1 25517
mp 24642 25518 4386
= 128 561
imp 25520 89
all 25521
imp 25522 89
= 12241 563
imp 25524 89
all 25525
imp 25526 89
= 12241 5
imp 25528 89
all 25529
imp 25530 89
imp 21587 25531
imp 25527 25532
= 12310 17
imp 25534 89
all 25535
imp 25536 89
= 12310 5
imp 25538 89
all 25539
imp 25540 89
imp 108 25541
imp 25537 25542
all 25543
spec 125 112 4386
spec 25544 222 25545
spec 25533 519 25546
spec 102 112 4386
mp 25523 25547 25548
mp 3121 25549 4386
mp 24634 25519 25550
= 1361 739
imp 25552 89
all 25553
imp 25554 89
* 8918 1440
s 25556
= 562 25557
imp 25558 89
all 25559
imp 25560 89
* 1 25557
+ 25562 127
= 2072 25563
imp 25564 89
all 25565
imp 25566 89
imp 25567 89
imp 25561 25568
imp 25569 89
* 8935 1440
s 25571
= 665 25572
imp 25573 89
all 25574
imp 25575 89
* 1 25572
+ 25577 112
= 2072 25578
imp 25579 89
all 25580
imp 25581 89
imp 25582 89
imp 25576 25583
imp 25584 89
* 8952 1440
s 25586
= 7 25587
imp 25588 89
all 25589
imp 25590 89
* 1 25587
+ 25592 5
= 2072 25593
imp 25594 89
all 25595
imp 25596 89
imp 25597 89
imp 25591 25598
imp 25599 89
imp 25600 89
imp 25585 25601
imp 25602 89
imp 25603 89
imp 25570 25604
imp 25605 89
imp 25606 24703
imp 25555 25607
= 1606 1141
imp 25609 89
all 25610
imp 25611 89
* 1363 2072
s 25613
= 1361 25614
imp 25615 89
all 25616
imp 25617 89
* 1 25614
+ 25619 364
= 2389 25620
imp 25621 89
all 25622
imp 25623 89
imp 25624 89
imp 25618 25625
imp 25626 89
* 1380 2072
s 25628
= 169 25629
imp 25630 89
all 25631
imp 25632 89
* 1 25629
+ 25634 17
= 2389 25635
imp 25636 89
all 25637
imp 25638 89
imp 25639 89
imp 25633 25640
imp 25641 89
* 1397 2072
s 25643
= 7 25644
imp 25645 89
all 25646
imp 25647 89
* 1 25644
+ 25649 5
= 2389 25650
imp 25651 89
all 25652
imp 25653 89
imp 25654 89
imp 25648 25655
imp 25656 89
imp 25657 89
imp 25642 25658
imp 25659 89
imp 25660 89
imp 25627 25661
imp 25662 89
imp 25663 24817
imp 25612 25664
all 25665
= 2065 1203
imp 25667 89
all 25668
imp 25669 89
* 1607 2389
s 25671
= 665 25672
imp 25673 89
all 25674
imp 25675 89
* 1 25672
+ 25677 112
= 2867 25678
imp 25679 89
all 25680
imp 25681 89
imp 25682 89
imp 25676 25683
imp 25684 89
* 1624 2389
s 25686
= 169 25687
imp 25688 89
all 25689
imp 25690 89
* 1 25687
+ 25692 17
= 2867 25693
imp 25694 89
all 25695
imp 25696 89
imp 25697 89
imp 25691 25698
imp 25699 89
* 1641 2389
s 25701
= 7 25702
imp 25703 89
all 25704
imp 25705 89
* 1 25702
+ 25707 5
= 2867 25708
imp 25709 89
all 25710
imp 25711 89
imp 25712 89
imp 25706 25713
imp 25714 89
imp 25715 89
imp 25700 25716
imp 25717 89
imp 25718 89
imp 25685 25719
imp 25720 89
imp 25721 24918
imp 25670 25722
all 25723
all 25724
= 562 1440
imp 25726 89
all 25727
imp 25728 89
imp 25729 14393
all 25730
all 25731
all 25732
spec 25733 112 4386
spec 25725 17 25734
spec 25666 5 25735
spec 25608 1 25736
mp 3121 25737 4386
* 8918 1141
s 25739
= 562 25740
imp 25741 89
all 25742
imp 25743 89
* 1 25740
+ 25745 127
= 1203 25746
imp 25747 89
all 25748
imp 25749 89
imp 25750 89
imp 25744 25751
imp 25752 89
* 8935 1141
s 25754
= 665 25755
imp 25756 89
all 25757
imp 25758 89
* 1 25755
+ 25760 112
= 1203 25761
imp 25762 89
all 25763
imp 25764 89
imp 25765 89
imp 25759 25766
imp 25767 89
* 8952 1141
s 25769
= 7 25770
imp 25771 89
all 25772
imp 25773 89
* 1 25770
+ 25775 5
= 1203 25776
imp 25777 89
all 25778
imp 25779 89
imp 25780 89
imp 25774 25781
imp 25782 89
imp 25783 89
imp 25768 25784
imp 25785 89
imp 25786 89
imp 25753 25787
imp 25788 89
imp 25789 25606
imp 25555 25790
imp 24650 25791
* 1363 1203
s 25793
= 1361 25794
imp 25795 89
all 25796
imp 25797 89
* 1 25794
+ 25799 364
= 1440 25800
imp 25801 89
all 25802
imp 25803 89
imp 25804 89
imp 25798 25805
imp 25806 89
* 1380 1203
s 25808
= 169 25809
imp 25810 89
all 25811
imp 25812 89
* 1 25809
+ 25814 17
= 1440 25815
imp 25816 89
all 25817
imp 25818 89
imp 25819 89
imp 25813 25820
imp 25821 89
* 1397 1203
s 25823
= 7 25824
imp 25825 89
all 25826
imp 25827 89
* 1 25824
+ 25829 5
= 1440 25830
imp 25831 89
all 25832
imp 25833 89
imp 25834 89
imp 25828 25835
imp 25836 89
imp 25837 89
imp 25822 25838
imp 25839 89
imp 25840 89
imp 25807 25841
imp 25842 89
imp 25843 25663
imp 25612 25844
imp 24764 25845
all 25846
* 1607 1440
s 25848
= 665 25849
imp 25850 89
all 25851
imp 25852 89
* 1 25849
+ 25854 112
= 2072 25855
imp 25856 89
all 25857
imp 25858 89
imp 25859 89
imp 25853 25860
imp 25861 89
* 1624 1440
s 25863
= 169 25864
imp 25865 89
all 25866
imp 25867 89
* 1 25864
+ 25869 17
= 2072 25870
imp 25871 89
all 25872
imp 25873 89
imp 25874 89
imp 25868 25875
imp 25876 89
* 1641 1440
s 25878
= 7 25879
imp 25880 89
all 25881
imp 25882 89
* 1 25879
+ 25884 5
= 2072 25885
imp 25886 89
all 25887
imp 25888 89
imp 25889 89
imp 25883 25890
imp 25891 89
imp 25892 89
imp 25877 25893
imp 25894 89
imp 25895 89
imp 25862 25896
imp 25897 89
imp 25898 25721
imp 25670 25899
imp 24879 25900
all 25901
all 25902
imp 8016 14220
imp 25729 25904
imp 24981 25905
all 25906
all 25907
all 25908
imp 8271 14476
imp 1220 25910
imp 25010 25911
all 25912
all 25913
all 25914
all 25915
= 2874 1285
imp 25917 89
all 25918
imp 25919 89
imp 25920 89
imp 1283 25921
imp 25922 89
= 2874 1300
imp 25924 89
all 25925
imp 25926 89
imp 25927 89
imp 1298 25928
imp 25929 89
= 2874 1315
imp 25931 89
all 25932
imp 25933 89
imp 25934 89
imp 1313 25935
imp 25936 89
imp 25937 89
imp 25930 25938
imp 25939 89
imp 25940 89
imp 25923 25941
imp 25942 89
imp 25943 14842
imp 1220 25944
imp 25043 25945
all 25946
all 25947
all 25948
all 25949
all 25950
* 1222 8074
s 25952
= 665 25953
imp 25954 89
all 25955
imp 25956 89
* 1 25953
+ 25958 112
= 8329 25959
imp 25960 89
all 25961
imp 25962 89
imp 25963 89
imp 25957 25964
imp 25965 89
* 1239 8074
s 25967
= 169 25968
imp 25969 89
all 25970
imp 25971 89
* 1 25968
+ 25973 17
= 8329 25974
imp 25975 89
all 25976
imp 25977 89
imp 25978 89
imp 25972 25979
imp 25980 89
* 1256 8074
s 25982
= 7 25983
imp 25984 89
all 25985
imp 25986 89
* 1 25983
+ 25988 5
= 8329 25989
imp 25990 89
all 25991
imp 25992 89
imp 25993 89
imp 25987 25994
imp 25995 89
imp 25996 89
imp 25981 25997
imp 25998 89
imp 25999 89
imp 25966 26000
imp 26001 89
imp 1328 26002
imp 1220 26003
imp 25188 26004
all 26005
all 26006
all 26007
all 26008
all 26009
all 26010
= 8532 1230
imp 26012 89
all 26013
imp 26014 89
imp 26015 89
imp 1228 26016
imp 26017 89
= 8532 1247
imp 26019 89
all 26020
imp 26021 89
imp 26022 89
imp 1245 26023
imp 26024 89
= 8532 1264
imp 26026 89
all 26027
imp 26028 89
imp 26029 89
imp 1262 26030
imp 26031 89
imp 26032 89
imp 26025 26033
imp 26034 89
imp 26035 89
imp 26018 26036
imp 26037 89
imp 1328 26038
imp 1220 26039
imp 25380 26040
all 26041
all 26042
all 26043
all 26044
all 26045
all 26046
all 26047
spec 1351 1203 4386
spec 26048 1141 26049
spec 26011 739 26050
spec 25951 690 26051
spec 25916 519 26052
spec 25909 112 26053
spec 25903 17 26054
spec 25847 5 26055
spec 25792 1 26056
mp 24642 26057 4386
mp 3121 26058 4386
mp 1521 26059 4386
mp 2815 25738 26060
mp 2989 25551 26061
intro 26062
imp 18303 89
imp 26064 21587
imp 25531 26065
spec 210 112 4386
spec 26066 519 26067
= 1361 6
imp 26069 89
all 26070
imp 26071 89
imp 26072 25531
spec 306 112 4386
spec 26073 519 26074
mp 3305 26075 4386
mp 24634 26068 26076
mp 24630 26077 4386
mp 3121 26063 26078
mp 2504 4386 26079
intro 26080
= 665 13605
imp 26082 89
all 26083
imp 26084 89
+ 13610 112
= 1141 26086
imp 26087 89
all 26088
imp 26089 89
imp 26090 89
imp 26085 26091
imp 26092 89
imp 26093 13652
imp 26094 89
= 17 512
= 5 364
= 1 127
imp 26098 89
imp 26097 26099
imp 26100 89
imp 26101 89
imp 26096 26102
imp 26103 89
subst 17915 1 127 4386 17935
imp 4878 5385
= 5 0
= 4086 2098
imp 26108 89
all 26109
imp 26110 89
+ 2103 690
= 2072 26112
imp 26113 89
all 26114
imp 26115 89
imp 26116 89
imp 26111 26117
imp 26118 89
imp 26119 89
imp 3401 26120
imp 26121 89
imp 26122 89
imp 3389 26123
imp 26124 89
imp 26125 89
imp 15557 26126
imp 26127 89
imp 26128 89
all 26129
imp 26130 89
imp 26107 26131
imp 4944 26132
all 26133
= 17 193
= 7236 3460
imp 26136 89
all 26137
imp 26138 89
+ 3465 1141
= 2867 26140
imp 26141 89
all 26142
imp 26143 89
imp 26144 89
imp 26139 26145
imp 26146 89
imp 26147 89
imp 3509 26148
imp 26149 89
imp 26150 89
imp 3497 26151
imp 26152 89
imp 26153 89
imp 24320 26154
imp 26155 89
imp 26156 89
all 26157
imp 26158 89
imp 26159 89
imp 24731 26160
imp 26161 89
imp 26162 89
all 26163
imp 26164 89
imp 26135 26165
imp 24316 26166
all 26167
all 26168
imp 26169 89
imp 26134 26170
imp 26171 89
imp 26172 89
imp 26106 26173
imp 26174 89
subst 18376 5 364 4386 18378
= 364 864
imp 191 26177
= 519 0
imp 26179 26131
imp 194 26180
all 26181
= 17 6
= 690 193
= 1361 3430
imp 26185 89
all 26186
imp 26187 89
+ 3435 364
= 2867 26189
imp 26190 89
all 26191
imp 26192 89
imp 26193 89
imp 26188 26194
imp 26195 89
imp 26196 3477
imp 26197 89
imp 26198 89
imp 24320 26199
imp 26200 89
imp 26201 89
all 26202
imp 26203 89
imp 26204 26160
imp 26205 89
imp 26206 89
all 26207
imp 26208 89
imp 26184 26209
imp 26183 26210
all 26211
all 26212
imp 26213 89
imp 26182 26214
imp 26215 89
imp 26216 89
imp 26178 26217
imp 26218 89
subst 19858 17 512 4386 19860
imp 26179 26177
imp 423 26126
imp 26222 89
imp 26223 89
all 26224
imp 26225 89
imp 26179 26226
imp 26184 26227
all 26228
= 739 6
= 9834 3430
imp 26231 89
all 26232
imp 26233 89
+ 3435 1440
= 2867 26235
imp 26236 89
all 26237
imp 26238 89
imp 26239 89
imp 26234 26240
imp 26241 89
imp 26242 3477
imp 26243 89
imp 26244 89
imp 1736 26245
imp 26246 89
imp 26247 89
all 26248
imp 26249 89
imp 1736 26154
imp 26251 89
imp 26252 89
all 26253
imp 26254 89
imp 26255 89
imp 26250 26256
imp 26257 89
imp 26258 89
all 26259
imp 26260 89
imp 26184 26261
imp 26230 26262
all 26263
all 26264
imp 26265 89
imp 26229 26266
imp 26267 89
imp 26268 89
imp 26221 26269
imp 26270 89
refl 112
law 26272
subst 26098 112 519 4386 26273
subst 26271 519 112 26274 4386
subst 26219 512 17 26220 26275
subst 26175 364 5 26176 26276
subst 24752 127 1 26105 26277
intro 26278
mp 26098 4386 4386
intro 26280
intro 26281
mp 26100 4386 26282
intro 26283
dne 26284
mp 26098 26279 26285
intro 26286
mp 26097 4386 4386
intro 26288
intro 26289
mp 26100 4386 26290
intro 26291
dne 26292
mp 26097 26287 26293
intro 26294
mp 26101 4386 4386
intro 26296
intro 26297
mp 26103 4386 26298
intro 26299
dne 26300
mp 26101 26295 26301
intro 26302
mp 26096 4386 4386
intro 26304
intro 26305
mp 26103 4386 26306
intro 26307
dne 26308
mp 26096 26303 26309
intro 26310
= 2065 13605
imp 26312 89
all 26313
imp 26314 89
+ 13610 519
= 1141 26316
imp 26317 89
all 26318
imp 26319 89
imp 26320 89
imp 26315 26321
imp 26322 89
= 1606 13620
imp 26324 89
all 26325
imp 26326 89
+ 13625 512
= 1141 26328
imp 26329 89
all 26330
imp 26331 89
imp 26332 89
imp 26327 26333
imp 26334 89
= 1361 13635
imp 26336 89
all 26337
imp 26338 89
+ 13640 364
= 1141 26340
imp 26341 89
all 26342
imp 26343 89
imp 26344 89
imp 26339 26345
imp 26346 89
imp 26347 89
imp 26335 26348
imp 26349 89
imp 26350 89
imp 26323 26351
imp 26352 89
= 562 13698
imp 26354 89
all 26355
imp 26356 89
+ 13703 127
= 1203 26358
imp 26359 89
all 26360
imp 26361 89
imp 26362 89
imp 26357 26363
imp 26364 89
= 665 13713
imp 26366 89
all 26367
imp 26368 89
+ 13718 112
= 1203 26370
imp 26371 89
all 26372
imp 26373 89
imp 26374 89
imp 26369 26375
imp 26376 89
= 169 13728
imp 26378 89
all 26379
imp 26380 89
+ 13733 17
= 1203 26382
imp 26383 89
all 26384
imp 26385 89
imp 26386 89
imp 26381 26387
imp 26388 89
imp 26389 89
imp 26377 26390
imp 26391 89
imp 26392 89
imp 26365 26393
imp 26394 89
= 4086 13698
imp 26396 89
all 26397
imp 26398 89
+ 13703 690
= 1203 26400
imp 26401 89
all 26402
imp 26403 89
imp 26404 89
imp 26399 26405
imp 26406 89
= 2065 13713
imp 26408 89
all 26409
imp 26410 89
+ 13718 519
= 1203 26412
imp 26413 89
all 26414
imp 26415 89
imp 26416 89
imp 26411 26417
imp 26418 89
imp 26419 13742
imp 26420 89
imp 26421 89
imp 26407 26422
imp 26423 89
imp 26096 187
imp 26425 89
imp 26426 89
imp 24629 26427
imp 26428 89
imp 26424 26429
imp 26395 26430
* 11768 1203
s 26432
= 1361 26433
imp 26434 89
all 26435
imp 26436 89
* 1 26433
+ 26438 364
= 1440 26439
imp 26440 89
all 26441
imp 26442 89
imp 26443 89
imp 26437 26444
imp 26445 89
* 11785 1203
s 26447
= 562 26448
imp 26449 89
all 26450
imp 26451 89
* 1 26448
+ 26453 127
= 1440 26454
imp 26455 89
all 26456
imp 26457 89
imp 26458 89
imp 26452 26459
imp 26460 89
* 11802 1203
s 26462
= 665 26463
imp 26464 89
all 26465
imp 26466 89
* 1 26463
+ 26468 112
= 1440 26469
imp 26470 89
all 26471
imp 26472 89
imp 26473 89
imp 26467 26474
imp 26475 89
imp 26476 89
imp 26461 26477
imp 26478 89
imp 26479 89
imp 26446 26480
imp 26481 89
= 7127 26433
imp 26483 89
all 26484
imp 26485 89
+ 26438 739
= 1440 26487
imp 26488 89
all 26489
imp 26490 89
imp 26491 89
imp 26486 26492
imp 26493 89
= 169 26448
imp 26495 89
all 26496
imp 26497 89
+ 26453 17
= 1440 26499
imp 26500 89
all 26501
imp 26502 89
imp 26503 89
imp 26498 26504
imp 26505 89
= 7 26463
imp 26507 89
all 26508
imp 26509 89
+ 26468 5
= 1440 26511
imp 26512 89
all 26513
imp 26514 89
imp 26515 89
imp 26510 26516
imp 26517 89
imp 26518 89
imp 26506 26519
imp 26520 89
imp 26521 89
imp 26494 26522
imp 26523 89
= 127 690
= 112 5
imp 17914 89
imp 26526 26527
imp 26528 89
imp 26529 89
imp 26525 26530
imp 26531 89
imp 26524 26532
imp 26482 26533
all 26534
* 11884 1440
s 26536
= 1606 26537
imp 26538 89
all 26539
imp 26540 89
* 1 26537
+ 26542 512
= 2072 26543
imp 26544 89
all 26545
imp 26546 89
imp 26547 89
imp 26541 26548
imp 26549 89
* 11901 1440
s 26551
= 1361 26552
imp 26553 89
all 26554
imp 26555 89
* 1 26552
+ 26557 364
= 2072 26558
imp 26559 89
all 26560
imp 26561 89
imp 26562 89
imp 26556 26563
imp 26564 89
* 11918 1440
s 26566
= 562 26567
imp 26568 89
all 26569
imp 26570 89
* 1 26567
+ 26572 127
= 2072 26573
imp 26574 89
all 26575
imp 26576 89
imp 26577 89
imp 26571 26578
imp 26579 89
imp 26580 89
imp 26565 26581
imp 26582 89
imp 26583 89
imp 26550 26584
imp 26585 89
= 665 26537
imp 26587 89
all 26588
imp 26589 89
+ 26542 112
= 2072 26591
imp 26592 89
all 26593
imp 26594 89
imp 26595 89
imp 26590 26596
imp 26597 89
= 169 26552
imp 26599 89
all 26600
imp 26601 89
+ 26557 17
= 2072 26603
imp 26604 89
all 26605
imp 26606 89
imp 26607 89
imp 26602 26608
imp 26609 89
= 7 26567
imp 26611 89
all 26612
imp 26613 89
+ 26572 5
= 2072 26615
imp 26616 89
all 26617
imp 26618 89
imp 26619 89
imp 26614 26620
imp 26621 89
imp 26622 89
imp 26610 26623
imp 26624 89
imp 26625 89
imp 26598 26626
imp 26627 89
imp 26628 1713
imp 26586 26629
all 26630
all 26631
s 24756
* 26633 2072
s 26634
= 2065 26635
imp 26636 89
all 26637
imp 26638 89
* 1 26635
+ 26640 519
= 2389 26641
imp 26642 89
all 26643
imp 26644 89
imp 26645 89
imp 26639 26646
imp 26647 89
+ 24756 51
s 26649
* 26650 2072
s 26651
= 1606 26652
imp 26653 89
all 26654
imp 26655 89
* 1 26652
+ 26657 512
= 2389 26658
imp 26659 89
all 26660
imp 26661 89
imp 26662 89
imp 26656 26663
imp 26664 89
+ 24756 792
s 26666
* 26667 2072
s 26668
= 562 26669
imp 26670 89
all 26671
imp 26672 89
* 1 26669
+ 26674 127
= 2389 26675
imp 26676 89
all 26677
imp 26678 89
imp 26679 89
imp 26673 26680
imp 26681 89
imp 26682 89
imp 26665 26683
imp 26684 89
imp 26685 89
imp 26648 26686
imp 26687 89
= 665 26635
imp 26689 89
all 26690
imp 26691 89
+ 26640 112
= 2389 26693
imp 26694 89
all 26695
imp 26696 89
imp 26697 89
imp 26692 26698
imp 26699 89
= 169 26652
imp 26701 89
all 26702
imp 26703 89
+ 26657 17
= 2389 26705
imp 26706 89
all 26707
imp 26708 89
imp 26709 89
imp 26704 26710
imp 26711 89
= 7 26669
imp 26713 89
all 26714
imp 26715 89
+ 26674 5
= 2389 26717
imp 26718 89
all 26719
imp 26720 89
imp 26721 89
imp 26716 26722
imp 26723 89
imp 26724 89
imp 26712 26725
imp 26726 89
imp 26727 89
imp 26700 26728
imp 26729 89
= 512 17
= 364 5
imp 26732 1708
imp 26733 89
imp 26734 89
imp 26731 26735
imp 26736 89
imp 26730 26737
imp 26688 26738
all 26739
all 26740
all 26741
s 24871
* 26743 2389
s 26744
= 4086 26745
imp 26746 89
all 26747
imp 26748 89
* 1 26745
+ 26750 690
= 2867 26751
imp 26752 89
all 26753
imp 26754 89
imp 26755 89
imp 26749 26756
imp 26757 89
+ 24871 51
s 26759
* 26760 2389
s 26761
= 1361 26762
imp 26763 89
all 26764
imp 26765 89
* 1 26762
+ 26767 364
= 2867 26768
imp 26769 89
all 26770
imp 26771 89
imp 26772 89
imp 26766 26773
imp 26774 89
+ 24871 792
s 26776
* 26777 2389
s 26778
= 562 26779
imp 26780 89
all 26781
imp 26782 89
* 1 26779
+ 26784 127
= 2867 26785
imp 26786 89
all 26787
imp 26788 89
imp 26789 89
imp 26783 26790
imp 26791 89
imp 26792 89
imp 26775 26793
imp 26794 89
imp 26795 89
imp 26758 26796
imp 26797 89
= 665 26745
imp 26799 89
all 26800
imp 26801 89
+ 26750 112
= 2867 26803
imp 26804 89
all 26805
imp 26806 89
imp 26807 89
imp 26802 26808
imp 26809 89
= 169 26762
imp 26811 89
all 26812
imp 26813 89
+ 26767 17
= 2867 26815
imp 26816 89
all 26817
imp 26818 89
imp 26819 89
imp 26814 26820
imp 26821 89
= 7 26779
imp 26823 89
all 26824
imp 26825 89
+ 26784 5
= 2867 26827
imp 26828 89
all 26829
imp 26830 89
imp 26831 89
imp 26826 26832
imp 26833 89
imp 26834 89
imp 26822 26835
imp 26836 89
imp 26837 89
imp 26810 26838
imp 26839 89
= 519 17
imp 26841 1711
imp 26842 89
imp 26840 26843
imp 26798 26844
all 26845
all 26846
all 26847
all 26848
s 24958
* 26850 2867
s 26851
= 1606 26852
imp 26853 89
all 26854
imp 26855 89
* 1 26852
+ 26857 512
= 2874 26858
imp 26859 89
all 26860
imp 26861 89
imp 26862 89
imp 26856 26863
imp 26864 89
+ 24958 51
s 26866
* 26867 2867
s 26868
= 1361 26869
imp 26870 89
all 26871
imp 26872 89
* 1 26869
+ 26874 364
= 2874 26875
imp 26876 89
all 26877
imp 26878 89
imp 26879 89
imp 26873 26880
imp 26881 89
+ 24958 792
s 26883
* 26884 2867
s 26885
= 562 26886
imp 26887 89
all 26888
imp 26889 89
* 1 26886
+ 26891 127
= 2874 26892
imp 26893 89
all 26894
imp 26895 89
imp 26896 89
imp 26890 26897
imp 26898 89
imp 26899 89
imp 26882 26900
imp 26901 89
imp 26902 89
imp 26865 26903
imp 26904 89
= 665 26852
imp 26906 89
all 26907
imp 26908 89
+ 26857 112
= 2874 26910
imp 26911 89
all 26912
imp 26913 89
imp 26914 89
imp 26909 26915
imp 26916 89
= 169 26869
imp 26918 89
all 26919
imp 26920 89
+ 26874 17
= 2874 26922
imp 26923 89
all 26924
imp 26925 89
imp 26926 89
imp 26921 26927
imp 26928 89
= 7 26886
imp 26930 89
all 26931
imp 26932 89
+ 26891 5
= 2874 26934
imp 26935 89
all 26936
imp 26937 89
imp 26938 89
imp 26933 26939
imp 26940 89
imp 26941 89
imp 26929 26942
imp 26943 89
imp 26944 89
imp 26917 26945
imp 26946 89
imp 26947 1713
imp 26905 26948
all 26949
all 26950
all 26951
all 26952
all 26953
* 1607 2874
s 26955
= 1606 26956
imp 26957 89
all 26958
imp 26959 89
* 1 26956
+ 26961 512
= 7835 26962
imp 26963 89
all 26964
imp 26965 89
imp 26966 89
imp 26960 26967
imp 26968 89
* 1624 2874
s 26970
= 1361 26971
imp 26972 89
all 26973
imp 26974 89
* 1 26971
+ 26976 364
= 7835 26977
imp 26978 89
all 26979
imp 26980 89
imp 26981 89
imp 26975 26982
imp 26983 89
* 1641 2874
s 26985
= 562 26986
imp 26987 89
all 26988
imp 26989 89
* 1 26986
+ 26991 127
= 7835 26992
imp 26993 89
all 26994
imp 26995 89
imp 26996 89
imp 26990 26997
imp 26998 89
imp 26999 89
imp 26984 27000
imp 27001 89
imp 27002 89
imp 26969 27003
imp 27004 89
= 665 26956
imp 27006 89
all 27007
imp 27008 89
+ 26961 112
= 7835 27010
imp 27011 89
all 27012
imp 27013 89
imp 27014 89
imp 27009 27015
imp 27016 89
= 169 26971
imp 27018 89
all 27019
imp 27020 89
+ 26976 17
= 7835 27022
imp 27023 89
all 27024
imp 27025 89
imp 27026 89
imp 27021 27027
imp 27028 89
= 7 26986
imp 27030 89
all 27031
imp 27032 89
+ 26991 5
= 7835 27034
imp 27035 89
all 27036
imp 27037 89
imp 27038 89
imp 27033 27039
imp 27040 89
imp 27041 89
imp 27029 27042
imp 27043 89
imp 27044 89
imp 27017 27045
imp 27046 89
imp 27047 1713
imp 27005 27048
all 27049
all 27050
all 27051
all 27052
all 27053
all 27054
= 8074 1615
imp 27056 89
all 27057
imp 27058 89
imp 27059 89
imp 1613 27060
imp 27061 89
= 8074 1632
imp 27063 89
all 27064
imp 27065 89
imp 27066 89
imp 1630 27067
imp 27068 89
= 8074 1649
imp 27070 89
all 27071
imp 27072 89
imp 27073 89
imp 1647 27074
imp 27075 89
imp 27076 89
imp 27069 27077
imp 27078 89
imp 27079 89
imp 27062 27080
imp 27081 89
= 8074 1667
imp 27083 89
all 27084
imp 27085 89
imp 27086 89
imp 1666 27087
imp 27088 89
= 8074 1679
imp 27090 89
all 27091
imp 27092 89
imp 27093 89
imp 1678 27094
imp 27095 89
= 8074 1691
imp 27097 89
all 27098
imp 27099 89
imp 27100 89
imp 1690 27101
imp 27102 89
imp 27103 89
imp 27096 27104
imp 27105 89
imp 27106 89
imp 27089 27107
imp 27108 89
imp 27109 1713
imp 27082 27110
all 27111
all 27112
all 27113
all 27114
all 27115
all 27116
all 27117
spec 1723 739 4386
spec 27118 690 27119
spec 27055 519 27120
spec 26954 17 27121
spec 26849 5 27122
spec 26742 1 27123
spec 26632 512 27124
spec 26535 364 27125
spec 26431 127 27126
mp 26095 27127 4386
mp 26353 27128 4386
mp 26104 26311 27129
intro 27130
subst 1919 112 519 4386 4386
mp 26095 27131 27132
mp 2504 4386 27133
intro 27134
mp 24630 26081 27135
intro 27136
dne 27137
intro 27138
intro 27139
gen 27140
gen 27141
gen 27142
gen 27143
intro 27144
intro 27145
intro 27146
intro 27147
gen 27148
gen 27149
gen 27150
gen 27151
gen 27152
gen 27153
gen 27154
gen 27155
mp 3322 24628 27156
intro 27157
imp 2764 89
= 12310 127
imp 27160 89
all 27161
imp 21587 89
= 8 364
imp 27164 89
all 27165
imp 27166 89
imp 27163 27167
spec 776 112 4386
spec 27168 364 27169
mp 27159 27170 4386
imp 4878 15318
= 562 1900
imp 27173 89
all 27174
imp 27175 89
+ 1905 127
= 1203 27177
imp 27178 89
all 27179
imp 27180 89
imp 27181 89
imp 27176 27182
imp 27183 89
imp 27184 89
imp 2032 27185
imp 27186 89
imp 27187 89
imp 2020 27188
imp 27189 89
imp 27190 89
imp 15557 27191
imp 27192 89
imp 27193 89
all 27194
imp 27195 89
imp 4878 27196
imp 4944 27197
all 27198
= 4086 2067
imp 27200 89
all 27201
imp 27202 89
+ 2073 690
= 2072 27204
imp 27205 89
all 27206
imp 27207 89
imp 27208 89
imp 27203 27209
imp 27210 89
imp 27211 2115
imp 27212 89
imp 27213 89
imp 24320 27214
imp 27215 89
imp 27216 89
all 27217
imp 27218 89
= 1606 2098
imp 27220 89
all 27221
imp 27222 89
+ 2103 512
= 2072 27224
imp 27225 89
all 27226
imp 27227 89
imp 27228 89
imp 27223 27229
imp 27230 89
imp 27231 89
imp 2147 27232
imp 27233 89
imp 27234 89
imp 2135 27235
imp 27236 89
imp 27237 89
imp 24320 27238
imp 27239 89
imp 27240 89
all 27241
imp 27242 89
imp 27243 89
imp 27219 27244
imp 27245 89
imp 27246 89
all 27247
imp 27248 89
imp 4944 27249
imp 24316 27250
all 27251
all 27252
imp 27253 89
imp 27199 27254
imp 27255 89
imp 27256 89
imp 27172 27257
imp 27258 89
imp 5324 15319
imp 2352 2650
imp 27261 89
imp 27262 89
imp 2337 27263
imp 27264 89
imp 27265 89
imp 423 27266
imp 27267 89
imp 27268 89
all 27269
imp 27270 89
imp 5324 27271
imp 5385 27272
all 27273
= 7127 2384
imp 27275 89
all 27276
imp 27277 89
+ 2390 739
= 2389 27279
imp 27280 89
all 27281
imp 27282 89
imp 27283 89
imp 27278 27284
imp 27285 89
imp 27286 2432
imp 27287 89
imp 27288 89
imp 1736 27289
imp 27290 89
imp 27291 89
all 27292
imp 27293 89
= 2065 2415
imp 27295 89
all 27296
imp 27297 89
+ 2420 519
= 2389 27299
imp 27300 89
all 27301
imp 27302 89
imp 27303 89
imp 27298 27304
imp 27305 89
imp 27306 89
imp 2464 27307
imp 27308 89
imp 27309 89
imp 2452 27310
imp 27311 89
imp 27312 89
imp 1736 27313
imp 27314 89
imp 27315 89
all 27316
imp 27317 89
imp 27318 89
imp 27294 27319
imp 27320 89
imp 27321 89
all 27322
imp 27323 89
imp 5385 27324
imp 24428 27325
all 27326
all 27327
imp 27328 89
imp 27274 27329
imp 27330 89
imp 27331 89
imp 27260 27332
imp 27333 89
= 562 2098
imp 27335 89
all 27336
imp 27337 89
+ 2103 127
= 2072 27339
imp 27340 89
all 27341
imp 27342 89
imp 27343 89
imp 27338 27344
imp 27345 89
imp 27346 89
imp 3401 27347
imp 27348 89
imp 27349 89
imp 3389 27350
imp 27351 89
imp 27352 89
imp 423 27353
imp 27354 89
imp 27355 89
all 27356
imp 27357 89
imp 4878 27358
imp 4944 27359
all 27360
imp 1736 24726
imp 27362 89
imp 27363 89
all 27364
imp 27365 89
= 1606 3460
imp 27367 89
all 27368
imp 27369 89
+ 3465 512
= 2867 27371
imp 27372 89
all 27373
imp 27374 89
imp 27375 89
imp 27370 27376
imp 27377 89
imp 27378 89
imp 3509 27379
imp 27380 89
imp 27381 89
imp 3497 27382
imp 27383 89
imp 27384 89
imp 1736 27385
imp 27386 89
imp 27387 89
all 27388
imp 27389 89
imp 27390 89
imp 27366 27391
imp 27392 89
imp 27393 89
all 27394
imp 27395 89
imp 4944 27396
imp 24316 27397
all 27398
all 27399
imp 27400 89
imp 27361 27401
imp 27402 89
imp 27403 89
imp 27172 27404
imp 27405 89
= 8 512
imp 27407 89
all 27408
imp 27409 89
+ 11652 17
s 27411
* 27412 1141
s 27413
= 7 27414
imp 27415 89
all 27416
imp 27417 89
* 1 27414
+ 27419 5
= 1203 27420
imp 27421 89
all 27422
imp 27423 89
imp 27424 89
imp 27418 27425
imp 27426 89
imp 8216 27427
imp 1357 27428
all 27429
all 27430
= 169 11652
imp 27432 89
all 27433
imp 27434 89
+ 11767 17
s 27436
* 27437 1203
s 27438
= 7 27439
imp 27440 89
all 27441
imp 27442 89
* 1 27439
+ 27444 5
= 1440 27445
imp 27446 89
all 27447
imp 27448 89
imp 27449 89
imp 27443 27450
imp 27451 89
imp 9198 27452
imp 27435 27453
all 27454
all 27455
= 25 519
imp 27457 89
all 27458
imp 27459 89
imp 5324 5322
imp 15466 2858
imp 27462 89
imp 27463 89
all 27464
imp 27465 89
imp 5324 27466
imp 5385 27467
all 27468
imp 2008 24840
imp 27470 89
imp 27471 89
all 27472
imp 27473 89
imp 2008 2968
imp 27475 89
imp 27476 89
all 27477
imp 27478 89
imp 27479 89
imp 27474 27480
imp 27481 89
imp 27482 89
all 27483
imp 27484 89
imp 5385 27485
imp 24428 27486
all 27487
all 27488
imp 27489 89
imp 27469 27490
imp 27491 89
imp 27492 89
imp 27461 27493
imp 27494 89
+ 1141 127
= 7 27496
imp 27497 89
all 27498
imp 27499 89
imp 27500 2374
imp 27501 89
imp 27502 89
all 27503
imp 27504 89
imp 5324 27505
imp 5385 27506
all 27507
+ 1440 512
= 7 27509
imp 27510 89
all 27511
imp 27512 89
imp 27513 27289
imp 27514 89
imp 27515 89
all 27516
imp 27517 89
imp 27513 2483
imp 27519 89
imp 27520 89
all 27521
imp 27522 89
imp 27523 89
imp 27518 27524
imp 27525 89
imp 27526 89
all 27527
imp 27528 89
imp 5385 27529
imp 24428 27530
all 27531
all 27532
imp 27533 89
imp 27508 27534
imp 27535 89
imp 27536 89
imp 27461 27537
imp 27538 89
imp 27495 27539
imp 27460 27540
imp 27456 27541
+ 11883 17
s 27543
* 27544 1440
s 27545
= 7 27546
imp 27547 89
all 27548
imp 27549 89
* 1 27546
+ 27551 5
= 2072 27552
imp 27553 89
all 27554
imp 27555 89
imp 27556 89
imp 27550 27557
imp 27558 89
imp 13388 27559
imp 24638 27560
all 27561
all 27562
= 113 690
imp 27564 89
all 27565
imp 27566 89
imp 15322 2002
imp 1736 7820
imp 27569 89
imp 27570 89
all 27571
imp 27572 89
imp 2001 27573
imp 15350 27574
all 27575
= 519 6
= 7236 7830
imp 27578 89
all 27579
imp 27580 89
+ 7836 1141
= 7835 27582
imp 27583 89
all 27584
imp 27585 89
imp 27586 89
imp 27581 27587
imp 27588 89
imp 27589 7878
imp 27590 89
imp 27591 89
imp 15557 27592
imp 27593 89
imp 27594 89
all 27595
imp 27596 89
imp 15557 7929
imp 27598 89
imp 27599 89
all 27600
imp 27601 89
imp 27602 89
imp 27597 27603
imp 27604 89
imp 27605 89
all 27606
imp 27607 89
imp 2004 27608
imp 27577 27609
all 27610
all 27611
imp 27612 89
imp 27576 27613
imp 27614 89
imp 27615 89
imp 27568 27616
imp 27617 89
+ 1203 364
= 7 27619
imp 27620 89
all 27621
imp 27622 89
imp 27623 3420
imp 27624 89
imp 27625 89
all 27626
imp 27627 89
imp 2001 27628
imp 15350 27629
all 27630
+ 2072 519
= 7 27632
imp 27633 89
all 27634
imp 27635 89
= 7236 3430
imp 27637 89
all 27638
imp 27639 89
+ 3435 1141
= 2867 27641
imp 27642 89
all 27643
imp 27644 89
imp 27645 89
imp 27640 27646
imp 27647 89
imp 27648 3477
imp 27649 89
imp 27650 89
imp 27636 27651
imp 27652 89
imp 27653 89
all 27654
imp 27655 89
imp 27636 3528
imp 27657 89
imp 27658 89
all 27659
imp 27660 89
imp 27661 89
imp 27656 27662
imp 27663 89
imp 27664 89
all 27665
imp 27666 89
imp 2004 27667
imp 27577 27668
all 27669
all 27670
imp 27671 89
imp 27631 27672
imp 27673 89
imp 27674 89
imp 27568 27675
imp 27676 89
imp 27618 27677
imp 27567 27678
imp 27563 27679
all 27680
+ 24756 17
s 27682
* 27683 2072
s 27684
= 7 27685
imp 27686 89
all 27687
imp 27688 89
* 1 27685
+ 27690 5
= 2389 27691
imp 27692 89
all 27693
imp 27694 89
imp 27695 89
imp 27689 27696
imp 27697 89
imp 13821 27698
imp 24646 27699
all 27700
all 27701
= 128 739
imp 27703 89
all 27704
imp 27705 89
imp 27513 2858
imp 27707 89
imp 27708 89
all 27709
imp 27710 89
imp 2001 27711
imp 2004 27712
all 27713
+ 2389 690
= 7 27715
imp 27716 89
all 27717
imp 27718 89
imp 27719 2920
imp 27720 89
imp 27721 89
all 27722
imp 27723 89
imp 27719 2968
imp 27725 89
imp 27726 89
all 27727
imp 27728 89
imp 27729 89
imp 27724 27730
imp 27731 89
imp 27732 89
all 27733
imp 27734 89
imp 2004 27735
imp 2060 27736
all 27737
all 27738
imp 27739 89
imp 27714 27740
imp 27741 89
imp 27742 89
imp 2003 27743
imp 27744 89
imp 8189 27745
imp 27706 27746
imp 27702 27747
all 27748
all 27749
+ 24871 17
s 27751
* 27752 2389
s 27753
= 7 27754
imp 27755 89
all 27756
imp 27757 89
* 1 27754
+ 27759 5
= 2867 27760
imp 27761 89
all 27762
imp 27763 89
imp 27764 89
imp 27758 27765
imp 27766 89
imp 13848 27767
imp 24760 27768
all 27769
all 27770
= 128 1141
imp 27772 89
all 27773
imp 27774 89
+ 2072 512
= 7 27776
imp 27777 89
all 27778
imp 27779 89
imp 27780 7820
imp 27781 89
imp 27782 89
all 27783
imp 27784 89
imp 2001 27785
imp 2004 27786
all 27787
+ 2867 690
= 7 27789
imp 27790 89
all 27791
imp 27792 89
imp 27793 7881
imp 27794 89
imp 27795 89
all 27796
imp 27797 89
imp 27793 7929
imp 27799 89
imp 27800 89
all 27801
imp 27802 89
imp 27803 89
imp 27798 27804
imp 27805 89
imp 27806 89
all 27807
imp 27808 89
imp 2004 27809
imp 2060 27810
all 27811
all 27812
imp 27813 89
imp 27788 27814
imp 27815 89
imp 27816 89
imp 2003 27817
imp 27818 89
imp 8444 27819
imp 27775 27820
imp 27771 27821
all 27822
all 27823
all 27824
+ 24958 17
s 27826
* 27827 2867
s 27828
= 7 27829
imp 27830 89
all 27831
imp 27832 89
* 1 27829
+ 27834 5
= 2874 27835
imp 27836 89
all 27837
imp 27838 89
imp 27839 89
imp 27833 27840
imp 27841 89
imp 24977 27842
imp 1196 27843
all 27844
all 27845
+ 2389 512
= 7 27847
imp 27848 89
all 27849
imp 27850 89
imp 27851 8059
imp 27852 89
imp 27853 89
all 27854
imp 27855 89
imp 2001 27856
imp 2004 27857
all 27858
+ 2874 690
= 7 27860
imp 27861 89
all 27862
imp 27863 89
imp 27864 8120
imp 27865 89
imp 27866 89
all 27867
imp 27868 89
imp 27864 8168
imp 27870 89
imp 27871 89
all 27872
imp 27873 89
imp 27874 89
imp 27869 27875
imp 27876 89
imp 27877 89
all 27878
imp 27879 89
imp 2004 27880
imp 2060 27881
all 27882
all 27883
imp 27884 89
imp 27859 27885
imp 27886 89
imp 27887 89
imp 2003 27888
imp 27889 89
imp 14392 27890
imp 1732 27891
imp 27846 27892
all 27893
all 27894
all 27895
all 27896
* 1451 2874
s 27898
= 7 27899
imp 27900 89
all 27901
imp 27902 89
* 1 27899
+ 27904 5
= 7835 27905
imp 27906 89
all 27907
imp 27908 89
imp 27909 89
imp 27903 27910
imp 27911 89
imp 25006 27912
imp 1196 27913
all 27914
all 27915
imp 2509 8314
imp 27917 89
imp 27918 89
all 27919
imp 27920 89
imp 2001 27921
imp 2004 27922
all 27923
imp 2565 8375
imp 27925 89
imp 27926 89
all 27927
imp 27928 89
imp 2565 8423
imp 27930 89
imp 27931 89
all 27932
imp 27933 89
imp 27934 89
imp 27929 27935
imp 27936 89
imp 27937 89
all 27938
imp 27939 89
imp 2004 27940
imp 2060 27941
all 27942
all 27943
imp 27944 89
imp 27924 27945
imp 27946 89
imp 27947 89
imp 2003 27948
imp 27949 89
imp 14649 27950
imp 1732 27951
imp 27916 27952
all 27953
all 27954
all 27955
all 27956
all 27957
= 8074 1459
imp 27959 89
all 27960
imp 27961 89
imp 27962 89
imp 1457 27963
imp 27964 89
imp 25032 27965
imp 1196 27966
all 27967
all 27968
= 8074 2514
imp 27970 89
all 27971
imp 27972 89
imp 27973 89
imp 2513 27974
imp 27975 89
= 8074 2526
imp 27977 89
all 27978
imp 27979 89
imp 27980 89
imp 2525 27981
imp 27982 89
= 8074 2538
imp 27984 89
all 27985
imp 27986 89
imp 27987 89
imp 2537 27988
imp 27989 89
imp 27990 89
imp 27983 27991
imp 27992 89
imp 27993 89
imp 27976 27994
imp 27995 89
imp 27996 89
imp 2509 27997
imp 27998 89
imp 27999 89
all 28000
imp 28001 89
imp 2001 28002
imp 2004 28003
all 28004
= 8532 2570
imp 28006 89
all 28007
imp 28008 89
imp 28009 89
imp 2569 28010
imp 28011 89
= 8532 2582
imp 28013 89
all 28014
imp 28015 89
imp 28016 89
imp 2581 28017
imp 28018 89
= 8532 2594
imp 28020 89
all 28021
imp 28022 89
imp 28023 89
imp 2593 28024
imp 28025 89
imp 28026 89
imp 28019 28027
imp 28028 89
imp 28029 89
imp 28012 28030
imp 28031 89
imp 28032 89
imp 2565 28033
imp 28034 89
imp 28035 89
all 28036
imp 28037 89
= 8532 2618
imp 28039 89
all 28040
imp 28041 89
imp 28042 89
imp 2617 28043
imp 28044 89
= 8532 2630
imp 28046 89
all 28047
imp 28048 89
imp 28049 89
imp 2629 28050
imp 28051 89
= 8532 2642
imp 28053 89
all 28054
imp 28055 89
imp 28056 89
imp 2641 28057
imp 28058 89
imp 28059 89
imp 28052 28060
imp 28061 89
imp 28062 89
imp 28045 28063
imp 28064 89
imp 28065 89
imp 2565 28066
imp 28067 89
imp 28068 89
all 28069
imp 28070 89
imp 28071 89
imp 28038 28072
imp 28073 89
imp 28074 89
all 28075
imp 28076 89
imp 2004 28077
imp 2060 28078
all 28079
all 28080
imp 28081 89
imp 28005 28082
imp 28083 89
imp 28084 89
imp 2003 28085
imp 28086 89
imp 15015 28087
imp 1732 28088
imp 27969 28089
all 28090
all 28091
all 28092
all 28093
all 28094
all 28095
imp 25184 1466
imp 1196 28097
all 28098
all 28099
imp 25360 2677
imp 1732 28101
imp 28100 28102
all 28103
all 28104
all 28105
all 28106
all 28107
all 28108
all 28109
= 14900 1442
imp 28111 89
all 28112
imp 28113 89
imp 28114 89
imp 1439 28115
imp 28116 89
imp 28117 1466
imp 1196 28118
all 28119
all 28120
= 14900 2330
imp 28122 89
all 28123
imp 28124 89
imp 28125 89
imp 2328 28126
imp 28127 89
= 14900 2345
imp 28129 89
all 28130
imp 28131 89
imp 28132 89
imp 2343 28133
imp 28134 89
= 14900 2360
imp 28136 89
all 28137
imp 28138 89
imp 28139 89
imp 2358 28140
imp 28141 89
imp 28142 89
imp 28135 28143
imp 28144 89
imp 28145 89
imp 28128 28146
imp 28147 89
imp 28148 89
imp 2008 28149
imp 28150 89
imp 28151 89
all 28152
imp 28153 89
imp 2001 28154
imp 2004 28155
all 28156
= 25417 2391
imp 28158 89
all 28159
imp 28160 89
imp 28161 89
imp 2388 28162
imp 28163 89
= 25417 2406
imp 28165 89
all 28166
imp 28167 89
imp 28168 89
imp 2404 28169
imp 28170 89
= 25417 2421
imp 28172 89
all 28173
imp 28174 89
imp 28175 89
imp 2419 28176
imp 28177 89
imp 28178 89
imp 28171 28179
imp 28180 89
imp 28181 89
imp 28164 28182
imp 28183 89
imp 28184 89
imp 2064 28185
imp 28186 89
imp 28187 89
all 28188
imp 28189 89
= 25417 2445
imp 28191 89
all 28192
imp 28193 89
imp 28194 89
imp 2444 28195
imp 28196 89
= 25417 2457
imp 28198 89
all 28199
imp 28200 89
imp 28201 89
imp 2456 28202
imp 28203 89
= 25417 2469
imp 28205 89
all 28206
imp 28207 89
imp 28208 89
imp 2468 28209
imp 28210 89
imp 28211 89
imp 28204 28212
imp 28213 89
imp 28214 89
imp 28197 28215
imp 28216 89
imp 28217 89
imp 2064 28218
imp 28219 89
imp 28220 89
all 28221
imp 28222 89
imp 28223 89
imp 28190 28224
imp 28225 89
imp 28226 89
all 28227
imp 28228 89
imp 2004 28229
imp 2060 28230
all 28231
all 28232
imp 28233 89
imp 28157 28234
imp 28235 89
imp 28236 89
imp 2003 28237
imp 28238 89
imp 28239 2677
imp 1732 28240
imp 28121 28241
all 28242
all 28243
all 28244
all 28245
all 28246
all 28247
all 28248
all 28249
spec 2689 1141 4386
spec 28250 739 28251
spec 28110 690 28252
spec 28096 519 28253
spec 27958 512 28254
spec 27897 364 28255
spec 27825 1 28256
spec 27750 112 28257
spec 27681 17 28258
spec 27542 5 28259
mp 27431 28260 4386
spec 21792 364 21794
mp 102 28262 21796
mp 2008 28263 4386
mp 27410 28261 28264
* 15404 1203
s 28266
= 1361 28267
imp 28268 89
all 28269
imp 28270 89
* 1 28267
+ 28272 364
= 1440 28273
imp 28274 89
all 28275
imp 28276 89
imp 28277 89
imp 28271 28278
imp 28279 89
* 15421 1203
s 28281
= 562 28282
imp 28283 89
all 28284
imp 28285 89
* 1 28282
+ 28287 127
= 1440 28288
imp 28289 89
all 28290
imp 28291 89
imp 28292 89
imp 28286 28293
imp 28294 89
* 15438 1203
s 28296
= 7 28297
imp 28298 89
all 28299
imp 28300 89
* 1 28297
+ 28302 5
= 1440 28303
imp 28304 89
all 28305
imp 28306 89
imp 28307 89
imp 28301 28308
imp 28309 89
imp 28310 89
imp 28295 28311
imp 28312 89
imp 28313 89
imp 28280 28314
imp 28315 89
imp 28316 27495
imp 919 28317
* 8713 1440
s 28319
= 1606 28320
imp 28321 89
all 28322
imp 28323 89
* 1 28320
+ 28325 512
= 2072 28326
imp 28327 89
all 28328
imp 28329 89
imp 28330 89
imp 28324 28331
imp 28332 89
* 8730 1440
s 28334
= 169 28335
imp 28336 89
all 28337
imp 28338 89
* 1 28335
+ 28340 17
= 2072 28341
imp 28342 89
all 28343
imp 28344 89
imp 28345 89
imp 28339 28346
imp 28347 89
* 8747 1440
s 28349
= 7 28350
imp 28351 89
all 28352
imp 28353 89
* 1 28350
+ 28355 5
= 2072 28356
imp 28357 89
all 28358
imp 28359 89
imp 28360 89
imp 28354 28361
imp 28362 89
imp 28363 89
imp 28348 28364
imp 28365 89
imp 28366 89
imp 28333 28367
imp 28368 89
imp 28369 27618
imp 21732 28370
all 28371
= 562 1141
imp 28373 89
all 28374
imp 28375 89
imp 28376 8445
all 28377
all 28378
all 28379
spec 28380 1 4386
spec 17129 112 28381
spec 28372 17 28382
spec 28318 5 28383
mp 2008 28384 4386
+ 519 5
* 1191 28386
s 28387
* 28388 690
s 28389
= 562 28390
imp 28391 89
all 28392
imp 28393 89
* 1 28390
+ 28395 127
= 739 28396
imp 28397 89
all 28398
imp 28399 89
imp 28400 89
imp 28394 28401
imp 28402 89
+ 28387 51
s 28404
* 28405 690
s 28406
= 665 28407
imp 28408 89
all 28409
imp 28410 89
* 1 28407
+ 28412 112
= 739 28413
imp 28414 89
all 28415
imp 28416 89
imp 28417 89
imp 28411 28418
imp 28419 89
+ 28387 792
s 28421
* 28422 690
s 28423
= 169 28424
imp 28425 89
all 28426
imp 28427 89
* 1 28424
+ 28429 17
= 739 28430
imp 28431 89
all 28432
imp 28433 89
imp 28434 89
imp 28428 28435
imp 28436 89
imp 28437 89
imp 28420 28438
imp 28439 89
imp 28440 89
imp 28403 28441
imp 28442 89
* 1191 12395
s 28444
* 28445 739
s 28446
= 1361 28447
imp 28448 89
all 28449
imp 28450 89
* 1 28447
+ 28452 364
= 1141 28453
imp 28454 89
all 28455
imp 28456 89
imp 28457 89
imp 28451 28458
imp 28459 89
+ 28444 51
s 28461
* 28462 739
s 28463
= 562 28464
imp 28465 89
all 28466
imp 28467 89
* 1 28464
+ 28469 127
= 1141 28470
imp 28471 89
all 28472
imp 28473 89
imp 28474 89
imp 28468 28475
imp 28476 89
+ 28444 792
s 28478
* 28479 739
s 28480
= 7 28481
imp 28482 89
all 28483
imp 28484 89
* 1 28481
+ 28486 5
= 1141 28487
imp 28488 89
all 28489
imp 28490 89
imp 28491 89
imp 28485 28492
imp 28493 89
imp 28494 89
imp 28477 28495
imp 28496 89
imp 28497 89
imp 28460 28498
imp 28499 89
imp 28500 28316
imp 919 28501
imp 27456 28502
+ 739 112
* 1191 28504
s 28505
* 28506 1141
s 28507
= 1606 28508
imp 28509 89
all 28510
imp 28511 89
* 1 28508
+ 28513 512
= 1203 28514
imp 28515 89
all 28516
imp 28517 89
imp 28518 89
imp 28512 28519
imp 28520 89
+ 28505 51
s 28522
* 28523 1141
s 28524
= 169 28525
imp 28526 89
all 28527
imp 28528 89
* 1 28525
+ 28530 17
= 1203 28531
imp 28532 89
all 28533
imp 28534 89
imp 28535 89
imp 28529 28536
imp 28537 89
+ 28505 792
s 28539
* 28540 1141
s 28541
= 7 28542
imp 28543 89
all 28544
imp 28545 89
* 1 28542
+ 28547 5
= 1203 28548
imp 28549 89
all 28550
imp 28551 89
imp 28552 89
imp 28546 28553
imp 28554 89
imp 28555 89
imp 28538 28556
imp 28557 89
imp 28558 89
imp 28521 28559
imp 28560 89
imp 28561 28369
imp 21732 28562
imp 27563 28563
all 28564
* 1191 27496
s 28566
* 28567 1203
s 28568
= 665 28569
imp 28570 89
all 28571
imp 28572 89
* 1 28569
+ 28574 112
= 1440 28575
imp 28576 89
all 28577
imp 28578 89
imp 28579 89
imp 28573 28580
imp 28581 89
+ 28566 51
s 28583
* 28584 1203
s 28585
= 169 28586
imp 28587 89
all 28588
imp 28589 89
* 1 28586
+ 28591 17
= 1440 28592
imp 28593 89
all 28594
imp 28595 89
imp 28596 89
imp 28590 28597
imp 28598 89
+ 28566 792
s 28600
* 28601 1203
s 28602
= 7 28603
imp 28604 89
all 28605
imp 28606 89
* 1 28603
+ 28608 5
= 1440 28609
imp 28610 89
all 28611
imp 28612 89
imp 28613 89
imp 28607 28614
imp 28615 89
imp 28616 89
imp 28599 28617
imp 28618 89
imp 28619 89
imp 28582 28620
imp 28621 89
imp 28622 8016
imp 3326 28623
imp 27702 28624
all 28625
all 28626
+ 1203 127
* 1191 28628
s 28629
* 28630 1440
s 28631
= 665 28632
imp 28633 89
all 28634
imp 28635 89
* 1 28632
+ 28637 112
= 2072 28638
imp 28639 89
all 28640
imp 28641 89
imp 28642 89
imp 28636 28643
imp 28644 89
+ 28629 51
s 28646
* 28647 1440
s 28648
= 169 28649
imp 28650 89
all 28651
imp 28652 89
* 1 28649
+ 28654 17
= 2072 28655
imp 28656 89
all 28657
imp 28658 89
imp 28659 89
imp 28653 28660
imp 28661 89
+ 28629 792
s 28663
* 28664 1440
s 28665
= 7 28666
imp 28667 89
all 28668
imp 28669 89
* 1 28666
+ 28671 5
= 2072 28672
imp 28673 89
all 28674
imp 28675 89
imp 28676 89
imp 28670 28677
imp 28678 89
imp 28679 89
imp 28662 28680
imp 28681 89
imp 28682 89
imp 28645 28683
imp 28684 89
imp 28685 8271
imp 28376 28686
imp 27771 28687
all 28688
all 28689
all 28690
+ 1440 127
* 1191 28692
s 28693
* 28694 2072
s 28695
= 665 28696
imp 28697 89
all 28698
imp 28699 89
* 1 28696
+ 28701 112
= 2389 28702
imp 28703 89
all 28704
imp 28705 89
imp 28706 89
imp 28700 28707
imp 28708 89
+ 28693 51
s 28710
* 28711 2072
s 28712
= 169 28713
imp 28714 89
all 28715
imp 28716 89
* 1 28713
+ 28718 17
= 2389 28719
imp 28720 89
all 28721
imp 28722 89
imp 28723 89
imp 28717 28724
imp 28725 89
+ 28693 792
s 28727
* 28728 2072
s 28729
= 7 28730
imp 28731 89
all 28732
imp 28733 89
* 1 28730
+ 28735 5
= 2389 28736
imp 28737 89
all 28738
imp 28739 89
imp 28740 89
imp 28734 28741
imp 28742 89
imp 28743 89
imp 28726 28744
imp 28745 89
imp 28746 89
imp 28709 28747
imp 28748 89
imp 28749 14220
imp 1220 28750
imp 27846 28751
all 28752
all 28753
all 28754
all 28755
* 1524 2389
s 28757
= 665 28758
imp 28759 89
all 28760
imp 28761 89
* 1 28758
+ 28763 112
= 2867 28764
imp 28765 89
all 28766
imp 28767 89
imp 28768 89
imp 28762 28769
imp 28770 89
* 1541 2389
s 28772
= 169 28773
imp 28774 89
all 28775
imp 28776 89
* 1 28773
+ 28778 17
= 2867 28779
imp 28780 89
all 28781
imp 28782 89
imp 28783 89
imp 28777 28784
imp 28785 89
* 1558 2389
s 28787
= 7 28788
imp 28789 89
all 28790
imp 28791 89
* 1 28788
+ 28793 5
= 2867 28794
imp 28795 89
all 28796
imp 28797 89
imp 28798 89
imp 28792 28799
imp 28800 89
imp 28801 89
imp 28786 28802
imp 28803 89
imp 28804 89
imp 28771 28805
imp 28806 89
imp 28807 14476
imp 1220 28808
imp 27916 28809
all 28810
all 28811
all 28812
all 28813
all 28814
= 2874 1532
imp 28816 89
all 28817
imp 28818 89
imp 28819 89
imp 1530 28820
imp 28821 89
= 2874 1549
imp 28823 89
all 28824
imp 28825 89
imp 28826 89
imp 1547 28827
imp 28828 89
= 2874 1566
imp 28830 89
all 28831
imp 28832 89
imp 28833 89
imp 1564 28834
imp 28835 89
imp 28836 89
imp 28829 28837
imp 28838 89
imp 28839 89
imp 28822 28840
imp 28841 89
imp 28842 14842
imp 1220 28843
imp 27969 28844
all 28845
all 28846
all 28847
all 28848
all 28849
all 28850
imp 1579 26002
imp 1220 28852
imp 28100 28853
all 28854
all 28855
all 28856
all 28857
all 28858
all 28859
all 28860
= 8532 1478
imp 28862 89
all 28863
imp 28864 89
imp 28865 89
imp 1476 28866
imp 28867 89
= 8532 1493
imp 28869 89
all 28870
imp 28871 89
imp 28872 89
imp 1491 28873
imp 28874 89
= 8532 1508
imp 28876 89
all 28877
imp 28878 89
imp 28879 89
imp 1506 28880
imp 28881 89
imp 28882 89
imp 28875 28883
imp 28884 89
imp 28885 89
imp 28868 28886
imp 28887 89
imp 1579 28888
imp 1220 28889
imp 28121 28890
all 28891
all 28892
all 28893
all 28894
all 28895
all 28896
all 28897
all 28898
spec 1604 1141 4386
spec 28899 739 28900
spec 28861 690 28901
spec 28851 519 28902
spec 28815 512 28903
spec 28756 364 28904
spec 28691 1 28905
spec 28627 112 28906
spec 28565 17 28907
spec 28503 5 28908
mp 27431 28909 4386
mp 2008 28910 4386
= 1361 1740
imp 28912 89
all 28913
imp 28914 89
+ 1745 364
= 1141 28916
imp 28917 89
all 28918
imp 28919 89
imp 28920 89
imp 28915 28921
imp 28922 89
= 562 1757
imp 28924 89
all 28925
imp 28926 89
+ 1762 127
= 1141 28928
imp 28929 89
all 28930
imp 28931 89
imp 28932 89
imp 28927 28933
imp 28934 89
imp 28935 2546
imp 28936 89
imp 28937 89
imp 28923 28938
imp 28939 89
= 1 28386
refl 12310
law 28942
subst 28941 12310 127 4386 28943
subst 28940 127 12310 28944 4386
mp 28443 28911 28945
mp 1919 28385 28946
mp 27406 28265 28947
subst 27334 12310 127 4386 28948
intro 28949
+ 5 519
s 28951
+ 28952 1
+ 512 519
= 28953 28954
imp 28955 89
all 28956
imp 28957 89
s 18
+ 28959 1
= 28960 28386
imp 28961 89
all 28962
imp 28963 89
imp 28964 919
spec 790 1 4386
spec 789 364 28966
spec 28965 512 28967
+ 17 690
s 28969
+ 28970 1
= 28971 5
imp 28972 89
all 28973
imp 28974 89
+ 364 512
+ 1 519
= 24880 28977
spec 15 512 4386
spec 28978 364 28979
+ 690 519
= 7 28981
imp 28982 89
all 28983
imp 28984 89
+ 1 512
= 364 1
spec 28978 1 28979
subst 28987 12310 28986 28988 28944
subst 28985 127 28986 28989 4386
subst 28975 3002 28976 28980 28990
mp 28958 28968 28991
mp 2008 28950 28992
mp 27259 4386 28993
intro 28994
gen 28995
mp 27162 27171 28996
intro 28997
dne 28998
mp 3091 4386 28999
intro 29000
= 128 512
imp 29002 89
all 29003
imp 29004 89
imp 9198 1150
imp 1357 29006
all 29007
all 29008
imp 13388 1212
imp 27435 29010
all 29011
all 29012
= 12241 519
imp 29014 89
all 29015
imp 29016 89
imp 15557 2051
imp 29018 89
imp 29019 89
all 29020
imp 29021 89
imp 4878 29022
imp 4944 29023
all 29024
imp 24320 2166
imp 29026 89
imp 29027 89
all 29028
imp 29029 89
imp 29030 89
imp 27219 29031
imp 29032 89
imp 29033 89
all 29034
imp 29035 89
imp 4944 29036
imp 24316 29037
all 29038
all 29039
imp 29040 89
imp 29025 29041
imp 29042 89
imp 29043 89
imp 24307 29044
imp 29045 89
imp 24703 29046
imp 29017 29047
imp 29013 29048
imp 13821 1449
imp 24638 29050
all 29051
all 29052
= 12310 690
imp 29054 89
all 29055
imp 29056 89
imp 2064 2374
imp 29058 89
imp 29059 89
all 29060
imp 29061 89
imp 2001 29062
imp 5385 29063
all 29064
imp 24432 27289
imp 29066 89
imp 29067 89
all 29068
imp 29069 89
imp 24432 2483
imp 29071 89
imp 29072 89
all 29073
imp 29074 89
imp 29075 89
imp 29070 29076
imp 29077 89
imp 29078 89
all 29079
imp 29080 89
imp 2004 29081
imp 24428 29082
all 29083
all 29084
imp 29085 89
imp 29065 29086
imp 29087 89
imp 29088 89
imp 24419 29089
imp 29090 89
imp 24817 29091
imp 29057 29092
imp 29053 29093
all 29094
imp 13848 8216
imp 24646 29096
all 29097
all 29098
= 24880 739
imp 29100 89
all 29101
imp 29102 89
imp 24320 3420
imp 29104 89
imp 29105 89
all 29106
imp 29107 89
imp 2001 29108
imp 2004 29109
all 29110
imp 24543 3480
imp 29112 89
imp 29113 89
all 29114
imp 29115 89
imp 24543 3528
imp 29117 89
imp 29118 89
all 29119
imp 29120 89
imp 29121 89
imp 29116 29122
imp 29123 89
imp 29124 89
all 29125
imp 29126 89
imp 2004 29127
imp 2060 29128
all 29129
all 29130
imp 29131 89
imp 29111 29132
imp 29133 89
imp 29134 89
imp 2003 29135
imp 29136 89
imp 24918 29137
imp 29103 29138
imp 29099 29139
all 29140
all 29141
imp 24977 9198
imp 24760 29143
all 29144
all 29145
imp 14392 2989
imp 27775 29147
imp 29146 29148
all 29149
all 29150
all 29151
imp 25006 13388
imp 1196 29153
all 29154
all 29155
imp 14649 7950
imp 1732 29157
imp 29156 29158
all 29159
all 29160
all 29161
all 29162
= 2874 741
imp 29164 89
all 29165
imp 29166 89
imp 29167 89
imp 738 29168
imp 29169 89
imp 25032 29170
imp 1196 29171
all 29172
all 29173
= 2874 2192
imp 29175 89
all 29176
imp 29177 89
imp 29178 89
imp 2191 29179
imp 29180 89
= 2874 2204
imp 29182 89
all 29183
imp 29184 89
imp 29185 89
imp 2203 29186
imp 29187 89
= 2874 2216
imp 29189 89
all 29190
imp 29191 89
imp 29192 89
imp 2215 29193
imp 29194 89
imp 29195 89
imp 29188 29196
imp 29197 89
imp 29198 89
imp 29181 29199
imp 29200 89
imp 29201 89
imp 2008 29202
imp 29203 89
imp 29204 89
all 29205
imp 29206 89
imp 2001 29207
imp 2004 29208
all 29209
= 8074 2243
imp 29211 89
all 29212
imp 29213 89
imp 29214 89
imp 2242 29215
imp 29216 89
= 8074 1891
imp 29218 89
all 29219
imp 29220 89
imp 29221 89
imp 1889 29222
imp 29223 89
= 8074 1906
imp 29225 89
all 29226
imp 29227 89
imp 29228 89
imp 1904 29229
imp 29230 89
imp 29231 89
imp 29224 29232
imp 29233 89
imp 29234 89
imp 29217 29235
imp 29236 89
imp 29237 89
imp 2064 29238
imp 29239 89
imp 29240 89
all 29241
imp 29242 89
= 8074 1876
imp 29244 89
all 29245
imp 29246 89
imp 29247 89
imp 1874 29248
imp 29249 89
= 8074 2263
imp 29251 89
all 29252
imp 29253 89
imp 29254 89
imp 2262 29255
imp 29256 89
= 8074 2275
imp 29258 89
all 29259
imp 29260 89
imp 29261 89
imp 2274 29262
imp 29263 89
imp 29264 89
imp 29257 29265
imp 29266 89
imp 29267 89
imp 29250 29268
imp 29269 89
imp 29270 89
imp 2064 29271
imp 29272 89
imp 29273 89
all 29274
imp 29275 89
imp 29276 89
imp 29243 29277
imp 29278 89
imp 29279 89
all 29280
imp 29281 89
imp 2004 29282
imp 2060 29283
all 29284
all 29285
imp 29286 89
imp 29210 29287
imp 29288 89
imp 29289 89
imp 2003 29290
imp 29291 89
imp 15015 29292
imp 1732 29293
imp 29174 29294
all 29295
all 29296
all 29297
all 29298
all 29299
spec 25369 519 25511
spec 29300 512 29301
spec 29163 364 29302
spec 29152 112 29303
spec 29142 17 29304
spec 29095 5 29305
spec 29049 1 29306
mp 29009 29307 4386
spec 25533 364 25546
mp 25523 29309 25548
mp 2764 29310 4386
mp 29005 29308 29311
= 1361 519
imp 29313 89
all 29314
imp 29315 89
imp 29316 25607
= 1606 690
imp 29318 89
all 29319
imp 29320 89
imp 29321 25664
all 29322
= 2065 739
imp 29324 89
all 29325
imp 29326 89
imp 29327 25722
all 29328
all 29329
imp 28376 14393
all 29331
all 29332
all 29333
spec 29334 112 4386
spec 29330 17 29335
spec 29323 5 29336
spec 29317 1 29337
mp 2764 29338 4386
* 8918 690
s 29340
= 562 29341
imp 29342 89
all 29343
imp 29344 89
* 1 29341
+ 29346 127
= 739 29347
imp 29348 89
all 29349
imp 29350 89
imp 29351 89
imp 29345 29352
imp 29353 89
* 8935 690
s 29355
= 665 29356
imp 29357 89
all 29358
imp 29359 89
* 1 29356
+ 29361 112
= 739 29362
imp 29363 89
all 29364
imp 29365 89
imp 29366 89
imp 29360 29367
imp 29368 89
* 8952 690
s 29370
= 7 29371
imp 29372 89
all 29373
imp 29374 89
* 1 29371
+ 29376 5
= 739 29377
imp 29378 89
all 29379
imp 29380 89
imp 29381 89
imp 29375 29382
imp 29383 89
imp 29384 89
imp 29369 29385
imp 29386 89
imp 29387 89
imp 29354 29388
imp 29389 89
imp 29390 25606
imp 29316 29391
imp 29013 29392
* 1363 739
s 29394
= 1361 29395
imp 29396 89
all 29397
imp 29398 89
* 1 29395
+ 29400 364
= 1141 29401
imp 29402 89
all 29403
imp 29404 89
imp 29405 89
imp 29399 29406
imp 29407 89
* 1380 739
s 29409
= 169 29410
imp 29411 89
all 29412
imp 29413 89
* 1 29410
+ 29415 17
= 1141 29416
imp 29417 89
all 29418
imp 29419 89
imp 29420 89
imp 29414 29421
imp 29422 89
* 1397 739
s 29424
= 7 29425
imp 29426 89
all 29427
imp 29428 89
* 1 29425
+ 29430 5
= 1141 29431
imp 29432 89
all 29433
imp 29434 89
imp 29435 89
imp 29429 29436
imp 29437 89
imp 29438 89
imp 29423 29439
imp 29440 89
imp 29441 89
imp 29408 29442
imp 29443 89
imp 29444 25663
imp 29321 29445
imp 29053 29446
all 29447
* 1607 1141
s 29449
= 665 29450
imp 29451 89
all 29452
imp 29453 89
* 1 29450
+ 29455 112
= 1203 29456
imp 29457 89
all 29458
imp 29459 89
imp 29460 89
imp 29454 29461
imp 29462 89
* 1624 1141
s 29464
= 169 29465
imp 29466 89
all 29467
imp 29468 89
* 1 29465
+ 29470 17
= 1203 29471
imp 29472 89
all 29473
imp 29474 89
imp 29475 89
imp 29469 29476
imp 29477 89
* 1641 1141
s 29479
= 7 29480
imp 29481 89
all 29482
imp 29483 89
* 1 29480
+ 29485 5
= 1203 29486
imp 29487 89
all 29488
imp 29489 89
imp 29490 89
imp 29484 29491
imp 29492 89
imp 29493 89
imp 29478 29494
imp 29495 89
imp 29496 89
imp 29463 29497
imp 29498 89
imp 29499 25721
imp 29327 29500
imp 29099 29501
all 29502
all 29503
imp 2815 14220
imp 28376 29505
imp 29146 29506
all 29507
all 29508
all 29509
imp 7777 14476
imp 1220 29511
imp 29156 29512
all 29513
all 29514
all 29515
all 29516
= 2389 1285
imp 29518 89
all 29519
imp 29520 89
imp 29521 89
imp 1283 29522
imp 29523 89
= 2389 1300
imp 29525 89
all 29526
imp 29527 89
imp 29528 89
imp 1298 29529
imp 29530 89
= 2389 1315
imp 29532 89
all 29533
imp 29534 89
imp 29535 89
imp 1313 29536
imp 29537 89
imp 29538 89
imp 29531 29539
imp 29540 89
imp 29541 89
imp 29524 29542
imp 29543 89
imp 29544 14842
imp 1220 29545
imp 29174 29546
all 29547
all 29548
all 29549
all 29550
all 29551
spec 26011 519 26050
spec 29552 512 29553
spec 29517 364 29554
spec 29510 112 29555
spec 29504 17 29556
spec 29448 5 29557
spec 29393 1 29558
mp 29009 29559 4386
mp 2764 29560 4386
mp 3057 29561 4386
mp 2815 29339 29562
mp 2989 29312 29563
mp 3091 4386 29564
intro 29565
mp 27159 29001 29566
intro 29567
dne 29568
intro 29569
intro 29570
gen 29571
gen 29572
gen 29573
gen 29574
intro 29575
intro 29576
intro 29577
intro 29578
gen 29579
gen 29580
gen 29581
gen 29582
gen 29583
gen 29584
gen 29585
gen 29586
mp 3109 27158 29587
intro 29588
imp 1449 1150
imp 1357 29590
all 29591
all 29592
= 12241 512
imp 29594 89
all 29595
imp 29596 89
imp 15557 2374
imp 29598 89
imp 29599 89
all 29600
imp 29601 89
imp 4878 29602
imp 4944 29603
all 29604
= 4086 2384
imp 29606 89
all 29607
imp 29608 89
+ 2390 690
= 2389 29610
imp 29611 89
all 29612
imp 29613 89
imp 29614 89
imp 29609 29615
imp 29616 89
imp 29617 2432
imp 29618 89
imp 29619 89
imp 24320 29620
imp 29621 89
imp 29622 89
all 29623
imp 29624 89
imp 24320 2483
imp 29626 89
imp 29627 89
all 29628
imp 29629 89
imp 29630 89
imp 29625 29631
imp 29632 89
imp 29633 89
all 29634
imp 29635 89
imp 4944 29636
imp 24316 29637
all 29638
all 29639
imp 29640 89
imp 29605 29641
imp 29642 89
imp 29643 89
imp 24307 29644
imp 29645 89
imp 15557 2552
imp 29647 89
imp 29648 89
all 29649
imp 29650 89
imp 4878 29651
imp 4944 29652
all 29653
= 4086 2324
imp 29655 89
all 29656
imp 29657 89
+ 2329 690
= 1440 29659
imp 29660 89
all 29661
imp 29662 89
imp 29663 89
imp 29658 29664
imp 29665 89
imp 29666 2605
imp 29667 89
imp 29668 89
imp 24320 29669
imp 29670 89
imp 29671 89
all 29672
imp 29673 89
imp 24320 2656
imp 29675 89
imp 29676 89
all 29677
imp 29678 89
imp 29679 89
imp 29674 29680
imp 29681 89
imp 29682 89
all 29683
imp 29684 89
imp 4944 29685
imp 24316 29686
all 29687
all 29688
imp 29689 89
imp 29654 29690
imp 29691 89
imp 29692 89
imp 24307 29693
imp 29694 89
imp 29646 29695
imp 29597 29696
imp 29593 29697
imp 8216 1212
imp 27435 29699
all 29700
all 29701
= 12310 519
imp 29703 89
all 29704
imp 29705 89
imp 2064 3420
imp 29707 89
imp 29708 89
all 29709
imp 29710 89
imp 2001 29711
imp 5385 29712
all 29713
= 7127 3430
imp 29715 89
all 29716
imp 29717 89
+ 3435 739
= 2867 29719
imp 29720 89
all 29721
imp 29722 89
imp 29723 89
imp 29718 29724
imp 29725 89
imp 29726 3477
imp 29727 89
imp 29728 89
imp 24432 29729
imp 29730 89
imp 29731 89
all 29732
imp 29733 89
imp 24432 3528
imp 29735 89
imp 29736 89
all 29737
imp 29738 89
imp 29739 89
imp 29734 29740
imp 29741 89
imp 29742 89
all 29743
imp 29744 89
imp 2004 29745
imp 24428 29746
all 29747
all 29748
imp 29749 89
imp 29714 29750
imp 29751 89
imp 29752 89
imp 24419 29753
imp 29754 89
imp 2064 2051
imp 29756 89
imp 29757 89
all 29758
imp 29759 89
imp 2001 29760
imp 5385 29761
all 29762
= 7127 2067
imp 29764 89
all 29765
imp 29766 89
+ 2073 739
= 2072 29768
imp 29769 89
all 29770
imp 29771 89
imp 29772 89
imp 29767 29773
imp 29774 89
imp 29775 2115
imp 29776 89
imp 29777 89
imp 24432 29778
imp 29779 89
imp 29780 89
all 29781
imp 29782 89
imp 24432 2166
imp 29784 89
imp 29785 89
all 29786
imp 29787 89
imp 29788 89
imp 29783 29789
imp 29790 89
imp 29791 89
all 29792
imp 29793 89
imp 2004 29794
imp 24428 29795
all 29796
all 29797
imp 29798 89
imp 29763 29799
imp 29800 89
imp 29801 89
imp 24419 29802
imp 29803 89
imp 29755 29804
imp 29706 29805
imp 29702 29806
all 29807
= 24880 690
imp 29809 89
all 29810
imp 29811 89
imp 24320 2858
imp 29813 89
imp 29814 89
all 29815
imp 29816 89
imp 2001 29817
imp 2004 29818
all 29819
imp 24543 2920
imp 29821 89
imp 29822 89
all 29823
imp 29824 89
imp 24543 2968
imp 29826 89
imp 29827 89
all 29828
imp 29829 89
imp 29830 89
imp 29825 29831
imp 29832 89
imp 29833 89
all 29834
imp 29835 89
imp 2004 29836
imp 2060 29837
all 29838
all 29839
imp 29840 89
imp 29820 29841
imp 29842 89
imp 29843 89
imp 2003 29844
imp 29845 89
imp 24320 2374
imp 29847 89
imp 29848 89
all 29849
imp 29850 89
imp 2001 29851
imp 2004 29852
all 29853
imp 24543 2435
imp 29855 89
imp 29856 89
all 29857
imp 29858 89
imp 24543 2483
imp 29860 89
imp 29861 89
all 29862
imp 29863 89
imp 29864 89
imp 29859 29865
imp 29866 89
imp 29867 89
all 29868
imp 29869 89
imp 2004 29870
imp 2060 29871
all 29872
all 29873
imp 29874 89
imp 29854 29875
imp 29876 89
imp 29877 89
imp 2003 29878
imp 29879 89
imp 29846 29880
imp 29812 29881
imp 24642 29882
all 29883
all 29884
imp 7950 3549
imp 27706 29886
imp 24650 29887
all 29888
all 29889
all 29890
imp 1196 24761
all 29892
all 29893
imp 8189 2989
imp 1732 29895
imp 29894 29896
all 29897
all 29898
all 29899
all 29900
= 2867 741
imp 29902 89
all 29903
imp 29904 89
imp 29905 89
imp 738 29906
imp 29907 89
imp 13848 29908
imp 1196 29909
all 29910
all 29911
imp 8444 24183
imp 1732 29913
imp 29912 29914
all 29915
all 29916
all 29917
all 29918
all 29919
imp 24977 748
imp 1196 29921
all 29922
all 29923
imp 14392 2310
imp 1732 29925
imp 29924 29926
all 29927
all 29928
all 29929
all 29930
all 29931
all 29932
= 8329 1205
imp 29934 89
all 29935
imp 29936 89
imp 29937 89
imp 1202 29938
imp 29939 89
imp 29940 748
imp 1196 29941
all 29942
all 29943
= 8329 2013
imp 29945 89
all 29946
imp 29947 89
imp 29948 89
imp 2012 29949
imp 29950 89
= 8329 2025
imp 29952 89
all 29953
imp 29954 89
imp 29955 89
imp 2024 29956
imp 29957 89
= 8329 2037
imp 29959 89
all 29960
imp 29961 89
imp 29962 89
imp 2036 29963
imp 29964 89
imp 29965 89
imp 29958 29966
imp 29967 89
imp 29968 89
imp 29951 29969
imp 29970 89
imp 29971 89
imp 2008 29972
imp 29973 89
imp 29974 89
all 29975
imp 29976 89
imp 2001 29977
imp 2004 29978
all 29979
= 14534 2074
imp 29981 89
all 29982
imp 29983 89
imp 29984 89
imp 2071 29985
imp 29986 89
= 14534 2089
imp 29988 89
all 29989
imp 29990 89
imp 29991 89
imp 2087 29992
imp 29993 89
= 14534 2104
imp 29995 89
all 29996
imp 29997 89
imp 29998 89
imp 2102 29999
imp 30000 89
imp 30001 89
imp 29994 30002
imp 30003 89
imp 30004 89
imp 29987 30005
imp 30006 89
imp 30007 89
imp 2064 30008
imp 30009 89
imp 30010 89
all 30011
imp 30012 89
= 14534 2128
imp 30014 89
all 30015
imp 30016 89
imp 30017 89
imp 2127 30018
imp 30019 89
= 14534 2140
imp 30021 89
all 30022
imp 30023 89
imp 30024 89
imp 2139 30025
imp 30026 89
= 14534 2152
imp 30028 89
all 30029
imp 30030 89
imp 30031 89
imp 2151 30032
imp 30033 89
imp 30034 89
imp 30027 30035
imp 30036 89
imp 30037 89
imp 30020 30038
imp 30039 89
imp 30040 89
imp 2064 30041
imp 30042 89
imp 30043 89
all 30044
imp 30045 89
imp 30046 89
imp 30013 30047
imp 30048 89
imp 30049 89
all 30050
imp 30051 89
imp 2004 30052
imp 2060 30053
all 30054
all 30055
imp 30056 89
imp 29980 30057
imp 30058 89
imp 30059 89
imp 2003 30060
imp 30061 89
imp 30062 2310
imp 1732 30063
imp 29944 30064
all 30065
all 30066
all 30067
all 30068
all 30069
all 30070
all 30071
spec 2321 690 4386
spec 30072 519 30073
spec 29933 512 30074
spec 29920 364 30075
spec 29901 127 30076
spec 29891 112 30077
spec 29885 17 30078
spec 29808 5 30079
spec 29698 1 30080
mp 1216 30081 4386
spec 25533 127 25546
mp 25523 30083 25548
mp 1220 30084 4386
mp 1732 30082 30085
* 8918 739
s 30087
= 562 30088
imp 30089 89
all 30090
imp 30091 89
* 1 30088
+ 30093 127
= 1141 30094
imp 30095 89
all 30096
imp 30097 89
imp 30098 89
imp 30092 30099
imp 30100 89
* 8935 739
s 30102
= 665 30103
imp 30104 89
all 30105
imp 30106 89
* 1 30103
+ 30108 112
= 1141 30109
imp 30110 89
all 30111
imp 30112 89
imp 30113 89
imp 30107 30114
imp 30115 89
* 8952 739
s 30117
= 7 30118
imp 30119 89
all 30120
imp 30121 89
* 1 30118
+ 30123 5
= 1141 30124
imp 30125 89
all 30126
imp 30127 89
imp 30128 89
imp 30122 30129
imp 30130 89
imp 30131 89
imp 30116 30132
imp 30133 89
imp 30134 89
imp 30101 30135
imp 30136 89
imp 30137 29646
imp 21655 30138
* 1363 1141
s 30140
= 1361 30141
imp 30142 89
all 30143
imp 30144 89
* 1 30141
+ 30146 364
= 1203 30147
imp 30148 89
all 30149
imp 30150 89
imp 30151 89
imp 30145 30152
imp 30153 89
* 1380 1141
s 30155
= 169 30156
imp 30157 89
all 30158
imp 30159 89
* 1 30156
+ 30161 17
= 1203 30162
imp 30163 89
all 30164
imp 30165 89
imp 30166 89
imp 30160 30167
imp 30168 89
* 1397 1141
s 30170
= 7 30171
imp 30172 89
all 30173
imp 30174 89
* 1 30171
+ 30176 5
= 1203 30177
imp 30178 89
all 30179
imp 30180 89
imp 30181 89
imp 30175 30182
imp 30183 89
imp 30184 89
imp 30169 30185
imp 30186 89
imp 30187 89
imp 30154 30188
imp 30189 89
imp 30190 29755
imp 21693 30191
all 30192
= 2065 690
imp 30194 89
all 30195
imp 30196 89
* 1607 1203
s 30198
= 665 30199
imp 30200 89
all 30201
imp 30202 89
* 1 30199
+ 30204 112
= 1440 30205
imp 30206 89
all 30207
imp 30208 89
imp 30209 89
imp 30203 30210
imp 30211 89
* 1624 1203
s 30213
= 169 30214
imp 30215 89
all 30216
imp 30217 89
* 1 30214
+ 30219 17
= 1440 30220
imp 30221 89
all 30222
imp 30223 89
imp 30224 89
imp 30218 30225
imp 30226 89
* 1641 1203
s 30228
= 7 30229
imp 30230 89
all 30231
imp 30232 89
* 1 30229
+ 30234 5
= 1440 30235
imp 30236 89
all 30237
imp 30238 89
imp 30239 89
imp 30233 30240
imp 30241 89
imp 30242 89
imp 30227 30243
imp 30244 89
imp 30245 89
imp 30212 30246
imp 30247 89
imp 30248 29846
imp 30197 30249
all 30250
all 30251
spec 16139 112 4386
spec 30252 17 30253
spec 30193 5 30254
spec 30139 1 30255
mp 1220 30256 4386
* 8918 519
s 30258
= 562 30259
imp 30260 89
all 30261
imp 30262 89
* 1 30259
+ 30264 127
= 690 30265
imp 30266 89
all 30267
imp 30268 89
imp 30269 89
imp 30263 30270
imp 30271 89
* 8935 519
s 30273
= 665 30274
imp 30275 89
all 30276
imp 30277 89
* 1 30274
+ 30279 112
= 690 30280
imp 30281 89
all 30282
imp 30283 89
imp 30284 89
imp 30278 30285
imp 30286 89
* 8952 519
s 30288
= 7 30289
imp 30290 89
all 30291
imp 30292 89
* 1 30289
+ 30294 5
= 690 30295
imp 30296 89
all 30297
imp 30298 89
imp 30299 89
imp 30293 30300
imp 30301 89
imp 30302 89
imp 30287 30303
imp 30304 89
imp 30305 89
imp 30272 30306
imp 30307 89
imp 30308 30137
imp 21655 30309
imp 29593 30310
* 1363 690
s 30312
= 1361 30313
imp 30314 89
all 30315
imp 30316 89
* 1 30313
+ 30318 364
= 739 30319
imp 30320 89
all 30321
imp 30322 89
imp 30323 89
imp 30317 30324
imp 30325 89
* 1380 690
s 30327
= 169 30328
imp 30329 89
all 30330
imp 30331 89
* 1 30328
+ 30333 17
= 739 30334
imp 30335 89
all 30336
imp 30337 89
imp 30338 89
imp 30332 30339
imp 30340 89
* 1397 690
s 30342
= 7 30343
imp 30344 89
all 30345
imp 30346 89
* 1 30343
+ 30348 5
= 739 30349
imp 30350 89
all 30351
imp 30352 89
imp 30353 89
imp 30347 30354
imp 30355 89
imp 30356 89
imp 30341 30357
imp 30358 89
imp 30359 89
imp 30326 30360
imp 30361 89
imp 30362 30190
imp 21693 30363
imp 29702 30364
all 30365
* 1607 739
s 30367
= 665 30368
imp 30369 89
all 30370
imp 30371 89
* 1 30368
+ 30373 112
= 1141 30374
imp 30375 89
all 30376
imp 30377 89
imp 30378 89
imp 30372 30379
imp 30380 89
* 1624 739
s 30382
= 169 30383
imp 30384 89
all 30385
imp 30386 89
* 1 30383
+ 30388 17
= 1141 30389
imp 30390 89
all 30391
imp 30392 89
imp 30393 89
imp 30387 30394
imp 30395 89
* 1641 739
s 30397
= 7 30398
imp 30399 89
all 30400
imp 30401 89
* 1 30398
+ 30403 5
= 1141 30404
imp 30405 89
all 30406
imp 30407 89
imp 30408 89
imp 30402 30409
imp 30410 89
imp 30411 89
imp 30396 30412
imp 30413 89
imp 30414 89
imp 30381 30415
imp 30416 89
imp 30417 30248
imp 30197 30418
imp 24642 30419
all 30420
all 30421
imp 3377 7777
imp 3326 30423
imp 24650 30424
all 30425
all 30426
all 30427
imp 2815 8016
imp 1220 30429
imp 29894 30430
all 30431
all 30432
all 30433
all 30434
imp 24065 8271
imp 1220 30436
imp 29912 30437
all 30438
all 30439
all 30440
all 30441
all 30442
imp 1328 14220
imp 1220 30444
imp 29924 30445
all 30446
all 30447
all 30448
all 30449
all 30450
all 30451
= 7835 1230
imp 30453 89
all 30454
imp 30455 89
imp 30456 89
imp 1228 30457
imp 30458 89
= 7835 1247
imp 30460 89
all 30461
imp 30462 89
imp 30463 89
imp 1245 30464
imp 30465 89
= 7835 1264
imp 30467 89
all 30468
imp 30469 89
imp 30470 89
imp 1262 30471
imp 30472 89
imp 30473 89
imp 30466 30474
imp 30475 89
imp 30476 89
imp 30459 30477
imp 30478 89
imp 1328 30479
imp 1220 30480
imp 29944 30481
all 30482
all 30483
all 30484
all 30485
all 30486
all 30487
all 30488
spec 1351 690 4386
spec 30489 519 30490
spec 30452 512 30491
spec 30443 364 30492
spec 30435 127 30493
spec 30428 112 30494
spec 30422 17 30495
spec 30366 5 30496
spec 30311 1 30497
mp 1216 30498 4386
mp 1220 30499 4386
mp 1328 30500 4386
mp 1277 30257 30501
mp 2187 30086 30502
intro 30503
intro 30504
gen 30505
gen 30506
gen 30507
gen 30508
intro 30509
intro 30510
gen 30511
gen 30512
gen 30513
gen 30514
gen 30515
mp 2718 29589 30516
intro 30517
mp 2003 4386 4386
intro 30519
intro 30520
mp 2503 4386 30521
intro 30522
dne 30523
mp 2001 30524 4386
intro 30525
mp 2003 4386 30526
= 665 2067
imp 30528 89
all 30529
imp 30530 89
+ 2073 112
= 2072 30532
imp 30533 89
all 30534
imp 30535 89
imp 30536 89
imp 30531 30537
imp 30538 89
imp 3401 2112
imp 30540 89
imp 30541 89
imp 30539 30542
imp 30543 89
imp 30544 89
imp 15557 30545
imp 30546 89
imp 30547 89
all 30548
imp 30549 89
+ 739 519
= 7 30551
imp 30552 89
all 30553
imp 30554 89
= 665 1870
imp 30556 89
all 30557
imp 30558 89
+ 1875 112
= 1203 30560
imp 30561 89
all 30562
imp 30563 89
imp 30564 89
imp 30559 30565
imp 30566 89
imp 2032 1914
imp 30568 89
imp 30569 89
imp 30567 30570
imp 30571 89
imp 30572 89
imp 30555 30573
imp 30574 89
imp 30575 89
all 30576
imp 30577 89
imp 30550 30578
imp 29706 30579
imp 27456 30580
imp 2452 2432
imp 30582 89
imp 30583 89
imp 2064 30584
imp 30585 89
imp 30586 89
all 30587
imp 30588 89
imp 2625 2605
imp 30590 89
imp 30591 89
imp 2565 30592
imp 30593 89
imp 30594 89
all 30595
imp 30596 89
imp 30589 30597
imp 29812 30598
imp 27563 30599
all 30600
= 12202 739
imp 30602 89
all 30603
imp 30604 89
imp 3497 3477
imp 30606 89
imp 30607 89
imp 24320 30608
imp 30609 89
imp 30610 89
all 30611
imp 30612 89
+ 1203 739
= 7 30614
imp 30615 89
all 30616
imp 30617 89
imp 2135 2115
imp 30619 89
imp 30620 89
imp 30618 30621
imp 30622 89
imp 30623 89
all 30624
imp 30625 89
imp 30613 30626
imp 30605 30627
imp 27702 30628
all 30629
all 30630
imp 2937 2917
imp 30632 89
imp 30633 89
imp 1736 30634
imp 30635 89
imp 30636 89
all 30637
imp 30638 89
+ 1440 364
= 7 30640
imp 30641 89
all 30642
imp 30643 89
imp 30644 30584
imp 30645 89
imp 30646 89
all 30647
imp 30648 89
imp 30639 30649
imp 27775 30650
imp 27771 30651
all 30652
all 30653
all 30654
imp 7898 7878
imp 30656 89
imp 30657 89
imp 1736 30658
imp 30659 89
imp 30660 89
all 30661
imp 30662 89
+ 2072 364
= 7 30664
imp 30665 89
all 30666
imp 30667 89
imp 30668 30608
imp 30669 89
imp 30670 89
all 30671
imp 30672 89
imp 30663 30673
imp 1732 30674
imp 27846 30675
all 30676
all 30677
all 30678
all 30679
imp 8137 8117
imp 30681 89
imp 30682 89
imp 1736 30683
imp 30684 89
imp 30685 89
all 30686
imp 30687 89
imp 1930 30634
imp 30689 89
imp 30690 89
all 30691
imp 30692 89
imp 30688 30693
imp 1732 30694
imp 27916 30695
all 30696
all 30697
all 30698
all 30699
all 30700
imp 8392 8372
imp 30702 89
imp 30703 89
imp 1736 30704
imp 30705 89
imp 30706 89
all 30707
imp 30708 89
= 7835 1938
imp 30710 89
all 30711
imp 30712 89
imp 30713 89
imp 1936 30714
imp 30715 89
= 7835 1953
imp 30717 89
all 30718
imp 30719 89
imp 30720 89
imp 1951 30721
imp 30722 89
= 7835 1968
imp 30724 89
all 30725
imp 30726 89
imp 30727 89
imp 1966 30728
imp 30729 89
imp 30730 89
imp 30723 30731
imp 30732 89
imp 30733 89
imp 30716 30734
imp 30735 89
imp 30736 89
imp 1930 30737
imp 30738 89
imp 30739 89
all 30740
imp 30741 89
imp 30709 30742
imp 1732 30743
imp 27969 30744
all 30745
all 30746
all 30747
all 30748
all 30749
all 30750
imp 14340 14320
imp 30752 89
imp 30753 89
imp 1736 30754
imp 30755 89
imp 30756 89
all 30757
imp 30758 89
imp 30759 1987
imp 1732 30760
imp 28100 30761
all 30762
all 30763
all 30764
all 30765
all 30766
all 30767
all 30768
= 14534 1876
imp 30770 89
all 30771
imp 30772 89
imp 30773 89
imp 1874 30774
imp 30775 89
= 14534 1891
imp 30777 89
all 30778
imp 30779 89
imp 30780 89
imp 1889 30781
imp 30782 89
= 14534 1906
imp 30784 89
all 30785
imp 30786 89
imp 30787 89
imp 1904 30788
imp 30789 89
imp 30790 89
imp 30783 30791
imp 30792 89
imp 30793 89
imp 30776 30794
imp 30795 89
imp 30796 89
imp 1736 30797
imp 30798 89
imp 30799 89
all 30800
imp 30801 89
imp 30802 1987
imp 1732 30803
imp 28121 30804
all 30805
all 30806
all 30807
all 30808
all 30809
all 30810
all 30811
all 30812
spec 1999 1141 4386
spec 30813 739 30814
spec 30769 690 30815
spec 30751 519 30816
spec 30701 512 30817
spec 30680 364 30818
spec 30655 127 30819
spec 30631 1 30820
spec 30601 51 30821
spec 30581 5 30822
mp 27431 30823 4386
mp 29597 30824 4386
imp 15557 27353
imp 30826 89
imp 30827 89
all 30828
imp 30829 89
imp 4878 30830
imp 4944 30831
all 30832
imp 24320 27385
imp 30834 89
imp 30835 89
all 30836
imp 30837 89
imp 30838 89
imp 24731 30839
imp 30840 89
imp 30841 89
all 30842
imp 30843 89
imp 4944 30844
imp 24316 30845
all 30846
all 30847
imp 30848 89
imp 30833 30849
imp 30850 89
imp 30851 89
imp 27172 30852
mp 30851 4386 4386
intro 30854
intro 30855
mp 30853 4386 30856
intro 30857
dne 30858
mp 30833 4386 4386
intro 30860
intro 30861
mp 30850 30859 30862
intro 30863
dne 30864
spec 30832 1 30865
mp 2004 30866 4386
mp 2001 30867 4386
mp 2379 30825 30868
intro 30869
intro 30870
gen 30871
mp 2560 4386 30872
= 364 168
imp 26196 27382
imp 30875 89
imp 30876 89
imp 24320 30877
imp 30878 89
imp 30879 89
all 30880
imp 30881 89
imp 30882 89
imp 24731 30883
imp 30884 89
imp 30885 89
all 30886
imp 30887 89
imp 4944 30888
imp 30874 30889
= 2065 2900
imp 30891 89
all 30892
imp 30893 89
+ 2905 519
= 2874 30895
imp 30896 89
all 30897
imp 30898 89
imp 30899 89
imp 30894 30900
imp 30901 89
imp 30902 89
imp 2949 30903
imp 30904 89
imp 30905 89
imp 2937 30906
imp 30907 89
imp 30908 89
imp 24432 30909
imp 30910 89
imp 30911 89
all 30912
imp 30913 89
imp 30914 89
imp 24845 30915
imp 30916 89
imp 30917 89
all 30918
imp 30919 89
imp 5385 30920
imp 24428 30921
all 30922
imp 2839 2477
imp 30924 89
imp 30925 89
imp 2827 30926
imp 30927 89
imp 30928 89
imp 2064 30929
imp 30930 89
imp 30931 89
all 30932
imp 30933 89
imp 5324 30934
imp 5385 30935
all 30936
all 30923
imp 30938 89
imp 30937 30939
imp 30940 89
imp 30941 89
imp 27260 30942
mp 30941 4386 4386
intro 30944
intro 30945
mp 30943 4386 30946
intro 30947
dne 30948
mp 30938 4386 4386
intro 30950
intro 30951
mp 30940 30949 30952
intro 30953
dne 30954
spec 30923 5 30955
spec 30890 1 30956
mp 2060 30957 4386
mp 2004 30958 4386
= 562 2083
imp 30960 89
all 30961
imp 30962 89
+ 2088 127
= 2072 30964
imp 30965 89
all 30966
imp 30967 89
imp 30968 89
imp 30963 30969
imp 30970 89
imp 30971 2112
imp 30972 89
imp 30973 89
imp 27211 30974
imp 30975 89
imp 30976 89
imp 30618 30977
imp 30978 89
imp 30979 89
all 30980
imp 30981 89
= 1361 2067
imp 30983 89
all 30984
imp 30985 89
+ 2073 364
= 2072 30987
imp 30988 89
all 30989
imp 30990 89
imp 30991 89
imp 30986 30992
imp 30993 89
imp 30994 27235
imp 30995 89
imp 30996 89
imp 30618 30997
imp 30998 89
imp 30999 89
all 31000
imp 31001 89
imp 31002 89
imp 30982 31003
imp 31004 89
imp 31005 89
all 31006
imp 31007 89
spec 31006 1 4386
= 562 3445
imp 31010 89
all 31011
imp 31012 89
+ 3450 127
= 2867 31014
imp 31015 89
all 31016
imp 31017 89
imp 31018 89
imp 31013 31019
imp 31020 89
imp 31021 3474
imp 31022 89
imp 31023 89
imp 24723 31024
imp 31025 89
imp 31026 89
imp 24320 31027
imp 31028 89
imp 31029 89
all 31030
imp 31031 89
imp 31032 30982
imp 30605 31033
imp 27702 31034
= 12214 1141
imp 31036 89
all 31037
imp 31038 89
+ 1440 1141
= 7 31040
imp 31041 89
all 31042
imp 31043 89
imp 31044 27289
imp 31045 89
imp 31046 89
all 31047
imp 31048 89
imp 24845 31049
imp 31039 31050
imp 27771 31051
all 31052
imp 24875 27843
all 31054
all 31055
+ 1141 1
= 31057 1203
imp 31058 89
all 31059
imp 31060 89
imp 24543 30658
imp 31062 89
imp 31063 89
all 31064
imp 31065 89
+ 2072 1203
= 7 31067
imp 31068 89
all 31069
imp 31070 89
imp 31071 30608
imp 31072 89
imp 31073 89
all 31074
imp 31075 89
imp 31066 31076
imp 31061 31077
imp 31056 31078
all 31079
all 31080
* 1191 2867
+ 31082 17
s 31083
* 31084 2874
s 31085
= 7 31086
imp 31087 89
all 31088
imp 31089 89
* 1 31086
+ 31091 5
= 7835 31092
imp 31093 89
all 31094
imp 31095 89
imp 31096 89
imp 31090 31097
imp 31098 89
imp 25006 31099
imp 24962 31100
all 31101
all 31102
+ 2389 364
= 7 31104
imp 31105 89
all 31106
imp 31107 89
imp 31108 30634
imp 31109 89
imp 31110 89
all 31111
imp 31112 89
imp 30688 31113
imp 24985 31114
imp 31103 31115
all 31116
all 31117
all 31118
* 1191 2874
+ 31120 17
s 31121
* 31122 7835
s 31123
= 7 31124
imp 31125 89
all 31126
imp 31127 89
* 1 31124
+ 31129 5
= 8074 31130
imp 31131 89
all 31132
imp 31133 89
imp 31134 89
imp 31128 31135
imp 31136 89
imp 25032 31137
imp 1196 31138
all 31139
all 31140
+ 2867 364
= 7 31142
imp 31143 89
all 31144
imp 31145 89
imp 31146 30658
imp 31147 89
imp 31148 89
all 31149
imp 31150 89
imp 30709 31151
imp 1732 31152
imp 31141 31153
all 31154
all 31155
all 31156
all 31157
* 1451 8074
s 31159
= 7 31160
imp 31161 89
all 31162
imp 31163 89
* 1 31160
+ 31165 5
= 8329 31166
imp 31167 89
all 31168
imp 31169 89
imp 31170 89
imp 31164 31171
imp 31172 89
imp 25184 31173
imp 1196 31174
all 31175
all 31176
imp 1930 30683
imp 31178 89
imp 31179 89
all 31180
imp 31181 89
imp 30759 31182
imp 1732 31183
imp 31177 31184
all 31185
all 31186
all 31187
all 31188
all 31189
* 168 14534
s 31191
= 7 31192
imp 31193 89
all 31194
imp 31195 89
* 1 31192
+ 31197 5
= 14900 31198
imp 31199 89
all 31200
imp 31201 89
imp 31202 89
imp 31196 31203
imp 31204 89
= 8532 1459
imp 31206 89
all 31207
imp 31208 89
imp 31209 89
imp 1457 31210
imp 31211 89
imp 31205 31212
imp 1196 31213
all 31214
all 31215
imp 14597 14577
imp 31217 89
imp 31218 89
imp 1736 31219
imp 31220 89
imp 31221 89
all 31222
imp 31223 89
= 8329 1938
imp 31225 89
all 31226
imp 31227 89
imp 31228 89
imp 1936 31229
imp 31230 89
= 8329 1953
imp 31232 89
all 31233
imp 31234 89
imp 31235 89
imp 1951 31236
imp 31237 89
= 8329 1968
imp 31239 89
all 31240
imp 31241 89
imp 31242 89
imp 1966 31243
imp 31244 89
imp 31245 89
imp 31238 31246
imp 31247 89
imp 31248 89
imp 31231 31249
imp 31250 89
imp 31251 89
imp 1930 31252
imp 31253 89
imp 31254 89
all 31255
imp 31256 89
imp 31224 31257
imp 1732 31258
imp 31216 31259
all 31260
all 31261
all 31262
all 31263
all 31264
all 31265
* 168 14900
s 31267
= 7 31268
imp 31269 89
all 31270
imp 31271 89
* 1 31268
+ 31273 5
= 15104 31274
imp 31275 89
all 31276
imp 31277 89
imp 31278 89
imp 31272 31279
imp 31280 89
imp 31281 1466
imp 1196 31282
all 31283
all 31284
imp 14963 14943
imp 31286 89
imp 31287 89
imp 1736 31288
imp 31289 89
imp 31290 89
all 31291
imp 31292 89
imp 31293 1987
imp 1732 31294
imp 31285 31295
all 31296
all 31297
all 31298
all 31299
all 31300
all 31301
all 31302
= 25417 1442
imp 31304 89
all 31305
imp 31306 89
imp 31307 89
imp 1439 31308
imp 31309 89
imp 31310 1466
imp 1196 31311
all 31312
all 31313
= 15104 1876
imp 31315 89
all 31316
imp 31317 89
imp 31318 89
imp 1874 31319
imp 31320 89
= 15104 1891
imp 31322 89
all 31323
imp 31324 89
imp 31325 89
imp 1889 31326
imp 31327 89
= 15104 1906
imp 31329 89
all 31330
imp 31331 89
imp 31332 89
imp 1904 31333
imp 31334 89
imp 31335 89
imp 31328 31336
imp 31337 89
imp 31338 89
imp 31321 31339
imp 31340 89
imp 31341 89
imp 1736 31342
imp 31343 89
imp 31344 89
all 31345
imp 31346 89
imp 31347 1987
imp 1732 31348
imp 31314 31349
all 31350
all 31351
all 31352
all 31353
all 31354
all 31355
all 31356
all 31357
spec 1999 1440 4386
spec 31358 1203 31359
spec 31303 1141 31360
spec 31266 739 31361
spec 31190 690 31362
spec 31158 519 31363
spec 31119 512 31364
spec 31081 364 31365
spec 31053 5 31366
spec 31035 1 31367
mp 27563 31368 4386
mp 29812 31369 4386
mp 2440 31370 4386
mp 2613 4386 31371
imp 30994 2115
imp 31373 89
imp 31374 89
imp 30618 31375
imp 31376 89
imp 31377 89
all 31378
imp 31379 89
imp 26204 31380
imp 30605 31381
imp 27702 31382
= 1606 2869
imp 31384 89
all 31385
imp 31386 89
+ 2875 512
= 2874 31388
imp 31389 89
all 31390
imp 31391 89
imp 31392 89
imp 31387 31393
imp 31394 89
imp 31395 2917
imp 31396 89
imp 31397 89
imp 24432 31398
imp 31399 89
imp 31400 89
all 31401
imp 31402 89
= 1606 2384
imp 31404 89
all 31405
imp 31406 89
+ 2390 512
= 2389 31408
imp 31409 89
all 31410
imp 31411 89
imp 31412 89
imp 31407 31413
imp 31414 89
imp 31415 2432
imp 31416 89
imp 31417 89
imp 31044 31418
imp 31419 89
imp 31420 89
all 31421
imp 31422 89
imp 31403 31423
imp 31039 31424
imp 27771 31425
all 31426
spec 31081 17 31365
spec 31427 1 31428
spec 31383 112 31429
mp 27563 31430 4386
mp 29812 31431 4386
mp 2488 31432 4386
mp 2661 31372 31433
intro 31434
mp 2664 31009 31435
intro 31436
intro 31437
mp 2488 4386 4386
intro 31439
intro 31440
mp 2490 4386 31441
intro 31442
dne 31443
mp 2488 31438 31444
intro 31445
mp 2440 4386 4386
intro 31447
intro 31448
mp 2490 4386 31449
intro 31450
dne 31451
mp 2440 31446 31452
intro 31453
mp 2491 31454 4386
mp 31008 4386 31455
intro 31456
gen 31457
mp 2493 30959 31458
intro 31459
dne 31460
intro 31461
intro 31462
gen 31463
gen 31464
mp 2671 30873 31465
intro 31466
mp 2674 30527 31467
intro 31468
intro 31469
intro 31470
intro 31471
gen 31472
gen 31473
gen 31474
gen 31475
gen 31476
gen 31477
gen 31478
gen 31479
gen 31480
gen 31481
mp 2690 30518 31482
intro 31483
mp 2186 4386 30521
intro 31485
dne 31486
mp 2001 31487 4386
intro 31488
mp 2003 4386 31489
= 665 2324
imp 31491 89
all 31492
imp 31493 89
+ 2329 112
= 1440 31495
imp 31496 89
all 31497
imp 31498 89
imp 31499 89
imp 31494 31500
imp 31501 89
imp 2352 2602
imp 31503 89
imp 31504 89
imp 31502 31505
imp 31506 89
imp 31507 89
imp 15557 31508
imp 31509 89
imp 31510 89
all 31511
imp 31512 89
= 665 1740
imp 31514 89
all 31515
imp 31516 89
+ 1745 112
= 1141 31518
imp 31519 89
all 31520
imp 31521 89
imp 31522 89
imp 31517 31523
imp 31524 89
imp 2533 1788
imp 31526 89
imp 31527 89
imp 31525 31528
imp 31529 89
imp 31530 89
imp 15557 31531
imp 31532 89
imp 31533 89
all 31534
imp 31535 89
imp 31513 31536
imp 29706 31537
imp 29702 31538
imp 2064 30621
imp 31540 89
imp 31541 89
all 31542
imp 31543 89
imp 2064 1920
imp 31545 89
imp 31546 89
all 31547
imp 31548 89
imp 31544 31549
imp 29812 31550
imp 24642 31551
all 31552
imp 24320 30584
imp 31554 89
imp 31555 89
all 31556
imp 31557 89
imp 24320 30592
imp 31559 89
imp 31560 89
all 31561
imp 31562 89
imp 31558 31563
imp 30605 31564
imp 24650 31565
all 31566
all 31567
imp 1736 30608
imp 31569 89
imp 31570 89
all 31571
imp 31572 89
imp 1736 30621
imp 31574 89
imp 31575 89
all 31576
imp 31577 89
imp 31573 31578
imp 27775 31579
imp 24764 31580
all 31581
all 31582
all 31583
imp 1196 24876
all 31585
all 31586
imp 1736 30584
imp 31588 89
imp 31589 89
all 31590
imp 31591 89
imp 30639 31592
imp 1732 31593
imp 31587 31594
all 31595
all 31596
all 31597
all 31598
imp 24977 29170
imp 1196 31600
all 31601
all 31602
= 2867 1807
imp 31604 89
all 31605
imp 31606 89
imp 31607 89
imp 1805 31608
imp 31609 89
= 2867 1822
imp 31611 89
all 31612
imp 31613 89
imp 31614 89
imp 1820 31615
imp 31616 89
= 2867 1837
imp 31618 89
all 31619
imp 31620 89
imp 31621 89
imp 1835 31622
imp 31623 89
imp 31624 89
imp 31617 31625
imp 31626 89
imp 31627 89
imp 31610 31628
imp 31629 89
imp 31630 89
imp 1736 31631
imp 31632 89
imp 31633 89
all 31634
imp 31635 89
imp 30663 31636
imp 1732 31637
imp 31603 31638
all 31639
all 31640
all 31641
all 31642
all 31643
imp 25006 748
imp 1196 31645
all 31646
all 31647
imp 30688 1856
imp 1732 31649
imp 31648 31650
all 31651
all 31652
all 31653
all 31654
all 31655
all 31656
= 8532 1205
imp 31658 89
all 31659
imp 31660 89
imp 31661 89
imp 1202 31662
imp 31663 89
imp 31664 748
imp 1196 31665
all 31666
all 31667
= 8329 1746
imp 31669 89
all 31670
imp 31671 89
imp 31672 89
imp 1744 31673
imp 31674 89
= 8329 1763
imp 31676 89
all 31677
imp 31678 89
imp 31679 89
imp 1761 31680
imp 31681 89
= 8329 1780
imp 31683 89
all 31684
imp 31685 89
imp 31686 89
imp 1778 31687
imp 31688 89
imp 31689 89
imp 31682 31690
imp 31691 89
imp 31692 89
imp 31675 31693
imp 31694 89
imp 31695 89
imp 1736 31696
imp 31697 89
imp 31698 89
all 31699
imp 31700 89
imp 31701 1856
imp 1732 31702
imp 31668 31703
all 31704
all 31705
all 31706
all 31707
all 31708
all 31709
all 31710
spec 1867 739 4386
spec 31711 690 31712
spec 31657 519 31713
spec 31644 512 31714
spec 31599 364 31715
spec 31584 127 31716
spec 31568 1 31717
spec 31553 51 31718
spec 31539 5 31719
mp 29593 31720 4386
mp 29597 31721 4386
= 562 2354
imp 31723 89
all 31724
imp 31725 89
+ 2359 127
= 1440 31727
imp 31728 89
all 31729
imp 31730 89
imp 31731 89
imp 31726 31732
imp 31733 89
imp 31734 89
imp 2352 31735
imp 31736 89
imp 31737 89
imp 2337 31738
imp 31739 89
imp 31740 89
imp 15557 31741
imp 31742 89
imp 31743 89
all 31744
imp 31745 89
imp 4878 31746
imp 4944 31747
all 31748
= 1606 2415
imp 31750 89
all 31751
imp 31752 89
+ 2420 512
= 2389 31754
imp 31755 89
all 31756
imp 31757 89
imp 31758 89
imp 31753 31759
imp 31760 89
imp 31761 89
imp 2464 31762
imp 31763 89
imp 31764 89
imp 2452 31765
imp 31766 89
imp 31767 89
imp 24320 31768
imp 31769 89
imp 31770 89
all 31771
imp 31772 89
imp 31773 89
imp 29625 31774
imp 31775 89
imp 31776 89
all 31777
imp 31778 89
imp 4944 31779
imp 24316 31780
all 31781
all 31782
imp 31783 89
imp 31749 31784
imp 31785 89
imp 31786 89
imp 27172 31787
mp 31786 4386 4386
intro 31789
intro 31790
mp 31788 4386 31791
intro 31792
dne 31793
mp 31749 4386 4386
intro 31795
intro 31796
mp 31785 31794 31797
intro 31798
dne 31799
spec 31748 1 31800
mp 2004 31801 4386
mp 2001 31802 4386
mp 2056 31722 31803
intro 31804
intro 31805
gen 31806
mp 2238 4386 31807
= 1361 2384
imp 31809 89
all 31810
imp 31811 89
+ 2390 364
= 2389 31813
imp 31814 89
all 31815
imp 31816 89
imp 31817 89
imp 31812 31818
imp 31819 89
imp 31820 31765
imp 31821 89
imp 31822 89
imp 24320 31823
imp 31824 89
imp 31825 89
all 31826
imp 31827 89
imp 31828 89
imp 29625 31829
imp 31830 89
imp 31831 89
all 31832
imp 31833 89
imp 4944 31834
imp 30874 31835
= 2065 3460
imp 31837 89
all 31838
imp 31839 89
+ 3465 519
= 2867 31841
imp 31842 89
all 31843
imp 31844 89
imp 31845 89
imp 31840 31846
imp 31847 89
imp 31848 89
imp 3509 31849
imp 31850 89
imp 31851 89
imp 3497 31852
imp 31853 89
imp 31854 89
imp 24432 31855
imp 31856 89
imp 31857 89
all 31858
imp 31859 89
imp 31860 89
imp 29734 31861
imp 31862 89
imp 31863 89
all 31864
imp 31865 89
imp 5385 31866
imp 24428 31867
all 31868
imp 3401 2160
imp 31870 89
imp 31871 89
imp 3389 31872
imp 31873 89
imp 31874 89
imp 2064 31875
imp 31876 89
imp 31877 89
all 31878
imp 31879 89
imp 5324 31880
imp 5385 31881
all 31882
all 31869
imp 31884 89
imp 31883 31885
imp 31886 89
imp 31887 89
imp 27260 31888
mp 31887 4386 4386
intro 31890
intro 31891
mp 31889 4386 31892
intro 31893
dne 31894
mp 31884 4386 4386
intro 31896
intro 31897
mp 31886 31895 31898
intro 31899
dne 31900
spec 31869 5 31901
spec 31836 1 31902
mp 2060 31903 4386
mp 2004 31904 4386
= 562 2339
imp 31906 89
all 31907
imp 31908 89
+ 2344 127
= 1440 31910
imp 31911 89
all 31912
imp 31913 89
imp 31914 89
imp 31909 31915
imp 31916 89
imp 31917 2602
imp 31918 89
imp 31919 89
imp 29666 31920
imp 31921 89
imp 31922 89
imp 24320 31923
imp 31924 89
imp 31925 89
all 31926
imp 31927 89
= 1361 2324
imp 31929 89
all 31930
imp 31931 89
+ 2329 364
= 1440 31933
imp 31934 89
all 31935
imp 31936 89
imp 31937 89
imp 31932 31938
imp 31939 89
= 1606 2354
imp 31941 89
all 31942
imp 31943 89
+ 2359 512
= 1440 31945
imp 31946 89
all 31947
imp 31948 89
imp 31949 89
imp 31944 31950
imp 31951 89
imp 31952 89
imp 2637 31953
imp 31954 89
imp 31955 89
imp 31940 31956
imp 31957 89
imp 31958 89
imp 24320 31959
imp 31960 89
imp 31961 89
all 31962
imp 31963 89
imp 31964 89
imp 31928 31965
imp 31966 89
imp 31967 89
all 31968
imp 31969 89
spec 31968 1 4386
= 562 2400
imp 31972 89
all 31973
imp 31974 89
+ 2405 127
= 2389 31976
imp 31977 89
all 31978
imp 31979 89
imp 31980 89
imp 31975 31981
imp 31982 89
imp 31983 2429
imp 31984 89
imp 31985 89
imp 29617 31986
imp 31987 89
imp 31988 89
imp 24320 31989
imp 31990 89
imp 31991 89
all 31992
imp 31993 89
imp 31994 31928
imp 30605 31995
imp 24650 31996
imp 29734 29783
imp 31039 31998
imp 24764 31999
all 32000
imp 24543 30634
imp 32002 89
imp 32003 89
all 32004
imp 32005 89
imp 24543 30584
imp 32007 89
imp 32008 89
all 32009
imp 32010 89
imp 32006 32011
imp 31061 32012
imp 24879 32013
all 32014
all 32015
imp 30663 31573
imp 24985 32017
imp 24981 32018
all 32019
all 32020
all 32021
imp 30688 30639
imp 1732 32023
imp 25010 32024
all 32025
all 32026
all 32027
all 32028
= 7835 1807
imp 32030 89
all 32031
imp 32032 89
imp 32033 89
imp 1805 32034
imp 32035 89
= 7835 1822
imp 32037 89
all 32038
imp 32039 89
imp 32040 89
imp 1820 32041
imp 32042 89
= 7835 1837
imp 32044 89
all 32045
imp 32046 89
imp 32047 89
imp 1835 32048
imp 32049 89
imp 32050 89
imp 32043 32051
imp 32052 89
imp 32053 89
imp 32036 32054
imp 32055 89
imp 32056 89
imp 1736 32057
imp 32058 89
imp 32059 89
all 32060
imp 32061 89
imp 30709 32062
imp 1732 32063
imp 25043 32064
all 32065
all 32066
all 32067
all 32068
all 32069
imp 30759 1856
imp 1732 32071
imp 25188 32072
all 32073
all 32074
all 32075
all 32076
all 32077
all 32078
= 14534 1746
imp 32080 89
all 32081
imp 32082 89
imp 32083 89
imp 1744 32084
imp 32085 89
= 14534 1763
imp 32087 89
all 32088
imp 32089 89
imp 32090 89
imp 1761 32091
imp 32092 89
= 14534 1780
imp 32094 89
all 32095
imp 32096 89
imp 32097 89
imp 1778 32098
imp 32099 89
imp 32100 89
imp 32093 32101
imp 32102 89
imp 32103 89
imp 32086 32104
imp 32105 89
imp 32106 89
imp 1736 32107
imp 32108 89
imp 32109 89
all 32110
imp 32111 89
imp 32112 1856
imp 1732 32113
imp 25380 32114
all 32115
all 32116
all 32117
all 32118
all 32119
all 32120
all 32121
spec 1867 1203 4386
spec 32122 1141 32123
spec 32079 739 32124
spec 32070 690 32125
spec 32029 519 32126
spec 32022 512 32127
spec 32016 364 32128
spec 32001 5 32129
spec 31997 1 32130
mp 24642 32131 4386
mp 29812 32132 4386
mp 2123 32133 4386
mp 2258 4386 32134
imp 31820 2432
imp 32136 89
imp 32137 89
imp 24320 32138
imp 32139 89
imp 32140 89
all 32141
imp 32142 89
imp 31940 2605
imp 32144 89
imp 32145 89
imp 24320 32146
imp 32147 89
imp 32148 89
all 32149
imp 32150 89
imp 32143 32151
imp 30605 32152
imp 24650 32153
= 1606 3430
imp 32155 89
all 32156
imp 32157 89
+ 3435 512
= 2867 32159
imp 32160 89
all 32161
imp 32162 89
imp 32163 89
imp 32158 32164
imp 32165 89
imp 32166 3477
imp 32167 89
imp 32168 89
imp 24432 32169
imp 32170 89
imp 32171 89
all 32172
imp 32173 89
= 1606 2067
imp 32175 89
all 32176
imp 32177 89
+ 2073 512
= 2072 32179
imp 32180 89
all 32181
imp 32182 89
imp 32183 89
imp 32178 32184
imp 32185 89
imp 32186 2115
imp 32187 89
imp 32188 89
imp 24432 32189
imp 32190 89
imp 32191 89
all 32192
imp 32193 89
imp 32174 32194
imp 31039 32195
imp 24764 32196
all 32197
spec 32016 17 32128
spec 32198 1 32199
spec 32154 112 32200
mp 24642 32201 4386
mp 29812 32202 4386
mp 2171 32203 4386
mp 2294 32135 32204
intro 32205
mp 2297 31971 32206
intro 32207
intro 32208
mp 2171 4386 4386
intro 32210
intro 32211
mp 2173 4386 32212
intro 32213
dne 32214
mp 2171 32209 32215
intro 32216
mp 2123 4386 4386
intro 32218
intro 32219
mp 2173 4386 32220
intro 32221
dne 32222
mp 2123 32217 32223
intro 32224
mp 2174 32225 4386
mp 31970 4386 32226
intro 32227
gen 32228
mp 2176 31905 32229
intro 32230
dne 32231
intro 32232
intro 32233
gen 32234
gen 32235
mp 2304 31808 32236
intro 32237
mp 2307 31490 32238
intro 32239
intro 32240
intro 32241
intro 32242
gen 32243
gen 32244
gen 32245
gen 32246
gen 32247
gen 32248
gen 32249
gen 32250
gen 32251
mp 2322 31484 32252
intro 32253
imp 28940 89
imp 2509 32255
imp 32256 89
imp 32257 89
all 32258
imp 32259 89
s 28386
+ 32261 1
= 32262 1926
imp 32263 89
all 32264
imp 32265 89
imp 28443 89
imp 32266 32267
imp 32268 89
spec 32258 12310 4386
= 12397 5
imp 32271 89
all 32272
imp 32273 89
+ 127 512
= 1 1926
spec 28978 127 28979
refl 1522
law 32278
subst 32276 1522 32275 32277 32279
+ 512 690
= 7 32281
imp 32282 89
all 32283
imp 32284 89
subst 28941 12310 28986 28988 28943
= 24880 519
imp 32287 89
all 32288
imp 32289 89
= 12202 5
imp 32291 89
all 32292
imp 32293 89
+ 512 5
= 28971 32295
imp 32296 89
all 32297
imp 32298 89
imp 32294 32299
imp 683 32300
= 665 519
imp 32302 89
all 32303
imp 32304 89
= 4053 28386
imp 32306 89
all 32307
imp 32308 89
imp 108 32309
imp 32305 32310
all 32311
spec 731 1 4386
spec 730 127 32313
spec 32312 512 32314
spec 32301 512 32315
mp 1736 32316 4386
spec 92 512 4386
mp 32290 32317 32318
subst 32285 28986 12310 32286 32319
subst 32274 32275 1522 32280 32320
mp 32266 4386 32321
imp 28316 28500
imp 919 32323
imp 27456 32324
imp 28369 28561
imp 21732 32326
imp 27563 32327
all 32328
imp 8016 28622
imp 3326 32330
imp 27702 32331
all 32332
all 32333
imp 8271 28685
imp 28376 32335
imp 27771 32336
all 32337
all 32338
all 32339
imp 14220 28749
imp 1220 32341
imp 27846 32342
all 32343
all 32344
all 32345
all 32346
imp 14476 28807
imp 1220 32348
imp 27916 32349
all 32350
all 32351
all 32352
all 32353
all 32354
imp 14842 28842
imp 1220 32356
imp 27969 32357
all 32358
all 32359
all 32360
all 32361
all 32362
all 32363
imp 26002 1579
imp 1220 32365
imp 28100 32366
all 32367
all 32368
all 32369
all 32370
all 32371
all 32372
all 32373
imp 28888 1579
imp 1220 32375
imp 28121 32376
all 32377
all 32378
all 32379
all 32380
all 32381
all 32382
all 32383
all 32384
spec 1591 1141 4386
spec 32385 739 32386
spec 32374 690 32387
spec 32364 519 32388
spec 32355 512 32389
spec 32347 364 32390
spec 32340 1 32391
spec 32334 112 32392
spec 32329 17 32393
spec 32325 5 32394
mp 27431 32395 4386
imp 25541 186
imp 683 32397
spec 16354 127 16355
spec 32398 364 32399
mp 1736 32400 4386
mp 29597 32401 4386
mp 2008 32396 32402
mp 1919 32403 4386
mp 28443 32322 32404
intro 32405
mp 32269 32270 32406
intro 32407
intro 32408
mp 1919 4386 4386
intro 32410
intro 32411
mp 1921 4386 32412
intro 32413
dne 32414
mp 1919 32409 32415
intro 32416
mp 1736 4386 4386
intro 32418
intro 32419
mp 1921 4386 32420
intro 32421
dne 32422
mp 1736 32417 32423
intro 32424
mp 1922 32425 4386
mp 32260 4386 32426
intro 32427
gen 32428
mp 1924 4386 32429
intro 32430
dne 32431
intro 32432
intro 32433
intro 32434
gen 32435
gen 32436
gen 32437
gen 32438
gen 32439
gen 32440
gen 32441
gen 32442
gen 32443
gen 32444
mp 2000 32254 32445
intro 32446
= 1361 1932
imp 32448 89
all 32449
imp 32450 89
+ 1937 364
= 739 32452
imp 32453 89
all 32454
imp 32455 89
imp 32456 89
imp 32451 32457
imp 32458 89
= 562 1947
imp 32460 89
all 32461
imp 32462 89
+ 1952 127
= 739 32464
imp 32465 89
all 32466
imp 32467 89
imp 32468 89
imp 32463 32469
imp 32470 89
imp 32471 2224
imp 32472 89
imp 32473 89
imp 32459 32474
imp 32475 89
imp 32476 89
imp 2008 32477
imp 32478 89
imp 32479 89
all 32480
imp 32481 89
spec 32480 1 4386
* 15404 1141
s 32484
= 1361 32485
imp 32486 89
all 32487
imp 32488 89
* 1 32485
+ 32490 364
= 1203 32491
imp 32492 89
all 32493
imp 32494 89
imp 32495 89
imp 32489 32496
imp 32497 89
* 15421 1141
s 32499
= 562 32500
imp 32501 89
all 32502
imp 32503 89
* 1 32500
+ 32505 127
= 1203 32506
imp 32507 89
all 32508
imp 32509 89
imp 32510 89
imp 32504 32511
imp 32512 89
* 15438 1141
s 32514
= 7 32515
imp 32516 89
all 32517
imp 32518 89
* 1 32515
+ 32520 5
= 1203 32521
imp 32522 89
all 32523
imp 32524 89
imp 32525 89
imp 32519 32526
imp 32527 89
imp 32528 89
imp 32513 32529
imp 32530 89
imp 32531 89
imp 32498 32532
imp 32533 89
* 15404 690
s 32535
= 1361 32536
imp 32537 89
all 32538
imp 32539 89
* 1 32536
+ 32541 364
= 739 32542
imp 32543 89
all 32544
imp 32545 89
imp 32546 89
imp 32540 32547
imp 32548 89
* 15421 690
s 32550
= 562 32551
imp 32552 89
all 32553
imp 32554 89
* 1 32551
+ 32556 127
= 739 32557
imp 32558 89
all 32559
imp 32560 89
imp 32561 89
imp 32555 32562
imp 32563 89
* 15438 690
s 32565
= 7 32566
imp 32567 89
all 32568
imp 32569 89
* 1 32566
+ 32571 5
= 739 32572
imp 32573 89
all 32574
imp 32575 89
imp 32576 89
imp 32570 32577
imp 32578 89
imp 32579 89
imp 32564 32580
imp 32581 89
imp 32582 89
imp 32549 32583
imp 32584 89
imp 32534 32585
imp 919 32586
imp 29702 32587
* 8713 1203
s 32589
= 1606 32590
imp 32591 89
all 32592
imp 32593 89
* 1 32590
+ 32595 512
= 1440 32596
imp 32597 89
all 32598
imp 32599 89
imp 32600 89
imp 32594 32601
imp 32602 89
* 8730 1203
s 32604
= 169 32605
imp 32606 89
all 32607
imp 32608 89
* 1 32605
+ 32610 17
= 1440 32611
imp 32612 89
all 32613
imp 32614 89
imp 32615 89
imp 32609 32616
imp 32617 89
* 8747 1203
s 32619
= 7 32620
imp 32621 89
all 32622
imp 32623 89
* 1 32620
+ 32625 5
= 1440 32626
imp 32627 89
all 32628
imp 32629 89
imp 32630 89
imp 32624 32631
imp 32632 89
imp 32633 89
imp 32618 32634
imp 32635 89
imp 32636 89
imp 32603 32637
imp 32638 89
* 8713 739
s 32640
= 1606 32641
imp 32642 89
all 32643
imp 32644 89
* 1 32641
+ 32646 512
= 1141 32647
imp 32648 89
all 32649
imp 32650 89
imp 32651 89
imp 32645 32652
imp 32653 89
* 8730 739
s 32655
= 169 32656
imp 32657 89
all 32658
imp 32659 89
* 1 32656
+ 32661 17
= 1141 32662
imp 32663 89
all 32664
imp 32665 89
imp 32666 89
imp 32660 32667
imp 32668 89
* 8747 739
s 32670
= 7 32671
imp 32672 89
all 32673
imp 32674 89
* 1 32671
+ 32676 5
= 1141 32677
imp 32678 89
all 32679
imp 32680 89
imp 32681 89
imp 32675 32682
imp 32683 89
imp 32684 89
imp 32669 32685
imp 32686 89
imp 32687 89
imp 32654 32688
imp 32689 89
imp 32639 32690
imp 21732 32691
imp 24642 32692
all 32693
imp 7777 3377
imp 3326 32695
imp 24650 32696
all 32697
all 32698
imp 8016 2815
imp 28376 32700
imp 24764 32701
all 32702
all 32703
all 32704
imp 8271 7777
imp 1220 32706
imp 31587 32707
all 32708
all 32709
all 32710
all 32711
imp 14220 29544
imp 1220 32713
imp 31603 32714
all 32715
all 32716
all 32717
all 32718
all 32719
imp 14476 1328
imp 1220 32721
imp 31648 32722
all 32723
all 32724
all 32725
all 32726
all 32727
all 32728
= 8074 1230
imp 32730 89
all 32731
imp 32732 89
imp 32733 89
imp 1228 32734
imp 32735 89
= 8074 1247
imp 32737 89
all 32738
imp 32739 89
imp 32740 89
imp 1245 32741
imp 32742 89
= 8074 1264
imp 32744 89
all 32745
imp 32746 89
imp 32747 89
imp 1262 32748
imp 32749 89
imp 32750 89
imp 32743 32751
imp 32752 89
imp 32753 89
imp 32736 32754
imp 32755 89
imp 32756 1328
imp 1220 32757
imp 31668 32758
all 32759
all 32760
all 32761
all 32762
all 32763
all 32764
all 32765
spec 1339 739 4386
spec 32766 690 32767
spec 32729 519 32768
spec 32720 512 32769
spec 32712 364 32770
spec 32705 1 32771
spec 32699 112 32772
spec 32694 17 32773
spec 32588 5 32774
mp 29593 32775 4386
mp 2008 32776 32402
mp 1793 32777 4386
mp 1850 32418 32778
intro 32779
mp 1853 32483 32780
intro 32781
intro 32782
mp 1793 4386 4386
intro 32784
intro 32785
mp 1795 4386 32786
intro 32787
dne 32788
mp 1793 32783 32789
intro 32790
mp 1795 4386 32420
intro 32792
dne 32793
mp 1736 32791 32794
intro 32795
mp 1796 32796 4386
mp 32482 4386 32797
intro 32798
gen 32799
mp 1798 4386 32800
intro 32801
dne 32802
intro 32803
intro 32804
intro 32805
gen 32806
gen 32807
gen 32808
gen 32809
gen 32810
gen 32811
gen 32812
gen 32813
gen 32814
mp 1868 32447 32815
intro 32816
imp 318 17914
imp 121 32818
spec 214 5 4386
spec 32819 1 32820
= 665 6
imp 32822 89
all 32823
imp 32824 89
imp 32825 121
spec 306 5 4386
spec 32826 1 32827
imp 23531 16351
spec 110 6 4386
spec 32829 193 32830
mp 1725 32831 4386
mp 173 32828 32832
mp 108 32821 32833
spec 306 1 4386
spec 305 5 32835
= 193 6
imp 21397 186
spec 110 193 4386
spec 32838 6 32839
subst 23518 6 193 4386 23550
mp 32837 32840 32841
mp 15963 32836 32842
mp 204 32834 32843
intro 32844
gen 32845
gen 32846
mp 1728 32817 32847
intro 32848
= 7 13605
imp 32850 89
all 32851
imp 32852 89
+ 13610 5
= 1141 32854
imp 32855 89
all 32856
imp 32857 89
imp 32858 89
imp 32853 32859
imp 32860 89
= 512 1
imp 32861 32862
imp 26323 32863
= 169 13698
imp 32865 89
all 32866
imp 32867 89
+ 13703 17
= 1203 32869
imp 32870 89
all 32871
imp 32872 89
imp 32873 89
imp 32868 32874
imp 32875 89
= 7 13698
imp 32877 89
all 32878
imp 32879 89
+ 13703 5
= 1203 32881
imp 32882 89
all 32883
imp 32884 89
imp 32885 89
imp 32880 32886
imp 32887 89
imp 32888 104
imp 32876 32889
all 32890
* 222 1203
s 32892
= 169 32893
imp 32894 89
all 32895
imp 32896 89
* 1 32893
+ 32898 17
= 1440 32899
imp 32900 89
all 32901
imp 32902 89
imp 32903 89
imp 32897 32904
imp 32905 89
= 7 32893
imp 32907 89
all 32908
imp 32909 89
+ 32898 5
= 1440 32911
imp 32912 89
all 32913
imp 32914 89
imp 32915 89
imp 32910 32916
imp 32917 89
imp 32918 104
imp 32906 32919
all 32920
all 32921
= 2072 462
imp 32923 89
all 32924
imp 32925 89
imp 32926 89
imp 460 32927
imp 32928 89
= 2072 617
imp 32930 89
all 32931
imp 32932 89
imp 32933 89
imp 616 32934
imp 32935 89
imp 32936 104
imp 32929 32937
all 32938
all 32939
all 32940
spec 630 690 4386
spec 32941 519 32942
spec 32922 1362 32943
spec 32891 364 32944
spec 32864 17 32945
mp 1622 32946 4386
mp 1674 32947 4386
mp 1705 4386 32948
= 7 13620
imp 32950 89
all 32951
imp 32952 89
+ 13625 5
= 1141 32954
imp 32955 89
all 32956
imp 32957 89
imp 32958 89
imp 32953 32959
imp 32960 89
imp 32961 28987
imp 26335 32962
= 7 13713
imp 32964 89
all 32965
imp 32966 89
+ 13718 5
= 1203 32968
imp 32969 89
all 32970
imp 32971 89
imp 32972 89
imp 32967 32973
imp 32974 89
imp 32975 104
imp 13726 32976
all 32977
spec 32922 1379 32943
spec 32978 127 32979
spec 32963 5 32980
mp 1639 32981 4386
mp 1686 32982 4386
mp 1706 4386 32983
imp 13648 18303
imp 26347 32985
imp 13741 104
imp 26389 32987
all 32988
spec 32922 1396 32943
spec 32989 112 32990
spec 32986 1 32991
mp 1656 32992 4386
mp 1698 32993 4386
mp 1707 32984 32994
intro 32995
mp 1710 32949 32996
intro 32997
intro 32998
mp 1698 4386 4386
intro 33000
intro 33001
mp 1700 4386 33002
intro 33003
dne 33004
mp 1698 32999 33005
intro 33006
mp 1686 4386 4386
intro 33008
intro 33009
mp 1700 4386 33010
intro 33011
dne 33012
mp 1686 33007 33013
intro 33014
mp 1701 4386 4386
intro 33016
intro 33017
mp 1703 4386 33018
intro 33019
dne 33020
mp 1701 33015 33021
intro 33022
mp 1674 4386 4386
intro 33024
intro 33025
mp 1703 4386 33026
intro 33027
dne 33028
mp 1674 33023 33029
intro 33030
mp 1704 33031 4386
intro 33032
mp 1656 4386 4386
intro 33034
intro 33035
mp 1658 4386 33036
intro 33037
dne 33038
mp 1656 33033 33039
intro 33040
mp 1639 4386 4386
intro 33042
intro 33043
mp 1658 4386 33044
intro 33045
dne 33046
mp 1639 33041 33047
intro 33048
mp 1659 4386 4386
intro 33050
intro 33051
mp 1661 4386 33052
intro 33053
dne 33054
mp 1659 33049 33055
intro 33056
mp 1622 4386 4386
intro 33058
intro 33059
mp 1661 4386 33060
intro 33061
dne 33062
mp 1622 33057 33063
intro 33064
mp 1662 33065 4386
intro 33066
intro 33067
gen 33068
gen 33069
gen 33070
gen 33071
gen 33072
gen 33073
gen 33074
gen 33075
gen 33076
mp 1724 32849 33077
intro 33078
= 7 25740
imp 33080 89
all 33081
imp 33082 89
+ 25745 5
= 1203 33084
imp 33085 89
all 33086
imp 33087 89
imp 33088 89
imp 33083 33089
imp 33090 89
imp 33091 89
all 33092
imp 1449 89
all 33094
imp 33095 89
= 2072 257
imp 33097 89
all 33098
imp 33099 89
imp 33100 89
imp 246 33101
imp 33102 89
imp 33103 89
all 33104
imp 33105 89
all 33106
spec 274 739 4386
spec 33107 690 33108
spec 33096 2691 33109
= 7 25794
imp 33111 89
all 33112
imp 33113 89
+ 25799 5
= 1440 33115
imp 33116 89
all 33117
imp 33118 89
imp 33119 89
imp 33114 33120
imp 33121 89
* 1191 1926
s 33123
* 33124 690
s 33125
= 562 33126
imp 33127 89
all 33128
imp 33129 89
* 1 33126
+ 33131 127
= 739 33132
imp 33133 89
all 33134
imp 33135 89
imp 33136 89
imp 33130 33137
imp 33138 89
= 7 33126
imp 33140 89
all 33141
imp 33142 89
+ 33131 5
= 739 33144
imp 33145 89
all 33146
imp 33147 89
imp 33148 89
imp 33143 33149
imp 33150 89
* 1191 2505
s 33152
* 33153 739
s 33154
= 169 33155
imp 33156 89
all 33157
imp 33158 89
* 1 33155
+ 33160 17
= 1141 33161
imp 33162 89
all 33163
imp 33164 89
imp 33165 89
imp 33159 33166
imp 33167 89
= 7 33155
imp 33169 89
all 33170
imp 33171 89
+ 33160 5
= 1141 33173
imp 33174 89
all 33175
imp 33176 89
imp 33177 89
imp 33172 33178
imp 33179 89
imp 33180 104
imp 33168 33181
* 1191 30551
s 33183
* 33184 1141
s 33185
= 169 33186
imp 33187 89
all 33188
imp 33189 89
* 1 33186
+ 33191 17
= 1203 33192
imp 33193 89
all 33194
imp 33195 89
imp 33196 89
imp 33190 33197
imp 33198 89
= 7 33186
imp 33200 89
all 33201
imp 33202 89
+ 33191 5
= 1203 33204
imp 33205 89
all 33206
imp 33207 89
imp 33208 89
imp 33203 33209
imp 33210 89
imp 33211 104
imp 33199 33212
all 33213
spec 32922 1523 32943
spec 33214 1 33215
spec 33182 112 33216
* 6 739
s 33218
= 169 33219
imp 33220 89
all 33221
imp 33222 89
* 1 33219
+ 33224 17
= 1141 33225
imp 33226 89
all 33227
imp 33228 89
imp 33229 89
imp 33223 33230
imp 33231 89
+ 1362 1221
+ 1192 8917
= 33234 1
+ 512 512
+ 512 33236
+ 127 33237
+ 127 33238
+ 127 33239
= 1 33123
= 33123 1
* 18883 32275
+ 364 519
* 18883 33244
= 33245 1
+ 127 33236
+ 127 33247
+ 32275 33248
+ 519 519
+ 364 33250
+ 364 33251
+ 33244 33252
= 33253 1
+ 512 33248
+ 127 33255
+ 519 33252
+ 364 33257
= 33258 12241
= 33257 1
+ 512 33247
+ 127 33261
+ 519 33251
+ 364 33263
= 33264 12241
+ 519 12241
+ 364 24880
= 33266 33267
+ 690 8
+ 5 12202
= 33269 33270
all 33271
spec 34 512 4386
spec 33272 127 33273
spec 33268 33236 33274
refl 33262
law 33276
subst 33265 33261 33238 33275 33277
spec 33268 33247 33274
subst 33260 33262 33239 33278 33279
refl 33256
law 33281
subst 33259 33255 33239 33280 33282
+ 33244 1
= 33284 33267
+ 32295 1
= 33286 12309
all 33287
spec 23 127 4386
spec 33288 512 33289
spec 33285 33248 33290
subst 33254 33256 33240 33283 33291
* 51 32275
* 18882 32275
+ 33293 33294
* 51 33244
* 18882 33244
+ 33296 33297
= 33298 1
+ 32275 33294
+ 33244 33297
= 33301 33284
= 33297 1
+ 32275 32275
+ 33244 33244
= 33305 1
+ 512 32275
+ 127 33307
+ 519 33244
+ 364 33309
= 33310 12241
spec 33268 512 33274
refl 33308
law 33313
subst 33311 33307 33247 33312 33314
spec 33285 32275 33290
subst 33306 33308 33248 33315 33316
+ 33293 33293
+ 33296 33296
= 33319 1
+ 32275 33293
+ 33244 33296
= 33322 33284
= 33296 1
* 51 127
* 51 512
+ 33325 33326
* 51 364
* 51 519
+ 33328 33329
= 33330 1
+ 127 33326
+ 364 33329
= 33333 12241
spec 56 512 4386
refl 33332
law 33336
subst 33334 33326 512 33335 33337
+ 1 33329
= 33330 33339
spec 56 127 4386
refl 33327
law 33342
subst 33340 33325 127 33341 33343
subst 33331 33332 32275 33338 33344
* 51 12241
+ 33328 55
= 33346 33347
spec 19178 127 19179
spec 33348 512 33349
subst 33324 33327 32275 33345 33350
refl 33321
law 33352
subst 33323 33293 32275 33351 33353
+ 1 33296
= 33319 33355
refl 33318
law 33357
subst 33356 33293 32275 33351 33358
subst 33320 33321 33304 33354 33359
spec 19194 32275 19200
subst 33303 33318 33304 33360 33361
subst 33303 33304 33248 33317 33362
refl 33300
law 33364
subst 33302 33294 33248 33363 33365
+ 1 33297
= 33298 33367
refl 33295
law 33369
subst 33368 33293 32275 33351 33370
subst 33299 33300 33249 33366 33371
spec 19215 32275 19216
subst 33246 33295 33249 33372 33373
subst 33246 33249 33240 33292 33374
* 18883 1522
* 18883 1926
= 33377 19213
refl 33376
law 33379
subst 33378 1522 32275 32277 33380
* 1 1926
= 33123 33382
refl 1523
law 33384
subst 33383 1191 18883 18930 33385
subst 33242 33376 33243 33381 33386
subst 33242 33243 33240 33375 33387
subst 33241 1523 33240 33388 33385
+ 127 127
+ 127 33390
+ 33237 33391
+ 519 33250
+ 364 364
+ 364 33394
+ 33393 33395
= 33396 1
+ 127 33248
+ 512 33398
+ 364 33252
+ 519 33400
= 33401 1
spec 33268 33248 33274
subst 33402 33256 33240 33283 33403
+ 33236 33391
+ 512 33405
+ 33250 33395
+ 519 33407
= 33408 24880
= 33407 1
+ 127 32275
+ 127 33411
+ 512 33412
+ 364 33244
+ 364 33414
+ 519 33415
= 33416 1
+ 512 33411
+ 127 33418
+ 519 33414
+ 364 33420
= 33421 12241
= 33420 1
spec 33268 32275 33274
subst 33423 33308 33248 33315 33424
refl 33419
law 33426
subst 33422 33418 33248 33425 33427
spec 33268 33411 33274
subst 33417 33419 33398 33428 33429
+ 512 33391
+ 512 33431
+ 519 33395
+ 519 33433
= 33434 24880
= 33433 1
+ 512 33390
+ 127 33437
+ 519 33394
+ 364 33439
= 33440 12241
= 33439 1
+ 127 1522
+ 364 1926
= 33444 12241
refl 33443
law 33446
subst 33445 1522 32275 32277 33447
spec 33268 127 33274
subst 33442 33443 33411 33448 33449
refl 33438
law 33451
subst 33441 33437 33411 33450 33452
spec 33268 33390 33274
subst 33436 33438 33412 33453 33454
refl 33432
law 33456
subst 33435 33431 33412 33455 33457
+ 33250 1
+ 519 24880
= 33459 33460
+ 690 5
+ 33462 1
= 33463 33269
all 33464
spec 23 512 4386
spec 33465 512 33466
spec 33461 33391 33467
subst 33410 33432 33413 33458 33468
subst 33410 33413 33398 33430 33469
refl 33406
law 33471
subst 33409 33405 33398 33470 33472
+ 33393 1
+ 519 33459
= 33474 33475
spec 33465 33236 33466
spec 33476 33391 33477
subst 33397 33406 33399 33473 33478
subst 33397 33399 33240 33404 33479
+ 33237 1221
+ 33393 8917
= 33482 33474
= 8917 1
* 18883 127
* 18883 364
= 33486 1
* 18882 127
+ 33325 33488
* 18882 364
+ 33328 33490
= 33491 1
+ 127 33488
+ 364 33490
= 33494 12241
= 33490 1
+ 33325 33325
+ 33328 33328
= 33498 1
+ 127 33325
+ 364 33328
= 33501 12241
refl 33500
law 33503
subst 33502 33325 127 33341 33504
+ 1 33328
= 33498 33506
refl 33497
law 33508
subst 33507 33325 127 33341 33509
subst 33499 33500 33390 33505 33510
spec 19194 127 19200
subst 33496 33497 33390 33511 33512
refl 33493
law 33514
subst 33495 33488 33390 33513 33515
+ 1 33490
= 33491 33517
refl 33489
law 33519
subst 33518 33325 127 33341 33520
subst 33492 33493 33391 33516 33521
spec 19215 127 19216
subst 33487 33489 33391 33522 33523
* 1 364
= 8917 33525
refl 1221
law 33527
subst 33526 1191 18883 18930 33528
subst 33484 33485 33391 33524 33529
refl 33481
law 33531
subst 33483 1221 33391 33530 33532
+ 1 8917
= 33234 33534
= 1192 1
* 18883 512
* 18883 519
= 33538 1
* 18882 512
+ 33326 33540
* 18882 519
+ 33329 33542
= 33543 1
+ 512 33540
+ 519 33542
= 33546 24880
= 33542 1
+ 33326 33326
+ 33329 33329
= 33550 1
+ 512 33326
+ 519 33329
= 33553 24880
refl 33552
law 33555
subst 33554 33326 512 33335 33556
= 33550 33339
refl 33549
law 33559
subst 33558 33326 512 33335 33560
subst 33551 33552 33236 33557 33561
spec 19194 512 19200
subst 33548 33549 33236 33562 33563
refl 33545
law 33565
subst 33547 33540 33236 33564 33566
+ 1 33542
= 33543 33568
refl 33541
law 33570
subst 33569 33326 512 33335 33571
subst 33544 33545 33237 33567 33572
spec 19215 512 19216
subst 33539 33541 33237 33573 33574
* 1 519
= 1192 33576
refl 1362
law 33578
subst 33577 1191 18883 18930 33579
subst 33536 33537 33237 33575 33580
refl 33233
law 33582
subst 33535 1362 33237 33581 33583
subst 33235 33481 33392 33533 33584
subst 33235 33392 33240 33480 33585
subst 33235 33240 1523 33389 33586
+ 8918 1
= 33588 1362
imp 33589 89
all 33590
imp 33591 89
+ 1363 1
= 33593 1192
imp 33594 89
all 33595
imp 33596 89
+ 1353 1362
s 33598
* 33599 739
s 33600
= 7 33601
imp 33602 89
all 33603
imp 33604 89
* 1 33601
+ 33606 5
= 1141 33607
imp 33608 89
all 33609
imp 33610 89
imp 33611 89
imp 33605 33612
imp 33613 89
imp 33122 33614
imp 33597 33615
spec 27430 1221 4386
spec 33616 1 33617
+ 6725 1
= 33619 1362
imp 33620 89
all 33621
imp 33622 89
= 33588 6725
imp 33624 89
all 33625
imp 33626 89
= 33593 6799
imp 33628 89
all 33629
imp 33630 89
+ 6799 1
= 33632 5
imp 33633 89
all 33634
imp 33635 89
= 33593 5
imp 33637 89
all 33638
imp 33639 89
imp 33636 33640
imp 33631 33641
+ 1607 1
= 33643 17
imp 33644 89
all 33645
imp 33646 89
= 33643 5
imp 33648 89
all 33649
imp 33650 89
imp 108 33651
imp 33647 33652
all 33653
spec 125 1222 4386
spec 33654 6807 33655
spec 33642 8917 33656
+ 1222 792
= 33658 6807
spec 33625 792 4386
+ 8918 792
= 33661 1
+ 51 33391
+ 51 33663
+ 51 33664
= 1 6725
= 6725 1
* 18883 12185
* 18883 12188
= 33669 1
+ 51 33390
+ 51 33671
+ 12185 33672
+ 51 33394
+ 51 33674
+ 12188 33675
= 33676 1
+ 127 33672
+ 51 33678
+ 364 33675
+ 51 33680
= 33681 216
= 33680 1
+ 127 33671
+ 51 33684
+ 364 33674
+ 51 33686
= 33687 216
spec 12308 33390 12315
refl 33685
law 33690
subst 33688 33684 33663 33689 33691
spec 12308 33671 12315
subst 33683 33685 33664 33692 33693
refl 33679
law 33695
subst 33682 33678 33664 33694 33696
spec 12321 33672 12322
subst 33677 33679 33665 33697 33698
* 51 12185
* 18882 12185
+ 33700 33701
* 51 12188
* 18882 12188
+ 33703 33704
= 33705 1
+ 12185 33701
+ 12188 33704
= 33708 12320
= 33704 1
+ 12185 12185
+ 12188 12188
= 33712 1
+ 127 12185
+ 51 33714
+ 364 12188
+ 51 33716
= 33717 216
spec 12308 127 12315
refl 33715
law 33720
subst 33718 33714 33671 33719 33721
spec 12321 12185 12322
subst 33713 33715 33672 33722 33723
+ 33700 33700
+ 33703 33703
= 33726 1
+ 12185 33700
+ 12188 33703
= 33729 12320
= 33703 1
+ 19157 33325
+ 19157 33328
= 33733 1
+ 51 33325
+ 51 33328
= 33736 216
refl 33735
law 33738
subst 33737 33325 127 33341 33739
= 33733 33506
refl 33732
law 33742
subst 33741 19157 51 19162 33743
subst 33734 33735 12185 33740 33744
spec 19174 127 19180
subst 33731 33732 12185 33745 33746
refl 33728
law 33748
subst 33730 33700 12185 33747 33749
+ 1 33703
= 33726 33751
refl 33725
law 33753
subst 33752 33700 12185 33747 33754
subst 33727 33728 33711 33750 33755
spec 19194 12185 19200
subst 33710 33725 33711 33756 33757
subst 33710 33711 33672 33724 33758
refl 33707
law 33760
subst 33709 33701 33672 33759 33761
+ 1 33704
= 33705 33763
refl 33702
law 33765
subst 33764 33700 12185 33747 33766
subst 33706 33707 33673 33762 33767
spec 19215 12185 19216
subst 33670 33702 33673 33768 33769
subst 33670 33673 33665 33699 33770
* 18883 561
* 18883 563
= 33773 19213
refl 33772
law 33775
subst 33774 561 12185 12265 33776
* 1 563
= 6725 33778
refl 6807
law 33780
subst 33779 1191 18883 18930 33781
subst 33667 33772 33668 33777 33782
subst 33667 33668 33665 33771 33783
subst 33666 6807 33665 33784 33781
+ 33663 18882
+ 51 33395
+ 33787 18882
= 33788 1
+ 33391 18882
+ 51 33790
+ 33395 18882
+ 51 33792
= 33793 216
= 33792 1
+ 33390 18882
+ 127 33796
+ 33394 18882
+ 364 33798
= 33799 12241
= 33798 1
+ 127 20432
+ 364 20438
= 33803 1
spec 12308 12185 12315
subst 33804 33715 33672 33722 33805
+ 127 20503
+ 364 20505
= 33808 12241
refl 33807
law 33810
subst 33809 20503 20432 20510 33811
+ 33394 1
+ 364 12241
= 33813 33814
spec 33288 127 33289
spec 33815 18882 33816
subst 33801 33807 33802 33812 33817
subst 33801 33802 33672 33806 33818
refl 33797
law 33820
subst 33800 33796 33672 33819 33821
+ 33395 1
+ 364 33813
= 33823 33824
spec 33288 33390 33289
spec 33825 18882 33826
subst 33795 33797 33678 33822 33827
subst 33795 33678 33664 33694 33828
refl 33791
law 33830
subst 33794 33790 33664 33829 33831
+ 33787 1
+ 51 33823
= 33833 33834
spec 12231 33391 12232
spec 33835 18882 33836
subst 33789 33791 33665 33832 33837
+ 33663 792
+ 33787 792
= 33840 33833
refl 33839
law 33842
subst 33841 792 18882 18925 33843
= 33661 20890
= 8918 1
+ 33391 51
+ 33395 51
= 33848 1
+ 33390 51
+ 127 33850
+ 33394 51
+ 364 33852
= 33853 12241
= 33852 1
+ 127 12240
+ 364 12246
= 33857 12241
refl 33856
law 33859
subst 33858 12240 12185 12245 33860
spec 33815 51 33816
subst 33855 33856 33714 33861 33862
subst 33855 33714 33671 33719 33863
refl 33851
law 33865
subst 33854 33850 33671 33864 33866
spec 33825 51 33826
subst 33849 33851 33684 33867 33868
subst 33849 33684 33663 33689 33869
s 33391
= 1 33848
+ 33391 0
s 33873
+ 33395 0
s 33875
= 33876 193
add0 33391
law 33878
refl 33874
law 33880
subst 33877 33873 33391 33879 33881
addS 33391 0
law 33883
subst 33849 33874 33871 33882 33884
refl 33847
law 33886
subst 33872 33847 33871 33885 33887
= 8918 193
refl 1222
law 33890
subst 33889 1221 33391 33530 33891
subst 33846 33871 33847 33888 33892
subst 33846 33847 33663 33870 33893
refl 33658
law 33895
subst 33845 1222 33663 33894 33896
subst 33662 33839 33786 33844 33897
subst 33662 33786 33665 33838 33898
subst 33662 33665 6807 33785 33899
mp 33659 33660 33900
intro 33901
mp 33627 33657 33902
= 4241 1191
imp 33904 89
all 33905
imp 33906 89
= 33632 1737
imp 33908 89
all 33909
imp 33910 89
imp 22497 33911
imp 33907 33912
+ 15403 1
= 33914 1737
imp 33915 89
all 33916
imp 33917 89
imp 108 33918
imp 33907 33919
all 33920
= 4241 112
imp 33922 89
all 33923
imp 33924 89
= 33914 148
imp 33926 89
all 33927
imp 33928 89
imp 108 33929
imp 33925 33930
all 33931
all 33932
spec 157 1191 4386
spec 33933 1191 33934
spec 33921 561 33935
spec 33913 364 33936
spec 92 1191 4386
mp 33907 33937 33938
mp 21655 33939 4386
mp 33623 33903 33940
mp 33592 33618 33941
mp 33091 33942 4386
subst 33232 33233 1523 33587 33943
mp 33151 33217 33944
mp 33139 33945 4386
subst 33122 1 112 33946 4386
mp 25753 4386 33947
intro 33948
gen 33949
mp 33093 33110 33950
intro 33951
dne 33952
mp 1485 4386 33953
= 7 25755
imp 33955 89
all 33956
imp 33957 89
+ 25760 5
= 1203 33959
imp 33960 89
all 33961
imp 33962 89
imp 33963 89
imp 33958 33964
imp 33965 89
imp 33966 89
all 33967
spec 33096 8729 33109
= 7 25809
imp 33970 89
all 33971
imp 33972 89
+ 25814 5
= 1440 33974
imp 33975 89
all 33976
imp 33977 89
imp 33978 89
imp 33973 33979
imp 33980 89
+ 33123 51
s 33982
* 33983 690
s 33984
= 665 33985
imp 33986 89
all 33987
imp 33988 89
* 1 33985
+ 33990 112
= 739 33991
imp 33992 89
all 33993
imp 33994 89
imp 33995 89
imp 33989 33996
imp 33997 89
= 7 33985
imp 33999 89
all 34000
imp 34001 89
+ 33990 5
= 739 34003
imp 34004 89
all 34005
imp 34006 89
imp 34007 89
imp 34002 34008
imp 34009 89
+ 33152 51
s 34011
* 34012 739
s 34013
= 169 34014
imp 34015 89
all 34016
imp 34017 89
* 1 34014
+ 34019 17
= 1141 34020
imp 34021 89
all 34022
imp 34023 89
imp 34024 89
imp 34018 34025
imp 34026 89
= 7 34014
imp 34028 89
all 34029
imp 34030 89
+ 34019 5
= 1141 34032
imp 34033 89
all 34034
imp 34035 89
imp 34036 89
imp 34031 34037
imp 34038 89
imp 34039 104
imp 34027 34040
+ 33183 51
s 34042
* 34043 1141
s 34044
= 169 34045
imp 34046 89
all 34047
imp 34048 89
* 1 34045
+ 34050 17
= 1203 34051
imp 34052 89
all 34053
imp 34054 89
imp 34055 89
imp 34049 34056
imp 34057 89
= 7 34045
imp 34059 89
all 34060
imp 34061 89
+ 34050 5
= 1203 34063
imp 34064 89
all 34065
imp 34066 89
imp 34067 89
imp 34062 34068
imp 34069 89
imp 34070 104
imp 34058 34071
all 34072
spec 32922 1540 32943
spec 34073 1 34074
spec 34041 17 34075
+ 1362 1238
+ 1192 8934
= 34078 1
+ 51 33240
= 1 33982
= 33982 1
+ 33240 51
+ 364 33393
+ 364 34084
+ 364 34085
+ 34086 51
= 34087 1
+ 51 33239
+ 127 34089
spec 12308 33239 12315
+ 33239 51
+ 127 34092
+ 34085 51
+ 364 34094
= 34095 12241
= 34094 1
+ 51 33238
+ 127 34098
spec 12308 33238 12315
+ 33238 51
+ 127 34101
+ 34084 51
+ 364 34103
= 34104 12241
= 34103 1
+ 51 33237
+ 127 34107
spec 12308 33237 12315
+ 33237 51
+ 127 34110
+ 33393 51
+ 364 34112
= 34113 12241
= 34112 1
+ 51 33236
+ 512 34116
+ 519 216
+ 51 24880
= 34118 34119
spec 33272 51 33273
spec 34120 33236 34121
+ 33236 51
+ 512 34123
+ 33250 51
+ 519 34125
= 34126 24880
= 34125 1
+ 51 512
+ 512 34129
spec 34120 512 34121
+ 512 51
+ 512 34132
+ 519 12272
= 34134 24880
spec 28978 51 28979
refl 34133
law 34137
subst 34135 34132 34129 34136 34138
spec 33461 51 33467
subst 34128 34133 34130 34139 34140
subst 34128 34130 34116 34131 34141
refl 34124
law 34143
subst 34127 34123 34116 34142 34144
spec 33476 51 33477
subst 34115 34124 34117 34145 34146
subst 34115 34117 34107 34122 34147
refl 34111
law 34149
subst 34114 34110 34107 34148 34150
+ 34084 1
+ 364 33474
= 34152 34153
spec 33288 33237 33289
spec 34154 51 34155
subst 34106 34111 34108 34151 34156
subst 34106 34108 34098 34109 34157
refl 34102
law 34159
subst 34105 34101 34098 34158 34160
+ 34085 1
+ 364 34152
= 34162 34163
spec 33288 33238 33289
spec 34164 51 34165
subst 34097 34102 34099 34161 34166
subst 34097 34099 34089 34100 34167
refl 34093
law 34169
subst 34096 34092 34089 34168 34170
+ 34086 1
+ 364 34162
= 34172 34173
spec 33288 33239 33289
spec 34174 51 34175
subst 34088 34093 34090 34171 34176
subst 34088 34090 34080 34091 34177
+ 1 51
= 33982 34179
refl 1540
law 34181
subst 34180 1523 33240 33388 34182
subst 34082 34083 34080 34178 34183
subst 34081 1540 34080 34184 34182
+ 33237 33663
+ 33393 33787
= 34187 1
+ 51 33398
+ 512 34189
+ 51 33400
+ 519 34191
= 34192 1
+ 51 33399
+ 51 33401
= 34195 216
refl 34194
law 34197
subst 34196 33399 33240 33404 34198
spec 34120 33398 34121
subst 34193 34194 34080 34199 34200
+ 33236 33663
+ 512 34202
+ 33250 33787
+ 519 34204
= 34205 24880
= 34204 1
+ 51 33412
+ 512 34208
+ 51 33415
+ 519 34210
= 34211 1
+ 51 33413
+ 51 33416
= 34214 216
refl 34213
law 34216
subst 34215 33413 33398 33430 34217
spec 34120 33412 34121
subst 34212 34213 34189 34218 34219
+ 512 33663
+ 512 34221
+ 519 33787
+ 519 34223
= 34224 24880
= 34223 1
+ 51 33431
+ 51 33433
= 34228 216
refl 34227
law 34230
subst 34229 33431 33412 33455 34231
spec 34120 33391 34121
subst 34226 34227 34208 34232 34233
refl 34222
law 34235
subst 34225 34221 34208 34234 34236
spec 33461 33663 33467
subst 34207 34222 34209 34237 34238
subst 34207 34209 34189 34220 34239
refl 34203
law 34241
subst 34206 34202 34189 34240 34242
spec 33476 33663 33477
subst 34188 34203 34190 34243 34244
subst 34188 34190 34080 34201 34245
+ 33237 1238
+ 33393 8934
= 34248 33474
= 8934 1
= 8934 34179
refl 1238
law 34252
subst 34251 1221 33391 33530 34253
subst 34250 33847 33663 33870 34254
refl 34247
law 34256
subst 34249 1238 33663 34255 34257
+ 1 8934
= 34078 34259
refl 34077
law 34261
subst 34260 1362 33237 33581 34262
subst 34079 34247 34186 34258 34263
subst 34079 34186 34080 34246 34264
subst 34079 34080 1540 34185 34265
+ 8935 1
= 34267 1362
imp 34268 89
all 34269
imp 34270 89
+ 1380 1
= 34272 1192
imp 34273 89
all 34274
imp 34275 89
+ 1353 1379
s 34277
* 34278 739
s 34279
= 7 34280
imp 34281 89
all 34282
imp 34283 89
* 1 34280
+ 34285 5
= 1141 34286
imp 34287 89
all 34288
imp 34289 89
imp 34290 89
imp 34284 34291
imp 34292 89
imp 33981 34293
imp 34276 34294
spec 27430 1238 4386
spec 34295 1 34296
= 34267 6725
imp 34298 89
all 34299
imp 34300 89
= 34272 6799
imp 34302 89
all 34303
imp 34304 89
= 34272 5
imp 34306 89
all 34307
imp 34308 89
imp 33636 34309
imp 34305 34310
+ 1624 1
= 34312 17
imp 34313 89
all 34314
imp 34315 89
= 34312 5
imp 34317 89
all 34318
imp 34319 89
imp 108 34320
imp 34316 34321
all 34322
spec 125 1239 4386
spec 34323 6807 34324
spec 34311 8917 34325
+ 1239 51
= 34327 6807
spec 34299 51 4386
+ 8935 51
= 34330 1
+ 33664 51
+ 51 33787
+ 34333 51
= 34334 1
+ 33663 51
+ 51 34336
+ 33787 51
+ 51 34338
= 34339 216
= 34338 1
+ 51 33847
+ 51 33848
= 34343 216
refl 34342
law 34345
subst 34344 33847 33663 33870 34346
spec 33835 51 33836
subst 34341 34342 33664 34347 34348
refl 34337
law 34350
subst 34340 34336 33664 34349 34351
+ 34333 1
+ 51 33833
= 34353 34354
spec 12231 33663 12232
spec 34355 51 34356
subst 34335 34337 33665 34352 34357
= 34330 34179
= 8935 1
s 33663
= 1 34338
+ 33663 0
s 34363
+ 33787 0
s 34365
= 34366 193
add0 33663
law 34368
refl 34364
law 34370
subst 34367 34363 33663 34369 34371
addS 33663 0
law 34373
subst 34341 34364 34361 34372 34374
refl 34336
law 34376
subst 34362 34336 34361 34375 34377
= 8935 193
refl 1239
law 34380
subst 34379 1238 33663 34255 34381
subst 34360 34361 34336 34378 34382
subst 34360 34336 33664 34349 34383
refl 34327
law 34385
subst 34359 1239 33664 34384 34386
subst 34331 34332 33665 34358 34387
subst 34331 33665 6807 33785 34388
mp 34328 34329 34389
intro 34390
mp 34301 34326 34391
mp 33623 34392 33940
mp 34271 34297 34393
mp 33966 34394 4386
subst 33232 34077 1540 34266 34395
mp 34010 34076 34396
mp 33998 34397 4386
subst 33981 1 17 34398 4386
mp 25768 4386 34399
intro 34400
gen 34401
mp 33968 33969 34402
intro 34403
dne 34404
mp 1500 4386 34405
all 25784
spec 33096 8746 33109
= 169 25770
imp 34409 89
all 34410
imp 34411 89
+ 25775 17
= 1203 34413
imp 34414 89
all 34415
imp 34416 89
imp 34417 89
imp 34412 34418
imp 34419 89
+ 33123 792
s 34421
* 34422 690
s 34423
= 169 34424
imp 34425 89
all 34426
imp 34427 89
* 1 34424
+ 34429 17
= 739 34430
imp 34431 89
all 34432
imp 34433 89
imp 34434 89
imp 34428 34435
imp 34436 89
= 7 34424
imp 34438 89
all 34439
imp 34440 89
+ 34429 5
= 739 34442
imp 34443 89
all 34444
imp 34445 89
imp 34446 89
imp 34441 34447
imp 34448 89
+ 33152 792
s 34450
* 34451 739
s 34452
= 169 34453
imp 34454 89
all 34455
imp 34456 89
* 1 34453
+ 34458 17
= 1141 34459
imp 34460 89
all 34461
imp 34462 89
imp 34463 89
imp 34457 34464
imp 34465 89
= 7 34453
imp 34467 89
all 34468
imp 34469 89
+ 34458 5
= 1141 34471
imp 34472 89
all 34473
imp 34474 89
imp 34475 89
imp 34470 34476
imp 34477 89
imp 34478 104
imp 34466 34479
+ 33183 792
s 34481
* 34482 1141
s 34483
= 169 34484
imp 34485 89
all 34486
imp 34487 89
* 1 34484
+ 34489 17
= 1203 34490
imp 34491 89
all 34492
imp 34493 89
imp 34494 89
imp 34488 34495
imp 34496 89
= 7 34484
imp 34498 89
all 34499
imp 34500 89
+ 34489 5
= 1203 34502
imp 34503 89
all 34504
imp 34505 89
imp 34506 89
imp 34501 34507
imp 34508 89
imp 34509 104
imp 34497 34510
all 34511
spec 32922 1557 32943
spec 34512 1 34513
spec 34480 5 34514
+ 1362 1255
+ 1192 8951
= 34517 1
+ 51 34080
= 1 34421
= 34421 1
+ 33240 18882
+ 34086 18882
= 34523 1
+ 51 34089
+ 127 34525
+ 51 34085
+ 51 34527
+ 364 34528
= 34529 1
+ 51 34090
+ 364 34527
+ 51 34532
= 34533 216
refl 34531
law 34535
subst 34534 34090 34080 34091 34536
spec 12308 34089 12315
subst 34530 34531 34519 34537 34538
+ 33239 18882
+ 127 34540
+ 34085 18882
+ 364 34542
= 34543 12241
= 34542 1
+ 51 34098
+ 127 34546
+ 51 34084
+ 51 34548
+ 364 34549
= 34550 1
+ 51 34099
+ 364 34548
+ 51 34553
= 34554 216
refl 34552
law 34556
subst 34555 34099 34089 34100 34557
spec 12308 34098 12315
subst 34551 34552 34525 34558 34559
+ 33238 18882
+ 127 34561
+ 34084 18882
+ 364 34563
= 34564 12241
= 34563 1
+ 51 34107
+ 127 34567
+ 51 33393
+ 51 34569
+ 364 34570
= 34571 1
+ 51 34108
+ 364 34569
+ 51 34574
= 34575 216
refl 34573
law 34577
subst 34576 34108 34098 34109 34578
spec 12308 34107 12315
subst 34572 34573 34546 34579 34580
+ 33237 18882
+ 127 34582
+ 33393 18882
+ 364 34584
= 34585 12241
= 34584 1
+ 51 34116
+ 512 34588
+ 51 33250
+ 51 34590
+ 519 34591
= 34592 1
+ 51 34117
+ 519 34590
+ 51 34595
= 34596 216
refl 34594
law 34598
subst 34597 34117 34107 34122 34599
spec 34120 34116 34121
subst 34593 34594 34567 34600 34601
+ 33236 18882
+ 512 34603
+ 33250 18882
+ 519 34605
= 34606 24880
= 34605 1
+ 51 34129
+ 512 34609
+ 51 12184
+ 519 34611
= 34612 1
+ 51 34130
+ 519 12184
+ 51 34615
= 34616 216
refl 34614
law 34618
subst 34617 34130 34116 34131 34619
spec 34120 34129 34121
subst 34613 34614 34588 34620 34621
+ 512 18882
+ 512 34623
+ 519 18882
+ 519 34625
= 34626 24880
= 34625 1
+ 51 34132
+ 51 12272
= 34630 216
refl 34629
law 34632
subst 34631 34132 34129 34136 34633
spec 34120 51 34121
subst 34628 34629 34609 34634 34635
refl 34624
law 34637
subst 34627 34623 34609 34636 34638
spec 33461 18882 33467
subst 34608 34624 34610 34639 34640
subst 34608 34610 34588 34622 34641
refl 34604
law 34643
subst 34607 34603 34588 34642 34644
spec 33476 18882 33477
subst 34587 34604 34589 34645 34646
subst 34587 34589 34567 34602 34647
refl 34583
law 34649
subst 34586 34582 34567 34648 34650
spec 34154 18882 34155
subst 34566 34583 34568 34651 34652
subst 34566 34568 34546 34581 34653
refl 34562
law 34655
subst 34565 34561 34546 34654 34656
spec 34164 18882 34165
subst 34545 34562 34547 34657 34658
subst 34545 34547 34525 34560 34659
refl 34541
law 34661
subst 34544 34540 34525 34660 34662
spec 34174 18882 34175
subst 34524 34541 34526 34663 34664
subst 34524 34526 34519 34539 34665
+ 33240 792
+ 34086 792
= 34668 34172
refl 34667
law 34670
subst 34669 792 18882 18925 34671
= 34421 20890
refl 1557
law 34674
subst 34673 1523 33240 33388 34675
subst 34521 34667 34522 34672 34676
subst 34521 34522 34519 34666 34677
subst 34520 1557 34519 34678 34675
+ 33237 33664
+ 33393 34333
= 34681 1
+ 51 34189
+ 512 34683
+ 51 34191
+ 519 34685
= 34686 1
+ 51 34190
+ 51 34192
= 34689 216
refl 34688
law 34691
subst 34690 34190 34080 34201 34692
spec 34120 34189 34121
subst 34687 34688 34519 34693 34694
+ 33236 33664
+ 512 34696
+ 33250 34333
+ 519 34698
= 34699 24880
= 34698 1
+ 51 34208
+ 512 34702
+ 51 34210
+ 519 34704
= 34705 1
+ 51 34209
+ 51 34211
= 34708 216
refl 34707
law 34710
subst 34709 34209 34189 34220 34711
spec 34120 34208 34121
subst 34706 34707 34683 34712 34713
+ 512 33664
+ 512 34715
+ 519 34333
+ 519 34717
= 34718 24880
= 34717 1
+ 51 34221
+ 51 34223
= 34722 216
refl 34721
law 34724
subst 34723 34221 34208 34234 34725
spec 34120 33663 34121
subst 34720 34721 34702 34726 34727
refl 34716
law 34729
subst 34719 34715 34702 34728 34730
spec 33461 33664 33467
subst 34701 34716 34703 34731 34732
subst 34701 34703 34683 34714 34733
refl 34697
law 34735
subst 34700 34696 34683 34734 34736
spec 33476 33664 33477
subst 34682 34697 34684 34737 34738
subst 34682 34684 34519 34695 34739
+ 33237 1255
+ 33393 8951
= 34742 33474
= 8951 1
+ 33391 792
+ 33395 792
= 34746 33823
refl 34745
law 34748
subst 34747 792 18882 18925 34749
= 8951 20890
refl 1255
law 34752
subst 34751 1221 33391 33530 34753
subst 34744 34745 33790 34750 34754
subst 34744 33790 33664 33829 34755
refl 34741
law 34757
subst 34743 1255 33664 34756 34758
+ 1 8951
= 34517 34760
refl 34516
law 34762
subst 34761 1362 33237 33581 34763
subst 34518 34741 34680 34759 34764
subst 34518 34680 34519 34740 34765
subst 34518 34519 1557 34679 34766
+ 8952 1
= 34768 1362
imp 34769 89
all 34770
imp 34771 89
+ 1397 1
= 34773 1192
imp 34774 89
all 34775
imp 34776 89
+ 1353 1396
s 34778
* 34779 739
s 34780
= 7 34781
imp 34782 89
all 34783
imp 34784 89
* 1 34781
+ 34786 5
= 1141 34787
imp 34788 89
all 34789
imp 34790 89
imp 34791 89
imp 34785 34792
imp 34793 89
imp 25837 34794
imp 34777 34795
spec 27430 1255 4386
spec 34796 1 34797
= 34768 6725
imp 34799 89
all 34800
imp 34801 89
= 34773 6799
imp 34803 89
all 34804
imp 34805 89
= 34773 5
imp 34807 89
all 34808
imp 34809 89
imp 33636 34810
imp 34806 34811
+ 1641 1
= 34813 17
imp 34814 89
all 34815
imp 34816 89
= 34813 5
imp 34818 89
all 34819
imp 34820 89
imp 108 34821
imp 34817 34822
all 34823
spec 125 1256 4386
spec 34824 6807 34825
spec 34812 8917 34826
+ 1256 0
= 34828 6807
spec 34800 0 4386
+ 8952 0
= 34831 1
+ 33665 0
add0 33665
law 34834
= 34831 23593
= 8952 1
s 33664
= 1 34334
+ 33664 0
s 34840
+ 34333 0
s 34842
= 34843 193
add0 33664
law 34845
refl 34841
law 34847
subst 34844 34840 33664 34846 34848
addS 33664 0
law 34850
subst 34335 34841 34838 34849 34851
refl 34332
law 34853
subst 34839 34332 34838 34852 34854
= 8952 193
refl 1256
law 34857
subst 34856 1255 33664 34756 34858
subst 34837 34838 34332 34855 34859
subst 34837 34332 33665 34358 34860
refl 34828
law 34862
subst 34836 1256 33665 34861 34863
subst 34832 34833 33665 34835 34864
subst 34832 33665 6807 33785 34865
mp 34829 34830 34866
intro 34867
mp 34802 34827 34868
mp 33623 34869 33940
mp 34772 34798 34870
mp 25783 34871 4386
subst 33232 34516 1557 34767 34872
mp 34449 34515 34873
mp 34437 34874 4386
subst 25837 1 5 34875 4386
mp 34420 4386 34876
intro 34877
gen 34878
mp 34407 34408 34879
intro 34880
dne 34881
mp 1515 34406 34882
intro 34883
mp 1518 33954 34884
intro 34885
intro 34886
mp 1573 4386 4386
intro 34888
intro 34889
mp 1575 4386 34890
intro 34891
dne 34892
mp 1573 34887 34893
intro 34894
mp 1556 4386 4386
intro 34896
intro 34897
mp 1575 4386 34898
intro 34899
dne 34900
mp 1556 34895 34901
intro 34902
mp 1576 4386 4386
intro 34904
intro 34905
mp 1578 4386 34906
intro 34907
dne 34908
mp 1576 34903 34909
intro 34910
mp 1539 4386 4386
intro 34912
intro 34913
mp 1578 4386 34914
intro 34915
dne 34916
mp 1539 34911 34917
intro 34918
mp 1579 34919 4386
intro 34920
intro 34921
intro 34922
gen 34923
gen 34924
gen 34925
gen 34926
gen 34927
gen 34928
gen 34929
gen 34930
gen 34931
gen 34932
mp 1605 33079 34933
intro 34934
* 6 690
s 34936
= 562 34937
imp 34938 89
all 34939
imp 34940 89
* 1 34937
+ 34942 127
= 739 34943
imp 34944 89
all 34945
imp 34946 89
imp 34947 89
imp 34941 34948
imp 34949 89
+ 8917 2691
+ 364 112
* 1191 34952
= 33233 1
+ 112 33395
+ 112 34955
+ 112 34956
= 1 1523
= 1523 1
+ 112 364
* 18883 34960
= 33243 1
+ 112 33394
+ 112 34963
+ 34960 34964
= 33249 1
+ 364 34964
+ 112 34967
= 33256 128
= 33255 1
+ 364 34963
+ 112 34971
= 33262 128
+ 512 128
+ 127 12310
= 34974 34975
+ 519 8
+ 5 24880
= 34977 34978
all 34979
spec 34 364 4386
spec 34980 112 34981
spec 34976 33394 34982
refl 34972
law 34984
subst 34973 34971 34955 34983 34985
spec 34976 34963 34982
subst 34970 34972 34956 34986 34987
refl 34968
law 34989
subst 34969 34967 34956 34988 34990
+ 32275 1
= 34992 34975
+ 475 1
= 34994 23902
all 34995
spec 23 112 4386
spec 34996 364 34997
spec 34993 34964 34998
subst 34966 34968 34957 34991 34999
* 51 34960
* 18882 34960
+ 35001 35002
= 33295 1
+ 34960 35002
= 33300 34992
= 33294 1
+ 34960 34960
= 33304 1
+ 364 34960
+ 112 35010
= 33308 128
spec 34976 364 34982
refl 35011
law 35014
subst 35012 35010 34963 35013 35015
spec 34993 34960 34998
subst 35009 35011 34964 35016 35017
+ 35001 35001
= 33318 1
+ 34960 35001
= 33321 34992
= 33293 1
+ 21035 33328
= 33327 1
+ 112 33328
= 33332 128
spec 56 364 4386
refl 35026
law 35029
subst 35027 33328 364 35028 35030
+ 1 33326
= 33327 35032
spec 56 112 4386
refl 35024
law 35035
subst 35033 21035 112 35034 35036
subst 35025 35026 34960 35031 35037
* 51 128
+ 33325 55
= 35039 35040
spec 19178 112 19179
spec 35041 364 35042
subst 35023 35024 34960 35038 35043
refl 35021
law 35045
subst 35022 35001 34960 35044 35046
+ 1 33293
= 33318 35048
refl 35019
law 35050
subst 35049 35001 34960 35044 35051
subst 35020 35021 35008 35047 35052
spec 19194 34960 19200
subst 35007 35019 35008 35053 35054
subst 35007 35008 34964 35018 35055
refl 35005
law 35057
subst 35006 35002 34964 35056 35058
+ 1 33294
= 33295 35060
refl 35003
law 35062
subst 35061 35001 34960 35044 35063
subst 35004 35005 34965 35059 35064
spec 19215 34960 19216
subst 34962 35003 34965 35065 35066
subst 34962 34965 34957 35000 35067
* 18883 34952
= 33376 19213
= 12310 28986
spec 15 364 4386
spec 35071 112 35072
refl 35069
law 35074
subst 35070 34952 34960 35073 35075
* 1 1522
= 1523 35077
refl 34953
law 35079
subst 35078 1191 18883 18930 35080
subst 34959 35069 34961 35076 35081
subst 34959 34961 34957 35068 35082
subst 34958 34953 34957 35083 35080
+ 112 20903
+ 33395 35085
= 33392 1
+ 112 34964
+ 364 35088
= 33399 1
spec 34976 34964 34982
subst 35090 34968 34957 34991 35091
+ 33394 35085
+ 364 35093
= 33406 12310
= 33405 1
+ 112 34960
+ 112 35097
+ 364 35098
= 33413 1
+ 364 35097
+ 112 35101
= 33419 128
= 33418 1
spec 34976 34960 34982
subst 35104 35011 34964 35016 35105
refl 35102
law 35107
subst 35103 35101 34964 35106 35108
spec 34976 35097 34982
subst 35100 35102 35088 35109 35110
+ 364 35085
+ 364 35112
= 33432 12310
= 33431 1
+ 364 20903
+ 112 35116
= 33438 128
= 33437 1
+ 112 34952
= 33443 128
refl 35120
law 35122
subst 35121 34952 34960 35073 35123
spec 34976 112 34982
subst 35119 35120 35097 35124 35125
refl 35117
law 35127
subst 35118 35116 35097 35126 35128
spec 34976 20903 34982
subst 35115 35117 35098 35129 35130
refl 35113
law 35132
subst 35114 35112 35098 35131 35133
+ 33236 1
+ 512 12310
= 35135 35136
+ 28386 1
= 35138 34977
all 35139
spec 23 364 4386
spec 35140 364 35141
spec 35137 35085 35142
subst 35096 35113 35099 35134 35143
subst 35096 35099 35088 35111 35144
refl 35094
law 35146
subst 35095 35093 35088 35145 35147
+ 33237 1
+ 512 35135
= 35149 35150
spec 35140 33394 35141
spec 35151 35085 35152
subst 35087 35094 35089 35148 35153
subst 35087 35089 34957 35092 35154
+ 33395 2691
= 33481 35149
= 1221 1
* 18883 112
= 33485 1
+ 21035 21169
= 33489 1
+ 112 21169
= 33493 128
= 33488 1
= 33497 1
= 33500 128
refl 21173
law 35168
subst 35167 21035 112 35034 35169
+ 1 33325
= 33497 35171
refl 21171
law 35173
subst 35172 21035 112 35034 35174
subst 35166 21173 20903 35170 35175
spec 19194 112 19200
subst 35165 21171 20903 35176 35177
refl 35163
law 35179
subst 35164 21169 20903 35178 35180
+ 1 33488
= 33489 35182
refl 35161
law 35184
subst 35183 21035 112 35034 35185
subst 35162 35163 35085 35181 35186
spec 19215 112 19216
subst 35160 35161 35085 35187 35188
* 1 127
= 1221 35190
refl 2691
law 35192
subst 35191 1191 18883 18930 35193
subst 35158 35159 35085 35189 35194
refl 35156
law 35196
subst 35157 2691 35085 35195 35197
+ 1 1221
= 33233 35199
= 1362 1
= 33537 1
= 33541 1
= 33545 12310
= 33540 1
= 33549 1
= 33552 12310
refl 33501
law 35208
subst 35207 33328 364 35028 35209
= 33549 35032
refl 33498
law 35212
subst 35211 33328 364 35028 35213
subst 35206 33501 33394 35210 35214
spec 19194 364 19200
subst 35205 33498 33394 35215 35216
refl 33494
law 35218
subst 35204 33490 33394 35217 35219
+ 1 33540
= 33541 35221
refl 33491
law 35223
subst 35222 33328 364 35028 35224
subst 35203 33494 33395 35220 35225
spec 19215 364 19216
subst 35202 33491 33395 35226 35227
* 1 512
= 1362 35229
refl 8917
law 35231
subst 35230 1191 18883 18930 35232
subst 35201 33486 33395 35228 35233
refl 34951
law 35235
subst 35200 8917 33395 35234 35236
subst 34954 35156 35086 35198 35237
subst 34954 35086 34957 35155 35238
subst 34954 34957 34953 35084 35239
+ 1222 1
= 35241 8917
imp 35242 89
all 35243
imp 35244 89
s 33234
* 35246 690
s 35247
= 7 35248
imp 35249 89
all 35250
imp 35251 89
* 1 35248
+ 35253 5
= 739 35254
imp 35255 89
all 35256
imp 35257 89
imp 35258 89
imp 35252 35259
imp 35260 89
imp 33091 35261
imp 33592 35262
spec 1469 2691 4386
spec 35263 17 35264
+ 6807 1
= 35266 8917
imp 35267 89
all 35268
imp 35269 89
= 35241 6807
imp 35271 89
all 35272
imp 35273 89
= 33619 5
imp 35275 89
all 35276
imp 35277 89
= 33588 5
imp 35279 89
all 35280
imp 35281 89
imp 35278 35282
imp 33627 35283
= 33593 17
imp 35285 89
all 35286
imp 35287 89
imp 108 33640
imp 35288 35289
all 35290
spec 125 8713 4386
spec 35291 6734 35292
spec 35284 1221 35293
+ 8713 792
= 35295 6734
spec 35272 792 4386
= 33658 1
+ 51 35085
+ 51 35299
+ 51 35300
= 1 6807
= 6807 1
* 18883 20916
= 33668 1
+ 20916 20905
= 33673 1
+ 112 20905
+ 51 35308
= 33679 216
= 33678 1
+ 112 20904
+ 51 35312
= 33685 216
spec 23901 20903 23907
refl 35313
law 35316
subst 35314 35312 35299 35315 35317
spec 23901 20904 23907
subst 35311 35313 35300 35318 35319
refl 35309
law 35321
subst 35310 35308 35300 35320 35322
spec 23860 20905 23861
subst 35307 35309 35301 35323 35324
+ 21027 21015
= 33702 1
+ 20916 21015
= 33707 23858
= 33701 1
= 33711 1
= 33715 216
spec 23901 112 23907
refl 20926
law 35334
subst 35332 20925 20904 35333 35335
spec 23860 20916 23861
subst 35331 20926 20905 35336 35337
= 33725 1
= 33728 23858
= 33700 1
= 33732 1
= 33735 216
refl 21039
law 35344
subst 35343 21035 112 35034 35345
= 33732 35171
refl 21036
law 35348
subst 35347 19157 51 19162 35349
subst 35342 21039 20916 35346 35350
spec 19174 112 19180
subst 35341 21036 20916 35351 35352
refl 21031
law 35354
subst 35340 21027 20916 35353 35355
+ 1 33700
= 33725 35357
refl 21028
law 35359
subst 35358 21027 20916 35353 35360
subst 35339 21031 21018 35356 35361
spec 19194 20916 19200
subst 35330 21028 21018 35362 35363
subst 35330 21018 20905 35338 35364
refl 35328
law 35366
subst 35329 21015 20905 35365 35367
+ 1 33701
= 33702 35369
refl 35326
law 35371
subst 35370 21027 20916 35353 35372
subst 35327 35328 35306 35368 35373
spec 19215 20916 19216
subst 35305 35326 35306 35374 35375
subst 35305 35306 35301 35325 35376
* 18883 222
= 33772 19213
refl 35378
law 35380
subst 35379 222 20916 23880 35381
* 1 561
= 6807 35383
refl 6734
law 35385
subst 35384 1191 18883 18930 35386
subst 35303 35378 35304 35382 35387
subst 35303 35304 35301 35377 35388
subst 35302 6734 35301 35389 35386
+ 35299 18882
= 33786 1
+ 35085 18882
+ 51 35393
= 33791 216
= 33790 1
+ 112 21122
= 33797 128
= 33796 1
= 33802 1
spec 23901 20916 23907
subst 35400 20926 20905 35336 35401
= 33807 128
= 20503 1
= 20454 216
refl 20957
law 35406
subst 35405 20956 20916 23807 35407
spec 23901 51 23907
subst 35404 20957 20917 35408 35409
refl 21127
law 35411
subst 35403 20952 20917 35410 35412
+ 33390 1
+ 127 128
= 35414 35415
spec 34996 112 34997
spec 35416 18882 35417
subst 35399 21127 20921 35413 35418
subst 35399 20921 20905 35402 35419
refl 35397
law 35421
subst 35398 21122 20905 35420 35422
+ 33391 1
+ 127 35414
= 35424 35425
spec 34996 20903 34997
spec 35426 18882 35427
subst 35396 35397 35308 35423 35428
subst 35396 35308 35300 35320 35429
refl 35394
law 35431
subst 35395 35393 35300 35430 35432
+ 33663 1
+ 51 35424
= 35434 35435
spec 12231 35085 12232
spec 35436 18882 35437
subst 35392 35394 35301 35433 35438
+ 35299 792
= 33839 35434
refl 35440
law 35442
subst 35441 792 18882 18925 35443
= 33658 20890
= 1222 1
+ 35085 51
= 33847 1
+ 20903 51
+ 112 35449
= 33851 128
= 33850 1
+ 112 20956
= 33856 128
refl 35453
law 35455
subst 35454 20956 20916 23807 35456
spec 35416 51 35417
subst 35452 35453 20925 35457 35458
subst 35452 20925 20904 35333 35459
refl 35450
law 35461
subst 35451 35449 20904 35460 35462
spec 35426 51 35427
subst 35448 35450 35312 35463 35464
subst 35448 35312 35299 35315 35465
s 35085
= 1 33847
+ 35085 0
s 35469
= 33874 193
add0 35085
law 35472
refl 35470
law 35474
subst 35471 35469 35085 35473 35475
addS 35085 0
law 35477
subst 35448 35470 35467 35476 35478
refl 35447
law 35480
subst 35468 35447 35467 35479 35481
= 1222 193
refl 8713
law 35484
subst 35483 2691 35085 35195 35485
subst 35446 35467 35447 35482 35486
subst 35446 35447 35299 35466 35487
refl 35295
law 35489
subst 35445 8713 35299 35488 35490
subst 35298 35440 35391 35444 35491
subst 35298 35391 35301 35439 35492
subst 35298 35301 6734 35390 35493
mp 35296 35297 35494
intro 35495
mp 35274 35294 35496
= 33619 1737
imp 35498 89
all 35499
imp 35500 89
imp 21587 35501
imp 33907 35502
spec 33921 222 33935
spec 35503 127 35504
mp 33907 35505 33938
mp 1220 35506 4386
mp 35270 35497 35507
mp 35245 35265 35508
mp 1485 35509 4386
subst 34950 34951 34953 35240 35510
mp 1539 4386 35511
= 665 34937
imp 35513 89
all 35514
imp 35515 89
+ 34942 112
= 739 35517
imp 35518 89
all 35519
imp 35520 89
imp 35521 89
imp 35516 35522
imp 35523 89
+ 8917 8729
+ 34953 51
= 34077 1
+ 51 34957
= 1 1540
= 1540 1
+ 34957 51
= 34083 1
+ 51 34956
+ 112 35533
spec 23901 34956 23907
+ 34956 51
+ 112 35536
= 34093 128
= 34092 1
+ 51 34955
+ 112 35540
spec 23901 34955 23907
+ 34955 51
+ 112 35543
= 34102 128
= 34101 1
+ 112 33787
spec 23901 33395 23907
+ 112 33848
= 34111 128
= 34110 1
+ 512 216
+ 51 12310
= 35552 35553
spec 34980 51 34981
spec 35554 33394 35555
= 34124 12310
= 34123 1
spec 35554 364 35555
= 34133 12310
spec 35071 51 35072
refl 33857
law 35562
subst 35560 12246 12188 35561 35563
spec 35137 51 35142
subst 35558 33857 33716 35564 35565
subst 35558 33716 33674 35559 35566
refl 33853
law 35568
subst 35557 33852 33674 35567 35569
spec 35151 51 35152
subst 35551 33853 33686 35570 35571
subst 35551 33686 33787 35556 35572
refl 35549
law 35574
subst 35550 33848 33787 35573 35575
+ 33238 1
+ 127 35149
= 35577 35578
spec 34996 33395 34997
spec 35579 51 35580
subst 35546 35549 35547 35576 35581
subst 35546 35547 35540 35548 35582
refl 35544
law 35584
subst 35545 35543 35540 35583 35585
+ 33239 1
+ 127 35577
= 35587 35588
spec 34996 34955 34997
spec 35589 51 35590
subst 35539 35544 35541 35586 35591
subst 35539 35541 35533 35542 35592
refl 35537
law 35594
subst 35538 35536 35533 35593 35595
+ 33240 1
+ 127 35587
= 35597 35598
spec 34996 34956 34997
spec 35599 51 35600
subst 35532 35537 35534 35596 35601
subst 35532 35534 35528 35535 35602
= 1540 34179
refl 35526
law 35605
subst 35604 34953 34957 35083 35606
subst 35530 35531 35528 35603 35607
subst 35529 35526 35528 35608 35606
+ 33395 35299
= 34186 1
+ 51 35088
+ 364 35612
= 34190 1
+ 51 35089
= 34194 216
refl 35615
law 35617
subst 35616 35089 34957 35092 35618
spec 35554 35088 35555
subst 35614 35615 35528 35619 35620
+ 33394 35299
+ 364 35622
= 34203 12310
= 34202 1
+ 51 35098
+ 364 35626
= 34209 1
+ 51 35099
= 34213 216
refl 35629
law 35631
subst 35630 35099 35088 35111 35632
spec 35554 35098 35555
subst 35628 35629 35612 35633 35634
+ 364 35299
+ 364 35636
= 34222 12310
= 34221 1
+ 51 35112
= 34227 216
refl 35640
law 35642
subst 35641 35112 35098 35131 35643
spec 35554 35085 35555
subst 35639 35640 35626 35644 35645
refl 35637
law 35647
subst 35638 35636 35626 35646 35648
spec 35137 35299 35142
subst 35625 35637 35627 35649 35650
subst 35625 35627 35612 35635 35651
refl 35623
law 35653
subst 35624 35622 35612 35652 35654
spec 35151 35299 35152
subst 35611 35623 35613 35655 35656
subst 35611 35613 35528 35621 35657
+ 33395 8729
= 34247 35149
= 1238 1
= 1238 34179
refl 8729
law 35663
subst 35662 2691 35085 35195 35664
subst 35661 35447 35299 35466 35665
refl 35659
law 35667
subst 35660 8729 35299 35666 35668
+ 1 1238
= 34077 35670
refl 35525
law 35672
subst 35671 8917 33395 35234 35673
subst 35527 35659 35610 35669 35674
subst 35527 35610 35528 35658 35675
subst 35527 35528 35526 35609 35676
+ 1239 1
= 35678 8917
imp 35679 89
all 35680
imp 35681 89
s 34078
* 35683 690
s 35684
= 7 35685
imp 35686 89
all 35687
imp 35688 89
* 1 35685
+ 35690 5
= 739 35691
imp 35692 89
all 35693
imp 35694 89
imp 35695 89
imp 35689 35696
imp 35697 89
imp 33966 35698
imp 34271 35699
spec 1469 8729 4386
spec 35700 5 35701
= 35678 6807
imp 35703 89
all 35704
imp 35705 89
= 34267 5
imp 35707 89
all 35708
imp 35709 89
imp 35278 35710
imp 34301 35711
= 34272 17
imp 35713 89
all 35714
imp 35715 89
imp 108 34309
imp 35716 35717
all 35718
spec 125 8730 4386
spec 35719 6734 35720
spec 35712 1221 35721
+ 8730 51
= 35723 6734
spec 35704 51 4386
= 34327 1
+ 35300 51
= 34332 1
+ 35299 51
+ 51 35729
= 34337 216
= 34336 1
+ 51 35447
= 34342 216
refl 35733
law 35735
subst 35734 35447 35299 35466 35736
spec 35436 51 35437
subst 35732 35733 35300 35737 35738
refl 35730
law 35740
subst 35731 35729 35300 35739 35741
+ 33664 1
+ 51 35434
= 35743 35744
spec 12231 35299 12232
spec 35745 51 35746
subst 35728 35730 35301 35742 35747
= 34327 34179
= 1239 1
s 35299
= 1 34336
+ 35299 0
s 35753
= 34364 193
add0 35299
law 35756
refl 35754
law 35758
subst 35755 35753 35299 35757 35759
addS 35299 0
law 35761
subst 35732 35754 35751 35760 35762
refl 35729
law 35764
subst 35752 35729 35751 35763 35765
= 1239 193
refl 8730
law 35768
subst 35767 8729 35299 35666 35769
subst 35750 35751 35729 35766 35770
subst 35750 35729 35300 35739 35771
refl 35723
law 35773
subst 35749 8730 35300 35772 35774
subst 35726 35727 35301 35748 35775
subst 35726 35301 6734 35390 35776
mp 35724 35725 35777
intro 35778
mp 35706 35722 35779
mp 35270 35780 35507
mp 35682 35702 35781
mp 1500 35782 4386
subst 35524 35525 35526 35677 35783
mp 1556 4386 35784
= 169 34937
imp 35786 89
all 35787
imp 35788 89
+ 34942 17
= 739 35790
imp 35791 89
all 35792
imp 35793 89
imp 35794 89
imp 35789 35795
imp 35796 89
+ 8917 8746
+ 34953 792
= 34516 1
+ 51 35528
= 1 1557
= 1557 1
+ 34957 18882
= 34522 1
+ 51 35533
+ 112 35806
= 34526 1
+ 51 35534
= 34531 216
refl 35809
law 35811
subst 35810 35534 35528 35535 35812
spec 23901 35533 23907
subst 35808 35809 35801 35813 35814
+ 34956 18882
+ 112 35816
= 34541 128
= 34540 1
+ 51 35540
+ 112 35820
= 34547 1
+ 51 35541
= 34552 216
refl 35823
law 35825
subst 35824 35541 35533 35542 35826
spec 23901 35540 23907
subst 35822 35823 35806 35827 35828
+ 34955 18882
+ 112 35830
= 34562 128
= 34561 1
+ 112 34333
= 34568 1
+ 51 35547
= 34573 216
refl 35836
law 35838
subst 35837 35547 35540 35548 35839
spec 23901 33787 23907
subst 35835 35836 35820 35840 35841
+ 112 33792
= 34583 128
= 34582 1
= 34589 1
= 34594 216
refl 33687
law 35848
subst 35847 33686 33787 35556 35849
spec 35554 33674 35555
subst 35846 33687 34333 35850 35851
= 34604 12310
= 34603 1
= 34610 1
= 34614 216
refl 33717
law 35857
subst 35856 33716 33674 35559 35858
spec 35554 12188 35555
subst 35855 33717 33675 35859 35860
= 34624 12310
= 34623 1
= 34629 216
refl 20455
law 35865
subst 35864 12246 12188 35561 35866
spec 35554 51 35555
subst 35863 20455 20438 35867 35868
refl 33808
law 35870
subst 35862 20505 20438 35869 35871
spec 35137 18882 35142
subst 35854 33808 33803 35872 35873
subst 35854 33803 33675 35861 35874
refl 33799
law 35876
subst 35853 33798 33675 35875 35877
spec 35151 18882 35152
subst 35845 33799 33680 35878 35879
subst 35845 33680 34333 35852 35880
refl 35843
law 35882
subst 35844 33792 34333 35881 35883
spec 35579 18882 35580
subst 35833 35843 35834 35884 35885
subst 35833 35834 35820 35842 35886
refl 35831
law 35888
subst 35832 35830 35820 35887 35889
spec 35589 18882 35590
subst 35819 35831 35821 35890 35891
subst 35819 35821 35806 35829 35892
refl 35817
law 35894
subst 35818 35816 35806 35893 35895
spec 35599 18882 35600
subst 35805 35817 35807 35896 35897
subst 35805 35807 35801 35815 35898
+ 34957 792
= 34667 35597
refl 35900
law 35902
subst 35901 792 18882 18925 35903
= 1557 20890
refl 35799
law 35906
subst 35905 34953 34957 35083 35907
subst 35803 35900 35804 35904 35908
subst 35803 35804 35801 35899 35909
subst 35802 35799 35801 35910 35907
+ 33395 35300
= 34680 1
+ 51 35612
+ 364 35914
= 34684 1
+ 51 35613
= 34688 216
refl 35917
law 35919
subst 35918 35613 35528 35621 35920
spec 35554 35612 35555
subst 35916 35917 35801 35921 35922
+ 33394 35300
+ 364 35924
= 34697 12310
= 34696 1
+ 51 35626
+ 364 35928
= 34703 1
+ 51 35627
= 34707 216
refl 35931
law 35933
subst 35932 35627 35612 35635 35934
spec 35554 35626 35555
subst 35930 35931 35914 35935 35936
+ 364 35300
+ 364 35938
= 34716 12310
= 34715 1
+ 51 35636
= 34721 216
refl 35942
law 35944
subst 35943 35636 35626 35646 35945
spec 35554 35299 35555
subst 35941 35942 35928 35946 35947
refl 35939
law 35949
subst 35940 35938 35928 35948 35950
spec 35137 35300 35142
subst 35927 35939 35929 35951 35952
subst 35927 35929 35914 35937 35953
refl 35925
law 35955
subst 35926 35924 35914 35954 35956
spec 35151 35300 35152
subst 35913 35925 35915 35957 35958
subst 35913 35915 35801 35923 35959
+ 33395 8746
= 34741 35149
= 1255 1
+ 35085 792
= 34745 35424
refl 35964
law 35966
subst 35965 792 18882 18925 35967
= 1255 20890
refl 8746
law 35970
subst 35969 2691 35085 35195 35971
subst 35963 35964 35393 35968 35972
subst 35963 35393 35300 35430 35973
refl 35961
law 35975
subst 35962 8746 35300 35974 35976
+ 1 1255
= 34516 35978
refl 35798
law 35980
subst 35979 8917 33395 35234 35981
subst 35800 35961 35912 35977 35982
subst 35800 35912 35801 35960 35983
subst 35800 35801 35799 35911 35984
+ 1256 1
= 35986 8917
imp 35987 89
all 35988
imp 35989 89
s 34517
* 35991 690
s 35992
= 7 35993
imp 35994 89
all 35995
imp 35996 89
* 1 35993
+ 35998 5
= 739 35999
imp 36000 89
all 36001
imp 36002 89
imp 36003 89
imp 35997 36004
imp 36005 89
imp 25783 36006
imp 34772 36007
spec 1469 8746 4386
spec 36008 1 36009
= 35986 6807
imp 36011 89
all 36012
imp 36013 89
= 34768 5
imp 36015 89
all 36016
imp 36017 89
imp 35278 36018
imp 34802 36019
= 34773 17
imp 36021 89
all 36022
imp 36023 89
imp 108 34810
imp 36024 36025
all 36026
spec 125 8747 4386
spec 36027 6734 36028
spec 36020 1221 36029
+ 8747 0
= 36031 6734
spec 36012 0 4386
= 34828 1
+ 35301 0
add0 35301
law 36036
= 34828 23593
= 1256 1
s 35300
= 1 34332
+ 35300 0
s 36042
= 34841 193
add0 35300
law 36045
refl 36043
law 36047
subst 36044 36042 35300 36046 36048
addS 35300 0
law 36050
subst 35728 36043 36040 36049 36051
refl 35727
law 36053
subst 36041 35727 36040 36052 36054
= 1256 193
refl 8747
law 36057
subst 36056 8746 35300 35974 36058
subst 36039 36040 35727 36055 36059
subst 36039 35727 35301 35748 36060
refl 36031
law 36062
subst 36038 8747 35301 36061 36063
subst 36034 36035 35301 36037 36064
subst 36034 35301 6734 35390 36065
mp 36032 36033 36066
intro 36067
mp 36014 36030 36068
mp 35270 36069 35507
mp 35990 36010 36070
mp 1515 36071 4386
subst 35797 35798 35799 35985 36072
mp 1573 35785 36073
intro 36074
mp 1576 35512 36075
intro 36076
intro 36077
mp 1515 4386 4386
intro 36079
intro 36080
mp 1517 4386 36081
intro 36082
dne 36083
mp 1515 36078 36084
intro 36085
mp 1500 4386 4386
intro 36087
intro 36088
mp 1517 4386 36089
intro 36090
dne 36091
mp 1500 36086 36092
intro 36093
mp 1518 4386 4386
intro 36095
intro 36096
mp 1520 4386 36097
intro 36098
dne 36099
mp 1518 36094 36100
intro 36101
mp 1485 4386 4386
intro 36103
intro 36104
mp 1520 4386 36105
intro 36106
dne 36107
mp 1485 36102 36108
intro 36109
mp 1521 36110 4386
intro 36111
intro 36112
intro 36113
gen 36114
gen 36115
gen 36116
gen 36117
gen 36118
gen 36119
gen 36120
gen 36121
gen 36122
gen 36123
mp 1592 34935 36124
intro 36125
imp 1360 89
imp 1378 36127
imp 36128 89
imp 36129 89
all 36130
imp 36131 89
imp 36132 89
all 36133
* 1607 5
s 36135
= 665 36136
imp 36137 89
all 36138
imp 36139 89
* 1 36136
+ 36141 112
= 17 36142
imp 36143 89
all 36144
imp 36145 89
imp 36146 89
imp 36140 36147
imp 36148 89
imp 27435 7026
all 36150
all 36151
imp 36152 89
imp 36149 36153
imp 36154 89
imp 36155 89
all 36156
imp 36157 89
imp 36158 89
all 36159
imp 36160 89
imp 9664 89
imp 679 36162
imp 36163 89
imp 36164 89
all 36165
imp 36166 89
imp 36167 89
all 36168
imp 36169 89
all 36170
= 2072 692
imp 36172 89
all 36173
imp 36174 89
imp 36175 89
imp 689 36176
imp 36177 89
imp 36178 264
imp 683 36179
all 36180
all 36181
imp 36182 89
imp 679 36183
imp 36184 89
imp 36185 89
all 36186
imp 36187 89
imp 36188 89
all 36189
imp 36190 89
all 36191
all 36192
spec 715 364 4386
spec 36193 127 36194
spec 36171 2691 36195
spec 36161 17 36196
= 1606 36136
imp 36198 89
all 36199
imp 36200 89
+ 36141 512
= 17 36202
imp 36203 89
all 36204
imp 36205 89
imp 36206 89
imp 36201 36207
imp 36208 89
* 1624 5
s 36210
= 1361 36211
imp 36212 89
all 36213
imp 36214 89
* 1 36211
+ 36216 364
= 17 36217
imp 36218 89
all 36219
imp 36220 89
imp 36221 89
imp 36215 36222
imp 36223 89
* 1641 5
s 36225
= 562 36226
imp 36227 89
all 36228
imp 36229 89
* 1 36226
+ 36231 127
= 17 36232
imp 36233 89
all 36234
imp 36235 89
imp 36236 89
imp 36230 36237
imp 36238 89
imp 36239 89
imp 36224 36240
imp 36241 89
imp 36242 89
imp 36209 36243
imp 36244 89
imp 36245 89
imp 36152 36246
imp 36247 89
imp 36248 89
all 36249
imp 36250 89
imp 36251 89
all 36252
imp 36253 89
imp 24638 9661
all 36255
all 36256
= 2065 11501
imp 36258 89
all 36259
imp 36260 89
+ 11506 519
= 17 36262
imp 36263 89
all 36264
imp 36265 89
imp 36266 89
imp 36261 36267
imp 36268 89
= 1606 11518
imp 36270 89
all 36271
imp 36272 89
+ 11523 512
= 17 36274
imp 36275 89
all 36276
imp 36277 89
imp 36278 89
imp 36273 36279
imp 36280 89
= 1361 11535
imp 36282 89
all 36283
imp 36284 89
+ 11540 364
= 17 36286
imp 36287 89
all 36288
imp 36289 89
imp 36290 89
imp 36285 36291
imp 36292 89
imp 36293 89
imp 36281 36294
imp 36295 89
imp 36296 89
imp 36269 36297
imp 36298 89
imp 36299 89
imp 36257 36300
imp 36301 89
imp 36302 89
all 36303
imp 36304 89
imp 36305 89
all 36306
imp 36307 89
= 169 11784
imp 36309 89
all 36310
imp 36311 89
imp 36312 9980
all 36313
all 36314
imp 36315 89
imp 36281 36316
imp 36317 89
imp 36318 89
all 36319
imp 36320 89
imp 36321 89
all 36322
* 11670 5
s 36324
= 665 36325
imp 36326 89
all 36327
imp 36328 89
* 1 36325
+ 36330 112
= 17 36331
imp 36332 89
all 36333
imp 36334 89
imp 36335 89
imp 36329 36336
imp 36337 89
= 169 11900
imp 36339 89
all 36340
imp 36341 89
imp 36342 6730
all 36343
all 36344
imp 36345 89
imp 36338 36346
imp 36347 89
imp 36348 89
all 36349
imp 36350 89
imp 36351 89
all 36352
imp 36353 89
imp 5914 264
imp 683 36355
all 36356
all 36357
imp 36358 89
imp 679 36359
imp 36360 89
imp 36361 89
all 36362
imp 36363 89
imp 36364 89
all 36365
imp 36366 89
all 36367
all 36368
spec 715 5 4386
spec 36369 1 36370
spec 713 8934 36371
spec 36354 112 36372
imp 24646 9679
all 36374
all 36375
* 11653 5
s 36377
= 4086 36378
imp 36379 89
all 36380
imp 36381 89
* 1 36378
+ 36383 690
= 17 36384
imp 36385 89
all 36386
imp 36387 89
imp 36388 89
imp 36382 36389
imp 36390 89
= 2065 36325
imp 36392 89
all 36393
imp 36394 89
+ 36330 519
= 17 36396
imp 36397 89
all 36398
imp 36399 89
imp 36400 89
imp 36395 36401
imp 36402 89
* 11687 5
s 36404
= 1606 36405
imp 36406 89
all 36407
imp 36408 89
* 1 36405
+ 36410 512
= 17 36411
imp 36412 89
all 36413
imp 36414 89
imp 36415 89
imp 36409 36416
imp 36417 89
imp 36418 89
imp 36403 36419
imp 36420 89
imp 36421 89
imp 36391 36422
imp 36423 89
imp 36424 89
imp 36376 36425
imp 36426 89
imp 36427 89
all 36428
imp 36429 89
imp 36430 89
all 36431
imp 36432 89
imp 24760 9705
all 36434
all 36435
* 11768 5
s 36437
= 7127 36438
imp 36439 89
all 36440
imp 36441 89
* 1 36438
+ 36443 739
= 17 36444
imp 36445 89
all 36446
imp 36447 89
imp 36448 89
imp 36442 36449
imp 36450 89
* 11785 5
s 36452
= 4086 36453
imp 36454 89
all 36455
imp 36456 89
* 1 36453
+ 36458 690
= 17 36459
imp 36460 89
all 36461
imp 36462 89
imp 36463 89
imp 36457 36464
imp 36465 89
* 11802 5
s 36467
= 2065 36468
imp 36469 89
all 36470
imp 36471 89
* 1 36468
+ 36473 519
= 17 36474
imp 36475 89
all 36476
imp 36477 89
imp 36478 89
imp 36472 36479
imp 36480 89
imp 36481 89
imp 36466 36482
imp 36483 89
imp 36484 89
imp 36451 36485
imp 36486 89
imp 36487 89
imp 36436 36488
imp 36489 89
imp 36490 89
all 36491
imp 36492 89
imp 36493 89
all 36494
imp 36495 89
= 169 26666
imp 36497 89
all 36498
imp 36499 89
imp 36500 9980
all 36501
all 36502
imp 36503 89
imp 36481 36504
imp 36505 89
imp 36506 89
all 36507
imp 36508 89
imp 36509 89
all 36510
* 11918 5
s 36512
= 665 36513
imp 36514 89
all 36515
imp 36516 89
* 1 36513
+ 36518 112
= 17 36519
imp 36520 89
all 36521
imp 36522 89
imp 36523 89
imp 36517 36524
imp 36525 89
= 169 26776
imp 36527 89
all 36528
imp 36529 89
imp 36530 6730
all 36531
all 36532
imp 36533 89
imp 36526 36534
imp 36535 89
imp 36536 89
all 36537
imp 36538 89
imp 36539 89
all 36540
imp 36541 89
spec 713 1640 36371
spec 36542 127 36543
imp 13388 264
imp 24875 36545
all 36546
all 36547
* 11884 5
s 36549
= 7236 36550
imp 36551 89
all 36552
imp 36553 89
* 1 36550
+ 36555 1141
= 17 36556
imp 36557 89
all 36558
imp 36559 89
imp 36560 89
imp 36554 36561
imp 36562 89
* 11901 5
s 36564
= 7127 36565
imp 36566 89
all 36567
imp 36568 89
* 1 36565
+ 36570 739
= 17 36571
imp 36572 89
all 36573
imp 36574 89
imp 36575 89
imp 36569 36576
imp 36577 89
= 4086 36513
imp 36579 89
all 36580
imp 36581 89
+ 36518 690
= 17 36583
imp 36584 89
all 36585
imp 36586 89
imp 36587 89
imp 36582 36588
imp 36589 89
imp 36590 89
imp 36578 36591
imp 36592 89
imp 36593 89
imp 36563 36594
imp 36595 89
imp 36596 89
imp 36548 36597
imp 36598 89
imp 36599 89
all 36600
imp 36601 89
imp 36602 89
all 36603
imp 36604 89
imp 13821 264
imp 24962 36606
all 36607
all 36608
* 26633 5
s 36610
= 9776 36611
imp 36612 89
all 36613
imp 36614 89
* 1 36611
+ 36616 1203
= 17 36617
imp 36618 89
all 36619
imp 36620 89
imp 36621 89
imp 36615 36622
imp 36623 89
* 26650 5
s 36625
= 7236 36626
imp 36627 89
all 36628
imp 36629 89
* 1 36626
+ 36631 1141
= 17 36632
imp 36633 89
all 36634
imp 36635 89
imp 36636 89
imp 36630 36637
imp 36638 89
* 26667 5
s 36640
= 7127 36641
imp 36642 89
all 36643
imp 36644 89
* 1 36641
+ 36646 739
= 17 36647
imp 36648 89
all 36649
imp 36650 89
imp 36651 89
imp 36645 36652
imp 36653 89
imp 36654 89
imp 36639 36655
imp 36656 89
imp 36657 89
imp 36624 36658
imp 36659 89
imp 36660 89
imp 36609 36661
imp 36662 89
imp 36663 89
all 36664
imp 36665 89
imp 36666 89
all 36667
imp 36668 89
= 364 257
imp 36670 89
all 36671
imp 36672 89
imp 36673 89
imp 246 36674
imp 36675 89
imp 13388 36676
imp 24875 36677
all 36678
all 36679
= 112 36556
imp 36681 89
all 36682
imp 36683 89
imp 36684 89
imp 36554 36685
imp 36686 89
= 112 36571
imp 36688 89
all 36689
imp 36690 89
imp 36691 89
imp 36569 36692
imp 36693 89
= 112 36583
imp 36695 89
all 36696
imp 36697 89
imp 36698 89
imp 36582 36699
imp 36700 89
imp 36701 89
imp 36694 36702
imp 36703 89
imp 36704 89
imp 36687 36705
imp 36706 89
imp 36707 89
imp 36680 36708
imp 36709 89
imp 36710 89
all 36711
imp 36712 89
spec 36667 5 4386
spec 36711 1 4386
= 665 26776
imp 36716 89
all 36717
imp 36718 89
* 222 512
s 36720
= 7 36721
imp 36722 89
all 36723
imp 36724 89
* 1 36721
+ 36726 5
= 519 36727
imp 36728 89
all 36729
imp 36730 89
imp 36731 89
imp 36725 36732
imp 36733 89
imp 36734 624
imp 36719 36735
= 169 26883
imp 36737 89
all 36738
imp 36739 89
imp 36740 10885
all 36741
spec 36742 5 4386
spec 36736 1 36743
+ 24756 1
= 36745 26666
imp 36746 89
all 36747
imp 36748 89
= 665 24871
imp 36750 89
all 36751
imp 36752 89
+ 24871 1
= 36754 5
imp 36755 89
all 36756
imp 36757 89
imp 36758 16351
imp 36753 36759
all 21635
spec 125 6 4386
spec 36761 11883 36762
spec 36760 11917 36763
mp 24760 36764 4386
= 11917 11917
spec 36747 792 4386
refl 11917
law 36768
mp 36766 36767 36769
intro 36770
mp 36749 36765 36771
mp 36500 36744 36772
= 169 26649
imp 36774 89
all 36775
imp 36776 89
= 665 26759
imp 36778 89
all 36779
imp 36780 89
* 222 690
s 36782
= 7 36783
imp 36784 89
all 36785
imp 36786 89
* 1 36783
+ 36788 5
= 739 36789
imp 36790 89
all 36791
imp 36792 89
imp 36793 89
imp 36787 36794
imp 36795 89
imp 36796 36734
imp 36781 36797
= 169 26866
imp 36799 89
all 36800
imp 36801 89
imp 36802 3114
all 36803
spec 36804 5 4386
spec 36798 1 36805
= 36745 26649
imp 36807 89
all 36808
imp 36809 89
spec 36760 11900 36763
mp 24760 36811 4386
= 11900 11900
spec 36808 51 4386
refl 11900
law 36815
mp 36813 36814 36816
intro 36817
mp 36810 36812 36818
mp 36777 36806 36819
* 222 2389
s 36821
= 7 36822
imp 36823 89
all 36824
imp 36825 89
* 1 36822
+ 36827 5
= 2867 36828
imp 36829 89
all 36830
imp 36831 89
imp 36832 89
imp 36826 36833
imp 36834 89
imp 36835 36796
imp 36753 36836
imp 13821 1150
imp 24962 36838
all 36839
spec 36840 5 4386
spec 36837 1 36841
mp 24760 36842 4386
mp 9198 36843 4386
mp 699 36820 36844
mp 2735 36773 36845
intro 36846
intro 36847
gen 36848
gen 36849
mp 36436 4386 36850
= 7127 11825
imp 36852 89
all 36853
imp 36854 89
+ 11830 739
= 127 36856
imp 36857 89
all 36858
imp 36859 89
imp 36860 89
imp 36855 36861
imp 36862 89
+ 11768 1
= 36864 11801
imp 36865 89
all 36866
imp 36867 89
+ 11884 1
= 36869 11917
imp 36870 89
all 36871
imp 36872 89
= 7 11941
imp 36874 89
all 36875
imp 36876 89
+ 11946 5
= 364 36878
imp 36879 89
all 36880
imp 36881 89
imp 36882 89
imp 36877 36883
imp 36884 89
* 11884 17
s 36886
= 7 36887
imp 36888 89
all 36889
imp 36890 89
* 1 36887
+ 36892 5
= 112 36893
imp 36894 89
all 36895
imp 36896 89
imp 36897 89
imp 36891 36898
imp 36899 89
imp 36885 36900
imp 36873 36901
spec 36502 11652 4386
spec 36902 690 36903
+ 11653 51
= 36905 11686
spec 36866 51 4386
+ 11768 51
= 36908 1
+ 739 739
+ 739 36910
+ 51 36911
+ 51 36912
= 1 11801
= 11801 1
+ 36911 18882
+ 1141 1141
+ 1141 36917
+ 36918 18882
= 36919 1
+ 51 36910
+ 51 36921
+ 739 36922
+ 51 36917
+ 51 36924
+ 1141 36925
= 36926 1
+ 739 36921
+ 51 36928
+ 1141 36924
+ 51 36930
= 36931 216
+ 1141 216
+ 51 31057
= 36933 36934
+ 1203 8
+ 1203 1
+ 5 36937
= 36936 36938
all 36939
spec 34 739 4386
spec 36940 51 36941
spec 36935 36910 36942
refl 36929
law 36944
subst 36932 36928 36912 36943 36945
spec 36935 36921 36942
subst 36927 36929 36913 36946 36947
+ 36910 18882
+ 739 36949
+ 36917 18882
+ 1141 36951
= 36952 31057
= 36951 1
+ 51 739
+ 51 36955
+ 739 36956
+ 51 1141
+ 51 36958
+ 1141 36959
= 36960 1
+ 739 36955
+ 51 36962
+ 1141 36958
+ 51 36964
= 36965 216
spec 36935 739 36942
refl 36963
law 36968
subst 36966 36962 36921 36967 36969
spec 36935 36955 36942
subst 36961 36963 36922 36970 36971
+ 739 18882
+ 739 36973
+ 1141 18882
+ 1141 36975
= 36976 31057
= 36975 1
+ 739 51
+ 51 36979
+ 1141 51
+ 51 36981
= 36982 216
+ 1 1141
= 31057 36984
spec 15 739 4386
spec 36985 51 36986
refl 36980
law 36988
subst 36983 36979 36955 36987 36989
spec 36935 51 36942
subst 36978 36980 36956 36990 36991
refl 36974
law 36993
subst 36977 36973 36956 36992 36994
+ 36917 1
+ 1141 31057
= 36996 36997
+ 1203 5
+ 36999 1
= 37000 36936
all 37001
spec 23 739 4386
spec 37002 739 37003
spec 36998 18882 37004
subst 36954 36974 36957 36995 37005
subst 36954 36957 36922 36972 37006
refl 36950
law 37008
subst 36953 36949 36922 37007 37009
+ 36918 1
+ 1141 36996
= 37011 37012
spec 37002 36910 37003
spec 37013 18882 37014
subst 36920 36950 36923 37010 37015
subst 36920 36923 36913 36948 37016
+ 36911 792
+ 36918 792
= 37019 37011
refl 37018
law 37021
subst 37020 792 18882 18925 37022
= 11801 20890
= 11767 1
* 18883 739
* 18883 1141
= 37027 1
* 51 739
* 18882 739
+ 37029 37030
* 51 1141
* 18882 1141
+ 37032 37033
= 37034 1
+ 739 37030
+ 1141 37033
= 37037 31057
= 37033 1
+ 37029 37029
+ 37032 37032
= 37041 1
+ 739 37029
+ 1141 37032
= 37044 31057
spec 56 739 4386
refl 37043
law 37047
subst 37045 37029 739 37046 37048
+ 1 37032
= 37041 37050
refl 37040
law 37052
subst 37051 37029 739 37046 37053
subst 37042 37043 36910 37049 37054
spec 19194 739 19200
subst 37039 37040 36910 37055 37056
refl 37036
law 37058
subst 37038 37030 36910 37057 37059
+ 1 37033
= 37034 37061
refl 37031
law 37063
subst 37062 37029 739 37046 37064
subst 37035 37036 36911 37060 37065
spec 19215 739 19216
subst 37028 37031 36911 37066 37067
* 1 1141
= 11767 37069
refl 11652
law 37071
subst 37070 1191 18883 18930 37072
subst 37025 37026 36911 37068 37073
refl 11686
law 37075
subst 37024 11652 36911 37074 37076
subst 36915 37018 36916 37023 37077
subst 36915 36916 36913 37017 37078
subst 36914 11686 36913 37079 37076
+ 36912 51
+ 51 36918
+ 37082 51
= 37083 1
+ 36911 51
+ 51 37085
+ 36918 51
+ 51 37087
= 37088 216
= 37087 1
+ 36910 51
+ 739 37091
+ 36917 51
+ 1141 37093
= 37094 31057
= 37093 1
+ 739 36979
+ 1141 36981
= 37098 31057
refl 37097
law 37100
subst 37099 36979 36955 36987 37101
spec 36998 51 37004
subst 37096 37097 36962 37102 37103
subst 37096 36962 36921 36967 37104
refl 37092
law 37106
subst 37095 37091 36921 37105 37107
spec 37013 51 37014
subst 37090 37092 36928 37108 37109
subst 37090 36928 36912 36943 37110
refl 37086
law 37112
subst 37089 37085 36912 37111 37113
+ 37082 1
+ 51 37011
= 37115 37116
spec 12231 36911 12232
spec 37117 51 37118
subst 37084 37086 36913 37114 37119
= 36908 34179
= 11768 1
s 36911
= 1 37087
+ 36911 0
s 37125
+ 36918 0
s 37127
= 37128 193
add0 36911
law 37130
refl 37126
law 37132
subst 37129 37125 36911 37131 37133
addS 36911 0
law 37135
subst 37090 37126 37123 37134 37136
refl 37085
law 37138
subst 37124 37085 37123 37137 37139
= 11768 193
refl 11653
law 37142
subst 37141 11652 36911 37074 37143
subst 37122 37123 37085 37140 37144
subst 37122 37085 36912 37111 37145
refl 36905
law 37147
subst 37121 11653 36912 37146 37148
subst 36909 37081 36913 37120 37149
subst 36909 36913 11686 37080 37150
mp 36906 36907 37151
intro 37152
mp 36868 36904 37153
= 7127 11770
imp 37155 89
all 37156
imp 37157 89
+ 11775 739
= 512 37159
imp 37160 89
all 37161
imp 37162 89
imp 37163 89
imp 37158 37164
imp 37165 89
= 36864 11784
imp 37167 89
all 37168
imp 37169 89
= 36869 11900
imp 37171 89
all 37172
imp 37173 89
= 7 11886
imp 37175 89
all 37176
imp 37177 89
+ 11891 5
= 519 37179
imp 37180 89
all 37181
imp 37182 89
imp 37183 89
imp 37178 37184
imp 37185 89
imp 37186 36885
imp 37174 37187
imp 36777 10885
all 37189
spec 37190 11652 4386
spec 37188 690 37191
= 11653 11669
= 36869 5
imp 37194 89
all 37195
imp 37196 89
imp 37122 37197
spec 110 11653 4386
spec 37198 11669 37199
= 1 11784
= 11784 1
= 11784 34179
refl 11669
law 37204
subst 37203 11652 36911 37074 37205
subst 37202 37085 36912 37111 37206
subst 37201 11669 36912 37207 37205
subst 37122 36912 11669 37208 37146
mp 37193 37200 37209
mp 37170 37192 37210
mp 37166 37211 4386
mp 36863 37154 37212
mp 36451 4386 37213
= 4086 11840
imp 37215 89
all 37216
imp 37217 89
+ 11845 690
= 127 37219
imp 37220 89
all 37221
imp 37222 89
imp 37223 89
imp 37218 37224
imp 37225 89
+ 11785 1
= 37227 11801
imp 37228 89
all 37229
imp 37230 89
+ 11901 1
= 37232 11917
imp 37233 89
all 37234
imp 37235 89
= 7 11956
imp 37237 89
all 37238
imp 37239 89
+ 11961 5
= 364 37241
imp 37242 89
all 37243
imp 37244 89
imp 37245 89
imp 37240 37246
imp 37247 89
* 11901 17
s 37249
= 7 37250
imp 37251 89
all 37252
imp 37253 89
* 1 37250
+ 37255 5
= 112 37256
imp 37257 89
all 37258
imp 37259 89
imp 37260 89
imp 37254 37261
imp 37262 89
imp 37248 37263
imp 37236 37264
spec 36502 11669 4386
spec 37265 519 37266
= 11670 11686
= 11785 1
= 37232 5
imp 37270 89
all 37271
imp 37272 89
imp 37269 37273
spec 110 11670 4386
spec 37274 11686 37275
s 36912
= 1 37083
+ 36912 0
s 37279
+ 37082 0
s 37281
= 37282 193
add0 36912
law 37284
refl 37280
law 37286
subst 37283 37279 36912 37285 37287
addS 36912 0
law 37289
subst 37084 37280 37277 37288 37290
refl 37081
law 37292
subst 37278 37081 37277 37291 37293
= 11785 193
refl 11670
law 37296
subst 37295 11669 36912 37207 37297
subst 37269 37277 37081 37294 37298
subst 37269 37081 36913 37120 37299
subst 37269 36913 11686 37080 37300
mp 37268 37276 37301
mp 37231 37267 37302
mp 37226 37303 4386
mp 36466 4386 37304
mp 36481 37305 4386
intro 37306
mp 36484 37214 37307
intro 37308
mp 36487 36851 37309
intro 37310
mp 36490 36715 37311
intro 37312
mp 36713 36714 37313
intro 37314
intro 37315
mp 36503 4386 4386
intro 37317
intro 37318
mp 36505 4386 37319
intro 37320
dne 37321
mp 36503 37316 37322
intro 37323
mp 36481 4386 4386
intro 37325
intro 37326
mp 36505 4386 37327
intro 37328
dne 37329
mp 36481 37324 37330
intro 37331
mp 36506 37332 4386
mp 36669 4386 37333
intro 37334
gen 37335
mp 36508 4386 37336
intro 37337
dne 37338
mp 36605 4386 37339
intro 37340
gen 37341
mp 36511 36544 37342
intro 37343
dne 37344
intro 37345
mp 36315 4386 4386
intro 37347
intro 37348
mp 36317 4386 37349
intro 37350
dne 37351
mp 36315 37346 37352
intro 37353
mp 36281 4386 4386
intro 37355
intro 37356
mp 36317 4386 37357
intro 37358
dne 37359
mp 36281 37354 37360
intro 37361
mp 36318 37362 4386
mp 36496 4386 37363
intro 37364
gen 37365
mp 36320 4386 37366
intro 37367
dne 37368
mp 36433 4386 37369
intro 37370
gen 37371
mp 36323 36373 37372
intro 37373
dne 37374
intro 37375
mp 1360 4386 4386
intro 37377
intro 37378
mp 36128 4386 37379
intro 37380
dne 37381
mp 1360 37376 37382
intro 37383
mp 1378 4386 4386
intro 37385
intro 37386
mp 36128 4386 37387
intro 37388
dne 37389
mp 1378 37384 37390
intro 37391
mp 36129 37392 4386
mp 36308 4386 37393
intro 37394
gen 37395
mp 36131 4386 37396
intro 37397
dne 37398
mp 36254 4386 37399
intro 37400
gen 37401
mp 36134 36197 37402
intro 37403
dne 37404
gen 37405
gen 37406
gen 37407
gen 37408
gen 37409
gen 37410
mp 1433 36126 37411
intro 37412
= 7 30259
imp 37414 89
all 37415
imp 37416 89
+ 30264 5
= 690 37418
imp 37419 89
all 37420
imp 37421 89
imp 37422 89
imp 37417 37423
imp 37424 89
= 7 30088
imp 37426 89
all 37427
imp 37428 89
+ 30093 5
= 1141 37430
imp 37431 89
all 37432
imp 37433 89
imp 37434 89
imp 37429 37435
imp 37436 89
imp 37425 37437
imp 33592 37438
imp 29593 37439
imp 748 1212
imp 1196 37441
imp 29702 37442
all 37443
imp 511 24639
all 37445
all 37446
imp 1150 1449
imp 756 37448
imp 37447 37449
all 37450
all 37451
= 2072 521
imp 37453 89
all 37454
imp 37455 89
imp 37456 89
imp 518 37457
imp 37458 89
imp 13388 37459
imp 511 37460
all 37461
all 37462
= 1203 643
imp 37464 89
all 37465
imp 37466 89
imp 37467 89
imp 641 37468
imp 37469 89
imp 37470 8216
imp 756 37471
imp 37463 37472
all 37473
all 37474
all 37475
imp 13821 528
imp 511 37477
all 37478
all 37479
imp 763 9198
imp 756 37481
imp 37480 37482
all 37483
all 37484
all 37485
all 37486
= 7835 741
imp 37488 89
all 37489
imp 37490 89
imp 37491 89
imp 738 37492
imp 37493 89
imp 37494 528
imp 511 37495
all 37496
all 37497
= 2867 521
imp 37499 89
all 37500
imp 37501 89
imp 37502 89
imp 518 37503
imp 37504 89
imp 763 37505
imp 756 37506
imp 37498 37507
all 37508
all 37509
all 37510
all 37511
all 37512
spec 772 690 4386
spec 37513 519 37514
spec 37487 512 37515
spec 37476 364 37516
spec 37452 1221 37517
spec 37444 2691 37518
spec 37440 17 37519
mp 1216 37520 4386
mp 35245 37521 35508
mp 1292 37522 4386
mp 1237 4386 37523
= 7 30274
imp 37525 89
all 37526
imp 37527 89
+ 30279 5
= 690 37529
imp 37530 89
all 37531
imp 37532 89
imp 37533 89
imp 37528 37534
imp 37535 89
= 7 30103
imp 37537 89
all 37538
imp 37539 89
+ 30108 5
= 1141 37541
imp 37542 89
all 37543
imp 37544 89
imp 37545 89
imp 37540 37546
imp 37547 89
imp 37536 37548
imp 34271 37549
imp 29593 37550
spec 37444 8729 37518
spec 37551 5 37552
mp 1216 37553 4386
mp 35682 37554 35781
mp 1307 37555 4386
mp 1254 4386 37556
imp 30302 30131
imp 34772 37558
imp 29593 37559
spec 37444 8746 37518
spec 37560 1 37561
mp 1216 37562 4386
mp 35990 37563 36070
mp 1322 37564 4386
mp 1271 37557 37565
intro 37566
mp 1274 37524 37567
intro 37568
intro 37569
mp 1322 4386 4386
intro 37571
intro 37572
mp 1324 4386 37573
intro 37574
dne 37575
mp 1322 37570 37576
intro 37577
mp 1307 4386 4386
intro 37579
intro 37580
mp 1324 4386 37581
intro 37582
dne 37583
mp 1307 37578 37584
intro 37585
mp 1325 4386 4386
intro 37587
intro 37588
mp 1327 4386 37589
intro 37590
dne 37591
mp 1325 37586 37592
intro 37593
mp 1292 4386 4386
intro 37595
intro 37596
mp 1327 4386 37597
intro 37598
dne 37599
mp 1292 37594 37600
intro 37601
mp 1328 37602 4386
intro 37603
intro 37604
intro 37605
gen 37606
gen 37607
gen 37608
gen 37609
gen 37610
gen 37611
gen 37612
gen 37613
gen 37614
mp 1352 37413 37615
intro 37616
imp 37437 37425
imp 33592 37618
spec 1215 2691 4386
spec 37619 17 37620
mp 35245 37621 35508
mp 1237 37622 4386
mp 1292 4386 37623
imp 37548 37536
imp 34271 37625
spec 1215 8729 4386
spec 37626 5 37627
mp 35682 37628 35781
mp 1254 37629 4386
mp 1307 4386 37630
imp 30131 30302
imp 34772 37632
spec 1215 8746 4386
spec 37633 1 37634
mp 35990 37635 36070
mp 1271 37636 4386
mp 1322 37631 37637
intro 37638
mp 1325 37624 37639
intro 37640
intro 37641
mp 1271 4386 4386
intro 37643
intro 37644
mp 1273 4386 37645
intro 37646
dne 37647
mp 1271 37642 37648
intro 37649
mp 1254 4386 4386
intro 37651
intro 37652
mp 1273 4386 37653
intro 37654
dne 37655
mp 1254 37650 37656
intro 37657
mp 1274 4386 4386
intro 37659
intro 37660
mp 1276 4386 37661
intro 37662
dne 37663
mp 1274 37658 37664
intro 37665
mp 1237 4386 4386
intro 37667
intro 37668
mp 1276 4386 37669
intro 37670
dne 37671
mp 1237 37666 37672
intro 37673
mp 1277 37674 4386
intro 37675
intro 37676
intro 37677
gen 37678
gen 37679
gen 37680
gen 37681
gen 37682
gen 37683
gen 37684
gen 37685
gen 37686
mp 1340 37617 37687
intro 37688
= 169 563
imp 37690 89
all 37691
imp 37692 89
imp 37693 1172
all 37694
all 37695
imp 37696 89
imp 1154 37697
imp 37698 89
imp 37699 89
all 37700
imp 37701 89
imp 37702 89
all 37703
imp 37704 89
imp 1184 37705
all 37706
imp 511 6878
all 37708
all 37709
* 23673 112
s 37711
= 7 37712
imp 37713 89
all 37714
imp 37715 89
* 1 37712
+ 37717 5
= 127 37718
imp 37719 89
all 37720
imp 37721 89
imp 37722 89
imp 37716 37723
imp 37724 89
imp 528 37725
imp 812 37726
all 37727
all 37728
imp 37729 89
imp 37710 37730
imp 37731 89
imp 37732 89
all 37733
imp 37734 89
imp 37735 89
all 37736
imp 37737 89
ind 1184
= 690 257
imp 37740 89
all 37741
imp 37742 89
imp 37743 89
imp 246 37744
imp 37745 89
imp 699 37746
imp 17340 37747
all 37748
all 37749
* 721 112
s 37751
= 7 37752
imp 37753 89
all 37754
imp 37755 89
* 1 37752
+ 37757 5
= 690 37758
imp 37759 89
all 37760
imp 37761 89
imp 37762 89
imp 37756 37763
imp 37764 89
imp 2735 37765
imp 812 37766
all 37767
all 37768
imp 37769 89
imp 37750 37770
imp 37771 89
imp 37772 89
all 37773
imp 37774 89
spec 37736 127 4386
imp 528 528
imp 756 37777
all 37778
all 37779
* 4052 512
s 37781
= 7 37782
imp 37783 89
all 37784
imp 37785 89
* 1 37782
+ 37787 5
= 519 37788
imp 37789 89
all 37790
imp 37791 89
imp 37792 89
imp 37786 37793
imp 37794 89
imp 763 37795
imp 812 37796
all 37797
all 37798
imp 37799 89
imp 37780 37800
imp 37801 89
spec 37773 112 4386
intro 4386
intro 37804
gen 37805
gen 37806
mp 37780 4386 37807
= 169 17
imp 37809 89
all 37810
imp 37811 89
spec 181 5 4386
= 2 17
imp 37814 89
all 37815
imp 37816 89
imp 97 16351
imp 21543 37818
spec 36761 0 36762
spec 37819 5 37820
mp 812 37821 4386
spec 97 5 4386
mp 37817 37822 37823
mp 37812 37813 37824
intro 37825
dne 37826
intro 37827
intro 37828
gen 37829
gen 37830
mp 37799 37808 37831
intro 37832
mp 37802 37803 37833
intro 37834
mp 37775 37776 37835
intro 37836
mp 37738 37739 37837
imp 919 7026
all 37839
all 37840
* 12381 112
s 37842
= 7 37843
imp 37844 89
all 37845
imp 37846 89
* 1 37843
+ 37848 5
= 127 37849
imp 37850 89
all 37851
imp 37852 89
imp 37853 89
imp 37847 37854
imp 37855 89
imp 748 37856
imp 868 37857
all 37858
all 37859
imp 37860 89
imp 37841 37861
imp 37862 89
imp 37863 89
all 37864
imp 37865 89
imp 37866 89
all 37867
imp 37868 89
= 169 690
imp 37870 89
all 37871
imp 37872 89
imp 37873 9661
all 37874
all 37875
* 12396 112
s 37877
= 7 37878
imp 37879 89
all 37880
imp 37881 89
* 1 37878
+ 37883 5
= 127 37884
imp 37885 89
all 37886
imp 37887 89
imp 37888 89
imp 37882 37889
imp 37890 89
imp 1150 37891
imp 1095 37892
all 37893
all 37894
imp 37895 89
imp 37876 37896
imp 37897 89
imp 37898 89
all 37899
imp 37900 89
imp 37901 89
all 37902
imp 37903 89
* 561 512
s 37905
= 7 37906
imp 37907 89
all 37908
imp 37909 89
* 1 37906
+ 37911 5
= 519 37912
imp 37913 89
all 37914
imp 37915 89
imp 37916 89
imp 37910 37917
imp 37918 89
imp 37919 89
all 37920
imp 699 89
all 37922
imp 37923 89
= 739 257
imp 37925 89
all 37926
imp 37927 89
imp 37928 89
imp 246 37929
imp 37930 89
imp 37931 89
all 37932
imp 37933 89
all 37934
spec 274 364 4386
spec 37935 127 37936
spec 37924 17 37937
= 169 739
imp 37939 89
all 37940
imp 37941 89
imp 37942 9679
all 37943
all 37944
= 169 3301
imp 37946 89
all 37947
imp 37948 89
+ 739 17
s 37950
* 37951 112
s 37952
= 7 37953
imp 37954 89
all 37955
imp 37956 89
* 1 37953
+ 37958 5
= 127 37959
imp 37960 89
all 37961
imp 37962 89
imp 37963 89
imp 37957 37964
imp 37965 89
imp 1212 37966
imp 37949 37967
all 37968
all 37969
imp 37970 89
imp 37945 37971
imp 37972 89
imp 37973 89
all 37974
imp 37975 89
imp 37976 89
all 37977
imp 37978 89
+ 519 512
s 37980
* 37981 5
s 37982
= 665 37983
imp 37984 89
all 37985
imp 37986 89
* 1 37983
+ 37988 112
= 17 37989
imp 37990 89
all 37991
imp 37992 89
imp 37993 89
imp 37987 37994
imp 37995 89
+ 739 690
= 169 37997
imp 37998 89
all 37999
imp 38000 89
imp 38001 6730
all 38002
all 38003
imp 38004 89
imp 37996 38005
imp 38006 89
imp 38007 89
all 38008
imp 38009 89
imp 38010 89
all 38011
s 28981
* 38013 5
s 38014
= 665 38015
imp 38016 89
all 38017
imp 38018 89
* 1 38015
+ 38020 112
= 17 38021
imp 38022 89
all 38023
imp 38024 89
imp 38025 89
imp 38019 38026
imp 38027 89
+ 1141 739
= 169 38029
imp 38030 89
all 38031
imp 38032 89
imp 38033 700
all 38034
all 38035
imp 38036 89
imp 38028 38037
imp 38038 89
imp 38039 89
all 38040
imp 38041 89
imp 38042 89
all 38043
imp 38044 89
imp 683 6878
all 38046
all 38047
imp 38048 89
imp 679 38049
imp 38050 89
imp 38051 89
all 38052
imp 38053 89
imp 38054 89
all 38055
imp 38056 89
all 38057
imp 9689 264
imp 683 38059
all 38060
all 38061
imp 38062 89
imp 679 38063
imp 38064 89
imp 38065 89
all 38066
imp 38067 89
imp 38068 89
all 38069
imp 38070 89
all 38071
all 38072
spec 715 17 4386
spec 38073 5 38074
spec 38058 23851 38075
spec 38045 1 38076
= 169 1141
imp 38078 89
all 38079
imp 38080 89
imp 38081 9705
all 38082
all 38083
= 169 6882
imp 38085 89
all 38086
imp 38087 89
+ 1141 17
s 38089
* 38090 112
s 38091
= 7 38092
imp 38093 89
all 38094
imp 38095 89
* 1 38092
+ 38097 5
= 127 38098
imp 38099 89
all 38100
imp 38101 89
imp 38102 89
imp 38096 38103
imp 38104 89
imp 1449 38105
imp 38088 38106
all 38107
all 38108
imp 38109 89
imp 38084 38110
imp 38111 89
imp 38112 89
all 38113
imp 38114 89
imp 38115 89
all 38116
imp 38117 89
= 169 1203
imp 38119 89
all 38120
imp 38121 89
imp 38122 36545
all 38123
all 38124
= 169 7112
imp 38126 89
all 38127
imp 38128 89
+ 1203 17
s 38130
* 38131 112
s 38132
= 7 38133
imp 38134 89
all 38135
imp 38136 89
* 1 38133
+ 38138 5
= 127 38139
imp 38140 89
all 38141
imp 38142 89
imp 38143 89
imp 38137 38144
imp 38145 89
imp 8216 38146
imp 38129 38147
all 38148
all 38149
imp 38150 89
imp 38125 38151
imp 38152 89
imp 38153 89
all 38154
imp 38155 89
imp 38156 89
all 38157
imp 38158 89
imp 9198 36676
imp 38081 38160
all 38161
all 38162
= 364 38098
imp 38164 89
all 38165
imp 38166 89
imp 38167 89
imp 38096 38168
imp 38169 89
imp 1449 38170
imp 38088 38171
all 38172
all 38173
imp 38174 89
imp 38163 38175
imp 38176 89
imp 38177 89
all 38178
imp 38179 89
spec 38157 5 4386
spec 38178 1 4386
= 665 38029
imp 38183 89
all 38184
imp 38185 89
* 222 519
s 38187
= 7 38188
imp 38189 89
all 38190
imp 38191 89
* 1 38188
+ 38193 5
= 690 38194
imp 38195 89
all 38196
imp 38197 89
imp 38198 89
imp 38192 38199
imp 38200 89
imp 38201 624
imp 38186 38202
+ 1203 1141
= 169 38204
imp 38205 89
all 38206
imp 38207 89
imp 38208 7468
all 38209
spec 38210 5 4386
spec 38203 1 38211
= 12214 37997
imp 38213 89
all 38214
imp 38215 89
= 665 1141
imp 38217 89
all 38218
imp 38219 89
= 31057 5
imp 38221 89
all 38222
imp 38223 89
imp 38224 16351
imp 38220 38225
spec 36761 690 36762
spec 38226 28981 38227
mp 37942 38228 4386
= 28981 28981
spec 38214 519 4386
refl 28981
law 38232
mp 38230 38231 38233
intro 38234
mp 38216 38229 38235
mp 38001 38212 38236
* 222 2072
s 38238
= 7 38239
imp 38240 89
all 38241
imp 38242 89
* 1 38239
+ 38244 5
= 2389 38245
imp 38246 89
all 38247
imp 38248 89
imp 38249 89
imp 38243 38250
imp 38251 89
imp 38252 38201
imp 38220 38253
imp 38122 13796
all 38255
spec 38256 5 4386
spec 38254 1 38257
mp 37942 38258 4386
mp 8216 38259 4386
mp 528 38237 38260
intro 38261
intro 38262
gen 38263
gen 38264
mp 37945 4386 38265
= 5 519
imp 38267 89
* 37951 512
s 38269
= 7 38270
imp 38271 89
all 38272
imp 38273 89
* 1 38270
+ 38275 5
= 519 38276
imp 38277 89
all 38278
imp 38279 89
imp 38280 89
imp 38274 38281
imp 38282 89
+ 37951 1
= 38284 37997
imp 38285 89
all 38286
imp 38287 89
+ 1141 112
s 38289
+ 38290 1
= 38291 38029
imp 38292 89
all 38293
imp 38294 89
* 38290 519
s 38296
= 7 38297
imp 38298 89
all 38299
imp 38300 89
* 1 38297
+ 38302 5
= 690 38303
imp 38304 89
all 38305
imp 38306 89
imp 38307 89
imp 38301 38308
imp 38309 89
* 38290 127
s 38311
= 7 38312
imp 38313 89
all 38314
imp 38315 89
* 1 38312
+ 38317 5
= 364 38318
imp 38319 89
all 38320
imp 38321 89
imp 38322 89
imp 38316 38323
imp 38324 89
imp 38310 38325
imp 38295 38326
spec 38210 33462 4386
spec 38327 1 38328
= 38291 5
imp 38330 89
all 38331
imp 38332 89
+ 519 690
= 1 37997
+ 1 739
= 12214 38336
spec 15 690 4386
spec 38337 519 38338
subst 38335 28981 38334 38339 38233
+ 739 1141
= 7 38341
imp 38342 89
all 38343
imp 38344 89
+ 5 690
= 1 37950
spec 38337 5 38338
refl 33462
law 38349
subst 38347 33462 38346 38348 38350
= 12214 739
imp 38352 89
all 38353
imp 38354 89
= 665 739
imp 38356 89
all 38357
imp 38358 89
+ 112 1141
s 38360
+ 38361 1
+ 739 5
= 38362 38363
imp 38364 89
all 38365
imp 38366 89
imp 38224 38367
imp 38359 38368
+ 1141 5
= 722 38370
imp 38371 89
all 38372
imp 38373 89
imp 108 38374
imp 28376 38375
all 38376
= 1361 112
imp 38378 89
all 38379
imp 38380 89
= 23678 135
imp 38382 89
all 38383
imp 38384 89
imp 108 38385
imp 38381 38386
all 38387
all 38388
spec 731 5 4386
spec 38389 519 38390
spec 38377 690 38391
spec 38369 690 38392
mp 37873 38393 4386
spec 92 690 4386
mp 38355 38394 38395
subst 38345 38346 33462 38351 38396
subst 38333 38334 28981 38340 38397
mp 38288 38329 38398
imp 32918 38310
imp 38359 38400
* 38131 690
s 38402
= 7 38403
imp 38404 89
all 38405
imp 38406 89
* 1 38403
+ 38408 5
= 739 38409
imp 38410 89
all 38411
imp 38412 89
imp 38413 89
imp 38407 38414
imp 38415 89
imp 8216 38416
imp 38081 38417
all 38418
spec 38419 5 4386
spec 38401 1 38420
mp 37873 38421 4386
mp 1212 38422 4386
mp 38283 38399 38423
intro 38424
= 25 690
imp 38426 89
all 38427
imp 38428 89
imp 26527 16351
imp 121 38430
spec 210 5 4386
spec 38431 519 38432
spec 32826 519 32827
mp 37949 38434 4386
mp 38429 38433 38435
mp 38268 38436 4386
mp 37873 38425 38437
mp 37966 4386 38438
intro 38439
s 38370
* 38441 127
s 38442
= 169 38443
imp 38444 89
all 38445
imp 38446 89
* 1 38443
+ 38448 17
= 364 38449
imp 38450 89
all 38451
imp 38452 89
imp 38453 89
imp 38447 38454
imp 38455 89
subst 18376 5 519 4386 18378
s 38029
* 38458 127
s 38459
= 7 38460
imp 38461 89
all 38462
imp 38463 89
* 1 38460
+ 38465 5
= 364 38466
imp 38467 89
all 38468
imp 38469 89
imp 38470 89
imp 38464 38471
imp 38472 89
* 3301 1141
s 38474
= 7 38475
imp 38476 89
all 38477
imp 38478 89
* 1 38475
+ 38480 5
= 1203 38481
imp 38482 89
all 38483
imp 38484 89
imp 38485 89
imp 38479 38486
imp 38487 89
= 1361 38475
imp 38489 89
all 38490
imp 38491 89
+ 38480 364
= 1203 38493
imp 38494 89
all 38495
imp 38496 89
imp 38497 89
imp 38492 38498
imp 38499 89
* 6882 1203
s 38501
= 1606 38502
imp 38503 89
all 38504
imp 38505 89
* 1 38502
+ 38507 512
= 1440 38508
imp 38509 89
all 38510
imp 38511 89
imp 38512 89
imp 38506 38513
imp 38514 89
= 7 38502
imp 38516 89
all 38517
imp 38518 89
+ 38507 5
= 1440 38520
imp 38521 89
all 38522
imp 38523 89
imp 38524 89
imp 38519 38525
imp 38526 89
imp 38527 28987
imp 38515 38528
* 7112 1440
s 38530
= 169 38531
imp 38532 89
all 38533
imp 38534 89
* 1 38531
+ 38536 17
= 2072 38537
imp 38538 89
all 38539
imp 38540 89
imp 38541 89
imp 38535 38542
imp 38543 89
= 7 38531
imp 38545 89
all 38546
imp 38547 89
+ 38536 5
= 2072 38549
imp 38550 89
all 38551
imp 38552 89
imp 38553 89
imp 38548 38554
imp 38555 89
imp 38556 104
imp 38544 38557
all 38558
= 169 38239
imp 38560 89
all 38561
imp 38562 89
+ 38244 17
= 2389 38564
imp 38565 89
all 38566
imp 38567 89
imp 38568 89
imp 38563 38569
imp 38570 89
imp 38252 104
imp 38571 38572
all 38573
all 38574
= 2867 462
imp 38576 89
all 38577
imp 38578 89
imp 38579 89
imp 460 38580
imp 38581 89
= 2867 617
imp 38583 89
all 38584
imp 38585 89
imp 38586 89
imp 616 38587
imp 38588 89
imp 38589 104
imp 38582 38590
all 38591
all 38592
all 38593
spec 630 1141 4386
spec 38594 739 38595
spec 38575 519 38596
spec 38559 127 38597
spec 38529 1 38598
mp 38500 38599 4386
* 6 1203
s 38601
= 169 38602
imp 38603 89
all 38604
imp 38605 89
* 1 38602
+ 38607 17
= 1440 38608
imp 38609 89
all 38610
imp 38611 89
imp 38612 89
imp 38606 38613
imp 38614 89
subst 38615 5 519 4386 4386
mp 38488 38600 38616
subst 38473 127 1 38617 4386
subst 38456 519 5 38457 38618
mp 37966 4386 38619
intro 38620
mp 38268 38440 38621
intro 38622
dne 38623
intro 38624
intro 38625
gen 38626
gen 38627
mp 37970 38266 38628
intro 38629
mp 37973 38182 38630
intro 38631
mp 38180 38181 38632
intro 38633
intro 38634
mp 38004 4386 4386
intro 38636
intro 38637
mp 38006 4386 38638
intro 38639
dne 38640
mp 38004 38635 38641
intro 38642
mp 37996 4386 4386
intro 38644
intro 38645
mp 38006 4386 38646
intro 38647
dne 38648
mp 37996 38643 38649
intro 38650
mp 38007 38651 4386
mp 38159 4386 38652
intro 38653
gen 38654
mp 38009 4386 38655
intro 38656
dne 38657
mp 38118 4386 38658
intro 38659
gen 38660
mp 38012 38077 38661
intro 38662
dne 38663
mp 37979 4386 38664
intro 38665
gen 38666
mp 37921 37938 38667
intro 38668
dne 38669
intro 38670
mp 1175 4386 4386
intro 38672
intro 38673
mp 1177 4386 38674
intro 38675
dne 38676
mp 1175 38671 38677
intro 38678
mp 1154 4386 4386
intro 38680
intro 38681
mp 1177 4386 38682
intro 38683
dne 38684
mp 1154 38679 38685
intro 38686
mp 1178 38687 4386
mp 37904 4386 38688
intro 38689
gen 38690
mp 1180 4386 38691
intro 38692
dne 38693
mp 37869 4386 38694
intro 38695
gen 38696
mp 1183 4386 38697
intro 38698
dne 38699
intro 38700
gen 38701
mp 37707 37838 38702
gen 38703
gen 38704
gen 38705
gen 38706
gen 38707
mp 1190 37689 38708
intro 38709
* 127 512
s 38711
+ 38712 1
= 38713 1101
imp 38714 89
all 38715
imp 38716 89
+ 1106 38711
= 17 38718
imp 38719 89
all 38720
imp 38721 89
imp 38722 89
imp 38717 38723
imp 38724 89
imp 38725 89
imp 1098 38726
imp 38727 89
imp 38728 89
imp 808 38729
imp 38730 89
imp 38731 89
all 38732
imp 38733 89
imp 38734 89
all 38735
imp 38736 89
imp 37949 18545
all 38738
all 38739
* 3749 5
s 38741
= 562 38742
imp 38743 89
all 38744
imp 38745 89
* 1 38742
+ 38747 127
= 17 38748
imp 38749 89
all 38750
imp 38751 89
imp 38752 89
imp 38746 38753
imp 38754 89
imp 38755 89
imp 38740 38756
imp 38757 89
imp 38758 89
imp 808 38759
imp 38760 89
imp 38761 89
all 38762
imp 38763 89
imp 38764 89
all 38765
imp 38766 89
= 665 38742
imp 38768 89
all 38769
imp 38770 89
+ 38747 112
= 17 38772
imp 38773 89
all 38774
imp 38775 89
imp 38776 89
imp 38771 38777
imp 38778 89
imp 38779 89
imp 38740 38780
imp 38781 89
imp 38782 89
imp 808 38783
imp 38784 89
imp 38785 89
all 38786
imp 38787 89
imp 38788 89
all 38789
imp 38790 89
imp 38791 104
imp 38767 38792
* 5 1141
s 38794
+ 38795 1
= 38796 818
imp 38797 89
all 38798
imp 38799 89
+ 823 38794
= 127 38801
imp 38802 89
all 38803
imp 38804 89
imp 38805 89
imp 38800 38806
imp 38807 89
imp 264 38808
imp 38088 38809
all 38810
all 38811
* 3792 5
s 38813
= 562 38814
imp 38815 89
all 38816
imp 38817 89
* 1 38814
+ 38819 127
= 17 38820
imp 38821 89
all 38822
imp 38823 89
imp 38824 89
imp 38818 38825
imp 38826 89
imp 38827 89
imp 38812 38828
imp 38829 89
imp 38830 89
imp 808 38831
imp 38832 89
imp 38833 89
all 38834
imp 38835 89
imp 38836 89
all 38837
imp 38838 89
= 665 38814
imp 38840 89
all 38841
imp 38842 89
+ 38819 112
= 17 38844
imp 38845 89
all 38846
imp 38847 89
imp 38848 89
imp 38843 38849
imp 38850 89
imp 38851 89
imp 38812 38852
imp 38853 89
imp 38854 89
imp 808 38855
imp 38856 89
imp 38857 89
all 38858
imp 38859 89
imp 38860 89
all 38861
imp 38862 89
imp 38863 104
imp 38839 38864
all 38865
* 5 1203
s 38867
+ 38868 1
= 38869 818
imp 38870 89
all 38871
imp 38872 89
+ 823 38867
= 127 38874
imp 38875 89
all 38876
imp 38877 89
imp 38878 89
imp 38873 38879
imp 38880 89
imp 264 38881
imp 919 38882
all 38883
all 38884
imp 38885 990
imp 38886 89
imp 38887 89
imp 808 38888
imp 38889 89
imp 38890 89
all 38891
imp 38892 89
imp 38893 89
all 38894
imp 38895 89
imp 38885 954
imp 38897 89
imp 38898 89
imp 808 38899
imp 38900 89
imp 38901 89
all 38902
imp 38903 89
imp 38904 89
all 38905
imp 38906 89
imp 38907 104
imp 38896 38908
all 38909
all 38910
spec 1006 112 4386
spec 38911 168 38912
spec 38866 1 38913
spec 38793 1127 38914
mp 1126 38915 4386
imp 37873 18545
all 38917
all 38918
* 864 5
s 38920
= 665 38921
imp 38922 89
all 38923
imp 38924 89
* 1 38921
+ 38926 112
= 17 38927
imp 38928 89
all 38929
imp 38930 89
imp 38931 89
imp 38925 38932
imp 38933 89
imp 38934 89
imp 38919 38935
imp 38936 89
imp 38937 89
imp 808 38938
imp 38939 89
imp 38940 89
all 38941
imp 38942 89
imp 38943 89
all 38944
imp 38945 89
= 18565 38742
imp 38947 89
all 38948
imp 38949 89
+ 38747 18563
= 17 38951
imp 38952 89
all 38953
imp 38954 89
imp 38955 89
imp 38950 38956
imp 38957 89
imp 38958 89
imp 38740 38959
imp 38960 89
imp 38961 89
imp 808 38962
imp 38963 89
imp 38964 89
all 38965
imp 38966 89
imp 38967 89
all 38968
imp 38969 89
imp 38946 38970
imp 683 38809
all 38972
all 38973
imp 38974 1011
imp 38975 89
imp 38976 89
imp 808 38977
imp 38978 89
imp 38979 89
all 38980
imp 38981 89
imp 38982 89
all 38983
imp 38984 89
imp 868 38809
all 38986
all 38987
* 112 690
s 38989
+ 38990 1
= 38991 890
imp 38992 89
all 38993
imp 38994 89
+ 895 38989
= 17 38996
imp 38997 89
all 38998
imp 38999 89
imp 39000 89
imp 38995 39001
imp 39002 89
imp 39003 89
imp 38988 39004
imp 39005 89
imp 39006 89
imp 808 39007
imp 39008 89
imp 39009 89
all 39010
imp 39011 89
imp 39012 89
all 39013
imp 39014 89
imp 38985 39015
all 39016
spec 1052 112 4386
spec 39017 17 39018
spec 38971 5 39019
mp 1001 39020 4386
mp 38737 38916 39021
intro 39022
intro 39023
gen 39024
gen 39025
gen 39026
gen 39027
mp 1134 38710 39028
intro 39029
mp 1090 39030 18607
intro 39031
= 51 801
imp 39033 89
all 39034
imp 39035 89
imp 39036 89
imp 799 39037
imp 39038 89
= 51 257
imp 39040 89
all 39041
imp 39042 89
imp 39043 89
imp 246 39044
imp 39045 89
* 5 127
s 39047
+ 39048 1
= 39049 818
imp 39050 89
all 39051
imp 39052 89
+ 823 39047
= 51 39054
imp 39055 89
all 39056
imp 39057 89
imp 39058 89
imp 39053 39059
imp 39060 89
imp 39046 39061
imp 812 39062
all 39063
all 39064
imp 39039 89
imp 39065 39066
imp 39067 89
imp 39068 89
imp 39039 39069
imp 39070 89
imp 39071 89
all 39072
imp 39073 89
spec 1082 51 4386
s 19157
= 793 39076
imp 39077 89
all 39078
imp 39079 89
* 1 39076
+ 39081 51
= 51 39082
imp 39083 89
all 39084
imp 39085 89
imp 39086 89
imp 39080 39087
imp 39088 89
* 168 51
s 39090
= 7 39091
imp 39092 89
all 39093
imp 39094 89
* 1 39091
+ 39096 5
= 51 39097
imp 39098 89
all 39099
imp 39100 89
imp 39101 89
imp 39095 39102
imp 39103 89
s 1127
+ 39105 1
* 816 51
s 39107
= 39106 39108
imp 39109 89
all 39110
imp 39111 89
* 1 39108
+ 39113 1127
= 51 39114
imp 39115 89
all 39116
imp 39117 89
imp 39118 89
imp 39112 39119
imp 39120 89
imp 39104 39121
imp 812 39122
all 39123
all 39124
imp 39089 89
imp 39125 39126
imp 39127 89
imp 39128 89
imp 39089 39129
imp 39130 89
spec 39072 51 4386
+ 792 0
= 39133 39076
spec 39078 0 4386
= 39133 1
= 1 39076
= 39076 1
= 39076 193
refl 39076
law 39140
subst 39139 19157 51 19162 39141
subst 39138 792 18882 18925 39142
subst 39137 39076 18882 39143 39141
= 39133 23593
refl 39133
law 39146
subst 39145 792 18882 18925 39147
subst 39136 18895 18882 18899 39148
subst 39136 18882 39076 39144 39149
mp 39134 39135 39150
intro 39151
mp 39080 4386 39152
* 0 39076
+ 39154 51
= 51 39155
spec 39084 0 4386
= 1 39155
= 39155 1
+ 0 51
spec 3 51 4386
= 39155 34179
= 39154 1
* 0 18882
spec 49 18882 4386
= 39154 48
refl 39154
law 39167
subst 39166 39076 18882 39143 39168
subst 39163 39164 0 39165 39169
refl 39155
law 39171
subst 39162 39154 0 39170 39172
subst 39159 39160 51 39161 39173
subst 39158 39155 51 39174 39172
mp 39156 39157 39175
intro 39176
mp 39086 39153 39177
intro 39178
mp 39089 4386 39179
mp 39125 4386 37831
mp 39089 39181 39179
intro 39182
mp 39128 39180 39183
intro 39184
mp 39131 39132 39185
intro 39186
mp 39074 39075 39187
intro 39188
gen 39189
mp 1085 39032 39190
intro 39191
* 364 519
s 39193
+ 39194 1
= 39195 38742
imp 39196 89
all 39197
imp 39198 89
+ 38747 39193
= 17 39200
imp 39201 89
all 39202
imp 39203 89
imp 39204 89
imp 39199 39205
imp 39206 89
imp 39207 89
imp 38740 39208
imp 39209 89
imp 39210 89
imp 808 39211
imp 39212 89
imp 39213 89
all 39214
imp 39215 89
imp 39216 89
all 39217
imp 39218 89
imp 37949 9980
all 39220
all 39221
imp 39222 89
imp 39207 39223
imp 39224 89
imp 39225 89
all 39226
imp 39227 89
imp 39228 89
all 39229
imp 38088 6730
all 39231
all 39232
imp 39233 89
imp 38851 39234
imp 39235 89
imp 39236 89
all 39237
imp 39238 89
imp 39239 89
all 39240
imp 39241 89
* 17 127
spec 713 222 36371
spec 39242 39243 39244
* 512 690
s 39246
+ 39247 1
= 39248 38814
imp 39249 89
all 39250
imp 39251 89
+ 38819 39246
= 17 39253
imp 39254 89
all 39255
imp 39256 89
imp 39257 89
imp 39252 39258
imp 39259 89
imp 39260 89
imp 38812 39261
imp 39262 89
imp 39263 89
imp 808 39264
imp 39265 89
imp 39266 89
all 39267
imp 39268 89
imp 39269 89
all 39270
imp 39271 89
imp 38129 38882
all 39273
all 39274
* 519 739
s 39276
+ 39277 1
* 6681 5
s 39279
= 39278 39280
imp 39281 89
all 39282
imp 39283 89
* 1 39280
+ 39285 39276
= 17 39286
imp 39287 89
all 39288
imp 39289 89
imp 39290 89
imp 39284 39291
imp 39292 89
imp 39293 89
imp 39275 39294
imp 39295 89
imp 39296 89
imp 808 39297
imp 39298 89
imp 39299 89
all 39300
imp 39301 89
imp 39302 89
all 39303
imp 39304 89
= 112 801
imp 39306 89
all 39307
imp 39308 89
imp 39309 89
imp 799 39310
imp 39311 89
= 364 38801
imp 39313 89
all 39314
imp 39315 89
imp 39316 89
imp 38800 39317
imp 39318 89
imp 36676 39319
imp 38088 39320
all 39321
all 39322
= 112 39253
imp 39324 89
all 39325
imp 39326 89
imp 39327 89
imp 39252 39328
imp 39329 89
imp 39330 89
imp 39323 39331
imp 39332 89
imp 39333 89
imp 39312 39334
imp 39335 89
imp 39336 89
all 39337
imp 39338 89
spec 39303 5 4386
spec 39337 1 4386
s 21035
= 793 39342
imp 39343 89
all 39344
imp 39345 89
* 1 39342
+ 39347 51
= 127 39348
imp 39349 89
all 39350
imp 39351 89
imp 39352 89
imp 39346 39353
imp 39354 89
= 216 864
imp 39356 89
all 39357
imp 39358 89
s 33325
= 7 39360
imp 39361 89
all 39362
imp 39363 89
* 1 39360
+ 39365 5
= 364 39366
imp 39367 89
all 39368
imp 39369 89
imp 39370 89
imp 39364 39371
imp 39372 89
s 20155
= 7 39374
imp 39375 89
all 39376
imp 39377 89
* 1 39374
+ 39379 5
= 112 39380
imp 39381 89
all 39382
imp 39383 89
imp 39384 89
imp 39378 39385
imp 39386 89
imp 39373 39387
imp 8655 39388
spec 39221 0 4386
spec 39389 51 39390
spec 220 364 4386
mp 39359 39391 39392
mp 39355 39393 4386
mp 808 4386 39394
* 816 364
s 39396
= 18532 39397
imp 39398 89
all 39399
imp 39400 89
* 1 39397
+ 39402 18530
= 512 39403
imp 39404 89
all 39405
imp 39406 89
imp 39407 89
imp 39401 39408
imp 39409 89
+ 816 1
= 39411 3301
imp 39412 89
all 39413
imp 39414 89
= 4445 6882
imp 39416 89
all 39417
imp 39418 89
* 4444 512
s 39420
= 7 39421
imp 39422 89
all 39423
imp 39424 89
* 1 39421
+ 39426 5
= 519 39427
imp 39428 89
all 39429
imp 39430 89
imp 39431 89
imp 39425 39432
imp 39433 89
* 4444 127
s 39435
= 7 39436
imp 39437 89
all 39438
imp 39439 89
* 1 39436
+ 39441 5
= 364 39442
imp 39443 89
all 39444
imp 39445 89
imp 39446 89
imp 39440 39447
imp 39448 89
imp 39434 39449
imp 39419 39450
* 1 690
imp 38129 10885
all 39453
spec 39454 6 4386
spec 39451 39452 39455
= 4445 6
imp 39457 89
all 39458
imp 39459 89
imp 16351 39460
spec 175 6 4386
spec 39461 519 39462
mp 37873 39463 4386
mp 39415 39456 39464
= 38796 39421
imp 39466 89
all 39467
imp 39468 89
+ 39426 38794
= 519 39470
imp 39471 89
all 39472
imp 39473 89
imp 39474 89
imp 39469 39475
imp 39476 89
imp 36734 39477
imp 38359 39478
* 816 519
s 39480
= 38869 39481
imp 39482 89
all 39483
imp 39484 89
* 1 39481
+ 39486 38867
= 690 39487
imp 39488 89
all 39489
imp 39490 89
imp 39491 89
imp 39485 39492
imp 39493 89
imp 699 39494
imp 38081 39495
all 39496
spec 39497 5 4386
spec 39479 1 39498
mp 37873 39499 4386
all 39454
= 169 7213
imp 39502 89
all 39503
imp 39504 89
imp 39505 749
all 39506
all 39507
= 665 6882
imp 39509 89
all 39510
imp 39511 89
imp 624 36734
imp 39512 39513
imp 39508 39514
= 169 7411
imp 39516 89
all 39517
imp 39518 89
imp 39519 3114
all 39520
all 39521
imp 2735 699
imp 38129 39523
imp 39522 39524
all 39525
imp 511 1213
all 39527
all 39528
imp 528 748
imp 756 39530
imp 39529 39531
all 39532
all 39533
= 1141 521
imp 39535 89
all 39536
imp 39537 89
imp 39538 89
imp 518 39539
imp 39540 89
imp 1449 39541
imp 511 39542
all 39543
all 39544
= 690 643
imp 39546 89
all 39547
imp 39548 89
imp 39549 89
imp 641 39550
imp 39551 89
imp 39552 1150
imp 756 39553
imp 39545 39554
all 39555
all 39556
all 39557
imp 511 13693
all 39559
all 39560
imp 763 1212
imp 756 39562
imp 39561 39563
all 39564
all 39565
all 39566
all 39567
= 2389 741
imp 39569 89
all 39570
imp 39571 89
imp 39572 89
imp 738 39573
imp 39574 89
imp 39575 528
imp 511 39576
all 39577
all 39578
= 1440 521
imp 39580 89
all 39581
imp 39582 89
imp 39583 89
imp 518 39584
imp 39585 89
imp 763 39586
imp 756 39587
imp 39579 39588
all 39589
all 39590
all 39591
all 39592
all 39593
spec 772 364 4386
spec 39594 127 39595
spec 39568 112 39596
spec 39558 17 39597
spec 39534 1091 39598
spec 39526 5 39599
spec 39515 1 39600
mp 39501 39601 4386
mp 37949 39602 4386
mp 264 39603 4386
mp 2735 39500 39604
mp 39410 39465 39605
intro 39606
mp 37873 39607 38437
mp 18544 4386 39608
intro 39609
* 17 1141
s 39611
+ 39612 1
s 6
* 39614 127
s 39615
= 39613 39616
imp 39617 89
all 39618
imp 39619 89
* 1 39616
+ 39621 39611
= 364 39622
imp 39623 89
all 39624
imp 39625 89
imp 39626 89
imp 39620 39627
imp 39628 89
* 6883 127
s 39630
= 38796 39631
imp 39632 89
all 39633
imp 39634 89
* 1 39631
+ 39636 38794
= 364 39637
imp 39638 89
all 39639
imp 39640 89
imp 39641 89
imp 39635 39642
imp 39643 89
* 3301 112
s 39645
= 7 39646
imp 39647 89
all 39648
imp 39649 89
* 1 39646
+ 39651 5
= 127 39652
imp 39653 89
all 39654
imp 39655 89
imp 39656 89
imp 39650 39657
imp 39658 89
= 2065 39646
imp 39660 89
all 39661
imp 39662 89
+ 39651 519
= 127 39664
imp 39665 89
all 39666
imp 39667 89
imp 39668 89
imp 39663 39669
imp 39670 89
* 6882 127
s 39672
= 4086 39673
imp 39674 89
all 39675
imp 39676 89
* 1 39673
+ 39678 690
= 364 39679
imp 39680 89
all 39681
imp 39682 89
imp 39683 89
imp 39677 39684
imp 39685 89
= 7 39673
imp 39687 89
all 39688
imp 39689 89
+ 39678 5
= 364 39691
imp 39692 89
all 39693
imp 39694 89
imp 39695 89
imp 39690 39696
imp 39697 89
= 519 1
imp 39698 39699
imp 39686 39700
* 7112 364
s 39702
= 169 39703
imp 39704 89
all 39705
imp 39706 89
* 1 39703
+ 39708 17
= 512 39709
imp 39710 89
all 39711
imp 39712 89
imp 39713 89
imp 39707 39714
imp 39715 89
= 7 39703
imp 39717 89
all 39718
imp 39719 89
+ 39708 5
= 512 39721
imp 39722 89
all 39723
imp 39724 89
imp 39725 89
imp 39720 39726
imp 39727 89
imp 39728 104
imp 39716 39729
all 39730
= 169 36721
imp 39732 89
all 39733
imp 39734 89
+ 36726 17
= 519 39736
imp 39737 89
all 39738
imp 39739 89
imp 39740 89
imp 39735 39741
imp 39742 89
imp 36734 104
imp 39743 39744
all 39745
all 39746
= 690 462
imp 39748 89
all 39749
imp 39750 89
imp 39751 89
imp 460 39752
imp 39753 89
= 690 617
imp 39755 89
all 39756
imp 39757 89
imp 39758 89
imp 616 39759
imp 39760 89
imp 39761 104
imp 39754 39762
all 39763
all 39764
all 39765
spec 630 112 4386
spec 39766 17 39767
spec 39747 519 39768
spec 39731 512 39769
spec 39701 1 39770
* 3301 364
s 39772
= 2065 39773
imp 39774 89
all 39775
imp 39776 89
* 1 39773
+ 39778 519
= 512 39779
imp 39780 89
all 39781
imp 39782 89
imp 39783 89
imp 39777 39784
imp 39785 89
* 6882 512
s 39787
= 7 39788
imp 39789 89
all 39790
imp 39791 89
* 1 39788
+ 39793 5
= 519 39794
imp 39795 89
all 39796
imp 39797 89
imp 39798 89
imp 39792 39799
imp 39800 89
imp 39801 39698
imp 11566 39802
spec 39454 519 4386
spec 39803 512 39804
mp 11562 39805 11587
mp 39786 39806 4386
mp 39671 39771 39807
= 169 425
imp 39809 89
all 39810
imp 39811 89
* 1 425
+ 39813 17
= 364 39814
imp 39815 89
all 39816
imp 39817 89
imp 39818 89
imp 39812 39819
imp 39820 89
subst 39821 5 519 4386 4386
mp 39659 39808 39822
subst 39644 512 1 39823 4386
subst 39629 519 5 38457 39824
mp 18544 4386 39825
intro 39826
mp 38268 39610 39827
intro 39828
dne 39829
intro 39830
intro 39831
gen 39832
gen 39833
mp 38740 4386 39834
mp 39207 39835 4386
intro 39836
mp 39210 39395 39837
intro 39838
mp 39213 39341 39839
intro 39840
mp 39339 39340 39841
intro 39842
intro 39843
mp 39222 4386 4386
intro 39845
intro 39846
mp 39224 4386 39847
intro 39848
dne 39849
mp 39222 39844 39850
intro 39851
mp 39207 4386 4386
intro 39853
intro 39854
mp 39224 4386 39855
intro 39856
dne 39857
mp 39207 39852 39858
intro 39859
mp 39225 39860 4386
mp 39305 4386 39861
intro 39862
gen 39863
mp 39227 4386 39864
intro 39865
dne 39866
mp 39272 4386 39867
intro 39868
gen 39869
mp 39230 39245 39870
intro 39871
dne 39872
intro 39873
mp 679 4386 4386
intro 39875
intro 39876
mp 1012 4386 39877
intro 39878
dne 39879
mp 679 39874 39880
intro 39881
mp 1010 4386 4386
intro 39883
intro 39884
mp 1012 4386 39885
intro 39886
dne 39887
mp 1010 39882 39888
intro 39889
mp 1013 4386 4386
intro 39891
intro 39892
mp 1015 4386 39893
intro 39894
dne 39895
mp 1013 39890 39896
intro 39897
mp 808 4386 4386
intro 39899
intro 39900
mp 1015 4386 39901
intro 39902
dne 39903
mp 808 39898 39904
intro 39905
mp 1016 39906 4386
mp 39219 4386 39907
intro 39908
gen 39909
mp 1018 4386 39910
intro 39911
dne 39912
mp 38737 4386 39913
intro 39914
gen 39915
mp 1021 4386 39916
intro 39917
dne 39918
intro 39919
gen 39920
gen 39921
gen 39922
mp 1053 39192 39923
intro 39924
= 562 1101
imp 39926 89
all 39927
imp 39928 89
+ 1106 127
= 17 39930
imp 39931 89
all 39932
imp 39933 89
imp 39934 89
imp 39929 39935
imp 39936 89
imp 39937 89
imp 1098 39938
imp 39939 89
imp 39940 89
imp 808 39941
imp 39942 89
imp 39943 89
all 39944
imp 39945 89
imp 39946 89
all 39947
imp 39948 89
imp 1126 104
imp 39949 39950
all 39951
all 39952
imp 1005 39953
all 39954
imp 812 884
all 39956
all 39957
= 562 795
imp 39959 89
all 39960
imp 39961 89
+ 800 127
= 17 39963
imp 39964 89
all 39965
imp 39966 89
imp 39967 89
imp 39962 39968
imp 39969 89
imp 39970 89
imp 39958 39971
imp 39972 89
imp 39973 89
imp 808 39974
imp 39975 89
imp 39976 89
all 39977
imp 39978 89
imp 39979 89
all 39980
imp 39981 89
imp 39958 848
imp 39983 89
imp 39984 89
imp 808 39985
imp 39986 89
imp 39987 89
all 39988
imp 39989 89
imp 39990 89
all 39991
imp 39992 89
imp 39993 104
imp 39982 39994
all 39995
all 39996
ind 1005
imp 812 935
all 39999
all 40000
imp 40001 848
imp 40002 89
imp 40003 89
imp 808 40004
imp 40005 89
imp 40006 89
all 40007
imp 40008 89
imp 40009 89
all 40010
imp 40011 89
imp 40012 860
spec 862 17 4386
spec 40013 1 40014
mp 39993 40015 4386
subst 17915 1 51 40016 17935
spec 40013 5 40014
mp 39982 40018 4386
subst 17914 51 1 40017 40019
intro 40020
intro 40021
gen 40022
gen 40023
mp 39997 39998 40024
= 17 35190
imp 40026 89
imp 38946 40027
imp 40028 89
imp 40029 89
all 40030
imp 37942 38809
all 40032
all 40033
* 1091 5
s 40035
= 665 40036
imp 40037 89
all 40038
imp 40039 89
* 1 40036
+ 40041 112
= 17 40042
imp 40043 89
all 40044
imp 40045 89
imp 40046 89
imp 40040 40047
imp 40048 89
imp 40049 89
imp 40034 40050
imp 40051 89
imp 40052 89
imp 808 40053
imp 40054 89
imp 40055 89
all 40056
imp 40057 89
imp 40058 89
all 40059
imp 40060 89
= 5 33525
imp 40062 89
imp 40061 40063
imp 40064 89
imp 40065 89
all 40066
imp 40067 89
imp 38791 40068
imp 38988 904
imp 40070 89
imp 40071 89
imp 808 40072
imp 40073 89
imp 40074 89
all 40075
imp 40076 89
imp 40077 89
all 40078
imp 40079 89
= 5 35229
imp 40081 89
imp 38907 40082
imp 40083 89
imp 40084 89
all 40085
imp 40086 89
imp 40080 40087
all 40088
spec 976 112 4386
spec 40089 17 40090
spec 40069 5 40091
mp 39949 40092 4386
= 17 33525
imp 40094 89
imp 40061 40095
imp 40096 89
imp 40097 89
all 40098
imp 38081 38882
all 40100
all 40101
* 3301 5
s 40103
= 665 40104
imp 40105 89
all 40106
imp 40107 89
* 1 40104
+ 40109 112
= 17 40110
imp 40111 89
all 40112
imp 40113 89
imp 40114 89
imp 40108 40115
imp 40116 89
imp 40117 89
imp 40102 40118
imp 40119 89
imp 40120 89
imp 808 40121
imp 40122 89
imp 40123 89
all 40124
imp 40125 89
imp 40126 89
all 40127
imp 40128 89
imp 40129 40082
imp 40130 89
imp 40131 89
all 40132
imp 40133 89
imp 38863 40134
imp 868 38882
all 40136
all 40137
imp 40138 904
imp 40139 89
imp 40140 89
imp 808 40141
imp 40142 89
imp 40143 89
all 40144
imp 40145 89
imp 40146 89
all 40147
imp 40148 89
* 5 1440
s 40150
+ 40151 1
= 40152 818
imp 40153 89
all 40154
imp 40155 89
+ 823 40150
= 127 40157
imp 40158 89
all 40159
imp 40160 89
imp 40161 89
imp 40156 40162
imp 40163 89
imp 264 40164
imp 919 40165
all 40166
all 40167
imp 40168 954
imp 40169 89
imp 40170 89
imp 808 40171
imp 40172 89
imp 40173 89
all 40174
imp 40175 89
imp 40176 89
all 40177
imp 40178 89
= 5 33576
imp 40180 89
imp 40179 40181
imp 40182 89
imp 40183 89
all 40184
imp 40185 89
imp 40149 40186
all 40187
spec 976 127 4386
spec 40188 112 40189
spec 40135 5 40190
mp 38767 40191 4386
* 17 512
= 40193 1
mp 40094 4386 4386
intro 40195
intro 40196
mp 40096 4386 40197
intro 40198
dne 40199
subst 19858 17 33525 40200 19860
= 40193 35229
= 562 40036
imp 40203 89
all 40204
imp 40205 89
+ 40041 127
= 17 40207
imp 40208 89
all 40209
imp 40210 89
imp 40211 89
imp 40206 40212
imp 40213 89
imp 40214 89
imp 40034 40215
imp 40216 89
imp 40217 89
imp 808 40218
imp 40219 89
imp 40220 89
all 40221
imp 40222 89
imp 40223 89
all 40224
imp 40225 89
= 1361 40104
imp 40227 89
all 40228
imp 40229 89
+ 40109 364
= 17 40231
imp 40232 89
all 40233
imp 40234 89
imp 40235 89
imp 40230 40236
imp 40237 89
imp 40238 89
imp 40102 40239
imp 40240 89
imp 40241 89
imp 808 40242
imp 40243 89
imp 40244 89
all 40245
imp 40246 89
imp 40247 89
all 40248
imp 40249 89
imp 40129 17914
imp 40250 40251
imp 38122 40165
all 40253
all 40254
* 6882 5
s 40256
= 562 40257
imp 40258 89
all 40259
imp 40260 89
* 1 40257
+ 40262 127
= 17 40263
imp 40264 89
all 40265
imp 40266 89
imp 40267 89
imp 40261 40268
imp 40269 89
imp 40270 89
imp 40255 40271
imp 40272 89
imp 40273 89
imp 808 40274
imp 40275 89
imp 40276 89
all 40277
imp 40278 89
imp 40279 89
all 40280
imp 40281 89
= 665 40257
imp 40283 89
all 40284
imp 40285 89
+ 40262 112
= 17 40287
imp 40288 89
all 40289
imp 40290 89
imp 40291 89
imp 40286 40292
imp 40293 89
imp 40294 89
imp 40255 40295
imp 40296 89
imp 40297 89
imp 808 40298
imp 40299 89
imp 40300 89
all 40301
imp 40302 89
imp 40303 89
all 40304
imp 40305 89
imp 40306 104
imp 40282 40307
all 40308
spec 40309 5 4386
spec 40252 1 40310
= 112 1054
imp 40312 89
imp 40226 40313
mp 40226 4386 4386
intro 40315
intro 40316
mp 40314 4386 40317
intro 40318
dne 40319
mp 40226 40311 40320
mp 40061 4386 4386
intro 40322
intro 40323
mp 40096 4386 40324
intro 40325
dne 40326
mp 40061 40321 40327
refl 1054
law 40329
subst 40202 5 1 40328 40330
subst 40194 33525 17 40201 40331
mp 40312 4386 4386
intro 40333
intro 40334
mp 40314 4386 40335
intro 40336
dne 40337
subst 18303 1054 17 40332 40338
mp 18237 4386 40339
intro 40340
gen 40341
mp 40099 40192 40342
intro 40343
dne 40344
mp 37 4386 40345
intro 40346
gen 40347
mp 40031 40093 40348
intro 40349
dne 40350
intro 40351
intro 40352
gen 40353
gen 40354
intro 40355
gen 40356
mp 39955 40025 40357
gen 40358
mp 1007 39925 40359
intro 40360
imp 40031 89
= 112 33525
imp 40363 89
imp 40061 40364
imp 40365 89
imp 40366 89
all 40367
imp 40368 89
* 563 17
s 40370
= 7 40371
imp 40372 89
all 40373
imp 40374 89
* 1 40371
+ 40376 5
= 112 40377
imp 40378 89
all 40379
imp 40380 89
imp 40381 89
imp 40375 40382
imp 40383 89
imp 40384 89
all 40385
imp 36676 89
all 40387
imp 40388 89
all 40389
spec 274 5 4386
spec 40390 1 40391
spec 272 112 40392
= 127 35229
imp 40394 89
imp 40129 40395
imp 40396 89
imp 40397 89
all 40398
imp 40399 89
spec 40398 1 4386
= 127 801
imp 40402 89
all 40403
imp 40404 89
imp 40405 89
imp 799 40406
imp 40407 89
= 512 257
imp 40409 89
all 40410
imp 40411 89
imp 40412 89
imp 246 40413
imp 40414 89
= 512 18537
imp 40416 89
all 40417
imp 40418 89
imp 40419 89
imp 18536 40420
imp 40421 89
imp 40415 40422
imp 37873 40423
all 40424
all 40425
= 169 38921
imp 40427 89
all 40428
imp 40429 89
+ 38926 17
= 127 40431
imp 40432 89
all 40433
imp 40434 89
imp 40435 89
imp 40430 40436
imp 40437 89
imp 40438 89
imp 40426 40439
imp 40440 89
imp 40441 89
imp 40408 40442
imp 40443 89
imp 40444 89
all 40445
imp 40446 89
spec 40059 17 4386
= 793 39374
imp 40449 89
all 40450
imp 40451 89
+ 39379 51
= 112 40453
imp 40454 89
all 40455
imp 40456 89
imp 40457 89
imp 40452 40458
imp 40459 89
* 816 127
s 40461
= 922 40462
imp 40463 89
all 40464
imp 40465 89
* 1 40462
+ 40467 920
= 364 40468
imp 40469 89
all 40470
imp 40471 89
imp 40472 89
imp 40466 40473
imp 40474 89
imp 763 40475
imp 919 40476
all 40477
all 40478
imp 40479 40385
imp 40480 89
imp 40481 89
imp 40460 40482
imp 40483 89
spec 40445 5 4386
mp 40460 4386 4386
= 665 3301
imp 40487 89
all 40488
imp 40489 89
= 7 384
imp 40491 89
all 40492
imp 40493 89
* 1 384
+ 40495 5
= 512 40496
imp 40497 89
all 40498
imp 40499 89
imp 40500 89
imp 40494 40501
imp 40502 89
* 4444 364
s 40504
= 18532 40505
imp 40506 89
all 40507
imp 40508 89
* 1 40505
+ 40510 18530
= 512 40511
imp 40512 89
all 40513
imp 40514 89
imp 40515 89
imp 40509 40516
imp 40517 89
imp 40503 40518
imp 40490 40519
* 816 512
s 40521
= 38796 40522
imp 40523 89
all 40524
imp 40525 89
* 1 40522
+ 40527 38794
= 519 40528
imp 40529 89
all 40530
imp 40531 89
imp 40532 89
imp 40526 40533
imp 40534 89
imp 528 40535
imp 38088 40536
all 40537
spec 40538 5 4386
spec 40520 1 40539
= 24880 1091
imp 40541 89
all 40542
imp 40543 89
imp 32294 16351
imp 21732 40545
spec 36761 512 36762
spec 40546 864 40547
mp 919 40548 4386
spec 102 512 4386
mp 40544 40549 40550
mp 1095 40540 40551
mp 763 40552 4386
intro 40553
intro 40554
gen 40555
gen 40556
mp 40479 4386 40557
mp 40384 40558 4386
intro 40559
mp 40481 40486 40560
intro 40561
mp 40484 40485 40562
intro 40563
mp 40447 40448 40564
intro 40565
mp 40061 4386 40566
* 1099 17
s 40568
= 815 40569
imp 40570 89
all 40571
imp 40572 89
* 1 40569
+ 40574 813
= 112 40575
imp 40576 89
all 40577
imp 40578 89
imp 40579 89
imp 40573 40580
imp 40581 89
= 562 40569
imp 40583 89
all 40584
imp 40585 89
+ 40574 127
= 112 40587
imp 40588 89
all 40589
imp 40590 89
imp 40591 89
imp 40586 40592
imp 40593 89
* 3749 112
s 40595
= 1361 40596
imp 40597 89
all 40598
imp 40599 89
* 1 40596
+ 40601 364
= 127 40602
imp 40603 89
all 40604
imp 40605 89
imp 40606 89
imp 40600 40607
imp 40608 89
= 7 40596
imp 40610 89
all 40611
imp 40612 89
+ 40601 5
= 127 40614
imp 40615 89
all 40616
imp 40617 89
imp 40618 89
imp 40613 40619
imp 40620 89
imp 40621 18303
imp 40609 40622
* 3792 127
s 40624
= 169 40625
imp 40626 89
all 40627
imp 40628 89
* 1 40625
+ 40630 17
= 364 40631
imp 40632 89
all 40633
imp 40634 89
imp 40635 89
imp 40629 40636
imp 40637 89
= 7 40625
imp 40639 89
all 40640
imp 40641 89
+ 40630 5
= 364 40643
imp 40644 89
all 40645
imp 40646 89
imp 40647 89
imp 40642 40648
imp 40649 89
imp 40650 104
imp 40638 40651
all 40652
= 169 384
imp 40654 89
all 40655
imp 40656 89
+ 40495 17
= 512 40658
imp 40659 89
all 40660
imp 40661 89
imp 40662 89
imp 40657 40663
imp 40664 89
imp 40503 104
imp 40665 40666
all 40667
all 40668
= 519 462
imp 40670 89
all 40671
imp 40672 89
imp 40673 89
imp 460 40674
imp 40675 89
= 519 617
imp 40677 89
all 40678
imp 40679 89
imp 40680 89
imp 616 40681
imp 40682 89
imp 40683 104
imp 40676 40684
all 40685
all 40686
all 40687
spec 630 17 4386
spec 40688 5 40689
spec 40669 561 40690
spec 40653 112 40691
spec 40623 33525 40692
mp 40594 40693 4386
* 864 112
s 40695
= 7 40696
imp 40697 89
all 40698
imp 40699 89
* 1 40696
+ 40701 5
= 127 40702
imp 40703 89
all 40704
imp 40705 89
imp 40706 89
imp 40700 40707
imp 40708 89
= 871 40596
imp 40710 89
all 40711
imp 40712 89
+ 40601 869
= 127 40714
imp 40715 89
all 40716
imp 40717 89
imp 40718 89
imp 40713 40719
imp 40720 89
imp 40709 40721
imp 9032 40722
imp 1095 40476
all 40724
spec 40725 127 4386
spec 40723 1 40726
mp 8916 40727 12410
mp 40384 40728 4386
mp 40582 40694 40729
mp 40363 40567 40730
intro 40731
mp 40366 40401 40732
intro 40733
mp 40400 4386 40734
intro 40735
gen 40736
mp 40386 40393 40737
intro 40738
dne 40739
intro 40740
mp 903 4386 4386
intro 40742
intro 40743
mp 905 4386 40744
intro 40745
dne 40746
mp 903 40741 40747
intro 40748
mp 887 4386 4386
intro 40750
intro 40751
mp 905 4386 40752
intro 40753
dne 40754
mp 887 40749 40755
intro 40756
mp 906 4386 4386
intro 40758
intro 40759
mp 908 4386 40760
intro 40761
dne 40762
mp 906 40757 40763
intro 40764
mp 908 4386 39901
intro 40766
dne 40767
mp 808 40765 40768
intro 40769
mp 909 40770 4386
mp 40369 4386 40771
intro 40772
gen 40773
mp 911 4386 40774
intro 40775
dne 40776
mp 40362 4386 40777
intro 40778
gen 40779
mp 914 4386 40780
intro 40781
dne 40782
intro 40783
gen 40784
gen 40785
gen 40786
mp 977 40361 40787
intro 40788
= 5 51
= 17 51
= 562 39374
imp 40792 89
all 40793
imp 40794 89
+ 39379 127
= 112 40796
imp 40797 89
all 40798
imp 40799 89
imp 40800 89
imp 40795 40801
imp 40802 89
imp 39387 1707
imp 40803 40804
= 169 39342
imp 40806 89
all 40807
imp 40808 89
+ 39347 17
= 127 40810
imp 40811 89
all 40812
imp 40813 89
imp 40814 89
imp 40809 40815
imp 40816 89
= 7 39342
imp 40818 89
all 40819
imp 40820 89
+ 39347 5
= 127 40822
imp 40823 89
all 40824
imp 40825 89
imp 40826 89
imp 40821 40827
imp 40828 89
imp 40829 104
imp 40817 40830
all 40831
= 512 462
imp 40833 89
all 40834
imp 40835 89
imp 40836 89
imp 460 40837
imp 40838 89
= 512 617
imp 40840 89
all 40841
imp 40842 89
imp 40843 89
imp 616 40844
imp 40845 89
imp 40846 104
imp 40839 40847
all 40848
all 40849
all 40850
spec 630 5 4386
spec 40851 1 40852
spec 628 0 40853
spec 40832 17 40854
spec 40805 51 40855
mp 847 40856 4386
mp 808 40857 4386
intro 40858
mp 847 4386 4386
intro 40860
intro 40861
mp 849 4386 40862
intro 40863
dne 40864
mp 847 40859 40865
intro 40866
mp 835 4386 4386
intro 40868
intro 40869
mp 849 4386 40870
intro 40871
dne 40872
mp 835 40867 40873
intro 40874
mp 850 4386 4386
intro 40876
intro 40877
mp 852 4386 40878
intro 40879
dne 40880
mp 850 40875 40881
intro 40882
mp 852 4386 39901
intro 40884
dne 40885
mp 808 40883 40886
intro 40887
mp 853 40888 4386
mp 40791 4386 40889
intro 40890
gen 40891
mp 855 4386 40892
intro 40893
dne 40894
mp 40790 4386 40895
intro 40896
gen 40897
mp 858 4386 40898
intro 40899
dne 40900
intro 40901
gen 40902
gen 40903
mp 863 40789 40904
intro 40905
+ 222 5
+ 40907 1
= 40908 18
imp 40909 89
all 40910
imp 40911 89
+ 561 5
+ 40913 1
= 40914 135
imp 40915 89
all 40916
imp 40917 89
imp 40918 720
+ 563 5
+ 40920 1
= 40921 18
imp 40922 89
all 40923
imp 40924 89
imp 40925 21583
all 40926
spec 166 168 4386
spec 40927 5 40928
spec 40919 1 40929
= 40908 778
imp 40931 89
all 40932
imp 40933 89
+ 561 17
+ 40935 1
= 40936 721
imp 40937 89
all 40938
imp 40939 89
= 40936 5
imp 40941 89
all 40942
imp 40943 89
imp 23611 40944
imp 40940 40945
+ 563 112
+ 40947 1
= 40948 17
imp 40949 89
all 40950
imp 40951 89
= 40948 5
imp 40953 89
all 40954
imp 40955 89
imp 108 40956
imp 40952 40957
all 40958
s 25
spec 125 169 4386
spec 40959 40960 40961
spec 40946 8 40962
= 169 40960
= 40907 1
imp 40965 40944
spec 110 169 4386
spec 40966 40960 40967
= 665 23703
spec 11 17 4386
spec 40969 1 40970
mp 40964 40968 40971
mp 40934 40963 40972
mp 783 40973 4386
mp 40912 40930 40974
intro 40975
gen 40976
gen 40977
gen 40978
mp 791 40906 40979
intro 40980
imp 204 89
spec 559 1 4386
spec 558 5 40983
mp 40982 40984 4386
mp 186 4386 40985
intro 40986
dne 40987
intro 40988
gen 40989
gen 40990
mp 777 40981 40991
intro 40992
imp 38201 89
all 40994
imp 748 89
all 40996
imp 40997 89
= 1141 257
imp 40999 89
all 41000
imp 41001 89
imp 41002 89
imp 246 41003
imp 41004 89
imp 41005 89
all 41006
imp 41007 89
all 41008
spec 274 512 4386
spec 41009 364 41010
spec 40998 5 41011
= 169 38188
imp 41013 89
all 41014
imp 41015 89
+ 38193 17
= 690 41017
imp 41018 89
all 41019
imp 41020 89
imp 41021 89
imp 41016 41022
imp 41023 89
* 561 690
s 41025
= 7 41026
imp 41027 89
all 41028
imp 41029 89
* 1 41026
+ 41031 5
= 739 41032
imp 41033 89
all 41034
imp 41035 89
imp 41036 89
imp 41030 41037
imp 41038 89
= 169 37906
imp 41040 89
all 41041
imp 41042 89
+ 37911 17
= 519 41044
imp 41045 89
all 41046
imp 41047 89
imp 41048 89
imp 41043 41049
imp 41050 89
imp 37919 104
imp 41051 41052
* 563 519
s 41054
= 169 41055
imp 41056 89
all 41057
imp 41058 89
* 1 41055
+ 41060 17
= 690 41061
imp 41062 89
all 41063
imp 41064 89
imp 41065 89
imp 41059 41066
imp 41067 89
= 7 41055
imp 41069 89
all 41070
imp 41071 89
+ 41060 5
= 690 41073
imp 41074 89
all 41075
imp 41076 89
imp 41077 89
imp 41072 41078
imp 41079 89
imp 41080 104
imp 41068 41081
all 41082
= 169 36783
imp 41084 89
all 41085
imp 41086 89
+ 36788 17
= 739 41088
imp 41089 89
all 41090
imp 41091 89
imp 41092 89
imp 41087 41093
imp 41094 89
imp 36796 104
imp 41095 41096
all 41097
all 41098
= 1141 462
imp 41100 89
all 41101
imp 41102 89
imp 41103 89
imp 460 41104
imp 41105 89
= 1141 617
imp 41107 89
all 41108
imp 41109 89
imp 41110 89
imp 616 41111
imp 41112 89
imp 41113 104
imp 41106 41114
all 41115
all 41116
all 41117
spec 630 364 4386
spec 41118 127 41119
spec 41099 17 41120
spec 41083 1 41121
spec 41053 5 41122
imp 41039 37919
imp 1220 41124
imp 683 3114
all 41126
spec 41127 17 4386
spec 41125 1 41128
mp 4085 41129 4386
mp 38201 41130 4386
mp 40503 41123 41131
mp 40665 41132 4386
subst 41039 1 5 41133 4386
mp 41024 4386 41134
intro 41135
gen 41136
mp 40995 41012 41137
intro 41138
dne 41139
intro 41140
intro 41141
intro 41142
gen 41143
gen 41144
gen 41145
gen 41146
gen 41147
gen 41148
gen 41149
mp 773 40993 41150
intro 41151
= 40936 135
imp 41153 89
all 41154
imp 41155 89
= 722 40935
imp 41157 89
all 41158
imp 41159 89
s 34952
+ 41161 1
= 41162 40947
imp 41163 89
all 41164
imp 41165 89
= 41162 5
imp 41167 89
all 41168
imp 41169 89
imp 40956 41170
imp 41166 41171
s 1522
+ 41173 1
= 41174 17
imp 41175 89
all 41176
imp 41177 89
= 41174 5
imp 41179 89
all 41180
imp 41181 89
imp 108 41182
imp 41178 41183
all 41184
spec 125 778 4386
spec 41185 40907 41186
spec 41172 25 41187
= 778 40907
= 721 1
imp 41190 41170
spec 110 778 4386
spec 41191 40907 41192
= 1 40935
= 562 23423
spec 11 112 4386
spec 41195 5 41196
refl 40907
law 41198
subst 41194 40907 778 41197 41199
mp 41189 41193 41200
mp 41160 41188 41201
= 40948 20979
imp 41203 89
all 41204
imp 41205 89
imp 121 41206
imp 22489 41207
= 1606 364
imp 41209 89
all 41210
imp 41211 89
+ 864 17
+ 41213 1
= 41214 475
imp 41215 89
all 41216
imp 41217 89
imp 108 41218
imp 41212 41219
all 41220
= 2065 112
imp 41222 89
all 41223
imp 41224 89
+ 1091 17
+ 41226 1
= 41227 135
imp 41228 89
all 41229
imp 41230 89
imp 108 41231
imp 41225 41232
all 41233
all 41234
spec 144 222 4386
spec 41235 17 41236
spec 41221 5 41237
spec 41208 1 41238
mp 720 41239 4386
mp 108 41240 4386
mp 41156 41202 41241
intro 41242
intro 41243
gen 41244
gen 41245
gen 41246
gen 41247
mp 732 41152 41248
intro 41249
imp 363 322
imp 283 41251
all 41252
+ 23672 1
= 41254 5
imp 41255 89
all 41256
imp 41257 89
imp 41258 89
imp 41253 41259
imp 41260 89
imp 41261 89
imp 283 41262
imp 41263 89
imp 41264 89
all 41265
+ 512 112
+ 41267 1
= 41268 5
imp 41269 89
all 41270
imp 41271 89
imp 41272 89
imp 325 41273
imp 41274 89
imp 41275 89
imp 283 41276
imp 41277 89
imp 41278 89
all 41279
imp 41280 89
spec 335 113 4386
spec 41281 5 41282
imp 919 6878
all 41284
all 41285
imp 41286 89
imp 989 41287
imp 41288 89
imp 41289 89
all 41290
imp 41291 89
imp 41292 89
all 41293
imp 41294 89
imp 699 650
imp 683 41296
all 41297
all 41298
imp 41299 89
all 41300
imp 27167 322
imp 283 41302
all 41303
imp 748 650
imp 919 41305
all 41306
all 41307
imp 41308 89
all 41309
imp 41310 89
imp 25541 41311
imp 41304 41312
imp 283 41313
= 24880 5
imp 41315 89
all 41316
imp 41317 89
imp 1150 650
imp 511 41319
all 41320
all 41321
imp 41322 89
all 41323
imp 41324 89
imp 41318 41325
imp 325 41326
imp 283 41327
all 41328
= 1203 521
imp 41330 89
all 41331
imp 41332 89
imp 41333 89
imp 518 41334
imp 41335 89
imp 41336 650
imp 511 41337
all 41338
all 41339
imp 41340 89
all 41341
imp 41342 89
imp 32294 41343
imp 325 41344
imp 283 41345
all 41346
all 41347
spec 663 127 4386
spec 41348 112 41349
spec 41329 17 41350
spec 41314 1 41351
mp 283 41352 4386
mp 41253 41353 4386
= 12241 23672
imp 41355 89
all 41356
imp 41357 89
= 12310 41267
imp 41359 89
all 41360
imp 41361 89
imp 41272 25541
imp 41362 41363
= 24880 17
imp 41365 89
all 41366
imp 41367 89
imp 108 41318
imp 41368 41369
all 41370
spec 125 127 4386
spec 41371 20979 41372
spec 41364 1 41373
= 20979 20979
spec 41356 5 4386
refl 20979
law 41377
mp 41375 41376 41378
intro 41379
mp 41358 41374 41380
mp 41258 41381 4386
mp 25531 41354 41382
= 1361 38921
imp 41384 89
all 41385
imp 41386 89
+ 38926 364
= 17 41388
imp 41389 89
all 41390
imp 41391 89
imp 41392 89
imp 41387 41393
imp 41394 89
imp 37873 1151
all 41396
all 41397
imp 41398 89
imp 41395 41399
imp 41400 89
imp 41401 89
all 41402
imp 41403 89
imp 41404 89
all 41405
imp 41406 89
* 563 112
s 41408
= 562 41409
imp 41410 89
all 41411
imp 41412 89
* 1 41409
+ 41414 127
= 5 41415
imp 41416 89
all 41417
imp 41418 89
imp 41419 89
imp 41413 41420
imp 41421 89
= 127 2728
imp 41423 89
all 41424
imp 41425 89
imp 41426 89
imp 2726 41427
imp 41428 89
= 112 2728
imp 41430 89
all 41431
imp 41432 89
imp 41433 89
imp 2726 41434
imp 41435 89
imp 41429 41436
imp 919 41437
all 41438
all 41439
imp 41440 89
imp 41422 41441
imp 41442 89
imp 41443 89
all 41444
imp 27167 416
imp 283 41446
all 41447
imp 27410 497
imp 283 41449
all 41450
* 864 127
s 41452
= 169 41453
imp 41454 89
all 41455
imp 41456 89
* 1 41453
+ 41458 17
= 5 41459
imp 41460 89
all 41461
imp 41462 89
imp 41463 89
imp 41457 41464
imp 41465 89
= 364 521
imp 41467 89
all 41468
imp 41469 89
imp 41470 89
imp 518 41471
imp 41472 89
imp 41473 535
imp 37873 41474
all 41475
all 41476
imp 41477 89
imp 41466 41478
imp 41479 89
imp 41480 89
all 41481
imp 41482 89
imp 318 41483
imp 41451 41484
imp 493 41485
imp 318 368
imp 283 41487
all 41488
= 5 40658
imp 41490 89
all 41491
imp 41492 89
imp 41493 89
imp 40657 41494
imp 41495 89
= 512 692
imp 41497 89
all 41498
imp 41499 89
imp 41500 89
imp 689 41501
imp 41502 89
= 112 692
imp 41504 89
all 41505
imp 41506 89
imp 41507 89
imp 689 41508
imp 41509 89
imp 41503 41510
imp 511 41511
all 41512
all 41513
imp 41514 89
imp 41496 41515
imp 41516 89
imp 41517 89
all 41518
imp 41519 89
imp 363 41520
imp 41489 41521
imp 359 41522
all 41523
spec 551 1 4386
spec 550 5 41525
spec 41524 112 41526
spec 41486 17 41527
mp 279 41528 4386
mp 41448 41529 4386
= 41268 17
imp 41531 89
all 41532
imp 41533 89
= 113 41267
imp 41535 89
all 41536
imp 41537 89
= 128 12197
imp 41539 89
all 41540
imp 41541 89
+ 12197 1
= 41543 5
imp 41544 89
all 41545
imp 41546 89
imp 41547 635
imp 41542 41548
= 12241 17
imp 41550 89
all 41551
imp 41552 89
imp 108 25531
imp 41553 41554
all 41555
spec 125 17 4386
spec 41556 23672 41557
spec 41549 5 41558
+ 17 364
= 41560 23672
spec 41536 364 4386
spec 20960 364 20961
mp 41561 41562 41563
intro 41564
mp 41538 41559 41565
mp 41534 41566 4386
mp 117 41530 41567
= 1606 40036
imp 41569 89
all 41570
imp 41571 89
+ 40041 512
= 17 41573
imp 41574 89
all 41575
imp 41576 89
imp 41577 89
imp 41572 41578
imp 41579 89
imp 37942 7026
all 41581
all 41582
imp 41583 89
imp 41580 41584
imp 41585 89
imp 41586 89
all 41587
imp 41588 89
imp 41589 89
all 41590
imp 41591 89
spec 41590 1 4386
imp 748 41436
imp 919 41594
all 41595
all 41596
imp 41597 89
imp 41422 41598
imp 41599 89
spec 41402 17 4386
mp 41422 4386 4386
= 364 36727
imp 41603 89
all 41604
imp 41605 89
imp 41606 89
imp 36725 41607
imp 41608 89
= 127 36727
imp 41610 89
all 41611
imp 41612 89
imp 41613 89
imp 36725 41614
imp 41615 89
imp 41609 41616
imp 21732 41617
= 364 692
imp 41619 89
all 41620
imp 41621 89
imp 41622 89
imp 689 41623
imp 41624 89
imp 41503 41625
imp 37942 41626
all 41627
spec 41628 5 4386
spec 41618 1 41629
mp 919 41630 4386
* 222 739
s 41632
= 7 41633
imp 41634 89
all 41635
imp 41636 89
* 1 41633
+ 41638 5
= 1141 41639
imp 41640 89
all 41641
imp 41642 89
imp 41643 89
imp 41637 41644
imp 41645 89
imp 41646 41609
imp 21732 41647
imp 1212 41503
imp 37942 41649
all 41650
spec 41651 5 4386
spec 41648 1 41652
mp 919 41653 4386
mp 748 41654 4386
mp 41429 41631 41655
intro 41656
intro 41657
gen 41658
gen 41659
mp 41597 41602 41660
intro 41661
mp 41600 41601 41662
intro 41663
mp 41404 41593 41664
intro 41665
intro 41666
mp 41440 4386 4386
intro 41668
intro 41669
mp 41442 4386 41670
intro 41671
dne 41672
mp 41440 41667 41673
intro 41674
intro 41602
intro 41676
mp 41442 4386 41677
intro 41678
dne 41679
mp 41422 41675 41680
intro 41681
mp 41443 41682 4386
mp 41592 4386 41683
intro 41684
gen 41685
mp 41445 41568 41686
intro 41687
dne 41688
mp 41407 4386 41689
intro 41690
gen 41691
mp 41301 41383 41692
intro 41693
dne 41694
intro 41695
mp 41258 4386 4386
intro 41697
intro 41698
mp 41260 4386 41699
intro 41700
dne 41701
mp 41258 41696 41702
intro 41703
mp 41253 4386 4386
intro 41705
intro 41706
mp 41260 4386 41707
intro 41708
dne 41709
mp 41253 41704 41710
intro 41711
mp 41261 4386 4386
intro 41713
intro 41714
mp 41263 4386 41715
intro 41716
dne 41717
mp 41261 41712 41718
intro 41719
mp 283 4386 4386
intro 41721
intro 41722
mp 41263 4386 41723
intro 41724
dne 41725
mp 283 41720 41726
intro 41727
mp 41264 41728 4386
mp 41295 4386 41729
intro 41730
gen 41731
mp 41266 41283 41732
intro 41733
dne 41734
gen 41735
gen 41736
gen 41737
gen 41738
mp 716 41250 41739
intro 41740
imp 699 41436
imp 17340 41742
all 41743
all 41744
imp 41745 89
all 41746
imp 41747 89
imp 318 41748
all 41749
= 25 17
imp 41751 89
all 41752
imp 41753 89
spec 41749 5 4386
spec 92 5 4386
mp 41754 41755 41756
intro 41757
imp 16965 41742
all 41759
all 41760
imp 41761 89
all 41762
imp 41763 89
imp 423 41764
imp 41749 41765
all 41766
imp 812 651
all 41768
all 41769
imp 41770 89
all 41771
imp 41772 89
imp 37817 41773
ind 41749
= 0 257
imp 41776 89
all 41777
imp 41778 89
imp 41779 89
imp 246 41780
imp 41781 89
imp 2735 41782
imp 812 41783
all 41784
all 41785
spec 41771 0 4386
mp 41786 41787 37831
intro 41788
intro 41789
mp 41774 41775 41790
mp 318 4386 4386
imp 748 535
imp 37693 41793
all 41794
all 41795
imp 41796 89
all 41797
imp 41798 89
imp 36734 89
all 41800
spec 37924 5 37937
imp 1150 41510
imp 868 41803
all 41804
all 41805
imp 41806 89
all 41807
imp 41808 89
* 561 364
s 41810
= 169 41811
imp 41812 89
all 41813
imp 41814 89
* 1 41811
+ 41816 17
= 5 41817
imp 41818 89
all 41819
imp 41820 89
imp 41821 89
imp 41815 41822
imp 41823 89
imp 41625 41510
imp 683 41825
all 41826
all 41827
imp 41828 89
imp 41824 41829
imp 41830 89
imp 41831 89
all 41832
= 216 364
imp 41834 89
all 41835
imp 41836 89
= 59 512
imp 41838 89
all 41839
imp 41840 89
imp 27167 41841
imp 283 41842
all 41843
* 563 512
s 41845
= 169 41846
imp 41847 89
all 41848
imp 41849 89
* 1 41846
+ 41851 17
= 5 41852
imp 41853 89
all 41854
imp 41855 89
imp 41856 89
imp 41850 41857
imp 41858 89
= 512 741
imp 41860 89
all 41861
imp 41862 89
imp 41863 89
imp 738 41864
imp 41865 89
= 112 741
imp 41867 89
all 41868
imp 41869 89
imp 41870 89
imp 738 41871
imp 41872 89
imp 41866 41873
imp 919 41874
all 41875
all 41876
imp 41877 89
imp 41859 41878
imp 41879 89
imp 41880 89
all 41881
imp 41882 89
imp 27167 41883
imp 41844 41884
imp 41837 41885
= 216 512
imp 41887 89
all 41888
imp 41889 89
= 59 519
imp 41891 89
all 41892
imp 41893 89
imp 318 41894
imp 283 41895
all 41896
= 5 41017
imp 41898 89
all 41899
imp 41900 89
imp 41901 89
imp 41016 41902
imp 41903 89
= 519 1143
imp 41905 89
all 41906
imp 41907 89
imp 41908 89
imp 1140 41909
imp 41910 89
= 112 1143
imp 41912 89
all 41913
imp 41914 89
imp 41915 89
imp 1140 41916
imp 41917 89
imp 41911 41918
imp 511 41919
all 41920
all 41921
imp 41922 89
imp 41904 41923
imp 41924 89
imp 41925 89
all 41926
imp 41927 89
imp 27410 41928
imp 41897 41929
imp 41890 41930
all 41931
= 690 521
imp 41933 89
all 41934
imp 41935 89
imp 41936 89
imp 518 41937
imp 41938 89
imp 41939 535
imp 511 41940
all 41941
all 41942
imp 41943 89
imp 507 41944
imp 41945 89
imp 41946 89
all 41947
imp 41948 89
imp 318 41949
imp 500 41950
imp 493 41951
all 41952
all 41953
spec 551 5 4386
spec 41954 112 41955
spec 41932 17 41956
spec 41886 1 41957
mp 359 41958 4386
= 8 519
imp 41960 89
all 41961
imp 41962 89
imp 41963 41841
imp 283 41964
spec 41965 1 4386
mp 283 41966 4386
= 25 364
imp 41968 89
all 41969
imp 41970 89
imp 25531 108
imp 41971 41972
spec 124 112 21793
spec 41973 364 41974
mp 363 41975 4386
mp 29005 41976 4386
mp 27410 41967 41977
intro 41978
intro 41979
gen 41980
mp 371 41959 41981
= 24880 127
imp 41983 89
all 41984
imp 41985 89
imp 32294 108
imp 38429 41987
spec 124 512 21793
spec 41988 112 41989
* 561 519
s 41991
= 7 41992
imp 41993 89
all 41994
imp 41995 89
* 1 41992
+ 41997 5
= 690 41998
imp 41999 89
all 42000
imp 42001 89
imp 42002 89
imp 41996 42003
imp 42004 89
= 8 690
imp 42006 89
all 42007
imp 42008 89
imp 42005 42009
= 8 739
imp 42011 89
all 42012
imp 42013 89
imp 748 42014
all 42015
= 8 1141
imp 42017 89
all 42018
imp 42019 89
imp 41005 42020
all 42021
all 42022
spec 556 512 4386
spec 42023 364 42024
spec 42016 17 42025
spec 42010 1 42026
mp 36734 42027 4386
mp 41963 41990 42028
mp 41986 42029 4386
mp 363 41982 42030
imp 1212 41873
imp 1095 42032
all 42033
all 42034
imp 42035 89
all 42036
imp 42037 89
spec 42036 1 4386
imp 26097 89
= 512 36789
imp 42041 89
all 42042
imp 42043 89
imp 42044 89
imp 36787 42045
imp 42046 89
= 127 36789
imp 42048 89
all 42049
imp 42050 89
imp 42051 89
imp 36787 42052
imp 42053 89
imp 42047 42054
imp 32305 42055
= 364 1143
imp 42057 89
all 42058
imp 42059 89
imp 42060 89
imp 1140 42061
imp 42062 89
imp 41911 42063
imp 37873 42064
all 42065
spec 42066 5 4386
spec 42056 1 42067
mp 683 42068 4386
* 222 1141
s 42070
= 7 42071
imp 42072 89
all 42073
imp 42074 89
* 1 42071
+ 42076 5
= 1203 42077
imp 42078 89
all 42079
imp 42080 89
imp 42081 89
imp 42075 42082
imp 42083 89
imp 42084 42047
imp 32305 42085
imp 1449 41911
imp 37873 42087
all 42088
spec 42089 5 4386
spec 42086 1 42090
mp 683 42091 4386
mp 1150 42092 4386
mp 41625 42069 42093
intro 42094
= 25 512
imp 42096 89
all 42097
imp 42098 89
spec 38431 364 38432
spec 32826 364 32827
mp 868 42101 4386
mp 42099 42100 42102
mp 42040 42103 4386
mp 683 42095 42104
mp 41510 4386 42105
intro 42106
= 127 35790
imp 42108 89
all 42109
imp 42110 89
imp 42111 89
imp 35789 42112
imp 42113 89
* 864 739
s 42115
= 7 42116
imp 42117 89
all 42118
imp 42119 89
* 1 42116
+ 42121 5
= 1141 42122
imp 42123 89
all 42124
imp 42125 89
imp 42126 89
imp 42120 42127
imp 42128 89
* 1091 690
s 42130
= 7 42131
imp 42132 89
all 42133
imp 42134 89
* 1 42131
+ 42136 5
= 127 42137
imp 42138 89
all 42139
imp 42140 89
imp 42141 89
imp 42135 42142
imp 42143 89
= 562 42116
imp 42145 89
all 42146
imp 42147 89
+ 42121 127
= 1141 42149
imp 42150 89
all 42151
imp 42152 89
imp 42153 89
imp 42148 42154
imp 42155 89
* 1091 1141
s 42157
= 1361 42158
imp 42159 89
all 42160
imp 42161 89
* 1 42158
+ 42163 364
= 1203 42164
imp 42165 89
all 42166
imp 42167 89
imp 42168 89
imp 42162 42169
imp 42170 89
= 7 42158
imp 42172 89
all 42173
imp 42174 89
+ 42163 5
= 1203 42176
imp 42177 89
all 42178
imp 42179 89
imp 42180 89
imp 42175 42181
imp 42182 89
imp 42183 18303
imp 42171 42184
* 3301 1203
s 42186
= 169 42187
imp 42188 89
all 42189
imp 42190 89
* 1 42187
+ 42192 17
= 1440 42193
imp 42194 89
all 42195
imp 42196 89
imp 42197 89
imp 42191 42198
imp 42199 89
= 7 42187
imp 42201 89
all 42202
imp 42203 89
+ 42192 5
= 1440 42205
imp 42206 89
all 42207
imp 42208 89
imp 42209 89
imp 42204 42210
imp 42211 89
imp 42212 104
imp 42200 42213
all 42214
* 222 1440
s 42216
= 169 42217
imp 42218 89
all 42219
imp 42220 89
* 1 42217
+ 42222 17
= 2072 42223
imp 42224 89
all 42225
imp 42226 89
imp 42227 89
imp 42221 42228
imp 42229 89
= 7 42217
imp 42231 89
all 42232
imp 42233 89
+ 42222 5
= 2072 42235
imp 42236 89
all 42237
imp 42238 89
imp 42239 89
imp 42234 42240
imp 42241 89
imp 42242 104
imp 42230 42243
all 42244
all 42245
= 2389 462
imp 42247 89
all 42248
imp 42249 89
imp 42250 89
imp 460 42251
imp 42252 89
= 2389 617
imp 42254 89
all 42255
imp 42256 89
imp 42257 89
imp 616 42258
imp 42259 89
imp 42260 104
imp 42253 42261
all 42262
all 42263
all 42264
spec 630 739 4386
spec 42265 690 42266
spec 42246 364 42267
spec 42215 112 42268
spec 42185 1 42269
mp 42156 42270 4386
mp 42129 42271 4386
subst 42144 112 1 42272 4386
intro 42273
* 6 1141
s 42275
= 169 42276
imp 42277 89
all 42278
imp 42279 89
* 1 42276
+ 42281 17
= 1203 42282
imp 42283 89
all 42284
imp 42285 89
imp 42286 89
imp 42280 42287
imp 42288 89
= 1 512
refl 364
law 42291
subst 42290 364 5 26176 42292
subst 42289 5 364 42293 4386
mp 42129 42274 42294
subst 42114 364 5 26176 42295
mp 41510 4386 42296
intro 42297
mp 42040 42107 42298
intro 42299
dne 42300
intro 42301
intro 42302
gen 42303
gen 42304
mp 41806 42039 42305
intro 42306
intro 42307
mp 41828 4386 4386
intro 42309
intro 42310
mp 41830 4386 42311
intro 42312
dne 42313
mp 41828 42308 42314
intro 42315
mp 41824 4386 4386
intro 42317
intro 42318
mp 41830 4386 42319
intro 42320
dne 42321
mp 41824 42316 42322
intro 42323
mp 41831 42324 4386
mp 42038 4386 42325
intro 42326
gen 42327
mp 41833 42031 42328
intro 42329
dne 42330
mp 41809 4386 42331
intro 42332
gen 42333
mp 41801 41802 42334
intro 42335
dne 42336
mp 41799 4386 42337
intro 42338
gen 42339
mp 41747 41792 42340
intro 42341
dne 42342
intro 42343
spec 21792 17 21794
mp 102 42345 21796
mp 423 42346 4386
mp 318 42344 42347
intro 42348
intro 42349
gen 42350
mp 41767 41791 42351
mp 41750 41758 42352
intro 42353
intro 42354
intro 42355
gen 42356
gen 42357
gen 42358
gen 42359
mp 664 41741 42360
intro 42361
+ 470 5
= 42363 364
imp 42364 89
all 42365
imp 42366 89
imp 42367 89
imp 616 42368
imp 42369 89
+ 470 17
= 42371 364
imp 42372 89
all 42373
imp 42374 89
imp 42375 89
imp 460 42376
imp 42377 89
= 665 41811
imp 42379 89
all 42380
imp 42381 89
* 41811 1
+ 42383 112
= 42384 512
imp 42385 89
all 42386
imp 42387 89
imp 42388 89
imp 42382 42389
imp 42390 89
= 7 41811
imp 42392 89
all 42393
imp 42394 89
+ 42383 5
= 42396 512
imp 42397 89
all 42398
imp 42399 89
imp 42400 89
imp 42395 42401
imp 42402 89
imp 42403 17914
imp 42391 42404
* 41846 1
+ 42406 17
= 42407 519
imp 42408 89
all 42409
imp 42410 89
imp 42411 89
imp 41850 42412
imp 42413 89
= 7 41846
imp 42415 89
all 42416
imp 42417 89
+ 42406 5
= 42419 519
imp 42420 89
all 42421
imp 42422 89
imp 42423 89
imp 42418 42424
imp 42425 89
imp 42426 104
imp 42414 42427
all 42428
= 587 690
imp 42430 89
all 42431
imp 42432 89
imp 42433 89
imp 586 42434
imp 42435 89
= 228 690
imp 42437 89
all 42438
imp 42439 89
imp 42440 89
imp 226 42441
imp 42442 89
imp 42443 104
imp 42436 42444
all 42445
all 42446
spec 606 127 4386
spec 42447 241 42448
spec 42429 5 42449
spec 42405 1 42450
+ 41816 5
= 512 42452
imp 42453 89
all 42454
imp 42455 89
imp 42456 89
imp 42395 42457
imp 42458 89
imp 42459 42403
* 514 1
+ 42461 5
= 42462 519
imp 42463 89
all 42464
imp 42465 89
imp 42466 89
imp 518 42467
imp 42468 89
imp 528 42469
all 42470
= 248 690
imp 42472 89
all 42473
imp 42474 89
imp 42475 89
imp 246 42476
imp 42477 89
imp 37746 42478
all 42479
all 42480
spec 611 127 4386
spec 42481 112 42482
spec 42471 17 42483
spec 42460 5 42484
mp 469 42485 4386
mp 42378 42451 42486
spec 42460 1 42484
mp 624 42488 4386
mp 42370 42487 42489
intro 42490
intro 42491
gen 42492
gen 42493
gen 42494
gen 42495
gen 42496
mp 631 42362 42497
intro 42498
mp 246 4386 4386
intro 42500
intro 42501
mp 263 4386 42502
intro 42503
dne 42504
mp 246 4386 42505
mp 261 4386 4386
intro 42507
intro 42508
mp 263 4386 42509
intro 42510
dne 42511
spec 42373 1 4386
* 428 5
+ 42514 17
= 42515 1
= 1 364
refl 127
law 42518
subst 42517 127 257 4386 42519
= 42515 42
= 470 461
spec 66 242 4386
spec 42522 1 42523
refl 248
law 42525
subst 42521 247 256 42524 42526
subst 42516 257 127 42520 42527
mp 249 42513 42528
intro 42529
mp 42375 4386 42530
intro 42531
gen 42532
mp 260 42512 42533
intro 42534
dne 42535
mp 252 42506 42536
intro 42537
intro 42538
gen 42539
gen 42540
gen 42541
gen 42542
mp 612 42499 42543
intro 42544
imp 573 89
all 42546
+ 568 17
= 569 42548
= 23432 20959
= 127 112
imp 42550 42551
= 12242 13
imp 42553 26732
all 42554
spec 46 112 4386
spec 42555 17 42556
spec 42552 568 42557
+ 40370 127
= 42559 1
* 563 1
+ 42561 112
+ 40370 112
= 42562 42563
+ 939 112
= 42565 512
+ 42561 127
= 42567 512
imp 42568 204
imp 42566 42569
imp 15967 42570
= 1361 1091
imp 42572 89
all 42573
imp 42574 89
+ 38920 127
= 42576 519
* 864 1
+ 42578 364
= 42579 519
imp 42580 204
imp 42577 42581
imp 42575 42582
all 42583
= 1606 3301
imp 42585 89
all 42586
imp 42587 89
+ 40035 364
= 42589 690
* 1091 1
+ 42591 17
= 42592 690
imp 42593 204
imp 42590 42594
imp 42588 42595
all 42596
all 42597
+ 40103 112
= 42599 739
* 3301 1
+ 42601 17
= 42602 739
imp 42603 204
imp 42600 42604
imp 7475 42605
all 42606
all 42607
all 42608
= 569 1141
= 572 1141
imp 42611 204
imp 42610 42612
imp 567 42613
all 42614
all 42615
all 42616
all 42617
spec 581 364 4386
spec 42618 127 42619
spec 42609 17 42620
spec 42598 112 42621
spec 42584 1 42622
spec 42571 5 42623
mp 17052 42624 4386
mp 573 42625 4386
mp 570 42626 4386
mp 108 32821 42627
= 1361 864
imp 42629 89
all 42630
imp 42631 89
= 42559 512
= 42562 512
imp 42634 318
imp 42633 42635
imp 42632 42636
= 1606 1091
imp 42638 89
all 42639
imp 42640 89
+ 38920 364
= 42642 519
+ 42578 127
= 42644 519
imp 42645 204
imp 42643 42646
imp 42641 42647
all 42648
= 2065 3301
imp 42650 89
all 42651
imp 42652 89
+ 40035 512
= 42654 690
imp 42655 42594
imp 42653 42656
all 42657
all 42658
spec 42609 112 42620
spec 42659 17 42660
spec 42649 5 42661
spec 42637 1 42662
mp 567 42663 4386
mp 570 42664 4386
mp 573 42665 4386
mp 204 42628 42666
subst 18376 5 1 42667 18378
subst 17915 1 5 42668 17935
refl 42548
law 42670
subst 42564 5 1 42669 42671
= 1 42565
refl 572
law 42674
subst 42673 572 364 4386 42675
subst 32862 572 42548 42672 42676
subst 42560 364 42548 42677 4386
mp 42549 42558 42678
mp 18237 4386 42679
intro 42680
gen 42681
mp 42547 4386 42682
intro 42683
dne 42684
mp 37 4386 42685
intro 42686
gen 42687
mp 590 4386 42688
intro 42689
dne 42690
intro 42691
mp 598 4386 4386
intro 42693
intro 42694
mp 600 4386 42695
intro 42696
dne 42697
mp 598 42692 42698
intro 42699
mp 226 4386 4386
intro 42701
intro 42702
mp 600 4386 42703
intro 42704
dne 42705
mp 226 42700 42706
intro 42707
mp 601 42708 4386
intro 42709
mp 591 4386 4386
intro 42711
intro 42712
mp 593 4386 42713
intro 42714
dne 42715
mp 591 42710 42716
intro 42717
mp 586 4386 4386
intro 42719
intro 42720
mp 593 4386 42721
intro 42722
dne 42723
mp 586 42718 42724
intro 42725
mp 594 42726 4386
intro 42727
intro 42728
gen 42729
gen 42730
gen 42731
gen 42732
mp 607 42545 42733
intro 42734
s 42559
+ 42736 1
= 42737 42559
imp 42738 89
all 42739
imp 42740 89
spec 181 569 4386
+ 42565 1
= 42743 42559
imp 42744 89
all 42745
imp 42746 89
= 42737 42565
imp 42748 89
all 42749
imp 42750 89
+ 40695 364
s 42752
+ 42753 1
* 864 17
+ 42755 127
= 42754 42756
imp 42757 89
all 42758
imp 42759 89
+ 42756 1
= 42761 5
imp 42762 89
all 42763
imp 42764 89
= 42754 5
imp 42766 89
all 42767
imp 42768 89
imp 42765 42769
imp 42760 42770
* 1091 127
+ 42772 512
s 42773
+ 42774 1
= 42775 17
imp 42776 89
all 42777
imp 42778 89
= 42775 5
imp 42780 89
all 42781
imp 42782 89
imp 108 42783
imp 42779 42784
all 42785
s 569
spec 125 42787 4386
spec 42786 572 42788
spec 42771 569 42789
+ 40370 563
+ 42791 1
= 42792 42565
imp 42793 89
all 42794
imp 42795 89
= 42737 42791
imp 42797 89
all 42798
imp 42799 89
+ 40695 864
= 42754 42801
imp 42802 89
all 42803
imp 42804 89
+ 42801 1
= 42806 5
imp 42807 89
all 42808
imp 42809 89
imp 42810 42769
imp 42805 42811
+ 568 561
spec 42786 42813 42788
spec 42812 572 42814
+ 40370 561
+ 42816 1
= 42817 42791
imp 42818 89
all 42819
imp 42820 89
= 42737 42816
imp 42822 89
all 42823
imp 42824 89
+ 40695 563
= 42754 42826
imp 42827 89
all 42828
imp 42829 89
+ 42826 1
= 42831 5
imp 42832 89
all 42833
imp 42834 89
imp 42835 42769
imp 42830 42836
+ 568 222
spec 42786 42838 42788
spec 42837 42813 42839
= 42787 42838
= 42736 1
imp 42842 42769
spec 110 42787 4386
spec 42843 42838 42844
= 1 42816
addS 568 112
law 42847
refl 42838
law 42849
subst 42846 42838 42787 42848 42850
mp 42841 42845 42851
mp 42825 42840 42852
+ 40370 1
= 42854 40370
imp 42855 89
all 42856
imp 42857 89
+ 40695 1
= 42859 40695
imp 42860 89
all 42861
imp 42862 89
+ 40695 5
= 42831 42864
imp 42865 89
all 42866
imp 42867 89
imp 21587 42868
imp 42863 42869
+ 42772 1
= 42871 42772
imp 42872 89
all 42873
imp 42874 89
+ 42772 17
+ 42876 1
+ 42772 5
= 42877 42878
imp 42879 89
all 42880
imp 42881 89
imp 108 42882
imp 42875 42883
all 42884
+ 39772 1
= 42886 112
imp 42887 89
all 42888
imp 42889 89
+ 39772 17
+ 42891 1
= 42892 135
imp 42893 89
all 42894
imp 42895 89
imp 108 42896
imp 42890 42897
all 42898
all 42899
spec 144 568 4386
spec 42900 568 42901
spec 42885 222 42902
spec 42870 561 42903
spec 92 568 4386
mp 42858 42904 42905
mp 567 42906 4386
mp 42821 42853 42907
mp 42800 42815 42908
+ 939 1
= 42910 42565
imp 42911 89
all 42912
imp 42913 89
= 42792 939
imp 42915 89
all 42916
imp 42917 89
= 42806 42755
imp 42919 89
all 42920
imp 42921 89
+ 42755 1
= 42923 5
imp 42924 89
all 42925
imp 42926 89
imp 42927 42810
imp 42922 42928
+ 42772 1091
+ 42930 1
= 42931 17
imp 42932 89
all 42933
imp 42934 89
= 42931 5
imp 42936 89
all 42937
imp 42938 89
imp 108 42939
imp 42935 42940
all 42941
spec 125 42813 4386
spec 42942 571 42943
spec 42929 572 42944
* 563 168
+ 42946 1
= 42947 939
imp 42948 89
all 42949
imp 42950 89
= 42792 42946
imp 42952 89
all 42953
imp 42954 89
* 864 222
= 42806 42956
imp 42957 89
all 42958
imp 42959 89
+ 42956 1
= 42961 5
imp 42962 89
all 42963
imp 42964 89
imp 42965 42810
imp 42960 42966
* 561 6
spec 42942 42968 42943
spec 42967 571 42969
= 42813 42968
= 42791 1
imp 42972 42810
spec 110 42813 4386
spec 42973 42968 42974
= 1 42946
mulS 561 5
law 42977
refl 42968
law 42979
subst 42976 42968 42813 42978 42980
mp 42971 42975 42981
mp 42955 42970 42982
= 42961 38920
imp 42984 89
all 42985
imp 42986 89
imp 16351 42987
imp 9032 42988
* 1091 17
+ 42990 1
= 42991 40035
imp 42992 89
all 42993
imp 42994 89
imp 108 42995
imp 12379 42996
all 42997
* 3301 17
+ 42999 1
= 43000 148
imp 43001 89
all 43002
imp 43003 89
imp 108 43004
imp 12394 43005
all 43006
all 43007
spec 157 561 4386
spec 43008 561 43009
spec 42998 6 43010
spec 42989 1 43011
mp 8916 43012 12410
mp 186 43013 4386
mp 42951 42983 43014
mp 42918 42945 43015
= 572 572
spec 42912 17 4386
mp 43017 43018 42675
intro 43019
mp 42914 43016 43020
mp 42796 42909 43021
mp 42751 42790 43022
= 572 569
= 42565 1
imp 43025 42765
spec 110 572 4386
spec 43026 569 43027
= 1 42559
refl 569
law 43030
subst 43029 569 364 4386 43031
subst 43025 364 569 43032 4386
mp 43024 43028 43033
mp 42747 43023 43034
mp 42741 42742 43035
intro 43036
mp 186 43037 40985
intro 43038
dne 43039
intro 43040
intro 43041
intro 43042
gen 43043
gen 43044
gen 43045
gen 43046
gen 43047
gen 43048
mp 582 42735 43049
intro 43050
imp 17915 89
spec 210 1 4386
spec 209 5 43053
imp 326 318
spec 206 5 4386
spec 43055 1 43056
mp 200 43057 4386
mp 204 43054 43058
imp 17914 121
spec 110 5 4386
spec 43060 1 43061
subst 17915 1 5 4386 17935
mp 104 43062 43063
mp 108 4386 43064
intro 43065
mp 43052 43059 43066
intro 43067
gen 43068
gen 43069
mp 560 43051 43070
intro 43071
+ 5 256
= 43073 127
spec 41969 256 4386
* 5 428
+ 17 43076
= 43077 1
spec 20013 256 20014
subst 43078 257 127 42520 43079
mp 43074 43075 43080
intro 43081
mp 41971 4386 43082
intro 43083
gen 43084
mp 260 42512 43085
intro 43086
dne 43087
intro 43088
gen 43089
gen 43090
gen 43091
gen 43092
mp 557 43072 43093
intro 43094
* 6 364
s 43096
* 43097 1
* 41811 17
s 43099
= 43098 43100
imp 43101 89
all 43102
imp 43103 89
imp 15466 43104
all 43105
imp 43106 89
all 43107
imp 204 368
imp 283 43109
all 43110
* 6 512
s 43112
* 43113 1
* 36721 17
s 43115
= 43114 43116
imp 43117 89
all 43118
imp 43119 89
imp 423 43120
all 43121
imp 43122 89
all 43123
imp 43124 89
imp 43111 43125
imp 359 43126
spec 442 17 4386
spec 43127 5 43128
mp 493 43129 4386
mp 500 43130 4386
+ 41816 112
= 5 43132
imp 43133 89
all 43134
imp 43135 89
imp 43136 89
imp 42382 43137
imp 43138 89
imp 699 41510
imp 683 43140
all 43141
all 43142
imp 43143 89
imp 43139 43144
imp 43145 89
imp 43146 89
all 43147
imp 43148 89
s 42514
* 427 364
+ 43151 17
* 43150 43152
+ 364 43153
= 43154 462
imp 43155 89
all 43156
imp 43157 89
imp 43158 89
imp 460 43159
imp 43160 89
* 41846 112
s 43162
* 41845 519
+ 43164 127
* 43163 43165
+ 519 43166
= 43167 521
imp 43168 89
all 43169
imp 43170 89
imp 43171 89
imp 518 43172
imp 43173 89
imp 528 43174
imp 511 43175
all 43176
all 43177
imp 43178 89
imp 43161 43179
imp 43180 89
s 247
* 241 127
+ 43183 5
* 43182 43184
+ 127 43185
spec 43147 43186 4386
= 25 427
imp 43188 89
all 43189
imp 43190 89
imp 121 32825
spec 175 5 4386
spec 43192 241 43193
= 128 427
imp 43195 89
all 43196
imp 43197 89
= 25 127
imp 43199 89
all 43200
imp 43201 89
= 113 364
imp 43203 89
all 43204
imp 43205 89
imp 25531 121
imp 43206 43207
= 128 17
imp 43209 89
all 43210
imp 43211 89
imp 108 635
imp 43212 43213
all 43214
spec 125 5 4386
spec 43215 112 43216
spec 43208 241 43217
mp 43202 43218 4386
+ 33325 1
= 43220 427
imp 43221 89
all 43222
imp 43223 89
= 128 33325
imp 43225 89
all 43226
imp 43227 89
= 12241 33328
imp 43229 89
all 43230
imp 43231 89
+ 33328 1
= 43233 5
imp 43234 89
all 43235
imp 43236 89
imp 43237 25531
imp 43232 43238
spec 25544 21035 25545
spec 43239 241 43240
= 112 21035
imp 18303 25531
spec 110 112 4386
spec 43243 21035 43244
= 1 33325
refl 21035
law 43247
subst 43246 21035 112 35034 43248
mp 43242 43245 43249
mp 43228 43241 43250
= 128 127
imp 43252 89
all 43253
imp 43254 89
= 216 222
imp 43256 89
all 43257
imp 43258 89
= 216 561
imp 43260 89
all 43261
imp 43262 89
= 43233 568
imp 43264 89
all 43265
imp 43266 89
imp 25531 43267
imp 43263 43268
= 216 563
imp 43270 89
all 43271
imp 43272 89
+ 20155 1
= 43274 939
imp 43275 89
all 43276
imp 43277 89
imp 108 43278
imp 43273 43279
all 43280
= 43274 148
imp 43282 89
all 43283
imp 43284 89
imp 108 43285
imp 493 43286
all 43287
all 43288
spec 157 51 4386
spec 43289 168 43290
spec 43281 112 43291
spec 43269 112 43292
spec 220 17 4386
mp 43259 43293 43294
spec 92 112 4386
mp 43255 43295 43296
mp 43224 43251 43297
mp 43198 43219 43298
mp 43191 43194 43299
mp 460 4386 43300
* 1 43184
+ 43302 127
* 43303 242
+ 43304 5
= 43186 43305
spec 43156 43303 4386
s 470
* 43308 43152
+ 364 43309
* 1 43152
+ 43311 364
* 43312 428
+ 43313 17
= 43310 43314
s 42383
* 41810 512
+ 43317 5
* 43316 43318
+ 512 43319
* 1 43318
+ 43321 512
* 43322 41811
+ 43323 5
= 43320 43324
all 43325
s 42406
* 41845 17
+ 43328 5
* 43327 43329
+ 17 43330
* 1 43329
+ 43332 17
* 43333 41846
+ 43334 5
= 43331 43335
all 43336
all 43337
spec 455 241 4386
spec 43338 127 43339
spec 43326 5 43340
spec 43315 1 43341
mp 43306 43307 43342
intro 43343
mp 43158 43301 43344
intro 43345
mp 43161 4386 43346
= 42461 43166
imp 43348 89
all 43349
imp 43350 89
* 38188 1
= 43352 5
imp 43353 89
all 43354
imp 43355 89
= 33462 41017
imp 43357 89
all 43358
imp 43359 89
imp 43360 89
imp 41016 43361
imp 43362 89
imp 43356 43363
imp 41024 43364
+ 43317 112
* 43100 43366
= 169 41026
imp 43368 89
all 43369
imp 43370 89
+ 41031 17
= 739 43372
imp 43373 89
all 43374
imp 43375 89
imp 43376 89
imp 43371 43377
imp 43378 89
* 41026 1
= 43380 5
imp 43381 89
all 43382
imp 43383 89
= 38363 43372
imp 43385 89
all 43386
imp 43387 89
imp 43388 89
imp 43371 43389
imp 43390 89
imp 43384 43391
imp 43379 43392
all 43393
= 169 41633
imp 43395 89
all 43396
imp 43397 89
+ 41638 17
= 1141 43399
imp 43400 89
all 43401
imp 43402 89
imp 43403 89
imp 43398 43404
imp 43405 89
* 41633 1
= 43407 5
imp 43408 89
all 43409
imp 43410 89
= 38370 43399
imp 43412 89
all 43413
imp 43414 89
imp 43415 89
imp 43398 43416
imp 43417 89
imp 43411 43418
imp 43406 43419
all 43420
all 43421
= 1203 462
imp 43423 89
all 43424
imp 43425 89
imp 43426 89
imp 460 43427
imp 43428 89
= 36999 462
imp 43430 89
all 43431
imp 43432 89
imp 43433 89
imp 460 43434
imp 43435 89
imp 474 43436
imp 43429 43437
all 43438
all 43439
all 43440
spec 488 512 4386
spec 43441 364 43442
spec 43422 5 43443
spec 43394 1 43444
spec 43365 43367 43445
mp 528 43446 4386
= 42461 43163
imp 43448 89
all 43449
imp 43450 89
* 864 519
s 43452
* 43453 127
s 43454
= 43352 43455
imp 43456 89
all 43457
imp 43458 89
* 43455 5
= 43352 43460
imp 43461 89
all 43462
imp 43463 89
imp 43459 43464
= 43380 17
imp 43466 89
all 43467
imp 43468 89
= 43380 69
imp 43470 89
all 43471
imp 43472 89
imp 43469 43473
all 43474
spec 303 43097 4386
spec 43475 43100 43476
spec 43465 43366 43477
* 6 519
s 43479
* 43480 1
= 43481 43455
imp 43482 89
all 43483
imp 43484 89
imp 2008 43485
spec 43486 5 4386
mp 511 43487 4386
mp 43451 43478 43488
mp 43351 43447 43489
intro 43490
intro 43491
gen 43492
gen 43493
mp 43178 43347 43494
intro 43495
mp 43181 43187 43496
intro 43497
mp 43149 4386 43498
intro 43499
gen 43500
mp 43108 43131 43501
intro 43502
dne 43503
intro 43504
intro 43505
intro 43506
gen 43507
gen 43508
gen 43509
gen 43510
mp 552 43095 43511
intro 43512
mp 460 4386 4386
intro 43514
intro 43515
mp 468 4386 43516
intro 43517
dne 43518
mp 460 4386 43519
mp 466 4386 4386
intro 43521
intro 43522
mp 468 4386 43523
intro 43524
dne 43525
= 1155 43132
imp 43527 89
all 43528
imp 43529 89
= 42383 17
imp 43531 89
all 43532
+ 519 112
+ 41851 127
= 43534 43535
imp 43536 89
all 43537
imp 43538 89
* 8 41811
+ 43540 112
= 1155 43541
spec 43537 8 4386
* 18 41846
+ 43544 127
= 20959 43545
* 5 41811
+ 43547 112
= 1 519
refl 512
law 43550
subst 43549 512 43548 4386 43551
* 17 41846
+ 43553 127
+ 43554 1
= 43555 43545
* 41846 5
= 1 43557
refl 42383
law 43559
subst 43558 42383 17 4386 43560
subst 19858 17 42383 43561 19860
+ 43554 43557
= 43563 1
* 127 364
* 1 43565
* 5 43565
+ 1054 112
+ 43567 43568
+ 5 43569
+ 33525 43570
+ 43566 43571
+ 1 43572
= 1 43545
= 43545 1
+ 43567 1054
+ 5 43576
+ 33525 43577
+ 43566 43578
+ 1 43579
+ 43580 112
* 364 512
* 5 43582
* 17 43582
+ 43584 40193
+ 17 43585
+ 813 43586
+ 43583 43587
+ 5 43588
+ 43589 127
= 43590 1
+ 43579 112
+ 1 43592
+ 43588 127
+ 5 43594
= 43595 8
= 43594 1
+ 43578 112
+ 43566 43598
+ 43587 127
+ 43583 43600
+ 43583 1
= 43601 43602
= 43600 1
+ 43577 112
+ 33525 43605
+ 43586 127
+ 813 43607
+ 813 1
= 43608 43609
= 43607 1
+ 43576 112
+ 5 43612
+ 43585 127
+ 17 43614
= 43615 25
+ 43585 1
+ 40193 1
+ 43584 43618
= 43617 43619
* 512 519
* 112 43621
+ 43622 5
+ 43623 1
+ 43622 8
= 43624 43625
all 43626
spec 23 43567 4386
spec 43627 1054 43628
spec 43620 112 43629
refl 43613
law 43631
subst 43616 43612 43569 43630 43632
+ 43586 1
+ 17 43617
= 43634 43635
spec 20102 43576 20103
spec 43636 112 43637
subst 43611 43613 43570 43633 43638
refl 43606
law 43640
subst 43610 43605 43570 43639 43641
+ 43587 1
+ 813 43634
= 43643 43644
* 17 519
+ 43646 5
+ 43647 1
+ 43646 8
= 43648 43649
all 43650
spec 23 33525 4386
spec 43651 43577 43652
spec 43645 112 43653
subst 43604 43606 43571 43642 43654
refl 43599
law 43656
subst 43603 43598 43571 43655 43657
+ 43588 1
+ 43583 43643
= 43659 43660
* 17 43621
+ 43662 5
+ 43663 1
+ 43662 8
= 43664 43665
all 43666
spec 23 43566 4386
spec 43667 43578 43668
spec 43661 112 43669
subst 43597 43599 43572 43658 43670
refl 43593
law 43672
subst 43596 43592 43572 43671 43673
+ 43589 1
+ 5 43659
= 43675 43676
spec 23 1 4386
spec 22 43579 43678
spec 43677 112 43679
subst 43591 43593 43573 43674 43680
= 43545 23432
= 43544 1
+ 43565 364
+ 51 43684
* 13 43685
+ 5 17
+ 43582 512
+ 51 43688
* 43687 43689
= 43690 1
+ 43566 33525
+ 1 43692
+ 43693 43577
+ 43583 813
+ 5 43695
+ 43696 43586
= 43697 1
+ 43692 43577
+ 1 43699
+ 43695 43586
+ 5 43701
= 43702 8
+ 43695 1
+ 43583 43609
= 43704 43705
spec 43667 33525 43668
spec 43706 43577 43707
refl 43700
law 43709
subst 43703 43699 43579 43708 43710
+ 43696 1
+ 5 43704
= 43712 43713
spec 22 43692 43678
spec 43714 43577 43715
subst 43698 43700 43580 43711 43716
* 1 43685
* 5 43685
+ 43718 43719
* 5 43689
* 17 43689
+ 43721 43722
= 43723 1
+ 43693 43719
+ 43696 43722
= 43726 43712
= 43722 1
* 5 43684
+ 19916 43729
* 17 43688
+ 19918 43731
= 43732 1
+ 5 43729
+ 17 43731
= 43735 25
+ 43582 1
* 17 43737
+ 43584 70
= 43738 43739
spec 19940 43565 19941
spec 43740 364 43741
refl 43734
law 43743
subst 43736 43729 43576 43742 43744
+ 1 43731
= 43732 43746
refl 43730
law 43748
subst 43747 19916 5 19924 43749
subst 43733 43734 43577 43745 43750
spec 19936 43684 19942
subst 43728 43730 43577 43751 43752
refl 43725
law 43754
subst 43727 43719 43577 43753 43755
+ 1 43722
= 43723 43757
= 43721 1
* 1 43684
+ 52 43760
* 5 43688
+ 19916 43762
= 43763 1
+ 1 43760
+ 5 43762
= 43766 8
* 5 43737
+ 43583 59
= 43768 43769
spec 74 1 4386
spec 73 43565 43771
spec 43770 364 43772
refl 43765
law 43774
subst 43767 43760 43692 43773 43775
+ 1 43762
= 43763 43777
spec 53 1 4386
refl 43761
law 43780
subst 43778 52 1 43779 43781
subst 43764 43765 43693 43776 43782
* 5 216
+ 19916 59
= 43784 43785
spec 73 51 43771
spec 43786 43684 43787
subst 43759 43761 43693 43783 43788
refl 43720
law 43790
subst 43758 43718 43693 43789 43791
subst 43724 43725 43694 43756 43792
* 43687 1
+ 59 70
= 43794 43795
spec 80 1 4386
spec 79 5 43797
spec 43796 43685 43798
subst 43691 43720 43694 43793 43799
subst 43691 43694 43580 43717 43800
* 13 41811
* 43687 41846
= 43803 43794
= 41846 1
+ 43684 51
+ 43688 51
= 43807 1
+ 43565 12188
+ 43582 216
+ 51 43737
= 43810 43811
+ 43621 8
+ 43621 1
+ 5 43814
= 43813 43815
all 43816
spec 34 43565 4386
spec 43817 51 43818
spec 43812 364 43819
+ 43565 12246
+ 43582 34132
= 43822 43737
refl 43821
law 43824
subst 43823 12246 12188 35561 43825
+ 43688 1
+ 43582 12310
= 43827 43828
+ 43621 5
+ 43830 1
= 43831 43813
all 43832
spec 23 43565 4386
spec 43833 364 43834
spec 43829 51 43835
subst 43808 43821 43809 43826 43836
subst 43808 43809 43685 43820 43837
s 43684
= 1 43807
+ 43684 0
s 43841
+ 43688 0
s 43843
= 43844 193
add0 43684
law 43846
refl 43842
law 43848
subst 43845 43841 43684 43847 43849
addS 43684 0
law 43851
subst 43808 43842 43839 43850 43852
refl 43806
law 43854
subst 43840 43806 43839 43853 43855
= 41846 193
= 41845 1
* 12185 364
* 12188 512
= 43860 1
+ 364 43565
spec 35071 43565 35072
+ 33328 43565
+ 33326 43582
+ 1 43582
= 43865 43866
refl 43864
law 43868
subst 43867 33328 364 35028 43869
* 12188 1
* 364 1
+ 55 43872
= 43871 43873
spec 19198 127 19199
spec 43874 364 43875
subst 43861 43864 43862 43870 43876
subst 43861 43862 43684 43863 43877
= 41845 35229
refl 41810
law 43880
subst 43879 561 12185 12265 43881
subst 43858 43859 43684 43878 43882
refl 41811
law 43884
subst 43857 41810 43684 43883 43885
subst 43805 43839 43806 43856 43886
subst 43805 43806 43685 43838 43887
refl 43802
law 43889
subst 43804 41811 43685 43888 43890
= 43544 41851
spec 20013 1 20014
refl 43540
law 43894
subst 43892 8 13 43893 43895
subst 43683 43802 43686 43891 43896
subst 43683 43686 43580 43801 43897
refl 43541
law 43899
subst 43682 43540 43580 43898 43900
subst 43575 43581 43573 43681 43901
subst 43574 43541 43573 43902 43900
+ 43570 43693
+ 40193 127
+ 43584 43905
+ 17 43906
+ 43907 43696
= 43908 1
+ 33525 43569
+ 43566 43910
+ 1 43911
+ 5 43912
+ 813 43906
+ 43583 43914
+ 5 43915
+ 17 43916
= 43917 1
+ 5 43911
+ 1 43919
+ 17 43915
+ 5 43921
= 43922 8
= 43921 1
+ 5 43910
+ 43566 43925
+ 17 43914
+ 43583 43927
= 43928 43602
+ 17 43609
+ 813 25
= 43930 43931
spec 20025 33525 20026
spec 43932 43569 43933
refl 43926
law 43935
subst 43929 43925 43571 43934 43936
+ 17 43602
+ 43583 25
= 43938 43939
spec 20025 43566 20026
spec 43940 43910 43941
subst 43924 43926 43572 43937 43942
refl 43920
law 43944
subst 43923 43919 43572 43943 43945
spec 20025 1 20026
spec 32 43911 43947
subst 43918 43920 43573 43946 43948
+ 43569 43693
+ 5 43950
+ 43906 43696
+ 17 43952
= 43953 25
= 43952 1
+ 33525 43568
+ 43566 43956
+ 1 43957
+ 43567 43958
+ 813 43905
+ 43583 43960
+ 5 43961
+ 43584 43962
= 43963 1
+ 43567 43957
+ 1 43965
+ 43584 43961
+ 5 43967
= 43968 8
= 43967 1
+ 43567 43956
+ 43566 43971
+ 43584 43960
+ 43583 43973
= 43974 43602
+ 43584 43609
+ 43584 1
+ 813 43977
= 43976 43978
+ 43622 1
+ 5 43980
= 43625 43981
all 43982
spec 34 43567 4386
spec 43983 33525 43984
spec 43979 43568 43985
refl 43972
law 43987
subst 43975 43971 43910 43986 43988
+ 43584 43602
+ 43583 43977
= 43990 43991
spec 43983 43566 43984
spec 43992 43956 43993
subst 43970 43972 43911 43989 43994
refl 43966
law 43996
subst 43969 43965 43911 43995 43997
+ 43584 8
+ 5 43977
= 43999 44000
spec 43983 1 43984
spec 44001 43957 44002
subst 43964 43966 43912 43998 44003
+ 43568 43693
+ 43567 44005
+ 43905 43696
+ 43584 44007
= 44008 43977
= 44007 1
+ 33525 112
+ 43566 44011
+ 1 44012
+ 1054 44013
+ 813 127
+ 43583 44015
+ 5 44016
+ 40193 44017
= 44018 1
+ 1054 44012
+ 1 44020
+ 40193 44016
+ 5 44022
= 44023 8
= 44022 1
+ 1054 44011
+ 43566 44026
+ 40193 44015
+ 43583 44028
= 44029 43602
+ 40193 43609
+ 813 43618
= 44031 44032
+ 18563 8
+ 18563 1
+ 5 44035
= 44034 44036
all 44037
spec 34 1054 4386
spec 44038 33525 44039
spec 44033 112 44040
refl 44027
law 44042
subst 44030 44026 43956 44041 44043
+ 40193 43602
+ 43583 43618
= 44045 44046
spec 44038 43566 44039
spec 44047 44011 44048
subst 44025 44027 43957 44044 44049
refl 44021
law 44051
subst 44024 44020 43957 44050 44052
+ 40193 8
+ 5 43618
= 44054 44055
spec 44038 1 44039
spec 44056 44012 44057
subst 44019 44021 43958 44053 44058
+ 112 43693
+ 1054 44060
+ 127 43696
+ 40193 44062
= 44063 43618
= 44062 1
+ 112 43692
+ 1 44066
+ 127 43695
+ 5 44068
= 44069 8
= 44068 1
+ 112 33525
+ 43566 44072
+ 127 813
+ 43583 44074
= 44075 43602
spec 23805 33525 23806
refl 44073
law 44078
subst 44076 44072 44011 44077 44079
+ 127 43602
+ 43583 128
= 44081 44082
spec 23905 43566 23906
spec 44083 33525 44084
subst 44071 44073 44012 44080 44085
refl 44067
law 44087
subst 44070 44066 44012 44086 44088
spec 23905 1 23906
spec 20933 43692 44090
subst 44065 44067 44013 44089 44091
refl 44061
law 44093
subst 44064 44060 44013 44092 44094
+ 43905 1
+ 40193 128
= 44096 44097
+ 18563 5
+ 44099 1
= 44100 44034
all 44101
spec 23 1054 4386
spec 44102 112 44103
spec 44098 43693 44104
subst 44010 44061 44014 44095 44105
subst 44010 44014 43958 44059 44106
refl 44006
law 44108
subst 44009 44005 43958 44107 44109
+ 43906 1
+ 43584 44096
= 44111 44112
spec 43627 43568 43628
spec 44113 43693 44114
subst 43955 44006 43959 44110 44115
subst 43955 43959 43912 44004 44116
refl 43951
law 44118
subst 43954 43950 43912 44117 44119
+ 43907 1
+ 17 44111
= 44121 44122
spec 20102 43569 20103
spec 44123 43693 44124
subst 43909 43951 43913 44120 44125
subst 43909 43913 43573 43949 44126
+ 43570 42383
+ 43907 43557
= 44129 44121
= 43557 1
* 43685 1
* 43689 5
= 44133 1
* 43684 1
+ 55 44135
* 43688 5
+ 794 44137
= 44138 1
+ 1 44135
+ 5 44137
= 44141 8
= 44137 1
* 43565 1
+ 44144 43872
* 43582 5
* 512 5
+ 44146 44147
= 44148 1
+ 43566 43872
+ 43583 44147
= 44151 43602
* 512 1
= 44153 35229
spec 66 364 4386
spec 44154 1 44155
refl 44150
law 44157
subst 44152 43872 33525 44156 44158
+ 1 44147
= 44148 44160
= 44146 1
* 127 33525
* 364 813
= 44164 1
* 35190 364
* 1054 1
* 5 43872
= 44167 44168
spec 86 1 4386
spec 85 127 44170
spec 44169 364 44171
* 127 1
* 44173 364
* 364 5
* 44175 512
= 44176 35229
= 43872 33525
spec 66 127 4386
spec 44178 1 44179
refl 44174
law 44181
subst 44177 44173 35190 44180 44182
= 1 44176
* 44175 1
* 364 59
= 44185 44186
* 44147 1
* 512 59
= 44188 44189
all 44190
spec 86 127 4386
spec 44191 1 44192
spec 44187 364 44193
subst 44184 44174 44163 44194 44182
subst 44165 44174 44166 44183 44195
subst 44165 44166 43566 44172 44196
* 127 43872
* 364 44147
= 44199 43872
refl 44198
law 44201
subst 44200 43872 33525 44156 44202
* 43582 1
* 364 44153
= 44204 44205
spec 44191 364 44192
spec 44206 1 44207
subst 44162 44198 44163 44203 44208
subst 44162 44163 43566 44197 44209
refl 44145
law 44211
subst 44161 44144 43566 44210 44212
subst 44149 44150 43692 44159 44213
* 43688 1
+ 44204 44153
= 44215 44216
* 43830 1
* 43621 1
+ 44219 59
= 44218 44220
all 44221
spec 80 43565 4386
spec 44222 364 44223
spec 44217 1 44224
subst 44143 44145 43692 44214 44225
refl 44140
law 44227
subst 44142 44135 43692 44226 44228
+ 1 44137
= 44138 44230
spec 56 1 4386
refl 44136
law 44233
subst 44231 55 1 44232 44234
subst 44139 44140 43693 44229 44235
* 43689 1
+ 55 44215
= 44237 44238
spec 19198 43684 19199
spec 44239 1 44240
subst 44134 44136 43693 44236 44241
= 43557 64
subst 44243 41811 43685 43888 43560
subst 44131 44132 43693 44242 44244
refl 44128
law 44246
subst 44130 42383 43693 44245 44247
+ 1 43557
= 43563 44249
= 43554 1
= 43554 23432
= 43553 1
= 43553 70
refl 43547
law 44255
subst 44254 41811 43685 43888 44256
subst 44253 43719 43577 43753 44257
refl 43548
law 44259
subst 44252 43547 43577 44258 44260
subst 44251 43605 43570 43639 44261
+ 43548 42383
refl 44263
law 44264
subst 44250 43548 43570 44262 44265
subst 43564 44128 43904 44248 44266
subst 43564 43904 43573 44127 44267
subst 43564 43573 43541 43903 44268
subst 43556 42383 17 43562 44269
subst 43546 43548 512 43552 44270
mp 43542 43543 44271
intro 44272
mp 43539 4386 44273
intro 44274
gen 44275
mp 43533 4386 44276
intro 44277
dne 44278
mp 43530 4386 44279
intro 44280
gen 44281
mp 465 43526 44282
intro 44283
dne 44284
mp 479 43520 44285
intro 44286
intro 44287
intro 44288
gen 44289
gen 44290
gen 44291
gen 44292
gen 44293
mp 489 43513 44294
intro 44295
* 127 112
+ 44297 17
* 666 44298
+ 112 44299
= 44300 1
* 1 1127
* 17 112
* 1 44303
* 112 112
* 17 44305
* 1 44306
+ 17 44303
+ 5 44308
+ 44307 44309
+ 44304 44310
+ 44302 44311
+ 64 44312
* 5 44298
+ 44314 112
* 44315 561
+ 44316 17
= 1 44317
= 44317 1
+ 44307 44308
+ 44304 44320
+ 44302 44321
+ 64 44322
+ 44323 5
* 5 17
* 5 39243
* 112 127
* 5 44327
* 127 127
* 112 44329
* 5 44330
+ 112 44327
+ 44331 44332
+ 44328 44333
+ 44326 44334
+ 44325 44335
+ 44336 17
= 44337 1
+ 44322 5
+ 64 44339
+ 44335 17
+ 44325 44341
+ 44325 1
= 44342 44343
= 44341 1
+ 44321 5
+ 44302 44346
+ 44334 17
+ 44326 44348
+ 44326 1
= 44349 44350
= 44348 1
+ 44320 5
+ 44304 44353
+ 44333 17
+ 44328 44355
+ 44328 1
= 44356 44357
= 44355 1
+ 44308 5
+ 44307 44360
+ 44332 17
+ 44331 44362
+ 44331 1
= 44363 44364
= 44362 1
+ 5 44303
+ 17 44367
+ 112 25
+ 17 113
= 44369 44370
spec 20934 5 20935
spec 44371 44303 44372
+ 44303 5
+ 17 44374
+ 44327 17
+ 112 44376
= 44377 113
+ 44327 1
+ 1 44327
= 44379 44380
spec 15 44303 4386
spec 44381 5 44382
refl 44375
law 44384
subst 44378 44374 44367 44383 44385
+ 44332 1
+ 112 44379
= 44387 44388
spec 20982 44303 20983
spec 44389 5 44390
subst 44366 44375 44368 44386 44391
subst 44366 44368 44309 44373 44392
refl 44361
law 44394
subst 44365 44360 44309 44393 44395
+ 44333 1
+ 44331 44387
= 44397 44398
* 364 364
* 127 44400
* 17 44401
+ 44402 5
+ 44403 1
+ 44402 8
= 44404 44405
all 44406
spec 23 44307 4386
spec 44407 44308 44408
spec 44399 5 44409
subst 44359 44361 44310 44396 44410
refl 44354
law 44412
subst 44358 44353 44310 44411 44413
+ 44334 1
+ 44328 44397
= 44415 44416
* 17 43565
+ 44418 5
+ 44419 1
+ 44418 8
= 44420 44421
all 44422
spec 23 44304 4386
spec 44423 44320 44424
spec 44417 5 44425
subst 44352 44354 44311 44414 44426
refl 44347
law 44428
subst 44351 44346 44311 44427 44429
+ 44335 1
+ 44326 44415
= 44431 44432
* 17 1023
+ 44434 5
+ 44435 1
+ 44434 8
= 44436 44437
all 44438
spec 23 44302 4386
spec 44439 44321 44440
spec 44433 5 44441
subst 44345 44347 44312 44430 44442
refl 44340
law 44444
subst 44344 44339 44312 44443 44445
+ 44336 1
+ 44325 44431
= 44447 44448
+ 44374 1
+ 44303 8
= 44450 44451
all 44452
spec 23 64 4386
spec 44453 44322 44454
spec 44449 5 44455
subst 44338 44340 44313 44446 44456
= 44317 42
= 44316 1
+ 44304 17
+ 64 44460
* 44461 20916
+ 44328 112
+ 44325 44463
* 44464 12185
= 44465 1
+ 64 44302
+ 44467 44321
+ 44325 44326
+ 44469 1
+ 44325 44350
= 44470 44471
spec 44453 44302 44454
spec 44472 44321 44473
* 64 20916
* 44460 20916
+ 44475 44476
* 44325 12185
* 44463 12185
+ 44478 44479
= 44480 1
+ 44467 44476
+ 44469 44479
= 44483 44470
= 44479 1
+ 44304 44307
+ 44486 44308
+ 44328 44331
+ 44488 1
+ 44328 44364
= 44489 44490
spec 44423 44307 44424
spec 44491 44308 44492
* 44304 20916
* 17 20916
+ 44494 44495
* 44328 12185
* 112 12185
+ 44497 44498
= 44499 1
+ 44486 44495
+ 44488 44498
= 44502 44489
= 44498 1
+ 19918 44303
* 112 51
+ 44506 44327
= 44507 44380
spec 53 17 4386
refl 44505
law 44510
subst 44508 19918 17 44509 44511
* 112 216
+ 44506 292
= 44513 44514
* 127 8
* 127 5
+ 44517 44173
= 44516 44518
all 44519
spec 74 17 4386
spec 44520 51 44521
spec 44515 112 44522
subst 44504 44505 44308 44512 44523
refl 44501
law 44525
subst 44503 44495 44308 44524 44526
+ 1 44498
= 44499 44528
= 44497 1
* 44304 51
* 44304 112
+ 44531 44532
* 44328 51
* 44328 127
+ 44534 44535
= 44536 1
+ 44304 44532
+ 44328 44535
= 44539 44357
= 44535 1
* 44303 112
* 1 44542
* 44327 127
* 5 44544
= 44545 59
* 44327 1
* 112 44173
= 44547 44548
* 44517 1
* 127 59
= 44550 44551
all 44552
spec 86 17 4386
spec 44553 112 44554
spec 44549 112 44555
refl 44543
law 44557
subst 44546 44542 44306 44556 44558
* 44328 1
* 5 44547
= 44560 44561
spec 85 44303 44170
spec 44562 112 44563
subst 44541 44543 44307 44559 44564
refl 44538
law 44566
subst 44540 44532 44307 44565 44567
+ 1 44535
= 44536 44569
spec 53 44304 4386
refl 44533
law 44572
subst 44570 44531 44304 44571 44573
subst 44537 44538 44486 44568 44574
* 44328 216
+ 44534 44560
= 44576 44577
* 44418 8
* 44418 5
* 44418 1
+ 44580 44581
= 44579 44582
all 44583
spec 74 44304 4386
spec 44584 51 44585
spec 44578 112 44586
subst 44530 44533 44486 44575 44587
refl 44496
law 44589
subst 44529 44494 44486 44588 44590
subst 44500 44501 44487 44527 44591
* 44463 1
+ 44560 292
= 44593 44594
* 44419 1
+ 44581 59
= 44596 44597
all 44598
spec 80 44304 4386
spec 44599 17 44600
spec 44595 20916 44601
subst 44485 44496 44487 44592 44602
subst 44485 44487 44321 44493 44603
refl 44482
law 44605
subst 44484 44476 44321 44604 44606
+ 1 44479
= 44480 44608
= 44478 1
* 64 51
* 64 112
+ 44611 44612
* 44325 51
* 44325 127
+ 44614 44615
= 44616 1
+ 64 44612
+ 44325 44615
= 44619 44343
* 44325 1
* 5 70
= 44621 44622
spec 85 5 44170
spec 44623 112 44624
refl 44618
law 44626
subst 44620 44612 44302 44625 44627
+ 1 44615
= 44616 44629
spec 53 64 4386
refl 44613
law 44632
subst 44630 44611 64 44631 44633
subst 44617 44618 44467 44628 44634
* 44325 216
+ 44614 44621
= 44636 44637
* 44303 8
* 44303 5
* 44303 1
+ 44640 44641
= 44639 44642
all 44643
spec 74 64 4386
spec 44644 51 44645
spec 44638 112 44646
subst 44610 44613 44467 44635 44647
refl 44477
law 44649
subst 44609 44475 44467 44648 44650
subst 44481 44482 44468 44607 44651
* 44464 1
+ 44621 44593
= 44653 44654
* 44374 1
+ 44641 59
= 44656 44657
all 44658
spec 80 64 4386
spec 44659 44460 44660
spec 44655 20916 44661
subst 44466 44477 44468 44652 44662
subst 44466 44468 44323 44474 44663
* 44461 222
* 44464 561
= 44666 44653
refl 44665
law 44668
subst 44667 222 20916 23880 44669
= 44316 35383
= 44315 1
+ 64 44304
+ 44673 17
+ 44325 44328
+ 44675 1
+ 44325 44357
= 44676 44677
spec 44453 44304 44454
spec 44678 17 44679
= 44315 20959
= 44314 1
* 1 44367
* 5 25
+ 44325 59
= 44684 44685
spec 73 5 43771
spec 44686 44303 44687
= 44314 59
= 44298 1
= 44298 42
= 44173 35190
spec 66 112 4386
spec 44692 17 44693
refl 445
law 44695
subst 44691 348 44303 44694 44696
subst 44690 44374 44367 44383 44697
refl 448
law 44699
subst 44689 445 44367 44698 44700
subst 44682 44683 44673 44688 44701
refl 449
law 44703
subst 44681 448 44673 44702 44704
subst 44672 44674 44461 44680 44705
refl 450
law 44707
subst 44671 449 44461 44706 44708
subst 44459 44665 44462 44670 44709
subst 44459 44462 44323 44664 44710
refl 451
law 44712
subst 44458 450 44323 44711 44713
subst 44319 44324 44313 44457 44714
subst 44318 451 44313 44715 44713
+ 44307 44367
+ 44304 44717
+ 44302 44718
+ 64 44719
+ 17 44720
+ 17 44327
+ 44331 44722
+ 44328 44723
+ 44326 44724
+ 44325 44725
+ 112 44726
= 44727 1
+ 17 44719
+ 64 44729
+ 112 44725
+ 44325 44731
= 44732 44343
= 44731 1
+ 17 44718
+ 44302 44735
+ 112 44724
+ 44326 44737
= 44738 44350
= 44737 1
+ 17 44717
+ 44304 44741
+ 112 44723
+ 44328 44743
= 44744 44357
= 44743 1
+ 44307 44368
+ 112 44722
+ 44331 44748
= 44749 44364
refl 44747
law 44751
subst 44750 44368 44309 44373 44752
+ 112 44364
+ 44331 113
= 44754 44755
spec 20934 44307 20935
spec 44756 44367 44757
subst 44746 44747 44310 44753 44758
refl 44742
law 44760
subst 44745 44741 44310 44759 44761
+ 112 44357
+ 44328 113
= 44763 44764
spec 20934 44304 20935
spec 44765 44717 44766
subst 44740 44742 44311 44762 44767
refl 44736
law 44769
subst 44739 44735 44311 44768 44770
+ 112 44350
+ 44326 113
= 44772 44773
spec 20934 44302 20935
spec 44774 44718 44775
subst 44734 44736 44312 44771 44776
refl 44730
law 44778
subst 44733 44729 44312 44777 44779
+ 112 44343
+ 44325 113
= 44781 44782
spec 20934 64 20935
spec 44783 44719 44784
subst 44728 44730 44313 44780 44785
= 44300 113
= 44299 1
+ 1 966
+ 51 44789
* 44790 44367
+ 5 39047
+ 51 44792
* 44793 44722
= 44794 1
+ 44302 44486
+ 64 44796
+ 44367 44797
+ 44326 44488
+ 44325 44799
+ 44722 44800
= 44801 1
+ 44307 44303
+ 44304 44803
+ 44302 44804
+ 64 44805
+ 5 44806
+ 44331 44327
+ 44328 44808
+ 44326 44809
+ 44325 44810
+ 17 44811
= 44812 1
+ 5 44805
+ 64 44814
+ 17 44810
+ 44325 44816
= 44817 44343
= 44816 1
+ 5 44804
+ 44302 44820
+ 17 44809
+ 44326 44822
= 44823 44350
= 44822 1
+ 5 44803
+ 44304 44826
+ 17 44808
+ 44328 44828
= 44829 44357
+ 17 44364
+ 44331 25
= 44831 44832
spec 20025 44307 20026
spec 44833 44303 44834
refl 44827
law 44836
subst 44830 44826 44717 44835 44837
+ 17 44357
+ 44328 25
= 44839 44840
spec 20025 44304 20026
spec 44841 44803 44842
subst 44825 44827 44718 44838 44843
refl 44821
law 44845
subst 44824 44820 44718 44844 44846
+ 17 44350
+ 44326 25
= 44848 44849
spec 20025 44302 20026
spec 44850 44804 44851
subst 44819 44821 44719 44847 44852
refl 44815
law 44854
subst 44818 44814 44719 44853 44855
+ 17 44343
+ 44325 25
= 44857 44858
spec 20025 64 20026
spec 44859 44805 44860
subst 44813 44815 44720 44856 44861
+ 44303 44797
+ 5 44863
+ 44327 44800
+ 17 44865
= 44866 25
= 44865 1
+ 44303 44796
+ 64 44869
+ 44327 44799
+ 44325 44871
= 44872 44343
= 44871 1
+ 44303 44486
+ 44302 44875
+ 44327 44488
+ 44326 44877
= 44878 44350
= 44877 1
+ 44303 44307
+ 44304 44881
+ 44327 44331
+ 44328 44883
= 44884 44357
spec 44381 44307 44382
refl 44882
law 44887
subst 44885 44881 44803 44886 44888
+ 44327 44357
+ 44328 44379
= 44890 44891
+ 43565 8
+ 43565 1
+ 5 44894
= 44893 44895
all 44896
spec 34 44303 4386
spec 44897 44304 44898
spec 44892 44307 44899
subst 44880 44882 44804 44889 44900
refl 44876
law 44902
subst 44879 44875 44804 44901 44903
+ 44327 44350
+ 44326 44379
= 44905 44906
spec 44897 44302 44898
spec 44907 44486 44908
subst 44874 44876 44805 44904 44909
refl 44870
law 44911
subst 44873 44869 44805 44910 44912
+ 44327 44343
+ 44325 44379
= 44914 44915
spec 44897 64 44898
spec 44916 44796 44917
subst 44868 44870 44806 44913 44918
refl 44864
law 44920
subst 44867 44863 44806 44919 44921
+ 44722 1
+ 17 44379
= 44923 44924
spec 20102 44303 20103
spec 44925 44797 44926
subst 44802 44864 44807 44922 44927
subst 44802 44807 44720 44862 44928
* 51 44367
* 44789 44367
+ 44930 44931
* 51 44722
* 44792 44722
+ 44933 44934
= 44935 1
+ 44367 44931
+ 44722 44934
= 44938 44923
= 44934 1
+ 44302 44307
+ 44673 44941
+ 44326 44331
+ 44675 44943
= 44944 1
+ 44304 44941
+ 64 44946
+ 44328 44943
+ 44325 44948
= 44949 44343
+ 44328 44350
+ 44326 44357
= 44951 44952
+ 44418 1
+ 5 44954
= 44421 44955
all 44956
spec 34 44304 4386
spec 44957 44302 44958
spec 44953 44307 44959
refl 44947
law 44961
subst 44950 44946 44796 44960 44962
spec 44678 44941 44679
subst 44945 44947 44797 44963 44964
* 966 44367
+ 44683 44966
* 5 44722
* 39047 44722
+ 44968 44969
= 44970 1
+ 44673 44966
+ 44675 44969
= 44973 44676
= 44969 1
* 966 5
* 966 44303
+ 44976 44977
* 39047 17
* 39047 44327
+ 44979 44980
= 44981 1
+ 44302 44977
+ 44326 44980
= 44984 44350
= 44980 1
* 112 44303
* 1 44987
* 127 44327
* 5 44989
= 44990 59
= 44989 1
* 348 112
* 44297 127
= 44994 35190
refl 44993
law 44996
subst 44995 348 44303 44694 44997
= 1 44994
* 44297 1
* 127 292
= 45000 45001
all 44187
spec 86 112 4386
spec 45003 17 45004
spec 45002 112 45005
subst 44999 44993 44987 45006 44997
subst 44992 44993 44542 44998 45007
subst 44992 44542 44306 44556 45008
refl 44988
law 45010
subst 44991 44987 44306 45009 45011
* 39047 1
* 5 44173
= 45013 45014
spec 85 112 44170
spec 45015 44303 45016
subst 44986 44988 44307 45012 45017
refl 44983
law 45019
subst 44985 44977 44307 45018 45020
+ 1 44980
= 44981 45022
= 44979 1
* 1 148
* 5 146
= 45026 59
spec 44692 5 44693
refl 45025
law 45029
subst 45027 148 1127 45028 45030
spec 45015 5 45016
subst 45024 45025 44302 45031 45032
refl 44978
law 45034
subst 45023 44976 44302 45033 45035
subst 44982 44983 44941 45021 45036
* 39047 25
+ 44979 45013
= 45038 45039
* 17 364
* 45041 8
* 45041 5
* 45041 1
+ 45043 45044
= 45042 45045
all 45046
spec 74 966 4386
spec 45047 5 45048
spec 45040 44303 45049
subst 44975 44978 44941 45037 45050
refl 44972
law 45052
subst 44974 44966 44941 45051 45053
+ 1 44969
= 44970 45055
refl 44967
law 45057
subst 45056 44683 44673 44688 45058
subst 44971 44972 44942 45054 45059
* 44792 1
+ 59 45013
= 45061 45062
spec 79 966 43797
spec 45063 44367 45064
subst 44940 44967 44942 45060 45065
subst 44940 44942 44797 44965 45066
refl 44937
law 45068
subst 44939 44931 44797 45067 45069
+ 1 44934
= 44935 45071
= 44933 1
* 51 44303
+ 794 45074
* 51 44327
+ 20155 45076
= 45077 1
+ 5 45074
+ 17 45076
= 45080 25
spec 56 44303 4386
refl 45079
law 45083
subst 45081 45074 44303 45082 45084
+ 1 45076
= 45077 45086
refl 45075
law 45088
subst 45087 794 5 20161 45089
subst 45078 45079 44367 45085 45090
* 51 25
+ 20155 55
= 45092 45093
spec 19178 5 19179
spec 45094 44303 45095
subst 45073 45075 44367 45091 45096
refl 44932
law 45098
subst 45072 44930 44367 45097 45099
subst 44936 44937 44798 45070 45100
* 44793 1
+ 55 45061
= 45102 45103
spec 19198 44789 19199
spec 45104 44367 45105
subst 44795 44932 44798 45101 45106
subst 44795 44798 44720 44929 45107
* 44790 445
* 44793 44298
= 45110 45102
refl 45109
law 45112
subst 45111 445 44367 44698 45113
* 1 44298
= 44299 45115
= 666 1
+ 44789 51
+ 44792 51
= 45119 1
+ 51 966
+ 1 45121
+ 5 216
= 45123 12229
spec 34 1 4386
spec 33 51 45125
spec 45124 966 45126
+ 966 51
+ 1 45128
+ 39047 51
+ 5 45130
= 45131 8
+ 39047 1
+ 1 39047
= 45133 45134
spec 15 966 4386
spec 45135 51 45136
refl 45129
law 45138
subst 45132 45128 45121 45137 45139
+ 44792 1
+ 5 45133
= 45141 45142
spec 22 966 43678
spec 45143 51 45144
subst 45120 45129 45122 45140 45145
subst 45120 45122 44790 45127 45146
s 44789
= 1 45119
+ 44789 0
s 45150
+ 44792 0
s 45152
= 45153 193
add0 44789
law 45155
refl 45151
law 45157
subst 45154 45150 44789 45156 45158
addS 44789 0
law 45160
subst 45120 45151 45148 45159 45161
refl 45118
law 45163
subst 45149 45118 45148 45162 45164
= 666 193
= 568 1
* 20916 1
* 12185 5
= 45169 1
+ 55 292
+ 794 44517
= 45172 1
+ 1 292
+ 5 44517
= 45175 8
spec 44692 1 44693
refl 45174
law 45178
subst 45176 292 966 45177 45179
+ 1 44517
= 45172 45181
refl 45171
law 45183
subst 45182 55 1 44232 45184
subst 45173 45174 44789 45180 45185
* 12185 1
+ 55 44173
= 45187 45188
spec 19198 112 19199
spec 45189 1 45190
subst 45170 45171 44789 45186 45191
= 568 64
refl 227
law 45194
subst 45193 222 20916 23880 45195
subst 45167 45168 44789 45192 45196
refl 444
law 45198
subst 45166 227 44789 45197 45199
subst 45117 45148 45118 45165 45200
subst 45117 45118 44790 45147 45201
refl 446
law 45203
subst 45116 444 44790 45202 45204
subst 44788 45109 44791 45114 45205
subst 44788 44791 44720 45108 45206
refl 447
law 45208
subst 44787 446 44720 45207 45209
subst 44301 44721 44313 44786 45210
subst 44301 44313 451 44716 45211
gen 45212
gen 45213
gen 45214
gen 45215
mp 456 44296 45216
intro 45217
imp 423 43104
all 45219
imp 45220 89
all 45221
imp 45222 89
imp 204 45223
all 45224
spec 45224 1 4386
spec 92 1 4386
mp 92 45226 45227
intro 45228
imp 226 43104
all 45230
imp 45231 89
all 45232
imp 45233 89
imp 379 45234
imp 45224 45235
all 45236
imp 4882 434
all 45238
imp 45239 89
all 45240
imp 45241 89
imp 97 45242
ind 45224
* 6 112
s 45245
* 45246 1
* 242 0
s 45248
= 45247 45249
imp 45250 89
all 45251
imp 45252 89
imp 4882 45253
all 45254
spec 45240 0 4386
spec 181 1 4386
imp 97 186
imp 812 45258
spec 16354 0 16355
spec 45259 1 45260
mp 4882 45261 4386
spec 97 1 4386
mp 97 45262 45263
mp 180 45257 45264
intro 45265
dne 45266
intro 45267
gen 45268
mp 45255 45256 45269
intro 45270
intro 45271
mp 45243 45244 45272
mp 379 21797 4386
mp 204 4386 45274
* 41846 17
s 45276
= 43114 45277
imp 45278 89
all 45279
imp 45280 89
imp 7161 45281
all 45282
imp 45283 89
all 45284
imp 45285 89
* 384 5
= 45287 43316
imp 45288 89
all 45289
imp 45290 89
imp 45291 89
all 45292
= 113 112
imp 45294 89
all 45295
imp 45296 89
* 514 5
= 45298 43327
imp 45299 89
all 45300
imp 45301 89
imp 45302 89
all 45303
imp 45304 89
imp 15466 45305
imp 43255 45306
imp 41844 45307
imp 41837 45308
imp 27410 41894
imp 283 45310
all 45311
* 685 5
s 43352
= 45313 45314
imp 45315 89
all 45316
imp 45317 89
imp 45318 89
all 45319
imp 45320 89
imp 379 45321
imp 41971 45322
imp 45312 45323
imp 41890 45324
all 45325
= 216 519
imp 45327 89
all 45328
imp 45329 89
= 59 690
imp 45331 89
all 45332
imp 45333 89
imp 363 45334
imp 283 45335
all 45336
* 734 5
* 36783 1
s 45339
= 45338 45340
imp 45341 89
all 45342
imp 45343 89
imp 45344 89
all 45345
imp 45346 89
imp 379 45347
imp 375 45348
imp 45337 45349
imp 45330 45350
all 45351
all 45352
spec 400 112 4386
spec 45353 17 45354
spec 45326 17 45355
spec 45309 5 45356
mp 359 45357 4386
mp 371 45358 4386
spec 92 17 4386
mp 45297 45359 45360
mp 756 45361 4386
* 43453 17
s 45363
= 43481 45364
imp 45365 89
all 45366
imp 45367 89
imp 7180 45368
all 45369
imp 45370 89
all 45371
imp 45372 89
* 34937 1
* 42131 17
s 45375
= 45374 45376
imp 45377 89
all 45378
imp 45379 89
imp 7397 45380
all 45381
imp 45382 89
all 45383
imp 45384 89
* 127 45364
+ 45386 17
* 43453 45387
s 45388
= 43481 45389
imp 45390 89
all 45391
imp 45392 89
imp 7180 45393
all 45394
* 17 43316
+ 45396 1
spec 45383 45397 4386
* 734 1
= 45399 5
imp 45400 89
all 45401
imp 45402 89
s 43557
* 43163 45404
* 112 45404
+ 45406 5
* 41846 45407
s 45408
= 1 45389
* 43453 1
s 45411
* 127 45412
+ 45413 1
* 43453 45414
s 45415
* 43455 45412
= 45416 45417
* 42131 1
s 45419
* 5 45420
+ 45421 1
* 42131 45422
s 45423
* 42131 5
s 45425
* 45426 45420
= 45424 45427
all 45428
spec 411 41846 4386
spec 45429 112 45430
spec 45418 5 45431
refl 45409
law 45433
subst 45410 45409 45405 45432 45434
* 43455 45364
= 43481 45436
imp 45437 89
all 45438
imp 45439 89
* 42131 364
s 45441
= 45399 45442
imp 45443 89
all 45444
imp 45445 89
* 45442 5
= 45399 45447
imp 45448 89
all 45449
imp 45450 89
imp 45446 45451
= 43407 17
imp 45453 89
all 45454
imp 45455 89
= 43407 69
imp 45457 89
all 45458
imp 45459 89
imp 45456 45460
all 45461
* 193 512
s 45463
spec 303 45464 4386
spec 45462 43163 45465
spec 45452 45404 45466
= 45374 45442
imp 45468 89
all 45469
imp 45470 89
imp 2008 45471
spec 45472 1 4386
spec 209 127 43053
spec 305 127 32835
mp 7180 45475 4386
mp 27167 45474 45476
mp 26099 45477 4386
mp 1736 45473 45478
mp 43485 45467 45479
mp 45440 4386 45480
intro 45481
* 42131 112
s 45483
* 45442 45484
= 45374 45485
imp 45486 89
all 45487
imp 45488 89
* 864 690
s 45490
* 45491 1
= 45492 5
imp 45493 89
all 45494
imp 45495 89
* 45404 43163
= 1 45436
* 43455 1
* 1 43455
= 45499 45500
spec 66 43163 4386
spec 45501 45404 45502
refl 45405
law 45504
subst 45498 45405 45497 45503 45505
* 41055 1
= 45507 45364
imp 45508 89
all 45509
imp 45510 89
= 45492 45484
imp 45512 89
all 45513
imp 45514 89
* 45484 5
= 45492 45516
imp 45517 89
all 45518
imp 45519 89
imp 45515 45520
* 1091 739
s 45522
* 45523 1
= 45524 17
imp 45525 89
all 45526
imp 45527 89
= 45524 69
imp 45529 89
all 45530
imp 45531 89
imp 45528 45532
all 45533
spec 303 37906 4386
spec 45534 45404 45535
spec 45521 43163 45536
* 37906 17
= 45538 45404
spec 45509 17 4386
mp 45539 45540 4386
intro 45541
mp 45511 45537 45542
subst 45496 45497 45405 45506 45543
subst 45489 127 1 26105 45544
mp 45440 4386 45545
intro 45546
mp 26099 45482 45547
intro 45548
dne 45549
subst 45403 45405 45409 45435 45550
intro 45551
gen 45552
mp 45395 45398 45553
intro 45554
mp 45385 4386 45555
intro 45556
gen 45557
mp 45290 4386 45558
intro 45559
dne 45560
mp 45373 4386 45561
intro 45562
gen 45563
mp 45293 45362 45564
intro 45565
dne 45566
mp 45286 4386 45567
intro 45568
gen 45569
mp 45222 45275 45570
intro 45571
dne 45572
intro 45573
intro 45574
gen 45575
mp 45237 45273 45576
mp 45225 45229 45577
intro 45578
intro 45579
gen 45580
gen 45581
mp 443 45218 45582
intro 45583
s 148
* 17 45585
+ 45586 5
* 112 45587
s 45588
= 45589 1
* 17 17
* 5 45591
* 1 45592
+ 18500 44325
+ 45593 45594
+ 51 45595
s 348
* 45597 45585
= 1 45598
= 45598 1
+ 51 44325
+ 51 18500
* 45601 45602
+ 51 44303
+ 51 1127
* 45604 45605
= 45606 1
+ 45593 44325
+ 45602 45608
* 5 44306
+ 45610 44303
+ 45605 45611
= 45612 1
+ 18500 45608
+ 51 45614
+ 1127 45611
+ 51 45616
= 45617 216
+ 45610 1
+ 1127 45619
+ 1127 1
+ 45610 45621
= 45620 45622
+ 39243 8
+ 39243 1
+ 5 45625
= 45624 45626
all 45627
spec 34 18500 4386
spec 45628 45593 45629
spec 45623 44325 45630
refl 45615
law 45632
subst 45618 45614 45595 45631 45633
+ 45605 1
+ 51 45621
= 45635 45636
spec 12231 18500 12232
spec 45637 45608 45638
subst 45613 45615 45596 45634 45639
* 51 45602
* 44325 45602
+ 45641 45642
* 51 45605
* 44303 45605
+ 45644 45645
= 45646 1
+ 45602 45642
+ 45605 45645
= 45649 45635
= 45645 1
+ 44325 45593
+ 44303 1
+ 1 44303
= 45653 45654
spec 15 44325 4386
spec 45655 45593 45656
* 44325 18500
+ 44614 45658
* 44303 51
* 44303 1127
+ 45660 45661
= 45662 1
+ 44325 45658
+ 44303 45661
= 45665 45653
= 45661 1
* 1 45591
* 5 45668
* 5 44305
* 17 45670
= 45671 1
* 64 45591
spec 44623 45591 44624
* 59 45591
* 69 44305
* 1 44305
= 45676 45677
= 70 18500
spec 66 5 4386
spec 45679 1 45680
refl 45675
law 45682
subst 45678 59 64 45681 45683
= 1 45676
* 148 1
* 112 59
= 45686 45687
all 45688
spec 86 5 4386
spec 45689 1 45690
spec 84 45591 45691
subst 45685 45675 45669 45692 45683
subst 45672 45675 45673 45684 45693
subst 45672 45673 45593 45674 45694
* 17 18500
* 5 45696
* 112 1127
* 17 45698
= 45699 70
= 45698 1
* 18500 17
* 1127 1
* 5 292
= 45703 45704
spec 85 17 44170
spec 45705 17 45706
* 70 17
* 148 112
= 45709 966
= 292 966
spec 66 17 4386
spec 45711 1 45712
refl 45708
law 45714
subst 45710 70 18500 45713 45715
= 1 45709
spec 44553 1 44554
spec 45688 17 45718
subst 45717 45708 45696 45719 45715
subst 45701 45708 45702 45716 45720
subst 45701 45702 45668 45707 45721
refl 45697
law 45723
subst 45700 45696 45668 45722 45724
* 17 292
= 44641 45726
spec 45689 17 45690
spec 45727 18500 45728
subst 45667 45697 45669 45725 45729
subst 45667 45669 45593 45695 45730
refl 45664
law 45732
subst 45666 45658 45593 45731 45733
+ 1 45661
= 45662 45735
spec 53 44325 4386
refl 45659
law 45738
subst 45736 44614 44325 45737 45739
subst 45663 45664 45652 45734 45740
* 44303 216
+ 45660 44641
= 45742 45743
* 44327 8
* 44327 5
+ 45746 44547
= 45745 45747
all 45748
spec 74 44325 4386
spec 45749 51 45750
spec 45744 18500 45751
subst 45651 45659 45652 45741 45752
subst 45651 45652 45608 45657 45753
refl 45648
law 45755
subst 45650 45642 45608 45754 45756
+ 1 45645
= 45646 45758
= 45644 1
* 51 18500
+ 19157 45761
* 51 1127
+ 19157 45763
= 45764 1
+ 51 45761
+ 51 45763
= 45767 216
spec 56 18500 4386
refl 45766
law 45770
subst 45768 45761 18500 45769 45771
+ 1 45763
= 45764 45773
refl 45762
law 45775
subst 45774 19157 51 19162 45776
subst 45765 45766 45602 45772 45777
spec 19174 18500 19180
subst 45760 45762 45602 45778 45779
refl 45643
law 45781
subst 45759 45641 45602 45780 45782
subst 45647 45648 45609 45757 45783
* 45604 1
+ 55 44641
= 45785 45786
spec 19198 44325 19199
spec 45787 45602 45788
subst 45607 45643 45609 45784 45789
subst 45607 45609 45596 45640 45790
* 45601 402
* 45604 45585
= 45793 45785
= 45585 1
+ 18500 51
+ 1 1127
= 45621 45797
spec 15 18500 4386
spec 45798 51 45799
s 18500
+ 1127 51
= 1 45802
= 45802 1
+ 18500 0
s 45805
+ 1127 0
s 45807
= 45808 193
add0 18500
law 45810
refl 45806
law 45812
subst 45809 45805 18500 45811 45813
addS 18500 0
law 45815
subst 45804 45806 45801 45814 45816
refl 45796
law 45818
subst 45803 45796 45801 45817 45819
= 45585 193
refl 402
law 45822
subst 45821 70 18500 45713 45823
subst 45795 45801 45796 45820 45824
subst 45795 45796 45602 45800 45825
refl 45792
law 45827
subst 45794 402 45602 45826 45828
* 1 45585
= 45598 45830
= 45597 1
+ 44325 51
spec 45655 51 45656
s 44325
+ 44303 51
= 1 45836
= 45836 1
+ 44325 0
s 45839
+ 44303 0
s 45841
= 45842 193
add0 44325
law 45844
refl 45840
law 45846
subst 45843 45839 44325 45845 45847
addS 44325 0
law 45849
subst 45838 45840 45835 45848 45850
refl 45833
law 45852
subst 45837 45833 45835 45851 45853
= 45597 193
spec 45711 5 45712
refl 407
law 45857
subst 45855 69 44325 45856 45858
subst 45832 45835 45833 45854 45859
subst 45832 45833 45601 45834 45860
refl 408
law 45862
subst 45831 407 45601 45861 45863
subst 45600 45792 45603 45829 45864
subst 45600 45603 45596 45791 45865
subst 45599 408 45596 45866 45863
+ 45595 51
+ 1127 44303
+ 45610 45869
+ 45870 51
= 45871 1
+ 51 45594
+ 45593 45873
+ 45610 216
+ 51 45619
= 45875 45876
* 17 44330
+ 45878 8
+ 45878 1
+ 5 45880
= 45879 45881
all 45882
spec 34 45593 4386
spec 45883 51 45884
spec 45877 45594 45885
+ 45594 51
+ 45593 45887
+ 45869 51
+ 45610 45889
= 45890 45619
= 45889 1
+ 18500 45601
+ 1127 216
= 45894 45636
spec 45628 51 45629
spec 45895 44325 45896
+ 18500 45833
+ 1127 45836
= 45899 45621
refl 45898
law 45901
subst 45900 45833 45601 45834 45902
+ 45869 1
+ 1127 45653
= 45904 45905
+ 39243 5
+ 45907 1
= 45908 45624
all 45909
spec 23 18500 4386
spec 45910 44325 45911
spec 45906 51 45912
subst 45892 45898 45893 45903 45913
subst 45892 45893 45873 45897 45914
refl 45888
law 45916
subst 45891 45887 45873 45915 45917
+ 45870 1
+ 45610 45904
= 45919 45920
+ 45878 5
+ 45922 1
= 45923 45879
all 45924
spec 23 45593 4386
spec 45925 45594 45926
spec 45921 51 45927
subst 45872 45888 45874 45918 45928
subst 45872 45874 45596 45886 45929
s 45595
= 1 45871
+ 45595 0
s 45933
+ 45870 0
s 45935
= 45936 193
add0 45595
law 45938
refl 45934
law 45940
subst 45937 45933 45595 45939 45941
addS 45595 0
law 45943
subst 45872 45934 45931 45942 45944
refl 45868
law 45946
subst 45932 45868 45931 45945 45947
= 45589 193
= 45588 1
* 1 44325
+ 45951 5
+ 1 45952
* 17 45953
* 5 44303
+ 45955 17
+ 5 45956
* 112 45957
= 45958 1
* 17 45952
+ 70 45960
* 112 45956
+ 148 45962
= 45963 1
+ 18500 45960
+ 1127 45962
= 45966 45621
= 45962 1
* 17 45951
+ 45969 69
* 112 45955
+ 45971 348
= 45972 1
+ 45593 69
+ 45610 348
= 45975 45619
refl 45974
law 45977
subst 45976 69 44325 45856 45978
+ 1 348
= 45972 45980
= 45971 1
* 17 44325
* 1 45983
* 5 44987
= 45985 59
= 44987 1
* 44325 17
spec 45727 17 45728
* 69 17
= 44993 966
refl 45990
law 45992
subst 45991 69 44325 45856 45993
= 1 44993
* 348 1
* 112 70
= 45996 45997
spec 44553 5 44554
spec 45998 17 45999
subst 45995 45990 45983 46000 45993
subst 45987 45990 45988 45994 46001
subst 45987 45988 45592 45989 46002
refl 45984
law 46004
subst 45986 45983 45592 46003 46005
* 18500 44325
spec 45705 44325 45706
* 70 44325
* 148 44303
= 46010 44304
refl 46009
law 46012
subst 46011 70 18500 45713 46013
= 1 46010
spec 45688 44325 45718
subst 46015 46009 45969 46016 46013
subst 45982 46009 46007 46014 46017
subst 45982 46007 45984 46008 46018
subst 45982 45984 45593 46006 46019
refl 45970
law 46021
subst 45981 45969 45593 46020 46022
subst 45973 45974 45608 45979 46023
+ 45955 1
* 112 46025
+ 45971 292
= 46026 46027
spec 44520 45951 44521
spec 46028 5 46029
subst 45968 45970 45608 46024 46030
refl 45965
law 46032
subst 45967 45960 45608 46031 46033
+ 1 45962
= 45963 46035
refl 45961
law 46037
subst 46036 70 18500 45713 46038
subst 45964 45965 45614 46034 46039
spec 44520 1 44521
spec 19939 45952 46041
subst 45959 45961 45614 46040 46042
subst 45959 45614 45595 45631 46043
= 45588 292
= 45587 1
+ 45952 1
+ 45956 5
= 46048 1
+ 45951 13
+ 45955 8
+ 5 46025
= 46051 46052
* 17 44327
+ 46054 8
+ 46054 1
+ 5 46056
= 46055 46057
all 46058
spec 34 45951 4386
spec 46059 1 46060
spec 46053 5 46061
+ 45951 8
+ 45955 18
= 46064 46025
refl 46063
law 46066
subst 46065 8 13 43893 46067
+ 45956 1
+ 45955 25
= 46069 46070
+ 46054 5
+ 46072 1
= 46073 46055
all 46074
spec 23 45951 4386
spec 46075 5 46076
spec 46071 1 46077
subst 46049 46063 46050 46068 46078
subst 46049 46050 45953 46062 46079
= 45587 13
= 45586 1
* 5 45602
* 17 45605
= 46084 1
+ 5 45951
spec 20013 45951 20014
* 5 18500
+ 19916 46088
* 17 1127
+ 19918 46090
= 46091 1
+ 5 46088
+ 17 46090
= 46094 25
= 46090 1
* 64 17
spec 44623 17 44624
* 59 17
* 69 112
= 46100 966
refl 46099
law 46102
subst 46101 59 64 45681 46103
= 1 46100
spec 84 17 45691
subst 46105 46099 46088 46106 46103
subst 46096 46099 46097 46104 46107
subst 46096 46097 45951 46098 46108
refl 46093
law 46110
subst 46095 46088 45951 46109 46111
+ 1 46090
= 46091 46113
refl 46089
law 46115
subst 46114 19916 5 19924 46116
subst 46092 46093 46086 46112 46117
spec 19936 18500 19942
subst 46085 46089 46086 46118 46119
subst 46085 46086 45952 46087 46120
= 45586 70
refl 403
law 46123
subst 46122 402 45602 45826 46124
subst 46082 46083 45952 46121 46125
refl 404
law 46127
subst 46081 403 45952 46126 46128
subst 46046 46047 45953 46080 46129
refl 405
law 46131
subst 46045 404 45953 46130 46132
subst 45950 45954 45595 46044 46133
refl 406
law 46135
subst 45949 405 45595 46134 46136
subst 45590 45931 45868 45948 46137
subst 45590 45868 45596 45930 46138
subst 45590 45596 408 45867 46139
gen 46140
gen 46141
gen 46142
mp 412 45584 46143
intro 46144
* 36721 5
* 37906 1
s 46147
= 46146 46148
imp 46149 89
all 46150
imp 46151 89
imp 46152 89
all 46153
imp 46154 89
= 58 364
imp 46156 89
all 46157
spec 41843 193 4386
mp 220 46159 6419
spec 17342 112 17343
+ 193 5
= 46162 17
spec 421 5 4386
+ 6 17
= 46165 1
+ 51 13
+ 168 5
= 1 46168
= 46168 1
+ 19878 5
= 46171 1
+ 51 18
= 46173 216
refl 12229
law 46175
subst 46174 8 13 43893 46176
+ 19878 1
= 46178 20020
spec 12231 5 12232
spec 46179 1 46180
subst 46172 12229 46167 46177 46181
= 46168 13
refl 7
law 46184
subst 46183 6 12227 23548 46185
subst 46170 12228 46167 46182 46186
subst 46169 7 46167 46187 46185
+ 216 5
spec 12231 1 12232
spec 12230 5 46190
= 46165 42
spec 15 1 4386
spec 14 51 46193
= 1 20008
= 20008 1
s 23593
= 23535 193
add0 1
law 46199
refl 46197
law 46201
subst 46198 23593 1 46200 46202
addS 1 0
law 46204
subst 46196 46197 193 46203 46205
refl 34179
law 46207
subst 46195 34179 193 46206 46208
subst 21397 34179 216 46194 46209
refl 46162
law 46211
subst 46192 193 216 46210 46212
subst 46166 46189 46167 46191 46213
subst 46166 46167 7 46188 46214
subst 46166 7 17 4386 46215
mp 46163 46164 46216
intro 46217
mp 423 46161 46218
mp 21912 46219 4386
mp 15466 46160 46220
* 41992 5
s 45507
= 46222 46223
imp 46224 89
all 46225
imp 46226 89
imp 46227 89
all 46228
imp 46229 89
* 36721 1
* 36720 36720
* 36720 46232
s 46233
= 46231 46234
imp 46235 89
all 46236
= 216 36720
imp 46238 89
all 46239
imp 46240 89
spec 346 380 4386
= 216 568
imp 46243 89
all 46244
imp 46245 89
imp 283 46246
imp 43263 46247
spec 290 168 4386
spec 46248 364 46249
mp 43259 46250 43294
mp 41890 46251 4386
mp 46241 46242 46252
* 563 690
s 46254
* 46255 5
s 45492
= 46256 46257
imp 46258 89
all 46259
imp 46260 89
imp 46261 89
all 46262
imp 46263 89
* 561 17
* 561 41991
* 46265 46266
+ 46267 5
* 41992 46268
= 46269 46223
imp 46270 89
all 46271
imp 46272 89
* 222 36720
* 18854 46274
+ 46275 1
spec 46262 46276 4386
* 36721 46276
* 37906 46275
s 46279
= 46278 46280
spec 46271 46275 4386
= 46269 1
* 36721 46275
+ 46284 46231
* 41992 46267
+ 46286 46222
= 46287 1
+ 46284 46234
* 41991 41991
* 41991 46290
s 46291
+ 46286 46292
= 46293 1
* 513 46275
s 46295
+ 46284 46296
* 38187 46267
s 46298
+ 46286 46299
= 46300 1
+ 36721 513
* 46302 46275
s 46303
+ 41992 38187
* 46305 46267
s 46306
* 1 46267
s 46308
= 46307 46309
= 1 41055
= 41055 1
* 23566 512
s 46313
* 23652 519
s 46315
= 46316 1
+ 36720 513
s 46318
= 1 46305
+ 41992 1
+ 41991 1
s 46322
= 46321 46323
spec 11 36720 4386
spec 46324 513 46325
refl 46302
law 46327
subst 46320 46302 46319 46326 46328
= 46316 193
* 23652 1
+ 571 227
= 46331 46332
* 40920 1
+ 42561 59
= 46334 46335
all 46336
spec 80 222 4386
spec 46337 168 46338
spec 46333 512 46339
refl 46314
law 46341
subst 46330 46313 46318 46340 46342
subst 46317 46319 46302 46329 46343
s 33576
= 41055 46345
= 1 23652
addS 222 17
law 46348
subst 46347 23566 23489 46349 23924
= 1 23753
subst 46351 23488 127 4386 23882
subst 15739 127 23488 46352 15928
subst 12239 23489 23566 46350 46353
refl 37906
law 46355
subst 46346 561 23566 46354 46356
subst 46312 46314 46302 46344 46357
subst 46311 37906 46302 46358 46356
refl 46304
law 46360
subst 46310 46302 37906 46359 46361
+ 46284 46295
s 46363
+ 46286 46298
s 46365
= 46366 193
= 1 46306
* 46305 1
* 41992 1
* 38187 1
+ 46370 46371
= 46369 46372
+ 46255 5
* 46374 1
* 46255 1
+ 46376 59
= 46375 46377
all 46378
spec 80 36721 4386
spec 46379 513 46380
spec 46373 46275 46381
refl 46303
law 46383
subst 46368 46303 46363 46382 46384
refl 46364
law 46386
subst 46367 46363 46303 46385 46387
addS 46284 46295
law 46389
subst 46301 46364 46304 46388 46390
subst 46301 46304 46280 46362 46391
+ 46286 193
= 46293 46393
= 1 46298
= 46298 1
* 168 18854
* 512 46274
* 46397 46398
* 519 46266
* 1 46400
= 46401 46291
* 222 46265
= 1 46403
= 46403 1
* 168 5
* 222 46406
* 222 17
* 561 46408
= 46409 571
refl 46407
law 46411
subst 46410 46406 512 4386 46412
+ 45955 1127
+ 44325 46414
+ 5 46415
= 1 46409
= 46409 1
+ 5 44325
* 20916 46419
* 12185 44308
= 46421 1
+ 46419 46414
+ 44308 1
+ 17 45653
= 46424 46425
spec 20102 44325 20103
spec 46426 46414 46427
* 51 46419
* 112 46419
+ 46429 46430
* 51 44308
* 127 44308
+ 46432 46433
= 46434 1
+ 46419 46430
+ 44308 46433
= 46437 46424
= 46433 1
+ 1127 45955
+ 1 39243
= 45625 46441
spec 15 1127 4386
spec 46442 45955 46443
* 112 44325
+ 148 46445
* 127 44303
+ 146 46447
= 46448 1
+ 1127 46445
+ 39243 46447
= 46451 45625
= 46447 1
* 5 348
* 17 44297
= 46455 70
refl 46454
law 46457
subst 46456 348 44303 44694 46458
* 1127 17
* 39243 1
* 17 44173
= 46461 46462
spec 45689 112 45690
spec 46463 17 46464
* 148 17
* 146 112
= 46467 966
refl 46466
law 46469
subst 46468 148 1127 45028 46470
= 1 46467
* 146 1
* 127 70
= 46473 46474
spec 45003 5 45004
spec 46475 17 46476
subst 46472 46466 46445 46477 46470
subst 46453 46466 46460 46471 46478
subst 46453 46460 46454 46465 46479
subst 46453 46454 45955 46459 46480
refl 46450
law 46482
subst 46452 46445 45955 46481 46483
+ 1 46447
= 46448 46485
refl 46446
law 46487
subst 46486 148 1127 45028 46488
subst 46449 46450 46440 46484 46489
* 127 25
+ 146 44173
= 46491 46492
* 364 8
+ 44175 43872
= 46494 46495
all 46496
spec 74 112 4386
spec 46497 5 46498
spec 46493 44325 46499
subst 46439 46446 46440 46490 46500
subst 46439 46440 46414 46444 46501
refl 46436
law 46503
subst 46438 46430 46414 46502 46504
+ 1 46433
= 46434 46506
= 46432 1
* 51 44325
+ 794 46509
+ 20155 45074
= 46511 1
+ 5 46509
+ 17 45074
= 46514 25
spec 56 44325 4386
refl 46513
law 46517
subst 46515 46509 44325 46516 46518
+ 1 45074
= 46511 46520
refl 46510
law 46522
subst 46521 794 5 20161 46523
subst 46512 46513 46419 46519 46524
spec 45094 44325 45095
subst 46508 46510 46419 46525 46526
refl 46431
law 46528
subst 46507 46429 46419 46527 46529
subst 46435 46436 46423 46505 46530
spec 45189 46419 45190
subst 46422 46431 46423 46531 46532
subst 46422 46423 46416 46428 46533
* 20916 46406
* 12185 46408
= 46536 45187
= 46408 1
* 19878 5
* 20916 17
= 46540 1
+ 794 69
+ 20155 348
= 46543 1
+ 5 69
+ 17 348
= 46546 25
refl 46545
law 46548
subst 46547 69 44325 45856 46549
= 46543 45980
refl 46542
law 46552
subst 46551 794 5 20161 46553
subst 46544 46545 46419 46550 46554
= 45168 45171
spec 19198 17 19199
spec 46556 5 46557
subst 46541 46542 46419 46555 46558
= 46408 18500
refl 46406
law 46561
subst 46560 168 19878 21087 46562
subst 46538 46539 46419 46559 46563
refl 46535
law 46565
subst 46537 46406 46419 46564 46566
* 1 46408
= 46409 46568
subst 46569 222 20916 23880 46412
subst 46418 46535 46420 46567 46570
subst 46418 46420 46416 46534 46571
subst 46417 46407 46416 46572 46412
+ 5 1127
* 19878 46574
+ 17 39243
* 20916 46576
= 46577 1
+ 44325 45955
+ 46574 46579
+ 44303 46054
+ 46576 46581
= 46582 1
+ 1127 46579
+ 5 46584
+ 39243 46581
+ 17 46586
= 46587 25
= 46586 1
+ 44325 46440
+ 39243 46054
+ 44303 46591
= 46592 45653
refl 46590
law 46594
subst 46593 46440 46414 46444 46595
+ 39243 45653
+ 44303 45625
= 46597 46598
+ 1023 8
+ 1023 1
+ 5 46601
= 46600 46602
all 46603
spec 34 1127 4386
spec 46604 44325 46605
spec 46599 45955 46606
subst 46589 46590 46415 46596 46607
refl 46585
law 46609
subst 46588 46584 46415 46608 46610
+ 46576 1
+ 17 45625
= 46612 46613
spec 20102 1127 20103
spec 46614 46579 46615
subst 46583 46585 46416 46611 46616
* 51 46574
* 17 46574
+ 46618 46619
* 51 46576
* 112 46576
+ 46621 46622
= 46623 1
+ 46574 46619
+ 46576 46622
= 46626 46612
= 46622 1
+ 69 46090
* 112 39243
+ 348 46630
= 46631 1
+ 44325 46090
+ 44303 46630
= 46634 45653
= 46630 1
* 44325 112
spec 45727 112 45728
* 348 127
= 46639 35190
refl 46100
law 46641
subst 46640 69 44325 45856 46642
= 1 46639
spec 45998 112 45999
subst 46644 46100 46090 46645 46642
subst 46636 46100 46637 46643 46646
subst 46636 46637 45955 46638 46647
refl 46633
law 46649
subst 46635 46090 45955 46648 46650
+ 1 46630
= 46631 46652
refl 46629
law 46654
subst 46653 69 44325 45856 46655
subst 46632 46633 46579 46651 46656
* 112 25
+ 348 292
= 46658 46659
spec 44520 5 44521
spec 46660 1127 46661
subst 46628 46629 46579 46657 46662
refl 46625
law 46664
subst 46627 46619 46579 46663 46665
+ 1 46622
= 46623 46667
= 46621 1
+ 794 45763
* 51 39243
+ 20155 46671
= 46672 1
+ 5 45763
+ 17 46671
= 46675 25
spec 56 1127 4386
refl 46674
law 46678
subst 46676 45763 1127 46677 46679
+ 1 46671
= 46672 46681
refl 46670
law 46683
subst 46682 794 5 20161 46684
subst 46673 46674 46574 46680 46685
spec 45094 1127 45095
subst 46669 46670 46574 46686 46687
refl 46620
law 46689
subst 46668 46618 46574 46688 46690
subst 46624 46625 46580 46666 46691
spec 46556 46574 46557
subst 46578 46620 46580 46692 46693
subst 46578 46580 46416 46617 46694
* 19878 18854
* 20916 46265
= 46697 45168
= 46265 1
* 20916 5
* 12185 17
= 46701 1
+ 794 148
+ 20155 146
= 46704 1
+ 5 148
+ 17 146
= 46707 25
refl 46706
law 46709
subst 46708 148 1127 45028 46710
+ 1 146
= 46704 46712
refl 46703
law 46714
subst 46713 794 5 20161 46715
subst 46705 46706 46574 46711 46716
spec 45189 5 45190
subst 46702 46703 46574 46717 46718
= 46265 18500
refl 18854
law 46721
subst 46720 222 20916 23880 46722
subst 46699 46700 46574 46719 46723
refl 46696
law 46725
subst 46698 18854 46574 46724 46726
* 1 46265
= 46403 46728
refl 46397
law 46730
subst 46729 168 19878 21087 46731
subst 46405 46696 46575 46727 46732
subst 46405 46575 46416 46695 46733
subst 46405 46416 46407 46573 46734
subst 46405 46407 36720 46413 46735
subst 46404 46397 36720 46736 46731
* 41991 1
= 46738 46291
= 1 46400
= 46400 1
* 512 222
* 46742 36720
* 519 561
* 46744 41991
* 1 41991
= 46745 46746
* 519 1
= 46748 33576
spec 66 512 4386
spec 46749 222 46750
refl 46743
law 46752
subst 46747 46742 36720 46751 46753
= 1 46745
* 46744 1
* 519 571
= 46756 46757
* 690 5
* 46759 1
* 690 59
= 46760 46761
all 46762
spec 86 512 4386
spec 46763 222 46764
spec 46758 36720 46765
subst 46755 46743 46398 46766 46753
subst 46741 46743 46232 46754 46767
refl 46398
law 46769
subst 46740 46398 46232 46768 46770
refl 46233
law 46772
subst 46739 46232 46398 46771 46773
subst 46402 36720 46397 46737 46774
* 46265 1
* 38187 46776
* 46403 46748
= 46777 46778
* 41025 59
* 690 1
* 568 46781
= 46780 46782
all 46783
* 40370 59
* 939 70
= 46785 46786
all 46787
all 46788
spec 354 168 4386
spec 46789 512 46790
spec 46784 18854 46791
spec 46779 46274 46792
subst 46396 46399 46233 46775 46793
refl 46295
law 46795
subst 46395 46295 46233 46794 46796
refl 46289
law 46798
subst 46394 46233 46295 46797 46799
subst 46294 46297 46280 46392 46800
+ 46286 1
= 46287 46802
refl 46285
law 46804
subst 46803 46231 46234 4386 46805
subst 46288 46289 46280 46801 46806
+ 46267 1
* 41992 46808
+ 46286 46370
= 46809 46810
* 46255 8
+ 46256 46376
= 46812 46813
all 46814
spec 74 36721 4386
spec 46815 46275 46816
spec 46811 1 46817
subst 46283 46285 46280 46807 46818
mp 46281 46282 46819
intro 46820
mp 46273 46277 46821
intro 46822
mp 46264 4386 46823
intro 46824
gen 46825
mp 46237 46253 46826
intro 46827
dne 46828
mp 46230 4386 46829
intro 46830
gen 46831
mp 46158 46221 46832
intro 46833
dne 46834
mp 46155 4386 46835
intro 46836
gen 46837
mp 378 4386 46838
intro 46839
dne 46840
intro 46841
intro 46842
intro 46843
intro 46844
gen 46845
gen 46846
gen 46847
gen 46848
mp 401 46145 46849
intro 46850
* 44297 69
= 46852 1
* 112 83
* 112 69
* 127 46855
= 46856 1
* 112 44622
* 146 148
= 1 46859
spec 46475 70 46476
refl 350
law 46862
subst 46860 350 46858 46861 46863
= 46856 44173
= 46855 1
* 17 148
= 1 46867
= 46867 1
= 46867 70
refl 44622
law 46871
subst 46870 70 18500 45713 46872
subst 46869 46088 45951 46109 46873
subst 46868 44622 45951 46874 46872
* 17 64
= 46445 1
* 1 69
= 46454 59
refl 46878
law 46880
subst 46879 69 44325 45856 46881
* 18500 5
spec 45705 5 45706
* 70 5
= 46466 18500
refl 46885
law 46887
subst 46886 70 18500 45713 46888
= 1 46466
spec 45688 5 45718
subst 46890 46885 46876 46891 46888
subst 46877 46885 46883 46889 46892
subst 46877 46883 46878 46884 46893
subst 46877 46878 45951 46882 46894
= 46855 292
refl 83
law 46897
subst 46896 59 64 45681 46898
subst 46866 46876 45951 46895 46899
subst 46866 45951 44622 46875 46900
refl 46854
law 46902
subst 46865 83 44622 46901 46903
subst 46857 46858 350 46864 46904
spec 45002 59 45005
subst 46853 46854 350 46905 46906
gen 46907
gen 46908
gen 46909
gen 46910
mp 355 46851 46911
intro 46912
spec 337 1 4386
mp 283 46914 4386
* 168 1
* 17 45591
s 46917
= 46916 46918
imp 46919 89
all 46920
imp 46921 89
s 59
* 6 46923
= 46924 341
spec 46920 46923 4386
s 64
* 193 46927
* 1 1
* 1 46929
s 46930
= 46928 46931
subst 18376 5 193 4386 18378
* 6 5
s 46934
* 39614 46935
= 46936 1
+ 46929 46930
+ 46929 46938
+ 46929 46939
+ 1 46940
+ 1 46941
+ 1 46942
+ 51 46943
+ 51 46944
* 193 193
* 193 46946
s 46947
* 6 6
* 6 46949
s 46950
= 1 46951
= 46951 1
+ 46944 51
+ 339 340
+ 339 46955
+ 339 46956
+ 5 46957
+ 5 46958
+ 5 46959
+ 51 46960
+ 46961 51
= 46962 1
+ 46943 51
+ 51 46964
+ 46960 51
+ 51 46966
= 46967 216
= 46966 1
+ 51 46942
+ 1 46970
spec 45124 46942 45126
+ 46942 51
+ 1 46973
+ 46959 51
+ 5 46975
= 46976 8
= 46975 1
+ 51 46941
+ 1 46979
spec 45124 46941 45126
+ 46941 51
+ 1 46982
+ 46958 51
+ 5 46984
= 46985 8
= 46984 1
+ 51 46940
+ 1 46988
spec 45124 46940 45126
+ 46940 51
+ 1 46991
+ 46957 51
+ 5 46993
= 46994 8
= 46993 1
+ 51 46939
+ 46929 46997
+ 339 216
+ 339 1
+ 51 47000
= 46999 47001
+ 45591 8
+ 45591 1
+ 5 47004
= 47003 47005
all 47006
spec 34 46929 4386
spec 47007 51 47008
spec 47002 46939 47009
+ 46939 51
+ 46929 47011
+ 46956 51
+ 339 47013
= 47014 47000
= 47013 1
+ 51 46938
+ 46929 47017
spec 47002 46938 47009
+ 46938 51
+ 46929 47020
+ 46955 51
+ 339 47022
= 47023 47000
= 47022 1
+ 51 46930
+ 46929 47026
spec 47002 46930 47009
+ 46930 51
+ 46929 47029
+ 340 51
+ 339 47031
= 47032 47000
+ 340 1
+ 1 340
= 47034 47035
spec 15 46930 4386
spec 47036 51 47037
refl 47030
law 47039
subst 47033 47029 47026 47038 47040
+ 46955 1
+ 339 47034
= 47042 47043
+ 45591 5
+ 47045 1
= 47046 47003
all 47047
spec 23 46929 4386
spec 47048 46930 47049
spec 47044 51 47050
subst 47025 47030 47027 47041 47051
subst 47025 47027 47017 47028 47052
refl 47021
law 47054
subst 47024 47020 47017 47053 47055
+ 46956 1
+ 339 47042
= 47057 47058
spec 47048 46938 47049
spec 47059 51 47060
subst 47016 47021 47018 47056 47061
subst 47016 47018 46997 47019 47062
refl 47012
law 47064
subst 47015 47011 46997 47063 47065
+ 46957 1
+ 339 47057
= 47067 47068
spec 47048 46939 47049
spec 47069 51 47070
subst 46996 47012 46998 47066 47071
subst 46996 46998 46988 47010 47072
refl 46992
law 47074
subst 46995 46991 46988 47073 47075
+ 46958 1
+ 5 47067
= 47077 47078
spec 22 46940 43678
spec 47079 51 47080
subst 46987 46992 46989 47076 47081
subst 46987 46989 46979 46990 47082
refl 46983
law 47084
subst 46986 46982 46979 47083 47085
+ 46959 1
+ 5 47077
= 47087 47088
spec 22 46941 43678
spec 47089 51 47090
subst 46978 46983 46980 47086 47091
subst 46978 46980 46970 46981 47092
refl 46974
law 47094
subst 46977 46973 46970 47093 47095
+ 46960 1
+ 5 47087
= 47097 47098
spec 22 46942 43678
spec 47099 51 47100
subst 46969 46974 46971 47096 47101
subst 46969 46971 46944 46972 47102
refl 46965
law 47104
subst 46968 46964 46944 47103 47105
+ 46961 1
+ 51 47097
= 47107 47108
spec 12231 46943 12232
spec 47109 51 47110
subst 46963 46965 46945 47106 47111
s 46944
= 1 46962
+ 46944 0
s 47115
+ 46961 0
s 47117
= 47118 193
add0 46944
law 47120
refl 47116
law 47122
subst 47119 47115 46944 47121 47123
addS 46944 0
law 47125
subst 46963 47116 47113 47124 47126
refl 46954
law 47128
subst 47114 46954 47113 47127 47129
= 46951 193
= 46950 1
+ 1 46929
+ 1 47133
+ 51 47134
* 216 47135
+ 5 339
+ 5 47137
+ 51 47138
* 12227 47139
= 47140 1
+ 1 46939
+ 47135 47142
+ 5 46956
+ 47139 47144
= 47145 1
+ 47134 47142
+ 51 47147
+ 47138 47144
+ 51 47149
= 47150 216
= 47149 1
+ 47133 47142
+ 1 47153
+ 47137 47144
+ 5 47155
= 47156 8
= 47155 1
+ 46929 47142
+ 1 47159
+ 339 47144
+ 5 47161
= 47162 8
+ 339 8
+ 5 47000
= 47164 47165
spec 47007 1 47008
spec 47166 46939 47167
refl 47160
law 47169
subst 47163 47159 46941 47168 47170
+ 47137 1
= 47172 47165
spec 22 46929 43678
spec 47173 47142 47174
subst 47158 47160 46942 47171 47175
refl 47154
law 47177
subst 47157 47153 46942 47176 47178
+ 47138 1
+ 5 47172
= 47180 47181
spec 22 47133 43678
spec 47182 47142 47183
subst 47152 47154 46943 47179 47184
refl 47148
law 47186
subst 47151 47147 46943 47185 47187
+ 47139 1
+ 51 47180
= 47189 47190
spec 12231 47134 12232
spec 47191 47142 47192
subst 47146 47148 46944 47188 47193
* 51 47135
* 1 47135
+ 47195 47196
* 51 47139
* 5 47139
+ 47198 47199
= 47200 1
+ 47135 47196
+ 47139 47199
= 47203 47189
= 47199 1
* 1 47134
+ 52 47206
* 5 47138
+ 19916 47208
= 47209 1
+ 1 47206
+ 5 47208
= 47212 8
= 47208 1
* 1 47133
+ 46929 47215
* 5 47137
+ 339 47217
= 47218 47000
* 5 8
+ 339 59
= 47220 47221
spec 73 1 43771
spec 47222 46929 47223
refl 47216
law 47225
subst 47219 47215 46938 47224 47226
spec 47222 47133 47223
subst 47214 47216 46939 47227 47228
refl 47211
law 47230
subst 47213 47206 46939 47229 47231
+ 1 47208
= 47209 47233
refl 47207
law 47235
subst 47234 52 1 43779 47236
subst 47210 47211 47142 47232 47237
spec 43786 47134 43787
subst 47205 47207 47142 47238 47239
refl 47202
law 47241
subst 47204 47196 47142 47240 47242
+ 1 47199
= 47200 47244
= 47198 1
* 51 47134
+ 19157 47247
* 51 47138
+ 19157 47249
= 47250 1
+ 51 47247
+ 51 47249
= 47253 216
= 47249 1
* 51 47133
+ 55 47256
* 51 47137
+ 794 47258
= 47259 1
+ 1 47256
+ 5 47258
= 47262 8
= 47258 1
* 51 46929
+ 55 47265
* 51 339
+ 794 47267
= 47268 1
+ 1 47265
+ 5 47267
= 47271 8
spec 56 46929 4386
refl 47270
law 47274
subst 47272 47265 46929 47273 47275
+ 1 47267
= 47268 47277
refl 47266
law 47279
subst 47278 55 1 44232 47280
subst 47269 47270 47133 47276 47281
spec 19178 1 19179
spec 19177 46929 47283
subst 47264 47266 47133 47282 47284
refl 47261
law 47286
subst 47263 47256 47133 47285 47287
+ 1 47258
= 47259 47289
refl 47257
law 47291
subst 47290 55 1 44232 47292
subst 47260 47261 47134 47288 47293
spec 19177 47133 47283
subst 47255 47257 47134 47294 47295
refl 47252
law 47297
subst 47254 47247 47134 47296 47298
+ 1 47249
= 47250 47300
refl 47248
law 47302
subst 47301 19157 51 19162 47303
subst 47251 47252 47135 47299 47304
spec 19174 47134 19180
subst 47246 47248 47135 47305 47306
refl 47197
law 47308
subst 47245 47195 47135 47307 47309
subst 47201 47202 47143 47243 47310
spec 19198 1 19199
spec 19197 47135 47312
subst 47141 47197 47143 47311 47313
subst 47141 47143 46944 47194 47314
* 216 46946
* 12227 46949
= 47317 19195
= 46949 1
* 216 216
* 12227 12227
= 47321 1
+ 216 47133
spec 12230 47133 46190
* 1 216
+ 19172 47325
* 51 12227
* 5 12227
+ 47327 47328
= 47329 1
+ 216 47325
+ 12227 47328
= 47332 12228
= 47328 1
+ 52 46929
+ 19916 339
+ 1 339
= 47336 47337
refl 47335
law 47339
subst 47338 52 1 43779 47340
spec 43786 1 43787
subst 47334 47335 47133 47341 47342
refl 47331
law 47344
subst 47333 47325 47133 47343 47345
+ 1 47328
= 47329 47347
= 47327 1
+ 19157 794
= 47350 1
+ 51 55
+ 51 794
= 47353 216
refl 47352
law 47355
subst 47354 55 1 44232 47356
+ 1 794
= 47350 47358
refl 19173
law 47360
subst 47359 19157 51 19162 47361
subst 47351 47352 216 47357 47362
spec 19174 1 19180
subst 47349 19173 216 47363 47364
refl 47326
law 47366
subst 47348 19172 216 47365 47367
subst 47330 47331 47323 47346 47368
spec 19197 216 47312
subst 47322 47326 47323 47369 47370
subst 47322 47323 47135 47324 47371
* 216 193
* 12227 6
= 47374 19195
refl 47373
law 47376
subst 47375 193 216 46210 47377
* 1 6
= 46949 47379
refl 46946
law 47381
subst 47380 193 216 46210 47382
subst 47319 47373 47320 47378 47383
subst 47319 47320 47135 47372 47384
refl 47316
law 47386
subst 47318 46946 47135 47385 47387
* 1 46949
= 46950 47389
refl 46947
law 47391
subst 47390 193 216 46210 47392
subst 47132 47316 47136 47388 47393
subst 47132 47136 46944 47315 47394
refl 46948
law 47396
subst 47131 46947 46944 47395 47397
subst 46953 47113 46954 47130 47398
subst 46953 46954 46945 47112 47399
subst 46952 46948 46945 47400 47397
+ 51 47133
* 18888 47402
+ 51 47137
* 19875 47404
= 47405 1
+ 1 47142
+ 51 47407
+ 47402 47408
+ 5 47144
+ 51 47410
+ 47404 47411
= 47412 1
+ 47133 47408
+ 51 47414
+ 47137 47411
+ 51 47416
= 47417 216
= 47416 1
+ 46929 47408
+ 1 47420
+ 339 47411
+ 5 47422
= 47423 8
= 47422 1
+ 46929 47407
+ 51 47426
+ 339 47410
+ 51 47428
= 47429 216
= 47428 1
spec 47166 47142 47167
subst 47431 47160 46942 47171 47432
refl 47427
law 47434
subst 47430 47426 46942 47433 47435
spec 47002 47407 47009
subst 47425 47427 46970 47436 47437
refl 47421
law 47439
subst 47424 47420 46970 47438 47440
spec 47173 47408 47174
subst 47419 47421 46971 47441 47442
subst 47419 46971 46944 46972 47443
refl 47415
law 47445
subst 47418 47414 46944 47444 47446
+ 47404 1
+ 51 47172
= 47448 47449
spec 12231 47133 12232
spec 47450 47408 47451
subst 47413 47415 46945 47447 47452
* 51 47402
* 216 47402
+ 47454 47455
* 51 47404
* 12227 47404
+ 47457 47458
= 47459 1
+ 47402 47455
+ 47404 47458
= 47462 47448
= 47458 1
+ 1 46938
+ 47402 47465
+ 5 46955
+ 47404 47467
= 47468 1
+ 47133 47465
+ 51 47470
+ 47137 47467
+ 51 47472
= 47473 216
= 47472 1
+ 46929 47465
+ 1 47476
+ 339 47467
+ 5 47478
= 47479 8
spec 47166 46938 47167
refl 47477
law 47482
subst 47480 47476 47142 47481 47483
spec 47173 47465 47174
subst 47475 47477 47407 47484 47485
refl 47471
law 47487
subst 47474 47470 47407 47486 47488
spec 47450 47465 47451
subst 47469 47471 47408 47489 47490
* 1 47402
+ 47454 47492
* 5 47404
+ 47457 47494
= 47495 1
+ 47402 47492
+ 47404 47494
= 47498 47448
= 47494 1
+ 52 47215
+ 19916 47217
= 47502 1
+ 1 47215
+ 5 47217
= 47505 8
refl 47504
law 47507
subst 47506 47215 46938 47224 47508
+ 1 47217
= 47502 47510
refl 47501
law 47512
subst 47511 52 1 43779 47513
subst 47503 47504 47465 47509 47514
spec 43786 47133 43787
subst 47500 47501 47465 47515 47516
refl 47497
law 47518
subst 47499 47492 47465 47517 47519
+ 1 47494
= 47495 47521
= 47457 1
+ 19157 47256
+ 19157 47258
= 47525 1
+ 51 47256
+ 51 47258
= 47528 216
refl 47527
law 47530
subst 47529 47256 47133 47285 47531
= 47525 47289
refl 47524
law 47534
subst 47533 19157 51 19162 47535
subst 47526 47527 47402 47532 47536
spec 19174 47133 19180
subst 47523 47524 47402 47537 47538
refl 47493
law 47540
subst 47522 47454 47402 47539 47541
subst 47496 47497 47466 47520 47542
spec 19197 47402 47312
subst 47464 47493 47466 47543 47544
subst 47464 47466 47408 47491 47545
refl 47461
law 47547
subst 47463 47455 47408 47546 47548
+ 1 47458
= 47459 47550
refl 47456
law 47552
subst 47551 47454 47402 47539 47553
subst 47460 47461 47409 47549 47554
* 19875 1
+ 55 19195
= 47556 47557
spec 19198 216 19199
spec 47558 47402 47559
subst 47406 47456 47409 47555 47560
subst 47406 47409 46945 47453 47561
* 193 1
s 47563
* 18888 47564
* 19875 46935
= 47566 47556
= 46935 1
+ 47133 51
+ 47137 51
= 47570 1
+ 51 46929
+ 1 47572
spec 45124 46929 45126
+ 46929 51
+ 1 47575
+ 339 51
+ 5 47577
= 47578 8
= 47000 47337
spec 15 46929 4386
spec 47580 51 47581
refl 47576
law 47583
subst 47579 47575 47572 47582 47584
spec 47173 51 47174
subst 47571 47576 47573 47585 47586
subst 47571 47573 47402 47574 47587
s 47133
= 1 47570
+ 47133 0
s 47591
+ 47137 0
s 47593
= 47594 193
add0 47133
law 47596
refl 47592
law 47598
subst 47595 47591 47133 47597 47599
addS 47133 0
law 47601
subst 47571 47592 47589 47600 47602
refl 47569
law 47604
subst 47590 47569 47589 47603 47605
= 46935 193
= 46934 1
* 216 1
* 12227 5
= 47610 1
+ 55 46929
+ 794 339
= 47613 47337
refl 47612
law 47615
subst 47614 55 1 44232 47616
spec 19197 1 47312
subst 47611 47612 47133 47617 47618
= 46934 64
refl 47563
law 47621
subst 47620 193 216 46210 47622
subst 47608 47609 47133 47619 47623
refl 47564
law 47625
subst 47607 47563 47133 47624 47626
subst 47568 47589 47569 47606 47627
subst 47568 47569 47402 47588 47628
refl 47565
law 47630
subst 47567 47564 47402 47629 47631
* 1 46935
= 46936 47633
s 193
= 39614 1
+ 216 51
+ 12227 51
= 47638 1
+ 51 34179
= 20009 216
refl 47640
law 47642
subst 47641 34179 216 46194 47643
spec 12230 51 46190
subst 47639 47640 18888 47644 47645
s 216
= 1 47638
+ 216 0
s 47649
s 23590
= 47651 193
add0 216
law 47653
refl 47650
law 47655
subst 47652 47649 216 47654 47656
addS 216 0
law 47658
subst 47639 47650 47647 47657 47659
refl 47637
law 47661
subst 47648 47637 47647 47660 47662
= 39614 193
refl 47635
law 47665
subst 47664 193 216 46210 47666
subst 47636 47647 47637 47663 47667
subst 47636 47637 18888 47646 47668
* 47635 47564
refl 47670
law 47671
subst 47634 47635 18888 47669 47672
subst 46937 47565 47403 47632 47673
subst 46937 47403 46945 47562 47674
subst 46937 46945 46948 47401 47675
subst 46932 193 5 46933 47676
mp 46925 46926 47677
intro 47678
mp 46922 4386 47679
intro 47680
gen 47681
mp 196 46915 47682
intro 47683
dne 47684
intro 47685
gen 47686
mp 347 46913 47687
intro 47688
spec 198 1 4386
spec 6416 1 6417
mp 283 47691 4386
subst 17915 1 0 4386 17935
mp 6414 47692 47693
intro 47694
mp 192 47690 47695
intro 47696
gen 47697
mp 338 47689 47698
intro 47699
= 8 222
imp 47701 89
all 47702
imp 47703 89
imp 47704 322
imp 283 47705
all 47706
imp 47707 326
imp 47708 89
imp 47709 89
imp 283 47710
imp 47711 89
imp 47712 89
all 47713
imp 47714 89
imp 334 47715
all 47716
= 8 0
imp 47718 89
all 47719
imp 47720 89
imp 47721 322
imp 283 47722
all 47723
imp 47724 200
imp 47725 89
imp 47726 89
imp 283 47727
imp 47728 89
imp 47729 89
all 47730
imp 47731 89
ind 334
= 59 168
imp 47734 89
all 47735
imp 47736 89
imp 47721 47737
imp 283 47738
all 47739
imp 102 89
imp 47740 47741
imp 47742 89
imp 47743 89
imp 220 47744
imp 47745 89
spec 47730 193 4386
mp 220 4386 6419
= 216 0
imp 47749 89
all 47750
imp 47751 89
spec 181 0 4386
imp 108 283
imp 279 47754
all 47755
spec 125 51 4386
spec 47756 1 47757
spec 47755 0 47758
mp 283 47759 4386
mp 47721 47760 4386
mp 47752 47753 47761
intro 47762
dne 47763
intro 47764
intro 47765
gen 47766
mp 47740 4386 47767
mp 102 47768 21796
intro 47769
mp 47743 47748 47770
intro 47771
mp 47746 47747 47772
intro 47773
mp 47732 47733 47774
= 8 561
imp 47776 89
all 47777
imp 47778 89
imp 47779 322
imp 283 47780
all 47781
imp 635 89
imp 47782 47783
imp 47784 89
imp 47785 89
imp 283 47786
imp 47787 89
imp 47788 89
all 47789
imp 47790 89
* 5 168
= 216 47792
imp 47793 89
all 47794
imp 47795 89
* 17 222
= 59 47797
imp 47798 89
all 47799
imp 47800 89
imp 47704 47801
imp 283 47802
all 47803
= 113 47792
imp 47805 89
all 47806
imp 47807 89
imp 47808 89
imp 47804 47809
imp 47810 89
imp 47811 89
imp 47796 47812
imp 47813 89
spec 47789 47379 4386
spec 290 1 4386
spec 289 6 47816
mp 283 47817 4386
mp 6431 47818 6433
mp 47796 4386 47819
imp 23518 89
= 70 112
imp 47822 89
all 47823
imp 47824 89
= 70 148
imp 47826 89
all 47827
imp 47828 89
imp 47825 47829
spec 303 1 4386
spec 302 5 47831
spec 47830 168 47832
imp 363 416
imp 283 47834
spec 47835 1 4386
mp 283 47836 4386
spec 305 17 32835
spec 209 168 43053
mp 47704 47839 4386
mp 47821 47840 4386
mp 226 47838 47841
mp 318 47837 47842
mp 322 47833 47843
mp 47801 4386 47844
intro 47845
= 64 47792
spec 47799 5 4386
= 18500 47797
subst 17915 1 168 4386 17935
= 227 21091
spec 66 168 4386
spec 47851 5 47852
subst 47849 168 1 47850 47853
mp 47847 47848 47854
intro 47855
mp 47801 4386 47856
intro 47857
mp 47821 47846 47858
intro 47859
dne 47860
intro 47861
intro 47862
gen 47863
mp 47804 4386 47864
= 8 47792
imp 47866 89
all 47867
imp 47868 89
spec 41556 1 41557
spec 43214 47379 47870
mp 121 47871 4386
spec 313 1 4386
spec 312 6 47873
mp 6431 47874 6433
mp 47869 47872 47875
mp 47808 47865 47876
intro 47877
mp 47811 47820 47878
intro 47879
mp 47814 47815 47880
intro 47881
intro 47882
mp 121 4386 4386
intro 47884
intro 47885
mp 327 4386 47886
intro 47887
dne 47888
mp 121 47883 47889
intro 47890
mp 325 4386 4386
intro 47892
intro 47893
mp 327 4386 47894
intro 47895
dne 47896
mp 325 47891 47897
intro 47898
mp 328 4386 4386
intro 47900
intro 47901
mp 330 4386 47902
intro 47903
dne 47904
mp 328 47899 47905
intro 47906
mp 330 4386 41723
intro 47908
dne 47909
mp 283 47907 47910
intro 47911
mp 331 47912 4386
mp 47791 4386 47913
intro 47914
gen 47915
mp 333 4386 47916
intro 47917
dne 47918
intro 47919
gen 47920
mp 47717 47775 47921
gen 47922
mp 336 47700 47923
intro 47924
+ 19918 1
= 47926 69
imp 47927 89
all 47928
imp 47929 89
= 25 19918
imp 47931 89
all 47932
imp 47933 89
= 113 44506
imp 47935 89
all 47936
imp 47937 89
+ 44506 1
= 47939 5
imp 47940 89
all 47941
imp 47942 89
imp 47943 121
imp 47938 47944
spec 43215 19916 43216
spec 47945 59 47946
= 5 19916
spec 43060 19916 43061
= 1 19918
refl 19916
law 47951
subst 47950 19916 5 19924 47952
mp 47948 47949 47953
mp 47934 47947 47954
= 47939 148
imp 47956 89
all 47957
imp 47958 89
imp 283 47959
imp 45297 47960
= 147 44517
imp 47962 89
all 47963
imp 47964 89
imp 108 47965
imp 43255 47966
all 47967
= 12241 112
imp 47969 89
all 47970
imp 47971 89
* 364 17
+ 47973 1
= 47974 148
imp 47975 89
all 47976
imp 47977 89
imp 108 47978
imp 47972 47979
all 47980
all 47981
spec 157 5 4386
spec 47982 5 47983
spec 47968 51 47984
spec 47961 1 47985
mp 41754 47986 41756
mp 283 47987 4386
mp 47930 47955 47988
intro 47989
gen 47990
gen 47991
mp 314 47925 47992
intro 47993
+ 20010 1
= 47995 20008
imp 47996 89
all 47997
imp 47998 89
= 20980 18
imp 48000 89
all 48001
imp 48002 89
imp 48003 43212
all 48004
spec 166 5 4386
spec 48005 1 48006
spec 164 51 48007
= 169 20008
imp 48009 89
all 48010
imp 48011 89
= 47995 168
imp 48013 89
all 48014
imp 48015 89
+ 20956 1
= 48017 222
imp 48018 89
all 48019
imp 48020 89
= 48017 5
imp 48022 89
all 48023
imp 48024 89
imp 16351 48025
imp 48021 48026
+ 12240 1
= 48028 17
imp 48029 89
all 48030
imp 48031 89
= 48028 5
imp 48033 89
all 48034
imp 48035 89
imp 108 48036
imp 48032 48037
all 48038
spec 125 20008 4386
spec 48039 6 48040
spec 48027 34179 48041
= 20008 6
imp 23533 48025
spec 110 20008 4386
spec 48044 6 48045
subst 23533 12227 6 23551 20015
mp 48043 48046 48047
mp 48016 48042 48048
= 7 20008
imp 48050 89
all 48051
imp 48052 89
= 665 168
imp 48054 89
all 48055
imp 48056 89
imp 186 16351
imp 48057 48058
spec 36761 193 36762
spec 48059 34179 48060
mp 173 48061 4386
= 193 34179
spec 32838 34179 32839
subst 46195 34179 216 46194 46208
subst 21397 216 34179 48065 46210
mp 48063 48064 48066
mp 48053 48062 48067
mp 48012 48049 48068
mp 47999 48008 48069
intro 48070
gen 48071
gen 48072
mp 307 47994 48073
intro 48074
= 44173 348
imp 48076 89
all 48077
imp 48078 89
* 112 64
= 48080 69
spec 48077 64 4386
* 127 44325
= 48083 1
* 292 5
* 44517 17
= 48086 18500
refl 48085
law 48088
subst 48087 292 17 4386 48089
= 1 48086
spec 45003 1 45004
spec 44552 5 48092
subst 48091 48085 48080 48093 48089
subst 48084 48085 69 48090 48094
mp 48081 48082 48095
intro 48096
mp 48079 4386 48097
intro 48098
gen 48099
mp 295 4386 48100
intro 48101
dne 48102
intro 48103
gen 48104
gen 48105
gen 48106
mp 304 48075 48107
intro 48108
+ 19157 1
= 48110 69
imp 48111 89
all 48112
imp 48113 89
= 216 19157
imp 48115 89
all 48116
imp 48117 89
= 48110 5
imp 48119 89
all 48120
imp 48121 89
imp 48122 283
imp 48118 48123
spec 47756 19157 47757
spec 48124 59 48125
= 51 19157
= 51 1
imp 48128 283
spec 110 51 4386
spec 48129 19157 48130
= 1 19157
refl 19157
law 48133
subst 48132 19157 51 19162 48134
mp 48127 48131 48135
mp 48118 48126 48136
= 48110 148
imp 48138 89
all 48139
imp 48140 89
imp 283 48141
imp 493 48142
= 43274 44517
imp 48144 89
all 48145
imp 48146 89
imp 108 48147
imp 359 48148
all 48149
spec 43289 5 43290
spec 48150 51 48151
spec 48143 1 48152
mp 279 48153 4386
mp 283 48154 4386
mp 48114 48137 48155
intro 48156
intro 48157
gen 48158
gen 48159
mp 291 48109 48160
intro 48161
imp 255 89
all 48163
= 42363 17
imp 48165 89
all 48166
imp 48167 89
imp 48168 89
imp 616 48169
imp 48170 89
imp 48171 89
all 48172
imp 48173 89
* 193 5
spec 239 48175 4386
spec 48174 17 48176
imp 624 89
all 48178
imp 48179 89
spec 48178 1 4386
imp 42370 624
* 381 1
+ 48183 5
= 48184 512
imp 48185 89
all 48186
imp 48187 89
imp 48188 89
imp 2726 48189
imp 48190 89
imp 48191 2735
all 48192
= 248 519
imp 48194 89
all 48195
imp 48196 89
imp 48197 89
imp 246 48198
imp 48199 89
= 519 257
imp 48201 89
all 48202
imp 48203 89
imp 48204 89
imp 246 48205
imp 48206 89
imp 48200 48207
all 48208
all 48209
spec 268 112 4386
spec 48210 17 48211
spec 48193 5 48212
spec 48182 1 48213
mp 255 48214 4386
mp 264 48181 48215
intro 48216
mp 48180 4386 48217
intro 48218
gen 48219
mp 48164 48177 48220
intro 48221
dne 48222
gen 48223
gen 48224
gen 48225
mp 275 48162 48226
intro 48227
mp 254 4386 42502
intro 48229
dne 48230
mp 246 4386 48231
mp 252 4386 4386
intro 48233
intro 48234
mp 254 4386 48235
intro 48236
dne 48237
spec 464 1 4386
= 1 42515
subst 48240 248 127 4386 42526
subst 28987 248 257 42527 48241
mp 258 48239 48242
intro 48243
mp 466 4386 48244
intro 48245
gen 48246
mp 251 48238 48247
intro 48248
dne 48249
mp 261 48232 48250
intro 48251
intro 48252
gen 48253
gen 48254
gen 48255
gen 48256
mp 269 48228 48257
intro 48258
= 228 168
imp 48260 89
all 48261
imp 48262 89
imp 48263 89
imp 226 48264
imp 48265 89
imp 48266 89
all 48267
imp 48268 89
imp 238 48269
all 48270
+ 46916 5
= 48272 0
imp 48273 89
all 48274
imp 48275 89
imp 48276 89
imp 15963 48277
imp 48278 89
imp 48279 89
all 48280
imp 48281 89
ind 238
+ 58 0
= 48284 0
imp 48285 89
all 48286
imp 48287 89
imp 48288 89
imp 220 48289
imp 48290 89
spec 48280 0 4386
* 193 0
+ 48293 0
= 48294 0
spec 48286 0 4386
* 6 0
+ 48297 0
= 48298 1
mul0 193
law 48300
add0 48293
law 48302
subst 48299 48293 0 48301 48303
mp 48295 48296 48304
intro 48305
mp 48288 47748 48306
intro 48307
mp 48291 48292 48308
intro 48309
mp 48282 48283 48310
+ 571 5
= 48312 222
imp 48313 89
all 48314
imp 48315 89
imp 48316 89
imp 7161 48317
imp 48318 89
imp 48319 89
all 48320
imp 48321 89
mp 232 4386 4386
intro 48323
intro 48324
mp 234 4386 48325
intro 48326
dne 48327
+ 42561 5
= 48329 561
imp 48330 89
all 48331
imp 48332 89
imp 48333 89
imp 7180 48334
imp 48335 89
imp 48336 89
all 48337
imp 48338 89
= 6 222
imp 48340 89
= 39411 561
imp 48342 89
all 48343
imp 48344 89
+ 571 168
= 48346 222
imp 48347 89
all 48348
imp 48349 89
imp 48350 89
imp 48345 48351
imp 48352 89
spec 48337 6 4386
imp 23531 89
= 4445 5
imp 48356 89
all 48357
imp 48358 89
imp 48355 48359
imp 16351 48360
spec 210 6 4386
spec 48361 222 48362
mp 16965 48363 4386
mp 48341 48364 4386
mp 48345 4386 48365
+ 227 6
= 48367 168
spec 48348 1 4386
+ 568 168
= 48370 1
s 228
s 42548
= 48373 193
refl 48372
law 48375
subst 48374 228 17 4386 48376
addS 227 5
law 48378
subst 48371 48372 168 48377 48379
mp 48368 48369 48380
intro 48381
mp 48350 48366 48382
intro 48383
mp 48353 48354 48384
intro 48385
mp 48339 4386 48386
intro 48387
+ 571 0
= 48389 222
imp 48390 89
all 48391
imp 48392 89
imp 48393 89
imp 43263 48394
imp 48395 89
spec 48337 0 4386
spec 220 112 4386
mp 43263 4386 48398
* 222 193
+ 48400 0
= 48401 168
spec 48391 193 4386
+ 42968 0
= 48404 1
+ 227 222
= 42813 1
+ 64 1
+ 64 168
= 48408 48409
= 1 561
subst 23518 6 222 4386 23550
refl 222
law 48413
subst 48411 222 6 48412 48414
+ 58 6
refl 48416
law 48417
subst 48410 6 222 48415 48418
subst 48407 48367 168 48380 48419
mulS 222 1
law 48421
add0 48400
law 48423
subst 48405 48400 48406 48422 48424
subst 48405 48406 168 48420 48425
mp 48402 48403 48426
intro 48427
mp 48393 48399 48428
intro 48429
mp 48396 48397 48430
intro 48431
mp 48339 4386 48432
intro 48433
mp 48341 48388 48434
intro 48435
dne 48436
mp 48339 4386 48437
intro 48438
gen 48439
mp 231 48328 48440
intro 48441
dne 48442
intro 48443
mp 234 4386 42703
intro 48445
dne 48446
mp 226 48444 48447
mp 48322 4386 48448
intro 48449
gen 48450
mp 237 4386 48451
intro 48452
dne 48453
intro 48454
gen 48455
mp 48271 48311 48456
gen 48457
mp 240 48259 48458
intro 48459
imp 97 220
spec 175 0 4386
spec 48461 1 48462
mp 97 48463 45263
gen 48464
mp 221 48460 48465
intro 48466
spec 36761 1 36762
spec 16353 5 48468
spec 38431 1 38432
mp 108 48470 4386
mp 187 48471 4386
mp 186 48469 48472
mp 204 48473 4386
mp 37812 37813 48474
intro 48475
dne 48476
intro 48477
intro 48478
gen 48479
gen 48480
mp 215 48467 48481
intro 48482
mp 192 47690 4386
spec 718 1 4386
= 40913 1
= 1 133
refl 135
law 48488
subst 48487 135 17 4386 48489
subst 19858 17 135 48490 19860
= 40913 128
+ 51 20959
+ 112 193
+ 127 6
= 1 48495
= 48495 1
+ 127 12227
= 48498 1
+ 51 20979
= 48500 216
refl 20929
law 48502
subst 48501 113 20959 23939 48503
spec 23901 1 23907
subst 48499 20929 48493 48504 48505
= 48495 128
refl 48494
law 48508
subst 48507 193 216 46210 48509
subst 48497 20928 48493 48506 48510
subst 48496 48494 48493 48511 48509
+ 12185 5
= 48513 1
spec 23860 1 23861
subst 48514 20929 48493 48504 48515
= 40913 13
refl 665
law 48518
subst 48517 222 20916 23880 48519
subst 48486 21020 48493 48516 48520
subst 48486 48493 48494 48512 48521
subst 48492 193 5 46933 48522
subst 48486 135 17 48491 48523
mp 784 48485 48524
intro 48525
mp 720 4386 48526
intro 48527
gen 48528
mp 196 48484 48529
intro 48530
dne 48531
mp 787 4386 48532
intro 48533
= 112 113
= 1 21073
refl 21071
law 48537
subst 48536 21071 17 21077 48538
subst 48535 0 1 47693 48539
subst 1707 25 5 4386 48540
mp 37 4386 48541
intro 48542
dne 48543
mp 787 4386 48544
intro 48545
mp 192 48534 48546
intro 48547
dne 48548
mp 787 4386 48549
intro 48550
gen 48551
mp 107 4386 48552
intro 48553
dne 48554
intro 48555
intro 48556
gen 48557
gen 48558
mp 211 48483 48559
intro 48560
= 8 168
imp 48562 89
all 48563
imp 48564 89
imp 774 48565
all 48566
imp 206 48567
all 48568
imp 97 89
imp 48570 47721
all 48571
ind 206
mp 97 4386 45263
intro 48574
dne 48575
intro 48576
gen 48577
mp 48572 48573 48578
= 25 222
imp 48580 89
all 48581
imp 48582 89
spec 174 17 23430
imp 47783 363
spec 48585 1 4386
imp 635 21920
spec 175 17 4386
spec 48587 1 48588
mp 121 48589 4386
subst 21577 193 5 46933 48590
mp 787 4386 48591
intro 48592
mp 326 48586 48593
mp 318 48584 48594
subst 47779 193 5 46933 48595
mp 48583 4386 48596
intro 48597
gen 48598
mp 196 48484 48599
intro 48600
dne 48601
mp 48565 4386 48602
intro 48603
spec 97 6 4386
subst 47704 0 1 47693 48605
mp 48565 4386 48606
intro 48607
mp 192 48604 48608
intro 48609
dne 48610
intro 48611
gen 48612
intro 48613
gen 48614
mp 48569 48579 48615
mp 207 48561 48616
intro 48617
= 193 0
imp 48619 89
imp 1725 89
all 48621
imp 48622 89
imp 48620 48623
imp 198 48624
all 48625
imp 4874 89
imp 4877 89
all 48628
imp 48629 89
imp 48627 48630
ind 198
mp 4874 4386 15619
intro 48633
dne 48634
intro 48635
mp 48631 48632 48636
= 193 193
spec 48621 1 4386
mp 48638 48639 21480
intro 48640
intro 48641
intro 48642
gen 48643
mp 48626 48637 48644
mp 199 48618 48645
intro 48646
mp 186 48469 4386
spec 110 1 4386
spec 109 5 48649
mp 17915 48650 18379
mp 204 48648 48651
mp 37812 37813 48652
intro 48653
intro 48654
gen 48655
gen 48656
mp 190 48647 48657
intro 48658
nz 1
law 48660
+ 5 193
= 48662 23534
+ 1 6
= 48664 23593
= 6 0
imp 48665 48666
+ 1 168
= 48668 13
= 168 5
imp 48669 48670
all 48671
spec 46 193 4386
spec 48672 0 48673
spec 48667 5 48674
+ 17 6
= 48676 1
= 1 21071
refl 23534
law 48679
subst 48678 23534 5 23538 48680
subst 46170 5 23534 48681 4386
+ 17 12227
= 48683 1
spec 20021 1 20027
subst 48684 12229 46167 46177 48685
= 48676 25
refl 48662
law 48688
subst 48687 193 216 46210 48689
subst 48677 45123 46167 48686 48690
subst 48677 46167 7 46188 48691
subst 48677 7 23534 48682 48692
mp 48663 48675 48693
mp 48619 48661 48694
mp 89 4386 48695
intro 48696
gen 48697
mp 179 4386 48698
intro 48699
dne 48700
intro 48701
gen 48702
mp 182 48659 48703
intro 48704
spec 48055 1 4386
= 40907 193
= 1 135
refl 25
law 48709
subst 48708 25 5 4386 48710
subst 18376 5 25 48711 18378
+ 51 42
= 1 778
= 778 1
+ 42 51
+ 5 112
+ 48717 51
= 48718 1
+ 1 19878
spec 45124 17 45126
+ 1 20010
+ 5 20956
= 48723 8
refl 48722
law 48725
subst 48724 20010 19878 20962 48726
+ 48717 1
= 48728 20023
spec 22 17 43678
spec 48729 51 48730
subst 48719 48722 48720 48727 48731
subst 48719 48720 48713 48721 48732
s 42
= 1 48718
+ 42 0
s 48736
+ 48717 0
s 48738
= 48739 193
add0 42
law 48741
refl 48737
law 48743
subst 48740 48736 42 48742 48744
addS 42 0
law 48746
subst 48719 48737 48734 48745 48747
refl 48716
law 48749
subst 48735 48716 48734 48748 48750
= 778 193
spec 20960 1 20961
refl 40960
law 48754
subst 48752 25 42 48753 48755
subst 48715 48734 48716 48751 48756
subst 48715 48716 48713 48733 48757
subst 48714 40960 48713 48758 48755
+ 20916 5
= 48760 1
+ 51 135
= 48762 216
refl 20020
law 48764
subst 48763 25 42 48753 48765
spec 21021 1 21022
subst 48761 20020 48713 48766 48767
= 40907 13
refl 169
law 48770
subst 48769 168 19878 21087 48771
subst 40965 46178 48713 48768 48772
subst 40965 48713 40960 48759 48773
subst 48707 25 5 48712 48774
mp 170 48706 48775
intro 48776
mp 48057 4386 48777
intro 48778
gen 48779
mp 107 4386 48780
intro 48781
dne 48782
intro 48783
gen 48784
gen 48785
mp 176 48705 48786
intro 48787
spec 130 1 4386
+ 113 5
= 48790 18
= 20980 113
= 20979 112
imp 48792 48793
= 41254 8
= 23672 5
imp 48795 48796
all 48797
spec 40 113 4386
spec 48798 17 48799
spec 48794 5 48800
+ 20979 17
= 48802 1
+ 1 48717
+ 133 5
= 1 48805
= 48805 1
+ 17 127
+ 48808 5
= 48809 1
+ 5 20959
spec 32 112 43947
+ 17 20979
= 48813 25
refl 20023
law 48815
subst 48814 113 20959 23939 48816
+ 48808 1
+ 17 128
= 48818 48819
spec 20102 112 20103
spec 48820 1 48821
subst 48810 20023 48811 48817 48822
subst 48810 48811 48804 48812 48823
= 48805 13
spec 23805 5 23806
refl 159
law 48827
subst 48825 135 48717 48826 48828
subst 48807 48728 48804 48824 48829
subst 48806 159 48804 48830 48828
+ 20959 5
+ 5 127
+ 48833 17
= 48834 1
+ 1 135
+ 5 133
= 48837 8
refl 48836
law 48839
subst 48838 135 48717 48826 48840
+ 48833 1
= 48842 20932
spec 22 112 43678
spec 48843 5 48844
subst 48835 48836 48804 48841 48845
= 48802 42
refl 48790
law 48848
subst 48847 113 20959 23939 48849
subst 48803 48832 48804 48846 48850
subst 48803 48804 159 48831 48851
subst 48803 159 18 4386 48852
mp 48791 48801 48853
mp 114 48789 48854
intro 48855
mp 132 4386 48856
intro 48857
gen 48858
mp 162 4386 48859
intro 48860
dne 48861
intro 48862
gen 48863
gen 48864
gen 48865
mp 167 48788 48866
intro 48867
* 364 112
+ 48869 1
= 48870 146
imp 48871 89
all 48872
imp 48873 89
* 512 127
+ 48875 1
= 48876 48869
imp 48877 89
all 48878
imp 48879 89
+ 1127 44173
+ 48869 48881
= 48882 146
spec 48878 48881 4386
+ 39243 64
+ 48875 48885
= 48886 966
= 1 1155
refl 475
law 48889
subst 48888 475 127 4386 48890
subst 42517 127 475 48891 42519
* 1155 5
+ 39243 48893
+ 48875 48894
* 1155 1
= 48895 48896
subst 23938 113 17 4386 23941
subst 19858 17 113 48898 19860
= 48895 1
+ 1127 1023
+ 33525 48901
+ 64 48902
* 475 113
* 1155 20979
= 1 48905
= 48905 1
+ 5 364
* 48908 20959
+ 17 512
* 48910 48833
= 48911 1
+ 64 1127
+ 33525 1023
+ 48913 48914
+ 44325 39243
+ 813 38711
+ 48916 48917
= 48918 1
+ 1127 48914
+ 64 48920
+ 39243 48917
+ 44325 48922
= 48923 44343
+ 39243 43609
+ 813 45625
= 48925 48926
spec 46604 33525 46605
spec 48927 1023 48928
refl 48921
law 48930
subst 48924 48920 48902 48929 48931
+ 48916 1
+ 44325 45625
= 48933 48934
spec 44453 1127 44454
spec 48935 48914 48936
subst 48919 48921 48903 48932 48937
* 5 20959
* 364 20959
+ 48939 48940
* 17 48833
* 512 48833
+ 48942 48943
= 48944 1
+ 48913 48940
+ 48916 48943
= 48947 48933
= 48943 1
+ 43872 48869
+ 44147 48875
= 48951 1
+ 33525 48869
+ 813 48875
= 48954 43609
spec 44154 112 44155
refl 48953
law 48957
subst 48955 48869 1023 48956 48958
+ 1 48875
= 48951 48960
refl 48950
law 48962
subst 48961 43872 33525 44156 48963
subst 48952 48953 48914 48959 48964
* 512 8
+ 44147 44153
= 48966 48967
* 519 8
* 519 5
+ 48970 46748
= 48969 48971
all 48972
spec 74 364 4386
spec 48973 1 48974
spec 48968 112 48975
subst 48949 48950 48914 48965 48976
refl 48946
law 48978
subst 48948 48940 48914 48977 48979
+ 1 48943
= 48944 48981
= 48942 1
+ 59 1127
+ 69 39243
= 48985 46441
refl 48984
law 48987
subst 48986 59 64 45681 48988
spec 19940 1 19941
spec 72 112 48990
subst 48983 48984 48913 48989 48991
refl 48941
law 48993
subst 48982 48939 48913 48992 48994
subst 48945 48946 48915 48980 48995
* 48910 1
+ 70 44153
= 48997 48998
* 135 1
+ 292 59
= 49000 49001
all 49002
spec 80 5 4386
spec 49003 364 49004
spec 48999 20959 49005
subst 48912 48941 48915 48996 49006
subst 48912 48915 48903 48938 49007
* 48908 113
* 48910 20979
= 49010 48997
refl 49009
law 49012
subst 49011 113 20959 23939 49013
* 1 20979
= 48905 49015
spec 35071 5 35072
refl 48904
law 49018
subst 49016 475 48908 49017 49019
subst 48907 49009 48909 49014 49020
subst 48907 48909 48903 49008 49021
subst 48906 48904 48903 49022 49019
+ 33525 1127
+ 64 49024
+ 1023 49025
+ 813 39243
+ 44325 49027
+ 38711 49028
= 49029 1
+ 1023 49024
+ 64 49031
+ 38711 49027
+ 44325 49033
= 49034 44343
= 49033 1
+ 1023 1127
+ 33525 49037
+ 38711 39243
+ 813 49039
= 49040 43609
+ 38711 1
+ 1 38711
= 49042 49043
spec 15 1023 4386
spec 49044 1127 49045
refl 49038
law 49047
subst 49041 49037 48901 49046 49048
+ 38711 43609
+ 813 49042
= 49050 49051
+ 39193 8
+ 39193 1
+ 5 49054
= 49053 49055
all 49056
spec 34 1023 4386
spec 49057 33525 49058
spec 49052 1127 49059
subst 49036 49038 48902 49049 49060
refl 49032
law 49062
subst 49035 49031 48902 49061 49063
+ 38711 44343
+ 44325 49042
= 49065 49066
spec 49057 64 49058
spec 49067 49024 49068
subst 49030 49032 48903 49064 49069
* 475 1
+ 1127 49071
+ 1023 49072
+ 38711 48894
= 49074 49042
= 48894 1
+ 64 33525
+ 1127 49077
+ 44325 813
+ 39243 49079
= 49080 1
+ 1127 33525
+ 64 49082
+ 39243 813
+ 44325 49084
= 49085 44343
spec 46442 33525 46443
refl 49083
law 49088
subst 49086 49082 49024 49087 49089
+ 39243 44343
= 49091 48934
spec 46604 64 46605
spec 49092 33525 49093
subst 49081 49083 49025 49090 49094
= 48894 45625
= 48893 1
* 48908 1
* 48910 5
= 49099 1
+ 59 43872
+ 69 44147
= 49102 1
+ 64 43872
+ 44325 44147
= 49105 44343
refl 49104
law 49107
subst 49106 43872 33525 44156 49108
= 49102 44160
refl 49101
law 49111
subst 49110 59 64 45681 49112
subst 49103 49104 49077 49109 49113
spec 48999 1 49005
subst 49100 49101 49077 49114 49115
= 48893 64
refl 49071
law 49118
subst 49117 475 48908 49017 49119
subst 49097 49098 49077 49116 49120
refl 49072
law 49122
subst 49096 49071 49077 49121 49123
subst 49076 49078 49025 49095 49124
refl 49073
law 49126
subst 49075 49072 49025 49125 49127
+ 1 48894
= 48895 49129
+ 48869 49072
refl 49131
law 49132
subst 49130 48869 1023 48956 49133
subst 48900 49073 49026 49128 49134
subst 48900 49026 48903 49070 49135
subst 48900 48903 48904 49023 49136
subst 48897 113 17 48899 49137
subst 48887 475 127 48892 49138
mp 48883 48884 49139
intro 49140
mp 48880 4386 49141
intro 49142
gen 49143
mp 116 4386 49144
intro 49145
dne 49146
mp 48874 4386 49147
intro 49148
gen 49149
mp 131 4386 49150
intro 49151
dne 49152
intro 49153
intro 49154
gen 49155
gen 49156
gen 49157
gen 49158
mp 158 48868 49159
intro 49160
+ 34952 1
= 49162 133
imp 49163 89
all 49164
imp 49165 89
+ 1522 1
= 49167 34952
imp 49168 89
all 49169
imp 49170 89
+ 34952 8
= 49172 133
spec 49169 8 4386
+ 1522 18
= 49175 20959
+ 1155 1
= 49175 49177
= 49175 1
+ 5 34960
+ 1 49180
+ 475 113
+ 1155 20979
= 1 49183
= 49183 1
+ 48908 20959
+ 48910 48833
= 49187 1
+ 1 34960
+ 5 49189
spec 32 34960 43947
+ 364 20959
+ 5 49192
+ 512 48833
+ 17 49194
= 49195 25
= 49194 1
+ 1 34952
+ 5 1522
= 49199 8
refl 49198
law 49201
subst 49200 34952 34960 35073 49202
spec 34980 1 34981
spec 12312 112 49204
subst 49197 49198 49189 49203 49205
refl 49193
law 49207
subst 49196 49192 49189 49206 49208
+ 48910 1
+ 17 12310
= 49210 49211
spec 20102 364 20103
spec 49212 20959 49213
subst 49188 49193 49190 49209 49214
subst 49188 49190 49181 49191 49215
+ 48908 113
+ 48910 20979
= 49218 49210
refl 49217
law 49220
subst 49219 113 20959 23939 49221
+ 1 20979
= 49183 49223
refl 49182
law 49225
subst 49224 475 48908 49017 49226
subst 49185 49217 49186 49222 49227
subst 49185 49186 49181 49216 49228
subst 49184 49182 49181 49229 49226
+ 34960 13
+ 32275 43687
= 49232 1
+ 1 48908
+ 112 49234
+ 5 48910
+ 127 49236
= 49237 1
+ 112 48908
+ 1 49239
+ 127 48910
+ 5 49241
= 49242 8
+ 127 25
= 49244 48819
spec 23905 5 23906
spec 49245 364 49246
refl 49240
law 49248
subst 49243 49239 49180 49247 49249
spec 20933 48908 44090
subst 49238 49240 49181 49250 49251
+ 364 13
+ 112 49253
+ 512 43687
+ 127 49255
= 49256 128
= 49255 1
+ 1 475
+ 5 1155
= 49260 8
refl 49259
law 49262
subst 49261 475 48908 49017 49263
spec 12312 5 49204
subst 49258 49259 49234 49264 49265
refl 49254
law 49267
subst 49257 49253 49234 49266 49268
spec 34993 13 34998
subst 49233 49254 49235 49269 49270
subst 49233 49235 49181 49252 49271
+ 34960 8
+ 32275 18
= 49274 34992
refl 49273
law 49276
subst 49275 8 13 43893 49277
+ 1 18
= 49175 49279
refl 49172
law 49281
subst 49280 34952 34960 35073 49282
subst 49179 49273 49231 49278 49283
subst 49179 49231 49181 49272 49284
subst 49179 49181 49182 49230 49285
subst 49178 113 17 48899 49286
subst 49176 475 127 48892 49287
mp 49173 49174 49288
intro 49289
mp 49171 4386 49290
intro 49291
gen 49292
mp 116 4386 49293
intro 49294
dne 49295
mp 49166 4386 49296
intro 49297
gen 49298
mp 131 4386 49299
intro 49300
dne 49301
intro 49302
intro 49303
gen 49304
gen 49305
gen 49306
gen 49307
mp 145 49161 49308
intro 49309
= 20931 17
spec 47970 8 4386
+ 364 18
= 49313 1
= 49313 13
= 1 23672
subst 49316 20979 112 4386 41378
subst 26098 112 20979 49317 26273
+ 1 48833
+ 23672 5
= 1 49320
= 49320 1
+ 41560 5
= 49323 1
+ 5 23432
spec 32 127 43947
+ 17 475
= 49327 25
refl 20932
law 49329
subst 49328 128 23432 23436 49330
+ 41560 1
+ 17 12241
= 49332 49333
spec 20102 127 20103
spec 49334 1 49335
subst 49324 20932 49325 49331 49336
subst 49324 49325 49319 49326 49337
= 49320 13
spec 12243 5 12244
refl 20980
law 49341
subst 49339 20979 48833 49340 49342
subst 49322 48842 49319 49338 49343
subst 49321 20980 49319 49344 49342
+ 127 13
+ 364 43687
= 49347 1
+ 5 23672
= 49349 8
refl 49223
law 49351
subst 49350 20979 48833 49340 49352
spec 12313 1 12314
spec 23904 5 49354
subst 49348 49223 49319 49353 49355
= 49313 12241
refl 20931
law 49358
subst 49357 8 13 43893 49359
subst 49314 49346 49319 49356 49360
subst 49314 49319 20980 49345 49361
subst 49315 20979 112 49318 49362
subst 49314 113 17 48899 49363
mp 49311 49312 49364
intro 49365
mp 47972 4386 49366
intro 49367
gen 49368
mp 116 4386 49369
intro 49370
dne 49371
mp 43212 4386 49372
intro 49373
gen 49374
mp 116 4386 49375
intro 49376
dne 49377
intro 49378
intro 49379
gen 49380
gen 49381
gen 49382
mp 126 49310 49383
intro 49384
= 23534 1
spec 106 0 4386
= 21071 1
subst 49388 5 1 4386 23538
mp 49386 49387 49389
intro 49390
intro 49391
gen 49392
gen 49393
mp 111 49385 49394
intro 49395
= 34179 193
spec 100 51 4386
subst 2002 193 216 46210 21480
subst 46196 216 193 49399 46194
mp 49397 49398 49400
intro 49401
gen 49402
mp 103 49396 49403
intro 49404
spec 95 1 4386
spec 3 1 4386
mp 3 49406 49407
intro 49408
gen 49409
mp 98 49405 49410
intro 49411
= 23593 1
spec 90 0 4386
mp 49413 49414 46200
intro 49415
gen 49416
mp 93 49412 49417
intro 49418
* 69 193
* 5 193
* 17 49421
= 49420 49422
imp 84 49423
all 49424
* 59 0
* 5 20783
= 49426 49427
ind 84
* 69 0
= 49430 1
* 5 0
* 17 0
= 49433 70
= 1 49432
mul0 1
law 49436
refl 20783
law 49438
subst 49435 20783 0 49437 49439
refl 49432
law 49441
subst 49434 0 20783 49440 49442
= 1 49433
mul0 5
law 49445
subst 49444 49432 0 49446 49442
subst 6414 49432 49427 49443 49447
mul0 59
law 49449
subst 49431 0 49427 49448 49450
mp 49428 49429 49451
* 348 6
= 49453 1
+ 82 69
* 348 5
+ 49456 348
= 49457 1
+ 83 69
+ 46855 348
= 49460 1
+ 59 5
* 17 49462
+ 69 17
* 112 49464
= 49465 292
* 17 6
= 1 49467
mulS 5 1
law 49469
refl 49421
law 49471
subst 49468 49421 49462 49470 49472
refl 49463
law 49474
subst 49466 49462 49421 49473 49475
= 1 49465
+ 69 1
* 112 49478
+ 46855 292
= 49479 49480
spec 44520 59 44521
spec 49481 5 49482
subst 49477 49463 49459 49483 49475
subst 49461 49463 49422 49476 49484
= 49457 45980
refl 49455
law 49487
subst 49486 82 83 4386 49488
subst 49458 49459 49422 49485 49489
mulS 69 1
law 49491
subst 49454 49455 49422 49490 49492
intro 49493
gen 49494
mp 49425 49452 49495
gen 49496
gen 49497
mp 87 49419 49498
intro 49499
* 4051 5
= 49501 1
* 1 18
* 5 4051
= 49504 1
+ 18500 64
+ 1127 44325
= 49507 1
+ 70 64
+ 148 44325
+ 148 1
= 49510 49511
spec 66 1 4386
spec 65 5 49513
refl 49509
law 49515
subst 49512 64 59 49514 49516
+ 1 44325
= 49507 49518
spec 65 17 49513
refl 49506
law 49521
subst 49519 18500 70 49520 49522
subst 49508 49509 77 49517 49523
* 5 113
+ 1127 59
= 49525 49526
spec 73 17 43771
spec 49527 5 49528
subst 49505 49506 77 49524 49529
* 4051 1
* 1 4051
= 49531 49532
spec 66 18 4386
spec 49533 1 49534
subst 49502 49503 77 49530 49535
gen 49536
gen 49537
gen 49538
mp 81 49500 49539
intro 49540
* 17 48662
* 17 193
+ 69 49543
= 49542 49544
imp 72 49545
all 49546
* 5 23593
+ 59 49432
= 49548 49549
ind 72
* 17 23534
= 49552 1
= 69 1
+ 59 0
+ 69 0
= 49556 49478
refl 49555
law 49558
subst 49557 0 49432 49447 49559
= 1 49556
add0 59
law 49562
subst 49561 49555 59 49563 49559
subst 49554 49555 49549 49560 49564
= 49552 70
refl 49548
law 49567
subst 49566 23593 1 46200 49568
subst 49553 59 49549 49565 49569
mp 49550 49551 49570
* 112 48676
= 49572 1
* 17 9
* 112 28959
= 49575 1
+ 68 17
* 112 18
+ 49578 112
= 49579 1
+ 71 17
+ 348 148
+ 49582 112
= 49583 1
+ 70 17
+ 69 49585
+ 148 112
+ 348 49587
+ 348 1
= 49588 49589
* 112 6
= 1 49591
mulS 17 1
law 49593
refl 49543
law 49595
subst 49592 49543 49585 49594 49596
refl 49586
law 49598
subst 49590 49585 49543 49597 49599
+ 49582 1
+ 348 49511
= 49601 49602
+ 44297 5
+ 49604 1
+ 44297 8
= 49605 49606
all 49607
spec 23 69 4386
spec 49608 70 49609
spec 49603 17 49610
subst 49584 49586 49544 49600 49611
= 49579 20959
refl 49577
law 49614
subst 49613 68 71 4386 49615
subst 49580 49581 49544 49612 49616
mulS 17 8
law 49618
subst 49576 49577 49544 49617 49619
= 49572 292
addS 5 1
law 49622
refl 49542
law 49624
subst 49621 48662 9 49623 49625
subst 49573 49574 49544 49620 49626
intro 49627
gen 49628
mp 49547 49571 49629
gen 49630
gen 49631
mp 75 49541 49632
intro 49633
= 49421 48175
imp 65 49635
all 49636
= 20783 48
ind 65
= 49432 1
* 0 5
= 1 49641
spec 49 1 4386
refl 48
law 49644
subst 49642 48 0 49643 49645
subst 49640 0 48 49646 49437
mp 49638 49639 49647
= 49467 1
= 49464 1
+ 64 5
* 6 17
= 1 49652
spec 62 1 4386
spec 61 5 49654
refl 48175
law 49656
subst 49653 48175 49651 49655 49657
= 49464 42
refl 49462
law 49660
subst 49659 59 64 4386 49661
subst 49650 49651 48175 49658 49662
subst 49649 49462 48175 49663 49470
intro 49664
gen 49665
mp 49637 49648 49666
gen 49667
mp 67 49634 49668
intro 49669
* 6 193
+ 49421 193
= 49671 49672
imp 61 49673
all 49674
+ 20783 0
= 48293 49676
ind 61
= 48297 1
+ 49432 0
= 1 49680
add0 20783
law 49682
refl 49676
law 49684
subst 49681 49676 20783 49683 49685
subst 6414 20783 49676 49686 49440
subst 49679 0 49676 49687 48301
mp 49677 49678 49688
* 168 6
= 49690 1
+ 46406 168
= 49692 1
+ 60 6
+ 69 5
+ 49695 168
= 49696 1
+ 60 5
s 49698
+ 49695 17
s 49700
= 49701 1
+ 49462 1
s 49703
+ 49464 5
s 49705
= 49706 1
+ 49462 193
+ 49464 6
= 49709 48664
refl 49708
law 49711
subst 49710 49462 49421 49473 49712
= 1 49709
addS 49462 1
law 49715
subst 49714 49708 49704 49716 49712
subst 49707 49708 49672 49713 49717
= 49701 193
+ 49695 1
+ 49478 5
= 49720 49721
+ 445 1
+ 49589 5
= 49723 49724
all 49725
spec 29 59 4386
spec 49726 1 49727
spec 49722 5 49728
refl 49699
law 49730
subst 49719 49698 49703 49729 49731
subst 49702 49704 49672 49718 49732
addS 60 5
law 49734
subst 49697 49699 49672 49733 49735
= 49692 48668
subst 49737 58 60 4386 48418
subst 49693 49694 49672 49736 49738
mulS 6 1
law 49740
subst 49691 48416 49672 49739 49741
intro 49742
gen 49743
mp 49675 49689 49744
gen 49745
mp 63 49670 49746
intro 49747
* 51 193
= 49749 193
imp 56 49750
all 49751
* 51 0
= 49753 0
ind 56
mul0 51
law 49756
mp 49754 49755 49757
* 51 6
= 49759 1
+ 55 51
+ 794 51
= 49762 1
+ 55 0
s 49764
+ 794 0
s 49766
= 49767 1
s 55
= 795 193
refl 49769
law 49771
subst 49770 55 1 4386 49772
= 49767 193
add0 55
law 49775
refl 49765
law 49777
subst 49774 49764 55 49776 49778
subst 49768 49769 193 49773 49779
addS 55 0
law 49781
subst 49763 49765 193 49780 49782
mulS 51 1
law 49784
subst 49760 49761 193 49783 49785
intro 49786
gen 49787
mp 49752 49758 49788
mp 57 49748 49789
intro 49790
= 19916 1
+ 20783 1
+ 49432 5
= 49794 1
= 49794 13
refl 49793
law 49797
subst 49796 20783 0 49437 49798
subst 49795 2 1 49407 49799
mulS 1 0
law 49801
subst 49792 49793 1 49800 49802
gen 49803
mp 54 49791 49804
intro 49805
* 0 193
= 49807 0
imp 49 49808
all 49809
* 0 0
= 49811 0
ind 49
mul0 0
law 49814
mp 49812 49813 49815
* 0 6
= 49817 1
+ 48 0
+ 49641 0
= 49820 1
add0 48
law 49822
subst 49821 48 0 4386 49823
mulS 0 1
law 49825
subst 49818 49819 0 49824 49826
intro 49827
gen 49828
mp 49810 49816 49829
mp 50 49806 49830
intro 49831
= 113 25
imp 49833 18237
= 128 8
imp 49835 1706
all 49836
spec 40 17 4386
spec 49837 5 49838
spec 49834 1 49839
= 135 1
= 48717 1
spec 14 5 46193
subst 49842 13 8 49843 4386
subst 49841 42 8 49844 48753
mp 36 49840 49845
intro 49846
gen 49847
gen 49848
gen 49849
mp 47 49832 49850
intro 49851
+ 17 193
= 49853 48662
imp 49854 37
imp 38 49855
all 49856
= 23534 23593
imp 49858 104
ind 38
subst 49388 23593 1 46200 4386
subst 17914 23534 1 49861 48681
intro 49862
mp 49859 49860 49863
= 40960 9
inj 25 8
law 49866
+ 112 6
= 49868 1
subst 49869 48662 9 49623 4386
= 1 49868
addS 17 1
law 49872
refl 49853
law 49874
subst 49871 49853 40960 49873 49875
subst 48715 49853 9 49870 49876
mp 49865 49867 49877
mp 36 4386 49878
intro 49879
intro 49880
gen 49881
mp 49857 49864 49882
gen 49883
gen 49884
mp 41 49852 49885
intro 49886
+ 112 18
= 49888 1
+ 4051 5
= 49890 1
+ 43687 1
+ 23784 1
= 49893 44370
spec 20102 17 20103
spec 49894 1 49895
= 49890 13
spec 20960 5 20961
refl 19
law 49899
subst 49897 18 43687 49898 49900
subst 49891 49892 31 49896 49901
= 1 49890
+ 4051 1
= 49904 44369
spec 20982 5 20983
spec 49905 1 49906
subst 49903 19 20 49907 49900
subst 49889 19 31 49902 49908
gen 49909
gen 49910
gen 49911
mp 35 49887 49912
intro 49913
+ 17 13
+ 135 17
= 1 49916
spec 20982 1 20983
spec 20101 5 49918
refl 26
law 49920
subst 49917 26 49915 49919 49921
= 49888 113
refl 20
law 49924
subst 49923 8 13 43893 49925
subst 49889 49915 26 49922 49926
subst 49891 20 26 49927 49907
gen 49928
gen 49929
gen 49930
mp 30 49914 49931
intro 49932
+ 18 193
+ 17 48662
= 49934 49935
imp 21 49936
all 49937
+ 8 0
+ 5 23593
= 49939 49940
ind 21
+ 18 0
= 49943 1
= 18 25
= 1 23534
refl 23593
law 49947
subst 49946 23593 1 46200 49948
refl 8
law 49950
subst 49945 1 23593 49949 49951
add0 8
law 49953
subst 49944 8 49940 49952 49954
mp 49941 49942 49955
+ 4051 6
= 49957 1
s 19
s 49890
= 49960 1
s 20
s 49888
= 49963 1
+ 17 9
+ 112 28959
= 49966 113
= 1 48676
subst 49968 48662 9 49623 48689
refl 49965
law 49970
subst 49967 9 48662 49969 49971
= 1 49966
addS 17 8
law 49974
subst 49973 49965 49962 49975 49971
subst 49964 49965 49935 49972 49976
= 49960 193
refl 49959
law 49979
subst 49978 19 20 4386 49980
subst 49961 49962 49935 49977 49981
addS 18 1
law 49983
subst 49958 49959 49935 49982 49984
intro 49985
gen 49986
mp 49938 49956 49987
gen 49988
gen 49989
mp 24 49933 49990
intro 49991
= 48662 46162
imp 14 49993
all 49994
= 23593 2
ind 14
= 1 23524
refl 2
law 49999
subst 49998 2 1 49407 50000
subst 49386 1 2 50001 46200
mp 49996 49997 50002
= 28959 1
s 13
= 1 46165
spec 11 1 4386
spec 10 5 50007
subst 50006 46162 50005 50008 46212
= 28959 193
refl 9
law 50011
subst 50010 8 13 4386 50012
subst 50004 50005 46162 50009 50013
subst 48677 9 46162 50014 49623
intro 50015
gen 50016
mp 49995 50003 50017
gen 50018
mp 16 49992 50019
intro 50020
+ 6 193
s 48662
= 50022 50023
imp 10 50024
all 50025
+ 193 0
= 50027 46197
ind 10
= 23587 1
subst 1725 1 23593 49949 21480
add0 193
law 50032
subst 50030 193 46197 50031 50033
mp 50028 50029 50034
+ 168 6
= 50036 1
s 7
s 46168
= 50039 1
s 9
s 28959
= 50042 193
refl 50041
law 50044
subst 50043 9 48662 49969 50045
= 50039 193
refl 50038
law 50048
subst 50047 7 9 4386 50049
subst 50040 50041 50023 50046 50050
addS 6 1
law 50052
subst 50037 50038 50023 50051 50053
intro 50054
gen 50055
mp 50026 50035 50056
gen 50057
mp 12 50021 50058
intro 50059
+ 0 193
= 50061 193
imp 3 50062
all 50063
+ 0 0
= 50065 0
ind 3
add0 0
law 50068
mp 50066 50067 50069
+ 0 6
= 50071 1
s 2
= 23525 193
refl 50073
law 50075
subst 50074 2 1 4386 50076
addS 0 1
law 50078
subst 50072 50073 193 50077 50079
intro 50080
gen 50081
mp 50064 50070 50082
mp 4 50060 50083"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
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
theorem bodyOk : done Peanis.Theory.pa target part21.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 4 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 5 result5
    (link Peanis.Theory.pa target part5.rest 10 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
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
    (link Peanis.Theory.pa target part20.rest 1 result21 bodyOk))))))))))))))))))))))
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
