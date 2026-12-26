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
imp 791 7"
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
imp 3713 89
imp 3679 3714
imp 3715 89
imp 3716 89
imp 3560 3717
imp 3718 89
imp 3719 89
imp 3410 3720
imp 3721 89
imp 3722 89
imp 3323 3723
imp 3724 89
imp 3725 89
imp 3674 3726
imp 3727 89
imp 3728 89
imp 3608 3729
imp 3730 89
hyp
* 849 0
= 169 3733
imp 3734 89
all 3735
imp 3736 89
* 168 0
s 3738
= 7 3739
imp 3740 89
all 3741
imp 3742 89
* 1 3739
+ 3744 5
= 0 3745
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
imp 3743 3750
imp 3751 89
imp 3752 264
imp 3737 3753
all 3754
all 3755
s 3733
* 3757 5
s 3758
= 216 3759
imp 3760 89
all 3761
imp 3762 89
* 1 3759
+ 3764 0
= 17 3765
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
imp 3763 3770
imp 3771 89
+ 3733 51
s 3773
* 3774 5
s 3775
= 665 3776
imp 3777 89
all 3778
imp 3779 89
* 1 3776
+ 3781 112
= 17 3782
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
imp 3780 3787
imp 3788 89
s 222
+ 3790 1
+ 3733 848
s 3792
* 3793 5
s 3794
= 3791 3795
imp 3796 89
all 3797
imp 3798 89
* 1 3795
+ 3800 222
= 17 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 3799 3806
imp 3807 89
imp 3808 89
imp 3789 3809
imp 3810 89
imp 3811 89
imp 3772 3812
imp 3813 89
imp 3814 89
imp 3756 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
= 562 3776
imp 3823 89
all 3824
imp 3825 89
+ 3781 127
= 17 3827
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
imp 3826 3832
imp 3833 89
= 665 3795
imp 3835 89
all 3836
imp 3837 89
+ 3800 112
= 17 3839
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
imp 3838 3844
imp 3845 89
imp 3846 89
imp 3834 3847
imp 3848 89
imp 3849 89
imp 3772 3850
imp 3851 89
imp 3852 89
imp 3756 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
all 3861
= 1019 3759
imp 3863 89
all 3864
imp 3865 89
+ 3764 364
= 17 3867
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
imp 3866 3872
imp 3873 89
imp 3874 3850
imp 3875 89
imp 3876 89
imp 3756 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
all 3885
all 3886
imp 1015 3753
all 3888
all 3889
imp 3890 1077
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
all 3898
all 3899
all 3900
= 0 800
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 797 3906
imp 3907 89
imp 3908 264
imp 1015 3909
all 3910
all 3911
imp 3912 1077
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
all 3920
all 3921
all 3922
all 3923
spec 1090 0 3732
spec 3924 0 3925
spec 3901 0 3926
spec 3887 0 3927
spec 3862 1 3928
spec 3861 193 3929
= 3325 3253
imp 3931 89
all 3932
imp 3933 89
+ 3258 563
= 112 3935
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
imp 3934 3940
imp 3941 89
imp 3942 89
imp 3251 3943
imp 3944 89
imp 3945 89
imp 3306 3946
imp 3947 89
imp 3948 89
imp 3221 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
= 3412 3253
imp 3961 89
all 3962
imp 3963 89
+ 3258 1264
= 112 3965
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
imp 3964 3970
imp 3971 89
imp 3972 89
imp 3479 3973
imp 3974 89
imp 3975 89
imp 3306 3976
imp 3977 89
imp 3978 89
imp 3221 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
* 880 0
s 3991
= 665 3992
imp 3993 89
all 3994
imp 3995 89
* 1 3992
+ 3997 112
= 0 3998
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
imp 3996 4003
imp 4004 89
* 897 0
s 4006
= 169 4007
imp 4008 89
all 4009
imp 4010 89
* 1 4007
+ 4012 17
= 0 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4011 4018
imp 4019 89
* 914 0
s 4021
= 7 4022
imp 4023 89
all 4024
imp 4025 89
* 1 4022
+ 4027 5
= 0 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 4026 4033
imp 4034 89
imp 4035 89
imp 4020 4036
imp 4037 89
imp 4038 89
imp 4005 4039
imp 4040 89
* 1397 0
s 4042
= 169 4043
imp 4044 89
all 4045
imp 4046 89
* 1 4043
+ 4048 17
= 0 4049
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
imp 4047 4054
imp 4055 89
* 1414 0
s 4057
= 1680 4058
imp 4059 89
all 4060
imp 4061 89
* 1 4058
+ 4063 51
= 0 4064
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
imp 4062 4069
imp 4070 89
* 1431 0
s 4072
= 665 4073
imp 4074 89
all 4075
imp 4076 89
* 1 4073
+ 4078 112
= 0 4079
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
imp 4077 4084
imp 4085 89
imp 4086 89
imp 4071 4087
imp 4088 89
imp 4089 89
imp 4056 4090
imp 4091 89
imp 4092 89
imp 1667 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 1660 4098
imp 1663 4099
all 4100
= 1726 4043
imp 4102 89
all 4103
imp 4104 89
+ 4048 519
= 0 4106
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
imp 4105 4111
imp 4112 89
= 665 4058
imp 4114 89
all 4115
imp 4116 89
+ 4063 112
= 0 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 4117 4123
imp 4124 89
= 169 4073
imp 4126 89
all 4127
imp 4128 89
+ 4078 17
= 0 4130
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
imp 4129 4135
imp 4136 89
imp 4137 89
imp 4125 4138
imp 4139 89
imp 4140 89
imp 4113 4141
imp 4142 89
imp 4143 89
imp 1724 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
= 562 4043
imp 4150 89
all 4151
imp 4152 89
+ 4048 127
= 0 4154
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
imp 4153 4159
imp 4160 89
= 169 4058
imp 4162 89
all 4163
imp 4164 89
+ 4063 17
= 0 4166
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
imp 4165 4171
imp 4172 89
= 1019 4073
imp 4174 89
all 4175
imp 4176 89
+ 4078 364
= 0 4178
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
imp 4177 4183
imp 4184 89
imp 4185 89
imp 4173 4186
imp 4187 89
imp 4188 89
imp 4161 4189
imp 4190 89
imp 4191 89
imp 1724 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
imp 4149 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 1663 4203
imp 1720 4204
all 4205
all 4206
imp 4207 89
imp 4101 4208
imp 4209 89
imp 4210 89
imp 1662 4211
imp 4212 89
imp 4041 4213
imp 3564 4214
all 4215
all 4216
all 4217
all 4218
= 0 0
= 168 168
imp 4220 4221
= 0 193
= 112 0
= 7 0
imp 4225 89
all 4226
imp 4227 89
* 1397 112
s 4229
= 169 4230
imp 4231 89
all 4232
imp 4233 89
* 1 4230
+ 4235 17
= 127 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
imp 4234 4241
imp 4242 89
* 1414 112
s 4244
= 1680 4245
imp 4246 89
all 4247
imp 4248 89
* 1 4245
+ 4250 51
= 127 4251
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
imp 4249 4256
imp 4257 89
* 1431 112
s 4259
= 3325 4260
imp 4261 89
all 4262
imp 4263 89
* 1 4260
+ 4265 563
= 127 4266
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
imp 4264 4271
imp 4272 89
imp 4273 89
imp 4258 4274
imp 4275 89
imp 4276 89
imp 4243 4277
imp 4278 89
imp 4279 89
imp 4228 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4224 4285
imp 4223 4286
all 4287
= 0 6
= 127 193
* 1397 364
s 4291
= 216 4292
imp 4293 89
all 4294
imp 4295 89
* 1 4292
+ 4297 0
= 512 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 4296 4303
imp 4304 89
* 1414 364
s 4306
= 665 4307
imp 4308 89
all 4309
imp 4310 89
* 1 4307
+ 4312 112
= 512 4313
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
imp 4311 4318
imp 4319 89
* 1431 364
s 4321
= 169 4322
imp 4323 89
all 4324
imp 4325 89
* 1 4322
+ 4327 17
= 512 4328
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
imp 4326 4333
imp 4334 89
imp 4335 89
imp 4320 4336
imp 4337 89
imp 4338 89
imp 4305 4339
imp 4340 89
imp 4341 89
imp 4228 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
= 562 4292
imp 4348 89
all 4349
imp 4350 89
+ 4297 127
= 512 4352
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
imp 4351 4357
imp 4358 89
= 169 4307
imp 4360 89
all 4361
imp 4362 89
+ 4312 17
= 512 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 4363 4369
imp 4370 89
= 3455 4322
imp 4372 89
all 4373
imp 4374 89
+ 4327 1725
= 512 4376
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
imp 4375 4381
imp 4382 89
imp 4383 89
imp 4371 4384
imp 4385 89
imp 4386 89
imp 4359 4387
imp 4388 89
imp 4389 89
imp 4228 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
imp 4347 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4290 4401
imp 4289 4402
all 4403
all 4404
imp 4405 89
imp 4288 4406
imp 4407 89
imp 4408 89
imp 4222 4409
imp 4410 89
= 690 943
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
imp 941 4416
imp 4417 89
= 690 958
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
imp 956 4423
imp 4424 89
= 690 973
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 971 4430
imp 4431 89
imp 4432 89
imp 4425 4433
imp 4434 89
imp 4435 89
imp 4418 4436
imp 4437 89
= 798 1853
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 1852 4443
imp 4444 89
= 798 1865
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
imp 1864 4450
imp 4451 89
= 798 1877
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 1876 4457
imp 4458 89
imp 4459 89
imp 4452 4460
imp 4461 89
imp 4462 89
imp 4445 4463
imp 4464 89
imp 4465 89
imp 1667 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 1660 4471
imp 1663 4472
all 4473
= 1098 1904
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 1903 4479
imp 4480 89
= 1098 1550
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 1548 4486
imp 4487 89
= 1098 1565
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
imp 1563 4493
imp 4494 89
imp 4495 89
imp 4488 4496
imp 4497 89
imp 4498 89
imp 4481 4499
imp 4500 89
imp 4501 89
imp 1724 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
= 1098 1535
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
imp 1533 4512
imp 4513 89
= 1098 1924
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 1923 4519
imp 4520 89
= 1098 1936
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
imp 1935 4526
imp 4527 89
imp 4528 89
imp 4521 4529
imp 4530 89
imp 4531 89
imp 4514 4532
imp 4533 89
imp 4534 89
imp 1724 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
imp 4507 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 1663 4546
imp 1720 4547
all 4548
all 4549
imp 4550 89
imp 4474 4551
imp 4552 89
imp 4553 89
imp 1662 4554
imp 4555 89
imp 4438 4556
imp 567 4557
all 4558
all 4559
all 4560
all 4561
= 127 3299
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 3298 4567
imp 4568 89
= 127 3244
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
imp 3242 4574
imp 4575 89
= 127 3935
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 3934 4581
imp 4582 89
imp 4583 89
imp 4576 4584
imp 4585 89
imp 4586 89
imp 4569 4587
imp 4588 89
imp 4589 89
imp 4562 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
spec 3988 5 3732
spec 4596 1 3732
= 562 51
imp 4601 89
all 4602
imp 4603 89
imp 4604 3565
all 4605
all 4606
all 4607
all 4608
imp 4609 3815
imp 4610 89
spec 3596 0 3732
imp 3752 763
imp 3737 4613
all 4614
all 4615
* 3757 17
s 4617
= 216 4618
imp 4619 89
all 4620
imp 4621 89
* 1 4618
+ 4623 0
= 112 4624
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
imp 4622 4629
imp 4630 89
* 3774 17
s 4632
= 562 4633
imp 4634 89
all 4635
imp 4636 89
* 1 4633
+ 4638 127
= 112 4639
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 4637 4644
imp 4645 89
* 3793 17
s 4647
= 7 4648
imp 4649 89
all 4650
imp 4651 89
* 1 4648
+ 4653 5
= 112 4654
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
imp 4652 4659
imp 4660 89
imp 4661 89
imp 4646 4662
imp 4663 89
imp 4664 89
imp 4631 4665
imp 4666 89
= 1 222
imp 4220 4668
= 127 0
* 1397 127
s 4671
= 169 4672
imp 4673 89
all 4674
imp 4675 89
* 1 4672
+ 4677 17
= 364 4678
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 4676 4683
imp 4684 89
* 1414 127
s 4686
= 1680 4687
imp 4688 89
all 4689
imp 4690 89
* 1 4687
+ 4692 51
= 364 4693
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 4691 4698
imp 4699 89
* 1431 127
s 4701
= 665 4702
imp 4703 89
all 4704
imp 4705 89
* 1 4702
+ 4707 112
= 364 4708
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
imp 4706 4713
imp 4714 89
imp 4715 89
imp 4700 4716
imp 4717 89
imp 4718 89
imp 4685 4719
imp 4720 89
imp 4721 89
imp 4228 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4670 4727
imp 4223 4728
all 4729
= 364 193
* 1397 512
s 4732
= 216 4733
imp 4734 89
all 4735
imp 4736 89
* 1 4733
+ 4738 0
= 519 4739
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
imp 4737 4744
imp 4745 89
* 1414 512
s 4747
= 665 4748
imp 4749 89
all 4750
imp 4751 89
* 1 4748
+ 4753 112
= 519 4754
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
imp 4752 4759
imp 4760 89
* 1431 512
s 4762
= 169 4763
imp 4764 89
all 4765
imp 4766 89
* 1 4763
+ 4768 17
= 519 4769
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
imp 4767 4774
imp 4775 89
imp 4776 89
imp 4761 4777
imp 4778 89
imp 4779 89
imp 4746 4780
imp 4781 89
imp 4782 89
imp 4228 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
= 562 4733
imp 4789 89
all 4790
imp 4791 89
+ 4738 127
= 519 4793
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
imp 4792 4798
imp 4799 89
= 169 4748
imp 4801 89
all 4802
imp 4803 89
+ 4753 17
= 519 4805
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 4804 4810
imp 4811 89
= 1019 4763
imp 4813 89
all 4814
imp 4815 89
+ 4768 364
= 519 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4816 4822
imp 4823 89
imp 4824 89
imp 4812 4825
imp 4826 89
imp 4827 89
imp 4800 4828
imp 4829 89
imp 4830 89
imp 4228 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4788 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4731 4842
imp 4289 4843
all 4844
all 4845
imp 4846 89
imp 4730 4847
imp 4848 89
imp 4849 89
imp 4669 4850
imp 4851 89
imp 4604 2367
all 4853
all 4854
all 4855
all 4856
imp 4852 4857
imp 4667 4858
imp 4219 4859
imp 4616 4860
imp 3752 2396
imp 3737 4862
all 4863
all 4864
* 3757 112
s 4866
= 216 4867
imp 4868 89
all 4869
imp 4870 89
* 1 4867
+ 4872 0
= 127 4873
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 4871 4878
imp 4879 89
* 3774 112
s 4881
= 169 4882
imp 4883 89
all 4884
imp 4885 89
* 1 4882
+ 4887 17
= 127 4888
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 4886 4893
imp 4894 89
* 3793 112
s 4896
= 7 4897
imp 4898 89
all 4899
imp 4900 89
* 1 4897
+ 4902 5
= 127 4903
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
imp 4901 4908
imp 4909 89
imp 4910 89
imp 4895 4911
imp 4912 89
imp 4913 89
imp 4880 4914
imp 4915 89
imp 4220 1661
= 169 4292
imp 4918 89
all 4919
imp 4920 89
+ 4297 17
= 512 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4921 4927
imp 4928 89
= 1680 4307
imp 4930 89
all 4931
imp 4932 89
+ 4312 51
= 512 4934
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
imp 4933 4939
imp 4940 89
= 665 4322
imp 4942 89
all 4943
imp 4944 89
+ 4327 112
= 512 4946
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
imp 4945 4951
imp 4952 89
imp 4953 89
imp 4941 4954
imp 4955 89
imp 4956 89
imp 4929 4957
imp 4958 89
imp 4959 89
imp 4228 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 1660 4965
imp 4223 4966
all 4967
= 216 1460
imp 4969 89
all 4970
imp 4971 89
+ 1465 0
= 690 4973
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 4972 4978
imp 4979 89
imp 4980 1507
imp 4981 89
imp 4982 89
imp 4228 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
= 169 1475
imp 4989 89
all 4990
imp 4991 89
+ 1480 17
= 690 4993
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
imp 4992 4998
imp 4999 89
= 1019 1490
imp 5001 89
all 5002
imp 5003 89
+ 1495 364
= 690 5005
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
imp 5004 5010
imp 5011 89
imp 5012 89
imp 5000 5013
imp 5014 89
imp 5015 89
imp 1473 5016
imp 5017 89
imp 5018 89
imp 4228 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
imp 4988 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 1663 5030
imp 4289 5031
all 5032
all 5033
imp 5034 89
imp 4968 5035
imp 5036 89
imp 5037 89
imp 4917 5038
imp 5039 89
imp 4604 2753
all 5041
all 5042
all 5043
all 5044
imp 5040 5045
imp 4916 5046
imp 4219 5047
imp 4865 5048
all 5049
imp 3752 528
imp 3737 5051
all 5052
all 5053
* 3757 127
s 5055
= 665 5056
imp 5057 89
all 5058
imp 5059 89
* 1 5056
+ 5061 112
= 364 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5060 5067
imp 5068 89
* 3774 127
s 5070
= 169 5071
imp 5072 89
all 5073
imp 5074 89
* 1 5071
+ 5076 17
= 364 5077
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
imp 5075 5082
imp 5083 89
* 3793 127
s 5085
= 7 5086
imp 5087 89
all 5088
imp 5089 89
* 1 5086
+ 5091 5
= 364 5092
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
imp 5090 5097
imp 5098 89
imp 5099 89
imp 5084 5100
imp 5101 89
imp 5102 89
imp 5069 5103
imp 5104 89
= 169 4733
imp 5106 89
all 5107
imp 5108 89
+ 4738 17
= 519 5110
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
imp 5109 5115
imp 5116 89
= 1680 4748
imp 5118 89
all 5119
imp 5120 89
+ 4753 51
= 519 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
imp 5121 5127
imp 5128 89
= 665 4763
imp 5130 89
all 5131
imp 5132 89
+ 4768 112
= 519 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5133 5139
imp 5140 89
imp 5141 89
imp 5129 5142
imp 5143 89
imp 5144 89
imp 5117 5145
imp 5146 89
imp 5147 89
imp 4228 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 1660 5153
imp 1663 5154
all 5155
= 1726 1591
imp 5157 89
all 5158
imp 5159 89
+ 1596 519
= 739 5161
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
imp 5160 5166
imp 5167 89
imp 5168 1638
imp 5169 89
imp 5170 89
imp 4228 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
= 169 1606
imp 5177 89
all 5178
imp 5179 89
+ 1611 17
= 739 5181
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
imp 5180 5186
imp 5187 89
= 1019 1621
imp 5189 89
all 5190
imp 5191 89
+ 1626 364
= 739 5193
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 5192 5198
imp 5199 89
imp 5200 89
imp 5188 5201
imp 5202 89
imp 5203 89
imp 1604 5204
imp 5205 89
imp 5206 89
imp 4228 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
imp 5176 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 1663 5218
imp 1720 5219
all 5220
all 5221
imp 5222 89
imp 5156 5223
imp 5224 89
imp 5225 89
imp 1662 5226
imp 5227 89
imp 4604 2361
all 5229
all 5230
all 5231
all 5232
imp 5228 5233
imp 5105 5234
imp 4219 5235
imp 5054 5236
all 5237
all 5238
imp 3752 699
imp 2774 5240
all 5241
all 5242
imp 2782 4214
all 5244
all 5245
all 5246
all 5247
imp 5248 2973
imp 5243 5249
all 5250
all 5251
all 5252
= 739 692
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
imp 689 5258
imp 5259 89
imp 3752 5260
imp 2774 5261
all 5262
all 5263
= 519 2795
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 2793 5269
imp 5270 89
= 519 2810
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 2808 5276
imp 5277 89
= 519 2825
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
imp 2823 5283
imp 5284 89
imp 5285 89
imp 5278 5286
imp 5287 89
imp 5288 89
imp 5271 5289
imp 5290 89
= 739 2843
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
imp 2842 5296
imp 5297 89
= 739 2855
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
imp 2854 5303
imp 5304 89
= 739 2867
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 2866 5310
imp 5311 89
imp 5312 89
imp 5305 5313
imp 5314 89
imp 5315 89
imp 5298 5316
imp 5317 89
imp 5318 89
imp 1667 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 1660 5324
imp 1663 5325
all 5326
= 861 2894
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 2893 5332
imp 5333 89
= 861 1422
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
imp 1420 5339
imp 5340 89
= 861 1439
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 1437 5346
imp 5347 89
imp 5348 89
imp 5341 5349
imp 5350 89
imp 5351 89
imp 5334 5352
imp 5353 89
imp 5354 89
imp 1724 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
= 861 1405
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 1403 5365
imp 5366 89
= 861 2914
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 2913 5372
imp 5373 89
= 861 2926
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
imp 2925 5379
imp 5380 89
imp 5381 89
imp 5374 5382
imp 5383 89
imp 5384 89
imp 5367 5385
imp 5386 89
imp 5387 89
imp 1724 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
imp 5360 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 1663 5399
imp 1720 5400
all 5401
all 5402
imp 5403 89
imp 5327 5404
imp 5405 89
imp 5406 89
imp 1662 5407
imp 5408 89
= 861 1136
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
imp 1134 5414
imp 5415 89
= 861 1151
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 1149 5421
imp 5422 89
= 861 1166
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
imp 1164 5428
imp 5429 89
imp 5430 89
imp 5423 5431
imp 5432 89
imp 5433 89
imp 5416 5434
imp 5435 89
= 1733 1991
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 1989 5441
imp 5442 89
= 1733 2006
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
imp 2004 5448
imp 5449 89
= 1733 2021
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
imp 2019 5455
imp 5456 89
imp 5457 89
imp 5450 5458
imp 5459 89
imp 5460 89
imp 5443 5461
imp 5462 89
imp 5463 89
imp 1667 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 1660 5469
imp 1663 5470
all 5471
= 2528 2052
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
imp 2049 5477
imp 5478 89
= 2528 2067
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
imp 2065 5484
imp 5485 89
= 2528 2082
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
imp 2080 5491
imp 5492 89
imp 5493 89
imp 5486 5494
imp 5495 89
imp 5496 89
imp 5479 5497
imp 5498 89
imp 5499 89
imp 1724 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
= 2528 2106
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
imp 2105 5510
imp 5511 89
= 2528 2118
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
imp 2117 5517
imp 5518 89
= 2528 2130
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 2129 5524
imp 5525 89
imp 5526 89
imp 5519 5527
imp 5528 89
imp 5529 89
imp 5512 5530
imp 5531 89
imp 5532 89
imp 1724 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
imp 5505 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 1663 5544
imp 1720 5545
all 5546
all 5547
imp 5548 89
imp 5472 5549
imp 5550 89
imp 5551 89
imp 1662 5552
imp 5553 89
imp 5436 5554
imp 2966 5555
all 5556
all 5557
all 5558
all 5559
imp 5409 5560
imp 5291 5561
imp 5248 5562
imp 5264 5563
all 5564
all 5565
all 5566
all 5567
all 5253
all 5569
imp 3908 699
imp 2774 5571
all 5572
all 5573
= 0 2433
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
imp 2431 5579
imp 5580 89
= 0 2448
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 2446 5586
imp 5587 89
= 0 2463
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
imp 2461 5593
imp 5594 89
imp 5595 89
imp 5588 5596
imp 5597 89
imp 5598 89
imp 5581 5599
imp 5600 89
= 0 2481
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
imp 2480 5606
imp 5607 89
= 0 2493
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
imp 2492 5613
imp 5614 89
= 0 2505
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
imp 2504 5620
imp 5621 89
imp 5622 89
imp 5615 5623
imp 5624 89
imp 5625 89
imp 5608 5626
imp 5627 89
imp 5628 89
imp 1667 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 1660 5634
imp 1663 5635
all 5636
= 0 2537
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
imp 2534 5642
imp 5643 89
= 0 2552
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
imp 2550 5649
imp 5650 89
= 0 2567
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 2565 5656
imp 5657 89
imp 5658 89
imp 5651 5659
imp 5660 89
imp 5661 89
imp 5644 5662
imp 5663 89
imp 5664 89
imp 1724 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
= 0 2591
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
imp 2590 5675
imp 5676 89
= 0 2603
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
imp 2602 5682
imp 5683 89
= 0 2615
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
imp 2614 5689
imp 5690 89
imp 5691 89
imp 5684 5692
imp 5693 89
imp 5694 89
imp 5677 5695
imp 5696 89
imp 5697 89
imp 1724 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
imp 5670 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 1663 5709
imp 1720 5710
all 5711
all 5712
imp 5713 89
imp 5637 5714
imp 5715 89
imp 5716 89
imp 1662 5717
imp 5718 89
imp 5601 5719
imp 2782 5720
all 5721
all 5722
all 5723
all 5724
imp 5725 2973
imp 5574 5726
all 5727
all 5728
all 5729
all 5730
all 5731
all 5732
spec 2982 0 3732
spec 5733 0 5734
spec 5570 5 5735
spec 5568 1 5736
spec 5253 0 5737
spec 5239 0 5738
spec 5050 17 5739
spec 4861 168 5740
mp 3756 5741 3732
mp 4219 5742 3732
mp 3814 5743 3732
mp 4411 5744 3732
mp 4609 3732 5745
mp 3814 5746 3732
intro 5747
mp 4611 4612 5748
intro 5749
mp 3598 4600 5750
intro 5751
mp 4598 4599 5752
intro 5753
intro 5754
refl 168
law 5756
intro 5757
mp 4222 3732 5758
= 0 1
imp 5760 89
imp 283 5761
spec 189 0 3732
spec 5762 193 5763
spec 220 1 3732
mp 220 5764 5765
mp 4223 5766 3732
intro 5767
dne 5768
intro 5769
intro 5770
gen 5771
mp 4288 3732 5772
= 216 168
imp 5774 89
all 5775
imp 5776 89
spec 5762 6 5763
spec 220 5 3732
mp 5777 5778 5779
mp 4289 5780 3732
intro 5781
dne 5782
intro 5783
intro 5784
gen 5785
gen 5786
mp 4405 5773 5787
intro 5788
mp 4408 5759 5789
intro 5790
mp 4411 5755 5791
intro 5792
= 0 2795
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
imp 2793 5798
imp 5799 89
= 0 2810
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
imp 2808 5805
imp 5806 89
= 0 2825
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
imp 2823 5812
imp 5813 89
imp 5814 89
imp 5807 5815
imp 5816 89
imp 5817 89
imp 5800 5818
imp 5819 89
= 0 2843
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
imp 2842 5825
imp 5826 89
= 0 2855
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
imp 2854 5832
imp 5833 89
= 0 2867
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 2866 5839
imp 5840 89
imp 5841 89
imp 5834 5842
imp 5843 89
imp 5844 89
imp 5827 5845
imp 5846 89
imp 5847 89
imp 1667 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 1660 5853
imp 1663 5854
all 5855
= 0 2894
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 2893 5861
imp 5862 89
= 0 1422
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
imp 1420 5868
imp 5869 89
= 0 1439
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
imp 1437 5875
imp 5876 89
imp 5877 89
imp 5870 5878
imp 5879 89
imp 5880 89
imp 5863 5881
imp 5882 89
imp 5883 89
imp 1724 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
= 0 1405
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
imp 1403 5894
imp 5895 89
= 0 2914
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
imp 2913 5901
imp 5902 89
= 0 2926
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
imp 2925 5908
imp 5909 89
imp 5910 89
imp 5903 5911
imp 5912 89
imp 5913 89
imp 5896 5914
imp 5915 89
imp 5916 89
imp 1724 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 5889 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 1663 5928
imp 1720 5929
all 5930
all 5931
imp 5932 89
imp 5856 5933
imp 5934 89
imp 5935 89
imp 1662 5936
imp 5937 89
imp 5820 5938
imp 3564 5939
all 5940
all 5941
all 5942
all 5943
spec 3571 0 3732
spec 5944 0 5945
mp 4219 5793 5946
intro 5947
mp 3814 3732 3732
intro 5949
intro 5950
mp 3816 3732 5951
intro 5952
dne 5953
mp 3814 5948 5954
intro 5955
mp 3756 3732 3732
intro 5957
intro 5958
mp 3816 3732 5959
intro 5960
dne 5961
mp 3756 5956 5962
intro 5963
mp 3817 5964 3732
mp 3990 3732 5965
intro 5966
gen 5967
mp 3819 3732 5968
intro 5969
dne 5970
mp 3960 3732 5971
intro 5972
gen 5973
mp 3822 3930 5974
intro 5975
dne 5976
gen 5977
mp 3605 3732 5978
imp 3349 3533
imp 5980 89
imp 5981 89
imp 3424 5982
imp 5983 89
imp 5984 89
imp 3221 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
= 1265 3253
imp 5997 89
all 5998
imp 5999 89
+ 3258 512
= 112 6001
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
imp 6000 6006
imp 6007 89
imp 6008 89
imp 3349 6009
imp 6010 89
imp 6011 89
imp 3467 6012
imp 6013 89
imp 6014 89
imp 3221 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
s 2962
+ 6027 1
= 6028 3223
imp 6029 89
all 6030
imp 6031 89
+ 3228 2962
= 112 6033
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 6032 6038
imp 6039 89
= 1726 3253
imp 6041 89
all 6042
imp 6043 89
+ 3258 519
= 112 6045
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
imp 6044 6050
imp 6051 89
imp 6052 89
imp 3349 6053
imp 6054 89
imp 6055 89
imp 6040 6056
imp 6057 89
imp 6058 89
imp 3221 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
* 849 563
= 169 6071
imp 6072 89
all 6073
imp 6074 89
imp 528 264
imp 6075 6076
all 6077
all 6078
* 849 222
s 6080
* 6081 5
s 6082
= 3455 6083
imp 6084 89
all 6085
imp 6086 89
* 1 6083
+ 6088 1725
= 17 6089
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6087 6094
imp 6095 89
+ 6080 51
s 6097
* 6098 5
s 6099
= 216 6100
imp 6101 89
all 6102
imp 6103 89
* 1 6100
+ 6105 0
= 17 6106
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
imp 6104 6111
imp 6112 89
+ 6080 848
s 6114
* 6115 5
s 6116
= 1265 6117
imp 6118 89
all 6119
imp 6120 89
* 1 6117
+ 6122 512
= 17 6123
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
imp 6121 6128
imp 6129 89
imp 6130 89
imp 6113 6131
imp 6132 89
imp 6133 89
imp 6096 6134
imp 6135 89
imp 6136 89
imp 6079 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
all 6143
* 849 1264
= 169 6145
imp 6146 89
all 6147
imp 6148 89
imp 6149 700
all 6150
all 6151
* 849 561
s 6153
* 6154 5
s 6155
= 6028 6156
imp 6157 89
all 6158
imp 6159 89
* 1 6156
+ 6161 2962
= 17 6162
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
imp 6160 6167
imp 6168 89
+ 6153 51
s 6170
* 6171 5
s 6172
= 216 6173
imp 6174 89
all 6175
imp 6176 89
* 1 6173
+ 6178 0
= 17 6179
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 6177 6184
imp 6185 89
+ 6153 848
s 6187
* 6188 5
s 6189
= 665 6190
imp 6191 89
all 6192
imp 6193 89
* 1 6190
+ 6195 112
= 17 6196
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
imp 6194 6201
imp 6202 89
imp 6203 89
imp 6186 6204
imp 6205 89
imp 6206 89
imp 6169 6207
imp 6208 89
imp 6209 89
imp 6152 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
* 849 1725
= 169 6219
imp 6220 89
all 6221
imp 6222 89
imp 748 264
imp 6223 6224
all 6225
all 6226
s 739
s 6228
+ 6229 1
s 6071
* 6231 5
s 6232
= 6230 6233
imp 6234 89
all 6235
imp 6236 89
* 1 6233
+ 6238 6228
= 17 6239
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 6237 6244
imp 6245 89
+ 6071 51
s 6247
* 6248 5
s 6249
= 562 6250
imp 6251 89
all 6252
imp 6253 89
* 1 6250
+ 6255 127
= 17 6256
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
imp 6254 6261
imp 6262 89
+ 6071 848
s 6264
* 6265 5
s 6266
= 665 6267
imp 6268 89
all 6269
imp 6270 89
* 1 6267
+ 6272 112
= 17 6273
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
imp 6271 6278
imp 6279 89
imp 6280 89
imp 6263 6281
imp 6282 89
imp 6283 89
imp 6246 6284
imp 6285 89
imp 6286 89
imp 6227 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
all 6295
* 849 2962
= 169 6297
imp 6298 89
all 6299
imp 6300 89
imp 6301 808
all 6302
all 6303
s 6145
* 6305 5
s 6306
= 1019 6307
imp 6308 89
all 6309
imp 6310 89
* 1 6307
+ 6312 364
= 17 6313
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
imp 6311 6318
imp 6319 89
+ 6145 51
s 6321
* 6322 5
s 6323
= 562 6324
imp 6325 89
all 6326
imp 6327 89
* 1 6324
+ 6329 127
= 17 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 6328 6335
imp 6336 89
+ 6145 848
s 6338
* 6339 5
s 6340
= 665 6341
imp 6342 89
all 6343
imp 6344 89
* 1 6341
+ 6346 112
= 17 6347
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 6345 6352
imp 6353 89
imp 6354 89
imp 6337 6355
imp 6356 89
imp 6357 89
imp 6320 6358
imp 6359 89
imp 6360 89
imp 6304 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
all 6369
all 6370
imp 870 264
imp 1015 6372
all 6373
all 6374
imp 6375 1077
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
all 6383
all 6384
all 6385
= 1098 800
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
imp 797 6391
imp 6392 89
imp 6393 264
imp 1015 6394
all 6395
all 6396
imp 6397 1077
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
all 6405
all 6406
all 6407
all 6408
spec 1090 17 3732
spec 6409 5 6410
spec 6386 193 6411
spec 6371 561 6412
spec 6296 0 6413
spec 6218 112 6414
= 6230 3223
imp 6416 89
all 6417
imp 6418 89
+ 3228 6228
= 112 6420
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
imp 6419 6425
imp 6426 89
+ 2962 1
= 6428 3253
imp 6429 89
all 6430
imp 6431 89
+ 3258 690
= 112 6433
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 6432 6438
imp 6439 89
imp 6440 89
imp 3349 6441
imp 6442 89
imp 6443 89
imp 6427 6444
imp 6445 89
imp 6446 89
imp 3221 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
s 798
s 6459
+ 6460 1
= 6461 3223
imp 6462 89
all 6463
imp 6464 89
+ 3228 6459
= 112 6466
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
imp 6465 6471
imp 6472 89
+ 6228 1
= 6474 3253
imp 6475 89
all 6476
imp 6477 89
+ 3258 739
= 112 6479
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
imp 6478 6484
imp 6485 89
imp 6486 89
imp 3349 6487
imp 6488 89
imp 6489 89
imp 6473 6490
imp 6491 89
imp 6492 89
imp 3221 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
= 7 561
imp 6505 89
all 6506
imp 6507 89
= 6428 3223
imp 6509 89
all 6510
imp 6511 89
+ 3228 690
= 112 6513
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
imp 6512 6518
imp 6519 89
imp 3390 6053
imp 6521 89
imp 6522 89
imp 6520 6523
imp 6524 89
imp 6525 89
imp 6508 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
= 1264 0
= 364 51
imp 6532 6533
= 1725 193
= 7 563
imp 6536 89
all 6537
imp 6538 89
= 6428 4260
imp 6540 89
all 6541
imp 6542 89
+ 4265 690
= 127 6544
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
imp 6543 6549
imp 6550 89
imp 6551 89
imp 4258 6552
imp 6553 89
imp 6554 89
imp 4243 6555
imp 6556 89
imp 6557 89
imp 6539 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 4220 6563
imp 6535 6564
all 6565
= 2962 6
= 7 1725
imp 6568 89
all 6569
imp 6570 89
s 861
s 6572
+ 6573 1
= 6574 4292
imp 6575 89
all 6576
imp 6577 89
+ 4297 6572
= 512 6579
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 6578 6584
imp 6585 89
imp 6586 4339
imp 6587 89
imp 6588 89
imp 6571 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
+ 6459 1
= 6595 4322
imp 6596 89
all 6597
imp 6598 89
+ 4327 798
= 512 6600
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
imp 6599 6605
imp 6606 89
imp 6607 89
imp 4371 6608
imp 6609 89
imp 6610 89
imp 4359 6611
imp 6612 89
imp 6613 89
imp 6571 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
imp 6594 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 4223 6625
imp 6567 6626
all 6627
all 6628
imp 6629 89
imp 6566 6630
imp 6631 89
imp 6632 89
imp 6534 6633
imp 6634 89
= 127 6420
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
imp 6419 6640
imp 6641 89
= 127 3342
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
imp 3341 6647
imp 6648 89
= 127 6433
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 6432 6654
imp 6655 89
imp 6656 89
imp 6649 6657
imp 6658 89
imp 6659 89
imp 6642 6660
imp 6661 89
imp 6662 89
imp 4562 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
spec 6502 5 3732
spec 6669 1 3732
= 562 3454
imp 6674 89
all 6675
imp 6676 89
imp 6677 3565
all 6678
all 6679
all 6680
all 6681
imp 6682 6137
imp 6683 89
spec 6062 168 3732
= 562 1725
imp 6686 89
all 6687
imp 6688 89
imp 6689 2361
all 6690
all 6691
all 6692
all 6693
imp 699 763
imp 6149 6695
all 6696
all 6697
* 6154 17
s 6699
= 6028 6700
imp 6701 89
all 6702
imp 6703 89
* 1 6700
+ 6705 2962
= 112 6706
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
imp 6704 6711
imp 6712 89
* 6171 17
s 6714
= 216 6715
imp 6716 89
all 6717
imp 6718 89
* 1 6715
+ 6720 0
= 112 6721
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
imp 6719 6726
imp 6727 89
* 6188 17
s 6729
= 7 6730
imp 6731 89
all 6732
imp 6733 89
* 1 6730
+ 6735 5
= 112 6736
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
imp 6734 6741
imp 6742 89
imp 6743 89
imp 6728 6744
imp 6745 89
imp 6746 89
imp 6713 6747
imp 6748 89
= 1725 0
= 1 51
imp 6750 6751
= 2962 193
= 7 1264
imp 6754 89
all 6755
imp 6756 89
imp 6757 4722
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
imp 4220 6762
imp 6753 6763
all 6764
= 6228 6
= 7 2962
imp 6767 89
all 6768
imp 6769 89
s 1098
s 6771
+ 6772 1
= 6773 4733
imp 6774 89
all 6775
imp 6776 89
+ 4738 6771
= 519 6778
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
imp 6777 6783
imp 6784 89
imp 6785 4780
imp 6786 89
imp 6787 89
imp 6770 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 6770 4831
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
imp 6793 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 4223 6804
imp 6766 6805
all 6806
all 6807
imp 6808 89
imp 6765 6809
imp 6810 89
imp 6811 89
imp 6752 6812
imp 6813 89
= 562 6027
imp 6815 89
all 6816
imp 6817 89
imp 6818 2367
all 6819
all 6820
all 6821
all 6822
imp 6814 6823
imp 6749 6824
imp 2971 6825
imp 6698 6826
imp 748 2396
imp 6223 6828
all 6829
all 6830
= 562 6228
imp 6832 89
all 6833
imp 6834 89
imp 6835 3211
all 6836
all 6837
all 6838
all 6839
* 6231 112
s 6841
= 6230 6842
imp 6843 89
all 6844
imp 6845 89
* 1 6842
+ 6847 6228
= 127 6848
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
imp 6846 6853
imp 6854 89
* 6248 112
s 6856
= 169 6857
imp 6858 89
all 6859
imp 6860 89
* 1 6857
+ 6862 17
= 127 6863
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
imp 6861 6868
imp 6869 89
* 6265 112
s 6871
= 7 6872
imp 6873 89
all 6874
imp 6875 89
* 1 6872
+ 6877 5
= 127 6878
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
imp 6876 6883
imp 6884 89
imp 6885 89
imp 6870 6886
imp 6887 89
imp 6888 89
imp 6855 6889
imp 6890 89
= 2962 0
imp 6892 1661
= 6228 193
imp 6571 4960
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 1660 6899
imp 6894 6900
all 6901
= 6459 6
= 7 6228
imp 6904 89
all 6905
imp 6906 89
s 1733
s 6908
+ 6909 1
= 6910 1460
imp 6911 89
all 6912
imp 6913 89
+ 1465 6908
= 690 6915
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
imp 6914 6920
imp 6921 89
imp 6922 1507
imp 6923 89
imp 6924 89
imp 6907 6925
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
imp 6907 5019
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
imp 6930 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 1663 6941
imp 6903 6942
all 6943
all 6944
imp 6945 89
imp 6902 6946
imp 6947 89
imp 6948 89
imp 6893 6949
imp 6950 89
= 562 6229
imp 6952 89
all 6953
imp 6954 89
imp 6955 2753
all 6956
all 6957
all 6958
all 6959
imp 6951 6960
imp 6891 6961
imp 6840 6962
imp 6831 6963
all 6964
imp 807 528
imp 6301 6966
all 6967
all 6968
= 562 6459
imp 6970 89
all 6971
imp 6972 89
imp 6973 2651
all 6974
all 6975
all 6976
all 6977
* 6305 127
s 6979
= 665 6980
imp 6981 89
all 6982
imp 6983 89
* 1 6980
+ 6985 112
= 364 6986
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
imp 6984 6991
imp 6992 89
* 6322 127
s 6994
= 169 6995
imp 6996 89
all 6997
imp 6998 89
* 1 6995
+ 7000 17
= 364 7001
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 6999 7006
imp 7007 89
* 6339 127
s 7009
= 7 7010
imp 7011 89
all 7012
imp 7013 89
* 1 7010
+ 7015 5
= 364 7016
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
imp 7014 7021
imp 7022 89
imp 7023 89
imp 7008 7024
imp 7025 89
imp 7026 89
imp 6993 7027
imp 7028 89
imp 6770 5148
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 1660 7034
imp 1663 7035
all 7036
= 7 6459
imp 7038 89
all 7039
imp 7040 89
imp 7041 5171
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
imp 7041 5207
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
imp 7046 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
imp 1663 7057
imp 1720 7058
all 7059
all 7060
imp 7061 89
imp 7037 7062
imp 7063 89
imp 7064 89
imp 1662 7065
imp 7066 89
= 562 6460
imp 7068 89
all 7069
imp 7070 89
imp 7071 2361
all 7072
all 7073
all 7074
all 7075
imp 7067 7076
imp 7029 7077
imp 6978 7078
imp 6969 7079
all 7080
all 7081
imp 870 699
imp 2774 7083
all 7084
all 7085
* 880 1098
s 7087
= 665 7088
imp 7089 89
all 7090
imp 7091 89
* 1 7088
+ 7093 112
= 1733 7094
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 7092 7099
imp 7100 89
* 897 1098
s 7102
= 169 7103
imp 7104 89
all 7105
imp 7106 89
* 1 7103
+ 7108 17
= 1733 7109
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 7107 7114
imp 7115 89
* 914 1098
s 7117
= 7 7118
imp 7119 89
all 7120
imp 7121 89
* 1 7118
+ 7123 5
= 1733 7124
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
imp 7122 7129
imp 7130 89
imp 7131 89
imp 7116 7132
imp 7133 89
imp 7134 89
imp 7101 7135
imp 7136 89
= 169 3091
imp 7138 89
all 7139
imp 7140 89
+ 3096 17
= 2528 7142
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
imp 7141 7147
imp 7148 89
= 1680 3106
imp 7150 89
all 7151
imp 7152 89
+ 3111 51
= 2528 7154
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
imp 7153 7159
imp 7160 89
= 665 3121
imp 7162 89
all 7163
imp 7164 89
+ 3126 112
= 2528 7166
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 7165 7171
imp 7172 89
imp 7173 89
imp 7161 7174
imp 7175 89
imp 7176 89
imp 7149 7177
imp 7178 89
imp 7179 89
imp 1667 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 1660 7185
imp 1663 7186
all 7187
* 1397 2535
s 7189
= 1726 7190
imp 7191 89
all 7192
imp 7193 89
v n17
* 1 7190
+ 7196 519
= 7195 7197
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
imp 7194 7202
imp 7203 89
* 1414 2535
s 7205
= 665 7206
imp 7207 89
all 7208
imp 7209 89
* 1 7206
+ 7211 112
= 7195 7212
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
imp 7210 7217
imp 7218 89
* 1431 2535
s 7220
= 169 7221
imp 7222 89
all 7223
imp 7224 89
* 1 7221
+ 7226 17
= 7195 7227
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
imp 7225 7232
imp 7233 89
imp 7234 89
imp 7219 7235
imp 7236 89
imp 7237 89
imp 7204 7238
imp 7239 89
imp 7240 89
imp 1724 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
= 562 7190
imp 7247 89
all 7248
imp 7249 89
+ 7196 127
= 7195 7251
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
imp 7250 7256
imp 7257 89
= 169 7206
imp 7259 89
all 7260
imp 7261 89
+ 7211 17
= 7195 7263
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
imp 7262 7268
imp 7269 89
= 1019 7221
imp 7271 89
all 7272
imp 7273 89
+ 7226 364
= 7195 7275
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 7274 7280
imp 7281 89
imp 7282 89
imp 7270 7283
imp 7284 89
imp 7285 89
imp 7258 7286
imp 7287 89
imp 7288 89
imp 1724 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
imp 7246 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 1663 7300
imp 1720 7301
all 7302
all 7303
imp 7304 89
imp 7188 7305
imp 7306 89
imp 7307 89
imp 1662 7308
imp 7309 89
imp 7137 7310
imp 2782 7311
all 7312
all 7313
all 7314
all 7315
imp 7316 2973
imp 7086 7317
all 7318
all 7319
all 7320
imp 1107 5260
imp 2774 7322
all 7323
all 7324
* 880 1733
s 7326
= 665 7327
imp 7328 89
all 7329
imp 7330 89
* 1 7327
+ 7332 112
= 2050 7333
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
imp 7331 7338
imp 7339 89
* 897 1733
s 7341
= 169 7342
imp 7343 89
all 7344
imp 7345 89
* 1 7342
+ 7347 17
= 2050 7348
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
imp 7346 7353
imp 7354 89
* 914 1733
s 7356
= 7 7357
imp 7358 89
all 7359
imp 7360 89
* 1 7357
+ 7362 5
= 2050 7363
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
imp 7361 7368
imp 7369 89
imp 7370 89
imp 7355 7371
imp 7372 89
imp 7373 89
imp 7340 7374
imp 7375 89
= 169 2530
imp 7377 89
all 7378
imp 7379 89
+ 2536 17
= 2535 7381
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 7380 7386
imp 7387 89
= 1680 2546
imp 7389 89
all 7390
imp 7391 89
+ 2551 51
= 2535 7393
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
imp 7392 7398
imp 7399 89
= 665 2561
imp 7401 89
all 7402
imp 7403 89
+ 2566 112
= 2535 7405
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
imp 7404 7410
imp 7411 89
imp 7412 89
imp 7400 7413
imp 7414 89
imp 7415 89
imp 7388 7416
imp 7417 89
imp 7418 89
imp 1667 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 1660 7424
imp 1663 7425
all 7426
* 1397 7195
s 7428
= 1726 7429
imp 7430 89
all 7431
imp 7432 89
v n18
* 1 7429
+ 7435 519
= 7434 7436
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
imp 7433 7441
imp 7442 89
* 1414 7195
s 7444
= 665 7445
imp 7446 89
all 7447
imp 7448 89
* 1 7445
+ 7450 112
= 7434 7451
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
imp 7449 7456
imp 7457 89
* 1431 7195
s 7459
= 169 7460
imp 7461 89
all 7462
imp 7463 89
* 1 7460
+ 7465 17
= 7434 7466
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
imp 7464 7471
imp 7472 89
imp 7473 89
imp 7458 7474
imp 7475 89
imp 7476 89
imp 7443 7477
imp 7478 89
imp 7479 89
imp 1724 7480
imp 7481 89
imp 7482 89
all 7483
imp 7484 89
= 562 7429
imp 7486 89
all 7487
imp 7488 89
+ 7435 127
= 7434 7490
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 7489 7495
imp 7496 89
= 169 7445
imp 7498 89
all 7499
imp 7500 89
+ 7450 17
= 7434 7502
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
imp 7501 7507
imp 7508 89
= 1019 7460
imp 7510 89
all 7511
imp 7512 89
+ 7465 364
= 7434 7514
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
imp 7513 7519
imp 7520 89
imp 7521 89
imp 7509 7522
imp 7523 89
imp 7524 89
imp 7497 7525
imp 7526 89
imp 7527 89
imp 1724 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
imp 7485 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 1663 7539
imp 1720 7540
all 7541
all 7542
imp 7543 89
imp 7427 7544
imp 7545 89
imp 7546 89
imp 1662 7547
imp 7548 89
imp 7376 7549
imp 2782 7550
all 7551
all 7552
all 7553
all 7554
imp 7555 5562
imp 7325 7556
all 7557
all 7558
all 7559
all 7560
* 168 1098
s 7562
= 7 7563
imp 7564 89
all 7565
imp 7566 89
* 1 7563
+ 7568 5
= 1733 7569
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
imp 7567 7574
imp 7575 89
imp 7576 699
imp 2774 7577
all 7578
all 7579
* 880 2050
s 7581
= 665 7582
imp 7583 89
all 7584
imp 7585 89
* 1 7582
+ 7587 112
= 2528 7588
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
imp 7586 7593
imp 7594 89
* 897 2050
s 7596
= 169 7597
imp 7598 89
all 7599
imp 7600 89
* 1 7597
+ 7602 17
= 2528 7603
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
imp 7601 7608
imp 7609 89
* 914 2050
s 7611
= 7 7612
imp 7613 89
all 7614
imp 7615 89
* 1 7612
+ 7617 5
= 2528 7618
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
imp 7616 7623
imp 7624 89
imp 7625 89
imp 7610 7626
imp 7627 89
imp 7628 89
imp 7595 7629
imp 7630 89
= 169 7190
imp 7632 89
all 7633
imp 7634 89
+ 7196 17
= 7195 7636
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 7635 7641
imp 7642 89
= 1680 7206
imp 7644 89
all 7645
imp 7646 89
+ 7211 51
= 7195 7648
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
imp 7647 7653
imp 7654 89
= 665 7221
imp 7656 89
all 7657
imp 7658 89
+ 7226 112
= 7195 7660
imp 7661 89
all 7662
imp 7663 89
imp 7664 89
imp 7659 7665
imp 7666 89
imp 7667 89
imp 7655 7668
imp 7669 89
imp 7670 89
imp 7643 7671
imp 7672 89
imp 7673 89
imp 1667 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
imp 1660 7679
imp 1663 7680
all 7681
* 1397 7434
s 7683
= 1726 7684
imp 7685 89
all 7686
imp 7687 89
v n19
* 1 7684
+ 7690 519
= 7689 7691
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
imp 7688 7696
imp 7697 89
* 1414 7434
s 7699
= 665 7700
imp 7701 89
all 7702
imp 7703 89
* 1 7700
+ 7705 112
= 7689 7706
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
imp 7704 7711
imp 7712 89
* 1431 7434
s 7714
= 169 7715
imp 7716 89
all 7717
imp 7718 89
* 1 7715
+ 7720 17
= 7689 7721
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
imp 7719 7726
imp 7727 89
imp 7728 89
imp 7713 7729
imp 7730 89
imp 7731 89
imp 7698 7732
imp 7733 89
imp 7734 89
imp 1724 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
= 562 7684
imp 7741 89
all 7742
imp 7743 89
+ 7690 127
= 7689 7745
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
imp 7744 7750
imp 7751 89
= 169 7700
imp 7753 89
all 7754
imp 7755 89
+ 7705 17
= 7689 7757
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
imp 7756 7762
imp 7763 89
= 1019 7715
imp 7765 89
all 7766
imp 7767 89
+ 7720 364
= 7689 7769
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
imp 7768 7774
imp 7775 89
imp 7776 89
imp 7764 7777
imp 7778 89
imp 7779 89
imp 7752 7780
imp 7781 89
imp 7782 89
imp 1724 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
imp 7740 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
imp 1663 7794
imp 1720 7795
all 7796
all 7797
imp 7798 89
imp 7682 7799
imp 7800 89
imp 7801 89
imp 1662 7802
imp 7803 89
imp 7631 7804
imp 2782 7805
all 7806
all 7807
all 7808
all 7809
imp 7810 2973
imp 7580 7811
all 7812
all 7813
all 7814
all 7815
all 7816
= 2050 800
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
imp 797 7822
imp 7823 89
imp 7824 699
imp 2774 7825
all 7826
all 7827
= 2535 2433
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
imp 2431 7833
imp 7834 89
= 2535 2448
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
imp 2446 7840
imp 7841 89
= 2535 2463
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
imp 2461 7847
imp 7848 89
imp 7849 89
imp 7842 7850
imp 7851 89
imp 7852 89
imp 7835 7853
imp 7854 89
= 7434 2481
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
imp 2480 7860
imp 7861 89
= 7434 2493
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
imp 2492 7867
imp 7868 89
= 7434 2505
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 2504 7874
imp 7875 89
imp 7876 89
imp 7869 7877
imp 7878 89
imp 7879 89
imp 7862 7880
imp 7881 89
imp 7882 89
imp 1667 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 1660 7888
imp 1663 7889
all 7890
v n20
= 7892 2537
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
imp 2534 7897
imp 7898 89
= 7892 2552
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
imp 2550 7904
imp 7905 89
= 7892 2567
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
imp 2565 7911
imp 7912 89
imp 7913 89
imp 7906 7914
imp 7915 89
imp 7916 89
imp 7899 7917
imp 7918 89
imp 7919 89
imp 1724 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
= 7892 2591
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
imp 2590 7930
imp 7931 89
= 7892 2603
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
imp 2602 7937
imp 7938 89
= 7892 2615
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
imp 2614 7944
imp 7945 89
imp 7946 89
imp 7939 7947
imp 7948 89
imp 7949 89
imp 7932 7950
imp 7951 89
imp 7952 89
imp 1724 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
imp 7925 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 1663 7964
imp 1720 7965
all 7966
all 7967
imp 7968 89
imp 7891 7969
imp 7970 89
imp 7971 89
imp 1662 7972
imp 7973 89
imp 7855 7974
imp 2782 7975
all 7976
all 7977
all 7978
all 7979
imp 7980 2973
imp 7828 7981
all 7982
all 7983
all 7984
all 7985
all 7986
all 7987
spec 2982 127 3732
spec 7988 112 7989
spec 7817 5 7990
spec 7561 1 7991
spec 7321 168 7992
spec 7082 1264 7993
spec 6965 0 7994
spec 6827 364 7995
mp 6079 7996 3732
mp 6694 7997 3732
mp 6136 7998 3732
mp 6635 7999 3732
mp 6682 3732 8000
mp 6136 8001 3732
intro 8002
mp 6684 6685 8003
intro 8004
mp 6064 6673 8005
intro 8006
mp 6671 6672 8007
intro 8008
intro 8009
= 0 1264
= 216 1725
imp 8012 89
all 8013
imp 8014 89
spec 5762 1264 5763
spec 220 512 3732
mp 8015 8016 8017
= 1 1725
refl 1264
law 8020
subst 8019 1264 0 3732 8021
mp 8011 8018 8022
intro 8023
dne 8024
intro 8025
mp 6534 3732 8026
= 6474 4702
imp 8028 89
all 8029
imp 8030 89
+ 4707 739
= 364 8032
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
imp 8031 8037
imp 8038 89
imp 8039 89
imp 4700 8040
imp 8041 89
imp 8042 89
imp 4685 8043
imp 8044 89
imp 8045 89
imp 6757 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
= 690 1
imp 6753 8052
spec 1386 519 3732
spec 8053 1 8054
mp 6535 8055 3732
subst 8051 519 1 8056 3732
intro 8057
intro 8058
gen 8059
mp 6566 3732 8060
gen 5772
mp 6629 8061 8062
intro 8063
mp 6632 8027 8064
intro 8065
mp 6635 8010 8066
intro 8067
= 665 222
imp 8069 89
all 8070
imp 8071 89
s 2352
* 8073 5
s 8074
= 1726 8075
imp 8076 89
all 8077
imp 8078 89
* 1 8075
+ 8080 519
= 17 8081
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 8079 8086
imp 8087 89
+ 2352 51
s 8089
* 8090 5
s 8091
= 1680 8092
imp 8093 89
all 8094
imp 8095 89
* 1 8092
+ 8097 51
= 17 8098
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
imp 8096 8103
imp 8104 89
+ 2352 848
s 8106
* 8107 5
s 8108
= 1265 8109
imp 8110 89
all 8111
imp 8112 89
* 1 8109
+ 8114 512
= 17 8115
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
imp 8113 8120
imp 8121 89
imp 8122 89
imp 8105 8123
imp 8124 89
imp 8125 89
imp 8088 8126
imp 8127 89
imp 8128 89
imp 8072 8129
imp 8130 89
spec 6529 17 3732
spec 92 168 3732
mp 8072 3732 8133
* 8073 127
s 8135
= 1726 8136
imp 8137 89
all 8138
imp 8139 89
* 1 8136
+ 8141 519
= 364 8142
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
imp 8140 8147
imp 8148 89
* 8090 127
s 8150
= 1680 8151
imp 8152 89
all 8153
imp 8154 89
* 1 8151
+ 8156 51
= 364 8157
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
imp 8155 8162
imp 8163 89
* 8107 127
s 8165
= 1265 8166
imp 8167 89
all 8168
imp 8169 89
* 1 8166
+ 8171 512
= 364 8172
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
imp 8170 8177
imp 8178 89
imp 8179 89
imp 8164 8180
imp 8181 89
imp 8182 89
imp 8149 8183
imp 8184 89
= 562 561
imp 8186 89
all 8187
imp 8188 89
= 6428 2789
imp 8190 89
all 8191
imp 8192 89
+ 2794 690
= 512 8194
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
imp 8193 8199
imp 8200 89
= 1680 2804
imp 8202 89
all 8203
imp 8204 89
+ 2809 51
= 512 8206
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
imp 8205 8211
imp 8212 89
imp 8213 2833
imp 8214 89
imp 8215 89
imp 8201 8216
imp 8217 89
* 880 17
s 8219
= 6428 8220
imp 8221 89
all 8222
imp 8223 89
* 1 8220
+ 8225 690
= 112 8226
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
imp 8224 8231
imp 8232 89
* 897 17
s 8234
= 1680 8235
imp 8236 89
all 8237
imp 8238 89
* 1 8235
+ 8240 51
= 112 8241
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 8239 8246
imp 8247 89
* 914 17
s 8249
= 7 8250
imp 8251 89
all 8252
imp 8253 89
* 1 8250
+ 8255 5
= 112 8256
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
imp 8254 8261
imp 8262 89
imp 8263 89
imp 8248 8264
imp 8265 89
imp 8266 89
imp 8233 8267
imp 8268 89
imp 8218 8269
imp 8189 8270
imp 6698 8271
= 1019 563
imp 8273 89
all 8274
imp 8275 89
* 849 364
s 8277
* 8278 512
s 8279
= 6474 8280
imp 8281 89
all 8282
imp 8283 89
* 1 8280
+ 8285 739
= 519 8286
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
imp 8284 8291
imp 8292 89
+ 8277 51
s 8294
* 8295 512
s 8296
= 169 8297
imp 8298 89
all 8299
imp 8300 89
* 1 8297
+ 8302 17
= 519 8303
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
imp 8301 8308
imp 8309 89
+ 8277 848
s 8311
* 8312 512
s 8313
= 7 8314
imp 8315 89
all 8316
imp 8317 89
* 1 8314
+ 8319 5
= 519 8320
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 8318 8325
imp 8326 89
imp 8327 89
imp 8310 8328
imp 8329 89
imp 8330 89
imp 8293 8331
imp 8332 89
* 8278 112
s 8334
= 6474 8335
imp 8336 89
all 8337
imp 8338 89
* 1 8335
+ 8340 739
= 127 8341
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
imp 8339 8346
imp 8347 89
* 8295 112
s 8349
= 169 8350
imp 8351 89
all 8352
imp 8353 89
* 1 8350
+ 8355 17
= 127 8356
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
imp 8354 8361
imp 8362 89
* 8312 112
s 8364
= 7 8365
imp 8366 89
all 8367
imp 8368 89
* 1 8365
+ 8370 5
= 127 8371
imp 8372 89
all 8373
imp 8374 89
imp 8375 89
imp 8369 8376
imp 8377 89
imp 8378 89
imp 8363 8379
imp 8380 89
imp 8381 89
imp 8348 8382
imp 8383 89
imp 8333 8384
imp 8276 8385
imp 6831 8386
all 8387
= 1265 1264
imp 8389 89
all 8390
imp 8391 89
* 1021 519
s 8393
= 665 8394
imp 8395 89
all 8396
imp 8397 89
* 1 8394
+ 8399 112
= 690 8400
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
imp 8398 8405
imp 8406 89
* 1038 519
s 8408
= 169 8409
imp 8410 89
all 8411
imp 8412 89
* 1 8409
+ 8414 17
= 690 8415
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
imp 8413 8420
imp 8421 89
* 1055 519
s 8423
= 7 8424
imp 8425 89
all 8426
imp 8427 89
* 1 8424
+ 8429 5
= 690 8430
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
imp 8428 8435
imp 8436 89
imp 8437 89
imp 8422 8438
imp 8439 89
imp 8440 89
imp 8407 8441
imp 8442 89
* 1021 127
s 8444
= 665 8445
imp 8446 89
all 8447
imp 8448 89
* 1 8445
+ 8450 112
= 364 8451
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
imp 8449 8456
imp 8457 89
* 1038 127
s 8459
= 169 8460
imp 8461 89
all 8462
imp 8463 89
* 1 8460
+ 8465 17
= 364 8466
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
imp 8464 8471
imp 8472 89
* 1055 127
s 8474
= 7 8475
imp 8476 89
all 8477
imp 8478 89
* 1 8475
+ 8480 5
= 364 8481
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
imp 8443 8494
imp 8392 8495
imp 6969 8496
all 8497
all 8498
* 849 6228
= 169 8500
imp 8501 89
all 8502
imp 8503 89
imp 8504 7083
all 8505
all 8506
imp 935 2838
imp 6689 8508
imp 8507 8509
all 8510
all 8511
all 8512
imp 1107 748
imp 854 8514
all 8515
all 8516
imp 1179 986
imp 878 8518
imp 8517 8519
all 8520
all 8521
all 8522
all 8523
= 798 741
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
imp 738 8529
imp 8530 89
imp 7576 8531
imp 854 8532
all 8533
all 8534
imp 3038 4438
imp 878 8536
imp 8535 8537
all 8538
all 8539
all 8540
all 8541
all 8542
* 168 1733
s 8544
= 7 8545
imp 8546 89
all 8547
imp 8548 89
* 1 8545
+ 8550 5
= 2050 8551
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
imp 8549 8556
imp 8557 89
imp 8558 748
imp 854 8559
all 8560
all 8561
imp 2476 986
imp 878 8563
imp 8562 8564
all 8565
all 8566
all 8567
all 8568
all 8569
all 8570
= 2528 863
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
imp 860 8576
imp 8577 89
imp 8578 748
imp 854 8579
all 8580
all 8581
= 1733 888
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
imp 886 8587
imp 8588 89
= 1733 905
imp 8590 89
all 8591
imp 8592 89
imp 8593 89
imp 903 8594
imp 8595 89
= 1733 922
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
imp 920 8601
imp 8602 89
imp 8603 89
imp 8596 8604
imp 8605 89
imp 8606 89
imp 8589 8607
imp 8608 89
imp 8609 986
imp 878 8610
imp 8582 8611
all 8612
all 8613
all 8614
all 8615
all 8616
all 8617
all 8618
spec 997 127 3732
spec 8619 112 8620
spec 8571 5 8621
spec 8543 1 8622
spec 8524 168 8623
spec 8513 17 8624
spec 8499 512 8625
spec 8388 51 8626
spec 8272 364 8627
mp 6079 8628 3732
mp 8072 8629 8133
mp 8185 8630 3732
mp 8128 8134 8631
intro 8632
mp 8131 8132 8633
intro 8634
mp 6531 8068 8635
intro 8636
mp 6136 3732 3732
intro 8638
intro 8639
mp 6138 3732 8640
intro 8641
dne 8642
mp 6136 8637 8643
intro 8644
mp 6079 3732 3732
intro 8646
intro 8647
mp 6138 3732 8648
intro 8649
dne 8650
mp 6079 8645 8651
intro 8652
mp 6139 8653 3732
mp 6504 3732 8654
intro 8655
gen 8656
mp 6141 3732 8657
intro 8658
dne 8659
mp 6458 3732 8660
intro 8661
gen 8662
mp 6144 6415 8663
intro 8664
dne 8665
intro 8666
mp 3395 3732 3732
intro 8668
intro 8669
mp 3397 3732 8670
intro 8671
dne 8672
mp 3395 8667 8673
intro 8674
mp 3221 3732 3732
intro 8676
intro 8677
mp 3397 3732 8678
intro 8679
dne 8680
mp 3221 8675 8681
intro 8682
mp 3398 8683 3732
mp 6070 3732 8684
intro 8685
gen 8686
mp 3400 3732 8687
intro 8688
dne 8689
mp 6026 3732 8690
intro 8691
gen 8692
mp 3403 3732 8693
intro 8694
dne 8695
mp 5996 3732 8696
intro 8697
gen 8698
mp 3406 3732 8699
intro 8700
dne 8701
intro 8702
gen 8703
gen 8704
mp 3608 3732 8705
= 3455 3238
imp 8707 89
all 8708
imp 8709 89
+ 3243 1725
= 112 8711
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
imp 8710 8716
imp 8717 89
imp 8718 3533
imp 8719 89
imp 8720 89
imp 6040 8721
imp 8722 89
imp 8723 89
imp 3221 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
= 6028 3238
imp 8736 89
all 8737
imp 8738 89
+ 3243 2962
= 112 8740
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
imp 8739 8745
imp 8746 89
imp 8747 6009
imp 8748 89
imp 8749 89
imp 6427 8750
imp 8751 89
imp 8752 89
imp 3221 8753
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
= 6230 3238
imp 8765 89
all 8766
imp 8767 89
+ 3243 6228
= 112 8769
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
imp 8768 8774
imp 8775 89
imp 8776 6053
imp 8777 89
imp 8778 89
imp 6473 8779
imp 8780 89
imp 8781 89
imp 3221 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
all 8791
imp 8792 89
= 6595 3223
imp 8794 89
all 8795
imp 8796 89
+ 3228 798
= 112 8798
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
imp 8797 8803
imp 8804 89
= 6428 3238
imp 8806 89
all 8807
imp 8808 89
+ 3243 690
= 112 8810
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 8809 8815
imp 8816 89
imp 8817 6053
imp 8818 89
imp 8819 89
imp 8805 8820
imp 8821 89
imp 8822 89
imp 3221 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
all 8832
= 6574 3223
imp 8834 89
all 8835
imp 8836 89
+ 3228 6572
= 112 8838
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
imp 8837 8843
imp 8844 89
= 6461 3238
imp 8846 89
all 8847
imp 8848 89
+ 3243 6459
= 112 8850
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
imp 8849 8855
imp 8856 89
imp 8857 6441
imp 8858 89
imp 8859 89
imp 8845 8860
imp 8861 89
imp 8862 89
imp 3221 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
all 8872
imp 8873 89
= 6773 3223
imp 8875 89
all 8876
imp 8877 89
+ 3228 6771
= 112 8879
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
imp 8878 8884
imp 8885 89
= 6574 3238
imp 8887 89
all 8888
imp 8889 89
+ 3243 6572
= 112 8891
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
imp 8890 8896
imp 8897 89
imp 8898 6487
imp 8899 89
imp 8900 89
imp 8886 8901
imp 8902 89
imp 8903 89
imp 3221 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
= 6910 3223
imp 8916 89
all 8917
imp 8918 89
+ 3228 6908
= 112 8920
imp 8921 89
all 8922
imp 8923 89
imp 8924 89
imp 8919 8925
imp 8926 89
= 6773 3238
imp 8928 89
all 8929
imp 8930 89
+ 3243 6771
= 112 8932
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
imp 8931 8937
imp 8938 89
= 6595 3253
imp 8940 89
all 8941
imp 8942 89
+ 3258 798
= 112 8944
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
imp 8943 8949
imp 8950 89
imp 8951 89
imp 8939 8952
imp 8953 89
imp 8954 89
imp 8927 8955
imp 8956 89
imp 8957 89
imp 3221 8958
imp 8959 89
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
+ 6297 17
s 8970
* 8971 112
s 8972
= 7 8973
imp 8974 89
all 8975
imp 8976 89
* 1 8973
+ 8978 5
= 127 8979
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
imp 8977 8984
imp 8985 89
imp 528 8986
imp 6075 8987
all 8988
all 8989
imp 8990 89
imp 6304 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
all 8997
imp 8504 6372
all 8999
all 9000
+ 8500 17
s 9002
* 9003 112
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
imp 699 9018
imp 511 9019
all 9020
all 9021
imp 9022 89
imp 9001 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
* 849 193
imp 1107 264
imp 683 9033
all 9034
all 9035
imp 748 828
imp 511 9037
all 9038
all 9039
imp 9040 89
imp 9036 9041
imp 9042 89
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
all 9047
imp 9048 89
all 9049
imp 7576 264
imp 683 9051
all 9052
all 9053
= 798 692
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
imp 689 9059
imp 9060 89
imp 9061 828
imp 511 9062
all 9063
all 9064
imp 9065 89
imp 9054 9066
imp 9067 89
imp 9068 89
all 9069
imp 9070 89
imp 9071 89
all 9072
imp 9073 89
all 9074
all 9075
imp 8558 264
imp 683 9077
all 9078
all 9079
imp 9080 833
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
all 9088
all 9089
all 9090
= 2528 800
imp 9092 89
all 9093
imp 9094 89
imp 9095 89
imp 797 9096
imp 9097 89
imp 9098 264
imp 683 9099
all 9100
all 9101
imp 9102 833
imp 9103 89
imp 9104 89
all 9105
imp 9106 89
imp 9107 89
all 9108
imp 9109 89
all 9110
all 9111
all 9112
all 9113
spec 846 364 3732
spec 9114 127 9115
spec 9091 17 9116
spec 9076 5 9117
spec 9050 6080 9118
spec 9031 9032 9119
s 2050
s 9121
+ 9122 1
= 9123 3223
imp 9124 89
all 9125
imp 9126 89
+ 3228 9121
= 112 9128
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
imp 9127 9133
imp 9134 89
= 6910 3238
imp 9136 89
all 9137
imp 9138 89
+ 3243 6908
= 112 9140
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
imp 9139 9145
imp 9146 89
+ 6572 1
= 9148 3253
imp 9149 89
all 9150
imp 9151 89
+ 3258 861
= 112 9153
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
imp 9152 9158
imp 9159 89
imp 9160 89
imp 9147 9161
imp 9162 89
imp 9163 89
imp 9135 9164
imp 9165 89
imp 9166 89
imp 3221 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
s 2528
s 9179
+ 9180 1
= 9181 3223
imp 9182 89
all 9183
imp 9184 89
+ 3228 9179
= 112 9186
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
imp 9185 9191
imp 9192 89
= 9123 3238
imp 9194 89
all 9195
imp 9196 89
+ 3243 9121
= 112 9198
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
imp 9197 9203
imp 9204 89
+ 6771 1
= 9206 3253
imp 9207 89
all 9208
imp 9209 89
+ 3258 1098
= 112 9211
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
imp 9210 9216
imp 9217 89
imp 9218 89
imp 9205 9219
imp 9220 89
imp 9221 89
imp 9193 9222
imp 9223 89
imp 9224 89
imp 3221 9225
imp 9226 89
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
all 9234
imp 9235 89
+ 6459 1725
= 562 9237
imp 9238 89
all 9239
imp 9240 89
imp 9241 3565
all 9242
all 9243
all 9244
all 9245
= 6773 1023
imp 9247 89
all 9248
imp 9249 89
+ 1028 6771
= 17 9251
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
imp 9250 9256
imp 9257 89
= 9148 1040
imp 9259 89
all 9260
imp 9261 89
+ 1045 861
= 17 9263
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
imp 9262 9268
imp 9269 89
= 6595 1057
imp 9271 89
all 9272
imp 9273 89
+ 1062 798
= 17 9275
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
imp 9274 9280
imp 9281 89
imp 9282 89
imp 9270 9283
imp 9284 89
imp 9285 89
imp 9258 9286
imp 9287 89
+ 1264 112
* 849 9289
s 9290
* 9291 5
s 9292
= 9206 9293
imp 9294 89
all 9295
imp 9296 89
* 1 9293
+ 9298 1098
= 17 9299
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
imp 9297 9304
imp 9305 89
+ 9290 51
s 9307
* 9308 5
s 9309
= 6595 9310
imp 9311 89
all 9312
imp 9313 89
* 1 9310
+ 9315 798
= 17 9316
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
imp 9314 9321
imp 9322 89
+ 9290 848
s 9324
* 9325 5
s 9326
= 6474 9327
imp 9328 89
all 9329
imp 9330 89
* 1 9327
+ 9332 739
= 17 9333
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
imp 9331 9338
imp 9339 89
imp 9340 89
imp 9323 9341
imp 9342 89
imp 9343 89
imp 9306 9344
imp 9345 89
* 849 9237
= 169 9347
imp 9348 89
all 9349
imp 9350 89
imp 2396 264
imp 9351 9352
all 9353
all 9354
+ 2962 563
* 849 9356
s 9357
* 9358 5
s 9359
= 9123 9360
imp 9361 89
all 9362
imp 9363 89
* 1 9360
+ 9365 9121
= 17 9366
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
imp 9364 9371
imp 9372 89
+ 9357 51
s 9374
* 9375 5
s 9376
= 6910 9377
imp 9378 89
all 9379
imp 9380 89
* 1 9377
+ 9382 6908
= 17 9383
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
imp 9381 9388
imp 9389 89
+ 9357 848
s 9391
* 9392 5
s 9393
= 9148 9394
imp 9395 89
all 9396
imp 9397 89
* 1 9394
+ 9399 861
= 17 9400
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
imp 9398 9405
imp 9406 89
imp 9407 89
imp 9390 9408
imp 9409 89
imp 9410 89
imp 9373 9411
imp 9412 89
imp 9413 89
imp 9355 9414
imp 9415 89
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
all 9420
+ 6572 2962
* 849 9422
= 169 9423
imp 9424 89
all 9425
imp 9426 89
imp 9427 6076
all 9428
all 9429
+ 6228 1264
* 849 9431
s 9432
* 9433 5
s 9434
= 9181 9435
imp 9436 89
all 9437
imp 9438 89
* 1 9435
+ 9440 9179
= 17 9441
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
imp 9439 9446
imp 9447 89
+ 9432 51
s 9449
* 9450 5
s 9451
= 9123 9452
imp 9453 89
all 9454
imp 9455 89
* 1 9452
+ 9457 9121
= 17 9458
imp 9459 89
all 9460
imp 9461 89
imp 9462 89
imp 9456 9463
imp 9464 89
+ 9432 848
s 9466
* 9467 5
s 9468
= 665 9469
imp 9470 89
all 9471
imp 9472 89
* 1 9469
+ 9474 112
= 17 9475
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
imp 9473 9480
imp 9481 89
imp 9482 89
imp 9465 9483
imp 9484 89
imp 9485 89
imp 9448 9486
imp 9487 89
imp 9488 89
imp 9430 9489
imp 9490 89
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
+ 6771 6228
* 849 9498
= 169 9499
imp 9500 89
all 9501
imp 9502 89
imp 9503 700
all 9504
all 9505
s 2535
s 9507
+ 9508 1
s 9347
* 9510 5
s 9511
= 9509 9512
imp 9513 89
all 9514
imp 9515 89
* 1 9512
+ 9517 9507
= 17 9518
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
imp 9516 9523
imp 9524 89
+ 9347 51
s 9526
* 9527 5
s 9528
= 562 9529
imp 9530 89
all 9531
imp 9532 89
* 1 9529
+ 9534 127
= 17 9535
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
imp 9533 9540
imp 9541 89
+ 9347 848
s 9543
* 9544 5
s 9545
= 665 9546
imp 9547 89
all 9548
imp 9549 89
* 1 9546
+ 9551 112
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
imp 9565 89
imp 9506 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
all 9572
imp 9573 89
all 9574
+ 6908 6459
* 849 9576
= 169 9577
imp 9578 89
all 9579
imp 9580 89
imp 9581 6224
all 9582
all 9583
s 9423
* 9585 5
s 9586
= 1019 9587
imp 9588 89
all 9589
imp 9590 89
* 1 9587
+ 9592 364
= 17 9593
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
imp 9591 9598
imp 9599 89
+ 9423 51
s 9601
* 9602 5
s 9603
= 562 9604
imp 9605 89
all 9606
imp 9607 89
* 1 9604
+ 9609 127
= 17 9610
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
imp 9608 9615
imp 9616 89
+ 9423 848
s 9618
* 9619 5
s 9620
= 665 9621
imp 9622 89
all 9623
imp 9624 89
* 1 9621
+ 9626 112
= 17 9627
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
imp 9625 9632
imp 9633 89
imp 9634 89
imp 9617 9635
imp 9636 89
imp 9637 89
imp 9600 9638
imp 9639 89
imp 9640 89
imp 9584 9641
imp 9642 89
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
all 9647
imp 9648 89
all 9649
all 9650
+ 563 168
= 861 800
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
imp 797 9657
imp 9658 89
imp 9659 264
imp 1015 9660
all 9661
all 9662
imp 9663 1077
imp 9664 89
imp 9665 89
all 9666
imp 9667 89
imp 9668 89
all 9669
imp 9670 89
all 9671
all 9672
all 9673
all 9674
spec 1090 5 3732
spec 9675 1 9676
spec 1088 9652 9677
spec 9651 6572 9678
spec 9575 6459 9679
spec 9497 690 9680
= 9509 3223
imp 9682 89
all 9683
imp 9684 89
+ 3228 9507
= 112 9686
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
imp 9685 9691
imp 9692 89
= 9181 3238
imp 9694 89
all 9695
imp 9696 89
+ 3243 9179
= 112 9698
imp 9699 89
all 9700
imp 9701 89
imp 9702 89
imp 9697 9703
imp 9704 89
+ 6908 1
= 9706 3253
imp 9707 89
all 9708
imp 9709 89
+ 3258 1733
= 112 9711
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
imp 9710 9716
imp 9717 89
imp 9718 89
imp 9705 9719
imp 9720 89
imp 9721 89
imp 9693 9722
imp 9723 89
imp 9724 89
imp 3221 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
s 7195
s 9737
+ 9738 1
= 9739 3223
imp 9740 89
all 9741
imp 9742 89
+ 3228 9737
= 112 9744
imp 9745 89
all 9746
imp 9747 89
imp 9748 89
imp 9743 9749
imp 9750 89
= 9509 3238
imp 9752 89
all 9753
imp 9754 89
+ 3243 9507
= 112 9756
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
imp 9755 9761
imp 9762 89
+ 9121 1
= 9764 3253
imp 9765 89
all 9766
imp 9767 89
+ 3258 2050
= 112 9769
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
imp 9768 9774
imp 9775 89
imp 9776 89
imp 9763 9777
imp 9778 89
imp 9779 89
imp 9751 9780
imp 9781 89
imp 9782 89
imp 3221 9783
imp 9784 89
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
= 7 9431
imp 9795 89
all 9796
imp 9797 89
= 9764 3238
imp 9799 89
all 9800
imp 9801 89
+ 3243 2050
= 112 9803
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
imp 9802 9808
imp 9809 89
imp 9810 9719
imp 9811 89
imp 9812 89
imp 9193 9813
imp 9814 89
imp 9815 89
imp 9798 9816
imp 9817 89
imp 9818 89
all 9819
imp 9820 89
+ 9179 1
= 9822 3223
imp 9823 89
all 9824
imp 9825 89
+ 3228 2528
= 112 9827
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
imp 9826 9832
imp 9833 89
= 9706 3238
imp 9835 89
all 9836
imp 9837 89
+ 3243 1733
= 112 9839
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
imp 9838 9844
imp 9845 89
imp 9846 9219
imp 9847 89
imp 9848 89
imp 9834 9849
imp 9850 89
imp 9851 89
imp 9798 9852
imp 9853 89
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
imp 9821 9858
imp 9859 89
= 7 9237
imp 9861 89
all 9862
imp 9863 89
= 9509 4230
imp 9865 89
all 9866
imp 9867 89
+ 4235 9507
= 127 9869
imp 9870 89
all 9871
imp 9872 89
imp 9873 89
imp 9868 9874
imp 9875 89
= 9822 4245
imp 9877 89
all 9878
imp 9879 89
+ 4250 2528
= 127 9881
imp 9882 89
all 9883
imp 9884 89
imp 9885 89
imp 9880 9886
imp 9887 89
= 169 4260
imp 9889 89
all 9890
imp 9891 89
+ 4265 17
= 127 9893
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
imp 9892 9898
imp 9899 89
imp 9900 89
imp 9888 9901
imp 9902 89
imp 9903 89
imp 9876 9904
imp 9905 89
imp 9906 89
imp 9864 9907
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
+ 9507 1
= 9913 4230
imp 9914 89
all 9915
imp 9916 89
+ 4235 2535
= 127 9918
imp 9919 89
all 9920
imp 9921 89
imp 9922 89
imp 9917 9923
imp 9924 89
= 169 4245
imp 9926 89
all 9927
imp 9928 89
+ 4250 17
= 127 9930
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
imp 9929 9935
imp 9936 89
= 9706 4260
imp 9938 89
all 9939
imp 9940 89
+ 4265 1733
= 127 9942
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
imp 9941 9947
imp 9948 89
imp 9949 89
imp 9937 9950
imp 9951 89
imp 9952 89
imp 9925 9953
imp 9954 89
imp 9955 89
imp 9864 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
imp 9912 9962
imp 9963 89
imp 9964 89
all 9965
imp 9966 89
= 6908 0
= 798 6772
imp 9968 9969
= 9121 193
imp 4258 9950
imp 9972 89
imp 9973 89
imp 4243 9974
imp 9975 89
imp 9976 89
imp 9864 9977
imp 9978 89
imp 9979 89
all 9980
imp 9981 89
imp 9968 9982
imp 9971 9983
all 9984
= 9179 6
= 7 9498
imp 9987 89
all 9988
imp 9989 89
s 7434
s 9991
+ 9992 1
= 9993 4292
imp 9994 89
all 9995
imp 9996 89
+ 4297 9991
= 512 9998
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
imp 9997 10003
imp 10004 89
imp 10005 4339
imp 10006 89
imp 10007 89
imp 9990 10008
imp 10009 89
imp 10010 89
all 10011
imp 10012 89
= 9822 4322
imp 10014 89
all 10015
imp 10016 89
+ 4327 2528
= 512 10018
imp 10019 89
all 10020
imp 10021 89
imp 10022 89
imp 10017 10023
imp 10024 89
imp 10025 89
imp 4371 10026
imp 10027 89
imp 10028 89
imp 4359 10029
imp 10030 89
imp 10031 89
imp 9990 10032
imp 10033 89
imp 10034 89
all 10035
imp 10036 89
imp 10037 89
imp 10013 10038
imp 10039 89
imp 10040 89
all 10041
imp 10042 89
imp 9971 10043
imp 9986 10044
all 10045
all 10046
imp 10047 89
imp 9985 10048
imp 10049 89
imp 10050 89
imp 9970 10051
imp 10052 89
= 127 9686
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
imp 9685 10058
imp 10059 89
= 127 9698
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
imp 9697 10065
imp 10066 89
= 127 9711
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
imp 9710 10072
imp 10073 89
imp 10074 89
imp 10067 10075
imp 10076 89
imp 10077 89
imp 10060 10078
imp 10079 89
imp 10080 89
imp 4562 10081
imp 10082 89
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
all 10087
imp 10088 89
spec 9792 5 3732
spec 10087 1 3732
s 9498
= 562 10092
imp 10093 89
all 10094
imp 10095 89
imp 10096 3565
all 10097
all 10098
all 10099
all 10100
imp 10101 9414
imp 10102 89
+ 1725 561
spec 9228 10104 3732
= 562 9498
imp 10106 89
all 10107
imp 10108 89
imp 10109 2753
all 10110
all 10111
all 10112
all 10113
imp 9427 2357
all 10115
all 10116
= 562 9576
imp 10118 89
all 10119
imp 10120 89
imp 10121 2361
all 10122
all 10123
all 10124
all 10125
* 9433 17
s 10127
= 9181 10128
imp 10129 89
all 10130
imp 10131 89
* 1 10128
+ 10133 9179
= 112 10134
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
imp 10132 10139
imp 10140 89
* 9450 17
s 10142
= 9123 10143
imp 10144 89
all 10145
imp 10146 89
* 1 10143
+ 10148 9121
= 112 10149
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
imp 10147 10154
imp 10155 89
* 9467 17
s 10157
= 7 10158
imp 10159 89
all 10160
imp 10161 89
* 1 10158
+ 10163 5
= 112 10164
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
imp 10162 10169
imp 10170 89
imp 10171 89
imp 10156 10172
imp 10173 89
imp 10174 89
imp 10141 10175
imp 10176 89
= 9121 0
= 1 6909
imp 10178 10179
= 9179 193
= 7 9422
imp 10182 89
all 10183
imp 10184 89
imp 10185 4722
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
imp 10178 10190
imp 10181 10191
all 10192
= 9507 6
= 7 9576
imp 10195 89
all 10196
imp 10197 89
s 7689
s 10199
+ 10200 1
= 10201 4733
imp 10202 89
all 10203
imp 10204 89
+ 4738 10199
= 519 10206
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
imp 10205 10211
imp 10212 89
imp 10213 4780
imp 10214 89
imp 10215 89
imp 10198 10216
imp 10217 89
imp 10218 89
all 10219
imp 10220 89
imp 10198 4831
imp 10222 89
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
imp 10221 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
imp 10181 10232
imp 10194 10233
all 10234
all 10235
imp 10236 89
imp 10193 10237
imp 10238 89
imp 10239 89
imp 10180 10240
imp 10241 89
s 9576
= 562 10243
imp 10244 89
all 10245
imp 10246 89
imp 10247 2367
all 10248
all 10249
all 10250
all 10251
imp 10242 10252
imp 10177 10253
imp 10126 10254
imp 10117 10255
imp 699 2396
imp 9503 10257
all 10258
all 10259
+ 9121 6572
= 562 10261
imp 10262 89
all 10263
imp 10264 89
imp 10265 2657
all 10266
all 10267
all 10268
all 10269
* 9510 112
s 10271
= 9509 10272
imp 10273 89
all 10274
imp 10275 89
* 1 10272
+ 10277 9507
= 127 10278
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
imp 10276 10283
imp 10284 89
* 9527 112
s 10286
= 169 10287
imp 10288 89
all 10289
imp 10290 89
* 1 10287
+ 10292 17
= 127 10293
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
imp 10291 10298
imp 10299 89
* 9544 112
s 10301
= 7 10302
imp 10303 89
all 10304
imp 10305 89
* 1 10302
+ 10307 5
= 127 10308
imp 10309 89
all 10310
imp 10311 89
imp 10312 89
imp 10306 10313
imp 10314 89
imp 10315 89
imp 10300 10316
imp 10317 89
imp 10318 89
imp 10285 10319
imp 10320 89
= 9179 0
imp 10322 1661
= 9507 193
imp 9990 4960
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
imp 1660 10329
imp 10324 10330
all 10331
= 9737 6
= 7 10261
imp 10334 89
all 10335
imp 10336 89
s 7892
s 10338
+ 10339 1
= 10340 1460
imp 10341 89
all 10342
imp 10343 89
+ 1465 10338
= 690 10345
imp 10346 89
all 10347
imp 10348 89
imp 10349 89
imp 10344 10350
imp 10351 89
imp 10352 1507
imp 10353 89
imp 10354 89
imp 10337 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 10337 5019
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
imp 10360 10366
imp 10367 89
imp 10368 89
all 10369
imp 10370 89
imp 1663 10371
imp 10333 10372
all 10373
all 10374
imp 10375 89
imp 10332 10376
imp 10377 89
imp 10378 89
imp 10323 10379
imp 10380 89
s 10261
= 562 10382
imp 10383 89
all 10384
imp 10385 89
imp 10386 2753
all 10387
all 10388
all 10389
all 10390
imp 10381 10391
imp 10321 10392
imp 10270 10393
imp 10260 10394
all 10395
imp 9581 749
all 10397
all 10398
+ 9179 6771
= 562 10400
imp 10401 89
all 10402
imp 10403 89
imp 10404 3211
all 10405
all 10406
all 10407
all 10408
* 9585 127
s 10410
= 665 10411
imp 10412 89
all 10413
imp 10414 89
* 1 10411
+ 10416 112
= 364 10417
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
imp 10415 10422
imp 10423 89
* 9602 127
s 10425
= 169 10426
imp 10427 89
all 10428
imp 10429 89
* 1 10426
+ 10431 17
= 364 10432
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
imp 10430 10437
imp 10438 89
* 9619 127
s 10440
= 7 10441
imp 10442 89
all 10443
imp 10444 89
* 1 10441
+ 10446 5
= 364 10447
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
imp 10445 10452
imp 10453 89
imp 10454 89
imp 10439 10455
imp 10456 89
imp 10457 89
imp 10424 10458
imp 10459 89
imp 10198 5148
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
imp 1660 10465
imp 1663 10466
all 10467
= 7 10400
imp 10469 89
all 10470
imp 10471 89
imp 10472 5171
imp 10473 89
imp 10474 89
all 10475
imp 10476 89
imp 10472 5207
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
imp 10477 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
imp 1663 10488
imp 1720 10489
all 10490
all 10491
imp 10492 89
imp 10468 10493
imp 10494 89
imp 10495 89
imp 1662 10496
imp 10497 89
s 10400
= 562 10499
imp 10500 89
all 10501
imp 10502 89
imp 10503 2361
all 10504
all 10505
all 10506
all 10507
imp 10498 10508
imp 10460 10509
imp 10409 10510
imp 10399 10511
all 10512
all 10513
imp 870 5260
imp 2774 10515
all 10516
all 10517
imp 7316 5562
imp 10518 10519
all 10520
all 10521
all 10522
all 10523
imp 1107 699
imp 2774 10525
all 10526
all 10527
imp 7555 2973
imp 10528 10529
all 10530
all 10531
all 10532
all 10533
all 10534
= 1733 800
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
imp 797 10540
imp 10541 89
imp 10542 699
imp 2774 10543
all 10544
all 10545
= 2528 2433
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
imp 2431 10551
imp 10552 89
= 2528 2448
imp 10554 89
all 10555
imp 10556 89
imp 10557 89
imp 2446 10558
imp 10559 89
= 2528 2463
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
imp 2461 10565
imp 10566 89
imp 10567 89
imp 10560 10568
imp 10569 89
imp 10570 89
imp 10553 10571
imp 10572 89
= 7195 2481
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
imp 2480 10578
imp 10579 89
= 7195 2493
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
imp 2492 10585
imp 10586 89
= 7195 2505
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
imp 2504 10592
imp 10593 89
imp 10594 89
imp 10587 10595
imp 10596 89
imp 10597 89
imp 10580 10598
imp 10599 89
imp 10600 89
imp 1667 10601
imp 10602 89
imp 10603 89
all 10604
imp 10605 89
imp 1660 10606
imp 1663 10607
all 10608
= 7689 2537
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
imp 2534 10614
imp 10615 89
= 7689 2552
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
imp 2550 10621
imp 10622 89
= 7689 2567
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
imp 2565 10628
imp 10629 89
imp 10630 89
imp 10623 10631
imp 10632 89
imp 10633 89
imp 10616 10634
imp 10635 89
imp 10636 89
imp 1724 10637
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
= 7689 2591
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
imp 2590 10647
imp 10648 89
= 7689 2603
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
imp 2602 10654
imp 10655 89
= 7689 2615
imp 10657 89
all 10658
imp 10659 89
imp 10660 89
imp 2614 10661
imp 10662 89
imp 10663 89
imp 10656 10664
imp 10665 89
imp 10666 89
imp 10649 10667
imp 10668 89
imp 10669 89
imp 1724 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
imp 10642 10676
imp 10677 89
imp 10678 89
all 10679
imp 10680 89
imp 1663 10681
imp 1720 10682
all 10683
all 10684
imp 10685 89
imp 10609 10686
imp 10687 89
imp 10688 89
imp 1662 10689
imp 10690 89
imp 10573 10691
imp 2782 10692
all 10693
all 10694
all 10695
all 10696
imp 10697 2973
imp 10546 10698
all 10699
all 10700
all 10701
all 10702
all 10703
all 10704
spec 2982 112 3732
spec 10705 17 10706
spec 10535 5 10707
spec 10524 1 10708
spec 2978 10104 10709
spec 10514 6908 10710
spec 10396 6771 10711
spec 10256 798 10712
mp 9355 10713 3732
mp 10114 10714 3732
mp 9413 10715 3732
mp 10053 10716 3732
mp 10101 3732 10717
mp 9413 10718 3732
intro 10719
mp 10103 10105 10720
intro 10721
mp 9230 10091 10722
intro 10723
mp 10089 10090 10724
intro 10725
intro 10726
= 0 6908
= 216 9121
imp 10729 89
all 10730
imp 10731 89
spec 5762 6908 5763
spec 220 1733 3732
mp 10732 10733 10734
= 1 9121
refl 6908
law 10737
subst 10736 6908 0 3732 10738
mp 10728 10735 10739
intro 10740
dne 10741
intro 10742
mp 9970 3732 10743
intro 10743
gen 10745
mp 9985 3732 10746
= 1019 4733
imp 10748 89
all 10749
imp 10750 89
+ 4738 364
= 519 10752
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
imp 10751 10757
imp 10758 89
= 9913 4763
imp 10760 89
all 10761
imp 10762 89
+ 4768 2535
= 519 10764
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
imp 10763 10769
imp 10770 89
imp 10771 89
imp 4812 10772
imp 10773 89
imp 10774 89
imp 10759 10775
imp 10776 89
imp 10777 89
imp 10198 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
imp 10221 10784
imp 10785 89
imp 10786 89
all 10787
imp 10788 89
= 2528 1
imp 10181 10790
spec 1386 2050 3732
spec 10791 1 10792
mp 9971 10793 3732
+ 9991 1
= 10795 4748
imp 10796 89
all 10797
imp 10798 89
+ 4753 7434
= 519 10800
imp 10801 89
all 10802
imp 10803 89
imp 10804 89
imp 10799 10805
imp 10806 89
imp 10807 4777
imp 10808 89
imp 10809 89
imp 10213 10810
imp 10811 89
imp 10812 89
imp 10198 10813
imp 10814 89
imp 10815 89
all 10816
imp 10817 89
= 665 4733
imp 10819 89
all 10820
imp 10821 89
+ 4738 112
= 519 10823
imp 10824 89
all 10825
imp 10826 89
imp 10827 89
imp 10822 10828
imp 10829 89
imp 10830 10775
imp 10831 89
imp 10832 89
imp 10198 10833
imp 10834 89
imp 10835 89
all 10836
imp 10837 89
imp 10838 89
imp 10818 10839
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
= 2535 1
imp 10324 10845
spec 1386 2528 3732
spec 10846 5 10847
mp 9986 10848 3732
subst 10844 2528 5 10849 3732
subst 10789 2050 1 10794 10850
intro 10851
intro 10852
gen 10853
gen 10854
mp 10047 10747 10855
intro 10856
mp 10050 10744 10857
intro 10858
mp 10053 10727 10859
intro 10860
spec 9965 861 3732
mp 9860 10862 3732
intro 10863
mp 9967 10861 10864
intro 10865
= 6428 9356
imp 10867 89
all 10868
imp 10869 89
s 1011
* 10871 5
s 10872
= 9123 10873
imp 10874 89
all 10875
imp 10876 89
* 1 10873
+ 10878 9121
= 17 10879
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
imp 10877 10884
imp 10885 89
+ 1011 51
s 10887
* 10888 5
s 10889
= 9706 10890
imp 10891 89
all 10892
imp 10893 89
* 1 10890
+ 10895 1733
= 17 10896
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
imp 10894 10901
imp 10902 89
+ 1011 848
s 10904
* 10905 5
s 10906
= 9206 10907
imp 10908 89
all 10909
imp 10910 89
* 1 10907
+ 10912 1098
= 17 10913
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
imp 10911 10918
imp 10919 89
imp 10920 89
imp 10903 10921
imp 10922 89
imp 10923 89
imp 10886 10924
imp 10925 89
imp 10926 89
imp 10870 10927
imp 10928 89
spec 9819 519 3732
= 6428 2962
imp 10931 89
all 10932
imp 10933 89
= 6474 6228
imp 10935 89
all 10936
imp 10937 89
= 6474 5
imp 10939 89
all 10940
imp 10941 89
imp 10942 10942
imp 10938 10943
= 6595 17
imp 10945 89
all 10946
imp 10947 89
= 6595 5
imp 10949 89
all 10950
imp 10951 89
imp 108 10952
imp 10948 10953
all 10954
spec 125 1725 3732
spec 10955 1725 10956
spec 10944 10104 10957
spec 92 1725 3732
mp 10934 10958 10959
= 10104 10104
spec 10868 561 3732
refl 10104
law 10963
mp 10961 10962 10964
intro 10965
mp 10870 10960 10966
mp 10870 3732 10967
* 10871 112
s 10969
= 9123 10970
imp 10971 89
all 10972
imp 10973 89
* 1 10970
+ 10975 9121
= 127 10976
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
imp 10974 10981
imp 10982 89
* 10888 112
s 10984
= 9706 10985
imp 10986 89
all 10987
imp 10988 89
* 1 10985
+ 10990 1733
= 127 10991
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
imp 10989 10996
imp 10997 89
* 10905 112
s 10999
= 9206 11000
imp 11001 89
all 11002
imp 11003 89
* 1 11000
+ 11005 1098
= 127 11006
imp 11007 89
all 11008
imp 11009 89
imp 11010 89
imp 11004 11011
imp 11012 89
imp 11013 89
imp 10998 11014
imp 11015 89
imp 11016 89
imp 10983 11017
imp 11018 89
= 6474 9431
imp 11020 89
all 11021
imp 11022 89
* 849 739
s 11024
* 11025 127
s 11026
= 9181 11027
imp 11028 89
all 11029
imp 11030 89
* 1 11027
+ 11032 9179
= 364 11033
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
imp 11031 11038
imp 11039 89
+ 11024 51
s 11041
* 11042 127
s 11043
= 9764 11044
imp 11045 89
all 11046
imp 11047 89
* 1 11044
+ 11049 2050
= 364 11050
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
imp 11048 11055
imp 11056 89
+ 11024 848
s 11058
* 11059 127
s 11060
= 7 11061
imp 11062 89
all 11063
imp 11064 89
* 1 11061
+ 11066 5
= 364 11067
imp 11068 89
all 11069
imp 11070 89
imp 11071 89
imp 11065 11072
imp 11073 89
imp 11074 89
imp 11057 11075
imp 11076 89
imp 11077 89
imp 11040 11078
imp 11079 89
* 11025 17
s 11081
= 9181 11082
imp 11083 89
all 11084
imp 11085 89
* 1 11082
+ 11087 9179
= 112 11088
imp 11089 89
all 11090
imp 11091 89
imp 11092 89
imp 11086 11093
imp 11094 89
* 11042 17
s 11096
= 9764 11097
imp 11098 89
all 11099
imp 11100 89
* 1 11097
+ 11102 2050
= 112 11103
imp 11104 89
all 11105
imp 11106 89
imp 11107 89
imp 11101 11108
imp 11109 89
* 11059 17
s 11111
= 7 11112
imp 11113 89
all 11114
imp 11115 89
* 1 11112
+ 11117 5
= 112 11118
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
imp 11116 11123
imp 11124 89
imp 11125 89
imp 11110 11126
imp 11127 89
imp 11128 89
imp 11095 11129
imp 11130 89
imp 11080 11131
imp 11023 11132
imp 10117 11133
= 6595 9237
imp 11135 89
all 11136
imp 11137 89
* 849 798
s 11139
* 11140 364
s 11141
= 9509 11142
imp 11143 89
all 11144
imp 11145 89
* 1 11142
+ 11147 9507
= 512 11148
imp 11149 89
all 11150
imp 11151 89
imp 11152 89
imp 11146 11153
imp 11154 89
+ 11139 51
s 11156
* 11157 364
s 11158
= 169 11159
imp 11160 89
all 11161
imp 11162 89
* 1 11159
+ 11164 17
= 512 11165
imp 11166 89
all 11167
imp 11168 89
imp 11169 89
imp 11163 11170
imp 11171 89
+ 11139 848
s 11173
* 11174 364
s 11175
= 7 11176
imp 11177 89
all 11178
imp 11179 89
* 1 11176
+ 11181 5
= 512 11182
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
imp 11180 11187
imp 11188 89
imp 11189 89
imp 11172 11190
imp 11191 89
imp 11192 89
imp 11155 11193
imp 11194 89
* 11140 112
s 11196
= 9509 11197
imp 11198 89
all 11199
imp 11200 89
* 1 11197
+ 11202 9507
= 127 11203
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
imp 11201 11208
imp 11209 89
* 11157 112
s 11211
= 169 11212
imp 11213 89
all 11214
imp 11215 89
* 1 11212
+ 11217 17
= 127 11218
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
imp 11216 11223
imp 11224 89
* 11174 112
s 11226
= 7 11227
imp 11228 89
all 11229
imp 11230 89
* 1 11227
+ 11232 5
= 127 11233
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
imp 11231 11238
imp 11239 89
imp 11240 89
imp 11225 11241
imp 11242 89
imp 11243 89
imp 11210 11244
imp 11245 89
imp 11195 11246
imp 11138 11247
imp 10260 11248
all 11249
= 9148 9422
imp 11251 89
all 11252
imp 11253 89
* 849 861
s 11255
* 11256 512
s 11257
= 665 11258
imp 11259 89
all 11260
imp 11261 89
* 1 11258
+ 11263 112
= 519 11264
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
imp 11262 11269
imp 11270 89
+ 11255 51
s 11272
* 11273 512
s 11274
= 169 11275
imp 11276 89
all 11277
imp 11278 89
* 1 11275
+ 11280 17
= 519 11281
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
imp 11279 11286
imp 11287 89
+ 11255 848
s 11289
* 11290 512
s 11291
= 7 11292
imp 11293 89
all 11294
imp 11295 89
* 1 11292
+ 11297 5
= 519 11298
imp 11299 89
all 11300
imp 11301 89
imp 11302 89
imp 11296 11303
imp 11304 89
imp 11305 89
imp 11288 11306
imp 11307 89
imp 11308 89
imp 11271 11309
imp 11310 89
* 11256 127
s 11312
= 665 11313
imp 11314 89
all 11315
imp 11316 89
* 1 11313
+ 11318 112
= 364 11319
imp 11320 89
all 11321
imp 11322 89
imp 11323 89
imp 11317 11324
imp 11325 89
* 11273 127
s 11327
= 169 11328
imp 11329 89
all 11330
imp 11331 89
* 1 11328
+ 11333 17
= 364 11334
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
imp 11332 11339
imp 11340 89
* 11290 127
s 11342
= 7 11343
imp 11344 89
all 11345
imp 11346 89
* 1 11343
+ 11348 5
= 364 11349
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
imp 11347 11354
imp 11355 89
imp 11356 89
imp 11341 11357
imp 11358 89
imp 11359 89
imp 11326 11360
imp 11361 89
imp 11311 11362
imp 11254 11363
imp 10399 11364
all 11365
all 11366
* 849 10261
= 169 11368
imp 11369 89
all 11370
imp 11371 89
imp 11372 2775
all 11373
all 11374
imp 2718 2838
imp 10109 11376
imp 11375 11377
all 11378
all 11379
all 11380
imp 1107 8531
imp 854 11382
all 11383
all 11384
imp 1179 4438
imp 878 11386
imp 11385 11387
all 11388
all 11389
all 11390
all 11391
all 11392
imp 7576 748
imp 854 11394
all 11395
all 11396
imp 3038 986
imp 878 11398
imp 11397 11399
all 11400
all 11401
all 11402
all 11403
all 11404
all 11405
= 2050 863
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
imp 860 11411
imp 11412 89
imp 11413 748
imp 854 11414
all 11415
all 11416
= 1098 888
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
imp 886 11422
imp 11423 89
= 1098 905
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
imp 903 11429
imp 11430 89
= 1098 922
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
imp 920 11436
imp 11437 89
imp 11438 89
imp 11431 11439
imp 11440 89
imp 11441 89
imp 11424 11442
imp 11443 89
imp 11444 986
imp 878 11445
imp 11417 11446
all 11447
all 11448
all 11449
all 11450
all 11451
all 11452
all 11453
spec 997 112 3732
spec 11454 17 11455
spec 11406 5 11456
spec 11393 1 11457
spec 993 10104 11458
spec 11381 519 11459
spec 11367 6908 11460
spec 11250 1098 11461
spec 11134 861 11462
mp 9355 11463 3732
mp 10870 11464 10967
mp 11019 11465 3732
mp 10926 10968 11466
intro 11467
mp 10929 10930 11468
intro 11469
mp 9821 3732 11470
+ 2962 364
s 11472
+ 11473 1
= 11474 9356
imp 11475 89
all 11476
imp 11477 89
* 849 11472
s 11479
* 11480 5
s 11481
= 9764 11482
imp 11483 89
all 11484
imp 11485 89
* 1 11482
+ 11487 2050
= 17 11488
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
imp 11486 11493
imp 11494 89
+ 11479 51
s 11496
* 11497 5
s 11498
= 9206 11499
imp 11500 89
all 11501
imp 11502 89
* 1 11499
+ 11504 1098
= 17 11505
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
imp 11503 11510
imp 11511 89
+ 11479 848
s 11513
* 11514 5
s 11515
= 9148 11516
imp 11517 89
all 11518
imp 11519 89
* 1 11516
+ 11521 861
= 17 11522
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
imp 11520 11527
imp 11528 89
imp 11529 89
imp 11512 11530
imp 11531 89
imp 11532 89
imp 11495 11533
imp 11534 89
imp 11535 89
imp 11478 11536
imp 11537 89
+ 1725 127
spec 9855 11539 3732
+ 6228 512
s 11541
+ 11542 1
= 11543 5
imp 11544 89
all 11545
imp 11546 89
+ 561 1725
+ 563 2962
= 11549 1
+ 127 519
+ 51 11551
+ 51 11552
= 1 9356
= 9356 1
+ 51 519
+ 51 127
+ 11556 11557
+ 51 690
+ 51 364
+ 11559 11560
= 11561 1
+ 519 11557
+ 51 11563
+ 690 11560
+ 51 11565
= 11566 216
= 11565 1
+ 519 127
+ 51 11569
+ 690 364
+ 51 11571
= 11572 216
+ 690 1
+ 1 690
= 11574 11575
spec 15 519 3732
spec 11576 127 11577
refl 11570
law 11579
subst 11573 11569 11551 11578 11580
+ 690 216
+ 51 11574
= 11582 11583
+ 739 8
+ 739 1
+ 5 11586
= 11585 11587
all 11588
spec 34 519 3732
spec 11589 51 11590
spec 11584 127 11591
subst 11568 11570 11552 11581 11592
refl 11564
law 11594
subst 11567 11563 11552 11593 11595
+ 11559 1
= 11597 11583
+ 51 5
+ 11599 1
+ 51 8
= 11600 11601
all 11602
spec 23 51 3732
spec 11603 519 11604
spec 11598 11557 11605
subst 11562 11564 11553 11596 11606
+ 11556 561
+ 11559 563
= 11609 11597
= 563 1
+ 127 51
+ 364 1
+ 1 364
= 11613 11614
spec 15 127 3732
spec 11615 51 11616
+ 364 51
= 1 11618
= 11618 1
+ 127 0
s 11621
+ 364 0
s 11623
= 11624 193
add0 127
law 11626
refl 11622
law 11628
subst 11625 11621 127 11627 11629
addS 127 0
law 11631
subst 11620 11622 561 11630 11632
refl 11612
law 11634
subst 11619 11612 561 11633 11635
subst 11611 11612 11557 11617 11636
refl 11608
law 11638
subst 11610 561 11557 11637 11639
+ 1 563
= 9356 11641
= 2962 1
+ 519 51
spec 11576 51 11577
+ 690 51
= 1 11646
= 11646 1
+ 519 0
s 11649
+ 690 0
s 11651
= 11652 193
add0 519
law 11654
refl 11650
law 11656
subst 11653 11649 519 11655 11657
addS 519 0
law 11659
subst 11648 11650 1725 11658 11660
refl 11644
law 11662
subst 11647 11644 1725 11661 11663
subst 11643 11644 11556 11645 11664
subst 11642 1725 11556 11665 10964
subst 11555 11608 11558 11640 11666
subst 11555 11558 11553 11607 11667
subst 11554 10104 11553 11668 10964
+ 11557 11556
+ 11560 11559
= 11671 1
+ 127 11556
+ 51 11673
+ 364 11559
+ 51 11675
= 11676 216
+ 364 216
+ 51 11613
= 11678 11679
+ 512 8
+ 512 1
+ 5 11682
= 11681 11683
all 11684
spec 34 127 3732
spec 11685 51 11686
spec 11680 519 11687
refl 11674
law 11689
subst 11677 11673 11552 11688 11690
+ 11560 1
= 11692 11679
spec 11603 127 11604
spec 11693 11556 11694
subst 11672 11674 11553 11691 11695
+ 11557 1725
+ 11560 2962
= 11698 11692
refl 11697
law 11700
subst 11699 1725 11556 11665 11701
+ 1 2962
= 11549 11703
refl 11548
law 11705
subst 11704 561 11557 11637 11706
subst 11550 11697 11670 11702 11707
subst 11550 11670 11553 11696 11708
subst 11550 11553 10104 11669 11709
+ 1264 6228
= 7 11711
imp 11712 89
all 11713
imp 11714 89
+ 127 1725
+ 364 2962
= 11717 1
= 1 11472
= 11472 1
+ 11556 127
+ 11559 364
= 11722 1
spec 11598 127 11605
subst 11723 11570 11552 11581 11724
= 11472 11614
refl 11539
law 11727
subst 11726 1725 11556 11665 11728
subst 11720 11721 11552 11725 11729
subst 11719 11539 11552 11730 11728
= 11717 11613
refl 11716
law 11733
subst 11732 1725 11556 11665 11734
subst 11718 11673 11552 11688 11735
subst 11718 11552 11539 11731 11736
+ 512 6228
s 11738
+ 11739 1
+ 1264 5
= 11740 11741
imp 11742 89
all 11743
imp 11744 89
imp 10942 11745
imp 8392 11746
= 1726 1725
imp 11748 89
all 11749
imp 11750 89
+ 519 17
s 11752
+ 11753 1
+ 1725 5
= 11754 11755
imp 11756 89
all 11757
imp 11758 89
imp 108 11759
imp 11751 11760
all 11761
= 6428 112
imp 11763 89
all 11764
imp 11765 89
+ 690 17
s 11767
+ 11768 1
= 11769 135
imp 11770 89
all 11771
imp 11772 89
imp 108 11773
imp 11766 11774
all 11775
all 11776
spec 731 127 3732
spec 11777 561 11778
spec 11762 1725 11779
spec 11747 1725 11780
spec 92 561 3732
mp 8276 11781 11782
mp 10934 11783 10959
subst 11715 11716 11539 11737 11784
subst 11547 11548 10104 11710 11785
mp 11478 3732 11786
* 11480 112
s 11788
= 9764 11789
imp 11790 89
all 11791
imp 11792 89
* 1 11789
+ 11794 2050
= 127 11795
imp 11796 89
all 11797
imp 11798 89
imp 11799 89
imp 11793 11800
imp 11801 89
* 11497 112
s 11803
= 9206 11804
imp 11805 89
all 11806
imp 11807 89
* 1 11804
+ 11809 1098
= 127 11810
imp 11811 89
all 11812
imp 11813 89
imp 11814 89
imp 11808 11815
imp 11816 89
* 11514 112
s 11818
= 9148 11819
imp 11820 89
all 11821
imp 11822 89
* 1 11819
+ 11824 861
= 127 11825
imp 11826 89
all 11827
imp 11828 89
imp 11829 89
imp 11823 11830
imp 11831 89
imp 11832 89
imp 11817 11833
imp 11834 89
imp 11835 89
imp 11802 11836
imp 11837 89
= 11543 9431
imp 11839 89
all 11840
imp 11841 89
* 849 11541
s 11843
* 11844 127
s 11845
= 9822 11846
imp 11847 89
all 11848
imp 11849 89
* 1 11846
+ 11851 2528
= 364 11852
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
imp 11850 11857
imp 11858 89
+ 11843 51
s 11860
* 11861 127
s 11862
= 9706 11863
imp 11864 89
all 11865
imp 11866 89
* 1 11863
+ 11868 1733
= 364 11869
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
imp 11867 11874
imp 11875 89
+ 11843 848
s 11877
* 11878 127
s 11879
= 7 11880
imp 11881 89
all 11882
imp 11883 89
* 1 11880
+ 11885 5
= 364 11886
imp 11887 89
all 11888
imp 11889 89
imp 11890 89
imp 11884 11891
imp 11892 89
imp 11893 89
imp 11876 11894
imp 11895 89
imp 11896 89
imp 11859 11897
imp 11898 89
* 11844 17
s 11900
= 9822 11901
imp 11902 89
all 11903
imp 11904 89
* 1 11901
+ 11906 2528
= 112 11907
imp 11908 89
all 11909
imp 11910 89
imp 11911 89
imp 11905 11912
imp 11913 89
* 11861 17
s 11915
= 9706 11916
imp 11917 89
all 11918
imp 11919 89
* 1 11916
+ 11921 1733
= 112 11922
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
imp 11920 11927
imp 11928 89
* 11878 17
s 11930
= 7 11931
imp 11932 89
all 11933
imp 11934 89
* 1 11931
+ 11936 5
= 112 11937
imp 11938 89
all 11939
imp 11940 89
imp 11941 89
imp 11935 11942
imp 11943 89
imp 11944 89
imp 11929 11945
imp 11946 89
imp 11947 89
imp 11914 11948
imp 11949 89
imp 11899 11950
imp 11842 11951
imp 10117 11952
+ 6459 519
s 11954
+ 11955 1
= 11956 9237
imp 11957 89
all 11958
imp 11959 89
* 849 11954
s 11961
* 11962 364
s 11963
= 9913 11964
imp 11965 89
all 11966
imp 11967 89
* 1 11964
+ 11969 2535
= 512 11970
imp 11971 89
all 11972
imp 11973 89
imp 11974 89
imp 11968 11975
imp 11976 89
+ 11961 51
s 11978
* 11979 364
s 11980
= 169 11981
imp 11982 89
all 11983
imp 11984 89
* 1 11981
+ 11986 17
= 512 11987
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
imp 11985 11992
imp 11993 89
+ 11961 848
s 11995
* 11996 364
s 11997
= 7 11998
imp 11999 89
all 12000
imp 12001 89
* 1 11998
+ 12003 5
= 512 12004
imp 12005 89
all 12006
imp 12007 89
imp 12008 89
imp 12002 12009
imp 12010 89
imp 12011 89
imp 11994 12012
imp 12013 89
imp 12014 89
imp 11977 12015
imp 12016 89
* 11962 112
s 12018
= 9913 12019
imp 12020 89
all 12021
imp 12022 89
* 1 12019
+ 12024 2535
= 127 12025
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
imp 12023 12030
imp 12031 89
* 11979 112
s 12033
= 169 12034
imp 12035 89
all 12036
imp 12037 89
* 1 12034
+ 12039 17
= 127 12040
imp 12041 89
all 12042
imp 12043 89
imp 12044 89
imp 12038 12045
imp 12046 89
* 11996 112
s 12048
= 7 12049
imp 12050 89
all 12051
imp 12052 89
* 1 12049
+ 12054 5
= 127 12055
imp 12056 89
all 12057
imp 12058 89
imp 12059 89
imp 12053 12060
imp 12061 89
imp 12062 89
imp 12047 12063
imp 12064 89
imp 12065 89
imp 12032 12066
imp 12067 89
imp 12017 12068
imp 11960 12069
imp 10260 12070
all 12071
+ 6572 690
s 12073
+ 12074 1
= 12075 9422
imp 12076 89
all 12077
imp 12078 89
* 849 12073
s 12080
* 12081 512
s 12082
= 665 12083
imp 12084 89
all 12085
imp 12086 89
* 1 12083
+ 12088 112
= 519 12089
imp 12090 89
all 12091
imp 12092 89
imp 12093 89
imp 12087 12094
imp 12095 89
+ 12080 51
s 12097
* 12098 512
s 12099
= 169 12100
imp 12101 89
all 12102
imp 12103 89
* 1 12100
+ 12105 17
= 519 12106
imp 12107 89
all 12108
imp 12109 89
imp 12110 89
imp 12104 12111
imp 12112 89
+ 12080 848
s 12114
* 12115 512
s 12116
= 7 12117
imp 12118 89
all 12119
imp 12120 89
* 1 12117
+ 12122 5
= 519 12123
imp 12124 89
all 12125
imp 12126 89
imp 12127 89
imp 12121 12128
imp 12129 89
imp 12130 89
imp 12113 12131
imp 12132 89
imp 12133 89
imp 12096 12134
imp 12135 89
* 12081 127
s 12137
= 665 12138
imp 12139 89
all 12140
imp 12141 89
* 1 12138
+ 12143 112
= 364 12144
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
imp 12142 12149
imp 12150 89
* 12098 127
s 12152
= 169 12153
imp 12154 89
all 12155
imp 12156 89
* 1 12153
+ 12158 17
= 364 12159
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
imp 12157 12164
imp 12165 89
* 12115 127
s 12167
= 7 12168
imp 12169 89
all 12170
imp 12171 89
* 1 12168
+ 12173 5
= 364 12174
imp 12175 89
all 12176
imp 12177 89
imp 12178 89
imp 12172 12179
imp 12180 89
imp 12181 89
imp 12166 12182
imp 12183 89
imp 12184 89
imp 12151 12185
imp 12186 89
imp 12136 12187
imp 12079 12188
imp 10399 12189
all 12190
all 12191
spec 11381 11539 11459
spec 12192 1733 12193
spec 12072 861 12194
spec 11953 798 12195
mp 9355 12196 3732
mp 11478 12197 11786
mp 11838 12198 3732
mp 11535 11787 12199
intro 12200
mp 11538 11540 12201
intro 12202
mp 9857 11471 12203
intro 12204
mp 9860 10866 12205
intro 12206
mp 9413 3732 3732
intro 12208
intro 12209
mp 9415 3732 12210
intro 12211
dne 12212
mp 9413 12207 12213
intro 12214
mp 9355 3732 3732
intro 12216
intro 12217
mp 9415 3732 12218
intro 12219
dne 12220
mp 9355 12215 12221
intro 12222
mp 9416 12223 3732
mp 9794 3732 12224
intro 12225
gen 12226
mp 9418 3732 12227
intro 12228
dne 12229
mp 9736 3732 12230
intro 12231
gen 12232
mp 9421 9681 12233
intro 12234
dne 12235
intro 12236
= 9206 8136
imp 12238 89
all 12239
imp 12240 89
+ 8141 1098
= 364 12242
imp 12243 89
all 12244
imp 12245 89
imp 12246 89
imp 12241 12247
imp 12248 89
= 6595 8151
imp 12250 89
all 12251
imp 12252 89
+ 8156 798
= 364 12254
imp 12255 89
all 12256
imp 12257 89
imp 12258 89
imp 12253 12259
imp 12260 89
= 6474 8166
imp 12262 89
all 12263
imp 12264 89
+ 8171 739
= 364 12266
imp 12267 89
all 12268
imp 12269 89
imp 12270 89
imp 12265 12271
imp 12272 89
imp 12273 89
imp 12261 12274
imp 12275 89
imp 12276 89
imp 12249 12277
imp 12278 89
* 9003 127
s 12280
= 7 12281
imp 12282 89
all 12283
imp 12284 89
* 1 12281
+ 12286 5
= 364 12287
imp 12288 89
all 12289
imp 12290 89
imp 12291 89
imp 12285 12292
imp 12293 89
imp 699 12294
imp 6149 12295
all 12296
all 12297
= 9706 2789
imp 12299 89
all 12300
imp 12301 89
+ 2794 1733
= 512 12303
imp 12304 89
all 12305
imp 12306 89
imp 12307 89
imp 12302 12308
imp 12309 89
= 9148 2804
imp 12311 89
all 12312
imp 12313 89
+ 2809 861
= 512 12315
imp 12316 89
all 12317
imp 12318 89
imp 12319 89
imp 12314 12320
imp 12321 89
imp 12322 2833
imp 12323 89
imp 12324 89
imp 12310 12325
imp 12326 89
* 849 11539
s 12328
* 12329 17
s 12330
= 9706 12331
imp 12332 89
all 12333
imp 12334 89
* 1 12331
+ 12336 1733
= 112 12337
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
imp 12335 12342
imp 12343 89
+ 12328 51
s 12345
* 12346 17
s 12347
= 9148 12348
imp 12349 89
all 12350
imp 12351 89
* 1 12348
+ 12353 861
= 112 12354
imp 12355 89
all 12356
imp 12357 89
imp 12358 89
imp 12352 12359
imp 12360 89
+ 12328 848
s 12362
* 12363 17
s 12364
= 7 12365
imp 12366 89
all 12367
imp 12368 89
* 1 12365
+ 12370 5
= 112 12371
imp 12372 89
all 12373
imp 12374 89
imp 12375 89
imp 12369 12376
imp 12377 89
imp 12378 89
imp 12361 12379
imp 12380 89
imp 12381 89
imp 12344 12382
imp 12383 89
imp 12327 12384
imp 8189 12385
imp 12298 12386
* 849 6459
+ 12388 17
s 12389
* 12390 364
s 12391
= 7 12392
imp 12393 89
all 12394
imp 12395 89
* 1 12392
+ 12397 5
= 512 12398
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
imp 12396 12403
imp 12404 89
imp 748 12405
imp 6223 12406
all 12407
all 12408
= 9764 8280
imp 12410 89
all 12411
imp 12412 89
+ 8285 2050
= 519 12414
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
imp 12413 12419
imp 12420 89
imp 12421 8331
imp 12422 89
= 169 11804
imp 12424 89
all 12425
imp 12426 89
+ 11809 17
= 127 12428
imp 12429 89
all 12430
imp 12431 89
imp 12432 89
imp 12427 12433
imp 12434 89
= 7 11819
imp 12436 89
all 12437
imp 12438 89
+ 11824 5
= 127 12440
imp 12441 89
all 12442
imp 12443 89
imp 12444 89
imp 12439 12445
imp 12446 89
imp 12447 89
imp 12435 12448
imp 12449 89
imp 12450 89
imp 11802 12451
imp 12452 89
imp 12423 12453
imp 8276 12454
imp 12409 12455
all 12456
* 849 6572
+ 12458 17
s 12459
* 12460 512
s 12461
= 7 12462
imp 12463 89
all 12464
imp 12465 89
* 1 12462
+ 12467 5
= 519 12468
imp 12469 89
all 12470
imp 12471 89
imp 12472 89
imp 12466 12473
imp 12474 89
imp 807 12475
imp 6301 12476
all 12477
all 12478
= 665 11846
imp 12480 89
all 12481
imp 12482 89
+ 11851 112
= 364 12484
imp 12485 89
all 12486
imp 12487 89
imp 12488 89
imp 12483 12489
imp 12490 89
= 169 11863
imp 12492 89
all 12493
imp 12494 89
+ 11868 17
= 364 12496
imp 12497 89
all 12498
imp 12499 89
imp 12500 89
imp 12495 12501
imp 12502 89
imp 12503 11894
imp 12504 89
imp 12505 89
imp 12491 12506
imp 12507 89
imp 8443 12508
imp 8392 12509
imp 12479 12510
all 12511
all 12512
* 849 6771
+ 12514 17
s 12515
* 12516 519
s 12517
= 7 12518
imp 12519 89
all 12520
imp 12521 89
* 1 12518
+ 12523 5
= 690 12524
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
imp 12522 12529
imp 12530 89
imp 870 12531
imp 8504 12532
all 12533
all 12534
+ 6459 127
* 849 12536
s 12537
* 12538 364
s 12539
= 665 12540
imp 12541 89
all 12542
imp 12543 89
* 1 12540
+ 12545 112
= 512 12546
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
imp 12544 12551
imp 12552 89
+ 12537 51
s 12554
* 12555 364
s 12556
= 169 12557
imp 12558 89
all 12559
imp 12560 89
* 1 12557
+ 12562 17
= 512 12563
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
imp 12561 12568
imp 12569 89
+ 12537 848
s 12571
* 12572 364
s 12573
= 7 12574
imp 12575 89
all 12576
imp 12577 89
* 1 12574
+ 12579 5
= 512 12580
imp 12581 89
all 12582
imp 12583 89
imp 12584 89
imp 12578 12585
imp 12586 89
imp 12587 89
imp 12570 12588
imp 12589 89
imp 12590 89
imp 12553 12591
imp 12592 89
imp 935 12593
imp 6689 12594
imp 12535 12595
all 12596
all 12597
all 12598
* 849 6908
+ 12600 17
s 12601
* 12602 690
s 12603
= 7 12604
imp 12605 89
all 12606
imp 12607 89
* 1 12604
+ 12609 5
= 739 12610
imp 12611 89
all 12612
imp 12613 89
imp 12614 89
imp 12608 12615
imp 12616 89
imp 1107 12617
imp 854 12618
all 12619
all 12620
+ 6572 127
* 849 12622
s 12623
* 12624 512
s 12625
= 665 12626
imp 12627 89
all 12628
imp 12629 89
* 1 12626
+ 12631 112
= 519 12632
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
imp 12630 12637
imp 12638 89
+ 12623 51
s 12640
* 12641 512
s 12642
= 169 12643
imp 12644 89
all 12645
imp 12646 89
* 1 12643
+ 12648 17
= 519 12649
imp 12650 89
all 12651
imp 12652 89
imp 12653 89
imp 12647 12654
imp 12655 89
+ 12623 848
s 12657
* 12658 512
s 12659
= 7 12660
imp 12661 89
all 12662
imp 12663 89
* 1 12660
+ 12665 5
= 519 12666
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
imp 12664 12671
imp 12672 89
imp 12673 89
imp 12656 12674
imp 12675 89
imp 12676 89
imp 12639 12677
imp 12678 89
imp 1179 12679
imp 878 12680
imp 12621 12681
all 12682
all 12683
all 12684
all 12685
imp 7576 1124
imp 854 12687
all 12688
all 12689
imp 3038 1237
imp 878 12691
imp 12690 12692
all 12693
all 12694
all 12695
all 12696
all 12697
= 861 1117
imp 12699 89
all 12700
imp 12701 89
imp 12702 89
imp 1115 12703
imp 12704 89
imp 8558 12705
imp 854 12706
all 12707
all 12708
= 739 1190
imp 12710 89
all 12711
imp 12712 89
imp 12713 89
imp 1188 12714
imp 12715 89
= 739 1207
imp 12717 89
all 12718
imp 12719 89
imp 12720 89
imp 1205 12721
imp 12722 89
= 739 1224
imp 12724 89
all 12725
imp 12726 89
imp 12727 89
imp 1222 12728
imp 12729 89
imp 12730 89
imp 12723 12731
imp 12732 89
imp 12733 89
imp 12716 12734
imp 12735 89
imp 2476 12736
imp 878 12737
imp 12709 12738
all 12739
all 12740
all 12741
all 12742
all 12743
all 12744
* 168 2050
s 12746
= 7 12747
imp 12748 89
all 12749
imp 12750 89
* 1 12747
+ 12752 5
= 2528 12753
imp 12754 89
all 12755
imp 12756 89
imp 12757 89
imp 12751 12758
imp 12759 89
imp 12760 1124
imp 854 12761
all 12762
all 12763
imp 7137 1237
imp 878 12765
imp 12764 12766
all 12767
all 12768
all 12769
all 12770
all 12771
all 12772
all 12773
= 2535 1100
imp 12775 89
all 12776
imp 12777 89
imp 12778 89
imp 1097 12779
imp 12780 89
imp 12781 1124
imp 854 12782
all 12783
all 12784
= 2050 1136
imp 12786 89
all 12787
imp 12788 89
imp 12789 89
imp 1134 12790
imp 12791 89
= 2050 1151
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
imp 1149 12797
imp 12798 89
= 2050 1166
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
imp 1164 12804
imp 12805 89
imp 12806 89
imp 12799 12807
imp 12808 89
imp 12809 89
imp 12792 12810
imp 12811 89
imp 12812 1237
imp 878 12813
imp 12785 12814
all 12815
all 12816
all 12817
all 12818
all 12819
all 12820
all 12821
all 12822
spec 1249 127 3732
spec 12823 112 12824
spec 12774 5 12825
spec 12745 1 12826
spec 12698 563 12827
spec 12686 168 12828
spec 12599 17 12829
spec 12513 861 12830
spec 12457 739 12831
spec 12387 690 12832
mp 8990 12833 3732
mp 8072 12834 8133
mp 12279 12835 3732
mp 9346 12237 12836
intro 12837
= 6773 8394
imp 12839 89
all 12840
imp 12841 89
+ 8399 6771
= 690 12843
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
imp 12842 12848
imp 12849 89
= 9148 8409
imp 12851 89
all 12852
imp 12853 89
+ 8414 861
= 690 12855
imp 12856 89
all 12857
imp 12858 89
imp 12859 89
imp 12854 12860
imp 12861 89
= 6595 8424
imp 12863 89
all 12864
imp 12865 89
+ 8429 798
= 690 12867
imp 12868 89
all 12869
imp 12870 89
imp 12871 89
imp 12866 12872
imp 12873 89
imp 12874 89
imp 12862 12875
imp 12876 89
imp 12877 89
imp 12850 12878
imp 12879 89
imp 870 763
imp 8504 12881
all 12882
all 12883
= 6910 1268
imp 12885 89
all 12886
imp 12887 89
+ 1273 6908
= 739 12889
imp 12890 89
all 12891
imp 12892 89
imp 12893 89
imp 12888 12894
imp 12895 89
= 9206 1285
imp 12897 89
all 12898
imp 12899 89
+ 1290 1098
= 739 12901
imp 12902 89
all 12903
imp 12904 89
imp 12905 89
imp 12900 12906
imp 12907 89
imp 12908 1358
imp 12909 89
imp 12910 89
imp 12896 12911
imp 12912 89
* 1266 17
s 12914
= 6910 12915
imp 12916 89
all 12917
imp 12918 89
* 1 12915
+ 12920 6908
= 112 12921
imp 12922 89
all 12923
imp 12924 89
imp 12925 89
imp 12919 12926
imp 12927 89
* 1283 17
s 12929
= 9206 12930
imp 12931 89
all 12932
imp 12933 89
* 1 12930
+ 12935 1098
= 112 12936
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
imp 12934 12941
imp 12942 89
* 1300 17
s 12944
= 7 12945
imp 12946 89
all 12947
imp 12948 89
* 1 12945
+ 12950 5
= 112 12951
imp 12952 89
all 12953
imp 12954 89
imp 12955 89
imp 12949 12956
imp 12957 89
imp 12958 89
imp 12943 12959
imp 12960 89
imp 12961 89
imp 12928 12962
imp 12963 89
imp 12913 12964
imp 11751 12965
imp 12884 12966
= 169 12388
imp 12968 89
all 12969
imp 12970 89
imp 1107 2396
imp 12971 12972
all 12973
all 12974
* 10871 739
s 12976
= 9123 12977
imp 12978 89
all 12979
imp 12980 89
* 1 12977
+ 12982 9121
= 798 12983
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
imp 12981 12988
imp 12989 89
* 10888 739
s 12991
= 169 12992
imp 12993 89
all 12994
imp 12995 89
* 1 12992
+ 12997 17
= 798 12998
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
imp 12996 13003
imp 13004 89
* 10905 739
s 13006
= 7 13007
imp 13008 89
all 13009
imp 13010 89
* 1 13007
+ 13012 5
= 798 13013
imp 13014 89
all 13015
imp 13016 89
imp 13017 89
imp 13011 13018
imp 13019 89
imp 13020 89
imp 13005 13021
imp 13022 89
imp 13023 89
imp 12990 13024
imp 13025 89
= 169 10985
imp 13027 89
all 13028
imp 13029 89
+ 10990 17
= 127 13031
imp 13032 89
all 13033
imp 13034 89
imp 13035 89
imp 13030 13036
imp 13037 89
= 7 11000
imp 13039 89
all 13040
imp 13041 89
+ 11005 5
= 127 13043
imp 13044 89
all 13045
imp 13046 89
imp 13047 89
imp 13042 13048
imp 13049 89
imp 13050 89
imp 13038 13051
imp 13052 89
imp 13053 89
imp 10983 13054
imp 13055 89
imp 13026 13056
imp 10934 13057
imp 12975 13058
all 13059
= 169 12458
imp 13061 89
all 13062
imp 13063 89
imp 7576 528
imp 13064 13065
all 13066
all 13067
* 11025 798
s 13069
= 665 13070
imp 13071 89
all 13072
imp 13073 89
* 1 13070
+ 13075 112
= 861 13076
imp 13077 89
all 13078
imp 13079 89
imp 13080 89
imp 13074 13081
imp 13082 89
* 11042 798
s 13084
= 169 13085
imp 13086 89
all 13087
imp 13088 89
* 1 13085
+ 13090 17
= 861 13091
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
imp 13089 13096
imp 13097 89
* 11059 798
s 13099
= 7 13100
imp 13101 89
all 13102
imp 13103 89
* 1 13100
+ 13105 5
= 861 13106
imp 13107 89
all 13108
imp 13109 89
imp 13110 89
imp 13104 13111
imp 13112 89
imp 13113 89
imp 13098 13114
imp 13115 89
imp 13116 89
imp 13083 13117
imp 13118 89
= 665 11027
imp 13120 89
all 13121
imp 13122 89
+ 11032 112
= 364 13124
imp 13125 89
all 13126
imp 13127 89
imp 13128 89
imp 13123 13129
imp 13130 89
= 169 11044
imp 13132 89
all 13133
imp 13134 89
+ 11049 17
= 364 13136
imp 13137 89
all 13138
imp 13139 89
imp 13140 89
imp 13135 13141
imp 13142 89
imp 13143 11075
imp 13144 89
imp 13145 89
imp 13131 13146
imp 13147 89
imp 13119 13148
imp 10938 13149
imp 13068 13150
all 13151
all 13152
= 169 12514
imp 13154 89
all 13155
imp 13156 89
imp 8558 699
imp 13157 13158
all 13159
all 13160
imp 2476 2838
imp 6973 13162
imp 13161 13163
all 13164
all 13165
all 13166
imp 12760 748
imp 854 13168
all 13169
all 13170
imp 7137 986
imp 878 13172
imp 13171 13173
all 13174
all 13175
all 13176
all 13177
* 168 2528
s 13179
= 7 13180
imp 13181 89
all 13182
imp 13183 89
* 1 13180
+ 13185 5
= 2535 13186
imp 13187 89
all 13188
imp 13189 89
imp 13190 89
imp 13184 13191
imp 13192 89
imp 13193 8531
imp 854 13194
all 13195
all 13196
imp 7376 4438
imp 878 13198
imp 13197 13199
all 13200
all 13201
all 13202
all 13203
all 13204
* 168 2535
s 13206
= 7 13207
imp 13208 89
all 13209
imp 13210 89
* 1 13207
+ 13212 5
= 7195 13213
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
imp 13211 13218
imp 13219 89
imp 13220 748
imp 854 13221
all 13222
all 13223
imp 7631 986
imp 878 13225
imp 13224 13226
all 13227
all 13228
all 13229
all 13230
all 13231
all 13232
= 7434 863
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
imp 860 13238
imp 13239 89
imp 13240 748
imp 854 13241
all 13242
all 13243
= 2535 888
imp 13245 89
all 13246
imp 13247 89
imp 13248 89
imp 886 13249
imp 13250 89
= 2535 905
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
imp 903 13256
imp 13257 89
= 2535 922
imp 13259 89
all 13260
imp 13261 89
imp 13262 89
imp 920 13263
imp 13264 89
imp 13265 89
imp 13258 13266
imp 13267 89
imp 13268 89
imp 13251 13269
imp 13270 89
imp 13271 986
imp 878 13272
imp 13244 13273
all 13274
all 13275
all 13276
all 13277
all 13278
all 13279
all 13280
spec 997 519 3732
spec 13281 512 13282
spec 13233 5 13283
spec 13205 1 13284
spec 13178 563 13285
spec 13167 364 13286
spec 13153 6572 13287
spec 13060 798 13288
spec 12967 739 13289
mp 6304 13290 3732
spec 92 563 3732
mp 8392 13291 13292
mp 12880 13293 3732
mp 9288 12838 13294
intro 13295
imp 2356 12295
all 13297
all 13298
= 562 6572
imp 13300 89
all 13301
imp 13302 89
imp 13303 7311
all 13304
all 13305
all 13306
all 13307
+ 6572 364
= 562 13309
imp 13310 89
all 13311
imp 13312 89
imp 13313 2367
all 13314
all 13315
all 13316
all 13317
imp 2662 13318
imp 13308 13319
imp 13299 13320
imp 12884 13321
imp 2383 12972
all 13323
all 13324
imp 748 2417
imp 2356 13326
all 13327
all 13328
imp 2425 7550
all 13330
all 13331
all 13332
all 13333
imp 878 3211
all 13335
all 13336
all 13337
all 13338
imp 13339 2758
imp 13334 13340
imp 13329 13341
imp 13325 13342
all 13343
= 519 2389
imp 13345 89
all 13346
imp 13347 89
imp 13348 89
imp 2387 13349
imp 13350 89
imp 7576 13351
imp 2383 13352
all 13353
all 13354
= 519 2410
imp 13356 89
all 13357
imp 13358 89
imp 13359 89
imp 2408 13360
imp 13361 89
imp 807 13362
imp 2356 13363
all 13364
all 13365
imp 2425 7805
all 13367
all 13368
all 13369
all 13370
imp 878 2651
all 13372
all 13373
all 13374
all 13375
= 739 2675
imp 13377 89
all 13378
imp 13379 89
imp 13380 89
imp 2673 13381
imp 13382 89
= 739 2690
imp 13384 89
all 13385
imp 13386 89
imp 13387 89
imp 2688 13388
imp 13389 89
= 739 2705
imp 13391 89
all 13392
imp 13393 89
imp 13394 89
imp 2703 13395
imp 13396 89
imp 13397 89
imp 13390 13398
imp 13399 89
imp 13400 89
imp 13383 13401
imp 13402 89
= 861 2175
imp 13404 89
all 13405
imp 13406 89
imp 13407 89
imp 2174 13408
imp 13409 89
= 861 2187
imp 13411 89
all 13412
imp 13413 89
imp 13414 89
imp 2186 13415
imp 13416 89
= 861 2199
imp 13418 89
all 13419
imp 13420 89
imp 13421 89
imp 2198 13422
imp 13423 89
imp 13424 89
imp 13417 13425
imp 13426 89
imp 13427 89
imp 13410 13428
imp 13429 89
imp 13430 89
imp 1667 13431
imp 13432 89
imp 13433 89
all 13434
imp 13435 89
imp 1660 13436
imp 1663 13437
all 13438
= 1733 2231
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
imp 2230 13444
imp 13445 89
= 1733 2243
imp 13447 89
all 13448
imp 13449 89
imp 13450 89
imp 2242 13451
imp 13452 89
= 1733 2255
imp 13454 89
all 13455
imp 13456 89
imp 13457 89
imp 2254 13458
imp 13459 89
imp 13460 89
imp 13453 13461
imp 13462 89
imp 13463 89
imp 13446 13464
imp 13465 89
imp 13466 89
imp 1724 13467
imp 13468 89
imp 13469 89
all 13470
imp 13471 89
= 1733 2279
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
imp 2278 13477
imp 13478 89
= 1733 2291
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
imp 2290 13484
imp 13485 89
= 1733 2303
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
imp 2302 13491
imp 13492 89
imp 13493 89
imp 13486 13494
imp 13495 89
imp 13496 89
imp 13479 13497
imp 13498 89
imp 13499 89
imp 1724 13500
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
imp 13472 13506
imp 13507 89
imp 13508 89
all 13509
imp 13510 89
imp 1663 13511
imp 1720 13512
all 13513
all 13514
imp 13515 89
imp 13439 13516
imp 13517 89
imp 13518 89
imp 1662 13519
imp 13520 89
imp 13403 13521
imp 2667 13522
all 13523
all 13524
all 13525
all 13526
imp 13376 13527
imp 13371 13528
imp 13366 13529
imp 13355 13530
all 13531
all 13532
imp 8558 2396
imp 2383 13534
all 13535
all 13536
imp 870 2417
imp 2356 13538
all 13539
all 13540
* 880 2528
s 13542
= 665 13543
imp 13544 89
all 13545
imp 13546 89
* 1 13543
+ 13548 112
= 2535 13549
imp 13550 89
all 13551
imp 13552 89
imp 13553 89
imp 13547 13554
imp 13555 89
* 897 2528
s 13557
= 169 13558
imp 13559 89
all 13560
imp 13561 89
* 1 13558
+ 13563 17
= 2535 13564
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
imp 13562 13569
imp 13570 89
* 914 2528
s 13572
= 7 13573
imp 13574 89
all 13575
imp 13576 89
* 1 13573
+ 13578 5
= 2535 13579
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
= 169 7429
imp 13593 89
all 13594
imp 13595 89
+ 7435 17
= 7434 13597
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
imp 13596 13602
imp 13603 89
= 1680 7445
imp 13605 89
all 13606
imp 13607 89
+ 7450 51
= 7434 13609
imp 13610 89
all 13611
imp 13612 89
imp 13613 89
imp 13608 13614
imp 13615 89
= 665 7460
imp 13617 89
all 13618
imp 13619 89
+ 7465 112
= 7434 13621
imp 13622 89
all 13623
imp 13624 89
imp 13625 89
imp 13620 13626
imp 13627 89
imp 13628 89
imp 13616 13629
imp 13630 89
imp 13631 89
imp 13604 13632
imp 13633 89
imp 13634 89
imp 1667 13635
imp 13636 89
imp 13637 89
all 13638
imp 13639 89
imp 1660 13640
imp 1663 13641
all 13642
* 1397 7689
s 13644
= 1726 13645
imp 13646 89
all 13647
imp 13648 89
* 1 13645
+ 13650 519
= 7892 13651
imp 13652 89
all 13653
imp 13654 89
imp 13655 89
imp 13649 13656
imp 13657 89
* 1414 7689
s 13659
= 665 13660
imp 13661 89
all 13662
imp 13663 89
* 1 13660
+ 13665 112
= 7892 13666
imp 13667 89
all 13668
imp 13669 89
imp 13670 89
imp 13664 13671
imp 13672 89
* 1431 7689
s 13674
= 169 13675
imp 13676 89
all 13677
imp 13678 89
* 1 13675
+ 13680 17
= 7892 13681
imp 13682 89
all 13683
imp 13684 89
imp 13685 89
imp 13679 13686
imp 13687 89
imp 13688 89
imp 13673 13689
imp 13690 89
imp 13691 89
imp 13658 13692
imp 13693 89
imp 13694 89
imp 1724 13695
imp 13696 89
imp 13697 89
all 13698
imp 13699 89
= 562 13645
imp 13701 89
all 13702
imp 13703 89
+ 13650 127
= 7892 13705
imp 13706 89
all 13707
imp 13708 89
imp 13709 89
imp 13704 13710
imp 13711 89
= 169 13660
imp 13713 89
all 13714
imp 13715 89
+ 13665 17
= 7892 13717
imp 13718 89
all 13719
imp 13720 89
imp 13721 89
imp 13716 13722
imp 13723 89
= 1019 13675
imp 13725 89
all 13726
imp 13727 89
+ 13680 364
= 7892 13729
imp 13730 89
all 13731
imp 13732 89
imp 13733 89
imp 13728 13734
imp 13735 89
imp 13736 89
imp 13724 13737
imp 13738 89
imp 13739 89
imp 13712 13740
imp 13741 89
imp 13742 89
imp 1724 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
imp 13700 13749
imp 13750 89
imp 13751 89
all 13752
imp 13753 89
imp 1663 13754
imp 1720 13755
all 13756
all 13757
imp 13758 89
imp 13643 13759
imp 13760 89
imp 13761 89
imp 1662 13762
imp 13763 89
imp 13592 13764
imp 2425 13765
all 13766
all 13767
all 13768
all 13769
imp 878 7311
all 13771
all 13772
all 13773
all 13774
imp 13775 2758
imp 13770 13776
imp 13541 13777
imp 13537 13778
all 13779
all 13780
all 13781
imp 12760 2396
imp 2383 13783
all 13784
all 13785
= 1098 692
imp 13787 89
all 13788
imp 13789 89
imp 13790 89
imp 689 13791
imp 13792 89
imp 13793 2417
imp 2356 13794
all 13795
all 13796
* 880 2535
s 13798
= 665 13799
imp 13800 89
all 13801
imp 13802 89
* 1 13799
+ 13804 112
= 7195 13805
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
imp 13803 13810
imp 13811 89
* 897 2535
s 13813
= 169 13814
imp 13815 89
all 13816
imp 13817 89
* 1 13814
+ 13819 17
= 7195 13820
imp 13821 89
all 13822
imp 13823 89
imp 13824 89
imp 13818 13825
imp 13826 89
* 914 2535
s 13828
= 7 13829
imp 13830 89
all 13831
imp 13832 89
* 1 13829
+ 13834 5
= 7195 13835
imp 13836 89
all 13837
imp 13838 89
imp 13839 89
imp 13833 13840
imp 13841 89
imp 13842 89
imp 13827 13843
imp 13844 89
imp 13845 89
imp 13812 13846
imp 13847 89
= 169 7684
imp 13849 89
all 13850
imp 13851 89
+ 7690 17
= 7689 13853
imp 13854 89
all 13855
imp 13856 89
imp 13857 89
imp 13852 13858
imp 13859 89
= 1680 7700
imp 13861 89
all 13862
imp 13863 89
+ 7705 51
= 7689 13865
imp 13866 89
all 13867
imp 13868 89
imp 13869 89
imp 13864 13870
imp 13871 89
= 665 7715
imp 13873 89
all 13874
imp 13875 89
+ 7720 112
= 7689 13877
imp 13878 89
all 13879
imp 13880 89
imp 13881 89
imp 13876 13882
imp 13883 89
imp 13884 89
imp 13872 13885
imp 13886 89
imp 13887 89
imp 13860 13888
imp 13889 89
imp 13890 89
imp 1667 13891
imp 13892 89
imp 13893 89
all 13894
imp 13895 89
imp 1660 13896
imp 1663 13897
all 13898
* 1397 7892
s 13900
= 1726 13901
imp 13902 89
all 13903
imp 13904 89
v n21
* 1 13901
+ 13907 519
= 13906 13908
imp 13909 89
all 13910
imp 13911 89
imp 13912 89
imp 13905 13913
imp 13914 89
* 1414 7892
s 13916
= 665 13917
imp 13918 89
all 13919
imp 13920 89
* 1 13917
+ 13922 112
= 13906 13923
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
imp 13921 13928
imp 13929 89
* 1431 7892
s 13931
= 169 13932
imp 13933 89
all 13934
imp 13935 89
* 1 13932
+ 13937 17
= 13906 13938
imp 13939 89
all 13940
imp 13941 89
imp 13942 89
imp 13936 13943
imp 13944 89
imp 13945 89
imp 13930 13946
imp 13947 89
imp 13948 89
imp 13915 13949
imp 13950 89
imp 13951 89
imp 1724 13952
imp 13953 89
imp 13954 89
all 13955
imp 13956 89
= 562 13901
imp 13958 89
all 13959
imp 13960 89
+ 13907 127
= 13906 13962
imp 13963 89
all 13964
imp 13965 89
imp 13966 89
imp 13961 13967
imp 13968 89
= 169 13917
imp 13970 89
all 13971
imp 13972 89
+ 13922 17
= 13906 13974
imp 13975 89
all 13976
imp 13977 89
imp 13978 89
imp 13973 13979
imp 13980 89
= 1019 13932
imp 13982 89
all 13983
imp 13984 89
+ 13937 364
= 13906 13986
imp 13987 89
all 13988
imp 13989 89
imp 13990 89
imp 13985 13991
imp 13992 89
imp 13993 89
imp 13981 13994
imp 13995 89
imp 13996 89
imp 13969 13997
imp 13998 89
imp 13999 89
imp 1724 14000
imp 14001 89
imp 14002 89
all 14003
imp 14004 89
imp 14005 89
imp 13957 14006
imp 14007 89
imp 14008 89
all 14009
imp 14010 89
imp 1663 14011
imp 1720 14012
all 14013
all 14014
imp 14015 89
imp 13899 14016
imp 14017 89
imp 14018 89
imp 1662 14019
imp 14020 89
imp 13848 14021
imp 2425 14022
all 14023
all 14024
all 14025
all 14026
= 2535 1991
imp 14028 89
all 14029
imp 14030 89
imp 14031 89
imp 1989 14032
imp 14033 89
= 2535 2006
imp 14035 89
all 14036
imp 14037 89
imp 14038 89
imp 2004 14039
imp 14040 89
= 2535 2021
imp 14042 89
all 14043
imp 14044 89
imp 14045 89
imp 2019 14046
imp 14047 89
imp 14048 89
imp 14041 14049
imp 14050 89
imp 14051 89
imp 14034 14052
imp 14053 89
imp 14054 89
imp 1667 14055
imp 14056 89
imp 14057 89
all 14058
imp 14059 89
imp 1660 14060
imp 1663 14061
all 14062
= 7434 2052
imp 14064 89
all 14065
imp 14066 89
imp 14067 89
imp 2049 14068
imp 14069 89
= 7434 2067
imp 14071 89
all 14072
imp 14073 89
imp 14074 89
imp 2065 14075
imp 14076 89
= 7434 2082
imp 14078 89
all 14079
imp 14080 89
imp 14081 89
imp 2080 14082
imp 14083 89
imp 14084 89
imp 14077 14085
imp 14086 89
imp 14087 89
imp 14070 14088
imp 14089 89
imp 14090 89
imp 1724 14091
imp 14092 89
imp 14093 89
all 14094
imp 14095 89
= 7434 2106
imp 14097 89
all 14098
imp 14099 89
imp 14100 89
imp 2105 14101
imp 14102 89
= 7434 2118
imp 14104 89
all 14105
imp 14106 89
imp 14107 89
imp 2117 14108
imp 14109 89
= 7434 2130
imp 14111 89
all 14112
imp 14113 89
imp 14114 89
imp 2129 14115
imp 14116 89
imp 14117 89
imp 14110 14118
imp 14119 89
imp 14120 89
imp 14103 14121
imp 14122 89
imp 14123 89
imp 1724 14124
imp 14125 89
imp 14126 89
all 14127
imp 14128 89
imp 14129 89
imp 14096 14130
imp 14131 89
imp 14132 89
all 14133
imp 14134 89
imp 1663 14135
imp 1720 14136
all 14137
all 14138
imp 14139 89
imp 14063 14140
imp 14141 89
imp 14142 89
imp 1662 14143
imp 14144 89
imp 12812 14145
imp 878 14146
all 14147
all 14148
all 14149
all 14150
imp 14151 2758
imp 14027 14152
imp 13797 14153
imp 13786 14154
all 14155
all 14156
all 14157
all 14158
imp 13193 2396
imp 2383 14160
all 14161
all 14162
* 880 7195
s 14164
= 665 14165
imp 14166 89
all 14167
imp 14168 89
* 1 14165
+ 14170 112
= 7434 14171
imp 14172 89
all 14173
imp 14174 89
imp 14175 89
imp 14169 14176
imp 14177 89
* 897 7195
s 14179
= 169 14180
imp 14181 89
all 14182
imp 14183 89
* 1 14180
+ 14185 17
= 7434 14186
imp 14187 89
all 14188
imp 14189 89
imp 14190 89
imp 14184 14191
imp 14192 89
* 914 7195
s 14194
= 7 14195
imp 14196 89
all 14197
imp 14198 89
* 1 14195
+ 14200 5
= 7434 14201
imp 14202 89
all 14203
imp 14204 89
imp 14205 89
imp 14199 14206
imp 14207 89
imp 14208 89
imp 14193 14209
imp 14210 89
imp 14211 89
imp 14178 14212
imp 14213 89
= 169 13645
imp 14215 89
all 14216
imp 14217 89
+ 13650 17
= 7892 14219
imp 14220 89
all 14221
imp 14222 89
imp 14223 89
imp 14218 14224
imp 14225 89
= 1680 13660
imp 14227 89
all 14228
imp 14229 89
+ 13665 51
= 7892 14231
imp 14232 89
all 14233
imp 14234 89
imp 14235 89
imp 14230 14236
imp 14237 89
= 665 13675
imp 14239 89
all 14240
imp 14241 89
+ 13680 112
= 7892 14243
imp 14244 89
all 14245
imp 14246 89
imp 14247 89
imp 14242 14248
imp 14249 89
imp 14250 89
imp 14238 14251
imp 14252 89
imp 14253 89
imp 14226 14254
imp 14255 89
imp 14256 89
imp 1667 14257
imp 14258 89
imp 14259 89
all 14260
imp 14261 89
imp 1660 14262
imp 1663 14263
all 14264
* 1397 13906
s 14266
= 1726 14267
imp 14268 89
all 14269
imp 14270 89
v n22
* 1 14267
+ 14273 519
= 14272 14274
imp 14275 89
all 14276
imp 14277 89
imp 14278 89
imp 14271 14279
imp 14280 89
* 1414 13906
s 14282
= 665 14283
imp 14284 89
all 14285
imp 14286 89
* 1 14283
+ 14288 112
= 14272 14289
imp 14290 89
all 14291
imp 14292 89
imp 14293 89
imp 14287 14294
imp 14295 89
* 1431 13906
s 14297
= 169 14298
imp 14299 89
all 14300
imp 14301 89
* 1 14298
+ 14303 17
= 14272 14304
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
imp 14302 14309
imp 14310 89
imp 14311 89
imp 14296 14312
imp 14313 89
imp 14314 89
imp 14281 14315
imp 14316 89
imp 14317 89
imp 1724 14318
imp 14319 89
imp 14320 89
all 14321
imp 14322 89
= 562 14267
imp 14324 89
all 14325
imp 14326 89
+ 14273 127
= 14272 14328
imp 14329 89
all 14330
imp 14331 89
imp 14332 89
imp 14327 14333
imp 14334 89
= 169 14283
imp 14336 89
all 14337
imp 14338 89
+ 14288 17
= 14272 14340
imp 14341 89
all 14342
imp 14343 89
imp 14344 89
imp 14339 14345
imp 14346 89
= 1019 14298
imp 14348 89
all 14349
imp 14350 89
+ 14303 364
= 14272 14352
imp 14353 89
all 14354
imp 14355 89
imp 14356 89
imp 14351 14357
imp 14358 89
imp 14359 89
imp 14347 14360
imp 14361 89
imp 14362 89
imp 14335 14363
imp 14364 89
imp 14365 89
imp 1724 14366
imp 14367 89
imp 14368 89
all 14369
imp 14370 89
imp 14371 89
imp 14323 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
imp 1663 14377
imp 1720 14378
all 14379
all 14380
imp 14381 89
imp 14265 14382
imp 14383 89
imp 14384 89
imp 1662 14385
imp 14386 89
imp 14214 14387
imp 2425 14388
all 14389
all 14390
all 14391
all 14392
imp 14393 2759
imp 2421 14394
imp 14163 14395
all 14396
all 14397
all 14398
all 14399
all 14400
= 7195 800
imp 14402 89
all 14403
imp 14404 89
imp 14405 89
imp 797 14406
imp 14407 89
imp 14408 2396
imp 2383 14409
all 14410
all 14411
= 7689 2433
imp 14413 89
all 14414
imp 14415 89
imp 14416 89
imp 2431 14417
imp 14418 89
= 7689 2448
imp 14420 89
all 14421
imp 14422 89
imp 14423 89
imp 2446 14424
imp 14425 89
= 7689 2463
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
imp 2461 14431
imp 14432 89
imp 14433 89
imp 14426 14434
imp 14435 89
imp 14436 89
imp 14419 14437
imp 14438 89
= 13906 2481
imp 14440 89
all 14441
imp 14442 89
imp 14443 89
imp 2480 14444
imp 14445 89
= 13906 2493
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
imp 2492 14451
imp 14452 89
= 13906 2505
imp 14454 89
all 14455
imp 14456 89
imp 14457 89
imp 2504 14458
imp 14459 89
imp 14460 89
imp 14453 14461
imp 14462 89
imp 14463 89
imp 14446 14464
imp 14465 89
imp 14466 89
imp 1667 14467
imp 14468 89
imp 14469 89
all 14470
imp 14471 89
imp 1660 14472
imp 1663 14473
all 14474
v n23
= 14476 2537
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
imp 2534 14481
imp 14482 89
= 14476 2552
imp 14484 89
all 14485
imp 14486 89
imp 14487 89
imp 2550 14488
imp 14489 89
= 14476 2567
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
imp 2565 14495
imp 14496 89
imp 14497 89
imp 14490 14498
imp 14499 89
imp 14500 89
imp 14483 14501
imp 14502 89
imp 14503 89
imp 1724 14504
imp 14505 89
imp 14506 89
all 14507
imp 14508 89
= 14476 2591
imp 14510 89
all 14511
imp 14512 89
imp 14513 89
imp 2590 14514
imp 14515 89
= 14476 2603
imp 14517 89
all 14518
imp 14519 89
imp 14520 89
imp 2602 14521
imp 14522 89
= 14476 2615
imp 14524 89
all 14525
imp 14526 89
imp 14527 89
imp 2614 14528
imp 14529 89
imp 14530 89
imp 14523 14531
imp 14532 89
imp 14533 89
imp 14516 14534
imp 14535 89
imp 14536 89
imp 1724 14537
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
imp 14542 89
imp 14509 14543
imp 14544 89
imp 14545 89
all 14546
imp 14547 89
imp 1663 14548
imp 1720 14549
all 14550
all 14551
imp 14552 89
imp 14475 14553
imp 14554 89
imp 14555 89
imp 1662 14556
imp 14557 89
imp 14439 14558
imp 2425 14559
all 14560
all 14561
all 14562
all 14563
imp 14564 2759
imp 2421 14565
imp 14412 14566
all 14567
all 14568
all 14569
all 14570
all 14571
all 14572
spec 2769 519 3732
spec 14573 512 14574
spec 14401 127 14575
spec 14159 112 14576
spec 13782 5 14577
spec 13533 1 14578
spec 13344 563 14579
spec 13322 168 14580
mp 6304 14581 3732
mp 8990 14582 3732
mp 6978 14583 3732
mp 6694 14584 3732
mp 9246 13296 14585
intro 14586
mp 8990 3732 3732
intro 14588
intro 14589
mp 8992 3732 14590
intro 14591
dne 14592
mp 8990 14587 14593
intro 14594
mp 6304 3732 3732
intro 14596
intro 14597
mp 8992 3732 14598
intro 14599
dne 14600
mp 6304 14595 14601
intro 14602
mp 8993 14603 3732
mp 9236 3732 14604
intro 14605
gen 14606
mp 8995 3732 14607
intro 14608
dne 14609
mp 9178 3732 14610
intro 14611
gen 14612
mp 8998 9120 14613
intro 14614
dne 14615
intro 14616
mp 8822 3732 3732
intro 14618
intro 14619
mp 8824 3732 14620
intro 14621
dne 14622
mp 8822 14617 14623
intro 14624
mp 8824 3732 8678
intro 14626
dne 14627
mp 3221 14625 14628
intro 14629
mp 8825 14630 3732
mp 8969 3732 14631
intro 14632
gen 14633
mp 8827 3732 14634
intro 14635
dne 14636
mp 8915 3732 14637
intro 14638
gen 14639
mp 8830 3732 14640
intro 14641
dne 14642
mp 8874 3732 14643
intro 14644
gen 14645
mp 8833 3732 14646
intro 14647
dne 14648
intro 14649
mp 3613 3732 3732
intro 14651
intro 14652
mp 3615 3732 14653
intro 14654
dne 14655
mp 3613 14650 14656
intro 14657
mp 3615 3732 8678
intro 14659
dne 14660
mp 3221 14658 14661
intro 14662
mp 3616 14663 3732
mp 8793 3732 14664
intro 14665
gen 14666
mp 3618 3732 14667
intro 14668
dne 14669
mp 8764 3732 14670
intro 14671
gen 14672
mp 3621 3732 14673
intro 14674
dne 14675
mp 8735 3732 14676
intro 14677
gen 14678
mp 3624 3732 14679
intro 14680
dne 14681
intro 14682
intro 14683
gen 14684
gen 14685
gen 14686
gen 14687
mp 3674 3732 14688
= 5 168
= 17 222
= 112 561
imp 4220 14692
= 364 0
= 1265 4702
imp 14695 89
all 14696
imp 14697 89
+ 4707 512
= 364 14699
imp 14700 89
all 14701
imp 14702 89
imp 14703 89
imp 14698 14704
imp 14705 89
imp 14706 89
imp 4700 14707
imp 14708 89
imp 14709 89
imp 4685 14710
imp 14711 89
imp 14712 89
imp 423 14713
imp 14714 89
imp 14715 89
all 14716
imp 14717 89
imp 14694 14718
imp 4223 14719
all 14720
= 512 193
imp 1395 4783
imp 14723 89
imp 14724 89
all 14725
imp 14726 89
= 6428 4763
imp 14728 89
all 14729
imp 14730 89
+ 4768 690
= 519 14732
imp 14733 89
all 14734
imp 14735 89
imp 14736 89
imp 14731 14737
imp 14738 89
imp 14739 89
imp 4812 14740
imp 14741 89
imp 14742 89
imp 4800 14743
imp 14744 89
imp 14745 89
imp 1395 14746
imp 14747 89
imp 14748 89
all 14749
imp 14750 89
imp 14751 89
imp 14727 14752
imp 14753 89
imp 14754 89
all 14755
imp 14756 89
imp 14722 14757
imp 4289 14758
all 14759
all 14760
imp 14761 89
imp 14721 14762
imp 14763 89
imp 14764 89
imp 14693 14765
= 7 6
imp 14767 89
all 14768
imp 14769 89
= 169 168
imp 14771 89
all 14772
imp 14773 89
* 849 17
s 14775
* 14776 112
s 14777
= 216 14778
imp 14779 89
all 14780
imp 14781 89
* 1 14778
+ 14783 0
= 127 14784
imp 14785 89
all 14786
imp 14787 89
imp 14788 89
imp 14782 14789
imp 14790 89
+ 14775 51
s 14792
* 14793 112
s 14794
= 1265 14795
imp 14796 89
all 14797
imp 14798 89
* 1 14795
+ 14800 512
= 127 14801
imp 14802 89
all 14803
imp 14804 89
imp 14805 89
imp 14799 14806
imp 14807 89
+ 14775 848
s 14809
* 14810 112
s 14811
= 7 14812
imp 14813 89
all 14814
imp 14815 89
* 1 14812
+ 14817 5
= 127 14818
imp 14819 89
all 14820
imp 14821 89
imp 14822 89
imp 14816 14823
imp 14824 89
imp 14825 89
imp 14808 14826
imp 14827 89
imp 14828 89
imp 14791 14829
imp 14830 89
= 1 563
imp 4220 14832
= 512 0
= 7 127
imp 14835 89
all 14836
imp 14837 89
imp 14838 4960
imp 14839 89
imp 14840 89
all 14841
imp 14842 89
imp 14834 14843
imp 4223 14844
all 14845
= 519 193
imp 1667 4983
imp 14848 89
imp 14849 89
all 14850
imp 14851 89
imp 1667 5019
imp 14853 89
imp 14854 89
all 14855
imp 14856 89
imp 14857 89
imp 14852 14858
imp 14859 89
imp 14860 89
all 14861
imp 14862 89
imp 14847 14863
imp 4289 14864
all 14865
all 14866
imp 14867 89
imp 14846 14868
imp 14869 89
imp 14870 89
imp 14833 14871
imp 14872 89
imp 14831 14873
imp 14774 14874
= 216 8136
imp 14876 89
all 14877
imp 14878 89
+ 8141 0
= 364 14880
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
imp 14879 14885
imp 14886 89
= 169 8151
imp 14888 89
all 14889
imp 14890 89
+ 8156 17
= 364 14892
imp 14893 89
all 14894
imp 14895 89
imp 14896 89
imp 14891 14897
imp 14898 89
= 7 8166
imp 14900 89
all 14901
imp 14902 89
+ 8171 5
= 364 14904
imp 14905 89
all 14906
imp 14907 89
imp 14908 89
imp 14903 14909
imp 14910 89
imp 14911 89
imp 14899 14912
imp 14913 89
imp 14914 89
imp 14887 14915
imp 14916 89
imp 1395 5148
imp 14918 89
imp 14919 89
all 14920
imp 14921 89
imp 1660 14922
imp 4223 14923
all 14924
= 7 519
imp 14926 89
all 14927
imp 14928 89
= 216 1591
imp 14930 89
all 14931
imp 14932 89
+ 1596 0
= 739 14934
imp 14935 89
all 14936
imp 14937 89
imp 14938 89
imp 14933 14939
imp 14940 89
imp 14941 1638
imp 14942 89
imp 14943 89
imp 14929 14944
imp 14945 89
imp 14946 89
all 14947
imp 14948 89
imp 14929 5207
imp 14950 89
imp 14951 89
all 14952
imp 14953 89
imp 14954 89
imp 14949 14955
imp 14956 89
imp 14957 89
all 14958
imp 14959 89
imp 1663 14960
imp 4289 14961
all 14962
all 14963
imp 14964 89
imp 14925 14965
imp 14966 89
imp 14967 89
imp 4917 14968
imp 14969 89
imp 14917 14970
imp 8072 14971
all 14972
imp 8189 3565
all 14974
all 14975
spec 3220 1 3732
spec 14976 0 14977
spec 14973 127 14978
spec 14875 112 14979
spec 92 193 3732
mp 14770 14980 14981
mp 3308 14982 3732
mp 14693 3732 3732
intro 14984
intro 14985
mp 14766 14983 14986
intro 14987
dne 14988
refl 0
law 14990
mp 4220 14989 14991
intro 14992
mp 3308 3732 3732
intro 14994
intro 14995
mp 3310 3732 14996
intro 14997
dne 14998
mp 3308 14993 14999
intro 15000
mp 3310 3732 8678
intro 15002
dne 15003
mp 3221 15001 15004
intro 15005
mp 3311 15006 3732
mp 14692 3732 15007
intro 15008
gen 15009
mp 3313 3732 15010
intro 15011
dne 15012
mp 14691 3732 15013
intro 15014
gen 15015
mp 3316 3732 15016
intro 15017
dne 15018
mp 14690 3732 15019
intro 15020
gen 15021
mp 3319 3732 15022
intro 15023
dne 15024
intro 15025
gen 15026
gen 15027
mp 3323 3732 15028
imp 3390 3533
imp 15030 89
imp 15031 89
imp 3236 15032
imp 15033 89
imp 15034 89
imp 3221 15035
imp 15036 89
imp 15037 89
all 15038
imp 15039 89
imp 15040 89
all 15041
imp 15042 89
imp 15043 89
all 15044
imp 15045 89
imp 3390 6009
imp 15047 89
imp 15048 89
imp 3508 15049
imp 15050 89
imp 15051 89
imp 3221 15052
imp 15053 89
imp 15054 89
all 15055
imp 15056 89
imp 15057 89
all 15058
imp 15059 89
imp 15060 89
all 15061
imp 15062 89
imp 3221 6526
imp 15064 89
imp 15065 89
all 15066
imp 15067 89
imp 15068 89
all 15069
imp 15070 89
imp 15071 89
all 15072
imp 15073 89
= 1265 4230
imp 15075 89
all 15076
imp 15077 89
+ 4235 512
= 127 15079
imp 15080 89
all 15081
imp 15082 89
imp 15083 89
imp 15078 15084
imp 15085 89
= 1019 4260
imp 15087 89
all 15088
imp 15089 89
+ 4265 364
= 127 15091
imp 15092 89
all 15093
imp 15094 89
imp 15095 89
imp 15090 15096
imp 15097 89
imp 15098 89
imp 4258 15099
imp 15100 89
imp 15101 89
imp 15086 15102
imp 15103 89
imp 15104 89
imp 379 15105
imp 15106 89
imp 15107 89
all 15108
= 561 561
= 563 193
imp 4220 14718
imp 15111 15112
all 15113
= 1264 6
= 6230 4733
imp 15116 89
all 15117
imp 15118 89
+ 4738 6228
= 519 15120
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
imp 15119 15125
imp 15126 89
imp 15127 4780
imp 15128 89
imp 15129 89
imp 1395 15130
imp 15131 89
imp 15132 89
all 15133
imp 15134 89
imp 15135 14752
imp 15136 89
imp 15137 89
all 15138
imp 15139 89
imp 4223 15140
imp 15115 15141
all 15142
all 15143
imp 15144 89
imp 15114 15145
= 561 0
= 112 51
imp 15147 15148
imp 15146 89
imp 15150 89
imp 15149 15151
= 3412 14778
imp 15153 89
all 15154
imp 15155 89
+ 14783 1264
= 127 15157
imp 15158 89
all 15159
imp 15160 89
imp 15161 89
imp 15156 15162
imp 15163 89
= 216 14795
imp 15165 89
all 15166
imp 15167 89
+ 14800 0
= 127 15169
imp 15170 89
all 15171
imp 15172 89
imp 15173 89
imp 15168 15174
imp 15175 89
imp 15176 14826
imp 15177 89
imp 15178 89
imp 15164 15179
imp 15180 89
= 563 0
imp 15182 6751
= 1264 193
imp 4220 14843
imp 15184 15185
all 15186
= 1725 6
= 6461 1460
imp 15189 89
all 15190
imp 15191 89
+ 1465 6459
= 690 15193
imp 15194 89
all 15195
imp 15196 89
imp 15197 89
imp 15192 15198
imp 15199 89
imp 15200 1507
imp 15201 89
imp 15202 89
imp 1667 15203
imp 15204 89
imp 15205 89
all 15206
imp 15207 89
imp 15208 14858
imp 15209 89
imp 15210 89
all 15211
imp 15212 89
imp 4223 15213
imp 15188 15214
all 15215
all 15216
imp 15217 89
imp 15187 15218
imp 15219 89
imp 15220 89
imp 15183 15221
imp 15222 89
imp 15181 15223
imp 14774 15224
= 3455 8136
imp 15226 89
all 15227
imp 15228 89
+ 8141 1725
= 364 15230
imp 15231 89
all 15232
imp 15233 89
imp 15234 89
imp 15229 15235
imp 15236 89
imp 15237 14915
imp 15238 89
imp 6532 1661
imp 6535 14923
all 15241
= 6574 1591
imp 15243 89
all 15244
imp 15245 89
+ 1596 6572
= 739 15247
imp 15248 89
all 15249
imp 15250 89
imp 15251 89
imp 15246 15252
imp 15253 89
imp 15254 1638
imp 15255 89
imp 15256 89
imp 14929 15257
imp 15258 89
imp 15259 89
all 15260
imp 15261 89
imp 15262 14955
imp 15263 89
imp 15264 89
all 15265
imp 15266 89
imp 1663 15267
imp 6567 15268
all 15269
all 15270
imp 15271 89
imp 15242 15272
imp 15273 89
imp 15274 89
imp 15240 15275
imp 15276 89
imp 15239 15277
imp 8072 15278
all 15279
spec 14976 561 14977
spec 15280 0 15281
spec 15225 112 15282
mp 14770 15283 14981
mp 3354 15284 3732
mp 15150 3732 3732
intro 15286
intro 15287
mp 15152 15285 15288
intro 15289
dne 15290
mp 15114 3732 3732
intro 15292
intro 15293
mp 15146 15291 15294
intro 15295
dne 15296
spec 15113 127 15297
refl 561
law 15299
mp 15110 15298 15300
mp 4220 15301 14991
= 6474 3223
imp 15303 89
all 15304
imp 15305 89
+ 3228 739
= 112 15307
imp 15308 89
all 15309
imp 15310 89
imp 15311 89
imp 15306 15312
imp 15313 89
imp 3390 6441
imp 15315 89
imp 15316 89
imp 15314 15317
imp 15318 89
imp 15319 89
imp 3221 15320
imp 15321 89
imp 15322 89
all 15323
imp 15324 89
imp 15325 89
all 15326
imp 15327 89
imp 15328 89
all 15329
imp 15330 89
= 7 168
imp 15332 89
all 15333
imp 15334 89
= 562 1264
imp 15336 89
all 15337
imp 15338 89
imp 15339 2753
all 15340
all 15341
all 15342
all 15343
* 14776 127
s 15345
= 1726 15346
imp 15347 89
all 15348
imp 15349 89
* 1 15346
+ 15351 519
= 364 15352
imp 15353 89
all 15354
imp 15355 89
imp 15356 89
imp 15350 15357
imp 15358 89
* 14793 127
s 15360
= 1680 15361
imp 15362 89
all 15363
imp 15364 89
* 1 15361
+ 15366 51
= 364 15367
imp 15368 89
all 15369
imp 15370 89
imp 15371 89
imp 15365 15372
imp 15373 89
* 14810 127
s 15375
= 7 15376
imp 15377 89
all 15378
imp 15379 89
* 1 15376
+ 15381 5
= 364 15382
imp 15383 89
all 15384
imp 15385 89
imp 15386 89
imp 15380 15387
imp 15388 89
imp 15389 89
imp 15374 15390
imp 15391 89
imp 15392 89
imp 15359 15393
imp 15394 89
imp 8805 3393
imp 15396 89
imp 15397 89
imp 3221 15398
imp 15399 89
imp 15400 89
all 15401
imp 15402 89
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
all 15407
imp 15408 89
imp 15395 15409
imp 586 15410
imp 6694 15411
= 665 561
imp 15413 89
all 15414
imp 15415 89
* 8073 364
s 15417
= 6428 15418
imp 15419 89
all 15420
imp 15421 89
* 1 15418
+ 15423 690
= 512 15424
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
imp 15422 15429
imp 15430 89
* 8090 364
s 15432
= 169 15433
imp 15434 89
all 15435
imp 15436 89
* 1 15433
+ 15438 17
= 512 15439
imp 15440 89
all 15441
imp 15442 89
imp 15443 89
imp 15437 15444
imp 15445 89
* 8107 364
s 15447
= 7 15448
imp 15449 89
all 15450
imp 15451 89
* 1 15448
+ 15453 5
= 512 15454
imp 15455 89
all 15456
imp 15457 89
imp 15458 89
imp 15452 15459
imp 15460 89
imp 15461 89
imp 15446 15462
imp 15463 89
imp 15464 89
imp 15431 15465
imp 15466 89
= 9148 3223
imp 15468 89
all 15469
imp 15470 89
+ 3228 861
= 112 15472
imp 15473 89
all 15474
imp 15475 89
imp 15476 89
imp 15471 15477
imp 15478 89
imp 15479 3270
imp 15480 89
imp 15481 89
imp 3221 15482
imp 15483 89
imp 15484 89
all 15485
imp 15486 89
imp 15487 89
all 15488
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
imp 15467 15493
imp 15416 15494
imp 2971 15495
all 15496
imp 567 3285
imp 6840 15498
all 15499
all 15500
imp 2718 3284
imp 15339 15502
imp 6978 15503
all 15504
all 15505
all 15506
imp 2987 7311
all 15508
all 15509
all 15510
all 15511
imp 935 3284
imp 878 15513
imp 15512 15514
all 15515
all 15516
all 15517
all 15518
= 2050 2995
imp 15520 89
all 15521
imp 15522 89
imp 15523 89
imp 2993 15524
imp 15525 89
= 2050 3010
imp 15527 89
all 15528
imp 15529 89
imp 15530 89
imp 3008 15531
imp 15532 89
= 2050 3025
imp 15534 89
all 15535
imp 15536 89
imp 15537 89
imp 3023 15538
imp 15539 89
imp 15540 89
imp 15533 15541
imp 15542 89
imp 15543 89
imp 15526 15544
imp 15545 89
= 2535 3043
imp 15547 89
all 15548
imp 15549 89
imp 15550 89
imp 3042 15551
imp 15552 89
= 2535 3055
imp 15554 89
all 15555
imp 15556 89
imp 15557 89
imp 3054 15558
imp 15559 89
= 2535 3067
imp 15561 89
all 15562
imp 15563 89
imp 15564 89
imp 3066 15565
imp 15566 89
imp 15567 89
imp 15560 15568
imp 15569 89
imp 15570 89
imp 15553 15571
imp 15572 89
imp 15573 89
imp 1667 15574
imp 15575 89
imp 15576 89
all 15577
imp 15578 89
imp 1660 15579
imp 1663 15580
all 15581
= 7434 3097
imp 15583 89
all 15584
imp 15585 89
imp 15586 89
imp 3095 15587
imp 15588 89
= 7434 3112
imp 15590 89
all 15591
imp 15592 89
imp 15593 89
imp 3110 15594
imp 15595 89
= 7434 3127
imp 15597 89
all 15598
imp 15599 89
imp 15600 89
imp 3125 15601
imp 15602 89
imp 15603 89
imp 15596 15604
imp 15605 89
imp 15606 89
imp 15589 15607
imp 15608 89
imp 15609 89
imp 1724 15610
imp 15611 89
imp 15612 89
all 15613
imp 15614 89
= 7434 3151
imp 15616 89
all 15617
imp 15618 89
imp 15619 89
imp 3150 15620
imp 15621 89
= 7434 3163
imp 15623 89
all 15624
imp 15625 89
imp 15626 89
imp 3162 15627
imp 15628 89
= 7434 3175
imp 15630 89
all 15631
imp 15632 89
imp 15633 89
imp 3174 15634
imp 15635 89
imp 15636 89
imp 15629 15637
imp 15638 89
imp 15639 89
imp 15622 15640
imp 15641 89
imp 15642 89
imp 1724 15643
imp 15644 89
imp 15645 89
all 15646
imp 15647 89
imp 15648 89
imp 15615 15649
imp 15650 89
imp 15651 89
all 15652
imp 15653 89
imp 1663 15654
imp 1720 15655
all 15656
all 15657
imp 15658 89
imp 15582 15659
imp 15660 89
imp 15661 89
imp 1662 15662
imp 15663 89
imp 15546 15664
imp 2987 15665
all 15666
all 15667
all 15668
all 15669
= 798 943
imp 15671 89
all 15672
imp 15673 89
imp 15674 89
imp 941 15675
imp 15676 89
= 798 958
imp 15678 89
all 15679
imp 15680 89
imp 15681 89
imp 956 15682
imp 15683 89
= 798 973
imp 15685 89
all 15686
imp 15687 89
imp 15688 89
imp 971 15689
imp 15690 89
imp 15691 89
imp 15684 15692
imp 15693 89
imp 15694 89
imp 15677 15695
imp 15696 89
imp 15697 3284
imp 878 15698
imp 15670 15699
all 15700
all 15701
all 15702
all 15703
all 15704
spec 3293 112 3732
spec 15705 17 15706
spec 15519 6 15707
spec 15507 1 15708
spec 15501 364 15709
spec 15497 51 15710
spec 15412 127 15711
mp 15344 15712 3732
= 25 168
imp 15714 89
all 15715
imp 15716 89
imp 121 186
imp 756 15718
= 665 5
imp 15720 89
all 15721
imp 15722 89
imp 108 15723
imp 787 15724
all 15725
spec 125 193 3732
spec 15726 5 15727
spec 15719 6 15728
mp 379 15729 3732
spec 102 5 3732
mp 15717 15730 15731
mp 15335 15713 15732
mp 15104 15733 3732
intro 15734
mp 15104 3732 3732
intro 15736
intro 15737
mp 15106 3732 15738
intro 15739
dne 15740
mp 15104 15735 15741
intro 15742
mp 379 3732 3732
intro 15744
intro 15745
mp 15106 3732 15746
intro 15747
dne 15748
mp 379 15743 15749
intro 15750
mp 15107 15751 3732
mp 15331 3732 15752
intro 15753
gen 15754
mp 15109 15302 15755
intro 15756
dne 15757
intro 15758
mp 3354 3732 3732
intro 15760
intro 15761
mp 3356 3732 15762
intro 15763
dne 15764
mp 3354 15759 15765
intro 15766
mp 3356 3732 8678
intro 15768
dne 15769
mp 3221 15767 15770
intro 15771
mp 3357 15772 3732
mp 15074 3732 15773
intro 15774
gen 15775
mp 3359 3732 15776
intro 15777
dne 15778
mp 15063 3732 15779
intro 15780
gen 15781
mp 3362 3732 15782
intro 15783
dne 15784
mp 15046 3732 15785
intro 15786
gen 15787
mp 3365 3732 15788
intro 15789
dne 15790
intro 15791
gen 15792
gen 15793
mp 3410 3732 15794
= 1726 3238
imp 15796 89
all 15797
imp 15798 89
+ 3243 519
= 112 15800
imp 15801 89
all 15802
imp 15803 89
imp 15804 89
imp 15799 15805
imp 15806 89
imp 15807 3267
imp 15808 89
imp 15809 89
imp 6040 15810
imp 15811 89
imp 15812 89
imp 3221 15813
imp 15814 89
imp 15815 89
all 15816
imp 15817 89
imp 15818 89
all 15819
imp 15820 89
imp 15821 89
all 15822
imp 15823 89
imp 3520 6009
imp 15825 89
imp 15826 89
imp 6520 15827
imp 15828 89
imp 15829 89
imp 3221 15830
imp 15831 89
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
all 15836
imp 15837 89
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
imp 15824 15842
imp 15843 89
imp 15844 89
all 15845
imp 15846 89
imp 8817 3267
imp 15848 89
imp 15849 89
imp 6427 15850
imp 15851 89
imp 15852 89
imp 3221 15853
imp 15854 89
imp 15855 89
all 15856
imp 15857 89
imp 15858 89
all 15859
imp 15860 89
imp 15861 89
all 15862
imp 15863 89
imp 3520 6053
imp 15865 89
imp 15866 89
imp 15314 15867
imp 15868 89
imp 15869 89
imp 3221 15870
imp 15871 89
imp 15872 89
all 15873
imp 15874 89
imp 15875 89
all 15876
imp 15877 89
imp 15878 89
all 15879
imp 15880 89
imp 15881 89
imp 15864 15882
imp 15883 89
imp 15884 89
all 15885
imp 15886 89
= 6474 3238
imp 15888 89
all 15889
imp 15890 89
+ 3243 739
= 112 15892
imp 15893 89
all 15894
imp 15895 89
imp 15896 89
imp 15891 15897
imp 15898 89
imp 15899 3267
imp 15900 89
imp 15901 89
imp 6473 15902
imp 15903 89
imp 15904 89
imp 3221 15905
imp 15906 89
imp 15907 89
all 15908
imp 15909 89
imp 15910 89
all 15911
imp 15912 89
imp 15913 89
all 15914
imp 15915 89
imp 3520 6441
imp 15917 89
imp 15918 89
imp 8805 15919
imp 15920 89
imp 15921 89
imp 3221 15922
imp 15923 89
imp 15924 89
all 15925
imp 15926 89
imp 15927 89
all 15928
imp 15929 89
imp 15930 89
all 15931
imp 15932 89
imp 15933 89
imp 15916 15934
imp 15935 89
imp 15936 89
all 15937
imp 15938 89
= 6028 4672
imp 15940 89
all 15941
imp 15942 89
+ 4677 2962
= 364 15944
imp 15945 89
all 15946
imp 15947 89
imp 15948 89
imp 15943 15949
imp 15950 89
= 1726 4687
imp 15952 89
all 15953
imp 15954 89
+ 4692 519
= 364 15956
imp 15957 89
all 15958
imp 15959 89
imp 15960 89
imp 15955 15961
imp 15962 89
= 169 4702
imp 15964 89
all 15965
imp 15966 89
+ 4707 17
= 364 15968
imp 15969 89
all 15970
imp 15971 89
imp 15972 89
imp 15967 15973
imp 15974 89
imp 15975 89
imp 15963 15976
imp 15977 89
imp 15978 89
imp 15951 15979
imp 15980 89
imp 15981 89
imp 423 15982
imp 15983 89
imp 15984 89
all 15985
imp 15986 89
= 6428 4672
imp 15988 89
all 15989
imp 15990 89
+ 4677 690
= 364 15992
imp 15993 89
all 15994
imp 15995 89
imp 15996 89
imp 15991 15997
imp 15998 89
= 169 4687
imp 16000 89
all 16001
imp 16002 89
+ 4692 17
= 364 16004
imp 16005 89
all 16006
imp 16007 89
imp 16008 89
imp 16003 16009
imp 16010 89
imp 16011 14707
imp 16012 89
imp 16013 89
imp 15999 16014
imp 16015 89
imp 16016 89
imp 423 16017
imp 16018 89
imp 16019 89
all 16020
imp 16021 89
imp 16022 89
imp 15987 16023
imp 16024 89
imp 16025 89
all 16026
= 563 563
= 1264 1264
= 6230 4292
imp 16030 89
all 16031
imp 16032 89
+ 4297 6228
= 512 16034
imp 16035 89
all 16036
imp 16037 89
imp 16038 89
imp 16033 16039
imp 16040 89
imp 16041 4339
imp 16042 89
imp 16043 89
imp 14838 16044
imp 16045 89
imp 16046 89
all 16047
imp 16048 89
= 6474 4292
imp 16050 89
all 16051
imp 16052 89
+ 4297 739
= 512 16054
imp 16055 89
all 16056
imp 16057 89
imp 16058 89
imp 16053 16059
imp 16060 89
= 1726 4322
imp 16062 89
all 16063
imp 16064 89
+ 4327 519
= 512 16066
imp 16067 89
all 16068
imp 16069 89
imp 16070 89
imp 16065 16071
imp 16072 89
imp 16073 89
imp 4371 16074
imp 16075 89
imp 16076 89
imp 16061 16077
imp 16078 89
imp 16079 89
imp 14838 16080
imp 16081 89
imp 16082 89
all 16083
imp 16084 89
imp 16085 89
imp 16049 16086
imp 16087 89
imp 16088 89
all 16089
imp 16090 89
imp 15111 16091
imp 16029 16092
= 6461 4733
imp 16094 89
all 16095
imp 16096 89
+ 4738 6459
= 519 16098
imp 16099 89
all 16100
imp 16101 89
imp 16102 89
imp 16097 16103
imp 16104 89
imp 16105 4780
imp 16106 89
imp 16107 89
imp 1395 16108
imp 16109 89
imp 16110 89
all 16111
imp 16112 89
imp 16113 14752
imp 16114 89
imp 16115 89
all 16116
imp 16117 89
imp 15184 16118
imp 15188 16119
all 16120
imp 15182 14718
imp 15184 16122
all 16123
all 16121
imp 16125 89
imp 16124 16126
= 112 3573
imp 15182 16128
imp 16127 89
imp 16130 89
imp 16129 16131
= 3455 14778
imp 16133 89
all 16134
imp 16135 89
+ 14783 1725
= 127 16137
imp 16138 89
all 16139
imp 16140 89
imp 16141 89
imp 16136 16142
imp 16143 89
= 3412 14795
imp 16145 89
all 16146
imp 16147 89
+ 14800 1264
= 127 16149
imp 16150 89
all 16151
imp 16152 89
imp 16153 89
imp 16148 16154
imp 16155 89
imp 16156 14826
imp 16157 89
imp 16158 89
imp 16144 16159
imp 16160 89
= 1 3324
imp 6532 16162
imp 6532 14843
imp 6535 16164
all 16165
= 6574 1460
imp 16167 89
all 16168
imp 16169 89
+ 1465 6572
= 690 16171
imp 16172 89
all 16173
imp 16174 89
imp 16175 89
imp 16170 16176
imp 16177 89
imp 16178 1507
imp 16179 89
imp 16180 89
imp 1667 16181
imp 16182 89
imp 16183 89
all 16184
imp 16185 89
imp 16186 14858
imp 16187 89
imp 16188 89
all 16189
imp 16190 89
imp 6535 16191
imp 6567 16192
all 16193
all 16194
imp 16195 89
imp 16166 16196
imp 16197 89
imp 16198 89
imp 16163 16199
imp 16200 89
imp 16161 16201
imp 14774 16202
= 6028 8136
imp 16204 89
all 16205
imp 16206 89
+ 8141 2962
= 364 16208
imp 16209 89
all 16210
imp 16211 89
imp 16212 89
imp 16207 16213
imp 16214 89
imp 16215 14915
imp 16216 89
imp 6750 1661
imp 6753 14923
all 16219
= 6773 1591
imp 16221 89
all 16222
imp 16223 89
+ 1596 6771
= 739 16225
imp 16226 89
all 16227
imp 16228 89
imp 16229 89
imp 16224 16230
imp 16231 89
imp 16232 1638
imp 16233 89
imp 16234 89
imp 14929 16235
imp 16236 89
imp 16237 89
all 16238
imp 16239 89
imp 16240 14955
imp 16241 89
imp 16242 89
all 16243
imp 16244 89
imp 1663 16245
imp 6766 16246
all 16247
all 16248
imp 16249 89
imp 16220 16250
imp 16251 89
imp 16252 89
imp 16218 16253
imp 16254 89
imp 16217 16255
imp 8072 16256
all 16257
spec 14976 563 14977
spec 16258 561 16259
spec 16203 112 16260
mp 14770 16261 14981
mp 3441 16262 3732
mp 16130 3732 3732
intro 16264
intro 16265
mp 16132 16263 16266
intro 16267
dne 16268
mp 16125 3732 3732
intro 16270
intro 16271
mp 16127 16269 16272
intro 16273
dne 16274
spec 16121 364 16275
spec 16093 127 16276
refl 563
law 16278
mp 16028 16277 16279
mp 15110 16280 15300
= 6595 3238
imp 16282 89
all 16283
imp 16284 89
+ 3243 798
= 112 16286
imp 16287 89
all 16288
imp 16289 89
imp 16290 89
imp 16285 16291
imp 16292 89
imp 16293 3267
imp 16294 89
imp 16295 89
imp 8845 16296
imp 16297 89
imp 16298 89
imp 3221 16299
imp 16300 89
imp 16301 89
all 16302
imp 16303 89
imp 16304 89
all 16305
imp 16306 89
imp 16307 89
all 16308
imp 16309 89
imp 3520 6487
imp 16311 89
imp 16312 89
imp 15479 16313
imp 16314 89
imp 16315 89
imp 3221 16316
imp 16317 89
imp 16318 89
all 16319
imp 16320 89
imp 16321 89
all 16322
imp 16323 89
imp 16324 89
all 16325
imp 16326 89
imp 16327 89
imp 16310 16328
imp 16329 89
imp 16330 89
all 16331
imp 16332 89
spec 16331 1 3732
imp 16293 3533
imp 16335 89
imp 16336 89
imp 8845 16337
imp 16338 89
imp 16339 89
imp 3221 16340
imp 16341 89
imp 16342 89
all 16343
imp 16344 89
imp 16345 89
all 16346
imp 16347 89
imp 16348 89
all 16349
imp 16350 89
= 169 561
imp 16352 89
all 16353
imp 16354 89
* 14776 364
s 16356
= 6230 16357
imp 16358 89
all 16359
imp 16360 89
* 1 16357
+ 16362 6228
= 512 16363
imp 16364 89
all 16365
imp 16366 89
imp 16367 89
imp 16361 16368
imp 16369 89
* 14793 364
s 16371
= 6428 16372
imp 16373 89
all 16374
imp 16375 89
* 1 16372
+ 16377 690
= 512 16378
imp 16379 89
all 16380
imp 16381 89
imp 16382 89
imp 16376 16383
imp 16384 89
* 14810 364
s 16386
= 7 16387
imp 16388 89
all 16389
imp 16390 89
* 1 16387
+ 16392 5
= 512 16393
imp 16394 89
all 16395
imp 16396 89
imp 16397 89
imp 16391 16398
imp 16399 89
imp 16400 89
imp 16385 16401
imp 16402 89
imp 16403 89
imp 16370 16404
imp 16405 89
= 9148 3238
imp 16407 89
all 16408
imp 16409 89
+ 3243 861
= 112 16411
imp 16412 89
all 16413
imp 16414 89
imp 16415 89
imp 16410 16416
imp 16417 89
imp 16418 3267
imp 16419 89
imp 16420 89
imp 8886 16421
imp 16422 89
imp 16423 89
imp 3221 16424
imp 16425 89
imp 16426 89
all 16427
imp 16428 89
imp 16429 89
all 16430
imp 16431 89
imp 16432 89
all 16433
imp 16434 89
imp 16406 16435
imp 16355 16436
imp 2971 16437
= 665 563
imp 16439 89
all 16440
imp 16441 89
* 8073 512
s 16443
= 6461 16444
imp 16445 89
all 16446
imp 16447 89
* 1 16444
+ 16449 6459
= 519 16450
imp 16451 89
all 16452
imp 16453 89
imp 16454 89
imp 16448 16455
imp 16456 89
* 8090 512
s 16458
= 169 16459
imp 16460 89
all 16461
imp 16462 89
* 1 16459
+ 16464 17
= 519 16465
imp 16466 89
all 16467
imp 16468 89
imp 16469 89
imp 16463 16470
imp 16471 89
* 8107 512
s 16473
= 7 16474
imp 16475 89
all 16476
imp 16477 89
* 1 16474
+ 16479 5
= 519 16480
imp 16481 89
all 16482
imp 16483 89
imp 16484 89
imp 16478 16485
imp 16486 89
imp 16487 89
imp 16472 16488
imp 16489 89
imp 16490 89
imp 16457 16491
imp 16492 89
imp 8927 3270
imp 16494 89
imp 16495 89
imp 3221 16496
imp 16497 89
imp 16498 89
all 16499
imp 16500 89
imp 16501 89
all 16502
imp 16503 89
imp 16504 89
all 16505
imp 16506 89
imp 16493 16507
imp 16442 16508
imp 6840 16509
all 16510
imp 6689 15513
imp 13308 16512
all 16513
all 16514
all 16515
imp 2987 7550
all 16517
all 16518
all 16519
all 16520
imp 1179 3284
imp 878 16522
imp 16521 16523
all 16524
all 16525
all 16526
all 16527
= 2528 2995
imp 16529 89
all 16530
imp 16531 89
imp 16532 89
imp 2993 16533
imp 16534 89
= 2528 3010
imp 16536 89
all 16537
imp 16538 89
imp 16539 89
imp 3008 16540
imp 16541 89
= 2528 3025
imp 16543 89
all 16544
imp 16545 89
imp 16546 89
imp 3023 16547
imp 16548 89
imp 16549 89
imp 16542 16550
imp 16551 89
imp 16552 89
imp 16535 16553
imp 16554 89
= 7195 3043
imp 16556 89
all 16557
imp 16558 89
imp 16559 89
imp 3042 16560
imp 16561 89
= 7195 3055
imp 16563 89
all 16564
imp 16565 89
imp 16566 89
imp 3054 16567
imp 16568 89
= 7195 3067
imp 16570 89
all 16571
imp 16572 89
imp 16573 89
imp 3066 16574
imp 16575 89
imp 16576 89
imp 16569 16577
imp 16578 89
imp 16579 89
imp 16562 16580
imp 16581 89
imp 16582 89
imp 1667 16583
imp 16584 89
imp 16585 89
all 16586
imp 16587 89
imp 1660 16588
imp 1663 16589
all 16590
= 7689 3097
imp 16592 89
all 16593
imp 16594 89
imp 16595 89
imp 3095 16596
imp 16597 89
= 7689 3112
imp 16599 89
all 16600
imp 16601 89
imp 16602 89
imp 3110 16603
imp 16604 89
= 7689 3127
imp 16606 89
all 16607
imp 16608 89
imp 16609 89
imp 3125 16610
imp 16611 89
imp 16612 89
imp 16605 16613
imp 16614 89
imp 16615 89
imp 16598 16616
imp 16617 89
imp 16618 89
imp 1724 16619
imp 16620 89
imp 16621 89
all 16622
imp 16623 89
= 7689 3151
imp 16625 89
all 16626
imp 16627 89
imp 16628 89
imp 3150 16629
imp 16630 89
= 7689 3163
imp 16632 89
all 16633
imp 16634 89
imp 16635 89
imp 3162 16636
imp 16637 89
= 7689 3175
imp 16639 89
all 16640
imp 16641 89
imp 16642 89
imp 3174 16643
imp 16644 89
imp 16645 89
imp 16638 16646
imp 16647 89
imp 16648 89
imp 16631 16649
imp 16650 89
imp 16651 89
imp 1724 16652
imp 16653 89
imp 16654 89
all 16655
imp 16656 89
imp 16657 89
imp 16624 16658
imp 16659 89
imp 16660 89
all 16661
imp 16662 89
imp 1663 16663
imp 1720 16664
all 16665
all 16666
imp 16667 89
imp 16591 16668
imp 16669 89
imp 16670 89
imp 1662 16671
imp 16672 89
imp 16555 16673
imp 2987 16674
all 16675
all 16676
all 16677
all 16678
= 861 943
imp 16680 89
all 16681
imp 16682 89
imp 16683 89
imp 941 16684
imp 16685 89
= 861 958
imp 16687 89
all 16688
imp 16689 89
imp 16690 89
imp 956 16691
imp 16692 89
= 861 973
imp 16694 89
all 16695
imp 16696 89
imp 16697 89
imp 971 16698
imp 16699 89
imp 16700 89
imp 16693 16701
imp 16702 89
imp 16703 89
imp 16686 16704
imp 16705 89
imp 16706 3284
imp 878 16707
imp 16679 16708
all 16709
all 16710
all 16711
all 16712
all 16713
spec 3293 127 3732
spec 16714 112 16715
spec 16528 168 16716
spec 16516 1 16717
spec 15506 1725 16718
spec 16511 512 16719
spec 16438 5 16720
mp 6694 16721 3732
= 113 222
imp 16723 89
all 16724
imp 16725 89
= 169 127
imp 16727 89
all 16728
imp 16729 89
imp 635 186
imp 16730 16731
spec 15726 17 15727
spec 16732 168 16733
mp 423 16734 3732
spec 102 17 3732
mp 16726 16735 16736
mp 226 16722 16737
mp 15981 16738 3732
intro 16739
mp 15981 3732 3732
intro 16741
intro 16742
mp 15983 3732 16743
intro 16744
dne 16745
mp 15981 16740 16746
intro 16747
mp 423 3732 3732
intro 16749
intro 16750
mp 15983 3732 16751
intro 16752
dne 16753
mp 423 16748 16754
intro 16755
mp 15984 16756 3732
mp 16351 3732 16757
intro 16758
gen 16759
mp 15986 3732 16760
intro 16761
dne 16762
mp 15916 3732 16763
imp 3251 6487
imp 16765 89
imp 16766 89
imp 15479 16767
imp 16768 89
imp 16769 89
imp 3221 16770
imp 16771 89
imp 16772 89
all 16773
imp 16774 89
imp 16775 89
all 16776
imp 16777 89
imp 16778 89
all 16779
imp 16780 89
= 6474 16357
imp 16782 89
all 16783
imp 16784 89
+ 16362 739
= 512 16786
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
imp 16785 16791
imp 16792 89
= 665 16372
imp 16794 89
all 16795
imp 16796 89
+ 16377 112
= 512 16798
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
imp 16797 16803
imp 16804 89
imp 16805 16401
imp 16806 89
imp 16807 89
imp 16793 16808
imp 16809 89
= 9206 3223
imp 16811 89
all 16812
imp 16813 89
+ 3228 1098
= 112 16815
imp 16816 89
all 16817
imp 16818 89
imp 16819 89
imp 16814 16820
imp 16821 89
imp 16822 3482
imp 16823 89
imp 16824 89
imp 3221 16825
imp 16826 89
imp 16827 89
all 16828
imp 16829 89
imp 16830 89
all 16831
imp 16832 89
imp 16833 89
all 16834
imp 16835 89
imp 16810 16836
imp 16355 16837
imp 2971 16838
= 6595 16444
imp 16840 89
all 16841
imp 16842 89
+ 16449 798
= 519 16844
imp 16845 89
all 16846
imp 16847 89
imp 16848 89
imp 16843 16849
imp 16850 89
imp 16851 16491
imp 16852 89
= 9706 3223
imp 16854 89
all 16855
imp 16856 89
+ 3228 1733
= 112 16858
imp 16859 89
all 16860
imp 16861 89
imp 16862 89
imp 16857 16863
imp 16864 89
imp 16865 3270
imp 16866 89
imp 16867 89
imp 3221 16868
imp 16869 89
imp 16870 89
all 16871
imp 16872 89
imp 16873 89
all 16874
imp 16875 89
imp 16876 89
all 16877
imp 16878 89
imp 16853 16879
imp 16442 16880
imp 6840 16881
all 16882
spec 15506 519 16718
spec 16883 5 16884
spec 16839 364 16885
mp 6694 16886 3732
mp 226 16887 16737
mp 16016 16888 3732
intro 16889
mp 16016 3732 3732
intro 16891
intro 16892
mp 16018 3732 16893
intro 16894
dne 16895
mp 16016 16890 16896
intro 16897
mp 16018 3732 16751
intro 16899
dne 16900
mp 423 16898 16901
intro 16902
mp 16019 16903 3732
mp 16781 3732 16904
intro 16905
gen 16906
mp 16021 3732 16907
intro 16908
dne 16909
mp 15933 16764 16910
intro 16911
mp 15936 16334 16912
intro 16913
intro 16914
mp 16022 3732 3732
intro 16916
intro 16917
mp 16024 3732 16918
intro 16919
dne 16920
mp 16022 16915 16921
intro 16922
mp 15987 3732 3732
intro 16924
intro 16925
mp 16024 3732 16926
intro 16927
dne 16928
mp 15987 16923 16929
intro 16930
mp 16025 16931 3732
mp 16333 3732 16932
intro 16933
gen 16934
mp 16027 16281 16935
intro 16936
dne 16937
intro 16938
mp 3441 3732 3732
intro 16940
intro 16941
mp 3443 3732 16942
intro 16943
dne 16944
mp 3441 16939 16945
intro 16946
mp 3443 3732 8678
intro 16948
dne 16949
mp 3221 16947 16950
intro 16951
mp 3444 16952 3732
mp 15939 3732 16953
intro 16954
gen 16955
mp 3446 3732 16956
intro 16957
dne 16958
mp 15887 3732 16959
intro 16960
gen 16961
mp 3449 3732 16962
intro 16963
dne 16964
mp 15847 3732 16965
intro 16966
gen 16967
mp 3452 3732 16968
intro 16969
dne 16970
intro 16971
gen 16972
gen 16973
gen 16974
mp 3560 3732 16975
imp 3424 3270
imp 16977 89
imp 16978 89
imp 3221 16979
imp 16980 89
imp 16981 89
all 16982
imp 16983 89
imp 16984 89
all 16985
imp 16986 89
imp 16987 89
all 16988
imp 16989 89
imp 16990 89
all 16991
imp 16992 89
all 16993
imp 3678 16994
all 16995
imp 3320 89
all 16997
imp 16998 89
all 16999
ind 3678
spec 16997 193 3732
spec 3604 1 3732
mp 3604 17002 17003
intro 17004
gen 17005
mp 17000 17001 17006
imp 3453 89
all 17008
imp 17009 89
imp 16993 17010
all 17011
imp 3366 89
all 17013
imp 17014 89
ind 16993
imp 3407 89
all 17017
spec 3677 51 3732
imp 3424 3352
imp 17020 89
imp 17021 89
imp 3221 17022
imp 17023 89
imp 17024 89
all 17025
imp 17026 89
imp 17027 89
all 17028
imp 17029 89
imp 17030 89
all 17031
imp 17032 89
imp 17033 89
all 17034
imp 17035 89
spec 17034 1 3732
imp 3236 3393
imp 17038 89
imp 17039 89
imp 3221 17040
imp 17041 89
imp 17042 89
all 17043
imp 17044 89
imp 17045 89
all 17046
imp 17047 89
imp 17048 89
all 17049
imp 17050 89
imp 17051 17033
spec 3607 5 3732
spec 17052 1 17053
mp 3407 17054 3732
mp 3366 17037 17055
intro 17056
mp 17036 3732 17057
intro 17058
gen 17059
mp 17018 17019 17060
intro 17061
dne 17062
mp 17015 17016 17063
imp 3668 89
all 17065
imp 17066 89
imp 3639 89
all 17068
imp 6520 3270
imp 17070 89
imp 17071 89
imp 3221 17072
imp 17073 89
imp 17074 89
all 17075
imp 17076 89
imp 17077 89
all 17078
imp 17079 89
imp 17080 89
all 17081
imp 17082 89
imp 17083 89
all 17084
imp 17085 89
spec 17086 1 3732
imp 8718 3267
imp 17088 89
imp 17089 89
imp 6040 17090
imp 17091 89
imp 17092 89
imp 3221 17093
imp 17094 89
imp 17095 89
all 17096
imp 17097 89
imp 17098 89
all 17099
imp 17100 89
imp 17101 89
all 17102
imp 17103 89
imp 17104 89
all 17105
imp 17106 89
spec 17105 1 3732
imp 15807 6009
imp 17109 89
imp 17110 89
imp 6040 17111
imp 17112 89
imp 17113 89
imp 3221 17114
imp 17115 89
imp 17116 89
all 17117
imp 17118 89
imp 17119 89
all 17120
imp 17121 89
imp 17122 89
all 17123
imp 17124 89
imp 6520 3482
imp 17126 89
imp 17127 89
imp 3221 17128
imp 17129 89
imp 17130 89
all 17131
imp 17132 89
imp 17133 89
all 17134
imp 17135 89
imp 17136 89
all 17137
imp 17138 89
imp 17139 17104
imp 17125 17140
imp 8817 3533
imp 17142 89
imp 17143 89
imp 6427 17144
imp 17145 89
imp 17146 89
imp 3221 17147
imp 17148 89
imp 17149 89
all 17150
imp 17151 89
imp 17152 89
all 17153
imp 17154 89
imp 17155 89
all 17156
imp 17157 89
imp 15314 3270
imp 17159 89
imp 17160 89
imp 3221 17161
imp 17162 89
imp 17163 89
all 17164
imp 17165 89
imp 17166 89
all 17167
imp 17168 89
imp 17169 89
all 17170
imp 17171 89
imp 8747 3267
imp 17173 89
imp 17174 89
imp 6427 17175
imp 17176 89
imp 17177 89
imp 3221 17178
imp 17179 89
imp 17180 89
all 17181
imp 17182 89
imp 17183 89
all 17184
imp 17185 89
imp 17186 89
all 17187
imp 17188 89
imp 17172 17189
imp 17158 17190
all 17191
imp 6473 3611
imp 17193 89
imp 17194 89
imp 3221 17195
imp 17196 89
imp 17197 89
all 17198
imp 17199 89
imp 17200 89
all 17201
imp 17202 89
imp 17203 89
all 17204
imp 17205 89
imp 8805 3270
imp 17207 89
imp 17208 89
imp 3221 17209
imp 17210 89
imp 17211 89
all 17212
imp 17213 89
imp 17214 89
all 17215
imp 17216 89
imp 17217 89
all 17218
imp 17219 89
imp 6473 3654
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
imp 17220 17234
imp 17206 17235
all 17236
all 17237
spec 3673 112 3732
spec 17238 17 17239
spec 17192 5 17240
spec 17141 1 17241
mp 3625 17242 3732
mp 3639 17243 3732
mp 3668 17108 17244
intro 17245
mp 17107 3732 17246
intro 17247
gen 17248
mp 17069 17087 17249
intro 17250
dne 17251
mp 17067 3732 17252
intro 17253
gen 17254
mp 16992 3732 17255
intro 17256
dne 17257
intro 17258
gen 17259
mp 17012 17064 17260
intro 17261
gen 17262
mp 16996 17007 17263
mp 3679 3732 17264
imp 3496 104
imp 3625 17266
all 17267
all 17268
all 17269
imp 3712 17270
all 17271
imp 3306 3611
imp 17273 89
imp 17274 89
imp 3221 17275
imp 17276 89
imp 17277 89
all 17278
imp 17279 89
imp 17280 89
all 17281
imp 17282 89
imp 17283 89
all 17284
imp 17285 89
imp 3306 3482
imp 17287 89
imp 17288 89
imp 3221 17289
imp 17290 89
imp 17291 89
all 17292
imp 17293 89
imp 17294 89
all 17295
imp 17296 89
imp 17297 89
all 17298
imp 17299 89
imp 17300 104
imp 17286 17301
all 17302
all 17303
all 17304
ind 3712
= 17 1
= 1 5
imp 3306 15810
imp 17309 89
imp 17310 89
imp 3221 17311
imp 17312 89
imp 17313 89
all 17314
imp 17315 89
imp 17316 89
all 17317
imp 17318 89
imp 17319 89
all 17320
imp 17321 89
imp 17322 4668
spec 3322 17 3732
spec 17323 1 17324
mp 17300 17325 3732
refl 1
law 17327
subst 17308 1 168 17326 17328
spec 17323 5 17324
mp 17286 17330 3732
subst 17307 168 1 17329 17331
intro 17332
intro 17333
gen 17334
gen 17335
gen 17336
mp 17305 17306 17337
imp 3651 3533
imp 17339 89
imp 17340 89
imp 3467 17341
imp 17342 89
imp 17343 89
imp 3221 17344
imp 17345 89
imp 17346 89
all 17347
imp 17348 89
imp 17349 89
all 17350
imp 17351 89
imp 17352 89
all 17353
imp 17354 89
imp 3668 104
imp 17355 17356
all 17357
all 17358
imp 17269 17359
all 17360
imp 17033 104
imp 5996 17362
all 17363
all 17364
ind 17269
imp 3508 3393
imp 17367 89
imp 17368 89
imp 3221 17369
imp 17370 89
imp 17371 89
all 17372
imp 17373 89
imp 17374 89
all 17375
imp 17376 89
imp 17377 89
all 17378
imp 17379 89
imp 17380 17307
imp 15063 17381
imp 6520 15032
imp 17383 89
imp 17384 89
imp 3221 17385
imp 17386 89
imp 17387 89
all 17388
imp 17389 89
imp 17390 89
all 17391
imp 17392 89
imp 17393 89
all 17394
imp 17395 89
imp 6520 3393
imp 17397 89
imp 17398 89
imp 3221 17399
imp 17400 89
imp 17401 89
all 17402
imp 17403 89
imp 17404 89
all 17405
imp 17406 89
imp 17407 89
all 17408
imp 17409 89
imp 17410 104
imp 17396 17411
all 17412
imp 15314 3611
imp 17414 89
imp 17415 89
imp 3221 17416
imp 17417 89
imp 17418 89
all 17419
imp 17420 89
imp 17421 89
all 17422
imp 17423 89
imp 17424 89
all 17425
imp 17426 89
imp 15314 3482
imp 17428 89
imp 17429 89
imp 3221 17430
imp 17431 89
imp 17432 89
all 17433
imp 17434 89
imp 17435 89
all 17436
imp 17437 89
imp 17438 89
all 17439
imp 17440 89
imp 17441 104
imp 17427 17442
all 17443
all 17444
spec 17445 51 3732
spec 17413 5 17446
spec 17382 1 17447
imp 3467 3352
imp 17449 89
imp 17450 89
imp 3221 17451
imp 17452 89
imp 17453 89
all 17454
imp 17455 89
imp 17456 89
all 17457
imp 17458 89
imp 17459 89
all 17460
imp 17461 89
imp 17462 17380
spec 3409 17 3732
spec 17463 5 17464
mp 5996 17465 3732
mp 15046 17448 17466
spec 17463 1 17464
mp 17033 17468 3732
mp 17051 17467 17469
intro 17470
intro 17471
gen 17472
gen 17473
mp 17365 17366 17474
imp 15314 3536
imp 17476 89
imp 17477 89
imp 3221 17478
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
imp 17489 89
imp 15864 17490
imp 17491 89
imp 17492 89
all 17493
imp 17494 89
imp 17104 17495
imp 6427 3439
imp 17497 89
imp 17498 89
imp 3221 17499
imp 17500 89
imp 17501 89
all 17502
imp 17503 89
imp 17504 89
all 17505
imp 17506 89
imp 17507 89
all 17508
imp 17509 89
imp 6473 3482
imp 17511 89
imp 17512 89
imp 3221 17513
imp 17514 89
imp 17515 89
all 17516
imp 17517 89
imp 17518 89
all 17519
imp 17520 89
imp 17521 89
all 17522
imp 17523 89
imp 8805 3536
imp 17525 89
imp 17526 89
imp 3221 17527
imp 17528 89
imp 17529 89
all 17530
imp 17531 89
imp 17532 89
all 17533
imp 17534 89
imp 17535 89
all 17536
imp 17537 89
imp 17538 89
imp 17524 17539
imp 17540 89
imp 17541 89
all 17542
imp 17543 89
imp 17510 17544
all 17545
spec 3559 112 3732
spec 17546 17 17547
spec 17496 5 17548
mp 17355 17549 3732
imp 15314 15827
imp 17551 89
imp 17552 89
imp 3221 17553
imp 17554 89
imp 17555 89
all 17556
imp 17557 89
imp 17558 89
all 17559
imp 17560 89
imp 17561 89
all 17562
imp 17563 89
imp 17564 89
imp 15864 17565
imp 17566 89
imp 17567 89
all 17568
imp 15916 17539
imp 17570 89
imp 17571 89
all 17572
imp 17573 89
imp 17189 17574
imp 6473 3439
imp 17576 89
imp 17577 89
imp 3221 17578
imp 17579 89
imp 17580 89
all 17581
imp 17582 89
imp 17583 89
all 17584
imp 17585 89
imp 17586 89
all 17587
imp 17588 89
imp 8845 3482
imp 17590 89
imp 17591 89
imp 3221 17592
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
imp 15479 3536
imp 17604 89
imp 17605 89
imp 3221 17606
imp 17607 89
imp 17608 89
all 17609
imp 17610 89
imp 17611 89
all 17612
imp 17613 89
imp 17614 89
all 17615
imp 17616 89
imp 17617 89
imp 17603 17618
imp 17619 89
imp 17620 89
all 17621
imp 17622 89
imp 17589 17623
all 17624
spec 3559 127 3732
spec 17625 112 17626
spec 17575 5 17627
mp 8735 17628 3732
= 112 17
imp 3251 6009
imp 17631 89
imp 17632 89
imp 15314 17633
imp 17634 89
imp 17635 89
imp 3221 17636
imp 17637 89
imp 17638 89
all 17639
imp 17640 89
imp 17641 89
all 17642
imp 17643 89
imp 17644 89
all 17645
imp 17646 89
imp 3251 6053
imp 17648 89
imp 17649 89
imp 15314 17650
imp 17651 89
imp 17652 89
imp 3221 17653
imp 17654 89
imp 17655 89
all 17656
imp 17657 89
imp 17658 89
all 17659
imp 17660 89
imp 17661 89
all 17662
imp 17663 89
imp 3479 6441
imp 17665 89
imp 17666 89
imp 8805 17667
imp 17668 89
imp 17669 89
imp 3221 17670
imp 17671 89
imp 17672 89
all 17673
imp 17674 89
imp 17675 89
all 17676
imp 17677 89
imp 17678 89
all 17679
imp 17680 89
imp 8805 3482
imp 17682 89
imp 17683 89
imp 3221 17684
imp 17685 89
imp 17686 89
all 17687
imp 17688 89
imp 17689 89
all 17690
imp 17691 89
imp 17692 89
all 17693
imp 17694 89
= 127 1
imp 17695 17696
imp 17681 17697
imp 15807 3533
imp 17699 89
imp 17700 89
imp 15479 17701
imp 17702 89
imp 17703 89
imp 3221 17704
imp 17705 89
imp 17706 89
all 17707
imp 17708 89
imp 17709 89
all 17710
imp 17711 89
imp 17712 89
all 17713
imp 17714 89
imp 15479 15810
imp 17716 89
imp 17717 89
imp 3221 17718
imp 17719 89
imp 17720 89
all 17721
imp 17722 89
imp 17723 89
all 17724
imp 17725 89
imp 17726 89
all 17727
imp 17728 89
imp 17729 104
imp 17715 17730
all 17731
imp 16822 3611
imp 17733 89
imp 17734 89
imp 3221 17735
imp 17736 89
imp 17737 89
all 17738
imp 17739 89
imp 17740 89
all 17741
imp 17742 89
imp 17743 89
all 17744
imp 17745 89
imp 16836 104
imp 17746 17747
all 17748
all 17749
spec 17750 5 3732
spec 17732 112 17751
spec 17698 17 17752
mp 17664 17753 3732
imp 8805 15867
imp 17755 89
imp 17756 89
imp 3221 17757
imp 17758 89
imp 17759 89
all 17760
imp 17761 89
imp 17762 89
all 17763
imp 17764 89
imp 17765 89
all 17766
imp 17767 89
= 1 17
refl 5
law 17770
subst 17769 5 1 3732 17771
subst 17768 1 5 17772 3732
mp 17647 17754 17773
intro 17774
imp 15899 6009
imp 17776 89
imp 17777 89
imp 6473 17778
imp 17779 89
imp 17780 89
imp 3221 17781
imp 17782 89
imp 17783 89
all 17784
imp 17785 89
imp 17786 89
all 17787
imp 17788 89
imp 17789 89
all 17790
imp 17791 89
imp 15916 17307
imp 17792 17793
imp 16310 104
imp 16351 17795
all 17796
spec 17797 5 3732
spec 17794 1 17798
mp 17158 17799 3732
mp 15864 17800 3732
mp 104 17775 17801
intro 17802
mp 17564 3732 3732
intro 17804
intro 17805
mp 17566 3732 17806
intro 17807
dne 17808
mp 17564 17803 17809
intro 17810
mp 15864 3732 3732
intro 17812
intro 17813
mp 17566 3732 17814
intro 17815
dne 17816
mp 15864 17811 17817
intro 17818
mp 17567 17819 3732
mp 17630 3732 17820
intro 17821
gen 17822
mp 17569 17629 17823
intro 17824
dne 17825
intro 17826
mp 15841 3732 3732
intro 17828
intro 17829
mp 15843 3732 17830
intro 17831
dne 17832
mp 15841 17827 17833
intro 17834
mp 15824 3732 3732
intro 17836
intro 17837
mp 15843 3732 17838
intro 17839
dne 17840
mp 15824 17835 17841
intro 17842
mp 15844 17843 3732
mp 37 3732 17844
intro 17845
gen 17846
mp 15846 17550 17847
intro 17848
dne 17849
intro 17850
intro 17851
gen 17852
gen 17853
intro 17854
gen 17855
mp 17361 17475 17856
intro 17857
gen 17858
mp 17272 17338 17859
mp 3713 17265 17860
intro 17861
mp 3716 16976 17862
intro 17863
mp 3719 15795 17864
intro 17865
mp 3722 15029 17866
intro 17867
mp 3725 14689 17868
intro 17869
mp 3728 8706 17870
intro 17871
mp 3731 5979 17872
intro 17873
intro 17874
mp 3713 17875 17860
intro 17876
mp 3679 17877 17264
intro 17878
mp 3674 17879 14688
intro 17880
mp 3608 17881 8705
intro 17882
mp 3605 17883 5978
intro 17884
= 562 127
imp 17886 89
all 17887
imp 17888 89
spec 181 112 3732
= 2 127
imp 17891 89
all 17892
imp 17893 89
= 1019 0
imp 17895 89
all 17896
imp 17897 89
= 1019 5
imp 17899 89
all 17900
imp 17901 89
imp 97 17902
imp 17898 17903
= 1265 17
imp 17905 89
all 17906
imp 17907 89
= 1265 5
imp 17909 89
all 17910
imp 17911 89
imp 108 17912
imp 17908 17913
all 17914
spec 125 222 3732
spec 17915 0 17916
spec 17904 112 17917
mp 3564 17918 3732
spec 97 112 3732
mp 17894 17919 17920
mp 17889 17890 17921
intro 17922
dne 17923
intro 17924
intro 17925
gen 17926
gen 17927
gen 17928
gen 17929
gen 17930
gen 17931
mp 3572 17885 17932
intro 17933
mp 3560 17934 16975
intro 17935
mp 3410 17936 15794
intro 17937
mp 3323 17938 15028
intro 17939
= 1733 943
imp 17941 89
all 17942
imp 17943 89
imp 17944 89
imp 941 17945
imp 17946 89
= 1733 958
imp 17948 89
all 17949
imp 17950 89
imp 17951 89
imp 956 17952
imp 17953 89
= 1733 973
imp 17955 89
all 17956
imp 17957 89
imp 17958 89
imp 971 17959
imp 17960 89
imp 17961 89
imp 17954 17962
imp 17963 89
imp 17964 89
imp 17947 17965
imp 17966 89
= 2528 1853
imp 17968 89
all 17969
imp 17970 89
imp 17971 89
imp 1852 17972
imp 17973 89
= 2528 1865
imp 17975 89
all 17976
imp 17977 89
imp 17978 89
imp 1864 17979
imp 17980 89
= 2528 1877
imp 17982 89
all 17983
imp 17984 89
imp 17985 89
imp 1876 17986
imp 17987 89
imp 17988 89
imp 17981 17989
imp 17990 89
imp 17991 89
imp 17974 17992
imp 17993 89
imp 17994 89
imp 1667 17995
imp 17996 89
imp 17997 89
all 17998
imp 17999 89
imp 1660 18000
imp 1663 18001
all 18002
= 7195 1904
imp 18004 89
all 18005
imp 18006 89
imp 18007 89
imp 1903 18008
imp 18009 89
= 7195 1550
imp 18011 89
all 18012
imp 18013 89
imp 18014 89
imp 1548 18015
imp 18016 89
= 7195 1565
imp 18018 89
all 18019
imp 18020 89
imp 18021 89
imp 1563 18022
imp 18023 89
imp 18024 89
imp 18017 18025
imp 18026 89
imp 18027 89
imp 18010 18028
imp 18029 89
imp 18030 89
imp 1724 18031
imp 18032 89
imp 18033 89
all 18034
imp 18035 89
= 7195 1535
imp 18037 89
all 18038
imp 18039 89
imp 18040 89
imp 1533 18041
imp 18042 89
= 7195 1924
imp 18044 89
all 18045
imp 18046 89
imp 18047 89
imp 1923 18048
imp 18049 89
= 7195 1936
imp 18051 89
all 18052
imp 18053 89
imp 18054 89
imp 1935 18055
imp 18056 89
imp 18057 89
imp 18050 18058
imp 18059 89
imp 18060 89
imp 18043 18061
imp 18062 89
imp 18063 89
imp 1724 18064
imp 18065 89
imp 18066 89
all 18067
imp 18068 89
imp 18069 89
imp 18036 18070
imp 18071 89
imp 18072 89
all 18073
imp 18074 89
imp 1663 18075
imp 1720 18076
all 18077
all 18078
imp 18079 89
imp 18003 18080
imp 18081 89
imp 18082 89
imp 1662 18083
imp 18084 89
imp 17967 18085
imp 567 18086
all 18087
all 18088
all 18089
all 18090
= 739 3371
imp 18092 89
all 18093
imp 18094 89
imp 18095 89
imp 3370 18096
imp 18097 89
= 739 3513
imp 18099 89
all 18100
imp 18101 89
imp 18102 89
imp 3512 18103
imp 18104 89
= 665 3253
imp 18106 89
all 18107
imp 18108 89
+ 3258 112
= 739 18110
imp 18111 89
all 18112
imp 18113 89
imp 18114 89
imp 18109 18115
imp 18116 89
imp 18117 89
imp 18105 18118
imp 18119 89
imp 18120 89
imp 18098 18121
imp 18122 89
imp 18123 89
imp 18091 18124
imp 18125 89
imp 18126 89
all 18127
imp 18128 89
imp 18129 89
all 18130
imp 18131 89
spec 3282 512 3732
imp 567 2651
all 18134
all 18135
all 18136
all 18137
imp 18138 1510
imp 18139 89
imp 18140 89
all 18141
imp 18142 89
spec 18130 364 3732
imp 2966 3211
all 18145
all 18146
all 18147
all 18148
imp 986 89
imp 18149 18150
imp 18151 89
spec 18141 112 3732
= 1019 798
imp 18154 89
all 18155
imp 18156 89
* 8278 861
s 18158
= 562 18159
imp 18160 89
all 18161
imp 18162 89
* 1 18159
+ 18164 127
= 1098 18165
imp 18166 89
all 18167
imp 18168 89
imp 18169 89
imp 18163 18170
imp 18171 89
* 8295 861
s 18173
= 665 18174
imp 18175 89
all 18176
imp 18177 89
* 1 18174
+ 18179 112
= 1098 18180
imp 18181 89
all 18182
imp 18183 89
imp 18184 89
imp 18178 18185
imp 18186 89
* 8312 861
s 18188
= 7 18189
imp 18190 89
all 18191
imp 18192 89
* 1 18189
+ 18194 5
= 1098 18195
imp 18196 89
all 18197
imp 18198 89
imp 18199 89
imp 18193 18200
imp 18201 89
imp 18202 89
imp 18187 18203
imp 18204 89
imp 18205 89
imp 18172 18206
imp 18207 89
= 1 168
imp 4224 18209
imp 14929 2519
imp 18211 89
imp 18212 89
all 18213
imp 18214 89
imp 4224 18215
imp 4290 18216
all 18217
= 364 6
= 7 739
imp 18220 89
all 18221
imp 18222 89
= 6428 2530
imp 18224 89
all 18225
imp 18226 89
+ 2536 690
= 2535 18228
imp 18229 89
all 18230
imp 18231 89
imp 18232 89
imp 18227 18233
imp 18234 89
imp 18235 2578
imp 18236 89
imp 18237 89
imp 18223 18238
imp 18239 89
imp 18240 89
all 18241
imp 18242 89
imp 18223 2629
imp 18244 89
imp 18245 89
all 18246
imp 18247 89
imp 18248 89
imp 18243 18249
imp 18250 89
imp 18251 89
all 18252
imp 18253 89
imp 4290 18254
imp 18219 18255
all 18256
all 18257
imp 18258 89
imp 18218 18259
imp 18260 89
imp 18261 89
imp 18210 18262
imp 18263 89
imp 18208 18264
imp 18157 18265
= 1265 861
imp 18267 89
all 18268
imp 18269 89
* 1021 1098
s 18271
= 1019 18272
imp 18273 89
all 18274
imp 18275 89
* 1 18272
+ 18277 364
= 1733 18278
imp 18279 89
all 18280
imp 18281 89
imp 18282 89
imp 18276 18283
imp 18284 89
* 1038 1098
s 18286
= 169 18287
imp 18288 89
all 18289
imp 18290 89
* 1 18287
+ 18292 17
= 1733 18293
imp 18294 89
all 18295
imp 18296 89
imp 18297 89
imp 18291 18298
imp 18299 89
* 1055 1098
s 18301
= 7 18302
imp 18303 89
all 18304
imp 18305 89
* 1 18302
+ 18307 5
= 1733 18308
imp 18309 89
all 18310
imp 18311 89
imp 18312 89
imp 18306 18313
imp 18314 89
imp 18315 89
imp 18300 18316
imp 18317 89
imp 18318 89
imp 18285 18319
imp 18320 89
imp 4670 1661
imp 1724 7180
imp 18323 89
imp 18324 89
all 18325
imp 18326 89
imp 1660 18327
imp 4731 18328
all 18329
= 512 6
= 7 798
imp 18332 89
all 18333
imp 18334 89
= 6474 7190
imp 18336 89
all 18337
imp 18338 89
+ 7196 739
= 7195 18340
imp 18341 89
all 18342
imp 18343 89
imp 18344 89
imp 18339 18345
imp 18346 89
imp 18347 7238
imp 18348 89
imp 18349 89
imp 18335 18350
imp 18351 89
imp 18352 89
all 18353
imp 18354 89
imp 18335 7289
imp 18356 89
imp 18357 89
all 18358
imp 18359 89
imp 18360 89
imp 18355 18361
imp 18362 89
imp 18363 89
all 18364
imp 18365 89
imp 1663 18366
imp 18331 18367
all 18368
all 18369
imp 18370 89
imp 18330 18371
imp 18372 89
imp 18373 89
imp 18322 18374
imp 18375 89
imp 18321 18376
imp 18270 18377
all 18378
= 1726 1098
imp 18380 89
all 18381
imp 18382 89
* 1266 1733
s 18384
= 665 18385
imp 18386 89
all 18387
imp 18388 89
* 1 18385
+ 18390 112
= 2050 18391
imp 18392 89
all 18393
imp 18394 89
imp 18395 89
imp 18389 18396
imp 18397 89
* 1283 1733
s 18399
= 169 18400
imp 18401 89
all 18402
imp 18403 89
* 1 18400
+ 18405 17
= 2050 18406
imp 18407 89
all 18408
imp 18409 89
imp 18410 89
imp 18404 18411
imp 18412 89
* 1300 1733
s 18414
= 7 18415
imp 18416 89
all 18417
imp 18418 89
* 1 18415
+ 18420 5
= 2050 18421
imp 18422 89
all 18423
imp 18424 89
imp 18425 89
imp 18419 18426
imp 18427 89
imp 18428 89
imp 18413 18429
imp 18430 89
imp 18431 89
imp 18398 18432
imp 18433 89
imp 18223 7419
imp 18435 89
imp 18436 89
all 18437
imp 18438 89
imp 1660 18439
imp 1663 18440
all 18441
= 7 861
imp 18443 89
all 18444
imp 18445 89
imp 18446 7480
imp 18447 89
imp 18448 89
all 18449
imp 18450 89
imp 18446 7528
imp 18452 89
imp 18453 89
all 18454
imp 18455 89
imp 18456 89
imp 18451 18457
imp 18458 89
imp 18459 89
all 18460
imp 18461 89
imp 1663 18462
imp 1720 18463
all 18464
all 18465
imp 18466 89
imp 18442 18467
imp 18468 89
imp 18469 89
imp 1662 18470
imp 18471 89
imp 18434 18472
imp 18383 18473
all 18474
all 18475
= 562 1733
imp 18477 89
all 18478
imp 18479 89
imp 18480 7805
all 18481
all 18482
all 18483
spec 18484 112 3732
spec 18476 17 18485
spec 18379 5 18486
spec 18266 1 18487
= 6428 739
imp 18489 89
all 18490
imp 18491 89
= 1019 6228
imp 18493 89
all 18494
imp 18495 89
imp 10942 17902
imp 18496 18497
spec 17915 1725 17916
spec 18498 690 18499
mp 2966 18500 3732
mp 18492 18501 3732
mp 2987 18488 18502
mp 3038 18503 3732
intro 18504
intro 18505
gen 18506
gen 18507
gen 18508
gen 18509
mp 18149 3732 18510
mp 986 18511 3732
intro 18512
mp 18152 18153 18513
intro 18514
mp 18143 18144 18515
intro 18516
mp 18132 18133 18517
intro 18518
intro 18519
intro 18520
intro 18521
gen 18522
gen 18523
gen 18524
gen 18525
gen 18526
gen 18527
gen 18528
mp 3294 17940 18529
intro 18530
= 112 519
imp 18532 89
= 128 690
imp 18534 89
all 18535
imp 18536 89
= 169 11139
imp 18538 89
all 18539
imp 18540 89
imp 8558 1107
imp 18541 18542
all 18543
all 18544
= 169 11255
imp 18546 89
all 18547
imp 18548 89
imp 12760 7576
imp 18549 18550
all 18551
all 18552
= 11613 739
imp 18554 89
all 18555
imp 18556 89
imp 14929 7180
imp 18558 89
imp 18559 89
all 18560
imp 18561 89
imp 4224 18562
imp 4290 18563
all 18564
= 6428 7190
imp 18566 89
all 18567
imp 18568 89
+ 7196 690
= 7195 18570
imp 18571 89
all 18572
imp 18573 89
imp 18574 89
imp 18569 18575
imp 18576 89
imp 18577 7238
imp 18578 89
imp 18579 89
imp 18223 18580
imp 18581 89
imp 18582 89
all 18583
imp 18584 89
imp 18223 7289
imp 18586 89
imp 18587 89
all 18588
imp 18589 89
imp 18590 89
imp 18585 18591
imp 18592 89
imp 18593 89
all 18594
imp 18595 89
imp 4290 18596
imp 18219 18597
all 18598
all 18599
imp 18600 89
imp 18565 18601
imp 18602 89
imp 18603 89
imp 18210 18604
imp 18605 89
imp 14929 3081
imp 18607 89
imp 18608 89
all 18609
imp 18610 89
imp 4224 18611
imp 4290 18612
all 18613
= 6428 3091
imp 18615 89
all 18616
imp 18617 89
+ 3096 690
= 2528 18619
imp 18620 89
all 18621
imp 18622 89
imp 18623 89
imp 18618 18624
imp 18625 89
imp 18626 3138
imp 18627 89
imp 18628 89
imp 18223 18629
imp 18630 89
imp 18631 89
all 18632
imp 18633 89
imp 18223 3189
imp 18635 89
imp 18636 89
all 18637
imp 18638 89
imp 18639 89
imp 18634 18640
imp 18641 89
imp 18642 89
all 18643
imp 18644 89
imp 4290 18645
imp 18219 18646
all 18647
all 18648
imp 18649 89
imp 18614 18650
imp 18651 89
imp 18652 89
imp 18210 18653
imp 18654 89
imp 18606 18655
imp 18557 18656
imp 18553 18657
* 849 1098
= 169 18659
imp 18660 89
all 18661
imp 18662 89
imp 13193 8558
imp 18663 18664
all 18665
all 18666
= 11682 798
imp 18668 89
all 18669
imp 18670 89
imp 1724 7419
imp 18672 89
imp 18673 89
all 18674
imp 18675 89
imp 1660 18676
imp 4731 18677
all 18678
= 6474 7429
imp 18680 89
all 18681
imp 18682 89
+ 7435 739
= 7434 18684
imp 18685 89
all 18686
imp 18687 89
imp 18688 89
imp 18683 18689
imp 18690 89
imp 18691 7477
imp 18692 89
imp 18693 89
imp 18335 18694
imp 18695 89
imp 18696 89
all 18697
imp 18698 89
imp 18335 7528
imp 18700 89
imp 18701 89
all 18702
imp 18703 89
imp 18704 89
imp 18699 18705
imp 18706 89
imp 18707 89
all 18708
imp 18709 89
imp 1663 18710
imp 18331 18711
all 18712
all 18713
imp 18714 89
imp 18679 18715
imp 18716 89
imp 18717 89
imp 18322 18718
imp 18719 89
imp 1724 2519
imp 18721 89
imp 18722 89
all 18723
imp 18724 89
imp 1660 18725
imp 4731 18726
all 18727
= 6474 2530
imp 18729 89
all 18730
imp 18731 89
+ 2536 739
= 2535 18733
imp 18734 89
all 18735
imp 18736 89
imp 18737 89
imp 18732 18738
imp 18739 89
imp 18740 2578
imp 18741 89
imp 18742 89
imp 18335 18743
imp 18744 89
imp 18745 89
all 18746
imp 18747 89
imp 18335 2629
imp 18749 89
imp 18750 89
all 18751
imp 18752 89
imp 18753 89
imp 18748 18754
imp 18755 89
imp 18756 89
all 18757
imp 18758 89
imp 1663 18759
imp 18331 18760
all 18761
all 18762
imp 18763 89
imp 18728 18764
imp 18765 89
imp 18766 89
imp 18322 18767
imp 18768 89
imp 18720 18769
imp 18671 18770
imp 18667 18771
all 18772
* 849 1733
= 169 18774
imp 18775 89
all 18776
imp 18777 89
imp 13220 12760
imp 18778 18779
all 18780
all 18781
+ 519 1
= 18783 861
imp 18784 89
all 18785
imp 18786 89
imp 18223 7674
imp 18788 89
imp 18789 89
all 18790
imp 18791 89
imp 1660 18792
imp 1663 18793
all 18794
imp 18446 7735
imp 18796 89
imp 18797 89
all 18798
imp 18799 89
imp 18446 7783
imp 18801 89
imp 18802 89
all 18803
imp 18804 89
imp 18805 89
imp 18800 18806
imp 18807 89
imp 18808 89
all 18809
imp 18810 89
imp 1663 18811
imp 1720 18812
all 18813
all 18814
imp 18815 89
imp 18795 18816
imp 18817 89
imp 18818 89
imp 1662 18819
imp 18820 89
imp 18223 7180
imp 18822 89
imp 18823 89
all 18824
imp 18825 89
imp 1660 18826
imp 1663 18827
all 18828
imp 18446 7241
imp 18830 89
imp 18831 89
all 18832
imp 18833 89
imp 18446 7289
imp 18835 89
imp 18836 89
all 18837
imp 18838 89
imp 18839 89
imp 18834 18840
imp 18841 89
imp 18842 89
all 18843
imp 18844 89
imp 1663 18845
imp 1720 18846
all 18847
all 18848
imp 18849 89
imp 18829 18850
imp 18851 89
imp 18852 89
imp 1662 18853
imp 18854 89
imp 18821 18855
imp 18787 18856
imp 18782 18857
all 18858
all 18859
* 849 2050
= 169 18861
imp 18862 89
all 18863
imp 18864 89
* 168 7195
s 18866
= 7 18867
imp 18868 89
all 18869
imp 18870 89
* 1 18867
+ 18872 5
= 7434 18873
imp 18874 89
all 18875
imp 18876 89
imp 18877 89
imp 18871 18878
imp 18879 89
imp 18880 13193
imp 18865 18881
all 18882
all 18883
= 128 1098
imp 18885 89
all 18886
imp 18887 89
imp 13764 7549
imp 18888 18889
imp 18884 18890
all 18891
all 18892
all 18893
* 168 7434
s 18895
= 7 18896
imp 18897 89
all 18898
imp 18899 89
* 1 18896
+ 18901 5
= 7689 18902
imp 18903 89
all 18904
imp 18905 89
imp 18906 89
imp 18900 18907
imp 18908 89
imp 18909 13220
imp 854 18910
all 18911
all 18912
imp 14021 7804
imp 1391 18914
imp 18913 18915
all 18916
all 18917
all 18918
all 18919
* 168 7689
s 18921
= 7 18922
imp 18923 89
all 18924
imp 18925 89
* 1 18922
+ 18927 5
= 7892 18928
imp 18929 89
all 18930
imp 18931 89
imp 18932 89
imp 18926 18933
imp 18934 89
= 7434 741
imp 18936 89
all 18937
imp 18938 89
imp 18939 89
imp 738 18940
imp 18941 89
imp 18935 18942
imp 854 18943
all 18944
all 18945
= 7434 1853
imp 18947 89
all 18948
imp 18949 89
imp 18950 89
imp 1852 18951
imp 18952 89
= 7434 1865
imp 18954 89
all 18955
imp 18956 89
imp 18957 89
imp 1864 18958
imp 18959 89
= 7434 1877
imp 18961 89
all 18962
imp 18963 89
imp 18964 89
imp 1876 18965
imp 18966 89
imp 18967 89
imp 18960 18968
imp 18969 89
imp 18970 89
imp 18953 18971
imp 18972 89
imp 18973 89
imp 1667 18974
imp 18975 89
imp 18976 89
all 18977
imp 18978 89
imp 1660 18979
imp 1663 18980
all 18981
= 7892 1904
imp 18983 89
all 18984
imp 18985 89
imp 18986 89
imp 1903 18987
imp 18988 89
= 7892 1550
imp 18990 89
all 18991
imp 18992 89
imp 18993 89
imp 1548 18994
imp 18995 89
= 7892 1565
imp 18997 89
all 18998
imp 18999 89
imp 19000 89
imp 1563 19001
imp 19002 89
imp 19003 89
imp 18996 19004
imp 19005 89
imp 19006 89
imp 18989 19007
imp 19008 89
imp 19009 89
imp 1724 19010
imp 19011 89
imp 19012 89
all 19013
imp 19014 89
= 7892 1535
imp 19016 89
all 19017
imp 19018 89
imp 19019 89
imp 1533 19020
imp 19021 89
= 7892 1924
imp 19023 89
all 19024
imp 19025 89
imp 19026 89
imp 1923 19027
imp 19028 89
= 7892 1936
imp 19030 89
all 19031
imp 19032 89
imp 19033 89
imp 1935 19034
imp 19035 89
imp 19036 89
imp 19029 19037
imp 19038 89
imp 19039 89
imp 19022 19040
imp 19041 89
imp 19042 89
imp 1724 19043
imp 19044 89
imp 19045 89
all 19046
imp 19047 89
imp 19048 89
imp 19015 19049
imp 19050 89
imp 19051 89
all 19052
imp 19053 89
imp 1663 19054
imp 1720 19055
all 19056
all 19057
imp 19058 89
imp 18982 19059
imp 19060 89
imp 19061 89
imp 1662 19062
imp 19063 89
imp 14387 19064
imp 1391 19065
imp 18946 19066
all 19067
all 19068
all 19069
all 19070
all 19071
* 168 7892
s 19073
= 7 19074
imp 19075 89
all 19076
imp 19077 89
* 1 19074
+ 19079 5
= 13906 19080
imp 19081 89
all 19082
imp 19083 89
imp 19084 89
imp 19078 19085
imp 19086 89
imp 19087 748
imp 854 19088
all 19089
all 19090
= 169 13901
imp 19092 89
all 19093
imp 19094 89
+ 13907 17
= 13906 19096
imp 19097 89
all 19098
imp 19099 89
imp 19100 89
imp 19095 19101
imp 19102 89
= 1680 13917
imp 19104 89
all 19105
imp 19106 89
+ 13922 51
= 13906 19108
imp 19109 89
all 19110
imp 19111 89
imp 19112 89
imp 19107 19113
imp 19114 89
= 665 13932
imp 19116 89
all 19117
imp 19118 89
+ 13937 112
= 13906 19120
imp 19121 89
all 19122
imp 19123 89
imp 19124 89
imp 19119 19125
imp 19126 89
imp 19127 89
imp 19115 19128
imp 19129 89
imp 19130 89
imp 19103 19131
imp 19132 89
imp 19133 89
imp 1667 19134
imp 19135 89
imp 19136 89
all 19137
imp 19138 89
imp 1660 19139
imp 1663 19140
all 19141
* 1397 14272
s 19143
= 1726 19144
imp 19145 89
all 19146
imp 19147 89
* 1 19144
+ 19149 519
= 14476 19150
imp 19151 89
all 19152
imp 19153 89
imp 19154 89
imp 19148 19155
imp 19156 89
* 1414 14272
s 19158
= 665 19159
imp 19160 89
all 19161
imp 19162 89
* 1 19159
+ 19164 112
= 14476 19165
imp 19166 89
all 19167
imp 19168 89
imp 19169 89
imp 19163 19170
imp 19171 89
* 1431 14272
s 19173
= 169 19174
imp 19175 89
all 19176
imp 19177 89
* 1 19174
+ 19179 17
= 14476 19180
imp 19181 89
all 19182
imp 19183 89
imp 19184 89
imp 19178 19185
imp 19186 89
imp 19187 89
imp 19172 19188
imp 19189 89
imp 19190 89
imp 19157 19191
imp 19192 89
imp 19193 89
imp 1724 19194
imp 19195 89
imp 19196 89
all 19197
imp 19198 89
= 562 19144
imp 19200 89
all 19201
imp 19202 89
+ 19149 127
= 14476 19204
imp 19205 89
all 19206
imp 19207 89
imp 19208 89
imp 19203 19209
imp 19210 89
= 169 19159
imp 19212 89
all 19213
imp 19214 89
+ 19164 17
= 14476 19216
imp 19217 89
all 19218
imp 19219 89
imp 19220 89
imp 19215 19221
imp 19222 89
= 1019 19174
imp 19224 89
all 19225
imp 19226 89
+ 19179 364
= 14476 19228
imp 19229 89
all 19230
imp 19231 89
imp 19232 89
imp 19227 19233
imp 19234 89
imp 19235 89
imp 19223 19236
imp 19237 89
imp 19238 89
imp 19211 19239
imp 19240 89
imp 19241 89
imp 1724 19242
imp 19243 89
imp 19244 89
all 19245
imp 19246 89
imp 19247 89
imp 19199 19248
imp 19249 89
imp 19250 89
all 19251
imp 19252 89
imp 1663 19253
imp 1720 19254
all 19255
all 19256
imp 19257 89
imp 19142 19258
imp 19259 89
imp 19260 89
imp 1662 19261
imp 19262 89
imp 19263 1971
imp 1391 19264
imp 19091 19265
all 19266
all 19267
all 19268
all 19269
all 19270
all 19271
= 14272 863
imp 19273 89
all 19274
imp 19275 89
imp 19276 89
imp 860 19277
imp 19278 89
imp 19279 748
imp 854 19280
all 19281
all 19282
= 14272 1672
imp 19284 89
all 19285
imp 19286 89
imp 19287 89
imp 1671 19288
imp 19289 89
= 14272 1685
imp 19291 89
all 19292
imp 19293 89
imp 19294 89
imp 1684 19295
imp 19296 89
= 14272 1697
imp 19298 89
all 19299
imp 19300 89
imp 19301 89
imp 1696 19302
imp 19303 89
imp 19304 89
imp 19297 19305
imp 19306 89
imp 19307 89
imp 19290 19308
imp 19309 89
imp 19310 89
imp 1667 19311
imp 19312 89
imp 19313 89
all 19314
imp 19315 89
imp 1660 19316
imp 1663 19317
all 19318
v n24
= 19320 1735
imp 19321 89
all 19322
imp 19323 89
imp 19324 89
imp 1732 19325
imp 19326 89
= 19320 1750
imp 19328 89
all 19329
imp 19330 89
imp 19331 89
imp 1748 19332
imp 19333 89
= 19320 1765
imp 19335 89
all 19336
imp 19337 89
imp 19338 89
imp 1763 19339
imp 19340 89
imp 19341 89
imp 19334 19342
imp 19343 89
imp 19344 89
imp 19327 19345
imp 19346 89
imp 19347 89
imp 1724 19348
imp 19349 89
imp 19350 89
all 19351
imp 19352 89
= 19320 1789
imp 19354 89
all 19355
imp 19356 89
imp 19357 89
imp 1788 19358
imp 19359 89
= 19320 1801
imp 19361 89
all 19362
imp 19363 89
imp 19364 89
imp 1800 19365
imp 19366 89
= 19320 1813
imp 19368 89
all 19369
imp 19370 89
imp 19371 89
imp 1812 19372
imp 19373 89
imp 19374 89
imp 19367 19375
imp 19376 89
imp 19377 89
imp 19360 19378
imp 19379 89
imp 19380 89
imp 1724 19381
imp 19382 89
imp 19383 89
all 19384
imp 19385 89
imp 19386 89
imp 19353 19387
imp 19388 89
imp 19389 89
all 19390
imp 19391 89
imp 1663 19392
imp 1720 19393
all 19394
all 19395
imp 19396 89
imp 19319 19397
imp 19398 89
imp 19399 89
imp 1662 19400
imp 19401 89
imp 19402 1971
imp 1391 19403
imp 19283 19404
all 19405
all 19406
all 19407
all 19408
all 19409
all 19410
all 19411
spec 1982 861 3732
spec 19412 798 19413
spec 19272 739 19414
spec 19072 690 19415
spec 18920 519 19416
spec 18894 112 19417
spec 18860 17 19418
spec 18773 5 19419
spec 18658 1 19420
mp 18545 19421 3732
= 128 561
imp 19423 89
all 19424
imp 19425 89
= 11613 563
imp 19427 89
all 19428
imp 19429 89
= 11613 5
imp 19431 89
all 19432
imp 19433 89
imp 17902 19434
imp 19430 19435
= 11682 17
imp 19437 89
all 19438
imp 19439 89
= 11682 5
imp 19441 89
all 19442
imp 19443 89
imp 108 19444
imp 19440 19445
all 19446
spec 125 112 3732
spec 19447 222 19448
spec 19436 519 19449
spec 102 112 3732
mp 19426 19450 19451
mp 2782 19452 3732
mp 18537 19422 19453
= 1019 739
imp 19455 89
all 19456
imp 19457 89
* 8278 1098
s 19459
= 562 19460
imp 19461 89
all 19462
imp 19463 89
* 1 19460
+ 19465 127
= 1733 19466
imp 19467 89
all 19468
imp 19469 89
imp 19470 89
imp 19464 19471
imp 19472 89
* 8295 1098
s 19474
= 665 19475
imp 19476 89
all 19477
imp 19478 89
* 1 19475
+ 19480 112
= 1733 19481
imp 19482 89
all 19483
imp 19484 89
imp 19485 89
imp 19479 19486
imp 19487 89
* 8312 1098
s 19489
= 7 19490
imp 19491 89
all 19492
imp 19493 89
* 1 19490
+ 19495 5
= 1733 19496
imp 19497 89
all 19498
imp 19499 89
imp 19500 89
imp 19494 19501
imp 19502 89
imp 19503 89
imp 19488 19504
imp 19505 89
imp 19506 89
imp 19473 19507
imp 19508 89
imp 19509 18606
imp 19458 19510
= 1265 798
imp 19512 89
all 19513
imp 19514 89
* 1021 1733
s 19516
= 1019 19517
imp 19518 89
all 19519
imp 19520 89
* 1 19517
+ 19522 364
= 2050 19523
imp 19524 89
all 19525
imp 19526 89
imp 19527 89
imp 19521 19528
imp 19529 89
* 1038 1733
s 19531
= 169 19532
imp 19533 89
all 19534
imp 19535 89
* 1 19532
+ 19537 17
= 2050 19538
imp 19539 89
all 19540
imp 19541 89
imp 19542 89
imp 19536 19543
imp 19544 89
* 1055 1733
s 19546
= 7 19547
imp 19548 89
all 19549
imp 19550 89
* 1 19547
+ 19552 5
= 2050 19553
imp 19554 89
all 19555
imp 19556 89
imp 19557 89
imp 19551 19558
imp 19559 89
imp 19560 89
imp 19545 19561
imp 19562 89
imp 19563 89
imp 19530 19564
imp 19565 89
imp 19566 18720
imp 19515 19567
all 19568
= 1726 861
imp 19570 89
all 19571
imp 19572 89
* 1266 2050
s 19574
= 665 19575
imp 19576 89
all 19577
imp 19578 89
* 1 19575
+ 19580 112
= 2528 19581
imp 19582 89
all 19583
imp 19584 89
imp 19585 89
imp 19579 19586
imp 19587 89
* 1283 2050
s 19589
= 169 19590
imp 19591 89
all 19592
imp 19593 89
* 1 19590
+ 19595 17
= 2528 19596
imp 19597 89
all 19598
imp 19599 89
imp 19600 89
imp 19594 19601
imp 19602 89
* 1300 2050
s 19604
= 7 19605
imp 19606 89
all 19607
imp 19608 89
* 1 19605
+ 19610 5
= 2528 19611
imp 19612 89
all 19613
imp 19614 89
imp 19615 89
imp 19609 19616
imp 19617 89
imp 19618 89
imp 19603 19619
imp 19620 89
imp 19621 89
imp 19588 19622
imp 19623 89
imp 19624 18821
imp 19573 19625
all 19626
all 19627
= 562 1098
imp 19629 89
all 19630
imp 19631 89
imp 19632 13765
all 19633
all 19634
all 19635
spec 19636 112 3732
spec 19628 17 19637
spec 19569 5 19638
spec 19511 1 19639
mp 2782 19640 3732
* 8278 798
s 19642
= 562 19643
imp 19644 89
all 19645
imp 19646 89
* 1 19643
+ 19648 127
= 861 19649
imp 19650 89
all 19651
imp 19652 89
imp 19653 89
imp 19647 19654
imp 19655 89
* 8295 798
s 19657
= 665 19658
imp 19659 89
all 19660
imp 19661 89
* 1 19658
+ 19663 112
= 861 19664
imp 19665 89
all 19666
imp 19667 89
imp 19668 89
imp 19662 19669
imp 19670 89
* 8312 798
s 19672
= 7 19673
imp 19674 89
all 19675
imp 19676 89
* 1 19673
+ 19678 5
= 861 19679
imp 19680 89
all 19681
imp 19682 89
imp 19683 89
imp 19677 19684
imp 19685 89
imp 19686 89
imp 19671 19687
imp 19688 89
imp 19689 89
imp 19656 19690
imp 19691 89
imp 19692 19509
imp 19458 19693
imp 18553 19694
* 1021 861
s 19696
= 1019 19697
imp 19698 89
all 19699
imp 19700 89
* 1 19697
+ 19702 364
= 1098 19703
imp 19704 89
all 19705
imp 19706 89
imp 19707 89
imp 19701 19708
imp 19709 89
* 1038 861
s 19711
= 169 19712
imp 19713 89
all 19714
imp 19715 89
* 1 19712
+ 19717 17
= 1098 19718
imp 19719 89
all 19720
imp 19721 89
imp 19722 89
imp 19716 19723
imp 19724 89
* 1055 861
s 19726
= 7 19727
imp 19728 89
all 19729
imp 19730 89
* 1 19727
+ 19732 5
= 1098 19733
imp 19734 89
all 19735
imp 19736 89
imp 19737 89
imp 19731 19738
imp 19739 89
imp 19740 89
imp 19725 19741
imp 19742 89
imp 19743 89
imp 19710 19744
imp 19745 89
imp 19746 19566
imp 19515 19747
imp 18667 19748
all 19749
* 1266 1098
s 19751
= 665 19752
imp 19753 89
all 19754
imp 19755 89
* 1 19752
+ 19757 112
= 1733 19758
imp 19759 89
all 19760
imp 19761 89
imp 19762 89
imp 19756 19763
imp 19764 89
* 1283 1098
s 19766
= 169 19767
imp 19768 89
all 19769
imp 19770 89
* 1 19767
+ 19772 17
= 1733 19773
imp 19774 89
all 19775
imp 19776 89
imp 19777 89
imp 19771 19778
imp 19779 89
* 1300 1098
s 19781
= 7 19782
imp 19783 89
all 19784
imp 19785 89
* 1 19782
+ 19787 5
= 1733 19788
imp 19789 89
all 19790
imp 19791 89
imp 19792 89
imp 19786 19793
imp 19794 89
imp 19795 89
imp 19780 19796
imp 19797 89
imp 19798 89
imp 19765 19799
imp 19800 89
imp 19801 19624
imp 19573 19802
imp 18782 19803
all 19804
all 19805
imp 7376 13592
imp 19632 19807
imp 18884 19808
all 19809
all 19810
all 19811
imp 7631 13848
imp 878 19813
imp 18913 19814
all 19815
all 19816
all 19817
all 19818
= 2535 943
imp 19820 89
all 19821
imp 19822 89
imp 19823 89
imp 941 19824
imp 19825 89
= 2535 958
imp 19827 89
all 19828
imp 19829 89
imp 19830 89
imp 956 19831
imp 19832 89
= 2535 973
imp 19834 89
all 19835
imp 19836 89
imp 19837 89
imp 971 19838
imp 19839 89
imp 19840 89
imp 19833 19841
imp 19842 89
imp 19843 89
imp 19826 19844
imp 19845 89
imp 19846 14214
imp 878 19847
imp 18946 19848
all 19849
all 19850
all 19851
all 19852
all 19853
* 880 7434
s 19855
= 665 19856
imp 19857 89
all 19858
imp 19859 89
* 1 19856
+ 19861 112
= 7689 19862
imp 19863 89
all 19864
imp 19865 89
imp 19866 89
imp 19860 19867
imp 19868 89
* 897 7434
s 19870
= 169 19871
imp 19872 89
all 19873
imp 19874 89
* 1 19871
+ 19876 17
= 7689 19877
imp 19878 89
all 19879
imp 19880 89
imp 19881 89
imp 19875 19882
imp 19883 89
* 914 7434
s 19885
= 7 19886
imp 19887 89
all 19888
imp 19889 89
* 1 19886
+ 19891 5
= 7689 19892
imp 19893 89
all 19894
imp 19895 89
imp 19896 89
imp 19890 19897
imp 19898 89
imp 19899 89
imp 19884 19900
imp 19901 89
imp 19902 89
imp 19869 19903
imp 19904 89
imp 986 19905
imp 878 19906
imp 19091 19907
all 19908
all 19909
all 19910
all 19911
all 19912
all 19913
= 7892 888
imp 19915 89
all 19916
imp 19917 89
imp 19918 89
imp 886 19919
imp 19920 89
= 7892 905
imp 19922 89
all 19923
imp 19924 89
imp 19925 89
imp 903 19926
imp 19927 89
= 7892 922
imp 19929 89
all 19930
imp 19931 89
imp 19932 89
imp 920 19933
imp 19934 89
imp 19935 89
imp 19928 19936
imp 19937 89
imp 19938 89
imp 19921 19939
imp 19940 89
imp 986 19941
imp 878 19942
imp 19283 19943
all 19944
all 19945
all 19946
all 19947
all 19948
all 19949
all 19950
spec 1009 861 3732
spec 19951 798 19952
spec 19914 739 19953
spec 19854 690 19954
spec 19819 519 19955
spec 19812 112 19956
spec 19806 17 19957
spec 19750 5 19958
spec 19695 1 19959
mp 18545 19960 3732
mp 2782 19961 3732
mp 1179 19962 3732
mp 2476 19641 19963
mp 2650 19454 19964
intro 19965
imp 17696 89
imp 19967 17902
imp 19434 19968
spec 210 112 3732
spec 19969 519 19970
= 1019 6
imp 19972 89
all 19973
imp 19974 89
imp 19975 19434
spec 306 112 3732
spec 19976 519 19977
mp 2966 19978 3732
mp 18537 19971 19979
mp 18533 19980 3732
mp 2782 19966 19981
mp 2165 3732 19982
intro 19983
= 665 12977
imp 19985 89
all 19986
imp 19987 89
+ 12982 112
= 798 19989
imp 19990 89
all 19991
imp 19992 89
imp 19993 89
imp 19988 19994
imp 19995 89
imp 19996 13024
imp 19997 89
= 17 512
= 5 364
= 1 127
imp 20001 89
imp 20000 20002
imp 20003 89
imp 20004 89
imp 19999 20005
imp 20006 89
subst 17308 1 127 3732 17328
imp 4224 4731
= 5 0
= 6428 1759
imp 20011 89
all 20012
imp 20013 89
+ 1764 690
= 1733 20015
imp 20016 89
all 20017
imp 20018 89
imp 20019 89
imp 20014 20020
imp 20021 89
imp 20022 89
imp 3062 20023
imp 20024 89
imp 20025 89
imp 3050 20026
imp 20027 89
imp 20028 89
imp 14929 20029
imp 20030 89
imp 20031 89
all 20032
imp 20033 89
imp 20010 20034
imp 4290 20035
all 20036
= 17 193
= 6595 3121
imp 20039 89
all 20040
imp 20041 89
+ 3126 798
= 2528 20043
imp 20044 89
all 20045
imp 20046 89
imp 20047 89
imp 20042 20048
imp 20049 89
imp 20050 89
imp 3170 20051
imp 20052 89
imp 20053 89
imp 3158 20054
imp 20055 89
imp 20056 89
imp 18223 20057
imp 20058 89
imp 20059 89
all 20060
imp 20061 89
imp 20062 89
imp 18634 20063
imp 20064 89
imp 20065 89
all 20066
imp 20067 89
imp 20038 20068
imp 18219 20069
all 20070
all 20071
imp 20072 89
imp 20037 20073
imp 20074 89
imp 20075 89
imp 20009 20076
imp 20077 89
subst 17769 5 364 3732 17771
= 364 1264
imp 191 20080
= 519 0
imp 20082 20034
imp 194 20083
all 20084
= 17 6
= 690 193
= 1019 3091
imp 20088 89
all 20089
imp 20090 89
+ 3096 364
= 2528 20092
imp 20093 89
all 20094
imp 20095 89
imp 20096 89
imp 20091 20097
imp 20098 89
imp 20099 3138
imp 20100 89
imp 20101 89
imp 18223 20102
imp 20103 89
imp 20104 89
all 20105
imp 20106 89
imp 20107 20063
imp 20108 89
imp 20109 89
all 20110
imp 20111 89
imp 20087 20112
imp 20086 20113
all 20114
all 20115
imp 20116 89
imp 20085 20117
imp 20118 89
imp 20119 89
imp 20081 20120
imp 20121 89
= 1 112
refl 17
law 20124
subst 20123 17 512 3732 20125
imp 20082 20080
imp 423 20029
imp 20128 89
imp 20129 89
all 20130
imp 20131 89
imp 20082 20132
imp 20087 20133
all 20134
= 739 6
= 9206 3091
imp 20137 89
all 20138
imp 20139 89
+ 3096 1098
= 2528 20141
imp 20142 89
all 20143
imp 20144 89
imp 20145 89
imp 20140 20146
imp 20147 89
imp 20148 3138
imp 20149 89
imp 20150 89
imp 1395 20151
imp 20152 89
imp 20153 89
all 20154
imp 20155 89
imp 1395 20057
imp 20157 89
imp 20158 89
all 20159
imp 20160 89
imp 20161 89
imp 20156 20162
imp 20163 89
imp 20164 89
all 20165
imp 20166 89
imp 20087 20167
imp 20136 20168
all 20169
all 20170
imp 20171 89
imp 20135 20172
imp 20173 89
imp 20174 89
imp 20127 20175
imp 20176 89
refl 112
law 20178
subst 20001 112 519 3732 20179
subst 20177 519 112 20180 3732
subst 20122 512 17 20126 20181
subst 20078 364 5 20079 20182
subst 18655 127 1 20008 20183
intro 20184
mp 20001 3732 3732
intro 20186
intro 20187
mp 20003 3732 20188
intro 20189
dne 20190
mp 20001 20185 20191
intro 20192
mp 20000 3732 3732
intro 20194
intro 20195
mp 20003 3732 20196
intro 20197
dne 20198
mp 20000 20193 20199
intro 20200
mp 20004 3732 3732
intro 20202
intro 20203
mp 20006 3732 20204
intro 20205
dne 20206
mp 20004 20201 20207
intro 20208
mp 19999 3732 3732
intro 20210
intro 20211
mp 20006 3732 20212
intro 20213
dne 20214
mp 19999 20209 20215
intro 20216
= 1726 12977
imp 20218 89
all 20219
imp 20220 89
+ 12982 519
= 798 20222
imp 20223 89
all 20224
imp 20225 89
imp 20226 89
imp 20221 20227
imp 20228 89
= 1265 12992
imp 20230 89
all 20231
imp 20232 89
+ 12997 512
= 798 20234
imp 20235 89
all 20236
imp 20237 89
imp 20238 89
imp 20233 20239
imp 20240 89
= 1019 13007
imp 20242 89
all 20243
imp 20244 89
+ 13012 364
= 798 20246
imp 20247 89
all 20248
imp 20249 89
imp 20250 89
imp 20245 20251
imp 20252 89
imp 20253 89
imp 20241 20254
imp 20255 89
imp 20256 89
imp 20229 20257
imp 20258 89
= 562 13070
imp 20260 89
all 20261
imp 20262 89
+ 13075 127
= 861 20264
imp 20265 89
all 20266
imp 20267 89
imp 20268 89
imp 20263 20269
imp 20270 89
= 665 13085
imp 20272 89
all 20273
imp 20274 89
+ 13090 112
= 861 20276
imp 20277 89
all 20278
imp 20279 89
imp 20280 89
imp 20275 20281
imp 20282 89
= 169 13100
imp 20284 89
all 20285
imp 20286 89
+ 13105 17
= 861 20288
imp 20289 89
all 20290
imp 20291 89
imp 20292 89
imp 20287 20293
imp 20294 89
imp 20295 89
imp 20283 20296
imp 20297 89
imp 20298 89
imp 20271 20299
imp 20300 89
= 6428 13070
imp 20302 89
all 20303
imp 20304 89
+ 13075 690
= 861 20306
imp 20307 89
all 20308
imp 20309 89
imp 20310 89
imp 20305 20311
imp 20312 89
= 1726 13085
imp 20314 89
all 20315
imp 20316 89
+ 13090 519
= 861 20318
imp 20319 89
all 20320
imp 20321 89
imp 20322 89
imp 20317 20323
imp 20324 89
imp 20325 13114
imp 20326 89
imp 20327 89
imp 20313 20328
imp 20329 89
imp 19999 187
imp 20331 89
imp 20332 89
imp 18532 20333
imp 20334 89
imp 20330 20335
imp 20301 20336
* 11140 861
s 20338
= 1019 20339
imp 20340 89
all 20341
imp 20342 89
* 1 20339
+ 20344 364
= 1098 20345
imp 20346 89
all 20347
imp 20348 89
imp 20349 89
imp 20343 20350
imp 20351 89
* 11157 861
s 20353
= 562 20354
imp 20355 89
all 20356
imp 20357 89
* 1 20354
+ 20359 127
= 1098 20360
imp 20361 89
all 20362
imp 20363 89
imp 20364 89
imp 20358 20365
imp 20366 89
* 11174 861
s 20368
= 665 20369
imp 20370 89
all 20371
imp 20372 89
* 1 20369
+ 20374 112
= 1098 20375
imp 20376 89
all 20377
imp 20378 89
imp 20379 89
imp 20373 20380
imp 20381 89
imp 20382 89
imp 20367 20383
imp 20384 89
imp 20385 89
imp 20352 20386
imp 20387 89
= 6474 20339
imp 20389 89
all 20390
imp 20391 89
+ 20344 739
= 1098 20393
imp 20394 89
all 20395
imp 20396 89
imp 20397 89
imp 20392 20398
imp 20399 89
= 169 20354
imp 20401 89
all 20402
imp 20403 89
+ 20359 17
= 1098 20405
imp 20406 89
all 20407
imp 20408 89
imp 20409 89
imp 20404 20410
imp 20411 89
= 7 20369
imp 20413 89
all 20414
imp 20415 89
+ 20374 5
= 1098 20417
imp 20418 89
all 20419
imp 20420 89
imp 20421 89
imp 20416 20422
imp 20423 89
imp 20424 89
imp 20412 20425
imp 20426 89
imp 20427 89
imp 20400 20428
imp 20429 89
= 127 690
= 112 5
imp 17307 89
imp 20432 20433
imp 20434 89
imp 20435 89
imp 20431 20436
imp 20437 89
imp 20430 20438
imp 20388 20439
all 20440
* 11256 1098
s 20442
= 1265 20443
imp 20444 89
all 20445
imp 20446 89
* 1 20443
+ 20448 512
= 1733 20449
imp 20450 89
all 20451
imp 20452 89
imp 20453 89
imp 20447 20454
imp 20455 89
* 11273 1098
s 20457
= 1019 20458
imp 20459 89
all 20460
imp 20461 89
* 1 20458
+ 20463 364
= 1733 20464
imp 20465 89
all 20466
imp 20467 89
imp 20468 89
imp 20462 20469
imp 20470 89
* 11290 1098
s 20472
= 562 20473
imp 20474 89
all 20475
imp 20476 89
* 1 20473
+ 20478 127
= 1733 20479
imp 20480 89
all 20481
imp 20482 89
imp 20483 89
imp 20477 20484
imp 20485 89
imp 20486 89
imp 20471 20487
imp 20488 89
imp 20489 89
imp 20456 20490
imp 20491 89
= 665 20443
imp 20493 89
all 20494
imp 20495 89
+ 20448 112
= 1733 20497
imp 20498 89
all 20499
imp 20500 89
imp 20501 89
imp 20496 20502
imp 20503 89
= 169 20458
imp 20505 89
all 20506
imp 20507 89
+ 20463 17
= 1733 20509
imp 20510 89
all 20511
imp 20512 89
imp 20513 89
imp 20508 20514
imp 20515 89
= 7 20473
imp 20517 89
all 20518
imp 20519 89
+ 20478 5
= 1733 20521
imp 20522 89
all 20523
imp 20524 89
imp 20525 89
imp 20520 20526
imp 20527 89
imp 20528 89
imp 20516 20529
imp 20530 89
imp 20531 89
imp 20504 20532
imp 20533 89
imp 20534 1372
imp 20492 20535
all 20536
all 20537
s 18659
* 20539 1733
s 20540
= 1726 20541
imp 20542 89
all 20543
imp 20544 89
* 1 20541
+ 20546 519
= 2050 20547
imp 20548 89
all 20549
imp 20550 89
imp 20551 89
imp 20545 20552
imp 20553 89
+ 18659 51
s 20555
* 20556 1733
s 20557
= 1265 20558
imp 20559 89
all 20560
imp 20561 89
* 1 20558
+ 20563 512
= 2050 20564
imp 20565 89
all 20566
imp 20567 89
imp 20568 89
imp 20562 20569
imp 20570 89
+ 18659 848
s 20572
* 20573 1733
s 20574
= 562 20575
imp 20576 89
all 20577
imp 20578 89
* 1 20575
+ 20580 127
= 2050 20581
imp 20582 89
all 20583
imp 20584 89
imp 20585 89
imp 20579 20586
imp 20587 89
imp 20588 89
imp 20571 20589
imp 20590 89
imp 20591 89
imp 20554 20592
imp 20593 89
= 665 20541
imp 20595 89
all 20596
imp 20597 89
+ 20546 112
= 2050 20599
imp 20600 89
all 20601
imp 20602 89
imp 20603 89
imp 20598 20604
imp 20605 89
= 169 20558
imp 20607 89
all 20608
imp 20609 89
+ 20563 17
= 2050 20611
imp 20612 89
all 20613
imp 20614 89
imp 20615 89
imp 20610 20616
imp 20617 89
= 7 20575
imp 20619 89
all 20620
imp 20621 89
+ 20580 5
= 2050 20623
imp 20624 89
all 20625
imp 20626 89
imp 20627 89
imp 20622 20628
imp 20629 89
imp 20630 89
imp 20618 20631
imp 20632 89
imp 20633 89
imp 20606 20634
imp 20635 89
= 512 17
= 364 5
imp 20638 1367
imp 20639 89
imp 20640 89
imp 20637 20641
imp 20642 89
imp 20636 20643
imp 20594 20644
all 20645
all 20646
all 20647
s 18774
* 20649 2050
s 20650
= 6428 20651
imp 20652 89
all 20653
imp 20654 89
* 1 20651
+ 20656 690
= 2528 20657
imp 20658 89
all 20659
imp 20660 89
imp 20661 89
imp 20655 20662
imp 20663 89
+ 18774 51
s 20665
* 20666 2050
s 20667
= 1019 20668
imp 20669 89
all 20670
imp 20671 89
* 1 20668
+ 20673 364
= 2528 20674
imp 20675 89
all 20676
imp 20677 89
imp 20678 89
imp 20672 20679
imp 20680 89
+ 18774 848
s 20682
* 20683 2050
s 20684
= 562 20685
imp 20686 89
all 20687
imp 20688 89
* 1 20685
+ 20690 127
= 2528 20691
imp 20692 89
all 20693
imp 20694 89
imp 20695 89
imp 20689 20696
imp 20697 89
imp 20698 89
imp 20681 20699
imp 20700 89
imp 20701 89
imp 20664 20702
imp 20703 89
= 665 20651
imp 20705 89
all 20706
imp 20707 89
+ 20656 112
= 2528 20709
imp 20710 89
all 20711
imp 20712 89
imp 20713 89
imp 20708 20714
imp 20715 89
= 169 20668
imp 20717 89
all 20718
imp 20719 89
+ 20673 17
= 2528 20721
imp 20722 89
all 20723
imp 20724 89
imp 20725 89
imp 20720 20726
imp 20727 89
= 7 20685
imp 20729 89
all 20730
imp 20731 89
+ 20690 5
= 2528 20733
imp 20734 89
all 20735
imp 20736 89
imp 20737 89
imp 20732 20738
imp 20739 89
imp 20740 89
imp 20728 20741
imp 20742 89
imp 20743 89
imp 20716 20744
imp 20745 89
= 519 17
imp 20747 1370
imp 20748 89
imp 20746 20749
imp 20704 20750
all 20751
all 20752
all 20753
all 20754
s 18861
* 20756 2528
s 20757
= 1265 20758
imp 20759 89
all 20760
imp 20761 89
* 1 20758
+ 20763 512
= 2535 20764
imp 20765 89
all 20766
imp 20767 89
imp 20768 89
imp 20762 20769
imp 20770 89
+ 18861 51
s 20772
* 20773 2528
s 20774
= 1019 20775
imp 20776 89
all 20777
imp 20778 89
* 1 20775
+ 20780 364
= 2535 20781
imp 20782 89
all 20783
imp 20784 89
imp 20785 89
imp 20779 20786
imp 20787 89
+ 18861 848
s 20789
* 20790 2528
s 20791
= 562 20792
imp 20793 89
all 20794
imp 20795 89
* 1 20792
+ 20797 127
= 2535 20798
imp 20799 89
all 20800
imp 20801 89
imp 20802 89
imp 20796 20803
imp 20804 89
imp 20805 89
imp 20788 20806
imp 20807 89
imp 20808 89
imp 20771 20809
imp 20810 89
= 665 20758
imp 20812 89
all 20813
imp 20814 89
+ 20763 112
= 2535 20816
imp 20817 89
all 20818
imp 20819 89
imp 20820 89
imp 20815 20821
imp 20822 89
= 169 20775
imp 20824 89
all 20825
imp 20826 89
+ 20780 17
= 2535 20828
imp 20829 89
all 20830
imp 20831 89
imp 20832 89
imp 20827 20833
imp 20834 89
= 7 20792
imp 20836 89
all 20837
imp 20838 89
+ 20797 5
= 2535 20840
imp 20841 89
all 20842
imp 20843 89
imp 20844 89
imp 20839 20845
imp 20846 89
imp 20847 89
imp 20835 20848
imp 20849 89
imp 20850 89
imp 20823 20851
imp 20852 89
imp 20853 1372
imp 20811 20854
all 20855
all 20856
all 20857
all 20858
all 20859
* 1266 2535
s 20861
= 1265 20862
imp 20863 89
all 20864
imp 20865 89
* 1 20862
+ 20867 512
= 7195 20868
imp 20869 89
all 20870
imp 20871 89
imp 20872 89
imp 20866 20873
imp 20874 89
* 1283 2535
s 20876
= 1019 20877
imp 20878 89
all 20879
imp 20880 89
* 1 20877
+ 20882 364
= 7195 20883
imp 20884 89
all 20885
imp 20886 89
imp 20887 89
imp 20881 20888
imp 20889 89
* 1300 2535
s 20891
= 562 20892
imp 20893 89
all 20894
imp 20895 89
* 1 20892
+ 20897 127
= 7195 20898
imp 20899 89
all 20900
imp 20901 89
imp 20902 89
imp 20896 20903
imp 20904 89
imp 20905 89
imp 20890 20906
imp 20907 89
imp 20908 89
imp 20875 20909
imp 20910 89
= 665 20862
imp 20912 89
all 20913
imp 20914 89
+ 20867 112
= 7195 20916
imp 20917 89
all 20918
imp 20919 89
imp 20920 89
imp 20915 20921
imp 20922 89
= 169 20877
imp 20924 89
all 20925
imp 20926 89
+ 20882 17
= 7195 20928
imp 20929 89
all 20930
imp 20931 89
imp 20932 89
imp 20927 20933
imp 20934 89
= 7 20892
imp 20936 89
all 20937
imp 20938 89
+ 20897 5
= 7195 20940
imp 20941 89
all 20942
imp 20943 89
imp 20944 89
imp 20939 20945
imp 20946 89
imp 20947 89
imp 20935 20948
imp 20949 89
imp 20950 89
imp 20923 20951
imp 20952 89
imp 20953 1372
imp 20911 20954
all 20955
all 20956
all 20957
all 20958
all 20959
all 20960
= 7434 1274
imp 20962 89
all 20963
imp 20964 89
imp 20965 89
imp 1272 20966
imp 20967 89
= 7434 1291
imp 20969 89
all 20970
imp 20971 89
imp 20972 89
imp 1289 20973
imp 20974 89
= 7434 1308
imp 20976 89
all 20977
imp 20978 89
imp 20979 89
imp 1306 20980
imp 20981 89
imp 20982 89
imp 20975 20983
imp 20984 89
imp 20985 89
imp 20968 20986
imp 20987 89
= 7434 1326
imp 20989 89
all 20990
imp 20991 89
imp 20992 89
imp 1325 20993
imp 20994 89
= 7434 1338
imp 20996 89
all 20997
imp 20998 89
imp 20999 89
imp 1337 21000
imp 21001 89
= 7434 1350
imp 21003 89
all 21004
imp 21005 89
imp 21006 89
imp 1349 21007
imp 21008 89
imp 21009 89
imp 21002 21010
imp 21011 89
imp 21012 89
imp 20995 21013
imp 21014 89
imp 21015 1372
imp 20988 21016
all 21017
all 21018
all 21019
all 21020
all 21021
all 21022
all 21023
spec 1382 739 3732
spec 21024 690 21025
spec 20961 519 21026
spec 20860 17 21027
spec 20755 5 21028
spec 20648 1 21029
spec 20538 512 21030
spec 20441 364 21031
spec 20337 127 21032
mp 19998 21033 3732
mp 20259 21034 3732
mp 20007 20217 21035
intro 21036
subst 1578 112 519 3732 3732
mp 19998 21037 21038
mp 2165 3732 21039
intro 21040
mp 18533 19984 21041
intro 21042
dne 21043
intro 21044
intro 21045
gen 21046
gen 21047
gen 21048
gen 21049
intro 21050
intro 21051
intro 21052
intro 21053
gen 21054
gen 21055
gen 21056
gen 21057
gen 21058
gen 21059
gen 21060
gen 21061
mp 2983 18531 21062
intro 21063
imp 2425 89
= 11682 127
imp 21066 89
all 21067
imp 17902 89
= 8 364
imp 21070 89
all 21071
imp 21072 89
imp 21069 21073
spec 776 112 3732
spec 21074 364 21075
mp 21065 21076 3732
imp 4224 14690
= 562 1559
imp 21079 89
all 21080
imp 21081 89
+ 1564 127
= 861 21083
imp 21084 89
all 21085
imp 21086 89
imp 21087 89
imp 21082 21088
imp 21089 89
imp 21090 89
imp 1692 21091
imp 21092 89
imp 21093 89
imp 1679 21094
imp 21095 89
imp 21096 89
imp 14929 21097
imp 21098 89
imp 21099 89
all 21100
imp 21101 89
imp 4224 21102
imp 4290 21103
all 21104
= 6428 1728
imp 21106 89
all 21107
imp 21108 89
+ 1734 690
= 1733 21110
imp 21111 89
all 21112
imp 21113 89
imp 21114 89
imp 21109 21115
imp 21116 89
imp 21117 1776
imp 21118 89
imp 21119 89
imp 18223 21120
imp 21121 89
imp 21122 89
all 21123
imp 21124 89
= 1265 1759
imp 21126 89
all 21127
imp 21128 89
+ 1764 512
= 1733 21130
imp 21131 89
all 21132
imp 21133 89
imp 21134 89
imp 21129 21135
imp 21136 89
imp 21137 89
imp 1808 21138
imp 21139 89
imp 21140 89
imp 1796 21141
imp 21142 89
imp 21143 89
imp 18223 21144
imp 21145 89
imp 21146 89
all 21147
imp 21148 89
imp 21149 89
imp 21125 21150
imp 21151 89
imp 21152 89
all 21153
imp 21154 89
imp 4290 21155
imp 18219 21156
all 21157
all 21158
imp 21159 89
imp 21105 21160
imp 21161 89
imp 21162 89
imp 21078 21163
imp 21164 89
imp 4670 14691
imp 2013 2311
imp 21167 89
imp 21168 89
imp 1998 21169
imp 21170 89
imp 21171 89
imp 423 21172
imp 21173 89
imp 21174 89
all 21175
imp 21176 89
imp 4670 21177
imp 4731 21178
all 21179
= 6474 2045
imp 21181 89
all 21182
imp 21183 89
+ 2051 739
= 2050 21185
imp 21186 89
all 21187
imp 21188 89
imp 21189 89
imp 21184 21190
imp 21191 89
imp 21192 2093
imp 21193 89
imp 21194 89
imp 1395 21195
imp 21196 89
imp 21197 89
all 21198
imp 21199 89
= 1726 2076
imp 21201 89
all 21202
imp 21203 89
+ 2081 519
= 2050 21205
imp 21206 89
all 21207
imp 21208 89
imp 21209 89
imp 21204 21210
imp 21211 89
imp 21212 89
imp 2125 21213
imp 21214 89
imp 21215 89
imp 2113 21216
imp 21217 89
imp 21218 89
imp 1395 21219
imp 21220 89
imp 21221 89
all 21222
imp 21223 89
imp 21224 89
imp 21200 21225
imp 21226 89
imp 21227 89
all 21228
imp 21229 89
imp 4731 21230
imp 18331 21231
all 21232
all 21233
imp 21234 89
imp 21180 21235
imp 21236 89
imp 21237 89
imp 21166 21238
imp 21239 89
= 562 1759
imp 21241 89
all 21242
imp 21243 89
+ 1764 127
= 1733 21245
imp 21246 89
all 21247
imp 21248 89
imp 21249 89
imp 21244 21250
imp 21251 89
imp 21252 89
imp 3062 21253
imp 21254 89
imp 21255 89
imp 3050 21256
imp 21257 89
imp 21258 89
imp 423 21259
imp 21260 89
imp 21261 89
all 21262
imp 21263 89
imp 4224 21264
imp 4290 21265
all 21266
imp 1395 18629
imp 21268 89
imp 21269 89
all 21270
imp 21271 89
= 1265 3121
imp 21273 89
all 21274
imp 21275 89
+ 3126 512
= 2528 21277
imp 21278 89
all 21279
imp 21280 89
imp 21281 89
imp 21276 21282
imp 21283 89
imp 21284 89
imp 3170 21285
imp 21286 89
imp 21287 89
imp 3158 21288
imp 21289 89
imp 21290 89
imp 1395 21291
imp 21292 89
imp 21293 89
all 21294
imp 21295 89
imp 21296 89
imp 21272 21297
imp 21298 89
imp 21299 89
all 21300
imp 21301 89
imp 4290 21302
imp 18219 21303
all 21304
all 21305
imp 21306 89
imp 21267 21307
imp 21308 89
imp 21309 89
imp 21078 21310
imp 21311 89
= 8 512
imp 21313 89
all 21314
imp 21315 89
+ 11024 17
s 21317
* 21318 798
s 21319
= 7 21320
imp 21321 89
all 21322
imp 21323 89
* 1 21320
+ 21325 5
= 861 21326
imp 21327 89
all 21328
imp 21329 89
imp 21330 89
imp 21324 21331
imp 21332 89
imp 7576 21333
imp 1015 21334
all 21335
all 21336
= 169 11024
imp 21338 89
all 21339
imp 21340 89
+ 11139 17
s 21342
* 21343 861
s 21344
= 7 21345
imp 21346 89
all 21347
imp 21348 89
* 1 21345
+ 21350 5
= 1098 21351
imp 21352 89
all 21353
imp 21354 89
imp 21355 89
imp 21349 21356
imp 21357 89
imp 8558 21358
imp 21341 21359
all 21360
all 21361
= 25 519
imp 21363 89
all 21364
imp 21365 89
imp 4670 4668
imp 14838 2519
imp 21368 89
imp 21369 89
all 21370
imp 21371 89
imp 4670 21372
imp 4731 21373
all 21374
imp 1667 18743
imp 21376 89
imp 21377 89
all 21378
imp 21379 89
imp 1667 2629
imp 21381 89
imp 21382 89
all 21383
imp 21384 89
imp 21385 89
imp 21380 21386
imp 21387 89
imp 21388 89
all 21389
imp 21390 89
imp 4731 21391
imp 18331 21392
all 21393
all 21394
imp 21395 89
imp 21375 21396
imp 21397 89
imp 21398 89
imp 21367 21399
imp 21400 89
+ 798 127
= 7 21402
imp 21403 89
all 21404
imp 21405 89
imp 21406 2035
imp 21407 89
imp 21408 89
all 21409
imp 21410 89
imp 4670 21411
imp 4731 21412
all 21413
+ 1098 512
= 7 21415
imp 21416 89
all 21417
imp 21418 89
imp 21419 21195
imp 21420 89
imp 21421 89
all 21422
imp 21423 89
imp 21419 2144
imp 21425 89
imp 21426 89
all 21427
imp 21428 89
imp 21429 89
imp 21424 21430
imp 21431 89
imp 21432 89
all 21433
imp 21434 89
imp 4731 21435
imp 18331 21436
all 21437
all 21438
imp 21439 89
imp 21414 21440
imp 21441 89
imp 21442 89
imp 21367 21443
imp 21444 89
imp 21401 21445
imp 21366 21446
imp 21362 21447
+ 11255 17
s 21449
* 21450 1098
s 21451
= 7 21452
imp 21453 89
all 21454
imp 21455 89
* 1 21452
+ 21457 5
= 1733 21458
imp 21459 89
all 21460
imp 21461 89
imp 21462 89
imp 21456 21463
imp 21464 89
imp 12760 21465
imp 18541 21466
all 21467
all 21468
= 113 690
imp 21470 89
all 21471
imp 21472 89
imp 14694 1661
imp 1395 7180
imp 21475 89
imp 21476 89
all 21477
imp 21478 89
imp 1660 21479
imp 14722 21480
all 21481
= 519 6
= 6595 7190
imp 21484 89
all 21485
imp 21486 89
+ 7196 798
= 7195 21488
imp 21489 89
all 21490
imp 21491 89
imp 21492 89
imp 21487 21493
imp 21494 89
imp 21495 7238
imp 21496 89
imp 21497 89
imp 14929 21498
imp 21499 89
imp 21500 89
all 21501
imp 21502 89
imp 14929 7289
imp 21504 89
imp 21505 89
all 21506
imp 21507 89
imp 21508 89
imp 21503 21509
imp 21510 89
imp 21511 89
all 21512
imp 21513 89
imp 1663 21514
imp 21483 21515
all 21516
all 21517
imp 21518 89
imp 21482 21519
imp 21520 89
imp 21521 89
imp 21474 21522
imp 21523 89
+ 861 364
= 7 21525
imp 21526 89
all 21527
imp 21528 89
imp 21529 3081
imp 21530 89
imp 21531 89
all 21532
imp 21533 89
imp 1660 21534
imp 14722 21535
all 21536
+ 1733 519
= 7 21538
imp 21539 89
all 21540
imp 21541 89
= 6595 3091
imp 21543 89
all 21544
imp 21545 89
+ 3096 798
= 2528 21547
imp 21548 89
all 21549
imp 21550 89
imp 21551 89
imp 21546 21552
imp 21553 89
imp 21554 3138
imp 21555 89
imp 21556 89
imp 21542 21557
imp 21558 89
imp 21559 89
all 21560
imp 21561 89
imp 21542 3189
imp 21563 89
imp 21564 89
all 21565
imp 21566 89
imp 21567 89
imp 21562 21568
imp 21569 89
imp 21570 89
all 21571
imp 21572 89
imp 1663 21573
imp 21483 21574
all 21575
all 21576
imp 21577 89
imp 21537 21578
imp 21579 89
imp 21580 89
imp 21474 21581
imp 21582 89
imp 21524 21583
imp 21473 21584
imp 21469 21585
all 21586
+ 18659 17
s 21588
* 21589 1733
s 21590
= 7 21591
imp 21592 89
all 21593
imp 21594 89
* 1 21591
+ 21596 5
= 2050 21597
imp 21598 89
all 21599
imp 21600 89
imp 21601 89
imp 21595 21602
imp 21603 89
imp 13193 21604
imp 18549 21605
all 21606
all 21607
= 128 739
imp 21609 89
all 21610
imp 21611 89
imp 21419 2519
imp 21613 89
imp 21614 89
all 21615
imp 21616 89
imp 1660 21617
imp 1663 21618
all 21619
+ 2050 690
= 7 21621
imp 21622 89
all 21623
imp 21624 89
imp 21625 2581
imp 21626 89
imp 21627 89
all 21628
imp 21629 89
imp 21625 2629
imp 21631 89
imp 21632 89
all 21633
imp 21634 89
imp 21635 89
imp 21630 21636
imp 21637 89
imp 21638 89
all 21639
imp 21640 89
imp 1663 21641
imp 1720 21642
all 21643
all 21644
imp 21645 89
imp 21620 21646
imp 21647 89
imp 21648 89
imp 1662 21649
imp 21650 89
imp 7549 21651
imp 21612 21652
imp 21608 21653
all 21654
all 21655
+ 18774 17
s 21657
* 21658 2050
s 21659
= 7 21660
imp 21661 89
all 21662
imp 21663 89
* 1 21660
+ 21665 5
= 2528 21666
imp 21667 89
all 21668
imp 21669 89
imp 21670 89
imp 21664 21671
imp 21672 89
imp 13220 21673
imp 18663 21674
all 21675
all 21676
= 128 798
imp 21678 89
all 21679
imp 21680 89
+ 1733 512
= 7 21682
imp 21683 89
all 21684
imp 21685 89
imp 21686 7180
imp 21687 89
imp 21688 89
all 21689
imp 21690 89
imp 1660 21691
imp 1663 21692
all 21693
+ 2528 690
= 7 21695
imp 21696 89
all 21697
imp 21698 89
imp 21699 7241
imp 21700 89
imp 21701 89
all 21702
imp 21703 89
imp 21699 7289
imp 21705 89
imp 21706 89
all 21707
imp 21708 89
imp 21709 89
imp 21704 21710
imp 21711 89
imp 21712 89
all 21713
imp 21714 89
imp 1663 21715
imp 1720 21716
all 21717
all 21718
imp 21719 89
imp 21694 21720
imp 21721 89
imp 21722 89
imp 1662 21723
imp 21724 89
imp 7804 21725
imp 21681 21726
imp 21677 21727
all 21728
all 21729
all 21730
+ 18861 17
s 21732
* 21733 2528
s 21734
= 7 21735
imp 21736 89
all 21737
imp 21738 89
* 1 21735
+ 21740 5
= 2535 21741
imp 21742 89
all 21743
imp 21744 89
imp 21745 89
imp 21739 21746
imp 21747 89
imp 18880 21748
imp 854 21749
all 21750
all 21751
+ 2050 512
= 7 21753
imp 21754 89
all 21755
imp 21756 89
imp 21757 7419
imp 21758 89
imp 21759 89
all 21760
imp 21761 89
imp 1660 21762
imp 1663 21763
all 21764
+ 2535 690
= 7 21766
imp 21767 89
all 21768
imp 21769 89
imp 21770 7480
imp 21771 89
imp 21772 89
all 21773
imp 21774 89
imp 21770 7528
imp 21776 89
imp 21777 89
all 21778
imp 21779 89
imp 21780 89
imp 21775 21781
imp 21782 89
imp 21783 89
all 21784
imp 21785 89
imp 1663 21786
imp 1720 21787
all 21788
all 21789
imp 21790 89
imp 21765 21791
imp 21792 89
imp 21793 89
imp 1662 21794
imp 21795 89
imp 13764 21796
imp 1391 21797
imp 21752 21798
all 21799
all 21800
all 21801
all 21802
* 1109 2535
s 21804
= 7 21805
imp 21806 89
all 21807
imp 21808 89
* 1 21805
+ 21810 5
= 7195 21811
imp 21812 89
all 21813
imp 21814 89
imp 21815 89
imp 21809 21816
imp 21817 89
imp 18909 21818
imp 854 21819
all 21820
all 21821
imp 2170 7674
imp 21823 89
imp 21824 89
all 21825
imp 21826 89
imp 1660 21827
imp 1663 21828
all 21829
imp 2226 7735
imp 21831 89
imp 21832 89
all 21833
imp 21834 89
imp 2226 7783
imp 21836 89
imp 21837 89
all 21838
imp 21839 89
imp 21840 89
imp 21835 21841
imp 21842 89
imp 21843 89
all 21844
imp 21845 89
imp 1663 21846
imp 1720 21847
all 21848
all 21849
imp 21850 89
imp 21830 21851
imp 21852 89
imp 21853 89
imp 1662 21854
imp 21855 89
imp 14021 21856
imp 1391 21857
imp 21822 21858
all 21859
all 21860
all 21861
all 21862
all 21863
= 7434 1117
imp 21865 89
all 21866
imp 21867 89
imp 21868 89
imp 1115 21869
imp 21870 89
imp 18935 21871
imp 854 21872
all 21873
all 21874
= 7434 2175
imp 21876 89
all 21877
imp 21878 89
imp 21879 89
imp 2174 21880
imp 21881 89
= 7434 2187
imp 21883 89
all 21884
imp 21885 89
imp 21886 89
imp 2186 21887
imp 21888 89
= 7434 2199
imp 21890 89
all 21891
imp 21892 89
imp 21893 89
imp 2198 21894
imp 21895 89
imp 21896 89
imp 21889 21897
imp 21898 89
imp 21899 89
imp 21882 21900
imp 21901 89
imp 21902 89
imp 2170 21903
imp 21904 89
imp 21905 89
all 21906
imp 21907 89
imp 1660 21908
imp 1663 21909
all 21910
= 7892 2231
imp 21912 89
all 21913
imp 21914 89
imp 21915 89
imp 2230 21916
imp 21917 89
= 7892 2243
imp 21919 89
all 21920
imp 21921 89
imp 21922 89
imp 2242 21923
imp 21924 89
= 7892 2255
imp 21926 89
all 21927
imp 21928 89
imp 21929 89
imp 2254 21930
imp 21931 89
imp 21932 89
imp 21925 21933
imp 21934 89
imp 21935 89
imp 21918 21936
imp 21937 89
imp 21938 89
imp 2226 21939
imp 21940 89
imp 21941 89
all 21942
imp 21943 89
= 7892 2279
imp 21945 89
all 21946
imp 21947 89
imp 21948 89
imp 2278 21949
imp 21950 89
= 7892 2291
imp 21952 89
all 21953
imp 21954 89
imp 21955 89
imp 2290 21956
imp 21957 89
= 7892 2303
imp 21959 89
all 21960
imp 21961 89
imp 21962 89
imp 2302 21963
imp 21964 89
imp 21965 89
imp 21958 21966
imp 21967 89
imp 21968 89
imp 21951 21969
imp 21970 89
imp 21971 89
imp 2226 21972
imp 21973 89
imp 21974 89
all 21975
imp 21976 89
imp 21977 89
imp 21944 21978
imp 21979 89
imp 21980 89
all 21981
imp 21982 89
imp 1663 21983
imp 1720 21984
all 21985
all 21986
imp 21987 89
imp 21911 21988
imp 21989 89
imp 21990 89
imp 1662 21991
imp 21992 89
imp 14387 21993
imp 1391 21994
imp 21875 21995
all 21996
all 21997
all 21998
all 21999
all 22000
all 22001
imp 19087 1124
imp 854 22003
all 22004
all 22005
imp 19263 2338
imp 1391 22007
imp 22006 22008
all 22009
all 22010
all 22011
all 22012
all 22013
all 22014
all 22015
= 14272 1100
imp 22017 89
all 22018
imp 22019 89
imp 22020 89
imp 1097 22021
imp 22022 89
imp 22023 1124
imp 854 22024
all 22025
all 22026
= 14272 1991
imp 22028 89
all 22029
imp 22030 89
imp 22031 89
imp 1989 22032
imp 22033 89
= 14272 2006
imp 22035 89
all 22036
imp 22037 89
imp 22038 89
imp 2004 22039
imp 22040 89
= 14272 2021
imp 22042 89
all 22043
imp 22044 89
imp 22045 89
imp 2019 22046
imp 22047 89
imp 22048 89
imp 22041 22049
imp 22050 89
imp 22051 89
imp 22034 22052
imp 22053 89
imp 22054 89
imp 1667 22055
imp 22056 89
imp 22057 89
all 22058
imp 22059 89
imp 1660 22060
imp 1663 22061
all 22062
= 19320 2052
imp 22064 89
all 22065
imp 22066 89
imp 22067 89
imp 2049 22068
imp 22069 89
= 19320 2067
imp 22071 89
all 22072
imp 22073 89
imp 22074 89
imp 2065 22075
imp 22076 89
= 19320 2082
imp 22078 89
all 22079
imp 22080 89
imp 22081 89
imp 2080 22082
imp 22083 89
imp 22084 89
imp 22077 22085
imp 22086 89
imp 22087 89
imp 22070 22088
imp 22089 89
imp 22090 89
imp 1724 22091
imp 22092 89
imp 22093 89
all 22094
imp 22095 89
= 19320 2106
imp 22097 89
all 22098
imp 22099 89
imp 22100 89
imp 2105 22101
imp 22102 89
= 19320 2118
imp 22104 89
all 22105
imp 22106 89
imp 22107 89
imp 2117 22108
imp 22109 89
= 19320 2130
imp 22111 89
all 22112
imp 22113 89
imp 22114 89
imp 2129 22115
imp 22116 89
imp 22117 89
imp 22110 22118
imp 22119 89
imp 22120 89
imp 22103 22121
imp 22122 89
imp 22123 89
imp 1724 22124
imp 22125 89
imp 22126 89
all 22127
imp 22128 89
imp 22129 89
imp 22096 22130
imp 22131 89
imp 22132 89
all 22133
imp 22134 89
imp 1663 22135
imp 1720 22136
all 22137
all 22138
imp 22139 89
imp 22063 22140
imp 22141 89
imp 22142 89
imp 1662 22143
imp 22144 89
imp 22145 2338
imp 1391 22146
imp 22027 22147
all 22148
all 22149
all 22150
all 22151
all 22152
all 22153
all 22154
all 22155
spec 2350 798 3732
spec 22156 739 22157
spec 22016 690 22158
spec 22002 519 22159
spec 21864 512 22160
spec 21803 364 22161
spec 21731 1 22162
spec 21656 112 22163
spec 21587 17 22164
spec 21448 5 22165
mp 21337 22166 3732
imp 186 108
imp 15717 22168
spec 125 1 3732
spec 124 193 22170
spec 22169 364 22171
spec 102 1 3732
mp 102 22172 22173
mp 1667 22174 3732
mp 21316 22167 22175
= 169 519
imp 22177 89
all 22178
imp 22179 89
* 14776 861
s 22181
= 1019 22182
imp 22183 89
all 22184
imp 22185 89
* 1 22182
+ 22187 364
= 1098 22188
imp 22189 89
all 22190
imp 22191 89
imp 22192 89
imp 22186 22193
imp 22194 89
* 14793 861
s 22196
= 562 22197
imp 22198 89
all 22199
imp 22200 89
* 1 22197
+ 22202 127
= 1098 22203
imp 22204 89
all 22205
imp 22206 89
imp 22207 89
imp 22201 22208
imp 22209 89
* 14810 861
s 22211
= 7 22212
imp 22213 89
all 22214
imp 22215 89
* 1 22212
+ 22217 5
= 1098 22218
imp 22219 89
all 22220
imp 22221 89
imp 22222 89
imp 22216 22223
imp 22224 89
imp 22225 89
imp 22210 22226
imp 22227 89
imp 22228 89
imp 22195 22229
imp 22230 89
imp 22231 21401
imp 22180 22232
= 665 690
imp 22234 89
all 22235
imp 22236 89
* 8073 1098
s 22238
= 1265 22239
imp 22240 89
all 22241
imp 22242 89
* 1 22239
+ 22244 512
= 1733 22245
imp 22246 89
all 22247
imp 22248 89
imp 22249 89
imp 22243 22250
imp 22251 89
* 8090 1098
s 22253
= 169 22254
imp 22255 89
all 22256
imp 22257 89
* 1 22254
+ 22259 17
= 1733 22260
imp 22261 89
all 22262
imp 22263 89
imp 22264 89
imp 22258 22265
imp 22266 89
* 8107 1098
s 22268
= 7 22269
imp 22270 89
all 22271
imp 22272 89
* 1 22269
+ 22274 5
= 1733 22275
imp 22276 89
all 22277
imp 22278 89
imp 22279 89
imp 22273 22280
imp 22281 89
imp 22282 89
imp 22267 22283
imp 22284 89
imp 22285 89
imp 22252 22286
imp 22287 89
imp 22288 21524
imp 22237 22289
all 22290
= 562 798
imp 22292 89
all 22293
imp 22294 89
imp 22295 7805
all 22296
all 22297
all 22298
spec 22299 1 3732
spec 16519 112 22300
spec 22291 17 22301
spec 22233 5 22302
mp 1667 22303 3732
+ 519 5
* 849 22305
s 22306
* 22307 690
s 22308
= 562 22309
imp 22310 89
all 22311
imp 22312 89
* 1 22309
+ 22314 127
= 739 22315
imp 22316 89
all 22317
imp 22318 89
imp 22319 89
imp 22313 22320
imp 22321 89
+ 22306 51
s 22323
* 22324 690
s 22325
= 665 22326
imp 22327 89
all 22328
imp 22329 89
* 1 22326
+ 22331 112
= 739 22332
imp 22333 89
all 22334
imp 22335 89
imp 22336 89
imp 22330 22337
imp 22338 89
+ 22306 848
s 22340
* 22341 690
s 22342
= 169 22343
imp 22344 89
all 22345
imp 22346 89
* 1 22343
+ 22348 17
= 739 22349
imp 22350 89
all 22351
imp 22352 89
imp 22353 89
imp 22347 22354
imp 22355 89
imp 22356 89
imp 22339 22357
imp 22358 89
imp 22359 89
imp 22322 22360
imp 22361 89
* 849 11767
s 22363
* 22364 739
s 22365
= 1019 22366
imp 22367 89
all 22368
imp 22369 89
* 1 22366
+ 22371 364
= 798 22372
imp 22373 89
all 22374
imp 22375 89
imp 22376 89
imp 22370 22377
imp 22378 89
+ 22363 51
s 22380
* 22381 739
s 22382
= 562 22383
imp 22384 89
all 22385
imp 22386 89
* 1 22383
+ 22388 127
= 798 22389
imp 22390 89
all 22391
imp 22392 89
imp 22393 89
imp 22387 22394
imp 22395 89
+ 22363 848
s 22397
* 22398 739
s 22399
= 7 22400
imp 22401 89
all 22402
imp 22403 89
* 1 22400
+ 22405 5
= 798 22406
imp 22407 89
all 22408
imp 22409 89
imp 22410 89
imp 22404 22411
imp 22412 89
imp 22413 89
imp 22396 22414
imp 22415 89
imp 22416 89
imp 22379 22417
imp 22418 89
imp 22419 22231
imp 22180 22420
imp 21362 22421
+ 739 112
* 849 22423
s 22424
* 22425 798
s 22426
= 1265 22427
imp 22428 89
all 22429
imp 22430 89
* 1 22427
+ 22432 512
= 861 22433
imp 22434 89
all 22435
imp 22436 89
imp 22437 89
imp 22431 22438
imp 22439 89
+ 22424 51
s 22441
* 22442 798
s 22443
= 169 22444
imp 22445 89
all 22446
imp 22447 89
* 1 22444
+ 22449 17
= 861 22450
imp 22451 89
all 22452
imp 22453 89
imp 22454 89
imp 22448 22455
imp 22456 89
+ 22424 848
s 22458
* 22459 798
s 22460
= 7 22461
imp 22462 89
all 22463
imp 22464 89
* 1 22461
+ 22466 5
= 861 22467
imp 22468 89
all 22469
imp 22470 89
imp 22471 89
imp 22465 22472
imp 22473 89
imp 22474 89
imp 22457 22475
imp 22476 89
imp 22477 89
imp 22440 22478
imp 22479 89
imp 22480 22288
imp 22237 22481
imp 21469 22482
all 22483
* 849 21402
s 22485
* 22486 861
s 22487
= 665 22488
imp 22489 89
all 22490
imp 22491 89
* 1 22488
+ 22493 112
= 1098 22494
imp 22495 89
all 22496
imp 22497 89
imp 22498 89
imp 22492 22499
imp 22500 89
+ 22485 51
s 22502
* 22503 861
s 22504
= 169 22505
imp 22506 89
all 22507
imp 22508 89
* 1 22505
+ 22510 17
= 1098 22511
imp 22512 89
all 22513
imp 22514 89
imp 22515 89
imp 22509 22516
imp 22517 89
+ 22485 848
s 22519
* 22520 861
s 22521
= 7 22522
imp 22523 89
all 22524
imp 22525 89
* 1 22522
+ 22527 5
= 1098 22528
imp 22529 89
all 22530
imp 22531 89
imp 22532 89
imp 22526 22533
imp 22534 89
imp 22535 89
imp 22518 22536
imp 22537 89
imp 22538 89
imp 22501 22539
imp 22540 89
imp 22541 7376
imp 2987 22542
imp 21608 22543
all 22544
all 22545
+ 861 127
* 849 22547
s 22548
* 22549 1098
s 22550
= 665 22551
imp 22552 89
all 22553
imp 22554 89
* 1 22551
+ 22556 112
= 1733 22557
imp 22558 89
all 22559
imp 22560 89
imp 22561 89
imp 22555 22562
imp 22563 89
+ 22548 51
s 22565
* 22566 1098
s 22567
= 169 22568
imp 22569 89
all 22570
imp 22571 89
* 1 22568
+ 22573 17
= 1733 22574
imp 22575 89
all 22576
imp 22577 89
imp 22578 89
imp 22572 22579
imp 22580 89
+ 22548 848
s 22582
* 22583 1098
s 22584
= 7 22585
imp 22586 89
all 22587
imp 22588 89
* 1 22585
+ 22590 5
= 1733 22591
imp 22592 89
all 22593
imp 22594 89
imp 22595 89
imp 22589 22596
imp 22597 89
imp 22598 89
imp 22581 22599
imp 22600 89
imp 22601 89
imp 22564 22602
imp 22603 89
imp 22604 7631
imp 22295 22605
imp 21677 22606
all 22607
all 22608
all 22609
+ 1098 127
* 849 22611
s 22612
* 22613 1733
s 22614
= 665 22615
imp 22616 89
all 22617
imp 22618 89
* 1 22615
+ 22620 112
= 2050 22621
imp 22622 89
all 22623
imp 22624 89
imp 22625 89
imp 22619 22626
imp 22627 89
+ 22612 51
s 22629
* 22630 1733
s 22631
= 169 22632
imp 22633 89
all 22634
imp 22635 89
* 1 22632
+ 22637 17
= 2050 22638
imp 22639 89
all 22640
imp 22641 89
imp 22642 89
imp 22636 22643
imp 22644 89
+ 22612 848
s 22646
* 22647 1733
s 22648
= 7 22649
imp 22650 89
all 22651
imp 22652 89
* 1 22649
+ 22654 5
= 2050 22655
imp 22656 89
all 22657
imp 22658 89
imp 22659 89
imp 22653 22660
imp 22661 89
imp 22662 89
imp 22645 22663
imp 22664 89
imp 22665 89
imp 22628 22666
imp 22667 89
imp 22668 13592
imp 878 22669
imp 21752 22670
all 22671
all 22672
all 22673
all 22674
* 1182 2050
s 22676
= 665 22677
imp 22678 89
all 22679
imp 22680 89
* 1 22677
+ 22682 112
= 2528 22683
imp 22684 89
all 22685
imp 22686 89
imp 22687 89
imp 22681 22688
imp 22689 89
* 1199 2050
s 22691
= 169 22692
imp 22693 89
all 22694
imp 22695 89
* 1 22692
+ 22697 17
= 2528 22698
imp 22699 89
all 22700
imp 22701 89
imp 22702 89
imp 22696 22703
imp 22704 89
* 1216 2050
s 22706
= 7 22707
imp 22708 89
all 22709
imp 22710 89
* 1 22707
+ 22712 5
= 2528 22713
imp 22714 89
all 22715
imp 22716 89
imp 22717 89
imp 22711 22718
imp 22719 89
imp 22720 89
imp 22705 22721
imp 22722 89
imp 22723 89
imp 22690 22724
imp 22725 89
imp 22726 13848
imp 878 22727
imp 21822 22728
all 22729
all 22730
all 22731
all 22732
all 22733
= 2535 1190
imp 22735 89
all 22736
imp 22737 89
imp 22738 89
imp 1188 22739
imp 22740 89
= 2535 1207
imp 22742 89
all 22743
imp 22744 89
imp 22745 89
imp 1205 22746
imp 22747 89
= 2535 1224
imp 22749 89
all 22750
imp 22751 89
imp 22752 89
imp 1222 22753
imp 22754 89
imp 22755 89
imp 22748 22756
imp 22757 89
imp 22758 89
imp 22741 22759
imp 22760 89
imp 22761 14214
imp 878 22762
imp 21875 22763
all 22764
all 22765
all 22766
all 22767
all 22768
all 22769
imp 1237 19905
imp 878 22771
imp 22006 22772
all 22773
all 22774
all 22775
all 22776
all 22777
all 22778
all 22779
= 7892 1136
imp 22781 89
all 22782
imp 22783 89
imp 22784 89
imp 1134 22785
imp 22786 89
= 7892 1151
imp 22788 89
all 22789
imp 22790 89
imp 22791 89
imp 1149 22792
imp 22793 89
= 7892 1166
imp 22795 89
all 22796
imp 22797 89
imp 22798 89
imp 1164 22799
imp 22800 89
imp 22801 89
imp 22794 22802
imp 22803 89
imp 22804 89
imp 22787 22805
imp 22806 89
imp 1237 22807
imp 878 22808
imp 22027 22809
all 22810
all 22811
all 22812
all 22813
all 22814
all 22815
all 22816
all 22817
spec 1262 798 3732
spec 22818 739 22819
spec 22780 690 22820
spec 22770 519 22821
spec 22734 512 22822
spec 22675 364 22823
spec 22610 1 22824
spec 22546 112 22825
spec 22484 17 22826
spec 22422 5 22827
mp 21337 22828 3732
mp 1667 22829 3732
= 1019 1399
imp 22831 89
all 22832
imp 22833 89
+ 1404 364
= 798 22835
imp 22836 89
all 22837
imp 22838 89
imp 22839 89
imp 22834 22840
imp 22841 89
= 562 1416
imp 22843 89
all 22844
imp 22845 89
+ 1421 127
= 798 22847
imp 22848 89
all 22849
imp 22850 89
imp 22851 89
imp 22846 22852
imp 22853 89
imp 22854 2207
imp 22855 89
imp 22856 89
imp 22842 22857
imp 22858 89
= 1 22305
refl 11682
law 22861
subst 22860 11682 127 3732 22862
subst 22859 127 11682 22863 3732
mp 22362 22830 22864
mp 1578 22304 22865
mp 21312 22176 22866
subst 21240 11682 127 3732 22867
intro 22868
+ 5 519
s 22870
+ 22871 1
+ 512 519
= 22872 22873
imp 22874 89
all 22875
imp 22876 89
s 18
+ 22878 1
= 22879 22305
imp 22880 89
all 22881
imp 22882 89
imp 22883 22180
spec 790 1 3732
spec 789 364 22885
spec 22884 512 22886
+ 17 690
s 22888
+ 22889 1
= 22890 5
imp 22891 89
all 22892
imp 22893 89
+ 364 512
+ 1 519
= 18783 22896
spec 15 512 3732
spec 22897 364 22898
+ 690 519
= 7 22900
imp 22901 89
all 22902
imp 22903 89
+ 1 512
= 364 1
spec 22897 1 22898
subst 22906 11682 22905 22907 22863
subst 22904 127 22905 22908 3732
subst 22894 2663 22895 22899 22909
mp 22877 22887 22910
mp 1667 22869 22911
mp 21165 3732 22912
intro 22913
gen 22914
mp 21068 21077 22915
intro 22916
dne 22917
mp 2752 3732 22918
intro 22919
= 128 512
imp 22921 89
all 22922
imp 22923 89
imp 8558 807
imp 1015 22925
all 22926
all 22927
imp 12760 870
imp 21341 22929
all 22930
all 22931
= 11613 519
imp 22933 89
all 22934
imp 22935 89
imp 14929 1711
imp 22937 89
imp 22938 89
all 22939
imp 22940 89
imp 4224 22941
imp 4290 22942
all 22943
imp 18223 1827
imp 22945 89
imp 22946 89
all 22947
imp 22948 89
imp 22949 89
imp 21125 22950
imp 22951 89
imp 22952 89
all 22953
imp 22954 89
imp 4290 22955
imp 18219 22956
all 22957
all 22958
imp 22959 89
imp 22944 22960
imp 22961 89
imp 22962 89
imp 18210 22963
imp 22964 89
imp 18606 22965
imp 22936 22966
imp 22932 22967
imp 13193 1107
imp 18541 22969
all 22970
all 22971
= 11682 690
imp 22973 89
all 22974
imp 22975 89
imp 1724 2035
imp 22977 89
imp 22978 89
all 22979
imp 22980 89
imp 1660 22981
imp 4731 22982
all 22983
imp 18335 21195
imp 22985 89
imp 22986 89
all 22987
imp 22988 89
imp 18335 2144
imp 22990 89
imp 22991 89
all 22992
imp 22993 89
imp 22994 89
imp 22989 22995
imp 22996 89
imp 22997 89
all 22998
imp 22999 89
imp 1663 23000
imp 18331 23001
all 23002
all 23003
imp 23004 89
imp 22984 23005
imp 23006 89
imp 23007 89
imp 18322 23008
imp 23009 89
imp 18720 23010
imp 22976 23011
imp 22972 23012
all 23013
imp 13220 7576
imp 18549 23015
all 23016
all 23017
= 18783 739
imp 23019 89
all 23020
imp 23021 89
imp 18223 3081
imp 23023 89
imp 23024 89
all 23025
imp 23026 89
imp 1660 23027
imp 1663 23028
all 23029
imp 18446 3141
imp 23031 89
imp 23032 89
all 23033
imp 23034 89
imp 18446 3189
imp 23036 89
imp 23037 89
all 23038
imp 23039 89
imp 23040 89
imp 23035 23041
imp 23042 89
imp 23043 89
all 23044
imp 23045 89
imp 1663 23046
imp 1720 23047
all 23048
all 23049
imp 23050 89
imp 23030 23051
imp 23052 89
imp 23053 89
imp 1662 23054
imp 23055 89
imp 18821 23056
imp 23022 23057
imp 23018 23058
all 23059
all 23060
imp 18880 8558
imp 18663 23062
all 23063
all 23064
imp 13764 2650
imp 21681 23066
imp 23065 23067
all 23068
all 23069
all 23070
imp 18909 12760
imp 854 23072
all 23073
all 23074
imp 14021 7310
imp 1391 23076
imp 23075 23077
all 23078
all 23079
all 23080
all 23081
= 2535 741
imp 23083 89
all 23084
imp 23085 89
imp 23086 89
imp 738 23087
imp 23088 89
imp 18935 23089
imp 854 23090
all 23091
all 23092
= 2535 1853
imp 23094 89
all 23095
imp 23096 89
imp 23097 89
imp 1852 23098
imp 23099 89
= 2535 1865
imp 23101 89
all 23102
imp 23103 89
imp 23104 89
imp 1864 23105
imp 23106 89
= 2535 1877
imp 23108 89
all 23109
imp 23110 89
imp 23111 89
imp 1876 23112
imp 23113 89
imp 23114 89
imp 23107 23115
imp 23116 89
imp 23117 89
imp 23100 23118
imp 23119 89
imp 23120 89
imp 1667 23121
imp 23122 89
imp 23123 89
all 23124
imp 23125 89
imp 1660 23126
imp 1663 23127
all 23128
= 7434 1904
imp 23130 89
all 23131
imp 23132 89
imp 23133 89
imp 1903 23134
imp 23135 89
= 7434 1550
imp 23137 89
all 23138
imp 23139 89
imp 23140 89
imp 1548 23141
imp 23142 89
= 7434 1565
imp 23144 89
all 23145
imp 23146 89
imp 23147 89
imp 1563 23148
imp 23149 89
imp 23150 89
imp 23143 23151
imp 23152 89
imp 23153 89
imp 23136 23154
imp 23155 89
imp 23156 89
imp 1724 23157
imp 23158 89
imp 23159 89
all 23160
imp 23161 89
= 7434 1535
imp 23163 89
all 23164
imp 23165 89
imp 23166 89
imp 1533 23167
imp 23168 89
= 7434 1924
imp 23170 89
all 23171
imp 23172 89
imp 23173 89
imp 1923 23174
imp 23175 89
= 7434 1936
imp 23177 89
all 23178
imp 23179 89
imp 23180 89
imp 1935 23181
imp 23182 89
imp 23183 89
imp 23176 23184
imp 23185 89
imp 23186 89
imp 23169 23187
imp 23188 89
imp 23189 89
imp 1724 23190
imp 23191 89
imp 23192 89
all 23193
imp 23194 89
imp 23195 89
imp 23162 23196
imp 23197 89
imp 23198 89
all 23199
imp 23200 89
imp 1663 23201
imp 1720 23202
all 23203
all 23204
imp 23205 89
imp 23129 23206
imp 23207 89
imp 23208 89
imp 1662 23209
imp 23210 89
imp 14387 23211
imp 1391 23212
imp 23093 23213
all 23214
all 23215
all 23216
all 23217
all 23218
spec 19272 519 19414
spec 23219 512 23220
spec 23082 364 23221
spec 23071 112 23222
spec 23061 17 23223
spec 23014 5 23224
spec 22968 1 23225
mp 22928 23226 3732
spec 19436 364 19449
mp 19426 23228 19451
mp 2425 23229 3732
mp 22924 23227 23230
= 1019 519
imp 23232 89
all 23233
imp 23234 89
imp 23235 19510
= 1265 690
imp 23237 89
all 23238
imp 23239 89
imp 23240 19567
all 23241
= 1726 739
imp 23243 89
all 23244
imp 23245 89
imp 23246 19625
all 23247
all 23248
imp 22295 13765
all 23250
all 23251
all 23252
spec 23253 112 3732
spec 23249 17 23254
spec 23242 5 23255
spec 23236 1 23256
mp 2425 23257 3732
* 8278 690
s 23259
= 562 23260
imp 23261 89
all 23262
imp 23263 89
* 1 23260
+ 23265 127
= 739 23266
imp 23267 89
all 23268
imp 23269 89
imp 23270 89
imp 23264 23271
imp 23272 89
* 8295 690
s 23274
= 665 23275
imp 23276 89
all 23277
imp 23278 89
* 1 23275
+ 23280 112
= 739 23281
imp 23282 89
all 23283
imp 23284 89
imp 23285 89
imp 23279 23286
imp 23287 89
* 8312 690
s 23289
= 7 23290
imp 23291 89
all 23292
imp 23293 89
* 1 23290
+ 23295 5
= 739 23296
imp 23297 89
all 23298
imp 23299 89
imp 23300 89
imp 23294 23301
imp 23302 89
imp 23303 89
imp 23288 23304
imp 23305 89
imp 23306 89
imp 23273 23307
imp 23308 89
imp 23309 19509
imp 23235 23310
imp 22932 23311
* 1021 739
s 23313
= 1019 23314
imp 23315 89
all 23316
imp 23317 89
* 1 23314
+ 23319 364
= 798 23320
imp 23321 89
all 23322
imp 23323 89
imp 23324 89
imp 23318 23325
imp 23326 89
* 1038 739
s 23328
= 169 23329
imp 23330 89
all 23331
imp 23332 89
* 1 23329
+ 23334 17
= 798 23335
imp 23336 89
all 23337
imp 23338 89
imp 23339 89
imp 23333 23340
imp 23341 89
* 1055 739
s 23343
= 7 23344
imp 23345 89
all 23346
imp 23347 89
* 1 23344
+ 23349 5
= 798 23350
imp 23351 89
all 23352
imp 23353 89
imp 23354 89
imp 23348 23355
imp 23356 89
imp 23357 89
imp 23342 23358
imp 23359 89
imp 23360 89
imp 23327 23361
imp 23362 89
imp 23363 19566
imp 23240 23364
imp 22972 23365
all 23366
* 1266 798
s 23368
= 665 23369
imp 23370 89
all 23371
imp 23372 89
* 1 23369
+ 23374 112
= 861 23375
imp 23376 89
all 23377
imp 23378 89
imp 23379 89
imp 23373 23380
imp 23381 89
* 1283 798
s 23383
= 169 23384
imp 23385 89
all 23386
imp 23387 89
* 1 23384
+ 23389 17
= 861 23390
imp 23391 89
all 23392
imp 23393 89
imp 23394 89
imp 23388 23395
imp 23396 89
* 1300 798
s 23398
= 7 23399
imp 23400 89
all 23401
imp 23402 89
* 1 23399
+ 23404 5
= 861 23405
imp 23406 89
all 23407
imp 23408 89
imp 23409 89
imp 23403 23410
imp 23411 89
imp 23412 89
imp 23397 23413
imp 23414 89
imp 23415 89
imp 23382 23416
imp 23417 89
imp 23418 19624
imp 23246 23419
imp 23018 23420
all 23421
all 23422
imp 2476 13592
imp 22295 23424
imp 23065 23425
all 23426
all 23427
all 23428
imp 7137 13848
imp 878 23430
imp 23075 23431
all 23432
all 23433
all 23434
all 23435
= 2050 943
imp 23437 89
all 23438
imp 23439 89
imp 23440 89
imp 941 23441
imp 23442 89
= 2050 958
imp 23444 89
all 23445
imp 23446 89
imp 23447 89
imp 956 23448
imp 23449 89
= 2050 973
imp 23451 89
all 23452
imp 23453 89
imp 23454 89
imp 971 23455
imp 23456 89
imp 23457 89
imp 23450 23458
imp 23459 89
imp 23460 89
imp 23443 23461
imp 23462 89
imp 23463 14214
imp 878 23464
imp 23093 23465
all 23466
all 23467
all 23468
all 23469
all 23470
spec 19914 519 19953
spec 23471 512 23472
spec 23436 364 23473
spec 23429 112 23474
spec 23423 17 23475
spec 23367 5 23476
spec 23312 1 23477
mp 22928 23478 3732
mp 2425 23479 3732
mp 2718 23480 3732
mp 2476 23258 23481
mp 2650 23231 23482
mp 2752 3732 23483
intro 23484
mp 21065 22920 23485
intro 23486
dne 23487
intro 23488
intro 23489
gen 23490
gen 23491
gen 23492
gen 23493
intro 23494
intro 23495
intro 23496
intro 23497
gen 23498
gen 23499
gen 23500
gen 23501
gen 23502
gen 23503
gen 23504
gen 23505
mp 2770 21064 23506
intro 23507
imp 1107 807
imp 1015 23509
all 23510
all 23511
= 11613 512
imp 23513 89
all 23514
imp 23515 89
imp 14929 2035
imp 23517 89
imp 23518 89
all 23519
imp 23520 89
imp 4224 23521
imp 4290 23522
all 23523
= 6428 2045
imp 23525 89
all 23526
imp 23527 89
+ 2051 690
= 2050 23529
imp 23530 89
all 23531
imp 23532 89
imp 23533 89
imp 23528 23534
imp 23535 89
imp 23536 2093
imp 23537 89
imp 23538 89
imp 18223 23539
imp 23540 89
imp 23541 89
all 23542
imp 23543 89
imp 18223 2144
imp 23545 89
imp 23546 89
all 23547
imp 23548 89
imp 23549 89
imp 23544 23550
imp 23551 89
imp 23552 89
all 23553
imp 23554 89
imp 4290 23555
imp 18219 23556
all 23557
all 23558
imp 23559 89
imp 23524 23560
imp 23561 89
imp 23562 89
imp 18210 23563
imp 23564 89
imp 14929 2213
imp 23566 89
imp 23567 89
all 23568
imp 23569 89
imp 4224 23570
imp 4290 23571
all 23572
= 6428 1985
imp 23574 89
all 23575
imp 23576 89
+ 1990 690
= 1098 23578
imp 23579 89
all 23580
imp 23581 89
imp 23582 89
imp 23577 23583
imp 23584 89
imp 23585 2266
imp 23586 89
imp 23587 89
imp 18223 23588
imp 23589 89
imp 23590 89
all 23591
imp 23592 89
imp 18223 2317
imp 23594 89
imp 23595 89
all 23596
imp 23597 89
imp 23598 89
imp 23593 23599
imp 23600 89
imp 23601 89
all 23602
imp 23603 89
imp 4290 23604
imp 18219 23605
all 23606
all 23607
imp 23608 89
imp 23573 23609
imp 23610 89
imp 23611 89
imp 18210 23612
imp 23613 89
imp 23565 23614
imp 23516 23615
imp 23512 23616
imp 7576 870
imp 21341 23618
all 23619
all 23620
= 11682 519
imp 23622 89
all 23623
imp 23624 89
imp 1724 3081
imp 23626 89
imp 23627 89
all 23628
imp 23629 89
imp 1660 23630
imp 4731 23631
all 23632
= 6474 3091
imp 23634 89
all 23635
imp 23636 89
+ 3096 739
= 2528 23638
imp 23639 89
all 23640
imp 23641 89
imp 23642 89
imp 23637 23643
imp 23644 89
imp 23645 3138
imp 23646 89
imp 23647 89
imp 18335 23648
imp 23649 89
imp 23650 89
all 23651
imp 23652 89
imp 18335 3189
imp 23654 89
imp 23655 89
all 23656
imp 23657 89
imp 23658 89
imp 23653 23659
imp 23660 89
imp 23661 89
all 23662
imp 23663 89
imp 1663 23664
imp 18331 23665
all 23666
all 23667
imp 23668 89
imp 23633 23669
imp 23670 89
imp 23671 89
imp 18322 23672
imp 23673 89
imp 1724 1711
imp 23675 89
imp 23676 89
all 23677
imp 23678 89
imp 1660 23679
imp 4731 23680
all 23681
= 6474 1728
imp 23683 89
all 23684
imp 23685 89
+ 1734 739
= 1733 23687
imp 23688 89
all 23689
imp 23690 89
imp 23691 89
imp 23686 23692
imp 23693 89
imp 23694 1776
imp 23695 89
imp 23696 89
imp 18335 23697
imp 23698 89
imp 23699 89
all 23700
imp 23701 89
imp 18335 1827
imp 23703 89
imp 23704 89
all 23705
imp 23706 89
imp 23707 89
imp 23702 23708
imp 23709 89
imp 23710 89
all 23711
imp 23712 89
imp 1663 23713
imp 18331 23714
all 23715
all 23716
imp 23717 89
imp 23682 23718
imp 23719 89
imp 23720 89
imp 18322 23721
imp 23722 89
imp 23674 23723
imp 23625 23724
imp 23621 23725
all 23726
= 18783 690
imp 23728 89
all 23729
imp 23730 89
imp 18223 2519
imp 23732 89
imp 23733 89
all 23734
imp 23735 89
imp 1660 23736
imp 1663 23737
all 23738
imp 18446 2581
imp 23740 89
imp 23741 89
all 23742
imp 23743 89
imp 18446 2629
imp 23745 89
imp 23746 89
all 23747
imp 23748 89
imp 23749 89
imp 23744 23750
imp 23751 89
imp 23752 89
all 23753
imp 23754 89
imp 1663 23755
imp 1720 23756
all 23757
all 23758
imp 23759 89
imp 23739 23760
imp 23761 89
imp 23762 89
imp 1662 23763
imp 23764 89
imp 18223 2035
imp 23766 89
imp 23767 89
all 23768
imp 23769 89
imp 1660 23770
imp 1663 23771
all 23772
imp 18446 2096
imp 23774 89
imp 23775 89
all 23776
imp 23777 89
imp 18446 2144
imp 23779 89
imp 23780 89
all 23781
imp 23782 89
imp 23783 89
imp 23778 23784
imp 23785 89
imp 23786 89
all 23787
imp 23788 89
imp 1663 23789
imp 1720 23790
all 23791
all 23792
imp 23793 89
imp 23773 23794
imp 23795 89
imp 23796 89
imp 1662 23797
imp 23798 89
imp 23765 23799
imp 23731 23800
imp 18545 23801
all 23802
all 23803
imp 7310 3210
imp 21612 23805
imp 18553 23806
all 23807
all 23808
all 23809
imp 854 18664
all 23811
all 23812
imp 7549 2650
imp 1391 23814
imp 23813 23815
all 23816
all 23817
all 23818
all 23819
= 2528 741
imp 23821 89
all 23822
imp 23823 89
imp 23824 89
imp 738 23825
imp 23826 89
imp 13220 23827
imp 854 23828
all 23829
all 23830
imp 7804 18085
imp 1391 23832
imp 23831 23833
all 23834
all 23835
all 23836
all 23837
all 23838
imp 18880 748
imp 854 23840
all 23841
all 23842
imp 13764 1971
imp 1391 23844
imp 23843 23845
all 23846
all 23847
all 23848
all 23849
all 23850
all 23851
= 7689 863
imp 23853 89
all 23854
imp 23855 89
imp 23856 89
imp 860 23857
imp 23858 89
imp 23859 748
imp 854 23860
all 23861
all 23862
= 7689 1672
imp 23864 89
all 23865
imp 23866 89
imp 23867 89
imp 1671 23868
imp 23869 89
= 7689 1685
imp 23871 89
all 23872
imp 23873 89
imp 23874 89
imp 1684 23875
imp 23876 89
= 7689 1697
imp 23878 89
all 23879
imp 23880 89
imp 23881 89
imp 1696 23882
imp 23883 89
imp 23884 89
imp 23877 23885
imp 23886 89
imp 23887 89
imp 23870 23888
imp 23889 89
imp 23890 89
imp 1667 23891
imp 23892 89
imp 23893 89
all 23894
imp 23895 89
imp 1660 23896
imp 1663 23897
all 23898
= 13906 1735
imp 23900 89
all 23901
imp 23902 89
imp 23903 89
imp 1732 23904
imp 23905 89
= 13906 1750
imp 23907 89
all 23908
imp 23909 89
imp 23910 89
imp 1748 23911
imp 23912 89
= 13906 1765
imp 23914 89
all 23915
imp 23916 89
imp 23917 89
imp 1763 23918
imp 23919 89
imp 23920 89
imp 23913 23921
imp 23922 89
imp 23923 89
imp 23906 23924
imp 23925 89
imp 23926 89
imp 1724 23927
imp 23928 89
imp 23929 89
all 23930
imp 23931 89
= 13906 1789
imp 23933 89
all 23934
imp 23935 89
imp 23936 89
imp 1788 23937
imp 23938 89
= 13906 1801
imp 23940 89
all 23941
imp 23942 89
imp 23943 89
imp 1800 23944
imp 23945 89
= 13906 1813
imp 23947 89
all 23948
imp 23949 89
imp 23950 89
imp 1812 23951
imp 23952 89
imp 23953 89
imp 23946 23954
imp 23955 89
imp 23956 89
imp 23939 23957
imp 23958 89
imp 23959 89
imp 1724 23960
imp 23961 89
imp 23962 89
all 23963
imp 23964 89
imp 23965 89
imp 23932 23966
imp 23967 89
imp 23968 89
all 23969
imp 23970 89
imp 1663 23971
imp 1720 23972
all 23973
all 23974
imp 23975 89
imp 23899 23976
imp 23977 89
imp 23978 89
imp 1662 23979
imp 23980 89
imp 23981 1971
imp 1391 23982
imp 23863 23983
all 23984
all 23985
all 23986
all 23987
all 23988
all 23989
all 23990
spec 1982 690 3732
spec 23991 519 23992
spec 23852 512 23993
spec 23839 364 23994
spec 23820 127 23995
spec 23810 112 23996
spec 23804 17 23997
spec 23727 5 23998
spec 23617 1 23999
mp 874 24000 3732
spec 19436 127 19449
mp 19426 24002 19451
mp 878 24003 3732
mp 1391 24001 24004
= 1019 512
imp 24006 89
all 24007
imp 24008 89
* 8278 739
s 24010
= 562 24011
imp 24012 89
all 24013
imp 24014 89
* 1 24011
+ 24016 127
= 798 24017
imp 24018 89
all 24019
imp 24020 89
imp 24021 89
imp 24015 24022
imp 24023 89
* 8295 739
s 24025
= 665 24026
imp 24027 89
all 24028
imp 24029 89
* 1 24026
+ 24031 112
= 798 24032
imp 24033 89
all 24034
imp 24035 89
imp 24036 89
imp 24030 24037
imp 24038 89
* 8312 739
s 24040
= 7 24041
imp 24042 89
all 24043
imp 24044 89
* 1 24041
+ 24046 5
= 798 24047
imp 24048 89
all 24049
imp 24050 89
imp 24051 89
imp 24045 24052
imp 24053 89
imp 24054 89
imp 24039 24055
imp 24056 89
imp 24057 89
imp 24024 24058
imp 24059 89
imp 24060 23565
imp 24009 24061
= 1265 519
imp 24063 89
all 24064
imp 24065 89
* 1021 798
s 24067
= 1019 24068
imp 24069 89
all 24070
imp 24071 89
* 1 24068
+ 24073 364
= 861 24074
imp 24075 89
all 24076
imp 24077 89
imp 24078 89
imp 24072 24079
imp 24080 89
* 1038 798
s 24082
= 169 24083
imp 24084 89
all 24085
imp 24086 89
* 1 24083
+ 24088 17
= 861 24089
imp 24090 89
all 24091
imp 24092 89
imp 24093 89
imp 24087 24094
imp 24095 89
* 1055 798
s 24097
= 7 24098
imp 24099 89
all 24100
imp 24101 89
* 1 24098
+ 24103 5
= 861 24104
imp 24105 89
all 24106
imp 24107 89
imp 24108 89
imp 24102 24109
imp 24110 89
imp 24111 89
imp 24096 24112
imp 24113 89
imp 24114 89
imp 24081 24115
imp 24116 89
imp 24117 23674
imp 24066 24118
all 24119
= 1726 690
imp 24121 89
all 24122
imp 24123 89
* 1266 861
s 24125
= 665 24126
imp 24127 89
all 24128
imp 24129 89
* 1 24126
+ 24131 112
= 1098 24132
imp 24133 89
all 24134
imp 24135 89
imp 24136 89
imp 24130 24137
imp 24138 89
* 1283 861
s 24140
= 169 24141
imp 24142 89
all 24143
imp 24144 89
* 1 24141
+ 24146 17
= 1098 24147
imp 24148 89
all 24149
imp 24150 89
imp 24151 89
imp 24145 24152
imp 24153 89
* 1300 861
s 24155
= 7 24156
imp 24157 89
all 24158
imp 24159 89
* 1 24156
+ 24161 5
= 1098 24162
imp 24163 89
all 24164
imp 24165 89
imp 24166 89
imp 24160 24167
imp 24168 89
imp 24169 89
imp 24154 24170
imp 24171 89
imp 24172 89
imp 24139 24173
imp 24174 89
imp 24175 23765
imp 24124 24176
all 24177
all 24178
spec 15511 112 3732
spec 24179 17 24180
spec 24120 5 24181
spec 24062 1 24182
mp 878 24183 3732
* 8278 519
s 24185
= 562 24186
imp 24187 89
all 24188
imp 24189 89
* 1 24186
+ 24191 127
= 690 24192
imp 24193 89
all 24194
imp 24195 89
imp 24196 89
imp 24190 24197
imp 24198 89
* 8295 519
s 24200
= 665 24201
imp 24202 89
all 24203
imp 24204 89
* 1 24201
+ 24206 112
= 690 24207
imp 24208 89
all 24209
imp 24210 89
imp 24211 89
imp 24205 24212
imp 24213 89
* 8312 519
s 24215
= 7 24216
imp 24217 89
all 24218
imp 24219 89
* 1 24216
+ 24221 5
= 690 24222
imp 24223 89
all 24224
imp 24225 89
imp 24226 89
imp 24220 24227
imp 24228 89
imp 24229 89
imp 24214 24230
imp 24231 89
imp 24232 89
imp 24199 24233
imp 24234 89
imp 24235 24060
imp 24009 24236
imp 23512 24237
* 1021 690
s 24239
= 1019 24240
imp 24241 89
all 24242
imp 24243 89
* 1 24240
+ 24245 364
= 739 24246
imp 24247 89
all 24248
imp 24249 89
imp 24250 89
imp 24244 24251
imp 24252 89
* 1038 690
s 24254
= 169 24255
imp 24256 89
all 24257
imp 24258 89
* 1 24255
+ 24260 17
= 739 24261
imp 24262 89
all 24263
imp 24264 89
imp 24265 89
imp 24259 24266
imp 24267 89
* 1055 690
s 24269
= 7 24270
imp 24271 89
all 24272
imp 24273 89
* 1 24270
+ 24275 5
= 739 24276
imp 24277 89
all 24278
imp 24279 89
imp 24280 89
imp 24274 24281
imp 24282 89
imp 24283 89
imp 24268 24284
imp 24285 89
imp 24286 89
imp 24253 24287
imp 24288 89
imp 24289 24117
imp 24066 24290
imp 23621 24291
all 24292
* 1266 739
s 24294
= 665 24295
imp 24296 89
all 24297
imp 24298 89
* 1 24295
+ 24300 112
= 798 24301
imp 24302 89
all 24303
imp 24304 89
imp 24305 89
imp 24299 24306
imp 24307 89
* 1283 739
s 24309
= 169 24310
imp 24311 89
all 24312
imp 24313 89
* 1 24310
+ 24315 17
= 798 24316
imp 24317 89
all 24318
imp 24319 89
imp 24320 89
imp 24314 24321
imp 24322 89
* 1300 739
s 24324
= 7 24325
imp 24326 89
all 24327
imp 24328 89
* 1 24325
+ 24330 5
= 798 24331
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
imp 24308 24342
imp 24343 89
imp 24344 24175
imp 24124 24345
imp 18545 24346
all 24347
all 24348
imp 3038 7137
imp 2987 24350
imp 18553 24351
all 24352
all 24353
all 24354
imp 2476 7376
imp 878 24356
imp 23813 24357
all 24358
all 24359
all 24360
all 24361
imp 17967 7631
imp 878 24363
imp 23831 24364
all 24365
all 24366
all 24367
all 24368
all 24369
imp 986 13592
imp 878 24371
imp 23843 24372
all 24373
all 24374
all 24375
all 24376
all 24377
all 24378
= 7195 888
imp 24380 89
all 24381
imp 24382 89
imp 24383 89
imp 886 24384
imp 24385 89
= 7195 905
imp 24387 89
all 24388
imp 24389 89
imp 24390 89
imp 903 24391
imp 24392 89
= 7195 922
imp 24394 89
all 24395
imp 24396 89
imp 24397 89
imp 920 24398
imp 24399 89
imp 24400 89
imp 24393 24401
imp 24402 89
imp 24403 89
imp 24386 24404
imp 24405 89
imp 986 24406
imp 878 24407
imp 23863 24408
all 24409
all 24410
all 24411
all 24412
all 24413
all 24414
all 24415
spec 1009 690 3732
spec 24416 519 24417
spec 24379 512 24418
spec 24370 364 24419
spec 24362 127 24420
spec 24355 112 24421
spec 24349 17 24422
spec 24293 5 24423
spec 24238 1 24424
mp 874 24425 3732
mp 878 24426 3732
mp 986 24427 3732
mp 935 24184 24428
mp 1848 24005 24429
intro 24430
intro 24431
gen 24432
gen 24433
gen 24434
gen 24435
intro 24436
intro 24437
gen 24438
gen 24439
gen 24440
gen 24441
gen 24442
mp 2379 23508 24443
intro 24444
mp 1662 3732 3732
intro 24446
intro 24447
mp 2164 3732 24448
intro 24449
dne 24450
mp 1660 24451 3732
intro 24452
mp 1662 3732 24453
= 665 1728
imp 24455 89
all 24456
imp 24457 89
+ 1734 112
= 1733 24459
imp 24460 89
all 24461
imp 24462 89
imp 24463 89
imp 24458 24464
imp 24465 89
imp 3062 1773
imp 24467 89
imp 24468 89
imp 24466 24469
imp 24470 89
imp 24471 89
imp 14929 24472
imp 24473 89
imp 24474 89
all 24475
imp 24476 89
+ 739 519
= 7 24478
imp 24479 89
all 24480
imp 24481 89
= 665 1529
imp 24483 89
all 24484
imp 24485 89
+ 1534 112
= 861 24487
imp 24488 89
all 24489
imp 24490 89
imp 24491 89
imp 24486 24492
imp 24493 89
imp 1692 1573
imp 24495 89
imp 24496 89
imp 24494 24497
imp 24498 89
imp 24499 89
imp 24482 24500
imp 24501 89
imp 24502 89
all 24503
imp 24504 89
imp 24477 24505
imp 23625 24506
imp 21362 24507
imp 2113 2093
imp 24509 89
imp 24510 89
imp 1724 24511
imp 24512 89
imp 24513 89
all 24514
imp 24515 89
imp 2286 2266
imp 24517 89
imp 24518 89
imp 2226 24519
imp 24520 89
imp 24521 89
all 24522
imp 24523 89
imp 24516 24524
imp 23731 24525
imp 21469 24526
all 24527
= 11574 739
imp 24529 89
all 24530
imp 24531 89
imp 3158 3138
imp 24533 89
imp 24534 89
imp 18223 24535
imp 24536 89
imp 24537 89
all 24538
imp 24539 89
+ 861 739
= 7 24541
imp 24542 89
all 24543
imp 24544 89
imp 1796 1776
imp 24546 89
imp 24547 89
imp 24545 24548
imp 24549 89
imp 24550 89
all 24551
imp 24552 89
imp 24540 24553
imp 24532 24554
imp 21608 24555
all 24556
all 24557
imp 2598 2578
imp 24559 89
imp 24560 89
imp 1395 24561
imp 24562 89
imp 24563 89
all 24564
imp 24565 89
+ 1098 364
= 7 24567
imp 24568 89
all 24569
imp 24570 89
imp 24571 24511
imp 24572 89
imp 24573 89
all 24574
imp 24575 89
imp 24566 24576
imp 21681 24577
imp 21677 24578
all 24579
all 24580
all 24581
imp 7258 7238
imp 24583 89
imp 24584 89
imp 1395 24585
imp 24586 89
imp 24587 89
all 24588
imp 24589 89
+ 1733 364
= 7 24591
imp 24592 89
all 24593
imp 24594 89
imp 24595 24535
imp 24596 89
imp 24597 89
all 24598
imp 24599 89
imp 24590 24600
imp 1391 24601
imp 21752 24602
all 24603
all 24604
all 24605
all 24606
imp 7497 7477
imp 24608 89
imp 24609 89
imp 1395 24610
imp 24611 89
imp 24612 89
all 24613
imp 24614 89
imp 1589 24561
imp 24616 89
imp 24617 89
all 24618
imp 24619 89
imp 24615 24620
imp 1391 24621
imp 21822 24622
all 24623
all 24624
all 24625
all 24626
all 24627
imp 7752 7732
imp 24629 89
imp 24630 89
imp 1395 24631
imp 24632 89
imp 24633 89
all 24634
imp 24635 89
= 7195 1597
imp 24637 89
all 24638
imp 24639 89
imp 24640 89
imp 1595 24641
imp 24642 89
= 7195 1612
imp 24644 89
all 24645
imp 24646 89
imp 24647 89
imp 1610 24648
imp 24649 89
= 7195 1627
imp 24651 89
all 24652
imp 24653 89
imp 24654 89
imp 1625 24655
imp 24656 89
imp 24657 89
imp 24650 24658
imp 24659 89
imp 24660 89
imp 24643 24661
imp 24662 89
imp 24663 89
imp 1589 24664
imp 24665 89
imp 24666 89
all 24667
imp 24668 89
imp 24636 24669
imp 1391 24670
imp 21875 24671
all 24672
all 24673
all 24674
all 24675
all 24676
all 24677
imp 13712 13692
imp 24679 89
imp 24680 89
imp 1395 24681
imp 24682 89
imp 24683 89
all 24684
imp 24685 89
imp 24686 1646
imp 1391 24687
imp 22006 24688
all 24689
all 24690
all 24691
all 24692
all 24693
all 24694
all 24695
= 13906 1535
imp 24697 89
all 24698
imp 24699 89
imp 24700 89
imp 1533 24701
imp 24702 89
= 13906 1550
imp 24704 89
all 24705
imp 24706 89
imp 24707 89
imp 1548 24708
imp 24709 89
= 13906 1565
imp 24711 89
all 24712
imp 24713 89
imp 24714 89
imp 1563 24715
imp 24716 89
imp 24717 89
imp 24710 24718
imp 24719 89
imp 24720 89
imp 24703 24721
imp 24722 89
imp 24723 89
imp 1395 24724
imp 24725 89
imp 24726 89
all 24727
imp 24728 89
imp 24729 1646
imp 1391 24730
imp 22027 24731
all 24732
all 24733
all 24734
all 24735
all 24736
all 24737
all 24738
all 24739
spec 1658 798 3732
spec 24740 739 24741
spec 24696 690 24742
spec 24678 519 24743
spec 24628 512 24744
spec 24607 364 24745
spec 24582 127 24746
spec 24558 1 24747
spec 24528 51 24748
spec 24508 5 24749
mp 21337 24750 3732
mp 23516 24751 3732
imp 14929 21259
imp 24753 89
imp 24754 89
all 24755
imp 24756 89
imp 4224 24757
imp 4290 24758
all 24759
imp 18223 21291
imp 24761 89
imp 24762 89
all 24763
imp 24764 89
imp 24765 89
imp 18634 24766
imp 24767 89
imp 24768 89
all 24769
imp 24770 89
imp 4290 24771
imp 18219 24772
all 24773
all 24774
imp 24775 89
imp 24760 24776
imp 24777 89
imp 24778 89
imp 21078 24779
mp 24778 3732 3732
intro 24781
intro 24782
mp 24780 3732 24783
intro 24784
dne 24785
mp 24760 3732 3732
intro 24787
intro 24788
mp 24777 24786 24789
intro 24790
dne 24791
spec 24759 1 24792
mp 1663 24793 3732
mp 1660 24794 3732
mp 2040 24752 24795
intro 24796
intro 24797
gen 24798
mp 2221 3732 24799
= 364 168
imp 20099 21288
imp 24802 89
imp 24803 89
imp 18223 24804
imp 24805 89
imp 24806 89
all 24807
imp 24808 89
imp 24809 89
imp 18634 24810
imp 24811 89
imp 24812 89
all 24813
imp 24814 89
imp 4290 24815
imp 24801 24816
= 1726 2561
imp 24818 89
all 24819
imp 24820 89
+ 2566 519
= 2535 24822
imp 24823 89
all 24824
imp 24825 89
imp 24826 89
imp 24821 24827
imp 24828 89
imp 24829 89
imp 2610 24830
imp 24831 89
imp 24832 89
imp 2598 24833
imp 24834 89
imp 24835 89
imp 18335 24836
imp 24837 89
imp 24838 89
all 24839
imp 24840 89
imp 24841 89
imp 18748 24842
imp 24843 89
imp 24844 89
all 24845
imp 24846 89
imp 4731 24847
imp 18331 24848
all 24849
imp 2500 2138
imp 24851 89
imp 24852 89
imp 2488 24853
imp 24854 89
imp 24855 89
imp 1724 24856
imp 24857 89
imp 24858 89
all 24859
imp 24860 89
imp 4670 24861
imp 4731 24862
all 24863
all 24850
imp 24865 89
imp 24864 24866
imp 24867 89
imp 24868 89
imp 21166 24869
mp 24868 3732 3732
intro 24871
intro 24872
mp 24870 3732 24873
intro 24874
dne 24875
mp 24865 3732 3732
intro 24877
intro 24878
mp 24867 24876 24879
intro 24880
dne 24881
spec 24850 5 24882
spec 24817 1 24883
mp 1720 24884 3732
mp 1663 24885 3732
= 562 1744
imp 24887 89
all 24888
imp 24889 89
+ 1749 127
= 1733 24891
imp 24892 89
all 24893
imp 24894 89
imp 24895 89
imp 24890 24896
imp 24897 89
imp 24898 1773
imp 24899 89
imp 24900 89
imp 21117 24901
imp 24902 89
imp 24903 89
imp 24545 24904
imp 24905 89
imp 24906 89
all 24907
imp 24908 89
= 1019 1728
imp 24910 89
all 24911
imp 24912 89
+ 1734 364
= 1733 24914
imp 24915 89
all 24916
imp 24917 89
imp 24918 89
imp 24913 24919
imp 24920 89
imp 24921 21141
imp 24922 89
imp 24923 89
imp 24545 24924
imp 24925 89
imp 24926 89
all 24927
imp 24928 89
imp 24929 89
imp 24909 24930
imp 24931 89
imp 24932 89
all 24933
imp 24934 89
spec 24933 1 3732
= 562 3106
imp 24937 89
all 24938
imp 24939 89
+ 3111 127
= 2528 24941
imp 24942 89
all 24943
imp 24944 89
imp 24945 89
imp 24940 24946
imp 24947 89
imp 24948 3135
imp 24949 89
imp 24950 89
imp 18626 24951
imp 24952 89
imp 24953 89
imp 18223 24954
imp 24955 89
imp 24956 89
all 24957
imp 24958 89
imp 24959 24909
imp 24532 24960
imp 21608 24961
= 11586 798
imp 24963 89
all 24964
imp 24965 89
+ 1098 798
= 7 24967
imp 24968 89
all 24969
imp 24970 89
imp 24971 21195
imp 24972 89
imp 24973 89
all 24974
imp 24975 89
imp 18748 24976
imp 24966 24977
imp 21677 24978
all 24979
imp 18778 21749
all 24981
all 24982
+ 798 1
= 24984 861
imp 24985 89
all 24986
imp 24987 89
imp 18446 24585
imp 24989 89
imp 24990 89
all 24991
imp 24992 89
+ 1733 861
= 7 24994
imp 24995 89
all 24996
imp 24997 89
imp 24998 24535
imp 24999 89
imp 25000 89
all 25001
imp 25002 89
imp 24993 25003
imp 24988 25004
imp 24983 25005
all 25006
all 25007
* 849 2528
+ 25009 17
s 25010
* 25011 2535
s 25012
= 7 25013
imp 25014 89
all 25015
imp 25016 89
* 1 25013
+ 25018 5
= 7195 25019
imp 25020 89
all 25021
imp 25022 89
imp 25023 89
imp 25017 25024
imp 25025 89
imp 18909 25026
imp 18865 25027
all 25028
all 25029
+ 2050 364
= 7 25031
imp 25032 89
all 25033
imp 25034 89
imp 25035 24561
imp 25036 89
imp 25037 89
all 25038
imp 25039 89
imp 24615 25040
imp 18888 25041
imp 25030 25042
all 25043
all 25044
all 25045
* 849 2535
+ 25047 17
s 25048
* 25049 7195
s 25050
= 7 25051
imp 25052 89
all 25053
imp 25054 89
* 1 25051
+ 25056 5
= 7434 25057
imp 25058 89
all 25059
imp 25060 89
imp 25061 89
imp 25055 25062
imp 25063 89
imp 18935 25064
imp 854 25065
all 25066
all 25067
+ 2528 364
= 7 25069
imp 25070 89
all 25071
imp 25072 89
imp 25073 24585
imp 25074 89
imp 25075 89
all 25076
imp 25077 89
imp 24636 25078
imp 1391 25079
imp 25068 25080
all 25081
all 25082
all 25083
all 25084
* 1109 7434
s 25086
= 7 25087
imp 25088 89
all 25089
imp 25090 89
* 1 25087
+ 25092 5
= 7689 25093
imp 25094 89
all 25095
imp 25096 89
imp 25097 89
imp 25091 25098
imp 25099 89
imp 19087 25100
imp 854 25101
all 25102
all 25103
imp 1589 24610
imp 25105 89
imp 25106 89
all 25107
imp 25108 89
imp 24686 25109
imp 1391 25110
imp 25104 25111
all 25112
all 25113
all 25114
all 25115
all 25116
* 168 13906
s 25118
= 7 25119
imp 25120 89
all 25121
imp 25122 89
* 1 25119
+ 25124 5
= 14272 25125
imp 25126 89
all 25127
imp 25128 89
imp 25129 89
imp 25123 25130
imp 25131 89
= 7892 1117
imp 25133 89
all 25134
imp 25135 89
imp 25136 89
imp 1115 25137
imp 25138 89
imp 25132 25139
imp 854 25140
all 25141
all 25142
imp 13969 13949
imp 25144 89
imp 25145 89
imp 1395 25146
imp 25147 89
imp 25148 89
all 25149
imp 25150 89
= 7689 1597
imp 25152 89
all 25153
imp 25154 89
imp 25155 89
imp 1595 25156
imp 25157 89
= 7689 1612
imp 25159 89
all 25160
imp 25161 89
imp 25162 89
imp 1610 25163
imp 25164 89
= 7689 1627
imp 25166 89
all 25167
imp 25168 89
imp 25169 89
imp 1625 25170
imp 25171 89
imp 25172 89
imp 25165 25173
imp 25174 89
imp 25175 89
imp 25158 25176
imp 25177 89
imp 25178 89
imp 1589 25179
imp 25180 89
imp 25181 89
all 25182
imp 25183 89
imp 25151 25184
imp 1391 25185
imp 25143 25186
all 25187
all 25188
all 25189
all 25190
all 25191
all 25192
* 168 14272
s 25194
= 7 25195
imp 25196 89
all 25197
imp 25198 89
* 1 25195
+ 25200 5
= 14476 25201
imp 25202 89
all 25203
imp 25204 89
imp 25205 89
imp 25199 25206
imp 25207 89
imp 25208 1124
imp 854 25209
all 25210
all 25211
imp 14335 14315
imp 25213 89
imp 25214 89
imp 1395 25215
imp 25216 89
imp 25217 89
all 25218
imp 25219 89
imp 25220 1646
imp 1391 25221
imp 25212 25222
all 25223
all 25224
all 25225
all 25226
all 25227
all 25228
all 25229
= 19320 1100
imp 25231 89
all 25232
imp 25233 89
imp 25234 89
imp 1097 25235
imp 25236 89
imp 25237 1124
imp 854 25238
all 25239
all 25240
= 14476 1535
imp 25242 89
all 25243
imp 25244 89
imp 25245 89
imp 1533 25246
imp 25247 89
= 14476 1550
imp 25249 89
all 25250
imp 25251 89
imp 25252 89
imp 1548 25253
imp 25254 89
= 14476 1565
imp 25256 89
all 25257
imp 25258 89
imp 25259 89
imp 1563 25260
imp 25261 89
imp 25262 89
imp 25255 25263
imp 25264 89
imp 25265 89
imp 25248 25266
imp 25267 89
imp 25268 89
imp 1395 25269
imp 25270 89
imp 25271 89
all 25272
imp 25273 89
imp 25274 1646
imp 1391 25275
imp 25241 25276
all 25277
all 25278
all 25279
all 25280
all 25281
all 25282
all 25283
all 25284
spec 1658 1098 3732
spec 25285 861 25286
spec 25230 798 25287
spec 25193 739 25288
spec 25117 690 25289
spec 25085 519 25290
spec 25046 512 25291
spec 25008 364 25292
spec 24980 5 25293
spec 24962 1 25294
mp 21469 25295 3732
mp 23731 25296 3732
mp 2101 25297 3732
mp 2274 3732 25298
imp 24921 1776
imp 25300 89
imp 25301 89
imp 24545 25302
imp 25303 89
imp 25304 89
all 25305
imp 25306 89
imp 20107 25307
imp 24532 25308
imp 21608 25309
= 1265 2530
imp 25311 89
all 25312
imp 25313 89
+ 2536 512
= 2535 25315
imp 25316 89
all 25317
imp 25318 89
imp 25319 89
imp 25314 25320
imp 25321 89
imp 25322 2578
imp 25323 89
imp 25324 89
imp 18335 25325
imp 25326 89
imp 25327 89
all 25328
imp 25329 89
= 1265 2045
imp 25331 89
all 25332
imp 25333 89
+ 2051 512
= 2050 25335
imp 25336 89
all 25337
imp 25338 89
imp 25339 89
imp 25334 25340
imp 25341 89
imp 25342 2093
imp 25343 89
imp 25344 89
imp 24971 25345
imp 25346 89
imp 25347 89
all 25348
imp 25349 89
imp 25330 25350
imp 24966 25351
imp 21677 25352
all 25353
spec 25008 17 25292
spec 25354 1 25355
spec 25310 112 25356
mp 21469 25357 3732
mp 23731 25358 3732
mp 2149 25359 3732
mp 2322 25299 25360
intro 25361
mp 2325 24936 25362
intro 25363
intro 25364
mp 2149 3732 3732
intro 25366
intro 25367
mp 2151 3732 25368
intro 25369
dne 25370
mp 2149 25365 25371
intro 25372
mp 2101 3732 3732
intro 25374
intro 25375
mp 2151 3732 25376
intro 25377
dne 25378
mp 2101 25373 25379
intro 25380
mp 2152 25381 3732
mp 24935 3732 25382
intro 25383
gen 25384
mp 2154 24886 25385
intro 25386
dne 25387
intro 25388
intro 25389
gen 25390
gen 25391
mp 2332 24800 25392
intro 25393
mp 2335 24454 25394
intro 25395
intro 25396
intro 25397
intro 25398
gen 25399
gen 25400
gen 25401
gen 25402
gen 25403
gen 25404
gen 25405
gen 25406
gen 25407
gen 25408
mp 2351 24445 25409
intro 25410
mp 1847 3732 24448
intro 25412
dne 25413
mp 1660 25414 3732
intro 25415
mp 1662 3732 25416
= 665 1985
imp 25418 89
all 25419
imp 25420 89
+ 1990 112
= 1098 25422
imp 25423 89
all 25424
imp 25425 89
imp 25426 89
imp 25421 25427
imp 25428 89
imp 2013 2263
imp 25430 89
imp 25431 89
imp 25429 25432
imp 25433 89
imp 25434 89
imp 14929 25435
imp 25436 89
imp 25437 89
all 25438
imp 25439 89
= 665 1399
imp 25441 89
all 25442
imp 25443 89
+ 1404 112
= 798 25445
imp 25446 89
all 25447
imp 25448 89
imp 25449 89
imp 25444 25450
imp 25451 89
imp 2194 1447
imp 25453 89
imp 25454 89
imp 25452 25455
imp 25456 89
imp 25457 89
imp 14929 25458
imp 25459 89
imp 25460 89
all 25461
imp 25462 89
imp 25440 25463
imp 23625 25464
imp 23621 25465
imp 1724 24548
imp 25467 89
imp 25468 89
all 25469
imp 25470 89
imp 1724 1579
imp 25472 89
imp 25473 89
all 25474
imp 25475 89
imp 25471 25476
imp 23731 25477
imp 18545 25478
all 25479
imp 18223 24511
imp 25481 89
imp 25482 89
all 25483
imp 25484 89
imp 18223 24519
imp 25486 89
imp 25487 89
all 25488
imp 25489 89
imp 25485 25490
imp 24532 25491
imp 18553 25492
all 25493
all 25494
imp 1395 24535
imp 25496 89
imp 25497 89
all 25498
imp 25499 89
imp 1395 24548
imp 25501 89
imp 25502 89
all 25503
imp 25504 89
imp 25500 25505
imp 21681 25506
imp 18667 25507
all 25508
all 25509
all 25510
imp 854 18779
all 25512
all 25513
imp 1395 24511
imp 25515 89
imp 25516 89
all 25517
imp 25518 89
imp 24566 25519
imp 1391 25520
imp 25514 25521
all 25522
all 25523
all 25524
all 25525
imp 18880 23089
imp 854 25527
all 25528
all 25529
= 2528 1466
imp 25531 89
all 25532
imp 25533 89
imp 25534 89
imp 1464 25535
imp 25536 89
= 2528 1481
imp 25538 89
all 25539
imp 25540 89
imp 25541 89
imp 1479 25542
imp 25543 89
= 2528 1496
imp 25545 89
all 25546
imp 25547 89
imp 25548 89
imp 1494 25549
imp 25550 89
imp 25551 89
imp 25544 25552
imp 25553 89
imp 25554 89
imp 25537 25555
imp 25556 89
imp 25557 89
imp 1395 25558
imp 25559 89
imp 25560 89
all 25561
imp 25562 89
imp 24590 25563
imp 1391 25564
imp 25530 25565
all 25566
all 25567
all 25568
all 25569
all 25570
imp 18909 748
imp 854 25572
all 25573
all 25574
imp 24615 1515
imp 1391 25576
imp 25575 25577
all 25578
all 25579
all 25580
all 25581
all 25582
all 25583
= 7892 863
imp 25585 89
all 25586
imp 25587 89
imp 25588 89
imp 860 25589
imp 25590 89
imp 25591 748
imp 854 25592
all 25593
all 25594
= 7689 1405
imp 25596 89
all 25597
imp 25598 89
imp 25599 89
imp 1403 25600
imp 25601 89
= 7689 1422
imp 25603 89
all 25604
imp 25605 89
imp 25606 89
imp 1420 25607
imp 25608 89
= 7689 1439
imp 25610 89
all 25611
imp 25612 89
imp 25613 89
imp 1437 25614
imp 25615 89
imp 25616 89
imp 25609 25617
imp 25618 89
imp 25619 89
imp 25602 25620
imp 25621 89
imp 25622 89
imp 1395 25623
imp 25624 89
imp 25625 89
all 25626
imp 25627 89
imp 25628 1515
imp 1391 25629
imp 25595 25630
all 25631
all 25632
all 25633
all 25634
all 25635
all 25636
all 25637
spec 1526 739 3732
spec 25638 690 25639
spec 25584 519 25640
spec 25571 512 25641
spec 25526 364 25642
spec 25511 127 25643
spec 25495 1 25644
spec 25480 51 25645
spec 25466 5 25646
mp 23512 25647 3732
mp 23516 25648 3732
= 562 2015
imp 25650 89
all 25651
imp 25652 89
+ 2020 127
= 1098 25654
imp 25655 89
all 25656
imp 25657 89
imp 25658 89
imp 25653 25659
imp 25660 89
imp 25661 89
imp 2013 25662
imp 25663 89
imp 25664 89
imp 1998 25665
imp 25666 89
imp 25667 89
imp 14929 25668
imp 25669 89
imp 25670 89
all 25671
imp 25672 89
imp 4224 25673
imp 4290 25674
all 25675
= 1265 2076
imp 25677 89
all 25678
imp 25679 89
+ 2081 512
= 2050 25681
imp 25682 89
all 25683
imp 25684 89
imp 25685 89
imp 25680 25686
imp 25687 89
imp 25688 89
imp 2125 25689
imp 25690 89
imp 25691 89
imp 2113 25692
imp 25693 89
imp 25694 89
imp 18223 25695
imp 25696 89
imp 25697 89
all 25698
imp 25699 89
imp 25700 89
imp 23544 25701
imp 25702 89
imp 25703 89
all 25704
imp 25705 89
imp 4290 25706
imp 18219 25707
all 25708
all 25709
imp 25710 89
imp 25676 25711
imp 25712 89
imp 25713 89
imp 21078 25714
mp 25713 3732 3732
intro 25716
intro 25717
mp 25715 3732 25718
intro 25719
dne 25720
mp 25676 3732 3732
intro 25722
intro 25723
mp 25712 25721 25724
intro 25725
dne 25726
spec 25675 1 25727
mp 1663 25728 3732
mp 1660 25729 3732
mp 1716 25649 25730
intro 25731
intro 25732
gen 25733
mp 1899 3732 25734
= 1019 2045
imp 25736 89
all 25737
imp 25738 89
+ 2051 364
= 2050 25740
imp 25741 89
all 25742
imp 25743 89
imp 25744 89
imp 25739 25745
imp 25746 89
imp 25747 25692
imp 25748 89
imp 25749 89
imp 18223 25750
imp 25751 89
imp 25752 89
all 25753
imp 25754 89
imp 25755 89
imp 23544 25756
imp 25757 89
imp 25758 89
all 25759
imp 25760 89
imp 4290 25761
imp 24801 25762
= 1726 3121
imp 25764 89
all 25765
imp 25766 89
+ 3126 519
= 2528 25768
imp 25769 89
all 25770
imp 25771 89
imp 25772 89
imp 25767 25773
imp 25774 89
imp 25775 89
imp 3170 25776
imp 25777 89
imp 25778 89
imp 3158 25779
imp 25780 89
imp 25781 89
imp 18335 25782
imp 25783 89
imp 25784 89
all 25785
imp 25786 89
imp 25787 89
imp 23653 25788
imp 25789 89
imp 25790 89
all 25791
imp 25792 89
imp 4731 25793
imp 18331 25794
all 25795
imp 3062 1821
imp 25797 89
imp 25798 89
imp 3050 25799
imp 25800 89
imp 25801 89
imp 1724 25802
imp 25803 89
imp 25804 89
all 25805
imp 25806 89
imp 4670 25807
imp 4731 25808
all 25809
all 25796
imp 25811 89
imp 25810 25812
imp 25813 89
imp 25814 89
imp 21166 25815
mp 25814 3732 3732
intro 25817
intro 25818
mp 25816 3732 25819
intro 25820
dne 25821
mp 25811 3732 3732
intro 25823
intro 25824
mp 25813 25822 25825
intro 25826
dne 25827
spec 25796 5 25828
spec 25763 1 25829
mp 1720 25830 3732
mp 1663 25831 3732
= 562 2000
imp 25833 89
all 25834
imp 25835 89
+ 2005 127
= 1098 25837
imp 25838 89
all 25839
imp 25840 89
imp 25841 89
imp 25836 25842
imp 25843 89
imp 25844 2263
imp 25845 89
imp 25846 89
imp 23585 25847
imp 25848 89
imp 25849 89
imp 18223 25850
imp 25851 89
imp 25852 89
all 25853
imp 25854 89
= 1019 1985
imp 25856 89
all 25857
imp 25858 89
+ 1990 364
= 1098 25860
imp 25861 89
all 25862
imp 25863 89
imp 25864 89
imp 25859 25865
imp 25866 89
= 1265 2015
imp 25868 89
all 25869
imp 25870 89
+ 2020 512
= 1098 25872
imp 25873 89
all 25874
imp 25875 89
imp 25876 89
imp 25871 25877
imp 25878 89
imp 25879 89
imp 2298 25880
imp 25881 89
imp 25882 89
imp 25867 25883
imp 25884 89
imp 25885 89
imp 18223 25886
imp 25887 89
imp 25888 89
all 25889
imp 25890 89
imp 25891 89
imp 25855 25892
imp 25893 89
imp 25894 89
all 25895
imp 25896 89
spec 25895 1 3732
= 562 2061
imp 25899 89
all 25900
imp 25901 89
+ 2066 127
= 2050 25903
imp 25904 89
all 25905
imp 25906 89
imp 25907 89
imp 25902 25908
imp 25909 89
imp 25910 2090
imp 25911 89
imp 25912 89
imp 23536 25913
imp 25914 89
imp 25915 89
imp 18223 25916
imp 25917 89
imp 25918 89
all 25919
imp 25920 89
imp 25921 25855
imp 24532 25922
imp 18553 25923
imp 23653 23702
imp 24966 25925
imp 18667 25926
all 25927
imp 18446 24561
imp 25929 89
imp 25930 89
all 25931
imp 25932 89
imp 18446 24511
imp 25934 89
imp 25935 89
all 25936
imp 25937 89
imp 25933 25938
imp 24988 25939
imp 18782 25940
all 25941
all 25942
imp 24590 25500
imp 18888 25944
imp 18884 25945
all 25946
all 25947
all 25948
imp 24615 24566
imp 1391 25950
imp 18913 25951
all 25952
all 25953
all 25954
all 25955
= 7195 1466
imp 25957 89
all 25958
imp 25959 89
imp 25960 89
imp 1464 25961
imp 25962 89
= 7195 1481
imp 25964 89
all 25965
imp 25966 89
imp 25967 89
imp 1479 25968
imp 25969 89
= 7195 1496
imp 25971 89
all 25972
imp 25973 89
imp 25974 89
imp 1494 25975
imp 25976 89
imp 25977 89
imp 25970 25978
imp 25979 89
imp 25980 89
imp 25963 25981
imp 25982 89
imp 25983 89
imp 1395 25984
imp 25985 89
imp 25986 89
all 25987
imp 25988 89
imp 24636 25989
imp 1391 25990
imp 18946 25991
all 25992
all 25993
all 25994
all 25995
all 25996
imp 24686 1515
imp 1391 25998
imp 19091 25999
all 26000
all 26001
all 26002
all 26003
all 26004
all 26005
= 13906 1405
imp 26007 89
all 26008
imp 26009 89
imp 26010 89
imp 1403 26011
imp 26012 89
= 13906 1422
imp 26014 89
all 26015
imp 26016 89
imp 26017 89
imp 1420 26018
imp 26019 89
= 13906 1439
imp 26021 89
all 26022
imp 26023 89
imp 26024 89
imp 1437 26025
imp 26026 89
imp 26027 89
imp 26020 26028
imp 26029 89
imp 26030 89
imp 26013 26031
imp 26032 89
imp 26033 89
imp 1395 26034
imp 26035 89
imp 26036 89
all 26037
imp 26038 89
imp 26039 1515
imp 1391 26040
imp 19283 26041
all 26042
all 26043
all 26044
all 26045
all 26046
all 26047
all 26048
spec 1526 861 3732
spec 26049 798 26050
spec 26006 739 26051
spec 25997 690 26052
spec 25956 519 26053
spec 25949 512 26054
spec 25943 364 26055
spec 25928 5 26056
spec 25924 1 26057
mp 18545 26058 3732
mp 23731 26059 3732
mp 1784 26060 3732
mp 1919 3732 26061
imp 25747 2093
imp 26063 89
imp 26064 89
imp 18223 26065
imp 26066 89
imp 26067 89
all 26068
imp 26069 89
imp 25867 2266
imp 26071 89
imp 26072 89
imp 18223 26073
imp 26074 89
imp 26075 89
all 26076
imp 26077 89
imp 26070 26078
imp 24532 26079
imp 18553 26080
= 1265 3091
imp 26082 89
all 26083
imp 26084 89
+ 3096 512
= 2528 26086
imp 26087 89
all 26088
imp 26089 89
imp 26090 89
imp 26085 26091
imp 26092 89
imp 26093 3138
imp 26094 89
imp 26095 89
imp 18335 26096
imp 26097 89
imp 26098 89
all 26099
imp 26100 89
= 1265 1728
imp 26102 89
all 26103
imp 26104 89
+ 1734 512
= 1733 26106
imp 26107 89
all 26108
imp 26109 89
imp 26110 89
imp 26105 26111
imp 26112 89
imp 26113 1776
imp 26114 89
imp 26115 89
imp 18335 26116
imp 26117 89
imp 26118 89
all 26119
imp 26120 89
imp 26101 26121
imp 24966 26122
imp 18667 26123
all 26124
spec 25943 17 26055
spec 26125 1 26126
spec 26081 112 26127
mp 18545 26128 3732
mp 23731 26129 3732
mp 1832 26130 3732
mp 1955 26062 26131
intro 26132
mp 1958 25898 26133
intro 26134
intro 26135
mp 1832 3732 3732
intro 26137
intro 26138
mp 1834 3732 26139
intro 26140
dne 26141
mp 1832 26136 26142
intro 26143
mp 1784 3732 3732
intro 26145
intro 26146
mp 1834 3732 26147
intro 26148
dne 26149
mp 1784 26144 26150
intro 26151
mp 1835 26152 3732
mp 25897 3732 26153
intro 26154
gen 26155
mp 1837 25832 26156
intro 26157
dne 26158
intro 26159
intro 26160
gen 26161
gen 26162
mp 1965 25735 26163
intro 26164
mp 1968 25417 26165
intro 26166
intro 26167
intro 26168
intro 26169
gen 26170
gen 26171
gen 26172
gen 26173
gen 26174
gen 26175
gen 26176
gen 26177
gen 26178
mp 1983 25411 26179
intro 26180
imp 22859 89
imp 2170 26182
imp 26183 89
imp 26184 89
all 26185
imp 26186 89
s 22305
+ 26188 1
= 26189 1585
imp 26190 89
all 26191
imp 26192 89
imp 22362 89
imp 26193 26194
imp 26195 89
spec 26185 11682 3732
= 11769 5
imp 26198 89
all 26199
imp 26200 89
+ 127 512
= 1 1585
spec 22897 127 22898
refl 1180
law 26205
subst 26203 1180 26202 26204 26206
+ 512 690
= 7 26208
imp 26209 89
all 26210
imp 26211 89
subst 22860 11682 22905 22907 22862
= 18783 519
imp 26214 89
all 26215
imp 26216 89
= 11574 5
imp 26218 89
all 26219
imp 26220 89
+ 512 5
= 22890 26222
imp 26223 89
all 26224
imp 26225 89
imp 26221 26226
imp 683 26227
= 665 519
imp 26229 89
all 26230
imp 26231 89
+ 112 17
s 26233
+ 26234 1
= 26235 22305
imp 26236 89
all 26237
imp 26238 89
imp 108 26239
imp 26232 26240
all 26241
spec 731 1 3732
spec 730 127 26243
spec 26242 512 26244
spec 26228 512 26245
mp 1395 26246 3732
spec 92 512 3732
mp 26217 26247 26248
subst 26212 22905 11682 26213 26249
subst 26201 26202 1180 26207 26250
mp 26193 3732 26251
imp 22231 22419
imp 22180 26253
imp 21362 26254
imp 22288 22480
imp 22237 26256
imp 21469 26257
all 26258
imp 7376 22541
imp 2987 26260
imp 21608 26261
all 26262
all 26263
imp 7631 22604
imp 22295 26265
imp 21677 26266
all 26267
all 26268
all 26269
imp 13592 22668
imp 878 26271
imp 21752 26272
all 26273
all 26274
all 26275
all 26276
imp 13848 22726
imp 878 26278
imp 21822 26279
all 26280
all 26281
all 26282
all 26283
all 26284
imp 14214 22761
imp 878 26286
imp 21875 26287
all 26288
all 26289
all 26290
all 26291
all 26292
all 26293
imp 19905 1237
imp 878 26295
imp 22006 26296
all 26297
all 26298
all 26299
all 26300
all 26301
all 26302
all 26303
imp 22807 1237
imp 878 26305
imp 22027 26306
all 26307
all 26308
all 26309
all 26310
all 26311
all 26312
all 26313
all 26314
spec 1249 798 3732
spec 26315 739 26316
spec 26304 690 26317
spec 26294 519 26318
spec 26285 512 26319
spec 26277 364 26320
spec 26270 1 26321
spec 26264 112 26322
spec 26259 17 26323
spec 26255 5 26324
mp 21337 26325 3732
imp 19444 186
imp 683 26327
spec 15726 127 15727
spec 26328 364 26329
mp 1395 26330 3732
mp 23516 26331 3732
mp 1667 26326 26332
mp 1578 26333 3732
mp 22362 26252 26334
intro 26335
mp 26196 26197 26336
intro 26337
intro 26338
mp 1578 3732 3732
intro 26340
intro 26341
mp 1580 3732 26342
intro 26343
dne 26344
mp 1578 26339 26345
intro 26346
mp 1395 3732 3732
intro 26348
intro 26349
mp 1580 3732 26350
intro 26351
dne 26352
mp 1395 26347 26353
intro 26354
mp 1581 26355 3732
mp 26187 3732 26356
intro 26357
gen 26358
mp 1583 3732 26359
intro 26360
dne 26361
intro 26362
intro 26363
intro 26364
gen 26365
gen 26366
gen 26367
gen 26368
gen 26369
gen 26370
gen 26371
gen 26372
gen 26373
gen 26374
mp 1659 26181 26375
intro 26376
= 1019 1591
imp 26378 89
all 26379
imp 26380 89
+ 1596 364
= 739 26382
imp 26383 89
all 26384
imp 26385 89
imp 26386 89
imp 26381 26387
imp 26388 89
= 562 1606
imp 26390 89
all 26391
imp 26392 89
+ 1611 127
= 739 26394
imp 26395 89
all 26396
imp 26397 89
imp 26398 89
imp 26393 26399
imp 26400 89
imp 26401 1885
imp 26402 89
imp 26403 89
imp 26389 26404
imp 26405 89
imp 26406 89
imp 1667 26407
imp 26408 89
imp 26409 89
all 26410
imp 26411 89
spec 26410 1 3732
* 14776 798
s 26414
= 1019 26415
imp 26416 89
all 26417
imp 26418 89
* 1 26415
+ 26420 364
= 861 26421
imp 26422 89
all 26423
imp 26424 89
imp 26425 89
imp 26419 26426
imp 26427 89
* 14793 798
s 26429
= 562 26430
imp 26431 89
all 26432
imp 26433 89
* 1 26430
+ 26435 127
= 861 26436
imp 26437 89
all 26438
imp 26439 89
imp 26440 89
imp 26434 26441
imp 26442 89
* 14810 798
s 26444
= 7 26445
imp 26446 89
all 26447
imp 26448 89
* 1 26445
+ 26450 5
= 861 26451
imp 26452 89
all 26453
imp 26454 89
imp 26455 89
imp 26449 26456
imp 26457 89
imp 26458 89
imp 26443 26459
imp 26460 89
imp 26461 89
imp 26428 26462
imp 26463 89
* 14776 690
s 26465
= 1019 26466
imp 26467 89
all 26468
imp 26469 89
* 1 26466
+ 26471 364
= 739 26472
imp 26473 89
all 26474
imp 26475 89
imp 26476 89
imp 26470 26477
imp 26478 89
* 14793 690
s 26480
= 562 26481
imp 26482 89
all 26483
imp 26484 89
* 1 26481
+ 26486 127
= 739 26487
imp 26488 89
all 26489
imp 26490 89
imp 26491 89
imp 26485 26492
imp 26493 89
* 14810 690
s 26495
= 7 26496
imp 26497 89
all 26498
imp 26499 89
* 1 26496
+ 26501 5
= 739 26502
imp 26503 89
all 26504
imp 26505 89
imp 26506 89
imp 26500 26507
imp 26508 89
imp 26509 89
imp 26494 26510
imp 26511 89
imp 26512 89
imp 26479 26513
imp 26514 89
imp 26464 26515
imp 22180 26516
imp 23621 26517
* 8073 861
s 26519
= 1265 26520
imp 26521 89
all 26522
imp 26523 89
* 1 26520
+ 26525 512
= 1098 26526
imp 26527 89
all 26528
imp 26529 89
imp 26530 89
imp 26524 26531
imp 26532 89
* 8090 861
s 26534
= 169 26535
imp 26536 89
all 26537
imp 26538 89
* 1 26535
+ 26540 17
= 1098 26541
imp 26542 89
all 26543
imp 26544 89
imp 26545 89
imp 26539 26546
imp 26547 89
* 8107 861
s 26549
= 7 26550
imp 26551 89
all 26552
imp 26553 89
* 1 26550
+ 26555 5
= 1098 26556
imp 26557 89
all 26558
imp 26559 89
imp 26560 89
imp 26554 26561
imp 26562 89
imp 26563 89
imp 26548 26564
imp 26565 89
imp 26566 89
imp 26533 26567
imp 26568 89
* 8073 739
s 26570
= 1265 26571
imp 26572 89
all 26573
imp 26574 89
* 1 26571
+ 26576 512
= 798 26577
imp 26578 89
all 26579
imp 26580 89
imp 26581 89
imp 26575 26582
imp 26583 89
* 8090 739
s 26585
= 169 26586
imp 26587 89
all 26588
imp 26589 89
* 1 26586
+ 26591 17
= 798 26592
imp 26593 89
all 26594
imp 26595 89
imp 26596 89
imp 26590 26597
imp 26598 89
* 8107 739
s 26600
= 7 26601
imp 26602 89
all 26603
imp 26604 89
* 1 26601
+ 26606 5
= 798 26607
imp 26608 89
all 26609
imp 26610 89
imp 26611 89
imp 26605 26612
imp 26613 89
imp 26614 89
imp 26599 26615
imp 26616 89
imp 26617 89
imp 26584 26618
imp 26619 89
imp 26569 26620
imp 22237 26621
imp 18545 26622
all 26623
imp 7137 3038
imp 2987 26625
imp 18553 26626
all 26627
all 26628
imp 7376 2476
imp 22295 26630
imp 18667 26631
all 26632
all 26633
all 26634
imp 7631 7137
imp 878 26636
imp 25514 26637
all 26638
all 26639
all 26640
all 26641
imp 13592 23463
imp 878 26643
imp 25530 26644
all 26645
all 26646
all 26647
all 26648
all 26649
imp 13848 986
imp 878 26651
imp 25575 26652
all 26653
all 26654
all 26655
all 26656
all 26657
all 26658
= 7434 888
imp 26660 89
all 26661
imp 26662 89
imp 26663 89
imp 886 26664
imp 26665 89
= 7434 905
imp 26667 89
all 26668
imp 26669 89
imp 26670 89
imp 903 26671
imp 26672 89
= 7434 922
imp 26674 89
all 26675
imp 26676 89
imp 26677 89
imp 920 26678
imp 26679 89
imp 26680 89
imp 26673 26681
imp 26682 89
imp 26683 89
imp 26666 26684
imp 26685 89
imp 26686 986
imp 878 26687
imp 25595 26688
all 26689
all 26690
all 26691
all 26692
all 26693
all 26694
all 26695
spec 997 739 3732
spec 26696 690 26697
spec 26659 519 26698
spec 26650 512 26699
spec 26642 364 26700
spec 26635 1 26701
spec 26629 112 26702
spec 26624 17 26703
spec 26518 5 26704
mp 23512 26705 3732
mp 1667 26706 26332
mp 1452 26707 3732
mp 1509 26348 26708
intro 26709
mp 1512 26413 26710
intro 26711
intro 26712
mp 1452 3732 3732
intro 26714
intro 26715
mp 1454 3732 26716
intro 26717
dne 26718
mp 1452 26713 26719
intro 26720
mp 1454 3732 26350
intro 26722
dne 26723
mp 1395 26721 26724
intro 26725
mp 1455 26726 3732
mp 26412 3732 26727
intro 26728
gen 26729
mp 1457 3732 26730
intro 26731
dne 26732
intro 26733
intro 26734
intro 26735
gen 26736
gen 26737
gen 26738
gen 26739
gen 26740
gen 26741
gen 26742
gen 26743
gen 26744
mp 1527 26377 26745
intro 26746
imp 318 17307
imp 121 26748
spec 214 5 3732
spec 26749 1 26750
= 665 6
imp 26752 89
all 26753
imp 26754 89
imp 26755 121
spec 306 5 3732
spec 26756 1 26757
= 168 1
imp 26759 15723
spec 110 6 3732
spec 26760 193 26761
mp 1384 26762 3732
mp 173 26758 26763
mp 108 26751 26764
spec 306 1 3732
spec 305 5 26766
= 193 6
= 6 1
imp 26769 186
spec 110 193 3732
spec 26770 6 26771
refl 6
law 26773
subst 18209 6 193 3732 26774
mp 26768 26772 26775
mp 15335 26767 26776
mp 204 26765 26777
intro 26778
gen 26779
gen 26780
mp 1387 26747 26781
intro 26782
= 7 12977
imp 26784 89
all 26785
imp 26786 89
+ 12982 5
= 798 26788
imp 26789 89
all 26790
imp 26791 89
imp 26792 89
imp 26787 26793
imp 26794 89
= 512 1
imp 26795 26796
imp 20229 26797
= 169 13070
imp 26799 89
all 26800
imp 26801 89
+ 13075 17
= 861 26803
imp 26804 89
all 26805
imp 26806 89
imp 26807 89
imp 26802 26808
imp 26809 89
= 7 13070
imp 26811 89
all 26812
imp 26813 89
+ 13075 5
= 861 26815
imp 26816 89
all 26817
imp 26818 89
imp 26819 89
imp 26814 26820
imp 26821 89
imp 26822 104
imp 26810 26823
all 26824
* 222 861
s 26826
= 169 26827
imp 26828 89
all 26829
imp 26830 89
* 1 26827
+ 26832 17
= 1098 26833
imp 26834 89
all 26835
imp 26836 89
imp 26837 89
imp 26831 26838
imp 26839 89
= 7 26827
imp 26841 89
all 26842
imp 26843 89
+ 26832 5
= 1098 26845
imp 26846 89
all 26847
imp 26848 89
imp 26849 89
imp 26844 26850
imp 26851 89
imp 26852 104
imp 26840 26853
all 26854
all 26855
= 1733 462
imp 26857 89
all 26858
imp 26859 89
imp 26860 89
imp 460 26861
imp 26862 89
= 1733 617
imp 26864 89
all 26865
imp 26866 89
imp 26867 89
imp 616 26868
imp 26869 89
imp 26870 104
imp 26863 26871
all 26872
all 26873
all 26874
spec 630 690 3732
spec 26875 519 26876
spec 26856 1020 26877
spec 26825 364 26878
spec 26798 17 26879
mp 1281 26880 3732
mp 1333 26881 3732
mp 1364 3732 26882
= 7 12992
imp 26884 89
all 26885
imp 26886 89
+ 12997 5
= 798 26888
imp 26889 89
all 26890
imp 26891 89
imp 26892 89
imp 26887 26893
imp 26894 89
imp 26895 22906
imp 20241 26896
= 7 13085
imp 26898 89
all 26899
imp 26900 89
+ 13090 5
= 861 26902
imp 26903 89
all 26904
imp 26905 89
imp 26906 89
imp 26901 26907
imp 26908 89
imp 26909 104
imp 13098 26910
all 26911
spec 26856 1037 26877
spec 26912 127 26913
spec 26897 5 26914
mp 1298 26915 3732
mp 1345 26916 3732
mp 1365 3732 26917
imp 13020 17696
imp 20253 26919
imp 13113 104
imp 20295 26921
all 26922
spec 26856 1054 26877
spec 26923 112 26924
spec 26920 1 26925
mp 1315 26926 3732
mp 1357 26927 3732
mp 1366 26918 26928
intro 26929
mp 1369 26883 26930
intro 26931
intro 26932
mp 1357 3732 3732
intro 26934
intro 26935
mp 1359 3732 26936
intro 26937
dne 26938
mp 1357 26933 26939
intro 26940
mp 1345 3732 3732
intro 26942
intro 26943
mp 1359 3732 26944
intro 26945
dne 26946
mp 1345 26941 26947
intro 26948
mp 1360 3732 3732
intro 26950
intro 26951
mp 1362 3732 26952
intro 26953
dne 26954
mp 1360 26949 26955
intro 26956
mp 1333 3732 3732
intro 26958
intro 26959
mp 1362 3732 26960
intro 26961
dne 26962
mp 1333 26957 26963
intro 26964
mp 1363 26965 3732
intro 26966
mp 1315 3732 3732
intro 26968
intro 26969
mp 1317 3732 26970
intro 26971
dne 26972
mp 1315 26967 26973
intro 26974
mp 1298 3732 3732
intro 26976
intro 26977
mp 1317 3732 26978
intro 26979
dne 26980
mp 1298 26975 26981
intro 26982
mp 1318 3732 3732
intro 26984
intro 26985
mp 1320 3732 26986
intro 26987
dne 26988
mp 1318 26983 26989
intro 26990
mp 1281 3732 3732
intro 26992
intro 26993
mp 1320 3732 26994
intro 26995
dne 26996
mp 1281 26991 26997
intro 26998
mp 1321 26999 3732
intro 27000
intro 27001
gen 27002
gen 27003
gen 27004
gen 27005
gen 27006
gen 27007
gen 27008
gen 27009
gen 27010
mp 1383 26783 27011
intro 27012
= 7 19643
imp 27014 89
all 27015
imp 27016 89
+ 19648 5
= 861 27018
imp 27019 89
all 27020
imp 27021 89
imp 27022 89
imp 27017 27023
imp 27024 89
imp 27025 89
all 27026
imp 1107 89
all 27028
imp 27029 89
= 1733 257
imp 27031 89
all 27032
imp 27033 89
imp 27034 89
imp 246 27035
imp 27036 89
imp 27037 89
all 27038
imp 27039 89
all 27040
spec 274 739 3732
spec 27041 690 27042
spec 27030 2352 27043
= 7 19697
imp 27045 89
all 27046
imp 27047 89
+ 19702 5
= 1098 27049
imp 27050 89
all 27051
imp 27052 89
imp 27053 89
imp 27048 27054
imp 27055 89
* 849 1585
s 27057
* 27058 690
s 27059
= 562 27060
imp 27061 89
all 27062
imp 27063 89
* 1 27060
+ 27065 127
= 739 27066
imp 27067 89
all 27068
imp 27069 89
imp 27070 89
imp 27064 27071
imp 27072 89
= 7 27060
imp 27074 89
all 27075
imp 27076 89
+ 27065 5
= 739 27078
imp 27079 89
all 27080
imp 27081 89
imp 27082 89
imp 27077 27083
imp 27084 89
* 849 2166
s 27086
* 27087 739
s 27088
= 169 27089
imp 27090 89
all 27091
imp 27092 89
* 1 27089
+ 27094 17
= 798 27095
imp 27096 89
all 27097
imp 27098 89
imp 27099 89
imp 27093 27100
imp 27101 89
= 7 27089
imp 27103 89
all 27104
imp 27105 89
+ 27094 5
= 798 27107
imp 27108 89
all 27109
imp 27110 89
imp 27111 89
imp 27106 27112
imp 27113 89
imp 27114 104
imp 27102 27115
* 849 24478
s 27117
* 27118 798
s 27119
= 169 27120
imp 27121 89
all 27122
imp 27123 89
* 1 27120
+ 27125 17
= 861 27126
imp 27127 89
all 27128
imp 27129 89
imp 27130 89
imp 27124 27131
imp 27132 89
= 7 27120
imp 27134 89
all 27135
imp 27136 89
+ 27125 5
= 861 27138
imp 27139 89
all 27140
imp 27141 89
imp 27142 89
imp 27137 27143
imp 27144 89
imp 27145 104
imp 27133 27146
all 27147
spec 26856 1181 26877
spec 27148 1 27149
spec 27116 112 27150
* 6 739
s 27152
= 169 27153
imp 27154 89
all 27155
imp 27156 89
* 1 27153
+ 27158 17
= 798 27159
imp 27160 89
all 27161
imp 27162 89
imp 27163 89
imp 27157 27164
imp 27165 89
+ 1020 879
+ 850 8277
= 27168 1
+ 512 512
+ 512 27170
+ 127 27171
+ 127 27172
+ 127 27173
= 1 27057
= 27057 1
+ 51 51
+ 51 27177
* 27178 26202
+ 364 519
* 27178 27180
= 27181 1
+ 127 27170
+ 127 27183
+ 26202 27184
+ 519 519
+ 364 27186
+ 364 27187
+ 27180 27188
= 27189 1
+ 512 27184
+ 127 27191
+ 519 27188
+ 364 27193
= 27194 11613
= 27193 1
+ 512 27183
+ 127 27197
+ 519 27187
+ 364 27199
= 27200 11613
+ 519 11613
+ 364 18783
= 27202 27203
+ 690 8
+ 5 11574
= 27205 27206
all 27207
spec 34 512 3732
spec 27208 127 27209
spec 27204 27170 27210
refl 27198
law 27212
subst 27201 27197 27172 27211 27213
spec 27204 27183 27210
subst 27196 27198 27173 27214 27215
refl 27192
law 27217
subst 27195 27191 27173 27216 27218
+ 27180 1
= 27220 27203
+ 26222 1
= 27222 11681
all 27223
spec 23 127 3732
spec 27224 512 27225
spec 27221 27184 27226
subst 27190 27192 27174 27219 27227
* 51 26202
* 27177 26202
+ 27229 27230
* 51 27180
* 27177 27180
+ 27232 27233
= 27234 1
+ 26202 27230
+ 27180 27233
= 27237 27220
= 27233 1
+ 26202 26202
+ 27180 27180
= 27241 1
+ 512 26202
+ 127 27243
+ 519 27180
+ 364 27245
= 27246 11613
spec 27204 512 27210
refl 27244
law 27249
subst 27247 27243 27183 27248 27250
spec 27221 26202 27226
subst 27242 27244 27184 27251 27252
+ 27229 27229
+ 27232 27232
= 27255 1
+ 26202 27229
+ 27180 27232
= 27258 27220
= 27232 1
* 51 127
* 51 512
+ 27261 27262
* 51 364
* 51 519
+ 27264 27265
= 27266 1
+ 127 27262
+ 364 27265
= 27269 11613
spec 56 512 3732
refl 27268
law 27272
subst 27270 27262 512 27271 27273
+ 1 27265
= 27266 27275
spec 56 127 3732
refl 27263
law 27278
subst 27276 27261 127 27277 27279
subst 27267 27268 26202 27274 27280
* 51 11613
+ 27264 55
= 27282 27283
* 51 8
* 51 5
+ 27286 55
= 27285 27287
all 27288
spec 74 51 3732
spec 27289 127 27290
spec 27284 512 27291
subst 27260 27263 26202 27281 27292
refl 27257
law 27294
subst 27259 27229 26202 27293 27295
+ 1 27232
= 27255 27297
refl 27254
law 27299
subst 27298 27229 26202 27293 27300
subst 27256 27257 27240 27296 27301
* 27177 1
+ 55 55
= 27303 27304
* 11599 1
+ 55 59
= 27306 27307
all 27308
spec 80 51 3732
spec 27309 51 27310
spec 27305 26202 27311
subst 27239 27254 27240 27302 27312
subst 27239 27240 27184 27253 27313
refl 27236
law 27315
subst 27238 27230 27184 27314 27316
+ 1 27233
= 27234 27318
refl 27231
law 27320
subst 27319 27229 26202 27293 27321
subst 27235 27236 27185 27317 27322
* 27178 1
+ 55 27303
= 27324 27325
spec 27309 27177 27310
spec 27326 26202 27327
subst 27182 27231 27185 27323 27328
subst 27182 27185 27174 27228 27329
* 27178 1180
* 27178 1585
= 27332 27324
refl 27331
law 27334
subst 27333 1180 26202 26204 27335
* 1 1585
= 27057 27337
= 849 1
+ 27177 51
+ 27177 1
+ 51 216
= 27341 27342
spec 11603 51 11604
spec 27343 51 27344
s 27177
= 1 27340
= 27340 1
+ 27177 0
s 27349
= 27350 193
add0 27177
law 27352
refl 27350
law 27354
subst 27351 27349 27177 27353 27355
addS 27177 0
law 27357
subst 27348 27350 27346 27356 27358
refl 27340
law 27360
subst 27347 27340 27346 27359 27361
= 849 193
= 1 27177
= 27177 1
+ 51 0
s 27366
= 27367 193
add0 51
law 27369
refl 27367
law 27371
subst 27368 27366 51 27370 27372
addS 51 0
law 27374
subst 27365 27367 848 27373 27375
refl 27177
law 27377
subst 27364 27177 848 27376 27378
refl 849
law 27380
subst 27363 848 27177 27379 27381
subst 27339 27346 27340 27362 27382
subst 27339 27340 27178 27345 27383
refl 1181
law 27385
subst 27338 849 27178 27384 27386
subst 27176 27331 27179 27336 27387
subst 27176 27179 27174 27330 27388
subst 27175 1181 27174 27389 27386
+ 127 127
+ 127 27391
+ 27171 27392
+ 519 27186
+ 364 364
+ 364 27395
+ 27394 27396
= 27397 1
+ 127 27184
+ 512 27399
+ 364 27188
+ 519 27401
= 27402 1
spec 27204 27184 27210
subst 27403 27192 27174 27219 27404
+ 27170 27392
+ 512 27406
+ 27186 27396
+ 519 27408
= 27409 18783
= 27408 1
+ 127 26202
+ 127 27412
+ 512 27413
+ 364 27180
+ 364 27415
+ 519 27416
= 27417 1
+ 512 27412
+ 127 27419
+ 519 27415
+ 364 27421
= 27422 11613
= 27421 1
spec 27204 26202 27210
subst 27424 27244 27184 27251 27425
refl 27420
law 27427
subst 27423 27419 27184 27426 27428
spec 27204 27412 27210
subst 27418 27420 27399 27429 27430
+ 512 27392
+ 512 27432
+ 519 27396
+ 519 27434
= 27435 18783
= 27434 1
+ 512 27391
+ 127 27438
+ 519 27395
+ 364 27440
= 27441 11613
= 27440 1
+ 127 1180
+ 364 1585
= 27445 11613
refl 27444
law 27447
subst 27446 1180 26202 26204 27448
spec 27204 127 27210
subst 27443 27444 27412 27449 27450
refl 27439
law 27452
subst 27442 27438 27412 27451 27453
spec 27204 27391 27210
subst 27437 27439 27413 27454 27455
refl 27433
law 27457
subst 27436 27432 27413 27456 27458
+ 27186 1
+ 519 18783
= 27460 27461
+ 690 5
+ 27463 1
= 27464 27205
all 27465
spec 23 512 3732
spec 27466 512 27467
spec 27462 27392 27468
subst 27411 27433 27414 27459 27469
subst 27411 27414 27399 27431 27470
refl 27407
law 27472
subst 27410 27406 27399 27471 27473
+ 27394 1
+ 519 27460
= 27475 27476
spec 27466 27170 27467
spec 27477 27392 27478
subst 27398 27407 27400 27474 27479
subst 27398 27400 27174 27405 27480
+ 27171 879
+ 27394 8277
= 27483 27475
= 8277 1
* 27178 127
* 27178 364
= 27487 1
* 27177 127
+ 27261 27489
* 27177 364
+ 27264 27491
= 27492 1
+ 127 27489
+ 364 27491
= 27495 11613
= 27491 1
+ 27261 27261
+ 27264 27264
= 27499 1
+ 127 27261
+ 364 27264
= 27502 11613
refl 27501
law 27504
subst 27503 27261 127 27277 27505
+ 1 27264
= 27499 27507
refl 27498
law 27509
subst 27508 27261 127 27277 27510
subst 27500 27501 27391 27506 27511
spec 27305 127 27311
subst 27497 27498 27391 27512 27513
refl 27494
law 27515
subst 27496 27489 27391 27514 27516
+ 1 27491
= 27492 27518
refl 27490
law 27520
subst 27519 27261 127 27277 27521
subst 27493 27494 27392 27517 27522
spec 27326 127 27327
subst 27488 27490 27392 27523 27524
* 1 364
= 8277 27526
refl 879
law 27528
subst 27527 849 27178 27384 27529
subst 27485 27486 27392 27525 27530
refl 27482
law 27532
subst 27484 879 27392 27531 27533
+ 1 8277
= 27168 27535
= 850 1
* 27178 512
* 27178 519
= 27539 1
* 27177 512
+ 27262 27541
* 27177 519
+ 27265 27543
= 27544 1
+ 512 27541
+ 519 27543
= 27547 18783
= 27543 1
+ 27262 27262
+ 27265 27265
= 27551 1
+ 512 27262
+ 519 27265
= 27554 18783
refl 27553
law 27556
subst 27555 27262 512 27271 27557
= 27551 27275
refl 27550
law 27560
subst 27559 27262 512 27271 27561
subst 27552 27553 27170 27558 27562
spec 27305 512 27311
subst 27549 27550 27170 27563 27564
refl 27546
law 27566
subst 27548 27541 27170 27565 27567
+ 1 27543
= 27544 27569
refl 27542
law 27571
subst 27570 27262 512 27271 27572
subst 27545 27546 27171 27568 27573
spec 27326 512 27327
subst 27540 27542 27171 27574 27575
* 1 519
= 850 27577
refl 1020
law 27579
subst 27578 849 27178 27384 27580
subst 27537 27538 27171 27576 27581
refl 27167
law 27583
subst 27536 1020 27171 27582 27584
subst 27169 27482 27393 27534 27585
subst 27169 27393 27174 27481 27586
subst 27169 27174 1181 27390 27587
+ 8278 1
= 27589 1020
imp 27590 89
all 27591
imp 27592 89
+ 1021 1
= 27594 850
imp 27595 89
all 27596
imp 27597 89
+ 1011 1020
s 27599
* 27600 739
s 27601
= 7 27602
imp 27603 89
all 27604
imp 27605 89
* 1 27602
+ 27607 5
= 798 27608
imp 27609 89
all 27610
imp 27611 89
imp 27612 89
imp 27606 27613
imp 27614 89
imp 27056 27615
imp 27598 27616
spec 21336 879 3732
spec 27617 1 27618
+ 6071 1
= 27620 1020
imp 27621 89
all 27622
imp 27623 89
= 27589 6071
imp 27625 89
all 27626
imp 27627 89
= 27594 6145
imp 27629 89
all 27630
imp 27631 89
+ 6145 1
= 27633 5
imp 27634 89
all 27635
imp 27636 89
= 27594 5
imp 27638 89
all 27639
imp 27640 89
imp 27637 27641
imp 27632 27642
+ 1266 1
= 27644 17
imp 27645 89
all 27646
imp 27647 89
= 27644 5
imp 27649 89
all 27650
imp 27651 89
imp 108 27652
imp 27648 27653
all 27654
spec 125 880 3732
spec 27655 6153 27656
spec 27643 8277 27657
+ 880 848
= 27659 6153
spec 27626 848 3732
+ 8278 848
= 27662 1
+ 51 27392
+ 51 27664
+ 51 27665
= 1 6071
= 6071 1
* 27178 11557
* 27178 11560
= 27670 1
+ 51 27391
+ 51 27672
+ 11557 27673
+ 51 27395
+ 51 27675
+ 11560 27676
= 27677 1
+ 127 27673
+ 51 27679
+ 364 27676
+ 51 27681
= 27682 216
= 27681 1
+ 127 27672
+ 51 27685
+ 364 27675
+ 51 27687
= 27688 216
spec 11680 27391 11687
refl 27686
law 27691
subst 27689 27685 27664 27690 27692
spec 11680 27672 11687
subst 27684 27686 27665 27693 27694
refl 27680
law 27696
subst 27683 27679 27665 27695 27697
spec 11693 27673 11694
subst 27678 27680 27666 27698 27699
* 51 11557
* 27177 11557
+ 27701 27702
* 51 11560
* 27177 11560
+ 27704 27705
= 27706 1
+ 11557 27702
+ 11560 27705
= 27709 11692
= 27705 1
+ 11557 11557
+ 11560 11560
= 27713 1
+ 127 11557
+ 51 27715
+ 364 11560
+ 51 27717
= 27718 216
spec 11680 127 11687
refl 27716
law 27721
subst 27719 27715 27672 27720 27722
spec 11693 11557 11694
subst 27714 27716 27673 27723 27724
+ 27701 27701
+ 27704 27704
= 27727 1
+ 11557 27701
+ 11560 27704
= 27730 11692
= 27704 1
* 51 51
+ 27733 27261
+ 27733 27264
= 27735 1
+ 51 27261
+ 51 27264
= 27738 216
refl 27737
law 27740
subst 27739 27261 127 27277 27741
= 27735 27507
spec 56 51 3732
refl 27734
law 27745
subst 27743 27733 51 27744 27746
subst 27736 27737 11557 27742 27747
* 51 216
+ 27733 55
= 27749 27750
spec 27289 51 27290
spec 27751 127 27752
subst 27732 27734 11557 27748 27753
refl 27729
law 27755
subst 27731 27701 11557 27754 27756
+ 1 27704
= 27727 27758
refl 27726
law 27760
subst 27759 27701 11557 27754 27761
subst 27728 27729 27712 27757 27762
spec 27305 11557 27311
subst 27711 27726 27712 27763 27764
subst 27711 27712 27673 27725 27765
refl 27708
law 27767
subst 27710 27702 27673 27766 27768
+ 1 27705
= 27706 27770
refl 27703
law 27772
subst 27771 27701 11557 27754 27773
subst 27707 27708 27674 27769 27774
spec 27326 11557 27327
subst 27671 27703 27674 27775 27776
subst 27671 27674 27666 27700 27777
* 27178 561
* 27178 563
= 27780 27324
refl 27779
law 27782
subst 27781 561 11557 11637 27783
* 1 563
= 6071 27785
refl 6153
law 27787
subst 27786 849 27178 27384 27788
subst 27668 27779 27669 27784 27789
subst 27668 27669 27666 27778 27790
subst 27667 6153 27666 27791 27788
+ 27664 27177
+ 51 27396
+ 27794 27177
= 27795 1
+ 27392 27177
+ 51 27797
+ 27396 27177
+ 51 27799
= 27800 216
= 27799 1
+ 27391 27177
+ 127 27803
+ 27395 27177
+ 364 27805
= 27806 11613
= 27805 1
+ 51 11557
+ 127 27809
+ 51 11560
+ 364 27811
= 27812 1
spec 11680 11557 11687
subst 27813 27716 27673 27723 27814
+ 127 27177
+ 127 27816
+ 364 27177
+ 364 27818
= 27819 11613
= 27818 1
+ 51 11612
+ 51 11618
= 27823 216
refl 27822
law 27825
subst 27824 11612 11557 11617 27826
spec 11680 51 11687
subst 27821 27822 27809 27827 27828
refl 27817
law 27830
subst 27820 27816 27809 27829 27831
+ 27395 1
+ 364 11613
= 27833 27834
spec 27224 127 27225
spec 27835 27177 27836
subst 27808 27817 27810 27832 27837
subst 27808 27810 27673 27815 27838
refl 27804
law 27840
subst 27807 27803 27673 27839 27841
+ 27396 1
+ 364 27833
= 27843 27844
spec 27224 27391 27225
spec 27845 27177 27846
subst 27802 27804 27679 27842 27847
subst 27802 27679 27665 27695 27848
refl 27798
law 27850
subst 27801 27797 27665 27849 27851
+ 27794 1
+ 51 27843
= 27853 27854
spec 11603 27392 11604
spec 27855 27177 27856
subst 27796 27798 27666 27852 27857
+ 27664 848
+ 27794 848
= 27860 27853
refl 27859
law 27862
subst 27861 848 27177 27379 27863
+ 1 848
= 27662 27865
= 8278 1
+ 27392 51
+ 27396 51
= 27869 1
+ 27391 51
+ 127 27871
+ 27395 51
+ 364 27873
= 27874 11613
= 27873 1
+ 127 11612
+ 364 11618
= 27878 11613
refl 27877
law 27880
subst 27879 11612 11557 11617 27881
spec 27835 51 27836
subst 27876 27877 27715 27882 27883
subst 27876 27715 27672 27720 27884
refl 27872
law 27886
subst 27875 27871 27672 27885 27887
spec 27845 51 27846
subst 27870 27872 27685 27888 27889
subst 27870 27685 27664 27690 27890
s 27392
= 1 27869
+ 27392 0
s 27894
+ 27396 0
s 27896
= 27897 193
add0 27392
law 27899
refl 27895
law 27901
subst 27898 27894 27392 27900 27902
addS 27392 0
law 27904
subst 27870 27895 27892 27903 27905
refl 27868
law 27907
subst 27893 27868 27892 27906 27908
= 8278 193
refl 880
law 27911
subst 27910 879 27392 27531 27912
subst 27867 27892 27868 27909 27913
subst 27867 27868 27664 27891 27914
refl 27659
law 27916
subst 27866 880 27664 27915 27917
subst 27663 27859 27793 27864 27918
subst 27663 27793 27666 27858 27919
subst 27663 27666 6153 27792 27920
mp 27660 27661 27921
intro 27922
mp 27628 27658 27923
+ 849 1
= 27925 849
imp 27926 89
all 27927
imp 27928 89
= 27633 1396
imp 27930 89
all 27931
imp 27932 89
imp 17912 27933
imp 27929 27934
+ 14775 1
= 27936 1396
imp 27937 89
all 27938
imp 27939 89
imp 108 27940
imp 27929 27941
all 27942
= 27925 112
imp 27944 89
all 27945
imp 27946 89
= 27936 148
imp 27948 89
all 27949
imp 27950 89
imp 108 27951
imp 27947 27952
all 27953
all 27954
spec 157 849 3732
spec 27955 849 27956
spec 27943 561 27957
spec 27935 364 27958
spec 92 849 3732
mp 27929 27959 27960
mp 24009 27961 3732
mp 27624 27924 27962
mp 27593 27619 27963
mp 27025 27964 3732
subst 27166 27167 1181 27588 27965
mp 27085 27151 27966
mp 27073 27967 3732
subst 27056 1 112 27968 3732
mp 19656 3732 27969
intro 27970
gen 27971
mp 27027 27044 27972
intro 27973
dne 27974
mp 1143 3732 27975
= 7 19658
imp 27977 89
all 27978
imp 27979 89
+ 19663 5
= 861 27981
imp 27982 89
all 27983
imp 27984 89
imp 27985 89
imp 27980 27986
imp 27987 89
imp 27988 89
all 27989
spec 27030 8089 27043
= 7 19712
imp 27992 89
all 27993
imp 27994 89
+ 19717 5
= 1098 27996
imp 27997 89
all 27998
imp 27999 89
imp 28000 89
imp 27995 28001
imp 28002 89
+ 27057 51
s 28004
* 28005 690
s 28006
= 665 28007
imp 28008 89
all 28009
imp 28010 89
* 1 28007
+ 28012 112
= 739 28013
imp 28014 89
all 28015
imp 28016 89
imp 28017 89
imp 28011 28018
imp 28019 89
= 7 28007
imp 28021 89
all 28022
imp 28023 89
+ 28012 5
= 739 28025
imp 28026 89
all 28027
imp 28028 89
imp 28029 89
imp 28024 28030
imp 28031 89
+ 27086 51
s 28033
* 28034 739
s 28035
= 169 28036
imp 28037 89
all 28038
imp 28039 89
* 1 28036
+ 28041 17
= 798 28042
imp 28043 89
all 28044
imp 28045 89
imp 28046 89
imp 28040 28047
imp 28048 89
= 7 28036
imp 28050 89
all 28051
imp 28052 89
+ 28041 5
= 798 28054
imp 28055 89
all 28056
imp 28057 89
imp 28058 89
imp 28053 28059
imp 28060 89
imp 28061 104
imp 28049 28062
+ 27117 51
s 28064
* 28065 798
s 28066
= 169 28067
imp 28068 89
all 28069
imp 28070 89
* 1 28067
+ 28072 17
= 861 28073
imp 28074 89
all 28075
imp 28076 89
imp 28077 89
imp 28071 28078
imp 28079 89
= 7 28067
imp 28081 89
all 28082
imp 28083 89
+ 28072 5
= 861 28085
imp 28086 89
all 28087
imp 28088 89
imp 28089 89
imp 28084 28090
imp 28091 89
imp 28092 104
imp 28080 28093
all 28094
spec 26856 1198 26877
spec 28095 1 28096
spec 28063 17 28097
+ 1020 896
+ 850 8294
= 28100 1
+ 51 27174
= 1 28004
= 28004 1
+ 27174 51
+ 364 27394
+ 364 28106
+ 364 28107
+ 28108 51
= 28109 1
+ 51 27173
+ 127 28111
spec 11680 27173 11687
+ 27173 51
+ 127 28114
+ 28107 51
+ 364 28116
= 28117 11613
= 28116 1
+ 51 27172
+ 127 28120
spec 11680 27172 11687
+ 27172 51
+ 127 28123
+ 28106 51
+ 364 28125
= 28126 11613
= 28125 1
+ 51 27171
+ 127 28129
spec 11680 27171 11687
+ 27171 51
+ 127 28132
+ 27394 51
+ 364 28134
= 28135 11613
= 28134 1
+ 51 27170
+ 512 28138
+ 519 216
+ 51 18783
= 28140 28141
spec 27208 51 27209
spec 28142 27170 28143
+ 27170 51
+ 512 28145
+ 27186 51
+ 519 28147
= 28148 18783
= 28147 1
+ 51 512
+ 512 28151
spec 28142 512 28143
+ 512 51
+ 512 28154
+ 519 11644
= 28156 18783
spec 22897 51 22898
refl 28155
law 28159
subst 28157 28154 28151 28158 28160
spec 27462 51 27468
subst 28150 28155 28152 28161 28162
subst 28150 28152 28138 28153 28163
refl 28146
law 28165
subst 28149 28145 28138 28164 28166
spec 27477 51 27478
subst 28137 28146 28139 28167 28168
subst 28137 28139 28129 28144 28169
refl 28133
law 28171
subst 28136 28132 28129 28170 28172
+ 28106 1
+ 364 27475
= 28174 28175
spec 27224 27171 27225
spec 28176 51 28177
subst 28128 28133 28130 28173 28178
subst 28128 28130 28120 28131 28179
refl 28124
law 28181
subst 28127 28123 28120 28180 28182
+ 28107 1
+ 364 28174
= 28184 28185
spec 27224 27172 27225
spec 28186 51 28187
subst 28119 28124 28121 28183 28188
subst 28119 28121 28111 28122 28189
refl 28115
law 28191
subst 28118 28114 28111 28190 28192
+ 28108 1
+ 364 28184
= 28194 28195
spec 27224 27173 27225
spec 28196 51 28197
subst 28110 28115 28112 28193 28198
subst 28110 28112 28102 28113 28199
+ 1 51
= 28004 28201
refl 1198
law 28203
subst 28202 1181 27174 27389 28204
subst 28104 28105 28102 28200 28205
subst 28103 1198 28102 28206 28204
+ 27171 27664
+ 27394 27794
= 28209 1
+ 51 27399
+ 512 28211
+ 51 27401
+ 519 28213
= 28214 1
+ 51 27400
+ 51 27402
= 28217 216
refl 28216
law 28219
subst 28218 27400 27174 27405 28220
spec 28142 27399 28143
subst 28215 28216 28102 28221 28222
+ 27170 27664
+ 512 28224
+ 27186 27794
+ 519 28226
= 28227 18783
= 28226 1
+ 51 27413
+ 512 28230
+ 51 27416
+ 519 28232
= 28233 1
+ 51 27414
+ 51 27417
= 28236 216
refl 28235
law 28238
subst 28237 27414 27399 27431 28239
spec 28142 27413 28143
subst 28234 28235 28211 28240 28241
+ 512 27664
+ 512 28243
+ 519 27794
+ 519 28245
= 28246 18783
= 28245 1
+ 51 27432
+ 51 27434
= 28250 216
refl 28249
law 28252
subst 28251 27432 27413 27456 28253
spec 28142 27392 28143
subst 28248 28249 28230 28254 28255
refl 28244
law 28257
subst 28247 28243 28230 28256 28258
spec 27462 27664 27468
subst 28229 28244 28231 28259 28260
subst 28229 28231 28211 28242 28261
refl 28225
law 28263
subst 28228 28224 28211 28262 28264
spec 27477 27664 27478
subst 28210 28225 28212 28265 28266
subst 28210 28212 28102 28223 28267
+ 27171 896
+ 27394 8294
= 28270 27475
= 8294 1
= 8294 28201
refl 896
law 28274
subst 28273 879 27392 27531 28275
subst 28272 27868 27664 27891 28276
refl 28269
law 28278
subst 28271 896 27664 28277 28279
+ 1 8294
= 28100 28281
refl 28099
law 28283
subst 28282 1020 27171 27582 28284
subst 28101 28269 28208 28280 28285
subst 28101 28208 28102 28268 28286
subst 28101 28102 1198 28207 28287
+ 8295 1
= 28289 1020
imp 28290 89
all 28291
imp 28292 89
+ 1038 1
= 28294 850
imp 28295 89
all 28296
imp 28297 89
+ 1011 1037
s 28299
* 28300 739
s 28301
= 7 28302
imp 28303 89
all 28304
imp 28305 89
* 1 28302
+ 28307 5
= 798 28308
imp 28309 89
all 28310
imp 28311 89
imp 28312 89
imp 28306 28313
imp 28314 89
imp 28003 28315
imp 28298 28316
spec 21336 896 3732
spec 28317 1 28318
= 28289 6071
imp 28320 89
all 28321
imp 28322 89
= 28294 6145
imp 28324 89
all 28325
imp 28326 89
= 28294 5
imp 28328 89
all 28329
imp 28330 89
imp 27637 28331
imp 28327 28332
+ 1283 1
= 28334 17
imp 28335 89
all 28336
imp 28337 89
= 28334 5
imp 28339 89
all 28340
imp 28341 89
imp 108 28342
imp 28338 28343
all 28344
spec 125 897 3732
spec 28345 6153 28346
spec 28333 8277 28347
+ 897 51
= 28349 6153
spec 28321 51 3732
+ 8295 51
= 28352 1
+ 27665 51
+ 51 27794
+ 28355 51
= 28356 1
+ 27664 51
+ 51 28358
+ 27794 51
+ 51 28360
= 28361 216
= 28360 1
+ 51 27868
+ 51 27869
= 28365 216
refl 28364
law 28367
subst 28366 27868 27664 27891 28368
spec 27855 51 27856
subst 28363 28364 27665 28369 28370
refl 28359
law 28372
subst 28362 28358 27665 28371 28373
+ 28355 1
+ 51 27853
= 28375 28376
spec 11603 27664 11604
spec 28377 51 28378
subst 28357 28359 27666 28374 28379
= 28352 28201
= 8295 1
s 27664
= 1 28360
+ 27664 0
s 28385
+ 27794 0
s 28387
= 28388 193
add0 27664
law 28390
refl 28386
law 28392
subst 28389 28385 27664 28391 28393
addS 27664 0
law 28395
subst 28363 28386 28383 28394 28396
refl 28358
law 28398
subst 28384 28358 28383 28397 28399
= 8295 193
refl 897
law 28402
subst 28401 896 27664 28277 28403
subst 28382 28383 28358 28400 28404
subst 28382 28358 27665 28371 28405
refl 28349
law 28407
subst 28381 897 27665 28406 28408
subst 28353 28354 27666 28380 28409
subst 28353 27666 6153 27792 28410
mp 28350 28351 28411
intro 28412
mp 28323 28348 28413
mp 27624 28414 27962
mp 28293 28319 28415
mp 27988 28416 3732
subst 27166 28099 1198 28288 28417
mp 28032 28098 28418
mp 28020 28419 3732
subst 28003 1 17 28420 3732
mp 19671 3732 28421
intro 28422
gen 28423
mp 27990 27991 28424
intro 28425
dne 28426
mp 1158 3732 28427
all 19687
spec 27030 8106 27043
= 169 19673
imp 28431 89
all 28432
imp 28433 89
+ 19678 17
= 861 28435
imp 28436 89
all 28437
imp 28438 89
imp 28439 89
imp 28434 28440
imp 28441 89
+ 27057 848
s 28443
* 28444 690
s 28445
= 169 28446
imp 28447 89
all 28448
imp 28449 89
* 1 28446
+ 28451 17
= 739 28452
imp 28453 89
all 28454
imp 28455 89
imp 28456 89
imp 28450 28457
imp 28458 89
= 7 28446
imp 28460 89
all 28461
imp 28462 89
+ 28451 5
= 739 28464
imp 28465 89
all 28466
imp 28467 89
imp 28468 89
imp 28463 28469
imp 28470 89
+ 27086 848
s 28472
* 28473 739
s 28474
= 169 28475
imp 28476 89
all 28477
imp 28478 89
* 1 28475
+ 28480 17
= 798 28481
imp 28482 89
all 28483
imp 28484 89
imp 28485 89
imp 28479 28486
imp 28487 89
= 7 28475
imp 28489 89
all 28490
imp 28491 89
+ 28480 5
= 798 28493
imp 28494 89
all 28495
imp 28496 89
imp 28497 89
imp 28492 28498
imp 28499 89
imp 28500 104
imp 28488 28501
+ 27117 848
s 28503
* 28504 798
s 28505
= 169 28506
imp 28507 89
all 28508
imp 28509 89
* 1 28506
+ 28511 17
= 861 28512
imp 28513 89
all 28514
imp 28515 89
imp 28516 89
imp 28510 28517
imp 28518 89
= 7 28506
imp 28520 89
all 28521
imp 28522 89
+ 28511 5
= 861 28524
imp 28525 89
all 28526
imp 28527 89
imp 28528 89
imp 28523 28529
imp 28530 89
imp 28531 104
imp 28519 28532
all 28533
spec 26856 1215 26877
spec 28534 1 28535
spec 28502 5 28536
+ 1020 913
+ 850 8311
= 28539 1
+ 51 28102
= 1 28443
= 28443 1
+ 27174 27177
+ 28108 27177
= 28545 1
+ 51 28111
+ 127 28547
+ 51 28107
+ 51 28549
+ 364 28550
= 28551 1
+ 51 28112
+ 364 28549
+ 51 28554
= 28555 216
refl 28553
law 28557
subst 28556 28112 28102 28113 28558
spec 11680 28111 11687
subst 28552 28553 28541 28559 28560
+ 27173 27177
+ 127 28562
+ 28107 27177
+ 364 28564
= 28565 11613
= 28564 1
+ 51 28120
+ 127 28568
+ 51 28106
+ 51 28570
+ 364 28571
= 28572 1
+ 51 28121
+ 364 28570
+ 51 28575
= 28576 216
refl 28574
law 28578
subst 28577 28121 28111 28122 28579
spec 11680 28120 11687
subst 28573 28574 28547 28580 28581
+ 27172 27177
+ 127 28583
+ 28106 27177
+ 364 28585
= 28586 11613
= 28585 1
+ 51 28129
+ 127 28589
+ 51 27394
+ 51 28591
+ 364 28592
= 28593 1
+ 51 28130
+ 364 28591
+ 51 28596
= 28597 216
refl 28595
law 28599
subst 28598 28130 28120 28131 28600
spec 11680 28129 11687
subst 28594 28595 28568 28601 28602
+ 27171 27177
+ 127 28604
+ 27394 27177
+ 364 28606
= 28607 11613
= 28606 1
+ 51 28138
+ 512 28610
+ 51 27186
+ 51 28612
+ 519 28613
= 28614 1
+ 51 28139
+ 519 28612
+ 51 28617
= 28618 216
refl 28616
law 28620
subst 28619 28139 28129 28144 28621
spec 28142 28138 28143
subst 28615 28616 28589 28622 28623
+ 27170 27177
+ 512 28625
+ 27186 27177
+ 519 28627
= 28628 18783
= 28627 1
+ 51 28151
+ 512 28631
+ 51 11556
+ 519 28633
= 28634 1
+ 51 28152
+ 519 11556
+ 51 28637
= 28638 216
refl 28636
law 28640
subst 28639 28152 28138 28153 28641
spec 28142 28151 28143
subst 28635 28636 28610 28642 28643
+ 512 27177
+ 512 28645
+ 519 27177
+ 519 28647
= 28648 18783
= 28647 1
+ 51 28154
+ 51 11644
= 28652 216
refl 28651
law 28654
subst 28653 28154 28151 28158 28655
spec 28142 51 28143
subst 28650 28651 28631 28656 28657
refl 28646
law 28659
subst 28649 28645 28631 28658 28660
spec 27462 27177 27468
subst 28630 28646 28632 28661 28662
subst 28630 28632 28610 28644 28663
refl 28626
law 28665
subst 28629 28625 28610 28664 28666
spec 27477 27177 27478
subst 28609 28626 28611 28667 28668
subst 28609 28611 28589 28624 28669
refl 28605
law 28671
subst 28608 28604 28589 28670 28672
spec 28176 27177 28177
subst 28588 28605 28590 28673 28674
subst 28588 28590 28568 28603 28675
refl 28584
law 28677
subst 28587 28583 28568 28676 28678
spec 28186 27177 28187
subst 28567 28584 28569 28679 28680
subst 28567 28569 28547 28582 28681
refl 28563
law 28683
subst 28566 28562 28547 28682 28684
spec 28196 27177 28197
subst 28546 28563 28548 28685 28686
subst 28546 28548 28541 28561 28687
+ 27174 848
+ 28108 848
= 28690 28194
refl 28689
law 28692
subst 28691 848 27177 27379 28693
= 28443 27865
refl 1215
law 28696
subst 28695 1181 27174 27389 28697
subst 28543 28689 28544 28694 28698
subst 28543 28544 28541 28688 28699
subst 28542 1215 28541 28700 28697
+ 27171 27665
+ 27394 28355
= 28703 1
+ 51 28211
+ 512 28705
+ 51 28213
+ 519 28707
= 28708 1
+ 51 28212
+ 51 28214
= 28711 216
refl 28710
law 28713
subst 28712 28212 28102 28223 28714
spec 28142 28211 28143
subst 28709 28710 28541 28715 28716
+ 27170 27665
+ 512 28718
+ 27186 28355
+ 519 28720
= 28721 18783
= 28720 1
+ 51 28230
+ 512 28724
+ 51 28232
+ 519 28726
= 28727 1
+ 51 28231
+ 51 28233
= 28730 216
refl 28729
law 28732
subst 28731 28231 28211 28242 28733
spec 28142 28230 28143
subst 28728 28729 28705 28734 28735
+ 512 27665
+ 512 28737
+ 519 28355
+ 519 28739
= 28740 18783
= 28739 1
+ 51 28243
+ 51 28245
= 28744 216
refl 28743
law 28746
subst 28745 28243 28230 28256 28747
spec 28142 27664 28143
subst 28742 28743 28724 28748 28749
refl 28738
law 28751
subst 28741 28737 28724 28750 28752
spec 27462 27665 27468
subst 28723 28738 28725 28753 28754
subst 28723 28725 28705 28736 28755
refl 28719
law 28757
subst 28722 28718 28705 28756 28758
spec 27477 27665 27478
subst 28704 28719 28706 28759 28760
subst 28704 28706 28541 28717 28761
+ 27171 913
+ 27394 8311
= 28764 27475
= 8311 1
+ 27392 848
+ 27396 848
= 28768 27843
refl 28767
law 28770
subst 28769 848 27177 27379 28771
= 8311 27865
refl 913
law 28774
subst 28773 879 27392 27531 28775
subst 28766 28767 27797 28772 28776
subst 28766 27797 27665 27849 28777
refl 28763
law 28779
subst 28765 913 27665 28778 28780
+ 1 8311
= 28539 28782
refl 28538
law 28784
subst 28783 1020 27171 27582 28785
subst 28540 28763 28702 28781 28786
subst 28540 28702 28541 28762 28787
subst 28540 28541 1215 28701 28788
+ 8312 1
= 28790 1020
imp 28791 89
all 28792
imp 28793 89
+ 1055 1
= 28795 850
imp 28796 89
all 28797
imp 28798 89
+ 1011 1054
s 28800
* 28801 739
s 28802
= 7 28803
imp 28804 89
all 28805
imp 28806 89
* 1 28803
+ 28808 5
= 798 28809
imp 28810 89
all 28811
imp 28812 89
imp 28813 89
imp 28807 28814
imp 28815 89
imp 19740 28816
imp 28799 28817
spec 21336 913 3732
spec 28818 1 28819
= 28790 6071
imp 28821 89
all 28822
imp 28823 89
= 28795 6145
imp 28825 89
all 28826
imp 28827 89
= 28795 5
imp 28829 89
all 28830
imp 28831 89
imp 27637 28832
imp 28828 28833
+ 1300 1
= 28835 17
imp 28836 89
all 28837
imp 28838 89
= 28835 5
imp 28840 89
all 28841
imp 28842 89
imp 108 28843
imp 28839 28844
all 28845
spec 125 914 3732
spec 28846 6153 28847
spec 28834 8277 28848
+ 914 0
= 28850 6153
spec 28822 0 3732
+ 8312 0
= 28853 1
+ 27666 0
add0 27666
law 28856
+ 1 0
= 28853 28858
= 8312 1
s 27665
= 1 28356
+ 27665 0
s 28863
+ 28355 0
s 28865
= 28866 193
add0 27665
law 28868
refl 28864
law 28870
subst 28867 28863 27665 28869 28871
addS 27665 0
law 28873
subst 28357 28864 28861 28872 28874
refl 28354
law 28876
subst 28862 28354 28861 28875 28877
= 8312 193
refl 914
law 28880
subst 28879 913 27665 28778 28881
subst 28860 28861 28354 28878 28882
subst 28860 28354 27666 28380 28883
refl 28850
law 28885
subst 28859 914 27666 28884 28886
subst 28854 28855 27666 28857 28887
subst 28854 27666 6153 27792 28888
mp 28851 28852 28889
intro 28890
mp 28824 28849 28891
mp 27624 28892 27962
mp 28794 28820 28893
mp 19686 28894 3732
subst 27166 28538 1215 28789 28895
mp 28471 28537 28896
mp 28459 28897 3732
subst 19740 1 5 28898 3732
mp 28442 3732 28899
intro 28900
gen 28901
mp 28429 28430 28902
intro 28903
dne 28904
mp 1173 28428 28905
intro 28906
mp 1176 27976 28907
intro 28908
intro 28909
mp 1231 3732 3732
intro 28911
intro 28912
mp 1233 3732 28913
intro 28914
dne 28915
mp 1231 28910 28916
intro 28917
mp 1214 3732 3732
intro 28919
intro 28920
mp 1233 3732 28921
intro 28922
dne 28923
mp 1214 28918 28924
intro 28925
mp 1234 3732 3732
intro 28927
intro 28928
mp 1236 3732 28929
intro 28930
dne 28931
mp 1234 28926 28932
intro 28933
mp 1197 3732 3732
intro 28935
intro 28936
mp 1236 3732 28937
intro 28938
dne 28939
mp 1197 28934 28940
intro 28941
mp 1237 28942 3732
intro 28943
intro 28944
intro 28945
gen 28946
gen 28947
gen 28948
gen 28949
gen 28950
gen 28951
gen 28952
gen 28953
gen 28954
gen 28955
mp 1263 27013 28956
intro 28957
* 6 690
s 28959
= 562 28960
imp 28961 89
all 28962
imp 28963 89
* 1 28960
+ 28965 127
= 739 28966
imp 28967 89
all 28968
imp 28969 89
imp 28970 89
imp 28964 28971
imp 28972 89
+ 8277 2352
+ 364 112
* 849 28975
= 27167 1
+ 112 27396
+ 112 28978
+ 112 28979
= 1 1181
= 1181 1
+ 112 364
* 27178 28983
= 27179 1
+ 112 27395
+ 112 28986
+ 28983 28987
= 27185 1
+ 364 28987
+ 112 28990
= 27192 128
= 27191 1
+ 364 28986
+ 112 28994
= 27198 128
+ 512 128
+ 127 11682
= 28997 28998
+ 519 8
+ 5 18783
= 29000 29001
all 29002
spec 34 364 3732
spec 29003 112 29004
spec 28999 27395 29005
refl 28995
law 29007
subst 28996 28994 28978 29006 29008
spec 28999 28986 29005
subst 28993 28995 28979 29009 29010
refl 28991
law 29012
subst 28992 28990 28979 29011 29013
+ 26202 1
= 29015 28998
+ 475 1
+ 364 8
= 29017 29018
all 29019
spec 23 112 3732
spec 29020 364 29021
spec 29016 28987 29022
subst 28989 28991 28980 29014 29023
* 51 28983
* 27177 28983
+ 29025 29026
= 27231 1
+ 28983 29026
= 27236 29015
= 27230 1
+ 28983 28983
= 27240 1
+ 364 28983
+ 112 29034
= 27244 128
spec 28999 364 29005
refl 29035
law 29038
subst 29036 29034 28986 29037 29039
spec 29016 28983 29022
subst 29033 29035 28987 29040 29041
+ 29025 29025
= 27254 1
+ 28983 29025
= 27257 29015
= 27229 1
* 51 112
+ 29048 27264
= 27263 1
+ 112 27264
= 27268 128
spec 56 364 3732
refl 29051
law 29054
subst 29052 27264 364 29053 29055
+ 1 27262
= 27263 29057
spec 56 112 3732
refl 29049
law 29060
subst 29058 29048 112 29059 29061
subst 29050 29051 28983 29056 29062
* 51 128
+ 27261 55
= 29064 29065
spec 27289 112 27290
spec 29066 364 29067
subst 29047 29049 28983 29063 29068
refl 29045
law 29070
subst 29046 29025 28983 29069 29071
+ 1 27229
= 27254 29073
refl 29043
law 29075
subst 29074 29025 28983 29069 29076
subst 29044 29045 29032 29072 29077
spec 27305 28983 27311
subst 29031 29043 29032 29078 29079
subst 29031 29032 28987 29042 29080
refl 29029
law 29082
subst 29030 29026 28987 29081 29083
+ 1 27230
= 27231 29085
refl 29027
law 29087
subst 29086 29025 28983 29069 29088
subst 29028 29029 28988 29084 29089
spec 27326 28983 27327
subst 28985 29027 28988 29090 29091
subst 28985 28988 28980 29024 29092
* 27178 28975
= 27331 27324
= 11682 22905
spec 15 364 3732
spec 29096 112 29097
refl 29094
law 29099
subst 29095 28975 28983 29098 29100
* 1 1180
= 1181 29102
refl 28976
law 29104
subst 29103 849 27178 27384 29105
subst 28982 29094 28984 29101 29106
subst 28982 28984 28980 29093 29107
subst 28981 28976 28980 29108 29105
+ 112 112
+ 112 29110
+ 27396 29111
= 27393 1
+ 112 28987
+ 364 29114
= 27400 1
spec 28999 28987 29005
subst 29116 28991 28980 29014 29117
+ 27395 29111
+ 364 29119
= 27407 11682
= 27406 1
+ 112 28983
+ 112 29123
+ 364 29124
= 27414 1
+ 364 29123
+ 112 29127
= 27420 128
= 27419 1
spec 28999 28983 29005
subst 29130 29035 28987 29040 29131
refl 29128
law 29133
subst 29129 29127 28987 29132 29134
spec 28999 29123 29005
subst 29126 29128 29114 29135 29136
+ 364 29111
+ 364 29138
= 27433 11682
= 27432 1
+ 364 29110
+ 112 29142
= 27439 128
= 27438 1
+ 112 28975
= 27444 128
refl 29146
law 29148
subst 29147 28975 28983 29098 29149
spec 28999 112 29005
subst 29145 29146 29123 29150 29151
refl 29143
law 29153
subst 29144 29142 29123 29152 29154
spec 28999 29110 29005
subst 29141 29143 29124 29155 29156
refl 29139
law 29158
subst 29140 29138 29124 29157 29159
+ 27170 1
+ 512 11682
= 29161 29162
+ 22305 1
= 29164 29000
all 29165
spec 23 364 3732
spec 29166 364 29167
spec 29163 29111 29168
subst 29122 29139 29125 29160 29169
subst 29122 29125 29114 29137 29170
refl 29120
law 29172
subst 29121 29119 29114 29171 29173
+ 27171 1
+ 512 29161
= 29175 29176
spec 29166 27395 29167
spec 29177 29111 29178
subst 29113 29120 29115 29174 29179
subst 29113 29115 28980 29118 29180
+ 27396 2352
= 27482 29175
= 879 1
* 27178 112
= 27486 1
* 27177 112
+ 29048 29187
= 27490 1
+ 112 29187
= 27494 128
= 27489 1
+ 29048 29048
= 27498 1
+ 112 29048
= 27501 128
refl 29195
law 29197
subst 29196 29048 112 29059 29198
+ 1 27261
= 27498 29200
refl 29193
law 29202
subst 29201 29048 112 29059 29203
subst 29194 29195 29110 29199 29204
spec 27305 112 27311
subst 29192 29193 29110 29205 29206
refl 29190
law 29208
subst 29191 29187 29110 29207 29209
+ 1 27489
= 27490 29211
refl 29188
law 29213
subst 29212 29048 112 29059 29214
subst 29189 29190 29111 29210 29215
spec 27326 112 27327
subst 29186 29188 29111 29216 29217
* 1 127
= 879 29219
refl 2352
law 29221
subst 29220 849 27178 27384 29222
subst 29184 29185 29111 29218 29223
refl 29182
law 29225
subst 29183 2352 29111 29224 29226
+ 1 879
= 27167 29228
= 1020 1
= 27538 1
= 27542 1
= 27546 11682
= 27541 1
= 27550 1
= 27553 11682
refl 27502
law 29237
subst 29236 27264 364 29053 29238
= 27550 29057
refl 27499
law 29241
subst 29240 27264 364 29053 29242
subst 29235 27502 27395 29239 29243
spec 27305 364 27311
subst 29234 27499 27395 29244 29245
refl 27495
law 29247
subst 29233 27491 27395 29246 29248
+ 1 27541
= 27542 29250
refl 27492
law 29252
subst 29251 27264 364 29053 29253
subst 29232 27495 27396 29249 29254
spec 27326 364 27327
subst 29231 27492 27396 29255 29256
* 1 512
= 1020 29258
refl 8277
law 29260
subst 29259 849 27178 27384 29261
subst 29230 27487 27396 29257 29262
refl 28974
law 29264
subst 29229 8277 27396 29263 29265
subst 28977 29182 29112 29227 29266
subst 28977 29112 28980 29181 29267
subst 28977 28980 28976 29109 29268
+ 880 1
= 29270 8277
imp 29271 89
all 29272
imp 29273 89
s 27168
* 29275 690
s 29276
= 7 29277
imp 29278 89
all 29279
imp 29280 89
* 1 29277
+ 29282 5
= 739 29283
imp 29284 89
all 29285
imp 29286 89
imp 29287 89
imp 29281 29288
imp 29289 89
imp 27025 29290
imp 27593 29291
spec 1127 2352 3732
spec 29292 17 29293
+ 6153 1
= 29295 8277
imp 29296 89
all 29297
imp 29298 89
= 29270 6153
imp 29300 89
all 29301
imp 29302 89
= 27620 5
imp 29304 89
all 29305
imp 29306 89
= 27589 5
imp 29308 89
all 29309
imp 29310 89
imp 29307 29311
imp 27628 29312
= 27594 17
imp 29314 89
all 29315
imp 29316 89
imp 108 27641
imp 29317 29318
all 29319
spec 125 8073 3732
spec 29320 6080 29321
spec 29313 879 29322
+ 8073 848
= 29324 6080
spec 29301 848 3732
= 27659 1
+ 51 29111
+ 51 29328
+ 51 29329
= 1 6153
= 6153 1
+ 51 112
* 27178 29333
= 27669 1
+ 51 29110
+ 51 29336
+ 29333 29337
= 27674 1
+ 112 29337
+ 51 29340
= 27680 216
= 27679 1
+ 112 29336
+ 51 29344
= 27686 216
+ 127 216
+ 51 128
= 29347 29348
+ 5 11613
= 29018 29350
all 29351
spec 34 112 3732
spec 29352 51 29353
spec 29349 29110 29354
refl 29345
law 29356
subst 29346 29344 29328 29355 29357
spec 29349 29336 29354
subst 29343 29345 29329 29358 29359
refl 29341
law 29361
subst 29342 29340 29329 29360 29362
+ 11557 1
= 29364 29348
spec 11603 112 11604
spec 29365 29337 29366
subst 29339 29341 29330 29363 29367
* 51 29333
* 27177 29333
+ 29369 29370
= 27703 1
+ 29333 29370
= 27708 29364
= 27702 1
+ 29333 29333
= 27712 1
+ 112 29333
+ 51 29378
= 27716 216
spec 29349 112 29354
refl 29379
law 29382
subst 29380 29378 29336 29381 29383
spec 29365 29333 29366
subst 29377 29379 29337 29384 29385
+ 29369 29369
= 27726 1
+ 29333 29369
= 27729 29364
= 27701 1
+ 27733 29048
= 27734 1
+ 51 29048
= 27737 216
refl 29394
law 29396
subst 29395 29048 112 29059 29397
= 27734 29200
refl 29392
law 29400
subst 29399 27733 51 27744 29401
subst 29393 29394 29333 29398 29402
spec 27751 112 27752
subst 29391 29392 29333 29403 29404
refl 29389
law 29406
subst 29390 29369 29333 29405 29407
+ 1 27701
= 27726 29409
refl 29387
law 29411
subst 29410 29369 29333 29405 29412
subst 29388 29389 29376 29408 29413
spec 27305 29333 27311
subst 29375 29387 29376 29414 29415
subst 29375 29376 29337 29386 29416
refl 29373
law 29418
subst 29374 29370 29337 29417 29419
+ 1 27702
= 27703 29421
refl 29371
law 29423
subst 29422 29369 29333 29405 29424
subst 29372 29373 29338 29420 29425
spec 27326 29333 27327
subst 29335 29371 29338 29426 29427
subst 29335 29338 29330 29368 29428
* 27178 222
= 27779 27324
= 561 1
+ 112 51
+ 1 127
= 128 29434
spec 15 112 3732
spec 29435 51 29436
= 1 11612
= 11612 1
+ 112 0
s 29440
= 11622 193
add0 112
law 29443
refl 29441
law 29445
subst 29442 29440 112 29444 29446
addS 112 0
law 29448
subst 29439 29441 222 29447 29449
refl 29433
law 29451
subst 29438 29433 222 29450 29452
subst 29432 29433 29333 29437 29453
refl 29430
law 29455
subst 29431 222 29333 29454 29456
* 1 561
= 6153 29458
refl 6080
law 29460
subst 29459 849 27178 27384 29461
subst 29332 29430 29334 29457 29462
subst 29332 29334 29330 29429 29463
subst 29331 6080 29330 29464 29461
+ 29328 27177
= 27793 1
+ 29111 27177
+ 51 29468
= 27798 216
= 27797 1
+ 29110 27177
+ 112 29472
= 27804 128
= 27803 1
+ 51 29333
+ 112 29476
= 27810 1
spec 29349 29333 29354
subst 29478 29379 29337 29384 29479
+ 112 27177
+ 112 29481
= 27817 128
= 27816 1
+ 51 29433
= 27822 216
refl 29485
law 29487
subst 29486 29433 29333 29437 29488
spec 29349 51 29354
subst 29484 29485 29476 29489 29490
refl 29482
law 29492
subst 29483 29481 29476 29491 29493
+ 27391 1
+ 127 128
= 29495 29496
spec 29020 112 29021
spec 29497 27177 29498
subst 29475 29482 29477 29494 29499
subst 29475 29477 29337 29480 29500
refl 29473
law 29502
subst 29474 29472 29337 29501 29503
+ 27392 1
+ 127 29495
= 29505 29506
spec 29020 29110 29021
spec 29507 27177 29508
subst 29471 29473 29340 29504 29509
subst 29471 29340 29329 29360 29510
refl 29469
law 29512
subst 29470 29468 29329 29511 29513
+ 27664 1
+ 51 29505
= 29515 29516
spec 11603 29111 11604
spec 29517 27177 29518
subst 29467 29469 29330 29514 29519
+ 29328 848
= 27859 29515
refl 29521
law 29523
subst 29522 848 27177 27379 29524
= 27659 27865
= 880 1
+ 29111 51
= 27868 1
+ 29110 51
+ 112 29530
= 27872 128
= 27871 1
+ 112 29433
= 27877 128
refl 29534
law 29536
subst 29535 29433 29333 29437 29537
spec 29497 51 29498
subst 29533 29534 29378 29538 29539
subst 29533 29378 29336 29381 29540
refl 29531
law 29542
subst 29532 29530 29336 29541 29543
spec 29507 51 29508
subst 29529 29531 29344 29544 29545
subst 29529 29344 29328 29355 29546
s 29111
= 1 27868
+ 29111 0
s 29550
= 27895 193
add0 29111
law 29553
refl 29551
law 29555
subst 29552 29550 29111 29554 29556
addS 29111 0
law 29558
subst 29529 29551 29548 29557 29559
refl 29528
law 29561
subst 29549 29528 29548 29560 29562
= 880 193
refl 8073
law 29565
subst 29564 2352 29111 29224 29566
subst 29527 29548 29528 29563 29567
subst 29527 29528 29328 29547 29568
refl 29324
law 29570
subst 29526 8073 29328 29569 29571
subst 29327 29521 29466 29525 29572
subst 29327 29466 29330 29520 29573
subst 29327 29330 6080 29465 29574
mp 29325 29326 29575
intro 29576
mp 29303 29323 29577
= 27620 1396
imp 29579 89
all 29580
imp 29581 89
imp 17902 29582
imp 27929 29583
spec 27943 222 27957
spec 29584 127 29585
mp 27929 29586 27960
mp 878 29587 3732
mp 29299 29578 29588
mp 29274 29294 29589
mp 1143 29590 3732
subst 28973 28974 28976 29269 29591
mp 1197 3732 29592
= 665 28960
imp 29594 89
all 29595
imp 29596 89
+ 28965 112
= 739 29598
imp 29599 89
all 29600
imp 29601 89
imp 29602 89
imp 29597 29603
imp 29604 89
+ 8277 8089
+ 28976 51
= 28099 1
+ 51 28980
= 1 1198
= 1198 1
+ 28980 51
= 28105 1
+ 51 28979
+ 112 29614
spec 29349 28979 29354
+ 28979 51
+ 112 29617
= 28115 128
= 28114 1
+ 51 28978
+ 112 29621
spec 29349 28978 29354
+ 28978 51
+ 112 29624
= 28124 128
= 28123 1
+ 112 27794
spec 29349 27396 29354
+ 112 27869
= 28133 128
= 28132 1
+ 512 216
+ 51 11682
= 29633 29634
spec 29003 51 29004
spec 29635 27395 29636
= 28146 11682
= 28145 1
spec 29635 364 29636
= 28155 11682
spec 29096 51 29097
refl 27878
law 29643
subst 29641 11618 11560 29642 29644
spec 29163 51 29168
subst 29639 27878 27717 29645 29646
subst 29639 27717 27675 29640 29647
refl 27874
law 29649
subst 29638 27873 27675 29648 29650
spec 29177 51 29178
subst 29632 27874 27687 29651 29652
subst 29632 27687 27794 29637 29653
refl 29630
law 29655
subst 29631 27869 27794 29654 29656
+ 27172 1
+ 127 29175
= 29658 29659
spec 29020 27396 29021
spec 29660 51 29661
subst 29627 29630 29628 29657 29662
subst 29627 29628 29621 29629 29663
refl 29625
law 29665
subst 29626 29624 29621 29664 29666
+ 27173 1
+ 127 29658
= 29668 29669
spec 29020 28978 29021
spec 29670 51 29671
subst 29620 29625 29622 29667 29672
subst 29620 29622 29614 29623 29673
refl 29618
law 29675
subst 29619 29617 29614 29674 29676
+ 27174 1
+ 127 29668
= 29678 29679
spec 29020 28979 29021
spec 29680 51 29681
subst 29613 29618 29615 29677 29682
subst 29613 29615 29609 29616 29683
= 1198 28201
refl 29607
law 29686
subst 29685 28976 28980 29108 29687
subst 29611 29612 29609 29684 29688
subst 29610 29607 29609 29689 29687
+ 27396 29328
= 28208 1
+ 51 29114
+ 364 29693
= 28212 1
+ 51 29115
= 28216 216
refl 29696
law 29698
subst 29697 29115 28980 29118 29699
spec 29635 29114 29636
subst 29695 29696 29609 29700 29701
+ 27395 29328
+ 364 29703
= 28225 11682
= 28224 1
+ 51 29124
+ 364 29707
= 28231 1
+ 51 29125
= 28235 216
refl 29710
law 29712
subst 29711 29125 29114 29137 29713
spec 29635 29124 29636
subst 29709 29710 29693 29714 29715
+ 364 29328
+ 364 29717
= 28244 11682
= 28243 1
+ 51 29138
= 28249 216
refl 29721
law 29723
subst 29722 29138 29124 29157 29724
spec 29635 29111 29636
subst 29720 29721 29707 29725 29726
refl 29718
law 29728
subst 29719 29717 29707 29727 29729
spec 29163 29328 29168
subst 29706 29718 29708 29730 29731
subst 29706 29708 29693 29716 29732
refl 29704
law 29734
subst 29705 29703 29693 29733 29735
spec 29177 29328 29178
subst 29692 29704 29694 29736 29737
subst 29692 29694 29609 29702 29738
+ 27396 8089
= 28269 29175
= 896 1
= 896 28201
refl 8089
law 29744
subst 29743 2352 29111 29224 29745
subst 29742 29528 29328 29547 29746
refl 29740
law 29748
subst 29741 8089 29328 29747 29749
+ 1 896
= 28099 29751
refl 29606
law 29753
subst 29752 8277 27396 29263 29754
subst 29608 29740 29691 29750 29755
subst 29608 29691 29609 29739 29756
subst 29608 29609 29607 29690 29757
+ 897 1
= 29759 8277
imp 29760 89
all 29761
imp 29762 89
s 28100
* 29764 690
s 29765
= 7 29766
imp 29767 89
all 29768
imp 29769 89
* 1 29766
+ 29771 5
= 739 29772
imp 29773 89
all 29774
imp 29775 89
imp 29776 89
imp 29770 29777
imp 29778 89
imp 27988 29779
imp 28293 29780
spec 1127 8089 3732
spec 29781 5 29782
= 29759 6153
imp 29784 89
all 29785
imp 29786 89
= 28289 5
imp 29788 89
all 29789
imp 29790 89
imp 29307 29791
imp 28323 29792
= 28294 17
imp 29794 89
all 29795
imp 29796 89
imp 108 28331
imp 29797 29798
all 29799
spec 125 8090 3732
spec 29800 6080 29801
spec 29793 879 29802
+ 8090 51
= 29804 6080
spec 29785 51 3732
= 28349 1
+ 29329 51
= 28354 1
+ 29328 51
+ 51 29810
= 28359 216
= 28358 1
+ 51 29528
= 28364 216
refl 29814
law 29816
subst 29815 29528 29328 29547 29817
spec 29517 51 29518
subst 29813 29814 29329 29818 29819
refl 29811
law 29821
subst 29812 29810 29329 29820 29822
+ 27665 1
+ 51 29515
= 29824 29825
spec 11603 29328 11604
spec 29826 51 29827
subst 29809 29811 29330 29823 29828
= 28349 28201
= 897 1
s 29328
= 1 28358
+ 29328 0
s 29834
= 28386 193
add0 29328
law 29837
refl 29835
law 29839
subst 29836 29834 29328 29838 29840
addS 29328 0
law 29842
subst 29813 29835 29832 29841 29843
refl 29810
law 29845
subst 29833 29810 29832 29844 29846
= 897 193
refl 8090
law 29849
subst 29848 8089 29328 29747 29850
subst 29831 29832 29810 29847 29851
subst 29831 29810 29329 29820 29852
refl 29804
law 29854
subst 29830 8090 29329 29853 29855
subst 29807 29808 29330 29829 29856
subst 29807 29330 6080 29465 29857
mp 29805 29806 29858
intro 29859
mp 29787 29803 29860
mp 29299 29861 29588
mp 29763 29783 29862
mp 1158 29863 3732
subst 29605 29606 29607 29758 29864
mp 1214 3732 29865
= 169 28960
imp 29867 89
all 29868
imp 29869 89
+ 28965 17
= 739 29871
imp 29872 89
all 29873
imp 29874 89
imp 29875 89
imp 29870 29876
imp 29877 89
+ 8277 8106
+ 28976 848
= 28538 1
+ 51 29609
= 1 1215
= 1215 1
+ 28980 27177
= 28544 1
+ 51 29614
+ 112 29887
= 28548 1
+ 51 29615
= 28553 216
refl 29890
law 29892
subst 29891 29615 29609 29616 29893
spec 29349 29614 29354
subst 29889 29890 29882 29894 29895
+ 28979 27177
+ 112 29897
= 28563 128
= 28562 1
+ 51 29621
+ 112 29901
= 28569 1
+ 51 29622
= 28574 216
refl 29904
law 29906
subst 29905 29622 29614 29623 29907
spec 29349 29621 29354
subst 29903 29904 29887 29908 29909
+ 28978 27177
+ 112 29911
= 28584 128
= 28583 1
+ 112 28355
= 28590 1
+ 51 29628
= 28595 216
refl 29917
law 29919
subst 29918 29628 29621 29629 29920
spec 29349 27794 29354
subst 29916 29917 29901 29921 29922
+ 112 27799
= 28605 128
= 28604 1
= 28611 1
= 28616 216
refl 27688
law 29929
subst 29928 27687 27794 29637 29930
spec 29635 27675 29636
subst 29927 27688 28355 29931 29932
= 28626 11682
= 28625 1
= 28632 1
= 28636 216
refl 27718
law 29938
subst 29937 27717 27675 29640 29939
spec 29635 11560 29636
subst 29936 27718 27676 29940 29941
= 28646 11682
= 28645 1
= 28651 216
refl 27823
law 29946
subst 29945 11618 11560 29642 29947
spec 29635 51 29636
subst 29944 27823 27811 29948 29949
refl 27819
law 29951
subst 29943 27818 27811 29950 29952
spec 29163 27177 29168
subst 29935 27819 27812 29953 29954
subst 29935 27812 27676 29942 29955
refl 27806
law 29957
subst 29934 27805 27676 29956 29958
spec 29177 27177 29178
subst 29926 27806 27681 29959 29960
subst 29926 27681 28355 29933 29961
refl 29924
law 29963
subst 29925 27799 28355 29962 29964
spec 29660 27177 29661
subst 29914 29924 29915 29965 29966
subst 29914 29915 29901 29923 29967
refl 29912
law 29969
subst 29913 29911 29901 29968 29970
spec 29670 27177 29671
subst 29900 29912 29902 29971 29972
subst 29900 29902 29887 29910 29973
refl 29898
law 29975
subst 29899 29897 29887 29974 29976
spec 29680 27177 29681
subst 29886 29898 29888 29977 29978
subst 29886 29888 29882 29896 29979
+ 28980 848
= 28689 29678
refl 29981
law 29983
subst 29982 848 27177 27379 29984
= 1215 27865
refl 29880
law 29987
subst 29986 28976 28980 29108 29988
subst 29884 29981 29885 29985 29989
subst 29884 29885 29882 29980 29990
subst 29883 29880 29882 29991 29988
+ 27396 29329
= 28702 1
+ 51 29693
+ 364 29995
= 28706 1
+ 51 29694
= 28710 216
refl 29998
law 30000
subst 29999 29694 29609 29702 30001
spec 29635 29693 29636
subst 29997 29998 29882 30002 30003
+ 27395 29329
+ 364 30005
= 28719 11682
= 28718 1
+ 51 29707
+ 364 30009
= 28725 1
+ 51 29708
= 28729 216
refl 30012
law 30014
subst 30013 29708 29693 29716 30015
spec 29635 29707 29636
subst 30011 30012 29995 30016 30017
+ 364 29329
+ 364 30019
= 28738 11682
= 28737 1
+ 51 29717
= 28743 216
refl 30023
law 30025
subst 30024 29717 29707 29727 30026
spec 29635 29328 29636
subst 30022 30023 30009 30027 30028
refl 30020
law 30030
subst 30021 30019 30009 30029 30031
spec 29163 29329 29168
subst 30008 30020 30010 30032 30033
subst 30008 30010 29995 30018 30034
refl 30006
law 30036
subst 30007 30005 29995 30035 30037
spec 29177 29329 29178
subst 29994 30006 29996 30038 30039
subst 29994 29996 29882 30004 30040
+ 27396 8106
= 28763 29175
= 913 1
+ 29111 848
= 28767 29505
refl 30045
law 30047
subst 30046 848 27177 27379 30048
= 913 27865
refl 8106
law 30051
subst 30050 2352 29111 29224 30052
subst 30044 30045 29468 30049 30053
subst 30044 29468 29329 29511 30054
refl 30042
law 30056
subst 30043 8106 29329 30055 30057
+ 1 913
= 28538 30059
refl 29879
law 30061
subst 30060 8277 27396 29263 30062
subst 29881 30042 29993 30058 30063
subst 29881 29993 29882 30041 30064
subst 29881 29882 29880 29992 30065
+ 914 1
= 30067 8277
imp 30068 89
all 30069
imp 30070 89
s 28539
* 30072 690
s 30073
= 7 30074
imp 30075 89
all 30076
imp 30077 89
* 1 30074
+ 30079 5
= 739 30080
imp 30081 89
all 30082
imp 30083 89
imp 30084 89
imp 30078 30085
imp 30086 89
imp 19686 30087
imp 28794 30088
spec 1127 8106 3732
spec 30089 1 30090
= 30067 6153
imp 30092 89
all 30093
imp 30094 89
= 28790 5
imp 30096 89
all 30097
imp 30098 89
imp 29307 30099
imp 28824 30100
= 28795 17
imp 30102 89
all 30103
imp 30104 89
imp 108 28832
imp 30105 30106
all 30107
spec 125 8107 3732
spec 30108 6080 30109
spec 30101 879 30110
+ 8107 0
= 30112 6080
spec 30093 0 3732
= 28850 1
+ 29330 0
add0 29330
law 30117
= 28850 28858
= 914 1
s 29329
= 1 28354
+ 29329 0
s 30123
= 28864 193
add0 29329
law 30126
refl 30124
law 30128
subst 30125 30123 29329 30127 30129
addS 29329 0
law 30131
subst 29809 30124 30121 30130 30132
refl 29808
law 30134
subst 30122 29808 30121 30133 30135
= 914 193
refl 8107
law 30138
subst 30137 8106 29329 30055 30139
subst 30120 30121 29808 30136 30140
subst 30120 29808 29330 29829 30141
refl 30112
law 30143
subst 30119 8107 29330 30142 30144
subst 30115 30116 29330 30118 30145
subst 30115 29330 6080 29465 30146
mp 30113 30114 30147
intro 30148
mp 30095 30111 30149
mp 29299 30150 29588
mp 30071 30091 30151
mp 1173 30152 3732
subst 29878 29879 29880 30066 30153
mp 1231 29866 30154
intro 30155
mp 1234 29593 30156
intro 30157
intro 30158
mp 1173 3732 3732
intro 30160
intro 30161
mp 1175 3732 30162
intro 30163
dne 30164
mp 1173 30159 30165
intro 30166
mp 1158 3732 3732
intro 30168
intro 30169
mp 1175 3732 30170
intro 30171
dne 30172
mp 1158 30167 30173
intro 30174
mp 1176 3732 3732
intro 30176
intro 30177
mp 1178 3732 30178
intro 30179
dne 30180
mp 1176 30175 30181
intro 30182
mp 1143 3732 3732
intro 30184
intro 30185
mp 1178 3732 30186
intro 30187
dne 30188
mp 1143 30183 30189
intro 30190
mp 1179 30191 3732
intro 30192
intro 30193
intro 30194
gen 30195
gen 30196
gen 30197
gen 30198
gen 30199
gen 30200
gen 30201
gen 30202
gen 30203
gen 30204
mp 1250 28958 30205
intro 30206
imp 1018 89
imp 1036 30208
imp 30209 89
imp 30210 89
all 30211
imp 30212 89
imp 30213 89
all 30214
* 1266 5
s 30216
= 665 30217
imp 30218 89
all 30219
imp 30220 89
* 1 30217
+ 30222 112
= 17 30223
imp 30224 89
all 30225
imp 30226 89
imp 30227 89
imp 30221 30228
imp 30229 89
imp 21341 6372
all 30231
all 30232
imp 30233 89
imp 30230 30234
imp 30235 89
imp 30236 89
all 30237
imp 30238 89
imp 30239 89
all 30240
imp 30241 89
imp 9036 89
imp 679 30243
imp 30244 89
imp 30245 89
all 30246
imp 30247 89
imp 30248 89
all 30249
imp 30250 89
all 30251
= 1733 692
imp 30253 89
all 30254
imp 30255 89
imp 30256 89
imp 689 30257
imp 30258 89
imp 30259 264
imp 683 30260
all 30261
all 30262
imp 30263 89
imp 679 30264
imp 30265 89
imp 30266 89
all 30267
imp 30268 89
imp 30269 89
all 30270
imp 30271 89
all 30272
all 30273
spec 715 364 3732
spec 30274 127 30275
spec 30252 2352 30276
spec 30242 17 30277
= 1265 30217
imp 30279 89
all 30280
imp 30281 89
+ 30222 512
= 17 30283
imp 30284 89
all 30285
imp 30286 89
imp 30287 89
imp 30282 30288
imp 30289 89
* 1283 5
s 30291
= 1019 30292
imp 30293 89
all 30294
imp 30295 89
* 1 30292
+ 30297 364
= 17 30298
imp 30299 89
all 30300
imp 30301 89
imp 30302 89
imp 30296 30303
imp 30304 89
* 1300 5
s 30306
= 562 30307
imp 30308 89
all 30309
imp 30310 89
* 1 30307
+ 30312 127
= 17 30313
imp 30314 89
all 30315
imp 30316 89
imp 30317 89
imp 30311 30318
imp 30319 89
imp 30320 89
imp 30305 30321
imp 30322 89
imp 30323 89
imp 30290 30324
imp 30325 89
imp 30326 89
imp 30233 30327
imp 30328 89
imp 30329 89
all 30330
imp 30331 89
imp 30332 89
all 30333
imp 30334 89
imp 18541 9033
all 30336
all 30337
= 1726 10873
imp 30339 89
all 30340
imp 30341 89
+ 10878 519
= 17 30343
imp 30344 89
all 30345
imp 30346 89
imp 30347 89
imp 30342 30348
imp 30349 89
= 1265 10890
imp 30351 89
all 30352
imp 30353 89
+ 10895 512
= 17 30355
imp 30356 89
all 30357
imp 30358 89
imp 30359 89
imp 30354 30360
imp 30361 89
= 1019 10907
imp 30363 89
all 30364
imp 30365 89
+ 10912 364
= 17 30367
imp 30368 89
all 30369
imp 30370 89
imp 30371 89
imp 30366 30372
imp 30373 89
imp 30374 89
imp 30362 30375
imp 30376 89
imp 30377 89
imp 30350 30378
imp 30379 89
imp 30380 89
imp 30338 30381
imp 30382 89
imp 30383 89
all 30384
imp 30385 89
imp 30386 89
all 30387
imp 30388 89
= 169 11156
imp 30390 89
all 30391
imp 30392 89
imp 30393 9352
all 30394
all 30395
imp 30396 89
imp 30362 30397
imp 30398 89
imp 30399 89
all 30400
imp 30401 89
imp 30402 89
all 30403
* 11042 5
s 30405
= 665 30406
imp 30407 89
all 30408
imp 30409 89
* 1 30406
+ 30411 112
= 17 30412
imp 30413 89
all 30414
imp 30415 89
imp 30416 89
imp 30410 30417
imp 30418 89
= 169 11272
imp 30420 89
all 30421
imp 30422 89
imp 30423 6076
all 30424
all 30425
imp 30426 89
imp 30419 30427
imp 30428 89
imp 30429 89
all 30430
imp 30431 89
imp 30432 89
all 30433
imp 30434 89
imp 5260 264
imp 683 30436
all 30437
all 30438
imp 30439 89
imp 679 30440
imp 30441 89
imp 30442 89
all 30443
imp 30444 89
imp 30445 89
all 30446
imp 30447 89
all 30448
all 30449
spec 715 5 3732
spec 30450 1 30451
spec 713 8294 30452
spec 30435 112 30453
imp 18549 9051
all 30455
all 30456
* 11025 5
s 30458
= 6428 30459
imp 30460 89
all 30461
imp 30462 89
* 1 30459
+ 30464 690
= 17 30465
imp 30466 89
all 30467
imp 30468 89
imp 30469 89
imp 30463 30470
imp 30471 89
= 1726 30406
imp 30473 89
all 30474
imp 30475 89
+ 30411 519
= 17 30477
imp 30478 89
all 30479
imp 30480 89
imp 30481 89
imp 30476 30482
imp 30483 89
* 11059 5
s 30485
= 1265 30486
imp 30487 89
all 30488
imp 30489 89
* 1 30486
+ 30491 512
= 17 30492
imp 30493 89
all 30494
imp 30495 89
imp 30496 89
imp 30490 30497
imp 30498 89
imp 30499 89
imp 30484 30500
imp 30501 89
imp 30502 89
imp 30472 30503
imp 30504 89
imp 30505 89
imp 30457 30506
imp 30507 89
imp 30508 89
all 30509
imp 30510 89
imp 30511 89
all 30512
imp 30513 89
imp 18663 9077
all 30515
all 30516
* 11140 5
s 30518
= 6474 30519
imp 30520 89
all 30521
imp 30522 89
* 1 30519
+ 30524 739
= 17 30525
imp 30526 89
all 30527
imp 30528 89
imp 30529 89
imp 30523 30530
imp 30531 89
* 11157 5
s 30533
= 6428 30534
imp 30535 89
all 30536
imp 30537 89
* 1 30534
+ 30539 690
= 17 30540
imp 30541 89
all 30542
imp 30543 89
imp 30544 89
imp 30538 30545
imp 30546 89
* 11174 5
s 30548
= 1726 30549
imp 30550 89
all 30551
imp 30552 89
* 1 30549
+ 30554 519
= 17 30555
imp 30556 89
all 30557
imp 30558 89
imp 30559 89
imp 30553 30560
imp 30561 89
imp 30562 89
imp 30547 30563
imp 30564 89
imp 30565 89
imp 30532 30566
imp 30567 89
imp 30568 89
imp 30517 30569
imp 30570 89
imp 30571 89
all 30572
imp 30573 89
imp 30574 89
all 30575
imp 30576 89
= 169 20572
imp 30578 89
all 30579
imp 30580 89
imp 30581 9352
all 30582
all 30583
imp 30584 89
imp 30562 30585
imp 30586 89
imp 30587 89
all 30588
imp 30589 89
imp 30590 89
all 30591
* 11290 5
s 30593
= 665 30594
imp 30595 89
all 30596
imp 30597 89
* 1 30594
+ 30599 112
= 17 30600
imp 30601 89
all 30602
imp 30603 89
imp 30604 89
imp 30598 30605
imp 30606 89
= 169 20682
imp 30608 89
all 30609
imp 30610 89
imp 30611 6076
all 30612
all 30613
imp 30614 89
imp 30607 30615
imp 30616 89
imp 30617 89
all 30618
imp 30619 89
imp 30620 89
all 30621
imp 30622 89
spec 713 1299 30452
spec 30623 127 30624
imp 12760 264
imp 18778 30626
all 30627
all 30628
* 11256 5
s 30630
= 6595 30631
imp 30632 89
all 30633
imp 30634 89
* 1 30631
+ 30636 798
= 17 30637
imp 30638 89
all 30639
imp 30640 89
imp 30641 89
imp 30635 30642
imp 30643 89
* 11273 5
s 30645
= 6474 30646
imp 30647 89
all 30648
imp 30649 89
* 1 30646
+ 30651 739
= 17 30652
imp 30653 89
all 30654
imp 30655 89
imp 30656 89
imp 30650 30657
imp 30658 89
= 6428 30594
imp 30660 89
all 30661
imp 30662 89
+ 30599 690
= 17 30664
imp 30665 89
all 30666
imp 30667 89
imp 30668 89
imp 30663 30669
imp 30670 89
imp 30671 89
imp 30659 30672
imp 30673 89
imp 30674 89
imp 30644 30675
imp 30676 89
imp 30677 89
imp 30629 30678
imp 30679 89
imp 30680 89
all 30681
imp 30682 89
imp 30683 89
all 30684
imp 30685 89
imp 13193 264
imp 18865 30687
all 30688
all 30689
* 20539 5
s 30691
= 9148 30692
imp 30693 89
all 30694
imp 30695 89
* 1 30692
+ 30697 861
= 17 30698
imp 30699 89
all 30700
imp 30701 89
imp 30702 89
imp 30696 30703
imp 30704 89
* 20556 5
s 30706
= 6595 30707
imp 30708 89
all 30709
imp 30710 89
* 1 30707
+ 30712 798
= 17 30713
imp 30714 89
all 30715
imp 30716 89
imp 30717 89
imp 30711 30718
imp 30719 89
* 20573 5
s 30721
= 6474 30722
imp 30723 89
all 30724
imp 30725 89
* 1 30722
+ 30727 739
= 17 30728
imp 30729 89
all 30730
imp 30731 89
imp 30732 89
imp 30726 30733
imp 30734 89
imp 30735 89
imp 30720 30736
imp 30737 89
imp 30738 89
imp 30705 30739
imp 30740 89
imp 30741 89
imp 30690 30742
imp 30743 89
imp 30744 89
all 30745
imp 30746 89
imp 30747 89
all 30748
imp 30749 89
= 364 257
imp 30751 89
all 30752
imp 30753 89
imp 30754 89
imp 246 30755
imp 30756 89
imp 12760 30757
imp 18778 30758
all 30759
all 30760
= 112 30637
imp 30762 89
all 30763
imp 30764 89
imp 30765 89
imp 30635 30766
imp 30767 89
= 112 30652
imp 30769 89
all 30770
imp 30771 89
imp 30772 89
imp 30650 30773
imp 30774 89
= 112 30664
imp 30776 89
all 30777
imp 30778 89
imp 30779 89
imp 30663 30780
imp 30781 89
imp 30782 89
imp 30775 30783
imp 30784 89
imp 30785 89
imp 30768 30786
imp 30787 89
imp 30788 89
imp 30761 30789
imp 30790 89
imp 30791 89
all 30792
imp 30793 89
spec 30748 5 3732
spec 30792 1 3732
= 665 20682
imp 30797 89
all 30798
imp 30799 89
* 222 512
s 30801
= 7 30802
imp 30803 89
all 30804
imp 30805 89
* 1 30802
+ 30807 5
= 519 30808
imp 30809 89
all 30810
imp 30811 89
imp 30812 89
imp 30806 30813
imp 30814 89
imp 30815 624
imp 30800 30816
= 169 20789
imp 30818 89
all 30819
imp 30820 89
imp 30821 10257
all 30822
spec 30823 5 3732
spec 30817 1 30824
+ 18659 1
= 30826 20572
imp 30827 89
all 30828
imp 30829 89
= 665 18774
imp 30831 89
all 30832
imp 30833 89
+ 18774 1
= 30835 5
imp 30836 89
all 30837
imp 30838 89
imp 30839 15723
imp 30834 30840
= 562 17
imp 30842 89
all 30843
imp 30844 89
= 562 5
imp 30846 89
all 30847
imp 30848 89
imp 108 30849
imp 30845 30850
all 30851
spec 125 6 3732
spec 30852 11255 30853
spec 30841 11289 30854
mp 18663 30855 3732
= 11289 11289
spec 30828 848 3732
refl 11289
law 30859
mp 30857 30858 30860
intro 30861
mp 30830 30856 30862
mp 30581 30825 30863
= 169 20555
imp 30865 89
all 30866
imp 30867 89
= 665 20665
imp 30869 89
all 30870
imp 30871 89
* 222 690
s 30873
= 7 30874
imp 30875 89
all 30876
imp 30877 89
* 1 30874
+ 30879 5
= 739 30880
imp 30881 89
all 30882
imp 30883 89
imp 30884 89
imp 30878 30885
imp 30886 89
imp 30887 30815
imp 30872 30888
= 169 20772
imp 30890 89
all 30891
imp 30892 89
imp 30893 2775
all 30894
spec 30895 5 3732
spec 30889 1 30896
= 30826 20555
imp 30898 89
all 30899
imp 30900 89
spec 30841 11272 30854
mp 18663 30902 3732
= 11272 11272
spec 30899 51 3732
refl 11272
law 30906
mp 30904 30905 30907
intro 30908
mp 30901 30903 30909
mp 30868 30897 30910
* 222 2050
s 30912
= 7 30913
imp 30914 89
all 30915
imp 30916 89
* 1 30913
+ 30918 5
= 2528 30919
imp 30920 89
all 30921
imp 30922 89
imp 30923 89
imp 30917 30924
imp 30925 89
imp 30926 30887
imp 30834 30927
imp 13193 807
imp 18865 30929
all 30930
spec 30931 5 3732
spec 30928 1 30932
mp 18663 30933 3732
mp 8558 30934 3732
mp 699 30911 30935
mp 2396 30864 30936
intro 30937
intro 30938
gen 30939
gen 30940
mp 30517 3732 30941
= 6474 11197
imp 30943 89
all 30944
imp 30945 89
+ 11202 739
= 127 30947
imp 30948 89
all 30949
imp 30950 89
imp 30951 89
imp 30946 30952
imp 30953 89
+ 11140 1
= 30955 11173
imp 30956 89
all 30957
imp 30958 89
+ 11256 1
= 30960 11289
imp 30961 89
all 30962
imp 30963 89
= 7 11313
imp 30965 89
all 30966
imp 30967 89
+ 11318 5
= 364 30969
imp 30970 89
all 30971
imp 30972 89
imp 30973 89
imp 30968 30974
imp 30975 89
* 11256 17
s 30977
= 7 30978
imp 30979 89
all 30980
imp 30981 89
* 1 30978
+ 30983 5
= 112 30984
imp 30985 89
all 30986
imp 30987 89
imp 30988 89
imp 30982 30989
imp 30990 89
imp 30976 30991
imp 30964 30992
spec 30583 11024 3732
spec 30993 690 30994
+ 11025 51
= 30996 11058
spec 30957 51 3732
+ 11140 51
= 30999 1
+ 739 739
+ 739 31001
+ 51 31002
+ 51 31003
= 1 11173
= 11173 1
+ 31002 27177
+ 798 798
+ 798 31008
+ 31009 27177
= 31010 1
+ 51 31001
+ 51 31012
+ 739 31013
+ 51 31008
+ 51 31015
+ 798 31016
= 31017 1
+ 739 31012
+ 51 31019
+ 798 31015
+ 51 31021
= 31022 216
+ 798 216
+ 51 24984
= 31024 31025
+ 861 8
+ 861 1
+ 5 31028
= 31027 31029
all 31030
spec 34 739 3732
spec 31031 51 31032
spec 31026 31001 31033
refl 31020
law 31035
subst 31023 31019 31003 31034 31036
spec 31026 31012 31033
subst 31018 31020 31004 31037 31038
+ 31001 27177
+ 739 31040
+ 31008 27177
+ 798 31042
= 31043 24984
= 31042 1
+ 51 739
+ 51 31046
+ 739 31047
+ 51 798
+ 51 31049
+ 798 31050
= 31051 1
+ 739 31046
+ 51 31053
+ 798 31049
+ 51 31055
= 31056 216
spec 31026 739 31033
refl 31054
law 31059
subst 31057 31053 31012 31058 31060
spec 31026 31046 31033
subst 31052 31054 31013 31061 31062
+ 739 27177
+ 739 31064
+ 798 27177
+ 798 31066
= 31067 24984
= 31066 1
+ 739 51
+ 51 31070
+ 798 51
+ 51 31072
= 31073 216
+ 1 798
= 24984 31075
spec 15 739 3732
spec 31076 51 31077
refl 31071
law 31079
subst 31074 31070 31046 31078 31080
spec 31026 51 31033
subst 31069 31071 31047 31081 31082
refl 31065
law 31084
subst 31068 31064 31047 31083 31085
+ 31008 1
+ 798 24984
= 31087 31088
+ 861 5
+ 31090 1
= 31091 31027
all 31092
spec 23 739 3732
spec 31093 739 31094
spec 31089 27177 31095
subst 31045 31065 31048 31086 31096
subst 31045 31048 31013 31063 31097
refl 31041
law 31099
subst 31044 31040 31013 31098 31100
+ 31009 1
+ 798 31087
= 31102 31103
spec 31093 31001 31094
spec 31104 27177 31105
subst 31011 31041 31014 31101 31106
subst 31011 31014 31004 31039 31107
+ 31002 848
+ 31009 848
= 31110 31102
refl 31109
law 31112
subst 31111 848 27177 27379 31113
= 11173 27865
= 11139 1
* 27178 739
* 27178 798
= 31118 1
* 51 739
* 27177 739
+ 31120 31121
* 51 798
* 27177 798
+ 31123 31124
= 31125 1
+ 739 31121
+ 798 31124
= 31128 24984
= 31124 1
+ 31120 31120
+ 31123 31123
= 31132 1
+ 739 31120
+ 798 31123
= 31135 24984
spec 56 739 3732
refl 31134
law 31138
subst 31136 31120 739 31137 31139
+ 1 31123
= 31132 31141
refl 31131
law 31143
subst 31142 31120 739 31137 31144
subst 31133 31134 31001 31140 31145
spec 27305 739 27311
subst 31130 31131 31001 31146 31147
refl 31127
law 31149
subst 31129 31121 31001 31148 31150
+ 1 31124
= 31125 31152
refl 31122
law 31154
subst 31153 31120 739 31137 31155
subst 31126 31127 31002 31151 31156
spec 27326 739 27327
subst 31119 31122 31002 31157 31158
* 1 798
= 11139 31160
refl 11024
law 31162
subst 31161 849 27178 27384 31163
subst 31116 31117 31002 31159 31164
refl 11058
law 31166
subst 31115 11024 31002 31165 31167
subst 31006 31109 31007 31114 31168
subst 31006 31007 31004 31108 31169
subst 31005 11058 31004 31170 31167
+ 31003 51
+ 51 31009
+ 31173 51
= 31174 1
+ 31002 51
+ 51 31176
+ 31009 51
+ 51 31178
= 31179 216
= 31178 1
+ 31001 51
+ 739 31182
+ 31008 51
+ 798 31184
= 31185 24984
= 31184 1
+ 739 31070
+ 798 31072
= 31189 24984
refl 31188
law 31191
subst 31190 31070 31046 31078 31192
spec 31089 51 31095
subst 31187 31188 31053 31193 31194
subst 31187 31053 31012 31058 31195
refl 31183
law 31197
subst 31186 31182 31012 31196 31198
spec 31104 51 31105
subst 31181 31183 31019 31199 31200
subst 31181 31019 31003 31034 31201
refl 31177
law 31203
subst 31180 31176 31003 31202 31204
+ 31173 1
+ 51 31102
= 31206 31207
spec 11603 31002 11604
spec 31208 51 31209
subst 31175 31177 31004 31205 31210
= 30999 28201
= 11140 1
s 31002
= 1 31178
+ 31002 0
s 31216
+ 31009 0
s 31218
= 31219 193
add0 31002
law 31221
refl 31217
law 31223
subst 31220 31216 31002 31222 31224
addS 31002 0
law 31226
subst 31181 31217 31214 31225 31227
refl 31176
law 31229
subst 31215 31176 31214 31228 31230
= 11140 193
refl 11025
law 31233
subst 31232 11024 31002 31165 31234
subst 31213 31214 31176 31231 31235
subst 31213 31176 31003 31202 31236
refl 30996
law 31238
subst 31212 11025 31003 31237 31239
subst 31000 31172 31004 31211 31240
subst 31000 31004 11058 31171 31241
mp 30997 30998 31242
intro 31243
mp 30959 30995 31244
= 6474 11142
imp 31246 89
all 31247
imp 31248 89
+ 11147 739
= 512 31250
imp 31251 89
all 31252
imp 31253 89
imp 31254 89
imp 31249 31255
imp 31256 89
= 30955 11156
imp 31258 89
all 31259
imp 31260 89
= 30960 11272
imp 31262 89
all 31263
imp 31264 89
= 7 11258
imp 31266 89
all 31267
imp 31268 89
+ 11263 5
= 519 31270
imp 31271 89
all 31272
imp 31273 89
imp 31274 89
imp 31269 31275
imp 31276 89
imp 31277 30976
imp 31265 31278
imp 30868 10257
all 31280
spec 31281 11024 3732
spec 31279 690 31282
= 11025 11041
= 30960 5
imp 31285 89
all 31286
imp 31287 89
imp 31213 31288
spec 110 11025 3732
spec 31289 11041 31290
= 1 11156
= 11156 1
= 11156 28201
refl 11041
law 31295
subst 31294 11024 31002 31165 31296
subst 31293 31176 31003 31202 31297
subst 31292 11041 31003 31298 31296
subst 31213 31003 11041 31299 31237
mp 31284 31291 31300
mp 31261 31283 31301
mp 31257 31302 3732
mp 30954 31245 31303
mp 30532 3732 31304
= 6428 11212
imp 31306 89
all 31307
imp 31308 89
+ 11217 690
= 127 31310
imp 31311 89
all 31312
imp 31313 89
imp 31314 89
imp 31309 31315
imp 31316 89
+ 11157 1
= 31318 11173
imp 31319 89
all 31320
imp 31321 89
+ 11273 1
= 31323 11289
imp 31324 89
all 31325
imp 31326 89
= 7 11328
imp 31328 89
all 31329
imp 31330 89
+ 11333 5
= 364 31332
imp 31333 89
all 31334
imp 31335 89
imp 31336 89
imp 31331 31337
imp 31338 89
* 11273 17
s 31340
= 7 31341
imp 31342 89
all 31343
imp 31344 89
* 1 31341
+ 31346 5
= 112 31347
imp 31348 89
all 31349
imp 31350 89
imp 31351 89
imp 31345 31352
imp 31353 89
imp 31339 31354
imp 31327 31355
spec 30583 11041 3732
spec 31356 519 31357
= 11042 11058
= 11157 1
= 31323 5
imp 31361 89
all 31362
imp 31363 89
imp 31360 31364
spec 110 11042 3732
spec 31365 11058 31366
s 31003
= 1 31174
+ 31003 0
s 31370
+ 31173 0
s 31372
= 31373 193
add0 31003
law 31375
refl 31371
law 31377
subst 31374 31370 31003 31376 31378
addS 31003 0
law 31380
subst 31175 31371 31368 31379 31381
refl 31172
law 31383
subst 31369 31172 31368 31382 31384
= 11157 193
refl 11042
law 31387
subst 31386 11041 31003 31298 31388
subst 31360 31368 31172 31385 31389
subst 31360 31172 31004 31211 31390
subst 31360 31004 11058 31171 31391
mp 31359 31367 31392
mp 31322 31358 31393
mp 31317 31394 3732
mp 30547 3732 31395
mp 30562 31396 3732
intro 31397
mp 30565 31305 31398
intro 31399
mp 30568 30942 31400
intro 31401
mp 30571 30796 31402
intro 31403
mp 30794 30795 31404
intro 31405
intro 31406
mp 30584 3732 3732
intro 31408
intro 31409
mp 30586 3732 31410
intro 31411
dne 31412
mp 30584 31407 31413
intro 31414
mp 30562 3732 3732
intro 31416
intro 31417
mp 30586 3732 31418
intro 31419
dne 31420
mp 30562 31415 31421
intro 31422
mp 30587 31423 3732
mp 30750 3732 31424
intro 31425
gen 31426
mp 30589 3732 31427
intro 31428
dne 31429
mp 30686 3732 31430
intro 31431
gen 31432
mp 30592 30625 31433
intro 31434
dne 31435
intro 31436
mp 30396 3732 3732
intro 31438
intro 31439
mp 30398 3732 31440
intro 31441
dne 31442
mp 30396 31437 31443
intro 31444
mp 30362 3732 3732
intro 31446
intro 31447
mp 30398 3732 31448
intro 31449
dne 31450
mp 30362 31445 31451
intro 31452
mp 30399 31453 3732
mp 30577 3732 31454
intro 31455
gen 31456
mp 30401 3732 31457
intro 31458
dne 31459
mp 30514 3732 31460
intro 31461
gen 31462
mp 30404 30454 31463
intro 31464
dne 31465
intro 31466
mp 1018 3732 3732
intro 31468
intro 31469
mp 30209 3732 31470
intro 31471
dne 31472
mp 1018 31467 31473
intro 31474
mp 1036 3732 3732
intro 31476
intro 31477
mp 30209 3732 31478
intro 31479
dne 31480
mp 1036 31475 31481
intro 31482
mp 30210 31483 3732
mp 30389 3732 31484
intro 31485
gen 31486
mp 30212 3732 31487
intro 31488
dne 31489
mp 30335 3732 31490
intro 31491
gen 31492
mp 30215 30278 31493
intro 31494
dne 31495
gen 31496
gen 31497
gen 31498
gen 31499
gen 31500
gen 31501
mp 1091 30207 31502
intro 31503
= 7 24186
imp 31505 89
all 31506
imp 31507 89
+ 24191 5
= 690 31509
imp 31510 89
all 31511
imp 31512 89
imp 31513 89
imp 31508 31514
imp 31515 89
= 7 24011
imp 31517 89
all 31518
imp 31519 89
+ 24016 5
= 798 31521
imp 31522 89
all 31523
imp 31524 89
imp 31525 89
imp 31520 31526
imp 31527 89
imp 31516 31528
imp 27593 31529
imp 23512 31530
imp 748 870
imp 854 31532
imp 23621 31533
all 31534
imp 511 18542
all 31536
all 31537
imp 807 1107
imp 756 31539
imp 31538 31540
all 31541
all 31542
= 1733 521
imp 31544 89
all 31545
imp 31546 89
imp 31547 89
imp 518 31548
imp 31549 89
imp 12760 31550
imp 511 31551
all 31552
all 31553
= 861 643
imp 31555 89
all 31556
imp 31557 89
imp 31558 89
imp 641 31559
imp 31560 89
imp 31561 7576
imp 756 31562
imp 31554 31563
all 31564
all 31565
all 31566
imp 13193 528
imp 511 31568
all 31569
all 31570
imp 763 8558
imp 756 31572
imp 31571 31573
all 31574
all 31575
all 31576
all 31577
= 7195 741
imp 31579 89
all 31580
imp 31581 89
imp 31582 89
imp 738 31583
imp 31584 89
imp 31585 528
imp 511 31586
all 31587
all 31588
= 2528 521
imp 31590 89
all 31591
imp 31592 89
imp 31593 89
imp 518 31594
imp 31595 89
imp 763 31596
imp 756 31597
imp 31589 31598
all 31599
all 31600
all 31601
all 31602
all 31603
spec 772 690 3732
spec 31604 519 31605
spec 31578 512 31606
spec 31567 364 31607
spec 31543 879 31608
spec 31535 2352 31609
spec 31531 17 31610
mp 874 31611 3732
mp 29274 31612 29589
mp 950 31613 3732
mp 895 3732 31614
= 7 24201
imp 31616 89
all 31617
imp 31618 89
+ 24206 5
= 690 31620
imp 31621 89
all 31622
imp 31623 89
imp 31624 89
imp 31619 31625
imp 31626 89
= 7 24026
imp 31628 89
all 31629
imp 31630 89
+ 24031 5
= 798 31632
imp 31633 89
all 31634
imp 31635 89
imp 31636 89
imp 31631 31637
imp 31638 89
imp 31627 31639
imp 28293 31640
imp 23512 31641
spec 31535 8089 31609
spec 31642 5 31643
mp 874 31644 3732
mp 29763 31645 29862
mp 965 31646 3732
mp 912 3732 31647
imp 24229 24054
imp 28794 31649
imp 23512 31650
spec 31535 8106 31609
spec 31651 1 31652
mp 874 31653 3732
mp 30071 31654 30151
mp 980 31655 3732
mp 929 31648 31656
intro 31657
mp 932 31615 31658
intro 31659
intro 31660
mp 980 3732 3732
intro 31662
intro 31663
mp 982 3732 31664
intro 31665
dne 31666
mp 980 31661 31667
intro 31668
mp 965 3732 3732
intro 31670
intro 31671
mp 982 3732 31672
intro 31673
dne 31674
mp 965 31669 31675
intro 31676
mp 983 3732 3732
intro 31678
intro 31679
mp 985 3732 31680
intro 31681
dne 31682
mp 983 31677 31683
intro 31684
mp 950 3732 3732
intro 31686
intro 31687
mp 985 3732 31688
intro 31689
dne 31690
mp 950 31685 31691
intro 31692
mp 986 31693 3732
intro 31694
intro 31695
intro 31696
gen 31697
gen 31698
gen 31699
gen 31700
gen 31701
gen 31702
gen 31703
gen 31704
gen 31705
mp 1010 31504 31706
intro 31707
imp 31528 31516
imp 27593 31709
spec 873 2352 3732
spec 31710 17 31711
mp 29274 31712 29589
mp 895 31713 3732
mp 950 3732 31714
imp 31639 31627
imp 28293 31716
spec 873 8089 3732
spec 31717 5 31718
mp 29763 31719 29862
mp 912 31720 3732
mp 965 3732 31721
imp 24054 24229
imp 28794 31723
spec 873 8106 3732
spec 31724 1 31725
mp 30071 31726 30151
mp 929 31727 3732
mp 980 31722 31728
intro 31729
mp 983 31715 31730
intro 31731
intro 31732
mp 929 3732 3732
intro 31734
intro 31735
mp 931 3732 31736
intro 31737
dne 31738
mp 929 31733 31739
intro 31740
mp 912 3732 3732
intro 31742
intro 31743
mp 931 3732 31744
intro 31745
dne 31746
mp 912 31741 31747
intro 31748
mp 932 3732 3732
intro 31750
intro 31751
mp 934 3732 31752
intro 31753
dne 31754
mp 932 31749 31755
intro 31756
mp 895 3732 3732
intro 31758
intro 31759
mp 934 3732 31760
intro 31761
dne 31762
mp 895 31757 31763
intro 31764
mp 935 31765 3732
intro 31766
intro 31767
intro 31768
gen 31769
gen 31770
gen 31771
gen 31772
gen 31773
gen 31774
gen 31775
gen 31776
gen 31777
mp 998 31708 31778
intro 31779
= 169 563
imp 31781 89
all 31782
imp 31783 89
imp 31784 829
all 31785
all 31786
imp 31787 89
imp 811 31788
imp 31789 89
imp 31790 89
all 31791
imp 31792 89
imp 31793 89
all 31794
imp 31795 89
imp 841 31796
all 31797
imp 511 6224
all 31799
all 31800
= 169 0
imp 31802 89
all 31803
imp 31804 89
+ 364 17
s 31806
* 31807 112
s 31808
= 7 31809
imp 31810 89
all 31811
imp 31812 89
* 1 31809
+ 31814 5
= 127 31815
imp 31816 89
all 31817
imp 31818 89
imp 31819 89
imp 31813 31820
imp 31821 89
imp 528 31822
imp 31805 31823
all 31824
all 31825
imp 31826 89
imp 31801 31827
imp 31828 89
imp 31829 89
all 31830
imp 31831 89
imp 31832 89
all 31833
imp 31834 89
ind 841
= 690 257
imp 31837 89
all 31838
imp 31839 89
imp 31840 89
imp 246 31841
imp 31842 89
imp 699 31843
imp 16730 31844
all 31845
all 31846
* 721 112
s 31848
= 7 31849
imp 31850 89
all 31851
imp 31852 89
* 1 31849
+ 31854 5
= 690 31855
imp 31856 89
all 31857
imp 31858 89
imp 31859 89
imp 31853 31860
imp 31861 89
imp 2396 31862
imp 31805 31863
all 31864
all 31865
imp 31866 89
imp 31847 31867
imp 31868 89
imp 31869 89
all 31870
imp 31871 89
spec 31833 127 3732
imp 528 528
imp 756 31874
all 31875
all 31876
* 26234 512
s 31878
= 7 31879
imp 31880 89
all 31881
imp 31882 89
* 1 31879
+ 31884 5
= 519 31885
imp 31886 89
all 31887
imp 31888 89
imp 31889 89
imp 31883 31890
imp 31891 89
imp 763 31892
imp 31805 31893
all 31894
all 31895
imp 31896 89
imp 31877 31897
imp 31898 89
spec 31870 112 3732
intro 3732
intro 31901
gen 31902
gen 31903
mp 31877 3732 31904
= 169 17
imp 31906 89
all 31907
imp 31908 89
spec 181 5 3732
= 2 17
imp 31911 89
all 31912
imp 31913 89
= 665 0
imp 31915 89
all 31916
imp 31917 89
imp 97 15723
imp 31918 31919
spec 30852 0 30853
spec 31920 5 31921
mp 31805 31922 3732
spec 97 5 3732
mp 31914 31923 31924
mp 31909 31910 31925
intro 31926
dne 31927
intro 31928
intro 31929
gen 31930
gen 31931
mp 31896 31905 31932
intro 31933
mp 31899 31900 31934
intro 31935
mp 31872 31873 31936
intro 31937
mp 31835 31836 31938
imp 22180 6372
all 31940
all 31941
= 169 1264
imp 31943 89
all 31944
imp 31945 89
* 11753 112
s 31947
= 7 31948
imp 31949 89
all 31950
imp 31951 89
* 1 31948
+ 31953 5
= 127 31954
imp 31955 89
all 31956
imp 31957 89
imp 31958 89
imp 31952 31959
imp 31960 89
imp 748 31961
imp 31946 31962
all 31963
all 31964
imp 31965 89
imp 31942 31966
imp 31967 89
imp 31968 89
all 31969
imp 31970 89
imp 31971 89
all 31972
imp 31973 89
= 169 690
imp 31975 89
all 31976
imp 31977 89
imp 31978 9033
all 31979
all 31980
= 169 1725
imp 31982 89
all 31983
imp 31984 89
* 11768 112
s 31986
= 7 31987
imp 31988 89
all 31989
imp 31990 89
* 1 31987
+ 31992 5
= 127 31993
imp 31994 89
all 31995
imp 31996 89
imp 31997 89
imp 31991 31998
imp 31999 89
imp 807 32000
imp 31985 32001
all 32002
all 32003
imp 32004 89
imp 31981 32005
imp 32006 89
imp 32007 89
all 32008
imp 32009 89
imp 32010 89
all 32011
imp 32012 89
* 561 512
s 32014
= 7 32015
imp 32016 89
all 32017
imp 32018 89
* 1 32015
+ 32020 5
= 519 32021
imp 32022 89
all 32023
imp 32024 89
imp 32025 89
imp 32019 32026
imp 32027 89
imp 32028 89
all 32029
imp 699 89
all 32031
imp 32032 89
= 739 257
imp 32034 89
all 32035
imp 32036 89
imp 32037 89
imp 246 32038
imp 32039 89
imp 32040 89
all 32041
imp 32042 89
all 32043
spec 274 364 3732
spec 32044 127 32045
spec 32033 17 32046
= 169 739
imp 32048 89
all 32049
imp 32050 89
imp 32051 9051
all 32052
all 32053
= 169 2962
imp 32055 89
all 32056
imp 32057 89
+ 739 17
s 32059
* 32060 112
s 32061
= 7 32062
imp 32063 89
all 32064
imp 32065 89
* 1 32062
+ 32067 5
= 127 32068
imp 32069 89
all 32070
imp 32071 89
imp 32072 89
imp 32066 32073
imp 32074 89
imp 870 32075
imp 32058 32076
all 32077
all 32078
imp 32079 89
imp 32054 32080
imp 32081 89
imp 32082 89
all 32083
imp 32084 89
imp 32085 89
all 32086
imp 32087 89
+ 519 512
s 32089
* 32090 5
s 32091
= 665 32092
imp 32093 89
all 32094
imp 32095 89
* 1 32092
+ 32097 112
= 17 32098
imp 32099 89
all 32100
imp 32101 89
imp 32102 89
imp 32096 32103
imp 32104 89
+ 739 690
= 169 32106
imp 32107 89
all 32108
imp 32109 89
imp 32110 6076
all 32111
all 32112
imp 32113 89
imp 32105 32114
imp 32115 89
imp 32116 89
all 32117
imp 32118 89
imp 32119 89
all 32120
s 22900
* 32122 5
s 32123
= 665 32124
imp 32125 89
all 32126
imp 32127 89
* 1 32124
+ 32129 112
= 17 32130
imp 32131 89
all 32132
imp 32133 89
imp 32134 89
imp 32128 32135
imp 32136 89
+ 798 739
= 169 32138
imp 32139 89
all 32140
imp 32141 89
imp 32142 700
all 32143
all 32144
imp 32145 89
imp 32137 32146
imp 32147 89
imp 32148 89
all 32149
imp 32150 89
imp 32151 89
all 32152
imp 32153 89
imp 683 6224
all 32155
all 32156
imp 32157 89
imp 679 32158
imp 32159 89
imp 32160 89
all 32161
imp 32162 89
imp 32163 89
all 32164
imp 32165 89
all 32166
+ 127 112
imp 9061 264
imp 683 32169
all 32170
all 32171
imp 32172 89
imp 679 32173
imp 32174 89
imp 32175 89
all 32176
imp 32177 89
imp 32178 89
all 32179
imp 32180 89
all 32181
all 32182
spec 715 17 3732
spec 32183 5 32184
spec 32167 32168 32185
spec 32154 1 32186
= 169 798
imp 32188 89
all 32189
imp 32190 89
imp 32191 9077
all 32192
all 32193
= 169 6228
imp 32195 89
all 32196
imp 32197 89
+ 798 17
s 32199
* 32200 112
s 32201
= 7 32202
imp 32203 89
all 32204
imp 32205 89
* 1 32202
+ 32207 5
= 127 32208
imp 32209 89
all 32210
imp 32211 89
imp 32212 89
imp 32206 32213
imp 32214 89
imp 1107 32215
imp 32198 32216
all 32217
all 32218
imp 32219 89
imp 32194 32220
imp 32221 89
imp 32222 89
all 32223
imp 32224 89
imp 32225 89
all 32226
imp 32227 89
= 169 861
imp 32229 89
all 32230
imp 32231 89
imp 32232 30626
all 32233
all 32234
= 169 6459
imp 32236 89
all 32237
imp 32238 89
+ 861 17
s 32240
* 32241 112
s 32242
= 7 32243
imp 32244 89
all 32245
imp 32246 89
* 1 32243
+ 32248 5
= 127 32249
imp 32250 89
all 32251
imp 32252 89
imp 32253 89
imp 32247 32254
imp 32255 89
imp 7576 32256
imp 32239 32257
all 32258
all 32259
imp 32260 89
imp 32235 32261
imp 32262 89
imp 32263 89
all 32264
imp 32265 89
imp 32266 89
all 32267
imp 32268 89
imp 8558 30757
imp 32191 32270
all 32271
all 32272
= 364 32208
imp 32274 89
all 32275
imp 32276 89
imp 32277 89
imp 32206 32278
imp 32279 89
imp 1107 32280
imp 32198 32281
all 32282
all 32283
imp 32284 89
imp 32273 32285
imp 32286 89
imp 32287 89
all 32288
imp 32289 89
spec 32267 5 3732
spec 32288 1 3732
= 665 32138
imp 32293 89
all 32294
imp 32295 89
* 222 519
s 32297
= 7 32298
imp 32299 89
all 32300
imp 32301 89
* 1 32298
+ 32303 5
= 690 32304
imp 32305 89
all 32306
imp 32307 89
imp 32308 89
imp 32302 32309
imp 32310 89
imp 32311 624
imp 32296 32312
+ 861 798
= 169 32314
imp 32315 89
all 32316
imp 32317 89
imp 32318 6828
all 32319
spec 32320 5 3732
spec 32313 1 32321
= 11586 32106
imp 32323 89
all 32324
imp 32325 89
= 665 798
imp 32327 89
all 32328
imp 32329 89
= 24984 5
imp 32331 89
all 32332
imp 32333 89
imp 32334 15723
imp 32330 32335
spec 30852 690 30853
spec 32336 22900 32337
mp 32051 32338 3732
= 22900 22900
spec 32324 519 3732
refl 22900
law 32342
mp 32340 32341 32343
intro 32344
mp 32326 32339 32345
mp 32110 32322 32346
* 222 1733
s 32348
= 7 32349
imp 32350 89
all 32351
imp 32352 89
* 1 32349
+ 32354 5
= 2050 32355
imp 32356 89
all 32357
imp 32358 89
imp 32359 89
imp 32353 32360
imp 32361 89
imp 32362 32311
imp 32330 32363
imp 32232 13168
all 32365
spec 32366 5 3732
spec 32364 1 32367
mp 32051 32368 3732
mp 7576 32369 3732
mp 528 32347 32370
intro 32371
intro 32372
gen 32373
gen 32374
mp 32054 3732 32375
= 5 519
imp 32377 89
* 32060 512
s 32379
= 7 32380
imp 32381 89
all 32382
imp 32383 89
* 1 32380
+ 32385 5
= 519 32386
imp 32387 89
all 32388
imp 32389 89
imp 32390 89
imp 32384 32391
imp 32392 89
+ 32060 1
= 32394 32106
imp 32395 89
all 32396
imp 32397 89
+ 798 112
s 32399
+ 32400 1
= 32401 32138
imp 32402 89
all 32403
imp 32404 89
* 32400 519
s 32406
= 7 32407
imp 32408 89
all 32409
imp 32410 89
* 1 32407
+ 32412 5
= 690 32413
imp 32414 89
all 32415
imp 32416 89
imp 32417 89
imp 32411 32418
imp 32419 89
* 32400 127
s 32421
= 7 32422
imp 32423 89
all 32424
imp 32425 89
* 1 32422
+ 32427 5
= 364 32428
imp 32429 89
all 32430
imp 32431 89
imp 32432 89
imp 32426 32433
imp 32434 89
imp 32420 32435
imp 32405 32436
spec 32320 27463 3732
spec 32437 1 32438
= 32401 5
imp 32440 89
all 32441
imp 32442 89
+ 519 690
= 1 32106
+ 1 739
= 11586 32446
spec 15 690 3732
spec 32447 519 32448
subst 32445 22900 32444 32449 32343
+ 739 798
= 7 32451
imp 32452 89
all 32453
imp 32454 89
+ 5 690
= 1 32059
spec 32447 5 32448
refl 27463
law 32459
subst 32457 27463 32456 32458 32460
= 11586 739
imp 32462 89
all 32463
imp 32464 89
= 665 739
imp 32466 89
all 32467
imp 32468 89
+ 112 798
s 32470
+ 32471 1
+ 739 5
= 32472 32473
imp 32474 89
all 32475
imp 32476 89
imp 32334 32477
imp 32469 32478
+ 798 5
= 722 32480
imp 32481 89
all 32482
imp 32483 89
imp 108 32484
imp 22295 32485
all 32486
= 1019 112
imp 32488 89
all 32489
imp 32490 89
+ 31807 1
= 32492 135
imp 32493 89
all 32494
imp 32495 89
imp 108 32496
imp 32491 32497
all 32498
all 32499
spec 731 5 3732
spec 32500 519 32501
spec 32487 690 32502
spec 32479 690 32503
mp 31978 32504 3732
spec 92 690 3732
mp 32465 32505 32506
subst 32455 32456 27463 32461 32507
subst 32443 32444 22900 32450 32508
mp 32398 32439 32509
imp 26852 32420
imp 32469 32511
* 32241 690
s 32513
= 7 32514
imp 32515 89
all 32516
imp 32517 89
* 1 32514
+ 32519 5
= 739 32520
imp 32521 89
all 32522
imp 32523 89
imp 32524 89
imp 32518 32525
imp 32526 89
imp 7576 32527
imp 32191 32528
all 32529
spec 32530 5 3732
spec 32512 1 32531
mp 31978 32532 3732
mp 870 32533 3732
mp 32393 32510 32534
intro 32535
= 25 690
imp 32537 89
all 32538
imp 32539 89
imp 20433 15723
imp 121 32541
spec 210 5 3732
spec 32542 519 32543
spec 26756 519 26757
mp 32058 32545 3732
mp 32540 32544 32546
mp 32378 32547 3732
mp 31978 32536 32548
mp 32075 3732 32549
intro 32550
s 32480
* 32552 127
s 32553
= 169 32554
imp 32555 89
all 32556
imp 32557 89
* 1 32554
+ 32559 17
= 364 32560
imp 32561 89
all 32562
imp 32563 89
imp 32564 89
imp 32558 32565
imp 32566 89
subst 17769 5 519 3732 17771
s 32138
* 32569 127
s 32570
= 7 32571
imp 32572 89
all 32573
imp 32574 89
* 1 32571
+ 32576 5
= 364 32577
imp 32578 89
all 32579
imp 32580 89
imp 32581 89
imp 32575 32582
imp 32583 89
* 2962 798
s 32585
= 7 32586
imp 32587 89
all 32588
imp 32589 89
* 1 32586
+ 32591 5
= 861 32592
imp 32593 89
all 32594
imp 32595 89
imp 32596 89
imp 32590 32597
imp 32598 89
= 1019 32586
imp 32600 89
all 32601
imp 32602 89
+ 32591 364
= 861 32604
imp 32605 89
all 32606
imp 32607 89
imp 32608 89
imp 32603 32609
imp 32610 89
* 6228 861
s 32612
= 1265 32613
imp 32614 89
all 32615
imp 32616 89
* 1 32613
+ 32618 512
= 1098 32619
imp 32620 89
all 32621
imp 32622 89
imp 32623 89
imp 32617 32624
imp 32625 89
= 7 32613
imp 32627 89
all 32628
imp 32629 89
+ 32618 5
= 1098 32631
imp 32632 89
all 32633
imp 32634 89
imp 32635 89
imp 32630 32636
imp 32637 89
imp 32638 22906
imp 32626 32639
* 6459 1098
s 32641
= 169 32642
imp 32643 89
all 32644
imp 32645 89
* 1 32642
+ 32647 17
= 1733 32648
imp 32649 89
all 32650
imp 32651 89
imp 32652 89
imp 32646 32653
imp 32654 89
= 7 32642
imp 32656 89
all 32657
imp 32658 89
+ 32647 5
= 1733 32660
imp 32661 89
all 32662
imp 32663 89
imp 32664 89
imp 32659 32665
imp 32666 89
imp 32667 104
imp 32655 32668
all 32669
= 169 32349
imp 32671 89
all 32672
imp 32673 89
+ 32354 17
= 2050 32675
imp 32676 89
all 32677
imp 32678 89
imp 32679 89
imp 32674 32680
imp 32681 89
imp 32362 104
imp 32682 32683
all 32684
all 32685
= 2528 462
imp 32687 89
all 32688
imp 32689 89
imp 32690 89
imp 460 32691
imp 32692 89
= 2528 617
imp 32694 89
all 32695
imp 32696 89
imp 32697 89
imp 616 32698
imp 32699 89
imp 32700 104
imp 32693 32701
all 32702
all 32703
all 32704
spec 630 798 3732
spec 32705 739 32706
spec 32686 519 32707
spec 32670 127 32708
spec 32640 1 32709
mp 32611 32710 3732
* 6 861
s 32712
= 169 32713
imp 32714 89
all 32715
imp 32716 89
* 1 32713
+ 32718 17
= 1098 32719
imp 32720 89
all 32721
imp 32722 89
imp 32723 89
imp 32717 32724
imp 32725 89
subst 32726 5 519 3732 3732
mp 32599 32711 32727
subst 32584 127 1 32728 3732
subst 32567 519 5 32568 32729
mp 32075 3732 32730
intro 32731
mp 32378 32551 32732
intro 32733
dne 32734
intro 32735
intro 32736
gen 32737
gen 32738
mp 32079 32376 32739
intro 32740
mp 32082 32292 32741
intro 32742
mp 32290 32291 32743
intro 32744
intro 32745
mp 32113 3732 3732
intro 32747
intro 32748
mp 32115 3732 32749
intro 32750
dne 32751
mp 32113 32746 32752
intro 32753
mp 32105 3732 3732
intro 32755
intro 32756
mp 32115 3732 32757
intro 32758
dne 32759
mp 32105 32754 32760
intro 32761
mp 32116 32762 3732
mp 32269 3732 32763
intro 32764
gen 32765
mp 32118 3732 32766
intro 32767
dne 32768
mp 32228 3732 32769
intro 32770
gen 32771
mp 32121 32187 32772
intro 32773
dne 32774
mp 32088 3732 32775
intro 32776
gen 32777
mp 32030 32047 32778
intro 32779
dne 32780
intro 32781
mp 832 3732 3732
intro 32783
intro 32784
mp 834 3732 32785
intro 32786
dne 32787
mp 832 32782 32788
intro 32789
mp 811 3732 3732
intro 32791
intro 32792
mp 834 3732 32793
intro 32794
dne 32795
mp 811 32790 32796
intro 32797
mp 835 32798 3732
mp 32013 3732 32799
intro 32800
gen 32801
mp 837 3732 32802
intro 32803
dne 32804
mp 31974 3732 32805
intro 32806
gen 32807
mp 840 3732 32808
intro 32809
dne 32810
intro 32811
gen 32812
mp 31798 31939 32813
gen 32814
gen 32815
gen 32816
gen 32817
gen 32818
mp 847 31780 32819
intro 32820
+ 222 5
+ 32822 1
= 32823 18
imp 32824 89
all 32825
imp 32826 89
+ 561 5
+ 32828 1
= 32829 135
imp 32830 89
all 32831
imp 32832 89
imp 32833 720
+ 563 5
+ 32835 1
= 32836 18
imp 32837 89
all 32838
imp 32839 89
= 1019 17
imp 32841 89
all 32842
imp 32843 89
imp 32840 32844
all 32845
spec 166 168 3732
spec 32846 5 32847
spec 32834 1 32848
= 32823 778
imp 32850 89
all 32851
imp 32852 89
+ 561 17
+ 32854 1
= 32855 721
imp 32856 89
all 32857
imp 32858 89
= 722 5
imp 32860 89
all 32861
imp 32862 89
= 32855 5
imp 32864 89
all 32865
imp 32866 89
imp 32863 32867
imp 32859 32868
+ 563 112
+ 32870 1
= 32871 17
imp 32872 89
all 32873
imp 32874 89
= 32871 5
imp 32876 89
all 32877
imp 32878 89
imp 108 32879
imp 32875 32880
all 32881
s 25
spec 125 169 3732
spec 32882 32883 32884
spec 32869 8 32885
= 169 32883
= 32822 1
imp 32888 32867
spec 110 169 3732
spec 32889 32883 32890
s 113
= 665 32892
spec 11 17 3732
spec 32893 1 32894
mp 32887 32891 32895
mp 32853 32886 32896
mp 783 32897 3732
mp 32827 32849 32898
intro 32899
gen 32900
gen 32901
gen 32902
mp 791 32821 32903
intro 32904
imp 204 89
spec 559 1 3732
spec 558 5 32907
mp 32906 32908 3732
mp 186 3732 32909
intro 32910
dne 32911
intro 32912
gen 32913
gen 32914
mp 777 32905 32915
intro 32916
imp 32311 89
all 32918
imp 748 89
all 32920
imp 32921 89
= 798 257
imp 32923 89
all 32924
imp 32925 89
imp 32926 89
imp 246 32927
imp 32928 89
imp 32929 89
all 32930
imp 32931 89
all 32932
spec 274 512 3732
spec 32933 364 32934
spec 32922 5 32935
= 169 32298
imp 32937 89
all 32938
imp 32939 89
+ 32303 17
= 690 32941
imp 32942 89
all 32943
imp 32944 89
imp 32945 89
imp 32940 32946
imp 32947 89
* 561 690
s 32949
= 7 32950
imp 32951 89
all 32952
imp 32953 89
* 1 32950
+ 32955 5
= 739 32956
imp 32957 89
all 32958
imp 32959 89
imp 32960 89
imp 32954 32961
imp 32962 89
= 169 384
imp 32964 89
all 32965
imp 32966 89
* 1 384
+ 32968 17
= 512 32969
imp 32970 89
all 32971
imp 32972 89
imp 32973 89
imp 32967 32974
imp 32975 89
= 7 384
imp 32977 89
all 32978
imp 32979 89
+ 32968 5
= 512 32981
imp 32982 89
all 32983
imp 32984 89
imp 32985 89
imp 32980 32986
imp 32987 89
= 169 32015
imp 32989 89
all 32990
imp 32991 89
+ 32020 17
= 519 32993
imp 32994 89
all 32995
imp 32996 89
imp 32997 89
imp 32992 32998
imp 32999 89
imp 32028 104
imp 33000 33001
* 563 519
s 33003
= 169 33004
imp 33005 89
all 33006
imp 33007 89
* 1 33004
+ 33009 17
= 690 33010
imp 33011 89
all 33012
imp 33013 89
imp 33014 89
imp 33008 33015
imp 33016 89
= 7 33004
imp 33018 89
all 33019
imp 33020 89
+ 33009 5
= 690 33022
imp 33023 89
all 33024
imp 33025 89
imp 33026 89
imp 33021 33027
imp 33028 89
imp 33029 104
imp 33017 33030
all 33031
= 169 30874
imp 33033 89
all 33034
imp 33035 89
+ 30879 17
= 739 33037
imp 33038 89
all 33039
imp 33040 89
imp 33041 89
imp 33036 33042
imp 33043 89
imp 30887 104
imp 33044 33045
all 33046
all 33047
= 798 462
imp 33049 89
all 33050
imp 33051 89
imp 33052 89
imp 460 33053
imp 33054 89
= 798 617
imp 33056 89
all 33057
imp 33058 89
imp 33059 89
imp 616 33060
imp 33061 89
imp 33062 104
imp 33055 33063
all 33064
all 33065
all 33066
spec 630 364 3732
spec 33067 127 33068
spec 33048 17 33069
spec 33032 1 33070
spec 33002 5 33071
= 665 127
imp 33073 89
all 33074
imp 33075 89
imp 32963 32028
imp 878 33077
imp 683 2775
all 33079
spec 33080 17 3732
spec 33078 1 33081
mp 33076 33082 3732
mp 32311 33083 3732
mp 32988 33072 33084
mp 32976 33085 3732
subst 32963 1 5 33086 3732
mp 32948 3732 33087
intro 33088
gen 33089
mp 32919 32936 33090
intro 33091
dne 33092
intro 33093
intro 33094
intro 33095
gen 33096
gen 33097
gen 33098
gen 33099
gen 33100
gen 33101
gen 33102
mp 773 32917 33103
intro 33104
= 32855 135
imp 33106 89
all 33107
imp 33108 89
= 722 32854
imp 33110 89
all 33111
imp 33112 89
s 28975
+ 33114 1
= 33115 32870
imp 33116 89
all 33117
imp 33118 89
= 33115 5
imp 33120 89
all 33121
imp 33122 89
imp 32879 33123
imp 33119 33124
s 1180
+ 33126 1
= 33127 17
imp 33128 89
all 33129
imp 33130 89
= 33127 5
imp 33132 89
all 33133
imp 33134 89
imp 108 33135
imp 33131 33136
all 33137
spec 125 778 3732
spec 33138 32822 33139
spec 33125 25 33140
= 778 32822
= 721 1
imp 33143 33123
spec 110 778 3732
spec 33144 32822 33145
= 1 32854
s 128
= 562 33148
spec 11 112 3732
spec 33149 5 33150
refl 32822
law 33152
subst 33147 32822 778 33151 33153
mp 33142 33146 33154
mp 33113 33141 33155
= 1019 127
imp 33157 89
all 33158
imp 33159 89
+ 127 5
= 32871 33161
imp 33162 89
all 33163
imp 33164 89
imp 121 33165
imp 33160 33166
= 1265 364
imp 33168 89
all 33169
imp 33170 89
+ 1264 17
+ 33172 1
= 33173 475
imp 33174 89
all 33175
imp 33176 89
imp 108 33177
imp 33171 33178
all 33179
= 1726 112
imp 33181 89
all 33182
imp 33183 89
+ 1725 17
+ 33185 1
= 33186 135
imp 33187 89
all 33188
imp 33189 89
imp 108 33190
imp 33184 33191
all 33192
all 33193
spec 144 222 3732
spec 33194 17 33195
spec 33180 5 33196
spec 33167 1 33197
mp 720 33198 3732
mp 108 33199 3732
mp 33109 33156 33200
intro 33201
intro 33202
gen 33203
gen 33204
gen 33205
gen 33206
mp 732 33105 33207
intro 33208
imp 363 322
imp 283 33210
all 33211
+ 31806 1
= 33213 5
imp 33214 89
all 33215
imp 33216 89
imp 33217 89
imp 33212 33218
imp 33219 89
imp 33220 89
imp 283 33221
imp 33222 89
imp 33223 89
all 33224
+ 512 112
+ 33226 1
= 33227 5
imp 33228 89
all 33229
imp 33230 89
imp 33231 89
imp 325 33232
imp 33233 89
imp 33234 89
imp 283 33235
imp 33236 89
imp 33237 89
all 33238
imp 33239 89
spec 335 113 3732
spec 33240 5 33241
* 563 5
s 33243
= 562 33244
imp 33245 89
all 33246
imp 33247 89
* 1 33244
+ 33249 127
= 17 33250
imp 33251 89
all 33252
imp 33253 89
imp 33254 89
imp 33248 33255
imp 33256 89
imp 22180 6224
all 33258
all 33259
imp 33260 89
imp 33257 33261
imp 33262 89
imp 33263 89
all 33264
imp 33265 89
imp 33266 89
all 33267
imp 33268 89
imp 699 650
imp 683 33270
all 33271
all 33272
imp 33273 89
all 33274
imp 21073 322
imp 283 33276
all 33277
imp 748 650
imp 22180 33279
all 33280
all 33281
imp 33282 89
all 33283
imp 33284 89
imp 19444 33285
imp 33278 33286
imp 283 33287
= 18783 5
imp 33289 89
all 33290
imp 33291 89
imp 807 650
imp 511 33293
all 33294
all 33295
imp 33296 89
all 33297
imp 33298 89
imp 33292 33299
imp 325 33300
imp 283 33301
all 33302
= 861 521
imp 33304 89
all 33305
imp 33306 89
imp 33307 89
imp 518 33308
imp 33309 89
imp 33310 650
imp 511 33311
all 33312
all 33313
imp 33314 89
all 33315
imp 33316 89
imp 26221 33317
imp 325 33318
imp 283 33319
all 33320
all 33321
spec 663 127 3732
spec 33322 112 33323
spec 33303 17 33324
spec 33288 1 33325
mp 283 33326 3732
mp 33212 33327 3732
= 11613 31806
imp 33329 89
all 33330
imp 33331 89
= 11682 33226
imp 33333 89
all 33334
imp 33335 89
imp 33231 19444
imp 33336 33337
= 18783 17
imp 33339 89
all 33340
imp 33341 89
imp 108 33292
imp 33342 33343
all 33344
spec 125 127 3732
spec 33345 33161 33346
spec 33338 1 33347
= 33161 33161
spec 33330 5 3732
refl 33161
law 33351
mp 33349 33350 33352
intro 33353
mp 33332 33348 33354
mp 33217 33355 3732
mp 19434 33328 33356
* 1264 5
s 33358
= 1019 33359
imp 33360 89
all 33361
imp 33362 89
* 1 33359
+ 33364 364
= 17 33365
imp 33366 89
all 33367
imp 33368 89
imp 33369 89
imp 33363 33370
imp 33371 89
imp 31978 808
all 33373
all 33374
imp 33375 89
imp 33372 33376
imp 33377 89
imp 33378 89
all 33379
imp 33380 89
imp 33381 89
all 33382
imp 33383 89
* 563 112
s 33385
= 562 33386
imp 33387 89
all 33388
imp 33389 89
* 1 33386
+ 33391 127
= 5 33392
imp 33393 89
all 33394
imp 33395 89
imp 33396 89
imp 33390 33397
imp 33398 89
= 127 2389
imp 33400 89
all 33401
imp 33402 89
imp 33403 89
imp 2387 33404
imp 33405 89
= 112 2389
imp 33407 89
all 33408
imp 33409 89
imp 33410 89
imp 2387 33411
imp 33412 89
imp 33406 33413
imp 22180 33414
all 33415
all 33416
imp 33417 89
imp 33399 33418
imp 33419 89
imp 33420 89
all 33421
imp 21073 416
imp 283 33423
all 33424
imp 21316 497
imp 283 33426
all 33427
* 1264 127
s 33429
= 169 33430
imp 33431 89
all 33432
imp 33433 89
* 1 33430
+ 33435 17
= 5 33436
imp 33437 89
all 33438
imp 33439 89
imp 33440 89
imp 33434 33441
imp 33442 89
= 364 521
imp 33444 89
all 33445
imp 33446 89
imp 33447 89
imp 518 33448
imp 33449 89
imp 33450 535
imp 31978 33451
all 33452
all 33453
imp 33454 89
imp 33443 33455
imp 33456 89
imp 33457 89
all 33458
imp 33459 89
imp 318 33460
imp 33428 33461
imp 493 33462
imp 318 368
imp 283 33464
all 33465
= 5 32969
imp 33467 89
all 33468
imp 33469 89
imp 33470 89
imp 32967 33471
imp 33472 89
= 512 692
imp 33474 89
all 33475
imp 33476 89
imp 33477 89
imp 689 33478
imp 33479 89
= 112 692
imp 33481 89
all 33482
imp 33483 89
imp 33484 89
imp 689 33485
imp 33486 89
imp 33480 33487
imp 511 33488
all 33489
all 33490
imp 33491 89
imp 33473 33492
imp 33493 89
imp 33494 89
all 33495
imp 33496 89
imp 363 33497
imp 33466 33498
imp 359 33499
all 33500
spec 551 1 3732
spec 550 5 33502
spec 33501 112 33503
spec 33463 17 33504
mp 279 33505 3732
mp 33425 33506 3732
= 33227 17
imp 33508 89
all 33509
imp 33510 89
= 113 33226
imp 33512 89
all 33513
imp 33514 89
= 128 11569
imp 33516 89
all 33517
imp 33518 89
+ 11569 1
= 33520 5
imp 33521 89
all 33522
imp 33523 89
imp 33524 635
imp 33519 33525
= 11613 17
imp 33527 89
all 33528
imp 33529 89
imp 108 19434
imp 33530 33531
all 33532
spec 125 17 3732
spec 33533 31806 33534
spec 33526 5 33535
+ 17 364
= 33537 31806
spec 33513 364 3732
+ 1 112
= 113 33540
spec 15 17 3732
spec 33541 364 33542
mp 33538 33539 33543
intro 33544
mp 33515 33536 33545
mp 33511 33546 3732
mp 117 33507 33547
* 1725 5
s 33549
= 1265 33550
imp 33551 89
all 33552
imp 33553 89
* 1 33550
+ 33555 512
= 17 33556
imp 33557 89
all 33558
imp 33559 89
imp 33560 89
imp 33554 33561
imp 33562 89
imp 32051 6372
all 33564
all 33565
imp 33566 89
imp 33563 33567
imp 33568 89
imp 33569 89
all 33570
imp 33571 89
imp 33572 89
all 33573
imp 33574 89
spec 33573 1 3732
imp 748 33413
imp 22180 33577
all 33578
all 33579
imp 33580 89
imp 33399 33581
imp 33582 89
spec 33379 17 3732
mp 33399 3732 3732
= 364 30808
imp 33586 89
all 33587
imp 33588 89
imp 33589 89
imp 30806 33590
imp 33591 89
= 127 30808
imp 33593 89
all 33594
imp 33595 89
imp 33596 89
imp 30806 33597
imp 33598 89
imp 33592 33599
imp 22237 33600
= 364 692
imp 33602 89
all 33603
imp 33604 89
imp 33605 89
imp 689 33606
imp 33607 89
imp 33480 33608
imp 32051 33609
all 33610
spec 33611 5 3732
spec 33601 1 33612
mp 22180 33613 3732
* 222 739
s 33615
= 7 33616
imp 33617 89
all 33618
imp 33619 89
* 1 33616
+ 33621 5
= 798 33622
imp 33623 89
all 33624
imp 33625 89
imp 33626 89
imp 33620 33627
imp 33628 89
imp 33629 33592
imp 22237 33630
imp 870 33480
imp 32051 33632
all 33633
spec 33634 5 3732
spec 33631 1 33635
mp 22180 33636 3732
mp 748 33637 3732
mp 33406 33614 33638
intro 33639
intro 33640
gen 33641
gen 33642
mp 33580 33585 33643
intro 33644
mp 33583 33584 33645
intro 33646
mp 33381 33576 33647
intro 33648
intro 33649
mp 33417 3732 3732
intro 33651
intro 33652
mp 33419 3732 33653
intro 33654
dne 33655
mp 33417 33650 33656
intro 33657
intro 33585
intro 33659
mp 33419 3732 33660
intro 33661
dne 33662
mp 33399 33658 33663
intro 33664
mp 33420 33665 3732
mp 33575 3732 33666
intro 33667
gen 33668
mp 33422 33548 33669
intro 33670
dne 33671
mp 33384 3732 33672
intro 33673
gen 33674
mp 33275 33357 33675
intro 33676
dne 33677
intro 33678
mp 33217 3732 3732
intro 33680
intro 33681
mp 33219 3732 33682
intro 33683
dne 33684
mp 33217 33679 33685
intro 33686
mp 33212 3732 3732
intro 33688
intro 33689
mp 33219 3732 33690
intro 33691
dne 33692
mp 33212 33687 33693
intro 33694
mp 33220 3732 3732
intro 33696
intro 33697
mp 33222 3732 33698
intro 33699
dne 33700
mp 33220 33695 33701
intro 33702
mp 283 3732 3732
intro 33704
intro 33705
mp 33222 3732 33706
intro 33707
dne 33708
mp 283 33703 33709
intro 33710
mp 33223 33711 3732
mp 33269 3732 33712
intro 33713
gen 33714
mp 33225 33242 33715
intro 33716
dne 33717
gen 33718
gen 33719
gen 33720
gen 33721
mp 716 33209 33722
intro 33723
imp 699 33413
imp 16730 33725
all 33726
all 33727
imp 33728 89
all 33729
imp 33730 89
imp 318 33731
all 33732
= 25 17
imp 33734 89
all 33735
imp 33736 89
spec 33732 5 3732
spec 92 5 3732
mp 33737 33738 33739
intro 33740
imp 16355 33725
all 33742
all 33743
imp 33744 89
all 33745
imp 33746 89
imp 423 33747
imp 33732 33748
all 33749
imp 31805 651
all 33751
all 33752
imp 33753 89
all 33754
imp 33755 89
imp 31914 33756
ind 33732
= 0 257
imp 33759 89
all 33760
imp 33761 89
imp 33762 89
imp 246 33763
imp 33764 89
imp 2396 33765
imp 31805 33766
all 33767
all 33768
spec 33754 0 3732
mp 33769 33770 31932
intro 33771
intro 33772
mp 33757 33758 33773
mp 318 3732 3732
imp 748 535
imp 31784 33776
all 33777
all 33778
imp 33779 89
all 33780
imp 33781 89
imp 30815 89
all 33783
spec 32033 5 32046
imp 807 33487
imp 31946 33786
all 33787
all 33788
imp 33789 89
all 33790
imp 33791 89
* 561 364
s 33793
= 169 33794
imp 33795 89
all 33796
imp 33797 89
* 1 33794
+ 33799 17
= 5 33800
imp 33801 89
all 33802
imp 33803 89
imp 33804 89
imp 33798 33805
imp 33806 89
imp 33608 33487
imp 683 33808
all 33809
all 33810
imp 33811 89
imp 33807 33812
imp 33813 89
imp 33814 89
all 33815
= 216 364
imp 33817 89
all 33818
imp 33819 89
= 59 512
imp 33821 89
all 33822
imp 33823 89
imp 21073 33824
imp 283 33825
all 33826
* 563 512
s 33828
= 169 33829
imp 33830 89
all 33831
imp 33832 89
* 1 33829
+ 33834 17
= 5 33835
imp 33836 89
all 33837
imp 33838 89
imp 33839 89
imp 33833 33840
imp 33841 89
= 512 741
imp 33843 89
all 33844
imp 33845 89
imp 33846 89
imp 738 33847
imp 33848 89
= 112 741
imp 33850 89
all 33851
imp 33852 89
imp 33853 89
imp 738 33854
imp 33855 89
imp 33849 33856
imp 22180 33857
all 33858
all 33859
imp 33860 89
imp 33842 33861
imp 33862 89
imp 33863 89
all 33864
imp 33865 89
imp 21073 33866
imp 33827 33867
imp 33820 33868
= 216 512
imp 33870 89
all 33871
imp 33872 89
= 59 519
imp 33874 89
all 33875
imp 33876 89
imp 318 33877
imp 283 33878
all 33879
= 5 32941
imp 33881 89
all 33882
imp 33883 89
imp 33884 89
imp 32940 33885
imp 33886 89
= 519 800
imp 33888 89
all 33889
imp 33890 89
imp 33891 89
imp 797 33892
imp 33893 89
= 112 800
imp 33895 89
all 33896
imp 33897 89
imp 33898 89
imp 797 33899
imp 33900 89
imp 33894 33901
imp 511 33902
all 33903
all 33904
imp 33905 89
imp 33887 33906
imp 33907 89
imp 33908 89
all 33909
imp 33910 89
imp 21316 33911
imp 33880 33912
imp 33873 33913
all 33914
= 690 521
imp 33916 89
all 33917
imp 33918 89
imp 33919 89
imp 518 33920
imp 33921 89
imp 33922 535
imp 511 33923
all 33924
all 33925
imp 33926 89
imp 507 33927
imp 33928 89
imp 33929 89
all 33930
imp 33931 89
imp 318 33932
imp 500 33933
imp 493 33934
all 33935
all 33936
spec 551 5 3732
spec 33937 112 33938
spec 33915 17 33939
spec 33869 1 33940
mp 359 33941 3732
= 8 519
imp 33943 89
all 33944
imp 33945 89
imp 33946 33824
imp 283 33947
spec 33948 1 3732
mp 283 33949 3732
= 25 364
imp 33951 89
all 33952
imp 33953 89
imp 19434 108
imp 33954 33955
spec 124 112 22170
spec 33956 364 33957
mp 363 33958 3732
mp 22924 33959 3732
mp 21316 33950 33960
intro 33961
intro 33962
gen 33963
mp 371 33942 33964
= 18783 127
imp 33966 89
all 33967
imp 33968 89
imp 26221 108
imp 32540 33970
spec 124 512 22170
spec 33971 112 33972
* 561 519
s 33974
= 7 33975
imp 33976 89
all 33977
imp 33978 89
* 1 33975
+ 33980 5
= 690 33981
imp 33982 89
all 33983
imp 33984 89
imp 33985 89
imp 33979 33986
imp 33987 89
= 8 690
imp 33989 89
all 33990
imp 33991 89
imp 33988 33992
= 8 739
imp 33994 89
all 33995
imp 33996 89
imp 748 33997
all 33998
= 8 798
imp 34000 89
all 34001
imp 34002 89
imp 32929 34003
all 34004
all 34005
spec 556 512 3732
spec 34006 364 34007
spec 33999 17 34008
spec 33993 1 34009
mp 30815 34010 3732
mp 33946 33973 34011
mp 33969 34012 3732
mp 363 33965 34013
imp 870 33856
imp 31985 34015
all 34016
all 34017
imp 34018 89
all 34019
imp 34020 89
spec 34019 1 3732
imp 20000 89
= 512 30880
imp 34024 89
all 34025
imp 34026 89
imp 34027 89
imp 30878 34028
imp 34029 89
= 127 30880
imp 34031 89
all 34032
imp 34033 89
imp 34034 89
imp 30878 34035
imp 34036 89
imp 34030 34037
imp 26232 34038
= 364 800
imp 34040 89
all 34041
imp 34042 89
imp 34043 89
imp 797 34044
imp 34045 89
imp 33894 34046
imp 31978 34047
all 34048
spec 34049 5 3732
spec 34039 1 34050
mp 683 34051 3732
* 222 798
s 34053
= 7 34054
imp 34055 89
all 34056
imp 34057 89
* 1 34054
+ 34059 5
= 861 34060
imp 34061 89
all 34062
imp 34063 89
imp 34064 89
imp 34058 34065
imp 34066 89
imp 34067 34030
imp 26232 34068
imp 1107 33894
imp 31978 34070
all 34071
spec 34072 5 3732
spec 34069 1 34073
mp 683 34074 3732
mp 807 34075 3732
mp 33608 34052 34076
intro 34077
= 25 512
imp 34079 89
all 34080
imp 34081 89
spec 32542 364 32543
spec 26756 364 26757
mp 31946 34084 3732
mp 34082 34083 34085
mp 34023 34086 3732
mp 683 34078 34087
mp 33487 3732 34088
intro 34089
= 127 29871
imp 34091 89
all 34092
imp 34093 89
imp 34094 89
imp 29870 34095
imp 34096 89
* 1264 739
s 34098
= 7 34099
imp 34100 89
all 34101
imp 34102 89
* 1 34099
+ 34104 5
= 798 34105
imp 34106 89
all 34107
imp 34108 89
imp 34109 89
imp 34103 34110
imp 34111 89
* 1725 690
s 34113
= 7 34114
imp 34115 89
all 34116
imp 34117 89
* 1 34114
+ 34119 5
= 127 34120
imp 34121 89
all 34122
imp 34123 89
imp 34124 89
imp 34118 34125
imp 34126 89
= 562 34099
imp 34128 89
all 34129
imp 34130 89
+ 34104 127
= 798 34132
imp 34133 89
all 34134
imp 34135 89
imp 34136 89
imp 34131 34137
imp 34138 89
* 1725 798
s 34140
= 1019 34141
imp 34142 89
all 34143
imp 34144 89
* 1 34141
+ 34146 364
= 861 34147
imp 34148 89
all 34149
imp 34150 89
imp 34151 89
imp 34145 34152
imp 34153 89
= 7 34141
imp 34155 89
all 34156
imp 34157 89
+ 34146 5
= 861 34159
imp 34160 89
all 34161
imp 34162 89
imp 34163 89
imp 34158 34164
imp 34165 89
imp 34166 17696
imp 34154 34167
* 2962 861
s 34169
= 169 34170
imp 34171 89
all 34172
imp 34173 89
* 1 34170
+ 34175 17
= 1098 34176
imp 34177 89
all 34178
imp 34179 89
imp 34180 89
imp 34174 34181
imp 34182 89
= 7 34170
imp 34184 89
all 34185
imp 34186 89
+ 34175 5
= 1098 34188
imp 34189 89
all 34190
imp 34191 89
imp 34192 89
imp 34187 34193
imp 34194 89
imp 34195 104
imp 34183 34196
all 34197
* 222 1098
s 34199
= 169 34200
imp 34201 89
all 34202
imp 34203 89
* 1 34200
+ 34205 17
= 1733 34206
imp 34207 89
all 34208
imp 34209 89
imp 34210 89
imp 34204 34211
imp 34212 89
= 7 34200
imp 34214 89
all 34215
imp 34216 89
+ 34205 5
= 1733 34218
imp 34219 89
all 34220
imp 34221 89
imp 34222 89
imp 34217 34223
imp 34224 89
imp 34225 104
imp 34213 34226
all 34227
all 34228
= 2050 462
imp 34230 89
all 34231
imp 34232 89
imp 34233 89
imp 460 34234
imp 34235 89
= 2050 617
imp 34237 89
all 34238
imp 34239 89
imp 34240 89
imp 616 34241
imp 34242 89
imp 34243 104
imp 34236 34244
all 34245
all 34246
all 34247
spec 630 739 3732
spec 34248 690 34249
spec 34229 364 34250
spec 34198 112 34251
spec 34168 1 34252
mp 34139 34253 3732
mp 34112 34254 3732
subst 34127 112 1 34255 3732
intro 34256
* 6 798
s 34258
= 169 34259
imp 34260 89
all 34261
imp 34262 89
* 1 34259
+ 34264 17
= 861 34265
imp 34266 89
all 34267
imp 34268 89
imp 34269 89
imp 34263 34270
imp 34271 89
= 1 512
refl 364
law 34274
subst 34273 364 5 20079 34275
subst 34272 5 364 34276 3732
mp 34112 34257 34277
subst 34097 364 5 20079 34278
mp 33487 3732 34279
intro 34280
mp 34023 34090 34281
intro 34282
dne 34283
intro 34284
intro 34285
gen 34286
gen 34287
mp 33789 34022 34288
intro 34289
intro 34290
mp 33811 3732 3732
intro 34292
intro 34293
mp 33813 3732 34294
intro 34295
dne 34296
mp 33811 34291 34297
intro 34298
mp 33807 3732 3732
intro 34300
intro 34301
mp 33813 3732 34302
intro 34303
dne 34304
mp 33807 34299 34305
intro 34306
mp 33814 34307 3732
mp 34021 3732 34308
intro 34309
gen 34310
mp 33816 34014 34311
intro 34312
dne 34313
mp 33792 3732 34314
intro 34315
gen 34316
mp 33784 33785 34317
intro 34318
dne 34319
mp 33782 3732 34320
intro 34321
gen 34322
mp 33730 33775 34323
intro 34324
dne 34325
intro 34326
spec 22169 17 22171
mp 102 34328 22173
mp 423 34329 3732
mp 318 34327 34330
intro 34331
intro 34332
gen 34333
mp 33750 33774 34334
mp 33733 33741 34335
intro 34336
intro 34337
intro 34338
gen 34339
gen 34340
gen 34341
gen 34342
mp 664 33724 34343
intro 34344
+ 470 5
= 34346 364
imp 34347 89
all 34348
imp 34349 89
imp 34350 89
imp 616 34351
imp 34352 89
+ 470 17
= 34354 364
imp 34355 89
all 34356
imp 34357 89
imp 34358 89
imp 460 34359
imp 34360 89
= 665 33794
imp 34362 89
all 34363
imp 34364 89
* 33794 1
+ 34366 112
= 34367 512
imp 34368 89
all 34369
imp 34370 89
imp 34371 89
imp 34365 34372
imp 34373 89
= 7 33794
imp 34375 89
all 34376
imp 34377 89
+ 34366 5
= 34379 512
imp 34380 89
all 34381
imp 34382 89
imp 34383 89
imp 34378 34384
imp 34385 89
imp 34386 17307
imp 34374 34387
* 33829 1
+ 34389 17
= 34390 519
imp 34391 89
all 34392
imp 34393 89
imp 34394 89
imp 33833 34395
imp 34396 89
= 7 33829
imp 34398 89
all 34399
imp 34400 89
+ 34389 5
= 34402 519
imp 34403 89
all 34404
imp 34405 89
imp 34406 89
imp 34401 34407
imp 34408 89
imp 34409 104
imp 34397 34410
all 34411
= 587 690
imp 34413 89
all 34414
imp 34415 89
imp 34416 89
imp 586 34417
imp 34418 89
= 228 690
imp 34420 89
all 34421
imp 34422 89
imp 34423 89
imp 226 34424
imp 34425 89
imp 34426 104
imp 34419 34427
all 34428
all 34429
spec 606 127 3732
spec 34430 241 34431
spec 34412 5 34432
spec 34388 1 34433
+ 33799 5
= 512 34435
imp 34436 89
all 34437
imp 34438 89
imp 34439 89
imp 34378 34440
imp 34441 89
imp 34442 34386
* 514 1
+ 34444 5
= 34445 519
imp 34446 89
all 34447
imp 34448 89
imp 34449 89
imp 518 34450
imp 34451 89
imp 528 34452
all 34453
= 248 690
imp 34455 89
all 34456
imp 34457 89
imp 34458 89
imp 246 34459
imp 34460 89
imp 31843 34461
all 34462
all 34463
spec 611 127 3732
spec 34464 112 34465
spec 34454 17 34466
spec 34443 5 34467
mp 469 34468 3732
mp 34361 34434 34469
spec 34443 1 34467
mp 624 34471 3732
mp 34353 34470 34472
intro 34473
intro 34474
gen 34475
gen 34476
gen 34477
gen 34478
gen 34479
mp 631 34345 34480
intro 34481
mp 246 3732 3732
intro 34483
intro 34484
mp 263 3732 34485
intro 34486
dne 34487
mp 246 3732 34488
mp 261 3732 3732
intro 34490
intro 34491
mp 263 3732 34492
intro 34493
dne 34494
spec 34356 1 3732
* 428 5
+ 34497 17
= 34498 1
= 1 364
refl 127
law 34501
subst 34500 127 257 3732 34502
= 34498 42
= 470 461
spec 66 242 3732
spec 34505 1 34506
refl 248
law 34508
subst 34504 247 256 34507 34509
subst 34499 257 127 34503 34510
mp 249 34496 34511
intro 34512
mp 34358 3732 34513
intro 34514
gen 34515
mp 260 34495 34516
intro 34517
dne 34518
mp 252 34489 34519
intro 34520
intro 34521
gen 34522
gen 34523
gen 34524
gen 34525
mp 612 34482 34526
intro 34527
imp 573 89
all 34529
+ 568 17
= 569 34531
= 29434 33540
= 127 112
imp 34533 34534
= 11614 13
imp 34536 20638
all 34537
spec 46 112 3732
spec 34538 17 34539
spec 34535 568 34540
* 563 17
+ 34542 127
= 34543 1
* 563 1
+ 34545 112
+ 34542 112
= 34546 34547
+ 33243 112
= 34549 512
+ 34545 127
= 34551 512
imp 34552 204
imp 34550 34553
imp 15339 34554
= 1019 1725
imp 34556 89
all 34557
imp 34558 89
+ 33358 127
= 34560 519
* 1264 1
+ 34562 364
= 34563 519
imp 34564 204
imp 34561 34565
imp 34559 34566
all 34567
= 1265 2962
imp 34569 89
all 34570
imp 34571 89
+ 33549 364
= 34573 690
* 1725 1
+ 34575 17
= 34576 690
imp 34577 204
imp 34574 34578
imp 34572 34579
all 34580
all 34581
* 2962 5
+ 34583 112
= 34584 739
* 2962 1
+ 34586 17
= 34587 739
imp 34588 204
imp 34585 34589
imp 6835 34590
all 34591
all 34592
all 34593
= 569 798
= 572 798
imp 34596 204
imp 34595 34597
imp 567 34598
all 34599
all 34600
all 34601
all 34602
spec 581 364 3732
spec 34603 127 34604
spec 34594 17 34605
spec 34582 112 34606
spec 34568 1 34607
spec 34555 5 34608
mp 16442 34609 3732
mp 573 34610 3732
mp 570 34611 3732
mp 108 26751 34612
= 1019 1264
imp 34614 89
all 34615
imp 34616 89
= 34543 512
= 34546 512
imp 34619 318
imp 34618 34620
imp 34617 34621
= 1265 1725
imp 34623 89
all 34624
imp 34625 89
+ 33358 364
= 34627 519
+ 34562 127
= 34629 519
imp 34630 204
imp 34628 34631
imp 34626 34632
all 34633
= 1726 2962
imp 34635 89
all 34636
imp 34637 89
+ 33549 512
= 34639 690
imp 34640 34578
imp 34638 34641
all 34642
all 34643
spec 34594 112 34605
spec 34644 17 34645
spec 34634 5 34646
spec 34622 1 34647
mp 567 34648 3732
mp 570 34649 3732
mp 573 34650 3732
mp 204 34613 34651
subst 17769 5 1 34652 17771
subst 17308 1 5 34653 17328
refl 34531
law 34655
subst 34548 5 1 34654 34656
= 1 34549
refl 572
law 34659
subst 34658 572 364 3732 34660
subst 26796 572 34531 34657 34661
subst 34544 364 34531 34662 3732
mp 34532 34541 34663
mp 17630 3732 34664
intro 34665
gen 34666
mp 34530 3732 34667
intro 34668
dne 34669
mp 37 3732 34670
intro 34671
gen 34672
mp 590 3732 34673
intro 34674
dne 34675
intro 34676
mp 598 3732 3732
intro 34678
intro 34679
mp 600 3732 34680
intro 34681
dne 34682
mp 598 34677 34683
intro 34684
mp 226 3732 3732
intro 34686
intro 34687
mp 600 3732 34688
intro 34689
dne 34690
mp 226 34685 34691
intro 34692
mp 601 34693 3732
intro 34694
mp 591 3732 3732
intro 34696
intro 34697
mp 593 3732 34698
intro 34699
dne 34700
mp 591 34695 34701
intro 34702
mp 586 3732 3732
intro 34704
intro 34705
mp 593 3732 34706
intro 34707
dne 34708
mp 586 34703 34709
intro 34710
mp 594 34711 3732
intro 34712
intro 34713
gen 34714
gen 34715
gen 34716
gen 34717
mp 607 34528 34718
intro 34719
s 34543
+ 34721 1
= 34722 34543
imp 34723 89
all 34724
imp 34725 89
spec 181 569 3732
+ 34549 1
= 34728 34543
imp 34729 89
all 34730
imp 34731 89
= 34722 34549
imp 34733 89
all 34734
imp 34735 89
* 1264 112
+ 34737 364
s 34738
+ 34739 1
* 1264 17
+ 34741 127
= 34740 34742
imp 34743 89
all 34744
imp 34745 89
+ 34742 1
= 34747 5
imp 34748 89
all 34749
imp 34750 89
= 34740 5
imp 34752 89
all 34753
imp 34754 89
imp 34751 34755
imp 34746 34756
* 1725 127
+ 34758 512
s 34759
+ 34760 1
= 34761 17
imp 34762 89
all 34763
imp 34764 89
= 34761 5
imp 34766 89
all 34767
imp 34768 89
imp 108 34769
imp 34765 34770
all 34771
s 569
spec 125 34773 3732
spec 34772 572 34774
spec 34757 569 34775
+ 34542 563
+ 34777 1
= 34778 34549
imp 34779 89
all 34780
imp 34781 89
= 34722 34777
imp 34783 89
all 34784
imp 34785 89
+ 34737 1264
= 34740 34787
imp 34788 89
all 34789
imp 34790 89
+ 34787 1
= 34792 5
imp 34793 89
all 34794
imp 34795 89
imp 34796 34755
imp 34791 34797
+ 568 561
spec 34772 34799 34774
spec 34798 572 34800
+ 34542 561
+ 34802 1
= 34803 34777
imp 34804 89
all 34805
imp 34806 89
= 34722 34802
imp 34808 89
all 34809
imp 34810 89
+ 34737 563
= 34740 34812
imp 34813 89
all 34814
imp 34815 89
+ 34812 1
= 34817 5
imp 34818 89
all 34819
imp 34820 89
imp 34821 34755
imp 34816 34822
+ 568 222
spec 34772 34824 34774
spec 34823 34799 34825
= 34773 34824
= 34721 1
imp 34828 34755
spec 110 34773 3732
spec 34829 34824 34830
= 1 34802
addS 568 112
law 34833
refl 34824
law 34835
subst 34832 34824 34773 34834 34836
mp 34827 34831 34837
mp 34811 34826 34838
+ 34542 1
= 34840 34542
imp 34841 89
all 34842
imp 34843 89
+ 34737 1
= 34845 34737
imp 34846 89
all 34847
imp 34848 89
+ 34737 5
= 34817 34850
imp 34851 89
all 34852
imp 34853 89
imp 17902 34854
imp 34849 34855
+ 34758 1
= 34857 34758
imp 34858 89
all 34859
imp 34860 89
+ 34758 17
+ 34862 1
+ 34758 5
= 34863 34864
imp 34865 89
all 34866
imp 34867 89
imp 108 34868
imp 34861 34869
all 34870
* 2962 364
+ 34872 1
= 34873 112
imp 34874 89
all 34875
imp 34876 89
+ 34872 17
+ 34878 1
= 34879 135
imp 34880 89
all 34881
imp 34882 89
imp 108 34883
imp 34877 34884
all 34885
all 34886
spec 144 568 3732
spec 34887 568 34888
spec 34871 222 34889
spec 34856 561 34890
spec 92 568 3732
mp 34844 34891 34892
mp 567 34893 3732
mp 34807 34839 34894
mp 34786 34801 34895
+ 33243 1
= 34897 34549
imp 34898 89
all 34899
imp 34900 89
= 34778 33243
imp 34902 89
all 34903
imp 34904 89
= 34792 34741
imp 34906 89
all 34907
imp 34908 89
+ 34741 1
= 34910 5
imp 34911 89
all 34912
imp 34913 89
imp 34914 34796
imp 34909 34915
+ 34758 1725
+ 34917 1
= 34918 17
imp 34919 89
all 34920
imp 34921 89
= 34918 5
imp 34923 89
all 34924
imp 34925 89
imp 108 34926
imp 34922 34927
all 34928
spec 125 34799 3732
spec 34929 571 34930
spec 34916 572 34931
* 563 168
+ 34933 1
= 34934 33243
imp 34935 89
all 34936
imp 34937 89
= 34778 34933
imp 34939 89
all 34940
imp 34941 89
* 1264 222
= 34792 34943
imp 34944 89
all 34945
imp 34946 89
+ 34943 1
= 34948 5
imp 34949 89
all 34950
imp 34951 89
imp 34952 34796
imp 34947 34953
* 561 6
spec 34929 34955 34930
spec 34954 571 34956
= 34799 34955
= 34777 1
imp 34959 34796
spec 110 34799 3732
spec 34960 34955 34961
= 1 34933
mulS 561 5
law 34964
refl 34955
law 34966
subst 34963 34955 34799 34965 34967
mp 34958 34962 34968
mp 34942 34957 34969
= 34948 33358
imp 34971 89
all 34972
imp 34973 89
imp 15723 34974
imp 8392 34975
* 1725 17
+ 34977 1
= 34978 33549
imp 34979 89
all 34980
imp 34981 89
imp 108 34982
imp 11751 34983
all 34984
* 2962 17
+ 34986 1
= 34987 148
imp 34988 89
all 34989
imp 34990 89
imp 108 34991
imp 11766 34992
all 34993
all 34994
spec 157 561 3732
spec 34995 561 34996
spec 34985 6 34997
spec 34976 1 34998
mp 8276 34999 11782
mp 186 35000 3732
mp 34938 34970 35001
mp 34905 34932 35002
= 572 572
spec 34899 17 3732
mp 35004 35005 34660
intro 35006
mp 34901 35003 35007
mp 34782 34896 35008
mp 34736 34776 35009
= 572 569
= 34549 1
imp 35012 34751
spec 110 572 3732
spec 35013 569 35014
= 1 34543
refl 569
law 35017
subst 35016 569 364 3732 35018
subst 35012 364 569 35019 3732
mp 35011 35015 35020
mp 34732 35010 35021
mp 34726 34727 35022
intro 35023
mp 186 35024 32909
intro 35025
dne 35026
intro 35027
intro 35028
intro 35029
gen 35030
gen 35031
gen 35032
gen 35033
gen 35034
gen 35035
mp 582 34720 35036
intro 35037
imp 17308 89
spec 210 1 3732
spec 209 5 35040
imp 326 318
spec 206 5 3732
spec 35042 1 35043
mp 200 35044 3732
mp 204 35041 35045
imp 17307 121
spec 110 5 3732
spec 35047 1 35048
subst 17308 1 5 3732 17328
mp 104 35049 35050
mp 108 3732 35051
intro 35052
mp 35039 35046 35053
intro 35054
gen 35055
gen 35056
mp 560 35038 35057
intro 35058
+ 5 256
= 35060 127
spec 33952 256 3732
* 5 428
+ 17 35063
= 35064 1
= 25 42
spec 15 5 3732
spec 35066 256 35067
subst 35065 257 127 34503 35068
mp 35061 35062 35069
intro 35070
mp 33954 3732 35071
intro 35072
gen 35073
mp 260 34495 35074
intro 35075
dne 35076
intro 35077
gen 35078
gen 35079
gen 35080
gen 35081
mp 557 35059 35082
intro 35083
* 6 364
s 35085
* 35086 1
* 33794 17
s 35088
= 35087 35089
imp 35090 89
all 35091
imp 35092 89
imp 14838 35093
all 35094
imp 35095 89
all 35096
imp 204 368
imp 283 35098
all 35099
* 6 512
s 35101
* 35102 1
* 30802 17
s 35104
= 35103 35105
imp 35106 89
all 35107
imp 35108 89
imp 423 35109
all 35110
imp 35111 89
all 35112
imp 35113 89
imp 35100 35114
imp 359 35115
spec 442 17 3732
spec 35116 5 35117
mp 493 35118 3732
mp 500 35119 3732
+ 33799 112
= 5 35121
imp 35122 89
all 35123
imp 35124 89
imp 35125 89
imp 34365 35126
imp 35127 89
imp 699 33487
imp 683 35129
all 35130
all 35131
imp 35132 89
imp 35128 35133
imp 35134 89
imp 35135 89
all 35136
imp 35137 89
s 34497
* 427 364
+ 35140 17
* 35139 35141
+ 364 35142
= 35143 462
imp 35144 89
all 35145
imp 35146 89
imp 35147 89
imp 460 35148
imp 35149 89
* 33829 112
s 35151
* 33828 519
+ 35153 127
* 35152 35154
+ 519 35155
= 35156 521
imp 35157 89
all 35158
imp 35159 89
imp 35160 89
imp 518 35161
imp 35162 89
imp 528 35163
imp 511 35164
all 35165
all 35166
imp 35167 89
imp 35150 35168
imp 35169 89
s 247
* 241 127
+ 35172 5
* 35171 35173
+ 127 35174
spec 35136 35175 3732
= 25 427
imp 35177 89
all 35178
imp 35179 89
imp 121 26755
spec 175 5 3732
spec 35181 241 35182
= 128 427
imp 35184 89
all 35185
imp 35186 89
= 25 127
imp 35188 89
all 35189
imp 35190 89
= 113 364
imp 35192 89
all 35193
imp 35194 89
imp 19434 121
imp 35195 35196
= 128 17
imp 35198 89
all 35199
imp 35200 89
imp 108 635
imp 35201 35202
all 35203
spec 125 5 3732
spec 35204 112 35205
spec 35197 241 35206
mp 35191 35207 3732
+ 27261 1
= 35209 427
imp 35210 89
all 35211
imp 35212 89
= 128 27261
imp 35214 89
all 35215
imp 35216 89
= 11613 27264
imp 35218 89
all 35219
imp 35220 89
+ 27264 1
= 35222 5
imp 35223 89
all 35224
imp 35225 89
imp 35226 19434
imp 35221 35227
spec 19447 29048 19448
spec 35228 241 35229
= 112 29048
imp 17696 19434
spec 110 112 3732
spec 35232 29048 35233
= 1 27261
refl 29048
law 35236
subst 35235 29048 112 29059 35237
mp 35231 35234 35238
mp 35217 35230 35239
= 128 127
imp 35241 89
all 35242
imp 35243 89
= 216 222
imp 35245 89
all 35246
imp 35247 89
= 216 561
imp 35249 89
all 35250
imp 35251 89
= 35222 568
imp 35253 89
all 35254
imp 35255 89
imp 19434 35256
imp 35252 35257
= 216 563
imp 35259 89
all 35260
imp 35261 89
* 51 17
+ 35263 1
= 35264 33243
imp 35265 89
all 35266
imp 35267 89
imp 108 35268
imp 35262 35269
all 35270
= 35264 148
imp 35272 89
all 35273
imp 35274 89
imp 108 35275
imp 493 35276
all 35277
all 35278
spec 157 51 3732
spec 35279 168 35280
spec 35271 112 35281
spec 35258 112 35282
spec 220 17 3732
mp 35248 35283 35284
spec 92 112 3732
mp 35244 35285 35286
mp 35213 35240 35287
mp 35187 35208 35288
mp 35180 35183 35289
mp 460 3732 35290
* 1 35173
+ 35292 127
* 35293 242
+ 35294 5
= 35175 35295
spec 35145 35293 3732
s 470
* 35298 35141
+ 364 35299
* 1 35141
+ 35301 364
* 35302 428
+ 35303 17
= 35300 35304
s 34366
* 33793 512
+ 35307 5
* 35306 35308
+ 512 35309
* 1 35308
+ 35311 512
* 35312 33794
+ 35313 5
= 35310 35314
all 35315
s 34389
* 33828 17
+ 35318 5
* 35317 35319
+ 17 35320
* 1 35319
+ 35322 17
* 35323 33829
+ 35324 5
= 35321 35325
all 35326
all 35327
spec 455 241 3732
spec 35328 127 35329
spec 35316 5 35330
spec 35305 1 35331
mp 35296 35297 35332
intro 35333
mp 35147 35291 35334
intro 35335
mp 35150 3732 35336
= 34444 35155
imp 35338 89
all 35339
imp 35340 89
* 32298 1
= 35342 5
imp 35343 89
all 35344
imp 35345 89
= 27463 32941
imp 35347 89
all 35348
imp 35349 89
imp 35350 89
imp 32940 35351
imp 35352 89
imp 35346 35353
imp 32948 35354
+ 35307 112
* 35089 35356
= 169 32950
imp 35358 89
all 35359
imp 35360 89
+ 32955 17
= 739 35362
imp 35363 89
all 35364
imp 35365 89
imp 35366 89
imp 35361 35367
imp 35368 89
* 32950 1
= 35370 5
imp 35371 89
all 35372
imp 35373 89
= 32473 35362
imp 35375 89
all 35376
imp 35377 89
imp 35378 89
imp 35361 35379
imp 35380 89
imp 35374 35381
imp 35369 35382
all 35383
= 169 33616
imp 35385 89
all 35386
imp 35387 89
+ 33621 17
= 798 35389
imp 35390 89
all 35391
imp 35392 89
imp 35393 89
imp 35388 35394
imp 35395 89
* 33616 1
= 35397 5
imp 35398 89
all 35399
imp 35400 89
= 32480 35389
imp 35402 89
all 35403
imp 35404 89
imp 35405 89
imp 35388 35406
imp 35407 89
imp 35401 35408
imp 35396 35409
all 35410
all 35411
= 861 462
imp 35413 89
all 35414
imp 35415 89
imp 35416 89
imp 460 35417
imp 35418 89
= 31090 462
imp 35420 89
all 35421
imp 35422 89
imp 35423 89
imp 460 35424
imp 35425 89
imp 474 35426
imp 35419 35427
all 35428
all 35429
all 35430
spec 488 512 3732
spec 35431 364 35432
spec 35412 5 35433
spec 35384 1 35434
spec 35355 35357 35435
mp 528 35436 3732
= 34444 35152
imp 35438 89
all 35439
imp 35440 89
* 1264 519
s 35442
* 35443 127
s 35444
= 35342 35445
imp 35446 89
all 35447
imp 35448 89
* 35445 5
= 35342 35450
imp 35451 89
all 35452
imp 35453 89
imp 35449 35454
= 35370 17
imp 35456 89
all 35457
imp 35458 89
= 35370 69
imp 35460 89
all 35461
imp 35462 89
imp 35459 35463
all 35464
spec 303 35086 3732
spec 35465 35089 35466
spec 35455 35356 35467
* 6 519
s 35469
* 35470 1
= 35471 35445
imp 35472 89
all 35473
imp 35474 89
imp 1667 35475
spec 35476 5 3732
mp 511 35477 3732
mp 35441 35468 35478
mp 35341 35437 35479
intro 35480
intro 35481
gen 35482
gen 35483
mp 35167 35337 35484
intro 35485
mp 35170 35176 35486
intro 35487
mp 35138 3732 35488
intro 35489
gen 35490
mp 35097 35120 35491
intro 35492
dne 35493
intro 35494
intro 35495
intro 35496
gen 35497
gen 35498
gen 35499
gen 35500
mp 552 35084 35501
intro 35502
mp 460 3732 3732
intro 35504
intro 35505
mp 468 3732 35506
intro 35507
dne 35508
mp 460 3732 35509
mp 466 3732 3732
intro 35511
intro 35512
mp 468 3732 35513
intro 35514
dne 35515
= 812 35121
imp 35517 89
all 35518
imp 35519 89
= 34366 17
imp 35521 89
all 35522
+ 519 112
+ 33834 127
= 35524 35525
imp 35526 89
all 35527
imp 35528 89
* 8 33794
+ 35530 112
= 812 35531
spec 35527 8 3732
* 18 33829
+ 35534 127
= 33540 35535
* 5 33794
+ 35537 112
= 1 519
refl 512
law 35540
subst 35539 512 35538 3732 35541
* 17 33829
+ 35543 127
+ 35544 1
= 35545 35535
* 33829 5
= 1 35547
refl 34366
law 35549
subst 35548 34366 17 3732 35550
subst 20123 17 34366 35551 20125
+ 35544 35547
= 35553 1
* 127 364
* 1 35555
* 5 35555
* 5 364
+ 35558 112
+ 35557 35559
+ 5 35560
+ 27526 35561
+ 35556 35562
+ 1 35563
= 1 35535
= 35535 1
+ 35557 35558
+ 5 35567
+ 27526 35568
+ 35556 35569
+ 1 35570
+ 35571 112
* 364 512
* 5 35573
* 5 512
* 17 35573
* 17 512
+ 35576 35577
+ 17 35578
+ 35575 35579
+ 35574 35580
+ 5 35581
+ 35582 127
= 35583 1
+ 35570 112
+ 1 35585
+ 35581 127
+ 5 35587
= 35588 8
= 35587 1
+ 35569 112
+ 35556 35591
+ 35580 127
+ 35574 35593
+ 35574 1
= 35594 35595
= 35593 1
+ 35568 112
+ 27526 35598
+ 35579 127
+ 35575 35600
+ 35575 1
= 35601 35602
= 35600 1
+ 35567 112
+ 5 35605
+ 35578 127
+ 17 35607
= 35608 25
+ 35578 1
+ 35577 1
+ 35576 35611
= 35610 35612
* 512 519
* 112 35614
+ 35615 5
+ 35616 1
+ 35615 8
= 35617 35618
all 35619
spec 23 35557 3732
spec 35620 35558 35621
spec 35613 112 35622
refl 35606
law 35624
subst 35609 35605 35560 35623 35625
+ 35579 1
+ 17 35610
= 35627 35628
+ 112 8
= 159 35630
all 35631
spec 23 5 3732
spec 35632 35567 35633
spec 35629 112 35634
subst 35604 35606 35561 35626 35635
refl 35599
law 35637
subst 35603 35598 35561 35636 35638
+ 35580 1
+ 35575 35627
= 35640 35641
* 17 519
+ 35643 5
+ 35644 1
+ 35643 8
= 35645 35646
all 35647
spec 23 27526 3732
spec 35648 35568 35649
spec 35642 112 35650
subst 35597 35599 35562 35639 35651
refl 35592
law 35653
subst 35596 35591 35562 35652 35654
+ 35581 1
+ 35574 35640
= 35656 35657
* 17 35614
+ 35659 5
+ 35660 1
+ 35659 8
= 35661 35662
all 35663
spec 23 35556 3732
spec 35664 35569 35665
spec 35658 112 35666
subst 35590 35592 35563 35655 35667
refl 35586
law 35669
subst 35589 35585 35563 35668 35670
+ 35582 1
+ 5 35656
= 35672 35673
spec 23 1 3732
spec 22 35570 35675
spec 35674 112 35676
subst 35584 35586 35564 35671 35677
= 35535 29434
= 35534 1
+ 35555 364
+ 51 35681
* 13 35682
+ 5 17
+ 35573 512
+ 51 35685
* 35684 35686
= 35687 1
+ 35556 27526
+ 1 35689
+ 35690 35568
+ 35574 35575
+ 5 35692
+ 35693 35579
= 35694 1
+ 35689 35568
+ 1 35696
+ 35692 35579
+ 5 35698
= 35699 8
+ 35692 1
+ 35574 35602
= 35701 35702
spec 35664 27526 35665
spec 35703 35568 35704
refl 35697
law 35706
subst 35700 35696 35570 35705 35707
+ 35693 1
+ 5 35701
= 35709 35710
spec 22 35689 35675
spec 35711 35568 35712
subst 35695 35697 35571 35708 35713
* 1 35682
* 5 35682
+ 35715 35716
* 5 35686
* 17 35686
+ 35718 35719
= 35720 1
+ 35690 35716
+ 35693 35719
= 35723 35709
= 35719 1
* 5 51
* 5 35681
+ 35726 35727
* 17 51
* 17 35685
+ 35729 35730
= 35731 1
+ 5 35727
+ 17 35730
= 35734 25
+ 35573 1
* 17 35736
+ 35576 70
= 35737 35738
* 112 8
+ 148 292
= 35740 35741
all 35742
spec 74 5 3732
spec 35743 35555 35744
spec 35739 364 35745
refl 35733
law 35747
subst 35735 35727 35567 35746 35748
+ 1 35730
= 35731 35750
spec 53 5 3732
refl 35728
law 35753
subst 35751 35726 5 35752 35754
subst 35732 35733 35568 35749 35755
* 17 216
+ 35729 70
= 35757 35758
spec 35743 51 35744
spec 35759 35681 35760
subst 35725 35728 35568 35756 35761
refl 35722
law 35763
subst 35724 35716 35568 35762 35764
+ 1 35719
= 35720 35766
= 35718 1
* 1 35681
+ 52 35769
* 5 35685
+ 35726 35771
= 35772 1
+ 1 35769
+ 5 35771
= 35775 8
* 5 35736
+ 35574 59
= 35777 35778
spec 74 1 3732
spec 73 35555 35780
spec 35779 364 35781
refl 35774
law 35783
subst 35776 35769 35689 35782 35784
+ 1 35771
= 35772 35786
spec 53 1 3732
refl 35770
law 35789
subst 35787 52 1 35788 35790
subst 35773 35774 35690 35785 35791
* 5 216
+ 35726 59
= 35793 35794
spec 73 51 35780
spec 35795 35681 35796
subst 35768 35770 35690 35792 35797
refl 35717
law 35799
subst 35767 35715 35690 35798 35800
subst 35721 35722 35691 35765 35801
* 35684 1
+ 59 70
= 35803 35804
spec 80 1 3732
spec 79 5 35806
spec 35805 35682 35807
subst 35688 35717 35691 35802 35808
subst 35688 35691 35571 35714 35809
* 13 33794
* 35684 33829
= 35812 35803
= 33829 1
+ 35681 51
+ 35685 51
= 35816 1
+ 35555 11560
+ 35573 216
+ 51 35736
= 35819 35820
+ 35614 8
+ 35614 1
+ 5 35823
= 35822 35824
all 35825
spec 34 35555 3732
spec 35826 51 35827
spec 35821 364 35828
+ 35555 11618
+ 35573 28154
= 35831 35736
refl 35830
law 35833
subst 35832 11618 11560 29642 35834
+ 35685 1
+ 35573 11682
= 35836 35837
+ 35614 5
+ 35839 1
= 35840 35822
all 35841
spec 23 35555 3732
spec 35842 364 35843
spec 35838 51 35844
subst 35817 35830 35818 35835 35845
subst 35817 35818 35682 35829 35846
s 35681
= 1 35816
+ 35681 0
s 35850
+ 35685 0
s 35852
= 35853 193
add0 35681
law 35855
refl 35851
law 35857
subst 35854 35850 35681 35856 35858
addS 35681 0
law 35860
subst 35817 35851 35848 35859 35861
refl 35815
law 35863
subst 35849 35815 35848 35862 35864
= 33829 193
= 33828 1
* 11557 364
* 11560 512
= 35869 1
+ 364 35555
spec 29096 35555 29097
+ 27264 35555
+ 27262 35573
+ 1 35573
= 35874 35875
refl 35873
law 35877
subst 35876 27264 364 29053 35878
* 11560 1
* 364 1
+ 55 35881
= 35880 35882
spec 27309 127 27310
spec 35883 364 35884
subst 35870 35873 35871 35879 35885
subst 35870 35871 35681 35872 35886
= 33828 29258
refl 33793
law 35889
subst 35888 561 11557 11637 35890
subst 35867 35868 35681 35887 35891
refl 33794
law 35893
subst 35866 33793 35681 35892 35894
subst 35814 35848 35815 35865 35895
subst 35814 35815 35682 35847 35896
refl 35811
law 35898
subst 35813 33794 35682 35897 35899
= 35534 33834
spec 35066 1 35067
refl 35530
law 35903
subst 35901 8 13 35902 35904
subst 35680 35811 35683 35900 35905
subst 35680 35683 35571 35810 35906
refl 35531
law 35908
subst 35679 35530 35571 35907 35909
subst 35566 35572 35564 35678 35910
subst 35565 35531 35564 35911 35909
+ 35561 35690
+ 35577 127
+ 35576 35914
+ 17 35915
+ 35916 35693
= 35917 1
+ 27526 35560
+ 35556 35919
+ 1 35920
+ 5 35921
+ 35575 35915
+ 35574 35923
+ 5 35924
+ 17 35925
= 35926 1
+ 5 35920
+ 1 35928
+ 17 35924
+ 5 35930
= 35931 8
= 35930 1
+ 5 35919
+ 35556 35934
+ 17 35923
+ 35574 35936
= 35937 35595
+ 17 35602
+ 35575 25
= 35939 35940
+ 5 113
= 35630 35942
all 35943
spec 34 5 3732
spec 35944 27526 35945
spec 35941 35560 35946
refl 35935
law 35948
subst 35938 35934 35562 35947 35949
+ 17 35595
+ 35574 25
= 35951 35952
spec 35944 35556 35945
spec 35953 35919 35954
subst 35933 35935 35563 35950 35955
refl 35929
law 35957
subst 35932 35928 35563 35956 35958
spec 35944 1 35945
spec 32 35920 35960
subst 35927 35929 35564 35959 35961
+ 35560 35690
+ 5 35963
+ 35915 35693
+ 17 35965
= 35966 25
= 35965 1
+ 27526 35559
+ 35556 35969
+ 1 35970
+ 35557 35971
+ 35575 35914
+ 35574 35973
+ 5 35974
+ 35576 35975
= 35976 1
+ 35557 35970
+ 1 35978
+ 35576 35974
+ 5 35980
= 35981 8
= 35980 1
+ 35557 35969
+ 35556 35984
+ 35576 35973
+ 35574 35986
= 35987 35595
+ 35576 35602
+ 35576 1
+ 35575 35990
= 35989 35991
+ 35615 1
+ 5 35993
= 35618 35994
all 35995
spec 34 35557 3732
spec 35996 27526 35997
spec 35992 35559 35998
refl 35985
law 36000
subst 35988 35984 35919 35999 36001
+ 35576 35595
+ 35574 35990
= 36003 36004
spec 35996 35556 35997
spec 36005 35969 36006
subst 35983 35985 35920 36002 36007
refl 35979
law 36009
subst 35982 35978 35920 36008 36010
+ 35576 8
+ 5 35990
= 36012 36013
spec 35996 1 35997
spec 36014 35970 36015
subst 35977 35979 35921 36011 36016
+ 35559 35690
+ 35557 36018
+ 35914 35693
+ 35576 36020
= 36021 35990
= 36020 1
+ 27526 112
+ 35556 36024
+ 1 36025
+ 35558 36026
+ 35575 127
+ 35574 36028
+ 5 36029
+ 35577 36030
= 36031 1
+ 35558 36025
+ 1 36033
+ 35577 36029
+ 5 36035
= 36036 8
= 36035 1
+ 35558 36024
+ 35556 36039
+ 35577 36028
+ 35574 36041
= 36042 35595
+ 35577 35602
+ 35575 35611
= 36044 36045
* 112 519
+ 36047 8
+ 36047 1
+ 5 36049
= 36048 36050
all 36051
spec 34 35558 3732
spec 36052 27526 36053
spec 36046 112 36054
refl 36040
law 36056
subst 36043 36039 35969 36055 36057
+ 35577 35595
+ 35574 35611
= 36059 36060
spec 36052 35556 36053
spec 36061 36024 36062
subst 36038 36040 35970 36058 36063
refl 36034
law 36065
subst 36037 36033 35970 36064 36066
+ 35577 8
+ 5 35611
= 36068 36069
spec 36052 1 36053
spec 36070 36025 36071
subst 36032 36034 35971 36067 36072
+ 112 35690
+ 35558 36074
+ 127 35693
+ 35577 36076
= 36077 35611
= 36076 1
+ 112 35689
+ 1 36080
+ 127 35692
+ 5 36082
= 36083 8
= 36082 1
+ 112 27526
+ 35556 36086
+ 127 35575
+ 35574 36088
= 36089 35595
spec 29435 27526 29436
refl 36087
law 36092
subst 36090 36086 36024 36091 36093
+ 127 35595
+ 35574 128
= 36095 36096
spec 29352 35556 29353
spec 36097 27526 36098
subst 36085 36087 36025 36094 36099
refl 36081
law 36101
subst 36084 36080 36025 36100 36102
+ 127 8
+ 5 128
= 36104 36105
spec 29352 1 29353
spec 36106 35689 36107
subst 36079 36081 36026 36103 36108
refl 36075
law 36110
subst 36078 36074 36026 36109 36111
+ 35914 1
+ 35577 128
= 36113 36114
+ 36047 5
+ 36116 1
= 36117 36048
all 36118
spec 23 35558 3732
spec 36119 112 36120
spec 36115 35690 36121
subst 36023 36075 36027 36112 36122
subst 36023 36027 35971 36073 36123
refl 36019
law 36125
subst 36022 36018 35971 36124 36126
+ 35915 1
+ 35576 36113
= 36128 36129
spec 35620 35559 35621
spec 36130 35690 36131
subst 35968 36019 35972 36127 36132
subst 35968 35972 35921 36017 36133
refl 35964
law 36135
subst 35967 35963 35921 36134 36136
+ 35916 1
+ 17 36128
= 36138 36139
spec 35632 35560 35633
spec 36140 35690 36141
subst 35918 35964 35922 36137 36142
subst 35918 35922 35564 35962 36143
+ 35561 34366
+ 35916 35547
= 36146 36138
= 35547 1
* 35682 1
* 35686 5
= 36150 1
* 35681 1
+ 55 36152
* 35685 5
+ 27286 36154
= 36155 1
+ 1 36152
+ 5 36154
= 36158 8
= 36154 1
* 35555 1
+ 36161 35881
* 35573 5
* 512 5
+ 36163 36164
= 36165 1
+ 35556 35881
+ 35574 36164
= 36168 35595
* 512 1
= 36170 29258
spec 66 364 3732
spec 36171 1 36172
refl 36167
law 36174
subst 36169 35881 27526 36173 36175
+ 1 36164
= 36165 36177
= 36163 1
* 127 27526
* 364 35575
= 36181 1
* 29219 364
* 35558 1
* 5 35881
= 36184 36185
spec 86 1 3732
spec 85 127 36187
spec 36186 364 36188
* 127 1
* 36190 364
* 364 5
* 36192 512
= 36193 29258
= 35881 27526
spec 66 127 3732
spec 36195 1 36196
refl 36191
law 36198
subst 36194 36190 29219 36197 36199
= 1 36193
* 36192 1
* 364 59
= 36202 36203
* 36164 1
* 512 59
= 36205 36206
all 36207
spec 86 127 3732
spec 36208 1 36209
spec 36204 364 36210
subst 36201 36191 36180 36211 36199
subst 36182 36191 36183 36200 36212
subst 36182 36183 35556 36189 36213
* 127 35881
* 364 36164
= 36216 35881
refl 36215
law 36218
subst 36217 35881 27526 36173 36219
* 35573 1
* 364 36170
= 36221 36222
spec 36208 364 36209
spec 36223 1 36224
subst 36179 36215 36180 36220 36225
subst 36179 36180 35556 36214 36226
refl 36162
law 36228
subst 36178 36161 35556 36227 36229
subst 36166 36167 35689 36176 36230
* 35685 1
+ 36221 36170
= 36232 36233
* 35839 1
* 35614 1
+ 36236 59
= 36235 36237
all 36238
spec 80 35555 3732
spec 36239 364 36240
spec 36234 1 36241
subst 36160 36162 35689 36231 36242
refl 36157
law 36244
subst 36159 36152 35689 36243 36245
+ 1 36154
= 36155 36247
spec 56 1 3732
refl 36153
law 36250
subst 36248 55 1 36249 36251
subst 36156 36157 35690 36246 36252
* 35686 1
+ 55 36232
= 36254 36255
spec 27309 35681 27310
spec 36256 1 36257
subst 36151 36153 35690 36253 36258
= 35547 64
subst 36260 33794 35682 35897 35550
subst 36148 36149 35690 36259 36261
refl 36145
law 36263
subst 36147 34366 35690 36262 36264
+ 1 35547
= 35553 36266
= 35544 1
= 35544 29434
= 35543 1
= 35543 70
refl 35537
law 36272
subst 36271 33794 35682 35897 36273
subst 36270 35716 35568 35762 36274
refl 35538
law 36276
subst 36269 35537 35568 36275 36277
subst 36268 35598 35561 35636 36278
+ 35538 34366
refl 36280
law 36281
subst 36267 35538 35561 36279 36282
subst 35554 36145 35913 36265 36283
subst 35554 35913 35564 36144 36284
subst 35554 35564 35531 35912 36285
subst 35546 34366 17 35552 36286
subst 35536 35538 512 35542 36287
mp 35532 35533 36288
intro 36289
mp 35529 3732 36290
intro 36291
gen 36292
mp 35523 3732 36293
intro 36294
dne 36295
mp 35520 3732 36296
intro 36297
gen 36298
mp 465 35516 36299
intro 36300
dne 36301
mp 479 35510 36302
intro 36303
intro 36304
intro 36305
gen 36306
gen 36307
gen 36308
gen 36309
gen 36310
mp 489 35503 36311
intro 36312
* 127 112
+ 36314 17
* 666 36315
+ 112 36316
= 36317 1
* 5 112
* 1 36319
* 17 112
* 1 36321
* 112 112
* 17 36323
* 1 36324
+ 17 36321
+ 5 36326
+ 36325 36327
+ 36322 36328
+ 36320 36329
+ 64 36330
* 5 36315
+ 36332 112
* 36333 561
+ 36334 17
= 1 36335
= 36335 1
+ 36325 36326
+ 36322 36338
+ 36320 36339
+ 64 36340
+ 36341 5
* 5 17
* 17 127
* 5 36344
* 112 127
* 5 36346
* 127 127
* 112 36348
* 5 36349
+ 112 36346
+ 36350 36351
+ 36347 36352
+ 36345 36353
+ 36343 36354
+ 36355 17
= 36356 1
+ 36340 5
+ 64 36358
+ 36354 17
+ 36343 36360
+ 36343 1
= 36361 36362
= 36360 1
+ 36339 5
+ 36320 36365
+ 36353 17
+ 36345 36367
+ 36345 1
= 36368 36369
= 36367 1
+ 36338 5
+ 36322 36372
+ 36352 17
+ 36347 36374
+ 36347 1
= 36375 36376
= 36374 1
+ 36326 5
+ 36325 36379
+ 36351 17
+ 36350 36381
+ 36350 1
= 36382 36383
= 36381 1
+ 5 36321
+ 17 36386
+ 112 25
+ 17 113
= 36388 36389
all 36106
spec 34 17 3732
spec 36391 5 36392
spec 36390 36321 36393
+ 36321 5
+ 17 36395
+ 36346 17
+ 112 36397
= 36398 113
+ 36346 1
+ 1 36346
= 36400 36401
spec 15 36321 3732
spec 36402 5 36403
refl 36396
law 36405
subst 36399 36395 36386 36404 36406
+ 36351 1
+ 112 36400
= 36408 36409
+ 33161 1
= 36411 36104
all 36412
spec 23 17 3732
spec 36413 36321 36414
spec 36410 5 36415
subst 36385 36396 36387 36407 36416
subst 36385 36387 36327 36394 36417
refl 36380
law 36419
subst 36384 36379 36327 36418 36420
+ 36352 1
+ 36350 36408
= 36422 36423
* 364 364
* 127 36425
* 17 36426
+ 36427 5
+ 36428 1
+ 36427 8
= 36429 36430
all 36431
spec 23 36325 3732
spec 36432 36326 36433
spec 36424 5 36434
subst 36378 36380 36328 36421 36435
refl 36373
law 36437
subst 36377 36372 36328 36436 36438
+ 36353 1
+ 36347 36422
= 36440 36441
* 17 35555
+ 36443 5
+ 36444 1
+ 36443 8
= 36445 36446
all 36447
spec 23 36322 3732
spec 36448 36338 36449
spec 36442 5 36450
subst 36371 36373 36329 36439 36451
refl 36366
law 36453
subst 36370 36365 36329 36452 36454
+ 36354 1
+ 36345 36440
= 36456 36457
* 112 364
* 17 36459
+ 36460 5
+ 36461 1
+ 36460 8
= 36462 36463
all 36464
spec 23 36320 3732
spec 36465 36339 36466
spec 36458 5 36467
subst 36364 36366 36330 36455 36468
refl 36359
law 36470
subst 36363 36358 36330 36469 36471
+ 36355 1
+ 36343 36456
= 36473 36474
+ 36395 1
+ 36321 8
= 36476 36477
all 36478
spec 23 64 3732
spec 36479 36340 36480
spec 36475 5 36481
subst 36357 36359 36331 36472 36482
= 36335 42
= 36334 1
+ 36322 17
+ 64 36486
* 36487 29333
+ 36347 112
+ 36343 36489
* 36490 11557
= 36491 1
+ 64 36320
+ 36493 36339
+ 36343 36345
+ 36495 1
+ 36343 36369
= 36496 36497
spec 36479 36320 36480
spec 36498 36339 36499
* 64 29333
* 36486 29333
+ 36501 36502
* 36343 11557
* 36489 11557
+ 36504 36505
= 36506 1
+ 36493 36502
+ 36495 36505
= 36509 36496
= 36505 1
+ 36322 36325
+ 36512 36326
+ 36347 36350
+ 36514 1
+ 36347 36383
= 36515 36516
spec 36448 36325 36449
spec 36517 36326 36518
* 36322 29333
* 17 29333
+ 36520 36521
* 36347 11557
* 112 11557
+ 36523 36524
= 36525 1
+ 36512 36521
+ 36514 36524
= 36528 36515
= 36524 1
+ 35729 36321
* 112 51
+ 36532 36346
= 36533 36401
spec 53 17 3732
refl 36531
law 36536
subst 36534 35729 17 36535 36537
* 112 216
+ 36532 292
= 36539 36540
* 127 8
* 127 5
+ 36543 36190
= 36542 36544
all 36545
spec 74 17 3732
spec 36546 51 36547
spec 36541 112 36548
subst 36530 36531 36326 36538 36549
refl 36527
law 36551
subst 36529 36521 36326 36550 36552
+ 1 36524
= 36525 36554
= 36523 1
* 36322 51
* 36322 112
+ 36557 36558
* 36347 51
* 36347 127
+ 36560 36561
= 36562 1
+ 36322 36558
+ 36347 36561
= 36565 36376
= 36561 1
* 36321 112
* 1 36568
* 36346 127
* 5 36570
= 36571 59
* 36346 1
* 112 36190
= 36573 36574
* 36543 1
* 127 59
= 36576 36577
all 36578
spec 86 17 3732
spec 36579 112 36580
spec 36575 112 36581
refl 36569
law 36583
subst 36572 36568 36324 36582 36584
* 36347 1
* 5 36573
= 36586 36587
spec 85 36321 36187
spec 36588 112 36589
subst 36567 36569 36325 36585 36590
refl 36564
law 36592
subst 36566 36558 36325 36591 36593
+ 1 36561
= 36562 36595
spec 53 36322 3732
refl 36559
law 36598
subst 36596 36557 36322 36597 36599
subst 36563 36564 36512 36594 36600
* 36347 216
+ 36560 36586
= 36602 36603
* 36443 8
* 36443 5
* 36443 1
+ 36606 36607
= 36605 36608
all 36609
spec 74 36322 3732
spec 36610 51 36611
spec 36604 112 36612
subst 36556 36559 36512 36601 36613
refl 36522
law 36615
subst 36555 36520 36512 36614 36616
subst 36526 36527 36513 36553 36617
* 36489 1
+ 36586 292
= 36619 36620
* 36444 1
+ 36607 59
= 36622 36623
all 36624
spec 80 36322 3732
spec 36625 17 36626
spec 36621 29333 36627
subst 36511 36522 36513 36618 36628
subst 36511 36513 36339 36519 36629
refl 36508
law 36631
subst 36510 36502 36339 36630 36632
+ 1 36505
= 36506 36634
= 36504 1
* 64 51
* 64 112
+ 36637 36638
* 36343 51
* 36343 127
+ 36640 36641
= 36642 1
+ 64 36638
+ 36343 36641
= 36645 36362
* 36343 1
* 5 70
= 36647 36648
spec 85 5 36187
spec 36649 112 36650
refl 36644
law 36652
subst 36646 36638 36320 36651 36653
+ 1 36641
= 36642 36655
spec 53 64 3732
refl 36639
law 36658
subst 36656 36637 64 36657 36659
subst 36643 36644 36493 36654 36660
* 36343 216
+ 36640 36647
= 36662 36663
* 36321 8
* 36321 5
* 36321 1
+ 36666 36667
= 36665 36668
all 36669
spec 74 64 3732
spec 36670 51 36671
spec 36664 112 36672
subst 36636 36639 36493 36661 36673
refl 36503
law 36675
subst 36635 36501 36493 36674 36676
subst 36507 36508 36494 36633 36677
* 36490 1
+ 36647 36619
= 36679 36680
* 36395 1
+ 36667 59
= 36682 36683
all 36684
spec 80 64 3732
spec 36685 36486 36686
spec 36681 29333 36687
subst 36492 36503 36494 36678 36688
subst 36492 36494 36341 36500 36689
* 36487 222
* 36490 561
= 36692 36679
refl 36691
law 36694
subst 36693 222 29333 29454 36695
= 36334 29458
= 36333 1
+ 64 36322
+ 36699 17
+ 36343 36347
+ 36701 1
+ 36343 36376
= 36702 36703
spec 36479 36322 36480
spec 36704 17 36705
= 36333 33540
= 36332 1
* 1 36386
* 5 25
+ 36343 59
= 36710 36711
spec 73 5 35780
spec 36712 36321 36713
= 36332 59
= 36315 1
= 36315 42
= 36190 29219
spec 66 112 3732
spec 36718 17 36719
refl 445
law 36721
subst 36717 348 36321 36720 36722
subst 36716 36395 36386 36404 36723
refl 448
law 36725
subst 36715 445 36386 36724 36726
subst 36708 36709 36699 36714 36727
refl 449
law 36729
subst 36707 448 36699 36728 36730
subst 36698 36700 36487 36706 36731
refl 450
law 36733
subst 36697 449 36487 36732 36734
subst 36485 36691 36488 36696 36735
subst 36485 36488 36341 36690 36736
refl 451
law 36738
subst 36484 450 36341 36737 36739
subst 36337 36342 36331 36483 36740
subst 36336 451 36331 36741 36739
+ 36325 36386
+ 36322 36743
+ 36320 36744
+ 64 36745
+ 17 36746
+ 17 36346
+ 36350 36748
+ 36347 36749
+ 36345 36750
+ 36343 36751
+ 112 36752
= 36753 1
+ 17 36745
+ 64 36755
+ 112 36751
+ 36343 36757
= 36758 36362
= 36757 1
+ 17 36744
+ 36320 36761
+ 112 36750
+ 36345 36763
= 36764 36369
= 36763 1
+ 17 36743
+ 36322 36767
+ 112 36749
+ 36347 36769
= 36770 36376
= 36769 1
+ 36325 36387
+ 112 36748
+ 36350 36774
= 36775 36383
refl 36773
law 36777
subst 36776 36387 36327 36394 36778
+ 112 36383
+ 36350 113
= 36780 36781
spec 36391 36325 36392
spec 36782 36386 36783
subst 36772 36773 36328 36779 36784
refl 36768
law 36786
subst 36771 36767 36328 36785 36787
+ 112 36376
+ 36347 113
= 36789 36790
spec 36391 36322 36392
spec 36791 36743 36792
subst 36766 36768 36329 36788 36793
refl 36762
law 36795
subst 36765 36761 36329 36794 36796
+ 112 36369
+ 36345 113
= 36798 36799
spec 36391 36320 36392
spec 36800 36744 36801
subst 36760 36762 36330 36797 36802
refl 36756
law 36804
subst 36759 36755 36330 36803 36805
+ 112 36362
+ 36343 113
= 36807 36808
spec 36391 64 36392
spec 36809 36745 36810
subst 36754 36756 36331 36806 36811
= 36317 113
= 36316 1
* 1 112
+ 1 36815
+ 51 36816
* 36817 36386
* 5 127
+ 5 36819
+ 51 36820
* 36821 36748
= 36822 1
+ 36320 36512
+ 64 36824
+ 36386 36825
+ 36345 36514
+ 36343 36827
+ 36748 36828
= 36829 1
+ 36325 36321
+ 36322 36831
+ 36320 36832
+ 64 36833
+ 5 36834
+ 36350 36346
+ 36347 36836
+ 36345 36837
+ 36343 36838
+ 17 36839
= 36840 1
+ 5 36833
+ 64 36842
+ 17 36838
+ 36343 36844
= 36845 36362
= 36844 1
+ 5 36832
+ 36320 36848
+ 17 36837
+ 36345 36850
= 36851 36369
= 36850 1
+ 5 36831
+ 36322 36854
+ 17 36836
+ 36347 36856
= 36857 36376
+ 17 36383
+ 36350 25
= 36859 36860
spec 35944 36325 35945
spec 36861 36321 36862
refl 36855
law 36864
subst 36858 36854 36743 36863 36865
+ 17 36376
+ 36347 25
= 36867 36868
spec 35944 36322 35945
spec 36869 36831 36870
subst 36853 36855 36744 36866 36871
refl 36849
law 36873
subst 36852 36848 36744 36872 36874
+ 17 36369
+ 36345 25
= 36876 36877
spec 35944 36320 35945
spec 36878 36832 36879
subst 36847 36849 36745 36875 36880
refl 36843
law 36882
subst 36846 36842 36745 36881 36883
+ 17 36362
+ 36343 25
= 36885 36886
spec 35944 64 35945
spec 36887 36833 36888
subst 36841 36843 36746 36884 36889
+ 36321 36825
+ 5 36891
+ 36346 36828
+ 17 36893
= 36894 25
= 36893 1
+ 36321 36824
+ 64 36897
+ 36346 36827
+ 36343 36899
= 36900 36362
= 36899 1
+ 36321 36512
+ 36320 36903
+ 36346 36514
+ 36345 36905
= 36906 36369
= 36905 1
+ 36321 36325
+ 36322 36909
+ 36346 36350
+ 36347 36911
= 36912 36376
spec 36402 36325 36403
refl 36910
law 36915
subst 36913 36909 36831 36914 36916
+ 36346 36376
+ 36347 36400
= 36918 36919
+ 35555 8
+ 35555 1
+ 5 36922
= 36921 36923
all 36924
spec 34 36321 3732
spec 36925 36322 36926
spec 36920 36325 36927
subst 36908 36910 36832 36917 36928
refl 36904
law 36930
subst 36907 36903 36832 36929 36931
+ 36346 36369
+ 36345 36400
= 36933 36934
spec 36925 36320 36926
spec 36935 36512 36936
subst 36902 36904 36833 36932 36937
refl 36898
law 36939
subst 36901 36897 36833 36938 36940
+ 36346 36362
+ 36343 36400
= 36942 36943
spec 36925 64 36926
spec 36944 36824 36945
subst 36896 36898 36834 36941 36946
refl 36892
law 36948
subst 36895 36891 36834 36947 36949
+ 36748 1
+ 17 36400
= 36951 36952
spec 35632 36321 35633
spec 36953 36825 36954
subst 36830 36892 36835 36950 36955
subst 36830 36835 36746 36890 36956
* 51 36386
* 36816 36386
+ 36958 36959
* 51 36748
* 36820 36748
+ 36961 36962
= 36963 1
+ 36386 36959
+ 36748 36962
= 36966 36951
= 36962 1
+ 36320 36325
+ 36699 36969
+ 36345 36350
+ 36701 36971
= 36972 1
+ 36322 36969
+ 64 36974
+ 36347 36971
+ 36343 36976
= 36977 36362
+ 36347 36369
+ 36345 36376
= 36979 36980
+ 36443 1
+ 5 36982
= 36446 36983
all 36984
spec 34 36322 3732
spec 36985 36320 36986
spec 36981 36325 36987
refl 36975
law 36989
subst 36978 36974 36824 36988 36990
spec 36704 36969 36705
subst 36973 36975 36825 36991 36992
* 36815 36386
+ 36709 36994
* 5 36748
* 36819 36748
+ 36996 36997
= 36998 1
+ 36699 36994
+ 36701 36997
= 37001 36702
= 36997 1
* 36815 5
* 36815 36321
+ 37004 37005
* 36819 17
* 36819 36346
+ 37007 37008
= 37009 1
+ 36320 37005
+ 36345 37008
= 37012 36369
= 37008 1
* 112 36321
* 1 37015
* 127 36346
* 5 37017
= 37018 59
= 37017 1
* 348 112
* 36314 127
= 37022 29219
refl 37021
law 37024
subst 37023 348 36321 36720 37025
= 1 37022
* 36314 1
* 127 292
= 37028 37029
all 36204
spec 86 112 3732
spec 37031 17 37032
spec 37030 112 37033
subst 37027 37021 37015 37034 37025
subst 37020 37021 36568 37026 37035
subst 37020 36568 36324 36582 37036
refl 37016
law 37038
subst 37019 37015 36324 37037 37039
* 36819 1
* 5 36190
= 37041 37042
spec 85 112 36187
spec 37043 36321 37044
subst 37014 37016 36325 37040 37045
refl 37011
law 37047
subst 37013 37005 36325 37046 37048
+ 1 37008
= 37009 37050
= 37007 1
* 1 148
* 5 146
= 37054 59
spec 36718 5 36719
refl 37053
law 37057
subst 37055 148 36319 37056 37058
spec 37043 5 37044
subst 37052 37053 36320 37059 37060
refl 37006
law 37062
subst 37051 37004 36320 37061 37063
subst 37010 37011 36969 37049 37064
* 36819 25
+ 37007 37041
= 37066 37067
* 17 364
* 37069 8
* 37069 5
* 37069 1
+ 37071 37072
= 37070 37073
all 37074
spec 74 36815 3732
spec 37075 5 37076
spec 37068 36321 37077
subst 37003 37006 36969 37065 37078
refl 37000
law 37080
subst 37002 36994 36969 37079 37081
+ 1 36997
= 36998 37083
refl 36995
law 37085
subst 37084 36709 36699 36714 37086
subst 36999 37000 36970 37082 37087
* 36820 1
+ 59 37041
= 37089 37090
spec 79 36815 35806
spec 37091 36386 37092
subst 36968 36995 36970 37088 37093
subst 36968 36970 36825 36993 37094
refl 36965
law 37096
subst 36967 36959 36825 37095 37097
+ 1 36962
= 36963 37099
= 36961 1
* 51 36321
+ 27286 37102
* 51 36346
+ 35263 37104
= 37105 1
+ 5 37102
+ 17 37104
= 37108 25
spec 56 36321 3732
refl 37107
law 37111
subst 37109 37102 36321 37110 37112
+ 1 37104
= 37105 37114
spec 56 5 3732
refl 37103
law 37117
subst 37115 27286 5 37116 37118
subst 37106 37107 36386 37113 37119
* 51 25
+ 35263 55
= 37121 37122
spec 27289 5 27290
spec 37123 36321 37124
subst 37101 37103 36386 37120 37125
refl 36960
law 37127
subst 37100 36958 36386 37126 37128
subst 36964 36965 36826 37098 37129
* 36821 1
+ 55 37089
= 37131 37132
spec 27309 36816 27310
spec 37133 36386 37134
subst 36823 36960 36826 37130 37135
subst 36823 36826 36746 36957 37136
* 36817 445
* 36821 36315
= 37139 37131
refl 37138
law 37141
subst 37140 445 36386 36724 37142
* 1 36315
= 36316 37144
= 666 1
+ 36816 51
+ 36820 51
= 37148 1
+ 51 36815
+ 1 37150
+ 5 216
= 37152 11601
spec 34 1 3732
spec 33 51 37154
spec 37153 36815 37155
+ 36815 51
+ 1 37157
+ 36819 51
+ 5 37159
= 37160 8
+ 36819 1
+ 1 36819
= 37162 37163
spec 15 36815 3732
spec 37164 51 37165
refl 37158
law 37167
subst 37161 37157 37150 37166 37168
+ 36820 1
+ 5 37162
= 37170 37171
spec 22 36815 35675
spec 37172 51 37173
subst 37149 37158 37151 37169 37174
subst 37149 37151 36817 37156 37175
s 36816
= 1 37148
+ 36816 0
s 37179
+ 36820 0
s 37181
= 37182 193
add0 36816
law 37184
refl 37180
law 37186
subst 37183 37179 36816 37185 37187
addS 36816 0
law 37189
subst 37149 37180 37177 37188 37190
refl 37147
law 37192
subst 37178 37147 37177 37191 37193
= 666 193
= 568 1
* 29333 1
* 11557 5
= 37198 1
+ 55 292
+ 27286 36543
= 37201 1
+ 1 292
+ 5 36543
= 37204 8
spec 36718 1 36719
refl 37203
law 37207
subst 37205 292 36815 37206 37208
+ 1 36543
= 37201 37210
refl 37200
law 37212
subst 37211 55 1 36249 37213
subst 37202 37203 36816 37209 37214
* 11557 1
+ 55 36190
= 37216 37217
spec 27309 112 27310
spec 37218 1 37219
subst 37199 37200 36816 37215 37220
= 568 64
refl 227
law 37223
subst 37222 222 29333 29454 37224
subst 37196 37197 36816 37221 37225
refl 444
law 37227
subst 37195 227 36816 37226 37228
subst 37146 37177 37147 37194 37229
subst 37146 37147 36817 37176 37230
refl 446
law 37232
subst 37145 444 36817 37231 37233
subst 36814 37138 36818 37143 37234
subst 36814 36818 36746 37137 37235
refl 447
law 37237
subst 36813 446 36746 37236 37238
subst 36318 36747 36331 36812 37239
subst 36318 36331 451 36742 37240
gen 37241
gen 37242
gen 37243
gen 37244
mp 456 36313 37245
intro 37246
imp 423 35093
all 37248
imp 37249 89
all 37250
imp 37251 89
imp 204 37252
all 37253
spec 37253 1 3732
spec 92 1 3732
mp 92 37255 37256
intro 37257
imp 226 35093
all 37259
imp 37260 89
all 37261
imp 37262 89
imp 379 37263
imp 37253 37264
all 37265
imp 4228 434
all 37267
imp 37268 89
all 37269
imp 37270 89
imp 97 37271
ind 37253
* 6 112
s 37274
* 37275 1
* 242 0
s 37277
= 37276 37278
imp 37279 89
all 37280
imp 37281 89
imp 4228 37282
all 37283
spec 37269 0 3732
spec 181 1 3732
imp 97 186
imp 31805 37287
spec 15726 0 15727
spec 37288 1 37289
mp 4228 37290 3732
spec 97 1 3732
mp 97 37291 37292
mp 180 37286 37293
intro 37294
dne 37295
intro 37296
gen 37297
mp 37284 37285 37298
intro 37299
intro 37300
mp 37272 37273 37301
spec 22169 5 22171
mp 102 37303 22173
mp 379 37304 3732
mp 204 3732 37305
* 33829 17
s 37307
= 35103 37308
imp 37309 89
all 37310
imp 37311 89
imp 6508 37312
all 37313
imp 37314 89
all 37315
imp 37316 89
* 384 5
= 37318 35306
imp 37319 89
all 37320
imp 37321 89
imp 37322 89
all 37323
= 113 112
imp 37325 89
all 37326
imp 37327 89
* 514 5
= 37329 35317
imp 37330 89
all 37331
imp 37332 89
imp 37333 89
all 37334
imp 37335 89
imp 14838 37336
imp 35244 37337
imp 33827 37338
imp 33820 37339
imp 21316 33877
imp 283 37341
all 37342
* 685 5
s 35342
= 37344 37345
imp 37346 89
all 37347
imp 37348 89
imp 37349 89
all 37350
imp 37351 89
imp 379 37352
imp 33954 37353
imp 37343 37354
imp 33873 37355
all 37356
= 216 519
imp 37358 89
all 37359
imp 37360 89
= 59 690
imp 37362 89
all 37363
imp 37364 89
imp 363 37365
imp 283 37366
all 37367
* 734 5
* 30874 1
s 37370
= 37369 37371
imp 37372 89
all 37373
imp 37374 89
imp 37375 89
all 37376
imp 37377 89
imp 379 37378
imp 375 37379
imp 37368 37380
imp 37361 37381
all 37382
all 37383
spec 400 112 3732
spec 37384 17 37385
spec 37357 17 37386
spec 37340 5 37387
mp 359 37388 3732
mp 371 37389 3732
spec 92 17 3732
mp 37328 37390 37391
mp 756 37392 3732
* 35443 17
s 37394
= 35471 37395
imp 37396 89
all 37397
imp 37398 89
imp 6539 37399
all 37400
imp 37401 89
all 37402
imp 37403 89
* 28960 1
* 34114 17
s 37406
= 37405 37407
imp 37408 89
all 37409
imp 37410 89
imp 6757 37411
all 37412
imp 37413 89
all 37414
imp 37415 89
* 127 37395
+ 37417 17
* 35443 37418
s 37419
= 35471 37420
imp 37421 89
all 37422
imp 37423 89
imp 6539 37424
all 37425
* 17 35306
+ 37427 1
spec 37414 37428 3732
* 734 1
= 37430 5
imp 37431 89
all 37432
imp 37433 89
s 35547
* 35152 37435
* 112 37435
+ 37437 5
* 33829 37438
s 37439
= 1 37420
* 35443 1
s 37442
* 127 37443
+ 37444 1
* 35443 37445
s 37446
* 35445 37443
= 37447 37448
* 34114 1
s 37450
* 5 37451
+ 37452 1
* 34114 37453
s 37454
* 34114 5
s 37456
* 37457 37451
= 37455 37458
all 37459
spec 411 33829 3732
spec 37460 112 37461
spec 37449 5 37462
refl 37440
law 37464
subst 37441 37440 37436 37463 37465
* 35445 37395
= 35471 37467
imp 37468 89
all 37469
imp 37470 89
* 34114 364
s 37472
= 37430 37473
imp 37474 89
all 37475
imp 37476 89
* 37473 5
= 37430 37478
imp 37479 89
all 37480
imp 37481 89
imp 37477 37482
= 35397 17
imp 37484 89
all 37485
imp 37486 89
= 35397 69
imp 37488 89
all 37489
imp 37490 89
imp 37487 37491
all 37492
* 193 512
s 37494
spec 303 37495 3732
spec 37493 35152 37496
spec 37483 37435 37497
= 37405 37473
imp 37499 89
all 37500
imp 37501 89
imp 1667 37502
spec 37503 1 3732
spec 209 127 35040
spec 305 127 26766
mp 6539 37506 3732
mp 21073 37505 37507
mp 20002 37508 3732
mp 1395 37504 37509
mp 35475 37498 37510
mp 37471 3732 37511
intro 37512
* 34114 112
s 37514
* 37473 37515
= 37405 37516
imp 37517 89
all 37518
imp 37519 89
* 1264 690
s 37521
* 37522 1
= 37523 5
imp 37524 89
all 37525
imp 37526 89
* 37435 35152
= 1 37467
* 35445 1
* 1 35445
= 37530 37531
spec 66 35152 3732
spec 37532 37435 37533
refl 37436
law 37535
subst 37529 37436 37528 37534 37536
* 33004 1
= 37538 37395
imp 37539 89
all 37540
imp 37541 89
= 37523 37515
imp 37543 89
all 37544
imp 37545 89
* 37515 5
= 37523 37547
imp 37548 89
all 37549
imp 37550 89
imp 37546 37551
* 1725 739
s 37553
* 37554 1
= 37555 17
imp 37556 89
all 37557
imp 37558 89
= 37555 69
imp 37560 89
all 37561
imp 37562 89
imp 37559 37563
all 37564
spec 303 32015 3732
spec 37565 37435 37566
spec 37552 35152 37567
* 32015 17
= 37569 37435
spec 37540 17 3732
mp 37570 37571 3732
intro 37572
mp 37542 37568 37573
subst 37527 37528 37436 37537 37574
subst 37520 127 1 20008 37575
mp 37471 3732 37576
intro 37577
mp 20002 37513 37578
intro 37579
dne 37580
subst 37434 37436 37440 37466 37581
intro 37582
gen 37583
mp 37426 37429 37584
intro 37585
mp 37416 3732 37586
intro 37587
gen 37588
mp 37321 3732 37589
intro 37590
dne 37591
mp 37404 3732 37592
intro 37593
gen 37594
mp 37324 37393 37595
intro 37596
dne 37597
mp 37317 3732 37598
intro 37599
gen 37600
mp 37251 37306 37601
intro 37602
dne 37603
intro 37604
intro 37605
gen 37606
mp 37266 37302 37607
mp 37254 37258 37608
intro 37609
intro 37610
gen 37611
gen 37612
mp 443 37247 37613
intro 37614
s 148
* 17 37616
+ 37617 5
* 112 37618
s 37619
= 37620 1
* 17 17
* 5 37622
* 1 37623
* 1 17
+ 37625 36343
+ 37624 37626
+ 51 37627
s 348
* 37629 37616
= 1 37630
= 37630 1
+ 51 36343
+ 51 37625
* 37633 37634
+ 51 36321
+ 51 36319
* 37636 37637
= 37638 1
+ 37624 36343
+ 37634 37640
* 5 36324
+ 37642 36321
+ 37637 37643
= 37644 1
+ 37625 37640
+ 51 37646
+ 36319 37643
+ 51 37648
= 37649 216
+ 37642 1
+ 36319 37651
+ 36319 1
+ 37642 37653
= 37652 37654
+ 36344 8
+ 36344 1
+ 5 37657
= 37656 37658
all 37659
spec 34 37625 3732
spec 37660 37624 37661
spec 37655 36343 37662
refl 37647
law 37664
subst 37650 37646 37627 37663 37665
+ 37637 1
+ 51 37653
= 37667 37668
spec 11603 37625 11604
spec 37669 37640 37670
subst 37645 37647 37628 37666 37671
* 51 37634
* 36343 37634
+ 37673 37674
* 51 37637
* 36321 37637
+ 37676 37677
= 37678 1
+ 37634 37674
+ 37637 37677
= 37681 37667
= 37677 1
+ 36343 37624
+ 36321 1
+ 1 36321
= 37685 37686
spec 15 36343 3732
spec 37687 37624 37688
* 36343 37625
+ 36640 37690
* 36321 51
* 36321 36319
+ 37692 37693
= 37694 1
+ 36343 37690
+ 36321 37693
= 37697 37685
= 37693 1
* 1 37622
* 5 37700
* 5 36323
* 17 37702
= 37703 1
* 64 37622
spec 36649 37622 36650
* 59 37622
* 69 36323
* 1 36323
= 37708 37709
= 70 37625
spec 66 5 3732
spec 37711 1 37712
refl 37707
law 37714
subst 37710 59 64 37713 37715
= 1 37708
* 148 1
* 112 59
= 37718 37719
all 37720
spec 86 5 3732
spec 37721 1 37722
spec 84 37622 37723
subst 37717 37707 37701 37724 37715
subst 37704 37707 37705 37716 37725
subst 37704 37705 37624 37706 37726
* 17 37625
* 5 37728
* 112 36319
* 17 37730
= 37731 70
= 37730 1
* 37625 17
* 36319 1
* 5 292
= 37735 37736
spec 85 17 36187
spec 37737 17 37738
* 70 17
* 148 112
= 37741 36815
= 292 36815
spec 66 17 3732
spec 37743 1 37744
refl 37740
law 37746
subst 37742 70 37625 37745 37747
= 1 37741
spec 36579 1 36580
spec 37720 17 37750
subst 37749 37740 37728 37751 37747
subst 37733 37740 37734 37748 37752
subst 37733 37734 37700 37739 37753
refl 37729
law 37755
subst 37732 37728 37700 37754 37756
* 17 292
= 36667 37758
spec 37721 17 37722
spec 37759 37625 37760
subst 37699 37729 37701 37757 37761
subst 37699 37701 37624 37727 37762
refl 37696
law 37764
subst 37698 37690 37624 37763 37765
+ 1 37693
= 37694 37767
spec 53 36343 3732
refl 37691
law 37770
subst 37768 36640 36343 37769 37771
subst 37695 37696 37684 37766 37772
* 36321 216
+ 37692 36667
= 37774 37775
* 36346 8
* 36346 5
+ 37778 36573
= 37777 37779
all 37780
spec 74 36343 3732
spec 37781 51 37782
spec 37776 37625 37783
subst 37683 37691 37684 37773 37784
subst 37683 37684 37640 37689 37785
refl 37680
law 37787
subst 37682 37674 37640 37786 37788
+ 1 37677
= 37678 37790
= 37676 1
* 51 37625
+ 27733 37793
* 51 36319
+ 27733 37795
= 37796 1
+ 51 37793
+ 51 37795
= 37799 216
spec 56 37625 3732
refl 37798
law 37802
subst 37800 37793 37625 37801 37803
+ 1 37795
= 37796 37805
refl 37794
law 37807
subst 37806 27733 51 27744 37808
subst 37797 37798 37634 37804 37809
spec 27751 37625 27752
subst 37792 37794 37634 37810 37811
refl 37675
law 37813
subst 37791 37673 37634 37812 37814
subst 37679 37680 37641 37789 37815
* 37636 1
+ 55 36667
= 37817 37818
spec 27309 36343 27310
spec 37819 37634 37820
subst 37639 37675 37641 37816 37821
subst 37639 37641 37628 37672 37822
* 37633 402
* 37636 37616
= 37825 37817
= 37616 1
+ 37625 51
+ 1 36319
= 37653 37829
spec 15 37625 3732
spec 37830 51 37831
s 37625
+ 36319 51
= 1 37834
= 37834 1
+ 37625 0
s 37837
+ 36319 0
s 37839
= 37840 193
add0 37625
law 37842
refl 37838
law 37844
subst 37841 37837 37625 37843 37845
addS 37625 0
law 37847
subst 37836 37838 37833 37846 37848
refl 37828
law 37850
subst 37835 37828 37833 37849 37851
= 37616 193
refl 402
law 37854
subst 37853 70 37625 37745 37855
subst 37827 37833 37828 37852 37856
subst 37827 37828 37634 37832 37857
refl 37824
law 37859
subst 37826 402 37634 37858 37860
* 1 37616
= 37630 37862
= 37629 1
+ 36343 51
spec 37687 51 37688
s 36343
+ 36321 51
= 1 37868
= 37868 1
+ 36343 0
s 37871
+ 36321 0
s 37873
= 37874 193
add0 36343
law 37876
refl 37872
law 37878
subst 37875 37871 36343 37877 37879
addS 36343 0
law 37881
subst 37870 37872 37867 37880 37882
refl 37865
law 37884
subst 37869 37865 37867 37883 37885
= 37629 193
spec 37743 5 37744
refl 407
law 37889
subst 37887 69 36343 37888 37890
subst 37864 37867 37865 37886 37891
subst 37864 37865 37633 37866 37892
refl 408
law 37894
subst 37863 407 37633 37893 37895
subst 37632 37824 37635 37861 37896
subst 37632 37635 37628 37823 37897
subst 37631 408 37628 37898 37895
+ 37627 51
+ 36319 36321
+ 37642 37901
+ 37902 51
= 37903 1
+ 51 37626
+ 37624 37905
+ 37642 216
+ 51 37651
= 37907 37908
* 17 36349
+ 37910 8
+ 37910 1
+ 5 37912
= 37911 37913
all 37914
spec 34 37624 3732
spec 37915 51 37916
spec 37909 37626 37917
+ 37626 51
+ 37624 37919
+ 37901 51
+ 37642 37921
= 37922 37651
= 37921 1
+ 37625 37633
+ 36319 216
= 37926 37668
spec 37660 51 37661
spec 37927 36343 37928
+ 37625 37865
+ 36319 37868
= 37931 37653
refl 37930
law 37933
subst 37932 37865 37633 37866 37934
+ 37901 1
+ 36319 37685
= 37936 37937
+ 36344 5
+ 37939 1
= 37940 37656
all 37941
spec 23 37625 3732
spec 37942 36343 37943
spec 37938 51 37944
subst 37924 37930 37925 37935 37945
subst 37924 37925 37905 37929 37946
refl 37920
law 37948
subst 37923 37919 37905 37947 37949
+ 37902 1
+ 37642 37936
= 37951 37952
+ 37910 5
+ 37954 1
= 37955 37911
all 37956
spec 23 37624 3732
spec 37957 37626 37958
spec 37953 51 37959
subst 37904 37920 37906 37950 37960
subst 37904 37906 37628 37918 37961
s 37627
= 1 37903
+ 37627 0
s 37965
+ 37902 0
s 37967
= 37968 193
add0 37627
law 37970
refl 37966
law 37972
subst 37969 37965 37627 37971 37973
addS 37627 0
law 37975
subst 37904 37966 37963 37974 37976
refl 37900
law 37978
subst 37964 37900 37963 37977 37979
= 37620 193
= 37619 1
* 1 36343
+ 37983 5
+ 1 37984
* 17 37985
* 5 36321
+ 37987 17
+ 5 37988
* 112 37989
= 37990 1
* 17 37984
+ 70 37992
* 112 37988
+ 148 37994
= 37995 1
+ 37625 37992
+ 36319 37994
= 37998 37653
= 37994 1
* 17 37983
+ 38001 69
* 112 37987
+ 38003 348
= 38004 1
+ 37624 69
+ 37642 348
= 38007 37651
refl 38006
law 38009
subst 38008 69 36343 37888 38010
+ 1 348
= 38004 38012
= 38003 1
* 17 36343
* 1 38015
* 5 37015
= 38017 59
= 37015 1
* 36343 17
spec 37759 17 37760
* 69 17
= 37021 36815
refl 38022
law 38024
subst 38023 69 36343 37888 38025
= 1 37021
* 348 1
* 112 70
= 38028 38029
spec 36579 5 36580
spec 38030 17 38031
subst 38027 38022 38015 38032 38025
subst 38019 38022 38020 38026 38033
subst 38019 38020 37623 38021 38034
refl 38016
law 38036
subst 38018 38015 37623 38035 38037
* 37625 36343
spec 37737 36343 37738
* 70 36343
* 148 36321
= 38042 36322
refl 38041
law 38044
subst 38043 70 37625 37745 38045
= 1 38042
spec 37720 36343 37750
subst 38047 38041 38001 38048 38045
subst 38014 38041 38039 38046 38049
subst 38014 38039 38016 38040 38050
subst 38014 38016 37624 38038 38051
refl 38002
law 38053
subst 38013 38001 37624 38052 38054
subst 38005 38006 37640 38011 38055
+ 37987 1
* 112 38057
+ 38003 292
= 38058 38059
spec 36546 37983 36547
spec 38060 5 38061
subst 38000 38002 37640 38056 38062
refl 37997
law 38064
subst 37999 37992 37640 38063 38065
+ 1 37994
= 37995 38067
refl 37993
law 38069
subst 38068 70 37625 37745 38070
subst 37996 37997 37646 38066 38071
spec 36546 1 36547
spec 35742 37984 38073
subst 37991 37993 37646 38072 38074
subst 37991 37646 37627 37663 38075
= 37619 292
= 37618 1
+ 37984 1
+ 37988 5
= 38080 1
+ 37983 13
+ 37987 8
+ 5 38057
= 38083 38084
* 17 36346
+ 38086 8
+ 38086 1
+ 5 38088
= 38087 38089
all 38090
spec 34 37983 3732
spec 38091 1 38092
spec 38085 5 38093
+ 37983 8
+ 37987 18
= 38096 38057
refl 38095
law 38098
subst 38097 8 13 35902 38099
+ 37988 1
+ 37987 25
= 38101 38102
+ 38086 5
+ 38104 1
= 38105 38087
all 38106
spec 23 37983 3732
spec 38107 5 38108
spec 38103 1 38109
subst 38081 38095 38082 38100 38110
subst 38081 38082 37985 38094 38111
= 37618 13
= 37617 1
* 5 37634
* 17 37637
= 38116 1
+ 5 37983
spec 35066 37983 35067
* 5 37625
+ 35726 38120
* 17 36319
+ 35729 38122
= 38123 1
+ 5 38120
+ 17 38122
= 38126 25
= 38122 1
* 64 17
spec 36649 17 36650
* 59 17
* 69 112
= 38132 36815
refl 38131
law 38134
subst 38133 59 64 37713 38135
= 1 38132
spec 84 17 37723
subst 38137 38131 38120 38138 38135
subst 38128 38131 38129 38136 38139
subst 38128 38129 37983 38130 38140
refl 38125
law 38142
subst 38127 38120 37983 38141 38143
+ 1 38122
= 38123 38145
refl 38121
law 38147
subst 38146 35726 5 35752 38148
subst 38124 38125 38118 38144 38149
spec 35759 37625 35760
subst 38117 38121 38118 38150 38151
subst 38117 38118 37984 38119 38152
= 37617 70
refl 403
law 38155
subst 38154 402 37634 37858 38156
subst 38114 38115 37984 38153 38157
refl 404
law 38159
subst 38113 403 37984 38158 38160
subst 38078 38079 37985 38112 38161
refl 405
law 38163
subst 38077 404 37985 38162 38164
subst 37982 37986 37627 38076 38165
refl 406
law 38167
subst 37981 405 37627 38166 38168
subst 37621 37963 37900 37980 38169
subst 37621 37900 37628 37962 38170
subst 37621 37628 408 37899 38171
gen 38172
gen 38173
gen 38174
mp 412 37615 38175
intro 38176
* 30802 5
* 32015 1
s 38179
= 38178 38180
imp 38181 89
all 38182
imp 38183 89
imp 38184 89
all 38185
imp 38186 89
= 58 364
imp 38188 89
all 38189
spec 33826 193 3732
mp 220 38191 5765
= 113 127
imp 38193 89
all 38194
imp 38195 89
spec 16732 112 16733
+ 193 5
= 38198 17
spec 421 5 3732
+ 6 17
= 38201 1
+ 51 13
+ 168 5
= 1 38204
= 38204 1
+ 51 17
+ 38207 5
= 38208 1
+ 51 18
= 38210 216
refl 11601
law 38212
subst 38211 8 13 35902 38213
+ 38207 1
+ 51 25
= 38215 38216
spec 11603 5 11604
spec 38217 1 38218
subst 38209 11601 38203 38214 38219
= 38204 13
+ 5 51
spec 35066 51 35067
+ 17 51
= 1 38224
= 38224 1
+ 5 0
s 38227
+ 17 0
s 38229
= 38230 193
add0 5
law 38232
refl 38228
law 38234
subst 38231 38227 5 38233 38235
addS 5 0
law 38237
subst 38226 38228 6 38236 38238
refl 38222
law 38240
subst 38225 38222 6 38239 38241
subst 26759 38222 11599 38223 38242
refl 7
law 38244
subst 38221 6 11599 38243 38245
subst 38206 11600 38203 38220 38246
subst 38205 7 38203 38247 38245
+ 216 5
spec 11603 1 11604
spec 11602 5 38250
= 38201 42
spec 15 1 3732
spec 14 51 38253
= 1 38222
= 38222 1
s 28858
= 38228 193
add0 1
law 38259
refl 38257
law 38261
subst 38258 28858 1 38260 38262
addS 1 0
law 38264
subst 38256 38257 193 38263 38265
refl 28201
law 38267
subst 38255 28201 193 38266 38268
subst 26769 28201 216 38254 38269
refl 38198
law 38271
subst 38252 193 216 38270 38272
subst 38202 38249 38203 38251 38273
subst 38202 38203 7 38248 38274
subst 38202 7 17 3732 38275
mp 38199 38200 38276
intro 38277
mp 423 38197 38278
mp 38196 38279 3732
mp 14838 38192 38280
* 33975 5
s 37538
= 38282 38283
imp 38284 89
all 38285
imp 38286 89
imp 38287 89
all 38288
imp 38289 89
* 30802 1
* 30801 30801
* 30801 38292
s 38293
= 38291 38294
imp 38295 89
all 38296
= 216 30801
imp 38298 89
all 38299
imp 38300 89
spec 346 380 3732
= 216 568
imp 38303 89
all 38304
imp 38305 89
imp 283 38306
imp 35252 38307
spec 290 168 3732
spec 38308 364 38309
mp 35248 38310 35284
mp 33873 38311 3732
mp 38301 38302 38312
* 563 690
s 38314
* 38315 5
s 37523
= 38316 38317
imp 38318 89
all 38319
imp 38320 89
imp 38321 89
all 38322
imp 38323 89
* 561 17
* 561 33974
* 38325 38326
+ 38327 5
* 33975 38328
= 38329 38283
imp 38330 89
all 38331
imp 38332 89
* 222 5
* 222 30801
* 38334 38335
+ 38336 1
spec 38322 38337 3732
* 30802 38337
* 32015 38336
s 38340
= 38339 38341
spec 38331 38336 3732
= 38329 1
* 30802 38336
+ 38345 38291
* 33975 38327
+ 38347 38282
= 38348 1
+ 38345 38294
* 33974 33974
* 33974 38351
s 38352
+ 38347 38353
= 38354 1
* 513 38336
s 38356
+ 38345 38357
* 32297 38327
s 38359
+ 38347 38360
= 38361 1
+ 30802 513
* 38363 38336
s 38364
+ 33975 32297
* 38366 38327
s 38367
* 1 38327
s 38369
= 38368 38370
= 1 33004
= 33004 1
+ 222 168
* 38374 512
s 38375
+ 561 222
* 38377 519
s 38378
= 38379 1
+ 30801 513
s 38381
= 1 38366
+ 33975 1
+ 33974 1
s 38385
= 38384 38386
spec 11 30801 3732
spec 38387 513 38388
refl 38363
law 38390
subst 38383 38363 38382 38389 38391
= 38379 193
* 38377 1
+ 571 227
= 38394 38395
* 32835 1
+ 34545 59
= 38397 38398
all 38399
spec 80 222 3732
spec 38400 168 38401
spec 38396 512 38402
refl 38376
law 38404
subst 38393 38375 38381 38403 38405
subst 38380 38382 38363 38392 38406
s 27577
= 33004 38408
+ 222 17
s 38410
= 1 38377
addS 222 17
law 38413
refl 38374
law 38415
subst 38412 38374 38411 38414 38416
+ 561 112
= 1 38418
refl 38410
law 38420
subst 38419 38410 127 3732 38421
subst 15111 127 38410 38422 15300
subst 11611 38411 38374 38417 38423
refl 32015
law 38425
subst 38409 561 38374 38424 38426
subst 38373 38376 38363 38407 38427
subst 38372 32015 38363 38428 38426
refl 38365
law 38430
subst 38371 38363 32015 38429 38431
+ 38345 38356
s 38433
+ 38347 38359
s 38435
= 38436 193
= 1 38367
* 38366 1
* 33975 1
* 32297 1
+ 38440 38441
= 38439 38442
+ 38315 5
* 38444 1
* 38315 1
+ 38446 59
= 38445 38447
all 38448
spec 80 30802 3732
spec 38449 513 38450
spec 38443 38336 38451
refl 38364
law 38453
subst 38438 38364 38433 38452 38454
refl 38434
law 38456
subst 38437 38433 38364 38455 38457
addS 38345 38356
law 38459
subst 38362 38434 38365 38458 38460
subst 38362 38365 38341 38432 38461
+ 38347 193
= 38354 38463
= 1 38359
= 38359 1
* 168 38334
* 512 38335
* 38467 38468
* 519 38326
* 1 38470
= 38471 38352
* 222 38325
= 1 38473
= 38473 1
* 168 5
* 222 38476
* 222 17
* 561 38478
= 38479 571
refl 38477
law 38481
subst 38480 38476 512 3732 38482
+ 37987 36319
+ 36343 38484
+ 5 38485
= 1 38479
= 38479 1
+ 5 36343
* 29333 38489
* 11557 36326
= 38491 1
+ 38489 38484
+ 36326 1
+ 17 37685
= 38494 38495
spec 35632 36343 35633
spec 38496 38484 38497
* 51 38489
* 112 38489
+ 38499 38500
* 51 36326
* 127 36326
+ 38502 38503
= 38504 1
+ 38489 38500
+ 36326 38503
= 38507 38494
= 38503 1
+ 36319 37987
+ 1 36344
= 37657 38511
spec 15 36319 3732
spec 38512 37987 38513
* 112 36343
+ 148 38515
* 127 36321
+ 146 38517
= 38518 1
+ 36319 38515
+ 36344 38517
= 38521 37657
= 38517 1
* 5 348
* 17 36314
= 38525 70
refl 38524
law 38527
subst 38526 348 36321 36720 38528
* 36319 17
* 36344 1
* 17 36190
= 38531 38532
spec 37721 112 37722
spec 38533 17 38534
* 148 17
* 146 112
= 38537 36815
refl 38536
law 38539
subst 38538 148 36319 37056 38540
= 1 38537
* 146 1
* 127 70
= 38543 38544
spec 37031 5 37032
spec 38545 17 38546
subst 38542 38536 38515 38547 38540
subst 38523 38536 38530 38541 38548
subst 38523 38530 38524 38535 38549
subst 38523 38524 37987 38529 38550
refl 38520
law 38552
subst 38522 38515 37987 38551 38553
+ 1 38517
= 38518 38555
refl 38516
law 38557
subst 38556 148 36319 37056 38558
subst 38519 38520 38510 38554 38559
* 127 25
+ 146 36190
= 38561 38562
* 364 8
+ 36192 35881
= 38564 38565
all 38566
spec 74 112 3732
spec 38567 5 38568
spec 38563 36343 38569
subst 38509 38516 38510 38560 38570
subst 38509 38510 38484 38514 38571
refl 38506
law 38573
subst 38508 38500 38484 38572 38574
+ 1 38503
= 38504 38576
= 38502 1
* 51 36343
+ 27286 38579
+ 35263 37102
= 38581 1
+ 5 38579
+ 17 37102
= 38584 25
spec 56 36343 3732
refl 38583
law 38587
subst 38585 38579 36343 38586 38588
+ 1 37102
= 38581 38590
refl 38580
law 38592
subst 38591 27286 5 37116 38593
subst 38582 38583 38489 38589 38594
spec 37123 36343 37124
subst 38578 38580 38489 38595 38596
refl 38501
law 38598
subst 38577 38499 38489 38597 38599
subst 38505 38506 38493 38575 38600
spec 37218 38489 37219
subst 38492 38501 38493 38601 38602
subst 38492 38493 38486 38498 38603
* 29333 38476
* 11557 38478
= 38606 37216
= 38478 1
* 38207 5
* 29333 17
= 38610 1
+ 27286 69
+ 35263 348
= 38613 1
+ 5 69
+ 17 348
= 38616 25
refl 38615
law 38618
subst 38617 69 36343 37888 38619
= 38613 38012
refl 38612
law 38622
subst 38621 27286 5 37116 38623
subst 38614 38615 38489 38620 38624
= 37197 37200
spec 27309 17 27310
spec 38626 5 38627
subst 38611 38612 38489 38625 38628
= 38478 37625
= 222 1
spec 33541 51 33542
= 1 29433
= 29433 1
= 29441 193
add0 17
law 38636
refl 38230
law 38638
subst 38635 38229 17 38637 38639
addS 17 0
law 38641
subst 38634 38230 168 38640 38642
refl 38224
law 38644
subst 38633 38224 168 38643 38645
subst 38631 38224 38207 38632 38646
refl 38476
law 38648
subst 38630 168 38207 38647 38649
subst 38608 38609 38489 38629 38650
refl 38605
law 38652
subst 38607 38476 38489 38651 38653
* 1 38478
= 38479 38655
subst 38656 222 29333 29454 38482
subst 38488 38605 38490 38654 38657
subst 38488 38490 38486 38604 38658
subst 38487 38477 38486 38659 38482
+ 5 36319
* 38207 38661
+ 17 36344
* 29333 38663
= 38664 1
+ 36343 37987
+ 38661 38666
+ 36321 38086
+ 38663 38668
= 38669 1
+ 36319 38666
+ 5 38671
+ 36344 38668
+ 17 38673
= 38674 25
= 38673 1
+ 36343 38510
+ 36344 38086
+ 36321 38678
= 38679 37685
refl 38677
law 38681
subst 38680 38510 38484 38514 38682
+ 36344 37685
+ 36321 37657
= 38684 38685
+ 36459 8
+ 36459 1
+ 5 38688
= 38687 38689
all 38690
spec 34 36319 3732
spec 38691 36343 38692
spec 38686 37987 38693
subst 38676 38677 38485 38683 38694
refl 38672
law 38696
subst 38675 38671 38485 38695 38697
+ 38663 1
+ 17 37657
= 38699 38700
spec 35632 36319 35633
spec 38701 38666 38702
subst 38670 38672 38486 38698 38703
* 51 38661
* 17 38661
+ 38705 38706
* 51 38663
* 112 38663
+ 38708 38709
= 38710 1
+ 38661 38706
+ 38663 38709
= 38713 38699
= 38709 1
+ 69 38122
* 112 36344
+ 348 38717
= 38718 1
+ 36343 38122
+ 36321 38717
= 38721 37685
= 38717 1
* 36343 112
spec 37759 112 37760
* 348 127
= 38726 29219
refl 38132
law 38728
subst 38727 69 36343 37888 38729
= 1 38726
spec 38030 112 38031
subst 38731 38132 38122 38732 38729
subst 38723 38132 38724 38730 38733
subst 38723 38724 37987 38725 38734
refl 38720
law 38736
subst 38722 38122 37987 38735 38737
+ 1 38717
= 38718 38739
refl 38716
law 38741
subst 38740 69 36343 37888 38742
subst 38719 38720 38666 38738 38743
* 112 25
+ 348 292
= 38745 38746
spec 36546 5 36547
spec 38747 36319 38748
subst 38715 38716 38666 38744 38749
refl 38712
law 38751
subst 38714 38706 38666 38750 38752
+ 1 38709
= 38710 38754
= 38708 1
+ 27286 37795
* 51 36344
+ 35263 38758
= 38759 1
+ 5 37795
+ 17 38758
= 38762 25
spec 56 36319 3732
refl 38761
law 38765
subst 38763 37795 36319 38764 38766
+ 1 38758
= 38759 38768
refl 38757
law 38770
subst 38769 27286 5 37116 38771
subst 38760 38761 38661 38767 38772
spec 37123 36319 37124
subst 38756 38757 38661 38773 38774
refl 38707
law 38776
subst 38755 38705 38661 38775 38777
subst 38711 38712 38667 38753 38778
spec 38626 38661 38627
subst 38665 38707 38667 38779 38780
subst 38665 38667 38486 38704 38781
* 38207 38334
* 29333 38325
= 38784 37197
= 38325 1
* 29333 5
* 11557 17
= 38788 1
+ 27286 148
+ 35263 146
= 38791 1
+ 5 148
+ 17 146
= 38794 25
refl 38793
law 38796
subst 38795 148 36319 37056 38797
+ 1 146
= 38791 38799
refl 38790
law 38801
subst 38800 27286 5 37116 38802
subst 38792 38793 38661 38798 38803
spec 37218 5 37219
subst 38789 38790 38661 38804 38805
= 38325 37625
refl 38334
law 38808
subst 38807 222 29333 29454 38809
subst 38786 38787 38661 38806 38810
refl 38783
law 38812
subst 38785 38334 38661 38811 38813
* 1 38325
= 38473 38815
refl 38467
law 38817
subst 38816 168 38207 38647 38818
subst 38475 38783 38662 38814 38819
subst 38475 38662 38486 38782 38820
subst 38475 38486 38477 38660 38821
subst 38475 38477 30801 38483 38822
subst 38474 38467 30801 38823 38818
* 33974 1
= 38825 38352
= 1 38470
= 38470 1
* 512 222
* 38829 30801
* 519 561
* 38831 33974
* 1 33974
= 38832 38833
* 519 1
= 38835 27577
spec 66 512 3732
spec 38836 222 38837
refl 38830
law 38839
subst 38834 38829 30801 38838 38840
= 1 38832
* 38831 1
* 519 571
= 38843 38844
* 690 5
* 38846 1
* 690 59
= 38847 38848
all 38849
spec 86 512 3732
spec 38850 222 38851
spec 38845 30801 38852
subst 38842 38830 38468 38853 38840
subst 38828 38830 38292 38841 38854
refl 38468
law 38856
subst 38827 38468 38292 38855 38857
refl 38293
law 38859
subst 38826 38292 38468 38858 38860
subst 38472 30801 38467 38824 38861
* 38325 1
* 32297 38863
* 38473 38835
= 38864 38865
* 32949 59
* 690 1
* 568 38868
= 38867 38869
all 38870
* 34542 59
* 33243 70
= 38872 38873
all 38874
all 38875
spec 354 168 3732
spec 38876 512 38877
spec 38871 38334 38878
spec 38866 38335 38879
subst 38466 38469 38293 38862 38880
refl 38356
law 38882
subst 38465 38356 38293 38881 38883
refl 38350
law 38885
subst 38464 38293 38356 38884 38886
subst 38355 38358 38341 38462 38887
+ 38347 1
= 38348 38889
refl 38346
law 38891
subst 38890 38291 38294 3732 38892
subst 38349 38350 38341 38888 38893
+ 38327 1
* 33975 38895
+ 38347 38440
= 38896 38897
* 38315 8
+ 38316 38446
= 38899 38900
all 38901
spec 74 30802 3732
spec 38902 38336 38903
spec 38898 1 38904
subst 38344 38346 38341 38894 38905
mp 38342 38343 38906
intro 38907
mp 38333 38338 38908
intro 38909
mp 38324 3732 38910
intro 38911
gen 38912
mp 38297 38313 38913
intro 38914
dne 38915
mp 38290 3732 38916
intro 38917
gen 38918
mp 38190 38281 38919
intro 38920
dne 38921
mp 38187 3732 38922
intro 38923
gen 38924
mp 378 3732 38925
intro 38926
dne 38927
intro 38928
intro 38929
intro 38930
intro 38931
gen 38932
gen 38933
gen 38934
gen 38935
mp 401 38177 38936
intro 38937
* 36314 69
= 38939 1
* 112 83
* 112 69
* 127 38942
= 38943 1
* 112 36648
* 146 148
= 1 38946
spec 38545 70 38546
refl 350
law 38949
subst 38947 350 38945 38948 38950
= 38943 36190
= 38942 1
* 17 148
= 1 38954
= 38954 1
= 38954 70
refl 36648
law 38958
subst 38957 70 37625 37745 38959
subst 38956 38120 37983 38141 38960
subst 38955 36648 37983 38961 38959
* 17 64
= 38515 1
* 1 69
= 38524 59
refl 38965
law 38967
subst 38966 69 36343 37888 38968
* 37625 5
spec 37737 5 37738
* 70 5
= 38536 37625
refl 38972
law 38974
subst 38973 70 37625 37745 38975
= 1 38536
spec 37720 5 37750
subst 38977 38972 38963 38978 38975
subst 38964 38972 38970 38976 38979
subst 38964 38970 38965 38971 38980
subst 38964 38965 37983 38969 38981
= 38942 292
refl 83
law 38984
subst 38983 59 64 37713 38985
subst 38953 38963 37983 38982 38986
subst 38953 37983 36648 38962 38987
refl 38941
law 38989
subst 38952 83 36648 38988 38990
subst 38944 38945 350 38951 38991
spec 37030 59 37033
subst 38940 38941 350 38992 38993
gen 38994
gen 38995
gen 38996
gen 38997
mp 355 38938 38998
intro 38999
spec 337 1 3732
mp 283 39001 3732
* 168 1
* 17 37622
s 39004
= 39003 39005
imp 39006 89
all 39007
imp 39008 89
s 59
* 6 39010
= 39011 341
spec 39007 39010 3732
s 64
* 193 39014
* 1 1
* 1 39016
s 39017
= 39015 39018
subst 17769 5 193 3732 17771
s 6
* 6 5
s 39022
* 39021 39023
= 39024 1
+ 39016 39017
+ 39016 39026
+ 39016 39027
+ 1 39028
+ 1 39029
+ 1 39030
+ 51 39031
+ 51 39032
* 193 193
* 193 39034
s 39035
* 6 6
* 6 39037
s 39038
= 1 39039
= 39039 1
+ 39032 51
+ 339 340
+ 339 39043
+ 339 39044
+ 5 39045
+ 5 39046
+ 5 39047
+ 51 39048
+ 39049 51
= 39050 1
+ 39031 51
+ 51 39052
+ 39048 51
+ 51 39054
= 39055 216
= 39054 1
+ 51 39030
+ 1 39058
spec 37153 39030 37155
+ 39030 51
+ 1 39061
+ 39047 51
+ 5 39063
= 39064 8
= 39063 1
+ 51 39029
+ 1 39067
spec 37153 39029 37155
+ 39029 51
+ 1 39070
+ 39046 51
+ 5 39072
= 39073 8
= 39072 1
+ 51 39028
+ 1 39076
spec 37153 39028 37155
+ 39028 51
+ 1 39079
+ 39045 51
+ 5 39081
= 39082 8
= 39081 1
+ 51 39027
+ 39016 39085
+ 339 216
+ 339 1
+ 51 39088
= 39087 39089
+ 37622 8
+ 37622 1
+ 5 39092
= 39091 39093
all 39094
spec 34 39016 3732
spec 39095 51 39096
spec 39090 39027 39097
+ 39027 51
+ 39016 39099
+ 39044 51
+ 339 39101
= 39102 39088
= 39101 1
+ 51 39026
+ 39016 39105
spec 39090 39026 39097
+ 39026 51
+ 39016 39108
+ 39043 51
+ 339 39110
= 39111 39088
= 39110 1
+ 51 39017
+ 39016 39114
spec 39090 39017 39097
+ 39017 51
+ 39016 39117
+ 340 51
+ 339 39119
= 39120 39088
+ 340 1
+ 1 340
= 39122 39123
spec 15 39017 3732
spec 39124 51 39125
refl 39118
law 39127
subst 39121 39117 39114 39126 39128
+ 39043 1
+ 339 39122
= 39130 39131
+ 37622 5
+ 39133 1
= 39134 39091
all 39135
spec 23 39016 3732
spec 39136 39017 39137
spec 39132 51 39138
subst 39113 39118 39115 39129 39139
subst 39113 39115 39105 39116 39140
refl 39109
law 39142
subst 39112 39108 39105 39141 39143
+ 39044 1
+ 339 39130
= 39145 39146
spec 39136 39026 39137
spec 39147 51 39148
subst 39104 39109 39106 39144 39149
subst 39104 39106 39085 39107 39150
refl 39100
law 39152
subst 39103 39099 39085 39151 39153
+ 39045 1
+ 339 39145
= 39155 39156
spec 39136 39027 39137
spec 39157 51 39158
subst 39084 39100 39086 39154 39159
subst 39084 39086 39076 39098 39160
refl 39080
law 39162
subst 39083 39079 39076 39161 39163
+ 39046 1
+ 5 39155
= 39165 39166
spec 22 39028 35675
spec 39167 51 39168
subst 39075 39080 39077 39164 39169
subst 39075 39077 39067 39078 39170
refl 39071
law 39172
subst 39074 39070 39067 39171 39173
+ 39047 1
+ 5 39165
= 39175 39176
spec 22 39029 35675
spec 39177 51 39178
subst 39066 39071 39068 39174 39179
subst 39066 39068 39058 39069 39180
refl 39062
law 39182
subst 39065 39061 39058 39181 39183
+ 39048 1
+ 5 39175
= 39185 39186
spec 22 39030 35675
spec 39187 51 39188
subst 39057 39062 39059 39184 39189
subst 39057 39059 39032 39060 39190
refl 39053
law 39192
subst 39056 39052 39032 39191 39193
+ 39049 1
+ 51 39185
= 39195 39196
spec 11603 39031 11604
spec 39197 51 39198
subst 39051 39053 39033 39194 39199
s 39032
= 1 39050
+ 39032 0
s 39203
+ 39049 0
s 39205
= 39206 193
add0 39032
law 39208
refl 39204
law 39210
subst 39207 39203 39032 39209 39211
addS 39032 0
law 39213
subst 39051 39204 39201 39212 39214
refl 39042
law 39216
subst 39202 39042 39201 39215 39217
= 39039 193
= 39038 1
+ 1 39016
+ 1 39221
+ 51 39222
* 216 39223
+ 5 339
+ 5 39225
+ 51 39226
* 11599 39227
= 39228 1
+ 1 39027
+ 39223 39230
+ 5 39044
+ 39227 39232
= 39233 1
+ 39222 39230
+ 51 39235
+ 39226 39232
+ 51 39237
= 39238 216
= 39237 1
+ 39221 39230
+ 1 39241
+ 39225 39232
+ 5 39243
= 39244 8
= 39243 1
+ 39016 39230
+ 1 39247
+ 339 39232
+ 5 39249
= 39250 8
+ 339 8
+ 5 39088
= 39252 39253
spec 39095 1 39096
spec 39254 39027 39255
refl 39248
law 39257
subst 39251 39247 39029 39256 39258
+ 39225 1
= 39260 39253
spec 22 39016 35675
spec 39261 39230 39262
subst 39246 39248 39030 39259 39263
refl 39242
law 39265
subst 39245 39241 39030 39264 39266
+ 39226 1
+ 5 39260
= 39268 39269
spec 22 39221 35675
spec 39270 39230 39271
subst 39240 39242 39031 39267 39272
refl 39236
law 39274
subst 39239 39235 39031 39273 39275
+ 39227 1
+ 51 39268
= 39277 39278
spec 11603 39222 11604
spec 39279 39230 39280
subst 39234 39236 39032 39276 39281
* 51 39223
* 1 39223
+ 39283 39284
* 51 39227
* 5 39227
+ 39286 39287
= 39288 1
+ 39223 39284
+ 39227 39287
= 39291 39277
= 39287 1
* 1 39222
+ 52 39294
* 5 39226
+ 35726 39296
= 39297 1
+ 1 39294
+ 5 39296
= 39300 8
= 39296 1
* 1 39221
+ 39016 39303
* 5 39225
+ 339 39305
= 39306 39088
* 5 8
+ 339 59
= 39308 39309
spec 73 1 35780
spec 39310 39016 39311
refl 39304
law 39313
subst 39307 39303 39026 39312 39314
spec 39310 39221 39311
subst 39302 39304 39027 39315 39316
refl 39299
law 39318
subst 39301 39294 39027 39317 39319
+ 1 39296
= 39297 39321
refl 39295
law 39323
subst 39322 52 1 35788 39324
subst 39298 39299 39230 39320 39325
spec 35795 39222 35796
subst 39293 39295 39230 39326 39327
refl 39290
law 39329
subst 39292 39284 39230 39328 39330
+ 1 39287
= 39288 39332
= 39286 1
* 51 39222
+ 27733 39335
* 51 39226
+ 27733 39337
= 39338 1
+ 51 39335
+ 51 39337
= 39341 216
= 39337 1
* 51 39221
+ 55 39344
* 51 39225
+ 27286 39346
= 39347 1
+ 1 39344
+ 5 39346
= 39350 8
= 39346 1
* 51 39016
+ 55 39353
* 51 339
+ 27286 39355
= 39356 1
+ 1 39353
+ 5 39355
= 39359 8
spec 56 39016 3732
refl 39358
law 39362
subst 39360 39353 39016 39361 39363
+ 1 39355
= 39356 39365
refl 39354
law 39367
subst 39366 55 1 36249 39368
subst 39357 39358 39221 39364 39369
spec 27289 1 27290
spec 27288 39016 39371
subst 39352 39354 39221 39370 39372
refl 39349
law 39374
subst 39351 39344 39221 39373 39375
+ 1 39346
= 39347 39377
refl 39345
law 39379
subst 39378 55 1 36249 39380
subst 39348 39349 39222 39376 39381
spec 27288 39221 39371
subst 39343 39345 39222 39382 39383
refl 39340
law 39385
subst 39342 39335 39222 39384 39386
+ 1 39337
= 39338 39388
refl 39336
law 39390
subst 39389 27733 51 27744 39391
subst 39339 39340 39223 39387 39392
spec 27751 39222 27752
subst 39334 39336 39223 39393 39394
refl 39285
law 39396
subst 39333 39283 39223 39395 39397
subst 39289 39290 39231 39331 39398
spec 27309 1 27310
spec 27308 39223 39400
subst 39229 39285 39231 39399 39401
subst 39229 39231 39032 39282 39402
* 216 39034
* 11599 39037
= 39405 27306
= 39037 1
* 216 216
* 11599 11599
= 39409 1
+ 216 39221
spec 11602 39221 38250
* 1 216
+ 27749 39413
* 51 11599
* 5 11599
+ 39415 39416
= 39417 1
+ 216 39413
+ 11599 39416
= 39420 11600
= 39416 1
+ 52 39016
+ 35726 339
+ 1 339
= 39424 39425
refl 39423
law 39427
subst 39426 52 1 35788 39428
spec 35795 1 35796
subst 39422 39423 39221 39429 39430
refl 39419
law 39432
subst 39421 39413 39221 39431 39433
+ 1 39416
= 39417 39435
= 39415 1
+ 27733 27286
= 39438 1
+ 51 55
+ 51 27286
= 39441 216
refl 39440
law 39443
subst 39442 55 1 36249 39444
+ 1 27286
= 39438 39446
refl 27750
law 39448
subst 39447 27733 51 27744 39449
subst 39439 39440 216 39445 39450
spec 27751 1 27752
subst 39437 27750 216 39451 39452
refl 39414
law 39454
subst 39436 27749 216 39453 39455
subst 39418 39419 39411 39434 39456
spec 27308 216 39400
subst 39410 39414 39411 39457 39458
subst 39410 39411 39223 39412 39459
* 216 193
* 11599 6
= 39462 27306
refl 39461
law 39464
subst 39463 193 216 38270 39465
* 1 6
= 39037 39467
refl 39034
law 39469
subst 39468 193 216 38270 39470
subst 39407 39461 39408 39466 39471
subst 39407 39408 39223 39460 39472
refl 39404
law 39474
subst 39406 39034 39223 39473 39475
* 1 39037
= 39038 39477
refl 39035
law 39479
subst 39478 193 216 38270 39480
subst 39220 39404 39224 39476 39481
subst 39220 39224 39032 39403 39482
refl 39036
law 39484
subst 39219 39035 39032 39483 39485
subst 39041 39201 39042 39218 39486
subst 39041 39042 39033 39200 39487
subst 39040 39036 39033 39488 39485
+ 51 39221
* 27342 39490
+ 51 11599
+ 51 39225
* 39492 39493
= 39494 1
+ 1 39230
+ 51 39496
+ 39490 39497
+ 5 39232
+ 51 39499
+ 39493 39500
= 39501 1
+ 39221 39497
+ 51 39503
+ 39225 39500
+ 51 39505
= 39506 216
= 39505 1
+ 39016 39497
+ 1 39509
+ 339 39500
+ 5 39511
= 39512 8
= 39511 1
+ 39016 39496
+ 51 39515
+ 339 39499
+ 51 39517
= 39518 216
= 39517 1
spec 39254 39230 39255
subst 39520 39248 39030 39259 39521
refl 39516
law 39523
subst 39519 39515 39030 39522 39524
spec 39090 39496 39097
subst 39514 39516 39058 39525 39526
refl 39510
law 39528
subst 39513 39509 39058 39527 39529
spec 39261 39497 39262
subst 39508 39510 39059 39530 39531
subst 39508 39059 39032 39060 39532
refl 39504
law 39534
subst 39507 39503 39032 39533 39535
+ 39493 1
+ 51 39260
= 39537 39538
spec 11603 39221 11604
spec 39539 39497 39540
subst 39502 39504 39033 39536 39541
* 51 39490
* 216 39490
+ 39543 39544
* 51 39493
* 11599 39493
+ 39546 39547
= 39548 1
+ 39490 39544
+ 39493 39547
= 39551 39537
= 39547 1
+ 1 39026
+ 39490 39554
+ 5 39043
+ 39493 39556
= 39557 1
+ 39221 39554
+ 51 39559
+ 39225 39556
+ 51 39561
= 39562 216
= 39561 1
+ 39016 39554
+ 1 39565
+ 339 39556
+ 5 39567
= 39568 8
spec 39254 39026 39255
refl 39566
law 39571
subst 39569 39565 39230 39570 39572
spec 39261 39554 39262
subst 39564 39566 39496 39573 39574
refl 39560
law 39576
subst 39563 39559 39496 39575 39577
spec 39539 39554 39540
subst 39558 39560 39497 39578 39579
* 1 39490
+ 39543 39581
* 5 39493
+ 39546 39583
= 39584 1
+ 39490 39581
+ 39493 39583
= 39587 39537
= 39583 1
+ 52 39303
+ 35726 39305
= 39591 1
+ 1 39303
+ 5 39305
= 39594 8
refl 39593
law 39596
subst 39595 39303 39026 39312 39597
+ 1 39305
= 39591 39599
refl 39590
law 39601
subst 39600 52 1 35788 39602
subst 39592 39593 39554 39598 39603
spec 35795 39221 35796
subst 39589 39590 39554 39604 39605
refl 39586
law 39607
subst 39588 39581 39554 39606 39608
+ 1 39583
= 39584 39610
= 39546 1
+ 27733 39344
+ 27733 39346
= 39614 1
+ 51 39344
+ 51 39346
= 39617 216
refl 39616
law 39619
subst 39618 39344 39221 39373 39620
= 39614 39377
refl 39613
law 39623
subst 39622 27733 51 27744 39624
subst 39615 39616 39490 39621 39625
spec 27751 39221 27752
subst 39612 39613 39490 39626 39627
refl 39582
law 39629
subst 39611 39543 39490 39628 39630
subst 39585 39586 39555 39609 39631
spec 27308 39490 39400
subst 39553 39582 39555 39632 39633
subst 39553 39555 39497 39580 39634
refl 39550
law 39636
subst 39552 39544 39497 39635 39637
+ 1 39547
= 39548 39639
refl 39545
law 39641
subst 39640 39543 39490 39628 39642
subst 39549 39550 39498 39638 39643
* 39492 1
+ 55 27306
= 39645 39646
spec 27309 216 27310
spec 39647 39490 39648
subst 39495 39545 39498 39644 39649
subst 39495 39498 39033 39542 39650
* 193 1
s 39652
* 27342 39653
* 39492 39023
= 39655 39645
= 39023 1
+ 39221 51
+ 39225 51
= 39659 1
+ 51 39016
+ 1 39661
spec 37153 39016 37155
+ 39016 51
+ 1 39664
+ 339 51
+ 5 39666
= 39667 8
= 39088 39425
spec 15 39016 3732
spec 39669 51 39670
refl 39665
law 39672
subst 39668 39664 39661 39671 39673
spec 39261 51 39262
subst 39660 39665 39662 39674 39675
subst 39660 39662 39490 39663 39676
s 39221
= 1 39659
+ 39221 0
s 39680
+ 39225 0
s 39682
= 39683 193
add0 39221
law 39685
refl 39681
law 39687
subst 39684 39680 39221 39686 39688
addS 39221 0
law 39690
subst 39660 39681 39678 39689 39691
refl 39658
law 39693
subst 39679 39658 39678 39692 39694
= 39023 193
= 39022 1
* 216 1
* 11599 5
= 39699 1
+ 55 39016
+ 27286 339
= 39702 39425
refl 39701
law 39704
subst 39703 55 1 36249 39705
spec 27308 1 39400
subst 39700 39701 39221 39706 39707
= 39022 64
refl 39652
law 39710
subst 39709 193 216 38270 39711
subst 39697 39698 39221 39708 39712
refl 39653
law 39714
subst 39696 39652 39221 39713 39715
subst 39657 39678 39658 39695 39716
subst 39657 39658 39490 39677 39717
refl 39654
law 39719
subst 39656 39653 39490 39718 39720
* 1 39023
= 39024 39722
s 193
= 39021 1
+ 216 51
+ 11599 51
= 39727 1
+ 51 28201
+ 51 38222
= 39730 216
refl 39729
law 39732
subst 39731 28201 216 38254 39733
spec 11602 51 38250
subst 39728 39729 27342 39734 39735
s 216
= 1 39727
+ 216 0
s 39739
+ 11599 0
s 39741
= 39742 193
add0 216
law 39744
refl 39740
law 39746
subst 39743 39739 216 39745 39747
addS 216 0
law 39749
subst 39728 39740 39737 39748 39750
refl 39726
law 39752
subst 39738 39726 39737 39751 39753
= 39021 193
refl 39724
law 39756
subst 39755 193 216 38270 39757
subst 39725 39737 39726 39754 39758
subst 39725 39726 27342 39736 39759
* 39724 39653
refl 39761
law 39762
subst 39723 39724 27342 39760 39763
subst 39025 39654 39491 39721 39764
subst 39025 39491 39033 39651 39765
subst 39025 39033 39036 39489 39766
subst 39019 193 5 39020 39767
mp 39012 39013 39768
intro 39769
mp 39009 3732 39770
intro 39771
gen 39772
mp 196 39002 39773
intro 39774
dne 39775
intro 39776
gen 39777
mp 347 39000 39778
intro 39779
spec 198 1 3732
spec 5762 1 5763
mp 283 39782 3732
subst 17308 1 0 3732 17328
mp 5760 39783 39784
intro 39785
mp 192 39781 39786
intro 39787
gen 39788
mp 338 39780 39789
intro 39790
= 8 222
imp 39792 89
all 39793
imp 39794 89
imp 39795 322
imp 283 39796
all 39797
imp 39798 326
imp 39799 89
imp 39800 89
imp 283 39801
imp 39802 89
imp 39803 89
all 39804
imp 39805 89
imp 334 39806
all 39807
= 8 0
imp 39809 89
all 39810
imp 39811 89
imp 39812 322
imp 283 39813
all 39814
imp 39815 200
imp 39816 89
imp 39817 89
imp 283 39818
imp 39819 89
imp 39820 89
all 39821
imp 39822 89
ind 334
= 59 168
imp 39825 89
all 39826
imp 39827 89
imp 39812 39828
imp 283 39829
all 39830
imp 102 89
imp 39831 39832
imp 39833 89
imp 39834 89
imp 220 39835
imp 39836 89
spec 39821 193 3732
mp 220 3732 5765
= 216 0
imp 39840 89
all 39841
imp 39842 89
spec 181 0 3732
imp 108 283
imp 279 39845
all 39846
spec 125 51 3732
spec 39847 1 39848
spec 39846 0 39849
mp 283 39850 3732
mp 39812 39851 3732
mp 39843 39844 39852
intro 39853
dne 39854
intro 39855
intro 39856
gen 39857
mp 39831 3732 39858
mp 102 39859 22173
intro 39860
mp 39834 39839 39861
intro 39862
mp 39837 39838 39863
intro 39864
mp 39823 39824 39865
= 8 561
imp 39867 89
all 39868
imp 39869 89
imp 39870 322
imp 283 39871
all 39872
imp 635 89
imp 39873 39874
imp 39875 89
imp 39876 89
imp 283 39877
imp 39878 89
imp 39879 89
all 39880
imp 39881 89
* 5 168
= 216 39883
imp 39884 89
all 39885
imp 39886 89
* 17 222
= 59 39888
imp 39889 89
all 39890
imp 39891 89
imp 39795 39892
imp 283 39893
all 39894
= 113 39883
imp 39896 89
all 39897
imp 39898 89
imp 39899 89
imp 39895 39900
imp 39901 89
imp 39902 89
imp 39887 39903
imp 39904 89
spec 39880 39467 3732
spec 290 1 3732
spec 289 6 39907
mp 283 39908 3732
mp 5777 39909 5779
mp 39887 3732 39910
imp 18209 89
= 70 112
imp 39913 89
all 39914
imp 39915 89
= 70 148
imp 39917 89
all 39918
imp 39919 89
imp 39916 39920
spec 303 1 3732
spec 302 5 39922
spec 39921 168 39923
imp 363 416
imp 283 39925
spec 39926 1 3732
mp 283 39927 3732
spec 305 17 26766
spec 209 168 35040
mp 39795 39930 3732
mp 39912 39931 3732
mp 226 39929 39932
mp 318 39928 39933
mp 322 39924 39934
mp 39892 3732 39935
intro 39936
= 64 39883
spec 39890 5 3732
= 37625 39888
subst 17308 1 168 3732 17328
* 1 222
= 227 39942
spec 66 168 3732
spec 39943 5 39944
subst 39940 168 1 39941 39945
mp 39938 39939 39946
intro 39947
mp 39892 3732 39948
intro 39949
mp 39912 39937 39950
intro 39951
dne 39952
intro 39953
intro 39954
gen 39955
mp 39895 3732 39956
= 8 39883
imp 39958 89
all 39959
imp 39960 89
spec 33533 1 33534
spec 35203 39467 39962
mp 121 39963 3732
spec 313 1 3732
spec 312 6 39965
mp 5777 39966 5779
mp 39961 39964 39967
mp 39899 39957 39968
intro 39969
mp 39902 39911 39970
intro 39971
mp 39905 39906 39972
intro 39973
intro 39974
mp 121 3732 3732
intro 39976
intro 39977
mp 327 3732 39978
intro 39979
dne 39980
mp 121 39975 39981
intro 39982
mp 325 3732 3732
intro 39984
intro 39985
mp 327 3732 39986
intro 39987
dne 39988
mp 325 39983 39989
intro 39990
mp 328 3732 3732
intro 39992
intro 39993
mp 330 3732 39994
intro 39995
dne 39996
mp 328 39991 39997
intro 39998
mp 330 3732 33706
intro 40000
dne 40001
mp 283 39999 40002
intro 40003
mp 331 40004 3732
mp 39882 3732 40005
intro 40006
gen 40007
mp 333 3732 40008
intro 40009
dne 40010
intro 40011
gen 40012
mp 39808 39866 40013
gen 40014
mp 336 39791 40015
intro 40016
+ 35729 1
= 40018 69
imp 40019 89
all 40020
imp 40021 89
= 25 35729
imp 40023 89
all 40024
imp 40025 89
= 113 36532
imp 40027 89
all 40028
imp 40029 89
+ 36532 1
= 40031 5
imp 40032 89
all 40033
imp 40034 89
imp 40035 121
imp 40030 40036
spec 35204 35726 35205
spec 40037 59 40038
= 5 35726
spec 35047 35726 35048
= 1 35729
refl 35726
law 40043
subst 40042 35726 5 35752 40044
mp 40040 40041 40045
mp 40026 40039 40046
= 40031 148
imp 40048 89
all 40049
imp 40050 89
imp 283 40051
imp 37328 40052
= 147 36543
imp 40054 89
all 40055
imp 40056 89
imp 108 40057
imp 35244 40058
all 40059
= 11613 112
imp 40061 89
all 40062
imp 40063 89
* 364 17
+ 40065 1
= 40066 148
imp 40067 89
all 40068
imp 40069 89
imp 108 40070
imp 40064 40071
all 40072
all 40073
spec 157 5 3732
spec 40074 5 40075
spec 40060 51 40076
spec 40053 1 40077
mp 33737 40078 33739
mp 283 40079 3732
mp 40022 40047 40080
intro 40081
gen 40082
gen 40083
mp 314 40017 40084
intro 40085
+ 38224 1
= 40087 38222
imp 40088 89
all 40089
imp 40090 89
= 36411 18
imp 40092 89
all 40093
imp 40094 89
imp 40095 35201
all 40096
spec 166 5 3732
spec 40097 1 40098
spec 164 51 40099
= 169 38222
imp 40101 89
all 40102
imp 40103 89
= 40087 168
imp 40105 89
all 40106
imp 40107 89
+ 29433 1
= 40109 222
imp 40110 89
all 40111
imp 40112 89
= 40109 5
imp 40114 89
all 40115
imp 40116 89
imp 15723 40117
imp 40113 40118
+ 11612 1
= 40120 17
imp 40121 89
all 40122
imp 40123 89
= 40120 5
imp 40125 89
all 40126
imp 40127 89
imp 108 40128
imp 40124 40129
all 40130
spec 125 38222 3732
spec 40131 6 40132
spec 40119 28201 40133
= 38222 6
imp 38226 40117
spec 110 38222 3732
spec 40136 6 40137
subst 18209 6 11599 38243 26774
subst 38226 11599 6 40139 38223
mp 40135 40138 40140
mp 40108 40134 40141
= 7 38222
imp 40143 89
all 40144
imp 40145 89
= 665 168
imp 40147 89
all 40148
imp 40149 89
imp 186 15723
imp 40150 40151
spec 30852 193 30853
spec 40152 28201 40153
mp 173 40154 3732
= 193 28201
spec 26770 28201 26771
subst 38255 28201 216 38254 38268
subst 26769 216 28201 40158 38270
mp 40156 40157 40159
mp 40146 40155 40160
mp 40104 40142 40161
mp 40091 40100 40162
intro 40163
gen 40164
gen 40165
mp 307 40086 40166
intro 40167
= 36190 348
imp 40169 89
all 40170
imp 40171 89
* 112 64
= 40173 69
spec 40170 64 3732
* 127 36343
= 40176 1
* 292 5
* 36543 17
= 40179 37625
refl 40178
law 40181
subst 40180 292 17 3732 40182
= 1 40179
spec 37031 1 37032
spec 36578 5 40185
subst 40184 40178 40173 40186 40182
subst 40177 40178 69 40183 40187
mp 40174 40175 40188
intro 40189
mp 40172 3732 40190
intro 40191
gen 40192
mp 295 3732 40193
intro 40194
dne 40195
intro 40196
gen 40197
gen 40198
gen 40199
mp 304 40168 40200
intro 40201
+ 27733 1
= 40203 69
imp 40204 89
all 40205
imp 40206 89
= 216 27733
imp 40208 89
all 40209
imp 40210 89
= 40203 5
imp 40212 89
all 40213
imp 40214 89
imp 40215 283
imp 40211 40216
spec 39847 27733 39848
spec 40217 59 40218
= 51 27733
= 51 1
imp 40221 283
spec 110 51 3732
spec 40222 27733 40223
= 1 27733
refl 27733
law 40226
subst 40225 27733 51 27744 40227
mp 40220 40224 40228
mp 40211 40219 40229
= 40203 148
imp 40231 89
all 40232
imp 40233 89
imp 283 40234
imp 493 40235
= 35264 36543
imp 40237 89
all 40238
imp 40239 89
imp 108 40240
imp 359 40241
all 40242
spec 35279 5 35280
spec 40243 51 40244
spec 40236 1 40245
mp 279 40246 3732
mp 283 40247 3732
mp 40207 40230 40248
intro 40249
intro 40250
gen 40251
gen 40252
mp 291 40202 40253
intro 40254
imp 255 89
all 40256
= 34346 17
imp 40258 89
all 40259
imp 40260 89
imp 40261 89
imp 616 40262
imp 40263 89
imp 40264 89
all 40265
imp 40266 89
* 193 5
spec 239 40268 3732
spec 40267 17 40269
imp 624 89
all 40271
imp 40272 89
spec 40271 1 3732
imp 34353 624
* 381 1
+ 40276 5
= 40277 512
imp 40278 89
all 40279
imp 40280 89
imp 40281 89
imp 2387 40282
imp 40283 89
imp 40284 2396
all 40285
= 248 519
imp 40287 89
all 40288
imp 40289 89
imp 40290 89
imp 246 40291
imp 40292 89
= 519 257
imp 40294 89
all 40295
imp 40296 89
imp 40297 89
imp 246 40298
imp 40299 89
imp 40293 40300
all 40301
all 40302
spec 268 112 3732
spec 40303 17 40304
spec 40286 5 40305
spec 40275 1 40306
mp 255 40307 3732
mp 264 40274 40308
intro 40309
mp 40273 3732 40310
intro 40311
gen 40312
mp 40257 40270 40313
intro 40314
dne 40315
gen 40316
gen 40317
gen 40318
mp 275 40255 40319
intro 40320
mp 254 3732 34485
intro 40322
dne 40323
mp 246 3732 40324
mp 252 3732 3732
intro 40326
intro 40327
mp 254 3732 40328
intro 40329
dne 40330
spec 464 1 3732
= 1 34498
subst 40333 248 127 3732 34509
subst 22906 248 257 34510 40334
mp 258 40332 40335
intro 40336
mp 466 3732 40337
intro 40338
gen 40339
mp 251 40331 40340
intro 40341
dne 40342
mp 261 40325 40343
intro 40344
intro 40345
gen 40346
gen 40347
gen 40348
gen 40349
mp 269 40321 40350
intro 40351
= 228 168
imp 40353 89
all 40354
imp 40355 89
imp 40356 89
imp 226 40357
imp 40358 89
imp 40359 89
all 40360
imp 40361 89
imp 238 40362
all 40363
+ 39003 5
= 40365 0
imp 40366 89
all 40367
imp 40368 89
imp 40369 89
imp 15335 40370
imp 40371 89
imp 40372 89
all 40373
imp 40374 89
ind 238
+ 58 0
= 40377 0
imp 40378 89
all 40379
imp 40380 89
imp 40381 89
imp 220 40382
imp 40383 89
spec 40373 0 3732
* 193 0
+ 40386 0
= 40387 0
spec 40379 0 3732
* 6 0
+ 40390 0
= 40391 1
mul0 193
law 40393
add0 40386
law 40395
subst 40392 40386 0 40394 40396
mp 40388 40389 40397
intro 40398
mp 40381 39839 40399
intro 40400
mp 40384 40385 40401
intro 40402
mp 40375 40376 40403
+ 571 5
= 40405 222
imp 40406 89
all 40407
imp 40408 89
imp 40409 89
imp 6508 40410
imp 40411 89
imp 40412 89
all 40413
imp 40414 89
mp 232 3732 3732
intro 40416
intro 40417
mp 234 3732 40418
intro 40419
dne 40420
+ 34545 5
= 40422 561
imp 40423 89
all 40424
imp 40425 89
imp 40426 89
imp 6539 40427
imp 40428 89
imp 40429 89
all 40430
imp 40431 89
= 6 222
imp 40433 89
s 168
+ 40435 1
= 40436 561
imp 40437 89
all 40438
imp 40439 89
+ 571 168
= 40441 222
imp 40442 89
all 40443
imp 40444 89
imp 40445 89
imp 40440 40446
imp 40447 89
spec 40430 6 3732
imp 26759 89
= 3791 5
imp 40451 89
all 40452
imp 40453 89
imp 40450 40454
imp 15723 40455
spec 210 6 3732
spec 40456 222 40457
mp 16355 40458 3732
mp 40434 40459 3732
mp 40440 3732 40460
+ 227 6
= 40462 168
spec 40443 1 3732
+ 568 168
= 40465 1
s 228
s 34531
= 40468 193
refl 40467
law 40470
subst 40469 228 17 3732 40471
addS 227 5
law 40473
subst 40466 40467 168 40472 40474
mp 40463 40464 40475
intro 40476
mp 40445 40461 40477
intro 40478
mp 40448 40449 40479
intro 40480
mp 40432 3732 40481
intro 40482
+ 571 0
= 40484 222
imp 40485 89
all 40486
imp 40487 89
imp 40488 89
imp 35252 40489
imp 40490 89
spec 40430 0 3732
spec 220 112 3732
mp 35252 3732 40493
* 222 193
+ 40495 0
= 40496 168
spec 40486 193 3732
+ 34955 0
= 40499 1
+ 227 222
= 34799 1
+ 64 1
+ 64 168
= 40503 40504
= 1 561
subst 18209 6 222 3732 26774
refl 222
law 40508
subst 40506 222 6 40507 40509
+ 58 6
refl 40511
law 40512
subst 40505 6 222 40510 40513
subst 40502 40462 168 40475 40514
mulS 222 1
law 40516
add0 40495
law 40518
subst 40500 40495 40501 40517 40519
subst 40500 40501 168 40515 40520
mp 40497 40498 40521
intro 40522
mp 40488 40494 40523
intro 40524
mp 40491 40492 40525
intro 40526
mp 40432 3732 40527
intro 40528
mp 40434 40483 40529
intro 40530
dne 40531
mp 40432 3732 40532
intro 40533
gen 40534
mp 231 40421 40535
intro 40536
dne 40537
intro 40538
mp 234 3732 34688
intro 40540
dne 40541
mp 226 40539 40542
mp 40415 3732 40543
intro 40544
gen 40545
mp 237 3732 40546
intro 40547
dne 40548
intro 40549
gen 40550
mp 40364 40404 40551
gen 40552
mp 240 40352 40553
intro 40554
imp 97 220
spec 175 0 3732
spec 40556 1 40557
mp 97 40558 37292
gen 40559
mp 221 40555 40560
intro 40561
spec 30852 1 30853
spec 15725 5 40563
spec 32542 1 32543
mp 108 40565 3732
mp 187 40566 3732
mp 186 40564 40567
mp 204 40568 3732
mp 31909 31910 40569
intro 40570
dne 40571
intro 40572
intro 40573
gen 40574
gen 40575
mp 215 40562 40576
intro 40577
mp 192 39781 3732
spec 718 1 3732
= 32828 1
= 1 133
refl 135
law 40583
subst 40582 135 17 3732 40584
subst 20123 17 135 40585 20125
= 32828 128
+ 51 33540
+ 112 193
+ 127 6
= 1 40590
= 40590 1
+ 112 216
+ 127 11599
= 40594 1
+ 51 113
+ 51 33161
= 40597 216
spec 29435 1 29436
refl 40596
law 40600
subst 40598 113 33540 40599 40601
spec 29349 1 29354
subst 40595 40596 40588 40602 40603
= 40590 128
refl 40589
law 40606
subst 40605 193 216 38270 40607
subst 40592 40593 40588 40604 40608
subst 40591 40589 40588 40609 40607
+ 29333 1
+ 11557 5
= 40612 1
spec 29365 1 29366
subst 40613 40596 40588 40602 40614
= 32828 13
refl 665
law 40617
subst 40616 222 29333 29454 40618
subst 40581 40611 40588 40615 40619
subst 40581 40588 40589 40610 40620
subst 40587 193 5 39020 40621
subst 40581 135 17 40586 40622
mp 784 40580 40623
intro 40624
mp 720 3732 40625
intro 40626
gen 40627
mp 196 40579 40628
intro 40629
dne 40630
mp 787 3732 40631
intro 40632
= 112 113
= 1 29440
refl 38229
law 40636
subst 40635 38229 17 38637 40637
subst 40634 0 1 39784 40638
subst 1366 25 5 3732 40639
mp 37 3732 40640
intro 40641
dne 40642
mp 787 3732 40643
intro 40644
mp 192 40633 40645
intro 40646
dne 40647
mp 787 3732 40648
intro 40649
gen 40650
mp 107 3732 40651
intro 40652
dne 40653
intro 40654
intro 40655
gen 40656
gen 40657
mp 211 40578 40658
intro 40659
= 8 168
imp 40661 89
all 40662
imp 40663 89
imp 774 40664
all 40665
imp 206 40666
all 40667
imp 97 89
imp 40669 39812
all 40670
ind 206
mp 97 3732 37292
intro 40673
dne 40674
intro 40675
gen 40676
mp 40671 40672 40677
= 25 222
imp 40679 89
all 40680
imp 40681 89
spec 175 1 3732
spec 174 17 40683
imp 39874 363
spec 40685 1 3732
= 562 6
imp 40687 89
all 40688
imp 40689 89
imp 635 40690
spec 175 17 3732
spec 40691 1 40692
mp 121 40693 3732
subst 30849 193 5 39020 40694
mp 787 3732 40695
intro 40696
mp 326 40686 40697
mp 318 40684 40698
subst 39870 193 5 39020 40699
mp 40682 3732 40700
intro 40701
gen 40702
mp 196 40579 40703
intro 40704
dne 40705
mp 40664 3732 40706
intro 40707
spec 97 6 3732
subst 39795 0 1 39784 40709
mp 40664 3732 40710
intro 40711
mp 192 40708 40712
intro 40713
dne 40714
intro 40715
gen 40716
intro 40717
gen 40718
mp 40668 40678 40719
mp 207 40660 40720
intro 40721
= 193 0
imp 40723 89
imp 1384 89
all 40725
imp 40726 89
imp 40724 40727
imp 198 40728
all 40729
imp 4220 89
imp 4223 89
all 40732
imp 40733 89
imp 40731 40734
ind 198
mp 4220 3732 14991
intro 40737
dne 40738
intro 40739
mp 40735 40736 40740
= 193 193
spec 40725 1 3732
refl 193
law 40744
mp 40742 40743 40745
intro 40746
intro 40747
intro 40748
gen 40749
mp 40730 40741 40750
mp 199 40722 40751
intro 40752
mp 186 40564 3732
spec 110 1 3732
spec 109 5 40755
mp 17308 40756 17772
mp 204 40754 40757
mp 31909 31910 40758
intro 40759
intro 40760
gen 40761
gen 40762
mp 190 40753 40763
intro 40764
nz 1
law 40766
+ 5 193
= 40768 38227
+ 1 6
= 40770 28858
= 6 0
imp 40771 40772
+ 1 168
= 40774 13
= 168 5
imp 40775 40776
all 40777
spec 46 193 3732
spec 40778 0 40779
spec 40773 5 40780
+ 17 6
= 40782 1
= 1 38229
refl 38227
law 40785
subst 40784 38227 5 38233 40786
subst 38206 5 38227 40787 3732
+ 17 11599
= 40789 1
+ 17 216
= 40791 38216
spec 35944 51 35945
spec 40792 1 40793
subst 40790 11601 38203 38214 40794
= 40782 25
refl 40768
law 40797
subst 40796 193 216 38270 40798
subst 40783 37152 38203 40795 40799
subst 40783 38203 7 38248 40800
subst 40783 7 38227 40788 40801
mp 40769 40781 40802
mp 40723 40767 40803
mp 89 3732 40804
intro 40805
gen 40806
mp 179 3732 40807
intro 40808
dne 40809
intro 40810
gen 40811
mp 182 40765 40812
intro 40813
spec 40148 1 3732
= 32822 193
= 1 135
refl 25
law 40818
subst 40817 25 5 3732 40819
subst 17769 5 25 40820 17771
+ 51 42
= 1 778
= 778 1
+ 42 51
+ 5 112
+ 40826 51
= 40827 1
+ 1 38207
spec 37153 17 37155
+ 1 38224
+ 5 29433
= 40832 8
refl 40831
law 40834
subst 40833 38224 38207 38632 40835
+ 40826 1
= 40837 35942
spec 22 17 35675
spec 40838 51 40839
subst 40828 40831 40829 40836 40840
subst 40828 40829 40822 40830 40841
s 42
= 1 40827
+ 42 0
s 40845
+ 40826 0
s 40847
= 40848 193
add0 42
law 40850
refl 40846
law 40852
subst 40849 40845 42 40851 40853
addS 42 0
law 40855
subst 40828 40846 40843 40854 40856
refl 40825
law 40858
subst 40844 40825 40843 40857 40859
= 778 193
spec 33541 1 33542
refl 32883
law 40863
subst 40861 25 42 40862 40864
subst 40824 40843 40825 40860 40865
subst 40824 40825 40822 40842 40866
subst 40823 32883 40822 40867 40864
+ 29333 5
= 40869 1
+ 51 135
= 40871 216
refl 38216
law 40873
subst 40872 25 42 40862 40874
= 40611 40596
spec 11603 17 11604
spec 40876 1 40877
subst 40870 38216 40822 40875 40878
= 32822 13
refl 169
law 40881
subst 40880 168 38207 38647 40882
subst 32888 38215 40822 40879 40883
subst 32888 40822 32883 40868 40884
subst 40816 25 5 40821 40885
mp 170 40815 40886
intro 40887
mp 40150 3732 40888
intro 40889
gen 40890
mp 107 3732 40891
intro 40892
dne 40893
intro 40894
gen 40895
gen 40896
mp 176 40814 40897
intro 40898
spec 130 1 3732
+ 113 5
= 40901 18
= 36411 113
= 33161 112
imp 40903 40904
= 33213 8
= 31806 5
imp 40906 40907
all 40908
spec 40 113 3732
spec 40909 17 40910
spec 40905 5 40911
+ 33161 17
= 40913 1
+ 1 40826
+ 133 5
= 1 40916
= 40916 1
+ 17 127
+ 40919 5
= 40920 1
+ 5 33540
spec 32 112 35960
+ 17 33161
= 40924 25
refl 35942
law 40926
subst 40925 113 33540 40599 40927
+ 40919 1
+ 17 128
= 40929 40930
spec 35632 112 35633
spec 40931 1 40932
subst 40921 35942 40922 40928 40933
subst 40921 40922 40915 40923 40934
= 40916 13
spec 29435 5 29436
refl 159
law 40938
subst 40936 135 40826 40937 40939
subst 40918 40837 40915 40935 40940
subst 40917 159 40915 40941 40939
+ 33540 5
+ 5 127
+ 40944 17
= 40945 1
+ 1 135
+ 5 133
= 40948 8
refl 40947
law 40950
subst 40949 135 40826 40937 40951
+ 40944 1
= 40953 36105
spec 22 112 35675
spec 40954 5 40955
subst 40946 40947 40915 40952 40956
= 40913 42
refl 40901
law 40959
subst 40958 113 33540 40599 40960
subst 40914 40943 40915 40957 40961
subst 40914 40915 159 40942 40962
subst 40914 159 18 3732 40963
mp 40902 40912 40964
mp 114 40900 40965
intro 40966
mp 132 3732 40967
intro 40968
gen 40969
mp 162 3732 40970
intro 40971
dne 40972
intro 40973
gen 40974
gen 40975
gen 40976
mp 167 40899 40977
intro 40978
* 364 112
+ 40980 1
= 40981 146
imp 40982 89
all 40983
imp 40984 89
* 512 127
+ 40986 1
= 40987 40980
imp 40988 89
all 40989
imp 40990 89
+ 36319 36190
+ 40980 40992
= 40993 146
spec 40989 40992 3732
+ 36344 64
+ 40986 40996
= 40997 36815
= 1 812
refl 475
law 41000
subst 40999 475 127 3732 41001
subst 34500 127 475 41002 34502
* 812 5
+ 36344 41004
+ 40986 41005
* 812 1
= 41006 41007
= 1 33161
refl 113
law 41010
subst 41009 113 17 3732 41011
subst 20123 17 113 41012 20125
= 41006 1
+ 36319 36459
+ 27526 41015
+ 64 41016
* 475 113
* 812 33161
= 1 41019
= 41019 1
+ 5 364
* 41022 33540
+ 17 512
* 41024 40944
= 41025 1
+ 64 36319
+ 27526 36459
+ 41027 41028
+ 36343 36344
* 127 512
+ 35575 41031
+ 41030 41032
= 41033 1
+ 36319 41028
+ 64 41035
+ 36344 41032
+ 36343 41037
= 41038 36362
+ 36344 35602
+ 35575 37657
= 41040 41041
spec 38691 27526 38692
spec 41042 36459 41043
refl 41036
law 41045
subst 41039 41035 41016 41044 41046
+ 41030 1
+ 36343 37657
= 41048 41049
spec 36479 36319 36480
spec 41050 41028 41051
subst 41034 41036 41017 41047 41052
* 5 33540
* 364 33540
+ 41054 41055
* 17 40944
* 512 40944
+ 41057 41058
= 41059 1
+ 41027 41055
+ 41030 41058
= 41062 41048
= 41058 1
+ 35881 40980
+ 36164 40986
= 41066 1
+ 27526 40980
+ 35575 40986
= 41069 35602
spec 36171 112 36172
refl 41068
law 41072
subst 41070 40980 36459 41071 41073
+ 1 40986
= 41066 41075
refl 41065
law 41077
subst 41076 35881 27526 36173 41078
subst 41067 41068 41028 41074 41079
* 512 8
+ 36164 36170
= 41081 41082
* 519 8
* 519 5
+ 41085 38835
= 41084 41086
all 41087
spec 74 364 3732
spec 41088 1 41089
spec 41083 112 41090
subst 41064 41065 41028 41080 41091
refl 41061
law 41093
subst 41063 41055 41028 41092 41094
+ 1 41058
= 41059 41096
= 41057 1
+ 59 36319
+ 69 36344
= 41100 38511
refl 41099
law 41102
subst 41101 59 64 37713 41103
spec 35743 1 35744
spec 72 112 41105
subst 41098 41099 41027 41104 41106
refl 41056
law 41108
subst 41097 41054 41027 41107 41109
subst 41060 41061 41029 41095 41110
* 41024 1
+ 70 36170
= 41112 41113
* 135 1
+ 292 59
= 41115 41116
all 41117
spec 80 5 3732
spec 41118 364 41119
spec 41114 33540 41120
subst 41026 41056 41029 41111 41121
subst 41026 41029 41017 41053 41122
* 41022 113
* 41024 33161
= 41125 41112
refl 41124
law 41127
subst 41126 113 33540 40599 41128
* 1 33161
= 41019 41130
spec 29096 5 29097
refl 41018
law 41133
subst 41131 475 41022 41132 41134
subst 41021 41124 41023 41129 41135
subst 41021 41023 41017 41123 41136
subst 41020 41018 41017 41137 41134
+ 27526 36319
+ 64 41139
+ 36459 41140
+ 35575 36344
+ 36343 41142
+ 41031 41143
= 41144 1
+ 36459 41139
+ 64 41146
+ 41031 41142
+ 36343 41148
= 41149 36362
= 41148 1
+ 36459 36319
+ 27526 41152
+ 41031 36344
+ 35575 41154
= 41155 35602
+ 41031 1
+ 1 41031
= 41157 41158
spec 15 36459 3732
spec 41159 36319 41160
refl 41153
law 41162
subst 41156 41152 41015 41161 41163
+ 41031 35602
+ 35575 41157
= 41165 41166
* 364 519
+ 41168 8
+ 41168 1
+ 5 41170
= 41169 41171
all 41172
spec 34 36459 3732
spec 41173 27526 41174
spec 41167 36319 41175
subst 41151 41153 41016 41164 41176
refl 41147
law 41178
subst 41150 41146 41016 41177 41179
+ 41031 36362
+ 36343 41157
= 41181 41182
spec 41173 64 41174
spec 41183 41139 41184
subst 41145 41147 41017 41180 41185
* 475 1
+ 36319 41187
+ 36459 41188
+ 41031 41005
= 41190 41157
= 41005 1
+ 64 27526
+ 36319 41193
+ 36343 35575
+ 36344 41195
= 41196 1
+ 36319 27526
+ 64 41198
+ 36344 35575
+ 36343 41200
= 41201 36362
spec 38512 27526 38513
refl 41199
law 41204
subst 41202 41198 41139 41203 41205
+ 36344 36362
= 41207 41049
spec 38691 64 38692
spec 41208 27526 41209
subst 41197 41199 41140 41206 41210
= 41005 37657
= 41004 1
* 41022 1
* 41024 5
= 41215 1
+ 59 35881
+ 69 36164
= 41218 1
+ 64 35881
+ 36343 36164
= 41221 36362
refl 41220
law 41223
subst 41222 35881 27526 36173 41224
= 41218 36177
refl 41217
law 41227
subst 41226 59 64 37713 41228
subst 41219 41220 41193 41225 41229
spec 41114 1 41120
subst 41216 41217 41193 41230 41231
= 41004 64
refl 41187
law 41234
subst 41233 475 41022 41132 41235
subst 41213 41214 41193 41232 41236
refl 41188
law 41238
subst 41212 41187 41193 41237 41239
subst 41192 41194 41140 41211 41240
refl 41189
law 41242
subst 41191 41188 41140 41241 41243
+ 1 41005
= 41006 41245
+ 40980 41188
refl 41247
law 41248
subst 41246 40980 36459 41071 41249
subst 41014 41189 41141 41244 41250
subst 41014 41141 41017 41186 41251
subst 41014 41017 41018 41138 41252
subst 41008 113 17 41013 41253
subst 40998 475 127 41003 41254
mp 40994 40995 41255
intro 41256
mp 40991 3732 41257
intro 41258
gen 41259
mp 116 3732 41260
intro 41261
dne 41262
mp 40985 3732 41263
intro 41264
gen 41265
mp 131 3732 41266
intro 41267
dne 41268
intro 41269
intro 41270
gen 41271
gen 41272
gen 41273
gen 41274
mp 158 40979 41275
intro 41276
+ 28975 1
= 41278 133
imp 41279 89
all 41280
imp 41281 89
+ 1180 1
= 41283 28975
imp 41284 89
all 41285
imp 41286 89
+ 28975 8
= 41288 133
spec 41285 8 3732
+ 1180 18
= 41291 33540
+ 812 1
= 41291 41293
= 41291 1
+ 5 28983
+ 1 41296
+ 475 113
+ 812 33161
= 1 41299
= 41299 1
+ 41022 33540
+ 41024 40944
= 41303 1
+ 1 28983
+ 5 41305
spec 32 28983 35960
+ 364 33540
+ 5 41308
+ 512 40944
+ 17 41310
= 41311 25
= 41310 1
+ 1 28975
+ 5 1180
= 41315 8
refl 41314
law 41317
subst 41316 28975 28983 29098 41318
spec 29003 1 29004
spec 11684 112 41320
subst 41313 41314 41305 41319 41321
refl 41309
law 41323
subst 41312 41308 41305 41322 41324
+ 41024 1
+ 17 11682
= 41326 41327
spec 35632 364 35633
spec 41328 33540 41329
subst 41304 41309 41306 41325 41330
subst 41304 41306 41297 41307 41331
+ 41022 113
+ 41024 33161
= 41334 41326
refl 41333
law 41336
subst 41335 113 33540 40599 41337
+ 1 33161
= 41299 41339
refl 41298
law 41341
subst 41340 475 41022 41132 41342
subst 41301 41333 41302 41338 41343
subst 41301 41302 41297 41332 41344
subst 41300 41298 41297 41345 41342
+ 28983 13
+ 26202 35684
= 41348 1
+ 1 41022
+ 112 41350
+ 5 41024
+ 127 41352
= 41353 1
+ 112 41022
+ 1 41355
+ 127 41024
+ 5 41357
= 41358 8
+ 127 25
= 41360 40930
spec 29352 5 29353
spec 41361 364 41362
refl 41356
law 41364
subst 41359 41355 41296 41363 41365
spec 36106 41022 36107
subst 41354 41356 41297 41366 41367
+ 364 13
+ 112 41369
+ 512 35684
+ 127 41371
= 41372 128
= 41371 1
+ 1 475
+ 5 812
= 41376 8
refl 41375
law 41378
subst 41377 475 41022 41132 41379
spec 11684 5 41320
subst 41374 41375 41350 41380 41381
refl 41370
law 41383
subst 41373 41369 41350 41382 41384
spec 29016 13 29022
subst 41349 41370 41351 41385 41386
subst 41349 41351 41297 41368 41387
+ 28983 8
+ 26202 18
= 41390 29015
refl 41389
law 41392
subst 41391 8 13 35902 41393
+ 1 18
= 41291 41395
refl 41288
law 41397
subst 41396 28975 28983 29098 41398
subst 41295 41389 41347 41394 41399
subst 41295 41347 41297 41388 41400
subst 41295 41297 41298 41346 41401
subst 41294 113 17 41013 41402
subst 41292 475 127 41003 41403
mp 41289 41290 41404
intro 41405
mp 41287 3732 41406
intro 41407
gen 41408
mp 116 3732 41409
intro 41410
dne 41411
mp 41282 3732 41412
intro 41413
gen 41414
mp 131 3732 41415
intro 41416
dne 41417
intro 41418
intro 41419
gen 41420
gen 41421
gen 41422
gen 41423
mp 145 41277 41424
intro 41425
= 36104 17
spec 40062 8 3732
+ 364 18
= 41429 1
= 41429 13
= 1 31806
subst 41432 33161 112 3732 33352
subst 20001 112 33161 41433 20179
+ 1 40944
+ 31806 5
= 1 41436
= 41436 1
+ 33537 5
= 41439 1
+ 5 29434
spec 32 127 35960
+ 17 475
= 41443 25
spec 11615 1 11616
refl 36105
law 41446
subst 41444 128 29434 41445 41447
+ 33537 1
+ 17 11613
= 41449 41450
spec 35632 127 35633
spec 41451 1 41452
subst 41440 36105 41441 41448 41453
subst 41440 41441 41435 41442 41454
= 41436 13
spec 11615 5 11616
refl 36411
law 41458
subst 41456 33161 40944 41457 41459
subst 41438 40953 41435 41455 41460
subst 41437 36411 41435 41461 41459
+ 127 13
+ 364 35684
= 41464 1
+ 5 31806
= 41466 8
refl 41339
law 41468
subst 41467 33161 40944 41457 41469
spec 11685 1 11686
spec 29351 5 41471
subst 41465 41339 41435 41470 41472
= 41429 11613
refl 36104
law 41475
subst 41474 8 13 35902 41476
subst 41430 41463 41435 41473 41477
subst 41430 41435 36411 41462 41478
subst 41431 33161 112 41434 41479
subst 41430 113 17 41013 41480
mp 41427 41428 41481
intro 41482
mp 40064 3732 41483
intro 41484
gen 41485
mp 116 3732 41486
intro 41487
dne 41488
mp 35201 3732 41489
intro 41490
gen 41491
mp 116 3732 41492
intro 41493
dne 41494
intro 41495
intro 41496
gen 41497
gen 41498
gen 41499
mp 126 41426 41500
intro 41501
= 38227 1
spec 106 0 3732
= 38229 1
subst 41505 5 1 3732 38233
mp 41503 41504 41506
intro 41507
intro 41508
gen 41509
gen 41510
mp 111 41502 41511
intro 41512
= 28201 193
spec 100 51 3732
subst 1661 193 216 38270 40745
subst 38256 216 193 41516 38254
mp 41514 41515 41517
intro 41518
gen 41519
mp 103 41513 41520
intro 41521
spec 95 1 3732
spec 3 1 3732
mp 3 41523 41524
intro 41525
gen 41526
mp 98 41522 41527
intro 41528
= 28858 1
spec 90 0 3732
mp 41530 41531 38260
intro 41532
gen 41533
mp 93 41529 41534
intro 41535
* 69 193
* 5 193
* 17 41538
= 41537 41539
imp 84 41540
all 41541
* 59 0
* 1 0
* 5 41544
= 41543 41545
ind 84
* 69 0
= 41548 1
* 5 0
* 17 0
= 41551 70
= 1 41550
mul0 1
law 41554
refl 41544
law 41556
subst 41553 41544 0 41555 41557
refl 41550
law 41559
subst 41552 0 41544 41558 41560
= 1 41551
mul0 5
law 41563
subst 41562 41550 0 41564 41560
subst 5760 41550 41545 41561 41565
mul0 59
law 41567
subst 41549 0 41545 41566 41568
mp 41546 41547 41569
* 348 6
= 41571 1
+ 82 69
* 348 5
+ 41574 348
= 41575 1
+ 83 69
+ 38942 348
= 41578 1
+ 59 5
* 17 41580
+ 69 17
* 112 41582
= 41583 292
* 17 6
= 1 41585
mulS 5 1
law 41587
refl 41538
law 41589
subst 41586 41538 41580 41588 41590
refl 41581
law 41592
subst 41584 41580 41538 41591 41593
= 1 41583
+ 69 1
* 112 41596
+ 38942 292
= 41597 41598
spec 36546 59 36547
spec 41599 5 41600
subst 41595 41581 41577 41601 41593
subst 41579 41581 41539 41594 41602
= 41575 38012
refl 41573
law 41605
subst 41604 82 83 3732 41606
subst 41576 41577 41539 41603 41607
mulS 69 1
law 41609
subst 41572 41573 41539 41608 41610
intro 41611
gen 41612
mp 41542 41570 41613
gen 41614
gen 41615
mp 87 41536 41616
intro 41617
* 26233 5
= 41619 1
* 1 18
* 5 26233
= 41622 1
+ 37625 64
+ 36319 36343
= 41625 1
+ 70 64
+ 148 36343
+ 148 1
= 41628 41629
spec 66 1 3732
spec 65 5 41631
refl 41627
law 41633
subst 41630 64 59 41632 41634
+ 1 36343
= 41625 41636
spec 65 17 41631
refl 41624
law 41639
subst 41637 37625 70 41638 41640
subst 41626 41627 77 41635 41641
* 5 113
+ 36319 59
= 41643 41644
spec 73 17 35780
spec 41645 5 41646
subst 41623 41624 77 41642 41647
* 26233 1
* 1 26233
= 41649 41650
spec 66 18 3732
spec 41651 1 41652
subst 41620 41621 77 41648 41653
gen 41654
gen 41655
gen 41656
mp 81 41618 41657
intro 41658
* 17 40768
* 17 193
+ 69 41661
= 41660 41662
imp 72 41663
all 41664
* 5 28858
+ 59 41550
= 41666 41667
ind 72
* 17 38227
= 41670 1
= 69 1
+ 59 0
+ 69 0
= 41674 41596
refl 41673
law 41676
subst 41675 0 41550 41565 41677
= 1 41674
add0 59
law 41680
subst 41679 41673 59 41681 41677
subst 41672 41673 41667 41678 41682
= 41670 70
refl 41666
law 41685
subst 41684 28858 1 38260 41686
subst 41671 59 41667 41683 41687
mp 41668 41669 41688
* 112 40782
= 41690 1
* 17 9
* 112 22878
= 41693 1
+ 68 17
* 112 18
+ 41696 112
= 41697 1
+ 71 17
+ 348 148
+ 41700 112
= 41701 1
+ 70 17
+ 69 41703
+ 148 112
+ 348 41705
+ 348 1
= 41706 41707
* 112 6
= 1 41709
mulS 17 1
law 41711
refl 41661
law 41713
subst 41710 41661 41703 41712 41714
refl 41704
law 41716
subst 41708 41703 41661 41715 41717
+ 41700 1
+ 348 41629
= 41719 41720
+ 36314 5
+ 41722 1
+ 36314 8
= 41723 41724
all 41725
spec 23 69 3732
spec 41726 70 41727
spec 41721 17 41728
subst 41702 41704 41662 41718 41729
= 41697 33540
refl 41695
law 41732
subst 41731 68 71 3732 41733
subst 41698 41699 41662 41730 41734
mulS 17 8
law 41736
subst 41694 41695 41662 41735 41737
= 41690 292
addS 5 1
law 41740
refl 41660
law 41742
subst 41739 40768 9 41741 41743
subst 41691 41692 41662 41738 41744
intro 41745
gen 41746
mp 41665 41689 41747
gen 41748
gen 41749
mp 75 41659 41750
intro 41751
= 41538 40268
imp 65 41753
all 41754
= 41544 48
ind 65
= 41550 1
* 0 5
= 1 41759
spec 49 1 3732
refl 48
law 41762
subst 41760 48 0 41761 41763
subst 41758 0 48 41764 41555
mp 41756 41757 41765
= 41585 1
= 41582 1
+ 64 5
* 6 17
= 1 41770
spec 62 1 3732
spec 61 5 41772
refl 40268
law 41774
subst 41771 40268 41769 41773 41775
= 41582 42
refl 41580
law 41778
subst 41777 59 64 3732 41779
subst 41768 41769 40268 41776 41780
subst 41767 41580 40268 41781 41588
intro 41782
gen 41783
mp 41755 41766 41784
gen 41785
mp 67 41752 41786
intro 41787
* 6 193
+ 41538 193
= 41789 41790
imp 61 41791
all 41792
+ 41544 0
= 40386 41794
ind 61
= 40390 1
+ 41550 0
= 1 41798
add0 41544
law 41800
refl 41794
law 41802
subst 41799 41794 41544 41801 41803
subst 5760 41544 41794 41804 41558
subst 41797 0 41794 41805 40394
mp 41795 41796 41806
* 168 6
= 41808 1
+ 38476 168
= 41810 1
+ 60 6
+ 69 5
+ 41813 168
= 41814 1
+ 60 5
s 41816
+ 41813 17
s 41818
= 41819 1
+ 41580 1
s 41821
+ 41582 5
s 41823
= 41824 1
+ 41580 193
+ 41582 6
= 41827 40770
refl 41826
law 41829
subst 41828 41580 41538 41591 41830
= 1 41827
addS 41580 1
law 41833
subst 41832 41826 41822 41834 41830
subst 41825 41826 41790 41831 41835
= 41819 193
+ 41813 1
+ 41596 5
= 41838 41839
+ 445 1
+ 41707 5
= 41841 41842
all 41843
spec 29 59 3732
spec 41844 1 41845
spec 41840 5 41846
refl 41817
law 41848
subst 41837 41816 41821 41847 41849
subst 41820 41822 41790 41836 41850
addS 60 5
law 41852
subst 41815 41817 41790 41851 41853
= 41810 40774
subst 41855 58 60 3732 40513
subst 41811 41812 41790 41854 41856
mulS 6 1
law 41858
subst 41809 40511 41790 41857 41859
intro 41860
gen 41861
mp 41793 41807 41862
gen 41863
mp 63 41788 41864
intro 41865
* 51 193
= 41867 193
imp 56 41868
all 41869
* 51 0
= 41871 0
ind 56
mul0 51
law 41874
mp 41872 41873 41875
* 51 6
= 41877 1
+ 55 51
+ 27286 51
= 41880 1
+ 55 0
s 41882
+ 27286 0
s 41884
= 41885 1
s 55
s 27286
= 41888 193
refl 41887
law 41890
subst 41889 55 1 3732 41891
= 41885 193
add0 55
law 41894
refl 41883
law 41896
subst 41893 41882 55 41895 41897
subst 41886 41887 193 41892 41898
addS 55 0
law 41900
subst 41881 41883 193 41899 41901
mulS 51 1
law 41903
subst 41878 41879 193 41902 41904
intro 41905
gen 41906
mp 41870 41876 41907
mp 57 41866 41908
intro 41909
= 35726 1
+ 41544 1
+ 41550 5
= 41913 1
= 41913 13
refl 41912
law 41916
subst 41915 41544 0 41555 41917
subst 41914 2 1 41524 41918
mulS 1 0
law 41920
subst 41911 41912 1 41919 41921
gen 41922
mp 54 41910 41923
intro 41924
* 0 193
= 41926 0
imp 49 41927
all 41928
* 0 0
= 41930 0
ind 49
mul0 0
law 41933
mp 41931 41932 41934
* 0 6
= 41936 1
+ 48 0
+ 41759 0
= 41939 1
add0 48
law 41941
subst 41940 48 0 3732 41942
mulS 0 1
law 41944
subst 41937 41938 0 41943 41945
intro 41946
gen 41947
mp 41929 41935 41948
mp 50 41925 41949
intro 41950
= 113 25
imp 41952 17630
= 128 8
imp 41954 1365
all 41955
spec 40 17 3732
spec 41956 5 41957
spec 41953 1 41958
= 135 1
= 40826 1
spec 14 5 38253
subst 41961 13 8 41962 3732
subst 41960 42 8 41963 40862
mp 36 41959 41964
intro 41965
gen 41966
gen 41967
gen 41968
mp 47 41951 41969
intro 41970
+ 17 193
= 41972 40768
imp 41973 37
imp 38 41974
all 41975
= 38227 28858
imp 41977 104
ind 38
subst 41505 28858 1 38260 3732
subst 17307 38227 1 41980 40787
intro 41981
mp 41978 41979 41982
= 32883 9
inj 25 8
law 41985
+ 112 6
= 41987 1
subst 41988 40768 9 41741 3732
= 1 41987
addS 17 1
law 41991
refl 41972
law 41993
subst 41990 41972 32883 41992 41994
subst 40824 41972 9 41989 41995
mp 41984 41986 41996
mp 36 3732 41997
intro 41998
intro 41999
gen 42000
mp 41976 41983 42001
gen 42002
gen 42003
mp 41 41971 42004
intro 42005
+ 112 18
= 42007 1
+ 26233 5
= 42009 1
+ 35684 1
+ 17 112
+ 42012 1
= 42013 36389
spec 35632 17 35633
spec 42014 1 42015
= 42009 13
spec 33541 5 33542
refl 19
law 42019
subst 42017 18 35684 42018 42020
subst 42010 42011 31 42016 42021
= 1 42009
+ 26233 1
= 42024 36388
spec 36413 5 36414
spec 42025 1 42026
subst 42023 19 20 42027 42020
subst 42008 19 31 42022 42028
gen 42029
gen 42030
gen 42031
mp 35 42006 42032
intro 42033
+ 17 13
+ 135 17
= 1 42036
spec 36413 1 36414
spec 35631 5 42038
refl 26
law 42040
subst 42037 26 42035 42039 42041
= 42007 113
refl 20
law 42044
subst 42043 8 13 35902 42045
subst 42008 42035 26 42042 42046
subst 42010 20 26 42047 42027
gen 42048
gen 42049
gen 42050
mp 30 42034 42051
intro 42052
+ 18 193
+ 17 40768
= 42054 42055
imp 21 42056
all 42057
+ 8 0
+ 5 28858
= 42059 42060
ind 21
+ 18 0
= 42063 1
= 18 25
= 1 38227
refl 28858
law 42067
subst 42066 28858 1 38260 42068
refl 8
law 42070
subst 42065 1 28858 42069 42071
add0 8
law 42073
subst 42064 8 42060 42072 42074
mp 42061 42062 42075
+ 26233 6
= 42077 1
s 19
s 42009
= 42080 1
s 20
s 42007
= 42083 1
+ 17 9
+ 112 22878
= 42086 113
= 1 40782
subst 42088 40768 9 41741 40798
refl 42085
law 42090
subst 42087 9 40768 42089 42091
= 1 42086
addS 17 8
law 42094
subst 42093 42085 42082 42095 42091
subst 42084 42085 42055 42092 42096
= 42080 193
refl 42079
law 42099
subst 42098 19 20 3732 42100
subst 42081 42082 42055 42097 42101
addS 18 1
law 42103
subst 42078 42079 42055 42102 42104
intro 42105
gen 42106
mp 42058 42076 42107
gen 42108
gen 42109
mp 24 42053 42110
intro 42111
= 40768 38198
imp 14 42113
all 42114
= 28858 2
ind 14
+ 0 5
= 1 42118
refl 2
law 42120
subst 42119 2 1 41524 42121
subst 41503 1 2 42122 38260
mp 42116 42117 42123
= 22878 1
s 13
= 1 38201
spec 11 1 3732
spec 10 5 42128
subst 42127 38198 42126 42129 38272
= 22878 193
refl 9
law 42132
subst 42131 8 13 3732 42133
subst 42125 42126 38198 42130 42134
subst 40783 9 38198 42135 41741
intro 42136
gen 42137
mp 42115 42124 42138
gen 42139
mp 16 42112 42140
intro 42141
+ 6 193
s 40768
= 42143 42144
imp 10 42145
all 42146
+ 193 0
= 42148 38257
ind 10
+ 6 0
= 42151 1
subst 1384 1 28858 42069 40745
add0 193
law 42154
subst 42152 193 38257 42153 42155
mp 42149 42150 42156
+ 168 6
= 42158 1
s 7
s 38204
= 42161 1
s 9
s 22878
= 42164 193
refl 42163
law 42166
subst 42165 9 40768 42089 42167
= 42161 193
refl 42160
law 42170
subst 42169 7 9 3732 42171
subst 42162 42163 42144 42168 42172
addS 6 1
law 42174
subst 42159 42160 42144 42173 42175
intro 42176
gen 42177
mp 42147 42157 42178
gen 42179
mp 12 42142 42180
intro 42181
+ 0 193
= 42183 193
imp 3 42184
all 42185
+ 0 0
= 42187 0
ind 3
add0 0
law 42190
mp 42188 42189 42191
+ 0 6
= 42193 1
s 2
s 42118
= 42196 193
refl 42195
law 42198
subst 42197 2 1 3732 42199
addS 0 1
law 42201
subst 42194 42195 193 42200 42202
intro 42203
gen 42204
mp 42186 42192 42205
mp 4 42182 42206"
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
noncomputable def part17 := take Peanis.Theory.pa part16.rest 1
theorem result17 : part17.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part17.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part16.rest 1 result17 bodyOk))))))))))))))))))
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
