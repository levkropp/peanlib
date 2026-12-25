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
  peanis_table% "v n1
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
+ 0 2
v n3
= 10 11
imp 12 6
all 13
imp 14 6
imp 9 15
imp 15 9
imp 17 6
imp 16 18
imp 19 6
all 20
= 2 1
imp 21 22
all 23
all 24"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
s 17
+ 122 1
= 123 6
imp 124 89
all 125
imp 126 89
imp 103 127
all 128
all 129
= 7 5
imp 131 89
all 132
imp 133 89
imp 134 89
all 135
= 1 0
imp 137 89
s 1
= 5 139
imp 140 89
all 141
imp 142 89
imp 138 143
all 144
imp 103 89
= 8 17
imp 147 89
all 148
imp 149 89
imp 146 150
all 151
all 152
imp 99 89
= 123 5
imp 155 89
all 156
imp 157 89
imp 154 158
imp 103 159
all 160
all 161
imp 150 99
imp 103 163
all 164
all 165
= 7 17
imp 167 89
all 168
imp 169 89
imp 146 170
all 171
all 172
= 8 122
imp 174 89
all 175
imp 176 89
hyp
spec 165 1 178
spec 164 6 179
= 123 17
imp 181 89
all 182
imp 183 89
spec 135 5 178
= 25 17
imp 186 89
all 187
imp 188 89
s 107
+ 190 1
= 191 107
imp 192 89
all 193
imp 194 89
= 191 5
imp 196 89
all 197
imp 198 89
imp 116 199
imp 195 200
v n4
s 202
+ 203 1
= 204 17
imp 205 89
all 206
imp 207 89
= 204 5
imp 209 89
all 210
imp 211 89
imp 103 212
imp 208 213
all 214
spec 120 6 178
spec 215 5 216
spec 201 5 217
s 122
+ 219 1
= 220 5
imp 221 89
all 222
imp 223 89
imp 224 184
imp 184 224
imp 226 89
imp 225 227
= 8 107
imp 229 89
all 230
imp 231 89
imp 170 232
imp 232 170
imp 234 89
imp 233 235
imp 236 89
spec 237 6 178
mp 225 178 178
intro 239
intro 240
mp 228 238 241
intro 242
dne 243
imp 177 89
spec 172 1 178
spec 171 6 246
mp 245 247 178
mp 224 244 248
mp 184 218 249
spec 92 5 178
mp 189 250 251
mp 184 185 252
intro 253
dne 254
mp 177 180 255
imp 158 189
imp 189 158
imp 258 89
imp 257 259
spec 237 5 178
mp 258 178 178
intro 262
intro 263
mp 260 261 264
intro 265
dne 266
mp 189 267 251
mp 158 256 268
intro 269
gen 270
gen 271
intro 272
= 1 5
imp 274 89
spec 161 1 178
spec 160 5 276
imp 116 89
imp 278 232
spec 152 5 178
spec 279 1 280
mp 146 281 178
mp 150 277 282
= 17 1
imp 284 116
spec 105 5 178
spec 285 1 286
refl 1
law 288
subst 274 1 5 178 289
mp 99 287 290
mp 103 178 291
intro 292
mp 275 283 293
intro 294
gen 295
gen 296
mp 173 273 297
intro 298
= 191 17
imp 300 89
all 301
imp 302 89
imp 103 199
imp 303 304
spec 215 1 216
spec 305 5 306
imp 284 89
imp 308 199
imp 116 309
spec 161 5 178
spec 310 1 311
mp 103 312 178
mp 154 313 178
mp 158 307 314
mp 150 315 178
mp 184 185 316
intro 317
dne 318
intro 319
intro 320
gen 321
gen 322
mp 166 299 323
intro 324
spec 144 1 178
mp 138 326 178
= 204 107
imp 328 89
all 329
imp 330 89
spec 329 1 178
+ 203 5
= 333 1
+ 107 5
= 1 107
+ 202 17
= 1 337
refl 335
law 339
subst 338 335 17 178 340
refl 17
law 342
subst 336 17 335 341 343
+ 202 1
= 333 345
= 1 17
refl 5
law 348
subst 347 5 139 178 349
+ 1 107
+ 51 351
+ 107 139
+ 202 6
= 1 354
= 354 1
+ 51 1
+ 107 357
+ 51 5
+ 202 359
= 360 1
+ 51 108
+ 202 5
+ 51 363
= 364 357
+ 1 202
= 345 366
spec 15 107 178
spec 367 1 368
refl 362
law 370
subst 365 108 351 369 371
+ 202 357
+ 51 345
= 373 374
v n5
+ 376 8
+ 376 1
+ 5 378
= 377 379
all 380
spec 34 107 178
spec 381 51 382
spec 375 1 383
subst 361 362 352 372 384
= 354 345
= 6 1
+ 1 51
spec 15 1 178
spec 14 51 389
+ 5 51
= 1 391
= 391 1
+ 1 0
s 394
+ 5 0
s 396
= 397 139
add0 1
law 399
refl 395
law 401
subst 398 394 1 400 402
addS 1 0
law 404
subst 393 395 139 403 405
refl 388
law 407
subst 392 388 139 406 408
subst 387 388 357 390 409
refl 353
law 411
subst 386 139 357 410 412
subst 356 358 352 385 413
subst 355 353 352 414 412
+ 51 107
+ 416 1
+ 51 202
+ 418 5
= 419 1
+ 418 1
= 421 374
+ 359 1
+ 51 8
= 423 424
all 425
spec 23 51 178
spec 426 107 427
spec 422 1 428
subst 420 362 352 372 429
= 333 13
= 203 1
+ 107 51
spec 367 51 368
+ 202 51
= 1 435
= 435 1
+ 107 0
s 438
+ 202 0
s 440
= 441 139
add0 107
law 443
refl 439
law 445
subst 442 438 107 444 446
addS 107 0
law 448
subst 437 439 190 447 449
refl 433
law 451
subst 436 433 190 450 452
subst 432 433 416 434 453
refl 191
law 455
subst 431 190 416 454 456
subst 334 417 352 430 457
subst 334 352 353 415 458
subst 346 139 5 350 459
subst 334 335 17 344 460
mp 300 332 461
intro 462
mp 331 178 463
intro 464
gen 465
mp 142 327 466
intro 467
dne 468
mp 303 178 469
intro 470
= 107 1
= 107 108
subst 274 1 0 178 289
= 1 438
+ 17 0
add0 17
law 477
refl 476
law 479
subst 475 476 17 478 480
subst 473 0 1 474 481
subst 472 25 5 178 482
mp 37 178 483
intro 484
dne 485
mp 303 178 486
intro 487
mp 138 471 488
intro 489
dne 490
mp 303 178 491
intro 492
gen 493
mp 102 178 494
intro 495
dne 496
intro 497
intro 498
gen 499
gen 500
mp 162 325 501
intro 502
imp 158 89
imp 504 177
all 505
imp 152 506
all 507
imp 97 89
= 8 0
imp 510 89
all 511
imp 512 89
imp 509 513
all 514
ind 152
spec 97 1 178
mp 97 178 517
intro 518
dne 519
intro 520
gen 521
mp 515 516 522
= 25 190
imp 524 89
all 525
imp 526 89
= 8 203
imp 528 89
all 529
imp 530 89
spec 129 1 178
spec 128 17 532
= 345 5
imp 534 89
all 535
imp 536 89
imp 537 89
= 8 202
imp 539 89
all 540
imp 541 89
imp 538 542
spec 543 1 178
= 204 6
imp 545 89
all 546
imp 547 89
imp 537 548
spec 129 17 178
spec 549 1 550
mp 116 551 178
subst 212 139 5 350 552
mp 303 178 553
intro 554
mp 278 544 555
mp 232 533 556
subst 531 139 5 350 557
mp 527 178 558
intro 559
gen 560
mp 142 327 561
intro 562
dne 563
mp 177 178 564
intro 565
= 8 190
imp 567 89
all 568
imp 569 89
spec 97 6 178
subst 570 0 1 474 571
mp 177 178 572
intro 573
mp 138 566 574
intro 575
dne 576
intro 577
gen 578
intro 579
gen 580
mp 508 523 581
mp 153 503 582
intro 583
= 139 0
imp 585 89
= 6 139
imp 587 89
all 588
imp 589 89
imp 586 590
imp 144 591
all 592
= 0 0
imp 594 89
= 0 139
imp 596 89
all 597
imp 598 89
imp 595 599
ind 144
refl 0
law 602
mp 594 178 603
intro 604
dne 605
intro 606
mp 600 601 607
= 139 139
spec 588 1 178
refl 139
law 611
mp 609 610 612
intro 613
intro 614
intro 615
gen 616
mp 593 608 617
mp 145 584 618
intro 619
nz 1
law 621
+ 5 139
= 623 396
+ 1 6
= 625 394
= 6 0
imp 626 627
+ 1 122
= 629 13
= 122 5
imp 630 631
all 632
spec 46 139 178
spec 633 0 634
spec 628 5 635
+ 17 6
= 637 1
+ 122 5
= 639 1
= 1 476
add0 5
law 642
refl 396
law 644
subst 641 396 5 643 645
subst 640 5 396 646 178
+ 51 13
= 1 639
+ 51 17
+ 650 5
= 651 1
+ 51 18
= 653 357
= 25 42
spec 15 5 178
spec 655 1 656
refl 424
law 658
subst 654 8 13 657 659
+ 650 1
+ 51 25
= 661 662
spec 426 5 427
spec 663 1 664
subst 652 424 648 660 665
= 639 13
= 122 1
spec 655 51 656
+ 17 51
= 1 670
= 670 1
s 476
= 673 139
refl 397
law 675
subst 674 396 5 643 676
addS 5 0
law 678
subst 672 397 6 677 679
refl 391
law 681
subst 671 391 6 680 682
subst 668 391 359 669 683
refl 7
law 685
subst 667 6 359 684 686
subst 640 423 648 666 687
subst 649 7 648 688 686
+ 5 357
+ 17 359
= 691 1
+ 17 357
= 693 662
+ 107 8
+ 5 108
= 695 696
all 697
spec 34 5 178
spec 698 51 699
spec 694 1 700
subst 692 424 648 660 701
= 637 25
refl 623
law 704
subst 703 139 357 410 705
subst 638 690 648 702 706
subst 638 648 7 689 707
subst 638 7 396 647 708
mp 624 636 709
mp 585 622 710
mp 89 178 711
intro 712
gen 713
mp 133 178 714
intro 715
dne 716
intro 717
gen 718
mp 136 620 719
intro 720
= 191 122
imp 722 89
all 723
imp 724 89
spec 723 1 178
+ 190 5
= 727 139
= 1 335
refl 25
law 730
subst 729 25 5 178 731
subst 347 5 25 732 349
= 727 1
+ 51 42
s 25
s 335
= 1 737
= 737 1
+ 42 51
+ 5 107
+ 741 51
= 742 1
+ 1 650
= 690 424
spec 34 1 178
spec 33 51 746
spec 745 17 747
+ 1 670
+ 5 433
= 750 8
= 108 351
spec 15 17 178
spec 752 51 753
refl 749
law 755
subst 751 670 650 754 756
+ 741 1
= 758 696
spec 23 1 178
spec 22 17 760
spec 759 51 761
subst 743 749 744 757 762
subst 743 744 735 748 763
s 42
= 1 742
+ 42 0
s 767
+ 741 0
s 769
= 770 139
add0 42
law 772
refl 768
law 774
subst 771 767 42 773 775
addS 42 0
law 777
subst 743 768 765 776 778
refl 740
law 780
subst 766 740 765 779 781
= 737 139
spec 752 1 753
refl 736
law 785
subst 783 25 42 784 786
subst 739 765 740 782 787
subst 739 740 735 764 788
subst 738 736 735 789 786
+ 416 5
= 791 1
+ 51 335
= 793 357
refl 662
law 795
subst 794 25 42 784 796
= 417 362
spec 426 17 427
spec 798 1 799
subst 792 662 735 797 800
= 727 13
= 190 1
= 1 433
= 433 1
= 439 139
refl 673
law 807
subst 806 476 17 478 808
addS 17 0
law 810
subst 805 673 122 809 811
refl 670
law 813
subst 804 670 122 812 814
subst 803 670 650 754 815
refl 123
law 817
subst 802 122 650 816 818
subst 734 661 735 801 819
subst 734 735 736 790 820
subst 728 25 5 733 821
mp 124 726 822
intro 823
mp 725 178 824
intro 825
gen 826
mp 102 178 827
intro 828
dne 829
intro 830
gen 831
gen 832
mp 130 721 833
intro 834
= 345 17
imp 836 89
all 837
imp 838 89
= 378 107
imp 840 89
all 841
imp 842 89
+ 202 8
= 844 17
spec 841 8 178
+ 376 18
= 847 1
= 1 363
refl 108
law 850
subst 849 108 17 178 851
subst 336 17 108 852 343
= 847 13
= 1 202
+ 376 17
= 1 856
refl 363
law 858
subst 857 363 107 178 859
refl 107
law 861
subst 855 107 363 860 862
+ 5 202
+ 1 864
+ 363 1
+ 856 5
= 1 867
= 867 1
+ 864 1
+ 17 376
+ 871 5
= 872 1
+ 5 366
spec 698 1 699
spec 32 202 875
+ 5 345
+ 376 5
+ 17 878
= 879 25
+ 1 376
= 378 881
spec 15 202 178
spec 882 1 883
refl 877
law 885
subst 880 345 366 884 886
+ 871 1
+ 17 378
= 888 889
+ 335 1
= 891 695
all 892
spec 23 5 178
spec 893 202 894
spec 890 1 895
subst 873 877 874 887 896
subst 873 874 865 876 897
= 867 13
spec 882 5 883
refl 866
law 901
subst 899 363 864 900 902
subst 869 870 865 898 903
subst 868 866 865 904 902
+ 202 13
+ 5 17
+ 376 907
= 908 1
+ 1 363
+ 5 856
= 911 8
refl 910
law 913
subst 912 363 864 900 914
v n6
+ 916 8
+ 916 1
+ 5 918
= 917 919
all 920
spec 34 202 178
spec 921 1 922
spec 380 5 923
subst 909 910 865 915 924
= 847 378
refl 844
law 927
subst 926 8 13 657 928
subst 848 906 865 925 929
subst 848 865 866 905 930
subst 854 363 107 863 931
subst 848 108 17 853 932
mp 845 846 933
intro 934
mp 843 178 935
intro 936
gen 937
mp 111 178 938
intro 939
dne 940
mp 839 178 941
intro 942
gen 943
mp 111 178 944
intro 945
dne 946
intro 947
intro 948
gen 949
gen 950
gen 951
mp 121 835 952
intro 953
= 396 1
spec 101 0 178
= 476 1
subst 957 5 1 178 643
mp 955 956 958
intro 959
intro 960
gen 961
gen 962
mp 106 954 963
intro 964
spec 95 1 178
spec 3 1 178
mp 3 966 967
intro 968
gen 969
mp 98 965 970
intro 971
= 394 1
spec 90 0 178
mp 973 974 400
intro 975
gen 976
mp 93 972 977
intro 978
* 69 139
* 5 139
* 17 981
= 980 982
imp 84 983
all 984
* 59 0
* 1 0
* 5 987
= 986 988
ind 84
* 69 0
= 991 1
= 0 1
* 5 0
* 17 0
= 995 70
= 1 994
mul0 1
law 998
refl 987
law 1000
subst 997 987 0 999 1001
refl 994
law 1003
subst 996 0 987 1002 1004
= 1 995
mul0 5
law 1007
subst 1006 994 0 1008 1004
subst 993 994 988 1005 1009
mul0 59
law 1011
subst 992 0 988 1010 1012
mp 989 990 1013
* 107 17
* 1015 6
= 1016 1
+ 82 69
* 1015 5
+ 1019 1015
= 1020 1
+ 83 69
* 107 69
+ 1023 1015
= 1024 1
+ 59 5
* 17 1026
+ 69 17
* 107 1028
* 107 1
= 1029 1030
* 17 6
= 1 1032
mulS 5 1
law 1034
refl 981
law 1036
subst 1033 981 1026 1035 1037
refl 1027
law 1039
subst 1031 1026 981 1038 1040
= 1 1029
+ 69 1
* 107 1043
+ 1023 1030
= 1044 1045
* 202 8
* 202 5
* 202 1
+ 1048 1049
= 1047 1050
all 1051
spec 74 17 178
spec 1052 59 1053
spec 1046 5 1054
subst 1042 1027 1022 1055 1040
subst 1025 1027 982 1041 1056
+ 1 1015
= 1020 1058
refl 1018
law 1060
subst 1059 82 83 178 1061
subst 1021 1022 982 1057 1062
mulS 69 1
law 1064
subst 1017 1018 982 1063 1065
intro 1066
gen 1067
mp 985 1014 1068
gen 1069
gen 1070
mp 87 979 1071
intro 1072
+ 107 17
* 1074 5
= 1075 1
* 1 18
* 5 1074
= 1078 1
* 1 17
+ 1080 64
* 5 107
* 5 17
+ 1082 1083
= 1084 1
+ 70 64
* 107 5
+ 1087 1083
+ 1087 1
= 1088 1089
spec 66 1 178
spec 65 5 1091
refl 1086
law 1093
subst 1090 64 59 1092 1094
+ 1 1083
= 1084 1096
spec 65 17 1091
refl 1081
law 1099
subst 1097 1080 70 1098 1100
subst 1085 1086 77 1095 1101
* 5 108
+ 1082 59
= 1103 1104
spec 74 1 178
spec 73 17 1106
spec 1105 5 1107
subst 1079 1081 77 1102 1108
* 1074 1
* 1 1074
= 1110 1111
spec 66 18 178
spec 1112 1 1113
subst 1076 1077 77 1109 1114
gen 1115
gen 1116
gen 1117
mp 81 1073 1118
intro 1119
* 17 623
* 17 139
+ 69 1122
= 1121 1123
imp 72 1124
all 1125
* 5 394
+ 59 994
= 1127 1128
ind 72
* 17 396
= 1131 1
= 69 1
+ 59 0
+ 69 0
= 1135 1043
refl 1134
law 1137
subst 1136 0 994 1009 1138
= 1 1135
add0 59
law 1141
subst 1140 1134 59 1142 1138
subst 1133 1134 1128 1139 1143
= 1131 70
refl 1127
law 1146
subst 1145 394 1 400 1147
subst 1132 59 1128 1144 1148
mp 1129 1130 1149
* 107 637
= 1151 1
* 17 9
s 18
* 107 1154
= 1155 1
+ 68 17
* 107 18
+ 1158 107
= 1159 1
+ 71 17
+ 1015 1087
+ 1162 107
= 1163 1
+ 70 17
+ 69 1165
+ 1087 107
+ 1015 1167
+ 1015 1
= 1168 1169
* 107 6
= 1 1171
mulS 17 1
law 1173
refl 1122
law 1175
subst 1172 1122 1165 1174 1176
refl 1166
law 1178
subst 1170 1165 1122 1177 1179
+ 1162 1
+ 1015 1089
= 1181 1182
* 202 107
+ 1184 5
+ 1185 1
+ 1184 8
= 1186 1187
all 1188
spec 23 69 178
spec 1189 70 1190
spec 1183 17 1191
subst 1164 1166 1123 1180 1192
= 1159 351
refl 1157
law 1195
subst 1194 68 71 178 1196
subst 1160 1161 1123 1193 1197
mulS 17 8
law 1199
subst 1156 1157 1123 1198 1200
= 1151 1030
addS 5 1
law 1203
refl 1121
law 1205
subst 1202 623 9 1204 1206
subst 1152 1153 1123 1201 1207
intro 1208
gen 1209
mp 1126 1150 1210
gen 1211
gen 1212
mp 75 1120 1213
intro 1214
* 139 5
= 981 1216
imp 65 1217
all 1218
= 987 48
ind 65
= 994 1
* 0 5
= 1 1223
spec 49 1 178
refl 48
law 1226
subst 1224 48 0 1225 1227
subst 1222 0 48 1228 999
mp 1220 1221 1229
= 1032 1
= 1028 1
+ 64 5
* 6 17
= 1 1234
spec 62 1 178
spec 61 5 1236
refl 1216
law 1238
subst 1235 1216 1233 1237 1239
= 1028 42
refl 1026
law 1242
subst 1241 59 64 178 1243
subst 1232 1233 1216 1240 1244
subst 1231 1026 1216 1245 1035
intro 1246
gen 1247
mp 1219 1230 1248
gen 1249
mp 67 1215 1250
intro 1251
* 6 139
+ 981 139
= 1253 1254
imp 61 1255
all 1256
* 139 0
+ 987 0
= 1258 1259
ind 61
* 6 0
= 1262 1
+ 994 0
= 1 1264
add0 987
law 1266
refl 1259
law 1268
subst 1265 1259 987 1267 1269
subst 993 987 1259 1270 1002
mul0 139
law 1272
subst 1263 0 1259 1271 1273
mp 1260 1261 1274
* 122 6
= 1276 1
+ 58 6
* 122 5
+ 1279 122
= 1280 1
+ 60 6
+ 69 5
+ 1283 122
= 1284 1
+ 60 5
s 1286
+ 1283 17
s 1288
= 1289 1
+ 1026 1
s 1291
+ 1028 5
s 1293
= 1294 1
+ 1026 139
+ 1028 6
= 1297 625
refl 1296
law 1299
subst 1298 1026 981 1038 1300
= 1 1297
addS 1026 1
law 1303
subst 1302 1296 1292 1304 1300
subst 1295 1296 1254 1301 1305
= 1289 139
+ 1283 1
+ 1043 5
= 1308 1309
+ 1015 5
+ 1311 1
+ 1169 5
= 1312 1313
all 1314
spec 29 59 178
spec 1315 1 1316
spec 1310 5 1317
refl 1287
law 1319
subst 1307 1286 1291 1318 1320
subst 1290 1292 1254 1306 1321
addS 60 5
law 1323
subst 1285 1287 1254 1322 1324
= 1280 629
refl 1278
law 1327
subst 1326 58 60 178 1328
subst 1281 1282 1254 1325 1329
mulS 6 1
law 1331
subst 1277 1278 1254 1330 1332
intro 1333
gen 1334
mp 1257 1275 1335
gen 1336
mp 63 1252 1337
intro 1338
* 51 139
= 1340 139
imp 56 1341
all 1342
* 51 0
= 1344 0
ind 56
mul0 51
law 1347
mp 1345 1346 1348
* 51 6
= 1350 1
+ 55 51
* 51 5
+ 1353 51
= 1354 1
+ 55 0
s 1356
+ 1353 0
s 1358
= 1359 1
s 55
s 1353
= 1362 139
refl 1361
law 1364
subst 1363 55 1 178 1365
= 1359 139
add0 55
law 1368
refl 1357
law 1370
subst 1367 1356 55 1369 1371
subst 1360 1361 139 1366 1372
addS 55 0
law 1374
subst 1355 1357 139 1373 1375
mulS 51 1
law 1377
subst 1351 1352 139 1376 1378
intro 1379
gen 1380
mp 1343 1349 1381
mp 57 1339 1382
intro 1383
* 5 51
= 1385 1
+ 987 1
+ 994 5
= 1388 1
= 1388 13
refl 1387
law 1391
subst 1390 987 0 999 1392
subst 1389 2 1 967 1393
mulS 1 0
law 1395
subst 1386 1387 1 1394 1396
gen 1397
mp 54 1384 1398
intro 1399
* 0 139
= 1401 0
imp 49 1402
all 1403
* 0 0
= 1405 0
ind 49
mul0 0
law 1408
mp 1406 1407 1409
* 0 6
= 1411 1
+ 48 0
+ 1223 0
= 1414 1
add0 48
law 1416
subst 1415 48 0 178 1417
mulS 0 1
law 1419
subst 1412 1413 0 1418 1420
intro 1421
gen 1422
mp 1404 1410 1423
mp 50 1400 1424
intro 1425
= 108 25
= 107 17
imp 1427 1428
= 345 8
= 202 5
imp 1430 1431
all 1432
spec 40 17 178
spec 1433 5 1434
spec 1429 1 1435
= 335 1
= 741 1
spec 14 5 389
subst 1438 13 8 1439 178
subst 1437 42 8 1440 784
mp 36 1436 1441
intro 1442
gen 1443
gen 1444
gen 1445
mp 47 1426 1446
intro 1447
+ 17 139
= 1449 623
imp 1450 37
imp 38 1451
all 1452
= 396 394
imp 1454 99
ind 38
subst 957 394 1 400 178
subst 284 396 1 1457 646
intro 1458
mp 1455 1456 1459
= 736 9
inj 25 8
law 1462
+ 107 6
= 1464 1
subst 1465 623 9 1204 178
= 1 1464
addS 17 1
law 1468
refl 1449
law 1470
subst 1467 1449 736 1469 1471
subst 739 1449 9 1466 1472
mp 1461 1463 1473
mp 36 178 1474
intro 1475
intro 1476
gen 1477
mp 1453 1460 1478
gen 1479
gen 1480
mp 41 1448 1481
intro 1482
+ 107 18
= 1484 1
+ 1074 5
= 1486 1
+ 907 1
+ 17 107
+ 1489 1
+ 17 108
= 1490 1491
spec 893 17 894
spec 1492 1 1493
= 1486 13
spec 752 5 753
refl 19
law 1497
subst 1495 18 907 1496 1498
subst 1487 1488 31 1494 1499
= 1 1486
+ 1074 1
+ 107 25
= 1502 1503
= 866 844
all 1505
spec 23 17 178
spec 1506 5 1507
spec 1504 1 1508
subst 1501 19 20 1509 1498
subst 1485 19 31 1500 1510
gen 1511
gen 1512
gen 1513
mp 35 1483 1514
intro 1515
+ 17 13
+ 335 17
= 1 1518
spec 1506 1 1507
spec 892 5 1520
refl 26
law 1522
subst 1519 26 1517 1521 1523
= 1484 108
refl 20
law 1526
subst 1525 8 13 657 1527
subst 1485 1517 26 1524 1528
subst 1487 20 26 1529 1509
gen 1530
gen 1531
gen 1532
mp 30 1516 1533
intro 1534
+ 18 139
+ 17 623
= 1536 1537
imp 21 1538
all 1539
+ 8 0
+ 5 394
= 1541 1542
ind 21
+ 18 0
= 1545 1
= 18 25
= 1 396
refl 394
law 1549
subst 1548 394 1 400 1550
refl 8
law 1552
subst 1547 1 394 1551 1553
add0 8
law 1555
subst 1546 8 1542 1554 1556
mp 1543 1544 1557
+ 1074 6
= 1559 1
s 19
s 1486
= 1562 1
s 20
s 1484
= 1565 1
+ 17 9
+ 107 1154
= 1568 108
= 1 637
subst 1570 623 9 1204 705
refl 1567
law 1572
subst 1569 9 623 1571 1573
= 1 1568
addS 17 8
law 1576
subst 1575 1567 1564 1577 1573
subst 1566 1567 1537 1574 1578
= 1562 139
refl 1561
law 1581
subst 1580 19 20 178 1582
subst 1563 1564 1537 1579 1583
addS 18 1
law 1585
subst 1560 1561 1537 1584 1586
intro 1587
gen 1588
mp 1540 1558 1589
gen 1590
gen 1591
mp 24 1535 1592
intro 1593
+ 139 5
= 623 1595
imp 14 1596
all 1597
= 394 2
ind 14
+ 0 5
= 1 1601
refl 2
law 1603
subst 1602 2 1 967 1604
subst 955 1 2 1605 400
mp 1599 1600 1606
= 1154 1
s 13
+ 6 17
= 1 1610
spec 11 1 178
spec 10 5 1612
refl 1595
law 1614
subst 1611 1595 1609 1613 1615
= 1154 139
refl 9
law 1618
subst 1617 8 13 178 1619
subst 1608 1609 1595 1616 1620
subst 638 9 1595 1621 1204
intro 1622
gen 1623
mp 1598 1607 1624
gen 1625
mp 16 1594 1626
intro 1627
+ 6 139
s 623
= 1629 1630
imp 10 1631
all 1632
+ 139 0
= 1634 395
ind 10
+ 6 0
= 1637 1
subst 587 1 394 1551 612
add0 139
law 1640
subst 1638 139 395 1639 1641
mp 1635 1636 1642
+ 122 6
= 1644 1
s 7
s 639
= 1647 1
s 9
s 1154
= 1650 139
refl 1649
law 1652
subst 1651 9 623 1571 1653
= 1647 139
refl 1646
law 1656
subst 1655 7 9 178 1657
subst 1648 1649 1630 1654 1658
addS 6 1
law 1660
subst 1645 1646 1630 1659 1661
intro 1662
gen 1663
mp 1633 1643 1664
gen 1665
mp 12 1628 1666
intro 1667
+ 0 139
= 1669 139
imp 3 1670
all 1671
+ 0 0
= 1673 0
ind 3
add0 0
law 1676
mp 1674 1675 1677
+ 0 6
= 1679 1
s 2
s 1601
= 1682 139
refl 1681
law 1684
subst 1683 2 1 178 1685
addS 0 1
law 1687
subst 1680 1681 139 1686 1688
intro 1689
gen 1690
mp 1672 1678 1691
mp 4 1668 1692"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 3
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 3 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False)) → ((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False)) → False)) → False)) → (n1 = (Nat.succ n0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → (∃ n3 : Nat, ((n2 + n3) = n0))) ∧ ((∃ n3 : Nat, ((n2 + n3) = n0)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n1))))) → (n1 = (Nat.succ n0))))) :=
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
