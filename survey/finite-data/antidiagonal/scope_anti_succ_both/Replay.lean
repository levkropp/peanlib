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
v n0
+ 0 1
v n5
s 3
s 4
= 2 5
bot
imp 6 7
all 8
imp 9 7
v n4
s 11
s 12
= 2 13
imp 10 14
+ 5 1
= 16 0
imp 17 7
all 18
imp 19 7
= 1 0
imp 20 21
imp 22 7
imp 15 23
imp 24 7
= 1 13
imp 25 26
all 27
= 16 5
imp 29 7
all 30
imp 31 7
+ 13 1
= 33 13
imp 32 34
imp 32 21
imp 36 7
imp 35 37
imp 38 7
imp 39 21
all 40
v n3
s 42
+ 43 1
= 44 12
imp 45 7
all 46
imp 47 7
+ 42 1
= 49 11
imp 50 7
all 51
imp 52 7
v n2
v n1
+ 54 55
= 56 42
imp 53 57
+ 11 1
= 59 42
imp 60 7
all 61
imp 62 7
= 55 0
imp 63 64
imp 65 7
imp 58 66
imp 67 7
= 44 13
imp 69 7
all 70
imp 71 7
s 54
+ 73 1
s 43
= 74 75
imp 72 76
= 33 43
imp 78 7
all 79
imp 80 7
imp 81 21
imp 82 7
imp 77 83
imp 84 7
s 55
= 1 86
imp 85 87
imp 68 88
imp 48 89
imp 90 7
imp 41 91
imp 92 7
imp 93 7
imp 28 94
imp 95 7
all 96
all 97
all 98
all 99"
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
= 11 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 5 8
imp 88 83
all 89
imp 90 83
all 91
= 11 9
imp 93 83
all 94
imp 95 83
all 96
= 8 0
= 28 8
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 0
= 107 20
imp 108 83
all 109
imp 110 83
= 107 8
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 0
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 20
+ 127 0
+ 106 8
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
+ 129 0
= 140 21
imp 141 83
all 142
imp 143 83
imp 144 111
all 145
all 146
all 147
s 20
+ 149 0
= 150 9
imp 151 83
all 152
imp 153 83
imp 102 154
all 155
all 156
= 10 8
imp 158 83
all 159
imp 160 83
imp 161 83
all 162
= 0 1
imp 164 83
s 0
= 8 166
imp 167 83
all 168
imp 169 83
imp 165 170
all 171
imp 102 83
= 11 20
imp 174 83
all 175
imp 176 83
imp 173 177
all 178
all 179
imp 98 83
= 150 8
imp 182 83
all 183
imp 184 83
imp 181 185
imp 102 186
all 187
all 188
imp 177 98
imp 102 190
all 191
all 192
= 5 20
imp 194 83
all 195
imp 196 83
imp 197 88
= 28 1
imp 199 83
all 200
imp 201 83
imp 202 164
imp 203 83
imp 198 204
imp 205 83
= 0 8
imp 206 207
all 208
all 209
= 28 20
imp 211 83
all 212
imp 213 83
imp 214 82
imp 214 164
imp 216 83
imp 215 217
imp 218 83
imp 219 164
all 220
all 221
= 28 106
imp 223 83
all 224
imp 225 83
imp 226 174
imp 111 164
imp 228 83
imp 227 229
imp 230 83
imp 231 227
all 232
all 233
all 234
imp 154 102
all 236
all 237
= 10 20
imp 239 83
all 240
imp 241 83
imp 173 242
all 243
all 244
imp 185 83
imp 246 177
all 247
all 248
= 106 8
= 20 0
+ 106 20
= 252 11
imp 251 253
imp 250 254
all 255
all 256
all 257
all 258
+ 54 0
= 166 260
all 261
* 1 20
+ 263 0
= 8 264
imp 98 265
all 266
all 267
all 268
v n6
v n5
+ 270 271
= 272 20
+ 121 106
= 274 8
* 270 0
+ 276 121
* 271 0
+ 278 106
+ 277 279
+ 70 8
= 280 281
imp 275 282
imp 273 283
all 284
all 285
all 286
all 287
all 288
all 289
all 290
= 21 106
s 106
s 293
= 150 294
= 0 9
imp 295 296
imp 292 297
all 298
all 299
all 300
all 301
s 271
s 303
+ 304 0
= 305 304
imp 306 83
all 307
imp 308 83
s 121
s 310
+ 311 0
= 312 311
imp 309 313
imp 309 164
imp 315 83
imp 314 316
imp 317 83
imp 318 164
all 319
+ 293 0
= 321 310
imp 322 83
all 323
imp 324 83
= 107 121
imp 326 83
all 327
imp 328 83
imp 329 292
= 8 1
imp 126 331
imp 332 83
imp 330 333
imp 334 83
= 321 311
imp 336 83
all 337
imp 338 83
imp 339 295
= 312 293
imp 341 83
all 342
imp 343 83
imp 344 164
imp 345 83
imp 340 346
imp 347 83
imp 348 296
imp 335 349
imp 325 350
imp 351 83
imp 320 352
imp 353 83
= 5 304
imp 355 83
all 356
imp 357 83
= 5 311
imp 358 359
= 305 1
imp 361 83
all 362
imp 363 83
imp 364 164
imp 365 83
imp 360 366
imp 367 83
= 0 311
imp 368 369
all 370
hyp
s 270
s 373
= 5 374
imp 375 83
all 376
imp 377 83
imp 378 355
+ 374 0
= 380 1
imp 381 83
all 382
imp 383 83
imp 384 164
imp 385 83
imp 379 386
imp 387 83
= 0 304
imp 388 389
spec 209 311 372
spec 390 0 391
mp 368 392 372
intro 393
gen 394
mp 371 372 395
= 380 374
imp 397 83
all 398
imp 399 83
imp 400 306
imp 400 164
imp 402 83
imp 401 403
imp 404 83
imp 405 164
spec 221 311 372
spec 406 0 407
mp 318 408 372
intro 409
gen 410
mp 320 372 411
= 252 121
= 0 149
imp 336 414
imp 413 415
+ 121 8
= 417 271
+ 310 0
= 419 304
imp 420 296
imp 418 421
all 422
= 21 270
= 150 374
imp 425 296
imp 424 426
all 427
all 428
spec 301 106 372
spec 429 20 430
spec 423 8 431
spec 416 0 432
mp 292 433 372
mp 295 434 372
intro 435
imp 420 83
all 437
imp 438 83
imp 439 336
= 305 310
imp 441 83
all 442
imp 443 83
imp 444 164
imp 445 83
imp 440 446
imp 447 83
imp 448 440
= 28 374
imp 450 83
all 451
imp 452 83
= 11 304
imp 453 454
= 380 20
imp 456 83
all 457
imp 458 83
imp 459 164
imp 460 83
imp 455 461
imp 462 83
imp 463 455
all 464
spec 234 294 372
spec 465 149 466
spec 449 0 467
mp 348 468 372
= 419 311
imp 470 83
all 471
imp 472 83
= 419 303
imp 474 83
all 475
imp 476 83
+ 303 0
= 478 8
imp 479 83
all 480
imp 481 83
= 419 8
imp 483 83
all 484
imp 485 83
imp 482 486
imp 477 487
= 478 20
imp 489 83
all 490
imp 491 83
imp 102 482
imp 492 493
all 494
spec 119 149 372
spec 495 293 496
spec 488 294 497
mp 325 498 372
spec 96 293 372
mp 473 499 500
mp 339 469 501
mp 295 436 502
intro 503
= 122 271
imp 505 83
all 506
imp 507 83
imp 508 326
+ 271 0
= 510 121
imp 511 83
all 512
imp 513 83
imp 514 164
imp 515 83
imp 509 516
imp 517 83
imp 518 509
= 28 270
imp 520 83
all 521
imp 522 83
= 11 271
imp 523 524
+ 270 0
= 526 20
imp 527 83
all 528
imp 529 83
imp 530 164
imp 531 83
imp 525 532
imp 533 83
imp 534 525
all 535
spec 234 106 372
spec 536 20 537
spec 519 8 538
mp 335 539 372
= 419 9
imp 541 83
all 542
imp 543 83
= 122 8
imp 545 83
all 546
imp 547 83
imp 544 548
spec 237 20 372
spec 549 106 550
mp 325 551 372
mp 329 540 552
mp 292 504 553
intro 554
intro 555
intro 556
mp 351 412 557
intro 558
mp 354 396 559
intro 560
gen 561
gen 562
gen 563
gen 564
intro 565
= 11 149
imp 567 83
all 568
imp 569 83
spec 192 0 372
spec 191 9 571
s 149
+ 573 0
= 574 8
imp 575 83
all 576
imp 577 83
imp 578 83
+ 294 0
= 580 8
imp 581 83
all 582
imp 583 83
imp 584 83
= 11 293
imp 586 83
all 587
imp 588 83
imp 585 589
spec 248 9 372
spec 590 0 591
+ 252 311
+ 593 8
s 594
+ 595 0
= 596 594
imp 597 83
all 598
imp 599 83
+ 21 294
+ 601 0
spec 162 602 372
+ 293 8
+ 121 604
+ 605 573
+ 606 0
= 607 594
imp 608 83
all 609
imp 610 83
= 596 606
imp 612 83
all 613
imp 614 83
+ 274 304
+ 616 20
s 617
+ 618 0
+ 310 20
+ 271 620
+ 621 294
= 619 622
imp 623 83
all 624
imp 625 83
+ 622 0
= 627 8
imp 628 83
all 629
imp 630 83
= 619 8
imp 632 83
all 633
imp 634 83
imp 631 635
imp 626 636
+ 271 121
+ 638 374
+ 639 106
s 640
+ 641 0
= 642 20
imp 643 83
all 644
imp 645 83
= 642 8
imp 647 83
all 648
imp 649 83
imp 102 650
imp 646 651
all 652
+ 106 150
s 9
+ 654 655
s 602
spec 119 657 372
spec 653 656 658
spec 637 602 659
+ 657 1
= 661 656
spec 613 1 372
+ 595 1
= 664 0
* 54 8
* 54 20
* 54 106
s 54
s 669
+ 668 670
+ 667 671
+ 666 672
+ 55 673
= 0 606
= 606 0
* 1 8
+ 668 54
+ 667 678
+ 677 679
+ 55 680
* 1 106
+ 682 669
+ 263 683
+ 666 684
+ 51 685
+ 681 686
+ 680 685
= 688 673
+ 54 1
= 690 54
* 54 121
+ 692 54
+ 668 693
+ 263 694
* 1 121
+ 696 669
+ 682 697
+ 667 698
+ 695 699
+ 692 670
+ 668 701
+ 667 702
= 700 703
+ 55 695
+ 51 699
+ 705 706
+ 55 703
= 707 708
imp 704 709
imp 691 710
* 54 271
+ 712 54
+ 692 713
+ 682 714
* 1 271
+ 716 669
+ 696 717
+ 668 718
+ 715 719
= 720 8
+ 55 715
+ 51 719
+ 722 723
+ 55 8
= 724 725
imp 721 726
imp 691 727
all 728
= 690 20
* 54 270
+ 731 54
+ 712 732
+ 696 733
* 1 270
+ 735 669
+ 716 736
+ 692 737
+ 734 738
= 739 8
+ 55 734
+ 51 738
+ 741 742
= 743 281
imp 740 744
imp 730 745
all 746
all 747
v n7
* 54 749
+ 750 54
+ 731 751
+ 716 752
+ 753 106
= 754 8
+ 55 753
+ 51 106
+ 756 757
= 758 281
imp 755 759
imp 730 760
all 761
all 762
all 763
+ 55 121
+ 765 757
= 766 281
imp 275 767
imp 730 768
all 769
all 770
all 771
all 772
+ 54 271
= 774 20
+ 765 279
= 776 281
imp 275 777
imp 775 778
all 779
all 780
all 781
all 782
all 783
spec 290 54 372
spec 784 1 785
spec 773 680 786
spec 764 685 787
spec 748 54 788
spec 729 673 789
spec 711 0 790
spec 3 54 372
mp 691 791 792
+ 679 684
= 794 672
+ 1 54
= 796 54
+ 694 698
= 798 702
+ 51 694
+ 55 698
+ 800 801
+ 55 702
= 802 803
imp 799 804
imp 797 805
+ 714 718
= 807 8
+ 51 714
+ 55 718
+ 809 810
= 811 725
imp 808 812
imp 797 813
all 814
= 796 20
+ 733 737
= 817 8
+ 51 733
+ 55 737
+ 819 820
= 821 281
imp 818 822
imp 816 823
all 824
all 825
+ 752 106
= 827 8
+ 51 752
+ 55 106
+ 829 830
= 831 281
imp 828 832
imp 816 833
all 834
all 835
all 836
+ 51 121
+ 838 830
= 839 281
imp 275 840
imp 816 841
all 842
all 843
all 844
all 845
+ 1 271
= 847 20
+ 838 279
= 849 281
imp 275 850
imp 848 851
all 852
all 853
all 854
all 855
all 856
spec 290 1 372
spec 857 54 858
spec 846 679 859
spec 837 684 860
spec 826 54 861
spec 815 672 862
spec 806 8 863
spec 6 54 372
mp 797 864 865
+ 678 683
= 867 671
+ 693 697
= 869 701
+ 55 693
+ 51 697
+ 871 872
+ 55 701
= 873 874
imp 870 875
imp 691 876
+ 713 717
= 878 8
+ 55 713
+ 51 717
+ 880 881
= 882 725
imp 879 883
imp 691 884
all 885
+ 732 736
= 887 8
+ 55 732
+ 51 736
+ 889 890
= 891 281
imp 888 892
imp 730 893
all 894
all 895
+ 751 106
= 897 8
+ 55 751
+ 899 757
= 900 281
imp 898 901
imp 730 902
all 903
all 904
all 905
spec 773 678 786
spec 906 683 907
spec 896 54 908
spec 886 671 909
spec 877 20 910
mp 691 911 792
+ 54 669
= 913 670
+ 55 54
+ 51 669
+ 915 916
+ 55 670
= 917 918
imp 914 919
imp 691 920
= 913 8
= 917 725
imp 922 923
imp 691 924
all 925
= 917 281
imp 922 927
imp 730 928
all 929
all 930
+ 54 106
= 932 8
+ 915 757
= 934 281
imp 933 935
imp 730 936
all 937
all 938
all 939
spec 773 54 786
spec 940 669 941
spec 931 54 942
spec 926 670 943
spec 921 106 944
mp 691 945 792
= 913 0
+ 669 54
= 948 0
+ 669 1
s 950
= 951 166
spec 3 669 372
refl 951
law 954
subst 952 950 669 953 955
addS 669 1
law 957
subst 949 951 670 956 958
+ 0 54
= 260 960
spec 18 54 372
spec 961 669 962
subst 947 948 670 959 963
mp 914 946 964
mp 868 912 965
mp 795 866 966
mp 689 793 967
= 655 686
= 654 681
+ 666 695
= 605 971
= 573 0
+ 971 0
= 606 974
imp 973 975
imp 972 976
= 621 8
= 294 0
= 622 11
imp 979 980
imp 978 981
all 982
+ 303 106
+ 270 984
= 985 8
+ 985 20
= 987 11
imp 251 988
imp 986 989
all 990
all 991
spec 258 654 372
spec 992 655 993
spec 983 681 994
spec 977 686 995
= 605 0
+ 668 1
+ 263 998
+ 677 999
+ 51 1000
+ 682 54
+ 667 1002
+ 677 1003
+ 55 1004
+ 1001 1005
+ 1000 1004
= 1007 680
+ 692 1
+ 682 1009
+ 263 1010
+ 696 54
+ 668 1012
+ 263 1013
+ 1011 1014
= 1015 695
+ 51 1011
+ 55 1014
+ 1017 1018
= 1019 705
imp 1016 1020
imp 797 1021
+ 712 1
+ 696 1023
+ 682 1024
+ 716 54
+ 692 1026
+ 682 1027
+ 1025 1028
= 1029 8
+ 51 1025
+ 55 1028
+ 1031 1032
= 1033 725
imp 1030 1034
imp 797 1035
all 1036
+ 731 1
+ 716 1038
+ 696 1039
+ 735 54
+ 712 1041
+ 696 1042
+ 1040 1043
= 1044 8
+ 51 1040
+ 55 1043
+ 1046 1047
= 1048 281
imp 1045 1049
imp 816 1050
all 1051
all 1052
+ 750 1
+ 735 1054
+ 716 1055
+ 1056 106
= 1057 8
+ 51 1056
+ 1059 830
= 1060 281
imp 1058 1061
imp 816 1062
all 1063
all 1064
all 1065
spec 846 1000 859
spec 1066 1004 1067
spec 1053 54 1068
spec 1037 680 1069
spec 1022 0 1070
mp 797 1071 865
+ 999 1003
= 1073 679
+ 1 1
= 1075 1
+ 1010 1013
= 1077 694
+ 51 1010
+ 51 1013
+ 1079 1080
= 1081 800
imp 1078 1082
imp 1076 1083
+ 1024 1027
= 1085 8
+ 51 1024
+ 51 1027
+ 1087 1088
+ 51 8
= 1089 1090
imp 1086 1091
imp 1076 1092
all 1093
= 1075 20
+ 1039 1042
= 1096 8
+ 51 1039
+ 51 1042
+ 1098 1099
= 1100 281
imp 1097 1101
imp 1095 1102
all 1103
all 1104
+ 1055 106
= 1106 8
+ 51 1055
+ 1108 757
= 1109 281
imp 1107 1110
imp 1095 1111
all 1112
all 1113
all 1114
+ 838 757
= 1116 281
imp 275 1117
imp 1095 1118
all 1119
all 1120
all 1121
all 1122
spec 857 1 858
spec 1123 999 1124
spec 1115 1003 1125
spec 1105 1 1126
spec 1094 679 1127
spec 1084 8 1128
spec 3 1 372
mp 1076 1129 1130
+ 998 1002
= 1132 678
+ 1009 1012
= 1134 693
+ 51 1009
+ 55 1012
+ 1136 1137
= 1138 871
imp 1135 1139
imp 797 1140
+ 1023 1026
= 1142 8
+ 51 1023
+ 55 1026
+ 1144 1145
= 1146 725
imp 1143 1147
imp 797 1148
all 1149
+ 1038 1041
= 1151 8
+ 51 1038
+ 55 1041
+ 1153 1154
= 1155 281
imp 1152 1156
imp 816 1157
all 1158
all 1159
+ 1054 106
= 1161 8
+ 51 1054
+ 1163 830
= 1164 281
imp 1162 1165
imp 816 1166
all 1167
all 1168
all 1169
spec 846 998 859
spec 1170 1002 1171
spec 1160 54 1172
spec 1150 678 1173
spec 1141 20 1174
mp 797 1175 865
+ 55 1
+ 51 54
+ 1177 1178
= 1179 915
imp 797 1180
imp 691 1181
= 796 8
= 1179 725
imp 1183 1184
imp 691 1185
all 1186
= 1179 281
imp 1183 1188
imp 730 1189
all 1190
all 1191
+ 1 106
= 1193 8
+ 1177 757
= 1195 281
imp 1194 1196
imp 730 1197
all 1198
all 1199
all 1200
spec 773 1 786
spec 1201 54 1202
spec 1192 54 1203
spec 1187 54 1204
spec 1182 106 1205
mp 691 1206 792
mp 797 1207 865
mp 1133 1176 1208
mp 1074 1131 1209
mp 1008 1072 1210
= 150 1005
= 106 1001
+ 677 1011
= 121 1214
= 604 0
+ 1214 0
= 605 1217
imp 1216 1218
imp 1215 1219
= 271 8
= 620 0
= 621 11
imp 1222 1223
imp 1221 1224
all 1225
= 270 8
+ 270 20
= 1228 11
imp 251 1229
imp 1227 1230
all 1231
all 1232
spec 258 106 372
spec 1233 150 1234
spec 1226 1001 1235
spec 1220 1005 1236
= 0 1214
= 1214 0
spec 6 106 372
+ 1 1000
+ 1 1011
= 1242 5
= 1011 0
+ 1 999
+ 1 1010
= 1246 5
= 1010 0
+ 1 998
+ 1 1009
= 1250 5
= 1009 0
+ 106 1
add0 106
law 1254
= 1009 2
spec 56 106 372
refl 998
law 1258
subst 1256 668 106 1257 1259
subst 1252 1253 106 1255 1260
refl 1249
law 1262
subst 1251 998 106 1261 1263
+ 0 1009
= 1010 1265
spec 52 20 372
refl 999
law 1268
subst 1266 263 1 1267 1269
subst 1248 1249 1193 1264 1270
subst 1248 1193 106 1240 1271
refl 1245
law 1273
subst 1247 999 106 1272 1274
+ 0 1010
= 1011 1276
spec 52 8 372
refl 1000
law 1279
subst 1277 677 1 1278 1280
subst 1244 1245 1193 1275 1281
subst 1244 1193 106 1240 1282
refl 1241
law 1284
subst 1243 1000 106 1283 1285
+ 0 1011
= 1214 1287
spec 52 0 372
refl 1001
law 1290
subst 1288 51 1 1289 1291
subst 1239 1241 1193 1286 1292
subst 1239 1193 106 1240 1293
subst 1238 1001 106 1294 1291
mp 1213 1237 1295
+ 51 1004
+ 682 1
+ 263 1298
+ 677 1299
+ 55 1300
+ 1297 1301
+ 1004 1300
= 1303 1004
+ 696 1
+ 682 1305
+ 263 1306
+ 1014 1307
= 1308 1014
+ 51 1014
+ 55 1307
+ 1310 1311
= 1312 1018
imp 1309 1313
imp 797 1314
+ 716 1
+ 696 1316
+ 682 1317
+ 1028 1318
= 1319 8
+ 51 1028
+ 55 1318
+ 1321 1322
= 1323 725
imp 1320 1324
imp 797 1325
all 1326
+ 735 1
+ 716 1328
+ 696 1329
+ 1043 1330
= 1331 8
+ 51 1043
+ 55 1330
+ 1333 1334
= 1335 281
imp 1332 1336
imp 816 1337
all 1338
all 1339
* 1 749
+ 1341 54
+ 731 1342
+ 716 1343
+ 1344 106
= 1345 8
+ 51 1344
+ 1347 830
= 1348 281
imp 1346 1349
imp 816 1350
all 1351
all 1352
all 1353
spec 846 1004 859
spec 1354 1300 1355
spec 1340 54 1356
spec 1327 1004 1357
spec 1315 0 1358
mp 797 1359 865
+ 1003 1299
= 1361 1003
+ 1013 1306
= 1363 1013
+ 51 1306
+ 1080 1365
= 1366 1080
imp 1364 1367
imp 1076 1368
+ 1027 1317
= 1370 8
+ 51 1317
+ 1088 1372
= 1373 1090
imp 1371 1374
imp 1076 1375
all 1376
+ 1042 1329
= 1378 8
+ 51 1329
+ 1099 1380
= 1381 281
imp 1379 1382
imp 1095 1383
all 1384
all 1385
+ 1343 106
= 1387 8
+ 51 1343
+ 1389 757
= 1390 281
imp 1388 1391
imp 1095 1392
all 1393
all 1394
all 1395
spec 1123 1003 1124
spec 1396 1299 1397
spec 1386 1 1398
spec 1377 1003 1399
spec 1369 8 1400
mp 1076 1401 1130
+ 1002 1298
= 1403 1002
+ 1012 1305
= 1405 1012
+ 51 1305
+ 1137 1407
= 1408 1137
imp 1406 1409
imp 691 1410
+ 1026 1316
= 1412 8
+ 51 1316
+ 1145 1414
= 1415 725
imp 1413 1416
imp 691 1417
all 1418
+ 1041 1328
= 1420 8
+ 51 1328
+ 1154 1422
= 1423 281
imp 1421 1424
imp 730 1425
all 1426
all 1427
+ 1342 106
= 1429 8
+ 55 1342
+ 1431 757
= 1432 281
imp 1430 1433
imp 730 1434
all 1435
all 1436
all 1437
spec 773 1002 786
spec 1438 1298 1439
spec 1428 54 1440
spec 1419 1002 1441
spec 1411 20 1442
mp 691 1443 792
+ 51 1
+ 1178 1445
= 1446 1178
imp 691 1447
imp 1076 1448
= 690 8
= 1446 1090
imp 1450 1451
imp 1076 1452
all 1453
= 1446 281
imp 1450 1455
imp 1095 1456
all 1457
all 1458
+ 1178 757
= 1460 281
imp 933 1461
imp 1095 1462
all 1463
all 1464
all 1465
spec 1123 54 1124
spec 1466 1 1467
spec 1459 1 1468
spec 1454 54 1469
spec 1449 106 1470
mp 1076 1471 1130
mp 691 1472 792
mp 1404 1444 1473
mp 1362 1402 1474
mp 1304 1360 1475
= 0 1301
= 149 1297
+ 677 1014
= 293 1479
+ 1479 0
= 604 1481
imp 98 1482
imp 1480 1483
= 310 8
= 620 11
imp 251 1486
imp 1485 1487
all 1488
= 303 8
+ 303 20
= 1491 11
imp 251 1492
imp 1490 1493
all 1494
all 1495
spec 258 149 372
spec 1496 0 1497
spec 1489 1297 1498
spec 1484 1301 1499
= 293 0
+ 54 20
= 932 0
+ 263 1002
+ 677 1504
+ 51 1505
+ 667 1298
+ 677 1507
+ 51 1508
+ 1506 1509
+ 1505 1508
= 1511 1004
+ 682 1012
+ 263 1513
+ 668 1305
+ 263 1515
+ 1514 1516
= 1517 1014
+ 51 1514
+ 51 1516
+ 1519 1520
= 1521 1310
imp 1518 1522
imp 1076 1523
+ 696 1026
+ 682 1525
+ 692 1316
+ 682 1527
+ 1526 1528
= 1529 8
+ 51 1526
+ 51 1528
+ 1531 1532
= 1533 1090
imp 1530 1534
imp 1076 1535
all 1536
+ 716 1041
+ 696 1538
+ 712 1328
+ 696 1540
+ 1539 1541
= 1542 8
+ 51 1539
+ 51 1541
+ 1544 1545
= 1546 281
imp 1543 1547
imp 1095 1548
all 1549
all 1550
+ 735 1342
+ 716 1552
+ 1553 106
= 1554 8
+ 51 1553
+ 1556 757
= 1557 281
imp 1555 1558
imp 1095 1559
all 1560
all 1561
all 1562
spec 1123 1505 1124
spec 1563 1508 1564
spec 1551 1 1565
spec 1537 1004 1566
spec 1524 0 1567
mp 1076 1568 1130
+ 1504 1507
= 1570 1003
+ 1513 1515
= 1572 1013
+ 51 1513
+ 51 1515
+ 1574 1575
= 1576 1080
imp 1573 1577
imp 1076 1578
+ 1525 1527
= 1580 8
+ 51 1525
+ 51 1527
+ 1582 1583
= 1584 1090
imp 1581 1585
imp 1076 1586
all 1587
+ 1538 1540
= 1589 8
+ 51 1538
+ 51 1540
+ 1591 1592
= 1593 281
imp 1590 1594
imp 1095 1595
all 1596
all 1597
+ 1552 106
= 1599 8
+ 51 1552
+ 1601 757
= 1602 281
imp 1600 1603
imp 1095 1604
all 1605
all 1606
all 1607
spec 1123 1504 1124
spec 1608 1507 1609
spec 1598 1 1610
spec 1588 1003 1611
spec 1579 8 1612
mp 1076 1613 1130
+ 51 1012
+ 55 1305
+ 1615 1616
= 1617 1137
imp 1406 1618
imp 797 1619
+ 51 1026
+ 55 1316
+ 1621 1622
= 1623 725
imp 1413 1624
imp 797 1625
all 1626
+ 51 1041
+ 55 1328
+ 1628 1629
= 1630 281
imp 1421 1631
imp 816 1632
all 1633
all 1634
+ 51 1342
+ 1636 830
= 1637 281
imp 1430 1638
imp 816 1639
all 1640
all 1641
all 1642
spec 846 1002 859
spec 1643 1298 1644
spec 1635 54 1645
spec 1627 1002 1646
spec 1620 20 1647
mp 797 1648 865
mp 1404 1649 1473
mp 1571 1614 1650
mp 1512 1569 1651
= 20 1509
= 54 1506
+ 677 1514
= 54 1655
= 106 0
+ 1655 0
= 932 1658
imp 1657 1659
imp 1656 1660
= 54 8
= 121 0
+ 54 121
= 1664 11
imp 1663 1665
imp 1662 1666
all 1667
= 1502 11
imp 251 1669
imp 1662 1670
all 1671
all 1672
spec 258 54 372
spec 1673 20 1674
spec 1668 1506 1675
spec 1661 1509 1676
= 54 1505
= 54 0
+ 677 0
= 54 1680
imp 1679 1681
spec 268 0 372
spec 267 54 1683
spec 1682 1505 1684
= 54 1504
= 54 264
imp 1679 1687
+ 682 0
= 8 1689
imp 98 1690
all 1691
spec 268 8 372
spec 1692 54 1693
spec 1688 1504 1694
= 54 1002
= 54 1689
imp 1679 1697
+ 696 0
= 8 1699
imp 98 1700
all 1701
spec 268 20 372
spec 1702 54 1703
spec 1698 1002 1704
= 54 54
= 54 1699
imp 1679 1707
+ 716 0
= 8 1709
imp 98 1710
all 1711
spec 268 106 372
spec 1712 54 1713
spec 1708 54 1714
refl 54
law 1716
mp 1706 1715 1717
mp 1696 1705 1718
mp 1686 1695 1719
mp 1678 1685 1720
mp 1654 1677 1721
+ 677 1516
= 0 1723
= 1723 0
+ 1 20
spec 6 20 372
+ 1 1508
+ 1 1516
= 1729 5
= 1516 0
+ 1 1507
+ 1 1515
= 1733 5
= 1515 0
+ 20 1
add0 20
law 1737
+ 20 1298
+ 106 1305
= 1740 107
= 1305 0
add0 1
law 1743
= 1305 2
spec 52 106 372
refl 1298
law 1747
subst 1745 682 1 1746 1748
subst 1742 1075 1 1744 1749
refl 1739
law 1751
subst 1741 1298 1 1750 1752
+ 0 1305
= 1515 1754
spec 56 20 372
refl 1507
law 1757
subst 1755 667 20 1756 1758
subst 1735 1739 1736 1753 1759
subst 1735 1736 20 1738 1760
refl 1732
law 1762
subst 1734 1507 20 1761 1763
+ 0 1515
= 1516 1765
refl 1508
law 1767
subst 1766 677 1 1278 1768
subst 1731 1732 1726 1764 1769
subst 1731 1726 20 1727 1770
refl 1728
law 1772
subst 1730 1508 20 1771 1773
+ 0 1516
= 1723 1775
refl 1509
law 1777
subst 1776 51 1 1289 1778
subst 1725 1728 1726 1774 1779
subst 1725 1726 20 1727 1780
subst 1724 1509 20 1781 1778
mp 1653 1722 1782
subst 1503 1510 1297 1652 1783
spec 261 20 372
subst 1501 1502 1297 1784 1785
mp 1478 1500 1786
+ 666 1307
= 0 1788
= 1788 0
add0 0
law 1791
+ 0 1300
+ 8 1307
= 1794 11
= 1307 0
+ 1 1299
+ 1 1306
= 1798 5
= 1306 0
+ 1 1298
+ 1 1305
= 1802 5
refl 1801
law 1804
subst 1803 1298 1 1750 1805
= 1306 1754
refl 1299
law 1808
subst 1807 263 1 1267 1809
subst 1800 1801 1075 1806 1810
subst 1800 1075 1 1744 1811
refl 1797
law 1813
subst 1799 1299 1 1812 1814
+ 0 1306
= 1307 1816
refl 1300
law 1818
subst 1817 677 1 1278 1819
subst 1796 1797 1075 1815 1820
subst 1796 1075 1 1744 1821
refl 1793
law 1823
subst 1795 1300 1 1822 1824
+ 0 1307
= 1788 1826
spec 56 0 372
refl 1301
law 1829
subst 1827 55 0 1828 1830
subst 1790 1793 2 1825 1831
subst 1790 2 0 1792 1832
subst 1789 1301 0 1833 1830
mp 1477 1787 1834
subst 1216 1302 1005 1476 1835
mp 1212 1296 1836
subst 997 1006 681 1211 1837
mp 970 996 1838
+ 54 9
+ 54 149
= 1841 0
+ 666 1504
+ 51 1843
+ 1506 1844
+ 1505 1843
= 1846 685
+ 667 1513
+ 1514 1848
= 1849 699
+ 51 1848
+ 1519 1851
= 1852 706
imp 1850 1853
imp 1076 1854
+ 668 1525
+ 1526 1856
= 1857 8
+ 51 1856
+ 1531 1859
= 1860 1090
imp 1858 1861
imp 1076 1862
all 1863
+ 692 1538
+ 1539 1865
= 1866 8
+ 51 1865
+ 1544 1868
= 1869 281
imp 1867 1870
imp 1095 1871
all 1872
all 1873
spec 1563 1843 1564
spec 1874 1 1875
spec 1864 685 1876
spec 1855 0 1877
mp 1076 1878 1130
+ 1504 1504
= 1880 684
+ 1513 1513
= 1882 698
+ 55 1513
+ 1574 1884
= 1885 801
imp 1883 1886
imp 797 1887
+ 1525 1525
= 1889 8
+ 55 1525
+ 1582 1891
= 1892 725
imp 1890 1893
imp 797 1894
all 1895
+ 1538 1538
= 1897 8
+ 55 1538
+ 1591 1899
= 1900 281
imp 1898 1901
imp 816 1902
all 1903
all 1904
+ 1601 830
= 1906 281
imp 1600 1907
imp 816 1908
all 1909
all 1910
all 1911
spec 846 1504 859
spec 1912 1504 1913
spec 1905 54 1914
spec 1896 684 1915
spec 1888 8 1916
mp 797 1917 865
+ 1002 1002
= 1919 683
+ 1012 1012
= 1921 697
+ 1615 1615
= 1923 872
imp 1922 1924
imp 1076 1925
+ 1026 1026
= 1927 8
+ 1621 1621
= 1929 1090
imp 1928 1930
imp 1076 1931
all 1932
+ 1041 1041
= 1934 8
+ 1628 1628
= 1936 281
imp 1935 1937
imp 1095 1938
all 1939
all 1940
+ 1636 757
= 1942 281
imp 1430 1943
imp 1095 1944
all 1945
all 1946
all 1947
spec 1123 1002 1124
spec 1948 1002 1949
spec 1941 1 1950
spec 1933 683 1951
spec 1926 20 1952
mp 1076 1953 1130
+ 54 54
= 1955 669
+ 1178 1178
= 1957 916
imp 1956 1958
imp 1076 1959
= 1955 8
= 1957 1090
imp 1961 1962
imp 1076 1963
all 1964
= 1957 281
imp 1961 1966
imp 1095 1967
all 1968
all 1969
spec 1466 54 1467
spec 1970 1 1971
spec 1965 669 1972
spec 1960 106 1973
mp 1076 1974 1130
= 1955 0
s 690
= 1977 166
refl 1977
law 1979
subst 1978 690 54 792 1980
addS 54 1
law 1982
subst 1976 1977 669 1981 1983
mp 1956 1975 1984
mp 1920 1954 1985
mp 1881 1918 1986
mp 1847 1879 1987
= 9 1844
= 149 0
= 1841 1658
imp 1990 1991
imp 1656 1992
+ 54 293
= 1994 11
imp 1501 1995
imp 1662 1996
all 1997
spec 1673 9 1674
spec 1998 1506 1999
spec 1993 1844 2000
mp 1654 2001 1721
+ 54 8
= 1502 0
+ 666 1299
+ 51 2005
+ 1506 2006
+ 1505 2005
= 2008 1843
+ 667 1306
+ 1514 2010
= 2011 1848
+ 51 2010
+ 1519 2013
= 2014 1851
imp 2012 2015
imp 1076 2016
+ 668 1317
+ 1526 2018
= 2019 8
+ 51 2018
+ 1531 2021
= 2022 1090
imp 2020 2023
imp 1076 2024
all 2025
+ 692 1329
+ 1539 2027
= 2028 8
+ 51 2027
+ 1544 2030
= 2031 281
imp 2029 2032
imp 1095 2033
all 2034
all 2035
spec 1563 2005 1564
spec 2036 1 2037
spec 2026 1843 2038
spec 2017 0 2039
mp 1076 2040 1130
+ 1504 1299
= 2042 1504
+ 1513 1306
= 2044 1513
+ 55 1306
+ 1574 2046
= 2047 1884
imp 2045 2048
imp 797 2049
+ 1525 1317
= 2051 8
+ 55 1317
+ 1582 2053
= 2054 725
imp 2052 2055
imp 797 2056
all 2057
+ 1538 1329
= 2059 8
+ 55 1329
+ 1591 2061
= 2062 281
imp 2060 2063
imp 816 2064
all 2065
all 2066
spec 1912 1299 1913
spec 2067 54 2068
spec 2058 1504 2069
spec 2050 8 2070
mp 797 2071 865
+ 1615 1407
= 2073 1615
imp 1406 2074
imp 1076 2075
+ 1621 1414
= 2077 1090
imp 1413 2078
imp 1076 2079
all 2080
+ 1628 1422
= 2082 281
imp 1421 2083
imp 1095 2084
all 2085
all 2086
spec 1948 1298 1949
spec 2087 1 2088
spec 2081 1002 2089
spec 2076 20 2090
mp 1076 2091 1130
mp 1404 2092 1473
mp 2043 2072 2093
mp 2009 2041 2094
= 8 2006
= 1502 1658
imp 251 2097
imp 1656 2098
= 932 11
imp 1657 2100
imp 1662 2101
all 2102
spec 1673 8 1674
spec 2103 1506 2104
spec 2099 2006 2105
mp 1654 2106 1721
+ 677 2010
= 0 2108
= 2108 0
+ 1 8
spec 6 8 372
+ 1 2005
+ 1 2010
= 2114 5
= 2010 0
+ 8 1
add0 8
law 2118
+ 8 1299
+ 20 1306
= 2121 28
refl 2120
law 2123
subst 2122 1299 1 1812 2124
= 2010 1816
spec 56 8 372
refl 2005
law 2128
subst 2126 666 8 2127 2129
subst 2116 2120 2117 2125 2130
subst 2116 2117 8 2119 2131
refl 2113
law 2133
subst 2115 2005 8 2132 2134
+ 0 2010
= 2108 2136
refl 2006
law 2138
subst 2137 51 1 1289 2139
subst 2110 2113 2111 2135 2140
subst 2110 2111 8 2112 2141
subst 2109 2006 8 2142 2139
mp 2096 2107 2143
subst 2004 2007 1844 2095 2144
spec 261 8 372
subst 1990 2003 1844 2145 2146
mp 1989 2002 2147
subst 1842 1845 686 1988 2148
spec 261 9 372
subst 973 1840 686 2149 2150
mp 969 1839 2151
subst 676 687 674 968 2152
refl 656
law 2154
subst 675 656 674 2153 2155
+ 51 1300
+ 674 2157
+ 673 1300
= 2159 673
+ 703 1307
= 2161 703
+ 51 1307
+ 708 2163
= 2164 708
imp 2162 2165
imp 691 2166
+ 712 670
+ 692 2168
+ 668 2169
+ 2170 1318
= 2171 8
+ 55 2170
+ 51 1318
+ 2173 2174
= 2175 725
imp 2172 2176
imp 691 2177
all 2178
+ 731 670
+ 712 2180
+ 692 2181
+ 2182 1330
= 2183 8
+ 55 2182
+ 51 1330
+ 2185 2186
= 2187 281
imp 2184 2188
imp 730 2189
all 2190
all 2191
+ 750 670
+ 731 2193
+ 712 2194
+ 2195 106
= 2196 8
+ 55 2195
+ 2198 757
= 2199 281
imp 2197 2200
imp 730 2201
all 2202
all 2203
all 2204
spec 773 673 786
spec 2205 1300 2206
spec 2192 54 2207
spec 2179 673 2208
spec 2167 0 2209
mp 691 2210 792
+ 672 1299
= 2212 672
+ 702 1306
= 2214 702
+ 803 1365
= 2216 803
imp 2215 2217
imp 691 2218
+ 2169 1317
= 2220 8
+ 55 2169
+ 2222 1372
= 2223 725
imp 2221 2224
imp 691 2225
all 2226
+ 2181 1329
= 2228 8
+ 55 2181
+ 2230 1380
= 2231 281
imp 2229 2232
imp 730 2233
all 2234
all 2235
+ 2194 106
= 2237 8
+ 55 2194
+ 2239 757
= 2240 281
imp 2238 2241
imp 730 2242
all 2243
all 2244
all 2245
spec 773 672 786
spec 2246 1299 2247
spec 2236 54 2248
spec 2227 672 2249
spec 2219 8 2250
mp 691 2251 792
+ 671 1298
= 2253 671
+ 701 1305
= 2255 701
+ 874 1407
= 2257 874
imp 2256 2258
imp 691 2259
+ 2168 1316
= 2261 8
+ 55 2168
+ 2263 1414
= 2264 725
imp 2262 2265
imp 691 2266
all 2267
+ 2180 1328
= 2269 8
+ 55 2180
+ 2271 1422
= 2272 281
imp 2270 2273
imp 730 2274
all 2275
all 2276
+ 2193 106
= 2278 8
+ 55 2193
+ 2280 757
= 2281 281
imp 2279 2282
imp 730 2283
all 2284
all 2285
all 2286
spec 773 671 786
spec 2287 1298 2288
spec 2277 54 2289
spec 2268 671 2290
spec 2260 20 2291
mp 691 2292 792
+ 670 1
= 2294 670
+ 918 1445
= 2296 918
imp 2295 2297
imp 691 2298
= 2294 8
= 2296 725
imp 2300 2301
imp 691 2302
all 2303
= 2296 281
imp 2300 2305
imp 730 2306
all 2307
all 2308
+ 670 106
= 2310 8
+ 918 757
= 2312 281
imp 2311 2313
imp 730 2314
all 2315
all 2316
all 2317
spec 773 670 786
spec 2318 1 2319
spec 2309 54 2320
spec 2304 670 2321
spec 2299 106 2322
mp 691 2323 792
spec 3 670 372
mp 2295 2324 2325
mp 2254 2293 2326
mp 2213 2252 2327
mp 2160 2211 2328
= 1 2157
= 657 674
+ 666 703
= 595 2332
= 1 0
+ 2332 0
= 664 2335
imp 2334 2336
imp 2333 2337
= 618 8
+ 618 1
= 2340 11
imp 2334 2341
imp 2339 2342
all 2343
= 641 8
+ 641 20
= 2346 11
imp 251 2347
imp 2345 2348
all 2349
all 2350
spec 258 657 372
spec 2351 1 2352
spec 2344 674 2353
spec 2338 2157 2354
= 595 0
+ 54 602
+ 54 594
= 2358 0
+ 668 669
+ 667 2360
+ 666 2361
+ 55 2362
+ 1506 2363
+ 1505 2362
= 2365 673
+ 692 669
+ 668 2367
+ 667 2368
+ 1514 2369
= 2370 703
+ 55 2369
+ 1519 2372
= 2373 708
imp 2371 2374
imp 797 2375
+ 712 669
+ 692 2377
+ 668 2378
+ 1526 2379
= 2380 8
+ 55 2379
+ 1531 2382
= 2383 725
imp 2381 2384
imp 797 2385
all 2386
+ 731 669
+ 712 2388
+ 692 2389
+ 1539 2390
= 2391 8
+ 55 2390
+ 1544 2393
= 2394 281
imp 2392 2395
imp 816 2396
all 2397
all 2398
+ 1556 830
= 2400 281
imp 1555 2401
imp 816 2402
all 2403
all 2404
all 2405
spec 846 1505 859
spec 2406 2362 2407
spec 2399 54 2408
spec 2387 673 2409
spec 2376 0 2410
mp 797 2411 865
+ 1504 2361
= 2413 672
+ 1513 2368
= 2415 702
+ 55 2368
+ 1574 2417
= 2418 803
imp 2416 2419
imp 797 2420
+ 1525 2378
= 2422 8
+ 55 2378
+ 1582 2424
= 2425 725
imp 2423 2426
imp 797 2427
all 2428
+ 1538 2389
= 2430 8
+ 55 2389
+ 1591 2432
= 2433 281
imp 2431 2434
imp 816 2435
all 2436
all 2437
spec 1912 2361 1913
spec 2438 54 2439
spec 2429 672 2440
spec 2421 8 2441
mp 797 2442 865
+ 1002 2360
= 2444 671
+ 1012 2367
= 2446 701
+ 55 2367
+ 1615 2448
= 2449 874
imp 2447 2450
imp 797 2451
+ 1026 2377
= 2453 8
+ 55 2377
+ 1621 2455
= 2456 725
imp 2454 2457
imp 797 2458
all 2459
+ 1041 2388
= 2461 8
+ 55 2388
+ 1628 2463
= 2464 281
imp 2462 2465
imp 816 2466
all 2467
all 2468
spec 1643 2360 1644
spec 2469 54 2470
spec 2460 671 2471
spec 2452 20 2472
mp 797 2473 865
+ 55 669
+ 1178 2475
= 2476 918
imp 914 2477
imp 797 2478
= 2476 725
imp 922 2480
imp 797 2481
all 2482
= 2476 281
imp 922 2484
imp 816 2485
all 2486
all 2487
+ 1178 830
= 2489 281
imp 933 2490
imp 816 2491
all 2492
all 2493
all 2494
spec 846 54 859
spec 2495 669 2496
spec 2488 54 2497
spec 2483 670 2498
spec 2479 106 2499
mp 797 2500 865
mp 914 2501 964
mp 2445 2474 2502
mp 2414 2443 2503
mp 2366 2412 2504
= 602 2363
= 594 0
= 2358 1658
imp 2507 2508
imp 1656 2509
= 617 0
+ 54 617
= 2512 11
imp 2511 2513
imp 1662 2514
all 2515
spec 1673 602 1674
spec 2516 1506 2517
spec 2510 2363 2518
mp 1654 2519 1721
+ 51 2362
+ 2521 1301
+ 2362 1300
= 2523 2362
+ 2369 1307
= 2525 2369
+ 51 2369
+ 2527 1311
= 2528 2372
imp 2526 2529
imp 797 2530
+ 2379 1318
= 2532 8
+ 51 2379
+ 2534 1322
= 2535 725
imp 2533 2536
imp 797 2537
all 2538
+ 2390 1330
= 2540 8
+ 51 2390
+ 2542 1334
= 2543 281
imp 2541 2544
imp 816 2545
all 2546
all 2547
+ 750 669
+ 731 2549
+ 712 2550
+ 2551 106
= 2552 8
+ 51 2551
+ 2554 830
= 2555 281
imp 2553 2556
imp 816 2557
all 2558
all 2559
all 2560
spec 846 2362 859
spec 2561 1300 2562
spec 2548 54 2563
spec 2539 2362 2564
spec 2531 0 2565
mp 797 2566 865
+ 2361 1299
= 2568 2361
+ 2368 1306
= 2570 2368
+ 2417 1365
= 2572 2417
imp 2571 2573
imp 691 2574
+ 2378 1317
= 2576 8
+ 2424 1372
= 2578 725
imp 2577 2579
imp 691 2580
all 2581
+ 2389 1329
= 2583 8
+ 2432 1380
= 2585 281
imp 2584 2586
imp 730 2587
all 2588
all 2589
+ 2550 106
= 2591 8
+ 55 2550
+ 2593 757
= 2594 281
imp 2592 2595
imp 730 2596
all 2597
all 2598
all 2599
spec 773 2361 786
spec 2600 1299 2601
spec 2590 54 2602
spec 2582 2361 2603
spec 2575 8 2604
mp 691 2605 792
+ 2360 1298
= 2607 2360
+ 2367 1305
= 2609 2367
+ 2448 1407
= 2611 2448
imp 2610 2612
imp 691 2613
+ 2377 1316
= 2615 8
+ 2455 1414
= 2617 725
imp 2616 2618
imp 691 2619
all 2620
+ 2388 1328
= 2622 8
+ 2463 1422
= 2624 281
imp 2623 2625
imp 730 2626
all 2627
all 2628
+ 2549 106
= 2630 8
+ 55 2549
+ 2632 757
= 2633 281
imp 2631 2634
imp 730 2635
all 2636
all 2637
all 2638
spec 773 2360 786
spec 2639 1298 2640
spec 2629 54 2641
spec 2621 2360 2642
spec 2614 20 2643
mp 691 2644 792
= 950 669
+ 2475 1445
= 2647 2475
imp 2646 2648
imp 691 2649
= 950 8
= 2647 725
imp 2651 2652
imp 691 2653
all 2654
= 2647 281
imp 2651 2656
imp 730 2657
all 2658
all 2659
+ 669 106
= 2661 8
+ 2475 757
= 2663 281
imp 2662 2664
imp 730 2665
all 2666
all 2667
all 2668
spec 773 669 786
spec 2669 1 2670
spec 2660 54 2671
spec 2655 669 2672
spec 2650 106 2673
mp 691 2674 792
mp 2646 2675 953
mp 2608 2645 2676
mp 2569 2606 2677
mp 2524 2567 2678
= 601 2521
+ 677 2369
= 593 2681
+ 2681 0
= 594 2683
imp 98 2684
imp 2682 2685
= 616 8
= 617 11
imp 251 2688
imp 2687 2689
all 2690
= 639 8
+ 639 20
= 2693 11
imp 251 2694
imp 2692 2695
all 2696
all 2697
spec 258 601 372
spec 2698 0 2699
spec 2691 2521 2700
spec 2686 1301 2701
= 593 0
+ 666 1507
+ 51 2704
+ 263 2360
+ 677 2706
+ 51 2707
+ 2705 2708
+ 2704 2707
= 2710 2362
+ 667 1515
+ 682 2367
+ 263 2713
+ 2712 2714
= 2715 2369
+ 51 2712
+ 51 2714
+ 2717 2718
= 2719 2527
imp 2716 2720
imp 1076 2721
+ 668 1527
+ 696 2377
+ 682 2724
+ 2723 2725
= 2726 8
+ 51 2723
+ 51 2725
+ 2728 2729
= 2730 1090
imp 2727 2731
imp 1076 2732
all 2733
+ 692 1540
+ 716 2388
+ 696 2736
+ 2735 2737
= 2738 8
+ 51 2735
+ 51 2737
+ 2740 2741
= 2742 281
imp 2739 2743
imp 1095 2744
all 2745
all 2746
+ 1341 1
+ 731 2748
+ 712 2749
+ 2750 106
= 2751 8
+ 51 2750
+ 2753 757
= 2754 281
imp 2752 2755
imp 1095 2756
all 2757
all 2758
all 2759
spec 1123 2704 1124
spec 2760 2707 2761
spec 2747 1 2762
spec 2734 2362 2763
spec 2722 0 2764
mp 1076 2765 1130
+ 1507 2706
= 2767 2361
+ 1515 2713
= 2769 2368
+ 55 1515
+ 51 2713
+ 2771 2772
= 2773 2417
imp 2770 2774
imp 691 2775
+ 1527 2724
= 2777 8
+ 55 1527
+ 51 2724
+ 2779 2780
= 2781 725
imp 2778 2782
imp 691 2783
all 2784
+ 1540 2736
= 2786 8
+ 55 1540
+ 51 2736
+ 2788 2789
= 2790 281
imp 2787 2791
imp 730 2792
all 2793
all 2794
+ 2749 106
= 2796 8
+ 55 2749
+ 2798 757
= 2799 281
imp 2797 2800
imp 730 2801
all 2802
all 2803
all 2804
spec 773 1507 786
spec 2805 2706 2806
spec 2795 54 2807
spec 2785 2361 2808
spec 2776 8 2809
mp 691 2810 792
+ 1298 2360
= 2812 2360
+ 1305 2367
= 2814 2367
+ 51 2367
+ 1616 2816
= 2817 2448
imp 2815 2818
imp 691 2819
+ 1316 2377
= 2821 8
+ 51 2377
+ 1622 2823
= 2824 725
imp 2822 2825
imp 691 2826
all 2827
+ 1328 2388
= 2829 8
+ 51 2388
+ 1629 2831
= 2832 281
imp 2830 2833
imp 730 2834
all 2835
all 2836
+ 2748 106
= 2838 8
+ 55 2748
+ 2840 757
= 2841 281
imp 2839 2842
imp 730 2843
all 2844
all 2845
all 2846
spec 773 1298 786
spec 2847 2360 2848
spec 2837 54 2849
spec 2828 2360 2850
spec 2820 20 2851
mp 691 2852 792
+ 1 669
= 2854 669
+ 1445 2475
= 2856 2475
imp 2855 2857
imp 797 2858
= 2854 8
= 2856 725
imp 2860 2861
imp 797 2862
all 2863
= 2856 281
imp 2860 2865
imp 816 2866
all 2867
all 2868
+ 1445 830
= 2870 281
imp 1194 2871
imp 816 2872
all 2873
all 2874
all 2875
spec 846 1 859
spec 2876 669 2877
spec 2869 54 2878
spec 2864 669 2879
spec 2859 106 2880
mp 797 2881 865
spec 6 669 372
mp 2855 2882 2883
mp 2813 2853 2884
mp 2768 2811 2885
mp 2711 2766 2886
= 294 2708
= 21 2705
+ 677 2712
= 252 2890
= 311 0
+ 2890 0
= 593 2893
imp 2892 2894
imp 2891 2895
= 304 0
= 616 11
imp 2897 2898
imp 275 2899
all 2900
= 638 8
+ 638 20
= 2903 11
imp 251 2904
imp 2902 2905
all 2906
all 2907
spec 258 21 372
spec 2908 294 2909
spec 2901 2705 2910
spec 2896 2708 2911
= 252 0
+ 1509 2006
+ 1508 2005
= 2915 2704
+ 1516 2010
= 2917 2712
+ 1520 2013
= 2919 2717
imp 2918 2920
imp 1076 2921
+ 1528 2018
= 2923 8
+ 1532 2021
= 2925 1090
imp 2924 2926
imp 1076 2927
all 2928
+ 1541 2027
= 2930 8
+ 1545 2030
= 2932 281
imp 2931 2933
imp 1095 2934
all 2935
all 2936
+ 716 2749
+ 2938 106
= 2939 8
+ 51 2938
+ 2941 757
= 2942 281
imp 2940 2943
imp 1095 2944
all 2945
all 2946
all 2947
spec 1123 1508 1124
spec 2948 2005 2949
spec 2937 1 2950
spec 2929 2704 2951
spec 2922 0 2952
mp 1076 2953 1130
+ 1507 1299
= 2955 1507
+ 1515 1306
= 2957 1515
+ 1575 2046
= 2959 2771
imp 2958 2960
imp 797 2961
+ 1527 1317
= 2963 8
+ 1583 2053
= 2965 725
imp 2964 2966
imp 797 2967
all 2968
+ 1540 1329
= 2970 8
+ 1592 2061
= 2972 281
imp 2971 2973
imp 816 2974
all 2975
all 2976
+ 51 2749
+ 2978 830
= 2979 281
imp 2797 2980
imp 816 2981
all 2982
all 2983
all 2984
spec 846 1507 859
spec 2985 1299 2986
spec 2977 54 2987
spec 2969 1507 2988
spec 2962 8 2989
mp 797 2990 865
+ 1298 1298
= 2992 1298
+ 1305 1305
= 2994 1305
+ 1616 1407
= 2996 1616
imp 2995 2997
imp 691 2998
+ 1316 1316
= 3000 8
+ 1622 1414
= 3002 725
imp 3001 3003
imp 691 3004
all 3005
+ 1328 1328
= 3007 8
+ 1629 1422
= 3009 281
imp 3008 3010
imp 730 3011
all 3012
all 3013
spec 2847 1298 2848
spec 3014 54 3015
spec 3006 1298 3016
spec 2999 20 3017
mp 691 3018 792
+ 1445 1445
= 3020 1445
imp 1076 3021
imp 1076 3022
= 1075 8
= 3020 1090
imp 3024 3025
imp 1076 3026
all 3027
= 3020 281
imp 3024 3029
imp 1095 3030
all 3031
all 3032
+ 1445 757
= 3034 281
imp 1194 3035
imp 1095 3036
all 3037
all 3038
all 3039
spec 1123 1 1124
spec 3040 1 3041
spec 3033 1 3042
spec 3028 1 3043
spec 3023 106 3044
mp 1076 3045 1130
mp 1076 3046 1130
mp 2993 3019 3047
mp 2956 2991 3048
mp 2916 2954 3049
= 106 1723
+ 1723 0
= 252 3052
imp 251 3053
imp 3051 3054
= 121 8
= 274 11
imp 1657 3057
imp 3056 3058
all 3059
+ 271 20
= 3061 11
imp 251 3062
imp 1221 3063
all 3064
all 3065
spec 258 20 372
spec 3066 8 3067
spec 3060 1509 3068
spec 3055 2006 3069
mp 1653 3070 1782
mp 2096 3071 2143
subst 2913 2914 2705 3050 3072
mp 2889 2912 3073
+ 54 310
= 3075 0
+ 263 678
+ 677 3077
+ 51 3078
+ 1506 3079
+ 1505 3078
= 3081 2707
+ 682 693
+ 263 3083
+ 1514 3084
= 3085 2714
+ 51 3084
+ 1519 3087
= 3088 2718
imp 3086 3089
imp 1076 3090
+ 696 713
+ 682 3092
+ 1526 3093
= 3094 8
+ 51 3093
+ 1531 3096
= 3097 1090
imp 3095 3098
imp 1076 3099
all 3100
+ 716 732
+ 696 3102
+ 1539 3103
= 3104 8
+ 51 3103
+ 1544 3106
= 3107 281
imp 3105 3108
imp 1095 3109
all 3110
all 3111
spec 1563 3078 1564
spec 3112 1 3113
spec 3101 2707 3114
spec 3091 0 3115
mp 1076 3116 1130
+ 1504 3077
= 3118 2706
+ 1513 3083
= 3120 2713
+ 51 3083
+ 1574 3122
= 3123 2772
imp 3121 3124
imp 1076 3125
+ 1525 3092
= 3127 8
+ 51 3092
+ 1582 3129
= 3130 1090
imp 3128 3131
imp 1076 3132
all 3133
+ 1538 3102
= 3135 8
+ 51 3102
+ 1591 3137
= 3138 281
imp 3136 3139
imp 1095 3140
all 3141
all 3142
spec 1608 3077 1609
spec 3143 1 3144
spec 3134 2706 3145
spec 3126 8 3146
mp 1076 3147 1130
+ 1002 678
= 3149 2360
+ 1012 693
= 3151 2367
+ 51 693
+ 1615 3153
= 3154 2816
imp 3152 3155
imp 1076 3156
+ 1026 713
= 3158 8
+ 51 713
+ 1621 3160
= 3161 1090
imp 3159 3162
imp 1076 3163
all 3164
+ 1041 732
= 3166 8
+ 51 732
+ 1628 3168
= 3169 281
imp 3167 3170
imp 1095 3171
all 3172
all 3173
spec 1948 678 1949
spec 3174 1 3175
spec 3165 2360 3176
spec 3157 20 3177
mp 1076 3178 1130
+ 1178 915
= 3180 2475
imp 1956 3181
imp 797 3182
= 3180 725
imp 1961 3184
imp 797 3185
all 3186
= 3180 281
imp 1961 3188
imp 816 3189
all 3190
all 3191
spec 2495 54 2496
spec 3192 54 3193
spec 3187 669 3194
spec 3183 106 3195
mp 797 3196 865
mp 1956 3197 1984
mp 3150 3179 3198
mp 3119 3148 3199
mp 3082 3117 3200
= 293 3079
= 310 0
= 3075 1658
imp 3203 3204
imp 1656 3205
= 303 0
+ 54 303
= 3208 11
imp 3207 3209
imp 1662 3210
all 3211
spec 1673 293 1674
spec 3212 1506 3213
spec 3206 3079 3214
mp 1654 3215 1721
= 1664 0
+ 1506 1001
+ 1505 1000
= 3219 3078
+ 1514 1011
= 3221 3084
+ 1519 1017
= 3223 3087
imp 3222 3224
imp 1076 3225
+ 1526 1025
= 3227 8
+ 1531 1031
= 3229 1090
imp 3228 3230
imp 1076 3231
all 3232
+ 1539 1040
= 3234 8
+ 1544 1046
= 3236 281
imp 3235 3237
imp 1095 3238
all 3239
all 3240
spec 1563 1000 1564
spec 3241 1 3242
spec 3233 3078 3243
spec 3226 0 3244
mp 1076 3245 1130
+ 1504 999
= 3247 3077
+ 1513 1010
= 3249 3083
+ 1574 1079
= 3251 3122
imp 3250 3252
imp 1076 3253
+ 1525 1024
= 3255 8
+ 1582 1087
= 3257 1090
imp 3256 3258
imp 1076 3259
all 3260
+ 1538 1039
= 3262 8
+ 1591 1098
= 3264 281
imp 3263 3265
imp 1095 3266
all 3267
all 3268
spec 1608 999 1609
spec 3269 1 3270
spec 3261 3077 3271
spec 3254 8 3272
mp 1076 3273 1130
+ 1002 998
= 3275 678
+ 1012 1009
= 3277 693
+ 1615 1136
= 3279 3153
imp 3278 3280
imp 1076 3281
+ 1026 1023
= 3283 8
+ 1621 1144
= 3285 1090
imp 3284 3286
imp 1076 3287
all 3288
+ 1041 1038
= 3290 8
+ 1628 1153
= 3292 281
imp 3291 3293
imp 1095 3294
all 3295
all 3296
spec 1948 998 1949
spec 3297 1 3298
spec 3289 678 3299
spec 3282 20 3300
mp 1076 3301 1130
+ 1178 1177
= 3303 915
imp 691 3304
imp 797 3305
= 3303 725
imp 1450 3307
imp 797 3308
all 3309
= 3303 281
imp 1450 3311
imp 816 3312
all 3313
all 3314
spec 2495 1 2496
spec 3315 54 3316
spec 3310 54 3317
spec 3306 106 3318
mp 797 3319 865
mp 691 3320 792
mp 3276 3302 3321
mp 3248 3274 3322
mp 3220 3246 3323
= 1664 1658
imp 1663 3325
imp 1656 3326
= 271 0
= 774 11
imp 3328 3329
imp 1662 3330
all 3331
spec 1673 106 1674
spec 3332 1506 3333
spec 3327 1001 3334
mp 1654 3335 1721
mp 1213 3336 1295
subst 3217 3218 3079 3324 3337
spec 261 106 372
subst 3203 932 3079 3338 3339
mp 3202 3216 3340
subst 3076 3080 2708 3201 3341
spec 261 293 372
subst 2892 1994 2708 3342 3343
mp 2888 3074 3344
subst 2703 2709 2521 2887 3345
mp 2680 2702 3346
mp 1477 3347 1834
subst 2507 2522 2363 2679 3348
mp 2506 2520 3349
subst 2359 2364 674 2505 3350
spec 261 602 372
subst 2356 2357 674 3351 3352
mp 2331 2355 3353
= 1 1300
= 1 1680
imp 2334 3356
spec 267 1 1683
spec 3357 1300 3358
= 1 1299
= 1 264
imp 2334 3361
spec 1692 1 1693
spec 3362 1299 3363
= 1 1298
= 1 1689
imp 2334 3366
spec 1702 1 1703
spec 3367 1298 3368
= 1 1
= 1 1699
imp 2334 3371
spec 1712 1 1713
spec 3372 1 3373
refl 1
law 3375
mp 3370 3374 3376
mp 3365 3369 3377
mp 3360 3364 3378
mp 3355 3359 3379
mp 2330 3354 3380
subst 665 2158 674 2329 3381
subst 665 674 656 2156 3382
mp 662 663 3383
intro 3384
mp 615 660 3385
+ 605 0
= 3387 593
imp 3388 83
all 3389
imp 3390 83
+ 621 0
= 3392 616
imp 3393 83
all 3394
imp 3395 83
+ 616 8
= 627 3397
imp 3398 83
all 3399
imp 3400 83
imp 584 3401
imp 3396 3402
+ 985 0
= 3404 639
imp 3405 83
all 3406
imp 3407 83
+ 987 0
+ 639 8
= 3409 3410
imp 3411 83
all 3412
imp 3413 83
imp 102 3414
imp 3408 3415
all 3416
+ 373 121
+ 749 3418
+ 3419 0
= 3420 106
imp 3421 83
all 3422
imp 3423 83
+ 3419 20
+ 3425 0
= 3426 129
imp 3427 83
all 3428
imp 3429 83
imp 102 3430
imp 3424 3431
all 3432
all 3433
spec 138 654 372
spec 3434 601 3435
spec 3417 655 3436
spec 3403 0 3437
+ 604 0
= 3439 311
imp 3440 83
all 3441
imp 3442 83
= 122 252
imp 3444 83
all 3445
imp 3446 83
= 510 274
imp 3448 83
all 3449
imp 3450 83
+ 620 0
= 3452 8
imp 3453 83
all 3454
imp 3455 83
+ 274 8
= 3392 3457
imp 3458 83
all 3459
imp 3460 83
imp 3456 3461
imp 3451 3462
= 526 638
imp 3464 83
all 3465
imp 3466 83
+ 1228 0
+ 638 8
= 3468 3469
imp 3470 83
all 3471
imp 3472 83
imp 102 3473
imp 3467 3474
all 3475
+ 749 0
= 3477 106
imp 3478 83
all 3479
imp 3480 83
+ 749 20
+ 3482 0
= 3483 129
imp 3484 83
all 3485
imp 3486 83
imp 102 3487
imp 3481 3488
all 3489
all 3490
spec 138 106 372
spec 3491 21 3492
spec 3476 150 3493
spec 3463 294 3494
= 106 21
= 510 8
imp 3497 83
all 3498
imp 3499 83
imp 1663 3500
spec 104 106 372
spec 3501 21 3502
= 0 252
refl 21
law 3505
subst 3504 21 106 372 3506
mp 3496 3503 3507
mp 3447 3495 3508
imp 1216 3456
spec 104 150 372
spec 3510 294 3511
mp 295 3512 372
mp 3443 3509 3513
mp 3391 3438 3514
mp 578 3515 372
mp 611 3386 3516
mp 600 603 3517
intro 3518
mp 579 592 3519
mp 570 572 3520
= 10 149
imp 3522 83
all 3523
imp 3524 83
imp 3525 83
spec 248 0 372
spec 247 9 3527
+ 605 149
s 3529
+ 3530 0
= 3531 3529
imp 3532 83
all 3533
imp 3534 83
+ 654 9
spec 162 3536 372
+ 593 9
+ 3538 0
= 3539 3529
imp 3540 83
all 3541
imp 3542 83
= 3531 3538
imp 3544 83
all 3545
imp 3546 83
+ 621 293
s 3548
+ 3549 0
+ 616 149
= 3550 3551
imp 3552 83
all 3553
imp 3554 83
+ 3551 0
= 3556 8
imp 3557 83
all 3558
imp 3559 83
= 3550 8
imp 3561 83
all 3562
imp 3563 83
imp 3560 3564
imp 3555 3565
+ 985 310
s 3567
+ 3568 0
= 3569 20
imp 3570 83
all 3571
imp 3572 83
= 3569 8
imp 3574 83
all 3575
imp 3576 83
imp 102 3577
imp 3573 3578
all 3579
+ 601 166
s 3536
spec 119 3582 372
spec 3580 3581 3583
spec 3566 3536 3584
+ 3582 1
= 3586 3581
spec 3545 1 372
+ 3530 1
= 3589 0
= 0 3538
= 3538 0
+ 55 1505
+ 2521 3593
+ 2362 1505
= 3595 673
+ 2369 1514
= 3597 703
+ 55 1514
+ 2527 3599
= 3600 708
imp 3598 3601
imp 797 3602
+ 2379 1526
= 3604 8
+ 55 1526
+ 2534 3606
= 3607 725
imp 3605 3608
imp 797 3609
all 3610
+ 2390 1539
= 3612 8
+ 55 1539
+ 2542 3614
= 3615 281
imp 3613 3616
imp 816 3617
all 3618
all 3619
spec 2561 1505 2562
spec 3620 54 3621
spec 3611 673 3622
spec 3603 0 3623
mp 797 3624 865
+ 2361 1504
= 3626 672
+ 2368 1513
= 3628 702
+ 2417 1574
= 3630 803
imp 3629 3631
imp 691 3632
+ 2378 1525
= 3634 8
+ 2424 1582
= 3636 725
imp 3635 3637
imp 691 3638
all 3639
+ 2389 1538
= 3641 8
+ 2432 1591
= 3643 281
imp 3642 3644
imp 730 3645
all 3646
all 3647
spec 2600 1504 2601
spec 3648 54 3649
spec 3640 672 3650
spec 3633 8 3651
mp 691 3652 792
+ 2360 1002
= 3654 671
+ 2367 1012
= 3656 701
+ 2448 1615
= 3658 874
imp 3657 3659
imp 691 3660
+ 2377 1026
= 3662 8
+ 2455 1621
= 3664 725
imp 3663 3665
imp 691 3666
all 3667
+ 2388 1041
= 3669 8
+ 2463 1628
= 3671 281
imp 3670 3672
imp 730 3673
all 3674
all 3675
spec 2639 1002 2640
spec 3676 54 3677
spec 3668 671 3678
spec 3661 20 3679
mp 691 3680 792
= 948 670
+ 2475 1178
= 3683 918
imp 3682 3684
imp 691 3685
= 948 8
= 3683 725
imp 3687 3688
imp 691 3689
all 3690
= 3683 281
imp 3687 3692
imp 730 3693
all 3694
all 3695
spec 2669 54 2670
spec 3696 54 3697
spec 3691 670 3698
spec 3686 106 3699
mp 691 3700 792
mp 3682 3701 959
mp 3655 3681 3702
mp 3627 3653 3703
mp 3596 3625 3704
= 166 3593
= 9 0
= 3538 2683
imp 3707 3708
imp 2682 3709
= 3551 11
imp 1990 3711
imp 2687 3712
all 3713
spec 2698 166 2699
spec 3714 2521 3715
spec 3710 3593 3716
mp 2680 3717 3346
= 2003 0
+ 1506 1301
+ 1505 1300
= 3721 1505
+ 1514 1307
= 3723 1514
+ 1519 1311
= 3725 3599
imp 3724 3726
imp 797 3727
+ 1526 1318
= 3729 8
+ 1531 1322
= 3731 725
imp 3730 3732
imp 797 3733
all 3734
+ 1539 1330
= 3736 8
+ 1544 1334
= 3738 281
imp 3737 3739
imp 816 3740
all 3741
all 3742
spec 2406 1300 2407
spec 3743 54 3744
spec 3735 1505 3745
spec 3728 0 3746
mp 797 3747 865
+ 1574 1365
= 3749 1574
imp 2045 3750
imp 1076 3751
+ 1582 1372
= 3753 1090
imp 2052 3754
imp 1076 3755
all 3756
+ 1591 1380
= 3758 281
imp 2060 3759
imp 1095 3760
all 3761
all 3762
spec 1608 1299 1609
spec 3763 1 3764
spec 3757 1504 3765
spec 3752 8 3766
mp 1076 3767 1130
mp 2043 3768 2093
mp 3722 3748 3769
= 2003 1658
imp 98 3771
imp 1656 3772
spec 1673 0 1674
spec 1672 1506 3774
spec 3773 1301 3775
mp 1654 3776 1721
mp 1477 3777 1834
subst 3719 3720 3593 3770 3778
spec 261 0 372
subst 3707 260 3593 3779 3780
mp 3706 3718 3781
subst 3592 3594 674 3705 3782
refl 3581
law 3784
subst 3591 3581 674 3783 3785
= 3582 674
= 3530 2332
= 3589 2335
imp 2334 3789
imp 3788 3790
= 3549 8
+ 3549 1
= 3793 11
imp 2334 3794
imp 3792 3795
all 3796
= 3568 8
+ 3568 20
= 3799 11
imp 251 3800
imp 3798 3801
all 3802
all 3803
spec 258 3582 372
spec 3804 1 3805
spec 3797 674 3806
spec 3791 2157 3807
= 3530 0
+ 54 3536
+ 54 3529
= 3811 0
= 3536 2363
= 3529 0
= 3811 1658
imp 3814 3815
imp 1656 3816
= 3548 0
+ 54 3548
= 3819 11
imp 3818 3820
imp 1662 3821
all 3822
spec 1673 3536 1674
spec 3823 1506 3824
spec 3817 2363 3825
mp 1654 3826 1721
+ 681 1844
+ 680 1843
= 3829 2362
+ 695 1848
= 3831 2369
+ 705 1851
= 3833 2372
imp 3832 3834
imp 691 3835
+ 715 1856
= 3837 8
+ 722 1859
= 3839 725
imp 3838 3840
imp 691 3841
all 3842
+ 734 1865
= 3844 8
+ 741 1868
= 3846 281
imp 3845 3847
imp 730 3848
all 3849
all 3850
spec 764 1843 787
spec 3851 54 3852
spec 3843 2362 3853
spec 3836 0 3854
mp 691 3855 792
+ 679 1504
= 3857 2361
+ 694 1513
= 3859 2368
+ 800 1884
= 3861 2417
imp 3860 3862
imp 797 3863
+ 714 1525
= 3865 8
+ 809 1891
= 3867 725
imp 3866 3868
imp 797 3869
all 3870
+ 733 1538
= 3872 8
+ 819 1899
= 3874 281
imp 3873 3875
imp 816 3876
all 3877
all 3878
spec 837 1504 860
spec 3879 54 3880
spec 3871 2361 3881
spec 3864 8 3882
mp 797 3883 865
+ 678 1002
= 3885 2360
+ 693 1012
= 3887 2367
+ 871 1615
= 3889 2448
imp 3888 3890
imp 691 3891
+ 713 1026
= 3893 8
+ 880 1621
= 3895 725
imp 3894 3896
imp 691 3897
all 3898
+ 732 1041
= 3900 8
+ 889 1628
= 3902 281
imp 3901 3903
imp 730 3904
all 3905
all 3906
spec 906 1002 907
spec 3907 54 3908
spec 3899 2360 3909
spec 3892 20 3910
mp 691 3911 792
+ 915 1178
= 3913 2475
imp 1956 3914
imp 691 3915
= 3913 725
imp 1961 3917
imp 691 3918
all 3919
= 3913 281
imp 1961 3921
imp 730 3922
all 3923
all 3924
spec 940 54 941
spec 3925 54 3926
spec 3920 669 3927
spec 3916 106 3928
mp 691 3929 792
mp 1956 3930 1984
mp 3886 3912 3931
mp 3858 3884 3932
mp 3830 3856 3933
= 3529 974
imp 1990 3935
imp 972 3936
= 3548 11
imp 1501 3938
imp 978 3939
all 3940
spec 992 9 993
spec 3941 681 3942
spec 3937 1844 3943
mp 970 3944 1838
mp 1989 3945 2147
subst 3814 3828 2363 3934 3946
mp 3813 3827 3947
subst 3812 2364 674 2505 3948
spec 261 3536 372
subst 3809 3810 674 3949 3950
mp 3787 3808 3951
mp 2330 3952 3380
subst 3590 2158 674 2329 3953
subst 3590 674 3581 3786 3954
mp 3587 3588 3955
intro 3956
mp 3547 3585 3957
+ 593 0
= 3959 605
imp 3960 83
all 3961
imp 3962 83
+ 616 0
= 3964 621
imp 3965 83
all 3966
imp 3967 83
+ 621 8
= 3556 3969
imp 3970 83
all 3971
imp 3972 83
imp 185 3973
imp 3968 3974
+ 639 0
= 3976 985
imp 3977 83
all 3978
imp 3979 83
+ 2693 0
+ 985 8
= 3981 3982
imp 3983 83
all 3984
imp 3985 83
imp 102 3986
imp 3980 3987
all 3988
s 749
s 3990
+ 272 3991
+ 3992 0
= 3993 106
imp 3994 83
all 3995
imp 3996 83
+ 3992 20
+ 3998 0
= 3999 129
imp 4000 83
all 4001
imp 4002 83
imp 102 4003
imp 3997 4004
all 4005
all 4006
spec 138 601 372
spec 4007 654 4008
spec 3989 166 4009
spec 3975 9 4010
= 312 604
imp 4012 83
all 4013
imp 4014 83
+ 252 0
= 4016 121
imp 4017 83
all 4018
imp 4019 83
+ 274 0
= 4021 271
imp 4022 83
all 4023
imp 4024 83
= 305 8
imp 4026 83
all 4027
imp 4028 83
+ 271 8
= 3964 4030
imp 4031 83
all 4032
imp 4033 83
imp 4029 4034
imp 4025 4035
+ 638 0
= 4037 270
imp 4038 83
all 4039
imp 4040 83
+ 2903 0
+ 270 8
= 4042 4043
imp 4044 83
all 4045
imp 4046 83
imp 102 4047
imp 4041 4048
all 4049
+ 272 0
= 4051 106
imp 4052 83
all 4053
imp 4054 83
+ 272 20
+ 4056 0
= 4057 129
imp 4058 83
all 4059
imp 4060 83
imp 102 4061
imp 4055 4062
all 4063
all 4064
spec 138 21 372
spec 4065 106 4066
spec 4050 294 4067
spec 4036 150 4068
= 4021 8
imp 4070 83
all 4071
imp 4072 83
imp 2913 4073
spec 104 21 372
spec 4074 106 4075
mp 292 4076 372
mp 4020 4069 4077
= 294 150
imp 2892 4029
spec 104 294 372
spec 4080 150 4081
= 0 604
refl 150
law 4084
subst 4083 150 294 372 4085
mp 4079 4082 4086
mp 4015 4078 4087
mp 3963 4011 4088
mp 3525 4089 372
mp 3543 3958 4090
mp 3535 3537 4091
intro 4092
mp 3526 3528 4093
mp 185 3521 4094
intro 4095
intro 4096
gen 4097
gen 4098
gen 4099
gen 4100
mp 302 566 4101
intro 4102
* 749 8
+ 4104 271
* 270 8
+ 4106 121
+ 4105 4107
= 4108 0
* 272 0
+ 4110 274
+ 749 270
* 4112 8
+ 4113 638
= 4114 0
+ 70 274
* 106 8
+ 4117 638
+ 4117 0
= 4118 4119
refl 4116
law 4121
subst 4120 274 8 372 4122
+ 64 638
= 4114 4124
refl 4111
law 4126
subst 4125 272 20 372 4127
subst 4115 4116 281 4123 4128
* 0 271
* 0 270
+ 106 121
+ 4131 4132
+ 4130 4133
= 0 4114
+ 4130 4131
+ 4136 4132
* 8 270
* 8 749
+ 4138 4139
+ 4140 0
+ 4139 0
+ 4138 4142
= 4141 4143
* 20 749
+ 4145 8
+ 4146 0
+ 4145 11
= 4147 4148
all 4149
spec 26 4130 372
spec 4150 4131 4151
spec 4144 4132 4152
+ 4136 274
+ 4140 638
= 4155 4141
+ 0 271
= 510 4157
spec 18 121 372
spec 4158 106 4159
refl 4154
law 4161
subst 4156 274 4132 4160 4162
+ 0 638
= 4114 4164
= 4113 0
+ 271 270
* 4167 0
+ 270 749
* 4169 8
= 4170 0
+ 278 276
+ 4106 4104
= 4173 0
+ 4130 276
+ 4138 4104
+ 4138 0
= 4176 4177
* 749 0
* 0 749
= 4179 4180
spec 66 270 372
spec 4181 0 4182
refl 4175
law 4184
subst 4178 276 4131 4183 4185
+ 0 4104
= 4173 4187
= 276 4131
spec 66 271 372
spec 4189 0 4190
refl 4172
law 4192
subst 4188 278 4130 4191 4193
subst 4174 4175 4136 4186 4194
* 4169 0
+ 276 4179
= 4196 4197
+ 749 8
* 4199 0
+ 4179 59
= 4200 4201
all 4202
spec 80 271 372
spec 4203 270 4204
spec 4198 0 4205
subst 4171 4172 4136 4195 4206
= 4113 64
+ 0 749
= 3477 4209
spec 18 270 372
spec 4210 271 4211
refl 4110
law 4213
subst 4208 272 4167 4212 4214
subst 4166 4168 4136 4207 4215
subst 4165 4110 4136 4216 4127
subst 4115 4154 4137 4163 4217
subst 4115 4137 4134 4153 4218
subst 4135 4111 4134 4219 4127
+ 4131 121
+ 4130 106
+ 4221 4222
+ 4139 271
+ 4138 121
+ 4224 4225
= 4226 0
+ 4130 4132
+ 4131 4228
+ 4139 4177
= 4230 4143
v n8
* 20 4232
+ 4233 11
+ 4233 0
+ 8 4235
= 4234 4236
all 4237
spec 37 4131 372
spec 4238 4130 4239
spec 4231 4132 4240
+ 121 4222
+ 4131 4242
+ 271 4225
+ 4139 4244
= 4245 4142
= 4244 0
+ 4130 274
+ 4138 638
= 4249 4177
refl 4248
law 4251
subst 4250 274 4132 4160 4252
+ 271 4177
+ 4138 510
= 4254 4255
+ 270 11
+ 8 526
= 4257 4258
all 4259
spec 37 121 372
spec 4260 4130 4261
spec 4256 106 4262
subst 4247 4248 4228 4253 4263
refl 4243
law 4265
subst 4246 4242 4228 4264 4266
+ 4224 0
+ 4139 510
= 4268 4269
+ 4233 8
+ 4271 0
= 4272 4234
all 4273
spec 26 4131 372
spec 4274 121 4275
spec 4270 4222 4276
subst 4227 4243 4229 4267 4277
subst 4227 4229 4134 4241 4278
+ 4221 279
+ 4224 4107
= 4281 4268
+ 0 121
= 4107 4283
refl 279
law 4285
subst 4284 278 4130 4191 4286
refl 4280
law 4288
subst 4282 279 4222 4287 4289
+ 0 4107
= 4108 4291
= 4105 4157
refl 277
law 4294
subst 4293 276 4131 4183 4295
refl 280
law 4297
subst 4292 277 4221 4296 4298
subst 4109 4280 4223 4290 4299
subst 4109 4223 4134 4279 4300
subst 4109 4134 4111 4220 4301
subst 4109 4111 281 4129 4302
intro 4303
intro 4304
gen 4305
gen 4306
gen 4307
gen 4308
gen 4309
gen 4310
gen 4311
mp 291 4103 4312
intro 4313
+ 682 8
= 0 4315
= 4315 0
spec 6 0 372
= 4315 16
refl 264
law 4320
subst 4319 263 1 1267 4321
subst 4317 5 0 4318 4322
subst 4316 264 0 4323 4321
subst 251 0 264 4324 372
intro 4325
gen 4326
gen 4327
gen 4328
mp 269 4314 4329
intro 4330
spec 18 0 372
spec 17 54 4332
+ 8 54
= 0 4334
= 4334 0
s 2
s 2117
= 4338 166
refl 4337
law 4340
subst 4339 2 0 1792 4341
addS 0 1
law 4343
subst 4336 4337 166 4342 4344
refl 960
law 4346
subst 4335 960 166 4345 4347
subst 3707 960 260 4333 4348
gen 4349
mp 262 4331 4350
intro 4351
= 274 0
+ 8 20
+ 20 106
= 4355 28
refl 4354
law 4357
subst 4356 20 0 372 4358
+ 0 106
= 274 4360
refl 252
law 4362
subst 4361 106 8 372 4363
subst 4353 4354 11 4359 4364
intro 4365
intro 4366
gen 4367
gen 4368
gen 4369
gen 4370
mp 259 4352 4371
intro 4372
imp 177 83
spec 244 0 372
spec 243 8 4375
mp 4374 4376 372
mp 185 372 4377
intro 4378
dne 4379
intro 4380
gen 4381
gen 4382
mp 249 4373 4383
intro 4384
imp 207 83
spec 188 0 372
spec 187 8 4387
imp 115 83
= 11 106
imp 4390 83
all 4391
imp 4392 83
imp 4389 4393
spec 179 8 372
spec 4394 0 4395
mp 173 4396 372
mp 177 4388 4397
imp 251 115
spec 104 8 372
spec 4399 0 4400
refl 0
law 4402
subst 207 0 8 372 4403
mp 98 4401 4404
mp 102 372 4405
intro 4406
mp 4386 4398 4407
intro 4408
gen 4409
gen 4410
mp 245 4385 4411
intro 4412
+ 20 54
+ 4414 0
= 4415 4334
imp 4416 83
all 4417
imp 4418 83
+ 417 0
= 4420 21
imp 4421 83
all 4422
imp 4423 83
= 122 20
imp 4425 83
all 4426
imp 4427 83
imp 4424 4428
all 4429
spec 147 8 372
spec 4430 0 4431
spec 145 54 4432
= 150 4334
imp 4434 83
all 4435
imp 4436 83
= 4415 149
imp 4438 83
all 4439
imp 4440 83
+ 106 54
+ 4442 0
= 4443 293
imp 4444 83
all 4445
imp 4446 83
= 321 8
imp 4448 83
all 4449
imp 4450 83
= 4443 8
imp 4452 83
all 4453
imp 4454 83
imp 4451 4455
imp 4447 4456
+ 121 54
+ 4458 0
= 4459 20
imp 4460 83
all 4461
imp 4462 83
= 4459 8
imp 4464 83
all 4465
imp 4466 83
imp 102 4467
imp 4463 4468
all 4469
spec 119 4334 372
spec 4470 9 4471
spec 4457 960 4472
= 4334 9
= 4414 0
imp 4475 4455
spec 104 4334 372
spec 4476 9 4477
= 28 45
spec 18 8 372
spec 4479 54 4480
= 0 4414
s 1736
= 4483 166
refl 4338
law 4485
subst 4484 2117 8 2119 4486
addS 8 1
law 4488
subst 4475 4338 9 4487 4489
refl 4334
law 4491
subst 4482 4334 9 4490 4492
subst 1990 4334 2003 4481 4493
refl 9
law 4495
subst 414 9 2003 4494 4496
subst 4475 2003 9 4497 4481
mp 4474 4478 4498
mp 4441 4473 4499
= 10 4334
imp 4501 83
all 4502
imp 4503 83
= 321 149
imp 4505 83
all 4506
imp 4507 83
imp 185 4451
imp 4508 4509
= 419 20
imp 4511 83
all 4512
imp 4513 83
imp 102 486
imp 4514 4515
all 4516
spec 119 9 372
spec 4517 166 4518
spec 4510 960 4519
mp 154 4520 372
= 166 960
imp 3707 185
spec 104 166 372
spec 4523 960 4524
subst 4335 960 260 4333 4347
subst 3707 260 960 4526 4349
mp 4522 4525 4527
mp 4504 4521 4528
mp 4437 4500 4529
mp 4419 4433 4530
intro 4531
gen 4532
gen 4533
mp 238 4413 4534
intro 4535
mp 227 372 372
intro 4537
intro 4538
mp 230 372 4539
intro 4540
dne 4541
mp 226 4542 372
intro 4543
intro 4544
gen 4545
gen 4546
gen 4547
mp 235 4536 4548
intro 4549
mp 216 372 372
intro 4551
intro 4552
mp 218 372 4553
intro 4554
dne 4555
spec 86 8 372
mp 214 4556 4557
intro 4558
gen 4559
gen 4560
mp 222 4550 4561
intro 4562
mp 198 372 372
intro 4564
intro 4565
mp 205 372 4566
intro 4567
dne 4568
spec 91 8 372
mp 197 4569 4570
= 0 2111
refl 5
law 4573
subst 4572 5 0 4318 4574
subst 98 5 8 4571 4575
intro 4576
gen 4577
gen 4578
mp 210 4563 4579
intro 4580
= 150 20
imp 4582 83
all 4583
imp 4584 83
spec 162 8 372
= 321 20
imp 4587 83
all 4588
imp 4589 83
imp 102 4451
imp 4590 4591
spec 4517 0 4518
spec 4592 8 4593
imp 251 83
imp 4595 4451
imp 115 4596
spec 188 8 372
spec 4597 0 4598
mp 102 4599 372
mp 181 4600 372
mp 185 4594 4601
mp 177 4602 372
mp 4585 4586 4603
intro 4604
dne 4605
intro 4606
intro 4607
gen 4608
gen 4609
mp 193 4581 4610
intro 4611
spec 171 0 372
mp 165 4613 372
= 419 106
imp 4615 83
all 4616
imp 4617 83
spec 4616 0 372
+ 310 8
= 4620 0
= 0 106
= 0 127
refl 129
law 4624
subst 4623 129 20 372 4625
refl 20
law 4627
subst 4622 20 129 4626 4628
= 4620 122
= 0 20
refl 8
law 4632
subst 4631 8 166 372 4633
+ 54 4360
+ 106 166
+ 121 9
= 0 4637
= 4637 0
+ 106 260
+ 121 2003
= 4641 0
+ 54 107
+ 54 417
= 4644 260
= 122 4283
spec 18 106 372
spec 4646 0 4647
refl 4643
law 4649
subst 4645 107 4360 4648 4650
+ 121 260
+ 54 122
= 4652 4653
+ 271 11
+ 8 510
= 4655 4656
all 4657
spec 37 106 372
spec 4658 54 4659
spec 4654 0 4660
subst 4642 4643 4635 4651 4661
= 4637 122
refl 4636
law 4664
subst 4663 166 260 4349 4665
subst 4639 4640 4635 4662 4666
subst 4638 4636 4635 4667 4665
+ 932 0
+ 1664 8
= 4670 0
+ 1664 0
= 4672 4653
+ 2003 0
+ 54 11
= 4674 4675
all 4676
spec 26 54 372
spec 4677 106 4678
spec 4673 0 4679
subst 4671 4643 4635 4651 4680
= 4620 16
spec 4646 54 4647
= 0 4458
= 4458 0
s 1253
+ 121 1
s 4687
= 4688 166
refl 4686
law 4690
subst 4689 1253 106 1255 4691
addS 106 1
law 4693
subst 4685 4686 293 4692 4694
refl 4442
law 4696
subst 4684 4442 293 4695 4697
subst 3203 4442 932 4683 4698
refl 321
law 4700
subst 4682 293 932 4699 4701
subst 4621 4669 4635 4681 4702
subst 4621 4635 4636 4668 4703
subst 4630 166 8 4634 4704
subst 4621 129 20 4629 4705
mp 4587 4619 4706
intro 4707
mp 4618 372 4708
intro 4709
gen 4710
mp 169 4614 4711
intro 4712
dne 4713
mp 4590 372 4714
intro 4715
= 106 107
subst 207 0 1 372 4403
= 0 1253
refl 1736
law 4720
subst 4719 1736 20 1738 4721
subst 4717 1 0 4718 4722
subst 1657 28 8 372 4723
mp 40 372 4724
intro 4725
dne 4726
mp 4590 372 4727
intro 4728
mp 165 4716 4729
intro 4730
dne 4731
mp 4590 372 4732
intro 4733
gen 4734
mp 101 372 4735
intro 4736
dne 4737
intro 4738
intro 4739
gen 4740
gen 4741
mp 189 4612 4742
intro 4743
imp 246 570
all 4745
imp 179 4746
all 4747
imp 91 83
= 11 1
imp 4750 83
all 4751
imp 4752 83
imp 4749 4753
all 4754
ind 179
spec 91 0 372
mp 91 372 4757
intro 4758
dne 4759
intro 4760
gen 4761
mp 4755 4756 4762
= 28 293
imp 4764 83
all 4765
imp 4766 83
= 11 310
imp 4768 83
all 4769
imp 4770 83
spec 156 0 372
spec 155 20 4772
imp 548 83
= 11 121
imp 4775 83
all 4776
imp 4777 83
imp 4774 4778
spec 4779 0 372
imp 548 544
spec 156 20 372
spec 4781 0 4782
mp 115 4783 372
subst 486 166 8 4634 4784
mp 4590 372 4785
intro 4786
mp 4389 4780 4787
mp 4393 4773 4788
subst 4771 166 8 4634 4789
mp 4767 372 4790
intro 4791
gen 4792
mp 169 4614 4793
intro 4794
dne 4795
mp 570 372 4796
intro 4797
spec 91 9 372
subst 589 1 0 4718 4799
mp 570 372 4800
intro 4801
mp 165 4798 4802
intro 4803
dne 4804
intro 4805
gen 4806
intro 4807
gen 4808
mp 4748 4763 4809
mp 180 4744 4810
intro 4811
= 166 1
imp 4813 83
= 9 166
imp 4815 83
all 4816
imp 4817 83
imp 4814 4818
imp 171 4819
all 4820
imp 3370 83
= 1 166
imp 4823 83
all 4824
imp 4825 83
imp 4822 4826
ind 171
mp 3370 372 3376
intro 4829
dne 4830
intro 4831
mp 4827 4828 4832
= 166 166
spec 4816 0 372
refl 166
law 4836
mp 4834 4835 4837
intro 4838
intro 4839
intro 4840
gen 4841
mp 4821 4833 4842
mp 172 4812 4843
intro 4844
nz 0
law 4846
+ 8 166
= 4848 2117
+ 0 9
= 4850 2
= 9 1
imp 4851 4852
+ 0 149
= 4854 16
= 149 8
imp 4855 4856
all 4857
spec 49 166 372
spec 4858 1 4859
spec 4853 8 4860
+ 20 9
= 4862 0
+ 149 8
= 4864 0
= 0 1736
refl 2117
law 4867
subst 4866 2117 8 2119 4868
subst 4865 8 2117 4869 372
+ 54 16
= 0 4864
+ 1502 8
= 4873 0
+ 54 21
= 4875 260
spec 4479 0 4480
refl 4675
law 4878
subst 4876 11 16 4877 4879
+ 1502 0
+ 54 28
= 4881 4882
spec 4677 8 4678
spec 4883 0 4884
subst 4874 4675 4871 4880 4885
= 4864 16
refl 10
law 4888
subst 4887 9 2003 4494 4889
subst 4865 4674 4871 4886 4890
subst 4872 10 4871 4891 4889
+ 8 260
+ 20 2003
= 4894 0
+ 20 260
= 4896 4882
+ 106 11
+ 8 107
= 4898 4899
all 4900
spec 37 8 372
spec 4901 54 4902
spec 4897 0 4903
subst 4895 4675 4871 4880 4904
= 4862 28
refl 4848
law 4907
subst 4906 166 260 4349 4908
subst 4863 4893 4871 4905 4909
subst 4863 4871 10 4892 4910
subst 4863 10 2117 4870 4911
mp 4849 4861 4912
mp 4813 4847 4913
mp 83 372 4914
intro 4915
gen 4916
mp 160 372 4917
intro 4918
dne 4919
intro 4920
gen 4921
mp 163 4845 4922
intro 4923
spec 4506 0 372
= 604 166
= 0 129
refl 28
law 4928
subst 4927 28 8 372 4929
subst 4631 8 28 4930 4633
+ 54 45
s 28
s 129
= 0 4934
= 4934 0
+ 45 54
+ 8 106
+ 4938 54
= 4939 0
+ 0 1502
= 4893 4675
spec 37 0 372
spec 36 54 4943
spec 4942 20 4944
+ 0 4414
+ 8 4442
= 4947 11
= 107 4360
spec 18 20 372
spec 4949 54 4950
refl 4946
law 4952
subst 4948 4414 1502 4951 4953
+ 4938 0
= 4955 4899
spec 26 0 372
spec 25 20 4957
spec 4956 54 4958
subst 4940 4946 4941 4954 4959
subst 4940 4941 4932 4945 4960
s 45
= 0 4939
+ 45 1
s 4964
+ 4938 1
s 4966
= 4967 166
add0 45
law 4969
refl 4965
law 4971
subst 4968 4964 45 4970 4972
addS 45 1
law 4974
subst 4940 4965 4962 4973 4975
refl 4937
law 4977
subst 4963 4937 4962 4976 4978
= 4934 166
spec 4949 0 4950
refl 4933
law 4982
subst 4980 28 45 4981 4983
subst 4936 4962 4937 4979 4984
subst 4936 4937 4932 4961 4985
subst 4935 4933 4932 4986 4983
+ 932 8
= 4988 0
+ 54 129
= 4990 260
refl 4882
law 4992
subst 4991 28 45 4981 4993
= 4669 4643
spec 4677 20 4678
spec 4995 0 4996
subst 4989 4882 4932 4994 4997
= 604 16
= 0 4442
= 4442 0
= 4686 166
refl 4483
law 5003
subst 5002 1736 20 1738 5004
addS 20 1
law 5006
subst 5001 4483 149 5005 5007
refl 4414
law 5009
subst 5000 4414 149 5008 5010
subst 1501 4414 1502 4951 5011
subst 4999 149 1502 5012 4085
subst 1216 4881 4932 4998 5013
subst 1216 4932 4933 4987 5014
subst 4926 28 8 4931 5015
mp 151 4925 5016
intro 5017
mp 4508 372 5018
intro 5019
gen 5020
mp 101 372 5021
intro 5022
dne 5023
intro 5024
gen 5025
gen 5026
mp 157 4924 5027
intro 5028
spec 124 0 372
+ 107 8
= 5031 21
= 4420 107
= 417 106
imp 5033 5034
+ 3061 0
= 5036 11
= 3061 8
imp 5037 5038
all 5039
spec 43 107 372
spec 5040 20 5041
spec 5035 8 5042
+ 417 20
= 5044 0
+ 0 4938
+ 127 8
= 0 5047
= 5047 0
+ 20 121
+ 5050 8
= 5051 0
+ 8 4360
spec 4901 0 4902
spec 35 106 5054
+ 20 417
= 5056 28
refl 4899
law 5058
subst 5057 107 4360 4648 5059
+ 5050 0
+ 20 122
= 5061 5062
= 140 4898
all 5064
spec 26 8 372
spec 5065 106 5066
spec 5063 0 5067
subst 5052 4899 5053 5060 5068
subst 5052 5053 5046 5055 5069
= 5047 16
spec 4646 8 4647
refl 140
law 5073
subst 5071 129 4938 5072 5074
subst 5049 4955 5046 5070 5075
subst 5048 140 5046 5076 5074
+ 4360 8
+ 8 121
+ 5079 20
= 5080 0
+ 0 129
+ 8 127
= 5083 11
refl 5082
law 5085
subst 5084 129 4938 5072 5086
+ 5079 0
+ 8 122
= 5088 5089
spec 25 106 4957
spec 5090 8 5091
subst 5081 5082 5046 5087 5092
= 5044 45
refl 5031
law 5095
subst 5094 107 4360 4648 5096
subst 5045 5078 5046 5093 5097
subst 5045 5046 140 5077 5098
subst 5045 140 21 372 5099
mp 5032 5043 5100
mp 108 5030 5101
intro 5102
mp 126 372 5103
intro 5104
gen 5105
mp 143 372 5106
intro 5107
dne 5108
intro 5109
gen 5110
gen 5111
gen 5112
mp 148 5029 5113
intro 5114
+ 271 106
+ 5116 0
= 5117 127
imp 5118 83
all 5119
imp 5120 83
+ 270 121
+ 5122 0
= 5123 5116
imp 5124 83
all 5125
imp 5126 83
+ 5116 11
= 5128 127
spec 5125 11 372
+ 5122 21
= 5131 4360
= 0 271
= 0 1228
refl 4030
law 5135
subst 5134 4030 121 372 5136
refl 121
law 5138
subst 5133 121 4030 5137 5139
= 5131 3468
= 0 417
refl 107
law 5143
subst 5142 107 20 372 5144
subst 4622 20 107 5145 4628
= 5131 0
+ 106 271
+ 8 5148
+ 0 5149
+ 4030 107
+ 1228 417
= 0 5152
= 5152 0
+ 8 271
+ 5155 4360
+ 20 270
+ 5157 5079
= 5158 0
+ 0 5148
+ 8 5160
spec 35 5148 5054
+ 271 4360
+ 8 5163
+ 270 5079
+ 20 5165
= 5166 28
= 5165 0
+ 0 5116
+ 8 5122
= 5170 11
+ 0 270
= 526 5172
spec 18 271 372
spec 5173 106 5174
refl 5169
law 5176
subst 5171 5116 5148 5175 5177
+ 749 11
+ 8 3477
= 5179 5180
all 5181
spec 37 271 372
spec 5182 0 5183
spec 4259 106 5184
subst 5168 5169 5160 5178 5185
refl 5164
law 5187
subst 5167 5163 5160 5186 5188
+ 5157 0
+ 20 526
= 5190 5191
spec 5065 271 5066
spec 5192 4360 5193
subst 5159 5164 5161 5189 5194
subst 5159 5161 5150 5162 5195
+ 5155 107
+ 5157 417
= 5198 5190
refl 5197
law 5200
subst 5199 107 4360 4648 5201
+ 0 417
= 5152 5203
spec 5173 8 5174
refl 5151
law 5206
subst 5204 4030 5155 5205 5207
subst 5154 5197 5156 5202 5208
subst 5154 5156 5150 5196 5209
subst 5153 5151 5150 5210 5207
+ 5148 16
+ 121 270
+ 5213 4354
= 5214 0
+ 0 5155
+ 106 5216
+ 8 5157
+ 121 5218
= 5219 0
+ 106 5155
+ 0 5221
+ 121 5157
+ 8 5223
= 5224 11
+ 121 28
= 5226 5062
spec 4658 8 4659
spec 5227 271 5228
refl 5222
law 5230
subst 5225 5221 5149 5229 5231
+ 121 11
= 5233 5089
spec 4658 0 4659
spec 5234 5155 5235
subst 5220 5222 5150 5232 5236
+ 271 16
+ 106 5238
+ 270 4354
+ 121 5240
= 5241 122
= 5240 0
+ 0 4030
+ 8 1228
= 5245 11
refl 5244
law 5247
subst 5246 4030 5155 5205 5248
spec 4259 8 5184
subst 5243 5244 5216 5249 5250
refl 5239
law 5252
subst 5242 5238 5216 5251 5253
+ 5213 0
+ 121 526
= 5255 5256
+ 4030 0
= 5258 4655
all 5259
spec 26 106 372
spec 5260 271 5261
spec 5257 16 5262
subst 5215 5239 5217 5254 5263
subst 5215 5217 5150 5237 5264
+ 5148 11
+ 5213 21
= 5267 5255
refl 5266
law 5269
subst 5268 11 16 4877 5270
+ 0 21
= 5131 5272
refl 5128
law 5274
subst 5273 5116 5148 5175 5275
subst 5147 5266 5212 5271 5276
subst 5147 5212 5150 5265 5277
subst 5147 5150 5151 5211 5278
subst 5141 107 20 5146 5279
subst 5132 4030 121 5140 5280
mp 5129 5130 5281
intro 5282
mp 5127 372 5283
intro 5284
gen 5285
mp 110 372 5286
intro 5287
dne 5288
mp 5121 372 5289
intro 5290
gen 5291
mp 125 372 5292
intro 5293
dne 5294
intro 5295
intro 5296
gen 5297
gen 5298
gen 5299
gen 5300
mp 139 5115 5301
intro 5302
= 510 106
imp 5304 83
all 5305
imp 5306 83
= 5233 20
spec 5305 11 372
+ 271 21
= 5310 0
= 5310 16
= 0 121
= 0 3061
refl 417
law 5315
subst 5314 417 106 372 5316
refl 106
law 5318
subst 5313 106 417 5317 5319
+ 0 5079
+ 3061 8
= 0 5322
= 5322 0
+ 20 271
+ 5325 8
= 5326 0
+ 8 4283
spec 35 121 5054
+ 20 4030
= 5330 28
spec 4158 0 4159
refl 5089
law 5333
subst 5331 122 4283 5332 5334
+ 5325 0
+ 20 510
= 5336 5337
spec 5065 121 5066
spec 5338 0 5339
subst 5327 5089 5328 5335 5340
subst 5327 5328 5321 5329 5341
= 5322 16
spec 4158 8 4159
refl 4420
law 5345
subst 5343 417 5079 5344 5346
subst 5324 5088 5321 5342 5347
subst 5323 4420 5321 5348 5346
+ 121 16
+ 271 4354
= 5351 0
+ 8 3061
= 5353 11
refl 5203
law 5355
subst 5354 417 5079 5344 5356
spec 4260 0 4261
spec 4657 8 5358
subst 5352 5203 5321 5357 5359
= 5310 510
refl 5233
law 5362
subst 5361 11 16 4877 5363
subst 5311 5350 5321 5360 5364
subst 5311 5321 4420 5349 5365
subst 5312 417 106 5320 5366
subst 5311 107 20 5146 5367
mp 5308 5309 5368
intro 5369
mp 5307 372 5370
intro 5371
gen 5372
mp 110 372 5373
intro 5374
dne 5375
mp 4428 372 5376
intro 5377
gen 5378
mp 110 372 5379
intro 5380
dne 5381
intro 5382
intro 5383
gen 5384
gen 5385
gen 5386
mp 120 5303 5387
intro 5388
= 2117 0
spec 100 1 372
= 1736 0
subst 5392 8 0 372 2119
mp 5390 5391 5393
intro 5394
intro 5395
gen 5396
gen 5397
mp 105 5389 5398
intro 5399
= 960 166
spec 94 54 372
subst 296 166 260 4349 4837
subst 4336 260 166 5403 4333
mp 5401 5402 5404
intro 5405
gen 5406
mp 97 5400 5407
intro 5408
spec 89 0 372
mp 6 5410 4318
intro 5411
gen 5412
mp 92 5409 5413
intro 5414
spec 84 1 372
mp 3 5416 1792
intro 5417
gen 5418
mp 87 5415 5419
intro 5420
* 252 8
= 5422 0
* 0 21
* 8 252
= 5425 0
* 0 20
+ 5427 64
* 8 106
* 8 20
+ 5429 5430
= 5431 0
+ 70 64
+ 4117 5430
= 5434 4119
spec 66 0 372
spec 65 8 5436
refl 5433
law 5438
subst 5435 64 59 5437 5439
+ 0 5430
= 5431 5441
spec 65 20 5436
refl 5428
law 5444
subst 5442 5427 70 5443 5445
subst 5432 5433 77 5440 5446
* 8 107
+ 5429 59
= 5448 5449
spec 74 0 372
spec 73 20 5451
spec 5450 8 5452
subst 5426 5428 77 5447 5453
* 252 0
* 0 252
= 5455 5456
spec 66 21 372
spec 5457 0 5458
subst 5423 5424 77 5454 5459
gen 5460
gen 5461
gen 5462
mp 81 5421 5463
intro 5464
* 20 4848
* 20 166
+ 69 5467
= 5466 5468
imp 72 5469
all 5470
* 8 2
* 8 1
+ 59 5473
= 5472 5474
ind 72
* 20 2117
= 5477 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 5481 5482
* 20 1
= 0 5484
mul0 8
law 5486
refl 5473
law 5488
subst 5485 5473 1 5487 5489
refl 5480
law 5491
subst 5483 1 5473 5490 5492
= 0 5481
add0 59
law 5495
subst 5494 5480 59 5496 5492
subst 5479 5480 5474 5493 5497
= 5477 70
refl 5472
law 5500
subst 5499 2 0 1792 5501
subst 5478 59 5474 5498 5502
mp 5475 5476 5503
* 106 4862
= 5505 0
* 20 12
s 21
* 106 5508
= 5509 0
+ 68 20
* 106 21
+ 5512 106
= 5513 0
+ 71 20
* 106 20
+ 5516 4117
+ 5517 106
= 5518 0
+ 70 20
+ 69 5520
+ 4117 106
+ 5516 5522
+ 5516 0
= 5523 5524
* 106 9
= 0 5526
mulS 20 0
law 5528
refl 5467
law 5530
subst 5527 5467 5520 5529 5531
refl 5521
law 5533
subst 5525 5520 5467 5532 5534
+ 5517 0
+ 5516 4119
= 5536 5537
* 121 106
+ 5539 8
+ 5540 0
+ 5539 11
= 5541 5542
all 5543
spec 26 69 372
spec 5544 70 5545
spec 5538 20 5546
subst 5519 5521 5468 5535 5547
= 5513 4360
refl 5511
law 5550
subst 5549 68 71 372 5551
subst 5514 5515 5468 5548 5552
mulS 20 11
law 5554
subst 5510 5511 5468 5553 5555
* 106 0
= 5505 5557
addS 8 0
law 5559
refl 5466
law 5561
subst 5558 4848 12 5560 5562
subst 5506 5507 5468 5556 5563
intro 5564
gen 5565
mp 5471 5504 5566
gen 5567
gen 5568
mp 75 5465 5569
intro 5570
* 8 166
* 166 8
= 5572 5573
imp 65 5574
all 5575
* 0 1
= 5577 51
ind 65
= 5473 0
= 0 677
refl 51
law 5582
subst 5581 51 1 1289 5583
mul0 0
law 5585
subst 5580 1 51 5584 5586
mp 5578 5579 5587
* 20 9
= 5589 0
+ 59 8
+ 69 20
= 5592 0
+ 64 8
* 9 20
= 0 5595
spec 62 0 372
spec 61 8 5597
refl 5573
law 5599
subst 5596 5573 5594 5598 5600
= 5592 45
refl 5591
law 5603
subst 5602 59 64 372 5604
subst 5593 5594 5573 5601 5605
mulS 8 0
law 5607
subst 5590 5591 5573 5606 5608
intro 5609
gen 5610
mp 5576 5588 5611
gen 5612
mp 67 5571 5613
intro 5614
* 9 166
+ 5572 166
= 5616 5617
imp 61 5618
all 5619
* 166 1
+ 5577 1
= 5621 5622
ind 61
* 9 1
= 5625 0
+ 5473 1
= 0 5627
add0 5577
law 5629
refl 5622
law 5631
subst 5628 5622 5577 5630 5632
= 0 5473
refl 5577
law 5635
subst 5634 5577 1 5586 5636
subst 2334 5577 5622 5633 5637
mul0 166
law 5639
subst 5626 1 5622 5638 5640
mp 5623 5624 5641
* 149 9
= 5643 0
+ 58 9
* 149 8
+ 5646 149
= 5647 0
+ 60 9
+ 69 8
+ 5650 149
= 5651 0
+ 60 8
s 5653
+ 5650 20
s 5655
= 5656 0
+ 5591 0
s 5658
+ 5592 8
s 5660
= 5661 0
+ 5591 166
+ 5592 9
= 5664 4850
= 0 5589
refl 5572
law 5667
subst 5666 5572 5591 5608 5668
refl 5663
law 5670
subst 5665 5591 5572 5669 5671
= 0 5664
addS 5591 0
law 5674
subst 5673 5663 5659 5675 5671
subst 5662 5663 5617 5672 5676
= 5656 166
+ 5650 0
+ 5482 8
= 5679 5680
+ 5516 8
+ 5682 0
+ 5524 8
= 5683 5684
all 5685
spec 32 59 372
spec 5686 0 5687
spec 5681 8 5688
refl 5654
law 5690
subst 5678 5653 5658 5689 5691
subst 5657 5659 5617 5677 5692
addS 60 8
law 5694
subst 5652 5654 5617 5693 5695
= 5647 4854
refl 5645
law 5698
subst 5697 58 60 372 5699
subst 5648 5649 5617 5696 5700
mulS 9 0
law 5702
subst 5644 5645 5617 5701 5703
intro 5704
gen 5705
mp 5620 5642 5706
gen 5707
mp 63 5615 5708
intro 5709
* 54 166
= 5711 166
imp 56 5712
all 5713
* 54 1
= 5715 1
ind 56
mul0 54
law 5718
mp 5716 5717 5719
* 54 9
= 5721 0
+ 666 54
= 5723 0
s 1177
+ 666 1
s 5726
= 5727 0
s 55
s 666
= 5730 166
refl 5729
law 5732
subst 5731 55 0 372 5733
= 5727 166
add0 55
law 5736
refl 5725
law 5738
subst 5735 1177 55 5737 5739
subst 5728 5729 166 5734 5740
addS 55 1
law 5742
subst 5724 5725 166 5741 5743
mulS 54 0
law 5745
subst 5722 915 166 5744 5746
intro 5747
gen 5748
mp 5714 5720 5749
mp 57 5710 5750
intro 5751
* 1 166
= 5753 1
imp 52 5754
all 5755
* 1 1
= 5757 1
ind 52
mul0 1
law 5760
mp 5758 5759 5761
* 1 9
= 5763 0
+ 677 1
= 5765 0
add0 51
law 5767
subst 5766 51 1 372 5768
mulS 1 0
law 5770
subst 5764 1445 1 5769 5771
intro 5772
gen 5773
mp 5756 5762 5774
mp 53 5752 5775
intro 5776
= 107 28
= 106 20
imp 5778 5779
= 122 11
imp 5781 3056
all 5782
spec 43 20 372
spec 5783 8 5784
spec 5780 0 5785
= 129 0
= 4938 0
spec 17 8 4332
subst 5788 16 11 5789 372
subst 5787 45 11 5790 4981
mp 39 5786 5791
intro 5792
gen 5793
gen 5794
gen 5795
mp 50 5777 5796
intro 5797
+ 20 166
= 5799 4848
imp 5800 40
imp 41 5801
all 5802
= 2117 2
imp 5804 98
ind 41
subst 5392 2 0 1792 372
subst 251 2117 0 5807 4869
intro 5808
mp 5805 5806 5809
= 4933 12
inj 28 11
law 5812
+ 106 9
= 5814 0
subst 5815 4848 12 5560 372
= 0 5814
addS 20 0
law 5818
refl 5799
law 5820
subst 5817 5799 4933 5819 5821
subst 4936 5799 12 5816 5822
mp 5811 5813 5823
mp 39 372 5824
intro 5825
intro 5826
gen 5827
mp 5803 5810 5828
gen 5829
gen 5830
mp 44 5798 5831
intro 5832
+ 106 21
= 5834 0
+ 252 8
= 5836 0
+ 4354 0
+ 4355 0
+ 20 107
= 5839 5840
spec 5065 20 5066
spec 5841 0 5842
= 5836 16
spec 4949 8 4950
refl 22
law 5846
subst 5844 21 4354 5845 5847
subst 5837 5838 34 5843 5848
= 0 5836
+ 106 28
= 4016 5851
= 4420 5233
all 5853
spec 26 20 372
spec 5854 8 5855
spec 5852 0 5856
subst 5850 22 23 5857 5847
subst 5835 22 34 5849 5858
gen 5859
gen 5860
gen 5861
mp 38 5833 5862
intro 5863
+ 20 16
+ 129 20
= 0 5866
spec 5854 0 5855
spec 5064 8 5868
refl 29
law 5870
subst 5867 29 5865 5869 5871
= 5834 107
refl 23
law 5874
subst 5873 11 16 4877 5875
subst 5835 5865 29 5872 5876
subst 5837 23 29 5877 5857
gen 5878
gen 5879
gen 5880
mp 33 5864 5881
intro 5882
+ 21 166
+ 20 4848
= 5884 5885
imp 24 5886
all 5887
+ 11 1
+ 8 2
= 5889 5890
ind 24
+ 21 1
= 5893 0
= 21 28
= 0 2117
refl 2
law 5897
subst 5896 2 0 1792 5898
refl 11
law 5900
subst 5895 0 2 5899 5901
add0 11
law 5903
subst 5894 11 5890 5902 5904
mp 5891 5892 5905
+ 252 9
= 5907 0
s 22
s 5836
= 5910 0
s 23
s 5834
= 5913 0
+ 20 12
+ 106 5508
= 5916 107
= 0 4862
subst 5918 4848 12 5560 4908
refl 5915
law 5920
subst 5917 12 4848 5919 5921
= 0 5916
addS 20 11
law 5924
subst 5923 5915 5912 5925 5921
subst 5914 5915 5885 5922 5926
= 5910 166
refl 5909
law 5929
subst 5928 22 23 372 5930
subst 5911 5912 5885 5927 5931
addS 21 0
law 5933
subst 5908 5909 5885 5932 5934
intro 5935
gen 5936
mp 5888 5906 5937
gen 5938
gen 5939
mp 27 5883 5940
intro 5941
+ 166 8
= 4848 5943
imp 17 5944
all 5945
= 2 5
ind 17
subst 5390 0 5 4575 1792
mp 5947 5948 5949
= 5508 0
s 16
+ 9 20
= 0 5953
spec 14 0 372
spec 13 8 5955
refl 5943
law 5957
subst 5954 5943 5952 5956 5958
= 5508 166
refl 12
law 5961
subst 5960 11 16 372 5962
subst 5951 5952 5943 5959 5963
subst 4863 12 5943 5964 5560
intro 5965
gen 5966
mp 5946 5950 5967
gen 5968
mp 19 5942 5969
intro 5970
+ 9 166
s 4848
= 5972 5973
imp 13 5974
all 5975
+ 166 1
= 5977 4337
ind 13
+ 9 1
= 5980 0
subst 4815 0 2 5899 4837
add0 166
law 5983
subst 5981 166 4337 5982 5984
mp 5978 5979 5985
+ 149 9
= 5987 0
s 10
s 4864
= 5990 0
s 12
s 5508
= 5993 166
refl 5992
law 5995
subst 5994 12 4848 5919 5996
= 5990 166
refl 5989
law 5999
subst 5998 10 12 372 6000
subst 5991 5992 5973 5997 6001
addS 9 0
law 6003
subst 5988 5989 5973 6002 6004
intro 6005
gen 6006
mp 5976 5986 6007
gen 6008
mp 15 5971 6009
intro 6010
+ 1 166
= 6012 166
imp 6 6013
all 6014
ind 6
mp 1076 6016 1744
+ 1 9
= 6018 0
s 5
s 2111
= 6021 166
refl 6020
law 6023
subst 6022 5 0 372 6024
addS 1 0
law 6026
subst 6019 6020 166 6025 6027
intro 6028
gen 6029
mp 6015 6017 6030
mp 7 6011 6031
intro 6032
gen 1792
mp 4 6033 6034"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((0 + n5) = (Nat.succ (Nat.succ n0))) → False)) → False) → ((0 + n4) = (Nat.succ (Nat.succ n0)))) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n0)) + n5) = 0) → False)) → False) → (n4 = 0)) → False)) → False) → (n4 = (Nat.succ (Nat.succ n0))))) → ((((∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n0)) + n5) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ (Nat.succ n0)))) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n0)) + n5) = (Nat.succ (Nat.succ n0))) → False)) → False) → (n4 = 0)) → False)) → False) → (n4 = 0))) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) → False)) → False) → ((((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((Nat.succ n1) + n3) = (Nat.succ (Nat.succ n0)))) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1)) → False)) → False) → (n3 = 0)) → False)) → False) → (n3 = (Nat.succ n2))))) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((((∃ n5 : Nat, ((0 + n5) = (Nat.succ (Nat.succ n0)))) → ((0 + n4) = (Nat.succ (Nat.succ n0)))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ n0)) + n5) = 0)) → (n4 = 0))) → (n4 = (Nat.succ (Nat.succ n0))))) ∧ ((∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ (Nat.succ n0)) + n5) = (Nat.succ (Nat.succ n0)))) → (((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ (Nat.succ n0)))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ n0)) + n5) = (Nat.succ (Nat.succ n0)))) → (n4 = 0))) → (n4 = 0))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ n0))) → ((((∃ n4 : Nat, ((n1 + n4) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n2 = 0))) → ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ (Nat.succ n0)))) → (((Nat.succ n1) + n3) = (Nat.succ (Nat.succ n0)))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1))) → (n3 = 0))) → (n3 = (Nat.succ n2))))))))))) :=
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
