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
s 0
v n0
+ 1 2
v n4
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
+ 0 2
= 11 4
imp 12 7
all 13
imp 14 7
v n2
v n1
+ 16 17
= 18 0
imp 15 19
+ 4 2
= 21 0
imp 22 7
all 23
imp 24 7
z
= 17 26
imp 25 27
imp 28 7
imp 20 29
imp 30 7
+ 16 2
= 32 4
imp 33 7
all 34
imp 35 7
+ 17 2
= 37 0
imp 36 38
= 21 16
imp 40 7
all 41
imp 42 7
= 2 26
imp 43 44
imp 45 7
imp 39 46
imp 47 7
= 2 16
imp 48 49
imp 31 50
imp 10 51
all 52
all 53
all 54
all 55"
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
+ 119 0
= 130 21
imp 131 83
all 132
imp 133 83
imp 134 101
all 135
all 136
all 137
s 20
+ 139 0
= 140 9
imp 141 83
all 142
imp 143 83
imp 92 144
all 145
all 146
= 10 8
imp 148 83
all 149
imp 150 83
imp 151 83
all 152
= 0 1
imp 154 83
s 0
= 8 156
imp 157 83
all 158
imp 159 83
imp 155 160
all 161
imp 92 83
= 11 20
imp 164 83
all 165
imp 166 83
imp 163 167
all 168
all 169
imp 88 83
= 140 8
imp 172 83
all 173
imp 174 83
imp 171 175
imp 92 176
all 177
all 178
imp 167 88
imp 92 180
all 181
all 182
= 28 96
imp 184 83
all 185
imp 186 83
imp 187 164
imp 101 154
imp 189 83
imp 188 190
imp 191 83
imp 192 188
all 193
all 194
all 195
imp 144 92
all 197
all 198
= 11 96
imp 200 83
all 201
imp 202 83
imp 192 203
all 204
all 205
all 206
= 10 20
imp 208 83
all 209
imp 210 83
imp 163 211
all 212
all 213
imp 175 83
imp 215 167
all 216
all 217
= 96 8
= 20 0
+ 96 20
= 221 11
imp 220 222
imp 219 223
all 224
all 225
all 226
all 227
+ 54 0
= 156 229
all 230
* 1 20
+ 232 0
= 8 233
imp 88 234
all 235
all 236
all 237
v n6
v n5
+ 239 240
= 241 20
+ 111 96
= 243 8
* 239 0
+ 245 111
* 240 0
+ 247 96
+ 246 248
+ 70 8
= 249 250
imp 244 251
imp 242 252
all 253
all 254
all 255
all 256
all 257
all 258
all 259
= 21 96
= 0 20
imp 200 262
imp 261 263
all 264
all 265
all 266
all 267
= 221 111
= 28 111
= 0 96
imp 270 271
imp 269 272
+ 111 8
= 274 240
= 11 240
= 0 111
imp 276 277
imp 275 278
all 279
= 21 239
= 11 239
imp 282 262
imp 281 283
all 284
all 285
hyp
spec 267 96 287
spec 286 20 288
spec 280 8 289
spec 273 0 290
mp 261 291 287
mp 200 292 287
intro 293
imp 270 83
all 295
imp 296 83
imp 297 200
= 112 20
imp 299 83
all 300
imp 301 83
imp 302 154
imp 303 83
imp 298 304
imp 305 83
= 97 240
imp 307 83
all 308
imp 309 83
imp 310 270
+ 240 0
= 312 96
imp 313 83
all 314
imp 315 83
imp 316 154
imp 317 83
imp 311 318
imp 319 83
imp 320 311
= 28 239
imp 322 83
all 323
imp 324 83
imp 325 276
+ 239 0
= 327 20
imp 328 83
all 329
imp 330 83
imp 331 154
imp 332 83
imp 326 333
imp 334 83
imp 335 326
all 336
spec 195 96 287
spec 337 8 338
spec 321 0 339
mp 306 340 287
= 97 111
imp 342 83
all 343
imp 344 83
imp 345 261
= 8 1
imp 116 347
imp 348 83
imp 346 349
imp 350 83
= 112 240
imp 352 83
all 353
imp 354 83
imp 355 342
= 312 111
imp 357 83
all 358
imp 359 83
imp 360 154
imp 361 83
imp 356 362
imp 363 83
imp 276 83
all 365
imp 366 83
imp 364 367
imp 282 83
all 369
imp 370 83
imp 335 371
all 372
spec 206 96 287
spec 373 20 374
spec 368 8 375
mp 351 376 287
mp 297 341 377
mp 200 294 378
intro 379
imp 364 356
spec 337 20 338
spec 381 8 382
mp 351 383 287
s 96
+ 385 0
s 111
= 386 387
imp 388 83
all 389
imp 390 83
+ 387 0
= 392 9
imp 393 83
all 394
imp 395 83
= 112 8
imp 397 83
all 398
imp 399 83
imp 396 400
spec 198 20 287
spec 401 96 402
mp 391 403 287
mp 345 384 404
mp 261 380 405
intro 406
intro 407
intro 408
gen 409
gen 410
gen 411
gen 412
intro 413
spec 182 0 287
spec 181 20 415
= 386 8
imp 417 83
all 418
imp 419 83
imp 420 83
= 392 8
imp 422 83
all 423
imp 424 83
imp 425 83
= 11 111
imp 427 83
all 428
imp 429 83
imp 426 430
spec 217 20 287
spec 431 0 432
+ 221 111
+ 434 8
s 435
+ 436 0
= 437 435
imp 438 83
all 439
imp 440 83
+ 21 96
+ 442 0
spec 152 443 287
+ 111 21
+ 445 385
+ 446 0
= 447 435
imp 448 83
all 449
imp 450 83
= 437 446
imp 452 83
all 453
imp 454 83
+ 243 240
+ 456 20
s 457
+ 458 0
+ 240 221
+ 460 387
= 459 461
imp 462 83
all 463
imp 464 83
+ 461 0
= 466 8
imp 467 83
all 468
imp 469 83
= 459 8
imp 471 83
all 472
imp 473 83
imp 470 474
imp 465 475
+ 240 111
+ 477 239
+ 478 96
s 479
+ 480 0
= 481 20
imp 482 83
all 483
imp 484 83
= 481 8
imp 486 83
all 487
imp 488 83
imp 92 489
imp 485 490
all 491
+ 96 11
+ 493 139
s 443
spec 109 495 287
spec 492 494 496
spec 476 443 497
+ 495 1
= 499 494
spec 453 1 287
+ 436 1
= 502 0
* 54 8
* 54 20
* 54 96
+ 506 54
+ 505 507
+ 504 508
+ 55 509
= 0 446
= 446 0
+ 506 1
+ 232 513
+ 504 514
+ 55 515
* 1 8
* 1 96
+ 518 54
+ 505 519
+ 517 520
+ 51 521
+ 516 522
+ 515 521
= 524 509
+ 54 1
= 526 54
* 54 111
+ 528 1
+ 518 529
+ 505 530
* 1 111
+ 532 54
+ 506 533
+ 232 534
+ 531 535
+ 528 54
+ 506 537
+ 505 538
= 536 539
+ 55 531
+ 51 535
+ 541 542
+ 55 539
= 543 544
imp 540 545
imp 527 546
* 54 240
+ 548 1
+ 532 549
+ 506 550
* 1 240
+ 552 54
+ 528 553
+ 518 554
+ 551 555
= 556 8
+ 55 551
+ 51 555
+ 558 559
+ 55 8
= 560 561
imp 557 562
imp 527 563
all 564
= 526 20
* 54 239
+ 567 1
+ 552 568
+ 528 569
* 1 239
+ 571 54
+ 548 572
+ 532 573
+ 570 574
= 575 8
+ 55 570
+ 51 574
+ 577 578
= 579 250
imp 576 580
imp 566 581
all 582
all 583
v n7
* 54 585
+ 586 1
+ 571 587
+ 548 588
+ 589 96
= 590 8
+ 55 589
+ 51 96
+ 592 593
= 594 250
imp 591 595
imp 566 596
all 597
all 598
all 599
+ 55 111
+ 601 593
= 602 250
imp 244 603
imp 566 604
all 605
all 606
all 607
all 608
+ 54 240
= 610 20
+ 601 248
= 612 250
imp 244 613
imp 611 614
all 615
all 616
all 617
all 618
all 619
spec 259 54 287
spec 620 1 621
spec 609 515 622
spec 600 521 623
spec 584 54 624
spec 565 509 625
spec 547 0 626
spec 3 54 287
mp 527 627 628
+ 514 520
= 630 508
+ 530 534
= 632 538
+ 55 530
+ 51 534
+ 634 635
+ 55 538
= 636 637
imp 633 638
imp 527 639
+ 550 554
= 641 8
+ 55 550
+ 51 554
+ 643 644
= 645 561
imp 642 646
imp 527 647
all 648
+ 569 573
= 650 8
+ 55 569
+ 51 573
+ 652 653
= 654 250
imp 651 655
imp 566 656
all 657
all 658
+ 588 96
= 660 8
+ 55 588
+ 662 593
= 663 250
imp 661 664
imp 566 665
all 666
all 667
all 668
spec 609 514 622
spec 669 520 670
spec 659 54 671
spec 649 508 672
spec 640 8 673
mp 527 674 628
+ 513 519
= 676 507
+ 1 54
= 678 54
+ 529 533
= 680 537
+ 51 529
+ 55 533
+ 682 683
+ 55 537
= 684 685
imp 681 686
imp 679 687
+ 549 553
= 689 8
+ 51 549
+ 55 553
+ 691 692
= 693 561
imp 690 694
imp 679 695
all 696
= 678 20
+ 568 572
= 699 8
+ 51 568
+ 55 572
+ 701 702
= 703 250
imp 700 704
imp 698 705
all 706
all 707
+ 587 96
= 709 8
+ 51 587
+ 55 96
+ 711 712
= 713 250
imp 710 714
imp 698 715
all 716
all 717
all 718
+ 51 111
+ 720 712
= 721 250
imp 244 722
imp 698 723
all 724
all 725
all 726
all 727
+ 1 240
= 729 20
+ 720 248
= 731 250
imp 244 732
imp 730 733
all 734
all 735
all 736
all 737
all 738
spec 259 1 287
spec 739 54 740
spec 728 513 741
spec 719 519 742
spec 708 54 743
spec 697 507 744
spec 688 20 745
spec 6 54 287
mp 679 746 747
+ 55 1
+ 51 54
+ 749 750
+ 55 54
= 751 752
imp 679 753
imp 527 754
= 678 8
= 751 561
imp 756 757
imp 527 758
all 759
= 751 250
imp 756 761
imp 566 762
all 763
all 764
+ 1 96
= 766 8
+ 749 593
= 768 250
imp 767 769
imp 566 770
all 771
all 772
all 773
spec 609 1 622
spec 774 54 775
spec 765 54 776
spec 760 54 777
spec 755 96 778
mp 527 779 628
mp 679 780 747
mp 677 748 781
mp 631 675 782
mp 525 629 783
= 139 522
= 493 516
+ 504 531
= 445 787
= 385 0
+ 787 0
= 446 790
imp 789 791
imp 788 792
= 460 8
= 387 0
= 461 11
imp 795 796
imp 794 797
all 798
+ 239 243
= 800 8
+ 800 20
= 802 11
imp 220 803
imp 801 804
all 805
all 806
spec 227 493 287
spec 807 139 808
spec 799 516 809
spec 793 522 810
= 445 0
+ 517 514
+ 51 813
+ 518 1
+ 232 815
+ 504 816
+ 55 817
+ 814 818
+ 813 817
= 820 515
+ 232 530
+ 532 1
+ 518 823
+ 505 824
+ 822 825
= 826 531
+ 51 822
+ 55 825
+ 828 829
= 830 541
imp 827 831
imp 679 832
+ 518 550
+ 552 1
+ 532 835
+ 506 836
+ 834 837
= 838 8
+ 51 834
+ 55 837
+ 840 841
= 842 561
imp 839 843
imp 679 844
all 845
+ 532 569
+ 571 1
+ 552 848
+ 528 849
+ 847 850
= 851 8
+ 51 847
+ 55 850
+ 853 854
= 855 250
imp 852 856
imp 698 857
all 858
all 859
+ 552 588
+ 861 96
= 862 8
+ 51 861
+ 864 712
= 865 250
imp 863 866
imp 698 867
all 868
all 869
all 870
spec 728 813 741
spec 871 817 872
spec 860 54 873
spec 846 515 874
spec 833 0 875
mp 679 876 747
+ 514 816
= 878 514
+ 530 824
= 880 530
+ 51 530
+ 55 824
+ 882 883
= 884 634
imp 881 885
imp 679 886
+ 550 836
= 888 8
+ 51 550
+ 55 836
+ 890 891
= 892 561
imp 889 893
imp 679 894
all 895
+ 569 849
= 897 8
+ 51 569
+ 55 849
+ 899 900
= 901 250
imp 898 902
imp 698 903
all 904
all 905
+ 51 588
+ 907 712
= 908 250
imp 661 909
imp 698 910
all 911
all 912
all 913
spec 728 514 741
spec 914 816 915
spec 906 54 916
spec 896 514 917
spec 887 8 918
mp 679 919 747
+ 513 815
= 921 513
+ 1 1
= 923 1
+ 529 823
= 925 529
+ 51 823
+ 682 927
= 928 682
imp 926 929
imp 924 930
+ 549 835
= 932 8
+ 51 835
+ 691 934
+ 51 8
= 935 936
imp 933 937
imp 924 938
all 939
= 923 20
+ 568 848
= 942 8
+ 51 848
+ 701 944
= 945 250
imp 943 946
imp 941 947
all 948
all 949
+ 711 593
= 951 250
imp 710 952
imp 941 953
all 954
all 955
all 956
+ 720 593
= 958 250
imp 244 959
imp 941 960
all 961
all 962
all 963
all 964
spec 739 1 740
spec 965 513 966
spec 957 815 967
spec 950 1 968
spec 940 513 969
spec 931 20 970
spec 3 1 287
mp 924 971 972
+ 51 1
+ 749 974
= 975 749
imp 924 976
imp 527 977
= 923 8
= 975 561
imp 979 980
imp 527 981
all 982
= 975 250
imp 979 984
imp 566 985
all 986
all 987
spec 774 1 775
spec 988 54 989
spec 983 1 990
spec 978 96 991
mp 527 992 628
mp 924 993 972
mp 922 973 994
mp 879 920 995
mp 821 877 996
= 11 818
= 96 814
+ 517 822
= 111 1000
= 21 0
+ 1000 0
= 445 1003
imp 1002 1004
imp 1001 1005
= 240 8
= 221 0
= 460 11
imp 1008 1009
imp 1007 1010
all 1011
= 239 8
+ 239 20
= 1014 11
imp 220 1015
imp 1013 1016
all 1017
all 1018
spec 227 96 287
spec 1019 11 1020
spec 1012 814 1021
spec 1006 818 1022
= 0 1000
= 1000 0
spec 6 96 287
+ 1 813
+ 1 822
= 1028 5
= 822 0
+ 1 514
+ 1 530
= 1032 5
= 530 0
+ 1 513
+ 1 529
= 1036 5
= 529 0
+ 96 1
add0 96
law 1040
= 529 2
spec 56 96 287
refl 513
law 1044
subst 1042 506 96 1043 1045
subst 1038 1039 96 1041 1046
refl 1035
law 1048
subst 1037 513 96 1047 1049
+ 0 529
= 530 1051
spec 52 20 287
refl 514
law 1054
subst 1052 232 1 1053 1055
subst 1034 1035 766 1050 1056
subst 1034 766 96 1026 1057
refl 1031
law 1059
subst 1033 514 96 1058 1060
+ 0 530
= 822 1062
spec 52 8 287
refl 813
law 1065
subst 1063 517 1 1064 1066
subst 1030 1031 766 1061 1067
subst 1030 766 96 1026 1068
refl 1027
law 1070
subst 1029 813 96 1069 1071
+ 0 822
= 1000 1073
spec 52 0 287
refl 814
law 1076
subst 1074 51 1 1075 1077
subst 1025 1027 766 1072 1078
subst 1025 766 96 1026 1079
subst 1024 814 96 1080 1077
mp 999 1023 1081
+ 51 817
+ 517 816
+ 55 1084
+ 1083 1085
+ 817 1084
= 1087 817
+ 232 824
+ 825 1089
= 1090 825
+ 51 825
+ 55 1089
+ 1092 1093
= 1094 829
imp 1091 1095
imp 679 1096
+ 518 836
+ 837 1098
= 1099 8
+ 51 837
+ 55 1098
+ 1101 1102
= 1103 561
imp 1100 1104
imp 679 1105
all 1106
+ 532 849
+ 850 1108
= 1109 8
+ 51 850
+ 55 1108
+ 1111 1112
= 1113 250
imp 1110 1114
imp 698 1115
all 1116
all 1117
* 1 585
+ 1119 1
+ 571 1120
+ 548 1121
+ 1122 96
= 1123 8
+ 51 1122
+ 1125 712
= 1126 250
imp 1124 1127
imp 698 1128
all 1129
all 1130
all 1131
spec 728 817 741
spec 1132 1084 1133
spec 1118 54 1134
spec 1107 817 1135
spec 1097 0 1136
mp 679 1137 747
+ 816 816
= 1139 816
+ 824 824
= 1141 824
+ 51 824
+ 883 1143
= 1144 883
imp 1142 1145
imp 527 1146
+ 836 836
= 1148 8
+ 51 836
+ 891 1150
= 1151 561
imp 1149 1152
imp 527 1153
all 1154
+ 849 849
= 1156 8
+ 51 849
+ 900 1158
= 1159 250
imp 1157 1160
imp 566 1161
all 1162
all 1163
+ 1121 96
= 1165 8
+ 55 1121
+ 1167 593
= 1168 250
imp 1166 1169
imp 566 1170
all 1171
all 1172
all 1173
spec 609 816 622
spec 1174 816 1175
spec 1164 54 1176
spec 1155 816 1177
spec 1147 8 1178
mp 527 1179 628
+ 815 815
= 1181 815
+ 823 823
= 1183 823
+ 927 927
= 1185 927
imp 1184 1186
imp 924 1187
+ 835 835
= 1189 8
+ 934 934
= 1191 936
imp 1190 1192
imp 924 1193
all 1194
+ 848 848
= 1196 8
+ 944 944
= 1198 250
imp 1197 1199
imp 941 1200
all 1201
all 1202
+ 1120 96
= 1204 8
+ 51 1120
+ 1206 593
= 1207 250
imp 1205 1208
imp 941 1209
all 1210
all 1211
all 1212
spec 965 815 966
spec 1213 815 1214
spec 1203 1 1215
spec 1195 815 1216
spec 1188 20 1217
mp 924 1218 972
+ 974 974
= 1220 974
imp 924 1221
imp 924 1222
= 1220 936
imp 979 1224
imp 924 1225
all 1226
= 1220 250
imp 979 1228
imp 941 1229
all 1230
all 1231
+ 974 593
= 1233 250
imp 767 1234
imp 941 1235
all 1236
all 1237
all 1238
spec 965 1 966
spec 1239 1 1240
spec 1232 1 1241
spec 1227 1 1242
spec 1223 96 1243
mp 924 1244 972
mp 924 1245 972
mp 1182 1219 1246
mp 1140 1180 1247
mp 1088 1138 1248
= 0 1085
= 8 1083
+ 517 825
= 20 1252
+ 1252 0
= 21 1254
imp 88 1255
imp 1253 1256
= 111 8
= 117 11
imp 220 1259
imp 1258 1260
all 1261
all 1262
spec 227 8 287
spec 1263 0 1264
spec 225 1083 1265
spec 1257 1085 1266
= 0 1252
= 1252 0
+ 1 8
spec 6 8 287
+ 1 817
+ 1 825
= 1273 5
= 825 0
+ 8 1
add0 8
law 1277
+ 8 816
+ 20 824
= 1280 28
= 824 0
add0 1
law 1283
+ 1 815
+ 1 823
= 1286 5
= 823 0
= 823 2
spec 52 96 287
refl 815
law 1291
subst 1289 518 1 1290 1292
subst 1288 923 1 1284 1293
refl 1285
law 1295
subst 1287 815 1 1294 1296
+ 0 823
= 824 1298
refl 816
law 1300
subst 1299 232 1 1053 1301
subst 1282 1285 923 1297 1302
subst 1282 923 1 1284 1303
refl 1279
law 1305
subst 1281 816 1 1304 1306
+ 0 824
= 825 1308
spec 56 8 287
refl 817
law 1311
subst 1309 504 8 1310 1312
subst 1275 1279 1276 1307 1313
subst 1275 1276 8 1278 1314
refl 1272
law 1316
subst 1274 817 8 1315 1317
+ 0 825
= 1252 1319
refl 1083
law 1321
subst 1320 51 1 1075 1322
subst 1269 1272 1270 1318 1323
subst 1269 1270 8 1271 1324
subst 1268 1083 8 1325 1322
mp 1251 1267 1326
+ 504 1089
= 0 1328
= 1328 0
add0 0
law 1331
+ 0 1084
+ 8 1089
= 1334 11
= 1089 0
+ 1 816
+ 1 824
= 1338 5
refl 1337
law 1340
subst 1339 816 1 1304 1341
= 1089 1308
refl 1084
law 1344
subst 1343 517 1 1064 1345
subst 1336 1337 923 1342 1346
subst 1336 923 1 1284 1347
refl 1333
law 1349
subst 1335 1084 1 1348 1350
+ 0 1089
= 1328 1352
spec 56 0 287
refl 1085
law 1355
subst 1353 55 0 1354 1356
subst 1330 1333 2 1351 1357
subst 1330 2 0 1332 1358
subst 1329 1085 0 1359 1356
mp 1250 1327 1360
subst 1002 1086 818 1249 1361
mp 998 1082 1362
subst 812 819 516 997 1363
mp 786 811 1364
+ 54 20
+ 54 96
= 1367 0
+ 232 519
+ 517 1369
+ 51 1370
+ 505 815
+ 517 1372
+ 51 1373
+ 1371 1374
+ 1370 1373
= 1376 521
+ 518 533
+ 232 1378
+ 506 823
+ 232 1380
+ 1379 1381
= 1382 535
+ 51 1379
+ 51 1381
+ 1384 1385
= 1386 542
imp 1383 1387
imp 924 1388
+ 532 553
+ 518 1390
+ 528 835
+ 518 1392
+ 1391 1393
= 1394 8
+ 51 1391
+ 51 1393
+ 1396 1397
= 1398 936
imp 1395 1399
imp 924 1400
all 1401
+ 552 572
+ 532 1403
+ 548 848
+ 532 1405
+ 1404 1406
= 1407 8
+ 51 1404
+ 51 1406
+ 1409 1410
= 1411 250
imp 1408 1412
imp 941 1413
all 1414
all 1415
+ 1119 54
+ 571 1417
+ 552 1418
+ 1419 96
= 1420 8
+ 51 1419
+ 1422 593
= 1423 250
imp 1421 1424
imp 941 1425
all 1426
all 1427
all 1428
spec 965 1370 966
spec 1429 1373 1430
spec 1416 1 1431
spec 1402 521 1432
spec 1389 0 1433
mp 924 1434 972
+ 1369 1372
= 1436 520
+ 1378 1380
= 1438 534
+ 51 1378
+ 51 1380
+ 1440 1441
= 1442 635
imp 1439 1443
imp 924 1444
+ 1390 1392
= 1446 8
+ 51 1390
+ 51 1392
+ 1448 1449
= 1450 936
imp 1447 1451
imp 924 1452
all 1453
+ 1403 1405
= 1455 8
+ 51 1403
+ 51 1405
+ 1457 1458
= 1459 250
imp 1456 1460
imp 941 1461
all 1462
all 1463
+ 1418 96
= 1465 8
+ 51 1418
+ 1467 593
= 1468 250
imp 1466 1469
imp 941 1470
all 1471
all 1472
all 1473
spec 965 1369 966
spec 1474 1372 1475
spec 1464 1 1476
spec 1454 520 1477
spec 1445 8 1478
mp 924 1479 972
+ 519 815
= 1481 519
+ 533 823
= 1483 533
+ 51 533
+ 55 823
+ 1485 1486
= 1487 683
imp 1484 1488
imp 679 1489
+ 553 835
= 1491 8
+ 51 553
+ 55 835
+ 1493 1494
= 1495 561
imp 1492 1496
imp 679 1497
all 1498
+ 572 848
= 1500 8
+ 51 572
+ 55 848
+ 1502 1503
= 1504 250
imp 1501 1505
imp 698 1506
all 1507
all 1508
+ 1417 96
= 1510 8
+ 51 1417
+ 1512 712
= 1513 250
imp 1511 1514
imp 698 1515
all 1516
all 1517
all 1518
spec 728 519 741
spec 1519 815 1520
spec 1509 54 1521
spec 1499 519 1522
spec 1490 20 1523
mp 679 1524 747
+ 750 974
= 1526 750
imp 527 1527
imp 924 1528
= 526 8
= 1526 936
imp 1530 1531
imp 924 1532
all 1533
= 1526 250
imp 1530 1535
imp 941 1536
all 1537
all 1538
= 1367 8
+ 750 593
= 1541 250
imp 1540 1542
imp 941 1543
all 1544
all 1545
all 1546
spec 965 54 966
spec 1547 1 1548
spec 1539 1 1549
spec 1534 54 1550
spec 1529 96 1551
mp 924 1552 972
mp 527 1553 628
mp 1482 1525 1554
mp 1437 1480 1555
mp 1377 1435 1556
= 20 1374
= 54 1371
+ 517 1379
= 54 1560
= 96 0
+ 1560 0
= 1367 1563
imp 1562 1564
imp 1561 1565
= 54 8
= 111 0
+ 54 111
= 1569 11
imp 1568 1570
imp 1567 1571
all 1572
= 1366 11
imp 220 1574
imp 1567 1575
all 1576
all 1577
spec 227 54 287
spec 1578 20 1579
spec 1573 1371 1580
spec 1566 1374 1581
= 54 1370
= 54 0
+ 517 0
= 54 1585
imp 1584 1586
spec 237 0 287
spec 236 54 1588
spec 1587 1370 1589
= 54 1369
= 54 233
imp 1584 1592
+ 518 0
= 8 1594
imp 88 1595
all 1596
spec 237 8 287
spec 1597 54 1598
spec 1593 1369 1599
= 54 519
= 54 1594
imp 1584 1602
+ 532 0
= 8 1604
imp 88 1605
all 1606
spec 237 20 287
spec 1607 54 1608
spec 1603 519 1609
= 54 54
= 54 1604
imp 1584 1612
+ 552 0
= 8 1614
imp 88 1615
all 1616
spec 237 96 287
spec 1617 54 1618
spec 1613 54 1619
refl 54
law 1621
mp 1611 1620 1622
mp 1601 1610 1623
mp 1591 1600 1624
mp 1583 1590 1625
mp 1559 1582 1626
+ 517 1381
= 0 1628
= 1628 0
+ 1 20
spec 6 20 287
+ 1 1373
+ 1 1381
= 1634 5
= 1381 0
+ 1 1372
+ 1 1380
= 1638 5
= 1380 0
+ 20 1
add0 20
law 1642
+ 20 815
+ 96 823
= 1645 97
refl 1644
law 1647
subst 1646 815 1 1294 1648
= 1380 1298
spec 56 20 287
refl 1372
law 1652
subst 1650 505 20 1651 1653
subst 1640 1644 1641 1649 1654
subst 1640 1641 20 1643 1655
refl 1637
law 1657
subst 1639 1372 20 1656 1658
+ 0 1380
= 1381 1660
refl 1373
law 1662
subst 1661 517 1 1064 1663
subst 1636 1637 1631 1659 1664
subst 1636 1631 20 1632 1665
refl 1633
law 1667
subst 1635 1373 20 1666 1668
+ 0 1381
= 1628 1670
refl 1374
law 1672
subst 1671 51 1 1075 1673
subst 1630 1633 1631 1669 1674
subst 1630 1631 20 1632 1675
subst 1629 1374 20 1676 1673
mp 1558 1627 1677
subst 1368 1375 522 1557 1678
spec 230 20 287
subst 789 1366 522 1679 1680
mp 785 1365 1681
subst 512 523 510 784 1682
refl 494
law 1684
subst 511 494 510 1683 1685
+ 51 1084
+ 510 1687
+ 509 1084
= 1689 509
+ 539 1089
= 1691 539
+ 51 1089
+ 544 1693
= 1694 544
imp 1692 1695
imp 527 1696
+ 548 54
+ 528 1698
+ 506 1699
+ 1700 1098
= 1701 8
+ 55 1700
+ 51 1098
+ 1703 1704
= 1705 561
imp 1702 1706
imp 527 1707
all 1708
+ 567 54
+ 548 1710
+ 528 1711
+ 1712 1108
= 1713 8
+ 55 1712
+ 51 1108
+ 1715 1716
= 1717 250
imp 1714 1718
imp 566 1719
all 1720
all 1721
+ 586 54
+ 567 1723
+ 548 1724
+ 1725 96
= 1726 8
+ 55 1725
+ 1728 593
= 1729 250
imp 1727 1730
imp 566 1731
all 1732
all 1733
all 1734
spec 609 509 622
spec 1735 1084 1736
spec 1722 54 1737
spec 1709 509 1738
spec 1697 0 1739
mp 527 1740 628
+ 508 816
= 1742 508
+ 538 824
= 1744 538
+ 637 1143
= 1746 637
imp 1745 1747
imp 527 1748
+ 1699 836
= 1750 8
+ 55 1699
+ 1752 1150
= 1753 561
imp 1751 1754
imp 527 1755
all 1756
+ 1711 849
= 1758 8
+ 55 1711
+ 1760 1158
= 1761 250
imp 1759 1762
imp 566 1763
all 1764
all 1765
+ 1724 96
= 1767 8
+ 55 1724
+ 1769 593
= 1770 250
imp 1768 1771
imp 566 1772
all 1773
all 1774
all 1775
spec 609 508 622
spec 1776 816 1777
spec 1766 54 1778
spec 1757 508 1779
spec 1749 8 1780
mp 527 1781 628
+ 507 815
= 1783 507
+ 537 823
= 1785 537
+ 685 927
= 1787 685
imp 1786 1788
imp 527 1789
+ 1698 835
= 1791 8
+ 55 1698
+ 1793 934
= 1794 561
imp 1792 1795
imp 527 1796
all 1797
+ 1710 848
= 1799 8
+ 55 1710
+ 1801 944
= 1802 250
imp 1800 1803
imp 566 1804
all 1805
all 1806
+ 1723 96
= 1808 8
+ 55 1723
+ 1810 593
= 1811 250
imp 1809 1812
imp 566 1813
all 1814
all 1815
all 1816
spec 609 507 622
spec 1817 815 1818
spec 1807 54 1819
spec 1798 507 1820
spec 1790 20 1821
mp 527 1822 628
+ 752 974
= 1824 752
imp 527 1825
imp 527 1826
= 1824 561
imp 1530 1828
imp 527 1829
all 1830
= 1824 250
imp 1530 1832
imp 566 1833
all 1834
all 1835
+ 752 593
= 1837 250
imp 1540 1838
imp 566 1839
all 1840
all 1841
all 1842
spec 609 54 622
spec 1843 1 1844
spec 1836 54 1845
spec 1831 54 1846
spec 1827 96 1847
mp 527 1848 628
mp 527 1849 628
mp 1784 1823 1850
mp 1743 1782 1851
mp 1690 1741 1852
= 1 1687
= 495 510
+ 504 539
= 436 1856
= 1 0
+ 1856 0
= 502 1859
imp 1858 1860
imp 1857 1861
= 458 8
+ 458 1
= 1864 11
imp 1858 1865
imp 1863 1866
all 1867
= 480 8
+ 480 20
= 1870 11
imp 220 1871
imp 1869 1872
all 1873
all 1874
spec 227 495 287
spec 1875 1 1876
spec 1868 510 1877
spec 1862 1687 1878
= 436 0
+ 54 443
+ 54 435
= 1882 0
+ 505 513
+ 504 1884
+ 55 1885
+ 1371 1886
+ 1370 1885
= 1888 509
+ 506 529
+ 505 1890
+ 1379 1891
= 1892 539
+ 55 1891
+ 1384 1894
= 1895 544
imp 1893 1896
imp 679 1897
+ 528 549
+ 506 1899
+ 1391 1900
= 1901 8
+ 55 1900
+ 1396 1903
= 1904 561
imp 1902 1905
imp 679 1906
all 1907
+ 548 568
+ 528 1909
+ 1404 1910
= 1911 8
+ 55 1910
+ 1409 1913
= 1914 250
imp 1912 1915
imp 698 1916
all 1917
all 1918
+ 1422 712
= 1920 250
imp 1421 1921
imp 698 1922
all 1923
all 1924
all 1925
spec 728 1370 741
spec 1926 1885 1927
spec 1919 54 1928
spec 1908 509 1929
spec 1898 0 1930
mp 679 1931 747
+ 1369 1884
= 1933 508
+ 1378 1890
= 1935 538
+ 55 1890
+ 1440 1937
= 1938 637
imp 1936 1939
imp 679 1940
+ 1390 1899
= 1942 8
+ 55 1899
+ 1448 1944
= 1945 561
imp 1943 1946
imp 679 1947
all 1948
+ 1403 1909
= 1950 8
+ 55 1909
+ 1457 1952
= 1953 250
imp 1951 1954
imp 698 1955
all 1956
all 1957
+ 1467 712
= 1959 250
imp 1466 1960
imp 698 1961
all 1962
all 1963
all 1964
spec 728 1369 741
spec 1965 1884 1966
spec 1958 54 1967
spec 1949 508 1968
spec 1941 8 1969
mp 679 1970 747
+ 519 513
= 1972 507
+ 533 529
= 1974 537
+ 55 529
+ 1485 1976
= 1977 685
imp 1975 1978
imp 679 1979
+ 553 549
= 1981 8
+ 55 549
+ 1493 1983
= 1984 561
imp 1982 1985
imp 679 1986
all 1987
+ 572 568
= 1989 8
+ 55 568
+ 1502 1991
= 1992 250
imp 1990 1993
imp 698 1994
all 1995
all 1996
spec 1519 513 1520
spec 1997 54 1998
spec 1988 507 1999
spec 1980 20 2000
mp 679 2001 747
+ 750 749
= 2003 752
imp 527 2004
imp 679 2005
= 2003 561
imp 1530 2007
imp 679 2008
all 2009
= 2003 250
imp 1530 2011
imp 698 2012
all 2013
all 2014
+ 750 712
= 2016 250
imp 1540 2017
imp 698 2018
all 2019
all 2020
all 2021
spec 728 54 741
spec 2022 1 2023
spec 2015 54 2024
spec 2010 54 2025
spec 2006 96 2026
mp 679 2027 747
mp 527 2028 628
mp 1973 2002 2029
mp 1934 1971 2030
mp 1889 1932 2031
= 443 1886
= 435 0
= 1882 1563
imp 2034 2035
imp 1561 2036
= 457 0
+ 54 457
= 2039 11
imp 2038 2040
imp 1567 2041
all 2042
spec 1578 443 1579
spec 2043 1371 2044
spec 2037 1886 2045
mp 1559 2046 1626
+ 51 1885
+ 2048 1085
+ 1885 1084
= 2050 1885
+ 1891 1089
= 2052 1891
+ 51 1891
+ 2054 1093
= 2055 1894
imp 2053 2056
imp 679 2057
+ 1900 1098
= 2059 8
+ 51 1900
+ 2061 1102
= 2062 561
imp 2060 2063
imp 679 2064
all 2065
+ 1910 1108
= 2067 8
+ 51 1910
+ 2069 1112
= 2070 250
imp 2068 2071
imp 698 2072
all 2073
all 2074
+ 567 587
+ 548 2076
+ 2077 96
= 2078 8
+ 51 2077
+ 2080 712
= 2081 250
imp 2079 2082
imp 698 2083
all 2084
all 2085
all 2086
spec 728 1885 741
spec 2087 1084 2088
spec 2075 54 2089
spec 2066 1885 2090
spec 2058 0 2091
mp 679 2092 747
+ 1884 816
= 2094 1884
+ 1890 824
= 2096 1890
+ 1937 1143
= 2098 1937
imp 2097 2099
imp 527 2100
+ 1899 836
= 2102 8
+ 1944 1150
= 2104 561
imp 2103 2105
imp 527 2106
all 2107
+ 1909 849
= 2109 8
+ 1952 1158
= 2111 250
imp 2110 2112
imp 566 2113
all 2114
all 2115
+ 2076 96
= 2117 8
+ 55 2076
+ 2119 593
= 2120 250
imp 2118 2121
imp 566 2122
all 2123
all 2124
all 2125
spec 609 1884 622
spec 2126 816 2127
spec 2116 54 2128
spec 2108 1884 2129
spec 2101 8 2130
mp 527 2131 628
+ 1976 927
= 2133 1976
imp 926 2134
imp 527 2135
+ 1983 934
= 2137 561
imp 933 2138
imp 527 2139
all 2140
+ 1991 944
= 2142 250
imp 943 2143
imp 566 2144
all 2145
all 2146
+ 55 587
+ 2148 593
= 2149 250
imp 710 2150
imp 566 2151
all 2152
all 2153
all 2154
spec 609 513 622
spec 2155 815 2156
spec 2147 54 2157
spec 2141 513 2158
spec 2136 20 2159
mp 527 2160 628
mp 922 2161 994
mp 2095 2132 2162
mp 2051 2093 2163
= 442 2048
+ 517 1891
= 434 2166
+ 2166 0
= 435 2168
imp 88 2169
imp 2167 2170
= 456 8
= 457 11
imp 220 2173
imp 2172 2174
all 2175
= 478 8
+ 478 20
= 2178 11
imp 220 2179
imp 2177 2180
all 2181
all 2182
spec 227 442 287
spec 2183 0 2184
spec 2176 2048 2185
spec 2171 1085 2186
= 434 0
+ 504 1372
+ 51 2189
+ 2190 814
+ 2189 813
= 2192 1885
+ 505 1380
+ 2194 822
= 2195 1891
+ 51 2194
+ 2197 828
= 2198 2054
imp 2196 2199
imp 924 2200
+ 506 1392
+ 2202 834
= 2203 8
+ 51 2202
+ 2205 840
= 2206 936
imp 2204 2207
imp 924 2208
all 2209
+ 528 1405
+ 2211 847
= 2212 8
+ 51 2211
+ 2214 853
= 2215 250
imp 2213 2216
imp 941 2217
all 2218
all 2219
+ 567 1120
+ 548 2221
+ 2222 96
= 2223 8
+ 51 2222
+ 2225 593
= 2226 250
imp 2224 2227
imp 941 2228
all 2229
all 2230
all 2231
spec 965 2189 966
spec 2232 813 2233
spec 2220 1 2234
spec 2210 1885 2235
spec 2201 0 2236
mp 924 2237 972
+ 1372 514
= 2239 1884
+ 1380 530
= 2241 1890
+ 55 1380
+ 2243 882
= 2244 1937
imp 2242 2245
imp 527 2246
+ 1392 550
= 2248 8
+ 55 1392
+ 2250 890
= 2251 561
imp 2249 2252
imp 527 2253
all 2254
+ 1405 569
= 2256 8
+ 55 1405
+ 2258 899
= 2259 250
imp 2257 2260
imp 566 2261
all 2262
all 2263
+ 2221 96
= 2265 8
+ 55 2221
+ 2267 593
= 2268 250
imp 2266 2269
imp 566 2270
all 2271
all 2272
all 2273
spec 609 1372 622
spec 2274 514 2275
spec 2264 54 2276
spec 2255 1884 2277
spec 2247 8 2278
mp 527 2279 628
+ 815 513
= 2281 513
+ 823 529
= 2283 529
+ 1486 682
= 2285 1976
imp 2284 2286
imp 527 2287
+ 835 549
= 2289 8
+ 1494 691
= 2291 561
imp 2290 2292
imp 527 2293
all 2294
+ 848 568
= 2296 8
+ 1503 701
= 2298 250
imp 2297 2299
imp 566 2300
all 2301
all 2302
+ 55 1120
+ 2304 593
= 2305 250
imp 1205 2306
imp 566 2307
all 2308
all 2309
all 2310
spec 609 815 622
spec 2311 513 2312
spec 2303 54 2313
spec 2295 513 2314
spec 2288 20 2315
mp 527 2316 628
+ 974 749
= 2318 749
imp 924 2319
imp 679 2320
= 2318 561
imp 979 2322
imp 679 2323
all 2324
= 2318 250
imp 979 2326
imp 698 2327
all 2328
all 2329
+ 974 712
= 2331 250
imp 767 2332
imp 698 2333
all 2334
all 2335
all 2336
spec 728 1 741
spec 2337 1 2338
spec 2330 54 2339
spec 2325 1 2340
spec 2321 96 2341
mp 679 2342 747
mp 924 2343 972
mp 2282 2317 2344
mp 2240 2280 2345
mp 2193 2238 2346
= 21 2190
+ 517 2194
= 221 2349
+ 2349 0
= 434 2351
imp 1568 2352
imp 2350 2353
= 240 0
= 456 11
imp 2355 2356
imp 244 2357
all 2358
= 477 8
+ 477 20
= 2361 11
imp 220 2362
imp 2360 2363
all 2364
all 2365
spec 227 21 287
spec 2366 96 2367
spec 2359 2190 2368
spec 2354 814 2369
+ 1374 1083
+ 1373 817
= 2372 2189
+ 1381 825
= 2374 2194
+ 1385 1092
= 2376 2197
imp 2375 2377
imp 924 2378
+ 1393 837
= 2380 8
+ 1397 1101
= 2382 936
imp 2381 2383
imp 924 2384
all 2385
+ 1406 850
= 2387 8
+ 1410 1111
= 2389 250
imp 2388 2390
imp 941 2391
all 2392
all 2393
+ 552 2221
+ 2395 96
= 2396 8
+ 51 2395
+ 2398 593
= 2399 250
imp 2397 2400
imp 941 2401
all 2402
all 2403
all 2404
spec 965 1373 966
spec 2405 817 2406
spec 2394 1 2407
spec 2386 2189 2408
spec 2379 0 2409
mp 924 2410 972
+ 1372 816
= 2412 1372
+ 1380 824
= 2414 1380
+ 1441 883
= 2416 2243
imp 2415 2417
imp 679 2418
+ 1392 836
= 2420 8
+ 1449 891
= 2422 561
imp 2421 2423
imp 679 2424
all 2425
+ 1405 849
= 2427 8
+ 1458 900
= 2429 250
imp 2428 2430
imp 698 2431
all 2432
all 2433
+ 51 2221
+ 2435 712
= 2436 250
imp 2266 2437
imp 698 2438
all 2439
all 2440
all 2441
spec 728 1372 741
spec 2442 816 2443
spec 2434 54 2444
spec 2426 1372 2445
spec 2419 8 2446
mp 679 2447 747
+ 1486 927
= 2449 1486
imp 1184 2450
imp 527 2451
+ 1494 934
= 2453 561
imp 1190 2454
imp 527 2455
all 2456
+ 1503 944
= 2458 250
imp 1197 2459
imp 566 2460
all 2461
all 2462
spec 2311 815 2312
spec 2463 54 2464
spec 2457 815 2465
spec 2452 20 2466
mp 527 2467 628
mp 1182 2468 1246
mp 2413 2448 2469
mp 2373 2411 2470
= 96 1628
+ 1628 0
= 221 2473
imp 220 2474
imp 2472 2475
= 243 11
imp 1562 2477
imp 1258 2478
all 2479
+ 240 20
= 2481 11
imp 220 2482
imp 1007 2483
all 2484
all 2485
spec 227 20 287
spec 2486 8 2487
spec 2480 1374 2488
spec 2476 1083 2489
mp 1558 2490 1677
mp 1251 2491 1326
subst 1008 2371 2190 2471 2492
mp 2348 2370 2493
mp 999 2494 1081
subst 2188 2191 2048 2347 2495
mp 2165 2187 2496
mp 1250 2497 1360
subst 2034 2049 1886 2164 2498
mp 2033 2047 2499
subst 1883 1887 510 2032 2500
spec 230 443 287
subst 1880 1881 510 2501 2502
mp 1855 1879 2503
= 1 1084
= 1 1585
imp 1858 2506
spec 236 1 1588
spec 2507 1084 2508
= 1 816
= 1 233
imp 1858 2511
spec 1597 1 1598
spec 2512 816 2513
= 1 815
= 1 1594
imp 1858 2516
spec 1607 1 1608
spec 2517 815 2518
= 1 1
= 1 1604
imp 1858 2521
spec 1617 1 1618
spec 2522 1 2523
refl 1
law 2525
mp 2520 2524 2526
mp 2515 2519 2527
mp 2510 2514 2528
mp 2505 2509 2529
mp 1854 2504 2530
subst 503 1688 510 1853 2531
subst 503 510 494 1686 2532
mp 500 501 2533
intro 2534
mp 455 498 2535
+ 445 0
= 2537 434
imp 2538 83
all 2539
imp 2540 83
+ 460 0
= 2542 456
imp 2543 83
all 2544
imp 2545 83
+ 456 8
= 466 2547
imp 2548 83
all 2549
imp 2550 83
imp 425 2551
imp 2546 2552
+ 800 0
= 2554 478
imp 2555 83
all 2556
imp 2557 83
+ 802 0
+ 478 8
= 2559 2560
imp 2561 83
all 2562
imp 2563 83
imp 92 2564
imp 2558 2565
all 2566
+ 585 477
+ 2568 0
= 2569 96
imp 2570 83
all 2571
imp 2572 83
+ 2568 20
+ 2574 0
= 2575 119
imp 2576 83
all 2577
imp 2578 83
imp 92 2579
imp 2573 2580
all 2581
all 2582
spec 128 493 287
spec 2583 442 2584
spec 2567 139 2585
spec 2553 0 2586
= 22 111
imp 2588 83
all 2589
imp 2590 83
= 112 221
imp 2592 83
all 2593
imp 2594 83
= 312 243
imp 2596 83
all 2597
imp 2598 83
+ 221 0
= 2600 8
imp 2601 83
all 2602
imp 2603 83
+ 243 8
= 2542 2605
imp 2606 83
all 2607
imp 2608 83
imp 2604 2609
imp 2599 2610
= 327 477
imp 2612 83
all 2613
imp 2614 83
+ 1014 0
+ 477 8
= 2616 2617
imp 2618 83
all 2619
imp 2620 83
imp 92 2621
imp 2615 2622
all 2623
+ 585 0
= 2625 96
imp 2626 83
all 2627
imp 2628 83
+ 585 20
+ 2630 0
= 2631 119
imp 2632 83
all 2633
imp 2634 83
imp 92 2635
imp 2629 2636
all 2637
all 2638
spec 128 96 287
spec 2639 21 2640
spec 2624 11 2641
spec 2611 96 2642
= 96 21
= 312 8
imp 2645 83
all 2646
imp 2647 83
imp 1568 2648
spec 94 96 287
spec 2649 21 2650
= 0 221
refl 21
law 2653
subst 2652 21 96 287 2654
mp 2644 2651 2655
mp 2595 2643 2656
imp 1002 2604
spec 94 11 287
spec 2658 96 2659
mp 200 2660 287
mp 2591 2657 2661
mp 2541 2587 2662
mp 420 2663 287
mp 451 2536 2664
mp 441 444 2665
intro 2666
mp 421 433 2667
mp 203 416 2668
= 10 96
imp 2670 83
all 2671
imp 2672 83
imp 2673 83
spec 217 0 287
spec 216 20 2675
+ 445 96
s 2677
+ 2678 0
= 2679 2677
imp 2680 83
all 2681
imp 2682 83
+ 493 20
spec 152 2684 287
+ 434 9
+ 2686 0
= 2687 2677
imp 2688 83
all 2689
imp 2690 83
= 2679 2686
imp 2692 83
all 2693
imp 2694 83
+ 460 111
s 2696
+ 2697 0
+ 456 139
= 2698 2699
imp 2700 83
all 2701
imp 2702 83
+ 2699 0
= 2704 8
imp 2705 83
all 2706
imp 2707 83
= 2698 8
imp 2709 83
all 2710
imp 2711 83
imp 2708 2712
imp 2703 2713
+ 800 240
s 2715
+ 2716 0
= 2717 20
imp 2718 83
all 2719
imp 2720 83
= 2717 8
imp 2722 83
all 2723
imp 2724 83
imp 92 2725
imp 2721 2726
all 2727
+ 442 156
s 2684
spec 109 2730 287
spec 2728 2729 2731
spec 2714 2684 2732
+ 2730 1
= 2734 2729
spec 2693 1 287
+ 2678 1
= 2737 0
= 0 2686
= 2686 0
+ 55 1370
+ 2048 2741
+ 1885 1370
= 2743 509
+ 1891 1379
= 2745 539
+ 55 1379
+ 2054 2747
= 2748 544
imp 2746 2749
imp 679 2750
+ 1900 1391
= 2752 8
+ 55 1391
+ 2061 2754
= 2755 561
imp 2753 2756
imp 679 2757
all 2758
+ 1910 1404
= 2760 8
+ 55 1404
+ 2069 2762
= 2763 250
imp 2761 2764
imp 698 2765
all 2766
all 2767
spec 2087 1370 2088
spec 2768 54 2769
spec 2759 509 2770
spec 2751 0 2771
mp 679 2772 747
+ 1884 1369
= 2774 508
+ 1890 1378
= 2776 538
+ 1937 1440
= 2778 637
imp 2777 2779
imp 527 2780
+ 1899 1390
= 2782 8
+ 1944 1448
= 2784 561
imp 2783 2785
imp 527 2786
all 2787
+ 1909 1403
= 2789 8
+ 1952 1457
= 2791 250
imp 2790 2792
imp 566 2793
all 2794
all 2795
spec 2126 1369 2127
spec 2796 54 2797
spec 2788 508 2798
spec 2781 8 2799
mp 527 2800 628
+ 1976 1485
= 2802 685
imp 681 2803
imp 527 2804
+ 1983 1493
= 2806 561
imp 690 2807
imp 527 2808
all 2809
+ 1991 1502
= 2811 250
imp 700 2812
imp 566 2813
all 2814
all 2815
spec 2155 519 2156
spec 2816 54 2817
spec 2810 507 2818
spec 2805 20 2819
mp 527 2820 628
mp 677 2821 781
mp 2775 2801 2822
mp 2744 2773 2823
= 156 2741
= 9 0
= 2686 2168
imp 2826 2827
imp 2167 2828
= 139 0
= 2699 11
imp 2830 2831
imp 2172 2832
all 2833
spec 2183 156 2184
spec 2834 2048 2835
spec 2829 2741 2836
mp 2165 2837 2496
+ 54 8
= 2839 0
+ 1371 1085
+ 1370 1084
= 2842 1370
+ 1379 1089
= 2844 1379
+ 1384 1093
= 2846 2747
imp 2845 2847
imp 679 2848
+ 1391 1098
= 2850 8
+ 1396 1102
= 2852 561
imp 2851 2853
imp 679 2854
all 2855
+ 1404 1108
= 2857 8
+ 1409 1112
= 2859 250
imp 2858 2860
imp 698 2861
all 2862
all 2863
spec 1926 1084 1927
spec 2864 54 2865
spec 2856 1370 2866
spec 2849 0 2867
mp 679 2868 747
+ 1369 816
= 2870 1369
+ 1378 824
= 2872 1378
+ 1440 1143
= 2874 1440
imp 2873 2875
imp 924 2876
+ 1390 836
= 2878 8
+ 1448 1150
= 2880 936
imp 2879 2881
imp 924 2882
all 2883
+ 1403 849
= 2885 8
+ 1457 1158
= 2887 250
imp 2886 2888
imp 941 2889
all 2890
all 2891
spec 1474 816 1475
spec 2892 1 2893
spec 2884 1369 2894
spec 2877 8 2895
mp 924 2896 972
+ 1485 927
= 2898 1485
imp 1484 2899
imp 924 2900
+ 1493 934
= 2902 936
imp 1492 2903
imp 924 2904
all 2905
+ 1502 944
= 2907 250
imp 1501 2908
imp 941 2909
all 2910
all 2911
+ 1512 593
= 2913 250
imp 1511 2914
imp 941 2915
all 2916
all 2917
all 2918
spec 965 519 966
spec 2919 815 2920
spec 2912 1 2921
spec 2906 519 2922
spec 2901 20 2923
mp 924 2924 972
mp 1482 2925 1554
mp 2871 2897 2926
mp 2843 2869 2927
= 2839 1563
imp 88 2929
imp 1561 2930
spec 1578 0 1579
spec 1577 1371 2932
spec 2931 1085 2933
mp 1559 2934 1626
mp 1250 2935 1360
subst 2840 2841 2741 2928 2936
spec 230 0 287
subst 2826 229 2741 2937 2938
mp 2825 2838 2939
subst 2740 2742 510 2824 2940
refl 2729
law 2942
subst 2739 2729 510 2941 2943
= 2730 510
= 2678 1856
= 2737 1859
imp 1858 2947
imp 2946 2948
= 2697 8
+ 2697 1
= 2951 11
imp 1858 2952
imp 2950 2953
all 2954
= 2716 8
+ 2716 20
= 2957 11
imp 220 2958
imp 2956 2959
all 2960
all 2961
spec 227 2730 287
spec 2962 1 2963
spec 2955 510 2964
spec 2949 1687 2965
= 2678 0
+ 54 2684
+ 54 2677
= 2969 0
= 2684 1886
= 2677 0
= 2969 1563
imp 2972 2973
imp 1561 2974
= 2696 0
+ 54 2696
= 2977 11
imp 2976 2978
imp 1567 2979
all 2980
spec 1578 2684 1579
spec 2981 1371 2982
spec 2975 1886 2983
mp 1559 2984 1626
+ 516 1374
+ 515 1373
= 2987 1885
+ 531 1381
= 2989 1891
+ 541 1385
= 2991 1894
imp 2990 2992
imp 527 2993
+ 551 1393
= 2995 8
+ 558 1397
= 2997 561
imp 2996 2998
imp 527 2999
all 3000
+ 570 1406
= 3002 8
+ 577 1410
= 3004 250
imp 3003 3005
imp 566 3006
all 3007
all 3008
spec 600 1373 623
spec 3009 54 3010
spec 3001 1885 3011
spec 2994 0 3012
mp 527 3013 628
+ 514 1372
= 3015 1884
+ 530 1380
= 3017 1890
+ 634 1441
= 3019 1937
imp 3018 3020
imp 527 3021
+ 550 1392
= 3023 8
+ 643 1449
= 3025 561
imp 3024 3026
imp 527 3027
all 3028
+ 569 1405
= 3030 8
+ 652 1458
= 3032 250
imp 3031 3033
imp 566 3034
all 3035
all 3036
spec 669 1372 670
spec 3037 54 3038
spec 3029 1884 3039
spec 3022 8 3040
mp 527 3041 628
+ 682 1486
= 3043 1976
imp 926 3044
imp 679 3045
+ 691 1494
= 3047 561
imp 933 3048
imp 679 3049
all 3050
+ 701 1503
= 3052 250
imp 943 3053
imp 698 3054
all 3055
all 3056
spec 719 815 742
spec 3057 54 3058
spec 3051 513 3059
spec 3046 20 3060
mp 679 3061 747
mp 922 3062 994
mp 3016 3042 3063
mp 2988 3014 3064
= 2677 790
imp 1562 3066
imp 788 3067
= 2696 11
imp 1568 3069
imp 794 3070
all 3071
spec 807 20 808
spec 3072 516 3073
spec 3068 1374 3074
mp 786 3075 1364
mp 1558 3076 1677
subst 2972 2986 1886 3065 3077
mp 2971 2985 3078
subst 2970 1887 510 2032 3079
spec 230 2684 287
subst 2967 2968 510 3080 3081
mp 2945 2966 3082
mp 1854 3083 2530
subst 2738 1688 510 1853 3084
subst 2738 510 2729 2944 3085
mp 2735 2736 3086
intro 3087
mp 2695 2733 3088
+ 434 0
= 3090 445
imp 3091 83
all 3092
imp 3093 83
+ 456 0
= 3095 460
imp 3096 83
all 3097
imp 3098 83
+ 460 8
= 2704 3100
imp 3101 83
all 3102
imp 3103 83
imp 175 3104
imp 3099 3105
+ 478 0
= 3107 800
imp 3108 83
all 3109
imp 3110 83
+ 2178 0
+ 800 8
= 3112 3113
imp 3114 83
all 3115
imp 3116 83
imp 92 3117
imp 3111 3118
all 3119
+ 241 585
+ 3121 0
= 3122 96
imp 3123 83
all 3124
imp 3125 83
+ 3121 20
+ 3127 0
= 3128 119
imp 3129 83
all 3130
imp 3131 83
imp 92 3132
imp 3126 3133
all 3134
all 3135
spec 128 442 287
spec 3136 493 3137
spec 3120 156 3138
spec 3106 20 3139
= 112 21
imp 3141 83
all 3142
imp 3143 83
= 2600 111
imp 3145 83
all 3146
imp 3147 83
+ 243 0
= 3149 240
imp 3150 83
all 3151
imp 3152 83
+ 240 8
= 3095 3154
imp 3155 83
all 3156
imp 3157 83
imp 2648 3158
imp 3153 3159
+ 477 0
= 3161 239
imp 3162 83
all 3163
imp 3164 83
+ 2361 0
+ 239 8
= 3166 3167
imp 3168 83
all 3169
imp 3170 83
imp 92 3171
imp 3165 3172
all 3173
+ 241 0
= 3175 96
imp 3176 83
all 3177
imp 3178 83
+ 241 20
+ 3180 0
= 3181 119
imp 3182 83
all 3183
imp 3184 83
imp 92 3185
imp 3179 3186
all 3187
all 3188
spec 128 21 287
spec 3189 96 3190
spec 3174 96 3191
spec 3160 11 3192
= 3149 8
imp 3194 83
all 3195
imp 3196 83
imp 1008 3197
spec 94 21 287
spec 3198 96 3199
mp 261 3200 287
mp 3148 3193 3201
= 96 11
spec 2649 11 2650
= 0 21
refl 11
law 3206
subst 3205 11 96 287 3207
mp 3203 3204 3208
mp 3144 3202 3209
mp 3094 3140 3210
mp 2673 3211 287
mp 2691 3089 3212
mp 2683 2685 3213
intro 3214
mp 2674 2676 3215
mp 105 2669 3216
intro 3217
intro 3218
gen 3219
gen 3220
gen 3221
gen 3222
mp 268 414 3223
intro 3224
* 585 8
+ 3226 240
* 239 8
+ 3228 111
+ 3227 3229
= 3230 0
* 241 0
+ 3232 243
+ 585 239
* 3234 8
+ 3235 477
= 3236 0
+ 70 243
* 96 8
+ 3239 477
+ 3239 0
= 3240 3241
refl 3238
law 3243
subst 3242 243 8 287 3244
+ 64 477
= 3236 3246
refl 3233
law 3248
subst 3247 241 20 287 3249
subst 3237 3238 250 3245 3250
* 0 240
* 0 239
+ 96 111
+ 3253 3254
+ 3252 3255
= 0 3236
+ 3252 3253
+ 3258 3254
* 8 239
* 8 585
+ 3260 3261
+ 3262 0
+ 3261 0
+ 3260 3264
= 3263 3265
* 20 585
+ 3267 8
+ 3268 0
+ 3267 11
= 3269 3270
all 3271
spec 26 3252 287
spec 3272 3253 3273
spec 3266 3254 3274
+ 3258 243
+ 3262 477
= 3277 3263
+ 0 240
= 312 3279
spec 18 111 287
spec 3280 96 3281
refl 3276
law 3283
subst 3278 243 3254 3282 3284
+ 0 477
= 3236 3286
= 3235 0
+ 240 239
* 3289 0
+ 239 585
* 3291 8
= 3292 0
+ 247 245
+ 3228 3226
= 3295 0
+ 3252 245
+ 3260 3226
+ 3260 0
= 3298 3299
* 585 0
* 0 585
= 3301 3302
spec 66 239 287
spec 3303 0 3304
refl 3297
law 3306
subst 3300 245 3253 3305 3307
+ 0 3226
= 3295 3309
= 245 3253
spec 66 240 287
spec 3311 0 3312
refl 3294
law 3314
subst 3310 247 3252 3313 3315
subst 3296 3297 3258 3308 3316
* 3291 0
+ 245 3301
= 3318 3319
+ 585 8
* 3321 0
+ 3301 59
= 3322 3323
all 3324
spec 80 240 287
spec 3325 239 3326
spec 3320 0 3327
subst 3293 3294 3258 3317 3328
= 3235 64
+ 0 585
= 2625 3331
spec 18 239 287
spec 3332 240 3333
refl 3232
law 3335
subst 3330 241 3289 3334 3336
subst 3288 3290 3258 3329 3337
subst 3287 3232 3258 3338 3249
subst 3237 3276 3259 3285 3339
subst 3237 3259 3256 3275 3340
subst 3257 3233 3256 3341 3249
+ 3253 111
+ 3252 96
+ 3343 3344
+ 3261 240
+ 3260 111
+ 3346 3347
= 3348 0
+ 3252 3254
+ 3253 3350
+ 3261 3299
= 3352 3265
v n8
* 20 3354
+ 3355 11
+ 3355 0
+ 8 3357
= 3356 3358
all 3359
spec 37 3253 287
spec 3360 3252 3361
spec 3353 3254 3362
+ 111 3344
+ 3253 3364
+ 240 3347
+ 3261 3366
= 3367 3264
= 3366 0
+ 3252 243
+ 3260 477
= 3371 3299
refl 3370
law 3373
subst 3372 243 3254 3282 3374
+ 240 3299
+ 3260 312
= 3376 3377
+ 239 11
+ 8 327
= 3379 3380
all 3381
spec 37 111 287
spec 3382 3252 3383
spec 3378 96 3384
subst 3369 3370 3350 3375 3385
refl 3365
law 3387
subst 3368 3364 3350 3386 3388
+ 3346 0
+ 3261 312
= 3390 3391
+ 3355 8
+ 3393 0
= 3394 3356
all 3395
spec 26 3253 287
spec 3396 111 3397
spec 3392 3344 3398
subst 3349 3365 3351 3389 3399
subst 3349 3351 3256 3363 3400
+ 3343 248
+ 3346 3229
= 3403 3390
+ 0 111
= 3229 3405
refl 248
law 3407
subst 3406 247 3252 3313 3408
refl 3402
law 3410
subst 3404 248 3344 3409 3411
+ 0 3229
= 3230 3413
= 3227 3279
refl 246
law 3416
subst 3415 245 3253 3305 3417
refl 249
law 3419
subst 3414 246 3343 3418 3420
subst 3231 3402 3345 3412 3421
subst 3231 3345 3256 3401 3422
subst 3231 3256 3233 3342 3423
subst 3231 3233 250 3251 3424
intro 3425
intro 3426
gen 3427
gen 3428
gen 3429
gen 3430
gen 3431
gen 3432
gen 3433
mp 260 3225 3434
intro 3435
+ 518 8
= 0 3437
= 3437 0
spec 6 0 287
= 3437 16
refl 233
law 3442
subst 3441 232 1 1053 3443
subst 3439 5 0 3440 3444
subst 3438 233 0 3445 3443
subst 220 0 233 3446 287
intro 3447
gen 3448
gen 3449
gen 3450
mp 238 3436 3451
intro 3452
+ 0 54
spec 18 0 287
spec 17 54 3455
+ 8 54
= 0 3457
= 3457 0
s 2
s 1276
= 3461 156
refl 3460
law 3463
subst 3462 2 0 1332 3464
addS 0 1
law 3466
subst 3459 3460 156 3465 3467
refl 3454
law 3469
subst 3458 3454 156 3468 3470
subst 2826 3454 229 3456 3471
gen 3472
mp 231 3453 3473
intro 3474
= 243 0
+ 8 20
+ 20 96
= 3478 28
refl 3477
law 3480
subst 3479 20 0 287 3481
+ 0 96
= 243 3483
refl 221
law 3485
subst 3484 96 8 287 3486
subst 3476 3477 11 3482 3487
intro 3488
intro 3489
gen 3490
gen 3491
gen 3492
gen 3493
mp 228 3475 3494
intro 3495
imp 167 83
spec 213 0 287
spec 212 8 3498
mp 3497 3499 287
mp 175 287 3500
intro 3501
dne 3502
intro 3503
gen 3504
gen 3505
mp 218 3496 3506
intro 3507
= 0 8
imp 3509 83
spec 178 0 287
spec 177 8 3511
imp 105 83
imp 3513 203
spec 169 8 287
spec 3514 0 3515
mp 163 3516 287
mp 167 3512 3517
imp 220 105
spec 94 8 287
spec 3519 0 3520
refl 0
law 3522
subst 3509 0 8 287 3523
mp 88 3521 3524
mp 92 287 3525
intro 3526
mp 3510 3518 3527
intro 3528
gen 3529
gen 3530
mp 214 3508 3531
intro 3532
imp 101 83
= 16 20
spec 201 8 287
= 3477 0
mp 188 287 287
intro 3538
intro 3539
mp 191 287 3540
intro 3541
dne 3542
imp 400 83
imp 3544 430
spec 169 20 287
spec 3545 8 3546
mp 3534 3547 287
mp 187 3543 3548
spec 17 8 3455
subst 3537 11 20 3549 3550
mp 3535 3536 3551
intro 3552
mp 203 287 3553
intro 3554
mp 189 287 287
intro 3556
intro 3557
mp 191 287 3558
intro 3559
dne 3560
mp 101 3561 287
subst 3509 0 1 3562 3523
spec 86 20 287
subst 430 1 0 3563 3564
mp 203 287 3565
intro 3566
mp 3534 3555 3567
intro 3568
dne 3569
intro 3570
gen 3571
gen 3572
gen 3573
mp 207 3533 3574
intro 3575
+ 20 54
+ 3577 0
= 3578 3457
imp 3579 83
all 3580
imp 3581 83
+ 274 0
= 3583 21
imp 3584 83
all 3585
imp 3586 83
imp 3587 302
all 3588
spec 137 8 287
spec 3589 0 3590
spec 135 54 3591
= 140 3457
imp 3593 83
all 3594
imp 3595 83
= 3578 139
imp 3597 83
all 3598
imp 3599 83
+ 96 54
+ 3601 0
= 3602 385
imp 3603 83
all 3604
imp 3605 83
= 3602 8
imp 3607 83
all 3608
imp 3609 83
imp 420 3610
imp 3606 3611
+ 111 54
+ 3613 0
= 3614 20
imp 3615 83
all 3616
imp 3617 83
= 3614 8
imp 3619 83
all 3620
imp 3621 83
imp 92 3622
imp 3618 3623
all 3624
spec 109 3457 287
spec 3625 9 3626
spec 3612 3454 3627
= 3457 9
= 3577 0
imp 3630 3610
spec 94 3457 287
spec 3631 9 3632
= 0 139
= 28 45
spec 18 8 287
spec 3635 54 3636
= 0 3577
s 1641
= 3639 156
refl 3461
law 3641
subst 3640 1276 8 1278 3642
addS 8 1
law 3644
subst 3630 3461 9 3643 3645
refl 3457
law 3647
subst 3638 3457 9 3646 3648
subst 2830 3457 2839 3637 3649
refl 9
law 3651
subst 3634 9 2839 3650 3652
subst 3630 2839 9 3653 3637
mp 3629 3633 3654
mp 3600 3628 3655
= 10 3457
imp 3657 83
all 3658
imp 3659 83
= 386 139
imp 3661 83
all 3662
imp 3663 83
imp 175 420
imp 3664 3665
= 392 20
imp 3667 83
all 3668
imp 3669 83
imp 92 425
imp 3670 3671
all 3672
spec 109 9 287
spec 3673 156 3674
spec 3666 3454 3675
mp 144 3676 287
= 156 3454
imp 2826 175
spec 94 156 287
spec 3679 3454 3680
subst 3458 3454 229 3456 3470
subst 2826 229 3454 3682 3472
mp 3678 3681 3683
mp 3660 3677 3684
mp 3596 3656 3685
mp 3582 3592 3686
intro 3687
gen 3688
gen 3689
mp 199 3576 3690
intro 3691
mp 187 3543 287
intro 3693
intro 3694
gen 3695
gen 3696
gen 3697
mp 196 3692 3698
intro 3699
= 140 20
imp 3701 83
all 3702
imp 3703 83
spec 152 8 287
= 386 20
imp 3706 83
all 3707
imp 3708 83
imp 92 420
imp 3709 3710
spec 3673 0 3674
spec 3711 8 3712
imp 220 83
imp 3714 420
imp 105 3715
spec 178 8 287
spec 3716 0 3717
mp 92 3718 287
mp 171 3719 287
mp 175 3713 3720
mp 167 3721 287
mp 3704 3705 3722
intro 3723
dne 3724
intro 3725
intro 3726
gen 3727
gen 3728
mp 183 3700 3729
intro 3730
spec 161 0 287
mp 155 3732 287
= 392 96
imp 3734 83
all 3735
imp 3736 83
spec 3735 0 287
+ 387 8
= 3739 0
= 0 117
refl 119
law 3742
subst 3741 119 20 287 3743
refl 20
law 3745
subst 271 20 119 3744 3746
= 3739 112
refl 8
law 3749
subst 262 8 156 287 3750
+ 54 3483
+ 96 156
+ 111 9
= 0 3754
= 3754 0
+ 96 229
+ 111 2839
= 3758 0
+ 54 97
+ 54 274
= 3761 229
= 112 3405
spec 18 96 287
spec 3763 0 3764
refl 3760
law 3766
subst 3762 97 3483 3765 3767
+ 111 229
+ 54 112
= 3769 3770
+ 240 11
+ 8 312
= 3772 3773
all 3774
spec 37 96 287
spec 3775 54 3776
spec 3771 0 3777
subst 3759 3760 3752 3768 3778
= 3754 112
refl 3753
law 3781
subst 3780 156 229 3472 3782
subst 3756 3757 3752 3779 3783
subst 3755 3753 3752 3784 3782
+ 1367 0
+ 1569 8
= 3787 0
+ 1569 0
= 3789 3770
+ 2839 0
+ 54 11
= 3791 3792
all 3793
spec 26 54 287
spec 3794 96 3795
spec 3790 0 3796
subst 3788 3760 3752 3768 3797
= 3739 16
spec 3763 54 3764
= 0 3613
= 3613 0
s 1039
+ 111 1
s 3804
= 3805 156
refl 3803
law 3807
subst 3806 1039 96 1041 3808
addS 96 1
law 3810
subst 3802 3803 385 3809 3811
refl 3601
law 3813
subst 3801 3601 385 3812 3814
subst 795 3601 1367 3800 3815
refl 386
law 3817
subst 3799 385 1367 3816 3818
subst 3740 3786 3752 3798 3819
subst 3740 3752 3753 3785 3820
subst 3748 156 8 3751 3821
subst 3740 119 20 3747 3822
mp 3706 3738 3823
intro 3824
mp 3737 287 3825
intro 3826
gen 3827
mp 159 3733 3828
intro 3829
dne 3830
mp 3709 287 3831
intro 3832
= 96 97
subst 3509 0 1 287 3523
= 0 1039
refl 1641
law 3837
subst 3836 1641 20 1643 3838
subst 3834 1 0 3835 3839
subst 1562 28 8 287 3840
mp 40 287 3841
intro 3842
dne 3843
mp 3709 287 3844
intro 3845
mp 155 3833 3846
intro 3847
dne 3848
mp 3709 287 3849
intro 3850
gen 3851
mp 91 287 3852
intro 3853
dne 3854
intro 3855
intro 3856
gen 3857
gen 3858
mp 179 3731 3859
intro 3860
= 11 139
imp 3862 83
all 3863
imp 3864 83
imp 215 3865
all 3866
imp 169 3867
all 3868
imp 86 83
= 11 1
imp 3871 83
all 3872
imp 3873 83
imp 3870 3874
all 3875
ind 169
spec 86 0 287
mp 86 287 3878
intro 3879
dne 3880
intro 3881
gen 3882
mp 3876 3877 3883
= 28 385
imp 3885 83
all 3886
imp 3887 83
= 11 387
imp 3889 83
all 3890
imp 3891 83
spec 146 0 287
spec 145 20 3893
spec 3545 0 287
imp 400 396
spec 146 20 287
spec 3896 0 3897
mp 105 3898 287
subst 425 156 8 3751 3899
mp 3709 287 3900
intro 3901
mp 3513 3895 3902
mp 203 3894 3903
subst 3892 156 8 3751 3904
mp 3888 287 3905
intro 3906
gen 3907
mp 159 3733 3908
intro 3909
dne 3910
mp 3865 287 3911
intro 3912
= 11 385
imp 3914 83
all 3915
imp 3916 83
spec 86 9 287
subst 3917 1 0 3835 3918
mp 3865 287 3919
intro 3920
mp 155 3913 3921
intro 3922
dne 3923
intro 3924
gen 3925
intro 3926
gen 3927
mp 3869 3884 3928
mp 170 3861 3929
intro 3930
= 156 1
imp 3932 83
= 9 156
imp 3934 83
all 3935
imp 3936 83
imp 3933 3937
imp 161 3938
all 3939
imp 2520 83
= 1 156
imp 3942 83
all 3943
imp 3944 83
imp 3941 3945
ind 161
mp 2520 287 2526
intro 3948
dne 3949
intro 3950
mp 3946 3947 3951
= 156 156
spec 3935 0 287
refl 156
law 3955
mp 3953 3954 3956
intro 3957
intro 3958
intro 3959
gen 3960
mp 3940 3952 3961
mp 162 3931 3962
intro 3963
nz 0
law 3965
+ 8 156
= 3967 1276
+ 0 9
= 3969 2
= 9 1
imp 3970 3971
+ 0 139
= 3973 16
= 139 8
imp 3974 3975
all 3976
spec 49 156 287
spec 3977 1 3978
spec 3972 8 3979
+ 20 9
= 3981 0
+ 139 8
= 3983 0
= 0 1641
refl 1276
law 3986
subst 3985 1276 8 1278 3987
subst 3984 8 1276 3988 287
+ 54 16
= 0 3983
+ 1366 8
= 3992 0
+ 54 21
= 3994 229
spec 3635 0 3636
refl 3792
law 3997
subst 3995 11 16 3996 3998
+ 1366 0
+ 54 28
= 4000 4001
spec 3794 8 3795
spec 4002 0 4003
subst 3993 3792 3990 3999 4004
= 3983 16
refl 10
law 4007
subst 4006 9 2839 3650 4008
subst 3984 3791 3990 4005 4009
subst 3991 10 3990 4010 4008
+ 8 229
+ 20 2839
= 4013 0
+ 20 229
= 4015 4001
+ 8 97
= 493 4017
all 4018
spec 37 8 287
spec 4019 54 4020
spec 4016 0 4021
subst 4014 3792 3990 3999 4022
= 3981 28
refl 3967
law 4025
subst 4024 156 229 3472 4026
subst 3982 4012 3990 4023 4027
subst 3982 3990 10 4011 4028
subst 3982 10 1276 3989 4029
mp 3968 3980 4030
mp 3932 3966 4031
mp 83 287 4032
intro 4033
gen 4034
mp 150 287 4035
intro 4036
dne 4037
intro 4038
gen 4039
mp 153 3964 4040
intro 4041
spec 3662 0 287
+ 385 8
= 4044 156
= 0 119
refl 28
law 4047
subst 4046 28 8 287 4048
subst 262 8 28 4049 3750
= 4044 0
+ 54 45
s 28
s 119
= 0 4054
= 4054 0
+ 45 54
+ 8 96
+ 4058 54
= 4059 0
+ 0 1366
= 4012 3792
spec 37 0 287
spec 36 54 4063
spec 4062 20 4064
+ 0 3577
+ 8 3601
= 4067 11
= 97 3483
spec 18 20 287
spec 4069 54 4070
refl 4066
law 4072
subst 4068 3577 1366 4071 4073
+ 4058 0
= 4075 4017
spec 26 0 287
spec 25 20 4077
spec 4076 54 4078
subst 4060 4066 4061 4074 4079
subst 4060 4061 4052 4065 4080
s 45
= 0 4059
+ 45 1
s 4084
+ 4058 1
s 4086
= 4087 156
add0 45
law 4089
refl 4085
law 4091
subst 4088 4084 45 4090 4092
addS 45 1
law 4094
subst 4060 4085 4082 4093 4095
refl 4057
law 4097
subst 4083 4057 4082 4096 4098
= 4054 156
spec 4069 0 4070
refl 4053
law 4102
subst 4100 28 45 4101 4103
subst 4056 4082 4057 4099 4104
subst 4056 4057 4052 4081 4105
subst 4055 4053 4052 4106 4103
+ 1367 8
= 4108 0
+ 54 119
= 4110 229
refl 4001
law 4112
subst 4111 28 45 4101 4113
= 3786 3760
spec 3794 20 3795
spec 4115 0 4116
subst 4109 4001 4052 4114 4117
= 4044 16
= 0 3601
= 3601 0
= 3803 156
refl 3639
law 4123
subst 4122 1641 20 1643 4124
addS 20 1
law 4126
subst 4121 3639 139 4125 4127
refl 3577
law 4129
subst 4120 3577 139 4128 4130
subst 789 3577 1366 4071 4131
refl 140
law 4133
subst 4119 139 1366 4132 4134
subst 4051 4000 4052 4118 4135
subst 4051 4052 4053 4107 4136
subst 4045 28 8 4050 4137
mp 141 4043 4138
intro 4139
mp 3664 287 4140
intro 4141
gen 4142
mp 91 287 4143
intro 4144
dne 4145
intro 4146
gen 4147
gen 4148
mp 147 4042 4149
intro 4150
spec 114 0 287
+ 97 8
= 4153 21
= 3583 97
= 274 96
imp 4155 4156
+ 2481 0
= 4158 11
= 2481 8
imp 4159 4160
all 4161
spec 43 97 287
spec 4162 20 4163
spec 4157 8 4164
+ 274 20
= 4166 0
+ 0 4058
+ 117 8
= 0 4169
= 4169 0
+ 20 111
+ 4172 8
= 4173 0
+ 8 3483
spec 4019 0 4020
spec 35 96 4176
+ 20 274
= 4178 28
refl 4017
law 4180
subst 4179 97 3483 3765 4181
+ 4172 0
+ 20 112
= 4183 4184
= 130 493
all 4186
spec 26 8 287
spec 4187 96 4188
spec 4185 0 4189
subst 4174 4017 4175 4182 4190
subst 4174 4175 4168 4177 4191
= 4169 16
spec 3763 8 3764
refl 130
law 4195
subst 4193 119 4058 4194 4196
subst 4171 4075 4168 4192 4197
subst 4170 130 4168 4198 4196
+ 3483 8
+ 8 111
+ 4201 20
= 4202 0
+ 0 119
+ 8 117
= 4205 11
refl 4204
law 4207
subst 4206 119 4058 4194 4208
+ 4201 0
+ 8 112
= 4210 4211
spec 25 96 4077
spec 4212 8 4213
subst 4203 4204 4168 4209 4214
= 4166 45
refl 4153
law 4217
subst 4216 97 3483 3765 4218
subst 4167 4200 4168 4215 4219
subst 4167 4168 130 4199 4220
subst 4167 130 21 287 4221
mp 4154 4165 4222
mp 98 4152 4223
intro 4224
mp 116 287 4225
intro 4226
gen 4227
mp 133 287 4228
intro 4229
dne 4230
intro 4231
gen 4232
gen 4233
gen 4234
mp 138 4151 4235
intro 4236
+ 240 96
+ 4238 0
= 4239 117
imp 4240 83
all 4241
imp 4242 83
+ 239 111
+ 4244 0
= 4245 4238
imp 4246 83
all 4247
imp 4248 83
+ 4238 11
= 4250 117
spec 4247 11 287
+ 4244 21
= 4253 3483
= 0 240
= 0 1014
refl 3154
law 4257
subst 4256 3154 111 287 4258
refl 111
law 4260
subst 4255 111 3154 4259 4261
= 4253 2616
= 0 274
refl 97
law 4265
subst 4264 97 20 287 4266
subst 271 20 97 4267 3746
= 4253 0
+ 96 240
+ 8 4270
+ 0 4271
+ 3154 97
+ 1014 274
= 0 4274
= 4274 0
+ 8 240
+ 4277 3483
+ 20 239
+ 4279 4201
= 4280 0
+ 0 4270
+ 8 4282
spec 35 4270 4176
+ 240 3483
+ 8 4285
+ 239 4201
+ 20 4287
= 4288 28
= 4287 0
+ 0 4238
+ 8 4244
= 4292 11
+ 0 239
= 327 4294
spec 18 240 287
spec 4295 96 4296
refl 4291
law 4298
subst 4293 4238 4270 4297 4299
+ 585 11
+ 8 2625
= 4301 4302
all 4303
spec 37 240 287
spec 4304 0 4305
spec 3381 96 4306
subst 4290 4291 4282 4300 4307
refl 4286
law 4309
subst 4289 4285 4282 4308 4310
+ 4279 0
+ 20 327
= 4312 4313
spec 4187 240 4188
spec 4314 3483 4315
subst 4281 4286 4283 4311 4316
subst 4281 4283 4272 4284 4317
+ 4277 97
+ 4279 274
= 4320 4312
refl 4319
law 4322
subst 4321 97 3483 3765 4323
+ 0 274
= 4274 4325
spec 4295 8 4296
refl 4273
law 4328
subst 4326 3154 4277 4327 4329
subst 4276 4319 4278 4324 4330
subst 4276 4278 4272 4318 4331
subst 4275 4273 4272 4332 4329
+ 4270 16
+ 111 239
+ 4335 3477
= 4336 0
+ 0 4277
+ 96 4338
+ 8 4279
+ 111 4340
= 4341 0
+ 96 4277
+ 0 4343
+ 111 4279
+ 8 4345
= 4346 11
+ 111 28
= 4348 4184
spec 3775 8 3776
spec 4349 240 4350
refl 4344
law 4352
subst 4347 4343 4271 4351 4353
+ 111 11
= 4355 4211
spec 3775 0 3776
spec 4356 4277 4357
subst 4342 4344 4272 4354 4358
+ 240 16
+ 96 4360
+ 239 3477
+ 111 4362
= 4363 112
= 4362 0
+ 0 3154
+ 8 1014
= 4367 11
refl 4366
law 4369
subst 4368 3154 4277 4327 4370
spec 3381 8 4306
subst 4365 4366 4338 4371 4372
refl 4361
law 4374
subst 4364 4360 4338 4373 4375
+ 4335 0
+ 111 327
= 4377 4378
+ 3154 0
= 4380 3772
all 4381
spec 26 96 287
spec 4382 240 4383
spec 4379 16 4384
subst 4337 4361 4339 4376 4385
subst 4337 4339 4272 4359 4386
+ 4270 11
+ 4335 21
= 4389 4377
refl 4388
law 4391
subst 4390 11 16 3996 4392
+ 0 21
= 4253 4394
refl 4250
law 4396
subst 4395 4238 4270 4297 4397
subst 4269 4388 4334 4393 4398
subst 4269 4334 4272 4387 4399
subst 4269 4272 4273 4333 4400
subst 4263 97 20 4268 4401
subst 4254 3154 111 4262 4402
mp 4251 4252 4403
intro 4404
mp 4249 287 4405
intro 4406
gen 4407
mp 100 287 4408
intro 4409
dne 4410
mp 4243 287 4411
intro 4412
gen 4413
mp 115 287 4414
intro 4415
dne 4416
intro 4417
intro 4418
gen 4419
gen 4420
gen 4421
gen 4422
mp 129 4237 4423
intro 4424
= 4355 20
spec 314 11 287
+ 240 21
= 4428 0
= 4428 16
= 0 2481
refl 274
law 4432
subst 4431 274 96 287 4433
refl 96
law 4435
subst 277 96 274 4434 4436
+ 0 4201
+ 2481 8
= 0 4439
= 4439 0
+ 20 240
+ 4442 8
= 4443 0
+ 8 3405
spec 35 111 4176
+ 20 3154
= 4447 28
spec 3280 0 3281
refl 4211
law 4450
subst 4448 112 3405 4449 4451
+ 4442 0
+ 20 312
= 4453 4454
spec 4187 111 4188
spec 4455 0 4456
subst 4444 4211 4445 4452 4457
subst 4444 4445 4438 4446 4458
= 4439 16
spec 3280 8 3281
refl 3583
law 4462
subst 4460 274 4201 4461 4463
subst 4441 4210 4438 4459 4464
subst 4440 3583 4438 4465 4463
+ 111 16
+ 240 3477
= 4468 0
+ 8 2481
= 4470 11
refl 4325
law 4472
subst 4471 274 4201 4461 4473
spec 3382 0 3383
spec 3774 8 4475
subst 4469 4325 4438 4474 4476
= 4428 312
refl 4355
law 4479
subst 4478 11 16 3996 4480
subst 4429 4467 4438 4477 4481
subst 4429 4438 3583 4466 4482
subst 4430 274 96 4437 4483
subst 4429 97 20 4268 4484
mp 4426 4427 4485
intro 4486
mp 316 287 4487
intro 4488
gen 4489
mp 100 287 4490
intro 4491
dne 4492
mp 302 287 4493
intro 4494
gen 4495
mp 100 287 4496
intro 4497
dne 4498
intro 4499
intro 4500
gen 4501
gen 4502
gen 4503
mp 110 4425 4504
intro 4505
= 1276 0
spec 90 1 287
= 1641 0
subst 4509 8 0 287 1278
mp 4507 4508 4510
intro 4511
intro 4512
gen 4513
gen 4514
mp 95 4506 4515
intro 4516
spec 84 0 287
mp 6 4518 3440
intro 4519
gen 4520
mp 87 4517 4521
intro 4522
* 221 8
= 4524 0
* 0 21
* 8 221
= 4527 0
* 0 20
+ 4529 64
* 8 96
* 8 20
+ 4531 4532
= 4533 0
+ 70 64
+ 3239 4532
= 4536 3241
spec 66 0 287
spec 65 8 4538
refl 4535
law 4540
subst 4537 64 59 4539 4541
+ 0 4532
= 4533 4543
spec 65 20 4538
refl 4530
law 4546
subst 4544 4529 70 4545 4547
subst 4534 4535 77 4542 4548
* 8 97
+ 4531 59
= 4550 4551
spec 74 0 287
spec 73 20 4553
spec 4552 8 4554
subst 4528 4530 77 4549 4555
* 221 0
* 0 221
= 4557 4558
spec 66 21 287
spec 4559 0 4560
subst 4525 4526 77 4556 4561
gen 4562
gen 4563
gen 4564
mp 81 4523 4565
intro 4566
* 20 3967
* 20 156
+ 69 4569
= 4568 4570
imp 72 4571
all 4572
* 8 2
* 8 1
+ 59 4575
= 4574 4576
ind 72
* 20 1276
= 4579 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4583 4584
* 20 1
= 0 4586
mul0 8
law 4588
refl 4575
law 4590
subst 4587 4575 1 4589 4591
refl 4582
law 4593
subst 4585 1 4575 4592 4594
= 0 4583
add0 59
law 4597
subst 4596 4582 59 4598 4594
subst 4581 4582 4576 4595 4599
= 4579 70
refl 4574
law 4602
subst 4601 2 0 1332 4603
subst 4580 59 4576 4600 4604
mp 4577 4578 4605
* 96 3981
= 4607 0
* 20 12
s 21
* 96 4610
= 4611 0
+ 68 20
* 96 21
+ 4614 96
= 4615 0
+ 71 20
* 96 20
+ 4618 3239
+ 4619 96
= 4620 0
+ 70 20
+ 69 4622
+ 3239 96
+ 4618 4624
+ 4618 0
= 4625 4626
* 96 9
= 0 4628
mulS 20 0
law 4630
refl 4569
law 4632
subst 4629 4569 4622 4631 4633
refl 4623
law 4635
subst 4627 4622 4569 4634 4636
+ 4619 0
+ 4618 3241
= 4638 4639
* 111 96
+ 4641 8
+ 4642 0
+ 4641 11
= 4643 4644
all 4645
spec 26 69 287
spec 4646 70 4647
spec 4640 20 4648
subst 4621 4623 4570 4637 4649
= 4615 3483
refl 4613
law 4652
subst 4651 68 71 287 4653
subst 4616 4617 4570 4650 4654
mulS 20 11
law 4656
subst 4612 4613 4570 4655 4657
* 96 0
= 4607 4659
addS 8 0
law 4661
refl 4568
law 4663
subst 4660 3967 12 4662 4664
subst 4608 4609 4570 4658 4665
intro 4666
gen 4667
mp 4573 4606 4668
gen 4669
gen 4670
mp 75 4567 4671
intro 4672
* 8 156
* 156 8
= 4674 4675
imp 65 4676
all 4677
* 0 1
= 4679 51
ind 65
= 4575 0
= 0 517
refl 51
law 4684
subst 4683 51 1 1075 4685
mul0 0
law 4687
subst 4682 1 51 4686 4688
mp 4680 4681 4689
* 20 9
= 4691 0
+ 59 8
+ 69 20
= 4694 0
+ 64 8
* 9 20
= 0 4697
spec 62 0 287
spec 61 8 4699
refl 4675
law 4701
subst 4698 4675 4696 4700 4702
= 4694 45
refl 4693
law 4705
subst 4704 59 64 287 4706
subst 4695 4696 4675 4703 4707
mulS 8 0
law 4709
subst 4692 4693 4675 4708 4710
intro 4711
gen 4712
mp 4678 4690 4713
gen 4714
mp 67 4673 4715
intro 4716
* 9 156
+ 4674 156
= 4718 4719
imp 61 4720
all 4721
* 156 1
+ 4679 1
= 4723 4724
ind 61
* 9 1
= 4727 0
+ 4575 1
= 0 4729
add0 4679
law 4731
refl 4724
law 4733
subst 4730 4724 4679 4732 4734
= 0 4575
refl 4679
law 4737
subst 4736 4679 1 4688 4738
subst 1858 4679 4724 4735 4739
mul0 156
law 4741
subst 4728 1 4724 4740 4742
mp 4725 4726 4743
* 139 9
= 4745 0
+ 58 9
* 139 8
+ 4748 139
= 4749 0
+ 60 9
+ 69 8
+ 4752 139
= 4753 0
+ 60 8
s 4755
+ 4752 20
s 4757
= 4758 0
+ 4693 0
s 4760
+ 4694 8
s 4762
= 4763 0
+ 4693 156
+ 4694 9
= 4766 3969
= 0 4691
refl 4674
law 4769
subst 4768 4674 4693 4710 4770
refl 4765
law 4772
subst 4767 4693 4674 4771 4773
= 0 4766
addS 4693 0
law 4776
subst 4775 4765 4761 4777 4773
subst 4764 4765 4719 4774 4778
= 4758 156
+ 4752 0
+ 4584 8
= 4781 4782
+ 4618 8
+ 4784 0
+ 4626 8
= 4785 4786
all 4787
spec 32 59 287
spec 4788 0 4789
spec 4783 8 4790
refl 4756
law 4792
subst 4780 4755 4760 4791 4793
subst 4759 4761 4719 4779 4794
addS 60 8
law 4796
subst 4754 4756 4719 4795 4797
= 4749 3973
refl 4747
law 4800
subst 4799 58 60 287 4801
subst 4750 4751 4719 4798 4802
mulS 9 0
law 4804
subst 4746 4747 4719 4803 4805
intro 4806
gen 4807
mp 4722 4744 4808
gen 4809
mp 63 4717 4810
intro 4811
* 54 156
= 4813 156
imp 56 4814
all 4815
* 54 1
= 4817 1
ind 56
mul0 54
law 4820
mp 4818 4819 4821
* 54 9
= 4823 0
+ 504 54
= 4825 0
s 749
+ 504 1
s 4828
= 4829 0
s 55
s 504
= 4832 156
refl 4831
law 4834
subst 4833 55 0 287 4835
= 4829 156
add0 55
law 4838
refl 4827
law 4840
subst 4837 749 55 4839 4841
subst 4830 4831 156 4836 4842
addS 55 1
law 4844
subst 4826 4827 156 4843 4845
mulS 54 0
law 4847
subst 4824 752 156 4846 4848
intro 4849
gen 4850
mp 4816 4822 4851
mp 57 4812 4852
intro 4853
* 1 156
= 4855 1
imp 52 4856
all 4857
* 1 1
= 4859 1
ind 52
mul0 1
law 4862
mp 4860 4861 4863
* 1 9
= 4865 0
+ 517 1
= 4867 0
add0 51
law 4869
subst 4868 51 1 287 4870
mulS 1 0
law 4872
subst 4866 974 1 4871 4873
intro 4874
gen 4875
mp 4858 4864 4876
mp 53 4854 4877
intro 4878
= 97 28
= 96 20
imp 4880 4881
= 112 11
imp 4883 1258
all 4884
spec 43 20 287
spec 4885 8 4886
spec 4882 0 4887
= 119 0
= 4058 0
subst 4890 16 11 3550 287
subst 4889 45 11 4891 4101
mp 39 4888 4892
intro 4893
gen 4894
gen 4895
gen 4896
mp 50 4879 4897
intro 4898
+ 20 156
= 4900 3967
imp 4901 40
imp 41 4902
all 4903
= 1276 2
imp 4905 88
ind 41
subst 4509 2 0 1332 287
subst 220 1276 0 4908 3988
intro 4909
mp 4906 4907 4910
= 4053 12
inj 28 11
law 4913
+ 96 9
= 4915 0
subst 4916 3967 12 4662 287
= 0 4915
addS 20 0
law 4919
refl 4900
law 4921
subst 4918 4900 4053 4920 4922
subst 4056 4900 12 4917 4923
mp 4912 4914 4924
mp 39 287 4925
intro 4926
intro 4927
gen 4928
mp 4904 4911 4929
gen 4930
gen 4931
mp 44 4899 4932
intro 4933
+ 96 21
= 4935 0
+ 221 8
= 4937 0
+ 3477 0
+ 3478 0
+ 20 97
= 4940 4941
spec 4187 20 4188
spec 4942 0 4943
= 4937 16
spec 4069 8 4070
refl 22
law 4947
subst 4945 21 3477 4946 4948
subst 4938 4939 34 4944 4949
= 0 4937
+ 96 28
= 2600 4952
= 3583 4355
all 4954
spec 26 20 287
spec 4955 8 4956
spec 4953 0 4957
subst 4951 22 23 4958 4948
subst 4936 22 34 4950 4959
gen 4960
gen 4961
gen 4962
mp 38 4934 4963
intro 4964
+ 20 16
+ 119 20
= 0 4967
spec 4955 0 4956
spec 4186 8 4969
refl 29
law 4971
subst 4968 29 4966 4970 4972
= 4935 97
refl 23
law 4975
subst 4974 11 16 3996 4976
subst 4936 4966 29 4973 4977
subst 4938 23 29 4978 4958
gen 4979
gen 4980
gen 4981
mp 33 4965 4982
intro 4983
+ 21 156
+ 20 3967
= 4985 4986
imp 24 4987
all 4988
+ 11 1
+ 8 2
= 4990 4991
ind 24
+ 21 1
= 4994 0
= 21 28
= 0 1276
refl 2
law 4998
subst 4997 2 0 1332 4999
subst 4996 0 2 5000 3207
add0 11
law 5002
subst 4995 11 4991 5001 5003
mp 4992 4993 5004
+ 221 9
= 5006 0
s 22
s 4937
= 5009 0
s 23
s 4935
= 5012 0
+ 20 12
+ 96 4610
= 5015 97
= 0 3981
subst 5017 3967 12 4662 4026
refl 5014
law 5019
subst 5016 12 3967 5018 5020
= 0 5015
addS 20 11
law 5023
subst 5022 5014 5011 5024 5020
subst 5013 5014 4986 5021 5025
= 5009 156
refl 5008
law 5028
subst 5027 22 23 287 5029
subst 5010 5011 4986 5026 5030
addS 21 0
law 5032
subst 5007 5008 4986 5031 5033
intro 5034
gen 5035
mp 4989 5005 5036
gen 5037
gen 5038
mp 27 4984 5039
intro 5040
+ 156 8
= 3967 5042
imp 17 5043
all 5044
= 2 5
ind 17
= 0 1270
refl 5
law 5049
subst 5048 5 0 3440 5050
subst 4507 0 5 5051 1332
mp 5046 5047 5052
= 4610 0
s 16
+ 9 20
= 0 5056
spec 14 0 287
spec 13 8 5058
refl 5042
law 5060
subst 5057 5042 5055 5059 5061
= 4610 156
refl 12
law 5064
subst 5063 11 16 287 5065
subst 5054 5055 5042 5062 5066
subst 3982 12 5042 5067 4662
intro 5068
gen 5069
mp 5045 5053 5070
gen 5071
mp 19 5041 5072
intro 5073
+ 9 156
s 3967
= 5075 5076
imp 13 5077
all 5078
+ 156 1
= 5080 3460
ind 13
+ 9 1
= 5083 0
subst 3934 0 2 5000 3956
add0 156
law 5086
subst 5084 156 3460 5085 5087
mp 5081 5082 5088
+ 139 9
= 5090 0
s 10
s 3983
= 5093 0
s 12
s 4610
= 5096 156
refl 5095
law 5098
subst 5097 12 3967 5018 5099
= 5093 156
refl 5092
law 5102
subst 5101 10 12 287 5103
subst 5094 5095 5076 5100 5104
addS 9 0
law 5106
subst 5091 5092 5076 5105 5107
intro 5108
gen 5109
mp 5079 5089 5110
gen 5111
mp 15 5074 5112
intro 5113
+ 1 156
= 5115 156
imp 6 5116
all 5117
ind 6
mp 924 5119 1284
+ 1 9
= 5121 0
s 5
s 1270
= 5124 156
refl 5123
law 5126
subst 5125 5 0 287 5127
addS 1 0
law 5129
subst 5122 5123 156 5128 5130
intro 5131
gen 5132
mp 5118 5120 5133
mp 7 5114 5134
intro 5135
gen 1332
mp 4 5136 5137"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) → False)) → False) → ((((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n4 : Nat, (((n2 + n4) = n0) → False)) → False) → ((n2 + n3) = n0)) → ((((∀ n4 : Nat, (((n0 + n4) = n2) → False)) → False) → (n3 = 0)) → False)) → False) → (n3 = n1)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ n0))) → ((((∃ n4 : Nat, ((n1 + n4) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n2 = 0))) → ((((∃ n4 : Nat, ((n2 + n4) = n0)) → ((n2 + n3) = n0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n2)) → (n3 = 0))) → (n3 = n1)))))))) :=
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
