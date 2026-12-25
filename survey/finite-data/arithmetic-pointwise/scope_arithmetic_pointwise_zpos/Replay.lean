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
s 0
= 1 1
v n1
v n0
* 3 4
= 5 5
all 6
all 7
bot
imp 8 9
imp 2 10
imp 11 9
s 1
+ 13 4
* 1 3
s 15
= 14 16
imp 17 9
all 18
imp 19 9
v n2
* 4 16
+ 22 1
= 21 23
imp 24 9
all 25
imp 26 9
imp 27 9
imp 20 28
imp 29 9
s 21
+ 31 4
v n6
= 32 33
imp 34 9
all 35
imp 36 9
s 3
+ 38 4
v n3
* 31 40
s 41
= 39 42
imp 43 9
all 44
imp 45 9
v n4
* 4 42
+ 48 3
= 47 49
imp 50 9
all 51
imp 52 9
imp 53 9
imp 46 54
imp 55 9
v n7
* 3 57
s 58
+ 59 4
s 31
* 61 40
s 62
= 60 63
imp 64 9
all 65
imp 66 9
* 4 63
+ 68 58
= 47 69
imp 70 9
all 71
imp 72 9
imp 73 9
imp 67 74
imp 75 9
imp 56 76
imp 37 77
all 78
all 79
s 40
+ 81 4
s 47
* 83 3
s 84
= 82 85
imp 86 9
all 87
imp 88 9
* 4 85
+ 90 40
= 21 91
imp 92 9
all 93
imp 94 9
imp 95 9
imp 89 96
imp 97 9
imp 98 9
imp 80 99
imp 100 9
imp 101 9
imp 30 102
imp 103 9
imp 104 9
all 105
imp 106 9
imp 107 9
all 108
imp 109 9
imp 110 9
all 111
imp 112 9
all 113
all 114
v n5
= 32 116
imp 117 9
all 118
imp 119 9
* 3 1
s 121
+ 122 4
= 123 63
imp 124 9
all 125
imp 126 9
+ 68 121
= 47 128
imp 129 9
all 130
imp 131 9
imp 132 9
imp 127 133
imp 134 9
imp 56 135
imp 120 136
all 137
all 138
* 81 3
s 140
= 14 141
imp 142 9
all 143
imp 144 9
* 4 141
+ 146 1
= 21 147
imp 148 9
all 149
imp 150 9
imp 151 9
imp 145 152
imp 153 9
imp 154 9
imp 139 155
imp 156 9
imp 157 9
imp 30 158
imp 159 9
imp 160 9
all 161
imp 162 9
imp 163 9
all 164
imp 165 9
all 166
= 4 0
imp 168 9
= 1 0
imp 168 170
imp 169 2
imp 172 9
imp 171 173
imp 174 9
imp 169 175
all 176
= 0 0
imp 168 178
= 0 1
imp 169 180
imp 181 9
imp 179 182
imp 183 9
imp 168 184
all 185
= 47 0
= 21 0
imp 187 188
imp 187 9
= 21 1
imp 190 191
imp 192 9
imp 189 193
imp 194 9
= 40 0
= 3 0
imp 196 197
imp 196 9
= 3 1
imp 199 200
imp 201 9
imp 198 202
imp 203 9
* 47 40
= 205 0
imp 206 168
imp 206 9
= 4 1
imp 208 209
imp 210 9
imp 207 211
imp 212 9
* 21 3
= 4 214
imp 213 215
imp 204 216
imp 195 217
all 218
all 219
all 220
all 221
all 222
= 116 0
imp 224 195
imp 224 9
v n10
= 32 227
imp 228 9
all 229
imp 230 9
v n9
* 3 232
s 233
+ 234 4
= 235 63
imp 236 9
all 237
imp 238 9
+ 68 233
= 47 240
imp 241 9
all 242
imp 243 9
imp 244 9
imp 239 245
imp 246 9
imp 56 247
imp 231 248
all 249
all 250
s 116
+ 252 4
v n8
s 254
* 255 3
s 256
= 253 257
imp 258 9
all 259
imp 260 9
* 4 257
+ 262 116
= 21 263
imp 264 9
all 265
imp 266 9
imp 267 9
imp 261 268
imp 269 9
imp 270 9
imp 251 271
imp 272 9
imp 273 9
imp 30 274
imp 275 9
imp 276 9
all 277
imp 278 9
imp 279 9
all 280
imp 281 9
imp 226 282
imp 283 9
imp 225 284
imp 285 9
imp 224 204
* 3 254
s 288
+ 289 4
= 290 63
imp 291 9
all 292
imp 293 9
+ 68 288
= 47 295
imp 296 9
all 297
imp 298 9
imp 299 9
imp 294 300
imp 301 9
imp 56 302
imp 231 303
all 304
all 305
+ 83 4
= 307 257
imp 308 9
all 309
imp 310 9
+ 262 47
= 21 312
imp 313 9
all 314
imp 315 9
imp 316 9
imp 311 317
imp 318 9
imp 319 9
imp 306 320
imp 321 9
imp 322 9
imp 30 323
imp 324 9
imp 325 9
all 326
imp 327 9
imp 328 9
all 329
imp 330 9
imp 226 331
imp 332 9
imp 287 333
imp 334 9
imp 224 213
* 232 254
* 3 337
s 338
+ 339 4
= 340 63
imp 341 9
all 342
imp 343 9
+ 68 338
= 47 345
imp 346 9
all 347
imp 348 9
imp 349 9
imp 344 350
imp 351 9
imp 56 352
imp 231 353
all 354
all 355
= 82 257
imp 357 9
all 358
imp 359 9
+ 262 40
= 21 361
imp 362 9
all 363
imp 364 9
imp 365 9
imp 360 366
imp 367 9
imp 368 9
imp 356 369
imp 370 9
imp 371 9
imp 30 372
imp 373 9
imp 374 9
all 375
imp 376 9
imp 377 9
all 378
imp 379 9
imp 226 380
imp 381 9
imp 336 382
imp 383 9
imp 384 215
imp 335 385
imp 286 386
all 387
all 388
all 389
all 390
all 391
all 392
* 31 57
s 394
= 39 395
imp 396 9
all 397
imp 398 9
* 4 395
+ 400 3
= 254 401
imp 402 9
all 403
imp 404 9
imp 405 9
imp 399 406
imp 407 9
imp 408 56
imp 37 409
all 410
all 411
imp 412 9
imp 98 413
imp 414 9
imp 415 9
all 416
imp 417 9
imp 418 9
all 419
imp 420 9
all 421
all 422
all 423
all 424
+ 1 4
* 1 40
s 427
= 426 428
imp 429 9
all 430
imp 431 9
* 4 428
+ 433 0
= 47 434
imp 435 9
all 436
imp 437 9
imp 438 9
imp 432 439
imp 440 9
= 82 116
imp 442 9
all 443
imp 444 9
* 81 33
s 446
= 32 447
imp 448 9
all 449
imp 450 9
* 4 447
+ 452 21
= 57 453
imp 454 9
all 455
imp 456 9
imp 457 9
imp 451 458
imp 459 9
= 31 0
imp 461 168
imp 461 9
imp 463 209
imp 464 9
imp 462 465
imp 466 9
+ 21 3
s 468
+ 469 4
s 81
* 471 33
s 472
= 470 473
imp 474 9
all 475
imp 476 9
* 4 473
+ 478 468
= 57 479
imp 480 9
all 481
imp 482 9
imp 483 9
imp 477 484
imp 485 9
imp 467 486
imp 460 487
imp 445 488
all 489
all 490
all 491
= 4 3
imp 492 493
imp 56 494
imp 441 495
all 496
all 497
all 498
all 499
imp 500 9
imp 425 501
imp 502 9
imp 503 9
imp 393 504
imp 505 9
imp 506 9
imp 223 507
imp 508 9
imp 509 9
imp 186 510
imp 511 9
imp 512 9
imp 177 513
imp 514 9
imp 515 9
imp 167 516
imp 517 9
imp 518 9
imp 115 519
imp 520 9
imp 521 9
imp 12 522
imp 523 9"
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
= 51 51
= 59 59
all 217
all 218
imp 219 89
imp 216 220
imp 221 89
s 51
+ 223 1
* 51 5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 1 226
+ 231 51
= 17 232
imp 233 89
all 234
imp 235 89
imp 236 89
imp 230 237
imp 238 89
= 169 0
imp 240 89
all 241
imp 242 89
* 168 112
s 244
= 7 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 5
= 127 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
v n5
* 5 259
s 260
+ 261 1
s 168
* 263 112
s 264
= 262 265
imp 266 89
all 267
imp 268 89
* 1 265
+ 270 260
= 127 271
imp 272 89
all 273
imp 274 89
imp 275 89
imp 269 276
imp 277 89
imp 258 278
imp 243 279
all 280
all 281
imp 239 89
imp 282 283
imp 284 89
imp 285 89
imp 239 286
imp 287 89
imp 288 89
all 289
imp 290 89
imp 291 89
all 292
imp 293 89
all 294
+ 51 1
= 296 6
imp 297 89
all 298
imp 299 89
all 300
= 296 17
imp 302 89
all 303
imp 304 89
= 296 5
imp 306 89
all 307
imp 308 89
= 296 69
imp 310 89
all 311
imp 312 89
imp 309 313
imp 305 314
all 315
all 316
* 112 1
= 318 17
imp 319 89
all 320
imp 321 89
= 318 69
imp 323 89
all 324
imp 325 89
imp 322 326
all 327
all 328
all 329
imp 173 108
all 331
all 332
= 25 69
imp 334 89
all 335
imp 336 89
imp 309 337
all 338
all 339
= 8 112
imp 341 89
all 342
imp 343 89
= 59 17
imp 345 89
all 346
imp 347 89
imp 344 348
imp 309 349
all 350
imp 121 89
imp 351 352
imp 353 89
imp 354 89
imp 309 355
imp 356 89
imp 357 89
all 358
imp 359 89
all 360
all 361
s 112
= 7 363
imp 364 89
all 365
imp 366 89
* 363 1
+ 368 5
= 369 17
imp 370 89
all 371
imp 372 89
imp 373 89
imp 367 374
imp 375 89
imp 376 89
all 377
imp 378 89
all 379
all 380
* 245 1
+ 382 5
= 383 127
imp 384 89
all 385
imp 386 89
imp 387 89
imp 249 388
imp 389 89
imp 390 258
all 391
all 392
all 393
all 394
imp 258 89
all 396
imp 397 89
all 398
all 399
all 400
imp 309 197
all 402
* 5 5
* 5 404
s 405
= 58 406
imp 407 89
all 408
imp 409 89
imp 309 410
all 411
* 112 17
* 413 59
* 148 70
= 414 415
all 416
all 417
all 418
all 419
= 296 127
imp 421 89
all 422
imp 423 89
= 8 127
imp 425 89
all 426
imp 427 89
= 59 259
imp 429 89
all 430
imp 431 89
imp 428 432
imp 309 433
all 434
= 25 112
imp 436 89
all 437
imp 438 89
= 7 17
imp 440 89
all 441
imp 442 89
* 168 259
s 444
* 445 5
* 363 259
s 447
* 448 1
s 449
= 446 450
imp 451 89
all 452
imp 453 89
imp 454 89
all 455
imp 456 89
imp 443 457
imp 439 458
imp 435 459
imp 424 460
all 461
all 462
all 463
all 464
s 70
* 5 466
+ 467 1
* 17 468
s 469
s 69
* 471 466
= 470 472
all 473
all 474
all 475
= 59 112
imp 477 89
all 478
imp 479 89
imp 204 480
imp 309 481
all 482
= 7 112
imp 484 89
all 485
imp 486 89
* 6 127
s 488
* 489 1
* 363 127
s 491
* 492 17
s 493
= 490 494
imp 495 89
all 496
imp 497 89
imp 487 498
all 499
imp 500 89
all 501
imp 502 89
imp 483 503
imp 305 504
all 505
all 506
s 368
+ 413 5
* 508 509
+ 17 510
* 1 509
+ 512 17
* 513 363
+ 514 5
= 511 515
all 516
all 517
all 518
all 519
= 169 492
imp 521 89
all 522
imp 523 89
* 1 492
+ 525 17
= 259 526
imp 527 89
all 528
imp 529 89
imp 530 89
imp 524 531
imp 532 89
* 492 1
= 534 5
imp 535 89
all 536
imp 537 89
+ 259 5
= 539 526
imp 540 89
all 541
imp 542 89
imp 543 89
imp 524 544
imp 545 89
imp 538 546
imp 533 547
all 548
all 549
all 550
all 551
all 552
= 296 112
imp 554 89
all 555
imp 556 89
= 59 127
imp 558 89
all 559
imp 560 89
imp 344 561
imp 309 562
all 563
= 5 526
imp 565 89
all 566
imp 567 89
imp 568 89
imp 524 569
imp 570 89
= 169 259
imp 572 89
all 573
imp 574 89
v n6
* 168 576
s 577
= 7 578
imp 579 89
all 580
imp 581 89
v n7
* 1 578
+ 584 5
= 583 585
imp 586 89
all 587
imp 588 89
imp 589 89
imp 582 590
imp 591 89
= 112 585
imp 593 89
all 594
imp 595 89
imp 596 89
imp 582 597
imp 598 89
imp 592 599
imp 575 600
all 601
all 602
imp 603 89
imp 571 604
imp 605 89
imp 606 89
all 607
imp 608 89
imp 344 609
imp 564 610
imp 557 611
all 612
all 613
all 614
all 615
imp 258 428
all 617
all 618
all 619
all 620
imp 200 443
all 622
all 623
s 127
+ 625 1
s 259
= 626 627
imp 628 89
all 629
imp 630 89
* 625 5
+ 632 112
= 633 259
* 625 1
+ 635 17
= 636 259
imp 637 204
imp 634 638
imp 631 639
all 640
all 641
all 642
all 643
all 644
all 645
= 169 363
imp 647 89
all 648
imp 649 89
+ 368 17
= 651 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 650 656
imp 657 89
= 369 127
imp 659 89
all 660
imp 661 89
imp 662 89
imp 367 663
imp 664 89
imp 665 104
imp 658 666
all 667
all 668
all 669
all 670
imp 258 390
all 672
all 673
all 674
all 675
= 7 492
imp 677 89
all 678
imp 679 89
+ 525 5
= 259 681
imp 682 89
all 683
imp 684 89
imp 685 89
imp 680 686
imp 687 89
imp 688 104
imp 533 689
all 690
all 691
all 692
all 693
all 694
= 128 5
imp 696 89
all 697
imp 698 89
* 168 127
s 700
= 7 701
imp 702 89
all 703
imp 704 89
* 1 701
+ 706 5
= 112 707
imp 708 89
all 709
imp 710 89
imp 711 89
imp 705 712
imp 713 89
imp 592 714
imp 575 715
all 716
all 717
imp 718 89
all 719
imp 720 89
imp 699 721
imp 351 722
imp 309 723
all 724
all 725
all 726
all 727
+ 363 1
s 632
= 729 730
imp 731 89
all 732
imp 733 89
* 1 730
+ 735 112
= 17 736
imp 737 89
all 738
imp 739 89
imp 740 89
imp 734 741
imp 742 89
= 169 576
imp 744 89
all 745
imp 746 89
* 168 583
s 748
= 7 749
imp 750 89
all 751
imp 752 89
v n8
* 1 749
+ 755 5
= 754 756
imp 757 89
all 758
imp 759 89
imp 760 89
imp 753 761
imp 762 89
imp 763 258
imp 747 764
all 765
all 766
imp 767 89
imp 743 768
imp 769 89
imp 770 89
all 771
imp 772 89
imp 773 89
all 774
imp 775 89
all 776
all 777
all 778
all 779
* 168 754
s 781
= 7 782
imp 783 89
all 784
imp 785 89
v n9
* 1 782
+ 788 5
= 787 789
imp 790 89
all 791
imp 792 89
imp 793 89
imp 786 794
imp 795 89
imp 796 592
imp 575 797
all 798
all 799
= 169 112
imp 801 89
all 802
imp 803 89
= 259 707
imp 805 89
all 806
imp 807 89
imp 808 89
imp 705 809
imp 810 89
imp 811 592
imp 804 812
imp 800 813
all 814
all 815
all 816
all 817
all 818
all 819
all 820
* 5 583
s 822
+ 823 1
= 824 265
imp 825 89
all 826
imp 827 89
+ 270 822
= 127 829
imp 830 89
all 831
imp 832 89
imp 833 89
imp 828 834
imp 835 89
imp 258 836
imp 747 837
all 838
all 839
imp 743 89
imp 840 841
imp 842 89
imp 843 89
imp 239 844
imp 845 89
imp 846 89
all 847
imp 848 89
imp 849 89
all 850
imp 851 89
s 576
= 169 853
imp 854 89
all 855
imp 856 89
imp 857 837
all 858
all 859
* 112 259
s 861
+ 862 1
s 625
* 864 5
s 865
= 863 866
imp 867 89
all 868
imp 869 89
* 1 866
+ 871 861
= 17 872
imp 873 89
all 874
imp 875 89
imp 876 89
imp 870 877
imp 878 89
imp 879 89
imp 860 880
imp 881 89
imp 882 89
imp 239 883
imp 884 89
imp 885 89
all 886
imp 887 89
imp 888 89
all 889
imp 890 89
imp 852 891
all 892
all 893
all 894
imp 852 89
all 896
imp 897 89
all 898
all 899
* 5 51
s 901
+ 902 1
= 903 265
imp 904 89
all 905
imp 906 89
+ 270 901
= 127 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 907 913
imp 914 89
imp 258 915
imp 575 916
all 917
all 918
* 363 5
s 920
= 224 921
imp 922 89
all 923
imp 924 89
* 1 921
+ 926 51
= 17 927
imp 928 89
all 929
imp 930 89
imp 931 89
imp 925 932
imp 933 89
imp 934 89
imp 919 935
imp 936 89
imp 937 89
imp 239 938
imp 939 89
imp 940 89
all 941
imp 942 89
imp 943 89
all 944
imp 945 89
all 946
= 51 0
imp 191 948
imp 192 216
imp 950 89
imp 949 951
imp 952 89
imp 192 953
all 954
= 0 0
imp 191 956
= 0 51
imp 192 958
imp 959 89
imp 957 960
imp 961 89
imp 191 962
all 963
= 127 0
= 17 0
imp 965 966
imp 965 89
= 17 51
imp 968 969
imp 970 89
imp 967 971
imp 972 89
= 112 0
= 5 0
imp 974 975
imp 974 89
= 5 51
imp 977 978
imp 979 89
imp 976 980
imp 981 89
* 127 112
= 983 0
imp 984 191
imp 984 89
= 1 51
imp 986 987
imp 988 89
imp 985 989
imp 990 89
= 1 69
imp 991 992
imp 982 993
imp 973 994
all 995
all 996
all 997
all 998
all 999
* 5 576
s 1001
+ 1002 1
= 1003 265
imp 1004 89
all 1005
imp 1006 89
+ 270 1001
= 127 1008
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
imp 1007 1013
imp 1014 89
imp 258 1015
imp 243 1016
all 1017
all 1018
= 729 226
imp 1020 89
all 1021
imp 1022 89
+ 231 112
= 17 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
imp 1023 1029
imp 1030 89
imp 1031 89
imp 1019 1032
imp 1033 89
imp 1034 89
imp 239 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 1043 987
all 1044
all 1045
= 729 866
imp 1047 89
all 1048
imp 1049 89
+ 871 112
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1050 1056
imp 1057 89
imp 1058 89
imp 860 1059
imp 1060 89
imp 1061 89
imp 239 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 169 583
imp 1071 89
all 1072
imp 1073 89
* 5 754
s 1075
+ 1076 1
= 1077 265
imp 1078 89
all 1079
imp 1080 89
+ 270 1075
= 127 1082
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
imp 1081 1087
imp 1088 89
imp 258 1089
imp 1074 1090
all 1091
all 1092
* 627 5
s 1094
= 729 1095
imp 1096 89
all 1097
imp 1098 89
* 1 1095
+ 1100 112
= 17 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 1099 1106
imp 1107 89
imp 1108 89
imp 1093 1109
imp 1110 89
imp 1111 89
imp 239 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
* 1 112
= 5 1121
imp 1122 89
imp 1120 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
imp 1070 1128
all 1129
all 1130
all 1131
= 626 1095
imp 1133 89
all 1134
imp 1135 89
+ 1100 127
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1136 1142
imp 1143 89
imp 1144 89
imp 1093 1145
imp 1146 89
imp 1147 89
imp 239 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1120 104
imp 1156 1157
all 1158
all 1159
all 1160
all 1161
* 5 787
s 1163
+ 1164 1
= 1165 265
imp 1166 89
all 1167
imp 1168 89
+ 270 1163
= 127 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
imp 1169 1175
imp 1176 89
imp 258 1177
imp 1074 1178
all 1179
all 1180
imp 1181 1145
imp 1182 89
imp 1183 89
imp 239 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
* 787 754
* 5 1193
s 1194
+ 1195 1
= 1196 265
imp 1197 89
all 1198
imp 1199 89
+ 270 1194
= 127 1201
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1200 1206
imp 1207 89
imp 258 1208
imp 1074 1209
all 1210
all 1211
s 983
+ 1213 1
= 1214 1095
imp 1215 89
all 1216
imp 1217 89
+ 1100 983
= 17 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1218 1224
imp 1225 89
imp 1226 89
imp 1212 1227
imp 1228 89
imp 1229 89
imp 239 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1120 1238
imp 1192 1239
all 1240
all 1241
all 1242
all 1243
all 1244
= 259 0
imp 1246 973
imp 1246 89
v n10
= 169 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 1178
all 1254
all 1255
+ 627 1
s 754
* 1258 5
s 1259
= 1257 1260
imp 1261 89
all 1262
imp 1263 89
* 1 1260
+ 1265 259
= 17 1266
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
imp 1264 1271
imp 1272 89
imp 1273 89
imp 1256 1274
imp 1275 89
imp 1276 89
imp 239 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
imp 1248 1285
imp 1286 89
imp 1247 1287
imp 1288 89
imp 1246 982
imp 1253 1090
all 1291
all 1292
= 626 1260
imp 1294 89
all 1295
imp 1296 89
+ 1265 127
= 17 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 1297 1303
imp 1304 89
imp 1305 89
imp 1293 1306
imp 1307 89
imp 1308 89
imp 239 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1248 1317
imp 1318 89
imp 1290 1319
imp 1320 89
imp 1246 991
imp 1253 1209
all 1323
all 1324
= 729 1260
imp 1326 89
all 1327
imp 1328 89
+ 1265 112
= 17 1330
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 1329 1335
imp 1336 89
imp 1337 89
imp 1325 1338
imp 1339 89
imp 1340 89
imp 239 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1248 1349
imp 1350 89
imp 1322 1351
imp 1352 89
imp 1353 992
imp 1321 1354
imp 1289 1355
all 1356
all 1357
all 1358
all 1359
all 1360
all 1361
* 51 112
s 1363
= 296 1364
imp 1365 89
all 1366
imp 1367 89
* 1 1364
+ 1369 0
= 127 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1368 1375
imp 1376 89
= 729 259
imp 1378 89
all 1379
imp 1380 89
* 363 576
s 1382
= 169 1383
imp 1384 89
all 1385
imp 1386 89
* 1 1383
+ 1388 17
= 583 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1387 1394
imp 1395 89
= 168 0
imp 1397 191
imp 1397 89
imp 1399 987
imp 1400 89
imp 1398 1401
imp 1402 89
s 18
+ 1404 1
s 363
* 1406 576
s 1407
= 1405 1408
imp 1409 89
all 1410
imp 1411 89
* 1 1408
+ 1413 18
= 583 1414
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
imp 1412 1419
imp 1420 89
imp 1403 1421
imp 1396 1422
imp 1381 1423
all 1424
all 1425
all 1426
= 1 5
imp 1427 1428
imp 258 1429
imp 1377 1430
all 1431
all 1432
all 1433
all 1434
imp 1435 89
imp 780 1436
imp 1437 89
imp 1438 89
imp 1362 1439
imp 1440 89
imp 1441 89
imp 1000 1442
imp 1443 89
imp 1444 89
imp 964 1445
imp 1446 89
imp 1447 89
imp 955 1448
imp 1449 89
imp 1450 89
imp 947 1451
imp 1452 89
imp 1453 89
imp 900 1454
imp 1455 89
hyp
mp 222 1457 1457
mp 900 1457 1457
mp 947 1457 1457
mp 955 1457 1457
mp 964 1457 1457
mp 1000 1457 1457
mp 1362 1457 1457
mp 780 1457 1457
mp 1435 1465 1457
intro 1466
mp 1438 1464 1467
intro 1468
mp 1441 1463 1469
intro 1470
mp 1444 1462 1471
intro 1472
mp 1447 1461 1473
intro 1474
mp 1450 1460 1475
intro 1476
mp 1453 1459 1477
intro 1478
mp 1456 1458 1479
intro 1480
intro 1481
= 7 445
imp 1483 89
all 1484
imp 1485 89
* 1 445
+ 1487 5
= 576 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
imp 1486 1493
imp 1494 89
imp 1495 1428
all 1496
imp 344 1497
all 1498
= 1 17
imp 688 1500
= 25 17
imp 1502 89
all 1503
imp 1504 89
spec 1498 5 1457
spec 92 5 1457
mp 1505 1506 1507
spec 1501 1 1508
mp 258 1509 1457
intro 1510
* 263 259
s 1512
= 7 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 5
= 576 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
= 1 6
imp 1526 1527
all 1528
imp 487 1529
imp 1498 1530
all 1531
= 2 17
imp 1533 89
all 1534
imp 1535 89
* 51 127
s 1537
= 7 1538
imp 1539 89
all 1540
imp 1541 89
* 1 1538
+ 1543 5
= 259 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1542 1549
imp 1550 89
imp 1551 191
all 1552
imp 1536 1553
ind 1498
= 296 1538
imp 1556 89
all 1557
imp 1558 89
+ 1543 0
= 259 1560
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
imp 1559 1565
imp 1566 89
* 51 259
s 1568
= 169 1569
imp 1570 89
all 1571
imp 1572 89
* 1 1569
+ 1574 17
= 576 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
imp 1573 1580
imp 1581 89
= 7 1569
imp 1583 89
all 1584
imp 1585 89
+ 1574 5
= 576 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 1586 1592
imp 1593 89
imp 1594 104
imp 1582 1595
* 51 576
s 1597
= 169 1598
imp 1599 89
all 1600
imp 1601 89
* 1 1598
+ 1603 17
= 583 1604
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
imp 1602 1609
imp 1610 89
= 7 1598
imp 1612 89
all 1613
imp 1614 89
+ 1603 5
= 583 1616
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 1615 1621
imp 1622 89
imp 1623 104
imp 1611 1624
all 1625
* 363 583
s 1627
= 169 1628
imp 1629 89
all 1630
imp 1631 89
* 1 1628
+ 1633 17
= 754 1634
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
imp 1632 1639
imp 1640 89
= 7 1628
imp 1642 89
all 1643
imp 1644 89
+ 1633 5
= 754 1646
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 1645 1651
imp 1652 89
imp 1653 104
imp 1641 1654
all 1655
all 1656
= 787 526
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 524 1662
imp 1663 89
= 787 681
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
imp 680 1669
imp 1670 89
imp 1671 104
imp 1664 1672
all 1673
all 1674
all 1675
spec 694 127 1457
spec 1676 112 1677
spec 1657 0 1678
spec 1626 1 1679
spec 1596 0 1680
mp 1551 1681 1457
mp 1567 1682 1457
intro 1683
gen 1684
intro 1685
mp 1554 1555 1686
= 7 1383
imp 1688 89
all 1689
imp 1690 89
+ 1388 5
= 583 1692
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
imp 1691 1697
imp 1698 89
imp 1699 89
all 1700
imp 763 89
all 1702
imp 1703 89
= 787 251
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
imp 249 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
all 1714
spec 400 259 1457
spec 1715 127 1716
spec 1704 5 1717
= 5 168
= 17 1
+ 1 51
+ 5 51
= 1722 1
refl 168
law 1724
= 1721 363
* 625 583
s 1727
= 7 1728
imp 1729 89
all 1730
imp 1731 89
* 1 1728
+ 1733 5
= 754 1734
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
imp 1732 1739
imp 1740 89
= 1 112
imp 1741 1742
= 113 259
imp 1744 89
all 1745
imp 1746 89
= 113 363
imp 1748 89
all 1749
imp 1750 89
= 128 625
imp 1752 89
all 1753
imp 1754 89
= 626 5
imp 1756 89
all 1757
imp 1758 89
imp 1759 699
imp 1755 1760
+ 259 1
= 1762 17
imp 1763 89
all 1764
imp 1765 89
= 1762 5
imp 1767 89
all 1768
imp 1769 89
imp 108 1770
imp 1766 1771
all 1772
spec 125 17 1457
spec 1773 168 1774
spec 1761 127 1775
spec 102 17 1457
mp 1751 1776 1777
mp 1381 1778 1457
mp 1747 1457 1779
spec 1743 1 1780
mp 1699 1781 1457
refl 1
law 1783
subst 1428 1 17 1782 1784
+ 112 51
= 1786 1
+ 51 17
= 1 363
= 363 1
+ 17 51
+ 1 112
= 113 1792
spec 15 17 1457
spec 1793 51 1794
= 1 1786
+ 17 0
s 1797
+ 112 0
s 1799
= 1800 193
add0 17
law 1802
refl 1798
law 1804
subst 1801 1797 17 1803 1805
addS 17 0
law 1807
subst 1787 1798 168 1806 1808
refl 1791
law 1810
subst 1796 1791 168 1809 1811
subst 1790 1791 1788 1795 1812
subst 1789 168 1788 1813 1725
subst 1787 1788 168 1814 1795
subst 1726 17 1 1785 1815
subst 1723 168 168 1725 1816
s 1722
+ 1818 1
= 1819 1408
imp 1820 89
all 1821
imp 1822 89
+ 1413 1722
= 583 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
imp 1823 1829
imp 1830 89
= 169 1408
imp 1832 89
all 1833
imp 1834 89
+ 1413 17
= 583 1836
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 1835 1841
imp 1842 89
* 864 583
s 1844
= 729 1845
imp 1846 89
all 1847
imp 1848 89
* 1 1845
+ 1850 112
= 754 1851
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
imp 1849 1856
imp 1857 89
= 7 1845
imp 1859 89
all 1860
imp 1861 89
+ 1850 5
= 754 1863
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
imp 1862 1868
imp 1869 89
imp 1870 1720
imp 1858 1871
s 627
* 1873 754
s 1874
= 169 1875
imp 1876 89
all 1877
imp 1878 89
* 1 1875
+ 1880 17
= 787 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 1879 1886
imp 1887 89
= 7 1875
imp 1889 89
all 1890
imp 1891 89
+ 1880 5
= 787 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 1892 1898
imp 1899 89
imp 1900 104
imp 1888 1901
all 1902
* 363 787
s 1904
= 169 1905
imp 1906 89
all 1907
imp 1908 89
* 1 1905
+ 1910 17
= 1249 1911
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 1909 1916
imp 1917 89
= 7 1905
imp 1919 89
all 1920
imp 1921 89
+ 1910 5
= 1249 1923
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
imp 1922 1928
imp 1929 89
imp 1930 104
imp 1918 1931
all 1932
all 1933
v n11
= 1935 526
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
imp 524 1940
imp 1941 89
= 1935 681
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
imp 680 1947
imp 1948 89
imp 1949 104
imp 1942 1950
all 1951
all 1952
all 1953
spec 694 576 1457
spec 1954 259 1955
spec 1934 168 1956
spec 1903 5 1957
spec 1872 1721 1958
mp 1843 1959 1457
imp 1397 948
imp 1399 216
imp 1962 89
imp 1961 1963
imp 1964 89
= 626 576
imp 1966 89
all 1967
imp 1968 89
= 169 1728
imp 1970 89
all 1971
imp 1972 89
+ 1733 17
= 754 1974
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
imp 1973 1979
imp 1980 89
= 363 0
imp 1982 191
imp 1982 89
imp 1984 987
imp 1985 89
imp 1983 1986
imp 1987 89
= 1405 1845
imp 1989 89
all 1990
imp 1991 89
+ 1850 18
= 754 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1992 1998
imp 1999 89
imp 1988 2000
imp 1981 2001
imp 1969 2002
= 1257 583
imp 2004 89
all 2005
imp 2006 89
* 627 754
s 2008
= 169 2009
imp 2010 89
all 2011
imp 2012 89
* 1 2009
+ 2014 17
= 787 2015
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
imp 2013 2020
imp 2021 89
= 625 0
imp 2023 191
imp 2023 89
imp 2025 987
imp 2026 89
imp 2024 2027
imp 2028 89
= 1405 1875
imp 2030 89
all 2031
imp 2032 89
+ 1880 18
= 787 2034
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
imp 2033 2039
imp 2040 89
imp 2029 2041
imp 2022 2042
imp 2007 2043
all 2044
= 729 754
imp 2046 89
all 2047
imp 2048 89
* 1406 787
s 2050
= 1405 2051
imp 2052 89
all 2053
imp 2054 89
* 1 2051
+ 2056 18
= 1249 2057
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
imp 2055 2062
imp 2063 89
imp 1403 2064
imp 1918 2065
imp 2049 2066
all 2067
all 2068
spec 2069 17 1457
spec 2045 1 2070
spec 2003 51 2071
mp 1381 2072 1457
mp 1699 2073 1457
spec 954 168 1457
= 0 168
= 296 363
imp 2077 89
all 2078
imp 2079 89
= 0 1
imp 2081 89
imp 309 2082
spec 189 0 1457
spec 2083 168 2084
spec 300 17 1457
mp 2080 2085 2086
subst 1789 168 0 1457 1725
mp 2076 2087 2088
intro 2089
mp 1399 2075 2090
mp 1965 2074 2091
mp 1831 1960 2092
subst 1720 1721 168 1817 2093
mp 1719 1457 2094
intro 2095
gen 2096
mp 1701 1718 2097
intro 2098
dne 2099
intro 2100
gen 2101
intro 2102
intro 2103
gen 2104
mp 1532 1687 2105
mp 1499 1511 2106
intro 2107
intro 2108
intro 2109
gen 2110
gen 2111
gen 2112
gen 2113
mp 1435 1482 2114
intro 2115
* 259 127
s 2117
+ 2118 1
= 2119 1260
imp 2120 89
all 2121
imp 2122 89
+ 1265 2117
= 17 2124
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 2123 2129
imp 2130 89
imp 2131 89
imp 1325 2132
imp 2133 89
imp 2134 89
imp 239 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
= 169 1935
imp 2144 89
all 2145
imp 2146 89
* 1249 787
* 5 2148
s 2149
+ 2150 1
= 2151 265
imp 2152 89
all 2153
imp 2154 89
+ 270 2149
= 127 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2155 2161
imp 2162 89
imp 258 2163
imp 2147 2164
all 2165
all 2166
s 787
* 2168 5
s 2169
= 626 2170
imp 2171 89
all 2172
imp 2173 89
* 1 2170
+ 2175 127
= 17 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2174 2181
imp 2182 89
imp 2183 89
imp 2167 2184
imp 2185 89
imp 2186 89
imp 239 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
= 729 2170
imp 2196 89
all 2197
imp 2198 89
+ 2175 112
= 17 2200
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
imp 2199 2205
imp 2206 89
imp 2207 89
imp 2167 2208
imp 2209 89
imp 2210 89
imp 239 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 104
imp 2195 2220
v n12
= 169 2222
imp 2223 89
all 2224
imp 2225 89
* 1935 1249
* 5 2227
s 2228
+ 2229 1
= 2230 265
imp 2231 89
all 2232
imp 2233 89
+ 270 2228
= 127 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2234 2240
imp 2241 89
imp 258 2242
imp 2226 2243
all 2244
all 2245
s 1249
* 2247 5
s 2248
= 626 2249
imp 2250 89
all 2251
imp 2252 89
* 1 2249
+ 2254 127
= 17 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 2253 2260
imp 2261 89
imp 2262 89
imp 2246 2263
imp 2264 89
imp 2265 89
imp 239 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
= 729 2249
imp 2275 89
all 2276
imp 2277 89
+ 2254 112
= 17 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 2278 2284
imp 2285 89
imp 2286 89
imp 2246 2287
imp 2288 89
imp 2289 89
imp 239 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 104
imp 2274 2299
all 2300
* 2222 1935
* 5 2302
s 2303
+ 2304 1
= 2305 265
imp 2306 89
all 2307
imp 2308 89
+ 270 2303
= 127 2310
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
imp 2309 2315
imp 2316 89
imp 258 2317
imp 1074 2318
all 2319
all 2320
imp 2321 1145
imp 2322 89
imp 2323 89
imp 239 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2321 1109
imp 2333 89
imp 2334 89
imp 239 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 104
imp 2332 2344
all 2345
all 2346
spec 1161 983 1457
spec 2347 259 2348
spec 2301 1 2349
spec 2221 69 2350
mp 1350 1457 1457
intro 2352
intro 2353
mp 1352 1457 2354
intro 2355
dne 2356
mp 1248 2357 1457
mp 1349 2351 2358
* 5 1249
s 2360
+ 2361 1
= 2362 265
imp 2363 89
all 2364
imp 2365 89
+ 270 2360
= 127 2367
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
imp 2366 2372
imp 2373 89
imp 258 2374
imp 2147 2375
all 2376
all 2377
+ 853 1
= 2379 2170
imp 2380 89
all 2381
imp 2382 89
+ 2175 576
= 17 2384
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
imp 2383 2389
imp 2390 89
imp 2391 89
imp 2378 2392
imp 2393 89
imp 2394 89
imp 239 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2147 1178
all 2404
all 2405
imp 2406 2208
imp 2407 89
imp 2408 89
imp 239 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
* 576 112
s 2418
+ 2419 1
= 2420 2170
imp 2421 89
all 2422
imp 2423 89
+ 2175 2418
= 17 2425
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
imp 2424 2430
imp 2431 89
imp 2432 89
imp 2167 2433
imp 2434 89
imp 2435 89
imp 239 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2417 2444
imp 2403 2445
* 5 1935
s 2447
+ 2448 1
= 2449 265
imp 2450 89
all 2451
imp 2452 89
+ 270 2447
= 127 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 2453 2459
imp 2460 89
imp 258 2461
imp 2226 2462
all 2463
all 2464
imp 2465 2263
imp 2466 89
imp 2467 89
imp 239 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2226 2375
all 2477
all 2478
imp 2479 2287
imp 2480 89
imp 2481 89
imp 239 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
= 1214 2249
imp 2491 89
all 2492
imp 2493 89
+ 2254 983
= 17 2495
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 2494 2500
imp 2501 89
imp 2502 89
imp 2246 2503
imp 2504 89
imp 2505 89
imp 239 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2490 2514
imp 2476 2515
all 2516
* 5 2222
s 2518
+ 2519 1
= 2520 265
imp 2521 89
all 2522
imp 2523 89
+ 270 2518
= 127 2525
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
imp 2524 2530
imp 2531 89
imp 258 2532
imp 1074 2533
all 2534
all 2535
imp 2536 1145
imp 2537 89
imp 2538 89
imp 239 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 1074 2462
all 2548
all 2549
imp 2550 1109
imp 2551 89
imp 2552 89
imp 239 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2321 1227
imp 2562 89
imp 2563 89
imp 239 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2561 2572
imp 2547 2573
all 2574
all 2575
v n13
* 5 2577
s 2578
+ 2579 1
= 2580 265
imp 2581 89
all 2582
imp 2583 89
+ 270 2578
= 127 2585
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
imp 2584 2590
imp 2591 89
imp 258 2592
imp 1074 2593
all 2594
all 2595
imp 2596 1145
imp 2597 89
imp 2598 89
imp 239 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
* 2577 754
* 5 2608
s 2609
+ 2610 1
= 2611 265
imp 2612 89
all 2613
imp 2614 89
+ 270 2609
= 127 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 2615 2621
imp 2622 89
imp 258 2623
imp 1074 2624
all 2625
all 2626
imp 2627 1227
imp 2628 89
imp 2629 89
imp 239 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 1120 2638
imp 2607 2639
all 2640
all 2641
all 2642
spec 1244 127 1457
spec 2643 112 2644
spec 2576 259 2645
spec 2517 17 2646
spec 2446 5 2647
mp 1286 1457 1457
intro 2649
intro 2650
mp 1288 1457 2651
intro 2652
dne 2653
mp 1248 2654 1457
mp 1285 2648 2655
mp 1318 1457 1457
intro 2657
intro 2658
mp 1320 1457 2659
intro 2660
dne 2661
mp 1248 2662 1457
mp 1317 2656 2663
mp 2143 2359 2664
mp 992 1457 2665
intro 2666
imp 1246 974
= 112 51
imp 1248 2669
imp 2670 89
imp 2668 2671
imp 2672 89
= 2117 0
imp 2674 191
imp 2674 89
imp 2676 987
imp 2677 89
imp 2675 2678
imp 2679 89
= 1 413
imp 2680 2681
imp 973 2682
imp 2673 2683
= 576 0
imp 2685 965
imp 2685 89
= 127 51
imp 2687 2688
imp 2689 89
imp 2686 2690
imp 2691 89
imp 1246 975
imp 1248 978
imp 2694 89
imp 2693 2695
imp 2696 89
* 576 259
= 2698 0
imp 2699 191
imp 2699 89
imp 2701 987
imp 2702 89
imp 2700 2703
imp 2704 89
* 127 5
= 1 2706
imp 2705 2707
imp 2697 2708
imp 2692 2709
all 2710
= 583 0
imp 2712 966
imp 2712 89
imp 2714 969
imp 2715 89
imp 2713 2716
imp 2717 89
imp 2685 975
imp 2687 978
imp 2720 89
imp 2719 2721
imp 2722 89
* 583 576
= 2724 0
imp 2725 191
imp 2725 89
imp 2727 987
imp 2728 89
imp 2726 2729
imp 2730 89
imp 2731 992
imp 2723 2732
imp 2718 2733
all 2734
all 2735
= 754 0
imp 2737 966
imp 2737 89
imp 2739 969
imp 2740 89
imp 2738 2741
imp 2742 89
* 754 112
= 2744 0
imp 2745 191
imp 2745 89
imp 2747 987
imp 2748 89
imp 2746 2749
imp 2750 89
imp 2751 992
imp 982 2752
imp 2743 2753
all 2754
all 2755
all 2756
spec 999 127 1457
spec 2757 112 2758
spec 2736 17 2759
spec 2711 5 2760
spec 2684 1 2761
mp 1247 1457 1457
intro 2763
intro 2764
mp 1288 1457 2765
intro 2766
dne 2767
mp 1246 2768 1457
mp 973 2762 2769
mp 1290 1457 1457
intro 2771
intro 2772
mp 1320 1457 2773
intro 2774
dne 2775
mp 1246 2776 1457
mp 982 2770 2777
mp 1322 1457 1457
intro 2779
intro 2780
mp 1352 1457 2781
intro 2782
dne 2783
mp 1246 2784 1457
mp 991 2778 2785
mp 992 1457 2786
intro 2787
mp 1248 2667 2788
intro 2789
dne 2790
intro 2791
intro 2792
intro 2793
gen 2794
gen 2795
gen 2796
gen 2797
gen 2798
gen 2799
mp 1362 2116 2800
intro 2801
s 583
= 169 2803
imp 2804 89
all 2805
imp 2806 89
imp 2807 1178
all 2808
all 2809
* 1873 5
s 2811
= 626 2812
imp 2813 89
all 2814
imp 2815 89
* 1 2812
+ 2817 127
= 17 2818
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
imp 2816 2823
imp 2824 89
imp 2825 89
imp 2810 2826
imp 2827 89
imp 2828 89
imp 239 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2807 1090
all 2838
all 2839
= 729 2812
imp 2841 89
all 2842
imp 2843 89
+ 2817 112
= 17 2845
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
imp 2844 2850
imp 2851 89
imp 2852 89
imp 2840 2853
imp 2854 89
imp 2855 89
imp 239 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2807 1209
all 2865
all 2866
= 1214 2812
imp 2868 89
all 2869
imp 2870 89
+ 2817 983
= 17 2872
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
imp 2871 2877
imp 2878 89
imp 2879 89
imp 2867 2880
imp 2881 89
imp 2882 89
imp 239 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
imp 2864 2891
imp 2837 2892
all 2893
all 2894
imp 1242 2895
all 2896
imp 243 1090
all 2898
all 2899
= 626 226
imp 2901 89
all 2902
imp 2903 89
+ 231 127
= 17 2905
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
imp 2904 2910
imp 2911 89
imp 2912 89
imp 2900 2913
imp 2914 89
imp 2915 89
imp 239 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 243 837
all 2925
all 2926
imp 2927 1032
imp 2928 89
imp 2929 89
imp 239 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
* 754 583
* 5 2939
s 2940
+ 2941 1
= 2942 265
imp 2943 89
all 2944
imp 2945 89
+ 270 2940
= 127 2947
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
imp 2946 2952
imp 2953 89
imp 258 2954
imp 243 2955
all 2956
all 2957
= 1214 226
imp 2959 89
all 2960
imp 2961 89
+ 231 983
= 17 2963
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
imp 2962 2968
imp 2969 89
imp 2970 89
imp 2958 2971
imp 2972 89
imp 2973 89
imp 239 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2938 2982
imp 2924 2983
all 2984
all 2985
ind 1242
imp 243 1209
all 2988
all 2989
imp 2990 1032
imp 2991 89
imp 2992 89
imp 239 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
= 64 51
imp 243 1178
all 3003
all 3004
imp 3005 1032
imp 3006 89
imp 3007 89
imp 239 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 3016 987
spec 1045 112 1457
spec 3017 5 3018
mp 2924 3019 1457
refl 5
law 3021
subst 1500 5 51 3020 3022
= 55 51
imp 2900 1032
imp 3025 89
imp 3026 89
imp 239 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3035 987
spec 1045 17 1457
spec 3036 1 3037
mp 2938 3038 1457
subst 1428 1 51 3039 1784
spec 56 51 1457
subst 3024 51 1 3040 3041
subst 3002 51 5 3023 3042
refl 59
law 3044
subst 992 59 51 3043 3045
spec 294 413 1457
subst 3001 51 59 3046 3047
intro 3048
intro 3049
gen 3050
gen 3051
mp 2986 2987 3052
= 169 754
imp 3054 89
all 3055
imp 3056 89
imp 3057 2375
all 3058
all 3059
* 853 5
s 3061
= 729 3062
imp 3063 89
all 3064
imp 3065 89
* 1 3062
+ 3067 112
= 17 3068
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
imp 3066 3073
imp 3074 89
imp 3075 89
imp 3060 3076
imp 3077 89
imp 3078 89
imp 239 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
* 1 259
= 17 3088
imp 3089 89
imp 3087 3090
imp 3091 89
imp 3092 89
all 3093
= 169 1258
imp 3095 89
all 3096
imp 3097 89
imp 3098 2375
all 3099
all 3100
s 853
* 3102 5
s 3103
= 729 3104
imp 3105 89
all 3106
imp 3107 89
* 1 3104
+ 3109 112
= 17 3110
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 3108 3115
imp 3116 89
imp 3117 89
imp 3101 3118
imp 3119 89
imp 3120 89
imp 239 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
= 169 787
imp 3130 89
all 3131
imp 3132 89
imp 3133 2462
all 3134
all 3135
* 2803 5
s 3137
= 729 3138
imp 3139 89
all 3140
imp 3141 89
* 1 3138
+ 3143 112
= 17 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
imp 3142 3149
imp 3150 89
imp 3151 89
imp 3136 3152
imp 3153 89
imp 3154 89
imp 239 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
* 1 576
= 5 3164
imp 3165 89
imp 3163 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3129 3171
imp 857 2462
all 3173
all 3174
imp 3175 1059
imp 3176 89
imp 3177 89
imp 239 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 2536 1109
imp 3187 89
imp 3188 89
imp 239 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
* 1 583
= 5 3198
imp 3199 89
imp 3197 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3186 3205
all 3206
spec 1131 127 1457
spec 3207 17 3208
spec 3172 5 3209
mp 2837 3210 1457
imp 3098 2164
all 3212
all 3213
= 2119 3104
imp 3215 89
all 3216
imp 3217 89
+ 3109 2117
= 17 3219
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
imp 239 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3133 2375
all 3239
all 3240
imp 3241 3152
imp 3242 89
imp 3243 89
imp 239 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 3090
imp 3253 89
imp 3254 89
all 3255
imp 3098 1178
all 3257
all 3258
= 626 3104
imp 3260 89
all 3261
imp 3262 89
+ 3109 127
= 17 3264
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
imp 3263 3269
imp 3270 89
imp 3271 89
imp 3259 3272
imp 3273 89
imp 3274 89
imp 239 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
= 169 2168
imp 3284 89
all 3285
imp 3286 89
imp 3287 2375
all 3288
all 3289
s 2803
* 3291 5
s 3292
= 729 3293
imp 3294 89
all 3295
imp 3296 89
* 1 3293
+ 3298 112
= 17 3299
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 3297 3304
imp 3305 89
imp 3306 89
imp 3290 3307
imp 3308 89
imp 3309 89
imp 239 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 1253 2462
all 3319
all 3320
imp 3321 1338
imp 3322 89
imp 3323 89
imp 239 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 3166
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3318 3337
spec 3207 112 3208
spec 3338 5 3339
mp 3283 3340 1457
imp 3287 2243
all 3342
all 3343
s 2698
+ 3345 1
= 3346 3293
imp 3347 89
all 3348
imp 3349 89
+ 3298 2698
= 17 3351
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
imp 3350 3356
imp 3357 89
imp 3358 89
imp 3344 3359
imp 3360 89
imp 3361 89
imp 239 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
= 169 2247
imp 3371 89
all 3372
imp 3373 89
imp 3374 2318
all 3375
all 3376
s 1258
* 3378 5
s 3379
= 729 3380
imp 3381 89
all 3382
imp 3383 89
* 1 3380
+ 3385 112
= 17 3386
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 3384 3391
imp 3392 89
imp 3393 89
imp 3377 3394
imp 3395 89
imp 3396 89
imp 239 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
* 59 2698
= 1 983
* 69 2724
= 1121 3408
= 1 127
refl 112
law 3411
subst 3410 112 1001 1457 3412
* 17 583
* 3414 1
= 3415 3408
refl 17
law 3417
subst 1742 17 3088 1457 3418
* 3414 1001
= 3420 1
* 259 576
* 5 3422
* 1 3423
= 1 3408
= 3408 1
* 64 3422
* 5 17
* 3428 1
* 5 70
= 3429 3430
spec 86 1 1457
spec 85 5 3432
spec 3431 3422 3433
* 64 2698
* 3428 2724
= 3436 3429
* 583 1
= 3438 3198
spec 66 576 1457
spec 3439 259 3440
refl 3435
law 3442
subst 3437 2698 3422 3441 3443
* 1 2724
= 3408 3445
* 1 17
= 70 3447
spec 66 5 1457
spec 3448 1 3449
refl 3406
law 3451
subst 3446 59 64 3450 3452
subst 3426 3435 3427 3444 3453
subst 3426 3427 3424 3434 3454
subst 3425 3406 3424 3455 3452
* 1 3422
* 5 3457
* 576 583
* 5 3459
* 17 3460
= 3461 1
* 59 3422
* 69 3459
* 1 3459
= 3464 3465
refl 3463
law 3467
subst 3466 59 64 3450 3468
= 1 3464
* 148 1
* 112 59
= 3471 3472
all 3473
spec 86 5 1457
spec 3474 1 3475
spec 84 3422 3476
subst 3470 3463 3458 3477 3468
subst 3462 3463 3427 3469 3478
subst 3462 3427 3424 3434 3479
* 576 3088
* 5 3481
* 583 1001
* 17 3483
= 3484 70
= 3483 1
* 1 2698
* 5 2724
= 3488 59
refl 3487
law 3490
subst 3489 2698 3422 3441 3491
* 3164 259
* 822 1
* 5 3438
= 3494 3495
spec 85 576 3432
spec 3496 259 3497
* 576 1
* 3499 259
* 583 5
* 3501 576
= 3502 3164
spec 3439 1 3440
refl 3500
law 3505
subst 3503 3499 3164 3504 3506
= 1 3502
* 3501 1
* 583 59
= 3509 3510
* 754 5
* 3512 1
* 754 59
= 3513 3514
all 3515
spec 86 576 1457
spec 3516 1 3517
spec 3511 259 3518
subst 3508 3500 3481 3519 3506
subst 3486 3500 3493 3507 3520
subst 3486 3493 3487 3498 3521
subst 3486 3487 3457 3492 3522
refl 3482
law 3524
subst 3485 3481 3457 3523 3525
* 17 3438
= 3415 3527
spec 3474 576 3475
spec 3528 3088 3529
subst 3421 3482 3458 3526 3530
subst 3421 3458 3424 3480 3531
subst 3421 3424 3406 3456 3532
subst 3416 3088 17 3419 3533
subst 3409 1001 112 3413 3534
refl 413
law 3536
subst 3407 413 3406 3535 3537
imp 3133 2243
all 3539
all 3540
= 1214 3138
imp 3542 89
all 3543
imp 3544 89
+ 3143 983
= 17 3546
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
imp 3545 3551
imp 3552 89
imp 3553 89
imp 3541 3554
imp 3555 89
imp 3556 89
imp 239 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 1253 2318
all 3566
all 3567
imp 3568 1338
imp 3569 89
imp 3570 89
imp 239 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
* 112 2148
s 3580
+ 3581 1
= 3582 3380
imp 3583 89
all 3584
imp 3585 89
+ 3385 3580
= 17 3587
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
imp 3586 3592
imp 3593 89
imp 3594 89
imp 3377 3595
imp 3596 89
imp 3597 89
imp 239 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3579 3606
* 2577 2222
* 5 3608
s 3609
+ 3610 1
= 3611 265
imp 3612 89
all 3613
imp 3614 89
+ 270 3609
= 127 3616
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
imp 3615 3621
imp 3622 89
imp 258 3623
imp 747 3624
all 3625
all 3626
imp 3627 841
imp 3628 89
imp 3629 89
imp 239 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 857 3624
all 3639
all 3640
* 112 2227
s 3642
+ 3643 1
= 3644 866
imp 3645 89
all 3646
imp 3647 89
+ 871 3642
= 17 3649
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
imp 3648 3654
imp 3655 89
imp 3656 89
imp 3641 3657
imp 3658 89
imp 3659 89
imp 239 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3638 3668
all 3669
spec 894 2698 1457
spec 3670 127 3671
spec 3607 59 3672
= 626 3138
imp 3674 89
all 3675
imp 3676 89
+ 3143 127
= 17 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 3677 3683
imp 3684 89
imp 3685 89
imp 3136 3686
imp 3687 89
imp 3688 89
imp 239 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 1253 2533
all 3698
all 3699
imp 3700 1274
imp 3701 89
imp 3702 89
imp 239 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
* 259 112
s 3712
+ 3713 1
= 3714 1260
imp 3715 89
all 3716
imp 3717 89
+ 1265 3712
= 17 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3718 3724
imp 3725 89
imp 3726 89
imp 3568 3727
imp 3728 89
imp 3729 89
imp 239 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3332 3738
imp 3711 3739
imp 2147 2593
all 3741
all 3742
imp 3743 2184
imp 3744 89
imp 3745 89
imp 239 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 2147 2533
all 3755
all 3756
imp 3757 2208
imp 3758 89
imp 3759 89
imp 239 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 2147 3624
all 3769
all 3770
= 1214 2170
imp 3772 89
all 3773
imp 3774 89
+ 2175 983
= 17 3776
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
imp 3775 3781
imp 3782 89
imp 3783 89
imp 3771 3784
imp 3785 89
imp 3786 89
imp 239 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3768 3795
imp 3754 3796
all 3797
spec 3798 5 1457
spec 3740 1 3799
mp 3697 3800 1457
mp 3252 3801 1457
mp 3565 3673 3802
subst 3405 3406 413 3538 3803
intro 3804
mp 3089 1457 1457
intro 3806
intro 3807
mp 3253 1457 3808
intro 3809
dne 3810
mp 3089 3805 3811
intro 3812
mp 3252 1457 1457
intro 3814
intro 3815
mp 3253 1457 3816
intro 3817
dne 3818
mp 3252 3813 3819
intro 3820
mp 3254 3821 1457
mp 3370 1457 3822
intro 3823
gen 3824
mp 3256 3341 3825
intro 3826
dne 3827
intro 3828
mp 3091 1457 3808
intro 3830
dne 3831
mp 3089 3829 3832
intro 3833
mp 3087 1457 1457
intro 3835
intro 3836
mp 3091 1457 3837
intro 3838
dne 3839
mp 3087 3834 3840
intro 3841
mp 3092 3842 1457
mp 3238 1457 3843
intro 3844
gen 3845
mp 3094 3211 3846
intro 3847
dne 3848
intro 3849
intro 3850
gen 3851
gen 3852
intro 3853
gen 3854
mp 2897 3053 3855
gen 3856
gen 3857
mp 1245 2802 3858
intro 3859
imp 2840 2826
imp 3861 89
imp 3862 89
imp 239 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 2864 104
imp 3871 3872
all 3873
all 3874
imp 1160 3875
all 3876
imp 2927 2913
imp 3878 89
imp 3879 89
imp 239 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 2938 104
imp 3888 3889
all 3890
all 3891
ind 1160
spec 3036 5 3037
mp 3888 3894 1457
subst 1720 51 1 3040 3895
intro 3896
intro 3897
gen 3898
gen 3899
mp 3892 3893 3900
imp 3057 1178
all 3902
all 3903
imp 3904 3076
imp 3905 89
imp 3906 89
imp 239 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
* 1 127
= 17 3916
imp 3917 89
imp 3915 3918
imp 3919 89
imp 3920 89
all 3921
imp 3259 3118
imp 3923 89
imp 3924 89
imp 239 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
= 5 3088
imp 3934 89
imp 3252 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3933 3940
imp 857 2375
all 3942
all 3943
imp 3944 1059
imp 3945 89
imp 3946 89
imp 239 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 2561 3166
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3955 3960
all 3961
spec 1131 112 1457
spec 3962 17 3963
spec 3941 5 3964
mp 3871 3965 1457
= 112 17
= 127 1
* 17 576
= 3969 1
subst 1742 17 3088 3811 3418
= 3969 3164
imp 3241 3686
imp 3973 89
imp 3974 89
imp 239 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3321 1274
imp 3984 89
imp 3985 89
imp 239 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3332 1720
imp 3994 3995
imp 3757 2184
imp 3997 89
imp 3998 89
imp 239 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 3768 104
imp 4007 4008
all 4009
spec 4010 5 1457
spec 3996 1 4011
= 112 260
imp 4013 89
imp 3983 4014
mp 3983 1457 1457
intro 4016
intro 4017
mp 4015 1457 4018
intro 4019
dne 4020
mp 3983 4012 4021
mp 3252 4022 3819
refl 260
law 4024
subst 3972 5 1 4023 4025
subst 3970 3088 17 3971 4026
mp 4013 1457 1457
intro 4028
intro 4029
mp 4015 1457 4030
intro 4031
dne 4032
subst 3968 260 17 4027 4033
mp 3967 1457 4034
intro 4035
gen 4036
mp 3256 3341 4037
intro 4038
dne 4039
mp 37 1457 4040
intro 4041
gen 4042
mp 3922 3966 4043
intro 4044
dne 4045
intro 4046
intro 4047
gen 4048
gen 4049
intro 4050
gen 4051
mp 3877 3901 4052
gen 4053
mp 1162 3860 4054
intro 4055
imp 3922 89
= 112 3088
imp 4058 89
imp 3252 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
* 627 17
s 4065
= 7 4066
imp 4067 89
all 4068
imp 4069 89
* 1 4066
+ 4071 5
= 112 4072
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
imp 4070 4077
imp 4078 89
imp 4079 89
all 4080
= 259 251
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 249 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
all 4091
spec 400 5 1457
spec 4092 1 4093
spec 398 112 4094
= 127 3164
imp 4096 89
imp 3332 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
spec 4100 1 1457
= 127 232
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 230 4108
imp 4109 89
= 576 251
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 249 4115
imp 4116 89
= 576 1170
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
imp 1169 4122
imp 4123 89
imp 4117 4124
imp 3057 4125
all 4126
all 4127
= 169 3062
imp 4129 89
all 4130
imp 4131 89
+ 3067 17
= 127 4133
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
imp 4132 4138
imp 4139 89
imp 4140 89
imp 4128 4141
imp 4142 89
imp 4143 89
imp 4110 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
spec 3250 17 1457
* 51 17
s 4151
= 224 4152
imp 4153 89
all 4154
imp 4155 89
* 1 4152
+ 4157 51
= 112 4158
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
imp 4156 4163
imp 4164 89
* 263 127
s 4166
= 1077 4167
imp 4168 89
all 4169
imp 4170 89
* 1 4167
+ 4172 1075
= 259 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 4171 4178
imp 4179 89
imp 811 4180
imp 1074 4181
all 4182
all 4183
imp 4184 4080
imp 4185 89
imp 4186 89
imp 4165 4187
imp 4188 89
spec 4147 5 1457
mp 4165 1457 1457
= 729 1258
imp 4192 89
all 4193
imp 4194 89
= 7 448
imp 4196 89
all 4197
imp 4198 89
* 1 448
+ 4200 5
= 576 4201
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
imp 4199 4206
imp 4207 89
* 1406 259
s 4209
= 1165 4210
imp 4211 89
all 4212
imp 4213 89
* 1 4210
+ 4215 1163
= 576 4216
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
imp 4214 4221
imp 4222 89
imp 4208 4223
imp 4195 4224
* 263 576
s 4226
= 2362 4227
imp 4228 89
all 4229
imp 4230 89
* 1 4227
+ 4232 2360
= 583 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 4231 4238
imp 4239 89
imp 592 4240
imp 3287 4241
all 4242
spec 4243 5 1457
spec 4225 1 4244
+ 583 1
= 4246 2803
imp 4247 89
all 4248
imp 4249 89
+ 754 1
= 4251 5
imp 4252 89
all 4253
imp 4254 89
= 729 5
imp 4256 89
all 4257
imp 4258 89
imp 4255 4259
imp 2049 4260
= 626 17
imp 4262 89
all 4263
imp 4264 89
imp 108 1759
imp 4265 4266
all 4267
spec 125 6 1457
spec 4268 576 4269
spec 4261 853 4270
mp 1074 4271 1457
spec 102 576 1457
mp 4250 4272 4273
mp 2807 4245 4274
mp 811 4275 1457
intro 4276
intro 4277
gen 4278
gen 4279
mp 4184 1457 4280
mp 4079 4281 1457
intro 4282
mp 4186 4191 4283
intro 4284
mp 4189 4190 4285
intro 4286
mp 4149 4150 4287
intro 4288
mp 3252 1457 4289
* 1873 17
s 4291
= 1003 4292
imp 4293 89
all 4294
imp 4295 89
* 1 4292
+ 4297 1001
= 112 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 4296 4303
imp 4304 89
= 626 4292
imp 4306 89
all 4307
imp 4308 89
+ 4297 127
= 112 4310
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
imp 4309 4315
imp 4316 89
* 3102 112
s 4318
= 1257 4319
imp 4320 89
all 4321
imp 4322 89
* 1 4319
+ 4324 259
= 127 4325
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
imp 4323 4330
imp 4331 89
= 7 4319
imp 4333 89
all 4334
imp 4335 89
+ 4324 5
= 127 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
imp 4336 4342
imp 4343 89
imp 4344 3968
imp 4332 4345
* 3291 127
s 4347
= 169 4348
imp 4349 89
all 4350
imp 4351 89
* 1 4348
+ 4353 17
= 259 4354
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
imp 4352 4359
imp 4360 89
= 7 4348
imp 4362 89
all 4363
imp 4364 89
+ 4353 5
= 259 4366
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
imp 4365 4371
imp 4372 89
imp 4373 104
imp 4361 4374
all 4375
= 169 448
imp 4377 89
all 4378
imp 4379 89
+ 4200 17
= 576 4381
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 4380 4386
imp 4387 89
imp 4208 104
imp 4388 4389
all 4390
all 4391
= 583 526
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
imp 524 4397
imp 4398 89
= 583 681
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 680 4404
imp 4405 89
imp 4406 104
imp 4399 4407
all 4408
all 4409
all 4410
spec 694 17 1457
spec 4411 5 4412
spec 4392 625 4413
spec 4376 112 4414
spec 4346 3088 4415
mp 4317 4416 1457
= 1257 627
imp 4418 89
all 4419
imp 4420 89
= 2379 853
imp 4422 89
all 4423
imp 4424 89
* 853 112
s 4426
= 7 4427
imp 4428 89
all 4429
imp 4430 89
* 1 4427
+ 4432 5
= 127 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 4431 4438
imp 4439 89
= 824 4319
imp 4441 89
all 4442
imp 4443 89
+ 4324 822
= 127 4445
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
imp 4444 4450
imp 4451 89
imp 4440 4452
imp 4425 4453
imp 2807 4181
all 4455
spec 4456 127 1457
spec 4454 1 4457
spec 92 625 1457
mp 4421 4458 4459
mp 4079 4460 1457
mp 4305 4417 4461
mp 4058 4290 4462
intro 4463
mp 4061 4103 4464
intro 4465
mp 4102 1457 4466
intro 4467
gen 4468
mp 4081 4095 4469
intro 4470
dne 4471
intro 4472
mp 1058 1457 1457
intro 4474
intro 4475
mp 1060 1457 4476
intro 4477
dne 4478
mp 1058 4473 4479
intro 4480
mp 860 1457 1457
intro 4482
intro 4483
mp 1060 1457 4484
intro 4485
dne 4486
mp 860 4481 4487
intro 4488
mp 1061 1457 1457
intro 4490
intro 4491
mp 1063 1457 4492
intro 4493
dne 4494
mp 1061 4489 4495
intro 4496
mp 239 1457 1457
intro 4498
intro 4499
mp 1063 1457 4500
intro 4501
dne 4502
mp 239 4497 4503
intro 4504
mp 1064 4505 1457
mp 4064 1457 4506
intro 4507
gen 4508
mp 1066 1457 4509
intro 4510
dne 4511
mp 4057 1457 4512
intro 4513
gen 4514
mp 1069 1457 4515
intro 4516
dne 4517
intro 4518
gen 4519
gen 4520
gen 4521
mp 1132 4056 4522
intro 4523
= 626 4152
imp 4525 89
all 4526
imp 4527 89
+ 4157 127
= 112 4529
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 4528 4534
imp 4535 89
= 7 4152
imp 4537 89
all 4538
imp 4539 89
+ 4157 5
= 112 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 4540 4546
imp 4547 89
= 112 1
imp 4548 4549
imp 4536 4550
= 169 1364
imp 4552 89
all 4553
imp 4554 89
+ 1369 17
= 127 4556
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
imp 4555 4561
imp 4562 89
= 7 1364
imp 4564 89
all 4565
imp 4566 89
+ 1369 5
= 127 4568
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
imp 4567 4573
imp 4574 89
imp 4575 104
imp 4563 4576
all 4577
= 576 526
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 524 4583
imp 4584 89
= 576 681
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 680 4590
imp 4591 89
imp 4592 104
imp 4585 4593
all 4594
all 4595
all 4596
spec 694 5 1457
spec 4597 1 4598
spec 692 0 4599
spec 4578 17 4600
spec 4551 51 4601
mp 1031 4602 1457
mp 239 4603 1457
intro 4604
mp 1031 1457 1457
intro 4606
intro 4607
mp 1033 1457 4608
intro 4609
dne 4610
mp 1031 4605 4611
intro 4612
mp 1019 1457 1457
intro 4614
intro 4615
mp 1033 1457 4616
intro 4617
dne 4618
mp 1019 4613 4619
intro 4620
mp 1034 1457 1457
intro 4622
intro 4623
mp 1036 1457 4624
intro 4625
dne 4626
mp 1034 4621 4627
intro 4628
mp 1036 1457 4500
intro 4630
dne 4631
mp 239 4629 4632
intro 4633
mp 1037 4634 1457
mp 969 1457 4635
intro 4636
gen 4637
mp 1039 1457 4638
intro 4639
dne 4640
mp 978 1457 4641
intro 4642
gen 4643
mp 1042 1457 4644
intro 4645
dne 4646
intro 4647
gen 4648
gen 4649
mp 1046 4524 4650
intro 4651
= 3447 51
mp 970 1457 1457
intro 4654
intro 4655
mp 972 1457 4656
intro 4657
dne 4658
mp 968 4659 1457
subst 1742 17 51 4660 3418
mp 979 1457 1457
intro 4662
intro 4663
mp 981 1457 4664
intro 4665
dne 4666
mp 977 4667 1457
subst 1500 5 51 4668 3022
subst 3024 51 5 4669 3041
subst 4653 51 17 4661 4670
refl 69
law 4672
subst 2681 69 51 4671 4673
mp 988 1457 1457
intro 4675
intro 4676
mp 990 1457 4677
intro 4678
dne 4679
= 0 983
= 296 2117
imp 4682 89
all 4683
imp 4684 89
spec 2083 983 2084
= 296 259
imp 4687 89
all 4688
imp 4689 89
= 296 576
imp 4691 89
all 4692
imp 4693 89
* 576 5
= 296 4695
imp 4696 89
all 4697
imp 4698 89
imp 309 4699
imp 4694 4700
spec 316 127 1457
spec 4701 112 4702
= 0 127
imp 4704 89
= 2 259
imp 4706 89
all 4707
imp 4708 89
imp 2082 309
imp 97 4710
spec 210 0 1457
spec 4711 127 4712
spec 97 127 1457
mp 4709 4713 4714
refl 0
law 4716
subst 191 0 127 1457 4717
mp 965 1457 4718
intro 4719
mp 4705 4715 4720
mp 4690 4703 4721
= 0 112
imp 4723 89
= 2 127
imp 4725 89
all 4726
imp 4727 89
spec 4711 112 4712
spec 97 112 1457
mp 4728 4729 4730
subst 191 0 112 1457 4717
mp 974 1457 4732
intro 4733
mp 4724 4731 4734
mp 424 4722 4735
mp 4685 4686 4736
= 1 2117
refl 983
law 4739
subst 4738 983 0 1457 4740
mp 4681 4737 4741
intro 4742
mp 986 4680 4743
subst 104 51 69 4674 4744
mp 992 1457 4745
intro 4746
= 318 0
mp 976 1457 1457
intro 4749
intro 4750
mp 981 1457 4751
intro 4752
dne 4753
mp 974 4754 1457
subst 1500 5 0 4755 3022
mul0 17
law 4757
subst 4748 0 5 4756 4758
subst 2681 69 0 4759 4673
mp 985 1457 1457
intro 4761
intro 4762
mp 990 1457 4763
intro 4764
dne 4765
* 259 1
= 4767 0
subst 3410 112 0 1457 3412
mul0 127
law 4770
subst 4768 0 112 4769 4771
mp 984 4766 4772
subst 104 0 69 4760 4773
mp 992 1457 4774
intro 4775
mp 977 4747 4776
intro 4777
dne 4778
mp 992 1457 4779
intro 4780
= 3447 0
mp 967 1457 1457
intro 4783
intro 4784
mp 972 1457 4785
intro 4786
dne 4787
mp 965 4788 1457
subst 1742 17 0 4789 3418
spec 49 5 1457
subst 4782 0 17 4790 4791
subst 2681 69 0 4792 4673
= 3916 0
= 1 259
refl 127
law 4796
subst 4795 127 0 1457 4797
spec 49 112 1457
subst 4794 0 127 4798 4799
mp 984 4766 4800
subst 104 0 69 4793 4801
mp 992 1457 4802
intro 4803
mp 968 4781 4804
intro 4805
dne 4806
intro 4807
intro 4808
intro 4809
gen 4810
gen 4811
gen 4812
gen 4813
gen 4814
mp 1000 4652 4815
intro 4816
intro 4717
mp 957 1457 4818
mp 191 1457 1457
intro 4820
dne 4821
intro 4822
mp 959 4819 4823
intro 4824
intro 4825
gen 4826
mp 964 4817 4827
intro 4828
mp 949 1457 4823
refl 51
law 4831
intro 4832
mp 950 4830 4833
intro 4834
intro 4835
gen 4836
mp 955 4829 4837
intro 4838
= 169 627
imp 4840 89
all 4841
imp 4842 89
imp 4843 916
all 4844
all 4845
* 1406 5
s 4847
= 224 4848
imp 4849 89
all 4850
imp 4851 89
* 1 4848
+ 4853 51
= 17 4854
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
imp 4852 4859
imp 4860 89
imp 4861 89
imp 4846 4862
imp 4863 89
imp 4864 89
imp 239 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 946 4873
all 4874
imp 243 916
all 4876
all 4877
imp 4878 283
imp 4879 89
imp 4880 89
imp 239 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
ind 946
spec 294 51 1457
mp 4889 4890 4891
imp 857 916
all 4893
all 4894
imp 4895 1059
imp 4896 89
imp 4897 89
imp 239 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
* 51 51
imp 747 916
all 4908
all 4909
imp 4910 841
imp 4911 89
imp 4912 89
imp 239 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
* 112 51
s 4922
+ 4923 1
= 4924 866
imp 4925 89
all 4926
imp 4927 89
+ 871 4922
= 17 4929
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
imp 4928 4934
imp 4935 89
imp 4936 89
imp 4895 4937
imp 4938 89
imp 4939 89
imp 239 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4921 4948
all 4949
spec 894 51 1457
spec 4950 1 4951
spec 4949 51 4952
mp 946 4953 1457
subst 4906 4907 51 3041 4954
intro 4955
gen 4956
mp 4875 4892 4957
mp 947 4839 4958
intro 4959
imp 1070 89
all 4961
imp 4962 89
imp 898 4963
all 4964
imp 1043 89
all 4966
imp 4967 89
ind 898
spec 4966 51 1457
spec 294 1 1457
mp 294 4970 4971
intro 4972
mp 4968 4969 4973
imp 2864 89
all 4975
imp 4976 89
spec 4975 3447 1457
* 112 576
s 4979
+ 4980 1
= 4981 2812
imp 4982 89
all 4983
imp 4984 89
+ 2817 4979
= 17 4986
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
imp 4985 4991
imp 4992 89
imp 4993 89
imp 2840 4994
imp 4995 89
imp 4996 89
imp 239 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 1120 5005
imp 747 1178
all 5007
all 5008
imp 5009 841
imp 5010 89
imp 5011 89
imp 239 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 857 1178
all 5021
all 5022
* 112 583
s 5024
+ 5025 1
= 5026 866
imp 5027 89
all 5028
imp 5029 89
+ 871 5024
= 17 5031
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 5030 5036
imp 5037 89
imp 5038 89
imp 5023 5039
imp 5040 89
imp 5041 89
imp 239 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 5020 5050
all 5051
spec 894 17 1457
spec 5052 5 5053
spec 5006 1 5054
mp 852 5055 1457
mp 891 4978 5056
intro 5057
mp 4977 1457 5058
intro 5059
gen 5060
mp 897 1457 5061
intro 5062
dne 5063
intro 5064
gen 5065
mp 4965 4974 5066
gen 5067
mp 900 4960 5068
intro 5069
* 127 576
s 5071
+ 5072 1
= 5073 2812
imp 5074 89
all 5075
imp 5076 89
+ 2817 5071
= 17 5078
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
imp 5077 5083
imp 5084 89
imp 5085 89
imp 2840 5086
imp 5087 89
imp 5088 89
imp 239 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
* 259 583
s 5098
+ 5099 1
= 5100 3104
imp 5101 89
all 5102
imp 5103 89
+ 3109 5098
= 17 5105
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
imp 5104 5110
imp 5111 89
imp 5112 89
imp 3259 5113
imp 5114 89
imp 5115 89
imp 239 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 1495 258
imp 3098 5125
all 5126
all 5127
imp 5128 89
imp 5112 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 592 258
imp 3287 5137
all 5138
all 5139
imp 5140 89
imp 3306 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
* 17 127
= 787 756
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
imp 753 5155
imp 5156 89
imp 5157 258
imp 747 5158
all 5159
all 5160
imp 5161 89
imp 743 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
all 5170
all 5171
spec 779 5 1457
spec 5172 1 5173
spec 777 363 5174
spec 5149 5150 5175
* 576 754
s 5177
+ 5178 1
= 5179 3293
imp 5180 89
all 5181
imp 5182 89
+ 3298 5177
= 17 5184
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
imp 5183 5189
imp 5190 89
imp 5191 89
imp 3290 5192
imp 5193 89
imp 5194 89
imp 239 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 3374 2462
all 5204
all 5205
* 583 787
s 5207
+ 5208 1
= 5209 3380
imp 5210 89
all 5211
imp 5212 89
+ 3385 5207
= 17 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 5213 5219
imp 5220 89
imp 5221 89
imp 5206 5222
imp 5223 89
imp 5224 89
imp 239 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
= 112 232
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
imp 230 5238
imp 5239 89
= 259 2367
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
imp 2366 5245
imp 5246 89
imp 4088 5247
imp 3287 5248
all 5249
all 5250
= 112 5184
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
imp 5183 5256
imp 5257 89
imp 5258 89
imp 5251 5259
imp 5260 89
imp 5261 89
imp 5240 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
spec 5231 5 1457
spec 5265 1 1457
= 224 1364
imp 5270 89
all 5271
imp 5272 89
+ 1369 51
= 127 5274
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 5273 5279
imp 5280 89
= 296 853
imp 5282 89
all 5283
imp 5284 89
= 296 2803
imp 5286 89
all 5287
imp 5288 89
imp 1551 4548
imp 5289 5290
spec 5127 0 1457
spec 5291 51 5292
spec 300 259 1457
mp 5285 5293 5294
mp 5281 5295 1457
mp 239 1457 5296
= 5 583
imp 5298 89
= 1165 1513
imp 5300 89
all 5301
imp 5302 89
+ 1518 1163
= 576 5304
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 5303 5309
imp 5310 89
+ 263 1
= 5312 1258
imp 5313 89
all 5314
imp 5315 89
+ 1406 1
= 5317 2168
imp 5318 89
all 5319
imp 5320 89
= 7 1408
imp 5322 89
all 5323
imp 5324 89
+ 1413 5
= 583 5326
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 5325 5331
imp 5332 89
* 1406 127
s 5334
= 7 5335
imp 5336 89
all 5337
imp 5338 89
* 1 5335
+ 5340 5
= 259 5341
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 5339 5346
imp 5347 89
imp 5333 5348
imp 5321 5349
* 1 754
imp 763 1495
imp 3374 5352
all 5353
spec 5354 6 1457
spec 5350 5351 5355
= 5317 6
imp 5357 89
all 5358
imp 5359 89
imp 4259 5360
spec 175 6 1457
spec 5361 583 5362
mp 3057 5363 1457
mp 5316 5356 5364
= 729 787
imp 5366 89
all 5367
imp 5368 89
= 2362 1408
imp 5370 89
all 5371
imp 5372 89
+ 1413 2360
= 583 5374
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
imp 5373 5379
imp 5380 89
imp 1699 5381
imp 5369 5382
* 263 583
s 5384
= 2449 5385
imp 5386 89
all 5387
imp 5388 89
* 1 5385
+ 5390 2447
= 754 5391
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
imp 5389 5396
imp 5397 89
imp 763 5398
imp 1253 5399
all 5400
spec 5401 5 1457
spec 5383 1 5402
mp 3057 5403 1457
all 5354
s 1935
= 169 5406
imp 5407 89
all 5408
imp 5409 89
imp 5410 797
all 5411
all 5412
= 729 2168
imp 5414 89
all 5415
imp 5416 89
imp 688 1699
imp 5417 5418
imp 5413 5419
s 2222
= 169 5421
imp 5422 89
all 5423
imp 5424 89
* 168 787
s 5426
= 7 5427
imp 5428 89
all 5429
imp 5430 89
* 1 5427
+ 5432 5
= 1249 5433
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
imp 5431 5438
imp 5439 89
imp 5440 763
imp 5425 5441
all 5442
all 5443
imp 1495 763
imp 3374 5445
imp 5444 5446
all 5447
* 168 1249
s 5449
= 7 5450
imp 5451 89
all 5452
imp 5453 89
* 1 5450
+ 5455 5
= 1935 5456
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 5454 5461
imp 5462 89
imp 5463 796
imp 575 5464
all 5465
all 5466
imp 592 796
imp 804 5468
imp 5467 5469
all 5470
all 5471
* 168 1935
s 5473
= 7 5474
imp 5475 89
all 5476
imp 5477 89
* 1 5474
+ 5479 5
= 2222 5480
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
imp 5478 5485
imp 5486 89
= 1249 585
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
imp 582 5492
imp 5493 89
imp 5487 5494
imp 575 5495
all 5496
all 5497
= 754 707
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 705 5503
imp 5504 89
imp 5505 5440
imp 804 5506
imp 5498 5507
all 5508
all 5509
all 5510
* 168 2222
s 5512
= 7 5513
imp 5514 89
all 5515
imp 5516 89
* 1 5513
+ 5518 5
= 2577 5519
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 5517 5524
imp 5525 89
imp 5526 592
imp 575 5527
all 5528
all 5529
imp 811 5463
imp 804 5531
imp 5530 5532
all 5533
all 5534
all 5535
all 5536
v n14
= 5538 789
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
imp 786 5543
imp 5544 89
imp 5545 592
imp 575 5546
all 5547
all 5548
= 2222 585
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 582 5554
imp 5555 89
imp 811 5556
imp 804 5557
imp 5549 5558
all 5559
all 5560
all 5561
all 5562
all 5563
spec 820 259 1457
spec 5564 127 5565
spec 5537 112 5566
spec 5511 17 5567
spec 5472 2803 5568
spec 5448 5 5569
spec 5420 1 5570
mp 5405 5571 1457
mp 3098 5572 1457
mp 258 5573 1457
mp 1495 5404 5574
mp 5311 5365 5575
intro 5576
= 25 754
imp 5578 89
all 5579
imp 5580 89
imp 1720 89
imp 5582 4259
imp 121 5583
spec 210 5 1457
spec 5584 583 5585
= 729 6
imp 5587 89
all 5588
imp 5589 89
imp 5590 121
spec 332 5 1457
spec 5591 583 5592
mp 3098 5593 1457
mp 5581 5586 5594
mp 5299 5595 1457
mp 3057 5577 5596
mp 1177 1457 5597
intro 5598
* 17 1249
s 5600
+ 5601 1
s 6
* 5603 127
s 5604
= 5602 5605
imp 5606 89
all 5607
imp 5608 89
* 1 5605
+ 5610 5600
= 259 5611
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
imp 5609 5616
imp 5617 89
subst 1500 5 583 1457 3022
s 2168
* 5620 127
s 5621
= 2362 5622
imp 5623 89
all 5624
imp 5625 89
* 1 5622
+ 5627 2360
= 259 5628
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
imp 5626 5633
imp 5634 89
* 1258 112
s 5636
= 7 5637
imp 5638 89
all 5639
imp 5640 89
* 1 5637
+ 5642 5
= 127 5643
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
imp 5641 5648
imp 5649 89
+ 2803 1
= 5651 5637
imp 5652 89
all 5653
imp 5654 89
+ 5642 583
= 127 5656
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
imp 5655 5661
imp 5662 89
+ 1258 1
* 2168 127
s 5665
= 5664 5666
imp 5667 89
all 5668
imp 5669 89
* 1 5666
+ 5671 754
= 259 5672
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 5670 5677
imp 5678 89
= 7 5666
imp 5680 89
all 5681
imp 5682 89
+ 5671 5
= 259 5684
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
imp 5683 5689
imp 5690 89
= 583 1
imp 5691 5692
imp 5679 5693
* 2247 259
s 5695
= 169 5696
imp 5697 89
all 5698
imp 5699 89
* 1 5696
+ 5701 17
= 576 5702
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
imp 5700 5707
imp 5708 89
= 7 5696
imp 5710 89
all 5711
imp 5712 89
+ 5701 5
= 576 5714
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 5713 5719
imp 5720 89
imp 5721 104
imp 5709 5722
all 5723
imp 1699 104
imp 1396 5725
all 5726
all 5727
= 754 526
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
imp 524 5733
imp 5734 89
= 754 681
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
imp 680 5740
imp 5741 89
imp 5742 104
imp 5735 5743
all 5744
all 5745
all 5746
spec 694 112 1457
spec 5747 17 5748
spec 5728 583 5749
spec 5724 576 5750
spec 5694 1 5751
* 1258 259
s 5753
= 5651 5754
imp 5755 89
all 5756
imp 5757 89
* 1 5754
+ 5759 583
= 576 5760
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
imp 5758 5765
imp 5766 89
= 5664 1258
imp 5768 89
all 5769
imp 5770 89
+ 2168 1
= 5772 2168
imp 5773 89
all 5774
imp 5775 89
* 2168 576
s 5777
= 7 5778
imp 5779 89
all 5780
imp 5781 89
* 1 5778
+ 5783 5
= 583 5784
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
imp 5782 5789
imp 5790 89
imp 5791 5691
imp 5776 5792
spec 5354 583 1457
spec 5793 576 5794
spec 92 2803 1457
mp 5771 5795 5796
mp 5767 5797 1457
mp 5663 5752 5798
= 169 489
imp 5800 89
all 5801
imp 5802 89
* 1 489
+ 5804 17
= 259 5805
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
imp 5803 5810
imp 5811 89
subst 5812 5 583 1457 1457
mp 5650 5799 5813
subst 5635 576 1 5814 1457
subst 5618 583 5 5619 5815
mp 1177 1457 5816
intro 5817
mp 5299 5599 5818
intro 5819
dne 5820
intro 5821
intro 5822
gen 5823
gen 5824
mp 3259 1457 5825
mp 5112 5826 1457
intro 5827
mp 5115 5297 5828
intro 5829
mp 5118 5269 5830
intro 5831
mp 5267 5268 5832
intro 5833
intro 5834
mp 5128 1457 1457
intro 5836
intro 5837
mp 5130 1457 5838
intro 5839
dne 5840
mp 5128 5835 5841
intro 5842
mp 5112 1457 1457
intro 5844
intro 5845
mp 5130 1457 5846
intro 5847
dne 5848
mp 5112 5843 5849
intro 5850
mp 5131 5851 1457
mp 5233 1457 5852
intro 5853
gen 5854
mp 5133 1457 5855
intro 5856
dne 5857
mp 5203 1457 5858
intro 5859
gen 5860
mp 5136 5176 5861
intro 5862
dne 5863
intro 5864
mp 743 1457 1457
intro 5866
intro 5867
mp 842 1457 5868
intro 5869
dne 5870
mp 743 5865 5871
intro 5872
mp 840 1457 1457
intro 5874
intro 5875
mp 842 1457 5876
intro 5877
dne 5878
mp 840 5873 5879
intro 5880
mp 843 1457 1457
intro 5882
intro 5883
mp 845 1457 5884
intro 5885
dne 5886
mp 843 5881 5887
intro 5888
mp 845 1457 4500
intro 5890
dne 5891
mp 239 5889 5892
intro 5893
mp 846 5894 1457
mp 5124 1457 5895
intro 5896
gen 5897
mp 848 1457 5898
intro 5899
dne 5900
mp 5097 1457 5901
intro 5902
gen 5903
mp 851 1457 5904
intro 5905
dne 5906
intro 5907
gen 5908
gen 5909
gen 5910
mp 895 5070 5911
intro 5912
imp 1653 89
all 5914
imp 796 89
all 5916
imp 5917 89
= 1249 251
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 249 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
all 5928
spec 400 576 1457
spec 5929 259 5930
spec 5918 5 5931
* 625 754
s 5933
= 7 5934
imp 5935 89
all 5936
imp 5937 89
* 1 5934
+ 5939 5
= 787 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 5938 5945
imp 5946 89
* 625 576
s 5948
= 169 5949
imp 5950 89
all 5951
imp 5952 89
* 1 5949
+ 5954 17
= 583 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5953 5960
imp 5961 89
= 7 5949
imp 5963 89
all 5964
imp 5965 89
+ 5954 5
= 583 5967
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
imp 5966 5972
imp 5973 89
imp 5974 104
imp 5962 5975
* 627 583
s 5977
= 169 5978
imp 5979 89
all 5980
imp 5981 89
* 1 5978
+ 5983 17
= 754 5984
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
imp 5982 5989
imp 5990 89
= 7 5978
imp 5992 89
all 5993
imp 5994 89
+ 5983 5
= 754 5996
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
imp 5995 6001
imp 6002 89
imp 6003 104
imp 5991 6004
all 6005
* 363 754
s 6007
= 169 6008
imp 6009 89
all 6010
imp 6011 89
* 1 6008
+ 6013 17
= 787 6014
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 6012 6019
imp 6020 89
= 7 6008
imp 6022 89
all 6023
imp 6024 89
+ 6013 5
= 787 6026
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
imp 6025 6031
imp 6032 89
imp 6033 104
imp 6021 6034
all 6035
all 6036
= 1249 526
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
imp 524 6042
imp 6043 89
= 1249 681
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 680 6049
imp 6050 89
imp 6051 104
imp 6044 6052
all 6053
all 6054
all 6055
spec 694 259 1457
spec 6056 127 6057
spec 6037 17 6058
spec 6006 1 6059
spec 5976 5 6060
= 729 127
imp 6062 89
all 6063
imp 6064 89
= 626 259
imp 6066 89
all 6067
imp 6068 89
imp 5947 5974
imp 6069 6070
imp 747 5441
all 6072
spec 6073 17 1457
spec 6071 1 6074
mp 6065 6075 1457
mp 1653 6076 1457
mp 4208 6061 6077
mp 4388 6078 1457
subst 5947 1 5 6079 1457
mp 1641 1457 6080
intro 6081
gen 6082
mp 5915 5932 6083
intro 6084
dne 6085
intro 6086
intro 6087
intro 6088
gen 6089
gen 6090
gen 6091
gen 6092
gen 6093
gen 6094
gen 6095
mp 821 5913 6096
intro 6097
imp 428 348
imp 309 6099
all 6100
+ 259 17
+ 6102 1
= 6103 5
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
imp 6101 6108
imp 6109 89
imp 6110 89
imp 309 6111
imp 6112 89
imp 6113 89
all 6114
+ 576 112
+ 6116 1
= 6117 5
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
imp 351 6122
imp 6123 89
imp 6124 89
imp 309 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
spec 361 113 1457
spec 6130 5 6131
imp 796 258
imp 1074 6133
all 6134
all 6135
imp 6136 89
imp 1144 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
imp 763 714
imp 747 6146
all 6147
all 6148
imp 6149 89
all 6150
= 8 259
imp 6152 89
all 6153
imp 6154 89
imp 6155 348
imp 309 6156
all 6157
+ 576 1
= 6159 5
imp 6160 89
all 6161
imp 6162 89
imp 796 714
imp 1074 6164
all 6165
all 6166
imp 6167 89
all 6168
imp 6169 89
imp 6163 6170
imp 6158 6171
imp 309 6172
= 4246 5
imp 6174 89
all 6175
imp 6176 89
imp 5440 714
imp 575 6178
all 6179
all 6180
imp 6181 89
all 6182
imp 6183 89
imp 6177 6184
imp 351 6185
imp 309 6186
all 6187
= 1935 585
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
imp 582 6193
imp 6194 89
imp 6195 714
imp 575 6196
all 6197
all 6198
imp 6199 89
all 6200
imp 6201 89
imp 4255 6202
imp 351 6203
imp 309 6204
all 6205
all 6206
spec 727 127 1457
spec 6207 112 6208
spec 6188 17 6209
spec 6173 1 6210
mp 309 6211 1457
mp 6101 6212 1457
= 1762 6102
imp 6214 89
all 6215
imp 6216 89
= 6159 6116
imp 6218 89
all 6219
imp 6220 89
imp 6121 6163
imp 6221 6222
= 4246 17
imp 6224 89
all 6225
imp 6226 89
imp 108 6177
imp 6227 6228
all 6229
+ 127 5
spec 125 127 1457
spec 6230 6231 6232
spec 6223 1 6233
= 6231 6231
spec 6215 5 1457
refl 6231
law 6237
mp 6235 6236 6238
intro 6239
mp 6217 6234 6240
mp 6107 6241 1457
mp 1770 6213 6242
= 1257 3062
imp 6244 89
all 6245
imp 6246 89
+ 3067 259
= 17 6248
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6247 6253
imp 6254 89
imp 5440 258
imp 3057 6256
all 6257
all 6258
imp 6259 89
imp 6255 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
* 627 112
s 6269
= 626 6270
imp 6271 89
all 6272
imp 6273 89
* 1 6270
+ 6275 127
= 5 6276
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
imp 6274 6281
imp 6282 89
= 127 1488
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 1486 6288
imp 6289 89
= 112 1488
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 1486 6295
imp 6296 89
imp 6290 6297
imp 1074 6298
all 6299
all 6300
imp 6301 89
imp 6283 6302
imp 6303 89
imp 6304 89
all 6305
imp 6155 480
imp 309 6307
all 6308
= 8 576
imp 6310 89
all 6311
imp 6312 89
imp 6313 561
imp 309 6314
all 6315
* 853 127
s 6317
= 169 6318
imp 6319 89
all 6320
imp 6321 89
* 1 6318
+ 6323 17
= 5 6324
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
imp 6322 6329
imp 6330 89
= 259 585
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
imp 582 6336
imp 6337 89
imp 6338 599
imp 3057 6339
all 6340
all 6341
imp 6342 89
imp 6331 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 344 6348
imp 6316 6349
imp 557 6350
imp 344 432
imp 309 6352
all 6353
= 5 4381
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
imp 4380 6359
imp 6360 89
= 576 756
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
imp 753 6366
imp 6367 89
= 112 756
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
imp 753 6373
imp 6374 89
imp 6368 6375
imp 575 6376
all 6377
all 6378
imp 6379 89
imp 6361 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 428 6385
imp 6354 6386
imp 424 6387
all 6388
spec 615 1 1457
spec 614 5 6390
spec 6389 112 6391
spec 6351 17 6392
mp 305 6393 1457
mp 6309 6394 1457
= 6117 17
imp 6396 89
all 6397
imp 6398 89
= 113 6116
imp 6400 89
all 6401
imp 6402 89
+ 583 127
= 128 6404
imp 6405 89
all 6406
imp 6407 89
+ 6404 1
= 6409 5
imp 6410 89
all 6411
imp 6412 89
imp 6413 699
imp 6408 6414
spec 1773 6102 1774
spec 6415 5 6416
+ 17 259
= 6418 6102
spec 6401 259 1457
spec 1793 259 1794
mp 6419 6420 6421
intro 6422
mp 6403 6417 6423
mp 6399 6424 1457
mp 117 6395 6425
= 2379 3138
imp 6427 89
all 6428
imp 6429 89
+ 3143 576
= 17 6431
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
imp 6430 6436
imp 6437 89
imp 5463 258
imp 3133 6439
all 6440
all 6441
imp 6442 89
imp 6438 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
spec 6449 1 1457
imp 796 6297
imp 1074 6453
all 6454
all 6455
imp 6456 89
imp 6283 6457
imp 6458 89
spec 6263 17 1457
mp 6283 1457 1457
= 259 1692
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
imp 1691 6466
imp 6467 89
= 127 1692
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
imp 1691 6473
imp 6474 89
imp 6468 6475
imp 2049 6476
= 259 756
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 753 6482
imp 6483 89
imp 6368 6484
imp 3133 6485
all 6486
spec 6487 5 1457
spec 6477 1 6488
mp 1074 6489 1457
imp 1930 6468
imp 2049 6491
imp 5463 6368
imp 3133 6493
all 6494
spec 6495 5 1457
spec 6492 1 6496
mp 1074 6497 1457
mp 796 6498 1457
mp 6290 6490 6499
intro 6500
intro 6501
gen 6502
gen 6503
mp 6456 6461 6504
intro 6505
mp 6459 6460 6506
intro 6507
mp 6265 6452 6508
intro 6509
intro 6510
mp 6301 1457 1457
intro 6512
intro 6513
mp 6303 1457 6514
intro 6515
dne 6516
mp 6301 6511 6517
intro 6518
intro 6461
intro 6520
mp 6303 1457 6521
intro 6522
dne 6523
mp 6283 6519 6524
intro 6525
mp 6304 6526 1457
mp 6451 1457 6527
intro 6528
gen 6529
mp 6306 6426 6530
intro 6531
dne 6532
mp 6268 1457 6533
intro 6534
gen 6535
mp 6151 6243 6536
intro 6537
dne 6538
intro 6539
mp 6107 1457 1457
intro 6541
intro 6542
mp 6109 1457 6543
intro 6544
dne 6545
mp 6107 6540 6546
intro 6547
mp 6101 1457 1457
intro 6549
intro 6550
mp 6109 1457 6551
intro 6552
dne 6553
mp 6101 6548 6554
intro 6555
mp 6110 1457 1457
intro 6557
intro 6558
mp 6112 1457 6559
intro 6560
dne 6561
mp 6110 6556 6562
intro 6563
mp 309 1457 1457
intro 6565
intro 6566
mp 6112 1457 6567
intro 6568
dne 6569
mp 309 6564 6570
intro 6571
mp 6113 6572 1457
mp 6145 1457 6573
intro 6574
gen 6575
mp 6115 6132 6576
intro 6577
dne 6578
gen 6579
gen 6580
gen 6581
gen 6582
mp 780 6098 6583
intro 6584
= 169 127
imp 6586 89
all 6587
imp 6588 89
imp 763 6297
imp 6589 6590
all 6591
all 6592
imp 6593 89
all 6594
imp 6595 89
imp 344 6596
all 6597
spec 6597 5 1457
mp 1505 6599 1507
intro 6600
= 169 625
imp 6602 89
all 6603
imp 6604 89
imp 6605 6590
all 6606
all 6607
imp 6608 89
all 6609
imp 6610 89
imp 487 6611
imp 6597 6612
all 6613
imp 243 715
all 6615
all 6616
imp 6617 89
all 6618
imp 6619 89
imp 1536 6620
ind 6597
= 0 251
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 249 6627
imp 6628 89
imp 1495 6629
imp 243 6630
all 6631
all 6632
spec 6618 0 1457
= 169 17
imp 6635 89
all 6636
imp 6637 89
spec 181 5 1457
= 729 0
imp 6640 89
all 6641
imp 6642 89
imp 97 4259
imp 6643 6644
spec 4268 0 4269
spec 6645 5 6646
mp 243 6647 1457
spec 97 5 1457
mp 1536 6648 6649
mp 6638 6639 6650
intro 6651
dne 6652
intro 6653
intro 6654
gen 6655
gen 6656
mp 6633 6634 6657
intro 6658
intro 6659
mp 6621 6622 6660
mp 344 1457 1457
imp 796 599
imp 4843 6663
all 6664
all 6665
imp 6666 89
all 6667
imp 6668 89
imp 5440 6375
imp 857 6670
all 6671
all 6672
imp 6673 89
all 6674
imp 6675 89
* 625 259
s 6677
= 169 6678
imp 6679 89
all 6680
imp 6681 89
* 1 6678
+ 6683 17
= 5 6684
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
imp 6682 6689
imp 6690 89
imp 6484 6375
imp 747 6692
all 6693
all 6694
imp 6695 89
imp 6691 6696
imp 6697 89
imp 6698 89
all 6699
= 59 576
imp 6701 89
all 6702
imp 6703 89
imp 6155 6704
imp 309 6705
all 6706
* 627 576
s 6708
= 169 6709
imp 6710 89
all 6711
imp 6712 89
* 1 6709
+ 6714 17
= 5 6715
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 6713 6720
imp 6721 89
= 576 789
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
imp 786 6727
imp 6728 89
= 112 789
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
imp 786 6734
imp 6735 89
imp 6729 6736
imp 1074 6737
all 6738
all 6739
imp 6740 89
imp 6722 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 6155 6746
imp 6707 6747
imp 4690 6748
= 59 583
imp 6750 89
all 6751
imp 6752 89
imp 344 6753
imp 309 6754
all 6755
= 5 1634
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
imp 1632 6761
imp 6762 89
= 583 5433
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
imp 5431 6768
imp 6769 89
= 112 5433
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
imp 5431 6775
imp 6776 89
imp 6770 6777
imp 575 6778
all 6779
all 6780
imp 6781 89
imp 6763 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
imp 6313 6787
imp 6756 6788
imp 4694 6789
all 6790
= 754 585
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 582 6796
imp 6797 89
imp 6798 599
imp 575 6799
all 6800
all 6801
imp 6802 89
imp 571 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
imp 344 6808
imp 564 6809
imp 557 6810
all 6811
all 6812
spec 615 5 1457
spec 6813 112 6814
spec 6791 17 6815
spec 6749 1 6816
mp 424 6817 1457
= 8 583
imp 6819 89
all 6820
imp 6821 89
imp 6822 6704
imp 309 6823
spec 6824 1 1457
mp 309 6825 1457
= 128 576
imp 6827 89
all 6828
imp 6829 89
= 25 259
imp 6831 89
all 6832
imp 6833 89
imp 1770 108
imp 6834 6835
spec 125 1 1457
spec 124 112 6837
spec 6836 259 6838
mp 428 6839 1457
mp 6830 6840 1457
mp 6313 6826 6841
intro 6842
intro 6843
gen 6844
mp 435 6818 6845
= 4246 127
imp 6847 89
all 6848
imp 6849 89
imp 4255 108
imp 5581 6851
spec 124 576 6837
spec 6852 112 6853
= 8 754
imp 6855 89
all 6856
imp 6857 89
imp 1741 6858
= 8 787
imp 6860 89
all 6861
imp 6862 89
imp 796 6863
all 6864
= 8 1249
imp 6866 89
all 6867
imp 6868 89
imp 5925 6869
all 6870
all 6871
spec 620 576 1457
spec 6872 259 6873
spec 6865 17 6874
spec 6859 1 6875
mp 1699 6876 1457
mp 6822 6854 6877
mp 6850 6878 1457
mp 428 6846 6879
imp 5463 6736
imp 2807 6881
all 6882
all 6883
imp 6884 89
all 6885
imp 6886 89
spec 6885 1 1457
= 5 259
imp 6889 89
= 729 583
imp 6891 89
all 6892
imp 6893 89
= 576 6026
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
imp 6025 6899
imp 6900 89
= 127 6026
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
imp 6025 6906
imp 6907 89
imp 6901 6908
imp 6894 6909
= 259 5433
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 5431 6915
imp 6916 89
imp 6770 6917
imp 3057 6918
all 6919
spec 6920 5 1457
spec 6910 1 6921
mp 747 6922 1457
* 363 1249
s 6924
= 7 6925
imp 6926 89
all 6927
imp 6928 89
* 1 6925
+ 6930 5
= 1935 6931
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
imp 6929 6936
imp 6937 89
imp 6938 6901
imp 6894 6939
imp 5487 6770
imp 3057 6941
all 6942
spec 6943 5 1457
spec 6940 1 6944
mp 747 6945 1457
mp 5440 6946 1457
mp 6484 6923 6947
intro 6948
= 25 576
imp 6950 89
all 6951
imp 6952 89
spec 5584 259 5585
spec 5591 259 5592
mp 857 6955 1457
mp 6953 6954 6956
mp 6890 6957 1457
mp 747 6949 6958
mp 6375 1457 6959
intro 6960
* 6 754
s 6962
= 169 6963
imp 6964 89
all 6965
imp 6966 89
* 1 6963
+ 6968 17
= 127 6969
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
imp 6967 6974
imp 6975 89
subst 1500 5 259 1457 3022
* 853 787
s 6978
= 7 6979
imp 6980 89
all 6981
imp 6982 89
* 1 6979
+ 6984 5
= 1249 6985
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
imp 6983 6990
imp 6991 89
* 2803 754
s 6993
= 7 6994
imp 6995 89
all 6996
imp 6997 89
* 1 6994
+ 6999 5
= 127 7000
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
imp 6998 7005
imp 7006 89
= 626 6979
imp 7008 89
all 7009
imp 7010 89
+ 6984 127
= 1249 7012
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
imp 7011 7017
imp 7018 89
* 2803 1249
s 7020
= 1257 7021
imp 7022 89
all 7023
imp 7024 89
* 1 7021
+ 7026 259
= 1935 7027
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
imp 7025 7032
imp 7033 89
= 7 7021
imp 7035 89
all 7036
imp 7037 89
+ 7026 5
= 1935 7039
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
imp 7038 7044
imp 7045 89
imp 7046 3968
imp 7034 7047
* 1258 1935
s 7049
= 169 7050
imp 7051 89
all 7052
imp 7053 89
* 1 7050
+ 7055 17
= 2222 7056
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
imp 7054 7061
imp 7062 89
= 7 7050
imp 7064 89
all 7065
imp 7066 89
+ 7055 5
= 2222 7068
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 7067 7073
imp 7074 89
imp 7075 104
imp 7063 7076
all 7077
* 363 2222
s 7079
= 169 7080
imp 7081 89
all 7082
imp 7083 89
* 1 7080
+ 7085 17
= 2577 7086
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
imp 7084 7091
imp 7092 89
= 7 7080
imp 7094 89
all 7095
imp 7096 89
+ 7085 5
= 2577 7098
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
imp 7097 7103
imp 7104 89
imp 7105 104
imp 7093 7106
all 7107
all 7108
= 5538 526
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 524 7114
imp 7115 89
= 5538 681
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 680 7121
imp 7122 89
imp 7123 104
imp 7116 7124
all 7125
all 7126
all 7127
spec 694 787 1457
spec 7128 754 7129
spec 7109 259 7130
spec 7078 112 7131
spec 7048 1 7132
mp 7019 7133 1457
mp 6992 7134 1457
subst 7007 112 1 7135 1457
intro 7136
* 6 1249
s 7138
= 169 7139
imp 7140 89
all 7141
imp 7142 89
* 1 7139
+ 7144 17
= 1935 7145
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
imp 7143 7150
imp 7151 89
= 1 576
refl 259
law 7154
subst 7153 259 5 6977 7155
subst 7152 5 259 7156 1457
mp 6992 7137 7157
subst 6976 259 5 6977 7158
mp 6375 1457 7159
intro 7160
mp 6890 6961 7161
intro 7162
dne 7163
intro 7164
intro 7165
gen 7166
gen 7167
mp 6673 6888 7168
intro 7169
intro 7170
mp 6695 1457 1457
intro 7172
intro 7173
mp 6697 1457 7174
intro 7175
dne 7176
mp 6695 7171 7177
intro 7178
mp 6691 1457 1457
intro 7180
intro 7181
mp 6697 1457 7182
intro 7183
dne 7184
mp 6691 7179 7185
intro 7186
mp 6698 7187 1457
mp 6887 1457 7188
intro 7189
gen 7190
mp 6700 6880 7191
intro 7192
dne 7193
mp 6676 1457 7194
intro 7195
gen 7196
mp 1701 1718 7197
intro 7198
dne 7199
mp 6669 1457 7200
intro 7201
gen 7202
mp 6595 6662 7203
intro 7204
dne 7205
intro 7206
= 25 168
imp 7208 89
all 7209
imp 7210 89
imp 186 108
imp 7211 7212
spec 124 193 6837
spec 7213 17 7214
spec 102 1 1457
mp 102 7215 7216
mp 487 7217 1457
mp 344 7207 7218
intro 7219
intro 7220
gen 7221
mp 6614 6661 7222
mp 6598 6601 7223
intro 7224
intro 7225
intro 7226
gen 7227
gen 7228
gen 7229
gen 7230
mp 728 6585 7231
intro 7232
+ 534 5
= 7234 259
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
imp 680 7239
imp 7240 89
+ 534 17
= 7242 259
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
imp 524 7247
imp 7248 89
= 729 6678
imp 7250 89
all 7251
imp 7252 89
* 6678 1
+ 7254 112
= 7255 576
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
imp 7253 7260
imp 7261 89
= 7 6678
imp 7263 89
all 7264
imp 7265 89
+ 7254 5
= 7267 576
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 7266 7272
imp 7273 89
imp 7274 1720
imp 7262 7275
* 6709 1
+ 7277 17
= 7278 583
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 6713 7283
imp 7284 89
= 7 6709
imp 7286 89
all 7287
imp 7288 89
+ 7277 5
= 7290 583
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
imp 7289 7295
imp 7296 89
imp 7297 104
imp 7285 7298
all 7299
= 651 754
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
imp 650 7305
imp 7306 89
= 369 754
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
imp 367 7312
imp 7313 89
imp 7314 104
imp 7307 7315
all 7316
all 7317
spec 670 127 1457
spec 7318 244 7319
spec 7300 5 7320
spec 7276 1 7321
+ 6683 5
= 576 7323
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
imp 7266 7328
imp 7329 89
imp 7330 7274
* 578 1
+ 7332 5
= 7333 583
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
imp 582 7338
imp 7339 89
imp 592 7340
all 7341
= 754 251
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
imp 249 7347
imp 7348 89
= 383 754
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
imp 249 7354
imp 7355 89
imp 7349 7356
all 7357
all 7358
spec 675 127 1457
spec 7359 112 7360
spec 7342 17 7361
spec 7331 5 7362
mp 533 7363 1457
mp 7249 7322 7364
spec 7331 1 7362
mp 688 7366 1457
mp 7241 7365 7367
intro 7368
intro 7369
gen 7370
gen 7371
gen 7372
gen 7373
gen 7374
mp 695 7233 7375
intro 7376
mp 249 1457 1457
intro 7378
intro 7379
mp 257 1457 7380
intro 7381
dne 7382
mp 249 1457 7383
mp 255 1457 1457
intro 7385
intro 7386
mp 257 1457 7387
intro 7388
dne 7389
spec 7244 1 1457
* 492 5
+ 7392 17
= 7393 1
subst 4795 127 251 1457 4797
= 7393 42
= 534 525
spec 66 245 1457
spec 7397 1 7398
refl 383
law 7400
subst 7396 382 250 7399 7401
subst 7394 251 127 7395 7402
mp 384 7391 7403
intro 7404
mp 7246 1457 7405
intro 7406
gen 7407
mp 254 7390 7408
intro 7409
dne 7410
mp 387 7384 7411
intro 7412
intro 7413
gen 7414
gen 7415
gen 7416
gen 7417
mp 676 7377 7418
intro 7419
imp 637 89
all 7421
+ 632 17
= 633 7423
+ 1 127
= 7425 1792
= 127 112
imp 7426 7427
+ 1 259
= 7429 13
= 259 5
imp 7430 7431
all 7432
spec 46 112 1457
spec 7433 17 7434
spec 7428 632 7435
+ 4065 127
= 7437 1
= 576 1
* 627 1
+ 7440 112
+ 4065 112
= 7441 7442
imp 344 1720
imp 121 7444
spec 214 5 1457
spec 7445 1 7446
= 729 627
imp 7448 89
all 7449
imp 7450 89
= 626 853
imp 7452 89
all 7453
imp 7454 89
+ 1094 112
= 7456 576
+ 7440 127
= 7458 576
imp 7459 204
imp 7457 7460
imp 7455 7461
= 1257 2803
imp 7463 89
all 7464
imp 7465 89
+ 3061 127
= 7467 583
* 853 1
+ 7469 259
= 7470 583
imp 7471 204
imp 7468 7472
imp 7466 7473
all 7474
= 2379 1258
imp 7476 89
all 7477
imp 7478 89
+ 3137 259
= 7480 754
* 2803 1
+ 7482 17
= 7483 754
imp 7484 204
imp 7481 7485
imp 7479 7486
all 7487
all 7488
= 626 2168
imp 7490 89
all 7491
imp 7492 89
+ 1259 112
= 7494 787
* 1258 1
+ 7496 17
= 7497 787
imp 7498 204
imp 7495 7499
imp 7493 7500
all 7501
all 7502
all 7503
= 633 1249
= 636 1249
imp 7506 204
imp 7505 7507
imp 631 7508
all 7509
all 7510
all 7511
all 7512
spec 645 259 1457
spec 7513 127 7514
spec 7504 17 7515
spec 7489 112 7516
spec 7475 1 7517
spec 7462 5 7518
mp 7451 7519 1457
mp 637 7520 1457
mp 634 7521 1457
mp 108 7447 7522
= 1257 853
imp 7524 89
all 7525
imp 7526 89
= 7437 576
= 7441 576
imp 7529 344
imp 7528 7530
imp 7527 7531
= 2379 2803
imp 7533 89
all 7534
imp 7535 89
+ 3061 259
= 7537 583
+ 7469 127
= 7539 583
imp 7540 204
imp 7538 7541
imp 7536 7542
all 7543
= 5651 1258
imp 7545 89
all 7546
imp 7547 89
+ 3137 576
= 7549 754
imp 7550 7485
imp 7548 7551
all 7552
all 7553
spec 7504 112 7515
spec 7554 17 7555
spec 7544 5 7556
spec 7532 1 7557
mp 631 7558 1457
mp 634 7559 1457
mp 637 7560 1457
mp 204 7523 7561
subst 1500 5 1 7562 3022
subst 1428 1 5 7563 1784
refl 7423
law 7565
subst 7443 5 1 7564 7566
= 1 7456
refl 636
law 7569
subst 7568 636 259 1457 7570
subst 7439 636 7423 7567 7571
subst 7438 259 7423 7572 1457
mp 7424 7436 7573
mp 3967 1457 7574
intro 7575
gen 7576
mp 7422 1457 7577
intro 7578
dne 7579
mp 37 1457 7580
intro 7581
gen 7582
mp 654 1457 7583
intro 7584
dne 7585
intro 7586
mp 662 1457 1457
intro 7588
intro 7589
mp 664 1457 7590
intro 7591
dne 7592
mp 662 7587 7593
intro 7594
mp 367 1457 1457
intro 7596
intro 7597
mp 664 1457 7598
intro 7599
dne 7600
mp 367 7595 7601
intro 7602
mp 665 7603 1457
intro 7604
mp 655 1457 1457
intro 7606
intro 7607
mp 657 1457 7608
intro 7609
dne 7610
mp 655 7605 7611
intro 7612
mp 650 1457 1457
intro 7614
intro 7615
mp 657 1457 7616
intro 7617
dne 7618
mp 650 7613 7619
intro 7620
mp 658 7621 1457
intro 7622
intro 7623
gen 7624
gen 7625
gen 7626
gen 7627
mp 671 7420 7628
intro 7629
s 7437
+ 7631 1
= 7632 7437
imp 7633 89
all 7634
imp 7635 89
spec 181 633 1457
+ 7456 1
= 7638 7437
imp 7639 89
all 7640
imp 7641 89
= 7632 7456
imp 7643 89
all 7644
imp 7645 89
+ 4426 259
s 7647
+ 7648 1
* 853 17
+ 7650 127
= 7649 7651
imp 7652 89
all 7653
imp 7654 89
+ 7651 1
= 7656 5
imp 7657 89
all 7658
imp 7659 89
= 7649 5
imp 7661 89
all 7662
imp 7663 89
imp 7660 7664
imp 7655 7665
* 2803 127
+ 7667 576
s 7668
+ 7669 1
= 7670 17
imp 7671 89
all 7672
imp 7673 89
= 7670 5
imp 7675 89
all 7676
imp 7677 89
imp 108 7678
imp 7674 7679
all 7680
s 633
spec 125 7682 1457
spec 7681 636 7683
spec 7666 633 7684
+ 4065 627
+ 7686 1
= 7687 7456
imp 7688 89
all 7689
imp 7690 89
= 7632 7686
imp 7692 89
all 7693
imp 7694 89
+ 4426 853
= 7649 7696
imp 7697 89
all 7698
imp 7699 89
+ 7696 1
= 7701 5
imp 7702 89
all 7703
imp 7704 89
imp 7705 7664
imp 7700 7706
+ 632 625
spec 7681 7708 7683
spec 7707 636 7709
+ 4065 625
+ 7711 1
= 7712 7686
imp 7713 89
all 7714
imp 7715 89
= 7632 7711
imp 7717 89
all 7718
imp 7719 89
+ 4426 627
= 7649 7721
imp 7722 89
all 7723
imp 7724 89
+ 7721 1
= 7726 5
imp 7727 89
all 7728
imp 7729 89
imp 7730 7664
imp 7725 7731
+ 632 363
spec 7681 7733 7683
spec 7732 7708 7734
= 7682 7733
= 7631 1
imp 7737 7664
spec 110 7682 1457
spec 7738 7733 7739
= 1 7711
addS 632 112
law 7742
refl 7733
law 7744
subst 7741 7733 7682 7743 7745
mp 7736 7740 7746
mp 7720 7735 7747
+ 4065 1
= 7749 4065
imp 7750 89
all 7751
imp 7752 89
+ 4426 1
= 7754 4426
imp 7755 89
all 7756
imp 7757 89
= 1257 5
imp 7759 89
all 7760
imp 7761 89
+ 4426 5
= 7726 7763
imp 7764 89
all 7765
imp 7766 89
imp 7762 7767
imp 7758 7768
+ 7667 1
= 7770 7667
imp 7771 89
all 7772
imp 7773 89
+ 7667 17
+ 7775 1
+ 7667 5
= 7776 7777
imp 7778 89
all 7779
imp 7780 89
imp 108 7781
imp 7774 7782
all 7783
+ 5753 1
= 7785 112
imp 7786 89
all 7787
imp 7788 89
+ 5753 17
+ 7790 1
= 7791 135
imp 7792 89
all 7793
imp 7794 89
imp 108 7795
imp 7789 7796
all 7797
all 7798
spec 144 632 1457
spec 7799 632 7800
spec 7784 363 7801
spec 7769 625 7802
spec 92 632 1457
mp 7753 7803 7804
mp 631 7805 1457
mp 7716 7748 7806
mp 7695 7710 7807
+ 1094 1
= 7809 7456
imp 7810 89
all 7811
imp 7812 89
= 7687 1094
imp 7814 89
all 7815
imp 7816 89
= 7701 7650
imp 7818 89
all 7819
imp 7820 89
+ 7650 1
= 7822 5
imp 7823 89
all 7824
imp 7825 89
imp 7826 7705
imp 7821 7827
+ 7667 2803
+ 7829 1
= 7830 17
imp 7831 89
all 7832
imp 7833 89
= 7830 5
imp 7835 89
all 7836
imp 7837 89
imp 108 7838
imp 7834 7839
all 7840
spec 125 7708 1457
spec 7841 635 7842
spec 7828 636 7843
* 627 168
+ 7845 1
= 7846 1094
imp 7847 89
all 7848
imp 7849 89
= 7687 7845
imp 7851 89
all 7852
imp 7853 89
* 853 363
= 7701 7855
imp 7856 89
all 7857
imp 7858 89
+ 7855 1
= 7860 5
imp 7861 89
all 7862
imp 7863 89
imp 7864 7705
imp 7859 7865
* 625 6
spec 7841 7867 7842
spec 7866 635 7868
= 7708 7867
= 7686 1
imp 7871 7705
spec 110 7708 1457
spec 7872 7867 7873
= 1 7845
mulS 625 5
law 7876
refl 7867
law 7878
subst 7875 7867 7708 7877 7879
mp 7870 7874 7880
mp 7854 7869 7881
= 7860 3061
imp 7883 89
all 7884
imp 7885 89
imp 4259 7886
imp 4425 7887
= 5651 2803
imp 7889 89
all 7890
imp 7891 89
* 2803 17
+ 7893 1
= 7894 3137
imp 7895 89
all 7896
imp 7897 89
imp 108 7898
imp 7892 7899
all 7900
= 5664 112
imp 7902 89
all 7903
imp 7904 89
* 1258 17
+ 7906 1
= 7907 148
imp 7908 89
all 7909
imp 7910 89
imp 108 7911
imp 7905 7912
all 7913
all 7914
spec 157 625 1457
spec 7915 625 7916
spec 7901 6 7917
spec 7888 1 7918
mp 4421 7919 4459
mp 186 7920 1457
mp 7850 7882 7921
mp 7817 7844 7922
= 636 636
spec 7811 17 1457
mp 7924 7925 7570
intro 7926
mp 7813 7923 7927
mp 7691 7808 7928
mp 7646 7685 7929
= 636 633
= 7456 1
imp 7932 7660
spec 110 636 1457
spec 7933 633 7934
= 1 7437
refl 633
law 7937
subst 7936 633 259 1457 7938
subst 7932 259 633 7939 1457
mp 7931 7935 7940
mp 7642 7930 7941
mp 7636 7637 7942
intro 7943
imp 204 89
spec 623 1 1457
spec 622 5 7946
mp 7945 7947 1457
mp 186 7944 7948
intro 7949
dne 7950
intro 7951
intro 7952
intro 7953
gen 7954
gen 7955
gen 7956
gen 7957
gen 7958
gen 7959
mp 646 7630 7960
intro 7961
imp 1428 89
spec 210 1 1457
spec 209 5 7964
imp 352 344
spec 206 5 1457
spec 7966 1 7967
mp 200 7968 1457
mp 204 7965 7969
imp 1720 121
spec 110 5 1457
spec 7971 1 7972
subst 1428 1 5 1457 1784
mp 104 7973 7974
mp 108 1457 7975
intro 7976
mp 7963 7970 7977
intro 7978
gen 7979
gen 7980
mp 624 7962 7981
intro 7982
+ 5 250
= 7984 127
spec 6832 250 1457
* 5 492
+ 17 7987
= 7988 1
= 25 42
spec 15 5 1457
spec 7990 250 7991
subst 7989 251 127 7395 7992
mp 7985 7986 7993
intro 7994
mp 6834 1457 7995
intro 7996
gen 7997
mp 254 7390 7998
intro 7999
dne 8000
intro 8001
gen 8002
gen 8003
gen 8004
gen 8005
mp 621 7983 8006
intro 8007
= 7 127
imp 8009 89
all 8010
imp 8011 89
* 6 259
s 8013
* 8014 1
* 6678 17
s 8016
= 8015 8017
imp 8018 89
all 8019
imp 8020 89
imp 8012 8021
all 8022
imp 8023 89
all 8024
imp 204 432
imp 309 8026
all 8027
* 6 576
s 8029
* 8030 1
* 1383 17
s 8032
= 8031 8033
imp 8034 89
all 8035
imp 8036 89
imp 487 8037
all 8038
imp 8039 89
all 8040
imp 8041 89
imp 8028 8042
imp 424 8043
spec 506 17 1457
spec 8044 5 8045
mp 557 8046 1457
mp 564 8047 1457
+ 6683 112
= 5 8049
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
imp 7253 8054
imp 8055 89
imp 763 6375
imp 747 8057
all 8058
all 8059
imp 8060 89
imp 8056 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
s 7392
* 491 259
+ 8068 17
* 8067 8069
+ 259 8070
= 8071 526
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
imp 524 8076
imp 8077 89
* 6709 112
s 8079
* 6708 583
+ 8081 127
* 8080 8082
+ 583 8083
= 8084 585
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 582 8089
imp 8090 89
imp 592 8091
imp 575 8092
all 8093
all 8094
imp 8095 89
imp 8078 8096
imp 8097 89
s 382
* 244 127
+ 8100 5
* 8099 8101
+ 127 8102
spec 8064 8103 1457
= 25 491
imp 8105 89
all 8106
imp 8107 89
imp 121 5590
spec 175 5 1457
spec 8109 244 8110
= 128 491
imp 8112 89
all 8113
imp 8114 89
= 25 127
imp 8116 89
all 8117
imp 8118 89
imp 1770 121
imp 1747 8120
= 128 17
imp 8122 89
all 8123
imp 8124 89
imp 108 699
imp 8125 8126
all 8127
spec 125 5 1457
spec 8128 112 8129
spec 8121 244 8130
mp 8119 8131 1457
+ 1537 1
= 8133 491
imp 8134 89
all 8135
imp 8136 89
= 128 1537
imp 8138 89
all 8139
imp 8140 89
= 1762 1568
imp 8142 89
all 8143
imp 8144 89
+ 1568 1
= 8146 5
imp 8147 89
all 8148
imp 8149 89
imp 8150 1770
imp 8145 8151
= 6159 17
imp 8153 89
all 8154
imp 8155 89
imp 108 6163
imp 8156 8157
all 8158
spec 125 112 1457
spec 8159 1363 8160
spec 8152 244 8161
= 112 1363
imp 3968 1770
spec 110 112 1457
spec 8164 1363 8165
= 1 1537
spec 56 112 1457
refl 1363
law 8169
subst 8167 1363 112 8168 8170
mp 8163 8166 8171
mp 8141 8162 8172
= 128 127
imp 8174 89
all 8175
imp 8176 89
= 296 625
imp 8178 89
all 8179
imp 8180 89
= 8146 632
imp 8182 89
all 8183
imp 8184 89
imp 1770 8185
imp 8181 8186
= 296 627
imp 8188 89
all 8189
imp 8190 89
+ 4151 1
= 8192 1094
imp 8193 89
all 8194
imp 8195 89
imp 108 8196
imp 8191 8197
all 8198
= 8192 148
imp 8200 89
all 8201
imp 8202 89
imp 108 8203
imp 557 8204
all 8205
all 8206
spec 157 51 1457
spec 8207 168 8208
spec 8199 112 8209
spec 8187 112 8210
mp 2080 8211 2086
spec 92 112 1457
mp 8177 8212 8213
mp 8137 8173 8214
mp 8115 8132 8215
mp 8108 8111 8216
mp 524 1457 8217
* 1 8101
+ 8219 127
* 8220 245
+ 8221 5
= 8103 8222
spec 8073 8220 1457
s 534
* 8225 8069
+ 259 8226
* 1 8069
+ 8228 259
* 8229 492
+ 8230 17
= 8227 8231
s 7254
* 6677 576
+ 8234 5
* 8233 8235
+ 576 8236
* 1 8235
+ 8238 576
* 8239 6678
+ 8240 5
= 8237 8241
all 8242
s 7277
* 6708 17
+ 8245 5
* 8244 8246
+ 17 8247
* 1 8246
+ 8249 17
* 8250 6709
+ 8251 5
= 8248 8252
all 8253
all 8254
spec 519 244 1457
spec 8255 127 8256
spec 8243 5 8257
spec 8232 1 8258
mp 8223 8224 8259
intro 8260
mp 8075 8218 8261
intro 8262
mp 8078 1457 8263
= 7332 8083
imp 8265 89
all 8266
imp 8267 89
* 1628 1
= 8269 5
imp 8270 89
all 8271
imp 8272 89
+ 754 5
= 8274 1634
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
imp 1632 8279
imp 8280 89
imp 8273 8281
imp 1641 8282
+ 8234 112
* 8017 8284
= 169 5934
imp 8286 89
all 8287
imp 8288 89
+ 5939 17
= 787 8290
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 8289 8295
imp 8296 89
* 5934 1
= 8298 5
imp 8299 89
all 8300
imp 8301 89
+ 787 5
= 8303 8290
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
imp 8289 8308
imp 8309 89
imp 8302 8310
imp 8297 8311
all 8312
* 1905 1
= 8314 5
imp 8315 89
all 8316
imp 8317 89
+ 1249 5
= 8319 1911
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
imp 1909 8324
imp 8325 89
imp 8318 8326
imp 1918 8327
all 8328
all 8329
+ 1935 5
= 8331 526
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 524 8336
imp 8337 89
imp 538 8338
imp 1942 8339
all 8340
all 8341
all 8342
spec 552 576 1457
spec 8343 259 8344
spec 8330 5 8345
spec 8313 1 8346
spec 8283 8285 8347
mp 592 8348 1457
= 7332 8080
imp 8350 89
all 8351
imp 8352 89
* 853 583
s 8354
* 8355 127
s 8356
= 8269 8357
imp 8358 89
all 8359
imp 8360 89
* 8357 5
= 8269 8362
imp 8363 89
all 8364
imp 8365 89
imp 8361 8366
= 8298 17
imp 8368 89
all 8369
imp 8370 89
= 8298 69
imp 8372 89
all 8373
imp 8374 89
imp 8371 8375
all 8376
spec 329 8014 1457
spec 8377 8017 8378
spec 8367 8284 8379
= 7 576
imp 8381 89
all 8382
imp 8383 89
* 6 583
s 8385
* 8386 1
= 8387 8357
imp 8388 89
all 8389
imp 8390 89
imp 8384 8391
spec 8392 5 1457
mp 575 8393 1457
mp 8353 8380 8394
mp 8268 8349 8395
intro 8396
intro 8397
gen 8398
gen 8399
mp 8095 8264 8400
intro 8401
mp 8098 8104 8402
intro 8403
mp 8066 1457 8404
intro 8405
gen 8406
mp 8025 8048 8407
intro 8408
dne 8409
intro 8410
intro 8411
intro 8412
gen 8413
gen 8414
gen 8415
gen 8416
mp 616 8008 8417
intro 8418
mp 524 1457 1457
intro 8420
intro 8421
mp 532 1457 8422
intro 8423
dne 8424
mp 524 1457 8425
mp 530 1457 1457
intro 8427
intro 8428
mp 532 1457 8429
intro 8430
dne 8431
+ 576 17
= 8433 8049
imp 8434 89
all 8435
imp 8436 89
= 7254 17
imp 8438 89
all 8439
+ 583 112
+ 6714 127
= 8441 8442
imp 8443 89
all 8444
imp 8445 89
* 8 6678
+ 8447 112
= 8433 8448
spec 8444 8 1457
* 18 6709
+ 8451 127
= 1792 8452
* 5 6678
+ 8454 112
= 1 583
refl 576
law 8457
subst 8456 576 8455 1457 8458
* 17 6709
+ 8460 127
+ 8461 1
= 8462 8452
* 6709 5
= 1 8464
refl 7254
law 8466
subst 8465 7254 17 1457 8467
subst 1742 17 7254 8468 3418
+ 8461 8464
= 8470 1
* 127 259
* 1 8472
* 5 8472
+ 260 112
+ 8474 8475
+ 5 8476
+ 3088 8477
+ 8473 8478
+ 1 8479
= 1 8452
= 8452 1
+ 8474 260
+ 5 8483
+ 3088 8484
+ 8473 8485
+ 1 8486
+ 8487 112
* 17 3422
+ 8489 3969
+ 17 8490
+ 1001 8491
+ 3423 8492
+ 5 8493
+ 8494 127
= 8495 1
+ 8486 112
+ 1 8497
+ 8493 127
+ 5 8499
= 8500 8
= 8499 1
+ 8485 112
+ 8473 8503
+ 8492 127
+ 3423 8505
+ 3423 1
= 8506 8507
= 8505 1
+ 8484 112
+ 3088 8510
+ 8491 127
+ 1001 8512
+ 1001 1
= 8513 8514
= 8512 1
+ 8483 112
+ 5 8517
+ 8490 127
+ 17 8519
= 8520 25
+ 8490 1
+ 3969 1
+ 8489 8523
= 8522 8524
* 112 3459
+ 8526 5
+ 8527 1
+ 8526 8
= 8528 8529
all 8530
spec 23 8474 1457
spec 8531 260 8532
spec 8525 112 8533
refl 8518
law 8535
subst 8521 8517 8476 8534 8536
+ 8491 1
+ 17 8522
= 8538 8539
+ 112 8
= 159 8541
all 8542
spec 23 5 1457
spec 8543 8483 8544
spec 8540 112 8545
subst 8516 8518 8477 8537 8546
refl 8511
law 8548
subst 8515 8510 8477 8547 8549
+ 8492 1
+ 1001 8538
= 8551 8552
+ 3414 5
+ 8554 1
+ 3414 8
= 8555 8556
all 8557
spec 23 3088 1457
spec 8558 8484 8559
spec 8553 112 8560
subst 8509 8511 8478 8550 8561
refl 8504
law 8563
subst 8508 8503 8478 8562 8564
+ 8493 1
+ 3423 8551
= 8566 8567
* 17 3459
+ 8569 5
+ 8570 1
+ 8569 8
= 8571 8572
all 8573
spec 23 8473 1457
spec 8574 8485 8575
spec 8568 112 8576
subst 8502 8504 8479 8565 8577
refl 8498
law 8579
subst 8501 8497 8479 8578 8580
+ 8494 1
+ 5 8566
= 8582 8583
spec 23 1 1457
spec 22 8486 8585
spec 8584 112 8586
subst 8496 8498 8480 8581 8587
= 8452 7425
= 8451 1
+ 8472 259
+ 51 8591
* 13 8592
+ 5 17
+ 3422 576
+ 51 8595
* 8594 8596
= 8597 1
+ 8473 3088
+ 1 8599
+ 8600 8484
+ 3423 1001
+ 5 8602
+ 8603 8491
= 8604 1
+ 8599 8484
+ 1 8606
+ 8602 8491
+ 5 8608
= 8609 8
+ 8602 1
+ 3423 8514
= 8611 8612
spec 8574 3088 8575
spec 8613 8484 8614
refl 8607
law 8616
subst 8610 8606 8486 8615 8617
+ 8603 1
+ 5 8611
= 8619 8620
spec 22 8599 8585
spec 8621 8484 8622
subst 8605 8607 8487 8618 8623
* 1 8592
* 5 8592
+ 8625 8626
* 5 8596
* 17 8596
+ 8628 8629
= 8630 1
+ 8600 8626
+ 8603 8629
= 8633 8619
= 8629 1
* 5 8591
+ 901 8636
* 17 51
* 17 8595
+ 8638 8639
= 8640 1
+ 5 8636
+ 17 8639
= 8643 25
+ 3422 1
* 17 8645
+ 8489 70
= 8646 8647
* 112 8
+ 148 318
= 8649 8650
all 8651
spec 74 5 1457
spec 8652 8472 8653
spec 8648 259 8654
refl 8642
law 8656
subst 8644 8636 8483 8655 8657
+ 1 8639
= 8640 8659
spec 53 5 1457
refl 8637
law 8662
subst 8660 901 5 8661 8663
subst 8641 8642 8484 8658 8664
* 17 296
+ 8638 70
= 8666 8667
spec 8652 51 8653
spec 8668 8591 8669
subst 8635 8637 8484 8665 8670
refl 8632
law 8672
subst 8634 8626 8484 8671 8673
+ 1 8629
= 8630 8675
= 8628 1
* 1 8591
+ 52 8678
* 5 8595
+ 901 8680
= 8681 1
+ 1 8678
+ 5 8680
= 8684 8
* 5 8645
+ 3423 59
= 8686 8687
spec 74 1 1457
spec 73 8472 8689
spec 8688 259 8690
refl 8683
law 8692
subst 8685 8678 8599 8691 8693
+ 1 8680
= 8681 8695
spec 53 1 1457
refl 8679
law 8698
subst 8696 52 1 8697 8699
subst 8682 8683 8600 8694 8700
* 5 296
+ 901 59
= 8702 8703
spec 73 51 8689
spec 8704 8591 8705
subst 8677 8679 8600 8701 8706
refl 8627
law 8708
subst 8676 8625 8600 8707 8709
subst 8631 8632 8601 8674 8710
* 8594 1
+ 59 70
= 8712 8713
spec 80 1 1457
spec 79 5 8715
spec 8714 8592 8716
subst 8598 8627 8601 8711 8717
subst 8598 8601 8487 8624 8718
* 13 6678
* 8594 6709
= 8721 8712
= 6709 1
+ 8591 51
+ 8595 51
= 8725 1
+ 51 259
+ 8472 8727
+ 3422 296
+ 51 8645
= 8729 8730
+ 3459 8
+ 3459 1
+ 5 8733
= 8732 8734
all 8735
spec 34 8472 1457
spec 8736 51 8737
spec 8731 259 8738
+ 259 51
+ 8472 8740
+ 576 51
+ 3422 8742
= 8743 8645
+ 1 576
= 6159 8745
spec 15 259 1457
spec 8746 51 8747
refl 8741
law 8749
subst 8744 8740 8727 8748 8750
+ 8595 1
+ 3422 6159
= 8752 8753
+ 3459 5
+ 8755 1
= 8756 8732
all 8757
spec 23 8472 1457
spec 8758 259 8759
spec 8754 51 8760
subst 8726 8741 8728 8751 8761
subst 8726 8728 8592 8739 8762
s 8591
= 1 8725
+ 8591 0
s 8766
+ 8595 0
s 8768
= 8769 193
add0 8591
law 8771
refl 8767
law 8773
subst 8770 8766 8591 8772 8774
addS 8591 0
law 8776
subst 8726 8767 8764 8775 8777
refl 8724
law 8779
subst 8765 8724 8764 8778 8780
= 6709 193
= 6708 1
+ 51 127
* 8784 259
* 8727 576
= 8786 1
+ 259 8472
spec 8746 8472 8747
+ 1568 8472
+ 1597 3422
+ 1 3422
= 8791 8792
spec 56 259 1457
refl 8790
law 8795
subst 8793 1568 259 8794 8796
* 8727 1
+ 55 4767
= 8798 8799
+ 51 5
* 8801 1
+ 55 59
= 8802 8803
all 8804
spec 80 51 1457
spec 8805 127 8806
spec 8800 259 8807
subst 8787 8790 8788 8797 8808
subst 8787 8788 8591 8789 8809
= 6708 3164
= 627 1
+ 127 51
= 1762 7429
spec 15 127 1457
spec 8814 51 8815
= 1 8740
= 8740 1
+ 127 0
s 8819
+ 259 0
s 8821
= 8822 193
add0 127
law 8824
refl 8820
law 8826
subst 8823 8819 127 8825 8827
addS 127 0
law 8829
subst 8818 8820 625 8828 8830
refl 8813
law 8832
subst 8817 8813 625 8831 8833
subst 8812 8813 8784 8816 8834
refl 6677
law 8836
subst 8811 625 8784 8835 8837
subst 8783 8785 8591 8810 8838
refl 6678
law 8840
subst 8782 6677 8591 8839 8841
subst 8723 8764 8724 8781 8842
subst 8723 8724 8592 8763 8843
refl 8720
law 8845
subst 8722 6678 8592 8844 8846
= 8451 6714
spec 7990 1 7991
refl 8447
law 8850
subst 8848 8 13 8849 8851
subst 8590 8720 8593 8847 8852
subst 8590 8593 8487 8719 8853
refl 8448
law 8855
subst 8589 8447 8487 8854 8856
subst 8482 8488 8480 8588 8857
subst 8481 8448 8480 8858 8856
+ 8477 8600
+ 3969 127
+ 8489 8861
+ 17 8862
+ 8863 8603
= 8864 1
+ 3088 8476
+ 8473 8866
+ 1 8867
+ 5 8868
+ 1001 8862
+ 3423 8870
+ 5 8871
+ 17 8872
= 8873 1
+ 5 8867
+ 1 8875
+ 17 8871
+ 5 8877
= 8878 8
= 8877 1
+ 5 8866
+ 8473 8881
+ 17 8870
+ 3423 8883
= 8884 8507
+ 17 8514
+ 1001 25
= 8886 8887
+ 5 113
= 8541 8889
all 8890
spec 34 5 1457
spec 8891 3088 8892
spec 8888 8476 8893
refl 8882
law 8895
subst 8885 8881 8478 8894 8896
+ 17 8507
+ 3423 25
= 8898 8899
spec 8891 8473 8892
spec 8900 8866 8901
subst 8880 8882 8479 8897 8902
refl 8876
law 8904
subst 8879 8875 8479 8903 8905
spec 8891 1 8892
spec 32 8867 8907
subst 8874 8876 8480 8906 8908
+ 8476 8600
+ 5 8910
+ 8862 8603
+ 17 8912
= 8913 25
= 8912 1
+ 3088 8475
+ 8473 8916
+ 1 8917
+ 8474 8918
+ 1001 8861
+ 3423 8920
+ 5 8921
+ 8489 8922
= 8923 1
+ 8474 8917
+ 1 8925
+ 8489 8921
+ 5 8927
= 8928 8
= 8927 1
+ 8474 8916
+ 8473 8931
+ 8489 8920
+ 3423 8933
= 8934 8507
+ 8489 8514
+ 8489 1
+ 1001 8937
= 8936 8938
+ 8526 1
+ 5 8940
= 8529 8941
all 8942
spec 34 8474 1457
spec 8943 3088 8944
spec 8939 8475 8945
refl 8932
law 8947
subst 8935 8931 8866 8946 8948
+ 8489 8507
+ 3423 8937
= 8950 8951
spec 8943 8473 8944
spec 8952 8916 8953
subst 8930 8932 8867 8949 8954
refl 8926
law 8956
subst 8929 8925 8867 8955 8957
+ 8489 8
+ 5 8937
= 8959 8960
spec 8943 1 8944
spec 8961 8917 8962
subst 8924 8926 8868 8958 8963
+ 8475 8600
+ 8474 8965
+ 8861 8603
+ 8489 8967
= 8968 8937
= 8967 1
+ 3088 112
+ 8473 8971
+ 1 8972
+ 260 8973
+ 1001 127
+ 3423 8975
+ 5 8976
+ 3969 8977
= 8978 1
+ 260 8972
+ 1 8980
+ 3969 8976
+ 5 8982
= 8983 8
= 8982 1
+ 260 8971
+ 8473 8986
+ 3969 8975
+ 3423 8988
= 8989 8507
+ 3969 8514
+ 1001 8523
= 8991 8992
+ 5024 8
+ 5024 1
+ 5 8995
= 8994 8996
all 8997
spec 34 260 1457
spec 8998 3088 8999
spec 8993 112 9000
refl 8987
law 9002
subst 8990 8986 8916 9001 9003
+ 3969 8507
+ 3423 8523
= 9005 9006
spec 8998 8473 8999
spec 9007 8971 9008
subst 8985 8987 8917 9004 9009
refl 8981
law 9011
subst 8984 8980 8917 9010 9012
+ 3969 8
+ 5 8523
= 9014 9015
spec 8998 1 8999
spec 9016 8972 9017
subst 8979 8981 8918 9013 9018
+ 112 8600
+ 260 9020
+ 127 8603
+ 3969 9022
= 9023 8523
= 9022 1
+ 112 8599
+ 1 9026
+ 127 8602
+ 5 9028
= 9029 8
= 9028 1
+ 112 3088
+ 8473 9032
+ 127 1001
+ 3423 9034
= 9035 8507
= 128 7425
spec 15 112 1457
spec 9037 3088 9038
refl 9033
law 9040
subst 9036 9032 8971 9039 9041
+ 127 8507
+ 3423 128
= 9043 9044
+ 259 8
+ 5 1762
= 9046 9047
all 9048
spec 34 112 1457
spec 9049 8473 9050
spec 9045 3088 9051
subst 9031 9033 8972 9042 9052
refl 9027
law 9054
subst 9030 9026 8972 9053 9055
+ 127 8
+ 5 128
= 9057 9058
spec 9049 1 9050
spec 9059 8599 9060
subst 9025 9027 8973 9056 9061
refl 9021
law 9063
subst 9024 9020 8973 9062 9064
+ 8861 1
+ 3969 128
= 9066 9067
+ 5024 5
+ 9069 1
= 9070 8994
all 9071
spec 23 260 1457
spec 9072 112 9073
spec 9068 8600 9074
subst 8970 9021 8974 9065 9075
subst 8970 8974 8918 9019 9076
refl 8966
law 9078
subst 8969 8965 8918 9077 9079
+ 8862 1
+ 8489 9066
= 9081 9082
spec 8531 8475 8532
spec 9083 8600 9084
subst 8915 8966 8919 9080 9085
subst 8915 8919 8868 8964 9086
refl 8911
law 9088
subst 8914 8910 8868 9087 9089
+ 8863 1
+ 17 9081
= 9091 9092
spec 8543 8476 8544
spec 9093 8600 9094
subst 8865 8911 8869 9090 9095
subst 8865 8869 8480 8909 9096
+ 8477 7254
+ 8863 8464
= 9099 9091
= 8464 1
* 8592 1
* 8596 5
= 9103 1
* 8591 1
+ 55 9105
* 8595 5
+ 225 9107
= 9108 1
+ 1 9105
+ 5 9107
= 9111 8
= 9107 1
* 8472 1
+ 9114 4767
* 3422 5
+ 9116 4695
= 9117 1
+ 8473 4767
+ 3423 4695
= 9120 8507
= 3499 3164
spec 66 259 1457
spec 9122 1 9123
refl 9119
law 9125
subst 9121 4767 3088 9124 9126
+ 1 4695
= 9117 9128
= 9116 1
* 127 3088
* 259 1001
= 9132 1
* 3916 259
* 260 1
* 5 4767
= 9135 9136
spec 85 127 3432
spec 9137 259 9138
* 127 1
* 9140 259
* 259 5
* 9142 576
= 9143 3164
= 4767 3088
spec 66 127 1457
spec 9145 1 9146
refl 9141
law 9148
subst 9144 9140 3916 9147 9149
= 1 9143
* 9142 1
* 259 59
= 9152 9153
* 4695 1
* 576 59
= 9155 9156
all 9157
spec 86 127 1457
spec 9158 1 9159
spec 9154 259 9160
subst 9151 9141 9131 9161 9149
subst 9133 9141 9134 9150 9162
subst 9133 9134 8473 9139 9163
* 127 4767
* 259 4695
= 9166 4767
refl 9165
law 9168
subst 9167 4767 3088 9124 9169
* 3422 1
* 259 3499
= 9171 9172
spec 9158 259 9159
spec 9173 1 9174
subst 9130 9165 9131 9170 9175
subst 9130 9131 8473 9164 9176
refl 9115
law 9178
subst 9129 9114 8473 9177 9179
subst 9118 9119 8599 9127 9180
* 8595 1
+ 9171 3499
= 9182 9183
* 8755 1
* 3459 1
+ 9186 59
= 9185 9187
all 9188
spec 80 8472 1457
spec 9189 259 9190
spec 9184 1 9191
subst 9113 9115 8599 9181 9192
refl 9110
law 9194
subst 9112 9105 8599 9193 9195
+ 1 9107
= 9108 9197
spec 56 1 1457
refl 9106
law 9200
subst 9198 55 1 9199 9201
subst 9109 9110 8600 9196 9202
* 8596 1
+ 55 9182
= 9204 9205
spec 8805 8591 8806
spec 9206 1 9207
subst 9104 9106 8600 9203 9208
= 8464 64
subst 9210 6678 8592 8844 8467
subst 9101 9102 8600 9209 9211
refl 9098
law 9213
subst 9100 7254 8600 9212 9214
+ 1 8464
= 8470 9216
= 8461 1
= 8461 7425
= 8460 1
= 8460 70
refl 8454
law 9222
subst 9221 6678 8592 8844 9223
subst 9220 8626 8484 8671 9224
refl 8455
law 9226
subst 9219 8454 8484 9225 9227
subst 9218 8510 8477 8547 9228
+ 8455 7254
refl 9230
law 9231
subst 9217 8455 8477 9229 9232
subst 8471 9098 8860 9215 9233
subst 8471 8860 8480 9097 9234
subst 8471 8480 8448 8859 9235
subst 8463 7254 17 8469 9236
subst 8453 8455 576 8459 9237
mp 8449 8450 9238
intro 9239
mp 8446 1457 9240
intro 9241
gen 9242
mp 8440 1457 9243
intro 9244
dne 9245
mp 8437 1457 9246
intro 9247
gen 9248
mp 529 8432 9249
intro 9250
dne 9251
mp 543 8426 9252
intro 9253
intro 9254
intro 9255
gen 9256
gen 9257
gen 9258
gen 9259
gen 9260
mp 553 8419 9261
intro 9262
+ 983 17
* 730 9264
+ 112 9265
= 9266 1
* 5 112
* 1 9268
* 17 112
* 1 9270
* 112 112
* 17 9272
* 1 9273
+ 17 9270
+ 5 9275
+ 9274 9276
+ 9271 9277
+ 9269 9278
+ 64 9279
* 5 9264
+ 9281 112
* 9282 625
+ 9283 17
= 1 9284
= 9284 1
+ 9274 9275
+ 9271 9287
+ 9269 9288
+ 64 9289
+ 9290 5
* 5 5150
* 112 127
* 5 9293
* 127 127
* 112 9295
* 5 9296
+ 112 9293
+ 9297 9298
+ 9294 9299
+ 9292 9300
+ 3428 9301
+ 9302 17
= 9303 1
+ 9289 5
+ 64 9305
+ 9301 17
+ 3428 9307
+ 3428 1
= 9308 9309
= 9307 1
+ 9288 5
+ 9269 9312
+ 9300 17
+ 9292 9314
+ 9292 1
= 9315 9316
= 9314 1
+ 9287 5
+ 9271 9319
+ 9299 17
+ 9294 9321
+ 9294 1
= 9322 9323
= 9321 1
+ 9275 5
+ 9274 9326
+ 9298 17
+ 9297 9328
+ 9297 1
= 9329 9330
= 9328 1
+ 5 9270
+ 17 9333
+ 112 25
+ 17 113
= 9335 9336
all 9059
spec 34 17 1457
spec 9338 5 9339
spec 9337 9270 9340
+ 9270 5
+ 17 9342
+ 9293 17
+ 112 9344
= 9345 113
+ 9293 1
+ 1 9293
= 9347 9348
spec 15 9270 1457
spec 9349 5 9350
refl 9343
law 9352
subst 9346 9342 9333 9351 9353
+ 9298 1
+ 112 9347
= 9355 9356
+ 6231 1
= 9358 9057
all 9359
spec 23 17 1457
spec 9360 9270 9361
spec 9357 5 9362
subst 9332 9343 9334 9354 9363
subst 9332 9334 9276 9341 9364
refl 9327
law 9366
subst 9331 9326 9276 9365 9367
+ 9299 1
+ 9297 9355
= 9369 9370
* 259 259
* 127 9372
* 17 9373
+ 9374 5
+ 9375 1
+ 9374 8
= 9376 9377
all 9378
spec 23 9274 1457
spec 9379 9275 9380
spec 9371 5 9381
subst 9325 9327 9277 9368 9382
refl 9320
law 9384
subst 9324 9319 9277 9383 9385
+ 9300 1
+ 9294 9369
= 9387 9388
* 17 8472
+ 9390 5
+ 9391 1
+ 9390 8
= 9392 9393
all 9394
spec 23 9271 1457
spec 9395 9287 9396
spec 9389 5 9397
subst 9318 9320 9278 9386 9398
refl 9313
law 9400
subst 9317 9312 9278 9399 9401
+ 9301 1
+ 9292 9387
= 9403 9404
* 17 861
+ 9406 5
+ 9407 1
+ 9406 8
= 9408 9409
all 9410
spec 23 9269 1457
spec 9411 9288 9412
spec 9405 5 9413
subst 9311 9313 9279 9402 9414
refl 9306
law 9416
subst 9310 9305 9279 9415 9417
+ 9302 1
+ 3428 9403
= 9419 9420
+ 9342 1
+ 9270 8
= 9422 9423
all 9424
spec 23 64 1457
spec 9425 9289 9426
spec 9421 5 9427
subst 9304 9306 9280 9418 9428
= 9284 42
= 9283 1
+ 9271 17
+ 64 9432
+ 51 112
* 9433 9434
+ 9294 112
+ 3428 9436
* 9437 8784
= 9438 1
+ 64 9269
+ 9440 9288
+ 3428 9292
+ 9442 1
+ 3428 9316
= 9443 9444
spec 9425 9269 9426
spec 9445 9288 9446
* 64 9434
* 9432 9434
+ 9448 9449
* 3428 8784
* 9436 8784
+ 9451 9452
= 9453 1
+ 9440 9449
+ 9442 9452
= 9456 9443
= 9452 1
+ 9271 9274
+ 9459 9275
+ 9294 9297
+ 9461 1
+ 9294 9330
= 9462 9463
spec 9395 9274 9396
spec 9464 9275 9465
* 9271 9434
* 17 9434
+ 9467 9468
* 9294 8784
* 112 8784
+ 9470 9471
= 9472 1
+ 9459 9468
+ 9461 9471
= 9475 9462
= 9471 1
+ 8638 9270
+ 4922 9293
= 9479 9348
spec 53 17 1457
refl 9478
law 9482
subst 9480 8638 17 9481 9483
* 112 296
+ 4922 318
= 9485 9486
* 127 8
+ 2706 9140
= 9488 9489
all 9490
spec 74 17 1457
spec 9491 51 9492
spec 9487 112 9493
subst 9477 9478 9275 9484 9494
refl 9474
law 9496
subst 9476 9468 9275 9495 9497
+ 1 9471
= 9472 9499
= 9470 1
* 9271 51
* 9271 112
+ 9502 9503
* 9294 51
* 9294 127
+ 9505 9506
= 9507 1
+ 9271 9503
+ 9294 9506
= 9510 9323
= 9506 1
* 9270 112
* 1 9513
* 9293 127
* 5 9515
= 9516 59
* 9293 1
* 112 9140
= 9518 9519
* 2706 1
* 127 59
= 9521 9522
all 9523
spec 86 17 1457
spec 9524 112 9525
spec 9520 112 9526
refl 9514
law 9528
subst 9517 9513 9273 9527 9529
* 9294 1
* 5 9518
= 9531 9532
spec 85 9270 3432
spec 9533 112 9534
subst 9512 9514 9274 9530 9535
refl 9509
law 9537
subst 9511 9503 9274 9536 9538
+ 1 9506
= 9507 9540
spec 53 9271 1457
refl 9504
law 9543
subst 9541 9502 9271 9542 9544
subst 9508 9509 9459 9539 9545
* 9294 296
+ 9505 9531
= 9547 9548
* 9390 8
* 9390 5
* 9390 1
+ 9551 9552
= 9550 9553
all 9554
spec 74 9271 1457
spec 9555 51 9556
spec 9549 112 9557
subst 9501 9504 9459 9546 9558
refl 9469
law 9560
subst 9500 9467 9459 9559 9561
subst 9473 9474 9460 9498 9562
* 9436 1
+ 9531 318
= 9564 9565
* 9391 1
+ 9552 59
= 9567 9568
all 9569
spec 80 9271 1457
spec 9570 17 9571
spec 9566 9434 9572
subst 9458 9469 9460 9563 9573
subst 9458 9460 9288 9466 9574
refl 9455
law 9576
subst 9457 9449 9288 9575 9577
+ 1 9452
= 9453 9579
= 9451 1
* 64 51
* 64 112
+ 9582 9583
* 3428 51
* 3428 127
+ 9585 9586
= 9587 1
+ 64 9583
+ 3428 9586
= 9590 9309
spec 3431 112 3433
refl 9589
law 9593
subst 9591 9583 9269 9592 9594
+ 1 9586
= 9587 9596
spec 53 64 1457
refl 9584
law 9599
subst 9597 9582 64 9598 9600
subst 9588 9589 9440 9595 9601
* 3428 296
+ 9585 3429
= 9603 9604
* 9270 8
* 9270 5
* 9270 1
+ 9607 9608
= 9606 9609
all 9610
spec 74 64 1457
spec 9611 51 9612
spec 9605 112 9613
subst 9581 9584 9440 9602 9614
refl 9450
law 9616
subst 9580 9448 9440 9615 9617
subst 9454 9455 9441 9578 9618
* 9437 1
+ 3429 9564
= 9620 9621
* 9342 1
+ 9608 59
= 9623 9624
all 9625
spec 80 64 1457
spec 9626 9432 9627
spec 9622 9434 9628
subst 9439 9450 9441 9619 9629
subst 9439 9441 9290 9447 9630
* 9433 363
* 9437 625
= 9633 9620
= 625 1
spec 9037 51 9038
= 1 8813
= 8813 1
= 8820 193
add0 112
law 9640
refl 1800
law 9642
subst 9639 1799 112 9641 9643
addS 112 0
law 9645
subst 9638 1800 363 9644 9646
refl 1786
law 9648
subst 9637 1786 363 9647 9649
subst 9635 1786 9434 9636 9650
refl 9632
law 9652
subst 9634 363 9434 9651 9653
* 1 625
= 9283 9655
= 9282 1
+ 64 9271
+ 9658 17
+ 3428 9294
+ 9660 1
+ 3428 9323
= 9661 9662
spec 9425 9271 9426
spec 9663 17 9664
= 9282 1792
= 9281 1
* 1 9333
* 5 25
+ 3428 59
= 9669 9670
spec 73 5 8689
spec 9671 9270 9672
= 9281 59
= 9264 1
= 9264 42
= 9140 3916
spec 66 112 1457
spec 9677 17 9678
refl 509
law 9680
subst 9676 413 9270 9679 9681
subst 9675 9342 9333 9351 9682
refl 512
law 9684
subst 9674 509 9333 9683 9685
subst 9667 9668 9658 9673 9686
refl 513
law 9688
subst 9666 512 9658 9687 9689
subst 9657 9659 9433 9665 9690
refl 514
law 9692
subst 9656 513 9433 9691 9693
subst 9431 9632 9435 9654 9694
subst 9431 9435 9290 9631 9695
refl 515
law 9697
subst 9430 514 9290 9696 9698
subst 9286 9291 9280 9429 9699
subst 9285 515 9280 9700 9698
+ 9274 9333
+ 9271 9702
+ 9269 9703
+ 64 9704
+ 17 9705
+ 17 9293
+ 9297 9707
+ 9294 9708
+ 9292 9709
+ 3428 9710
+ 112 9711
= 9712 1
+ 17 9704
+ 64 9714
+ 112 9710
+ 3428 9716
= 9717 9309
= 9716 1
+ 17 9703
+ 9269 9720
+ 112 9709
+ 9292 9722
= 9723 9316
= 9722 1
+ 17 9702
+ 9271 9726
+ 112 9708
+ 9294 9728
= 9729 9323
= 9728 1
+ 9274 9334
+ 112 9707
+ 9297 9733
= 9734 9330
refl 9732
law 9736
subst 9735 9334 9276 9341 9737
+ 112 9330
+ 9297 113
= 9739 9740
spec 9338 9274 9339
spec 9741 9333 9742
subst 9731 9732 9277 9738 9743
refl 9727
law 9745
subst 9730 9726 9277 9744 9746
+ 112 9323
+ 9294 113
= 9748 9749
spec 9338 9271 9339
spec 9750 9702 9751
subst 9725 9727 9278 9747 9752
refl 9721
law 9754
subst 9724 9720 9278 9753 9755
+ 112 9316
+ 9292 113
= 9757 9758
spec 9338 9269 9339
spec 9759 9703 9760
subst 9719 9721 9279 9756 9761
refl 9715
law 9763
subst 9718 9714 9279 9762 9764
+ 112 9309
+ 3428 113
= 9766 9767
spec 9338 64 9339
spec 9768 9704 9769
subst 9713 9715 9280 9765 9770
= 9266 113
= 9265 1
+ 1 1121
+ 51 9774
* 9775 9333
* 5 127
+ 5 9777
+ 51 9778
* 9779 9707
= 9780 1
+ 9269 9459
+ 64 9782
+ 9333 9783
+ 9292 9461
+ 3428 9785
+ 9707 9786
= 9787 1
+ 9274 9270
+ 9271 9789
+ 9269 9790
+ 64 9791
+ 5 9792
+ 9297 9293
+ 9294 9794
+ 9292 9795
+ 3428 9796
+ 17 9797
= 9798 1
+ 5 9791
+ 64 9800
+ 17 9796
+ 3428 9802
= 9803 9309
= 9802 1
+ 5 9790
+ 9269 9806
+ 17 9795
+ 9292 9808
= 9809 9316
= 9808 1
+ 5 9789
+ 9271 9812
+ 17 9794
+ 9294 9814
= 9815 9323
+ 17 9330
+ 9297 25
= 9817 9818
spec 8891 9274 8892
spec 9819 9270 9820
refl 9813
law 9822
subst 9816 9812 9702 9821 9823
+ 17 9323
+ 9294 25
= 9825 9826
spec 8891 9271 8892
spec 9827 9789 9828
subst 9811 9813 9703 9824 9829
refl 9807
law 9831
subst 9810 9806 9703 9830 9832
+ 17 9316
+ 9292 25
= 9834 9835
spec 8891 9269 8892
spec 9836 9790 9837
subst 9805 9807 9704 9833 9838
refl 9801
law 9840
subst 9804 9800 9704 9839 9841
+ 17 9309
+ 3428 25
= 9843 9844
spec 8891 64 8892
spec 9845 9791 9846
subst 9799 9801 9705 9842 9847
+ 9270 9783
+ 5 9849
+ 9293 9786
+ 17 9851
= 9852 25
= 9851 1
+ 9270 9782
+ 64 9855
+ 9293 9785
+ 3428 9857
= 9858 9309
= 9857 1
+ 9270 9459
+ 9269 9861
+ 9293 9461
+ 9292 9863
= 9864 9316
= 9863 1
+ 9270 9274
+ 9271 9867
+ 9293 9297
+ 9294 9869
= 9870 9323
spec 9349 9274 9350
refl 9868
law 9873
subst 9871 9867 9789 9872 9874
+ 9293 9323
+ 9294 9347
= 9876 9877
+ 8472 8
+ 8472 1
+ 5 9880
= 9879 9881
all 9882
spec 34 9270 1457
spec 9883 9271 9884
spec 9878 9274 9885
subst 9866 9868 9790 9875 9886
refl 9862
law 9888
subst 9865 9861 9790 9887 9889
+ 9293 9316
+ 9292 9347
= 9891 9892
spec 9883 9269 9884
spec 9893 9459 9894
subst 9860 9862 9791 9890 9895
refl 9856
law 9897
subst 9859 9855 9791 9896 9898
+ 9293 9309
+ 3428 9347
= 9900 9901
spec 9883 64 9884
spec 9902 9782 9903
subst 9854 9856 9792 9899 9904
refl 9850
law 9906
subst 9853 9849 9792 9905 9907
+ 9707 1
+ 17 9347
= 9909 9910
spec 8543 9270 8544
spec 9911 9783 9912
subst 9788 9850 9793 9908 9913
subst 9788 9793 9705 9848 9914
* 51 9333
* 9774 9333
+ 9916 9917
* 51 9707
* 9778 9707
+ 9919 9920
= 9921 1
+ 9333 9917
+ 9707 9920
= 9924 9909
= 9920 1
+ 9269 9274
+ 9658 9927
+ 9292 9297
+ 9660 9929
= 9930 1
+ 9271 9927
+ 64 9932
+ 9294 9929
+ 3428 9934
= 9935 9309
+ 9294 9316
+ 9292 9323
= 9937 9938
+ 9390 1
+ 5 9940
= 9393 9941
all 9942
spec 34 9271 1457
spec 9943 9269 9944
spec 9939 9274 9945
refl 9933
law 9947
subst 9936 9932 9782 9946 9948
spec 9663 9927 9664
subst 9931 9933 9783 9949 9950
* 1121 9333
+ 9668 9952
* 5 9707
* 9777 9707
+ 9954 9955
= 9956 1
+ 9658 9952
+ 9660 9955
= 9959 9661
= 9955 1
* 1121 5
* 1121 9270
+ 9962 9963
* 9777 17
* 9777 9293
+ 9965 9966
= 9967 1
+ 9269 9963
+ 9292 9966
= 9970 9316
= 9966 1
* 112 9270
* 1 9973
* 127 9293
* 5 9975
= 9976 59
= 9975 1
* 413 112
* 983 127
= 9980 3916
refl 9979
law 9982
subst 9981 413 9270 9679 9983
= 1 9980
* 983 1
* 127 318
= 9986 9987
all 9154
spec 86 112 1457
spec 9989 17 9990
spec 9988 112 9991
subst 9985 9979 9973 9992 9983
subst 9978 9979 9513 9984 9993
subst 9978 9513 9273 9527 9994
refl 9974
law 9996
subst 9977 9973 9273 9995 9997
* 9777 1
* 5 9140
= 9999 10000
spec 85 112 3432
spec 10001 9270 10002
subst 9972 9974 9274 9998 10003
refl 9969
law 10005
subst 9971 9963 9274 10004 10006
+ 1 9966
= 9967 10008
= 9965 1
* 1 148
* 5 146
= 10012 59
spec 9677 5 9678
refl 10011
law 10015
subst 10013 148 9268 10014 10016
spec 10001 5 10002
subst 10010 10011 9269 10017 10018
refl 9964
law 10020
subst 10009 9962 9269 10019 10021
subst 9968 9969 9927 10007 10022
* 9777 25
+ 9965 9999
= 10024 10025
* 17 259
* 10027 8
* 10027 5
* 10027 1
+ 10029 10030
= 10028 10031
all 10032
spec 74 1121 1457
spec 10033 5 10034
spec 10026 9270 10035
subst 9961 9964 9927 10023 10036
refl 9958
law 10038
subst 9960 9952 9927 10037 10039
+ 1 9955
= 9956 10041
refl 9953
law 10043
subst 10042 9668 9658 9673 10044
subst 9957 9958 9928 10040 10045
* 9778 1
+ 59 9999
= 10047 10048
spec 79 1121 8715
spec 10049 9333 10050
subst 9926 9953 9928 10046 10051
subst 9926 9928 9783 9951 10052
refl 9923
law 10054
subst 9925 9917 9783 10053 10055
+ 1 9920
= 9921 10057
= 9919 1
* 51 9270
+ 225 10060
* 51 9293
+ 4151 10062
= 10063 1
+ 5 10060
+ 17 10062
= 10066 25
spec 56 9270 1457
refl 10065
law 10069
subst 10067 10060 9270 10068 10070
+ 1 10062
= 10063 10072
spec 56 5 1457
refl 10061
law 10075
subst 10073 225 5 10074 10076
subst 10064 10065 9333 10071 10077
* 51 25
+ 4151 55
= 10079 10080
* 51 8
+ 225 55
= 10082 10083
all 10084
spec 74 51 1457
spec 10085 5 10086
spec 10081 9270 10087
subst 10059 10061 9333 10078 10088
refl 9918
law 10090
subst 10058 9916 9333 10089 10091
subst 9922 9923 9784 10056 10092
* 9779 1
+ 55 10047
= 10094 10095
spec 8805 9774 8806
spec 10096 9333 10097
subst 9781 9918 9784 10093 10098
subst 9781 9784 9705 9915 10099
* 9775 509
* 9779 9264
= 10102 10094
refl 10101
law 10104
subst 10103 509 9333 9683 10105
* 1 9264
= 9265 10107
= 730 1
+ 9774 51
+ 9778 51
= 10111 1
+ 51 1121
+ 1 10113
+ 5 296
+ 51 8
= 10115 10116
spec 34 1 1457
spec 33 51 10118
spec 10117 1121 10119
+ 1121 51
+ 1 10121
+ 9777 51
+ 5 10123
= 10124 8
+ 9777 1
+ 1 9777
= 10126 10127
spec 15 1121 1457
spec 10128 51 10129
refl 10122
law 10131
subst 10125 10121 10113 10130 10132
+ 9778 1
+ 5 10126
= 10134 10135
spec 22 1121 8585
spec 10136 51 10137
subst 10112 10122 10114 10133 10138
subst 10112 10114 9775 10120 10139
s 9774
= 1 10111
+ 9774 0
s 10143
+ 9778 0
s 10145
= 10146 193
add0 9774
law 10148
refl 10144
law 10150
subst 10147 10143 9774 10149 10151
addS 9774 0
law 10153
subst 10112 10144 10141 10152 10154
refl 10110
law 10156
subst 10142 10110 10141 10155 10157
= 730 193
= 632 1
* 9434 1
* 8784 5
= 10162 1
+ 55 318
+ 225 2706
= 10165 1
+ 1 318
+ 5 2706
= 10168 8
spec 9677 1 9678
refl 10167
law 10171
subst 10169 318 1121 10170 10172
+ 1 2706
= 10165 10174
refl 10164
law 10176
subst 10175 55 1 9199 10177
subst 10166 10167 9774 10173 10178
* 8784 1
+ 55 9140
= 10180 10181
spec 8805 112 8806
spec 10182 1 10183
subst 10163 10164 9774 10179 10184
= 632 64
refl 368
law 10187
subst 10186 363 9434 9651 10188
subst 10160 10161 9774 10185 10189
refl 508
law 10191
subst 10159 368 9774 10190 10192
subst 10109 10141 10110 10158 10193
subst 10109 10110 9775 10140 10194
refl 510
law 10196
subst 10108 508 9775 10195 10197
subst 9773 10101 9776 10106 10198
subst 9773 9776 9705 10100 10199
refl 511
law 10201
subst 9772 510 9705 10200 10202
subst 9267 9706 9280 9771 10203
subst 9267 9280 515 9701 10204
gen 10205
gen 10206
gen 10207
gen 10208
mp 520 9263 10209
intro 10210
imp 487 8021
all 10212
imp 10213 89
all 10214
imp 10215 89
imp 204 10216
all 10217
spec 10217 1 1457
spec 92 1 1457
mp 92 10219 10220
intro 10221
imp 367 8021
all 10223
imp 10224 89
all 10225
imp 10226 89
imp 443 10227
imp 10217 10228
all 10229
= 7 0
imp 10231 89
all 10232
imp 10233 89
imp 10234 498
all 10235
imp 10236 89
all 10237
imp 10238 89
imp 97 10239
ind 10217
* 6 112
s 10242
* 10243 1
* 245 0
s 10245
= 10244 10246
imp 10247 89
all 10248
imp 10249 89
imp 10234 10250
all 10251
spec 10237 0 1457
spec 181 1 1457
imp 97 186
imp 243 10255
= 729 17
imp 10257 89
all 10258
imp 10259 89
imp 108 4259
imp 10260 10261
all 10262
spec 125 193 1457
spec 10263 0 10264
spec 10256 1 10265
mp 10234 10266 1457
spec 97 1 1457
mp 97 10267 10268
mp 180 10254 10269
intro 10270
dne 10271
intro 10272
gen 10273
mp 10252 10253 10274
intro 10275
intro 10276
mp 10240 10241 10277
spec 7213 5 7214
mp 102 10279 7216
mp 443 10280 1457
mp 204 1457 10281
= 7 625
imp 10283 89
all 10284
imp 10285 89
* 6709 17
s 10287
= 8031 10288
imp 10289 89
all 10290
imp 10291 89
imp 10286 10292
all 10293
imp 10294 89
all 10295
imp 10296 89
* 448 5
= 10298 8233
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
all 10303
= 113 112
imp 10305 89
all 10306
imp 10307 89
* 578 5
= 10309 8244
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
all 10314
imp 10315 89
imp 8012 10316
imp 8177 10317
imp 6707 10318
imp 4690 10319
imp 6313 6753
imp 309 10321
all 10322
* 749 5
s 8269
= 10324 10325
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
imp 443 10332
imp 6834 10333
imp 10323 10334
imp 4694 10335
all 10336
= 296 583
imp 10338 89
all 10339
imp 10340 89
= 59 754
imp 10342 89
all 10343
imp 10344 89
imp 428 10345
imp 309 10346
all 10347
* 782 5
* 6008 1
s 10350
= 10349 10351
imp 10352 89
all 10353
imp 10354 89
imp 10355 89
all 10356
imp 10357 89
imp 443 10358
imp 439 10359
imp 10348 10360
imp 10341 10361
all 10362
all 10363
spec 464 112 1457
spec 10364 17 10365
spec 10337 17 10366
spec 10320 5 10367
mp 424 10368 1457
mp 435 10369 1457
spec 92 17 1457
mp 10308 10370 10371
mp 804 10372 1457
= 7 627
imp 10374 89
all 10375
imp 10376 89
* 8355 17
s 10378
= 8387 10379
imp 10380 89
all 10381
imp 10382 89
imp 10377 10383
all 10384
imp 10385 89
all 10386
imp 10387 89
= 7 853
imp 10389 89
all 10390
imp 10391 89
* 6963 1
* 6994 17
s 10394
= 10393 10395
imp 10396 89
all 10397
imp 10398 89
imp 10392 10399
all 10400
imp 10401 89
all 10402
imp 10403 89
* 127 10379
+ 10405 17
* 8355 10406
s 10407
= 8387 10408
imp 10409 89
all 10410
imp 10411 89
imp 10377 10412
all 10413
* 17 8233
+ 10415 1
spec 10402 10416 1457
* 782 1
= 10418 5
imp 10419 89
all 10420
imp 10421 89
s 8464
* 8080 10423
* 112 10423
+ 10425 5
* 6709 10426
s 10427
= 1 10408
* 8355 1
s 10430
* 127 10431
+ 10432 1
* 8355 10433
s 10434
* 8357 10431
= 10435 10436
* 6994 1
s 10438
* 5 10439
+ 10440 1
* 6994 10441
s 10442
* 6994 5
s 10444
* 10445 10439
= 10443 10446
all 10447
spec 475 6709 1457
spec 10448 112 10449
spec 10437 5 10450
refl 10428
law 10452
subst 10429 10428 10424 10451 10453
imp 3410 89
* 8357 10379
= 8387 10456
imp 10457 89
all 10458
imp 10459 89
* 6994 259
s 10461
= 10418 10462
imp 10463 89
all 10464
imp 10465 89
* 10462 5
= 10418 10467
imp 10468 89
all 10469
imp 10470 89
imp 10466 10471
= 8314 17
imp 10473 89
all 10474
imp 10475 89
= 8314 69
imp 10477 89
all 10478
imp 10479 89
imp 10476 10480
all 10481
* 193 576
s 10483
spec 329 10484 1457
spec 10482 8080 10485
spec 10472 10423 10486
= 7 259
imp 10488 89
all 10489
imp 10490 89
= 10393 10462
imp 10492 89
all 10493
imp 10494 89
imp 8384 10495
spec 10496 1 1457
spec 209 127 7964
spec 332 1 1457
spec 331 127 10499
mp 10377 10500 1457
mp 6155 10498 10501
mp 10455 10502 1457
mp 10491 10497 10503
mp 8391 10487 10504
mp 10460 1457 10505
intro 10506
* 6994 112
s 10508
* 10462 10509
= 10393 10510
imp 10511 89
all 10512
imp 10513 89
subst 1428 1 127 1457 1784
* 853 754
s 10516
* 10517 1
= 10518 5
imp 10519 89
all 10520
imp 10521 89
* 10423 8080
= 1 10456
* 8357 1
* 1 8357
= 10525 10526
spec 66 8080 1457
spec 10527 10423 10528
refl 10424
law 10530
subst 10524 10424 10523 10529 10531
* 5978 1
= 10533 10379
imp 10534 89
all 10535
imp 10536 89
= 10518 10509
imp 10538 89
all 10539
imp 10540 89
* 10509 5
= 10518 10542
imp 10543 89
all 10544
imp 10545 89
imp 10541 10546
* 2803 787
s 10548
* 10549 1
= 10550 17
imp 10551 89
all 10552
imp 10553 89
= 10550 69
imp 10555 89
all 10556
imp 10557 89
imp 10554 10558
all 10559
spec 329 5949 1457
spec 10560 10423 10561
spec 10547 8080 10562
* 5949 17
= 10564 10423
spec 10535 17 1457
mp 10565 10566 1457
intro 10567
mp 10537 10563 10568
subst 10522 10523 10424 10532 10569
subst 10514 127 1 10515 10570
mp 10460 1457 10571
intro 10572
mp 10455 10507 10573
intro 10574
dne 10575
subst 10422 10424 10428 10454 10576
intro 10577
gen 10578
mp 10414 10417 10579
intro 10580
mp 10404 1457 10581
intro 10582
gen 10583
mp 10301 1457 10584
intro 10585
dne 10586
mp 10388 1457 10587
intro 10588
gen 10589
mp 10304 10373 10590
intro 10591
dne 10592
mp 10297 1457 10593
intro 10594
gen 10595
mp 10215 10282 10596
intro 10597
dne 10598
intro 10599
intro 10600
gen 10601
mp 10230 10278 10602
mp 10218 10222 10603
intro 10604
intro 10605
gen 10606
gen 10607
mp 507 10211 10608
intro 10609
s 148
* 17 10611
+ 10612 5
* 112 10613
s 10614
= 10615 1
* 17 17
* 5 10617
* 1 10618
+ 3447 3428
+ 10619 10620
+ 51 10621
s 413
* 10623 10611
= 1 10624
= 10624 1
+ 51 3428
+ 51 3447
* 10627 10628
+ 51 9270
+ 51 9268
* 10630 10631
= 10632 1
+ 10619 3428
+ 10628 10634
* 5 9273
+ 10636 9270
+ 10631 10637
= 10638 1
+ 3447 10634
+ 51 10640
+ 9268 10637
+ 51 10642
= 10643 296
+ 10636 1
+ 9268 10645
+ 9268 1
+ 10636 10647
= 10646 10648
+ 5150 8
+ 5150 1
+ 5 10651
= 10650 10652
all 10653
spec 34 3447 1457
spec 10654 10619 10655
spec 10649 3428 10656
refl 10641
law 10658
subst 10644 10640 10621 10657 10659
+ 10631 1
+ 51 10647
= 10661 10662
+ 8801 1
= 10664 10116
all 10665
spec 23 51 1457
spec 10666 3447 10667
spec 10663 10634 10668
subst 10639 10641 10622 10660 10669
* 51 10628
* 3428 10628
+ 10671 10672
* 51 10631
* 9270 10631
+ 10674 10675
= 10676 1
+ 10628 10672
+ 10631 10675
= 10679 10661
= 10675 1
+ 3428 10619
+ 9270 1
+ 1 9270
= 10683 10684
spec 15 3428 1457
spec 10685 10619 10686
* 3428 3447
+ 9585 10688
* 9270 51
* 9270 9268
+ 10690 10691
= 10692 1
+ 3428 10688
+ 9270 10691
= 10695 10683
= 10691 1
* 1 10617
* 5 10698
* 5 9272
* 17 10700
= 10701 1
* 64 10617
spec 3431 10617 3433
* 59 10617
* 69 9272
* 1 9272
= 10706 10707
refl 10705
law 10709
subst 10708 59 64 3450 10710
= 1 10706
spec 84 10617 3476
subst 10712 10705 10699 10713 10710
subst 10702 10705 10703 10711 10714
subst 10702 10703 10619 10704 10715
* 17 3447
* 5 10717
* 112 9268
* 17 10719
= 10720 70
= 10719 1
* 3447 17
* 9268 1
* 5 318
= 10724 10725
spec 85 17 3432
spec 10726 17 10727
* 70 17
* 148 112
= 10730 1121
= 318 1121
spec 66 17 1457
spec 10732 1 10733
refl 10729
law 10735
subst 10731 70 3447 10734 10736
= 1 10730
spec 9524 1 9525
spec 3473 17 10739
subst 10738 10729 10717 10740 10736
subst 10722 10729 10723 10737 10741
subst 10722 10723 10698 10728 10742
refl 10718
law 10744
subst 10721 10717 10698 10743 10745
* 17 318
= 9608 10747
spec 3474 17 3475
spec 10748 3447 10749
subst 10697 10718 10699 10746 10750
subst 10697 10699 10619 10716 10751
refl 10694
law 10753
subst 10696 10688 10619 10752 10754
+ 1 10691
= 10692 10756
spec 53 3428 1457
refl 10689
law 10759
subst 10757 9585 3428 10758 10760
subst 10693 10694 10682 10755 10761
* 9270 296
+ 10690 9608
= 10763 10764
* 9293 8
* 9293 5
+ 10767 9518
= 10766 10768
all 10769
spec 74 3428 1457
spec 10770 51 10771
spec 10765 3447 10772
subst 10681 10689 10682 10762 10773
subst 10681 10682 10634 10687 10774
refl 10678
law 10776
subst 10680 10672 10634 10775 10777
+ 1 10675
= 10676 10779
= 10674 1
* 51 3447
+ 4907 10782
* 51 9268
+ 4907 10784
= 10785 1
+ 51 10782
+ 51 10784
= 10788 296
spec 56 3447 1457
refl 10787
law 10791
subst 10789 10782 3447 10790 10792
+ 1 10784
= 10785 10794
refl 10783
law 10796
subst 10795 4907 51 3041 10797
subst 10786 10787 10628 10793 10798
* 51 296
+ 4907 55
= 10800 10801
spec 10085 51 10086
spec 10802 3447 10803
subst 10781 10783 10628 10799 10804
refl 10673
law 10806
subst 10780 10671 10628 10805 10807
subst 10677 10678 10635 10778 10808
* 10630 1
+ 55 9608
= 10810 10811
spec 8805 3428 8806
spec 10812 10628 10813
subst 10633 10673 10635 10809 10814
subst 10633 10635 10622 10670 10815
* 10627 466
* 10630 10611
= 10818 10810
= 10611 1
+ 3447 51
+ 1 9268
= 10647 10822
spec 15 3447 1457
spec 10823 51 10824
s 3447
+ 9268 51
= 1 10827
= 10827 1
+ 3447 0
s 10830
+ 9268 0
s 10832
= 10833 193
add0 3447
law 10835
refl 10831
law 10837
subst 10834 10830 3447 10836 10838
addS 3447 0
law 10840
subst 10829 10831 10826 10839 10841
refl 10821
law 10843
subst 10828 10821 10826 10842 10844
= 10611 193
refl 466
law 10847
subst 10846 70 3447 10734 10848
subst 10820 10826 10821 10845 10849
subst 10820 10821 10628 10825 10850
refl 10817
law 10852
subst 10819 466 10628 10851 10853
* 1 10611
= 10624 10855
= 10623 1
+ 3428 51
spec 10685 51 10686
s 3428
+ 9270 51
= 1 10861
= 10861 1
+ 3428 0
s 10864
+ 9270 0
s 10866
= 10867 193
add0 3428
law 10869
refl 10865
law 10871
subst 10868 10864 3428 10870 10872
addS 3428 0
law 10874
subst 10863 10865 10860 10873 10875
refl 10858
law 10877
subst 10862 10858 10860 10876 10878
= 10623 193
spec 10732 5 10733
refl 471
law 10882
subst 10880 69 3428 10881 10883
subst 10857 10860 10858 10879 10884
subst 10857 10858 10627 10859 10885
refl 472
law 10887
subst 10856 471 10627 10886 10888
subst 10626 10817 10629 10854 10889
subst 10626 10629 10622 10816 10890
subst 10625 472 10622 10891 10888
+ 10621 51
+ 9268 9270
+ 10636 10894
+ 10895 51
= 10896 1
+ 51 10620
+ 10619 10898
+ 10636 296
+ 51 10645
= 10900 10901
* 17 9296
+ 10903 8
+ 10903 1
+ 5 10905
= 10904 10906
all 10907
spec 34 10619 1457
spec 10908 51 10909
spec 10902 10620 10910
+ 10620 51
+ 10619 10912
+ 10894 51
+ 10636 10914
= 10915 10645
= 10914 1
+ 3447 10627
+ 9268 296
= 10919 10662
spec 10654 51 10655
spec 10920 3428 10921
+ 3447 10858
+ 9268 10861
= 10924 10647
refl 10923
law 10926
subst 10925 10858 10627 10859 10927
+ 10894 1
+ 9268 10683
= 10929 10930
+ 5150 5
+ 10932 1
= 10933 10650
all 10934
spec 23 3447 1457
spec 10935 3428 10936
spec 10931 51 10937
subst 10917 10923 10918 10928 10938
subst 10917 10918 10898 10922 10939
refl 10913
law 10941
subst 10916 10912 10898 10940 10942
+ 10895 1
+ 10636 10929
= 10944 10945
+ 10903 5
+ 10947 1
= 10948 10904
all 10949
spec 23 10619 1457
spec 10950 10620 10951
spec 10946 51 10952
subst 10897 10913 10899 10943 10953
subst 10897 10899 10622 10911 10954
s 10621
= 1 10896
+ 10621 0
s 10958
+ 10895 0
s 10960
= 10961 193
add0 10621
law 10963
refl 10959
law 10965
subst 10962 10958 10621 10964 10966
addS 10621 0
law 10968
subst 10897 10959 10956 10967 10969
refl 10893
law 10971
subst 10957 10893 10956 10970 10972
= 10615 193
= 10614 1
* 1 3428
+ 10976 5
+ 1 10977
* 17 10978
* 5 9270
+ 10980 17
+ 5 10981
* 112 10982
= 10983 1
* 17 10977
+ 70 10985
* 112 10981
+ 148 10987
= 10988 1
+ 3447 10985
+ 9268 10987
= 10991 10647
= 10987 1
* 17 10976
+ 10994 69
* 112 10980
+ 10996 413
= 10997 1
+ 10619 69
+ 10636 413
= 11000 10645
refl 10999
law 11002
subst 11001 69 3428 10881 11003
+ 1 413
= 10997 11005
= 10996 1
* 17 3428
* 1 11008
* 5 9973
= 11010 59
= 9973 1
* 3428 17
spec 10748 17 10749
* 69 17
= 9979 1121
refl 11015
law 11017
subst 11016 69 3428 10881 11018
= 1 9979
* 413 1
* 112 70
= 11021 11022
spec 9524 5 9525
spec 11023 17 11024
subst 11020 11015 11008 11025 11018
subst 11012 11015 11013 11019 11026
subst 11012 11013 10618 11014 11027
refl 11009
law 11029
subst 11011 11008 10618 11028 11030
* 3447 3428
spec 10726 3428 10727
* 70 3428
* 148 9270
= 11035 9271
refl 11034
law 11037
subst 11036 70 3447 10734 11038
= 1 11035
spec 3473 3428 10739
subst 11040 11034 10994 11041 11038
subst 11007 11034 11032 11039 11042
subst 11007 11032 11009 11033 11043
subst 11007 11009 10619 11031 11044
refl 10995
law 11046
subst 11006 10994 10619 11045 11047
subst 10998 10999 10634 11004 11048
+ 10980 1
* 112 11050
+ 10996 318
= 11051 11052
spec 9491 10976 9492
spec 11053 5 11054
subst 10993 10995 10634 11049 11055
refl 10990
law 11057
subst 10992 10985 10634 11056 11058
+ 1 10987
= 10988 11060
refl 10986
law 11062
subst 11061 70 3447 10734 11063
subst 10989 10990 10640 11059 11064
spec 9491 1 9492
spec 8651 10977 11066
subst 10984 10986 10640 11065 11067
subst 10984 10640 10621 10657 11068
= 10614 318
= 10613 1
+ 10977 1
+ 10981 5
= 11073 1
+ 10976 13
+ 10980 8
+ 5 11050
= 11076 11077
* 17 9293
+ 11079 8
+ 11079 1
+ 5 11081
= 11080 11082
all 11083
spec 34 10976 1457
spec 11084 1 11085
spec 11078 5 11086
+ 10976 8
+ 10980 18
= 11089 11050
refl 11088
law 11091
subst 11090 8 13 8849 11092
+ 10981 1
+ 10980 25
= 11094 11095
+ 11079 5
+ 11097 1
= 11098 11080
all 11099
spec 23 10976 1457
spec 11100 5 11101
spec 11096 1 11102
subst 11074 11088 11075 11093 11103
subst 11074 11075 10978 11087 11104
= 10613 13
= 10612 1
* 5 10628
* 17 10631
= 11109 1
+ 5 10976
spec 7990 10976 7991
* 5 3447
+ 901 11113
* 17 9268
+ 8638 11115
= 11116 1
+ 5 11113
+ 17 11115
= 11119 25
= 11115 1
* 64 17
spec 3431 17 3433
* 59 17
* 69 112
= 11125 1121
refl 11124
law 11127
subst 11126 59 64 3450 11128
= 1 11125
spec 84 17 3476
subst 11130 11124 11113 11131 11128
subst 11121 11124 11122 11129 11132
subst 11121 11122 10976 11123 11133
refl 11118
law 11135
subst 11120 11113 10976 11134 11136
+ 1 11115
= 11116 11138
refl 11114
law 11140
subst 11139 901 5 8661 11141
subst 11117 11118 11111 11137 11142
spec 8668 3447 8669
subst 11110 11114 11111 11143 11144
subst 11110 11111 10977 11112 11145
= 10612 70
refl 467
law 11148
subst 11147 466 10628 10851 11149
subst 11107 11108 10977 11146 11150
refl 468
law 11152
subst 11106 467 10977 11151 11153
subst 11071 11072 10978 11105 11154
refl 469
law 11156
subst 11070 468 10978 11155 11157
subst 10975 10979 10621 11069 11158
refl 470
law 11160
subst 10974 469 10621 11159 11161
subst 10616 10956 10893 10973 11162
subst 10616 10893 10622 10955 11163
subst 10616 10622 472 10892 11164
gen 11165
gen 11166
gen 11167
mp 476 10610 11168
intro 11169
* 1383 5
* 5949 1
s 11172
= 11171 11173
imp 11174 89
all 11175
imp 11176 89
imp 11177 89
all 11178
imp 11179 89
= 58 259
imp 11181 89
all 11182
spec 6706 193 1457
spec 300 1 1457
mp 300 11184 11185
= 113 127
imp 11187 89
all 11188
imp 11189 89
imp 699 186
imp 6589 11191
spec 10263 17 10264
spec 11192 112 11193
+ 193 5
= 11195 17
spec 485 5 1457
+ 6 17
= 11198 1
+ 51 13
+ 168 5
= 1 11201
= 11201 1
+ 1788 5
= 11204 1
+ 51 18
= 11206 296
refl 10116
law 11208
subst 11207 8 13 8849 11209
+ 1788 1
+ 51 25
= 11211 11212
spec 10666 5 10667
spec 11213 1 11214
subst 11205 10116 11200 11210 11215
= 11201 13
= 168 1
spec 7990 51 7991
= 1 1791
= 1791 1
+ 5 0
s 11222
= 1798 193
add0 5
law 11225
refl 11223
law 11227
subst 11224 11222 5 11226 11228
addS 5 0
law 11230
subst 11221 11223 6 11229 11231
refl 1722
law 11233
subst 11220 1722 6 11232 11234
subst 11218 1722 8801 11219 11235
refl 7
law 11237
subst 11217 6 8801 11236 11238
subst 11203 10664 11200 11216 11239
subst 11202 7 11200 11240 11238
+ 296 5
spec 10666 1 10667
spec 10665 5 11243
= 11198 42
= 6 1
spec 15 1 1457
spec 14 51 11247
= 1 1722
+ 1 0
s 11250
= 11223 193
add0 1
law 11253
refl 11251
law 11255
subst 11252 11250 1 11254 11256
addS 1 0
law 11258
subst 1723 11251 193 11257 11259
refl 1721
law 11261
subst 11249 1721 193 11260 11262
subst 11246 1721 296 11248 11263
refl 11195
law 11265
subst 11245 193 296 11264 11266
subst 11199 11242 11200 11244 11267
subst 11199 11200 7 11241 11268
subst 11199 7 17 1457 11269
mp 11196 11197 11270
intro 11271
mp 487 11194 11272
mp 11190 11273 1457
mp 8012 11186 11274
* 1728 5
s 10533
= 11276 11277
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
all 11282
imp 11283 89
* 1383 1
* 1382 1382
* 1382 11286
s 11287
= 11285 11288
imp 11289 89
all 11290
= 296 1382
imp 11292 89
all 11293
imp 11294 89
spec 411 444 1457
= 296 632
imp 11297 89
all 11298
imp 11299 89
imp 309 11300
imp 8181 11301
spec 316 168 1457
spec 11302 259 11303
mp 2080 11304 2086
mp 4694 11305 1457
mp 11295 11296 11306
* 2009 5
s 10518
= 11308 11309
imp 11310 89
all 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
* 625 17
* 625 1727
* 11317 11318
+ 11319 5
* 1728 11320
= 11321 11277
imp 11322 89
all 11323
imp 11324 89
* 363 1382
* 920 11326
+ 11327 1
spec 11314 11328 1457
* 1383 11328
* 5949 11327
s 11331
= 11330 11332
spec 11323 11327 1457
= 11321 1
* 1383 11327
+ 11336 11285
* 1728 11319
+ 11338 11276
= 11339 1
+ 11336 11288
* 1727 1727
* 1727 11342
s 11343
+ 11338 11344
= 11345 1
* 577 11327
s 11347
+ 11336 11348
* 1627 11319
s 11350
+ 11338 11351
= 11352 1
+ 1383 577
* 11354 11327
s 11355
+ 1728 1627
* 11357 11319
s 11358
* 1 11319
s 11360
= 11359 11361
= 1 5978
= 5978 1
+ 363 168
* 11365 576
s 11366
+ 625 363
* 11368 583
s 11369
= 11370 1
+ 1382 577
s 11372
= 1 11357
+ 1728 1
+ 1727 1
s 11376
= 11375 11377
spec 11 1382 1457
spec 11378 577 11379
refl 11354
law 11381
subst 11374 11354 11373 11380 11382
= 11370 193
* 11368 1
+ 635 368
= 11385 11386
+ 627 5
* 11388 1
+ 7440 59
= 11389 11390
all 11391
spec 80 363 1457
spec 11392 168 11393
spec 11387 576 11394
refl 11367
law 11396
subst 11384 11366 11372 11395 11397
subst 11371 11373 11354 11383 11398
s 3198
= 5978 11400
+ 363 17
s 11402
= 1 11368
addS 363 17
law 11405
refl 11365
law 11407
subst 11404 11365 11403 11406 11408
= 627 193
+ 625 112
= 1 11411
refl 11402
law 11413
subst 11412 11402 127 1457 11414
refl 625
law 11416
subst 11410 127 11402 11415 11417
subst 8812 11403 11365 11409 11418
refl 5949
law 11420
subst 11401 625 11365 11419 11421
subst 11364 11367 11354 11399 11422
subst 11363 5949 11354 11423 11421
refl 11356
law 11425
subst 11362 11354 5949 11424 11426
+ 11336 11347
s 11428
+ 11338 11350
s 11430
= 11431 193
= 1 11358
* 11357 1
* 1728 1
* 1627 1
+ 11435 11436
= 11434 11437
+ 2009 5
* 11439 1
* 2009 1
+ 11441 59
= 11440 11442
all 11443
spec 80 1383 1457
spec 11444 577 11445
spec 11438 11327 11446
refl 11355
law 11448
subst 11433 11355 11428 11447 11449
refl 11429
law 11451
subst 11432 11428 11355 11450 11452
addS 11336 11347
law 11454
subst 11353 11429 11356 11453 11455
subst 11353 11356 11332 11427 11456
+ 11338 193
= 11345 11458
= 1 11350
= 11350 1
* 168 920
* 576 11326
* 11462 11463
* 583 11318
* 1 11465
= 11466 11343
* 363 11317
= 1 11468
= 11468 1
* 168 5
* 363 11471
* 363 17
* 625 11473
= 11474 635
refl 11472
law 11476
subst 11475 11471 576 1457 11477
+ 10980 9268
+ 3428 11479
+ 5 11480
= 1 11474
= 11474 1
+ 5 3428
* 9434 11484
* 8784 9275
= 11486 1
+ 11484 11479
+ 9275 1
+ 17 10683
= 11489 11490
spec 8543 3428 8544
spec 11491 11479 11492
* 51 11484
* 112 11484
+ 11494 11495
* 51 9275
* 127 9275
+ 11497 11498
= 11499 1
+ 11484 11495
+ 9275 11498
= 11502 11489
= 11498 1
+ 9268 10980
+ 1 5150
= 10651 11506
spec 15 9268 1457
spec 11507 10980 11508
* 112 3428
+ 148 11510
* 127 9270
+ 146 11512
= 11513 1
+ 9268 11510
+ 5150 11512
= 11516 10651
= 11512 1
* 5 413
* 17 983
= 11520 70
refl 11519
law 11522
subst 11521 413 9270 9679 11523
* 9268 17
* 5150 1
* 17 9140
= 11526 11527
spec 3474 112 3475
spec 11528 17 11529
* 148 17
* 146 112
= 11532 1121
refl 11531
law 11534
subst 11533 148 9268 10014 11535
= 1 11532
* 146 1
* 127 70
= 11538 11539
spec 9989 5 9990
spec 11540 17 11541
subst 11537 11531 11510 11542 11535
subst 11518 11531 11525 11536 11543
subst 11518 11525 11519 11530 11544
subst 11518 11519 10980 11524 11545
refl 11515
law 11547
subst 11517 11510 10980 11546 11548
+ 1 11512
= 11513 11550
refl 11511
law 11552
subst 11551 148 9268 10014 11553
subst 11514 11515 11505 11549 11554
* 127 25
+ 146 9140
= 11556 11557
* 259 8
+ 9142 4767
= 11559 11560
all 11561
spec 74 112 1457
spec 11562 5 11563
spec 11558 3428 11564
subst 11504 11511 11505 11555 11565
subst 11504 11505 11479 11509 11566
refl 11501
law 11568
subst 11503 11495 11479 11567 11569
+ 1 11498
= 11499 11571
= 11497 1
* 51 3428
+ 225 11574
+ 4151 10060
= 11576 1
+ 5 11574
+ 17 10060
= 11579 25
spec 56 3428 1457
refl 11578
law 11582
subst 11580 11574 3428 11581 11583
+ 1 10060
= 11576 11585
refl 11575
law 11587
subst 11586 225 5 10074 11588
subst 11577 11578 11484 11584 11589
spec 10081 3428 10087
subst 11573 11575 11484 11590 11591
refl 11496
law 11593
subst 11572 11494 11484 11592 11594
subst 11500 11501 11488 11570 11595
spec 10182 11484 10183
subst 11487 11496 11488 11596 11597
subst 11487 11488 11481 11493 11598
* 9434 11471
* 8784 11473
= 11601 10180
= 11473 1
* 1788 5
* 9434 17
= 11605 1
+ 225 69
+ 4151 413
= 11608 1
+ 5 69
+ 17 413
= 11611 25
refl 11610
law 11613
subst 11612 69 3428 10881 11614
= 11608 11005
refl 11607
law 11617
subst 11616 225 5 10074 11618
subst 11609 11610 11484 11615 11619
= 10161 10164
spec 8805 17 8806
spec 11621 5 11622
subst 11606 11607 11484 11620 11623
= 11473 3447
refl 11471
law 11626
subst 11625 168 1788 1813 11627
subst 11603 11604 11484 11624 11628
refl 11600
law 11630
subst 11602 11471 11484 11629 11631
* 1 11473
= 11474 11633
subst 11634 363 9434 9651 11477
subst 11483 11600 11485 11632 11635
subst 11483 11485 11481 11599 11636
subst 11482 11472 11481 11637 11477
+ 5 9268
* 1788 11639
+ 17 5150
* 9434 11641
= 11642 1
+ 3428 10980
+ 11639 11644
+ 9270 11079
+ 11641 11646
= 11647 1
+ 9268 11644
+ 5 11649
+ 5150 11646
+ 17 11651
= 11652 25
= 11651 1
+ 3428 11505
+ 5150 11079
+ 9270 11656
= 11657 10683
refl 11655
law 11659
subst 11658 11505 11479 11509 11660
+ 5150 10683
+ 9270 10651
= 11662 11663
+ 861 8
+ 861 1
+ 5 11666
= 11665 11667
all 11668
spec 34 9268 1457
spec 11669 3428 11670
spec 11664 10980 11671
subst 11654 11655 11480 11661 11672
refl 11650
law 11674
subst 11653 11649 11480 11673 11675
+ 11641 1
+ 17 10651
= 11677 11678
spec 8543 9268 8544
spec 11679 11644 11680
subst 11648 11650 11481 11676 11681
* 51 11639
* 17 11639
+ 11683 11684
* 51 11641
* 112 11641
+ 11686 11687
= 11688 1
+ 11639 11684
+ 11641 11687
= 11691 11677
= 11687 1
+ 69 11115
* 112 5150
+ 413 11695
= 11696 1
+ 3428 11115
+ 9270 11695
= 11699 10683
= 11695 1
* 3428 112
spec 10748 112 10749
* 413 127
= 11704 3916
refl 11125
law 11706
subst 11705 69 3428 10881 11707
= 1 11704
spec 11023 112 11024
subst 11709 11125 11115 11710 11707
subst 11701 11125 11702 11708 11711
subst 11701 11702 10980 11703 11712
refl 11698
law 11714
subst 11700 11115 10980 11713 11715
+ 1 11695
= 11696 11717
refl 11694
law 11719
subst 11718 69 3428 10881 11720
subst 11697 11698 11644 11716 11721
* 112 25
+ 413 318
= 11723 11724
spec 9491 5 9492
spec 11725 9268 11726
subst 11693 11694 11644 11722 11727
refl 11690
law 11729
subst 11692 11684 11644 11728 11730
+ 1 11687
= 11688 11732
= 11686 1
+ 225 10784
* 51 5150
+ 4151 11736
= 11737 1
+ 5 10784
+ 17 11736
= 11740 25
spec 56 9268 1457
refl 11739
law 11743
subst 11741 10784 9268 11742 11744
+ 1 11736
= 11737 11746
refl 11735
law 11748
subst 11747 225 5 10074 11749
subst 11738 11739 11639 11745 11750
spec 10081 9268 10087
subst 11734 11735 11639 11751 11752
refl 11685
law 11754
subst 11733 11683 11639 11753 11755
subst 11689 11690 11645 11731 11756
spec 11621 11639 11622
subst 11643 11685 11645 11757 11758
subst 11643 11645 11481 11682 11759
* 1788 920
* 9434 11317
= 11762 10161
= 11317 1
* 9434 5
* 8784 17
= 11766 1
+ 225 148
+ 4151 146
= 11769 1
+ 5 148
+ 17 146
= 11772 25
refl 11771
law 11774
subst 11773 148 9268 10014 11775
+ 1 146
= 11769 11777
refl 11768
law 11779
subst 11778 225 5 10074 11780
subst 11770 11771 11639 11776 11781
spec 10182 5 10183
subst 11767 11768 11639 11782 11783
= 11317 3447
refl 920
law 11786
subst 11785 363 9434 9651 11787
subst 11764 11765 11639 11784 11788
refl 11761
law 11790
subst 11763 920 11639 11789 11791
* 1 11317
= 11468 11793
refl 11462
law 11795
subst 11794 168 1788 1813 11796
subst 11470 11761 11640 11792 11797
subst 11470 11640 11481 11760 11798
subst 11470 11481 11472 11638 11799
subst 11470 11472 1382 11478 11800
subst 11469 11462 1382 11801 11796
* 1727 1
= 11803 11343
= 1 11465
= 11465 1
* 576 363
* 11807 1382
* 583 625
* 11809 1727
* 1 1727
= 11810 11811
spec 3439 363 3440
refl 11808
law 11814
subst 11812 11807 1382 11813 11815
= 1 11810
* 11809 1
* 583 635
= 11818 11819
spec 3516 363 3517
spec 11820 1382 11821
subst 11817 11808 11463 11822 11815
subst 11806 11808 11286 11816 11823
refl 11463
law 11825
subst 11805 11463 11286 11824 11826
refl 11287
law 11828
subst 11804 11286 11463 11827 11829
subst 11467 1382 11462 11802 11830
* 11317 1
* 1627 11832
* 11468 3438
= 11833 11834
* 5933 59
* 754 1
* 632 11837
= 11836 11838
all 11839
* 4065 59
* 1094 70
= 11841 11842
all 11843
all 11844
spec 419 168 1457
spec 11845 576 11846
spec 11840 920 11847
spec 11835 11326 11848
subst 11461 11464 11287 11831 11849
refl 11347
law 11851
subst 11460 11347 11287 11850 11852
refl 11341
law 11854
subst 11459 11287 11347 11853 11855
subst 11346 11349 11332 11457 11856
+ 11338 1
= 11339 11858
refl 11337
law 11860
subst 11859 11285 11288 1457 11861
subst 11340 11341 11332 11857 11862
+ 11319 1
* 1728 11864
+ 11338 11435
= 11865 11866
* 2009 8
+ 11308 11441
= 11868 11869
all 11870
spec 74 1383 1457
spec 11871 11327 11872
spec 11867 1 11873
subst 11335 11337 11332 11863 11874
mp 11333 11334 11875
intro 11876
mp 11325 11329 11877
intro 11878
mp 11316 1457 11879
intro 11880
gen 11881
mp 11291 11307 11882
intro 11883
dne 11884
mp 11284 1457 11885
intro 11886
gen 11887
mp 11183 11275 11888
intro 11889
dne 11890
mp 11180 1457 11891
intro 11892
gen 11893
mp 442 1457 11894
intro 11895
dne 11896
intro 11897
intro 11898
intro 11899
intro 11900
gen 11901
gen 11902
gen 11903
gen 11904
mp 465 11170 11905
intro 11906
* 983 69
= 11908 1
* 112 83
* 112 69
* 127 11911
= 11912 1
* 112 3430
* 146 148
= 1 11915
spec 11540 70 11541
refl 415
law 11918
subst 11916 415 11914 11917 11919
= 11912 9140
= 11911 1
* 17 148
= 1 11923
= 11923 1
= 11923 70
refl 3430
law 11927
subst 11926 70 3447 10734 11928
subst 11925 11113 10976 11134 11929
subst 11924 3430 10976 11930 11928
* 17 64
= 11510 1
* 1 69
= 11519 59
refl 11934
law 11936
subst 11935 69 3428 10881 11937
* 3447 5
spec 10726 5 10727
* 70 5
= 11531 3447
refl 11941
law 11943
subst 11942 70 3447 10734 11944
= 1 11531
spec 3473 5 10739
subst 11946 11941 11932 11947 11944
subst 11933 11941 11939 11945 11948
subst 11933 11939 11934 11940 11949
subst 11933 11934 10976 11938 11950
= 11911 318
refl 83
law 11953
subst 11952 59 64 3450 11954
subst 11922 11932 10976 11951 11955
subst 11922 10976 3430 11931 11956
refl 11910
law 11958
subst 11921 83 3430 11957 11959
subst 11913 11914 415 11920 11960
spec 9988 59 9991
subst 11909 11910 415 11961 11962
gen 11963
gen 11964
gen 11965
gen 11966
mp 420 11907 11967
intro 11968
spec 402 1 1457
mp 309 11970 1457
* 168 1
* 17 10617
s 11973
= 11972 11974
imp 11975 89
all 11976
imp 11977 89
s 59
* 6 11979
= 11980 406
spec 11976 11979 1457
s 64
* 193 11983
* 1 1
* 1 11985
s 11986
= 11984 11987
subst 1500 5 193 1457 3022
* 6 5
s 11990
* 5603 11991
= 11992 1
+ 11985 11986
+ 11985 11994
+ 11985 11995
+ 1 11996
+ 1 11997
+ 1 11998
+ 51 11999
+ 51 12000
* 193 193
* 193 12002
s 12003
* 6 6
* 6 12005
s 12006
= 1 12007
= 12007 1
+ 12000 51
+ 404 405
+ 404 12011
+ 404 12012
+ 5 12013
+ 5 12014
+ 5 12015
+ 51 12016
+ 12017 51
= 12018 1
+ 11999 51
+ 51 12020
+ 12016 51
+ 51 12022
= 12023 296
= 12022 1
+ 51 11998
+ 1 12026
spec 10117 11998 10119
+ 11998 51
+ 1 12029
+ 12015 51
+ 5 12031
= 12032 8
= 12031 1
+ 51 11997
+ 1 12035
spec 10117 11997 10119
+ 11997 51
+ 1 12038
+ 12014 51
+ 5 12040
= 12041 8
= 12040 1
+ 51 11996
+ 1 12044
spec 10117 11996 10119
+ 11996 51
+ 1 12047
+ 12013 51
+ 5 12049
= 12050 8
= 12049 1
+ 51 11995
+ 11985 12053
+ 404 296
+ 404 1
+ 51 12056
= 12055 12057
+ 10617 8
+ 10617 1
+ 5 12060
= 12059 12061
all 12062
spec 34 11985 1457
spec 12063 51 12064
spec 12058 11995 12065
+ 11995 51
+ 11985 12067
+ 12012 51
+ 404 12069
= 12070 12056
= 12069 1
+ 51 11994
+ 11985 12073
spec 12058 11994 12065
+ 11994 51
+ 11985 12076
+ 12011 51
+ 404 12078
= 12079 12056
= 12078 1
+ 51 11986
+ 11985 12082
spec 12058 11986 12065
+ 11986 51
+ 11985 12085
+ 405 51
+ 404 12087
= 12088 12056
+ 405 1
+ 1 405
= 12090 12091
spec 15 11986 1457
spec 12092 51 12093
refl 12086
law 12095
subst 12089 12085 12082 12094 12096
+ 12011 1
+ 404 12090
= 12098 12099
+ 10617 5
+ 12101 1
= 12102 12059
all 12103
spec 23 11985 1457
spec 12104 11986 12105
spec 12100 51 12106
subst 12081 12086 12083 12097 12107
subst 12081 12083 12073 12084 12108
refl 12077
law 12110
subst 12080 12076 12073 12109 12111
+ 12012 1
+ 404 12098
= 12113 12114
spec 12104 11994 12105
spec 12115 51 12116
subst 12072 12077 12074 12112 12117
subst 12072 12074 12053 12075 12118
refl 12068
law 12120
subst 12071 12067 12053 12119 12121
+ 12013 1
+ 404 12113
= 12123 12124
spec 12104 11995 12105
spec 12125 51 12126
subst 12052 12068 12054 12122 12127
subst 12052 12054 12044 12066 12128
refl 12048
law 12130
subst 12051 12047 12044 12129 12131
+ 12014 1
+ 5 12123
= 12133 12134
spec 22 11996 8585
spec 12135 51 12136
subst 12043 12048 12045 12132 12137
subst 12043 12045 12035 12046 12138
refl 12039
law 12140
subst 12042 12038 12035 12139 12141
+ 12015 1
+ 5 12133
= 12143 12144
spec 22 11997 8585
spec 12145 51 12146
subst 12034 12039 12036 12142 12147
subst 12034 12036 12026 12037 12148
refl 12030
law 12150
subst 12033 12029 12026 12149 12151
+ 12016 1
+ 5 12143
= 12153 12154
spec 22 11998 8585
spec 12155 51 12156
subst 12025 12030 12027 12152 12157
subst 12025 12027 12000 12028 12158
refl 12021
law 12160
subst 12024 12020 12000 12159 12161
+ 12017 1
+ 51 12153
= 12163 12164
spec 10666 11999 10667
spec 12165 51 12166
subst 12019 12021 12001 12162 12167
s 12000
= 1 12018
+ 12000 0
s 12171
+ 12017 0
s 12173
= 12174 193
add0 12000
law 12176
refl 12172
law 12178
subst 12175 12171 12000 12177 12179
addS 12000 0
law 12181
subst 12019 12172 12169 12180 12182
refl 12010
law 12184
subst 12170 12010 12169 12183 12185
= 12007 193
= 12006 1
+ 1 11985
+ 1 12189
+ 51 12190
* 296 12191
+ 5 404
+ 5 12193
+ 51 12194
* 8801 12195
= 12196 1
+ 1 11995
+ 12191 12198
+ 5 12012
+ 12195 12200
= 12201 1
+ 12190 12198
+ 51 12203
+ 12194 12200
+ 51 12205
= 12206 296
= 12205 1
+ 12189 12198
+ 1 12209
+ 12193 12200
+ 5 12211
= 12212 8
= 12211 1
+ 11985 12198
+ 1 12215
+ 404 12200
+ 5 12217
= 12218 8
+ 404 8
+ 5 12056
= 12220 12221
spec 12063 1 12064
spec 12222 11995 12223
refl 12216
law 12225
subst 12219 12215 11997 12224 12226
+ 12193 1
= 12228 12221
spec 22 11985 8585
spec 12229 12198 12230
subst 12214 12216 11998 12227 12231
refl 12210
law 12233
subst 12213 12209 11998 12232 12234
+ 12194 1
+ 5 12228
= 12236 12237
spec 22 12189 8585
spec 12238 12198 12239
subst 12208 12210 11999 12235 12240
refl 12204
law 12242
subst 12207 12203 11999 12241 12243
+ 12195 1
+ 51 12236
= 12245 12246
spec 10666 12190 10667
spec 12247 12198 12248
subst 12202 12204 12000 12244 12249
* 51 12191
* 1 12191
+ 12251 12252
* 51 12195
* 5 12195
+ 12254 12255
= 12256 1
+ 12191 12252
+ 12195 12255
= 12259 12245
= 12255 1
* 1 12190
+ 52 12262
* 5 12194
+ 901 12264
= 12265 1
+ 1 12262
+ 5 12264
= 12268 8
= 12264 1
* 1 12189
+ 11985 12271
* 5 12193
+ 404 12273
= 12274 12056
* 5 8
+ 404 59
= 12276 12277
spec 73 1 8689
spec 12278 11985 12279
refl 12272
law 12281
subst 12275 12271 11994 12280 12282
spec 12278 12189 12279
subst 12270 12272 11995 12283 12284
refl 12267
law 12286
subst 12269 12262 11995 12285 12287
+ 1 12264
= 12265 12289
refl 12263
law 12291
subst 12290 52 1 8697 12292
subst 12266 12267 12198 12288 12293
spec 8704 12190 8705
subst 12261 12263 12198 12294 12295
refl 12258
law 12297
subst 12260 12252 12198 12296 12298
+ 1 12255
= 12256 12300
= 12254 1
* 51 12190
+ 4907 12303
* 51 12194
+ 4907 12305
= 12306 1
+ 51 12303
+ 51 12305
= 12309 296
= 12305 1
* 51 12189
+ 55 12312
* 51 12193
+ 225 12314
= 12315 1
+ 1 12312
+ 5 12314
= 12318 8
= 12314 1
* 51 11985
+ 55 12321
* 51 404
+ 225 12323
= 12324 1
+ 1 12321
+ 5 12323
= 12327 8
spec 56 11985 1457
refl 12326
law 12330
subst 12328 12321 11985 12329 12331
+ 1 12323
= 12324 12333
refl 12322
law 12335
subst 12334 55 1 9199 12336
subst 12325 12326 12189 12332 12337
spec 10085 1 10086
spec 10084 11985 12339
subst 12320 12322 12189 12338 12340
refl 12317
law 12342
subst 12319 12312 12189 12341 12343
+ 1 12314
= 12315 12345
refl 12313
law 12347
subst 12346 55 1 9199 12348
subst 12316 12317 12190 12344 12349
spec 10084 12189 12339
subst 12311 12313 12190 12350 12351
refl 12308
law 12353
subst 12310 12303 12190 12352 12354
+ 1 12305
= 12306 12356
refl 12304
law 12358
subst 12357 4907 51 3041 12359
subst 12307 12308 12191 12355 12360
spec 10802 12190 10803
subst 12302 12304 12191 12361 12362
refl 12253
law 12364
subst 12301 12251 12191 12363 12365
subst 12257 12258 12199 12299 12366
spec 8805 1 8806
spec 8804 12191 12368
subst 12197 12253 12199 12367 12369
subst 12197 12199 12000 12250 12370
* 296 12002
* 8801 12005
= 12373 8802
= 12005 1
* 296 296
* 8801 8801
= 12377 1
+ 296 12189
spec 10665 12189 11243
* 1 296
+ 10800 12381
* 51 8801
* 5 8801
+ 12383 12384
= 12385 1
+ 296 12381
+ 8801 12384
= 12388 10664
= 12384 1
+ 52 11985
+ 901 404
+ 1 404
= 12392 12393
refl 12391
law 12395
subst 12394 52 1 8697 12396
spec 8704 1 8705
subst 12390 12391 12189 12397 12398
refl 12387
law 12400
subst 12389 12381 12189 12399 12401
+ 1 12384
= 12385 12403
= 12383 1
+ 4907 225
= 12406 1
+ 51 55
+ 51 225
= 12409 296
refl 12408
law 12411
subst 12410 55 1 9199 12412
+ 1 225
= 12406 12414
refl 10801
law 12416
subst 12415 4907 51 3041 12417
subst 12407 12408 296 12413 12418
spec 10802 1 10803
subst 12405 10801 296 12419 12420
refl 12382
law 12422
subst 12404 10800 296 12421 12423
subst 12386 12387 12379 12402 12424
spec 8804 296 12368
subst 12378 12382 12379 12425 12426
subst 12378 12379 12191 12380 12427
* 296 193
* 8801 6
= 12430 8802
refl 12429
law 12432
subst 12431 193 296 11264 12433
* 1 6
= 12005 12435
refl 12002
law 12437
subst 12436 193 296 11264 12438
subst 12375 12429 12376 12434 12439
subst 12375 12376 12191 12428 12440
refl 12372
law 12442
subst 12374 12002 12191 12441 12443
* 1 12005
= 12006 12445
refl 12003
law 12447
subst 12446 193 296 11264 12448
subst 12188 12372 12192 12444 12449
subst 12188 12192 12000 12371 12450
refl 12004
law 12452
subst 12187 12003 12000 12451 12453
subst 12009 12169 12010 12186 12454
subst 12009 12010 12001 12168 12455
subst 12008 12004 12001 12456 12453
+ 51 296
+ 51 12189
* 12458 12459
+ 51 8801
+ 51 12193
* 12461 12462
= 12463 1
+ 1 12198
+ 51 12465
+ 12459 12466
+ 5 12200
+ 51 12468
+ 12462 12469
= 12470 1
+ 12189 12466
+ 51 12472
+ 12193 12469
+ 51 12474
= 12475 296
= 12474 1
+ 11985 12466
+ 1 12478
+ 404 12469
+ 5 12480
= 12481 8
= 12480 1
+ 11985 12465
+ 51 12484
+ 404 12468
+ 51 12486
= 12487 296
= 12486 1
spec 12222 12198 12223
subst 12489 12216 11998 12227 12490
refl 12485
law 12492
subst 12488 12484 11998 12491 12493
spec 12058 12465 12065
subst 12483 12485 12026 12494 12495
refl 12479
law 12497
subst 12482 12478 12026 12496 12498
spec 12229 12466 12230
subst 12477 12479 12027 12499 12500
subst 12477 12027 12000 12028 12501
refl 12473
law 12503
subst 12476 12472 12000 12502 12504
+ 12462 1
+ 51 12228
= 12506 12507
spec 10666 12189 10667
spec 12508 12466 12509
subst 12471 12473 12001 12505 12510
* 51 12459
* 296 12459
+ 12512 12513
* 51 12462
* 8801 12462
+ 12515 12516
= 12517 1
+ 12459 12513
+ 12462 12516
= 12520 12506
= 12516 1
+ 1 11994
+ 12459 12523
+ 5 12011
+ 12462 12525
= 12526 1
+ 12189 12523
+ 51 12528
+ 12193 12525
+ 51 12530
= 12531 296
= 12530 1
+ 11985 12523
+ 1 12534
+ 404 12525
+ 5 12536
= 12537 8
spec 12222 11994 12223
refl 12535
law 12540
subst 12538 12534 12198 12539 12541
spec 12229 12523 12230
subst 12533 12535 12465 12542 12543
refl 12529
law 12545
subst 12532 12528 12465 12544 12546
spec 12508 12523 12509
subst 12527 12529 12466 12547 12548
* 1 12459
+ 12512 12550
* 5 12462
+ 12515 12552
= 12553 1
+ 12459 12550
+ 12462 12552
= 12556 12506
= 12552 1
+ 52 12271
+ 901 12273
= 12560 1
+ 1 12271
+ 5 12273
= 12563 8
refl 12562
law 12565
subst 12564 12271 11994 12280 12566
+ 1 12273
= 12560 12568
refl 12559
law 12570
subst 12569 52 1 8697 12571
subst 12561 12562 12523 12567 12572
spec 8704 12189 8705
subst 12558 12559 12523 12573 12574
refl 12555
law 12576
subst 12557 12550 12523 12575 12577
+ 1 12552
= 12553 12579
= 12515 1
+ 4907 12312
+ 4907 12314
= 12583 1
+ 51 12312
+ 51 12314
= 12586 296
refl 12585
law 12588
subst 12587 12312 12189 12341 12589
= 12583 12345
refl 12582
law 12592
subst 12591 4907 51 3041 12593
subst 12584 12585 12459 12590 12594
spec 10802 12189 10803
subst 12581 12582 12459 12595 12596
refl 12551
law 12598
subst 12580 12512 12459 12597 12599
subst 12554 12555 12524 12578 12600
spec 8804 12459 12368
subst 12522 12551 12524 12601 12602
subst 12522 12524 12466 12549 12603
refl 12519
law 12605
subst 12521 12513 12466 12604 12606
+ 1 12516
= 12517 12608
refl 12514
law 12610
subst 12609 12512 12459 12597 12611
subst 12518 12519 12467 12607 12612
* 12461 1
+ 55 8802
= 12614 12615
spec 8805 296 8806
spec 12616 12459 12617
subst 12464 12514 12467 12613 12618
subst 12464 12467 12001 12511 12619
* 193 1
s 12621
* 12458 12622
* 12461 11991
= 12624 12614
= 11991 1
+ 12189 51
+ 12193 51
= 12628 1
+ 51 11985
+ 1 12630
spec 10117 11985 10119
+ 11985 51
+ 1 12633
+ 404 51
+ 5 12635
= 12636 8
= 12056 12393
spec 15 11985 1457
spec 12638 51 12639
refl 12634
law 12641
subst 12637 12633 12630 12640 12642
spec 12229 51 12230
subst 12629 12634 12631 12643 12644
subst 12629 12631 12459 12632 12645
s 12189
= 1 12628
+ 12189 0
s 12649
+ 12193 0
s 12651
= 12652 193
add0 12189
law 12654
refl 12650
law 12656
subst 12653 12649 12189 12655 12657
addS 12189 0
law 12659
subst 12629 12650 12647 12658 12660
refl 12627
law 12662
subst 12648 12627 12647 12661 12663
= 11991 193
= 11990 1
* 296 1
* 8801 5
= 12668 1
+ 55 11985
+ 225 404
= 12671 12393
refl 12670
law 12673
subst 12672 55 1 9199 12674
spec 8804 1 12368
subst 12669 12670 12189 12675 12676
= 11990 64
refl 12621
law 12679
subst 12678 193 296 11264 12680
subst 12666 12667 12189 12677 12681
refl 12622
law 12683
subst 12665 12621 12189 12682 12684
subst 12626 12647 12627 12664 12685
subst 12626 12627 12459 12646 12686
refl 12623
law 12688
subst 12625 12622 12459 12687 12689
* 1 11991
= 11992 12691
s 193
= 5603 1
+ 296 51
+ 8801 51
= 12696 1
+ 51 1721
+ 51 1722
= 12699 296
refl 12698
law 12701
subst 12700 1721 296 11248 12702
spec 10665 51 11243
subst 12697 12698 12458 12703 12704
s 296
= 1 12696
+ 296 0
s 12708
+ 8801 0
s 12710
= 12711 193
add0 296
law 12713
refl 12709
law 12715
subst 12712 12708 296 12714 12716
addS 296 0
law 12718
subst 12697 12709 12706 12717 12719
refl 12695
law 12721
subst 12707 12695 12706 12720 12722
= 5603 193
refl 12693
law 12725
subst 12724 193 296 11264 12726
subst 12694 12706 12695 12723 12727
subst 12694 12695 12458 12705 12728
* 12693 12622
refl 12730
law 12731
subst 12692 12693 12458 12729 12732
subst 11993 12623 12460 12690 12733
subst 11993 12460 12001 12620 12734
subst 11993 12001 12004 12457 12735
subst 11988 193 5 11989 12736
mp 11981 11982 12737
intro 12738
mp 11978 1457 12739
intro 12740
gen 12741
mp 196 11971 12742
intro 12743
dne 12744
intro 12745
gen 12746
mp 412 11969 12747
intro 12748
spec 198 1 1457
spec 2083 1 2084
mp 309 12751 1457
subst 1428 1 0 1457 1784
mp 2081 12752 12753
intro 12754
mp 192 12750 12755
intro 12756
gen 12757
mp 403 12749 12758
intro 12759
imp 390 89
all 12761
= 7234 17
imp 12763 89
all 12764
imp 12765 89
imp 12766 89
imp 680 12767
imp 12768 89
imp 12769 89
all 12770
imp 12771 89
* 193 5
spec 380 12773 1457
spec 12772 17 12774
imp 688 89
all 12776
imp 12777 89
spec 12776 1 1457
imp 7241 688
* 445 1
+ 12781 5
= 12782 576
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
imp 1486 12787
imp 12788 89
imp 12789 1495
all 12790
= 383 583
imp 12792 89
all 12793
imp 12794 89
imp 12795 89
imp 249 12796
imp 12797 89
= 583 251
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
imp 249 12803
imp 12804 89
imp 12798 12805
all 12806
all 12807
spec 394 112 1457
spec 12808 17 12809
spec 12791 5 12810
spec 12780 1 12811
mp 390 12812 1457
mp 258 12779 12813
intro 12814
mp 12778 1457 12815
intro 12816
gen 12817
mp 12762 12775 12818
intro 12819
dne 12820
gen 12821
gen 12822
gen 12823
mp 401 12760 12824
intro 12825
mp 389 1457 7380
intro 12827
dne 12828
mp 249 1457 12829
mp 387 1457 1457
intro 12831
intro 12832
mp 389 1457 12833
intro 12834
dne 12835
spec 528 1 1457
= 259 1
= 1 7393
subst 12839 383 127 1457 7401
subst 12838 383 251 7402 12840
mp 252 12837 12841
intro 12842
mp 530 1457 12843
intro 12844
gen 12845
mp 386 12836 12846
intro 12847
dne 12848
mp 255 12830 12849
intro 12850
intro 12851
gen 12852
gen 12853
gen 12854
gen 12855
mp 395 12826 12856
intro 12857
= 369 168
imp 12859 89
all 12860
imp 12861 89
imp 12862 89
imp 367 12863
imp 12864 89
imp 12865 89
all 12866
imp 12867 89
imp 379 12868
all 12869
= 7 168
imp 12871 89
all 12872
imp 12873 89
+ 11972 5
= 12875 0
imp 12876 89
all 12877
imp 12878 89
imp 12879 89
imp 12874 12880
imp 12881 89
imp 12882 89
all 12883
imp 12884 89
ind 379
+ 58 0
= 12887 0
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
imp 300 12892
imp 12893 89
spec 12883 0 1457
mp 300 1457 11185
* 193 0
+ 12897 0
= 12898 0
spec 12889 0 1457
* 6 0
+ 12901 0
= 12902 1
mul0 193
law 12904
add0 12897
law 12906
subst 12903 12897 0 12905 12907
mp 12899 12900 12908
intro 12909
mp 12891 12896 12910
intro 12911
mp 12894 12895 12912
intro 12913
mp 12885 12886 12914
+ 635 5
= 12916 363
imp 12917 89
all 12918
imp 12919 89
imp 12920 89
imp 10286 12921
imp 12922 89
imp 12923 89
all 12924
imp 12925 89
mp 373 1457 1457
intro 12927
intro 12928
mp 375 1457 12929
intro 12930
dne 12931
+ 7440 5
= 12933 625
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
imp 10377 12938
imp 12939 89
imp 12940 89
all 12941
imp 12942 89
= 6 363
imp 12944 89
= 5312 625
imp 12946 89
all 12947
imp 12948 89
+ 635 168
= 12950 363
imp 12951 89
all 12952
imp 12953 89
imp 12954 89
imp 12949 12955
imp 12956 89
spec 12941 6 1457
imp 11218 89
= 5317 5
imp 12960 89
all 12961
imp 12962 89
imp 12959 12963
imp 4259 12964
spec 210 6 1457
spec 12965 363 12966
mp 6605 12967 1457
mp 12945 12968 1457
mp 12949 1457 12969
+ 368 6
= 12971 168
spec 12952 1 1457
+ 632 168
= 12974 1
s 369
s 7423
= 12977 193
refl 12976
law 12979
subst 12978 369 17 1457 12980
addS 368 5
law 12982
subst 12975 12976 168 12981 12983
mp 12972 12973 12984
intro 12985
mp 12954 12970 12986
intro 12987
mp 12957 12958 12988
intro 12989
mp 12943 1457 12990
intro 12991
+ 635 0
= 12993 363
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
imp 8181 12998
imp 12999 89
spec 12941 0 1457
spec 300 112 1457
mp 8181 1457 13002
* 363 193
+ 13004 0
= 13005 168
spec 12995 193 1457
+ 7867 0
= 13008 1
+ 368 363
= 7708 1
+ 64 1
+ 64 168
= 13012 13013
= 1 625
= 1 168
refl 6
law 13017
subst 13016 6 363 1457 13018
refl 363
law 13020
subst 13015 363 6 13019 13021
+ 58 6
refl 13023
law 13024
subst 13014 6 363 13022 13025
subst 13011 12971 168 12984 13026
mulS 363 1
law 13028
add0 13004
law 13030
subst 13009 13004 13010 13029 13031
subst 13009 13010 168 13027 13032
mp 13006 13007 13033
intro 13034
mp 12997 13003 13035
intro 13036
mp 13000 13001 13037
intro 13038
mp 12943 1457 13039
intro 13040
mp 12945 12992 13041
intro 13042
dne 13043
mp 12943 1457 13044
intro 13045
gen 13046
mp 372 12932 13047
intro 13048
dne 13049
intro 13050
mp 375 1457 7598
intro 13052
dne 13053
mp 367 13051 13054
mp 12926 1457 13055
intro 13056
gen 13057
mp 378 1457 13058
intro 13059
dne 13060
intro 13061
gen 13062
mp 12870 12915 13063
gen 13064
mp 381 12858 13065
intro 13066
= 8 363
imp 13068 89
all 13069
imp 13070 89
imp 13071 348
imp 309 13072
all 13073
imp 13074 352
imp 13075 89
imp 13076 89
imp 309 13077
imp 13078 89
imp 13079 89
all 13080
imp 13081 89
imp 360 13082
all 13083
= 8 0
imp 13085 89
all 13086
imp 13087 89
imp 13088 348
imp 309 13089
all 13090
imp 13091 200
imp 13092 89
imp 13093 89
imp 309 13094
imp 13095 89
imp 13096 89
all 13097
imp 13098 89
ind 360
= 59 168
imp 13101 89
all 13102
imp 13103 89
imp 13088 13104
imp 309 13105
all 13106
imp 102 89
imp 13107 13108
imp 13109 89
imp 13110 89
imp 300 13111
imp 13112 89
spec 13097 193 1457
= 296 0
imp 13115 89
all 13116
imp 13117 89
spec 181 0 1457
imp 108 309
imp 305 13120
all 13121
spec 125 51 1457
spec 13122 1 13123
spec 13121 0 13124
mp 309 13125 1457
mp 13088 13126 1457
mp 13118 13119 13127
intro 13128
dne 13129
intro 13130
intro 13131
gen 13132
mp 13107 1457 13133
mp 102 13134 7216
intro 13135
mp 13110 12896 13136
intro 13137
mp 13113 13114 13138
intro 13139
mp 13099 13100 13140
= 8 625
imp 13142 89
all 13143
imp 13144 89
imp 13145 348
imp 309 13146
all 13147
imp 699 89
imp 13148 13149
imp 13150 89
imp 13151 89
imp 309 13152
imp 13153 89
imp 13154 89
all 13155
imp 13156 89
* 5 168
= 296 13158
imp 13159 89
all 13160
imp 13161 89
* 17 363
= 59 13163
imp 13164 89
all 13165
imp 13166 89
imp 13071 13167
imp 309 13168
all 13169
= 113 13158
imp 13171 89
all 13172
imp 13173 89
imp 13174 89
imp 13170 13175
imp 13176 89
imp 13177 89
imp 13162 13178
imp 13179 89
spec 13155 12435 1457
= 296 168
imp 13182 89
all 13183
imp 13184 89
spec 316 1 1457
spec 315 6 13186
mp 309 13187 1457
spec 300 5 1457
mp 13185 13188 13189
mp 13162 1457 13190
imp 13016 89
= 70 112
imp 13193 89
all 13194
imp 13195 89
= 70 148
imp 13197 89
all 13198
imp 13199 89
imp 13196 13200
spec 329 1 1457
spec 328 5 13202
spec 13201 168 13203
imp 428 480
imp 309 13205
spec 13206 1 1457
mp 309 13207 1457
spec 331 17 10499
spec 209 168 7964
mp 13071 13210 1457
mp 13192 13211 1457
mp 367 13209 13212
mp 344 13208 13213
mp 348 13204 13214
mp 13167 1457 13215
intro 13216
= 64 13158
spec 13165 5 1457
= 3447 13163
subst 1428 1 168 1457 1784
* 1 363
= 368 13222
spec 66 168 1457
spec 13223 5 13224
subst 13220 168 1 13221 13225
mp 13218 13219 13226
intro 13227
mp 13167 1457 13228
intro 13229
mp 13192 13217 13230
intro 13231
dne 13232
intro 13233
intro 13234
gen 13235
mp 13170 1457 13236
= 8 13158
imp 13238 89
all 13239
imp 13240 89
spec 1773 1 1774
spec 8127 12435 13242
mp 121 13243 1457
spec 339 1 1457
spec 338 6 13245
mp 13185 13246 13189
mp 13241 13244 13247
mp 13174 13237 13248
intro 13249
mp 13177 13191 13250
intro 13251
mp 13180 13181 13252
intro 13253
intro 13254
mp 121 1457 1457
intro 13256
intro 13257
mp 353 1457 13258
intro 13259
dne 13260
mp 121 13255 13261
intro 13262
mp 351 1457 1457
intro 13264
intro 13265
mp 353 1457 13266
intro 13267
dne 13268
mp 351 13263 13269
intro 13270
mp 354 1457 1457
intro 13272
intro 13273
mp 356 1457 13274
intro 13275
dne 13276
mp 354 13271 13277
intro 13278
mp 356 1457 6567
intro 13280
dne 13281
mp 309 13279 13282
intro 13283
mp 357 13284 1457
mp 13157 1457 13285
intro 13286
gen 13287
mp 359 1457 13288
intro 13289
dne 13290
intro 13291
gen 13292
mp 13084 13141 13293
gen 13294
mp 362 13067 13295
intro 13296
+ 8638 1
= 13298 69
imp 13299 89
all 13300
imp 13301 89
= 25 8638
imp 13303 89
all 13304
imp 13305 89
= 113 4922
imp 13307 89
all 13308
imp 13309 89
+ 4922 1
= 13311 5
imp 13312 89
all 13313
imp 13314 89
imp 13315 121
imp 13310 13316
spec 8128 901 8129
spec 13317 59 13318
= 5 901
spec 7971 901 7972
= 1 8638
refl 901
law 13323
subst 13322 901 5 8661 13324
mp 13320 13321 13325
mp 13306 13319 13326
= 13311 148
imp 13328 89
all 13329
imp 13330 89
imp 309 13331
imp 10308 13332
= 147 2706
imp 13334 89
all 13335
imp 13336 89
imp 108 13337
imp 8177 13338
all 13339
= 1762 112
imp 13341 89
all 13342
imp 13343 89
* 259 17
+ 13345 1
= 13346 148
imp 13347 89
all 13348
imp 13349 89
imp 108 13350
imp 13344 13351
all 13352
all 13353
spec 157 5 1457
spec 13354 5 13355
spec 13340 51 13356
spec 13333 1 13357
mp 1505 13358 1507
mp 309 13359 1457
mp 13302 13327 13360
intro 13361
gen 13362
gen 13363
mp 340 13297 13364
intro 13365
+ 1791 1
= 13367 1722
imp 13368 89
all 13369
imp 13370 89
= 9358 18
imp 13372 89
all 13373
imp 13374 89
imp 13375 8125
all 13376
spec 166 5 1457
spec 13377 1 13378
spec 164 51 13379
= 169 1722
imp 13381 89
all 13382
imp 13383 89
= 13367 168
imp 13385 89
all 13386
imp 13387 89
+ 1786 1
= 13389 363
imp 13390 89
all 13391
imp 13392 89
= 13389 5
imp 13394 89
all 13395
imp 13396 89
imp 4259 13397
imp 13393 13398
+ 8813 1
= 13400 17
imp 13401 89
all 13402
imp 13403 89
= 13400 5
imp 13405 89
all 13406
imp 13407 89
imp 108 13408
imp 13404 13409
all 13410
spec 125 1722 1457
spec 13411 6 13412
spec 13399 1721 13413
= 1722 6
imp 11221 13397
spec 110 1722 1457
spec 13416 6 13417
subst 13016 6 8801 11236 13018
subst 11221 8801 6 13419 11219
mp 13415 13418 13420
mp 13388 13414 13421
= 7 1722
imp 13423 89
all 13424
imp 13425 89
= 729 168
imp 13427 89
all 13428
imp 13429 89
imp 186 4259
imp 13430 13431
spec 4268 193 4269
spec 13432 1721 13433
mp 173 13434 1457
= 193 1721
imp 11246 186
spec 110 193 1457
spec 13437 1721 13438
subst 11249 1721 296 11248 11262
subst 11246 296 1721 13440 11264
mp 13436 13439 13441
mp 13426 13435 13442
mp 13384 13422 13443
mp 13371 13380 13444
intro 13445
gen 13446
gen 13447
mp 333 13366 13448
intro 13449
= 9140 413
imp 13451 89
all 13452
imp 13453 89
* 112 64
= 13455 69
spec 13452 64 1457
* 127 3428
= 13458 1
* 318 5
* 2706 17
= 13461 3447
refl 13460
law 13463
subst 13462 318 17 1457 13464
= 1 13461
spec 9989 1 9990
spec 9523 5 13467
subst 13466 13460 13455 13468 13464
subst 13459 13460 69 13465 13469
mp 13456 13457 13470
intro 13471
mp 13454 1457 13472
intro 13473
gen 13474
mp 321 1457 13475
intro 13476
dne 13477
intro 13478
gen 13479
gen 13480
gen 13481
mp 330 13450 13482
intro 13483
+ 4907 1
= 13485 69
imp 13486 89
all 13487
imp 13488 89
= 296 4907
imp 13490 89
all 13491
imp 13492 89
= 13485 5
imp 13494 89
all 13495
imp 13496 89
imp 13497 309
imp 13493 13498
spec 13122 4907 13123
spec 13499 59 13500
= 51 4907
= 51 1
imp 13503 309
spec 110 51 1457
spec 13504 4907 13505
= 1 4907
refl 4907
law 13508
subst 13507 4907 51 3041 13509
mp 13502 13506 13510
mp 13493 13501 13511
= 13485 148
imp 13513 89
all 13514
imp 13515 89
imp 309 13516
imp 557 13517
= 8192 2706
imp 13519 89
all 13520
imp 13521 89
imp 108 13522
imp 424 13523
all 13524
spec 8207 5 8208
spec 13525 51 13526
spec 13518 1 13527
mp 305 13528 1457
mp 309 13529 1457
mp 13489 13512 13530
intro 13531
intro 13532
gen 13533
gen 13534
mp 317 13484 13535
intro 13536
imp 97 300
spec 175 0 1457
spec 13538 1 13539
mp 97 13540 10268
gen 13541
mp 301 13537 13542
intro 13543
= 51 232
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
imp 230 13549
imp 13550 89
= 51 251
imp 13552 89
all 13553
imp 13554 89
imp 13555 89
imp 249 13556
imp 13557 89
s 9777
+ 13559 1
= 13560 265
imp 13561 89
all 13562
imp 13563 89
+ 270 9777
= 51 13565
imp 13566 89
all 13567
imp 13568 89
imp 13569 89
imp 13564 13570
imp 13571 89
imp 13558 13572
imp 243 13573
all 13574
all 13575
imp 13551 89
imp 13576 13577
imp 13578 89
imp 13579 89
imp 13551 13580
imp 13581 89
imp 13582 89
all 13583
imp 13584 89
spec 292 51 1457
s 4907
= 224 13587
imp 13588 89
all 13589
imp 13590 89
* 1 13587
+ 13592 51
= 51 13593
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
imp 13591 13598
imp 13599 89
* 168 51
s 13601
= 7 13602
imp 13603 89
all 13604
imp 13605 89
* 1 13602
+ 13607 5
= 51 13608
imp 13609 89
all 13610
imp 13611 89
imp 13612 89
imp 13606 13613
imp 13614 89
s 9268
+ 13616 1
* 263 51
s 13618
= 13617 13619
imp 13620 89
all 13621
imp 13622 89
* 1 13619
+ 13624 9268
= 51 13625
imp 13626 89
all 13627
imp 13628 89
imp 13629 89
imp 13623 13630
imp 13631 89
imp 13615 13632
imp 243 13633
all 13634
all 13635
imp 13600 89
imp 13636 13637
imp 13638 89
imp 13639 89
imp 13600 13640
imp 13641 89
spec 13583 51 1457
+ 223 0
= 13644 13587
spec 13589 0 1457
= 13644 1
+ 51 51
= 1 13587
= 13587 1
= 1 13648
= 13648 1
+ 51 0
s 13653
= 13654 193
add0 51
law 13656
refl 13654
law 13658
subst 13655 13653 51 13657 13659
addS 51 0
law 13661
subst 13652 13654 223 13660 13662
refl 13648
law 13664
subst 13651 13648 223 13663 13665
= 13587 193
refl 13587
law 13668
subst 13667 4907 51 3041 13669
subst 13650 223 13648 13666 13670
subst 13649 13587 13648 13671 13669
+ 13648 0
add0 13648
law 13674
= 13644 11250
refl 13644
law 13677
subst 13676 223 13648 13666 13678
subst 13647 13673 13648 13675 13679
subst 13647 13648 13587 13672 13680
mp 13645 13646 13681
intro 13682
mp 13591 1457 13683
* 0 13587
+ 13685 51
= 51 13686
spec 13595 0 1457
= 1 13686
= 13686 1
+ 0 51
spec 3 51 1457
= 13686 1721
= 13685 1
* 0 13648
spec 49 13648 1457
= 13685 48
refl 13685
law 13698
subst 13697 13587 13648 13671 13699
subst 13694 13695 0 13696 13700
refl 13686
law 13702
subst 13693 13685 0 13701 13703
subst 13690 13691 51 13692 13704
subst 13689 13686 51 13705 13703
mp 13687 13688 13706
intro 13707
mp 13597 13684 13708
intro 13709
mp 13600 1457 13710
mp 13636 1457 6657
mp 13600 13712 13710
intro 13713
mp 13639 13711 13714
intro 13715
mp 13642 13643 13716
intro 13717
mp 13585 13586 13718
intro 13719
gen 13720
mp 295 13544 13721
intro 13722
mp 216 1457 4832
gen 3045
gen 13725
mp 219 13724 13726
intro 13727
mp 222 13723 13728
intro 13729
spec 4268 1 4269
spec 10262 5 13731
spec 5584 1 5585
mp 108 13733 1457
mp 187 13734 1457
mp 186 13732 13735
mp 204 13736 1457
mp 6638 6639 13737
intro 13738
dne 13739
intro 13740
intro 13741
gen 13742
gen 13743
mp 215 13730 13744
intro 13745
mp 192 12750 1457
= 626 112
imp 13748 89
all 13749
imp 13750 89
spec 13749 1 1457
+ 625 5
= 13753 1
= 1 133
refl 135
law 13756
subst 13755 135 17 1457 13757
subst 1742 17 135 13758 3418
= 13753 128
+ 51 1792
+ 112 193
+ 127 6
= 1 13763
= 13763 1
+ 112 296
+ 127 8801
= 13767 1
+ 51 113
+ 51 6231
= 13770 296
spec 9037 1 9038
refl 13769
law 13773
subst 13771 113 1792 13772 13774
+ 127 296
+ 51 128
= 13776 13777
spec 9049 51 9050
spec 13778 1 13779
subst 13768 13769 13761 13775 13780
= 13763 128
refl 13762
law 13783
subst 13782 193 296 11264 13784
subst 13765 13766 13761 13781 13785
subst 13764 13762 13761 13786 13784
+ 9434 1
+ 8784 5
= 13789 1
+ 8784 1
= 13791 13777
spec 10666 112 10667
spec 13792 1 13793
subst 13790 13769 13761 13775 13794
= 13753 13
refl 729
law 13797
subst 13796 363 9434 9651 13798
subst 13754 13788 13761 13795 13799
subst 13754 13761 13762 13787 13800
subst 13760 193 5 11989 13801
subst 13754 135 17 13759 13802
mp 10257 13752 13803
intro 13804
mp 13751 1457 13805
intro 13806
gen 13807
mp 196 13747 13808
intro 13809
dne 13810
mp 10260 1457 13811
intro 13812
= 112 113
= 1 1799
refl 1797
law 13816
subst 13815 1797 17 1803 13817
subst 13814 0 1 12753 13818
subst 4549 25 5 1457 13819
mp 37 1457 13820
intro 13821
dne 13822
mp 10260 1457 13823
intro 13824
mp 192 13813 13825
intro 13826
dne 13827
mp 10260 1457 13828
intro 13829
gen 13830
mp 107 1457 13831
intro 13832
dne 13833
intro 13834
intro 13835
gen 13836
gen 13837
mp 211 13746 13838
intro 13839
imp 186 89
= 8 168
imp 13842 89
all 13843
imp 13844 89
imp 13841 13845
all 13846
imp 206 13847
all 13848
imp 97 89
imp 13850 13088
all 13851
ind 206
mp 97 1457 10268
intro 13854
dne 13855
intro 13856
gen 13857
mp 13852 13853 13858
= 25 363
imp 13860 89
all 13861
imp 13862 89
spec 175 1 1457
spec 174 17 13864
imp 13149 428
spec 13866 1 1457
= 626 6
imp 13868 89
all 13869
imp 13870 89
imp 699 13871
spec 175 17 1457
spec 13872 1 13873
mp 121 13874 1457
subst 1759 193 5 11989 13875
mp 10260 1457 13876
intro 13877
mp 352 13867 13878
mp 344 13865 13879
subst 13145 193 5 11989 13880
mp 13863 1457 13881
intro 13882
gen 13883
mp 196 13747 13884
intro 13885
dne 13886
mp 13845 1457 13887
intro 13888
spec 97 6 1457
subst 13071 0 1 12753 13890
mp 13845 1457 13891
intro 13892
mp 192 13889 13893
intro 13894
dne 13895
intro 13896
gen 13897
intro 13898
gen 13899
mp 13849 13859 13900
mp 207 13840 13901
intro 13902
= 193 0
imp 13904 89
= 6 193
imp 13906 89
all 13907
imp 13908 89
imp 13905 13909
imp 198 13910
all 13911
imp 956 89
= 0 193
imp 13914 89
all 13915
imp 13916 89
imp 13913 13917
ind 198
mp 956 1457 4717
intro 13920
dne 13921
intro 13922
mp 13918 13919 13923
= 193 193
spec 13907 1 1457
refl 193
law 13927
mp 13925 13926 13928
intro 13929
intro 13930
intro 13931
gen 13932
mp 13912 13924 13933
mp 199 13903 13934
intro 13935
mp 186 13732 1457
spec 110 1 1457
spec 109 5 13938
subst 1500 5 1 1457 3022
mp 1428 13939 13940
mp 204 13937 13941
mp 6638 6639 13942
intro 13943
intro 13944
gen 13945
gen 13946
mp 190 13936 13947
intro 13948
nz 1
law 13950
+ 5 193
= 13952 11222
+ 1 6
= 13954 11250
= 6 0
imp 13955 13956
+ 1 168
= 13958 13
= 168 5
imp 13959 13960
all 13961
spec 46 193 1457
spec 13962 0 13963
spec 13957 5 13964
+ 17 6
= 13966 1
= 1 1797
refl 11222
law 13969
subst 13968 11222 5 11226 13970
subst 11203 5 11222 13971 1457
+ 17 8801
= 13973 1
+ 17 296
= 13975 11212
spec 8891 51 8892
spec 13976 1 13977
subst 13974 10116 11200 11210 13978
= 13966 25
refl 13952
law 13981
subst 13980 193 296 11264 13982
subst 13967 10115 11200 13979 13983
subst 13967 11200 7 11241 13984
subst 13967 7 11222 13972 13985
mp 13953 13965 13986
mp 13904 13951 13987
mp 89 1457 13988
intro 13989
gen 13990
mp 179 1457 13991
intro 13992
dne 13993
intro 13994
gen 13995
mp 182 13949 13996
intro 13997
spec 13428 1 1457
+ 363 5
= 14000 193
= 1 135
refl 25
law 14003
subst 14002 25 5 1457 14004
subst 1500 5 25 14005 3022
= 14000 1
+ 51 42
s 25
s 135
= 1 14010
= 14010 1
+ 42 51
+ 5 112
+ 14014 51
= 14015 1
+ 1 1788
spec 10117 17 10119
+ 1 1791
+ 5 1786
= 14020 8
refl 14019
law 14022
subst 14021 1791 1788 1795 14023
+ 14014 1
= 14025 8889
spec 22 17 8585
spec 14026 51 14027
subst 14016 14019 14017 14024 14028
subst 14016 14017 14008 14018 14029
s 42
= 1 14015
+ 42 0
s 14033
+ 14014 0
s 14035
= 14036 193
add0 42
law 14038
refl 14034
law 14040
subst 14037 14033 42 14039 14041
addS 42 0
law 14043
subst 14016 14034 14031 14042 14044
refl 14013
law 14046
subst 14032 14013 14031 14045 14047
= 14010 193
spec 1793 1 1794
refl 14009
law 14051
subst 14049 25 42 14050 14052
subst 14012 14031 14013 14048 14053
subst 14012 14013 14008 14030 14054
subst 14011 14009 14008 14055 14052
+ 9434 5
= 14057 1
+ 51 135
= 14059 296
refl 11212
law 14061
subst 14060 25 42 14050 14062
= 13788 13769
spec 10666 17 10667
spec 14064 1 14065
subst 14058 11212 14008 14063 14066
= 14000 13
refl 169
law 14069
subst 14068 168 1788 1813 14070
subst 14007 11211 14008 14067 14071
subst 14007 14008 14009 14056 14072
subst 14001 25 5 14006 14073
mp 170 13999 14074
intro 14075
mp 13430 1457 14076
intro 14077
gen 14078
mp 107 1457 14079
intro 14080
dne 14081
intro 14082
gen 14083
gen 14084
mp 176 13998 14085
intro 14086
spec 130 1 1457
+ 113 5
= 14089 18
= 9358 113
= 6231 112
imp 14091 14092
= 6103 8
= 6102 5
imp 14094 14095
all 14096
spec 40 113 1457
spec 14097 17 14098
spec 14093 5 14099
+ 6231 17
= 14101 1
+ 1 14014
+ 133 5
= 1 14104
= 14104 1
+ 17 127
+ 14107 5
= 14108 1
+ 5 1792
spec 32 112 8907
+ 17 6231
= 14112 25
refl 8889
law 14114
subst 14113 113 1792 13772 14115
+ 14107 1
+ 17 128
= 14117 14118
spec 8543 112 8544
spec 14119 1 14120
subst 14109 8889 14110 14116 14121
subst 14109 14110 14103 14111 14122
= 14104 13
spec 9037 5 9038
refl 159
law 14126
subst 14124 135 14014 14125 14127
subst 14106 14025 14103 14123 14128
subst 14105 159 14103 14129 14127
+ 1792 5
+ 5 127
+ 14132 17
= 14133 1
+ 1 135
+ 5 133
= 14136 8
refl 14135
law 14138
subst 14137 135 14014 14125 14139
+ 14132 1
= 14141 9058
spec 22 112 8585
spec 14142 5 14143
subst 14134 14135 14103 14140 14144
= 14101 42
refl 14089
law 14147
subst 14146 113 1792 13772 14148
subst 14102 14131 14103 14145 14149
subst 14102 14103 159 14130 14150
subst 14102 159 18 1457 14151
mp 14090 14100 14152
mp 114 14088 14153
intro 14154
mp 132 1457 14155
intro 14156
gen 14157
mp 162 1457 14158
intro 14159
dne 14160
intro 14161
gen 14162
gen 14163
gen 14164
mp 167 14087 14165
intro 14166
+ 3712 1
= 14168 146
imp 14169 89
all 14170
imp 14171 89
* 576 127
+ 14173 1
= 14174 3712
imp 14175 89
all 14176
imp 14177 89
+ 9268 9140
+ 3712 14179
= 14180 146
spec 14176 14179 1457
+ 5150 64
+ 14173 14183
= 14184 1121
= 1 8433
refl 539
law 14187
subst 14186 539 127 1457 14188
subst 4795 127 539 14189 4797
* 8433 5
+ 5150 14191
+ 14173 14192
* 8433 1
= 14193 14194
= 1 6231
refl 113
law 14197
subst 14196 113 17 1457 14198
subst 1742 17 113 14199 3418
= 14193 1
+ 9268 861
+ 3088 14202
+ 64 14203
* 539 113
* 8433 6231
= 1 14206
= 14206 1
+ 5 259
* 14209 1792
+ 17 576
* 14211 14132
= 14212 1
+ 64 9268
+ 3088 861
+ 14214 14215
+ 3428 5150
+ 1001 5071
+ 14217 14218
= 14219 1
+ 9268 14215
+ 64 14221
+ 5150 14218
+ 3428 14223
= 14224 9309
+ 5150 8514
+ 1001 10651
= 14226 14227
spec 11669 3088 11670
spec 14228 861 14229
refl 14222
law 14231
subst 14225 14221 14203 14230 14232
+ 14217 1
+ 3428 10651
= 14234 14235
spec 9425 9268 9426
spec 14236 14215 14237
subst 14220 14222 14204 14233 14238
* 5 1792
* 259 1792
+ 14240 14241
* 17 14132
* 576 14132
+ 14243 14244
= 14245 1
+ 14214 14241
+ 14217 14244
= 14248 14234
= 14244 1
+ 4767 3712
+ 4695 14173
= 14252 1
+ 3088 3712
+ 1001 14173
= 14255 8514
spec 9122 112 9123
refl 14254
law 14258
subst 14256 3712 861 14257 14259
+ 1 14173
= 14252 14261
refl 14251
law 14263
subst 14262 4767 3088 9124 14264
subst 14253 14254 14215 14260 14265
* 576 8
+ 4695 3499
= 14267 14268
* 583 8
+ 3501 3438
= 14270 14271
all 14272
spec 74 259 1457
spec 14273 1 14274
spec 14269 112 14275
subst 14250 14251 14215 14266 14276
refl 14247
law 14278
subst 14249 14241 14215 14277 14279
+ 1 14244
= 14245 14281
= 14243 1
+ 59 9268
+ 69 5150
= 14285 11506
refl 14284
law 14287
subst 14286 59 64 3450 14288
spec 8652 1 8653
spec 72 112 14290
subst 14283 14284 14214 14289 14291
refl 14242
law 14293
subst 14282 14240 14214 14292 14294
subst 14246 14247 14216 14280 14295
* 14211 1
+ 70 3499
= 14297 14298
* 135 1
+ 318 59
= 14300 14301
all 14302
spec 80 5 1457
spec 14303 259 14304
spec 14299 1792 14305
subst 14213 14242 14216 14296 14306
subst 14213 14216 14204 14239 14307
* 14209 113
* 14211 6231
= 14310 14297
refl 14309
law 14312
subst 14311 113 1792 13772 14313
* 1 6231
= 14206 14315
spec 8746 5 8747
refl 14205
law 14318
subst 14316 539 14209 14317 14319
subst 14208 14309 14210 14314 14320
subst 14208 14210 14204 14308 14321
subst 14207 14205 14204 14322 14319
+ 3088 9268
+ 64 14324
+ 861 14325
+ 1001 5150
+ 3428 14327
+ 5071 14328
= 14329 1
+ 861 14324
+ 64 14331
+ 5071 14327
+ 3428 14333
= 14334 9309
= 14333 1
+ 861 9268
+ 3088 14337
+ 5071 5150
+ 1001 14339
= 14340 8514
+ 5071 1
+ 1 5071
= 14342 14343
spec 15 861 1457
spec 14344 9268 14345
refl 14338
law 14347
subst 14341 14337 14202 14346 14348
+ 5071 8514
+ 1001 14342
= 14350 14351
+ 5098 8
+ 5098 1
+ 5 14354
= 14353 14355
all 14356
spec 34 861 1457
spec 14357 3088 14358
spec 14352 9268 14359
subst 14336 14338 14203 14349 14360
refl 14332
law 14362
subst 14335 14331 14203 14361 14363
+ 5071 9309
+ 3428 14342
= 14365 14366
spec 14357 64 14358
spec 14367 14324 14368
subst 14330 14332 14204 14364 14369
* 539 1
+ 9268 14371
+ 861 14372
+ 5071 14192
= 14374 14342
= 14192 1
+ 64 3088
+ 9268 14377
+ 3428 1001
+ 5150 14379
= 14380 1
+ 9268 3088
+ 64 14382
+ 5150 1001
+ 3428 14384
= 14385 9309
spec 11507 3088 11508
refl 14383
law 14388
subst 14386 14382 14324 14387 14389
+ 5150 9309
= 14391 14235
spec 11669 64 11670
spec 14392 3088 14393
subst 14381 14383 14325 14390 14394
= 14192 10651
= 14191 1
* 14209 1
* 14211 5
= 14399 1
+ 59 4767
+ 69 4695
= 14402 1
+ 64 4767
+ 3428 4695
= 14405 9309
refl 14404
law 14407
subst 14406 4767 3088 9124 14408
= 14402 9128
refl 14401
law 14411
subst 14410 59 64 3450 14412
subst 14403 14404 14377 14409 14413
spec 14299 1 14305
subst 14400 14401 14377 14414 14415
= 14191 64
refl 14371
law 14418
subst 14417 539 14209 14317 14419
subst 14397 14398 14377 14416 14420
refl 14372
law 14422
subst 14396 14371 14377 14421 14423
subst 14376 14378 14325 14395 14424
refl 14373
law 14426
subst 14375 14372 14325 14425 14427
+ 1 14192
= 14193 14429
+ 3712 14372
refl 14431
law 14432
subst 14430 3712 861 14257 14433
subst 14201 14373 14326 14428 14434
subst 14201 14326 14204 14370 14435
subst 14201 14204 14205 14323 14436
subst 14195 113 17 14200 14437
subst 14185 539 127 14190 14438
mp 14181 14182 14439
intro 14440
mp 14178 1457 14441
intro 14442
gen 14443
mp 116 1457 14444
intro 14445
dne 14446
mp 14172 1457 14447
intro 14448
gen 14449
mp 131 1457 14450
intro 14451
dne 14452
intro 14453
intro 14454
gen 14455
gen 14456
gen 14457
gen 14458
mp 158 14167 14459
intro 14460
+ 259 112
+ 14462 1
= 14463 133
imp 14464 89
all 14465
imp 14466 89
+ 576 127
+ 14468 1
= 14469 14462
imp 14470 89
all 14471
imp 14472 89
+ 14462 8
= 14474 133
spec 14471 8 1457
+ 14468 18
= 14477 1792
+ 8433 1
= 14477 14479
= 14477 1
+ 112 259
+ 5 14482
+ 1 14483
+ 539 113
+ 8433 6231
= 1 14486
= 14486 1
+ 14209 1792
+ 14211 14132
= 14490 1
+ 1 14482
+ 5 14492
spec 32 14482 8907
+ 259 1792
+ 5 14495
+ 576 14132
+ 17 14497
= 14498 25
= 14497 1
+ 1 14462
+ 5 14468
= 14502 8
spec 8746 112 8747
refl 14501
law 14505
subst 14503 14462 14482 14504 14506
+ 576 8
+ 5 6159
= 14508 14509
+ 583 8
+ 5 4246
= 14511 14512
all 14513
spec 34 259 1457
spec 14514 1 14515
spec 14510 112 14516
subst 14500 14501 14492 14507 14517
refl 14496
law 14519
subst 14499 14495 14492 14518 14520
+ 14211 1
+ 17 6159
= 14522 14523
spec 8543 259 8544
spec 14524 1792 14525
subst 14491 14496 14493 14521 14526
subst 14491 14493 14484 14494 14527
+ 14209 113
+ 14211 6231
= 14530 14522
refl 14529
law 14532
subst 14531 113 1792 13772 14533
+ 1 6231
= 14486 14535
refl 14485
law 14537
subst 14536 539 14209 14317 14538
subst 14488 14529 14489 14534 14539
subst 14488 14489 14484 14528 14540
subst 14487 14485 14484 14541 14538
+ 14482 13
+ 127 576
+ 14544 8594
= 14545 1
+ 1 14209
+ 112 14547
+ 5 14211
+ 127 14549
= 14550 1
+ 112 14209
+ 1 14552
+ 127 14211
+ 5 14554
= 14555 8
+ 127 25
= 14557 14118
spec 9049 5 9050
spec 14558 259 14559
refl 14553
law 14561
subst 14556 14552 14483 14560 14562
spec 9059 14209 9060
subst 14551 14553 14484 14563 14564
+ 259 13
+ 112 14566
+ 576 8594
+ 127 14568
= 14569 128
= 14568 1
+ 1 539
+ 5 8433
= 14573 8
refl 14572
law 14575
subst 14574 539 14209 14317 14576
spec 14510 5 14516
subst 14571 14572 14547 14577 14578
refl 14567
law 14580
subst 14570 14566 14547 14579 14581
+ 14544 1
+ 127 6159
= 14583 14584
+ 539 1
= 14586 9046
all 14587
spec 23 112 1457
spec 14588 259 14589
spec 14585 13 14590
subst 14546 14567 14548 14582 14591
subst 14546 14548 14484 14565 14592
+ 14482 8
+ 14544 18
= 14595 14583
refl 14594
law 14597
subst 14596 8 13 8849 14598
+ 1 18
= 14477 14600
refl 14474
law 14602
subst 14601 14462 14482 14504 14603
subst 14481 14594 14543 14599 14604
subst 14481 14543 14484 14593 14605
subst 14481 14484 14485 14542 14606
subst 14480 113 17 14200 14607
subst 14478 539 127 14190 14608
mp 14475 14476 14609
intro 14610
mp 14473 1457 14611
intro 14612
gen 14613
mp 116 1457 14614
intro 14615
dne 14616
mp 14467 1457 14617
intro 14618
gen 14619
mp 131 1457 14620
intro 14621
dne 14622
intro 14623
intro 14624
gen 14625
gen 14626
gen 14627
gen 14628
mp 145 14461 14629
intro 14630
= 9057 17
spec 13342 8 1457
+ 259 18
= 14634 1
= 14634 13
= 1 6102
subst 14637 6231 112 1457 6238
subst 3410 112 6231 14638 3412
+ 1 14132
+ 6102 5
= 1 14641
= 14641 1
+ 6418 5
= 14644 1
+ 5 7425
spec 32 127 8907
+ 17 539
= 14648 25
spec 8814 1 8815
refl 9058
law 14651
subst 14649 128 7425 14650 14652
+ 6418 1
+ 17 1762
= 14654 14655
spec 8543 127 8544
spec 14656 1 14657
subst 14645 9058 14646 14653 14658
subst 14645 14646 14640 14647 14659
= 14641 13
spec 8814 5 8815
refl 9358
law 14663
subst 14661 6231 14132 14662 14664
subst 14643 14141 14640 14660 14665
subst 14642 9358 14640 14666 14664
+ 127 13
+ 259 8594
= 14669 1
+ 5 6102
= 14671 8
refl 14535
law 14673
subst 14672 6231 14132 14662 14674
all 14510
spec 34 127 1457
spec 14676 1 14677
spec 9048 5 14678
subst 14670 14535 14640 14675 14679
= 14634 1762
refl 9057
law 14682
subst 14681 8 13 8849 14683
subst 14635 14668 14640 14680 14684
subst 14635 14640 9358 14667 14685
subst 14636 6231 112 14639 14686
subst 14635 113 17 14200 14687
mp 14632 14633 14688
intro 14689
mp 13344 1457 14690
intro 14691
gen 14692
mp 116 1457 14693
intro 14694
dne 14695
mp 8125 1457 14696
intro 14697
gen 14698
mp 116 1457 14699
intro 14700
dne 14701
intro 14702
intro 14703
gen 14704
gen 14705
gen 14706
mp 126 14631 14707
intro 14708
= 11222 1
spec 106 0 1457
= 1797 1
subst 14712 5 1 1457 11226
mp 14710 14711 14713
intro 14714
intro 14715
gen 14716
gen 14717
mp 111 14709 14718
intro 14719
= 1721 193
spec 100 51 1457
subst 1527 193 296 11264 13928
subst 1723 296 193 14723 11248
mp 14721 14722 14724
intro 14725
gen 14726
mp 103 14720 14727
intro 14728
spec 95 1 1457
spec 3 1 1457
mp 3 14730 14731
intro 14732
gen 14733
mp 98 14729 14734
intro 14735
= 11250 1
spec 90 0 1457
mp 14737 14738 11254
intro 14739
gen 14740
mp 93 14736 14741
intro 14742
* 69 193
* 5 193
* 17 14745
= 14744 14746
imp 84 14747
all 14748
* 59 0
* 1 0
* 5 14751
= 14750 14752
ind 84
* 69 0
= 14755 1
* 5 0
* 17 0
= 14758 70
= 1 14757
mul0 1
law 14761
refl 14751
law 14763
subst 14760 14751 0 14762 14764
refl 14757
law 14766
subst 14759 0 14751 14765 14767
= 1 14758
mul0 5
law 14770
subst 14769 14757 0 14771 14767
subst 2081 14757 14752 14768 14772
mul0 59
law 14774
subst 14756 0 14752 14773 14775
mp 14753 14754 14776
* 413 6
= 14778 1
+ 82 69
* 413 5
+ 14781 413
= 14782 1
+ 83 69
+ 11911 413
= 14785 1
+ 59 5
* 17 14787
+ 69 17
* 112 14789
= 14790 318
* 17 6
= 1 14792
mulS 5 1
law 14794
refl 14745
law 14796
subst 14793 14745 14787 14795 14797
refl 14788
law 14799
subst 14791 14787 14745 14798 14800
= 1 14790
+ 69 1
* 112 14803
+ 11911 318
= 14804 14805
spec 9491 59 9492
spec 14806 5 14807
subst 14802 14788 14784 14808 14800
subst 14786 14788 14746 14801 14809
= 14782 11005
refl 14780
law 14812
subst 14811 82 83 1457 14813
subst 14783 14784 14746 14810 14814
mulS 69 1
law 14816
subst 14779 14780 14746 14815 14817
intro 14818
gen 14819
mp 14749 14777 14820
gen 14821
gen 14822
mp 87 14743 14823
intro 14824
+ 112 17
* 14826 5
= 14827 1
* 1 18
* 5 14826
= 14830 1
+ 3447 64
+ 9268 3428
= 14833 1
+ 70 64
+ 148 3428
+ 148 1
= 14836 14837
spec 66 1 1457
spec 65 5 14839
refl 14835
law 14841
subst 14838 64 59 14840 14842
+ 1 3428
= 14833 14844
spec 65 17 14839
refl 14832
law 14847
subst 14845 3447 70 14846 14848
subst 14834 14835 77 14843 14849
* 5 113
+ 9268 59
= 14851 14852
spec 73 17 8689
spec 14853 5 14854
subst 14831 14832 77 14850 14855
* 14826 1
* 1 14826
= 14857 14858
spec 66 18 1457
spec 14859 1 14860
subst 14828 14829 77 14856 14861
gen 14862
gen 14863
gen 14864
mp 81 14825 14865
intro 14866
* 17 13952
* 17 193
+ 69 14869
= 14868 14870
imp 72 14871
all 14872
* 5 11250
+ 59 14757
= 14874 14875
ind 72
* 17 11222
= 14878 1
= 69 1
+ 59 0
+ 69 0
= 14882 14803
refl 14881
law 14884
subst 14883 0 14757 14772 14885
= 1 14882
add0 59
law 14888
subst 14887 14881 59 14889 14885
subst 14880 14881 14875 14886 14890
= 14878 70
refl 14874
law 14893
subst 14892 11250 1 11254 14894
subst 14879 59 14875 14891 14895
mp 14876 14877 14896
* 112 13966
= 14898 1
* 17 9
* 112 1404
= 14901 1
+ 68 17
* 112 18
+ 14904 112
= 14905 1
+ 71 17
+ 413 148
+ 14908 112
= 14909 1
+ 70 17
+ 69 14911
+ 148 112
+ 413 14913
+ 413 1
= 14914 14915
* 112 6
= 1 14917
mulS 17 1
law 14919
refl 14869
law 14921
subst 14918 14869 14911 14920 14922
refl 14912
law 14924
subst 14916 14911 14869 14923 14925
+ 14908 1
+ 413 14837
= 14927 14928
+ 983 5
+ 14930 1
+ 983 8
= 14931 14932
all 14933
spec 23 69 1457
spec 14934 70 14935
spec 14929 17 14936
subst 14910 14912 14870 14926 14937
= 14905 1792
refl 14903
law 14940
subst 14939 68 71 1457 14941
subst 14906 14907 14870 14938 14942
mulS 17 8
law 14944
subst 14902 14903 14870 14943 14945
= 14898 318
addS 5 1
law 14948
refl 14868
law 14950
subst 14947 13952 9 14949 14951
subst 14899 14900 14870 14946 14952
intro 14953
gen 14954
mp 14873 14897 14955
gen 14956
gen 14957
mp 75 14867 14958
intro 14959
= 14745 12773
imp 65 14961
all 14962
= 14751 48
ind 65
= 14757 1
* 0 5
= 1 14967
spec 49 1 1457
refl 48
law 14970
subst 14968 48 0 14969 14971
subst 14966 0 48 14972 14762
mp 14964 14965 14973
= 14792 1
= 14789 1
+ 64 5
* 6 17
= 1 14978
spec 62 1 1457
spec 61 5 14980
refl 12773
law 14982
subst 14979 12773 14977 14981 14983
= 14789 42
refl 14787
law 14986
subst 14985 59 64 1457 14987
subst 14976 14977 12773 14984 14988
subst 14975 14787 12773 14989 14795
intro 14990
gen 14991
mp 14963 14974 14992
gen 14993
mp 67 14960 14994
intro 14995
* 6 193
+ 14745 193
= 14997 14998
imp 61 14999
all 15000
+ 14751 0
= 12897 15002
ind 61
= 12901 1
+ 14757 0
= 1 15006
add0 14751
law 15008
refl 15002
law 15010
subst 15007 15002 14751 15009 15011
subst 2081 14751 15002 15012 14765
subst 15005 0 15002 15013 12905
mp 15003 15004 15014
* 168 6
= 15016 1
+ 11471 168
= 15018 1
+ 60 6
+ 69 5
+ 15021 168
= 15022 1
+ 60 5
s 15024
+ 15021 17
s 15026
= 15027 1
+ 14787 1
s 15029
+ 14789 5
s 15031
= 15032 1
+ 14787 193
+ 14789 6
= 15035 13954
refl 15034
law 15037
subst 15036 14787 14745 14798 15038
= 1 15035
addS 14787 1
law 15041
subst 15040 15034 15030 15042 15038
subst 15033 15034 14998 15039 15043
= 15027 193
+ 15021 1
+ 14803 5
= 15046 15047
+ 509 1
+ 14915 5
= 15049 15050
all 15051
spec 29 59 1457
spec 15052 1 15053
spec 15048 5 15054
refl 15025
law 15056
subst 15045 15024 15029 15055 15057
subst 15028 15030 14998 15044 15058
addS 60 5
law 15060
subst 15023 15025 14998 15059 15061
= 15018 13958
subst 15063 58 60 1457 13025
subst 15019 15020 14998 15062 15064
mulS 6 1
law 15066
subst 15017 13023 14998 15065 15067
intro 15068
gen 15069
mp 15001 15015 15070
gen 15071
mp 63 14996 15072
intro 15073
* 51 193
= 15075 193
imp 56 15076
all 15077
* 51 0
= 15079 0
ind 56
mul0 51
law 15082
mp 15080 15081 15083
* 51 6
= 15085 1
+ 55 51
+ 225 51
= 15088 1
+ 55 0
s 15090
+ 225 0
s 15092
= 15093 1
s 55
= 226 193
refl 15095
law 15097
subst 15096 55 1 1457 15098
= 15093 193
add0 55
law 15101
refl 15091
law 15103
subst 15100 15090 55 15102 15104
subst 15094 15095 193 15099 15105
addS 55 0
law 15107
subst 15089 15091 193 15106 15108
mulS 51 1
law 15110
subst 15086 15087 193 15109 15111
intro 15112
gen 15113
mp 15078 15084 15114
mp 57 15074 15115
intro 15116
= 901 1
+ 14751 1
+ 14757 5
= 15120 1
= 15120 13
refl 15119
law 15123
subst 15122 14751 0 14762 15124
subst 15121 2 1 14731 15125
mulS 1 0
law 15127
subst 15118 15119 1 15126 15128
gen 15129
mp 54 15117 15130
intro 15131
* 0 193
= 15133 0
imp 49 15134
all 15135
* 0 0
= 15137 0
ind 49
mul0 0
law 15140
mp 15138 15139 15141
* 0 6
= 15143 1
+ 48 0
+ 14967 0
= 15146 1
add0 48
law 15148
subst 15147 48 0 1457 15149
mulS 0 1
law 15151
subst 15144 15145 0 15150 15152
intro 15153
gen 15154
mp 15136 15142 15155
mp 50 15132 15156
intro 15157
= 113 25
imp 15159 3967
= 128 8
= 127 5
imp 15161 15162
all 15163
spec 40 17 1457
spec 15164 5 15165
spec 15160 1 15166
= 135 1
= 14014 1
spec 14 5 11247
subst 15169 13 8 15170 1457
subst 15168 42 8 15171 14050
mp 36 15167 15172
intro 15173
gen 15174
gen 15175
gen 15176
mp 47 15158 15177
intro 15178
+ 17 193
= 15180 13952
imp 15181 37
imp 38 15182
all 15183
= 11222 11250
imp 15185 104
ind 38
subst 14712 11250 1 11254 1457
subst 1720 11222 1 15188 13971
intro 15189
mp 15186 15187 15190
= 14009 9
inj 25 8
law 15193
+ 112 6
= 15195 1
subst 15196 13952 9 14949 1457
= 1 15195
addS 17 1
law 15199
refl 15180
law 15201
subst 15198 15180 14009 15200 15202
subst 14012 15180 9 15197 15203
mp 15192 15194 15204
mp 36 1457 15205
intro 15206
intro 15207
gen 15208
mp 15184 15191 15209
gen 15210
gen 15211
mp 41 15179 15212
intro 15213
+ 112 18
= 15215 1
+ 14826 5
= 15217 1
+ 8594 1
+ 17 112
+ 15220 1
= 15221 9336
spec 8543 17 8544
spec 15222 1 15223
= 15217 13
spec 1793 5 1794
refl 19
law 15227
subst 15225 18 8594 15226 15228
subst 15218 15219 31 15224 15229
= 1 15217
+ 14826 1
= 15232 9335
spec 9360 5 9361
spec 15233 1 15234
subst 15231 19 20 15235 15228
subst 15216 19 31 15230 15236
gen 15237
gen 15238
gen 15239
mp 35 15214 15240
intro 15241
+ 17 13
+ 135 17
= 1 15244
spec 9360 1 9361
spec 8542 5 15246
refl 26
law 15248
subst 15245 26 15243 15247 15249
= 15215 113
refl 20
law 15252
subst 15251 8 13 8849 15253
subst 15216 15243 26 15250 15254
subst 15218 20 26 15255 15235
gen 15256
gen 15257
gen 15258
mp 30 15242 15259
intro 15260
+ 18 193
+ 17 13952
= 15262 15263
imp 21 15264
all 15265
+ 8 0
+ 5 11250
= 15267 15268
ind 21
+ 18 0
= 15271 1
= 18 25
= 1 11222
refl 11250
law 15275
subst 15274 11250 1 11254 15276
refl 8
law 15278
subst 15273 1 11250 15277 15279
add0 8
law 15281
subst 15272 8 15268 15280 15282
mp 15269 15270 15283
+ 14826 6
= 15285 1
s 19
s 15217
= 15288 1
s 20
s 15215
= 15291 1
+ 17 9
+ 112 1404
= 15294 113
= 1 13966
subst 15296 13952 9 14949 13982
refl 15293
law 15298
subst 15295 9 13952 15297 15299
= 1 15294
addS 17 8
law 15302
subst 15301 15293 15290 15303 15299
subst 15292 15293 15263 15300 15304
= 15288 193
refl 15287
law 15307
subst 15306 19 20 1457 15308
subst 15289 15290 15263 15305 15309
addS 18 1
law 15311
subst 15286 15287 15263 15310 15312
intro 15313
gen 15314
mp 15266 15284 15315
gen 15316
gen 15317
mp 24 15261 15318
intro 15319
= 13952 11195
imp 14 15321
all 15322
= 11250 2
ind 14
+ 0 5
= 1 15326
refl 2
law 15328
subst 15327 2 1 14731 15329
subst 14710 1 2 15330 11254
mp 15324 15325 15331
= 1404 1
s 13
= 1 11198
spec 11 1 1457
spec 10 5 15336
subst 15335 11195 15334 15337 11266
= 1404 193
refl 9
law 15340
subst 15339 8 13 1457 15341
subst 15333 15334 11195 15338 15342
subst 13967 9 11195 15343 14949
intro 15344
gen 15345
mp 15323 15332 15346
gen 15347
mp 16 15320 15348
intro 15349
+ 6 193
s 13952
= 15351 15352
imp 10 15353
all 15354
+ 193 0
= 15356 11251
ind 10
+ 6 0
= 15359 1
subst 13906 1 11250 15277 13928
add0 193
law 15362
subst 15360 193 11251 15361 15363
mp 15357 15358 15364
+ 168 6
= 15366 1
s 7
s 11201
= 15369 1
s 9
s 1404
= 15372 193
refl 15371
law 15374
subst 15373 9 13952 15297 15375
= 15369 193
refl 15368
law 15378
subst 15377 7 9 1457 15379
subst 15370 15371 15352 15376 15380
addS 6 1
law 15382
subst 15367 15368 15352 15381 15383
intro 15384
gen 15385
mp 15355 15365 15386
gen 15387
mp 12 15350 15388
intro 15389
+ 0 193
= 15391 193
imp 3 15392
all 15393
+ 0 0
= 15395 0
ind 3
add0 0
law 15398
mp 15396 15397 15399
+ 0 6
= 15401 1
s 2
s 15326
= 15404 193
refl 15403
law 15406
subst 15405 2 1 1457 15407
addS 0 1
law 15409
subst 15402 15403 193 15408 15410
intro 15411
gen 15412
mp 15394 15400 15413
mp 4 15390 15414"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 3 result9 bodyOk))))))))))
theorem exportedNegative :
    ((((((Nat.succ 0) = (Nat.succ 0)) → ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * n1) = (n0 * n1)))) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (n4 * (Nat.succ 0))) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * (Nat.succ 0)))) → False)) → False) → False)) → False))))) → (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ n0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (((n0 = 0) → False) → ((((n0 = 0) → ((Nat.succ 0) = 0)) → ((((n0 = 0) → False) → ((Nat.succ 0) = (Nat.succ 0))) → False)) → False))) → ((((∀ n0 : Nat, ((n0 = 0) → ((((n0 = 0) → (0 = 0)) → ((((n0 = 0) → False) → (0 = (Nat.succ 0))) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((n0 = 0) → (n2 = 0)) → ((((n0 = 0) → False) → (n2 = (Nat.succ 0))) → False)) → False) → (((((n1 = 0) → (n3 = 0)) → ((((n1 = 0) → False) → (n3 = (Nat.succ 0))) → False)) → False) → ((((((n0 * n1) = 0) → (n4 = 0)) → (((((n0 * n1) = 0) → False) → (n4 = (Nat.succ 0))) → False)) → False) → (n4 = (n2 * n3)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 = 0) → ((((n1 = 0) → (n3 = 0)) → ((((n1 = 0) → False) → (n3 = (Nat.succ 0))) → False)) → False)) → ((((n0 = 0) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → ((((n2 = 0) → (n4 = 0)) → ((((n2 = 0) → False) → (n4 = (Nat.succ 0))) → False)) → False)) → ((((n0 = 0) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (((((n1 * n2) = 0) → (n5 = 0)) → (((((n1 * n2) = 0) → False) → (n5 = (Nat.succ 0))) → False)) → False)) → ((((n0 = 0) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (n1 * n2))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (n1 * n2)))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n5 = (n3 * n4))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((((((Nat.succ n4) = 0) → (n6 = 0)) → (((((Nat.succ n4) = 0) → False) → (n6 = (Nat.succ 0))) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + (n5 + n6))) → False)) → False) → False)) → False))))))) → (n3 = n2)))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((((Nat.succ 0) = (Nat.succ 0)) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((n0 * n1) = (n0 * n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → ((∃ n5 : Nat, (((Nat.succ (n4 * (Nat.succ 0))) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * (Nat.succ 0)))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ n0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (((n0 = 0) → False) → (((n0 = 0) → ((Nat.succ 0) = 0)) ∧ (((n0 = 0) → False) → ((Nat.succ 0) = (Nat.succ 0)))))) ∧ ((∀ n0 : Nat, ((n0 = 0) → (((n0 = 0) → (0 = 0)) ∧ (((n0 = 0) → False) → (0 = (Nat.succ 0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 = 0) → (n2 = 0)) ∧ (((n0 = 0) → False) → (n2 = (Nat.succ 0)))) → ((((n1 = 0) → (n3 = 0)) ∧ (((n1 = 0) → False) → (n3 = (Nat.succ 0)))) → (((((n0 * n1) = 0) → (n4 = 0)) ∧ ((((n0 * n1) = 0) → False) → (n4 = (Nat.succ 0)))) → (n4 = (n2 * n3)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n0 = 0) → (((n1 = 0) → (n3 = 0)) ∧ (((n1 = 0) → False) → (n3 = (Nat.succ 0))))) ∧ (((n0 = 0) → False) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)))))))))) → ((((n0 = 0) → (((n2 = 0) → (n4 = 0)) ∧ (((n2 = 0) → False) → (n4 = (Nat.succ 0))))) ∧ (((n0 = 0) → False) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)))))))))) → ((((n0 = 0) → ((((n1 * n2) = 0) → (n5 = 0)) ∧ ((((n1 * n2) = 0) → False) → (n5 = (Nat.succ 0))))) ∧ (((n0 = 0) → False) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (n1 * n2))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (n1 * n2)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)))))))))) → (n5 = (n3 * n4))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((((Nat.succ n4) = 0) → (n6 = 0)) ∧ ((((Nat.succ n4) = 0) → False) → (n6 = (Nat.succ 0)))) → ((∃ n7 : Nat, (((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + (n5 + n6))))))))))) → (n3 = n2)))))))))))))))) :=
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
